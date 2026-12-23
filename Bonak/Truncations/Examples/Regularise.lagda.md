# Regularising finite prefixes

The [ν-set examples](/Bonak/Truncations/Examples/νSet.lagda.md) illustrate how a transport along a constant family can obscure the boundary of a simplex. The `regularise` macro asks Agda for the normal form of a type, simplifies its reflected syntax and checks the result in `Set₁`. It leaves Agda’s reduction rules unchanged.

```agda
module Bonak.Truncations.Examples.Regularise where

open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Primitive.Cubical using (primTransp; primHComp)
open import Bonak.Lib.Prelude using (Bool; true; false; _or_; ⊤)

private
  Args = List (Arg Term)
```

## Detecting constant families

Agda numbers bound variables from the innermost binder outwards. In the body of `λ i → λ o → …`, the face proof `o` has index zero and the interval variable `i` has index one. To track the same variable, `occurs` increments its index each time it enters a binder.

```agda
  mutual
    occurs : Nat → Term → Bool
    occurs i (var j xs) = (i == j) or occursIn i xs
    occurs i (con _ xs) = occursIn i xs
    occurs i (def _ xs) = occursIn i xs
    occurs i (lam _ (abs _ t)) = occurs (suc i) t
    occurs i (pi (arg _ a) (abs _ b)) = occurs i a or occurs (suc i) b
    occurs i (agda-sort (set t)) = occurs i t
    occurs i (agda-sort (prop t)) = occurs i t
    occurs i (pat-lam _ _) = true
    occurs i (meta _ _) = true
    occurs i _ = false

    occursIn : Nat → Args → Bool
    occursIn i [] = false
    occursIn i (arg _ t ∷ xs) = occurs i t or occursIn i xs

  constant : Term → Bool
  constant (lam _ (abs _ t)) with occurs 0 t
  ... | true = false
  ... | false = true
  constant _ = false
```

## Simplifying from the inside out

An inner transport can be the only occurrence of the interval variable of an outer family. We therefore simplify the arguments of each application before testing it.

For `primTransp` we inspect the type family. For `primHComp` we inspect the sides of the box along the composition direction. When the bound variable is absent we keep the base. Both primitives take an implicit level argument, which appears in the reflected argument list.

```agda
  contract : Name → Args → Term
  contract f xs@(_ ∷ arg _ family ∷ _ ∷ arg _ base ∷ [])
    with primQNameEquality f (quote primTransp)
  ... | false = def f xs
  ... | true with constant family
  ...   | true = base
  ...   | false = def f xs
  contract f xs@(_ ∷ _ ∷ _ ∷ arg _ tube ∷ arg _ base ∷ [])
    with primQNameEquality f (quote primHComp)
  ... | false = def f xs
  ... | true with constant tube
  ...   | true = base
  ...   | false = def f xs
  contract f xs = def f xs

  mutual
    simplify : Term → Term
    simplify (var i xs) = var i (arguments xs)
    simplify (con c xs) = con c (arguments xs)
    simplify (def f xs) = contract f (arguments xs)
    simplify (lam v (abs x t)) = lam v (abs x (simplify t))
    simplify (pi (arg info a) (abs x b)) =
      pi (arg info (simplify a)) (abs x (simplify b))
    simplify t = t

    arguments : Args → Args
    arguments [] = []
    arguments (arg info t ∷ xs) = arg info (simplify t) ∷ arguments xs
```

## Checking the result

Agda can omit parameters of constructors and projections when quoting a term. The macro tests only the visible dependencies in the reflected syntax. `checkType` infers the omitted parameters again and checks the simplified expression as a type in `Set₁`. This check alone does not establish a path between the two types.

```agda
macro
  regularise : Term → Term → TC ⊤
  regularise t hole =
    bindTC (normalise t) λ nf →
    bindTC (checkType (simplify nf) (agda-sort (lit 1))) λ checked →
    bindTC (debugPrint "regularise" 10 (termErr checked ∷ [])) λ _ →
    unify hole checked
```

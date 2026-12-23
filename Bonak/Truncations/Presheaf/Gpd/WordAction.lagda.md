# The action of words

A groupoid presentation acts on words by iterating its faces. This page constructs the action together with its comparison paths for identities and composites, and proves their laws. The result is a [diagram of 1-types](/Bonak/Truncations/Presheaf/Gpd/Diagram.lagda.md).

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Gpd.WordAction (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isGroupoidDom)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.Presheaf.Shape
open Words A
open import Bonak.Truncations.Presheaf.Gpd.Paths
open import Bonak.Truncations.Presheaf.Gpd.Presentation A
  using (Presentation; level; X; face; swap; hex)
open import Bonak.Truncations.Presheaf.Gpd.Diagram A
```

## Moving faces past words

For a presentation `P`, `shift P` retains the first position and uses the faces starting at position one. To act by a word, each `skip` applies face zero and each `keep` moves to the shifted presentation.

```agda
private variable
  n m p : ℕ
  P Q R : Presentation

shift : Presentation → Presentation
shift P .level n = level P (n +1)
shift P .face n q = face P (n +1) (q +1)
shift P .swap n q h r = swap P (n +1) (q +1) h (r +1)
shift P .hex n q h r j s = hex P (n +1) (q +1) h (r +1) j (s +1)

act : (P : Presentation) → Word n m → X P m → X P n
act {m = suc m} P (skip a w) x = act P w (face P m 0 tt a x)
act {suc n} {zero} P ()
act {zero} {zero} P nil x = x
act {zero} {suc m} P (keep ())
act {suc n} {suc m} P (keep w) x = act (shift P) w x

record Map (P Q : Presentation) : Set where
  field
    at : (n : ℕ) → X P n → X Q n
    edge : ∀ n q .(h : q ≤ n) a x →
      face Q n q h a (at (n +1) x) ≡ at n (face P n q h a x)
open Map public

up : Map P Q → Map (shift P) (shift Q)
up T .at n = at T (n +1)
up T .edge n q = edge T (n +1) (q +1)

first : (P : Presentation) → A → Map (shift P) P
first P b .at n = face P n 0 tt b
first P b .edge n q h a = swap P n q h 0 tt a b

move : (T : Map P Q) (w : Word n m) (x : X P m)
     → act Q w (at T m x) ≡ at T n (act P w x)
move {P = P} {Q = Q} {m = suc m} T (skip a w) x =
  cong (act Q w) (edge T m 0 tt a x) · move T w (face P m 0 tt a x)
move {n = suc n} {m = zero} T ()
move {n = zero} {m = zero} T nil x = refl
move {n = zero} {m = suc m} T (keep ())
move {n = suc n} {m = suc m} T (keep w) x = move (up T) w x
```

For the exchange of two maps we need the square comparing the composites on each generating face. For `first` this square is the hexagon of the presentation.

```agda
Coherent : Map P Q → Set
Coherent {P} {Q} T =
  ∀ n q .(h : q ≤ n) r .(j : r ≤ q) a b x →
    cong (face Q n q h a) (edge T (n +1) r (j ↕ ↑ h) b x)
    · edge T n q h a (face P (n +1) r (j ↕ ↑ h) b x)
    · cong (at T n) (swap P n q h r j a b x)
    ≡ swap Q n q h r j a b (at T (n +2) x)
    · cong (face Q n r (j ↕ h) b) (edge T (n +1) (q +1) h a x)
    · edge T n r (j ↕ h) b (face P (n +1) (q +1) h a x)

coherent-up : (T : Map P Q) → Coherent T → Coherent (up T)
coherent-up T H n q h r = H (n +1) (q +1) h (r +1)

coherent-first : (P : Presentation) (c : A) → Coherent (first P c)
coherent-first P c n q h r j a b x =
  routes {Q = face P n q h a} {R = face P n r (j ↕ h) b} {S = face P n 0 tt c}
    (hex P n q h r j 0 tt a b c x)

infixr 20 _after_
_after_ : Map Q R → Map P Q → Map P R
(S after T) .at n x = at S n (at T n x)
(S after T) .edge n q h a x =
  edge S n q h a (at T (n +1) x) · cong (at S n) (edge T n q h a x)

interchange : (T : Map P Q) → Coherent T → (b : A)
            → first Q b after up T ≡ T after first P b
interchange T H b i .at n x = edge T n 0 tt b x i
interchange {P = P} {Q = Q} T H b i .edge n q h a x =
  square (H n q h 0 tt a b x ∙ group (swap Q n q h 0 tt a b (at T (n +2) x))
    (cong (face Q n 0 tt b) (edge T (n +1) (q +1) h a x))
    (edge T n 0 tt b (face P (n +1) (q +1) h a x))) i
```

The action on a composite map agrees with moving each map in turn. Applying `move` to the path `interchange` then gives the corresponding hexagon for an arbitrary word.

```agda
move-after : (S : Map Q R) (T : Map P Q) (w : Word n m) (x : X P m) →
  move (S after T) w x ≡ move S w (at T m x) · cong (at S n) (move T w x)
move-after {Q = Q} {R = R} {P = P} {n = n} {m = suc m} S T (skip a w) x =
  distribute (act R w) e (cong (at S m) f) ▷ᵖ _
  ∙ sym (group u v _)
  ∙ u ◁ᵖ (v ◁ᵖ move-after S T w y
           ∙ step (naturality {F = λ z → act R w (at S m z)}
                   {G = λ z → at S n (act Q w z)} (move S w) f) _
           ∙ move S w _ ◁ᵖ sym (distribute (at S n) (cong (act Q w) f) (move T w y)))
  ∙ group u (move S w _) _
  where
  y = face P m 0 tt a x
  e = edge S m 0 tt a (at T (m +1) x)
  f = edge T m 0 tt a x
  u = cong (act R w) e
  v = cong (act R w) (cong (at S m) f)
move-after {n = suc n} {m = zero} S T ()
move-after {n = zero} {m = zero} S T nil x = sym (leftId refl)
move-after {n = zero} {m = suc m} S T (keep ())
move-after {n = suc n} {m = suc m} S T (keep w) x = move-after (up S) (up T) w x

move-two : (T : Map P Q) → Coherent T → (b : A) (w : Word n m) (x : X P (m +1)) →
  cong (act Q w) (edge T m 0 tt b x)
  · move T w (face P m 0 tt b x)
  · cong (at T n) (move (first P b) w x)
  ≡ move (first Q b) w (at T (m +1) x)
  · cong (face Q n 0 tt b) (move (up T) w x)
  · edge T n 0 tt b (act (shift P) w x)
move-two {P = P} {Q = Q} {n = n} {m = m} T H b w x =
  cong (act Q w) (edge T m 0 tt b x) ◁ᵖ sym (move-after T (first P b) w x)
  ∙ commute (λ i → move (interchange T H b i) w x)
  ∙ move-after (first Q b) (up T) w x ▷ᵖ _
  ∙ sym (group (move (first Q b) w (at T (m +1) x))
      (cong (face Q n 0 tt b) (move (up T) w x))
      (edge T n 0 tt b (act (shift P) w x)))
```

## Composition of the word action

The comparison for `skip` followed by `keep` moves a zeroth face past the second word. To prove associativity we first show that moving any coherent map past a composite agrees with moving it past its two factors.

```agda
private variable
  l : ℕ

unit : (P : Presentation) (n : ℕ) (x : X P n) → act P (identity n) x ≡ x
unit P zero x = refl
unit P (suc n) x = unit (shift P) n x

seq : (P : Presentation) (f : Word n m) (g : Word m p) (x : X P p)
    → act P (f then g) x ≡ act P f (act P g x)
seq {p = suc p} P f (skip a g) x = seq P f g (face P p 0 tt a x)
seq {m = zero} {p = suc p} P f (keep ())
seq {m = suc m} {p = suc p} P (skip a f) (keep g) x =
  seq P f g (face P p 0 tt a x) · cong (act P f) (move (first P a) g x)
seq {zero} {suc m} {suc p} P (keep ()) (keep g)
seq {suc n} {suc m} {suc p} P (keep f) (keep g) x = seq (shift P) f g x
seq {suc n} {zero} {zero} P () nil
seq {zero} {zero} {zero} P nil nil x = refl
seq {m = suc m} {p = zero} P f ()

move-id : (T : Map P Q) (n : ℕ) (x : X P n)
        → move T (identity n) x · cong (at T n) (unit P n x) ≡ unit Q n (at T n x)
move-id T zero x = leftId refl
move-id T (suc n) x = move-id (up T) n x

move-seq : (T : Map P Q) → Coherent T → (f : Word n m) (g : Word m p) (x : X P p)
         → seq Q f g (at T p x) · cong (act Q f) (move T g x) · move T f (act P g x)
         ≡ move T (f then g) x · cong (at T n) (seq P f g x)
move-seq {P} {Q} {p = suc p} T H f (skip a g) x =
  seq Q f g _ ◁ᵖ (distribute (act Q f) (cong (act Q g) e) (move T g y) ▷ᵖ _
    ∙ sym (group (cong (act Q f) (cong (act Q g) e)) (cong (act Q f) (move T g y)) _))
  ∙ step (sym (naturality {F = act Q (f then g)}
      {G = λ z → act Q f (act Q g z)} (seq Q f g) e)) _
  ∙ cong (act Q (f then g)) e ◁ᵖ move-seq T H f g y
  ∙ group (cong (act Q (f then g)) e) (move T (f then g) y) _
  where
  e = edge T p 0 tt a x
  y = face P p 0 tt a x
move-seq {m = zero} {p = suc p} T H f (keep ())
move-seq {P} {Q} {n} {suc m} {suc p} T H (skip a f) (keep g) x =
  sym (group (seq Q f g u) (cong F (move (first Q a) g (at T (p +1) x))) _)
  ∙ seq Q f g u ◁ᵖ map-three F (sym (move-two T H a g x)) _
  ∙ step (sym (naturality {F = act Q (f then g)}
      {G = λ z → F (act Q g z)} (seq Q f g) e)) _
  ∙ cong (act Q (f then g)) e ◁ᵖ
    (seq Q f g v ◁ᵖ (cong F (move T g y) ◁ᵖ
      naturality {F = λ z → F (at T m z)} {G = λ z → at T n (act P f z)} (move T f) b)
    ∙ append (move-seq T H f g y) _
    ∙ move T (f then g) y ◁ᵖ sym (distribute (at T n) (seq P f g y) (cong (act P f) b)))
  ∙ group (cong (act Q (f then g)) e) (move T (f then g) y) _
  where
  F = act Q f
  y = face P p 0 tt a x
  u = face Q p 0 tt a (at T (p +1) x)
  v = at T p y
  e = edge T p 0 tt a x
  b = move (first P a) g x
move-seq {n = zero} {suc m} {suc p} T H (keep ()) (keep g)
move-seq {n = suc n} {suc m} {suc p} T H (keep f) (keep g) x =
  move-seq (up T) (coherent-up T H) f g x
move-seq {n = suc n} {zero} {zero} T H () nil
move-seq {n = zero} {zero} {zero} T H nil nil x = leftId (refl · refl)
move-seq {m = suc m} {p = zero} T H f ()
```

For the associativity law, a label in the last word reduces the comparison directly to the shorter word. A label in the middle word uses naturality of the first compositor. A label in the first word has to move past both other words, which is exactly `move-seq`.

```agda
extend : Presentation → Diagram
extend P .obj = level P
extend P .res = act P
extend P .idPath = unit P
extend P .cmp = seq P
extend P .leftLaw {m = suc m} (skip a f) x = extend P .leftLaw f (face P m 0 tt a x)
extend P .leftLaw {zero} {suc m} (keep ())
extend P .leftLaw {suc n} {suc m} (keep f) x = extend (shift P) .leftLaw f x
extend P .leftLaw {zero} {zero} nil x = sym (leftId refl)
extend P .leftLaw {suc n} {zero} ()
extend P .rightLaw {m = suc m} (skip a f) x =
  extend P .rightLaw f (at T m x)
  ∙ seq P f (identity m) (at T m x) ◁ᵖ
    (cong (cong (act P f)) (sym (move-id T m x))
     ∙ distribute (act P f) (move T (identity m) x) (cong (at T m) (unit (shift P) m x)))
  ∙ group (seq P f (identity m) (at T m x)) (cong (act P f) (move T (identity m) x)) _
  where T = first P a
extend P .rightLaw {zero} {suc m} (keep ())
extend P .rightLaw {suc n} {suc m} (keep f) x = extend (shift P) .rightLaw f x
extend P .rightLaw {zero} {zero} nil x = sym (leftId refl)
extend P .rightLaw {suc n} {zero} ()
extend P .assocLaw {l = suc l} f g (skip a h) x =
  extend P .assocLaw f g h (face P l 0 tt a x)
extend P .assocLaw {p = zero} {suc l} f g (keep ())
extend P .assocLaw {p = suc p} {suc l} f (skip a g) (keep h) x =
  α ◁ᵖ seq P f (g then h) u ◁ᵖ distribute F (seq P g h u) (cong (act P g) b)
  ∙ append (extend P .assocLaw f g h u) _
  ∙ seq P (f then g) h u ◁ᵖ sym (naturality {F = act P (f then g)}
      {G = λ z → F (act P g z)} (seq P f g) b)
  ∙ group (seq P (f then g) h u) (cong (act P (f then g)) b) _
  where
  F = act P f
  u = face P l 0 tt a x
  b = move (first P a) h x
  α : act P ((f then g) then h) u ≡ act P (f then (g then h)) u
  α i = act P (assoc f g h i) u
extend P .assocLaw {m = zero} {suc p} {suc l} f (keep ()) (keep h)
extend P .assocLaw {m = suc m} {suc p} {suc l} (skip a f) (keep g) (keep h) x =
  α ◁ᵖ (sym (group (seq P f (g then h) u) (cong F (move T (g then h) x)) _)
    ∙ seq P f (g then h) u ◁ᵖ
      (sym (distribute F (move T (g then h) x) (cong (at T m) (seq (shift P) g h x)))
       ∙ cong (cong F) (sym (move-seq T (coherent-first P a) g h x))
       ∙ triple F (seq P g h u) (cong (act P g) b) c))
  ∙ append (extend P .assocLaw f g h u) _
  ∙ seq P (f then g) h u ◁ᵖ step (sym (naturality {F = act P (f then g)}
      {G = λ z → F (act P g z)} (seq P f g) b)) _
  ∙ group (seq P (f then g) h u) (cong (act P (f then g)) b) _
  where
  F = act P f
  T = first P a
  u = at T l x
  b = move T h x
  c = move T g (act (shift P) h x)
  α : act P ((f then g) then h) u ≡ act P (f then (g then h)) u
  α i = act P (assoc f g h i) u
extend P .assocLaw {zero} {suc m} {suc p} {suc l} (keep ()) (keep g) (keep h)
extend P .assocLaw {suc n} {suc m} {suc p} {suc l} (keep f) (keep g) (keep h) x =
  extend (shift P) .assocLaw f g h x
extend P .assocLaw {zero} {zero} {zero} {zero} nil nil nil x = leftId (refl · refl)
extend P .assocLaw {suc n} {zero} {zero} {zero} () nil nil
extend P .assocLaw {m = suc m} {zero} {zero} f () nil
extend P .assocLaw {p = suc p} {zero} f g ()
```

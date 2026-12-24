# The ν-type tower as a limit

The [comparison of prefixes](/Bonak/Parametricity/TwoLTT/Prefixes.lagda.md#the-comparison) is a separate statement for each rank. If the type of ranks is [cofibrant](/Bonak/Parametricity/TwoLTT/Cofibrant.lagda.md#cofibrancy), the strict prefixes of all lengths have an inner type of limits, and this page proves that the limit is equivalent to the whole tower.

```agda
{-# OPTIONS --two-level #-}
open import Bonak.Parametricity.Universe using (Class)
module Bonak.Parametricity.TwoLTT.Tower (V : Class) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Equiv
open import Bonak.Lib.Identity using (line) renaming (_≡_ to _≡ᵉ_; refl to same)
open import Bonak.Parametricity.Leibniz using (Leibniz)
open import Bonak.Parametricity.νType using (module Over)
open import Bonak.Parametricity.TwoLTT.Strict
open import Bonak.Parametricity.TwoLTT.Cofibrant
open Class V
```

## The limit of the stored prefixes

An element of the tower determines its prefix of every length, together with the continuation of that prefix. Consecutive prefixes agree by reflexivity. This part involves only the inner theory.

```agda
module Prefixes (T : Universe) where
  open Over.Tower V T

  private
    Continued : ℕ → Set₁
    Continued n = Σ[ d ∈ PreAt n ] νType→ n d

    step : (n : ℕ) → Continued n → Continued (suc n)
    step n (d , v) = (d , this v , coh v) , next v

    scan : νTypes → (n : ℕ) → Continued n
    scan v zero = tt* , v
    scan v (suc n) = step n (scan v n)

  prefix : νTypes → (n : ℕ) → PreAt n
  prefix v n = fst (scan v n)

  PreLimit : Set₁
  PreLimit = Limitℕ PreAt (λ _ → fst)

  prefixes : νTypes → PreLimit
  prefixes v = prefix v , λ _ → same
```

Conversely, let `u` be a sequence of prefixes with identities `h`. We build the continuation of a prefix `p` from an identity between `u n` and `p`. The function `lift` moves the last filler family and the last stream of face identities of `u (suc n)` over `p`, and returns the identity for the next step.

```agda
  private
    New : (n : ℕ) → PreAt n → Set₁
    New n d = FilAt n d × CohAt n d

    lift : (n : ℕ) (p : PreAt n) (q : PreAt (suc n)) {t : PreAt n} →
           fst q ≡ᵉ t → t ≡ᵉ p → Σ[ a ∈ New n p ] (q ≡ᵉ (p , a))
    lift n p q same same = snd q , same

    module Continue ((u , h) : PreLimit) where
      continue : (n : ℕ) (p : PreAt n) → u n ≡ᵉ p → νType→ n p
      this (continue n p e) = fst (fst (lift n p (u (suc n)) (h n) e))
      coh (continue n p e) = snd (fst (lift n p (u (suc n)) (h n) e))
      next (continue n p e) =
        continue (suc n) _ (snd (lift n p (u (suc n)) (h n) e))

  assemble : PreLimit → νTypes
  assemble x = Continue.continue x 0 tt* same
```

A tower is the assembly of its prefixes by coinduction.

```agda
  assemble-prefixes : (v : νTypes) → assemble (prefixes v) ≡ v
  assemble-prefixes v = agree 0
    where
    agree : (n : ℕ) →
      Continue.continue (prefixes v) n (prefix v n) same ≡ snd (scan v n)
    this (agree n i) = this (snd (scan v n))
    coh (agree n i) = coh (snd (scan v n))
    next (agree n i) = agree (suc n) i
```

In the other direction, `Match` relates a scanned prefix to `u n` by an identity from which its continuation was built. The identities `h` are then compared with the reflexive ones of the assembled tower.

```agda
  private module _ (x : PreLimit) where
    open Continue x
    u = fst x
    h = snd x

    Match : (n : ℕ) → Continued n → Set₁
    Match n (p , v) = Σ[ e ∈ u n ≡ᵉ p ] (continue n p e ≡ᵉ v)

    advance : (n : ℕ) (w : Continued n) → Match n w → Match (suc n) (step n w)
    advance n (p , _) (e , same) = snd (lift n p (u (suc n)) (h n) e) , same

    matches : (n : ℕ) → Match n (scan (assemble x) n)
    matches zero = same , same
    matches (suc n) = advance n (scan (assemble x) n) (matches n)

    square : (n : ℕ) (p t : PreAt n) (q : PreAt (suc n)) (b : fst q ≡ᵉ t) (e : t ≡ᵉ p) →
      PathP (λ i → fst (line (snd (lift n p q b e)) i) ≡ᵉ line e i) b same
    square n p t q same same = refl

    aligns : (n : ℕ) (w : Continued n) (m : Match n w) →
      PathP (λ i → fst (line (fst (advance n w m)) i) ≡ᵉ line (fst m) i) (h n) same
    aligns n (p , _) (e , same) = square n p (u n) (u (suc n)) (h n) e

    recover : x ≡ prefixes (assemble x)
    fst (recover i) n = line (fst (matches n)) i
    snd (recover i) n = aligns n (scan (assemble x) n) (matches n) i

  νTypes≃PreLimit : νTypes ≃ PreLimit
  νTypes≃PreLimit =
    equiv (iso prefixes assemble assemble-prefixes (λ x → sym (recover x)))
```

## The limit of the strict prefixes

The equivalences at the ranks commute with the maps that forget the last filler family, so they induce an equivalence of limits. The image of a tower has at rank `n` the strict form of its prefix of length `num n`.

```agda
module Compare (c : Cofibrant Rank (lsuc lzero)) (ext : StrictExt) (l : Leibniz) where
  open Ranks c using (app)
  open Limits c
  open import Bonak.Parametricity.TwoLTT.StrictFaces V ext using (Default)
  import Bonak.Parametricity.TwoLTT.Prefixes V as Strict
  import Bonak.Parametricity.TwoLTT.Curried V ext as Curry

  module _ (T : Universe) (default : Default) where
    open Over.Tower V T
    open Prefixes T
    open Strict T ext default hiding (module Compare)
    open Strict.Compare T ext default l

    νTypes≃Limit : νTypes ≃ Limit Stage forgetStage
    νTypes≃Limit = compEquiv νTypes≃PreLimit
      (Limitℕ≃Limit (λ _ → fst) forgetStage PreAt≃Stage PreAt≃Stage-forget)

    νTypes≃Limit-app : (v : νTypes) (n : Rank) →
      app (fst (fst νTypes≃Limit v)) n == fst (PreAt≃Stage n) (prefix v (num n))
    νTypes≃Limit-app v = Limitℕ≃Limit-app (λ _ → fst) forgetStage PreAt≃Stage
      PreAt≃Stage-forget (prefixes v)
```

With one face label, the same argument applies to the [curried prefixes](/Bonak/Parametricity/TwoLTT/Curried.lagda.md#the-curried-sequence).

```agda
  module _ (default : Default) where
    open Over.Tower V `⊤
    open Prefixes `⊤
    open Curry default hiding (module Compare)
    open Curry.Compare default l

    νTypes≃CurriedLimit : νTypes ≃ Limit Curried forgetCurried
    νTypes≃CurriedLimit = compEquiv νTypes≃PreLimit
      (Limitℕ≃Limit (λ _ → fst) forgetCurried PreAt≃Curried PreAt≃Curried-forget)

    νTypes≃CurriedLimit-app : (v : νTypes) (n : Rank) →
      app (fst (fst νTypes≃CurriedLimit v)) n
        == fst (PreAt≃Curried n) (prefix v (num n))
    νTypes≃CurriedLimit-app v = Limitℕ≃Limit-app (λ _ → fst) forgetCurried
      PreAt≃Curried PreAt≃Curried-forget (prefixes v)
```

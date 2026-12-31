# Strict face identities

At external lengths and indices, the faces of a [ν-type prefix](/Bonak/Parametricity/νType.lagda.md) commute strictly, provided that the same holds for the identities stored at the preceding lengths. This page proves it and uses the resulting equations to construct the next stream of face identities. No hexagon is needed, because two strict equalities with the same endpoints are equal.

```agda
{-# OPTIONS --two-level --no-require-unique-meta-solutions #-}
open import Bonak.Parametricity.TwoLTT.Strict
open import Bonak.Parametricity.Universe using (Class)
module Bonak.Parametricity.TwoLTT.StrictFaces (V : Class) (ext : StrictExt) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
open import Bonak.Lib.Identity using () renaming (_≡_ to _≡ᵉ_)
open import Bonak.Lib.Coinduction using (module Chain)
open import Bonak.Parametricity.Leibniz using (Leibniz; preimage)
open import Bonak.Parametricity.νType using (module Over; pre; fil)
open import Bonak.Parametricity.ContractibleCoherence using (module CanonicalChoices)
open Class V
open Over V
```

## Positions

The boundary over a prefix of length `n` is a frame with `n` layers. In its definition, a frame `frame p k` over a prefix of length `m` occurs only for `p + k = m`. We therefore need the face identities only at these positions, and there are finitely many of them for each rank `n`. The type `p + k ⇒ n` of positions follows the recursion of frames, which adds a layer when it decreases `k`.

```agda
data _+_⇒_ : Rank → Rank → Rank → SSet where
  start : ∀ {n} → z + n ⇒ n
  shift : ∀ {p k n} → p + s k ⇒ n → s p + k ⇒ n
```

Restricting to a painting one length below decreases `k` and `n`.

```agda
drop : ∀ {p k n} → p + s k ⇒ s n → p + k ⇒ n
drop start = start
drop (shift σ) = shift (drop σ)
```

## Strict stores

An identity in a store of length `n + 2` is strict at a position `p + k ⇒ n` when it is reflexivity for all ranks `r ≤ q ≤ k`. `StrictChoices n S u` says that the stream `u` is strict at every position, and `StrictStore` extends this to all streams of a store. Both conditions are void at lengths zero and one, where the identities are trivial.

```agda
record ⊤ˢ : SSet₁ where
  constructor ttˢ

infixr 4 _,ˢ_
record _×ˢ_ (A B : SSet₁) : SSet₁ where
  constructor _,ˢ_
  field
    fstˢ : A
    sndˢ : B
open _×ˢ_

StrictIdentity : {p k n : Rank} → p + k ⇒ n → {S : Store (num n +2)} (c : Past S (num p)) →
                 coh-frame-type S (num p) c → SSet₁
StrictIdentity {p} {k} σ {(S , s₀) , t} c a =
  (q : Rank) .(Hq : num q ≤ num k) (r : Rank) .(Hr : num r ≤ num q)
  (T : Universe) (D : Pre T ((S , s₀) , t)) (ε ω : Dom T)
  (d : Dom (frame (num p) (num k +2) c D)) →
  IsPath (a (num k) (num q) Hq (num r) Hr T D ε ω d)

StrictPast : {p k n : Rank} → p + k ⇒ n → {S : Store (num n +2)} → Past S (num p) → SSet₁
StrictPast start c = ⊤ˢ
StrictPast (shift σ) (c , a) = StrictPast σ c ×ˢ StrictIdentity σ c a

StrictChoices : (n : Rank) (S : Store (num n)) → Choices S → SSet₁
StrictChoices z S u = ⊤ˢ
StrictChoices (s z) S u = ⊤ˢ
StrictChoices (s (s n)) S u = {p k : Rank} (σ : p + k ⇒ n) →
  StrictIdentity σ (past u (num p)) (coh-frame u (num p))

StrictStore : (n : Rank) → Store (num n) → SSet₁
StrictStore z S = ⊤ˢ
StrictStore (s n) (S , u) = StrictStore n S ×ˢ StrictChoices n S u

strict-past : {p k n : Rank} (σ : p + k ⇒ n) {S : Store (num n +2)} (u : Choices S) →
              StrictChoices (s (s n)) S u → StrictPast σ (past u (num p))
strict-past start u g = ttˢ
strict-past (shift σ) u g = strict-past σ u g ,ˢ g σ
```

## The strict equations

The proofs follow the coherences of the [ν-set tower](/Bonak/Truncations/νSet.lagda.md#definitions), with strict equality in place of paths. Transport along a strict identity can be removed, so the equation for a layer reduces to the one for the painting at each label.

```agda
strict-frame : (n : Rank) {S : Store (num n)} {s₀ : Choices S} {t : Choices (S , s₀)} →
  StrictStore (s (s n)) ((S , s₀) , t) →
  {p k : Rank} (σ : p + k ⇒ n)
  (q : Rank) .(Hq : num q ≤ num k) (r : Rank) .(Hr : num r ≤ num q)
  (c : Past ((S , s₀) , t) (num p)) → StrictPast σ c →
  (T : Universe) (D : Pre T ((S , s₀) , t)) (ε ω : Dom T)
  (d : Dom (frame (num p) (num k +2) c D)) →
  restr-frame (num p) (num k) (past t (num p)) (D .pre) (num q) Hq ε
    (restr-frame (num p) (num k +1) c D (num r) (Hr ↕ ↑ Hq) ω d)
  == restr-frame (num p) (num k) (past t (num p)) (D .pre) (num r) (Hr ↕ Hq) ω
       (restr-frame (num p) (num k +1) c D (num q +1) Hq ε d)

strict-painting : (n : Rank) {S : Store (num n)} {s₀ : Choices S} {t : Choices (S , s₀)} →
  StrictStore (s (s n)) ((S , s₀) , t) →
  (u : Choices ((S , s₀) , t)) → StrictChoices (s (s n)) ((S , s₀) , t) u →
  {p k : Rank} (σ : p + k ⇒ n)
  (q : Rank) .(Hq : num q ≤ num k) (r : Rank) .(Hr : num r ≤ num q)
  (T : Universe) (D : Pre T ((S , s₀) , t)) (E : Fil u D) (ε ω : Dom T)
  (d : Dom (frame (num p) (num k +2) (past u (num p)) D))
  (e : Dom (painting (num p) (num k +2) u D E d)) →
  restr-painting (num p) (num k) t (D .pre) (D .fil) (num q) Hq ε _
    (restr-painting (num p) (num k +1) u D E (num r) (Hr ↕ ↑ Hq) ω d e)
  ≅ restr-painting (num p) (num k) t (D .pre) (D .fil) (num r) (Hr ↕ Hq) ω _
      (restr-painting (num p) (num k +1) u D E (num q +1) Hq ε d e)

strict-layer : (n : Rank) {S : Store (num n)} {s₀ : Choices S} {t : Choices (S , s₀)} →
  StrictStore (s (s n)) ((S , s₀) , t) →
  {p k : Rank} (σ : p + s k ⇒ n)
  (q : Rank) .(Hq : num q ≤ num k) (r : Rank) .(Hr : num r ≤ num q)
  (c : Past ((S , s₀) , t) (num p)) → StrictPast σ c →
  (a : coh-frame-type ((S , s₀) , t) (num p) c) → StrictIdentity σ c a →
  (T : Universe) (D : Pre T ((S , s₀) , t)) (ε ω : Dom T)
  (d : Dom (frame (num p) (num k +3) c D))
  (l : Dom (layer (num p) (num k +2) c D d)) →
  restr-layer (num p) (num k) (past t (num p)) (coh-frame t (num p)) (D .pre) (num q) Hq ε _
    (restr-layer (num p) (num k +1) c a D (num r) (Hr ↕ ↑ Hq) ω d l)
  ≅ restr-layer (num p) (num k) (past t (num p)) (coh-frame t (num p)) (D .pre)
      (num r) (Hr ↕ Hq) ω _
      (restr-layer (num p) (num k +1) c a D (num q +1) Hq ε d l)

strict-frame n g start q Hq r Hr c h T D ε ω d = eq
strict-frame n g (shift σ) q Hq r Hr (c , a) (h ,ˢ i) T D ε ω (d , l) =
  pair (strict-frame n g σ (s q) Hq (s r) Hr c h T D ε ω d)
       (strict-layer n g σ q Hq r Hr c h a i T D ε ω d l)

strict-painting n g u i σ q Hq z Hr T D E ε ω d (l , e) =
  revᴴ (substᵉ-strict _ (i σ q Hq z tt T D ε ω d) _)
strict-painting n g u i σ z Hq (s r) ()
strict-painting n g u i {k = z} σ (s q) ()
strict-painting n {s₀ = s₀} g u i {p} {s k} σ (s q) Hq (s r) Hr T D E ε ω d (l , e) =
  pairᴴ {Q = λ x l →
          Dom (painting (num p +1) (num k) s₀ (D .pre .pre) (D .pre .fil) (x , l))}
        (strict-frame n g σ (s q) Hq (s r) Hr (past u (num p)) h T D ε ω d)
        (strict-layer n g σ q Hq r Hr (past u (num p)) h (coh-frame u (num p)) (i σ)
          T D ε ω d l)
        (strict-painting n g u i (shift σ) q Hq r Hr T D E ε ω (d , l) e)
  where h = strict-past σ u i

strict-layer z g σ q Hq r Hr c h a i T D ε ω d l = heq
strict-layer (s n) {S , s₋} {s₀} {t} ((g ,ˢ g₀) ,ˢ gₜ) {p} {k} σ q Hq r Hr
             c h a i T D ε ω d l =
  extᴴ ext
    {B = λ x θ → Dom (painting (num p) (num k) s₋ (D .pre .pre .pre) (D .pre .pre .fil)
      (restr-frame (num p) (num k) (past s₀ (num p)) (D .pre .pre) 0 tt θ x))}
    (strict-frame (s n) ((g ,ˢ g₀) ,ˢ gₜ) σ (s q) Hq (s r) Hr c h T D ε ω d)
    λ θ →
    substᵉ-strict _ (gₜ σ⁻ q Hq z tt T (D .pre) ε θ _) _
    ▷ conᴴ (restr-painting (num p) (num k) s₀ (D .pre .pre) (D .pre .fil) (num q) Hq ε)
        (backwards (i r (Hr ↕ ↑ Hq) z tt T D ω θ d))
        (substᵉ-strict _ (i r (Hr ↕ ↑ Hq) z tt T D ω θ d) _)
    ▷ strict-painting n (g ,ˢ g₀) t gₜ σ⁻ q Hq r Hr T (D .pre) (D .fil) ε ω _ (l θ)
    ▷ revᴴ (substᵉ-strict _ (gₜ σ⁻ r (Hr ↕ Hq) z tt T (D .pre) ω θ _) _
      ▷ conᴴ (restr-painting (num p) (num k) s₀ (D .pre .pre) (D .pre .fil) (num r)
                (Hr ↕ Hq) ω)
          (backwards (i (s q) Hq z tt T D ε θ d))
          (substᵉ-strict _ (i (s q) Hq z tt T D ε θ d) _))
  where σ⁻ = drop σ
```

## Functions with given values at ranks

We need inner functions with prescribed values at finitely many ranks. Both of the following are defined by recursion on a rank. The function `below k f` is defined on the inner numbers up to `num k` and agrees with `f` at every rank. The function `replace k a f` takes the value `a` at `num k` and agrees with `f` elsewhere.

```agda
private
  below : (k : Rank) {A : (i : ℕ) → .(i ≤ num k) → Set₁} →
          ((i : Rank) .(H : num i ≤ num k) → A (num i) H) → (i : ℕ) .(H : i ≤ num k) → A i H
  below k f zero H = f z tt
  below (s k) f (suc i) H = below k (λ j → f (s j)) i H

  below-β : (k : Rank) {A : (i : ℕ) → .(i ≤ num k) → Set₁}
            (f : (i : Rank) .(H : num i ≤ num k) → A (num i) H)
            (i : Rank) .(H : num i ≤ num k) → below k {A} f (num i) H == f i H
  below-β k f z H = eq
  below-β (s k) f (s i) H = below-β k (λ j → f (s j)) i H

  replace : (A : ℕ → Set₁) (k : Rank) → A (num k) → (∀ i → A i) → ∀ i → A i
  replace A z a f zero = a
  replace A z a f (suc i) = f (suc i)
  replace A (s k) a f zero = f zero
  replace A (s k) a f (suc i) = replace (λ j → A (suc j)) k a (λ j → f (suc j)) i

  replace-β : (A : ℕ → Set₁) (k : Rank) (a : A (num k)) (f : ∀ i → A i) →
              replace A k a f (num k) == a
  replace-β A z a f = eq
  replace-β A (s k) a f = replace-β (λ j → A (suc j)) k a (λ j → f (suc j))
```

## The next stream

A stream of face identities also has entries at positions that no boundary of the prefix reaches. There we use a default choice of identities.

```agda
Default : Set₁
Default = {n : ℕ} (S : Store n) (p : ℕ) (c : Past S p) → coh-frame-type S p c
```

The Leibniz principle provides such a choice, because every type of identities is [contractible](/Bonak/Parametricity/ContractibleCoherence.lagda.md#contracting-the-stream).

```agda
canonical : Leibniz → Default
canonical l S p c = fst (CanonicalChoices.contractAt V (preimage l) S p c)
```

At a position `p + k ⇒ n`, the strict equations give the identities for all ranks `r ≤ q ≤ k`, and these are the only ones that differ from the default.

```agda
module Next (default : Default) (n : Rank)
            {S : Store (num n)} {s₀ : Choices S} {t : Choices (S , s₀)}
            (g : StrictStore (s (s n)) ((S , s₀) , t)) where
  private
    Sₜ : Store (num n +2)
    Sₜ = (S , s₀) , t
    open Chain.Stream

  module _ {p k : Rank} (σ : p + k ⇒ n) (c : Past Sₜ (num p)) (h : StrictPast σ c) where
    private
      At : (k q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) → Set₁
      At k q Hq r Hr =
        (T : Universe) (D : Pre T Sₜ) (ε ω : Dom T) (d : Dom (frame (num p) (k +2) c D)) →
        restr-frame (num p) k (past t (num p)) (D .pre) q Hq ε
          (restr-frame (num p) (k +1) c D r (Hr ↕ ↑ Hq) ω d)
        ≡ᵉ restr-frame (num p) k (past t (num p)) (D .pre) r (Hr ↕ Hq) ω
             (restr-frame (num p) (k +1) c D (q +1) Hq ε d)

      Row : (k q : ℕ) .(Hq : q ≤ k) → Set₁
      Row k q Hq = (r : ℕ) .(Hr : r ≤ q) → At k q Hq r Hr

      Table : ℕ → Set₁
      Table k = (q : ℕ) .(Hq : q ≤ k) → Row k q Hq

      entry : (q : Rank) .(Hq : num q ≤ num k) (r : Rank) .(Hr : num r ≤ num q) →
              At (num k) (num q) Hq (num r) Hr
      entry q Hq r Hr T D ε ω d = path (strict-frame n g σ q Hq r Hr c h T D ε ω d)

      row : (q : Rank) .(Hq : num q ≤ num k) → Row (num k) (num q) Hq
      row q Hq = below q {At (num k) (num q) Hq} (entry q Hq)

      table : Table (num k)
      table = below k {Row (num k)} row

    identity : coh-frame-type Sₜ (num p) c
    identity = replace Table k table (default Sₜ (num p) c)

    private
      Reflexive : (q : Rank) .(Hq : num q ≤ num k) (r : Rank) .(Hr : num r ≤ num q) →
                  At (num k) (num q) Hq (num r) Hr → SSet₁
      Reflexive q Hq r Hr f =
        (T : Universe) (D : Pre T Sₜ) (ε ω : Dom T)
        (d : Dom (frame (num p) (num k +2) c D)) → IsPath (f T D ε ω d)

    strict-identity : StrictIdentity σ c identity
    strict-identity q Hq r Hr =
      along (λ f → Reflexive q Hq r Hr (f (num q) Hq (num r) Hr))
        (rev (replace-β Table k table (default Sₜ (num p) c)))
        (along (λ f → Reflexive q Hq r Hr (f (num r) Hr))
          (rev (below-β k {Row (num k)} row q Hq))
          (along (Reflexive q Hq r Hr)
            (rev (below-β q {At (num k) (num q) Hq} (entry q Hq) r Hr))
            (λ T D ε ω d → path-isPath (strict-frame n g σ q Hq r Hr c h T D ε ω d))))
```

The stream has these identities at `p = 0, …, n` and the default ones afterwards. We define it by recursion on `k`, which decreases as `p` increases.

```agda
  from : {p k : Rank} (σ : p + k ⇒ n) (c : Past Sₜ (num p)) → StrictPast σ c →
         Identities.Stream Sₜ (num p) c
  choose (from σ c h) = identity σ c h
  later (from {k = z} σ c h) = Identities.fill Sₜ (default Sₜ) _ _
  later (from {k = s k} σ c h) =
    from (shift σ) (c , identity σ c h) (h ,ˢ strict-identity σ c h)

  stream : Choices Sₜ
  stream = from start tt* ttˢ
```

After `p` steps the remaining stream is again of the form `from`, which shows that its next identity is strict.

```agda
  data Reached {p k : Rank} (σ : p + k ⇒ n) :
       Σ (Past Sₜ (num p)) (Identities.Stream Sₜ (num p)) → SSet₁ where
    reached : (c : Past Sₜ (num p)) (h : StrictPast σ c) → Reached σ (c , from σ c h)

  reach : {p k : Rank} (σ : p + k ⇒ n) → Reached σ (Identities.scan Sₜ stream (num p))
  reach start = reached tt* ttˢ
  reach (shift σ) = advance (reach σ)
    where
    advance : ∀ {w} → Reached σ w →
              Reached (shift σ) ((fst w , choose (snd w)) , later (snd w))
    advance (reached c h) = reached (c , identity σ c h) (h ,ˢ strict-identity σ c h)

  strict-stream : StrictChoices (s (s n)) Sₜ stream
  strict-stream σ = first (reach σ)
    where
    first : ∀ {w} → Reached σ w → StrictIdentity σ (fst w) (choose (snd w))
    first (reached c h) = strict-identity σ c h
```

At length one the identities are trivial.

```agda
next-choices : Default → (n : Rank) (S : Store (num n)) (u : Choices S) →
               StrictStore (s n) (S , u) → Choices (S , u)
next-choices default z S u g = Identities.fill (S , u) (λ _ _ → tt*) 0 tt*
next-choices default (s n) (S , s₀) t g = Next.stream default n g

strict-choices : (default : Default) (n : Rank) (S : Store (num n)) (u : Choices S)
                 (g : StrictStore (s n) (S , u)) →
                 StrictChoices (s n) (S , u) (next-choices default n S u g)
strict-choices default z S u g = ttˢ
strict-choices default (s n) (S , s₀) t g = Next.strict-stream default n g
```

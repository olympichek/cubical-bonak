# Contractibility of face identities

Under [Leibniz equality](/Bonak/Parametricity/Leibniz.lagda.md), the face identities stored in the [ν-type tower](/Bonak/Parametricity/νType.lagda.md#the-coinductive-tower) form a contractible type at every prefix. The [comparison theorem](#the-comparison-theorem) removes these choices from the entire tower. The key step is to [fill a hexagon of sections](#closing-the-global-hexagon) using rigidity.

```agda
{-# OPTIONS --no-require-unique-meta-solutions --termination-depth=4 #-}
module Bonak.Parametricity.ContractibleCoherence where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prefix
open Snoc
open import Bonak.Lib.LeProp
open import Bonak.Parametricity.Universe using (Class)
open import Bonak.Lib.Equiv using (_≃_; equiv; iso; compEquiv; isContr;
  ua; ua-ungluePath; pathToEquiv)
open import Bonak.Lib.Sigma using (Σ-iso)
open import Bonak.Lib.Identity using (Between; substBetween)
open import Bonak.Lib.Rigidity using (Rigid; rigidΣ; fibreRigid; pathProp)
import Bonak.Lib.Equiv as Eq

import Bonak.Parametricity.νType as Nu
import Bonak.Parametricity.Leibniz as Law
open Law using (Leibniz; SplitLeibniz; preimage; Names; names; N; disc;
  extra; none)
open import Bonak.Lib.Truncation using (isProp; isProp→PathP; isSet⊤; isSetℕ)
open import Bonak.Truncations.Coherence.Hexagon using (Hexagon; hexagon; isProp→Hexagon;
  cohLayerP)
```

## The reference equations

The following mutual block constructs the reference operations and their rigidity proofs together. The prefixes, labels and boundaries belong to the universe of a class `V`, and the clauses are those of the ν-type tower with `coh-frame` computed.

```agda
module Computed (V : Class) (law : SplitLeibniz) where
  open Class V
  open Law.Within V using (Arg; select; module Weaken; module Row)

  Pre : (T : Universe) → ℕ → Set₁
  Fil : (T : Universe) → {n : ℕ} → Pre T n → Set₁

  Pre T zero = Unit*
  Pre T (suc n) = Snoc (Pre T n) (Fil T {n})

  nil : (T : Universe) → Pre T 0
  nil T = tt*

  frame : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T n) → Universe
  Fil T D = (p : ℕ) → Dom (frame T p 0 D) → Universe

  painting : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T n) (E : Fil T D)
             (d : Dom (frame T p k D)) → Universe

  layer : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T n)
          (d : Dom (frame T p (k +1) D)) → Universe

  restr-frame : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T (n +1))
                (q : ℕ) .(Hq : q ≤ k) (ε : Dom T)
                (d : Dom (frame T p (k +1) D))
                → Dom (frame T p k (D .pre))

  restr-painting : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T (n +1)) (E : Fil T D)
                   (q : ℕ) .(Hq : q ≤ k) (ε : Dom T)
                   (d : Dom (frame T p (k +1) D))
                   (c : Dom (painting T p (k +1) D E d))
                   → Dom (painting T p k (D .pre) (D .fil)
                             (restr-frame T p k D q Hq ε d))

  restr-layer : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T (n +1))
                (q : ℕ) .(Hq : q ≤ k) (ε : Dom T)
                (d : Dom (frame T p (k +2) D))
                (l : Dom (layer T p (k +1) D d))
                → Dom (layer T p k (D .pre)
                          (restr-frame T p (k +1) D (q +1) Hq ε d))

  coh-frame : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T (n +2))
              (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : Dom T)
              (d : Dom (frame T p (k +2) D))
              → restr-frame T p k (D .pre) q Hq ε
                  (restr-frame T p (k +1) D r (Hr ↕ ↑ Hq) ω d)
                ≡ restr-frame T p k (D .pre) r (Hr ↕ Hq) ω
                    (restr-frame T p (k +1) D (q +1) Hq ε d)

  coh-painting : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T (n +2)) (E : Fil T D)
                 (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : Dom T)
                 (d : Dom (frame T p (k +2) D))
                 (c : Dom (painting T p (k +2) D E d))
                 → PathP (λ i → Dom (painting T p k (D .pre .pre) (D .pre .fil)
                            (coh-frame T p k D q Hq r Hr ε ω d i)))
                     (restr-painting T p k (D .pre) (D .fil) q Hq ε _
                        (restr-painting T p (k +1) D E r (Hr ↕ ↑ Hq) ω d c))
                     (restr-painting T p k (D .pre) (D .fil) r (Hr ↕ Hq) ω _
                        (restr-painting T p (k +1) D E (q +1) Hq ε d c))

  coh-layer : (T : Universe) → {n : ℕ} (p k : ℕ) (D : Pre T (n +2))
              (q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q) (ε ω : Dom T)
              (d : Dom (frame T p (k +3) D))
              (l : Dom (layer T p (k +2) D d))
              → PathP (λ i → Dom (layer T p k (D .pre .pre)
                         (coh-frame T p (k +1) D (q +1) Hq (r +1) Hr ε ω d i)))
                  (restr-layer T p k (D .pre) q Hq ε _
                     (restr-layer T p (k +1) D r (Hr ↕ ↑ Hq) ω d l))
                  (restr-layer T p k (D .pre) r (Hr ↕ Hq) ω _
                     (restr-layer T p (k +1) D (q +1) Hq ε d l))
```

## Computing the boundary

These are the recursive equations for the distinguished choice. Frame and painting paths pair their components directly. The only step that requires a higher filling is the construction of `coh-layer`.

```agda
  frame T zero k D = `⊤
  frame T (p +1) k D =
    `Σ (frame T p (k +1) D) (layer T p k D)

  painting T p zero D E d = E p d
  painting T p (k +1) D E d =
    `Σ (layer T p k D d) (λ l → painting T (p +1) k D E (d , l))

  layer T {zero} p k _ d = `⊤
  layer T {suc n} p k D d =
    `Π (Dom T) (λ ε → painting T p k (D .pre) (D .fil) (restr-frame T p k D 0 tt ε d))

  restr-frame T zero k D q Hq ε d = tt
  restr-frame T (p +1) k D q Hq ε (d , l) =
    restr-frame T p (k +1) D (q +1) Hq ε d ,
    restr-layer T p k D q Hq ε d l

  restr-painting T p k D _ zero _ ε _ (l , _) = l ε
  restr-painting T p zero D E (q +1) ()
  restr-painting T p (k +1) D E (q +1) Hq ε d (l , c) =
    restr-layer T p k D q Hq ε d l ,
    restr-painting T (p +1) k D E q Hq ε (d , l) c

  restr-layer T {zero} p k _ q Hq ε d l = tt
  restr-layer T {suc n} p k D₂ q Hq ε d l ω =
    subst (λ x → Dom (painting T p k (D₂ .pre .pre) (D₂ .pre .fil) x))
      (coh-frame T p k D₂ q Hq 0 tt ε ω d)
      (restr-painting T p k (D₂ .pre) (D₂ .fil) q Hq ε _ (l ω))

  coh-frame T zero k D q Hq r Hr ε ω d = refl
  coh-frame T (p +1) k D q Hq r Hr ε ω (d , l) = λ i →
    coh-frame T p (k +1) D (q +1) Hq (r +1) Hr ε ω d i ,
    coh-layer T p k D q Hq r Hr ε ω d l i

  coh-painting T p k D₂ E q Hq zero Hr ε ω d (l , c) =
    subst-filler (λ x → Dom (painting T p k (D₂ .pre .pre) (D₂ .pre .fil) x))
      (coh-frame T p k D₂ q Hq 0 tt ε ω d)
      (restr-painting T p k (D₂ .pre) (D₂ .fil) q Hq ε _ (l ω))
  coh-painting T p k D₂ E zero Hq (r +1) ()
  coh-painting T p zero D₂ E (q +1) ()
  coh-painting T p (k +1) D₂ E (q +1) Hq (r +1) Hr ε ω d (l , c) = λ i →
    coh-layer T p k D₂ q Hq r Hr ε ω d l i ,
    coh-painting T (p +1) k D₂ E q Hq r Hr ε ω (d , l) c i
```

## Predicates on sections

A section varies over a context of prefixes and a list of free labels. A predicate on total cells induces predicates on frames, paintings and layers. At a layer the predicate must hold after any renaming of the labels and selection of one entry.

```agda
  module Sections {Γ : Set₁} (A : Γ → Universe) where
    Env : Names → Set₁
    Env J = Σ[ x ∈ Γ ] (N J → Dom (A x))

    pull : {J K : Names} → (N J → N K) → Env K → Env J
    pull h (x , c) = x , λ j → c (h j)

    P : ℕ → Set₁
    P n = (x : Γ) → Pre (A x) n

    low : {n : ℕ} → P (suc n) → P n
    low D x = D x .pre

    F : {n : ℕ} → Names → ℕ → ℕ → P n → Set₁
    F J p k D = (w : Env J) → Dom (frame (A (w .fst)) p k (D (w .fst)))

    C : {n : ℕ} (J : Names) (p k : ℕ) (D : P (suc n)) → F J p k (low D) → Set₁
    C J p k D d = (w : Env J) → Dom (painting (A (w .fst)) p k
      (D (w .fst) .pre) (D (w .fst) .fil) (d w))

    L : {n : ℕ} (J : Names) (p k : ℕ) (D : P n) → F J p (k +1) D → Set₁
    L J p k D d = (w : Env J) → Dom (layer (A (w .fst)) p k (D (w .fst)) (d w))

    rf : {n : ℕ} (J : Names) (p k : ℕ) (D : P (n +1)) (q : ℕ) .(h : q ≤ k)
         (ε : N J) → F J p (k +1) D → F J p k (low D)
    rf J p k D q h ε d w = restr-frame _ p k (D (w .fst)) q h (w .snd ε) (d w)

    Pair : ∀ {n} (J : Names) (p : ℕ) (D : P (suc n)) → Set₁
    Pair J p D = Σ (F J p 0 (low D)) (C J p 0 D)

    Pred : ∀ {n} → P n → Set₂
    Pred {zero} D = Unit*
    Pred {suc n} D = Pred (low D) × ((J : Names) (p : ℕ) → Pair J p D → Set₁)

    hard : ∀ {n} (D : P n) → Pred D
    hard {zero} D = tt*
    hard {suc n} D = hard (low D) , λ J p → Rigid

    gf : {n : ℕ} (J : Names) (p k : ℕ) (D : P n) → Pred D → F J p k D → Set₁
    gc : {n : ℕ} (J : Names) (p k : ℕ) (D : P (suc n)) → Pred D → (d : F J p k (low D)) →
         C J p k D d → Set₁
    gl : {n : ℕ} (J : Names) (p k : ℕ) (D : P n) → Pred D → (d : F J p (k +1) D) →
         L J p k D d → Set₁

    gf J zero k D O d = Unit*
    gf J (suc p) k D O d = gf J p (suc k) D O (λ w → d w .fst) ×
      gl J p k D O (λ w → d w .fst) (λ w → d w .snd)

    gc J p zero D O d c = O .snd J p (d , c)
    gc J p (suc k) D O d c = gl J p k (low D) (O .fst) d (λ w → c w .fst) ×
      gc J (suc p) k D O (λ w → d w , c w .fst) (λ w → c w .snd)

    gl {zero} J p k D O d l = Unit*
    gl {suc n} J p k D O d l = (K : Names) (h : N J → N K) (t : N K) →
      gc K p k D O (rf K p k D 0 tt t (λ w → d (pull {J} {K} h w)))
        (λ w → l (pull {J} {K} h w) (w .snd t))
```

## Restriction preserves the predicates

The transport filler in `keepL` gives a path of inputs to the predicate, including its changing boundary.

```agda
    keepF : {n : ℕ} (J : Names) (p k : ℕ) (D : P (n +1)) (O : Pred D) (q : ℕ) .(h : q ≤ k)
      (ε : N J) (d : F J p (k +1) D) →
      gf J p (k +1) D O d → gf J p k (low D) (O .fst) (rf J p k D q h ε d)
    keepC : {n : ℕ} (J : Names) (p k : ℕ) (D : P (n +2)) (O : Pred D) (q : ℕ) .(h : q ≤ k)
      (ε : N J) (d : F J p (k +1) (low D)) (c : C J p (k +1) D d) →
      gc J p (k +1) D O d c → gc J p k (low D) (O .fst) (rf J p k (low D) q h ε d)
        (λ w → restr-painting _ p k (D (w .fst) .pre) (D (w .fst) .fil) q h
          (w .snd ε) (d w) (c w))
    keepL : {n : ℕ} (J : Names) (p k : ℕ) (D : P (n +1)) (O : Pred D) (q : ℕ) .(h : q ≤ k)
      (ε : N J) (d : F J p (k +2) D) (l : L J p (k +1) D d) →
      gl J p (k +1) D O d l → gl J p k (low D) (O .fst) (rf J p (k +1) D (q +1) h ε d)
        (λ w → restr-layer _ p k (D (w .fst)) q h (w .snd ε) (d w) (l w))

    keepF J zero k D O q h ε d s = tt*
    keepF J (suc p) k D O q h ε d s =
      keepF J p (suc k) D O (suc q) h ε (λ w → d w .fst) (s .fst) ,
      keepL J p k D O q h ε (λ w → d w .fst) (λ w → d w .snd) (s .snd)

    keepC J p k D O zero h ε d c s = s .fst J (λ j → j) ε
    keepC J p zero D O (suc q) ()
    keepC J p (suc k) D O (suc q) h ε d c s =
      keepL J p k (low D) (O .fst) q h ε d (λ w → c w .fst) (s .fst) ,
      keepC J (suc p) k D O q h ε (λ w → d w , c w .fst) (λ w → c w .snd) (s .snd)

    keepL {zero} J p k D O q h ε d l s = tt*
    keepL {suc n} J p k D O q h ε d l s K f t =
      transport (λ i → gc K p k (low D) (O .fst) (path i) (moved i)) start
      where
      x : F K p (k +2) D
      x w = d (pull {J} {K} f w)
      path : rf K p k (low D) q h (f ε) (rf K p (suc k) D 0 tt t x)
           ≡ rf K p k (low D) 0 tt t (rf K p (suc k) D (suc q) h (f ε) x)
      path i w = coh-frame _ p k (D (w .fst)) q h 0 tt (w .snd (f ε)) (w .snd t) (x w) i
      u : C K p (suc k) D (rf K p (suc k) D 0 tt t x)
      u w = l (pull {J} {K} f w) (w .snd t)
      moved : (i : I) → C K p k (low D) (path i)
      moved i w = subst-filler
        (λ y → Dom (painting _ p k (D (w .fst) .pre .pre) (D (w .fst) .pre .fil) y))
        (λ j → path j w)
        (restr-painting _ p k (D (w .fst) .pre) (D (w .fst) .fil) q h
          (w .snd (f ε)) (rf K p (suc k) D 0 tt t x w) (u w)) i
      start = keepC K p k D O q h (f ε) (rf K p (suc k) D 0 tt t x) u (s K f t)

    rename : {n : ℕ} (J K : Names) (a : N J → N K) (p k : ℕ) (D : P n) (O : Pred D)
             (d : F J p k D) → gf J p k D O d →
             gf K p k D O (λ w → d (pull {J} {K} a w))
    rename J K a zero k D O d s = tt*
    rename {zero} J K a (suc p) k D O d s =
      rename J K a p (suc k) D O (λ x → d x .fst) (s .fst) , tt*
    rename {suc n} J K a (suc p) k D O d s =
      rename J K a p (suc k) D O (λ x → d x .fst) (s .fst) ,
      λ M h t → s .snd M (λ j → h (a j)) t
```

## Rigidity of sections

For the predicate `hard`, each total cell is rigid. Combining this fact with rigidity of its boundary gives rigidity of its filler. An extra formal label lets us prove the statement for a whole layer.

```agda
    firmF : {n : ℕ} (J : Names) (p k : ℕ) (D : P n) (d : F J p k D) →
            gf J p k D (hard D) d → Rigid d
    firmC : {n : ℕ} (J : Names) (p k : ℕ) (D : P (suc n)) (d : F J p k (low D))
            (c : C J p k D d) → gf J p k (low D) (hard (low D)) d →
              gc J p k D (hard D) d c → Rigid c
    firmL : {n : ℕ} (J : Names) (p k : ℕ) (D : P n) (d : F J p (k +1) D)
            (l : L J p k D d) → gf J p (k +1) D (hard D) d → gl J p k D (hard D) d l → Rigid l

    firmF J zero k D d s _ = refl
    firmF J (suc p) k D d s z i j w = m i j .fst w , m i j .snd w
      where
      m = rigidΣ {Y = L J p k D}
        (firmF J p (suc k) D (λ x → d x .fst) (s .fst))
        (firmL J p k D (λ x → d x .fst) (λ x → d x .snd) (s .fst) (s .snd))
        (λ a → (λ x → z a x .fst) , (λ x → z a x .snd))

    firmC J p zero D d c g s = fibreRigid {Y = C J p 0 D} (firmF J p 0 (low D) d g) s
    firmC J p (suc k) D d c g s z i j w = m i j .fst w , m i j .snd w
      where
      m = rigidΣ {X = L J p k (low D) d}
        {Y = λ u → C J (suc p) k D (λ x → d x , u x)}
        (firmL J p k (low D) d (λ x → c x .fst) g (s .fst))
        (firmC J (suc p) k D (λ x → d x , c x .fst) (λ x → c x .snd) (g , s .fst) (s .snd))
        (λ a → (λ x → z a x .fst) , (λ x → z a x .snd))

    firmL {zero} J p k D d l g s _ = refl
    firmL {suc n} J p k D d l g s z i j (x , c) t =
      firmC K p k D (rf K p k D 0 tt (inr tt) (λ w → d (drop w)))
        (λ w → l (drop w) (w .snd (inr tt))) (keepF K p k D (hard D) 0 tt (inr tt)
          (λ w → d (drop w)) (rename J K inl p (suc k) D (hard D) d g)) (s K inl (inr tt))
        (λ a w → z a (drop w) (w .snd (inr tt))) i j (x , add)
      where
      K = extra J
      drop = pull {J} {K} inl
      add : N K → Dom (A x)
      add (inl a) = c a
      add (inr _) = t
```

## Erasing later choices

Strengthen rigidity by requiring each section to agree with its value after a change of auxiliary data. The first application will replace the last family by a terminal one.

```agda
  module Erase {Ξ : Set₁} (T : Ξ → Universe) (R : Ξ → Set₁)
    (zap : (x : Ξ) → R x → R x) where
    module A = Sections T
    open Sections {Σ Ξ R} (λ z → T (z .fst))
    lift : ∀ {n} → A.P n → P n
    lift D x = D (x .fst)
    back : (J : Names) → Env J → Env J
    back J ((x , r) , c) = (x , zap x r) , c

    fixed : ∀ {n} (D : A.P n) → Pred (lift D)
    fixed {zero} D = tt*
    fixed {suc n} D = fixed (A.low D) , λ J p u →
      Rigid u × (u ≡ ((λ w → u .fst (back J w)) , (λ w → u .snd (back J w))))

    Rf : ∀ {n} (J : Names) (p k : ℕ) (D : A.P n) → F J p k (lift D) → Set₁
    Rf J p k D d = Rigid d × (d ≡ (λ w → d (back J w)))
    Rc : ∀ {n} (J : Names) (p k : ℕ) (D : A.P (suc n))
         (d : F J p k (lift (A.low D))) → C J p k (lift D) d → Set₁
    Rc J p k D d c = Rigid c × ((r : d ≡ (λ w → d (back J w))) →
      PathP (λ i → C J p k (lift D) (r i)) c (λ w → c (back J w)))
    Rl : ∀ {n} (J : Names) (p k : ℕ) (D : A.P n)
         (d : F J p (k +1) (lift D)) → L J p k (lift D) d → Set₁
    Rl J p k D d l = Rigid l × ((r : d ≡ (λ w → d (back J w))) →
      PathP (λ i → L J p k (lift D) (r i)) l (λ w → l (back J w)))

    stableF : {n : ℕ} (J : Names) (p k : ℕ) (D : A.P n) (d : F J p k (lift D)) →
      gf J p k (lift D) (fixed D) d → Rf J p k D d
    stableC : {n : ℕ} (J : Names) (p k : ℕ) (D : A.P (suc n))
      (d : F J p k (lift (A.low D))) (c : C J p k (lift D) d) →
      gf J p k (lift (A.low D)) (fixed (A.low D)) d →
      gc J p k (lift D) (fixed D) d c → Rc J p k D d c
    stableL : {n : ℕ} (J : Names) (p k : ℕ) (D : A.P n)
      (d : F J p (k +1) (lift D)) (l : L J p k (lift D) d) →
      gf J p (k +1) (lift D) (fixed D) d →
      gl J p k (lift D) (fixed D) d l → Rl J p k D d l

    stableF J zero k D d s = (λ _ → refl) , refl
    stableF J (suc p) k D d s =
      (λ z i j w → let m = rigidΣ {Y = L J p k (lift D)} (a .fst) (b .fst)
                         (λ r → (λ x → z r x .fst) , (λ x → z r x .snd))
                   in m i j .fst w , m i j .snd w) ,
      λ i w → a .snd i w , b .snd (a .snd) i w
      where
      a = stableF J p (suc k) D (λ x → d x .fst) (s .fst)
      b = stableL J p k D (λ x → d x .fst) (λ x → d x .snd) (s .fst) (s .snd)

    stableC J p zero D d c g s =
      fibreRigid {Y = C J p 0 (lift D)} h (s .fst) ,
      λ r → subst (λ q → PathP (λ i → C J p 0 (lift D) (q i)) c (λ w → c (back J w)))
        (pathProp h (cong fst (s .snd)) r) (cong snd (s .snd))
      where h = stableF J p 0 (A.low D) d g .fst
    stableC J p (suc k) D d c g s =
      (λ z i j w → let m = rigidΣ {X = L J p k (lift (A.low D)) d}
                          {Y = λ u → C J (suc p) k (lift D) (λ x → d x , u x)}
                          (a .fst) (b .fst) (λ r → (λ x → z r x .fst) , (λ x → z r x .snd))
                   in m i j .fst w , m i j .snd w) ,
      λ r i w → a .snd r i w , b .snd (λ j x → r j x , a .snd r j x) i w
      where
      a = stableL J p k (A.low D) d (λ x → c x .fst) g (s .fst)
      b = stableC J (suc p) k D (λ x → d x , c x .fst) (λ x → c x .snd)
        (g , s .fst) (s .snd)

    stableL {zero} J p k D d l g s = (λ _ → refl) , λ _ → refl
    stableL {suc n} J p k D d l g s =
      (λ z i j w t → m .fst (λ a v → z a (drop v) (v .snd (inr tt))) i j (add w t)) ,
      λ r i w t → m .snd (λ j → rf K p k (lift D) 0 tt (inr tt)
        (λ v → r j (drop v))) i (add w t)
      where
      K = extra J
      drop = pull {J} {K} inl
      add : (w : Env J) → Dom (T (w .fst .fst)) → Env K
      add (x , f) t = x , λ { (inl a) → f a ; (inr _) → t }
      m = stableC K p k D (rf K p k (lift D) 0 tt (inr tt) (λ w → d (drop w)))
        (λ w → l (drop w) (w .snd (inr tt)))
        (keepF K p k (lift D) (fixed D) 0 tt (inr tt) (λ w → d (drop w))
          (rename J K inl p (suc k) (lift D) (fixed D) d g)) (s K inl (inr tt))
```

## Grouping cells by dimension

A layout groups all uses of one filler family into a row. A tag identifies an occurrence and specifies its label arguments. The policy on a layout requires each named occurrence to satisfy the supplied predicate.

```agda
  Scope : ℕ → Set₁
  Scope n = (T : Universe) → Pre T n → Set

  Rules : ∀ {n} → Scope n → Set₃
  Rules {n} X = {Γ : Set₁} (A : Γ → Universe) (D : Sections.P A n) → Sections.Pred A D →
      ((x : Γ) → X (A x) (D x)) → Set₂

  record Slots : Set₁ where
    constructor slots
    field
      tags : Names
      dim : N tags → ℕ
      args : N tags → Names
    Tag = N tags
    Pos : Universe → Universe
    Pos T = `Σ (`Set Tag (disc tags)) λ i → `Π (N (args i)) λ _ → T
  open Slots

  Domain : ∀ {n} → Scope n → Slots → Set₁
  Domain {n} X S = (i : Tag S) (T : Universe) (D : Pre T n) → X T D →
                    Arg (args S i) T → Dom (frame T (dim S i) 0 D)

  extend : ∀ {n} (X : Scope n) (S : Slots) → Domain X S → Scope (suc n)
  extend X S b T D =
    Σ[ x ∈ X T (D .pre) ] ((i : Tag S) (s : Arg (args S i) T) →
                           Dom (D .fil (dim S i) (b i T (D .pre) x s)))

  plus : ∀ {n} {X : Scope n} (S : Slots) (b : Domain X S) → Rules X → Rules (extend X S b)
  plus S b e A D O x = e A (Sections.low A D) (O .fst) (λ w → x w .fst) ×
    ((H : Names) (i : Tag S) (u : N (args S i) → N H) →
      O .snd H (dim S i)
        ((λ w → b i (A (w .fst)) (D (w .fst) .pre) (x (w .fst) .fst) (λ j → w .snd (u j))) ,
         (λ w → x (w .fst) .snd i (λ j → w .snd (u j)))))

  Layout : ℕ → Set₁
  Space : ∀ {n} → Layout n → Scope n
  Policy : ∀ {n} (t : Layout n) → Rules (Space t)
  Layout zero = Unit*
  Layout (suc n) = Σ[ t ∈ Layout n ] Σ[ S ∈ Slots ] Domain (Space t) S
  Space {zero} _ T D = ⊤
  Space {suc n} (t , S , b) = extend (Space t) S b
  Policy {zero} t _ _ _ _ = Unit*
  Policy {suc n} (t , S , b) = plus S b (Policy t)
```

## Changing the context

Reindexing the predicate on each total cell reindexes the policy of the whole layout. In particular, adjoining a new row preserves rigidity of all earlier selections.

```agda
  module Change {Γ Δ : Set₁} (A : Γ → Universe) (r : Δ → Γ) where
    module G = Sections A
    module H = Sections {Δ} (λ x → A (r x))
    res : ∀ {n} → G.P n → H.P n
    res D x = D (r x)
    liftR : (J : Names) → H.Env J → G.Env J
    liftR J w = r (w .fst) , w .snd
    ok : ∀ {n} (D : G.P n) → G.Pred D → H.Pred (res D) → Set₁
    ok {zero} D O P = Unit*
    ok {suc n} D O P = ok (G.low D) (O .fst) (P .fst) ×
      ((J : Names) (p : ℕ) (u : G.Pair J p D) → O .snd J p u →
        P .snd J p ((λ w → u .fst (liftR J w)) , (λ w → u .snd (liftR J w))))
    reindex : ∀ {n} (t : Layout n) (D : G.P n)
      (O : G.Pred D) (P : H.Pred (res D)) → ok D O P →
      (x : ∀ w → Space t (A w) (D w)) → Policy t A D O x →
      Policy t (λ w → A (r w)) (res D) P (λ w → x (r w))
    reindex {zero} _ D O P o x z = tt*
    reindex {suc n} (t , S , b) D O P o x z =
      reindex t (G.low D) (O .fst) (P .fst) (o .fst) (λ w → x w .fst) (z .fst) ,
      λ J i u → o .snd J (dim S i)
        ((λ w → b i (A (w .fst)) (D (w .fst) .pre) (x (w .fst) .fst) (λ j → w .snd (u j))) ,
         (λ w → x (w .fst) .snd i (λ j → w .snd (u j)))) (z .snd J i u)
```

## Rigidity in an extended layout

Vary the new family and all its inputs together. The selection lemma applies to the whole dependent pair. The internal dimension of the selected cell is a natural number, so its rigidity lets us remove that component.

```agda
  module Contexts (Index : Set₁) (arity : Index → Universe)
    (selectAt : (H J : Names) → (f : N J → N H) →
      Rigid {A = (j : Index) → Arg H (arity j) → Arg J (arity j)}
        (λ _ c x → c (f x))) where
    Ctx : ∀ {n} → Scope n → Set₁
    Ctx {n} X = Σ[ j ∈ Index ] Σ[ D ∈ Pre (arity j) n ] X (arity j) D
    module View {n : ℕ} (X : Scope n) where
      open Sections {Ctx X} (λ w → arity (fst w)) public
      prefix : P n
      prefix w = w .snd .fst

    module Raise {n : ℕ} (X : Scope n) (S : Slots) (b : Domain X S) where
      Y = extend X S b
      module A = View X
      module B = View Y
      down : Ctx Y → Ctx X
      down (T , D , x , _) = T , D .pre , x
      forget : (H : Names) → B.Env H → A.Env H
      forget H (w , c) = down w , c

      module At (H : Names) where
        U : A.Env H → Universe
        U w = Pos S (arity (w .fst .fst))
        Z : A.Env H → Universe
        Z w = `Σ (`Set ℕ isSetℕ) λ p → frame (arity (w .fst .fst)) p 0 (A.prefix (w .fst))
        elt : (w : A.Env H) → Dom (U w) → Dom (Z w)
        elt ((T , D , x) , c) (i , t) = dim S i , b i (arity T) D x t

        expand : (w : A.Env H) (F : Dom (Z w) → Universe)
          (a : (s : Dom (U w)) → Dom (F (elt w s))) → B.Env H
        expand ((T , D , x) , c) F a =
          (T , snoc D (λ p d → F (p , d)) , x , (λ i t → a (i , t))) , c

        old : (P : A.Env H → Set) (u : ∀ w → P w) → Rigid u →
          Rigid {A = ∀ w → P (forget H w)} (λ w → u (forget H w))
        old P u h p i j ((T , snoc D E , x , a) , c) =
          Weaken.weaken (λ w → Dom (Z w)) (λ w → Dom (U w)) elt P u law h
            (λ m w F v → p m (expand w F v))
            i j ((T , D , x) , c) (λ z → E (z .fst) (z .snd)) (λ z → a (z .fst) (z .snd))

        module Field (i : Tag S) (f : N (args S i) → N H) where
          pos : (w : A.Env H) → Dom (U w)
          pos w = i , λ j → w .snd (f j)

          chosen : B.Pair H (dim S i) B.prefix
          chosen = (λ w → b i (arity (w .fst .fst)) (w .fst .snd .fst .pre)
                         (w .fst .snd .snd .fst) (λ j → w .snd (f j))) ,
                   (λ w → w .fst .snd .snd .snd i (λ j → w .snd (f j)))

          full : (w : B.Env H) → Set
          full ((T , D , _) , _) =
            Σ[ z ∈ Z' (arity T) (D .pre) ] Dom (D .fil (z .fst) (z .snd))
            where Z' : (T : Universe) → Pre T n → Set
                  Z' T D = Σ[ p ∈ ℕ ] Dom (frame T p 0 D)

          embed : B.Pair H (dim S i) B.prefix → (w : B.Env H) → full w
          embed u w = (dim S i , u .fst w) , u .snd w

          total : Rigid pos → Rigid (embed chosen)
          total h p k j ((T , snoc D E , x , a) , c) =
            Row.projection Z U elt pos law h (λ m w F v → p m (expand w F v))
              k j ((T , D , x) , c) (λ z → E (z .fst) (z .snd)) (λ z → a (z .fst) (z .snd))

          result : Rigid pos → Rigid chosen
          result h = fibreRigid {Y = ψ} (λ p a j w →
            isSetℕ _ _ (λ k → p k w) refl a j) fullH
            where
            ψ : (B.Env H → ℕ) → Set₁
            ψ r = Σ[ d ∈ ((w : B.Env H) →
              Dom (frame (arity (w .fst .fst)) (r w) 0 (B.prefix (w .fst) .pre))) ]
              ((w : B.Env H) → Dom (B.prefix (w .fst) .fil (r w) (d w)))
            u : Σ _ ψ
            u = (λ _ → dim S i) , chosen
            fullH : Rigid u
            fullH p a j =
              (λ w → m a j w .fst .fst) , (λ w → m a j w .fst .snd) , (λ w → m a j w .snd)
              where
              m = total h (λ k w → (p k .fst w , p k .snd .fst w) , p k .snd .snd w)

        posH : (i : Tag S) (f : N (args S i) → N H) →
          Rigid {A = (w : A.Env H) → Arg (args S i) (arity (w .fst .fst))}
            (λ (w : A.Env H) j → w .snd (f j)) →
          Rigid (Field.pos i f)
        posH i f h p m j w = q m j .fst w , q m j .snd w
          where
          q = rigidΣ {X = A.Env H → Tag S}
                {Y = λ t → (w : A.Env H) → Arg (args S (t w)) (arity (w .fst .fst))}
                  {x = λ _ → i}
                (λ u r s x → disc (tags S) _ _ (λ k → u k x) refl r s) h
                (λ k → (λ x → p k x .fst) , (λ x → p k x .snd))

    module Step {n : ℕ} (X : Scope n) (S : Slots) (b : Domain X S) where
      open Raise X S b
      module M = Change {Ctx X} {Ctx Y} (λ w → arity (fst w)) down
      good : ∀ {m} (D : A.P m) → M.ok D (A.hard D) (B.hard (M.res D))
      good {zero} D = tt*
      good {suc m} D = good (A.low D) , q
        where
        q : (H : Names) (p : ℕ) (u : A.Pair H p D) (h : Rigid u) →
          Rigid {A = B.Pair H p (M.res D)} ((λ w → u .fst (forget H w)) ,
            (λ w → u .snd (forget H w)))
        q H p u h k i j =
          (λ w → v i j w .fst) , (λ w → v i j w .snd)
          where
          v = At.old H
            (λ w → Σ (Dom (frame (arity (w .fst .fst)) p 0 (D (w .fst) .pre)))
              λ d → Dom (D (w .fst) .fil p d))
            (λ w → u .fst w , u .snd w)
            (λ a r s w → let t = h (λ m → (λ y → a m y .fst) , (λ y → a m y .snd)) r s
                         in t .fst w , t .snd w)
            (λ r w → k r .fst w , k r .snd w)

    labels : ∀ {n} (t : Layout n) → (H J : Names)
      (f : N J → N H) → Rigid {A = (w : View.Env (Space t) H) → Arg J (arity (w .fst .fst))}
        (λ w j → w .snd (f j))
    labels {zero} _ H J f k i j ((T , _ , _) , c) =
      selectAt H J f (λ r V u → k r ((V , tt* , tt) , u)) i j T c
    labels {suc n} (t , S , b) H J f =
      Raise.At.old (Space t) S b H (λ w → Arg J (arity (w .fst .fst)))
        (λ w j → w .snd (f j)) (labels t H J f)

    accepted : ∀ {n} (t : Layout n) →
      Policy t {Ctx (Space t)} (λ w → arity (fst w)) (View.prefix (Space t))
        (View.hard (Space t) (View.prefix (Space t))) (λ w → w .snd .snd)
    accepted {zero} _ = tt*
    accepted {suc n} (t , S , b) =
      M.reindex t A.prefix (A.hard A.prefix) (B.hard (B.low B.prefix))
        (Step.good X S b A.prefix) (λ w → w .snd .snd) (accepted t) ,
      λ H i f → At.Field.result H i f (At.posH H i f (labels t H (args S i) f))
      where
      X = Space t
      open Raise X S b
      module M = Change {Ctx X} {Ctx Y} (λ w → arity (fst w)) down

  open Contexts Universe (λ T → T) (λ H J → select H J law) public
```

## Projecting to a prefix

A cut specifies which suffix to forget. A cover packs a layout into the requested input type and supplies a section of packing. Packing must preserve the predicates on cells.

```agda
  Projection : ℕ → ℕ → Set₁
  Projection n m = (T : Universe) → Pre T n → Pre T m

  data Cut : ∀ {n m} → Projection n m → Set₁ where
    here : ∀ {n} → Cut {n} {n} (λ T D → D)
    under : ∀ {n m} {π : Projection n m} → Cut π →
            Cut {suc n} {m} (λ T D → π T (D .pre))

  module Project {Γ : Set₁} (A : Γ → Universe) where
    open Sections A
    sub : ∀ {n m} (π : Projection n m) → P n → P m
    sub π D x = π (A x) (D x)
    take : ∀ {n m} {π : Projection n m} → Cut π → (D : P n) → Pred D → Pred (sub π D)
    take here D O = O
    take (under c) D O = take c (low D) (O .fst)

  Map : ∀ {n} → Scope n → Scope n → Set₁
  Map {n} X Y = (T : Universe) (D : Pre T n) → X T D → Y T D

  Pres : ∀ {n} {X Y : Scope n} → Rules X → Rules Y → Map X Y → Set₂
  Pres a b f = ∀ {Γ} (A : Γ → Universe) D O x → a A D O x →
     b A D O (λ v → f (A v) (D v) (x v))
```

A cell is a new family of inputs indexed by a list of free labels.

```agda
  module Cell {n m : ℕ} {π : Projection n (suc m)} (c : Cut π)
              {X : Scope n} (e : Rules X) (H : Names) (p : ℕ) where
    Boundary = (T : Universe) (D : Pre T n) → X T D → Arg H T →
      Dom (frame T p 0 (π T D .pre))
    Good : Boundary → Set₂
    Good d = ∀ {Γ} (A : Γ → Universe) D O x → e A D O x →
      Sections.gf A H p 0 (Sections.low A (Project.sub A π D)) (Project.take A c D O .fst)
        (λ w → d (A (w .fst)) (D (w .fst)) (x (w .fst)) (w .snd))
    module _ (d : Boundary) where
      Val : (T : Universe) (D : Pre T n) → X T D → Set
      Val T D x = (u : Arg H T) → Dom (π T D .fil p (d T D x u))
      Out : Scope n
      Out T D = Σ (X T D) (Val T D)
      ok : Rules Out
      ok A D O x = e A D O (λ w → x w .fst) ×
        ((K : Names) (f : N H → N K) → Project.take A c D O .snd K p
          ((λ w → d (A (w .fst)) (D (w .fst)) (x (w .fst) .fst) (λ j → w .snd (f j))) ,
           (λ w → x (w .fst) .snd (λ j → w .snd (f j)))))

  Cover : ∀ {n} {X : Scope n} → Rules X → Set₂
  Cover {n} {X} e =
    Σ[ t ∈ Layout n ] Σ[ f ∈ Map (Space t) X ] Σ[ g ∈ Map X (Space t) ]
      (((T : Universe) (D : Pre T n) (x : X T D) → f T D (g T D x) ≡ x) ×
       Pres {X = Space t} {Y = X} (Policy t) e f)

  cover : ∀ {n} {X : Scope n} {e : Rules X} (t : Layout n) (f : Map (Space t) X)
    (g : Map X (Space t)) →
          (∀ T D x → f T D (g T D x) ≡ x) → Pres {X = Space t} {Y = X} (Policy t) e f →
          Cover {X = X} e
  cover t f g h s = t , f , g , h , s
```

## Moving a cell past a later family

Replacing the last family by unit leaves the earlier boundary unchanged up to a path. This lets us insert the cell in a shorter layout, then restore the last family.

```agda
  module Collapse {n : ℕ} (t : Layout n)
    (S : Slots) (b : Domain (Space t) S) where
    X = Space t
    e = Policy t
    open Raise X S b
    R : Ctx X → Set₁
    R (T , D , x) = Σ[ E ∈ Fil T D ] ((i : Tag S) (s : Arg (args S i) T) →
                                     Dom (E (dim S i) (b i T D x s)))
    terminal : (w : Ctx X) → R w
    terminal w = (λ _ _ → `⊤) , (λ _ _ → tt)
    module Z = Erase {Ctx X} fst R (λ w _ → terminal w)
    Ω = Σ (Ctx X) R
    module M = Change {Ctx X} {Ω} fst fst
    module C = Sections {Ω} (λ w → w .fst .fst)

    packR : Ω → Ctx Y
    packR ((T , D , x) , E , v) = T , snoc D E , x , v
    unpackR : Ctx Y → Ω
    unpackR (T , D , x , v) = (T , D .pre , x) , D .fil , v

    good : ∀ {m} (D : A.P m) → M.ok D (A.hard D) (Z.fixed D)
    good {zero} D = tt*
    good {suc m} D = good (A.low D) , λ H p u h →
      (λ k i j →
        let r = hard H p u h (λ l v → k l .fst v , k l .snd v) i j
        in (λ w → r w .fst) , λ w → r w .snd) , refl
      where
      hard : (H : Names) (p : ℕ) (u : A.Pair H p D) (h : Rigid u) →
        Rigid {A = (w : C.Env H) →
                 Σ (Dom (frame (w .fst .fst .fst) p 0 (D (w .fst .fst) .pre)))
                   λ d → Dom (D (w .fst .fst) .fil p d)}
          (λ (w : C.Env H) → u .fst (w .fst .fst , w .snd) , u .snd (w .fst .fst , w .snd))
      hard H p u h k i j w =
        let m = Step.good X S b D .snd H p u h
                  (λ l → (λ v → k l (unpackR (v .fst) , v .snd) .fst) ,
                         (λ v → k l (unpackR (v .fst) , v .snd) .snd)) i j
        in m .fst (packR (w .fst) , w .snd) , m .snd (packR (w .fst) , w .snd)

    comm : ∀ {i j} {π : Projection i j} (c : Cut π) (D : A.P i) →
      Project.take {Ω} (λ w → w .fst .fst) c (Z.lift D) (Z.fixed D)
        ≡ Z.fixed (Project.sub fst π D)
    comm here D = refl
    comm (under c) D = comm c (A.low D)

    cur : C.P (suc n)
    cur w = B.prefix (packR w)

    fixed : C.Pred cur
    fixed = Z.fixed A.prefix , λ _ _ _ → Unit*

    valid : plus S b e {Ω} (λ w → w .fst .fst) cur fixed (λ w → packR w .snd .snd)
    valid = M.reindex t A.prefix (A.hard A.prefix) (Z.fixed A.prefix)
      (good A.prefix) (λ w → w .snd .snd) (accepted t) , λ _ _ _ → tt*

    module Boundary {m} {π : Projection n (suc m)} (c : Cut π)
      (H : Names) (p : ℕ) where
      module Top = Cell (under c) {Y} (plus S b e) H p
      module Low = Cell c {X} e H p
      bot : Top.Boundary → Low.Boundary
      bot d T D x = d T (snoc D (λ _ _ → `⊤)) (x , λ _ _ → tt)
      raise : Low.Boundary → Top.Boundary
      raise d T D x = d T (D .pre) (x .fst)

      smaller : (d : Top.Boundary) → Top.Good d → Low.Good (bot d)
      smaller d h G D O x g = h G (λ w → snoc (D w) (λ _ _ → `⊤))
        (O , λ _ _ _ → Unit*) (λ w → x w , λ _ _ → tt) (g , λ _ _ _ → tt*)

      independent : (d : Top.Boundary) → Top.Good d → d ≡ raise (bot d)
      independent d h j T (snoc D E) (x , v) l =
        proof j (((T , D , x) , E , v) , l)
        where
        I₀ = Project.sub {Ctx X} fst π A.prefix
        Q = A.low I₀
        input : C.F H p 0 (Z.lift Q)
        input w = d _ (cur (w .fst)) (packR (w .fst) .snd .snd) (w .snd)
        check = h {Ω} (λ w → w .fst .fst) cur fixed (λ w → packR w .snd .snd) valid
        proof = Z.stableF H p 0 Q input
          (subst (λ o → C.gf H p 0 (Z.lift Q) (o .fst) input)
            (comm c A.prefix) check) .snd

  module _ {n : ℕ} {X Y : Scope n} {e : Rules X} {a : Rules Y} where
    via : (f : Map Y X) (g : Map X Y) → (∀ T D x → f T D (g T D x) ≡ x) →
      Pres a e f → Cover a → Cover e
    via f g h s v = cover {X = X} {e = e} (fst v)
      (λ T D x → f T D ((v .snd .fst) T D x)) (λ T D y → (v .snd .snd .fst) T D (g T D y))
      (λ T D x → cong (f T D) ((v .snd .snd .snd .fst) T D (g T D x)) ∙ h T D x)
      λ A D O x z → s A D O _ ((v .snd .snd .snd .snd) A D O x z)

  module _ {n : ℕ} {X : Scope n} {e : Rules X} where
    grow : (S : Slots) (b : Domain X S) → Cover e → Cover {X = extend X S b} (plus S b e)
    grow S b v = cover {X = extend X S b} {e = plus S b e} ((fst v) , S , b') f g h
      (λ A D O x z → (v .snd .snd .snd .snd) A
        (Sections.low A D) (O .fst) (λ w → x w .fst) (z .fst) , z .snd)
      where
      b' : Domain ((Space (fst v))) S
      b' i T D x = b i T D ((v .snd .fst) T D x)
      f : Map (extend ((Space (fst v))) S b') (extend X S b)
      f T D (x , u) = (v .snd .fst) T (D .pre) x , u
      B : (T : Universe) (D : Pre T (suc n)) → X T (D .pre) → Set
      B T D x = (i : Tag S) (s : Arg (args S i) T) →
        Dom (D .fil (dim S i) (b i T (D .pre) x s))
      g : Map (extend X S b) (extend ((Space (fst v))) S b')
      g T D (x , u) = (v .snd .snd .fst) T (D .pre) x ,
        subst (B T D) (sym ((v .snd .snd .snd .fst) T (D .pre) x)) u
      h : ∀ T D x → f T D (g T D x) ≡ x
      h T D (x , u) i = (v .snd .snd .snd .fst) T (D .pre) x i ,
        subst-filler (B T D) (sym ((v .snd .snd .snd .fst) T (D .pre) x)) u (~ i)
```

## Inserting in the last row

A new occurrence contributes one tag with its own dimension and free labels. The section equation follows by projecting back the old entries and the new entry.

```agda
  module Join {n} (t : Layout n) (S : Slots) (b : Domain (Space t) S)
              (H : Names) (p : ℕ) where
    X = Space t
    e = Policy t
    module A = Cell here {extend X S b} (plus S b e) H p
    new : Slots
    new = slots (extra (tags S))
      (λ { (inl i) → dim S i ; (inr _) → p })
      (λ { (inl i) → args S i ; (inr _) → H })
```

The boundary of a top cell is independent of its own family.

```agda
    module C = Collapse t S b
    module V = View X
    open C using (Ω; module Z; packR; cur; fixed; valid)
    bot : A.Boundary → (T : Universe) (D : Pre T n) → X T D → Arg H T → Dom (frame T p 0 D)
    bot d T D x = d T (snoc D (λ _ _ → `⊤)) (x , λ _ _ → tt)
    canonical : A.Boundary → A.Boundary
    canonical d T D w = bot d T (D .pre) (w .fst)
    independent : (d : A.Boundary) → A.Good d → d ≡ canonical d
    independent d h j T (snoc D E) (x , v) l =
      proof j (((T , D , x) , E , v) , l)
      where
      input : C.C.F H p 0 (Z.lift V.prefix)
      input w = d _ (cur (w .fst)) (packR (w .fst) .snd .snd) (w .snd)
      check = h {Ω} (λ w → w .fst .fst) cur fixed (λ w → packR w .snd .snd) valid
      proof = Z.stableF H p 0 V.prefix input check .snd

    normal : (d : A.Boundary) → Cover {X = A.Out (canonical d)} (A.ok (canonical d))
    normal d = cover {X = A.Out (canonical d)} {e = A.ok (canonical d)}
      (t , new , b') f g (λ _ _ _ → refl)
      λ A D O x z → (z .fst , (λ K i u → z .snd K (inl i) u)) ,
                       λ K u → z .snd K (inr tt) u
      where
      b' : Domain X new
      b' (inl i) = b i
      b' (inr _) = bot d
      f : Map (extend X new b') (A.Out (canonical d))
      f T D (x , a) = (x , λ i → a (inl i)) , a (inr tt)
      g : Map (A.Out (canonical d)) (extend X new b')
      g T D ((x , a) , v) = x , λ { (inl i) → a i ; (inr _) → v }

  insert : ∀ {n m} {π : Projection n (suc m)} (c : Cut π)
    (t : Layout n) (H : Names) (p : ℕ) →
    let module U = Cell c {Space t} (Policy t) H p
    in (d : U.Boundary) → U.Good d → Cover {X = U.Out d} (U.ok d)
  insert here (t , S , b) H p d h = subst (λ u → Cover {X = A.Out u} (A.ok u))
    (sym (independent d h)) (normal d)
    where open Join t S b H p
  insert (under c) (t , S , b) H p d h =
    subst (λ u → Cover {X = Top.Out u} (Top.ok u)) (sym (independent d h))
      (via {e = Top.ok (raise d₀)} {a = plus S b' (Low.ok d₀)} f g (λ _ _ _ → refl)
        (λ _ _ _ _ z → ((z .fst .fst , z .snd) , z .fst .snd))
        (grow {e = Low.ok d₀} S b' (insert c t H p d₀ (smaller d h))))
    where
    open Collapse.Boundary t S b c H p
    d₀ = bot d
    b' : Domain (Low.Out d₀) S
    b' i T D w = b i T D (w .fst)
    f : Map (extend (Low.Out d₀) S b') (Top.Out (raise d₀))
    f T D ((x , v) , a) = (x , a) , v
    g : Map (Top.Out (raise d₀)) (extend (Low.Out d₀) S b')
    g T D ((x , a) , v) = (x , v) , a

  module _ {n} {X : Scope n} {e : Rules X}
           (B : (T : Universe) (D : Pre T n) → X T D → Set) where
    private
      ΣX : Scope n
      ΣX T D = Σ (X T D) (B T D)

    extendCover : (v : Cover e) →
      (a : Rules ΣX) (r : Rules {n} (λ T D →
        Σ[ y ∈ (Space (fst v)) T D ] B T D ((v .snd .fst) T D y))) →
      Pres {X = λ T D → Σ[ y ∈ (Space (fst v)) T D ] B T D ((v .snd .fst) T D y)}
        {Y = ΣX} r a (λ T D y → (v .snd .fst) T D (y .fst) , y .snd) →
      Cover r → Cover a
    extendCover v a r pres =
      via {e = a} {a = r} (λ T D y → (v .snd .fst) T D (y .fst) , y .snd)
        (λ T D x → (v .snd .snd .fst) T D (x .fst) ,
          subst (B T D) (sym ((v .snd .snd .snd .fst) T D (x .fst))) (x .snd))
        (λ T D x i → (v .snd .snd .snd .fst) T D (x .fst) i ,
          subst-filler (B T D) (sym
            ((v .snd .snd .snd .fst) T D (x .fst))) (x .snd) (~ i)) pres

  addCell : ∀ {n m} {π : Projection n (suc m)} (c : Cut π)
    {X : Scope n} {e : Rules X} → Cover e → (H : Names) (p : ℕ) →
    let module U = Cell c {X} e H p
    in (d : U.Boundary) → U.Good d → Cover {X = U.Out d} (U.ok d)
  addCell c {X} {e} v H p d h =
    extendCover {X = X} {e} (U.Val d) v (U.ok d) (V.ok d')
      (λ A D O x z → (v .snd .snd .snd .snd) A D O (λ w → x w .fst) (z .fst) , z .snd)
      (insert c (fst v) H p d' (λ A D O x z → h A D O _
        ((v .snd .snd .snd .snd) A D O x z)))
    where
    module U = Cell c {X} e H p
    module V = Cell c {(Space (fst v))} (Policy (fst v)) H p
    d' : V.Boundary
    d' T D x = d T D ((v .snd .fst) T D x)
```

## Covering layers and paintings

A painting contributes its leading layer and a smaller painting. Its final cell belongs to the row determined by the cut. For a layer, add a formal label to the arguments of the painting.

```agda
  module Layer {n m} {π : Projection n m} (c : Cut π) {X : Scope n}
               (e : Rules X) (H : Names) (p k : ℕ) where
    Start = (T : Universe) (D : Pre T n) → X T D → Arg H T → Dom (frame T p (k +1) (π T D))
    Good : Start → Set₂
    Good d = ∀ {Γ} (A : Γ → Universe) D O x → e A D O x →
      Sections.gf A H p (k +1) (Project.sub A π D) (Project.take A c D O)
        (λ w → d (A (w .fst)) (D (w .fst)) (x (w .fst)) (w .snd))
    module _ (d : Start) where
      Out : Scope n
      Out T D = Σ[ x ∈ X T D ] ((u : Arg H T) → Dom (layer T p k (π T D) (d T D x u)))
      ok : Rules Out
      ok A D O x = e A D O (λ w → x w .fst) ×
        (Sections.gl A H p k (Project.sub A π D) (Project.take A c D O)
          (λ w → d _ (D (w .fst)) (x (w .fst) .fst) (w .snd))
          (λ w → x (w .fst) .snd (w .snd)))

  module Paint {n m} {π : Projection n (suc m)} (c : Cut π) {X : Scope n}
               (e : Rules X) (H : Names) (p k : ℕ) where
    Start = (T : Universe) (D : Pre T n) → X T D → Arg H T → Dom (frame T p k (π T D .pre))
    Good : Start → Set₂
    Good d = ∀ {Γ} (A : Γ → Universe) D O x → e A D O x →
      Sections.gf A H p k (Sections.low A (Project.sub A π D)) (Project.take A c D O .fst)
        (λ w → d (A (w .fst)) (D (w .fst)) (x (w .fst)) (w .snd))
    module _ (d : Start) where
      Out : Scope n
      Out T D = Σ[ x ∈ X T D ] ((u : Arg H T) →
        Dom (painting T p k (π T D .pre) (π T D .fil) (d T D x u)))
      ok : Rules Out
      ok A D O x = e A D O (λ w → x w .fst) ×
        ((K : Names) (f : N H → N K) →
          Sections.gc A K p k (Project.sub A π D) (Project.take A c D O)
            (λ w → d _ (D (w .fst)) (x (w .fst) .fst) (λ j → w .snd (f j)))
            (λ w → x (w .fst) .snd (λ j → w .snd (f j))))

  short : ∀ {n m} {π : Projection n (suc m)} → Cut π → Cut {n} {m} (λ T D → π T D .pre)
  short here = under here
  short (under c) = under (short c)

  shortEq : ∀ {n m} {π : Projection n (suc m)} (c : Cut π)
    {Γ : Set₁} (A : Γ → Universe) (D : Sections.P A n) (O : Sections.Pred A D) →
    Project.take A (short c) D O ≡ Project.take A c D O .fst
  shortEq here A D O = refl
  shortEq (under c) A D O = shortEq c A (Sections.low A D) (O .fst)

  module _ {Γ : Set₁} {A : Γ → Universe} where
    open Sections A
    renL : ∀ {n} (H K : Names) (r : N H → N K) (p k : ℕ) (D : P n) (O : Pred D)
      (d : F H p (suc k) D) (l : L H p k D d) → gl H p k D O d l →
      gl K p k D O (λ w → d (pull {H} {K} r w)) (λ w → l (pull {H} {K} r w))
    renL {zero} _ _ _ _ _ _ _ _ _ _ = tt*
    renL {suc n} H K r p k D O d l z M s t = z M (λ j → s (r j)) t

  module Build where
    paint : ∀ {n m} {π : Projection n (suc m)} (c : Cut π)
      {X : Scope n} {e : Rules X} → Cover e → (H : Names) (p k : ℕ) →
      let module U = Paint c {X} e H p k
      in (d : U.Start) → U.Good d → Cover {X = U.Out d} (U.ok d)
    lay : ∀ {n m} {π : Projection n m} (c : Cut π)
      {X : Scope n} {e : Rules X} → Cover e → (H : Names) (p k : ℕ) →
      let module U = Layer c {X} e H p k
      in (d : U.Start) → U.Good d → Cover {X = U.Out d} (U.ok d)

    paint c v H p zero d h = addCell c v H p d h
    paint {π = π} c {X} {e} v H p (suc k) d h =
      via {X = U.Out d} {Y = B.Out d'} {e = U.ok d} {a = B.ok d'}
        f g (λ _ _ _ → refl) preserves (paint c v' H (suc p) k d' h')
      where
      module U = Paint c {X} e H p (suc k)
      module V = Layer (short c) {X} e H p k
      module B = Paint c {V.Out d} (V.ok d) H (suc p) k
      v' = lay (short c) v H p k d (λ A D O x z →
        subst (λ u → Sections.gf A H p (suc k) (Sections.low A (Project.sub A π D)) u
            (λ w → d _ (D (w .fst)) (x (w .fst)) (w .snd)))
            (sym (shortEq c A D O)) (h A D O x z))
      d' : B.Start
      d' T D (x , a) u = d T D x u , a u
      h' : B.Good d'
      h' A D O x z = h A D O (λ w → x w .fst) (z .fst) ,
        subst (λ u → Sections.gl A H p k (Sections.low A (Project.sub A π D)) u
          (λ w → d _ (D (w .fst)) (x (w .fst) .fst) (w .snd))
          (λ w → x (w .fst) .snd (w .snd))) (shortEq c A D O) (z .snd)
      f : Map (B.Out d') (U.Out d)
      f T D ((x , a) , y) = x , λ u → a u , y u
      g : Map (U.Out d) (B.Out d')
      g T D (x , y) = (x , λ u → y u .fst) , λ u → y u .snd
      preserves : Pres {X = B.Out d'} {Y = U.Out d} (B.ok d') (U.ok d) f
      preserves A D O x z = z .fst .fst , λ K r →
        gl' K r , z .snd K r
        where
        prior = Project.sub A π D
        gl' : (K : Names) (r : N H → N K) →
          Sections.gl A K p k (Sections.low A prior) (Project.take A c D O .fst)
            (λ w → d _ (D (w .fst)) (x (w .fst) .fst .fst) (λ j → w .snd (r j)))
            (λ w → x (w .fst) .fst .snd (λ j → w .snd (r j)))
        gl' K r = renL H K r p k (Sections.low A prior) (Project.take A c D O .fst)
          (λ w → d _ (D (w .fst)) (x (w .fst) .fst .fst) (w .snd))
          (λ w → x (w .fst) .fst .snd (w .snd))
          (subst (λ u → Sections.gl A H p k (Sections.low A prior) u
            (λ w → d _ (D (w .fst)) (x (w .fst) .fst .fst) (w .snd))
            (λ w → x (w .fst) .fst .snd (w .snd))) (shortEq c A D O) (z .fst .snd))

    lay {m = zero} c {X} {e} v H p k d h = via {X = U.Out d} {Y = X} {e = U.ok d} {a = e}
      (λ _ _ x → x , λ _ → tt) (λ _ _ x → x .fst) (λ _ _ _ → refl) (λ _ _ _ _ z → z , tt*) v
      where module U = Layer c {X} e H p k
    lay {m = suc m} {π} c {X} {e} v H p k d h =
      via {X = U.Out d} {Y = B.Out d'} {e = U.ok d} {a = B.ok d'}
        f g roundtrip preserves (paint c v K p k d' h')
      where
      K = extra H
      module U = Layer c {X} e H p k
      module B = Paint c {X} e K p k
      d' : B.Start
      d' T D x u = restr-frame T p k (π T D) 0 tt (u (inr tt)) (d T D x (λ j → u (inl j)))
      h' : B.Good d'
      h' A D O x z = Sections.keepF A K p k (Project.sub A π D)
        (Project.take A c D O) 0 tt (inr tt)
        (λ w → d _ (D (w .fst)) (x (w .fst)) (λ j → w .snd (inl j)))
        (Sections.rename A H K inl p (suc k) (Project.sub A π D) (Project.take A c D O)
          (λ w → d _ (D (w .fst)) (x (w .fst)) (w .snd)) (h A D O x z))
      merge : {A : Set} → (N H → A) → A → N K → A
      merge u t (inl j) = u j
      merge u t (inr _) = t
      f : Map (B.Out d') (U.Out d)
      f T D (x , y) = x , λ u t → y (merge u t)
      g : Map (U.Out d) (B.Out d')
      g T D (x , y) = x , λ u → y (λ j → u (inl j)) (u (inr tt))
      roundtrip : ∀ T D x → f T D (g T D x) ≡ x
      roundtrip _ _ _ = refl
      preserves : Pres {X = B.Out d'} {Y = U.Out d} (B.ok d') (U.ok d) f
      preserves A D O x z = z .fst , λ J r t →
        subst (λ (s : (w : Sections.Env A J) → Arg K (A (w .fst))) →
          Sections.gc A J p k (Project.sub A π D) (Project.take A c D O)
          (λ w → d' _ (D (w .fst)) (x (w .fst) .fst) (s w))
          (λ w → x (w .fst) .snd (s w)))
            (λ i w j → merge-name J r t w j i) (z .snd J (merge r t))
        where
        merge-name : (J : Names) (r : N H → N J) (t : N J) (w : Sections.Env A J) (j : N K) →
          w .snd (merge r t j) ≡ merge (λ l → w .snd (r l)) (w .snd t) j
        merge-name J r t w (inl j) = refl
        merge-name J r t w (inr _) = refl
```

## Presenting any frame by rows

Start with no positions at any rank. Each successor adds one layer to the presentation. Applying the policy to the resulting layout gives the predicate for the packed frame.

```agda
    noSlots : Slots
    noSlots = slots none (λ ()) (λ ())

    unitRule : ∀ {n} → Rules {n} (λ _ _ → ⊤)
    unitRule _ _ _ _ = Unit*

    start : (n : ℕ) → Cover {n} {λ _ _ → ⊤} unitRule
    start zero = tt* , (λ _ _ x → x) , (λ _ _ x → x) , (λ _ _ _ → refl) , λ _ _ _ _ z → z
    start (suc n) = via {X = λ _ _ → ⊤} {Y = extend {n} (λ _ _ → ⊤) noSlots (λ ())}
      {e = unitRule} {a = plus {n} {λ _ _ → ⊤} noSlots (λ ()) unitRule}
      (λ T D x → tt) (λ T D x → tt , λ ()) (λ _ _ _ → refl)
      (λ _ _ _ _ _ → tt*) (grow {e = unitRule} noSlots (λ ()) (start n))

    Frames : (n p k : ℕ) → Scope n
    Frames n p k T D = Dom (frame T p k D)

    ruleF : (n p k : ℕ) → Rules (Frames n p k)
    ruleF n p k A D O x = Lift (Sections.gf A none p k D O (λ w → x (w .fst)))

    present : (n p k : ℕ) → Cover {X = Frames n p k} (ruleF n p k)
    present n zero k = via {X = Frames n 0 k} {Y = λ _ _ → ⊤} {e = ruleF n 0 k} {a = unitRule}
      (λ _ _ x → x) (λ _ _ x → x) (λ _ _ _ → refl) (λ _ _ _ _ _ → raiseLift tt*) (start n)
    present n (suc p) k =
      via {X = Frames n (suc p) k} {Y = U.Out d} {e = ruleF n (suc p) k} {a = U.ok d}
        (λ _ _ x → x .fst , x .snd (λ ())) (λ _ _ x → x .fst , (λ _ → x .snd))
        (λ _ _ _ → refl) pres (lay here (present n p (suc k)) none p k d
          (λ _ _ _ _ z → lowerLift z))
      where
      module U = Layer here {Frames n p (suc k)} (ruleF n p (suc k)) none p k
      d : U.Start
      d T D x _ = x
      pres : Pres {X = U.Out d} {Y = Frames n (suc p) k} (U.ok d) (ruleF n (suc p) k)
        (λ _ _ x → x .fst , x .snd (λ ()))
      pres A D O x z = raiseLift (lowerLift (z .fst) ,
        subst (λ (t : (w : Sections.Env A none) → Arg none (A (w .fst))) →
          Sections.gl A none p k D O (λ w → x (w .fst) .fst) (λ w → x (w .fst) .snd (t w)))
          (λ i w → funExtP {T = ⊥} {P = λ _ _ → Dom (A (w .fst))} {u = w .snd} {v = λ ()}
                     (λ ()) i) (z .snd))

    module Full (n p k : ℕ) where
      v = present n p k
      open View ((Space (fst v))) public hiding (L)
      d : (J : Names) → F J p k prefix
      d J w = (v .snd .fst) _ _ (w .fst .snd .snd)
      source : (J : Names) → gf J p k prefix (hard prefix) (d J)
      source J = rename none J (λ ()) p k prefix (hard prefix) (d none)
        (lowerLift ((v .snd .snd .snd .snd) {Ctx (Space (fst v))}
          fst prefix (hard prefix) (λ w → w .snd .snd)
          (accepted (fst v))))
```

## Closing the global hexagon

The three names stand for two restrictions and face zero. Their composite is a rigid section, so the paths from it to any other section form a proposition. This suffices to [fill the hexagon](/Bonak/Truncations/Coherence/Hexagon.lagda.md#two-ways-to-read-the-rectangle) in the space of sections, even when the fibres have higher paths. Evaluating the diagonal and the two squares gives the hexagon for packed frames, and the section equation of the cover transports the result back to every frame.

```agda
  Three = extra (extra (names ⊤ isSet⊤))
  first : N Three
  first = inl (inl tt)
  second : N Three
  second = inl (inr tt)
  third : N Three
  third = inr tt

  module Close (n p k q : ℕ) .(hq : q ≤ k) (r : ℕ) .(hr : r ≤ q) where
    open Build.Full (n +3) p (k +3) renaming (d to inp)
    D = prefix
    E₁ = low D
    E₂ = low E₁
    E₃ = low E₂
    J = Three
    d = inp J
    X : Env J → Set
    X w = Dom (frame (w .fst .fst) p k (E₃ (w .fst)))
    Y : Env J → Set
    Y w = Dom (frame (w .fst .fst) p (k +1) (E₂ (w .fst)))
    Q R S : ((w : Env J) → Y w) → (w : Env J) → X w
    Q s w = restr-frame _ p k (E₂ (w .fst)) q hq (w .snd first) (s w)
    R s w = restr-frame _ p k (E₂ (w .fst)) r (hr ↕ hq) (w .snd second) (s w)
    S s w = restr-frame _ p k (E₂ (w .fst)) 0 tt (w .snd third) (s w)

    x = rf J p (k +2) D 0 tt third d
    y = rf J p (k +2) D (r +1) (hr ↕ ↑ hq) second d
    z = rf J p (k +2) D (q +2) hq first d

    e = rf J p (k +1) E₁ (q +1) hq first y
    rigid = firmF J p k E₃ (rf J p k E₂ 0 tt third e)
      (keepF J p k E₂ (hard E₂) 0 tt third e
        (keepF J p (k +1) E₁ (hard E₁) (q +1) hq first y
          (keepF J p (k +2) D (hard D) (r +1) (hr ↕ ↑ hq) second d
            (source J))))

    H : Hexagon Q R S
      {a = rf J p (k +1) E₁ r (hr ↕ ↑ hq) second x}
      {b = rf J p (k +1) E₁ (q +1) hq first x}
      {c = rf J p (k +1) E₁ 0 tt third y}
      {d = rf J p (k +1) E₁ 0 tt third z}
      {e = rf J p (k +1) E₁ (q +1) hq first y}
      {f = rf J p (k +1) E₁ (r +1) (hr ↕ hq) second z}
      (λ i w → coh-frame _ p (k +1) (D (w .fst)) r (hr ↕ ↑ hq) 0 tt
                 (w .snd second) (w .snd third) (d w) i)
      (λ i w → coh-frame _ p (k +1) (D (w .fst)) (q +1) hq 0 tt
                 (w .snd first) (w .snd third) (d w) i)
      (λ i w → coh-frame _ p (k +1) (D (w .fst)) (q +1) hq (r +1) hr
                 (w .snd first) (w .snd second) (d w) i)
      (λ i w → coh-frame _ p k (E₁ (w .fst)) q hq r hr
                 (w .snd first) (w .snd second) (x w) i)
      (λ i w → coh-frame _ p k (E₁ (w .fst)) q hq 0 tt
                 (w .snd first) (w .snd third) (y w) i)
      (λ i w → coh-frame _ p k (E₁ (w .fst)) r (hr ↕ hq) 0 tt
                 (w .snd second) (w .snd third) (z w) i)
    H = isProp→Hexagon {Q = Q} {R = R} {S = S} (pathProp rigid)

    Hex : (T : Universe) (D₃ : Pre T (n +3)) → (N Three → Dom T) →
      Dom (frame T p (k +3) D₃) → Set
    Hex T D₃ u w = Hexagon
      (restr-frame T p k (D₃ .pre .pre) q hq (u first))
      (restr-frame T p k (D₃ .pre .pre) r (hr ↕ hq) (u second))
      (restr-frame T p k (D₃ .pre .pre) 0 tt (u third))
      (coh-frame T p (k +1) D₃ r (hr ↕ ↑ hq) 0 tt (u second) (u third) w)
      (coh-frame T p (k +1) D₃ (q +1) hq 0 tt (u first) (u third) w)
      (coh-frame T p (k +1) D₃ (q +1) hq (r +1) hr (u first) (u second) w)
      (coh-frame T p k (D₃ .pre) q hq r hr (u first) (u second)
        (restr-frame T p (k +2) D₃ 0 tt (u third) w))
      (coh-frame T p k (D₃ .pre) q hq 0 tt (u first) (u third)
        (restr-frame T p (k +2) D₃ (r +1) (hr ↕ ↑ hq) (u second) w))
      (coh-frame T p k (D₃ .pre) r (hr ↕ hq) 0 tt (u second) (u third)
        (restr-frame T p (k +2) D₃ (q +2) hq (u first) w))

    fill : (T : Universe) (D₃ : Pre T (n +3)) (w : Dom (frame T p (k +3) D₃))
      (u : N Three → Dom T) → Hex T D₃ u w
    fill T D₃ w u =
      subst (Hex T D₃ u) (v .snd .snd .snd .fst T D₃ w)
        (at ((T , D₃ , v .snd .snd .fst T D₃ w) , u))
      where
      at : (w : Env J) → Hex (w .fst .fst) (w .fst .snd .fst) (w .snd) (d w)
      at w = hexagon (λ i j → H .snd .fst i j w) (λ j → H .fst j w)
        (λ i j → H .snd .snd i j w)

  labs : {A : Set} → A → A → A → N Three → A
  labs ε ω θ (inl (inl _)) = ε
  labs ε ω θ (inl (inr _)) = ω
  labs ε ω θ (inr _) = θ

  coh-layer T {zero} p k _ q Hq r Hr ε ω d l = λ _ → tt
  coh-layer T {suc n} p k D₃ q Hq r Hr ε ω d l = funExtP λ θ →
    cohLayerP
      {P = λ x → Dom (painting T p k (D₃ .pre .pre .pre) (D₃ .pre .pre .fil) x)}
      {S = restr-frame T p k (D₃ .pre .pre) 0 tt θ}
      {F = restr-painting T p k (D₃ .pre .pre) (D₃ .pre .fil) q Hq ε}
      {G = restr-painting T p k (D₃ .pre .pre) (D₃ .pre .fil) r (Hr ↕ Hq) ω}
      (coh-painting T p k (D₃ .pre) (D₃ .fil) q Hq r Hr ε ω _ (l θ))
      (Close.fill n p k q Hq r Hr T D₃ d (labs ε ω θ))
```

## The tower with computed choices

The reference tower is a run of a [coinductive system](/Bonak/Lib/Coinduction.lagda.md#comparing-coinductive-systems). Each input gives a filler family, which determines the next prefix.

```agda
  module Tower (T : Universe) where
    fullframe : ∀ {n} → Pre T n → Universe
    fullframe {n} D = frame T n 0 D

    toFil : ∀ {n} (D : Pre T n) → (Dom (fullframe D) → Universe) → Fil T D
    toFil {n} D E = extendAt `⊤ n (λ p → Dom (frame T p 0 D)) E

    PreAt : ℕ → Set₁
    toPre : (n : ℕ) → PreAt n → Pre T n

    PreAt zero = Unit*
    PreAt (suc n) = Σ[ D ∈ PreAt n ] (Dom (fullframe (toPre n D)) → Universe)

    toPre zero _ = nil T
    toPre (suc n) (D , E) = snoc (toPre n D) (toFil (toPre n D) E)

    open import Bonak.Lib.Coinduction using (System; Input; after; Run)

    tree : (n : ℕ) → PreAt n → System
    Input (tree n d) = Dom (fullframe (toPre n d)) → Universe
    after (tree n d) x = tree (suc n) (d , x)

    νType→ : (n : ℕ) → PreAt n → Set₁
    νType→ n d = Run (tree n d)

    νTypes : Set₁
    νTypes = νType→ 0 tt*
```

## Canonical face identities

The computed operations supply a distinguished identity at every length and every `p`.

```agda
module CanonicalChoices (V : Class) (law : SplitLeibniz) where
  open Class V
  module U = Computed V law

  coh-frame-type : ℕ → ℕ → Set₁
  coh-frame-type zero p = Unit*
  coh-frame-type (suc zero) p = Unit*
  coh-frame-type (suc (suc n)) p =
    (k q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
    (T : Universe) (D : U.Pre T (n +2)) (ε ω : Dom T) (d : Dom (U.frame T p (k +2) D)) →
    U.restr-frame T p k (D .pre) q Hq ε
      (U.restr-frame T p (k +1) D r (Hr ↕ ↑ Hq) ω d)
    ≡ U.restr-frame T p k (D .pre) r (Hr ↕ Hq) ω
        (U.restr-frame T p (k +1) D (q +1) Hq ε d)

  canonical : ∀ n p → coh-frame-type n p
  canonical zero p = tt*
  canonical (suc zero) p = tt*
  canonical (suc (suc n)) p k q Hq r Hr T D ε ω =
    U.coh-frame T p k D q Hq r Hr ε ω
```

## Uniqueness for two restrictions

The choices are paths between sections, so rigidity of the source suffices. Apply the result to the two restrictions and evaluate it at an arbitrary frame. Rigidity holds for a section over the row presentation. Compare two uniform paths there, then use the section of the packing map.

```agda
  module Twice (n p k q : ℕ) .(h : q ≤ k) (r : ℕ) .(g : r ≤ q) where
    open U.Build.Full (n +2) p (k +2)
    J = U.Three
    a = U.first
    b = U.second
    D = prefix
    Y = low D
    Z = low Y
    x = rf J p (k +1) D r (g ↕ ↑ h) b (d J)

    left : F J p k Z
    left = rf J p k Y q h a x

    right : F J p k Z
    right = rf J p k Y r (g ↕ h) b (rf J p (k +1) D (q +1) h a (d J))

    rigid : Rigid left
    rigid = firmF J p k Z left
      (keepF J p k Y (hard Y) q h a x
        (keepF J p (k +1) D (hard D) r (g ↕ ↑ h) b (d J) (source J)))

    onRows : coh-frame-type (n +2) p → left ≡ right
    onRows e i w = e k q h r g (w .fst .fst) (D (w .fst)) (w .snd a) (w .snd b) (d J w) i

    equal : (e f : coh-frame-type (n +2) p) (T : Universe) (P : U.Pre T (n +2)) (ε ω : Dom T)
      (y : Dom (U.frame T p (k +2) P)) → e k q h r g T P ε ω y ≡ f k q h r g T P ε ω y
    equal e f T P ε ω y =
      subst (λ u → e k q h r g T P ε ω u ≡ f k q h r g T P ε ω u)
        (v .snd .snd .snd .fst T P y)
        (λ i j → pathProp rigid (onRows e) (onRows f) i j
          ((T , P , v .snd .snd .fst T P y) , U.labs ε ω ω))

  unique : ∀ n p → isProp (coh-frame-type n p)
  unique zero p _ _ = refl
  unique (suc zero) p _ _ = refl
  unique (suc (suc n)) p e f i k q h r g T P ε ω y =
    Twice.equal n p k q h r g e f T P ε ω y i
```

## Agreement of the operations

Every store gives the same operations as the computed ones. The computed identities are cubical paths and the stored ones are inductive identities, so the comparison also follows the [path between the two presentations](/Bonak/Lib/Identity.lagda.md#a-path-between-the-two-presentations). We construct a path for each operation of the ν-type block, by the clause that defines the operation. The endpoints then agree by computation. Where the clause for a layer uses a stored identity, its path uses `coh-frame-path`, from the canonical identity to the stored one. This path exists because the type of identities is a proposition at the computed end, and hence along the whole path of types `coh-frame-type-path`.

```agda
  module Stored = Nu.Over V
  open Stored using (Store; Past; Choices; past; coh-frame)

  Pre-path : (T : Universe) {n : ℕ} (S : Store n) → U.Pre T n ≡ Stored.Pre T S
  Fil-path : (T : Universe) {n : ℕ} (S : Store n) (s : Choices S) →
    PathP (λ i → Pre-path T S i → Set₁) (U.Fil T) (Stored.Fil s)

  frame-path : (T : Universe) {n : ℕ} (p k : ℕ) (S : Store n) (c : Past S p) →
    PathP (λ i → Pre-path T S i → Universe) (U.frame T p k) (Stored.frame p k c)

  Pre-path T {zero} S i = Unit*
  Pre-path T {suc n} (S , s) i = Snoc (Pre-path T S i) (Fil-path T S s i)
  Fil-path T S s i D = (p : ℕ) → Dom (frame-path T p 0 S (past s p) i D) → Universe

  painting-path : (T : Universe) {n : ℕ} (p k : ℕ) (S : Store n) (s : Choices S) →
    PathP (λ i → (D : Pre-path T S i) (E : Fil-path T S s i D) →
                 Dom (frame-path T p k S (past s p) i D) → Universe)
      (U.painting T p k) (Stored.painting p k s)

  layer-path : (T : Universe) {n : ℕ} (p k : ℕ) (S : Store n) (c : Past S p) →
    PathP (λ i → (D : Pre-path T S i) → Dom (frame-path T p (k +1) S c i D) → Universe)
      (U.layer T p k) (Stored.layer p k c)

  restr-frame-path : (T : Universe) {n : ℕ} (p k : ℕ) (S : Store n) (s : Choices S)
    (c : Past (S , s) p) →
    PathP (λ i → (D : Pre-path T (S , s) i) (q : ℕ) .(Hq : q ≤ k) (ε : Dom T) →
                 Dom (frame-path T p (k +1) (S , s) c i D) →
                 Dom (frame-path T p k S (past s p) i (D .pre)))
      (U.restr-frame T p k) (Stored.restr-frame p k c)

  restr-painting-path : (T : Universe) {n : ℕ} (p k : ℕ) (S : Store n) (s : Choices S)
    (t : Choices (S , s)) →
    PathP (λ i → (D : Pre-path T (S , s) i) (E : Fil-path T (S , s) t i D)
                 (q : ℕ) .(Hq : q ≤ k) (ε : Dom T)
                 (d : Dom (frame-path T p (k +1) (S , s) (past t p) i D)) →
                 Dom (painting-path T p (k +1) (S , s) t i D E d) →
                 Dom (painting-path T p k S s i (D .pre) (D .fil)
                   (restr-frame-path T p k S s (past t p) i D q Hq ε d)))
      (U.restr-painting T p k) (Stored.restr-painting p k t)

  restr-layer-path : (T : Universe) {n : ℕ} (p k : ℕ) (S : Store n) (s : Choices S)
    (c : Past (S , s) p) (a : Stored.coh-frame-type (S , s) p c) →
    PathP (λ i → (D : Pre-path T (S , s) i) (q : ℕ) .(Hq : q ≤ k) (ε : Dom T)
                 (d : Dom (frame-path T p (k +2) (S , s) c i D)) →
                 Dom (layer-path T p (k +1) (S , s) c i D d) →
                 Dom (layer-path T p k S (past s p) i (D .pre)
                   (restr-frame-path T p (k +1) S s c i D (q +1) Hq ε d)))
      (U.restr-layer T p k) (Stored.restr-layer p k c a)

  coh-frame-type-path : {n : ℕ} (S : Store n) (p : ℕ) (c : Past S p) →
    coh-frame-type n p ≡ Stored.coh-frame-type S p c

  coh-frame-path : {n : ℕ} (S : Store n) (p : ℕ) (c : Past S p)
    (a : Stored.coh-frame-type S p c) →
    PathP (λ i → coh-frame-type-path S p c i) (canonical n p) a
```

In each clause the recursive calls are replaced by the corresponding paths at `i`.

```agda
  coh-frame-type-path {zero} S p c i = Unit*
  coh-frame-type-path {suc zero} S p c i = Unit*
  coh-frame-type-path {suc (suc n)} ((S , s) , t) p c i =
    (k q : ℕ) .(Hq : q ≤ k) (r : ℕ) .(Hr : r ≤ q)
    (T : Universe) (D : Pre-path T ((S , s) , t) i) (ε ω : Dom T)
    (d : Dom (frame-path T p (k +2) ((S , s) , t) c i D)) →
    Between i
      (restr-frame-path T p k S s (past t p) i (D .pre) q Hq ε
        (restr-frame-path T p (k +1) (S , s) t c i D r (Hr ↕ ↑ Hq) ω d))
      (restr-frame-path T p k S s (past t p) i (D .pre) r (Hr ↕ Hq) ω
        (restr-frame-path T p (k +1) (S , s) t c i D (q +1) Hq ε d))

  coh-frame-path {n} S p c a = isProp→PathP
    (λ i → transport (λ j → isProp (coh-frame-type-path S p c (i ∧ j))) (unique n p))
    (canonical n p) a

  frame-path T zero k S c i D = `⊤
  frame-path T (p +1) k S (c , a) i D =
    `Σ (frame-path T p (k +1) S c i D) (layer-path T p k S c i D)

  painting-path T p zero S s i D E d = E p d
  painting-path T p (k +1) S s i D E d =
    `Σ (layer-path T p k S (past s p) i D d)
      (λ l → painting-path T (p +1) k S s i D E (d , l))

  layer-path T {zero} p k S c i D d = `⊤
  layer-path T {suc n} p k (S , s) c i D d =
    `Π (Dom T) λ ε → painting-path T p k S s i (D .pre) (D .fil)
      (restr-frame-path T p k S s c i D 0 tt ε d)

  restr-frame-path T zero k S s c i D q Hq ε d = tt
  restr-frame-path T (p +1) k S s (c , a) i D q Hq ε (d , l) =
    restr-frame-path T p (k +1) S s c i D (q +1) Hq ε d ,
    restr-layer-path T p k S s c a i D q Hq ε d l

  restr-painting-path T p k S s t i D E zero Hq ε d (l , _) = l ε
  restr-painting-path T p zero S s t i D E (q +1) ()
  restr-painting-path T p (k +1) S s t i D E (q +1) Hq ε d (l , e) =
    restr-layer-path T p k S s (past t p) (coh-frame t p) i D q Hq ε d l ,
    restr-painting-path T (p +1) k S s t i D E q Hq ε (d , l) e

  restr-layer-path T {zero} p k S s c a i D q Hq ε d l = tt
  restr-layer-path T {suc n} p k (S , s) t c a i D q Hq ε d l ω =
    substBetween i (λ x → Dom (painting-path T p k S s i (D .pre .pre) (D .pre .fil) x))
      (coh-frame-path ((S , s) , t) p c a i k q Hq 0 tt T D ε ω d)
      (restr-painting-path T p k S s t i (D .pre) (D .fil) q Hq ε _ (l ω))
```

## Contracting the stream

Along `coh-frame-type-path`, each type of stored identities is contractible. Hence so is [the stream](/Bonak/Lib/Coinduction.lagda.md#uniqueness-of-a-stream), over any store.

```agda
  contractAt : ∀ {n} (S : Store n) p c → isContr (Stored.coh-frame-type S p c)
  contractAt {n} S p c =
    subst isContr (coh-frame-type-path S p c) (canonical n p , unique n p (canonical n p))

  contract : ∀ {n} (S : Store n) → isContr (Choices S)
  contract S = Stored.Identities.contract S (contractAt S)
```

## Comparing the observations

Two prefixes correspond when `Pre-path` relates their decoded fillers. Nothing is required of the streams stored in the second one.

```agda
module Comparison (V : Class) (law : SplitLeibniz) (T : Class.Universe V) where
  open Class V
  open import Bonak.Lib.Coinduction
  open CanonicalChoices V law
  open Stored using (past)
  module D = U.Tower T
  module X = Stored.Tower T

  Related : ∀ n → D.PreAt n → X.PreAt n → Set₁
  Related n d e = PathP (λ i → Pre-path T (X.store n e) i) (D.toPre n d) (X.toPre n e)

  Family : ∀ n → D.PreAt n → Set₁
  Family n d = Dom (D.fullframe (D.toPre n d)) → Universe

  Ask : ∀ n → X.PreAt n → Set₁
  Ask n e = X.FilAt n e × X.CohAt n e
```

A response matches the next observation. Whenever two observations are related over this path, so are the extended prefixes. The full frames of corresponding prefixes agree by `frame-path`, and the stream is contractible.

```agda
  Response : ∀ n → D.PreAt n → X.PreAt n → Set₂
  Response n d e = Σ[ a ∈ (Family n d ≡ Ask n e) ]
    ({x : Family n d} {y : Ask n e} → PathP (λ i → a i) x y →
     Related (suc n) (d , x) (e , y))

  respond : ∀ n d e → Related n d e → Response n d e
  respond n d e h = ua answer , λ {x} {y} b i →
    snoc (h i) (extendAt `⊤ n (λ p → Dom (F p i))
      (toPathP {P = families} {x = x} {y = fst y} (cong fst (ua-ungluePath answer b)) i))
    where
    F : ℕ → I → Universe
    F p i = frame-path T p 0 (X.store n e) (past (X.current n e) p) i (h i)
    families : I → Set₁
    families i = Dom (F n i) → Universe
    streams : isContr (X.CohAt n e)
    streams = contract (X.store n e , X.current n e)
    answer : Family n d ≃ Ask n e
    answer = compEquiv (pathToEquiv (λ i → families i))
      (equiv (iso (λ x → x , fst streams) fst
        (λ _ → refl) (λ y i → fst y , snd streams (snd y) i)))
```

## Comparing finite prefixes

At each length we compare the prefixes and relate their decoded fillers. The relation lets `respond` identify the types of possible extensions. Transporting a filler along this identification also relates the extended prefixes. The [dependent sum of these isomorphisms](/Bonak/Lib/Sigma.lagda.md#changing-the-fibers-or-the-base) compares the extended prefixes.

```agda
  private
    paired : ∀ n → Σ[ e ∈ Eq.Iso (D.PreAt n) (X.PreAt n) ]
      ((d : D.PreAt n) → Related n d (Eq.to e d))
    paired zero = iso (λ d → d) (λ d → d) (λ _ → refl) (λ _ → refl) , λ _ → refl
    paired (suc n) = Σ-iso {F = Family n} {G = Ask n}
      e (λ d → Eq.asIso (pathToEquiv (fst (step d)))) ,
      λ { (d , x) → snd (step d) (subst-filler (λ A → A) (fst (step d)) x) }
      where
      e = fst (paired n)
      step : ∀ d → Response n d (Eq.to e d)
      step d = respond n d _ (snd (paired n) d)

  PreAt≃Computed : ∀ n → X.PreAt n ≃ D.PreAt n
  PreAt≃Computed n = equiv (Eq.inverseIso (fst (paired n)))
```

## Matching the infinite towers

Describe both observations as [coinductive systems](/Bonak/Lib/Coinduction.lagda.md#comparing-coinductive-systems). The path of inputs uses contractibility of the choices, and the match compares the two tails over every related pair of inputs.

```agda
  explicitTree : (n : ℕ) → X.PreAt n → System
  Input (explicitTree n e) = Ask n e
  after (explicitTree n e) x = explicitTree (suc n) (e , x)

  match : ∀ n d e → Related n d e → Match (D.tree n d) (explicitTree n e)
  inputs (match n d e h) = fst (respond n d e h)
  extend (match n d e h) {x} {y} b =
    match (suc n) (d , x) (e , y) (snd (respond n d e h) b)

  write : ∀ {n} {d : X.PreAt n} → X.νType→ n d → Run (explicitTree n d)
  item (write x) = X.this x , X.coh x
  tail (write x) = write (X.next x)

  read : ∀ {n} {d : X.PreAt n} → Run (explicitTree n d) → X.νType→ n d
  X.this (read x) = fst (item x)
  X.coh (read x) = snd (item x)
  X.next (read x) = read (tail x)

  left : ∀ {n} {d : X.PreAt n} (x : X.νType→ n d) → read (write x) ≡ x
  X.this (left x i) = X.this x
  X.coh (left x i) = X.coh x
  X.next (left x i) = left (X.next x) i

  right : ∀ {n} {d : X.PreAt n} (x : Run (explicitTree n d)) → write (read x) ≡ x
  item (right x i) = item x
  tail (right x i) = right (tail x) i

  νTypes≃Computed : X.νTypes ≃ D.νTypes
  νTypes≃Computed = compEquiv (equiv (iso write read left right))
    (pathToEquiv (sym (cong Run (sameSystem (match 0 tt* tt* refl)))))
```

## The comparison theorem

For any universe and any type of labels in it, the stored choices can be removed under the Leibniz principle. The statement covers both `νTypes T` and `νhTypes h T`, which are the instances for the universe of all small types and for the types of height `h`. The equality uses univalence.

```agda
module Compare (l : Leibniz) (V : Class) (T : Class.Universe V) where
  module D = Computed V (preimage l)
  module X = Nu.Over.Tower V T

  contract : (n : ℕ) (d : X.PreAt n) → isContr (X.CohAt n d)
  contract n d = CanonicalChoices.contract V (preimage l) (X.store n d , X.current n d)

  νTypes≃Computed : X.νTypes ≃ D.Tower.νTypes T
  νTypes≃Computed = Comparison.νTypes≃Computed V (preimage l) T

  νTypes≡Computed : X.νTypes ≡ D.Tower.νTypes T
  νTypes≡Computed = ua νTypes≃Computed

  νTypes≡Computed-β : (x : X.νTypes) → transport νTypes≡Computed x ≡ fst νTypes≃Computed x
  νTypes≡Computed-β = Eq.uaβ νTypes≃Computed
```

Contractibility also describes the finite prefixes when we choose the stored identities ourselves. Given a presentation `e` of the prefixes of length `n`, a presentation `f` of the filler families over them and any streams `s`, the pairs of a prefix and a filler family present the prefixes of length `suc n`.

```agda
  insert : {A : Set₁} {F : A → Set₁} (n : ℕ) (e : Eq.Iso A (X.PreAt n)) →
    ((a : A) → Eq.Iso (F a) (X.FilAt n (Eq.to e a))) →
    ((a : A) → X.CohAt n (Eq.to e a)) → Eq.Iso (Σ A F) (X.PreAt (suc n))
  insert n e f s = Σ-iso e λ a → iso
    (λ u → Eq.to (f a) u , s a)
    (λ y → Eq.back (f a) (fst y))
    (Eq.left (f a))
    (λ y i → Eq.right (f a) (fst y) i , Eq.isContr→isProp (contract n _) (s a) (snd y) i)
```

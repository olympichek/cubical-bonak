# Compatible faces over a partial frame

Each face is a painting over a prescribed restriction of the partial frame. Its exchanges are paths over the corresponding frame coherences. These paths form propositions because paintings are sets.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Set.Matching (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation
  using (isProp; isSet; Dom; hunit; isSetDom; isSet→isPropPathP)
open import Bonak.Lib.Equiv
open import Bonak.Lib.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; Σ≡Prop)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.νSet A
open import Bonak.Truncations.Presheaf.Fibers using (only)

private variable
  n : ℕ

Base : (p k : ℕ) → Pre n → Set
Base p k D = Dom (frame p k D)

Paint : (p k : ℕ) (D : Pre n) (E : Fil D) → Base p k D → Set
Paint p k D E d = Dom (painting p k D E d)

Faces : (p k : ℕ) (D : Pre (n +1)) → Base p (k +1) D → Set
Faces p k D d = (q : ℕ) .(h : q ≤ k) (a : A) →
  Paint p k (D .pre) (D .fil) (restr-frame p k D q h a d)

Compatible : (p k : ℕ) (D : Pre (n +1)) (d : Base p (k +1) D) → Faces p k D d → Set
Compatible p zero D d f = ⊤
Compatible {zero} p (suc k) D d f = ⊥
Compatible {suc n} p (suc k) D d f = ∀ q .(h : q ≤ k) r .(j : r ≤ q) a b →
  PathP (λ i → Paint p k (D .pre .pre) (D .pre .fil) (coh-frame p k D q h r j a b d i))
    (restr-painting p k (D .pre) (D .fil) q h a _ (f r (j ↕ ↑ h) b))
    (restr-painting p k (D .pre) (D .fil) r (j ↕ h) b _ (f (q +1) h a))

compatibleProp : (p k : ℕ) (D : Pre (n +1)) (d : Base p (k +1) D) (f : Faces p k D d)
               → isProp (Compatible p k D d f)
compatibleProp p zero D d f x y = refl
compatibleProp {zero} p (suc k) D d f ()
compatibleProp {suc n} p (suc k) D d f x y i q h r j a b =
  isSet→isPropPathP _ (isSetDom (painting p k (D .pre .pre) (D .pre .fil) _)) _ _
    (x q h r j a b) (y q h r j a b) i

Boundary : (p k : ℕ) (D : Pre n) → Base p k D → Set
Boundary p zero D d = ⊤
Boundary {zero} p (suc k) D d = ⊥
Boundary {suc n} p (suc k) D d = Σ (Faces p k D d) (Compatible p k D d)

extract : (p k : ℕ) (D : Pre n) (E : Fil D) (d : Base p k D)
        → .(k ≤ n) → Paint p k D E d → Boundary p k D d
extract p zero D E d h x = tt
extract {zero} p (suc k) D E d ()
extract {suc n} p (suc k) D E d h x .fst q j a = restr-painting p k D E q j a d x
extract {suc n} p 1 D E d h x .snd = tt
extract {n +2} p (k +2) D E d _ x .snd q h r j a b =
  coh-painting p k D E q h r j a b d x
```

The zeroth faces form the next layer `l`. Each positive face consists of its own first layer and a tail. Compatibility with face zero forces every such first layer to be `restr-layer` applied to `l`. The remaining compatibility paths are precisely those for the tails over the extended frame.

```agda
module LayersAt {n : ℕ} (p k : ℕ) (D : Pre (n +2)) (d : Base p (k +2) D) where
  Head = Dom (layer p (k +1) D d)
  Layers = (q : ℕ) .(h : q ≤ k) (a : A) →
    Dom (layer p k (D .pre) (restr-frame p (k +1) D (q +1) h a d))

  Tails : Layers → Set
  Tails L = ∀ q .(h : q ≤ k) a →
    Paint (p +1) k (D .pre) (D .fil)
      (restr-frame p (k +1) D (q +1) h a d , L q h a)

  Parts = Head × (Σ Layers Tails)

  join : Parts → Faces p (k +1) D d
  join (l , L , C) zero _ a = l a
  join (l , L , C) (suc q) h a = L q h a , C q h a

  joinIso : Iso Parts (Faces p (k +1) D d)
  joinIso .Iso.to = join
  joinIso .Iso.back f =
    f 0 tt , (λ q h a → f (q +1) h a .fst) , (λ q h a → f (q +1) h a .snd)
  joinIso .Iso.left _ = refl
  joinIso .Iso.right f i q h a = same q h a i
    where
    same : ∀ q .(h : q ≤ k +1) a → join (joinIso .Iso.back f) q h a ≡ f q h a
    same zero h a = refl
    same (suc q) h a = refl

  layersSet : isSet Layers
  layersSet x y e f i j q h a = isSetDom (layer p k (D .pre)
    (restr-frame p (k +1) D (q +1) h a d))
    (x q h a) (y q h a) (λ t → e t q h a) (λ t → f t q h a) i j

  module At (l : Head) where
    fixed : Layers
    fixed q h a = restr-layer p k D q h a d l

    Rest : Layers → Set
    Rest L = Σ[ C ∈ Tails L ] Compatible p (k +1) D d (join (l , L , C))

    forced : (L : Layers) → Rest L → fixed ≡ L
    forced L (C , e) i q h a b =
      fromPathP {P = λ j → Paint p k (D .pre .pre) (D .pre .fil)
                      (coh-frame p k D q h 0 tt a b d j)} (e q h 0 tt a b) i

    Full : Tails fixed → Set
    Full C = Compatible p (k +1) D d (join (l , fixed , C))

    Tail = Compatible (p +1) k D (d , l)
```

At a positive pair of positions, the exchange of two paintings is a pair of paths. The first is a path of layers and agrees with `coh-layer` by sethood. Transporting the second path along this equality gives the exchange of the tails. In the other direction, pairing the paths suffices.

```agda
module _ {n : ℕ} (p : ℕ) (D : Pre (n +2)) where
  above : ∀ k d l C → LayersAt.At.Tail p k D d l C → LayersAt.At.Full p k D d l C
  above k d l C e q h zero j a b = subst-filler (Paint p k (D .pre .pre) (D .pre .fil))
    (coh-frame p k D q h 0 tt a b d)
    (restr-painting p k (D .pre) (D .fil) q h a _ (l b))
  above k d l C e zero h (suc r) ()
  above zero d l C e (suc q) ()
  above (suc m) d l C e (suc q) h (suc r) j a b i =
    coh-layer p m D q h r j a b d l i , e q h r j a b i

  below : ∀ k d l C → LayersAt.At.Full p k D d l C → LayersAt.At.Tail p k D d l C
  below zero d l C e = tt
  below (suc m) d l C e q h r j a b =
    subst
      (λ z → PathP (λ i → Paint (p +1) m (D .pre .pre) (D .pre .fil) (w i , z i))
        (u i0 .snd) (u i1 .snd))
      (isSet→isPropPathP (λ i → Dom (layer p m (D .pre .pre) (w i)))
        (isSetDom (layer p m (D .pre .pre) (w i1))) _ _ (λ i → u i .fst) v)
      (λ i → u i .snd)
    where
    u = e (q +1) h (r +1) j a b
    v = coh-layer p m D q h r j a b d l
    w = coh-frame p (m +1) D (q +1) h (r +1) j a b d

  module Step (k : ℕ) (d : Base p (k +2) D) where
    open LayersAt p k D d
    restore : (l : Head) → Boundary (p +1) (k +1) D (d , l) ≃ Σ Layers (At.Rest l)
    restore l = compEquiv
      (Σ-cong-equiv-snd λ C → propBiimpl→Equiv (compatibleProp (p +1) k D (d , l) C)
        (compatibleProp p (k +1) D d (join (l , At.fixed l , C)))
        (above k d l C) (below k d l C))
      (only (At.Rest l) (At.fixed l) layersSet (At.forced l))

    step : (Σ[ l ∈ Head ] Boundary (p +1) (k +1) D (d , l)) ≃ Boundary p (k +2) D d
    step = compEquiv (Σ-cong-equiv-snd restore)
      (compEquiv (equiv (iso
        (λ { (l , L , C , e) → (l , L , C) , e })
        (λ { ((l , L , C) , e) → l , L , C , e }) (λ _ → refl) (λ _ → refl)))
        (Σ-cong-equiv-fst {B = Compatible p (k +1) D d} (equiv joinIso)))
```

The equivalence `unroll` restores one layer. On the boundary of an actual painting it agrees with restriction, including at a variable face index. Splitting the faces at zero and successors gives the same tuple in both descriptions. Sethood makes the compatibility witness unique.

```agda
unroll : (p k : ℕ) (D : Pre (n +1)) (d : Base p (k +1) D) → .(k ≤ n)
       → (Σ[ l ∈ Dom (layer p k D d) ] Boundary (p +1) k D (d , l))
       ≃ Boundary p (k +1) D d
unroll p zero D d h = equiv (iso (λ u → single (u .fst) , tt)
  (λ b → b .fst 0 tt , tt)
  (λ _ → refl)
  (λ b → Σ≡Prop (compatibleProp p 0 D d) (λ i q h → same (b .fst) q h i)))
  where
  single : Dom (layer p 0 D d) → Faces p 0 D d
  single l zero _ = l
  single l (suc q) ()

  same : (f : Faces p 0 D d) → ∀ q .(h : q ≤ 0) → single (f 0 tt) q h ≡ f q h
  same f zero h = refl
  same f (suc q) ()
unroll {zero} p (suc k) D d ()
unroll {suc n} p (suc k) D d h = Step.step p D k d

Shell : (p k : ℕ) (D : Pre n) → Base p k D → Set
Shell p k D = Paint p k D (λ _ _ → hunit)

matching : (p k : ℕ) (D : Pre n) (d : Base p k D) → .(k ≤ n)
         → Shell p k D d ≃ Boundary p k D d
matching p zero D d h = idEquiv _
matching {zero} p (suc k) D d ()
matching {suc n} p (suc k) D d h =
  compEquiv (Σ-cong-equiv-snd (λ l → matching (p +1) k D (d , l) (↑ h)))
    (unroll p k D d h)

unroll-extract : (p k : ℕ) (D : Pre (n +1)) (E : Fil D)
                 (d : Base p (k +1) D) .(h : k ≤ n) (x : Paint p (k +1) D E d)
               → unroll p k D d h .fst
                   (x .fst , extract (p +1) k D E (d , x .fst) (↑ h) (x .snd))
               ≡ extract p (k +1) D E d h x
unroll-extract p zero D E d h x =
  secEq (unroll p 0 D d h) (extract p 1 D E d h x)
unroll-extract {zero} p (suc k) D E d ()
unroll-extract {suc n} p (suc k) D E d h x =
  Σ≡Prop (compatibleProp p (k +1) D d)
    (LayersAt.joinIso p k D d .Iso.right (extract p (k +2) D E d h x .fst))
```

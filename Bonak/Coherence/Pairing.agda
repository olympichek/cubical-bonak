------------------------------------------------------------------------
-- Bonak.Coherence.Pairing — composition of paths and squares in Σ-types.
------------------------------------------------------------------------

module Bonak.Coherence.Pairing where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.Pasting

-- Pairing does not commute with path composition definitionally: in a
-- Σ-type, the components of an hcomp or comp′ are transp-decorated
-- comps, so the composite of two pairings and the pairing of the
-- composites are two different terms. The squares below connect them
-- canonically (by fillers, with no truncation); they are what lets a
-- pairing clause have a composite face.

module _ {ℓa ℓb : Level} {A : Set ℓa} {B : A → Set ℓb}
  {x₁ y₁ z₁ : A} (a₁ : x₁ ≡ y₁) (a₂ : y₁ ≡ z₁)
  {u : B x₁} {v : B y₁} {w : B z₁}
  (b₁ : PathP (λ i → B (a₁ i)) u v) (b₂ : PathP (λ i → B (a₂ i)) v w)
  where

  pairΣCompose-fill : (j m i : I) → Σ A B
  pairΣCompose-fill j m i =
    hfill (λ j' → λ { (i = i0) → (x₁ , u)
                    ; (i = i1) → (a₂ j' , b₂ j')
                    ; (m = i1) → ( compPath-filler a₁ a₂ j' i
                                 , compPathP-filler {P = B} b₁ b₂ j' i ) })
          (inS (a₁ i , b₁ i)) j

  pairΣCompose : PathP (λ m → PathP (λ _ → Σ A B) (x₁ , u) (z₁ , w))
      ((λ i → (a₁ i , b₁ i)) ∙ (λ i → (a₂ i , b₂ i)))
      (λ i → ((a₁ ∙ a₂) i , compPathP {P = B} b₁ b₂ i))
  pairΣCompose m i = pairΣCompose-fill i1 m i

-- The doubly dependent composite: paths in a second-storey family,
-- composed over a base composite and the compPathP of a first-storey
-- pair of paths.
module _ {ℓx ℓl ℓm : Level} {X : Set ℓx} {L : X → Set ℓl}
  {M : (x : X) → L x → Set ℓm}
  {x y z : X} {p : x ≡ y} {q : y ≡ z}
  {fx : L x} {fy : L y} {fz : L z}
  (f₁ : PathP (λ i → L (p i)) fx fy) (f₂ : PathP (λ i → L (q i)) fy fz)
  {u : M x fx} {v : M y fy} {w : M z fz}
  (g₁ : PathP (λ i → M (p i) (f₁ i)) u v)
  (g₂ : PathP (λ i → M (q i) (f₂ i)) v w)
  where

  compPathPP-fill : (j i : I)
    → M (compPath-filler p q j i) (compPathP-filler {P = L} f₁ f₂ j i)
  compPathPP-fill j i =
    fill′ (λ j' → M (compPath-filler p q j' i)
                    (compPathP-filler {P = L} f₁ f₂ j' i))
          (λ j' → λ { (i = i0) → u ; (i = i1) → g₂ j' })
          (inS (g₁ i)) j

  compPathPP : PathP (λ i → M ((p ∙ q) i) (compPathP {P = L} f₁ f₂ i)) u w
  compPathPP i = compPathPP-fill i1 i

  -- Pairing vs composition, one storey up: the compPathP of two
  -- pairings against the pairing of compPathP and compPathPP.
  pairΣCompPathP :
    PathP (λ m → PathP (λ i → Σ (L ((p ∙ q) i)) (M ((p ∙ q) i)))
             (fx , u) (fz , w))
      (compPathP {P = λ x' → Σ (L x') (M x')}
         (λ i → (f₁ i , g₁ i)) (λ i → (f₂ i , g₂ i)))
      (λ i → ( compPathP {P = L} f₁ f₂ i , compPathPP i ))
  pairΣCompPathP m i =
    comp′ (λ j → Σ (L (compPath-filler p q j i))
                   (M (compPath-filler p q j i)))
          (λ j → λ { (i = i0) → (fx , u)
                   ; (i = i1) → (f₂ j , g₂ j)
                   ; (m = i1) → ( compPathP-filler {P = L} f₁ f₂ j i
                                , compPathPP-fill j i ) })
          ((f₁ i , g₁ i))

-- The composite-of-pairings square of pairΣCompose, one storey up:
-- over it, the compPathP of the second-storey paths against their
-- compPathPP.
module _ {ℓa ℓb ℓm : Level} {A : Set ℓa} {B : A → Set ℓb}
  {M : Σ A B → Set ℓm}
  {x₁ y₁ z₁ : A} {a₁ : x₁ ≡ y₁} {a₂ : y₁ ≡ z₁}
  {u : B x₁} {v : B y₁} {w : B z₁}
  {b₁ : PathP (λ i → B (a₁ i)) u v} {b₂ : PathP (λ i → B (a₂ i)) v w}
  {mu : M (x₁ , u)} {mv : M (y₁ , v)} {mw : M (z₁ , w)}
  (g₁ : PathP (λ i → M (a₁ i , b₁ i)) mu mv)
  (g₂ : PathP (λ i → M (a₂ i , b₂ i)) mv mw)
  where

  pairΣComposeP : PathP (λ m → PathP (λ i → M (pairΣCompose a₁ a₂ b₁ b₂ m i)) mu mw)
      (compPathP {P = M} g₁ g₂)
      (compPathPP {M = λ x l → M (x , l)} b₁ b₂ g₁ g₂)
  pairΣComposeP m i =
    comp′ (λ j → M (pairΣCompose-fill a₁ a₂ b₁ b₂ j m i))
          (λ j → λ { (i = i0) → mu ; (i = i1) → g₂ j })
          (g₁ i)

------------------------------------------------------------------------
-- The decomposition lemmas for squares of pairs: a square in a Σ-type
-- whose two composite faces are compositions of pairings,
-- assembled from the square of first components and the dependent
-- square of second components. The single-cell faces and the interior
-- pair definitionally; only the composite faces need connecting, along
-- pairΣCompose, because pairing does not commute definitionally with
-- path composition.
------------------------------------------------------------------------

module Σ≡hex {ℓa ℓb : Level} {A : Set ℓa} {B : A → Set ℓb}
  -- the a₋₀ face's two factors
  {xc yc zc : A} {a₁ : xc ≡ yc} {a₂ : yc ≡ zc}
  {uc : B xc} {vc : B yc} {wc : B zc}
  {b₁ : PathP (λ i → B (a₁ i)) uc vc} {b₂ : PathP (λ i → B (a₂ i)) vc wc}
  -- the a₋₁ face's two factors
  {xd yd zd : A} {a₁' : xd ≡ yd} {a₂' : yd ≡ zd}
  {ud : B xd} {vd : B yd} {wd : B zd}
  {b₁' : PathP (λ i → B (a₁' i)) ud vd}
  {b₂' : PathP (λ i → B (a₂' i)) vd wd}
  -- the two single-cell faces (a₀₋ and a₁₋)
  {kA : xc ≡ xd} {kB : PathP (λ j → B (kA j)) uc ud}
  {e1A : zc ≡ zd} {e1B : PathP (λ j → B (e1A j)) wc wd}
  where

  module _
    (X : Square kA e1A (a₁ ∙ a₂) (a₁' ∙ a₂'))
    (Lsq : SquareP (λ i j → B (X i j)) kB e1B
             (compPathP {P = B} b₁ b₂) (compPathP {P = B} b₁' b₂'))
    where

    fill : (m i j : I) → Σ A B
    fill = squareChangeSides-fill (λ i j → X i j , Lsq i j)
      (λ m i → pairΣCompose a₁ a₂ b₁ b₂ (~ m) i)
      (λ m i → pairΣCompose a₁' a₂' b₁' b₂' (~ m) i)

    hex : Square (λ i → kA i , kB i) (λ i → e1A i , e1B i)
            ((λ i → a₁ i , b₁ i) ∙ (λ i → a₂ i , b₂ i))
            ((λ i → a₁' i , b₁' i) ∙ (λ i → a₂' i , b₂' i))
    hex i j = fill i1 i j

  -- Csq lies over hex. Transport it back along fill so it can pair
  -- with Lsq, then adjust the composite edges of the pair.
  module Dep
    {X : Square kA e1A (a₁ ∙ a₂) (a₁' ∙ a₂')}
    {ℓm : Level} {M : Σ A B → Set ℓm}
    (Lsq : SquareP (λ i j → B (X i j)) kB e1B
             (compPathP {P = B} b₁ b₂) (compPathP {P = B} b₁' b₂'))
    {muc : M (xc , uc)} {mvc : M (yc , vc)} {mwc : M (zc , wc)}
    {g₁ : PathP (λ i → M (a₁ i , b₁ i)) muc mvc}
    {g₂ : PathP (λ i → M (a₂ i , b₂ i)) mvc mwc}
    {mud : M (xd , ud)} {mvd : M (yd , vd)} {mwd : M (zd , wd)}
    {g₁' : PathP (λ i → M (a₁' i , b₁' i)) mud mvd}
    {g₂' : PathP (λ i → M (a₂' i , b₂' i)) mvd mwd}
    {gK : PathP (λ j → M (kA j , kB j)) muc mud}
    {gE1 : PathP (λ j → M (e1A j , e1B j)) mwc mwd}
    (Csq : SquareP (λ i j → M (hex X Lsq i j)) gK gE1
             (compPathP {P = M} g₁ g₂) (compPathP {P = M} g₁' g₂'))
    where

    private
      total : A → Set _
      total x = Σ (B x) (λ b → M (x , b))
      face₀ : (j : I) → total (X i0 j)
      face₀ j = kB j , gK j
      face₁ : (j : I) → total (X i1 j)
      face₁ j = e1B j , gE1 j

    hexP : SquareP (λ i j → total (X i j)) (λ j → face₀ j) (λ j → face₁ j)
        (compPathP {P = total} (λ i → b₁ i , g₁ i) (λ i → b₂ i , g₂ i))
        (compPathP {P = total} (λ i → b₁' i , g₁' i) (λ i → b₂' i , g₂' i))
    hexP i j =
      hcomp′ (λ m → λ
        { (i = i0) → face₀ j
        ; (i = i1) → face₁ j
        ; (j = i0) → pairΣCompPathP {M = λ x b → M (x , b)}
                       b₁ b₂ g₁ g₂ (~ m) i
        ; (j = i1) → pairΣCompPathP {M = λ x b → M (x , b)}
                       b₁' b₂' g₁' g₂' (~ m) i })
        (Lsq i j , over i j)
      where
      over = squareCubeP (λ m i j → M (fill X Lsq (~ m) i j))
        (λ _ → gK) (λ _ → gE1)
        (λ m → pairΣComposeP {M = M} g₁ g₂ m)
        (λ m → pairΣComposeP {M = M} g₁' g₂' m) Csq

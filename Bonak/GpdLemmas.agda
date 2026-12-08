------------------------------------------------------------------------
-- Bonak.GpdLemmas — the PathP kit one storey up, for the νGpd tower's
-- 2-dimensional coherences.
--
-- The νGpd tower states its coh2 coherences as dependent squares over
-- the 2-dimensional frame coherence, so the kit is: dependent squares
-- (SquareP), the comp′ filler (fill′, what hfill is to hcomp′), the
-- filler form of the layer-coherence square (layerSquare — the
-- interior of Bonak.RewLemmas' cohLayerP, which the painting
-- 2-coherence's s = 0 clause is), and cube filling in a groupoid
-- (isGroupoid→Cube — the storey's single truncation principle).
------------------------------------------------------------------------

module Bonak.GpdLemmas where

open import Bonak.Prelude
open import Bonak.RewLemmas

private variable
  ℓ : Level

-- The comp′ filler: fill′ A u u0 i1 is comp′ A u u0, fill′ A u u0 i0
-- is u0.
fill′ : (A : I → Set ℓ) {φ : I} (u : (i : I) → Partial φ (A i))
        (u0 : Sub (A i0) φ (u i0)) (i : I) → A i
fill′ A {φ} u u0 i =
  comp′ (λ j → A (i ∧ j))
        (λ j → λ { (φ = i1) → u (i ∧ j) itIsOne
                 ; (i = i0) → outS u0 })
        (outS u0)

-- Squares over a binary family (the 2-dimensional PathP).
SquareP : (A : I → I → Set ℓ)
          {a₀₀ : A i0 i0} {a₀₁ : A i0 i1}
          (a₀₋ : PathP (λ j → A i0 j) a₀₀ a₀₁)
          {a₁₀ : A i1 i0} {a₁₁ : A i1 i1}
          (a₁₋ : PathP (λ j → A i1 j) a₁₀ a₁₁)
          (a₋₀ : PathP (λ i → A i i0) a₀₀ a₁₀)
          (a₋₁ : PathP (λ i → A i i1) a₀₁ a₁₁) → Set ℓ
SquareP A a₀₋ a₁₋ a₋₀ a₋₁ =
  PathP (λ i → PathP (λ j → A i j) (a₋₀ i) (a₋₁ i)) a₀₋ a₁₋

-- A hexagon of dependent paths over a base hexagon H: q1, q2, q3 lie
-- over the mapped paths and k1, k2, k3 over the connecting paths; the
-- dependent maps F1, F2, F3 act on the former.
HexagonP : {ℓ1 ℓ2 ℓ3 ℓb ℓp ℓq : Level}
  {A1 : Set ℓ1} {A2 : Set ℓ2} {A3 : Set ℓ3} {B : Set ℓb}
  {P1 : A1 → Set ℓp} {P2 : A2 → Set ℓp} {P3 : A3 → Set ℓp}
  (Q : B → Set ℓq)
  {f1 : A1 → B} {f2 : A2 → B} {f3 : A3 → B}
  (F1 : (x : A1) → P1 x → Q (f1 x))
  (F2 : (x : A2) → P2 x → Q (f2 x))
  (F3 : (x : A3) → P3 x → Q (f3 x))
  {x0 x1 : A1} {x2 x3 : A2} {x4 x5 : A3}
  {p1 : x0 ≡ x1} {p2 : x2 ≡ x3} {p3 : x4 ≡ x5}
  {h1 : f1 x1 ≡ f2 x2} {h2 : f1 x0 ≡ f3 x4} {h3 : f3 x5 ≡ f2 x3}
  (H : Hexagon f1 f2 f3 p1 p2 p3 h1 h2 h3)
  {u0 : P1 x0} {u1 : P1 x1} {u2 : P2 x2} {u3 : P2 x3}
  {u4 : P3 x4} {u5 : P3 x5}
  (q1 : PathP (λ i → P1 (p1 i)) u0 u1)
  (q2 : PathP (λ i → P2 (p2 i)) u2 u3)
  (q3 : PathP (λ i → P3 (p3 i)) u4 u5)
  (k1 : PathP (λ i → Q (h1 i)) (F1 x1 u1) (F2 x2 u2))
  (k2 : PathP (λ i → Q (h2 i)) (F1 x0 u0) (F3 x4 u4))
  (k3 : PathP (λ i → Q (h3 i)) (F3 x5 u5) (F2 x3 u3)) → Set ℓq
HexagonP Q F1 F2 F3 {p1 = p1} {p2} {p3} H q1 q2 q3 k1 k2 k3 =
  SquareP (λ i j → Q (H i j)) k2 (λ i → F2 (p2 i) (q2 i))
    (compPathP {P = Q} (λ i → F1 (p1 i) (q1 i)) k1)
    (compPathP {P = Q} (λ i → F3 (p3 i) (q3 i)) k3)

-- The filler of RewLemmas' compPathP, in its composition direction.
compPathP-filler : {ℓ ℓ' : Level} {A : Set ℓ} {P : A → Set ℓ'}
  {x y z : A} {p : x ≡ y} {q : y ≡ z}
  {u : P x} {v : P y} {w : P z}
  (α : PathP (λ i → P (p i)) u v) (β : PathP (λ i → P (q i)) v w)
  (j i : I) → P (compPath-filler p q j i)
compPathP-filler {P = P} {p = p} {q = q} {u = u} α β j i =
  fill′ (λ j' → P (compPath-filler p q j' i))
        (λ j' → λ { (i = i0) → u ; (i = i1) → β j' })
        (inS (α i)) j

------------------------------------------------------------------------
-- The pairing-vs-composition kit.
--
-- Pairing does not commute with path composition definitionally: in a
-- Σ-type, the components of an hcomp or comp′ are transp-decorated
-- comps, so the composite of two pairings and the pairing of the
-- composites are two different terms. The squares below connect them
-- canonically (by fillers, with no truncation); they are what lets a
-- pairing clause of the νGpd tower have a composite face.
------------------------------------------------------------------------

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

  compPathPP : PathP (λ i → M ((p ∙ q) i) (compPathP {P = L} f₁ f₂ i))
                 u w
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

  pairΣComposeP : PathP (λ m → PathP (λ i → M (pairΣCompose a₁ a₂ b₁ b₂ m i))
               mu mw)
      (compPathP {P = M} g₁ g₂)
      (compPathPP {M = λ x l → M (x , l)} b₁ b₂ g₁ g₂)
  pairΣComposeP m i =
    comp′ (λ j → M (pairΣCompose-fill a₁ a₂ b₁ b₂ j m i))
          (λ j → λ { (i = i0) → mu ; (i = i1) → g₂ j })
          (g₁ i)

-- Application of a composite in a Π-family of restrictions at a fixed
-- argument, against the pointwise composite of the applications: comp
-- in a Π-type evaluates through the function direction, so the two
-- are different terms — the Π-analogue of the pairing-vs-composition
-- squares above. The base square simultaneously connects the
-- composite of the restricted base paths to the restriction of their
-- composite, which likewise differ (cong does not distribute over ∙
-- definitionally), so one cell corrects base and fiber together.
module ΠappCompose {ℓa ℓt ℓx ℓp : Level} {A : Set ℓa} {T : Set ℓt}
  {X : Set ℓx} {P : X → Set ℓp} (R : A → T → X)
  {x y z : A} {p : x ≡ y} {q : y ≡ z}
  {u : (t : T) → P (R x t)} {v : (t : T) → P (R y t)}
  {w : (t : T) → P (R z t)}
  (α : PathP (λ i → (t : T) → P (R (p i) t)) u v)
  (β : PathP (λ i → (t : T) → P (R (q i) t)) v w)
  (t : T)
  where

  fill : (j m i : I) → X
  fill j m i =
    hfill (λ j' → λ { (i = i0) → R x t
                    ; (i = i1) → R (q j') t
                    ; (m = i1) → R (compPath-filler p q j' i) t })
          (inS (R (p i) t)) j

  csq : Square ((λ i → R (p i) t) ∙ (λ i → R (q i) t))
          (λ i → R ((p ∙ q) i) t)
          (λ _ → R x t) (λ _ → R z t)
  csq m i = fill i1 m i

  csqP : SquareP (λ m i → P (csq m i))
      (compPathP {P = P} (λ i → α i t) (λ i → β i t))
      (λ i → compPathP {P = λ a → (t' : T) → P (R a t')} α β i t)
      (λ _ → u t) (λ _ → w t)
  csqP m i =
    comp′ (λ j → P (fill j m i))
      (λ j → λ { (i = i0) → u t
               ; (i = i1) → β j t
               ; (m = i1) → compPathP-filler
                              {P = λ a → (t' : T) → P (R a t')}
                              α β j i t })
      (α i t)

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
  -- the square of first components and the square over it
  where

  module _
    (X : Square kA e1A (a₁ ∙ a₂) (a₁' ∙ a₂'))
    (Lsq : SquareP (λ i j → B (X i j)) kB e1B
             (compPathP {P = B} b₁ b₂) (compPathP {P = B} b₁' b₂'))
    where

    fill : (m i j : I) → Σ A B
    fill m i j =
      hfill (λ m' → λ { (i = i0) → (kA j , kB j)
                      ; (i = i1) → (e1A j , e1B j)
                      ; (j = i0) → pairΣCompose a₁ a₂ b₁ b₂ (~ m') i
                      ; (j = i1) → pairΣCompose a₁' a₂' b₁' b₂' (~ m') i })
            (inS (X i j , Lsq i j)) m

    hex : Square (λ j → (kA j , kB j)) (λ j → (e1A j , e1B j))
            ((λ i → (a₁ i , b₁ i)) ∙ (λ i → (a₂ i , b₂ i)))
            ((λ i → (a₁' i , b₁' i)) ∙ (λ i → (a₂' i , b₂' i)))
    hex i j = fill i1 i j

  -- The dependent version, one fibration storey up: a square of pairs
  -- in the Σ of a second-storey family M over Σ A B, from the square
  -- Csq of second components — which lives over `hex` itself, exactly
  -- as the tower's painting 2-coherence at suc p lives over the frame
  -- 2-coherence at suc p.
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
      face₀ : (j : I) → Σ (B (X i0 j)) (λ b → M (X i0 j , b))
      face₀ j = (kB j , gK j)
      face₁ : (j : I) → Σ (B (X i1 j)) (λ b → M (X i1 j , b))
      face₁ j = (e1B j , gE1 j)

    hexP : SquareP (λ i j → Σ (B (X i j)) (λ b → M (X i j , b)))
        (λ j → face₀ j) (λ j → face₁ j)
        (compPathP {P = λ x → Σ (B x) (λ b → M (x , b))}
           (λ i → (b₁ i , g₁ i)) (λ i → (b₂ i , g₂ i)))
        (compPathP {P = λ x → Σ (B x) (λ b → M (x , b))}
           (λ i → (b₁' i , g₁' i)) (λ i → (b₂' i , g₂' i)))
    hexP i j =
      hcomp′ (λ m → λ
        { (i = i0) → face₀ j
        ; (i = i1) → face₁ j
        ; (j = i0) → pairΣCompPathP {L = B} {M = λ x b → M (x , b)}
                       b₁ b₂ g₁ g₂ (~ m) i
        ; (j = i1) → pairΣCompPathP {L = B} {M = λ x b → M (x , b)}
                       b₁' b₂' g₁' g₂' (~ m) i })
        ( Lsq i j
        , comp′ (λ m → M (fill X Lsq (~ m) i j))
            (λ m → λ { (i = i0) → gK j
                     ; (i = i1) → gE1 j
                     ; (j = i0) → pairΣComposeP {M = M} g₁ g₂ m i
                     ; (j = i1) → pairΣComposeP {M = M} g₁' g₂' m i })
            (Csq i j) )

------------------------------------------------------------------------
-- The pasting kit for the layer 2-coherence: vertical and pointwise
-- composition of squares and of dependent squares over them, change of
-- their side edges, and the cell reassociating a mapped composite. All
-- are Kan fillings — no truncation.
------------------------------------------------------------------------

-- Vertical composition (in the first square direction), with
-- compPath / compPathP side edges.
module _ {ℓ : Level} {X : Set ℓ}
  {x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ : X}
  {top : x₀₀ ≡ x₀₁} {mid : x₁₀ ≡ x₁₁} {bot : x₂₀ ≡ x₂₁}
  {c₁ : x₀₀ ≡ x₁₀} {d₁ : x₀₁ ≡ x₁₁} {c₂ : x₁₀ ≡ x₂₀} {d₂ : x₁₁ ≡ x₂₁}
  (B₁ : Square top mid c₁ d₁) (B₂ : Square mid bot c₂ d₂)
  where

  squareStack-fill : (o m j : I) → X
  squareStack-fill o m j =
    hfill (λ o' → λ { (m = i0) → top j
                    ; (m = i1) → B₂ o' j
                    ; (j = i0) → compPath-filler c₁ c₂ o' m
                    ; (j = i1) → compPath-filler d₁ d₂ o' m })
          (inS (B₁ m j)) o

  squareStack : Square top bot (c₁ ∙ c₂) (d₁ ∙ d₂)
  squareStack m j = squareStack-fill i1 m j

module _ {ℓ ℓ' : Level} {X : Set ℓ} {P : X → Set ℓ'}
  {x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ : X}
  {top : x₀₀ ≡ x₀₁} {mid : x₁₀ ≡ x₁₁} {bot : x₂₀ ≡ x₂₁}
  {c₁ : x₀₀ ≡ x₁₀} {d₁ : x₀₁ ≡ x₁₁} {c₂ : x₁₀ ≡ x₂₀} {d₂ : x₁₁ ≡ x₂₁}
  {B₁ : Square top mid c₁ d₁} {B₂ : Square mid bot c₂ d₂}
  {ftop₀ : P x₀₀} {ftop₁ : P x₀₁} {fmid₀ : P x₁₀} {fmid₁ : P x₁₁}
  {fbot₀ : P x₂₀} {fbot₁ : P x₂₁}
  {ftop : PathP (λ j → P (top j)) ftop₀ ftop₁}
  {fmid : PathP (λ j → P (mid j)) fmid₀ fmid₁}
  {fbot : PathP (λ j → P (bot j)) fbot₀ fbot₁}
  {γ₁ : PathP (λ m → P (c₁ m)) ftop₀ fmid₀}
  {δ₁ : PathP (λ m → P (d₁ m)) ftop₁ fmid₁}
  {γ₂ : PathP (λ m → P (c₂ m)) fmid₀ fbot₀}
  {δ₂ : PathP (λ m → P (d₂ m)) fmid₁ fbot₁}
  (σ₁ : SquareP (λ m j → P (B₁ m j)) ftop fmid γ₁ δ₁)
  (σ₂ : SquareP (λ m j → P (B₂ m j)) fmid fbot γ₂ δ₂)
  where

  squareStackP : SquareP (λ m j → P (squareStack B₁ B₂ m j)) ftop fbot
          (compPathP {P = P} γ₁ γ₂) (compPathP {P = P} δ₁ δ₂)
  squareStackP m j =
    comp′ (λ o → P (squareStack-fill B₁ B₂ o m j))
      (λ o → λ { (m = i0) → ftop j
               ; (m = i1) → σ₂ o j
               ; (j = i0) → compPathP-filler {P = P} γ₁ γ₂ o m
               ; (j = i1) → compPathP-filler {P = P} δ₁ δ₂ o m })
      (σ₁ m j)

-- Pointwise composition of two connection squares: at each stage m the
-- compPathP of the two slices, over the pointwise composite of the base
-- slices. The i0 side edge of the result is the first square's — the
-- composite's comp′ keeps its (i = i0) branch there.
module _ {ℓ : Level} {X : Set ℓ}
  {xu₀ xu₁ xm₀ xm₁ xv₀ xv₁ : X}
  {U₀ : xu₀ ≡ xm₀} {U₁ : xu₁ ≡ xm₁}
  {V₀ : xm₀ ≡ xv₀} {V₁ : xm₁ ≡ xv₁}
  {γS : xu₀ ≡ xu₁} {γM : xm₀ ≡ xm₁} {γE : xv₀ ≡ xv₁}
  (U : Square U₀ U₁ γS γM) (V : Square V₀ V₁ γM γE)
  where

  squareCompose : Square (U₀ ∙ V₀) (U₁ ∙ V₁) γS γE
  squareCompose m i = ((λ i' → U m i') ∙ (λ i' → V m i')) i

module _ {ℓ ℓ' : Level} {X : Set ℓ} {P : X → Set ℓ'}
  {xu₀ xu₁ xm₀ xm₁ xv₀ xv₁ : X}
  {U₀ : xu₀ ≡ xm₀} {U₁ : xu₁ ≡ xm₁}
  {V₀ : xm₀ ≡ xv₀} {V₁ : xm₁ ≡ xv₁}
  {γS : xu₀ ≡ xu₁} {γM : xm₀ ≡ xm₁} {γE : xv₀ ≡ xv₁}
  {U : Square U₀ U₁ γS γM} {V : Square V₀ V₁ γM γE}
  {fu₀ : P xu₀} {fu₁ : P xu₁} {fm₀ : P xm₀} {fm₁ : P xm₁}
  {fv₀ : P xv₀} {fv₁ : P xv₁}
  {α₀ : PathP (λ i → P (U₀ i)) fu₀ fm₀}
  {α₁ : PathP (λ i → P (U₁ i)) fu₁ fm₁}
  {β₀ : PathP (λ i → P (V₀ i)) fm₀ fv₀}
  {β₁ : PathP (λ i → P (V₁ i)) fm₁ fv₁}
  {gS : PathP (λ m → P (γS m)) fu₀ fu₁}
  {gM : PathP (λ m → P (γM m)) fm₀ fm₁}
  {gE : PathP (λ m → P (γE m)) fv₀ fv₁}
  (σ : SquareP (λ m i → P (U m i)) α₀ α₁ gS gM)
  (τ : SquareP (λ m i → P (V m i)) β₀ β₁ gM gE)
  where

  squareComposeP : SquareP (λ m i → P (squareCompose U V m i))
      (compPathP {P = P} α₀ β₀) (compPathP {P = P} α₁ β₁) gS gE
  squareComposeP m i =
    comp′ (λ j' → P (compPath-filler (λ i' → U m i')
                       (λ i' → V m i') j' i))
      (λ j' → λ { (i = i0) → gS m ; (i = i1) → τ m j' })
      (σ m i)


-- The left composition filler, and its dependent version.
compPath-filler' : {ℓ' : Level} {A : Set ℓ'} {x y z : A}
  (p : x ≡ y) (q : y ≡ z) → PathP (λ j → p (~ j) ≡ z) q (p ∙ q)
compPath-filler' p q j i =
  hcomp′ (λ k → λ { (i = i0) → p (~ j)
                  ; (i = i1) → q k
                  ; (j = i0) → q (i ∧ k) })
         (p (i ∨ ~ j))

compPath-filler'-fill : {ℓ' : Level} {A : Set ℓ'} {x y z : A}
  (p : x ≡ y) (q : y ≡ z) (k j i : I) → A
compPath-filler'-fill p q k j i =
  hfill (λ k' → λ { (i = i0) → p (~ j)
                  ; (i = i1) → q k'
                  ; (j = i0) → q (i ∧ k') })
        (inS (p (i ∨ ~ j))) k

compPathP-filler' : {ℓ' ℓ'' : Level} {A : Set ℓ'} {P : A → Set ℓ''}
  {x y z : A} {p : x ≡ y} {q : y ≡ z}
  {u : P x} {v : P y} {w : P z}
  (α : PathP (λ i → P (p i)) u v) (β : PathP (λ i → P (q i)) v w)
  → PathP (λ j → PathP (λ i → P (compPath-filler' p q j i))
             (α (~ j)) w)
      β (compPathP {P = P} α β)
compPathP-filler' {P = P} {p = p} {q = q} α β j i =
  comp′ (λ k → P (compPath-filler'-fill p q k j i))
    (λ k → λ { (i = i0) → α (~ j)
             ; (i = i1) → β k
             ; (j = i0) → β (i ∧ k) })
    (α (i ∨ ~ j))

-- Padding a dependent square's two side edges by cells with degenerate
-- side edges, keeping the two end faces.
module _ {ℓ' : Level} {X : Set ℓ'}
  {b₀₀ b₀₁ b₁₀ b₁₁ : X}
  {bA₀ : b₀₀ ≡ b₀₁} {bA₁ : b₁₀ ≡ b₁₁}
  {bL bL' : b₀₀ ≡ b₁₀} {bR bR' : b₀₁ ≡ b₁₁}
  (BG : Square bA₀ bA₁ bL bR)
  (BCL : Square bL bL' (λ _ → b₀₀) (λ _ → b₁₀))
  (BCR : Square bR bR' (λ _ → b₀₁) (λ _ → b₁₁))
  where

  squareChangeSides-fill : (o m i : I) → X
  squareChangeSides-fill o m i =
    hfill (λ o' → λ { (i = i0) → BCL o' m
                    ; (i = i1) → BCR o' m
                    ; (m = i0) → bA₀ i
                    ; (m = i1) → bA₁ i })
          (inS (BG m i)) o

  squareChangeSides : Square bA₀ bA₁ bL' bR'
  squareChangeSides m i = squareChangeSides-fill i1 m i

module _ {ℓ' ℓ'' : Level} {X : Set ℓ'} {P : X → Set ℓ''}
  {b₀₀ b₀₁ b₁₀ b₁₁ : X}
  {bA₀ : b₀₀ ≡ b₀₁} {bA₁ : b₁₀ ≡ b₁₁}
  {bL bL' : b₀₀ ≡ b₁₀} {bR bR' : b₀₁ ≡ b₁₁}
  {BG : Square bA₀ bA₁ bL bR}
  {BCL : Square bL bL' (λ _ → b₀₀) (λ _ → b₁₀)}
  {BCR : Square bR bR' (λ _ → b₀₁) (λ _ → b₁₁)}
  {f₀₀ : P b₀₀} {f₀₁ : P b₀₁} {f₁₀ : P b₁₀} {f₁₁ : P b₁₁}
  {A₀ : PathP (λ i → P (bA₀ i)) f₀₀ f₀₁}
  {A₁ : PathP (λ i → P (bA₁ i)) f₁₀ f₁₁}
  {gL : PathP (λ m → P (bL m)) f₀₀ f₁₀}
  {gL' : PathP (λ m → P (bL' m)) f₀₀ f₁₀}
  {gR : PathP (λ m → P (bR m)) f₀₁ f₁₁}
  {gR' : PathP (λ m → P (bR' m)) f₀₁ f₁₁}
  (G : SquareP (λ m i → P (BG m i)) A₀ A₁ gL gR)
  (CL : SquareP (λ o m → P (BCL o m)) gL gL' (λ _ → f₀₀) (λ _ → f₁₀))
  (CR : SquareP (λ o m → P (BCR o m)) gR gR' (λ _ → f₀₁) (λ _ → f₁₁))
  where

  squareChangeSidesP :
    SquareP (λ m i → P (squareChangeSides BG BCL BCR m i)) A₀ A₁ gL' gR'
  squareChangeSidesP m i =
    comp′ (λ o → P (squareChangeSides-fill BG BCL BCR o m i))
      (λ o → λ { (i = i0) → CL o m
               ; (i = i1) → CR o m
               ; (m = i0) → A₀ i
               ; (m = i1) → A₁ i })
      (G m i)

-- The inverse of squareChangeSidesP: a dependent square over the
-- changed base carried back along the same cells.
module _ {ℓ' ℓ'' : Level} {X : Set ℓ'} {P : X → Set ℓ''}
  {b₀₀ b₀₁ b₁₀ b₁₁ : X}
  {bA₀ : b₀₀ ≡ b₀₁} {bA₁ : b₁₀ ≡ b₁₁}
  {bL bL' : b₀₀ ≡ b₁₀} {bR bR' : b₀₁ ≡ b₁₁}
  {BG : Square bA₀ bA₁ bL bR}
  {BCL : Square bL bL' (λ _ → b₀₀) (λ _ → b₁₀)}
  {BCR : Square bR bR' (λ _ → b₀₁) (λ _ → b₁₁)}
  {f₀₀ : P b₀₀} {f₀₁ : P b₀₁} {f₁₀ : P b₁₀} {f₁₁ : P b₁₁}
  {A₀ : PathP (λ i → P (bA₀ i)) f₀₀ f₀₁}
  {A₁ : PathP (λ i → P (bA₁ i)) f₁₀ f₁₁}
  {gL : PathP (λ m → P (bL m)) f₀₀ f₁₀}
  {gL' : PathP (λ m → P (bL' m)) f₀₀ f₁₀}
  {gR : PathP (λ m → P (bR m)) f₀₁ f₁₁}
  {gR' : PathP (λ m → P (bR' m)) f₀₁ f₁₁}
  (CL : SquareP (λ o m → P (BCL o m)) gL gL' (λ _ → f₀₀) (λ _ → f₁₀))
  (CR : SquareP (λ o m → P (BCR o m)) gR gR' (λ _ → f₀₁) (λ _ → f₁₁))
  (G' : SquareP (λ m i → P (squareChangeSides BG BCL BCR m i)) A₀ A₁ gL' gR')
  where

  squareRevertSidesP : SquareP (λ m i → P (BG m i)) A₀ A₁ gL gR
  squareRevertSidesP m i =
    comp′ (λ o → P (squareChangeSides-fill BG BCL BCR (~ o) m i))
      (λ o → λ { (i = i0) → CL (~ o) m
               ; (i = i1) → CR (~ o) m
               ; (m = i0) → A₀ i
               ; (m = i1) → A₁ i })
      (G' m i)

-- A dependent square in a Π-family of restrictions, at a fixed argument:
-- side faces that are applications of composites, from side faces that
-- are composites of the applications. `base` is the base square with
-- pointwise composite side edges; `close` carries a square over it to
-- the given base.
module ΠappSquare {ℓa ℓt ℓx ℓp : Level} {A : Set ℓa} {T : Set ℓt}
  {X : Set ℓx} {P : X → Set ℓp} (R : A → T → X) (t : T)
  {xC yC zC : A} {pC : xC ≡ yC} {qC : yC ≡ zC}
  {uC : (t' : T) → P (R xC t')} {vC : (t' : T) → P (R yC t')}
  {wC : (t' : T) → P (R zC t')}
  (αC : PathP (λ i → (t' : T) → P (R (pC i) t')) uC vC)
  (βC : PathP (λ i → (t' : T) → P (R (qC i) t')) vC wC)
  {xD yD zD : A} {pD : xD ≡ yD} {qD : yD ≡ zD}
  {uD : (t' : T) → P (R xD t')} {vD : (t' : T) → P (R yD t')}
  {wD : (t' : T) → P (R zD t')}
  (αD : PathP (λ i → (t' : T) → P (R (pD i) t')) uD vD)
  (βD : PathP (λ i → (t' : T) → P (R (qD i) t')) vD wD)
  {a₀ : R xC t ≡ R xD t} {a₁ : R zC t ≡ R zD t}
  (BG : Square a₀ a₁ (λ i → R ((pC ∙ qC) i) t) (λ i → R ((pD ∙ qD) i) t))
  where

  private
    module C = ΠappCompose {P = P} R αC βC t
    module D = ΠappCompose {P = P} R αD βD t

  base : Square a₀ a₁
           ((λ i → R (pC i) t) ∙ (λ i → R (qC i) t))
           ((λ i → R (pD i) t) ∙ (λ i → R (qD i) t))
  base = squareChangeSides BG (λ o i → C.csq (~ o) i) (λ o i → D.csq (~ o) i)

  closeP : {F₀ : PathP (λ j → P (a₀ j)) (uC t) (uD t)}
          {F₁ : PathP (λ j → P (a₁ j)) (wC t) (wD t)}
        → SquareP (λ i j → P (base i j)) F₀ F₁
            (compPathP {P = P} (λ i → αC i t) (λ i → βC i t))
            (compPathP {P = P} (λ i → αD i t) (λ i → βD i t))
        → SquareP (λ i j → P (BG i j)) F₀ F₁
            (λ i → compPathP {P = λ a → (t' : T) → P (R a t')} αC βC i t)
            (λ i → compPathP {P = λ a → (t' : T) → P (R a t')} αD βD i t)
  closeP G' =
    squareRevertSidesP {P = P} (λ o i → C.csqP (~ o) i) (λ o i → D.csqP (~ o) i) G'

-- The junction cell of the layer 2-coherence's lateral pasting: the
-- composite edge "apply h to the composite, then the transport" carried
-- to the reassociated composite of the applications, as one filler.
-- The interior at fill stage k = i0 is rf of the (reversed) compPath
-- filler of p and q, whose o-edges are rf ((p ∙ q) m) and rf (p m);
-- the m = i1 wall is compPath-filler' (cong rf q) r, whose o-edges
-- are r and cong rf q ∙ r. Composing against that wall makes the
-- o = i0 face literally (cong rf (p ∙ q)) ∙ r and the o = i1 face
-- literally cong rf p ∙ (cong rf q ∙ r), definitionally (hfill at i1
-- is hcomp; compPath-filler' at j = i0 / j = i1 is r / cong rf q ∙ r).
-- mapComposeTailP is the same composition one fiber up; six instances
-- close the six junctions of the cube's two pasted laterals.
module _ {ℓa ℓx ℓp : Level} {A : Set ℓa}
  {X : Set ℓx} {P : X → Set ℓp}
  (rf : A → X)
  {x y z : A} (p : x ≡ y) (q : y ≡ z)
  {x1 : X} (r : rf z ≡ x1)
  where

  mapComposeTail-fill : (k o m : I) → X
  mapComposeTail-fill k o m =
    hfill (λ k' → λ { (m = i0) → rf x
                    ; (m = i1) → compPath-filler' (λ i → rf (q i)) r o k' })
          (inS (rf (compPath-filler p q (~ o) m))) k

  mapComposeTail : Square ((λ i → rf ((p ∙ q) i)) ∙ r)
      ((λ m → rf (p m)) ∙ ((λ m → rf (q m)) ∙ r))
      (λ _ → rf x) (λ _ → x1)
  mapComposeTail o m = mapComposeTail-fill i1 o m

  module _ {ℓs : Level} {S : A → Set ℓs}
    (h : (a : A) → S a → P (rf a))
    {u : S x} {v : S y} {w' : S z}
    (sp : PathP (λ i → S (p i)) u v) (sq : PathP (λ i → S (q i)) v w')
    {fw : P x1} (c : PathP (λ m → P (r m)) (h z w') fw)
    where

    private
      hp : PathP (λ m → P (rf (p m))) (h x u) (h y v)
      hp = λ m → h (p m) (sp m)
      hq : PathP (λ m → P (rf (q m))) (h y v) (h z w')
      hq = λ m → h (q m) (sq m)

    mapComposeTailP : SquareP (λ o m → P (mapComposeTail o m))
        (compPathP {P = P}
          (λ i → h ((p ∙ q) i) (compPathP {P = S} sp sq i)) c)
        (compPathP {P = P} hp (compPathP {P = P} hq c))
        (λ _ → h x u) (λ _ → fw)
    mapComposeTailP o m =
      comp′ (λ k → P (mapComposeTail-fill k o m))
        (λ k → λ { (m = i0) → h x u
                 ; (m = i1) → compPathP-filler' {P = P} hq c o k })
        (h (compPath-filler p q (~ o) m)
           (compPathP-filler {P = S} sp sq (~ o) m))

-- Cubes in a groupoid: any two parallel squares with prescribed
-- matching sides are connected. This is the only truncation principle
-- used by the νGpd storey.
isGroupoid→Cube : {A : Set ℓ} (gA : isGroupoid A)
  {a₀₀ a₀₁ a₁₀ a₁₁ : I → A}
  {a₀₋ : (m : I) → a₀₀ m ≡ a₀₁ m} {a₁₋ : (m : I) → a₁₀ m ≡ a₁₁ m}
  {a₋₀ : (m : I) → a₀₀ m ≡ a₁₀ m} {a₋₁ : (m : I) → a₀₁ m ≡ a₁₁ m}
  (sq₀ : Square (a₀₋ i0) (a₁₋ i0) (a₋₀ i0) (a₋₁ i0))
  (sq₁ : Square (a₀₋ i1) (a₁₋ i1) (a₋₀ i1) (a₋₁ i1))
  → PathP (λ m → Square (a₀₋ m) (a₁₋ m) (a₋₀ m) (a₋₁ m)) sq₀ sq₁
isGroupoid→Cube gA {a₀₋ = a₀₋} {a₁₋} {a₋₀} {a₋₁} sq₀ sq₁ =
  isProp→PathP
    (λ m → isSet→isPropPathP (λ i → a₋₀ m i ≡ a₋₁ m i)
             (gA (a₋₀ m i1) (a₋₁ m i1)) (a₀₋ m) (a₁₋ m))
    sq₀ sq₁

-- Transporting a dependent square along a groupoid-filled cube: given
-- the four lateral squares over the cube's given side faces — sharing
-- their corner edges by the shape of the telescope — the composition
-- over the isGroupoid→Cube interior carries a SquareP over the cube's
-- one end square to one over the other.
module _ {ℓ ℓ' : Level} {X : Set ℓ} {P : X → Set ℓ'} (gX : isGroupoid X)
  {a₀₀ a₀₁ a₁₀ a₁₁ : I → X}
  {a₀₋ : (m : I) → a₀₀ m ≡ a₀₁ m} {a₁₋ : (m : I) → a₁₀ m ≡ a₁₁ m}
  {a₋₀ : (m : I) → a₀₀ m ≡ a₁₀ m} {a₋₁ : (m : I) → a₀₁ m ≡ a₁₁ m}
  (sq₀ : Square (a₀₋ i0) (a₁₋ i0) (a₋₀ i0) (a₋₁ i0))
  (sq₁ : Square (a₀₋ i1) (a₁₋ i1) (a₋₀ i1) (a₋₁ i1))
  {v₀₀ : P (a₀₀ i0)} {v₀₁ : P (a₀₁ i0)}
  {v₁₀ : P (a₁₀ i0)} {v₁₁ : P (a₁₁ i0)}
  {V₀₀ : P (a₀₀ i1)} {V₀₁ : P (a₀₁ i1)}
  {V₁₀ : P (a₁₀ i1)} {V₁₁ : P (a₁₁ i1)}
  {g₀₀ : PathP (λ m → P (a₀₀ m)) v₀₀ V₀₀}
  {g₀₁ : PathP (λ m → P (a₀₁ m)) v₀₁ V₀₁}
  {g₁₀ : PathP (λ m → P (a₁₀ m)) v₁₀ V₁₀}
  {g₁₁ : PathP (λ m → P (a₁₁ m)) v₁₁ V₁₁}
  {f₀ : PathP (λ j → P (a₀₋ i0 j)) v₀₀ v₀₁}
  {f₁ : PathP (λ j → P (a₁₋ i0 j)) v₁₀ v₁₁}
  {fC : PathP (λ i → P (a₋₀ i0 i)) v₀₀ v₁₀}
  {fD : PathP (λ i → P (a₋₁ i0 i)) v₀₁ v₁₁}
  {F₀ : PathP (λ j → P (a₀₋ i1 j)) V₀₀ V₀₁}
  {F₁ : PathP (λ j → P (a₁₋ i1 j)) V₁₀ V₁₁}
  {FC : PathP (λ i → P (a₋₀ i1 i)) V₀₀ V₁₀}
  {FD : PathP (λ i → P (a₋₁ i1 i)) V₀₁ V₁₁}
  (L₀ : SquareP (λ m j → P (a₀₋ m j)) f₀ F₀ g₀₀ g₀₁)
  (L₁ : SquareP (λ m j → P (a₁₋ m j)) f₁ F₁ g₁₀ g₁₁)
  (LC : SquareP (λ m i → P (a₋₀ m i)) fC FC g₀₀ g₁₀)
  (LD : SquareP (λ m i → P (a₋₁ m i)) fD FD g₀₁ g₁₁)
  (σ : SquareP (λ i j → P (sq₀ i j)) f₀ f₁ fC fD)
  where

  squareCubeP : SquareP (λ i j → P (sq₁ i j)) F₀ F₁ FC FD
  squareCubeP i j =
    comp′ (λ m → P (isGroupoid→Cube gX {a₀₋ = a₀₋} {a₁₋ = a₁₋}
                      {a₋₀ = a₋₀} {a₋₁ = a₋₁} sq₀ sq₁ m i j))
      (λ m → λ { (i = i0) → L₀ m j
               ; (i = i1) → L₁ m j
               ; (j = i0) → LC m i
               ; (j = i1) → LD m i })
      (σ i j)

-- The filler of the layer-coherence square: the dependent square whose
-- i1 side is cohLayerP's composition and whose other three
-- sides are that composition's base (the painting coherence) and side
-- fillers. The νGpd tower's s = 0 painting 2-coherence IS this
-- square, exactly as the νSet tower's r = 0 painting coherence is
-- subst-filler.
layerSquare :
  {ℓt ℓx ℓp ℓs : Level}
  {T1 : Set ℓt} {T2 T3 : Set ℓs} {X : Set ℓx} {P : X → Set ℓp}
  {S2 : T2 → Set ℓp} {S3 : T3 → Set ℓp}
  {rf0 : T1 → X} {rfF : T2 → X} {rfG : T3 → X}
  {F : (m : T2) → S2 m → P (rfF m)}
  {G : (n : T3) → S3 n → P (rfG n)}
  {d1 d2 : T1} {E1 : d1 ≡ d2}
  {m1 m2 : T2} {C2 : m1 ≡ m2}
  {n1 n2 : T3} {D2 : n1 ≡ n2}
  {C1 : rfF m2 ≡ rf0 d1}
  {D1 : rfG n2 ≡ rf0 d2}
  {K : rfF m1 ≡ rfG n1}
  {aL : S2 m1} {aR : S3 n1}
  (HCP : PathP (λ i → P (K i)) (F m1 aL) (G n1 aR))
  (sq : Square K (cong rf0 E1)
          (cong rfF C2 ∙ C1) (cong rfG D2 ∙ D1))
  → SquareP (λ j i → P (sq j i))
      HCP
      (cohLayerP {P = P} {rf0 = rf0} {F = F} {G = G} HCP sq)
      (compPathP {P = P}
        (λ j → F (C2 j) (subst-filler S2 C2 aL j))
        (subst-filler P C1 (F m2 (subst S2 C2 aL))))
      (compPathP {P = P}
        (λ j → G (D2 j) (subst-filler S3 D2 aR j))
        (subst-filler P D1 (G n2 (subst S3 D2 aR))))
layerSquare {P = P} {S2 = S2} {S3 = S3} {F = F} {G = G}
  {m2 = m2} {C2 = C2} {n2 = n2} {D2 = D2} {C1 = C1} {D1 = D1}
  {aL = aL} {aR = aR} HCP sq j i =
  let
    α = compPathP {P = P}
      (λ j → F (C2 j) (subst-filler S2 C2 aL j))
      (subst-filler P C1 (F m2 (subst S2 C2 aL)))
    β = compPathP {P = P}
      (λ j → G (D2 j) (subst-filler S3 D2 aR j))
      (subst-filler P D1 (G n2 (subst S3 D2 aR)))
  in
  fill′ (λ j' → P (sq j' i))
    (λ j' → λ { (i = i0) → α j' ; (i = i1) → β j' })
    (inS (HCP i)) j

------------------------------------------------------------------------
-- The fused assembly lemma for the layer 2-coherence, stated over
-- abstract families.
--
-- The layer 2-coherence's proof pastes conjugation squares, canonical
-- fillers and junction cells into the four lateral faces of a cube and
-- transports the painting 2-coherence across its isGroupoid interior.
-- Checked at the tower's types, every Kan operation in the mid-level
-- fibers computes componentwise (the fibers are literal Σ/Π types
-- there), so each face-compatibility check of the pasting
-- re-normalizes component trees with no sharing. Stated over abstract
-- families, the same fillers are neutral: the pasting is checked once,
-- structurally, here; a use site checks leaf arguments against the
-- instantiated parameter types and its boundary against the stated
-- faces.
--
-- The parameters are one storey of tower data. X, Y, Z are the frame
-- domains of three consecutive dimensions with painting families P, S,
-- T̃; R restricts Y to X along an arity point t (w below); rfq/rfr/rfs
-- with Fq/Fr/Fs are the q-, r- and s-face restrictions and paintings
-- one storey down, w⁺/r̂fr/r̂fs/r̂fsq/r̂fsr/r̂ss the corresponding maps one
-- storey up. The κ-families are the arity-point conjugators (the
-- q/r/s-face coherences against the 0-face), the K/H-families the
-- face-commutation coherences and painting coherences between two
-- faces. The six layer squares are built from their base squares and
-- painting coherences; all junction seams below are between stated
-- faces. The exposed lemma is coh2LayerP: the pasting over a base with
-- pointwise composite side edges.
--
-- The telescope is staged across three nested anonymous modules: the
-- data through the six base squares first, then the four layer squares
-- the laterals consume, then the other two and the premises. Anonymous
-- nesting leaves the lifted parameter order of coh2LayerP
-- unchanged. Every definition in a section is processed over its whole
-- telescope, so each private binding lives in the innermost module whose
-- parameters it mentions and avoids the later, large filler and premise
-- types.
------------------------------------------------------------------------
module _
  {ℓx ℓy ℓz ℓa ℓp : Level}
  {X : Set ℓx} {P : X → Set ℓp}
  {Y : Set ℓy} {S : Y → Set ℓp}
  {Z : Set ℓz} {T̃ : Z → Set ℓp}
  {T : Set ℓa}
  (gX : isGroupoid X)
  (R : Y → T → X) (t : T)
  -- Y-to-X restrictions and paintings
  (rfq rfr rfs : Y → X)
  (Fq : (y : Y) → S y → P (rfq y))
  (Fr : (y : Y) → S y → P (rfr y))
  (Fs : (y : Y) → S y → P (rfs y))
  -- Z-to-Y restrictions and paintings
  {w⁺ r̂fr r̂fs r̂fsq r̂fsr r̂ss : Z → Y}
  {F̂r  : (z : Z) → T̃ z → S (r̂fr z)}
  {Ĝs  : (z : Z) → T̃ z → S (r̂fs z)}
  {F̂sq : (z : Z) → T̃ z → S (r̂fsq z)}
  {F̂sr : (z : Z) → T̃ z → S (r̂fsr z)}
  -- arity-point conjugator families
  (κqf : (z : Z) → rfq (w⁺ z) ≡ R (r̂fsq z) t)
  (κrf : (z : Z) → rfr (w⁺ z) ≡ R (r̂fsr z) t)
  (κsf : (z : Z) → rfs (w⁺ z) ≡ R (r̂ss z) t)
  -- face-commutation and painting-coherence families
  {Kqr : (z : Z) → rfq (r̂fr z) ≡ rfr (r̂fsq z)}
  (Hqr : (z : Z) (c : T̃ z)
         → PathP (λ i → P (Kqr z i)) (Fq (r̂fr z) (F̂r z c))
             (Fr (r̂fsq z) (F̂sq z c)))
  {Kqs : (z : Z) → rfq (r̂fs z) ≡ rfs (r̂fsq z)}
  (Hqs : (z : Z) (c : T̃ z)
         → PathP (λ i → P (Kqs z i)) (Fq (r̂fs z) (Ĝs z c))
             (Fs (r̂fsq z) (F̂sq z c)))
  {Krs : (z : Z) → rfr (r̂fs z) ≡ rfs (r̂fsr z)}
  (Hrs : (z : Z) (c : T̃ z)
         → PathP (λ i → P (Krs z i)) (Fr (r̂fs z) (Ĝs z c))
             (Fs (r̂fsr z) (F̂sr z c)))
  -- the Z-level points, conjugators and transported elements
  {mSb bK nRb bC nEb bD : Z}
  {dRK dEK dRC dRD dEC dED : Z}
  {κ'  : mSb ≡ bK} {cS̃ : T̃ mSb}
  {κ'C : nRb ≡ bC} {c̃C : T̃ nRb}
  {κ'E : nEb ≡ bD} {c̃E : T̃ nEb}
  -- the Z- and Y-level paths of the six filler packs
  {C2f' : dRK ≡ dRC} {D2f' : dEK ≡ dRD} {E1f : dEC ≡ dED}
  {C2K : r̂fr bK ≡ w⁺ dRK} {D2K : r̂fsq bK ≡ w⁺ dEK}
  {sC : r̂fs bC ≡ w⁺ dRC} {sD : r̂fs bD ≡ w⁺ dRD}
  {D2C : r̂fsq bC ≡ w⁺ dEC} {D1E1 : r̂fsr bD ≡ w⁺ dED}
  {KC2 : r̂fr mSb ≡ r̂fs nRb} {KD2 : r̂fsq mSb ≡ r̂fs nEb}
  {KE1 : r̂fsq nRb ≡ r̂fsr nEb}
  {E1K : r̂fsq dRK ≡ r̂fsr dEK}
  {qCb : r̂fsq dRC ≡ r̂ss dEC} {qDb : r̂fsr dRD ≡ r̂ss dED}
  -- the mid-level painting-coherence premises of the upper fillers
  (HCPC2 : PathP (λ i → S (KC2 i)) (F̂r mSb cS̃) (Ĝs nRb c̃C))
  (HCPD2 : PathP (λ i → S (KD2 i)) (F̂sq mSb cS̃) (Ĝs nEb c̃E))
  (HCPE1 : PathP (λ i → S (KE1 i)) (F̂sq nRb c̃C) (F̂sr nEb c̃E))
  -- the six base squares
  (sqK : Square (Kqr bK) (cong (λ y → R y t) E1K)
           (cong rfq C2K ∙ κqf dRK) (cong rfr D2K ∙ κrf dEK))
  (sqE1 : Square KE1 (cong w⁺ E1f)
            (cong r̂fsq κ'C ∙ D2C) (cong r̂fsr κ'E ∙ D1E1))
  (sqC2' : Square KC2 (cong w⁺ C2f')
             (cong r̂fr κ' ∙ C2K) (cong r̂fs κ'C ∙ sC))
  (sqD2' : Square KD2 (cong w⁺ D2f')
             (cong r̂fsq κ' ∙ D2K) (cong r̂fs κ'E ∙ sD))
  (sqC : Square (Kqs bC) (cong (λ y → R y t) qCb)
           (cong rfq sC ∙ κqf dRC) (cong rfs D2C ∙ κsf dEC))
  (sqD : Square (Krs bD) (cong (λ y → R y t) qDb)
           (cong rfr sD ∙ κrf dRD) (cong rfs D1E1 ∙ κsf dED))
  where
  private

    w : Y → X
    w y = R y t

    -- transported slice elements
    aSK = subst T̃ κ' cS̃
    ŝf  = subst-filler T̃ κ' cS̃
    ŝfC = subst-filler T̃ κ'C c̃C
    ŝfE = subst-filler T̃ κ'E c̃E
    lRC = subst T̃ κ'C c̃C
    lED = subst T̃ κ'E c̃E
    aLK = F̂r bK aSK
    aRK = F̂sq bK aSK
    XC  = Ĝs bC lRC
    aRC = F̂sq bC lRC
    XD  = Ĝs bD lED
    aRD = F̂sr bD lED
    jbK = mapComposeTail {P = P} rfq (cong r̂fr κ') C2K (κqf dRK)
    jbMC = mapComposeTail {P = P} rfq (cong r̂fs κ'C) sC (κqf dRC)
    jbE = mapComposeTail {P = P} rfs (cong r̂fsq κ'C) D2C (κsf dEC)
    jb0D = mapComposeTail {P = P} rfr (cong r̂fsq κ') D2K (κrf dEK)
    jbMD = mapComposeTail {P = P} rfr (cong r̂fs κ'E) sD (κrf dRD)
    jb1D = mapComposeTail {P = P} rfs (cong r̂fsr κ'E) D1E1 (κsf dED)
    κE1 : (jj : I) → rfs (w⁺ (E1f jj)) ≡ R (r̂ss (E1f jj)) t
    κE1 = λ jj → κsf (E1f jj)
    κC : (ii : I) → rfq (w⁺ (C2f' ii)) ≡ R (r̂fsq (C2f' ii)) t
    κC = λ ii → κqf (C2f' ii)
    κD : (ii : I) → rfr (w⁺ (D2f' ii)) ≡ R (r̂fsr (D2f' ii)) t
    κD = λ ii → κrf (D2f' ii)
    -- the lateral base squares, named so the cube's face families are
    -- single definitions
    L₀b = squareStack (λ m jj → Kqr (κ' m) jj) sqK
    L₁b = squareStack (λ m jj → rfs (sqE1 m jj)) (λ m jj → κE1 jj m)
    σub = squareStack (λ m ii → rfq (sqC2' m ii)) (λ m ii → κC ii m)
    σvb = squareStack (λ m ii → Kqs (κ'C m) ii) sqC
    σu'b = squareChangeSides σub (λ o m → σub m i0) jbMC
    LCb = squareChangeSides (squareCompose σu'b σvb) jbK
            (λ o m → jbE (~ o) m)
    σdb = squareStack (λ m ii → rfr (sqD2' m ii)) (λ m ii → κD ii m)
    σeb = squareStack (λ m ii → Krs (κ'E m) ii) sqD
    σd'b = squareChangeSides σdb (λ o m → σdb m i0) jbMD
    LDb = squareChangeSides (squareCompose σd'b σeb) jb0D
            (λ o m → jb1D (~ o) m)

  module _ where
    private

      -- the four fillers the laterals consume
      fillK = layerSquare {P = P} {rf0 = λ y → R y t} {F = Fq} {G = Fr}
                (Hqr bK aSK) sqK
      fillPE1 = layerSquare {P = S} {rf0 = w⁺} {F = F̂sq} {G = F̂sr}
                  HCPE1 sqE1
      fillC2 = layerSquare {P = S} {rf0 = w⁺} {F = F̂r} {G = Ĝs}
                 HCPC2 sqC2'
      fillD2 = layerSquare {P = S} {rf0 = w⁺} {F = F̂sq} {G = Ĝs}
                 HCPD2 sqD2'

      aE1 : (jj : I) → P (rfs (w⁺ (E1f jj)))
      aE1 = λ jj → Fs (w⁺ (E1f jj)) (fillPE1 i1 jj)
      aC : (ii : I) → P (rfq (w⁺ (C2f' ii)))
      aC = λ ii → Fq (w⁺ (C2f' ii)) (fillC2 i1 ii)
      aD : (ii : I) → P (rfr (w⁺ (D2f' ii)))
      aD = λ ii → Fr (w⁺ (D2f' ii)) (fillD2 i1 ii)

      -- the i = i0 lateral: the K-side conjugation composed with fillK
      L₀ : SquareP (λ m jj → P (L₀b m jj))
        (Hqr mSb cS̃)
        (cohLayerP {P = P} {rf0 = w} {F = Fq} {G = Fr}
          (Hqr bK aSK) sqK)
        (compPathP {P = P} (λ m → Hqr (κ' m) (ŝf m) i0)
           (λ m → fillK m i0))
        (compPathP {P = P} (λ m → Hqr (κ' m) (ŝf m) i1)
           (λ m → fillK m i1))
      L₀ = squareStackP {P = P} (λ m jj → Hqr (κ' m) (ŝf m) jj) fillK

      -- the i = i1 lateral: the s-side application of fillPE1 composed
      -- with the arity-point transport
      L₁ : SquareP (λ m jj → P (L₁b m jj))
        (λ jj → Fs (KE1 jj) (HCPE1 jj))
        (λ jj → subst P (κE1 jj) (aE1 jj))
        (compPathP {P = P} (λ m → Fs (sqE1 m i0) (fillPE1 m i0))
           (λ m → subst-filler P (κE1 i0) (aE1 i0) m))
        (compPathP {P = P} (λ m → Fs (sqE1 m i1) (fillPE1 m i1))
           (λ m → subst-filler P (κE1 i1) (aE1 i1) m))
      L₁ = squareStackP {P = P}
        (λ m jj → Fs (sqE1 m jj) (fillPE1 m jj))
        (λ m jj → subst-filler P (κE1 jj) (aE1 jj) m)

      -- the j = i0 lateral (the C face)
      σu = squareStackP {P = P}
        (λ m ii → Fq (sqC2' m ii) (fillC2 m ii))
        (λ m ii → subst-filler P (κC ii) (aC ii) m)
      ccK = mapComposeTailP {P = P} rfq (cong r̂fr κ') C2K (κqf dRK) Fq
        (λ m → F̂r (κ' m) (ŝf m)) (subst-filler S C2K aLK)
        (subst-filler P (κqf dRK) (aC i0))
      ccMC = mapComposeTailP {P = P} rfq (cong r̂fs κ'C) sC (κqf dRC) Fq
        (λ m → Ĝs (κ'C m) (ŝfC m)) (subst-filler S sC XC)
        (subst-filler P (κqf dRC) (aC i1))
      ccE = mapComposeTailP {P = P} rfs (cong r̂fsq κ'C) D2C (κsf dEC) Fs
        (λ m → F̂sq (κ'C m) (ŝfC m)) (subst-filler S D2C aRC)
        (subst-filler P (κsf dEC) (aE1 i0))
      σu' = squareChangeSidesP {P = P} σu (λ o m → σu m i0) ccMC
      -- the j = i1 lateral (the D face)
      σd = squareStackP {P = P}
        (λ m ii → Fr (sqD2' m ii) (fillD2 m ii))
        (λ m ii → subst-filler P (κD ii) (aD ii) m)
      cc0D = mapComposeTailP {P = P} rfr (cong r̂fsq κ') D2K (κrf dEK) Fr
        (λ m → F̂sq (κ' m) (ŝf m)) (subst-filler S D2K aRK)
        (subst-filler P (κrf dEK) (aD i0))
      ccMD = mapComposeTailP {P = P} rfr (cong r̂fs κ'E) sD (κrf dRD) Fr
        (λ m → Ĝs (κ'E m) (ŝfE m)) (subst-filler S sD XD)
        (subst-filler P (κrf dRD) (aD i1))
      cc1D = mapComposeTailP {P = P} rfs (cong r̂fsr κ'E) D1E1 (κsf dED) Fs
        (λ m → F̂sr (κ'E m) (ŝfE m)) (subst-filler S D1E1 aRD)
        (subst-filler P (κsf dED) (aE1 i1))
      σd' = squareChangeSidesP {P = P} σd (λ o m → σd m i0) ccMD

      -- the cube's stated output faces, named
      F0c = cohLayerP {P = P} {rf0 = w} {F = Fq} {G = Fr}
            (Hqr bK aSK) sqK
      F1c : PathP (λ jj → P (R (r̂ss (E1f jj)) t))
          (subst P (κE1 i0) (aE1 i0)) (subst P (κE1 i1) (aE1 i1))
      F1c = λ jj → subst P (κE1 jj) (aE1 jj)
      FCc : PathP (λ ii → P (((λ i' → R (r̂fsq (C2f' i')) t)
                              ∙ (λ i' → R (qCb i') t)) ii))
          (subst P (κqf dRK) (aC i0))
          (subst P (κsf dEC) (Fs (w⁺ dEC) (subst S D2C aRC)))
      FCc = compPathP {P = P} (λ ii → subst P (κC ii) (aC ii))
            (cohLayerP {P = P} {rf0 = w} {F = Fq} {G = Fs}
              (Hqs bC lRC) sqC)
      FDc : PathP (λ ii → P (((λ i' → R (r̂fsr (D2f' i')) t)
                              ∙ (λ i' → R (qDb i') t)) ii))
          (subst P (κrf dEK) (aD i0))
          (subst P (κsf dED) (Fs (w⁺ dED) (subst S D1E1 aRD)))
      FDc = compPathP {P = P} (λ ii → subst P (κD ii) (aD ii))
            (cohLayerP {P = P} {rf0 = w} {F = Fr} {G = Fs}
              (Hrs bD lED) sqD)

    module _
      -- the premise: the painting 2-coherence at the arity-point-restricted
      -- point, with the faces spelled as the laterals' premise-side faces
      {B₀ : Square (Kqr mSb) (cong rfs KE1)
              (cong rfq KC2 ∙ Kqs nRb) (cong rfr KD2 ∙ Krs nEb)}
      (σp : SquareP (λ i j → P (B₀ i j))
              (Hqr mSb cS̃)
              (λ jj → Fs (KE1 jj) (HCPE1 jj))
              (compPathP {P = P} (λ ii → Fq (KC2 ii) (HCPC2 ii)) (Hqs nRb c̃C))
              (compPathP {P = P} (λ ii → Fr (KD2 ii) (HCPD2 ii)) (Hrs nEb c̃E)))
      -- the goal base square, its side edges the laterals' pointwise
      -- composites
      (B₁ : Square (cong (λ y → R y t) E1K)
              (λ jj → R (r̂ss (E1f jj)) t)
              ((λ ii → R (r̂fsq (C2f' ii)) t) ∙ (λ ii → R (qCb ii) t))
              ((λ ii → R (r̂fsr (D2f' ii)) t) ∙ (λ ii → R (qDb ii) t)))
      where
      private
        -- the two lower fillers
        fillC = layerSquare {P = P} {rf0 = λ y → R y t} {F = Fq} {G = Fs}
                  (Hqs bC lRC) sqC
        fillD = layerSquare {P = P} {rf0 = λ y → R y t} {F = Fr} {G = Fs}
                  (Hrs bD lED) sqD


        LC : SquareP (λ m ii → P (LCb m ii))
          (compPathP {P = P} (λ ii → Fq (KC2 ii) (HCPC2 ii)) (Hqs nRb c̃C))
          (compPathP {P = P} (λ ii → subst P (κC ii) (aC ii))
            (cohLayerP {P = P} {rf0 = w} {F = Fq} {G = Fs}
              (Hqs bC lRC) sqC))
          (compPathP {P = P} (λ m → Hqr (κ' m) (ŝf m) i0)
             (λ m → fillK m i0))
          (compPathP {P = P} (λ m → Fs (sqE1 m i0) (fillPE1 m i0))
             (λ m → subst-filler P (κE1 i0) (aE1 i0) m))
        LC = squareChangeSidesP {P = P}
          (squareComposeP {P = P} σu'
            (squareStackP {P = P} (λ m ii → Hqs (κ'C m) (ŝfC m) ii) fillC))
          ccK (λ o m → ccE (~ o) m)
        LD : SquareP (λ m ii → P (LDb m ii))
          (compPathP {P = P} (λ ii → Fr (KD2 ii) (HCPD2 ii)) (Hrs nEb c̃E))
          (compPathP {P = P} (λ ii → subst P (κD ii) (aD ii))
            (cohLayerP {P = P} {rf0 = w} {F = Fr} {G = Fs}
              (Hrs bD lED) sqD))
          (compPathP {P = P} (λ m → Hqr (κ' m) (ŝf m) i1) (λ m → fillK m i1))
          (compPathP {P = P} (λ m → Fs (sqE1 m i1) (fillPE1 m i1))
             (λ m → subst-filler P (κE1 i1) (aE1 i1) m))
        LD = squareChangeSidesP {P = P}
          (squareComposeP {P = P} σd'
            (squareStackP {P = P} (λ m ii → Hrs (κ'E m) (ŝfE m) ii) fillD))
          cc0D (λ o m → cc1D (~ o) m)

      -- the layer 2-coherence at one arity point, with pointwise composite
      -- side faces: the painting 2-coherence premise transported across the
      -- isGroupoid interior along the four laterals
      coh2LayerP : SquareP (λ i j → P (B₁ i j)) F0c F1c FCc FDc
      coh2LayerP = squareCubeP {P = P} gX B₀ B₁ L₀ L₁ LC LD σp

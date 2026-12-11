------------------------------------------------------------------------
-- Bonak.GpdLemmas — the PathP kit one storey up, for the νGpd tower's
-- 2-dimensional coherences.
--
-- The νGpd tower states its coh2 coherences as dependent squares over
-- the 2-dimensional frame coherence. The kit provides dependent squares
-- (SquareP), the hexagon of dependent paths that these statements are
-- (HexagonP), and their pasting: stacking and composing squares,
-- changing their side edges, and the cells connecting a composite with
-- its image under pairing, under a map, or under application at an
-- argument. Over these it builds the layer square (layerSquare, the
-- interior of Bonak.RewLemmas' cohLayerP), the lateral cells of the
-- layer 2-coherence, and the layer 2-coherence itself
-- (coh2LayerP), whose cube is filled in a groupoid (isGroupoid→Cube —
-- the storey's single truncation principle).
--
-- A cell `foo` in a base type has its dependent version `fooP` over
-- it; `foo-fill` is the filler whose end face `foo` is. The two
-- compositions of squares have infix forms: `_∙v_` and `_∙vP_` for
-- squareStack and squareStackP, `_∙h_` and `_∙hP_` for squareCompose
-- and squareComposeP.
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
HexagonP : {ℓ1 ℓ2 ℓ3 ℓb ℓp₁ ℓp₂ ℓp₃ ℓq : Level}
  {A1 : Set ℓ1} {A2 : Set ℓ2} {A3 : Set ℓ3} {B : Set ℓb}
  {P1 : A1 → Set ℓp₁} {P2 : A2 → Set ℓp₂} {P3 : A3 → Set ℓp₃}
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
  where

  module _
    (X : Hexagon (λ x → x) (λ x → x) (λ x → x) a₁ e1A a₁' a₂ kA a₂')
    (Lsq : HexagonP B {f1 = λ x → x} {λ x → x} {λ x → x}
             (λ _ b → b) (λ _ b → b) (λ _ b → b) X b₁ e1B b₁' b₂ kB b₂')
    where

    fill : (m i j : I) → Σ A B
    fill m i j =
      hfill (λ m' → λ { (i = i0) → (kA j , kB j)
                      ; (i = i1) → (e1A j , e1B j)
                      ; (j = i0) → pairΣCompose a₁ a₂ b₁ b₂ (~ m') i
                      ; (j = i1) → pairΣCompose a₁' a₂' b₁' b₂' (~ m') i })
            (inS (X i j , Lsq i j)) m

    hex : Hexagon (λ x → x) (λ x → x) (λ x → x)
            (λ i → a₁ i , b₁ i) (λ i → e1A i , e1B i) (λ i → a₁' i , b₁' i)
            (λ i → a₂ i , b₂ i) (λ i → kA i , kB i) (λ i → a₂' i , b₂' i)
    hex i j = fill i1 i j

  -- The dependent version, one fibration storey up: a square of pairs
  -- in the Σ of a second-storey family M over Σ A B, from the square
  -- Csq of second components — which lives over `hex` itself, exactly
  -- as the tower's painting 2-coherence at suc p lives over the frame
  -- 2-coherence at suc p.
  module Dep
    {X : Hexagon (λ x → x) (λ x → x) (λ x → x) a₁ e1A a₁' a₂ kA a₂'}
    {ℓm : Level} {M : Σ A B → Set ℓm}
    (Lsq : HexagonP B {f1 = λ x → x} {λ x → x} {λ x → x}
             (λ _ b → b) (λ _ b → b) (λ _ b → b) X b₁ e1B b₁' b₂ kB b₂')
    {muc : M (xc , uc)} {mvc : M (yc , vc)} {mwc : M (zc , wc)}
    {g₁ : PathP (λ i → M (a₁ i , b₁ i)) muc mvc}
    {g₂ : PathP (λ i → M (a₂ i , b₂ i)) mvc mwc}
    {mud : M (xd , ud)} {mvd : M (yd , vd)} {mwd : M (zd , wd)}
    {g₁' : PathP (λ i → M (a₁' i , b₁' i)) mud mvd}
    {g₂' : PathP (λ i → M (a₂' i , b₂' i)) mvd mwd}
    {gK : PathP (λ j → M (kA j , kB j)) muc mud}
    {gE1 : PathP (λ j → M (e1A j , e1B j)) mwc mwd}
    (Csq : HexagonP M {f1 = λ x → x} {λ x → x} {λ x → x}
             (λ _ b → b) (λ _ b → b) (λ _ b → b) (hex X Lsq)
             g₁ gE1 g₁' g₂ gK g₂')
    where

    private
      face₀ : (j : I) → Σ (B (X i0 j)) (λ b → M (X i0 j , b))
      face₀ j = (kB j , gK j)
      face₁ : (j : I) → Σ (B (X i1 j)) (λ b → M (X i1 j , b))
      face₁ j = (e1B j , gE1 j)

    hexP : HexagonP (λ x → Σ (B x) (λ b → M (x , b)))
        {f1 = λ x → x} {λ x → x} {λ x → x}
        (λ _ b → b) (λ _ b → b) (λ _ b → b) X
        (λ i → b₁ i , g₁ i) (λ j → face₁ j) (λ i → b₁' i , g₁' i)
        (λ i → b₂ i , g₂ i) (λ j → face₀ j) (λ i → b₂' i , g₂' i)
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

  infixr 30 _∙v_
  _∙v_ = squareStack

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

  infixr 30 _∙h_
  _∙h_ = squareCompose

-- The dependent versions of the two compositions, over a family P
-- given explicitly: an infix use cannot name the family, and opening
-- `Over P` fixes it.
module Over {ℓ ℓ' : Level} {X : Set ℓ} (P : X → Set ℓ') where

  module _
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

    infixr 30 _∙vP_
    _∙vP_ = squareStackP

  module _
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

    infixr 30 _∙hP_
    _∙hP_ = squareComposeP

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

-- Changing the two side edges of a square along cells with degenerate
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

-- A dependent square in a Π-family of restrictions, at a fixed
-- argument: side faces that are applications of composites, from side
-- faces that are composites of the applications. `base` is the base
-- square with pointwise composite side edges; `closeP` carries a
-- square over it to the given base.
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
    eval : (x : A) → ((t' : T) → P (R x t')) → P (R x t)
    eval x f = f t

    module C = ΠappCompose {P = P} R αC βC t
    module D = ΠappCompose {P = P} R αD βD t

  base : Hexagon (λ x → R x t) (λ x → x) (λ x → R x t)
           pC a₁ pD (λ i → R (qC i) t) a₀ (λ i → R (qD i) t)
  base = squareChangeSides BG (λ o i → C.csq (~ o) i) (λ o i → D.csq (~ o) i)

  closeP : {F₀ : PathP (λ j → P (a₀ j)) (uC t) (uD t)}
          {F₁ : PathP (λ j → P (a₁ j)) (wC t) (wD t)}
        → HexagonP P {f1 = λ x → R x t} {λ x → x} {λ x → R x t}
            eval (λ _ b → b) eval base
            αC F₁ αD (λ i → βC i t) F₀ (λ i → βD i t)
        → SquareP (λ i j → P (BG i j)) F₀ F₁
            (λ i → compPathP {P = λ a → (t' : T) → P (R a t')} αC βC i t)
            (λ i → compPathP {P = λ a → (t' : T) → P (R a t')} αD βD i t)
  closeP G' =
    squareRevertSidesP {P = P} (λ o i → C.csqP (~ o) i) (λ o i → D.csqP (~ o) i) G'

-- A map applied to a composite and followed by a path, against the
-- reassociated composite of the applications, as one filler.
-- The interior at fill stage k = i0 is rf of the (reversed) compPath
-- filler of p and q, whose o-edges are rf ((p ∙ q) m) and rf (p m);
-- the m = i1 wall is compPath-filler' (cong rf q) r, whose o-edges
-- are r and cong rf q ∙ r. Composing against that wall makes the
-- o = i0 face literally (cong rf (p ∙ q)) ∙ r and the o = i1 face
-- literally cong rf p ∙ (cong rf q ∙ r), definitionally (hfill at i1
-- is hcomp; compPath-filler' at j = i0 / j = i1 is r / cong rf q ∙ r).
-- mapComposeTailP is the same composition one fiber up.
module _ {ℓa ℓx : Level} {A : Set ℓa} {X : Set ℓx}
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

  module _ {ℓp ℓs : Level} {P : X → Set ℓp} {S : A → Set ℓs}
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

-- A cube with four lateral squares sharing their corner paths.
-- Slicing the laterals at m gives the boundary of the square at m.
Cube : {A : Set ℓ} {a₀₀ a₀₁ a₁₀ a₁₁ : I → A}
  (a₀₋ : (m : I) → a₀₀ m ≡ a₀₁ m) (a₁₋ : (m : I) → a₁₀ m ≡ a₁₁ m)
  (a₋₀ : (m : I) → a₀₀ m ≡ a₁₀ m) (a₋₁ : (m : I) → a₀₁ m ≡ a₁₁ m)
  (sq₀ : Square (a₀₋ i0) (a₁₋ i0) (a₋₀ i0) (a₋₁ i0))
  (sq₁ : Square (a₀₋ i1) (a₁₋ i1) (a₋₀ i1) (a₋₁ i1)) → Set ℓ
Cube a₀₋ a₁₋ a₋₀ a₋₁ sq₀ sq₁ =
  PathP (λ m → Square (a₀₋ m) (a₁₋ m) (a₋₀ m) (a₋₁ m)) sq₀ sq₁

-- A choice of filler for every cube boundary in A.
CubeFiller : Set ℓ → Set ℓ
CubeFiller A =
  {a₀₀ a₀₁ a₁₀ a₁₁ : I → A}
  {a₀₋ : (m : I) → a₀₀ m ≡ a₀₁ m} {a₁₋ : (m : I) → a₁₀ m ≡ a₁₁ m}
  {a₋₀ : (m : I) → a₀₀ m ≡ a₁₀ m} {a₋₁ : (m : I) → a₀₁ m ≡ a₁₁ m}
  (sq₀ : Square (a₀₋ i0) (a₁₋ i0) (a₋₀ i0) (a₋₁ i0))
  (sq₁ : Square (a₀₋ i1) (a₁₋ i1) (a₋₀ i1) (a₋₁ i1))
  → Cube a₀₋ a₁₋ a₋₀ a₋₁ sq₀ sq₁

-- The square type of each slice is a proposition in a groupoid.
isGroupoid→Cube : {A : Set ℓ} → isGroupoid A → CubeFiller A
isGroupoid→Cube gA {a₀₋ = a₀₋} {a₁₋} {a₋₀} {a₋₁} sq₀ sq₁ =
  isProp→PathP
    (λ m → isSet→isPropPathP (λ i → a₋₀ m i ≡ a₋₁ m i)
             (gA (a₋₀ m i1) (a₋₁ m i1)) (a₀₋ m) (a₁₋ m))
    sq₀ sq₁

-- Compose a dependent square across a cube with four prescribed
-- dependent lateral faces.
module _ {ℓ ℓ' : Level} {X : Set ℓ} {P : X → Set ℓ'}
  {a₀₀ a₀₁ a₁₀ a₁₁ : I → X}
  {a₀₋ : (m : I) → a₀₀ m ≡ a₀₁ m} {a₁₋ : (m : I) → a₁₀ m ≡ a₁₁ m}
  {a₋₀ : (m : I) → a₀₀ m ≡ a₁₀ m} {a₋₁ : (m : I) → a₀₁ m ≡ a₁₁ m}
  (sq₀ : Square (a₀₋ i0) (a₁₋ i0) (a₋₀ i0) (a₋₁ i0))
  (sq₁ : Square (a₀₋ i1) (a₁₋ i1) (a₋₀ i1) (a₋₁ i1))
  (cube : Cube a₀₋ a₁₋ a₋₀ a₋₁ sq₀ sq₁)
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
    comp′ (λ m → P (cube m i j))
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
  (sq : Hexagon rfF rf0 rfG C2 E1 D2 C1 K D1)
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
-- The lateral cells of the layer 2-coherence. The two basic kinds each
-- stack a naturality square, obtained by λ-abstraction, with a layer
-- square; the third composes one of each kind.
------------------------------------------------------------------------

-- A layer square extended along a path κ in the source of its painting
-- coherence: the coherence family along κ, stacked on the layer square
-- at the far end of κ.
module _ {ℓz ℓx : Level} {Z : Set ℓz} {X : Set ℓx}
  {a b : Z → X} (K : (z : Z) → a z ≡ b z)
  {z₀ z₁ : Z} (κ : z₀ ≡ z₁)
  {x₀ x₁ : X} {bot : x₀ ≡ x₁} {c : a z₁ ≡ x₀} {d : b z₁ ≡ x₁}
  (sq : Square (K z₁) bot c d)
  where

  layerSquareNat : Square (K z₀) bot (cong a κ ∙ c) (cong b κ ∙ d)
  layerSquareNat = (λ m j → K (κ m) j) ∙v sq

module _ {ℓz ℓc ℓt ℓx ℓp ℓs : Level}
  {Z : Set ℓz} {C : Z → Set ℓc}
  {T1 : Set ℓt} {T2 T3 : Set ℓs} {X : Set ℓx} {P : X → Set ℓp}
  {S2 : T2 → Set ℓp} {S3 : T3 → Set ℓp}
  {rf0 : T1 → X} {rfF : T2 → X} {rfG : T3 → X}
  (F : (m : T2) → S2 m → P (rfF m))
  (G : (n : T3) → S3 n → P (rfG n))
  {u : Z → T2} {v : Z → T3}
  {U : (z : Z) → C z → S2 (u z)} {V : (z : Z) → C z → S3 (v z)}
  {K : (z : Z) → rfF (u z) ≡ rfG (v z)}
  (H : (z : Z) (c : C z)
       → PathP (λ i → P (K z i)) (F (u z) (U z c)) (G (v z) (V z c)))
  {z₀ z₁ : Z} (κ : z₀ ≡ z₁) (c : C z₀)
  {d1 d2 : T1} {E1 : d1 ≡ d2}
  {m2 : T2} {C2 : u z₁ ≡ m2} {n2 : T3} {D2 : v z₁ ≡ n2}
  {C1 : rfF m2 ≡ rf0 d1} {D1 : rfG n2 ≡ rf0 d2}
  (sq : Hexagon rfF rf0 rfG C2 E1 D2 C1 (K z₁) D1)
  where

  private
    open Over P
    ĉ = subst-filler C κ c
    fill = layerSquare {P = P} {rf0 = rf0} {F = F} {G = G}
             (H z₁ (subst C κ c)) sq

  layerSquareNatP : SquareP (λ m j → P (layerSquareNat K κ sq m j))
      (H z₀ c)
      (cohLayerP {P = P} {rf0 = rf0} {F = F} {G = G} (H z₁ (subst C κ c)) sq)
      (compPathP {P = P} (λ m → H (κ m) (ĉ m) i0) (λ m → fill m i0))
      (compPathP {P = P} (λ m → H (κ m) (ĉ m) i1) (λ m → fill m i1))
  layerSquareNatP = (λ m j → H (κ m) (ĉ m) j) ∙vP fill

-- A layer square one storey up, mapped by a painting restriction F and
-- stacked on the transport of its far side along the family κ.
module _ {ℓz ℓy ℓx : Level} {Z : Set ℓz} {Y : Set ℓy} {X : Set ℓx}
  (rf : Y → X) {w⁺ : Z → Y} {g : Z → X}
  (κ : (z : Z) → rf (w⁺ z) ≡ g z)
  {d1 d2 : Z} {E1 : d1 ≡ d2}
  {y₀ y₁ : Y} {top : y₀ ≡ y₁} {c : y₀ ≡ w⁺ d1} {d : y₁ ≡ w⁺ d2}
  (sq : Square top (cong w⁺ E1) c d)
  where

  layerSquareMap : Hexagon rf g rf c E1 d (κ d1) (cong rf top) (κ d2)
  layerSquareMap = (λ m j → rf (sq m j)) ∙v (λ m j → κ (E1 j) m)

module _ {ℓz ℓy ℓx ℓp ℓs : Level}
  {Z : Set ℓz} {Y : Set ℓy} {X : Set ℓx} {T2 T3 : Set ℓs}
  {P : X → Set ℓp} {S : Y → Set ℓp}
  {S2 : T2 → Set ℓp} {S3 : T3 → Set ℓp}
  {rf : Y → X} (F : (y : Y) → S y → P (rf y))
  {w⁺ : Z → Y} {g : Z → X}
  (κ : (z : Z) → rf (w⁺ z) ≡ g z)
  {rfF : T2 → Y} {rfG : T3 → Y}
  (F' : (m : T2) → S2 m → S (rfF m))
  (G' : (n : T3) → S3 n → S (rfG n))
  {d1 d2 : Z} {E1 : d1 ≡ d2}
  {m1 m2 : T2} {C2 : m1 ≡ m2} {n1 n2 : T3} {D2 : n1 ≡ n2}
  {C1 : rfF m2 ≡ w⁺ d1} {D1 : rfG n2 ≡ w⁺ d2} {K : rfF m1 ≡ rfG n1}
  {aL : S2 m1} {aR : S3 n1}
  (HCP : PathP (λ i → S (K i)) (F' m1 aL) (G' n1 aR))
  (sq : Hexagon rfF w⁺ rfG C2 E1 D2 C1 K D1)
  where

  private
    open Over P
    fill = layerSquare {P = S} {rf0 = w⁺} {F = F'} {G = G'} HCP sq
    a : (j : I) → P (rf (w⁺ (E1 j)))
    a j = F (w⁺ (E1 j)) (fill i1 j)

  layerSquareMapP : SquareP (λ m j → P (layerSquareMap rf κ sq m j))
      (λ j → F (K j) (HCP j))
      (λ j → subst P (κ (E1 j)) (a j))
      (compPathP {P = P} (λ m → F (sq m i0) (fill m i0))
         (λ m → subst-filler P (κ (E1 i0)) (a i0) m))
      (compPathP {P = P} (λ m → F (sq m i1) (fill m i1))
         (λ m → subst-filler P (κ (E1 i1)) (a i1) m))
  layerSquareMapP =
    (λ m j → F (sq m j) (fill m j))
    ∙vP (λ m j → subst-filler P (κ (E1 j)) (a j) m)

-- The composite lateral cell: a layerSquareMapP composed with the
-- layerSquareNatP that starts where it ends. Three mapComposeTailP
-- cells reassociate the junction edge and the two side faces: the left
-- side into the split form a layerSquareNatP has, the right side into
-- the mapped form a layerSquareMapP has.
module LayerSquareMapNat {ℓx ℓy ℓz : Level} {X : Set ℓx} {Y : Set ℓy} {Z : Set ℓz}
  (w : Y → X) {rfA rfB : Y → X}
  {w⁺ r̂a r̂s r̂b r̂ss : Z → Y}
  (κA : (z : Z) → rfA (w⁺ z) ≡ w (r̂b z))
  (κB : (z : Z) → rfB (w⁺ z) ≡ w (r̂ss z))
  {K : (z : Z) → rfA (r̂s z) ≡ rfB (r̂b z)}
  {m₀ b₀ : Z} (κ₀ : m₀ ≡ b₀) {n₀ b₁ : Z} (κ₁ : n₀ ≡ b₁)
  {d₀ d₁ d₂ : Z} {e : d₀ ≡ d₁} {q : r̂b d₁ ≡ r̂ss d₂}
  {C2 : r̂a b₀ ≡ w⁺ d₀} {sC : r̂s b₁ ≡ w⁺ d₁} {D2 : r̂b b₁ ≡ w⁺ d₂}
  {K⁺ : r̂a m₀ ≡ r̂s n₀}
  (sq⁺ : Hexagon r̂a w⁺ r̂s κ₀ e κ₁ C2 K⁺ sC)
  (sq : Hexagon rfA w rfB sC q D2 (κA d₁) (K b₁) (κB d₂))
  where

  private
    mapb = layerSquareMap rfA κA sq⁺

  layerSquareMapNat =
    squareChangeSides
      (squareChangeSides mapb (λ o m → mapb m i0)
         (mapComposeTail rfA (cong r̂s κ₁) sC (κA d₁))
       ∙h layerSquareNat K κ₁ sq)
      (mapComposeTail rfA (cong r̂a κ₀) C2 (κA d₀))
      (λ o m → mapComposeTail rfB (cong r̂b κ₁) D2 (κB d₂) (~ o) m)

  module _ {ℓp : Level} {P : X → Set ℓp} {S : Y → Set ℓp} {C : Z → Set ℓp}
    (FA : (y : Y) → S y → P (rfA y))
    (FB : (y : Y) → S y → P (rfB y))
    (F̂a : (z : Z) → C z → S (r̂a z))
    (Ĝs : (z : Z) → C z → S (r̂s z))
    (F̂b : (z : Z) → C z → S (r̂b z))
    (H : (z : Z) (c : C z)
         → PathP (λ i → P (K z i)) (FA (r̂s z) (Ĝs z c)) (FB (r̂b z) (F̂b z c)))
    (c₀ : C m₀) (c₁ : C n₀)
    (HCP : PathP (λ i → S (K⁺ i)) (F̂a m₀ c₀) (Ĝs n₀ c₁))
    where

    private
      open Over P
      ĉ₀ = subst-filler C κ₀ c₀
      ĉ₁ = subst-filler C κ₁ c₁
      a₀ = F̂a b₀ (subst C κ₀ c₀)
      a₁ = Ĝs b₁ (subst C κ₁ c₁)
      a₂ = F̂b b₁ (subst C κ₁ c₁)
      aA : (i : I) → P (rfA (w⁺ (e i)))
      aA i = FA (w⁺ (e i))
        (cohLayerP {P = S} {rf0 = w⁺} {F = F̂a} {G = Ĝs} HCP sq⁺ i)
      tA₀ = subst-filler P (κA d₀) (aA i0)
      tA₁ = subst-filler P (κA d₁) (aA i1)
      tB = subst-filler P (κB d₂) (FB (w⁺ d₂) (subst S D2 a₂))
      mapP = layerSquareMapP {P = P} FA κA F̂a Ĝs HCP sq⁺

    layerSquareMapNatP : SquareP (λ m i → P (layerSquareMapNat m i))
        (compPathP {P = P} (λ i → FA (K⁺ i) (HCP i)) (H n₀ c₁))
        (compPathP {P = P} (λ i → subst P (κA (e i)) (aA i))
          (cohLayerP {P = P} {rf0 = w} {F = FA} {G = FB}
            (H b₁ (subst C κ₁ c₁)) sq))
        (compPathP {P = P} (λ m → FA (r̂a (κ₀ m)) (F̂a (κ₀ m) (ĉ₀ m)))
          (compPathP {P = P} (λ m → FA (C2 m) (subst-filler S C2 a₀ m)) tA₀))
        (compPathP {P = P}
          (λ i → FB ((cong r̂b κ₁ ∙ D2) i)
                   (compPathP {P = S} (λ m → F̂b (κ₁ m) (ĉ₁ m))
                      (subst-filler S D2 a₂) i))
          tB)
    layerSquareMapNatP =
      squareChangeSidesP {P = P}
        (squareChangeSidesP {P = P} mapP (λ o m → mapP m i0)
           (mapComposeTailP rfA (cong r̂s κ₁) sC (κA d₁) {P = P} FA
              (λ m → Ĝs (κ₁ m) (ĉ₁ m)) (subst-filler S sC a₁) tA₁)
         ∙hP layerSquareNatP {P = P} {rf0 = w} FA FB H κ₁ c₁ sq)
        (mapComposeTailP rfA (cong r̂a κ₀) C2 (κA d₀) {P = P} FA
           (λ m → F̂a (κ₀ m) (ĉ₀ m)) (subst-filler S C2 a₀) tA₀)
        (λ o m → mapComposeTailP rfB (cong r̂b κ₁) D2 (κB d₂) {P = P} FB
                   (λ m' → F̂b (κ₁ m') (ĉ₁ m')) (subst-filler S D2 a₂) tB
                   (~ o) m)

open LayerSquareMapNat public

------------------------------------------------------------------------
-- The layer 2-coherence at one arity point, stated over abstract
-- families.
--
-- The proof takes four lateral cells as the lateral faces of a cube
-- and transports the painting 2-coherence across the supplied
-- frame permutahedron. Each single-cell face is a basic lateral cell,
-- layerSquareNatP at i = i0 and layerSquareMapP at i = i1; each
-- composite face is a layerSquareMapNatP.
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
-- faces. The six base squares are those of the six layer squares the
-- lateral cells contain; HCPC2, HCPD2 and HCPE1 are the painting
-- coherences of the three upper ones. The result has pointwise
-- composite side faces, over a base B₁ with pointwise composite side
-- edges.
--
-- The premise and B₁ are bound in a nested anonymous module: every
-- definition in a section is processed over its whole telescope, so
-- the private bindings stay outside it.
------------------------------------------------------------------------
module _ {ℓx ℓy ℓz ℓa : Level} {X : Set ℓx} {Y : Set ℓy} {Z : Set ℓz}
  {T : Set ℓa} (R : Y → T → X) (t : T)
  {rfq rfr rfs : Y → X} {w⁺ r̂fr r̂fs r̂fsq r̂fsr r̂ss : Z → Y}
  -- arity-point conjugator families
  (κqf : (z : Z) → rfq (w⁺ z) ≡ R (r̂fsq z) t)
  (κrf : (z : Z) → rfr (w⁺ z) ≡ R (r̂fsr z) t)
  (κsf : (z : Z) → rfs (w⁺ z) ≡ R (r̂ss z) t)
  -- frame face-commutation coherences
  {Kqr : (z : Z) → rfq (r̂fr z) ≡ rfr (r̂fsq z)}
  {Kqs : (z : Z) → rfq (r̂fs z) ≡ rfs (r̂fsq z)}
  {Krs : (z : Z) → rfr (r̂fs z) ≡ rfs (r̂fsr z)}
  {mSb bK nRb bC nEb bD : Z}
  {dRK dEK dRC dRD dEC dED : Z}
  {κ'  : mSb ≡ bK}
  {κ'C : nRb ≡ bC}
  {κ'E : nEb ≡ bD}
  -- the Z- and Y-level paths of the six filler packs
  {C2f' : dRK ≡ dRC} {D2f' : dEK ≡ dRD} {E1f : dEC ≡ dED}
  {C2K : r̂fr bK ≡ w⁺ dRK} {D2K : r̂fsq bK ≡ w⁺ dEK}
  {sC : r̂fs bC ≡ w⁺ dRC} {sD : r̂fs bD ≡ w⁺ dRD}
  {D2C : r̂fsq bC ≡ w⁺ dEC} {D1E1 : r̂fsr bD ≡ w⁺ dED}
  {KC2 : r̂fr mSb ≡ r̂fs nRb} {KD2 : r̂fsq mSb ≡ r̂fs nEb}
  {KE1 : r̂fsq nRb ≡ r̂fsr nEb}
  {E1K : r̂fsq dRK ≡ r̂fsr dEK}
  {qCb : r̂fsq dRC ≡ r̂ss dEC} {qDb : r̂fsr dRD ≡ r̂ss dED}
  -- the six base squares
  (sqK : Hexagon rfq (λ y → R y t) rfr C2K E1K D2K (κqf dRK) (Kqr bK) (κrf dEK))
  (sqE1 : Hexagon r̂fsq w⁺ r̂fsr κ'C E1f κ'E D2C KE1 D1E1)
  (sqC2' : Hexagon r̂fr w⁺ r̂fs κ' C2f' κ'C C2K KC2 sC)
  (sqD2' : Hexagon r̂fsq w⁺ r̂fs κ' D2f' κ'E D2K KD2 sD)
  (sqC : Hexagon rfq (λ y → R y t) rfs sC qCb D2C (κqf dRC) (Kqs bC) (κsf dEC))
  (sqD : Hexagon rfr (λ y → R y t) rfs sD qDb D1E1 (κrf dRD) (Krs bD) (κsf dED))
  where

  private
    w : Y → X
    w y = R y t

    module C = LayerSquareMapNat w {rfA = rfq} {rfB = rfs}
      {w⁺ = w⁺} {r̂a = r̂fr} {r̂s = r̂fs} {r̂b = r̂fsq} {r̂ss = r̂ss}
      κqf κsf {K = Kqs} κ' κ'C {e = C2f'} {q = qCb}
      {C2 = C2K} {sC = sC} {D2 = D2C} {K⁺ = KC2} sqC2' sqC
    module D = LayerSquareMapNat w {rfA = rfr} {rfB = rfs}
      {w⁺ = w⁺} {r̂a = r̂fsq} {r̂s = r̂fs} {r̂b = r̂fsr} {r̂ss = r̂ss}
      κrf κsf {K = Krs} κ' κ'E {e = D2f'} {q = qDb}
      {C2 = D2K} {sC = sD} {D2 = D1E1} {K⁺ = KD2} sqD2' sqD

  module FrameHexagons
    (B₀ : Hexagon rfq rfs rfr KC2 KE1 KD2 (Kqs nRb) (Kqr mSb) (Krs nEb))
    (B₁ : Hexagon (λ z → w (r̂fsq z)) (λ z → w (r̂ss z)) (λ z → w (r̂fsr z))
            C2f' E1f D2f' (cong w qCb) (cong w E1K) (cong w qDb))
    where

    -- The four lateral squares paste the six intermediate hexagons
    -- with the naturality squares of the frame maps.
    Permutahedron : Set ℓx
    Permutahedron = Cube
      (λ m → layerSquareNat Kqr κ' sqK m)
      (λ m → layerSquareMap rfs {w⁺ = w⁺} κsf {E1 = E1f} sqE1 m)
      (λ m → C.layerSquareMapNat m)
      (λ m → D.layerSquareMapNat m) B₀ B₁

    -- Specialize the filler over abstract frames. Inferring the
    -- lateral faces at concrete tower types expands the term checked
    -- in the recursive painting coherence.
    fillPermutahedron : CubeFiller X → Permutahedron
    fillPermutahedron fillCube = fillCube B₀ B₁

  open FrameHexagons public using (Permutahedron)

  module _ {ℓp : Level} {P : X → Set ℓp} {S : Y → Set ℓp} {T̃ : Z → Set ℓp}
    (Fq : (y : Y) → S y → P (rfq y))
    (Fr : (y : Y) → S y → P (rfr y))
    (Fs : (y : Y) → S y → P (rfs y))
    {F̂r  : (z : Z) → T̃ z → S (r̂fr z)}
    {Ĝs  : (z : Z) → T̃ z → S (r̂fs z)}
    {F̂sq : (z : Z) → T̃ z → S (r̂fsq z)}
    {F̂sr : (z : Z) → T̃ z → S (r̂fsr z)}
    (Hqr : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Kqr z i)) (Fq (r̂fr z) (F̂r z c))
               (Fr (r̂fsq z) (F̂sq z c)))
    (Hqs : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Kqs z i)) (Fq (r̂fs z) (Ĝs z c))
               (Fs (r̂fsq z) (F̂sq z c)))
    (Hrs : (z : Z) (c : T̃ z)
           → PathP (λ i → P (Krs z i)) (Fr (r̂fs z) (Ĝs z c))
               (Fs (r̂fsr z) (F̂sr z c)))
    {cS̃ : T̃ mSb} {c̃C : T̃ nRb} {c̃E : T̃ nEb}
    -- the mid-level painting-coherence premises of the upper fillers
    {HCPC2 : PathP (λ i → S (KC2 i)) (F̂r mSb cS̃) (Ĝs nRb c̃C)}
    {HCPD2 : PathP (λ i → S (KD2 i)) (F̂sq mSb cS̃) (Ĝs nEb c̃E)}
    {HCPE1 : PathP (λ i → S (KE1 i)) (F̂sq nRb c̃C) (F̂sr nEb c̃E)}
    where

    private
      -- the four laterals, at i = i0, i = i1, j = i0 and j = i1
      L₀ = layerSquareNatP {P = P} {rf0 = w} Fq Fr Hqr κ' cS̃ sqK
      L₁ = layerSquareMapP {P = P} Fs κsf F̂sq F̂sr HCPE1 sqE1
      LC = C.layerSquareMapNatP {P = P} Fq Fs F̂r Ĝs F̂sq Hqs cS̃ c̃C HCPC2
      LD = D.layerSquareMapNatP {P = P} Fr Fs F̂sq Ĝs F̂sr Hrs cS̃ c̃E HCPD2

    module LayerCoherence
      -- the premise: the painting 2-coherence at the arity-point-restricted
      -- point
      {B₀ : Hexagon rfq rfs rfr KC2 KE1 KD2 (Kqs nRb) (Kqr mSb) (Krs nEb)}
      (σp : HexagonP P Fq Fs Fr B₀ HCPC2 HCPE1 HCPD2
              (Hqs nRb c̃C) (Hqr mSb cS̃) (Hrs nEb c̃E))
      -- the goal base square, its side edges the laterals' pointwise
      -- composites
      (B₁ : Hexagon (λ z → w (r̂fsq z)) (λ z → w (r̂ss z)) (λ z → w (r̂fsr z))
              C2f' E1f D2f' (cong w qCb) (cong w E1K) (cong w qDb))
      where

      open FrameHexagons B₀ B₁ public using (fillPermutahedron)

      -- Transport the premise across the supplied frame coherence.
      coh2LayerP : Permutahedron B₀ B₁ → HexagonP P
        (λ z u → subst P (κqf z) (Fq (w⁺ z) u))
        (λ z u → subst P (κsf z) (Fs (w⁺ z) u))
        (λ z u → subst P (κrf z) (Fr (w⁺ z) u)) B₁
        (cohLayerP {P = S} {rf0 = w⁺} {F = F̂r} {G = Ĝs} HCPC2 sqC2')
        (cohLayerP {P = S} {rf0 = w⁺} {F = F̂sq} {G = F̂sr} HCPE1 sqE1)
        (cohLayerP {P = S} {rf0 = w⁺} {F = F̂sq} {G = Ĝs} HCPD2 sqD2')
        (cohLayerP {P = P} {rf0 = w} {F = Fq} {G = Fs} (Hqs bC (subst T̃ κ'C c̃C)) sqC)
        (cohLayerP {P = P} {rf0 = w} {F = Fq} {G = Fr} (Hqr bK (subst T̃ κ' cS̃)) sqK)
        (cohLayerP {P = P} {rf0 = w} {F = Fr} {G = Fs} (Hrs bD (subst T̃ κ'E c̃E)) sqD)
      coh2LayerP cell = squareCubeP {P = P}
        {a₀₋ = λ m → layerSquareNat Kqr κ' sqK m}
        {a₁₋ = λ m → layerSquareMap rfs {w⁺ = w⁺} κsf {E1 = E1f} sqE1 m}
        {a₋₀ = λ m → C.layerSquareMapNat m} {a₋₁ = λ m → D.layerSquareMapNat m}
        B₀ B₁ cell L₀ L₁ LC LD σp

    open LayerCoherence public using (coh2LayerP)

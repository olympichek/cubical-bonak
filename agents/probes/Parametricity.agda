{-# OPTIONS --no-require-unique-meta-solutions #-}
module agents.probes.Parametricity where

open import Bonak.Parametricity.νType
open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
open import Bonak.Lib.Prefix using (snoc)
open import Bonak.Lib.Truncation using (isNType; isProp; isSet; isGroupoid)

level : ∀ n → NType n ≡ Σ Set (isNType n)
level n = refl

universe-level : ∀ n → Code (HTypeUniverse n) ≡ NType n
universe-level n = refl

props : NType 0 ≡ Σ Set isProp
props = refl

setsAtOne : NType 1 ≡ Σ Set isSet
setsAtOne = refl

groupoidsAtTwo : NType 2 ≡ Σ Set isGroupoid
groupoidsAtTwo = refl

-- The tower observations and their reductions require no Leibniz argument.
module _ (T : Set) where
  module A = νTypes T
  start : νTypes T → νType→ T 0 tt*
  start x = x

  first : νTypes T → Set
  first x = A.this x tt

  second : (x : νTypes T) → (T → first x) → Set
  second x a = A.this (A.next x) (tt , a)

  module _ (h : ℕ) where
    module B = νhTypes T h

    start-n : νhTypes T h → νhType→ T h 0 tt*
    start-n x = x

    first-n : νhTypes T h → NType (suc h)
    first-n x = B.this x tt

    second-n : (x : νhTypes T h) → (T → first-n x .fst) → NType (suc h)
    second-n x a = B.this (B.next x) (tt , a)

    bound : ∀ n (d : B.PreAt n) → Contains (HTypeUniverse (suc h)) (B.fullframe n d)
    bound = B.fullframe-in

module _ (T : Set) (V : Universe) where
  open Tower T V

  module _ (n : ℕ) (d : PreAt n) (x : ν→ n d) where
    continuation : ν→ (suc n) (d , this x , coh x)
    continuation = next x

    stored : (F : FilAt n d) (c : CohAt n d) (v : ν→ (suc n) (d , F , c)) →
      coh (extend F c v) ≡ c
    stored F c v = refl

  -- The current stream of an extended prefix is the one just stored.
  current-step : ∀ n (d : PreAt n) (E : FilAt n d) (t : CohAt n d) →
    current (suc n) (d , E , t) ≡ t
  current-step n d E t = refl

-- Reductions of the operations with variable length, indices and stores.
module _ {T : Set} {n : ℕ} {S : Store n} (p k : ℕ) where
  frame-step : (s : Choices S) (D : Pre T S) →
    frame (suc p) k (past s (suc p)) D ≡
    Σ (frame p (suc k) (past s p) D) (layer p k (past s p) D)
  frame-step s D = refl

  painting-step : (s : Choices S) (D : Pre T S) (E : Fil s D)
    (d : frame p (suc k) (past s p) D) →
    painting p (suc k) s D E d ≡
    Σ (layer p k (past s p) D d) (λ l → painting (suc p) k s D E (d , l))
  painting-step s D E d = refl

  module _ {s : Choices S} (t : Choices (S , s)) (D : Pre T (S , s)) (E : Fil t D) where
    zero-face : (ε : T) (d : frame p (suc k) (past t p) D)
      (l : layer p k (past t p) D d) (e : painting (suc p) k t D E (d , l)) →
      restr-painting p k t D E 0 tt ε d (l , e) ≡ l ε
    zero-face ε d l e = refl

    module _ (u : Choices ((S , s) , t)) where
      first-coherence : ∀ q .(h : q ≤ k) r .(g : r ≤ q) (ε ω : T)
        (d : frame p (k +2) (past u p) (snoc D E)) →
        restr-frame p k (past t p) D q h ε
          (restr-frame p (suc k) (past u p) (snoc D E) r (g ↕ ↑ h) ω d)
        ≡ restr-frame p k (past t p) D r (g ↕ h) ω
            (restr-frame p (suc k) (past u p) (snoc D E) (suc q) h ε d)
      first-coherence q h r g ε ω = coh-frame u p k q h r g T (snoc D E) ε ω

-- One or two labels require only unit and dependent sums in V.
module _ (V : Universe) (u : Contains V ⊤) where
  one-label : ∀ n d → Contains V (Tower.fullframe ⊤ V n d)
  one-label = Tower.Formation.fullframe-in ⊤ V (unary V u)

  two-labels : ∀ n d → Contains V (Tower.fullframe Bool V n d)
  two-labels = Tower.Formation.fullframe-in Bool V (binary V u)

open import Bonak.Lib.Equiv using (_≃_; ua)
open import Bonak.Parametricity.Leibniz using
  (Leibniz; ParamL; UPA; LeibnizEq; decode; ParamL→SplitLeibniz; UPA→SplitLeibniz)
import Bonak.Parametricity.SST as History
import Bonak.Parametricity.SSTEquiv as SE
import Bonak.Parametricity.νTypeTruncations as Tr
import Bonak.Truncations.νSet
import Bonak.Truncations.νGpd

module _ (A : Set) (x y : A) (e : LeibnizEq A x y) where
  from-paramL : (r : ParamL) → fst (ParamL→SplitLeibniz r A x y e) ≡ decode e
  from-paramL r = refl

  from-UPA : (u : UPA) → fst (UPA→SplitLeibniz u A x y e) ≡ decode e
  from-UPA u = refl

module _ (l : Leibniz) where
  history : νTypes ⊤ ≡ History.SST
  history = SE.Compare.νTypes≡SST l

  generic : (V : Universe) → Tower.νTypes ⊤ V ≃ History.History.Limit (SE.classifierOf V)
  generic = SE.Compare.ForUniverse.comparisonEquiv l

  bounded : ∀ h → νhTypes ⊤ h ≡ History.SST≤ h
  bounded = SE.Compare.νhTypes≡SST≤ l

  bounded-ua : ∀ h → bounded h ≡ ua (SE.Compare.νhTypes≃SST≤ l h)
  bounded-ua h = refl

  module _ (T : Set) where
    module S = Bonak.Truncations.νSet T
    module G = Bonak.Truncations.νGpd T

    sets : νhTypes T 0 ≡ S.νSets
    sets = Tr.Compare.νhTypes₀≡νSets l T

    groupoids : νhTypes T 1 ≡ G.νGpds
    groupoids = Tr.Compare.νhTypes₁≡νGpds l T

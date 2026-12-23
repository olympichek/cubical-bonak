{-# OPTIONS --no-require-unique-meta-solutions #-}
module agents.probes.Parametricity where

open import Bonak.Parametricity.νType
open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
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

  module _ (n p k : ℕ) (d : PreAt (suc n)) where
    pair : frame (suc n) (suc p) k d ≡
      Σ (frame (suc n) p (suc k) d) (layer (suc n) p k d)
    pair = refl

    zero-face : (E : FilAt (suc n) d) (ε : T) (x : frame (suc n) p (suc k) d)
      (l : layer (suc n) p k d x) (z : painting (suc n) (suc p) k d E (x , l)) →
      restr-painting n p k d E 0 tt ε x (l , z) ≡ l ε
    zero-face E ε x l z = refl

    first-coherence : ∀ q .(h : q ≤ k) r .(g : r ≤ q) ε ω
      (E : FilAt (suc n) d) (c : CohAt (suc n) d)
      (x : frame (n +2) p (k +2) (d , E , c)) →
      restr-frame n p k d q h ε
        (restr-frame (suc n) p (suc k) (d , E , c) r (g ↕ ↑ h) ω x)
      ≡ restr-frame n p k d r (g ↕ h) ω
          (restr-frame (suc n) p (suc k) (d , E , c) (suc q) h ε x)
    first-coherence q h r g ε ω E c = coh-frame n p k (d , E , c) q h r g ε ω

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

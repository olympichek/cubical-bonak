{-# OPTIONS --no-require-unique-meta-solutions #-}
module agents.probes.Parametricity where

open import Bonak.Parametricity.νType
open import Bonak.Lib.Prelude
open import Bonak.Lib.LeProp
open import Bonak.Lib.Prefix using (snoc)
open import Bonak.Lib.Truncation using (isNType; isSet; isGroupoid)

height : ∀ h → HType h ≡ Σ Set (isNType (suc h))
height h = refl

setsAtZero : HType 0 ≡ Σ Set isSet
setsAtZero = refl

groupoidsAtOne : HType 1 ≡ Σ Set isGroupoid
groupoidsAtOne = refl

-- The tower observations and their reductions require no Leibniz argument.
module _ (T : Set) where
  module A = νTypes T
  start : νTypes T → νType→ T 0 tt*
  start x = x

  first : νTypes T → Set
  first x = A.this x tt .fst

  second : (x : νTypes T) → (T → first x) → Set
  second x a = A.this (A.next x) (tt , a) .fst

module _ (h : ℕ) (T : HType h) where
  module B = νhTypes h T

  start-n : νhTypes h T → νhType→ h T 0 tt*
  start-n x = x

  first-n : νhTypes h T → HType h
  first-n x = B.this x tt

  second-n : (x : νhTypes h T) → (T .fst → first-n x .fst) → HType h
  second-n x a = B.this (B.next x) (tt , a)

  bound : ∀ n (d : B.PreAt n) → isNType (suc h) (B.fullframe n d .fst)
  bound n d = B.fullframe n d .snd

module _ (V : Class) (T : Class.Universe V) where
  open Class V
  module C = Over.Tower V T
  open C hiding (νType→)

  module _ (n : ℕ) (d : PreAt n) (x : C.νType→ n d) where
    continuation : C.νType→ (suc n) (d , this x , coh x)
    continuation = next x

    stored : (F : FilAt n d) (c : CohAt n d) (v : C.νType→ (suc n) (d , F , c)) →
      coh (extend F c v) ≡ c
    stored F c v = refl

  -- The current stream of an extended prefix is the one just stored.
  current-step : ∀ n (d : PreAt n) (E : FilAt n d) (t : CohAt n d) →
    current (suc n) (d , E , t) ≡ t
  current-step n d E t = refl

-- Reductions of the operations with variable length, indices and stores.
module _ (V : Class) (open Class V) (open Over V)
  {T : Universe} {n : ℕ} {S : Store n} (p k : ℕ) where
  frame-step : (s : Choices S) (D : Pre T S) →
    frame (suc p) k (past s (suc p)) D ≡
    `Σ (frame p (suc k) (past s p) D) (layer p k (past s p) D)
  frame-step s D = refl

  painting-step : (s : Choices S) (D : Pre T S) (E : Fil s D)
    (d : Dom (frame p (suc k) (past s p) D)) →
    painting p (suc k) s D E d ≡
    `Σ (layer p k (past s p) D d) (λ l → painting (suc p) k s D E (d , l))
  painting-step s D E d = refl

  module _ {s : Choices S} (t : Choices (S , s)) (D : Pre T (S , s)) (E : Fil t D) where
    zero-face : (ε : Dom T) (d : Dom (frame p (suc k) (past t p) D))
      (l : Dom (layer p k (past t p) D d)) (e : Dom (painting (suc p) k t D E (d , l))) →
      restr-painting p k t D E 0 tt ε d (l , e) ≡ l ε
    zero-face ε d l e = refl

    module _ (u : Choices ((S , s) , t)) where
      first-coherence : ∀ q .(h : q ≤ k) r .(g : r ≤ q) (ε ω : Dom T)
        (d : Dom (frame p (k +2) (past u p) (snoc D E))) →
        restr-frame p k (past t p) D q h ε
          (restr-frame p (suc k) (past u p) (snoc D E) r (g ↕ ↑ h) ω d)
        ≡ restr-frame p k (past t p) D r (g ↕ h) ω
            (restr-frame p (suc k) (past u p) (snoc D E) (suc q) h ε d)
      first-coherence q h r g ε ω = coh-frame u p k q h r g T (snoc D E) ε ω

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

  generic : (V : Class) →
    Over.Tower.νTypes V (Class.`⊤ V) ≃ History.Histories.Limit V
  generic = SE.Compare.ForUniverse.comparisonEquiv l

  bounded : ∀ h → νhTypes h (Class.`⊤ (HTypes h)) ≡ History.SST≤ h
  bounded = SE.Compare.νhTypes≡SST≤ l

  bounded-ua : ∀ h → bounded h ≡ ua (SE.Compare.νhTypes≃SST≤ l h)
  bounded-ua h = refl

  sets : (T : HType 0) → νhTypes 0 T ≡ Bonak.Truncations.νSet.νSets (T .fst)
  sets = Tr.Compare.νhTypes₀≡νSets l

  groupoids : (T : HType 1) → νhTypes 1 T ≡ Bonak.Truncations.νGpd.νGpds (T .fst)
  groupoids = Tr.Compare.νhTypes₁≡νGpds l

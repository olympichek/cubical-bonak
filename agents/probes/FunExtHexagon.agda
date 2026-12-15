module agents.probes.FunExtHexagon where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.Hexagon using (Hexagon; HexagonP; hexagon; funExtHexagonP)

module _ {ℓt ℓp : Level} {T : Set ℓt} {a b c d e f : T → Set ℓp}
  {k : a ≡ b} {l : a ≡ c} {r : b ≡ d} {u : c ≡ e} {v : d ≡ f} {z : e ≡ f}
  {H : Hexagon k l r u v z}
  {a' : (t : T) → a t} {b' : (t : T) → b t}
  {c' : (t : T) → c t} {d' : (t : T) → d t}
  {e' : (t : T) → e t} {f' : (t : T) → f t}
  {k' : PathP (λ i → (t : T) → k i t) a' b'}
  {l' : PathP (λ i → (t : T) → l i t) a' c'}
  {r' : PathP (λ i → (t : T) → r i t) b' d'}
  {u' : PathP (λ i → (t : T) → u i t) c' e'}
  {v' : PathP (λ i → (t : T) → v i t) d' f'}
  {z' : PathP (λ i → (t : T) → z i t) e' f'}
  (h : (t : T) → HexagonP (λ x → x t) H
        (λ i → k' i t) (λ i → l' i t) (λ i → r' i t)
        (λ i → u' i t) (λ i → v' i t) (λ i → z' i t))
  where

  -- The expected result determines the whole boundary.
  assembled : HexagonP (λ x → (t : T) → x t) H k' l' r' u' v' z'
  assembled = funExtHexagonP h

  -- All three components compute pointwise for a variable lift.
  computes : assembled ≡ hexagon (λ i t → h t .fst i)
    (λ i j t → h t .snd .fst i j) (λ i j t → h t .snd .snd i j)
  computes = refl

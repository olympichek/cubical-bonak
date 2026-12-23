module agents.probes.HexagonMaps where

open import Bonak.Lib.Prelude
open import Bonak.Lib.MoorePath
open import Bonak.Truncations.Coherence.Hexagon

module _ {ℓx ℓy ℓt ℓu ℓp : Level} {X : Set ℓx} {Y : Set ℓy}
  (Q R S : Y → X)
  {T : Y → Set ℓt} {U : Y → Set ℓu} (P : X → Set ℓp)
  (Fq : (y : Y) → T y → P (Q y)) (Fr : (y : Y) → T y → P (R y))
  (Fs : (y : Y) → U y → P (S y))
  {a b c d e f : Y} {l : a ≡ c} {r : b ≡ d} {z : e ≡ f}
  {k : Q a ≡ R b} {u : Q c ≡ S e} {v : R d ≡ S f}
  (H : Hexagon Q R S l r z k u v)
  {a' : T a} {b' : T b} {c' : T c} {d' : T d} {e' : U e} {f' : U f}
  (l' : PathP (λ i → T (l i)) a' c') (r' : PathP (λ i → T (r i)) b' d')
  (z' : PathP (λ i → U (z i)) e' f')
  (k' : PathP (λ i → P (k i)) (Fq a a') (Fr b b'))
  (u' : PathP (λ i → P (u i)) (Fq c c') (Fs e e'))
  (v' : PathP (λ i → P (v i)) (Fr d d') (Fs f f')) where

  base : Hexagon Q R S l r z k u v ≡
      MoorePathP ((λ i → cong Q l i ≡ cong R r i) ▹ last (λ i → u i ≡ v i)) k (cong S z)
  base = refl

  lift : HexagonP P Fq Fr Fs H l' r' z' k' u' v' ≡
      MoorePathP
        ((λ i → PathP (λ j → P (H .squares .fst i j))
          (congP Fq l' i) (congP Fr r' i)) ▹
         last (λ i → PathP (λ j → P (H .squares .snd i j)) (u' i) (v' i))) k' (congP Fs z')
  lift = refl

  η : hexagon (H .squares .fst) (H .diagonal) (H .squares .snd) ≡ H
  η = refl

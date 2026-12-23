module agents.probes.FunExtHexagon where

open import Bonak.Lib.Prelude
open import Bonak.Truncations.Coherence.Hexagon

module _ {ℓt ℓp : Level} {T : Set ℓt} where
  private
    Family = T → Set ℓp
    id : Family → Family
    id A = A

    eval : Family → T → Set ℓp
    eval A t = A t

  module _ {a b c d e f : Family}
    {l : a ≡ c} {r : b ≡ d} {z : e ≡ f} {k : a ≡ b} {u : c ≡ e} {v : d ≡ f}
    {H : Hexagon id id id l r z k u v}
    {a' : (t : T) → a t} {b' : (t : T) → b t}
    {c' : (t : T) → c t} {d' : (t : T) → d t}
    {e' : (t : T) → e t} {f' : (t : T) → f t}
    {l' : PathP (λ i → (t : T) → l i t) a' c'}
    {r' : PathP (λ i → (t : T) → r i t) b' d'}
    {z' : PathP (λ i → (t : T) → z i t) e' f'}
    {k' : PathP (λ i → (t : T) → k i t) a' b'}
    {u' : PathP (λ i → (t : T) → u i t) c' e'}
    {v' : PathP (λ i → (t : T) → v i t) d' f'}
    (h : (t : T) → HexagonP {T = λ x → eval x t} {U = λ x → eval x t}
        (λ x → eval x t) {Q = id} {R = id} {S = id}
        (λ _ x → x) (λ _ x → x) (λ _ x → x) H
        (λ i → l' i t) (λ i → r' i t) (λ i → z' i t)
        (λ i → k' i t) (λ i → u' i t) (λ i → v' i t))
    where

    assembled : HexagonP {T = λ x → (t : T) → x t} {U = λ x → (t : T) → x t}
      (λ x → (t : T) → x t) {Q = id} {R = id} {S = id}
      (λ _ x → x) (λ _ x → x) (λ _ x → x) H l' r' z' k' u' v'
    assembled = ΠHexagonP {T = eval} {P = eval} {Q = id} {R = id} {S = id}
      {Fq = λ _ _ x → x} {Fr = λ _ _ x → x} {Fs = λ _ _ x → x} h

    computes : assembled ≡ hexagon
      (λ i j t → h t .squares .fst i j)
      (λ i t → h t .diagonal i)
      (λ i j t → h t .squares .snd i j)
    computes = refl

module agents.probes.EmptyMoorePath where

open import Bonak.Lib.Prelude

-- A uniform list of segments ends in an equality at length zero.
infixr 20 _▹_
data Line {ℓ : Level} : ℕ → Set ℓ → Set ℓ → Set (lsuc ℓ) where
  empty : {A : Set ℓ} → Line 0 A A
  _▹_ : {n : ℕ} {A B C : Set ℓ} → A ≡ B → Line n B C → Line (suc n) A C

PathOver : {ℓ : Level} {n : ℕ} {A B : Set ℓ} → Line n A B → A → B → Set ℓ
PathOver empty a b = a ≡ b
PathOver (p ▹ ps) a b = Σ[ m ∈ p i1 ] (PathP (λ i → p i) a m × PathOver ps m b)

module _ {ℓ : Level} {A B : Set ℓ} (p : A ≡ B) (a : A) (b : B) where
  expanded : PathOver (p ▹ empty) a b ≡ (Σ[ m ∈ B ] (PathP (λ i → p i) a m × (m ≡ b)))
  expanded = refl

  -- This stronger computation fails with UnequalTerms on Agda 2.9.0.
  -- single : PathOver (p ▹ empty) a b ≡ PathP (λ i → p i) a b
  -- single = refl

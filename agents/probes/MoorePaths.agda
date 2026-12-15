module agents.probes.MoorePaths where

open import Bonak.Lib.Prelude
open import Bonak.Coherence.MoorePath

module _ {ℓ : Level} {A B : Set ℓ} (p : A ≡ B) (a : A) where
  one-segment : (b : B) → MoorePathP (last p) a b ≡ PathP (λ i → p i) a b
  one-segment b = refl

  one-fill : fillMoorePathP (last p) a ≡ (transport p a , subst-filler (λ T → T) p a)
  one-fill = refl

-- Closing a Moore path preserves each junction and the path reaching it.
module _ {ℓ : Level} {A B C D E : Set ℓ}
  (p : A ≡ B) (q : B ≡ C) (r : C ≡ D) (s : D ≡ E) (a : A) where

  private
    line : MooreLine 4 A E
    line = p ▹ q ▹ r ▹ last s

    b = transport p a
    c = transport q b
    d = transport r c
    e = transport s d

    ab = subst-filler (λ T → T) p a
    bc = subst-filler (λ T → T) q b
    cd = subst-filler (λ T → T) r c
    de = subst-filler (λ T → T) s d

  four-fill : fillMoorePathP line a ≡ (e , b , ab , c , bc , d , cd , de)
  four-fill = refl

  four-close : (h : isProp E) (x : E) → closeMoorePathP line a h x
    ≡ (b , ab , c , bc , d , cd , toPathP {P = λ i → s i} (h e x))
  four-close h x = refl

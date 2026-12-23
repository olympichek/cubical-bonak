# Fibers and families

```agda
module Bonak.Truncations.Presheaf.Fibers where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Prefix using (extendAt)
open import Bonak.Lib.Truncation using (isSet)
open import Bonak.Lib.Equiv
open import Bonak.Lib.Sigma using (Σ-contractFst; Σ-contractSnd)
```

For any family over a set whose inhabited fibers can only occur at a given point, the total space is equivalent to that fiber. The forward map inserts the point by definition.

```agda
only : {B : Set} (T : B → Set) (b : B) → isSet B → (∀ u → T u → b ≡ u)
     → T b ≃ Σ B T
only T b s h =
  compEquiv (invEquiv (Σ-contractFst {B = λ x → T (x .fst)} (isContrSingl b)))
    (compEquiv (equiv (iso (λ { ((u , e) , v) → (u , v) , e })
                           (λ { ((u , v) , e) → (u , e) , v })
                           (λ _ → refl) (λ _ → refl)))
      (Σ-contractSnd λ { (u , v) → h u v , s b u (h u v) }))
```

A path to an element in a varying codomain gives a fiber after transporting that element back to the initial codomain. If the initial map is an equivalence the resulting choice is contractible.

```agda
uniqueLift : {X : Set₁} (Y : I → Set₁) (f : X → Y i0) → isEquiv f → (y : Y i1)
           → isContr (Σ[ x ∈ X ] PathP (λ i → Y i) (f x) y)
uniqueLift {X} Y f e y = subst isContr
  (λ i → Σ[ x ∈ X ] PathP≡Path⁻ Y (f x) y (~ i))
  (equiv-proof e (transport (λ i → Y (~ i)) y))
```

Moving the remaining `k` layers to a partial frame of length `p` gives a full frame at `end p k`. The extension of a family at index `n` computes to that family at every numeral `n`. At a variable dimension, `at-index` supplies the path.

```agda
end : ℕ → ℕ → ℕ
end p zero = p
end p (suc k) = end (suc p) k

end-suc : (p k : ℕ) → end (suc p) k ≡ suc (end p k)
end-suc p zero = refl
end-suc p (suc k) = end-suc (suc p) k

dimension : (k : ℕ) → end 0 k ≡ k
dimension zero = refl
dimension (suc k) = end-suc 0 k ∙ cong suc (dimension k)

module _ {U : Set₁} (unit : U) (n : ℕ) (B : ℕ → Set) where
  private
    at-index : ∀ m (C : ℕ → Set) (F : C m → U) → extendAt unit m C F m ≡ F
    at-index zero C F = refl
    at-index (suc m) C F = at-index m (λ p → C (suc p)) F

  reindexFamily : {S : Set} (e : S ≃ B (end 0 n)) →
    isEquiv (λ (F : B n → U) (x : S) → extendAt unit n B F (end 0 n) (e .fst x))
  reindexFamily {S} e = subst isEquiv (sym agrees) precomp
    where
    u = compEquiv e (substEquiv B (dimension n))

    precomp : isEquiv (λ (F : B n → U) x → F (u .fst x))
    precomp = snd (equiv (iso (λ F x → F (u .fst x)) (λ G y → G (invEq u y))
      (λ F i y → F (secEq u y i)) (λ G i x → G (retEq u x i))))

    agrees : (λ (F : B n → U) (x : S) → extendAt unit n B F (end 0 n) (e .fst x))
           ≡ (λ F x → F (u .fst x))
    agrees i F x =
      hcomp′ (λ j → λ { (i = i0) → extendAt unit n B F (end 0 n) (e .fst x)
                      ; (i = i1) → at-index n B F j (z i1) })
        (extendAt unit n B F (dimension n i) (z i))
      where z = subst-filler B (dimension n) (e .fst x)
```

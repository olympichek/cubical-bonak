# Finite prefixes of ν-types

[`νTypes.PreAt T n`](/Bonak/Parametricity/νType.lagda.md#the-coinductive-tower) records a prefix of length `n` with face labels in `T`. With one face label (`T = ⊤`), the first five prefixes describe the augmentation, vertices, edges, triangles and tetrahedra. Each step stores both a family of fillers and a stream of face identities.

The first four expressions come from the [ν-set examples](/Bonak/Truncations/Examples/νSet.lagda.md#finite-prefixes) and the fifth from the [ν-groupoid example](/Bonak/Truncations/Examples/νGpd.lagda.md?plain=1#L49). We replace `HSet lzero` or `HGpd lzero` by `Set` and erase the carrier projections. In the tower itself each filler is a code, which for [all small types](/Bonak/Parametricity/Universe.lagda.md#all-small-types) pairs the type with the element of the unit type. We prove that the resulting expressions are equivalent to the corresponding prefixes under the [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md).

```agda
module Bonak.Parametricity.Examples.νType where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Coinduction using (module Chain)
open import Bonak.Lib.Equiv using (Iso; iso; via)
open import Bonak.Lib.Identity using () renaming (refl to same)
open import Bonak.Parametricity.Universe using (module Class; AllTypes)
open import Bonak.Parametricity.Leibniz using (Leibniz; preimage)
open import Bonak.Parametricity.νType using (module Over; module νTypes)
import Bonak.Parametricity.ContractibleCoherence as Faces

open Class AllTypes using (Universe)
```

## Normal forms

The prime denotes the expression with only filler families. The first two expressions are ordinary normal forms. From edges onwards we use the [regularised forms](/Bonak/Truncations/Examples/Regularise.lagda.md), which omit constant transports and compositions. The equivalence proofs below are independent of the regularisation macro.

### Augmentation and vertices

The first family assigns a type of colours to the empty boundary. The second assigns a type of vertices to each colour. The unit arguments record the single face label.

```agda
SemiSimplicial1′ : Set₁
SemiSimplicial1′ = Σ (Unit* {lsuc lzero}) (λ _ → ⊤ → Set)

SemiSimplicial2′ : Set₁
SemiSimplicial2′ = Σ[ D ∈ SemiSimplicial1′ ]
  (Σ ⊤ (λ _ → ⊤ → D .snd tt) → Set)
```

### Edges

The first layer supplies a colour and a vertex. The second vertex is indexed by the same colour.

```agda
SemiSimplicial3′ : Set₁
SemiSimplicial3′ = Σ[ D ∈ SemiSimplicial2′ ]
  (Σ (Σ ⊤ (λ _ → ⊤ → Σ (⊤ → D .fst .snd tt) (λ a → D .snd (tt , a))))
     (λ a → (i : ⊤) → D .snd (tt , λ j → a .snd j .fst i)) → Set)
```

### Triangles

The first layer supplies two vertices and their edge. The second adds a third vertex and an edge from the first vertex. The last layer supplies the edge between the second and third vertices.

```agda
SemiSimplicial4′ : Set₁
SemiSimplicial4′ = Σ[ D ∈ SemiSimplicial3′ ]
  (Σ
    (Σ
      (Σ ⊤ (λ _ → ⊤ →
        Σ (⊤ → Σ (⊤ → D .fst .fst .snd tt) (λ a → D .fst .snd (tt , a)))
          (λ a → Σ ((i : ⊤) → D .fst .snd (tt , λ j → a j .fst i))
                   (λ b → D .snd ((tt , a) , b)))))
      (λ a → (i : ⊤) →
        Σ ((j : ⊤) → D .fst .snd (tt , λ k → a .snd k .fst i .fst j))
          (λ b → D .snd ((tt , λ k → a .snd k .fst i) , b))))
    (λ a → (i : ⊤) →
      D .snd ((tt , λ j → (λ k → a .fst .snd j .fst k .fst i) ,
                          a .fst .snd j .snd .fst i) ,
              (λ j → a .snd j .fst i))) → Set)
```

### Tetrahedra

The fifth family assigns a type to each tetrahedral boundary. For vertices `u`, `v`, `w`, `x` over one colour, the first layer gives the triangle `uvw`. The next gives `uvx` with the edge `uv` already fixed. The third gives `uwx` with two edges fixed. All three edges of the last face `vwx` are now determined.

```agda
SemiSimplicial5′ : Set₁
SemiSimplicial5′ = Σ SemiSimplicial4′ λ { ((((_ , C) , V) , E) , F) →
  Σ
    (Σ
      (Σ
        (Σ ⊤ (λ _ → ⊤ →
          Σ[ uv ∈ (⊤ → Σ[ u ∈ (⊤ → Σ[ c ∈ (⊤ → C tt) ] V (tt , c)) ]
                       Σ[ v ∈ (⊤ → V (tt , u tt .fst)) ] E ((tt , u) , v)) ]
          Σ[ uw ∈ (⊤ → Σ[ w ∈ (⊤ → V (tt , uv tt .fst tt .fst)) ]
                       E ((tt , uv tt .fst) , w)) ]
          Σ[ vw ∈ (⊤ → E ((tt , λ _ → uv tt .fst tt .fst , uv tt .snd .fst tt) ,
                           uw tt .fst)) ]
          F (((tt , uv) , uw) , vw)))
        (λ { (_ , a) → ⊤ →
          Σ[ ux ∈ (⊤ → Σ[ x ∈ (⊤ → V (tt , a tt .fst tt .fst tt .fst)) ]
                       E ((tt , a tt .fst tt .fst) , x)) ]
          Σ[ vx ∈ (⊤ → E ((tt , λ _ → a tt .fst tt .fst tt .fst ,
                                      a tt .fst tt .snd .fst tt) ,
                           ux tt .fst)) ]
          F (((tt , a tt .fst) , ux) , vx) }))
      (λ { ((_ , a) , b) → ⊤ →
        Σ[ wx ∈ (⊤ → E ((tt , λ _ → a tt .fst tt .fst tt .fst ,
                                    a tt .snd .fst tt .fst tt) ,
                         b tt .fst tt .fst)) ]
        F (((tt , λ _ → a tt .fst tt .fst , a tt .snd .fst tt) , b tt .fst) , wx) }))
    (λ { (((_ , a) , b) , d) → ⊤ →
      F (((tt , λ _ → (λ _ → a tt .fst tt .fst tt .fst , a tt .fst tt .snd .fst tt) ,
                      a tt .snd .fst tt .fst , a tt .snd .snd .fst tt) ,
          (λ _ → b tt .fst tt .fst , b tt .snd .fst tt)) , d tt .fst) }) → Set }
```

## Face identities that hold by computation

A finite prefix also stores streams of face identities. At the indices used by these five expressions, both sides of an identity compute to the same frame, so reflexivity is an identity. The streams below take reflexivity at these indices and the canonical choice elsewhere. Transport along reflexivity disappears, which leaves the boundaries displayed above.

```agda
module Compare (l : Leibniz) where
  private
    module Canonical = Faces.CanonicalChoices AllTypes (preimage l)
    open Over AllTypes
    open Chain.Stream

    Stream : {n : ℕ} (S : Store n) (p : ℕ) → Past S p → Set₁
    Stream S = Identities.Stream S

    canonical : {n : ℕ} (S : Store n) (p : ℕ) (c : Past S p) → coh-frame-type S p c
    canonical S p c = fst (Canonical.contractAt S p c)

    others : {n : ℕ} (S : Store n) (p : ℕ) (c : Past S p) → Stream S p c
    others S = Identities.fill S (canonical S)

    at₀ : {n : ℕ} (S : Store (n +2)) → coh-frame-type S 0 tt*
    at₀ S k q Hq r Hr T D ε ω d = same

    start : {n : ℕ} (S : Store (n +2)) → Stream S 1 (tt* , at₀ S) → Choices S
    choose (start S s) = at₀ S
    later (start S s) = s

    at₁ : {n : ℕ} (S : Store (n +2)) (s : Stream S 1 (tt* , at₀ S)) →
      let S′ = S , start S s in coh-frame-type {n +3} S′ 1 (tt* , at₀ S′)
    at₁ S s k q Hq zero Hr T D ε ω d = same
    at₁ {n} S s k q Hq (suc r) Hr =
      let S′ = S , start S s in canonical {n +3} S′ 1 (tt* , at₀ S′) k q Hq (suc r) Hr

    S₂ : Store 2
    S₂ = (tt* , νTypes.current ⊤ 0 tt*) , others _ 0 tt*

    t₂ : Stream {2} S₂ 1 (tt* , at₀ S₂)
    t₂ = others {2} S₂ 1 (tt* , at₀ S₂)

    S₃ : Store 3
    S₃ = S₂ , start S₂ t₂

    c₃ : Past {3} S₃ 2
    c₃ = (tt* , at₀ S₃) , at₁ S₂ t₂

    t₃ : Stream {3} S₃ 1 (tt* , at₀ S₃)
    choose t₃ = at₁ S₂ t₂
    later t₃ = others {3} S₃ 2 c₃

    S₄ : Store 4
    S₄ = S₃ , start S₃ t₃

    c₄ : Past {4} S₄ 2
    c₄ = (tt* , at₀ S₄) , at₁ S₃ t₃

    at₂ : coh-frame-type {4} S₄ 2 c₄
    at₂ zero zero Hq zero Hr T D ε ω d = same
    at₂ zero (suc q) ()
    at₂ zero zero Hq (suc r) ()
    at₂ (suc k) q Hq r Hr = canonical {4} S₄ 2 c₄ (suc k) q Hq r Hr

    t₄ : Stream {4} S₄ 1 (tt* , at₀ S₄)
    choose t₄ = at₁ S₃ t₃
    choose (later t₄) = at₂
    later (later t₄) = others {4} S₄ 3 (c₄ , at₂)
```

## Equalities of finite prefixes

By the Leibniz principle the stream stored at each step is unique, so we may assume that it is the one above. Each prefix is then a sequence of filler families, and the comparison only converts between a small type and its code. Univalence turns the resulting equivalences into equalities.

```agda
    module X = νTypes ⊤
    open Faces.Compare l AllTypes (⊤ , tt) using (insert)

    codes : {B : Set} → Iso (B → Set) (B → Universe)
    codes = iso (λ F x → F x , tt) (λ F x → fst (F x)) (λ _ → refl) (λ _ → refl)

    e₁ : Iso SemiSimplicial1′ (X.PreAt 1)
    e₁ = insert 0 (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)) (λ _ → codes)
      (λ _ → others _ 0 tt*)

    e₂ : Iso SemiSimplicial2′ (X.PreAt 2)
    e₂ = insert 1 e₁ (λ _ → codes) (λ _ → start S₂ t₂)

    e₃ : Iso SemiSimplicial3′ (X.PreAt 3)
    e₃ = insert 2 e₂ (λ _ → codes) (λ _ → start S₃ t₃)

    e₄ : Iso SemiSimplicial4′ (X.PreAt 4)
    e₄ = insert 3 e₃ (λ _ → codes) (λ _ → start S₄ t₄)

    e₅ : Iso SemiSimplicial5′ (X.PreAt 5)
    e₅ = insert 4 e₄ (λ _ → codes) (λ _ → others _ 0 tt*)

  SemiSimplicial1≡SemiSimplicial1′ : νTypes.PreAt ⊤ 1 ≡ SemiSimplicial1′
  SemiSimplicial1≡SemiSimplicial1′ = sym (via e₁)

  SemiSimplicial2≡SemiSimplicial2′ : νTypes.PreAt ⊤ 2 ≡ SemiSimplicial2′
  SemiSimplicial2≡SemiSimplicial2′ = sym (via e₂)

  SemiSimplicial3≡SemiSimplicial3′ : νTypes.PreAt ⊤ 3 ≡ SemiSimplicial3′
  SemiSimplicial3≡SemiSimplicial3′ = sym (via e₃)

  SemiSimplicial4≡SemiSimplicial4′ : νTypes.PreAt ⊤ 4 ≡ SemiSimplicial4′
  SemiSimplicial4≡SemiSimplicial4′ = sym (via e₄)

  SemiSimplicial5≡SemiSimplicial5′ : νTypes.PreAt ⊤ 5 ≡ SemiSimplicial5′
  SemiSimplicial5≡SemiSimplicial5′ = sym (via e₅)
```

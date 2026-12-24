# Finite prefixes of ν-types

[`νTypes.PreAt T n`](/Bonak/Parametricity/νType.lagda.md#the-coinductive-tower) records a prefix of length `n` with face labels in `T`. With one face label (`T = ⊤`), the first five prefixes describe the augmentation, vertices, edges, triangles and tetrahedra. Each step stores both a family of fillers and a stream of face identities.

The first four expressions come from the [ν-set examples](/Bonak/Truncations/Examples/νSet.lagda.md#finite-prefixes) and the fifth from the [ν-groupoid example](/Bonak/Truncations/Examples/νGpd.lagda.md?plain=1#L49). We replace `HSet lzero` or `HGpd lzero` by `Set` and erase the carrier projections. In the tower itself each filler is a code, which for [all small types](/Bonak/Parametricity/Universe.lagda.md#all-small-types) pairs the type with the element of the unit type. We prove that the resulting expressions are equivalent to the corresponding prefixes under the [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md).

```agda
module Bonak.Parametricity.Examples.νType where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Equiv using (_≃_; Iso; to; back; left; right; inverseIso;
  equiv; compEquiv; ua)
open import Bonak.Parametricity.Universe using (module Class; AllTypes)
open import Bonak.Parametricity.Leibniz using (Leibniz)
open import Bonak.Parametricity.νType using (module νTypes)
import Bonak.Parametricity.Proofs.FaceIdentities as Faces
import Bonak.Parametricity.SSTEquiv as Hist
open import Bonak.Lib.Identity using () renaming (refl to same)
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

## From stored choices to finite rows

The [finite prefix comparison](/Bonak/Parametricity/Proofs/FaceIdentities.lagda.md#comparing-finite-prefixes) replaces the stored choices by computed ones. The [translation to history rows](/Bonak/Parametricity/SSTEquiv.lagda.md#translating-a-finite-prefix) then gives a row of rank `n` from a prefix of length `suc n`. The shift accounts for the augmentation at rank zero.

```agda
module Compare (l : Leibniz) where
  private
    open Class AllTypes using (Universe)
    module S = Hist.Compare.ForUniverse l AllTypes
    module H = S.H
    module Raw = H.Raw

    code : Set → Universe
    code A = A , tt

    compare : ∀ {X : Set₁} (n : ℕ) → Iso X (H.Row n) → νTypes.PreAt ⊤ (suc n) ≃ X
    compare n e = compEquiv
      (Faces.Proof.Compare.PreAt≃Computed l AllTypes (⊤ , tt) (suc n))
      (compEquiv (S.translate n , S.prefix n) (equiv (inverseIso e)))
```

## Removing the unit arguments

A triangle boundary in a history row consists of a colour `c`, vertices `u`, `v`, `w` and edges `uv`, `uw`, `vw`. The maps below insert or evaluate the functions on the single face label. They also convert between a small type and its code with `code` and `fst`. The inverse laws hold by the η-rules for unit, functions and dependent pairs.

```agda
    row1 : Iso SemiSimplicial1′ (H.Row 0)
    to row1 D = code (D .snd tt)
    back row1 C = tt* , λ _ → fst C
    left row1 _ = refl
    right row1 _ = refl

    row2 : Iso SemiSimplicial2′ (H.Row 1)
    to row2 (D , V) = to row1 D , λ c → code (V (tt , λ _ → c))
    back row2 (C , V) = back row1 C , λ z → fst (V (z .snd tt))
    left row2 _ = refl
    right row2 _ = refl

    row3 : Iso SemiSimplicial3′ (H.Row 2)
    to row3 (D , E) = to row2 D ,
      λ { ((c , u) , v) → code (E ((tt , (λ _ → (λ _ → c) , u)) , (λ _ → v))) }
    back row3 (D , E) = back row2 D ,
      λ { ((_ , a) , b) → fst (E ((a tt .fst tt , a tt .snd) , b tt)) }
    left row3 _ = refl
    right row3 _ = refl

    row4 : Iso SemiSimplicial4′ (H.Row 3)
    to row4 (D , F) = to row3 D , λ { ((((c , u) , (v , uv)) , (w , uw)) , vw) →
      code (F (((tt , (λ _ → (λ _ → (λ _ → c) , u) , (λ _ → v) , uv)) ,
         (λ _ → (λ _ → w) , uw)) , (λ _ → vw))) }
    back row4 (D , F) = back row3 D , λ { (((_ , a) , b) , t) →
      let (x , y , uv) = a tt
          (z , uw) = b tt
      in fst (F ((((x tt .fst tt , x tt .snd) , (y tt , uv)) , (z tt , uw)) , t tt)) }
    left row4 _ = refl
    right row4 _ = refl
```

## The fourth face

At length five the naturality square at rank one enters the type of the boundary. Both routes around that square compute to the same map, so reflexivity gives a square. By [contractibility of history squares](/Bonak/Parametricity/Proofs/HistorySquares.lagda.md#contractibility-after-every-finite-history), the canonical square equals this reflexive one. This lets us compute the index of the last face using its three edges directly.

```agda
    strict : Raw.NaturalitySquare (H.d 1)
    strict _ _ _ _ _ _ _ = same

    Fifth : Raw.NaturalitySquare (H.d 1) → Set₁
    Fifth s = Σ[ D ∈ H.Row 3 ] (Raw.NextBoundary (Raw.next (H.d 1) s) D → Universe)

    adjust : H.Row 4 ≡ Fifth strict
    adjust = cong Fifth
      (snd (H.Squares.Induction.contraction S.C.ep (snd (H.row 1))) strict)

    row5Strict : Iso SemiSimplicial5′ (Fifth strict)
    to row5Strict (D , G) = to row4 D ,
      λ { ((((((c , u) , (v , uv)) , ((w , uw) , (vw , uvw))) ,
              ((x , ux) , (vx , uvx))) , (wx , uwx)) , vwx) →
        let a = λ _ → (λ _ → (λ _ → (λ _ → c) , u) , (λ _ → v) , uv) ,
                      (λ _ → (λ _ → w) , uw) , (λ _ → vw) , uvw
            b = λ _ → (λ _ → (λ _ → x) , ux) , (λ _ → vx) , uvx
            d = λ _ → (λ _ → wx) , uwx
        in code (G ((((tt , a) , b) , d) , λ _ → vwx)) }
    back row5Strict (D , G) = back row4 D ,
      λ { ((((_ , a) , b) , d) , t) →
        let (edge , uw , vw , uvw) = a tt
            (w , edge-uw) = uw tt
            (ux , vx , uvx) = b tt
            (x , edge-ux) = ux tt
            (wx , uwx) = d tt
            (vertex , v , uv) = edge tt
            (c , u) = vertex tt
        in fst (G ((((((c tt , u) , (v tt , uv)) ,
                  ((w tt , edge-uw) , (vw tt , uvw))) ,
                 ((x tt , edge-ux) , (vx tt , uvx))) , (wx tt , uwx)) , t tt)) }
    left row5Strict _ = refl
    right row5Strict _ = refl

    row5 : Iso SemiSimplicial5′ (H.Row 4)
    row5 = subst (Iso SemiSimplicial5′) (sym adjust) row5Strict
```

## Equalities of finite prefixes

Univalence identifies each finite prefix with its type-valued normal form.

```agda
  SemiSimplicial1≡SemiSimplicial1′ : νTypes.PreAt ⊤ 1 ≡ SemiSimplicial1′
  SemiSimplicial1≡SemiSimplicial1′ = ua (compare 0 row1)

  SemiSimplicial2≡SemiSimplicial2′ : νTypes.PreAt ⊤ 2 ≡ SemiSimplicial2′
  SemiSimplicial2≡SemiSimplicial2′ = ua (compare 1 row2)

  SemiSimplicial3≡SemiSimplicial3′ : νTypes.PreAt ⊤ 3 ≡ SemiSimplicial3′
  SemiSimplicial3≡SemiSimplicial3′ = ua (compare 2 row3)

  SemiSimplicial4≡SemiSimplicial4′ : νTypes.PreAt ⊤ 4 ≡ SemiSimplicial4′
  SemiSimplicial4≡SemiSimplicial4′ = ua (compare 3 row4)

  SemiSimplicial5≡SemiSimplicial5′ : νTypes.PreAt ⊤ 5 ≡ SemiSimplicial5′
  SemiSimplicial5≡SemiSimplicial5′ = ua (compare 4 row5)
```

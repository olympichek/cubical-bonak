# Word diagrams of 1-types

A diagram assigns a 1-type to each dimension and a function to each word, with comparison paths for identities and composites. A cover is a family over a diagram on which the words act compatibly. The cover by traces is used to prove equations between paths of a diagram.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Gpd.Diagram (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation
  using (isSet; GDom; isGroupoidDom; isSetΣ; isPropΠ; isProp→isSet; isProp→PathP;
         truncatedRetract)
open import Bonak.Lib.Equiv using (isContrSingl; isContr→isProp)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.νGpd A using (HGpd₀)
open import Bonak.Truncations.Presheaf.Shape
open Words A
open import Bonak.Truncations.Presheaf.Gpd.Paths
```

## Diagrams of 1-types

A diagram assigns functions to words. It includes a comparison path for each identity and each composite. The last three fields compare paths between the same points. They are propositions because all the levels are 1-types.

```agda
record Diagram : Set₁ where
  field
    obj : ℕ → HGpd₀
  El : ℕ → Set
  El n = GDom (obj n)

  field
    res : ∀ {n m} → Word n m → El m → El n
    idPath : ∀ n (x : El n) → res (identity n) x ≡ x
    cmp : ∀ {n m p} (f : Word n m) (g : Word m p) (x : El p)
        → res (f then g) x ≡ res f (res g x)

  along : ∀ {n m} {f g : Word n m} → f ≡ g → (x : El m) → res f x ≡ res g x
  along e x i = res (e i) x

  field
    leftLaw : ∀ {n m} (f : Word n m) x →
      along (left f) x ≡ cmp (identity n) f x · idPath n (res f x)
    rightLaw : ∀ {n m} (f : Word n m) x →
      along (right f) x ≡ cmp f (identity m) x · cong (res f) (idPath m x)
    assocLaw : ∀ {n m p l} (f : Word n m) (g : Word m p) (h : Word p l) x →
      along (assoc f g h) x · cmp f (g then h) x · cong (res f) (cmp g h x)
      ≡ cmp (f then g) h x · cmp f g (res h x)
open Diagram public
```

To give a path of diagrams we give the action and the two comparisons along a path of their object families. In each coherence field, sethood of the path type fills the remaining proof.

```agda
module _ {D E : Diagram} (O : obj D ≡ obj E)
         (F : PathP (λ i → ∀ {n m} → Word n m → GDom (O i m) → GDom (O i n))
              (res D) (res E))
         (U : PathP (λ i → ∀ n (x : GDom (O i n)) → F i (identity n) x ≡ x)
              (idPath D) (idPath E))
         (C : PathP (λ i → ∀ {n m p} (f : Word n m) (g : Word m p) (x : GDom (O i p))
                       → F i (f then g) x ≡ F i f (F i g x)) (cmp D) (cmp E)) where
  diagramPath : D ≡ E
  diagramPath i .obj = O i
  diagramPath i .res = F i
  diagramPath i .idPath = U i
  diagramPath i .cmp = C i
  diagramPath i .leftLaw {n} f =
    isProp→PathP (λ j → isPropΠ λ x → isGroupoidDom (O j n) _ _
      (λ t → F j (left f t) x) (C j (identity n) f x · U j n (F j f x)))
      (leftLaw D f) (leftLaw E f) i
  diagramPath i .rightLaw {n} {m} f =
    isProp→PathP (λ j → isPropΠ λ x → isGroupoidDom (O j n) _ _
      (λ t → F j (right f t) x) (C j f (identity m) x · cong (F j f) (U j m x)))
      (rightLaw D f) (rightLaw E f) i
  diagramPath i .assocLaw {n} f g h =
    isProp→PathP (λ j → isPropΠ λ x → isGroupoidDom (O j n) _ _
      ((λ t → F j (assoc f g h t) x) · C j f (g then h) x · cong (F j f) (C j g h x))
      (C j (f then g) h x · C j f g (F j h x)))
      (assocLaw D f g h) (assocLaw E f g h) i
```

## Cells with a word of origin

Fix an element `x` of a diagram. A trace of `y` is a word `w` and a path from the restriction of `x` along `w` to `y`. The type of all pairs of a cell and its trace is a set. Over each word, the cell and path form a singleton. Consequently any two paths between cells which lift between the same traces agree.

```agda
private variable
  n m p l : ℕ

record Cover (D : Diagram) : Set₁ where
  field
    Above : ∀ {n} → El D n → Set
    pull : ∀ {n m} (f : Word n m) {x : El D m} → Above x → Above (res D f x)
    pull-id : ∀ {n} {x : El D n} (u : Above x)
            → PathP (λ i → Above (idPath D n x i)) (pull (identity n) u) u
    pull-seq : ∀ {n m p} (f : Word n m) (g : Word m p) {x : El D p} (u : Above x)
             → PathP (λ i → Above (cmp D f g x i)) (pull (f then g) u) (pull f (pull g u))
open Cover public

module Origin (s : isSet A) (D : Diagram) {l : ℕ} (x : El D l) where
  Trace : ∀ {n} → El D n → Set
  Trace {n} y = Σ[ w ∈ Word n l ] (res D w x ≡ y)

  start : Trace x
  start = identity l , idPath D l x

  remember : Cover D
  remember .Above = Trace
  remember .pull f (w , t) = (f then w) , cmp D f w x · cong (res D f) t
  remember .pull-id {n} {y} (w , t) i = left w i , square proof i
    where
    proof : along D (left w) x · t ≡
      (cmp D (identity n) w x · cong (res D (identity n)) t) · idPath D n y
    proof = leftLaw D w x ▷ᵖ t ∙ sym (group (cmp D (identity n) w x) _ t)
      ∙ cmp D (identity n) w x ◁ᵖ sym (naturality {F = res D (identity n)} {G = λ z → z}
                                             (idPath D n) t)
      ∙ group (cmp D (identity n) w x) (cong (res D (identity n)) t) _
  remember .pull-seq f g {y} (w , t) i = assoc f g w i , square proof i
    where
    F = res D f
    G = res D g
    proof : along D (assoc f g w) x
              · cmp D f (g then w) x · cong F (cmp D g w x · cong G t)
          ≡ (cmp D (f then g) w x · cong (res D (f then g)) t) · cmp D f g y
    proof = along D (assoc f g w) x ◁ᵖ (cmp D f (g then w) x ◁ᵖ
              distribute F (cmp D g w x) (cong G t))
      ∙ append (assocLaw D f g w x) _
      ∙ cmp D (f then g) w x ◁ᵖ
          sym (naturality {F = res D (f then g)} {G = λ z → F (G z)} (cmp D f g) t)
      ∙ group (cmp D (f then g) w x) (cong (res D (f then g)) t) _

  totalSet : (n : ℕ) → isSet (Σ (El D n) Trace)
  totalSet n = truncatedRetract 1 (λ { (y , w , t) → w , y , t })
    (λ { (w , y , t) → y , w , t }) (λ _ → refl)
    (isSetΣ (wordSet s n l)
      (λ w → isProp→isSet (isContr→isProp (isContrSingl (res D w x)))))

  unique : {y z : El D n} {u : Trace y} {v : Trace z} (p q : y ≡ z)
         → PathP (λ i → Trace (p i)) u v → PathP (λ i → Trace (q i)) u v → p ≡ q
  unique {n} {y} {z} {u} {v} p q r t i j =
    totalSet n (y , u) (z , v) (λ k → p k , r k) (λ k → q k , t k) i j .fst
```

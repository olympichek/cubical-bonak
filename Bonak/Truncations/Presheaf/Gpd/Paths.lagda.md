# Composites of paths

This page collects the path algebra for comparison paths in 1-types. The first section fixes an opaque composition and relates the two routes around a hexagon. The second translates laws between the two orientations of a comparison path.

```agda
module Bonak.Truncations.Presheaf.Gpd.Paths where

open import Bonak.Lib.Prelude
import Bonak.Lib.Path as Laws
open import Bonak.Lib.Path
  using (Square; Square→compPath; compPath→Square; compPath-filler)
open import Bonak.Truncations.Coherence.Hexagon using (Hexagon; hexagon)
```

## Paths around a hexagon

We use right-associated composites for paths around the two sides of a hexagon. The two constituent squares express exactly this equality, with the shared edge recovered by filling the first square.

```agda
private variable
  W X Y Z : Set
  a b c d e f g : X
```

The operator `_·_` denotes ordinary path composition. Keeping its implementation opaque prevents conversion from expanding long composites while inferring the edges of a square. The path `expand` recovers the underlying composition.

```agda
infixr 30 _·_
opaque
  _·_ : a ≡ b → b ≡ c → a ≡ c
  p · q = p ∙ q

  expand : (p : a ≡ b) (q : b ≡ c) → p · q ≡ p ∙ q
  expand p q = refl

  group : (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) → p · q · r ≡ (p · q) · r
  group = Laws.assoc

  leftId : (p : a ≡ b) → refl · p ≡ p
  leftId p = sym (Laws.lUnit p)

  rightId : (p : a ≡ b) → p · refl ≡ p
  rightId p = sym (Laws.rUnit p)

  lCancel : (p : a ≡ b) → sym p · p ≡ refl
  lCancel = Laws.lCancel

  rCancel : (p : a ≡ b) → p · sym p ≡ refl
  rCancel = Laws.rCancel

  distribute : (F : X → Y) {a b c : X} (p : a ≡ b) (q : b ≡ c)
             → cong F (p · q) ≡ cong F p · cong F q
  distribute f p q = Laws.congFunct f p q

  reverse : (p : a ≡ b) (q : b ≡ c) → sym (p · q) ≡ sym q · sym p
  reverse = Laws.symDistr

  square : {p : a ≡ b} {q : b ≡ d} {r : a ≡ c} {s : c ≡ d}
         → p · q ≡ r · s → Square r q p s
  square = compPath→Square

  commute : {p : a ≡ b} {q : b ≡ d} {r : a ≡ c} {s : c ≡ d}
          → Square r q p s → p · q ≡ r · s
  commute = Square→compPath

infixr 32 _◁ᵖ_
infixl 33 _▷ᵖ_

_◁ᵖ_ : (p : a ≡ b) {q r : b ≡ c} → q ≡ r → p · q ≡ p · r
p ◁ᵖ h = cong (p ·_) h

_▷ᵖ_ : {p q : a ≡ b} → p ≡ q → (r : b ≡ c) → p · r ≡ q · r
h ▷ᵖ r = cong (_· r) h

naturality : {F G : X → Y} (η : (x : X) → F x ≡ G x) {u v : X} (p : u ≡ v)
           → cong F p · η v ≡ η u · cong G p
naturality η p = commute (λ i j → η (p i) j)

cancelL : (p : a ≡ b) {q r : b ≡ c} → p · q ≡ p · r → q ≡ r
cancelL p {q} {r} e =
  sym (leftId q) ∙ sym (lCancel p) ▷ᵖ q ∙ sym (group (sym p) p q)
  ∙ sym p ◁ᵖ e ∙ group (sym p) p r ∙ lCancel p ▷ᵖ r ∙ leftId r

step : {p : a ≡ b} {q : b ≡ d} {r : a ≡ c} {s : c ≡ d}
     → p · q ≡ r · s → (t : d ≡ e) → p · q · t ≡ r · s · t
step {p = p} {q} {r} {s} h t = group p q t ∙ h ▷ᵖ t ∙ sym (group r s t)

module _ {Q R S : Y → X} {a b c d e f : Y} {l : a ≡ c} {r : b ≡ d} {z : e ≡ f}
         {k : Q a ≡ R b} {u : Q c ≡ S e} {v : R d ≡ S f} where
  routes : Hexagon Q R S l r z k u v
         → cong Q l · u · cong S z ≡ k · cong R r · v
  routes (hexagon h m j) =
    cong Q l ◁ᵖ commute j
    ∙ step {p = cong Q l} {q = m} {r = k} {s = cong R r} (commute h) v

  fillHex : cong Q l · u · cong S z ≡ k · cong R r · v
          → Hexagon Q R S l r z k u v
  fillHex h = hexagon (square first) m
    (square (cancelL (cong Q l) {q = u · cong S z} {r = m · v}
      (h ∙ sym (step {p = cong Q l} {q = m} {r = k} {s = cong R r} first v))))
    where
    m : Q c ≡ R d
    m = sym (cong Q l) · k · cong R r
    first : cong Q l · m ≡ k · cong R r
    first = group (cong Q l) (sym (cong Q l)) (k · cong R r)
          ∙ rCancel (cong Q l) ▷ᵖ (k · cong R r)
          ∙ leftId (k · cong R r)
triple : (F : X → Y) {a b c d : X} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) →
         cong F (p · q · r) ≡ cong F p · cong F q · cong F r
triple F p q r = distribute F p (q · r) ∙ cong F p ◁ᵖ distribute F q r

append : {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {u : a ≡ e} {v : e ≡ d} →
         p · q · r ≡ u · v → (t : d ≡ f) → p · q · r · t ≡ u · v · t
append {p = p} {q} {r} h t = p ◁ᵖ group q r t ∙ step h t

map-three : (F : X → Y) {a b c d e f : X}
            {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {u : a ≡ e} {v : e ≡ f} {w : f ≡ d}
          → p · q · r ≡ u · v · w → {y : Y} (t : F d ≡ y)
          → cong F p · cong F q · cong F r · t ≡ cong F u · cong F v · cong F w · t
map-three F {p = p} {q} {r} {u} {v} {w} h t =
  cong F p ◁ᵖ group (cong F q) (cong F r) t
  ∙ step (sym (triple F p q r) ∙ cong (cong F) h ∙ triple F u v w) t
  ∙ cong F u ◁ᵖ sym (group (cong F v) (cong F w) t)
```

A pair of dependent paths can be composed over the chosen composite of their base paths. A path in the total space then projects to the prescribed composite.

```agda
opaque
  unfolding _·_
  composeOver : {X : Set} (P : X → Set) {x y z : X} {p : x ≡ y} {q : y ≡ z}
                {u : P x} {v : P y} {w : P z}
              → PathP (λ i → P (p i)) u v → PathP (λ i → P (q i)) v w
              → PathP (λ i → P ((p · q) i)) u w
  composeOver P {p = p} {q} h k i =
    comp′ (λ j → P (compPath-filler p q j i))
      (λ j → λ { (i = i0) → h i0 ; (i = i1) → k j }) (h i)
diag : (F : I → X → Y) {x y : X} (p : x ≡ y)
     → (λ i → F i (p i)) ≡ cong (F i0) p · (λ i → F i y)
diag F p = sym (rightId (λ i → F i (p i))) ∙ commute (λ i j → F i (p (i ∨ j)))

eraseL : (p : a ≡ b) (q : b ≡ c) → sym p · p · q ≡ q
eraseL p q = group (sym p) p q ∙ lCancel p ▷ᵖ q ∙ leftId q

through : (p : a ≡ b) (v : b ≡ f) (q : c ≡ d) (u : d ≡ f)
          (r : d ≡ e) (t : e ≡ g) (w : f ≡ g)
        → r · t ≡ u · w
        → (sym p · ((p · v) · sym (q · u)) · q · r) · t ≡ v · w
through p v q u r t w h =
  sym (group (sym p) (middle · q · r) t)
  ∙ sym p ◁ᵖ (sym (group middle (q · r) t)
    ∙ middle ◁ᵖ (sym (group q r t) ∙ q ◁ᵖ h ∙ group q u w)
    ∙ sym (group (p · v) (sym (q · u)) ((q · u) · w))
    ∙ (p · v) ◁ᵖ eraseL (q · u) w
    ∙ sym (group p v w))
  ∙ eraseL p (v · w)
  where middle = (p · v) · sym (q · u)
```

## Orienting the comparisons

The pseudofunctor compositor goes from the composite of the images to the image of the composite. The comparison in a word diagram points the other way. Reversing the paths also reverses their order. The following lemmas translate the two unit laws and the associativity law at an individual cell.

```agda
module Orientation where
  record _↔_ (U V : Set) : Set where
    constructor both
    field
      to : U → V
      from : V → U
  open _↔_ public

  opaque
    unfolding _·_
    unitLaw : (p : a ≡ b) (q : b ≡ c) (r : c ≡ a) →
      (((p ∙ q) ∙ r) ≡ refl) ↔ (r ≡ sym q · sym p)
    unitLaw p q r = both
      (λ h → sym (eraseL (p · q) r) ∙ sym (p · q) ◁ᵖ h
           ∙ rightId (sym (p · q)) ∙ reverse p q)
      (λ h → (p · q) ◁ᵖ (h ∙ sym (reverse p q)) ∙ rCancel (p · q))

    assocLaw : (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (u : a ≡ e) (v : e ≡ d) →
      (((p ∙ q) ∙ r) ≡ ((refl ∙ u) ∙ v))
      ↔ (sym r · sym q · sym p ≡ sym v · sym u)
    assocLaw p q r u v = both
      (λ h → sym lhs ∙ cong sym h ∙ rhs)
      (λ h → cong sym (lhs ∙ h ∙ sym rhs))
      where
      lhs : sym ((p · q) · r) ≡ sym r · sym q · sym p
      lhs = reverse (p · q) r ∙ sym r ◁ᵖ reverse p q
      rhs : sym ((refl · u) · v) ≡ sym v · sym u
      rhs = cong sym (leftId u ▷ᵖ v) ∙ reverse u v

  adjust : {x y x′ y′ : X} {R : Set} → x ≡ x′ → y ≡ y′ → ((x′ ≡ y′) ↔ R)
         → ((x ≡ y) ↔ R)
  adjust p q e = both (λ h → to e (sym p ∙ h ∙ q)) (λ k → p ∙ from e k ∙ sym q)
```

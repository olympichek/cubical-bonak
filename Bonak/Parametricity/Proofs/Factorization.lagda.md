# Factorizations and observations in loop spaces

A map factors through its source and through its target. The [endpoint rule](/Bonak/Parametricity/Leibniz.lagda.md#inductive-identities) implies that an observation in a fixed small loop space agrees on these two factorizations.

```agda
module Bonak.Parametricity.Proofs.Factorization where
```

## Factoring a family of maps with inductive identities

For a family of maps indexed by `I`, record the intermediate family and the equation for the composite. The two endpoint factorizations use the identity map on the source and on the target respectively.

```agda
open import Bonak.Lib.Identity
open import Bonak.Parametricity.Leibniz using (Endpoint)
open import Bonak.Lib.Prelude using () renaming (⊥ to 𝟘)
open import Agda.Builtin.Unit renaming (⊤ to 𝟙; tt to ⋆)
open import Agda.Builtin.Cubical.Equiv using (equiv-proof)
import Bonak.Lib.Equiv as L
import Bonak.Lib.Prelude as C
open import Bonak.Lib.Truncation using (isSet)

private
  incoming : Set → Set₁
  incoming Y = Σ Set λ X → X → Y

  incomingPath : {X Y : Set} (e : L.Iso X Y) →
                 _≡_ {A = incoming Y} (X , L.to e) (Y , λ b → b)
  incomingPath e = identity (λ i → L.via e i , L.ua-unglue (L.equiv e) i)

  Πmap : {I : Set} → (I → Set) → (I → Set) → Set
  Πmap {I} A B = (i : I) → A i → B i

module Vertical {I : Set} (A B : I → Set) (h : Πmap A B) where
  V : Set₁
  V = Σ (I → Set) λ T → Σ (Πmap A T) λ u → Σ (Πmap T B) λ v →
    (λ i a → v i (u i a)) ≡ h

  start end : V
  start = A , (λ _ a → a) , h , refl
  end = B , h , (λ _ b → b) , refl

  T : Set → I → Set
  T J i = Σ (B i) λ b → J → Σ (A i) λ a → h i a ≡ b
  inc : ∀ J → Πmap A (T J)
  inc J i a = h i a , λ _ → a , refl
  dec : ∀ J → Πmap (T J) B
  dec J _ = fst
  interpolate : Set → V
  interpolate J = T J , inc J , dec J , refl

  fromEnd : {T : I → Set} {v : Πmap T B} →
    (_≡_ {A = (i : I) → incoming (B i)} (λ i → T i , v i) (λ i → B i , λ b → b)) →
    (u : Πmap A T) (p : (λ i a → v i (u i a)) ≡ h) → (T , u , v , p) ≡ end
  fromEnd {T} {v} q = helper (λ i → T i , v i) q
    where
    helper : (t : (i : I) → incoming (B i)) →
      t ≡ (λ i → B i , λ b → b) →
      (u : Πmap A (λ i → fst (t i))) →
      (p : (λ i a → snd (t i) (u i a)) ≡ h) →
      ((λ i → fst (t i)) , u , (λ i → snd (t i)) , p) ≡ end
    helper ._ refl ._ refl = refl

  endPath : interpolate 𝟘 ≡ end
  endPath = fromEnd {T = T 𝟘} {v = dec 𝟘} (ext λ i → incomingPath (ev i)) (inc 𝟘) refl
    where
    ev : (i : I) → L.Iso (T 𝟘 i) (B i)
    ev i = L.iso fst (λ b → b , λ ())
      (λ { (b , f) → line (ap (λ g → b , g) (ext λ ())) }) (λ _ → C.refl)

  outgoing : (C : Set) → Set₁
  outgoing C = Σ Set (λ D → C → D)

  outUA : {X Y : Set} (e : L.Iso X Y) →
          _≡_ {A = outgoing X} (Y , L.to e) (X , λ v → v)
  outUA e = identity (λ i → L.via e (C.~ i) , L.ua-gluePt (L.equiv e) (C.~ i))

  incEq : (i : I) → L.Iso (A i) (T 𝟙 i)
  incEq i = L.iso (inc 𝟙 i) (λ t → fst (snd t ⋆)) (λ _ → C.refl)
    λ { (b , w) → line (via (fst (w ⋆)) (snd (w ⋆))) }
    where
    via : (a : A i) {b : B i} (p : h i a ≡ b) → inc 𝟙 i a ≡ (b , λ _ → a , p)
    via a refl = refl

  startPath : interpolate 𝟙 ≡ start
  startPath = via (λ i → T 𝟙 i , inc 𝟙 i) (ext λ i → outUA (incEq i)) (dec 𝟙) refl
    where
    via : (t : (i : I) → outgoing (A i)) →
      t ≡ (λ i → A i , λ a → a) →
      (v : Πmap (λ i → fst (t i)) B) →
      (p : (λ i a → v i (snd (t i) a)) ≡ h) →
      ((λ i → fst (t i)) , (λ i → snd (t i)) , v , p) ≡ start
    via ._ refl ._ refl = refl

  move : (ep : Endpoint) {R : Set} (x : R) (observe : V → x ≡ x) →
         observe start ≡ observe end
  move ep x observe =
    sym (ap observe startPath) ∙ sym (ep _ x x (λ J → observe (interpolate J))) ∙
    ap observe endPath
```

## Diagrams

We require a composition and unit laws. A factorization records a middle object, two arrows and an identity of the composite with the given arrow.

```agda
module _ {X Y : Set} (i : L.Iso X Y) (y : Y) where
  private
    F = Σ X λ x → L.to i x ≡ y
    from : (Σ X λ x → L.to i x C.≡ y) → F
    from (x , p) = x , identity p
    η : (u : F) → from (fst u , line (snd u)) C.≡ u
    η (x , p) j = x , round p j

  unique : (u v : Σ X λ x → L.to i x ≡ y) → u ≡ v
  unique u v = identity (C.sym (η u) C.∙
      C.cong from (C.sym (c (fst u , line (snd u))) C.∙ c (fst v , line (snd v)))
      C.∙ η v)
    where c = snd (equiv-proof (snd (L.equiv i)) y)

record Diagram : Set₂ where
  field
    Obj : Set₁
    Hom : Obj → Obj → Set
    id : ∀ X → Hom X X
    mul : ∀ X Y Z → Hom X Y → Hom Y Z → Hom X Z
    left : ∀ X Y f → mul X X Y (id X) f ≡ f
    right : ∀ X Y f → mul X Y Y f (id Y) ≡ f

module Factor (G : Diagram) (X Y : Diagram.Obj G) (f : Diagram.Hom G X Y) where
  open Diagram G

  Span : Set₁
  Span = Σ Obj λ Z → Σ (Hom X Z) λ g → Σ (Hom Z Y) λ h → mul X Z Y g h ≡ f

  first last : Span
  first = X , id X , f , left X Y f
  last = Y , f , id Y , right X Y f

  finish : ∀ g h (p : mul X Y Y g h ≡ f) → h ≡ id Y → (Y , g , h , p) ≡ last
  finish g ._ p refl = ap (λ v → Y , fst v , id Y , snd v)
    (unique (L.iso (λ a → mul X Y Y a (id Y)) (λ a → a)
      (λ a → line (right X Y a)) (λ a → line (right X Y a))) f
      (g , p) (f , right X Y f))

Moves : Diagram → Set₁
Moves G = ∀ X Y f (A : Set) (x : A) (obs : Factor.Span G X Y f → x ≡ x) →
          obs (Factor.first G X Y f) ≡ obs (Factor.last G X Y f)

plain : Diagram
Diagram.Obj plain = Set
Diagram.Hom plain X Y = X → Y
Diagram.id plain _ x = x
Diagram.mul plain _ _ _ f g x = g (f x)
Diagram.left plain _ _ _ = refl
Diagram.right plain _ _ _ = refl

baseMoves : Endpoint → Moves plain
baseMoves ep X Y f R x obs = V.move ep x (λ u → obs (send u))
  where
  module V = Vertical (λ (_ : 𝟙) → X) (λ _ → Y) (λ _ → f)
  send : V.V → Factor.Span plain X Y f
  send (T , l , r , p) = T ⋆ , l ⋆ , r ⋆ , ap (λ h → h ⋆) p
```

## Transferring loops

Suppose a diagram acts on boundary points, with a second family of points projecting naturally to the boundaries. A cover presents each point as the image of a point with a set of underlying boundaries. Different points may have different presentations.

```agda
record Action (G : Diagram) : Set₂ where
  open Diagram G
  field
    B : Obj → Set
    run : ∀ X Y → Hom X Y → B X → B Y
    ident : ∀ X x → run X X (id X) x ≡ x
    mult : ∀ X Y Z f g x → run X Z (mul X Y Z f g) x ≡ run Y Z g (run X Y f x)

record Projection {G : Diagram} (v : Action G) : Set₂ where
  open Diagram G
  open Action v
  field
    Z : Obj → Set
    sub : ∀ X → Z X → B X
    lift : ∀ X Y → Hom X Y → Z X → Z Y
    natural : ∀ X Y f z → run X Y f (sub X z) ≡ sub Y (lift X Y f z)

module _ {G : Diagram} {v : Action G} (p : Projection v) where
  open Diagram G
  open Action v
  open Projection p

  record Hit (X : Obj) (z : Z X) : Set₁ where
    field
      W : Obj
      simple : isSet (B W)
      map : Hom W X
      elem : Z W
      fits : lift W X map elem ≡ z

  Cover : Set₁
  Cover = ∀ X z → Hit X z

private
  Loop : (A : Set) → A → Set
  Loop A x = x ≡ x

  along : {A : Set} {x y : A} (q : x ≡ y) {l : Loop A x} →
          Null l → Null (subst (Loop A) q l)
  along refl h = h
  across : {A : Set} {x y : A} (q : x ≡ y) {l : Loop A x} →
           Null (subst (Loop A) q l) → Null l
  across refl h = h

module Solve {G : Diagram} (m : Moves G) (v : Action G) where
  open Diagram G
  open Action v

  module _ (X Y : Obj) (f : Hom X Y) where
    open Factor G X Y f
    transfer : {A : Set} (b : A) (base : Span → A) → (∀ t → base t ≡ b) →
      (k : ∀ t → Loop A (base t)) → Null (k first) → Null (k last)
    transfer {A} b base same k h = across (same last) {l = k last}
      (along (same first) {l = k first} h ∙
        m X Y f A b (λ t → subst (Loop A) (same t) (k t)))

  variableTarget : (X : Obj) → isSet (B X) → (x : B X) →
    (k : ∀ Y f → Loop (B Y) (run X Y f x)) → ∀ Y f → Null (k Y f)
  variableTarget X set x k Y f =
    undo (k Y f) (subst (λ h → Null (ap h (k Y f))) (ext (ident Y)) moved)
    where
    open Factor G X Y f
    base : Span → B Y
    base (R , g , h , q) = run R Y h (run X R g x)
    same : ∀ t → base t ≡ run X Y f x
    same (R , g , h , q) = sym (mult X R Y g h x) ∙ ap (λ a → run X Y a x) q
    loop : ∀ t → Loop (B Y) (base t)
    loop (R , g , h , q) = ap (run R Y h) (k R g)
    moved = transfer X Y f (run X Y f x) base same loop
      (forgetLoop (run X Y f) (k X (id X)) set)
    undo : {a : B Y} (p : a ≡ a) → Null (ap (λ t → t) p) → Null p
    undo p h = h ∙ lemma p
      where
      lemma : {a b : B Y} (p : a ≡ b) → ap (λ t → t) p ≡ p
      lemma refl = refl
```

## One and two arrows

Varying the source reduces the one-arrow problem to a discrete source. For two arrows, vary the middle object as well, reducing the first arrow to an identity.

```agda
  module Point (p : Projection v) (cover : Cover p) where
    open Projection p

    One : Set₁
    One = ∀ X Y f z → Loop (B Y) (run X Y f (sub X z))

    single : (k : One) → ∀ X Y f z → Null (k X Y f z)
    single k X Y f z =
      subst (λ w → Null (k X Y f w)) fits
        (subst (λ g → Null (k X Y g (lift W X map elem))) (left X Y f) moved)
      where
      open Hit (cover X z)
      open Factor G W X map
      base : Span → B Y
      base (R , g , h , q) = run R Y (mul R X Y h f) (sub R (lift W R g elem))
      same : ∀ t → base t ≡ run X Y f (run W X map (sub W elem))
      same (R , g , h , q) = mult R X Y h f (sub R (lift W R g elem)) ∙
        ap (run X Y f) (ap (run R X h) (sym (natural W R g elem)) ∙
          sym (mult W R X g h (sub W elem)) ∙ ap (λ a → run W X a (sub W elem)) q)
      loop : ∀ t → Loop (B Y) (base t)
      loop (R , g , h , q) = k R Y (mul R X Y h f) (lift W R g elem)
      start = lift W W (id W) elem
      moved = transfer W X map _ base same loop
        (variableTarget W simple (sub W start) (λ R l → k W R l start)
          Y (mul W X Y map f))

    Two : Set₁
    Two = ∀ X Y R f g z → Loop (B R) (run Y R g (run X Y f (sub X z)))

    double : (k : Two) → ∀ X Y R f g z → Null (k X Y R f g z)
    double k X Y R f g z =
      subst (λ h → Null (k X Y R f h z)) (left Y R g)
        (transfer X Y f _ base same loop firstNull)
      where
      open Factor G X Y f
      start : One
      start U V a t = subst (Loop (B V)) (ap (run U V a) (ident U (sub U t)))
        (k U U V (id U) a t)
      base : Span → B R
      base (U , a , b , q) = run U R (mul U Y R b g) (run X U a (sub X z))
      same : ∀ t → base t ≡ run Y R g (run X Y f (sub X z))
      same (U , a , b , q) = mult U Y R b g (run X U a (sub X z)) ∙
        ap (run Y R g) (sym (mult X U Y a b (sub X z)) ∙ ap (λ h → run X Y h (sub X z)) q)
      loop : ∀ t → Loop (B R) (base t)
      loop (U , a , b , q) = k X U R a (mul U Y R b g) z
      firstNull : Null (loop first)
      firstNull = across (ap (run X R (mul X Y R f g)) (ident X (sub X z)))
        {l = loop first} (single start X R (mul X Y R f g) z)
```

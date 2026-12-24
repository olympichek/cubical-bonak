# Contractibility of history squares

After any finite [history](/Bonak/Parametricity/SST.lagda.md#finite-histories), the type of choices for the next projection square is contractible under the [Leibniz principle](/Bonak/Parametricity/Leibniz.lagda.md). Composition gives a canonical square. To compare it with an arbitrary square, we first study maps from prefixes with set-valued boundaries. Such prefixes exist over every universe, because a [universe](/Bonak/Parametricity/Universe.lagda.md) contains all sets.

```agda
open import Bonak.Parametricity.Universe using (Class)

module Bonak.Parametricity.Proofs.HistorySquares (V : Class) where

open Class V
import Bonak.Parametricity.SST as Histories
import Bonak.Parametricity.Leibniz as Law
open Law using (Endpoint)
open import Bonak.Lib.Identity using (ext; identity; line; setId)
import Bonak.Lib.Equiv as L
import Bonak.Lib.Prelude as C
open import Bonak.Lib.Truncation using (isSet; isSet⊤; isSetΣ; isProp→isSet)

module Raw where
  open import Bonak.Lib.Identity public using (ℕ; zero; suc; Σ; _,_; fst; snd;
    _≡_; refl; subst; ap; sym; _∙_)
  open Histories.Histories V public
```

A family of codes `B` gives the family of small types `fam B`, along which labels are transported.

```agda
fam : {T : Set} → (T → Universe) → T → Set
fam B t = Dom (B t)
```

## Discrete prefixes

A class of discrete prefixes is given by a predicate `ok` which implies that the boundaries of a prefix form a set. It must be closed under merging a family of sets into a prefix. Initially a prefix is a type of colours, and it is discrete when the colours form a set. Each step also requires the new fillers to be sets.

```agda
module Sets where
  open Raw

  record Good (d : State) : Set₁ where
    field
      ok : Pre d → Set
      setBoundary : ∀ p → ok p → isSet (Boundary d p)
      merge-closed : ∀ p X → ok p → (∀ t → isSet (Dom (X t))) → ok (merge d p X)
  open Good

  start : Good initial
  ok start X = isSet (Dom X)
  setBoundary start _ v = v
  merge-closed start _ _ = isSetΣ

  advance : ∀ {d} → Good d → (s : NaturalitySquare d) → Good (next d s)
  ok (advance g s) (p , X) = Σ (ok g p) λ _ → ∀ t → isSet (Dom (X t))
  setBoundary (advance {d} g s) (p , X) (v , k) =
    isSetΣ (setBoundary g _ (merge-closed g p X v k)) (λ t → k (restr d p X t))
  merge-closed (advance {d} g s) (p , X) Y (v , k) l =
    merge-closed g p X v k , λ t → isSetΣ (k (restr d p X t)) (λ u → l (t , u))
```

## Composing maps between prefixes

To construct a projection square it suffices to compose maps, relate the action of a composite to the two successive actions, and commute projection with lifting. To repeat the construction at the next rank, lifting must also preserve composition. No unit or associativity witnesses occur in these data.

```agda
module Maps where
  open Raw

  record Composition (d : State) : Set₂ where
    field
      mul : (X Y Z : Pre d) → Hom d X Y → Hom d Y Z → Hom d X Z
      run : ∀ X Y Z f g t →
        act d X Z (mul X Y Z f g) t ≡ act d Y Z g (act d X Y f t)

    both : ∀ X Y Z f g A B C → Cell d X Y f A B → Cell d Y Z g B C →
           Cell d X Z (mul X Y Z f g) A C
    both X Y Z f g A B C a b t x =
      subst (fam C) (sym (run X Y Z f g t)) (b (act d X Y f t) (a t x))

  record Algebra (d : State) : Set₂ where
    field
      comp : Composition d
    open Composition comp public
    field
      strip : ∀ X Y f A B a →
        mul (merge d X A) (merge d Y B) Y (lift d X Y f A B a) (proj d Y B) ≡
        mul (merge d X A) X Y (proj d X A) f
      lift-composition : ∀ X Y Z f g A B C a b →
        mul (merge d X A) (merge d Y B) (merge d Z C)
          (lift d X Y f A B a) (lift d Y Z g B C b) ≡
        lift d X Z (mul X Y Z f g) A C (both X Y Z f g A B C a b)

    canonical : NaturalitySquare d
    canonical X Y f A B a t =
      sym (run (merge d X A) X Y (proj d X A) f t) ∙
      ap (λ h → act d (merge d X A) Y h t) (sym (strip X Y f A B a)) ∙
      run (merge d X A) (merge d Y B) Y (lift d X Y f A B a) (proj d Y B) t

  initialAlgebra : Algebra initial
  Composition.mul (Algebra.comp initialAlgebra) X Y Z f g x = g (f x)
  Composition.run (Algebra.comp initialAlgebra) X Y Z f g t = refl
  Algebra.strip initialAlgebra X Y f A B a = refl
  Algebra.lift-composition initialAlgebra X Y Z f g A B C a b = refl
```

### Two families of loops

A point in the merged source projects to a boundary in the source prefix. Follow that boundary along one or two maps. We ask whether every loop assigned uniformly to the resulting point is reflexivity. The quantifiers over the diagrams are inside the argument to `Rigid`. Individual boundaries can have nontrivial loops.

```agda
  module Tests (d : State) where
    One : Set₁
    One = (X Y : Pre d) (f : Hom d X Y)
          (A : Boundary d X → Universe) (B : Boundary d Y → Universe)
          (a : Cell d X Y f A B) (t : Boundary d (merge d X A)) →
      let y = act d X Y f (restr d X A t) in y ≡ y

    Two : Set₁
    Two = (X Y Z : Pre d) (f : Hom d X Y) (g : Hom d Y Z)
          (A : Boundary d X → Universe) (B : Boundary d Y → Universe)
          (C : Boundary d Z → Universe)
          (a : Cell d X Y f A B) (b : Cell d Y Z g B C) (t : Boundary d (merge d X A)) →
      let z = act d Y Z g (act d X Y f (restr d X A t)) in z ≡ z

    record Rigid : Set₁ where
      field
        one : (k : One) → ∀ X Y f A B a t → refl ≡ k X Y f A B a t
        two : (k : Two) → ∀ X Y Z f g A B C a b t → refl ≡ k X Y Z f g A B C a b t

  private variable
    T : Set
    x y : T

  cancel : (p q : x ≡ y) → refl ≡ p ∙ sym q → p ≡ q
  cancel p refl h = sym (unit p) ∙ sym h
    where
    unit : {T : Set} {x y : T} (q : x ≡ y) → q ∙ refl ≡ q
    unit refl = refl

  module _ {d : State} (alg : Algebra d) (h : Tests.Rigid d) where
    open Algebra alg
    open Tests d
    contracts : (k : NaturalitySquare d) → canonical ≡ k
    contracts k = ext λ X → ext λ Y → ext λ f → ext λ A → ext λ B → ext λ a → ext λ t →
      cancel (canonical X Y f A B a t) (k X Y f A B a t) (Rigid.one h loop X Y f A B a t)
      where
      loop : One
      loop X Y f A B a t = canonical X Y f A B a t ∙ sym (k X Y f A B a t)
```

### Transport of the last label

In a composite of two maps the last label can travel by two routes. One uses the square of the composite. The other uses the two separate squares. The routes have a common start at the point used in `Two`, and the loop formed by the two routes is precisely the coherence needed for composition of boundary actions.

```agda
  Over : (B : T → Set) {x y : T} → x ≡ y → B x → B y → Set
  Over B p u v = subst B p u ≡ v

  pair : {B : T → Set} {x y : T} {u : B x} {v : B y} →
         (p : x ≡ y) → Over B p u v → _≡_ {A = Σ T B} (x , u) (y , v)
  pair refl refl = refl

  routes : {U V W : Set} (B : U → Set) (C : V → Set) (g : U → V)
           (b : (u : U) → B u → C (g u)) (r : W → V)
           {x y : U} {z : V} {i j : W} (s : i ≡ j) (p : z ≡ g x) (q : x ≡ y)
           (t : z ≡ r i) (u : g y ≡ r j) (v : B x) →
           sym p ∙ t ≡ ap g q ∙ u ∙ sym (ap r s) →
           Over (λ w → C (r w)) s (subst C t (subst C (sym p) (b x v)))
                                    (subst C u (b y (subst B q v)))
  routes B C g b r refl refl refl t u v h = ap (λ e → subst C e (b _ v)) (h ∙ unit u)
    where
    unit : {a b : _} (p : a ≡ b) → p ∙ refl ≡ p
    unit refl = refl

  module Step {d : State} (alg : Algebra d) (h : Tests.Rigid d) where
    open Algebra alg
    open Tests d
    d′ = next d canonical

    mapEq : ∀ X Y A B {f g : Hom d X Y} {a : Cell d X Y f A B} {b : Cell d X Y g A B} →
            (p : f ≡ g) → ((t : Boundary d X) (v : Dom (A t)) →
              Over (fam B) (ap (λ h → act d X Y h t) p) (a t v) (b t v)) →
              _≡_ {A = Hom d′ (X , A) (Y , B)} (f , a) (g , b)
    mapEq X Y A B refl q = ap (λ u → _ , u) (ext λ t → ext (q t))

    whole : ∀ X Y Z f g A B C a b t →
      act d (merge d X A) (merge d Z C)
        (lift d X Z (mul X Y Z f g) A C (both X Y Z f g A B C a b)) t
        ≡ act d (merge d Y B) (merge d Z C) (lift d Y Z g B C b)
            (act d (merge d X A) (merge d Y B) (lift d X Y f A B a) t)
    whole X Y Z f g A B C a b t =
      sym (ap (λ l → act d (merge d X A) (merge d Z C) l t)
        (lift-composition X Y Z f g A B C a b)) ∙
      run (merge d X A) (merge d Y B) (merge d Z C)
        (lift d X Y f A B a) (lift d Y Z g B C b) t

    module At (X Y Z : Pre d) (f : Hom d X Y) (g : Hom d Y Z)
              (A : Boundary d X → Universe) (B : Boundary d Y → Universe)
              (C : Boundary d Z → Universe)
              (a : Cell d X Y f A B) (b : Cell d Y Z g B C)
                (t : Boundary d (merge d X A)) where
      p = run X Y Z f g (restr d X A t)
      q = canonical X Y f A B a t
      s = whole X Y Z f g A B C a b t
      joint = canonical X Z (mul X Y Z f g) A C (both X Y Z f g A B C a b) t
      last = canonical Y Z g B C b (act d (merge d X A) (merge d Y B) (lift d X Y f A B a) t)
      short = sym p ∙ joint
      long = ap (act d Y Z g) q ∙ last ∙ sym (ap (restr d Z C) s)
      loop = short ∙ sym long

    advance : Composition d′
    Composition.mul advance (X , A) (Y , B) (Z , C) (f , a) (g , b) =
      mul X Y Z f g , both X Y Z f g A B C a b
    Composition.run advance (X , A) (Y , B) (Z , C) (f , a) (g , b) (t , v) =
      pair s (routes (fam B) (fam C) (act d Y Z g) b (restr d Z C) s p q joint last
        (a (restr d X A t) v)
        (cancel short long (Rigid.two h At.loop X Y Z f g A B C a b t)))
      where open At X Y Z f g A B C a b t

    private
      forgetPair : {A : Set} {B : A → Set} {x y : A} {u : B x} {v : B y}
                   (p : x ≡ y) (q : Over B p u v) → ap fst (pair {B = B} p q) ≡ p
      forgetPair refl refl = refl

      transportPair : {T : Set} (B : T → Set) (G : Σ T B → Set)
                      {i : T} (u v : Σ T B) (n : i ≡ fst u) (m : i ≡ fst v)
                      (e : u ≡ v) → ap fst e ≡ sym n ∙ m → (w : G v) →
        let J = λ t → Σ (B t) λ x → G (t , x) in
        Over J n (subst J (sym m) (snd v , w)) (snd u , subst G (sym e) w)
      transportPair B G u .u refl m refl h w =
        ap (λ p → subst (λ t → Σ (B t) (λ x → G (t , x))) (sym p) (snd u , w)) (sym h)

      transportStrip : {T R : Set} (B : T → Set) (l : R → T) {i j : R} {u v : T}
        (p : l i ≡ u) (q : l j ≡ v) (e : i ≡ j) (w : B v) →
        Over B (ap l e) (subst B (sym p) (subst B (sym q ∙ ap l (sym e) ∙ p) w))
          (subst B (sym q) w)
      transportStrip B l refl refl refl w = refl

    result : Algebra d′
    Algebra.comp result = advance
    Algebra.strip result (X , A) (Y , B) (f , a) J K c =
      mapEq (merge d X A) Y (snd (merge d′ (X , A) J)) B (strip X Y f A B a)
        λ t w → transportStrip (fam B) (λ k → act d (merge d X A) Y k t)
          (run (merge d X A) (merge d Y B) Y (lift d X Y f A B a) (proj d Y B) t)
          (run (merge d X A) X Y (proj d X A) f t)
          (strip X Y f A B a) (a (restr d X A t) (fst w))
    Algebra.lift-composition result (X , A) (Y , B) (Z , C) (f , a) (g , b) J K L v u =
      mapEq (merge d X A) (merge d Z C) (snd (merge d′ (X , A) J)) (snd (merge d′ (Z , C) L))
        (lift-composition X Y Z f g A B C a b) λ t w →
          let y = (t , fst w)
              e = Composition.run advance (X , A) (Y , B) (Z , C) (f , a) (g , b) y
              m = run (merge d X A) (merge d Y B) (merge d Z C)
                (lift d X Y f A B a) (lift d Y Z g B C b) t
              n = ap (λ k → act d (merge d X A) (merge d Z C) k t)
                (lift-composition X Y Z f g A B C a b)
              w′ = u (act d′ (X , A) (Y , B) (f , a) y) (v y (snd w))
          in transportPair (λ x → Dom (C (restr d Z C x))) (fam L) _ _ n m e
            (forgetPair {B = λ x → Dom (C (restr d Z C x))}
              (whole X Y Z f g A B C a b t) _) w′
```

## A single test using composable maps

We can test loops on a single map by sending them along a second map and then specializing the second map to the identity. Similarly, a loop at the source gives a loop at the target of an arbitrary map. The identity laws used here describe the action on boundaries and preservation of the identity under lifting.

```agda
module Identities where
  open Raw
  open Maps

  record Identity (d : State) : Set₂ where
    field
      id : ∀ X → Hom d X X
      runId : ∀ X t → act d X X (id X) t ≡ t

    unit : ∀ X A → Cell d X X (id X) A A
    unit X A t x = subst (fam A) (sym (runId X t)) x

    field
      liftId : ∀ X A → lift d X X (id X) A A (unit X A) ≡ id (merge d X A)

  start : Identity initial
  Identity.id start _ x = x
  Identity.runId start X t = refl
  Identity.liftId start X A = refl

  Test : State → Set₁
  Test d = (k : Tests.Two d) → ∀ X Y Z f g A B C a b t →
           refl ≡ k X Y Z f g A B C a b t

  module _ {d : State} (ids : Identity d) (test : Test d) where
    open Identity ids

    recover : ∀ X {x : Boundary d X} (p : x ≡ x) →
              refl ≡ ap (act d X X (id X)) p → refl ≡ p
    recover X {x} p e = subst (λ u → refl ≡ ap u p) (ext (runId X)) e ∙ plain p
      where
      plain : {x y : Boundary d X} (q : x ≡ y) → ap (λ a → a) q ≡ q
      plain refl = refl

    rigid : Tests.Rigid d
    Tests.Rigid.two rigid = test
    Tests.Rigid.one rigid k X Y f A B a t =
      recover Y (k X Y f A B a t) (test push X Y Y f (id Y) A B B a (unit Y B) t)
      where
      push : Tests.Two d
      push X Y Z f g A B C a b t = ap (act d Y Z g) (k X Y f A B a t)

    local : (k : (X : Pre d) (A : Boundary d X → Universe) (t : Boundary d (merge d X A)) →
                restr d X A t ≡ restr d X A t) →
            ∀ X A t → refl ≡ k X A t
    local k X A t = recover X (k X A t)
      (Tests.Rigid.one rigid (λ X Y f A B a t → ap (act d X Y f) (k X A t))
        X X (id X) A A (unit X A) t)
```

### Extending identities

The action of the lifted identity moves the base of the new label along `whole`. We compare the induced transport of the label with that of the original identity. Their difference is a loop at the projected boundary, so `local` supplies the needed coherence.

```agda
  module Next {d : State} (alg : Algebra d) (ids : Identity d) (test : Test d) where
    open Identity ids
    open Algebra alg using (canonical)
    open Step alg (rigid ids test) using (d′; mapEq)

    whole : ∀ X A t →
      act d (merge d X A) (merge d X A) (lift d X X (id X) A A (unit X A)) t ≡ t
    whole X A t =
      ap (λ k → act d (merge d X A) (merge d X A) k t) (liftId X A) ∙ runId (merge d X A) t

    loop : ∀ X A t → restr d X A t ≡ restr d X A t
    loop X A t = sym (runId X (restr d X A t)) ∙
      canonical X X (id X) A A (unit X A) t ∙ ap (restr d X A) (whole X A t)

    private
      align : {U V : Set} (B : U → Set) (f : V → U) {x y : V} {z : U}
              (p : x ≡ y) (q : z ≡ f y) (s : z ≡ f x) (v : B (f y)) →
              refl ≡ sym q ∙ s ∙ ap f p →
              Over (λ u → B (f u)) p (subst B s (subst B (sym q) v)) v
      align B f refl refl s v h = ap (λ u → subst B u v) (sym (unitPath s) ∙ sym h)
        where
        unitPath : {a b : _} (p : a ≡ b) → p ∙ refl ≡ p
        unitPath refl = refl

      pairId : {U : Set} (B : U → Set) (C : Σ U B → Set)
        {x y z : U} {v : B x} {w : B z} (p : x ≡ y) (q : y ≡ z)
        (a : Over B (p ∙ q) v w) (t : C (z , w)) →
        let L = λ x → Σ (B x) λ v → C (x , v) in
        Over L p (v , subst C (sym (pair (p ∙ q) a)) t) (subst L (sym q) (w , t))
      pairId B C refl refl refl t = refl

    advance : Identity d′
    Identity.id advance (X , A) = id X , unit X A
    Identity.runId advance (X , A) (t , v) =
      pair (whole X A t) (align (fam A) (restr d X A) (whole X A t) (runId X (restr d X A t))
        (canonical X X (id X) A A (unit X A) t) v (local ids test loop X A t))
    Identity.liftId advance (X , A) J =
      mapEq (merge d X A) (merge d X A) (snd (merge d′ (X , A) J)) (snd (merge d′ (X , A) J))
        (liftId X A) λ t w → pairId (λ u → Dom (A (restr d X A u))) (fam J)
          (ap (λ k → act d (merge d X A) (merge d X A) k t) (liftId X A))
          (runId (merge d X A) t)
          (align (fam A) (restr d X A) (whole X A t) (runId X (restr d X A t))
            (canonical X X (id X) A A (unit X A) t) (fst w) (local ids test loop X A t))
          (snd w)
```

## Moving the middle prefix

For a fixed composite, a factorization records a middle object, two arrows and an identity of their composite with the original arrow. We compare the two unit factorizations by observations in small loop spaces. In particular, we keep the composite witness in the argument of an observation.

```agda
open import Bonak.Parametricity.Proofs.Factorization V

module Spans where
  open Raw
  open Maps
  open Identities using (Identity)

  record Units {d : State} (alg : Algebra d) (ids : Identity d) : Set₁ where
    open Identity ids
    open Algebra alg
    field
      left : ∀ X Y f → mul X X Y (id X) f ≡ f
      right : ∀ X Y f → mul X Y Y f (id Y) ≡ f

  module _ {d : State} (alg : Algebra d) (ids : Identity d) (u : Units alg ids) where
    open Identity ids
    open Algebra alg
    open Units u
    lower : Diagram
    Diagram.Obj lower = Pre d
    Diagram.Hom lower = Hom d
    Diagram.id lower = id
    Diagram.mul lower = mul
    Diagram.left lower = left
    Diagram.right lower = right

  Bare : State → Set₁
  Bare d = (k : ∀ X Y (f : Hom d X Y) t → act d X Y f t ≡ act d X Y f t) →
           ∀ X Y f t → refl ≡ k X Y f t
```

### Adding a layer

The multiplication of label maps uses transport along the composition law on boundaries. To lift the unit equations, the path obtained by applying a unit equation to a boundary must agree with the path obtained by composing the actions. Both have the same endpoints. Their difference is an instance of `Bare`, the test on an arbitrary boundary point with no added layer.

```agda
  module Extend {d : State} (alg : Algebra d) (ids : Identity d)
                (u : Units alg ids) (bare : Bare d) where
    open Identity ids
    open Algebra alg
    open Units u

    module Laws (X Y : Pre d) (f : Hom d X Y) (t : Boundary d X) where
      p = run X X Y (id X) f t
      q = run X Y Y f (id Y) t
      e = ap (λ k → act d X Y k t) (left X Y f)
      e′ = ap (λ k → act d X Y k t) (right X Y f)
      l = p ∙ ap (act d X Y f) (runId X t)
      r′ = q ∙ runId Y (act d X Y f t)
      loopL = sym e ∙ l
      loopR = sym e′ ∙ r′

    private
      equal : {A : Set} {x y : A} (p q : x ≡ y) → refl ≡ sym p ∙ q → p ≡ q
      equal refl q h = h

      over : ∀ X Y A B {f g : Hom d X Y} {a : Cell d X Y f A B} {b : Cell d X Y g A B} →
             (p : f ≡ g) → ((t : Boundary d X) (v : Dom (A t)) →
             Over (fam B) (ap (λ h → act d X Y h t) p) (a t v) (b t v)) →
             Over (λ k → Cell d X Y k A B) p a b
      over X Y A B refl h = ext λ t → ext (h t)

      shiftL : {U V : Set} (T : U → Set) (B : V → Set) (F : U → V)
               (b : ∀ x → T x → B (F x)) {x y : U} {z : V}
               (p : x ≡ y) (q : z ≡ F x) (e : z ≡ F y) → e ≡ q ∙ ap F p →
               (v : T y) →
               Over B e (subst B (sym q) (b x (subst T (sym p) v))) (b y v)
      shiftL T B F b refl refl .refl refl v = refl

      shiftR : {U : Set} (B : U → Set) {x y z : U}
               (q : x ≡ y) (p : y ≡ z) (e : x ≡ z) → e ≡ q ∙ p →
               (v : B z) → Over B e (subst B (sym q) (subst B (sym p) v)) v
      shiftR B refl refl .refl refl v = refl

    along : ∀ X A T → (∀ t → Dom (A t) → Dom (T t)) → Cell d X X (id X) A T
    along X A T a t x = subst (fam T) (sym (runId X t)) (a t x)

    byLeft : ∀ X Y f A B T a b →
      Over (λ k → Cell d X Y k A B) (left X Y f)
        (both X X Y (id X) f A T B (along X A T a) b)
        (λ t x → b t (a t x))
    byLeft X Y f A B T a b = over X Y A B (left X Y f) λ t v →
      let open Laws X Y f t in
      shiftL (fam T) (fam B) (act d X Y f) b (runId X t) p e
        (equal e l (bare Laws.loopL X Y f t)) (a t v)

    byRight : ∀ X Y f A B a →
      Over (λ k → Cell d X Y k A B) (right X Y f)
        (both X Y Y f (id Y) A B B a (unit Y B)) a
    byRight X Y f A B a = over X Y A B (right X Y f) λ t v →
      let open Laws X Y f t in
      shiftR (fam B) q (runId Y (act d X Y f t)) e′ (equal e′ r′ (bare Laws.loopR X Y f t))
        (a t v)

    upper : Diagram
    Diagram.Obj upper = NextPre d
    Diagram.Hom upper = NextHom d
    Diagram.id upper (X , A) = id X , unit X A
    Diagram.mul upper (X , A) (Y , B) (Z , C) (f , a) (g , b) =
      mul X Y Z f g , both X Y Z f g A B C a b
    Diagram.left upper (X , A) (Y , B) (f , a) =
      pair (left X Y f) (byLeft X Y f A B A (λ _ x → x) a)
    Diagram.right upper (X , A) (Y , B) (f , a) =
      pair (right X Y f) (byRight X Y f A B a)
```

### Moving a factorization

First vary the label family over the source, keeping the underlying factorization fixed. Then vary the underlying factorization, using the pullback of the target family on each intermediate prefix. At the junction the two constructions have the same second leg. The type of first label maps with a prescribed composite is contractible, so the two composite witnesses agree after reindexing.

```agda
    module Motion (X Y : Pre d) (f : Hom d X Y)
      (A : Boundary d X → Universe) (B : Boundary d Y → Universe)
                  (a : Cell d X Y f A B) where
      module S = Factor (lower alg ids u) X Y f
      module T = Factor upper (X , A) (Y , B) (f , a)
      module V = Vertical A (λ t → B (act d X Y f t)) a

      vertical : V.Middle → T.Span
      vertical (F , l , r′ , q) =
        (X , F) , (id X , along X A F l) , (f , r′) ,
        pair (left X Y f) (byLeft X Y f A B F l r′ ∙ q)

      first : vertical V.start ≡ T.first
      first = ap (λ p → (X , A) , (id X , unit X A) , (f , a) , pair (left X Y f) p)
        (unitPath (byLeft X Y f A B A (λ _ x → x) a))
        where
        unitPath : {T : Set} {x y : T} (p : x ≡ y) → p ∙ refl ≡ p
        unitPath refl = refl

      module Lift (Z : Pre d) (l : Hom d X Z) (r′ : Hom d Z Y) (p : mul X Z Y l r′ ≡ f) where
        F : Boundary d Z → Universe
        F t = B (act d Z Y r′ t)
        m = mul X Z Y l r′
        D′ : Hom d X Y → Set
        D′ g = Cell d X Y g A B
        U = Cell d X Z l A F
        act′ : U → D′ m
        act′ v = both X Z Y l r′ A F B v (λ _ x → x)
        undo : D′ m → U
        undo v t x = subst (fam B) (run X Z Y l r′ t) (v t x)
        private
          undo₁ : ∀ {i j} (q : i ≡ j) (v : Dom (B j)) →
            subst (fam B) q (subst (fam B) (sym q) v) ≡ v
          undo₁ refl v = refl
          undo₂ : ∀ {i j} (q : i ≡ j) (v : Dom (B i)) →
            subst (fam B) (sym q) (subst (fam B) q v) ≡ v
          undo₂ refl v = refl

        base : L.Iso U (D′ m)
        base = L.iso act′ undo
          (λ v → line (ext λ t → ext λ x → undo₁ (run X Z Y l r′ t) (v t x)))
          (λ v → line (ext λ t → ext λ x → undo₂ (run X Z Y l r′ t) (v t x)))

        shift : ∀ {g} (q : m ≡ g) → L.Iso (D′ m) (D′ g)
        shift refl = L.iso (λ x → x) (λ x → x) (λ _ → C.refl) (λ _ → C.refl)

        carrier : ∀ {g} (q : m ≡ g) → L.to (shift q) ≡ subst D′ q
        carrier refl = refl

        iso : L.Iso U (D′ f)
        iso = L.compose base (shift p)
        fibre = Σ U λ v → L.to iso v ≡ a

        item : fibre
        item = L.back iso a , identity (L.right iso a)

        toSpan : fibre → T.Span
        toSpan (v , q) = (Z , F) , (l , v) , (r′ , (λ _ x → x)) ,
          pair p (sym (ap (λ h → h (act′ v)) (carrier p)) ∙ q)

      across : S.Span → T.Span
      across (Z , l , r′ , p) = Lift.toSpan Z l r′ p (Lift.item Z l r′ p)

      middle : vertical V.end ≡ across S.first
      middle = ap (λ q → (X , F) , (id X , b) , (f , (λ _ x → x)) ,
        pair (left X Y f) q) (align e law) ∙
        ap toSpan (unique iso a (b , e ∙ law) item)
        where
        open Lift X (id X) f (left X Y f)
        b = along X A F a
        e = ap (λ h → h (act′ b)) (carrier (left X Y f))
        law = byLeft X Y f A B F a (λ _ x → x)
        align : {T : Set} {x y z : T} (p : x ≡ y) (q : y ≡ z) →
                q ∙ refl ≡ sym p ∙ p ∙ q
        align refl refl = refl

      second : Σ (Boundary d Y → Universe) (λ F → Cell d Y Y (id Y) F B)
      second = B , unit Y B

      shifted : Σ (Boundary d Y → Universe) (λ F → Cell d Y Y (id Y) F B)
      shifted = (λ t → B (act d Y Y (id Y) t)) , (λ _ x → x)

      unitPathOver : shifted ≡ second
      unitPathOver = ap (λ h → (λ t → fst (h t)) , (λ t → snd (h t)))
        (ext λ t → byId (runId Y t))
        where
        byId : ∀ {x y} (p : x ≡ y) →
          _≡_ {A = Σ Universe (λ F → Dom F → Dom (B x))}
            (B x , (λ a → a)) (B y , subst (fam B) (sym p))
        byId refl = refl

      last : across S.last ≡ T.last
      last = done shifted unitPathOver (fst (snd (across S.last)))
        (snd (snd (snd (across S.last))))
        where
        done : ∀ w → w ≡ second → (l : NextHom d (X , A) (Y , fst w)) →
          (p : Diagram.mul upper (X , A) (Y , fst w) (Y , B) l (id Y , snd w) ≡ (f , a)) →
          _≡_ {A = T.Span} ((Y , fst w) , l , (id Y , snd w) , p) T.last
        done .second refl l p = T.finish l _ p refl

    moves : Endpoint → Moves (lower alg ids u) → Moves upper
    moves ep m (X , A) (Y , B) (f , a) R x obs =
      sym (ap obs first) ∙ V.move ep x (λ v → obs (vertical v)) ∙ ap obs middle ∙
      m X Y f R x (λ v → obs (across v)) ∙ ap obs last
      where open Motion X Y f A B a
```

## Presenting a point by a discrete prefix

A probe for a discrete prefix `R` describes maps from `R` into a merge `merge d X A`. First map a discrete prefix `W` to `X`, then give labels in `A` at a set of requested positions. The extension step uses the fact that `W` and the positions are fixed before the target varies. They are allowed to depend on `R`.

```agda
module Probes where
  open Raw
  open Maps
  open Identities using (Identity; Test)
  open Spans

  open Sets using (Good)
  open Good

  module _ {d : State} (s : Good d) where
    record Point (X : Pre d) (x : Boundary d X) : Set₁ where
      constructor point
      field
        obj : Pre d
        good : ok s obj
        arrow : Hom d obj X
        elem : Boundary d obj
        fits : act d obj X arrow elem ≡ x

    Points : Set₁
    Points = ∀ X x → Point X x

    record Probe (alg : Algebra d) (R : Pre d) : Set₁ where
      open Algebra alg
      field
        W : Pre d
        small : ok s W
        l : Hom d R W
        I : Set
        disc : isSet I
        pos : I → Boundary d W

      Values : ∀ X → Hom d W X → (Boundary d X → Universe) → Set
      Values X g A = (i : I) → Dom (A (act d W X g (pos i)))

      field
        make : ∀ X A g → Values X g A → Hom d R (merge d X A)
        onto : ∀ X A h → Σ (Hom d W X) λ g → Σ (Values X g A) λ v → make X A g v ≡ h
        face : ∀ X A g v → mul R W X l g ≡ mul R (merge d X A) X (make X A g v) (proj d X A)

        fill : (B : Boundary d W → Universe) → (∀ i → Dom (B (pos i))) →
          Hom d R (merge d W B)
        low : ∀ B b → mul R (merge d W B) W (fill B b) (proj d W B) ≡ l
        high : ∀ B b X A g (a : Cell d W X g B A) →
          mul R (merge d W B) (merge d X A) (fill B b) (lift d W X g B A a) ≡
            make X A g (λ i → a (pos i) (b i))

    Probes : Algebra d → Set₁
    Probes alg = ∀ R → ok s R → Probe alg R

  seedPoints : Points Sets.start
  seedPoints X x = point `⊤ isSet⊤ (λ _ → x) C.tt refl

  seedProbes : Probes Sets.start initialAlgebra
  Probe.W (seedProbes R r) = R
  Probe.small (seedProbes R r) = r
  Probe.l (seedProbes R r) t = t
  Probe.I (seedProbes R r) = Dom R
  Probe.disc (seedProbes R r) = r
  Probe.pos (seedProbes R r) t = t
  Probe.make (seedProbes R r) X A g v t = g t , v t
  Probe.onto (seedProbes R r) X A h = (λ t → fst (h t)) , (λ t → snd (h t)) , refl
  Probe.face (seedProbes R r) X A g v = refl
  Probe.fill (seedProbes R r) B b t = t , b t
  Probe.low (seedProbes R r) B b = refl
  Probe.high (seedProbes R r) B b X A g a = refl
```

### Two uses of the same transfer

For an ordinary point the action and projection are the boundary action and the identity. For a merged point they are the action on the underlying prefix and projection from the merge. A probe lifts a presentation of the merged point to a map of extended prefixes.

```agda
  module Present {d : State} (s : Good d)
                 (alg : Algebra d) (ids : Identity d) (u : Units alg ids)
                 (move : Moves (lower alg ids u)) (points : Points s) where
    open Identity ids
    open Algebra alg

    base : Action (lower alg ids u)
    Action.B base = Boundary d
    Action.run base = act d
    Action.ident base = runId
    Action.mult base = run

    direct : Projection base
    Projection.Z direct = Boundary d
    Projection.sub direct _ t = t
    Projection.lift direct = act d
    Projection.natural direct _ _ _ _ = refl

    cover : Cover direct
    cover X x = record { W = obj ; simple = setBoundary s obj good
                       ; map = arrow ; elem = elem ; fits = fits }
      where open Point (points X x)

    bare : Bare d
    bare = Solve.Point.single move base direct cover

    module E = Extend alg ids u bare

    view : Action E.upper
    Action.B view (X , A) = Boundary d X
    Action.run view (X , A) (Y , B) (f , a) = act d X Y f
    Action.ident view (X , A) = runId X
    Action.mult view (X , A) (Y , B) (Z , C) (f , a) (g , b) = run X Y Z f g

    merged : Projection view
    Projection.Z merged (X , A) = Boundary d (merge d X A)
    Projection.sub merged (X , A) = restr d X A
    Projection.lift merged (X , A) (Y , B) (f , a) =
      act d (merge d X A) (merge d Y B) (lift d X Y f A B a)
    Projection.natural merged (X , A) (Y , B) (f , a) = canonical X Y f A B a

    module _ (probes : Probes s alg) where
      mergedCover : Cover merged
      mergedCover (X , A) z = build (points (merge d X A) z)
        where
        build : Point s (merge d X A) z → Hit merged (X , A) z
        build (point R good h t p) = present (onto X A h)
          where
          open Probe (probes R good)
          present : (Σ (Hom d W X) λ g → Σ (Values X g A) λ v → make X A g v ≡ h) →
                    Hit merged (X , A) z
          present (g , v , q) = record
            { W = W , B ; simple = setBoundary s W small ; map = g , a
            ; elem = act d R (merge d W B) k t
            ; fits = sym (run R (merge d W B) (merge d X A) k (lift d W X g B A a) t) ∙
                     ap (λ f → act d R (merge d X A) f t) (high B b X A g a ∙ q) ∙ p }
            where
            B = λ (x : Boundary d W) → A (act d W X g x)
            b = v
            k = fill B b
            a : Cell d W X g B A
            a _ x = x

      test : Endpoint → Test d
      test ep k X Y Z f g A B C a b t =
        Solve.Point.double (E.moves ep move) view merged mergedCover
          (λ U V W l r t → k (fst U) (fst V) (fst W) (fst l) (fst r)
            (snd U) (snd V) (snd W) (snd l) (snd r) t)
          (X , A) (Y , B) (Z , C) (f , a) (g , b) t
```

## Requests for additional labels

A probe lists positions in the boundary of its discrete prefix. Include a second list of positions, one for each extra label that a particular calculation needs. The fibre of the combined list over a position is a set. It gives distinct names even to labels at coincident positions.

```agda
module Growth where
  open Raw
  open Maps
  open Identities using (Identity; Test; rigid)
  open Spans
  open Probes
  open import Bonak.Lib.Prelude using (_⊎_; inl; inr)
  open import Bonak.Lib.Truncation using (isSet⊎)
  open Sets using (Good)
  open Good

  module Grow {d : State} (s : Good d)
      (alg : Algebra d) (ids : Identity d) (u : Units alg ids)
      (move : Moves (lower alg ids u)) (points : Points s)
      (probes : Probes s alg) (ep : Endpoint) where
    open Algebra alg
    module P₀ = Present s alg ids u move points
    test = P₀.test probes ep
    open Step alg (rigid ids test) using (result; d′; mapEq)
    s′ = Sets.advance s canonical

    module Extra (R : Pre d) (good : ok s R) (S : Set)
                 (simple : isSet S) (t : S → Boundary d R) where
      open P₀ using (module E; view)
      open Probe (probes R good) public
      module N = Advance d canonical

      mid = act d R W l

      Tag = I ⊎ S

      loc : Tag → Boundary d W
      loc (inl i) = pos i
      loc (inr i) = mid (t i)

      At : Boundary d W → Set
      At x = Σ Tag λ j → loc j ≡ x
      discrete : ∀ x → isSet (At x)
      discrete x = isSetΣ
        (isSet⊎ disc simple)
        (λ i → isProp→isSet (setId (setBoundary s W small)))
      B : Boundary d W → Universe
      B x = `Set (At x) (discrete x)

      prior : ∀ i → Dom (B (pos i))
      prior i = (inl i) , refl
      extra : ∀ i → Dom (B (mid (t i)))
      extra i = (inr i) , refl

      k = fill B prior
      core = act d R (merge d W B) k
      down : ∀ x → restr d W B (core x) ≡ mid x
      down x = sym (run R (merge d W B) W k (proj d W B) x) ∙
               ap (λ f → act d R W f x) (low B prior)

      name : ∀ i → Dom (B (restr d W B (core (t i))))
      name i = subst (fam B) (sym (down (t i))) (extra i)

      module For (X : Pre d) (A : Boundary d X → Universe)
        (g : Hom d W X) (v : Values X g A) where
        h = make X A g v
        old = act d R (merge d X A) h
        via : ∀ x → act d W X g (mid x) ≡ restr d X A (old x)
        via x = sym (run R W X l g x) ∙ ap (λ f → act d R X f x) (face X A g v) ∙
                run R (merge d X A) X h (proj d X A) x

        assign : ((i : S) → Dom (A (restr d X A (old (t i))))) → Cell d W X g B A
        assign b ._ ((inl i) , refl) = v i
        assign b ._ ((inr i) , refl) = subst (fam A) (sym (via (t i))) (b i)

      module Apply (X : Pre d) (A : Boundary d X → Universe) (g : Hom d W X)
        (a : Cell d W X g B A) where
        open For X A g (λ i → a (pos i) (prior i)) public
        lifted = lift d W X g B A a
        upPath : ∀ x → act d (merge d W B) (merge d X A) lifted (core x) ≡ old x
        upPath x = sym (run R (merge d W B) (merge d X A) k lifted x) ∙
          ap (λ f → act d R (merge d X A) f x) (high B prior X A g a)

        value : ∀ i → Dom (A (restr d X A (old (t i))))
        value i = subst (fam A) (via (t i)) (a (mid (t i)) (extra i))

        direct : ∀ x → act d W X g (restr d W B (core x)) ≡ restr d X A (old x)
        direct x = canonical W X g B A a (core x) ∙ ap (restr d X A) (upPath x)

        around : ∀ x → act d W X g (restr d W B (core x)) ≡ restr d X A (old x)
        around x = ap (act d W X g) (down x) ∙ via x

        loop : ∀ x → let v = act d W X g (restr d W B (core x)) in v ≡ v
        loop x = direct x ∙ sym (around x)
```

### Compatibility of the two transports

A label can travel through the lifted map first or through the projection first. Their difference is a loop with a fixed discrete source and a variable target. This is the point where the factorization theorem supplies coherence for the next probe.

```agda
      private
        align : {U V Z : Set} (T : U → Set) (A : V → Set) (g : U → V)
          (a : ∀ t → T t → A (g t)) (r : Z → V) {x y : U} {i j : Z}
          (l : x ≡ y) (p : i ≡ j) (q : g x ≡ r i) (v : g y ≡ r j) →
          q ∙ ap r p ≡ ap g l ∙ v → (b : T y) →
          Over (λ z → A (r z)) p (subst A q (a x (subst T (sym l) b)))
            (subst A v (a y b))
        align T A g a r refl refl q v h b = ap (λ p → subst A p (a _ b)) (sym (unit q) ∙ h)
          where
          unit : {x y : _} (p : x ≡ y) → p ∙ refl ≡ p
          unit refl = refl

      module Coherence (X : Pre d) (A : Boundary d X → Universe) (g : Hom d W X)
                       (a : Cell d W X g B A) where
        open Apply X A g a public
        agrees : ∀ x → direct x ≡ around x
        agrees x = cancel (direct x) (around x)
          (Solve.variableTarget (E.moves ep move) view (W , B) (setBoundary s W small)
            (restr d W B (core x))
            (λ Y f → Apply.loop (fst Y) (snd Y) (fst f) (snd f) x)
            (X , A) (g , a))

        position : (i : S) → NextBoundary d (W , B)
        position i = core (t i) , name i

        image : (i : S) → NextBoundary d (X , A)
        image i = old (t i) , value i

        labelPath : ∀ i → Over (λ z → Dom (A (restr d X A z))) (upPath (t i))
          (N.cell W X B A g a (core (t i)) (name i)) (value i)
        labelPath i = align (fam B) (fam A) (act d W X g) a (restr d X A)
          (down (t i)) (upPath (t i))
          (canonical W X g B A a (core (t i))) (via (t i)) (agrees (t i)) (extra i)

        imagePath : ∀ i → N.action (W , B) (X , A) (g , a) (position i) ≡ image i
        imagePath i = pair (upPath (t i)) (labelPath i)
```

## Extending a probe

A map from an extended discrete prefix into a merge contains an old map and a pair of labels at each new position. Add the first labels to the old list of requests. The second labels become the requests of the new probe. The same operation with one extra position gives the cover of a boundary point. The compatibility of the transports is what makes this construction work when the target has higher paths.

```agda
    private
      cancelTr : {U : Set} (A : U → Set) {x y : U} (p : x ≡ y) (a : A y) →
                 subst A p (subst A (sym p) a) ≡ a
      cancelTr A refl a = refl

      shifted : {U : Set} (A : U → Set) {i j k : U} (p : i ≡ j) (q : i ≡ k)
                {x : A j} {y : A k} → Over A (sym p ∙ q) x y →
                Over A q (subst A (sym p) x) y
      shifted A refl q h = h

      align : {U : Set} (A : U → Set) {i j k l : U} (p : i ≡ j) (q : k ≡ l)
              (e : i ≡ k) (x : A j) →
              Over A e (subst A (sym p) x) (subst A (sym q) (subst A (sym p ∙ e ∙ q) x))
      align A refl refl refl x = refl

      back : {U : Set} (A : U → Set) {i j k : U} (p : i ≡ j) (e : i ≡ k) (x : A k) →
             Over A e (subst A (sym p) (subst A (sym (sym p ∙ e)) x)) x
      back A refl refl x = refl

      pairOver : {U : Set} (A : U → Set) (J : Σ U A → Set)
        {i j : U} {v : A i} {w : A j} (p : i ≡ j) (q : Over A p v w)
        (x : J (i , v)) →
        Over (λ t → Σ (A t) λ a → J (t , a)) p
          (v , x) (w , subst J (pair p q) x)
      pairOver A J refl refl x = refl

    module AtPoint (X : Pre d) (A : Boundary d X → Universe) (z : Boundary d (merge d X A))
                   (v : Dom (A (restr d X A z))) where
      show : Point s (merge d X A) z → Point s′ (X , A) (z , v)
      show (point R good h t p) = present (onto X A h)
        where
        open Extra R good C.⊤ isSet⊤ (λ _ → t)

        present : (Σ (Hom d W X) λ g → Σ (Values X g A) λ w → make X A g w ≡ h) →
                  Point s′ (X , A) (z , v)
        present (g , w , q) = point (W , B) (small , discrete) (g , a)
          (core t , name C.tt) (E.imagePath C.tt ∙ pair fit okLabel)
          where
          module D₀ = For X A g w
          fit = ap (λ f → act d R (merge d X A) f t) q ∙ p
          T : Boundary d (merge d X A) → Set
          T y = Dom (A (restr d X A y))
          want = subst T (sym fit) v
          a = D₀.assign (λ _ → want)
          module E = Coherence X A g a

          okLabel : Over T fit (E.value C.tt) v
          okLabel = ap (subst T fit) (cancelTr (fam A) (D₀.via t) want) ∙ cancelTr T fit v

    nextPoints : Points s′
    nextPoints (X , A) (z , v) = AtPoint.show X A z v (points (merge d X A) z)

    module ExtendProbe (R : Pre d) (K : Boundary d R → Universe) (good : ok s R)
                       (simple : ∀ t → isSet (Dom (K t))) where
      S = Σ (Boundary d R) (fam K)
      setS = isSetΣ (setBoundary s R good) simple
      open Extra R good S setS fst

      loc′ : S → NextBoundary d (W , B)
      loc′ i = core (fst i) , name i

      label : Cell d R W l K B
      label t v = extra (t , v)

      module Target (X : Pre d) (A : Boundary d X → Universe)
        (J : NextBoundary d (X , A) → Universe) where
        T : Boundary d (merge d X A) → Set
        T y = Dom (A (restr d X A y))
        Family : Boundary d (merge d X A) → Universe
        Family y = `Σ (A (restr d X A y)) (λ v → J (y , v))

        module With (g : Hom d W X) (a : Cell d W X g B A) where
          open Coherence X A g a public
          New : Set
          New = (i : S) → Dom (J (N.action (W , B) (X , A) (g , a) (loc′ i)))

          out : New → Cell d R (merge d X A) h K Family
          out v t x = value (t , x) , subst (fam J) (imagePath (t , x)) (v (t , x))

          facePath : ∀ v →
            Composition.mul (Algebra.comp result) (R , K) (W , B) (X , A)
              (l , label) (g , a) ≡
            Composition.mul (Algebra.comp result) (R , K) (merge d′ (X , A) J) (X , A)
              (h , out v) (proj d′ (X , A) J)
          facePath v =
            mapEq R X K A (face X A g (λ i → a (pos i) (prior i))) λ t x →
              align (fam A) (run R W X l g t) (run R (merge d X A) X h (proj d X A) t)
                (ap (λ f → act d R X f t) (face X A g (λ i → a (pos i) (prior i))))
                (a (mid t) (extra (t , x)))

        Data : Hom d R (merge d X A) → Set
        Data h = Cell d R (merge d X A) h K Family

        Image : Hom d′ (R , K) (merge d′ (X , A) J) → Set
        Image m = Σ (Hom d′ (W , B) (X , A)) λ f →
          Σ (With.New (fst f) (snd f)) λ v →
          (With.h (fst f) (snd f) , With.out (fst f) (snd f) v) ≡ m

        cover : ∀ h → (Σ (Hom d W X) λ g → Σ (Values X g A) λ w → make X A g w ≡ h) →
                (b : Data h) → Image (h , b)
        cover ._ (g , w , refl) b = (g , a) , v , ap (λ t → E.h , t) eq
          where
          module D₀ = For X A g w
          want : (i : S) → T (D₀.old (fst i))
          want i = fst (b (fst i) (snd i))
          a = D₀.assign want
          module E = With g a
          correct : ∀ i → E.value i ≡ want i
          correct i = cancelTr (fam A) (D₀.via (fst i)) (want i)
          path : ∀ i → E.image i ≡ (D₀.old (fst i) , want i)
          path i = ap (λ x → D₀.old (fst i) , x) (correct i)
          v : E.New
          v i = subst (fam J) (sym (E.imagePath i))
            (subst (fam J) (sym (path i)) (snd (b (fst i) (snd i))))

          adjust : ∀ {y} {x x′ : T y} (p : x ≡ x′) (j : Dom (J (y , x′))) →
            _≡_ {A = Dom (Family y)}
              (x , subst (fam J) (sym (ap (λ v → y , v) p)) j) (x′ , j)
          adjust refl j = refl

          eq : E.out v ≡ b
          eq = ext λ t → ext λ x →
            ap (λ j → E.value (t , x) , j) (cancelTr (fam J) (E.imagePath (t , x))
              (subst (fam J) (sym (path (t , x))) (snd (b t x)))) ∙
            adjust (correct (t , x)) (snd (b t x))

      resultProbe : Probe s′ result (R , K)
      Probe.W resultProbe = W , B
      Probe.small resultProbe = small , discrete
      Probe.l resultProbe = l , label
      Probe.I resultProbe = S
      Probe.disc resultProbe = setS
      Probe.pos resultProbe = loc′
      Probe.make resultProbe (X , A) J (g , a) v =
        E.h , E.out v where module E = Target.With X A J g a
      Probe.onto resultProbe (X , A) J (h , b) = Target.cover X A J h (onto X A h) b
      Probe.face resultProbe (X , A) J (g , a) = Target.With.facePath X A J g a
      Probe.fill resultProbe L c = k , λ t x → name (t , x) , c (t , x)
      Probe.low resultProbe L c = mapEq R W K B (low B prior) λ t x →
        back (fam B) (run R (merge d W B) W k (proj d W B) t)
          (ap (λ f → act d R W f t) (low B prior)) (extra (t , x))
      Probe.high resultProbe L c (X , A) J (g , a) b =
        mapEq R (merge d X A) K T.Family (high B prior X A g a) λ t x →
          shifted (fam T.Family) (run R (merge d W B) (merge d X A) k E.lifted t)
            (ap (λ f → act d R (merge d X A) f t) (high B prior X A g a))
            (pairOver T.T (fam J) (E.upPath t) (E.labelPath (t , x))
              (b (loc′ (t , x)) (c (t , x))))
        where
        module T = Target X A J
        module E = T.With g a

    nextProbes : Probes s′ result
    nextProbes (R , K) (good , simple) = ExtendProbe.resultProbe R K good simple
```

## Finite traces of squares

A trace records the choices made while advancing the state, independently of any colour type or labels. The assertion `Uniform` quantifies over every trace of each length.

```agda
open Raw

Trace : ℕ → State → Set₁
Trace zero d = C.Unit*
Trace (suc n) d = Σ (NaturalitySquare d) λ c → Trace n (next d c)

end : ∀ n d → Trace n d → State
end zero d _ = d
end (suc n) d (c , t) = end n (next d c) t

Uniform : Set₁
Uniform = (n : ℕ) (t : Trace n initial) → L.isContr (NaturalitySquare (end n initial t))
```

## Contractibility after every finite history

The [factorization argument](/Bonak/Parametricity/Proofs/Factorization.lagda.md) supplies the coherence for extending composition and the identity laws. The same loop calculation proves uniqueness of the canonical square. Transport the resulting structure to each possible choice with `advance`.

```agda
open Maps
open Identities
open Spans
open Probes
open Growth using (module Grow)

record Support (d : State) : Set₂ where
  field
    shape : Sets.Good d
    alg : Algebra d
    ids : Identity d
    units : Units alg ids
    move : Moves (lower alg ids units)
    points : Points shape
    probes : Probes shape alg

begin : Endpoint → Support initial
Support.shape (begin ep) = Sets.start
Support.alg (begin ep) = initialAlgebra
Support.ids (begin ep) = start
Units.left (Support.units (begin ep)) X Y f = refl
Units.right (Support.units (begin ep)) X Y f = refl
Support.move (begin ep) = baseMoves ep
Support.points (begin ep) = seedPoints
Support.probes (begin ep) = seedProbes

module Induction (ep : Endpoint) where
  module _ {d : State} (w : Support d) where
    open Support w
    private
      module P₀ = Present shape alg ids units move points
      module G = Grow shape alg ids units move points probes ep
      module S = Step alg (rigid ids G.test)
      module N = Next alg ids G.test
      module E = P₀.E
      c = Algebra.canonical alg

    contract : (k : NaturalitySquare d) → c ≡ k
    contract = contracts alg (rigid ids G.test)

    step : Support (next d c)
    Support.shape step = G.s′
    Support.alg step = S.result
    Support.ids step = N.advance
    Units.left (Support.units step) = Diagram.left E.upper
    Units.right (Support.units step) = Diagram.right E.upper
    Support.move step = E.moves ep move
    Support.points step = G.nextPoints
    Support.probes step = G.nextProbes

    advance : (k : NaturalitySquare d) → Support (next d k)
    advance k = subst (λ q → Support (next d q)) (contract k) step

    contraction : L.isContr (NaturalitySquare d)
    contraction = c , λ k → line (contract k)

  trace : ∀ n {d} → Support d → (t : Trace n d) → Support (end n d t)
  trace zero w t = w
  trace (suc n) w (k , t) = trace n (advance w k) t

  uniform : Uniform
  uniform n t = contraction (trace n (begin ep) t)

uniform : Law.Leibniz → Uniform
uniform l = Induction.uniform (Law.endpoint (Law.preimage l))
```

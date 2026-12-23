# Presentations and word diagrams

Restricting a diagram to the generating cofaces gives a presentation. Restriction is inverse to the [action of words](/Bonak/Truncations/Presheaf/Gpd/WordAction.lagda.md). A diagram agrees with the action of its restriction because both lift to the cover by traces, and a presentation agrees with the restriction of its action by a computation on cofaces.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Gpd.Roundtrip (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Path using (Square; congFunct)
open import Bonak.Lib.Truncation using (isSet; isGroupoidDom; isProp→PathP)
open import Bonak.Lib.Equiv using (Iso)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.Coherence.Hexagon using (Hexagon; isGroupoid→isPropHexagon)
open import Bonak.Truncations.Presheaf.Shape
open Words A
open import Bonak.Truncations.Presheaf.Gpd.Paths
open import Bonak.Truncations.Presheaf.Gpd.Presentation A
  using (Presentation; level; X; face; swap; hex)
open import Bonak.Truncations.Presheaf.Gpd.Diagram A
open import Bonak.Truncations.Presheaf.Gpd.WordAction A
```

## Restricting a diagram to generators

The exchange path for two generating cofaces compares the two composites through their words. The path lifts in every cover because composition comparisons lift, and restriction acts on paths between words.

```agda
suspend : Diagram → Diagram
suspend D .obj n = obj D (n +1)
suspend D .res w = res D (keep w)
suspend D .idPath n = idPath D (n +1)
suspend D .cmp f g = cmp D (keep f) (keep g)
suspend D .leftLaw f = leftLaw D (keep f)
suspend D .rightLaw f = rightLaw D (keep f)
suspend D .assocLaw f g h = assocLaw D (keep f) (keep g) (keep h)

raise : {D : Diagram} → Cover D → Cover (suspend D)
raise L .Above {n} = Above L {n +1}
raise L .pull w = pull L (keep w)
raise L .pull-id {n} = pull-id L {n +1}
raise L .pull-seq f g = pull-seq L (keep f) (keep g)

module _ (D : Diagram) where
  gen : ∀ n q → .(q ≤ n) → A → El D (n +1) → El D n
  gen n q h a = res D (δ n q h a)

  crossing : ∀ n q .(h : q ≤ n) r .(j : r ≤ q) a b x →
    gen n q h a (gen (n +1) r (j ↕ ↑ h) b x)
    ≡ gen n r (j ↕ h) b (gen (n +1) (q +1) h a x)
  crossing n q h r j a b x =
    sym (cmp D (δ n q h a) (δ (n +1) r (j ↕ ↑ h) b) x)
    · along D (exchange n q h r j a b) x
    · cmp D (δ n r (j ↕ h) b) (δ (n +1) (q +1) h a) x

  module Over (L : Cover D) where
    gen′ : ∀ n q .(h : q ≤ n) a {x} → Above L x → Above L (gen n q h a x)
    gen′ n q h a = pull L (δ n q h a)

    cross′ : ∀ n q .(h : q ≤ n) r .(j : r ≤ q) a b {x} (u : Above L x) →
      PathP (λ i → Above L (crossing n q h r j a b x i))
        (gen′ n q h a (gen′ (n +1) r (j ↕ ↑ h) b u))
        (gen′ n r (j ↕ h) b (gen′ (n +1) (q +1) h a u))
    cross′ n q h r j a b u =
      composeOver (Above L) (λ i → pull-seq L (δ n q h a) (δ (n +1) r (j ↕ ↑ h) b) u (~ i))
        (composeOver (Above L) (λ i → pull L (exchange n q h r j a b i) u)
          (pull-seq L (δ n r (j ↕ h) b) (δ (n +1) (q +1) h a) u))
```

In the cover of traces, each route around the hexagon connects the same pair of traces, so their underlying paths agree. Factoring out an initial retained position lets the restriction commute definitionally with shifting all the face indices.

```agda
restrict : isSet A → Diagram → Presentation
restrict s D .level = obj D
restrict s D .face = gen D
restrict s D .swap = crossing D
restrict s D .hex n q h r j zero t a b c x =
  fillHex {Q = gen D n q h a} {R = gen D n r (j ↕ h) b} {S = gen D n 0 tt c}
    (unique _ _
      (composeOver Trace
        (λ i → gen′ n q h a (cross′ (n +1) r (j ↕ ↑ h) 0 tt b c start i))
        (composeOver Trace
          (cross′ n q h 0 tt a c (gen′ (n +2) (r +1) (j ↕ ↑ h) b start))
          (λ i → gen′ n 0 tt c (cross′ (n +1) (q +1) h (r +1) j a b start i))))
      (composeOver Trace
        (cross′ n q h r j a b (gen′ (n +2) 0 tt c start))
        (composeOver Trace
          (λ i → gen′ n r (j ↕ h) b (cross′ (n +1) (q +1) h 0 tt a c start i))
          (cross′ n r (j ↕ h) 0 tt b c (gen′ (n +2) (q +2) h a start)))))
  where
  open Origin s D x
  open Over D remember
restrict s D .hex n q h zero j (suc t) ()
restrict s D .hex n zero h (suc r) ()
restrict s D .hex zero (suc q) ()
restrict s D .hex (suc n) (suc q) h (suc r) j (suc u) t a b c x =
  hex (restrict s (suspend D)) n q h r j u t a b c x
```

## Lifting the word action

The action reconstructed from the generators lifts in every cover of the diagram. A lift of a map between presentations consists of an action on the fibers and paths over its generating edges. The induction for `move` then supplies paths over all words.

```agda
module Lifting (s : isSet A) where
  private variable
    n m p : ℕ
    D E : Diagram
    L : Cover D
    K : Cover E

  R = restrict s

  act′ : (L : Cover D) (w : Word n m) {x : El D m} → Above L x → Above L (act (R D) w x)
  act′ {D} {m = suc m} L (skip a w) u = act′ L w (Over.gen′ D L m 0 tt a u)
  act′ {n = suc n} {zero} L ()
  act′ {n = zero} {zero} L nil u = u
  act′ {n = zero} {suc m} L (keep ())
  act′ {n = suc n} {suc m} L (keep w) u = act′ (raise L) w u

  record OverMap (L : Cover D) (K : Cover E) (T : Map (R D) (R E)) : Set where
    field
      at′ : ∀ n {x} → Above L x → Above K (at T n x)
      edge′ : ∀ n q .(h : q ≤ n) a {x} (u : Above L x) →
        PathP (λ i → Above K (edge T n q h a x i))
          (Over.gen′ E K n q h a (at′ (n +1) u))
          (at′ n (Over.gen′ D L n q h a u))
  open OverMap

  up′ : {T : Map (R D) (R E)} → OverMap L K T → OverMap (raise L) (raise K) (up T)
  up′ S .at′ n = S .at′ (n +1)
  up′ S .edge′ n q = S .edge′ (n +1) (q +1)

  first′ : (L : Cover D) (a : A) → OverMap (raise L) L (first (R D) a)
  first′ {D} L a .at′ n = Over.gen′ D L n 0 tt a
  first′ {D} L a .edge′ n q h b = Over.cross′ D L n q h 0 tt b a

  move′ : {T : Map (R D) (R E)} (S : OverMap L K T)
          (w : Word n m) {x : El D m} (u : Above L x) →
    PathP (λ i → Above K (move T w x i))
      (act′ K w (S .at′ m u)) (S .at′ n (act′ L w u))
  move′ {D = D} {L = L} {K = K} {m = suc m} S (skip a w) u =
    composeOver (Above K)
      (λ i → act′ K w (S .edge′ m 0 tt a u i))
      (move′ S w (Over.gen′ D L m 0 tt a u))
  move′ {n = suc n} {m = zero} S ()
  move′ {n = zero} {m = zero} S nil u = refl
  move′ {n = zero} {m = suc m} S (keep ())
  move′ {n = suc n} {m = suc m} S (keep w) u = move′ (up′ S) w u
```

The reconstructed unit and compositor lift by the same recursion as the original paths.

```agda
  unit′ : (L : Cover D) (n : ℕ) {x : El D n} (u : Above L x)
        → PathP (λ i → Above L (unit (R D) n x i)) (act′ L (identity n) u) u
  unit′ L zero u = refl
  unit′ L (suc n) u = unit′ (raise L) n u

  seq′ : (L : Cover D) (f : Word n m) (g : Word m p) {x : El D p} (u : Above L x)
       → PathP (λ i → Above L (seq (R D) f g x i))
           (act′ L (f then g) u) (act′ L f (act′ L g u))
  seq′ {D} {p = suc p} L f (skip a g) u = seq′ L f g (Over.gen′ D L p 0 tt a u)
  seq′ {m = zero} {suc p} L f (keep ())
  seq′ {D} {m = suc m} {suc p} L (skip a f) (keep g) u =
    composeOver (Above L) (seq′ L f g (Over.gen′ D L p 0 tt a u))
      (λ i → act′ L f (move′ (first′ L a) g u i))
  seq′ {n = zero} {suc m} {suc p} L (keep ()) (keep g)
  seq′ {n = suc n} {suc m} {suc p} L (keep f) (keep g) u = seq′ (raise L) f g u
  seq′ {n = suc n} {zero} {zero} L () nil
  seq′ {n = zero} {zero} {zero} L nil nil u = refl
  seq′ {m = suc m} {zero} L f ()
```

Every word acts as its interpretation in the generating faces. In the case of `skip` we first factor the word as the composite of its tail and a generating coface, then use the comparison of the diagram. This path also lifts in any cover.

```agda
  normalize : (D : Diagram) (f : Word n m) (x : El D m) → res D f x ≡ act (R D) f x
  normalize {m = suc m} D (skip a f) x =
    (λ i → res D (skip a (right f (~ i))) x)
    · cmp D f (δ m 0 tt a) x · normalize D f (gen D m 0 tt a x)
  normalize {zero} {suc m} D (keep ())
  normalize {suc n} {suc m} D (keep f) x = normalize (suspend D) f x
  normalize {zero} {zero} D nil x = idPath D 0 x
  normalize {suc n} {zero} D ()

  normalize′ : (L : Cover D) (f : Word n m) {x : El D m} (u : Above L x)
             → PathP (λ i → Above L (normalize D f x i)) (pull L f u) (act′ L f u)
  normalize′ {D} {m = suc m} L (skip a f) u =
    composeOver (Above L) (λ i → pull L (skip a (right f (~ i))) u)
      (composeOver (Above L) (pull-seq L f (δ m 0 tt a) u)
        (normalize′ L f (Over.gen′ D L m 0 tt a u)))
  normalize′ {n = zero} {suc m} L (keep ())
  normalize′ {n = suc n} {suc m} L (keep f) u = normalize′ (raise L) f u
  normalize′ {n = zero} {zero} L nil u = pull-id L u
  normalize′ {n = suc n} {zero} L ()
```

Both routes in each comparison square lift between the same traces. The uniqueness of their projections proves that normalization preserves the unit and compositor, including their paths.

```agda
  module _ (F : Diagram) where
    unitSquare : ∀ n (x : El F n) →
      Square (idPath F n x) (unit (R F) n x) (normalize F (identity n) x) refl
    unitSquare n x = square (unique _ _
      (composeOver Trace (normalize′ remember (identity n) start)
        (unit′ remember n start))
      (composeOver Trace (pull-id remember start) refl))
      where open Origin s F x

    seqSquare : (f : Word n m) (g : Word m p) (x : El F p) →
      Square (cmp F f g x) (seq (R F) f g x)
        (normalize F (f then g) x) (λ i → normalize F f (normalize F g x i) i)
    seqSquare f g x = square (unique _ _
      (composeOver Trace (normalize′ remember (f then g) start) (seq′ remember f g start))
      (composeOver Trace (pull-seq remember f g start)
        (λ i → normalize′ remember f (normalize′ remember g start i) i)))
      where open Origin s F x

    recover : F ≡ extend (R F)
    recover = diagramPath {D = F} {E = extend (R F)} refl
      (λ i f x → normalize F f x i)
      (λ i n x → unitSquare n x i)
      (λ i f g x → seqSquare f g x i)
```

## Recovering the exchange paths

Interpreting a single coface gives the original face up to the unit path. The unit is natural with respect to the generating edges of a map. Applying this to a zeroth face relates the compositor of two cofaces to the original exchange path.

```agda
onFace : (P : Presentation) → ∀ n q .(h : q ≤ n) a x →
  gen (extend P) n q h a x ≡ face P n q h a x
onFace P n zero h a x = unit P n (face P n 0 tt a x)
onFace P zero (suc q) ()
onFace P (suc n) (suc q) h a x = onFace (shift P) n q h a x

move-gen : {P Q : Presentation} (T : Map P Q) → ∀ n q .(h : q ≤ n) a x →
  move T (δ n q h a) x · cong (at T n) (onFace P n q h a x)
  ≡ onFace Q n q h a (at T (n +1) x) · edge T n q h a x
move-gen {P} {Q} T n zero h a x =
  sym (group (cong Id e) (move T (identity n) y) _)
  ∙ cong Id e ◁ᵖ move-id T n y
  ∙ naturality {F = Id} {G = λ z → z} (unit Q n) e
  where
  Id = act Q (identity n)
  e = edge T n 0 tt a x
  y = face P n 0 tt a x
move-gen T zero (suc q) ()
move-gen T (suc n) (suc q) h a x = move-gen (up T) n q h a x

module _ (P : Presentation) where
  private
    D = extend P
    F = gen D

  outer : ∀ n q .(h : q ≤ n) a b x →
    crossing D n q h 0 tt a b x
    · unit P n (face P n 0 tt b (F (n +1) (q +1) h a x))
    ≡ cong (F n q h a) (unit P (n +1) (face P (n +1) 0 tt b x))
    · move (first P b) (δ n q h a) x
  outer n q h a b x =
    (sym p ◁ᵖ middle ▷ᵖ (q′ · cong Id w)) ▷ᵖ unit P n _
    ∙ through p v q′ u (cong Id w) (unit P n _) w
        (naturality {F = Id} {G = λ z → z} (unit P n) w)
    where
    Id = act P (identity n)
    f = δ n q h a
    y = face P (n +1) 0 tt b x
    p = seq P f (identity (n +1)) y
    v = cong (act P f) (unit P (n +1) y)
    q′ = seq P (identity n) f y
    u = unit P n (act P f y)
    w = move (first P b) f x
    middle : along D (exchange n q h 0 tt a b) x ≡ (p · v) · sym (q′ · u)
    middle =
      congFunct (λ g → act P g y) (right f) (sym (left f))
      ∙ sym (expand (along D (right f) y) (sym (along D (left f) y)))
      ∙ leftToRight
      where
      leftToRight : along D (right f) y · sym (along D (left f) y)
                  ≡ (p · v) · sym (q′ · u)
      leftToRight i = rightLaw D f y i · sym (leftLaw D f y i)

change : (P : Presentation) → ∀ n q .(h : q ≤ n) r .(j : r ≤ q) a b x →
  Square (crossing (extend P) n q h r j a b x) (swap P n q h r j a b x)
    (λ i → onFace P n q h a (onFace P (n +1) r (j ↕ ↑ h) b x i) i)
    (λ i → onFace P n r (j ↕ h) b (onFace P (n +1) (q +1) h a x i) i)
change P n q h zero j a b x = square
  (diag (λ i z → onFace P n q h a z i) (onFace P (n +1) 0 tt b x) ▷ᵖ _
  ∙ sym (group v e _)
  ∙ v ◁ᵖ sym (move-gen (first P b) n q h a x)
  ∙ group v w t
  ∙ sym (outer P n q h a b x) ▷ᵖ t
  ∙ sym (group c u t)
  ∙ c ◁ᵖ sym other)
  where
  F = gen (extend P)
  c = crossing (extend P) n q h 0 tt a b x
  v = cong (F n q h a) (onFace P (n +1) 0 tt b x)
  e = onFace P n q h a (face P (n +1) 0 tt b x)
  w = move (first P b) (δ n q h a) x
  z = onFace P (n +1) (q +1) h a x
  t = cong (face P n 0 tt b) z
  u = onFace P n 0 tt b (z i0)
  other : (λ i → onFace P n 0 tt b (z i) i) ≡ u · t
  other = diag (λ i y → onFace P n 0 tt b y i) z
    ∙ naturality {F = F n 0 tt b} {G = face P n 0 tt b} (onFace P n 0 tt b) z
change P n zero h (suc r) ()
change P zero (suc q) ()
change P (suc n) (suc q) h (suc r) j a b x = change (shift P) n q h r j a b x
```

The square `change` identifies the exchange paths over the identification of face maps. The final field lies in a proposition.

```agda
recoverFaces : (s : isSet A) (P : Presentation) → restrict s (extend P) ≡ P
recoverFaces s P i .level = level P
recoverFaces s P i .face n q h a x = onFace P n q h a x i
recoverFaces s P i .swap n q h r j a b x = change P n q h r j a b x i
recoverFaces s P i .hex n q h r j u k a b c x =
  isProp→PathP (λ t → isGroupoid→isPropHexagon
    {Q = f t n q h a} {R = f t n r (j ↕ h) b} {S = f t n u (k ↕ j ↕ h) c}
    {l = e t (n +1) r (j ↕ ↑ h) u k b c x}
    {r = e t (n +1) (q +1) h u (k ↕ ↑ j) a c x}
    {z = e t (n +1) (q +1) h (r +1) j a b x}
    {k = e t n q h r j a b (f t (n +2) u (k ↕ j ↕ ↑ ↑ h) c x)}
    {u = e t n q h u (k ↕ j) a c (f t (n +2) (r +1) (j ↕ ↑ h) b x)}
    {v = e t n r (j ↕ h) u k b c (f t (n +2) (q +2) h a x)}
    (isGroupoidDom (level P n)))
    (hex (restrict s (extend P)) n q h r j u k a b c x)
    (hex P n q h r j u k a b c x) i
  where
  f : I → ∀ n q → .(q ≤ n) → A → X P (n +1) → X P n
  f t n q h a x = onFace P n q h a x t
  e : ∀ t n q .(h : q ≤ n) r .(j : r ≤ q) a b x →
    f t n q h a (f t (n +1) r (j ↕ ↑ h) b x)
    ≡ f t n r (j ↕ h) b (f t (n +1) (q +1) h a x)
  e t n q h r j a b x = change P n q h r j a b x t

wordIso : isSet A → Iso Presentation Diagram
wordIso s .Iso.to = extend
wordIso s .Iso.back = restrict s
wordIso s .Iso.left = recoverFaces s
wordIso s .Iso.right D = sym (Lifting.recover s D)
```

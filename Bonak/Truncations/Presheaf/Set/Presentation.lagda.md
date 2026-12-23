# Presentations by face maps

The exchange law compares the two orders of deleting positions $r$ and $q+1$ for $r \le q$. After deleting $r$, position $q+1$ has index $q$.

```agda
{-# OPTIONS --no-require-unique-meta-solutions #-}

module Bonak.Truncations.Presheaf.Set.Presentation (A : Set) where

open import Bonak.Lib.Prelude
open import Bonak.Lib.Truncation using (isSet; HSet; Dom; isSetDom; isPropΠ; isProp→PathP)
open import Bonak.Lib.Equiv using (Iso)
open import Bonak.Lib.Category using (Functor; Functor≡; Presheaf)
open import Bonak.Lib.LeProp
open import Bonak.Truncations.Presheaf.Shape
open Words A
open Functor

record Presentation : Set₁ where
  field
    level : ℕ → HSet lzero

  X : ℕ → Set
  X n = Dom (level n)

  field
    face : (n q : ℕ) → .(q ≤ n) → A → X (n +1) → X n
    commute : (n q : ℕ) .(h : q ≤ n) (r : ℕ) .(k : r ≤ q) (a b : A) (x : X (n +2))
            → face n q h a (face (n +1) r (k ↕ ↑ h) b x)
            ≡ face n r (k ↕ h) b (face (n +1) (q +1) h a x)
open Presentation public

path : {P Q : Presentation} (e : ∀ n → level P n ≡ level Q n)
     → (∀ n q .(h : q ≤ n) a → PathP (λ i → Dom (e (n +1) i) → Dom (e n i))
                                      (face P n q h a) (face Q n q h a))
     → P ≡ Q
path e f i .level n = e n i
path e f i .face n q h a = f n q h a i
path {P} {Q} e f i .commute n q h r k a b =
  isProp→PathP
    (λ j → isPropΠ λ x → isSetDom (e n j)
      (f n q h a j (f (n +1) r (k ↕ ↑ h) b j x))
      (f n r (k ↕ h) b j (f (n +1) (q +1) h a j x)))
    (commute P n q h r k a b) (commute Q n q h r k a b) i
```

Keeping the first position shifts all subsequent face indices by one. A map commuting with the generating faces commutes with the action of every word. Applying this to face zero gives the only nontrivial case of composition.

```agda
shift : Presentation → Presentation
shift P .level n = level P (n +1)
shift P .face n q = face P (n +1) (q +1)
shift P .commute n q h r = commute P (n +1) (q +1) h (r +1)

private variable
  n m p : ℕ

act : (P : Presentation) → Word n m → X P m → X P n
act {m = suc m} P (skip a w) x = act P w (face P _ 0 tt a x)
act {suc n} {zero} P ()
act {zero} {zero} P nil x = x
act {zero} {suc m} P (keep ())
act {suc n} {suc m} P (keep w) x = act (shift P) w x

natural : (P Q : Presentation) (f : ∀ n → X P n → X Q n)
        → (∀ n q .(h : q ≤ n) a x → f n (face P n q h a x)
                                    ≡ face Q n q h a (f (n +1) x))
        → (w : Word n m) (x : X P m) → f n (act P w x) ≡ act Q w (f m x)
natural {suc n} {zero} P Q f t ()
natural {zero} {zero} P Q f t nil x = refl
natural {n} {suc m} P Q f t (skip a w) x =
  natural P Q f t w _ ∙ cong (act Q w) (t _ 0 tt a x)
natural {zero} {suc m} P Q f t (keep ())
natural {suc n} {suc m} P Q f t (keep w) x =
  natural (shift P) (shift Q) (λ n → f (n +1)) (λ n q → t (n +1) (q +1)) w x

act-id : (P : Presentation) (n : ℕ) (x : X P n) → act P (identity n) x ≡ x
act-id P zero x = refl
act-id P (suc n) x = act-id (shift P) n x

act-seq : (P : Presentation) (f : Word n m) (g : Word m p) (x : X P p)
        → act P (f then g) x ≡ act P f (act P g x)
act-seq {suc n} {zero} {zero} P () nil
act-seq {zero} {zero} {zero} P nil nil x = refl
act-seq {m = suc m} {p = zero} P f ()
act-seq {m = zero} {p = suc p} P f (keep ())
act-seq {zero} {suc m} {suc p} P (keep ()) (keep g)
act-seq {p = suc p} P f (skip a g) x = act-seq P f g (face P _ 0 tt a x)
act-seq {suc n} {suc m} {suc p} P (keep f) (keep g) x = act-seq (shift P) f g x
act-seq {n} {suc m} {suc p} P (skip a f) (keep g) x =
  act-seq P f g (face P _ 0 tt a x) ∙ cong (act P f)
    (sym (natural (shift P) P (λ n → face P n 0 tt a)
      (λ n q h b y → sym (commute P n q h 0 tt b a y)) g x))

act-δ : (P : Presentation) (n q : ℕ) .(h : q ≤ n) (a : A) (x : X P (n +1))
      → act P (δ n q h a) x ≡ face P n q h a x
act-δ P n zero h a x = act-id P n _
act-δ P zero (suc q) ()
act-δ P (suc n) (suc q) h a x = act-δ (shift P) n q h a x

module _ (s : isSet A) where
  PSh = Presheaf (νSemiShape A s) lzero

  extend : Presentation → PSh
  extend P .F-ob = level P
  extend P .F-hom = act P
  extend P .F-id = funExtP (act-id P _)
  extend P .F-seq g f = funExtP (act-seq P f g)

  present : PSh → Presentation
  present F .level = F .F-ob
  present F .face n q h a = F .F-hom (δ n q h a)
  present F .commute n q h r k a b x i =
    (sym (F .F-seq (δ (n +1) r (k ↕ ↑ h) b) (δ n q h a))
     ∙ cong (F .F-hom) (exchange n q h r k a b)
     ∙ F .F-seq (δ (n +1) (q +1) h a) (δ n r (k ↕ h) b)) i x

  shiftPSh : PSh → PSh
  shiftPSh F .F-ob n = F .F-ob (n +1)
  shiftPSh F .F-hom w = F .F-hom (keep w)
  shiftPSh F .F-id = F .F-id
  shiftPSh F .F-seq g f = F .F-seq (keep g) (keep f)

  recover : (F : PSh) (w : Word n m) → act (present F) w ≡ F .F-hom w
  recover {suc n} {zero} F ()
  recover {zero} {zero} F nil = sym (F .F-id)
  recover {zero} {suc m} F (keep ())
  recover {suc n} {suc m} F (keep w) = recover (shiftPSh F) w
  recover {n} {suc m} F (skip a w) =
    cong (λ f x → f (F .F-hom (skip a (identity _)) x)) (recover F w)
    ∙ sym (F .F-seq (skip a (identity _)) w)
    ∙ cong (F .F-hom {x = suc m} {y = n}) (λ i → skip a (right w i))

  presentationIso : Iso PSh Presentation
  presentationIso .Iso.to = present
  presentationIso .Iso.back = extend
  presentationIso .Iso.left F = Functor≡ (λ _ → refl) (recover F)
  presentationIso .Iso.right P = path (λ _ → refl) (λ n q h a → funExtP (act-δ P n q h a))
```

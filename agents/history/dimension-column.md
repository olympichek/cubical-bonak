# The dimension column and termination depth

The [first build](fillers-only-build.md) left a termination pragma
on the mutual block. The August 17 result below revises the August 15
rejection by increasing the depth for the right variant. See also the
[Rocq backport](rocq-backport.md) and the [later prefix change](prefixes.md).

## First attempt (2026-08-15)

**Goal: replace the pragma by an explicit dimension argument, per the recipe
of `agents/probes/ExplicitDimension.agda`. Not reached.** Two complete variants of
the block were built and typecheck; each is rejected by the termination
checker, for opposite reasons, and the reasons combine into an
obstruction that no single dimension column can avoid. The file is back to
its one-pragma state, byte-for-byte. Measured on this machine,
Agda 2.8.0.

### 1. What the port needs before it can even be written

- **A definitional equation on ℕ.** The probe carries the dimension with
  `e : n ≡ p + k` and peels it with `injSuc`. At scale that is unusable:
  `injSuc e` is a term, it appears in the types of every member, and two
  peels of the same equation are not syntactically equal, so the
  statements stop matching up. The replacement is a recursive equality
  mirroring `Bonak.LeProp`'s `≤`:

  ```
  EqN zero zero = ⊤ ; EqN zero (suc m) = ⊥ ;
  EqN (suc n) zero = ⊥ ; EqN (suc n) (suc m) = EqN n m
  ```

  `EqN (suc n) (suc m)` *reduces* to `EqN n m`, so peeling is the
  identity on proofs; `EqN zero (suc m)` is `⊥`, so the impossible
  clauses close with an absurd pattern; and passing it irrelevantly
  (`.(e : EqN n …)`, as the `q ≤ k` bounds already are) gives
  definitional proof irrelevance, so no proof term ever has to be
  matched with another. With it the port is transport-free.
- **A dimension-polymorphic filler.** `Fil p k D` becomes
  `(m : ℕ) .(f : EqN m (p + k)) → Dom (frame m p k f D) → HSet₀`: a
  stored filler eats a point at any dimension, which is what lets
  `painting p 0 D E d = E _ _ d` still fire when the point's dimension is a
  variable. Without it the k = 0 clause does not typecheck.

### 2. Two variants, two rejections

**(a) Dimension = the member's index sum `p + k`.** Every frame / layer /
painting occurrence in a type carries its own dimension,
written `n`, `suc n`, `suc (suc n)`, `suc (suc (suc n))`. The block
typechecks. Rejected: `restr-frame`, `restr-layer`, `coh-frame`,
`coh-layer`, `coh-painting`. Cause: a member's *statement* mentions
members at a HIGHER dimension — its own point and layer arguments live
over the full prefix — so those statement-borne calls (which the checker
counts, as they reappear as solved implicits in the bodies) *increase*
the column, e.g. `coh-frame` at dimension `n` mentions
`restr-frame (suc (suc n)) …`.

**(b) Dimension = the length of the member's own prefix.** Now every
statement occurrence points downward or stays level, and the three
coherences pass. Rejected: `frame`, `layer`, `restr-frame`,
`restr-layer`, `restr-painting`. Cause: a signature has no way to name
"one less than my dimension" except `predℕ n`, and **the termination checker
does not reduce `predℕ (suc n)`** — three-line probe, rejected:

```
f (suc n) = g (predℕ (suc n))
g n       = f n
```

So `restr-frame`'s result type `Dom (frame (predℕ n) p k _ (pre D))`
contributes an unknown entry in the very column the measure lives in.

### 3. Why no single column of this shape can work

Give every application a level, and write it as `|prefix| + c_M` with a
constant per member. Two forces act on it:

- *expressibility*: a signature can only write `suc^j` of its own dimension
  variable, so every application named in a member's statement must have
  level ≥ that member's;
- *the checker*: every call, statement-borne ones included, must have
  level ≤ its caller's.

Together they force every statement occurrence to sit at exactly the
member's level. Solving those equalities across the nine members makes
all the `c_M` equal, i.e. level = `p + const` — and `p` increases on
`coh-painting`'s p↔k trading clause. Hence no level of that shape is
both expressible and non-increasing. The `frame → frame` edge pins the
rest: `layer`'s point argument has to be typed
`Dom (frame <layer's own dimension> …)` for that edge to keep a known column,
so the dimension cannot be kept out of the types, which is exactly what the
probe's model avoids by erasing all results to `Box`.

### 4. The route not taken

Give every restriction and coherence an **output dimension**, universally
quantified as `Fil` already has one. Then a peel is free — the caller
instantiates the output dimension with a pattern-derived value, so no
`predℕ` and no unknown entries — and the loop's descent
(`coh-layer → coh-painting`, where the premise comes from a layer's Π
and therefore lives one dimension below) becomes visible. It fragments
quickly: the two sides of the frame coherence restrict through different
intermediate objects, so `coh-frame` needs two intermediate output dimensions
and the layer and painting coherences inherit them, putting 4–6 extra
arguments on every coherence statement. Not attempted here.

### 5. State and numbers after the attempt

`Bonak/νSet.agda` and `Bonak/NatRew.agda` are back to their pre-attempt
content; `agents/probes/ExplicitDimension.agda` is unchanged and still green.

| | before the attempt | after |
|---|---|---|
| pragmas in the block | 1 | 1 |
| marginal check of `Bonak/νSet.agda` | 0.44 / 0.44 / 0.43 s | 0.38 / 0.42 / 0.39 s |
| conversions (`--profile=conversion`) | 3,859 | 3,859 |
| cold full check incl. the gate | 0.93 s | 0.90 s |

`examples/Examples.agda` green; `frame4` and `SemiSimplicial4` normal
forms (captured through `agda --interaction`, `Cmd_compute_toplevel`)
byte-identical to the captures taken before the attempt — 485 and 466
characters, character for character. As in the
[earlier build](fillers-only-build.md), two rewrite rules require a
manual confluence check and the mutual block has one termination pragma.

---

## Checked termination (2026-08-17)

**Goal: implement §4 of the previous section — output dimensions on the
restrictions and coherences — and reach zero `{-# TERMINATING #-}`.
Reached, though not by the sketched design.** The sketch's free output
dimensions are refuted by definitional equality; what conversion forces
instead is exactly variant (a) of the dimension attempt, and variant (a)'s
rejection turns out to be a `--termination-depth` artifact.
`Bonak/νSetF.agda` is the resulting tower: dimension columns, no pragma, no
postulates, accepted at `--termination-depth ≥ 3`, and its `frame4`
normal form is byte-identical to `Bonak/νSet.agda`'s. Everything below
is measured on this machine, Agda 2.8.0.

### 1. Free output dimensions are unusable (agents/probes/OutputDimension.agda)

The sketch was: a restriction takes its result's dimension `m` as a fresh
universally quantified argument, so no signature ever writes `predℕ`,
and the caller instantiates `m` with a pattern-derived value. Two
walls, both mechanical consequences of one fact — **a layer's
components only reduce at a constructor-form dimension, and the reduction
pins them to the pattern dimension**:

- `restr-painting`'s q = 0 clause is `l ε`, and `l`'s Π-type only
  fires after matching the input dimension as `suc n₀`, producing a
  painting at dimension `n₀` where the signature promises dimension `m`.
  Rejected: `n₀ != m of type ℕ`. The two are propositionally equal
  (both `EqN`-related to `p + k`) but a cast between them is exactly
  the recursive dimension coercion this design exists to avoid.
- `restr-layer`'s result `Dom (layer m …)` is stuck at the free `m`,
  so its clause cannot even take the arity argument:
  `Cannot eliminate type … with variable pattern ω`.

So the output's dimension must be the member's *own* variable with the
input written `suc` of it — and then the two intermediate dimensions §4
expected `coh-frame` to need are forced equal (the outer restriction's
input IS the inner's output), and the whole discipline collapses into
variant (a): one dimension per member, every occurrence written `suc^j` of
it. The bill is two extra arguments per member — the dimension and one
irrelevant `EqN` proof — not §4's four-to-six: since
`EqN (suc n) (suc m)` reduces to `EqN n m`, the single proof a member
holds types every occurrence verbatim, at any depth.

### 2. Variant (a)'s rejection was a depth artifact (agents/probes/TerminationDepth.agda)

Variant (a) was rejected because statement-borne calls carry dimensions
above the caller's own — by up to three constructors (`coh-layer`'s
point is a `frame` at `suc³` of its dimension). Those are *bounded*
increases, and bounded increases are precisely what
`--termination-depth` exists for; the dimension attempt ran at the file's
depth 2 and the depth sweep of the pragma section was only ever run on
the column-free file. The probe settles it: the accepted `DimPre`
model plus one explicit call per statement-borne occurrence of the
variant-(a) signatures, at its real offset, is rejected at depths
1–3 and **accepted at depth 4**, no pragma.

### 3. The tower: Bonak/νSetF.agda

The port (with `Bonak/LeProp.agda` supplying `EqN`, mirroring
`LeProp`):

- every member takes `(n : ℕ)` first plus one irrelevant
  `.(e : EqN n <base dimension>)`; the base dimension is the member's
  lowest-dimensional occurrence (`p + k` for frame / painting /
  restr-frame / restr-painting / coh-frame / coh-painting,
  `suc (p + k)` for layer / restr-layer / coh-layer);
- `Fil` is the one dimension-polymorphic spot:
  `Fil p k D = (m : ℕ) .(f : EqN m (p + k)) → Dom (frame m p k f D) →
  HSet₀`, which is what lets `painting`'s base case apply a stored
  filler at the variable dimension a peel produces;
- dimension is matched in exactly three places — `layer`, `restr-layer`,
  `coh-layer` peel one `suc` in step with the prefix — adding three
  absurd clauses (`EqN zero (suc _)` is ⊥); everything else receives
  its dimension as a determined term;
- the clause bodies are Bonak.νSet's with dimensions filled in by
  dimension, `coh-layer`'s `rew-cohLayer33` paste included; the
  discipline is rigid enough that the only porting error made (a dimension
  one `suc` short on `coh-layer`'s `dR`/`dE`) was caught by the type
  checker.

**Accepted with no pragma at `--termination-depth = 3`** (rejected at
2; the file pins 3 in its OPTIONS). The depth flag bounds the
constructor-depth the checker's call-matrix composition tracks; it is
a search knob, not an assumption.

### 4. Gates and numbers

| | `νSet.agda` (1 pragma) | `νSetF.agda` (0 pragmas) |
|---|---|---|
| marginal check, 3 runs | 0.33 / 0.33 / 0.33 s | 0.81 / 0.81 / 0.81 s |
| `--profile=conversion` compare equal | 2,648 | 3,271 |
| compare by reduction | 795 | 952 |
| cold check incl. its gate | 0.74 s | 1.21 s |

`agents/probes/ExamplesF.agda` green (fillers written `λ m f d → …`).
`frame4`'s normal form (captured through `agda --interaction`,
`Cmd_compute_toplevel`) is **byte-identical** across the two towers —
at closed dimensions every dimension reduces away — and still has zero
`transp`/`hcomp`. `SemiSimplicial4`'s normal form is the one
observable change: each stored filler type now carries its dimension
quantifier, `(m : ℕ) .(f : EqN m <n>) → Dom (frame m <n> 0 f D) →
HSet₀`, with the frame under it stuck at the variable dimension until a
point is eaten.

### 5. Trust posture

- **The REWRITE confluence hand-check** (`Bonak/NatRew.agda`):
  unchanged, and still the file's only extension of definitional
  equality.
- **The termination pragma: gone.** The recursion of the fillers-only
  tower is now checked, with the prefix length as an explicit
  structural column. The residue is `--termination-depth=3` and the
  two dimension arguments in every member's signature.

`νSetF.agda` sits beside `νSet.agda` rather than replacing it: the
swap costs the filler-facing API change (dimension-polymorphic fillers, a
dimension argument on every member), a 2.4× marginal check, and the same
treatment for anything built on top (the νGpd storey, if ported to
this branch). Whether a checked termination argument is worth that
trade for the canonical file is a judgement call the measurements
above are meant to inform.

### 6. Can the dimension column shrink? (same day, later)

Two candidate simplifications, one refuted long since and one tested
now (agents/probes/V4-P05-dimension-no-proof.agda):

**The dimension `n` itself cannot go.** It is the structural column the
whole result rests on: the column-free block is the pragma sections'
subject, rejected at --termination-depth 1..10 alike, and §3 of the
dimension section shows no expressible single measure over the existing
arguments works. Nor can `n` be fused into an existing index: retyping
the prefix as `Pre n` moves the k = 0 coercion from the prefix length
to the frame's p-index (`frame m p 0` against `frame m n 0`), which is
`recover-nat-eq` again. Making `n` implicit was considered and
rejected on the LeProp precedent: `EqN` is a defined function and the
proof is irrelevant, so `n` is only recoverable by unification where a
frame application happens to appear in a visible type.

**The proof `.(e : EqN n (p + k))` is syntactically dead weight — and
kept anyway.** It is never used computationally: it closes the three
impossible-dimension clauses and guards `Fil`'s quantifier. `V4-P05` is the
full tower with the proof deleted, the absurd clauses turned into junk
clauses (`layer zero … = hunit`, whence `restr-layer zero … = tt` and
`coh-layer zero … = refl` by η-⊤), and `Fil p k D = (m : ℕ) →
Dom (frame m p k D) → HSet₀`. Everything goes through: no pragma, the
same depth threshold 3 (the junk clauses make no calls, so the call
graph is unchanged), `frame4`'s normal form byte-identical, and the
proof's price measured at 3–7 % (tower + gate: 0.80 s / 3,271 compare
equal / 371 compare irrelevant with the proof, 0.77 s / 3,051 / 142
without).

The reason to keep the proof is what it does to the WRONG-dimension sector
of `Fil`. Without the guard, `frame m p k D` at a wrong dimension reduces
to an inhabited ⊤-tower (the junk layers are `hunit`), so a filler
genuinely carries one HSet-family per wrong dimension and two ν-sets can
differ there: the proof-free `Fil` is strictly bigger than νSet's.
With the guard, the wrong-dimension fibers are functions out of an
irrelevant ⊥ — any two are identified pointwise by an absurd
irrelevant match, under funExt — so the dimensioned filler type is
equivalent to the dimension-free one and the dimension column is structure-free.
(A mathematical remark about the intended νSet ⟷ νSetF comparison,
not a mechanized one.) Since the proof's syntactic cost is one
threaded argument at 3–7 % of the check, νSetF keeps it.

### 7. Why (n, p, k) is the floor

With n ~ p + k the index triple is redundant as information, but not
as patterns: the block is three interlocking recursions, and each
index is the matchable driver of exactly one of them. The
frame-family (frame, restr-frame, coh-frame) matches p — induction on
the layers already assembled, base `p = 0 ↦ hunit`. The
painting-family (painting, restr-painting, coh-painting) matches k —
induction on the levels remaining, base `k = 0` where the stored
filler applies. The layer-family (layer, restr-layer, coh-layer)
matches n — the peel of the prefix, which was always the third
recursion (driven by matching `(D ∷ E)` before the dimension port); n is
that recursion's ℕ-shadow, present because the checker cannot read
the prefix's length under a recursively defined `Pre`.

Dropping k turns painting's base case into `n = p`, and two variables
being equal is not a pattern: the painting-family's base/step
distinction has no clause left to hang on. Dropping p does the same
to frame's base (`n = k`). A relevant "remaining budget" witness that
painting could match instead is an inductive family with done/step
structure — k plus its EqN tie, in disguise — and the LeProp-style ≤
cannot substitute, being ⊤/⊥-valued and therefore structureless by
design. Retyping prefixes as `Pre n` to expel k from the types is §6's
refuted variant (the k = 0 coercion moves to the p-index). So the
signature overhead is exactly: one matchable index per recursive
family, plus the irrelevant witness of §6.

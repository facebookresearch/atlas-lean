/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.Prelax
public import MathlibExt.CategoryTheory.Bicategory.Interchange.Audit

public meta section


/-!
# Interchange `Prove` — proof-producing interchange and cancellation

This module implements the proof-producing `interchange` tactic for bicategorical
coherence with disjoint-layer interchange and inverse-pair cancellation.

* Collector: true strand-interval trace extraction via `Item`, `collect`,
  and `collectIgnoringTransports`, with atomic whiskering widths from `flatten1`,
  shared `structuralHeads` from `Audit`, and an opt-in transport-ignoring census.
* Trace search: Mazurkiewicz trace equivalence via `swapAdj`, `bubbleLeft` /
  `bubbleRight`, and bounded backtracking `search` with strict post-bubble
  position semantics.
* Inverse reduction: narrow inverse recognizer (`invPairBase`, `invReduce`,
  `invPairWitness`) for `Iso.hom`/`Iso.inv`, definitionally equal identities,
  `map₂`-lifted pairs via `map₂_inv_pair`, and composite exact reversals via
  `red_head`/`red_comp`; bounded `reduceWord` attempts Wrathall-style reductions
  and does not establish a completeness theorem.
* Proof replay: pinned-endpoint `⊗≫` chains via `simulate`, `blockOf`, `chain`,
  coherence bridges `byBicategory` and pinned rewriting `slotStep`, and step
  replay `replay` from kernel blocks `swap_blocks` and `cancel_block`.
* Interchange: `interchange` closes goals up to coherence, disjoint interchange,
  and inverse cancellation, emitting kernel-checked proof terms.
* Interchange transport: `interchange_transport` variant ignoring `eqToHom` /
  `eqToIso` endpoint transports for census while still proving the original
  goal.

Kernel blocks `swap_blocks`, `cancel_block`, `map₂_inv_pair`, `red_head`,
`red_comp` are the sound endpoints replayed; no replay step invents equality.
-/

namespace CategoryTheory.Interchange

open Lean Meta Elab Tactic
open CategoryTheory Bicategory

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

/-! ### Interchange and cancellation blocks

`swap_blocks` exchanges two adjacent layers whose whiskered strand intervals
are disjoint. The middle 1-cell `M` separates the intervals; the proof strips
coherence with `bicategory`, applies the single `whisker_exchange` step, then
closes again by coherence.

`cancel_block` deletes a mutually inverse adjacent pair `g₁ ≫ g₂ = 𝟙` on one
interval. It merges the two whiskered applications with `whiskerLeft_comp` /
`comp_whiskerRight`, substitutes the witness `hg`, and closes by coherence.
Both lemmas use the pinned-endpoint `⊗≫` (`bicategoricalComp`) normal form so
later replay can bridge surrounding whiskered blocks by coherence alone.
-/

theorem swap_blocks {B : Type u} [Bicategory.{w, v} B] {a b c d e z : B}
    (A : a ⟶ b) {s₁ t₁ : b ⟶ c} (g₁ : s₁ ⟶ t₁)
    (M : c ⟶ d) {s₂ t₂ : d ⟶ e} (g₂ : s₂ ⟶ t₂) (Z : e ⟶ z) :
    𝟙 (A ≫ s₁ ≫ M ≫ s₂ ≫ Z) ⊗≫ A ◁ (g₁ ▷ (M ≫ s₂ ≫ Z)) ⊗≫ (A ≫ t₁ ≫ M) ◁ (g₂ ▷ Z)
        ⊗≫ 𝟙 (A ≫ t₁ ≫ M ≫ t₂ ≫ Z)
      = 𝟙 (A ≫ s₁ ≫ M ≫ s₂ ≫ Z) ⊗≫ (A ≫ s₁ ≫ M) ◁ (g₂ ▷ Z) ⊗≫ A ◁ (g₁ ▷ (M ≫ t₂ ≫ Z))
        ⊗≫ 𝟙 (A ≫ t₁ ≫ M ≫ t₂ ≫ Z) := by
  calc _ = 𝟙 (A ≫ s₁ ≫ M ≫ s₂ ≫ Z) ⊗≫
              ((A ◁ (g₁ ▷ M)) ▷ (s₂ ≫ Z) ≫ (A ≫ t₁ ≫ M) ◁ (g₂ ▷ Z)) ⊗≫
              𝟙 (A ≫ t₁ ≫ M ≫ t₂ ≫ Z) := by bicategory
    _ = 𝟙 (A ≫ s₁ ≫ M ≫ s₂ ≫ Z) ⊗≫
              ((A ≫ s₁ ≫ M) ◁ (g₂ ▷ Z) ≫ (A ◁ (g₁ ▷ M)) ▷ (t₂ ≫ Z)) ⊗≫
              𝟙 (A ≫ t₁ ≫ M ≫ t₂ ≫ Z) := by rw [whisker_exchange]
    _ = _ := by bicategory

theorem cancel_block {B : Type u} [Bicategory.{w, v} B] {a b c z : B}
    (A : a ⟶ b) {s t : b ⟶ c} (g₁ : s ⟶ t) (g₂ : t ⟶ s) (hg : g₁ ≫ g₂ = 𝟙 s) (Z : c ⟶ z) :
    𝟙 (A ≫ s ≫ Z) ⊗≫ A ◁ (g₁ ▷ Z) ⊗≫ A ◁ (g₂ ▷ Z) ⊗≫ 𝟙 (A ≫ s ≫ Z)
      = 𝟙 (A ≫ s ≫ Z) := by
  calc _ = 𝟙 (A ≫ s ≫ Z) ⊗≫ (A ◁ (g₁ ▷ Z) ≫ A ◁ (g₂ ▷ Z)) ⊗≫ 𝟙 (A ≫ s ≫ Z) := by bicategory
    _ = 𝟙 (A ≫ s ≫ Z) ⊗≫ (A ◁ ((g₁ ≫ g₂) ▷ Z)) ⊗≫ 𝟙 (A ≫ s ≫ Z) := by
          rw [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight]
    _ = 𝟙 (A ≫ s ≫ Z) ⊗≫ (A ◁ ((𝟙 s) ▷ Z)) ⊗≫ 𝟙 (A ≫ s ≫ Z) := by rw [hg]
    _ = _ := by bicategory

/-! ### Inverse-pair and word-reduction helpers

`map₂_inv_pair` lifts an inverse witness through a prelax functor: `map₂`
preserves composition and identities.

`red_head` and `red_comp` are the category-level reduction steps that let a
composite word cancel its exact reversal one letter at a time without
re-associating the ambient goal. Both sides are in the right-nested `≫` form
that Lean elaborates; `red_head` peels one letter off the front of the
right-hand word, `red_comp` consumes the left-hand word letter by letter by
associativity. Together with `map₂_inv_pair` they allow `F.map₂` of a
composite to cancel `F.map₂` of its reversal.
-/

/-- Functoriality of `map₂`: a prelax functor carries an inverse pair to an inverse pair. -/
theorem map₂_inv_pair {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    (F : PrelaxFunctor B C) {a b : B} {s t : a ⟶ b} (g₁ : s ⟶ t) (g₂ : t ⟶ s)
    (h : g₁ ≫ g₂ = 𝟙 s) : F.map₂ g₁ ≫ F.map₂ g₂ = 𝟙 (F.map s) := by
  rw [← PrelaxFunctor.map₂_comp, h, PrelaxFunctor.map₂_id]

/-- If `p ≫ r = 𝟙 W`, then `p ≫ (r ≫ s) = s`. -/
theorem red_head {C : Type u} [Category.{v} C] {W X Y : C} (p : W ⟶ X) (r : X ⟶ W) (s : W ⟶ Y)
    (h : p ≫ r = 𝟙 W) : p ≫ (r ≫ s) = s := by
  rw [← Category.assoc, h, Category.id_comp]

/-- If `q ≫ y = z₁` and `p ≫ z₁ = z₂`, then `(p ≫ q) ≫ y = z₂`. -/
theorem red_comp {C : Type u} [Category.{v} C] {W X Y V : C} (p : W ⟶ X) (q : X ⟶ Y) (y : Y ⟶ V)
    {z₁ : X ⟶ V} {z₂ : W ⟶ V} (h₁ : q ≫ y = z₁) (h₂ : p ≫ z₁ = z₂) :
    (p ≫ q) ≫ y = z₂ := by
  rw [Category.assoc, h₁, h₂]

/-! ### Expression plumbing

Word-level plumbing for 1-cell expressions. These helpers normalize the
object-indexed word representation used by interchange replay: `flatten1`
splits a right-nested `≫` word into atomic 1-cells and drops `𝟙`; `homApp`
recovers the `Quiver.Hom` type of a 1-cell up to weak-head reduction;
`homObjs` extracts its source and target objects; `nest` rebuilds a
right-nested `≫` word with `CategoryStruct.comp`/`id`; `objsOf` threads the
object chain from an initial object through an atom list.
-/

/-- Split a right-nested `≫` 1-cell word into atomic 1-cells, dropping `𝟙`.
Returns `#[e]` for non-composite atoms. Used to compute true strand widths. -/
partial def flatten1 (e : Expr) : Array Expr :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    flatten1 e.appFn!.appArg! ++ flatten1 e.appArg!
  else if e.isAppOfArity ``CategoryStruct.id 3 then
    #[]
  else
    #[e]

/-- Infer the `Quiver.Hom` type of a 1-cell or 2-cell expression `e`.
Returns `some homType` up to WHNF when `e` has form `a ⟶ b`, else `none`. Shared
with `Normalized` for endpoint extraction. -/
def homApp (e : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← inferType e)
  if ty.isAppOfArity ``Quiver.Hom 4 then return some ty
  let ty ← whnfR ty
  if ty.isAppOfArity ``Quiver.Hom 4 then return some ty
  return none

/-- Extract `(srcObj, tgtObj)` from a 1-cell `f : a ⟶ b` by reading its
`Quiver.Hom` type via `homApp`. Throws if `f` is not a 1-cell. -/
def homObjs (f : Expr) : MetaM (Expr × Expr) := do
  let some ty ← homApp f | throwError "interchange: not a 1-cell: {f}"
  return (ty.getArg! 2, ty.getArg! 3)

/-- Rebuild a right-nested `≫` 1-cell word from atomic 1-cells `atoms`
starting from object `o`, using `CategoryStruct.comp`/`id`. This is the inverse
of `flatten1` at the expression level. -/
def nest (atoms : Array Expr) (o : Expr) : MetaM Expr := do
  if atoms.isEmpty then
    mkAppM ``CategoryStruct.id #[o]
  else
    let mut acc := atoms[atoms.size - 1]!
    for i in [1:atoms.size] do
      acc ← mkAppM ``CategoryStruct.comp #[atoms[atoms.size - 1 - i]!, acc]
    return acc

/-- Thread the object chain from initial object `a0` through atom list
`atoms`, returning `[a0, obj₁, obj₂, …]` by extracting each atom's target via
`homObjs`. -/
def objsOf (atoms : Array Expr) (a0 : Expr) : MetaM (Array Expr) := do
  let mut out := #[a0]
  let mut cur := a0
  for f in atoms do
    let (_, y) ← homObjs f
    cur := y
    out := out.push cur
  return out

/-! ### Layers / collector

True strand-interval collector for interchange trace analysis. Each `Item`
records a generator's true 1-cell interval in the atomic word:

* `pos` — left position, the number of atomic 1-cells in the left whiskering
  context (`lCtx.size`);
* `srcW` / `tgtW` — source and target widths, the numbers of atomic 1-cells
  in the generator's domain and codomain (`srcAtoms.size` / `tgtAtoms.size`).

Interval disjointness — `y.pos ≥ x.pos + x.tgtW` or `y.pos + y.srcW ≤ x.pos` —
is the true geometric independence relation for Mazurkiewicz trace equivalence.
This replaces the advisory depth approximation used in `Interchange.Audit`.

`isStructuralHead` reuses the single canonical `structuralHeads` imported from
`Interchange.Audit`; this module does not redeclare that list, so there is one
shared source of truth for structural heads.

`collect` traverses a 2-cell term and collects generator `Item`s: it splits at
`CategoryStruct.comp` (arity 7) and `bicategoricalComp` (arity 11), distributes
whiskering contexts at `whiskerLeft` / `whiskerRight` by accumulating flattened
atomic widths with `flatten1` into `lCtx` / `rCtx`, drops structural heads, and
for each remaining generator records its true source/target atom widths with
left position `lCtx.size`.
-/

/-- A generator occurrence in a 2-cell word, with its source/target atom widths and
left whiskering position. Used to decide interchange trace-equivalence. -/
structure Item where
  /-- The generator expression itself (e.g. an associator instantiation). -/
  gen : Expr
  /-- Source atoms of the generator, for width accounting. -/
  srcAtoms : Array Expr
  /-- Target atoms of the generator. -/
  tgtAtoms : Array Expr
  /-- Left whiskering width `lCtx.size` at the occurrence site. -/
  pos : Nat
  deriving Inhabited

/-- Source width of the generator occurrence. -/
def Item.srcW (i : Item) : Nat := i.srcAtoms.size

/-- Target width of the generator occurrence. -/
def Item.tgtW (i : Item) : Nat := i.tgtAtoms.size

/-- Whether the head of 2-cell `e` (possibly under `Iso.hom`/`inv`) is a
cell classified by a head in the shared `structuralHeads` list (associators,
unitors, `Iso.refl/trans/symm`, `whiskerLeftIso/RightIso`, `id`, coherence iso).
This head-level census can omit compound Iso generators before normalization;
final proof replay still has to establish the original equation. -/
private def isStructuralHead (e : Expr) : Bool :=
  let e := if e.isAppOfArity ``Iso.hom 5 || e.isAppOfArity ``Iso.inv 5 then e.appArg! else e
  match e.getAppFn with
  | .const n _ => structuralHeads.contains n
  | _ => false

/-- Collect true strand-interval generator `Item`s from 2-cell `e`, with
left whisker context width `lCtx.size` and right context `rCtx`. Splits at
`comp` and `bicategoricalComp`, distributes whiskering via `flatten1`, drops
structural heads via `isStructuralHead`, and records each generator's source/target
atom widths and position. -/
partial def collect (e : Expr) (lCtx rCtx : Array Expr) : MetaM (Array Item) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    return (← collect e.appFn!.appArg! lCtx rCtx) ++ (← collect e.appArg! lCtx rCtx)
  else if e.isAppOfArity ``CategoryTheory.bicategoricalComp 11 then
    return (← collect (e.getArg! 9) lCtx rCtx) ++ (← collect (e.getArg! 10) lCtx rCtx)
  else if e.isAppOfArity ``Bicategory.whiskerLeft 9 then
    collect e.appArg! (lCtx ++ flatten1 (e.getArg! 5)) rCtx
  else if e.isAppOfArity ``Bicategory.whiskerRight 9 then
    collect e.appFn!.appArg! lCtx (flatten1 e.appArg! ++ rCtx)
  else if isStructuralHead e then
    return #[]
  else
    let some ty ← homApp e | throwError "interchange: not a 2-cell: {e}"
    return #[{ gen := e, srcAtoms := flatten1 (ty.getArg! 2), tgtAtoms := flatten1 (ty.getArg! 3),
               pos := lCtx.size }]

/-! ### Transport-ignoring collector

`collectIgnoringTransports` is a separate opt-in census for interchange search
that omits endpoint transports from the generator list. It recursively handles
`CategoryStruct.comp` (arity 7), `bicategoricalComp` (arity 11),
`whiskerLeft` / `whiskerRight` (arity 9) by accumulating atomic whiskering
widths, strips an outer `Iso.hom` / `Iso.inv` core before classification,
and ignores canonical structural heads (via `isStructuralHead` / shared
`structuralHeads`) plus `eqToHom` / `eqToIso` endpoint transports; otherwise
it records and logs a generator `Item` with true source/target atom widths
(`flatten1` on the `Quiver.Hom` domain/codomain) and left position
`lCtx.size`. Transport handling is search-only: the final replay will still
prove and kernel-check the original goal, so ignoring transports during search
cannot create unsound proofs.
-/

/-- Transport-aware variant: endpoint casts are left to the proof-producing
coherence replay rather than counted as content generators. This is deliberately
separate from `collect`: the default `interchange` census continues to expose
transports, while the `interchange_transport` opt-in provides a transport-omitting
search mode without weakening its final kernel check. Final replay still proves
and checks the original goal, so ignoring transports in search cannot create
unsound proofs. -/
private partial def collectIgnoringTransports (e : Expr) (lCtx rCtx : Array Expr) :
    MetaM (Array Item) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``CategoryStruct.comp 7 then
    return (← collectIgnoringTransports e.appFn!.appArg! lCtx rCtx) ++
      (← collectIgnoringTransports e.appArg! lCtx rCtx)
  else if e.isAppOfArity ``CategoryTheory.bicategoricalComp 11 then
    return (← collectIgnoringTransports (e.getArg! 9) lCtx rCtx) ++
      (← collectIgnoringTransports (e.getArg! 10) lCtx rCtx)
  else if e.isAppOfArity ``Bicategory.whiskerLeft 9 then
    collectIgnoringTransports e.appArg! (lCtx ++ flatten1 (e.getArg! 5)) rCtx
  else if e.isAppOfArity ``Bicategory.whiskerRight 9 then
    collectIgnoringTransports e.appFn!.appArg! lCtx (flatten1 e.appArg! ++ rCtx)
  else
    let core := if e.isAppOfArity ``Iso.hom 5 || e.isAppOfArity ``Iso.inv 5
      then e.appArg! else e
    if isStructuralHead e || core.getAppFn.constName? == some ``CategoryTheory.eqToHom ||
        core.getAppFn.constName? == some ``CategoryTheory.eqToIso then
      return #[]
    let some ty ← homApp e | throwError "interchange_transport: not a 2-cell: {e}"
    logInfo m!"interchange_transport generator: {e}; pos={lCtx.size}; \
      src={flatten1 (ty.getArg! 2)}; tgt={flatten1 (ty.getArg! 3)}; left={lCtx}; right={rCtx}"
    return #[{ gen := e, srcAtoms := flatten1 (ty.getArg! 2), tgtAtoms := flatten1 (ty.getArg! 3),
               pos := lCtx.size }]

/-! ### Trace movement primitives

Elementary moves on the interchange trace: adjacent swaps of disjoint layers
and deletion of mutually inverse adjacent layers.

* `Step.swap i` — transpose the layers at indices `i` and `i + 1`; valid only when
  their strand intervals are disjoint. The resulting positions account for
  source/target width changes.
* `Step.cancel i w` — delete the layers at indices `i` and `i + 1` where `w` is a
  proof of `gᵢ ≫ gᵢ₊₁ = 𝟙 _`.

`swapAdj` checks disjointness and returns the swapped pair with updated `pos`
values when the intervals do not overlap.

`sameGen` tests whether two `Item`s carry the same generator up to syntactic
equality or definitional equality.

`bubbleLeft` and `bubbleRight` move a layer by repeated adjacent swaps with
bounds: `bubbleLeft` bubbles index `j` left to `k` (requires `k ≤ j`);
`bubbleRight` bubbles index `i` right to `j` (requires `i ≤ j`). Both return
`none` when an intermediate transposition would involve overlapping intervals.
-/

/-- One elementary move on the layer word. -/
inductive Step where
  /-- Transpose the layers at `i` and `i+1` (their strand intervals must be disjoint). -/
  | swap (i : Nat)
  /-- Delete the mutually inverse layers at `i` and `i+1`; `w : gᵢ ≫ gᵢ₊₁ = 𝟙 _`. -/
  | cancel (i : Nat) (w : Expr)

/-- Check whether two adjacent layers have disjoint strand intervals and, if so,
return the swapped pair with updated left positions. The first case handles
`y` strictly to the right of `x` (`y.pos ≥ x.pos + x.tgtW`), the second case
handles `y` to the left (`y.pos + y.srcW ≤ x.pos`). Width changes are accounted
for by adjusting `pos` with `srcW`/`tgtW`. -/
def swapAdj (x y : Item) : Option (Item × Item) :=
  if y.pos ≥ x.pos + x.tgtW then
    some ({ y with pos := y.pos - x.tgtW + x.srcW }, x)
  else if y.pos + y.srcW ≤ x.pos then
    some (y, { x with pos := x.pos - y.srcW + y.tgtW })
  else
    none

/-- Test whether two `Item`s carry the same generator, first by syntactic
equality and, if that fails, by definitional equality. -/
private def sameGen (x y : Item) : MetaM Bool := do
  if x.gen == y.gen then return true
  withNewMCtxDepth <| isDefEq x.gen y.gen

/-- Bubble the layer at index `j` left to index `k` by repeated adjacent
transpositions. Requires `k ≤ j` and that every intermediate transposition has
disjoint strand intervals; accumulates the performed `Step.swap` moves in `acc`.
Returns `none` if any adjacent pair overlaps. -/
private def bubbleLeft (cur : Array Item) (j k : Nat) (acc : Array Step) :
    Option (Array Item × Array Step) := Id.run do
  let mut cur := cur
  let mut acc := acc
  let mut i := j
  while i > k do
    match swapAdj cur[i-1]! cur[i]! with
    | none => return none
    | some (p, q) =>
        cur := (cur.set! (i-1) p).set! i q
        acc := acc.push (.swap (i-1))
        i := i - 1
  return some (cur, acc)

/-- Bubble the layer at index `i` right to index `j` by repeated adjacent
transpositions. Requires `i ≤ j` and that every intermediate transposition has
disjoint intervals; accumulates moves in `acc`. Returns `none` if any adjacent
pair overlaps. -/
private def bubbleRight (cur : Array Item) (i j : Nat) (acc : Array Step) :
    Option (Array Item × Array Step) := Id.run do
  let mut cur := cur
  let mut acc := acc
  let mut p := i
  while p < j do
    match swapAdj cur[p]! cur[p+1]! with
    | none => return none
    | some (a, b) =>
        cur := (cur.set! p a).set! (p+1) b
        acc := acc.push (.swap p)
        p := p + 1
  return some (cur, acc)

/-! ### Interchange search

Search for a sequence of allowed adjacent transpositions carrying one layer
word to another.

The word `cur` is treated as a Mazurkiewicz trace: only disjoint intervals may
transpose, checked by `swapAdj` inside `bubbleLeft`. The search proceeds left-
to-right for index `k`:

* Bounded backtracking: `fuel` bounds the number of matched layers. When
  `fuel = 0` the search returns `none`; when `k` has reached `cur.size` it
  succeeds with the accumulated `Step` list.
* Candidate selection: for each `j` in `[k : cur.size)` whose generator matches
  `target[k]` under `sameGen` (syntactic equality or definitional equality),
  attempt `bubbleLeft cur j k acc` to transport that candidate to position `k`
  by permitted swaps, accumulating `Step.swap` moves. If any required adjacent
  transposition would overlap, `bubbleLeft` returns `none` and the candidate is
  skipped.
* Strict-position semantics after bubbling: `strict = false` permits
  generator-only matching. `strict = true` additionally requires
  `cur'[k]!.pos == target[k]!.pos` where `cur'` is the array *after* bubbling
  the candidate into place. The check uses the post-bubble position, not the
  candidate's pre-bubble position, because earlier layers can change strand
  widths (`srcW` / `tgtW`). Bubbling a layer left shifts its interval by the
  widths of the layers it crosses, and the target's `pos` is expressed in the
  word where the first `k` layers already coincide; therefore only the position
  in `cur'` is comparable to `target[k].pos`.
* Recursion: on a successful bubbling (and strict check when requested),
  recurse with `fuel - 1`, `k + 1`, and updated accumulator, returning the first
  success; otherwise continue with the next candidate. If no candidate yields a
  full match, return `none`.

This procedure searches exactly the permutations reachable by allowed adjacent
swaps of disjoint intervals. It does not recognize or cancel mutually inverse
adjacent layers; inverse-pair handling is deferred to a later section.
-/

/-- Find a sequence of permitted adjacent transpositions carrying `cur` to `target`.

`fuel` bounds recursion depth; `k` is the next position to match; `acc`
accumulates performed swaps. In strict mode the bubbled candidate's resulting
`pos` is compared with `target[k].pos` after bubbling, because earlier layers
may alter widths. -/
partial def search (target : Array Item) (strict : Bool) (fuel : Nat)
    (cur : Array Item) (k : Nat) (acc : Array Step) : MetaM (Option (Array Step)) := do
  if fuel == 0 then return none
  if k ≥ cur.size then return some acc
  for j in [k:cur.size] do
    if ← sameGen cur[j]! target[k]! then
      match bubbleLeft cur j k acc with
      | none => pure ()
      | some (cur', acc') =>
          if !strict || cur'[k]!.pos == target[k]!.pos then
            match ← search target strict (fuel - 1) cur' (k + 1) acc' with
            | some r => return some r
            | none => pure ()
  return none

/-! ### Inverse-pair recognizer

`invFuel` bounds recursion through `map₂` and `≫`.

`invPairBase` recognizes when two letters are mutually inverse. It is
deliberately narrow and recognizes only:

* `Iso.hom` against `Iso.inv` (either order) of definitionally equal
  isomorphisms, using `Iso.hom_inv_id` or `Iso.inv_hom_id`;
* definitionally equal identities;
* `map₂` against `map₂` for the same definitionally equal
  `PrelaxFunctorStruct` that is the `toPrelaxFunctorStruct` image of an actual
  `PrelaxFunctor`, where the inner pair is recursively recognized and the
  existing `map₂_inv_pair` lemma lifts the inner witness.

`invReduce` reduces a right-nested composite word `xg ≫ yg`, returning a
remainder and a proof `xg ≫ yg = remainder`:

* fuel zero fails;
* a leading identity on `xg` reduces by `Category.id_comp` when `yg` is not
  identity;
* a composite `xg` is consumed right-to-left via `red_comp`;
* a letter cancels directly against the whole `yg` via `invPairBase`,
  returning an identity remainder;
* or a letter cancels against the head of a composite `yg` via `red_head`.

`invPairWitness` instantiates metavariables, calls `invReduce`, constructs the
exact expected proposition `xg ≫ yg = 𝟙 _`, checks that the inferred type of
the constructed proof is definitionally equal to that expected proposition, and
only then returns it under `mkExpectedTypeHint`. Any mismatch yields `none`.

`invWitness` applies the fixed budget to `Item` generators.

Soundness is heuristic but checked: recognition is narrow and may miss a valid
pair, but an incorrectly recognized pair cannot yield an invalid witness
because the final inferred-type versus expected-type check would fail and the
function returns `none`.

Boundaries:

* does not distribute `map₂` across composition;
* composite cancellation is greedy and exact-reversal oriented;
* does not use arbitrary `IsIso` instances, hypotheses, or bare variables that
  are mutually inverse.
-/

/-- Depth budget for recursion through `map₂` and `≫`. -/
private def invFuel : Nat := 24

mutual

/-- Recognize when two letters are mutually inverse, returning an unhinted proof
`xg ≫ yg = 𝟙 _` when recognized. -/
private partial def invPairBase (fuel : Nat) (xg yg : Expr) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let iso? : Option (Name × Expr × Expr) :=
    if xg.isAppOfArity ``Iso.hom 5 && yg.isAppOfArity ``Iso.inv 5 then
      some (``Iso.hom_inv_id, xg.appArg!, yg.appArg!)
    else if xg.isAppOfArity ``Iso.inv 5 && yg.isAppOfArity ``Iso.hom 5 then
      some (``Iso.inv_hom_id, xg.appArg!, yg.appArg!)
    else none
  if let some (lem, α, β) := iso? then
    unless ← withNewMCtxDepth (isDefEq α β) do return none
    return ← observing? (mkAppM lem #[α])
  if xg.isAppOfArity ``CategoryStruct.id 3 && yg.isAppOfArity ``CategoryStruct.id 3 then
    unless ← withNewMCtxDepth (isDefEq xg yg) do return none
    return ← observing? (mkAppM ``Category.comp_id #[xg])
  if xg.isAppOfArity ``CategoryTheory.PrelaxFunctorStruct.map₂ 12 &&
      yg.isAppOfArity ``CategoryTheory.PrelaxFunctorStruct.map₂ 12 then
    let Sx := xg.getArg! 6
    let Sy := yg.getArg! 6
    unless ← withNewMCtxDepth (isDefEq Sx Sy) do return none
    unless Sx.isAppOfArity ``CategoryTheory.PrelaxFunctor.toPrelaxFunctorStruct 5 do return none
    let F := Sx.appArg!
    let a₁ := xg.getArg! 11
    let a₂ := yg.getArg! 11
    let some inner ← invPairWitness (fuel - 1) a₁ a₂ | return none
    return ← observing? (mkAppM ``map₂_inv_pair #[F, a₁, a₂, inner])
  return none

/-- Reduce `xg ≫ yg`, returning remainder `z` together with proof `xg ≫ yg = z`.
A complete cancellation is the case `z = 𝟙 _`. -/
private partial def invReduce (fuel : Nat) (xg yg : Expr) : MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  if xg.isAppOfArity ``CategoryStruct.id 3 && !(yg.isAppOfArity ``CategoryStruct.id 3) then
    let some pf ← observing? (mkAppM ``Category.id_comp #[yg]) | return none
    return some (yg, pf)
  if xg.isAppOfArity ``CategoryStruct.comp 7 then
    let p := xg.getArg! 5
    let q := xg.getArg! 6
    let some (z₁, h₁) ← invReduce (fuel - 1) q yg | return none
    let some (z₂, h₂) ← invReduce (fuel - 1) p z₁ | return none
    let some pf ← observing? (mkAppM ``red_comp #[p, q, yg, h₁, h₂]) | return none
    return some (z₂, pf)
  if let some pf ← invPairBase fuel xg yg then
    let some xty ← homApp xg | return none
    let some idsrc ← observing? (mkAppM ``CategoryStruct.id #[xty.getArg! 2]) | return none
    return some (idsrc, pf)
  if yg.isAppOfArity ``CategoryStruct.comp 7 then
    let r := yg.getArg! 5
    let s := yg.getArg! 6
    let some h ← invPairBase fuel xg r | return none
    let some pf ← observing? (mkAppM ``red_head #[xg, r, s, h]) | return none
    return some (s, pf)
  return none

/-- Checked reduction: `invReduce` with the result verified against the exact
proposition it is supposed to prove, returned under an expected-type hint. -/
private partial def invPairWitness (fuel : Nat) (xg yg : Expr) : MetaM (Option Expr) := do
  let xg ← instantiateMVars xg
  let yg ← instantiateMVars yg
  let some (_, pf) ← invReduce fuel xg yg | return none
  let some xty ← homApp xg | return none
  let some want ← observing?
      (do mkEq (← mkAppM ``CategoryStruct.comp #[xg, yg])
            (← mkAppM ``CategoryStruct.id #[xty.getArg! 2]))
    | return none
  unless ← withNewMCtxDepth (isDefEq (← inferType pf) want) do return none
  return some (← mkExpectedTypeHint pf want)

end

/-- If the layer `x` immediately followed by `y` is a mutually inverse pair,
return a proof `x.gen ≫ y.gen = 𝟙 _`. -/
private def invWitness (x y : Item) : MetaM (Option Expr) :=
  invPairWitness invFuel x.gen y.gen

/-! ### Geodesic reduction

`reduceWord` attempts recognized inverse-pair deletions after permitted swaps.
It stops when fuel is exhausted or no recognized deletion is found. The
Wrathall-style strategy motivates the implementation, but no formal geodesic
or completeness theorem is established by this bounded recognizer.

* Inverse discovery: scan `i` then `j > i`; obtain `invWitness items[i] items[j]`
  for a kernel-checked witness `wit : gᵢ ≫ gⱼ = 𝟙 _`.
* Both bubbling attempts: to bring the pair together, try
  `bubbleLeft items j (i+1) acc` moving the right layer left to `i+1`, and
  `bubbleRight items i (j-1) acc` moving the left layer right to `j-1`. Either
  may fail when an intermediate `swapAdj` would overlap; failed attempts are
  skipped.
* Exact boundary check: after a successful bubbling yielding adjacent indices
  `k`/`k+1`, require `cur[k].pos == cur[k+1].pos` and
  `cur[k].tgtW == cur[k+1].srcW`. The positions are compared after bubbling,
  because earlier layers may change widths; equality means the two layers act
  on the same strand interval after being brought together.
* Deletion and accumulation: on a passing check, delete the adjacent pair
  via `extract 0 k ++ extract (k+2)`, push `.cancel k wit` onto the
  accumulated `Step` list, and recurse.

Fuel bounds the number of deletions and provides termination: zero fuel
returns the current word and accumulated steps unchanged. Otherwise, if no
pair can be brought together with passing boundary check, the current word
and accumulated steps are returned unchanged; the caller may then search for
commutation alone.

Soundness follows from the witnesses and disjointness proofs; narrowing:
recognition sees only `Iso.hom`/`Iso.inv` of one iso, definitionally equal
identities, `map₂`-lifted pairs, and right-nested composite cancellations
against exact reversals; it does not use arbitrary `IsIso` instances,
hypotheses, or bare mutually inverse variables, does not distribute `map₂`
through `≫`, and leaves a pair separated by a non-commuting layer untouched.
-/

/-- Attempt inverse-pair reductions for at most `fuel` deletions. Each recognized
pair must be brought together by permitted transpositions. Returns the current
word and accumulated moves; a fuel-limited result need not be geodesic. -/
partial def reduceWord (items : Array Item) (acc : Array Step) (fuel : Nat) :
    MetaM (Array Item × Array Step) := do
  if fuel == 0 then return (items, acc)
  for i in [0:items.size] do
    for j in [i+1:items.size] do
      let some wit ← invWitness items[i]! items[j]! | continue
      let attempts : Array (Nat × Option (Array Item × Array Step)) :=
        #[(i, bubbleLeft items j (i+1) acc), (j-1, bubbleRight items i (j-1) acc)]
      for (k, r?) in attempts do
        match r? with
        | none => pure ()
        | some (cur, acc') =>
            let a := cur[k]!
            let b := cur[k+1]!
            if a.pos == b.pos && a.tgtW == b.srcW then
              let items' := cur.extract 0 k ++ cur.extract (k+2) cur.size
              return ← reduceWord items' (acc'.push (.cancel k wit)) (fuel - 1)
  return (items, acc)

/-! ### Canonical layer chains

Building pinned-endpoint normal forms for replay.

* `simulate` threads a 1-cell word through a sequence of layers, recording the
  word before each layer. It rejects a layer whose interval runs past the
  current word length and replaces exactly the acted-on interval.

* `blockOf` turns one `Item` into a whiskered 2-cell block: left and right
  atomic contexts are reassembled with `nest` at their precise object endpoints
  and the generator is placed in the middle by `whiskerLeft` and
  `whiskerRight`.

* `chain` concatenates such blocks between pinned endpoints. The accumulator
  starts as the identity at `start`; for each block it determines whether the
  boundary is definitionally exact. An external source or changed bracketing
  can require `bicategoricalComp` to bridge distinct bracketings, while exact
  consecutive boundaries can use ordinary composition and avoid redundant
  coherence synthesis. The result is closed with `bicategoricalComp` against
  the identity at `stop`.
-/

/-- Thread a 1-cell word through layers, collecting the word before each layer
and the final word. Rejects a layer that would run past the current word. -/
def simulate (w0 : Array Expr) (items : Array Item) :
    MetaM (Array (Array Expr) × Array Expr) := do
  let mut word := w0
  let mut out := #[]
  for it in items do
    out := out.push word
    if it.pos + it.srcW > word.size then
      throwError "interchange: layer runs off the end of the word"
    word := word.extract 0 it.pos ++ it.tgtAtoms ++ word.extract (it.pos + it.srcW) word.size
  return (out, word)

/-- One whiskered block for `it` in the context of atomic word `word` starting at `a0`. -/
def blockOf (word : Array Expr) (a0 : Expr) (it : Item) : MetaM Expr := do
  let objs ← objsOf word a0
  let L ← nest (word.extract 0 it.pos) objs[it.pos]!
  let R ← nest (word.extract (it.pos + it.srcW) word.size) objs[it.pos + it.srcW]!
  mkAppM ``Bicategory.whiskerLeft #[L, ← mkAppM ``Bicategory.whiskerRight #[it.gen, R]]

/-- Pinned chain between `start` and `stop`. Consecutive blocks with
definitionally exact boundaries use ordinary composition; otherwise
`bicategoricalComp` is used to bridge distinct bracketings or an external
source. -/
def chain (start : Expr) (blks : Array Expr) (stop : Expr) : MetaM Expr := do
  let mut acc ← mkAppM ``CategoryStruct.id #[start]
  for i in [0:blks.size] do
    let b := blks[i]!
    let exactBoundary ← if i == 0 then pure false else do
      let some accTy ← homApp acc | pure false
      let some bTy ← homApp b | pure false
      withNewMCtxDepth (isDefEq (accTy.getArg! 3) (bTy.getArg! 2))
    if !exactBoundary then
      acc ← mkAppM ``CategoryTheory.bicategoricalComp #[acc, b]
    else
      acc ← mkAppM ``CategoryStruct.comp #[acc, b]
  mkAppM ``CategoryTheory.bicategoricalComp #[acc, ← mkAppM ``CategoryStruct.id #[stop]]

/-! ### Coherence bridge and pinned rewriting

`byBicategory` closes a 2-cell equation by the bicategorical coherence tactic.
`Ctx` stores the fixed data of one goal — source word, first object, and pinned
endpoints — and `slotStep` rewrites `cur` by a slot lemma whose sides are
pinned-endpoint `⊗≫` normal forms, keeping the surrounding word as canonical
`⊗≫` chains. Rewriting occurs in a constructed pinned slot
(`Pre ≫ x ≫ Post`) with bridging by `bicategory` and `congrArg`, not inside the
goal itself. -/

/-- Close a 2-cell equation by eliminating trivial endpoint transports via
`eqToHom_refl` / `eqToIso_refl` before bicategorical coherence. `eqToHom_refl`
handles arbitrary proofs `p : X = X`, not merely syntactic `rfl`, normalising
`eqToHom p = 𝟙` and `eqToIso p = Iso.refl` to expose identities such as
`eqToHom h ≫ η = η` for `bicategory`. Uses `-failIfUnchanged` to stay
proof-producing when no transport is present; exact proof checking via
`isDefEq` and expected-type hints ensures soundness. -/
def byBicategory (ty : Expr) : TacticM Expr := do
  let mv ← mkFreshExprSyntheticOpaqueMVar ty
  let stx ← `(tactic| simp -failIfUnchanged only [eqToHom_refl, eqToIso_refl] <;> bicategory)
  let gs ←
    try run mv.mvarId! (evalTactic stx)
    catch ex => throwError "interchange: coherence bridge failed.\n{ex.toMessageData}\ngoal: {ty}"
  unless gs.isEmpty do
    throwError "interchange: coherence bridge left goals open\ngoal: {ty}"
  instantiateMVars mv

/-- Fixed data for a goal: source word, first object, and pinned endpoints. -/
structure Ctx where
  /-- Source 1-cell atom word `w0 = flatten1 (homType.src)` — the atomic decomposition. -/
  w0 : Array Expr
  /-- First object `a0` of the goal's hom, extracted via `homObjs`. -/
  a0 : Expr
  /-- Pinned left endpoint `wStart : a0 ⟶ …` — original source 1-cell before replay. -/
  wStart : Expr
  /-- Pinned right endpoint `wStop : … ⟶ b` — original target 1-cell. -/
  wStop : Expr

/-- Rewrite `cur` by `rwPf`, whose two sides are a pinned-endpoint `⊗≫` slot,
keeping the surrounding word as canonical `⊗≫` chains. Rewriting occurs in a
constructed pinned slot `Pre ≫ x ≫ Post`: `cur` is bridged into that slot by
coherence, `rwPf` is applied under `congrArg`, and the new term is returned
together with the extended proof `Eq.trans`. Nothing is rewritten inside the
goal itself. -/
private def slotStep (C : Ctx) (cur pf : Expr) (preItems sufItems : Array Item)
    (sufWord0 : Array Expr) (rwPf : Expr)
    (bridge : Expr → TacticM Expr := byBicategory) : TacticM (Expr × Expr) := do
  let some (_, mid, mid') := (← whnfR (← inferType rwPf)).eq?
    | throwError "interchange: internal error, slot lemma is not an equation"
  let midTy ← inferType mid
  let some mhty ← homApp mid
    | throwError "interchange: internal error, slot is not a 2-cell"
  let midSrc := mhty.getArg! 2
  let midTgt := mhty.getArg! 3
  let (preWords, _) ← simulate C.w0 preItems
  let mut preBlks := #[]
  for i in [0:preItems.size] do
    preBlks := preBlks.push (← blockOf preWords[i]! C.a0 preItems[i]!)
  let (sufWords, _) ← simulate sufWord0 sufItems
  let mut sufBlks := #[]
  for i in [0:sufItems.size] do
    sufBlks := sufBlks.push (← blockOf sufWords[i]! C.a0 sufItems[i]!)
  let Pre ← chain C.wStart preBlks midSrc
  let Post ← chain midTgt sufBlks C.wStop
  let slot ← withLocalDeclD `x midTy fun xv => do
    let body ← mkAppM ``CategoryStruct.comp #[Pre, ← mkAppM ``CategoryStruct.comp #[xv, Post]]
    mkLambdaFVars #[xv] body
  let before := slot.beta #[mid]
  let bridgeTy ← mkEq cur before
  let h1 ←
    if ← withNewMCtxDepth (isDefEq cur before) then
      mkExpectedTypeHint (← mkEqRefl cur) bridgeTy
    else
      bridge bridgeTy
  let h2 ← mkCongrArg slot rwPf
  return (slot.beta #[mid'], ← mkAppM ``Eq.trans #[pf, ← mkAppM ``Eq.trans #[h1, h2]])

/-! ### Replay

Replays abstract `Step` moves as kernel-checked proof terms. A `Step.swap`
is replayed by `swap_blocks` with disjointness checked by `swapAdj`; a
`Step.cancel` is replayed by `cancel_block` with its inverse witness.
All rewrites go through `slotStep`, which bridges the current term into a
pinned endpoint slot by coherence and applies the slot lemma under
`congrArg`. -/

/-- Replay a list of moves as a real proof `start = result`. -/
def replay (C : Ctx) (start : Expr) (items₀ : Array Item) (steps : Array Step) :
    TacticM (Expr × Expr × Array Item) := do
  let mut cur := start
  let mut pf ← mkEqRefl start
  let mut items := items₀
  for st in steps do
    match st with
    | .swap p =>
        let x := items[p]!
        let y := items[p+1]!
        let some (fst, snd) := swapAdj x y
          | throwError "interchange: internal error, transposition of overlapping layers"
        let (lft, rgt, flipped) :=
          if y.pos ≥ x.pos + x.tgtW then (x, fst, false) else (fst, x, true)
        let (words, _) ← simulate C.w0 items
        let word := words[p]!
        let objs ← objsOf word C.a0
        let iA := lft.pos
        let iM := lft.pos + lft.srcW
        let iR := rgt.pos
        unless iM ≤ iR && iR + rgt.srcW ≤ word.size do
          throwError "interchange: internal error, bad interval layout"
        let A ← nest (word.extract 0 iA) objs[iA]!
        let M ← nest (word.extract iM iR) objs[iM]!
        let Z ← nest (word.extract (iR + rgt.srcW) word.size) objs[iR + rgt.srcW]!
        let base ← mkAppM ``swap_blocks #[A, lft.gen, M, rgt.gen, Z]
        let rwPf ← if flipped then mkAppM ``Eq.symm #[base] else pure base
        let wordAfter := word.extract 0 iA ++ lft.tgtAtoms ++ word.extract iM iR ++
          rgt.tgtAtoms ++ word.extract (iR + rgt.srcW) word.size
        let (cur', pf') ← slotStep C cur pf (items.extract 0 p) (items.extract (p+2) items.size)
          wordAfter rwPf
        cur := cur'; pf := pf'
        items := (items.set! p fst).set! (p+1) snd
    | .cancel p wit =>
        let x := items[p]!
        let y := items[p+1]!
        let (words, _) ← simulate C.w0 items
        let word := words[p]!
        let objs ← objsOf word C.a0
        let iA := x.pos
        let iZ := x.pos + x.srcW
        unless iZ ≤ word.size do
          throwError "interchange: internal error, bad interval layout"
        let A ← nest (word.extract 0 iA) objs[iA]!
        let Z ← nest (word.extract iZ word.size) objs[iZ]!
        let rwPf ←
          try mkAppM ``cancel_block #[A, x.gen, y.gen, wit, Z]
          catch ex =>
            throwError "interchange: could not build the cancellation slot.\n{ex.toMessageData}"
        let (cur', pf') ← slotStep C cur pf (items.extract 0 p) (items.extract (p+2) items.size)
          word rwPf
        cur := cur'; pf := pf'
        items := items.extract 0 p ++ items.extract (p+2) items.size
  return (cur, pf, items)

/-! ### Interchange driver

`runInterchange` is the meta-level driver that combines bounded recognized inverse-pair reduction,
permutation search, and kernel-checked replay into a single tactic execution.

* Coherence: all structural cells (associators, unitors) between layers are closed
  by the `bicategory` tactic via `byBicategory` bridges. Pinned-endpoint chains use
  `⊗≫` to allow Mathlib coherence to connect differing bracketings, with ordinary
  composition when boundaries are definitionally exact.

* Interchange: two adjacent layers whose strand intervals are disjoint commute via
  `swap_blocks` (proved from `whisker_exchange`). The word of layers modulo coherence
  and such swaps forms a Mazurkiewicz trace monoid.

* Inverse cancellation: an adjacent inverse pair cancels via `cancel_block`. Inverse
  recognition sees only `Iso.hom` / `Iso.inv` of one `Iso` (either order, up to
  `isDefEq`), definitionally equal identities, and `F.map₂`-lifted pairs where the
  inner pair is recursively recognized and lifted by `map₂_inv_pair`. Composite words
  cancel their exact reversals via `red_head` / `red_comp`.

* Bounded trace search: recognized inverse-pair deletions are followed by a
  fuel-limited search for disjoint adjacent transpositions matching the remaining
  generators. This supplies moves for proof replay, not an unbounded geodesic or
  completeness theorem for all bicategorical equations.

* Narrow failure boundary: the driver fails rather than guessing when an inverse pair is
  separated by a non-commuting layer, when invertibility is exhibited other than by the
  recognized `Iso.hom` / `Iso.inv`, `map₂`-lifted, or composite-reversal forms, when a
  generator equation such as naturality is needed, or when strand intervals overlap or nest.
  Coherence bridges that Mathlib cannot connect also cause failure. Every replay step
  produces a real proof term and the final term is type-checked against the goal.
-/

/-- Close a goal between 2-cells of a bicategory that holds up to *coherence, interchange and
cancellation of inverse pairs*, emitting a real proof term. Strictly stronger than Mathlib's
`bicategory`, which canonicalises the structural cells but leaves the generators in the order
given and cancels nothing.

Scope. Each side undergoes bounded recognized inverse-pair deletion, followed
by a fuel-limited search for disjoint adjacent transpositions matching the
remaining generators. A successful replay proves the original equation; failure
can also reflect the recognizer or fuel boundary, and does not refute it.
The tactic knows no other equations between generators: it will not use naturality, will not
rewrite `η ≫ η'` into a third generator, will not see invertibility that is not an `Iso.hom` /
`Iso.inv` pair of one iso, and will not swap two generators whose intervals overlap or nest
(which do not commute in general). Outside that class it fails with an explanatory message
rather than doing anything unsound. -/
private def runInterchange
    (collector : Expr → Array Expr → Array Expr → MetaM (Array Item)) : TacticM Unit :=
    withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := (← whnfR tgt).eq?
    | throwError "interchange: goal is not an equation of 2-cells"
  let some hty ← homApp lhs
    | throwError "interchange: goal is not an equation of 2-cells"
  let C : Ctx := { w0 := flatten1 (hty.getArg! 2), a0 := (← homObjs (hty.getArg! 2)).1,
                   wStart := hty.getArg! 2, wStop := hty.getArg! 3 }
  let la ← collector lhs #[] #[]
  let ra ← collector rhs #[] #[]
  let (la', stepsL) ← reduceWord la #[] la.size
  let (ra', stepsR) ← reduceWord ra #[] ra.size
  if la'.size != ra'.size then
    throwError "interchange: the two sides have different numbers of generators \
      ({la'.size} vs {ra'.size})"
  let fuel := 400
  let mut cands : Array (Array Step) := #[]
  for strict in #[true, false] do
    if let some t ← search ra' strict fuel la' 0 #[] then
      cands := cands.push t
  if cands.isEmpty then
    throwError "interchange: the two sides are not equal up to interchange (no sequence of \
      disjoint adjacent transpositions relates the two generator orders)"
  let mut final? : Option Expr := none
  let mut err? : Option Exception := none
  for tr in cands do
    if final?.isNone then
      let saved ← saveState
      try
        let (curL, pfL, _) ← replay C lhs la (stepsL ++ tr)
        let (curR, pfR, _) ← replay C rhs ra stepsR
        let bridge ← byBicategory (← mkEq curL curR)
        final? ← some <$>
          mkAppM ``Eq.trans #[pfL, ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``Eq.symm #[pfR]]]
      catch ex =>
        saved.restore
        err? := some ex
  let some final := final? | throw err?.get!
  unless ← isDefEq (← inferType final) tgt do
    throwError "interchange: internal error, constructed proof has the wrong type"
  goal.assign final

/-- `interchange` closes 2-cell equations up to bicategorical coherence,
disjoint-layer interchange (`whisker_exchange`) and inverse cancellation. Uses
true strand-interval collection via `collect`, bounded backtracking search for
trace equivalence, and kernel-checked replay via `swap_blocks`/`cancel_block`
and `byBicategory` bridges. -/
elab "interchange" : tactic => runInterchange collect

/-- Prove by the same trace search and exact coherence replay as `interchange`, while omitting
`eqToHom`/`eqToIso` endpoint transports from the search census.  The opt-in mode ignores
transport layers only for diagnostic and transport-heavy goals where transport sandwiches obscure
an otherwise ordinary interchange pasting, and proves only the collected generator-order statement
through the same proof-producing replay and coherence machinery (`swap_blocks`, `cancel_block`,
`byBicategory` bridges).  It does not claim equations beyond the implementation/reference: replay
constructs a proof of the original, unmodified goal and the final term is checked against that exact
type, so it cannot prove an invalid equation. -/
elab "interchange_transport" : tactic => runInterchange collectIgnoringTransports

end CategoryTheory.Interchange

end

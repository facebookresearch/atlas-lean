/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.LiStephensVariationGraph
public import Cslib.Algorithms.Lean.TimeM

/-!
# Li–Stephens recombination likelihood on variation graphs

Rosen, Eizenga and Paten compute a variation-graph Li–Stephens likelihood by retaining one graph
positional Burrows–Wheeler cursor per active left-maximal start, extending those cursors once per
query node, recovering consecutive class sizes from cumulative interval widths, and updating class
weights through two shared sums. The definitions below give that cached row algorithm over the
proved mosaic, class, interval-index, and mutation APIs.

`TimeM.time` uses the source's unit-cost cached-index model. A singleton query, an old-cursor
extension, a candidate visit in each of the sizing, shared-sum, and output passes, and each of three
tabulated within-node factor lookups cost one unit. Scalar ring arithmetic, list constructors, and
reading a returned cursor width are free. The factors `f_s`, `f_t`, and `switchCoeff` are computed
once per row and charged as tabulated lookups, matching the source's explicit memoization
assumption. Thus a transition from a row of `k` entries costs `4 * k + 7`, while initialization
costs three units. This is an event model, not Lean evaluation time or a word-RAM certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.LiStephensVariationGraphWanted

open Cslib.Algorithms.Lean (TimeM)
open Domains.Biology.PopulationGenetics.LiStephensVariationGraph
open Domains.Biology.PopulationGenetics.VariationGraphLiStephens
open Finset MathlibExt.Probability.InhomogeneousPathSums

variable {V ι I F : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The multiplicity represented by a half-open gPBWT interval.

Source: Rosen, Eizenga and Paten (2017), §2.4, Definition 5; this projection from the proved
`IntervalIndex` interface is defined here. -/
@[no_expose]
def intervalWidth {H : ι → List V} (idx : IntervalIndex H I) (c : I) : ℕ :=
  (idx.bounds c).2 - (idx.bounds c).1

/-- One active class in a cached indexed row, without correctness fields.

Source: Rosen, Eizenga and Paten (2017), §§2.3–2.4, active classes and cached search intervals; this
record representation is defined here. -/
structure IndexedEntry (I F : Type*) where
  /-- Start node of the left-maximal class. -/
  start : ℕ
  /-- Cached gPBWT cursor for that start. -/
  cursor : I
  /-- Multiplicity of the class. -/
  classSize : ℕ
  /-- Li–Stephens recurrence weight of the class. -/
  weight : F

/-- One row of the cached indexed algorithm, in increasing order of class start.

Source: Rosen, Eizenga and Paten (2017), §§2.3–2.4; the ordered list and cached total are defined
here to implement the source's active-row algorithm. -/
structure IndexedState (I F : Type*) where
  /-- Nonempty left-maximal classes retained by the row. -/
  entries : List (IndexedEntry I F)
  /-- Sum of `classSize * weight` over the retained entries. -/
  total : F

/-- The active starts retained by an indexed state.

Source: Rosen, Eizenga and Paten (2017), §2.3, Definition 4; this projection is defined here. -/
@[no_expose]
def IndexedState.activeStarts (state : IndexedState I F) : Finset ℕ :=
  (state.entries.map fun e => e.start).toFinset

/-- The first indexed row: one singleton query and the within-node initial weight.

Source: Rosen, Eizenga and Paten (2017), §2.3, Eq. (6), with the initial value implicit in
Supplementary Appendix B, Eq. (12); this executable row is defined here. -/
@[no_expose]
def initialIndexedState [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) : IndexedState I F :=
  let cursor := idx.single (h 0)
  let classSize := intervalWidth idx cursor
  let weight := (1 - ρ + (classSize : F) * ρ) ^ (len (h 0) - 1)
  if 0 < classSize then
    { entries := [{ start := 0, cursor, classSize, weight }]
      total := (classSize : F) * weight }
  else
    { entries := []
      total := 0 }

/-- An extended old cursor or the singleton cursor for the newly starting class.

Source: Rosen, Eizenga and Paten (2017), §2.4, the cached extension construction; old row values
are carried here so no table lookup is needed. -/
structure Candidate (I F : Type*) where
  /-- Candidate class start. -/
  start : ℕ
  /-- Extended or singleton gPBWT cursor. -/
  cursor : I
  /-- Class size in the preceding row, or zero for the new start. -/
  oldClassSize : ℕ
  /-- Class weight in the preceding row, absent for the new start. -/
  oldWeight : Option F

/-- A candidate annotated with the class size obtained from adjacent cumulative widths.

Source: Rosen, Eizenga and Paten (2017), §2.4, Claim 2; this record is defined here. -/
structure SizedCandidate (I F : Type*) extends Candidate I F where
  /-- Candidate class size in the new row. -/
  classSize : ℕ

/-- Right-extend every old cursor and append the already-computed singleton cursor.

Source: Rosen, Eizenga and Paten (2017), §2.4, `|A_{b-1}|` cached extensions and one singleton
query; the singleton is passed in so it is queried exactly once. -/
@[no_expose]
def extendCandidates {H : ι → List V} (h : ℕ → V) (idx : IntervalIndex H I)
    (b : ℕ) (state : IndexedState I F) (singleton : I) : List (Candidate I F) :=
  state.entries.map (fun entry =>
    { start := entry.start
      cursor := idx.extend entry.cursor (h (b + 1))
      oldClassSize := entry.classSize
      oldWeight := some entry.weight }) ++
    [{ start := b + 1
       cursor := singleton
       oldClassSize := 0
       oldWeight := none }]

/-- Convert cumulative interval widths to consecutive class sizes in one left-to-right pass.

Source: Rosen, Eizenga and Paten (2017), §2.4, Claim 2; the fused ordered pass is defined here. -/
@[no_expose]
def sizeCandidates {H : ι → List V} (idx : IntervalIndex H I) :
    ℕ → List (Candidate I F) → List (SizedCandidate I F)
  | _, [] => []
  | previousWidth, candidate :: candidates =>
      let width := intervalWidth idx candidate.cursor
      { toCandidate := candidate, classSize := width - previousWidth } ::
        sizeCandidates idx width candidates

/-- The two shared sums over old active classes, computed in one pass.

Source: Rosen, Eizenga and Paten (2017), §2.3, Eqs. (7)–(8); the fused pass is defined here. -/
@[no_expose]
def sharedSums [CommRing F] : List (SizedCandidate I F) → F × F
  | [] => (0, 0)
  | candidate :: candidates =>
      let sums := sharedSums candidates
      match candidate.oldWeight with
      | none => sums
      | some weight =>
          ((candidate.classSize : F) * weight + sums.1,
            ((candidate.oldClassSize : F) - candidate.classSize) * weight + sums.2)

/-- The new recurrence weight of one sized candidate from tabulated row factors.

Source: Rosen, Eizenga and Paten (2017), §2.3, Eqs. (6)–(8), and Supplementary Appendix B, p. 9.
The source's printed recurrence has a sign discrepancy and omits the switch contribution for the
new class; this definition follows the corrected proved `classWeight` recurrence. -/
@[no_expose]
def nextWeight [CommRing F] (ρ fs ft coeff A B : F) (candidate : SizedCandidate I F) : F :=
  let prior := match candidate.oldWeight with
    | none => 0
    | some weight => ft * weight
  ρ * fs * (A + B) + (1 - ρ) * (prior + coeff * A)

/-- Filter zero classes, evaluate retained weights, and accumulate the row total in one pass.

Source: Rosen, Eizenga and Paten (2017), §2.3, Eqs. (5)–(8); this fused pass is defined here. -/
@[no_expose]
def buildEntries [CommRing F] (ρ fs ft coeff A B : F) :
    List (SizedCandidate I F) → List (IndexedEntry I F) × F
  | [] => ([], 0)
  | candidate :: candidates =>
      let rest := buildEntries ρ fs ft coeff A B candidates
      if 0 < candidate.classSize then
        let weight := nextWeight ρ fs ft coeff A B candidate
        ({ start := candidate.start
           cursor := candidate.cursor
           classSize := candidate.classSize
           weight } :: rest.1,
          (candidate.classSize : F) * weight + rest.2)
      else rest

/-- One cached Li–Stephens row transition, using one singleton query, one extension per old entry,
three candidate passes, and one lookup of each tabulated within-node factor.

Source: Rosen, Eizenga and Paten (2017), §§2.3–2.4. The corrected new-class recurrence is derived
in the proved providers; the pass organization and event accounting are defined here. -/
@[no_expose]
def nextIndexedState [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) (b : ℕ)
    (state : IndexedState I F) : IndexedState I F :=
  let singleton := idx.single (h (b + 1))
  let candidates := sizeCandidates idx 0 (extendCandidates h idx b state singleton)
  let sums := sharedSums candidates
  let w := intervalWidth idx singleton
  let n := len (h (b + 1)) - 1
  let fs := (1 - ρ + (w : F) * ρ) ^ n
  let ft := (1 - ρ) ^ n
  let coeff := switchCoeff ρ w n
  let built := buildEntries ρ fs ft coeff sums.1 sums.2 candidates
  { entries := built.1
    total := built.2 }

/-- The cached indexed state after row `b`.

Source: Rosen, Eizenga and Paten (2017), §§2.3–2.4; this recursion implements increasing query
prefixes. -/
@[no_expose]
def runIndexedState [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) : ℕ → IndexedState I F
  | 0 => initialIndexedState H h len idx ρ
  | b + 1 => nextIndexedState H h len idx ρ b (runIndexedState H h len idx ρ b)

/-- The cached algorithm instrumented by an explicit unit event model.

A unit event is one interval query or extension, one candidate examined by the sizing,
shared-sum, or output pass, or one lookup of a tabulated within-node factor. The first row costs `3`
events. A transition from a row with `k` entries costs `4 * k + 7` events.

Source: Rosen, Eizenga and Paten (2017), §§2.3–2.4, including the memoized-factor assumption and
`O(n · m)` analysis. The exact event model and constants are derived here. -/
@[no_expose]
def runIndexedTimeM [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) : ℕ → TimeM ℕ (IndexedState I F)
  | 0 =>
      let state := initialIndexedState H h len idx ρ
      { ret := state, time := 3 }
  | b + 1 =>
      let previous := runIndexedTimeM H h len idx ρ b
      let next := nextIndexedState H h len idx ρ b previous.ret
      { ret := next
        time := previous.time + 4 * previous.ret.entries.length + 7 }

/-- The named indexed likelihood computation, scaled by `πc` once per base pair.

Source: Rosen, Eizenga and Paten (2017), §§2.2–2.4, Eqs. (2), (3), and (5); the cached executable
form and event annotation are defined here. -/
@[no_expose]
def indexedLikelihoodTimeM [Field F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (πr : F) (b : ℕ) : TimeM ℕ F :=
  let πc := stayProb (Fintype.card ι) πr
  let ρ := πr / πc
  let timedState := runIndexedTimeM H h len idx ρ b
  let bases := ∑ j ∈ range (b + 1), len (h j)
  { ret := πc ^ bases * timedState.ret.total
    time := timedState.time }

/-- Through node `b`, no cohort member visits any queried oriented node twice.

Source: Rosen, Eizenga and Paten (2017), §2.3, states `m ≤ |H|` without this restriction; the
single-visit condition is introduced here. -/
@[no_expose]
def SingleVisitThrough (H : ι → List V) (h : ℕ → V) (b : ℕ) : Prop :=
  ∀ j ≤ b, Set.InjOn Prod.fst (↑(positionsOn H (h j)) : Set (Pos H))

open scoped Classical in
/-- Section 2.5's mutation marginal for every normalized ancestral-path law, restricted to
nonoverlapping short substitutions, indels, and cycle alternatives.

Source: Rosen, Eizenga and Paten (2017), §2.5, Eq. (9); this proposition packages the proved PMF and
`LocalEdits` formulation. -/
@[no_expose]
def HasShortMutationMarginal (G : VariationGraph V) (p : G.Path) : Prop :=
  ∀ (r : PMF G.Path) (μ : G.Path → PMF G.Path) (k : ℕ)
      (sites : Set (G.Path × G.Path)),
    (∀ q, ¬ G.LocalEdits k sites q.val p.val → μ q p = 0) →
      r.bind μ p = ∑' q, μ q p * r q ∧
        r.bind μ p = ∑' q,
          if G.LocalEdits k sites q.val p.val then μ q p * r q else 0

/-- **Li–Stephens recombination likelihood on variation graphs.**

For a nonempty observed variation-graph prefix, a finite reference cohort, a semantic gPBWT
interval index, and a recombination weight `πr` with nonzero continuation weight, every cached row
has the true active starts, active cardinality, class sizes, class weights, and represented endpoint
sets. Consequently the named indexed computation returns the full mosaic likelihood with the
Supplement's initial condition, node-length factors, two shared sums, and final `πc` scaling.

Let `m = max_j |A_j|` through the prefix. In the unit-cost, tabulated-factor model documented above,
the computation takes at most `(b + 1) * (4 * m + 7)` events: uniformly
`O(n · (m + 1))`, and therefore the source's `O(n · m)` when active layers are nonempty.
Unconditionally, `m` is bounded by the largest number of reference occurrences of a queried node.
`SingleVisitThrough` is a sufficient condition for the article's additional `m ≤ |H|` assertion.
The mutation conjunct is Eq. (9) for every normalized ancestral-path prior and short local mutation
law.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", *Bioinformatics* 33 (2017), i118–i123,
https://doi.org/10.1093/bioinformatics/btx236, §§2.2–2.5, Eqs. (1)–(9), Definitions 1–5,
Claims 1–2, and Corollary 1; Supplementary Appendix A, p. 1 (`n` counts graph nodes), and
Appendix B, Eq. (12) and p. 9 (within-node factors and recurrence). Printed Eq. (6), and the
Supplement's formula for the new class, differ from the corrected recurrence proved by the
imported providers. The source does not prove the cached-row invariants, the event constant, the
occurrence bound, or the conditional cohort-size bound; those clauses are derived here. -/
public theorem_wanted liStephens_recombination_likelihood_on_variation_graphs
    (G : VariationGraph V) (C : ι → G.Path) (p : G.Path)
    (b : Fin p.val.length)
    (idx : IntervalIndex (fun i => (C i).val) I)
    (πr : ℝ) (hπc : stayProb (Fintype.card ι) πr ≠ 0) :
    let H := fun i => (C i).val
    let h := fun j : ℕ => p.val[j]?.getD p.val[b.val]
    let len := fun v : V × Bool => (G.label v.1).length
    let πc := stayProb (Fintype.card ι) πr
    let ρ := πr / πc
    let run := indexedLikelihoodTimeM H h len idx πr b.val
    let state := runIndexedState H h len idx ρ b.val
    let m := (range (b.val + 1)).sup fun j => (activeClasses H h j).card
    (∀ j ≤ b.val,
      let statej := runIndexedState H h len idx ρ j
      statej.activeStarts = activeClasses H h j ∧
      statej.entries.length = (activeClasses H h j).card ∧
      (∀ entry ∈ statej.entries,
        idx.entries entry.cursor =
          idx.entries (searchInterval H h idx entry.start (j - entry.start)) ∧
        entry.classSize = (classSet H h entry.start j).card ∧
        entry.weight = classWeight H h len ρ j entry.start)) ∧
    state.total = ∑ a ∈ activeClasses H h b.val,
      ((classSet H h a b.val).card : ℝ) * classWeight H h len ρ b.val a ∧
    run.ret = graphLikelihood G C p b πr ∧
    run.time ≤ (b.val + 1) * (4 * m + 7) ∧
    m ≤ (range (b.val + 1)).sup (fun j => (positionsOn H (h j)).card) ∧
    (SingleVisitThrough H h b.val → m ≤ Fintype.card ι) ∧
    HasShortMutationMarginal G p

end WantedExt.Biology.LiStephensVariationGraphWanted

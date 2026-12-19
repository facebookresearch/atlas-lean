/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# Flanking vertices and the vertex-side state automaton

Khan and Patro (Cuttlefish) compact the bidirected de Bruijn graph `G(S, k)` of a collection `S`
of DNA sequences by deciding, for each canonical `k`-mer, whether it ends a maximal unitig. This
module states that classification and the finite automaton that computes it.

The graph is the one of `Cslib.Bioinformatics.Assembly.BidirectedDeBruijn`: its vertices
(`vertices c k S`) are the canonical `k`-mers of the sequences of `S`, the smaller of a word and
its reverse complement `rc c`, and its edges (`edges c k S`) are the normalized signed darts of the
`(k + 1)`-mers that occur in `S`. A `k`-mer read in canonical orientation enters its vertex through
the front side and leaves it through the back side, and the other way round when it is read
reverse-complemented (`entrySide`, `exitSide`). So an edge is incident to the back side of the
vertex of its prefix when that prefix is canonical and to its front side otherwise, and to the
front side of the vertex of its suffix when that suffix is canonical and to its back side
otherwise (`IsIncident`, `Joins`, `sideEdges`). A sequence starts at the entry side of its first
`k`-mer and ends at the exit side of its last one; each such sentinel side gets one placeholder
edge `ε` (`epsCount`), and `degree` counts the edges of a side together with its `ε` edges.

A side `σ` of a vertex `v` satisfies the flanking conditions (`IsFlankingSide`) when it has more
than one incident edge, or exactly one, which joins it to a side with more than one incident edge;
an `ε` edge joins it to the side of the placeholder vertex that carries all of them, two for each
sequence of at least `k` letters. The vertex automaton (`vertexDFA`, a Mathlib `DFA`) has the states
`unvisited` and `visited f b`, with a side configuration on each side: `single a`, exactly one
distinct edge so far, extending the label by the base `a`; or `multi`, more than one distinct edge
or an `ε` edge. Its input symbols are the pairs of front and back extensions, `none` standing for
`ε`, that an occurrence of the `k`-mer sees (`occurrenceInput`). One pass over `S` (`stateTable`)
runs every vertex automaton on the inputs of its occurrences.

## Main results

For an ordered alphabet with a fixed-point-free complement involution `c` and odd order
`k = 2 n + 1`:

* `sideEdges_eq_image`, `card_sideEdges`, `card_sideEdges_le`, `card_sideEdges_le_four`: the edges
  at a side of a vertex are the extension edges `extEdge c v σ b`, one for each base `b` whose
  extension occurs, so a side has at most `|α|` edges, four for DNA;
* `degree_pos`: every side of a vertex has an edge or an `ε` edge;
* `stateTable_apply`: the single pass computes, for every word `v`, the final state of its
  automaton on the inputs of its occurrences (`finalState`);
* `finalState_mem_accept_iff`, `finalState_side_eq_single_iff`, `finalState_side_eq_multi_iff`:
  the final state of a word is visited exactly when the word is a vertex, and then a side is
  `single b` exactly when it has no `ε` edge and its only edge is the extension edge by `b`, and
  `multi` exactly when it has an `ε` edge or more than one edge;
* `isFlankingSide_iff`: the flanking conditions at a side are decided by the final state of the
  vertex and, for a `single b` side, by the final state of the neighbour side (`nbr`) that the
  extension edge by `b` leads to.

Over every alphabet with decidable equality:

* `step_comm`, `evalFrom_perm`, `eval_congr`: transitions commute, so the final state does not
  depend on the order in which occurrences are processed, and depends only on the set of input
  symbols seen; `evalFrom_unvisited` gives it explicitly (`summary`);
* `SideState.step_single_self`, `SideState.step_single_of_ne`, `SideState.step_multi`,
  `side_evalFrom_multi`: a `single a` side stays on the base `a` and moves to `multi` on any other
  symbol, and `multi` is absorbing;
* `card_sideState`, `card_vertexState`, `card_accept` and their DNA cases
  `card_sideState_dna`, `card_vertexState_dna`, `card_accept_dna`: for DNA there are `5` side
  configurations, `25` visited states and `26` states in all, so five bits encode a state and four
  do not (`exists_injective_fin_two_pow_five`, `not_exists_injective_fin_two_pow_four`).

## Notes

* Walks, unitigs and the second pass that outputs the maximal unitigs are not formalized: the
  flanking conditions are the definition `IsFlankingSide`, and no theorem relates them to the
  extension of unitigs.
* Odd order makes no `k`-mer its own reverse complement (`BidirectedDeBruijn.rc_ne_of_odd`), which
  the graph results use; the automaton results hold at every order.
* The minimal perfect hash, the bit-packed table, locks and threads are not formalized; the
  order-independence results are the property that the parallel pass relies on.

Source: J. Khan and R. Patro, "Cuttlefish: fast, parallel and low-memory compaction of de Bruijn
graphs from large-scale genome collections", *Bioinformatics* 37 (Supplement 1) (2021), i177–i186,
doi:10.1093/bioinformatics/btab309, PMC8275350: Section 3 (the bidirected de Bruijn graph and
sentinel sides), Section 4.2 (flanking vertices), Section 4.3 (the automaton), Section 4.4 (the
one-pass algorithm), Section 4.6 (computing the states), Section 4.7 (parallelization) and
Section 4.8 (bits per state).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.FlankingVertexAutomaton

section Automaton

variable {α : Type*}

/-- **Side configuration.** The configuration of one side of a vertex during the pass: `single a`,
exactly one distinct edge seen so far and no `ε` edge, extending the label of the vertex on that
side by the base `a`; or `multi`, more than one distinct edge or an `ε` edge.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (five configurations
per side). -/
inductive SideState (α : Type*) where
  | single (a : α)
  | multi
  deriving DecidableEq

/-- **Vertex state.** A state of the vertex automaton: the initial state `unvisited`, or
`visited f b` with the configurations `f` of the front side and `b` of the back side.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (the states
`Q = Q′ ∪ {q₀}`). -/
inductive VertexState (α : Type*) where
  | unvisited
  | visited (front back : SideState α)
  deriving DecidableEq

/-- **First configuration of a side.** The configuration of a side after its first input symbol:
`single a` for an extension by the base `a`, and `multi` for the `ε` symbol `none`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (transitions from the
unvisited state). -/
def SideState.init : Option α → SideState α
  | some a => .single a
  | none => .multi

/-- **Side transition.** The transition of a visited side on an input symbol: `single a` stays
`single a` on the base `a` and moves to `multi` on any other base or on `ε`; `multi` is absorbing.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Figure 2b
(transitions between the state classes). -/
def SideState.step [DecidableEq α] : SideState α → Option α → SideState α
  | .single a, some b => if a = b then .single a else .multi
  | _, _ => .multi

/-- **Vertex transition.** The transition function `δ` of the vertex automaton on an input pair
`(front, back)`: from `unvisited` each side takes its first configuration, and from `visited f b`
each side makes its own transition.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (transition function
`δ : Q × Σ′ → Q`, Figure 2b). -/
def step [DecidableEq α] : VertexState α → Option α × Option α → VertexState α
  | .unvisited, x => .visited (.init x.1) (.init x.2)
  | .visited f b, x => .visited (f.step x.1) (b.step x.2)

/-- **Vertex automaton.** The deterministic finite automaton `(Q, Σ′, δ, q₀, Q′)` of a vertex: input
symbols are the pairs `(front, back)` of extensions, `none` standing for `ε`; the transition
function is `step`, the initial state is `unvisited`, and the accept states are the visited states.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (the automaton model,
states, input symbols, initial and accept states). -/
def vertexDFA [DecidableEq α] : DFA (Option α × Option α) (VertexState α) where
  step := step
  start := .unvisited
  accept := {q | q ≠ .unvisited}

/-- **Configuration determined by side symbols.** The side configuration determined by the list of
symbols seen on a side: `single a` when the list starts with `some a` and all later symbols equal
`some a`, and `multi` otherwise.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (only the required
information per side). -/
def summary [DecidableEq α] : List (Option α) → SideState α
  | some a :: l => if ∀ x ∈ l, x = some a then .single a else .multi
  | _ => .multi

variable [DecidableEq α]

/-- **Single configuration of a symbol list.** Over an alphabet with decidable equality,
`summary l = single a` exactly when `l` is nonempty and every symbol of `l` is `some a`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (only the required
information per side). -/
theorem summary_eq_single_iff {l : List (Option α)} {a : α} :
    summary l = .single a ↔ l ≠ [] ∧ ∀ x ∈ l, x = some a := by
  match l with
  | [] => simp [summary]
  | none :: l => simp [summary]
  | some b :: l =>
    by_cases h : ∀ x ∈ l, x = some b
    · simp only [summary, ite_eq_left h, SideState.single.injEq, ne_eq, reduceCtorEq,
        not_false_eq_true, List.forall_mem_cons, Option.some.injEq, true_and]
      constructor
      · rintro rfl; exact ⟨rfl, h⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [summary, ite_eq_right h, ne_eq, reduceCtorEq, not_false_eq_true,
        List.forall_mem_cons, Option.some.injEq, true_and, false_iff, not_and]
      rintro rfl; exact h

/-- **Configurations depend on the symbol set.** Over an alphabet with decidable equality, two lists
of side symbols that are empty together and have the same members determine the same configuration.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3. -/
theorem summary_congr {l₁ l₂ : List (Option α)} (h₀ : l₁ = [] ↔ l₂ = [])
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : summary l₁ = summary l₂ := by
  have key : ∀ a, summary l₁ = .single a ↔ summary l₂ = .single a := fun a => by
    rw [summary_eq_single_iff, summary_eq_single_iff, ne_eq, ne_eq, h₀]
    simp only [h]
  cases e₁ : summary l₁ with
  | single a => exact ((key a).1 e₁).symm
  | multi =>
    cases e₂ : summary l₂ with
    | single b => simp [(key b).2 e₂] at e₁
    | multi => rfl

private theorem step_summary {l : List (Option α)} (hl : l ≠ []) (x : Option α) :
    (summary l).step x = summary (l ++ [x]) := by
  cases e : summary (l ++ [x]) with
  | single a =>
    obtain ⟨-, h⟩ := summary_eq_single_iff.1 e
    have hl' : summary l = .single a :=
      summary_eq_single_iff.2 ⟨hl, fun y hy => h y (List.mem_append_left _ hy)⟩
    rw [hl', h x (by simp)]
    simp [SideState.step]
  | multi =>
    cases e' : summary l with
    | multi => rfl
    | single a =>
      obtain ⟨-, h⟩ := summary_eq_single_iff.1 e'
      cases x with
      | none => rfl
      | some b =>
        by_cases hab : a = b
        · subst hab
          have : summary (l ++ [some a]) = .single a :=
            summary_eq_single_iff.2 ⟨by simp, fun y hy => by
              rcases List.mem_append.1 hy with hy | hy
              · exact h y hy
              · simpa using hy⟩
          rw [e] at this; cases this
        · simp [SideState.step, hab]

/-- **Final state of a vertex automaton.** Over an alphabet with decidable equality, the vertex
automaton started in `unvisited` ends, on a nonempty list `l` of input pairs, in the visited state
whose sides are the configurations determined by the front and the back symbols of `l`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Section 4.6 (the
computed final states). -/
theorem evalFrom_unvisited {l : List (Option α × Option α)} (hl : l ≠ []) :
    vertexDFA.evalFrom .unvisited l =
      .visited (summary (l.map Prod.fst)) (summary (l.map Prod.snd)) := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l x ih =>
    rw [DFA.evalFrom_append_singleton]
    rcases eq_or_ne l [] with rfl | hl'
    · obtain ⟨a, b⟩ := x
      cases a <;> cases b <;> simp [vertexDFA, step, SideState.init, summary]
    · rw [ih hl']
      simp only [vertexDFA, step, List.map_append, List.map_cons, List.map_nil]
      rw [step_summary (by simpa using hl'), step_summary (by simpa using hl')]

/-- **Absorbing multi configuration.** Over an alphabet with decidable equality, the configuration
`multi` stays `multi` on every input symbol.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Figure 2b. -/
theorem SideState.step_multi (x : Option α) : SideState.multi.step x = .multi := by
  cases x <;> rfl

/-- **Repeated base keeps a single configuration.** Over an alphabet with decidable equality, the
configuration `single a` stays `single a` on the base `a`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Figure 2b
(self-transition). -/
theorem SideState.step_single_self (a : α) : (SideState.single a).step (some a) = .single a := by
  simp [SideState.step]

/-- **Other symbol moves a single configuration to multi.** Over an alphabet with decidable
equality, the configuration `single a` moves to `multi` on every input symbol other than the base
`a`, including `ε`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Figure 2b. -/
theorem SideState.step_single_of_ne {a : α} {x : Option α} (h : x ≠ some a) :
    (SideState.single a).step x = .multi := by
  cases x with
  | none => rfl
  | some b =>
    have hab : a ≠ b := fun e => h (by rw [e])
    simp [SideState.step, hab]

/-- **Side transitions commute.** Over an alphabet with decidable equality, two side transitions on
the symbols `x` and `y` give the same configuration in either order.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Section 4.7
(order of processing). -/
theorem SideState.step_comm (s : SideState α) (x y : Option α) :
    (s.step x).step y = (s.step y).step x := by
  cases s with
  | multi => simp [SideState.step_multi]
  | single a =>
    by_cases hx : x = some a <;> by_cases hy : y = some a
    · rw [hx, hy]
    · rw [hx, SideState.step_single_self, SideState.step_single_of_ne hy, SideState.step_multi]
    · rw [hy, SideState.step_single_self, SideState.step_single_of_ne hx, SideState.step_multi]
    · rw [SideState.step_single_of_ne hx, SideState.step_single_of_ne hy, SideState.step_multi,
        SideState.step_multi]

/-- **First side symbols commute.** Over an alphabet with decidable equality, taking the first
configuration on `x` and then the transition on `y` gives the same configuration as the other order.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3. -/
theorem SideState.init_step_comm (x y : Option α) :
    (SideState.init x).step y = (SideState.init y).step x := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      by_cases hab : a = b
      · subst hab; rfl
      · simp [SideState.init, SideState.step, hab, Ne.symm hab]

/-- **Vertex transitions commute.** Over an alphabet with decidable equality, two transitions of the
vertex automaton on the input pairs `x` and `y` give the same state in either order.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Section 4.7
(order of processing). -/
theorem step_comm (q : VertexState α) (x y : Option α × Option α) :
    step (step q x) y = step (step q y) x := by
  cases q with
  | unvisited => simp only [step, SideState.init_step_comm]
  | visited f b => simp only [step, SideState.step_comm]

/-- **Order independence of the vertex automaton.** Over an alphabet with decidable equality, the
vertex automaton reaches the same state from any state `q` on two lists of input pairs that are
permutations of each other.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.7 (parallel computation
of the states). -/
theorem evalFrom_perm {l₁ l₂ : List (Option α × Option α)} (h : l₁.Perm l₂) (q : VertexState α) :
    vertexDFA.evalFrom q l₁ = vertexDFA.evalFrom q l₂ :=
  List.Perm.foldl_eq (rcomm := ⟨step_comm⟩) h q

/-- **Final state depends only on the symbols seen.** Over an alphabet with decidable equality, the
vertex automaton ends in the same state on two lists of input pairs with the same members, whatever
their order and multiplicities.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Section 4.7. -/
theorem eval_congr {l₁ l₂ : List (Option α × Option α)} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    vertexDFA.eval l₁ = vertexDFA.eval l₂ := by
  have hnil : l₁ = [] ↔ l₂ = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, h]
  rcases eq_or_ne l₁ [] with h₁ | h₁
  · rw [h₁, hnil.1 h₁]
  have h₂ : l₂ ≠ [] := fun e => h₁ (hnil.2 e)
  have hmap : ∀ f : Option α × Option α → Option α, ∀ y, y ∈ l₁.map f ↔ y ∈ l₂.map f :=
    fun f y => by simp only [List.mem_map, h]
  change vertexDFA.evalFrom .unvisited l₁ = vertexDFA.evalFrom .unvisited l₂
  rw [evalFrom_unvisited h₁, evalFrom_unvisited h₂,
    summary_congr (by simp [h₁, h₂]) (hmap Prod.fst),
    summary_congr (by simp [h₁, h₂]) (hmap Prod.snd)]

/-- **Accepted inputs of the vertex automaton.** Over an alphabet with decidable equality, the
vertex automaton ends in an accept state exactly on the nonempty lists of input pairs.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (accept states `Q′`).
-/
theorem eval_mem_accept_iff {l : List (Option α × Option α)} :
    vertexDFA.eval l ∈ vertexDFA.accept ↔ l ≠ [] := by
  rcases eq_or_ne l [] with rfl | hl
  · simp [DFA.eval, vertexDFA]
  · change vertexDFA.evalFrom .unvisited l ∈ vertexDFA.accept ↔ l ≠ []
    rw [evalFrom_unvisited hl]
    simp [vertexDFA, hl]

/-- **Side of a vertex.** The two sides of a vertex of a bidirected de Bruijn graph: `front` and
`back`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (front side and back
side of a vertex). -/
inductive Side where
  | front
  | back
  deriving DecidableEq

/-- **Symbol of a side.** The component of an input pair `(front, back)` that belongs to a side.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (input symbols
`(c₁, c₂)`). -/
def Side.pick : Side → Option α × Option α → Option α
  | .front, x => x.1
  | .back, x => x.2

/-- **Configuration of a side in a state.** The configuration of a side in a vertex state: none for
`unvisited`, and the front or back configuration of a visited state.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3. -/
def VertexState.side : VertexState α → Side → Option (SideState α)
  | .unvisited, _ => none
  | .visited f _, .front => some f
  | .visited _ b, .back => some b

/-- **Multi sides stay multi.** Over an alphabet with decidable equality, if a side is `multi` in a
state `q`, it is `multi` in the state the vertex automaton reaches from `q` on every list of input
pairs.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Figure 2b. -/
theorem side_evalFrom_multi {q : VertexState α} {σ : Side} (h : q.side σ = some .multi)
    (l : List (Option α × Option α)) : (vertexDFA.evalFrom q l).side σ = some .multi := by
  induction l generalizing q with
  | nil => exact h
  | cons x l ih =>
    apply ih
    cases q with
    | unvisited => simp [VertexState.side] at h
    | visited f b =>
      cases σ <;> simp only [VertexState.side, Option.some.injEq] at h <;> subst h <;>
        simp [vertexDFA, step, VertexState.side, SideState.step_multi]

/-- **Side configurations as optional bases.** The equivalence sending `single a` to `some a` and
`multi` to `none`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (five configurations
per side for DNA). -/
def SideState.equivOption : SideState α ≃ Option α where
  toFun
    | .single a => some a
    | .multi => none
  invFun
    | some a => .single a
    | none => .multi
  left_inv s := by cases s <;> rfl
  right_inv o := by cases o <;> rfl

/-- **Vertex states as optional configuration pairs.** The equivalence sending `unvisited` to `none`
and `visited f b` to `some (f, b)`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (25 configurations
and the unvisited state). -/
def VertexState.equivOption : VertexState α ≃ Option (SideState α × SideState α) where
  toFun
    | .unvisited => none
    | .visited f b => some (f, b)
  invFun
    | none => .unvisited
    | some (f, b) => .visited f b
  left_inv q := by cases q <;> rfl
  right_inv o := by rcases o with _ | ⟨f, b⟩ <;> rfl

/-- **Finitely many side configurations.** Over a finite alphabet there are finitely many side
configurations.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3. -/
instance [Fintype α] : Fintype (SideState α) := Fintype.ofEquiv _ SideState.equivOption.symm

/-- **Finitely many vertex states.** Over a finite alphabet there are finitely many vertex states.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3. -/
instance [Fintype α] : Fintype (VertexState α) := Fintype.ofEquiv _ VertexState.equivOption.symm

/-- **Decidable acceptance.** Over an alphabet with decidable equality, membership in the accept
states of the vertex automaton is decidable.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3. -/
instance : DecidablePred (· ∈ (vertexDFA (α := α)).accept) := fun q =>
  inferInstanceAs (Decidable (q ≠ .unvisited))

omit [DecidableEq α] in
/-- **Number of side configurations.** Over a finite alphabet, there are `|α| + 1` side
configurations.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (one configuration
per singleton edge and one for multiple or `ε` edges). -/
theorem card_sideState [Fintype α] : Fintype.card (SideState α) = Fintype.card α + 1 := by
  rw [Fintype.card_congr SideState.equivOption, Fintype.card_option]

omit [DecidableEq α] in
/-- **Number of vertex states.** Over a finite alphabet, there are `(|α| + 1) ^ 2 + 1` vertex
states.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (`|Q| = 5 × 5 + 1`
for DNA). -/
theorem card_vertexState [Fintype α] :
    Fintype.card (VertexState α) = (Fintype.card α + 1) ^ 2 + 1 := by
  rw [Fintype.card_congr VertexState.equivOption, Fintype.card_option, Fintype.card_prod,
    card_sideState, sq]

/-- **Number of accept states.** Over a finite alphabet with decidable equality, the vertex
automaton has `(|α| + 1) ^ 2` accept states.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (accept states `Q′`).
-/
theorem card_accept [Fintype α] :
    (Finset.univ.filter (· ∈ (vertexDFA (α := α)).accept)).card = (Fintype.card α + 1) ^ 2 := by
  have : Finset.univ.filter (· ∈ (vertexDFA (α := α)).accept) = Finset.univ.erase .unvisited := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => h, fun h => h⟩
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vertexState]
  simp

/-- **Twenty-six DNA vertex states.** Over the DNA alphabet `Fin 4` there are `26` vertex states.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (`|Q| = 26`). -/
theorem card_vertexState_dna : Fintype.card (VertexState (Fin 4)) = 26 := by
  norm_num [card_vertexState, Fintype.card_fin]

/-- **Five DNA side configurations.** Over the DNA alphabet `Fin 4` there are `5` side
configurations.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (five configurations
per side). -/
theorem card_sideState_dna : Fintype.card (SideState (Fin 4)) = 5 := by
  norm_num [card_sideState, Fintype.card_fin]

/-- **Twenty-five DNA accept states.** Over the DNA alphabet `Fin 4` the vertex automaton has `25`
accept states.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (the `25`
configurations `Q′`). -/
theorem card_accept_dna :
    (Finset.univ.filter (· ∈ (vertexDFA (α := Fin 4)).accept)).card = 25 := by
  norm_num [card_accept, Fintype.card_fin]

/-- **Five bits encode a DNA vertex state.** There is an injective map from the DNA vertex states to
`Fin (2 ^ 5)`, so five bits encode a state.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.8 (`⌈log₂ 26⌉ = 5` bits
per state). -/
theorem exists_injective_fin_two_pow_five :
    ∃ f : VertexState (Fin 4) → Fin (2 ^ 5), Function.Injective f := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := VertexState (Fin 4))
    (β := Fin (2 ^ 5)) (by rw [card_vertexState_dna, Fintype.card_fin]; norm_num)
  exact ⟨f, f.injective⟩

/-- **Four bits do not encode a DNA vertex state.** There is no injective map from the DNA vertex
states to `Fin (2 ^ 4)`, so at least five bits are needed to encode a state.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.8 (at least
`⌈log₂ 26⌉ = 5` bits are necessary). -/
theorem not_exists_injective_fin_two_pow_four :
    ¬ ∃ f : VertexState (Fin 4) → Fin (2 ^ 4), Function.Injective f := by
  rintro ⟨f, hf⟩
  have := Fintype.card_le_of_injective f hf
  rw [card_vertexState_dna, Fintype.card_fin] at this
  norm_num at this

end Automaton

section Graph

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers kmerEdge)
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (rc rc_rc signed decode_signed Endpt Dart
  toggle normal windowDart windowDart_rc normal_flip edges mem_edges vertices mem_vertices
  dnaComplement dnaComplement_involutive dnaComplement_ne)

variable {α : Type*} [LinearOrder α]

/-- **Exit side.** The side through which a walk reading the oriented `k`-mer with signed form `p`
leaves its vertex: the back side when the `k`-mer is canonical (strand bit `false`), the front side
otherwise.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (incidence sides of an
edge). -/
def exitSide (p : Endpt α) : Side := if (ofLex p).2 then .front else .back

/-- **Entry side.** The side through which a walk reading the oriented `k`-mer with signed form `p`
enters its vertex: the front side when the `k`-mer is canonical (strand bit `false`), the back side
otherwise.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (incidence sides of an
edge). -/
def entrySide (p : Endpt α) : Side := if (ofLex p).2 then .back else .front

/-- **Edge incident to a side.** The dart `d` is incident to the side `σ` of the vertex `v`: its
first slot leaves `v` through `σ`, or its second slot enters `v` through `σ`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (an edge
`(u, s_u, v, s_v)` is incident to one side of each endpoint). -/
def IsIncident (d : Dart α) (v : List α) (σ : Side) : Prop :=
  ((ofLex (ofLex d).1).1 = v ∧ exitSide (ofLex d).1 = σ) ∨
    ((ofLex (ofLex d).2).1 = v ∧ entrySide (ofLex d).2 = σ)

/-- **Decidable incidence.** On an ordered alphabet, incidence of a dart to a side is decidable.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3. -/
instance (d : Dart α) (v : List α) (σ : Side) : Decidable (IsIncident d v σ) := by
  unfold IsIncident; infer_instance

/-- **Edge joining two sides.** The dart `d` joins the side `σ` of `v` to the side `τ` of `u`: one
slot is at `(v, σ)` and the other at `(u, τ)`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (an edge as a 4-tuple
`(u, s_u, v, s_v)`). -/
def Joins (d : Dart α) (v : List α) (σ : Side) (u : List α) (τ : Side) : Prop :=
  ((ofLex (ofLex d).1).1 = v ∧ exitSide (ofLex d).1 = σ ∧
      (ofLex (ofLex d).2).1 = u ∧ entrySide (ofLex d).2 = τ) ∨
    ((ofLex (ofLex d).2).1 = v ∧ entrySide (ofLex d).2 = σ ∧
      (ofLex (ofLex d).1).1 = u ∧ exitSide (ofLex d).1 = τ)

/-- **Decidable joining.** On an ordered alphabet, whether a dart joins two sides is decidable.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3. -/
instance (d : Dart α) (v : List α) (σ : Side) (u : List α) (τ : Side) :
    Decidable (Joins d v σ u τ) := by
  unfold Joins; infer_instance

/-- **Edges at a side.** The edges of the bidirected de Bruijn graph `G(S, k)` that are incident to
the side `σ` of `v`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 and Section 4.2
(adjacency information of the sides). -/
def sideEdges (c : α → α) (k : ℕ) (S : List (List α)) (v : List α) (σ : Side) :
    Finset (Dart α) :=
  (edges c k S).toFinset.filter (IsIncident · v σ)

/-- **Start sentinel side.** The vertex and side at which a sequence `s` of at least `k` letters
starts: the entry side of its first `k`-mer.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (sentinel vertices and
sentinel sides). -/
def startSide (c : α → α) (k : ℕ) (s : List α) : List α × Side :=
  ((ofLex (signed c (s.take k))).1, entrySide (signed c (s.take k)))

/-- **End sentinel side.** The vertex and side at which a sequence `s` of at least `k` letters ends:
the exit side of its last `k`-mer.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (sentinel vertices and
sentinel sides). -/
def endSide (c : α → α) (k : ℕ) (s : List α) : List α × Side :=
  ((ofLex (signed c (s.drop (s.length - k)))).1, exitSide (signed c (s.drop (s.length - k))))

/-- **Placeholder edges at a side.** The number of `ε` edges at the side `σ` of `v`: one for each
sequence of `S` of length at least `k` that starts at `(v, σ)` and one for each that ends there.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (each sequence `s` is
treated as `ε · s · ε`; `2 |S|` edges join the placeholder vertex). -/
def epsCount (c : α → α) (k : ℕ) (S : List (List α)) (v : List α) (σ : Side) : ℕ :=
  S.countP (fun s => decide (k ≤ s.length ∧ startSide c k s = (v, σ))) +
    S.countP (fun s => decide (k ≤ s.length ∧ endSide c k s = (v, σ)))

/-- **Side degree counting placeholder edges.** The number of edges incident to the side `σ` of `v`,
its `ε` edges included.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 and Section 4.2. -/
def degree (c : α → α) (k : ℕ) (S : List (List α)) (v : List α) (σ : Side) : ℕ :=
  (sideEdges c k S v σ).card + epsCount c k S v σ

/-- **Flanking conditions at a side.** The side `σ` of `v` meets one of the two conditions that each
prevent a unitig ending at `v` from being continued through `σ`: it has more than one incident edge,
counting `ε` edges; or it has exactly one, which joins it to a side with more than one incident
edge. A single `ε` edge joins `σ` to the side of the placeholder vertex that carries all of them,
two for each sequence of at least `k` letters, so it meets the second condition.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 (cases (i) and (ii)
for a flanking vertex). -/
def IsFlankingSide (c : α → α) (k : ℕ) (S : List (List α)) (v : List α) (σ : Side) : Prop :=
  1 < degree c k S v σ ∨ (degree c k S v σ = 1 ∧
    ∀ d ∈ sideEdges c k S v σ, ∀ u τ, Joins d v σ u τ → 1 < degree c k S u τ)

/-- **Extension window.** The `(k + 1)`-mer that extends the label `v` by the base `a` on a side:
`a :: v` on the front and `v ++ [a]` on the back.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 and Section 4.3 (one
edge per base on each side). -/
def extWindow (v : List α) : Side → α → List α
  | .front, a => a :: v
  | .back, b => v ++ [b]

/-- **Extension edge.** The normalized dart of the extension window of `v` by `b` on the side `σ`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (a singleton side
records which of the four edges it has). -/
def extEdge (c : α → α) (v : List α) (σ : Side) (b : α) : Dart α :=
  normal (windowDart c (extWindow v σ b))

/-- **Neighbour side of an extension.** The vertex and side at the other end of the extension edge
of `v` by the base `b` on the side `σ`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 (the side `s_u` in
case (ii)). -/
def nbr (c : α → α) (v : List α) : Side → α → List α × Side
  | .front, a => ((ofLex (signed c (a :: v).dropLast)).1, exitSide (signed c (a :: v).dropLast))
  | .back, b => ((ofLex (signed c (v ++ [b]).tail)).1, entrySide (signed c (v ++ [b]).tail))

/-- **Input symbol of an occurrence.** The input pair `(front, back)` that the occurrence of the
`k`-mer at position `i` of `s` gives its vertex: the preceding and following letters (`none` at an
end of `s`) when the `k`-mer is canonical, and the complements of the following and preceding
letters when it is read reverse-complemented.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (input symbols) and
Section 4.6 (Compute-States). -/
def occurrenceInput (c : α → α) (k : ℕ) (s : List α) (i : ℕ) : Option α × Option α :=
  if (ofLex (signed c ((s.drop i).take k))).2 then
    (s[i + k]?.map c, (s.take i).getLast?.map c)
  else ((s.take i).getLast?, s[i + k]?)

/-- **Records of one pass.** The list, in order, of all `k`-mer occurrences of the sequences of `S`,
each as its vertex together with its input pair.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.4 and Section 4.6 (one
implicit traversal of `G(S, k)`). -/
def passRecords (c : α → α) (k : ℕ) (S : List (List α)) :
    List (List α × (Option α × Option α)) :=
  S.flatMap fun s => (List.range (s.length + 1 - k)).map fun i =>
    ((ofLex (signed c ((s.drop i).take k))).1, occurrenceInput c k s i)

/-- **Inputs of a vertex.** The input pairs, in pass order, of the occurrences whose vertex is `v`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.6. -/
def passInputs (c : α → α) (k : ℕ) (S : List (List α)) (v : List α) :
    List (Option α × Option α) :=
  ((passRecords c k S).filter fun r => decide (r.1 = v)).map Prod.snd

/-- **Final state of a vertex.** The state that the vertex automaton reaches on the inputs of the
occurrences of `v`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.4 and Section 4.6 (the
computed final states). -/
def finalState (c : α → α) (k : ℕ) (S : List (List α)) (v : List α) : VertexState α :=
  vertexDFA.eval (passInputs c k S v)

/-- **State table update.** Process one occurrence record: make the transition of its vertex's
automaton in the state table and leave the other entries unchanged.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.6 (Compute-States with
the buckets table). -/
def tableStep (t : List α → VertexState α) (r : List α × (Option α × Option α)) :
    List α → VertexState α :=
  Function.update t r.1 (vertexDFA.step (t r.1) r.2)

/-- **State table after one pass.** The state table after one pass over `S`, starting with every
vertex unvisited.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.4 and Section 4.6. -/
def stateTable (c : α → α) (k : ℕ) (S : List (List α)) : List α → VertexState α :=
  (passRecords c k S).foldl tableStep fun _ => vertexDFA.start

/-! ### Proofs -/

private theorem foldl_tableStep (L : List (List α × (Option α × Option α)))
    (t : List α → VertexState α) (v : List α) :
    L.foldl tableStep t v =
      vertexDFA.evalFrom (t v) ((L.filter fun r => decide (r.1 = v)).map Prod.snd) := by
  induction L generalizing t with
  | nil => rfl
  | cons r L ih =>
    rw [List.foldl_cons, ih]
    by_cases h : r.1 = v
    · subst h
      simp [tableStep, DFA.evalFrom]
    · simp [tableStep, Function.update_of_ne (Ne.symm h), h]

/-- **One pass computes every final state.** On an ordered alphabet, the state table after one pass
over `S` holds at every word `v` the final state of `v`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.4 and Section 4.6. -/
theorem stateTable_apply (c : α → α) (k : ℕ) (S : List (List α)) (v : List α) :
    stateTable c k S v = finalState c k S v := by
  rw [stateTable, foldl_tableStep]
  rfl

/-- **Inputs of a vertex are occurrence inputs.** On an ordered alphabet, an input pair belongs to
the inputs of `v` exactly when it is the input pair of an occurrence of a `k`-mer of a sequence of
`S` whose canonical form is `v`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.6. -/
theorem mem_passInputs {c : α → α} {k : ℕ} {S : List (List α)} {v : List α}
    {x : Option α × Option α} :
    x ∈ passInputs c k S v ↔ ∃ s ∈ S, ∃ i, i + k ≤ s.length ∧
      (ofLex (signed c ((s.drop i).take k))).1 = v ∧ occurrenceInput c k s i = x := by
  simp only [passInputs, passRecords, List.mem_map, List.mem_filter, List.mem_flatMap,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨⟨s, hs, i, hi, rfl⟩, hv⟩, rfl⟩
    exact ⟨s, hs, i, by omega, hv, rfl⟩
  · rintro ⟨s, hs, i, hi, hv, rfl⟩
    exact ⟨_, ⟨⟨s, hs, i, by omega, rfl⟩, hv⟩, rfl⟩

private theorem signed_cases (c : α → α) (w : List α) :
    (signed c w = toLex (w, false)) ∨ (signed c w = toLex (rc c w, true)) := by
  unfold signed; split <;> simp

private theorem signed_fst_signed {c : α → α} (hc : Function.Involutive c) (w : List α) :
    signed c (ofLex (signed c w)).1 = toLex ((ofLex (signed c w)).1, false) := by
  unfold signed
  by_cases h : w ≤ rc c w
  · simp [h]
  · have : rc c w ≤ rc c (rc c w) := by rw [rc_rc hc]; exact le_of_lt (not_le.mp h)
    simp [h, this]

private theorem length_signed_fst (c : α → α) (w : List α) :
    (ofLex (signed c w)).1.length = w.length := by
  unfold signed; split <;> simp [rc]

/-- **Vertices are canonical.** On an ordered alphabet with an involutive complement `c`, every
vertex of `G(S, k)` is a `k`-mer in canonical form: its signed form has strand bit `false`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 3 (vertices are canonical
`k`-mers). -/
theorem vertex_canonical {c : α → α} (hc : Function.Involutive c) {k : ℕ} {S : List (List α)}
    {v : List α} (hv : v ∈ vertices c k S) : signed c v = toLex (v, false) ∧ v.length = k := by
  obtain ⟨r, -, w, hw, rfl⟩ := mem_vertices.mp hv
  refine ⟨signed_fst_signed hc w, ?_⟩
  rw [length_signed_fst]
  exact (Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.mem_kmers_iff.mp hw).1

omit [LinearOrder α] in
private theorem rc_cons' (c : α → α) (a : α) (x : List α) : rc c (a :: x) = rc c x ++ [c a] := by
  simp [rc]

omit [LinearOrder α] in
private theorem rc_concat' (c : α → α) (b : α) (x : List α) : rc c (x ++ [b]) = c b :: rc c x := by
  simp [rc]

private theorem normal_windowDart_rc {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {w : List α} {n : ℕ} (hw : w.length = 2 * n + 2) :
    normal (windowDart c (rc c w)) = normal (windowDart c w) := by
  rw [windowDart_rc hc hf hw, normal_flip]

omit [LinearOrder α] in
private theorem take_add_one_drop {s : List α} {i k : ℕ} (h : i + k < s.length) :
    (s.drop i).take (k + 1) = (s.drop i).take k ++ [s[i + k]] := by
  rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h]
  rfl

omit [LinearOrder α] in
private theorem drop_pred_take {s : List α} {i k : ℕ} (h0 : 0 < i) (h : i + k ≤ s.length) :
    (s.drop (i - 1)).take (k + 1) = s[i - 1] :: (s.drop i).take k := by
  rw [List.drop_eq_getElem_cons (by omega), Nat.sub_add_cancel h0, List.take_succ_cons]

omit [LinearOrder α] in
private theorem getLast?_take_pos {s : List α} {i : ℕ} (h0 : 0 < i) (h : i ≤ s.length) :
    (s.take i).getLast? = some s[i - 1] := by
  rw [List.getLast?_take, ite_eq_right (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

private theorem window_edge {c : α → α} {k : ℕ} {S : List (List α)} {s : List α} (hs : s ∈ S)
    {j : ℕ} (h : j + (k + 1) ≤ s.length) :
    normal (windowDart c ((s.drop j).take (k + 1))) ∈ edges c k S :=
  mem_edges.2 ⟨s, hs, _, List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩, rfl⟩

omit [LinearOrder α] in
private theorem toggle_fst (p : Endpt α) : (ofLex (toggle p)).1 = (ofLex p).1 := rfl

omit [LinearOrder α] in
private theorem exitSide_toggle (p : Endpt α) : exitSide (toggle p) = entrySide p := by
  unfold exitSide entrySide toggle
  cases (ofLex p).2 <;> rfl

omit [LinearOrder α] in
private theorem entrySide_toggle (p : Endpt α) : entrySide (toggle p) = exitSide p := by
  unfold exitSide entrySide toggle
  cases (ofLex p).2 <;> rfl

omit [LinearOrder α] in
private theorem flip_slots (d : Dart α) :
    (ofLex (Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.flip d)).1 = toggle (ofLex d).2 ∧
      (ofLex (Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.flip d)).2 = toggle (ofLex d).1 :=
  ⟨rfl, rfl⟩

private theorem isIncident_normal (d : Dart α) (v : List α) (σ : Side) :
    IsIncident (normal d) v σ ↔ IsIncident d v σ := by
  rcases min_choice d (Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.flip d) with h | h <;>
    rw [normal, h]
  simp only [IsIncident, (flip_slots d).1, (flip_slots d).2, toggle_fst, exitSide_toggle,
    entrySide_toggle]
  exact Or.comm

private theorem joins_normal (d : Dart α) (v : List α) (σ : Side) (u : List α) (τ : Side) :
    Joins (normal d) v σ u τ ↔ Joins d v σ u τ := by
  rcases min_choice d (Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.flip d) with h | h <;>
    rw [normal, h]
  simp only [Joins, (flip_slots d).1, (flip_slots d).2, toggle_fst, exitSide_toggle,
    entrySide_toggle]
  exact Or.comm

private theorem occ_pick_none {c : α → α} {k : ℕ} (hk : 0 < k) {s v : List α} {i : ℕ}
    (hi : i + k ≤ s.length) (hx : (ofLex (signed c ((s.drop i).take k))).1 = v) {σ : Side}
    (h : σ.pick (occurrenceInput c k s i) = none) :
    startSide c k s = (v, σ) ∨ endSide c k s = (v, σ) := by
  have hz : i = 0 → s.take k = (s.drop i).take k := fun h0 => by rw [h0, List.drop_zero]
  have he : s.length ≤ i + k → s.drop (s.length - k) = (s.drop i).take k := fun h1 => by
    rw [show s.length - k = i by omega, List.take_of_length_le (by simp; omega)]
  have hne : s ≠ [] := by rintro rfl; simp at hi; omega
  unfold occurrenceInput at h
  rcases signed_cases c ((s.drop i).take k) with hs | hs <;> rw [hs] at hx h <;>
    simp only [ofLex_toLex] at hx h <;> subst hx <;> cases σ <;>
    simp only [Side.pick, Bool.false_eq_true, ite_false, ite_true, Option.map_eq_none_iff,
      List.getLast?_eq_none_iff, List.take_eq_nil_iff, List.getElem?_eq_none_iff] at h
  · left
    rw [startSide, hz (h.resolve_right hne), hs]
    simp [entrySide]
  · right
    rw [endSide, he h, hs]
    simp [exitSide]
  · right
    rw [endSide, he h, hs]
    simp [exitSide]
  · left
    rw [startSide, hz (h.resolve_right hne), hs]
    simp [entrySide]

private theorem occ_pick_some {c : α → α} (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a)
    {n : ℕ} {S : List (List α)} {s v : List α} (hs : s ∈ S) {i : ℕ}
    (hi : i + (2 * n + 1) ≤ s.length)
    (hx : (ofLex (signed c ((s.drop i).take (2 * n + 1)))).1 = v) {σ : Side} {b : α}
    (h : σ.pick (occurrenceInput c (2 * n + 1) s i) = some b) :
    extEdge c v σ b ∈ edges c (2 * n + 1) S := by
  have hlen : ((s.drop i).take (2 * n + 1)).length = 2 * n + 1 := by simp; omega
  unfold occurrenceInput at h
  rcases signed_cases c ((s.drop i).take (2 * n + 1)) with hs' | hs' <;> rw [hs'] at hx h <;>
    simp only [ofLex_toLex] at hx h <;> subst hx <;> cases σ <;>
    simp only [Side.pick, Bool.false_eq_true, ite_false, ite_true] at h
  · -- canonical occurrence, front: the preceding letter
    have h0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp at h
      · exact h0
    rw [getLast?_take_pos h0 (by omega), Option.some.injEq] at h
    subst h
    have := window_edge (c := c) hs (j := i - 1) (k := 2 * n + 1) (by omega)
    rwa [drop_pred_take h0 hi] at this
  · -- canonical occurrence, back: the following letter
    have hlt : i + (2 * n + 1) < s.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at h
      cases h
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h
    subst h
    have := window_edge (c := c) hs (j := i) (k := 2 * n + 1) (by omega)
    rwa [take_add_one_drop hlt] at this
  · -- reversed occurrence, front: the complement of the following letter
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 h
    have hlt : i + (2 * n + 1) < s.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hb₀
      cases hb₀
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hb₀
    subst hb₀
    have := window_edge (c := c) hs (j := i) (k := 2 * n + 1) (by omega)
    rw [take_add_one_drop hlt, ← normal_windowDart_rc hc hf (n := n) (by simp [hlen]),
      rc_concat'] at this
    exact this
  · -- reversed occurrence, back: the complement of the preceding letter
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 h
    have h0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp at ha₀
      · exact h0
    rw [getLast?_take_pos h0 (by omega), Option.some.injEq] at ha₀
    subst ha₀
    have := window_edge (c := c) hs (j := i - 1) (k := 2 * n + 1) (by omega)
    rw [drop_pred_take h0 hi, ← normal_windowDart_rc hc hf (n := n) (by simp [hlen]),
      rc_cons'] at this
    exact this

private theorem pick_mem {c : α → α} {k : ℕ} {S : List (List α)} {s : List α} (hs : s ∈ S)
    {i : ℕ} (hi : i + k ≤ s.length) {σ : Side} :
    σ.pick (occurrenceInput c k s i) ∈
      (passInputs c k S (ofLex (signed c ((s.drop i).take k))).1).map σ.pick :=
  List.mem_map.2 ⟨_, mem_passInputs.2 ⟨s, hs, i, hi, rfl, rfl⟩, rfl⟩

private theorem exists_pick_of_isIncident {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {n : ℕ} {S : List (List α)} {v : List α} {d : Dart α}
    (hd : d ∈ edges c (2 * n + 1) S) {σ : Side} (hI : IsIncident d v σ) :
    ∃ b, d = extEdge c v σ b ∧ some b ∈ (passInputs c (2 * n + 1) S v).map σ.pick := by
  obtain ⟨s, hs, w, hw, rfl⟩ := mem_edges.mp hd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
  rw [List.mem_range] at hj
  rw [isIncident_normal] at hI
  have h1 : j + (2 * n + 1) < s.length := by omega
  have hw1 : (s.drop j).take (2 * n + 1 + 1) =
      (s.drop j).take (2 * n + 1) ++ [s[j + (2 * n + 1)]] :=
    take_add_one_drop h1
  have hw2 : (s.drop j).take (2 * n + 1 + 1) = s[j] :: (s.drop (j + 1)).take (2 * n + 1) := by
    simpa using drop_pred_take (s := s) (i := j + 1) (k := 2 * n + 1) (by omega) (by omega)
  have hlen : ((s.drop j).take (2 * n + 1 + 1)).length = 2 * n + 2 := by simp; omega
  simp only [IsIncident, windowDart, kmerEdge, ofLex_toLex] at hI
  rcases hI with ⟨hv, hσ⟩ | ⟨hv, hσ⟩
  · -- the prefix of the window is the occurrence at `j`
    rw [hw1, List.dropLast_concat] at hv hσ
    have hm := pick_mem (c := c) (σ := σ) hs (i := j) (k := 2 * n + 1) (by omega)
    rw [hv] at hm
    unfold occurrenceInput at hm
    rcases signed_cases c ((s.drop j).take (2 * n + 1)) with hs' | hs' <;>
      rw [hs'] at hv hσ hm <;> simp only [ofLex_toLex] at hv hσ hm <;> subst hv <;>
      simp only [exitSide, ofLex_toLex, Bool.false_eq_true, ↓reduceIte] at hσ <;> subst hσ <;>
      simp only [Side.pick, Bool.false_eq_true, ite_false, ite_true,
        List.getElem?_eq_getElem h1, Option.map_some] at hm
    · exact ⟨_, by rw [hw1]; rfl, hm⟩
    · refine ⟨_, ?_, hm⟩
      simp only [extEdge, extWindow]
      rw [← rc_concat', normal_windowDart_rc hc hf (n := n) (by simp; omega), hw1]
  · -- the suffix of the window is the occurrence at `j + 1`
    rw [hw2, List.tail_cons] at hv hσ
    have hm := pick_mem (c := c) (σ := σ) hs (i := j + 1) (k := 2 * n + 1) (by omega)
    rw [hv] at hm
    unfold occurrenceInput at hm
    rw [getLast?_take_pos (by omega) (by omega)] at hm
    rcases signed_cases c ((s.drop (j + 1)).take (2 * n + 1)) with hs' | hs' <;>
      rw [hs'] at hv hσ hm <;> simp only [ofLex_toLex] at hv hσ hm <;> subst hv <;>
      simp only [entrySide, ofLex_toLex, Bool.false_eq_true, ↓reduceIte] at hσ <;> subst hσ <;>
      simp only [Side.pick, Bool.false_eq_true, ite_false, ite_true, Option.map_some,
        Nat.add_sub_cancel] at hm
    · exact ⟨_, by rw [hw2]; rfl, hm⟩
    · refine ⟨_, ?_, hm⟩
      simp only [extEdge, extWindow]
      rw [← rc_cons', normal_windowDart_rc hc hf (n := n) (by simp; omega), hw2]

private theorem exists_pick_none {c : α → α} {k : ℕ} {S : List (List α)} {v : List α}
    {σ : Side} (he : 0 < epsCount c k S v σ) :
    none ∈ (passInputs c k S v).map σ.pick := by
  unfold epsCount at he
  rcases Nat.eq_zero_or_pos (S.countP fun s => decide (k ≤ s.length ∧ startSide c k s = (v, σ)))
    with h | h
  · rw [h, zero_add, List.countP_pos_iff] at he
    obtain ⟨s, hs, hd⟩ := he
    simp only [decide_eq_true_eq, endSide, Prod.mk.injEq] at hd
    obtain ⟨hk, hv, hσ⟩ := hd
    have hx : (s.drop (s.length - k)).take k = s.drop (s.length - k) :=
      List.take_of_length_le (by simp; omega)
    have hm := pick_mem (c := c) (σ := σ) hs (i := s.length - k) (k := k) (by omega)
    rw [hx, hv] at hm
    unfold occurrenceInput at hm
    rw [hx, List.getElem?_eq_none (by omega)] at hm
    rcases signed_cases c (s.drop (s.length - k)) with hs' | hs' <;> rw [hs'] at hσ hm <;>
      simp only [exitSide, ofLex_toLex, Bool.false_eq_true, ite_false, ite_true] at hσ hm <;>
      subst hσ <;> simpa [Side.pick] using hm
  · obtain ⟨s, hs, hd⟩ := List.countP_pos_iff.1 h
    simp only [decide_eq_true_eq, startSide, Prod.mk.injEq] at hd
    obtain ⟨hk, hv, hσ⟩ := hd
    have hm := pick_mem (c := c) (σ := σ) hs (i := 0) (k := k) (by omega)
    simp only [List.drop_zero] at hm
    rw [hv] at hm
    unfold occurrenceInput at hm
    simp only [List.drop_zero, List.take_zero, List.getLast?_nil, Option.map_none] at hm
    rcases signed_cases c (s.take k) with hs' | hs' <;> rw [hs'] at hσ hm <;>
      simp only [entrySide, ofLex_toLex, Bool.false_eq_true, ite_false, ite_true] at hσ hm <;>
      subst hσ <;> simpa [Side.pick] using hm

private theorem isIncident_extEdge {c : α → α} {v : List α} (hv : signed c v = toLex (v, false))
    (σ : Side) (b : α) : IsIncident (extEdge c v σ b) v σ := by
  rw [extEdge, isIncident_normal]
  cases σ
  · right
    simp [extWindow, windowDart, kmerEdge, hv, entrySide]
  · left
    simp [extWindow, windowDart, kmerEdge, hv, exitSide]

private theorem extEdge_injective {c : α → α} (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a)
    {n : ℕ} {v : List α} (hk : v.length = 2 * n + 1) (σ : Side) :
    Function.Injective (extEdge c v σ) := by
  intro a b h
  have hne : v ≠ [] := by rintro rfl; simp at hk
  have key := (Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.normal_window_eq_iff hc hf
    (n := n) (w := extWindow v σ a) (v := extWindow v σ b) (by cases σ <;> simp [extWindow, hk])
    (by cases σ <;> simp [extWindow, hk])).1 h
  cases σ
  · simp only [extWindow, List.cons.injEq, and_true] at key
    rcases key with h | h
    · exact h
    · have h' := congrArg (rc c) h
      rw [rc_rc hc, rc_cons'] at h'
      rw [rc_cons'] at h
      have e1 := congrArg List.dropLast h
      have e2 := congrArg List.dropLast h'
      rw [List.dropLast_concat, List.dropLast_cons_of_ne_nil hne] at e1 e2
      rw [← e1] at e2
      exact (List.cons.inj e2).1
  · simp only [extWindow] at key
    rcases key with h | h
    · exact List.append_inj_right' h rfl |> fun h => List.singleton_inj.1 h
    · have h' := congrArg (rc c) h
      rw [rc_rc hc, rc_concat'] at h'
      rw [rc_concat'] at h
      have e1 := congrArg List.tail h
      have e2 := congrArg List.tail h'
      rw [List.tail_cons, List.tail_append_of_ne_nil hne] at e1 e2
      rw [← e1] at e2
      exact List.singleton_inj.1 (List.append_cancel_left e2)

/-- **Vertices are the words with inputs.** On an ordered alphabet, a word has a nonempty list of
inputs exactly when it is a vertex of `G(S, k)`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.4 (one automaton per
vertex). -/
theorem passInputs_ne_nil_iff {c : α → α} {k : ℕ} {S : List (List α)} {v : List α} :
    passInputs c k S v ≠ [] ↔ v ∈ vertices c k S := by
  rw [mem_vertices]
  constructor
  · intro hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨s, hs, i, hi, hv, -⟩ := mem_passInputs.1 hx
    exact ⟨s, hs, _, List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩, hv⟩
  · rintro ⟨s, hs, w, hw, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    rw [List.mem_range] at hi
    exact List.ne_nil_of_mem (mem_passInputs.2 ⟨s, hs, i, by omega, hv, rfl⟩)

private theorem side_finalState {c : α → α} {k : ℕ} {S : List (List α)} {v : List α}
    (hv : v ∈ vertices c k S) (σ : Side) :
    (finalState c k S v).side σ = some (summary ((passInputs c k S v).map σ.pick)) := by
  change (vertexDFA.evalFrom .unvisited (passInputs c k S v)).side σ = _
  rw [evalFrom_unvisited (passInputs_ne_nil_iff.2 hv)]
  cases σ <;> rfl

/-- **Visited vertices.** On an ordered alphabet, the final state of a word is an accept state
exactly when the word is a vertex of `G(S, k)`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Section 4.6. -/
theorem finalState_mem_accept_iff (c : α → α) (k : ℕ) (S : List (List α)) (v : List α) :
    finalState c k S v ∈ vertexDFA.accept ↔ v ∈ vertices c k S := by
  rw [finalState, eval_mem_accept_iff, passInputs_ne_nil_iff]

private theorem pick_spec {c : α → α} (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a) {n : ℕ}
    {S : List (List α)} {v : List α} (hv : v ∈ vertices c (2 * n + 1) S) {σ : Side}
    {y : Option α} (hy : y ∈ (passInputs c (2 * n + 1) S v).map σ.pick) :
    (y = none → 0 < epsCount c (2 * n + 1) S v σ) ∧
      ∀ b, y = some b → extEdge c v σ b ∈ sideEdges c (2 * n + 1) S v σ := by
  obtain ⟨hcan, -⟩ := vertex_canonical hc hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨s, hs, i, hi, hxv, rfl⟩ := mem_passInputs.1 hx
  refine ⟨fun h0 => ?_, fun b hb => ?_⟩
  · unfold epsCount
    rcases occ_pick_none (by omega) hi hxv h0 with h' | h'
    · have : 0 < S.countP fun s =>
          decide (2 * n + 1 ≤ s.length ∧ startSide c (2 * n + 1) s = (v, σ)) :=
        List.countP_pos_iff.2 ⟨s, hs, by simp [h']; omega⟩
      omega
    · have : 0 < S.countP fun s =>
          decide (2 * n + 1 ≤ s.length ∧ endSide c (2 * n + 1) s = (v, σ)) :=
        List.countP_pos_iff.2 ⟨s, hs, by simp [h']; omega⟩
      omega
  · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (occ_pick_some hc hf hs hi hxv hb),
      isIncident_extEdge hcan σ b⟩

/-- **Single side of a final state.** On an ordered alphabet with a fixed-point-free complement
involution, odd order `2 n + 1` and a vertex `v`, the side `σ` of the final state of `v` is
`single b` exactly when the side has no `ε` edge and its only edge is the extension edge of `v` by
`b`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Section 4.6 (the
computed states are the actual states). -/
theorem finalState_side_eq_single_iff {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {n : ℕ} {S : List (List α)} {v : List α}
    (hv : v ∈ vertices c (2 * n + 1) S) (σ : Side) (b : α) :
    (finalState c (2 * n + 1) S v).side σ = some (.single b) ↔
      epsCount c (2 * n + 1) S v σ = 0 ∧ sideEdges c (2 * n + 1) S v σ = {extEdge c v σ b} := by
  obtain ⟨hcan, hlen⟩ := vertex_canonical hc hv
  rw [side_finalState hv, Option.some.injEq, summary_eq_single_iff]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨?_, ?_⟩
    · by_contra h0
      have := hall none (exists_pick_none (Nat.pos_of_ne_zero h0))
      cases this
    · ext d
      constructor
      · intro hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
        obtain ⟨b', rfl, hb'⟩ := exists_pick_of_isIncident hc hf (List.mem_toFinset.1 hd1) hd2
        rw [Option.some.inj (hall _ hb')]
        exact Finset.mem_singleton_self _
      · intro hd
        rw [Finset.mem_singleton] at hd
        subst hd
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
        exact (pick_spec hc hf hv hy).2 b (hall y hy)
  · rintro ⟨h0, hE⟩
    refine ⟨by simpa using passInputs_ne_nil_iff.2 hv, fun y hy => ?_⟩
    cases y with
    | none => exact absurd h0 (Nat.pos_iff_ne_zero.1 ((pick_spec hc hf hv hy).1 rfl))
    | some b' =>
      have := (pick_spec hc hf hv hy).2 b' rfl
      rw [hE, Finset.mem_singleton] at this
      rw [extEdge_injective hc hf hlen σ this]

/-- **Multi side of a final state.** On an ordered alphabet with a fixed-point-free complement
involution, odd order `2 n + 1` and a vertex `v`, the side `σ` of the final state of `v` is `multi`
exactly when the side has an `ε` edge or more than one edge.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 and Section 4.6 (the
computed states are the actual states). -/
theorem finalState_side_eq_multi_iff {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {n : ℕ} {S : List (List α)} {v : List α}
    (hv : v ∈ vertices c (2 * n + 1) S) (σ : Side) :
    (finalState c (2 * n + 1) S v).side σ = some .multi ↔
      0 < epsCount c (2 * n + 1) S v σ ∨ 1 < (sideEdges c (2 * n + 1) S v σ).card := by
  constructor
  · intro h
    by_contra hcon
    rw [not_or, not_lt, not_lt, Nat.le_zero] at hcon
    rcases Nat.lt_or_ge 0 (sideEdges c (2 * n + 1) S v σ).card with hpos | h0
    · obtain ⟨d, hd⟩ := Finset.card_eq_one.1
        (show (sideEdges c (2 * n + 1) S v σ).card = 1 by omega)
      have hdm : d ∈ sideEdges c (2 * n + 1) S v σ := by
        rw [hd]; exact Finset.mem_singleton_self _
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hdm
      obtain ⟨b, rfl, -⟩ := exists_pick_of_isIncident hc hf (List.mem_toFinset.1 hd1) hd2
      rw [(finalState_side_eq_single_iff hc hf hv σ b).2 ⟨hcon.1, hd⟩] at h
      cases h
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _
        (by simpa using passInputs_ne_nil_iff.2 hv :
          (passInputs c (2 * n + 1) S v).map σ.pick ≠ [])
      cases y with
      | none => have := (pick_spec hc hf hv hy).1 rfl; omega
      | some b =>
        have := Finset.card_pos.2 ⟨_, (pick_spec hc hf hv hy).2 b rfl⟩
        omega
  · intro h
    rw [side_finalState hv]
    cases e : summary ((passInputs c (2 * n + 1) S v).map σ.pick) with
    | multi => rfl
    | single b =>
      have := (finalState_side_eq_single_iff hc hf hv σ b).1 (by rw [side_finalState hv, e])
      rw [this.2, Finset.card_singleton] at h
      omega

/-- **Every side has an edge.** On an ordered alphabet with a fixed-point-free complement involution
and odd order `2 n + 1`, every side of every vertex has at least one incident edge, counting `ε`
edges.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 (no side has zero
incident edges). -/
theorem degree_pos {c : α → α} (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a) {n : ℕ}
    {S : List (List α)} {v : List α} (hv : v ∈ vertices c (2 * n + 1) S) (σ : Side) :
    0 < degree c (2 * n + 1) S v σ := by
  unfold degree
  cases e : summary ((passInputs c (2 * n + 1) S v).map σ.pick) with
  | multi =>
    have := (finalState_side_eq_multi_iff hc hf hv σ).1 (by rw [side_finalState hv, e])
    omega
  | single b =>
    have := (finalState_side_eq_single_iff hc hf hv σ b).1 (by rw [side_finalState hv, e])
    rw [this.2, Finset.card_singleton]
    omega

/-- **Edges at a side are extensions.** On a finite ordered alphabet with a fixed-point-free
complement involution, odd order `2 n + 1` and a vertex `v`, the edges at the side `σ` of `v` are
the extension edges of `v` on `σ` by the bases whose extension edge is an edge of `G(S, k)`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 (lemma 4: at most
four distinct edges per side). -/
theorem sideEdges_eq_image [Fintype α] {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {n : ℕ} {S : List (List α)} {v : List α}
    (hv : v ∈ vertices c (2 * n + 1) S) (σ : Side) :
    sideEdges c (2 * n + 1) S v σ =
      (Finset.univ.filter fun b => extEdge c v σ b ∈ edges c (2 * n + 1) S).image
        (extEdge c v σ) := by
  obtain ⟨hcan, -⟩ := vertex_canonical hc hv
  ext d
  simp only [sideEdges, Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hd, hI⟩
    obtain ⟨b, rfl, -⟩ := exists_pick_of_isIncident hc hf hd hI
    exact ⟨b, hd, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨hb, isIncident_extEdge hcan σ b⟩

/-- **One edge for each extending base.** On a finite ordered alphabet with a fixed-point-free
complement involution, odd order `2 n + 1` and a vertex `v`, the number of edges at the side `σ` of
`v` equals the number of bases whose extension edge on `σ` is an edge of `G(S, k)`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 and Section 4.3. -/
theorem card_sideEdges [Fintype α] {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {n : ℕ} {S : List (List α)} {v : List α}
    (hv : v ∈ vertices c (2 * n + 1) S) (σ : Side) :
    (sideEdges c (2 * n + 1) S v σ).card =
      (Finset.univ.filter fun b => extEdge c v σ b ∈ edges c (2 * n + 1) S).card := by
  rw [sideEdges_eq_image hc hf hv,
    Finset.card_image_of_injective _ (extEdge_injective hc hf (vertex_canonical hc hv).2 σ)]

/-- **Side multiplicity bound.** On a finite ordered alphabet with a fixed-point-free complement
involution, odd order `2 n + 1` and a vertex `v`, every side of `v` has at most `|α|` edges.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 (lemma 4). -/
theorem card_sideEdges_le [Fintype α] {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {n : ℕ} {S : List (List α)} {v : List α}
    (hv : v ∈ vertices c (2 * n + 1) S) (σ : Side) :
    (sideEdges c (2 * n + 1) S v σ).card ≤ Fintype.card α :=
  (card_sideEdges hc hf hv σ).trans_le (Finset.card_le_univ _)

private theorem joins_extEdge_iff {c : α → α} {v : List α} (hcan : signed c v = toLex (v, false))
    (σ : Side) (b : α) (u : List α) (τ : Side) :
    Joins (extEdge c v σ b) v σ u τ ↔ (u, τ) = nbr c v σ b := by
  rw [extEdge, joins_normal]
  cases σ
  · simp only [Joins, extWindow, windowDart, kmerEdge, ofLex_toLex, List.tail_cons, hcan,
      entrySide, Bool.false_eq_true, ↓reduceIte, nbr, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩)
      · exact ⟨h1.symm, h2.symm⟩
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨trivial, trivial, rfl, rfl⟩
  · simp only [Joins, extWindow, windowDart, kmerEdge, ofLex_toLex, List.dropLast_concat, hcan,
      exitSide, Bool.false_eq_true, ↓reduceIte, nbr, Prod.mk.injEq]
    constructor
    · rintro (⟨-, -, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨trivial, trivial, rfl, rfl⟩

omit [LinearOrder α] in
private theorem isIncident_of_joins {d : Dart α} {v : List α} {σ : Side} {u : List α} {τ : Side}
    (h : Joins d v σ u τ) : IsIncident d u τ := by
  rcases h with ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

private theorem nbr_mem_vertices {c : α → α} {k : ℕ} {S : List (List α)} {v : List α}
    {σ : Side} {b : α} (hd : extEdge c v σ b ∈ edges c k S) :
    (nbr c v σ b).1 ∈ vertices c k S := by
  have h := Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.endpoints_mem_vertices hd
  rw [extEdge] at h
  rcases min_choice (windowDart c (extWindow v σ b))
      (Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.flip (windowDart c (extWindow v σ b)))
    with he | he <;> rw [normal, he] at h <;> cases σ
  · exact h.1
  · exact h.2
  · exact h.2
  · exact h.1

/-- **Final states decide the flanking conditions.** On an ordered alphabet with a fixed-point-free
complement involution, odd order `2 n + 1` and a vertex `v`, the side `σ` of `v` satisfies the
flanking conditions exactly when it is `multi` in the final state of `v`, or it is `single b` there
and the neighbour side reached by the extension edge by `b` is `multi` in the final state of its
vertex.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2, Section 4.3 and
Section 4.6 (flanking vertices from the states). -/
theorem isFlankingSide_iff {c : α → α} (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a)
    {n : ℕ} {S : List (List α)} {v : List α} (hv : v ∈ vertices c (2 * n + 1) S) (σ : Side) :
    IsFlankingSide c (2 * n + 1) S v σ ↔
      (finalState c (2 * n + 1) S v).side σ = some .multi ∨
        ∃ b, (finalState c (2 * n + 1) S v).side σ = some (.single b) ∧
          (finalState c (2 * n + 1) S (nbr c v σ b).1).side (nbr c v σ b).2 = some .multi := by
  obtain ⟨hcan, -⟩ := vertex_canonical hc hv
  obtain ⟨q, hq⟩ : ∃ q, (finalState c (2 * n + 1) S v).side σ = some q :=
    ⟨_, side_finalState hv σ⟩
  cases q with
  | multi =>
    have hm := (finalState_side_eq_multi_iff hc hf hv σ).1 hq
    simp only [hq, true_or, iff_true]
    unfold IsFlankingSide degree
    by_cases h2 : 1 < (sideEdges c (2 * n + 1) S v σ).card + epsCount c (2 * n + 1) S v σ
    · exact Or.inl h2
    · refine Or.inr ⟨by omega, fun d hd => ?_⟩
      have := Finset.card_pos.2 ⟨d, hd⟩
      omega
  | single b =>
    obtain ⟨h0, hE⟩ := (finalState_side_eq_single_iff hc hf hv σ b).1 hq
    have hdE : extEdge c v σ b ∈ edges c (2 * n + 1) S := by
      have := Finset.mem_singleton_self (extEdge c v σ b)
      rw [← hE] at this
      exact List.mem_toFinset.1 (Finset.mem_filter.1 this).1
    have hj := (joins_extEdge_iff hcan σ b (nbr c v σ b).1 (nbr c v σ b).2).2 rfl
    have hu := nbr_mem_vertices hdE
    have hcu : 0 < (sideEdges c (2 * n + 1) S (nbr c v σ b).1 (nbr c v σ b).2).card :=
      Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hdE, isIncident_of_joins hj⟩⟩
    have hmu := finalState_side_eq_multi_iff hc hf hu (nbr c v σ b).2
    simp only [hq, reduceCtorEq, false_or, Option.some.injEq, SideState.single.injEq,
      exists_eq_left', hmu]
    unfold IsFlankingSide degree
    rw [hE, h0, Finset.card_singleton]
    simp only [Finset.mem_singleton, forall_eq]
    constructor
    · rintro (h | ⟨-, h⟩)
      · omega
      · have := h _ _ hj
        omega
    · intro h
      refine Or.inr ⟨by simp, fun u τ hj' => ?_⟩
      have e := (joins_extEdge_iff hcan σ b u τ).1 hj'
      rw [show u = (nbr c v σ b).1 from congrArg Prod.fst e,
        show τ = (nbr c v σ b).2 from congrArg Prod.snd e]
      omega

/-- **At most four edges at a DNA side.** Over the DNA alphabet `Fin 4` with the complement
`dnaComplement` (`A ↔ T`, `C ↔ G`) and odd order `2 n + 1`, every side of every vertex has at most
four edges.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2 (lemma 4: a side of a
vertex can have at most four distinct edges). -/
theorem card_sideEdges_le_four {n : ℕ} {S : List (List (Fin 4))} {v : List (Fin 4)}
    (hv : v ∈ vertices dnaComplement (2 * n + 1) S) (σ : Side) :
    (sideEdges dnaComplement (2 * n + 1) S v σ).card ≤ 4 := by
  simpa using card_sideEdges_le dnaComplement_involutive dnaComplement_ne hv σ

end Graph

end Cslib.Bioinformatics.Assembly.FlankingVertexAutomaton

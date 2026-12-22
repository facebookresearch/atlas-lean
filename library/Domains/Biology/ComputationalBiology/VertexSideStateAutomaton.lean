/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.FlankingVertexAutomaton
public import Mathlib.Data.List.Chain

/-!
# Detecting the ends of nonbranching DNA walks

We use the observed, edge-centric graph and the one-pass automaton of
`Cslib.Bioinformatics.Assembly.FlankingVertexAutomaton`. In that model, `Fin 4` encodes
A, C, G, T in order. At positive odd order, a side has at most four distinct real edges.
This bound (`card_sideEdges_le_four`) excludes the placeholder edges added at sequence boundaries.
A visited side remembers a single base or is
`multi`; `card_sideState_dna`, `card_accept_dna` and `card_vertexState_dna` give 5, 25 and
26 states, respectively. `evalFrom_perm` proves independence of the order of the inputs.

Here a nonbranching step has an actual observed edge and degree one at **both** incident sides.
A walk enters and exits each intermediate vertex on opposite sides. We characterize maximality
by the absence of one-vertex extensions of the *list*, not by defining it in terms of flanking.
`maximalWalk_iff_table` tests both ends using the one-pass table. For a vertex-simple path there
is a further obstruction: even a forced next edge may revisit a vertex. `maximalPath_iff_table`
tests this case using the reconstructed crossing and the path's vertex words. Neither theorem
is an enumeration algorithm.

Source: J. Khan and R. Patro, “Cuttlefish: fast, parallel and low-memory compaction of de Bruijn
graphs from large-scale genome collections”, Bioinformatics 37 (Supplement 1) (2021), i177–i186,
§3 (walks, paths and sentinels), §§4.2–4.3 (flanking conditions and vertex states), §4.6
(computing states). The order structure and the precise walk/path extension results are derived
here using the existing graph and DFA formalization.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.VertexSideStateAutomaton

open Cslib.Bioinformatics.Assembly.FlankingVertexAutomaton
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (dnaComplement dnaComplement_involutive
  dnaComplement_ne vertices edges Dart endpoints_mem_vertices)

local notation "Word" => List (Fin 4)
local notation "Port" => Word × Side

/-- For any alphabet with decidable equality, order visited side configurations by equality or
by moving to `multi`. The join preserves equal configurations and is `multi` otherwise.
Derived here from the side configurations of Khan and Patro (2021), §4.3. -/
@[instance_reducible]
def sideSemilattice {α : Type*} [DecidableEq α] : SemilatticeSup (SideState α) where
  le x y := x = y ∨ y = .multi
  le_refl x := Or.inl rfl
  le_trans x y z := by grind
  le_antisymm x y := by grind
  sup x y := if x = y then x else .multi
  le_sup_left x y := by split <;> simp_all
  le_sup_right x y := by split <;> simp_all
  sup_le x y z := by split <;> grind

/-- For any alphabet with decidable equality, any visited side state `s` and input `x`
(a base or the sentinel), the transition is the join of `s` with the initial configuration
of `x`. Derived here from Khan and Patro (2021), §4.3, Fig. 2b. -/
theorem sideStep_eq_sup {α : Type*} [DecidableEq α] (s : SideState α) (x : Option α) :
    s.step x = sideSemilattice.sup s (.init x) := by
  change s.step x = if s = SideState.init x then s else .multi
  cases s <;> cases x <;> simp [SideState.step, SideState.init]

/-- Over any alphabet with decidable equality, updating on any fixed base or sentinel `x`
is inflationary at every visited state `s` and monotone on all visited states, in the
singleton-below-`multi` order. Derived here from Khan and Patro (2021), §4.3. -/
theorem sideStep_order {α : Type*} [DecidableEq α] (x : Option α) :
    (∀ s : SideState α, sideSemilattice.le s (s.step x)) ∧
      ∀ s t : SideState α, sideSemilattice.le s t → sideSemilattice.le (s.step x) (t.step x) := by
  let : SemilatticeSup (SideState α) := sideSemilattice
  refine ⟨fun s => ?_, fun s t h => ?_⟩
  · rw [sideStep_eq_sup]
    exact le_sup_left
  · rw [sideStep_eq_sup, sideStep_eq_sup]
    exact sup_le_sup_right h _

/-- For any DNA word and side, keep the word and exchange front and back. This represents the
exit side opposite the entry side in Khan and Patro (2021), §3. -/
def opposite (p : Port) : Port :=
  (p.1, match p.2 with | .front => .back | .back => .front)

@[simp] private theorem opposite_opposite (p : Port) : opposite (opposite p) = p := by
  obtain ⟨v, σ⟩ := p
  cases σ <;> rfl

/-- For any order `k`, DNA reads `S` and two word-side pairs `a,b`, a forced crossing requires
an observed (non-placeholder) dart joining these sides and degree one at each, counting
placeholder edges in the degrees. This is the one-step condition from Khan and Patro (2021),
§§3 and 4.2, expressed using the observed graph. -/
def ForcedAcross (k : ℕ) (S : List Word) (a b : Port) : Prop :=
  degree dnaComplement k S a.1 a.2 = 1 ∧ degree dnaComplement k S b.1 b.2 = 1 ∧
    ∃ d ∈ edges dnaComplement k S, Joins d a.1 a.2 b.1 b.2

private theorem across_symm {k : ℕ} {S : List Word} {a b : Port} (h : ForcedAcross k S a b) :
    ForcedAcross k S b a := by
  obtain ⟨ha, hb, d, hd, hj⟩ := h
  refine ⟨hb, ha, d, hd, ?_⟩
  rcases hj with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact Or.inr ⟨h₃,h₄,h₁,h₂⟩
  · exact Or.inl ⟨h₃,h₄,h₁,h₂⟩

private theorem across_mem {k : ℕ} {S : List Word} {a b : Port} (h : ForcedAcross k S a b) :
    a.1 ∈ vertices dnaComplement k S := by
  obtain ⟨_, _, d, hd, hj⟩ := h
  obtain ⟨hu, hv⟩ := endpoints_mem_vertices hd
  rcases hj with ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩
  · rwa [ha] at hu
  · rwa [ha] at hv

private theorem incident_at_both {d : Dart (Fin 4)} {a b : Port} (h : Joins d a.1 a.2 b.1 b.2) :
    IsIncident d a.1 a.2 ∧ IsIncident d b.1 b.2 := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact ⟨Or.inl ⟨h₁,h₂⟩, Or.inr ⟨h₃,h₄⟩⟩
  · exact ⟨Or.inr ⟨h₁,h₂⟩, Or.inl ⟨h₃,h₄⟩⟩

private theorem mem_sideEdges_iff {k : ℕ} {S : List Word} {d : Dart (Fin 4)} {v : Word} {σ : Side} :
    d ∈ sideEdges dnaComplement k S v σ ↔ d ∈ edges dnaComplement k S ∧ IsIncident d v σ := by
  simp only [sideEdges, Finset.mem_filter, List.mem_toFinset]

/-- For DNA reads `S`, odd order $2n+1$, and any side `a` of an observed vertex, no forced
crossing leaves `a` iff `a` satisfies one of the two flanking conditions (including the
placeholder convention). Derived here from the degree and edge definitions of Khan and Patro
(2021), §4.2. This tests a walk step, not freshness of a vertex in a simple path. -/
theorem noCrossing_iff_flanking {n : ℕ} {S : List Word} {a : Port}
    (ha : a.1 ∈ vertices dnaComplement (2 * n + 1) S) :
    (¬ ∃ b, ForcedAcross (2 * n + 1) S a b) ↔
      IsFlankingSide dnaComplement (2 * n + 1) S a.1 a.2 := by
  have hpos := degree_pos dnaComplement_involutive dnaComplement_ne ha a.2
  constructor
  · intro h
    by_cases hmany : 1 < degree dnaComplement (2 * n + 1) S a.1 a.2
    · exact Or.inl hmany
    have hone : degree dnaComplement (2 * n + 1) S a.1 a.2 = 1 := by omega
    refine Or.inr ⟨hone, fun d hd u τ hj => ?_⟩
    obtain ⟨he, _⟩ := mem_sideEdges_iff.mp hd
    have hi := (incident_at_both (a := a) (b := (u, τ)) hj).2
    have hp := Finset.card_pos.mpr
      (show (sideEdges dnaComplement (2 * n + 1) S u τ).Nonempty from
        ⟨d, mem_sideEdges_iff.mpr ⟨he, hi⟩⟩)
    by_contra! hsmall
    have hu : degree dnaComplement (2 * n + 1) S u τ = 1 := by unfold degree at hsmall ⊢; omega
    exact h ⟨(u, τ), hone, hu, d, he, hj⟩
  · rintro hf ⟨b, ha₁, hb₁, d, hd, hj⟩
    rcases hf with hm | ⟨_, hall⟩
    · omega
    have hi := (incident_at_both (a := a) (b := b) hj).1
    have hm := hall d (mem_sideEdges_iff.mpr ⟨hd, hi⟩) b.1 b.2 hj
    omega

/-- For any DNA vertex-state table `t` and word-side pair `a`, report true if this side is
`multi`, or if it is `single b` and the side reached by `b` is `multi`. An unvisited side
reports false. The lookup implements Khan and Patro (2021), §§4.2–4.3 and 4.6. -/
def tableFlanks (t : Word → VertexState (Fin 4)) (a : Port) : Bool :=
  match (t a.1).side a.2 with
  | some .multi => true
  | some (.single b) =>
    let u := nbr dnaComplement a.1 a.2 b
    decide ((t u.1).side u.2 = some .multi)
  | none => false

/-- For DNA reads `S`, odd order $2n+1$, and any side `a` of an observed vertex, the one-pass
lookup reports true exactly for the graph's two flanking conditions. Derived here by combining
the state-table and final-state theorems for Khan and Patro (2021), §§4.2–4.3 and 4.6. -/
theorem tableFlanks_iff {n : ℕ} {S : List Word} {a : Port}
    (ha : a.1 ∈ vertices dnaComplement (2 * n + 1) S) :
    tableFlanks (stateTable dnaComplement (2 * n + 1) S) a = true ↔
      IsFlankingSide dnaComplement (2 * n + 1) S a.1 a.2 := by
  rw [isFlankingSide_iff dnaComplement_involutive dnaComplement_ne ha]
  unfold tableFlanks
  simp only [stateTable_apply]
  cases h : (finalState dnaComplement (2 * n + 1) S a.1).side a.2 with
  | none => simp
  | some q => cases q <;> simp

/-- For any DNA vertex-state table, permuting a list of occurrence records before folding the
updates leaves the entire resulting table unchanged, even when records for different vertices
are interleaved. Derived here from the commuting single-vertex transitions in Khan and Patro
(2021), §§4.3 and 4.7. -/
theorem tableUpdates_perm {xs ys : List (Word × (Option (Fin 4) × Option (Fin 4)))}
    (h : xs.Perm ys) (t : Word → VertexState (Fin 4)) :
    xs.foldl tableStep t = ys.foldl tableStep t := by
  apply List.Perm.foldl_eq (rcomm := ⟨?_⟩) h t
  rintro f ⟨u, x⟩ ⟨w, y⟩
  funext v
  by_cases huw : u = w
  · subst w
    by_cases hv : v = u <;> simp [tableStep, Function.update_apply, hv, vertexDFA, step_comm]
  · by_cases hu : v = u <;> by_cases hw : v = w <;>
      simp_all [tableStep, Function.update_apply, Ne.symm huw]

/-- In DNA reads `S` at odd order $2n+1$, let `a` be a side of an observed vertex. Fold any
permutation of all occurrence records from the unvisited table. There are at most four real
edges at `a`. The resulting side state is `single b` iff its only real edge extends by `b` and
it has no placeholder; it is `multi` iff it has a placeholder or at least two real edges. The
lookup in the same table reports true iff the graph's flanking conditions hold at `a`.
Derived here by combining the graph and DFA results for Khan and Patro (2021), §§4.2–4.7. -/
theorem permutedPass_spec {n : ℕ} {S : List Word} {a : Port}
    (ha : a.1 ∈ vertices dnaComplement (2 * n + 1) S)
    {xs : List (Word × (Option (Fin 4) × Option (Fin 4)))}
    (h : xs.Perm (passRecords dnaComplement (2 * n + 1) S)) :
    let k := 2 * n + 1
    let t := xs.foldl tableStep (fun _ => .unvisited)
    (sideEdges dnaComplement k S a.1 a.2).card ≤ 4 ∧
      (∀ b, (t a.1).side a.2 = some (.single b) ↔ epsCount dnaComplement k S a.1 a.2 = 0 ∧
        sideEdges dnaComplement k S a.1 a.2 = {extEdge dnaComplement a.1 a.2 b}) ∧
      ((t a.1).side a.2 = some .multi ↔ 0 < epsCount dnaComplement k S a.1 a.2 ∨
        1 < (sideEdges dnaComplement k S a.1 a.2).card) ∧
      (tableFlanks t a = true ↔ IsFlankingSide dnaComplement k S a.1 a.2) := by
  dsimp only
  have ht : xs.foldl tableStep (fun _ => .unvisited) = stateTable dnaComplement (2 * n + 1) S :=
    tableUpdates_perm h _
  rw [ht]
  refine ⟨card_sideEdges_le_four ha _, ?_, ?_, tableFlanks_iff ha⟩
  · intro b
    rw [stateTable_apply]
    exact finalState_side_eq_single_iff dnaComplement_involutive dnaComplement_ne ha _ b
  · rw [stateTable_apply]
    exact finalState_side_eq_multi_iff dnaComplement_involutive dnaComplement_ne ha _

/-- For any order `k` and DNA reads `S`, a nonbranching walk is a nonempty list `p` of observed
vertices paired with their entry sides. Consecutive entries `a,b` must cross a real edge from
`opposite a` to `b` with degree one on both sides; repeated vertices are allowed. Derived here
from the walk and degree conditions in Khan and Patro (2021), §§3 and 4.2. -/
def IsNonbranchingWalk (k : ℕ) (S : List Word) (p : List Port) : Prop :=
  p ≠ [] ∧ (∀ a ∈ p, a.1 ∈ vertices dnaComplement k S) ∧
    p.IsChain (fun a b => ForcedAcross k S (opposite a) b)

/-- For DNA reads `S` at odd order $2n+1$ and an observed vertex `v`, neither side of `v`
is flagged by the one-pass table iff some three-vertex nonbranching walk passes through `v`,
entering it at the front. Walks may repeat vertices. Derived here from the internal/flanking
distinction in Khan and Patro (2021), §§3 and 4.2–4.3. -/
theorem internal_iff_walkThrough {n : ℕ} {S : List Word} {v : Word}
    (hv : v ∈ vertices dnaComplement (2 * n + 1) S) :
    (tableFlanks (stateTable dnaComplement (2 * n + 1) S) (v, .front) = false ∧
      tableFlanks (stateTable dnaComplement (2 * n + 1) S) (v, .back) = false) ↔
      ∃ l r, IsNonbranchingWalk (2 * n + 1) S [l, (v, .front), r] := by
  have unblocked (σ : Side) : tableFlanks (stateTable dnaComplement (2 * n + 1) S) (v, σ) = false ↔
      ∃ t, ForcedAcross (2 * n + 1) S (v, σ) t := by
    have h := (noCrossing_iff_flanking (a := (v, σ)) hv).trans
      (tableFlanks_iff (a := (v, σ)) hv).symm
    constructor
    · intro hfalse
      by_contra hn
      have ht := h.mp hn
      simp [hfalse] at ht
    · intro he
      cases ht : tableFlanks (stateTable dnaComplement (2 * n + 1) S) (v, σ) with
      | false => rfl
      | true => exact False.elim ((h.mpr ht) he)
  rw [unblocked, unblocked]
  constructor
  · rintro ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
    refine ⟨opposite l, r, by simp, ?_, List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨hr, List.isChain_singleton r⟩⟩⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact across_mem (a := l) (across_symm hl)
      · exact hv
      · exact across_mem (across_symm hr)
    · simpa only [opposite_opposite] using across_symm hl
  · rintro ⟨l, r, hw⟩
    obtain ⟨hl, hr⟩ := List.isChain_cons_cons.mp hw.2.2
    exact ⟨⟨opposite l, across_symm hl⟩, ⟨r, (List.isChain_cons_cons.mp hr).1⟩⟩

/-- For any order `k` and DNA reads `S`, a nonbranching path is a nonbranching walk `p` whose
underlying canonical vertex words are pairwise distinct, regardless of entry side.
Source: Khan and Patro (2021), §3 (unitigs are paths; see also Fig. 1). -/
def IsNonbranchingPath (k : ℕ) (S : List Word) (p : List Port) : Prop :=
  IsNonbranchingWalk k S p ∧ (p.map Prod.fst).Nodup

/-- For a predicate `P` on lists of DNA word-side pairs, `p` is maximal for `P` if it has `P`
and neither prepending nor appending a single pair preserves `P`. This expresses one-vertex
maximality as in Khan and Patro (2021), §3. -/
def MaximalFor (P : List Port → Prop) (p : List Port) : Prop :=
  P p ∧ (∀ z, ¬ P (z :: p)) ∧ ∀ z, ¬ P (p ++ [z])

private theorem walk_cons {k : ℕ} {S : List Word} {p : List Port} (hp : IsNonbranchingWalk k S p)
    (z : Port) : IsNonbranchingWalk k S (z :: p) ↔ ForcedAcross k S (opposite z) (p.head hp.1) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hp.1
  constructor
  · intro h
    exact (List.isChain_cons_cons.mp h.2.2).1
  · intro h
    refine ⟨by simp, ?_, List.isChain_cons_cons.mpr ⟨h, hp.2.2⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact across_mem (a := opposite _) (b := a) h
    · exact hp.2.1 t ht

private theorem walk_snoc {k : ℕ} {S : List Word} {p : List Port} (hp : IsNonbranchingWalk k S p)
    (z : Port) : IsNonbranchingWalk k S (p ++ [z]) ↔
      ForcedAcross k S (opposite (p.getLast hp.1)) z := by
  have hl := List.getLast?_eq_some_getLast hp.1
  constructor
  · intro h
    exact (List.isChain_append.mp h.2.2).2.2 _ hl z rfl
  · intro h
    refine ⟨by simp, ?_, hp.2.2.append (List.isChain_singleton _) ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hp.2.1 t ht
      · rw [List.mem_singleton.mp ht]
        exact across_mem (across_symm h)
    · intro x hx y hy
      have ex : x = p.getLast hp.1 := by simpa [hl, Option.mem_def] using hx.symm
      have ey : y = z := by simpa [Option.mem_def] using hy.symm
      simpa [ex, ey] using h

private theorem left_forall {k : ℕ} {S : List Word} {p : List Port} (hp : IsNonbranchingWalk k S p)
    (P : Word → Prop) :
    (∀ z, IsNonbranchingWalk k S (z :: p) → P z.1) ↔
      ∀ t, ForcedAcross k S (p.head hp.1) t → P t.1 := by
  constructor
  · intro h t ht
    exact h (opposite t) ((walk_cons hp _).mpr (by simpa using across_symm ht))
  · intro h z hz
    exact h (opposite z) (across_symm ((walk_cons hp _).mp hz))

/-- For DNA reads `S`, odd order $2n+1$ and a nonbranching walk `p`, one-vertex maximality
at both ends is equivalent to the flanking conditions at the first entry side and the side
opposite the last entry. This includes one-vertex walks and permits revisits. Derived here
from Khan and Patro (2021), §§3 and 4.2. -/
theorem maximalWalk_iff_flanking {n : ℕ} {S : List Word} {p : List Port}
    (hp : IsNonbranchingWalk (2 * n + 1) S p) :
    MaximalFor (IsNonbranchingWalk (2 * n + 1) S) p ↔
      IsFlankingSide dnaComplement (2 * n + 1) S (p.head hp.1).1 (p.head hp.1).2 ∧
      IsFlankingSide dnaComplement (2 * n + 1) S (p.getLast hp.1).1
        (opposite (p.getLast hp.1)).2 := by
  have hl := noCrossing_iff_flanking (a := p.head hp.1) (hp.2.1 _ (List.head_mem hp.1))
  have hr := noCrossing_iff_flanking (a := opposite (p.getLast hp.1))
    (hp.2.1 (p.getLast hp.1) (List.getLast_mem hp.1))
  change _ ↔ _ ∧ IsFlankingSide _ _ _ (opposite (p.getLast hp.1)).1 _
  rw [← hl, ← hr]
  simp only [MaximalFor, hp, true_and, not_exists]
  exact and_congr (left_forall hp (fun _ => False))
    (forall_congr' fun z => not_congr (walk_snoc hp z))

/-- For DNA reads `S`, odd order $2n+1$ and any nonbranching walk `p`, it is maximal exactly
when the one-pass DFA table flags both its outward-facing ends, including when `p` is a
singleton. Derived here from the walk extension criterion and the DFA of Khan and Patro (2021),
§§4.2–4.3 and 4.6. No restriction to vertex-simple walks is made. -/
theorem maximalWalk_iff_table {n : ℕ} {S : List Word} {p : List Port}
    (hp : IsNonbranchingWalk (2 * n + 1) S p) :
    MaximalFor (IsNonbranchingWalk (2 * n + 1) S) p ↔
      tableFlanks (stateTable dnaComplement (2 * n + 1) S) (p.head hp.1) = true ∧
      tableFlanks (stateTable dnaComplement (2 * n + 1) S) (opposite (p.getLast hp.1)) = true := by
  rw [tableFlanks_iff (hp.2.1 _ (List.head_mem hp.1)),
    tableFlanks_iff (a := opposite (p.getLast hp.1))
      (hp.2.1 (p.getLast hp.1) (List.getLast_mem hp.1))]
  exact maximalWalk_iff_flanking hp

/-- For any order `k`, DNA reads `S` and vertex-simple nonbranching path `p`, `p` is maximal
as a path exactly when every forced crossing from either outward-facing end leads to a vertex
word already in `p`. In particular, no forced crossing is also sufficient at an end. Derived
here from Khan and Patro (2021), §3; the test for an already visited word distinguishes paths
from walks, as in Fig. 1. -/
theorem maximalPath_iff {k : ℕ} {S : List Word} {p : List Port} (hp : IsNonbranchingPath k S p) :
    MaximalFor (IsNonbranchingPath k S) p ↔
      (∀ t, ForcedAcross k S (p.head hp.1.1) t → t.1 ∈ p.map Prod.fst) ∧
      ∀ t, ForcedAcross k S (opposite (p.getLast hp.1.1)) t → t.1 ∈ p.map Prod.fst := by
  have lc (z : Port) : IsNonbranchingPath k S (z :: p) ↔
      IsNonbranchingWalk k S (z :: p) ∧ z.1 ∉ p.map Prod.fst := by
    simp [IsNonbranchingPath, hp.2]
  have rc (z : Port) : IsNonbranchingPath k S (p ++ [z]) ↔
      IsNonbranchingWalk k S (p ++ [z]) ∧ z.1 ∉ p.map Prod.fst := by
    simp only [IsNonbranchingPath, List.map_append, List.map_singleton, List.nodup_append,
      hp.2, List.nodup_singleton, true_and]
    grind
  rw [← left_forall hp.1 (fun v => v ∈ p.map Prod.fst)]
  simp only [MaximalFor, hp, true_and, lc, rc, not_and, not_not, walk_snoc hp.1]

/-- For any DNA vertex-state table `t` and pairs `a,b`, the table predicts a forced crossing
from `a` to `b` if both side entries are singleton bases and the real dart reconstructed
from the base at `a` joins those two sides. Derived here from the singleton encoding of Khan
and Patro (2021), §§4.2–4.3; this predicate does not query the graph or the reads. -/
def TableCrosses (t : Word → VertexState (Fin 4)) (a b : Port) : Prop :=
  ∃ x y, (t a.1).side a.2 = some (.single x) ∧ (t b.1).side b.2 = some (.single y) ∧
    Joins (extEdge dnaComplement a.1 a.2 x) a.1 a.2 b.1 b.2

private theorem singleFacts {n : ℕ} {S : List Word} {a : Port} {x : Fin 4}
    (h : (stateTable dnaComplement (2 * n + 1) S a.1).side a.2 = some (.single x)) :
    epsCount dnaComplement (2 * n + 1) S a.1 a.2 = 0 ∧
      sideEdges dnaComplement (2 * n + 1) S a.1 a.2 = {extEdge dnaComplement a.1 a.2 x} := by
  rw [stateTable_apply] at h
  have hv : a.1 ∈ vertices dnaComplement (2 * n + 1) S := by
    apply (finalState_mem_accept_iff _ _ _ _).mp
    change finalState _ _ _ _ ≠ .unvisited
    intro hu
    rw [hu] at h
    cases h
  exact (finalState_side_eq_single_iff dnaComplement_involutive dnaComplement_ne hv _ x).mp h

private theorem readSingle {n : ℕ} {S : List Word} {a : Port} {d : Dart (Fin 4)}
    (ha : a.1 ∈ vertices dnaComplement (2 * n + 1) S)
    (hd : d ∈ sideEdges dnaComplement (2 * n + 1) S a.1 a.2)
    (hg : degree dnaComplement (2 * n + 1) S a.1 a.2 = 1) :
    ∃ x, (stateTable dnaComplement (2 * n + 1) S a.1).side a.2 = some (.single x) ∧
      extEdge dnaComplement a.1 a.2 x = d := by
  let : DecidableEq (Dart (Fin 4)) := fun x y => LinearOrder.toDecidableEq x y
  have hi := hd
  rw [sideEdges_eq_image dnaComplement_involutive dnaComplement_ne ha] at hi
  simp only [Finset.mem_image] at hi
  obtain ⟨x, _, hx⟩ := hi
  have hpos : 0 < (sideEdges dnaComplement (2 * n + 1) S a.1 a.2).card :=
    Finset.card_pos.mpr ⟨d, hd⟩
  unfold degree at hg
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp
    (show (sideEdges dnaComplement (2 * n + 1) S a.1 a.2).card = 1 by omega)
  have hde : d = e := by simpa only [he, Finset.mem_singleton] using hd
  refine ⟨x, ?_, hx⟩
  rw [stateTable_apply, finalState_side_eq_single_iff dnaComplement_involutive dnaComplement_ne ha]
  exact ⟨by omega, by rwa [hx, hde]⟩

/-- For any DNA reads `S`, odd order $2n+1$ and word-side pairs `a,b`, the one-pass table
predicts a crossing from `a` to `b` iff a real observed edge joins these sides and both have
degree one counting placeholders. No membership assumptions are needed: a singleton state
already implies the vertex was observed. Derived here from Khan and Patro (2021), §§3, 4.2–4.6. -/
theorem tableCrosses_iff {n : ℕ} {S : List Word} {a b : Port} :
    TableCrosses (stateTable dnaComplement (2 * n + 1) S) a b ↔ ForcedAcross (2 * n + 1) S a b := by
  constructor
  · rintro ⟨x, y, hx, hy, hj⟩
    obtain ⟨ea, sa⟩ := singleFacts (a := a) hx
    obtain ⟨eb, sb⟩ := singleFacts (a := b) hy
    have hd : extEdge dnaComplement a.1 a.2 x ∈ sideEdges dnaComplement (2 * n + 1) S a.1 a.2 := by
      rw [sa]
      exact Finset.mem_singleton_self _
    exact ⟨by simp [degree, sa, ea], by simp [degree, sb, eb], _, (mem_sideEdges_iff.mp hd).1, hj⟩
  · intro h
    have ha := across_mem h
    have hb := across_mem (across_symm h)
    obtain ⟨ga, gb, d, hd, hj⟩ := h
    obtain ⟨ia, ib⟩ := incident_at_both (a := a) (b := b) hj
    obtain ⟨x, hx, ex⟩ := readSingle (a := a) ha (mem_sideEdges_iff.mpr ⟨hd, ia⟩) ga
    obtain ⟨y, hy, _⟩ := readSingle (a := b) hb (mem_sideEdges_iff.mpr ⟨hd, ib⟩) gb
    exact ⟨x, y, hx, hy, by rwa [ex]⟩

/-- For DNA reads `S`, odd order $2n+1$ and a vertex-simple nonbranching path `p`, `p` is
maximal as a path iff every crossing predicted by the one-pass table from either outward end
leads to a word already in `p`. Derived here from the graph criterion and the singleton-state
encoding of Khan and Patro (2021), §§3 and 4.2–4.6. -/
theorem maximalPath_iff_table {n : ℕ} {S : List Word} {p : List Port}
    (hp : IsNonbranchingPath (2 * n + 1) S p) :
    let t := stateTable dnaComplement (2 * n + 1) S
    MaximalFor (IsNonbranchingPath (2 * n + 1) S) p ↔
      (∀ b, TableCrosses t (p.head hp.1.1) b → b.1 ∈ p.map Prod.fst) ∧
      ∀ b, TableCrosses t (opposite (p.getLast hp.1.1)) b → b.1 ∈ p.map Prod.fst := by
  simpa only [tableCrosses_iff] using maximalPath_iff hp

end Domains.Biology.ComputationalBiology.VertexSideStateAutomaton

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Abel

/-!
# Ring lattices and small-world graph laws

Store the clockwise edges in slots: the initial vertex of a slot never changes, while its
other endpoint may change. Distinctness of the unordered endpoint pairs is essential here:
distinct *directed* pairs could still give a repeated undirected edge. Rewiring chooses among
nonneighbors of the current vertex **before** removing the old edge.
-/

public section

namespace SimpleGraph.SmallWorld

open SimpleGraph Set

variable {n k : ℕ}

private abbrev Slots (n k : ℕ) := Fin n × Fin k
private abbrev Target (n k : ℕ) := Slots n k → Fin n
private abbrev ends (t : Target n k) (s : Slots n k) := s(s.1, t s)
private abbrev valid (t : Target n k) := (∀ e, e.1 ≠ t e) ∧ Function.Injective (ends t)
private abbrev jump [NeZero n] (r : Fin k) : Fin n := (Fin.ofNat n (r.val + 1))
private abbrev latticeTarget (n k : ℕ) [NeZero n] : Target n k := fun e ↦ e.1 + jump e.2

/-- **Ring lattice.** The vertices are residues modulo $n$. Distinct vertices are joined if
one is obtained from the other by adding an offset from $1$ through $k$, modulo $n$.

Source: D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
[Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1),
for the ring. Their $k$ is total degree; for $n>2k$ the total degree in this notation is $2k$. -/
@[expose] def ringLattice (n k : ℕ) [NeZero n] : SimpleGraph (Fin n) :=
  circulantGraph {d | ∃ r : Fin k, d = (Fin.ofNat n (r.val + 1))}

/-- **Undirected graph of clockwise edge slots.** Each slot $(i,r)$ has fixed source $i$ and
one target. Its unordered endpoint pair is an edge. Distinct nonloop pairs represent distinct
edges; the simple-graph projection merges repeated pairs and discards loops if given any.

Source: D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
[Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1),
for the clockwise edge indexing. The projection of arbitrary slot assignments is defined here. -/
@[expose] def slotGraph (t : Fin n × Fin k → Fin n) : SimpleGraph (Fin n) :=
  fromEdgeSet (Set.range (fun e ↦ s(e.1, t e)))

private theorem jumps [NeZero n] (hn : 2 * k < n) :
    (∀ r : Fin k, (jump r : Fin n) ≠ 0) ∧ Function.Injective (jump (n := n) (k := k)) ∧
    ∀ r s : Fin k, (jump r : Fin n) + jump s ≠ 0 := by
  have val (r : Fin k) : (jump (n := n) r).val = r.val + 1 := by
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun r h ↦ ?_, fun r s h ↦ Fin.ext ?_, fun r s h ↦ ?_⟩
  · have eq := congrArg Fin.val h; rw [val] at eq; simp at eq
  · have eq := congrArg Fin.val h; rw [val, val] at eq; omega
  · have eq := congrArg Fin.val h
    rw [Fin.val_add, val, val, Nat.mod_eq_of_lt (by omega)] at eq; simp at eq

private theorem lattice_valid [NeZero n] (hn : 2 * k < n) : valid (latticeTarget n k) := by
  obtain ⟨nz, inj, opposite⟩ := jumps hn
  refine ⟨fun ⟨u, r⟩ h ↦ nz r (add_eq_left.mp h.symm), ?_⟩
  rintro ⟨u, r⟩ ⟨v, s⟩ eq
  rcases Sym2.eq_iff.mp eq with pair | pair
  · obtain ⟨rfl, h⟩ := pair; exact Prod.ext rfl (inj (add_left_cancel h))
  · obtain ⟨h₁, h₂⟩ := pair
    change u = v + jump s at h₁; change u + jump r = v at h₂
    rw [h₁, add_assoc] at h₂; exact (opposite s r (add_eq_left.mp h₂)).elim

private theorem slot_adj {t : Target n k} (ht : valid t) (u v : Fin n) :
    (slotGraph t).Adj u v ↔ (∃ r, t (u, r) = v) ∨ ∃ r, t (v, r) = u := by
  rw [slotGraph, fromEdgeSet_adj]; constructor
  · rintro ⟨⟨⟨a, r⟩, eq⟩, _⟩; rcases Sym2.eq_iff.mp eq with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl ⟨r, h⟩
    · exact Or.inr ⟨r, h⟩
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact ⟨⟨(u, r), rfl⟩, ht.1 (u, r)⟩
    · exact ⟨⟨(v, r), Sym2.eq_swap⟩, (ht.1 (v, r)).symm⟩

private theorem edge_count {t : Target n k} (ht : valid t) :
    (slotGraph t).edgeSet.ncard = n * k := by
  have eq : (slotGraph t).edgeSet = Set.range (ends t) := by
    rw [slotGraph, edgeSet_fromEdgeSet]; apply Set.Subset.antisymm Set.sdiff_subset
    rintro _ ⟨e, rfl⟩; exact ⟨⟨e, rfl⟩, fun diag ↦ ht.1 e (Sym2.mk_isDiag_iff.mp diag)⟩
  rw [eq, Set.ncard_range_of_injective ht.2, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem lattice_eq [NeZero n] (hn : 2 * k < n) :
    slotGraph (latticeTarget n k) = ringLattice n k := by
  ext u v; rw [slot_adj (lattice_valid hn), ringLattice, circulantGraph_adj]; constructor
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact ⟨(lattice_valid hn).1 (u, r), Or.inr ⟨r, by simp [latticeTarget]⟩⟩
    · exact ⟨((lattice_valid hn).1 (v, r)).symm, Or.inl ⟨r, by simp [latticeTarget]⟩⟩
  · rintro ⟨_, ⟨r, h⟩ | ⟨r, h⟩⟩
    · exact Or.inr ⟨r, by change u - v = jump r at h; change v + jump r = u; rw [← h]; abel⟩
    · exact Or.inl ⟨r, by change v - u = jump r at h; change u + jump r = v; rw [← h]; abel⟩

private def neighbors [NeZero n] (v : Fin n) : Fin k ⊕ Fin k → Fin n :=
  Sum.elim (fun r ↦ v + jump r) (fun r ↦ v - jump r)

/-- **Order, regularity and connectivity of the ring lattice.** When $k\ge1$ and $n>2k$,
the ring lattice has $2k$ distinct neighbors at every vertex, exactly $nk$ undirected edges,
and is connected. The two lists of $k$ neighbors run clockwise and counterclockwise.

Source: D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
[Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1),
for the original lattice and its vertex and edge counts. Connectivity on the stated parameter
range is proved here. -/
theorem ringLattice_invariants (n k : ℕ) [NeZero n] (hk : 0 < k) (hn : 2 * k < n) :
    let G := ringLattice n k
    (∀ v, (G.neighborSet v).ncard = 2 * k) ∧ G.edgeSet.ncard = n * k ∧ G.Connected := by
  intro G
  have adj (u v : Fin n) : G.Adj u v ↔
      (∃ r : Fin k, u + jump r = v) ∨ ∃ r : Fin k, v + jump r = u := by
    change (ringLattice n k).Adj u v ↔ _; rw [← lattice_eq hn, slot_adj (lattice_valid hn)]
  obtain ⟨_, inj, opposite⟩ := jumps hn
  have count : (ringLattice n k).edgeSet.ncard = n * k := by
    rw [← lattice_eq hn]; exact edge_count (lattice_valid hn)
  refine ⟨fun v ↦ ?_, count, ?_⟩
  · have eq : G.neighborSet v = Set.range (neighbors (k := k) v) := by
      ext w; change G.Adj v w ↔ _; rw [adj]; constructor
      · rintro (⟨r, h⟩ | ⟨r, h⟩)
        · exact ⟨.inl r, h⟩
        · exact ⟨.inr r, sub_eq_of_eq_add h.symm⟩
      · rintro ⟨r|r, rfl⟩
        · exact Or.inl ⟨r, rfl⟩
        · exact Or.inr ⟨r, sub_add_cancel ..⟩
    have loc : Function.Injective (neighbors (k := k) v) := by
      rintro (r|r) (s|s) h
      · exact congrArg Sum.inl (inj (add_left_cancel h))
      · change v + jump r = v - jump s at h
        exact (opposite r s (add_eq_left.mp (by rw [← add_assoc, h, sub_add_cancel]))).elim
      · change v - jump r = v + jump s at h
        exact (opposite s r (add_eq_left.mp (by rw [← add_assoc, ← h, sub_add_cancel]))).elim
      · exact congrArg Sum.inr (inj (sub_right_injective h))
    rw [eq, Set.ncard_range_of_injective loc, Nat.card_sum, Nat.card_fin]; omega
  · cases n with
    | zero => omega
    | succ m =>
      apply (connected_cycleGraph_add_one (n := m)).mono
      rw [cycleGraph_eq_circulantGraph]
      intro u v h; rw [circulantGraph_adj] at h
      change (ringLattice (m + 1) k).Adj _ _; rw [ringLattice, circulantGraph_adj]
      have sub : ({1} : Set (Fin (m + 1))) ⊆
          {d | ∃ r : Fin k, d = Fin.ofNat (m + 1) (r.val + 1)} := by
        rintro _ rfl; exact ⟨⟨0, hk⟩, rfl⟩
      exact ⟨h.1, h.2.imp (@sub _) (@sub _)⟩

open ProbabilityTheory MeasureTheory unitInterval
open scoped ENNReal

private noncomputable def coin (p : I) := (bernoulliMeasure true false p).toPMF

private theorem coin_apply (p : I) (b : Bool) : coin p b =
    if b then (toNNReal p : ℝ≥0∞) else (toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
  rw [coin, Measure.toPMF_apply, bernoulliMeasure_apply _ (measurableSet_singleton _)]
  cases b <;> simp

private noncomputable def choices (t : Target n k) (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun j ↦ i ≠ j ∧ ¬ (slotGraph t).Adj i j)

private theorem mem_choices (t : Target n k) (i j : Fin n) : j ∈ choices t i ↔
    i ≠ j ∧ ¬ (slotGraph t).Adj i j := by classical simp [choices]

/-- **Conditional endpoint law for a Watts–Strogatz step.** A failed coin keeps the
current target. With probability $p$ the coin succeeds: choose uniformly among vertices other
than the source that are not adjacent to it before deletion. If there are none, keep the target.

Source: D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
[Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1), for clockwise uniform rewiring without duplicate edges.
Testing eligibility before deletion and keeping a saturated source fixed are the model
conventions used here; Figure 1 does not specify those cases. -/
noncomputable def rewiredEndpoint (p : I) (t : Fin n × Fin k → Fin n) (e : Fin n × Fin k) :
    PMF (Fin n) := by
  classical exact if h : (choices t e.1).Nonempty then
    (coin p).bind (fun b ↦ if b then PMF.uniformFinset (choices t e.1) h else PMF.pure (t e))
  else PMF.pure (t e)

/-- **Exact transition probabilities at a clockwise slot.** If the source has $m>0$
admissible targets, the mass at $j$ is $1-p$ when $j$ is the old target plus $p/m$ when $j$
is admissible, with zero contributions otherwise. If the source has no admissible target,
its old target has mass one for every $p$.

Source: D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
[Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1),
for uniform reconnection. The exact masses $1-p$ and $p/m$, and the point mass at saturation,
are derived here for the stated choice rule. -/
theorem rewiredEndpoint_prob (p : I) (t : Fin n × Fin k → Fin n) (e : Fin n × Fin k) (j : Fin n) :
    let C := Finset.univ.filter (fun v ↦ e.1 ≠ v ∧ ∀ r : Fin k, t (e.1, r) ≠ v ∧ t (v, r) ≠ e.1)
    rewiredEndpoint p t e j = if C.Nonempty then
        (if j = t e then (toNNReal (unitInterval.symm p) : ℝ≥0∞) else 0) +
        (if j ∈ C then (toNNReal p : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹ else 0)
      else if j = t e then 1 else 0 := by
  classical
  intro C
  have eq : choices t e.1 = C := by
    ext v
    simp only [mem_choices, C, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun ne ↦ ?_
    simp [slotGraph, fromEdgeSet_adj, ne, Prod.exists, not_or, forall_and]
    grind
  unfold rewiredEndpoint; rw [eq]
  by_cases h : C.Nonempty
  · rw [dite_eq_left h, ite_eq_left h, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    by_cases old : j = t e <;> by_cases hit : j ∈ C <;>
      simp [coin_apply, PMF.uniformFinset_apply, PMF.pure_apply, old, hit, add_comm]
  · simp [h, PMF.pure_apply]

private theorem endpoint_support (p : I) {t : Target n k} {e : Slots n k} {j : Fin n}
    (hs : j ∈ (rewiredEndpoint p t e).support) : j = t e ∨ j ∈ choices t e.1 := by
  classical
  unfold rewiredEndpoint at hs; split at hs
  · obtain ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff ..).mp hs
    cases b
    · exact Or.inl (PMF.mem_support_pure_iff .. |>.mp hb)
    · right; by_contra h; simp [PMF.mem_support_iff, PMF.uniformFinset_apply, h] at hb
  · exact Or.inl (PMF.mem_support_pure_iff .. |>.mp hs)

private theorem update_valid {t : Target n k} (ht : valid t) (e : Slots n k) (j : Fin n)
    (alt : j = t e ∨ j ∈ choices t e.1) : valid (Function.update t e j) := by
  rcases alt with rfl | hj
  · simpa using ht
  obtain ⟨hne, forbidden⟩ := (mem_choices ..).mp hj
  have fresh (a : Slots n k) : s(e.1, j) ≠ ends t a := by
    intro eq; apply forbidden; exact (fromEdgeSet_adj ..).mpr ⟨⟨a, eq.symm⟩, hne⟩
  constructor
  · intro a; by_cases h : a = e
    · simpa [h] using hne
    · simpa [Function.update_of_ne h] using ht.1 a
  · intro a b eq; by_cases ha : a = e <;> by_cases hb : b = e
    · exact ha.trans hb.symm
    · subst a; exact False.elim (fresh b (by simpa [ends, Function.update_of_ne hb] using eq))
    · subst b; exact False.elim (fresh a (by simpa [ends, Function.update_of_ne ha] using eq.symm))
    · exact ht.2 (by simpa [ends, Function.update_of_ne ha, Function.update_of_ne hb] using eq)

private noncomputable def visit (p : I) : List (Slots n k) → Target n k → PMF (Target n k)
  | [], t => PMF.pure t
  | e :: rest, t => (rewiredEndpoint p t e).bind (fun j ↦ visit p rest (Function.update t e j))

private def schedule (n k : ℕ) : List (Slots n k) :=
  (List.finRange k).flatMap (fun r ↦ (List.finRange n).map (fun i ↦ (i, r)))

/-- **Watts–Strogatz graph law.** Let $k\ge1$ and $n>2k$, and let $p\in[0,1]$. The vertices are
the residues $0,\dots,n-1$ modulo $n$. Start from the $2k$-regular ring lattice, in which distinct
vertices are adjacent when they differ by $1,\dots,k$ modulo $n$. Its $nk$ edges are the clockwise
slots $(i,r)$, one for each vertex $i$ and each offset $1\le r\le k$: slot $(i,r)$ joins its fixed
source $i$ to its target, initially $i+r$ modulo $n$. In increasing order of $r$ and then of $i$,
independently attempt to rewire each slot with probability $p$. On an attempt choose uniformly
among vertices other than the source that are not adjacent to it before deletion, and make that
vertex the slot's new target. If there are none, or the coin fails, keep the old edge. The
outcome is the simple graph whose edges join each slot's source to its target. This gives a
probability distribution on undirected simple graphs.

Sources:
- D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
  [Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1),
  for the clockwise laps, uniform reconnection, and exclusion of duplicate edges. Their $k$ is
  total degree. The model here excludes the source itself as a new endpoint, tests eligibility
  before deletion and keeps the edge if there is no candidate; these are this definition's
  conventions, which the figure does not explicitly specify.
- [M. E. J. Newman, *Networks: An Introduction* (Section 15.1)][newman2010networks]
  (not read; unverified), for the model. -/
noncomputable def wattsStrogatz (n k : ℕ) [NeZero n] (p : I) : PMF (SimpleGraph (Fin n)) :=
  (visit p (schedule n k) (latticeTarget n k)).map slotGraph

private theorem visit_valid (p : I) (order : List (Slots n k)) {t : Target n k} (ht : valid t) :
    ∀ u ∈ (visit p order t).support, valid u := by
  induction order generalizing t with
  | nil => intro u hu; exact PMF.mem_support_pure_iff .. |>.mp hu ▸ ht
  | cons e rest ih =>
    intro u hu; obtain ⟨j, hj, remaining⟩ := (PMF.mem_support_bind_iff ..).mp hu
    exact ih (update_valid ht e j (endpoint_support p hj)) u remaining

private theorem mass_zero (t : Target n k) (e : Slots n k) :
    rewiredEndpoint 0 t e = PMF.pure (t e) := by
  classical
  have eq : coin 0 = PMF.pure false := by simp [coin]
  unfold rewiredEndpoint; split <;> simp [eq]

private theorem visit_zero (order : List (Slots n k)) (t : Target n k) :
    visit 0 order t = PMF.pure t := by
  induction order generalizing t with
  | nil => rfl
  | cons e rest ih => simp [visit, mass_zero, ih]

/-- **Conservation under Watts–Strogatz rewiring.** For $k\ge1$ and $n>2k$, every supported
outcome has $nk$ distinct undirected edges, average degree $2k$, and at least $k$ neighbors
at every vertex. At probability zero the graph law is concentrated on the lattice. At
probability one the minimum-degree guarantee still holds; uniformity over graphs is not
assumed.

Sources:
- D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
  [Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1), for preservation of the vertex and edge counts.
- A. Barrat and M. Weigt, *On the properties of small-world network models*,
  [§II, p. 2](https://arxiv.org/pdf/cond-mat/9903411v2#page=2),
  for the minimum of $k$ neighbors even at $p=1$, with $k$ neighbors initially on either side. -/
theorem wattsStrogatz_invariants (n k : ℕ) [NeZero n] (hn : 2 * k < n) (p : I) :
    wattsStrogatz n k 0 = PMF.pure (ringLattice n k) ∧
    ∀ G ∈ (wattsStrogatz n k p).support, G.edgeSet.ncard = n * k ∧
      (∑ v, (G.neighborSet v).ncard) = n * (2 * k) ∧ ∀ v, k ≤ (G.neighborSet v).ncard := by
  classical
  constructor
  · simp [wattsStrogatz, visit_zero, PMF.pure_map, lattice_eq hn]
  intro G h; obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  have ht := visit_valid p _ (lattice_valid hn) _ hu
  have card := edge_count ht
  refine ⟨card, ?_, ?_⟩
  · have count : (slotGraph u).edgeFinset.card = n * k := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]; exact card
    simp_rw [ncard_neighborSet]; rw [sum_degrees_eq_twice_card_edges, count]; ac_rfl
  · intro v
    have inj : Function.Injective (fun r : Fin k ↦ u (v, r)) := by
      intro a b h; have pair := ht.2 (show ends u (v, a) = ends u (v, b) by simp [ends, h])
      exact congrArg Prod.snd pair
    have sub : Set.range (fun r : Fin k ↦ u (v, r)) ⊆ (slotGraph u).neighborSet v := by
      rintro _ ⟨r, rfl⟩; exact (slot_adj ht ..).mpr (.inl ⟨r, rfl⟩)
    simpa [Set.ncard_range_of_injective inj] using Set.ncard_le_ncard sub

private noncomputable def shortcut (n : ℕ) (p : I) : PMF (Option (Sym2 (Fin n))) := by
  classical
  let C := (⊤ : SimpleGraph (Fin n)).edgeFinset
  exact if h : C.Nonempty then (coin p).bind fun b ↦
    if b then (PMF.uniformFinset C h).map some else PMF.pure none
  else PMF.pure none

private theorem shortcut_hit {u v : Fin n} (uv : u ≠ v) (p : I) :
    shortcut n p (some s(u, v)) = (toNNReal p : ℝ≥0∞) / (n.choose 2 : ℕ) := by
  classical
  let C := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have mem : s(u, v) ∈ C := mem_edgeFinset.mpr uv
  have hit (h : C.Nonempty) : ((PMF.uniformFinset C h).map some) (some s(u, v)) =
      (C.card : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single s(u, v)]
    · simp [mem]
    · intro x ne; simp [Ne.symm ne]
  have full : C.card = n.choose 2 := by
    change (⊤ : SimpleGraph (Fin n)).edgeFinset.card = _
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  unfold shortcut
  rw [dite_eq_left (show C.Nonempty from ⟨_, mem⟩), PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, Option.some_ne_none,
    mul_zero, add_zero, coin_apply]
  change (toNNReal p : ℝ≥0∞) * ((PMF.uniformFinset C _).map some) (some s(u, v)) = _
  rw [hit, full, div_eq_mul_inv]

private def applyDraw {α : Type*} [DecidableEq α] : Option α → Finset α → Finset α
  | none, F => F
  | some a, F => insert a F

private noncomputable def draws {α : Type*} [DecidableEq α] (d : PMF (Option α)) :
    ℕ → PMF (Finset α)
  | 0 => PMF.pure ∅
  | m + 1 => d.bind fun j ↦ (draws d m).map (applyDraw j)

private theorem draws_miss {α : Type*} [Finite α] [DecidableEq α] (d : PMF (Option α))
    (a : α) (m : ℕ) : ((draws d m).map (fun F ↦ decide (a ∉ F))) true = (1 - d (some a)) ^ m := by
  let _ := Fintype.ofFinite α
  let f := fun F : Finset α ↦ decide (a ∉ F)
  change ((draws d m).map f) true = _
  induction m with
  | zero => simp [draws, PMF.pure_map, PMF.pure_apply, f]
  | succ m ih =>
    let P := draws d m
    have eval (j : Option α) : ((P.map (applyDraw j)).map f) true =
        if j = some a then 0 else (P.map f) true := by
      rw [PMF.map_comp]; cases j with
      | none => rfl
      | some z =>
        by_cases eq : z = a
        · subst z; have c : f ∘ applyDraw (some a) = Function.const _ false := by
            funext F; simp [f, applyDraw]
          rw [c, PMF.map_const]; simp [PMF.pure_apply]
        · have c : f ∘ applyDraw (some z) = f := by funext F; simp [f, applyDraw, Ne.symm eq]
          simp [eq, c]
    let T := Finset.univ.erase (some a)
    have sum : ∑ j ∈ T, d j = 1 - d (some a) := by
      apply ENNReal.eq_sub_of_add_eq (d.apply_ne_top _)
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
      simpa only [tsum_fintype] using d.tsum_coe
    rw [draws, PMF.map_bind, PMF.bind_apply, tsum_fintype]
    change (∑ j, d j * ((P.map (applyDraw j)).map f) true) = _
    simp_rw [eval]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (some a))]
    simp only [ite_true, mul_zero, add_zero]
    change (∑ j ∈ T, _) = _
    calc
      _ = ∑ j ∈ T, d j * (P.map f) true := Finset.sum_congr rfl (fun j hj ↦ by
        rw [ite_eq_right (Finset.mem_erase.mp hj).1])
      _ = _ := by rw [← Finset.sum_mul, sum, show (P.map f) true = _ from ih, pow_succ']

/-- **Newman–Watts shortcut graph law.** Begin with the ring lattice and make $nk$ fresh
shortcut trials. For $n\ge2$ a trial selects a uniform unordered pair of distinct vertices with
probability $p$ and otherwise adds nothing; for $n=1$ it always adds nothing. Take the union
with the original edges. Repeated shortcuts are independent proposals but give just one edge in the resulting simple graph.

Source: M. E. J. Newman and D. J. Watts, *Renormalization group analysis of the small-world
network model*, [pp. 1–2](https://arxiv.org/pdf/cond-mat/9903357v1#page=1), for addition of uniform shortcuts without deleting lattice edges.
The precise trial law is defined here: $nk$ independent Bernoulli decisions, uniform distinct
pairs, and repeated proposals merged. For $n>2k$ there is one trial per original edge. -/
noncomputable def newmanWatts (n k : ℕ) [NeZero n] (p : I) : PMF (SimpleGraph (Fin n)) :=
  (draws (shortcut n p) (n * k)).map (fun F : Finset (Sym2 (Fin n)) ↦
    fromEdgeSet ((ringLattice n k).edgeSet ∪ (F : Set _)))

open scoped Classical in
/-- **Shortcut connectivity and exact probability of missing a nonedge.** For $k\ge1$ and
$n>2k$, every Newman–Watts outcome contains the ring lattice and hence is connected. For any
distinct vertices not adjacent on the lattice, the probability they remain nonadjacent after
all trials is $(1-p/\binom n2)^{nk}$, counting repeated proposals without treating them as
new edges. Lattice edges are always present.

Source: M. E. J. Newman and D. J. Watts, *Renormalization group analysis of the small-world
network model*, [pp. 1–2](https://arxiv.org/pdf/cond-mat/9903357v1#page=1), for retained lattice edges and uniformly chosen shortcuts.
The exact finite miss probability is not stated there; it is proved here for $nk$ independent
trials with uniform unordered pairs of distinct vertices. -/
theorem newmanWatts_shortcuts (n k : ℕ) [NeZero n] (hk : 0 < k) (hn : 2 * k < n) (p : I) :
    (∀ G ∈ (newmanWatts n k p).support, ringLattice n k ≤ G ∧ G.Connected) ∧
    ∀ u v : Fin n, u ≠ v → ¬ (ringLattice n k).Adj u v →
      ((newmanWatts n k p).map (fun G ↦ decide (¬ G.Adj u v))) true =
        (1 - (toNNReal p : ℝ≥0∞) / (n.choose 2 : ℕ)) ^ (n * k) := by
  classical
  let L := ringLattice n k
  let project := fun F : Finset (Sym2 (Fin n)) ↦ fromEdgeSet (L.edgeSet ∪ (F : Set _))
  let d := shortcut n p
  have sub (F) : L ≤ project F := (le_fromEdgeSet_iff ..).mpr Set.subset_union_left
  refine ⟨?_, ?_⟩
  · intro G hG
    change G ∈ ((draws d (n * k)).map project).support at hG
    obtain ⟨F, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hG
    exact ⟨sub F, ((ringLattice_invariants n k hk hn).2.2).mono (sub F)⟩
  · intro u v ne old
    change (((draws d (n * k)).map project).map (fun G ↦ decide (¬ G.Adj u v))) true = _
    rw [PMF.map_comp]
    have comp : (fun G : SimpleGraph (Fin n) ↦ decide (¬ G.Adj u v)) ∘ project =
        (fun F ↦ decide (s(u, v) ∉ F)) := by
      funext F; simp [project, fromEdgeSet_adj, L, ne, old]
    rw [comp, draws_miss, show d (some s(u, v)) = _ from shortcut_hit ne p]

/-- **Clockwise scan and attainable Watts–Strogatz graphs.** The $nk$ slots are visited once
in offset-first, vertex-second order. A final graph has positive probability exactly when it
can be obtained by a sequence of supported endpoint choices, each evaluated on the assignment
left by the preceding choices. Only the target of the current slot is updated.

Source: D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
[Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1),
for the successive clockwise laps. The characterization of the support by sequences of
conditional endpoint choices is proved here. -/
theorem wattsStrogatz_scan (n k : ℕ) [NeZero n] (p : I) :
    let order := (List.finRange k).flatMap (fun r ↦ (List.finRange n).map (fun i ↦ (i, r)))
    let init := fun e : Fin n × Fin k ↦ e.1 + Fin.ofNat n (e.2.val + 1)
    order.Nodup ∧ (∀ e : Fin n × Fin k, e ∈ order) ∧ order.length = n * k ∧
      ∀ G, G ∈ (wattsStrogatz n k p).support ↔
        order.foldr (fun e (rest : (Fin n × Fin k → Fin n) → Prop) t ↦
          ∃ j ∈ (rewiredEndpoint p t e).support, rest (Function.update t e j))
          (fun t ↦ slotGraph t = G) init := by
  intro order init
  have prod : order = ((List.finRange k) ×ˢ (List.finRange n)).map Prod.swap := by
    simp [order, SProd.sprod, List.product, List.map_flatMap, List.map_map, Function.comp_def]
  have once : order.Nodup := prod ▸
    ((List.nodup_finRange k).product (List.nodup_finRange n)).map Prod.swap_injective
  have cover (e : Slots n k) : e ∈ order := by
    rw [prod]; exact List.mem_map.mpr ⟨e.swap, List.mem_product.mpr
      ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩
  refine ⟨once, cover, by rw [prod, List.length_map, List.length_product]; simp [Nat.mul_comm], ?_⟩
  intro G
  have trace (l : List (Slots n k)) (t : Target n k) : G ∈ ((visit p l t).map slotGraph).support ↔
      l.foldr (fun e (rest : Target n k → Prop) t ↦ ∃ j ∈ (rewiredEndpoint p t e).support,
        rest (Function.update t e j)) (fun t ↦ slotGraph t = G) t := by
    induction l generalizing t with
    | nil => simp [visit, PMF.pure_map, eq_comm]
    | cons e rest ih =>
      simp only [visit, PMF.map_bind, PMF.mem_support_bind_iff, List.foldr_cons, ih]
  exact trace order init

/-- **A saturated ring lattice cannot be rewired.** At $n=2k+1$ every slot assignment in the
Watts–Strogatz law projects to the complete graph almost surely, for every $p$ including one.
There is no legal replacement for any edge.

Source: D. Watts and S. Strogatz, *Collective dynamics of small-world networks*,
[Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1), for the prohibition on duplicate edges.
The pure law in this boundary case is proved here under the convention that a saturated
source keeps its edge. -/
theorem wattsStrogatz_saturated (k : ℕ) (p : I) :
    wattsStrogatz (2 * k + 1) k p = PMF.pure ⊤ := by
  classical
  let n := 2 * k + 1
  let _ : NeZero n := ⟨by dsimp [n]; omega⟩
  let law := wattsStrogatz n k p
  have only (G : SimpleGraph (Fin n)) (live : G ∈ law.support) : G = ⊤ := by
    have edges := ((wattsStrogatz_invariants n k (by omega) p).2 G live).1
    apply edgeFinset_inj.mp
    apply Finset.eq_of_subset_of_card_le (edgeFinset_subset_edgeFinset.mpr le_top)
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, ← Set.ncard_coe_finset,
      coe_edgeFinset, edges]
    dsimp [n]; rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [show (2 * k + 1) * (2 * k) = ((2 * k + 1) * k) * 2 by ac_rfl,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hs : law.support = {⊤} :=
    Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨law.support_nonempty, only⟩
  ext G
  by_cases hg : G = ⊤
  · subst G; simpa using (law.apply_eq_one_iff ⊤).mpr hs
  · simpa [PMF.pure_apply, hg] using (law.apply_eq_zero_iff G).mpr (by simp [hs, hg])

end SimpleGraph.SmallWorld

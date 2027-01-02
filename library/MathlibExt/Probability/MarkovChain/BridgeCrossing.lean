/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
import MathlibExt.Probability.Statistics.WaldInequalities
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Occupation before crossing a bridge

On a finite connected network with positive edge conductances, start a conductance-weighted
random walk at the endpoint $u$ of a bridge $u$–$v$.
For every vertex on the starting shore, its expected occupation before hitting $v$
is its weighted degree divided by the bridge weight. The occupation is zero off the
shore. Summing gives the directional means of the essential-edge lemma. The same
calculation handles signed rewards and yields the crossing-time variance.

The proof sums the one-step equation over the starting shore. Symmetry cancels
internal edges, leaving only the bridge. Applied to hitting tails marked by the
current vertex, this gives a telescoping sum. Summing the shifted identity once
more counts ordered pairs of times before the hit, proving square integrability
and the second-moment formula without any independent-excursion assumption.

Source: D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on
Graphs* (2002, recompiled 2014), Lemma 5.1, (5.1)–(5.4),
[pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). The occupation,
reward and general-bridge variance identities are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Matrix
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.MarkovChainPath (shiftPath)
open scoped ENNReal Topology Matrix
namespace MathlibExt.Probability.BridgeCrossing

variable {n : ℕ}
local notation "V" => Fin (n + 2)
local notation "Ω" => ℕ → Fin (n + 2)

/-- **Connected conductance graph.** A finite connected simple graph with nonnegative
real symmetric weights, positive exactly on adjacent pairs. There are at least two
vertices, so every weighted degree is positive. There are no self-loops.

Source: Aldous and Fill, *Reversible Markov Chains and Random Walks on Graphs*,
[Chapter 5, Lemma 5.1, p. 159](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public structure Network (n : ℕ) where
  /-- The loopless undirected support graph. -/
  graph : SimpleGraph (Fin (n + 2))
  /-- Every vertex can be reached from every other. -/
  connected : graph.Connected
  /-- Edge conductances, extended by zero off the support. -/
  w : Fin (n + 2) → Fin (n + 2) → ℝ
  /-- Conductances are nonnegative. -/
  nonneg : ∀ i j, 0 ≤ w i j
  /-- Both orientations of an edge have the same conductance. -/
  symmetric : ∀ i j, w i j = w j i
  /-- The positive entries are exactly the adjacent pairs. -/
  positive : ∀ i j, 0 < w i j ↔ graph.Adj i j

variable (W : Network n)

/-- **Weighted degree.** Sum the outgoing edge conductances at a vertex.

Source: Aldous–Fill,
[Lemma 5.1, (5.1)–(5.2)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
@[expose] public def degree (x : V) := ∑ y, W.w x y

/-- **Positive weighted degree.** In a connected network on at least two vertices,
each vertex has a neighbor of positive conductance.

Source: normalization for the weighted walk in Aldous–Fill,
[Lemma 5.1](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public theorem deg_pos (x : V) : 0 < degree W x := by
  obtain ⟨y, h⟩ := W.connected.preconnected.exists_adj_of_nontrivial x
  exact ((W.positive ..).mpr h).trans_le (single_le_sum (fun j _ ↦ W.nonneg x j) (mem_univ y))

/-- **Conductance-weighted random walk.** Move from $x$ to $y$ with probability
$w(x,y)/d(x)$, where $d(x)$ is the weighted degree.

Source: Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
@[expose] public def chain : StochasticMatrix (n + 1) where
  prob x y := W.w x y / degree W x
  nonneg x y := div_nonneg (W.nonneg ..) (deg_pos W x).le
  row_sum x := by rw [← sum_div]; exact div_self (deg_pos W x).ne'

/-- **Path law from a vertex.** The canonical Markov path law of the conductance
walk, with a Dirac initial state. All rewards below count time zero but not the hit.

Source: finite path interpretation of Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public abbrev law (x : V) := markovChainMeasure (finiteChainKernel (chain W)) (Measure.dirac x)

/-- **First hit of the target.** The first time the sampled path visits $v$, with
value infinity if it never does. Starting at the target gives zero.

Source: Aldous–Fill,
[Lemma 5.1, p. 159](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
@[expose] public def hit (v : V) := hittingAfter (fun k (z : Ω) ↦ z k) {v} 0

/-- **Mean hitting time.** Integrate the actual first hitting time. On a connected
finite conductance graph the integral is finite, so its real value loses no mass.

Source: Aldous–Fill,
[Lemma 5.1, (5.1)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
@[expose] public def mean (x v : V) := (∫⁻ z, ENat.toENNReal (hit v z) ∂law W x).toReal

private lemma reaches (x v : V) : ∃ k, 0 < ((chain W).toMatrix ^ k) x v := by
  apply (Matrix.exists_pow_apply_pos_iff_reflTransGen (chain W).nonneg x v).mpr
  have h := (W.graph.reachable_iff_reflTransGen x v).mp (W.connected.preconnected x v)
  exact Relation.ReflTransGen.mono
    (fun i j a ↦ div_pos ((W.positive i j).mpr a) (deg_pos W i)) x v h
/-- **Almost-sure hitting.** In a finite connected conductance network the walk
started anywhere reaches each specified vertex in finite time almost surely.

Source: the finite-network setting of Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public theorem hits (x v : V) : ∀ᵐ z ∂law W x, hit v z < ⊤ := by
  apply ae_hittingAfter_lt_top; intro i _
  obtain ⟨k, h⟩ := reaches W i v
  rw [← StochasticMatrix.matPow_eq_pow, ← measureReal_eval_eq_matPow] at h
  apply lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp h).1; apply measure_mono; intro z hz
  exact (hittingAfter_coord_lt_top_iff ..).mpr ⟨k, hz⟩
private lemma mean_eqn (v : V) :
    (∀ x, (∫⁻ z, ENat.toENNReal (hit v z) ∂law W x) < ⊤) ∧
    (∀ x ≠ v, mean W x v = 1 + ∑ y, (chain W).prob x y * mean W y v) ∧ mean W v v = 0 := by
  have h := lintegral_hittingAfter_unique (chain W) {v} (fun x ↦ hits W x v)
  exact ⟨h.1, fun x hx ↦ h.2.1 x hx, h.2.2.1 v rfl⟩

/-- **Starting shore of a bridge.** The component reachable from $u$ after deleting
the undirected edge $\{u,v\}$. The formulae assume `IsBridge` for that edge in the
original connected graph. No cut is supplied as input.

Source: $A(u,v)$ in Aldous–Fill,
[Lemma 5.1, p. 159](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
@[expose] public def shore (u v : V) : Finset V := by
  classical exact univ.filter fun x ↦ (W.graph.deleteEdges {s(u, v)}).Reachable u x

private structure Cut (u v : V) (S : Finset V) : Prop where
  src : u ∈ S
  dst : v ∉ S
  weight : 0 < W.w u v
  cross : ∀ x ∈ S, ∀ y ∉ S, W.graph.Adj x y → x = u ∧ y = v

private lemma cut {u v : V} (h : W.graph.IsBridge s(u, v)) : Cut W u v (shore W u v) := by
  classical
  have src : u ∈ shore W u v := by simp [shore]
  have dst : v ∉ shore W u v := by simpa [shore, SimpleGraph.isBridge_iff] using h
  refine ⟨src, dst, (W.positive ..).mpr (h.reachable_iff_adj.mp (W.connected.preconnected ..)), ?_⟩
  intro x hx y hy a
  by_cases e : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · contradiction
  · exfalso; apply hy; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    exact (mem_filter.mp hx).2.trans (SimpleGraph.deleteEdges_adj.mpr ⟨a, e⟩).reachable
private lemma Cut.flip {u v : V} {S : Finset V} (h : Cut W u v S) : Cut W v u Sᶜ := by
  refine ⟨mem_compl.mpr h.dst, by simpa using h.src, by rw [W.symmetric]; exact h.weight, ?_⟩
  intro i hi j hj adj
  have k := h.cross j (by simpa using hj) i (mem_compl.mp hi) adj.symm; exact k.symm

-- Sum the weighted Poisson equation over the shore. Internal terms cancel in pairs;
-- the only nonzero term across the cut is the oriented bridge.
private lemma flux {u v : V} {S : Finset V} (h : Cut W u v S) (f : V → ℝ) :
    ∑ i ∈ S, degree W i * (f i - ∑ j, (chain W).prob i j * f j) = W.w u v * (f u - f v) := by
  classical
  let g (i j : V) := W.w i j * (f i - f j)
  have localEq i : degree W i * (f i - ∑ j, (chain W).prob i j * f j) = ∑ j, g i j := by
    rw [mul_sub, mul_sum]
    calc
      _ = (∑ j, W.w i j * f i) - ∑ j, W.w i j * f j := by
        congr 1
        · simp [degree, sum_mul]
        · apply sum_congr rfl; intro j _; change _ * (_ / _ * _) = _
          field_simp [(deg_pos W i).ne']
      _ = _ := by simp [g, mul_sub, sum_sub_distrib]
  have cancel : (∑ i ∈ S, ∑ j ∈ S, g i j) = 0 := by
    have neg (i j) : g i j = -(g j i) := by dsimp [g]; rw [W.symmetric i j]; ring
    have eq : (∑ i ∈ S, ∑ j ∈ S, g i j) = -(∑ j ∈ S, ∑ i ∈ S, g i j) := by
      simp_rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; exact neg i j
    conv_rhs at eq => rw [sum_comm]
    linarith only [eq]
  have out (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ Sᶜ) (bad : ¬(i = u ∧ j = v)) : g i j = 0 := by
    have z : W.w i j = 0 := le_antisymm
      (le_of_not_gt (fun a ↦ bad (h.cross i hi j (mem_compl.mp hj) ((W.positive ..).mp a))))
      (W.nonneg ..)
    simp [g, z]
  have cross : (∑ i ∈ S, ∑ j ∈ Sᶜ, g i j) = g u v := by
    rw [sum_eq_single u]
    · exact sum_eq_single_of_mem v (mem_compl.mpr h.dst)
        (fun j hj ne ↦ out u h.src j hj (fun a ↦ ne a.2))
    · intro i hi ne; exact sum_eq_zero fun j hj ↦ out i hi j hj (fun a ↦ ne a.1)
    · exact fun hu ↦ (hu h.src).elim
  simp_rw [localEq, ← sum_add_sum_compl S (g _)]; rw [sum_add_distrib, cancel, zero_add, cross]

private def E (v : V) (A : Set V) (t : ℕ) := {z : Ω | (t : WithTop ℕ) < hit v z ∧ z t ∈ A}
private def prob (v : V) (A : Set V) (t : ℕ) (x : V) := (law W x).real (E v A t)
private lemma Emeas (v : V) (A : Set V) (t : ℕ) : MeasurableSet (E v A t) :=
  (measurableSet_lt_hittingAfter_coord {v} t).inter
    (measurable_pi_apply t (Set.toFinite A).measurableSet)
open scoped Classical in
private lemma initial (v : V) (A : Set V) (x : V) :
    prob W v A 0 x = if x ≠ v ∧ x ∈ A then 1 else 0 := by
  classical
  have e : ∀ z : Ω, z 0 = x → (z ∈ E v A 0 ↔ x ≠ v ∧ x ∈ A) := by
    intro z hz; change (((0 : ℕ) : WithTop ℕ) < hit v z ∧ _) ↔ _
    unfold hit; rw [lt_hittingAfter_coord_iff]; simp [hz]
  by_cases h : x ≠ v ∧ x ∈ A
  · rw [prob, measureReal_def, measure_congr_of_eval_zero (chain W) x (F := Set.univ)
      (by intro z hz; simp [e z hz, h])]; simp [h]
  · rw [prob, measureReal_def, measure_congr_of_eval_zero (chain W) x (F := ∅)
      (by intro z hz; simp [e z hz, h])]; simp [h]
private lemma boundary (v : V) (A : Set V) (t : ℕ) : prob W v A t v = 0 := by
  rw [prob, measureReal_def, measure_eq_zero_of_eval_zero (chain W) v (by
    intro z hz eq; exact (lt_hittingAfter_coord_iff {v} z t).mp hz.1 0 (Nat.zero_le _) eq)]; rfl
private lemma step {x v : V} (hx : x ≠ v) (A : Set V) (t : ℕ) :
    prob W v A (t + 1) x = ∑ y, (chain W).prob x y * prob W v A t y := by
  rw [prob, measureReal_def, measure_congr_of_eval_zero (chain W) x
      (F := shiftPath 1 ⁻¹' E v A t) (by
    intro z hz; change ((t + 1 : ℕ) < hit v z ∧ _) ↔ ((t : WithTop ℕ) < hit v (shiftPath 1 z) ∧ _)
    unfold hit; rw [lt_hittingAfter_coord_iff, lt_hittingAfter_coord_iff]
    have eq : shiftPath 1 z t = z (t + 1) := by simp [shiftPath, Nat.add_comm]
    rw [eq]; apply and_congr_left; intro _; constructor
    · intro no s hs; exact no (1 + s) (by omega)
    · intro no s hs; cases s with
      | zero => simpa [hz] using hx
      | succ s => simpa [shiftPath, Nat.add_comm] using no s (by omega)),
    measureReal_preimage_shiftPath_one (chain W) x (Emeas ..)]; rfl
private lemma survival (v x : V) : HasSum (fun t ↦ prob W v Set.univ t x) (mean W x v) := by
  have eq := lintegral_enat_eq_tsum (law W x) (T := hit v) (measurableSet_lt_hittingAfter_coord {v})
  change (∫⁻ z, ENat.toENNReal (hit v z) ∂law W x) = _ at eq
  have fin := (mean_eqn W v).1 x
  rw [mean, eq, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  simpa [prob, E, measureReal_def] using ENNReal.hasSum_toReal (eq ▸ fin.ne)
private lemma summable_prob (v x : V) (A : Set V) : Summable (fun t ↦ prob W v A t x) :=
  Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun t ↦ measureReal_mono (s₂ := E v Set.univ t)
      (fun z (h : z ∈ E v A t) ↦ ⟨h.1, Set.mem_univ _⟩) (measure_ne_top (law W x) _))
    (survival W v x).summable

private def avg (S : Finset V) (u v : V) (f : V → ℝ) := ∑ i ∈ S, degree W i / W.w u v * f i
private lemma avg_sub {S : Finset V} {u v : V} (h : Cut W u v S) (f g : V → ℝ) (fv : f v = 0)
    (hg : ∀ i ∈ S, g i = ∑ j, (chain W).prob i j * f j) :
    avg W S u v f - avg W S u v g = f u := by
  have e := flux W h f; rw [fv, sub_zero] at e
  have l : avg W S u v f - avg W S u v g =
      (∑ i ∈ S, degree W i * (f i - ∑ j, (chain W).prob i j * f j)) / W.w u v := by
    rw [sum_div, avg, avg, ← sum_sub_distrib]; apply sum_congr rfl; intro i hi; rw [hg i hi]; ring
  rw [l, e]; field_simp [h.weight.ne']

-- Sum the boundary flux starting at time k, not just at zero. This shifted identity
-- also computes the second moment without assuming that it exists in advance.
private lemma sweep {S : Finset V} {u v : V} (h : Cut W u v S) (A : Set V) (k : ℕ) :
    HasSum (fun t ↦ prob W v A (k + t) u) (avg W S u v (prob W v A k)) := by
  let F (t : ℕ) := avg W S u v (prob W v A (k + t))
  have dif (t) : F t - F (t + 1) = prob W v A (k + t) u := by
    apply avg_sub W h _ _ (boundary W ..); intro i hi
    exact step W (x := i) (v := v) (fun e ↦ h.dst ((congrArg (fun t ↦ t ∈ S) e).mp hi)) A (k + t)
  have lim : Tendsto F atTop (𝓝 0) := by
    have z (i : V) := ((summable_prob W v i A).tendsto_atTop_zero.comp
      (tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop b).mono fun t (ht : b ≤ t) ↦ by
        change b ≤ k + t
        omega)).const_mul (degree W i / W.w u v)
    simpa only [F, avg, mul_zero, sum_const_zero, Function.comp_def] using
      tendsto_finsetSum S (fun i _ ↦ z i)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ measureReal_nonneg) _).mpr
  have tel (t : ℕ) : F 0 - F t = ∑ j ∈ range t, prob W v A (k + j) u := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, ← ih, ← dif]; ring
  simpa only [F, Nat.add_zero, sub_zero, prob] using
    ((tendsto_const_nhds (x := F 0)).sub lim).congr tel

/-- **Occupation count before the first hit.** Count visits to a vertex in $A$ at
times strictly before $T_v$. Time zero is included when the starting vertex belongs
to $A$ and is not $v$. This nonnegative sum is defined even on a path that never hits.

Source: occupation refinement derived here from Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
@[expose] public def visitsBefore (v : V) (A : Set V) (z : Ω) : ℝ≥0∞ := by
  classical exact ∑' t : ℕ, if (t : WithTop ℕ) < hit v z ∧ z t ∈ A then 1 else 0

/-- **Occupation law for a bridge crossing.** Starting at $u$, the expected number
of pre-hit visits to $A$ is the sum of the weighted degrees in $A$ on the $u$ shore,
divided by $w(u,v)$. In particular it is zero for a set entirely on the other side.

Source: derived here for the essential edge of Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public theorem occupation {u v : V} (br : W.graph.IsBridge s(u, v)) (A : Set V) :
    (∫⁻ z, visitsBefore v A z ∂law W u) =
      ENNReal.ofReal ((∑ i ∈ shore W u v, A.indicator (degree W) i) / W.w u v) := by
  classical
  let S := shore W u v; have h := cut W br
  have s := sweep W h A 0; simp only [Nat.zero_add] at s
  have eq : avg W S u v (prob W v A 0) = (∑ i ∈ S, A.indicator (degree W) i) / W.w u v := by
    rw [avg, sum_div]; apply sum_congr rfl; intro i hi
    have ne : i ≠ v := fun e ↦ h.dst ((congrArg (fun t ↦ t ∈ S) e).mp hi)
    by_cases ai : i ∈ A <;> simp [initial, ne, ai, Set.indicator]
  rw [show (fun z : Ω ↦ visitsBefore v A z) = fun z ↦ ∑' t, (E v A t).indicator (1 : Ω → ℝ≥0∞) z by
    funext z; simp only [visitsBefore, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply],
    lintegral_tsum (fun t ↦ (measurable_one.indicator (Emeas v A t)).aemeasurable)]
  simp_rw [lintegral_indicator_one (Emeas ..)]
  rw [← eq, ← s.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (f := fun t ↦ prob W v A t u) (fun _ ↦ measureReal_nonneg) s.summable]
  exact tsum_congr (fun _ ↦ (ofReal_measureReal (measure_ne_top _ _)).symm)

/-- **Occupation of one vertex.** The mean number of visits to $i$ before the first
crossing from $u$ to $v$ is $d(i)/w(u,v)$ on the starting shore and zero otherwise.

Source: derived here for the bridge in Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public theorem occupation_singleton {u v : V} (br : W.graph.IsBridge s(u, v)) (i : V) :
    (∫⁻ z, visitsBefore v {i} z ∂law W u) =
      ENNReal.ofReal (if i ∈ shore W u v then degree W i / W.w u v else 0) := by
  classical
  rw [occupation W br]; by_cases ins : i ∈ shore W u v <;> simp [Set.indicator_apply, ins]

private lemma mean_cut {u v : V} {S : Finset V} (h : Cut W u v S) :
    mean W u v = (∑ i ∈ S, degree W i) / W.w u v := by
  have b := mean_eqn W v
  have e := flux W h (fun i ↦ mean W i v); rw [b.2.2, sub_zero] at e
  have eq (i) (hi : i ∈ S) : mean W i v - ∑ j, (chain W).prob i j * mean W j v = 1 := by
    have ne : i ≠ v := fun a ↦ h.dst ((congrArg (fun t ↦ t ∈ S) a).mp hi)
    linarith only [b.2.1 i ne]
  rw [eq_div_iff h.weight.ne', mul_comm, ← e]
  apply sum_congr rfl; intro i hi; rw [eq i hi, mul_one]

/-- **Mean and commute time across an essential edge.** The mean first passage from
$u$ to $v$ is the total weighted degree of the starting shore divided by the bridge
weight. The reverse passage uses the complementary shore, hence their sum is the
total weighted degree of the graph divided by $w(u,v)$.

Source: Aldous–Fill,
[Lemma 5.1, (5.1)–(5.2)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public theorem crossing_means {u v : V} (br : W.graph.IsBridge s(u, v)) :
    let S := shore W u v
    mean W u v = (∑ i ∈ S, degree W i) / W.w u v ∧ mean W v u = (∑ i ∈ Sᶜ, degree W i) / W.w u v ∧
    mean W u v + mean W v u = (∑ i, degree W i) / W.w u v := by
  intro S; have h := cut W br; have f := mean_cut W h
  have g := mean_cut W (h.flip W); rw [W.symmetric v u] at g
  exact ⟨f, g, by rw [f, g, ← add_div, sum_add_sum_compl]⟩

/-- **Internal-weight form of the essential-edge lemma.** The directional mean is one
plus twice the total internal undirected weight divided by the bridge weight; the
double sum here counts both orientations of each internal edge. This is a directional
identity, not only the commute-time formula.

Source: Aldous–Fill,
[Lemma 5.1, (5.1), p. 159](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public theorem internal_weights {u v : V} (br : W.graph.IsBridge s(u, v)) :
    mean W u v = 1 + (∑ i ∈ shore W u v, ∑ j ∈ shore W u v, W.w i j) / W.w u v := by
  let S := shore W u v; have h := cut W br
  have across (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ Sᶜ) (ne : ¬(i = u ∧ j = v)) : W.w i j = 0 :=
    le_antisymm
      (le_of_not_gt (fun p ↦ ne (h.cross i hi j (mem_compl.mp hj) ((W.positive ..).mp p))))
      (W.nonneg ..)
  have eq : (∑ i ∈ S, ∑ j ∈ Sᶜ, W.w i j) = W.w u v := by
    rw [sum_eq_single_of_mem u h.src (fun i hi ne ↦ sum_eq_zero
      (fun j hj ↦ across i hi j hj (fun e ↦ ne e.1)))]
    exact sum_eq_single_of_mem v (mem_compl.mpr h.dst)
      (fun j hj ne ↦ across u h.src j hj (fun e ↦ ne e.2))
  rw [mean_cut W h]; change (∑ i ∈ S, degree W i) / _ = _
  have split (i : V) : degree W i = (∑ j ∈ S, W.w i j) + (∑ j ∈ Sᶜ, W.w i j) :=
    (sum_add_sum_compl S (W.w i)).symm
  simp_rw [split]; rw [sum_add_distrib, eq]; field_simp [h.weight.ne']; exact add_comm _ _

private lemma add_hit {u v : V} {S : Finset V} (h : Cut W u v S) (i : V) (hi : i ∈ S) :
    mean W i v = mean W i u + mean W u v := by
  classical
  let m := mean W u v
  let f (j : V) := if j ∈ S then mean W j v - mean W j u else m
  let B : Set V := {j | j = u ∨ j ∉ S}
  have fix (j : V) (hj : j ∉ B) : f j = ∑ k, (chain W).prob j k * f k := by
    have ne : j ≠ u := fun e ↦ hj (Or.inl e)
    have ins : j ∈ S := by by_contra notin; exact hj (Or.inr notin)
    have jv : j ≠ v := fun e ↦ h.dst ((congrArg (fun t ↦ t ∈ S) e).mp ins)
    rw [show f j = mean W j v - mean W j u by simp [f, ins], (mean_eqn W v).2.1 j jv,
      (mean_eqn W u).2.1 j ne, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    apply sum_congr rfl; intro k _; by_cases kS : k ∈ S
    · simp [f, kS, mul_sub]
    · have w0 : W.w j k = 0 := le_antisymm
        (le_of_not_gt (fun p ↦ ne (h.cross j ins k kS ((W.positive ..).mp p)).1))
        (W.nonneg ..)
      simp [chain, w0]
  have e := Matrix.eq_of_harmonic (P := (chain W).toMatrix)
    (Matrix.mem_rowStochastic_iff_sum.mpr ⟨(chain W).nonneg, (chain W).row_sum⟩) (B := B)
    (fun j _ ↦ by obtain ⟨k, p⟩ := reaches W j u; exact ⟨k, u, Or.inl rfl, p⟩) (g := fun _ ↦ m) fix
    (fun j _ ↦ by
      rw [← sum_mul]; change m = (∑ k, (chain W).prob j k) * m
      simp [(chain W).row_sum])
    (fun j b ↦ by
      rcases b with eq | no
      · subst j; simp [f, h.src, (mean_eqn W u).2.2, m]
      · simp [f, no]) i
  simp only [f, ite_eq_left hi] at e; linarith only [e]

private lemma single_tail (k : ℕ) : (∑' t : ℕ, if t < k then (1 : ℝ≥0∞) else 0) = k := by
  rw [tsum_eq_sum (s := range k) (fun t ht ↦ by
    simp [show ¬ t < k from fun p ↦ ht (mem_range.mpr p)])]
  simp [filter_eq_self.mpr (fun t ht ↦ mem_range.mp ht)]
private def tri (k : ℕ) : ℝ≥0∞ := ∑' a : ℕ, ∑' b : ℕ, if a + b < k then 1 else 0
private lemma twice (k : ℕ) : 2 * tri k = (k : ℝ≥0∞) ^ 2 + k := by
  induction k with
  | zero => simp [tri]
  | succ k ih =>
    have e : tri (k + 1) = (k + 1 : ℕ) + tri k := by
      unfold tri
      rw [tsum_eq_zero_add' (f := fun a : ℕ ↦ ∑' b : ℕ, if a + b < k + 1 then (1 : ℝ≥0∞) else 0)
        CompleteLattice.summable]
      simp only [Nat.zero_add, single_tail, Nat.succ_add, Nat.succ_lt_succ_iff]
    rw [e, mul_add, ih]; push_cast; ring

private lemma double_tail {u v : V} {S : Finset V} (h : Cut W u v S) :
    (∑' k : ℕ, ∑' t : ℕ, (law W u) (E v Set.univ (k + t))) =
      ENNReal.ofReal (avg W S u v (fun i ↦ mean W i v)) := by
  have inside (k : ℕ) : (∑' t : ℕ, (law W u) (E v Set.univ (k + t))) =
      ENNReal.ofReal (avg W S u v (prob W v Set.univ k)) := by
    have e := sweep W h Set.univ k
    rw [← e.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (f := fun t ↦ prob W v Set.univ (k + t) u) (fun _ ↦ measureReal_nonneg) e.summable]
    exact tsum_congr (fun t ↦ (ofReal_measureReal (measure_ne_top _ _)).symm)
  have out (i : V) := (survival W v i).mul_left (degree W i / W.w u v)
  have H : HasSum (fun k ↦ avg W S u v (prob W v Set.univ k)) (avg W S u v (fun i ↦ mean W i v)) :=
    hasSum_sum (s := S) fun i _ ↦ out i
  have pos k : 0 ≤ avg W S u v (prob W v Set.univ k) :=
    sum_nonneg (fun i _ ↦ mul_nonneg (div_nonneg (deg_pos W i).le h.weight.le) measureReal_nonneg)
  simp_rw [inside]; rw [← H.tsum_eq, ENNReal.ofReal_tsum_of_nonneg pos H.summable]

/-- **Real elapsed crossing time.** Evaluate the first hit in real units, using zero
on the null event of never hitting in a connected finite network. `mean` instead
integrates the extended time without any fallback.

Source: the discrete-time first passage in Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
@[expose] public def elapsed (v : V) (z : Ω) : ℝ := ((hit v z).untopD 0 : ℕ)
private lemma elapsed_meas (v : V) : Measurable (elapsed v) := by
  have ht : Measurable (hit v) := by
    apply measurable_of_Iic; intro k; cases k using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      change MeasurableSet {z : Ω | hit v z ≤ (k : WithTop ℕ)}
      simpa only [hit, Set.compl_ofPred, not_lt]
        using (measurableSet_lt_hittingAfter_coord {v} k).compl
  exact (Measurable.of_discrete (f := fun j : ℕ ↦ (j : ℝ))).comp
    ((WithTop.measurable_untopD 0).comp ht)

private lemma moment_sum {u v : V} {S : Finset V} (h : Cut W u v S) :
    (∫⁻ z, ENNReal.ofReal ((elapsed v z) ^ 2) ∂law W u) + ENNReal.ofReal (mean W u v) =
      2 * ENNReal.ofReal (avg W S u v (fun i ↦ mean W i v)) := by
  let P := law W u
  let I (k : ℕ) := (E v Set.univ k).indicator (1 : Ω → ℝ≥0∞)
  have me (k) : Measurable (I k) := measurable_one.indicator (Emeas ..)
  have lin : (∫⁻ z, ∑' k : ℕ, ∑' t : ℕ, I (k + t) z ∂P) =
      ENNReal.ofReal (avg W S u v (fun i ↦ mean W i v)) := by
    rw [lintegral_tsum (fun k ↦ (Measurable.tsum (fun t ↦ me (k + t))).aemeasurable)]
    simp_rw [lintegral_tsum (fun t ↦ (me _).aemeasurable)]; unfold I
    simp_rw [lintegral_indicator_one (Emeas ..)]; exact double_tail W h
  have val : (fun z ↦ ENNReal.ofReal ((elapsed v z) ^ 2) + ENat.toENNReal (hit v z)) =ᵐ[P]
      fun z ↦ 2 * ∑' k : ℕ, ∑' t : ℕ, I (k + t) z := by
    filter_upwards [hits W u v] with z fin; obtain ⟨m, eq⟩ := WithTop.ne_top_iff_exists.mp fin.ne
    have pt (k : ℕ) : I k z = if k < m then 1 else 0 := by simp [I, Set.indicator, E, ← eq]
    simp only [pt, elapsed, ← eq, WithTop.untopD_coe, ENNReal.ofReal_pow (Nat.cast_nonneg m),
      ENNReal.ofReal_natCast]
    exact (twice m).symm
  have mval : ENNReal.ofReal (mean W u v) = ∫⁻ z, ENat.toENNReal (hit v z) ∂P :=
    ENNReal.ofReal_toReal ((mean_eqn W v).1 u).ne
  have meas : Measurable (fun z : Ω ↦ ENNReal.ofReal ((elapsed v z) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((elapsed_meas v).pow_const 2)
  rw [mval]
  change (∫⁻ z, ENNReal.ofReal ((elapsed v z) ^ 2) ∂P) +
    (∫⁻ z, ENat.toENNReal (hit v z) ∂P) = _
  rw [← lintegral_add_left (μ := P) (g := fun z ↦ ENat.toENNReal (hit v z)) meas,
    lintegral_congr_ae val,
    lintegral_const_mul _ (Measurable.tsum (fun k ↦ Measurable.tsum (fun t ↦ me (k + t)))), lin]

/-- **Variance of a bridge crossing.** Write $m=E_u T_v$. For the shore $S$ of $u$,
$\mathrm{Var}_u T_v=m^2-m+2\sum_{y\in S}d(y)E_y T_u/w(u,v)$. The last term accounts
for time spent returning to the gateway from inside the shore. The conclusion uses
Mathlib's variance of the actual path time, and the proof establishes square integrability.

Source: derived here from the occupation identity for Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public theorem crossing_variance {u v : V} (br : W.graph.IsBridge s(u, v)) :
    MemLp (elapsed v) 2 (law W u) ∧ ProbabilityTheory.variance (elapsed v) (law W u) =
      (mean W u v) ^ 2 - mean W u v +
        2 * (∑ i ∈ shore W u v, degree W i * mean W i u) / W.w u v := by
  let S := shore W u v; let m := mean W u v; let P := law W u
  have h := cut W br; have M := moment_sum W h
  have sm : (∫⁻ z, ENNReal.ofReal ((elapsed v z) ^ 2) ∂P) ≠ ⊤ := by
    have z : (∫⁻ z, ENNReal.ofReal ((elapsed v z) ^ 2) ∂P) + ENNReal.ofReal (mean W u v) ≠ ⊤ := by
      rw [M]; finiteness
    exact (ENNReal.add_ne_top.mp z).1
  have ms : MemLp (elapsed v) 2 P :=
    (memLp_two_iff_integrable_sq (elapsed_meas v).aestronglyMeasurable).mpr
    ⟨((elapsed_meas v).pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr sm.lt_top⟩
  have pos : 0 ≤ avg W S u v (fun i ↦ mean W i v) :=
    sum_nonneg (fun i _ ↦
      mul_nonneg (div_nonneg (deg_pos W i).le h.weight.le) ENNReal.toReal_nonneg)
  have realM := congrArg ENNReal.toReal M
  rw [ENNReal.toReal_add sm ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pos,
    ENNReal.toReal_ofReal (show 0 ≤ mean W u v from ENNReal.toReal_nonneg),
    ENNReal.toReal_ofNat] at realM
  have first : (∫ z, elapsed v z ∂P) = m := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := elapsed v) (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (elapsed_meas v).aestronglyMeasurable]
    apply congrArg ENNReal.toReal; apply lintegral_congr_ae
    filter_upwards [hits W u v] with z fin
    obtain ⟨k, eq⟩ := WithTop.ne_top_iff_exists.mp fin.ne
    simp only [elapsed, ← eq, WithTop.untopD_coe, ENNReal.ofReal_natCast]
    exact (ENat.toENNReal_coe k).symm
  have second : (∫ z, (elapsed v z) ^ 2 ∂P) + m = 2 * avg W S u v (fun i ↦ mean W i v) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((elapsed_meas v).pow_const 2).aestronglyMeasurable]; exact realM
  have avgEq : avg W S u v (fun i ↦ mean W i v) =
      (∑ i ∈ S, degree W i * mean W i u) / W.w u v + m ^ 2 := by
    have e (i : V) (hi : i ∈ S) : degree W i / W.w u v * mean W i v =
        degree W i * mean W i u / W.w u v + degree W i / W.w u v * m := by
      rw [add_hit W h i hi]; dsimp [m]; ring
    rw [avg, sum_congr rfl e, sum_add_distrib, ← sum_div, ← sum_mul, ← sum_div, ← mean_cut W h]
    change _ + m * m = _; ring
  refine ⟨ms, ?_⟩; rw [variance_eq_sub ms]
  change (∫ z, (elapsed v z) ^ 2 ∂P) - (∫ z, elapsed v z ∂P) ^ 2 = _
  rw [first]; rw [avgEq] at second; rw [mul_div_assoc]
  dsimp only [m, S] at *; linarith only [second]

/-- **Expected reward accumulated before crossing.** Pay a real amount $r(i)$ on
each pre-hit visit to $i$. Even for signed rewards the total is integrable, and its
expectation is the degree-weighted sum of the rewards on the starting shore divided
by the bridge weight. The values assigned on nonhitting paths do not affect the law.

Source: derived here by integrating the bridge occupation counts, refining Aldous–Fill,
[Lemma 5.1, pp. 159–160](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=159). -/
public theorem stopped_reward {u v : V} (br : W.graph.IsBridge s(u, v)) (r : V → ℝ) :
    let R (z : Ω) := ∑ i, r i * (visitsBefore v {i} z).toReal
    Integrable R (law W u) ∧ (∫ z, R z ∂law W u) =
      (∑ i ∈ shore W u v, r i * degree W i) / W.w u v := by
  classical
  intro R; let P := law W u; let S := shore W u v; let h := cut W br
  have me (i : V) : Measurable (visitsBefore v {i}) := by
    unfold visitsBefore; apply Measurable.tsum; intro t
    have mm : Measurable ((E v {i} t).indicator (1 : Ω → ℝ≥0∞)) :=
      measurable_one.indicator (Emeas ..)
    convert! mm using 1; funext z; by_cases ok : z ∈ E v {i} t
    · rw [Set.indicator_of_mem ok]; exact ite_eq_left ok
    · rw [Set.indicator_of_notMem ok]; exact ite_eq_right ok
  have val := occupation_singleton W br
  have finite (i) : (∫⁻ z, visitsBefore v {i} z ∂P) ≠ ⊤ := by rw [val]; finiteness
  have int (i) :=
    (integrable_toReal_of_lintegral_ne_top (me i).aemeasurable (finite i)).const_mul (r i)
  refine ⟨integrable_finsetSum _ (fun i _ ↦ int i), ?_⟩; dsimp only [R]
  rw [integral_finsetSum _ (fun i _ ↦ int i), sum_div]
  have term (i : V) : (∫ z, r i * (visitsBefore v {i} z).toReal ∂P) =
      if i ∈ S then r i * degree W i / W.w u v else 0 := by
    rw [integral_const_mul, integral_toReal (me i).aemeasurable (ae_lt_top (me i) (finite i)), val]
    change r i * (ENNReal.ofReal (if i ∈ S then degree W i / W.w u v else 0)).toReal = _
    by_cases ins : i ∈ S <;> simp [ins,
      ENNReal.toReal_ofReal (div_nonneg (deg_pos W i).le h.weight.le), mul_div_assoc]
  change (∑ i, ∫ z, r i * (visitsBefore v {i} z).toReal ∂P) = _; simp_rw [term]; simp [S]

end MathlibExt.Probability.BridgeCrossing

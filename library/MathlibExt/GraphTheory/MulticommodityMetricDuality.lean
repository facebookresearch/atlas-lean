/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.WeightedDistance
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Topology.MetricSpace.BundledFun
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Data.Fin.VecNotation
import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Metric duality for finite undirected multicommodity flows

Edge lengths are extended to unordered pairs so they apply directly to weighted walks.
Capacities vanish on nonedges. Distances, unlike the lengths, can be infinite; a zero demand
across disconnected components still contributes zero.
-/

@[expose] public section
namespace MathlibExt.GraphTheory.MetricFlow

open Finset SimpleGraph Matrix Set
open scoped NNReal ENNReal

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- **Undirected concurrent routing instance.** Capacities are nonnegative and attached to
unordered edges; each commodity has an ordered pair of terminals and a nonnegative demand.

Source: H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
[Part III, slide 49](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=49), for the
common throughput model with positive integral demands. Here demands may be nonnegative reals. -/
structure Network (G : SimpleGraph V) (I : Type*) where
  /-- Capacity shared by all paths using the edge in either direction. -/
  capacity : G.edgeSet → ℝ≥0
  /-- Origin of each commodity. -/
  source : I → V
  /-- Destination of each commodity. -/
  target : I → V
  /-- Amount required at unit throughput. -/
  demand : I → ℝ≥0

variable {G : SimpleGraph V} [DecidableRel G.Adj] (N : Network G I)

private abbrev Routes := Σ i : I, G.Path (N.source i) (N.target i)

private def capacityAt (e : Sym2 V) : ℝ≥0 := if h : e ∈ G.edgeSet then N.capacity ⟨e, h⟩ else 0

/-- **Achievability by fractional simple paths.** A throughput is achievable when nonnegative
path weights send exactly that multiple of each demand and obey each shared capacity.

Source: C. Chekuri, F. B. Shepherd and C. Weibel, *Flow-Cut Gaps for Integer and Fractional
Multiflows*, [§1, pp. 1–2](https://arxiv.org/pdf/1008.2136v1#page=2), for simple path variables
and shared edge capacities. The common scaling of demands is explicit here. -/
def Routable (lam : ℝ≥0) : Prop := ∃ f : (Σ i : I, G.Path (N.source i) (N.target i)) → ℝ,
  (∀ p, 0 ≤ f p) ∧ (∀ i, (∑ p, if p.1 = i then f p else 0) = (lam : ℝ) * N.demand i) ∧
  ∀ e : G.edgeSet, (∑ p, if e.val ∈ p.2.val.edges then f p else 0) ≤ N.capacity e

/-- **Capacity-weighted length.** Sum the length of each undirected edge times its capacity.

Source: H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
[Part III, slide 49](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=49), for the
capacity pairing in the dual objective. -/
def edgeCost (w : Sym2 V → ℝ≥0) : ℝ≥0 := ∑ e : G.edgeSet, N.capacity e * w e.val

/-- **Demand-weighted distance.** Sum the assigned distance of each terminal pair times its
demand, counting commodities separately even if their terminal pairs coincide.

Source: H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
[Part III, slide 49](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=49), for the
demand pairing in the concurrent-flow ratio. -/
def demandCost (w : Sym2 V → ℝ≥0) : ℝ≥0 := ∑ i, N.demand i * w s(N.source i, N.target i)

/-- **Finite vertex semimetric for flow duality.** A nonnegative function on unordered pairs
vanishes on the diagonal and satisfies the triangle inequality. Distinct points may have
distance zero.

Source: H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
[Part II, slide 35](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=35), for this
convention on vertex distances. -/
def IsSemimetric (w : Sym2 V → ℝ≥0) : Prop :=
  (∀ v, w s(v, v) = 0) ∧ ∀ u v z, w s(u, z) ≤ w s(u, v) + w s(v, z)

omit [Fintype V] [DecidableEq V] in
/-- **Pair semimetrics and bundled pseudometrics.** A nonnegative distance on unordered pairs
is a semimetric exactly when a pseudometric gives that distance on every pair of vertices.

Source: H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
[Part II, slide 35](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=35), for the distance axioms.
The equivalence between these two representations is proved here. -/
theorem isSemimetric_iff_pseudoMetric (D : Sym2 V → ℝ≥0) : IsSemimetric D ↔
    ∃ m : PseudoMetric V ℝ≥0, ∀ x y, m x y = D s(x, y) := by
  constructor
  · intro h
    exact ⟨⟨fun x y ↦ D s(x, y), h.1, fun _ _ ↦ congrArg D Sym2.eq_swap, h.2⟩, fun _ _ ↦ rfl⟩
  · rintro ⟨m, eq⟩; exact ⟨fun v ↦ (eq v v).symm.trans (m.refl v), fun x y z ↦ by
      simpa only [← eq] using m.triangle x y z⟩

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
private theorem edgeCost_all (w : Sym2 V → ℝ≥0) :
    edgeCost N w = ∑ e, capacityAt N e * w e := by
  let F := fun e ↦ capacityAt N e * w e
  calc
    _ = ∑ e : G.edgeSet, F e.val := sum_congr rfl fun e _ ↦ by simp [F, capacityAt, e.prop]
    _ = ∑ e ∈ G.edgeFinset, F e := (sum_subtype G.edgeFinset (fun e ↦ G.mem_edgeFinset) F).symm
    _ = _ := sum_subset (subset_univ _)
      (fun e _ he ↦ by simp [F, capacityAt, G.mem_edgeFinset.not.mp he])

omit [Fintype I] [DecidableEq I] [DecidableRel G.Adj] in
private theorem weight_sum (p : Routes N) (w : Sym2 V → ℝ≥0) :
    p.2.val.weight w = ∑ e, if e ∈ p.2.val.edges then w e else 0 := by
  rw [SimpleGraph.Walk.weight, ← List.sum_toFinset w p.2.prop.isTrail.edges_nodup]
  rw [← Finset.sum_filter]; congr 1; ext; simp

private theorem farkas {R C : Type*} [Fintype R] [Fintype C] (A : Matrix R C ℝ) (b : R → ℝ) :
    (∃ f : C → ℝ, (∀ p, 0 ≤ f p) ∧ ∀ r, (A *ᵥ f) r ≤ b r) ↔
      ∀ y : R → ℝ, (∀ r, 0 ≤ y r) → (∀ p, 0 ≤ (Aᵀ *ᵥ y) p) → 0 ≤ b ⬝ᵥ y := by
  classical
  let B : Matrix C R ℝ := -Aᵀ
  constructor
  · rintro ⟨f, nf, feas⟩ y ny dual
    have h := MathlibExt.Analysis.Convex.LPDuality.weak_linear_programming_duality_of_fintype
      A b 0 nf feas ny dual
    simpa using h
  · intro valid
    -- The auxiliary LP with matrix -Aᵀ and objective -b is feasible at zero and bounded by zero.
    have z : ∃ y : R → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ j, (B *ᵥ y) j ≤ 0 :=
      ⟨0, fun _ ↦ le_rfl, by simp⟩
    have bd : ∃ v : ℝ, ∀ y : R → ℝ, (∀ i, 0 ≤ y i) →
        (∀ j, (B *ᵥ y) j ≤ 0) → -b ⬝ᵥ y ≤ v := by
      refine ⟨0, ?_⟩; intro y hy hf
      simpa using neg_nonpos.mpr (valid y hy (by simpa [B, Matrix.neg_mulVec] using hf))
    obtain ⟨_, f, _, _, nf, hf, _⟩ :=
      MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype
        B (0 : C → ℝ) (-b) z bd
    exact ⟨f, nf, by simpa [B, Matrix.neg_mulVec] using hf⟩

private def vol (f : Routes N → ℝ) (i : I) : ℝ := ∑ p, if p.1 = i then f p else 0
private def load (f : Routes N → ℝ) (e : Sym2 V) : ℝ := ∑ p, if e ∈ p.2.val.edges then f p else 0

private theorem lower_routes (lam : ℝ≥0) : Routable N lam ↔ ∃ f : Routes N → ℝ,
    (∀ p, 0 ≤ f p) ∧ (∀ i, (lam : ℝ) * N.demand i ≤ vol N f i) ∧
      ∀ e, load N f e ≤ (capacityAt N e : ℝ) := by
  constructor
  · rintro ⟨f, nf, sends, ok⟩; refine ⟨f, nf, fun i ↦ (sends i).ge, ?_⟩
    intro e; by_cases h : e ∈ G.edgeSet
    · simpa [capacityAt, h, load] using ok ⟨e, h⟩
    · have off (p : Routes N) : e ∉ p.2.val.edges := fun mem ↦ h (p.2.val.edges_subset_edgeSet mem)
      simp [load, off, capacityAt, h]
  · rintro ⟨f, nf, sends, ok⟩
    let k := fun i ↦ (lam : ℝ) * N.demand i / vol N f i
    have den (i : I) : 0 ≤ vol N f i := (mul_nonneg lam.prop (N.demand i).prop).trans (sends i)
    have nk (i) : 0 ≤ k i := div_nonneg (mul_nonneg lam.prop (N.demand i).prop) (den i)
    have small (i) : k i ≤ 1 := by
      by_cases zero : vol N f i = 0
      · simp [k, zero]
      · exact (div_le_one (lt_of_le_of_ne (den i) (Ne.symm zero))).mpr (sends i)
    refine ⟨fun p ↦ k p.1 * f p, fun p ↦ mul_nonneg (nk _) (nf p), ?_, ?_⟩
    · intro i
      calc
        _ = k i * vol N f i := by
          rw [vol, mul_sum]; apply sum_congr rfl; intro p _
          by_cases h : p.1 = i <;> simp [h]
        _ = _ := by by_cases h : vol N f i = 0
                    · have both := sends i
                      rw [h] at both
                      simpa [k, h] using
                        (both.antisymm (mul_nonneg lam.prop (N.demand i).prop)).symm
                    · exact div_mul_cancel₀ _ h
    · intro e
      apply le_trans _ (show load N f e.val ≤ (N.capacity e : ℝ) by
        simpa [capacityAt, e.prop] using ok e.val)
      apply sum_le_sum; intro p _; split
      · exact mul_le_of_le_one_left (nf p) (small _)
      · rfl

private def constraints : Matrix (Sym2 V ⊕ I) (Routes N) ℝ := Matrix.of fun row p ↦
  match row with
  | .inl e => if e ∈ p.2.val.edges then 1 else 0
  | .inr i => if p.1 = i then -1 else 0

private theorem edge_row (f : Routes N → ℝ) (e : Sym2 V) :
    ((constraints N) *ᵥ f) (.inl e) = load N f e := by
  simp [constraints, mulVec, dotProduct, load, ite_mul]
private theorem demand_row (f : Routes N → ℝ) (i : I) :
    ((constraints N) *ᵥ f) (.inr i) = -vol N f i := by
  simp only [constraints, mulVec, dotProduct, of_apply, ite_mul, neg_one_mul, zero_mul, vol,
    ← sum_neg_distrib]
  apply sum_congr rfl; intro p _; split <;> simp_all

omit [DecidableRel G.Adj] in
private theorem path_col (w : Sym2 V → ℝ≥0) (z : I → ℝ≥0) (p : Routes N) :
    ((constraints N)ᵀ *ᵥ Sum.elim (fun e ↦ (w e : ℝ)) (fun i ↦ (z i : ℝ))) p =
      (p.2.val.weight w : ℝ) - z p.1 := by
  rw [weight_sum N p]; push_cast
  simp only [constraints, mulVec, dotProduct, transpose_apply, of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, neg_one_mul,
    sum_ite_eq, Finset.mem_univ, ite_true, sub_eq_add_neg]
  congr 1; apply sum_congr rfl; intro e _; split <;> simp_all

private theorem dual_routes (lam : ℝ≥0) : Routable N lam ↔
    ∀ w : Sym2 V → ℝ≥0, ∀ z : I → ℝ≥0, (∀ p : Routes N, z p.1 ≤ p.2.val.weight w) →
      lam * (∑ i, N.demand i * z i) ≤ edgeCost N w := by
  let b : Sym2 V ⊕ I → ℝ := Sum.elim (fun e ↦ (capacityAt N e : ℝ))
    (fun i ↦ -((lam : ℝ) * N.demand i))
  have primal : Routable N lam ↔ ∃ f : Routes N → ℝ, (∀ p, 0 ≤ f p) ∧
      ∀ r, ((constraints N) *ᵥ f) r ≤ b r := by
    rw [lower_routes]; apply exists_congr; intro f; constructor
    · rintro ⟨nf, dem, cap⟩; refine ⟨nf, ?_⟩; rintro (e|i)
      · rw [edge_row]; exact cap _
      · rw [demand_row]; exact neg_le_neg (dem i)
    · rintro ⟨nf, feas⟩
      exact ⟨nf, fun i ↦ neg_le_neg_iff.mp ((demand_row N f i) ▸ feas (.inr i)),
        fun e ↦ (edge_row N f e) ▸ feas (.inl e)⟩
  have objective (w : Sym2 V → ℝ≥0) (z : I → ℝ≥0) :
      b ⬝ᵥ Sum.elim (fun e ↦ (w e : ℝ)) (fun i ↦ (z i : ℝ)) =
        (edgeCost N w : ℝ) - (lam : ℝ) * ↑(∑ i, N.demand i * z i) := by
    rw [edgeCost_all]
    simp [b, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_assoc, mul_sum]
  rw [primal, farkas]; constructor
  · intro yes w z path
    let y := Sum.elim (fun e ↦ (w e : ℝ)) (fun i ↦ (z i : ℝ))
    have nonneg (r) : 0 ≤ y r := by cases r <;> exact NNReal.coe_nonneg _
    have found := yes y nonneg (fun p ↦ by
      rw [show y = _ from rfl, path_col]
      exact sub_nonneg.mpr (by exact_mod_cast path p))
    rw [show y = _ from rfl, objective] at found; exact_mod_cast sub_nonneg.mp found
  · intro yes y ny path
    let w : Sym2 V → ℝ≥0 := fun e ↦ ⟨y (.inl e), ny _⟩
    let z : I → ℝ≥0 := fun i ↦ ⟨y (.inr i), ny _⟩
    have decomp : y = Sum.elim (fun e ↦ (w e : ℝ)) (fun i ↦ (z i : ℝ)) := by
      funext r; cases r <;> rfl
    rw [decomp]; apply (objective w z).symm ▸ sub_nonneg.mpr
    have bound := yes w z (fun p ↦ by
      have h := path p; rw [decomp, path_col N w z p] at h
      exact_mod_cast sub_nonneg.mp h)
    exact_mod_cast bound

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableRel G.Adj] in
private theorem walk_bound {s t : V} (w : Sym2 V → ℝ≥0) (z : ℝ≥0) :
    (∀ p : G.Path s t, z ≤ p.val.weight w) ↔ (z : ℝ≥0∞) ≤ G.weightedDist w s t := by
  classical
  constructor
  · intro path; apply le_iInf; intro r; apply ENNReal.coe_le_coe.mpr
    exact (path r.toPath).trans
      ((r.edges_bypass_sublist_edges.map w).sum_le_sum (fun _ _ ↦ zero_le))
  · intro dist p; exact ENNReal.coe_le_coe.mp (dist.trans (weightedDist_le_walk w p.val))

/-- **The Japanese theorem for fractional path flows.** All demands can be routed if and only
if every nonnegative length assignment has total capacity length at least the sum of the
demand-weighted shortest-path distances. Unreachable pairs have infinite distance, so even a
zero length test detects an unroutable positive demand; a zero demand contributes zero.

Sources:
- M. Iri, *On an extension of the maximum-flow minimum-cut theorem to multicommodity flows*,
  [introduction, p. 129, and §3, (3.4), p. 132](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.13_03_129.pdf#page=4),
  credits Onaga's feasibility criterion and gives its LP proof for connected undirected networks.
  The extended-distance formulation for disconnected pairs is proved here.
- H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
  [Part II, slides 34–36](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=34), surveys this Japanese theorem. -/
theorem japanese_theorem : Routable N 1 ↔ ∀ w : Sym2 V → ℝ≥0,
    (∑ i, (N.demand i : ℝ≥0∞) * G.weightedDist w (N.source i) (N.target i)) ≤
      (edgeCost N w : ℝ≥0∞) := by
  constructor
  · intro flow w
    let D := fun i ↦ G.weightedDist w (N.source i) (N.target i)
    let z := fun i ↦ (D i).toNNReal
    have reachable (i) (pos : N.demand i ≠ 0) : G.Reachable (N.source i) (N.target i) := by
      obtain ⟨f, _, eq, _⟩ := flow
      by_contra missing
      have absent (p : Routes N) : p.1 ≠ i := fun h ↦ missing (h ▸ ⟨p.2.val⟩)
      have zero := eq i; simp [absent] at zero; exact pos (by exact_mod_cast zero.symm)
    have term (i) : (N.demand i : ℝ≥0∞) * D i = ↑(N.demand i * z i) := by
      by_cases zero : N.demand i = 0
      · simp [zero]
      · rw [ENNReal.coe_mul, ENNReal.coe_toNNReal
          ((weightedDist_eq_top_iff w).not.mpr (not_not.mpr (reachable i zero)))]
    have b := (dual_routes N 1).mp flow w z (fun p ↦
      ENNReal.toNNReal_mono ENNReal.coe_ne_top (weightedDist_le_walk w p.2.val))
    simp only [one_mul] at b
    change ∑ i, (N.demand i : ℝ≥0∞) * D i ≤ _; simp_rw [term]; exact_mod_cast b
  · intro all; apply (dual_routes N 1).mpr; intro w z bound
    rw [one_mul]; apply ENNReal.coe_le_coe.mp
    calc
      _ = ∑ i, (N.demand i : ℝ≥0∞) * (z i : ℝ≥0∞) := by push_cast; rfl
      _ ≤ _ := (sum_le_sum (fun i _ ↦
        mul_le_mul_of_nonneg_left ((walk_bound w (z i)).mp (fun p ↦ bound ⟨i, p⟩)) zero_le)).trans
          (all w)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem dist_symm {u v : V} (w : Sym2 V → ℝ≥0) :
    G.weightedDist w u v = G.weightedDist w v u := by
  apply le_antisymm <;> apply le_iInf <;> intro p <;> simpa using weightedDist_le_walk w p.reverse

private noncomputable def truncated (w : Sym2 V → ℝ≥0) (B : ℝ≥0) : Sym2 V → ℝ≥0 :=
  Sym2.lift ⟨fun u v ↦ (min (G.weightedDist w u v) (B : ℝ≥0∞)).toNNReal,
    fun a b ↦ congrArg (fun k : ℝ≥0∞ ↦ (min k B).toNNReal) (dist_symm (G := G) (u := a) (v := b) w)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem trunc_val (w : Sym2 V → ℝ≥0) (B : ℝ≥0) (u v : V) :
    (truncated (G := G) w B s(u, v) : ℝ≥0∞) = min (G.weightedDist w u v) B :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right ..))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem trunc_metric (w : Sym2 V → ℝ≥0) (B : ℝ≥0) :
    IsSemimetric (truncated (G := G) w B) := by
  constructor
  · intro v; apply ENNReal.coe_eq_zero.mp; rw [trunc_val]; apply le_antisymm _ bot_le
    exact (min_le_left ..).trans ((weightedDist_le_walk w (.nil : G.Walk v v)).trans_eq (by simp))
  · intro u v z; apply ENNReal.coe_le_coe.mp; rw [ENNReal.coe_add, trunc_val, trunc_val, trunc_val]
    by_cases a : G.weightedDist w u v ≤ B
    · rw [min_eq_left a]; by_cases b : G.weightedDist w v z ≤ B
      · rw [min_eq_left b]; exact (min_le_left ..).trans (G.weightedDist_triangle w u v z)
      · rw [min_eq_right (le_of_not_ge b)]; exact (min_le_right ..).trans le_add_self
    · rw [min_eq_right (le_of_not_ge a)]; exact (min_le_right ..).trans le_self_add

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem metric_walk {w : Sym2 V → ℝ≥0} (metric : IsSemimetric w) {s t : V}
    (p : G.Walk s t) :
    w s(s, t) ≤ p.weight w := by
  induction p with
  | nil => simp [metric.1]
  | @cons a b c adj tail ih => exact (metric.2 a b c).trans (add_le_add_right ih _)

private theorem semimetric_feasible (lam : ℝ≥0) : Routable N lam ↔
    ∀ D : Sym2 V → ℝ≥0, IsSemimetric D → lam * demandCost N D ≤ edgeCost N D := by
  rw [dual_routes]; constructor
  · exact fun h D hd ↦ h D (fun i ↦ D s(N.source i, N.target i)) (fun p ↦ metric_walk hd p.2.val)
  · intro h w z path
    let B := ∑ i, z i; let D := truncated (G := G) w B
    have lower (i : I) : z i ≤ D s(N.source i, N.target i) := by
      apply ENNReal.coe_le_coe.mp; rw [trunc_val]
      exact le_min ((walk_bound w (z i)).mp fun p ↦ path ⟨i, p⟩)
        (ENNReal.coe_le_coe.mpr (single_le_sum (fun j _ ↦ (show 0 ≤ z j from zero_le))
          (Finset.mem_univ i)))
    have upper (e : G.edgeSet) : D e.val ≤ w e.val := by
      obtain ⟨e, he⟩ := e; induction e using Sym2.inductionOn with
      | _ u v =>
        have adj : G.Adj u v := he
        apply ENNReal.coe_le_coe.mp; rw [trunc_val]
        exact (min_le_left ..).trans ((weightedDist_le_walk w adj.toWalk).trans_eq
          (by simp [SimpleGraph.Adj.toWalk]))
    exact (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) zero_le))
      (show 0 ≤ lam from zero_le)).trans
      ((h D (trunc_metric w B)).trans
        (sum_le_sum (fun e _ ↦ mul_le_mul_of_nonneg_left (upper e) zero_le)))

/-- **Normalized metric dual values.** These are the capacity costs of vertex semimetrics
whose total demand-weighted terminal distance is one.

Source: The Shahrokhi–Matula metric ratio as stated in H. Hirai, *Multiflow Theory in
Combinatorial Optimization*, [Part III, slide 49](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=49).
Demand cost one fixes the scale here. -/
def metricValues : Set ℝ≥0 := {r | ∃ D : Sym2 V → ℝ≥0,
  IsSemimetric D ∧ demandCost N D = 1 ∧ r = edgeCost N D}

/-- **The elementary cut semimetric.** Its distance is one across the two shores and zero
within either shore, including at repeated vertices.

Source: H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
[Part III, slides 49–50](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=49), for
cut metrics in the sparsest-cut formulation. -/
def cutDistance (S : Finset V) : Sym2 V → ℝ≥0 := Sym2.lift
  ⟨fun u v ↦ if (u ∈ S ↔ v ∈ S) then 0 else 1, fun u v ↦ by simp only [iff_comm]⟩

omit [Fintype V] in
private theorem cut_metric (S : Finset V) : IsSemimetric (cutDistance S) := by
  constructor
  · intro v; simp [cutDistance]
  · intro u v z; by_cases h : u ∈ S <;> by_cases k : v ∈ S <;> by_cases b : z ∈ S <;>
      simp [cutDistance, h, k, b]

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
private theorem edge_scale (D : Sym2 V → ℝ≥0) (a : ℝ≥0) :
    edgeCost N (fun e ↦ a * D e) = a * edgeCost N D := by simp [edgeCost, mul_sum, mul_left_comm]
omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
private theorem demand_scale (D : Sym2 V → ℝ≥0) (a : ℝ≥0) :
    demandCost N (fun e ↦ a * D e) = a * demandCost N D := by
  simp [demandCost, mul_sum, mul_left_comm]
omit [Fintype V] [DecidableEq V] in
private theorem scaled {D : Sym2 V → ℝ≥0} (hD : IsSemimetric D) (a : ℝ≥0) :
    IsSemimetric (fun e ↦ a * D e) := ⟨fun v ↦ by simp [hD.1], fun u v z ↦ by
      simpa only [mul_add] using mul_le_mul_right (hD.2 u v z) a⟩

private theorem normal_eq (lam : ℝ≥0) : Routable N lam ↔ ∀ r ∈ metricValues N, lam ≤ r := by
  rw [semimetric_feasible]; constructor
  · rintro h _ ⟨D, hd, unit, rfl⟩; simpa only [unit, mul_one] using h D hd
  · intro all D hD; by_cases nz : demandCost N D = 0
    · simp [nz]
    let b := (demandCost N D)⁻¹
    have unit : demandCost N (fun e ↦ b * D e) = 1 :=
      (demand_scale N D b).trans (inv_mul_cancel₀ nz)
    have le := all _ ⟨_, scaled hD b, unit, rfl⟩
    rw [edge_scale] at le
    exact (le_div_iff₀ (pos_iff_ne_zero.mpr nz)).mp
      (by simpa [b, div_eq_mul_inv, mul_comm] using le)

omit [Fintype V] [DecidableEq I] [DecidableRel G.Adj] in
private theorem exists_cut (pos : ∃ i, N.source i ≠ N.target i ∧ 0 < N.demand i) :
    ∃ S : Finset V, 0 < demandCost N (cutDistance S) := by
  obtain ⟨i, ne, h⟩ := pos; use {N.source i}; apply h.trans_le
  have term := single_le_sum (s := (Finset.univ : Finset I))
    (f := fun j ↦ N.demand j * cutDistance {N.source i} s(N.source j, N.target j))
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  simpa [demandCost, cutDistance, ne.symm] using term

/-- **Maximum concurrent throughput equals the normalized metric infimum.** For nonnegative
demands with at least one positive demand between distinct terminals, the greatest achievable
throughput is the infimum of the capacity costs of all vertex semimetrics of demand cost one.
In particular that throughput is achievable, including when it is zero.

Source: The maximum concurrent flow/metric-ratio duality of Shahrokhi and Matula, as stated
in H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
[Part III, slide 49](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=49), for positive integral demands.
The unit normalization, nonnegative real demands and disconnected cases are handled here. -/
theorem concurrent_metric_duality (pos : ∃ i, N.source i ≠ N.target i ∧ 0 < N.demand i) :
    IsGreatest {lam | Routable N lam} (sInf (metricValues N)) ∧
      sSup {lam | Routable N lam} = sInf (metricValues N) := by
  obtain ⟨S, hs⟩ := exists_cut N pos
  let D := cutDistance S; let a := (demandCost N D)⁻¹
  have ne : (metricValues N).Nonempty := ⟨_, _, scaled (cut_metric S) a,
    (demand_scale N D a).trans (inv_mul_cancel₀ hs.ne'), rfl⟩
  have best : IsGreatest {lam | Routable N lam} (sInf (metricValues N)) :=
    ⟨(normal_eq N _).mpr (fun _ hr ↦ csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hr),
      fun _ h ↦ le_csInf ne ((normal_eq N _).mp h)⟩
  exact ⟨best, best.csSup_eq⟩

/-- **Throughput when every positive demand is colocated.** If no positive demand has distinct
terminals, every nonnegative throughput is routable and the normalized metric problem has no
feasible value.

Source: H. Hirai, *Multiflow Theory in Combinatorial Optimization*,
[Part III, slide 49](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=49), for the concurrent flow and metric
objectives. This boundary case is derived here, not stated on the slide. -/
theorem routable_all_of_no_positive_separated_demand
    (h : ¬∃ i, N.source i ≠ N.target i ∧ 0 < N.demand i) :
    (∀ l, Routable N l) ∧ metricValues N = ∅ := by
  have z (D : Sym2 V → ℝ≥0) (hD : IsSemimetric D) : demandCost N D = 0 := by
    apply sum_eq_zero; intro i _; by_cases eq : N.source i = N.target i
    · simp [eq, hD.1]
    · have zero : N.demand i = 0 := by by_contra nz; exact h ⟨i, eq, pos_iff_ne_zero.mpr nz⟩
      simp [zero]
  constructor
  · intro l; exact (semimetric_feasible N l).mpr (fun D hD ↦ by simp [z D hD])
  · ext r; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨D, hD, eq, _⟩
    simp [z D hD] at eq

/-- **Finite cut cone.** Assigning a nonnegative coefficient to each vertex shore defines
a distance by summing its coefficient whenever a pair crosses the shore.

Source: N. Linial, E. London and Y. Rabinovich, *The geometry of graphs and some of its
algorithmic applications*, [§4, p. 228, paragraph before Proposition 4.2](https://www.cs.huji.ac.il/~nati/PAPERS/llr.pdf#page=14),
for the cut-cone characterization of finite $\ell_1$ distances. -/
def cutCombination (a : Finset V → ℝ≥0) (e : Sym2 V) : ℝ≥0 := ∑ S, a S * cutDistance S e

omit [DecidableEq I] in
/-- **Sparsest cut is the normalized cut-cone optimum.** Among all nonnegative combinations
of cut semimetrics having demand cost one, the minimum capacity cost is attained by scaling
a single cut. It equals the least capacity-to-demand ratio over shores separating positive
demand. Cuts of zero separated demand do not enter that ratio.

Source: N. Linial, E. London and Y. Rabinovich, *The geometry of graphs and some of its
algorithmic applications*, [§4, proof of Theorem 4.1, pp. 227–228](https://www.cs.huji.ac.il/~nati/PAPERS/llr.pdf#page=13),
for the reduction of the ratio to a single cut. The normalized minimum and the exclusion of
zero-demand cuts are verified here. -/
theorem cut_cone_minimum (pos : ∃ i, N.source i ≠ N.target i ∧ 0 < N.demand i) :
    let c := fun S ↦ edgeCost N (cutDistance S)
    let d := fun S ↦ demandCost N (cutDistance S)
    ∃ S, 0 < d S ∧ IsLeast {r | ∃ T, 0 < d T ∧ r = c T / d T} (c S / d S) ∧
      IsLeast {r | ∃ a : Finset V → ℝ≥0, demandCost N (cutCombination a) = 1 ∧
        r = edgeCost N (cutCombination a)} (c S / d S) := by
  intro c d
  classical
  let shores := Finset.univ.filter (fun S ↦ 0 < d S)
  obtain ⟨T, ht⟩ := exists_cut N pos
  obtain ⟨S, hs, least⟩ := exists_min_image shores (fun T ↦ c T / d T) ⟨T, by simp [shores, ht, d]⟩
  have hS : 0 < d S := (mem_filter.mp hs).2
  have bound (T : Finset V) : c S / d S * d T ≤ c T := by
    by_cases zero : d T = 0
    · simp [zero]
    · have nonneg := pos_iff_ne_zero.mpr zero
      exact (le_div_iff₀ nonneg).mp (least T (mem_filter.mpr ⟨Finset.mem_univ _, nonneg⟩))
  have cc (a : Finset V → ℝ≥0) : edgeCost N (cutCombination a) = ∑ T, a T * c T := by
    simp only [edgeCost, cutCombination, c, mul_sum]; rw [sum_comm]; apply sum_congr rfl
    intro T _; apply sum_congr rfl; intro _ _; ring
  have dd (a : Finset V → ℝ≥0) : demandCost N (cutCombination a) = ∑ T, a T * d T := by
    simp only [demandCost, cutCombination, d, mul_sum]; rw [sum_comm]; apply sum_congr rfl
    intro T _; apply sum_congr rfl; intro _ _; ring
  refine ⟨S, hS, ⟨⟨S, hS, rfl⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨T, ht, rfl⟩; exact least T (mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  · refine ⟨fun T ↦ if S = T then (d S)⁻¹ else 0, ?_, ?_⟩ <;>
      simp [cc, dd, ite_mul, hS.ne', div_eq_mul_inv, mul_comm]
  · rintro _ ⟨a, unit, rfl⟩; rw [cc]; rw [dd] at unit
    calc
      _ = c S / d S * ∑ T, a T * d T := by rw [unit, mul_one]
      _ ≤ _ := by
        rw [mul_sum]; apply sum_le_sum; intro T _; rw [mul_left_comm]
        exact mul_le_mul_right (bound T) _


/-! ## Multicommodity flows and sparsest cuts

`MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow` checks conservation of a
single flow on directed arcs. Here `Routable` enforces conservation through simple paths and
shares each undirected edge's capacity across commodities and orientations.
-/

/-- **Maximum concurrent flow.** The supremum of nonnegative throughputs achievable by sending
that multiple of each demand along simple paths within the shared edge capacities. If the
throughputs are unbounded, the nonnegative real supremum defaults to zero.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(Exercise 8.6, §15.1 and §15.4)][williamson2011design] (not read; unverified). -/
noncomputable def maximumConcurrentFlow : ℝ≥0 := sSup {lam | Routable N lam}

/-- **Separated demand.** Sum the demands of commodities with exactly one terminal in `S`.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(Exercise 8.6, §15.1 and §15.4)][williamson2011design] (not read; unverified). -/
def separatedDemand (S : Finset V) : ℝ≥0 := demandCost N (cutDistance S)

/-- **Sparsest cut ratio.** The minimum crossing capacity per unit of separated demand over
cuts separating positive demand, or zero if there are no such cuts.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(Exercise 8.6, §15.1 and §15.4)][williamson2011design] (not read; unverified). -/
noncomputable def sparsestCutRatio : ℝ≥0 := sInf {r | ∃ S, 0 < separatedDemand N S ∧
  r = edgeCost N (cutDistance S) / separatedDemand N S}

/-- **Flow–cut gap.** Divide the sparsest cut ratio by the maximum concurrent flow, restricting
this definition to instances with positive throughput.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(Exercise 8.6, §15.1 and §15.4)][williamson2011design] (not read; unverified). -/
noncomputable def flowCutGap (_h : 0 < maximumConcurrentFlow N) : ℝ≥0 :=
  sparsestCutRatio N / maximumConcurrentFlow N

/-- **Uniform demand.** Each unordered pair of distinct vertices has total demand one.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(Exercise 8.6, §15.1 and §15.4)][williamson2011design] (not read; unverified). -/
def IsUniformDemand : Prop := ∀ u v : V, u ≠ v →
  (∑ i with s(N.source i, N.target i) = s(u, v), N.demand i) = 1

omit [DecidableEq I] [DecidableRel G.Adj] in
/-- **Uniform cut demand.** With unit demand on every unordered pair of distinct vertices,
the demand across a cut is the product of the two shore sizes, including for empty shores.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(Exercise 8.6, §15.1 and §15.4)][williamson2011design] (not read; unverified). -/
theorem separatedDemand_of_uniform (h : IsUniformDemand N) (S : Finset V) :
    separatedDemand N S = (S.card : ℝ≥0) * Sᶜ.card := by
  let ends := fun i ↦ s(N.source i, N.target i)
  let pairs := (S ×ˢ Sᶜ).image (fun p ↦ s(p.1, p.2))
  have mem (u v : V) : s(u, v) ∈ pairs ↔ ¬ (u ∈ S ↔ v ∈ S) := by
    simp only [pairs, Finset.mem_image, Prod.exists, mem_product, Finset.mem_compl, Sym2.eq_iff]
    grind
  calc
    _ = ∑ i with ends i ∈ pairs, N.demand i := by
      simp [separatedDemand, demandCost, ends, sum_filter, mem, cutDistance, mul_ite]
    _ = ∑ e ∈ pairs, ∑ i with ends i = e, N.demand i :=
      (sum_fiberwise_eq_sum_filter _ _ _ _).symm
    _ = ∑ _ ∈ S ×ˢ Sᶜ, (1 : ℝ≥0) := by
      unfold pairs
      rw [sum_image]
      · refine sum_congr rfl ?_
        rintro ⟨u, v⟩ huv
        apply h u v
        simp only [mem_product, Finset.mem_compl] at huv
        grind
      · rintro ⟨u, v⟩ huv ⟨x, y⟩ hxy eq
        simp only [mem_coe, mem_product, Finset.mem_compl, Sym2.eq_iff] at *
        grind
    _ = _ := by simp

/-- **Weak duality for multicommodity flows.** On a finite undirected network with distinct
terminals for each commodity and positive total demand, the maximum concurrent flow times the
demand separated by any positive-demand cut is at most its crossing capacity. Positivity of
the separated demand is needed only to divide by it. Both the sparsest cut ratio and the
normalized semimetric optimum bound the throughput from above.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(Exercise 8.6, §15.1 and §15.4)][williamson2011design] (not read; unverified). -/
theorem flow_cut_weak_duality (hne : ∀ i, N.source i ≠ N.target i) (hd : 0 < ∑ i, N.demand i) :
    (∀ S, 0 < separatedDemand N S →
      maximumConcurrentFlow N * separatedDemand N S ≤ edgeCost N (cutDistance S)) ∧
    maximumConcurrentFlow N ≤ sparsestCutRatio N ∧
    maximumConcurrentFlow N ≤ sInf (metricValues N) := by
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp hd
  have pos : ∃ j, N.source j ≠ N.target j ∧ 0 < N.demand j := ⟨i, hne i, hi⟩
  obtain ⟨best, eq⟩ := concurrent_metric_duality N pos
  have feasible : Routable N (maximumConcurrentFlow N) := by
    rw [maximumConcurrentFlow, eq]
    exact best.1
  have bound (S : Finset V) : maximumConcurrentFlow N * separatedDemand N S ≤
      edgeCost N (cutDistance S) := (semimetric_feasible N _).mp feasible _ (cut_metric S)
  refine ⟨fun S _ ↦ bound S, ?_, eq.le⟩
  obtain ⟨S, hs, least, _⟩ := cut_cone_minimum N pos
  unfold sparsestCutRatio separatedDemand
  rw [least.csInf_eq]
  exact (le_div_iff₀ hs).mpr (bound S)

/-- **A minimizing semimetric exists even on a disconnected supply graph.** With some positive
demand between distinct vertices, one normalized vertex semimetric has capacity cost equal
to the maximum achievable throughput. All its pair distances may be bounded by the sum of
the reciprocals of the positive demands; zero demands are omitted (their inverse is zero).

Source: The Shahrokhi–Matula metric minimum as stated in H. Hirai, *Multiflow Theory in
Combinatorial Optimization*, [Part III, slide 49](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=49).
The coordinate bound and its use for disconnected graphs and zero demands are derived here. -/
theorem optimal_bounded_semimetric (pos : ∃ i, N.source i ≠ N.target i ∧ 0 < N.demand i) :
    ∃ D : Sym2 V → ℝ≥0, IsSemimetric D ∧ demandCost N D = 1 ∧
      (∀ e, D e ≤ ∑ i, (N.demand i)⁻¹) ∧ edgeCost N D = sSup {lam | Routable N lam} := by
  let B := ∑ i, (N.demand i)⁻¹
  let F := fun D : Sym2 V → ℝ≥0 ↦ fun e ↦ min (D e) B
  let domain := (Icc (0 : Sym2 V → ℝ≥0) (fun _ ↦ B) ∩ {D | IsSemimetric D}) ∩
    {D | demandCost N D = 1}
  have clip {D} (hd : IsSemimetric D) (unit : demandCost N D = 1) : F D ∈ domain := by
    refine ⟨⟨⟨fun _ ↦ zero_le, fun e ↦ min_le_right ..⟩, ?_⟩, ?_⟩
    · refine ⟨fun v ↦ by simp [F, hd.1], fun u v z ↦ ?_⟩
      by_cases l : D s(u, v) ≤ B <;> by_cases r : D s(v, z) ≤ B
      · exact (min_le_left ..).trans (by simpa [F, min_eq_left l, min_eq_left r] using hd.2 u v z)
      · exact (min_le_right ..).trans (by simp [F, min_eq_right (le_of_not_ge r)])
      · exact (min_le_right ..).trans (by simp [F, min_eq_right (le_of_not_ge l)])
      · exact (min_le_right ..).trans (by simp [F, min_eq_right (le_of_not_ge l)])
    · change demandCost N (F D) = 1; rw [← unit]; apply sum_congr rfl; intro i _
      by_cases zero : N.demand i = 0
      · simp [zero]
      have small : D s(N.source i, N.target i) ≤ 1 / N.demand i :=
        (le_div_iff₀ (pos_iff_ne_zero.mpr zero)).mpr (by
          rw [mul_comm, ← unit]
          exact single_le_sum (f := fun j ↦ N.demand j * D s(N.source j, N.target j))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i))
      have cap : (N.demand i)⁻¹ ≤ B :=
        single_le_sum (f := fun j ↦ (N.demand j)⁻¹) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      rw [one_div] at small; simp [F, min_eq_left (small.trans cap)]
  have compact : IsCompact domain := by
    have closed : IsClosed {D : Sym2 V → ℝ≥0 | IsSemimetric D} := by
      change IsClosed ({D : Sym2 V → ℝ≥0 | ∀ v, D s(v, v) = 0} ∩
        {D | ∀ u v z, D s(u, z) ≤ D s(u, v) + D s(v, z)})
      simp only [Set.ofPred_forall]
      exact IsClosed.inter
        (isClosed_iInter (fun v ↦ isClosed_eq (continuous_apply _) continuous_const))
        (isClosed_iInter (fun u ↦ isClosed_iInter (fun v ↦ isClosed_iInter (fun z ↦
          isClosed_le (continuous_apply _)
            ((continuous_apply s(u, v)).add (continuous_apply s(v, z)))))))
    have cont : Continuous (demandCost N) := by unfold demandCost; fun_prop
    exact (isCompact_Icc.inter_right closed).inter_right (isClosed_eq cont continuous_const)
  obtain ⟨S, hs⟩ := exists_cut N pos; let c := cutDistance S; let a := (demandCost N c)⁻¹
  have costCont : Continuous (edgeCost N) := by unfold edgeCost; fun_prop
  obtain ⟨D, hD, best⟩ := compact.exists_isMinOn (f := edgeCost N)
    ⟨_, clip (scaled (cut_metric S) a)
    ((demand_scale N c a).trans (inv_mul_cancel₀ hs.ne'))⟩
    costCont.continuousOn
  refine ⟨D, hD.1.2, hD.2, hD.1.1.2, ?_⟩
  rw [(concurrent_metric_duality N pos).2]; symm; apply IsLeast.csInf_eq
  refine ⟨⟨D, hD.1.2, hD.2, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, unit, rfl⟩
  exact ((isMinOn_iff.mp best) _ (clip hd unit)).trans
    (sum_le_sum (fun e _ ↦ mul_le_mul_right (min_le_left (d e.val) B) (N.capacity e)))


private theorem one_coordinate (f : V → ℝ) :
    ∃ a : Finset V → ℝ≥0, ∀ u v, (cutCombination a s(u, v) : ℝ) = |f u - f v| := by
  classical
  suffices h : ∀ levels : Finset ℝ, ∀ g : V → ℝ, (∀ v, g v ∈ levels) →
      ∃ a : Finset V → ℝ≥0, ∀ u v, (cutCombination a s(u, v) : ℝ) = |g u - g v| by
    exact h (univ.image f) f (fun v ↦ mem_image_of_mem _ (Finset.mem_univ v))
  intro levels; induction levels using Finset.induction_on_max with
  | empty => intro g hg; exact ⟨0, fun u _ ↦ (notMem_empty _ (hg u)).elim⟩
  | insert m s above ih =>
    intro g hg; by_cases ne : s.Nonempty
    · let b := s.max' ne; let g' := fun v ↦ min (g v) b
      have bm : b < m := above _ (s.max'_mem ne)
      have old (v) (h : g v ≠ m) : g v ∈ s := (mem_insert.mp (hg v)).resolve_left h
      have low (v) (h : g v ≠ m) : g v ≤ b := s.le_max' _ (old v h)
      have inside (v) : g' v ∈ s := by
        by_cases h : g v = m
        · simp [g', h, min_eq_right bm.le, b, s.max'_mem ne]
        · simpa [g', min_eq_left (low v h)] using old v h
      obtain ⟨a, ha⟩ := ih g' inside
      let T := univ.filter (fun v ↦ g v = m); let c : ℝ≥0 := ⟨m - b, sub_nonneg.mpr bm.le⟩
      use fun S ↦ a S + if T = S then c else 0
      intro u v
      have splitCost : cutCombination (fun S ↦ a S + if T = S then c else 0) s(u, v) =
          cutCombination a s(u, v) + c * cutDistance T s(u, v) := by
        simp [cutCombination, add_mul, ite_mul, sum_add_distrib]
      rw [splitCost, NNReal.coe_add, NNReal.coe_mul, show (c : ℝ) = m - b from rfl, ha]
      by_cases hu : g u = m <;> by_cases hv : g v = m
      · simp [g', T, cutDistance, hu, hv]
      · simp [g', T, cutDistance, hu, hv, min_eq_right bm.le, min_eq_left (low v hv),
          abs_of_nonneg (sub_nonneg.mpr (low v hv)),
          abs_of_nonneg (sub_nonneg.mpr ((low v hv).trans bm.le))]
      · simp [g', T, cutDistance, hu, hv, min_eq_right bm.le, min_eq_left (low u hu),
          abs_of_nonpos (sub_nonpos.mpr (low u hu)),
          abs_of_nonpos (sub_nonpos.mpr ((low u hu).trans bm.le))]
      · simp [g', T, cutDistance, hu, hv, min_eq_left (low u hu), min_eq_left (low v hv)]
    · have eq (v) : g v = m := (mem_insert.mp (hg v)).elim id (fun mem ↦ (ne ⟨_, mem⟩).elim)
      exact ⟨0, fun u v ↦ by simp [cutCombination, eq]⟩

/-- **Finite cut-cone distances are exactly finite-coordinate $\ell_1$ distances.** A
nonnegative pair function is a sum of weighted cut semimetrics if and only if it is the sum
of absolute coordinate differences in a finite real coordinate space. The representing map
need not be injective: distinct vertices can be at distance zero.

Source: N. Linial, E. London and Y. Rabinovich, *The geometry of graphs and some of its
algorithmic applications*, [§4, p. 228, paragraph before Proposition 4.2](https://www.cs.huji.ac.il/~nati/PAPERS/llr.pdf#page=14),
for the cut-cone characterization of finite $\ell_1$ distances. The representation here permits
coincident images of different vertices. -/
theorem cut_cone_iff_l1 (D : Sym2 V → ℝ≥0) : (∃ a, cutCombination a = D) ↔
    ∃ k : ℕ, ∃ F : V → Fin k → ℝ, ∀ u v, (D s(u, v) : ℝ) = ∑ j, |F u j - F v j| := by
  classical
  constructor
  · rintro ⟨a, rfl⟩; let e := Fintype.equivFin (Finset V)
    let y := fun (u : V) (S : Finset V) ↦ if u ∈ S then (a S : ℝ) else 0
    refine ⟨_, fun u j ↦ y u (e.symm j), fun u v ↦ ?_⟩
    rw [show (∑ j, |y u (e.symm j) - y v (e.symm j)|) = ∑ S, |y u S - y v S| from
      Equiv.sum_comp e.symm (fun S ↦ |y u S - y v S|)]
    unfold cutCombination; rw [NNReal.coe_sum]; apply sum_congr rfl; intro S _
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [y, cutDistance, hu, hv]
  · rintro ⟨k, F, rep⟩
    choose a ha using fun j : Fin k ↦ one_coordinate (fun v ↦ F v j)
    use fun S ↦ ∑ j, a j S
    funext e; induction e using Sym2.inductionOn with
    | _ u v =>
      apply NNReal.eq; rw [rep u v]; simp_rw [← ha]
      change (↑(∑ S : Finset V, (∑ j, a j S) * cutDistance S s(u, v)) : ℝ) = _
      simp only [sum_mul]; rw [sum_comm, NNReal.coe_sum]; rfl

/-- **Cut-cone distances realized in finite-dimensional $\ell_1$.** A distance on unordered
pairs is a nonnegative combination of cut distances exactly when it is the distance between
the images of the vertices in some finite-dimensional real $\ell_1$ space.

Source: N. Linial, E. London and Y. Rabinovich, *The geometry of graphs and some of its
algorithmic applications*, [§4, p. 228, paragraph before Proposition 4.2](https://www.cs.huji.ac.il/~nati/PAPERS/llr.pdf#page=14),
for the cut-cone characterization of finite $\ell_1$ distances. -/
theorem cut_cone_iff_piLp_one (D : Sym2 V → ℝ≥0) : (∃ a, cutCombination a = D) ↔
    ∃ k : ℕ, ∃ F : V → PiLp 1 (fun _ : Fin k ↦ ℝ),
      ∀ u v, (D s(u, v) : ℝ) = dist (F u) (F v) := by
  rw [cut_cone_iff_l1]
  constructor
  · rintro ⟨k, F, eq⟩; refine ⟨k, fun u ↦ WithLp.toLp 1 (F u), fun u v ↦ ?_⟩
    simpa [PiLp.dist_eq_sum (p := 1) (by norm_num), Real.dist_eq] using eq u v
  · rintro ⟨k, F, eq⟩; refine ⟨k, fun u ↦ (F u).ofLp, fun u v ↦ ?_⟩
    simpa [PiLp.dist_eq_sum (p := 1) (by norm_num), Real.dist_eq] using eq u v

private abbrev Left := Fin 2
private abbrev Right := Fin 3
private abbrev K := completeBipartiteGraph Left Right
private abbrev lft (i : Left) : Left ⊕ Right := .inl i
private abbrev rgt (i : Right) : Left ⊕ Right := .inr i

/-- **The four-commodity odd spindle on five vertices.** The supply graph is the unit-capacity
$K_{2,3}$. One unit demand joins its two left vertices and three unit demands form the
triangle on its right vertices.

Source: C. Chekuri, F. B. Shepherd and C. Weibel, *Flow-Cut Gaps for Integer and Fractional
Multiflows*, [§1, Figure 1, p. 2](https://arxiv.org/pdf/1008.2136v1#page=2), for the supply
and demand graphs witnessing failure of cut sufficiency. -/
def oddSpindle : Network (completeBipartiteGraph (Fin 2) (Fin 3)) (Fin 4) where
  capacity _ := 1
  source := ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 0]
  target := ![Sum.inl 1, Sum.inr 1, Sum.inr 2, Sum.inr 2]
  demand _ := 1

private theorem spindle_demand (D : Sym2 (Left ⊕ Right) → ℝ≥0) : demandCost oddSpindle D =
    D s(lft 0, lft 1) + D s(rgt 0, rgt 1) + D s(rgt 1, rgt 2) + D s(rgt 0, rgt 2) := by
  simp [demandCost, oddSpindle, Fin.sum_univ_four]

private theorem spindle_cost [DecidableRel K.Adj] (D : Sym2 (Left ⊕ Right) → ℝ≥0) :
    edgeCost oddSpindle D =
    ∑ i : Left, ∑ j : Right, D s(lft i, rgt j) := by
  let embed := fun z : Left × Right ↦ s(lft z.1, rgt z.2)
  have mem (z) : embed z ∈ K.edgeSet := by
    simp [embed, SimpleGraph.mem_edgeSet, completeBipartiteGraph]
  let e : Left × Right ≃ K.edgeSet := Equiv.ofBijective (fun z ↦ ⟨embed z, mem z⟩) ⟨by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have eq : s(lft i, rgt j) = s(lft i', rgt j') := congrArg Subtype.val h
    simpa [Sym2.eq_iff] using eq, by
    rintro ⟨z, h⟩; rw [edgeSet_completeBipartiteGraph] at h
    obtain ⟨v, hv⟩ := h; exact ⟨v, Subtype.ext hv⟩⟩
  calc
    _ = ∑ z : Left × Right, D (embed z) :=
      (Equiv.sum_comp e (fun z ↦ D z.val)).symm ▸ (by simp [edgeCost, oddSpindle])
    _ = _ := Fintype.sum_prod_type _

private def spindleDistance : Sym2 (Left ⊕ Right) → ℕ := Sym2.lift ⟨fun u v ↦
  if u = v then 0 else if u.isLeft = v.isLeft then 2 else 1, fun u v ↦ by simp only [eq_comm]⟩

private def crossN (S : Finset (Left ⊕ Right)) (u v : Left ⊕ Right) : ℕ :=
  if u ∈ S ↔ v ∈ S then 0 else 1

private theorem spindle_shores [DecidableRel K.Adj] (S : Finset (Left ⊕ Right)) :
    demandCost oddSpindle (cutDistance S) ≤ edgeCost oddSpindle (cutDistance S) := by
  rw [spindle_cost, spindle_demand]
  have h : ∀ T : Finset (Left ⊕ Right),
      crossN T (lft 0) (lft 1) + crossN T (rgt 0) (rgt 1) +
        crossN T (rgt 1) (rgt 2) + crossN T (rgt 0) (rgt 2) ≤
        ∑ i : Left, ∑ j : Right, crossN T (lft i) (rgt j) := by decide +kernel
  have ident (u v) : cutDistance S s(u, v) = (crossN S u v : ℕ) := by
    simp [cutDistance, crossN, apply_ite Nat.cast]
  simp_rw [ident]; exact_mod_cast h S

/-- **Exact strict flow–cut gap on the unit odd spindle.** The four demands on $K_{2,3}$ have
maximum concurrent throughput $3/4$, whereas the sparsest cut has capacity-to-demand ratio
$1$. Thus all cuts pass at unit throughput but the demands are not jointly routable.

Source: C. Chekuri, F. B. Shepherd and C. Weibel, *Flow-Cut Gaps for Integer and Fractional
Multiflows*, [§1, Figure 1, p. 2](https://arxiv.org/pdf/1008.2136v1#page=2), for the $K_{2,3}$
obstruction. The exact primal value and minimum cut ratio are proved here. -/
theorem oddSpindle_gap [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    IsGreatest {l | Routable oddSpindle l} (3 / 4) ∧
    IsLeast {r | ∃ S : Finset (Fin 2 ⊕ Fin 3), 0 < demandCost oddSpindle (cutDistance S) ∧
      r = edgeCost oddSpindle (cutDistance S) / demandCost oddSpindle (cutDistance S)} 1 := by
  constructor
  · constructor
    · apply (semimetric_feasible oddSpindle _).mpr; intro D hD
      rw [spindle_cost, spindle_demand, Fin.sum_univ_two]; simp only [Fin.sum_univ_three]
      have tri (u v z) := hD.2 u v z
      have lr (i j) : D s(rgt j, lft i) = D s(lft i, rgt j) := congrArg D Sym2.eq_swap
      have left (j) := tri (lft 0) (rgt j) (lft 1)
      have right (i j k) := tri (rgt j) (lft i) (rgt k)
      simp only [lr] at left right
      apply NNReal.coe_le_coe.mp; push_cast
      have a (j) := NNReal.coe_le_coe.mpr (left j)
      have b (i j k) := NNReal.coe_le_coe.mpr (right i j k)
      push_cast at a b
      linarith only [a 0, a 1, a 2, b 0 0 1, b 0 1 2, b 0 0 2, b 1 0 1, b 1 1 2, b 1 0 2]
    · intro lam feasible; let D := fun e ↦ (spindleDistance e : ℝ≥0)
      have metric : IsSemimetric D := by
        have diag : ∀ u, spindleDistance s(u, u) = 0 := by decide
        have tri : ∀ u v z, spindleDistance s(u, z) ≤
            spindleDistance s(u, v) + spindleDistance s(v, z) := by decide +kernel
        exact ⟨fun u ↦ by dsimp [D]; exact_mod_cast diag u,
          fun u v z ↦ by dsimp [D]; exact_mod_cast tri u v z⟩
      have le := (semimetric_feasible oddSpindle lam).mp feasible D metric
      rw [spindle_cost, spindle_demand, Fin.sum_univ_two] at le
      simp only [Fin.sum_univ_three] at le
      norm_num [D, spindleDistance] at le
      have realle := NNReal.coe_le_coe.mpr le
      apply NNReal.coe_le_coe.mp; push_cast at realle ⊢; linarith
  · refine ⟨?_, ?_⟩
    · let S : Finset (Left ⊕ Right) := {rgt 0}
      have d : demandCost oddSpindle (cutDistance S) = 2 := by
        rw [spindle_demand]; norm_num [S, cutDistance]
      have c : edgeCost oddSpindle (cutDistance S) = 2 := by
        rw [spindle_cost, Fin.sum_univ_two]; simp only [Fin.sum_univ_three]
        norm_num [S, cutDistance]
      exact ⟨S, by rw [d]; norm_num, by rw [c, d]; norm_num⟩
    · rintro _ ⟨S, pos, rfl⟩; exact (one_le_div₀ pos).mpr (spindle_shores S)

end MathlibExt.GraphTheory.MetricFlow

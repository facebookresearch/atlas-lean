/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplexThreshold
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # The nearest stochastic quartet for a signed K81 interior edge

We label the four nucleotides by the Klein group, and the three trees by the leaf paired with
leaf zero. Pattern coordinates are the state of leaf zero and the three differences from it:
this merely permutes the 256 coordinates, without changing Euclidean distance. Independent
edge increments give the usual uniform-root K81 hidden Markov parametrization. When projected
mass is supported on the cherry pairs of a different tree, varying one increment at a time
forces every edge distribution to be deterministic. This replaces the flattening-rank argument.
-/

@[expose] public section

namespace Phylogenetics.KimuraQuartet

open Finset Set Metric

/-- The four nucleotide states, in the order `(0,0), (0,1), (1,0), (1,1)` for A, C, G, T.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §2.3. -/
abbrev Base := Fin 2 × Fin 2

/-- Euclidean coordinates indexed by a leaf state `r` and the three differences from that state:
`(r,d)` stands for the observed pattern `(r,r+d₀,r+d₁,r+d₂)`.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.3
(natural coordinates reindexed here). -/
abbrev Tensor := EuclideanSpace ℝ (Base × (Fin 3 → Base))

/-- The three leaf differences from leaf zero, one for each of the remaining leaves.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §2.3 (reindexing). -/
abbrev Contrast := Fin 3 → Base

/-- A list of five nucleotide increments, interior first and then pendant in leaf order.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.3. -/
abbrev Config := Fin 5 → Base
private abbrev Row := Convexity.StdSimplex ℝ Base

/-- An interior substitution by `x` leaves the difference for the leaf paired with zero at zero
and adds `x` at the other two positions.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Proposition 4.1. -/
def line (t : Fin 3) (x : Base) : Contrast := fun i => if i = t then 0 else x

/-- The change in the three leaf differences caused by an increment `x` on edge `e` of tree `t`:
edge zero contributes on the opposite cherry; a pendant increment at leaf zero is subtracted
from all differences, and each other pendant increment changes only its own difference.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.3. -/
def direction (t : Fin 3) (e : Fin 5) (x : Base) : Contrast :=
  Fin.cases (line t x) (fun j i => if j = 0 then -x else if i.succ = j then x else 0) e

/-- The three observed leaf differences on topology `t` are the sum of the contributions
of the five edge increments in `c`.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.3. -/
def position (t : Fin 3) (c : Config) : Contrast := ∑ e, direction t e (c e)

private def weight (w : Fin 5 → Base → ℝ) (c : Config) : ℝ := ∏ e, w e (c e)

/-- The K81 quartet tensor on the tree pairing leaf zero with leaf `t+1`. Row `w e` specifies
transition entries `w e (j-i)`; edge zero is interior, followed by the four pendant edges.
With a uniform root, every edge-increment configuration contributes a quarter of the product of
its five weights to each compatible leaf pattern. Signed weights define the same polynomial;
its probability interpretation requires all five rows to be nonnegative and sum to one.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.3. -/
noncomputable def quartet (t : Fin 3) (w : Fin 5 → Base → ℝ) : Tensor :=
  WithLp.toLp 2 fun z => (∑ c, if position t c = z.2 then ∏ e, w e (c e) else 0) / 4

/-- The stochastic region of topology `t` is the image of all five independently varying
nonnegative, mass-one K81 rows under the uniform-root quartet parametrization.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.2. -/
noncomputable def region (t : Fin 3) : Set Tensor :=
  range fun w : Fin 5 → Convexity.StdSimplex ℝ Base => quartet t (fun e => (w e).weights)

private def atom (a : Base) : Base → ℝ := fun b => if a = b then 1 else 0

private lemma atom_weights (a : Base) :
    ((Convexity.StdSimplex.single a : Row).weights : Base → ℝ) = atom a := by
  funext b
  simp only [atom, Convexity.StdSimplex.weights_single, Finsupp.single_apply]
  exact ite_cond_congr (propext eq_comm)

/-- With four identity pendant transitions, `interior t m` is the quartet tensor whose interior
transition from state `i` to `j` has weight `m (j-i)`. The K81 row condition is `∑ k, m k = 1`;
the definition also accepts arbitrary signed weights.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Proposition 4.1. -/
noncomputable def interior (t : Fin 3) (m : Base → ℝ) : Tensor :=
  quartet t (Fin.cons m fun _ b => if 0 = b then 1 else 0)

private lemma read_line (t : Fin 3) (x : Base) : line t x (t+1) = x := by
  simp [line]

private lemma line_inj (t : Fin 3) : Function.Injective (line t) := fun _ _ h => by
  simpa only [read_line] using congrFun h (t+1)

private lemma position_cons (t : Fin 3) (s : Base) (d : Fin 4 → Base) :
    position t (Fin.cons s d) = line t s + ∑ j : Fin 4, direction t j.succ (d j) := by
  simp [position, Fin.sum_univ_succ, direction]

private lemma fixed_pendants (t : Fin 3) (m : Base → ℝ) (d : Fin 4 → Base)
    (z : Base × Contrast) :
    quartet t (Fin.cons m (fun i => atom (d i))) z =
      (∑ s, if position t (Fin.cons s d) = z.2 then m s else 0) / 4 := by
  classical
  change (∑ c : Config, _) / 4 = _
  congr 1
  rw [← (Fin.consEquiv (fun _ : Fin 5 => Base)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single d]
  · simp [Fin.consEquiv_apply, Fin.prod_univ_succ, atom]
  · intro p _ hpd
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hpd
    have hzero : (∏ j, atom (d j) (p j)) = 0 := prod_eq_zero (mem_univ i) (by simp [atom, hi.symm])
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hzero, mul_zero, ite_self]
  · simp

private lemma position_zero_pendants (t : Fin 3) (s : Base) :
    position t (Fin.cons s (fun _ => 0)) = line t s := by
  rw [position_cons]
  funext i
  simp [direction]

/-- In the natural leaf pattern `(r,d)`, the identity-pendant tensor has entry `m k / 4` if
`d` vanishes at `t` and equals `k` on both remaining leaves, and zero otherwise. Here `k` is
read at `t+1` modulo three. The formula holds for arbitrary real interior weights.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Proposition 4.1(a). -/
theorem interior_apply (t : Fin 3) (m : Base → ℝ) (z : Base × Contrast) :
    interior t m z = if line t (z.2 (t+1)) = z.2 then m (z.2 (t+1)) / 4 else 0 := by
  change quartet t (Fin.cons m (fun _ => atom 0)) z = _
  rw [fixed_pendants]
  simp only [position_zero_pendants]
  by_cases h : line t (z.2 (t+1)) = z.2
  · rw [ite_eq_left h, sum_eq_single (z.2 (t+1))]
    · simp [h]
    · intro a _ ha
      exact ite_eq_right fun he => ha ((line_inj t) (he.trans h.symm))
    · simp
  · rw [ite_eq_right h, sum_eq_zero, zero_div]
    intro a _
    apply ite_eq_right
    intro he
    exact h (by rw [← he, read_line])

private lemma interior_line (t : Fin 3) (m : Base → ℝ) (r k : Base) :
    interior t m (r, line t k) = m k / 4 := by simp [interior_apply, read_line]

private lemma interior_mem (t : Fin 3) (m : Row) : interior t m.weights ∈ region t := by
  refine ⟨Fin.cons m (fun _ => Convexity.StdSimplex.single 0), ?_⟩
  apply congrArg (quartet t)
  funext e
  exact Fin.cases rfl (fun _ => atom_weights 0) e

private lemma tensor_simplex {t : Fin 3} {q : Tensor} (hq : q ∈ region t) :
    (∀ z, 0 ≤ q z) ∧ ∑ z, q z = 1 := by
  obtain ⟨w, rfl⟩ := hq
  have hmass : ∑ c : Config, weight (fun e => (w e).weights) c = 1 := by
    simp only [weight, ← Fintype.prod_sum, fun e => (w e).total_of_fintype, prod_const_one]
  have htotal : (∑ d : Contrast, ∑ c : Config, if position t c = d then
      weight (fun e => (w e).weights) c else 0) = 1 := by
    rw [sum_comm]; simpa using hmass
  constructor
  · intro z
    change 0 ≤ (∑ c : Config, if position t c = z.2 then
      weight (fun e => (w e).weights) c else 0) / 4
    exact div_nonneg (sum_nonneg fun c _ =>
      ite_nonneg (prod_nonneg fun e _ => (w e).weights_nonneg _) le_rfl) (by norm_num)
  · change ∑ z : Base × Contrast, ((∑ c : Config, if position t c = z.2 then
      weight (fun e => (w e).weights) c else 0) / 4) = 1
    rw [Fintype.sum_prod_type]
    simp [← sum_div, htotal, Fintype.card_prod, Fintype.card_fin]

private lemma compact_region (t : Fin 3) : IsCompact (region t) := by
  apply isCompact_range
  apply (PiLp.continuous_toLp 2 (fun _ : Base × Contrast => ℝ)).comp
  apply continuous_pi
  intro z
  apply Continuous.div_const
  apply continuous_finsetSum
  intro c _
  split_ifs
  · apply continuous_finsetProd
    intro e _
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ (c e)).comp (continuous_apply e)
  · exact continuous_const

private lemma row_pos (m : Row) : ∃ i, 0 < m.weights i := by
  by_contra! h
  have hs := m.total_of_fintype
  simp [fun i => le_antisymm (h i) (m.weights_nonneg i)] at hs

private lemma row_atom_of_support (m : Row) (k : Base)
    (h : ∀ j, 0 < m.weights j → j = k) : (m.weights : Base → ℝ) = atom k := by
  have hz (j : Base) (hj : j ≠ k) : m.weights j = 0 :=
    le_antisymm (not_lt.mp (fun hp => hj (h j hp))) (m.weights_nonneg _)
  have hs := m.total_of_fintype
  rw [sum_eq_single k (fun j _ hj => hz j hj) (by simp)] at hs
  funext j
  by_cases hj : j = k
  · simp [hj, atom, hs]
  · simp [atom, Ne.symm hj, hz j hj]

private lemma pure_quartet (t : Fin 3) (c : Config) (z : Base × Contrast) :
    quartet t (fun e => atom (c e)) z = if position t c = z.2 then 1/4 else 0 := by
  change (∑ d : Config, _) / 4 = _
  rw [sum_eq_single c]
  · simp [atom, ite_div]
  · intro d _ hd
    obtain ⟨e, he⟩ := Function.ne_iff.mp hd
    have hw : weight (fun i => atom (c i)) d = 0 :=
      prod_eq_zero (mem_univ e) (by simp [atom, he.symm])
    change (if position t d = z.2 then weight (fun i => atom (c i)) d else 0) = 0
    simp [hw]
  · simp

private lemma cross_direction : ∀ (t u : Fin 3), t ≠ u → ∀ (e : Fin 5) (a b : Base),
    direction u e a = line t b → a = 0 := by decide

private lemma direction_sub : ∀ (t : Fin 3) (e : Fin 5) (a b : Base),
    direction t e (a-b) = direction t e a - direction t e b := by decide

private lemma line_sub (t : Fin 3) (a b : Base) : line t (a-b) = line t a - line t b := by
  funext i; by_cases hi : i = t <;> simp [line, hi]

private lemma update_position (t : Fin 3) (c : Config) (e : Fin 5) (a : Base) :
    position t (Function.update c e a) - position t c = direction t e (a-c e) := by
  unfold position
  rw [← sum_sub_distrib, sum_eq_single e]
  · simp [direction_sub]
  · intro i _ hi; simp [Function.update_of_ne hi]
  · simp

private lemma position_surjective (t : Fin 3) : Function.Surjective (position t) := by
  intro v
  refine ⟨![0,0,v 0,v 1,v 2], ?_⟩
  funext j
  fin_cases j <;> simp [position, direction, line, Fin.sum_univ_succ, Finset.sum_apply]

private lemma coordinate_pos (t : Fin 3) (w : Fin 5 → Row) (c : Config)
    (hc : ∀ e, 0 < (w e).weights (c e)) :
    0 < quartet t (fun e => (w e).weights) (0, position t c) := by
  have hw : 0 < weight (fun e => (w e).weights) c := prod_pos fun e _ => hc e
  change 0 < (∑ d : Config, _) / 4
  apply div_pos _ (by norm_num)
  apply lt_of_lt_of_le hw
  have hb (d : Config) : 0 ≤ (if position t d = position t c then
      weight (fun e => (w e).weights) d else 0) :=
    ite_nonneg (prod_nonneg fun e _ => (w e).weights_nonneg _) le_rfl
  simpa only [ite_true, eq_self, weight] using single_le_sum (fun d _ => hb d) (mem_univ c)

private lemma cross_mem_iff {t u : Fin 3} (htu : t ≠ u) (m : Row) :
    interior t m.weights ∈ region u ↔ ∃ k, (m.weights : Base → ℝ) = atom k := by
  constructor
  · rintro ⟨w, hw⟩
    change quartet u (fun e => (w e).weights) = interior t m.weights at hw
    have onLine (c : Config) (hc : ∀ e, 0 < (w e).weights (c e)) :
        ∃ k, position u c = line t k := by
      have hp := coordinate_pos u w c hc
      rw [hw, interior_apply] at hp
      split_ifs at hp with h
      · exact ⟨_, h.symm⟩
      · exact absurd hp (lt_irrefl _)
    choose c hc using fun e => row_pos (w e)
    obtain ⟨k, hk⟩ := onLine c hc
    have hdet (e : Fin 5) : ((w e).weights : Base → ℝ) = atom (c e) := by
      apply row_atom_of_support
      intro a ha
      have hpos (i : Fin 5) : 0 < (w i).weights (Function.update c e a i) := by
        by_cases h : i = e
        · simpa [h] using ha
        · simpa [Function.update_of_ne h] using hc i
      obtain ⟨l, hl⟩ := onLine _ hpos
      have hd := update_position u c e a
      rw [hl, hk, ← line_sub] at hd
      exact sub_eq_zero.mp (cross_direction t u htu e _ _ hd.symm)
    refine ⟨k, row_atom_of_support m k ?_⟩
    intro j hj
    have h := congrArg (fun q : Tensor => q (0, line t j)) hw
    change quartet u (fun e => (w e).weights) (0, line t j) = interior t m.weights _ at h
    simp only [hdet, pure_quartet, hk, interior_line] at h
    by_contra hne
    rw [ite_eq_right (fun he => hne ((line_inj t) he).symm)] at h
    linarith
  · rintro ⟨k, hk⟩
    obtain ⟨c, hc⟩ := position_surjective u (line t k)
    refine ⟨fun e => Convexity.StdSimplex.single (c e), ?_⟩
    ext z
    simp only [atom_weights, pure_quartet, hc, hk, interior_apply, atom]
    by_cases hz : line t k = z.2
    · rw [← hz]; simp [read_line]
    · rw [ite_eq_right hz]
      by_cases hr : line t (z.2 (t+1)) = z.2
      · have hne : k ≠ z.2 (t+1) := fun h => hz ((congrArg (line t) h).trans hr)
        simp [hr, hne]
      · simp [hr]

/-- For a signed K81 row `m` of total mass one, its projected row has entries
`max (m k - c) 0`, where `c` is the maximum of `(∑ k ∈ S, m k - 1) / |S|` over subsets `S`
(the empty subset contributes zero).
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Definition 3.1 and
Lemma 3.2 (threshold characterization derived here). -/
noncomputable def projectedRow (m : Base → ℝ) (hm : ∑ k, m k = 1) :
    Convexity.StdSimplex ℝ Base where
  weights := Finsupp.equivFunOnFinite.symm
    (fun k => max (m k - EuclideanSpace.simplexThreshold m) 0)
  nonneg k := by simp
  total := by simpa [Finsupp.sum_fintype] using (EuclideanSpace.simplexThreshold_spec m hm).2

private lemma projected_apply (m : Base → ℝ) (hm : ∑ k, m k = 1) (k : Base) :
    (projectedRow m hm).weights k = max (m k - EuclideanSpace.simplexThreshold m) 0 := rfl

/-- For any signed K81 row `m` of mass one and any starting nucleotide `i`, the row of the
projected transition matrix minimizes Euclidean distance over all probability rows `z`.
The squared-distance remainder bounds the squared distance from the projected row to `z`,
so the minimizer is unique. Summing over rows gives Frobenius optimality for the matrix.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Definition 3.1 and the
following paragraph give the rowwise minimization; Lemma 3.2(iii) and Remark 3.3 explain why
projection commutes with those permutations. The squared-distance bound is derived here. -/
theorem projectedRow_dist_sq (m : Base → ℝ) (hm : ∑ k, m k = 1) (i : Base)
    (z : EuclideanSpace ℝ Base) (hz : (∀ j, 0 ≤ z j) ∧ ∑ j, z j = 1) :
    let x := WithLp.toLp 2 (fun j => m (j-i))
    let y := WithLp.toLp 2 (fun j => (projectedRow m hm).weights (j-i))
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  apply EuclideanSpace.dist_sq_add_le_of_simplex_threshold _ _ _ (EuclideanSpace.simplexThreshold m)
  · exact fun k => projected_apply m hm (k-i)
  · have h := (Equiv.subRight i).sum_comp (fun k => (projectedRow m hm).weights k)
    exact h.trans (projectedRow m hm).total_of_fintype
  · exact hz

private lemma lifted_clip (t : Fin 3) (m : Base → ℝ) (hm : ∑ k, m k = 1) (z : Base × Contrast) :
    interior t (projectedRow m hm).weights z =
      max (interior t m z - EuclideanSpace.simplexThreshold m / 4) 0 := by
  simp only [interior_apply, projected_apply]
  split_ifs
  · rw [← sub_div, ← zero_div (4 : ℝ), max_div_div_right (by norm_num : (0 : ℝ) ≤ 4), zero_div]
  · have := (EuclideanSpace.simplexThreshold_spec m hm).1
    exact (max_eq_right (by linarith)).symm

/-- With a mass-one signed K81 interior row and four identity pendant transitions, substituting
the projected interior row gives a point of the same stochastic region. It uniquely minimizes
Euclidean distance from the original tensor even over the entire probability simplex: every
probability tensor satisfies the displayed squared-distance bound.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Proposition 4.1(a), gives the
unique closest point for a non-stochastic interior row. The squared-distance remainder and the
extension to stochastic interior rows are proved here. -/
theorem closest_stochastic_point (t : Fin 3) (m : Base → ℝ) (hm : ∑ k, m k = 1) :
    let p := interior t m
    let q := interior t (projectedRow m hm).weights
    q ∈ region t ∧ infDist p (region t) = dist p q ∧
      ∀ z : Tensor, ((∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1) →
        dist p q ^ 2 + dist q z ^ 2 ≤ dist p z ^ 2 := by
  let p := interior t m
  let q := interior t (projectedRow m hm).weights
  have hq : q ∈ region t := interior_mem t _
  have hbound (z : Tensor) (hz : (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1) :=
    EuclideanSpace.dist_sq_add_le_of_simplex_threshold p q z _ (lifted_clip t m hm)
      (tensor_simplex hq).2 hz
  refine ⟨hq, le_antisymm (infDist_le_dist_of_mem hq) ((le_infDist ⟨q, hq⟩).2 ?_), hbound⟩
  intro z hz
  have := hbound z (tensor_simplex hz)
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := p) (y := z), sq_nonneg (dist q z)]

/-- For four identity pendant transitions and any mass-one (possibly signed) K81 interior row,
a probability tensor attains the distance to the given tree's stochastic region if and only
if it is the tensor obtained by projecting the interior row. The competitor need not belong
to any tree model.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Proposition 4.1(a). -/
theorem eq_projected_iff_attains (t : Fin 3) (m : Base → ℝ) (hm : ∑ k, m k = 1)
    (z : Tensor) (hz : (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1) :
    z = interior t (projectedRow m hm).weights ↔
      dist (interior t m) z = infDist (interior t m) (region t) := by
  obtain ⟨_, he, hb⟩ := closest_stochastic_point t m hm
  rw [he]
  refine ⟨fun h => congrArg (dist (interior t m)) h, fun h => ?_⟩
  have hsq := hb z hz
  rw [h] at hsq
  exact (dist_eq_zero.mp (show dist (interior t (projectedRow m hm).weights) z = 0 by
    nlinarith [sq_nonneg (dist (interior t (projectedRow m hm).weights) z)])).symm

/-- The K81 matrix of a row `m` is a permutation matrix when some nucleotide permutation `σ`
has matrix entries `m (j-i) = 1` for `j = σ i` and zero otherwise.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Lemma 3.6. -/
def IsPermutationRow (m : Base → ℝ) : Prop :=
  ∃ σ : Equiv.Perm Base, ∀ i j, m (j-i) = if σ i = j then 1 else 0

private lemma atom_iff_permutation (m : Base → ℝ) :
    (∃ k, m = atom k) ↔ IsPermutationRow m := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨Equiv.addRight k, fun i j => ?_⟩
    change (if k = j-i then (1:ℝ) else 0) = if i+k = j then 1 else 0
    have h : k = j-i ↔ i+k = j := by rw [eq_sub_iff_add_eq, add_comm k i]
    simp only [h]
  · rintro ⟨σ, h⟩
    exact ⟨σ 0, funext fun j => by simpa [atom] using h 0 j⟩

/-- For distinct quartet topologies `t,u`, let `p` have four identity pendant matrices and a
non-stochastic K81 interior row `m` (mass one, some negative entry), and let `q` replace `m`
by its projected row. The distance to `t` is positive and no greater than that to `u`.
Equality holds exactly when `q` lies in both stochastic regions, equivalently when the
projected matrix is a permutation matrix.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Proposition 4.1(b,c). -/
theorem compare_stochastic_regions {t u : Fin 3} (htu : t ≠ u) (m : Base → ℝ)
    (hm : ∑ k, m k = 1) (hneg : ∃ k, m k < 0) :
    let p := interior t m
    let q := interior t (projectedRow m hm).weights
    0 < infDist p (region t) ∧ infDist p (region t) ≤ infDist p (region u) ∧
      (infDist p (region t) = infDist p (region u) ↔ q ∈ region t ∩ region u) ∧
      (q ∈ region t ∩ region u ↔ IsPermutationRow (projectedRow m hm).weights) := by
  let p := interior t m
  let q := interior t (projectedRow m hm).weights
  obtain ⟨hqt, he, hb⟩ := closest_stochastic_point t m hm
  obtain ⟨r, hr, he'⟩ := (compact_region u).exists_infDist_eq_dist
    ⟨_, interior_mem u (projectedRow m hm)⟩ p
  have hh := hb r (tensor_simplex hr)
  have hle : infDist p (region t) ≤ infDist p (region u) := by
    rw [he, he']
    change dist p q ≤ dist p r
    change dist p q ^ 2 + dist q r ^ 2 ≤ dist p r ^ 2 at hh
    nlinarith [dist_nonneg (x := p) (y := r), sq_nonneg (dist q r)]
  refine ⟨?_, hle, ⟨?_, ?_⟩, ?_⟩
  · rw [he, dist_pos]
    intro hpq
    obtain ⟨k, hk⟩ := hneg
    have h := congrArg (fun z : Tensor => z (0, line t k)) hpq
    change interior t m _ = interior t (projectedRow m hm).weights _ at h
    rw [interior_line, interior_line] at h
    linarith [(projectedRow m hm).weights_nonneg k]
  · intro h
    have hd : dist p q = dist p r := he.symm.trans (h.trans he')
    change dist p q ^ 2 + dist q r ^ 2 ≤ dist p r ^ 2 at hh
    rw [hd] at hh
    have hqr : q = r := dist_eq_zero.mp (by nlinarith [sq_nonneg (dist q r)])
    exact ⟨hqt, show q ∈ region u by rwa [hqr]⟩
  · intro h
    exact le_antisymm hle (he ▸ infDist_le_dist_of_mem h.2)
  · exact (and_iff_right hqt).trans ((cross_mem_iff htu _).trans (atom_iff_permutation _))

/-- Let `t` and `u` be distinct topologies, and `p₀` the identity-pendant tensor on `t` of a
non-stochastic K81 row `m` of mass one whose projected matrix is not a permutation. The gap
between the wrong-tree and own-tree distances is positive. Every real tensor `p` at Euclidean
distance strictly less than half this gap from `p₀` is strictly closer to `t` than to `u`.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Theorem 4.3. -/
theorem robust_tree_preference {t u : Fin 3} (htu : t ≠ u) (m : Base → ℝ)
    (hm : ∑ k, m k = 1) (hneg : ∃ k, m k < 0)
    (hn : ¬ IsPermutationRow (projectedRow m hm).weights) :
    let p₀ := interior t m
    0 < infDist p₀ (region u) - infDist p₀ (region t) ∧
      ∀ p : Tensor, dist p p₀ < (infDist p₀ (region u) - infDist p₀ (region t)) / 2 →
        infDist p (region t) < infDist p (region u) := by
  let p₀ := interior t m
  obtain ⟨_, hle, h₁, h₂⟩ := compare_stochastic_regions htu m hm hneg
  refine ⟨sub_pos.mpr (lt_of_le_of_ne hle (fun he => hn (h₂.mp (h₁.mp he)))), ?_⟩
  intro p hp
  have hA := infDist_le_infDist_add_dist (x := p) (y := p₀) (s := region t)
  have hB := infDist_le_infDist_add_dist (x := p₀) (y := p) (s := region u)
  rw [dist_comm p₀ p] at hB
  change dist p p₀ < (infDist p₀ (region u) - infDist p₀ (region t)) / 2 at hp
  linarith

end Phylogenetics.KimuraQuartet

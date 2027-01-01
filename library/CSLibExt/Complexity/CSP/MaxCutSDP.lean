/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.CSP.BasicSDPValue
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The basic SDP relaxation of Max-Cut

Max-Cut is the generalized CSP on the labels $\{0, 1\}$ whose single payoff is the predicate
$y_0 \ne y_1$ (`maxCutPredicate`). An instance on a finite set $V$ of variables is a probability
distribution on ordered pairs of variables, and a pair may repeat a variable. It gives $V$ the edge
weights $w_{uv} = I(u, v) + I(v, u)$ (`edgeWeight`), and the value of an assignment is the weight of
the cut that it defines (`value_maxCut`).

The basic SDP relaxation of such an instance coincides with the relaxation of Goemans and Williamson
for these weights: the two programs attain the same objectives (`sdpObjective_image_maxCut`), so
$\operatorname{sdp}(I)$ is the maximum of $\frac12 \sum_{u < v} w_{uv} (1 - Y_{uv})$ over the
positive semidefinite matrices $Y$ with unit diagonal (`isGreatest_sdpValue_maxCut`), which is also
the value of their relaxation over unit vectors (`sdpValue_maxCut`). As in
`MathlibExt.Combinatorics.Optimization.MaxCutRelaxation`, $V$ is linearly ordered, so that each pair
is counted once.

## References

* [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?* (STOC 2008)
  (not read; unverified)][raghavendra2008optimal]
* [M. X. Goemans and D. P. Williamson, *Improved Approximation Algorithms for Maximum Cut and
  Satisfiability Problems Using Semidefinite Programming* (§2 and §4) (not read;
  unverified)][goemans1995improved]
-/

@[expose] public section

namespace Cslib.Complexity.CSP

open MathlibExt.Combinatorics.Optimization
open scoped RealInnerProductSpace

/-- **The Max-Cut predicate.** The pairs $y \in \{0, 1\}^2$ of labels with $y_0 \ne y_1$. -/
def maxCutPredicate : Set (Fin 2 → Fin 2) := {y | y 0 ≠ y 1}

namespace PayoffInstance

variable {V : Type*} [Fintype V]

/-- **Edge weights of a Max-Cut instance.** Let $I$ be an instance of Max-Cut on a finite set $V$ of
variables. The weight of $u, v \in V$ is $I(u, v) + I(v, u)$, where $I(u, v)$ is the probability of
the constraint on the ordered pair $(u, v)$. For $u \ne v$ it is the probability that a random
constraint is on $u$ and $v$ in either order. -/
def edgeWeight (I : PayoffInstance V (predicatePayoff maxCutPredicate)) (u v : V) : ℝ :=
  (I.constraints ((), ![u, v])).toReal + (I.constraints ((), ![v, u])).toReal

/-- A sum over the four pairs of labels. -/
private theorem sum_labels (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ y, F y = F ![0, 0] + F ![0, 1] + (F ![1, 0] + F ![1, 1]) := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

/-- The payoff of Max-Cut is `0` on equal labels and `1` on distinct labels. -/
private theorem payoff_maxCut (i : Unit) (y : Fin 2 → Fin 2) :
    (predicatePayoff maxCutPredicate i y).val = if y 0 = y 1 then 0 else 1 := by
  by_cases h : y 0 = y 1 <;> simp [predicatePayoff, maxCutPredicate, h]

variable [LinearOrder V]

/-- For `g` symmetric and zero on the diagonal, the expectation of `g u v` over the constraints
`(u, v)` of a Max-Cut instance is its sum over the pairs `u < v` with the edge weights. -/
private theorem sum_constraints (I : PayoffInstance V (predicatePayoff maxCutPredicate))
    {g : V → V → ℝ} (hg : ∀ u v, g u v = g v u) (hg₀ : ∀ u, g u u = 0) :
    ∑ c, (I.constraints c).toReal * g (c.2 0) (c.2 1) =
      ∑ p ∈ GoemansWilliamson.pairs V, I.edgeWeight p.1 p.2 * g p.1 p.2 := by
  let F (p : V × V) : ℝ := (I.constraints ((), ![p.1, p.2])).toReal * g p.1 p.2
  have h₁ : ∑ c, (I.constraints c).toReal * g (c.2 0) (c.2 1) = ∑ p, F p := by
    rw [Fintype.sum_prod_type, Fintype.sum_unique,
      ← (finTwoArrowEquiv V).symm.sum_comp]
    rfl
  have h₂ : ∑ p with ¬p.1 < p.2, F p = ∑ p ∈ GoemansWilliamson.pairs V, F p.swap := by
    calc ∑ p with ¬p.1 < p.2, F p = ∑ p : V × V with p.2 < p.1, F p := by
          refine (Finset.sum_subset (fun p hp ↦ ?_) fun p hp hp' ↦ ?_).symm
          · simp only [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, hp.2.not_gt⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp hp'
            simp [F, le_antisymm hp hp', hg₀]
      _ = _ := Finset.sum_equiv (Equiv.prodComm V V) (fun p ↦ by simp [GoemansWilliamson.pairs])
          fun _ _ ↦ rfl
  rw [h₁, ← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ p.1 < p.2), h₂]
  change ∑ p ∈ GoemansWilliamson.pairs V, F p + _ = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [F, edgeWeight, Prod.fst_swap, Prod.snd_swap, hg p.2 p.1]
  ring

/-- **Assignments of Max-Cut are cuts.** Let $I$ be an instance of Max-Cut on a finite linearly
ordered set $V$ of variables, and let $x : V \to \{0, 1\}$. The value of $x$ is the weight of the
cut between $\{v : x(v) = 1\}$ and its complement, for the edge weights $w_{uv} = I(u, v) + I(v, u)$
of $I$. -/
theorem value_maxCut (I : PayoffInstance V (predicatePayoff maxCutPredicate)) (x : V → Fin 2) :
    I.value x = GoemansWilliamson.cutWeight I.edgeWeight {v | x v = 1} := by
  rw [value_eq_sum, GoemansWilliamson.cutWeight]
  have h := I.sum_constraints (g := fun u v ↦ if x u = x v then 0 else 1)
    (fun u v ↦ by simp only [eq_comm]) (fun u ↦ by simp)
  simp_rw [payoff_maxCut]
  refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  have h₂ (a a' : Fin 2) : (a = 1 ↔ a' = 1) ↔ a = a' := by lia
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h₂, mul_ite, mul_zero, mul_one]

/-- Let `Y` be positive semidefinite with unit diagonal. If on each constraint `(u, v)` of positive
probability the local distribution gives the two positions distinct labels with probability
`(1 - Y u v) / 2`, then its basic SDP objective is the Goemans–Williamson objective of `Y`. -/
private theorem sdpObjective_maxCut (I : PayoffInstance V (predicatePayoff maxCutPredicate))
    {μ : Unit × (Fin 2 → V) → PMF (Fin 2 → Fin 2)} {Y : Matrix V V ℝ}
    (hY : GoemansWilliamson.SDPFeasible Y)
    (hμ : ∀ c ∈ I.constraints.support,
      (μ c ![0, 1]).toReal + (μ c ![1, 0]).toReal = (1 - Y (c.2 0) (c.2 1)) / 2) :
    I.sdpObjective μ = GoemansWilliamson.sdpObjective I.edgeWeight Y := by
  have h := I.sum_constraints (g := fun u v ↦ (1 - Y u v) / 2)
    (fun u v ↦ by rw [← hY.1.1.apply u v]; simp) (fun u ↦ by simp [hY.2])
  rw [GoemansWilliamson.sdpObjective, sdpObjective]
  simp_rw [mul_div_assoc]
  rw [← h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c ∈ I.constraints.support
  · rw [← hμ c hc, sum_labels]
    simp [payoff_maxCut]
  · rw [PMF.mem_support_iff, not_not] at hc
    simp [hc]

/-- The only pair of labels `y` with `y 0 = a` and `y 1 = a'` is `![a, a']`. -/
private theorem filter_labels (a a' : Fin 2) :
    ({y | y 0 = a ∧ y 1 = a'} : Finset (Fin 2 → Fin 2)) = {![a, a']} := by
  ext y
  simp [funext_iff, Fin.forall_fin_two]

/-- Every solution of the basic SDP relaxation of a Max-Cut instance, in any real inner product
space, has the Goemans–Williamson objective of a positive semidefinite matrix with unit diagonal. -/
private theorem IsBasicSDPSumSolution.exists_sdpFeasible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : PayoffInstance V (predicatePayoff maxCutPredicate)}
    {b : V → Fin 2 → E} {e : E} {μ : Unit × (Fin 2 → V) → PMF (Fin 2 → Fin 2)}
    (h : I.IsBasicSDPSumSolution b e μ) :
    ∃ Y, GoemansWilliamson.SDPFeasible Y ∧
      GoemansWilliamson.sdpObjective I.edgeWeight Y = I.sdpObjective μ := by
  classical
  obtain ⟨hcorr, hsum, he⟩ := h
  let x (v : V) : E := if ‖b v 0 - b v 1‖ = 1 then b v 0 - b v 1 else e
  have hx v : ‖x v‖ = 1 := by
    by_cases hv : ‖b v 0 - b v 1‖ = 1 <;> simp [x, hv, he]
  have hY : GoemansWilliamson.SDPFeasible (Matrix.gram ℝ x) :=
    ⟨Matrix.posSemidef_gram ℝ x, fun v ↦ by
      rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hx, one_pow]⟩
  refine ⟨_, hY, (I.sdpObjective_maxCut hY fun c hc ↦ ?_).symm⟩
  have hsum' v : b v 0 + b v 1 = e := by rw [← hsum v, Fin.sum_univ_two]
  have hx' i : x (c.2 i) = b (c.2 i) 0 - b (c.2 i) 1 := by
    have h₀ : ⟪b (c.2 i) 0, b (c.2 i) 1⟫ = 0 := by
      rw [hcorr c hc, Finset.sum_eq_zero]
      intro y hy
      simp only [Finset.mem_filter] at hy
      exact absurd (hy.2.1.symm.trans hy.2.2) (by decide)
    refine ite_eq_left ?_
    rw [← he, ← hsum' (c.2 i), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
      norm_add_sq_real, h₀]
    ring
  have hμ a a' : (μ c ![a, a']).toReal = ⟪b (c.2 0) a, b (c.2 1) a'⟫ := by
    rw [hcorr c hc, ← Finset.sum_singleton (fun y ↦ (μ c y).toReal), ← filter_labels a a']
  have h₁ : ⟪b (c.2 0) 0 + b (c.2 0) 1, b (c.2 1) 0 + b (c.2 1) 1⟫ = 1 := by
    rw [hsum', hsum', real_inner_self_eq_norm_sq, he, one_pow]
  rw [Matrix.gram_apply, hx', hx', hμ, hμ]
  simp only [inner_add_left, inner_add_right] at h₁
  simp only [inner_sub_left, inner_sub_right]
  linarith

/-- The sign `1` of the label `0` and `-1` of the label `1`. -/
private def labelSign (a : Fin 2) : ℝ := if a = 0 then 1 else -1

/-- The Goemans–Williamson objective of every positive semidefinite matrix with unit diagonal is the
objective of a solution of the basic SDP relaxation of the Max-Cut instance, with vectors in
`ℝ × ℝ^m` for some `m`. -/
private theorem exists_solution_of_sdpFeasible
    (I : PayoffInstance V (predicatePayoff maxCutPredicate)) {Y : Matrix V V ℝ}
    (hY : GoemansWilliamson.SDPFeasible Y) :
    ∃ (m : ℕ) (b : V → Fin 2 → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
      (e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
      (μ : Unit × (Fin 2 → V) → PMF (Fin 2 → Fin 2)), I.IsBasicSDPSumSolution b e μ ∧
        I.sdpObjective μ = GoemansWilliamson.sdpObjective I.edgeWeight Y := by
  classical
  obtain ⟨m, x, hx, rfl⟩ := GoemansWilliamson.exists_gram_eq_of_sdpFeasible hY
  have habs u v := abs_le.1 (GoemansWilliamson.abs_inner_le_one (hx u) (hx v))
  let p (c : Unit × (Fin 2 → V)) (y : Fin 2 → Fin 2) : ℝ :=
    (1 + labelSign (y 0) * labelSign (y 1) * ⟪x (c.2 0), x (c.2 1)⟫) / 4
  have hp c y : 0 ≤ p c y := by
    have := habs (c.2 0) (c.2 1)
    unfold p labelSign
    split_ifs <;> linarith
  let μ (c : Unit × (Fin 2 → V)) : PMF (Fin 2 → Fin 2) :=
    PMF.ofFintype (fun y ↦ ENNReal.ofReal (p c y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hp c y, sum_labels, ← ENNReal.ofReal_one]
      congr 1
      simp [p, labelSign]
      ring)
  have hμ c y : (μ c y).toReal = p c y := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp c y)]
  refine ⟨m, fun v a ↦ WithLp.toLp 2 (1 / 2, (labelSign a / 2) • x v), WithLp.toLp 2 (1, 0), μ,
    ⟨fun c _ i j a a' ↦ ?_, fun v ↦ ?_, ?_⟩, I.sdpObjective_maxCut hY fun c _ ↦ ?_⟩
  · have h₁ : ⟪x (c.2 1), x (c.2 0)⟫ = ⟪x (c.2 0), x (c.2 1)⟫ := real_inner_comm _ _
    rw [Finset.sum_filter, sum_labels, WithLp.prod_inner_apply]
    simp only [hμ, p, real_inner_smul_left, real_inner_smul_right, Real.inner_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases a' <;>
      simp [labelSign, hx, h₁] <;> ring
  · rw [Fin.sum_univ_two, ← WithLp.toLp_add]
    simp [labelSign, ← add_smul]
    norm_num
  · rw [WithLp.prod_norm_eq_of_L2]
    simp
  · rw [hμ, hμ, Matrix.gram_apply]
    simp [p, labelSign]
    ring

/-- **The basic SDP of Max-Cut attains the Goemans–Williamson objectives.** Let $I$ be an instance
of Max-Cut on a finite linearly ordered set $V$ of variables, with edge weights
$w_{uv} = I(u, v) + I(v, u)$. A real number is the objective of a solution of the basic SDP
relaxation of $I$ with vectors in some $\mathbb{R}^N$ if and only if it equals
$\frac12 \sum_{u < v} w_{uv} (1 - Y_{uv})$ for some positive semidefinite real matrix $Y$ indexed by
$V$ with $Y_{vv} = 1$ for all $v$.

Source: the basic SDP relaxation is that of [P. Raghavendra, *Optimal Algorithms and
Inapproximability Results for Every CSP?* (STOC 2008) (not read;
unverified)][raghavendra2008optimal], and the relaxation of Max-Cut is that of [M. X. Goemans and
D. P. Williamson, *Improved Approximation Algorithms for Maximum Cut and Satisfiability Problems
Using Semidefinite Programming* (§2 and §4) (not read; unverified)][goemans1995improved]. The proof
is given here. -/
theorem sdpObjective_image_maxCut (I : PayoffInstance V (predicatePayoff maxCutPredicate)) :
    {r | ∃ (N : ℕ) (b : V → Fin 2 → EuclideanSpace ℝ (Fin N)) (e : EuclideanSpace ℝ (Fin N))
      (μ : Unit × (Fin 2 → V) → PMF (Fin 2 → Fin 2)),
        I.IsBasicSDPSumSolution b e μ ∧ I.sdpObjective μ = r} =
      GoemansWilliamson.sdpObjective I.edgeWeight '' {Y | GoemansWilliamson.SDPFeasible Y} := by
  ext r
  constructor
  · rintro ⟨N, b, e, μ, h, rfl⟩
    exact h.exists_sdpFeasible
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨m, b, e, μ, h, hμ⟩ := I.exists_solution_of_sdpFeasible hY
    obtain ⟨b', e', h'⟩ := h.exists_euclideanSpace (Nat.le_succ _) (Nat.succ_pos _)
    exact ⟨_, b', e', μ, h', hμ⟩

/-- **For Max-Cut the basic SDP is the Goemans–Williamson relaxation.** Let $I$ be an instance of
Max-Cut on a finite linearly ordered set $V$ of variables, with edge weights
$w_{uv} = I(u, v) + I(v, u)$. Then $\operatorname{sdp}(I)$ is the maximum of
$\frac12 \sum_{u < v} w_{uv} (1 - Y_{uv})$ over the positive semidefinite real matrices $Y$ indexed
by $V$ with $Y_{vv} = 1$ for all $v$, and the maximum is attained.

Source: the basic SDP relaxation is that of [P. Raghavendra, *Optimal Algorithms and
Inapproximability Results for Every CSP?* (STOC 2008) (not read;
unverified)][raghavendra2008optimal], and the relaxation of Max-Cut is that of [M. X. Goemans and
D. P. Williamson, *Improved Approximation Algorithms for Maximum Cut and Satisfiability Problems
Using Semidefinite Programming* (§2 and §4) (not read; unverified)][goemans1995improved]. The proof
is given here. -/
theorem isGreatest_sdpValue_maxCut (I : PayoffInstance V (predicatePayoff maxCutPredicate)) :
    IsGreatest (GoemansWilliamson.sdpObjective I.edgeWeight ''
      {Y | GoemansWilliamson.SDPFeasible Y}) I.sdpValue := by
  rw [← sdpObjective_image_maxCut]
  obtain ⟨b, e, μ, h, hμ⟩ := (I.isGreatest_sdpValue (Nat.le_succ _) (Nat.succ_pos _)).1
  refine ⟨⟨_, b, e, μ, h, hμ⟩, ?_⟩
  rintro _ ⟨N, b, e, μ, h, rfl⟩
  exact h.sdpObjective_le_sdpValue

/-- **For Max-Cut the basic SDP value is the value over unit vectors.** Let $I$ be an instance of
Max-Cut on a finite linearly ordered set $V$ of variables, with edge weights
$w_{uv} = I(u, v) + I(v, u)$, and let $m \ge |V|$. Then $\operatorname{sdp}(I)$ is the supremum of
$\frac12 \sum_{u < v} w_{uv} (1 - \langle x_u, x_v \rangle)$ over the families of unit vectors
$x_v \in \mathbb{R}^m$.

Source: the basic SDP relaxation is that of [P. Raghavendra, *Optimal Algorithms and
Inapproximability Results for Every CSP?* (STOC 2008) (not read;
unverified)][raghavendra2008optimal], and the relaxation of Max-Cut is that of [M. X. Goemans and
D. P. Williamson, *Improved Approximation Algorithms for Maximum Cut and Satisfiability Problems
Using Semidefinite Programming* (§2 and §4) (not read; unverified)][goemans1995improved]. The proof
is given here. -/
theorem sdpValue_maxCut (I : PayoffInstance V (predicatePayoff maxCutPredicate)) {m : ℕ}
    (hm : Fintype.card V ≤ m) :
    I.sdpValue = GoemansWilliamson.relaxationValue I.edgeWeight m := by
  rw [← I.isGreatest_sdpValue_maxCut.csSup_eq, GoemansWilliamson.relaxationValue, iSup]
  congr 1
  ext r
  constructor
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (GoemansWilliamson.sdpFeasible_iff_exists_unit_vectors hm Y).1 hY
    exact ⟨⟨v, hv⟩, (GoemansWilliamson.sdpFeasible_gram I.edgeWeight hv).2.symm⟩
  · rintro ⟨⟨v, hv⟩, rfl⟩
    have h := GoemansWilliamson.sdpFeasible_gram I.edgeWeight hv
    exact ⟨_, h.1, h.2⟩

end PayoffInstance

end Cslib.Complexity.CSP

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import MathlibExt.Analysis.Convex.LagrangeDuality
import Mathlib.Tactic.Linarith

/-!
# Formulation and LP lower bound for uncapacitated facility location

There are finitely many facilities (possibly none), at least one customer, and nonnegative real
opening and assignment costs. Binary variables encode which facilities open and the unique open
facility assigned to each customer. With the open facilities fixed, a fractional assignment can
be replaced by a cheapest supported facility for each customer without increasing cost. The
fully relaxed LP, with openings capped at one, gives a lower bound by weak duality.

## References

* David P. Williamson and David B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, §4.5, pp. 91–93, eqs. (4.6)–(4.8) and the displayed dual on p. 93.
  The dual here retains the multipliers for the upper bounds on openings, absent in the book's
  LP; setting these multipliers to zero recovers the displayed dual. <https://www.designofapproxalgs.com/>
* Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  §5.2.2, eq. (5.23), for the weak-duality step.
-/

public section

namespace Domains.OperationsResearch.FacilityLocation

open Finset

variable {I J : Type*} [Fintype I]

/-- **Facility location cost.** For finite facilities and customers, the cost of openings $y_i$
and assignments $x_{ij}$ with real coefficients $f_i,c_{ij}$ is
$\sum_i f_i y_i + \sum_j \sum_i c_{ij} x_{ij}$. This objective is defined even for infeasible
points, and empty sums are zero (Williamson–Shmoys, §4.5, eq. (4.6)). -/
noncomputable def cost [Fintype J] (f : I → ℝ) (c : I → J → ℝ)
    (y : I → ℝ) (x : I → J → ℝ) : ℝ :=
  (∑ i, f i * y i) + ∑ j, ∑ i, c i j * x i j

/-- **Relaxed facility location feasibility.** With finitely many facilities, each customer has
one unit of total assignment across facilities; the real opening and assignment variables satisfy
$0 \le y_i \le 1$ and $0 \le x_{ij} \le y_i$. The opening bounds apply even if there are no
customers. This is the capped relaxation of Williamson–Shmoys, §4.5, eqs. (4.7)–(4.8). -/
structure RelaxedFeasible (y : I → ℝ) (x : I → J → ℝ) : Prop where
  opening_nonneg : ∀ i, 0 ≤ y i
  assignment_nonneg : ∀ i j, 0 ≤ x i j
  assignment_sum : ∀ j, ∑ i, x i j = 1
  assignment_le_opening : ∀ i j, x i j ≤ y i
  opening_le_one : ∀ i, y i ≤ 1

/-- **Facility location with binary openings.** A point is feasible when it meets all the capped
LP constraints and every opening $y_i$ is either zero or one. Assignments may still be
fractional. -/
structure MixedFeasible (y : I → ℝ) (x : I → J → ℝ) : Prop where
  relaxed : RelaxedFeasible y x
  opening_binary : ∀ i, y i = 0 ∨ y i = 1

/-- **Integral facility location feasibility.** A point is feasible when it meets the capped LP
constraints and both openings and assignments are binary. This is the integer formulation in
Williamson–Shmoys, §4.5, eqs. (4.6)–(4.8) with the displayed binary constraints. -/
structure IntegralFeasible (y : I → ℝ) (x : I → J → ℝ) : Prop where
  mixed : MixedFeasible y x
  assignment_binary : ∀ i j, x i j = 0 ∨ x i j = 1

/-- **Optimal facility location cost.** For finite facilities and customers, take the infimum
of the real costs of points satisfying the chosen feasibility predicate, in the extended reals.
The value is $+\infty$ for an empty feasible set and $-\infty$ if costs are unbounded below. -/
noncomputable def opt [Fintype J] (f : I → ℝ) (c : I → J → ℝ)
    (P : (I → ℝ) → (I → J → ℝ) → Prop) : EReal :=
  ⨅ y, ⨅ x, ⨅ (_ : P y x), (cost f c y x : EReal)

/- The public objective equation lets clients compute costs without unfolding the model. -/
theorem cost_apply [Fintype J] (f : I → ℝ) (c : I → J → ℝ) (y : I → ℝ) (x : I → J → ℝ) :
    cost f c y x = (∑ i, f i * y i) + ∑ j, ∑ i, c i j * x i j := by simp only [cost]

/- The public infimum equation lets clients bound the optimum without unfolding the model. -/
theorem opt_eq_iInf [Fintype J] (f : I → ℝ) (c : I → J → ℝ)
    (P : (I → ℝ) → (I → J → ℝ) → Prop) :
    opt f c P = ⨅ y, ⨅ x, ⨅ (_ : P y x), (cost f c y x : EReal) := by simp only [opt]

/-- For finite facilities with decidable equality and real costs `c`, let `(y, x)` be mixed
feasible. Then `y` is the indicator of a set `S` of facilities, and every customer `j` has a
facility `a j` in `S` with `0 < x (a j) j` and `c (a j) j ≤ c i j` whenever `0 < x i j`. -/
private theorem exists_cheapest_open [DecidableEq I] (c : I → J → ℝ) {y : I → ℝ} {x : I → J → ℝ}
    (h : MixedFeasible y x) : ∃ (S : Finset I) (a : J → I), (∀ j, a j ∈ S) ∧
      (∀ i, y i = if i ∈ S then 1 else 0) ∧ (∀ j, 0 < x (a j) j) ∧
      ∀ i j, 0 < x i j → c (a j) j ≤ c i j := by
  have hsupp (j : J) : (univ.filter fun i => 0 < x i j).Nonempty := by
    rw [filter_nonempty_iff, ← sum_pos_iff_of_nonneg fun i _ => h.relaxed.assignment_nonneg i j,
      h.relaxed.assignment_sum]
    exact one_pos
  choose a ha hca using fun j => exists_min_image _ (c · j) (hsupp j)
  simp only [mem_filter, mem_univ, true_and] at ha hca
  refine ⟨univ.filter fun i => y i = 1, a, fun j => ?_, fun i => ?_, ha, fun i j => hca j i⟩
  · simpa using (h.opening_binary (a j)).resolve_left
      ((ha j).trans_le (h.relaxed.assignment_le_opening (a j) j)).ne'
  · rcases h.opening_binary i with hi | hi <;> simp [hi]

/-- **Formulation and LP lower bound for uncapacitated facility location.** For finite facilities
and a nonempty finite customer type, let real opening costs $f_i$ and assignment costs $c_{ij}$ be
nonnegative. Binary feasible points (one assignment per customer, $x_{ij} \le y_i$) encode a set
of open facilities and an assignment into that set, with the same cost. The extended-real
integer optimum is $+\infty$ if there are no facilities. With binary openings, fractional
assignments in $[0,1]$ can be rounded with the openings fixed and without increasing cost,
so the optimum is unchanged. The LP with $0 \le x_{ij} \le y_i \le 1$ and $y_i \ge 0$ has optimum
at most the integer optimum. A dual feasible point consists of unrestricted customer prices
$v_j$, nonnegative link multipliers $w_{ij}$ and nonnegative cap multipliers $z_i$, with
$v_j-w_{ij}\le c_{ij}$ and $\sum_j w_{ij}\le f_i+z_i$. Its value $\sum_j v_j-\sum_i z_i$ bounds the
LP optimum from below; subtracting that value from any integer solution's cost bounds the
solution's suboptimality from above. No metric assumption or approximation ratio is used.

Source: David P. Williamson and David B. Shmoys, *The Design of Approximation Algorithms*, §4.5,
pp. 91–93, eqs. (4.6)–(4.8) and the displayed dual on p. 93 (here with opening caps). -/
theorem uncapacitated_facility_location_lp_bounds [Fintype J] [DecidableEq I] [Nonempty J]
    (f : I → ℝ) (c : I → J → ℝ) (hf : ∀ i, 0 ≤ f i) (hc : ∀ i j, 0 ≤ c i j) :
    (∀ y x, IntegralFeasible y x ↔ ∃ (S : Finset I) (a : J → I),
      (∀ j, a j ∈ S) ∧ (∀ i, y i = if i ∈ S then 1 else 0) ∧
      (∀ i j, x i j = if i = a j then 1 else 0) ∧
      cost f c y x = (∑ i ∈ S, f i) + ∑ j, c (a j) j) ∧
    (IsEmpty I → opt f c IntegralFeasible = ⊤) ∧
    (∀ y x, MixedFeasible y x → ∃ xr, IntegralFeasible y xr ∧ cost f c y xr ≤ cost f c y x) ∧
    opt f c MixedFeasible = opt f c IntegralFeasible ∧
    opt f c RelaxedFeasible ≤ opt f c IntegralFeasible ∧
    (∀ (v : J → ℝ) (w : I → J → ℝ) (z : I → ℝ), (∀ i j, 0 ≤ w i j) → (∀ i, 0 ≤ z i) →
      (∀ i j, v j - w i j ≤ c i j) → (∀ i, ∑ j, w i j ≤ f i + z i) →
      let d := (∑ j, v j) - ∑ i, z i
      (d : EReal) ≤ opt f c RelaxedFeasible ∧ ∀ y x, IntegralFeasible y x →
        opt f c IntegralFeasible ≤ (cost f c y x : EReal) ∧
        cost f c y x - (opt f c IntegralFeasible).toReal ≤ cost f c y x - d) := by
  have opt_le {P : (I → ℝ) → (I → J → ℝ) → Prop} {y x} (h : P y x) :
      opt f c P ≤ (cost f c y x : EReal) := by
    rw [opt_eq_iInf]
    exact iInf_le_of_le y (iInf₂_le x h)
  have le_opt {P : (I → ℝ) → (I → J → ℝ) → Prop} {b : EReal}
      (h : ∀ y x, P y x → b ≤ (cost f c y x : EReal)) : b ≤ opt f c P := by
    rw [opt_eq_iInf]
    exact le_iInf fun y => le_iInf₂ (h y)
  have integral_of_assign (S : Finset I) (a : J → I) (ha : ∀ j, a j ∈ S) :
      IntegralFeasible (fun i => if i ∈ S then 1 else 0) (fun i j => if i = a j then 1 else 0) := by
    refine ⟨⟨⟨fun i => ?_, fun i j => ?_, by simp, fun i j => ?_, fun i => ?_⟩, fun i => ?_⟩,
      fun i j => ?_⟩ <;> split_ifs <;> simp_all
  have hround (y : I → ℝ) (x : I → J → ℝ) (h : MixedFeasible y x) :
      ∃ xr, IntegralFeasible y xr ∧ cost f c y xr ≤ cost f c y x := by
    obtain ⟨S, a, haS, hy, -, hca⟩ := exists_cheapest_open c h
    refine ⟨_, (funext hy).symm ▸ integral_of_assign S a haS, ?_⟩
    simp only [cost_apply]
    refine add_le_add_right (sum_le_sum fun j _ => ?_) _
    have hassign : ∑ i, c i j * (if i = a j then 1 else 0) = ∑ i, c (a j) j * x i j := by
      simp [← mul_sum, h.relaxed.assignment_sum j]
    refine hassign.trans_le (sum_le_sum fun i _ => ?_)
    rcases (h.relaxed.assignment_nonneg i j).eq_or_lt with hi | hi
    · simp [← hi]
    · exact mul_le_mul_of_nonneg_right (hca i j hi) hi.le
  have relaxed_le_integral : opt f c RelaxedFeasible ≤ opt f c IntegralFeasible :=
    le_opt fun _ _ h => opt_le h.mixed.relaxed
  refine ⟨fun y x => ⟨fun h => ?_, ?_⟩, fun _ => ?_, hround, ?_, relaxed_le_integral, ?_⟩
  · obtain ⟨S, a, haS, hy, ha, -⟩ := exists_cheapest_open c h.mixed
    have hle (i : I) (j : J) : (if i = a j then 1 else 0) ≤ x i j := by
      split_ifs with hi
      · exact ((h.assignment_binary i j).resolve_left (hi ▸ (ha j).ne')).ge
      · exact h.mixed.relaxed.assignment_nonneg i j
    have hx (i : I) (j : J) : x i j = if i = a j then 1 else 0 :=
      ((sum_eq_sum_iff_of_le fun i _ => hle i j).mp
        (by simp [h.mixed.relaxed.assignment_sum j]) i (mem_univ i)).symm
    exact ⟨S, a, haS, hy, hx, by simp [cost_apply, hy, hx]⟩
  · rintro ⟨S, a, ha, hy, hx, _⟩
    exact funext hy ▸ funext₂ hx ▸ integral_of_assign S a ha
  · exact eq_top_iff.mpr <| le_opt fun y x h => by
      simpa using h.mixed.relaxed.assignment_sum (Classical.arbitrary J)
  · refine le_antisymm (le_opt fun _ _ h => opt_le h.mixed) (le_opt fun y x h => ?_)
    obtain ⟨xr, hr, hcost⟩ := hround y x h
    exact (opt_le hr).trans (EReal.coe_le_coe_iff.mpr hcost)
  · intro v w z hw hz hvc hwf d
    let D : Set ((I → ℝ) × (I → J → ℝ)) :=
      {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ i j, 0 ≤ p.2 i j) ∧ ∀ j, ∑ i, p.2 i j = 1}
    let g : (I × J) ⊕ I → ((I → ℝ) × (I → J → ℝ)) → ℝ :=
      Sum.elim (fun ij p => p.2 ij.1 ij.2 - p.1 ij.1) (fun i p => p.1 i - 1)
    let μ : (I × J) ⊕ I → ℝ := Sum.elim (fun ij => w ij.1 ij.2) z
    let F := fun (p : (I → ℝ) × (I → J → ℝ)) => cost f c p.1 p.2
    open MathlibExt.Analysis.Convex.LagrangeDuality in
    have hd : (d : EReal) ≤ opt f c RelaxedFeasible := by
      have hlower : (d : EReal) ≤ dualFunction D F g μ := by
        refine le_iInf₂ fun ⟨y, x⟩ ⟨hy, hx, hsum⟩ => EReal.coe_le_coe_iff.mpr ?_
        have hv : ∑ j, v j ≤ ∑ j, ∑ i, (c i j + w i j) * x i j := sum_le_sum fun j _ => by
          rw [← mul_one (v j), ← hsum j, mul_sum]
          exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hvc i j]) (hx i j)
        have hwz : ∑ i, (∑ j, w i j) * y i ≤ ∑ i, (f i + z i) * y i :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwf i) (hy i)
        simp only [add_mul, sum_mul, sum_add_distrib] at hv hwz
        rw [sum_comm (f := fun j i => w i j * x i j)] at hv
        simp only [lagrangian, F, cost_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, μ, g,
          Sum.elim_inl, Sum.elim_inr, mul_sub, mul_one, sum_sub_distrib]
        linarith
      refine (hlower.trans (le_iSup₂_of_le μ (Sum.rec (fun ij => hw ij.1 ij.2) hz) le_rfl)).trans
        ((dualValue_le_primalValue D F g).trans (le_opt fun y x h => iInf₂_le (y, x) ?_))
      exact ⟨⟨h.opening_nonneg, h.assignment_nonneg, h.assignment_sum⟩, Sum.rec
        (fun ij => sub_nonpos.mpr (h.assignment_le_opening ij.1 ij.2))
        fun i => sub_nonpos.mpr (h.opening_le_one i)⟩
    have hn : (0 : EReal) ≤ opt f c IntegralFeasible := le_opt fun y x h => by
      rw [EReal.coe_nonneg, cost_apply]
      exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (hf i) (h.mixed.relaxed.opening_nonneg i))
        (sum_nonneg fun j _ => sum_nonneg fun i _ =>
          mul_nonneg (hc i j) (h.mixed.relaxed.assignment_nonneg i j))
    refine ⟨hd, fun y x h => ⟨opt_le h, sub_le_sub_left ?_ _⟩⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (opt_le h)) (EReal.bot_lt_zero.trans_le hn).ne']
    exact hd.trans relaxed_le_integral

end Domains.OperationsResearch.FacilityLocation

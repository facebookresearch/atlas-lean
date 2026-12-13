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
import Mathlib.Tactic.Ring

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

/-- For finite facilities and customers with fixed real costs `f` and `c`, if every point
satisfying `P` satisfies `Q`, then the optimum over `Q` is at most the optimum over `P`. -/
private theorem opt_anti [Fintype J] (f : I → ℝ) (c : I → J → ℝ)
    {P Q : (I → ℝ) → (I → J → ℝ) → Prop} (hPQ : ∀ y x, P y x → Q y x) :
    opt f c Q ≤ opt f c P := by
  rw [opt_eq_iInf f c Q, opt_eq_iInf f c P]
  exact iInf_mono fun y => biInf_mono (hPQ y)

/-- For finite facilities with decidable equality, let `(y, x)` be mixed feasible and let `a`
assign every customer `j` to a facility with `0 < x (a j) j`. Then the set `S` of facilities
with `y i = 1` contains every `a j`, and `y` is the indicator of `S`. -/
private theorem exists_open_finset [DecidableEq I] {y : I → ℝ} {x : I → J → ℝ}
    (h : MixedFeasible y x) {a : J → I} (ha : ∀ j, a j ∈ univ.filter fun i => 0 < x i j) :
    ∃ S : Finset I, (∀ j, a j ∈ S) ∧ ∀ i, y i = if i ∈ S then 1 else 0 := by
  refine ⟨univ.filter (fun i => y i = 1), fun j => mem_filter.mpr ⟨mem_univ _, ?_⟩, fun i => ?_⟩
  · exact (h.opening_binary (a j)).resolve_left fun h0 =>
      (mem_filter.mp (ha j)).2.not_ge (h0 ▸ h.relaxed.assignment_le_opening (a j) j)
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
  classical
  have opt_le (P : (I → ℝ) → (I → J → ℝ) → Prop) y x (h : P y x) :
      opt f c P ≤ (cost f c y x : EReal) := by
    rw [opt_eq_iInf]
    exact iInf_le_of_le y (iInf₂_le x h)
  have integral_of_assign (S : Finset I) (a : J → I) (ha : ∀ j, a j ∈ S) :
      IntegralFeasible (fun i => if i ∈ S then 1 else 0) (fun i j => if i = a j then 1 else 0) := by
    refine ⟨⟨⟨fun i => ?_, fun i j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_⟩,
      fun i => ?_⟩, fun i j => ?_⟩
    · by_cases hi : i ∈ S <;> simp [hi]
    · by_cases hi : i = a j <;> simp [hi]
    · simp
    · by_cases h : i = a j
      · subst i
        simp [ha]
      · by_cases hi : i ∈ S <;> simp [h, hi]
    · by_cases hi : i ∈ S <;> simp [hi]
    · by_cases hi : i ∈ S <;> simp [hi]
    · by_cases hi : i = a j <;> simp [hi]
  have supported (x : I → J → ℝ) (hsum : ∀ j, ∑ i, x i j = 1)
      (hx : ∀ i j, 0 ≤ x i j) (j : J) : (univ.filter fun i => 0 < x i j).Nonempty := by
    by_contra hn
    have hz (i : I) : x i j = 0 := by
      apply le_antisymm _ (hx i j)
      exact le_of_not_gt fun hi => hn ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    simpa [hz] using hsum j
  have hround (y : I → ℝ) (x : I → J → ℝ) (h : MixedFeasible y x) :
      ∃ xr, IntegralFeasible y xr ∧ cost f c y xr ≤ cost f c y x := by
    have hmin (j : J) := exists_min_image _ (fun i => c i j)
      (supported x h.relaxed.assignment_sum h.relaxed.assignment_nonneg j)
    choose a ha hca using hmin
    obtain ⟨S, haS, hy⟩ := exists_open_finset h ha
    let xr (i : I) (j : J) : ℝ := if i = a j then 1 else 0
    refine ⟨xr, (funext hy).symm ▸ integral_of_assign S a haS, ?_⟩
    simp only [cost_apply]
    apply add_le_add_right
    apply sum_le_sum
    intro j _
    have hassign : ∑ i, c i j * xr i j = c (a j) j := by simp [xr, mul_ite]
    rw [hassign, ← mul_one (c (a j) j), ← h.relaxed.assignment_sum j, mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : 0 < x i j
    · exact mul_le_mul_of_nonneg_right (hca j i (mem_filter.mpr ⟨mem_univ _, hi⟩)) hi.le
    · simp [le_antisymm (le_of_not_gt hi) (h.relaxed.assignment_nonneg i j)]
  have relaxed_le_integral : opt f c RelaxedFeasible ≤ opt f c IntegralFeasible :=
    opt_anti f c fun _ _ h => h.mixed.relaxed
  refine ⟨?_, ?_, hround, ?_, relaxed_le_integral, ?_⟩
  · intro y x
    constructor
    · intro h
      have hchoose (j : J) := supported x h.mixed.relaxed.assignment_sum
        h.mixed.relaxed.assignment_nonneg j
      choose a ha using hchoose
      obtain ⟨S, haS, hy⟩ := exists_open_finset h.mixed ha
      have ha1 (j : J) : x (a j) j = 1 := by
        rcases h.assignment_binary (a j) j with h0 | h1
        · exact False.elim (ne_of_gt (mem_filter.mp (ha j)).2 h0)
        · exact h1
      have hother (j : J) (i : I) (hi : i ≠ a j) : x i j = 0 := by
        rcases h.assignment_binary i j with h0 | h1
        · exact h0
        · have hbound : ∑ k ∈ ({i, a j} : Finset I), x k j ≤ ∑ k, x k j :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun k _ _ => h.mixed.relaxed.assignment_nonneg k j)
          rw [sum_insert (by simpa using hi), sum_singleton, h1, ha1,
            h.mixed.relaxed.assignment_sum j] at hbound
          linarith
      have hx (i : I) (j : J) : x i j = if i = a j then 1 else 0 := by
        by_cases hi : i = a j
        · simpa [hi] using ha1 j
        · simpa [hi] using hother j i hi
      refine ⟨S, a, haS, hy, hx, ?_⟩
      simp only [cost_apply, hy, hx, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    · rintro ⟨S, a, ha, hy, hx, _⟩
      convert integral_of_assign S a ha using 1
      · exact funext hy
      · exact funext fun i => funext (hx i)
  · intro hI
    let _ := hI
    rw [opt_eq_iInf]
    refine eq_top_iff.mpr (le_iInf fun y => le_iInf fun x => le_iInf fun h => ?_)
    obtain ⟨j⟩ := ‹Nonempty J›
    simpa using h.mixed.relaxed.assignment_sum j
  · apply le_antisymm
    · exact opt_anti f c fun _ _ h => h.mixed
    · rw [opt_eq_iInf f c MixedFeasible]
      refine le_iInf fun y => le_iInf fun x => le_iInf fun h => ?_
      obtain ⟨xr, hr, hcost⟩ := hround y x h
      exact (opt_le IntegralFeasible y xr hr).trans (EReal.coe_le_coe_iff.mpr hcost)
  · intro v w z hw hz hvc hwf d
    let D : Set ((I → ℝ) × (I → J → ℝ)) :=
      {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ i j, 0 ≤ p.2 i j) ∧ ∀ j, ∑ i, p.2 i j = 1}
    let g : (I × J) ⊕ I → ((I → ℝ) × (I → J → ℝ)) → ℝ :=
      Sum.elim (fun ij p => p.2 ij.1 ij.2 - p.1 ij.1) (fun i p => p.1 i - 1)
    let μ : (I × J) ⊕ I → ℝ := Sum.elim (fun ij => w ij.1 ij.2) z
    let F := fun (p : (I → ℝ) × (I → J → ℝ)) => cost f c p.1 p.2
    open MathlibExt.Analysis.Convex.LagrangeDuality in
    have hd : (d : EReal) ≤ opt f c RelaxedFeasible := by
      have hμ : 0 ≤ μ := fun s => Sum.recOn s (fun ij => hw ij.1 ij.2) hz
      have hlag (y : I → ℝ) (x : I → J → ℝ) :
          lagrangian F g (y, x) μ =
            (∑ i, (f i + z i - ∑ j, w i j) * y i) +
              (∑ j, ∑ i, (c i j + w i j) * x i j) - ∑ i, z i := by
        have hyw : (∑ i, ∑ j, w i j * y i) = ∑ i, (∑ j, w i j) * y i :=
          sum_congr rfl fun i _ => (sum_mul _ _ _).symm
        have hxw : (∑ i, ∑ j, w i j * x i j) = ∑ j, ∑ i, w i j * x i j := sum_comm
        simp only [lagrangian, F, cost_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, μ, g,
          Sum.elim_inl, Sum.elim_inr, mul_sub, mul_one, sub_mul, add_mul, sum_sub_distrib,
          sum_add_distrib]
        rw [hyw, hxw]
        ring
      have hlower : (d : EReal) ≤ dualFunction D F g μ := by
        refine le_iInf₂ fun p hp => EReal.coe_le_coe_iff.mpr ?_
        obtain ⟨y, x⟩ := p
        rcases hp with ⟨hy, hx, hsum⟩
        rw [hlag]
        have ha : 0 ≤ ∑ i, (f i + z i - ∑ j, w i j) * y i :=
          sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hwf i)) (hy i)
        have hb : ∑ j, v j ≤ ∑ j, ∑ i, (c i j + w i j) * x i j := by
          apply sum_le_sum
          intro j _
          rw [← mul_one (v j), ← hsum j, mul_sum]
          exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hvc i j]) (hx i j)
        dsimp [d]
        linarith
      have hval : primalValue D F g ≤ opt f c RelaxedFeasible := by
        rw [opt_eq_iInf]
        refine le_iInf fun y => le_iInf fun x => le_iInf fun h => iInf₂_le (y, x) ?_
        refine ⟨⟨h.opening_nonneg, h.assignment_nonneg, h.assignment_sum⟩, fun s => ?_⟩
        rcases s with ij | i
        · exact sub_nonpos.mpr (h.assignment_le_opening ij.1 ij.2)
        · exact sub_nonpos.mpr (h.opening_le_one i)
      exact (hlower.trans (le_iSup₂_of_le μ hμ le_rfl)).trans
        ((dualValue_le_primalValue D F g).trans hval)
    refine ⟨hd, fun y x h => ⟨opt_le IntegralFeasible y x h, ?_⟩⟩
    have htop : opt f c IntegralFeasible ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (opt_le IntegralFeasible y x h)
    have hn : (0 : EReal) ≤ opt f c IntegralFeasible := by
      rw [opt_eq_iInf]
      refine le_iInf fun y => le_iInf fun x => le_iInf fun h => ?_
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff, cost_apply]
      exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (hf i) (h.mixed.relaxed.opening_nonneg i))
        (sum_nonneg fun j _ => sum_nonneg fun i _ =>
          mul_nonneg (hc i j) (h.mixed.relaxed.assignment_nonneg i j))
    have hbot : opt f c IntegralFeasible ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hn
    have hdi : (d : EReal) ≤ opt f c IntegralFeasible := hd.trans relaxed_le_integral
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hdi
    exact sub_le_sub_left hdi _

end Domains.OperationsResearch.FacilityLocation

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathlibExt.Analysis.Convex.VertexImprovement
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Constrained Markov decision processes: optimal policies randomize little

For a finite discounted MDP with nonnegative initial weights, a reward and finitely many cost
constraints, if some stationary randomized policy satisfies the constraints, then an optimal one
exists that randomizes at most once per constraint that it meets with equality: the numbers of
actions it plays with positive probability, minus one, sum over the states to at most the
dimension of the span of the costs of these constraints, so at most their number.

## Main statements

* `exists_optimal_policy_sum_card_support_le`

## Implementation notes

The occupancy tables of the policies, divided by `1 - γ`, are the nonnegative solutions of the
discounted flow equations (`dualFeasible_occupancy_div`, `occupancy_div_eq_of_factor`). With one
slack per constraint they form a standard-form polyhedron `{x ≥ 0, L x = (w, b)}` on which the
reward is bounded, since the total mass is fixed (`DualFeasible.total_mass`). Its extreme points
are finitely many and dominate every feasible point (`finite_basic`,
`exists_extremePoint_improvement_subset_support`), so one of them, `y`, is optimal. The columns of
the support of `y` are linearly independent (`isBasicPt_iff_mem_extremePoints`) and vanish at the
flow equations of the states that `y` does not reach. A constraint is met with equality exactly
when its slack vanishes, and the slacks of the other constraints are free; so a vector on the
support of the table of `y` is determined by its images under the flow equations of the reached
states and under the costs met with equality, and the support of the table has at most as many
points as there are reached states, plus the dimension of the span of these costs. Normalizing the
rows of `y` gives the policy.

## References

* K. W. Ross, *Randomized and Past-Dependent Policies for Markov Decision Processes with Multiple
  Constraints*, Operations Research 37(3), 474–477, 1989 (not read; unverified).
* E. Altman, *Constrained Markov Decision Processes*, Chapman & Hall/CRC, 1999 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Matrix DiscountedLP MathlibExt.Analysis.Convex.LPBasic

variable {S A : Type*} [Fintype S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

-- The matrix of the discounted flow equations.
private def flowMat [DecidableEq S] (M : MDP S A ℝ) (γ : ℝ) : Matrix S (S × A) ℝ :=
  Matrix.of fun t p ↦ (if p.1 = t then 1 else 0) - γ * M.prob p.1 p.2 t

private theorem flowMat_mulVec [DecidableEq S] (d : S × A → ℝ) (t : S) :
    (flowMat M γ *ᵥ d) t = (∑ a, d (t, a)) - γ * ∑ p, M.prob p.1 p.2 t * d p := by
  simp only [flowMat, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, sum_sub_distrib,
    ite_mul, one_mul, zero_mul, mul_assoc, ← mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp

-- At a state that a feasible table does not reach, the columns of its support vanish.
private theorem flowMat_eq_zero [DecidableEq S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) {w : S → ℝ}
    (hw : ∀ s, 0 ≤ w s) {d : S × A → ℝ} (hd : DualFeasible M γ w d) {t : S}
    (ht : ∑ a, d (t, a) = 0) {p : S × A} (hp : d p ≠ 0) : flowMat M γ t p = 0 := by
  have hpos : 0 < d p := lt_of_le_of_ne (hd.1 p) (Ne.symm hp)
  have hne : p.1 ≠ t := by
    rintro rfl
    have := single_le_sum (f := fun a ↦ d (p.1, a)) (fun a _ ↦ hd.1 _) (mem_univ p.2)
    simp only [Prod.mk.eta] at this
    linarith
  have hflow := hd.2 t
  rw [ht] at hflow
  have hnn : ∀ q ∈ (univ : Finset (S × A)), 0 ≤ γ * (M.prob q.1 q.2 t * d q) := fun q _ ↦
    mul_nonneg hγ0 (mul_nonneg (hM.1 _ _ _) (hd.1 q))
  have hzero : ∑ q, γ * (M.prob q.1 q.2 t * d q) = 0 := by
    rw [← mul_sum]
    linarith [hw t, sum_nonneg hnn, mul_sum (univ : Finset (S × A))
      (fun q ↦ M.prob q.1 q.2 t * d q) γ]
  have hp0 := (sum_eq_zero_iff_of_nonneg hnn).1 hzero p (mem_univ p)
  have : γ * M.prob p.1 p.2 t = 0 := by
    rcases mul_eq_zero.1 (show γ * M.prob p.1 p.2 t * d p = 0 by rw [mul_assoc]; exact hp0)
      with h | h
    · exact h
    · exact absurd h hp
  simp [flowMat, hne, this]

-- The support of the table of a basic feasible point has at most as many points as there are
-- reached states, plus the dimension of the span of the costs whose slacks vanish.
private theorem card_support_le [DecidableEq S] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (c : κ → S → A → ℝ)
    {y : (S × A) ⊕ κ → ℝ} (hd : DualFeasible M γ w fun p ↦ y (Sum.inl p))
    (hy : IsBasicPt (Matrix.fromBlocks (flowMat M γ) (0 : Matrix S κ ℝ)
      (Matrix.of fun k p ↦ c k p.1 p.2) (1 : Matrix κ κ ℝ)).mulVecLin y) :
    (univ.filter fun p : S × A ↦ y (Sum.inl p) ≠ 0).card ≤
      (univ.filter fun t : S ↦ 0 < ∑ a, y (Sum.inl (t, a))).card +
        Module.finrank ℝ (Submodule.span ℝ (c '' {k | y (Sum.inr k) = 0})) := by
  classical
  let T := {p : S × A // y (Sum.inl p) ≠ 0}
  let R := {t : S // 0 < ∑ a, y (Sum.inl (t, a))}
  let W := Submodule.span ℝ (c '' {k | y (Sum.inr k) = 0})
  -- The pairing of a table with the costs of `W`.
  let ψ : (S × A → ℝ) →ₗ[ℝ] Module.Dual ℝ W := LinearMap.lcomp ℝ ℝ W.subtype ∘ₗ
    LinearMap.mk₂ ℝ (fun (u : S × A → ℝ) (f : S → A → ℝ) ↦ ∑ p, f p.1 p.2 * u p)
      (fun _ _ _ ↦ by simp [mul_add, sum_add_distrib])
      (fun _ _ _ ↦ by simp [mul_sum, mul_left_comm])
      (fun _ _ _ ↦ by simp [add_mul, sum_add_distrib])
      (fun _ _ _ ↦ by simp [mul_sum, mul_assoc])
  let E := Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : T → S × A)
  let Φ : (T → ℝ) →ₗ[ℝ] (R → ℝ) × Module.Dual ℝ W :=
    LinearMap.prod (LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ (flowMat M γ).mulVecLin ∘ₗ E) (ψ ∘ₗ E)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    set u := Function.extend (Subtype.val : T → S × A) e 0 with hu
    have hu0 : ∀ p, y (Sum.inl p) = 0 → u p = 0 := fun p hp ↦ by
      rw [hu, Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ q.2 (hq ▸ hp)]
      rfl
    have hF : flowMat M γ *ᵥ u = 0 := by
      funext t
      by_cases ht : 0 < ∑ a, y (Sum.inl (t, a))
      · exact congrFun (congrArg Prod.fst he) ⟨t, ht⟩
      · have hsum : ∑ a, y (Sum.inl (t, a)) = 0 :=
          le_antisymm (not_lt.1 ht) (sum_nonneg fun a _ ↦ hd.1 _)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine sum_eq_zero fun p _ ↦ ?_
        by_cases hp : y (Sum.inl p) = 0
        · rw [hu0 _ hp, mul_zero]
        · rw [flowMat_eq_zero hM hγ0 hw hd hsum hp, zero_mul]
    have hC : ∀ k, y (Sum.inr k) = 0 → ∑ p, c k p.1 p.2 * u p = 0 := fun k hk ↦
      LinearMap.congr_fun (congrArg Prod.snd he) ⟨c k, Submodule.subset_span ⟨k, hk, rfl⟩⟩
    have hx := hy (Sum.elim u fun k ↦ -∑ p, c k p.1 p.2 * u p) (by
      change Matrix.fromBlocks _ _ _ _ *ᵥ _ = 0
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hF, zero_mulVec, add_zero,
        one_mulVec]
      funext j
      rcases j with t | k
      · rfl
      · simp [Matrix.mulVec, dotProduct]) (by
      rintro (p | k) h
      · exact hu0 p h
      · simp [hC k h])
    funext i
    have := congrFun hx (Sum.inl i.1)
    rwa [Sum.elim_inl, hu, Subtype.val_injective.extend_apply] at this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Subspace.dual_finrank_eq] at hle
  have h1 : (univ.filter fun p : S × A ↦ y (Sum.inl p) ≠ 0).card = Fintype.card T :=
    (Fintype.card_subtype _).symm
  have h2 : Fintype.card R = (univ.filter fun t : S ↦ 0 < ∑ a, y (Sum.inl (t, a))).card :=
    Fintype.card_subtype _
  change _ ≤ _ + Module.finrank ℝ W
  omega

/-- **A finite discounted constrained Markov decision process with nonnegative initial weights and a
feasible stationary policy has an optimal feasible stationary policy that randomizes at most once
per binding constraint.** Let a Markov decision process have finitely many states, a finite set of
actions, real rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$, nonnegative and with
sum $1$ over $s'$, and let $0 \le \gamma < 1$. For a stationary randomized policy $\pi$, which gives
each state $s$ a probability vector $\pi(\cdot \mid s)$ on the actions, and a function $f(s, a)$,
let $V^\pi_f$ be the discounted value of $\pi$ for the reward $f$, the unique solution of
$V^\pi_f(s) = \sum_a \pi(a \mid s) \bigl(f(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\,
V^\pi_f(s')\bigr)$, and let $J_f(\pi) = \sum_s w(s) V^\pi_f(s)$ for given weights $w(s) \ge 0$. Let
$c_k$, for $k$ in a finite set $K$, be cost functions with budgets $b_k$, and call $\pi$ feasible
when $J_{c_k}(\pi) \le b_k$ for every $k$. If some policy is feasible, then there is a feasible
policy $\pi^\circ$ with $J_r(\pi) \le J_r(\pi^\circ)$ for every feasible policy $\pi$, and $$\sum_s
\bigl(|\{a : \pi^\circ(a \mid s) > 0\}| - 1\bigr) \le \dim \operatorname{span} \{c_k : k \in B\} \le
|B|, \qquad B = \{k \in K : J_{c_k}(\pi^\circ) = b_k\},$$ where the span is taken in the space of
real functions of $(s, a)$; in particular the sum is at most $|K|$. So a constraint that $\pi^\circ$
does not meet with equality, or whose cost is a linear combination of the costs of other constraints
met with equality, costs no randomization: with one constraint, $\pi^\circ$ is deterministic except
at one state at most, where it chooses between two actions, and if no constraint is met with
equality, $\pi^\circ$ is deterministic.

Source: for the average reward, that a problem with $K$ constraints has an optimal stationary policy
which randomizes in at most $K$ states is known: K. W. Ross, *Randomized and Past-Dependent Policies
for Markov Decision Processes with Multiple Constraints*, Operations Research 37(3), 474–477, 1989
(not read; unverified). For the discounted criterion, the existence of an optimal stationary policy
that randomizes in at most $K$ states is also classical, through the basic solutions of the linear
program over occupancy measures: E. Altman, *Constrained Markov Decision Processes*, Chapman &
Hall/CRC, 1999 (not read; unverified). Derived here: the count by the constraints met with equality
and by the dimension of the span of their costs, and the proof. -/
theorem exists_optimal_policy_sum_card_support_le {κ : Type*} [Fintype κ] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (c : κ → S → A → ℝ)
    (b : κ → ℝ) {π₀ : S → A → ℝ} (hπ₀ : IsRowStochastic π₀)
    (hfeas : ∀ k, ∑ s, w s * stochPolicyValue { M with reward := c k } γ hM hγ0 hγ1 π₀ hπ₀ s ≤
      b k) :
    ∃ (π : S → A → ℝ) (hπ : IsRowStochastic π),
      (∀ k, ∑ s, w s * stochPolicyValue { M with reward := c k } γ hM hγ0 hγ1 π hπ s ≤ b k) ∧
      (∀ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
        (∀ k, ∑ s, w s * stochPolicyValue { M with reward := c k } γ hM hγ0 hγ1 π' hπ' s ≤
          b k) →
        ∑ s, w s * stochPolicyValue M γ hM hγ0 hγ1 π' hπ' s ≤
          ∑ s, w s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s) ∧
      let B := univ.filter fun k ↦
        ∑ s, w s * stochPolicyValue { M with reward := c k } γ hM hγ0 hγ1 π hπ s = b k
      ∑ s, ((univ.filter fun a ↦ 0 < π s a).card - 1) ≤
          Module.finrank ℝ (Submodule.span ℝ (c '' (B : Set κ))) ∧
        Module.finrank ℝ (Submodule.span ℝ (c '' (B : Set κ))) ≤ B.card := by
  classical
  -- The linear program over occupancy tables and slacks.
  let C : Matrix κ (S × A) ℝ := Matrix.of fun k p ↦ c k p.1 p.2
  let L := (Matrix.fromBlocks (flowMat M γ) (0 : Matrix S κ ℝ) C (1 : Matrix κ κ ℝ)).mulVecLin
  let rhs : S ⊕ κ → ℝ := Sum.elim w b
  let φ : ((S × A) ⊕ κ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ p : S × A, x (Sum.inl p) * M.reward p.1 p.2
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc] }
  have hφ : ∀ x, φ x = ∑ p : S × A, x (Sum.inl p) * M.reward p.1 p.2 := fun x ↦ rfl
  have hLx : ∀ x,
      L x = Sum.elim (flowMat M γ *ᵥ (x ∘ Sum.inl)) (C *ᵥ (x ∘ Sum.inl) + x ∘ Sum.inr) :=
    fun x ↦ by
      change Matrix.fromBlocks (flowMat M γ) (0 : Matrix S κ ℝ) C (1 : Matrix κ κ ℝ) *ᵥ x = _
      rw [fromBlocks_mulVec, zero_mulVec, add_zero, one_mulVec]
  have hCv : ∀ (v : S × A → ℝ) k, (C *ᵥ v) k = ∑ p, v p * c k p.1 p.2 := fun v k ↦ by
    simp only [C, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]
  -- The feasible points are the feasible tables with their slacks.
  have hfeasF : ∀ x : (S × A) ⊕ κ → ℝ, 0 ≤ x → L x = rhs →
      DualFeasible M γ w (fun p ↦ x (Sum.inl p)) ∧
        ∀ k, ∑ p, x (Sum.inl p) * c k p.1 p.2 + x (Sum.inr k) = b k := by
    intro x h0 hx
    refine ⟨⟨fun p ↦ h0 _, fun t ↦ ?_⟩, fun k ↦ ?_⟩
    · have := congrFun hx (Sum.inl t)
      rw [hLx, Sum.elim_inl, flowMat_mulVec] at this
      exact this
    · have := congrFun hx (Sum.inr k)
      rw [hLx, Sum.elim_inr, Pi.add_apply, hCv] at this
      exact this
  have hFmem : ∀ x : (S × A) ⊕ κ → ℝ, DualFeasible M γ w (fun p ↦ x (Sum.inl p)) →
      (∀ k, ∑ p, x (Sum.inl p) * c k p.1 p.2 + x (Sum.inr k) = b k) → L x = rhs := by
    intro x hd hc
    funext j
    rcases j with t | k
    · rw [hLx, Sum.elim_inl, flowMat_mulVec]
      exact hd.2 t
    · rw [hLx, Sum.elim_inr, Pi.add_apply, hCv]
      exact hc k
  -- Every feasible policy gives a feasible point with the same reward.
  have hpt : ∀ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
      (∀ k, ∑ s, w s * stochPolicyValue { M with reward := c k } γ hM hγ0 hγ1 π' hπ' s ≤ b k) →
      ∃ x, (0 ≤ x ∧ L x = rhs) ∧ φ x = ∑ s, w s * stochPolicyValue M γ hM hγ0 hγ1 π' hπ' s := by
    intro π' hπ' h
    have hd := dualFeasible_occupancy_div hM hγ0 hγ1 hπ' hw
    let x : (S × A) ⊕ κ → ℝ := Sum.elim (fun p ↦ occupancy M γ hM hγ0 hγ1 π' hπ' w p / (1 - γ))
      fun k ↦ b k - ∑ s, w s * stochPolicyValue { M with reward := c k } γ hM hγ0 hγ1 π' hπ' s
    refine ⟨x, ⟨fun i ↦ ?_, hFmem x hd fun k ↦ ?_⟩, ?_⟩
    · rcases i with p | k
      · exact hd.1 p
      · exact sub_nonneg.2 (h k)
    · simp only [x, Sum.elim_inl, Sum.elim_inr]
      rw [pair_occupancy hM hγ0 hγ1 hπ' w (c k)]
      ring
    · rw [hφ]
      exact pair_occupancy hM hγ0 hγ1 hπ' w M.reward
  -- The reward is bounded on the feasible set, since the total mass is fixed.
  have hbdd : BddAbove (φ '' {x | 0 ≤ x ∧ L x = rhs}) := by
    refine ⟨(∑ q : S × A, |M.reward q.1 q.2|) * ((∑ s, w s) / (1 - γ)), ?_⟩
    rintro _ ⟨x, ⟨h0, hx⟩, rfl⟩
    have hd := (hfeasF x h0 hx).1
    rw [hφ, ← hd.total_mass hM hγ1, mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (single_le_sum
      (f := fun q : S × A ↦ |M.reward q.1 q.2|) (fun q _ ↦ abs_nonneg _) (mem_univ p))) (h0 _)
  -- An optimal extreme point.
  have hEfin : (Set.extremePoints ℝ {x | 0 ≤ x ∧ L x = rhs}).Finite :=
    (finite_basic L rhs).subset fun z hz ↦
      ⟨hz.1.1, hz.1.2, (isBasicPt_iff_mem_extremePoints L rhs hz.1.1 hz.1.2).2 hz⟩
  obtain ⟨x₀, ⟨hx₀0, hx₀⟩, -⟩ := hpt π₀ hπ₀ hfeas
  obtain ⟨y₀, hy₀, -⟩ := exists_extremePoint_improvement_subset_support L φ rhs hx₀0 hx₀ hbdd
  obtain ⟨y, hyE, hymax⟩ := Set.exists_max_image _ φ hEfin ⟨y₀, hy₀⟩
  have hyopt : ∀ x, 0 ≤ x → L x = rhs → φ x ≤ φ y := fun x h0 hx ↦ by
    obtain ⟨y', hy'E, hle, -⟩ := exists_extremePoint_improvement_subset_support L φ rhs h0 hx hbdd
    exact hle.trans (hymax y' hy'E)
  obtain ⟨hy0, hyL⟩ := hyE.1
  obtain ⟨hd, hcost⟩ := hfeasF y hy0 hyL
  have hbasic := (isBasicPt_iff_mem_extremePoints L rhs hy0 hyL).2 hyE
  -- The policy: the rows of `y`, normalized where they are not zero.
  have hσ : ∀ s, ∃ a, π₀ s a ≠ 0 := fun s ↦ by
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hπ₀.2 s]; exact one_ne_zero)
    exact ⟨a, ha⟩
  choose σ _ using hσ
  let π : S → A → ℝ := fun s a ↦ if 0 < ∑ a', y (Sum.inl (s, a'))
    then y (Sum.inl (s, a)) / ∑ a', y (Sum.inl (s, a')) else if a = σ s then 1 else 0
  have hrow0 : ∀ s, ¬ 0 < ∑ a', y (Sum.inl (s, a')) → ∀ a, y (Sum.inl (s, a)) = 0 :=
    fun s hs a ↦ (sum_eq_zero_iff_of_nonneg fun a _ ↦ hd.1 _).1
      (le_antisymm (not_lt.1 hs) (sum_nonneg fun a _ ↦ hd.1 _)) a (mem_univ a)
  have hπ : IsRowStochastic π := by
    refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
    · by_cases hs : 0 < ∑ a', y (Sum.inl (s, a'))
      · simp only [π, hs, ↓reduceIte]
        exact div_nonneg (hd.1 _) hs.le
      · simp only [π, hs, ↓reduceIte]
        split_ifs <;> norm_num
    · by_cases hs : 0 < ∑ a', y (Sum.inl (s, a'))
      · simp only [π, hs, ↓reduceIte]
        simp only [div_eq_mul_inv, ← sum_mul]
        exact mul_inv_cancel₀ hs.ne'
      · simp [π, hs]
  have hocc : ∀ p, occupancy M γ hM hγ0 hγ1 π hπ w p / (1 - γ) = y (Sum.inl p) :=
    occupancy_div_eq_of_factor hM hγ0 hγ1 hπ hd (fun s ↦ ∑ a', y (Sum.inl (s, a'))) fun s a ↦ by
      by_cases hs : 0 < ∑ a', y (Sum.inl (s, a'))
      · simp only [π, hs, ↓reduceIte]
        field_simp
      · rw [hrow0 s hs a]
        simp only [π, hs, ↓reduceIte]
        rw [sum_eq_zero fun a' _ ↦ hrow0 s hs a', zero_mul]
  have hJ : ∀ f : S → A → ℝ,
      ∑ s, w s * stochPolicyValue { M with reward := f } γ hM hγ0 hγ1 π hπ s =
        ∑ p, y (Sum.inl p) * f p.1 p.2 := fun f ↦ by
    rw [← pair_occupancy hM hγ0 hγ1 hπ w f]
    simp only [hocc]
  refine ⟨π, hπ, fun k ↦ ?_, fun π' hπ' h ↦ ?_, ?_⟩
  · rw [hJ]
    have h0 : 0 ≤ y (Sum.inr k) := hy0 (Sum.inr k)
    linarith [hcost k]
  · obtain ⟨x, ⟨h0, hx⟩, hφx⟩ := hpt π' hπ' h
    rw [← hφx]
    exact (hyopt x h0 hx).trans_eq ((hφ y).trans (hJ M.reward).symm)
  -- The count.
  intro B
  have hBy : (B : Set κ) = {k | y (Sum.inr k) = 0} := by
    ext k
    simp only [B, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hJ]
    constructor <;> intro h <;> linarith [hcost k]
  have hcard := card_support_le hM hγ0 hw c hd hbasic
  rw [← hBy] at hcard
  refine ⟨?_, ?_⟩; swap
  · rw [← coe_image]
    exact (finrank_span_finset_le_card _).trans card_image_le
  set R := univ.filter fun t : S ↦ 0 < ∑ a, y (Sum.inl (t, a))
  set U := univ.filter fun t : S ↦ ¬ 0 < ∑ a, y (Sum.inl (t, a))
  set N := univ.filter fun p : S × A ↦ y (Sum.inl p) ≠ 0
  have hRU : R.card + U.card = Fintype.card S := card_filter_add_card_filter_not _
  have hone : ∀ s ∈ (univ : Finset S), 1 ≤ (univ.filter fun a ↦ 0 < π s a).card := fun s _ ↦ by
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hπ.2 s]; exact one_ne_zero)
    exact card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ a, lt_of_le_of_ne (hπ.1 s a) (Ne.symm ha)⟩⟩
  have hsum : ∑ s, (univ.filter fun a ↦ 0 < π s a).card =
      (univ.filter fun p : S × A ↦ 0 < π p.1 p.2).card := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type]
  -- A pair played with positive probability is in the support of `y`, or is the action chosen at
  -- a state that `y` does not reach.
  have hsub : (univ.filter fun p : S × A ↦ 0 < π p.1 p.2) ⊆ N ∪ U.image fun s ↦ (s, σ s) := by
    intro p hp
    have hp' := (mem_filter.1 hp).2
    by_cases hs : 0 < ∑ a, y (Sum.inl (p.1, a))
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ p, fun h0 ↦ ?_⟩)
      simp only [π, hs, ↓reduceIte, Prod.mk.eta, h0, zero_div, lt_irrefl] at hp'
    · refine mem_union_right _ (mem_image.2 ⟨p.1, mem_filter.2 ⟨mem_univ _, hs⟩, ?_⟩)
      simp only [π, hs, ↓reduceIte] at hp'
      split_ifs at hp' with ha
      · exact Prod.ext rfl ha.symm
      · exact absurd hp' (lt_irrefl 0)
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [sum_tsub_distrib _ hone, sum_const, card_univ, smul_eq_mul, mul_one, hsum]
  omega

end Cslib.Algorithms.Lean.MarkovDecision

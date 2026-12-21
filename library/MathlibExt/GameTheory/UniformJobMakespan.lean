/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.BallsIntoBins
public import MathlibExt.GameTheory.MixedNashSupport
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Independent uniform unit jobs on identical machines

The cost of a job is the load it experiences; the cost of the allocation is the largest load.
The independent uniform profile makes every placement equally likely. We use the existing
balls-into-bins upper tail and count assignments with no heavily loaded machine for the lower
bound on the expectation.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.14, p. 169 (problem statement). The game and expectation results with the stated constants are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.UniformJobMakespan

open Finset Real Filter Convexity MixedNashExistence
open MathlibExt.Probability.Combinatorics.BallsIntoBins
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

private abbrev Alloc (n : ℕ) := Fin n → Fin n

/-- **Equally likely machines for one job.**
For a positive integer $n$, this distribution assigns probability $1/n$ to each of the $n$
labelled machines.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.14, p. 169 (uniform machine choices). The mixed equilibrium result for this simplex representation is proved here. -/
noncomputable def machineMix (n : ℕ) [NeZero n] : StdSimplex ℝ (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => (n : ℝ)⁻¹
  nonneg := by intro a; change 0 ≤ (n : ℝ)⁻¹; positivity
  total := by rw [Finsupp.sum_fintype] <;> simp [Finsupp.equivFunOnFinite]

private theorem weight (n : ℕ) [NeZero n] (a : Fin n) : (machineMix n).weights a = (n : ℝ)⁻¹ := rfl

-- Renaming machine labels leaves the player's realized cost unchanged. The permutation
-- swaps the pure deviating action too, so the expected pure deviation payoffs all agree.
private theorem indifference {n : ℕ} [NeZero n] (i a b : Fin n) :
    let u := fun (i : Fin n) (s : Alloc n) => -LoadBalancing.load (fun _ => 1) s (s i)
    pureExpectedPayoff u (fun _ => machineMix n) i a =
      pureExpectedPayoff u (fun _ => machineMix n) i b := by
  let e := Equiv.swap a b
  let rename : Alloc n ≃ Alloc n := Equiv.arrowCongr (Equiv.refl _) e
  apply Fintype.sum_equiv rename
  intro s
  have hlabel (j : Fin n) : rename s j = e (s j) := rfl
  have same : LoadBalancing.load (fun _ => 1) (rename s) ((rename s) i) =
      LoadBalancing.load (fun _ => 1) s (s i) := by simp [LoadBalancing.load, hlabel]
  dsimp only; rw [same]; congr 2; funext j
  by_cases eq : j = i
  · subst j; simp only [Function.update_self, StdSimplex.weights_single, hlabel]
    have h : e (s i) = b ↔ s i = a := by rw [← show e a = b by simp [e], e.injective.eq_iff]
    have rev : b = e (s i) ↔ a = s i := eq_comm.trans (h.trans eq_comm)
    simp only [Finsupp.single_apply, rev]
  · simp [Function.update_of_ne eq, weight]

/-- **Uniform independent play is a totally mixed equilibrium and the optimum is one.**
For $n\ge1$ labelled unit jobs, each player selects one of $n$ identical machines and pays the
number of jobs on its chosen machine. Independent uniform choices form a mixed Nash equilibrium:
no unilateral change to any distribution improves expected cost, and every machine has positive
probability. Among all pure allocations the least possible maximum load is one.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.14, p. 169 (equilibrium question and the optimum-one observation). The simplex formulation against arbitrary mixed deviations and the attained optimum are proved here. -/
theorem uniform_nash_and_optimum (n : ℕ) [NeZero n] :
    IsMixedNash (fun i (s : Fin n → Fin n) => -LoadBalancing.load (fun _ => 1) s (s i))
        (fun _ => machineMix n) ∧ (∀ j, 0 < (machineMix n).weights j) ∧
      IsLeast (Set.range (fun s : Fin n → Fin n => LoadBalancing.makespan (fun _ => 1) s)) 1 := by
  refine ⟨(isMixedNash_iff_support ..).mpr (fun i a _ b => (indifference i b a).le),
    fun j => by rw [weight]; exact inv_pos.mpr (by exact_mod_cast NeZero.pos n), ⟨id, ?_⟩, ?_⟩
  · apply sup'_eq_of_forall; intro j _
    change ∑ _j ∈ univ.filter (fun x : Fin n => x = j), (1 : ℝ) = 1
    rw [show univ.filter (fun x : Fin n => x = j) = {j} by ext; simp, sum_singleton]
  · rintro _ ⟨s, rfl⟩; exact LoadBalancing.weight_le_makespan (fun _ => zero_le_one) s (0 : Fin n)

/-- **Expected maximum load under independent uniform allocation.**
For $n$ unit jobs and $n$ identical machines, average the maximum machine load over all $n^n$
assignments of the labelled jobs. Independent uniform choices give this law when $n>0$;
for $n=0$ the sole assignment has maximum load zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.14, p. 169 (expected makespan of the uniform profile). The finite-average formulation, including the empty convention, and the bounds below are proved here. -/
noncomputable def expectedMaximum (n : ℕ) : ℝ := (∑ f : Fin n → Fin n, (maxLoad f : ℝ)) / n ^ n

private lemma placements (n : ℕ) : Fintype.card (Alloc n) = n ^ n := by simp [Alloc]

/-- **Independent mixed play averages the realized makespan, not the machine loads.**
With $n>0$ labelled unit jobs on $n$ identical machines, the expectation of the realized
makespan, computed with the product of the jobs' uniform strategy weights, equals the
arithmetic mean of maximum loads over all labelled placements.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.14, p. 169 (expected makespan under random machine choices). The equivalence of the explicit product of mixed-strategy weights with the finite occupancy average is proved here. -/
theorem product_makespan (n : ℕ) [NeZero n] :
    (∑ s : Fin n → Fin n, (∏ i, (machineMix n).weights (s i)) *
      LoadBalancing.makespan (fun _ => 1) s) = expectedMaximum n := by
  simp only [weight, prod_const, card_univ, Fintype.card_fin, ← natCast_maxLoad_eq, ← mul_sum]
  rw [expectedMaximum, inv_pow, div_eq_mul_inv, mul_comm]

private lemma upper {n : ℕ} (hn : 3 ≤ n) : expectedMaximum n ≤ 3 * log n / log (log n) + 1 := by
  let T := 3 * log n / log (log n)
  let B := univ.filter (fun f : Alloc n => T < maxLoad f)
  have h := measureReal_lt_maxLoad_le_inv hn
  have heq : {f : Alloc n | T < maxLoad f} = (B : Set _) := by ext; simp [B]
  change (uniformOn (Set.univ : Set (Alloc n))).real {f | T < maxLoad f} ≤ _ at h
  rw [heq, measureReal_def, ← coe_univ, uniformOn_apply_finset, univ_inter, ENNReal.toReal_div] at h
  simp only [ENNReal.toReal_natCast, card_univ, placements, Nat.cast_pow,
    ENNReal.toReal_pow] at h
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have expLt := Real.exp_one_lt_three
  have lg : 1 < log n := by
    rw [← log_exp 1]; exact log_lt_log (exp_pos _) (expLt.trans_le (by exact_mod_cast hn))
  have tpos : 0 ≤ T := div_nonneg (by linarith : 0 ≤ 3 * log n) (log_pos lg).le
  have bound (f : Alloc n) : (maxLoad f : ℝ) ≤ T + (if f ∈ B then (n : ℝ) else 0) := by
    by_cases hit : f ∈ B
    · rw [ite_eq_left hit]; have hh : maxLoad f ≤ n := by
        apply Finset.sup_le; intro j _
        simpa [load] using card_le_univ (univ.filter fun i => f i = j)
      have : (maxLoad f : ℝ) ≤ n := by exact_mod_cast hh
      linarith
    · rw [ite_eq_right hit, add_zero]
      exact le_of_not_gt (fun hh => hit (mem_filter.mpr ⟨mem_univ _, hh⟩))
  have all := sum_le_sum (s := univ) fun f _ => bound f
  simp only [sum_add_distrib, sum_const, card_univ, placements, Nat.cast_pow, nsmul_eq_mul,
    sum_ite_mem, univ_inter] at all
  have power := pow_pos np n
  have small : (B.card : ℝ) * n ≤ (n : ℝ) ^ n := by
    rw [div_le_div_iff₀ power np] at h; linarith
  change _ / _ ≤ T + 1; apply (div_le_iff₀ power).mpr; linarith

private abbrev Good (α : Type*) [Fintype α] (b k : ℕ) :=
  {f : α → Fin b // ∀ j, (univ.filter fun i => f i = j).card < k}


private lemma count_step (α : Type*) [Fintype α] [DecidableEq α] (b k : ℕ) :
    Fintype.card (Good α (b + 1) k) ≤ ∑ j : Fin k,
      ∑ S : (univ : Finset α).powersetCard j.val, Fintype.card (Good (↥(S.valᶜ)) b k) := by
  classical
  let s (f : Good α (b + 1) k) := univ.filter fun i => f.val i = 0
  let rem (f : Good α (b + 1) k) (i : ↥(s f)ᶜ) :=
    (f.val i.val).pred (fun eq => (mem_compl.mp i.property) (mem_filter.mpr ⟨mem_univ _, eq⟩))
  have remGood (f : Good α (b + 1) k) (j : Fin b) :
      (univ.filter fun i => rem f i = j).card < k := by
    apply lt_of_le_of_lt _ (f.property j.succ)
    apply card_le_card_of_injOn Subtype.val
    · intro i hi
      have e := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa [rem] using congrArg Fin.succ e⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  let Pack := (j : Fin k) × (S : ↥((univ : Finset α).powersetCard j.val)) × Good (↥(S.valᶜ)) b k
  let pack (f : Good α (b + 1) k) : Pack :=
    ⟨⟨(s f).card, f.property 0⟩, ⟨s f, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩,
      ⟨rem f, remGood f⟩⟩
  let decode (p : Pack) (i : α) : Fin (b + 1) :=
    if h : i ∈ p.2.1.val then 0 else (p.2.2.val ⟨i, mem_compl.mpr h⟩).succ
  have left (f : Good α (b + 1) k) : decode (pack f) = f.val := by
    funext i; by_cases hi : i ∈ s f
    · simpa [decode, pack, hi] using (mem_filter.mp hi).2.symm
    · simp [decode, pack, hi, rem]
  have inj : Function.Injective pack := fun f g h =>
    Subtype.ext ((left f).symm.trans ((congrArg decode h).trans (left g)))
  simpa [Pack, Fintype.card_sigma] using Fintype.card_le_of_injective pack inj

private noncomputable def trunc (k : ℕ) : ℝ := ∑ j ∈ range k, ((j.factorial : ℝ))⁻¹

private lemma count_bound {k b : ℕ} (α : Type*) [Fintype α] [DecidableEq α] :
    (Fintype.card (Good α b k) : ℝ) ≤ (Fintype.card α).factorial * (trunc k) ^ b := by
  induction b generalizing α with
  | zero =>
    have h : Fintype.card (Good α 0 k) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    simp only [pow_zero, mul_one]; exact_mod_cast h.trans (Nat.factorial_pos _)
  | succ b ih =>
    let n := Fintype.card α
    have h := count_step α b k
    have bound (j : Fin k) : (∑ S : (univ : Finset α).powersetCard j.val,
        (Fintype.card (Good (↥(S.valᶜ)) b k) : ℝ)) ≤
          (n.factorial : ℝ) * (j.val.factorial : ℝ)⁻¹ * (trunc k) ^ b := by
      by_cases hj : j.val ≤ n
      · calc
          _ ≤ ∑ _S : (univ : Finset α).powersetCard j.val,
              ((n - j.val).factorial : ℝ) * (trunc k) ^ b := by
            apply sum_le_sum; intro S _
            simpa [Fintype.card_coe, card_compl, (mem_powersetCard.mp S.property).2, n] using
              ih (↥(S.valᶜ))
          _ = _ := by
            have e := Nat.choose_mul_factorial_mul_factorial hj
            have hr := congrArg (Nat.cast : ℕ → ℝ) e
            push_cast only [Nat.cast_mul] at hr
            simp only [sum_const, card_univ, Fintype.card_coe, card_powersetCard, nsmul_eq_mul]
            change (n.choose j.val : ℝ) * _ = _
            field_simp; linear_combination (trunc k) ^ b * hr
      · have empty : (univ : Finset α).powersetCard j.val = ∅ :=
          powersetCard_eq_empty.mpr (by simpa [n] using hj)
        have hnone : IsEmpty ↥((univ : Finset α).powersetCard j.val) := by
          rw [empty]; infer_instance
        rw [Fintype.sum_empty]; positivity [show 0 ≤ trunc k by unfold trunc; positivity]
    have hs := sum_le_sum (s := univ) (fun j _ => bound j)
    have eqsum : ∑ j : Fin k, (n.factorial : ℝ) * (j.val.factorial : ℝ)⁻¹ * (trunc k) ^ b =
        n.factorial * (trunc k) ^ (b + 1) := by
      simp_rw [mul_assoc]; rw [← mul_sum, ← sum_mul,
        Fin.sum_univ_eq_sum_range (fun j => (j.factorial : ℝ)⁻¹) k]
      change _ * (trunc k * _) = _; ring
    rw [eqsum] at hs
    exact le_trans (by exact_mod_cast h) hs

-- A one-sided factorial estimate keeps the deconditioning cost polynomial in population.
private lemma factorial_estimate (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) * (exp 1) ^ n ≤ exp 1 * (n : ℝ) ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    have bp : 0 < (n : ℝ) + 1 := by positivity
    have step : (n : ℝ) / (n + 1) ≤ exp (-1 / (n + 1)) := by
      have := add_one_le_exp (-1 / ((n : ℝ) + 1)); convert this using 1; field_simp; ring
    have powstep := pow_le_pow_left₀ (div_nonneg np.le bp.le) step (n + 1)
    rw [div_pow, ← exp_nat_mul, Nat.cast_add_one,
      show ((n : ℝ) + 1) * (-1 / ((n : ℝ) + 1)) = -1 by field_simp,
      exp_neg, ← one_div, div_le_div_iff₀ (pow_pos bp _) (exp_pos _)] at powstep
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ (exp 1),
      pow_succ (_ + 1 : ℝ) (n + 1)]
    calc
      _ = ((n : ℝ) + 1) * ((n.factorial : ℝ) * (exp 1) ^ n) * exp 1 := by ring
      _ ≤ ((n : ℝ) + 1) * (exp 1 * (n : ℝ) ^ (n + 1)) * exp 1 := by gcongr
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left powstep
          (show 0 ≤ ((n : ℝ) + 1) * exp 1 by positivity)]

private lemma trunc_bound (k : ℕ) : trunc k + (k.factorial : ℝ)⁻¹ ≤ exp 1 := by
  simpa [trunc, sum_range_succ, one_div] using
    sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (k + 1)

-- Bounding the number of assignments with all loads < k by a truncated exponential yields
-- a lower tail without assuming that the machine loads themselves are independent.
private lemma rare {n k : ℕ} (hn : 0 < n) (large : 48 * (exp 1) ^ 5 ≤ (n : ℝ))
    (fact : (k.factorial : ℝ) ^ 2 ≤ n) :
    (Fintype.card (Good (Fin n) n k) : ℝ) ≤ (n : ℝ) ^ n / 2 := by
  let e := exp 1
  let d : ℝ := k.factorial
  let t := (n : ℝ) / (e * d)
  have ep : 0 < e := exp_pos _
  have dp : 0 < d := by dsimp [d]; positivity
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have tp : 0 < t := div_pos np (mul_pos ep dp)
  have prod : t * (e * d) = n := div_mul_cancel₀ _ (mul_pos ep dp).ne'
  have bound := count_bound (k := k) (b := n) (Fin n)
  simp only [Fintype.card_fin] at bound
  have fac := factorial_estimate n hn
  change (n.factorial : ℝ) * e ^ n ≤ e * (n : ℝ) ^ (n + 1) at fac
  have ts : trunc k / e ≤ exp (-1 / (e * d)) := by
    have h := trunc_bound k
    change trunc k + d⁻¹ ≤ e at h
    calc
      _ ≤ 1 + -1 / (e * d) := by
        apply (div_le_iff₀ ep).mpr
        have id : (1 + -1 / (e * d)) * e = e - d⁻¹ := by field_simp; ring
        rw [id]; linarith
      _ ≤ _ := by simpa [add_comm] using add_one_le_exp (-1 / (e * d))
  have a := pow_le_pow_left₀ (div_nonneg (by unfold trunc; positivity) ep.le) ts n
  rw [← exp_nat_mul, show (n : ℝ) * (-1 / (e * d)) = -t by dsimp [t]; ring, exp_neg, div_pow] at a
  have g : (Fintype.card (Good (Fin n) n k) : ℝ) ≤ e * (n : ℝ) ^ (n + 1) / exp t := calc
    _ ≤ (n.factorial : ℝ) * (trunc k) ^ n := bound
    _ = ((n.factorial : ℝ) * e ^ n) * ((trunc k) ^ n / e ^ n) := by field_simp
    _ ≤ (e * (n : ℝ) ^ (n + 1)) * ((exp t)⁻¹) :=
      mul_le_mul_of_nonneg fac a
        (by positivity [show 0 ≤ trunc k by unfold trunc; positivity]) (by positivity)
    _ = _ := by ring
  have b : (n : ℝ) ≤ (t * e) ^ 2 := by
    have eq : ((t * e) ^ 2) * d ^ 2 = (n : ℝ) ^ 2 := by rw [← prod]; ring
    have h := mul_le_mul_of_nonneg_left fact (sq_nonneg (t * e))
    change (t * e) ^ 2 * d ^ 2 ≤ _ at h
    rw [eq] at h
    nlinarith
  have b2 := mul_self_le_mul_self np.le b
  have tay := pow_div_factorial_le_exp t tp.le 4
  norm_num [Nat.factorial] at tay
  have gain : 2 * e * (n : ℝ) ≤ exp t := by
    change 48 * e ^ 5 ≤ (n : ℝ) at large
    have big := mul_le_mul_of_nonneg_right large np.le
    have scaled : (2 * e * (n : ℝ)) * (24 * e ^ 4) ≤ (exp t) * (24 * e ^ 4) := by
      nlinarith only [big, b2, mul_le_mul_of_nonneg_right tay (show 0 ≤ 24 * e ^ 4 by positivity)]
    exact (mul_le_mul_iff_left₀ (by positivity : 0 < 24 * e ^ 4)).mp scaled
  refine g.trans ((div_le_iff₀ (exp_pos t)).mpr ?_)
  rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_left gain (pow_pos np n).le]

private lemma from_tail {n k : ℕ} (hn : 0 < n)
    (h : (Fintype.card (Good (Fin n) n k) : ℝ) ≤ (n : ℝ) ^ n / 2) :
    (k : ℝ) ≤ 2 * expectedMaximum n := by
  classical
  let B := univ.filter fun f : Alloc n => ∀ j, load f j < k
  have hc : B.card = Fintype.card (Good (Fin n) n k) := (Fintype.card_subtype _).symm
  have cut (f : Alloc n) : (if f ∈ Bᶜ then (k : ℝ) else 0) ≤ maxLoad f := by
    split_ifs with out
    · have no := mem_compl.mp out
      obtain ⟨j, hj⟩ : ∃ j, ¬load f j < k :=
        not_forall.mp (fun h => no (mem_filter.mpr ⟨mem_univ _, h⟩))
      exact_mod_cast (le_of_not_gt hj).trans (le_sup (f := load f) (mem_univ j))
    · positivity
  have all := sum_le_sum (s := univ) (fun f _ => cut f)
  have hcard : B.card ≤ n ^ n := (card_le_univ B).trans_eq (placements n)
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_compl, placements,
    Nat.cast_sub hcard, Nat.cast_pow] at all
  rw [← hc] at h
  have ph := mul_le_mul_of_nonneg_right h (show 0 ≤ (k : ℝ) by positivity)
  unfold expectedMaximum; rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ n)]
  linarith only [ph, all]

/-- **Two-sided growth of the uniform equilibrium's expected makespan.**
For $n$ labelled unit jobs making independent uniform choices among $n$ identical machines,
write $M_n$ for the maximum realized load. For all sufficiently large $n$, putting
$L_n=\log n/\log\log n$, one has $L_n/6\le\mathbb E[M_n]\le4L_n$. Since the optimal
makespan is one, these are also two-sided bounds on the inefficiency of this equilibrium.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.14, p. 169 (order-of-growth question for this profile). The two explicit constant bounds are proved here using the existing upper tail and a count of allocations with bounded loads. -/
theorem uniform_makespan_growth : ∀ᶠ n : ℕ in atTop, let L := log n / log (log n)
    L / 6 ≤ expectedMaximum n ∧ expectedMaximum n ≤ 4 * L := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (max (exp (exp 1)) (48 * (exp 1) ^ 5))] with n hn hn'
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have eL : exp 1 ≤ log n := (le_log_iff_exp_le np).mpr ((le_max_left ..).trans hn')
  have lp : 0 < log n := (exp_pos _).trans_le eL
  have l1 : 1 ≤ log (log n) := (le_log_iff_exp_le lp).mpr eL
  let L := log n / log (log n)
  let k := ⌊L / 2⌋₊
  have k0 : (k : ℝ) ≤ L / 2 := Nat.floor_le (by dsimp [L]; positivity)
  have klog : (k : ℝ) * log (log n) ≤ log n / 2 := by
    have h := mul_le_mul_of_nonneg_right k0 (by linarith : 0 ≤ log (log n))
    dsimp [L] at h; field_simp at h; linarith
  have kle : (k : ℝ) ≤ log n := by nlinarith [mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr l1)]
  have fact : (k.factorial : ℝ) ^ 2 ≤ n := by
    by_cases kz : k = 0
    · rw [kz]; norm_num; linarith
    have kp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero kz
    have logk : log k ≤ log (log n) := log_le_log kp kle
    have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    apply (le_trans (pow_le_pow_left₀ (by positivity) hfac 2))
    apply (log_le_log_iff (by positivity) np).mp
    rw [log_pow, log_pow]; norm_num; linarith [mul_le_mul_of_nonneg_left logk kp.le]
  have left := from_tail (by omega : 0 < n) (rare (by omega) ((le_max_right ..).trans hn') fact)
  have ceil := Nat.lt_floor_add_one (L / 2)
  change L / 2 < (k : ℝ) + 1 at ceil
  have one : 1 ≤ expectedMaximum n := by
    let _ : NeZero n := ⟨by omega⟩
    have h (f : Alloc n) : (1 : ℝ) ≤ maxLoad f := by
      rw [natCast_maxLoad_eq]; exact (uniform_nash_and_optimum n).2.2.2 ⟨f, rfl⟩
    have all := sum_le_sum (s := univ) (fun f _ => h f)
    simp only [sum_const, nsmul_eq_mul, card_univ, placements, Nat.cast_pow, mul_one] at all
    exact (le_div_iff₀ (pow_pos np n)).mpr (by simpa using all)
  have right := upper hn
  have L1 : 1 ≤ L := (le_div_iff₀ (by linarith : 0 < log (log n))).mpr
    (by linarith [log_le_sub_one_of_pos lp])
  change L / 6 ≤ _ ∧ _ ≤ 4 * L
  change expectedMaximum n ≤ 3 * log n / log (log n) + 1 at right
  rw [mul_div_assoc] at right
  constructor <;> linarith

end MathlibExt.GameTheory.UniformJobMakespan

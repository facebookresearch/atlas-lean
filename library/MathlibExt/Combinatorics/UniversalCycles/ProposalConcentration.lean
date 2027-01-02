/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.NibbleLaw
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concentration with a variance cost proportional to the proposal probabilities
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Weighted sum of a statistic over markings.** For arbitrary rational $p_i$, sum the real
statistic $F(b)$ over the $2^m$ Boolean outcomes, multiplying it by each outcome's product
weight. This sum is the expectation under independent Bernoulli marks when all $0\le p_i\le1$; it
is still defined for weights outside that interval.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble)][glockKuhnLoOsthus2023]. -/
@[expose] public noncomputable def proposalMean {m : ℕ} (p : Fin m → ℚ) (F : (Fin m → Bool) → ℝ) :=
  ∑ b, (proposalMass p b : ℝ) * F b

private theorem normalized {m : ℕ} (p : Fin m → ℚ) :
    (∑ b : Fin m → Bool, (proposalMass p b : ℝ)) = 1 := by
  exact_mod_cast (show (∑ b : Fin m → Bool, proposalMass p b) = 1 by
    simpa using proposal_prescription p ∅ ∅ (by simp))

private theorem positive_mass {m : ℕ} (p : Fin m → ℚ) (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (b) :
    0 ≤ (proposalMass p b : ℝ) := by
  apply Rat.cast_nonneg.mpr; apply Finset.prod_nonneg; intro i _; split_ifs
  · exact (valid i).1
  · exact sub_nonneg.mpr (valid i).2

private theorem heads {m : ℕ} (p : Fin (m + 1) → ℚ) (F : (Fin (m + 1) → Bool) → ℝ) :
    proposalMean p F = (p 0 : ℝ) * proposalMean (Fin.tail p) (fun b ↦ F (Fin.cons true b)) +
      (1 - (p 0 : ℝ)) * proposalMean (Fin.tail p) (fun b ↦ F (Fin.cons false b)) := by
  classical
  let h := Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool)
  have mass (z : Bool) (b : Fin m → Bool) : proposalMass p (Fin.cons z b) =
      (if z then p 0 else 1 - p 0) * proposalMass (Fin.tail p) b := by
    dsimp only [proposalMass]; rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
  rw [proposalMean, ← h.sum_comp (fun b ↦ (proposalMass p b : ℝ) * F b),
    Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ b, (proposalMass p (Fin.cons true b) : ℝ) * F (Fin.cons true b)) +
    (∑ b, (proposalMass p (Fin.cons false b) : ℝ) * F (Fin.cons false b)) = _
  simp only [mass, Bool.false_eq_true, ↓reduceIte, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
    proposalMean, Finset.mul_sum,mul_assoc]

private theorem coin {p a b t c : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (delta : |a - b| ≤ c)
    (ht : 0 ≤ t) (small : t * c ≤ 1) :
    let μ := p * a + (1 - p) * b
    p * Real.exp (t * (a - μ)) + (1 - p) * Real.exp (t * (b - μ)) ≤
      Real.exp (t ^ 2 * p * c ^ 2) := by
  intro μ
  let x := t * (a - μ)
  let y := t * (b - μ)
  have cc := (abs_nonneg (a - b)).trans delta
  have p0 : 0 ≤ 1 - p := sub_nonneg.mpr hu
  have cp := mul_le_mul_of_nonneg_left delta ht
  have sx : |x| ≤ 1 := by
    rw [show x = (1 - p) * (t * (a - b)) by dsimp only [x,μ]; ring, abs_mul,abs_mul,
      abs_of_nonneg p0,abs_of_nonneg ht]
    nlinarith [mul_nonneg hp (mul_nonneg ht (abs_nonneg (a - b)))]
  have sy : |y| ≤ 1 := by
    rw [show y = -(p * (t * (a - b))) by dsimp only [y,μ]; ring,abs_neg,abs_mul,abs_mul,
      abs_of_nonneg hp,abs_of_nonneg ht]
    nlinarith [mul_nonneg p0 (mul_nonneg ht (abs_nonneg (a - b)))]
  have ex := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le sx)).2
  have ey := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le sy)).2
  have zero : p * x + (1 - p) * y = 0 := by dsimp only [x,y,μ]; ring
  have variance : p * x ^ 2 + (1 - p) * y ^ 2 = p * (1 - p) * t ^ 2 * (a - b) ^ 2 := by
    dsimp only [x,y,μ]; ring
  have sq : (a - b) ^ 2 ≤ c ^ 2 := by
    have prod := mul_nonneg (sub_nonneg.mpr delta) (add_nonneg cc (abs_nonneg (a - b)))
    nlinarith [sq_abs (a - b)]
  have upper : p * x ^ 2 + (1 - p) * y ^ 2 ≤ t ^ 2 * p * c ^ 2 := by
    rw [variance]
    calc
      _ ≤ p * t ^ 2 * (a - b) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg p) (mul_nonneg (sq_nonneg t) (sq_nonneg (a - b)))]
      _ ≤ _ := (mul_le_mul_of_nonneg_left sq (mul_nonneg hp (sq_nonneg t))).trans_eq (by ring)
  change p * Real.exp x + (1 - p) * Real.exp y ≤ _
  apply le_trans _ (Real.add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left ex hp, mul_le_mul_of_nonneg_left ey p0]

private theorem factor_exp {m : ℕ} (p : Fin m → ℚ) (F : (Fin m → Bool) → ℝ) (t a d : ℝ) :
    proposalMean p (fun b ↦ Real.exp (t * (F b - d))) =
      Real.exp (t * (a - d)) * proposalMean p (fun b ↦ Real.exp (t * (F b - a))) := by
  dsimp only [proposalMean]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
  rw [show t * (F b - d) = t * (a - d) + t * (F b - a) by ring, Real.exp_add]; ring

private theorem mgf (m : ℕ) (p : Fin m → ℚ) (c : Fin m → ℝ) (F : (Fin m → Bool) → ℝ)
    (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (t : ℝ) (ht : 0 ≤ t) (scale : ∀ i, t * c i ≤ 1)
    (changeAt : ∀ i b b', (∀ j, j ≠ i → b j = b' j) → |F b - F b'| ≤ c i) :
    proposalMean p (fun b ↦ Real.exp (t * (F b - proposalMean p F))) ≤
      Real.exp (t ^ 2 * ∑ i, (p i : ℝ) * (c i)^2) := by
  classical
  induction m with
  | zero => simp [proposalMean,proposalMass]
  | succ m ih =>
    let tailP := Fin.tail p
    let tailC := Fin.tail c
    let branch (z : Bool) (b : Fin m → Bool) := F (Fin.cons z b)
    let μ := fun z ↦ proposalMean tailP (branch z)
    let μall := proposalMean p F
    let V := ∑ i : Fin m, (tailP i : ℝ) * (tailC i)^2
    have tailPos (i : Fin m) := valid i.succ
    have rest (z : Bool) : proposalMean tailP (fun b ↦ Real.exp (t * (branch z b - μ z))) ≤
        Real.exp (t ^ 2 * V) := by
      apply ih tailP tailC (branch z) tailPos (fun i ↦ scale i.succ)
      intro i b b' eq
      apply changeAt i.succ
      intro j ne; cases j using Fin.cases with
      | zero => rfl
      | succ j => exact eq j (fun h ↦ ne (congrArg Fin.succ h))
    have gap : |μ true - μ false| ≤ c 0 := by
      have diff (b : Fin m → Bool) : |branch true b - branch false b| ≤ c 0 :=
        changeAt 0 _ _ (fun j ne ↦ by cases j using Fin.cases <;> first | rfl | contradiction)
      change |(∑ b, (proposalMass tailP b : ℝ) * branch true b) -
        ∑ b, (proposalMass tailP b : ℝ) * branch false b| ≤ _
      rw [← Finset.sum_sub_distrib]; apply (Finset.abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ b : Fin m → Bool, (proposalMass tailP b : ℝ) * c 0 := by
          apply Finset.sum_le_sum; intro b _; rw [← mul_sub, abs_mul,
            abs_of_nonneg (positive_mass tailP tailPos b)]
          exact mul_le_mul_of_nonneg_left (diff b) (positive_mass tailP tailPos b)
        _ = _ := by rw [← Finset.sum_mul, normalized, one_mul]
    have h0 : 0 ≤ (p 0 : ℝ) := by exact_mod_cast (valid 0).1
    have h1 : (p 0 : ℝ) ≤ 1 := by exact_mod_cast (valid 0).2
    have single := coin h0 h1 gap ht (scale 0)
    have avg : μall = (p 0 : ℝ) * μ true + (1 - (p 0 : ℝ)) * μ false := heads p F
    change _ ≤ Real.exp _ at single
    rw [← avg] at single
    have each (z : Bool) : proposalMean tailP (fun b ↦ Real.exp (t * (branch z b - μall))) ≤
        Real.exp (t * (μ z - μall)) * Real.exp (t ^ 2 * V) :=
      (factor_exp tailP (branch z) t (μ z) μall).le.trans
        (mul_le_mul_of_nonneg_left (rest z) (Real.exp_pos _).le)
    rw [heads]
    apply (add_le_add (mul_le_mul_of_nonneg_left (each true) h0)
      (mul_le_mul_of_nonneg_left (each false) (sub_nonneg.mpr h1))).trans
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    apply (mul_le_mul_of_nonneg_right single (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add,Fin.sum_univ_succ]; dsimp only [V,tailP,tailC,Fin.tail]; ring

/-- **Exponential tail for independent rare proposals.** Let $F$ be a real statistic
of $m$ independent bits with success probabilities $p_i$. Changing bit $i$ alone changes
$F$ by at most $c_i$. For $t\ge0$ with $tc_i\le1$ for all $i$, the probability that $F$
exceeds its mean by at least $u$ is at most $\exp(t^2\sum_i p_i c_i^2-tu)$. The cost is
weighted by the individual proposal probabilities, including arbitrarily rare marks.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; Bernoulli bounded-difference estimate)][glockKuhnLoOsthus2023]. -/
public theorem proposal_deviation {m : ℕ} (p : Fin m → ℚ) (c : Fin m → ℝ) (F : (Fin m → Bool) → ℝ)
    (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (t u : ℝ) (ht : 0 ≤ t) (scale : ∀ i, t * c i ≤ 1)
    (changeAt : ∀ i b b', (∀ j, j ≠ i → b j = b' j) → |F b - F b'| ≤ c i) :
    (∑ b : Fin m → Bool, if proposalMean p F + u ≤ F b then (proposalMass p b : ℝ) else 0) ≤
      Real.exp (t ^ 2 * ∑ i, (p i : ℝ) * (c i) ^ 2 - t * u) := by
  classical
  rw [Real.exp_sub]; apply (le_div_iff₀ (Real.exp_pos _)).mpr
  apply le_trans _ (mgf m p c F valid t ht scale changeAt)
  rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro b _
  split_ifs with bad
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith : u ≤ F b - proposalMean p F) ht)) (positive_mass p valid b)
  · rw [zero_mul]; exact mul_nonneg (positive_mass p valid b) (Real.exp_pos _).le

end MathlibExt.Combinatorics.UniversalCycles

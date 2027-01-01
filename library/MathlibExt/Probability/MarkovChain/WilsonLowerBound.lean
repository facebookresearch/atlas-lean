/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.MarkovChain.HypercubeRefresh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wilson's eigenfunction lower bound for mixing

A statistic with a slowly decaying mean can distinguish a row of a transition matrix from
stationarity, provided its fluctuations are small. For a real eigenfunction the mean is
explicit. A bound on the one-step squared jump controls the second moment under the actual
row law, and separately under the stationary law. Comparing both variances gives Wilson's
pointwise total-variation inequality and a lower bound for any mixing tolerance in $(0,1)$.

For the existing fair-bit refresh walk on the Boolean cube, centered Hamming weight gives
the lower scale $\tfrac12 n\log n$. This argument needs neither a stationary start nor a
matching upper bound. In the general result a stationary probability row is supplied;
reversibility, irreducibility and aperiodicity are unnecessary.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed., §7.3, Prop. 7.12, and §13.5, Thm. 13.28 and Example 13.32.
The method goes back to D. B. Wilson (2004), Lemma 5; the tolerance dependence here is
the one in the textbook, as explained in its Remark 13.29.
-/

noncomputable section
open Finset Matrix Real Filter
open MathlibExt.Probability.FiniteProbability MathlibExt.Probability.MarkovMixing
open scoped Topology
namespace MathlibExt.Probability.WilsonMixing
variable {S : Type*} [Fintype S]

private lemma shifted (p X : S → ℝ) (mass : ∑ i, p i = 1) (b : ℝ) :
    ∑ i, p i * (X i - b) ^ 2 = variance p X + (expectation p X - b) ^ 2 := by
  rw [variance_eq_sub mass]; unfold expectation
  simp_rw [show ∀ i, p i * (X i - b) ^ 2 = p i * (X i) ^ 2 - 2 * b * (p i * X i) + b ^ 2 * p i
    by intro i; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, mass]; ring

/-- **A distinguishing statistic bounds total variation.** For probability rows $p,q$
let $d=E_p X-E_q X$. Then $d^2\le d_{TV}(p,q)(d^2+2\operatorname{Var}_p X+
2\operatorname{Var}_q X)$. The product form also handles zero variances and equal means.

Source: Levin and Peres, *Markov Chains and Mixing Times*, 2nd ed.,
[§7.3, Prop. 7.12, pp. 94–95](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=110). -/
public theorem distinguish (p q X : S → ℝ) (p0 : ∀ i, 0 ≤ p i) (q0 : ∀ i, 0 ≤ q i)
    (p1 : ∑ i, p i = 1) (q1 : ∑ i, q i = 1) :
    let d := expectation p X - expectation q X
    d ^ 2 ≤ tvDist p q * (d ^ 2 + 2 * variance p X + 2 * variance q X) := by
  intro d
  let b := (expectation p X + expectation q X) / 2
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i ↦ (p i - q i) * (X i - b)) (f := fun i ↦ |p i - q i|)
    (g := fun i ↦ (p i + q i) * (X i - b) ^ 2) (fun i _ ↦ abs_nonneg _)
    (fun i _ ↦ mul_nonneg (add_nonneg (p0 i) (q0 i)) (sq_nonneg _))
    (fun i _ ↦ by
      have v : |p i - q i| ≤ p i + q i := abs_le.mpr ⟨by linarith [p0 i], by linarith [q0 i]⟩
      calc _ = |p i - q i| * (|p i - q i| * (X i - b) ^ 2) := by
             rw [mul_pow, ← sq_abs (p i - q i)]; ring
           _ ≤ _ := by gcongr)
  have first : (∑ i, (p i - q i) * (X i - b)) = d := by
    simp_rw [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, p1, q1]; unfold d expectation; ring
  have second : (∑ i, (p i + q i) * (X i - b) ^ 2) =
      (d ^ 2 + 2 * variance p X + 2 * variance q X) / 2 := by
    simp_rw [add_mul, sum_add_distrib, shifted p X p1, shifted q X q1]; unfold d b; ring
  rw [first, second] at h; rw [tvDist]; linarith

variable [DecidableEq S] {P : Matrix S S ℝ} {ρ Φ : S → ℝ} {l R : ℝ}

omit [DecidableEq S] in
private lemma expect_step (p f : S → ℝ) : expectation p (P *ᵥ f) = expectation (p ᵥ* P) f :=
  dotProduct_mulVec ..

private lemma mean_power (eigen : P *ᵥ Φ = l • Φ) (t : ℕ) : P ^ t *ᵥ Φ = l ^ t • Φ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mulVec_mulVec, eigen, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

private lemma one_step (hP : P ∈ rowStochastic ℝ S) (eigen : P *ᵥ Φ = l • Φ)
    (jump : ∀ x, ∑ y, P x y * (Φ y - Φ x) ^ 2 ≤ R) (x : S) :
    (P *ᵥ (fun y ↦ (Φ y) ^ 2)) x ≤ (2 * l - 1) * (Φ x) ^ 2 + R := by
  have eig := congrFun eigen x
  change (∑ y, P x y * Φ y) = l * Φ x at eig
  have e : ∑ y, P x y * (Φ y - Φ x) ^ 2 =
      (P *ᵥ (fun y ↦ (Φ y) ^ 2)) x - (2 * l - 1) * (Φ x) ^ 2 := by
    simp_rw [show ∀ y, P x y * (Φ y - Φ x) ^ 2 =
      P x y * (Φ y) ^ 2 - 2 * Φ x * (P x y * Φ y) + (Φ x) ^ 2 * P x y by intro y; ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, eig,
      sum_row_of_mem_rowStochastic hP]
    simp only [mulVec, dotProduct]; ring
  linarith [jump x]

private lemma row_next (t : ℕ) (x : S) : (P ^ t) x ᵥ* P = (P ^ (t + 1)) x := by
  ext y; rw [pow_succ]; rfl

/-- **Eigenfunction means and row variances.** Suppose $1/2\le\lambda<1$, $P\Phi=
\lambda\Phi$, and the conditional squared jump of $\Phi$ is at most $R$ in every row.
From $x$ the time-$t$ mean is $\lambda^t\Phi(x)$ and its variance is at most
$R/[2(1-\lambda)]$. This is variance of the observed statistic, not of its averaged function.

Source: Levin and Peres,
[§13.5, (13.30)–(13.33), pp. 194–195](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=210);
the endpoint $\lambda=1/2$ is covered by the same iteration. -/
public theorem row_moments (hP : P ∈ rowStochastic ℝ S) (eigen : P *ᵥ Φ = l • Φ)
    (half : 1 / 2 ≤ l) (lt : l < 1) (hR : 0 ≤ R) (jump : ∀ x, ∑ y, P x y * (Φ y - Φ x) ^ 2 ≤ R)
    (t : ℕ) (x : S) : expectation ((P ^ t) x) Φ = l ^ t * Φ x ∧
      variance ((P ^ t) x) Φ ≤ R / (2 * (1 - l)) := by
  have mean k : expectation ((P ^ k) x) Φ = l ^ k * Φ x := congrFun (mean_power eigen k) x
  let a := 2 * l - 1; let B := R / (2 * (1 - l))
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have B0 : 0 ≤ B := div_nonneg hR (by linarith)
  have fix : a * B + R = B := by dsimp [a, B]; field_simp; ring
  have bound k : expectation ((P ^ k) x) (fun y ↦ (Φ y) ^ 2) ≤ a ^ k * (Φ x) ^ 2 + B := by
    induction k with
    | zero => simpa [expectation, Matrix.one_apply, ite_mul] using B0
    | succ k ih =>
      have st := (rowStochastic ℝ S).pow_mem hP k
      calc _ = expectation ((P ^ k) x) (P *ᵥ fun y ↦ (Φ y) ^ 2) := by rw [expect_step, row_next]
           _ ≤ expectation ((P ^ k) x) (fun y ↦ a * (Φ y) ^ 2 + R) :=
             sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (one_step hP eigen jump y)
               (nonneg_of_mem_rowStochastic st))
           _ = a * expectation ((P ^ k) x) (fun y ↦ (Φ y) ^ 2) + R := by
             rw [expectation_add, expectation_const_mul,
               expectation_const (sum_row_of_mem_rowStochastic st x)]
           _ ≤ a * (a ^ k * (Φ x) ^ 2 + B) + R := by gcongr
           _ = _ := by rw [pow_succ a k]; linear_combination fix
  refine ⟨mean t, ?_⟩
  rw [variance_eq_sub (sum_row_of_mem_rowStochastic ((rowStochastic ℝ S).pow_mem hP t) x), mean]
  have le : a ^ t ≤ (l ^ 2) ^ t :=
    pow_le_pow_left₀ ha (by dsimp [a]; nlinarith [sq_nonneg (1 - l)]) t
  have h := mul_le_mul_of_nonneg_right le (sq_nonneg (Φ x))
  rw [← pow_mul, Nat.mul_comm 2 t, pow_mul, ← mul_pow] at h
  linarith [bound t]

/-- **Stationary variance estimate.** Under a stationary probability row, a real
$\lambda$-eigenfunction with $\lambda<1$ has mean zero and variance at most
$R/[2(1-\lambda)]$ if its one-step squared jumps have row expectations bounded by $R$.
No convergence to stationarity or reversibility is needed for this estimate.

Source: Levin and Peres,
[§13.5, proof of Thm. 13.28, p. 195](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=211);
the stationary calculation here uses invariance directly. -/
public theorem stationary_moments (hP : P ∈ rowStochastic ℝ S) (p0 : ∀ i, 0 ≤ ρ i)
    (p1 : ∑ i, ρ i = 1) (stat : ρ ᵥ* P = ρ) (eigen : P *ᵥ Φ = l • Φ) (lt : l < 1)
    (jump : ∀ x, ∑ y, P x y * (Φ y - Φ x) ^ 2 ≤ R) :
    expectation ρ Φ = 0 ∧ variance ρ Φ ≤ R / (2 * (1 - l)) := by
  have inv (f : S → ℝ) : expectation ρ (P *ᵥ f) = expectation ρ f := by rw [expect_step, stat]
  have m := inv Φ; rw [eigen] at m
  have zero : expectation ρ Φ = 0 := by
    change expectation ρ (fun x ↦ l * Φ x) = expectation ρ Φ at m; rw [expectation_const_mul] at m
    exact (mul_eq_zero.mp (show (l - 1) * expectation ρ Φ = 0 by linarith)).resolve_left
      (by linarith)
  refine ⟨zero, ?_⟩
  rw [variance_eq_sub p1, zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    le_div_iff₀ (by linarith)]
  have le : expectation ρ (P *ᵥ fun y ↦ (Φ y) ^ 2) ≤
      expectation ρ (fun y ↦ (2 * l - 1) * (Φ y) ^ 2 + R) :=
    sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (one_step hP eigen jump y) (p0 y))
  rw [inv, expectation_add, expectation_const_mul, expectation_const p1] at le; linarith

/-- **Wilson's pointwise mixing lower bound.** Let $P$ be row stochastic with stationary
probability $\rho$. A real eigenfunction $P\Phi=\lambda\Phi$, $1/2\le\lambda<1$, whose
one-step squared jumps have expectations at most $R>0$, gives
$d_{TV}(P^t(x,\cdot),\rho)\ge A/(2R+A)$, $A=(1-\lambda)(\lambda^t\Phi(x))^2$.
Neither reversibility nor convergence from every state is required.

Source: Levin and Peres,
[§13.5, Thm. 13.28, (13.34), p. 195](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=211);
Wilson (2004), Lemma 5. The pointwise fraction is the textbook version. -/
public theorem tv_lower (hP : P ∈ rowStochastic ℝ S) (p0 : ∀ i, 0 ≤ ρ i) (p1 : ∑ i, ρ i = 1)
    (stat : ρ ᵥ* P = ρ) (eigen : P *ᵥ Φ = l • Φ) (half : 1 / 2 ≤ l) (lt : l < 1)
    (hR : 0 < R) (jump : ∀ x, ∑ y, P x y * (Φ y - Φ x) ^ 2 ≤ R) (t : ℕ) (x : S) :
    let A := (1 - l) * (l ^ t * Φ x) ^ 2
    A / (2 * R + A) ≤ tvRow (P ^ t) ρ x := by
  intro A; let D := tvRow (P ^ t) ρ x
  have D0 : 0 ≤ D :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have st := (rowStochastic ℝ S).pow_mem hP t
  obtain ⟨m, v⟩ := row_moments hP eigen half lt hR.le jump t x
  obtain ⟨z, vπ⟩ := stationary_moments hP p0 p1 stat eigen lt jump
  have h := distinguish ((P ^ t) x) ρ Φ (fun _ ↦ nonneg_of_mem_rowStochastic st) p0
    (sum_row_of_mem_rowStochastic st x) p1
  dsimp only at h; rw [m, z, sub_zero] at h
  have gap : 0 < 1 - l := sub_pos.mpr lt
  have den : 0 < 2 * R + A := by dsimp [A]; positivity
  apply (div_le_iff₀ den).mpr
  have e : 2 * R + A = (1 - l) * ((l ^ t * Φ x) ^ 2 +
      2 * (R / (2 * (1 - l))) + 2 * (R / (2 * (1 - l)))) := by
    dsimp [A]; field_simp; ring
  rw [e]; change (1 - l) * (l ^ t * Φ x) ^ 2 ≤ D * _
  rw [mul_left_comm D]; apply mul_le_mul_of_nonneg_left _ gap.le
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) D0)

/-- **Logarithmic lower bound on a mixing time.** Assume the hypotheses of `tv_lower`:
a stationary probability for the row-stochastic matrix $P$, $P\Phi=\lambda\Phi$ with
$1/2≤\lambda<1$, and a uniform rowwise second jump moment bound $R>0$.
If the row from $x$ is within
$0<\varepsilon<1$ of stationarity at time $t$ and $\Phi(x)\ne0$, then $t$ is at least
$\log((1-\lambda)\Phi(x)^2(1-\varepsilon)/(2R\varepsilon))/(2\log(1/\lambda))$.
In particular this applies at the least time all rows are within the tolerance, when
such a time exists. No positive part or rounding is implicit in the real lower bound.

Source: Levin and Peres,
[Thm. 13.28, pp. 193–195](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=209);
Wilson (2004), Lemma 5. -/
public theorem time_lower (hP : P ∈ rowStochastic ℝ S) (p0 : ∀ i, 0 ≤ ρ i) (p1 : ∑ i, ρ i = 1)
    (stat : ρ ᵥ* P = ρ) (eigen : P *ᵥ Φ = l • Φ) (half : 1 / 2 ≤ l) (lt : l < 1)
    (hR : 0 < R) (jump : ∀ x, ∑ y, P x y * (Φ y - Φ x) ^ 2 ≤ R) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1)
    {t : ℕ} {x : S} (hx : Φ x ≠ 0) (mixed : tvRow (P ^ t) ρ x ≤ ε) :
    log ((1 - l) * (Φ x) ^ 2 * (1 - ε) / (2 * R * ε)) / (2 * log (1 / l)) ≤ t := by
  have h := (tv_lower hP p0 p1 stat eigen half lt hR jump t x).trans mixed
  have lp : 0 < l := by linarith
  have gap : 0 < 1 - l := sub_pos.mpr lt
  have den : 0 < 2 * R + (1 - l) * (l ^ t * Φ x) ^ 2 := by positivity
  rw [div_le_iff₀ den, mul_pow] at h
  let C := (1 - l) * (Φ x) ^ 2 * (1 - ε) / (2 * R * ε)
  have ep : 0 < 1 - ε := sub_pos.mpr e1
  have pos : 0 < C := by dsimp [C]; positivity
  have e : C * (l ^ t) ^ 2 ≤ 1 := by
    dsimp [C]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  have lg := log_le_log (mul_pos pos (sq_pos_of_pos (pow_pos lp _))) e
  rw [log_mul pos.ne' (by positivity), log_pow, log_pow, log_one] at lg
  rw [one_div, log_inv, div_le_iff₀ (by have := log_neg lp lt; linarith)]; dsimp [C] at lg; linarith

open MathlibExt.Probability.HypercubeRefresh
  (transition apply_row transition_stochastic uniform_detailedBalance)

/-- **Centered Hamming weight.** On the Boolean cube this is the number of true bits
minus $n/2$, written as half the sum of the signs of the bits.

Source: Levin and Peres,
[§13.5, Example 13.32, p. 193](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=209). -/
@[expose] public def centeredWeight {n : ℕ} (x : Fin n → Bool) : ℝ := (∑ i, sgn (x i)) / 2

private lemma update_weight {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    centeredWeight (Function.update x i b) = centeredWeight x + (sgn b - sgn (x i)) / 2 := by
  unfold centeredWeight
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j ↦ sgn (x j)) (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, sgn (Function.update x i b j)) = ∑ j ∈ univ.erase i, sgn (x j) :=
    sum_congr rfl (fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)])
  rw [e, Function.update_self]; ring

/-- **Eigenvalue and squared jump for the refresh cube.** For $n>0$, centered Hamming
weight is a $(1-1/n)$-eigenfunction of the existing coordinate-refresh kernel, and its
one-step squared jump has expectation exactly $1/2$ from every state.

Source: Levin and Peres,
[§13.5, Example 13.32, pp. 193–194](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=209). -/
public theorem cube_inputs {n : ℕ} (hn : 0 < n) :
    transition n *ᵥ centeredWeight = (1 - 1 / (n : ℝ)) • centeredWeight ∧
    ∀ x, ∑ y, transition n x y * (centeredWeight y - centeredWeight x) ^ 2 = 1 / 2 := by
  have np : (n : ℝ) ≠ 0 := by positivity
  constructor
  · funext x; change (∑ y, transition n x y * centeredWeight y) = _
    rw [apply_row, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
    have e (i : Fin n) : (∑ b : Bool, centeredWeight (Function.update x i b)) =
        2 * centeredWeight x - sgn (x i) := by
      rw [Fintype.sum_bool, update_weight, update_weight, sgn_true, sgn_false]; ring
    simp_rw [e]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      Pi.smul_apply, smul_eq_mul, centeredWeight]
    field_simp
  · intro x; rw [apply_row, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
    have e (i : Fin n) :
        (∑ b : Bool, (centeredWeight (Function.update x i b) - centeredWeight x) ^ 2) = 1 := by
      rw [Fintype.sum_bool, update_weight, update_weight]; cases h : x i <;> norm_num [sgn]
    simp_rw [e]; simp; field_simp

private lemma cube_stationary {n : ℕ} (hn : 0 < n) :
    (fun _ : Fin n → Bool ↦ 1 / (2 : ℝ) ^ n) ᵥ* transition n = fun _ ↦ 1 / (2 : ℝ) ^ n := by
  funext y; change (∑ x, (1 / (2 : ℝ) ^ n) * transition n x y) = _
  simp_rw [uniform_detailedBalance (y := y)]
  rw [← mul_sum, sum_row_of_mem_rowStochastic (transition_stochastic hn)]; ring

private lemma cube_mass (n : ℕ) : ∑ _x : Fin n → Bool, (1 / (2 : ℝ) ^ n) = 1 := by simp

/-- **All-ones hypercube row is far from uniform.** At time $t$ let
$z=n(1-1/n)^{2t}$. For $n\ge2$ the all-ones row of the fair-bit refresh walk has
variation distance at least $z/(4+z)$ from uniform.

Source: substituting the eigenfunction of Levin and Peres,
[§13.5, Example 13.32, pp. 193–194](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=209),
into their equation (13.34). -/
public theorem cube_tv {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    let z := (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (2 * t)
    z / (4 + z) ≤ tvRow (transition n ^ t) (fun _ ↦ 1 / (2 : ℝ) ^ n) (fun _ ↦ true) := by
  intro z
  have hn0 : 0 < n := by omega
  have pos : 0 < (n : ℝ) := by positivity
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have invle : 1 / (n : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ pos (by norm_num)).mpr (by linarith)
  obtain ⟨ev, j⟩ := cube_inputs hn0
  have h := tv_lower (transition_stochastic hn0) (fun _ ↦ by positivity) (cube_mass n)
    (cube_stationary hn0) ev (by linarith) (by linarith [one_div_pos.mpr pos])
    (by norm_num : (0 : ℝ) < 1 / 2) (fun x ↦ (j x).le) t (fun _ ↦ true)
  dsimp only at h
  have val : centeredWeight (n := n) (fun _ ↦ true) = (n : ℝ) / 2 := by simp [centeredWeight]
  rw [val, show (1 - (1 - 1 / (n : ℝ))) * ((1 - 1 / (n : ℝ)) ^ t * ((n : ℝ) / 2)) ^ 2 =
      z / 4 by
        dsimp [z]; rw [Nat.mul_comm 2 t, pow_mul]; field_simp; ring] at h
  have l0 : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
  have z0 : 0 ≤ z := by unfold z; positivity
  convert h using 1; field_simp

/-- **Time lower bound for the lazy hypercube.** For $n\ge2$ and $0<\varepsilon<1$,
every time when the all-ones start is $\varepsilon$-close to uniform is at least
$\log(n(1-\varepsilon)/(4\varepsilon))/(2\log(n/(n-1)))$. In particular it is at
least $(n-1)\log(n(1-\varepsilon)/(4\varepsilon))/2$.

Source: Levin and Peres,
[§13.5, Example 13.32, pp. 193–194](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=209);
the elementary second bound uses $\log u\le u-1$. -/
public theorem cube_time {n t : ℕ} (hn : 2 ≤ n) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1)
    (mix : tvRow (transition n ^ t) (fun _ ↦ 1 / (2 : ℝ) ^ n) (fun _ ↦ true) ≤ ε) :
    log ((n : ℝ) * (1 - ε) / (4 * ε)) / (2 * log ((n : ℝ) / (n - 1))) ≤ t ∧
      ((n : ℝ) - 1) / 2 * log ((n : ℝ) * (1 - ε) / (4 * ε)) ≤ t := by
  have hn0 : 0 < n := by omega
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n : ℝ) := by positivity
  have pos1 : 0 < (n : ℝ) - 1 := by linarith
  obtain ⟨ev, j⟩ := cube_inputs hn0
  have half : 1 / 2 ≤ 1 - 1 / (n : ℝ) := by
    have := (div_le_div_iff₀ pos (by norm_num : (0 : ℝ) < 2)).mpr
      (show 1 * 2 ≤ 1 * (n : ℝ) by linarith); linarith
  have lt : 1 - 1 / (n : ℝ) < 1 := by have := one_div_pos.mpr pos; linarith
  have val : centeredWeight (n := n) (fun _ ↦ true) = (n : ℝ) / 2 := by simp [centeredWeight]
  have h := time_lower (transition_stochastic hn0) (fun _ ↦ by positivity) (cube_mass n)
    (cube_stationary hn0) ev half lt (by norm_num : (0 : ℝ) < 1 / 2) (fun x ↦ (j x).le)
    e0 e1 (x := fun _ ↦ true) (by rw [val]; positivity) mix
  rw [val, show (1 - (1 - 1 / (n : ℝ))) * ((n : ℝ) / 2) ^ 2 * (1 - ε) / (2 * (1 / 2) * ε) =
      (n : ℝ) * (1 - ε) / (4 * ε) by field_simp; ring] at h
  rw [show 1 / (1 - 1 / (n : ℝ)) = (n : ℝ) / ((n : ℝ) - 1) by field_simp] at h
  refine ⟨h, ?_⟩
  have one : 1 < (n : ℝ) / ((n : ℝ) - 1) := (one_lt_div pos1).mpr (by linarith)
  have logb := log_le_sub_one_of_pos (zero_lt_one.trans one)
  rw [show (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) by field_simp; ring] at logb
  rw [div_le_iff₀ (mul_pos (by norm_num) (log_pos one))] at h
  have le := mul_le_mul_of_nonneg_left logb (show 0 ≤ (t : ℝ) * 2 by positivity)
  rw [← mul_assoc] at h; have bound := h.trans le
  rw [← mul_div_assoc, mul_one, le_div_iff₀ pos1] at bound; linarith

/-- **Least all-start mixing time of the cube.** For $n\ge2$ and $0<\varepsilon<1$ the
least time at which every start is within $\varepsilon$ of uniform exists and obeys
Wilson's logarithmic lower bound. The least-time set is the one in the existing cube
coupling upper bound.

Source: Levin and Peres,
[§13.5, Example 13.32, pp. 193–194](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=209). -/
public theorem cube_least {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) :
    ∃ t : ℕ, IsLeast {s : ℕ | ∀ x, tvRow (transition n ^ s) (fun _ ↦ 1 / (2 : ℝ) ^ n) x ≤ ε} t ∧
      log ((n : ℝ) * (1 - ε) / (4 * ε)) / (2 * log ((n : ℝ) / (n - 1))) ≤ t := by
  obtain ⟨t, _, least⟩ := HypercubeRefresh.mixingTime_le (by omega : 0 < n) e0
  exact ⟨t, least, (cube_time hn e0 e1 (least.1 (fun _ ↦ true))).1⟩

/-- **Lower half of the hypercube mixing scale.** At fixed $0<\varepsilon<1$, for
every $a<1/2$ and all sufficiently large dimensions, any time at which the all-ones
start is within $\varepsilon$ of uniform is at least $a n\log n$. This is a lower
bound; it does not assume or assert a matching mixing upper bound.

Source: Levin and Peres,
[§13.5, Example 13.32, p. 194](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=210). -/
public theorem cube_lower_scale {ε a : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (ha : a < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      tvRow (transition n ^ t) (fun _ ↦ 1 / (2 : ℝ) ^ n) (fun _ ↦ true) ≤ ε →
        a * n * log n ≤ t := by
  let K := (1 - ε) / (4 * ε); have kpos : 0 < K := div_pos (sub_pos.mpr e1) (by positivity)
  have bn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := tendsto_inv_atTop_zero.comp bn
  have h2 := tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp bn)
  have h : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) / 2 * (1 + log K * (log n)⁻¹))
      atTop (𝓝 (1 / 2)) := by
    simpa [Function.comp_def] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).div_const 2).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add (h2.const_mul (log K)))
  filter_upwards [h.eventually_const_lt ha, eventually_ge_atTop 2] with n h hn
  intro t mixed; have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  apply le_trans _ (cube_time hn e0 e1 mixed).2
  have le := mul_le_mul_of_nonneg_right h.le (mul_pos np lp).le
  rw [show (n : ℝ) * (1 - ε) / (4 * ε) = (n : ℝ) * K by dsimp [K]; ring, log_mul np.ne' kpos.ne']
  calc a * n * log n = a * ((n : ℝ) * log n) := by ring
       _ ≤ _ := le
       _ = _ := by field_simp

end MathlibExt.Probability.WilsonMixing

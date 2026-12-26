/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Configuration.ConfigSpace
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Transfer-matrix solution of the Ising chain

The periodic-chain definitions and
`WantedExt.Analysis.IsingChainTransferMatrixWanted.ising_chain_transfer_matrix_solution`
express the finite-volume transfer-matrix identities and their thermodynamic consequences.

## Main definitions

* `WantedExt.Analysis.IsingChainTransferMatrixWanted.chainEnergy`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.chainZ`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.transferMatrix`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.lambdaPlus`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.lambdaMinus`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.freeEnergy`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.magnetization`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.gibbsAvg`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.reducedCoupling`.
* `WantedExt.Analysis.IsingChainTransferMatrixWanted.corrLength`.

## Main results

* `WantedExt.Analysis.IsingChainTransferMatrixWanted.ising_chain_transfer_matrix_solution`.

## References

M. E. Peskin, "Solution of the 1-Dimensional Ising Model", Physics 212 (Statistical
Mechanics) lecture notes, Stanford University, Eqs. (10)–(12), (20)–(26) and (32)–(38);
K. K. Likharev, _Essential Graduate Physics: Statistical Mechanics_, Sec. 4.5; E. Ising,
_Beitrag zur Theorie des Ferromagnetismus_, Zeitschrift für Physik 31 (1925), 253–258;
H. A. Kramers and G. H. Wannier, _Physical Review_ 60 (1941), 252–262; L. Susskind, The
Theoretical Minimum, Statistical Mechanics, lecture 9.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace WantedExt.Analysis.IsingChainTransferMatrixWanted

/-- **Energy of the periodic Ising chain.** The energy
`H_N(σ) = -J ∑_i σ_i σ_{i+1} - h ∑_i σ_i` of a periodic Ising chain of `N` spins, with indices
in `ZMod N` so `σ_{N+1} = σ_1`. For `N = 1` the bond term is `-J`, and for
`N = 2` the bond `σ_1 σ_2` is counted twice. -/
def chainEnergy (N : ℕ) [NeZero N] (J h : ℝ) (σ : StatMech.ConfigSpace (ZMod N)) : ℝ :=
  -J * ∑ i : ZMod N, StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1) -
    h * ∑ i : ZMod N, StatMech.Ising.spin σ i

/-- **Partition function of the periodic Ising chain.** `Z_N = ∑_σ e^{-β H_N(σ)}` over the
`2^N` spin configurations of the chain. -/
noncomputable def chainZ (N : ℕ) [NeZero N] (J β h : ℝ) : ℝ :=
  ∑ σ : StatMech.ConfigSpace (ZMod N), Real.exp (-β * chainEnergy N J h σ)

/-- **Transfer matrix of the Ising chain.** The symmetric `2 × 2` matrix with
`T_{s s'} = exp (β J s s' + ½ β h (s + s'))`, indexed by single spins `b, b' : Bool` with values
`s = StatMech.Ising.spin id b` (`1` for `true`, `-1` for `false`). -/
noncomputable def transferMatrix (β J h : ℝ) : Matrix Bool Bool ℝ := fun b b' =>
  Real.exp (β * J * StatMech.Ising.spin id b * StatMech.Ising.spin id b' +
    β * h * (StatMech.Ising.spin id b + StatMech.Ising.spin id b') / 2)

/-- **Larger eigenvalue of the Ising-chain transfer matrix.**
`λ₊ = e^{βJ} cosh(βh) + √(e^{2βJ} sinh²(βh) + e^{-2βJ})`. -/
noncomputable def lambdaPlus (β J h : ℝ) : ℝ :=
  Real.exp (β * J) * Real.cosh (β * h) +
    Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J))

/-- **Smaller eigenvalue of the Ising-chain transfer matrix.**
`λ₋ = e^{βJ} cosh(βh) - √(e^{2βJ} sinh²(βh) + e^{-2βJ})`. -/
noncomputable def lambdaMinus (β J h : ℝ) : ℝ :=
  Real.exp (β * J) * Real.cosh (β * h) -
    Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J))

/-- **Free energy per spin of the Ising chain.** `f(β, h) = -β⁻¹ ln λ₊`, as a function of the
pair `(β, h)`. -/
noncomputable def freeEnergy (J : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(p.1⁻¹ * Real.log (lambdaPlus p.1 J p.2))

/-- **Magnetization per spin of the Ising chain.**
`m(β, h) = sinh(βh) / √(sinh²(βh) + e^{-4βJ})`. -/
noncomputable def magnetization (J β h : ℝ) : ℝ :=
  Real.sinh (β * h) / Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J))

/-- **Gibbs average on the periodic Ising chain.** `⟨g⟩ = Z_N⁻¹ ∑_σ g(σ) e^{-β H_N(σ)}` of an
observable `g` on the chain. -/
noncomputable def gibbsAvg (N : ℕ) [NeZero N] (J β h : ℝ)
    (g : StatMech.ConfigSpace (ZMod N) → ℝ) : ℝ :=
  (∑ σ, g σ * Real.exp (-β * chainEnergy N J h σ)) / chainZ N J β h

/-- **Reduced coupling of the Ising chain.** `t = tanh(βJ)`, which governs the zero-field spin
correlations of the chain. -/
noncomputable def reducedCoupling (J β : ℝ) : ℝ := Real.tanh (β * J)

/-- **Correlation length of the Ising chain.** `-1 / ln |t|`, with `t = tanh(βJ)` the reduced
coupling. -/
noncomputable def corrLength (J β : ℝ) : ℝ := -1 / Real.log |Real.tanh (β * J)|

private lemma radicand_pos (β J h : ℝ) :
    0 < Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J) :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Real.exp_pos _)

private lemma lambda_dominance (β J h : ℝ) :
    |lambdaMinus β J h| < lambdaPlus β J h := by
  have ha : 0 < Real.exp (β * J) * Real.cosh (β * h) :=
    mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have hb := Real.sqrt_pos.mpr (radicand_pos β J h)
  unfold lambdaMinus lambdaPlus
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma lambda_pos (β J h : ℝ) : 0 < lambdaPlus β J h :=
  lt_of_le_of_lt (abs_nonneg _) (lambda_dominance β J h)

private lemma transfer_symmetric (β J h : ℝ) (b b' : Bool) :
    transferMatrix β J h b b' = transferMatrix β J h b' b := by
  unfold transferMatrix
  congr 1
  ring

private lemma magnetization_continuous (J β : ℝ) : Continuous (magnetization J β) := by
  have hs : Continuous (fun h : ℝ => Real.sinh (β * h)) :=
    Real.continuous_sinh.comp (continuous_const.mul continuous_id)
  apply hs.div ((hs.pow 2).add continuous_const).sqrt
  intro h
  exact ne_of_gt (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _)))

private lemma magnetization_zero (J β : ℝ) : magnetization J β 0 = 0 := by
  simp [magnetization]

private lemma corrLength_pos (J β : ℝ) (hβ : 0 < β) (hJ : J ≠ 0) :
    0 < corrLength J β := by
  have ht : Real.tanh (β * J) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (by simpa using mul_ne_zero (ne_of_gt hβ) hJ)
      (ne_of_gt (Real.cosh_pos _))
  exact div_pos_of_neg_of_neg (by norm_num) (Real.log_neg (abs_pos.mpr ht)
    (Real.abs_tanh_lt_one _))

private lemma transfer_ff (β J h : ℝ) :
    transferMatrix β J h false false = Real.exp (β * J - β * h) := by
  simp [transferMatrix, StatMech.Ising.spin]
  congr 1
  ring

private lemma transfer_tt (β J h : ℝ) :
    transferMatrix β J h true true = Real.exp (β * J + β * h) := by
  simp [transferMatrix, StatMech.Ising.spin]
  ring

private lemma transfer_ft (β J h : ℝ) :
    transferMatrix β J h false true = Real.exp (-β * J) := by
  simp [transferMatrix, StatMech.Ising.spin]

private lemma transfer_trace (β J h : ℝ) :
    Matrix.trace (transferMatrix β J h) = lambdaPlus β J h + lambdaMinus β J h := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_bool, transfer_ff, transfer_tt, lambdaPlus,
    lambdaMinus, Real.cosh_eq]
  rw [Real.exp_sub, Real.exp_add, Real.exp_neg]
  ring

private lemma transfer_det (β J h : ℝ) :
    lambdaPlus β J h * lambdaMinus β J h =
      transferMatrix β J h false false * transferMatrix β J h true true -
        transferMatrix β J h false true * transferMatrix β J h true false := by
  have hs := Real.sq_sqrt (radicand_pos β J h).le
  have hc := Real.cosh_sq_sub_sinh_sq (β * h)
  have he : Real.exp (β * J) ^ 2 = Real.exp (2 * β * J) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [transfer_ff, transfer_tt, transfer_ft, transfer_symmetric β J h true false,
    transfer_ft, ← Real.exp_add, ← Real.exp_add]
  have h1 : β * J - β * h + (β * J + β * h) = 2 * β * J := by ring
  have h2 : -β * J + -β * J = -2 * β * J := by ring
  rw [h1, h2, ← he]
  unfold lambdaPlus lambdaMinus
  nlinarith

private lemma bool_quadratic (A : Matrix Bool Bool ℝ) (u v : ℝ)
    (ht : Matrix.trace A = u + v)
    (hd : u * v = A false false * A true true - A false true * A true false) :
    A ^ 2 = (u + v) • A - (u * v) • (1 : Matrix Bool Bool ℝ) := by
  have ht' : A true true + A false false = u + v := by
    simpa [Matrix.trace, Fintype.sum_bool] using ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, ht'.symm, hd] <;> ring

private lemma trace_powers (A : Matrix Bool Bool ℝ) (u v : ℝ)
    (htr : Matrix.trace A = u + v)
    (hq : A ^ 2 = (u + v) • A - (u * v) • (1 : Matrix Bool Bool ℝ)) (n : ℕ) :
    Matrix.trace (A ^ n) = u ^ n + v ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [Matrix.trace]
  | one => simpa using htr
  | more n hn hn1 =>
    have hrec : A ^ (n + 2) = (u + v) • A ^ (n + 1) - (u * v) • A ^ n := by
      rw [pow_add, hq, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one,
        ← pow_succ]
    rw [hrec, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hn1, hn]
    simp only [smul_eq_mul, pow_succ]
    ring

private lemma transfer_trace_pow (β J h : ℝ) (N : ℕ) :
    Matrix.trace (transferMatrix β J h ^ N) = lambdaPlus β J h ^ N + lambdaMinus β J h ^ N :=
  trace_powers _ _ _ (transfer_trace β J h)
    (bool_quadratic _ _ _ (transfer_trace β J h) (transfer_det β J h)) N

private lemma chainZ_positive (N : ℕ) [NeZero N] (J β h : ℝ) : 0 < chainZ N J β h := by
  unfold chainZ
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma gibbs_same_site (N : ℕ) [NeZero N] (J β h : ℝ) (i : ZMod N) :
    gibbsAvg N J β h (fun σ => StatMech.Ising.spin σ i * StatMech.Ising.spin σ i) = 1 := by
  simp only [gibbsAvg, StatMech.Ising.spin_sq, one_mul]
  exact div_self (ne_of_gt (chainZ_positive N J β h))

private lemma correlation_denominator (N : ℕ) [NeZero N] (J β : ℝ) :
    1 + reducedCoupling J β ^ N ≠ 0 := by
  have ht : |reducedCoupling J β ^ N| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one (β * J)) (NeZero.ne N)
  have hlo := (abs_lt.mp ht).1
  linarith

private lemma boltzmann_product (N : ℕ) [NeZero N] (J β h : ℝ)
    (σ : StatMech.ConfigSpace (ZMod N)) :
    Real.exp (-β * chainEnergy N J h σ) =
      ∏ i : ZMod N, transferMatrix β J h (σ i) (σ (i + 1)) := by
  have hshift : (∑ i : ZMod N, StatMech.Ising.spin σ (i + 1)) =
      ∑ i : ZMod N, StatMech.Ising.spin σ i :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
  change Real.exp (-β * chainEnergy N J h σ) = ∏ i : ZMod N,
    Real.exp (β * J * StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1) +
      β * h * (StatMech.Ising.spin σ i + StatMech.Ising.spin σ (i + 1)) / 2)
  rw [← Real.exp_sum]
  congr 1
  simp only [chainEnergy, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_assoc]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [hshift]
  ring

private lemma lambda_factor (β J h : ℝ) :
    lambdaPlus β J h = Real.exp (β * J) *
      (Real.cosh (β * h) + Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J))) := by
  have he2 : Real.exp (2 * β * J) = Real.exp (β * J) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have he4 : Real.exp (-2 * β * J) = Real.exp (β * J) ^ 2 * Real.exp (-4 * β * J) := by
    rw [← he2, ← Real.exp_add]
    congr 1
    ring
  unfold lambdaPlus
  rw [he2, he4, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le]
  ring

private lemma sqrt_analytic (x : ℝ) (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have heq : Real.sqrt =ᶠ[𝓝 x] fun y => Real.exp (Real.log y / 2) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [← Real.log_sqrt hy.le, Real.exp_log (Real.sqrt_pos.mpr hy)]
  have ha : AnalyticAt ℝ (fun y : ℝ => Real.exp (Real.log y / 2)) x :=
    (((analyticAt_log hx).div analyticAt_const (by norm_num)).rexp')
  exact ha.congr heq.symm

private lemma lambda_analytic (J : ℝ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => lambdaPlus q.1 J q.2) p := by
  have hf : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) p := analyticAt_fst
  have hg : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) p := analyticAt_snd
  have hs : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.sinh (q.1 * q.2)) p :=
    (Real.analyticAt_sinh (x := p.1 * p.2)).comp (f := fun q : ℝ × ℝ => q.1 * q.2)
      (hf.mul hg)
  have hc : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.cosh (q.1 * q.2)) p :=
    (Real.analyticAt_cosh (x := p.1 * p.2)).comp (f := fun q : ℝ × ℝ => q.1 * q.2)
      (hf.mul hg)
  have he : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.exp (q.1 * J)) p :=
    (hf.mul (analyticAt_const (v := J))).rexp'
  have hr : AnalyticAt ℝ (fun q : ℝ × ℝ =>
      Real.exp (2 * q.1 * J) * Real.sinh (q.1 * q.2) ^ 2 + Real.exp (-2 * q.1 * J)) p :=
    (((analyticAt_const.mul hf).mul analyticAt_const).rexp'.mul (hs.pow 2)).add
      (((analyticAt_const.mul hf).mul analyticAt_const).rexp')
  exact (he.mul hc).add ((sqrt_analytic _ (radicand_pos p.1 J p.2)).comp
    (f := fun q : ℝ × ℝ => Real.exp (2 * q.1 * J) * Real.sinh (q.1 * q.2) ^ 2 +
      Real.exp (-2 * q.1 * J)) hr)

private lemma freeEnergy_analytic (J : ℝ) :
    AnalyticOn ℝ (freeEnergy J) (Set.prod (Set.Ioi 0) Set.univ) := by
  intro p hp
  have hf : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) p := analyticAt_fst
  exact ((hf.inv (ne_of_gt hp.1)).mul
    ((analyticAt_log (lambda_pos p.1 J p.2)).comp
      (f := fun q : ℝ × ℝ => lambdaPlus q.1 J q.2) (lambda_analytic J p))).neg.analyticWithinAt

private lemma zero_field_correlation_limit (t : ℝ) (ht : |t| < 1) (r : ℕ) :
    Tendsto (fun n : ℕ => (t ^ r + t ^ (n + 1 - r)) / (1 + t ^ (n + 1)))
      atTop (𝓝 (t ^ r)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht
  have hn : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hnr : Tendsto (fun n : ℕ => n + 1 - r) atTop atTop :=
    (tendsto_sub_atTop_nat r).comp hn
  have hlim := ((tendsto_const_nhds (x := t ^ r)).add (hp.comp hnr)).div
    (tendsto_const_nhds.add (hp.comp hn)) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  convert hlim using 1
  · ext n
    rfl
  · simp only [add_zero, div_one]

private noncomputable def pathWeight (A : Matrix Bool Bool ℝ) :
    (n : ℕ) → Bool → Bool → (Fin n → Bool) → ℝ
  | 0, a, b, _ => A a b
  | n + 1, a, b, σ => A a (σ 0) * pathWeight A n (σ 0) b (Fin.tail σ)

private lemma path_sum (A : Matrix Bool Bool ℝ) (n : ℕ) (a b : Bool) :
    (∑ σ : Fin n → Bool, pathWeight A n a b σ) = (A ^ (n + 1)) a b := by
  induction n generalizing a b with
  | zero => simp [pathWeight]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, pathWeight, Fin.cons_zero,
      Fin.tail_cons, Fintype.sum_prod_type, ← Finset.mul_sum, ih, pow_succ', Matrix.mul_apply]

private lemma path_product (A : Matrix Bool Bool ℝ) (n : ℕ) (a b : Bool)
    (σ : Fin n → Bool) :
    pathWeight A n a b σ = ∏ i : Fin (n + 1),
      A (Fin.cons (α := fun _ => Bool) a σ i) (Fin.snoc (α := fun _ => Bool) σ b i) := by
  induction n generalizing a b with
  | zero => simp [pathWeight, Fin.snoc_zero]
  | succ n ih =>
    rw [pathWeight, ih, Fin.prod_univ_succ (fun i : Fin (n + 2) =>
      A (Fin.cons (α := fun _ => Bool) a σ i) (Fin.snoc (α := fun _ => Bool) σ b i))]
    simp only [Fin.cons_zero, Fin.snoc_apply_zero, Fin.cons_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    · exact congrArg (fun f : Fin (n + 1) → Bool => f i) (Fin.cons_self_tail σ)
    · change Fin.snoc (α := fun _ => Bool) (Fin.tail σ) b i =
        Fin.snoc (α := fun _ => Bool) σ b i.succ
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.tail]

private lemma periodic_next (n : ℕ) (σ : Fin n → Bool) (a : Bool) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => Bool) σ a i = Fin.cons (α := fun _ => Bool) a σ (i + 1) := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [Fin.snoc_castSucc]
    have hj : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      simp
    rw [hj, Fin.cons_succ]

private lemma trace_cycle (A : Matrix Bool Bool ℝ) (n : ℕ) :
    (∑ σ : Fin (n + 1) → Bool, ∏ i : Fin (n + 1), A (σ i) (σ (i + 1))) =
      Matrix.trace (A ^ (n + 1)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  have hp (a : Bool) (σ : Fin n → Bool) :
      (∏ i : Fin (n + 1), A (Fin.cons (α := fun _ => Bool) a σ i)
        (Fin.cons (α := fun _ => Bool) a σ (i + 1))) =
        pathWeight A n a a σ := by
    rw [path_product]
    simp only [periodic_next]
  simp_rw [hp, path_sum]
  rfl

private lemma partition_trace (N : ℕ) [NeZero N] (hN : 1 ≤ N) (J β h : ℝ) :
    chainZ N J β h = Matrix.trace (transferMatrix β J h ^ N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp_rw [chainZ, boltzmann_product]
  exact trace_cycle (transferMatrix β J h) n

private lemma magnetization_deriv (J β h : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun h' => freeEnergy J (β, h')) (-(magnetization J β h)) h := by
  let s := Real.sinh (β * h)
  let c := Real.cosh (β * h)
  let d := Real.sqrt (s ^ 2 + Real.exp (-4 * β * J))
  have hrad : 0 < s ^ 2 + Real.exp (-4 * β * J) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _)
  have hd : d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
  have hcd : c + d ≠ 0 := ne_of_gt (add_pos (Real.cosh_pos _) (Real.sqrt_pos.mpr hrad))
  have hs : HasDerivAt (fun x : ℝ => Real.sinh (β * x)) (c * β) h :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id h).const_mul β).sinh
  have hc : HasDerivAt (fun x : ℝ => Real.cosh (β * x)) (s * β) h :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id h).const_mul β).cosh
  have hr : HasDerivAt (fun x : ℝ => Real.sqrt
      (Real.sinh (β * x) ^ 2 + Real.exp (-4 * β * J))) (2 * s * (c * β) / (2 * d)) h :=
    by simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((hs.pow 2).add_const _).sqrt (ne_of_gt hrad)
  have hl : HasDerivAt (fun x : ℝ => Real.log (lambdaPlus β J x))
      ((Real.exp (β * J) * (s * β + 2 * s * (c * β) / (2 * d))) /
        (Real.exp (β * J) * (c + d))) h := by
    simp_rw [lambda_factor]
    exact ((hc.add hr).const_mul _).log (mul_ne_zero (ne_of_gt (Real.exp_pos _)) hcd)
  have hder := (hl.const_mul β⁻¹).neg
  have heq : - (β⁻¹ * ((Real.exp (β * J) * (s * β + 2 * s * (c * β) / (2 * d))) /
      (Real.exp (β * J) * (c + d)))) = -(s / d) := by
    field_simp [hd, hcd, ne_of_gt hβ, ne_of_gt (Real.exp_pos (β * J))]
    ring
  rw [heq] at hder
  convert hder using 1
  · ext x
    rfl
  · rfl

private lemma cycle_bonds (n : ℕ) (σ : StatMech.ConfigSpace (Fin (n + 3))) :
    (∑ i : Fin (n + 3), StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1)) =
      ∑ e ∈ (SimpleGraph.cycleGraph (n + 3)).edgeFinset, StatMech.Ising.bond σ e := by
  classical
  apply Finset.sum_bij (fun i _ => s(i, i + 1))
  · intro i _
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]
    exact Or.inr (by abel)
  · intro i _ j _ hij
    rcases Sym2.eq_iff.mp hij with h | h
    · exact h.1
    · have h2 : (2 : Fin (n + 3)) = 0 := by
        have := h.2
        rw [h.1] at this
        apply add_left_cancel (a := j)
        calc
          j + 2 = (j + 1) + 1 := by abel
          _ = j := this
          _ = j + 0 := (add_zero _).symm
      have hne : (2 : Fin (n + 3)) ≠ 0 := by
        intro he
        have hv := congrArg Fin.val he
        norm_num [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at hv
      exact False.elim (hne h2)
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj := (SimpleGraph.mem_edgeFinset.mp he)
      change (SimpleGraph.cycleGraph (n + 3)).Adj u v at hadj
      rcases SimpleGraph.cycleGraph_adj.mp hadj with huv | hvu
      · refine ⟨v, Finset.mem_univ _, ?_⟩
        rw [sub_eq_iff_eq_add'] at huv
        rw [← huv, Sym2.eq_swap]
      · refine ⟨u, Finset.mem_univ _, ?_⟩
        rw [sub_eq_iff_eq_add'] at hvu
        rw [← hvu]
  · intro i _
    rfl

private lemma cycle_energy (n : ℕ) (h : ℝ) (σ : StatMech.ConfigSpace (Fin (n + 3))) :
    chainEnergy (n + 3) 1 h σ =
      StatMech.Ising.hamiltonian (SimpleGraph.cycleGraph (n + 3)) h σ := by
  simp only [chainEnergy, StatMech.Ising.hamiltonian, neg_mul, one_mul]
  exact congrArg (fun energy : ℝ => -energy - h * ∑ i : Fin (n + 3), StatMech.Ising.spin σ i)
    (cycle_bonds n σ)

private lemma cycle_partition (n : ℕ) (h β : ℝ) :
    chainZ (n + 3) 1 β h = StatMech.Ising.isingZ (SimpleGraph.cycleGraph (n + 3)) β h := by
  simp only [chainZ, StatMech.Ising.isingZ, StatMech.Ising.isingWeight]
  apply Finset.sum_congr rfl
  intro σ _
  exact congrArg (fun energy : ℝ => Real.exp (-β * energy)) (cycle_energy n h σ)

private lemma eigenvalue_freeEnergy_limit (u v β : ℝ) (hu : 0 < u) (hv : |v| < u)
    (hβ : 0 < β) :
    Tendsto (fun n : ℕ => -((β * (n + 1))⁻¹ * Real.log (u ^ (n + 1) + v ^ (n + 1))))
      atTop (𝓝 (-(β⁻¹ * Real.log u))) := by
  let t := v / u
  have hu0 := ne_of_gt hu
  have ht : |t| < 1 := by
    dsimp [t]
    rw [abs_div, abs_of_pos hu]
    exact (div_lt_one hu).mpr hv
  have hn : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hp : Tendsto (fun n : ℕ => t ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht).comp hn
  have ha : Tendsto (fun n : ℕ => 1 + t ^ (n + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hp
  have hl : Tendsto (fun n : ℕ => Real.log (1 + t ^ (n + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ha
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn
  have heq (n : ℕ) :
      -((β * (n + 1))⁻¹ * Real.log (u ^ (n + 1) + v ^ (n + 1))) =
        -(β⁻¹ * Real.log u) - β⁻¹ * (((n : ℝ) + 1)⁻¹ * Real.log (1 + t ^ (n + 1))) := by
    have ht' : 0 < 1 + t ^ (n + 1) := by
      have hpow : |t ^ (n + 1)| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) ht (Nat.succ_ne_zero n)
      linarith [(abs_lt.mp hpow).1]
    have hf : u ^ (n + 1) + v ^ (n + 1) = u ^ (n + 1) * (1 + t ^ (n + 1)) := by
      dsimp [t]
      rw [div_pow]
      field_simp
    rw [hf, Real.log_mul (pow_ne_zero _ hu0) (ne_of_gt ht'), Real.log_pow]
    push_cast
    field_simp
    ring
  have hlim := (tendsto_const_nhds (x := -(β⁻¹ * Real.log u))).sub
    ((tendsto_const_nhds (x := β⁻¹)).mul (hi.mul hl))
  convert hlim using 1
  · ext n
    exact heq n
  · simp

private lemma marked_path_sum (A : Matrix Bool Bool ℝ) (n : ℕ) (r : Fin n) (a b : Bool) :
    (∑ σ : Fin n → Bool, StatMech.Ising.spin σ r * pathWeight A n a b σ) =
      ∑ c : Bool, (A ^ (r.val + 1)) a c * StatMech.Ising.spin id c *
        (A ^ (n - r.val)) c b := by
  induction n generalizing a b with
  | zero => exact r.elim0
  | succ n ih =>
    induction r using Fin.cases with
    | zero =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
      simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.val_zero,
        Nat.zero_add, Nat.sub_zero, pow_one]
      change (∑ c : Bool, ∑ σ : Fin n → Bool,
        StatMech.Ising.spin id c * (A a c * pathWeight A n c b σ)) = _
      simp_rw [← mul_assoc, ← Finset.mul_sum, path_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    | succ r =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
      simp only [Fin.consEquiv_apply, Fintype.sum_prod_type,
        Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      change (∑ c : Bool, ∑ σ : Fin n → Bool,
        StatMech.Ising.spin σ r * (A a c * pathWeight A n c b σ)) = _
      have hf (c : Bool) (σ : Fin n → Bool) :
          StatMech.Ising.spin σ r * (A a c * pathWeight A n c b σ) =
            A a c * (StatMech.Ising.spin σ r * pathWeight A n c b σ) := by ring
      simp_rw [hf, ← Finset.mul_sum]
      simp_rw [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      have hpow : (A ^ (r.val + 1 + 1)) a c =
          ∑ d : Bool, A a d * (A ^ (r.val + 1)) d c := by
        rw [pow_succ', Matrix.mul_apply]
      rw [hpow]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring

private lemma zero_matrix_power (β J : ℝ) (n : ℕ) (a b : Bool) :
    (transferMatrix β J 0 ^ n) a b =
      ((Real.exp (β * J) + Real.exp (-β * J)) ^ n +
        StatMech.Ising.spin id a * StatMech.Ising.spin id b *
          (Real.exp (β * J) - Real.exp (-β * J)) ^ n) / 2 := by
  induction n generalizing a b with
  | zero =>
    cases a <;> cases b <;> norm_num [StatMech.Ising.spin]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [Fintype.sum_bool, ih]
    cases a <;> cases b <;>
      simp [transferMatrix, StatMech.Ising.spin, pow_succ] <;> ring

private lemma marked_cycle_sum (A : Matrix Bool Bool ℝ) (n : ℕ) (r : Fin (n + 1)) :
    (∑ σ : Fin (n + 2) → Bool, StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ r.succ *
      ∏ i : Fin (n + 2), A (σ i) (σ (i + 1))) =
      ∑ a : Bool, ∑ c : Bool, StatMech.Ising.spin id a * StatMech.Ising.spin id c *
        (A ^ (r.val + 1)) a c * (A ^ (n + 1 - r.val)) c a := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Bool)).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
  have hp (a : Bool) (σ : Fin (n + 1) → Bool) :
      (∏ i : Fin (n + 2), A (Fin.cons (α := fun _ => Bool) a σ i)
        (Fin.cons (α := fun _ => Bool) a σ (i + 1))) = pathWeight A (n + 1) a a σ := by
    rw [path_product]
    simp only [periodic_next]
  change (∑ a : Bool, ∑ σ : Fin (n + 1) → Bool, StatMech.Ising.spin id a *
    StatMech.Ising.spin σ r * ∏ i : Fin (n + 2),
      A (Fin.cons (α := fun _ => Bool) a σ i) (Fin.cons (α := fun _ => Bool) a σ (i + 1))) = _
  simp_rw [hp, mul_assoc, ← Finset.mul_sum, marked_path_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

private lemma zero_marked_cycle (β J : ℝ) (n : ℕ) (r : Fin (n + 1)) :
    (∑ σ : Fin (n + 2) → Bool, StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ r.succ *
      ∏ i : Fin (n + 2), transferMatrix β J 0 (σ i) (σ (i + 1))) =
      (Real.exp (β * J) + Real.exp (-β * J)) ^ (r.val + 1) *
        (Real.exp (β * J) - Real.exp (-β * J)) ^ (n + 1 - r.val) +
      (Real.exp (β * J) - Real.exp (-β * J)) ^ (r.val + 1) *
        (Real.exp (β * J) + Real.exp (-β * J)) ^ (n + 1 - r.val) := by
  rw [marked_cycle_sum]
  simp only [Fintype.sum_bool, zero_matrix_power, StatMech.Ising.spin, id_eq,
    Bool.false_eq_true, ite_false, ite_true]
  ring

private lemma zero_partition (N : ℕ) [NeZero N] (hN : 1 ≤ N) (J β : ℝ) :
    chainZ N J β 0 = (Real.exp (β * J) + Real.exp (-β * J)) ^ N *
      (1 + reducedCoupling J β ^ N) := by
  rw [partition_trace N hN J β 0]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_bool, zero_matrix_power,
    StatMech.Ising.spin, id_eq, Bool.false_eq_true, ite_false, ite_true]
  rw [reducedCoupling, Real.tanh_eq, div_pow]
  have hu : Real.exp (β * J) + Real.exp (-β * J) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  field_simp
  ring

private lemma correlation_translation (N : ℕ) [NeZero N] (J β : ℝ) (i : ZMod N) (r : ℕ) :
    gibbsAvg N J β 0 (fun σ => StatMech.Ising.spin σ i *
      StatMech.Ising.spin σ (i + (r : ZMod N))) =
    gibbsAvg N J β 0 (fun σ => StatMech.Ising.spin σ 0 *
      StatMech.Ising.spin σ (r : ZMod N)) := by
  let e := Equiv.arrowCongr (Equiv.addRight (-i)) (Equiv.refl Bool)
  unfold gibbsAvg
  congr 1
  apply Fintype.sum_equiv e
  intro σ
  have he (j : ZMod N) : e σ j = σ (j + i) := by
    simp [e, Equiv.arrowCongr, Equiv.addRight]
  have hw : Real.exp (-β * chainEnergy N J 0 (e σ)) =
      Real.exp (-β * chainEnergy N J 0 σ) := by
    rw [boltzmann_product, boltzmann_product]
    apply Fintype.prod_equiv (Equiv.addRight i)
    intro j
    simp only [he]
    congr 2
    change (j + 1) + i = (j + i) + 1
    abel
  rw [hw]
  have hs (j : ZMod N) : StatMech.Ising.spin (e σ) j = StatMech.Ising.spin σ (j + i) := by
    simp only [StatMech.Ising.spin, he]
  simp only [hs, add_zero, add_comm]

private lemma finite_correlation (N : ℕ) [NeZero N] (hN : 1 ≤ N) (J β : ℝ)
    (i : ZMod N) (r : ℕ) (hr : r ≤ N) :
    gibbsAvg N J β 0 (fun σ => StatMech.Ising.spin σ i *
      StatMech.Ising.spin σ (i + (r : ZMod N))) =
      (reducedCoupling J β ^ r + reducedCoupling J β ^ (N - r)) /
        (1 + reducedCoupling J β ^ N) := by
  by_cases hr0 : r = 0
  · subst r
    simp only [Nat.cast_zero, add_zero, gibbs_same_site, pow_zero, Nat.sub_zero]
    exact (div_self (correlation_denominator N J β)).symm
  by_cases hrN : r = N
  · subst r
    simp only [ZMod.natCast_self, add_zero, gibbs_same_site, Nat.sub_self, pow_zero]
    rw [add_comm, div_self (correlation_denominator N J β)]
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hrlt : r < N := lt_of_le_of_ne hr hrN
  rw [correlation_translation]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  let j : Fin (n + 1) := ⟨k, by omega⟩
  have hj : ((k + 1 : ℕ) : ZMod (n + 2)) = j.succ := by
    change Fin.ofNat (n + 2) (k + 1) = j.succ
    apply Fin.ext
    simp only [Fin.val_ofNat, Fin.val_succ, j]
    exact Nat.mod_eq_of_lt (by omega)
  rw [gibbsAvg, zero_partition (n + 2) hN J β]
  simp_rw [boltzmann_product, hj]
  have hn := zero_marked_cycle β J n j
  change (∑ σ : Fin (n + 2) → Bool, StatMech.Ising.spin σ 0 *
      StatMech.Ising.spin σ j.succ * ∏ i : Fin (n + 2),
        transferMatrix β J 0 (σ i) (σ (i + 1))) / _ = _
  rw [hn]
  have hexp : n + 2 - (k + 1) = n + 1 - k := by omega
  simp only [j, hexp]
  rw [reducedCoupling, Real.tanh_eq, div_pow, div_pow, div_pow]
  have hu : Real.exp (β * J) + Real.exp (-β * J) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  field_simp
  have hpow : (Real.exp (β * J) + Real.exp (-β * J)) ^ (n + 2) =
      (Real.exp (β * J) + Real.exp (-β * J)) ^ (k + 1) *
        (Real.exp (β * J) + Real.exp (-β * J)) ^ (n + 1 - k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [neg_mul] at hpow
  rw [hpow]
  ring

/-- **Transfer-matrix solution of the periodic Ising chain.** For `N ≥ 1` spins on the
periodic chain (sites `ZMod N`, with `σ_{N+1} = σ_1`), coupling `J`, field `h` and inverse
temperature `β > 0`, let `H_N(σ) = -J ∑_i σ_i σ_{i+1} - h ∑_i σ_i` be `chainEnergy` (so the
bond term is `-J` for `N = 1` and counts `σ_1 σ_2` twice for `N = 2`) with partition function
`Z_N = chainZ`. Let `T = transferMatrix` be the symmetric `2 × 2` transfer matrix with
`T_{s s'} = exp (β J s s' + ½ β h (s + s'))`, and `λ± = lambdaPlus/lambdaMinus` its eigenvalues.

* `Z_N = tr T^N = λ₊^N + λ₋^N`, and `λ₊ > |λ₋| ≥ 0`.
* The free energy per spin `f(β, h) = -lim_{N → ∞} (βN)⁻¹ ln Z_N` exists and equals
  `-β⁻¹ ln λ₊` (`freeEnergy`); it is real-analytic on `(0, ∞) × ℝ`, so the chain has no phase
  transition.
* The magnetization per spin `m = -∂f/∂h` is `magnetization`, i.e.
  `sinh(βh) / √(sinh²(βh) + e^{-4βJ})`, continuous in `h` with `m(β, 0) = 0` for every
  `β > 0` and either sign of `J`: there is no spontaneous magnetization.
* At `h = 0`, with `t = tanh(βJ)`, the spin correlations are
  `⟨σ_i σ_{i+r}⟩_N = (t^r + t^{N-r}) / (1 + t^N)` for `0 ≤ r ≤ N`, tending to `t^r` as
  `N → ∞`; for `J ≠ 0` the correlation length `-1 / ln |t|` (`corrLength`) is positive, hence
  finite, at every `β > 0`.
* For `3 ≤ N` at unit coupling, `chainEnergy` and `chainZ` agree with
  `StatMech.Ising.hamiltonian` and `StatMech.Ising.isingZ` on Mathlib's `N`-cycle graph
  `SimpleGraph.cycleGraph N`, whose vertex type `Fin N` is `ZMod N` for `N ≥ 1`.

Sources: M. E. Peskin, "Solution of the 1-Dimensional Ising Model", Physics 212 (Statistical
Mechanics) lecture notes, Stanford University, Eqs. (10)–(12), (20)–(26) and (32)–(38);
K. K. Likharev, _Essential Graduate Physics: Statistical Mechanics_, Sec. 4.5; E. Ising,
_Beitrag zur Theorie des Ferromagnetismus_, Zeitschrift für Physik 31 (1925), 253–258;
H. A. Kramers and G. H. Wannier, _Physical Review_ 60 (1941), 252–262; L. Susskind, The
Theoretical Minimum, Statistical Mechanics, lecture 9. -/
public theorem ising_chain_transfer_matrix_solution :
    (∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (J h β : ℝ), 0 < β →
      chainZ N J β h = Matrix.trace (transferMatrix β J h ^ N) ∧
      Matrix.trace (transferMatrix β J h ^ N) =
        lambdaPlus β J h ^ N + lambdaMinus β J h ^ N ∧
      (∀ b b' : Bool, transferMatrix β J h b b' = transferMatrix β J h b' b) ∧
      |lambdaMinus β J h| < lambdaPlus β J h ∧
      0 ≤ |lambdaMinus β J h| ∧
      (∀ (i : ZMod N) (r : ℕ), r ≤ N →
        gibbsAvg N J β 0 (fun σ => StatMech.Ising.spin σ i *
          StatMech.Ising.spin σ (i + (r : ZMod N))) =
          (reducedCoupling J β ^ r + reducedCoupling J β ^ (N - r)) /
            (1 + reducedCoupling J β ^ N))) ∧
    (∀ (n : ℕ) (h β : ℝ),
      (∀ σ : StatMech.ConfigSpace (Fin (n + 3)), chainEnergy (n + 3) 1 h σ =
        StatMech.Ising.hamiltonian (SimpleGraph.cycleGraph (n + 3)) h σ) ∧
      chainZ (n + 3) 1 β h = StatMech.Ising.isingZ (SimpleGraph.cycleGraph (n + 3)) β h) ∧
    (∀ (J h β : ℝ), 0 < β →
      Tendsto (fun n : ℕ => -((β * (n + 1))⁻¹ * Real.log (chainZ (n + 1) J β h)))
        atTop (𝓝 (freeEnergy J (β, h))) ∧
      AnalyticOn ℝ (freeEnergy J) (Set.prod (Set.Ioi 0) Set.univ) ∧
      HasDerivAt (fun h' => freeEnergy J (β, h')) (-(magnetization J β h)) h ∧
      Continuous (magnetization J β) ∧
      magnetization J β 0 = 0 ∧
      (∀ r : ℕ, Tendsto (fun n : ℕ => gibbsAvg (n + 1) J β 0
        (fun σ => StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (0 + (r : ZMod (n + 1)))))
        atTop (𝓝 (reducedCoupling J β ^ r))) ∧
      (J ≠ 0 → 0 < corrLength J β))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro N _ hN J h β hβ
    exact ⟨partition_trace N hN J β h, transfer_trace_pow β J h N,
      transfer_symmetric β J h, lambda_dominance β J h, abs_nonneg _,
      fun i r hr => finite_correlation N hN J β i r hr⟩
  · intro n h β
    exact ⟨cycle_energy n h, cycle_partition n h β⟩
  · intro J h β hβ
    refine ⟨?_, freeEnergy_analytic J, magnetization_deriv J β h hβ,
      magnetization_continuous J β, magnetization_zero J β, ?_, corrLength_pos J β hβ⟩
    · have hlim := eigenvalue_freeEnergy_limit _ _ β (lambda_pos β J h)
        (lambda_dominance β J h) hβ
      convert hlim using 1
      · ext n
        rw [partition_trace (n + 1) (by omega) J β h, transfer_trace_pow]
      · rfl
    · intro r
      apply (zero_field_correlation_limit (reducedCoupling J β)
        (Real.abs_tanh_lt_one _) r).congr'
      filter_upwards [eventually_ge_atTop r] with n hn
      exact (finite_correlation (n + 1) (by omega) J β 0 r (by omega)).symm

end WantedExt.Analysis.IsingChainTransferMatrixWanted

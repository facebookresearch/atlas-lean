/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.MinMax
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed
import MathlibExt.Dynamics.Ergodic.KingmanSigned

/-!
# The Furstenberg–Kesten theorem: almost-sure growth rate of random matrix products

Let `X_0, X_1, …` be a stationary sequence of random `d × d` matrices (i.i.d. in the common
special case), written as `X_k = X ∘ T^k` for a measure-preserving map `T` of a probability
space, and assume `E log⁺ ‖X_0‖ < ∞`. Furstenberg and Kesten (1960) proved that
`(1/n) log ‖X_{n-1} ⋯ X_0‖` converges almost surely to a limit `γ ∈ [-∞, ∞)`, which is almost
surely constant when `T` is ergodic. For population projection matrices `γ = log λ_s` is the
stochastic growth rate (Cohen 1982, Theorem 4.1(v)). The logarithm is taken in `EReal` so that
a zero product has logarithm `-∞`; the norm is the `ℓ∞` operator norm, which is
submultiplicative (the limit does not depend on the choice of norm).

The proof applies Kingman's subadditive ergodic theorem
(`StatMech.KingmanSigned.kingman_ae_general`) to the truncated real cocycles
`n ↦ log max ‖X_{n-1} ⋯ X_0‖ (exp (-M * n))`, one for each `M : ℕ`, and combines the
resulting real limits into the `EReal` limit `γ = ⨅ M, γ^M`. Each truncated limit is
`T`-invariant (`StatMech.KingmanAE.kingmanLimit_comp_ae`), hence almost surely constant when
`T` is ergodic.

## Main definitions

* `orbitProduct T X n ω`: the product `X(T^{n-1} ω) ⋯ X(ω)` along the orbit of `ω`.
* `logNormProduct T X n ω`: `log ‖X_{n-1} ⋯ X_0‖` in `EReal` (`-∞` for a zero product).

## Main results

* `furstenberg_kesten`: the Furstenberg–Kesten theorem stated above.

## References

Sources: H. Furstenberg and H. Kesten, "Products of random matrices", Ann. Math. Statist. 31
(1960) 457–469; A. Karlsson, "Ergodic theorems for noncommuting random products", lecture
notes, §1.5; J. E. Cohen, "Multiregional age-structured populations with changing rates: weak
and stochastic ergodic theorems" (1982), Theorem 4.1(v), p. 494.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.FurstenbergKestenWanted

open MeasureTheory Filter Topology
open scoped ENNReal

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The product `X(T^{n-1} ω) ⋯ X(T ω) X(ω)` of the matrices along the orbit of `ω`
(the identity for `n = 0`). -/
def orbitProduct (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | n + 1, ω => X (T^[n] ω) * orbitProduct T X n ω

/-- `log ‖X_{n-1} ⋯ X_0‖` in `EReal` (equal to `-∞` when the product is zero), for the `ℓ∞`
operator norm. -/
noncomputable def logNormProduct (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (ω : Ω) : EReal :=
  ENNReal.log (‖orbitProduct T X n ω‖₊ : ℝ≥0∞)

omit [MeasurableSpace Ω] in
/-- The empty product is the identity matrix. -/
private theorem orbitProduct_zero (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (ω : Ω) : orbitProduct T X 0 ω = 1 :=
  rfl

omit [MeasurableSpace Ω] in
/-- The successor case of `orbitProduct`. -/
private theorem orbitProduct_succ (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (n : ℕ) (ω : Ω) :
    orbitProduct T X (n + 1) ω = X (T^[n] ω) * orbitProduct T X n ω :=
  rfl

omit [MeasurableSpace Ω] in
/-- Splitting an orbit product: the product over `m + n` steps is the product over the last
`n` steps (starting from `T^[m] ω`) times the product over the first `m` steps. -/
private theorem orbitProduct_add (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (m n : ℕ) (ω : Ω) :
    orbitProduct T X (m + n) ω =
      orbitProduct T X n (T^[m] ω) * orbitProduct T X m ω := by
  induction n generalizing ω with
  | zero => simp [orbitProduct_zero]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, orbitProduct_succ, ih,
      show T^[m + n] ω = T^[n] (T^[m] ω) by rw [add_comm m n, Function.iterate_add_apply],
      orbitProduct_succ, mul_assoc]

/-- Entries of orbit products are measurable. -/
private theorem measurable_orbitProduct_entry (T : Ω → Ω)
    (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hTm : Measurable T)
    (hX : ∀ i j, Measurable (fun ω => X ω i j)) (n : ℕ) (i j : Fin d) :
    Measurable (fun ω => orbitProduct T X n ω i j) := by
  revert i j
  induction n with
  | zero =>
    intro i j
    have : (fun ω => orbitProduct T X 0 ω i j) = fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
      funext fun ω => by rw [orbitProduct_zero]
    rw [this]
    exact measurable_const
  | succ n ih =>
    intro i j
    have hmul : (fun ω => orbitProduct T X (n + 1) ω i j) =
        fun ω => ∑ k, (X (T^[n] ω) i k * orbitProduct T X n ω k j) := by
      funext ω
      rw [orbitProduct_succ, Matrix.mul_apply]
    rw [hmul]
    exact Finset.measurable_sum _ fun k _ =>
      ((hX i k).comp (hTm.iterate n)).mul (ih k j)

/-- Orbit products are measurable as matrix-valued functions. -/
private theorem measurable_orbitProduct (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hTm : Measurable T) (hX : ∀ i j, Measurable (fun ω => X ω i j)) (n : ℕ) :
    Measurable (fun ω => orbitProduct T X n ω) :=
  Measurable.of_eval_matrix _ fun i j => measurable_orbitProduct_entry T X hTm hX n i j

/-- The `ℓ∞` operator norm is continuous in the matrix entries. -/
private theorem continuous_linfty_opNorm :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => ‖A‖) := by
  have heq : (fun A : Matrix (Fin d) (Fin d) ℝ => ‖A‖) = fun (A : Matrix (Fin d) (Fin d) ℝ) =>
      (((Finset.univ : Finset (Fin d)).sup
        (fun i : Fin d => ∑ j : Fin d, ‖A i j‖₊) : NNReal) : ℝ) := by
    funext A
    exact Matrix.linfty_opNorm_def A
  rw [heq]
  refine NNReal.continuous_coe.comp (Continuous.finset_sup_apply fun i _ => ?_)
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).comp (continuous_apply i)).nnNorm

/-- Norms of orbit products are measurable. -/
private theorem measurable_norm_orbitProduct (T : Ω → Ω)
    (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hTm : Measurable T)
    (hX : ∀ i j, Measurable (fun ω => X ω i j)) (n : ℕ) :
    Measurable (fun ω => ‖orbitProduct T X n ω‖) :=
  continuous_linfty_opNorm.measurable.comp (measurable_orbitProduct T X hTm hX n)

omit [MeasurableSpace Ω] in
/-- A one-step orbit product is just `X ω`. -/
private theorem orbitProduct_one (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (ω : Ω) : orbitProduct T X 1 ω = X ω := by
  calc orbitProduct T X 1 ω = X (T^[0] ω) * orbitProduct T X 0 ω := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, orbitProduct_succ]
    _ = X ω := by simp [orbitProduct_zero]

/-- The truncated log-norm cocycle: `log max ‖X_{n-1} ⋯ X_0‖ (exp (-M * n))`, a real-valued
cocycle bounded below by `-M * n` that agrees with `log ‖·‖` when the norm is large. -/
private noncomputable def truncLog (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M n : ℕ) (ω : Ω) : ℝ :=
  Real.log (max ‖orbitProduct T X n ω‖ (Real.exp (-((M * n : ℕ) : ℝ))))

omit [MeasurableSpace Ω] in
/-- The truncated cocycle is bounded below by `-M * n`. -/
private theorem truncLog_ge (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M n : ℕ) (ω : Ω) : -((M * n : ℕ) : ℝ) ≤ truncLog T X M n ω := by
  unfold truncLog
  have h : Real.log (Real.exp (-((M * n : ℕ) : ℝ))) ≤
      Real.log (max ‖orbitProduct T X n ω‖ (Real.exp (-((M * n : ℕ) : ℝ)))) :=
    Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  rw [Real.log_exp] at h
  exact h

omit [MeasurableSpace Ω] in
/-- The one-step truncated cocycle is bounded above by `log⁺ ‖X ω‖`. -/
private theorem truncLog_one_le_posLog (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M : ℕ) (ω : Ω) : truncLog T X M 1 ω ≤ Real.posLog ‖X ω‖ := by
  have h1 : orbitProduct T X 1 ω = X ω := orbitProduct_one T X ω
  have hM1 : ((M * 1 : ℕ) : ℝ) = (M : ℝ) := by push_cast; ring
  have hexp : Real.exp (-(M : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))
  have hpos : 0 < max ‖X ω‖ (Real.exp (-(M : ℝ))) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  unfold truncLog
  rw [h1, hM1, Real.posLog_eq_log_max_one (norm_nonneg _), max_comm (1 : ℝ)]
  exact Real.log_le_log hpos (max_le_max le_rfl hexp)

omit [MeasurableSpace Ω] in
/-- Subadditivity of the truncated cocycle, from submultiplicativity of the norm. -/
private theorem truncLog_subadd (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M m n : ℕ) (ω : Ω) :
    truncLog T X M (m + n) ω ≤ truncLog T X M m ω + truncLog T X M n (T^[m] ω) := by
  have hadd : orbitProduct T X (m + n) ω =
      orbitProduct T X n (T^[m] ω) * orbitProduct T X m ω :=
    orbitProduct_add T X m n ω
  have hnorm : ‖orbitProduct T X (m + n) ω‖ ≤
      ‖orbitProduct T X n (T^[m] ω)‖ * ‖orbitProduct T X m ω‖ := by
    rw [hadd]
    exact Matrix.linfty_opNorm_mul _ _
  have hexp : Real.exp (-(((M * (m + n) : ℕ)) : ℝ)) =
      Real.exp (-((M * m : ℕ) : ℝ)) * Real.exp (-((M * n : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hBpos : 0 < max ‖orbitProduct T X m ω‖ (Real.exp (-((M * m : ℕ) : ℝ))) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hCpos : 0 < max ‖orbitProduct T X n (T^[m] ω)‖ (Real.exp (-((M * n : ℕ) : ℝ))) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  unfold truncLog
  rw [← Real.log_mul (ne_of_gt hBpos) (ne_of_gt hCpos)]
  refine Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)) ?_
  rw [hexp]
  refine max_le_iff.mpr ⟨?_, mul_le_mul (le_max_right _ _) (le_max_right _ _)
    (Real.exp_pos _).le (le_trans (Real.exp_pos _).le (le_max_right _ _))⟩
  calc ‖orbitProduct T X (m + n) ω‖
      ≤ ‖orbitProduct T X n (T^[m] ω)‖ * ‖orbitProduct T X m ω‖ := hnorm
    _ ≤ (max ‖orbitProduct T X n (T^[m] ω)‖ (Real.exp (-((M * n : ℕ) : ℝ)))) *
        (max ‖orbitProduct T X m ω‖ (Real.exp (-((M * m : ℕ) : ℝ)))) :=
        mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
          (le_trans (norm_nonneg _) (le_max_left _ _))
    _ = (max ‖orbitProduct T X m ω‖ (Real.exp (-((M * m : ℕ) : ℝ)))) *
        (max ‖orbitProduct T X n (T^[m] ω)‖ (Real.exp (-((M * n : ℕ) : ℝ)))) :=
        mul_comm _ _

/-- The truncated cocycle is measurable. -/
private theorem measurable_truncLog (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hTm : Measurable T) (hX : ∀ i j, Measurable (fun ω => X ω i j)) (M n : ℕ) :
    Measurable (truncLog T X M n) := by
  unfold truncLog
  exact Real.measurable_log.comp
    ((measurable_norm_orbitProduct T X hTm hX n).max measurable_const)

/-- The one-step truncated cocycle is integrable, by comparison with `log⁺ ‖X‖`. -/
private theorem integrable_truncLog_one (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hTm : Measurable T)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M : ℕ) :
    Integrable (truncLog T X M 1) μ := by
  refine Integrable.mono' (hlog.add (integrable_const (M : ℝ))) ?_ ?_
  · exact (measurable_truncLog T X hTm hX M 1).aestronglyMeasurable
  · filter_upwards with ω
    have hlo : -((M * 1 : ℕ) : ℝ) ≤ truncLog T X M 1 ω := truncLog_ge T X M 1 ω
    have hhi : truncLog T X M 1 ω ≤ Real.posLog ‖X ω‖ := truncLog_one_le_posLog T X M ω
    have hM1 : ((M * 1 : ℕ) : ℝ) = (M : ℝ) := by push_cast; ring
    rw [hM1] at hlo
    have hle : |truncLog T X M 1 ω| ≤ Real.posLog ‖X ω‖ + (M : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ Real.posLog ‖X ω‖ from Real.posLog_nonneg,
        show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg _]
    change ‖truncLog T X M 1 ω‖ ≤ Real.posLog ‖X ω‖ + (M : ℝ)
    rw [Real.norm_eq_abs]
    exact hle

omit [MeasurableSpace Ω] in
/-- The truncated cocycle is bounded above by the sum of one-step terms along the orbit. -/
private theorem truncLog_le_sum (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M : ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    truncLog T X M n ω ≤ ∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one, show T^[(0 : ℕ)] ω = ω from rfl]
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    calc truncLog T X M (n + 1) ω
        ≤ truncLog T X M n ω + truncLog T X M 1 (T^[n] ω) :=
          truncLog_subadd T X M n 1 ω
      _ ≤ (∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω)) +
          truncLog T X M 1 (T^[n] ω) := add_le_add ih le_rfl

/-- Every term of the truncated cocycle is integrable. -/
private theorem integrable_truncLog (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hT : MeasurePreserving T μ μ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M n : ℕ) :
    Integrable (truncLog T X M n) μ := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    refine Integrable.congr
      (integrable_const (Real.log (max ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ 1))) ?_
    filter_upwards with ω
    unfold truncLog
    rw [orbitProduct_zero]
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hsum : Integrable (fun ω => ∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω)) μ :=
      integrable_finsetSum _ fun k _ =>
        (hT.iterate k).integrable_comp_of_integrable
          (integrable_truncLog_one μ T X hT.measurable hX hlog M)
    refine Integrable.mono' (hsum.norm.add (integrable_const (((M * n : ℕ)) : ℝ))) ?_ ?_
    · exact (measurable_truncLog T X hT.measurable hX M n).aestronglyMeasurable
    · filter_upwards with ω
      have hlo : -(((M * n : ℕ)) : ℝ) ≤ truncLog T X M n ω := truncLog_ge T X M n ω
      have hhi : truncLog T X M n ω ≤ ∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω) :=
        truncLog_le_sum T X M hn1 ω
      have hS1 : ∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω) ≤
          |∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω)| := le_abs_self _
      have hS2 : (0 : ℝ) ≤ |∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω)| := abs_nonneg _
      have hMnn : (0 : ℝ) ≤ ((M * n : ℕ) : ℝ) := Nat.cast_nonneg _
      have hle : |truncLog T X M n ω| ≤
          |∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω)| + ((M * n : ℕ) : ℝ) := by
        rw [abs_le]
        constructor <;> linarith
      change ‖truncLog T X M n ω‖ ≤
        ‖∑ k ∈ Finset.range n, truncLog T X M 1 (T^[k] ω)‖ + ((M * n : ℕ) : ℝ)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hle

/-- The truncated cocycle is a subadditive cocycle. -/
private theorem cocycle_truncLog (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hT : MeasurePreserving T μ μ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M : ℕ) :
    StatMech.Kingman.SubadditiveCocycle T μ (truncLog T X M) :=
  ⟨hT, integrable_truncLog μ T X hT hX hlog M,
    fun m n => Filter.Eventually.of_forall (truncLog_subadd T X M m n)⟩

/-- The time constant of the truncated cocycle is bounded below by `-M`. -/
private theorem bddBelow_truncLog (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hT : MeasurePreserving T μ μ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M : ℕ) :
    BddBelow (Set.range fun n =>
      StatMech.Kingman.SubadditiveCocycle.expSeq (truncLog T X M) μ n / n) := by
  refine ⟨-(M : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    change -(M : ℝ) ≤ StatMech.Kingman.SubadditiveCocycle.expSeq (truncLog T X M) μ 0 /
      ((0 : ℕ) : ℝ)
    rw [Nat.cast_zero, div_zero]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hbound : ∀ᵐ ω ∂μ, -(((M * n : ℕ)) : ℝ) ≤ truncLog T X M n ω :=
      Filter.Eventually.of_forall (truncLog_ge T X M n)
    have hInt : -(((M * n : ℕ)) : ℝ) ≤ ∫ ω, truncLog T X M n ω ∂μ := by
      have h := integral_mono_ae (integrable_const _) (integrable_truncLog μ T X hT hX hlog M n)
        hbound
      simpa using h
    have hMn : ((M * n : ℕ) : ℝ) = (M : ℝ) * (n : ℝ) := by push_cast; ring
    rw [hMn] at hInt
    change -(M : ℝ) ≤ StatMech.Kingman.SubadditiveCocycle.expSeq (truncLog T X M) μ n / (n : ℝ)
    unfold StatMech.Kingman.SubadditiveCocycle.expSeq
    rw [le_div_iff₀ hnpos]
    have hring : (-(M : ℝ)) * (n : ℝ) = -((M : ℝ) * (n : ℝ)) := by ring
    linarith [hInt, hring]

/-- Kingman's theorem applied to the truncated cocycle. -/
private theorem kingman_trunc (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hT : MeasurePreserving T μ μ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => truncLog T X M n ω / (n : ℝ)) atTop
      (𝓝 (StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω)) :=
  StatMech.KingmanSigned.kingman_ae_general (cocycle_truncLog μ T X hT hX hlog M)
    (bddBelow_truncLog μ T X hT hX hlog M)

omit [MeasurableSpace Ω] in
/-- The truncated cocycle divided by `n` agrees in `EReal` with `max ((1/n) * logNorm) (-M)`. -/
private theorem coe_truncLog_div (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M : ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ((truncLog T X M n ω / (n : ℝ) : ℝ) : EReal) =
      max ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) (-(M : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega : n ≠ 0)
  have hdiv : ((truncLog T X M n ω / (n : ℝ) : ℝ) : EReal) =
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ((truncLog T X M n ω : ℝ) : EReal) := by
    have heq : truncLog T X M n ω / (n : ℝ) = (n : ℝ)⁻¹ * truncLog T X M n ω := by
      rw [div_eq_mul_inv, mul_comm]
    rw [heq, EReal.coe_mul]
  have hMn : (((M * n : ℕ)) : ℝ) = (M : ℝ) * (n : ℝ) := by push_cast; ring
  have hcalc : (n : ℝ)⁻¹ * (-(((M * n : ℕ)) : ℝ)) = -(M : ℝ) := by
    rw [hMn, mul_neg]
    congr 1
    rw [← mul_assoc, mul_comm (n : ℝ)⁻¹ (M : ℝ), mul_assoc, inv_mul_cancel₀ hn0, mul_one]
  have hmono : Monotone ((↑) : ℝ → EReal) := fun a b h => by exact_mod_cast h
  have hcpos : (0 : EReal) < (((n : ℝ)⁻¹ : ℝ) : EReal) := by
    rw [← EReal.coe_zero]
    exact_mod_cast inv_pos.mpr hnpos
  have hF : (((n : ℝ)⁻¹ : ℝ) : EReal) * (((-(((M * n : ℕ)) : ℝ) : ℝ)) : EReal) = (-(M : ℝ)) := by
    rw [← EReal.coe_mul, hcalc, EReal.coe_neg]
  rw [hdiv]
  by_cases hP : orbitProduct T X n ω = 0
  · have ha : logNormProduct T X n ω = ⊥ := by
      unfold logNormProduct
      rw [hP]
      have hnn : ‖(0 : Matrix (Fin d) (Fin d) ℝ)‖₊ = 0 := nnNorm_zero
      rw [hnn, ENNReal.coe_zero, ENNReal.log_zero]
    have htrunc : ((truncLog T X M n ω : ℝ) : EReal) =
        (((-(((M * n : ℕ)) : ℝ) : ℝ)) : EReal) := by
      unfold truncLog
      rw [hP]
      simp only [norm_zero]
      have hmax0 : max (0 : ℝ) (Real.exp (-(((M * n : ℕ)) : ℝ))) =
          Real.exp (-(((M * n : ℕ)) : ℝ)) := max_eq_right (Real.exp_pos _).le
      rw [hmax0, Real.log_exp]
    rw [htrunc, ha, EReal.mul_bot_of_pos hcpos, max_eq_right bot_le]
    exact hF
  · have hApos : 0 < ‖orbitProduct T X n ω‖ := norm_pos_iff.mpr hP
    have hexp_pos : 0 < Real.exp (-(((M * n : ℕ)) : ℝ)) := Real.exp_pos _
    have hlogmax :
        Real.log (max ‖orbitProduct T X n ω‖ (Real.exp (-(((M * n : ℕ)) : ℝ)))) =
          max (Real.log ‖orbitProduct T X n ω‖) (-(((M * n : ℕ)) : ℝ)) := by
      rcases le_total ‖orbitProduct T X n ω‖ (Real.exp (-(((M * n : ℕ)) : ℝ))) with hle | hle
      · rw [max_eq_right hle, max_eq_right (by
            have h := Real.log_le_log hApos hle
            rwa [Real.log_exp] at h), Real.log_exp]
      · rw [max_eq_left hle, max_eq_left (by
            have h := Real.log_le_log hexp_pos hle
            rwa [Real.log_exp] at h)]
    have hne : ‖orbitProduct T X n ω‖₊ ≠ 0 := by
      intro hz
      apply hP
      rw [← norm_eq_zero]
      have hzR : ((‖orbitProduct T X n ω‖₊ : NNReal) : ℝ) = 0 := by exact_mod_cast hz
      rw [coe_nnNorm] at hzR
      exact hzR
    have ha : logNormProduct T X n ω =
        ((Real.log ‖orbitProduct T X n ω‖ : ℝ) : EReal) := by
      unfold logNormProduct
      rw [ENNReal.log_of_nnreal hne, coe_nnNorm]
    have htrunc : ((truncLog T X M n ω : ℝ) : EReal) =
        max (((Real.log ‖orbitProduct T X n ω‖ : ℝ)) : EReal)
          (((-(((M * n : ℕ)) : ℝ) : ℝ)) : EReal) := by
      unfold truncLog
      rw [hlogmax, hmono.map_max]
    rw [htrunc, ha, ← hmono.map_max, ← EReal.coe_mul,
      mul_max_of_nonneg _ _ (inv_pos.mpr hnpos).le, hcalc, hmono.map_max, EReal.coe_mul,
      EReal.coe_neg]

omit [MeasurableSpace Ω] in
/-- On the good set, `max ((1/n) * logNorm) (-M)` converges to the `M`-th Kingman limit. -/
private theorem tendsto_max_div (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M : ℕ) (ω : Ω)
    (hω : Tendsto (fun n => truncLog T X M n ω / (n : ℝ)) atTop
      (𝓝 (StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω))) :
    Tendsto (fun n : ℕ => max ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) (-(M : ℝ)))
      atTop (𝓝 ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal)) := by
  have h1 : Tendsto (fun n : ℕ => ((truncLog T X M n ω / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hω
  have heq : (fun n : ℕ => ((truncLog T X M n ω / (n : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n : ℕ => max ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) (-(M : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact coe_truncLog_div T X M hn ω
  exact (tendsto_congr' heq).mp h1

/-- The Furstenberg–Kesten limit: the infimum over `M` of the truncated Kingman limits. -/
private noncomputable def gammaFK (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (ω : Ω) : EReal :=
  ⨅ M : ℕ, ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal)

omit [MeasurableSpace Ω] in
/-- On the good set, `(1/n) * logNorm` converges to `gammaFK`, which is finite from above. -/
private theorem tendsto_gammaFK (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (ω : Ω)
    (hω : ∀ M : ℕ, Tendsto (fun n => truncLog T X M n ω / (n : ℝ)) atTop
      (𝓝 (StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω))) :
    gammaFK T X ω < ⊤ ∧
      Tendsto (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω)) atTop
        (𝓝 (gammaFK T X ω)) := by
  have hmax : ∀ M : ℕ, Tendsto
      (fun n : ℕ => max ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) (-(M : ℝ)))
      atTop (𝓝 ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal)) :=
    fun M => tendsto_max_div T X M ω (hω M)
  have hle : ∀ M : ℕ, gammaFK T X ω ≤
      ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal) :=
    fun M => ciInf_le' _ M
  have htop : gammaFK T X ω < ⊤ :=
    lt_of_le_of_lt (hle 0) (EReal.coe_lt_top _)
  refine ⟨htop, ?_⟩
  have hlimsup : limsup (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω))
      atTop ≤ gammaFK T X ω := by
    unfold gammaFK
    rw [le_ciInf_iff']
    intro M
    calc limsup (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω)) atTop
        ≤ limsup (fun n : ℕ => max ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω)
          (-(M : ℝ))) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n => le_max_left _ _)
      _ = ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal) :=
          (hmax M).limsup_eq
  rw [tendsto_order]
  constructor
  · intro a' ha'
    by_cases hLa : gammaFK T X ω = ⊥
    · exfalso
      rw [hLa] at ha'
      exact not_lt_bot ha'
    · have hγfin : gammaFK T X ω ≠ ⊤ := htop.ne
      set r : ℝ := (gammaFK T X ω).toReal with hr
      have hrcoe : gammaFK T X ω = (r : EReal) := (EReal.coe_toReal hγfin hLa).symm
      set a : EReal := max a' ((r - 1 : ℝ) : EReal) with ha_def
      have ha1 : a' ≤ a := le_max_left _ _
      have haL : a < gammaFK T X ω := by
        rw [ha_def]
        refine max_lt_iff.mpr ⟨ha', ?_⟩
        rw [hrcoe]
        have h1 : (r - 1 : ℝ) < r := by linarith
        exact_mod_cast h1
      have haBot : a ≠ ⊥ := by
        intro hcon
        have hle2 : ((r - 1 : ℝ) : EReal) ≤ a := le_max_right _ _
        rw [hcon] at hle2
        exact EReal.coe_ne_bot _ (le_antisymm hle2 bot_le)
      have haTop : a ≠ ⊤ := ne_top_of_lt haL
      have hs : a = ((a.toReal : ℝ) : EReal) := (EReal.coe_toReal haTop haBot).symm
      rw [hs] at ha1 haL
      obtain ⟨M, hM⟩ := exists_nat_gt (-a.toReal)
      have hM' : (-(M : ℝ) : EReal) < ((a.toReal : ℝ) : EReal) := by
        have hMrs : -(M : ℝ) < a.toReal := by
          have h1 : -a.toReal < (M : ℝ) := hM
          linarith
        have h2 : (((-(M : ℝ) : ℝ)) : EReal) < ((a.toReal : ℝ) : EReal) := by
          exact_mod_cast hMrs
        rwa [EReal.coe_neg] at h2
      have hlt : ((a.toReal : ℝ) : EReal) <
          ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal) :=
        lt_of_lt_of_le haL (hle M)
      have hev := (hmax M).eventually (Ioi_mem_nhds hlt)
      filter_upwards [hev] with n hn
      have hbn : ((a.toReal : ℝ) : EReal) <
          ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) := by
        rcases le_total ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) (-(M : ℝ)) with
          hle2 | hle2
        · rw [max_eq_right hle2] at hn
          exact absurd hn (not_lt_of_ge hM'.le)
        · rw [max_eq_left hle2] at hn
          exact hn
      exact lt_of_le_of_lt ha1 hbn
  · intro b' hb'
    exact eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup hb')

/-- The upper limit of the truncated cocycle is almost everywhere greater than `⊥`
(it is at least `-M`). -/
private theorem bot_lt_gStar (μ : Measure Ω) (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (M : ℕ) : ∀ᵐ ω ∂μ, ⊥ < StatMech.KingmanAE.gStar T (truncLog T X M) ω := by
  filter_upwards with ω
  have hge : (-(M : ℝ) : EReal) ≤ StatMech.KingmanAE.gStar T (truncLog T X M) ω := by
    unfold StatMech.KingmanAE.gStar
    refine le_limsup_of_frequently_le (Frequently.of_forall fun n => ?_) (by isBoundedDefault)
    have h : -(M : ℝ) ≤ truncLog T X M n ω / (n : ℝ) := by
      rcases eq_or_ne n 0 with hn | hn
      · subst hn
        rw [Nat.cast_zero, div_zero]
        exact neg_nonpos.mpr (Nat.cast_nonneg _)
      · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have htr : -(((M * n : ℕ)) : ℝ) ≤ truncLog T X M n ω := truncLog_ge T X M n ω
        have hMn : ((M * n : ℕ) : ℝ) = (M : ℝ) * (n : ℝ) := by push_cast; ring
        rw [hMn] at htr
        have hring : (-(M : ℝ)) * (n : ℝ) = -((M : ℝ) * (n : ℝ)) := by ring
        rw [le_div_iff₀ hnpos]
        linarith [htr, hring]
    exact_mod_cast h
  exact lt_of_lt_of_le (EReal.bot_lt_coe _) hge

/-- For the truncated cocycle, the upper limit is almost everywhere at most the lower
limit. -/
private theorem gStar_le_gStarLow (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hT : MeasurePreserving T μ μ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M : ℕ) :
    ∀ᵐ ω ∂μ, StatMech.KingmanAE.gStar T (truncLog T X M) ω ≤
      StatMech.KingmanAE.gStarLow T (truncLog T X M) ω := by
  filter_upwards [kingman_trunc μ T X hT hX hlog M] with ω hω
  have hE : Tendsto (fun n : ℕ => ((truncLog T X M n ω / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hω
  have hsup : StatMech.KingmanAE.gStar T (truncLog T X M) ω =
      ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal) := hE.limsup_eq
  have hinf : StatMech.KingmanAE.gStarLow T (truncLog T X M) ω =
      ((StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω : ℝ) : EReal) := hE.liminf_eq
  rw [hsup, hinf]

/-- The `M`-th Kingman limit is integrable. -/
private theorem integrable_gammaTrunc (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hT : MeasurePreserving T μ μ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M : ℕ) :
    Integrable (StatMech.KingmanAE.kingmanLimit T (truncLog T X M)) μ := by
  have hconv := kingman_trunc μ T X hT hX hlog M
  have hub : ∀ᵐ ω ∂μ, StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω ≤
      StatMech.BirkhoffAE.birkhoffLimit T (truncLog T X M 1) ω := by
    have hg := StatMech.KingmanAE.gStar_le_birkhoffLimit_one
      (cocycle_truncLog μ T X hT hX hlog M)
    have hbot := bot_lt_gStar μ T X M
    filter_upwards [hg, hbot] with ω hω hbω
    have h := EReal.toReal_le_toReal hω hbω.ne' (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at h
    exact h
  have hlb : ∀ᵐ ω ∂μ, -(M : ℝ) ≤ StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω := by
    filter_upwards [hconv] with ω hω
    refine ge_of_tendsto hω (Eventually.of_forall fun n => ?_)
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      rw [Nat.cast_zero, div_zero]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have htr := truncLog_ge T X M n ω
      have hMn : ((M * n : ℕ) : ℝ) = (M : ℝ) * (n : ℝ) := by push_cast; ring
      have hring : (-(M : ℝ)) * (n : ℝ) = -((M : ℝ) * (n : ℝ)) := by ring
      rw [le_div_iff₀ hnpos]
      linarith [htr, hMn, hring]
  have hBint : Integrable (StatMech.BirkhoffAE.birkhoffLimit T (truncLog T X M 1)) μ :=
    StatMech.BirkhoffAE.integrable_birkhoffLimit hT
      (integrable_truncLog_one μ T X hT.measurable hX hlog M)
  refine Integrable.mono' (hBint.norm.add (integrable_const (M : ℝ))) ?_ ?_
  · exact (StatMech.KingmanAE.aemeasurable_kingmanLimit
      (cocycle_truncLog μ T X hT hX hlog M)).aestronglyMeasurable
  · filter_upwards [hub, hlb] with ω hubω hlbω
    have hS1 : StatMech.BirkhoffAE.birkhoffLimit T (truncLog T X M 1) ω ≤
        |StatMech.BirkhoffAE.birkhoffLimit T (truncLog T X M 1) ω| := le_abs_self _
    have hS2 : (0 : ℝ) ≤ |StatMech.BirkhoffAE.birkhoffLimit T (truncLog T X M 1) ω| :=
      abs_nonneg _
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have hle : |StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω| ≤
        |StatMech.BirkhoffAE.birkhoffLimit T (truncLog T X M 1) ω| + (M : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    change ‖StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω‖ ≤
      ‖StatMech.BirkhoffAE.birkhoffLimit T (truncLog T X M 1) ω‖ + (M : ℝ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hle

/-- The `M`-th Kingman limit is `T`-invariant almost everywhere. -/
private theorem invariant_gammaTrunc (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) (hT : MeasurePreserving T μ μ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) (M : ℕ) :
    ∀ᵐ ω ∂μ, StatMech.KingmanAE.kingmanLimit T (truncLog T X M) (T ω) =
      StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω :=
  StatMech.KingmanAE.kingmanLimit_comp_ae (cocycle_truncLog μ T X hT hX hlog M)
    (gStar_le_gStarLow μ T X hT hX hlog M) (bot_lt_gStar μ T X M)
    (integrable_gammaTrunc μ T X hT hX hlog M)

/-- **Furstenberg–Kesten theorem** (Furstenberg and Kesten 1960; Karlsson, §1.5). Let `T`
preserve the probability measure `μ`, let `X` be a measurable random matrix (each entry is
measurable), and assume `E log⁺ ‖X‖ < ∞`. Then there is `γ : Ω → EReal` with `γ < ∞` and
`(1/n) log ‖X(T^{n-1} ω) ⋯ X(ω)‖ → γ(ω)` for almost every `ω`; if `T` is ergodic, `γ` is almost
surely constant.

Sources: Furstenberg and Kesten (1960); Karlsson, §1.5; Cohen (1982), Theorem 4.1(v). -/
public theorem furstenberg_kesten (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (X : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ i j, Measurable (fun ω => X ω i j))
    (hlog : Integrable (fun ω => Real.posLog ‖X ω‖) μ) :
    ∃ γ : Ω → EReal,
      (∀ᵐ ω ∂μ, γ ω < ⊤ ∧
        Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct T X n ω) atTop
          (𝓝 (γ ω))) ∧
      (Ergodic T μ → ∃ c : EReal, ∀ᵐ ω ∂μ, γ ω = c) := by
  have hgood : ∀ᵐ ω ∂μ, ∀ M : ℕ, Tendsto (fun n => truncLog T X M n ω / (n : ℝ)) atTop
      (𝓝 (StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω)) := by
    rw [ae_all_iff]
    exact fun M => kingman_trunc μ T X hT hX hlog M
  refine ⟨gammaFK T X, ?_, ?_⟩
  · filter_upwards [hgood] with ω hω
    exact tendsto_gammaFK T X ω hω
  · intro hErg
    have hconst : ∀ M : ℕ, ∃ c : ℝ, ∀ᵐ ω ∂μ,
        StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω = c := by
      intro M
      have hnull : NullMeasurable (StatMech.KingmanAE.kingmanLimit T (truncLog T X M)) μ :=
        (StatMech.KingmanAE.aemeasurable_kingmanLimit
          (cocycle_truncLog μ T X hT hX hlog M)).nullMeasurable
      have hinv : StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ∘ T =ᵐ[μ]
          StatMech.KingmanAE.kingmanLimit T (truncLog T X M) := by
        filter_upwards [invariant_gammaTrunc μ T X hT hX hlog M] with ω hω
        exact hω
      obtain ⟨c, hc⟩ := hErg.ae_eq_const_of_ae_eq_comp₀ hnull hinv
      exact ⟨c, hc⟩
    choose c hc using hconst
    refine ⟨⨅ M : ℕ, ((c M : ℝ) : EReal), ?_⟩
    have hall : ∀ᵐ ω ∂μ, ∀ M : ℕ,
        StatMech.KingmanAE.kingmanLimit T (truncLog T X M) ω = c M := by
      rw [ae_all_iff]
      exact hc
    filter_upwards [hall] with ω hω
    unfold gammaFK
    congr 1
    funext M
    rw [hω M]

end WantedExt.Biology.Ecology.FurstenbergKestenWanted

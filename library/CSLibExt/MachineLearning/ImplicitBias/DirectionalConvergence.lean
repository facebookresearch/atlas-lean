/-
Copyright (c) 2026 Naveen Raj Govindaraj. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Naveen Raj Govindaraj
-/

module

public import CSLibExt.MachineLearning.ImplicitBias.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Implicit bias of gradient descent on separable data

For a loss in the class `IsSmoothTailLoss` (positive, increasing, tending to `0` at `-∞`,
`β`-smooth, with a derivative that has a tight exponential tail) and linearly separable data,
gradient descent with a constant step `η` such that `η β L < 2` diverges in norm and converges in
direction to the max-margin direction: Theorem 3 of Soudry, Hoffer, Nacson, Gunasekar and Srebro,
*The Implicit Bias of Gradient Descent on Separable Data* (JMLR 2018).

## Main statements

* `exists_norm_smul_gdGenFrom_sub_le_log_log`: `(a γ) • w t = log t • u₀ + O(log log t)`.
* `eventually_ne_zero_and_tendsto_normalize_gdGenFrom`: `w t ≠ 0` from some step on,
  `‖w t‖ → ∞`, and `w t / ‖w t‖ → u₀`.
* `exists_norm_normalize_gdGenFrom_sub_le_log_log`: `‖w t / ‖w t‖ - u₀‖ = O(log log t / log t)`
  (Theorem 5 of the source).
* `exists_norm_smul_gdGenFrom_sub_le_of_pos_dual` and
  `exists_norm_normalize_gdGenFrom_sub_le_of_pos_dual`: when every support vector has positive
  dual weight, the remainder is bounded (Theorem 3 of the source) and
  `‖w t / ‖w t‖ - u₀‖ = O(1 / log t)` (Theorem 5).

## Proof outline

The loss along gradient descent decreases and `∑ ‖∇ (genLoss φ z) (w t)‖² < ∞`, so every sample
goes to the tail of the loss. A dual certificate of the max-margin problem, together with a
direction for its degenerate support vectors, gives a shifted remainder
`r t = w t - (log t / (a γ)) u₀ - w̃ - (2 log log t / a) v`. At each step
`‖r (t + 1)‖² ≤ ‖r t‖² + a t + b t ‖r t‖`, where `a t` is summable and `b t` is a summable term
plus the telescoping term `(4 ‖v‖ / a) (log log (t + 1) - log log t)`. Summing gives
`‖r t‖ ≤ C + (4 ‖v‖ / a) log log t`, which yields the `O(log log t)` remainder and the claims.
When every support vector has positive dual weight, `v = 0`, the telescoping term vanishes and
`‖r t‖` is bounded.

## References

* [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of Gradient
  Descent on Separable Data*][soudry2018implicitv7]
-/

open Filter Topology
open scoped RealInnerProductSpace

public section

namespace Cslib.MachineLearning.ImplicitBias

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- The weighted sum `∑ α i |⟪v, z i⟫|`. -/
private noncomputable def wabs (z : Fin n → V) (α : Fin n → ℝ) (v : V) : ℝ :=
  ∑ i, α i * |inner ℝ v (z i)|

private theorem wabs_nonneg (z : Fin n → V) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (v : V) :
    0 ≤ wabs z α v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hα i) (abs_nonneg _)

private theorem continuous_wabs (z : Fin n → V) (α : Fin n → ℝ) : Continuous (wabs z α) := by
  have h : Continuous fun v : V => ∑ i, α i * |inner ℝ v (z i)| :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_id.inner continuous_const).abs
  exact h

private theorem wabs_smul (z : Fin n → V) (α : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (v : V) :
    wabs z α (c • v) = c * wabs z α v := by
  unfold wabs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg hc]
  ring

variable [NeZero n]

/-- A certificate vanishes off the support vectors. -/
private theorem cert_eq_zero_of_not_support (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) {i : Fin n}
    (h : ¬ IsSupportVector z u₀ i) : α i = 0 := by
  have h' : -inner ℝ u₀ (z i) ≠ margin z u₀ := h
  exact (mul_eq_zero.mp (hsl i)).resolve_right (sub_ne_zero.mpr h')

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The samples that are not support vectors are beyond the margin by a uniform `δ > 0`. -/
private theorem exists_gap (z : Fin n → V) (u₀ : V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ¬ IsSupportVector z u₀ i → margin z u₀ + δ ≤ -inner ℝ u₀ (z i) := by
  by_cases hne : ({i : Fin n | ¬ IsSupportVector z u₀ i} : Set (Fin n)).Nonempty
  · obtain ⟨j, hj, hmin⟩ := Set.exists_min_image {i : Fin n | ¬ IsSupportVector z u₀ i}
      (fun i => -inner ℝ u₀ (z i)) (Set.toFinite _) hne
    have hj' : -inner ℝ u₀ (z j) ≠ margin z u₀ := hj
    have hlt : margin z u₀ < -inner ℝ u₀ (z j) :=
      lt_of_le_of_ne (margin_le z u₀ j) (Ne.symm hj')
    refine ⟨-inner ℝ u₀ (z j) - margin z u₀, sub_pos.mpr hlt, fun i hi => ?_⟩
    have h : -inner ℝ u₀ (z j) ≤ -inner ℝ u₀ (z i) := hmin i hi
    linarith
  · exact ⟨1, one_pos, fun i hi => absurd ⟨i, hi⟩ hne⟩

end

section

/-- A sequence that is bounded from some step on is bounded. -/
private theorem exists_bound_of_eventually (f : ℕ → ℝ) (T : ℕ) (D : ℝ)
    (h : ∀ t, T ≤ t → f t ≤ D) : ∃ D' : ℝ, ∀ t, f t ≤ D' := by
  induction T generalizing D with
  | zero => exact ⟨D, fun t => h t (Nat.zero_le t)⟩
  | succ T ih =>
    refine ih (max D (f T)) fun t ht => ?_
    rcases Nat.eq_or_lt_of_le ht with e | hlt
    · rw [← e]
      exact le_max_right _ _
    · exact le_trans (h t (Nat.succ_le_of_lt hlt)) (le_max_left _ _)

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

omit [NeZero n] in
private theorem inner_gradGenLoss_right (φ' : ℝ → ℝ) (z : Fin n → V) (w v : V) :
    inner ℝ v (gradGenLoss φ' z w)
      = (n : ℝ)⁻¹ * ∑ i, φ' (inner ℝ w (z i)) * inner ℝ v (z i) := by
  unfold gradGenLoss
  rw [real_inner_smul_right, inner_sum]
  simp only [real_inner_smul_right]

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The span of the samples with positive weight. -/
private def posSpan (z : Fin n → V) (α : Fin n → ℝ) : Submodule ℝ V :=
  Submodule.span ℝ {x : V | ∃ i, 0 < α i ∧ x = z i}

omit [NeZero n] in
private theorem mem_posSpan (z : Fin n → V) (α : Fin n → ℝ) {i : Fin n} (h : 0 < α i) :
    z i ∈ posSpan z α := by
  unfold posSpan
  exact Submodule.subset_span ⟨i, h, rfl⟩

omit [NeZero n] in
private theorem exists_coeff_of_mem_posSpan (z : Fin n → V) (α : Fin n → ℝ) {x : V}
    (hx : x ∈ posSpan z α) :
    ∃ c : Fin n → ℝ, (∀ i, ¬ 0 < α i → c i = 0) ∧ x = ∑ i, c i • z i := by
  unfold posSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
    · have hne : j ≠ i := fun h => hj (by rw [h]; exact hi)
      exact Pi.single_eq_of_ne hne 1
    · rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_smul]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ i) h
  | zero =>
    exact ⟨fun _ => 0, fun _ _ => rfl, (Finset.sum_eq_zero fun i _ => zero_smul ℝ (z i)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, h1, rfl⟩ := hx
    obtain ⟨c₂, h2, rfl⟩ := hy
    refine ⟨fun i => c₁ i + c₂ i, fun i hi => ?_, ?_⟩
    · change c₁ i + c₂ i = 0
      rw [h1 i hi, h2 i hi, add_zero]
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  | smul a x _ hx =>
    obtain ⟨c, h1, rfl⟩ := hx
    refine ⟨fun i => a * c i, fun i hi => ?_, ?_⟩
    · change a * c i = 0
      rw [h1 i hi, mul_zero]
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_smul a (c i) (z i)

/-- One step: a direction for the degenerate support vectors, or a certificate with larger
support. -/
private theorem cert_step [FiniteDimensional ℝ V] (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) :
    (∃ v : V, (∀ i, 0 < α i → inner ℝ v (z i) = 0) ∧
        ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1) ∨
      (∃ β : Fin n → ℝ, (∀ i, 0 ≤ β i) ∧ u₀ = -∑ i, β i • z i ∧
        (∀ i, β i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) ∧
        (∀ i, 0 < α i → 0 < β i) ∧ ∃ k, α k = 0 ∧ 0 < β k) := by
  classical
  by_cases hZ : ∃ i₀, IsSupportVector z u₀ i₀ ∧ α i₀ = 0
  swap
  · left
    exact ⟨0, fun i _ => inner_zero_left _, fun i hi h0 => absurd ⟨i, hi, h0⟩ hZ⟩
  obtain ⟨i₀, hi₀, hαi₀⟩ := hZ
  have : CompleteSpace (posSpan z α) := FiniteDimensional.completeSpace ℝ _
  choose P hP q hq hzPq using fun i =>
    Submodule.exists_add_mem_mem_orthogonal (K := posSpan z α) (z i)
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n,
      f = fun i => if IsSupportVector z u₀ i ∧ α i = 0 then i else i₀ := ⟨_, rfl⟩
  have hfi : ∀ i, f i = if IsSupportVector z u₀ i ∧ α i = 0 then i else i₀ :=
    fun i => congrFun hf i
  have hfZ : ∀ i, IsSupportVector z u₀ (f i) ∧ α (f i) = 0 := by
    intro i
    by_cases h : IsSupportVector z u₀ i ∧ α i = 0
    · rw [hfi, ite_eq_left h]
      exact h
    · rw [hfi, ite_eq_right h]
      exact ⟨hi₀, hαi₀⟩
  have hfid : ∀ i, IsSupportVector z u₀ i → α i = 0 → f i = i := by
    intro i h1 h2
    rw [hfi, ite_eq_left ⟨h1, h2⟩]
  obtain ⟨l, p, hl0, hl1, hp, hmin⟩ := exists_min_norm_comb (fun i => q (f i))
  have hp' : p = -∑ i, l i • q (f i) := hp
  have hpW : p ∈ (posSpan z α)ᗮ := by
    rw [hp']
    exact Submodule.neg_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq (f i)))
  have horth : ∀ x ∈ posSpan z α, inner ℝ p x = 0 := by
    intro x hx
    have h := ((posSpan z α).mem_orthogonal p).mp hpW x hx
    rw [real_inner_comm] at h
    exact h
  by_cases hp0 : p = 0
  swap
  · left
    have hpp : 0 < ‖p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hp0) 2
    refine ⟨(‖p‖ ^ 2)⁻¹ • p, fun i hi => ?_, fun i hi h0 => ?_⟩
    · rw [real_inner_smul_left, horth _ (mem_posSpan z α hi), mul_zero]
    · rw [real_inner_smul_left]
      have hm : ‖p‖ ^ 2 ≤ -inner ℝ p (q (f i)) := hmin i
      rw [hfid i hi h0] at hm
      have e : inner ℝ p (z i) = inner ℝ p (q i) := by
        have e0 : inner ℝ p (z i) = inner ℝ p (P i + q i) := by rw [← hzPq i]
        rw [e0, inner_add_right, horth _ (hP i), zero_add]
      rw [e]
      have h1 : (‖p‖ ^ 2)⁻¹ * inner ℝ p (q i) ≤ (‖p‖ ^ 2)⁻¹ * (-‖p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hpp).le
      rw [mul_neg, inv_mul_cancel₀ hpp.ne'] at h1
      exact h1
  right
  have hsum0 : ∑ i, l i • q (f i) = 0 := by
    rw [hp0] at hp'
    exact neg_eq_zero.mp hp'.symm
  have hx : ∑ i, l i • z (f i) ∈ posSpan z α := by
    have e1 : ∑ i, l i • z (f i) = ∑ i, l i • P (f i) + ∑ i, l i • q (f i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_add, ← hzPq (f i)]
    rw [e1, hsum0, add_zero]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hP (f i))
  obtain ⟨c, hc0, hc⟩ := exists_coeff_of_mem_posSpan z α hx
  have hnn : ∀ (k i : Fin n), 0 ≤ (if f i = k then l i else 0) := by
    intro k i
    by_cases h : f i = k
    · rw [ite_eq_left h]
      exact hl0 i
    · simp only [ite_eq_right h, le_refl]
  obtain ⟨L, hL⟩ : ∃ L : Fin n → ℝ, L = fun k => ∑ i, if f i = k then l i else 0 :=
    ⟨_, rfl⟩
  have hLk : ∀ k, L k = ∑ i, if f i = k then l i else 0 := fun k => by rw [hL]
  have hL0 : ∀ k, 0 ≤ L k := fun k => by
    rw [hLk]
    exact Finset.sum_nonneg fun i _ => hnn k i
  have hLsum : ∑ k, L k • z k = ∑ i, l i • z (f i) := by
    have e1 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        L k • z k = ∑ i, (if f i = k then l i • z k else 0) := by
      intro k _
      rw [hLk, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : f i = k
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, zero_smul]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (f i) (fun k _ hk => ite_eq_right (Ne.symm hk))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  have hLZ : ∀ k, ¬ (IsSupportVector z u₀ k ∧ α k = 0) → L k = 0 := by
    intro k hk
    rw [hLk]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => hk ?_)
    rw [← h]
    exact hfZ i
  obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < l i := by
    by_contra hno
    have hle : ∑ i, l i ≤ 0 :=
      Finset.sum_nonpos fun i _ => not_lt.mp (fun h => hno ⟨i, h⟩)
    linarith
  have hLpos : 0 < L (f i₁) := by
    have h : (if f i₁ = f i₁ then l i₁ else 0) ≤ ∑ i, if f i = f i₁ then l i else 0 :=
      Finset.single_le_sum (f := fun i => if f i = f i₁ then l i else 0)
        (fun i _ => hnn (f i₁) i) (Finset.mem_univ i₁)
    rw [ite_eq_left rfl] at h
    rw [hLk]
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ∑ k, |c k| / α k := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ k, |c k| / α k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hα k)
  have hM0 : 0 < M := by
    rw [hM]
    linarith
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM0
  have hcM : ∀ k, 0 < α k → |c k| < M * α k := by
    intro k hk
    have h1 : |c k| / α k ≤ ∑ k, |c k| / α k :=
      Finset.single_le_sum (f := fun k => |c k| / α k)
        (fun j _ => div_nonneg (abs_nonneg (c j)) (hα j)) (Finset.mem_univ k)
    have h2 := mul_le_mul_of_nonneg_right h1 hk.le
    rw [div_mul_cancel₀ _ hk.ne'] at h2
    rw [hM]
    nlinarith [h2, hk]
  have hβpos : ∀ k, 0 < α k → 0 < α k + M⁻¹ * (L k - c k) := by
    intro k hk
    have h1 := hcM k hk
    have h2 := le_abs_self (c k)
    have h3 := hL0 k
    have h4 : M⁻¹ * (-(M * α k)) < M⁻¹ * (L k - c k) :=
      mul_lt_mul_of_pos_left (by linarith) hMi
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hM0.ne', one_mul] at h4
    linarith
  have hnot : ∀ k, α k = 0 → ¬ 0 < α k := by
    intro k hk h
    rw [hk] at h
    exact lt_irrefl (0 : ℝ) h
  refine ⟨fun k => α k + M⁻¹ * (L k - c k), fun k => ?_, ?_, fun k => ?_, fun k hk => ?_,
    f i₁, (hfZ i₁).2, ?_⟩
  · change 0 ≤ α k + M⁻¹ * (L k - c k)
    by_cases hk : 0 < α k
    · exact (hβpos k hk).le
    · have hα0 : α k = 0 := le_antisymm (not_lt.mp hk) (hα k)
      rw [hα0, hc0 k hk, sub_zero, zero_add]
      exact mul_nonneg hMi.le (hL0 k)
  · change u₀ = -∑ k, (α k + M⁻¹ * (L k - c k)) • z k
    have e : ∑ k, (α k + M⁻¹ * (L k - c k)) • z k
        = ∑ k, α k • z k + M⁻¹ • (∑ k, L k • z k - ∑ k, c k • z k) := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_smul, mul_smul, sub_smul]
    rw [e, hLsum, ← hc, sub_self, smul_zero, add_zero]
    exact hrep
  · change (α k + M⁻¹ * (L k - c k)) * (-inner ℝ u₀ (z k) - margin z u₀) = 0
    by_cases hk : IsSupportVector z u₀ k
    · have h' : -inner ℝ u₀ (z k) = margin z u₀ := hk
      rw [h', sub_self, mul_zero]
    · have hα0 := cert_eq_zero_of_not_support z hsl hk
      rw [hα0, hc0 k (hnot k hα0), hLZ k (fun h => hk h.1), sub_zero, mul_zero, add_zero,
        zero_mul]
  · exact hβpos k hk
  · change 0 < α (f i₁) + M⁻¹ * (L (f i₁) - c (f i₁))
    rw [(hfZ i₁).2, hc0 (f i₁) (hnot _ (hfZ i₁).2), sub_zero, zero_add]
    exact mul_pos hMi hLpos

/-- Some certificate `α` has a direction `v` orthogonal to the samples with `α i > 0` and
with `⟪v, z i⟫ ≤ -1` on the support vectors where `α` vanishes. -/
private theorem exists_cert_dir [FiniteDimensional ℝ V] (z : Fin n → V) (hsep : Separable z)
    {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) :
    ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ u₀ = -∑ i, α i • z i ∧
      (∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) ∧
      ∃ v : V, (∀ i, 0 < α i → inner ℝ v (z i) = 0) ∧
        ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1 := by
  classical
  have key : ∀ d : ℕ, ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) → u₀ = -∑ i, α i • z i →
      (∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) →
      n - (Finset.univ.filter fun i => 0 < α i).card = d →
      ∃ α' : Fin n → ℝ, (∀ i, 0 ≤ α' i) ∧ u₀ = -∑ i, α' i • z i ∧
        (∀ i, α' i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) ∧
        ∃ v : V, (∀ i, 0 < α' i → inner ℝ v (z i) = 0) ∧
          ∀ i, IsSupportVector z u₀ i → α' i = 0 → inner ℝ v (z i) ≤ -1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro α hα hrep hsl hd
      rcases cert_step z hα hrep hsl with ⟨v, hv1, hv2⟩ | ⟨β, hβ, hrepβ, hslβ, hpos, k, hk0, hkpos⟩
      · exact ⟨α, hα, hrep, hsl, v, hv1, hv2⟩
      · have hss : (Finset.univ.filter fun i => 0 < α i)
            ⊆ (Finset.univ.filter fun i => 0 < β i) := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos i (Finset.mem_filter.mp hi).2⟩
        have hsub : (Finset.univ.filter fun i => 0 < α i)
            ⊂ (Finset.univ.filter fun i => 0 < β i) := by
          refine (Finset.ssubset_iff_of_subset hss).mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkpos⟩, fun hmem => ?_⟩
          have h := (Finset.mem_filter.mp hmem).2
          rw [hk0] at h
          exact lt_irrefl (0 : ℝ) h
        have hlt := Finset.card_lt_card hsub
        have hle : (Finset.univ.filter fun i => 0 < β i).card ≤ n := by
          have h := Finset.card_le_univ (Finset.univ.filter fun i : Fin n => 0 < β i)
          rwa [Fintype.card_fin] at h
        exact ih (n - (Finset.univ.filter fun i => 0 < β i).card) (by omega) β hβ hrepβ hslβ
          rfl
  obtain ⟨α, hα, hrep, hsl⟩ := exists_dual_weights z hsep hu₀
  exact key _ α hα hrep hsl rfl

end

section

/-- If `x (t+1)² ≤ x t² + a t + b t * x t` from step `T` on, then
`x (T + k) ≤ 1 + x T + ∑_{j<k} (a (T+j) + b (T+j))`. -/
private theorem sq_step_bound (x a b : ℕ → ℝ) (T : ℕ) (hx : ∀ t, 0 ≤ x t) (ha : ∀ t, 0 ≤ a t)
    (hb : ∀ t, 0 ≤ b t)
    (h : ∀ k, x (T + (k + 1)) ^ 2 ≤ x (T + k) ^ 2 + a (T + k) + b (T + k) * x (T + k))
    (k : ℕ) :
    x (T + k) ≤ 1 + x T + ∑ j ∈ Finset.range k, (a (T + j) + b (T + j)) := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero, add_zero]
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨y, hy⟩ : ∃ y, y = 1 + x T + ∑ j ∈ Finset.range k, (a (T + j) + b (T + j)) :=
      ⟨_, rfl⟩
    rw [← hy] at ih
    have hs : 0 ≤ ∑ j ∈ Finset.range k, (a (T + j) + b (T + j)) :=
      Finset.sum_nonneg fun j _ => add_nonneg (ha _) (hb _)
    have hy1 : 1 ≤ y := by
      rw [hy]
      linarith [hx T]
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have hgoal : x (T + (k + 1)) ≤ y + (a (T + k) + b (T + k)) := by
      by_contra hlt
      push Not at hlt
      have h1 := h k
      have h2 := mul_nonneg (sub_nonneg.mpr ih) (add_nonneg (hx (T + k)) hy0)
      have h3 := mul_le_mul_of_nonneg_left ih (hb (T + k))
      have h4 := mul_nonneg (ha (T + k)) (sub_nonneg.mpr hy1)
      have h5 := mul_pos (sub_pos.mpr hlt)
        (show 0 < x (T + (k + 1)) + (y + (a (T + k) + b (T + k))) by
          linarith [hx (T + (k + 1)), ha (T + k), hb (T + k)])
      have h6 := mul_nonneg (add_nonneg (ha (T + k)) (hb (T + k))) hy0
      nlinarith [h1, h2, h3, h4, h5, h6, sq_nonneg (a (T + k) + b (T + k))]
    rw [hy] at hgoal
    linarith

private theorem one_lt_log_of_three_le {s : ℝ} (h : 3 ≤ s) : 1 < Real.log s := by
  have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three h)
  rwa [Real.log_exp] at h1

/-- `log y - log x ≤ (y - x) / x` for positive `x`, `y`. -/
private theorem log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have e : y / x - 1 = (y - x) / x := by
    rw [sub_div, div_self hx.ne']
  rw [e] at h1
  exact h1

private theorem inv_mul_log_sq_le {s : ℝ} (hs : 3 ≤ s) :
    1 / (s * Real.log s ^ 2) ≤ 1 / Real.log (s - 1) - 1 / Real.log s := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hA : 0 < Real.log (s - 1) := Real.log_pos (by linarith)
  have hAB : Real.log (s - 1) ≤ Real.log s := Real.log_le_log hs1 (by linarith)
  have hB : 0 < Real.log s := lt_of_lt_of_le hA hAB
  have hd := log_sub_log_le hs0 hs1
  have e : (s - 1 - s) / s = -(1 / s) := by ring
  rw [e] at hd
  have e2 : 1 / Real.log (s - 1) - 1 / Real.log s
      = (Real.log s - Real.log (s - 1)) / (Real.log (s - 1) * Real.log s) := by
    rw [div_sub_div _ _ hA.ne' hB.ne', one_mul, mul_one]
  have e3 : 1 / (s * Real.log s ^ 2) = 1 / s / Real.log s ^ 2 := by
    rw [div_div]
  rw [e2, e3]
  have hBB := mul_le_mul_of_nonneg_right hAB hB.le
  exact div_le_div₀ (by linarith) (by linarith) (mul_pos hA hB) (by nlinarith [hBB])

private theorem sum_inv_mul_log_sq_le (T : ℕ) (hT : 3 ≤ T) (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ) * Real.log ((T + j : ℕ) : ℝ) ^ 2)
      ≤ 1 / Real.log ((T : ℝ) - 1) - 1 / Real.log (((T + k : ℕ) : ℝ) - 1) := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero, add_zero, sub_self, le_refl]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h3 : (3 : ℝ) ≤ ((T + k : ℕ) : ℝ) := by
      exact_mod_cast le_trans hT (Nat.le_add_right T k)
    have h := inv_mul_log_sq_le h3
    have e : (((T + (k + 1) : ℕ) : ℝ) - 1) = ((T + k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    linarith

/-- `0 ≤ log (log (s + 1)) - log (log s) ≤ 1 / s` for `s ≥ 3`. -/
private theorem loglog_succ_sub_le {s : ℝ} (hs : 3 ≤ s) :
    0 ≤ Real.log (Real.log (s + 1)) - Real.log (Real.log s) ∧
      Real.log (Real.log (s + 1)) - Real.log (Real.log s) ≤ 1 / s := by
  have hs0 : 0 < s := by linarith
  have h1 := one_lt_log_of_three_le hs
  have hL : Real.log s ≤ Real.log (s + 1) := Real.log_le_log hs0 (by linarith)
  have hL0 : 0 < Real.log s := by linarith
  constructor
  · have h2 := Real.log_le_log hL0 hL
    linarith
  · have h2 := log_sub_log_le hL0 (lt_of_lt_of_le hL0 hL)
    have h3 := log_sub_log_le hs0 (show 0 < s + 1 by linarith)
    have e : (s + 1 - s) / s = 1 / s := by ring
    rw [e] at h3
    have hp : 0 ≤ 1 / s := div_nonneg zero_le_one hs0.le
    have h4 : (Real.log (s + 1) - Real.log s) / Real.log s ≤ 1 / s := by
      rw [div_le_iff₀ hL0]
      have h5 := mul_le_mul_of_nonneg_left h1.le hp
      linarith
    linarith

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem inner_eq_zero_of_mem_posSpan (z : Fin n → V) {α : Fin n → ℝ} {v : V}
    (hv : ∀ i, 0 < α i → inner ℝ v (z i) = 0) {x : V} (hx : x ∈ posSpan z α) :
    inner ℝ v x = 0 := by
  unfold posSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hv i hi
  | zero => exact inner_zero_right v
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

omit [NeZero n] in
/-- `κ` on the span of the samples with positive weight. -/
private theorem kappa_posSpan [FiniteDimensional ℝ V] (z : Fin n → V) {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ posSpan z α, κ * ‖x‖ ≤ wabs z α x := by
  have hK : IsCompact ((posSpan z α : Set V) ∩ Metric.sphere (0 : V) 1) :=
    (isCompact_sphere (0 : V) 1).inter_left (posSpan z α).isClosed_of_finiteDimensional
  have hnorm : ∀ v : V, v ∈ posSpan z α → v ≠ 0 →
      (‖v‖)⁻¹ • v ∈ (posSpan z α : Set V) ∩ Metric.sphere (0 : V) 1 := by
    intro v hv h0
    refine ⟨Submodule.smul_mem _ _ hv, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne']
  by_cases hne : ((posSpan z α : Set V) ∩ Metric.sphere (0 : V) 1).Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne (continuous_wabs z α).continuousOn
    have hκ : 0 < wabs z α v₀ := by
      refine lt_of_le_of_ne (wabs_nonneg z hα v₀) (fun h0 => ?_)
      have horth : ∀ i, 0 < α i → inner ℝ v₀ (z i) = 0 := by
        intro i hi
        have h' : wabs z α v₀ = 0 := h0.symm
        unfold wabs at h'
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (hα j) (abs_nonneg (inner ℝ v₀ (z j))))).mp h' i
          (Finset.mem_univ i)
        rcases mul_eq_zero.mp hall with h1 | h1
        · exact absurd h1 hi.ne'
        · exact abs_eq_zero.mp h1
      have hself := inner_eq_zero_of_mem_posSpan z horth (SetLike.mem_coe.mp hv₀.1)
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv₀.2] at hself
      norm_num at hself
    refine ⟨wabs z α v₀, hκ, fun v hv => ?_⟩
    by_cases h0 : v = 0
    · rw [h0, norm_zero, mul_zero]
      exact wabs_nonneg z hα 0
    · have hpos' : 0 < ‖v‖ := norm_pos_iff.mpr h0
      have hm := isMinOn_iff.mp hmin _ (hnorm v hv h0)
      rw [wabs_smul z α (inv_nonneg.mpr hpos'.le) v] at hm
      have h1 := mul_le_mul_of_nonneg_right hm hpos'.le
      rw [mul_assoc, mul_comm (wabs z α v), ← mul_assoc, inv_mul_cancel₀ hpos'.ne',
        one_mul] at h1
      exact h1
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    have h0 : v = 0 := by
      by_contra h
      exact hne ⟨_, hnorm v hv h⟩
    rw [h0, norm_zero, mul_zero]
    exact wabs_nonneg z hα 0

end

section

private theorem dlog_le {t : ℝ} (ht : 0 < t) : Real.log (t + 1) - Real.log t ≤ 1 / t := by
  have h := log_sub_log_le ht (by linarith : 0 < t + 1)
  simpa using h

private theorem inv_sub_dlog {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 / t - (Real.log (t + 1) - Real.log t)
      ∧ 1 / t - (Real.log (t + 1) - Real.log t) ≤ 1 / t ^ 2 := by
  refine ⟨by linarith [dlog_le ht], ?_⟩
  have h := log_sub_log_le (by linarith : 0 < t + 1) ht
  have e : (t - (t + 1)) / (t + 1) = -(1 / (t + 1)) := by
    field_simp; ring
  rw [e] at h
  have h2 : 1 / t - 1 / (t + 1) ≤ 1 / t ^ 2 := by
    rw [div_sub_div _ _ ht.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- `log L ≤ ε L - log ε - 1` for `ε, L > 0`. -/
private theorem log_le_lin {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    Real.log L ≤ ε * L - Real.log ε - 1 := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hε hL)
  rw [Real.log_mul hε.ne' hL.ne'] at h
  linarith

/-- For `t ≥ 1` and `p ≥ q`: `exp (-(p log t)) ≤ exp (-(q log t))`. -/
private theorem exp_neg_mul_log_le {p q t : ℝ} (ht : 1 ≤ t) (hpq : q ≤ p) :
    Real.exp (-(p * Real.log t)) ≤ Real.exp (-(q * Real.log t)) :=
  Real.exp_le_exp.mpr (by nlinarith [Real.log_nonneg ht])

/-- The error term of a sample with positive weight. -/
private theorem bound_pos {a c μp μm ω θ t : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hθp : θ ≤ μp / a)
    (hθm : θ ≤ 2 * μm / a) (ht : 1 ≤ t) :
    c * Real.exp (a * (-(Real.log t / a) + ω))
        * (Real.exp (μp * (-(Real.log t / a) + ω))
          + Real.exp (2 * μm * ((-(Real.log t / a) + ω) + 1 / a))) / a
      ≤ c / a * (Real.exp ((a + μp) * ω) + Real.exp ((a + 2 * μm) * ω + 2 * μm / a))
        * Real.exp (-((1 + θ) * Real.log t)) := by
  have e1 : Real.exp (a * (-(Real.log t / a) + ω)) * Real.exp (μp * (-(Real.log t / a) + ω))
      = Real.exp ((a + μp) * ω) * Real.exp (-((1 + μp / a) * Real.log t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have e2 : Real.exp (a * (-(Real.log t / a) + ω))
        * Real.exp (2 * μm * ((-(Real.log t / a) + ω) + 1 / a))
      = Real.exp ((a + 2 * μm) * ω + 2 * μm / a)
        * Real.exp (-((1 + 2 * μm / a) * Real.log t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have h1 := exp_neg_mul_log_le ht (by linarith : 1 + θ ≤ 1 + μp / a)
  have h2 := exp_neg_mul_log_le ht (by linarith : 1 + θ ≤ 1 + 2 * μm / a)
  have hca : 0 ≤ c / a := div_nonneg hc ha.le
  have lhs : c * Real.exp (a * (-(Real.log t / a) + ω))
        * (Real.exp (μp * (-(Real.log t / a) + ω))
          + Real.exp (2 * μm * ((-(Real.log t / a) + ω) + 1 / a))) / a
      = c / a * (Real.exp ((a + μp) * ω) * Real.exp (-((1 + μp / a) * Real.log t))
        + Real.exp ((a + 2 * μm) * ω + 2 * μm / a)
          * Real.exp (-((1 + 2 * μm / a) * Real.log t))) := by
    rw [← e1, ← e2]; ring
  rw [lhs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hca
  have p1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((a + μp) * ω)).le
  have p2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((a + 2 * μm) * ω + 2 * μm / a)).le
  nlinarith

/-- The error term of a degenerate support vector. -/
private theorem bound_deg {a c σ ω t : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (ht : 1 < t)
    (hσ : a * σ ≤ -Real.log t + a * ω - 2 * Real.log (Real.log t)) :
    2 * c * Real.exp (a * σ) / a
      ≤ 2 * c * Real.exp (a * ω) / a * (1 / (t * Real.log t ^ 2)) := by
  have hl : 0 < Real.log t := Real.log_pos ht
  have ht0 : 0 < t := by linarith
  have e : Real.exp (-Real.log t + a * ω - 2 * Real.log (Real.log t))
      = Real.exp (a * ω) * (1 / (t * Real.log t ^ 2)) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_log ht0,
      show 2 * Real.log (Real.log t) = Real.log (Real.log t ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
    field_simp
  have h := Real.exp_le_exp.mpr hσ
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * c / a)
  calc 2 * c * Real.exp (a * σ) / a = 2 * c / a * Real.exp (a * σ) := by ring
    _ ≤ 2 * c / a * (Real.exp (a * ω) * (1 / (t * Real.log t ^ 2))) := h2
    _ = _ := by ring

/-- The error term of a sample that is not a support vector. -/
private theorem bound_exp {a c σ K θ t : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hσ : a * σ ≤ -((1 + θ) * Real.log t) + K) :
    2 * c * Real.exp (a * σ) / a ≤ 2 * c * Real.exp K / a * Real.exp (-((1 + θ) * Real.log t)) := by
  have h := Real.exp_le_exp.mpr hσ
  rw [Real.exp_add] at h
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * c / a)
  calc 2 * c * Real.exp (a * σ) / a = 2 * c / a * Real.exp (a * σ) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The indicator of a positive weight. -/
private noncomputable def posInd (α : Fin n → ℝ) (i : Fin n) : ℝ := if 0 < α i then 1 else 0

/-- `(A/a) e^{a y} ≥ 2 b y - (2 b / a) |1 - log (2 b / A)|` (tangent line of `exp`). -/
private theorem exp_ge_linear {A a b y : ℝ} (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) :
    2 * b * y - 2 * b / a * |1 - Real.log (2 * b / A)| ≤ A / a * Real.exp (a * y) := by
  have hM : 0 < 2 * b / A := by positivity
  have h1 := Real.add_one_le_exp (a * y - Real.log (2 * b / A))
  rw [Real.exp_sub, Real.exp_log hM, le_div_iff₀ hM] at h1
  have h2 : (a * y - Real.log (2 * b / A) + 1) * (2 * b / A) * (A / a)
      = 2 * b * y + 2 * b / a * (1 - Real.log (2 * b / A)) := by
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos hA ha))
  rw [h2] at h3
  have h4 : -(2 * b / a * |1 - Real.log (2 * b / A)|) ≤ 2 * b / a * (1 - Real.log (2 * b / A)) := by
    have := neg_abs_le (1 - Real.log (2 * b / A))
    have hp : 0 ≤ 2 * b / a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hp]
  have e : Real.exp (a * y) * (A / a) = A / a * Real.exp (a * y) := by ring
  linarith [h3, h4, e]

/-- Per-sample lower bound: `[α > 0] (A/a) e^{a y} - α y ≥ α |y| - C`. -/
private theorem term_ge {A a α y : ℝ} (hA : 0 < A) (ha : 0 < a) (hα : 0 ≤ α) :
    α * |y| - (if 0 < α then 2 * α / a * |1 - Real.log (2 * α / A)| else 0)
      ≤ (if 0 < α then (1 : ℝ) else 0) * (A / a * Real.exp (a * y)) - α * y := by
  by_cases h : 0 < α
  · simp only [h, ite_true, one_mul]
    have hE : 0 ≤ A / a * Real.exp (a * y) := by positivity
    have hl := exp_ge_linear (y := y) hA ha h
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hy]
      have : 0 ≤ 2 * α / a * |1 - Real.log (2 * α / A)| := by positivity
      linarith
  · have h0 : α = 0 := le_antisymm (not_lt.mp h) hα
    simp [h0]

omit [NeZero n] in
/-- A shift `w` with `∑ i, [α i > 0] A exp (a ⟪w, z i⟫) • z i = ∑ i, α i • z i`. -/
private theorem exists_shift [FiniteDimensional ℝ V] (z : Fin n → V) {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∃ w : V, ∑ i, (posInd α i * (A * Real.exp (a * inner ℝ w (z i)))) • z i
      = ∑ i, α i • z i := by
  classical
  set W := posSpan z α with hW
  let F : V → ℝ := fun x => ∑ i, (posInd α i * (A / a * Real.exp (a * inner ℝ x (z i)))
    - α i * inner ℝ x (z i))
  let C : ℝ := ∑ i, (if 0 < α i then 2 * α i / a * |1 - Real.log (2 * α i / A)| else 0)
  have hFlow : ∀ x : V, wabs z α x - C ≤ F x := by
    intro x
    have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      term_ge (y := inner ℝ x (z i)) hA ha (hα i)
    rw [Finset.sum_sub_distrib] at h
    unfold wabs
    exact h
  have hFc : Continuous F := by
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.sub (continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner continuous_const))))) (continuous_const.mul
        (continuous_id.inner continuous_const))
  obtain ⟨κ, hκ, hκv⟩ := kappa_posSpan z hα
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|F 0| + C) / κ + 1 := ⟨_, rfl⟩
  have hKc : IsCompact ((W : Set V) ∩ Metric.closedBall (0 : V) R) :=
    (isCompact_closedBall (0 : V) R).inter_left W.isClosed_of_finiteDimensional
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hne : ((W : Set V) ∩ Metric.closedBall (0 : V) R).Nonempty :=
    ⟨0, W.zero_mem, Metric.mem_closedBall_self hR0⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hne hFc.continuousOn
  have hglob : ∀ x ∈ W, F x₀ ≤ F x := by
    intro x hx
    by_cases hxR : ‖x‖ ≤ R
    · exact isMinOn_iff.mp hmin x ⟨hx, mem_closedBall_zero_iff.mpr hxR⟩
    · have h1 := hκv x hx
      have h2 := hFlow x
      have h3 := isMinOn_iff.mp hmin 0 ⟨W.zero_mem, Metric.mem_closedBall_self hR0⟩
      have h4 : κ * R < κ * ‖x‖ := mul_lt_mul_of_pos_left (not_le.mp hxR) hκ
      have h5 : κ * R = |F 0| + C + κ := by rw [hR]; field_simp
      have h6 := le_abs_self (F 0)
      linarith
  -- the gradient at the minimiser
  let c : Fin n → ℝ := fun i => posInd α i * (A * Real.exp (a * inner ℝ x₀ (z i))) - α i
  let g : V := ∑ i, c i • z i
  have hgW : g ∈ W := by
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : 0 < α i
    · exact Submodule.smul_mem _ _ (mem_posSpan z α hi)
    · have h0 : α i = 0 := le_antisymm (not_lt.mp hi) (hα i)
      have : c i = 0 := by simp [c, posInd, h0]
      rw [this, zero_smul]
      exact W.zero_mem
  have hderiv : HasDerivAt (fun τ : ℝ => F (x₀ + τ • g)) (∑ i, c i * inner ℝ g (z i)) 0 := by
    have hfun : (fun τ : ℝ => F (x₀ + τ • g)) = fun τ => ∑ i,
        (posInd α i * (A / a * Real.exp (a * (inner ℝ x₀ (z i) + τ * inner ℝ g (z i))))
          - α i * (inner ℝ x₀ (z i) + τ * inner ℝ g (z i))) := by
      funext τ
      simp only [F, inner_add_left, real_inner_smul_left]
    rw [hfun]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun τ : ℝ => inner ℝ x₀ (z i) + τ * inner ℝ g (z i))
        (inner ℝ g (z i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ g (z i))).const_add
        (inner ℝ x₀ (z i))
    have hexp := ((Real.hasDerivAt_exp _).comp 0 (hlin.const_mul a))
    have h1 := (hexp.const_mul (A / a)).const_mul (posInd α i)
    have h2 := hlin.const_mul (α i)
    have := h1.sub h2
    convert this using 1
    · rfl
    · have ha0 : a ≠ 0 := ha.ne'
      simp only [c, zero_mul, add_zero]
      field_simp
  have hlocmin : IsLocalMin (fun τ : ℝ => F (x₀ + τ • g)) 0 := by
    refine Filter.Eventually.of_forall fun τ => ?_
    simp only [zero_smul, add_zero]
    exact hglob _ (W.add_mem hx₀.1 (W.smul_mem τ hgW))
  have hz := hlocmin.hasDerivAt_eq_zero hderiv
  have hgg : inner ℝ g g = ∑ i, c i * inner ℝ g (z i) := by
    simp only [g]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
  rw [← hgg, real_inner_self_eq_norm_sq] at hz
  have hg0 : g = 0 := by
    have : ‖g‖ = 0 := by nlinarith [norm_nonneg g]
    exact norm_eq_zero.mp this
  refine ⟨x₀, ?_⟩
  have : ∑ i, c i • z i = 0 := hg0
  simp only [c, sub_smul, Finset.sum_sub_distrib] at this
  exact sub_eq_zero.mp this

end

section

/-- `y e^{-a y} ≤ 1 / a`. -/
private theorem mul_exp_neg_le {a y : ℝ} (ha : 0 < a) : y * Real.exp (-(a * y)) ≤ 1 / a := by
  have h1 := Real.add_one_le_exp (a * y)
  have h2 : Real.exp (a * y) * Real.exp (-(a * y)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-(a * y))
  rw [le_div_iff₀ ha]
  nlinarith

/-- A sample without positive weight: `f y ≤ c e^{aσ} / a`. -/
private theorem term_le_of_upper {f a c s σ y : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hf0 : 0 ≤ f)
    (hf : f ≤ c * Real.exp (a * s)) (hs : s ≤ σ - y) :
    f * y ≤ c * Real.exp (a * σ) / a := by
  have hR : 0 ≤ c * Real.exp (a * σ) / a := by positivity
  rcases le_or_gt y 0 with hy | hy
  · nlinarith
  · have e1 : Real.exp (a * s) ≤ Real.exp (a * σ) * Real.exp (-(a * y)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h1 : f ≤ c * Real.exp (a * σ) * Real.exp (-(a * y)) := by
      have := mul_le_mul_of_nonneg_left e1 hc
      linarith [this, hf, show c * (Real.exp (a * σ) * Real.exp (-(a * y)))
        = c * Real.exp (a * σ) * Real.exp (-(a * y)) by ring]
    have h2 := mul_exp_neg_le (y := y) ha
    have hce : 0 ≤ c * Real.exp (a * σ) := by positivity
    calc f * y ≤ c * Real.exp (a * σ) * Real.exp (-(a * y)) * y :=
          mul_le_mul_of_nonneg_right h1 hy.le
      _ = c * Real.exp (a * σ) * (y * Real.exp (-(a * y))) := by ring
      _ ≤ c * Real.exp (a * σ) * (1 / a) := mul_le_mul_of_nonneg_left h2 hce
      _ = c * Real.exp (a * σ) / a := by ring

/-- A sample with positive weight: `(f - K) y ≤ K e^{μ₊σ}/a + K e^{2μ₋(σ + 1/a)}/a`. -/
private theorem term_le_sv {f a c μp μm s σ y K : ℝ} (ha : 0 < a) (hc : 0 < c) (hμp : 0 < μp)
    (hμm : 0 < μm) (hK : K = c * Real.exp (a * σ)) (hs : s = σ - y)
    (hup : f ≤ c * (1 + Real.exp (μp * s)) * Real.exp (a * s))
    (hlo : c * (1 - Real.exp (μm * s)) * Real.exp (a * s) ≤ f)
    (hε : Real.exp (μm * s) ≤ 1 / 2) :
    (f - K) * y ≤ K * Real.exp (μp * σ) / a + K * Real.exp (2 * μm * (σ + 1 / a)) / a := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have hA : 0 ≤ K * Real.exp (μp * σ) / a := by positivity
  have hB : 0 ≤ K * Real.exp (2 * μm * (σ + 1 / a)) / a := by positivity
  have hes : c * Real.exp (a * s) = K * Real.exp (-(a * y)) := by
    rw [hK, hs, mul_assoc, ← Real.exp_add]
    ring_nf
  rcases le_or_gt 0 y with hy | hy
  · -- `y ≥ 0`: the upper tail bound
    have hE : Real.exp (μp * s) ≤ Real.exp (μp * σ) :=
      Real.exp_le_exp.mpr (by rw [hs]; nlinarith)
    have hey : Real.exp (-(a * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hey0 := Real.exp_pos (-(a * y))
    have h1 : f ≤ K * Real.exp (-(a * y)) * (1 + Real.exp (μp * σ)) := by
      have e : c * (1 + Real.exp (μp * s)) * Real.exp (a * s)
          = K * Real.exp (-(a * y)) * (1 + Real.exp (μp * s)) := by
        rw [← hes]; ring
      rw [e] at hup
      have := mul_le_mul_of_nonneg_left (add_le_add_left hE 1)
        (mul_pos hK0 hey0).le
      linarith
    have h2 : f - K ≤ K * Real.exp (μp * σ) * Real.exp (-(a * y)) := by
      have := mul_le_mul_of_nonneg_left hey hK0.le
      nlinarith
    have h3 := mul_exp_neg_le (y := y) ha
    have hKE : 0 ≤ K * Real.exp (μp * σ) := by positivity
    have h4 : (f - K) * y ≤ K * Real.exp (μp * σ) * (y * Real.exp (-(a * y))) := by
      have := mul_le_mul_of_nonneg_right h2 hy
      linarith [this, show K * Real.exp (μp * σ) * Real.exp (-(a * y)) * y
        = K * Real.exp (μp * σ) * (y * Real.exp (-(a * y))) by ring]
    have h5 := mul_le_mul_of_nonneg_left h3 hKE
    have e : K * Real.exp (μp * σ) * (1 / a) = K * Real.exp (μp * σ) / a := by ring
    linarith
  · -- `y < 0`: the lower tail bound, `p = -y`
    set p := -y with hp
    have hp0 : 0 < p := by linarith
    set ε := Real.exp (μm * s) with hεdef
    have hε0 : 0 < ε := Real.exp_pos _
    have hlin : 1 + a * p ≤ Real.exp (a * p) := by
      have := Real.add_one_le_exp (a * p); linarith
    have e2 : Real.exp (-(a * y)) = Real.exp (a * p) := by rw [hp]; congr 1; ring
    have h1 : K * (1 + a * p) * (1 - ε) ≤ f := by
      have hl : c * (1 - ε) * Real.exp (a * s) = K * Real.exp (a * p) * (1 - ε) := by
        rw [← e2, ← hes]; ring
      rw [hl] at hlo
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hK0.le)
        (by linarith : (0 : ℝ) ≤ 1 - ε)
      linarith
    have h2 : (f - K) * y ≤ K * p * (ε - a * p / 2) := by
      have : (f - K) * y = (K - f) * p := by rw [hp]; ring
      rw [this]
      have h3 : K - f ≤ K * (ε - a * p / 2) := by
        have h7 := mul_nonneg (mul_nonneg hK0.le (mul_pos ha hp0).le)
          (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)
        have e : K * (1 + a * p) * (1 - ε) = K - K * ε + K * (a * p) - K * (a * p) * ε := by ring
        have e' : K * (a * p) * (1 / 2 - ε) = K * (a * p) / 2 - K * (a * p) * ε := by ring
        rw [e] at h1
        rw [e'] at h7
        nlinarith
      nlinarith
    rcases le_or_gt ε (a * p / 2) with hc1 | hc1
    · have : K * p * (ε - a * p / 2) ≤ 0 := by
        have := mul_pos hK0 hp0
        nlinarith
      linarith
    · -- then `a p < 2 ε ≤ 1`, so `s < σ + 1/a` and `ε ≤ e^{μ₋(σ + 1/a)}`
      have hap : a * p < 1 := by linarith
      have hsl : s ≤ σ + 1 / a := by
        have : p ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
        rw [hs]; linarith
      have hεb : ε ≤ Real.exp (μm * (σ + 1 / a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsl hμm.le)
      have hq : K * p * (ε - a * p / 2) ≤ K * ε ^ 2 / (2 * a) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (a * p - ε), hK0]
      have hsq : ε ^ 2 ≤ Real.exp (2 * μm * (σ + 1 / a)) := by
        have e : Real.exp (2 * μm * (σ + 1 / a)) = Real.exp (μm * (σ + 1 / a)) ^ 2 := by
          rw [sq, ← Real.exp_add]; ring_nf
        rw [e]
        exact pow_le_pow_left₀ hε0.le hεb 2
      have h4 : K * ε ^ 2 / (2 * a) ≤ K * Real.exp (2 * μm * (σ + 1 / a)) / a := by
        rw [div_le_div_iff₀ (by positivity) ha]
        have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hK0.le) ha.le
        have h6 : 0 ≤ K * Real.exp (2 * μm * (σ + 1 / a)) * a := by positivity
        nlinarith
      linarith

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}
variable {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}

/-- No loss in the class has `β < 0`. -/
private theorem IsSmoothTailLoss.beta_nonneg (h : IsSmoothTailLoss φ φ' β c a μp μm up um) :
    0 ≤ β := by
  by_contra hb
  push Not at hb
  have hp := h.pos 0
  have hnb : 0 < -β := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * φ 0 / (-β) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by linarith) hnb.le
  have hqe : q * (-β) = 2 * φ 0 := by rw [hq]; exact div_mul_cancel₀ _ hnb.ne'
  have h1 := h.smooth 0 (q + 1)
  have h2 := h.smooth 0 (-(q + 1))
  have p1 := h.pos (0 + (q + 1))
  have p2 := h.pos (0 + -(q + 1))
  have hdd : 0 ≤ (q + 1) ^ 2 - (q + 1) := by nlinarith
  nlinarith [mul_nonneg hnb.le hdd]

/-- Smoothness of the averaged loss with the second-moment bound `L`:
`R (w + v) ≤ R w + ⟪G w, v⟫ + (β/2) L ‖v‖²`. -/
private theorem genLoss_add_le_L [NeZero n] (hβ : 0 ≤ β)
    (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2) (w v : V) :
    genLoss φ z (w + v)
      ≤ genLoss φ z w + inner ℝ (gradGenLoss φ' z w) v + β / 2 * L * ‖v‖ ^ 2 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn.le
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      φ (inner ℝ (w + v) (z i))
        ≤ φ (inner ℝ w (z i)) + inner ℝ (φ' (inner ℝ w (z i)) • z i) v
          + β / 2 * (inner ℝ v (z i)) ^ 2 := by
    intro i _
    have hs := hsm (inner ℝ w (z i)) (inner ℝ v (z i))
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v (z i)]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum hn0
  have hLv := mul_le_mul_of_nonneg_left (hL v) (by linarith : (0 : ℝ) ≤ β / 2)
  unfold genLoss gradGenLoss
  rw [real_inner_smul_left, sum_inner]
  nlinarith [hm, hLv]

/-- One step of gradient descent with the second-moment bound:
`R (w - η G w) ≤ R w - η (1 - η β L / 2) ‖G w‖²`. -/
private theorem genLoss_step_le_L [NeZero n] (hβ : 0 ≤ β)
    (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (w : V) :
    genLoss φ z (w - η • gradGenLoss φ' z w)
      ≤ genLoss φ z w - η * (1 - η * β * L / 2) * ‖gradGenLoss φ' z w‖ ^ 2 := by
  have e2 : ‖-(η • gradGenLoss φ' z w)‖ = η * ‖gradGenLoss φ' z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have e1 : inner ℝ (gradGenLoss φ' z w) (-(η • gradGenLoss φ' z w))
      = -(η * ‖gradGenLoss φ' z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hs := genLoss_add_le_L hβ hsm z hL w (-(η • gradGenLoss φ' z w))
  rw [← sub_eq_add_neg w (η • gradGenLoss φ' z w), e1, e2] at hs
  nlinarith [hs]

/-- `∑ ‖G(w t)‖² < ∞` along gradient descent, for `η β L < 2`. -/
private theorem summable_sq_norm_gradGen [NeZero n] (h : IsSmoothTailLoss φ φ' β c a μp μm up um)
    (z : Fin n → V) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) :
    Summable (fun t => ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2) := by
  have hβ := h.beta_nonneg
  have hκ : 0 < η * (1 - η * β * L / 2) := mul_pos hη (by linarith)
  have hR0 : ∀ w : V, 0 ≤ genLoss φ z w := fun w =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => (h.pos _).le)
  have hpart : ∀ T : ℕ, ∑ t ∈ Finset.range T,
      η * (1 - η * β * L / 2) * ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2
        ≤ genLoss φ z w₀ - genLoss φ z (gdGenFrom φ' z η w₀ T) := by
    intro T
    induction T with
    | zero => simp [gdGenFrom_zero]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have hs := genLoss_step_le_L hβ h.smooth z hL hη (gdGenFrom φ' z η w₀ T)
      rw [← gdGenFrom_succ] at hs
      linarith
  refine summable_of_sum_range_le (c := genLoss φ z w₀ / (η * (1 - η * β * L / 2)))
    (fun t => sq_nonneg _) (fun T => ?_)
  rw [le_div_iff₀ hκ]
  have e := (Finset.mul_sum (Finset.range T)
    (fun t => ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2) (η * (1 - η * β * L / 2))).symm
  have hp := hpart T
  have hRT := hR0 (gdGenFrom φ' z η w₀ T)
  rw [e] at hp
  linarith

/-- With `u` separating the data: `φ'(s_j) (-⟪u, z j⟫) ≤ n ‖u‖ ‖G‖`. -/
private theorem deriv_mul_le_norm_grad [NeZero n] (hpos : ∀ s, 0 < φ' s) (z : Fin n → V) (u : V)
    (hu : ∀ i, inner ℝ u (z i) < 0) (w : V) (j : Fin n) :
    φ' (inner ℝ w (z j)) * (-inner ℝ u (z j))
      ≤ (n : ℝ) * (‖u‖ * ‖gradGenLoss φ' z w‖) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hI : inner ℝ u (gradGenLoss φ' z w)
      = (n : ℝ)⁻¹ * ∑ i, φ' (inner ℝ w (z i)) * inner ℝ u (z i) := by
    unfold gradGenLoss
    rw [real_inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
  have hsingle : φ' (inner ℝ w (z j)) * (-inner ℝ u (z j))
      ≤ ∑ i, φ' (inner ℝ w (z i)) * (-inner ℝ u (z i)) :=
    Finset.single_le_sum (f := fun i => φ' (inner ℝ w (z i)) * (-inner ℝ u (z i)))
      (fun i _ => mul_nonneg (hpos _).le (by linarith [hu i])) (Finset.mem_univ j)
  have hneg : ∑ i, φ' (inner ℝ w (z i)) * (-inner ℝ u (z i))
      = -(∑ i, φ' (inner ℝ w (z i)) * inner ℝ u (z i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs : -inner ℝ u (gradGenLoss φ' z w) ≤ ‖u‖ * ‖gradGenLoss φ' z w‖ :=
    le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
  rw [hI] at hcs
  have h2 := mul_le_mul_of_nonneg_left hcs hn.le
  have e : (n : ℝ) * -((n : ℝ)⁻¹ * ∑ i, φ' (inner ℝ w (z i)) * inner ℝ u (z i))
      = -(∑ i, φ' (inner ℝ w (z i)) * inner ℝ u (z i)) := by
    rw [mul_neg, mul_inv_cancel_left₀ hn.ne']
  linarith [hsingle, hneg, h2, e]

/-- Every sample goes to the tail along gradient descent: `⟪w t, z j⟫ → -∞`. -/
private theorem tendsto_inner_gdGen_atBot [NeZero n] (h : IsSmoothTailLoss φ φ' β c a μp μm up um)
    (z : Fin n → V) (hsep : Separable z) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) (j : Fin n) :
    Tendsto (fun t => inner ℝ (gdGenFrom φ' z η w₀ t) (z j)) atTop atBot := by
  have hG2 := (summable_sq_norm_gradGen h z hL w₀ hη hηβ).tendsto_atTop_zero
  have hG : Tendsto (fun t => ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hG2
    have e : ∀ t : ℕ, Real.sqrt (‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2)
        = ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ := fun t => Real.sqrt_sq (norm_nonneg _)
    simp only [Function.comp_def, e, Real.sqrt_zero] at hc
    exact hc
  obtain ⟨u, hu⟩ := hsep
  have hc : 0 < -inner ℝ u (z j) := by linarith [hu j]
  have hlim : Tendsto (fun t => (n : ℝ) * ‖u‖ / (-inner ℝ u (z j))
      * ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖) atTop (𝓝 0) := by
    simpa using hG.const_mul ((n : ℝ) * ‖u‖ / (-inner ℝ u (z j)))
  have hφ' : Tendsto (fun t => φ' (inner ℝ (gdGenFrom φ' z η w₀ t) (z j))) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => (h.deriv_pos _).le) (fun t => ?_) hlim
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hb := deriv_mul_le_norm_grad h.deriv_pos z u hu (gdGenFrom φ' z η w₀ t) j
    nlinarith [hb]
  rw [tendsto_atBot]
  intro S
  obtain ⟨m, hm, hmS⟩ := h.deriv_lower S
  filter_upwards [hφ'.eventually (gt_mem_nhds hm)] with t ht
  by_contra hlt
  push Not at hlt
  exact absurd (hmS _ hlt.le) (not_le.mpr ht)

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]
variable {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}

private theorem tail_upper (h : IsSmoothTailLoss φ φ' β c a μp μm up um) {s : ℝ} (hs : s < -up) :
    φ' s ≤ c * (1 + Real.exp (μp * s)) * Real.exp (a * s) := by
  obtain ⟨_, _, _, _, _, _, hU, _⟩ := h.tail
  have h1 := hU (-s) (by linarith)
  simp only [neg_neg, mul_neg] at h1
  exact h1

private theorem tail_lower (h : IsSmoothTailLoss φ φ' β c a μp μm up um) {s : ℝ} (hs : s < -um) :
    c * (1 - Real.exp (μm * s)) * Real.exp (a * s) ≤ φ' s := by
  obtain ⟨_, _, _, _, _, _, _, hL⟩ := h.tail
  have h1 := hL (-s) (by linarith)
  simp only [neg_neg, mul_neg] at h1
  exact h1

/-- The depth from which the tail bounds apply. -/
private noncomputable def tailDepth (μm up um : ℝ) : ℝ := up + um + Real.log 2 / μm + 1

/-- One summand, for `s = σ - y` deep in the tail. -/
private theorem sample_term_le (h : IsSmoothTailLoss φ φ' β c a μp μm up um) {s σ y : ℝ} {p : ℝ}
    (hp : p = 0 ∨ p = 1) (hs : s = σ - y) (hdeep : s ≤ -tailDepth μm up um) :
    (φ' s - p * (c * Real.exp (a * σ))) * y
      ≤ (if p = 1 then c * Real.exp (a * σ)
            * (Real.exp (μp * σ) + Real.exp (2 * μm * (σ + 1 / a))) / a
          else 2 * c * Real.exp (a * σ) / a) := by
  obtain ⟨hc, ha, hμp, hμm, hup, hum, _, _⟩ := h.tail
  have hl2 : 0 < Real.log 2 / μm := div_pos (Real.log_pos one_lt_two) hμm
  unfold tailDepth at hdeep
  have hsu : s < -up := by linarith
  have hsm : s < -um := by linarith
  have hs0 : s ≤ 0 := by linarith
  have hU := tail_upper h hsu
  have hL := tail_lower h hsm
  rcases hp with rfl | rfl
  · rw [ite_eq_right zero_ne_one, zero_mul, sub_zero]
    have hE : Real.exp (μp * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hf : φ' s ≤ (2 * c) * Real.exp (a * s) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_left hE 1) hc.le) (Real.exp_pos (a * s)).le
      linarith
    have := term_le_of_upper ha (by linarith : (0 : ℝ) ≤ 2 * c) (h.deriv_pos s).le hf
      (le_of_eq hs)
    linarith
  · rw [ite_eq_left rfl, one_mul]
    have hε : Real.exp (μm * s) ≤ 1 / 2 := by
      have h1 : μm * s ≤ -Real.log 2 := by
        have : μm * (Real.log 2 / μm) = Real.log 2 := by field_simp
        nlinarith
      calc Real.exp (μm * s) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr h1
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
    have := term_le_sv ha hc hμp hμm rfl hs hU hL hε
    have e : c * Real.exp (a * σ) * Real.exp (μp * σ) / a
        + c * Real.exp (a * σ) * Real.exp (2 * μm * (σ + 1 / a)) / a
        = c * Real.exp (a * σ) * (Real.exp (μp * σ) + Real.exp (2 * μm * (σ + 1 / a))) / a := by
      ring
    linarith

omit [NeZero n] in
private theorem posInd_cases (α : Fin n → ℝ) (i : Fin n) : posInd α i = 0 ∨ posInd α i = 1 := by
  unfold posInd; split_ifs <;> simp

/-- The inner product of a remainder `r` with one step, written as one sum over the samples. -/
private theorem inner_identity (z : Fin n → V) (φ' : ℝ → ℝ) {α : Fin n → ℝ} {u₀ wt r w : V}
    {A a γ η c t : ℝ} (hrep : u₀ = -∑ i, α i • z i)
    (hshift : ∑ i, (posInd α i * (A * Real.exp (a * inner ℝ wt (z i)))) • z i
      = ∑ i, α i • z i)
    (hA : A = a * γ * η * c / n) (ha : a ≠ 0) (hγ : γ ≠ 0) (ht : t ≠ 0) :
    -(η * inner ℝ r (gradGenLoss φ' z w)) - 1 / (a * γ * t) * inner ℝ r u₀
      = η / n * ∑ i, (φ' (inner ℝ w (z i))
          - posInd α i * (c * t⁻¹ * Real.exp (a * inner ℝ wt (z i)))) * (-inner ℝ r (z i)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 := inner_gradGenLoss_right φ' z w r
  have h2 : inner ℝ r u₀
      = -∑ i, posInd α i * (A * Real.exp (a * inner ℝ wt (z i))) * inner ℝ r (z i) := by
    rw [hrep, inner_neg_right, ← hshift, inner_sum]
    simp only [real_inner_smul_right]
  rw [h1, h2]
  simp only [Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA]
  field_simp
  ring

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- `⟪w t, z i⟫` for a zero remainder. -/
private noncomputable def sig (z : Fin n → V) (u₀ wt v : V) (a γ : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  Real.log t / (a * γ) * inner ℝ u₀ (z i) + inner ℝ wt (z i)
    + 2 * Real.log (Real.log t) / a * inner ℝ v (z i)

/-- The bound of `sample_term_le`. -/
private noncomputable def eTerm (α : Fin n → ℝ) (c a μp μm σ : ℝ) (i : Fin n) : ℝ :=
  if posInd α i = 1 then c * Real.exp (a * σ)
      * (Real.exp (μp * σ) + Real.exp (2 * μm * (σ + 1 / a))) / a
    else 2 * c * Real.exp (a * σ) / a

/-- The summable profile. -/
private noncomputable def Fb (θ t : ℝ) : ℝ :=
  Real.exp (-((1 + θ) * Real.log t)) + 1 / (t * Real.log t ^ 2)

private theorem Fb_nonneg (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Fb θ t := by
  unfold Fb; positivity

omit [NeZero n] in
private theorem posInd_eq_one {α : Fin n → ℝ} {i : Fin n} : posInd α i = 1 ↔ 0 < α i := by
  unfold posInd; split_ifs with h <;> simp [h]

/-- `2 K log log t ≤ θ log t + C` for `t ≥ 3`. -/
private theorem exists_loglog_le {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ t → 2 * K * Real.log (Real.log t) ≤ θ * Real.log t + C := by
  set ε := θ / (2 * K + 1) with hε
  have hε0 : 0 < ε := div_pos hθ (by linarith)
  refine ⟨2 * K * |Real.log ε + 1|, fun t ht => ?_⟩
  have hl := one_lt_log_of_three_le ht
  have h1 := log_le_lin hε0 (by linarith : 0 < Real.log t)
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * K)
  have h3 : 2 * K * ε ≤ θ := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ Real.log t)
  have h5 : -(Real.log ε + 1) ≤ |Real.log ε + 1| := neg_le_abs _
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * K)
  nlinarith

/-- Each sample's error term is `O(Fb θ t)`. -/
private theorem exists_eTerm_le (z : Fin n → V) {u₀ wt v : V} {α : Fin n → ℝ} {a c μp μm γ δ θ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hγ : 0 < γ) (hγdef : γ = margin z u₀) (hδ : 0 < δ)
    (hgap : ∀ i, ¬ IsSupportVector z u₀ i → margin z u₀ + δ ≤ -inner ℝ u₀ (z i))
    (hθp : θ ≤ μp / a) (hθm : θ ≤ 2 * μm / a) (hθd : θ ≤ δ / (2 * γ))
    (hα : ∀ i, 0 ≤ α i) (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0)
    (hvo : ∀ i, 0 < α i → inner ℝ v (z i) = 0)
    (hvd : ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1) (i : Fin n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 3 ≤ t →
      eTerm α c a μp μm (sig z u₀ wt v a γ i t) i ≤ B * Fb θ t := by
  set ω := inner ℝ wt (z i) with hω
  have hga : a * γ ≠ 0 := (mul_pos ha hγ).ne'
  by_cases hpos : 0 < α i
  · -- positive weight: a support vector with `⟪v, z i⟫ = 0`
    have hsv : inner ℝ u₀ (z i) = -γ := by
      have h1 := hsl i
      have h2 : -inner ℝ u₀ (z i) - margin z u₀ = 0 :=
        (mul_eq_zero.mp h1).resolve_left hpos.ne'
      rw [hγdef]; linarith
    refine ⟨c / a * (Real.exp ((a + μp) * ω) + Real.exp ((a + 2 * μm) * ω + 2 * μm / a)),
      by positivity, fun t ht => ?_⟩
    have hσ : sig z u₀ wt v a γ i t = -(Real.log t / a) + ω := by
      unfold sig
      rw [hsv, hvo i hpos, ← hω]
      field_simp
      ring
    unfold eTerm
    rw [ite_eq_left (posInd_eq_one.mpr hpos), hσ]
    have hb := bound_pos (ω := ω) ha hc.le hθp hθm (by linarith : (1 : ℝ) ≤ t)
    have hF : Real.exp (-((1 + θ) * Real.log t)) ≤ Fb θ t := by
      unfold Fb
      have : 0 ≤ 1 / (t * Real.log t ^ 2) := by
        have : 0 < t := by linarith
        positivity
      linarith
    have hB0 : 0 ≤ c / a * (Real.exp ((a + μp) * ω) + Real.exp ((a + 2 * μm) * ω + 2 * μm / a)) :=
      by positivity
    exact le_trans hb (mul_le_mul_of_nonneg_left hF hB0)
  · have hα0 : α i = 0 := le_antisymm (not_lt.mp hpos) (hα i)
    have hp0 : ¬ posInd α i = 1 := fun h => hpos (posInd_eq_one.mp h)
    by_cases hsv : IsSupportVector z u₀ i
    · -- a degenerate support vector
      refine ⟨2 * c * Real.exp (a * ω) / a, by positivity, fun t ht => ?_⟩
      have hl := one_lt_log_of_three_le ht
      have hlg : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hl.le
      have hu : inner ℝ u₀ (z i) = -γ := by
        have : -inner ℝ u₀ (z i) = margin z u₀ := hsv
        rw [hγdef]; linarith
      have hvz := hvd i hsv hα0
      have hσ : a * sig z u₀ wt v a γ i t
          ≤ -Real.log t + a * ω - 2 * Real.log (Real.log t) := by
        unfold sig
        rw [hu, ← hω]
        have e : a * (Real.log t / (a * γ) * -γ + ω
            + 2 * Real.log (Real.log t) / a * inner ℝ v (z i))
            = -Real.log t + a * ω + 2 * Real.log (Real.log t) * inner ℝ v (z i) := by
          field_simp
        rw [e]
        nlinarith
      unfold eTerm
      rw [ite_eq_right hp0]
      have hb := bound_deg ha hc.le (by linarith : (1 : ℝ) < t) hσ
      have hF : 1 / (t * Real.log t ^ 2) ≤ Fb θ t := by
        unfold Fb
        linarith [Real.exp_pos (-((1 + θ) * Real.log t))]
      exact le_trans hb (mul_le_mul_of_nonneg_left hF (by positivity))
    · -- not a support vector
      obtain ⟨K, hK⟩ := exists_loglog_le (K := ‖v‖ * ‖z i‖)
        (mul_nonneg (norm_nonneg v) (norm_nonneg (z i))) (by positivity : 0 < δ / (2 * γ))
      refine ⟨2 * c * Real.exp (a * ω + K) / a, by positivity, fun t ht => ?_⟩
      have hl := one_lt_log_of_three_le ht
      have hlg : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hl.le
      have hu : inner ℝ u₀ (z i) ≤ -(γ + δ) := by
        have := hgap i hsv
        rw [hγdef]; linarith
      have hvz : inner ℝ v (z i) ≤ ‖v‖ * ‖z i‖ := real_inner_le_norm v (z i)
      have hKt := hK t ht
      have hσ : a * sig z u₀ wt v a γ i t ≤ -((1 + θ) * Real.log t) + (a * ω + K) := by
        unfold sig
        rw [← hω]
        have e : a * (Real.log t / (a * γ) * inner ℝ u₀ (z i) + ω
            + 2 * Real.log (Real.log t) / a * inner ℝ v (z i))
            = Real.log t / γ * inner ℝ u₀ (z i) + a * ω
              + 2 * Real.log (Real.log t) * inner ℝ v (z i) := by
          field_simp
        rw [e]
        have h1 : Real.log t / γ * inner ℝ u₀ (z i) ≤ -((1 + δ / γ) * Real.log t) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hγ]
          have := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ Real.log t)
          have e2 : -((1 + δ / γ) * Real.log t) * γ = Real.log t * -(γ + δ) := by
            field_simp
          linarith
        have h2 := mul_le_mul_of_nonneg_left hvz (by linarith : (0 : ℝ) ≤ 2 * Real.log (Real.log t))
        have h3 : θ * Real.log t ≤ δ / (2 * γ) * Real.log t :=
          mul_le_mul_of_nonneg_right hθd (by linarith)
        have e3 : (1 + δ / γ) * Real.log t = Real.log t + 2 * (δ / (2 * γ) * Real.log t) := by
          field_simp
        nlinarith
      unfold eTerm
      rw [ite_eq_right hp0]
      have hb := bound_exp ha hc.le hσ
      have hF : Real.exp (-((1 + θ) * Real.log t)) ≤ Fb θ t := by
        unfold Fb
        have : 0 ≤ 1 / (t * Real.log t ^ 2) := by
          have : 0 < t := by linarith
          positivity
        linarith
      exact le_trans hb (mul_le_mul_of_nonneg_left hF (by positivity))

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]
variable {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}

private theorem rpow_inv_eq_exp {m θ : ℝ} (hm : 0 < m) :
    Real.exp (-((1 + θ) * Real.log m)) = (m ^ (1 + θ))⁻¹ := by
  rw [Real.rpow_def_of_pos hm, ← Real.exp_neg, mul_comm]

private theorem sq_add3_le (x y w : ℝ) : (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (x - w)]

/-- One step of the remainder recursion: the squared norm of the remainder grows at most by a
summable amount plus a multiple of the norm. The multiple is a summable term plus the
telescoping term `(4 ‖v‖ / a) (log log (t + 1) - log log t)`, which vanishes for `v = 0`. -/
private theorem rem_step (h : IsSmoothTailLoss φ φ' β c a μp μm up um) (z : Fin n → V)
    {η γ θ : ℝ} (hη : 0 < η) (hγ : 0 < γ) {u₀ wt v : V} (hu₀ : ‖u₀‖ = 1)
    (hγdef : γ = margin z u₀) {α : Fin n → ℝ} (hrep : u₀ = -∑ i, α i • z i)
    (hwt : ∑ i, (posInd α i * (a * γ * η * c / n * Real.exp (a * inner ℝ wt (z i)))) • z i
      = ∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0)
    (hvo : ∀ i, 0 < α i → inner ℝ v (z i) = 0) {B : Fin n → ℝ}
    (hB : ∀ i, ∀ s : ℝ, 3 ≤ s → eTerm α c a μp μm (sig z u₀ wt v a γ i s) i ≤ B i * Fb θ s)
    (W : ℕ → V) (t : ℕ) (hW : W (t + 1) = W t - η • gradGenLoss φ' z (W t))
    (h3 : (3 : ℝ) ≤ (t : ℝ)) (hdeep : ∀ i, inner ℝ (W t) (z i) ≤ -tailDepth μm up um) :
    ‖W (t + 1) - (Real.log ((t + 1 : ℕ) : ℝ) / (a * γ)) • u₀ - wt
        - (2 * Real.log (Real.log ((t + 1 : ℕ) : ℝ)) / a) • v‖ ^ 2
      ≤ ‖W t - (Real.log (t : ℝ) / (a * γ)) • u₀ - wt
          - (2 * Real.log (Real.log (t : ℝ)) / a) • v‖ ^ 2
        + (2 * (η / n) * (∑ i, B i) * Fb θ (t : ℝ)
          + 3 * (η ^ 2 * ‖gradGenLoss φ' z (W t)‖ ^ 2)
          + (3 / (a * γ) ^ 2 + 12 * ‖v‖ ^ 2 / a ^ 2) * (1 / (t : ℝ) ^ 2))
        + (2 / (a * γ) * (1 / (t : ℝ) ^ 2) + 4 * ‖v‖ / a
            * (Real.log (Real.log ((t + 1 : ℕ) : ℝ)) - Real.log (Real.log (t : ℝ))))
          * ‖W t - (Real.log (t : ℝ) / (a * γ)) • u₀ - wt
            - (2 * Real.log (Real.log (t : ℝ)) / a) • v‖ := by
  obtain ⟨hc, ha, -, -, _, _, _, _⟩ := h.tail
  have haγ : 0 < a * γ := mul_pos ha hγ
  set G : ℕ → V := fun t => gradGenLoss φ' z (W t) with hGdef
  set lg : ℕ → ℝ := fun t => Real.log (Real.log (t : ℝ)) with hlgdef
  set p : ℕ → ℝ := fun t => Real.log (t : ℝ) / (a * γ) with hpdef
  set q : ℕ → ℝ := fun t => 2 * lg t / a with hqdef
  set r : ℕ → V := fun t => W t - p t • u₀ - wt - q t • v with hrdef
  have hWr : ∀ t, W t = r t + p t • u₀ + wt + q t • v := fun t => by
    simp only [hrdef]; abel
  set SB := ∑ i, B i with hSB
  set c₃ := 3 / (a * γ) ^ 2 + 12 * ‖v‖ ^ 2 / a ^ 2 with hc₃
  set aS : ℕ → ℝ := fun t => 2 * (η / n) * SB * Fb θ (t : ℝ) + 3 * (η ^ 2 * ‖G t‖ ^ 2)
    + c₃ * (1 / (t : ℝ) ^ 2) with haSdef
  set bS : ℕ → ℝ := fun t => 2 / (a * γ) * (1 / (t : ℝ) ^ 2) + 4 * ‖v‖ / a * (lg (t + 1) - lg t)
    with hbSdef
  change ‖r (t + 1)‖ ^ 2 ≤ ‖r t‖ ^ 2 + aS t + bS t * ‖r t‖
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  set Δ : V := -(η • G t) - (p (t + 1) - p t) • u₀ - (q (t + 1) - q t) • v with hΔ
  have er : r (t + 1) = r t + Δ := by
    simp only [hrdef, hΔ, hW, sub_smul]
    abel
  -- the logarithmic increments
  obtain ⟨hd0, hd1⟩ := inv_sub_dlog ht0
  have hdl := dlog_le ht0
  obtain ⟨hg0, hg1⟩ := loglog_succ_sub_le h3
  have hlgs : lg (t + 1) - lg t
      = Real.log (Real.log ((t : ℝ) + 1)) - Real.log (Real.log (t : ℝ)) := by
    simp only [hlgdef, hcast]
  have hps : p (t + 1) - p t = (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ)) / (a * γ) := by
    simp only [hpdef, hcast]; ring
  have hqs : q (t + 1) - q t = 2 * (lg (t + 1) - lg t) / a := by
    simp only [hqdef]; ring
  -- the main term
  have hid := inner_identity z φ' (r := r t) (w := W t) (t := (t : ℝ)) hrep hwt rfl ha.ne'
    hγ.ne' ht0.ne'
  have hterm : ∀ i, (φ' (inner ℝ (W t) (z i))
        - posInd α i * (c * (t : ℝ)⁻¹ * Real.exp (a * inner ℝ wt (z i))))
        * (-inner ℝ (r t) (z i)) ≤ B i * Fb θ (t : ℝ) := by
    intro i
    have hs : inner ℝ (W t) (z i)
        = sig z u₀ wt v a γ i (t : ℝ) - (-inner ℝ (r t) (z i)) := by
      rw [hWr t]
      simp only [sig, inner_add_left, real_inner_smul_left, hpdef, hqdef, hlgdef]
      ring
    have hK : posInd α i * (c * (t : ℝ)⁻¹ * Real.exp (a * inner ℝ wt (z i)))
        = posInd α i * (c * Real.exp (a * sig z u₀ wt v a γ i (t : ℝ))) := by
      rcases posInd_cases α i with h0 | h1
      · rw [h0, zero_mul, zero_mul]
      · have hpos := posInd_eq_one.mp h1
        have hsv : inner ℝ u₀ (z i) = -γ := by
          have h2 : -inner ℝ u₀ (z i) - margin z u₀ = 0 :=
            (mul_eq_zero.mp (hsl i)).resolve_left hpos.ne'
          rw [hγdef]; linarith
        have e : a * sig z u₀ wt v a γ i (t : ℝ)
            = -Real.log (t : ℝ) + a * inner ℝ wt (z i) := by
          unfold sig
          rw [hsv, hvo i hpos]
          field_simp
          ring
        rw [e, Real.exp_add, Real.exp_neg, Real.exp_log ht0]
        ring
    rw [hK]
    have hdeep := hdeep i
    have := sample_term_le h (posInd_cases α i) hs hdeep
    have hb := hB i (t : ℝ) h3
    unfold eTerm at hb
    linarith
  have hsum : ∑ i, (φ' (inner ℝ (W t) (z i))
        - posInd α i * (c * (t : ℝ)⁻¹ * Real.exp (a * inner ℝ wt (z i))))
        * (-inner ℝ (r t) (z i)) ≤ SB * Fb θ (t : ℝ) := by
    rw [hSB, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hterm i
  -- the inner product with the step
  have hinner : inner ℝ (r t) Δ
      = (-(η * inner ℝ (r t) (G t)) - 1 / (a * γ * (t : ℝ)) * inner ℝ (r t) u₀)
        + (1 / (t : ℝ) - (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ))) / (a * γ)
          * inner ℝ (r t) u₀
        - (q (t + 1) - q t) * inner ℝ (r t) v := by
    rw [hΔ, inner_sub_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hps]
    field_simp
    ring
  have hru := abs_real_inner_le_norm (r t) u₀
  rw [hu₀, mul_one] at hru
  have hrv := abs_real_inner_le_norm (r t) v
  have hqs0 : 0 ≤ q (t + 1) - q t := by rw [hqs, hlgs]; positivity
  have hI1 : (1 / (t : ℝ) - (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ))) / (a * γ)
        * inner ℝ (r t) u₀ ≤ 1 / (a * γ) * (1 / (t : ℝ) ^ 2) * ‖r t‖ := by
    have h1 : inner ℝ (r t) u₀ ≤ ‖r t‖ := le_trans (le_abs_self _) hru
    have h1' : -‖r t‖ ≤ inner ℝ (r t) u₀ := by
      have := neg_abs_le (inner ℝ (r t) u₀); linarith
    set d := (1 / (t : ℝ) - (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ))) with hd
    have h3 : d / (a * γ) ≤ 1 / (a * γ) * (1 / (t : ℝ) ^ 2) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hd1 (by positivity)
    have h2 : 0 ≤ d / (a * γ) := div_nonneg hd0 haγ.le
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (r t))
    linarith
  have hI2 : -((q (t + 1) - q t) * inner ℝ (r t) v)
      ≤ 2 * ‖v‖ / a * (lg (t + 1) - lg t) * ‖r t‖ := by
    have h1 : -inner ℝ (r t) v ≤ ‖r t‖ * ‖v‖ := by
      have := neg_abs_le (inner ℝ (r t) v); linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hqs0
    have e : (q (t + 1) - q t) * (‖r t‖ * ‖v‖) = 2 * ‖v‖ / a * (lg (t + 1) - lg t) * ‖r t‖ := by
      rw [hqs]; ring
    linarith
  have hmain : -(η * inner ℝ (r t) (G t)) - 1 / (a * γ * (t : ℝ)) * inner ℝ (r t) u₀
      ≤ η / n * (SB * Fb θ (t : ℝ)) := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  -- the size of the step
  have hdl0 : 0 ≤ Real.log ((t : ℝ) + 1) - Real.log (t : ℝ) := by
    have := Real.log_le_log ht0 (by linarith : (t : ℝ) ≤ t + 1); linarith
  have hΔn : ‖Δ‖ ≤ η * ‖G t‖ + 1 / (a * γ) * (1 / (t : ℝ)) + 2 * ‖v‖ / a * (1 / (t : ℝ)) := by
    have h1 : ‖Δ‖ ≤ ‖η • G t‖ + ‖(p (t + 1) - p t) • u₀‖ + ‖(q (t + 1) - q t) • v‖ := by
      rw [hΔ]
      have a1 := norm_sub_le (-(η • G t) - (p (t + 1) - p t) • u₀) ((q (t + 1) - q t) • v)
      have a2 := norm_sub_le (-(η • G t)) ((p (t + 1) - p t) • u₀)
      rw [norm_neg] at a2
      linarith
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hη, hu₀, mul_one, abs_of_nonneg hqs0, hps,
      abs_of_nonneg (div_nonneg hdl0 haγ.le)] at h1
    have h2 : (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ)) / (a * γ)
        ≤ 1 / (a * γ) * (1 / (t : ℝ)) := by
      rw [div_eq_mul_one_div _ (a * γ), mul_comm]
      exact mul_le_mul_of_nonneg_left hdl (by positivity)
    have h3 : (q (t + 1) - q t) * ‖v‖ ≤ 2 * ‖v‖ / a * (1 / (t : ℝ)) := by
      rw [hqs, hlgs]
      have : 2 * (Real.log (Real.log ((t : ℝ) + 1)) - Real.log (Real.log (t : ℝ))) / a * ‖v‖
          = 2 * ‖v‖ / a * (Real.log (Real.log ((t : ℝ) + 1)) - Real.log (Real.log (t : ℝ))) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hg1 (by positivity)
    linarith
  have hΔ2 : ‖Δ‖ ^ 2 ≤ 3 * (η ^ 2 * ‖G t‖ ^ 2) + c₃ * (1 / (t : ℝ) ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg Δ) hΔn 2
    have h2 := sq_add3_le (η * ‖G t‖) (1 / (a * γ) * (1 / (t : ℝ))) (2 * ‖v‖ / a * (1 / (t : ℝ)))
    have e : 3 * ((η * ‖G t‖) ^ 2 + (1 / (a * γ) * (1 / (t : ℝ))) ^ 2
        + (2 * ‖v‖ / a * (1 / (t : ℝ))) ^ 2)
        = 3 * (η ^ 2 * ‖G t‖ ^ 2) + c₃ * (1 / (t : ℝ) ^ 2) := by
      rw [hc₃]; field_simp; ring
    linarith
  rw [er, norm_add_sq_real]
  have eb : bS t * ‖r t‖ = 2 * (1 / (a * γ) * (1 / (t : ℝ) ^ 2) * ‖r t‖)
      + 2 * (2 * ‖v‖ / a * (lg (t + 1) - lg t) * ‖r t‖) := by
    simp only [hbSdef]; ring
  have ea : aS t = 2 * (η / n * (SB * Fb θ (t : ℝ))) + (3 * (η ^ 2 * ‖G t‖ ^ 2)
      + c₃ * (1 / (t : ℝ) ^ 2)) := by
    simp only [haSdef]; ring
  rw [hinner, ea, eb]
  linarith

/-- The summable part of the additive term of the remainder recursion, summed over a window of
steps. -/
private theorem sum_tail_le {T : ℕ} (hT3 : 3 ≤ T) {θ K M c₃ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hc₃ : 0 ≤ c₃) (g : ℕ → ℝ) (hg0 : ∀ j, 0 ≤ g j)
    (hg : Summable fun j : ℕ => g (T + j)) (k : ℕ) :
    ∑ j ∈ Finset.range k, (K * Fb θ ((T + j : ℕ) : ℝ) + 3 * (M * g (T + j))
        + c₃ * (1 / ((T + j : ℕ) : ℝ) ^ 2))
      ≤ K * (∑' j : ℕ, ((((T + j : ℕ) : ℝ)) ^ (1 + θ))⁻¹ + 1 / Real.log ((T : ℝ) - 1))
        + 3 * (M * ∑' j : ℕ, g (T + j)) + c₃ * ∑' j : ℕ, 1 / (((T + j : ℕ) : ℝ)) ^ 2 := by
  have shift : ∀ f : ℕ → ℝ, Summable f → Summable (fun j : ℕ => f (T + j)) := fun f hf => by
    have := (summable_nat_add_iff T).mpr hf
    simpa [add_comm] using this
  have hR := shift _ (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + θ))
  have hQ := shift _ (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hT3' : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT3
  have hpos : ∀ k : ℕ, (0 : ℝ) < ((T + k : ℕ) : ℝ) := fun k => by
    have : (T : ℝ) ≤ ((T + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right T k
    linarith
  have e : ∑ j ∈ Finset.range k, (K * Fb θ ((T + j : ℕ) : ℝ) + 3 * (M * g (T + j))
        + c₃ * (1 / ((T + j : ℕ) : ℝ) ^ 2))
      = K * (∑ j ∈ Finset.range k, ((((T + j : ℕ) : ℝ)) ^ (1 + θ))⁻¹
          + ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ) * Real.log ((T + j : ℕ) : ℝ) ^ 2))
        + 3 * (M * ∑ j ∈ Finset.range k, g (T + j))
        + c₃ * ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ)) ^ 2 := by
    simp only [Fb, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rpow_inv_eq_exp (hpos j)]
  rw [e]
  have h1 := hR.sum_le_tsum (Finset.range k) (fun j _ => by
    have := hpos j; positivity)
  have h2 := hg.sum_le_tsum (Finset.range k) (fun j _ => hg0 _)
  have h3 := hQ.sum_le_tsum (Finset.range k) (fun j _ => by positivity)
  have h4 := sum_inv_mul_log_sq_le T hT3 k
  have h5 : 0 ≤ 1 / Real.log (((T + k : ℕ) : ℝ) - 1) := by
    have := hpos k
    have : (T : ℝ) ≤ ((T + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right T k
    have := Real.log_pos (by linarith : (1 : ℝ) < ((T + k : ℕ) : ℝ) - 1)
    positivity
  have h6 : ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ) * Real.log ((T + j : ℕ) : ℝ) ^ 2)
      ≤ 1 / Real.log ((T : ℝ) - 1) := by linarith
  have m1 := mul_le_mul_of_nonneg_left (add_le_add h1 h6) hK
  have m2 := mul_le_mul_of_nonneg_left h2 hM
  have m3 := mul_le_mul_of_nonneg_left h3 hc₃
  linarith

/-- The remainder bound: `‖(a γ) • w t - log t • u₀‖ ≤ C + 6 γ ‖v‖ log (log t)` from some step
`T ≥ 3` on, for a dual certificate `α` and a direction `v` for its degenerate support vectors. -/
private theorem exists_rem_bound [FiniteDimensional ℝ V] (z : Fin n → V)
    (h : IsSmoothTailLoss φ φ' β c a μp μm up um) (hsep : Separable z) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀)
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) {v : V}
    (hvo : ∀ i, 0 < α i → inner ℝ v (z i) = 0)
    (hvd : ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1) :
    ∃ (T : ℕ) (C : ℝ), 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
        ≤ C + 6 * margin z u₀ * ‖v‖ * Real.log (Real.log (t : ℝ)) := by
  obtain ⟨hc, ha, hμp, hμm, _, _, _, _⟩ := h.tail
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1)
  set γ := margin z u₀ with hγdef
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have haγ : 0 < a * γ := mul_pos ha hγ
  have hA : 0 < a * γ * η * c / n := by positivity
  obtain ⟨wt, hwt⟩ := exists_shift z hα hA ha
  obtain ⟨δ, hδ, hgap⟩ := exists_gap z u₀
  set θ := min (μp / a) (min (2 * μm / a) (δ / (2 * γ))) with hθdef
  have hθ : 0 < θ := lt_min (div_pos hμp ha) (lt_min (by positivity) (by positivity))
  have hθp : θ ≤ μp / a := min_le_left _ _
  have hθm : θ ≤ 2 * μm / a := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθd : θ ≤ δ / (2 * γ) := le_trans (min_le_right _ _) (min_le_right _ _)
  choose B hB0 hB using fun i => exists_eTerm_le z (wt := wt) (v := v) ha hc hγ hγdef hδ
    hgap hθp hθm hθd hα hsl hvo hvd i
  -- deep in the tail from some step on (D2)
  have hev : ∀ᶠ t in atTop, ∀ i, inner ℝ (gdGenFrom φ' z η w₀ t) (z i) ≤ -tailDepth μm up um :=
    Filter.eventually_all.mpr fun i =>
      (tendsto_inner_gdGen_atBot h z hsep hL w₀ hη hηβ i).eventually (eventually_le_atBot _)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = max T₀ 3 := ⟨_, rfl⟩
  have hT3 : 3 ≤ T := by rw [hTdef]; exact le_max_right _ _
  have hTT₀ : T₀ ≤ T := by rw [hTdef]; exact le_max_left _ _
  -- the decomposition
  set W : ℕ → V := fun t => gdGenFrom φ' z η w₀ t with hWdef
  set G : ℕ → V := fun t => gradGenLoss φ' z (W t) with hGdef
  set lg : ℕ → ℝ := fun t => Real.log (Real.log (t : ℝ)) with hlgdef
  set p : ℕ → ℝ := fun t => Real.log (t : ℝ) / (a * γ) with hpdef
  set q : ℕ → ℝ := fun t => 2 * lg t / a with hqdef
  set r : ℕ → V := fun t => W t - p t • u₀ - wt - q t • v with hrdef
  have hWr : ∀ t, W t = r t + p t • u₀ + wt + q t • v := fun t => by
    simp only [hrdef]; abel
  have hWstep : ∀ t, W (t + 1) = W t - η • G t := fun t => rfl
  have ht3 : ∀ t : ℕ, T ≤ t → (3 : ℝ) ≤ (t : ℝ) := fun t ht => by
    exact_mod_cast le_trans hT3 ht
  have hlg0 : ∀ t : ℕ, T ≤ t → 0 ≤ lg t := fun t ht =>
    Real.log_nonneg (one_lt_log_of_three_le (ht3 t ht)).le
  -- the per-step constants
  set SB := ∑ i, B i with hSB
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun i _ => hB0 i
  set c₃ := 3 / (a * γ) ^ 2 + 12 * ‖v‖ ^ 2 / a ^ 2 with hc₃
  have hc₃0 : 0 ≤ c₃ := by positivity
  set aS : ℕ → ℝ := fun t => 2 * (η / n) * SB * Fb θ (t : ℝ) + 3 * (η ^ 2 * ‖G t‖ ^ 2)
    + c₃ * (1 / (t : ℝ) ^ 2) with haSdef
  set bS : ℕ → ℝ := fun t => 2 / (a * γ) * (1 / (t : ℝ) ^ 2) + 4 * ‖v‖ / a * (lg (t + 1) - lg t)
    with hbSdef
  -- one step
  have hstep : ∀ t : ℕ, T ≤ t → ‖r (t + 1)‖ ^ 2 ≤ ‖r t‖ ^ 2 + aS t + bS t * ‖r t‖ :=
    fun t ht => rem_step h z hη hγ hu₀.1 hγdef hrep hwt hsl hvo hB W t (hWstep t) (ht3 t ht)
      (hT₀ t (le_trans hTT₀ ht))
  -- summability
  have shift : ∀ f : ℕ → ℝ, Summable f → Summable (fun j : ℕ => f (T + j)) := fun f hf => by
    have := (summable_nat_add_iff T).mpr hf
    simpa [add_comm] using this
  have hGs := shift _ (summable_sq_norm_gradGen h z hL w₀ hη hηβ)
  have hQ := shift _ (Real.summable_one_div_nat_pow.mpr one_lt_two)
  set SR := ∑' j : ℕ, ((((T + j : ℕ) : ℝ)) ^ (1 + θ))⁻¹ with hSR
  set SG := ∑' j : ℕ, ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ (T + j))‖ ^ 2 with hSG
  set SQ := ∑' j : ℕ, 1 / (((T + j : ℕ) : ℝ)) ^ 2 with hSQ
  have hTk : ∀ k : ℕ, T ≤ T + k := fun k => Nat.le_add_right T k
  have hpos : ∀ k : ℕ, (0 : ℝ) < ((T + k : ℕ) : ℝ) := fun k => by linarith [ht3 _ (hTk k)]
  have haS0 : ∀ k, 0 ≤ aS (T + k) := fun k => by
    have := Fb_nonneg θ (hpos k).le
    simp only [haSdef]; positivity
  have hdlg : ∀ k, 0 ≤ lg (T + k + 1) - lg (T + k) := fun k => by
    have h := (loglog_succ_sub_le (ht3 _ (hTk k))).1
    have hc : ((T + k + 1 : ℕ) : ℝ) = ((T + k : ℕ) : ℝ) + 1 := by push_cast; ring
    simp only [hlgdef, hc]; exact h
  have hbS0 : ∀ k, 0 ≤ bS (T + k) := fun k => by
    have := hdlg k
    simp only [hbSdef]; positivity
  have hrec := sq_step_bound (fun k => ‖r (T + k)‖) (fun k => aS (T + k)) (fun k => bS (T + k)) 0
    (fun k => norm_nonneg _) (fun k => haS0 k) (fun k => hbS0 k)
    (fun k => by simpa [zero_add, add_assoc] using hstep (T + k) (hTk k))
  have hsumA : ∀ k, ∑ j ∈ Finset.range k, aS (T + j)
      ≤ 2 * (η / n) * SB * (SR + 1 / Real.log ((T : ℝ) - 1)) + 3 * (η ^ 2 * SG) + c₃ * SQ :=
    sum_tail_le hT3 hθ (by positivity) (sq_nonneg η) hc₃0
      (fun j => ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ j)‖ ^ 2) (fun _ => by positivity) hGs
  have hsumB : ∀ k, ∑ j ∈ Finset.range k, bS (T + j)
      ≤ 2 / (a * γ) * SQ + 4 * ‖v‖ / a * (lg (T + k) - lg T) := by
    intro k
    have e : ∑ j ∈ Finset.range k, bS (T + j)
        = 2 / (a * γ) * ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ)) ^ 2
          + 4 * ‖v‖ / a * ∑ j ∈ Finset.range k, (lg (T + (j + 1)) - lg (T + j)) := by
      simp only [hbSdef, Finset.sum_add_distrib, Finset.mul_sum]
      rfl
    rw [e, Finset.sum_range_sub (fun j => lg (T + j)) k]
    simp only [add_zero]
    have h3 := hQ.sum_le_tsum (Finset.range k) (fun j _ => by positivity)
    rw [← hSQ] at h3
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 / (a * γ))
    linarith
  set C₀ := 1 + ‖r T‖ + (2 * (η / n) * SB * (SR + 1 / Real.log ((T : ℝ) - 1))
    + 3 * (η ^ 2 * SG) + c₃ * SQ) + 2 / (a * γ) * SQ with hC₀
  refine ⟨T, a * γ * (C₀ + ‖wt‖), hT3, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = T + k := ⟨t - T, by omega⟩
  have hx := hrec k
  simp only [zero_add, add_zero] at hx
  rw [Finset.sum_add_distrib] at hx
  have hrk : ‖r (T + k)‖ ≤ C₀ + 4 * ‖v‖ / a * lg (T + k) := by
    have := hsumA k
    have := hsumB k
    have := hlg0 T le_rfl
    have : 0 ≤ 4 * ‖v‖ / a * lg T := by positivity
    linarith [hC₀]
  -- undo the decomposition
  have hdec : (a * γ) • W (T + k) - Real.log (((T + k : ℕ) : ℝ)) • u₀
      = (a * γ) • r (T + k) + (a * γ) • wt + (a * γ * q (T + k)) • v := by
    rw [hWr (T + k)]
    have e : a * γ * p (T + k) = Real.log (((T + k : ℕ) : ℝ)) := by
      simp only [hpdef]; field_simp
    simp only [smul_add, smul_smul, e]
    abel
  have hq0 : 0 ≤ a * γ * q (T + k) := by
    have := hlg0 _ (hTk k); simp only [hqdef]; positivity
  change ‖(a * γ) • W (T + k) - Real.log (((T + k : ℕ) : ℝ)) • u₀‖ ≤ _
  rw [hdec]
  have n1 := norm_add₃_le (a := (a * γ) • r (T + k)) (b := (a * γ) • wt)
    (c := (a * γ * q (T + k)) • v)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos haγ, abs_of_nonneg hq0] at n1
  have e1 : a * γ * q (T + k) * ‖v‖ = 2 * γ * ‖v‖ * lg (T + k) := by
    simp only [hqdef]; field_simp
  have m1 := mul_le_mul_of_nonneg_left hrk haγ.le
  have e2 : a * γ * (4 * ‖v‖ / a * lg (T + k)) = 4 * γ * ‖v‖ * lg (T + k) := by
    field_simp
  change _ ≤ a * γ * (C₀ + ‖wt‖) + 6 * γ * ‖v‖ * lg (T + k)
  nlinarith

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **The iterates grow like $\log t$ in the max-margin direction.** Let $V$ be a finite-dimensional
real inner product space and $z_1, \dots, z_n \in V$ with $n \ge 1$. Let
$\varphi, \varphi' : \mathbb{R} \to \mathbb{R}$ and
$\beta, c, a, \mu_+, \mu_-, u_+, u_- \in \mathbb{R}$ be such that $\varphi$ is positive and
differentiable with derivative $\varphi' > 0$, $\varphi(s) \to 0$ as $s \to -\infty$,
$\varphi(s + \delta) \le \varphi(s) + \varphi'(s)\,\delta + \tfrac{\beta}{2}\,\delta^2$ for all
$s, \delta$, for every $S$ some $m > 0$ has $\varphi'(s) \ge m$ for all $s \ge S$, and
$u \mapsto \varphi'(-u)$ has a tight exponential tail with constants $c, a, \mu_+, \mu_-, u_+, u_-$.
Let $L$ be such that $\frac{1}{n} \sum_i \langle v, z_i \rangle^2 \le L \|v\|^2$ for every
$v \in V$, let $w_0 \in V$ and $\eta > 0$ with $\eta \beta L < 2$, and let $w(0) = w_0$ and
$w(t+1) = w(t) - \eta\, \frac{1}{n} \sum_i \varphi'\bigl(\langle w(t), z_i \rangle\bigr)\, z_i$. Let
$\gamma(u) = \min_i \bigl(-\langle u, z_i \rangle\bigr)$, and let $u_0$ be a max-margin direction:
$\|u_0\| = 1$ and $\gamma(u) \le \gamma(u_0)$ for every $u$ with $\|u\| \le 1$. Suppose the data are
linearly separable: some $u \in V$ has $\langle u, z_i \rangle < 0$ for every $i$. Then there is $D$
such that
$$\bigl\| a\,\gamma(u_0)\, w(t) - (\log t)\, u_0 \bigr\| \le D\,\bigl(1 + \log \log t\bigr)$$
for every integer $t \ge 3$.

The source's samples $(x_i, y_i)$ correspond to $z_i = -y_i x_i$ and its loss $\ell$ to
$\ell(u) = \varphi(-u)$; the loss here is averaged over the samples rather than summed, and the step
condition $\eta \beta L < 2$ stands in for the source's $\eta < 2 \beta^{-1} \sigma_{\max}^{-2}(X)$.

Source: [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of
Gradient Descent on Separable Data* (Theorem 3)][soudry2018implicitv7]. -/
theorem exists_norm_smul_gdGenFrom_sub_le_log_log [FiniteDimensional ℝ V] (z : Fin n → V)
    {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ} (h : IsSmoothTailLoss φ φ' β c a μp μm up um)
    (hsep : Separable z) {L : ℝ} (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) :
    ∃ D : ℝ, ∀ t : ℕ, 3 ≤ t →
      ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
        ≤ D * (1 + Real.log (Real.log (t : ℝ))) := by
  obtain ⟨α, hα, hrep, hsl, v, hvo, hvd⟩ := exists_cert_dir z hsep hu₀
  obtain ⟨T, C, hT3, hC⟩ := exists_rem_bound z h hsep hL w₀ hη hηβ hu₀ hα hrep hsl hvo hvd
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1)
  set D' := |C| + 6 * margin z u₀ * ‖v‖ with hD'
  have hlg : ∀ t : ℕ, 3 ≤ t → 0 ≤ Real.log (Real.log (t : ℝ)) := fun t ht =>
    Real.log_nonneg (one_lt_log_of_three_le (by exact_mod_cast ht)).le
  have hmain : ∀ t : ℕ, T ≤ t →
      ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
        - D' * (1 + Real.log (Real.log (t : ℝ))) ≤ 0 := by
    intro t ht
    have h1 := hC t ht
    have h2 := hlg t (le_trans hT3 ht)
    have h3 := mul_nonneg (abs_nonneg C) h2
    have h4 := le_abs_self C
    have h5 : 0 ≤ 6 * margin z u₀ * ‖v‖ := by positivity
    have e : D' * (1 + Real.log (Real.log (t : ℝ))) = |C| + 6 * margin z u₀ * ‖v‖
        + |C| * Real.log (Real.log (t : ℝ))
        + 6 * margin z u₀ * ‖v‖ * Real.log (Real.log (t : ℝ)) := by rw [hD']; ring
    rw [e]
    linarith
  obtain ⟨D'', hD''⟩ := exists_bound_of_eventually
    (fun t => ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
      - D' * (1 + Real.log (Real.log (t : ℝ)))) T 0 hmain
  refine ⟨|D''| + D', fun t ht => ?_⟩
  have h1 := hD'' t
  have h2 := hlg t ht
  have h3 := mul_nonneg (abs_nonneg D'') h2
  have h4 := le_abs_self D''
  have h5 : 0 ≤ D' := by positivity
  have h6 := mul_nonneg h5 h2
  nlinarith

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- `(1 + log L) / L → 0`. -/
private theorem tendsto_one_add_log_div :
    Tendsto (fun L : ℝ => (1 + Real.log L) / L) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h3 := h2.add h1
  simp only [pow_one, one_mul, add_zero] at h3
  refine h3.congr' (Eventually.of_forall fun L => ?_)
  simp only
  rw [add_div, one_div]

/-- **Implicit bias of gradient descent on separable data.** Let $V$ be a finite-dimensional real
inner product space and $z_1, \dots, z_n \in V$ with $n \ge 1$. Let
$\varphi, \varphi' : \mathbb{R} \to \mathbb{R}$ and
$\beta, c, a, \mu_+, \mu_-, u_+, u_- \in \mathbb{R}$ be such that $\varphi$ is positive and
differentiable with derivative $\varphi' > 0$, $\varphi(s) \to 0$ as $s \to -\infty$,
$\varphi(s + \delta) \le \varphi(s) + \varphi'(s)\,\delta + \tfrac{\beta}{2}\,\delta^2$ for all
$s, \delta$, for every $S$ some $m > 0$ has $\varphi'(s) \ge m$ for all $s \ge S$, and
$u \mapsto \varphi'(-u)$ has a tight exponential tail with constants $c, a, \mu_+, \mu_-, u_+, u_-$.
Let $L$ be such that $\frac{1}{n} \sum_i \langle v, z_i \rangle^2 \le L \|v\|^2$ for every
$v \in V$, let $w_0 \in V$ and $\eta > 0$ with $\eta \beta L < 2$, and let $w(0) = w_0$ and
$w(t+1) = w(t) - \eta\, \frac{1}{n} \sum_i \varphi'\bigl(\langle w(t), z_i \rangle\bigr)\, z_i$. Let
$\gamma(u) = \min_i \bigl(-\langle u, z_i \rangle\bigr)$, and let $u_0$ be a max-margin direction:
$\|u_0\| = 1$ and $\gamma(u) \le \gamma(u_0)$ for every $u$ with $\|u\| \le 1$. Suppose the data are
linearly separable: some $u \in V$ has $\langle u, z_i \rangle < 0$ for every $i$. Then $w(t) \ne 0$
for every large enough $t$, $\|w(t)\| \to \infty$, and $w(t) / \|w(t)\| \to u_0$ as $t \to \infty$.
Here $w / \|w\|$ is read as $0$ when $w = 0$.

The source's samples $(x_i, y_i)$ correspond to $z_i = -y_i x_i$ and its loss $\ell$ to
$\ell(u) = \varphi(-u)$; the loss here is averaged over the samples rather than summed, and the step
condition $\eta \beta L < 2$ stands in for the source's $\eta < 2 \beta^{-1} \sigma_{\max}^{-2}(X)$.

Source: [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of
Gradient Descent on Separable Data* (Theorem 3; Lemma 1 for the divergence of the
norm)][soudry2018implicitv7]. -/
theorem eventually_ne_zero_and_tendsto_normalize_gdGenFrom [FiniteDimensional ℝ V]
    (z : Fin n → V) {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}
    (h : IsSmoothTailLoss φ φ' β c a μp μm up um) (hsep : Separable z) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) (w₀ : V) {η : ℝ} (hη : 0 < η)
    (hηβ : η * β * L < 2) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) :
    (∃ T : ℕ, ∀ t : ℕ, T ≤ t → gdGenFrom φ' z η w₀ t ≠ 0) ∧
      Tendsto (fun t => ‖gdGenFrom φ' z η w₀ t‖) atTop atTop ∧
      Tendsto (fun t => ‖gdGenFrom φ' z η w₀ t‖⁻¹ • gdGenFrom φ' z η w₀ t) atTop (𝓝 u₀) := by
  obtain ⟨D, hD⟩ := exists_norm_smul_gdGenFrom_sub_le_log_log z h hsep hL w₀ hη hηβ hu₀
  obtain ⟨_, ha, _, _, _, _, _, _⟩ := h.tail
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1)
  set k := a * margin z u₀ with hk
  have hk0 : 0 < k := mul_pos ha hγ
  set w := fun t => gdGenFrom φ' z η w₀ t with hw
  set x : ℕ → V := fun t => (k / Real.log (t : ℝ)) • w t with hx
  have hlogt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := (tendsto_one_add_log_div.comp hlogt).const_mul D
  rw [mul_zero] at hg
  have hev3 : ∀ᶠ t : ℕ in atTop, 3 ≤ t := eventually_ge_atTop 3
  -- `x t → u₀`
  have hxu : Tendsto x atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun t => norm_nonneg _) ?_
    filter_upwards [hev3] with t ht
    have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hl := one_lt_log_of_three_le h3
    have hl0 : 0 < Real.log (t : ℝ) := by linarith
    have e : x t - u₀ = (Real.log (t : ℝ))⁻¹ • (k • w t - Real.log (t : ℝ) • u₀) := by
      simp only [hx, smul_sub, smul_smul]
      rw [inv_mul_cancel₀ hl0.ne', one_smul, div_eq_mul_inv, mul_comm k]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl0)]
    have h1 := hD t ht
    simp only [Function.comp, mul_div_assoc']
    rw [le_div_iff₀ hl0]
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hl0).le
    calc (Real.log (t : ℝ))⁻¹ * ‖k • w t - Real.log (t : ℝ) • u₀‖ * Real.log (t : ℝ)
        = ‖k • w t - Real.log (t : ℝ) • u₀‖ := by field_simp
      _ ≤ D * (1 + Real.log (Real.log (t : ℝ))) := h1
  have hxn : Tendsto (fun t => ‖x t‖) atTop (𝓝 1) := by
    have := hxu.norm
    rwa [hu₀.1] at this
  -- `x t ≠ 0`, hence `w t ≠ 0`, from some step on
  have hevx : ∀ᶠ t in atTop, 3 ≤ t ∧ (1 / 2 : ℝ) < ‖x t‖ :=
    hev3.and (hxn.eventually (lt_mem_nhds (by norm_num)))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevx
  refine ⟨⟨T, fun t ht hw0 => ?_⟩, ?_, ?_⟩
  · obtain ⟨_, h2⟩ := hT t ht
    have : x t = 0 := by
      change (k / Real.log (t : ℝ)) • gdGenFrom φ' z η w₀ t = 0
      rw [hw0, smul_zero]
    rw [this, norm_zero] at h2
    norm_num at h2
  · -- `‖w t‖ = (log t / k) ‖x t‖`, with `log t / k → ∞` and `‖x t‖ → 1`
    have hprod := (hlogt.atTop_div_const hk0).atTop_mul_pos one_pos hxn
    refine hprod.congr' ?_
    filter_upwards [hev3] with t ht
    have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hl0 : 0 < Real.log (t : ℝ) := by linarith [one_lt_log_of_three_le h3]
    change Real.log (t : ℝ) / k * ‖(k / Real.log (t : ℝ)) • gdGenFrom φ' z η w₀ t‖
      = ‖gdGenFrom φ' z η w₀ t‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hk0 hl0)]
    field_simp
  · have hlim := (hxn.inv₀ one_ne_zero).smul hxu
    rw [inv_one, one_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev3] with t ht
    have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hl0 : 0 < Real.log (t : ℝ) := by linarith [one_lt_log_of_three_le h3]
    have hs : 0 < k / Real.log (t : ℝ) := div_pos hk0 hl0
    change ‖(k / Real.log (t : ℝ)) • gdGenFrom φ' z η w₀ t‖⁻¹
        • ((k / Real.log (t : ℝ)) • gdGenFrom φ' z η w₀ t)
      = ‖gdGenFrom φ' z η w₀ t‖⁻¹ • gdGenFrom φ' z η w₀ t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
    congr 1
    by_cases hG : ‖gdGenFrom φ' z η w₀ t‖ = 0
    · simp [hG]
    · field_simp


/-- Dual weights of a unit vector force separability: if `‖u₀‖ = 1`, `α ≥ 0`,
`u₀ = -∑ α i • z i` and complementary slackness holds, then `u₀` separates the data. -/
private theorem separable_of_dual_weights {z : Fin n → V} {u₀ : V} (hu : ‖u₀‖ = 1)
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) : Separable z := by
  have hin : ⟪u₀, u₀⟫ = ∑ i, α i * (-⟪u₀, z i⟫) := by
    rw [show ⟪u₀, u₀⟫ = ⟪u₀, -∑ i, α i • z i⟫ by rw [← hrep],
      inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]
    ring
  have h1 : (1 : ℝ) = margin z u₀ * ∑ i, α i := by
    have hn : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rw [← hn, hin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination hsl i
  have hS : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => hα i
  have hγ : 0 < margin z u₀ := by
    by_contra hle
    push Not at hle
    nlinarith
  exact ⟨u₀, fun i => by linarith [margin_le z u₀ i]⟩

/-- **Bounded remainder when every support vector has positive dual weight.** Let $V$ be a
finite-dimensional real inner product space and $z_1, \dots, z_n \in V$ with $n \ge 1$. Let
$\varphi, \varphi' : \mathbb{R} \to \mathbb{R}$ and
$\beta, c, a, \mu_+, \mu_-, u_+, u_- \in \mathbb{R}$ be such that $\varphi$ is positive and
differentiable with derivative $\varphi' > 0$, $\varphi(s) \to 0$ as $s \to -\infty$,
$\varphi(s + \delta) \le \varphi(s) + \varphi'(s)\,\delta + \tfrac{\beta}{2}\,\delta^2$ for all
$s, \delta$, for every $S$ some $m > 0$ has $\varphi'(s) \ge m$ for all $s \ge S$, and
$u \mapsto \varphi'(-u)$ has a tight exponential tail with constants $c, a, \mu_+, \mu_-, u_+, u_-$.
Let $L$ be such that $\frac{1}{n} \sum_i \langle v, z_i \rangle^2 \le L \|v\|^2$ for every
$v \in V$, let $w_0 \in V$ and $\eta > 0$ with $\eta \beta L < 2$, and let $w(0) = w_0$ and
$w(t+1) = w(t) - \eta\, \frac{1}{n} \sum_i \varphi'\bigl(\langle w(t), z_i \rangle\bigr)\, z_i$. Let
$\gamma(u) = \min_i \bigl(-\langle u, z_i \rangle\bigr)$, and let $u_0$ be a max-margin direction:
$\|u_0\| = 1$ and $\gamma(u) \le \gamma(u_0)$ for every $u$ with $\|u\| \le 1$. Let
$\alpha_1, \dots, \alpha_n \ge 0$ with $u_0 = -\sum_i \alpha_i z_i$, with
$\alpha_i \bigl(-\langle u_0, z_i \rangle - \gamma(u_0)\bigr) = 0$ for every $i$, and with
$\alpha_i > 0$ for every $i$ such that $-\langle u_0, z_i \rangle = \gamma(u_0)$. Then there is $D$
such that
$$\bigl\| a\,\gamma(u_0)\, w(t) - (\log t)\, u_0 \bigr\| \le D$$
for every integer $t \ge 1$.

The source's samples $(x_i, y_i)$ correspond to $z_i = -y_i x_i$ and its loss $\ell$ to
$\ell(u) = \varphi(-u)$; the loss here is averaged over the samples rather than summed, and the step
condition $\eta \beta L < 2$ stands in for the source's $\eta < 2 \beta^{-1} \sigma_{\max}^{-2}(X)$.

Source: [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of
Gradient Descent on Separable Data* (Theorem 3)][soudry2018implicitv7], where the residual is
bounded for almost every dataset. The condition of positive dual weights on the support vectors is
from [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of Gradient
Descent on Separable Data* (Section 2, "Degenerate and Non-Degenerate Data Sets"; Lemma 12 in
Appendix B)][soudry2018implicitv7]. -/
theorem exists_norm_smul_gdGenFrom_sub_le_of_pos_dual [FiniteDimensional ℝ V] (z : Fin n → V)
    {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ} (h : IsSmoothTailLoss φ φ' β c a μp μm up um)
    {L : ℝ} (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀)
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0)
    (hpos : ∀ i, IsSupportVector z u₀ i → 0 < α i) :
    ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
      ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D := by
  have hsep := separable_of_dual_weights hu₀.1 hα hrep hsl
  obtain ⟨T, C, _, hC⟩ := exists_rem_bound z h hsep hL w₀ hη hηβ hu₀ hα hrep hsl (v := 0)
    (fun i _ => inner_zero_left _) (fun i hi h0 => absurd h0 (hpos i hi).ne')
  obtain ⟨D, hD⟩ := exists_bound_of_eventually
    (fun t => ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖) T C
    (fun t ht => by
      have := hC t ht
      simpa using this)
  exact ⟨D, fun t _ => hD t⟩

/-- From a remainder bound to a direction bound: if `‖u₀‖ = 1`, `k > 0`, `s > 0` and
`‖k • w - s • u₀‖ ≤ e ≤ s / 2`, then `w ≠ 0` and `‖‖w‖⁻¹ • w - u₀‖ ≤ 2 e / s`. -/
private theorem norm_normalize_sub_le {w u₀ : V} (hu : ‖u₀‖ = 1) {k s e : ℝ} (hk : 0 < k)
    (hs : 0 < s) (he : ‖k • w - s • u₀‖ ≤ e) (hes : e ≤ s / 2) :
    w ≠ 0 ∧ ‖‖w‖⁻¹ • w - u₀‖ ≤ 2 * e / s := by
  set x : V := (k / s) • w with hx
  have hxu : ‖x - u₀‖ ≤ e / s := by
    have e1 : x - u₀ = s⁻¹ • (k • w - s • u₀) := by
      rw [hx, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, div_eq_inv_mul]
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hs.le)
  have hes' : e / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]
    linarith
  have hnx : |‖x‖ - 1| ≤ e / s := by
    have := abs_norm_sub_norm_le x u₀
    rw [hu] at this
    linarith
  have hx0 : 1 / 2 ≤ ‖x‖ := by
    have := (abs_le.mp hnx).1
    linarith
  have hxpos : 0 < ‖x‖ := by linarith
  have hw0 : w ≠ 0 := by
    intro hw
    rw [hx, hw, smul_zero, norm_zero] at hxpos
    exact lt_irrefl 0 hxpos
  refine ⟨hw0, ?_⟩
  have hks : 0 < k / s := div_pos hk hs
  have hnorm : ‖x‖⁻¹ • x = ‖w‖⁻¹ • w := by
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos hks, smul_smul]
    congr 1
    field_simp
  have hsplit : ‖‖x‖⁻¹ • x - x‖ = |1 - ‖x‖| := by
    have e2 : ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x := by rw [sub_smul, one_smul]
    have e3 : ‖x‖⁻¹ - 1 = (1 - ‖x‖) / ‖x‖ := by field_simp
    rw [e2, norm_smul, Real.norm_eq_abs, e3, abs_div, abs_norm, div_mul_cancel₀ _ hxpos.ne']
  rw [← hnorm]
  calc ‖‖x‖⁻¹ • x - u₀‖ = ‖(‖x‖⁻¹ • x - x) + (x - u₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖‖x‖⁻¹ • x - x‖ + ‖x - u₀‖ := norm_add_le _ _
    _ ≤ e / s + e / s := by
        rw [hsplit, abs_sub_comm]
        exact add_le_add hnx hxu
    _ = 2 * e / s := by ring

/-- **Rate of directional convergence on every separable dataset.** Let $V$ be a finite-dimensional
real inner product space and $z_1, \dots, z_n \in V$ with $n \ge 1$. Let
$\varphi, \varphi' : \mathbb{R} \to \mathbb{R}$ and
$\beta, c, a, \mu_+, \mu_-, u_+, u_- \in \mathbb{R}$ be such that $\varphi$ is positive and
differentiable with derivative $\varphi' > 0$, $\varphi(s) \to 0$ as $s \to -\infty$,
$\varphi(s + \delta) \le \varphi(s) + \varphi'(s)\,\delta + \tfrac{\beta}{2}\,\delta^2$ for all
$s, \delta$, for every $S$ some $m > 0$ has $\varphi'(s) \ge m$ for all $s \ge S$, and
$u \mapsto \varphi'(-u)$ has a tight exponential tail with constants $c, a, \mu_+, \mu_-, u_+, u_-$.
Let $L$ be such that $\frac{1}{n} \sum_i \langle v, z_i \rangle^2 \le L \|v\|^2$ for every
$v \in V$, let $w_0 \in V$ and $\eta > 0$ with $\eta \beta L < 2$, and let $w(0) = w_0$ and
$w(t+1) = w(t) - \eta\, \frac{1}{n} \sum_i \varphi'\bigl(\langle w(t), z_i \rangle\bigr)\, z_i$. Let
$\gamma(u) = \min_i \bigl(-\langle u, z_i \rangle\bigr)$, and let $u_0$ be a max-margin direction:
$\|u_0\| = 1$ and $\gamma(u) \le \gamma(u_0)$ for every $u$ with $\|u\| \le 1$. Suppose the data are
linearly separable: some $u \in V$ has $\langle u, z_i \rangle < 0$ for every $i$. Then there is $C$
such that
$$\left\| \frac{w(t)}{\|w(t)\|} - u_0 \right\| \le C\, \frac{1 + \log \log t}{\log t}$$
for every large enough integer $t$. Here $w / \|w\|$ is read as $0$ when $w = 0$.

The source's samples $(x_i, y_i)$ correspond to $z_i = -y_i x_i$ and its loss $\ell$ to
$\ell(u) = \varphi(-u)$; the loss here is averaged over the samples rather than summed, and the step
condition $\eta \beta L < 2$ stands in for the source's $\eta < 2 \beta^{-1} \sigma_{\max}^{-2}(X)$.

Source: [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of
Gradient Descent on Separable Data* (Theorem 5, Equation (8))][soudry2018implicitv7]. -/
theorem exists_norm_normalize_gdGenFrom_sub_le_log_log [FiniteDimensional ℝ V] (z : Fin n → V)
    {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ} (h : IsSmoothTailLoss φ φ' β c a μp μm up um)
    (hsep : Separable z) {L : ℝ} (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) :
    ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      ‖‖gdGenFrom φ' z η w₀ t‖⁻¹ • gdGenFrom φ' z η w₀ t - u₀‖
        ≤ C * (1 + Real.log (Real.log (t : ℝ))) / Real.log (t : ℝ) := by
  obtain ⟨D, hD⟩ := exists_norm_smul_gdGenFrom_sub_le_log_log z h hsep hL w₀ hη hηβ hu₀
  obtain ⟨_, ha, _, _, _, _, _, _⟩ := h.tail
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hk0 : 0 < a * margin z u₀ := mul_pos ha (lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1))
  have hlogt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := (tendsto_one_add_log_div.comp hlogt).const_mul D
  rw [mul_zero] at hg
  refine ⟨2 * D, ?_⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [eventually_ge_atTop 3, hg.eventually (gt_mem_nhds hhalf)] with t ht hsmall
  have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hl0 : 0 < Real.log (t : ℝ) := by linarith [one_lt_log_of_three_le h3]
  simp only [Function.comp] at hsmall
  rw [← mul_div_assoc, div_lt_iff₀ hl0] at hsmall
  have := (norm_normalize_sub_le hu₀.1 hk0 hl0 (hD t ht) (by linarith)).2
  rw [mul_assoc]
  exact this

/-- **Rate $O(1 / \log t)$ when every support vector has positive dual weight.** Let $V$ be a
finite-dimensional real inner product space and $z_1, \dots, z_n \in V$ with $n \ge 1$. Let
$\varphi, \varphi' : \mathbb{R} \to \mathbb{R}$ and
$\beta, c, a, \mu_+, \mu_-, u_+, u_- \in \mathbb{R}$ be such that $\varphi$ is positive and
differentiable with derivative $\varphi' > 0$, $\varphi(s) \to 0$ as $s \to -\infty$,
$\varphi(s + \delta) \le \varphi(s) + \varphi'(s)\,\delta + \tfrac{\beta}{2}\,\delta^2$ for all
$s, \delta$, for every $S$ some $m > 0$ has $\varphi'(s) \ge m$ for all $s \ge S$, and
$u \mapsto \varphi'(-u)$ has a tight exponential tail with constants $c, a, \mu_+, \mu_-, u_+, u_-$.
Let $L$ be such that $\frac{1}{n} \sum_i \langle v, z_i \rangle^2 \le L \|v\|^2$ for every
$v \in V$, let $w_0 \in V$ and $\eta > 0$ with $\eta \beta L < 2$, and let $w(0) = w_0$ and
$w(t+1) = w(t) - \eta\, \frac{1}{n} \sum_i \varphi'\bigl(\langle w(t), z_i \rangle\bigr)\, z_i$. Let
$\gamma(u) = \min_i \bigl(-\langle u, z_i \rangle\bigr)$, and let $u_0$ be a max-margin direction:
$\|u_0\| = 1$ and $\gamma(u) \le \gamma(u_0)$ for every $u$ with $\|u\| \le 1$. Let
$\alpha_1, \dots, \alpha_n \ge 0$ with $u_0 = -\sum_i \alpha_i z_i$, with
$\alpha_i \bigl(-\langle u_0, z_i \rangle - \gamma(u_0)\bigr) = 0$ for every $i$, and with
$\alpha_i > 0$ for every $i$ such that $-\langle u_0, z_i \rangle = \gamma(u_0)$. Then there is $C$
such that
$$\left\| \frac{w(t)}{\|w(t)\|} - u_0 \right\| \le \frac{C}{\log t}$$
for every large enough integer $t$. Here $w / \|w\|$ is read as $0$ when $w = 0$.

The source's samples $(x_i, y_i)$ correspond to $z_i = -y_i x_i$ and its loss $\ell$ to
$\ell(u) = \varphi(-u)$; the loss here is averaged over the samples rather than summed, and the step
condition $\eta \beta L < 2$ stands in for the source's $\eta < 2 \beta^{-1} \sigma_{\max}^{-2}(X)$.

Source: [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of
Gradient Descent on Separable Data* (Theorem 5)][soudry2018implicitv7], which gives the rate
$O(1 / \log t)$ for almost every dataset; here it is proved under the dual-weight condition above,
which is from [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of
Gradient Descent on Separable Data* (Section 2, "Degenerate and Non-Degenerate Data Sets"; Lemma 12
in Appendix B)][soudry2018implicitv7]. -/
theorem exists_norm_normalize_gdGenFrom_sub_le_of_pos_dual [FiniteDimensional ℝ V]
    (z : Fin n → V) {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}
    (h : IsSmoothTailLoss φ φ' β c a μp μm up um) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) (w₀ : V) {η : ℝ} (hη : 0 < η)
    (hηβ : η * β * L < 2) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0)
    (hpos : ∀ i, IsSupportVector z u₀ i → 0 < α i) :
    ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      ‖‖gdGenFrom φ' z η w₀ t‖⁻¹ • gdGenFrom φ' z η w₀ t - u₀‖ ≤ C / Real.log (t : ℝ) := by
  have hsep := separable_of_dual_weights hu₀.1 hα hrep hsl
  obtain ⟨D, hD⟩ := exists_norm_smul_gdGenFrom_sub_le_of_pos_dual z h hL w₀ hη hηβ hu₀
    hα hrep hsl hpos
  obtain ⟨_, ha, _, _, _, _, _, _⟩ := h.tail
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hk0 : 0 < a * margin z u₀ := mul_pos ha (lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1))
  have hlogt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨2 * D, ?_⟩
  filter_upwards [eventually_ge_atTop 3, hlogt.eventually_ge_atTop (2 * D)] with t ht hbig
  have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hl0 : 0 < Real.log (t : ℝ) := by linarith [one_lt_log_of_three_le h3]
  simp only [Function.comp] at hbig
  exact (norm_normalize_sub_le hu₀.1 hk0 hl0 (hD t (by omega)) (by linarith)).2

end

end Cslib.MachineLearning.ImplicitBias

end

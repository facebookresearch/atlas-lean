/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibExt.Quantum.FiniteState
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.CStarAlgebra.Matrix



/-!
# Time-averaged macroscopic deviation for a Hamiltonian without resonances

Finite spectral expansions and exponential averaging give the mean and mean-square deviation
of a projected, normalized state. The finite weighted bound also covers an empty set of
unequal index pairs.

## Main results

`PhyslibExt.Physics.timeAverage_macroscopicDeviation_of_noResonances` proves both time-average
limits and bounds the mean-square deviation uniformly over normalized initial states. Its private
helpers are `PhyslibExt.Physics.timeAverage_cexp`, `PhyslibExt.Physics.timeAverage_fourier`,
`PhyslibExt.Physics.exp_mulVec_eigenvector`, `PhyslibExt.Physics.evolution_expansion`,
`PhyslibExt.Physics.projection_norm_sq`, `PhyslibExt.Physics.expectation_expansion`,
`PhyslibExt.Physics.phase_product`, `PhyslibExt.Physics.finite_deviation_bound`,
`PhyslibExt.Physics.weight_fourier`, `PhyslibExt.Physics.first_mean`,
`PhyslibExt.Physics.resonant_sum`, `PhyslibExt.Physics.square_fourier_mean`, and
`PhyslibExt.Physics.deviation_mean`.

Sources: J. von Neumann, *Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik*,
Zeitschrift für Physik 57 (1929), 30–70 (English translation by R. Tumulka, The European Physical
Journal H 35 (2010), 201–237), Section 2.3, equations (72)–(78), with the bound at (79)–(82),
in the numbering of the translation, arXiv:1003.2133v2; S. Goldstein, J. L. Lebowitz,
R. Tumulka and N. Zanghì, *Long-time behavior of macroscopic quantum systems*, The European
Physical Journal H 35 (2010), 173–200, equations (15)–(20).
-/

public section
open Matrix Filter Topology
namespace PhyslibExt.Physics
private theorem timeAverage_cexp (a : ℝ) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
      Complex.exp (((a : ℂ) * Complex.I) * t)) atTop (𝓝 (if a = 0 then 1 else 0)) := by
  by_cases ha : a = 0
  · subst a
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [intervalIntegral.integral_const, hT.ne' ]
  · simp only [ite_eq_right ha]
    let z : ℂ := (a : ℂ) * Complex.I
    have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero
    have hn (T : ℝ) : ‖Complex.exp (z * T)‖ = 1 := by
      simp [Complex.norm_exp, z, Complex.mul_re, Complex.mul_im]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (g := fun T : ℝ => (2 / ‖z‖) * T⁻¹)
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [sub_zero, integral_exp_mul_complex hz]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_mul, norm_inv,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
      have hbound : ‖Complex.exp (z * T) - 1‖ ≤ 2 := by
        have hh := norm_sub_le (Complex.exp (z * T)) (1 : ℂ)
        rw [hn, norm_one] at hh
        linarith
      calc T⁻¹ * (‖Complex.exp (z * T) - 1‖ / ‖z‖)
          ≤ T⁻¹ * (2 / ‖z‖) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hbound (norm_nonneg _)) (inv_nonneg.mpr hT.le)
        _ = (2 / ‖z‖) * T⁻¹ := mul_comm _ _
    · simpa using (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).const_mul
        (2 / ‖z‖)
private theorem timeAverage_fourier {ι : Type*} [Fintype ι] (k : ι → ℂ) (a : ι → ℝ) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
      (∑ i, k i * Complex.exp (((a i : ℂ) * Complex.I) * t)).re) atTop
      (𝓝 ((∑ i, if a i = 0 then k i else 0).re)) := by
  classical
  have hcont : Continuous (fun t : ℝ => ∑ i, k i * Complex.exp (((a i : ℂ) * Complex.I) * t)) := by
    fun_prop
  have hc : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
      ∑ i, k i * Complex.exp (((a i : ℂ) * Complex.I) * t)) atTop
      (𝓝 (∑ i, if a i = 0 then k i else 0)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      (timeAverage_cexp (a i)).const_mul (k i)
    simp only [mul_ite, mul_one, mul_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro T
    dsimp only
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (show Continuous (fun t : ℝ => k i * Complex.exp (((a i : ℂ) * Complex.I) * t)) by
        fun_prop).intervalIntegrable 0 T), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    ring
  have hr := Complex.continuous_re.tendsto _ |>.comp hc
  convert hr using 1
  ext T
  dsimp only [Function.comp_def]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact congrArg (fun x : ℝ => T⁻¹ * x)
    (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T))

private theorem exp_mulVec_eigenvector {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (v : Fin D → ℂ) (z : ℂ) (hv : A *ᵥ v = z • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp z • v := by
  have hpow (n : ℕ) : A ^ n *ᵥ v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ', ← mulVec_mulVec, hn, mulVec_smul, hv, smul_smul, pow_succ, mul_comm]
  let f : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] (Fin D → ℂ) :=
    { toFun := fun B => B *ᵥ v
      map_add' := fun B C => add_mulVec B C v
      map_smul' := fun c B => smul_mulVec c B v }
  open scoped Matrix.Norms.Operator in
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map f
    f.continuous_of_finiteDimensional
  have hsum' : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * z ^ n) • v)
      (NormedSpace.exp A *ᵥ v) := by
    dsimp only [Function.comp_def, f, LinearMap.coe_mk, AddHom.coe_mk] at hsum
    simpa only [smul_mulVec, hpow, smul_smul] using! hsum
  have hscalar := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  rw [← Complex.exp_eq_exp_ℂ] at hscalar
  exact hsum'.unique hscalar
private theorem evolution_expansion {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ)
    (φ : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (E : Fin D → ℝ)
    (hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp)
    (ψ₀ : EuclideanSpace ℂ (Fin D)) (t : ℝ) :
    WithLp.toLp 2 (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ ψ₀.ofLp) =
      ∑ α, (inner ℂ (φ α) ψ₀ * Complex.exp (-((E α : ℂ) * Complex.I) * t)) • φ α := by
  have he (α : Fin D) : NormedSpace.exp (-t • (Complex.I • H)) *ᵥ (φ α).ofLp =
      Complex.exp (-((E α : ℂ) * Complex.I) * t) • (φ α).ofLp := by
    apply exp_mulVec_eigenvector
    rw [smul_mulVec, smul_mulVec, hφ, smul_smul, ← smul_assoc, Complex.real_smul,
      Complex.ofReal_neg]
    congr 1
    ring
  conv_lhs => arg 2; arg 2; rw [← φ.sum_repr' ψ₀]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
    he, smul_smul, WithLp.toLp_sum, WithLp.toLp_smul, WithLp.toLp_ofLp]

private theorem projection_norm_sq {D : ℕ} (P : Matrix (Fin D) (Fin D) ℂ)
    (hi : P * P = P) (hh : P.IsHermitian) (x : EuclideanSpace ℂ (Fin D)) :
    (‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 : ℂ) =
      inner ℂ x (WithLp.toLp 2 (P *ᵥ x.ofLp)) := by
  have hs : (‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 : ℂ) =
      inner ℂ (WithLp.toLp 2 (P *ᵥ x.ofLp)) (WithLp.toLp 2 (P *ᵥ x.ofLp)) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hs, Quantum.FiniteState.inner_mulVec_left_of_isHermitian hh, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, hi]
private theorem expectation_expansion {D : ℕ}
    (φ : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (P : Matrix (Fin D) (Fin D) ℂ) (a : Fin D → ℂ) :
    inner ℂ (∑ α, a α • φ α)
        (WithLp.toLp 2 (P *ᵥ (∑ α, a α • φ α).ofLp)) =
      ∑ α, ∑ β, star (a α) * a β *
        inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp)) := by
  rw [sum_inner]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
    WithLp.toLp_sum, WithLp.toLp_smul, inner_sum, inner_smul_left,
    inner_smul_right, Complex.star_def]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  ring
private theorem phase_product (a b t : ℝ) :
    star (Complex.exp (-((a : ℂ) * Complex.I) * t)) *
        Complex.exp (-((b : ℂ) * Complex.I) * t) =
      Complex.exp (((a - b : ℝ) : ℂ) * Complex.I * t) := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

private theorem finite_deviation_bound {D : ℕ} (p b : Fin D → ℝ)
    (q : Fin D → Fin D → ℝ) (hp : ∀ α, 0 ≤ p α) (hpsum : ∑ α, p α = 1)
    (hq : ∀ α β, 0 ≤ q α β) :
    (∑ α, p α * b α) ^ 2 + ∑ α, ∑ β with β ≠ α, p α * p β * q α β ≤
      (⨆ v : {v : Fin D × Fin D // v.1 ≠ v.2}, q v.1.1 v.1.2) +
        ⨆ α : Fin D, b α ^ 2 := by
  classical
  let K : ℝ := ⨆ α : Fin D, b α ^ 2
  let M : ℝ := ⨆ v : {v : Fin D × Fin D // v.1 ≠ v.2}, q v.1.1 v.1.2
  have hK (α : Fin D) : b α ^ 2 ≤ K :=
    le_ciSup (f := fun α : Fin D => b α ^ 2) (Set.finite_range _).bddAbove α
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun v => hq _ _
  have hM (α β : Fin D) (h : β ≠ α) : q α β ≤ M :=
    le_ciSup (f := fun v : {v : Fin D × Fin D // v.1 ≠ v.2} => q v.1.1 v.1.2)
      (Set.finite_range _).bddAbove ⟨(α, β), h.symm⟩
  have hdiag : (∑ α, p α * b α) ^ 2 ≤ K := by
    have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin D))
      (r := fun α => p α * b α) (f := p) (g := fun α => p α * b α ^ 2)
      (fun α _ => hp α) (fun α _ => mul_nonneg (hp α) (sq_nonneg _))
      (fun α _ => le_of_eq (by ring))
    simp only [hpsum, one_mul] at hc
    apply hc.trans
    calc ∑ α, p α * b α ^ 2 ≤ ∑ α, p α * K :=
          Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hK α) (hp α)
      _ = K := by rw [← Finset.sum_mul, hpsum, one_mul]
  have hoff : (∑ α, ∑ β with β ≠ α, p α * p β * q α β) ≤ M := by
    calc ∑ α, ∑ β with β ≠ α, p α * p β * q α β
        ≤ ∑ α, ∑ β with β ≠ α, p α * p β * M := by
          apply Finset.sum_le_sum
          intro α _
          apply Finset.sum_le_sum
          intro β hβ
          exact mul_le_mul_of_nonneg_left (hM α β (Finset.mem_filter.mp hβ).2)
            (mul_nonneg (hp α) (hp β))
      _ ≤ ∑ α, ∑ β, p α * p β * M := by
          apply Finset.sum_le_sum
          intro α _
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro β _ _
          exact mul_nonneg (mul_nonneg (hp α) (hp β)) hM0
      _ = M := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hpsum, mul_one, one_mul]
  exact (add_le_add hdiag hoff).trans_eq (add_comm K M)

private theorem weight_fourier {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ)
    (φ : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (E : Fin D → ℝ)
    (hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp)
    (P : Matrix (Fin D) (Fin D) ℂ) (hi : P * P = P) (hh : P.IsHermitian)
    (x : EuclideanSpace ℂ (Fin D)) (t : ℝ) :
    (‖WithLp.toLp 2 (P *ᵥ (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ x.ofLp))‖ ^ 2 : ℂ) =
      ∑ α, ∑ β, (star (inner ℂ (φ α) x) * inner ℂ (φ β) x *
        inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))) *
          Complex.exp ((((E α - E β : ℝ) : ℂ) * Complex.I) * t) := by
  rw [show NormedSpace.exp (-t • (Complex.I • H)) *ᵥ x.ofLp =
      (WithLp.toLp 2 (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ x.ofLp)).ofLp from rfl,
    projection_norm_sq P hi hh, evolution_expansion H φ E hφ x t, expectation_expansion]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [star_mul]
  calc _ = (star (inner ℂ (φ α) x) * inner ℂ (φ β) x *
      inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))) *
        (star (Complex.exp (-((E α : ℂ) * Complex.I) * t)) *
          Complex.exp (-((E β : ℂ) * Complex.I) * t)) := by ring
    _ = _ := by rw [phase_product]

private theorem first_mean {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ)
    (φ : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (E : Fin D → ℝ)
    (hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp)
    (hRes : ∀ α β α' β' : Fin D, E α - E β = E α' - E β' →
      (α = α' ∧ β = β') ∨ (α = β ∧ α' = β'))
    (P : Matrix (Fin D) (Fin D) ℂ) (hi : P * P = P) (hh : P.IsHermitian)
    (x : EuclideanSpace ℂ (Fin D)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
      ‖WithLp.toLp 2 (P *ᵥ (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ x.ofLp))‖ ^ 2) atTop
      (𝓝 (∑ α, ‖inner ℂ (φ α) x‖ ^ 2 *
        (inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ α).ofLp))).re)) := by
  classical
  let k (v : Fin D × Fin D) : ℂ := star (inner ℂ (φ v.1) x) * inner ℂ (φ v.2) x *
    inner ℂ (φ v.1) (WithLp.toLp 2 (P *ᵥ (φ v.2).ofLp))
  have hz (α β : Fin D) : E α - E β = 0 ↔ α = β := by
    constructor
    · intro h
      exact (hRes α β α α (by simpa using h)).elim (fun h => h.2.symm) (fun h => h.1)
    · rintro rfl
      exact sub_self _
  have hw (t : ℝ) : ‖WithLp.toLp 2 (P *ᵥ
      (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ x.ofLp))‖ ^ 2 =
      (∑ v : Fin D × Fin D, k v *
        Complex.exp ((((E v.1 - E v.2 : ℝ) : ℂ) * Complex.I) * t)).re := by
    simpa only [Fintype.sum_prod_type, k, ← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re (weight_fourier H φ E hφ P hi hh x t)
  have h := timeAverage_fourier k (fun v => E v.1 - E v.2)
  convert h using 1
  · ext T
    simp only [hw]
  · simp only [Fintype.sum_prod_type, hz, k, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem resonant_sum {D : ℕ} (E : Fin D → ℝ) (k : Fin D → Fin D → ℂ)
    (hRes : ∀ α β α' β' : Fin D, E α - E β = E α' - E β' →
      (α = α' ∧ β = β') ∨ (α = β ∧ α' = β')) :
    (∑ α, ∑ β, ∑ γ, ∑ δ, if (E α - E β) + (E γ - E δ) = 0 then
      k α β * k γ δ else 0) =
      (∑ α, k α α) ^ 2 + ∑ α, ∑ β with β ≠ α, k α β * k β α := by
  classical
  have hz (α β : Fin D) : E α - E β = 0 ↔ α = β := by
    constructor
    · intro h
      exact (hRes α β α α (by simpa using h)).elim (fun h => h.2.symm) (fun h => h.1)
    · rintro rfl
      exact sub_self _
  have hpair (α β γ δ : Fin D) (hab : α ≠ β) :
      (E α - E β) + (E γ - E δ) = 0 ↔ γ = β ∧ δ = α := by
    constructor
    · intro h
      rcases hRes α β δ γ (by linarith) with h | h
      · exact ⟨h.2.symm, h.1.symm⟩
      · exact (hab h.1).elim
    · rintro ⟨rfl, rfl⟩
      ring
  have hterm (α β : Fin D) :
      (∑ γ, ∑ δ, if (E α - E β) + (E γ - E δ) = 0 then k α β * k γ δ else 0) =
        if α = β then k α β * (∑ γ, k γ γ) else k α β * k β α := by
    by_cases hab : α = β
    · subst β
      simp only [sub_self, zero_add, hz]
      simp [← Finset.mul_sum]
    · simp only [hpair _ _ _ _ hab, ite_eq_right hab]
      simp [ite_and]
  simp_rw [hterm]
  have hrow (α : Fin D) : (∑ β, if α = β then k α β * (∑ γ, k γ γ) else k α β * k β α) =
      k α α * (∑ γ, k γ γ) + ∑ β with β ≠ α, k α β * k β α := by
    have hsplit (β : Fin D) :
        (if α = β then k α β * (∑ γ, k γ γ) else k α β * k β α) =
          (if α = β then k α β * (∑ γ, k γ γ) else 0) +
            (if β ≠ α then k α β * k β α else 0) := by
      by_cases h : α = β
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_filter]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, pow_two]

private theorem square_fourier_mean {D : ℕ} (E : Fin D → ℝ) (k : Fin D → Fin D → ℂ)
    (hRes : ∀ α β α' β' : Fin D, E α - E β = E α' - E β' →
      (α = α' ∧ β = β') ∨ (α = β ∧ α' = β'))
    (w : ℝ → ℝ) (hw : ∀ t, (w t : ℂ) = ∑ α, ∑ β, k α β *
      Complex.exp ((((E α - E β : ℝ) : ℂ) * Complex.I) * t)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t ^ 2) atTop
      (𝓝 (((∑ α, k α α) ^ 2 + ∑ α, ∑ β with β ≠ α, k α β * k β α).re)) := by
  classical
  let a (v : (Fin D × Fin D) × (Fin D × Fin D)) : ℝ :=
    (E v.1.1 - E v.1.2) + (E v.2.1 - E v.2.2)
  let b (v : (Fin D × Fin D) × (Fin D × Fin D)) : ℂ := k v.1.1 v.1.2 * k v.2.1 v.2.2
  have hsq (t : ℝ) : ((w t ^ 2 : ℝ) : ℂ) =
      ∑ v, b v * Complex.exp (((a v : ℂ) * Complex.I) * t) := by
    rw [Complex.ofReal_pow, hw, pow_two]
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, a, b]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro γ _
    apply Finset.sum_congr rfl
    intro δ _
    calc _ = (k α β * k γ δ) *
        (Complex.exp ((((E α - E β : ℝ) : ℂ) * Complex.I) * t) *
          Complex.exp ((((E γ - E δ : ℝ) : ℂ) * Complex.I) * t)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        simp only [Complex.ofReal_add]
        ring
  have h := timeAverage_fourier b a
  have hw' (t : ℝ) : w t ^ 2 =
      (∑ v, b v * Complex.exp (((a v : ℂ) * Complex.I) * t)).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hsq t)
  convert h using 1
  · ext T
    simp only [hw']
  · simp only [Fintype.sum_prod_type, a, b]
    rw [resonant_sum E k hRes]

private theorem deviation_mean {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ)
    (φ : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (E : Fin D → ℝ)
    (hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp)
    (hRes : ∀ α β α' β' : Fin D, E α - E β = E α' - E β' →
      (α = α' ∧ β = β') ∨ (α = β ∧ α' = β'))
    (P : Matrix (Fin D) (Fin D) ℂ) (hi : P * P = P) (hh : P.IsHermitian)
    (x : EuclideanSpace ℂ (Fin D)) (hx : Quantum.FiniteState.IsNormalized x) (r : ℝ) :
    let c : Fin D → ℂ := fun α => inner ℂ (φ α) x
    let Pm : Fin D → Fin D → ℂ := fun α β =>
      inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
      (‖WithLp.toLp 2 (P *ᵥ (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ x.ofLp))‖ ^ 2 - r) ^ 2)
      atTop (𝓝 ((∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2 +
        ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2)) := by
  classical
  dsimp only
  let c (α : Fin D) : ℂ := inner ℂ (φ α) x
  let Pm (α β : Fin D) : ℂ := inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))
  let k (α β : Fin D) : ℂ := star (c α) * c β * Pm α β -
    if α = β then ((‖c α‖ ^ 2 : ℝ) : ℂ) * r else 0
  let w (t : ℝ) : ℝ :=
    ‖WithLp.toLp 2 (P *ᵥ (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ x.ofLp))‖ ^ 2 - r
  have hpsum : ∑ α, ‖c α‖ ^ 2 = 1 := Quantum.FiniteState.sum_bornProb_eq_one φ hx
  have hpsumC : ∑ α, ((‖c α‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hpsum
  have hpdiag (α : Fin D) : Pm α α = ((Pm α α).re : ℂ) := by
    simpa only [Pm, Quantum.FiniteState.expectationValue] using
      Quantum.FiniteState.inner_mulVec_self_eq_expectationValue hh (φ α)
  have hpstar (α β : Fin D) : Pm β α = star (Pm α β) := by
    calc Pm β α = inner ℂ (WithLp.toLp 2 (P *ᵥ (φ β).ofLp)) (φ α) :=
          (Quantum.FiniteState.inner_mulVec_left_of_isHermitian hh (φ β) (φ α)).symm
      _ = star (Pm α β) := by
        simpa only [Pm, Complex.star_def] using
          (inner_conj_symm (𝕜 := ℂ) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp)) (φ α)).symm
  have hkdiag (α : Fin D) : k α α = ((‖c α‖ ^ 2 * ((Pm α α).re - r) : ℝ) : ℂ) := by
    dsimp only [k]
    rw [ite_eq_left rfl, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      hpdiag]
    simp only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hkoff (α β : Fin D) (h : β ≠ α) : k α β * k β α =
      ((‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 : ℝ) : ℂ) := by
    simp only [k, ite_eq_right h, ite_eq_right (Ne.symm h), sub_zero]
    rw [hpstar α β]
    calc _ = (star (c α) * c α) * (star (c β) * c β) * (Pm α β * star (Pm α β)) := by ring
      _ = _ := by
        simp only [Complex.star_def, Complex.conj_mul', Complex.mul_conj',
          ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hw (t : ℝ) : (w t : ℂ) = ∑ α, ∑ β, k α β *
      Complex.exp ((((E α - E β : ℝ) : ℂ) * Complex.I) * t) := by
    dsimp only [w]
    rw [Complex.ofReal_sub, Complex.ofReal_pow, weight_fourier H φ E hφ P hi hh x t]
    simp only [k, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one, ← Finset.sum_mul, hpsumC, one_mul, c, Pm]
  have h := square_fourier_mean E k hRes w hw
  have hlimit : ((∑ α, k α α) ^ 2 + ∑ α, ∑ β with β ≠ α, k α β * k β α).re =
      (∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2 +
        ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 := by
    rw [show (∑ α, k α α) = ((∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - r) : ℝ) : ℂ) by
      simp only [hkdiag, Complex.ofReal_sum]]
    simp only [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β hβ
    rw [hkoff α β (Finset.mem_filter.mp hβ).2, Complex.ofReal_re]
  simpa only [hlimit, w, c, Pm] using h

/-- Let the energy shell be `EuclideanSpace ℂ (Fin D)` with `0 < D`, and let `H` be a complex
matrix with orthonormal eigenbasis `φ` and real eigenvalues `E`, so `H *ᵥ φ α = E α • φ α`
(which already implies `H` is Hermitian). Assume `H` has no resonances: `E α - E β = E α' - E β'`
only if `α = α'` and `β = β'`, or `α = β` and `α' = β'` (in particular the eigenvalues are
pairwise distinct). Let `P` be an orthogonal projection (`P * P = P`, `P` Hermitian) and `d : ℕ`
any natural number (giving reference value `d / D`, specializing to the dimension fraction when
`d` is the rank of `P`), with matrix elements
`Pm α β = ⟪φ α, P φ β⟫`, and let
`F = (⨆ α ≠ β, ‖Pm α β‖ ^ 2) + ⨆ α, (re (Pm α α) - d / D) ^ 2`, where the first supremum is `0`
when `D = 1` (a real supremum over an empty index). For a unit vector `ψ₀`, let
`ψ t = exp (-t • (I • H)) ψ₀` (units with `ħ = 1`; the propagator of
`Chemistry.Quantum.unitary_time_evolution`), `c α = ⟪φ α, ψ₀⟫` and `w t = ‖P ψ t‖ ^ 2`. Then:

1. `T⁻¹ * ∫ t in 0..T, w t` tends to `∑ α, ‖c α‖ ^ 2 * re (Pm α α)` as `T → ∞`;
2. `T⁻¹ * ∫ t in 0..T, (w t - d / D) ^ 2` tends to
   `(∑ α, ‖c α‖ ^ 2 * (re (Pm α α) - d / D)) ^ 2 + ∑ α ≠ β, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2`,
   and this limit is at most `F`.

The diagonal elements `Pm α α` are real because `P` is Hermitian; the statement uses their real
parts. The bound holds uniformly in the initial state `ψ₀`.

Sources: J. von Neumann, *Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik*,
Zeitschrift für Physik 57 (1929), 30–70 (English translation by R. Tumulka, The European Physical
Journal H 35 (2010), 201–237), Section 2.3, equations (72)–(78), with the bound at (79)–(82),
in the numbering of the translation, arXiv:1003.2133v2; S. Goldstein, J. L. Lebowitz,
R. Tumulka and N. Zanghì, *Long-time behavior of macroscopic quantum systems*, The European
Physical Journal H 35 (2010), 173–200, equations (15)–(20). -/
public theorem timeAverage_macroscopicDeviation_of_noResonances {D : ℕ} (hD : 0 < D)
    (H : Matrix (Fin D) (Fin D) ℂ)
    (φ : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (E : Fin D → ℝ)
    (hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp)
    (hRes : ∀ α β α' β' : Fin D, E α - E β = E α' - E β' →
      (α = α' ∧ β = β') ∨ (α = β ∧ α' = β'))
    (P : Matrix (Fin D) (Fin D) ℂ) (hPidem : P * P = P) (hPherm : P.IsHermitian)
    {d : ℕ}
    (ψ₀ : EuclideanSpace ℂ (Fin D)) (hψ₀ : Quantum.FiniteState.IsNormalized ψ₀) :
    let Pm : Fin D → Fin D → ℂ := fun α β => inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))
    let F : ℝ := (⨆ p : {p : Fin D × Fin D // p.1 ≠ p.2}, ‖Pm p.1.1 p.1.2‖ ^ 2) +
      ⨆ α : Fin D, ((Pm α α).re - (d : ℝ) / D) ^ 2
    let ψ : ℝ → EuclideanSpace ℂ (Fin D) := fun t =>
      WithLp.toLp 2 (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ ψ₀.ofLp)
    let c : Fin D → ℂ := fun α => inner ℂ (φ α) ψ₀
    let w : ℝ → ℝ := fun t => ‖WithLp.toLp 2 (P *ᵥ (ψ t).ofLp)‖ ^ 2
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) atTop
        (𝓝 (∑ α, ‖c α‖ ^ 2 * (Pm α α).re)) ∧
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (w t - (d : ℝ) / D) ^ 2) atTop
        (𝓝 ((∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - (d : ℝ) / D)) ^ 2 +
          ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2)) ∧
      (∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - (d : ℝ) / D)) ^ 2 +
          ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 ≤ F
    := by
  clear hD
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [WithLp.ofLp_toLp] using first_mean H φ E hφ hRes P hPidem hPherm ψ₀
  · simpa only [WithLp.ofLp_toLp] using
      deviation_mean H φ E hφ hRes P hPidem hPherm ψ₀ hψ₀ ((d : ℝ) / D)
  · exact finite_deviation_bound
      (fun α => ‖inner ℂ (φ α) ψ₀‖ ^ 2)
      (fun α => (inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ α).ofLp))).re - (d : ℝ) / D)
      (fun α β => ‖inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))‖ ^ 2)
      (fun _ => sq_nonneg _) (Quantum.FiniteState.sum_bornProb_eq_one φ hψ₀)
      (fun _ _ => sq_nonneg _)
end PhyslibExt.Physics

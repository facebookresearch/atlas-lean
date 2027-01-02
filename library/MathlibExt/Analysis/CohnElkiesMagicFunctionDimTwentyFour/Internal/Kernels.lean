/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.ContourSum
public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.CuspEstimates

/-!
# The kernels of the magic function

For a constant `c`, the kernel `kernelK c` is `i / Δ²` times the sum of a quadratic polynomial in
`τ`, whose coefficients are polynomials in `E₂`, `E₄`, `E₆`, and of `c` times a polynomial in the
two forms of level two. Together with `kernelL c` and `kernelL (-c)` it satisfies the relations of a
contour sum with `k = 12` (`kernelTriple`). For `|exp(π i τ)| ≤ 1 / 28`,
`norm_kernelK_sub_kernelK_le` compares the difference of its values at `τ` and `τ - 1` with its
leading terms, and `norm_kernelK_sub_le` compares it with its principal part for `c = -432 / π²`,
both with explicit bounds that depend on `|τ|`.

The kernels are due to H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, The sphere
packing problem in dimension 24, Ann. of Math. (2) 185 (2017), arXiv:1603.06518; their properties
are formalized here.
-/

open UpperHalfPlane hiding I
open Complex Filter ModularForm EisensteinSeries
open scoped Real

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

@[expose] public section

-- The kernel `i (-τ² F + (6 i / π) τ A + (36 / π²) B + c G) / Δ²`, where `F`, `A`, `B` are the
-- values of `numF`, `numA`, `numB` at `E₂`, `E₄`, `E₆` and `G` is the value of `numG` at `formW`,
-- `formV`.
noncomputable def kernelK (c : ℂ) (τ : ℍ) : ℂ :=
  I * ((-(τ : ℂ) ^ 2 * numF (E2 τ) (E₄ τ) (E₆ τ) + 6 * I / π * τ * numA (E2 τ) (E₄ τ) (E₆ τ) +
    36 / π ^ 2 * numB (E₄ τ) (E₆ τ) + c * numG (formW τ) (formV τ)) / discriminant τ ^ 2)

-- The function `-i (F + c G) / Δ²`, where `F` is the value of `numF` at `E₂`, `E₄`, `E₆` and `G` is
-- the value of `numG` at `formV`, `formW`.
noncomputable def kernelL (c : ℂ) (τ : ℍ) : ℂ :=
  -(I * ((numF (E2 τ) (E₄ τ) (E₆ τ) + c * numG (formV τ) (formW τ)) / discriminant τ ^ 2))

end

public section

variable {σ τ : ℍ} {c : ℂ}

/-! ### Functional equations -/

private lemma kernelK_neg_inv (h : (σ : ℂ) = -1 / τ) :
    kernelK c σ * τ ^ 12 = τ ^ 2 * kernelL c τ := by
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  have hD : discriminant σ = τ ^ 12 * discriminant τ := by
    rw [discriminant_eq, discriminant_eq, formV_neg_inv h, formW_neg_inv h]; ring
  have hD0 := discriminant_ne_zero τ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4 : E₄ σ = τ ^ 4 * E₄ τ := modularForm_neg_inv (k := 4) E₄ h
  have h6 : E₆ σ = τ ^ 6 * E₆ τ := modularForm_neg_inv (k := 6) E₆ h
  have hG : numG (formW σ) (formV σ) = -(τ ^ 14 * numG (formV τ) (formW τ)) := by
    rw [formV_neg_inv h, formW_neg_inv h, numG, numG]; ring
  have hN : -(σ : ℂ) ^ 2 * numF (E2 σ) (E₄ σ) (E₆ σ) + 6 * I / π * σ * numA (E2 σ) (E₄ σ) (E₆ σ) +
      36 / π ^ 2 * numB (E₄ σ) (E₆ σ) = -(τ ^ 14 * numF (E2 τ) (E₄ τ) (E₆ τ)) := by
    rw [h4, h6, E2_neg_inv h, h, numF, numF, numA, numB]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [kernelK, kernelL, hN, hG, hD]
  field_simp
  ring

private lemma shift_values (h : (σ : ℂ) = τ + 1 ∨ (σ : ℂ) = τ - 1) : E2 σ = E2 τ ∧ E₄ σ = E₄ τ ∧
    E₆ σ = E₆ τ ∧ formV σ = -formV τ ∧ formW σ = formV τ + formW τ ∧
      discriminant σ = discriminant τ := by
  have key : ∀ {σ τ : ℍ}, (σ : ℂ) = τ + 1 → E2 σ = E2 τ ∧ E₄ σ = E₄ τ ∧ E₆ σ = E₆ τ ∧
      formV σ = -formV τ ∧ formW σ = formV τ + formW τ ∧ discriminant σ = discriminant τ :=
    fun h ↦ ⟨E2_add_one h, modularForm_add_one (k := 4) E₄ h,
      modularForm_add_one (k := 6) E₆ h, formV_add_one h, formW_add_one h, by
        rw [discriminant_eq, discriminant_eq, formV_add_one h, formW_add_one h]; ring⟩
  rcases h with h | h
  · exact key h
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key (σ := τ) (τ := σ) (by rw [h]; ring)
    refine ⟨h1.symm, h2.symm, h3.symm, by rw [h4, neg_neg], ?_, h6.symm⟩
    rw [h5, h4]; ring

private lemma kernelL_shift (h : (σ : ℂ) = τ + 1 ∨ (σ : ℂ) = τ - 1) :
    kernelL (-c) σ = kernelL c τ := by
  rcases shift_values h with ⟨e₂, e₄, e₆, eV, eW, eD⟩
  simp only [kernelL, numG, e₂, e₄, e₆, eV, eW, eD]
  ring

private lemma kernelK_shift (h : (σ : ℂ) = τ + 1 ∨ (σ : ℂ) = τ - 1) :
    kernelK c σ - kernelK c τ = I * ((((τ : ℂ) ^ 2 - (σ : ℂ) ^ 2) * numF (E2 τ) (E₄ τ) (E₆ τ) +
      6 * I / π * (σ - τ) * numA (E2 τ) (E₄ τ) (E₆ τ) + c * numG (formV τ) (formW τ)) /
        discriminant τ ^ 2) := by
  rcases shift_values h with ⟨e₂, e₄, e₆, eV, eW, eD⟩
  simp only [kernelK, numG, e₂, e₄, e₆, eV, eW, eD]
  ring

/-! ### The relations of a contour sum -/

-- For `Im w > 0`, the point `ofComplex w` of the upper half plane is `w`.
lemma coe_ofComplex {w : ℂ} (hw : 0 < w.im) : ((ofComplex w : ℍ) : ℂ) = w := by
  rw [ofComplex_apply_of_im_pos hw]

private lemma differentiableOn_forms :
    DifferentiableOn ℂ (fun w ↦ E2 (ofComplex w)) {w | 0 < w.im} ∧
    DifferentiableOn ℂ (fun w ↦ E₄ (ofComplex w)) {w | 0 < w.im} ∧
    DifferentiableOn ℂ (fun w ↦ E₆ (ofComplex w)) {w | 0 < w.im} ∧
    DifferentiableOn ℂ (fun w ↦ formV (ofComplex w)) {w | 0 < w.im} ∧
    DifferentiableOn ℂ (fun w ↦ formW (ofComplex w)) {w | 0 < w.im} ∧
    DifferentiableOn ℂ (fun w ↦ discriminant (ofComplex w)) {w | 0 < w.im} := by
  have hV := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_formV
  have hW := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_formW
  refine ⟨UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable,
    UpperHalfPlane.mdifferentiable_iff.mp E₄.holo', UpperHalfPlane.mdifferentiable_iff.mp E₆.holo',
    hV, hW, ?_⟩
  exact ((((hV.mul hW).mul (hV.add hW)).pow 2).div_const 256).congr fun w _ ↦ discriminant_eq _

private lemma differentiableOn_kernelK (c : ℂ) :
    DifferentiableOn ℂ (fun w ↦ kernelK c (ofComplex w)) {w | 0 < w.im} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := differentiableOn_forms
  have h0 : ∀ w ∈ {w : ℂ | 0 < w.im}, discriminant (ofComplex w) ^ 2 ≠ 0 :=
    fun w _ ↦ pow_ne_zero 2 (discriminant_ne_zero _)
  have h : DifferentiableOn ℂ (fun w ↦ I * ((-w ^ 2 * numF (E2 (ofComplex w)) (E₄ (ofComplex w))
      (E₆ (ofComplex w)) + 6 * I / π * w * numA (E2 (ofComplex w)) (E₄ (ofComplex w))
        (E₆ (ofComplex w)) + 36 / π ^ 2 * numB (E₄ (ofComplex w)) (E₆ (ofComplex w)) +
          c * numG (formW (ofComplex w)) (formV (ofComplex w))) / discriminant (ofComplex w) ^ 2))
      {w | 0 < w.im} := by
    refine DifferentiableOn.const_mul (DifferentiableOn.div ?_ (h6.pow 2) h0) I
    simp only [numF, numA, numB, numG]
    fun_prop
  exact h.congr fun w hw ↦ by simp only [kernelK, coe_ofComplex hw]

private lemma differentiableOn_kernelL (c : ℂ) :
    DifferentiableOn ℂ (fun w ↦ kernelL c (ofComplex w)) {w | 0 < w.im} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := differentiableOn_forms
  have h0 : ∀ w ∈ {w : ℂ | 0 < w.im}, discriminant (ofComplex w) ^ 2 ≠ 0 :=
    fun w _ ↦ pow_ne_zero 2 (discriminant_ne_zero _)
  unfold kernelL
  refine (DifferentiableOn.const_mul (DifferentiableOn.div ?_ (h6.pow 2) h0) I).neg
  simp only [numF, numG]
  fun_prop

-- For `Im w > 0`, the value of `nome` at the point `w` is `exp(π i w)`.
lemma nome_ofComplex {w : ℂ} (hw : 0 < w.im) : nome (ofComplex w) = cexp (π * I * w) := by
  rw [nome, coe_ofComplex hw]

-- For `Im w > 0`, the absolute value of `nome` at the point `w` is `exp(-π Im w)`.
lemma norm_nome_ofComplex {w : ℂ} (hw : 0 < w.im) :
    ‖nome (ofComplex w)‖ = rexp (-(π * w.im)) := by
  rw [norm_nome, ← coe_im, coe_ofComplex hw]

-- For `Im w ≥ 2`, the absolute value of `nome` at the point `w` is at most `1 / 28`.
lemma norm_nome_ofComplex_le {w : ℂ} (hw : 2 ≤ w.im) : ‖nome (ofComplex w)‖ ≤ 1 / 28 := by
  rw [norm_nome_ofComplex (by linarith)]
  exact (exp_bounds (by nlinarith [Real.two_le_pi])).1

private lemma norm_kernelL_le (h : ‖nome τ‖ ≤ 1 / 28) :
    ‖kernelL c τ‖ ≤ (10000000000 + 200000000 * ‖c‖) * ‖nome τ‖ := by
  have h0 : 0 < ‖nome τ‖ := norm_pos_iff.mpr (nome_ne_zero τ)
  have h1 := norm_numF_le h
  have h2 := norm_numG_le h
  have h3 := norm_inv_discriminant_sq_le h
  rw [norm_pow] at h1 h3
  rw [kernelL, norm_neg, norm_mul, norm_I, one_mul, div_eq_mul_inv, norm_mul]
  have h4 : ‖numF (E2 τ) (E₄ τ) (E₆ τ) + c * numG (formV τ) (formW τ)‖ ≤
      (5000000000 + 100000000 * ‖c‖) * ‖nome τ‖ ^ 5 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg c)
    have h6 : (‖nome τ‖ ^ 2) ^ 3 ≤ ‖nome τ‖ ^ 5 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
    linarith [pow_pos h0 5]
  calc _ ≤ (5000000000 + 100000000 * ‖c‖) * ‖nome τ‖ ^ 5 * (2 * ((‖nome τ‖ ^ 2) ^ 2)⁻¹) := by
        gcongr
    _ = _ := by field_simp; ring

private lemma decays_kernelL (c : ℂ) : Decays (fun w ↦ kernelL c (ofComplex w)) where
  continuousOn := (differentiableOn_kernelL c).continuousOn
  isBigO := by
    refine Asymptotics.IsBigO.of_bound (10000000000 + 200000000 * ‖c‖) ?_
    filter_upwards [preimage_mem_comap (eventually_ge_atTop 2)] with w (hw : 2 ≤ w.im)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← norm_nome_ofComplex (by linarith)]
    exact norm_kernelL_le (norm_nome_ofComplex_le hw)

-- The functions `kernelK c`, `kernelL c` and `kernelL (-c)` satisfy the relations of a contour sum
-- with `k = 12`.
lemma kernelTriple (c : ℂ) : KernelTriple 12 (fun w ↦ kernelK c (ofComplex w))
    (fun w ↦ kernelL c (ofComplex w)) (fun w ↦ kernelL (-c) (ofComplex w)) where
  differentiableOn := differentiableOn_kernelK c
  decays := ⟨decays_kernelL c, decays_kernelL (-c)⟩
  inversion {w} hw := by
    have h := kernelK_neg_inv (c := c) (σ := ofComplex (-1 / w)) (τ := ofComplex w)
      (by rw [coe_ofComplex hw, coe_ofComplex (im_neg_one_div hw)])
    rwa [coe_ofComplex hw] at h
  difference {w} hw := by
    have h1 : 0 < (w + 1).im := by simpa using hw
    have h2 : 0 < (w - 1).im := by simpa using hw
    have e1 := kernelK_shift (c := c) (σ := ofComplex (w + 1)) (τ := ofComplex w)
      (by rw [coe_ofComplex hw, coe_ofComplex h1]; exact Or.inl rfl)
    have e2 := kernelK_shift (c := c) (σ := ofComplex (w - 1)) (τ := ofComplex w)
      (by rw [coe_ofComplex hw, coe_ofComplex h2]; exact Or.inr rfl)
    rw [coe_ofComplex hw, coe_ofComplex h1] at e1
    rw [coe_ofComplex hw, coe_ofComplex h2] at e2
    rw [kernelL]
    linear_combination e1 + e2

-- For `Im w > 0`, the value of `kernelL (-c)` at `w + 1` is the value of `kernelL c` at `w`.
lemma kernelL_add_one (c : ℂ) {w : ℂ} (hw : 0 < w.im) :
    kernelL (-c) (ofComplex (w + 1)) = kernelL c (ofComplex w) :=
  kernelL_shift (Or.inl (by rw [coe_ofComplex hw, coe_ofComplex (by simpa using hw)]))

-- For `Im w > 0`, the value of `kernelL (-c)` at `w - 1` is the value of `kernelL c` at `w`.
lemma kernelL_sub_one (c : ℂ) {w : ℂ} (hw : 0 < w.im) :
    kernelL (-c) (ofComplex (w - 1)) = kernelL c (ofComplex w) :=
  kernelL_shift (Or.inr (by rw [coe_ofComplex hw, coe_ofComplex (by simpa using hw)]))

/-! ### Growth at the cusp -/

private lemma norm_six_I_div_pi_le : ‖(6 * I / π : ℂ)‖ ≤ 3 := by
  rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, div_le_iff₀ Real.pi_pos]
  linarith [Real.two_le_pi]

private lemma norm_const_div_pi_sq_le {a : ℝ} (ha : 0 ≤ a) : ‖(a / π ^ 2 : ℂ)‖ ≤ a / 4 := by
  rw [norm_div, norm_pow, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg ha]
  gcongr
  nlinarith [Real.two_le_pi]

-- If `|exp(π i τ)| ≤ 1 / 28`, then `kernelK (-432 / π²)` differs from
-- `(-725760 τ / π + 2419200 i / π²) exp(-2 π i τ)` by at most a constant times `(1 + |τ|)²`.
lemma norm_kernelK_sub_le (h : ‖nome τ‖ ≤ 1 / 28) :
    ‖kernelK (-(432 / π ^ 2)) τ - (-725760 / π * τ + 2419200 * I / π ^ 2) * (nome τ ^ 2)⁻¹‖ ≤
      1000000000 * (1 + ‖(τ : ℂ)‖) ^ 2 := by
  have hx : nome τ ^ 2 ≠ 0 := pow_ne_zero 2 (nome_ne_zero τ)
  have hD0 : discriminant τ ^ 2 ≠ 0 := pow_ne_zero 2 (discriminant_ne_zero τ)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 := norm_numF_le h
  have h2 := norm_numA_mul_sub_le h
  have h3 := norm_numB_mul_sub_le h
  have h4 := norm_inv_discriminant_sq_le h
  have hX : ‖nome τ ^ 2‖ ≤ 1 / 784 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)
  have hX0 : 0 < ‖nome τ ^ 2‖ := norm_pos_iff.mpr hx
  have e : kernelK (-(432 / π ^ 2)) τ - (-725760 / π * τ + 2419200 * I / π ^ 2) *
      (nome τ ^ 2)⁻¹ = I * (-((τ : ℂ) ^ 2 * (numF (E2 τ) (E₄ τ) (E₆ τ) * (discriminant τ ^ 2)⁻¹)) +
        6 * I / π * (τ * ((numA (E2 τ) (E₄ τ) (E₆ τ) * nome τ ^ 2 - (120960 + 18869760 *
          nome τ ^ 2) * discriminant τ ^ 2) * ((nome τ ^ 2)⁻¹ * (discriminant τ ^ 2)⁻¹) +
            18869760)) +
        (36 : ℝ) / π ^ 2 * (((numB (E₄ τ) (E₆ τ) - 12 * numG (formW τ) (formV τ)) * nome τ ^ 2 -
          67200 * discriminant τ ^ 2) * ((nome τ ^ 2)⁻¹ * (discriminant τ ^ 2)⁻¹))) := by
    rw [kernelK]
    generalize numF (E2 τ) (E₄ τ) (E₆ τ) = F
    generalize numA (E2 τ) (E₄ τ) (E₆ τ) = A
    generalize numB (E₄ τ) (E₆ τ) = B
    generalize numG (formW τ) (formV τ) = G
    generalize discriminant τ ^ 2 = D at *
    generalize nome τ ^ 2 = x at *
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [e, norm_mul, norm_I, one_mul]
  have hT := norm_nonneg (τ : ℂ)
  have b1 : ‖numF (E2 τ) (E₄ τ) (E₆ τ) * (discriminant τ ^ 2)⁻¹‖ ≤ 12000000 := by
    rw [norm_mul]
    calc _ ≤ 4400000000 * ‖nome τ ^ 2‖ ^ 3 * (2 * (‖nome τ ^ 2‖ ^ 2)⁻¹) := by gcongr
      _ = 8800000000 * ‖nome τ ^ 2‖ := by field_simp; ring
      _ ≤ _ := by linarith
  have b2 : ‖(numA (E2 τ) (E₄ τ) (E₆ τ) * nome τ ^ 2 - (120960 + 18869760 * nome τ ^ 2) *
      discriminant τ ^ 2) * ((nome τ ^ 2)⁻¹ * (discriminant τ ^ 2)⁻¹) + 18869760‖ ≤ 40000000 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_inv (nome τ ^ 2), Complex.norm_ofNat]
    calc _ ≤ 5000000000 * ‖nome τ ^ 2‖ ^ 4 * (‖nome τ ^ 2‖⁻¹ * (2 * (‖nome τ ^ 2‖ ^ 2)⁻¹)) +
          18869760 := by gcongr
      _ = 10000000000 * ‖nome τ ^ 2‖ + 18869760 := by field_simp; ring
      _ ≤ _ := by linarith
  have b3 : ‖((numB (E₄ τ) (E₆ τ) - 12 * numG (formW τ) (formV τ)) * nome τ ^ 2 -
      67200 * discriminant τ ^ 2) * ((nome τ ^ 2)⁻¹ * (discriminant τ ^ 2)⁻¹)‖ ≤ 60000000 := by
    rw [norm_mul, norm_mul, norm_inv (nome τ ^ 2)]
    calc _ ≤ 30000000 * ‖nome τ ^ 2‖ ^ 3 * (‖nome τ ^ 2‖⁻¹ * (2 * (‖nome τ ^ 2‖ ^ 2)⁻¹)) := by
          gcongr
      _ = _ := by field_simp; ring
  refine (norm_add₃_le).trans ?_
  rw [norm_neg, norm_mul ((τ : ℂ) ^ 2), norm_mul (6 * I / π), norm_mul (τ : ℂ),
    norm_mul ((36 : ℝ) / π ^ 2 : ℂ), norm_pow]
  calc _ ≤ ‖(τ : ℂ)‖ ^ 2 * 12000000 + 3 * (‖(τ : ℂ)‖ * 40000000) + 36 / 4 * 60000000 := by
        gcongr
        · exact norm_six_I_div_pi_le
        · exact norm_const_div_pi_sq_le (by norm_num)
    _ ≤ _ := by nlinarith

-- If `|exp(π i τ)| ≤ 1 / 28`, the difference of the values of `kernelK c` at `τ` and `τ - 1`
-- differs from `-113218560 / π - (725760 / π) exp(-2 π i τ)` by at most a constant depending on
-- `|c|` times `(1 + |τ|) |exp(π i τ)|`.
lemma norm_kernelK_sub_kernelK_le (h : ‖nome τ‖ ≤ 1 / 28) (hσ : (σ : ℂ) = τ - 1) (c : ℂ) :
    ‖kernelK c τ - kernelK c σ - (-113218560 / π + -725760 / π * (nome τ ^ 2)⁻¹)‖ ≤
      (40000000000 + 200000000 * ‖c‖) * (1 + ‖(τ : ℂ)‖) * ‖nome τ‖ := by
  have hx : nome τ ^ 2 ≠ 0 := pow_ne_zero 2 (nome_ne_zero τ)
  have hD0 : discriminant τ ^ 2 ≠ 0 := pow_ne_zero 2 (discriminant_ne_zero τ)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 := norm_numF_le h
  have h2 := norm_numA_mul_sub_le h
  have h3 := norm_numG_le h
  have h4 := norm_inv_discriminant_sq_le h
  have hY0 : 0 < ‖nome τ‖ := norm_pos_iff.mpr (nome_ne_zero τ)
  have hT := norm_nonneg (τ : ℂ)
  have e : kernelK c τ - kernelK c σ - (-113218560 / π + -725760 / π * (nome τ ^ 2)⁻¹) =
      -(I * ((2 * τ - 1) * (numF (E2 τ) (E₄ τ) (E₆ τ) * (discriminant τ ^ 2)⁻¹) +
        c * (numG (formV τ) (formW τ) * (discriminant τ ^ 2)⁻¹) -
          6 * I / π * ((numA (E2 τ) (E₄ τ) (E₆ τ) * nome τ ^ 2 - (120960 + 18869760 *
            nome τ ^ 2) * discriminant τ ^ 2) * ((nome τ ^ 2)⁻¹ * (discriminant τ ^ 2)⁻¹)))) := by
    have h5 := kernelK_shift (c := c) (σ := σ) (τ := τ) (Or.inr hσ)
    rw [← neg_sub (kernelK c σ), h5, hσ]
    generalize numF (E2 τ) (E₄ τ) (E₆ τ) = F
    generalize numA (E2 τ) (E₄ τ) (E₆ τ) = A
    generalize numG (formV τ) (formW τ) = G
    generalize discriminant τ ^ 2 = D at *
    generalize nome τ ^ 2 = x at *
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [norm_pow] at h1 h2 h4
  have b1 : ‖numF (E2 τ) (E₄ τ) (E₆ τ) * (discriminant τ ^ 2)⁻¹‖ ≤ 8800000000 * ‖nome τ‖ ^ 2 := by
    rw [norm_mul]
    calc _ ≤ 4400000000 * (‖nome τ‖ ^ 2) ^ 3 * (2 * ((‖nome τ‖ ^ 2) ^ 2)⁻¹) := by gcongr
      _ = _ := by field_simp; ring
  have b2 : ‖(numA (E2 τ) (E₄ τ) (E₆ τ) * nome τ ^ 2 - (120960 + 18869760 * nome τ ^ 2) *
      discriminant τ ^ 2) * ((nome τ ^ 2)⁻¹ * (discriminant τ ^ 2)⁻¹)‖ ≤
        10000000000 * ‖nome τ‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_inv (nome τ ^ 2), norm_pow]
    calc _ ≤ 5000000000 * (‖nome τ‖ ^ 2) ^ 4 *
          ((‖nome τ‖ ^ 2)⁻¹ * (2 * ((‖nome τ‖ ^ 2) ^ 2)⁻¹)) := by gcongr
      _ = _ := by field_simp; ring
  have b3 : ‖numG (formV τ) (formW τ) * (discriminant τ ^ 2)⁻¹‖ ≤ 200000000 * ‖nome τ‖ := by
    rw [norm_mul]
    calc _ ≤ 100000000 * ‖nome τ‖ ^ 5 * (2 * ((‖nome τ‖ ^ 2) ^ 2)⁻¹) := by gcongr
      _ = _ := by field_simp; ring
  have b4 : ‖(2 * τ - 1 : ℂ)‖ ≤ 2 * ‖(τ : ℂ)‖ + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat, norm_one]
  have hY : ‖nome τ‖ ^ 2 ≤ ‖nome τ‖ := by nlinarith
  rw [e, norm_neg, norm_mul, norm_I, one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul c, norm_mul (6 * I / π)]
  calc _ ≤ (2 * ‖(τ : ℂ)‖ + 1) * (8800000000 * ‖nome τ‖) + ‖c‖ * (200000000 * ‖nome τ‖) +
        3 * (10000000000 * ‖nome τ‖) := by
        gcongr
        · exact b1.trans (by gcongr)
        · exact norm_six_I_div_pi_le
        · exact b2.trans (by gcongr)
    _ ≤ _ := by
        have := mul_nonneg (mul_nonneg (norm_nonneg c) hT) hY0.le
        nlinarith [mul_nonneg hT hY0.le]

end

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

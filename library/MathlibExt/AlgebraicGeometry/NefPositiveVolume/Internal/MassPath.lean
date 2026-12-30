/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SmoothingGlobal
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallMongeAmpere

/-!
# Comparison of Monge-Ampère masses of cohomologous forms

Let `n = k + 1`, `orientConst R k h > 0`, and let `α, E, χ` be closed (1,1)-forms with `E ≥ 0` and
`χ > 0`. For smooth `ψ, u` assume `|u| ≤ Δ` on the support of `ψ` and `-C χ ≤ d dᶜ ψ ≤ C χ`
everywhere, with `C, Δ ≥ 0`. For `0 ≤ s ≤ 1` suppose `α + s d dᶜ u` is positive on that support and
is positive globally after adding `E`. Then
`∫ ψ (α + d dᶜ u) ^ n ≤ ∫ ψ α ^ n + n Δ C ∫ (α + E) ^ k ∧ χ` (`mass_compare`).

Let `n = k + 1`, let `A` be a positive form and `B` a form of type (1,1). On the standard real frame
the value of `A ^ k ∧ B` is `orientConst R k h * (formDet A * formTrace A B)`
(`mixedTop_orientConst`). Since `formTrace A A = n`, the value of `A ^ n` is
`orientConst R k h * n * formDet A`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

private theorem Pos.eventually_pos {A : TwoForm n} (hA : Pos A) :
    ∀ᶠ B in 𝓝 A, OneOne B → Pos B := by
  have h1 : ∀ᶠ B in 𝓝 A, 0 < formDet B :=
    continuous_formDet.continuousAt.eventually (lt_mem_nhds hA.formDet_pos)
  filter_upwards [hA.eventually, h1] with B hB hB2 hB1 using (hB hB1).pos_of_formDet hB2

open Matrix in
open scoped ComplexOrder in
private theorem formDet_formTrace_mono {A E B : TwoForm n} (hA : Pos A) (hE : Psd E) (hB : Psd B) :
    formDet A * formTrace A B ≤ formDet (A + E) * formTrace (A + E) B := by
  obtain ⟨P, d, hP, hM, hN⟩ := exists_simultaneous_diagonal hA.posDef hE.1.isHermitian
  have hd : ∀ i, 0 ≤ d i := by
    have h1 : (diagonal fun i ↦ (d i : ℂ)).PosSemidef := by
      have h2 := hE.posSemidef.conjTranspose_mul_mul_same P⁻¹
      rw [hN] at h2
      have h3 : (P⁻¹)ᴴ * (Pᴴ * diagonal (fun i ↦ (d i : ℂ)) * P) * P⁻¹ =
          diagonal fun i ↦ (d i : ℂ) := by
        have e1 : (P⁻¹)ᴴ * Pᴴ = 1 := by
          rw [← conjTranspose_mul, mul_nonsing_inv _ hP, conjTranspose_one]
        calc _ = ((P⁻¹)ᴴ * Pᴴ) * diagonal (fun i ↦ (d i : ℂ)) * (P * P⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [e1, mul_nonsing_inv _ hP, Matrix.one_mul, Matrix.mul_one]
      rwa [h3] at h2
    intro i
    have h4 := h1.diag_nonneg (i := i)
    rw [diagonal_apply_eq] at h4
    exact_mod_cast h4
  set S := (P⁻¹)ᴴ * formMat B * P⁻¹ with hS
  have hS0 : ∀ i, 0 ≤ (S i i).re := fun i ↦
    (Complex.nonneg_iff.mp ((hB.posSemidef.conjTranspose_mul_mul_same P⁻¹).diag_nonneg)).1
  have hPH : IsUnit (Pᴴ).det := by rw [det_conjTranspose]; exact hP.star
  have key : ∀ (F : TwoForm n) (c : Fin n → ℝ), (∀ i, 0 < c i) →
      formMat F = Pᴴ * diagonal (fun i ↦ (c i : ℂ)) * P →
      formDet F * formTrace F B =
        Complex.normSq P.det * ∑ i, (∏ j, c j) * (c i)⁻¹ * (S i i).re := by
    intro F c hc hF
    have h1 : formDet F = Complex.normSq P.det * ∏ i, c i := by
      rw [formDet, hF, det_conj_diag, Complex.ofReal_re]
    have hD : (diagonal fun i ↦ (c i : ℂ)) * diagonal (fun i ↦ ((c i)⁻¹ : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      exact mul_inv_cancel₀ (by exact_mod_cast (hc i).ne')
    have h2 : (formMat F)⁻¹ = P⁻¹ * diagonal (fun i ↦ ((c i)⁻¹ : ℂ)) * (P⁻¹)ᴴ := by
      refine inv_eq_right_inv ?_
      rw [hF]
      calc _ = Pᴴ * (diagonal (fun i ↦ (c i : ℂ)) * ((P * P⁻¹) *
            diagonal (fun i ↦ ((c i)⁻¹ : ℂ)))) * (P⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
        _ = Pᴴ * (P⁻¹)ᴴ := by rw [mul_nonsing_inv _ hP, Matrix.one_mul, hD, Matrix.mul_one]
        _ = 1 := by rw [← conjTranspose_mul, nonsing_inv_mul _ hP, conjTranspose_one]
    have h3 : formTrace F B = ∑ i, (c i)⁻¹ * (S i i).re := by
      rw [formTrace, h2]
      have e : P⁻¹ * diagonal (fun i ↦ ((c i)⁻¹ : ℂ)) * (P⁻¹)ᴴ * formMat B =
          P⁻¹ * (diagonal (fun i ↦ ((c i)⁻¹ : ℂ)) * ((P⁻¹)ᴴ * formMat B)) := by
        simp only [Matrix.mul_assoc]
      rw [e, trace_mul_comm, Matrix.mul_assoc, ← hS, trace]
      simp only [diag_apply, diagonal_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [h1, h3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 := key A (fun _ ↦ 1) (fun _ ↦ one_pos) (by simpa using hM)
  have h2 := key (A + E) (fun i ↦ 1 + d i) (fun i ↦ by linarith [hd i]) (by
    rw [formMat_add, hM, hN]
    have : (diagonal fun i ↦ ((1 + d i : ℝ) : ℂ)) = 1 + diagonal fun i ↦ (d i : ℂ) := by
      rw [← diagonal_one, diagonal_add]; congr 1; funext i; push_cast; rfl
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one])
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Complex.normSq_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (hS0 i)
  have h3 : 1 + d i ≤ ∏ j, (1 + d j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h4 : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 + d j) :=
      Finset.one_le_prod₀ fun j _ ↦ by linarith [hd j]
    have := hd i
    nlinarith
  have h5 : (0 : ℝ) < 1 + d i := by linarith [hd i]
  simp only [Finset.prod_const_one, inv_one, mul_one]
  rw [← div_eq_mul_inv, le_div_iff₀ h5, one_mul]
  exact h3

-- For `n = k + 1`, the constant `κ` given by `exists_mixedTop`: the value of `A ^ k ∧ B` on the
-- standard real frame of `ℂⁿ` is `κ * (formDet A * formTrace A B)` for `A` positive and `B` of type
-- (1,1).
def orientConst (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2) : ℝ :=
    (exists_mixedTop R k h).choose

theorem mixedTop_orientConst (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2)
    {A B : TwoForm n} (hA : Pos A) (hB : OneOne B) :
    mixedTop k h A B = orientConst R k h * (formDet A * formTrace A B) :=
  (exists_mixedTop R k h).choose_spec A B hA hB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_wedgePower_top (k : ℕ) (h : 2 * k + 2 = n * 2) (α : Forms n M 2) (x : M) :
    formAt (wedgePower n M α (k + 1)).val x (topFrame (p := 2 * (k + 1)) h) =
      mixedTop k h (formAt α.val x) (formAt α.val x) := by
  rw [formAt_wedgePower]; exact powAlt_top h _

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem wedgePower_poly (α β : Forms n M 2) (m : ℕ) : ∃ w : ℕ → Forms n M (2 * m), ∀ s : ℝ,
    wedgePower n M (α + s • β) m = ∑ j ∈ Finset.range (m + 1), s ^ j • w j := by
  induction m with
  | zero => exact ⟨fun _ ↦ WedgeTheory.unit, fun s ↦ by simp [wedgePower]⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    let a : ℕ → Forms n M (2 * m + 2) := fun j ↦ WedgeTheory.wedge (2 * m) 2 (w j) α
    let b : ℕ → Forms n M (2 * m + 2) := fun j ↦ WedgeTheory.wedge (2 * m) 2 (w j) β
    let w' : ℕ → Forms n M (2 * m + 2) := fun j ↦
      (if j ≤ m then a j else 0) + if j = 0 then 0 else b (j - 1)
    refine ⟨w', fun s ↦ ?_⟩
    have hsum : ∀ (t : Finset ℕ) (f : ℕ → Forms n M (2 * m)) (x : M) (v : Fin (2 * m) → En n),
        formAt (∑ j ∈ t, s ^ j • f j).val x v = ∑ j ∈ t, s ^ j * formAt (f j).val x v := by
      intro t f x v
      induction t using Finset.induction_on with
      | empty => exact formAt_zero x v
      | insert i t hi iht =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ← iht]; rfl
    have hsum2 : ∀ (t : Finset ℕ) (f : ℕ → Forms n M (2 * m + 2)) (x : M)
        (v : Fin (2 * m + 2) → En n),
        formAt (∑ j ∈ t, s ^ j • f j).val x v = ∑ j ∈ t, s ^ j * formAt (f j).val x v := by
      intro t f x v
      induction t using Finset.induction_on with
      | empty => exact formAt_zero x v
      | insert i t hi iht =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ← iht]; rfl
    have hwsum : ∀ (t : Finset ℕ) (B : (Fin 2 → En n) → ℝ) (x : M) (v : Fin (2 * m + 2) → En n),
        wedgeVal (2 * m) 2 (fun u ↦ ∑ j ∈ t, s ^ j * formAt (w j).val x u) B v =
          ∑ j ∈ t, s ^ j * wedgeVal (2 * m) 2 (formAt (w j).val x) B v := by
      intro t B x v
      induction t using Finset.induction_on with
      | empty => simpa using wedgeVal_zero_left (2 * m) 2 B v
      | insert i t hi iht =>
        simp only [Finset.sum_insert hi]
        rw [wedgeVal_add_left, wedgeVal_smul_left, iht]
    refine forms_ext fun x v ↦ ?_
    have e1 : formAt (wedgePower n M (α + s • β) (m + 1)).val x v =
        ∑ j ∈ Finset.range (m + 1), s ^ j * (formAt (a j).val x v + s * formAt (b j).val x v) := by
      rw [formAt_wedgePower_succ, hw s]
      have h1 : (⇑(formAt (∑ j ∈ Finset.range (m + 1), s ^ j • w j).val x) :
          (Fin (2 * m) → En n) → ℝ) =
          fun u ↦ ∑ j ∈ Finset.range (m + 1), s ^ j * formAt (w j).val x u := by
        funext u; exact hsum _ w x u
      rw [h1, hwsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have h2 : (⇑(formAt (α + s • β).val x) : (Fin 2 → En n) → ℝ) =
          fun u ↦ formAt α.val x u + s * formAt β.val x u := rfl
      rw [h2, wedgeVal_add_right, wedgeVal_smul_right]
      exact congrArg₂ (fun p q ↦ p + s * q) (formAt_wedge (w j) α x v).symm
        (formAt_wedge (w j) β x v).symm
    have e2 : formAt (∑ j ∈ Finset.range (m + 1 + 1), s ^ j • w' j).val x v =
        ∑ j ∈ Finset.range (m + 1 + 1), s ^ j * formAt (w' j).val x v := hsum2 _ w' x v
    refine e1.trans (Eq.trans ?_ e2.symm)
    have e3 : ∀ j, formAt (w' j).val x v = (if j ≤ m then formAt (a j).val x v else 0) +
        if j = 0 then 0 else formAt (b (j - 1)).val x v := fun j ↦ by
      simp only [w']
      rw [formAt_add]
      congr 1
      · split_ifs <;> rfl
      · split_ifs <;> rfl
    simp only [e3, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (m + 1)]
      simp only [Nat.not_succ_le_self, ite_false, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    · rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [ite_true, mul_zero, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [WedgeTheory n M] in
theorem topIntegral_sum {p : ℕ} (h : p = n * 2) {ι : Type*} (t : Finset ι) (f : ι → Forms n M p) :
    topIntegral R A h (∑ j ∈ t, f j) = ∑ j ∈ t, topIntegral R A h (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := topIntegral_smul R A h 0 (0 : Forms n M p)
    simpa using this
  | insert i t hi iht => rw [Finset.sum_insert hi, Finset.sum_insert hi, topIntegral_add, iht]

private theorem mass_deriv (k : ℕ) (h : 2 * k + 2 = n * 2) {α β : Forms n M 2}
    (hα : ∀ x, OneOne (formAt α.val x)) (hβ : ∀ x, OneOne (formAt β.val x)) {s₀ : ℝ} {ψ : M → ℝ}
    (hψ : Smooth n ψ) (hpos : ∀ x, ψ x ≠ 0 → Pos (formAt (α + s₀ • β).val x)) :
    HasDerivAt (fun s : ℝ ↦ topIntegral R A (p := 2 * (k + 1)) h
        (mulForm ψ hψ (wedgePower n M (α + s • β) (k + 1))))
      (n * topIntegral R A h (mulForm ψ hψ (mixedPower k (α + s₀ • β) β))) s₀ := by
  obtain ⟨w, hw⟩ := wedgePower_poly α β (k + 1)
  set S := Finset.range (k + 1 + 1) with hS
  let c : ℕ → ℝ := fun j ↦ topIntegral R A (p := 2 * (k + 1)) h (mulForm ψ hψ (w j))
  have hpow : ∀ j : ℕ, HasDerivAt (fun s : ℝ ↦ s ^ j) (j * s₀ ^ (j - 1)) s₀ := fun j ↦
    hasDerivAt_pow j s₀
  have hevs : ∀ (f : ℕ → ℝ) (x : M) (v : Fin (2 * (k + 1)) → En n),
      formAt (∑ j ∈ S, f j • w j).val x v = ∑ j ∈ S, f j * formAt (w j).val x v := by
    intro f x v
    generalize S = t
    induction t using Finset.induction_on with
    | empty => exact formAt_zero x v
    | insert i t hi iht => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← iht]; rfl
  have hint : ∀ f : ℕ → ℝ,
      topIntegral R A (p := 2 * (k + 1)) h (mulForm ψ hψ (∑ j ∈ S, f j • w j)) =
        ∑ j ∈ S, f j * c j := by
    intro f
    have h1 : topIntegral R A (p := 2 * (k + 1)) h (mulForm ψ hψ (∑ j ∈ S, f j • w j)) =
        topIntegral R A (p := 2 * (k + 1)) h (∑ j ∈ S, f j • mulForm ψ hψ (w j)) := by
      refine topIntegral_eq R A h h _ _ fun x ↦ ?_
      rw [formAt_mulForm, hevs, Finset.mul_sum]
      have h2 : ∀ t : Finset ℕ, formAt (∑ j ∈ t, f j • mulForm ψ hψ (w j)).val x (topFrame h) =
          ∑ j ∈ t, f j * (ψ x * formAt (w j).val x (topFrame h)) := by
        intro t
        induction t using Finset.induction_on with
        | empty => exact formAt_zero x _
        | insert i t hi iht => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← iht]; rfl
      rw [h2]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, topIntegral_sum]
    exact Finset.sum_congr rfl fun j _ ↦ topIntegral_smul R A h _ _
  have hf : (fun s : ℝ ↦ topIntegral R A (p := 2 * (k + 1)) h
      (mulForm ψ hψ (wedgePower n M (α + s • β) (k + 1)))) = fun s ↦ ∑ j ∈ S, s ^ j * c j := by
    funext s; rw [hw s, hint]
  rw [hf]
  have hd : HasDerivAt (fun s : ℝ ↦ ∑ j ∈ S, s ^ j * c j)
      (∑ j ∈ S, (j * s₀ ^ (j - 1)) * c j) s₀ :=
    HasDerivAt.fun_sum fun j _ ↦ (hpow j).mul_const (c j)
  refine hd.congr_deriv ?_
  rw [← hint fun j ↦ j * s₀ ^ (j - 1), ← topIntegral_smul]
  refine topIntegral_eq R A (p := 2 * (k + 1)) (q := 2 * k + 2) h h _ _ fun x ↦ ?_
  rw [formAt_mulForm, formAt_smul, formAt_mulForm, hevs, formAt_mixedPower_topFrame]
  by_cases hx0 : ψ x = 0
  · rw [hx0]; ring
  -- the pointwise derivative
  set X := formAt α.val x with hX
  set Y := formAt β.val x with hY
  have hAs : ∀ s : ℝ, formAt (α + s • β).val x = X + s • Y := fun s ↦ rfl
  have hp0 : Pos (X + s₀ • Y) := hpos x hx0
  have g1 : HasDerivAt (fun s : ℝ ↦ formAt (wedgePower n M (α + s • β) (k + 1)).val x
      (topFrame (p := 2 * (k + 1)) h)) (∑ j ∈ S,
        (j * s₀ ^ (j - 1)) * formAt (w j).val x (topFrame h)) s₀ := by
    have e : (fun s : ℝ ↦ formAt (wedgePower n M (α + s • β) (k + 1)).val x
        (topFrame (p := 2 * (k + 1)) h)) = fun s ↦ ∑ j ∈ S,
          s ^ j * formAt (w j).val x (topFrame h) := by
      funext s; rw [hw s, hevs]
    rw [e]
    exact HasDerivAt.fun_sum fun j _ ↦ (hpow j).mul_const _
  have g2 : HasDerivAt (fun s : ℝ ↦
      formAt (wedgePower n M (α + s • β) (k + 1)).val x (topFrame (p := 2 * (k + 1)) h))
      (orientConst R k h * n * (formDet (X + s₀ • Y) * formTrace (X + s₀ • Y) Y)) s₀ := by
    have hev : (fun s : ℝ ↦
        formAt (wedgePower n M (α + s • β) (k + 1)).val x (topFrame (p := 2 * (k + 1)) h)) =ᶠ[𝓝 s₀]
        fun s ↦ orientConst R k h * n * formDet (X + s • Y) := by
      have hc : ContinuousAt (fun s : ℝ ↦ X + s • Y) s₀ := by fun_prop
      filter_upwards [hc.eventually hp0.eventually_pos] with s hs
      have hs' := hs ((hα x).add ((hβ x).smul s))
      rw [formAt_wedgePower_top, hAs, mixedTop_orientConst R k h hs' hs'.1, formTrace_self hs'];
        ring
    exact ((hasDerivAt_formDet_add_smul hp0 (hβ x)).const_mul _).congr_of_eventuallyEq hev
  have g3 := g1.unique g2
  rw [g3, hAs, mixedTop_orientConst R k h hp0 (hβ x)]
  ring

private theorem mixedTop_mono (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k h)
    {A E B : TwoForm n} (hA : Pos A) (hE : Psd E) (hB : Pos B) : mixedTop k h A B ≤
      mixedTop k h (A + E) B := by
  have hAE : Pos (A + E) := hA.add_psd hE
  rw [mixedTop_orientConst R k h hA hB.1, mixedTop_orientConst R k h hAE hB.1]
  refine mul_le_mul_of_nonneg_left ?_ hor.le
  exact formDet_formTrace_mono hA hE hB.psd

private theorem mixedTop_nonneg (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k h) {A B : TwoForm n} (hA : Pos A) (hB : Psd B) :
    0 ≤ mixedTop k h A B := by
  rw [mixedTop_orientConst R k h hA hB.1]
  exact mul_nonneg hor.le (mul_nonneg hA.formDet_pos.le (formTrace_nonneg hA hB))

private theorem mixedTop_bound (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k h)
    {F E X Q : TwoForm n} (hF : Pos F) (hE : Psd E) (hX : Pos X) {C Δ t : ℝ} (hΔ0 : 0 ≤ Δ)
    (hC0 : 0 ≤ C) (p1 : Psd (C • X + Q)) (p2 : Psd (C • X - Q)) (ht : |t| ≤ Δ) :
    t * mixedTop k h F Q ≤ Δ * C * mixedTop k h (F + E) X := by
  have m1 := mixedTop_nonneg R k h hor hF p1
  have m2 := mixedTop_nonneg R k h hor hF p2
  have m3 := mixedTop_nonneg R k h hor hF hX.psd
  have e2 : C • X - Q = C • X + (-1 : ℝ) • Q := by module
  rw [mixedTop_add, mixedTop_smul] at m1
  rw [e2, mixedTop_add, mixedTop_smul, mixedTop_smul] at m2
  have hmm := mixedTop_mono R k h hor hF hE hX
  have habs : |t * mixedTop k h F Q| ≤ Δ * (C * mixedTop k h F X) := by
    rw [abs_mul]
    exact mul_le_mul ht (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hΔ0
  calc t * mixedTop k h F Q ≤ |t * mixedTop k h F Q| := le_abs_self _
    _ ≤ _ := habs
    _ = Δ * C * mixedTop k h F X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmm (by positivity)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem ddcAt_eq_zero {ψ : M → ℝ} {x : M} (hx : x ∉ tsupport ψ) :
    ddcAt (n := n) ψ x = 0 := by
  have h2 : inChart n ψ x =ᶠ[𝓝 (realChart n x x)] fun _ ↦ (0 : ℝ) := by
    have hc : ContinuousAt (realChart n x).symm (realChart n x x) :=
      continuousAt_extChartAt_symm'' (mem_extChartAt_target x)
    have h3 : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hc.eventually (by rw [extChartAt_to_inv]; exact h3)
  rw [ddcAt, ddcEuclid_congr h2, ddcEuclid_const]

theorem mass_compare (k : ℕ) (h : 2 * k + 2 = n * 2) (hor : 0 < orientConst R k h)
    {α E χ : Forms n M 2} (hαc : d ℝ (En n) M 2 α = 0) (hEc : d ℝ (En n) M 2 E = 0)
    (hχc : d ℝ (En n) M 2 χ = 0) (hα : ∀ x, OneOne (formAt α.val x))
    (hE : ∀ x, Psd (formAt E.val x)) (hχ : ∀ x, Pos (formAt χ.val x)) {u : M → ℝ} (hu : Smooth n u)
    {ψ : M → ℝ} (hψ : Smooth n ψ)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ tsupport ψ, Pos (formAt α.val x + s • ddcAt (n := n) u x))
    (hglob : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      Pos (formAt α.val x + s • ddcAt (n := n) u x + formAt E.val x)) {Δ C : ℝ} (hΔ0 : 0 ≤ Δ)
    (hC0 : 0 ≤ C) (hΔ : ∀ x ∈ tsupport ψ, |u x| ≤ Δ)
    (hC : ∀ x, Psd (C • formAt χ.val x + ddcAt (n := n) ψ x) ∧
      Psd (C • formAt χ.val x - ddcAt (n := n) ψ x)) :
    topIntegral R A (p := 2 * (k + 1)) h (mulForm ψ hψ (wedgePower n M (α + ddcForm u hu) (k + 1)))
      ≤ topIntegral R A (p := 2 * (k + 1)) h (mulForm ψ hψ (wedgePower n M α (k + 1))) +
        n * (Δ * C) * topIntegral R A h (mixedPower k (α + E) χ) := by
  set β := ddcForm u hu with hβd
  have hβ : ∀ x, OneOne (formAt β.val x) :=
    fun x ↦ by rw [hβd, formAt_ddcForm]; exact ddcAt_oneOne hu x
  have hev : ∀ (s : ℝ) x, formAt (α + s • β).val x = formAt α.val x + s • ddcAt (n := n) u x :=
    fun s x ↦ by
    rw [← formAt_ddcForm hu]; rfl
  have hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ tsupport ψ, Pos (formAt (α + s • β).val x) :=
    fun s hs x hx ↦ by
    rw [hev]; exact hpos s hs x hx
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Pos (formAt (α + E + s • β).val x) := fun s hs x ↦ by
    have e : formAt (α + E + s • β).val x =
        formAt α.val x + s • ddcAt (n := n) u x + formAt E.val x := by
      have e1 : formAt (α + E + s • β).val x =
        formAt α.val x + formAt E.val x + s • formAt β.val x := rfl
      rw [e1, hβd, formAt_ddcForm]; abel
    rw [e]; exact hglob s hs x
  let f : ℝ → ℝ := fun s ↦ topIntegral R A (p := 2 * (k + 1)) h
    (mulForm ψ hψ (wedgePower n M (α + s • β) (k + 1)))
  let f' : ℝ → ℝ := fun s ↦ n * topIntegral R A h (mulForm ψ hψ (mixedPower k (α + s • β) β))
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s hs ↦
    mass_deriv R A k h hα hβ hψ fun x hx ↦ hp s hs x (subset_tsupport _ hx)
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt)
    fun s hs ↦ hder s ⟨hs.1.le, hs.2.le⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have h1 : f 1 = f 0 + f' s := by rw [hslope]; ring
  have e0 : f 0 = topIntegral R A (p := 2 * (k + 1)) h
    (mulForm ψ hψ (wedgePower n M α (k + 1))) := by
    simp only [f, zero_smul, add_zero]
  have e1 : f 1 = topIntegral R A (p := 2 * (k + 1)) h
      (mulForm ψ hψ (wedgePower n M (α + β) (k + 1))) := by simp only [f, one_smul]
  rw [← e1, ← e0, h1]
  have hαs : d ℝ (En n) M 2 (α + s • β) = 0 := by
    rw [map_add, map_smul, hαc, hβd, d_ddcForm hu, smul_zero, add_zero]
  have hαEc : d ℝ (En n) M 2 (α + E) = 0 := by rw [map_add, hαc, hEc, add_zero]
  have hαs1 : ∀ x, OneOne (formAt (α + s • β).val x) := fun x ↦ (hα x).add ((hβ x).smul s)
  have hparts := topIntegral_parts R A hαs hαs1 hψ hu h
  have hcoh : topIntegral R A h (mixedPower k (α + E + s • β) χ) =
    topIntegral R A h (mixedPower k (α + E) χ) := by
    have e : α + E + s • β = α + E + d ℝ (En n) M 1 (s • dcForm u hu) := by rw [map_smul]; rfl
    rw [e]; exact topIntegral_mixedPower_add_exact R A hαEc hχc _ h
  have hbound : topIntegral R A h (mulForm u hu (mixedPower k (α + s • β) (ddcForm ψ hψ))) ≤
      topIntegral R A h ((Δ * C) • mixedPower k (α + E + s • β) χ) := by
    refine topIntegral_mono R A h h _ _ fun x ↦ ?_
    rw [formAt_mulForm, formAt_smul, formAt_mixedPower_topFrame, formAt_mixedPower_topFrame,
      formAt_ddcForm]
    have m0 := mixedTop_nonneg R k h hor (hg s hs' x) (hχ x).psd
    by_cases hx : x ∈ tsupport ψ
    · have e3 : formAt (α + E + s • β).val x = formAt (α + s • β).val x + formAt E.val x := by
        have e4 : formAt (α + E + s • β).val x =
          formAt α.val x + formAt E.val x + s • formAt β.val x := rfl
        have e5 : formAt (α + s • β).val x = formAt α.val x + s • formAt β.val x := rfl
        rw [e4, e5]; abel
      rw [e3]
      exact mixedTop_bound R k h hor (hp s hs' x hx) (hE x) (hχ x) hΔ0 hC0 (hC x).1 (hC x).2
        (hΔ x hx)
    · have e3 : mixedTop k h (formAt (α + s • β).val x) (0 : TwoForm n) = 0 := by
        simpa using mixedTop_smul k h (formAt (α + s • β).val x) 0 0
      rw [ddcAt_eq_zero hx, e3, mul_zero]
      positivity
  rw [topIntegral_smul, hcoh] at hbound
  simp only [f']
  have hparts' : topIntegral R A h (mulForm ψ hψ (mixedPower k (α + s • β) β)) =
      topIntegral R A h (mulForm u hu (mixedPower k (α + s • β) (ddcForm ψ hψ))) := hparts
  rw [hparts']
  have h5 := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) n)
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

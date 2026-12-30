/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.SmallDegrees

/-!
# Van der Waerden's conjecture: polynomials from one field, with the discriminant

A non-rational algebraic integer of a primitive field of discriminant `D` has a conjugate of size
at least `|D| ^ (1 / (n (n - 1))) / 2`, and the resulting saving in the count of polynomials with a
given root field.

The per-field saving exponent `1 / (n (n - 1))` is due to R. J. Lemke Oliver and F. Thorne, as
cited in Bhargava; it is used here in degree 4.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf

section FourFive

open scoped NNReal IntermediateField
/-- The discriminant of a number field has absolute value at least `1`. -/
lemma one_le_abs_discr (E : NF) : (1 : ℝ) ≤ (|NumberField.discr E.val| : ℝ) := by
  have h := NumberField.discr_ne_zero E.val
  have : (1 : ℤ) ≤ |NumberField.discr E.val| := Int.one_le_abs h
  exact_mod_cast this

private lemma sum_card_Ioi_mul_two (m : ℕ) :
    (∑ i : Fin m, (Finset.Ioi i).card) * 2 = m * (m - 1) := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ m - 1 - i) m]
  have h := Finset.sum_range_reflect (fun i ↦ i) m
  rw [h]
  exact Finset.sum_range_id_mul_two m

/-- The absolute field discriminant is at most the absolute discriminant of a power basis with
integral generator. -/
private lemma abs_discr_le_powerBasis {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F)
    (hint : IsIntegral ℤ pb.gen) :
    |(NumberField.discr F : ℚ)| ≤ |Algebra.discr ℚ pb.basis| := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  have hcard : Fintype.card ι = pb.dim := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, pb.finrank]
  let e : ι ≃ Fin pb.dim := Fintype.equivFinOfCardEq hcard
  let v : ι → F := pb.basis ∘ e
  have hv : Algebra.discr ℚ v = Algebra.discr ℚ pb.basis := by
    have := Algebra.discr_reindex ℚ pb.basis e.symm
    simpa [v] using this
  have hvi : ∀ i, IsIntegral ℤ (v i) := fun i ↦ by
    simp only [v, Function.comp_apply, PowerBasis.coe_basis]
    exact hint.pow _
  let w : ι → 𝓞 F := fun i ↦ ⟨v i, hvi i⟩
  let P : Matrix ι ι ℤ := fun i j ↦ (NumberField.RingOfIntegers.basis F).repr (w i) j
  have hvP : v = Matrix.mulVec ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ F))
      ⇑(NumberField.integralBasis F) := by
    funext i
    have h := congrArg (algebraMap (𝓞 F) F)
      ((NumberField.RingOfIntegers.basis F).sum_repr (w i))
    rw [map_sum] at h
    change algebraMap (𝓞 F) F (w i) = _
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, NumberField.integralBasis_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [P, zsmul_eq_mul]
  have hdet : (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hne : Algebra.discr ℚ pb.basis ≠ 0 := Algebra.discr_not_zero_of_basis ℚ pb.basis
  have key : Algebra.discr ℚ pb.basis = (P.det : ℚ) ^ 2 * (NumberField.discr F : ℚ) := by
    rw [← hv, hvP, Algebra.discr_of_matrix_mulVec, hdet, NumberField.coe_discr]
  have hP : P.det ≠ 0 := by
    intro h0; apply hne; rw [key, h0]; simp
  have h1 : (1 : ℚ) ≤ (P.det : ℚ) ^ 2 := by
    have h2 : (1 : ℤ) ≤ P.det ^ 2 := by
      have := Int.one_le_abs hP
      nlinarith [abs_nonneg P.det, sq_abs P.det]
    exact_mod_cast h2
  rw [key, abs_mul, abs_of_nonneg (sq_nonneg ((P.det : ℤ) : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) h1

/-- An algebraic integer generating a number field of degree `n ≥ 2` and discriminant `D` has a
conjugate of size at least `|D| ^ (1 / (n (n - 1))) / 2`. -/
private theorem house_lower_aux {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ F = n) {x : F} (hx : IsIntegral ℤ x) (hgen' : ℚ⟮x⟯ = ⊤) :
    ∃ σ : F →ₐ[ℚ] ℂ, (|NumberField.discr F| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2 ≤
      ‖σ x‖ := by
  classical
  have hxi : IsIntegral ℚ x := hx.tower_top
  have hgen : Algebra.adjoin ℚ ({x} : Set F) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hxi.isAlgebraic hgen'
  let pb := PowerBasis.ofAdjoinEqTop hxi hgen
  have hdim : pb.dim = n := by rw [← pb.finrank, hd]
  have hne : (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by
      rw [AlgHom.card]; exact Module.finrank_pos))
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun τ : F →ₐ[ℚ] ℂ ↦ ‖τ x‖) hne
  refine ⟨σ, ?_⟩
  have hc : Fintype.card (Fin pb.dim) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e := Fintype.equivOfCardEq hc
  have hprod := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  set h := ‖σ x‖ with hh
  have h0 : 0 ≤ h := norm_nonneg _
  have hdiff : ∀ i j : Fin pb.dim, ‖e j pb.gen - e i pb.gen‖ ≤ 2 * h := by
    intro i j
    change ‖e j x - e i x‖ ≤ 2 * h
    calc ‖e j x - e i x‖ ≤ ‖e j x‖ + ‖e i x‖ := norm_sub_le _ _
      _ ≤ h + h := add_le_add (hσ _ (Finset.mem_univ _)) (hσ _ (Finset.mem_univ _))
      _ = 2 * h := by ring
  have hnorm : ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ =
      |((Algebra.discr ℚ pb.basis : ℚ) : ℝ)| := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  have hbound : |((Algebra.discr ℚ pb.basis : ℚ) : ℝ)| ≤ (2 * h) ^ (n * (n - 1)) := by
    rw [← hnorm, hprod, norm_prod]
    calc ∏ i, ‖∏ j ∈ Finset.Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
        ≤ ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (2 * h) ^ 2 := by
          apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          intro i _
          rw [norm_prod]
          apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          intro j _
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hdiff i j) 2
      _ = (2 * h) ^ (n * (n - 1)) := by
          simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← pow_mul]
          congr 1
          rw [← hdim, ← Finset.mul_sum]
          linarith [sum_card_Ioi_mul_two pb.dim]
  have hD : (|NumberField.discr F| : ℝ) ≤ (2 * h) ^ (n * (n - 1)) := by
    have h1 := abs_discr_le_powerBasis pb (show IsIntegral ℤ pb.gen from hx)
    have h2 : ((|(NumberField.discr F : ℚ)| : ℚ) : ℝ) ≤ ((|Algebra.discr ℚ pb.basis| : ℚ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2.trans hbound
  have hm : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hcast : ((n : ℝ) * ((n : ℝ) - 1)) = ((n * (n - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast, one_div]
  have h3 : (|NumberField.discr F| : ℝ) ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹) ≤ 2 * h := by
    calc (|NumberField.discr F| : ℝ) ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹)
        ≤ ((2 * h) ^ (n * (n - 1))) ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hD (by positivity)
      _ = 2 * h := Real.pow_rpow_inv_natCast (by positivity) hm.ne'
  linarith

/-- A non-rational algebraic integer of a primitive field has a conjugate of size at least
`|D| ^ (1 / (n (n - 1))) / 2`. -/
private theorem house_lower {E : NF} {n : ℕ} (hn : 2 ≤ n) (hd : Module.finrank ℚ E.val = n)
    (hprim : primitiveField E.val) {x : E.val} (hx : IsIntegral ℤ x)
    (hq : x ∉ Set.range (algebraMap ℚ E.val)) :
    ∃ σ : E.val →ₐ[ℚ] ℂ, (|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2 ≤
      ‖σ x‖ := by
  have hbot : x ∉ (⊥ : IntermediateField ℚ E.val) := fun h ↦ hq (IntermediateField.mem_bot.mp h)
  exact house_lower_aux hn hd hx (hprim x hbot)

/-- Integral generators of a primitive field with bounded `vol`, counted with the saving
`μ` coming from `house_lower`. -/
private theorem pack_disc {E : NF} {n : ℕ} (hn : 2 ≤ n) (hd : Module.finrank ℚ E.val = n)
    (hprim : primitiveField E.val) {T : ℝ} {k : ℕ} (hT : 1 ≤ T) (hTk : T ≤ 2 ^ k)
    (S : Set E.val) (hS : ∀ x ∈ S, IsIntegral ℤ x ∧ x ∉ Set.range (algebraMap ℚ E.val) ∧
      vol x ≤ T) :
    S.Finite ∧ (S.ncard : ℝ) ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * T) /
      max 1 ((|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2) := by
  classical
  set μ : ℝ := (|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2 with hμdef
  obtain ⟨hf, hc⟩ := shell_pack hT (by norm_num : (1 : ℝ) ≤ 2) hTk S
    (fun x hx ↦ ⟨(hS x hx).1, (hS x hx).2.2⟩)
  refine ⟨hf, ?_⟩
  have h100 : (30 : ℝ) * 4 ^ n ≤ 100 ^ n := by
    have h1 : (100 : ℝ) ^ n = 25 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
    have h2 : (25 : ℝ) ^ 2 ≤ 25 ^ n := pow_le_pow_right₀ (by norm_num) hn
    rw [h1]
    have h3 : (0 : ℝ) ≤ 4 ^ n := by positivity
    nlinarith
  rcases le_or_gt μ 1 with hμ | hμ
  · rw [max_eq_left hμ, div_one]
    rw [hd] at hc
    refine hc.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h4 : (2 * 2 : ℝ) ^ n = 4 ^ n := by norm_num
    rw [h4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h100 (by linarith)
  rw [max_eq_right hμ.le]
  have hμ0 : 0 < μ := by linarith
  have hcardE : Fintype.card (E.val →ₐ[ℚ] ℂ) = n := by rw [AlgHom.card, hd]
  -- dyadic bins of each conjugate, as in `shell_pack` with `B = 2`
  have hex : ∀ u : ℝ, 1 ≤ u → u ≤ 2 ^ k →
      ∃ i : Fin (k + 1), (2 : ℝ) ^ i.val ≤ u ∧ u ≤ 2 ^ (i.val + 1) :=
    fun _ hl hh ↦ shells (by norm_num) hl hh
  let bucket (u : ℝ) : Fin (k + 1) :=
    if h : 1 ≤ u ∧ u ≤ 2 ^ k then Classical.choose (hex u h.1 h.2) else 0
  let bins (x : E.val) (σ : E.val →ₐ[ℚ] ℂ) : Fin (k + 1) := bucket (max 1 ‖σ x‖)
  have hbnd : ∀ x ∈ S, ∀ σ : E.val →ₐ[ℚ] ℂ, (2 : ℝ) ^ (bins x σ).val ≤ max 1 ‖σ x‖ ∧
      max 1 ‖σ x‖ ≤ 2 ^ ((bins x σ).val + 1) := by
    intro x hx σ
    have h : 1 ≤ max 1 ‖σ x‖ ∧ max 1 ‖σ x‖ ≤ 2 ^ k :=
      ⟨le_max_left _ _, (vol_bound (hS x hx).2.2 σ).trans hTk⟩
    simp only [bins, bucket]
    rw [dite_eq_left h]
    exact Classical.choose_spec (hex _ h.1 h.2)
  -- pitches, and an embedding of least pitch in each bin
  let P (b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1)) (σ : E.val →ₐ[ℚ] ℂ) : ℝ := pitch 2 (b σ).val
  have hP4 : ∀ b σ, 4 ≤ P b σ := by
    intro b σ
    simp only [P, pitch]
    have : (1 : ℝ) ≤ 2 ^ (b σ).val := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
  have hne : (Finset.univ : Finset (E.val →ₐ[ℚ] ℂ)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by rw [hcardE]; omega))
  have hτex : ∀ b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1), ∃ τ, ∀ σ, P b τ ≤ P b σ := by
    intro b
    obtain ⟨τ, -, hτ⟩ := Finset.exists_min_image Finset.univ (P b) hne
    exact ⟨τ, fun σ ↦ hτ σ (Finset.mem_univ _)⟩
  choose τ hτ using hτex
  -- cell widths: fine at the embedding of least pitch, coarse elsewhere
  let w (b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1)) (σ : E.val →ₐ[ℚ] ℂ) : ℝ :=
    if σ = τ b then 1 / 2 else μ / 2
  have hw0 : ∀ b σ, 0 < w b σ := by
    intro b σ; simp only [w]; split_ifs <;> positivity
  have hwμ : ∀ b σ, w b σ ≤ μ / 2 := by
    intro b σ; simp only [w]; split_ifs <;> linarith
  let ri (y : ℂ) : ℝ := y.re + y.im
  let slot (b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1)) (x : E.val) (σ : E.val →ₐ[ℚ] ℂ) : ℤ :=
    ⌊ri (σ x) / w b σ⌋
  -- two elements with the same slots are equal
  have hinj : ∀ b, ∀ x ∈ S, ∀ y ∈ S, slot b x = slot b y → x = y := by
    intro b x hx y hy he
    by_contra hxy
    have hclose : ∀ σ : E.val →ₐ[ℚ] ℂ, |ri (σ x) - ri (σ y)| < w b σ := by
      intro σ
      have h := congrFun he σ
      simp only [slot] at h
      have h1 := Int.floor_le (ri (σ x) / w b σ)
      have h2 := Int.lt_floor_add_one (ri (σ x) / w b σ)
      have h3 := Int.floor_le (ri (σ y) / w b σ)
      have h4 := Int.lt_floor_add_one (ri (σ y) / w b σ)
      rw [h] at h1 h2
      have hw := hw0 b σ
      rw [abs_lt]
      constructor
      · have h5 : -1 < ri (σ x) / w b σ - ri (σ y) / w b σ := by linarith
        rw [← sub_div, lt_div_iff₀ hw] at h5
        linarith
      · have h5 : ri (σ x) / w b σ - ri (σ y) / w b σ < 1 := by linarith
        rw [← sub_div, div_lt_iff₀ hw] at h5
        linarith
    have hsmall : ∀ σ : E.val →ₐ[ℚ] ℂ, ‖σ x - σ y‖ < μ := by
      intro σ
      have h1 := hclose σ
      have h2 := hclose (embConj σ)
      simp only [ri, embConj_apply, Complex.conj_re, Complex.conj_im] at h1 h2
      have hn' : ‖σ x - σ y‖ ≤ |(σ x - σ y).re| + |(σ x - σ y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      rw [Complex.sub_re, Complex.sub_im] at hn'
      have hw1 := hwμ b σ
      have hw2 := hwμ b (embConj σ)
      rw [abs_lt] at h1 h2
      have h3 : |(σ x).re - (σ y).re| + |(σ x).im - (σ y).im| < μ := by
        rcases abs_cases ((σ x).re - (σ y).re) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        rcases abs_cases ((σ x).im - (σ y).im) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
        · rw [ha, hb]; linarith [h1.1, h1.2, h2.1, h2.2]
      linarith
    by_cases hq : x - y ∈ Set.range (algebraMap ℚ E.val)
    · obtain ⟨q, hq⟩ := hq
      have hτc := hclose (τ b)
      have hwτ : w b (τ b) = 1 / 2 := by simp [w]
      rw [hwτ] at hτc
      have hd' : (τ b) x - (τ b) y = (q : ℂ) := by
        rw [← map_sub, ← hq, AlgHom.commutes, eq_ratCast]
      have hre : ri ((τ b) x) - ri ((τ b) y) = q := by
        simp only [ri]
        have h1 := congrArg Complex.re hd'
        have h2 := congrArg Complex.im hd'
        simp only [Complex.sub_re, Complex.sub_im, Complex.ratCast_re,
          Complex.ratCast_im] at h1 h2
        linarith
      rw [hre] at hτc
      have hint : IsIntegral ℤ (x - y) := (hS x hx).1.sub (hS y hy).1
      rw [← hq] at hint
      let f : ℚ →ₐ[ℤ] E.val := IsScalarTower.toAlgHom ℤ ℚ E.val
      have hqi : IsIntegral ℤ q := (isIntegral_algHom_iff f f.injective).mp hint
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqi
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hxy
        have h0 : x - y = 0 := by rw [← hq, ← ha]; simp
        exact sub_eq_zero.mp h0
      have hqa : (q : ℝ) = (a : ℝ) := by rw [← ha]; simp
      have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by
        rw [hqa]; exact_mod_cast Int.one_le_abs ha0
      linarith
    · obtain ⟨σ, hσ⟩ := house_lower hn hd hprim ((hS x hx).1.sub (hS y hy).1) hq
      rw [map_sub] at hσ
      linarith [hsmall σ]
  -- the count in one bin
  have hbin : ∀ b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1),
      ((S ∩ {x | bins x = b}).ncard : ℝ) ≤ 24 ^ n * T / μ := by
    intro b
    rcases (S ∩ {x | bins x = b}).eq_empty_or_nonempty with he | ⟨x₀, hx₀S, hx₀b⟩
    · rw [he, Set.ncard_empty, Nat.cast_zero]; positivity
    have hx₀b' : bins x₀ = b := hx₀b
    have hprod : ∏ σ, P b σ ≤ 4 ^ n * T := by
      calc ∏ σ, P b σ ≤ ∏ σ : E.val →ₐ[ℚ] ℂ, 4 * max 1 ‖σ x₀‖ := by
            apply Finset.prod_le_prod₀ (fun σ _ ↦ by linarith [hP4 b σ])
            intro σ _
            have h := (hbnd x₀ hx₀S σ).1
            rw [hx₀b'] at h
            simp only [P, pitch]
            rw [pow_succ]; nlinarith
        _ = 4 ^ n * vol x₀ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardE]; rfl
        _ ≤ 4 ^ n * T := mul_le_mul_of_nonneg_left (hS x₀ hx₀S).2.2 (by positivity)
    have hbig : ∃ σ₁, σ₁ ≠ τ b ∧ 2 * μ ≤ P b σ₁ := by
      obtain ⟨σ₀, hσ₀⟩ := house_lower hn hd hprim (hS x₀ hx₀S).1 (hS x₀ hx₀S).2.1
      have h0 : 2 * μ ≤ P b σ₀ := by
        have h := (hbnd x₀ hx₀S σ₀).2
        rw [hx₀b'] at h
        simp only [P, pitch]
        have := le_max_right 1 ‖σ₀ x₀‖
        linarith
      by_cases h : σ₀ = τ b
      · obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : E.val →ₐ[ℚ] ℂ, σ₁ ≠ τ b := by
          by_contra hall
          push Not at hall
          have : Fintype.card (E.val →ₐ[ℚ] ℂ) ≤ 1 :=
            Fintype.card_le_one_iff.mpr (fun a c ↦ (hall a).trans (hall c).symm)
          omega
        refine ⟨σ₁, hσ₁, ?_⟩
        rw [h] at h0
        exact h0.trans (hτ b σ₁)
      · exact ⟨σ₀, h, h0⟩
    obtain ⟨σ₁, hσ₁τ, hσ₁⟩ := hbig
    let Mx (σ : E.val →ₐ[ℚ] ℂ) : ℕ := ⌊P b σ / w b σ⌋₊ + 1
    let A := Fintype.piFinset fun σ ↦ Finset.Icc (-(Mx σ : ℤ)) (Mx σ)
    have hmem : ∀ x ∈ S ∩ {x | bins x = b}, slot b x ∈ (A : Set _) := by
      rintro x ⟨hxS, hxb⟩
      have hxb' : bins x = b := hxb
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro σ
      have hw := hw0 b σ
      have hr : |ri (σ x)| ≤ P b σ := by
        have h := (hbnd x hxS σ).2
        rw [hxb'] at h
        have h1 : |(σ x).re + (σ x).im| ≤ 2 * ‖σ x‖ := by
          have := Complex.abs_re_le_norm (σ x)
          have := Complex.abs_im_le_norm (σ x)
          calc |(σ x).re + (σ x).im| ≤ |(σ x).re| + |(σ x).im| := abs_add_le _ _
            _ ≤ 2 * ‖σ x‖ := by linarith
        simp only [ri, P, pitch]
        have := le_max_right 1 ‖σ x‖
        linarith
      have hM : P b σ / w b σ < (Mx σ : ℝ) := by
        simp only [Mx]; push_cast; exact Nat.lt_floor_add_one _
      have hdiv : |ri (σ x) / w b σ| ≤ P b σ / w b σ := by
        rw [abs_div, abs_of_pos hw]; exact div_le_div_of_nonneg_right hr hw.le
      rw [Finset.mem_Icc]
      simp only [slot]
      rw [abs_le] at hdiv
      constructor
      · rw [Int.le_floor]; push_cast; linarith
      · have := Int.floor_le (ri (σ x) / w b σ)
        have h' : (⌊ri (σ x) / w b σ⌋ : ℝ) < Mx σ := by linarith
        exact_mod_cast h'.le
    have hcardA : (S ∩ {x | bins x = b}).ncard ≤ A.card := by
      have h := Set.ncard_le_ncard_of_injOn (slot b) hmem
        (fun x hx y hy he ↦ hinj b x hx.1 y hy.1 he) A.finite_toSet
      rwa [Set.ncard_coe_finset] at h
    have hA : (A.card : ℝ) = ∏ σ, (2 * (Mx σ : ℝ) + 1) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [Int.card_Icc]
      have : (Mx σ : ℤ) + 1 - -(Mx σ : ℤ) = ((2 * Mx σ + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]; push_cast; ring
    let g (σ : E.val →ₐ[ℚ] ℂ) : ℝ := 6 * P b σ * (if σ = σ₁ then μ⁻¹ else 1)
    have hfac : ∀ σ, 2 * (Mx σ : ℝ) + 1 ≤ g σ := by
      intro σ
      have hw := hw0 b σ
      have hfl : (⌊P b σ / w b σ⌋₊ : ℝ) ≤ P b σ / w b σ :=
        Nat.floor_le (div_nonneg (by linarith [hP4 b σ]) hw.le)
      have hMx : 2 * (Mx σ : ℝ) + 1 ≤ 2 * (P b σ / w b σ) + 3 := by
        simp only [Mx]; push_cast; linarith
      have hP := hP4 b σ
      simp only [g]
      by_cases h1 : σ = σ₁
      · subst h1
        rw [ite_eq_left rfl]
        have hwv : w b σ = μ / 2 := by simp [w, hσ₁τ]
        rw [hwv] at hMx
        have e1 : 2 * (P b σ / (μ / 2)) + 3 = 4 * (P b σ / μ) + 3 := by field_simp; ring
        have e2 : 6 * P b σ * μ⁻¹ = 6 * (P b σ / μ) := by field_simp
        have h3 : 2 ≤ P b σ / μ := by rw [le_div_iff₀ hμ0]; linarith
        rw [e2]; linarith
      · rw [ite_eq_right h1, mul_one]
        by_cases h2 : σ = τ b
        · have hwv : w b σ = 1 / 2 := by simp [w, h2]
          rw [hwv] at hMx
          have e1 : 2 * (P b σ / (1 / 2)) + 3 = 4 * P b σ + 3 := by field_simp; ring
          linarith
        · have hwv : w b σ = μ / 2 := by simp [w, h2]
          rw [hwv] at hMx
          have h3 : P b σ / μ ≤ P b σ := div_le_self (by linarith) hμ.le
          have e1 : 2 * (P b σ / (μ / 2)) + 3 = 4 * (P b σ / μ) + 3 := by field_simp; ring
          linarith
    have hg : ∏ σ, g σ = 6 ^ n * (∏ σ, P b σ) / μ := by
      simp only [g]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        hcardE, Finset.prod_ite_eq' Finset.univ σ₁ (fun _ ↦ μ⁻¹)]
      simp only [Finset.mem_univ, ite_true]
      ring
    calc ((S ∩ {x | bins x = b}).ncard : ℝ) ≤ A.card := by exact_mod_cast hcardA
      _ = ∏ σ, (2 * (Mx σ : ℝ) + 1) := hA
      _ ≤ ∏ σ, g σ := Finset.prod_le_prod₀ (fun σ _ ↦ by positivity) (fun σ _ ↦ hfac σ)
      _ = 6 ^ n * (∏ σ, P b σ) / μ := hg
      _ ≤ 6 ^ n * (4 ^ n * T) / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 24 ^ n * T / μ := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  -- sum over the bins
  have hcover : S ⊆ ⋃ b ∈ (Finset.univ : Finset ((E.val →ₐ[ℚ] ℂ) → Fin (k + 1))),
      S ∩ {x | bins x = b} := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨bins x, Finset.mem_univ _, hx, rfl⟩
  have hS1 : S.ncard ≤ (⋃ b ∈ (Finset.univ : Finset ((E.val →ₐ[ℚ] ℂ) → Fin (k + 1))),
      S ∩ {x | bins x = b}).ncard :=
    Set.ncard_le_ncard hcover (hf.subset (Set.iUnion₂_subset fun b _ ↦ Set.inter_subset_left))
  have hsum := Finset.set_ncard_biUnion_le
    (Finset.univ : Finset ((E.val →ₐ[ℚ] ℂ) → Fin (k + 1))) (fun b ↦ S ∩ {x | bins x = b})
  have hcardB : ((Finset.univ : Finset ((E.val →ₐ[ℚ] ℂ) → Fin (k + 1))).card : ℝ) =
      ((k : ℝ) + 1) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardE]; push_cast; ring
  calc (S.ncard : ℝ) ≤ ∑ b ∈ (Finset.univ : Finset ((E.val →ₐ[ℚ] ℂ) → Fin (k + 1))),
        ((S ∩ {x | bins x = b}).ncard : ℝ) := by exact_mod_cast hS1.trans hsum
    _ ≤ ∑ _b ∈ (Finset.univ : Finset ((E.val →ₐ[ℚ] ℂ) → Fin (k + 1))), 24 ^ n * T / μ :=
        Finset.sum_le_sum fun b _ ↦ hbin b
    _ = ((k : ℝ) + 1) ^ n * (24 ^ n * T / μ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardB]
    _ ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * T) / μ := by
        have h24 : 24 ^ n * T / μ ≤ 100 ^ n * T / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
        calc ((k : ℝ) + 1) ^ n * (24 ^ n * T / μ) ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * T / μ) :=
              mul_le_mul_of_nonneg_left h24 (by positivity)
          _ = ((k : ℝ) + 1) ^ n * (100 ^ n * T) / μ := by ring

private lemma not_rat_of_gen {E : NF} {n : ℕ} (hn : 2 ≤ n) (hd : Module.finrank ℚ E.val = n)
    {x : E.val}
    (hg : Algebra.adjoin ℚ ({x} : Set E.val) = ⊤) : x ∉ Set.range (algebraMap ℚ E.val) := by
  rintro ⟨q, rfl⟩
  have h1 : Algebra.adjoin ℚ ({algebraMap ℚ E.val q} : Set E.val) = ⊥ :=
    le_bot_iff.mp (Algebra.adjoin_le (by
      rw [Set.singleton_subset_iff]; exact Subalgebra.algebraMap_mem _ q))
  have h2 : (⊥ : Subalgebra ℚ E.val) = ⊤ := h1.symm.trans hg
  have := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp h2
  omega

private lemma fromField_card_pack {E : NF} {n H : ℕ} (hn : 3 ≤ n) (hd : Module.finrank ℚ E.val = n)
    (hprim : primitiveField E.val) (hH : 1 ≤ H) {k : ℕ} (hk : (n + 1 : ℝ) * H ≤ 2 ^ k) :
    ((fromField E.val n H).ncard : ℝ) ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * ((n + 1 : ℝ) * H)) /
      max 1 ((|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2) := by
  classical
  let S := {x : E.val | IsIntegral ℤ x ∧ x ∉ Set.range (algebraMap ℚ E.val) ∧
    vol x ≤ (n + 1 : ℝ) * H}
  have ht : (1 : ℝ) ≤ (n + 1 : ℝ) * H :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hH)
  obtain ⟨hf, hc⟩ := pack_disc (by omega) hd hprim ht hk S (fun _ h ↦ h)
  have hex : ∀ y : fromField E.val n H, ∃ x : E.val, (aeval x) (qpoly y.val) = 0 ∧
      Algebra.adjoin ℚ ({x} : Set E.val) = ⊤ := fun y ↦ y.property.2
  choose u hu hg using hex
  have hmem (y : fromField E.val n H) : u y ∈ S := by
    obtain ⟨hp, _⟩ := y.property
    refine ⟨⟨y.val, hp.1.1, ?_⟩, not_rat_of_gen (by omega) hd (hg y),
      (vol_eq hp (hu y) (hg y) hd).trans_le (box_M hH hp.1)⟩
    have h := hu y
    rw [qpoly, aeval_map_algebraMap, aeval_def] at h
    exact h
  let code : fromField E.val n H → S := fun y ↦ ⟨u y, hmem y⟩
  have hinj : Injective code := by
    intro x y he
    have hxy : u x = u y := congrArg Subtype.val he
    apply Subtype.ext
    apply Polynomial.map_injective (Int.castRingHom ℂ) (Int.castRingHom ℂ).injective_int
    rw [conjugates_eq x.property.1 (hu x) (hg x) hd,
      conjugates_eq y.property.1 (hu y) (hg y) hd, hxy]
  have : Finite S := hf
  exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective code hinj)).trans hc

/-- For `n ≥ 3` and `H ≥ 2`, the discriminant saving for exceptional polynomials from a primitive
degree-`n` field. -/
theorem fromField_card_disc (n : ℕ) (hn : 3 ≤ n) : ∃ C : ℝ, ∀ H : ℕ, 2 ≤ H → ∀ E : NF,
    primitiveField E.val → Module.finrank ℚ E.val = n →
    ((fromField E.val n H).ncard : ℝ) ≤ C * Real.log H ^ n * H /
      (|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) := by
  set c : ℝ := (Real.log ((n : ℝ) + 1) / Real.log 2 + 3) / Real.log 2
  refine ⟨c ^ n * 100 ^ n * ((n : ℝ) + 1) * 2, fun H hH E hprim hd ↦ ?_⟩
  have hH1 : 1 ≤ H := by omega
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlH : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hHr
  set m : ℕ := (n + 1) * H
  have hm0 : m ≠ 0 := by positivity
  set k : ℕ := Nat.log 2 m + 1
  have hk : (n + 1 : ℝ) * H ≤ 2 ^ k := by
    have := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
    have h' : ((m : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [m] at h'; linarith
  have hkl : (k : ℝ) + 1 ≤ c * Real.log H := by
    have h1 : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm0
    have h2 : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
      have := Real.log_le_log (by positivity) h1
      rwa [Nat.cast_pow, Real.log_pow] at this
    have h3 : Real.log m = Real.log ((n : ℝ) + 1) + Real.log H := by
      simp only [m]; push_cast; rw [Real.log_mul (by positivity) (by positivity)]
    have h4 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 * Real.log H := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlH (Real.log_nonneg (by linarith))
    have hk' : (k : ℝ) + 1 = Nat.log 2 m + 2 := by simp only [k]; push_cast; ring
    rw [hk']
    have h5 : ((Nat.log 2 m : ℝ) + 2) * Real.log 2 ≤ (Real.log ((n : ℝ) + 1) / Real.log 2 + 3) *
        Real.log H := by nlinarith
    simp only [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  have hpack := fromField_card_pack hn hd hprim hH1 hk
  set D : ℝ := (|NumberField.discr E.val| : ℝ)
  have hD1 : 1 ≤ D := one_le_abs_discr E
  set u : ℝ := (1 : ℝ) / (n * (n - 1))
  have hDu : 0 < D ^ u := by positivity
  have hmax : 1 / max 1 (D ^ u / 2) ≤ 2 / D ^ u := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)) hDu]
    have := le_max_right 1 (D ^ u / 2)
    linarith
  have hk0 : 0 ≤ (k : ℝ) + 1 := by positivity
  have hpow : ((k : ℝ) + 1) ^ n ≤ (c * Real.log H) ^ n := pow_le_pow_left₀ hk0 hkl n
  have hA : 0 ≤ 100 ^ n * ((n + 1 : ℝ) * H) := by positivity
  calc ((fromField E.val n H).ncard : ℝ) ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * ((n + 1 : ℝ) * H)) /
        max 1 (D ^ u / 2) := hpack
    _ = ((k : ℝ) + 1) ^ n * (100 ^ n * ((n + 1 : ℝ) * H)) * (1 / max 1 (D ^ u / 2)) := by ring
    _ ≤ (c * Real.log H) ^ n * (100 ^ n * ((n + 1 : ℝ) * H)) * (2 / D ^ u) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hpow hA) hmax (by positivity)
        exact mul_nonneg ((pow_nonneg (le_trans hk0 hkl)) n) hA
    _ = c ^ n * 100 ^ n * ((n : ℝ) + 1) * 2 * Real.log H ^ n * H / D ^ u := by
        rw [mul_pow]; ring

end FourFive

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

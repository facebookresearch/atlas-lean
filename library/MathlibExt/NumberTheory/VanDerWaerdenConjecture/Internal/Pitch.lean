/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.Ramified

/-!
# Van der Waerden's conjecture: polynomials with a given root field

Bounds for exceptional polynomials from a given degree-`n` field or from fields of bounded
absolute discriminant.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter
open MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture (E)
open MathlibExt.NumberTheory.LehmerConstant (intMahlerMeasure)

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
section Pitch

open Module

variable {F : Type} [Field F] [NumberField F]

/-- The product of `max 1 |σ x|` over the embeddings `σ` of `F` in `ℂ`. -/
def vol (x : F) := ∏ σ : F →ₐ[ℚ] ℂ, max 1 ‖σ x‖

/-- If `vol x ≤ T`, then `max 1 |σ x| ≤ T` for every embedding `σ` of `F` in `ℂ`. -/
lemma vol_bound {x : F} {T : ℝ} (hv : vol x ≤ T) (σ : F →ₐ[ℚ] ℂ) :
    max 1 ‖σ x‖ ≤ T := by
  refine le_trans ?_ hv
  simpa only [vol, max_comm (1 : ℝ), max_assoc, max_self] using
    Finset.le_prod_max_one (Finset.mem_univ σ) (fun τ : F →ₐ[ℚ] ℂ ↦ max ‖τ x‖ 1)

private lemma norm_diff_lower {x y : F} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (hne : x ≠ y) :
    1 ≤ ∏ σ : F →ₐ[ℚ] ℂ, ‖σ x - σ y‖ := by
  simp_rw [← map_sub]
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ (hx.sub hy))
  have hz' : z ≠ 0 := by
    intro he
    exact (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) (by rw [← hz, he, map_zero])
  rw [← hz, ← IsScalarTower.algebraMap_apply, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz'

/-- The complex conjugate of an embedding `σ` of `F` in `ℂ`; as a ring homomorphism it is
`NumberField.ComplexEmbedding.conjugate σ`. -/
abbrev embConj (σ : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℂ :=
  (NumberField.ComplexEmbedding.conjugate σ.toRingHom).toRatAlgHom

/-- `embConj σ x` is the complex conjugate of `σ x`. -/
lemma embConj_apply (σ : F →ₐ[ℚ] ℂ) (x : F) : embConj σ x = conj (σ x) :=
  NumberField.ComplexEmbedding.conjugate_coe_eq _ _

/-- If `B ≥ 1` and `1 ≤ u ≤ B ^ k`, then `B ^ i ≤ u ≤ B ^ (i + 1)` for some `i ≤ k`. -/
lemma shells {k : ℕ} {B u : ℝ} (hb : 1 ≤ B) (hl : 1 ≤ u) (hu : u ≤ B ^ k) :
    ∃ i : Fin (k + 1), B ^ i.val ≤ u ∧ u ≤ B ^ (i.val + 1) := by
  rcases hb.eq_or_lt with rfl | h
  · exact ⟨0, by simpa using hl, by simpa using hu⟩
  · obtain ⟨i, hi, hi₂⟩ := exists_nat_pow_near hl h
    exact ⟨⟨i, Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ h).mp (hi.trans hu))⟩, hi, hi₂.le⟩

/-- The number `2 B ^ (j + 1)`. -/
def pitch (B : ℝ) (j : ℕ) := 2 * B ^ (j + 1)

private lemma pitch_pos {B : ℝ} (hb : 1 ≤ B) (j : ℕ) : 0 < pitch B j := by
  unfold pitch; positivity

/-- If `1 ≤ T ≤ B ^ k` and `B ≥ 1`, then a set of algebraic integers `x` of `F` with `vol x ≤ T` is
finite with at most `(k + 1) ^ [F : ℚ] 30 (2 B) ^ [F : ℚ] T` elements. -/
lemma shell_pack {T B : ℝ} {k : ℕ} (ht : 1 ≤ T) (hb : 1 ≤ B) (hbt : T ≤ B ^ k)
    (S : Set F) (hS : ∀ x ∈ S, IsIntegral ℤ x ∧ vol x ≤ T) :
    S.Finite ∧ (S.ncard : ℝ) ≤
      ((k : ℝ) + 1) ^ finrank ℚ F * (30 * ((2 * B) ^ finrank ℚ F * T)) := by
  classical
  let U := (2 * B) ^ finrank ℚ F * T
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) ht
  obtain ⟨τ⟩ : Nonempty (F →ₐ[ℚ] ℂ) := Fintype.card_pos_iff.mp (by
    rw [AlgHom.card]; exact finrank_pos)
  have hex : ∀ u : ℝ, 1 ≤ u → u ≤ B ^ k → ∃ i : Fin (k + 1), B ^ i.val ≤ u ∧ u ≤ B ^ (i.val + 1) :=
    fun _ hl hh ↦ shells hb hl hh
  let bucket (u : ℝ) : Fin (k + 1) :=
    if h : 1 ≤ u ∧ u ≤ B ^ k then Classical.choose (hex u h.1 h.2) else 0
  let bins (x : S) (σ : F →ₐ[ℚ] ℂ) := bucket (max 1 ‖σ x.val‖)
  have hbnd (x : S) (σ : F →ₐ[ℚ] ℂ) : B ^ (bins x σ).val ≤ max 1 ‖σ x.val‖ ∧
      max 1 ‖σ x.val‖ ≤ B ^ ((bins x σ).val + 1) := by
    have h : 1 ≤ max 1 ‖σ x.val‖ ∧ max 1 ‖σ x.val‖ ≤ B ^ k :=
      ⟨le_max_left _ _, (vol_bound (hS _ x.property).2 σ).trans hbt⟩
    unfold bins bucket
    rw [dite_eq_left h]
    exact Classical.choose_spec (hex _ h.1 h.2)
  let z (x : S) (σ : F →ₐ[ℚ] ℂ) := σ x.val / (pitch B (bins x σ).val : ℂ)
  have hsmall (x : S) (σ : F →ₐ[ℚ] ℂ) : ‖z x σ‖ ≤ 1 / 2 := by
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pitch_pos hb _),
      div_le_iff₀ (pitch_pos hb _), pitch]
    linarith [(le_max_right _ _).trans (hbnd x σ).2]
  have hcj (x : S) (σ : F →ₐ[ℚ] ℂ) : conj (z x σ) = z x (embConj σ) := by
    unfold z bins
    rw [map_div₀, Complex.conj_ofReal, embConj_apply, Complex.norm_conj]
  let code : S → ((F →ₐ[ℚ] ℂ) → Fin (k + 1)) × ↥(cells U) := fun x ↦
    (bins x, ⟨cell U (z x τ), cell_mem (zero_le_one.trans hu) ((hsmall x τ).trans (by norm_num))⟩)
  have hinj : Injective code := by
    intro x y he
    have hbins : bins x = bins y := congrArg Prod.fst he
    have hcell : cell U (z x τ) = cell U (z y τ) := congrArg (fun a ↦ a.2.val) he
    have hl := packing (zero_le_one.trans hu) _ _ τ (hsmall x) (hsmall y)
      ⟨embConj τ, hcj x τ, hcj y τ⟩ hcell
    by_contra hne
    refine hl.not_ge ((norm_diff_lower (hS _ x.property).1 (hS _ y.property).1
      (fun h ↦ hne (Subtype.ext h))).trans ?_)
    have hprod : ∏ σ, pitch B (bins x σ).val ≤ U := by
      calc
        _ ≤ ∏ σ : F →ₐ[ℚ] ℂ, (2 * B) * max 1 ‖σ x.val‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ (pitch_pos hb _).le) fun σ _ ↦ ?_
          rw [pitch, pow_succ', ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hbnd x σ).1 (by positivity)
        _ ≤ U := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, AlgHom.card]
          exact mul_le_mul_of_nonneg_left (hS _ x.property).2 (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (by positivity))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ _ ↦ ?_
    unfold z
    rw [← hbins, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pitch_pos hb _), div_mul_cancel₀ _ (pitch_pos hb _).ne']
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  have hcard := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := F →ₐ[ℚ] ℂ),
    AlgHom.card, Nat.card_eq_fintype_card (α := ↥(cells U)), Fintype.card_coe,
    Nat.card_coe_set_eq] at hcard
  refine (Nat.cast_le.mpr hcard).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (cells_card hu) (by positivity)

open scoped IntermediateField

/-- The polynomials of `exceptional n H` with a root generating `F` over `ℚ`. -/
def fromField (F : Type) [Field F] [NumberField F] (n H : ℕ) : Set ℤ[X] :=
  {p ∈ exceptional n H | ∃ x : F, (aeval x) (qpoly p) = 0 ∧ Algebra.adjoin ℚ ({x} : Set F) = ⊤}

/-- If `p ∈ exceptional n H` has a root `x` generating `F` and `[F : ℚ] = n`, then `p` is the
product of `X - σ x` over the embeddings `σ` of `F` in `ℂ`. -/
lemma conjugates_eq {x : F} (hp : p ∈ exceptional n H) (hx : (aeval x) (qpoly p) = 0)
    (hgen : Algebra.adjoin ℚ ({x} : Set F) = ⊤) (hd : finrank ℚ F = n) :
    p.map (Int.castRingHom ℂ) = ∏ σ : F →ₐ[ℚ] ℂ, (X - C (σ x)) := by
  have hmon := monic_prod_X_sub_C (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) Finset.univ
  have hdeg : (∏ σ : F →ₐ[ℚ] ℂ, (X - C (σ x))).degree = ↑n := by
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      AlgHom.card, hd]
  have hin : Injective (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) := by
    intro σ τ h
    exact AlgHom.ext_of_adjoin_eq_top hgen (by rintro y (rfl : y = x); exact h)
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hin.injOn ?_ ?_ ?_ ?_
  · rw [hp.1.1.degree_map, hp.1.2.1, Finset.card_univ, AlgHom.card, hd]
  · rw [hp.1.1.degree_map, hp.1.2.1, hdeg]
  · rw [(hp.1.1.map _).leadingCoeff, hmon.leadingCoeff]
  · intro σ _
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)]
    have h : (aeval (σ x)) (qpoly p) = 0 := by rw [aeval_algHom_apply, hx, map_zero]
    rw [qpoly, aeval_map_algebraMap, aeval_def, ← eval_map] at h
    exact h

/-- If `p ∈ exceptional n H` has a root `x` generating `F` and `[F : ℚ] = n`, then `vol x` is the
Mahler measure of `p`. -/
lemma vol_eq {x : F} (hp : p ∈ exceptional n H) (hx : (aeval x) (qpoly p) = 0)
    (hgen : Algebra.adjoin ℚ ({x} : Set F) = ⊤) (hd : finrank ℚ F = n) :
    vol x = intMahlerMeasure p := by
  classical
  rw [intMahlerMeasure, Polynomial.mapMahlerMeasure, conjugates_eq hp hx hgen hd, vol]
  generalize (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) = S
  induction S using Finset.induction with
  | empty => simp
  | @insert σ S hS ih =>
    rw [Finset.prod_insert hS, Finset.prod_insert hS, mahlerMeasure_mul, ih, mahlerMeasure_X_sub_C]

/-- If `[F : ℚ] = n`, `H ≥ 1`, `B ≥ 1` and `(n + 1) H ≤ B ^ k`, then `fromField F n H` has at most
`(k + 1) ^ n 30 (2 B) ^ n (n + 1) H` elements. -/
lemma fromField_card (F : Type) [Field F] [NumberField F] (hd : finrank ℚ F = n)
    (hH : 1 ≤ H) {k : ℕ} {B : ℝ} (hb : 1 ≤ B) (hbt : (n + 1 : ℝ) * H ≤ B ^ k) :
    ((fromField F n H).ncard : ℝ) ≤
      ((k : ℝ) + 1) ^ n * (30 * ((2 * B) ^ n * ((n + 1 : ℝ) * H))) := by
  classical
  let S := {x : F | IsIntegral ℤ x ∧ vol x ≤ (n + 1 : ℝ) * H}
  have ht : (1 : ℝ) ≤ (n + 1 : ℝ) * H :=
    one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast hH)
  obtain ⟨hf, hc⟩ := shell_pack ht hb hbt S (fun _ h ↦ h)
  rw [hd] at hc
  have hex : ∀ y : fromField F n H, ∃ x : F, (aeval x) (qpoly y.val) = 0 ∧
      Algebra.adjoin ℚ ({x} : Set F) = ⊤ := fun y ↦ y.property.2
  choose u hu hg using hex
  have hmem (y : fromField F n H) : u y ∈ S := by
    obtain ⟨hp, _⟩ := y.property
    refine ⟨⟨y.val, hp.1.1, ?_⟩, (vol_eq hp (hu y) (hg y) hd).trans_le (box_M hH hp.1)⟩
    have h := hu y
    rw [qpoly, aeval_map_algebraMap, aeval_def] at h
    exact h
  let code : fromField F n H → S := fun y ↦ ⟨u y, hmem y⟩
  have hinj : Injective code := by
    intro x y he
    have hxy : u x = u y := congrArg Subtype.val he
    apply Subtype.ext
    apply Polynomial.map_injective (Int.castRingHom ℂ) (Int.castRingHom ℂ).injective_int
    rw [conjugates_eq x.property.1 (hu x) (hg x) hd,
      conjugates_eq y.property.1 (hu y) (hg y) hd, hxy]
  have : Finite S := hf
  exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective code hinj)).trans hc

/-- The finite-dimensional subfields of `ℂ`. -/
abbrev NF := {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F}

/-- A finite-dimensional subfield of `ℂ` is a number field. -/
local instance field_nf (E : NF) : NumberField E.val :=
  @NumberField.mk _ _ inferInstance E.property

/-- The subfields of `ℂ` of degree `n` whose discriminant has absolute value at most `N`. -/
def fields (n N : ℕ) : Set NF :=
  {E : NF | |NumberField.discr E.val| ≤ (N : ℤ) ∧ finrank ℚ E.val = n}

/-- `fields n N` is finite. -/
lemma fields_finite (n N : ℕ) : (fields n N).Finite :=
  (NumberField.finite_of_discr_bdd ℂ N).subset fun _ h ↦ h.1

/-- The polynomials of `fromField E n H` for the fields `E` of `fields n N`. -/
def low (n H N : ℕ) := ⋃ E ∈ fields n N, fromField E.val n H

private lemma low_bound (n N : ℕ) (hH : 1 ≤ H) {k : ℕ} {B : ℝ} (hb : 1 ≤ B)
    (hbt : (n + 1 : ℝ) * H ≤ B ^ k) :
    ((low n H N).ncard : ℝ) ≤ (fields n N).ncard *
      (((k : ℝ) + 1) ^ n * (30 * ((2 * B) ^ n * ((n + 1 : ℝ) * H)))) := by
  classical
  let S := (fields_finite n N).toFinset
  have hl : low n H N = ⋃ E ∈ S, fromField E.val n H := by simp [low, S]
  rw [hl]
  refine (Nat.cast_le.mpr (S.set_ncard_biUnion_le (fun E ↦ fromField E.val n H))).trans ?_
  rw [Nat.cast_sum, Set.ncard_eq_toFinset_card _ (fields_finite n N), ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun E he ↦ fromField_card E.val ?_ hH hb hbt
  exact ((Set.Finite.mem_toFinset _).mp he).2

private lemma low_isBigO (hn : 3 ≤ n) (N : ℕ) :
    (fun H ↦ ((low n H N).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  let C := ((fields n N).ncard : ℝ) * ((n + 1 : ℝ) ^ n * (30 * (2 ^ n * ((n + 1 : ℝ) * (n + 1)))))
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  let T := (n + 1 : ℝ) * H
  let B := T ^ ((n : ℝ)⁻¹)
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast hH)
  have hb : 1 ≤ B := Real.one_le_rpow ht (by positivity)
  have he : B ^ n = T := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  refine (low_bound n N hH hb he.ge).trans ?_
  rw [mul_pow (2 : ℝ) B, he]
  calc
    _ = C * (H : ℝ) ^ 2 := by unfold T C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hH) (by omega))
      (by unfold C; positivity)

/-- For `n ≥ 3`, every polynomial of `exceptional n H` lies in `fromField E n H` for some subfield
`E` of `ℂ` of degree `n`. -/
lemma rootField_exists (hn : 3 ≤ n) (hp : p ∈ exceptional n H) :
    ∃ E : NF, finrank ℚ E.val = n ∧ p ∈ fromField E.val n H := by
  have hc : Fintype.card ((qpoly p).rootSet ℂ) = n := by
    rw [card_rootSet_eq_natDegree hp.2.1.separable (IsAlgClosed.splits _), hp.1.1.natDegree_map]
    exact natDegree_eq_of_degree_eq_some hp.1.2.1
  obtain ⟨z⟩ : Nonempty ((qpoly p).rootSet ℂ) := Fintype.card_pos_iff.mp (by omega)
  let x := z.val
  have hx : (aeval x) (qpoly p) = 0 := (mem_rootSet.mp z.property).2
  have hi : IsIntegral ℚ x := ⟨qpoly p, hp.1.1.map _, by rwa [aeval_def] at hx⟩
  have hmin := minpoly.eq_of_irreducible_of_monic hp.2.1 hx (hp.1.1.map _)
  let E := ℚ⟮x⟯
  let pb : PowerBasis ℚ E := IntermediateField.adjoin.powerBasis hi
  have hfd : FiniteDimensional ℚ E := pb.finite
  refine ⟨⟨E, hfd⟩, ?_, hp, pb.gen, ?_, pb.adjoin_gen_eq_top⟩
  · change finrank ℚ E = n
    rw [IntermediateField.adjoin.finrank hi, ← hmin, hp.1.1.natDegree_map]
    exact natDegree_eq_of_degree_eq_some hp.1.2.1
  · let φ : E →ₐ[ℚ] ℂ := E.val
    refine φ.injective ?_
    change φ ((aeval pb.gen) (qpoly p)) = φ 0
    rw [← aeval_algHom_apply φ, map_zero]
    exact hx

end Pitch

/-- The polynomials of `primitiveExceptions n H` outside `low n H N` and `medium n H k D`. -/
def rest (n H N k D : ℕ) := primitiveExceptions n H \ (low n H N ∪ medium n H k D)

/-- For `n ≥ 3`, if `rest n H N k D` has `O(H ^ (n - 1))` elements, then `E n H` is `O(H ^ (n -
1))`. -/
theorem of_remainder (n : ℕ) (hn : 3 ≤ n) (N k D : ℕ)
    (hrest : (fun H ↦ ((rest n H N k D).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ))) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  apply of_primitive_estimate n hn
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp (low_isBigO hn N)
  obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp (medium_isBigO hn k D)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hrest
  refine Asymptotics.isBigO_iff.mpr ⟨A + B + C, ?_⟩
  filter_upwards [hA, hB, hC] with H ha hb hc
  have hf : ((low n H N ∪ medium n H k D) ∪ rest n H N k D).Finite := by
    refine (box_finite n H).subset ?_
    rintro p ((hp | hp) | hp)
    · obtain ⟨E, _, hE⟩ := Set.mem_iUnion₂.mp hp
      exact hE.1.1
    · obtain ⟨_, _, _, _, _, _, h⟩ := hp
      exact h.1.1.1
    · exact hp.1.1.1
  have hs : primitiveExceptions n H ⊆ (low n H N ∪ medium n H k D) ∪ rest n H N k D := by
    intro p hp
    exact or_iff_not_imp_left.mpr (fun h ↦ ⟨hp, h⟩)
  have h := (Set.ncard_le_ncard hs hf).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (Set.ncard_union_le _ _) le_rfl))
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at ha hb hc ⊢
  rw [add_mul, add_mul]
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add ha hb) hc

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

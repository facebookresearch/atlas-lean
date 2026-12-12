/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Orthogonality of the root matrix and the cubic quadratic resolvent
-/

namespace Polynomial
open NumberField Algebra
open Module IntermediateField
open scoped IntermediateField Matrix NumberField nonZeroDivisors
private noncomputable abbrev cub (R : Type*) [CommRing R] : R[X] :=
  X ^ 3 + X ^ 2 - 9 * X + 1

private noncomputable abbrev shifted (R : Type*) [CommRing R] : R[X] :=
  X ^ 3 + 4 * X ^ 2 - 4 * X - 6

private abbrev value {R : Type*} [CommRing R] (x : R) :=
  x ^ 3 + x ^ 2 - 9 * x + 1

private lemma eisen : (shifted ℤ).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  have mon : (shifted ℤ).Monic := by unfold shifted; monicity!
  have dg : (shifted ℤ).natDegree = 3 := by unfold shifted; compute_degree!
  refine ⟨by rw [mon.leadingCoeff, Ideal.mem_span_singleton]; decide, ?_, ?_⟩
  · intro n hn; rw [dg] at hn
    interval_cases n <;>
      norm_num [shifted, Ideal.mem_span_singleton, coeff_sub, coeff_add, coeff_X_pow,
        coeff_ofNat_mul, coeff_X, show (6 : ℤ[X]) = C 6 by norm_num]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [shifted, coeff_sub, coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X,
      show (6 : ℤ[X]) = C 6 by norm_num]

private lemma irreduc : Irreducible (cub ℚ) := by
  have mon : (shifted ℤ).Monic := by unfold shifted; monicity!
  have nd : (shifted ℤ).natDegree = 3 := by unfold shifted; compute_degree!
  have h :=
    eisen.irreducible
      ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr (by norm_num))
      mon.isPrimitive (by omega)
  have ir : Irreducible (shifted ℚ) := by
    simpa [shifted] using (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h
  have e : (algEquivAevalXAddC (-1 : ℚ)) (shifted ℚ) = cub ℚ := by
    simp [shifted, cub, map_ofNat]; ring
  rw [← e]
  exact (MulEquiv.irreducible_iff (f := (algEquivAevalXAddC (-1 : ℚ)).toMulEquiv)).mpr ir

private lemma intervals :
    ∃ a b c : ℝ,
      (-4 < a ∧ a < -3) ∧
        (0 < b ∧ b < 1) ∧ (2 < c ∧ c < 3) ∧ value a = 0 ∧ value b = 0 ∧ value c = 0 := by
  have con : Continuous (value (R := ℝ)) := by unfold value; fun_prop
  have iv {a b : ℝ} (ab : a < b)
    (sg : value a < 0 ∧ 0 < value b ∨ value b < 0 ∧ 0 < value a) :
    ∃ x, a < x ∧ x < b ∧ value x = 0 := by
    rcases sg with ⟨neg, pos⟩ | ⟨neg, pos⟩
    · obtain ⟨x, h, z⟩ :=
        intermediate_value_Icc ab.le con.continuousOn (Set.mem_Icc.mpr ⟨neg.le, pos.le⟩)
      exact
        ⟨x, lt_of_le_of_ne h.1 (by rintro rfl; linarith),
          lt_of_le_of_ne h.2 (by rintro rfl; linarith), z⟩
    · obtain ⟨x, h, z⟩ :=
        intermediate_value_Icc' ab.le con.continuousOn (Set.mem_Icc.mpr ⟨neg.le, pos.le⟩)
      exact
        ⟨x, lt_of_le_of_ne h.1 (by rintro rfl; linarith),
          lt_of_le_of_ne h.2 (by rintro rfl; linarith), z⟩
  obtain ⟨a, al, au, av⟩ := iv (a := -4) (b := -3) (by norm_num) (by norm_num [value])
  obtain ⟨b, bl, bu, bv⟩ := iv (a := 0) (b := 1) (by norm_num) (by norm_num [value])
  obtain ⟨c, cl, cu, cv⟩ := iv (a := 2) (b := 3) (by norm_num) (by norm_num [value])
  exact ⟨a, b, c, ⟨al, au⟩, ⟨bl, bu⟩, ⟨cl, cu⟩, av, bv, cv⟩

private lemma vieta {K : Type*} [Field K] {a b c : K} (av : value a = 0)
    (bv : value b = 0) (cv : value c = 0) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    a + b + c = -1 ∧ a * b + b * c + c * a = -9 ∧ a * b * c = -1 := by
  have diff (x y : K) (hx : value x = 0) (hy : value y = 0) (ne : x ≠ y) :
    x ^ 2 + x * y + y ^ 2 + x + y - 9 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne); dsimp [value] at hx hy
    linear_combination hx - hy
  have d := diff a b av bv ab; have e := diff a c av cv ac
  have sum : a + b + c = -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr bc)
    linear_combination d - e
  have prod : a * b + b * c + c * a = -9 := by linear_combination (a + b) * sum - d
  exact
    ⟨sum, prod, by dsimp [value] at av; linear_combination av - a ^ 2 * sum + a * prod⟩

private abbrev mat {K : Type*} [Field K] (a b c : K) : Matrix (Fin 4) (Fin 4) K :=
  !![3, 9, 9, 9; 3, a, b, c; 3, b, c, a; 3, c, a, b]

private lemma matrixData {K : Type*} [Field K] [CharZero K] {a b c : K}
    (s : a + b + c = -1) (q : a * b + b * c + c * a = -9) :
    let M := mat a b c
    let D : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal ![252, 28, 28, 28]
    M * M.transpose = D ∧ M.det = 2352 ∧ M⁻¹ = M.transpose * D⁻¹ := by
  intro M D
  have sq : a ^ 2 + b ^ 2 + c ^ 2 = 19 := by
    linear_combination (a + b + c - 1) * s - 2 * q
  have gram : M * M.transpose = D := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j
    · change 3 * 3 + 9 * 9 + 9 * 9 + 9 * 9 = 252
      norm_num
    · change 3 * 3 + 9 * a + 9 * b + 9 * c = 0
      linear_combination 9 * s
    · change 3 * 3 + 9 * b + 9 * c + 9 * a = 0
      linear_combination 9 * s
    · change 3 * 3 + 9 * c + 9 * a + 9 * b = 0
      linear_combination 9 * s
    · change 3 * 3 + a * 9 + b * 9 + c * 9 = 0
      linear_combination 9 * s
    · change 3 * 3 + a * a + b * b + c * c = 28
      linear_combination sq
    · change 3 * 3 + a * b + b * c + c * a = 0
      linear_combination q
    · change 3 * 3 + a * c + b * a + c * b = 0
      linear_combination q
    · change 3 * 3 + b * 9 + c * 9 + a * 9 = 0
      linear_combination 9 * s
    · change 3 * 3 + b * a + c * b + a * c = 0
      linear_combination q
    · change 3 * 3 + b * b + c * c + a * a = 28
      linear_combination sq
    · change 3 * 3 + b * c + c * a + a * b = 0
      linear_combination q
    · change 3 * 3 + c * 9 + a * 9 + b * 9 = 0
      linear_combination 9 * s
    · change 3 * 3 + c * a + a * b + b * c = 0
      linear_combination q
    · change 3 * 3 + c * b + a * c + b * a = 0
      linear_combination q
    · change 3 * 3 + c * c + a * a + b * b = 28
      linear_combination sq
  have det : M.det = 2352 := by
    simp [M, mat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
      Fin.succAbove]
    linear_combination (norm := ring_nf)
      -3 * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) * s + 84 * sq - 84 * q
  refine ⟨gram, det, ?_⟩
  have u : IsUnit M.det := by rw [det]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have v : IsUnit D.det := by
    rw [← gram, Matrix.det_mul, Matrix.det_transpose]
    exact u.mul u
  calc
    M⁻¹ = M⁻¹ * 1 := by simp
    _ = M⁻¹ * (D * D⁻¹) := by rw [Matrix.mul_nonsing_inv _ v]
    _ = M.transpose * D⁻¹ := by
      nth_rw 1 [← gram]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u,
        Matrix.one_mul]

private lemma vand {K : Type*} [Field K] [CharZero K] {a b c : K} (s : a + b + c = -1)
    (q : a * b + b * c + c * a = -9) (r : a * b * c = -1) :
    ((a - b) * (a - c) * (b - c) / 2) ^ 2 = 701 := by
  have v :
    ((a - b) * (a - c) * (b - c)) ^ 2 =
      (a + b + c) ^ 2 * (a * b + b * c + c * a) ^ 2 - 4 * (a * b + b * c + c * a) ^ 3 -
            4 * (a + b + c) ^ 3 * (a * b * c) -
          27 * (a * b * c) ^ 2 +
        18 * (a + b + c) * (a * b + b * c + c * a) * (a * b * c) :=
    by ring
  rw [s, q, r] at v; rw [div_pow, v]; norm_num

private lemma quadratic {K : Type*} [Field K] [CharZero K] {d : K} (h : d ^ 2 = 701) :
    Module.finrank ℚ ℚ⟮d⟯ = 2 := by
  let f : ℚ[X] := X ^ 2 - C 701
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have irr : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (by
        intro x hx
        exact
          (by decide +kernel : ¬IsSquare (701 : ℕ))
            (Rat.isSquare_natCast_iff.mp ⟨x, by simpa [sq] using hx.symm⟩))
  have z : aeval d f = 0 := by simp [f, h]
  have mp : minpoly ℚ d = f := (minpoly.eq_of_irreducible_of_monic irr z mon).symm
  rw [adjoin.finrank (show _root_.IsIntegral ℚ d from ⟨f, mon, z⟩), mp]
  exact natDegree_X_pow_sub_C _

private lemma groupCalc :
    let f := cub ℚ
    let K := f.SplittingField
    Nonempty ((K ≃ₐ[ℚ] K) ≃* Equiv.Perm (Fin 3)) ∧
      ∃ d : K,
        d ^ 2 = 701 ∧ ∀ L : IntermediateField ℚ K, Module.finrank ℚ L = 2 ↔ L = ℚ⟮d⟯ := by
  classical
  intro f K
  have split : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  have ir : Irreducible f := irreduc
  let _matrixCubicGalois : IsGalois ℚ K :=
    IsGalois.of_separable_splitting_field ir.separable
  have dg : f.natDegree = 3 := by dsimp [f, cub]; compute_degree!
  let e :=
    Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree ir.separable split.out).trans dg)
  let x (i : Fin 3) : K := (e.symm i).val
  have xi : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  have rt (i : Fin 3) : value (x i) = 0 := by
    have eq := aeval_eq_zero_of_mem_rootSet (e.symm i).prop
    simpa [f, cub, value, map_ofNat, x] using eq
  obtain ⟨s, q, r⟩ :=
    vieta (rt 0) (rt 1) (rt 2) (xi.ne (by decide)) (xi.ne (by decide))
      (xi.ne (by decide))
  let d : K := (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) / 2
  have d2 : d ^ 2 = 701 := vand s q r
  let act := e.permCongrHom.toMonoidHom.comp (Gal.galActionHom f K)
  have inj : Function.Injective act :=
    e.permCongrHom.injective.comp (Gal.galActionHom_injective f K)
  have dv3 : 3 ∣ Nat.card f.Gal :=
    dg ▸ Gal.prime_degree_dvd_card ir (dg ▸ Nat.prime_three)
  have dvd := Module.finrank_dvd_finrank_right ℚ ℚ⟮d⟯ K
  rw [quadratic d2, ← Gal.card_of_separable ir.separable] at dvd
  have small := Nat.card_le_card_of_injective act inj
  have size : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; decide
  rw [size] at small; have non : 0 < Nat.card f.Gal := Nat.card_pos
  have six : Nat.card f.Gal = 6 := by omega
  let iso := MulEquiv.ofBijective act (inj.bijective_of_nat_card_le (by rw [size, six]))
  refine ⟨⟨iso⟩, d, d2, ?_⟩; intro L; refine ⟨?_, fun h => h ▸ quadratic d2⟩; intro h
  have un (T : IntermediateField ℚ K) (dim : Module.finrank ℚ T = 2) :
    T.fixingSubgroup.map iso.toMonoidHom = alternatingGroup (Fin 3) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two
      ((Subgroup.index_map_equiv T.fixingSubgroup iso).trans
        (T.finrank_eq_fixingSubgroup_index.symm.trans dim))
  have eq := (un _ h).trans (un _ (quadratic d2)).symm
  have fix : L.fixingSubgroup = (ℚ⟮d⟯).fixingSubgroup := by
    ext g; constructor
    · intro hg
      obtain ⟨y, hy, ey⟩ :=
        eq ▸ (show iso g ∈ L.fixingSubgroup.map iso.toMonoidHom from ⟨g, hg, rfl⟩)
      exact iso.injective ey ▸ hy
    · intro hg
      obtain ⟨y, hy, ey⟩ :=
        eq.symm ▸
          (show iso g ∈ (ℚ⟮d⟯).fixingSubgroup.map iso.toMonoidHom from ⟨g, hg, rfl⟩)
      exact iso.injective ey ▸ hy
  simpa only [IsGalois.fixedField_fixingSubgroup] using
    congrArg IntermediateField.fixedField fix

private lemma smallIndex (z : ℤ) (h : z ^ 2 ∣ 2804) : z.natAbs ∣ 2 := by
  have dv : z.natAbs ^ 2 ∣ 2804 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
  have le := Nat.le_of_dvd (by decide : 0 < 2804) dv
  have bound : z.natAbs < 54 := by nlinarith
  exact (by decide +kernel : ∀ i : Fin 54, i.val ^ 2 ∣ 2804 → i.val ∣ 2) ⟨_, bound⟩ dv

private lemma doubleSpan {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ (𝓞 K)) (v : ι → 𝓞 K) (dis : Algebra.discr ℤ v = 2804)
    (y : 𝓞 K) : (2 : ℕ) • y ∈ Submodule.span ℤ (Set.range v) := by
  classical
  let M := b.toMatrix v; have disc := Algebra.discr_of_matrix_vecMul b M
  rw [Basis.toMatrix_map_vecMul, dis] at disc
  have dv : M.det ^ 2 ∣ 2804 := ⟨Algebra.discr ℤ b, disc⟩
  have nz : M.det ≠ 0 := by intro z; simp [z] at dv
  have li : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp b.equivFun.toLinearMap
    exact Matrix.linearIndependent_cols_of_det_ne_zero nz
  let N := Submodule.span ℤ (Set.range v); let C := Basis.span li
  have eq : Subtype.val ∘ C = v :=
    _root_.funext (fun i => congrArg Subtype.val (Basis.span_apply li i))
  have order := Submodule.natAbs_det_basis_change b N C; rw [eq] at order
  have dd : Nat.card ((𝓞 K) ⧸ N) ∣ 2 := order ▸ smallIndex M.det dv; obtain ⟨t, ht⟩ := dd
  apply (Submodule.Quotient.mk_eq_zero N).mp
  rw [← N.mkQ_apply, map_nsmul, ht, mul_comm, mul_smul, card_nsmul_eq_zero', smul_zero]

private def cm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val + 1 = n then
      if i.val = 0 then 6 else if i.val = 1 then 4 else if i.val = 2 then -4 else 0
    else if i.val = j.val + 1 then 1 else 0

private lemma hankel (n : ℕ) (h : n = 3) :
    (Matrix.of fun i j : Fin n => Matrix.trace ((cm n) ^ (i.val + j.val))).det = 2804 :=
  by subst n; decide +kernel

private lemma rootOrder {K : Type*} [Field K] [NumberField K] (a : K) (ha : value a = 0)
    (gen : Algebra.adjoin ℚ { a } = ⊤) :
    ∃ (z : 𝓞 K), (z : K) = a ∧ Algebra.adjoin ℤ { z } = ⊤ := by
  classical
  let u := a - 1
  have ev : u ^ 3 + 4 * u ^ 2 - 4 * u - 6 = 0 := by
    dsimp [u]; dsimp [value] at ha
    linear_combination ha
  have nd : (shifted ℤ).natDegree = 3 := by unfold shifted; compute_degree!
  have ir :=
    eisen.irreducible
      ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr (by norm_num))
      (show (shifted ℤ).Monic by unfold shifted; monicity!).isPrimitive (by omega)
  have int : IsIntegral ℤ u :=
    ⟨shifted ℤ, by unfold shifted; monicity!,
      by
      change aeval u (shifted ℤ) = 0
      simpa [shifted, map_ofNat] using ev⟩
  have iQ : IsIntegral ℚ u := int.tower_top
  have gu : Algebra.adjoin ℚ { u } = ⊤ := by
    rw [← top_le_iff, ← gen]
    apply Algebra.adjoin_le; apply Set.singleton_subset_iff.mpr
    have h :=
      (Algebra.adjoin ℚ { u }).add_mem (Algebra.subset_adjoin rfl)
        (Algebra.adjoin ℚ { u }).one_mem
    simpa [u] using h
  let pb := PowerBasis.ofAdjoinEqTop iQ gu
  have ug : pb.gen = u := PowerBasis.ofAdjoinEqTop_gen ..
  have mpQ : minpoly ℚ u = shifted ℚ := by
    have mon : (shifted ℤ).Monic := by unfold shifted; monicity!
    apply (minpoly.eq_of_irreducible_of_monic _ _ _).symm
    · simpa [shifted] using
        (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ir
    · simpa [shifted, map_ofNat] using ev
    · unfold shifted; monicity!
  have mpZ : minpoly ℤ u = shifted ℤ := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int, mpQ]; simp [shifted]
  have dim : pb.dim = 3 := by
    rw [← pb.natDegree_minpoly, ug, mpQ]; unfold shifted
    compute_degree!
  have mat :
    Algebra.leftMulMatrix pb.basis pb.gen = (cm pb.dim).map (Int.castRingHom ℚ) := by
    rw [pb.leftMulMatrix, pb.minpolyGen_eq, ug, mpQ]; ext i j
    simp only [cm, Matrix.of_apply, Matrix.map_apply, shifted, coeff_sub, coeff_add,
      coeff_X_pow, coeff_ofNat_mul, coeff_X,
      show (6 : ℚ[X]) = C 6 from (map_ofNat C 6).symm, coeff_C]
    have hi : i.val < 3 := dim ▸ i.isLt
    clear * - hi
    split_ifs <;> norm_num <;> omega
  let z : 𝓞 K := ⟨u, int⟩
  let v (i : Fin pb.dim) : 𝓞 K := z ^ i.val
  have dis : Algebra.discr ℤ v = 2804 := by
    rw [Algebra.discr_def]; convert hankel pb.dim dim using 2; ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    apply (Int.cast_injective (α := ℚ))
    change
      (algebraMap ℤ ℚ) (Algebra.trace ℤ (𝓞 K) (v i * v j)) =
        (Int.castRingHom ℚ) (Matrix.trace ((cm pb.dim) ^ (i.val + j.val)))
    rw [← Algebra.trace_localization ℤ ℤ⁰ (Sₘ := K) (Rₘ := ℚ),
      Algebra.trace_eq_matrix_trace pb.basis, AddMonoidHom.map_trace]
    rw [show (algebraMap (𝓞 K) K) (v i * v j) = pb.gen ^ (i.val + j.val) by
        change u ^ i.val * u ^ j.val = _; rw [ug, pow_add],
      map_pow, mat]
    exact
      congrArg Matrix.trace
        ((map_pow ((Int.castRingHom ℚ).mapMatrix) (cm pb.dim) (i.val + j.val)).symm)
  have rank : finrank ℤ (𝓞 K) = pb.dim := (RingOfIntegers.rank K).trans pb.finrank
  let b : Basis (Fin pb.dim) ℤ (𝓞 K) := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr rank)
  have integralMem (y : 𝓞 K) : (y : K) ∈ Algebra.adjoin ℤ { u } := by
    apply
      mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B := pb) (p := (2 : ℤ))
        (n := 1) (by norm_num) (ug ▸ int) y.prop _ (by rw [ug, mpZ]; exact eisen)
    rw [ug, pow_one]; let A := Algebra.adjoin ℤ { u }
    let inj : (𝓞 K) →ₗ[ℤ] K := (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
    have contain : Submodule.span ℤ (Set.range v) ≤ A.toSubmodule.comap inj := by
      apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩
      exact A.pow_mem (Algebra.self_mem_adjoin_singleton ℤ u) i.val
    have mem := contain (doubleSpan b v dis y); change inj ((2 : ℕ) • y) ∈ A at mem
    change (2 : ℤ) • (algebraMap (𝓞 K) K y) ∈ A; simpa [inj, A, map_ofNat] using mem
  have ia : IsIntegral ℤ a := by simpa [u] using int.add isIntegral_one
  let w : 𝓞 K := ⟨a, ia⟩; refine ⟨w, rfl, ?_⟩
  apply top_unique; intro y _
  obtain ⟨g, hg⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℤ u ▸ integralMem y)
  let A := Algebra.adjoin ℤ { w }
  have sub : w - 1 ∈ A := A.sub_mem (Algebra.self_mem_adjoin_singleton ℤ w) A.one_mem
  have mem : aeval (w - 1) g ∈ A :=
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr sub))
      ((Algebra.adjoin_singleton_eq_range_aeval ℤ (w - 1)).symm ▸
        (show aeval (w - 1) g ∈ (aeval (w - 1)).range from ⟨_, rfl⟩))
  convert mem using 1; apply RingOfIntegers.ext
  change (y : K) = (algebraMap (𝓞 K) K) (aeval (w - 1) g)
  rw [← aeval_algebraMap_apply, map_sub, map_one]; exact hg.symm

private lemma ramification {K : Type*} [Field K] [NumberField K] (w : 𝓞 K)
    (gen : Algebra.adjoin ℤ { w } = ⊤) (eq : value w = 0) :
    let I := Ideal.span ({ 2 } : Set (𝓞 K))
    let P := I ⊔ Ideal.span ({w - 1} : Set (𝓞 K))
    P ^ 3 = I ∧ P.IsMaximal ∧ (∀ Q : Ideal (𝓞 K), Q.IsPrime → (2 : 𝓞 K) ∈ Q → Q = P) := by
  classical
  intro I P; let t := w - 1
  have rel : t ^ 3 + 4 * t ^ 2 - 4 * t - 6 = 0 := by
    dsimp [t, value] at *
    linear_combination eq
  have it : (2 : 𝓞 K) ∈ P := (show I ≤ P from le_sup_left) (Ideal.subset_span rfl)
  have tt : t ∈ P := (show Ideal.span { t } ≤ P from le_sup_right) (Ideal.subset_span rfl)
  have cube : P ^ 3 = I := by
    apply le_antisymm
    · change (Ideal.span ({ 2 } : Set (𝓞 K)) ⊔ Ideal.span { t }) ^ 3 ≤ Ideal.span { 2 }
      rw [pow_succ, pow_two]
      simp only [Ideal.sup_mul, Ideal.mul_sup, sup_le_iff,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
        Ideal.mem_span_singleton]
      have t3 : (2 : 𝓞 K) ∣ t * t * t :=
        ⟨3 + 2 * t - 2 * t ^ 2, by linear_combination rel⟩
      exact
        ⟨⟨⟨dvd_mul_left .., dvd_mul_left ..⟩, dvd_mul_left .., dvd_mul_left ..⟩,
          ⟨dvd_mul_of_dvd_left (dvd_mul_right ..) _,
            dvd_mul_of_dvd_left (dvd_mul_left ..) _⟩,
          dvd_mul_of_dvd_left (dvd_mul_right ..) _, t3⟩
    · apply Ideal.span_le.mpr; apply Set.singleton_subset_iff.mpr
      have tri {a b c : 𝓞 K} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) : a * b * c ∈ P ^ 3 :=
        by rw [pow_succ, pow_two]; exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc
      have six : (6 : 𝓞 K) ∈ P ^ 3 := by
        have m :=
          (P ^ 3).sub_mem
            ((P ^ 3).add_mem (tri tt tt tt) ((P ^ 3).mul_mem_left t (tri it it tt)))
            (tri it it tt)
        convert m using 1; linear_combination -rel
      have eight : (8 : 𝓞 K) ∈ P ^ 3 := by convert tri it it it using 1; norm_num
      convert (P ^ 3).sub_mem eight six using 1; norm_num
  let J := Ideal.span ({ 2 } : Set ℤ)
  let _cubicMatrixTwoMax : J.IsMaximal :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two |>.isMaximal
      (by simp)
  obtain ⟨Q, hQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) J
  have twoQ : (2 : 𝓞 K) ∈ Q := by
    have mem : (2 : ℤ) ∈ J := Ideal.subset_span rfl
    rw [Q.over_def J] at mem; change algebraMap ℤ (𝓞 K) (2 : ℤ) ∈ Q at mem
    simpa only [map_ofNat] using mem
  have all (H : Ideal (𝓞 K)) (hH : H.IsPrime) (two : (2 : 𝓞 K) ∈ H) : H = P := by
    have inc : I ≤ H := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr two)
    have into : P ≤ H := by
      intro z hz
      exact hH.mem_of_pow_mem 3 (inc (cube ▸ Ideal.pow_mem_pow hz 3))
    apply le_antisymm _ into; intro z hz
    have zin : z ∈ Algebra.adjoin ℤ { w } :=
      gen ▸ (show z ∈ (⊤ : Subalgebra ℤ (𝓞 K)) from trivial)
    obtain ⟨g, eg⟩ := Algebra.adjoin_singleton_eq_range_aeval ℤ w ▸ zin
    have wone : Ideal.Quotient.mk P w = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr tt
    have res : Ideal.Quotient.mk P z = (g.eval 1 : ℤ) := by
      rw [← eg]
      change (algebraMap (𝓞 K) ((𝓞 K) ⧸ P)) (aeval w g) = _
      rw [← aeval_algebraMap_apply]; change aeval (Ideal.Quotient.mk P w) g = _
      rw [wone]; simp [aeval_def]
    have diff : z - (g.eval 1 : ℤ) ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_intCast, res, sub_self])
    have castH : ((g.eval 1 : ℤ) : 𝓞 K) ∈ H := by
      convert H.sub_mem hz (into diff) using 1; ring
    have ev : Even (g.eval 1) := by
      by_contra notEven; obtain ⟨k, kk⟩ := Int.not_even_iff_odd.mp notEven
      have one : (1 : 𝓞 K) ∈ H := by
        convert H.sub_mem castH (H.mul_mem_left (k : 𝓞 K) two) using 1; rw [kk]
        push_cast; ring
      exact hH.ne_top ((Ideal.eq_top_iff_one _).mpr one)
    obtain ⟨k, hk⟩ := ev
    have castP : ((g.eval 1 : ℤ) : 𝓞 K) ∈ P := by
      rw [hk]; push_cast
      convert P.mul_mem_left (k : 𝓞 K) it using 1; ring
    convert P.add_mem diff castP using 1; ring
  have same := all Q hQ.isPrime twoQ; exact ⟨cube, same ▸ hQ, all⟩

/-- **A matrix with mutually orthogonal rows from the roots of a totally real cubic.**
The cubic $X^3+X^2-9X+1$ is irreducible. Its three real roots lie respectively between
$-4$ and $-3$, between zero and one, and between two and three. Its discriminant is
$2804=4\cdot701$ and its splitting group is the full symmetric group on three letters.
Its unique quadratic subfield is generated by a square root of $701$.

Write $a<b<c$ for the roots and let
$M=\begin{pmatrix}3&9&9&9\\3&a&b&c\\3&b&c&a\\3&c&a&b\end{pmatrix}$. Then
$MM^{\mathsf T}=\operatorname{diag}(252,28,28,28)$. The determinant of $M$ is $+2352$, not the
Vandermonde determinant; its inverse is $M^{\mathsf T}\operatorname{diag}(252,28,28,28)^{-1}$. In
any cubic root field the powers of the root generate the full ring of integers. Two is totally
ramified: the ideal generated by two and the root minus one is the unique prime containing two, and
its cube is the ideal generated by two. For this last statement the field is assumed to be generated
by the chosen root. No root counts, index or local ramification data are assumed.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
version 5.10, Exercise A-55(a–c), p. 127, and Example 4.7, pp. 49–50. The quadratic
subfield and the assertions about the integral order and ramification are deductions. -/
public theorem orthogonal_root_matrix_and_quadratic_resolvent :
    let f := (X ^ 3 + X ^ 2 - 9 * X + 1 : ℚ[X])
    let K := f.SplittingField
    let v {R : Type} [CommRing R] (x : R) := x ^ 3 + x ^ 2 - 9 * x + 1
    Irreducible f ∧
      (((⟨1, 1, -9, 1⟩ : Cubic ℤ).discr) = 2804) ∧
        Nonempty ((K ≃ₐ[ℚ] K) ≃* Equiv.Perm (Fin 3)) ∧
          (∃ d : K,
              d ^ 2 = 701 ∧
                ∀ L : IntermediateField ℚ K, Module.finrank ℚ L = 2 ↔ L = ℚ⟮d⟯) ∧
            (∃ a b c : ℝ,
                (-4 < a ∧ a < -3) ∧
                  (0 < b ∧ b < 1) ∧ (2 < c ∧ c < 3) ∧ v a = 0 ∧ v b = 0 ∧ v c = 0) ∧
              (∀ a b c : ℝ,
                  v a = 0 →
                    v b = 0 →
                      v c = 0 →
                        a ≠ b →
                          b ≠ c →
                            a ≠ c →
                              let M := !![3, 9, 9, 9; 3, a, b, c; 3, b, c, a; 3, c, a, b]
                              let D := Matrix.diagonal (![252, 28, 28, 28] : Fin 4 → ℝ)
                              M * M.transpose = D ∧
                                M.det = 2352 ∧ M⁻¹ = M.transpose * D⁻¹) ∧
                (∀ (F : Type) [Field F] [NumberField F] (a : F),
                  v a = 0 →
                    Algebra.adjoin ℚ { a } = ⊤ →
                      ∃ z : 𝓞 F,
                        (z : F) = a ∧
                          Algebra.adjoin ℤ { z } = ⊤ ∧
                            let I := Ideal.span ({ 2 } : Set (𝓞 F))
                            let P := I ⊔ Ideal.span {z - 1}
                            P ^ 3 = I ∧
                              P.IsMaximal ∧
                                ∀ Q : Ideal (𝓞 F), Q.IsPrime → (2 : 𝓞 F) ∈ Q → Q = P) := by
  intro f K v; obtain ⟨gal, quad⟩ := groupCalc
  refine ⟨irreduc, by decide, gal, quad, intervals, ?_, ?_⟩
  · intro a b c av bv cv ab bc ac; obtain ⟨s, q, _⟩ := vieta av bv cv ab bc ac
    exact matrixData s q
  · intro F _ _ a h gen; obtain ⟨z, eq, top⟩ := rootOrder a h gen
    exact
      ⟨z, eq, top,
        ramification z top
          (by apply RingOfIntegers.ext; change value (z : F) = 0; rwa [eq])⟩


end Polynomial

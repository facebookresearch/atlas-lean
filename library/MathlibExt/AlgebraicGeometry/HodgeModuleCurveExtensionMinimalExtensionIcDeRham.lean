/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension
import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtensionMinimalExtensionNoBoundaryQuotient
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The de Rham complex of the minimal extension

For unipotent rational monodromy `(T - 1)^b = 0` with `b > 0`, the formal de Rham complex
`M → M` of the minimal extension `M`, with differential the connection, is quasi-isomorphic
to the kernel of the logarithm of the complex deck operator placed in degree zero. The
comparison map sends a vector of that kernel to its constant Laurent series in the fixed
coordinates.

Along the way, the minimal extension is identified with the Laurent vectors whose polar
coefficients lie in the image of the residue.

Sources: M. Saito, *Modules de Hodge polarisables*, Publ. RIMS 24 (1988), §3.2
(not read; unverified); C. Schnell, https://arxiv.org/abs/1405.3096, §18, Parts 1 and 2
(not read; unverified).
-/

noncomputable section

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures
open MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

namespace MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V} {r : ℕ}
  {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}

/-- The Laurent coefficients of index `n`, read through the fixed coordinates. -/
private def coeffVec (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (n : ℤ) :
    (Fin r → LocalMeromorphicSeries) →ₗ[ℂ] C.complexSpace :=
  e.symm.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).symm.toLinearMap.comp
      ({ toFun := fun v i ↦ (v i).coeff n
         map_add' := by intro v u; ext i; simp
         map_smul' := by intro c v; ext i; simp } :
        (Fin r → LocalMeromorphicSeries) →ₗ[ℂ] (Fin r → ℂ)))

private theorem coeffVec_apply (n : ℤ) (v : Fin r → LocalMeromorphicSeries) (i : Fin r) :
    e (coeffVec e n v) i = (v i).coeff n := by
  simp only [coeffVec, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

private theorem ext_coeffVec {v u : Fin r → LocalMeromorphicSeries}
    (h : ∀ n, coeffVec e n v = coeffVec e n u) : v = u := by
  funext i
  ext n
  rw [← coeffVec_apply (e := e), ← coeffVec_apply (e := e), h]

/-- The constant vector `x` multiplied by `t^n`, in the fixed coordinates. -/
private def monomial (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (n : ℤ) :
    C.complexSpace →ₗ[ℂ] (Fin r → LocalMeromorphicSeries) where
  toFun x i := HahnSeries.single n (e x i)
  map_add' x y := by funext i; simp
  map_smul' c x := by
    funext i
    ext m
    by_cases hm : m = n <;> simp [hm]

private theorem coeffVec_monomial (m n : ℤ) (x : C.complexSpace) :
    coeffVec e m (monomial e n x) = if m = n then x else 0 := by
  apply e.injective
  ext i
  rw [coeffVec_apply]
  simp only [monomial, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem monomial_zero_mem (x : C.complexSpace) :
    monomial e 0 x ∈ deligneLattice r := by
  refine ⟨fun i ↦ PowerSeries.C (e x i), ?_⟩
  funext i
  simp [latticeEmbedding, monomial, HahnSeries.ofPowerSeries_C]

private theorem lattice_le_minimal (H : PolarizedPeriodVariation C e w) (b : ℕ) :
    deligneLattice r ≤ minimalModule C e H b :=
  le_sInf fun _ hP ↦ hP.1

variable (H : PolarizedPeriodVariation C e w) (b : ℕ)

/-- The residue `log T / 2πi` as an endomorphism of the fiber. -/
private def residue : Module.End ℂ C.complexSpace :=
  ((2 * Real.pi * Complex.I)⁻¹ : ℂ) • truncatedComplexLog C e H b

private theorem residue_sum (x : C.complexSpace) (i : Fin r) :
    ∑ j : Fin r, residueMatrix C e H b i j * e x j = e (residue H b x) i := by
  classical
  have hx : x = ∑ j : Fin r, e x j • e.symm (EuclideanSpace.single j 1) := by
    apply e.injective
    simpa only [map_sum, map_smul, LinearEquiv.apply_symm_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin r) ℂ).sum_repr (e x)).symm
  conv_rhs => rw [hx]
  simp only [residue, LinearMap.smul_apply, map_sum, map_smul, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, residueMatrix, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem coeffVec_connection (n : ℤ) (v : Fin r → LocalMeromorphicSeries) :
    coeffVec e n (formalConnection C e H b v) =
      ((n + 1 : ℤ) : ℂ) • coeffVec e (n + 1) v + residue H b (coeffVec e (n + 1) v) := by
  apply e.injective
  ext i
  have hX : (algebraMap LocalPowerSeries LocalMeromorphicSeries PowerSeries.X)⁻¹ =
      HahnSeries.single (-1) 1 := by
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [coeffVec_apply, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, coeffVec_apply,
    ← residue_sum, smul_eq_mul]
  simp only [formalConnection, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_add,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul, hX, HahnSeries.coeff_single_mul, sub_neg_eq_add,
    one_mul, HahnSeries.coeff_sum, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, coeffVec_apply]

/-- The fiber endomorphism `m + residue`, by which the connection acts on coefficients. -/
private def shift (m : ℤ) : Module.End ℂ C.complexSpace :=
  (m : ℂ) • (1 : Module.End ℂ C.complexSpace) + residue H b

private theorem shift_apply (m : ℤ) (x : C.complexSpace) :
    shift H b m x = (m : ℂ) • x + residue H b x := by
  simp [shift]

private theorem shift_residue (m : ℤ) (x : C.complexSpace) :
    shift H b m (residue H b x) = residue H b (shift H b m x) := by
  simp [shift_apply, map_add, map_smul]

private theorem shift_isUnit (hN : IsNilpotent (residue H b)) {m : ℤ} (hm : m ≠ 0) :
    IsUnit (shift H b m) := by
  have hu : IsUnit ((m : ℂ) • (1 : Module.End ℂ C.complexSpace)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hm)).map _
  exact hN.isUnit_add_left_of_commute hu ((Commute.one_right _).smul_right _)

private theorem shift_injective (hN : IsNilpotent (residue H b)) {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (shift H b m) :=
  ((Module.End.isUnit_iff _).mp (shift_isUnit H b hN hm)).1

private theorem shift_inverse_apply (hN : IsNilpotent (residue H b)) {m : ℤ} (hm : m ≠ 0)
    (x : C.complexSpace) : shift H b m (Ring.inverse (shift H b m) x) = x := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (shift_isUnit H b hN hm),
    one_apply_eq_self]

private theorem inverse_mem_range (hN : IsNilpotent (residue H b)) {m : ℤ} (hm : m ≠ 0)
    {x : C.complexSpace} (hx : x ∈ LinearMap.range (residue H b)) :
    Ring.inverse (shift H b m) x ∈ LinearMap.range (residue H b) := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨Ring.inverse (shift H b m) y, shift_injective H b hN hm ?_⟩
  rw [shift_residue, shift_inverse_apply H b hN hm, shift_inverse_apply H b hN hm]

private theorem connection_monomial (n : ℤ) (x : C.complexSpace) :
    formalConnection C e H b (monomial e n x) = monomial e (n - 1) (shift H b n x) := by
  apply ext_coeffVec (e := e)
  intro m
  rw [coeffVec_connection, coeffVec_monomial, coeffVec_monomial]
  by_cases hm : m = n - 1
  · subst hm
    simp [shift_apply]
  · rw [ite_eq_right (by omega), ite_eq_right hm]
    simp

/-- A Laurent series with no polar terms keeps none after multiplication by a power series. -/
private theorem coeff_mul_eq_zero (a : LocalPowerSeries) {x : LocalMeromorphicSeries}
    (hx : ∀ k < 0, x.coeff k = 0) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ a * x).coeff n = 0 := by
  have hx' : x = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k ↦ x.coeff k) := by
    ext k
    rw [PowerSeries.coeff_coe]
    split_ifs with hk
    · exact hx k hk
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega
  rw [hx', ← map_mul, PowerSeries.coeff_coe, ite_eq_left hn]

/-- Multiplication by a power series keeps the polar coefficients in a fixed subspace. -/
private theorem coeffVec_smul_mem (W : Submodule ℂ C.complexSpace) (a : LocalPowerSeries)
    {v : Fin r → LocalMeromorphicSeries} (hv : ∀ n < 0, coeffVec e n v ∈ W) {n : ℤ}
    (hn : n < 0) : coeffVec e n (a • v) ∈ W := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let c : Fin r → ℂ := fun i ↦ φ (e.symm (EuclideanSpace.single i 1))
  let L : (Fin r → LocalMeromorphicSeries) → LocalMeromorphicSeries :=
    fun u ↦ ∑ i, algebraMap ℂ LocalMeromorphicSeries (c i) * u i
  have hL (k : ℤ) (u : Fin r → LocalMeromorphicSeries) : φ (coeffVec e k u) = (L u).coeff k := by
    have hu : coeffVec e k u = ∑ i : Fin r, (u i).coeff k • e.symm (EuclideanSpace.single i 1) := by
      apply e.injective
      ext j
      simp [coeffVec_apply, Pi.single_apply]
    simp only [hu, map_sum, map_smul, smul_eq_mul, L, HahnSeries.coeff_sum,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, c]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsmul : L (a • v) = HahnSeries.ofPowerSeries ℤ ℂ a * L v := by
    simp only [L, Finset.mul_sum, Pi.smul_apply, Algebra.smul_def, LaurentSeries.coe_algebraMap]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  rw [hL, hsmul]
  refine coeff_mul_eq_zero a (fun k hk ↦ ?_) hn
  rw [← hL]
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mpr (hv k hk) φ hφ

/-- The Laurent vectors whose polar coefficients lie in the image of the residue. -/
private def poleModule : Submodule LocalPowerSeries (Fin r → LocalMeromorphicSeries) where
  carrier := {v | ∀ n < 0, coeffVec e n v ∈ LinearMap.range (residue H b)}
  zero_mem' := by intro n _; simp
  add_mem' := by
    intro v u hv hu n hn
    rw [map_add]
    exact add_mem (hv n hn) (hu n hn)
  smul_mem' := by
    intro a v hv n hn
    exact coeffVec_smul_mem _ a hv hn

private theorem minimal_le_pole : minimalModule C e H b ≤ poleModule H b := by
  apply sInf_le
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, rfl⟩ n hn
    have h0 : coeffVec e n (latticeEmbedding r q) = 0 := by
      apply e.injective
      ext i
      rw [coeffVec_apply]
      simp [latticeEmbedding, PowerSeries.coeff_coe, hn]
    rw [h0]
    exact Submodule.zero_mem _
  · intro v hv n hn
    rw [coeffVec_connection]
    refine add_mem ?_ (LinearMap.mem_range_self _ _)
    by_cases h : n + 1 < 0
    · exact Submodule.smul_mem _ _ (hv (n + 1) h)
    · rw [show n + 1 = 0 by omega, Int.cast_zero, zero_smul]
      exact Submodule.zero_mem _

private theorem monomial_mem (hN : IsNilpotent (residue H b)) (k : ℕ) :
    ∀ x ∈ LinearMap.range (residue H b),
      monomial e (-((k : ℤ) + 1)) x ∈ minimalModule C e H b := by
  induction k with
  | zero =>
    rintro _ ⟨z, rfl⟩
    have h := connection_mem_minimal C e H b (lattice_le_minimal H b (monomial_zero_mem (e := e) z))
    rw [connection_monomial] at h
    simpa [shift_apply] using h
  | succ k ih =>
    intro x hx
    have hn : -((k : ℤ) + 1) ≠ 0 := by omega
    have h := connection_mem_minimal C e H b (ih _ (inverse_mem_range H b hN hn hx))
    rw [connection_monomial, shift_inverse_apply H b hN hn] at h
    convert h using 3
    push_cast
    ring

private theorem mem_minimal_of_pole (hN : IsNilpotent (residue H b)) (K : ℕ) :
    ∀ v : Fin r → LocalMeromorphicSeries, (∀ n < -(K : ℤ), coeffVec e n v = 0) →
      (∀ n < 0, coeffVec e n v ∈ LinearMap.range (residue H b)) →
        v ∈ minimalModule C e H b := by
  induction K with
  | zero =>
    intro v h _
    apply lattice_le_minimal H b
    refine ⟨fun i ↦ PowerSeries.mk fun k ↦ (v i).coeff k, ?_⟩
    funext i
    ext k
    simp only [latticeEmbedding, LinearMap.coe_mk, AddHom.coe_mk, LaurentSeries.coe_algebraMap]
    rw [PowerSeries.coeff_coe]
    split_ifs with hk
    · rw [← coeffVec_apply (e := e), h k (by omega), map_zero]
      rfl
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega
  | succ K ih =>
    intro v h hpole
    let c := coeffVec e (-((K : ℤ) + 1)) v
    have hc : c ∈ LinearMap.range (residue H b) := hpole _ (by omega)
    have hv : v = (v - monomial e (-((K : ℤ) + 1)) c) + monomial e (-((K : ℤ) + 1)) c := by
      abel
    rw [hv]
    refine add_mem (ih _ (fun n hn ↦ ?_) (fun n hn ↦ ?_)) (monomial_mem H b hN K c hc)
    · rw [map_sub, coeffVec_monomial]
      by_cases hnK : n = -((K : ℤ) + 1)
      · rw [ite_eq_left hnK, hnK, sub_self]
      · rw [ite_eq_right hnK, h n (by push_cast; omega), sub_zero]
    · rw [map_sub, coeffVec_monomial]
      refine sub_mem (hpole n hn) ?_
      split_ifs
      · exact hc
      · exact Submodule.zero_mem _

private theorem exists_pole_bound (v : Fin r → LocalMeromorphicSeries) :
    ∃ K : ℕ, ∀ n < -(K : ℤ), coeffVec e n v = 0 := by
  refine ⟨∑ i, (v i).order.natAbs, fun n hn ↦ ?_⟩
  apply e.injective
  ext i
  rw [coeffVec_apply, map_zero, PiLp.zero_apply]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  have hi : (v i).order.natAbs ≤ ∑ j, (v j).order.natAbs :=
    Finset.single_le_sum (f := fun j ↦ (v j).order.natAbs) (fun j _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  omega

private theorem connection_eq_zero (hN : IsNilpotent (residue H b))
    {v : Fin r → LocalMeromorphicSeries} (hv : formalConnection C e H b v = 0) :
    residue H b (coeffVec e 0 v) = 0 ∧ v = monomial e 0 (coeffVec e 0 v) := by
  have h (n : ℤ) := congrArg (coeffVec e n) hv
  simp only [coeffVec_connection, map_zero] at h
  refine ⟨by simpa using h (-1), ext_coeffVec (e := e) fun m ↦ ?_⟩
  rw [coeffVec_monomial]
  split_ifs with hm
  · rw [hm]
  · apply shift_injective H b hN hm
    have hm1 := h (m - 1)
    rw [sub_add_cancel] at hm1
    rw [shift_apply, hm1, map_zero]

private theorem exists_connection_eq (hN : IsNilpotent (residue H b))
    {u : Fin r → LocalMeromorphicSeries} (hu : u ∈ minimalModule C e H b) :
    ∃ v ∈ minimalModule C e H b, formalConnection C e H b v = u := by
  classical
  have hpole := minimal_le_pole H b hu
  obtain ⟨y, hy⟩ := hpole (-1) (by norm_num)
  obtain ⟨K, hK⟩ := exists_pole_bound (e := e) u
  let f : ℤ → C.complexSpace := fun m ↦
    if m = 0 then y else Ring.inverse (shift H b m) (coeffVec e (m - 1) u)
  have hf : ∀ m < -(K : ℤ), f m = 0 := by
    intro m hm
    simp only [f, ite_eq_right (show m ≠ 0 by omega), hK (m - 1) (by omega), map_zero]
  let v : Fin r → LocalMeromorphicSeries := fun i ↦
    HahnSeries.ofSuppBddBelow (fun m ↦ e (f m) i) ⟨-(K : ℤ), fun m hm ↦ by
      by_contra hlt
      exact hm (by simp [hf m (lt_of_not_ge hlt)])⟩
  have hv (m : ℤ) : coeffVec e m v = f m := by
    apply e.injective
    ext i
    rw [coeffVec_apply]
    rfl
  have hshift (m : ℤ) : shift H b m (f m) = coeffVec e (m - 1) u := by
    by_cases hm : m = 0
    · subst hm
      simpa [f, shift_apply] using hy
    · simp only [f, ite_eq_right hm]
      exact shift_inverse_apply H b hN hm _
  refine ⟨v, mem_minimal_of_pole H b hN K v (fun n hn ↦ by rw [hv]; exact hf n hn)
    (fun n hn ↦ ?_), ext_coeffVec (e := e) fun m ↦ ?_⟩
  · rw [hv]
    simp only [f, ite_eq_right (show n ≠ 0 by omega)]
    exact inverse_mem_range H b hN (by omega) (hpole (n - 1) (by omega))
  · rw [coeffVec_connection, hv, ← shift_apply, hshift, add_sub_cancel_right]

/-- The constant Laurent series of the vectors killed by the logarithm, as sections of the
minimal extension. -/
private def constantMap :
    LinearMap.ker (truncatedComplexLog C e H b) →ₗ[ℂ] minimalComplexModule C e H b where
  toFun x := ⟨monomial e 0 x.1, lattice_le_minimal H b (monomial_zero_mem x.1)⟩
  map_add' x y := by ext1; simp
  map_smul' c x := by ext1; simp

private theorem constantMap_injective : Function.Injective (constantMap H b) := by
  intro x y hxy
  have h := congrArg (fun z : minimalComplexModule C e H b ↦ coeffVec e 0 z.1) hxy
  simp only [constantMap, LinearMap.coe_mk, AddHom.coe_mk, coeffVec_monomial, ↓reduceIte] at h
  exact Subtype.ext h

private theorem residue_eq_zero_iff (x : C.complexSpace) :
    residue H b x = 0 ↔ truncatedComplexLog C e H b x = 0 := by
  simp [residue]

private theorem connection_constantMap (x : LinearMap.ker (truncatedComplexLog C e H b)) :
    minimalConnection C e H b (constantMap H b x) = 0 := by
  ext1
  change formalConnection C e H b (monomial e 0 x.1) = 0
  rw [connection_monomial, shift_apply, (residue_eq_zero_iff H b x.1).mpr x.2]
  simp

private theorem minimalDeRhamComplex_d :
    (minimalDeRhamComplex C e H b).d 0 1 = ModuleCat.ofHom (minimalConnection C e H b) :=
  rfl

/-- The kernel of the truncated logarithm, as a complex vector space. -/
private abbrev kernelObj : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (LinearMap.ker (truncatedComplexLog C e H b))

/-- `constantMap` as a morphism into the degree-zero term of the de Rham complex. -/
private def constantHom : kernelObj H b ⟶ (minimalDeRhamComplex C e H b).X 0 :=
  ModuleCat.ofHom (constantMap H b)

/-- The comparison from the kernel of the logarithm, placed in degree zero, to the de Rham
complex of the minimal extension, given by constant Laurent series. -/
private def comparison :
    (HomologicalComplex.single _ (ComplexShape.up ℕ) 0).obj (kernelObj H b) ⟶
      minimalDeRhamComplex C e H b :=
  HomologicalComplex.mkHomFromSingle (constantHom H b) (by
    rintro _ rfl
    rw [show (0 : ℕ) + 1 = 1 from rfl, minimalDeRhamComplex_d]
    ext x
    exact connection_constantMap H b x)

private theorem comparison_f_zero :
    (comparison H b).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (kernelObj H b)).hom ≫
        constantHom H b := by
  rw [comparison, HomologicalComplex.mkHomFromSingle_f]

private theorem comparison_f :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (kernelObj H b)).inv ≫
      (comparison H b).f 0 = constantHom H b := by
  rw [comparison_f_zero, Iso.inv_hom_id_assoc]

private theorem comparison_quasiIso (hN : IsNilpotent (residue H b)) :
    QuasiIso (comparison H b) := by
  rw [quasiIso_iff]
  intro n
  rcases n with _ | _ | n
  · rw [quasiIsoAt_iff' _ 0 0 1 CochainComplex.prev_nat_zero (by simp),
      ShortComplex.quasiIso_iff_of_zeros]
    · refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        change (minimalDeRhamComplex C e H b).d 0 1 x = 0 at hx
        rw [minimalDeRhamComplex_d] at hx
        obtain ⟨h1, h2⟩ := connection_eq_zero H b hN (congrArg Subtype.val hx)
        let a : kernelObj H b := ⟨coeffVec e 0 x.1, (residue_eq_zero_iff H b _).mp h1⟩
        refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (kernelObj H b)).inv a,
          ?_⟩
        change (comparison H b).f 0
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (kernelObj H b)).inv a) = x
        rw [← ConcreteCategory.comp_apply, comparison_f]
        exact Subtype.ext h2.symm
      · change Mono ((comparison H b).f 0)
        have : Mono (constantHom H b) :=
          (ModuleCat.mono_iff_injective (constantHom H b)).mpr (constantMap_injective H b)
        rw [comparison_f_zero]
        infer_instance
    · change ((HomologicalComplex.single _ (ComplexShape.up ℕ) 0).obj (kernelObj H b)).d 0 0 = 0
      exact HomologicalComplex.shape _ 0 0 (by simp)
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (kernelObj H b) 1
        one_ne_zero).eq_of_tgt _ _
    · change (minimalDeRhamComplex C e H b).d 0 0 = 0
      exact HomologicalComplex.shape _ 0 0 (by simp)
  · rw [quasiIsoAt_iff_exactAt _ _ (HomologicalComplex.exactAt_single_obj _ _ _ _ (by simp)),
      HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    obtain ⟨u, hu, hconn⟩ := exists_connection_eq H b hN x.2
    refine ⟨⟨u, hu⟩, ?_⟩
    change (minimalDeRhamComplex C e H b).d 0 1 ⟨u, hu⟩ = x
    rw [minimalDeRhamComplex_d]
    exact Subtype.ext hconn
  · rw [quasiIsoAt_iff_exactAt _ _ (HomologicalComplex.exactAt_single_obj _ _ _ _ (by simp))]
    exact ShortComplex.exact_of_isZero_X₂ _ (Limits.isZero_zero (ModuleCat.{0} ℂ))

end MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

namespace WantedExt.AlgebraicGeometry.HodgeModuleCurveExtensionWanted

-- The name and `[FiniteDimensional ℚ V]` are kept only to match the wanted statement; the
-- coordinates `e` already make the complex fiber finite-dimensional.
/-- The local minimal-extension de Rham complex realizes the IC boundary
stalk: its unshifted degree-zero cohomology is exactly the horizontal
invariant kernel, and higher cohomology vanishes. The normalization fixes
the comparison to the actual constant Laurent series of those invariants. -/
@[nolint unusedArguments defsWithUnderscore]
public def minimal_extension_ic_deRham
    (V : ModuleCat.{0} ℚ) [FiniteDimensional ℚ V]
    (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) :
    {η : (HomologicalComplex.single _ (ComplexShape.up ℕ) 0).obj
        (ModuleCat.of ℂ (LinearMap.ker (truncatedComplexLog C e H b))) ⟶
          minimalDeRhamComplex C e H b //
      QuasiIso η ∧ ∀ v : LinearMap.ker (truncatedComplexLog C e H b), ∀ i : Fin r,
        (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
          (ModuleCat.of ℂ (LinearMap.ker (truncatedComplexLog C e H b)))).inv ≫ η.f 0) v).1 i =
            algebraMap ℂ LocalMeromorphicSeries (e v.1 i)} :=
  ⟨comparison H b,
    comparison_quasiIso H b ((log_nilpotent V C r e w H b hb hT).smul _),
    fun v i ↦ by
      rw [comparison_f]
      change HahnSeries.single 0 (e v.1 i) = _
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]⟩

end WantedExt.AlgebraicGeometry.HodgeModuleCurveExtensionWanted

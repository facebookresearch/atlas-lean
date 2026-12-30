/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.KummerDedekind
import Mathlib.Tactic

/-! # The polynomial normalization at a purely inseparable residue prime -/

namespace MetaMathlibExt
open Polynomial Algebra Ideal
open scoped Pointwise
private noncomputable abbrev deform {F : Type*} [Field F] (p : ℕ) (a : F) : F[X][X] :=
  X ^ p - (C ((X : F[X]) ^ (p - 1)) * X + C (C a))

private lemma monicDeform {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) (a : F) :
    (deform p a).Monic := by apply monic_X_pow_sub; have H := hp.one_lt; compute_degree!

private lemma irredDeform {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) {a : F}
    (ha : ∀ b, b ^ p ≠ a) : Irreducible (deform p a) := by
  apply Monic.irreducible_of_irreducible_map (evalRingHom (0 : F)) _ (monicDeform hp a);
  have H : p - 1 ≠ 0 := by have := hp.one_lt; omega
  simpa [deform, H] using irreducible_X_pow_sub_C_of_prime hp ha

private lemma specialPrime {F L : Type*} [Field F] [Field L] [Algebra F[X] L]
    [FaithfulSMul F[X] L] {p : ℕ} (hp : p.Prime) {a : F} (ha : ∀ b, b ^ p ≠ a) (α : L)
    (Iα : IsIntegral F[X] α) (M : minpoly F[X] α = deform p a) :
    (span {algebraMap F[X] (Algebra.adjoin F[X] { α }) X}).IsPrime := by
  classical
  let B := Algebra.adjoin F[X] { α }; let I : Ideal F[X] := span { X };
  let pb := Algebra.adjoin.powerBasis' Iα
  have eI : I = span {X - C (0 : F)} := by simp [I]
  let c : F[X] ⧸ I ≃+* F :=
    (Ideal.quotEquivOfEq eI).trans (Polynomial.quotientSpanXSubCAlgEquiv 0).toRingEquiv
  have cX : c (Ideal.Quotient.mk I X) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton X)),
      map_zero]
  have ca : c (Ideal.Quotient.mk I (C a)) = a := by
    change
      Polynomial.quotientSpanXSubCAlgEquiv 0
          ((Ideal.quotEquivOfEq eI) (Ideal.Quotient.mk I (C a))) =
        _;
    rw [Ideal.quotEquivOfEq_mk];
    exact (Polynomial.quotientSpanXSubCAlgEquiv_mk (0 : F) (C a)).trans (eval_C ..)
  have H : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have Q : ((minpoly F[X] pb.gen).map (Ideal.Quotient.mk I)).map c = X ^ p - C a := by
    rw [← Algebra.adjoin.powerBasis'_minpoly_gen Iα, M]; simp [deform, cX, ca, H]
  let e := pb.quotientEquivQuotientMinpolyMap I
  let _ : CommRing ((F[X] ⧸ I)[X]) := inferInstance
  let v :=
    Ideal.quotientEquiv (span {(minpoly F[X] pb.gen).map (Ideal.Quotient.mk I)})
      (span {X ^ p - C a}) (Polynomial.mapEquiv c)
      (by
        simp only [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom,
          Polynomial.mapEquiv_apply];
        exact congrArg (fun z : F[X] ↦ span { z }) Q.symm)
  let _ : Fact (Irreducible (X ^ p - C a)) := ⟨irreducible_X_pow_sub_C_of_prime hp ha⟩
  have f : IsField (F[X] ⧸ span {X ^ p - C a}) := Field.toIsField (AdjoinRoot (X ^ p - C a))
  have prime :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      ((e.toRingEquiv.trans v).toMulEquiv.isField f)
  simpa [I, Ideal.map_span] using prime.isPrime

private lemma descend {A L : Type*} [CommRing A] [Field L] [Algebra A L] (B : Subalgebra A L)
    (u : A) (hu : algebraMap A L u ≠ 0) (P : (span {algebraMap A B u}).IsPrime) {y : L}
    (hy : IsIntegral A y) (h : algebraMap A L u * y ∈ B) : y ∈ B := by
  let c := algebraMap A B u; let I := span ({ c } : Set B); let v : B := ⟨_, h⟩;
  let π := Ideal.Quotient.mk I
  let _ : I.IsPrime := P
  have πc : π c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (Set.mem_singleton _))
  obtain ⟨f, F, E⟩ := hy;
  have V : aeval v (f.scaleRoots u) = 0 := by
    apply Subtype.val_injective;
    change algebraMap B L ((aeval v) _) = algebraMap B L 0;
    rw [← aeval_algebraMap_apply, map_zero]; exact Polynomial.scaleRoots_aeval_eq_zero E
  let ρ := π.comp (algebraMap A B)
  have W : eval₂ ρ (π v) (f.scaleRoots u) = 0 := by
    rw [← Polynomial.hom_eval₂];
    simpa [aeval_def] using congrArg π V
  have Ju : ρ u = 0 := πc
  rw [← eval_map, map_scaleRoots _ _ _ (by rw [F.leadingCoeff, map_one]; exact one_ne_zero),
    Ju, scaleRoots_zero, (F.map _).leadingCoeff, one_smul, eval_pow, eval_X] at W
  have H := Ideal.Quotient.eq_zero_iff_mem.mp (show π v = 0 from eq_zero_of_pow_eq_zero W)
  obtain ⟨b, D⟩ := Ideal.mem_span_singleton.mp H;
  have D' : algebraMap A L u * y = algebraMap A L u * (b : L) := congrArg Subtype.val D
  rw [mul_left_cancel₀ hu D']; exact b.prop

private lemma descendPow {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (B : Subalgebra A L) (u : A) (hu : algebraMap A L u ≠ 0)
    (P : (span {algebraMap A B u}).IsPrime) (n : ℕ) {y : L} (hy : IsIntegral A y)
    (h : (algebraMap A L u) ^ n * y ∈ B) : y ∈ B := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih; apply descend B u hu P ((isIntegral_algebraMap.pow n).mul hy);
    simpa [pow_succ', mul_assoc] using h

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F[X] K] [IsFractionRing F[X] K]
variable [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
private lemma dataAS {p : ℕ} [CharP F p] [CharP K p] (hp : p.Prime) {a : F}
    (ha : ∀ b, b ^ p ≠ a) (α : L) (E : aeval α (deform p a) = 0) (G : K[α] = ⊤) :
    IsIntegral F[X] α ∧
      minpoly F[X] α = deform p a ∧
        Module.Finite K L ∧
          Algebra.IsSeparable K L ∧
            (minpoly K α).natDegree = p ∧
              derivative (minpoly K α) = -C ((algebraMap F[X] K X) ^ (p - 1)) := by
  let f := deform p a; let ι := algebraMap F[X] K
  have m := monicDeform hp a; have I : IsIntegral F[X] α := ⟨f, m, E⟩
  have ir :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := K) m).mp
      (irredDeform hp ha)
  have M :=
    minpoly.eq_of_irreducible_of_monic ir
      (show aeval α (f.map ι) = 0 by rw [aeval_map_algebraMap]; exact E) (m.map _)
  have M' : minpoly F[X] α = f := by
    apply Polynomial.map_injective ι (IsFractionRing.injective _ _);
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' K I).symm.trans M.symm
  have D : derivative (minpoly K α) = -C (ι X ^ (p - 1)) := by
    rw [← M];
    simp only [deform, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_pow, derivative_sub,
      derivative_add, derivative_mul, derivative_X_pow, derivative_C, derivative_X,
      CharP.cast_eq_zero K p, C_0, zero_mul, mul_one, add_zero, zero_sub];
    rw [← C_pow, derivative_C, zero_mul, zero_add, C_pow]
  have N : (minpoly K α).natDegree = p := by
    rw [← M, m.natDegree_map]; dsimp [deform];
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]; rw [natDegree_X_pow];
    have H := hp.one_lt; compute_degree!
  have u : ι X ≠ 0 := fun h ↦
    X_ne_zero ((IsFractionRing.injective F[X] K) (h.trans (map_zero _).symm))
  have sep : IsSeparable K α :=
    (Polynomial.separable_iff_derivative_ne_zero (M ▸ ir)).mpr
      (by rw [D]; exact neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr (pow_ne_zero _ u)))
  refine ⟨I, M', (PowerBasis.ofAdjoinEqTop (I.tower_top (A := K)) G).finite, ?_, N, D⟩
  apply (separableClosure.eq_top_iff K L).mp; apply top_unique; intro x _;
  change x ∈ (separableClosure K L).toSubalgebra;
  apply
    (Algebra.adjoin_le (S := (separableClosure K L).toSubalgebra)
      (Set.singleton_subset_iff.mpr (mem_separableClosure_iff.mpr sep)));
  rw [G]; trivial

private lemma tracePowers [FiniteDimensional K L] [Algebra.IsSeparable K L] {p : ℕ}
    (hp : p.Prime) (α : L) (G : K[α] = ⊤) (N : (minpoly K α).natDegree = p) {d : K}
    (hd : d ≠ 0) (D : derivative (minpoly K α) = C d) (j : ℕ) (hj : j < p) :
    (Algebra.trace K L) (α ^ j) = if j = p - 1 then d else 0 := by
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := K) α) G
  have X : pb.gen = α := rfl; have dim : pb.dim = p := pb.natDegree_minpoly.symm.trans (X ▸ N)
  let i : Fin pb.dim := ⟨p - 1, by rw [dim]; have := hp.pos; omega⟩;
  let l : Fin pb.dim := ⟨j, dim.symm ▸ hj⟩
  have v := pb.basis.trace_mul_traceDual l i;
  rw [Module.Basis.traceDual_powerBasis_eq, pb.basis_eq_pow, X, D, aeval_C] at v
  have I := Algebra.IsIntegral.isIntegral (R := K) α;
  have C' : (minpolyDiv K α).coeff (p - 1) = (1 : L) := by
    rw [← N, ← (natDegree_minpolyDiv (R := K) (x := α)), coeff_natDegree];
    exact (minpolyDiv_monic I).leadingCoeff
  change
    trace K L (α ^ j * (((minpolyDiv K α).coeff (p - 1)) / algebraMap K L d)) =
      (if l = i then 1 else 0) at v
  rw [C', one_div, ← map_inv₀, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul] at v
  have eq : (l = i) ↔ j = p - 1 := Fin.ext_iff
  by_cases h : j = p - 1
  · rw [ite_eq_left (eq.mpr h)] at v; rw [ite_eq_left h]; field_simp [hd] at v; exact v
  · rw [ite_eq_right (fun t ↦ h (eq.mp t))] at v; rw [ite_eq_right h];
    exact (mul_eq_zero.mp v).resolve_left (inv_ne_zero hd)

private lemma fullResult {p : ℕ} [CharP F p] [CharP K p] (hp : p.Prime) {a : F}
    (ha : ∀ b, b ^ p ≠ a) (α : L) (E : aeval α (deform p a) = 0) (G : K[α] = ⊤) :
    let u := algebraMap F[X] K X;
    let w := algebraMap F[X] L X;
    let B := F[X][α];
    let V := B.toSubmodule
    integralClosure F[X] L = B ∧
      (Algebra.traceForm K L).dualSubmodule V = w ^ (-((p - 1 : ℕ) : ℤ)) • V ∧
        {y : L | ∀ z ∈ (Algebra.traceForm K L).dualSubmodule V, y * z ∈ B} =
            (w ^ (p - 1) • (B : Set L)) ∧
          (∀ j < p, trace K L (α ^ j) = if j = p - 1 then -(u ^ (p - 1)) else 0) ∧
            ∀ j : ℤ,
              (trace K L) '' ((w ^ j) • (B : Set L)) =
                (u ^ (j + ((p - 1 : ℕ) : ℤ))) • Set.range (algebraMap F[X] K) := by
  obtain ⟨I, M, fin, sep, N, D⟩ := dataAS hp ha α E G
  let _ : Module.Finite K L := fin; let _ : Algebra.IsSeparable K L := sep
  let u := algebraMap F[X] K X; let w := algebraMap F[X] L X; let B := F[X][α];
  let V := B.toSubmodule
  have hu : u ≠ 0 := fun h ↦
    X_ne_zero ((IsFractionRing.injective F[X] K) (h.trans (map_zero _).symm))
  have wu : algebraMap K L u = w := (IsScalarTower.algebraMap_apply _ _ _ _).symm
  have hw : w ≠ 0 := wu ▸ (_root_.map_ne_zero (algebraMap K L)).mpr hu
  let _ : FaithfulSMul F[X] L :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr
      (by
        rw [IsScalarTower.algebraMap_eq F[X] K L];
        exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K))
  have hprime := specialPrime hp ha α I M
  have dual : (traceForm K L).dualSubmodule V = (w ^ (p - 1))⁻¹ • V := by
    rw [traceForm_dualSubmodule_adjoin F[X] K G I, D];
    simp only [map_neg, aeval_C, map_pow, inv_neg];
    change -((algebraMap K L u) ^ (p - 1))⁻¹ • V = _; rw [wu]; ext y;
    rw [Submodule.mem_smul_iff_inv_mul_mem (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hw))),
      Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero (pow_ne_zero _ hw)), inv_neg, inv_inv,
      neg_mul, Submodule.neg_mem_iff]
  have W {y : L} : y ∈ (traceForm K L).dualSubmodule V ↔ w ^ (p - 1) * y ∈ B := by
    rw [dual, Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero (pow_ne_zero _ hw)), inv_inv];
    rfl
  have T :=
    tracePowers hp α G N (neg_ne_zero.mpr (pow_ne_zero _ hu)) (D.trans (by rw [map_neg]))
  have norm : integralClosure F[X] L = B := by
    apply le_antisymm _ (adjoin_le_integralClosure I); intro y h
    apply descendPow B X hw hprime (p - 1) h; apply W.mp;
    apply (LinearMap.BilinForm.mem_dualSubmodule _).mpr; intro z Z;
    rw [traceForm_apply, Submodule.mem_one];
    exact
      IsIntegrallyClosed.isIntegral_iff.mp
        (Algebra.isIntegral_trace
          ((show IsIntegral F[X] y from h).mul (adjoin_le_integralClosure I Z)))
  refine ⟨norm, ?_, ?_, T, ?_⟩
  · simpa [zpow_neg] using dual
  · ext y;
    change (∀ z ∈ (traceForm K L).dualSubmodule V, y * z ∈ B) ↔ ∃ b ∈ B, w ^ (p - 1) * b = y
    constructor
    · intro h;
      have Z : (w ^ (p - 1))⁻¹ ∈ (traceForm K L).dualSubmodule V :=
        W.mpr (by rw [mul_inv_cancel₀ (pow_ne_zero _ hw)]; exact B.one_mem)
      exact ⟨_, h _ Z, by field_simp⟩
    · rintro ⟨b, H, rfl⟩ z Z; convert B.mul_mem H (W.mp Z) using 1; ring
  · intro j; ext t; constructor
    · rintro ⟨_, ⟨b, H, rfl⟩, rfl⟩;
      have Z : (w ^ (p - 1))⁻¹ ∈ (traceForm K L).dualSubmodule V :=
        W.mpr (by rw [mul_inv_cancel₀ (pow_ne_zero _ hw)]; exact B.one_mem)
      obtain ⟨c, C'⟩ :=
        Submodule.mem_one.mp ((LinearMap.BilinForm.mem_dualSubmodule _).mp Z b H);
      rw [traceForm_apply, ← wu, ← map_pow, ← map_inv₀, ← Algebra.smul_def, map_smul,
        smul_eq_mul] at C';
      refine ⟨_, ⟨c, rfl⟩, ?_⟩; change _ * _ = trace K L (w ^ j * b);
      rw [← wu, ← map_zpow₀ (algebraMap K L), ← Algebra.smul_def, map_smul, smul_eq_mul, C',
        zpow_add₀ hu, zpow_natCast];
      field_simp
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; let b := -(algebraMap F[X] L c * α ^ (p - 1));
      refine
        ⟨w ^ j * b,
          ⟨b,
            B.neg_mem
              (B.mul_mem (B.algebraMap_mem _)
                (B.pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)),
            rfl⟩,
          ?_⟩;
      dsimp only [b];
      rw [← wu, ← map_zpow₀ (algebraMap K L), ← Algebra.smul_def, map_smul, smul_eq_mul,
        map_neg, IsScalarTower.algebraMap_apply F[X] K L, ← Algebra.smul_def, map_smul,
        smul_eq_mul, T _ (by have := hp.pos; omega), ite_eq_left rfl, zpow_add₀ hu, zpow_natCast];
      ring

/-- **The normalization and the trace ideals at an inseparable residue prime.**

Let $F$ have prime characteristic $p$, let $a$ not be a $p$th power in $F$, and let $u$ be
an indeterminate. In the field generated over $F(u)$ by a root of
$T^p-u^{p-1}T-a$, the full integral closure of $F[u]$ is $B=F[u][\alpha]$. Its trace dual is
$u^{1-p}B$ and the inverse of this lattice, the different, is $u^{p-1}B$. For every integer $j$,
the trace of $u^jB$ is precisely $u^{j+p-1}F[u]$. Among the first $p$ powers of the root only
the last has nonzero trace, namely $-u^{p-1}$.

Source: Keith Conrad, [Dedekind Domains and Galois Residue Field Extensions](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-galois-res-field.pdf),
Examples 2 and 5. The normalization, different and trace ideals are derived here. -/
public theorem inseparable_residue_normalization_and_trace {p : ℕ} [CharP F p] [CharP K p]
    (hp : p.Prime) {a : F} (ha : ∀ b : F, b ^ p ≠ a) (α : L)
    (hα : α ^ p - (algebraMap F[X] L X) ^ (p - 1) * α = algebraMap F[X] L (C a))
    (hgen : Algebra.adjoin K { α } = ⊤) :
    let u := algebraMap F[X] K X;
    let w := algebraMap F[X] L X;
    let B := Algebra.adjoin F[X] { α }
    integralClosure F[X] L = B ∧
      (Algebra.traceForm K L).dualSubmodule B.toSubmodule =
          w ^ (-((p - 1 : ℕ) : ℤ)) • B.toSubmodule ∧
        {y : L | ∀ z ∈ (Algebra.traceForm K L).dualSubmodule B.toSubmodule, y * z ∈ B} =
            w ^ (p - 1) • (B : Set L) ∧
          (∀ j < p, Algebra.trace K L (α ^ j) = if j = p - 1 then -(u ^ (p - 1)) else 0) ∧
            ∀ j : ℤ,
              Algebra.trace K L '' (w ^ j • (B : Set L)) =
                u ^ (j + ((p - 1 : ℕ) : ℤ)) • Set.range (algebraMap F[X] K) := by
  apply fullResult hp ha α _ hgen
  simp only [deform, map_sub, map_add, map_pow, map_mul, aeval_X, aeval_C];
  linear_combination hα

/-- **The relative different as an ideal of the integral closure.**

In the same polynomial extension of the rational function field, the different ideal in the
normalization is generated by $u^{p-1}$. This exponent occurs despite the ramification index
at $u$ being one: the residue field extension there is purely inseparable.

Source: Keith Conrad, [Dedekind Domains and Galois Residue Field Extensions](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-galois-res-field.pdf),
Example 2. The ideal calculation is derived here. -/
public theorem inseparable_residue_principal_different {p : ℕ} [CharP F p] [CharP K p]
    (hp : p.Prime) {a : F} (ha : ∀ b : F, b ^ p ≠ a) (α : L)
    (hα : α ^ p - (algebraMap F[X] L X) ^ (p - 1) * α = algebraMap F[X] L (C a))
    (G : Algebra.adjoin K { α } = ⊤) :
    let B := Algebra.adjoin F[X] { α }
    ∃ (_ : IsDedekindDomain B) (_ : Module.IsTorsionFree F[X] B),
      differentIdeal F[X] B = Ideal.span {(algebraMap F[X] B X) ^ (p - 1)} := by
  have E : aeval α (deform p a) = 0 := by
    simp only [deform, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C];
    linear_combination hα
  obtain ⟨I, M, fin, sep, _, _⟩ := dataAS hp ha α E G
  let _ : Module.Finite K L := fin; let _ : Algebra.IsSeparable K L := sep
  let B := Algebra.adjoin F[X] { α }; have H := (fullResult hp ha α E G).1
  let _ : FaithfulSMul F[X] L :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr
      (by
        rw [IsScalarTower.algebraMap_eq F[X] K L];
        exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K))
  let _ : IsIntegralClosure B F[X] L :=
    ⟨Subtype.val_injective, fun {x} ↦ by
      change x ∈ integralClosure F[X] L ↔ _; rw [H];
      exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨b, h⟩ ↦ h ▸ b.property⟩⟩
  let _ : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain F[X] K L B
  refine ⟨inferInstance, inferInstance, ?_⟩
  let pb := Algebra.adjoin.powerBasis' I
  have J :=
    conductor_mul_differentIdeal F[X] K L pb.gen
      (show K[(algebraMap B L) pb.gen] = ⊤ by
        change K[(pb.gen : L)] = ⊤;
        rw [show (pb.gen : L) = α by simp [pb, Algebra.adjoin.powerBasis'_gen]]; exact G)
  rw [conductor_eq_top_iff_adjoin_eq_top.mpr pb.adjoin_gen_eq_top, ← Ideal.one_eq_top,
    one_mul, ← Algebra.adjoin.powerBasis'_minpoly_gen I, M] at J
  rw [J];
  rw [show derivative (deform p a) = -C ((X : F[X]) ^ (p - 1)) by
      simp only [deform, derivative_X_pow, derivative_sub, derivative_add, derivative_mul,
        derivative_C, derivative_X, CharP.cast_eq_zero F[X] p, C_0, zero_mul, zero_add,
        mul_one, add_zero, zero_sub]];
  simp [Ideal.span_singleton_neg]

end MetaMathlibExt

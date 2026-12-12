/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.NumberField.RayClass.ExactSequence
import MathlibExt.NumberTheory.NumberField.SmallImaginaryQuadraticClassNumbers
import MathlibExt.NumberTheory.NumberField.DiscriminantIdeal
import MathlibExt.RingTheory.Frobenius.LinkedElements

/-!
# A cubic ray field of the quadratic field of discriminant minus forty-three
-/

namespace NumberField
open Polynomial Module Ideal

private noncomputable abbrev dyadicCubic (R : Type*) [CommRing R] : R[X] :=
  X ^ 3 + C 2 * X ^ 2 + C 2

private lemma cubicEisenstein : (dyadicCubic ℤ).IsEisensteinAt (span {(2 : ℤ)}) := by
  have mon : (dyadicCubic ℤ).Monic := by unfold dyadicCubic; monicity!
  have deg : (dyadicCubic ℤ).natDegree = 3 := by unfold dyadicCubic; compute_degree!
  refine ⟨by rw [mon.leadingCoeff, Ideal.mem_span_singleton]; decide, ?_, ?_⟩
  · intro n hn; rw [deg] at hn
    interval_cases n <;>
      norm_num [dyadicCubic, Ideal.mem_span_singleton, coeff_X_pow, coeff_C_mul]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [dyadicCubic, coeff_X_pow, coeff_C_mul]

private lemma dyadicRayTwoPrime : Prime (2 : ℤ) :=
  Nat.prime_iff_prime_int.mp Nat.prime_two

private lemma cubicIrreducible : Irreducible (dyadicCubic ℚ) := by
  have mon : (dyadicCubic ℤ).Monic := by unfold dyadicCubic; monicity!
  have deg : (dyadicCubic ℤ).natDegree = 3 := by unfold dyadicCubic; compute_degree!
  have ir :=
    cubicEisenstein.irreducible
      ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr dyadicRayTwoPrime)
      mon.isPrimitive (by omega)
  simpa only [dyadicCubic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_C, map_ofNat] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ir

private lemma baseArithmetic {K : Type*} [Field K] [NumberField K]
    (degree : finrank ℚ K = 2) (t : K) (root : t ^ 2 = -43) :
    discr K = -43 ∧
      classNumber K = 1 ∧ (span {(2 : 𝓞 K)}).IsPrime ∧ (span {(2 : 𝓞 K)}).absNorm = 4 := by
  have sq : Squarefree (-43 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (by decide : Nat.Prime 43).squarefree
  have disc : discr K = -43 := by
    simpa using discr_eq_of_sq_eq degree (m := -43) (by simpa using root) sq (by decide)
  have inert :=
    primeDecomposition_inert_of_kroneckerSym_discr degree Nat.prime_two
      (by rw [disc]; decide +kernel)
  refine ⟨disc, ?_, inert⟩
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let s : ℂ := Complex.I * (Real.sqrt |((-43 : ℤ) : ℝ)| : ℂ)
  have hs : s ^ 2 = (-43 : ℂ) := by
    dsimp [s]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
    norm_num
  have et : (σ t) ^ 2 = s ^ 2 := by rw [← map_pow, root, hs, map_neg, map_ofNat]
  obtain ⟨u, hu, sign⟩ : ∃ u : K, u ^ 2 = discr K ∧ σ u = s := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ et with h | h
    · exact ⟨t, by rw [disc]; simpa using root, h⟩
    · exact ⟨-t, by rw [neg_sq, root, disc]; norm_num, by rw [map_neg, h, neg_neg]⟩
  rw [classNumber, ← Nat.card_eq_fintype_card]
  have c :=
    natCard_classGroup_integralClosure_eq_gaussClassNumber (show discr K < 0 by omega) σ
      hu (by rw [disc]; exact sign) (mem_integralClosure_iff_of_sq_eq_discr degree hu)
  change Nat.card (ClassGroup (integralClosure ℤ K)) = 1
  rw [c, disc]; decide +kernel

variable {K : Type*} [Field K] [NumberField K]

open scoped nonZeroDivisors

private noncomputable def twoModulus (K : Type*) [Field K] [NumberField K] : Modulus K :=
  ⟨⟨span {(2 : 𝓞 K)}, mem_nonZeroDivisors_of_ne_zero (by simp)⟩, ∅⟩

private lemma omegaData (rk : finrank ℚ K = 2) (t : K) (ht : t ^ 2 = -43) :
    ∃ w : 𝓞 K,
      (w : K) = (1 + t) / 2 ∧
        w ^ 2 = w - 11 ∧
          (∀ x : 𝓞 K, ∃ m n : ℤ, x = m + n * w) ∧
            ∀ a b : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + b * w) = a ^ 2 + a * b + 11 * b ^ 2 := by
  have sq : Squarefree (-43 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (by decide : Nat.Prime 43).squarefree
  have hr (x : K) : IsIntegral ℤ x ↔ ∃ a b : ℤ, x = a + b * ((1 + t) / 2) := by
    change x ∈ integralClosure ℤ K ↔ _
    simpa using
      mem_integralClosure_iff_of_sq_eq rk (m := -43) (by simpa using ht) sq (by decide) x
  let w : 𝓞 K := ⟨(1 + t) / 2, (hr _).mpr ⟨0, 1, by simp⟩⟩
  have hw : w ^ 2 = w - 11 := by
    apply RingOfIntegers.ext
    change ((1 + t) / 2) ^ 2 = (1 + t) / 2 - 11; linear_combination ht / 4
  let v : Fin 2 → 𝓞 K := ![1, w]
  have rep (x : 𝓞 K) : ∃ a b : ℤ, x = a • v 0 + b • v 1 := by
    obtain ⟨a, b, h⟩ := (hr _).mp x.property; refine ⟨a, b, ?_⟩
    change x = a • (1 : 𝓞 K) + b • w; rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
    apply RingOfIntegers.ext; push_cast; exact h
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨a, b, rfl⟩ := rep x
    exact
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B := basisOfTopLeSpanOfCardEqFinrank v sp (by simp [RingOfIntegers.rank, rk])
  have bv (i : Fin 2) : B i = v i := by simp [B]
  refine ⟨w, rfl, hw, ?_, ?_⟩
  · intro x; obtain ⟨a, b, h⟩ := rep x; exact ⟨a, b, by simpa [v, zsmul_eq_mul] using h⟩
  intro a b; let x : 𝓞 K := (a : 𝓞 K) + b * w; have hx : x = a + b * w := rfl
  change Algebra.norm ℤ x = _
  have h0 : x * B 0 = a • B 0 + b • B 1 := by simp [bv, v, hx, zsmul_eq_mul]
  have h1 : x * B 1 = (-11 * b) • B 0 + (a + b) • B 1 := by
    simp only [bv, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, hx]
    linear_combination (b : 𝓞 K) * hw
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self_apply]
  norm_num; ring

private lemma unitSquares (rk : finrank ℚ K = 2) (t : K) (ht : t ^ 2 = -43) (u : (𝓞 K)ˣ) :
    u ^ 2 = 1 := by
  obtain ⟨w, -, -, rep, norm⟩ := omegaData rk t ht
  obtain ⟨a, b, eq⟩ := rep u.val
  have un := u.isUnit.map (Algebra.norm ℤ (S := 𝓞 K))
  rw [eq, norm, Int.isUnit_iff] at un
  have id : (2 * a + b) ^ 2 + 43 * b ^ 2 = 4 * (a ^ 2 + a * b + 11 * b ^ 2) := by ring
  have bz : b = 0 := by
    by_contra ne
    rcases un with h | h <;> nlinarith [sq_pos_of_ne_zero ne, sq_nonneg (2 * a + b)]
  rw [bz, Int.cast_zero, zero_mul, add_zero] at eq
  have sq : a ^ 2 = 1 := by
    rcases un with h | h <;> rw [bz] at h <;> nlinarith [sq_nonneg a]
  apply Units.ext; change u.val ^ 2 = 1; rw [eq, ← Int.cast_pow, sq, Int.cast_one]

private lemma rayCard (rk : finrank ℚ K = 2) (t : K) (ht : t ^ 2 = -43) :
    let m := twoModulus K
    Function.Bijective (Modulus.residueSignToRayClassGroup m) ∧
      Nat.card m.RayClassGroup = 3 := by
  classical
  intro m; obtain ⟨-, cl, pr, card⟩ := baseArithmetic rk t ht
  let I := span {(2 : 𝓞 K)}; let R := 𝓞 K ⧸ I
  let _dyadicRayPrime : I.IsPrime := pr
  let _dyadicRayMaximal : I.IsMaximal := pr.isMaximal (by simp)
  let _dyadicRayResidueField : Field R := Ideal.Quotient.field I
  have rc : Nat.card R = 4 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at card; exact card
  have tar : Nat.card (Modulus.ResidueSignTarget m) = 3 := by
    let _dyadicEmptyInfinity : IsEmpty m.infinitePart :=
      inferInstanceAs (IsEmpty (↥(∅ : Finset (RealPlace K))))
    change Nat.card ((_ → Multiplicative (ZMod 2)) × Rˣ) = 3
    rw [Nat.card_prod, Nat.card_units, rc, Nat.card_unique]
  let f := Modulus.residueSignToRayClassGroup m
  have unitTriv (u : (𝓞 K)ˣ) : Modulus.integralUnitsToResidueSign m u = 1 := by
    let x := Modulus.integralUnitsToResidueSign m u
    have sq : x ^ 2 = 1 := by
      change (Modulus.integralUnitsToResidueSign m u) ^ 2 = 1
      rw [← map_pow, unitSquares rk t ht, map_one]
    have cb : x ^ 3 = 1 := by rw [← tar]; exact pow_card_eq_one'
    change x = 1; rwa [pow_succ, sq, one_mul] at cb
  have inj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp; rw [Modulus.residueSignToRayClassGroup_ker]
    apply le_antisymm _ bot_le; rintro x ⟨u, rfl⟩; exact unitTriv u
  have sur : Function.Surjective f := by
    intro c
    apply (Modulus.residueSignToRayClassGroup_mulExact_rayClassToClassGroup m c).mp
    have one : Nat.card (ClassGroup (𝓞 K)) = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact cl
    have _dyadicRayBaseClass : Subsingleton (ClassGroup (𝓞 K)) :=
      (Nat.card_eq_one_iff_unique.mp one).1
    exact Subsingleton.elim ..
  exact ⟨⟨inj, sur⟩, (Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)).symm.trans tar⟩

private lemma dyadicFactor {F : Type*} [Field F] [NumberField F] (z : 𝓞 F)
    (dim : finrank ℚ F = 3) (ez : z ^ 3 + 2 * z ^ 2 + 2 = 0) :
    let P := span { z }
    span {(2 : 𝓞 F)} = P ^ 3 ∧
      P.absNorm = 2 ∧ P.IsPrime ∧ P.ramificationIdx ℤ = 3 ∧ (2 : ℤ) ∣ discr F := by
  intro P
  have fac : span {(2 : 𝓞 F)} = P ^ 3 := by
    change span {(2 : 𝓞 F)} = (span { z }) ^ 3; rw [Ideal.span_singleton_pow]
    apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
    · exact ⟨z ^ 2 + 2 * z - 1, by linear_combination -(z ^ 2 - 1) * ez⟩
    · exact ⟨-(z ^ 2 + 1), by linear_combination ez⟩
  have normP : P.absNorm = 2 := by
    have h := congrArg Ideal.absNorm fac
    rw [map_pow, show (2 : 𝓞 F) = (↑(2 : ℕ) : 𝓞 F) from rfl, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, dim] at h
    exact Nat.pow_left_injective (by decide : 3 ≠ 0) h.symm
  have pr : P.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [normP]; exact Nat.prime_two)
  have nz : P ≠ ⊥ := by rintro h; rw [h, Ideal.absNorm_bot] at normP; contradiction
  let p := span {(2 : ℤ)}
  have two : (2 : 𝓞 F) ∈ P :=
    (Ideal.span_singleton_le_iff_mem P).mp
      (fac ▸ (show P ^ 3 ≤ P from Ideal.pow_le_self (by decide)))
  let _rayCubicPrime : P.IsPrime := pr
  let _rayCubicOver : P.LiesOver p :=
    (Ideal.liesOver_span_iff pr.ne_top dyadicRayTwoPrime).mpr
      (by simpa using two)
  have mapP : p.map (algebraMap ℤ (𝓞 F)) = P ^ 3 := by
    rw [show p = span {(2 : ℤ)} from rfl, Ideal.map_span, Set.image_singleton, map_ofNat,
      fac]
  have e : P.ramificationIdx ℤ = 3 := by
    rw [IsDedekindDomain.ramificationIdx_eq_multiplicity p, mapP,
      multiplicity_pow_self nz (isUnit_iff.not.mpr pr.ne_top)]
    exact mapP.symm ▸ pow_ne_zero _ nz
  refine ⟨fac, normP, pr, e, ?_⟩; by_contra h
  have ur : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) dyadicRayTwoPrime).mp h
      P pr (by simpa using two)
  have one := Ideal.ramificationIdx_eq_one P ℤ; omega

private lemma basisIndex {F : Type*} [Field F] [NumberField F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (B : Basis ι ℚ F) (integral : ∀ i, IsIntegral ℤ (B i)) :
    ∃ d : ℤ, Algebra.discr ℚ B = (d : ℚ) ^ 2 * (discr F : ℚ) := by
  classical
  let b := integralBasis F; let v := B.reindex (B.indexEquiv b)
  let z (i : Free.ChooseBasisIndex ℤ (𝓞 F)) : 𝓞 F :=
    ⟨v i, by
      change IsIntegral ℤ (v i)
      simpa only [v, Basis.reindex_apply] using integral ((B.indexEquiv b).symm i)⟩
  let M := (RingOfIntegers.basis F).toMatrix z
  have mat : b.toMatrix v = M.map (algebraMap ℤ ℚ) := by
    ext i j
    exact integralBasis_repr_apply F (z j) i
  refine ⟨M.det, ?_⟩
  have d : Algebra.discr ℚ v = Algebra.discr ℚ B := by
    simp only [v, Basis.coe_reindex, Algebra.discr_reindex]
  rw [← d, ← b.toMatrix_map_vecMul v, Algebra.discr_of_matrix_vecMul, mat]
  have h : (M.map (algebraMap ℤ ℚ)).det = (M.det : ℚ) :=
    ((algebraMap ℤ ℚ).map_det M).symm
  rw [h, coe_discr]

private lemma absoluteCubic {F : Type*} [Field F] [NumberField F] (u : F)
    (ev : u ^ 3 + 2 * u ^ 2 + 2 = 0) (gen : Algebra.adjoin ℚ { u } = ⊤) :
    finrank ℚ F = 3 ∧
      discr F = -172 ∧
        ∃ z : 𝓞 F,
          (z : F) = u ∧
            span {(2 : 𝓞 F)} = (span { z }) ^ 3 ∧
              (span { z }).absNorm = 2 ∧ (span { z }).ramificationIdx ℤ = 3 := by
  classical
  have int : IsIntegral ℤ u :=
    ⟨dyadicCubic ℤ, by unfold dyadicCubic; monicity!, by
      simpa [dyadicCubic, map_ofNat] using ev⟩
  let pb := PowerBasis.ofAdjoinEqTop (show IsIntegral ℚ u from int.tower_top) gen
  have ug : pb.gen = u := PowerBasis.ofAdjoinEqTop_gen ..
  have mp : minpoly ℚ u = dyadicCubic ℚ :=
    (minpoly.eq_of_irreducible_of_monic cubicIrreducible
        (by simpa [dyadicCubic, map_ofNat] using ev)
        (by unfold dyadicCubic; monicity!)).symm
  have dim : pb.dim = 3 := by
    rw [← pb.natDegree_minpoly, ug, mp]; unfold dyadicCubic
    compute_degree!
  let B := pb.basis.reindex (finCongr dim)
  have bv (i : Fin 3) : B i = u ^ i.val := by simp [B, ug]
  have mat : Algebra.leftMulMatrix B u = !![0, 0, -2; 1, 0, 0; 0, 1, -2] := by
    have c (j : Fin 3) : u * B j = ![B 1, B 2, (-2 : ℚ) • B 0 + (-2 : ℚ) • B 2] j := by
      fin_cases j
      · simp [bv]
      · simp [bv]; ring
      · suffices u * u ^ 2 = -2 + -2 * u ^ 2 by simpa [bv, Algebra.smul_def] using this
        linear_combination ev
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, c]
    fin_cases i <;> fin_cases j <;> norm_num [map_smul, Basis.repr_self_apply]
  have d : Algebra.discr ℚ pb.basis = -172 := by
    rw [Algebra.discr_powerBasis_eq_norm, ug, mp, pb.finrank, dim]
    norm_num [dyadicCubic, derivative_add, derivative_mul, derivative_X_pow, map_ofNat]
    rw [Algebra.norm_eq_matrix_det B]
    simp only [map_add, map_mul, map_pow, map_ofNat, mat]; decide +kernel
  let z : 𝓞 F := ⟨u, int⟩
  have ez : z ^ 3 + 2 * z ^ 2 + 2 = 0 :=
    RingOfIntegers.ext (by change u ^ 3 + 2 * u ^ 2 + 2 = 0; exact ev)
  obtain ⟨fac, sz, _, e, div⟩ := dyadicFactor z (pb.finrank.trans dim) ez
  obtain ⟨idx, hidx⟩ :=
    basisIndex pb.basis (fun i => by rw [pb.basis_eq_pow, ug]; exact int.pow _)
  rw [d] at hidx
  have eq : (-172 : ℤ) = idx ^ 2 * discr F := by exact_mod_cast hidx
  have divides : (2 * idx.natAbs ^ 2) ∣ 172 := by
    obtain ⟨c, hc⟩ := div; rw [hc] at eq
    refine ⟨c.natAbs, ?_⟩; have ha := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul, Int.natAbs_pow] at ha
    change 172 = idx.natAbs ^ 2 * (2 * c.natAbs) at ha; rw [ha]; ring
  have only {n : ℕ} (h : 2 * n ^ 2 ∣ 172) : n = 1 := by
    have bound := Nat.le_of_dvd (by decide : 0 < 172) h
    have hn : n ≤ 9 := by nlinarith
    interval_cases n <;> norm_num at *
  have id1 : idx ^ 2 = 1 := by
    have h := only divides
    have ab := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [Int.natCast_natAbs] at ab
    rcases le_total 0 idx with pos | neg
    · rw [abs_of_nonneg pos] at ab; rw [ab]; norm_num
    · rw [abs_of_nonpos neg] at ab
      have n : idx = -1 := by omega
      rw [n]; norm_num
  rw [id1, one_mul] at eq; exact ⟨pb.finrank.trans dim, eq.symm, z, rfl, fac, sz, e⟩

open scoped IntermediateField

private noncomputable abbrev E :=
  (dyadicCubic ℚ).SplittingField

private noncomputable abbrev vol (v : Fin 3 → E) :=
  (v 0 - v 1) * (v 0 - v 2) * (v 1 - v 2) / 2

private lemma threeLinear {R : Type*} [CommRing R] (x y z : R) :
    (X - C x) * (X - C y) * (X - C z) = X ^ 3 - C (x + y + z) * X ^ 2 +
      C (x * y + x * z + y * z) * X - C (x * y * z) := by
  simp only [map_add, map_mul]; ring

private lemma orderedRoots :
    ∃ v : Fin 3 → E, (vol v) ^ 2 = -43 ∧
      v 0 + v 1 + v 2 = -2 ∧ v 0 * v 1 + v 0 * v 2 + v 1 * v 2 = 0 ∧ v 0 * v 1 * v 2 = -2 ∧
      (dyadicCubic ℚ).map (algebraMap ℚ E) = (X-C (v 0))*(X-C (v 1))*(X-C (v 2)) := by
  classical
  let p := (dyadicCubic ℚ).map (algebraMap ℚ E)
  have sp : p.Splits := Polynomial.SplittingField.splits (dyadicCubic ℚ)
  have ep : p = dyadicCubic E := by simp [p,dyadicCubic,map_ofNat]
  have mon : p.Monic := by rw [ep]; unfold dyadicCubic; monicity!
  have deg : p.natDegree = 3 := by rw [ep]; unfold dyadicCubic; compute_degree!
  obtain ⟨x,y,z,h⟩ := Multiset.card_eq_three.mp (sp.natDegree_eq_card_roots.symm.trans deg)
  have prod : p=(X-C x)*(X-C y)*(X-C z) := by
    rw [sp.eq_prod_roots_of_monic mon,h]; simp [mul_assoc]
  have poly := prod; rw [ep,threeLinear] at poly
  have s1 : x + y + z = -2 := by
    have q := congrArg (fun f : E[X] => f.coeff 2) poly
    norm_num [dyadicCubic, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_X_pow, coeff_C] at q
    simp only [← C_add, coeff_C_mul_X_pow] at q
    norm_num at q
    linear_combination q
  have s2 : x * y+x * z+y * z=0 := by
    have q := congrArg (fun f : E[X] => f.coeff 1) poly
    norm_num [dyadicCubic, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_X_pow, coeff_C] at q
    simp only [← C_add, coeff_C_mul_X_pow] at q
    norm_num at q
    exact q.symm
  have s3 : x * y * z= -2 := by
    have q := congrArg (fun f : E[X] => f.coeff 0) poly
    norm_num [dyadicCubic, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_X_pow, coeff_C] at q
    linear_combination q
  refine ⟨![x,y,z],?_,s1,s2,s3,prod⟩
  have id : ((x - y) * (x - z) * (y - z)) ^ 2 =
      (x + y + z) ^ 2 * (x * y + x * z + y * z) ^ 2 - 4 * (x * y + x * z + y * z) ^ 3 -
      4 * (x + y + z) ^ 3 * (x * y * z) - 27 * (x * y * z) ^ 2 +
      18 * (x + y + z) * (x * y + x * z + y * z) * (x * y * z) := by ring
  rw [s1,s2,s3] at id
  change ((x - y)*(x - z)*(y - z) / 2)^2= -43
  linear_combination id / 4

private lemma fieldDegrees {t : E} (ht : t ^ 2 = -43) :
    let K := IntermediateField.adjoin ℚ { t }
    finrank ℚ K = 2 ∧ finrank ℚ E = 6 ∧ finrank K E = 3 ∧ IsAbelianGalois K E := by
  classical
  intro K
  let q : ℚ[X] := X ^ 2 - C (-43 : ℚ)
  have notsq : ∀ b : ℚ, b ^ 2 ≠ -43 := fun b eq => by nlinarith [sq_nonneg b]
  have irr : Irreducible q := irreducible_X_pow_sub_C_of_prime Nat.prime_two notsq
  have mon : q.Monic := monic_X_pow_sub_C _ (by decide)
  have rt : aeval t q = 0 := by simp [q, ht]
  have kd : finrank ℚ K = 2 :=
    (IntermediateField.adjoin.finrank (show IsIntegral ℚ t from ⟨q, mon, rt⟩)).trans
      ((minpoly.eq_of_irreducible_of_monic irr rt mon).symm ▸ natDegree_X_pow_sub_C _)
  let f := dyadicCubic ℚ
  have n : f.natDegree = 3 := by unfold f dyadicCubic; compute_degree!
  have _rayFieldSplit : Fact ((f.map (algebraMap ℚ E)).Splits) :=
    ⟨Polynomial.SplittingField.splits f⟩
  let g := Polynomial.Gal.galActionHom f E
  have bound :=
    Nat.card_le_card_of_injective g (Polynomial.Gal.galActionHom_injective f E)
  have card :=
    Polynomial.card_rootSet_eq_natDegree cubicIrreducible.separable
      (Polynomial.SplittingField.splits f)
  change Fintype.card (f.rootSet E) = f.natDegree at card
  have gal := Polynomial.Gal.card_of_separable cubicIrreducible.separable
  change Nat.card f.Gal = finrank ℚ E at gal
  change Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet E)) at bound
  rw [gal, Nat.card_perm, Nat.card_eq_fintype_card, card, n] at bound
  have three :=
    Polynomial.Gal.prime_degree_dvd_card cubicIrreducible
      (show f.natDegree.Prime by rw [n]; decide)
  change f.natDegree ∣ Nat.card f.Gal at three; rw [n, gal] at three
  have two := Module.finrank_dvd_finrank_right ℚ K E; rw [kd] at two
  have pos := Module.finrank_pos (R := ℚ) (M := E)
  have dim : finrank ℚ E = 6 := by norm_num at bound; omega
  have eq := Module.finrank_mul_finrank ℚ K E; rw [dim, kd] at eq
  have rel : finrank K E = 3 := by omega
  have _dyadicCubicGalois : IsGalois ℚ E :=
    IsGalois.of_separable_splitting_field cubicIrreducible.separable
  have _dyadicRelativeGalois : IsGalois K E := IsGalois.tower_top_of_isGalois ℚ K E
  have c : Nat.card Gal(E/K) = 3 := (IsGalois.card_aut_eq_finrank K E).trans rel
  have _rayFieldCyclic : IsCyclic Gal(E/K) := isCyclic_of_prime_card c
  exact ⟨kd, dim, rel, IsAbelianGalois.of_isCyclic K E⟩

private lemma overQuadratic {A : Type*} [Field A] [NumberField A] (d : finrank ℚ A = 2) :
    Irreducible (dyadicCubic A) := by
  have mon : (dyadicCubic A).Monic := by unfold dyadicCubic; monicity!
  have deg : (dyadicCubic A).natDegree = 3 := by unfold dyadicCubic; compute_degree!
  rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have a : x ^ 3 + 2 * x ^ 2 + 2 = 0 := by
    simpa [dyadicCubic, IsRoot.def] using (Polynomial.mem_roots mon.ne_zero).mp hx
  have e : aeval x (dyadicCubic ℚ) = 0 := by simpa [dyadicCubic, map_ofNat] using a
  have mp :=
    minpoly.eq_of_irreducible_of_monic cubicIrreducible e
      (by unfold dyadicCubic; monicity!)
  have div := Module.finrank_dvd_finrank_right ℚ ℚ⟮x⟯ A
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x), ← mp, d] at div
  have n : (dyadicCubic ℚ).natDegree = 3 := by unfold dyadicCubic; compute_degree!
  rw [n] at div; omega

private lemma rootIntegral {T : Type*} [Field T] [CharZero T] (x : T)
    (h : x ^ 3 + 2 * x ^ 2 + 2 = 0) : IsIntegral ℤ x :=
  ⟨dyadicCubic ℤ, by unfold dyadicCubic; monicity!, by
    simpa [dyadicCubic, map_ofNat] using h⟩

open Classical in
private lemma eAt {A L : Type*} [Field A] [NumberField A] [Field L] [NumberField L]
    [Algebra A L] [IsGalois A L] (d : finrank ℚ A = 2) (rel : finrank A L = 3) (t : A)
    (ht : t ^ 2 = -43) (v : Fin 3 → L) (roots : ∀ i, (v i) ^ 3 + 2 * (v i) ^ 2 + 2 = 0)
    (s : v 0 + v 1 + v 2 = -2) (p : v 0 * v 1 + v 0 * v 2 + v 1 * v 2 = 0)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    Q.ramificationIdx (𝓞 A) = if (2 : 𝓞 L) ∈ Q then 3 else 1 := by
  classical
  let w (i : Fin 3) : 𝓞 L := ⟨v i, rootIntegral _ (roots i)⟩; let G := Gal(L/A)
  let H := Q.inertia G; let q := Q.under (𝓞 A)
  have grp := IsGaloisGroup.of_isFractionRing G (𝓞 A) (𝓞 L) A L
  have ec : Nat.card H = Q.ramificationIdx (𝓞 A) :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := G) q Q).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q Q G)
  have gc : Nat.card G = 3 := (IsGalois.card_aut_eq_finrank A L).trans rel
  have div := Subgroup.card_subgroup_dvd_card H; rw [gc, ec] at div
  have twoCases : Q.ramificationIdx (𝓞 A) = 1 ∨ Q.ramificationIdx (𝓞 A) = 3 :=
    (Nat.dvd_prime (by decide)).mp div
  split_ifs with two
  · have prime : (span {(2 : 𝓞 A)}).IsPrime := (baseArithmetic d t ht).2.2.1
    have m := prime.isMaximal (by simp)
    have inside : (2 : 𝓞 A) ∈ q := by change algebraMap (𝓞 A) (𝓞 L) 2 ∈ Q; rwa [map_ofNat]
    have uq : q = span {(2 : 𝓞 A)} :=
      (m.eq_of_le (by exact (inferInstance : q.IsPrime).ne_top)
          ((Ideal.span_singleton_le_iff_mem q).mpr inside)).symm
    let z := w 0; have ez : z ^ 3 + 2 * z ^ 2 + 2 = 0 := RingOfIntegers.ext (roots 0)
    have fac : q.map (algebraMap (𝓞 A) (𝓞 L)) = (span { z }) ^ 3 := by
      rw [uq, Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.span_singleton_pow]
      apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
      · exact ⟨z ^ 2 + 2 * z - 1, by linear_combination -(z ^ 2 - 1) * ez⟩
      · exact ⟨-(z ^ 2 + 1), by linear_combination ez⟩
    have nz : q.map (algebraMap (𝓞 A) (𝓞 L)) ≠ ⊥ := by
      rw [uq, Ideal.map_span, Set.image_singleton, map_ofNat]; simp
    have three : 3 ∣ Q.ramificationIdx (𝓞 A) := by
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count q Q nz, fac,
        UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
      exact dvd_mul_right ..
    omega
  · rcases twoCases with good | bad
    · exact good
    · have full : H = ⊤ := H.eq_top_of_card_eq (ec.trans (bad.trans gc.symm))
      let π := Ideal.Quotient.mk Q
      have conjugate (i j : Fin 3) : ∃ g : G, g (v j) = v i := by
        have eq (k : Fin 3) : dyadicCubic A = minpoly A (v k) :=
          minpoly.eq_of_irreducible_of_monic (overQuadratic d)
            (by simpa [dyadicCubic, map_ofNat] using roots k)
            (by unfold dyadicCubic; monicity!)
        exact (show IsConjRoot A (v i) (v j) from (eq i).symm.trans (eq j)).exists_algEquiv
      have same (i : Fin 3) : π (w i) = π (w 0) := by
        obtain ⟨g, hg⟩ := conjugate i 0
        have mem : g ∈ H := full ▸ Subgroup.mem_top g
        have m := (Ideal.mem_inertia.mp mem) (w 0)
        have act : g • w 0 = w i := Subtype.ext hg; rw [act] at m
        exact Ideal.Quotient.eq.mpr m
      have si : w 0 + w 1 + w 2 = -2 := RingOfIntegers.ext s
      have pr : w 0 * w 1 + w 0 * w 2 + w 1 * w 2 = 0 := RingOfIntegers.ext p
      have sum := congrArg π si; have pair := congrArg π pr
      simp only [map_add, map_mul, map_neg, map_zero, map_ofNat, same 1, same 2] at sum pair
      have nn : (2 : 𝓞 L ⧸ Q) ≠ 0 := fun h =>
        two (Ideal.Quotient.eq_zero_iff_mem.mp ((map_ofNat π 2).trans h))
      have k : (2 : 𝓞 L ⧸ Q) * π (w 0) = 0 := by linear_combination π (w 0) * sum - pair
      rw [(mul_eq_zero.mp k).resolve_left nn] at sum
      exact False.elim (nn (by linear_combination sum))

private lemma rayNorm {A : Type*} [Field A] [NumberField A] (rk : finrank ℚ A = 2) (t : A)
    (ht : t ^ 2 = -43) (n : ℕ) (odd : Odd n) :
    (∃ I : Ideal (𝓞 A),
        I.absNorm = n ∧ ∃ z : 𝓞 A, I = span { z } ∧ z - 1 ∈ span {(2 : 𝓞 A)}) ↔
      ∃ x y : ℤ, (n : ℤ) = x ^ 2 + 43 * y ^ 2 := by
  obtain ⟨w, -, -, rep, norm⟩ := omegaData rk t ht
  constructor
  · rintro ⟨I, s, z, rfl, h⟩; obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h
    obtain ⟨a, b, hab⟩ := rep u
    have form : z = (1 + 2 * a : ℤ) + (2 * b : ℤ) * w := by
      push_cast; rw [hab] at hu
      linear_combination hu
    have eq := congrArg (fun m : ℕ => (m : ℤ)) s
    rw [absNorm_span_singleton, form, norm, Int.natCast_natAbs] at eq
    have nn : 0 ≤ (1 + 2 * a) ^ 2 + (1 + 2 * a) * (2 * b) + 11 * (2 * b) ^ 2 := by
      nlinarith [sq_nonneg (1 + 2 * a + b), sq_nonneg b]
    rw [abs_of_nonneg nn] at eq; refine ⟨1 + 2 * a + b, b, ?_⟩; linear_combination -eq
  · rintro ⟨x, y, h⟩; let z : 𝓞 A := (x - y : ℤ) + (2 * y : ℤ) * w
    have eq : Algebra.norm ℤ z = n := by
      rw [show Algebra.norm ℤ z = _ from norm (x - y) (2 * y)]; linear_combination -h
    have parity : (2 : ℤ) ∣ x - y - 1 := by
      have hh := congrArg (fun k : ℤ => (k : ZMod 2)) h; obtain ⟨k, hk⟩ := odd
      rw [hk] at hh; push_cast at hh
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast
      exact
        (show ∀ a b k : ZMod 2, 2 * k + 1 = a ^ 2 + 43 * b ^ 2 → a - b - 1 = 0 by decide)
          _ _ _ hh
    obtain ⟨k, hk⟩ := parity; refine ⟨span { z }, ?_, z, rfl, ?_⟩
    · rw [absNorm_span_singleton, eq, Int.natAbs_natCast]
    · rw [Ideal.mem_span_singleton]; refine ⟨(k : 𝓞 A) + y * w, ?_⟩; dsimp only [z]
      push_cast; have hk' : (x : 𝓞 A) - y - 1 = 2 * k := by exact_mod_cast hk
      linear_combination hk'

private lemma separableOff {p : ℕ} [Fact p.Prime] (good : ¬p ∣ 86) :
    (dyadicCubic (ZMod p)).Separable := by
  let R := ZMod p
  have nz : (86 : R) ≠ 0 := fun h => good ((ZMod.natCast_eq_zero_iff ..).mp h)
  let f := dyadicCubic R
  have der : Polynomial.derivative f = 3 * X ^ 2 + 4 * X := by
    simp [f, dyadicCubic, derivative_add, derivative_mul, map_ofNat]; ring
  have cert : (12 * X + 43) * f + (-4 * X ^ 2 - 17 * X - 6) * derivative f = 86 := by
    rw [der]; dsimp [f, dyadicCubic]; simp only [map_ofNat]; ring
  change IsCoprime f (derivative f)
  refine ⟨C ((86 : R)⁻¹) * (12 * X + 43), C ((86 : R)⁻¹) * (-4 * X ^ 2 - 17 * X - 6), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, cert]; change C _ * C (86 : R) = _
  rw [← map_mul, inv_mul_cancel₀ nz, map_one]

private lemma atFortySeven : dyadicCubic (ZMod 47) = (X - C 3) * (X - C 9) * (X - C 33) := by
  rw [threeLinear, show (3 + 9 + 33 : ZMod 47) = -2 by decide,
    show (3 * 9 + 3 * 33 + 9 * 33 : ZMod 47) = 0 by decide,
    show (3 * 9 * 33 : ZMod 47) = -2 by decide]
  simp [dyadicCubic]

private instance dyadicRayElevenPrime : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private lemma atEleven : Irreducible (dyadicCubic (ZMod 11)) := by
  have mon : (dyadicCubic (ZMod 11)).Monic := by unfold dyadicCubic; monicity!
  have d : (dyadicCubic (ZMod 11)).natDegree = 3 := by unfold dyadicCubic; compute_degree!
  rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  apply Multiset.eq_zero_of_forall_notMem; intro x hx
  have h := (Polynomial.mem_roots mon.ne_zero).mp hx
  exact
    (by decide +kernel : ∀ x : ZMod 11, x ^ 3 + 2 * x ^ 2 + 2 ≠ 0) x
      (by simpa [IsRoot.def, dyadicCubic] using h)

private lemma equivOfDegree {k L H : Type*} [Field k] [Field L] [Field H] [Algebra k L]
    [Algebra k H] [FiniteDimensional k H] (j : L →ₐ[k] H)
    (d : finrank k L = finrank k H) : Nonempty (L ≃ₐ[k] H) := by
  have h := LinearMap.finrank_range_of_inj (f := j.toLinearMap) j.injective
  exact
    ⟨AlgEquiv.ofBijective j
        ⟨j.injective,
          LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans d))⟩⟩

/-- **The dyadic cubic ray field over discriminant minus forty-three.**
The splitting field of $x^3+2x^2+2$ is a cyclic cubic
extension of the quadratic field of discriminant −43. The cubic root field has discriminant
−172 and two is totally ramified in it. In the quadratic base the class number is one,
two is inert, and the ray group modulo two has order three. In the splitting field over
that base the ramification index is three above two and one at every other finite prime.

For the class-field identification we take global ray reciprocity as input: the ray field
has degree the order of the ray group and contains, up to base-field embedding, every
abelian extension unramified away from two and tame above two. These properties identify
the computed splitting field with the full ray field. Its conductor is exactly the prime
above two, not the unit ideal. For the prime test we use the ray-field Frobenius criterion:
at an odd prime of separable reduction, a monic defining polynomial for its rational
splitting field splits completely modulo the prime exactly when a base ideal of that norm
has a generator congruent to one modulo two. For this cubic, at primes other than 2 and
43 the resulting test is representation by x²+43y² with integral x and y. It splits at 47
with roots 3, 9 and 33; at 11 it is irreducible although 11 splits in the quadratic base.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter V, Theorem 1.7, pp. 150–151, the decomposition rule before Exercise 3.14,
p. 160, and Appendix A, Exercise A-2(a) with its ray-class hint, p. 265. The polynomial,
ramification and explicit prime tests are derived here. -/
public theorem minus_forty_three_dyadic_cubic_ray_field :
    let g : ℤ[X] := X ^ 3 + C 2 * X ^ 2 + C 2
    let f : ℚ[X] := X ^ 3 + C 2 * X ^ 2 + C 2
    let L := f.SplittingField
    let _dyadicCubicNumberField : NumberField L := NumberField.of_module_finite ℚ L
    g.IsEisensteinAt (span {(2 : ℤ)}) ∧
      Irreducible f ∧
        ∃ x t : L,
          x ^ 3 + 2 * x ^ 2 + 2 = 0 ∧
            t ^ 2 = -43 ∧
              let K := IntermediateField.adjoin ℚ { t }
              let F := IntermediateField.adjoin ℚ { x }
              let m : Modulus K :=
                ⟨⟨span {(2 : 𝓞 K)}, mem_nonZeroDivisors_of_ne_zero (by simp)⟩, ∅⟩
              finrank ℚ F = 3 ∧
                discr F = -172 ∧
                  (∃ z : 𝓞 F,
                      ((z : F) : L) = x ∧
                        span {(2 : 𝓞 F)} = (span { z }) ^ 3 ∧
                          (span { z }).absNorm = 2 ∧ (span { z }).ramificationIdx ℤ = 3) ∧
                    finrank ℚ K = 2 ∧
                      discr K = -43 ∧
                        classNumber K = 1 ∧
                          (span {(2 : 𝓞 K)}).IsPrime ∧
                            (span {(2 : 𝓞 K)}).absNorm = 4 ∧
                              Nat.card m.RayClassGroup = 3 ∧
                                finrank ℚ L = 6 ∧
                                  finrank K L = 3 ∧
                                    IsAbelianGalois K L ∧
                                      (∀ Q : Ideal (𝓞 L),
                                          Q.IsMaximal →
                                            ((2 : 𝓞 L) ∈ Q →
                                                Q.ramificationIdx (𝓞 K) = 3) ∧
                                              ((2 : 𝓞 L) ∉ Q →
                                                Q.ramificationIdx (𝓞 K) = 1)) ∧
                                        (∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (2 : 𝓞 L) ∈ Q) ∧
                                          (g.map (Int.castRingHom (ZMod 47)) =
                                              (X - C 3) * (X - C 9) * (X - C 33)) ∧
                                            Irreducible
                                                (g.map (Int.castRingHom (ZMod 11))) ∧
                                              (∃ P Q : Ideal (𝓞 K),
                                                  P ≠ Q ∧
                                                    P.IsPrime ∧
                                                      Q.IsPrime ∧
                                                        span {(11 : 𝓞 K)} = P * Q ∧
                                                          P.absNorm = 11 ∧
                                                            Q.absNorm = 11) ∧
                                                ∀ (H : Type) [Field H] [NumberField H]
                                                  [Algebra K H],
                                                  finrank K H = Nat.card m.RayClassGroup →
                                                    (∀ (M : Type) [Field M]
                                                        [NumberField M] [Algebra K M]
                                                        [IsAbelianGalois K M],
                                                        (∀ Q : Ideal (𝓞 M),
                                                            Q.IsMaximal →
                                                              ((2 : 𝓞 M) ∈ Q →
                                                                  (Q.ramificationIdx
                                                                        (𝓞 K)).Coprime
                                                                    2) ∧
                                                                ((2 : 𝓞 M) ∉ Q →
                                                                  Q.ramificationIdx
                                                                      (𝓞 K) =
                                                                    1)) →
                                                          Nonempty (M →ₐ[K] H)) →
                                                      Nonempty (L ≃ₐ[K] H) ∧
                                                        ((∀ h : ℤ[X],
                                                            h.Monic →
                                                              IsSplittingField ℚ H
                                                                  (h.map
                                                                    (algebraMap ℤ ℚ)) →
                                                                ∀ (p : ℕ) [Fact p.Prime],
                                                                  p ≠ 2 →
                                                                    (h.map
                                                                          (Int.castRingHom
                                                                            (ZMod
                                                                              p))).Separable →
                                                                      ((h.map
                                                                            (Int.castRingHom
                                                                              (ZMod
                                                                                p))).Splits ↔
                                                                        ∃ I : Ideal (𝓞 K),
                                                                          I.absNorm = p ∧
                                                                            ∃ z : 𝓞 K,
                                                                              I =
                                                                                  span
                                                                                    {
                                                                                      z } ∧
                                                                                z - 1 ∈
                                                                                  span
                                                                                    {(2 :
                                                                                        𝓞
                                                                                          K)})) →
                                                          ∀ (p : ℕ) [Fact p.Prime],
                                                            ¬p ∣ 86 →
                                                              ((g.map
                                                                    (Int.castRingHom
                                                                      (ZMod p))).Splits ↔
                                                                ∃ a b : ℤ,
                                                                  (p : ℤ) =
                                                                    a ^ 2 +
                                                                      43 * b ^ 2)) := by
  classical
  intro g f L _dyadicCubicNumberField
  have polym (R : Type) [CommRing R] : g.map (algebraMap ℤ R) = dyadicCubic R := by
    simp only [g, dyadicCubic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, map_ofNat, Polynomial.map_ofNat]
  refine ⟨cubicEisenstein, cubicIrreducible, ?_⟩
  obtain ⟨v, ht, s1, s2, -, factor⟩ := orderedRoots
  have roots (i : Fin 3) : (v i) ^ 3 + 2 * (v i) ^ 2 + 2 = 0 := by
    have eq := congrArg (Polynomial.eval (v i)) factor
    fin_cases i <;> simpa [dyadicCubic, eval_map, map_ofNat] using eq
  have eqf : g.map (algebraMap ℤ ℚ) = dyadicCubic ℚ := polym ℚ
  refine ⟨v 0, vol v, roots 0, ht, ?_⟩; intro K F m
  have it : vol v ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  let t : K := ⟨_, it⟩; have et : t ^ 2 = -43 := Subtype.ext ht
  obtain ⟨kd, ld, rel, ab⟩ := fieldDegrees ht
  have _rayRelativeAbelian : IsAbelianGalois K E := ab
  let b := IntermediateField.AdjoinSimple.gen ℚ (v 0)
  have hgen : Algebra.adjoin ℚ { b } = ⊤ :=
    (IntermediateField.adjoin.powerBasis
        (Algebra.IsIntegral.isIntegral (v 0))).adjoin_gen_eq_top
  obtain ⟨fd, discF, z, ez, fac, sz, ram⟩ := absoluteCubic b (Subtype.ext (roots 0)) hgen
  obtain ⟨discK, cl, ip, ic⟩ := baseArithmetic kd t et
  have card : Nat.card m.RayClassGroup = 3 := (rayCard kd t et).2
  have eQ (Q : Ideal (𝓞 E)) (hm : Q.IsMaximal) :
    ((2 : 𝓞 E) ∈ Q → Q.ramificationIdx (𝓞 K) = 3) ∧
      ((2 : 𝓞 E) ∉ Q → Q.ramificationIdx (𝓞 K) = 1) := by
    have h := eAt kd rel t et v roots s1 s2 Q
    exact
      ⟨fun mem => by simpa only [ite_eq_left mem] using h, fun mem => by
        simpa only [ite_eq_right mem] using h⟩
  have two : (span {(2 : 𝓞 E)} : Ideal (𝓞 E)) ≠ ⊤ := by
    intro eq; have h := (Ideal.absNorm_eq_one_iff (I := span {(2 : 𝓞 E)})).mpr eq
    rw [show (2 : 𝓞 E) = (↑(2 : ℕ) : 𝓞 E) from rfl, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, ld] at h
    norm_num at h
  obtain ⟨Q, max, inc⟩ := Ideal.exists_le_maximal _ two
  refine
    ⟨fd, discF, ⟨z, congrArg (fun y : F => (y : E)) ez, fac, sz, ram⟩, kd, discK, cl, ip,
      ic, card, ld, rel, ab, eQ, ⟨Q, max, inc (Ideal.mem_span_singleton_self _)⟩, ?_, ?_,
      ?_, ?_⟩
  · rw [show g.map (Int.castRingHom (ZMod 47)) = dyadicCubic (ZMod 47) from polym _]
    exact atFortySeven
  · rw [show g.map (Int.castRingHom (ZMod 11)) = dyadicCubic (ZMod 11) from polym _]
    exact atEleven
  · obtain ⟨P, Q, ne, pp, qq, prod, cp, cq, -⟩ :=
      primeDecomposition_split_of_kroneckerSym_discr kd (by decide : Nat.Prime 11)
        (by rw [discK]; decide +kernel)
    exact ⟨P, Q, ne, pp, qq, prod, cp, cq⟩
  · intro H _ _ _ rank max
    obtain ⟨j⟩ :=
      max E (fun Q h => ⟨fun mem => by rw [(eQ Q h).1 mem]; decide, (eQ Q h).2⟩)
    obtain ⟨iso⟩ := equivOfDegree j (rel.trans (rank.trans card).symm); refine ⟨⟨iso⟩, ?_⟩
    intro frob p hp good; have po : p ≠ 2 := by rintro rfl; exact good (by decide)
    have sp : IsSplittingField ℚ H (dyadicCubic ℚ) :=
      Polynomial.IsSplittingField.of_algEquiv H (dyadicCubic ℚ) (iso.restrictScalars ℚ)
    have mon : g.Monic := by dsimp [g]; monicity!
    refine
      (frob g mon (eqf.symm ▸ sp) p po ?_).trans
        (rayNorm kd t et p (hp.out.odd_of_ne_two po))
    rw [show g.map (Int.castRingHom (ZMod p)) = dyadicCubic (ZMod p) from polym _]
    exact separableOff good


end NumberField

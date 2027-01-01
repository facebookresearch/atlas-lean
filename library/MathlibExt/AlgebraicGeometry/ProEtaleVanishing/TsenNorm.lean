/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.KummerVanishing
public import MathlibExt.FieldTheory.Tsen
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Surjective norms over rational function fields

Let `k'` be a separably closed field and `ℓ` a prime invertible in `k'`. Norms are surjective in
every cyclic extension of degree `ℓ` of a finite separable extension of `k'(t)`.
-/

@[expose] public section

open MvPolynomial

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- Every homogeneous form in more variables than its degree has a nontrivial zero.
def HasFormZeros (A : Type*) [Field A] : Prop :=
  ∀ (n d : ℕ) (f : MvPolynomial (Fin n) A), f.IsHomogeneous d → 0 < d → d < n →
    ∃ x : Fin n → A, (∃ i, x i ≠ 0) ∧ MvPolynomial.eval x f = 0

theorem HasFormZeros.fintype {A : Type*} [Field A] (hA : HasFormZeros A) {ι : Type*} [Fintype ι]
    {d : ℕ} (f : MvPolynomial ι A) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hdι : d < Fintype.card ι) : ∃ x : ι → A, x ≠ 0 ∧ MvPolynomial.eval x f = 0 := by
  let e := Fintype.equivFin ι
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := hA _ d (rename e f) (hf.rename_isHomogeneous) hd hdι
  refine ⟨x ∘ e, fun h ↦ hi ?_, by rwa [eval_rename] at hx⟩
  have := congrFun h (e.symm i)
  simpa using this

-- Finitely many elements of a purely inseparable extension have a common Frobenius power in the
-- base field.
theorem exists_uniform_pow {K A : Type*} [Field K] [Field A] [Algebra K A]
    [IsPurelyInseparable K A] (q : ℕ) [ExpChar K q] {κ : Type*} [Finite κ] (x : κ → A) :
    ∃ (m : ℕ) (c : κ → K), ∀ i, algebraMap K A (c i) = x i ^ q ^ m := by
  have := Fintype.ofFinite κ
  choose n y hy using fun i ↦ IsPurelyInseparable.pow_mem K q (x i)
  refine ⟨∑ i, n i, fun i ↦ y i ^ q ^ (∑ i, n i - n i), fun i ↦ ?_⟩
  have h1 : n i ≤ ∑ i, n i :=
    Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [map_pow, hy, ← pow_mul, ← pow_add, Nat.add_sub_cancel' h1]

section Norm

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]

-- A form over a finite extension `F` of `K` has a zero in every extension of `F` containing a
-- purely inseparable extension `A` of `K` whose forms have zeros, if the number of variables
-- exceeds the degree.
theorem exists_zero_of_hasFormZeros {F A Ω : Type*} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra.IsSeparable K F] [Field A] [Algebra K A] [IsPurelyInseparable K A]
    (hA : HasFormZeros A) [Field Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    (φ : A →ₐ[K] Ω) {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : MvPolynomial ι F)
    (hP : P.IsHomogeneous d) (hι : d * Module.finrank K F < Fintype.card ι) :
    ∃ x : ι → A, x ≠ 0 ∧ eval₂ (algebraMap F Ω) (fun i ↦ φ (x i)) P = 0 := by
  classical
  let b := Module.finBasis K F
  let r := Module.finrank K F
  let M : Matrix (Fin r) (Fin r) (MvPolynomial ι K) := fun j k ↦
    ∑ α ∈ P.support, monomial α (Algebra.leftMulMatrix b (P.coeff α) j k)
  have hM : ∀ j k, (M j k).IsHomogeneous d := fun j k ↦
    IsHomogeneous.sum _ _ _ fun α hα ↦ isHomogeneous_monomial _ (by
      by_contra hne
      exact mem_support_iff.1 hα (hP.coeff_eq_zero hne))
  have hdet : M.det.IsHomogeneous (d * r) := by
    rw [Matrix.det_apply]
    refine IsHomogeneous.sum _ _ _ fun s _ ↦ ?_
    have h1 : (∏ i, M (s i) i).IsHomogeneous (∑ _i : Fin r, d) :=
      IsHomogeneous.prod _ _ _ fun i _ ↦ hM _ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h
    · rwa [h, one_smul]
    · rw [h, Units.neg_smul, one_smul]
      exact h1.neg
  obtain ⟨x, hx0, hx⟩ := hA.fintype (map (algebraMap K A) M.det) (hdet.map _)
    (Nat.mul_pos hd Module.finrank_pos) hι
  refine ⟨x, hx0, ?_⟩
  -- a kernel vector
  let Mx : Matrix (Fin r) (Fin r) A := (eval₂Hom (algebraMap K A) x).mapMatrix M
  have hMx : Mx.det = 0 := by
    rw [← RingHom.map_det]
    rw [eval_map] at hx
    exact hx
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hMx
  let W : Ω := ∑ k, φ (w k) * algebraMap F Ω (b k)
  have hW : W ≠ 0 := by
    intro hW
    obtain ⟨q, hq⟩ := ExpChar.exists K
    have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap K Ω).injective q
    have : ExpChar F q := expChar_of_injective_algebraMap (algebraMap K F).injective q
    have : ExpChar A q := expChar_of_injective_algebraMap (algebraMap K A).injective q
    obtain ⟨m, c, hc⟩ := exists_uniform_pow (K := K) q w
    have h1 : ∑ k, c k • (b k) ^ q ^ m = 0 := by
      apply (algebraMap F Ω).injective
      have h2 : W ^ q ^ m = 0 := by rw [hW, zero_pow (pow_ne_zero _ (expChar_pos K q).ne')]
      rw [map_zero, map_sum, ← h2, sum_pow_char_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_pow, ← map_pow φ, ← hc,
        AlgHom.commutes, map_pow]
    have h3 := Fintype.linearIndependent_iff.1
      (b.linearIndependent.map_pow_expChar_pow_of_isSeparable q m) c h1
    apply hw0
    funext k
    have h4 := hc k
    rw [h3 k, map_zero] at h4
    exact pow_eq_zero_iff (pow_ne_zero _ (expChar_pos K q).ne') |>.1 h4.symm
  refine (mul_eq_zero.1 (?_ : _ * W = 0)).resolve_right hW
  have h5 : ∑ j, algebraMap F Ω (b j) * φ (Mx.mulVec w j) = 0 := by
    rw [hw]
    simp
  rw [← h5, eval₂_eq']
  have hbmul : ∀ (c : F) k, c * b k = ∑ j, Algebra.leftMulMatrix b c j k • b j := fun c k ↦ by
    have := b.sum_repr (c * b k)
    rw [← this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [W, Finset.sum_mul, Finset.mul_sum]
  have h6 : ∀ j k, Mx j k = ∑ α ∈ P.support,
      algebraMap K A (Algebra.leftMulMatrix b (P.coeff α) j k) * ∏ i, x i ^ α i := fun j k ↦ by
    change eval₂Hom (algebraMap K A) x (M j k) = _
    simp only [M, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  have h7 : ∀ j, φ (Mx.mulVec w j) = ∑ k, ∑ α ∈ P.support,
      algebraMap K Ω (Algebra.leftMulMatrix b (P.coeff α) j k) * (∏ i, φ (x i) ^ α i) *
        φ (w k) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, h6, map_sum, map_mul, Finset.sum_mul, map_prod, map_pow,
      AlgHom.commutes]
    rfl
  simp only [h7, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h8 := congrArg (algebraMap F Ω) (hbmul (P.coeff α) k)
  rw [map_mul, map_sum] at h8
  calc _ = (algebraMap F Ω (P.coeff α) * algebraMap F Ω (b k)) * (∏ i, φ (x i) ^ α i) *
        φ (w k) := by ring
    _ = _ := by
      rw [h8, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
      ring

-- **Norms are surjective in cyclic extensions of prime degree.**
theorem exists_prod_eq [Algebra.IsSeparable K E] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓK : (ℓ : K) ≠ 0) (σ : E ≃ₐ[K] E) (hσ : orderOf σ = ℓ) {A : Type*} [Field A] [Algebra K A]
    [IsPurelyInseparable K A] (hA : HasFormZeros A) (a : E) (ha0 : a ≠ 0) (ha : σ a = a) :
    ∃ b : E, ∏ i ∈ Finset.range ℓ, (σ ^ i) b = a := by
  classical
  let Z := Subgroup.zpowers σ
  let F := IntermediateField.fixedField Z
  have hF : ∀ x : E, x ∈ F ↔ σ x = x := fun x ↦ by
    constructor
    · exact fun h ↦ h ⟨σ, Subgroup.mem_zpowers σ⟩
    · rintro h ⟨_, n, rfl⟩
      have h1 : (σ : E ≃ₐ[K] E) ∈ MulAction.stabilizer (E ≃ₐ[K] E) x := h
      exact (MulAction.stabilizer (E ≃ₐ[K] E) x).zpow_mem h1 n
  have hcard : Module.finrank F E = ℓ := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hσ]
  have hdim : Module.finrank K E = ℓ * Module.finrank K F := by
    rw [← Module.finrank_mul_finrank K F E, hcard, mul_comm]
  -- products over the orbit of `σ` are invariant
  have hσℓ : σ ^ ℓ = 1 := hσ ▸ pow_orderOf_eq_one σ
  have hcyc : ∀ {R : Type _} [CommMonoid R] (f : ℕ → R), f ℓ = f 0 →
      ∏ i ∈ Finset.range ℓ, f (i + 1) = ∏ i ∈ Finset.range ℓ, f i := fun f hf ↦ by
    obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := hℓ.out.pos; omega⟩
    rw [hm] at hf ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ', hf]
  let e := Module.finBasis K E
  let f := Module.finBasis K F
  let ι := Fin (Module.finrank K E) ⊕ Fin (Module.finrank K F)
  let lin : ℕ → MvPolynomial ι E := fun i ↦ ∑ j, C ((σ ^ i) (e j)) * X (Sum.inl j)
  let P : MvPolynomial ι E :=
    ∏ i ∈ Finset.range ℓ, lin i - C a * (∑ k, C (f k : E) * X (Sum.inr k)) ^ ℓ
  have hlinhom : ∀ {κ : Type} [Fintype κ] (c : κ → E) (s : κ → ι),
      (∑ j, C (c j) * X (s j) : MvPolynomial ι E).IsHomogeneous 1 := fun c s ↦
    IsHomogeneous.sum _ _ _ fun j _ ↦ by simpa using (isHomogeneous_X E (s j)).C_mul (c j)
  have hPhom : P.IsHomogeneous ℓ := by
    refine IsHomogeneous.sub ?_ ?_
    · have := IsHomogeneous.prod (Finset.range ℓ) lin (fun _ ↦ 1) fun i _ ↦ hlinhom _ _
      simpa using this
    · have := ((hlinhom (fun k ↦ (f k : E)) Sum.inr).pow ℓ).C_mul a
      simpa using this
  have hPσ : map (σ : E →+* E) P = P := by
    simp only [P, map_sub, map_prod, map_mul, map_pow, map_sum, map_C, map_X]
    congr 1
    · have h1 : ∀ i, map (σ : E →+* E) (lin i) = lin (i + 1) := fun i ↦ by
        simp only [lin, map_sum, map_mul, map_C, map_X]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        rfl
      simp only [h1]
      exact hcyc lin (by simp only [lin, hσℓ, pow_zero])
    · have h2 : ∀ k, (σ : E →+* E) (f k : E) = f k := fun k ↦ (hF _).1 (f k).2
      have h3 : (σ : E →+* E) a = a := ha
      simp only [h2, h3]
  have hPF : P ∈ Set.range (map (algebraMap F E) : MvPolynomial ι F → MvPolynomial ι E) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
    have h1 : σ (P.coeff α) = P.coeff α := by
      conv_rhs => rw [← hPσ, coeff_map]
      rfl
    exact ⟨⟨_, (hF _).2 h1⟩, rfl⟩
  obtain ⟨P', hP'⟩ := hPF
  have hP'hom : P'.IsHomogeneous ℓ :=
    IsHomogeneous.of_map (algebraMap F E).injective (by rw [hP']; exact hPhom)
  let Ω := AlgebraicClosure E
  have : Algebra.IsAlgebraic K A := inferInstance
  let φ : A →ₐ[K] Ω := IsAlgClosed.lift
  have : Algebra.IsSeparable K F := Algebra.isSeparable_tower_bot_of_isSeparable K F E
  obtain ⟨x, hx0, hx⟩ := exists_zero_of_hasFormZeros (F := F) (Ω := Ω) hA φ hℓ.out.pos P' hP'hom (by
    simp only [ι, Fintype.card_sum, Fintype.card_fin, hdim]
    have : 0 < Module.finrank K F := Module.finrank_pos
    omega)
  have hx' : eval₂ (algebraMap E Ω) (fun i ↦ φ (x i)) P = 0 := by
    rw [← hP', eval₂_map]
    rw [← hx]
    rfl
  simp only [P, lin, eval₂_sub, eval₂_prod, eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X,
    sub_eq_zero] at hx'
  -- a Frobenius power
  obtain ⟨q, hq⟩ := ExpChar.exists K
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap K Ω).injective q
  have : ExpChar E q := expChar_of_injective_algebraMap (algebraMap K E).injective q
  have : ExpChar F q := expChar_of_injective_algebraMap (algebraMap K F).injective q
  obtain ⟨m, c, hc⟩ := exists_uniform_pow (K := K) q x
  have hcΩ : ∀ i, φ (x i) ^ q ^ m = algebraMap E Ω (algebraMap K E (c i)) := fun i ↦ by
    rw [← map_pow φ, ← hc, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  let u : E := ∑ j, algebraMap K E (c (Sum.inl j)) * e j ^ q ^ m
  let v : F := ∑ k, algebraMap K F (c (Sum.inr k)) * f k ^ q ^ m
  have huv : ∏ i ∈ Finset.range ℓ, (σ ^ i) u = a ^ q ^ m * (v : E) ^ ℓ := by
    apply (algebraMap E Ω).injective
    have h1 := congrArg (· ^ q ^ m) hx'
    rw [← Finset.prod_pow, mul_pow, ← pow_mul, mul_comm ℓ, pow_mul, sum_pow_char_pow] at h1
    rw [map_prod, map_mul, map_pow, map_pow]
    refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_) (h1.trans ?_)
    · rw [sum_pow_char_pow, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, hcΩ, map_mul, AlgEquiv.commutes, map_mul, map_pow, map_pow, mul_comm]
    · congr 2
      simp only [v, AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, hcΩ, mul_comm]
      have h2 : algebraMap E Ω (algebraMap K E (c (Sum.inr k)) * (f k : E) ^ q ^ m) =
          algebraMap E Ω (algebraMap K E (c (Sum.inr k))) * algebraMap E Ω (f k : E) ^ q ^ m := by
        rw [map_mul, map_pow]
      exact h2.symm
  have hc0 : c ≠ 0 := fun h ↦ hx0 (funext fun i ↦ by
    have h4 := hc i
    rw [h, Pi.zero_apply, map_zero] at h4
    exact pow_eq_zero_iff (pow_ne_zero _ (expChar_pos K q).ne') |>.1 h4.symm)
  have hue : u = 0 → ∀ j, c (Sum.inl j) = 0 := fun h ↦ Fintype.linearIndependent_iff.1
    (e.linearIndependent.map_pow_expChar_pow_of_isSeparable q m) (fun j ↦ c (Sum.inl j)) (by
      simpa only [Algebra.smul_def] using h)
  have hvf : v = 0 → ∀ k, c (Sum.inr k) = 0 := fun h ↦ Fintype.linearIndependent_iff.1
    (f.linearIndependent.map_pow_expChar_pow_of_isSeparable q m) (fun k ↦ c (Sum.inr k)) (by
      simpa only [Algebra.smul_def] using h)
  have hv0 : v ≠ 0 := fun h ↦ hc0 (by
    have h1 : ∏ i ∈ Finset.range ℓ, (σ ^ i) u = 0 := by
      rw [huv, h, ZeroMemClass.coe_zero, zero_pow hℓ.out.ne_zero, mul_zero]
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h1
    have h2 : u = 0 := (map_eq_zero (σ ^ i)).1 hi
    funext i
    rcases i with j | k
    · exact hue h2 j
    · exact hvf h k)
  have hv0' : (v : E) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hfix : ∀ z : E, σ z = z → ∀ i : ℕ, (σ ^ i) z = z := fun z hz i ↦ by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ]
      change (σ ^ i) (σ z) = z
      rw [hz, ih]
  have hnormfix : ∀ z : E, σ z = z → ∏ i ∈ Finset.range ℓ, (σ ^ i) z = z ^ ℓ := fun z hz ↦ by
    rw [Finset.prod_congr rfl fun i _ ↦ hfix z hz i, Finset.prod_const, Finset.card_range]
  have haq : ∏ i ∈ Finset.range ℓ, (σ ^ i) (u / v) = a ^ q ^ m := by
    simp only [map_div₀, Finset.prod_div_distrib]
    rw [huv, hnormfix _ ((hF _).1 v.2), mul_div_assoc, div_self (pow_ne_zero _ hv0'), mul_one]
  -- combine with `a ^ ℓ`
  have hcop : Nat.Coprime (q ^ m) ℓ := by
    refine Nat.Coprime.pow_left _ ?_
    rcases hq with _ | ⟨hqp⟩
    · exact Nat.coprime_one_left ℓ
    · rw [Nat.coprime_primes hqp hℓ.out]
      rintro rfl
      exact hℓK (CharP.cast_eq_zero K _)
  have hbez := Nat.gcd_eq_gcd_ab (q ^ m) ℓ
  rw [hcop.gcd_eq_one] at hbez
  refine ⟨(u / v) ^ (Nat.gcdA (q ^ m) ℓ) * a ^ (Nat.gcdB (q ^ m) ℓ), ?_⟩
  simp only [map_mul, map_zpow₀, Finset.prod_mul_distrib, Finset.prod_zpow]
  rw [haq, hnormfix a ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ ha0,
    ← hbez, Nat.cast_one, zpow_one]

end Norm

section RatFunc

variable (k' : Type*) [Field k']

-- The rational function field over the algebraic closure, as an extension.
noncomputable abbrev ratFuncAlgebra : Algebra (RatFunc k') (RatFunc (AlgebraicClosure k')) :=
  (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k' (AlgebraicClosure k')))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k' (AlgebraicClosure k')).injective))).toAlgebra

theorem isPurelyInseparable_ratFunc [IsSepClosed k'] :
    letI := ratFuncAlgebra k'
    IsPurelyInseparable (RatFunc k') (RatFunc (AlgebraicClosure k')) := by
  let _ := ratFuncAlgebra k'
  let kb := AlgebraicClosure k'
  obtain ⟨q, hq⟩ := ExpChar.exists k'
  have : ExpChar (RatFunc k') q :=
    expChar_of_injective_algebraMap (algebraMap k' (RatFunc k')).injective q
  have : ExpChar (RatFunc kb) q := expChar_of_injective_algebraMap
    (algebraMap (RatFunc k') (RatFunc kb)).injective q
  have hmap : ∀ p : Polynomial k', algebraMap (RatFunc k') (RatFunc kb)
      (algebraMap (Polynomial k') (RatFunc k') p) =
        algebraMap (Polynomial kb) (RatFunc kb) (p.map (algebraMap k' kb)) := fun p ↦ by
    change RatFunc.mapRingHom _ _ _ = _
    rw [RatFunc.coe_mapRingHom_eq_coe_map]
    have h1 := RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap k' kb))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap k' kb).injective)) p 1
    rw [map_one, map_one, map_one, div_one, div_one] at h1
    exact h1
  let T := perfectClosure (RatFunc k') (RatFunc kb)
  have hpoly : ∀ p : Polynomial kb, algebraMap (Polynomial kb) (RatFunc kb) p ∈ T := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add]; exact T.add_mem hp hr
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine T.mul_mem ?_ (T.pow_mem ?_ n)
      · rw [mem_perfectClosure_iff_pow_mem q]
        obtain ⟨m, c, hc⟩ := IsPurelyInseparable.pow_mem k' q a
        refine ⟨m, algebraMap (Polynomial k') (RatFunc k') (Polynomial.C c), ?_⟩
        rw [hmap, Polynomial.map_C, hc, ← map_pow, ← map_pow]
      · have h1 := hmap Polynomial.X
        rw [Polynomial.map_X] at h1
        rw [← h1]
        exact T.algebraMap_mem _
  have hT : ∀ x, x ∈ T := fun x ↦ by
    induction x using RatFunc.induction_on with
    | f p r hr => exact T.div_mem (hpoly p) (hpoly r)
  rw [isPurelyInseparable_iff_pow_mem _ q]
  exact fun x ↦ (mem_perfectClosure_iff_pow_mem q).1 (hT x)

-- **Norms are surjective over `k'(t)`.**
theorem normSurjective_ratFunc [IsSepClosed k'] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓk : (ℓ : k') ≠ 0)
    (L : Type*) [Field L] [Algebra (RatFunc k') L] [IsGalois (RatFunc k') L] :
    NormSurjective (RatFunc k') L ℓ := by
  intro U σ hU hσU hσℓ huniq a ha0 haU haσ
  let K := RatFunc k'
  let E : IntermediateField K L := IntermediateField.fixedField U
  have hE : E.fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField
    ⟨U, U.isClosed_of_isOpen hU⟩
  have hEfin : FiniteDimensional K E := (InfiniteGalois.isOpen_iff_finite E).1 (by rwa [hE])
  have hσE : ∀ x ∈ E, σ x ∈ E := by
    rintro x hx ⟨u, hu⟩
    have h1 : (σ⁻¹ * u * σ) x = x := hx ⟨_, hσU u hu⟩
    have h2 := congrArg σ h1
    change σ (σ⁻¹ (u (σ x))) = σ x at h2
    rwa [show σ (σ⁻¹ (u (σ x))) = u (σ x) from σ.apply_symm_apply _] at h2
  let σ₀ : E →ₐ[K] E := (σ.toAlgHom.comp E.val).codRestrict E.toSubalgebra fun x ↦ hσE x x.2
  let σE : E ≃ₐ[K] E := AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀)
  have hσE1 : ∀ x : E, ((σE x : E) : L) = σ x := fun _ ↦ rfl
  have hpow : ∀ (i : ℕ) (x : E), (((σE ^ i) x : E) : L) = (σ ^ i) (x : L) := fun i ↦ by
    induction i with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      rw [pow_succ, pow_succ]
      change (((σE ^ i) (σE x) : E) : L) = (σ ^ i) (σ x)
      rw [ih, hσE1]
  have hord : orderOf σE = ℓ := by
    refine orderOf_eq_prime (AlgEquiv.ext fun x ↦ Subtype.ext ?_) fun h ↦ ?_
    · rw [hpow]
      exact x.2 ⟨_, hσℓ⟩
    · have h1 : σ ∈ U := by
        rw [← hE, IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have := congrArg (fun τ : E ≃ₐ[K] E ↦ ((τ ⟨x, hx⟩ : E) : L)) h
        exact this
      exact absurd (huniq 0 hℓ.out.pos 1 hℓ.out.one_lt (by simpa using h1)) zero_ne_one
  let _ := ratFuncAlgebra k'
  have := isPurelyInseparable_ratFunc k'
  have hℓK : (ℓ : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k' K)]
    exact (map_ne_zero _).2 hℓk
  have haE : a ∈ E := fun u ↦ haU u u.2
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  obtain ⟨b, hb⟩ := exists_prod_eq hℓK σE hord (A := RatFunc (AlgebraicClosure k'))
    (fun n d f hf hd hn ↦ FieldTheory.TsenWanted.tsen _ n d f hf hd hn) ⟨a, haE⟩
    (fun h ↦ ha0 (congrArg Subtype.val h)) (Subtype.ext haσ)
  refine ⟨b, fun u hu ↦ b.2 ⟨u, hu⟩, ?_⟩
  have h1 := congrArg E.val hb
  rw [map_prod] at h1
  refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_) h1
  exact (hpow i b).symm

-- **Cohomological dimension of `k'(t)`** in the form of two-cocycles with constant coefficients.
theorem vanishTwoConst_ratFunc [IsSepClosed k'] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓk : (ℓ : k') ≠ 0)
    (L : Type*) [Field L] [Algebra (RatFunc k') L] [IsGalois (RatFunc k') L] [IsSepClosed L]
    (H : Subgroup Gal(L/(RatFunc k'))) (hH : IsOpen (H : Set Gal(L/(RatFunc k')))) :
    VanishTwoConst ℓ H Gal(L/(RatFunc k')) := by
  have : NeZero (ℓ : k') := ⟨hℓk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (M := k') (n := ℓ)
  have hℓK : (ℓ : RatFunc k') ≠ 0 := by
    rw [← map_natCast (algebraMap k' (RatFunc k'))]
    exact (map_ne_zero _).2 hℓk
  exact vanishTwoConst_of_normSurjective hℓK
    (hζ.map_of_injective (algebraMap k' (RatFunc k')).injective)
    (normSurjective_ratFunc k' hℓk L) H hH

end RatFunc

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing

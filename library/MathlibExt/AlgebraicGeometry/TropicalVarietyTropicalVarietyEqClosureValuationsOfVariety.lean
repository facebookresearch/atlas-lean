/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.TropicalVariety

import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Topology.Instances.Rat
import Mathlib.RingTheory.Nullstellensatz
import MathlibExt.RingTheory.Valuation.FlatFiniteTypeLifting
import MathlibExt.RingTheory.Valuation.ResidueField

/-!
# Fundamental Theorem of Tropical Algebraic Geometry

The tropical variety of a Laurent polynomial ideal equals the closure of the coordinatewise
valuations of its torus points over an algebraically closed, nontrivially valued field.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

variable {K : Type*} [Field K] {n : ℕ}

private lemma closure_valuations_subset_tropicalVariety [IsAlgClosed K]
    (v : AddValuation K (WithTop ℝ)) (hv : ∃ x : K, x ≠ 0 ∧ v x ≠ 0)
    (I : Ideal (LaurentPoly K n)) :
    closure (valuationsOfVariety v I) ⊆ tropicalVariety v I := by
  intro w hw
  simp only [tropicalVariety, Set.mem_iInter]
  intro f hf hne
  rw [tropicalHypersurface_eq_closure_valuationsOfZeros v hv f hne]
  apply closure_mono _ hw
  rintro a ⟨y, hy, ha⟩
  exact ⟨y, hy f hf, ha⟩

/-- Let `K` be an algebraically closed field, `V` a valuation subring of `K` and `A` a commutative
`V`-algebra that is of finite type and torsion-free over `V`. If the maximal ideal of `V` does not
generate the unit ideal of `A`, then there is a `V`-algebra homomorphism from `A` to `V`. -/
private lemma exists_specialization_of_torsionFree (V : ValuationSubring K) [IsAlgClosed K]
    (A : Type*) [CommRing A]
    [Algebra V A] [Algebra.FiniteType V A] [Module.IsTorsionFree V A]
    (hm : (IsLocalRing.maximalIdeal V).map (algebraMap V A) ≠ ⊤) :
    Nonempty (A →ₐ[V] V) := by
  obtain ⟨q, hqm, hq⟩ := Ideal.exists_le_maximal _ hm
  let : Field (A ⧸ q) := Ideal.Quotient.field q
  let : Algebra (IsLocalRing.ResidueField V) (A ⧸ q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hq)
  let : IsScalarTower V (IsLocalRing.ResidueField V) (A ⧸ q) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType (IsLocalRing.ResidueField V) (A ⧸ q) :=
    .of_restrictScalars_finiteType V (IsLocalRing.ResidueField V) _
  have : Module.Finite (IsLocalRing.ResidueField V) (A ⧸ q) :=
    finite_of_finite_type_of_isJacobsonRing (IsLocalRing.ResidueField V) _
  have : IsAlgClosed (IsLocalRing.ResidueField V) := V.isAlgClosed_residueField
  let e := AlgEquiv.ofBijective (Algebra.ofId (IsLocalRing.ResidueField V) (A ⧸ q))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : Module.Flat V A := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  obtain ⟨s, _⟩ := ValuationRing.exists_algHom_lift_residue_of_flat_of_finiteType V K A
    ((e.symm.toAlgHom.restrictScalars V).comp (Ideal.Quotient.mkₐ V q))
  exact ⟨s⟩

open scoped BigOperators
open Filter Topology

private def weightDot (w : Fin n → ℝ) (u : Fin n → ℤ) : ℝ :=
  ∑ i, (u i : ℝ) * w i

private lemma weightDot_add (w : Fin n → ℝ) (u u' : Fin n → ℤ) :
    weightDot w (u + u') = weightDot w u + weightDot w u' := by
  simp [weightDot, Int.cast_add, add_mul, Finset.sum_add_distrib]

private lemma positive_terms_sum (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → LaurentPoly K n)
    (hf : ∀ j ∈ s, ∀ u, 0 < tropTerm v (f j) w u) :
    ∀ u, 0 < tropTerm v (∑ j ∈ s, f j) w u := by
  intro u
  change 0 < v ((∑ j ∈ s, f j).coeff u) + (weightDot w u : WithTop ℝ)
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have he : ((-weightDot w u : ℝ) : WithTop ℝ) + (weightDot w u : WithTop ℝ) = 0 := by
    rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  rw [← he]
  apply (add_lt_add_iff_left_of_ne_top WithTop.coe_ne_top).mpr
  apply v.map_lt_sum WithTop.coe_ne_top
  intro j hj
  apply (add_lt_add_iff_left_of_ne_top WithTop.coe_ne_top).mp
  rw [he]
  exact hf j hj u

private lemma positive_terms_single_mul (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (f : LaurentPoly K n) (u : Fin n → ℤ) (a : K)
    (hf : ∀ t, 0 < tropTerm v f w t)
    (ha : 0 ≤ v a + (weightDot w u : WithTop ℝ)) :
    ∀ t, 0 < tropTerm v (f * AddMonoidAlgebra.single u a) w t := by
  intro t
  have ht := hf (t - u)
  have he : weightDot w t = weightDot w (t - u) + weightDot w u := by
    rw [← weightDot_add, sub_add_cancel]
  change 0 < v ((f * AddMonoidAlgebra.single u a).coeff t) + (weightDot w t : WithTop ℝ)
  rw [AddMonoidAlgebra.coeff_mul_single_apply, v.map_mul, he, WithTop.coe_add, add_add_add_comm]
  exact lt_of_lt_of_le ht (le_add_of_nonneg_right ha)

private lemma positive_terms_eval (v : AddValuation K (WithTop ℝ))
    (w : Fin n → ℝ) {σ : Type*} (u : σ → Fin n → ℤ) (a : σ → K)
    (ha : ∀ i, 0 ≤ v (a i) + (weightDot w (u i) : WithTop ℝ))
    (q : MvPolynomial σ v.toValuation.valuationSubring)
    (hq : ∀ d, 0 < v (q.coeff d : K)) :
    ∀ t, 0 < tropTerm v
      (MvPolynomial.aeval (fun i ↦ AddMonoidAlgebra.single (u i) (a i)) q) w t := by
  classical
  let Φ : MvPolynomial σ v.toValuation.valuationSubring →ₐ[v.toValuation.valuationSubring]
      LaurentPoly K n := MvPolynomial.aeval fun i ↦ AddMonoidAlgebra.single (u i) (a i)
  change ∀ t, 0 < tropTerm v (Φ q) w t
  have hm (d : σ →₀ ℕ) (b : v.toValuation.valuationSubring) (hb : 0 < v (b : K)) :
      ∀ t, 0 < tropTerm v (Φ (MvPolynomial.monomial d b)) w t := by
    have hc : ∀ t, 0 < tropTerm v (Φ (MvPolynomial.C b)) w t := by
      intro t
      change 0 < v ((Φ (MvPolynomial.C b)).coeff t) + (weightDot w t : WithTop ℝ)
      dsimp only [Φ]
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply
        v.toValuation.valuationSubring K (LaurentPoly K n)]
      change 0 < v ((AddMonoidAlgebra.single (0 : Fin n → ℤ) (b : K)).coeff t) +
        (weightDot w t : WithTop ℝ)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst t
        simpa [weightDot] using hb
      · simp
    have hprod (s : Finset σ) :
        ∀ t, 0 < tropTerm v (Φ (MvPolynomial.C b) *
          ∏ i ∈ s, AddMonoidAlgebra.single (u i) (a i) ^ d i) w t := by
      induction s using Finset.induction_on with
      | empty => simpa using hc
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, mul_left_comm, ← mul_comm]
        generalize (d i) = j
        induction j with
        | zero => simpa using ih
        | succ j hj =>
          rw [pow_succ, ← mul_assoc]
          exact positive_terms_single_mul v w _ _ _ hj (ha i)
    simpa only [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow,
      MvPolynomial.aeval_X, Φ] using hprod d.support
  conv in Φ q => rw [q.as_sum, map_sum]
  exact positive_terms_sum v w _ _ fun d _ ↦ hm d _ (hq d)

private lemma not_mem_hypersurface_one_sub (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    {f : LaurentPoly K n} (hf : ∀ u, 0 < tropTerm v f w u) :
    (1 - f : LaurentPoly K n) ≠ 0 ∧ w ∉ tropicalHypersurface v (1 - f) := by
  classical
  have h₀ : 0 < v (f.coeff 0) := by simpa [tropTerm] using hf 0
  have hc₀ : (1 - f).coeff 0 = 1 - f.coeff 0 := by
    simp [AddMonoidAlgebra.one_def]
  have hv₀ : v ((1 - f).coeff 0) = 0 := by
    rw [hc₀, v.map_sub_eq_of_lt_left (by simpa using h₀), v.map_one]
  have hzero : tropTerm v (1 - f) w 0 = 0 := by
    unfold tropTerm
    rw [hv₀]
    simp
  have hn (u : Fin n → ℤ) (hu : u ≠ 0) : 0 < tropTerm v (1 - f) w u := by
    simpa [tropTerm, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, hu.symm] using hf u
  have hmem : 0 ∈ (1 - f).coeff.support := Finsupp.mem_support_iff.mpr <| by
    intro e
    rw [e, v.map_zero] at hv₀
    exact WithTop.top_ne_zero hv₀
  refine ⟨fun eq ↦ by simp [eq] at hmem, ?_⟩
  rintro ⟨a, _, b, _, hab, he, hmin⟩
  have ha : a = 0 := by
    by_contra h
    exact (hn _ h).not_ge ((hmin 0 hmem).trans_eq hzero)
  subst a
  exact (hn _ (Ne.symm hab)).ne (hzero.symm.trans he)

private def coordinateExponent (i : Fin n) : Fin n → ℤ := Pi.single i 1

private def coordinateMonomial (i : Fin n) : (LaurentPoly K n)ˣ :=
  (AddMonoidAlgebra.of K (Fin n → ℤ)).toHomUnits (Multiplicative.ofAdd (coordinateExponent i))

private lemma monomial_product (u : Fin n → ℤ) :
    (∏ i, coordinateMonomial (K := K) i ^ u i : (LaurentPoly K n)ˣ).val =
      AddMonoidAlgebra.single u 1 := by
  classical
  let F := (AddMonoidAlgebra.of K (Fin n → ℤ)).toHomUnits
  have h : (∏ i, Multiplicative.ofAdd (coordinateExponent i) ^ u i) =
      Multiplicative.ofAdd u := by
    apply Multiplicative.toAdd.injective
    ext j
    simp [coordinateExponent, Pi.single_apply, mul_comm]
  change ((∏ i, F (Multiplicative.ofAdd (coordinateExponent i)) ^ u i :
    (LaurentPoly K n)ˣ) : LaurentPoly K n) = _
  simp only [← map_zpow, ← map_prod, h]
  rfl

/-- Evaluating a Laurent polynomial at the images of the coordinate characters under a
`K`-algebra homomorphism to `K` gives its image under that homomorphism. -/
public lemma evalTorus_eq_algHom (f : LaurentPoly K n) (η : LaurentPoly K n →ₐ[K] K) :
    evalTorus f (fun i ↦ (η.toMonoidHom.comp (AddMonoidAlgebra.of K (Fin n → ℤ))).toHomUnits
      (.ofAdd (Pi.single i 1))) = η f := by
  change evalTorus f (fun i ↦ (coordinateMonomial (K := K) i).map η.toMonoidHom) = η f
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp only [evalTorus, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have he := congrArg η (monomial_product (K := K) u)
  have he' : (↑(∏ i, ((coordinateMonomial (K := K) i).map η.toMonoidHom) ^ u i) : K) =
      η (AddMonoidAlgebra.single u 1) := by
    simp_rw [← map_zpow (Units.map η.toMonoidHom), ← map_prod (Units.map η.toMonoidHom)]
    exact he
  rw [he']
  rw [← mul_one (f.coeff u), ← AddMonoidAlgebra.smul_single', map_smul, smul_eq_mul]
  simp

private lemma scaled_polynomial_surjective (a b : Fin n → Kˣ) :
    Function.Surjective (MvPolynomial.aeval
      (Sum.elim (fun i ↦ AddMonoidAlgebra.single (coordinateExponent i) (a i : K))
        (fun i ↦ AddMonoidAlgebra.single (-coordinateExponent i) (b i : K))) :
        MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] LaurentPoly K n) := by
  classical
  let φ : MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] LaurentPoly K n := MvPolynomial.aeval
    (Sum.elim (fun i ↦ AddMonoidAlgebra.single (coordinateExponent i) (a i : K))
      (fun i ↦ AddMonoidAlgebra.single (-coordinateExponent i) (b i : K)))
  change Function.Surjective φ
  have hp (i : Fin n) : (coordinateMonomial (K := K) i).val ∈ φ.range := by
    refine ⟨MvPolynomial.C ((a i : K)⁻¹) * MvPolynomial.X (.inl i), ?_⟩
    simp [φ, coordinateMonomial]
  have hn (i : Fin n) : ((coordinateMonomial (K := K) i)⁻¹ : (LaurentPoly K n)ˣ).val ∈ φ.range := by
    refine ⟨MvPolynomial.C ((b i : K)⁻¹) * MvPolynomial.X (.inr i), ?_⟩
    have he : ((coordinateMonomial (K := K) i)⁻¹).val =
        AddMonoidAlgebra.single (-coordinateExponent i) 1 := by
      unfold coordinateMonomial
      rw [← map_inv]
      rfl
    rw [he]
    simp [φ]
  intro f
  change f ∈ φ.range
  induction f using AddMonoidAlgebra.induction_on with
  | of u =>
    rw [AddMonoidAlgebra.of_apply, ← monomial_product]
    change (Units.coeHom _ (∏ i, coordinateMonomial i ^ u i)) ∈ φ.range
    rw [map_prod]
    apply Subalgebra.prod_mem
    intro i _
    cases u i with
    | ofNat m => simpa using φ.range.pow_mem (hp i) m
    | negSucc m => simpa [zpow_negSucc] using φ.range.pow_mem (hn i) (m + 1)
  | add _ _ hx hy => exact φ.range.add_mem hx hy
  | smul _ _ hx => exact φ.range.smul_mem hx _

private lemma exists_value_between [IsAlgClosed K] (v : AddValuation K (WithTop ℝ))
    (hv : ∃ x : K, x ≠ 0 ∧ v x ≠ 0) {s t : ℝ} (hst : s < t) :
    ∃ a : Kˣ, (s : WithTop ℝ) < v (a : K) ∧ v (a : K) < t := by
  obtain ⟨x, hx, hvx⟩ := hv
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  have hr₀ : r ≠ 0 := by
    intro h
    exact hvx (by simpa [h] using hr.symm)
  have hd : DenseRange (fun q : ℚ ↦ (q : ℝ) * r) :=
    (Homeomorph.mulRight₀ r hr₀).surjective.denseRange.comp Rat.denseRange_cast (by fun_prop)
  obtain ⟨x', ⟨hl, hu⟩, ⟨q, hq⟩⟩ :=
    hd.inter_open_nonempty (Set.Ioo s t) isOpen_Ioo (Set.nonempty_Ioo.mpr hst)
  subst x'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x q.den_pos
  have hz₀ : z ≠ 0 := by
    rintro rfl
    exact hx (by simpa [q.den_nz] using hz.symm)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hz₀)
  have hcr : (q.den : ℝ) * c = r := by
    have he := congrArg v hz
    rw [v.map_pow, ← hc, ← hr, ← WithTop.coe_nsmul] at he
    simpa [nsmul_eq_mul] using WithTop.coe_injective he
  have hp (j : ℕ) : v (z ^ j) = (((j : ℝ) * c : ℝ) : WithTop ℝ) := by
    rw [v.map_pow, ← hc, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hzpow (j : ℤ) : v (z ^ j) = (((j : ℝ) * c : ℝ) : WithTop ℝ) := by
    cases j with
    | ofNat j => simpa using hp j
    | negSucc j =>
      rw [zpow_negSucc, v.map_inv, hp, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1
      push_cast
      ring
  have hzr : v (z ^ q.num) = ((q : ℝ) * r : ℝ) := by
    rw [hzpow]
    congr 1
    rw [Rat.cast_def, ← hcr]
    field_simp
  refine ⟨Units.mk0 (z ^ q.num) (zpow_ne_zero _ hz₀), ?_, ?_⟩
  · rw [Units.val_mk0, hzr]
    exact WithTop.coe_lt_coe.mpr hl
  · rw [Units.val_mk0, hzr]
    exact WithTop.coe_lt_coe.mpr hu

private lemma approximate_valuation [IsAlgClosed K] (v : AddValuation K (WithTop ℝ))
    (hv : ∃ x : K, x ≠ 0 ∧ v x ≠ 0) (I : Ideal (LaurentPoly K n))
    {w : Fin n → ℝ} (hw : w ∈ tropicalVariety v I) {ε : ℝ} (hε : 0 < ε) :
    ∃ w' ∈ valuationsOfVariety v I, ∀ i, |w' i - w i| < ε := by
  classical
  have hI (f : LaurentPoly K n) (hf : f ∈ I) (hn : f ≠ 0) :
      w ∈ tropicalHypersurface v f := by
    simp only [tropicalVariety, Set.mem_iInter] at hw
    exact hw f hf hn
  have hproper : I ≠ ⊤ := by
    intro ht
    have H := hI 1 (by simp [ht]) one_ne_zero
    simp [tropicalHypersurface, AddMonoidAlgebra.one_def]
      at H
  choose a ha₁ ha₂ using fun i : Fin n ↦ exists_value_between v hv
    (show -w i < -w i + ε by linarith)
  choose b hb₁ hb₂ using fun i : Fin n ↦ exists_value_between v hv
    (show w i < w i + ε by linarith)
  let V := v.toValuation.valuationSubring
  let A := LaurentPoly K n ⧸ I
  let σ := Fin n ⊕ Fin n
  let u : σ → Fin n → ℤ := Sum.elim coordinateExponent (fun i ↦ -coordinateExponent i)
  let c : σ → K := Sum.elim (fun i ↦ (a i : K)) (fun i ↦ (b i : K))
  let g : σ → LaurentPoly K n := fun i ↦ AddMonoidAlgebra.single (u i) (c i)
  let φ : MvPolynomial σ V →ₐ[V] LaurentPoly K n := MvPolynomial.aeval g
  let φK : MvPolynomial σ K →ₐ[K] LaurentPoly K n := MvPolynomial.aeval g
  let ψ := (Ideal.Quotient.mkₐ V I).comp φ
  let ψK := (Ideal.Quotient.mkₐ K I).comp φK
  let B := ψ.range
  let ψB : MvPolynomial σ V →ₐ[V] B := ψ.rangeRestrict
  have hψK : Function.Surjective ψK := by
    have he : g = Sum.elim
        (fun i ↦ AddMonoidAlgebra.single (coordinateExponent i) (a i : K))
        (fun i ↦ AddMonoidAlgebra.single (-coordinateExponent i) (b i : K)) := by
      funext i
      cases i <;> rfl
    have hφK : Function.Surjective φK := by
      change Function.Surjective (MvPolynomial.aeval g : MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] _)
      rw [he]
      exact scaled_polynomial_surjective a b
    exact Ideal.Quotient.mk_surjective.comp hφK
  have hmap : ψK.toRingHom.comp (MvPolynomial.map (algebraMap V K)) = ψ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψK (MvPolynomial.map (algebraMap V K) (MvPolynomial.C r)) = ψ (MvPolynomial.C r)
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
        ← MvPolynomial.algebraMap_eq, ψK.commutes, ψ.commutes]
      exact (IsScalarTower.algebraMap_apply V K A r).symm
    · intro i
      simp [ψK, ψ, φK, φ]
  have hpositive (i : σ) : 0 ≤ v (c i) + (weightDot w (u i) : WithTop ℝ) := by
    have hdot (j : Fin n) : weightDot w (coordinateExponent j) = w j := by
      simp [weightDot, coordinateExponent, Pi.single_apply, Finset.sum_ite_eq']
    cases i with
    | inl i =>
      change 0 ≤ v (a i : K) + (weightDot w (coordinateExponent i) : WithTop ℝ)
      rw [hdot]
      have h := (add_lt_add_iff_left_of_ne_top (a := (w i : WithTop ℝ))
        WithTop.coe_ne_top).mpr (ha₁ i)
      simpa only [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero] using h.le
    | inr i =>
      change 0 ≤ v (b i : K) + (weightDot w (-coordinateExponent i) : WithTop ℝ)
      have he : weightDot w (-coordinateExponent i) = -w i := by
        rw [← hdot]
        simp only [weightDot, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      rw [he]
      have h := (add_lt_add_iff_left_of_ne_top (a := ((-w i : ℝ) : WithTop ℝ))
        WithTop.coe_ne_top).mpr (hb₁ i)
      simpa only [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero] using h.le
  have hm : (IsLocalRing.maximalIdeal V).map (algebraMap V B) ≠ ⊤ := by
    intro he
    let J := (IsLocalRing.maximalIdeal V).map (algebraMap V (MvPolynomial σ V))
    have hJ : J.map ψB.toRingHom = ⊤ := by
      dsimp only [J]
      rw [Ideal.map_map]
      have hcomp : ψB.toRingHom.comp (algebraMap V (MvPolynomial σ V)) = algebraMap V B :=
        ψB.comp_algebraMap
      exact (congrArg ((IsLocalRing.maximalIdeal V).map) hcomp).trans he
    have h₁ : (1 : B) ∈ J.map ψB.toRingHom := hJ.symm ▸ Submodule.mem_top
    obtain ⟨p, hp, hp₁⟩ := (Ideal.mem_map_iff_of_surjective ψB.toRingHom
      ψ.rangeRestrict_surjective).mp h₁
    let red := MvPolynomial.map (IsLocalRing.residue V) (σ := σ)
    have hred : J ≤ RingHom.ker red := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change red (MvPolynomial.C r) = 0
      dsimp only [red]
      rw [MvPolynomial.map_C, (IsLocalRing.residue_eq_zero_iff _).mpr hr, map_zero]
    have hcoeff (d : σ →₀ ℕ) : 0 < v (p.coeff d : K) := by
      have hp₀ : red p = 0 := hred hp
      have hd : IsLocalRing.residue V (p.coeff d) = 0 := by
        simpa [red, MvPolynomial.coeff_map] using congrArg (fun q ↦ q.coeff d) hp₀
      exact v.toValuation.mem_maximalIdeal_iff.mp ((IsLocalRing.residue_eq_zero_iff _).mp hd)
    have hfpos : ∀ u, 0 < tropTerm v (φ p) w u := positive_terms_eval v w u c hpositive p hcoeff
    have hIp : 1 - φ p ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have he : Ideal.Quotient.mk I (φ p) = 1 := congrArg Subtype.val hp₁
      rw [map_sub, map_one, he, sub_self]
    obtain ⟨hne, hnot⟩ := not_mem_hypersurface_one_sub v w hfpos
    exact hnot (hI _ hIp hne)
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hproper
  have : Algebra.FiniteType V B := .of_surjective ψB ψ.rangeRestrict_surjective
  have : Module.IsTorsionFree V A := Module.IsTorsionFree.trans_faithfulSMul V K A
  have : Module.IsTorsionFree V B :=
    (show Function.Injective (B.val : B → A) from Subtype.val_injective).moduleIsTorsionFree
      B.val (fun _ _ ↦ rfl)
  obtain ⟨s⟩ := exists_specialization_of_torsionFree V B hm
  let M := (nonZeroDivisors V).map (algebraMap V B)
  have hunit (r : M) : IsUnit ((algebraMap B A) r) := by
    obtain ⟨d, hd, he⟩ := r.property
    rw [← he, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply V K A]
    exact (isUnit_iff_ne_zero.mpr (fun hz ↦ nonZeroDivisors.ne_zero hd
      (Subtype.ext hz))).map _
  let : Algebra (MvPolynomial σ V) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  have : IsFractionRing V K := inferInstanceAs (IsFractionRing v.toValuation.valuationSubring K)
  have : IsLocalization ((nonZeroDivisors V).map (MvPolynomial.C (σ := σ)))
      (MvPolynomial σ K) := MvPolynomial.isLocalization _ K
  have : IsLocalization M A := by
    refine (isLocalization_iff M A).mpr ⟨hunit, ?_, fun h ↦ ⟨1, by simpa using
      (Subtype.val_injective h : _ = _)⟩⟩
    intro x
    obtain ⟨p, rfl⟩ := hψK x
    obtain ⟨⟨q, d⟩, hd⟩ := IsLocalization.surj
      ((nonZeroDivisors V).map (MvPolynomial.C (σ := σ))) p
    obtain ⟨r, hr, he⟩ := d.property
    refine ⟨(ψB q, ⟨algebraMap V B r, Submonoid.mem_map_of_mem _ hr⟩), ?_⟩
    have h := congrArg ψK hd
    simp only [← he, MvPolynomial.algebraMap_def, MvPolynomial.map_C, map_mul] at h
    have hcomp := DFunLike.congr_fun hmap q
    change ψK (MvPolynomial.map (algebraMap V K) q) = ψ q at hcomp
    rw [hcomp, ← MvPolynomial.algebraMap_eq, ψK.commutes,
      ← IsScalarTower.algebraMap_apply V K A] at h
    exact h
  let sK : A →+* K := IsLocalization.lift (M := M) (g := (algebraMap V K).comp s.toRingHom)
    (fun r ↦ by
      obtain ⟨d, hd, he⟩ := r.property
      rw [← he, RingHom.comp_apply]
      change IsUnit (algebraMap V K (s (algebraMap V B d)))
      rw [s.commutes, Algebra.algebraMap_self_apply]
      exact isUnit_iff_ne_zero.mpr fun hz ↦ nonZeroDivisors.ne_zero hd (Subtype.ext hz))
  have hs (z : B) : sK (z : A) = (s z : K) := IsLocalization.lift_eq _ z
  have hsK : sK.comp (algebraMap K A) = RingHom.id K := by
    apply IsFractionRing.ringHom_ext (A := V)
    intro r
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply V K A,
      IsScalarTower.algebraMap_apply V B A]
    change sK (↑(algebraMap V B r) : A) = (r : K)
    rw [hs, s.commutes, Algebra.algebraMap_self_apply]
  let η : LaurentPoly K n →ₐ[K] K :=
    ⟨sK.comp (Ideal.Quotient.mk I), fun d ↦ DFunLike.congr_fun hsK d⟩
  let y (i : Fin n) : Kˣ := (coordinateMonomial (K := K) i).map η.toMonoidHom
  have hyinv (i : Fin n) :
      (y i : K)⁻¹ = η (AddMonoidAlgebra.single (-coordinateExponent i) 1) := by
    rw [← Units.val_inv_eq_inv_val]
    dsimp only [y, coordinateMonomial]
    rw [← map_inv, ← map_inv]
    rfl
  have hnonneg (i : σ) : 0 ≤ v (c i * η (AddMonoidAlgebra.single (u i) 1)) := by
    have H := (s (ψB (MvPolynomial.X i))).property
    change 0 ≤ v (s (ψB (MvPolynomial.X i)) : K) at H
    rw [← hs] at H
    change 0 ≤ v (η (φ (MvPolynomial.X i))) at H
    rw [MvPolynomial.aeval_X] at H
    have hscale : c i • AddMonoidAlgebra.single (u i) (1 : K) = g i := by simp [g]
    rwa [← hscale, map_smul, smul_eq_mul] at H
  have hplus (i : Fin n) : 0 ≤ v ((a i : K) * (y i : K)) := hnonneg (.inl i)
  have hminus (i : Fin n) : 0 ≤ v ((b i : K) * (y i : K)⁻¹) := hyinv i ▸ hnonneg (.inr i)
  choose w' hw' using fun i ↦ WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (y i).ne_zero)
  refine ⟨w', ⟨y, fun f hf ↦ ?_, fun i ↦ (hw' i).symm⟩, fun i ↦ ?_⟩
  · apply (evalTorus_eq_algHom f η).trans
    change sK (Ideal.Quotient.mk I f) = 0
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
  · obtain ⟨ra, hra⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (a i).ne_zero)
    obtain ⟨rb, hrb⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (b i).ne_zero)
    have h₁ := hplus i
    have h₂ := hminus i
    rw [v.map_mul, ← hra, ← hw' i, ← WithTop.coe_add] at h₁
    rw [v.map_mul, v.map_inv, ← hrb, ← hw' i,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add] at h₂
    have ha := WithTop.coe_lt_coe.mp (hra.trans_lt (ha₂ i))
    have hb := WithTop.coe_lt_coe.mp (hrb.trans_lt (hb₂ i))
    have h₁' : 0 ≤ ra + w' i := WithTop.coe_le_coe.mp h₁
    have h₂' : 0 ≤ rb + -w' i := WithTop.coe_le_coe.mp h₂
    rw [abs_lt]
    constructor <;> linarith

/-- **Fundamental Theorem of Tropical Algebraic Geometry** (Maclagan–Sturmfels, *Introduction to
Tropical Geometry*, draft of 4 November 2009, Theorem 3.2.4, equality of sets 1 and 3). Let `K`
be an algebraically closed field with a nontrivial valuation `val : K → ℝ ∪ {∞}`, `I` an ideal of
Laurent polynomials and `X = V(I) ⊆ (K^*)ⁿ`. Then the tropical variety
`trop(X) = ⋂_{f ∈ I} trop(V(f))` equals the closure in `ℝⁿ` of the set of coordinatewise
valuations of the points of `X`. -/
public theorem tropicalVariety_eq_closure_valuationsOfVariety [IsAlgClosed K]
    (v : AddValuation K (WithTop ℝ)) (_hv : ∃ x : K, x ≠ 0 ∧ v x ≠ 0)
    (I : Ideal (LaurentPoly K n)) :
    tropicalVariety v I = closure (valuationsOfVariety v I)
    := by
  refine Set.Subset.antisymm ?_ (closure_valuations_subset_tropicalVariety v _hv I)
  intro w hw
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w', hw', hdist⟩ := approximate_valuation v _hv I hw hε
  refine ⟨w', hw', ?_⟩
  rw [dist_comm, dist_pi_lt_iff hε]
  simpa [Real.dist_eq] using hdist

end MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

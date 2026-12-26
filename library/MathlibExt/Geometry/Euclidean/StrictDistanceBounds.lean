/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.BarJointRigidity
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# Strict distance bounds and generic rigidity

Choose a maximal algebraically independent family of squared edge lengths. At a generic
configuration, fixing this family gives only finitely many choices for every other edge
length, hence locally fixes all of them. A further independent squared distance could vary
freely nearby by the submersion theorem. Thus local finiteness forces every squared distance
to be algebraic over the chosen family, giving global finiteness.
-/

open Filter Topology MvPolynomial

namespace MathlibExt.Geometry.BarJointRigidityWanted

section PolynomialMaps

variable {ι σ : Type*}

open KaehlerDifferential in
-- A transcendence basis gives a basis of differentials: the rational function field is
-- a localization and its algebraic extension to the reals is separable.
private theorem derivation_on_independent {F : Type} [Field F] [Algebra F ℝ]
    {x : ι → ℝ} (hx : AlgebraicIndependent F x) (v : ι → ℝ) :
    ∃ δ : Derivation F ℝ ℝ, ∀ i, δ (x i) = v i := by
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := F)
    (s := Set.range x) hx.coe_range
  let b : t → ℝ := Subtype.val
  let K := IntermediateField.adjoin F (Set.range b)
  let P := MvPolynomial t F
  let e := hb.1.aevalEquivField
  let : Algebra P K := (e.toAlgHom.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  let : Algebra P ℝ := (aeval b : P →ₐ[F] ℝ).toAlgebra
  have : IsScalarTower F P ℝ := IsScalarTower.of_algebraMap_eq fun r ↦
    ((aeval b : P →ₐ[F] ℝ).commutes r).symm
  have : IsScalarTower P K ℝ := IsScalarTower.of_algebraMap_eq fun p ↦
    (hb.1.aevalEquivField_algebraMap_apply_coe p).symm
  have : Algebra.FormallyEtale P (FractionRing P) :=
    .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K := Algebra.FormallyEtale.of_equiv (A := FractionRing P)
    (AlgEquiv.ofCommutes e.toRingEquiv fun _ ↦ rfl)
  have : Algebra.IsAlgebraic K ℝ := hb.isAlgebraic_field
  have : Algebra.FormallyEtale K ℝ := .of_isSeparable K ℝ
  have : Algebra.FormallyEtale P ℝ := .comp P K ℝ
  let B := ((mvPolynomialBasis F t).baseChange ℝ).map
    (tensorKaehlerEquivOfFormallyEtale F P ℝ)
  have hB (j : t) : B j = D F ℝ (b j) := by
    have hX : algebraMap P ℝ (X j) = b j := aeval_X _ _
    simp only [B, Module.Basis.map_apply, Module.Basis.baseChange_apply,
      mvPolynomialBasis_apply, tensorKaehlerEquivOfFormallyEtale_apply]
    erw [mapBaseChange_tmul, one_smul, map_D, hX]
  let f : ι → t := fun i ↦ ⟨x i, ht (Set.mem_range_self i)⟩
  have hf : Function.Injective f := fun _ _ h ↦ hx.injective (congrArg Subtype.val h)
  let w := Function.extend f v 0
  refine ⟨(B.constr ℝ w).compDer (D F ℝ), fun i ↦ ?_⟩
  change B.constr ℝ w (D F ℝ (b (f i))) = v i
  rw [← hB, Module.Basis.constr_basis]
  exact hf.extend_apply v 0 i

variable [Finite σ]

-- On the direction obtained by applying δ to the coordinates, the ordinary differential
-- acts just like the field derivation δ on polynomial values.
private theorem polynomial_differential (x : σ → ℝ) (p : MvPolynomial σ ℚ) :
    ∃ L : (σ → ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (fun y ↦ aeval y p) L x ∧
      ∀ δ : Derivation ℚ ℝ ℝ, L (δ ∘ x) = δ (aeval x p) := by
  let := Fintype.ofFinite σ
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C]
    exact ⟨0, hasStrictFDerivAt_const _ _, fun δ ↦ (δ.map_algebraMap r).symm⟩
  | add p q hp hq =>
    obtain ⟨L, hL, hδ⟩ := hp
    obtain ⟨M, hM, hε⟩ := hq
    simp only [map_add]
    exact ⟨L + M, hL.add hM, fun δ ↦ by simp [hδ, hε]⟩
  | mul_X p j hp =>
    obtain ⟨L, hL, hδ⟩ := hp
    simp only [map_mul, aeval_X]
    refine ⟨_, hL.mul (hasStrictFDerivAt_apply j x), fun δ ↦ ?_⟩
    simp [hδ, Derivation.leibniz]

private theorem map_nhds_polynomials [Finite ι] (x : σ → ℝ) (p : ι → MvPolynomial σ ℚ)
    (hp : AlgebraicIndependent ℚ fun i ↦ aeval x (p i)) :
    Filter.map (fun y i ↦ aeval y (p i)) (𝓝 x) = 𝓝 (fun i ↦ aeval x (p i)) := by
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite ι
  choose L hL hδ using fun i ↦ polynomial_differential x (p i)
  apply (hasStrictFDerivAt_pi.mpr hL).map_nhds_eq_of_surj
  rw [LinearMap.range_eq_top]
  intro v
  obtain ⟨δ, hv⟩ := derivation_on_independent hp v
  exact ⟨δ ∘ x, funext fun i ↦ (hδ i δ).trans (hv i)⟩

-- A relation at x is a polynomial identity by genericity. On the fibre of p it becomes
-- a nonzero univariate polynomial, since the values of p at x are independent.
omit [Finite σ] in
private theorem finite_of_dependent {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x)
    (p : ι → MvPolynomial σ ℚ) (q : MvPolynomial σ ℚ)
    (hp : AlgebraicIndependent ℚ fun i ↦ aeval x (p i))
    (hq : ¬ AlgebraicIndependent ℚ fun o : Option ι ↦
      o.elim (aeval x q) (fun i ↦ aeval x (p i))) :
    ((fun y : σ → ℝ ↦ aeval y q) '' {y | ∀ i, aeval y (p i) = aeval x (p i)}).Finite := by
  rw [algebraicIndependent_iff] at hq
  push Not at hq
  obtain ⟨r, hr, hr0⟩ := hq
  let u : Option ι → MvPolynomial σ ℚ := fun o ↦ o.elim q p
  have heval (y : σ → ℝ) : aeval y (bind₁ u r) =
      aeval (fun o : Option ι ↦ o.elim (aeval y q) (fun i ↦ aeval y (p i))) r := by
    rw [aeval_bind₁]
    congr 2
    funext o
    cases o <;> rfl
  have hid : bind₁ u r = 0 := hx.eq_zero_of_aeval_eq_zero _ ((heval x).trans hr)
  let A := Algebra.adjoin ℚ (Set.range fun i ↦ aeval x (p i))
  let R := hp.mvPolynomialOptionEquivPolynomialAdjoin r
  have hn : R.map (algebraMap A ℝ) ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap A ℝ) from
      Subtype.val_injective)).mpr
    exact (map_ne_zero_iff _ hp.mvPolynomialOptionEquivPolynomialAdjoin.injective).mpr hr0
  apply (Polynomial.finite_setOfPred_isRoot hn).subset
  rintro _ ⟨y, hy, rfl⟩
  rw [Set.mem_ofPred, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  change (((Polynomial.aeval (aeval y q)).restrictScalars ℚ).comp
    hp.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom) r = 0
  rw [hp.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin, ← funext hy, ← heval, hid, map_zero]

private theorem eventually_fixed_of_finite {X : Type*} [TopologicalSpace X] {x : X}
    {f : X → ℝ} (hf : ContinuousAt f x) {s : Set X} (hs : (f '' s).Finite) :
    ∀ᶠ y in 𝓝 x, y ∈ s → f y = f x := by
  have h : (f '' s \ {f x})ᶜ ∈ 𝓝 (f x) := hs.sdiff.isClosed.isOpen_compl.mem_nhds
    (fun hx ↦ hx.2 rfl)
  filter_upwards [hf.preimage_mem_nhds h] with y hy hys
  exact Classical.byContradiction fun hne ↦ hy ⟨Set.mem_image_of_mem f hys, hne⟩

-- If a new polynomial is locally constant along the fibre, its value cannot be independent:
-- otherwise we could move just the new coordinate in the image of any neighbourhood.
private theorem dependent_of_locally_fixed [Finite ι] (x : σ → ℝ)
    (p : ι → MvPolynomial σ ℚ) (q : MvPolynomial σ ℚ)
    (hloc : ∀ᶠ y in 𝓝 x, (∀ i, aeval y (p i) = aeval x (p i)) → aeval y q = aeval x q) :
    ¬ AlgebraicIndependent ℚ fun o : Option ι ↦
      o.elim (aeval x q) (fun i ↦ aeval x (p i)) := by
  intro h
  let u : Option ι → MvPolynomial σ ℚ := fun o ↦ o.elim q p
  let line : ℝ → Option ι → ℝ := fun t o ↦ o.elim t fun i ↦ aeval x (p i)
  have hline : Continuous line := continuous_pi fun o ↦ by
    cases o
    · exact continuous_id
    · exact continuous_const
  have hval : (fun o ↦ aeval x (u o)) = line (aeval x q) := by
    funext o
    cases o <;> rfl
  have hu : AlgebraicIndependent ℚ fun o ↦ aeval x (u o) := hval.symm ▸ h
  have he : ∀ᶠ z in 𝓝 (line (aeval x q)), (∀ i, z (some i) = aeval x (p i)) →
      z none = aeval x q := by
    rw [← hval, ← map_nhds_polynomials x u hu, eventually_map]
    exact hloc
  have ht := (hline.tendsto (aeval x q)).eventually he
  obtain ⟨t, ht', hne⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[≠] (aeval x q), t ≠ aeval x q from self_mem_nhdsWithin)).exists
  exact hne (ht' fun _ ↦ rfl)

private theorem finite_on_fibre [Finite ι] {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x)
    (p : ι → MvPolynomial σ ℚ) (q : MvPolynomial σ ℚ)
    (hloc : ∀ᶠ y in 𝓝 x, (∀ i, aeval y (p i) = aeval x (p i)) → aeval y q = aeval x q) :
    ((fun y : σ → ℝ ↦ aeval y q) '' {y | ∀ i, aeval y (p i) = aeval x (p i)}).Finite := by
  classical
  let w : ι → ℝ := fun i ↦ aeval x (p i)
  obtain ⟨s, hs, hmax⟩ := (Set.toFinite {s : Set ι | AlgebraicIndepOn ℚ w s}).exists_maximal
    ⟨∅, algebraicIndependent_empty_type⟩
  let ps : s → MvPolynomial σ ℚ := fun i ↦ p i
  have hp : AlgebraicIndependent ℚ (fun i ↦ aeval x (ps i)) := hs
  let S := {y : σ → ℝ | ∀ i, aeval y (ps i) = aeval x (ps i)}
  have hfix : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ S → aeval y (p i) = aeval x (p i) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ s
    · exact Eventually.of_forall fun _ hy ↦ hy ⟨i, hi⟩
    have hd : ¬ AlgebraicIndependent ℚ (fun o : Option s ↦ o.elim (w i) fun j ↦ w j) := by
      intro h
      have h' : AlgebraicIndepOn ℚ w (insert i s) := by
        rw [AlgebraicIndepOn.insert_iff hi, Set.image_eq_range]
        exact AlgebraicIndependent.option_iff.mp h
      exact hi (hmax h' (Set.subset_insert i s) (Set.mem_insert _ _))
    obtain ⟨_, hL, _⟩ := polynomial_differential x (p i)
    exact eventually_fixed_of_finite hL.hasFDerivAt.continuousAt
      (finite_of_dependent hx ps (p i) hp hd)
  have hd := dependent_of_locally_fixed x ps q (by
    filter_upwards [hloc, hfix] with y hy h hs'
    exact hy fun i ↦ h i hs')
  exact (finite_of_dependent hx ps q hp hd).subset (Set.image_mono fun _ hy i ↦ hy i)

end PolynomialMaps

open MathlibExt.Geometry.Rigidity

/-- **Strict inequalities do not restore rigidity.** Let `V` be finite, `d : ℕ`, `G` a graph
on `V`, `ρ : V → ℝ^d` a generic configuration, and `a b : V → V → EReal` bounds with
`a i j < dist (ρ i) (ρ j) < b i j` for all vertices `i j`. Then the realizations
`q : V → ℝ^d` equivalent to `ρ` with `a i j < dist (q i) (q j) < b i j` for all `i j` have
finitely many distance matrices `fun i j ↦ dist (q i) (q j)` exactly when the realizations
equivalent to `ρ` have finitely many distance matrices.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Proposition 4.2 (not read; unverified). -/
public theorem finite_distanceMatrices_strict_iff {V : Type*} [Finite V] {d : ℕ}
    (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin d)) (hρ : IsGenericConfiguration ρ)
    (a b : V → V → EReal)
    (hab : ∀ i j, a i j < dist (ρ i) (ρ j) ∧ (dist (ρ i) (ρ j) : EReal) < b i j) :
    ((fun q : V → EuclideanSpace ℝ (Fin d) ↦ fun i j ↦ dist (q i) (q j)) ''
        {q | IsEquivalentFramework G ρ q ∧
          ∀ i j, a i j < dist (q i) (q j) ∧ (dist (q i) (q j) : EReal) < b i j}).Finite ↔
      ((fun q : V → EuclideanSpace ℝ (Fin d) ↦ fun i j ↦ dist (q i) (q j)) ''
        {q | IsEquivalentFramework G ρ q}).Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.subset (Set.image_mono fun _ hq ↦ hq.1)⟩
  let Q := V → EuclideanSpace ℝ (Fin d)
  let D (i j : V) (q : Q) := dist (q i) (q j)
  have hD (i j : V) : Continuous (D i j) := (continuous_apply i).dist (continuous_apply j)
  let U := {q : Q | ∀ i j, (D i j q : EReal) ∈ Set.Ioo (a i j) (b i j)}
  have hU : ∀ᶠ q in 𝓝 ρ, q ∈ U := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    exact (continuous_coe_real_ereal.comp (hD i j)).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (hab i j).1 (hab i j).2)
  -- Work with squared distances in ordinary real coordinates, including both orientations
  -- of each edge. The maximal independent subfamily discards any redundancy.
  let coords (q : Q) (e : V × Fin d) := q e.1 e.2
  let realize (y : V × Fin d → ℝ) : Q := fun i ↦ WithLp.toLp 2 fun k ↦ y (i, k)
  have hc : Continuous realize := continuous_pi fun i ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ continuous_apply (i, k))
  let P (i j : V) : MvPolynomial (V × Fin d) ℚ := ∑ k, (X (i, k) - X (j, k)) ^ 2
  have hP (y : V × Fin d → ℝ) (i j : V) : aeval y (P i j) = D i j (realize y) ^ 2 := by
    simp [P, D, EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, realize]
  let E := {e : V × V // G.Adj e.1 e.2}
  let p (e : E) := P e.val.1 e.val.2
  have hedge (y : V × Fin d → ℝ) :
      (∀ e, aeval y (p e) = aeval (coords ρ) (p e)) ↔ IsEquivalentFramework G ρ (realize y) := by
    simp only [p, hP, D, pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
    exact ⟨fun h i j hij ↦ h ⟨(i, j), hij⟩, fun h e ↦ h e.property⟩
  let S := {q : Q | IsEquivalentFramework G ρ q}
  have hfin (i j : V) : (D i j '' S).Finite := by
    have hf : (D i j '' (S ∩ U)).Finite := by
      apply (h.image fun M ↦ M i j).subset
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hloc := eventually_fixed_of_finite (x := ρ) (hD i j).continuousAt hf
    have hpoly := finite_on_fibre (x := coords ρ) hρ p (P i j) (by
      filter_upwards [(hc.tendsto (coords ρ)).eventually (hloc.and hU)] with y hy he
      rw [hP, hP, hy.1 ⟨(hedge y).mp he, hy.2⟩])
    apply (hpoly.image Real.sqrt).subset
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨_, ⟨coords q, (hedge _).mpr hq, rfl⟩, ?_⟩
    exact (congrArg Real.sqrt (hP (coords q) i j)).trans (Real.sqrt_sq dist_nonneg)
  refine (Set.Finite.pi' fun i ↦ Set.Finite.pi' (hfin i)).subset ?_
  rintro _ ⟨q, hq, rfl⟩ i j
  exact ⟨q, hq, rfl⟩

end MathlibExt.Geometry.BarJointRigidityWanted

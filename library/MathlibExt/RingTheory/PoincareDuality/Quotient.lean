/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.TensorProduct
public import MathlibExt.RingTheory.HomogeneousIdealQuotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotients of Poincaré duality algebras by annihilators

For an element `y` of a commutative `ℝ`-algebra `R`, let `ann y = {a | y * a = 0}`, written
`(Ideal.span {y}).annihilator`. Given a linear functional `deg : R → ℝ`, the functional
`a ↦ deg (y * a)` descends to `quotientDeg deg y : R ⧸ ann y → ℝ`, the degree *induced by `y`*.

## Main results

* `IsPoincareDualityAlgebra.quotientAnnihilator`: local duality (K. Adiprasito, J. Huh and
  E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188 (2018),
  Proposition 7.2). If `R` is a Poincaré duality algebra of dimension `r` and `y ∈ A d` with
  `d ≤ r`, then `R ⧸ ann y`, graded by the images of the `A q` and with the degree induced by `y`,
  is a Poincaré duality algebra of dimension `r - d`.
* `ker_eq_annihilator_of_surjective`, `injective_of_surjective_of_comp_eq_mul`,
  `quotientAnnihilatorEquivOfSurjective`: a surjective graded algebra map `φ : R → S` of
  Poincaré duality algebras together with a linear map `ψ : S → R` satisfying
  `ψ (φ a) = y * a` and `deg ∘ ψ = degS` has kernel `ann y`, `ψ` is injective, and `φ` induces
  a graded isomorphism `R ⧸ ann y ≃ S` carrying the degree induced by `y` to `degS` (compare
  the proof of Proposition 7.13 of the same paper).
* `annihilator_tmul_one`, `quotientAnnihilatorTmulOneEquiv`: over `ℝ`,
  `ann (y ⊗ 1) = ann y ⊗ R₂`, and `(R₁ ⊗ R₂) ⧸ ann (y ⊗ 1) ≃ (R₁ ⧸ ann y) ⊗ R₂` compatibly with
  gradings and induced degrees.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open TensorProduct

section LocalDuality

variable {R : Type*} [CommRing R] [Algebra ℝ R] {A : ℕ → Submodule ℝ R} {r : ℕ}
  {deg : R →ₗ[ℝ] ℝ}

omit [Algebra ℝ R] in
/-- `a` lies in the annihilator of `y` if and only if `y * a = 0`. -/
theorem mem_annihilator_span_singleton_iff {y a : R} :
    a ∈ (Ideal.span {y}).annihilator ↔ y * a = 0 := by
  rw [Ideal.span, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]

/-- The degree on `R ⧸ ann y` induced by `y`: the class of `a` is sent to `deg (y * a)`. -/
noncomputable def quotientDeg (deg : R →ₗ[ℝ] ℝ) (y : R) :
    R ⧸ (Ideal.span {y}).annihilator →ₗ[ℝ] ℝ :=
  (((Ideal.span {y}).annihilator.restrictScalars ℝ).liftQ (deg ∘ₗ LinearMap.mulLeft ℝ y)
      fun a ha => by
        simp [mem_annihilator_span_singleton_iff.1 ((Submodule.restrictScalars_mem _ _ _).1 ha)]) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℝ _).symm.toLinearMap

/-- The degree induced by `y` sends the class of `a` to `deg (y * a)`. -/
@[simp]
theorem quotientDeg_mk (y a : R) :
    quotientDeg deg y (Ideal.Quotient.mk _ a) = deg (y * a) :=
  rfl

private noncomputable abbrev gradedAlgebraOfIsPoincareDualityAlgebra
    (h : IsPoincareDualityAlgebra A r deg) : GradedAlgebra A where
  one_mem := h.one_mem
  mul_mem := fun _ _ _ _ ha hb => h.mul_mem ha hb
  toDecomposition := h.isInternal.chooseDecomposition

private theorem isHomogeneous_annihilator [GradedAlgebra A] {d : ℕ} {y : R} (hy : y ∈ A d) :
    (Ideal.span {y}).annihilator.IsHomogeneous A := by
  intro i a ha
  rw [mem_annihilator_span_singleton_iff] at ha ⊢
  rw [← DirectSum.coe_decompose_mul_add_of_left_mem A hy, ha, DirectSum.decompose_zero]
  rfl

/-- **Local duality.** Let $R$ be a Poincaré duality algebra of dimension `r` with grading `A`
and degree map `deg` (`IsPoincareDualityAlgebra A r deg`), and let $y \in A^d$ (`A d`) with
$d \le r$. Then the quotient $R/\operatorname{ann}(y)$ (`R ⧸ (Ideal.span {y}).annihilator`),
graded by the images of the $A^q$ (`Ideal.quotientGrading A (Ideal.span {y}).annihilator`)
and with the degree map `quotientDeg deg y` induced by $y$, which sends the class of
$a \in R$ to $\operatorname{deg}(y a)$, is a Poincaré duality algebra of dimension $r - d$ in the
sense of `IsPoincareDualityAlgebra`, which also admits the zero algebra: for $y = 0$ the quotient
is $0$.

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Proposition 7.2. -/
theorem IsPoincareDualityAlgebra.quotientAnnihilator (h : IsPoincareDualityAlgebra A r deg)
    {d : ℕ} (hd : d ≤ r) {y : R} (hy : y ∈ A d) :
    IsPoincareDualityAlgebra (Ideal.quotientGrading A (Ideal.span {y}).annihilator) (r - d)
      (quotientDeg deg y) where
  isInternal := by
    let := gradedAlgebraOfIsPoincareDualityAlgebra h
    let := (isHomogeneous_annihilator hy).gradedAlgebra
    exact DirectSum.Decomposition.isInternal _
  one_mem := by
    rw [← map_one (Ideal.Quotient.mk _)]
    exact Submodule.mem_map_of_mem h.one_mem
  mul_mem := by
    rintro p q _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, h.mul_mem ha hb, by simp⟩
  finiteDimensional := fun q => by
    have := h.finiteDimensional q
    unfold Ideal.quotientGrading
    infer_instance
  eq_bot_of_lt := by
    intro q hq
    rw [eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩
    rw [Submodule.mem_bot]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_annihilator_span_singleton_iff.2 ?_)
    have hya := h.mul_mem hy ha
    rwa [h.eq_bot_of_lt (d + q) (by omega), Submodule.mem_bot] at hya
  deg_eq_zero := by
    rintro q hq _ ⟨a, ha, rfl⟩
    exact h.deg_eq_zero (d + q) (by omega) _ (h.mul_mem hy ha)
  eq_zero_of_deg_mul := by
    rintro q hq _ ⟨a, ha, rfl⟩ hdeg
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_annihilator_span_singleton_iff.2 ?_)
    refine h.eq_zero_of_deg_mul (d + q) (by omega) _ (h.mul_mem hy ha) fun b hb => ?_
    have := hdeg (Ideal.Quotient.mk _ b) (Submodule.mem_map_of_mem (by
      rwa [show r - d - q = r - (d + q) by omega]))
    simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_mul,
      quotientDeg_mk] at this
    rwa [← mul_assoc] at this

end LocalDuality

section Star

variable {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
  {A : ℕ → Submodule ℝ R} {B : ℕ → Submodule ℝ S} {r s : ℕ} {deg : R →ₗ[ℝ] ℝ}
  {degS : S →ₗ[ℝ] ℝ}

private theorem coe_decompose_map [DirectSum.Decomposition A] [DirectSum.Decomposition B]
    {φ : R →ₗ[ℝ] S} (hφ : ∀ q, ∀ a ∈ A q, φ a ∈ B q) (b : R) (q : ℕ) :
    (DirectSum.decompose B (φ b) q : S) = φ (DirectSum.decompose A b q) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose A b, map_sum]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum,
    Finset.sum_eq_single q]
  · exact DirectSum.decompose_of_mem_same B (hφ q _ (SetLike.coe_mem _))
  · intro p _ hpq
    exact DirectSum.decompose_of_mem_ne B (hφ p _ (SetLike.coe_mem _)) hpq
  · intro hq
    simp [DFinsupp.notMem_support_iff.1 hq]

/-- Let `φ : R → S` be a surjective algebra map between Poincaré duality algebras that maps
`A q` into `B q`, let `y ∈ A d`, and let `ψ : S → R` be a linear map with `ψ (φ a) = y * a` and
`deg (ψ t) = degS t`. Then the kernel of `φ` is the annihilator of `y`. -/
theorem ker_eq_annihilator_of_surjective (hR : IsPoincareDualityAlgebra A r deg)
    (hS : IsPoincareDualityAlgebra B s degS) {d : ℕ} {y : R} (hy : y ∈ A d) (φ : R →ₐ[ℝ] S)
    (hφ : Function.Surjective φ) (hφA : ∀ q, ∀ a ∈ A q, φ a ∈ B q) (ψ : S →ₗ[ℝ] R)
    (hψφ : ∀ a, ψ (φ a) = y * a) (hdeg : ∀ t, deg (ψ t) = degS t) :
    RingHom.ker (φ : R →+* S) = (Ideal.span {y}).annihilator := by
  ext a
  rw [RingHom.mem_ker, mem_annihilator_span_singleton_iff]
  constructor
  · intro ha
    change φ a = 0 at ha
    rw [← hψφ, ha, map_zero]
  · intro ha
    change φ a = 0
    let := gradedAlgebraOfIsPoincareDualityAlgebra hR
    have hhom := isHomogeneous_annihilator hy
    have hcomp : ∀ q, φ (DirectSum.decompose A a q) = 0 := by
      intro q
      have ha'q : (DirectSum.decompose A a q : R) ∈ A q := SetLike.coe_mem _
      have hya' : y * (DirectSum.decompose A a q : R) = 0 :=
        mem_annihilator_span_singleton_iff.1 (hhom q (mem_annihilator_span_singleton_iff.2 ha))
      by_cases hq : q ≤ s
      · refine hS.eq_zero_of_deg_mul q hq _ (hφA q _ ha'q) fun t _ => ?_
        obtain ⟨b, rfl⟩ := hφ t
        rw [← map_mul, ← hdeg, hψφ, ← mul_assoc, hya', zero_mul, map_zero]
      · have := hφA q _ ha'q
        rwa [hS.eq_bot_of_lt q (by omega), Submodule.mem_bot] at this
    classical
    rw [← DirectSum.sum_support_decompose A a, map_sum]
    exact Finset.sum_eq_zero fun q _ => hcomp q

/-- Under the hypotheses of `ker_eq_annihilator_of_surjective`, the linear map `ψ` is
injective. -/
theorem injective_of_surjective_of_comp_eq_mul (hR : IsPoincareDualityAlgebra A r deg)
    (hS : IsPoincareDualityAlgebra B s degS) {d : ℕ} {y : R} (hy : y ∈ A d) (φ : R →ₐ[ℝ] S)
    (hφ : Function.Surjective φ) (hφA : ∀ q, ∀ a ∈ A q, φ a ∈ B q) (ψ : S →ₗ[ℝ] R)
    (hψφ : ∀ a, ψ (φ a) = y * a) (hdeg : ∀ t, deg (ψ t) = degS t) :
    Function.Injective ψ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  obtain ⟨b, rfl⟩ := hφ t
  have hb : b ∈ RingHom.ker (φ : R →+* S) := by
    rw [ker_eq_annihilator_of_surjective hR hS hy φ hφ hφA ψ hψφ hdeg,
      mem_annihilator_span_singleton_iff, ← hψφ, ht]
  exact hb

/-- The algebra isomorphism `R ⧸ ann y ≃ S` induced by a surjective algebra map `φ : R → S`
whose kernel is the annihilator `ann y = {a | y * a = 0}`. -/
noncomputable def quotientAnnihilatorEquivOfSurjective {y : R} (φ : R →ₐ[ℝ] S)
    (hφ : Function.Surjective φ)
    (hker : RingHom.ker (φ : R →+* S) = (Ideal.span {y}).annihilator) :
    (R ⧸ (Ideal.span {y}).annihilator) ≃ₐ[ℝ] S :=
  (Ideal.quotientEquivAlgOfEq ℝ hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)

/-- The isomorphism `R ⧸ ann y ≃ S` induced by `φ` sends the class of `a` to `φ a`. -/
@[simp]
theorem quotientAnnihilatorEquivOfSurjective_mk {y : R} (φ : R →ₐ[ℝ] S)
    (hφ : Function.Surjective φ)
    (hker : RingHom.ker (φ : R →+* S) = (Ideal.span {y}).annihilator) (a : R) :
    quotientAnnihilatorEquivOfSurjective φ hφ hker (Ideal.Quotient.mk _ a) = φ a := by
  simp only [quotientAnnihilatorEquivOfSurjective, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- Let $R$ and $S$ be commutative $\mathbb{R}$-algebras with families `A` and `B` of real
subspaces $A^q \subseteq R$ (`A q`) and $B^q \subseteq S$ (`B q`), $q \in \mathbb{N}$, that are
internal direct sum decompositions of $R$ and $S$ (`DirectSum.IsInternal`). Let $y \in R$ and
let $\varphi : R \to S$ be a surjective $\mathbb{R}$-algebra map with kernel
$\operatorname{ann}(y)$ (`(Ideal.span {y}).annihilator`) such that $\varphi(a) \in B^q$ for
every $q$ and every $a \in A^q$. Then for every $q$, the isomorphism
$R/\operatorname{ann}(y) \cong S$ induced by $\varphi$ (`quotientAnnihilatorEquivOfSurjective`)
maps the image of $A^q$ in $R/\operatorname{ann}(y)$
(`Ideal.quotientGrading A (Ideal.span {y}).annihilator q`) onto $B^q$. -/
theorem map_quotientAnnihilatorEquivOfSurjective (hA : DirectSum.IsInternal A)
    (hB : DirectSum.IsInternal B) {y : R} (φ : R →ₐ[ℝ] S) (hφ : Function.Surjective φ)
    (hker : RingHom.ker (φ : R →+* S) = (Ideal.span {y}).annihilator)
    (hφA : ∀ q, ∀ a ∈ A q, φ a ∈ B q)
    (q : ℕ) :
    (Ideal.quotientGrading A (Ideal.span {y}).annihilator q).map
      (quotientAnnihilatorEquivOfSurjective φ hφ hker).toLinearMap = B q := by
  let := hA.chooseDecomposition
  let := hB.chooseDecomposition
  ext t
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact hφA q a ha
  · intro ht
    obtain ⟨b, rfl⟩ := hφ t
    have h := coe_decompose_map (φ := φ.toLinearMap) hφA b q
    simp only [AlgHom.toLinearMap_apply] at h
    rw [DirectSum.decompose_of_mem_same B ht] at h
    refine ⟨Ideal.Quotient.mk _ (DirectSum.decompose A b q),
      Submodule.mem_map_of_mem (SetLike.coe_mem _), ?_⟩
    simpa using h.symm

/-- The isomorphism `R ⧸ ann y ≃ S` induced by `φ` carries the degree induced by `y` on
`R ⧸ ann y` to `degS`, when `ψ (φ a) = y * a` and `deg (ψ t) = degS t`. -/
theorem degS_quotientAnnihilatorEquivOfSurjective {y : R} (φ : R →ₐ[ℝ] S)
    (hφ : Function.Surjective φ)
    (hker : RingHom.ker (φ : R →+* S) = (Ideal.span {y}).annihilator)
    (ψ : S →ₗ[ℝ] R) (hψφ : ∀ a, ψ (φ a) = y * a) (hdeg : ∀ t, deg (ψ t) = degS t)
    (x : R ⧸ (Ideal.span {y}).annihilator) :
    degS (quotientAnnihilatorEquivOfSurjective φ hφ hker x) = quotientDeg deg y x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientAnnihilatorEquivOfSurjective_mk, quotientDeg_mk, ← hdeg, hψφ]

end Star

section TensorAnnihilator

variable {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℝ R₁] [CommRing R₂] [Algebra ℝ R₂]

/-- Over the field `ℝ`, the annihilator of `y ⊗ 1` in `R₁ ⊗ R₂` is the ideal generated by the
annihilator of `y` in `R₁`. -/
theorem annihilator_tmul_one (y : R₁) :
    (Ideal.span {y ⊗ₜ[ℝ] (1 : R₂)}).annihilator =
      (Ideal.span {y}).annihilator.map
        (Algebra.TensorProduct.includeLeftRingHom : R₁ →+* R₁ ⊗[ℝ] R₂) := by
  apply Submodule.restrictScalars_injective ℝ _ _
  rw [Ideal.map_includeLeft_eq]
  have hex : Function.Exact ((Ideal.span {y}).annihilator.restrictScalars ℝ).subtype
      (LinearMap.mulLeft ℝ y) := by
    intro a
    rw [LinearMap.mulLeft_apply, ← LinearMap.coe_range, Submodule.range_subtype, SetLike.mem_coe,
      Submodule.restrictScalars_mem, mem_annihilator_span_singleton_iff]
  rw [← (Module.Flat.rTensor_exact R₂ hex).linearMap_ker_eq]
  have hmul : LinearMap.rTensor R₂ (LinearMap.mulLeft ℝ y) =
      LinearMap.mulLeft ℝ (y ⊗ₜ[ℝ] (1 : R₂)) := by
    ext a b
    simp
  ext x
  rw [Submodule.restrictScalars_mem, mem_annihilator_span_singleton_iff, LinearMap.mem_ker, hmul,
    LinearMap.mulLeft_apply]

/-- The annihilator of `y ⊗ 1` in `R₁ ⊗ R₂` is the kernel of the map
`R₁ ⊗ R₂ → (R₁ ⧸ ann y) ⊗ R₂`. -/
theorem annihilator_tmul_one_eq_ker (y : R₁) :
    (Ideal.span {y ⊗ₜ[ℝ] (1 : R₂)}).annihilator =
      RingHom.ker (Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ ℝ (Ideal.span {y}).annihilator) (AlgHom.id ℝ R₂) :
            R₁ ⊗[ℝ] R₂ →+* (R₁ ⧸ (Ideal.span {y}).annihilator) ⊗[ℝ] R₂) := by
  rw [annihilator_tmul_one, Algebra.TensorProduct.rTensor_ker (R := ℝ) (C := R₂) _
    (Ideal.Quotient.mkₐ_surjective ℝ _)]
  congr 1
  exact (Ideal.Quotient.mkₐ_ker ℝ _).symm

/-- The algebra isomorphism `(R₁ ⊗ R₂) ⧸ ann (y ⊗ 1) ≃ (R₁ ⧸ ann y) ⊗ R₂` over `ℝ`, sending the
class of `a ⊗ b` to `[a] ⊗ b`. -/
noncomputable def quotientAnnihilatorTmulOneEquiv (y : R₁) :
    ((R₁ ⊗[ℝ] R₂) ⧸ (Ideal.span {y ⊗ₜ[ℝ] (1 : R₂)}).annihilator) ≃ₐ[ℝ]
      (R₁ ⧸ (Ideal.span {y}).annihilator) ⊗[ℝ] R₂ := by
  let f : R₁ ⊗[ℝ] R₂ →ₐ[ℝ] (R₁ ⧸ (Ideal.span {y}).annihilator) ⊗[ℝ] R₂ :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℝ (Ideal.span {y}).annihilator) (AlgHom.id ℝ R₂)
  have hf : Function.Surjective f :=
    Algebra.TensorProduct.map_surjective _ _ (Ideal.Quotient.mkₐ_surjective ℝ _)
      (fun x => ⟨x, rfl⟩ : Function.Surjective (AlgHom.id ℝ R₂))
  exact (Ideal.quotientEquivAlgOfEq ℝ (annihilator_tmul_one_eq_ker y)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f) hf)

/-- The isomorphism `(R₁ ⊗ R₂) ⧸ ann (y ⊗ 1) ≃ (R₁ ⧸ ann y) ⊗ R₂` sends the class of `x` to the
image of `x` under the quotient map tensored with the identity. -/
theorem quotientAnnihilatorTmulOneEquiv_mk (y : R₁) (x : R₁ ⊗[ℝ] R₂) :
    quotientAnnihilatorTmulOneEquiv y (Ideal.Quotient.mk _ x) =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℝ (Ideal.span {y}).annihilator)
        (AlgHom.id ℝ R₂) x := by
  simp only [quotientAnnihilatorTmulOneEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The isomorphism `(R₁ ⊗ R₂) ⧸ ann (y ⊗ 1) ≃ (R₁ ⧸ ann y) ⊗ R₂` sends the class of `a ⊗ b` to
`[a] ⊗ b`. -/
@[simp]
theorem quotientAnnihilatorTmulOneEquiv_mk_tmul (y a : R₁) (b : R₂) :
    quotientAnnihilatorTmulOneEquiv y (Ideal.Quotient.mk _ (a ⊗ₜ[ℝ] b)) =
      Ideal.Quotient.mk _ a ⊗ₜ[ℝ] b := by
  rw [quotientAnnihilatorTmulOneEquiv_mk]
  rfl

variable {A₁ : ℕ → Submodule ℝ R₁} {A₂ : ℕ → Submodule ℝ R₂}
  {deg₁ : R₁ →ₗ[ℝ] ℝ} {deg₂ : R₂ →ₗ[ℝ] ℝ}

/-- The isomorphism `(R₁ ⊗ R₂) ⧸ ann (y ⊗ 1) ≃ (R₁ ⧸ ann y) ⊗ R₂` maps the image of the degree
`k` piece of `tensorGrading A₁ A₂` onto the degree `k` piece of the tensor product of the
quotient grading of `R₁ ⧸ ann y` and `A₂`. -/
theorem map_quotientAnnihilatorTmulOneEquiv (y : R₁) (k : ℕ) :
    (Ideal.quotientGrading (tensorGrading A₁ A₂) (Ideal.span {y ⊗ₜ[ℝ] (1 : R₂)}).annihilator
        k).map (quotientAnnihilatorTmulOneEquiv y).toLinearMap =
      tensorGrading (Ideal.quotientGrading A₁ (Ideal.span {y}).annihilator) A₂ k := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine tensorGrading_induction
      (P := fun x => quotientAnnihilatorTmulOneEquiv y (Ideal.Quotient.mk _ x) ∈
        tensorGrading (Ideal.quotientGrading A₁ (Ideal.span {y}).annihilator) A₂ k)
      (by simp) (fun x x' hx hx' => by rw [map_add, map_add]; exact add_mem hx hx')
      (fun c x hx => by
        rw [show Ideal.Quotient.mk (Ideal.span {y ⊗ₜ[ℝ] (1 : R₂)}).annihilator (c • x) =
            c • Ideal.Quotient.mk _ x from
          map_smul (Ideal.Quotient.mkₐ ℝ (Ideal.span {y ⊗ₜ[ℝ] (1 : R₂)}).annihilator) c x,
          map_smul]
        exact Submodule.smul_mem _ c hx) ?_ hx
    intro p q a b hpq ha hb
    rw [quotientAnnihilatorTmulOneEquiv_mk_tmul, ← hpq]
    exact tmul_mem_tensorGrading (Submodule.mem_map_of_mem ha) hb
  · rw [tensorGrading_le_iff]
    rintro p q _ b hpq ⟨a, ha, rfl⟩ hb
    refine ⟨Ideal.Quotient.mk _ (a ⊗ₜ[ℝ] b), Submodule.mem_map_of_mem ?_, by simp⟩
    rw [← hpq]
    exact tmul_mem_tensorGrading ha hb

/-- The isomorphism `(R₁ ⊗ R₂) ⧸ ann (y ⊗ 1) ≃ (R₁ ⧸ ann y) ⊗ R₂` carries the degree induced by
`y ⊗ 1` from `tensorDeg deg₁ deg₂` to the tensor product of the degree induced by `y` from
`deg₁` and `deg₂`. -/
theorem tensorDeg_quotientAnnihilatorTmulOneEquiv (y : R₁)
    (x : (R₁ ⊗[ℝ] R₂) ⧸ (Ideal.span {y ⊗ₜ[ℝ] (1 : R₂)}).annihilator) :
    tensorDeg (quotientDeg deg₁ y) deg₂ (quotientAnnihilatorTmulOneEquiv y x) =
      quotientDeg (tensorDeg deg₁ deg₂) (y ⊗ₜ[ℝ] 1) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientDeg_mk]
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x x' hx hx' => rw [map_add, map_add, map_add, hx, hx', mul_add, map_add]

end TensorAnnihilator

end MathlibExt.RingTheory.PoincareDuality

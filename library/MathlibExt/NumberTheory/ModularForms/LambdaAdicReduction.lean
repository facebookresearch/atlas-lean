/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableLatticeCompactGroup
public import MathlibExt.NumberTheory.ModularForms.AttachedRepresentationDescent
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import MathlibExt.RepresentationTheory.SemisimplifiedReductionKernel

/-!
# Representations mod `λ` of eigenforms of weight at least two

* `MetaMathlibExt.DeligneSerre67.exists_isAttached_of_eigenform`: assuming Deligne–Serre's
  Théorème 6.1 (`Deligne61`) and the Chebotarev density theorem, a true eigenform of weight at least
  `2` with eigenvalues in a discrete valuation ring `O ⊂ ℂ` has an attached representation mod `λ`.

`Deligne61` is an explicit hypothesis, not proved here: it is meant as an existential form of
Deligne–Serre's Théorème 6.1 and (6.1.1), giving a `λ`-adic representation over some topological
field `E` with the traces and determinants of (6.1.1) at Frobenius elements. The docstring of
`exists_isAttached_of_eigenform` describes the intended witness.
-/

@[expose] public section


set_option autoImplicit false

open CongruenceSubgroup ModularFormClass Matrix.GeneralLinearGroup

namespace MetaMathlibExt.DeligneSerre67

local notation "GQ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

open CongruentForms

/-- The hypothesis `Deligne61`. For every `N` with `NeZero N`, every `k ≥ 2`, every Dirichlet
character `ε` mod `N`, every nonzero `f ∈ M_k(Γ₁(N))` with nebentypus `ε`
(`ModularForm.HasNebentypus ε f`), every discrete valuation ring `O ⊆ ℂ` with finite residue field,
every prime `ℓ` lying in the maximal ideal of `O` such that `ε` takes its values in `O`, and every
`a : ℕ → O` with `heckeCoeff N ε f p n = a p * qCoeff f n` for every prime `p ∤ N` and every `n`,
there are
* a field `E` with a topology making it a topological ring;
* an open subring `O_E` of `E` that is a local principal ideal ring with fraction field `E`, finite
  residue field and open maximal ideal;
* a local ring homomorphism `j : O →+* O_E`;
* a continuous homomorphism `ρ : Gal(ℚ̄/ℚ) →* GL₂(E)`

such that for every prime `p ∤ Nℓ` and every maximal ideal `𝔭` of `ℤ̄` (the integral closure of `ℤ`
in `ℚ̄`) with `𝔭 ∩ ℤ = pℤ`, `ρ` is trivial on the inertia group of `𝔭`, and every arithmetic
Frobenius element `σ` at `𝔭` has `Tr ρ(σ) = j(a_p)` and `det ρ(σ) = j(y)` for some `y ∈ O` equal
to `ε(p) p^(k-1)` in `ℂ`. -/
def Deligne61 : Prop :=
  ∀ {N : ℕ} [NeZero N] {k : ℕ} {ε : DirichletCharacter ℂ N} (f : ModularForm (Gamma1 N) (k : ℤ)),
    2 ≤ k → f ≠ 0 → ModularForm.HasNebentypus ε f →
    ∀ (O : Subring ℂ) [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] (ℓ : ℕ),
      ℓ.Prime → (ℓ : O) ∈ IsLocalRing.maximalIdeal O → (∀ d, ε d ∈ O) →
    ∀ a : ℕ → O, (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, heckeCoeff N ε f p n = a p * qCoeff f n) →
      ∃ (E : Type) (_ : Field E) (_ : TopologicalSpace E) (_ : IsTopologicalRing E)
        (OE : Subring E) (_ : IsLocalRing OE) (_ : IsPrincipalIdealRing OE)
        (_ : IsFractionRing OE E) (_ : Finite (IsLocalRing.ResidueField OE)) (j : O →+* OE)
        (_ : IsLocalHom j) (ρ : GQ →* GL (Fin 2) E),
        IsOpen (OE : Set E) ∧ IsOpen (IsLocalRing.maximalIdeal OE : Set OE) ∧ Continuous ρ ∧
        ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
          ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
            𝔭.under ℤ = Ideal.span {(p : ℤ)} →
            (∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
            ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
              (ρ σ : Matrix (Fin 2) (Fin 2) E).trace = (j (a p) : E) ∧
              ∃ y : O, (y : ℂ) = ε (p : ZMod N) * (p : ℂ) ^ (k - 1) ∧
                (ρ σ : Matrix (Fin 2) (Fin 2) E).det = (j y : E)

-- A matrix in `GL_n(K)` with entries and inverse entries in `O` (`StableLattice.integralGL`), as
-- an element of `GL_n(O)`.
def toIntegralGL {E : Type*} [Field E] (OE : Subring E) {n : Type*} [Fintype n] [DecidableEq n]
    (A : GL n E) (hA : A ∈ StableLattice.integralGL OE) : GL n OE where
  val := Matrix.of fun i j ↦ ⟨(A : Matrix n n E) i j, hA.1 i j⟩
  inv := Matrix.of fun i j ↦ ⟨((A⁻¹ : GL n E) : Matrix n n E) i j, hA.2 i j⟩
  val_inv := by
    apply Matrix.map_injective (f := OE.subtype) Subtype.val_injective
    change (_ * _ : Matrix n n OE).map OE.subtype = (1 : Matrix n n OE).map OE.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Units.mul_inv A
  inv_val := by
    apply Matrix.map_injective (f := OE.subtype) Subtype.val_injective
    change (_ * _ : Matrix n n OE).map OE.subtype = (1 : Matrix n n OE).map OE.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Units.inv_mul A

-- `toIntegralGL` maps back to the given matrix.
theorem toIntegralGL_map {E : Type*} [Field E] (OE : Subring E) {n : Type*} [Fintype n]
    [DecidableEq n] (A : GL n E) (hA : A ∈ StableLattice.integralGL OE) :
    ((toIntegralGL OE A hA : GL n OE) : Matrix n n OE).map OE.subtype = A := by
  ext i j
  rfl

-- The semisimplified reduction of a continuous representation over `E`, with the traces and
-- determinants of (6.1.1), has open kernel and the reduced traces and determinants.
theorem exists_residual_of_lambdaAdic {O : Subring ℂ} [IsLocalRing O] {N ℓ k : ℕ}
    {ε : DirichletCharacter ℂ N} (a : ℕ → O) {E : Type} [Field E]
    [TopologicalSpace E] [IsTopologicalRing E] (OE : Subring E) [IsLocalRing OE]
    [IsPrincipalIdealRing OE] [IsFractionRing OE E] (hOE : IsOpen (OE : Set E))
    (hm : IsOpen (IsLocalRing.maximalIdeal OE : Set OE)) (j : O →+* OE) [IsLocalHom j]
    (ρ : GQ →* GL (Fin 2) E) (hρ : Continuous ρ)
    (hρp : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} →
        (∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
        ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ σ : Matrix (Fin 2) (Fin 2) E).trace = (j (a p) : E) ∧
          ∃ y : O, (y : ℂ) = ε (p : ZMod N) * (p : ℂ) ^ (k - 1) ∧
            (ρ σ : Matrix (Fin 2) (Fin 2) E).det = (j y : E)) :
    ∃ φ : GQ →* GL (Fin 2) (IsLocalRing.ResidueField OE),
      IsSemisimpleModule (MonoidAlgebra (IsLocalRing.ResidueField OE) GQ)
        (Representation.asModule ((stdRep (Fin 2) (IsLocalRing.ResidueField OE)).comp φ)) ∧
      IsOpen (φ.ker : Set GQ) ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          (∀ σ ∈ 𝔭.inertia GQ, φ σ = 1) ∧
          ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (φ σ : Matrix (Fin 2) (Fin 2) _).trace =
              IsLocalRing.ResidueField.map j (IsLocalRing.residue O (a p)) ∧
            ∃ y : O, (y : ℂ) = ε (p : ZMod N) * (p : ℂ) ^ (k - 1) ∧
              (φ σ : Matrix (Fin 2) (Fin 2) _).det =
                IsLocalRing.ResidueField.map j (IsLocalRing.residue O y) := by
  classical
  obtain ⟨P, hP⟩ := StableLattice.exists_conj_mem_integralGL OE hOE ρ hρ
  have hinj : ∀ A B : GL (Fin 2) OE, (A : Matrix (Fin 2) (Fin 2) OE).map OE.subtype =
      (B : Matrix (Fin 2) (Fin 2) OE).map OE.subtype → A = B := fun A B h ↦
    Units.ext (Matrix.map_injective Subtype.val_injective h)
  have hmap1 : (1 : Matrix (Fin 2) (Fin 2) OE).map OE.subtype = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  -- the integral representation
  let ρ₀ : GQ →* GL (Fin 2) OE :=
    { toFun := fun s ↦ toIntegralGL OE _ (hP s)
      map_one' := hinj _ _ (by
        rw [toIntegralGL_map, Units.val_one, hmap1, map_one, mul_one, inv_mul_cancel,
          Units.val_one])
      map_mul' := fun s t ↦ hinj _ _ (by
        change _ = ((toIntegralGL OE _ (hP s) : Matrix (Fin 2) (Fin 2) OE) *
          (toIntegralGL OE _ (hP t) : Matrix (Fin 2) (Fin 2) OE)).map OE.subtype
        rw [Matrix.map_mul, toIntegralGL_map, toIntegralGL_map, toIntegralGL_map,
          ← Units.val_mul]
        congr 1
        rw [map_mul]
        group) }
  have hval : ∀ s, (ρ₀ s : Matrix (Fin 2) (Fin 2) OE).map OE.subtype =
      ((P⁻¹ * ρ s * P : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) := fun s ↦
    toIntegralGL_map OE _ (hP s)
  have hconj : ∀ s, ((P⁻¹ * ρ s * P : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
      ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) * (ρ s : Matrix (Fin 2) (Fin 2) E) *
        ((P⁻¹⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) := fun s ↦ by
    rw [inv_inv, Units.val_mul, Units.val_mul]
  have htr : ∀ s, OE.subtype (ρ₀ s : Matrix (Fin 2) (Fin 2) OE).trace =
      (ρ s : Matrix (Fin 2) (Fin 2) E).trace := fun s ↦ by
    rw [AddMonoidHom.map_trace, hval, hconj, Matrix.trace_units_conj]
  have hdet : ∀ s, OE.subtype (ρ₀ s : Matrix (Fin 2) (Fin 2) OE).det =
      (ρ s : Matrix (Fin 2) (Fin 2) E).det := fun s ↦ by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hval, hconj, Matrix.det_units_conj]
  obtain ⟨φ, hss, hch', hker⟩ := exists_semisimple_reduction_ker_le ρ₀
  have hch : ∀ g, (φ g : Matrix (Fin 2) (Fin 2) _).charpoly =
      ((ρ₀ g : Matrix (Fin 2) (Fin 2) OE).map (IsLocalRing.residue OE)).charpoly := fun g ↦ by
    rw [Matrix.charpoly_map, ← hch' g]
    exact (Matrix.charpoly_toLin' _).symm
  refine ⟨φ, (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).1 hss,
    ?_, ?_⟩
  · -- the kernel contains the open set of elements reducing to `1`
    have hcont : ∀ i j, Continuous fun s ↦ (ρ₀ s : Matrix (Fin 2) (Fin 2) OE) i j := by
      intro i j
      refine Continuous.subtype_mk ?_ _
      exact (Units.continuous_val.comp
        ((continuous_const.mul hρ).mul continuous_const)).matrix_elem i j
    set U : Set GQ := ⋂ i, ⋂ j, (fun s ↦ (ρ₀ s : Matrix (Fin 2) (Fin 2) OE) i j -
      (1 : Matrix (Fin 2) (Fin 2) OE) i j) ⁻¹' (IsLocalRing.maximalIdeal OE : Set OE)
    have hUo : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      hm.preimage ((hcont i j).sub continuous_const)
    have hU1 : (1 : GQ) ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_preimage, map_one, Units.val_one, sub_self,
        SetLike.mem_coe]
      exact fun _ _ ↦ Ideal.zero_mem _
    have hUker : U ⊆ φ.ker := by
      intro s hs
      simp only [U, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe] at hs
      refine hker s ?_
      ext i j
      rw [Matrix.map_apply, ← Matrix.map_one (IsLocalRing.residue OE) (map_zero _) (map_one _),
        Matrix.map_apply]
      exact Ideal.Quotient.eq.2 (hs i j)
    exact Subgroup.isOpen_of_mem_nhds φ.ker (g := 1)
      (Filter.mem_of_superset (hUo.mem_nhds hU1) hUker)
  · intro p hp hd 𝔭 h𝔭 hp𝔭
    obtain ⟨hin, hfr⟩ := hρp p hp hd 𝔭 h𝔭 hp𝔭
    refine ⟨fun σ hσ ↦ hker σ ?_, fun σ hσ ↦ ?_⟩
    · have h1 : ρ₀ σ = 1 := hinj _ _ (by
        rw [hval, hin σ hσ, mul_one, inv_mul_cancel, Units.val_one, Units.val_one, hmap1])
      rw [h1, Units.val_one]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    · obtain ⟨htrσ, y, hy, hdetσ⟩ := hfr σ hσ
      obtain ⟨ht, hdt⟩ := Matrix.trace_eq_and_det_eq_of_charpolyRev_eq
        (M := (φ σ : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField OE)))
        (M' := (ρ₀ σ : Matrix (Fin 2) (Fin 2) OE).map (IsLocalRing.residue OE))
        (by rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hch σ])
      have ht0 : (ρ₀ σ : Matrix (Fin 2) (Fin 2) OE).trace = j (a p) :=
        Subtype.val_injective ((htr σ).trans htrσ)
      have hd0 : (ρ₀ σ : Matrix (Fin 2) (Fin 2) OE).det = j y :=
        Subtype.val_injective ((hdet σ).trans hdetσ)
      refine ⟨?_, y, hy, ?_⟩
      · rw [ht, ← AddMonoidHom.map_trace, ht0, IsLocalRing.ResidueField.map_residue]
      · rw [hdt, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hd0,
          IsLocalRing.ResidueField.map_residue]

/-- **Representations mod `λ` attached to eigenforms of weight at least `2`.** Let `f ≠ 0` be a
modular form of type `(k, ε)` on `Γ₀(N)` (on `Γ₁(N)` with `ModularForm.HasNebentypus ε`),
`k ≥ 2`, that is an eigenvector of the Hecke operators `T_p`, `p ∤ N`, with eigenvalues `a_p` in a
discrete valuation subring `O ⊂ ℂ` with finite residue field `k_λ` of characteristic `ℓ`, the
values of `ε` lying in `O`. Assume Deligne–Serre's Théorème 6.1 in the form `Deligne61` and the
Chebotarev density theorem in the form `FrobeniusFillsImage.ChebotarevFrob`. Then there is a
semisimple representation `ρ : Gal(ℚ̄/ℚ) → GL₂(k_f)` attached to `(k, ε, (a_p mod λ))`
(`IsAttached`).

`Deligne61` is an existential weakening of Théorème 6.1 (Deligne–Serre, Théorème 6.1 and (6.1.1),
p. 520). Théorème 6.1 gives `ρ_λ` over `K_λ`, for the number field `K` generated by the `a_p` and
the `ε(p)` and the place `λ` of `K` below `O`. The completion `E` of `Frac(O)`, with its valuation
ring `O_E` and the completion map `O → O_E`, contains `K_λ` and is a witness. The proof (§6.12)
takes a `ρ_λ`-stable lattice (`StableLattice.exists_conj_mem_integralGL`), reduces it modulo the
maximal ideal and semisimplifies (`Matrix.GeneralLinearGroup.exists_semisimple_reduction_ker_le`),
and realizes the result over `k_f`
(`exists_isAttached_of_finite`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Théorème 6.1, p. 520, and §6.12, p. 523. -/
theorem exists_isAttached_of_eigenform (hDel : Deligne61)
    (hCheb : FrobeniusFillsImage.ChebotarevFrob) {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    {ε : DirichletCharacter ℂ N} (f : ModularForm (Gamma1 N) (k : ℤ))
    (hf0 : f ≠ 0) (hfε : ModularForm.HasNebentypus ε f) (O : Subring ℂ)
    [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓO : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) (hε : ∀ d, ε d ∈ O) (a : ℕ → O)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, heckeCoeff N ε f p n = a p * qCoeff f n) :
    ∃ (F : Type) (_ : Field F) (ρ : GQ →* GL (Fin 2) F)
      (ι : F →+* IsLocalRing.ResidueField O),
      IsAttached O N ℓ k ε (fun p ↦ IsLocalRing.residue O (a p)) ρ ι := by
  obtain ⟨E, _, _, _, OE, _, _, _, _, j, _, ρ, hOE, hm, hρ, hρp⟩ :=
    hDel f hk hf0 hfε O ℓ hℓ hℓO hε a ha
  obtain ⟨φ, hss, hopen, hφ⟩ := exists_residual_of_lambdaAdic a OE hOE hm j ρ hρ hρp
  exact exists_isAttached_of_finite hCheb (mul_ne_zero (NeZero.ne N) hℓ.ne_zero) hε _
    (IsLocalRing.ResidueField.map j) φ hopen hφ

end MetaMathlibExt.DeligneSerre67

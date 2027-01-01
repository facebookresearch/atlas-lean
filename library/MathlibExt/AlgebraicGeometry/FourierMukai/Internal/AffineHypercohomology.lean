/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.AcyclicCovers
public import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure

/-!
# Hypercohomology of quasi-coherent complexes over affine opens

Let `I` be a K-injective complex with injective terms of module sheaves on a scheme, whose
cohomology sheaves are quasi-coherent; no boundedness is assumed. Over an affine open subset, the
cohomology of the complex of sections of `I` is the module of sections of the cohomology sheaves
(`exists_d_eq`, `exists_lift_section`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
  AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.FourierMukai.Internal

open SectionExt AffineVanishing AcyclicCovers

noncomputable section

variable {X : Scheme.{u}}

/-- **Extensions out of a coproduct.** If `Extᵏ(G i, F) = 0` for every `k ≥ 1` and every `i`, then
`Extᵏ(∐ G, F) = 0` for every `k ≥ 1`. -/
private theorem ext_sigma_eq_zero {ι : Type u} (G : ι → X.Modules) (k : ℕ) : ∀ (F : X.Modules)
    (_ : ∀ i (k : ℕ), 1 ≤ k → ∀ x : Ext (G i) F k, x = 0) (x : Ext (∐ G) F (k + 1)), x = 0 := by
  induction k with
  | zero =>
    intro F hF x
    have hS := injSC_shortExact F
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (∐ G) hS x
      (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    have h1 : ∀ i, ∃ l : G i ⟶ (injSC F).X₂, l ≫ (injSC F).g = Sigma.ι G i ≫ g := fun i => by
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ (G i) hS (Ext.mk₀ (Sigma.ι G i ≫ g))
        (zero_add 1) (hF i 1 le_rfl _)
      obtain ⟨l, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
      rw [Ext.mk₀_comp_mk₀] at hz
      exact ⟨l, (Ext.mk₀_bijective _ _).1 hz⟩
    choose l hl using h1
    have h2 : g = Sigma.desc l ≫ (injSC F).g := by
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc_assoc, hl]
    rw [← hy, h2, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
      Ext.comp_zero]
    rfl
  | succ k ih =>
    intro F hF x
    have hS := injSC_shortExact F
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (∐ G) hS x
      (Ext.eq_zero_of_injective _) (n₀ := k + 1) rfl
    have h1 : y = 0 := ih _ (fun i m hm z => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ (G i) hS z rfl (hF i _ (by omega) _)
      rw [← hw, Ext.eq_zero_of_injective w, Ext.zero_comp]) y
    rw [← hy, h1, Ext.zero_comp]
    rfl

/-- **Affine opens generate.** Every module sheaf on a scheme is a quotient of a coproduct of the
module sheaves `Zf V` representing sections over affine open subsets `V`. -/
private theorem exists_epi_sigma (F : X.Modules) : ∃ (ι : Type u) (V : ι → X.affineOpens)
    (π : (∐ fun i => Zf (V i : X.Opens)) ⟶ F), Epi π := by
  refine ⟨Σ V : X.affineOpens, Γ(F, (V : X.Opens)), fun i => i.1,
    Sigma.desc fun i => (secEquiv _ _).symm i.2, ?_⟩
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun U s x hx => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  let i : Σ V : X.affineOpens, Γ(F, (V : X.Opens)) := ⟨⟨V, hV⟩, F.presheaf.map (homOfLE hVU).op s⟩
  refine ⟨V, hVU, hxV, (Sigma.ι (fun i : Σ V : X.affineOpens, Γ(F, (V : X.Opens)) =>
    Zf (i.1 : X.Opens)) i).app V (one V), ?_⟩
  have h1 := Sigma.ι_comp_desc (f := fun i : Σ V : X.affineOpens, Γ(F, (V : X.Opens)) =>
    Zf (i.1 : X.Opens)) (fun i => (secEquiv _ F).symm i.2) i
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c V) h1) (one V))
  refine h2.trans ?_
  rw [← secEquiv_eq]
  exact Equiv.apply_symm_apply _ _

variable (I : CochainComplex X.Modules ℤ)

/-- Complexes of module sheaves whose cohomology sheaves are quasi-coherent. -/
def QCoh : Prop :=
  ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (I.homology n)

variable {I}

private lemma acy_Zf (hI : QCoh I) {U : X.Opens} (hU : IsAffineOpen U) : Acy I (Zf U) :=
  fun n k hk x => acy_of_isAffineOpen (I.homology n) (hI n) hU k hk x

private lemma exists_acy (hI : QCoh I) (F : X.Modules) :
    ∃ (P : X.Modules) (π : P ⟶ F), Epi π ∧ Acy I P := by
  obtain ⟨ι, V, π, hπ⟩ := exists_epi_sigma F
  refine ⟨_, π, hπ, fun n k hk x => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ext_sigma_eq_zero _ k _ (fun i k hk x => acy_Zf hI (V i).2 n k hk x) x

variable [I.IsKInjective]

/-- For K-injective `I` with `QCoh I`, a local boundary over an affine open is a boundary. -/
theorem exists_d_eq (hI : QCoh I) {U : X.Opens} (hU : IsAffineOpen U) {m n : ℤ} (hm : m + 1 = n)
    (s : Γ(I.X n, U)) (hs : (I.pOpcycles n).app U s = 0) :
    ∃ t : Γ(I.X m, U), (I.d m n).app U t = s := by
  obtain ⟨h, hh⟩ := exists_comp_d_eq (exists_acy hI) (acy_Zf hI hU) hm ((secEquiv U _).symm s) (by
    apply (secEquiv U _).injective
    rw [secEquiv_comp, Equiv.apply_symm_apply, hs, secEquiv_eq]
    rfl)
  refine ⟨secEquiv U _ h, ?_⟩
  rw [← secEquiv_comp, hh, Equiv.apply_symm_apply]

/-- For a K-injective `I` of injectives with `QCoh I`, `Hⁿ(I)` lifts to cocycles on affine opens. -/
theorem exists_lift_section [∀ n, Injective (I.X n)] (hI : QCoh I) {U : X.Opens}
    (hU : IsAffineOpen U) (n : ℤ) (y : Γ(I.homology n, U)) :
    ∃ z : Γ(I.cycles n, U), (I.homologyπ n).app U z = y := by
  obtain ⟨z, hz⟩ := exists_lift_homology (exists_acy hI) (acy_Zf hI hU) n ((secEquiv U _).symm y)
  refine ⟨secEquiv U _ z, ?_⟩
  rw [← secEquiv_comp, hz, Equiv.apply_symm_apply]

omit [I.IsKInjective] in
/-- Sections with zero differential are sections of the cocycles. -/
lemma exists_cycle {U : X.Opens} {n m : ℤ} (hm : n + 1 = m) (s : Γ(I.X n, U))
    (hs : (I.d n m).app U s = 0) : ∃ z : Γ(I.cycles n, U), (I.iCycles n).app U z = s := by
  have h1 : (secEquiv U _).symm s ≫ I.d n m = 0 := by
    apply (secEquiv U _).injective
    rw [secEquiv_comp, Equiv.apply_symm_apply, hs, secEquiv_eq]
    rfl
  refine ⟨secEquiv U _ (I.liftCycles _ m (by simp [← hm]) h1), ?_⟩
  rw [← secEquiv_comp, I.liftCycles_i, Equiv.apply_symm_apply]

end

end MathlibExt.AlgebraicGeometry.FourierMukai.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.VectorBundle.ComplexKZero
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.NormNum

open Set Topology

namespace ComplexTopologicalKTheory.Test

-- A complex line lives over true and a zero-dimensional complex vector space over false.
private abbrev fibres : Bool → Type
  | false => Fin 0 → ℂ
  | true => ℂ

private noncomputable instance : (b : Bool) → NormedAddCommGroup (fibres b)
  | false => inferInstanceAs (NormedAddCommGroup (Fin 0 → ℂ))
  | true => inferInstanceAs (NormedAddCommGroup ℂ)

private noncomputable instance : (b : Bool) → NormedSpace ℂ (fibres b)
  | false => inferInstanceAs (NormedSpace ℂ (Fin 0 → ℂ))
  | true => inferInstanceAs (NormedSpace ℂ ℂ)

private instance (b : Bool) : Module.Finite ℂ (fibres b) := by
  cases b
  · exact inferInstanceAs (Module.Finite ℂ (Fin 0 → ℂ))
  · exact inferInstanceAs (Module.Finite ℂ ℂ)

private noncomputable def family : BundleFamily Bool where
  fibre b := ModuleCat.of ℂ (fibres b)
  topology := inferInstanceAs (TopologicalSpace (Σ b : Bool, fibres b))
  continuous_proj := continuous_sigma (fun _ ↦ continuous_const)

private noncomputable def onSingleton (b : Bool) (x : ({b} : Set Bool)) :
    fibres b ≃ₗ[ℂ] family.fibre x := by
  obtain ⟨x, hx⟩ := x
  change x = b at hx
  subst x
  exact LinearEquiv.refl _ _

private noncomputable def chart (b : Bool) : family.Chart where
  domain := {b}
  isOpen_domain := isOpen_discrete _
  model := fibres b
  finite := inferInstance
  linear := onSingleton b
  openEmbedding := by
    let S := ({b} : Set Bool)
    let _ : Unique S := ⟨⟨b, rfl⟩, fun x ↦ Subtype.ext x.2⟩
    let h : S × fibres b ≃ₜ fibres b :=
      (Homeomorph.prodComm S (fibres b)).trans (Homeomorph.prodUnique _ _)
    have hh : IsOpenEmbedding (fun v : fibres b ↦ (⟨b, v⟩ : family.Total)) :=
      IsOpenEmbedding.sigmaMk (σ := fibres)
    have he : (fun p : S × fibres b ↦ (⟨p.1, onSingleton b p.1 p.2⟩ : family.Total)) =
        (fun v : fibres b ↦ (⟨b, v⟩ : family.Total)) ∘ h := by
      funext ⟨x, v⟩
      rcases x with ⟨x, hx⟩
      change x = b at hx
      subst x
      rfl
    rw [he]
    exact hh.comp h.isOpenEmbedding

private noncomputable def lineOnTrue : FiniteComplexBundle Bool where
  toBundleFamily := family
  locally_trivial b := ⟨chart b, rfl⟩

-- The positive witness would be excluded by a single fixed-rank model.
example : lineOnTrue.rank false = 0 ∧ lineOnTrue.rank true = 1 := by
  change Module.finrank ℂ (Fin 0 → ℂ) = 0 ∧ Module.finrank ℂ ℂ = 1
  simp

-- Reflecting the base, rather than identifying the fibres pointwise, changes the class.
private def flip : C(Bool, Bool) := ⟨Bool.not, continuous_of_discreteTopology⟩

example : bundleClass lineOnTrue ≠ bundleClass (lineOnTrue.pullback flip) := by
  intro eq
  obtain ⟨h⟩ := (bundleClass_eq_iff _ _).mp eq
  have hm := (h.linear true).finrank_eq
  change Module.finrank ℂ ℂ = Module.finrank ℂ (Fin 0 → ℂ) at hm
  norm_num [Module.finrank_pi, CommSemiring.finrank_self] at hm

-- Dimensions at a point respect isomorphism and addition, and extend to virtual classes.
private noncomputable def rankOnClasses {X : Type} [TopologicalSpace X] (x : X) :
    BundleClasses X →+ ℤ where
  toFun := Quotient.lift (fun E ↦ (E.rank x : ℤ))
    (fun _ _ ⟨h⟩ ↦ congrArg (fun n : ℕ ↦ (n : ℤ)) (h.linear x).finrank_eq)
  map_zero' := by
    change (Module.finrank ℂ (Fin 0 → ℂ) : ℤ) = 0
    simp
  map_add' a b := by
    induction a using Quotient.inductionOn with | h E =>
    induction b using Quotient.inductionOn with | h F =>
    let _ := E.finite_fibre x
    let _ := F.finite_fibre x
    change (Module.finrank ℂ (E.fibre x × F.fibre x) : ℤ) =
      (Module.finrank ℂ (E.fibre x) : ℤ) + (Module.finrank ℂ (F.fibre x) : ℤ)
    rw [Module.finrank_prod, Nat.cast_add]

-- Restriction sees the nonzero fibre at true, and sees the zero fibre at false.
example : restrictBasepoint true (ofBundle lineOnTrue) ≠
    restrictBasepoint false (ofBundle lineOnTrue) := by
  intro h
  change pullbackKZero (ContinuousMap.const PUnit true) (ofBundle lineOnTrue) =
    pullbackKZero (ContinuousMap.const PUnit false) (ofBundle lineOnTrue) at h
  rw [pullbackKZero_ofBundle, pullbackKZero_ofBundle] at h
  have hd := congrArg (Algebra.GrothendieckAddGroup.lift (rankOnClasses PUnit.unit)) h
  change Algebra.GrothendieckAddGroup.lift (rankOnClasses PUnit.unit)
    (.of (bundleClass (lineOnTrue.pullback (ContinuousMap.const PUnit true)))) =
    Algebra.GrothendieckAddGroup.lift (rankOnClasses PUnit.unit)
      (.of (bundleClass (lineOnTrue.pullback (ContinuousMap.const PUnit false)))) at hd
  rw [Algebra.GrothendieckAddGroup.lift_of, Algebra.GrothendieckAddGroup.lift_of] at hd
  change (Module.finrank ℂ ℂ : ℤ) = (Module.finrank ℂ (Fin 0 → ℂ) : ℤ) at hd
  norm_num [Module.finrank_pi, CommSemiring.finrank_self] at hd

-- The complex line with an indiscrete total space cannot be a vector bundle.
private def indiscreteLine : BundleFamily PUnit.{1} where
  fibre _ := ModuleCat.of ℂ ℂ
  topology := ⊤
  continuous_proj := by
    let _ : TopologicalSpace (Σ _ : PUnit, ℂ) := ⊤
    have h : (Sigma.fst : (Σ _ : PUnit, ℂ) → PUnit) = (fun _ ↦ PUnit.unit) := by
      funext p
      exact Subsingleton.elim p.1 PUnit.unit
    exact h.symm ▸ continuous_const

example : ¬ ∃ c : indiscreteLine.Chart, PUnit.unit ∈ c.domain := by
  rintro ⟨c, hc⟩
  let x : c.domain := ⟨PUnit.unit, hc⟩
  let e : c.model ≃ₗ[ℂ] ℂ := c.linear x
  let v : c.model := e.symm 1
  have hv : v ≠ 0 := by
    intro he
    have h := e.symm_apply_eq.mp he
    exact one_ne_zero (h.trans e.map_zero)
  let U : Set (c.domain × c.model) := Prod.snd ⁻¹' ({0} : Set c.model)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage continuous_snd
  obtain ⟨V, hV, hpre⟩ := c.openEmbedding.isEmbedding.isInducing.isOpen_iff.mp hU
  change @IsOpen _ ⊤ V at hV
  rcases (TopologicalSpace.isOpen_top_iff V).mp hV with h | h
  · rw [h, preimage_empty] at hpre
    have hm : (x, v) ∈ U := hv
    simp [← hpre] at hm
  · rw [h, preimage_univ] at hpre
    have hm : (x, (0 : c.model)) ∈ U := hpre ▸ mem_univ _
    exact hm rfl

end ComplexTopologicalKTheory.Test

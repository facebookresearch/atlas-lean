/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SmoothingGlobal
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Kähler forms in small shifts of a nef class

Work on a compact complex manifold with finite-dimensional second real de Rham cohomology. If the
class of a closed two-form `α` lies in the closure of the Kähler cone, then for every `t > 0` the
class of `α + t • η` contains a Kähler form, for `η` a Kähler form (`nef_shift`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set
open scoped Manifold ContDiff Topology

private theorem exists_coords {Z H : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup H]
    [Module ℝ H] [FiniteDimensional ℝ H] (cl : Z →ₗ[ℝ] H) (Z1 : Submodule ℝ Z) :
    ∃ (N : ℕ) (β : Fin N → Z) (X : Fin N → H →ₗ[ℝ] ℝ), (∀ i, β i ∈ Z1) ∧ ∀ w ∈ Z1.map cl,
      cl (∑ i, X i w • β i) = w := by
  let b := Module.finBasis ℝ (Z1.map cl)
  have hrep : ∀ i, ∃ z ∈ Z1, cl z = (b i : H) := fun i ↦ (b i).2
  choose β hβ1 hβ2 using hrep
  choose X hX using fun i ↦ LinearMap.exists_extend (b.coord i)
  refine ⟨_, β, X, hβ1, fun w hw ↦ ?_⟩
  have h1 := congrArg (fun w : Z1.map cl ↦ (w : H)) (b.sum_repr ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
  rw [map_sum]
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : X i w = b.coord i ⟨w, hw⟩ := congrArg (fun f ↦ f ⟨w, hw⟩) (hX i)
  rw [map_smul, hβ2, h2]; rfl

private theorem exists_separate {H : Type*} [AddCommGroup H] [Module ℝ H] (W : Submodule ℝ H)
    {c : H} (h : c ∉ W) : ∃ f : H →ₗ[ℝ] ℝ, f c ≠ 0 ∧ ∀ w ∈ W, f w = 0 := by
  obtain ⟨f, hf, hfW⟩ := W.exists_le_ker_of_notMem h
  exact ⟨f, hf, fun w hw ↦ hfW hw⟩

private theorem closure_split {Z H : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup H]
    [Module ℝ H] [FiniteDimensional ℝ H] [TopologicalSpace H] (hτ : ∀ f : H →ₗ[ℝ] ℝ, Continuous f)
    (cl : Z →ₗ[ℝ] H) (Z1 : Submodule ℝ Z) {S : Set H} (hS : ∀ s ∈ S, s ∈ Z1.map cl) (C : Z → ℝ)
    {c : H} (hc : c ∈ closure S) {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ S, ∃ (N : ℕ) (β : Fin N → Z) (x : Fin N → ℝ), (∀ i, β i ∈ Z1) ∧
      cl (∑ i, x i • β i) = c - s ∧ ∑ i, |x i| * C (β i) ≤ t := by
  have hcW : c ∈ Z1.map cl := by
    by_contra h
    obtain ⟨f, hf, hfW⟩ := exists_separate _ h
    have h1 : IsClosed {c | f c = 0} := isClosed_eq (hτ f) continuous_const
    have h2 : closure S ⊆ {c | f c = 0} := closure_minimal (fun c hc ↦ hfW c (hS c hc)) h1
    exact hf (h2 hc)
  obtain ⟨N, β, X, hβ1, hβ2⟩ := exists_coords cl Z1
  have hcont : Continuous fun s : H ↦ ∑ i, |X i c - X i s| * C (β i) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_const.sub (hτ (X i))).abs).mul continuous_const
  obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.mp hc {s | ∑ i, |X i c - X i s| * C (β i) < t}
    (isOpen_lt hcont continuous_const) (by simp [ht])
  refine ⟨s, hs2, N, β, fun i ↦ X i (c - s), hβ1, hβ2 _ (Submodule.sub_mem _ hcW (hS s hs2)), ?_⟩
  have h5 : ∑ i, |X i c - X i s| * C (β i) < t := hs1
  simp only [map_sub]
  exact h5.le

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]

omit [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem continuous_functional [FiniteDimensional ℝ (H2 n M)] (f : H2 n M →ₗ[ℝ] ℝ) :
    letI := cohomologyTopology n M
    Continuous f := by
  let := cohomologyTopology n M
  let e := (Module.finBasis ℝ (H2 n M)).equivFun
  have h1 : Continuous (f ∘ₗ e.symm.toLinearMap) :=
    LinearMap.continuous_of_finiteDimensional _
  have h2 : Continuous e := continuous_induced_dom
  have h3 : (f : H2 n M → ℝ) = (f ∘ₗ e.symm.toLinearMap) ∘ e := by
    funext c; simp
  rw [h3]
  exact h1.comp h2

-- Closed forms of type (1,1).
private def closedOneOne (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (En n) M]
    [IsManifold 𝓘(ℝ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] :
    Submodule ℝ (ClosedTwoForms n M) where
  carrier := {β | ∀ x, OneOne (formAt β.val.val x)}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun ha hb x ↦ (ha x).add (hb x)
  smul_mem' := fun c _ ha x ↦ (ha x).smul c

theorem formAt_kahler {κ : ClosedTwoForms n M} (hκ : κ ∈ KahlerForms n M) (x : M) :
    Pos (formAt κ.val.val x) := ⟨fun u v ↦ hκ.1 x u v, fun v hv ↦ hκ.2 x v hv⟩

omit [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem sum_form_psd {η : ClosedTwoForms n M} (hη : ∀ x, Pos (formAt η.val.val x)) {N : ℕ}
    {β : Fin N → ClosedTwoForms n M} {C x : Fin N → ℝ}
    (hCb : ∀ i y, Psd (C i • formAt η.val.val y + formAt (β i).val.val y) ∧
      Psd (C i • formAt η.val.val y - formAt (β i).val.val y)) {t : ℝ} (ht : ∑ i, |x i| * C i ≤ t)
    (y : M) :
    Psd (t • formAt η.val.val y + formAt (∑ i, x i • β i : ClosedTwoForms n M).val.val y) := by
  have hev : ∀ s : Finset (Fin N), formAt (∑ i ∈ s, x i • β i : ClosedTwoForms n M).val.val y =
      ∑ i ∈ s, x i • formAt (β i).val.val y := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hpsd : ∀ s : Finset (Fin N),
      Psd ((∑ i ∈ s, |x i| * C i) • formAt η.val.val y + ∑ i ∈ s,
        x i • formAt (β i).val.val y) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_smul, add_zero]
      exact ⟨fun u v ↦ rfl, fun v ↦ le_rfl⟩
    | insert a s ha ih =>
      have h1 : Psd ((|x a| * C a) • formAt η.val.val y + x a • formAt (β a).val.val y) := by
        rcases le_total 0 (x a) with h | h
        · have h2 := (hCb a y).1.smul h
          rw [abs_of_nonneg h]
          convert h2 using 1; module
        · have h2 := (hCb a y).2.smul (neg_nonneg.mpr h)
          rw [abs_of_nonpos h]
          convert h2 using 1; module
      have h2 := h1.add ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      convert h2 using 1; module
  have h2 := (hpsd Finset.univ).add ((hη y).psd.smul (sub_nonneg.mpr ht))
  rw [hev]
  convert h2 using 1
  module

private theorem kahler_mem_map {c : H2 n M} (hc : c ∈ kahlerCone n M) :
    c ∈ (closedOneOne n M).map (classOfClosedTwoForm ℝ (Coordinates n) M) := by
  obtain ⟨κ, hκ, rfl⟩ := hc
  exact ⟨κ, fun x ↦ (formAt_kahler hκ x).1, rfl⟩

private theorem nef_split [CompactSpace M] [FiniteDimensional ℝ (H2 n M)] (η α : ClosedTwoForms n M)
    (hη : ∀ x, Pos (formAt η.val.val x))
    (hnef : letI := cohomologyTopology n M
      classOfClosedTwoForm ℝ (Coordinates n) M α ∈ closure (kahlerCone n M))
    {t : ℝ} (ht : 0 < t) : ∃ κ ∈ KahlerForms n M, ∃ ζ : ClosedTwoForms n M,
      classOfClosedTwoForm ℝ (Coordinates n) M ζ = classOfClosedTwoForm ℝ (Coordinates n) M α -
        classOfClosedTwoForm ℝ (Coordinates n) M κ ∧
      ∀ y, Psd (t • formAt η.val.val y + formAt ζ.val.val y) := by
  have hb : ∀ β : ClosedTwoForms n M, ∃ C : ℝ, β ∈ closedOneOne n M →
      ∀ y, Psd (C • formAt η.val.val y + formAt β.val.val y) ∧
        Psd (C • formAt η.val.val y - formAt β.val.val y) := fun β ↦ by
    by_cases h : β ∈ closedOneOne n M
    · obtain ⟨C, -, hC⟩ := exists_form_bound η.val hη β.val h
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose C hC using hb
  let := cohomologyTopology n M
  have hcf : ∀ f : H2 n M →ₗ[ℝ] ℝ, Continuous f := continuous_functional
  have hS : ∀ s ∈ kahlerCone n M, s ∈ (closedOneOne n M).map
      (classOfClosedTwoForm ℝ (Coordinates n) M) := fun s hs ↦ kahler_mem_map hs
  have key := closure_split hcf (classOfClosedTwoForm ℝ (Coordinates n) M)
    (closedOneOne n M) hS C hnef ht
  obtain ⟨s, hs, N, β, x, hβ, hcl, hsum⟩ := key
  obtain ⟨κ, hκ, hκs⟩ := hs
  refine ⟨κ, hκ, ∑ i, x i • β i, ?_, ?_⟩
  · rw [hκs]; exact hcl
  · exact sum_form_psd hη (fun i ↦ hC (β i) (hβ i)) hsum

private theorem mem_range_of_mkQ {X Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z]
    [Module ℝ Z] (D : X →ₗ[ℝ] Z) {z : Z} (h : (LinearMap.range D).mkQ z = 0) : ∃ x, D x = z :=
  (Submodule.Quotient.mk_eq_zero _).mp h

omit [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem exists_exact {α : ClosedTwoForms n M}
    (h : classOfClosedTwoForm ℝ (Coordinates n) M α = 0) :
    ∃ θ : Forms n M 1, d ℝ (En n) M 1 θ = α.val := by
  obtain ⟨θ, hθ⟩ := mem_range_of_mkQ (dToClosed ℝ (En n) M 1) h
  exact ⟨θ, congrArg Subtype.val hθ⟩

theorem nef_shift [CompactSpace M] [FiniteDimensional ℝ (H2 n M)] (η α : ClosedTwoForms n M)
    (hη : ∀ x, Pos (formAt η.val.val x))
    (hnef : letI := cohomologyTopology n M
      classOfClosedTwoForm ℝ (Coordinates n) M α ∈ closure (kahlerCone n M))
    {t : ℝ} (ht : 0 < t) : ∃ (χ : ClosedTwoForms n M) (θ : Forms n M 1),
      (∀ x, Pos (formAt χ.val.val x)) ∧ χ.val = α.val + t • η.val + d ℝ (En n) M 1 θ := by
  obtain ⟨κ, hκ, ζ, hζ, hp⟩ := nef_split η α hη hnef ht
  obtain ⟨θ, hθ⟩ := exists_exact (α := κ + ζ - α) (by
    rw [map_sub, map_add, hζ]; abel)
  refine ⟨κ + ζ + t • η, θ, fun y ↦ ?_, ?_⟩
  swap
  · rw [hθ]
    change κ.val + ζ.val + t • η.val = α.val + t • η.val + (κ.val + ζ.val - α.val)
    abel
  have e1 : formAt (κ + ζ + t • η).val.val y = formAt κ.val.val y + formAt ζ.val.val y +
      t • formAt η.val.val y := rfl
  have h2 := (formAt_kahler hκ y).add_psd (hp y)
  rw [e1]
  convert h2 using 1
  abel

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.CompactVanishing

import MathlibExt.Analysis.Complex.SeveralVariables.AdditiveSplitting
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Local vanishing of the cohomology of bounded families

Every complex point has arbitrarily small compact neighbourhoods near which the modules of bounded
families of sections of an analytic line bundle have no cohomology of positive degree.
-/

public section

namespace MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies

open CategoryTheory TopologicalSpace Opposite Filter Topology Set Complex
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction
open MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
open LocalFunctions

universe w

section Box

variable {d : ℕ}

/-- The real coordinates of a point of the coordinate space. -/
private noncomputable def coord (k : Fin d × Bool) (y : CoordinateSpace d) : ℝ :=
  if k.2 then (y k.1).im else (y k.1).re

private theorem continuous_coord (k : Fin d × Bool) : Continuous (coord k) := by
  unfold coord
  split
  · fun_prop
  · fun_prop

/-- A closed box in the real coordinates. -/
private def box (α β : Fin d × Bool → ℝ) : Set (CoordinateSpace d) :=
  {y | ∀ k, coord k y ∈ Icc (α k) (β k)}

private theorem isCompact_box (α β : Fin d × Bool → ℝ) : IsCompact (box α β) := by
  let e := EuclideanSpace.equiv (Fin d) ℂ
  have h₁ : box α β = e ⁻¹' (Set.pi univ fun i ↦
      Icc (α (i, false)) (β (i, false)) ×ℂ Icc (α (i, true)) (β (i, true))) := by
    ext y
    simp only [box, mem_ofPred_eq, Prod.forall, Bool.forall_bool, mem_preimage, Set.mem_pi,
      mem_univ, true_imp_iff, Complex.mem_reProdIm]
    exact Iff.rfl
  rw [h₁]
  exact e.toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun i ↦ isCompact_Icc.reProdIm isCompact_Icc)

private theorem box_subsingleton (α : Fin d × Bool → ℝ) : (box α α).Subsingleton := by
  intro y hy y' hy'
  have h (k : Fin d × Bool) : coord k y = coord k y' :=
    (le_antisymm (hy k).2 (hy k).1).trans (le_antisymm (hy' k).2 (hy' k).1).symm
  ext i
  exact Complex.ext (h (i, false)) (h (i, true))

/-- A complex coordinate adapted to a real coordinate of a box. -/
private theorem exists_coordinate (α β : Fin d × Bool → ℝ) (k : Fin d × Bool) :
    ∃ (ℓ : CoordinateSpace d →L[ℂ] ℂ) (v : CoordinateSpace d) (a b : ℝ), ℓ v = 1 ∧
      (∀ y, (ℓ y).re = coord k y) ∧ (∀ y ∈ box α β, (ℓ y).im ∈ Icc a b) ∧
      ∀ s ∈ Icc (α k) (β k), ∀ y ∈ box α β, ∀ t ∈ Icc a b,
        y + ((s : ℂ) + t * I - ℓ y) • v ∈ box α β := by
  classical
  obtain ⟨i, _ | _⟩ := k
  · refine ⟨EuclideanSpace.proj i, EuclideanSpace.single i 1, α (i, true), β (i, true), by simp,
      fun y ↦ rfl, fun y hy ↦ hy (i, true), fun s hs y hy t ht ⟨i', b⟩ ↦ ?_⟩
    by_cases hi : i' = i
    · subst hi
      have h₁ : (y + ((s : ℂ) + t * I - EuclideanSpace.proj i' y) •
          EuclideanSpace.single i' (1 : ℂ)) i' = (s : ℂ) + t * I := by simp
      cases b
      · have h₂ : coord (i', false) (y + ((s : ℂ) + t * I - EuclideanSpace.proj i' y) •
            EuclideanSpace.single i' (1 : ℂ)) = s := by
          change (Complex.re _) = s
          rw [h₁]
          simp
        rw [h₂]
        exact hs
      · have h₂ : coord (i', true) (y + ((s : ℂ) + t * I - EuclideanSpace.proj i' y) •
            EuclideanSpace.single i' (1 : ℂ)) = t := by
          change (Complex.im _) = t
          rw [h₁]
          simp
        rw [h₂]
        exact ht
    · have h₁ : (y + ((s : ℂ) + t * I - EuclideanSpace.proj i y) •
          EuclideanSpace.single i (1 : ℂ)) i' = y i' := by simp [hi]
      have h₂ : coord (i', b) (y + ((s : ℂ) + t * I - EuclideanSpace.proj i y) •
          EuclideanSpace.single i (1 : ℂ)) = coord (i', b) y := by
        simp only [coord, h₁]
      rw [h₂]
      exact hy (i', b)
  · refine ⟨(-I) • EuclideanSpace.proj i, EuclideanSpace.single i I, -β (i, false),
      -α (i, false), by simp, fun y ↦ ?_, fun y hy ↦ ?_, fun s hs y hy t ht ⟨i', b⟩ ↦ ?_⟩
    · change (-I * y i).re = (y i).im
      simp
    · have h₁ : (((-I) • EuclideanSpace.proj (𝕜 := ℂ) i : CoordinateSpace d →L[ℂ] ℂ) y).im =
          -(y i).re := by
        change (-I * y i).im = _
        simp
      rw [h₁]
      exact ⟨neg_le_neg (hy (i, false)).2, neg_le_neg (hy (i, false)).1⟩
    · have hℓ : ((-I) • EuclideanSpace.proj (𝕜 := ℂ) i : CoordinateSpace d →L[ℂ] ℂ) y =
          -I * y i := rfl
      rw [hℓ]
      by_cases hi : i' = i
      · subst hi
        have h₁ : (y + ((s : ℂ) + t * I - -I * y i') •
            EuclideanSpace.single i' I) i' = ((-t : ℝ) : ℂ) + s * I := by
          have h₀ : (EuclideanSpace.single i' I : CoordinateSpace d) i' = I := by simp
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₀]
          push_cast
          linear_combination (t + y i') * I_mul_I
        cases b
        · have h₂ : coord (i', false) (y + ((s : ℂ) + t * I - -I * y i') •
              EuclideanSpace.single i' I) = -t := by
            change (Complex.re _) = -t
            rw [h₁]
            simp
          rw [h₂]
          exact ⟨le_neg.2 ht.2, neg_le.2 ht.1⟩
        · have h₂ : coord (i', true) (y + ((s : ℂ) + t * I - -I * y i') •
              EuclideanSpace.single i' I) = s := by
            change (Complex.im _) = s
            rw [h₁]
            simp
          rw [h₂]
          exact hs
      · have h₁ : (y + ((s : ℂ) + t * I - -I * y i) • EuclideanSpace.single i I) i' = y i' := by
          simp [hi]
        have h₂ : coord (i', b) (y + ((s : ℂ) + t * I - -I * y i) • EuclideanSpace.single i I) =
            coord (i', b) y := by
          simp only [coord, h₁]
        rw [h₂]
        exact hy (i', b)

private theorem box_inter_level (α β : Fin d × Bool → ℝ) (k : Fin d × Bool) {t : ℝ}
    (ht : t ∈ Icc (α k) (β k)) : box α β ∩ {y | coord k y = t} =
      box (Function.update α k t) (Function.update β k t) := by
  ext y
  constructor
  · rintro ⟨hy, hyt⟩ k'
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self, Function.update_self]
      exact ⟨hyt.ge, hyt.le⟩
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      exact hy k'
  · intro hy
    have h₁ : coord k y = t := by
      have h₂ := hy k
      rw [Function.update_self, Function.update_self] at h₂
      exact le_antisymm h₂.2 h₂.1
    refine ⟨fun k' ↦ ?_, h₁⟩
    by_cases hk : k' = k
    · subst hk
      rw [h₁]
      exact ht
    · have h₂ := hy k'
      rwa [Function.update_of_ne hk, Function.update_of_ne hk] at h₂

end Box

namespace Cocycle

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] {J : Type} (C : Cocycle X d J)
  [T2Space (space X)] [HasExt.{w} (AnalyticModules X d)]

omit [T2Space (space X)] in
theorem acyclicNear_empty (M : AnalyticModules X d) (q : ℕ) :
    AcyclicNear (∅ : Set (space X)) M q :=
  acyclicNear_iff.2 fun _ _ _ ↦
    vanishesNear_iff.2 ⟨⊥, empty_subset _, bot_le, coh_bot_eq_zero _ _ _⟩

/-- Bounded families near a level set of a real coordinate in a box split. -/
private theorem splitsNear_box (S : Type) (z : space X) (j : J) (α β : Fin d × Bool → ℝ)
    (hbox : box α β ⊆ chartSet d z (C.dom j)) (k : Fin d × Bool) {s t : ℝ} (hst : s ≤ t) :
    SplitsNear ((chartAt (CoordinateSpace d) z).symm '' (box α β ∩ {y | coord k y ≤ s}))
      ((chartAt (CoordinateSpace d) z).symm '' (box α β ∩ {y | coord k y ∈ Icc s t}))
      (C.bounded S ⊤) 0 := by
  classical
  let φ := chartAt (CoordinateSpace d) z
  have hcont : ContinuousOn φ.symm (box α β) := φ.continuousOn_symm.mono fun y hy ↦ (hbox hy).1
  have hcomp {T : Set ℝ} (hT : IsClosed T) :
      IsCompact (φ.symm '' (box α β ∩ {y | coord k y ∈ T})) :=
    ((isCompact_box α β).inter_right (hT.preimage (continuous_coord k))).image_of_continuousOn
      (hcont.mono inter_subset_left)
  have hleft {y : CoordinateSpace d} (hy : y ∈ box α β) : φ (φ.symm y) = y :=
    φ.right_inv (hbox hy).1
  have hinter : φ.symm '' (box α β ∩ {y | coord k y ≤ s}) ∩
      φ.symm '' (box α β ∩ {y | coord k y ∈ Icc s t}) =
        φ.symm '' (box α β ∩ {y | coord k y = s}) := by
    ext p
    constructor
    · rintro ⟨⟨y, ⟨hy, hys⟩, rfl⟩, y', ⟨hy', hys'⟩, h⟩
      have h₁ : y' = y := by rw [← hleft hy, ← hleft hy', h]
      subst h₁
      exact ⟨y', ⟨hy, le_antisymm hys hys'.1⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
      exact ⟨⟨y, ⟨hy, hys.le⟩, rfl⟩, y, ⟨hy, hys.ge, hys.le.trans hst⟩, rfl⟩
  by_cases hs : s ∈ Icc (α k) (β k)
  swap
  · refine AcyclicNear.splitsNear (hcomp isClosed_Iic) (hcomp isClosed_Icc) ?_
    have h₁ : box α β ∩ {y | coord k y = s} = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      rintro hy rfl
      exact hs (hy k)
    erw [hinter, h₁, image_empty]
    exact acyclicNear_empty _ _
  refine splitsNear_iff.2 fun U hU η ↦ ?_
  obtain ⟨f, rfl⟩ := exists_eq_ofSection η
  have hU' : φ.symm '' (box α β ∩ {y | coord k y = s}) ⊆ U := fun p hp ↦ hU (by
    erw [hinter]
    exact hp)
  have hf := C.isBounded_fam f
  -- The family is bounded near the level set.
  obtain ⟨V, B, hV, hB₀, hB⟩ := (hf.locBdd j).exists_bound
    (K := φ.symm '' (box α β ∩ {y | coord k y = s})) (hcomp isClosed_singleton) (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hU' ⟨y, hy, rfl⟩, (hbox hy.1).2⟩)
  let N : Opens (space X) := V ⊓ (U ⊓ C.dom j)
  obtain ⟨ℓ, v, a, b, hv, hre, him, hline⟩ := exists_coordinate α β k
  obtain ⟨Ω₁, Ω₂, A, hΩ₁, hΩ₂, hA, hK₁, hK₂, hΩ, hsplit⟩ :=
    MathlibExt.Analysis.Complex.SeveralVariables.exists_bounded_splitting (isCompact_box α β) ℓ hv
      him (fun y hy t ht ↦ hline s hs y hy t ht) (Ω := chartSet d z N) (isOpen_chartSet z N.2)
      (fun y hy hys ↦ by
        rw [hre] at hys
        exact ⟨(hbox hy).1, hV ⟨y, ⟨hy, hys⟩, rfl⟩, hU' ⟨y, ⟨hy, hys⟩, rfl⟩, (hbox hy).2⟩)
  choose f₁ f₂ hf₁ hf₂ hb₁ hb₂ hf₁₂ using fun σ ↦
    hsplit (fun y ↦ fam f (σ, j) (φ.symm y)) B
      (((hf.holOn σ j).mono (N' := (N : Set (space X)))
        (show (N : Set (space X)) ⊆ U ∩ C.dom j from fun p hp ↦ hp.2)).differentiableOn N.2 z)
      fun y hy ↦ hB σ _ hy.2.1
  let W (Ω : Set (CoordinateSpace d)) (hΩ : IsOpen Ω) : Opens (space X) :=
    ⟨φ.source ∩ φ ⁻¹' Ω, φ.isOpen_inter_preimage hΩ⟩ ⊓ C.dom j
  have hW {Ω : Set (CoordinateSpace d)} (hΩ : IsOpen Ω) (f' : S → CoordinateSpace d → ℂ)
      (hd : ∀ σ, DifferentiableOn ℂ (f' σ) Ω) (hb : ∀ σ, ∀ y ∈ Ω, ‖f' σ y‖ ≤ A * B) :
      ∃ t : (C.bounded S ⊤).val.obj (op (W Ω hΩ)), ∀ σ, ∀ p ∈ W Ω hΩ,
        fam t (σ, j) p = f' σ (φ p) := by
    obtain ⟨t, ht⟩ := C.exists_section_of_local (Q := ⊤) j (U := W Ω hΩ) inf_le_right
      (fun σ p ↦ f' σ (φ p))
      (fun σ ↦ (holOn_of_differentiableOn z hΩ (hd σ)).mono (N' := (W Ω hΩ : Set (space X)))
        (show (W Ω hΩ : Set (space X)) ⊆ φ.source ∩ φ ⁻¹' Ω from fun p hp ↦ hp.1))
      (locBdd_iff.2 fun p hp ↦ ⟨W Ω hΩ, (W Ω hΩ).2.mem_nhds hp, A * B, fun σ q hq ↦
        hb σ _ hq.1.2⟩) fun _ _ ↦ trivial
    refine ⟨t, fun σ p hp ↦ ?_⟩
    rw [ht σ j p hp hp.2, C.self j p hp.2, one_mul]
  obtain ⟨t₁, ht₁⟩ := hW hΩ₁ f₁ hf₁ hb₁
  obtain ⟨t₂, ht₂⟩ := hW hΩ₂ f₂ hf₂ hb₂
  have hWU : W Ω₁ hΩ₁ ⊓ W Ω₂ hΩ₂ ≤ U := fun p hp ↦ by
    have h₁ := (hΩ ⟨hp.1.1.2, hp.2.1.2⟩).2.2.1
    rwa [φ.left_inv hp.1.1.1] at h₁
  have hmem {y : CoordinateSpace d} (hy : y ∈ box α β) {Ω : Set (CoordinateSpace d)}
      (hΩ : IsOpen Ω) (hyΩ : y ∈ Ω) : φ.symm y ∈ W Ω hΩ :=
    ⟨⟨φ.map_target (hbox hy).1, by rw [mem_preimage, hleft hy]; exact hyΩ⟩, (hbox hy).2⟩
  refine ⟨W Ω₁ hΩ₁, W Ω₂ hΩ₂, ?_, ?_, hWU, ofSection t₁, ofSection t₂, ?_⟩
  · rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    exact hmem hy hΩ₁ (hK₁ y hy (by rw [hre]; exact hys))
  · rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    exact hmem hy hΩ₂ (hK₂ y hy (by rw [hre]; exact hys.1))
  · rw [restrict_ofSection, restrict_ofSection, restrict_ofSection, ← ofSection_sub]
    refine congrArg ofSection (C.eq_of_fam_eq j (inf_le_left.trans inf_le_right) fun σ p hp ↦ ?_)
    rw [fam_sub, fam_res, fam_res, fam_res, cut_of_mem _ _ hp]
    change _ = cut _ (fam t₁) (σ, j) p - cut _ (fam t₂) (σ, j) p
    rw [cut_of_mem _ _ hp, cut_of_mem _ _ hp, ht₁ σ p hp.1, ht₂ σ p hp.2]
    have h₁ := hf₁₂ σ (φ p) ⟨hp.1.1.2, hp.2.1.2⟩
    rwa [φ.left_inv hp.1.1.1] at h₁

/-- Classes of degree zero of a module near a level set of a real coordinate in a box split if the
sections of the module near compact sets come from bounded families. -/
private theorem splitsNear_box_of_hom {ι : Type} (C : ι → Cocycle X d J) (S : ι → Type)
    (M : AnalyticModules X d) (φ : ∀ i, (C i).bounded (S i) ⊤ ⟶ M)
    (hφ : ∀ (K : Set (space X)) (_ : IsCompact K) (U : Opens (space X)) (_ : K ⊆ U)
      (t : M.val.obj (op U)), ∃ (V : Opens (space X)) (_ : K ⊆ V) (h : V ≤ U) (i : ι)
        (T : ((C i).bounded (S i) ⊤).val.obj (op V)), (φ i).val.app (op V) T = res M h t)
    (z : space X) (j : J) (O : Opens (space X)) (hO : ∀ i, O ≤ (C i).dom j)
    (α β : Fin d × Bool → ℝ) (hbox : box α β ⊆ chartSet d z O) (k : Fin d × Bool) {s t : ℝ}
    (hst : s ≤ t) :
    SplitsNear ((chartAt (CoordinateSpace d) z).symm '' (box α β ∩ {y | coord k y ≤ s}))
      ((chartAt (CoordinateSpace d) z).symm '' (box α β ∩ {y | coord k y ∈ Icc s t})) M 0 := by
  have hcomp {T : Set ℝ} (hT : IsClosed T) :
      IsCompact ((chartAt (CoordinateSpace d) z).symm '' (box α β ∩ {y | coord k y ∈ T})) :=
    ((isCompact_box α β).inter_right (hT.preimage (continuous_coord k))).image_of_continuousOn
      ((chartAt (CoordinateSpace d) z).continuousOn_symm.mono fun y hy ↦ (hbox hy.1).1)
  refine splitsNear_iff.2 fun U hU η ↦ ?_
  obtain ⟨f, rfl⟩ := exists_eq_ofSection η
  obtain ⟨V, hKV, hV, i, T, hT⟩ := hφ _ ((hcomp isClosed_Iic).inter (hcomp isClosed_Icc)) U hU f
  have hbox' : box α β ⊆ chartSet d z ((C i).dom j) := fun y hy ↦ ⟨(hbox hy).1, hO i (hbox hy).2⟩
  obtain ⟨A, B, hA, hB, hAB, η₁, η₂, hη⟩ :=
    splitsNear_iff.1 ((C i).splitsNear_box (S i) z j α β hbox' k hst) V hKV (ofSection T)
  refine ⟨A, B, hA, hB, hAB.trans hV, mapCoh (φ i) η₁, mapCoh (φ i) η₂, ?_⟩
  have h₁ := congrArg (mapCoh (φ i)) hη
  rw [← restrict_mapCoh, mapCoh_ofSection, hT, ← restrict_ofSection, restrict_restrict,
    mapCoh_sub, ← restrict_mapCoh, ← restrict_mapCoh] at h₁
  exact h₁

/-- A module whose classes of degree zero near level sets of boxes split has no cohomology of
positive degree near a box of a chart. -/
private theorem acyclicNear_box (M : AnalyticModules X d) (z : space X) (O : Opens (space X))
    (hsplit : ∀ α β : Fin d × Bool → ℝ, box α β ⊆ chartSet d z O → ∀ (k : Fin d × Bool) (s t : ℝ),
      s ≤ t → SplitsNear
        ((chartAt (CoordinateSpace d) z).symm '' (box α β ∩ {y | coord k y ≤ s}))
        ((chartAt (CoordinateSpace d) z).symm '' (box α β ∩ {y | coord k y ∈ Icc s t})) M 0)
    (F : Finset (Fin d × Bool)) (α β : Fin d × Bool → ℝ) (hF : ∀ k ∉ F, α k = β k)
    (hbox : box α β ⊆ chartSet d z O) (q : ℕ) :
    AcyclicNear ((chartAt (CoordinateSpace d) z).symm '' box α β) M (q + 1) := by
  classical
  induction F using Finset.induction_on generalizing α β q with
  | empty =>
    obtain rfl : α = β := funext fun k ↦ hF k (Finset.notMem_empty k)
    exact acyclicNear_of_subsingleton ((box_subsingleton α).image _) _ q
  | insert k F hk ih =>
    let φ := chartAt (CoordinateSpace d) z
    let K : Set (space X) := φ.symm '' box α β
    let g (p : space X) : ℝ := coord k (φ p)
    have hleft {y : CoordinateSpace d} (hy : y ∈ box α β) : φ (φ.symm y) = y :=
      φ.right_inv (hbox hy).1
    have hK : IsCompact K := (isCompact_box α β).image_of_continuousOn
      (φ.continuousOn_symm.mono fun y hy ↦ (hbox hy).1)
    have hg : ContinuousOn g K := by
      refine (continuous_coord k).comp_continuousOn (φ.continuousOn.mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact φ.map_target (hbox hy).1
    have hpre (T : Set ℝ) : K ∩ g ⁻¹' T = φ.symm '' (box α β ∩ {y | coord k y ∈ T}) := by
      ext p
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hyT⟩
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        rw [mem_preimage] at hyT
        change coord k (φ (φ.symm y)) ∈ T at hyT
        rwa [hleft hy] at hyT
      · rintro ⟨y, ⟨hy, hyT⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, ?_⟩
        change coord k (φ (φ.symm y)) ∈ T
        rwa [hleft hy]
    -- The level sets are boxes with one free coordinate less.
    have hlevel (t : ℝ) (r : ℕ) : AcyclicNear (K ∩ g ⁻¹' {t}) M (r + 1) := by
      rw [hpre]
      by_cases ht : t ∈ Icc (α k) (β k)
      · have h₁ : box α β ∩ {y | coord k y ∈ ({t} : Set ℝ)} =
            box (Function.update α k t) (Function.update β k t) := box_inter_level α β k ht
        rw [h₁]
        refine ih _ _ (fun k' hk' ↦ ?_) (fun y hy ↦ hbox ?_) r
        · by_cases h : k' = k
          · subst h
            rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h, Function.update_of_ne h]
            exact hF k' fun h' ↦ (Finset.mem_insert.1 h').elim h hk'
        · rw [← h₁] at hy
          exact hy.1
      · have h₁ : box α β ∩ {y | coord k y ∈ ({t} : Set ℝ)} = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          rintro hy rfl
          exact ht (hy k)
        rw [h₁, image_empty]
        exact acyclicNear_empty _ _
    refine acyclicNear_iff.2 fun U hU ξ ↦ vanishesNear_of_level_sets hK hg ξ
      (fun t ↦ acyclicNear_iff.1 (hlevel t q) U (inter_subset_left.trans hU) ξ) fun s t hst ↦ ?_
    cases q with
    | zero =>
      rw [hpre, hpre]
      exact hsplit α β hbox k s t hst
    | succ q =>
      have hclosed {T : Set ℝ} (hT : IsClosed T) : IsCompact (K ∩ g ⁻¹' T) :=
        hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed hT) inter_subset_left
      refine AcyclicNear.splitsNear (hclosed isClosed_Iic) (hclosed isClosed_Icc) ?_
      have h : (K ∩ g ⁻¹' Iic s) ∩ (K ∩ g ⁻¹' Icc s t) = K ∩ g ⁻¹' {s} := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨hx, h₁⟩, -, h₂, -⟩
          exact ⟨hx, le_antisymm h₁ h₂⟩
        · rintro ⟨hx, h₁⟩
          exact ⟨⟨hx, h₁.le⟩, hx, h₁.ge, h₁.le.trans hst⟩
      rw [h]
      exact hlevel s q

omit [T2Space (space X)] [HasExt.{w} (AnalyticModules X d)] in
/-- Every point has arbitrarily small neighbourhoods that are boxes in a chart. -/
private theorem exists_box {x : space X} {U : Opens (space X)} (hx : x ∈ U) :
    ∃ α β : Fin d × Bool → ℝ, box α β ⊆ chartSet d x U ∧
      (chartAt (CoordinateSpace d) x).symm '' box α β ∈ 𝓝 x := by
  let φ := chartAt (CoordinateSpace d) x
  have hxs : x ∈ φ.source := mem_chart_source _ x
  let O : Set (CoordinateSpace d) := chartSet d x U
  have hO : IsOpen O := isOpen_chartSet x U.2
  have hxO : φ x ∈ O := ⟨φ.map_source hxs, by
    rw [mem_preimage, φ.left_inv hxs]
    exact hx⟩
  -- A box around the point in the chart.
  let e := EuclideanSpace.equiv (Fin d) ℂ
  have hO' : e.symm ⁻¹' O ∈ 𝓝 (e (φ x)) :=
    (hO.preimage e.symm.continuous).mem_nhds (by
      rw [mem_preimage, e.symm_apply_apply]
      exact hxO)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO'
  let α (k : Fin d × Bool) : ℝ := coord k (φ x) - r / 3
  let β (k : Fin d × Bool) : ℝ := coord k (φ x) + r / 3
  have hbox : box α β ⊆ O := by
    intro y hy
    have h₁ : e y ∈ Metric.ball (e (φ x)) r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h₂ := hy (i, false)
      have h₃ := hy (i, true)
      have h₄ : |(e y i - e (φ x) i).re| ≤ r / 3 := by
        rw [Complex.sub_re, abs_le]
        exact ⟨by linarith [h₂.1, show α (i, false) = (e (φ x) i).re - r / 3 from rfl,
          show coord (i, false) y = (e y i).re from rfl],
          by linarith [h₂.2, show β (i, false) = (e (φ x) i).re + r / 3 from rfl,
          show coord (i, false) y = (e y i).re from rfl]⟩
      have h₅ : |(e y i - e (φ x) i).im| ≤ r / 3 := by
        rw [Complex.sub_im, abs_le]
        exact ⟨by linarith [h₃.1, show α (i, true) = (e (φ x) i).im - r / 3 from rfl,
          show coord (i, true) y = (e y i).im from rfl],
          by linarith [h₃.2, show β (i, true) = (e (φ x) i).im + r / 3 from rfl,
          show coord (i, true) y = (e y i).im from rfl]⟩
      linarith
    have h₂ := hball h₁
    rwa [mem_preimage, e.symm_apply_apply] at h₂
  have hnhds : box α β ∈ 𝓝 (φ x) := by
    have h₁ : ∀ᶠ y in 𝓝 (φ x), ∀ k, coord k y ∈ Icc (α k) (β k) :=
      Filter.eventually_all.2 fun k ↦ (continuous_coord k).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (sub_lt_self _ (by positivity)) (lt_add_of_pos_right _ (by positivity)))
    exact h₁
  refine ⟨α, β, hbox, ?_⟩
  exact Filter.mem_of_superset (inter_mem (φ.open_source.mem_nhds hxs)
    ((φ.continuousAt hxs).preimage_mem_nhds hnhds)) fun p hp ↦ ⟨φ p, hp.2, φ.left_inv hp.1⟩

/-- Every point of the domain of a frame has arbitrarily small compact neighbourhoods near which no
module of bounded families of sections has cohomology of positive degree. -/
theorem exists_acyclic_neighbourhood {x : space X} {j : J} (hj : x ∈ C.dom j)
    {U : Opens (space X)} (hx : x ∈ U) : ∃ L ∈ 𝓝 x, IsCompact L ∧ L ⊆ U ∧
      ∀ (S : Type) (q : ℕ), AcyclicNear L (C.bounded S ⊤) (q + 1) := by
  obtain ⟨α, β, hbox, hnhds⟩ := exists_box (d := d) (U := U ⊓ C.dom j) ⟨hx, hj⟩
  refine ⟨_, hnhds, (isCompact_box α β).image_of_continuousOn
    ((chartAt (CoordinateSpace d) x).continuousOn_symm.mono fun y hy ↦ (hbox hy).1), ?_,
    fun S q ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hbox hy).2.1
  · exact acyclicNear_box _ x (U ⊓ C.dom j)
      (fun α β hbox k s t hst ↦ C.splitsNear_box S x j α β
        (fun y hy ↦ ⟨(hbox hy).1, (hbox hy).2.2⟩) k hst)
      Finset.univ α β (fun k hk ↦ (hk (Finset.mem_univ k)).elim) hbox q

/-- If the sections of a module near compact sets come from bounded families of sections of line
bundles that all have a frame on `O`, then every point of `O` has arbitrarily small compact
neighbourhoods near which the module has no cohomology of positive degree. -/
theorem exists_acyclic_neighbourhood_of_hom {ι : Type} (C : ι → Cocycle X d J) (S : ι → Type)
    (M : AnalyticModules X d) (φ : ∀ i, (C i).bounded (S i) ⊤ ⟶ M)
    (hφ : ∀ (K : Set (space X)) (_ : IsCompact K) (U : Opens (space X)) (_ : K ⊆ U)
      (t : M.val.obj (op U)), ∃ (V : Opens (space X)) (_ : K ⊆ V) (h : V ≤ U) (i : ι)
        (T : ((C i).bounded (S i) ⊤).val.obj (op V)), (φ i).val.app (op V) T = res M h t)
    (j : J) {O : Opens (space X)} (hO : ∀ i, O ≤ (C i).dom j) {x : space X} (hx : x ∈ O) :
    ∃ L ∈ 𝓝 x, IsCompact L ∧ L ⊆ O ∧ ∀ q : ℕ, AcyclicNear L M (q + 1) := by
  obtain ⟨α, β, hbox, hnhds⟩ := exists_box (d := d) hx
  refine ⟨_, hnhds, (isCompact_box α β).image_of_continuousOn
    ((chartAt (CoordinateSpace d) x).continuousOn_symm.mono fun y hy ↦ (hbox hy).1), ?_,
    fun q ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hbox hy).2
  · exact acyclicNear_box M x O
      (fun α β hbox k s t hst ↦ splitsNear_box_of_hom C S M φ hφ x j O hO α β hbox k hst)
      Finset.univ α β (fun k hk ↦ (hk (Finset.mem_univ k)).elim) hbox q

end Cocycle

end MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies

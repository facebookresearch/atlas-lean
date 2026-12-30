/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.Stages

/-!
# A finite presentation criterion from a crossed homomorphism to a free group
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.Approx

open RelationModule

section FiniteGen

private theorem exists_finite_of_mem_closure {L : Type*} [Group L] (A B : Set L) (x : L)
    (hx : x ∈ Subgroup.closure (A ∪ B)) :
    ∃ A₀ : Finset L, (A₀ : Set L) ⊆ A ∧ x ∈ Subgroup.closure ((A₀ : Set L) ∪ B) := by
  classical
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨{x}, by simpa using hx, Subgroup.subset_closure (Or.inl (by simp))⟩
    · exact ⟨∅, by simp, Subgroup.subset_closure (Or.inr hx)⟩
  | one => exact ⟨∅, by simp, Subgroup.one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A₁, h1, hx⟩ := hx
    obtain ⟨A₂, h2, hy⟩ := hy
    refine ⟨A₁ ∪ A₂, by simp [h1, h2], Subgroup.mul_mem _ ?_ ?_⟩
    · exact Subgroup.closure_mono (Set.union_subset_union_left _ (by simp)) hx
    · exact Subgroup.closure_mono (Set.union_subset_union_left _ (by simp)) hy
  | inv x _ hx =>
    obtain ⟨A₁, h1, hx⟩ := hx
    exact ⟨A₁, h1, Subgroup.inv_mem _ hx⟩

private theorem exists_finite_generators {L : Type*} [Group L] [hL : Group.FG L] (A B : Set L)
    (h : Subgroup.closure (A ∪ B) = ⊤) :
    ∃ A₀ : Finset L, (A₀ : Set L) ⊆ A ∧ Subgroup.closure ((A₀ : Set L) ∪ B) = ⊤ := by
  classical
  obtain ⟨G', hG, hGfin⟩ := Group.fg_iff.mp hL
  obtain ⟨G, rfl⟩ := hGfin.exists_finset_coe
  choose f hf using fun x : L => exists_finite_of_mem_closure A B x (h ▸ Subgroup.mem_top x)
  refine ⟨G.biUnion f, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, hy⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
    exact (hf x).1 hy
  · rw [eq_top_iff, ← hG, Subgroup.closure_le]
    intro x hx
    refine Subgroup.closure_mono (Set.union_subset_union_left _ ?_) (hf x).2
    intro y hy
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)

end FiniteGen

section Main

universe u v

variable (K : Type u) [Field K] [CharZero K] {L : Type} [Group L] {E : Type v} [MulAction L E]
  {I : Type} [Finite I] (l : I → L) (e : I → E) (c : L → FreeGroup E)

-- Finite presentation criterion for a finitely generated group with a coherent vertex subgroup
-- and a crossed homomorphism, assuming the augmentation ideal over a characteristic-zero field
-- is finitely presented.
theorem isFinitelyPresented_of_crossed [hLfg : Group.FG L]
    (hc : ∀ a b, c (a * b) = c a * actHom a (c b)) (hl : ∀ i, c (l i) = FreeGroup.of (e i))
    (hdist : ∀ i j (g : L), g • e i = e j → i = j)
    (L₀ : Subgroup L) (hL₀ : ∀ g, g ∈ L₀ ↔ c g = 1) (hstab : ∀ i (g : L), g • e i = e i → g ∈ L₀)
    (hgen : Subgroup.closure ((L₀ : Set L) ∪ Set.range l) = ⊤)
    (hcoh : ∀ Q : Subgroup L, Q ≤ L₀ → Q.FG → Group.IsFinitelyPresented Q)
    (hfp : Module.FinitePresentation (MonoidAlgebra K L) (augIdeal K L)) :
    Group.IsFinitelyPresented L := by
  classical
  have hc1 : c 1 = 1 := (hL₀ 1).mp L₀.one_mem
  obtain ⟨Z₀, hZ₀, hZ₀gen⟩ := exists_finite_generators (L₀ : Set L) (Set.range l) hgen
  -- the finite presentation data
  let S := Z₀ ⊕ I
  let gen : S → L := Sum.elim (fun z => (z : L)) l
  let π : FreeGroup S →* L := FreeGroup.lift gen
  have hπ : Function.Surjective π := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, ← hZ₀gen]
    congr 1
    rw [Set.Sum.elim_range]
    congr 1
    exact Subtype.range_coe
  obtain ⟨T, hTker, hspan⟩ := exists_finite_relators (K := K) π hπ hfp
  -- the universal lift
  let Θf : FreeGroup S →* SD L (Letter I L) := FreeGroup.lift
    (Sum.elim (fun z => SemidirectProduct.inr (z : L)) fun i => ⟨FreeGroup.of ⟨i, 1⟩, l i⟩)
  have hlimeq : ∀ (g : L) (p : Letter I L), limMap e (g • p) = g • limMap e p := by
    rintro g ⟨i, x⟩
    exact mul_smul g x (e i)
  let Γ : L →* SD L E :=
    { toFun := fun g => ⟨c g, g⟩
      map_one' := by rw [hc1]; rfl
      map_mul' := fun a b => by rw [hc]; rfl }
  have hΓ : (sdMap (limMap e) hlimeq).comp Θf = Γ.comp π := by
    apply FreeGroup.ext_hom
    rintro (z | i)
    · apply SemidirectProduct.ext
      · simp [Θf, Γ, π, gen, sdMap, (hL₀ z).mp (hZ₀ z.2)]
      · simp [Θf, Γ, π, gen, sdMap]
    · apply SemidirectProduct.ext
      · simp [Θf, Γ, π, gen, sdMap, hl, limMap]
      · simp [Θf, Γ, π, gen, sdMap]
  have hTlim : ∀ t ∈ T, FreeGroup.map (limMap e) (Θf t).left = 1 := by
    intro t ht
    have h := congrArg (fun F => (F t).left) hΓ
    simp only [MonoidHom.comp_apply] at h
    rw [MonoidHom.mem_ker.mp (hTker t ht)] at h
    exact h.trans hc1
  -- the finite stage
  choose! Zt hZtfin hZtstab hZtstage using fun t (ht : t ∈ T) =>
    exists_stage e hdist (Θf t).left (hTlim t ht)
  let Z : Set (I × L) := ⋃ t ∈ T, Zt t
  have hZfin : Z.Finite := T.finite_toSet.biUnion fun t ht => hZtfin t ht
  have hZstab : ∀ q ∈ Z, q.2 • e q.1 = e q.1 := by
    intro q hq
    obtain ⟨t, ht, hq⟩ := Set.mem_iUnion₂.mp hq
    exact hZtstab t ht q hq
  have hZstage : ∀ t ∈ T, FreeGroup.map (stageMap Z) (Θf t).left = 1 := fun t ht =>
    hZtstage t ht Z (Set.subset_biUnion_of_mem (u := Zt) ht)
  let D : Set L := (Z₀ : Set L) ∪ ((fun q : I × L => q.2) '' Z ∪
    (fun q : I × L => (l q.1)⁻¹ * q.2 * l q.1) '' Z)
  let Q : Subgroup L := Subgroup.closure D
  have hQfg : Q.FG := (Subgroup.fg_iff _).mpr
    ⟨D, rfl, (Finset.finite_toSet _).union ((hZfin.image _).union (hZfin.image _))⟩
  have hcinv : ∀ g, c g⁻¹ = actHom g⁻¹ (c g)⁻¹ := by
    intro g
    have h := hc g⁻¹ g
    rw [inv_mul_cancel, hc1] at h
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left h.symm
  have hconj : ∀ i (b : L), b • e i = e i → (l i)⁻¹ * b * l i ∈ L₀ := by
    intro i b hb
    rw [hL₀, mul_assoc, hc, hc, (hL₀ b).mp (hstab i b hb), one_mul, hl, actHom_of, hb, hcinv, hl,
      ← map_mul, inv_mul_cancel, map_one]
  have hQL : Q ≤ L₀ := by
    rw [Subgroup.closure_le]
    rintro x (hx | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact hZ₀ hx
    · exact hstab q.1 q.2 (hZstab q hq)
    · exact hconj q.1 q.2 (hZstab q hq)
  have hQ : ∀ i b, (i, b) ∈ Z → b ∈ Q ∧ (l i)⁻¹ * b * l i ∈ Q := fun i b hb =>
    ⟨Subgroup.subset_closure (Or.inr (Or.inl ⟨(i, b), hb, rfl⟩)),
      Subgroup.subset_closure (Or.inr (Or.inr ⟨(i, b), hb, rfl⟩))⟩
  have hQfp : Group.IsFinitelyPresented Q := hcoh Q hQL hQfg
  have hP : Group.IsFinitelyPresented (AP l Q Z hQ) := isFinitelyPresented_AP l Q Z hQ hZfin
  -- lift the generators
  let θ : FreeGroup S →* AP l Q Z hQ := FreeGroup.lift
    (Sum.elim (fun z => apι l Q Z hQ ⟨z, Subgroup.subset_closure (Or.inl z.2)⟩)
      (apτ l Q Z hQ))
  have hstageeq : ∀ (g : L) (p : Letter I L), stageMap Z (g • p) = g • stageMap Z p :=
    fun _ _ => rfl
  have hθ : (apΘ l Q Z hQ).comp θ = (sdMap (stageMap Z) hstageeq).comp Θf := by
    apply FreeGroup.ext_hom
    rintro (z | i)
    · simp only [MonoidHom.comp_apply, θ, Θf, FreeGroup.lift_apply_of, Sum.elim_inl, apΘ_ι]
      apply SemidirectProduct.ext
      · simp [sdMap]
      · simp [sdMap]
    · simp only [MonoidHom.comp_apply, θ, Θf, FreeGroup.lift_apply_of, Sum.elim_inr, apΘ_τ]
      apply SemidirectProduct.ext
      · simp only [sdMap, SemidirectProduct.map_left, FreeGroup.map.of]
        rfl
      · simp [sdMap]
  have hright : ∀ w, (apΘ l Q Z hQ (θ w)).right = π w := by
    intro w
    have h : (SemidirectProduct.rightHom).comp ((apΘ l Q Z hQ).comp θ) = π := by
      rw [hθ]
      apply FreeGroup.ext_hom
      rintro (z | i)
      · simp [Θf, π, gen, sdMap]
      · simp [Θf, π, gen, sdMap]
    exact congrArg (fun F => F w) h
  have hleft : ∀ w, (apΘ l Q Z hQ (θ w)).left = FreeGroup.map (stageMap Z) (Θf w).left :=
    fun w => congrArg (fun F => (F w).left) hθ
  have hkill : ∀ r ∈ π.ker, θ r = 1 := by
    intro r hr
    apply apΘ_injective l Q Z hQ
    rw [map_one]
    apply SemidirectProduct.ext
    · refine crossed_eq_one (K := K) π hπ (fun w => (apΘ l Q Z hQ (θ w)).left) (fun a b => ?_)
        (T : Set (FreeGroup S)) (fun t ht => ⟨hTker t ht, ?_⟩) hspan r hr
      · simp only [map_mul, SemidirectProduct.mul_left, hright, actAut_apply]
      · simp only [hleft]
        exact hZstage t ht
    · rw [hright, MonoidHom.mem_ker.mp hr]
      rfl
  let σ : L →* AP l Q Z hQ :=
    π.liftOfRightInverse (Function.surjInv hπ) (Function.rightInverse_surjInv hπ) ⟨θ, fun r hr =>
      MonoidHom.mem_ker.mpr (hkill r hr)⟩
  have hσ : ∀ w, σ (π w) = θ w := fun w =>
    MonoidHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv hπ) _ w
  exact isFinitelyPresented_of_retract (SemidirectProduct.rightHom.comp (apΘ l Q Z hQ)) σ
    (fun x => by
      obtain ⟨w, rfl⟩ := hπ x
      rw [hσ]
      exact hright w)

end Main

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.Approx

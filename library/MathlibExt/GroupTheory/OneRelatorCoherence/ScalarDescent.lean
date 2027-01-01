/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.Criterion
public import MathlibExt.FieldTheory.CountableEmbeddingComplex

/-!
# Scalar extension for linear relations over a group algebra
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MonoidAlgebra

universe u v

variable {F : Type u} {K : Type v} [Field F] [Field K] {G : Type} [Group G] {n : ℕ}

private def system (a : Fin n → MonoidAlgebra F G) :=
  LinearMap.ker (Fintype.linearCombination (MonoidAlgebra F G) a)

private theorem system_iff (a x : Fin n → MonoidAlgebra F G) :
    x ∈ system a ↔ ∑ i, x i * a i = 0 := by
  rw [system, LinearMap.mem_ker, Fintype.linearCombination_apply]; rfl

section Change

variable [Algebra F K]

private def extendRow (K : Type v) [Field K] [Algebra F K] (a : Fin n → MonoidAlgebra F G) :
    Fin n → MonoidAlgebra K G := fun i => mapRingHom G (algebraMap F K) (a i)

private def coeffProj (l : K →ₗ[F] F) : MonoidAlgebra K G →+ MonoidAlgebra F G where
  toFun := MonoidAlgebra.map l.toAddMonoidHom
  map_zero' := MonoidAlgebra.map_zero _
  map_add' := MonoidAlgebra.map_add _

omit [Group G] in
private theorem proj_single (l : K →ₗ[F] F) (g : G) (c : K) :
    coeffProj l (single g c) = single g (l c) := MonoidAlgebra.map_single _ _ _

private theorem proj_mul (l : K →ₗ[F] F) (x : MonoidAlgebra K G) (a : MonoidAlgebra F G) :
    coeffProj l (x * mapRingHom G (algebraMap F K) a) = coeffProj l x * a := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | single g c =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, mul_add]
    | single h d =>
      rw [mapRingHom_single, single_mul_single, proj_single, proj_single, single_mul_single,
        mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm d]

private theorem extend_mem (K : Type v) [Field K] [Algebra F K]
    (a x : Fin n → MonoidAlgebra F G) (hx : x ∈ system a) :
    extendRow K x ∈ system (extendRow K a) := by
  rw [system_iff] at hx ⊢
  simpa only [extendRow, map_sum, map_mul, map_zero] using
    congrArg (mapRingHom G (algebraMap F K)) hx

private theorem proj_mem (l : K →ₗ[F] F) (a : Fin n → MonoidAlgebra F G)
    (x : Fin n → MonoidAlgebra K G) (hx : x ∈ system (extendRow K a)) :
    (fun i => coeffProj l (x i)) ∈ system a := by
  rw [system_iff] at hx ⊢
  simpa only [extendRow, map_sum, proj_mul, map_zero] using congrArg (coeffProj l) hx

private theorem system_span (K : Type v) [Field K] [Algebra F K]
    (a : Fin n → MonoidAlgebra F G) :
    system (extendRow K a) = Submodule.span (MonoidAlgebra K G)
      (extendRow (F := F) K '' (system a : Set (Fin n → MonoidAlgebra F G))) := by
  classical
  apply le_antisymm
  · intro x hx
    let b := Module.Free.chooseBasis F K
    let s := Finset.univ.biUnion fun i => (x i).coeff.support.biUnion fun g =>
      (b.repr ((x i).coeff g)).support
    let y := fun j i => coeffProj (b.coord j) (x i)
    have hmem : ∀ j, y j ∈ system a := fun j => proj_mem (b.coord j) a x hx
    have he : x = ∑ j ∈ s, b j • extendRow K (y j) := by
      funext i
      rw [Finset.sum_apply]
      apply MonoidAlgebra.coeff_injective
      ext g
      have hsub : (b.repr ((x i).coeff g)).support ⊆ s := by
        intro j hj
        have hg : g ∈ (x i).coeff.support := by
          by_contra hh
          rw [Finsupp.notMem_support_iff.mp hh, map_zero, Finsupp.support_zero] at hj
          exact Finset.notMem_empty _ hj
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨g, hg, hj⟩⟩
      have hc := b.linearCombination_repr ((x i).coeff g)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
      have hd : ∑ j ∈ s, (b.repr ((x i).coeff g)) j • b j = (x i).coeff g := by
        apply Eq.trans _ hc
        symm
        exact Finset.sum_subset hsub fun j _ hj => by
          rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
      refine hd.symm.trans ?_
      rw [coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, coeff_smul, Finsupp.smul_apply, extendRow, coeff_mapRingHom,
        smul_eq_mul, mul_comm, ← Algebra.smul_def]
      rfl
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨_, hmem j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact extend_mem K a x hx

private theorem system_fg_ascend (K : Type v) [Field K] [Algebra F K]
    (a : Fin n → MonoidAlgebra F G) (h : (system a).FG) : (system (extendRow K a)).FG := by
  classical
  obtain ⟨s, hs⟩ := h
  rw [system_span]
  refine ⟨s.image (extendRow K), ?_⟩
  rw [Finset.coe_image]
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (hs ▸ Submodule.subset_span))
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      rw [show extendRow K (0 : Fin n → MonoidAlgebra F G) = 0 from funext fun _ => map_zero _]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show extendRow K (x + y) = extendRow K x + extendRow K y from
        funext fun _ => map_add _ _ _]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [show extendRow K (c • x) = mapRingHom G (algebraMap F K) c • extendRow K x from
        funext fun _ => map_mul _ _ _]
      exact Submodule.smul_mem _ _ hx

private theorem system_fg_descend (K : Type v) [Field K] [Algebra F K]
    (a : Fin n → MonoidAlgebra F G) (h : (system (extendRow K a)).FG) : (system a).FG := by
  classical
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K)
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  let p : (Fin n → MonoidAlgebra K G) → Fin n → MonoidAlgebra F G :=
    fun y i => coeffProj l (y i)
  have hleft : ∀ x : Fin n → MonoidAlgebra F G, p (extendRow K x) = x := by
    intro x
    funext i
    apply MonoidAlgebra.coeff_injective
    ext g
    change l ((mapRingHom G (algebraMap F K) (x i)).coeff g) = _
    rw [coeff_mapRingHom]
    exact LinearMap.congr_fun hl _
  rw [system_span] at h
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  refine ⟨s.image p, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le, Finset.coe_image]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hs hy
    rw [hleft]
    exact hx
  · intro x hx
    have hx' : extendRow K x ∈ Submodule.span (MonoidAlgebra K G) (s : Set _) := by
      rw [← he]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hx'
    have heq : x = ∑ y ∈ s, coeffProj l (c y) • p y := by
      conv_lhs => rw [← hleft x, ← hc]
      funext i
      simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := hs hy
      change coeffProj l (_ * mapRingHom G (algebraMap F K) (z i)) = _ * p (extendRow K z) i
      rw [proj_mul, hleft]
    rw [heq]
    exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem _ hy))

end Change

private theorem row_over_small_field (a : Fin n → MonoidAlgebra K G) :
    ∃ F : Subfield K, Countable F ∧ ∃ x : Fin n → MonoidAlgebra F G, extendRow K x = a := by
  classical
  let s := Finset.univ.biUnion fun i => (a i).coeff.support.image (a i).coeff
  let E := Subfield.closure (s : Set K)
  have hE : Countable E := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max (s : Set K)).trans
      (sup_le Cardinal.mk_le_aleph0 le_rfl)
  let c (i : Fin n) (g : G) : E := ⟨(a i).coeff g, by
    by_cases hg : g ∈ (a i).coeff.support
    · exact Subfield.subset_closure (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩)
    rw [Finsupp.notMem_support_iff.mp hg]
    exact E.zero_mem⟩
  let x : Fin n → MonoidAlgebra E G := fun i => ofCoeff
    ⟨(a i).coeff.support, c i, fun g => by
      simp only [Finsupp.mem_support_iff, c, ne_eq, ← Subtype.val_inj]; rfl⟩
  refine ⟨E, hE, x, funext fun i => ?_⟩
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [extendRow, coeff_mapRingHom]
  rfl

-- Pass the finite relation criterion over ℂ to any field of characteristic zero.
theorem kerFG_charZero (K : Type v) [Field K] [CharZero K] {G : Type} [Group G]
    (h : KerFG (MonoidAlgebra ℂ G)) : KerFG (MonoidAlgebra K G) := by
  classical
  intro n f
  let a : Fin n → MonoidAlgebra K G := fun i => f (Pi.single i 1)
  have he : f = Fintype.linearCombination (MonoidAlgebra K G) a := by
    apply LinearMap.ext
    intro x
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin n → MonoidAlgebra K G) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [Fintype.linearCombination_apply, a, map_smul]
  rw [he]
  change (system a).FG
  obtain ⟨E, hE, x, hx⟩ := row_over_small_field a
  rw [← hx]
  apply system_fg_ascend
  obtain ⟨j⟩ := Field.nonempty_ringHom_complex_of_countable E
  let _ := j.toAlgebra
  exact system_fg_descend ℂ x (h _ _)

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal

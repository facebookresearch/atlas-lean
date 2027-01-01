/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FilteredComplexSpectralSequence.Coordinates

/-!
# The associated graded in quotient coordinates

Let an integer-indexed chain complex of modules over a ring carry an increasing integer-indexed
filtration by subcomplexes. In each degree, evaluation preserves the cokernel of the preceding
filtration inclusion. The resulting projection identifies the page-zero quotient with the
associated graded and intertwines their differentials.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ} (F : Filtration C ℤ)

/-- A filtration object is identified with its image in the ambient module. -/
def levelEquiv (p n : ℤ) : (F.obj p).X n ≃ₗ[R] filtrationPiece F p n :=
  LinearEquiv.ofInjective ((F.ι.app p).f n).hom
    ((ModuleCat.mono_iff_injective _).1 ((HomologicalComplex.eval _ _ n).map_mono (F.ι.app p)))

/-- Lift a representative to its unique preimage at its filtration level. -/
def preimage (r p n : ℤ) : pageCycles F r p n →ₗ[R] (F.obj p).X n :=
  (levelEquiv F p n).symm.toLinearMap.comp (Submodule.inclusion inf_le_left)

/-- The inclusion at filtration level `p` recovers the given representative. -/
lemma preimage_val {r p n : ℤ} (x : pageCycles F r p n) :
    (F.ι.app p).f n (preimage F r p n x) = x.val :=
  congrArg Subtype.val ((levelEquiv F p n).apply_symm_apply ⟨x.val, x.property.1⟩)

variable {F} in
/-- A graded projection vanishes exactly when the ambient element lies in the preceding level. -/
lemma gradedProjection_zero_iff {p n : ℤ} {a : (F.obj p).X n} :
    (gradedProjection F p).f n a = 0 ↔ (F.ι.app p).f n a ∈ filtrationPiece F (p - 1) n := by
  let f := F.diagram.map (homOfLE (show p - 1 ≤ p by omega))
  let S := (ShortComplex.cokernelSequence f).map (HomologicalComplex.eval _ _ n)
  have he : S.Exact := (ShortComplex.cokernelSequence_exact f).map _
  have comm (b : (F.obj (p - 1)).X n) : (F.ι.app p).f n (f.f n b) = (F.ι.app (p - 1)).f n b :=
    congrArg (fun g : F.obj (p - 1) ⟶ C => g.f n b) (F.ι.naturality (homOfLE (by omega)))
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (S.moduleCat_exact_iff.1 he) a h
    exact ⟨b, (comm b).symm.trans (congrArg (fun y => (F.ι.app p).f n y) hb)⟩
  · rintro ⟨b, hb⟩
    have heq : f.f n b = a := (levelEquiv F p n).injective (Subtype.ext ((comm b).trans hb))
    rw [← heq]
    exact S.zero_apply b

/-- The quotient on page zero, represented in the actual cokernel complex. -/
def gradedClass (p n : ℤ) : pageCycles F 0 p n →ₗ[R] (gradedComplex F p).X n :=
  ((gradedProjection F p).f n).hom.comp (preimage F 0 p n)

/-- Every element in the evaluated graded complex has a page-zero representative. -/
lemma gradedClass_surjective (p n : ℤ) : Function.Surjective (gradedClass F p n) := by
  have he : Epi (gradedProjection F p) := inferInstanceAs (Epi (cokernel.π _))
  intro z
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).1
    ((HomologicalComplex.eval _ _ n).map_epi (gradedProjection F p)) z
  have hx : (F.ι.app p).f n a ∈ pageCycles F 0 p n := by
    refine ⟨⟨a, rfl⟩, ?_⟩
    rw [sub_zero]
    exact d_mem_piece F (show (F.ι.app p).f n a ∈ filtrationPiece F p n from ⟨a, rfl⟩)
  let x : pageCycles F 0 p n := ⟨_, hx⟩
  have hv : preimage F 0 p n x = a := (levelEquiv F p n).injective (Subtype.ext (preimage_val F x))
  exact ⟨x, (congrArg (fun y => (gradedProjection F p).f n y) hv).trans ha⟩

/-- The graded class map has precisely the page-zero relations as its kernel. -/
lemma gradedClass_ker (p n : ℤ) : (gradedClass F p n).ker = pageRelations F 0 p n := by
  ext x
  change (gradedProjection F p).f n (preimage F 0 p n x) = 0 ↔ _
  rw [gradedProjection_zero_iff, preimage_val]
  refine ⟨low_relation F x, fun h => ?_⟩
  obtain ⟨b, hb, hx⟩ := (relation_iff (x := x)).1 h
  rw [add_zero] at hb
  simpa only [sub_add_cancel] using (filtrationPiece F (p - 1) n).add_mem hx (d_mem_piece F hb)

/-- Identify the page-zero quotient with the evaluated associated graded complex. -/
def gradedEquiv (p n : ℤ) : Q F 0 p n ≃ₗ[R] (gradedComplex F p).X n :=
  quotientEquiv (gradedClass F p n) (gradedClass_surjective F p n) (gradedClass_ker F p n)

/-- The graded identification intertwines the chain and quotient differentials. -/
lemma gradedEquiv_comm {p n m : ℤ} (hm : m = n - 1) (a : Q F 0 p n) :
    (gradedComplex F p).d n m (gradedEquiv F p n a) =
      gradedEquiv F p m (quotientD F 0 p n p m (sub_zero p).symm hm a) := by
  obtain ⟨x, rfl⟩ := (pageRelations F 0 p n).mkQ_surjective a
  let y := boundary F 0 p n p m (sub_zero p).symm hm x
  have h : (F.obj p).d n m (preimage F 0 p n x) = preimage F 0 p m y := by
    apply (levelEquiv F p m).injective
    apply Subtype.ext
    change (F.ι.app p).f m ((F.obj p).d n m _) = (F.ι.app p).f m _
    rw [preimage_val]
    exact (congrArg (fun f => ModuleCat.Hom.hom f (preimage F 0 p n x))
      ((F.ι.app p).comm n m)).symm.trans (congrArg (fun z => C.d n m z) (preimage_val F x))
  exact (congrArg (fun f => ModuleCat.Hom.hom f (preimage F 0 p n x))
    ((gradedProjection F p).comm n m)).trans (congrArg (fun z => (gradedProjection F p).f m z) h)

/-- The quotient coordinates of the graded complex in one fixed filtration degree. -/
def gradedCoordinates (p : ℤ) : Coordinates F 0 (gradedComplex F p) where
  p _ := p
  n n := n
  e := gradedEquiv F p
  prev i := by simp
  next i := by simp
  hp _ := (sub_zero p).symm
  hn h := by change _ + 1 = _ at h; omega
  comm _ := gradedEquiv_comm F _

end MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction

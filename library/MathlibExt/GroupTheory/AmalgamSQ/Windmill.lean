/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Rotations
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# A normal subgroup acting with unbounded powers

At each stage thicken the current convex set by one and place its translates
at the cosets of the current subgroup. Pass to the component stabilizer and the
convex hull of the sets in that component. The sets exhaust the tree, so every
rotation belongs to some stage. Equivariance gives the same for its conjugates.
-/

@[expose] public section

open scoped Pointwise

namespace MathlibExt.GroupTheory.AmalgamSQ.Rotations

variable {V G : Type*} {T : Tree V} [Group G] [MulAction G V] {δ : ℕ}
    {R : Rotations T G δ}

private structure Stage (R : Rotations T G δ) where
  H : Subgroup G
  W : Set V
  nonempty : W.Nonempty
  convex : T.Convex W
  invariant : ∀ ⦃g⦄, g ∈ H → g • W = W
  free : ∀ ⦃g⦄, g ∈ H → T.Bounded g → g = 1
  short : ∀ ⦃A g⦄, R.rot A g → g ∉ H → T.Thin (2 * δ + 1) A W

namespace Stage

private def initial (R : Rotations T G δ) (x : V) : Stage R where
  H := ⊥
  W := {x}
  nonempty := ⟨x, rfl⟩
  convex := by
    intro a y b ha hb h
    simp only [Set.mem_singleton_iff] at ha hb
    subst a b
    have := h.dist_eq
    rw [T.refl] at this
    exact (T.zero _ _).mp (by omega)
  invariant := by simp
  free := by simp
  short := by
    intro _ _ _ _ a b _ ha _ hb
    simp only [Set.mem_singleton_iff] at ha hb
    subst a b
    simp


private def sheet (s : Stage R) (i : G ⧸ s.H) : Set V :=
  Quotient.liftOn' i (fun a : G => a • T.near s.W) fun a b h => by
    have he := R.iso.smul_near _ (s.invariant (QuotientGroup.leftRel_apply.mp h))
    rw [← he, ← mul_smul, mul_inv_cancel_left]
    rw [he]

private theorem base_sheet (s : Stage R) : s.sheet (↑(1 : G)) = T.near s.W :=
  one_smul G _

/-- A coset of the stage subgroup is fixed precisely when the conjugate belongs
to that subgroup, by `QuotientGroup.eq`. -/
private theorem fix_iff (s : Stage R) {a g : G} :
    g • (a : G ⧸ s.H) = (a : G ⧸ s.H) ↔ a⁻¹ * g * a ∈ s.H := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, mul_assoc]

private theorem placement (s : Stage R) : R.Placement s.sheet where
  nonempty := by
    intro i
    induction i using QuotientGroup.induction_on with
    | _ a => exact Set.smul_set_nonempty.mpr (s.nonempty.mono (T.subset_near _))
  convex := by
    intro i
    induction i using QuotientGroup.induction_on with
    | _ a => exact s.convex.near.smul R.iso a
  equiv := by
    intro g i
    induction i using QuotientGroup.induction_on with
    | _ a => exact mul_smul g a _
  free := by
    intro g i h hb
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective i
    have h' := hb.conj R.iso a⁻¹
    rw [inv_inv] at h'
    have := s.free (s.fix_iff.mp h) h'
    rw [mul_assoc, inv_mul_eq_one] at this
    exact mul_right_cancel (this.symm.trans (one_mul a).symm)
  thin := by
    intro A g hr i h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective i
    have hr' := R.conj hr a⁻¹
    rw [inv_inv] at hr'
    have ht := s.short hr' (fun e => h (s.fix_iff.mpr e))
    have hu := (ht.near (R.convex hr') s.convex).smul R.iso a
    rw [smul_inv_smul] at hu
    exact hu

private def next (s : Stage R) : Stage R where
  H := s.placement.group (↑(1 : G))
  W := T.hull (s.placement.covered (↑(1 : G)))
  nonempty := (s.placement.nonempty _).mono
    ((s.placement.subset_covered _).trans (T.subset_hull _))
  convex := T.convex_hull _
  invariant := by
    intro g hg
    apply Set.Subset.antisymm (R.iso.smul_hull g (s.placement.smul_covered hg))
    have h := R.iso.smul_hull g⁻¹ (s.placement.smul_covered
      ((s.placement.group (↑(1 : G))).inv_mem hg))
    simpa only [smul_inv_smul] using Set.smul_set_mono (a := g) h
  free := fun _ hg => s.placement.trivial_of_bounded hg
  short := fun _ _ hr hg => s.placement.thin_hull hr hg

private theorem le_next (s : Stage R) : s.H ≤ s.next.H := by
  intro g hg
  apply s.placement.mem_group
  rw [s.fix_iff]
  simpa

private theorem grow (s : Stage R) : T.near s.W ⊆ s.next.W := by
  rw [← s.base_sheet]
  exact (s.placement.subset_covered _).trans (T.subset_hull _)

private theorem add (s : Stage R) {g : G} {A : Set V} (h : R.rot A g) (ha : (A ∩ s.W).Nonempty) :
    g ∈ s.next.H := by
  apply s.placement.rot_mem h
  rw [s.base_sheet]
  exact ha.mono (Set.inter_subset_inter_right _ (T.subset_near _))

private def stages (R : Rotations T G δ) (x : V) : ℕ → Stage R
  | 0 => initial R x
  | n + 1 => (stages R x n).next

private theorem exhaust (R : Rotations T G δ) (x : V) (n : ℕ) (y : V)
    (h : T.dist x y ≤ n) : y ∈ (stages R x n).W := by
  induction n generalizing y with
  | zero => exact ((T.zero x y).mp (Nat.eq_zero_of_le_zero h)).symm
  | succ n ih =>
    apply (stages R x n).grow
    by_cases he : T.dist x y ≤ n
    · exact T.subset_near _ (ih y he)
    obtain ⟨z, hz, g⟩ := T.cut x y n (by omega)
    have := g.dist_eq
    exact ⟨z, ih z hz.le, by rw [T.symm]; omega⟩

end Stage

/-- The normal closure of all rotations. -/
def subgroup (R : Rotations T G δ) : Subgroup G :=
  Subgroup.normalClosure {g | ∃ A, R.rot A g}

instance (R : Rotations T G δ) : R.subgroup.Normal := by
  unfold subgroup
  infer_instance

theorem rot_mem_subgroup {A : Set V} {g : G} (h : R.rot A g) : g ∈ R.subgroup :=
  Subgroup.subset_normalClosure ⟨A, h⟩

/-- No nonidentity element of the normal closure of the rotations has a bounded
forward orbit in the tree. -/
theorem eq_one_of_bounded {g : G} (h : g ∈ R.subgroup) (hb : T.Bounded g) : g = 1 := by
  obtain ⟨x, b, hb⟩ := hb
  let H : ℕ → Subgroup G := fun n => (Stage.stages R x n).H
  have hm : Monotone H := monotone_nat_of_le_succ fun n => (Stage.stages R x n).le_next
  have hle : R.subgroup ≤ ⨆ n, H n := by
    apply (Subgroup.closure_le _).mpr
    intro t ht
    obtain ⟨r, ⟨A, hr⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp ht
    obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    have hr' := R.conj hr a
    obtain ⟨y, hy⟩ := R.nonempty hr'
    exact (le_iSup H (T.dist x y + 1)) ((Stage.stages R x (T.dist x y)).add hr'
      ⟨y, hy, Stage.exhaust R x _ y le_rfl⟩)
  obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed hm.directed_le).mp (hle h)
  exact (Stage.stages R x n).free hn ⟨x, b, hb⟩

end MathlibExt.GroupTheory.AmalgamSQ.Rotations

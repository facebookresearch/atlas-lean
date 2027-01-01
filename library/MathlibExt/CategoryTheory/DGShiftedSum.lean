/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.FiniteCellCofibrancy
public import MathlibExt.CategoryTheory.IntegerDGRestriction

/-!
# Finite sums of shifts in a DG category

A `ShiftedSum` presents an object of a DG category as the finite direct sum of shifts of a fixed
object, by closed homogeneous inclusions and projections. Such a presentation is preserved by DG
functors, passes between an ambient DG category and its full subcategories, and does not depend on
whether scalars are restricted to the integers. The untwisted finite cell on shifts of one object
is presented in this way by the corresponding representable module.
-/

@[expose] public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.IntegerDGRestriction
open MathlibExt.DGPerfectExtension

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.CategoryTheory.DGShiftedSum

universe u v
variable {k : Type u} [CommRing k] {C : Type v} [DGCategory k C]

/-- Closed maps of degrees `-s i` and `s i` presenting `W` as the direct sum of shifts of `D`. -/
structure ShiftedSum (k : Type u) [CommRing k] {C : Type v} [DGCategory k C]
    {ι : Type} [Fintype ι] (s : ι → ℤ) (D W : C) where
  /-- The inclusion of the `i`-th summand. -/
  inc : ∀ i, DGHom k (-s i) D W
  /-- The projection to the `i`-th summand. -/
  pr : ∀ i, DGHom k (s i) W D
  /-- The inclusions are closed. -/
  d_inc : ∀ i, dgDifferential k _ (inc i) = 0
  /-- The projections are closed. -/
  d_pr : ∀ i, dgDifferential k _ (pr i) = 0
  /-- Each inclusion followed by its own projection is the identity of `D`. -/
  inc_pr_self : ∀ i, dgComp k (inc i) (pr i) (neg_add_cancel _) = dgId k D
  /-- Each inclusion followed by the projection to a different summand is zero. -/
  inc_pr_of_ne : ∀ i j, i ≠ j → dgComp k (inc i) (pr j) rfl = 0
  /-- The projections followed by their inclusions sum to the identity of `W`. -/
  sum_pr_inc : ∑ i, dgComp k (pr i) (inc i) (add_neg_cancel _) = dgId k W

variable {ι : Type} [Fintype ι] {s : ι → ℤ} {D W : C}

namespace ShiftedSum

/-- The image under a DG functor of a presentation of `W` as a sum of shifts of `D`. -/
def map (t : ShiftedSum k s D W) {B' : Type*} [DGCategory k B']
    (G : EnrichedFunctor (Cochains k) C B') : ShiftedSum k s (G.obj D) (G.obj W) where
  inc i := G.dgMap _ (t.inc i)
  pr i := G.dgMap _ (t.pr i)
  d_inc i := G.dgDifferential_dgMap_eq_zero (t.d_inc i)
  d_pr i := G.dgDifferential_dgMap_eq_zero (t.d_pr i)
  inc_pr_self i := by rw [← G.dgMap_dgComp, t.inc_pr_self, G.dgMap_dgId]
  inc_pr_of_ne i j h := by rw [← G.dgMap_dgComp, t.inc_pr_of_ne i j h, map_zero]
  sum_pr_inc := by simp only [← G.dgMap_dgComp, ← map_sum, t.sum_pr_inc, G.dgMap_dgId]

/-- A presentation of underlying objects, regarded as one in the full subcategory. -/
def full {P : C → Prop} {A B : DGFullSubcategory P} (t : ShiftedSum k s A.obj B.obj) :
    ShiftedSum k s A B where
  inc := t.inc
  pr := t.pr
  d_inc i := by rw [DGFullSubcategory.dgDifferential_eq]; exact t.d_inc i
  d_pr i := by rw [DGFullSubcategory.dgDifferential_eq]; exact t.d_pr i
  inc_pr_self i := by
    rw [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact t.inc_pr_self i
  inc_pr_of_ne i j h := by rw [DGFullSubcategory.dgComp_eq]; exact t.inc_pr_of_ne i j h
  sum_pr_inc := by
    simp only [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact t.sum_pr_inc

/-- A presentation in a full subcategory, regarded as one of the underlying objects. -/
def ofFull {P : C → Prop} {A B : DGFullSubcategory P} (t : ShiftedSum k s A B) :
    ShiftedSum k s A.obj B.obj := by
  simpa only [DGFullSubcategory.inclusion_obj] using
    t.map (DGFullSubcategory.inclusion k (P := P))

/-- A presentation over the integers, regarded as one over `k` with the same homogeneous maps. -/
def ofIntegers {X Y : C} (t : ShiftedSum (C := IntegerDG k C) Integers.{u} s X Y) :
    ShiftedSum k s X Y where
  inc := t.inc
  pr := t.pr
  d_inc i := t.d_inc i
  d_pr i := t.d_pr i
  inc_pr_self i := by
    have e := t.inc_pr_self i
    rw [integer_composition, integer_identity] at e
    exact e
  inc_pr_of_ne i j h := by
    have e := t.inc_pr_of_ne i j h
    rw [integer_composition] at e
    exact e
  sum_pr_inc := by
    have e := t.sum_pr_inc
    simp only [integer_composition, integer_identity] at e
    exact e

-- Replacing the summand by an isomorphic object.
private def ofGrIso {A B : C} (t : ShiftedSum k s B W) (e : GrIso (k := k) A B 0 0) :
    ShiftedSum k s A W where
  inc i := dgComp k e.hom (t.inc i) (zero_add _)
  pr i := dgComp k (t.pr i) e.inv (add_zero _)
  d_inc i := by
    rw [dgDifferential_dgComp, e.closed_hom, t.d_inc, zero_dgComp, dgComp_zero, smul_zero, add_zero]
  d_pr i := by
    rw [dgDifferential_dgComp, e.closed_inv, t.d_pr, zero_dgComp, dgComp_zero, smul_zero, add_zero]
  inc_pr_self i := by
    rw [dgComp_assoc k _ _ _ (zero_add _) (neg_add_cancel _) (by omega : 0 + -s i + s i = 0),
      ← dgComp_assoc k _ _ _ (neg_add_cancel _) (add_zero _) (by omega : -s i + s i + 0 = 0),
      t.inc_pr_self, dgId_dgComp, e.hi]
  inc_pr_of_ne i j h := by
    rw [dgComp_assoc k _ _ _ (zero_add _) rfl (by omega : 0 + -s i + s j = -s i + s j),
      ← dgComp_assoc k _ _ _ rfl (add_zero _) (by omega : -s i + s j + 0 = -s i + s j),
      t.inc_pr_of_ne i j h, zero_dgComp, dgComp_zero]
  sum_pr_inc := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) t.sum_pr_inc
    rw [dgComp_assoc k _ _ _ (add_zero _) (zero_add _) (by omega : s i + 0 + -s i = 0),
      ← dgComp_assoc k _ _ _ (add_zero 0) (zero_add _) (by omega : 0 + 0 + -s i = -s i),
      e.ih, dgId_dgComp]

end ShiftedSum

open DGAdditiveClosure

/-- The formal direct sum of the shifts of `x` by `s i`. -/
abbrev shiftedCopies {B' : Type v} [DGCategory k B'] (x : B') (s : ι → ℤ) :
    DGAdditiveClosure (DGShiftClosure B') :=
  ⟨ι, fun i => (DGShiftClosure.shiftFunctor k (s i)).obj ((DGShiftClosure.ι k).obj x)⟩

/-- If `B'` has at most one object, `Q` is the formal sum of the shifts of `x` by those in `Q`. -/
lemma shiftedCopies_shift {B' : Type v} [DGCategory k B'] [Subsingleton B'] (x : B')
    (Q : DGAdditiveClosure (DGShiftClosure B')) :
    shiftedCopies (k := k) x (fun i => (Q.X i).shift) = Q := by
  change DGAdditiveClosure.mk Q.ι (fun i => (⟨x, 0 + (Q.X i).shift⟩ : DGShiftClosure B')) =
    DGAdditiveClosure.mk Q.ι Q.X
  congr 1
  funext i
  rw [zero_add, Subsingleton.elim x (Q.X i).obj]

private lemma nonempty_shiftedSum_shiftedCopies {B' : Type v} [DGCategory k B'] (x : B')
    (s : ι → ℤ) :
    Nonempty (ShiftedSum k s ((embedding k).obj ((DGShiftClosure.ι k).obj x))
      (shiftedCopies (k := k) x s)) := by
  let x' := (DGShiftClosure.ι k).obj x
  let Q := shiftedCopies (k := k) x s
  let a (i : ι) := (embedding k).dgMap _ (DGShiftClosure.toShift k x' (s i))
  let b (i : ι) := (embedding k).dgMap _ (DGShiftClosure.fromShift k x' (s i))
  have ab (i : ι) : dgComp k (a i) (b i) (neg_add_cancel _) = dgId k ((embedding k).obj x') := by
    unfold a b
    erw [← EnrichedFunctor.dgMap_dgComp, DGShiftClosure.dgComp_toShift_fromShift,
      EnrichedFunctor.dgMap_dgId]
  have ba (i : ι) : dgComp k (b i) (a i) (add_neg_cancel _) =
      dgId k ((embedding k).obj (Q.X i)) := by
    unfold a b
    erw [← EnrichedFunctor.dgMap_dgComp, DGShiftClosure.dgComp_fromShift_toShift,
      EnrichedFunctor.dgMap_dgId]
  refine ⟨⟨fun i => dgComp k (a i) (single k Q i) (add_zero _),
    fun i => dgComp k (proj k Q i) (b i) (zero_add _), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    erw [dgDifferential_dgComp, dgDifferential_single, dgComp_zero, smul_zero,
      show dgDifferential k _ (a i) = 0 from (embedding k).dgDifferential_dgMap_eq_zero
        (DGShiftClosure.dgDifferential_toShift k x' _), zero_dgComp, add_zero]
  · intro i
    erw [dgDifferential_dgComp, dgDifferential_proj, zero_dgComp,
      show dgDifferential k _ (b i) = 0 from (embedding k).dgDifferential_dgMap_eq_zero
        (DGShiftClosure.dgDifferential_fromShift k x' _), dgComp_zero, smul_zero, add_zero]
  · intro i
    erw [dgComp_assoc k (a i) _ _ (add_zero _) (zero_add _) (by omega : -s i + 0 + s i = 0),
      ← dgComp_assoc k _ _ (b i) (add_zero 0) (zero_add _) (by omega : 0 + 0 + s i = s i),
      dgComp_single_proj_self, dgId_dgComp, ab]
  · intro i j hij
    erw [dgComp_assoc k (a i) _ _ (add_zero _) (zero_add _)
      (by omega : -s i + 0 + s j = -s i + s j),
      ← dgComp_assoc k _ _ (b j) (add_zero 0) (zero_add _) (by omega : 0 + 0 + s j = s j),
      dgComp_single_proj_of_ne k Q hij, zero_dgComp, dgComp_zero]
  · refine Eq.trans ?_ (sum_dgComp_proj_single k Q)
    apply Finset.sum_congr rfl
    intro i _
    erw [dgComp_assoc k _ (b i) _ (zero_add _) (add_neg_cancel _) (by omega : 0 + s i + -s i = 0),
      ← dgComp_assoc k (b i) (a i) _ (add_neg_cancel _) (add_zero _)
      (by omega : s i + -s i + 0 = 0),
      ba, dgId_dgComp]

/-- The module of the untwisted cell on the shifts of `x` by `s i` is the sum of the same shifts of
the module represented by `x`. -/
lemma nonempty_shiftedSum_cellModule (D : DGCat k) (x : D) (s : ι → ℤ) :
    Nonempty (ShiftedSum k s (generator x).obj (cellModule (C := D)
      ⟨DGTwistedObject.ofObj k (shiftedCopies (k := k) x s),
        DGTwistedObject.isOneSided_ofObj _⟩)) := by
  obtain ⟨a⟩ := nonempty_shiftedSum_shiftedCopies (k := k) x s
  have t : ShiftedSum k s ((rawCellEmbedding D).obj x)
      (DGTwistedObject.ofObj k (shiftedCopies (k := k) x s)) := a.map (DGTwistedObject.embedding k)
  rw [cellModule_realization]
  exact ⟨(t.map (rawCell D)).ofGrIso (grOfIso (generatorIso x))⟩

end MathlibExt.CategoryTheory.DGShiftedSum

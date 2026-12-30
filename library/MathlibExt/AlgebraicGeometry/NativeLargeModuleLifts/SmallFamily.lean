/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
public import MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.PrimitiveLift
import Mathlib.RingTheory.Finiteness.Small

/-!
# A small family of coefficients in a large DG module

At each object and degree, take successive spans of the images of the preceding family
under the differentials, homogeneous actions and choices of prescribed primitives.
Only the arguments of these operations need to be small, not the ambient modules.
-/

noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels

namespace MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts

universe u v

section Closure

variable {k : Type u} [CommRing k] {I : Type u} {V : I → Type v}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {A : I → I → Type u} (op : ∀ i j, A i j → V i → V j)

private def step (S : ∀ i, Submodule k (V i)) (j : I) : Submodule k (V j) :=
  S j ⊔ Submodule.span k (⋃ i, ⋃ a : A i j, op i j a '' (S i : Set (V i)))

private theorem small_step (S : ∀ i, Submodule k (V i)) [∀ i, Small.{u} (S i)] (j : I) :
    Small.{u} (step op S j) :=
  Submodule.small_sup (smallQ := Submodule.small_span _)

private theorem exists_closed : ∃ U : ∀ i, Submodule k (V i), (∀ i, Small.{u} (U i)) ∧
    ∀ i j (a : A i j) (v : V i), v ∈ U i → op i j a v ∈ U j := by
  let s (n : ℕ) : ∀ i, Submodule k (V i) := (step (k := k) op)^[n] ⊥
  have succ (n : ℕ) : s (n + 1) = step op (s n) := Function.iterate_succ_apply' _ _ _
  have sm (n : ℕ) : ∀ i, Small.{u} (s n i) := by
    induction n with
    | zero => intro i; change Small.{u} (⊥ : Submodule k (V i)); infer_instance
    | succ n ih => rw [succ]; exact small_step op (s n)
  have mon (i : I) : Monotone (fun n ↦ s n i) :=
    monotone_nat_of_le_succ fun n ↦ by rw [succ]; exact le_sup_left
  refine ⟨fun i ↦ ⨆ n, s n i, fun i ↦ ?_, ?_⟩
  · have : ∀ n, Small.{u} (s n i) := fun n ↦ sm n i
    exact Submodule.small_iSup
  intro i j a v hv
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (mon i).directed_le).mp hv
  apply (Submodule.mem_iSup_of_directed _ (mon j).directed_le).mpr
  refine ⟨n + 1, ?_⟩
  rw [succ]
  exact (show _ ≤ step op (s n) j from le_sup_right) (Submodule.subset_span
    (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨a, v, hn, rfl⟩⟩))

end Closure

variable {k : Type u} [CommRing k] (C : CochainLiftModel k) {T : DGCat k} (M : RightModule k T)

/-- The object in the opposite of the coefficient lift associated to an original test. -/
public abbrev index (x : Tᵒᵖ) : (liftedDGCategory C T)ᵒᵖ := op (ULift.up x.unop)

/-- A graded piece of a large module, viewed as a module over the original ring. -/
public abbrev restricted (N : RightModule (LargeScalar k) (liftedDGCategory C T))
    (x : Tᵒᵖ) (i : ℤ) : ModuleCat.{u + 1} k :=
  (ModuleCat.restrictScalars (ULift.ringEquiv : LargeScalar k ≃+* k).symm.toRingHom).obj
    (Fiber N (index C x) i)

variable {N P : RightModule (LargeScalar k) (liftedDGCategory C T)} (p : N ⟶ P)
  (f : ∀ x, (largeCochainLift k).obj (M.toEnrichedFunctor.obj x) ⟶
    P.toEnrichedFunctor.obj (index C x))

/-- Small submodules stable under the differential and every homogeneous action, containing
primitives over the specified images of small vectors whenever the boundary equations hold. -/
public structure SmallFamily where
  /-- The submodule in each graded piece. -/
  piece : ∀ x i, Submodule k (restricted C N x i)
  /-- Each submodule has the size of a type in the original universe. -/
  small : ∀ x i, Small.{u} (piece x i)
  /-- The differential preserves membership. -/
  diff : ∀ {x i j} {v : restricted C N x i}, v ∈ piece x i →
    (N.toEnrichedFunctor.obj (index C x)).d i j v ∈ piece x j
  /-- Every original homogeneous arrow acts within the family. -/
  action : ∀ {x y : Tᵒᵖ} {i j n : ℤ} (a : DGHom k n x y) (e : i + n = j)
    {v : restricted C N x i}, v ∈ piece x i →
    act N (x := index C x) (y := index C y) (ULift.up a) e v ∈ piece y j
  /-- A cycle over the boundary of an image has a primitive over that image in the family. -/
  primitive : ∀ x i (b : Fiber M x i) (z : restricted C N x (i + 1)), z ∈ piece x (i + 1) →
    (N.toEnrichedFunctor.obj (index C x)).d (i + 1) (i + 2) z = 0 →
    (moduleComponent p (index C x)).f (i + 1) z =
      (P.toEnrichedFunctor.obj (index C x)).d i (i + 1) ((f x).f i (ULift.up b)) →
    ∃ w : restricted C N x i, w ∈ piece x i ∧
      (N.toEnrichedFunctor.obj (index C x)).d i (i + 1) w = z ∧
      (moduleComponent p (index C x)).f i w = (f x).f i (ULift.up b)

private inductive Op : Tᵒᵖ × ℤ → Tᵒᵖ × ℤ → Type u where
  | diff (x : Tᵒᵖ) (i j : ℤ) : Op (x, i) (x, j)
  | arrow {x y : Tᵒᵖ} {i j n : ℤ} (a : DGHom k n x y) (e : i + n = j) : Op (x, i) (y, j)
  | prim (x : Tᵒᵖ) (i : ℤ) (b : Fiber M x i) : Op (x, i + 1) (x, i)

variable (hp : IsModuleTrivialFibration p)

include hp in
private theorem primitive (x : Tᵒᵖ) (i : ℤ) (b : Fiber M x i) (z : restricted C N x (i + 1)) :
    ∃ w : restricted C N x i, (N.toEnrichedFunctor.obj (index C x)).d (i + 1) (i + 2) z = 0 →
      (moduleComponent p (index C x)).f (i + 1) z =
        (P.toEnrichedFunctor.obj (index C x)).d i (i + 1) ((f x).f i (ULift.up b)) →
      (N.toEnrichedFunctor.obj (index C x)).d i (i + 1) w = z ∧
        (moduleComponent p (index C x)).f i w = (f x).f i (ULift.up b) := by
  let q := moduleComponent p (index C x)
  have H := hp (index C x)
  let t := (f x).f i (ULift.up b)
  by_cases h : (N.toEnrichedFunctor.obj (index C x)).d (i + 1) (i + 2) z = 0 ∧
      q.f (i + 1) z = (P.toEnrichedFunctor.obj (index C x)).d i (i + 1) t
  · obtain ⟨w, hw⟩ := CochainComplex.exists_primitive_over q H.1 H.2 i z h.1 t h.2
    exact ⟨w, fun _ _ ↦ hw⟩
  · exact ⟨0, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩

private def ops : ∀ i j, Op M i j → restricted C N i.1 i.2 → restricted C N j.1 j.2
  | _, _, .diff x i j => (N.toEnrichedFunctor.obj (index C x)).d i j
  | _, _, .arrow (x := x) (y := y) a e =>
    act N (x := index C x) (y := index C y) (ULift.up a) e
  | _, _, .prim x i b => fun z ↦ (primitive C M p f hp x i b z).choose

include hp in
/-- Every large trivial fibration admits a small stable family of primitive lifts for the
specified maps out of the coefficient lifts of the original module values. -/
public theorem nonempty_smallFamily : Nonempty (SmallFamily C M p f) := by
  obtain ⟨U, hU, h⟩ := exists_closed (k := k) (I := Tᵒᵖ × ℤ)
    (V := fun i ↦ ↥(restricted C N i.1 i.2)) (ops C M p f hp)
  refine ⟨⟨fun x i ↦ U (x, i), fun x i ↦ hU (x, i),
    fun {x i j v} hv ↦ h _ _ (.diff x i j) v hv,
    fun {x y i j n} a e {v} hv ↦ h _ _ (.arrow a e) v hv, ?_⟩⟩
  intro x i b z hz hd he
  exact ⟨_, h _ _ (.prim x i b) z hz, (primitive C M p f hp x i b z).choose_spec hd he⟩

end MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts

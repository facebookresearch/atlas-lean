/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
import MathlibExt.AlgebraicGeometry.PerfectoidFieldPairs
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions

/-!
# A common affine target for families of perfectoid ring maps

A nonempty family of affine perfectoids over a common base admits a bounded product of its
rings, with the product of the plus rings as an open subring.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

open CategoryTheory Filter MathlibExt.RingTheory.CompleteHuberPairModels
open scoped Topology Pointwise

variable {p : ℕ} [Fact p.Prime] {P : Affine p} {I : Type} {B : I → Affine p}

namespace BoundedFamily

variable (s : ∀ i, B i ⟶ P)

private def t (i : I) : (B i).ringˣ := Units.map (s i).hom.toMonoidHom P.parameter

private lemma t_mem (i : I) : (t s i : (B i).ring) ∈ (B i).plus :=
  (s i).plus _ (P.toHuberPair.mem_plus_of_isTopologicallyNilpotent P.parameter_nilpotent)

private lemma t_nil (i : I) : IsTopologicallyNilpotent (t s i : (B i).ring) :=
  P.parameter_nilpotent.map (s i).continuous

private def Bound (x : ∀ i, (B i).ring) (n : ℕ) :=
  ∀ i, (t s i : (B i).ring) ^ n * x i ∈ (B i).plus

private lemma raise_bound {x : ∀ i, (B i).ring} {n m : ℕ} (h : Bound s x n) (hn : n ≤ m) :
    Bound s x m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro i
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact (B i).plus.mul_mem ((B i).plus.pow_mem (t_mem s i) d) (h i)

private def bounded : Subring (∀ i, (B i).ring) where
  carrier := {x | ∃ n, Bound s x n}
  zero_mem' := ⟨0, by intro i; simp⟩
  one_mem' := ⟨0, by intro i; simp⟩
  neg_mem' := by
    rintro x ⟨n, h⟩
    exact ⟨n, fun i ↦ by simpa using (B i).plus.neg_mem (h i)⟩
  add_mem' := by
    rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    refine ⟨max n m, fun i ↦ ?_⟩
    rw [Pi.add_apply, mul_add]
    exact (B i).plus.add_mem (raise_bound s hx (le_max_left _ _) i)
      (raise_bound s hy (le_max_right _ _) i)
  mul_mem' := by
    rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    refine ⟨n + m, fun i ↦ ?_⟩
    rw [Pi.mul_apply, pow_add, mul_mul_mul_comm]
    exact (B i).plus.mul_mem (hx i) (hy i)

private def R := ↥(bounded s)

private instance instCommRing : CommRing (R s) := inferInstanceAs (CommRing (bounded s))

private def ev (i : I) : R s →+* (B i).ring := (Pi.evalRingHom _ i).comp (bounded s).subtype

private lemma ext {x y : R s} (h : ∀ i, ev s i x = ev s i y) : x = y :=
  Subtype.ext (funext h)

private def unit : (R s)ˣ where
  val := (⟨fun i ↦ ↑(t s i), 0, fun i ↦ by simpa using t_mem s i⟩ : bounded s)
  inv := (⟨fun i ↦ ↑(t s i)⁻¹, 1, fun i ↦ by simp⟩ : bounded s)
  val_inv := ext s fun i ↦ (t s i).val_inv
  inv_val := ext s fun i ↦ (t s i).inv_val

private def coord (D : ∀ i, Subring (B i).ring) : Subring (R s) :=
  ⨅ i, (D i).comap (ev s i)

private lemma mem_coord {x : R s} {D : ∀ i, Subring (B i).ring} :
    x ∈ coord s D ↔ ∀ i, ev s i x ∈ D i := Subring.mem_iInf

private def plus := coord s (fun i ↦ (B i).plus)

private lemma unit_mem : (unit s : R s) ∈ plus s := (mem_coord s).mpr (t_mem s)

private lemma bound (x : R s) : ∃ n : ℕ, (unit s : R s) ^ n * x ∈ plus s := by
  obtain ⟨n, hn⟩ := (show ↥(bounded s) from x).property
  refine ⟨n, (mem_coord s).mpr fun i ↦ ?_⟩
  rw [map_mul, map_pow]
  exact hn i

private lemma plus_integral : IsIntegrallyClosedIn (plus s) (R s) := by
  apply Subring.isIntegrallyClosedIn_iff.mpr
  intro x hx
  apply (mem_coord s).mpr
  intro i
  exact map_mem_of_isIntegral (ev s i) (B i).plus_integral
    (fun _ ha ↦ (mem_coord s).mp ha i) hx

private lemma root (x : R s) : ∃ y : R s, y ^ p = x := by
  choose y h using fun i ↦ PerfectoidSiteComparison.exists_frobenius_root (B i) (ev s i x)
  have hy : y ∈ bounded s := by
    obtain ⟨n, hn⟩ := (show ↥(bounded s) from x).property
    refine ⟨n, fun i ↦ Subring.isIntegrallyClosedIn_iff.mp (B i).plus_integral
      (IsIntegral.of_pow (Fact.out : p.Prime).pos ?_)⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right n (Fact.out : p.Prime).pos)
    rw [mul_pow, h, ← pow_mul, hd, Nat.add_comm, pow_add, mul_assoc]
    exact isIntegral_algebraMap (x := (⟨_, (B i).plus.mul_mem ((B i).plus.pow_mem (t_mem s i) d)
      (hn i)⟩ : (B i).plus))
  exact ⟨(⟨y, hy⟩ : bounded s), ext s h⟩

private instance charP [Nonempty I] : CharP (R s) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      obtain ⟨i⟩ := ‹Nonempty I›
      exact (CharP.cast_eq_zero_iff (B i).ring p n).mp (by simpa using congrArg (ev s i) h)
    · intro h
      apply ext s
      intro i
      rw [map_natCast, map_zero]
      exact (CharP.cast_eq_zero_iff (B i).ring p n).mpr h

private instance perfectRing [Nonempty I] : PerfectRing (R s) p :=
  have := fun i ↦ (B i).isReduced
  have : IsReduced (R s) := isReduced_of_injective (bounded s).subtype Subtype.val_injective
  .ofSurjective _ _ (root s)

private lemma inv_unit_notMem [Nonempty I] : (↑(unit s)⁻¹ : R s) ∉ plus s := fun h ↦ by
  obtain ⟨i⟩ := ‹Nonempty I›
  have := CharP.nontrivial_of_char_ne_one (R := (B i).ring) (Fact.out : p.Prime).ne_one
  exact (B i).inv_notMem_plus (t_nil s i) ((mem_coord s).mp h i)

private def tate : TateSubring (R s) := ⟨plus s, unit s, unit_mem s, bound s, plus_integral s⟩

private def affine [Nonempty I] : Affine p := (tate s).perfectoid (inv_unit_notMem s) p

private lemma exists_projection [Nonempty I] (i : I) :
    ∃ j : B i ⟶ affine s, ∀ x, j.hom ((tate s).toCompletion x) = ev s i x := by
  obtain ⟨g, hg, -⟩ := (tate s).existsUnique_ringMap (B i).toHuberPair (ev s i)
    (fun _ h ↦ (mem_coord s).mp h i) (t_nil s i)
  exact ⟨g, DFunLike.congr_fun hg⟩

private def projection [Nonempty I] (i : I) : B i ⟶ affine s := (exists_projection s i).choose

private lemma projection_apply [Nonempty I] (i : I) (x : R s) :
    (projection s i).hom ((tate s).toCompletion x) = ev s i x :=
  (exists_projection s i).choose_spec x

private lemma mem_plus_iff [Nonempty I] (x : (tate s).completion.ring) :
    x ∈ (tate s).completion.plus ↔ ∀ i, (projection s i).hom x ∈ (B i).plus := by
  refine ⟨fun h i ↦ (projection s i).plus x h, fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := (tate s).denseRange_toCompletion.exists_mem_open
    ((tate s).completion.plus_open.preimage
      (continuous_const.sub continuous_id : Continuous fun z ↦ x - z))
    ⟨x, by change x - x ∈ (tate s).completion.plus; rw [sub_self]; exact zero_mem _⟩
  change x - (tate s).toCompletion r ∈ (tate s).completion.plus at hr
  have hr' : r ∈ plus s := (mem_coord s).mpr fun i ↦ by
    have e : (projection s i).hom x - (projection s i).hom (x - (tate s).toCompletion r) =
        ev s i r := by
      rw [← projection_apply s i r]
      exact (map_sub _ _ _).symm.trans (congrArg _ (sub_sub_cancel x _))
    exact e ▸ (B i).plus.sub_mem (h i) ((projection s i).plus _ hr)
  have := (tate s).completion.plus.add_mem hr ((tate s).toCompletion_mem_plus.2 hr')
  rwa [sub_add_cancel] at this

private lemma projection_ext [Nonempty I] {x y : (affine s).ring}
    (h : ∀ i, (projection s i).hom x = (projection s i).hom y) : x = y := by
  rw [← sub_eq_zero]
  refine (affine s).eq_zero_of_forall_pow (affine s).parameter_nilpotent fun n ↦
    (mem_plus_iff s _).2 fun i ↦ ?_
  rw [map_mul, map_sub, h i, sub_self, mul_zero]
  exact (B i).plus.zero_mem

variable {A : Affine p} (f : A ⟶ P) (a : ∀ i, B i ⟶ A)

private def u := Units.map f.hom.toMonoidHom P.parameter

private lemma map_u (h : ∀ i, a i ≫ f = s i) (i : I) :
    Units.map (a i).hom.toMonoidHom (u f) = t s i := by
  unfold t
  rw [← h i]
  rfl

private def inducedRingHom (h : ∀ i, a i ≫ f = s i) : A.ring →+* R s := by
  refine (RingHom.pi (fun i ↦ (a i).hom)).codRestrict (bounded s) ?_
  intro x
  have hu : IsTopologicallyNilpotent (u f : A.ring) := P.parameter_nilpotent.map f.continuous
  obtain ⟨n, hn⟩ := (A.toHuberPair.eventually_pow_mul_mem hu x).exists
  refine ⟨n, fun i ↦ ?_⟩
  have he := (a i).plus ((u f : A.ring) ^ n * x) hn
  rw [map_mul, map_pow] at he
  rw [← map_u s f a h i]
  exact he

private def induced [Nonempty I] (h : ∀ i, a i ≫ f = s i) : affine s ⟶ A := by
  have hp : ∀ x ∈ A.plus, (tate s).toCompletion (inducedRingHom s f a h x) ∈ (affine s).plus :=
    fun x hx ↦ (tate s).toCompletion_mem_plus.2 ((mem_coord s).mpr fun i ↦ (a i).plus x hx)
  refine ⟨(tate s).toCompletion.comp (inducedRingHom s f a h),
    HuberPair.continuous_of_map_plus (P := A.toHuberPair) (Q := (affine s).toHuberPair) _ hp (u f)
      ?_, hp⟩
  change IsTopologicallyNilpotent ((tate s).toCompletion (inducedRingHom s f a h (u f)))
  rw [show inducedRingHom s f a h (u f) = unit s from
    ext s fun i ↦ congrArg Units.val (map_u s f a h i)]
  exact (tate s).parameter_completion ▸ (tate s).completion.parameter_nilpotent

end BoundedFamily

open BoundedFamily in
-- Given two maps `f : A ⟶ P` and `g : C ⟶ P` and a nonempty family of affine perfectoids with maps
-- to `A` and `C` that agree over `P`, there is an affine perfectoid with maps to `A` and `C` that
-- agree over `P`, through which both families factor.
/-- A nonempty family of cones over `f` and `g` factors through a single affine perfectoid cone. -/
public theorem affine_cone_of_family {A C : Affine p} (f : A ⟶ P) (g : C ⟶ P) [Nonempty I]
    (a : ∀ i, B i ⟶ A) (b : ∀ i, B i ⟶ C) (h : ∀ i, a i ≫ f = b i ≫ g) :
    ∃ (T : Affine p) (l : T ⟶ A) (r : T ⟶ C) (j : ∀ i, B i ⟶ T),
      l ≫ f = r ≫ g ∧ (∀ i, j i ≫ l = a i) ∧ ∀ i, j i ≫ r = b i := by
  let s := fun i ↦ b i ≫ g
  refine ⟨affine s, induced s f a h, induced s g b (fun _ ↦ rfl), projection s, ?_,
    fun i ↦ RingMap.ext _ _ (RingHom.ext fun x ↦
      projection_apply s i (inducedRingHom s f a h x)),
    fun i ↦ RingMap.ext _ _ (RingHom.ext fun x ↦
      projection_apply s i (inducedRingHom s g b (fun _ ↦ rfl) x))⟩
  exact RingMap.ext _ _ (RingHom.ext fun x ↦ congrArg (tate s).toCompletion
    (BoundedFamily.ext s fun i ↦ congrArg (fun k : B i ⟶ P ↦ k.hom x) (h i)))

open BoundedFamily in
-- The bounded product of a nonempty family of affine perfectoids over `P`, with its projections:
-- elements are determined by their components, the plus ring is computed componentwise, and every
-- uniformly bounded family of elements occurs.
/-- A nonempty family of affine perfectoids over `P` has a bounded product over `P`. -/
public theorem exists_boundedProduct [Nonempty I] (s : ∀ i, B i ⟶ P) :
    ∃ (Q : Affine p) (j : ∀ i, B i ⟶ Q) (f : Q ⟶ P), (∀ i, j i ≫ f = s i) ∧
      (∀ a b : Q.ring, (∀ i, (j i).hom a = (j i).hom b) → a = b) ∧
      (∀ a : Q.ring, a ∈ Q.plus ↔ ∀ i, (j i).hom a ∈ (B i).plus) ∧
      ∀ a : ∀ i, (B i).ring, (∃ n : ℕ, ∀ i, (j i).hom Q.parameter ^ n * a i ∈ (B i).plus) →
        ∃ b : Q.ring, ∀ i, (j i).hom b = a i := by
  refine ⟨affine s, projection s, induced s (𝟙 P) s (fun _ ↦ Category.comp_id _),
    fun i ↦ RingMap.ext _ _ (RingHom.ext fun _ ↦ projection_apply s i _),
    fun _ _ ↦ projection_ext s, mem_plus_iff s, fun a ⟨n, h⟩ ↦ ?_⟩
  have ht (i : I) : (projection s i).hom (affine s).parameter = t s i :=
    (congrArg _ (tate s).parameter_completion).trans (projection_apply s i _)
  exact ⟨(tate s).toCompletion (⟨a, n, fun i ↦ ht i ▸ h i⟩ : bounded s), fun i ↦
    projection_apply s i _⟩

end MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

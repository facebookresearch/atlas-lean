/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.CWComplex.RelativeDiskFamilies
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Homotopy.Contractible
import MathlibExt.Topology.Convenient.QuotientProduct
import MathlibExt.Topology.Homotopy.BasepointChange
import MathlibExt.Topology.Homotopy.CubeBoundarySphere
import MathlibExt.Topology.Homotopy.DiskCylinderRetraction
import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Tactic

/-! # The connectivity range for parameterized extensions

The private descent of a nullhomotopy through the boundary quotient of a cube specializes
the injectivity argument in ATLAS #30756, `Topology/Homotopy/BasedSphereMaps.lean`.
-/
noncomputable section
universe u
open Set Metric Function Topology TopCat CategoryTheory Limits ContinuousMap
open scoped Topology.Homotopy unitInterval

namespace DiskFamily

local notation "Eucl " n:arg => EuclideanSpace ℝ (Fin n)

private lemma sphere_null {Y : TopCat.{u}} (k : ℕ) [NeZero k]
    (f : C(Metric.sphere (0 : Eucl (k + 1)) 1, Y)) (triv : ∀ y : Y, Subsingleton (π_ k Y y)) :
    f.Nullhomotopic := by
  let a := AlgebraicTopology.northPt k
  obtain ⟨q, hq, hb, hk⟩ := Cube.exists_boundaryQuotientMap_sphere a
  let p : GenLoop (Fin k) Y (f a) := ⟨f.comp q, fun u hu ↦ congrArg f ((hb u).mpr hu)⟩
  have e : (⟦p⟧ : HomotopyGroup (Fin k) Y (f a)) = ⟦GenLoop.const⟧ := (triv (f a)).elim _ _
  obtain ⟨H⟩ := Quotient.exact e
  -- Relativity on the collapsed faces is what lets the entire homotopy descend.
  let Q := (ContinuousMap.id I).prodMap q
  have hQ : IsQuotientMap Q := hq.prodMap_right
  let F := H.toHomotopy.toContinuousMap
  have ker : FactorsThrough F Q := by
    rintro ⟨t, v⟩ ⟨t', v'⟩ eh; obtain ⟨rfl, hv⟩ := Prod.mk.inj eh
    rcases (hk v v').mp hv with rfl | ⟨ha, hb'⟩
    · rfl
    · exact (H.eq_fst t ha).trans ((congrArg f hv).trans (H.eq_fst t hb').symm)
  let K := hQ.lift F ker
  have rd (t : I) (v) : K (t, q v) = H (t, v) := DFunLike.congr_fun (hQ.lift_comp F ker) (t, v)
  refine ⟨f a, ⟨{toContinuousMap := K, map_zero_left := ?_, map_one_left := ?_}⟩⟩
  · intro x; obtain ⟨v, rfl⟩ := hq.surjective x; exact (rd 0 v).trans (H.apply_zero v)
  · intro x; obtain ⟨v, rfl⟩ := hq.surjective x; exact (rd 1 v).trans (H.apply_one v)

private def upRim (k : ℕ) : C(Metric.sphere (0 : Eucl k) 1, diskBoundary.{u} k) :=
  ⟨ULift.up, continuous_uliftUp⟩

private lemma fill_null {Y : TopCat.{u}} {k : ℕ} (f : C(diskBoundary.{u} k, Y))
    (hn : (f.comp (upRim k)).Nullhomotopic) :
    ∃ d : C(disk.{u} k, Y), ∀ x, d (diskBoundaryInclusion.{u} k x) = f x := by
  obtain ⟨y, ⟨H⟩⟩ := hn
  let D := closedBall (0 : Eucl k) 1
  let B : Set D := {z | ‖z.val‖ = 1}
  let rim : C(B, Metric.sphere (0 : Eucl k) 1) :=
    ⟨fun z ↦ ⟨z.val.val, mem_sphere_zero_iff_norm.mpr z.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let h := H.symm.toContinuousMap.comp ((ContinuousMap.id I).prodMap rim)
  obtain ⟨G, _, ag⟩ := Metric.UnitBallCylinder.sphere_hasHomotopyExtensionProperty (Eucl k) Y
    (ContinuousMap.const D y) h (fun a ↦ H.symm.apply_zero (rim a))
  let out : C(disk.{u} k, Y) :=
    G.comp ⟨fun x ↦ (1, x.down), continuous_const.prodMk continuous_uliftDown⟩
  refine ⟨out, fun x ↦ ?_⟩
  let z : B := ⟨(diskBoundaryInclusion.{u} k x).down, mem_sphere_zero_iff_norm.mp x.down.2⟩
  exact (ag 1 z).trans (H.symm.apply_one _)

private lemma fill_of_pi {Y : TopCat.{u}} [PathConnectedSpace Y] (n : ℕ)
    (πzero : ∀ k, 0 < k → k ≤ n → ∀ y : Y, Subsingleton (π_ k Y y))
    (k : ℕ) (hk : k ≤ n + 1) (f : C(diskBoundary.{u} k, Y)) :
    ∃ d : C(disk.{u} k, Y), ∀ x, d (diskBoundaryInclusion.{u} k x) = f x := by
  cases k with
  | zero => obtain ⟨y⟩ := (inferInstance : Nonempty Y)
            exact ⟨.const _ y, fun x ↦ isEmptyElim (show Metric.sphere (0 : Eucl 0) 1 from x.down)⟩
  | succ k =>
    let ff := f.comp (upRim (k + 1))
    apply fill_null
    cases k with
    | zero =>
      obtain ⟨y⟩ := (inferInstance : Nonempty Y)
      let : DiscreteTopology (Metric.sphere (0 : Eucl 1) 1) :=
        AlgebraicTopology.metricSphereZeroHomeoBool.symm.discreteTopology
      let path (x : Metric.sphere (0 : Eucl 1) 1) := PathConnectedSpace.somePath (ff x) y
      exact ⟨y, ⟨{toFun := fun p ↦ path p.2 p.1,
                  continuous_toFun :=
                    continuous_prod_of_discrete_right.mpr (fun x ↦ (path x).continuous),
                  map_zero_left :=
                    fun x ↦ (path x).source, map_one_left := fun x ↦ (path x).target}⟩⟩
    | succ k => exact sphere_null (k + 1) ff (πzero (k + 1) (by omega) (by omega))

private theorem transport_vanishing {Y : TopCat.{u}} [PathConnectedSpace Y] (n : ℕ) (y₀ : Y)
    (triv : ∀ k, 0 < k → k ≤ n → Subsingleton (π_ k Y y₀))
    (k : ℕ) (hk : 0 < k) (hn : k ≤ n) (y : Y) : Subsingleton (π_ k Y y) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let e := HomotopyGroup.changeBasepointMulEquiv j (PathConnectedSpace.somePath y y₀)
  exact e.toEquiv.subsingleton_congr.mp (triv _ hk hn)

/-- **The dimension range for extending a disk family over a CW pair.**
Let a relative CW complex have no relative cells above dimension $d$, and let the target be
path-connected with all homotopy groups through positive degree $n$ trivial at one basepoint.
Whenever $r+d\le n+1$, any agreed data on the whole parameter boundary and on the marked
subspace extend to an $r$-disk family over the complex, exactly on both restrictions.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition (not read; unverified),
§4.1, p. 346 (disk fillings) and Lemma 4.7, p. 348 (cellwise extension). -/
public theorem range_extend {A X Y : TopCat.{u}} {inc : A ⟶ X} (c : RelativeCWComplex inc)
    (d n r : ℕ) (dim : ∀ γ : c.Cells, γ.j ≤ d) [PathConnectedSpace Y]
    (y₀ : Y) (πzero : ∀ k, 0 < k → k ≤ n → Subsingleton (π_ k Y y₀)) (bound : r + d ≤ n + 1)
    (l : C(diskBoundary.{u} r × X, Y)) (s : C(disk.{u} r × A, Y))
    (agree : ∀ t a, l (t, inc a) = s (diskBoundaryInclusion.{u} r t, a)) :
    ∃ G : C(disk.{u} r × X, Y), (∀ t x, G (diskBoundaryInclusion.{u} r t, x) = l (t, x)) ∧
      ∀ t a, G (t, inc a) = s (t, a) :=
  extend c r l s agree (fun γ ↦ fill_of_pi n (transport_vanishing n y₀ πzero)
    (r + γ.j) (by have := dim γ; omega))
/-- **Homotopy of two CW extensions relative to the prescribed subspace.**
Suppose a relative CW complex has cells only in dimensions at most $n$, and the target is
path-connected with trivial positive homotopy groups through $n$. Two maps which agree
on the marked subspace are homotopic by a homotopy that keeps
their common value at every point of the marked subspace stationary.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition (not read; unverified),
§4.1, p. 346 and Lemma 4.7, p. 348. The relative homotopy statement is derived here. -/
public theorem homotopy_rel {A X Y : TopCat.{u}} {inc : A ⟶ X} (c : RelativeCWComplex inc)
    (n : ℕ) (dim : ∀ γ : c.Cells, γ.j ≤ n) [PathConnectedSpace Y]
    (y₀ : Y) (πzero : ∀ k, 0 < k → k ≤ n → Subsingleton (π_ k Y y₀))
    (f g : C(X, Y)) (agree : ∀ a, f (inc a) = g (inc a)) : f.HomotopicRel g (range inc) := by
  let no : diskBoundary.{u} 1 := ULift.up (AlgebraicTopology.northPt 0)
  let so : diskBoundary.{u} 1 := ULift.up (AlgebraicTopology.southPt 0)
  let l : C(diskBoundary.{u} 1 × X, Y) :=
    ⟨fun p ↦ if AlgebraicTopology.sphereZeroHomeoBool p.1 then g p.2 else f p.2, by
    let : DiscreteTopology (diskBoundary.{u} 1) :=
      inferInstanceAs (DiscreteTopology (TopCat.sphere.{u} 0))
    apply continuous_prod_of_discrete_left.mpr; intro x
    cases e : AlgebraicTopology.sphereZeroHomeoBool x <;> simp only
      [e, Bool.false_eq_true, ite_false,
      ite_true] <;> first | exact f.continuous | exact g.continuous⟩
  let s : C(disk.{u} 1 × A, Y) := (f.comp inc.hom).comp .snd
  have corner (v a) : l (v, inc a) = s (diskBoundaryInclusion.{u} 1 v, a) := by
    change (if _ then _ else _) = f (inc a); split <;> first | rfl | exact (agree a).symm
  obtain ⟨G, Gl, Gs⟩ := range_extend c n n 1 dim y₀ πzero (by omega) l s corner
  let D := closedBall (0 : Eucl 1) 1
  have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (Metric.isPathConnected_closedBall zero_le_one)
  have : PathConnectedSpace (disk.{u} 1) := Homeomorph.ulift.{u}.symm.surjective.pathConnectedSpace
    (Homeomorph.ulift (X := D)).symm.continuous
  let p :=
    PathConnectedSpace.somePath (diskBoundaryInclusion.{u} 1 so) (diskBoundaryInclusion.{u} 1 no)
  let H := G.comp (p.toContinuousMap.prodMap (ContinuousMap.id X))
  have left (x) : H (0, x) = f x := by
    change G (p 0, x) = _; rw [p.source, Gl]; simp [l, so]
  have right (x) : H (1, x) = g x := by
    change G (p 1, x) = _; rw [p.target, Gl]; simp [l, no]
  exact ⟨{toContinuousMap := H, map_zero_left := left, map_one_left := right,
          prop' := by rintro t _ ⟨a, rfl⟩; exact Gs (p t) a}⟩

/-- **An $n$-connected CW complex of dimension at most $n$ is contractible.**
Let a path-connected CW complex have no cells of dimension greater than $n$.
If its positive homotopy groups through $n$ are trivial at a chosen basepoint, it is contractible.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition (not read; unverified),
§4.1, Exercise 12, p. 359. -/
public theorem contractible {X : TopCat.{u}} (c : TopCat.CWComplex X) (n : ℕ)
    (dim : ∀ γ : c.Cells, γ.j ≤ n) [PathConnectedSpace X]
    (x : X) (πzero : ∀ k, 0 < k → k ≤ n → Subsingleton (π_ k X x)) : ContractibleSpace X := by
  refine (contractible_iff_id_nullhomotopic X).mpr ⟨x, ?_⟩
  exact (homotopy_rel c n dim x πzero (.id X) (.const X x)
    (fun a ↦ (TopCat.initialIsoPEmpty.hom a).elim)).homotopic

end DiskFamily
end

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Cocycles
public import Mathlib.RingTheory.TensorProduct.Finite
import MathlibExt.Topology.Algebra.ProjectiveLinearHomotopy
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite

/-!
# Interpolation of crossed-map defects

For two real representations on the same finite-dimensional space, interpolate their actions
on a finite free basis. For a finite family of words, lift its attainable tuples at the first
endpoint linearly to crossed maps. Keep their generator values fixed. On a finite connected
set containing the identity and the words, test the edge equations and evaluate at the identity
and the words. This gives a linear pencil injective at the first endpoint.
By `Complex.LinearPencil.finite_bad`, only finitely many parameters can increase the defect.
Apply the same argument from the other endpoint after tensoring with a fixed finite-dimensional
real representation to obtain both defect bounds at a single parameter.
-/

namespace FreeGroup.FixedInertia

variable {G : Type} [Group G] {I J U V : Type}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

-- Include paths to the identity, so equations along the edges determine all vertex values.
private theorem connected_trace [Finite I] (a : FreeGroupBasis J G) (w : I → G) :
    ∃ S : Finset G, 1 ∈ S ∧ (∀ i, w i ∈ S) ∧
      ∀ P : G → Prop, P 1 → (∀ g ∈ S, ∀ j, a j * g ∈ S → (P g ↔ P (a j * g))) →
        ∀ g ∈ S, P g := by
  classical
  let := Fintype.ofFinite I
  have path (g : G) : ∃ S : Finset G, g ∈ S ∧
      ∀ P : G → Prop, P 1 → (∀ x ∈ S, ∀ j, a j * x ∈ S → (P x ↔ P (a j * x))) →
        ∀ x ∈ S, P x := by
    have hg : g ∈ Subgroup.closure (Set.range a) := by
      rw [← FreeGroup.range_lift_eq_closure]
      exact ⟨a.repr g, (FreeGroup.lift_unique a.repr.symm.toMonoidHom (fun _ => rfl)).symm.trans
        (a.repr.symm_apply_apply g)⟩
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨{1}, by simp, fun P h _ => by simpa⟩
    | mul_left x hx y _ ih =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨S, hy, hs⟩ := ih
      refine ⟨insert (a j * y) S, by simp, fun P h1 h => ?_⟩
      have hp := hs P h1 fun z hz k hk => h z (Finset.mem_insert_of_mem hz) k
        (Finset.mem_insert_of_mem hk)
      exact (Finset.forall_mem_insert _ _ _).mpr
        ⟨(h y (Finset.mem_insert_of_mem hy) j (by simp)).mp (hp y hy), hp⟩
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨S, hy, hs⟩ := ih
      refine ⟨insert ((a j)⁻¹ * y) S, by simp, fun P h1 h => ?_⟩
      have hp := hs P h1 fun z hz k hk => h z (Finset.mem_insert_of_mem hz) k
        (Finset.mem_insert_of_mem hk)
      refine (Finset.forall_mem_insert _ _ _).mpr ⟨?_, hp⟩
      have ht : a j * ((a j)⁻¹ * y) ∈ insert ((a j)⁻¹ * y) S := by simp [hy]
      exact (h _ (Finset.mem_insert_self _ _) j ht).mpr (by simpa using hp y hy)
  choose S hS hP using fun i => path (w i)
  refine ⟨insert 1 (Finset.univ.biUnion S), by simp, fun i => ?_, fun P h1 h => ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hS i⟩)
  refine (Finset.forall_mem_insert _ _ _).mpr ⟨h1, fun g hg => ?_⟩
  obtain ⟨i, hi, hg⟩ := Finset.mem_biUnion.mp hg
  have sub : S i ⊆ insert 1 (Finset.univ.biUnion S) :=
    (Finset.subset_biUnion_of_mem S hi).trans (Finset.subset_insert _ _)
  exact hP i P h1 (fun x hx j hj => h x (sub hx) j (sub hj)) g hg

-- Choose crossed maps linearly in a parameter by first choosing them on a basis.
private theorem linear_crossed (ρ : Representation ℝ G V) (w : I → G) (z : I → U →ₗ[ℝ] V)
    (h : ∀ u, (fun i => z i u) ∈ values ρ w) :
    ∃ d : G → U →ₗ[ℝ] V, (∀ u x y, d (x * y) u = d x u + ρ x (d y u)) ∧
      ∀ u i, d (w i) u = z i u := by
  let b := Module.Free.chooseBasis ℝ U
  choose c hc he using fun i => h (b i)
  let d (x : G) := b.constr ℝ (fun i => c i x)
  refine ⟨d, fun u x y => ?_, fun u i => ?_⟩
  · have eq : d (x * y) = d x + (ρ x).comp (d y) := by
      apply b.ext
      intro i
      simp [d, hc]
    rw [eq]
    rfl
  · have eq : d (w i) = z i := b.ext fun j => by simp [d, he]
    rw [eq]

-- Record the unknown values at every vertex. Then even an edge traversed backwards
-- uses the generator matrix itself, so the equations depend affinely on t.
private theorem defect_pencil [Finite I] [FiniteDimensional ℝ V] (a : FreeGroupBasis J G)
    (w : I → G) (ρ σ : Representation ℝ G V) :
    ∀ᶠ t : ℝ in Filter.cofinite, ∀ η : Representation ℝ G V,
      (∀ j, η (a j) = AffineMap.lineMap (ρ (a j)) (σ (a j)) t) →
        defect η w ≤ defect ρ w := by
  classical
  obtain ⟨S, h1, hw, hs⟩ := connected_trace a w
  let U := values ρ w
  obtain ⟨d, hd, hdw⟩ := linear_crossed ρ w
    (fun i => (LinearMap.proj i).comp U.subtype) (fun u => u.property)
  let E := {e : ↥S × J × ↥S // e.2.2.val = a e.2.1 * e.1.val}
  let ev (g : S) : (U × (S → V)) →ₗ[ℝ] V := (LinearMap.proj g).comp (LinearMap.snd ℝ _ _)
  -- For a tuple u of values at ρ, keep the generator values of d(·) u fixed.
  -- Test the value at 1, the tuple on w, and the error in each edge equation.
  let test (π : Representation ℝ G V) :=
    (ev ⟨1, h1⟩).prod ((LinearMap.pi fun i => ev ⟨w i, hw i⟩).prod (LinearMap.pi fun e : E =>
      ev e.val.2.2 - ((d (a e.val.2.1)).comp (LinearMap.fst ℝ _ _) +
        (π (a e.val.2.1)).comp (ev e.val.1))))
  have inj : Function.Injective (test ρ) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u, c⟩ h
    have h0 : c ⟨1, h1⟩ = 0 := congrArg Prod.fst h
    have hi (i : I) : c ⟨w i, hw i⟩ = 0 := congrArg (fun p => p.2.1 i) h
    have hedge (g : S) (j : J) (hj : a j * g.val ∈ S) :
        c ⟨a j * g.val, hj⟩ = d (a j) u + ρ (a j) (c g) := by
      apply sub_eq_zero.mp
      exact congrArg (fun p => p.2.2 (⟨(g, j, ⟨a j * g.val, hj⟩), rfl⟩ : E)) h
    have agree (g : G) (hg : g ∈ S) : c ⟨g, hg⟩ = d g u := by
      refine hs (fun x => ∀ hx : x ∈ S, c ⟨x, hx⟩ = d x u) ?_ ?_ g hg hg
      · intro _
        rw [h0, eq_comm]
        simpa using hd u 1 1
      · intro x hx j hj
        simp only [hedge ⟨x, hx⟩ j hj, hd, add_right_inj,
          (ρ.apply_bijective (a j)).injective.eq_iff]
        exact ⟨fun h _ => h hx, fun h _ => h hj⟩
    have hu : u = 0 := by
      apply Subtype.ext
      funext i
      exact (hdw u i).symm.trans ((agree _ (hw i)).symm.trans (hi i))
    refine Prod.ext hu ?_
    funext g
    exact (agree g g.property).trans (by simp [hu])
  have hf : ∀ᶠ t : ℝ in Filter.cofinite,
      Function.Injective (AffineMap.lineMap (test ρ) (test σ) t) :=
    Filter.eventually_cofinite.mpr (Complex.LinearPencil.finite_bad _ _ inj)
  refine hf.mono fun t ht η hη => ?_
  -- Extend the same generator values at η. Injectivity of the interpolated test
  -- makes the resulting linear map on tuples injective.
  obtain ⟨c, hc, hca⟩ := linear_crossed η a (fun j => d (a j))
    (fun u => exists_crossed a η (fun j => d (a j) u))
  let F : U →ₗ[ℝ] values η w := (LinearMap.pi (fun i => c (w i))).codRestrict _ fun u =>
    ⟨fun g => c g u, hc u, fun _ => rfl⟩
  apply Nat.sub_le_sub_left
  suffices Function.Injective F from LinearMap.finrank_le_finrank_of_injective this
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have h0 : c 1 u = 0 := by simpa using hc u 1 1
  have hi (i : I) : c (w i) u = 0 := congrFun (congrArg Subtype.val hu) i
  let x : U × (S → V) := (u, fun g => c g.val u)
  suffices AffineMap.lineMap (test ρ) (test σ) t x = 0 from
    congrArg Prod.fst (ht (this.trans (map_zero _).symm))
  rw [AffineMap.lineMap_apply_module', LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun e => ?_))
  · change t • (c 1 u - c 1 u) + c 1 u = 0
    simp [h0]
  · change t • (c (w i) u - c (w i) u) + c (w i) u = 0
    simp [hi]
  · let j := e.val.2.1
    let g := e.val.1.val
    let r (π : Representation ℝ G V) := c e.val.2.2.val u - (d (a j) u + π (a j) (c g u))
    change t • (r σ - r ρ) + r ρ = 0
    have he : c e.val.2.2.val u = d (a j) u + η (a j) (c g u) := by
      rw [e.property, hc, hca]
    dsimp only [r]
    rw [sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, he, hη,
      AffineMap.lineMap_apply_module', LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, add_sub_add_left_eq_sub, add_sub_cancel_right, ← smul_add]
    simp

/-- For a finite family in a group on a finite free basis and real representations
`ρ`, `σ` on the same finite-dimensional space, some representation there has defect
at most that of `ρ` on the family, and defect at most that of `σ` after tensoring
both with a given finite-dimensional real representation `τ`. -/
public theorem interpolate_defect {J I V W : Type} [Finite J] [Finite I]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (a : FreeGroupBasis J G) (w : I → G) (ρ σ : Representation ℝ G V)
    (τ : Representation ℝ G W) :
    ∃ η : Representation ℝ G V,
      defect η w ≤ defect ρ w ∧ defect (η.tprod τ) w ≤ defect (σ.tprod τ) w := by
  have good : ∀ᶠ t : ℝ in Filter.cofinite, ∀ j,
      Function.Injective (AffineMap.lineMap (ρ (a j)) (σ (a j)) t) :=
    Filter.eventually_all.mpr fun j => Filter.eventually_cofinite.mpr
      (Complex.LinearPencil.finite_bad _ _ (ρ.apply_bijective (a j)).injective)
  have rev : Function.Injective (fun t : ℝ => 1 - t) := sub_right_injective
  have twist := rev.tendsto_cofinite.eventually (defect_pencil a w (σ.tprod τ) (ρ.tprod τ))
  obtain ⟨t, ht, plain, tensor⟩ := (good.and ((defect_pencil a w ρ σ).and twist)).exists
  have hu (j : J) : IsUnit (AffineMap.lineMap (ρ (a j)) (σ (a j)) t) :=
    (Module.End.isUnit_iff _).mpr ⟨ht j, LinearMap.injective_iff_surjective.mp (ht j)⟩
  let η : Representation ℝ G V := (Units.coeHom _).comp (a.lift (fun j => (hu j).unit))
  have he (j : J) : η (a j) = AffineMap.lineMap (ρ (a j)) (σ (a j)) t := by
    simp [η]
  refine ⟨η, plain η he, tensor (η.tprod τ) ?_⟩
  intro j
  rw [AffineMap.lineMap_apply_one_sub, Representation.tprod_apply, he,
    AffineMap.lineMap_apply_module, TensorProduct.map_add_left, TensorProduct.map_smul_left,
    TensorProduct.map_smul_left, AffineMap.lineMap_apply_module]
  rfl

end FreeGroup.FixedInertia

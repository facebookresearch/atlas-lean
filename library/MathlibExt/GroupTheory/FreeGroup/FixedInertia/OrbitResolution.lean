/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Cocycles
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cycles in orbit chains

For a free action of a group with a finite free basis, every chain over a field
in the kernel of projection to orbits is uniquely a sum of generator differences.
For an equivariant chain complex with a free action two degrees below a cycle,
exactness in the preceding degree lets us lift that orbit cycle upstairs.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable (G k : Type) [Group G] [Field k] {X Y W Z J : Type} [MulAction G X]

/-- Projection of finitely supported chains over a field to the orbits of a group
action, adding all coefficients on the same orbit. -/
@[expose] public def project : (X →₀ k) →ₗ[k] (MulAction.orbitRel.Quotient G X →₀ k) :=
  Finsupp.lmapDomain k k (Quotient.mk (MulAction.orbitRel G X))

/-- For every group action, projection onto orbit chains is surjective by
`Finsupp.mapDomain_surjective` applied to the quotient map. -/
public theorem project_surjective : Function.Surjective (project G k (X := X)) :=
  Finsupp.mapDomain_surjective (fun q => ⟨q.out, q.out_eq⟩)

variable {G}

/-- The linear map on chains induced by the action of the group element `g`. -/
@[expose] public def translate (g : G) : (X →₀ k) →ₗ[k] (X →₀ k) :=
  Finsupp.lmapDomain k k (fun x : X => g • x)

/-- Projecting a translated chain gives the same orbit chain. -/
public theorem project_translate (g : G) (x : X →₀ k) :
    project G k (translate k g x) = project G k x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single x c => simp [project, translate, Finsupp.lmapDomain_apply]

/-- For a free action of a free group, every assignment of increments to the positive edges
of a free basis is the system of differences of a function on vertices. The increments
can take values in any vector space over a field. -/
public theorem integrate_edges (a : FreeGroupBasis J G)
    (hf : ∀ (x : X) (g h : G), g • x = h • x → g = h)
    {V : Type} [AddCommGroup V] [Module k V] (z : J → X → V) :
    ∃ d : X → V, ∀ j x, d (a j • x) = d x + z j x := by
  let ρ : Representation k G (X → V) :=
    { toFun := fun g =>
        { toFun := fun v x => v (g⁻¹ • x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp [mul_smul] }
  obtain ⟨c, hc, hz⟩ := exists_crossed a ρ (fun j x => z j ((a j)⁻¹ • x))
  let r (x : X) := (Quotient.mk (MulAction.orbitRel G X) x).out
  have h (x : X) : ∃ g : G, g • r x = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) x)).symm
  choose u hu using h
  have he (g : G) (x : X) : u (g • x) = g * u x := by
    have hr : r (g • x) = r x := by simp [r]
    apply hf (r (g • x))
    rw [hu, hr, mul_smul, hu]
  refine ⟨fun x => c (u x) x, fun j x => ?_⟩
  simp only [he, hc, hz, Pi.add_apply, inv_smul_smul]
  change z j x + c (u x) ((a j)⁻¹ • a j • x) = _
  rw [inv_smul_smul, add_comm]

variable [Fintype J] (a : FreeGroupBasis J G)

private def difference : (J → X →₀ k) →ₗ[k] (X →₀ k) where
  toFun u := ∑ j, (translate k (a j) (u j) - u j)
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_sub_add_comm, Finset.sum_add_distrib]
  map_smul' t u := by
    simp only [Pi.smul_apply, map_smul, ← smul_sub, RingHom.id_apply, Finset.smul_sum]

private theorem difference_zero (hf : ∀ (x : X) (g h : G), g • x = h • x → g = h)
    (u : J → X →₀ k) (h : difference k a u = 0) (i : J) : u i = 0 := by
  classical
  obtain ⟨d, hd⟩ := integrate_edges k a hf
    (fun j x => if j = i then Finsupp.single x (1 : k) else 0)
  let L := Finsupp.linearCombination k d
  have he (j : J) (v : X →₀ k) :
      L (translate k (a j) v - v) = if j = i then v else 0 := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, add_sub_add_comm, map_add, hx, hy]
      split <;> simp
    | single x c =>
      by_cases hji : j = i <;>
        simp [L, translate, Finsupp.lmapDomain_apply, hd, hji, smul_add, Finsupp.smul_single]
  have ht := congrArg L h
  change L (∑ j, (translate k (a j) (u j) - u j)) = L 0 at ht
  simpa only [map_sum, he, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero] using ht

private theorem project_kernel (v : X →₀ k) (h : project G k v = 0) :
    ∃ u : J → X →₀ k, difference k a u = v := by
  classical
  let D := LinearMap.range (difference k a (X := X))
  have hj (j : J) (x : X) : D.mkQ (Finsupp.single (a j • x) 1) = D.mkQ (Finsupp.single x 1) := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let u : J → X →₀ k := Pi.single j (Finsupp.single x 1)
    refine ⟨u, ?_⟩
    change (∑ i, (translate k (a i) (u i) - u i)) = _
    unfold u
    rw [Finset.sum_eq_single j]
    · simp [translate, Finsupp.lmapDomain_apply]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  have hg (g : FreeGroup J) (x : X) :
      D.mkQ (Finsupp.single (a.repr.symm g • x) 1) = D.mkQ (Finsupp.single x 1) := by
    induction g generalizing x with
    | one => simp
    | of j => exact hj j x
    | inv_of j ih =>
      rw [_root_.map_inv]
      simpa using (ih ((a.repr.symm (FreeGroup.of j))⁻¹ • x)).symm
    | mul _ _ hx hy => rw [_root_.map_mul, mul_smul, hx, hy]
  let L := Finsupp.linearCombination k
    (fun q : MulAction.orbitRel.Quotient G X => D.mkQ (Finsupp.single q.out 1))
  have he : L.comp (project G k) = D.mkQ := by
    apply Finsupp.lhom_ext
    intro x c
    let q := Quotient.mk (MulAction.orbitRel G X) x
    obtain ⟨g, hq⟩ : ∃ g : G, g • x = q.out := Quotient.exact q.out_eq
    have h' := hg (a.repr g) x
    rw [MulEquiv.symm_apply_apply, hq] at h'
    rw [LinearMap.comp_apply, project, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    change L (Finsupp.single q c) = _
    unfold L
    rw [Finsupp.linearCombination_single, h', ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  change v ∈ D
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← he, LinearMap.comp_apply, h,
    map_zero]

variable [MulAction G Y] [MulAction G W] [MulAction G Z]

private theorem map_difference (d : (Y →₀ k) →ₗ[k] (X →₀ k))
    (hd : ∀ (g : G) v, d (translate k g v) = translate k g (d v)) (u : J → Y →₀ k) :
    d (difference k a u) = difference k a (fun i => d (u i)) := by
  simp [difference, map_sum, hd]

private theorem project_difference (u : J → X →₀ k) : project G k (difference k a u) = 0 := by
  simp [difference, map_sum, project_translate]

/-- The linear map on orbit chains given by applying a map to chosen lifts and then
projecting to orbits. -/
@[expose] public def descend (G : Type) [Group G] [MulAction G X] [MulAction G Y]
    (d : (Y →₀ k) →ₗ[k] (X →₀ k)) :
    (MulAction.orbitRel.Quotient G Y →₀ k) →ₗ[k] (MulAction.orbitRel.Quotient G X →₀ k) :=
  (project G k).comp (d.comp (Finsupp.lmapDomain k k Quotient.out))

/-- For an equivariant linear map on chains, the map obtained by descent commutes
with projection to orbits. -/
public theorem descend_project (d : (Y →₀ k) →ₗ[k] (X →₀ k))
    (hd : ∀ (g : G) v, d (translate k g v) = translate k g (d v)) (z : Y →₀ k) :
    descend k G d (project G k z) = project G k (d z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single y c =>
    let q := Quotient.mk (MulAction.orbitRel G Y) y
    obtain ⟨g, hg⟩ : ∃ g : G, g • y = q.out := Quotient.exact q.out_eq
    have he : Finsupp.lmapDomain k k Quotient.out (project G k (Finsupp.single y c)) =
        translate k g (Finsupp.single y c) := by
      simp only [project, translate, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hg]
      rfl
    rw [descend, LinearMap.comp_apply, LinearMap.comp_apply, he, hd, project_translate]

omit [Fintype J] in
include a in
/-- Let a group with finite free basis act on four sets `Z, Y, X, W`, freely on
`W`. Over a field, consider equivariant linear maps on their chains
`Z → Y → X → W` with zero composite from `Y` to `W`. If every cycle in `Y` and `X`
bounds, then every cycle on the orbits of `Y` bounds. -/
public theorem orbit_exact [Finite J] (hf : ∀ (w : W) (g h : G), g • w = h • w → g = h)
    (f : (X →₀ k) →ₗ[k] (W →₀ k)) (d : (Y →₀ k) →ₗ[k] (X →₀ k))
    (e : (Z →₀ k) →ₗ[k] (Y →₀ k))
    (h₁ : ∀ (g : G) v, f (translate k g v) = translate k g (f v))
    (h₂ : ∀ (g : G) v, d (translate k g v) = translate k g (d v))
    (h₃ : ∀ (g : G) v, e (translate k g v) = translate k g (e v))
    (hs : ∀ v, f (d v) = 0)
    (hx : ∀ x, f x = 0 → ∃ y, d y = x) (hy : ∀ y, d y = 0 → ∃ z, e z = y)
    (u : MulAction.orbitRel.Quotient G Y →₀ k) (hu : descend k G d u = 0) :
    ∃ v, descend k G e v = u := by
  let := Fintype.ofFinite J
  obtain ⟨y, rfl⟩ := project_surjective G k u
  rw [descend_project k d h₂] at hu
  obtain ⟨x, h⟩ := project_kernel k a _ hu
  have h₀ : difference k a (fun i => f (x i)) = 0 := by
    rw [← map_difference k a f h₁, h, hs]
  choose t ht using fun i => hx (x i) (difference_zero k a hf _ h₀ i)
  have he : d (y - difference k a t) = 0 := by
    rw [map_sub, map_difference k a d h₂, funext ht, h, sub_self]
  obtain ⟨z, hz⟩ := hy _ he
  exact ⟨project G k z, by rw [descend_project k e h₃, hz, map_sub,
    project_difference, sub_zero]⟩

end FreeGroup.FixedInertia

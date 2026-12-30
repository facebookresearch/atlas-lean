/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.FiniteTrace
import MathlibExt.GroupTheory.FreeGroup.Hopfian
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Data.Fintype.Perm

/-!
# The stable image of a free group endomorphism

For an endomorphism of a group on a finite free basis, choose an iterated image
of least basis size. Hopficity gives injectivity there and hence an automorphism
of the intersection of the images. By fixing finite families and counting maps to
a two-element group, we show that any free basis of the intersection is finite.
A retraction from the ambient group then gives zero defect on each subfamily
of such a basis at the trivial representation.
-/

namespace FreeGroup.FixedInertia

variable {G J K I : Type} [Group G]

-- A finite set of basis elements in one image of G admits all assignments
-- to a two-element group, each determined by a tuple on the basis of G.
private theorem finite_basis_of_local_range [Finite J] (a : FreeGroupBasis J G)
    {H : Type} [Group H] (b : FreeGroupBasis K H)
    (h : ∀ S : Finset K, ∃ q : G →* H, ∀ i ∈ S, b i ∈ q.range) : Finite K := by
  classical
  let := Fintype.ofFinite J
  by_contra hinf
  have : Infinite K := not_finite_iff_infinite.mp hinf
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq K (Fintype.card J + 1)
  obtain ⟨q, hq⟩ := h S
  choose r hr using fun i : S => MonoidHom.mem_range.mp (hq i i.property)
  let B := Equiv.Perm Bool
  let e (z : J → B) (i : S) := a.lift z (r i)
  have he : Function.Surjective e := by
    intro v
    let u := Function.extend (Subtype.val : S → K) v 1
    obtain ⟨z, hz⟩ := a.lift.surjective ((b.lift u).comp q)
    refine ⟨z, funext fun i => ?_⟩
    unfold e
    rw [hz, MonoidHom.comp_apply, hr]
    simp [u]
  have hc := Fintype.card_le_of_surjective e he
  rw [Fintype.card_fun, Fintype.card_fun, Nat.pow_le_pow_iff_right Fintype.one_lt_card,
    Fintype.card_coe, hS] at hc
  exact Nat.not_succ_le_self _ hc

-- An embedding of basis indices in the forward direction gives a surjection
-- in the reverse direction. Apply Hopficity to the composite.
private theorem injective_of_basis_embedding [Finite J] (a : FreeGroupBasis J G)
    {H : Type} [Group H] (b : FreeGroupBasis K H) (i : J ↪ K)
    (f : G →* H) (hf : Function.Surjective f) : Function.Injective f := by
  let g := b.lift (Function.extend i a 1)
  have he : g.comp (a.lift (b ∘ i)) = MonoidHom.id G := by
    apply a.ext_hom
    intro j
    simp [g, i.injective.extend_apply]
  have hg : Function.Surjective g :=
    fun x => ⟨a.lift (b ∘ i) x, DFunLike.congr_fun he x⟩
  have : Group.FG G :=
    Group.fg_of_surjective (f := a.repr.symm.toMonoidHom) a.repr.symm.surjective
  have := a.isFreeGroup
  have hi := IsFreeGroup.injective_of_surjective_of_fg_and_shift_not_injective.1 G
    (g.comp f) (hg.comp hf)
  exact fun x y h => hi.1 (congrArg g h)

private theorem injective_stage [Finite J] (a : FreeGroupBasis J G) (f : G →* G)
    (U : ℕ → Subgroup G) (hs : ∀ n, (U n).map f = U (n + 1))
    (h : ∀ n, ∃ p : G →* U n, Function.Surjective p) :
    ∃ n, Set.InjOn f (U n : Set G) := by
  have := a.isFreeGroup
  let K n := IsFreeGroup.Generators (U n)
  let b (n : ℕ) : FreeGroupBasis (K n) (U n) := IsFreeGroup.basis (U n)
  have fin (n) : Finite (K n) := by
    obtain ⟨p, hp⟩ := h n
    exact finite_basis_of_local_range a (b n) fun _ => ⟨p, fun i _ => hp (b n i)⟩
  let ft (n) : Fintype (K n) := Fintype.ofFinite _
  let r (n) := Fintype.card (K n)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Nat.lt_wfRel.wf.has_min (Set.range r) (Set.range_nonempty r)
  have hr : r n ≤ r (n + 1) := Nat.le_of_not_gt (hn _ ⟨n + 1, rfl⟩)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := K n) (β := K (n + 1)) hr
  let g := (f.comp (U n).subtype).codRestrict (U (n + 1)) fun x => by
    rw [← hs]
    exact Subgroup.mem_map_of_mem f x.property
  have hg : Function.Surjective g := by
    intro x
    have hx : x.val ∈ (U n).map f := (hs n).symm ▸ x.property
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hi := injective_of_basis_embedding (b n) (b (n + 1)) i g hg
  refine ⟨n, fun x hx y hy he => ?_⟩
  have heq : g ⟨x, hx⟩ = g ⟨y, hy⟩ := Subtype.ext he
  exact congrArg Subtype.val (hi heq)

private theorem intersection_aut (f : G →* G) (U : ℕ → Subgroup G) (hU : Antitone U)
    (hs : ∀ n, (U n).map f = U (n + 1)) (hi : ∃ n, Set.InjOn f (U n : Set G)) :
    ∃ σ : ↥(⨅ i, U i) ≃* ↥(⨅ i, U i), ∀ x, (σ x).val = f x := by
  let H := ⨅ i, U i
  have mem (x : H) (i) : x.val ∈ U i := iInf_le U i x.property
  let g := (f.comp H.subtype).codRestrict H fun x => Subgroup.mem_iInf.mpr fun i =>
    hU (Nat.le_succ i) (hs i ▸ Subgroup.mem_map_of_mem f (mem x i))
  obtain ⟨n, hn⟩ := hi
  have inj : Function.Injective g := fun x y he =>
    Subtype.ext (hn (mem x n) (mem y n) (congrArg Subtype.val he))
  have pre (x : H) (i) : ∃ y ∈ U i, f y = x.val := by
    rw [← Subgroup.mem_map, hs]
    exact mem x _
  have surj : Function.Surjective g := by
    intro x
    obtain ⟨y, hy, he⟩ := pre x n
    refine ⟨⟨y, Subgroup.mem_iInf.mpr (fun i => ?_)⟩, Subtype.ext he⟩
    -- A preimage in any later term must be the chosen one.
    obtain ⟨z, hz, hz'⟩ := pre x (max i n)
    have hzy : z = y := hn (hU (le_max_right i n) hz) hy (hz'.trans he.symm)
    exact hzy ▸ hU (le_max_left i n) hz
  exact ⟨MulEquiv.ofBijective g ⟨inj, surj⟩, fun _ => rfl⟩

private theorem smallDefect_of_retraction (H : Subgroup G) (q : G →* H)
    (hq : ∀ x : H, q x = x) [Finite I] (b : FreeGroupBasis K H) (i : I ↪ K) :
    SmallDefect (fun t => (b (i t)).val) := by
  let ρ := Representation.trivial ℝ G (Unit → ℝ)
  have he : values ρ (fun t => (b (i t)).val) = ⊤ := by
    apply top_unique
    intro v _
    have hv : v ∈ values (Representation.trivial ℝ H (Unit → ℝ)) (fun t => b (i t)) := by
      rw [values_basis]
      exact Submodule.mem_top
    obtain ⟨d, hd, hv'⟩ := hv
    refine ⟨d ∘ q, fun x y => ?_, fun t => ?_⟩
    · rw [Function.comp_apply, _root_.map_mul]
      exact hd _ _
    · rw [Function.comp_apply, hq, hv']
  intro k
  refine ⟨Unit, inferInstance, ρ, ?_⟩
  rw [defect, he, finrank_top]
  simp

/-- For an endomorphism of a group with a finite free basis there is a subgroup
containing all fixed elements, on which the endomorphism restricts to an automorphism.
Every finite subfamily of any free basis of the subgroup has small ambient defect. -/
public theorem stable_image {J : Type} [Finite J] (a : FreeGroupBasis J G) (f : G →* G) :
    ∃ (H : Subgroup G) (σ : H ≃* H),
      (∀ x, f x = x → x ∈ H) ∧ (∀ x : H, (σ x).val = f x) ∧
      ∀ {K I : Type} [Finite I] (b : FreeGroupBasis K H) (i : I ↪ K),
        SmallDefect (fun t => (b (i t)).val) := by
  let F (n : ℕ) : G →* G := (show Monoid.End G from f) ^ n
  let U n := (F n).range
  let H := ⨅ n, U n
  have hs (n) : (U n).map f = U (n + 1) := by
    have he : F (n + 1) = f.comp (F n) := MonoidHom.ext (Function.iterate_succ_apply' f n)
    unfold U
    rw [he, MonoidHom.range_comp]
  have hU : Antitone U := by
    apply antitone_nat_of_succ_le
    rintro n _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  have hi := injective_stage a f U hs fun n =>
    ⟨(F n).rangeRestrict, (F n).rangeRestrict_surjective⟩
  obtain ⟨σ, hσ⟩ := intersection_aut f U hU hs hi
  refine ⟨H, σ, fun x hx => ?_, hσ, ?_⟩
  · exact Subgroup.mem_iInf.mpr fun n => ⟨x, Function.iterate_fixed hx n⟩
  intro K I _ b i
  have : Finite K := by
    apply finite_basis_of_local_range a b
    intro S
    obtain ⟨n, q, hq⟩ := finite_retraction a U hU (fun t : S => b t)
    refine ⟨q.comp (F n).rangeRestrict, fun j hj => ?_⟩
    obtain ⟨x, hx⟩ := (F n).rangeRestrict_surjective
      (Subgroup.inclusion (iInf_le U n) (b j))
    exact ⟨x, (congrArg q hx).trans (hq ⟨j, hj⟩)⟩
  obtain ⟨n, q, hq⟩ := finite_retraction a U hU b
  have hfix : q.comp (Subgroup.inclusion (iInf_le U n)) = MonoidHom.id H :=
    b.ext_hom _ _ hq
  -- On H the iterate is σ ^ n, so undo that power after retracting.
  let p := q.comp (F n).rangeRestrict
  have hp (x : H) : p x = (σ ^ n) x := by
    have he (k : ℕ) : ((σ ^ k) x).val = F k x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change (σ ((σ ^ k) x)).val = _
        rw [hσ, ih]
        exact (Function.iterate_succ_apply' f k x).symm
    have h : (F n).rangeRestrict x =
        Subgroup.inclusion (iInf_le U n) ((σ ^ n) x) := Subtype.ext (he n).symm
    exact (congrArg q h).trans (DFunLike.congr_fun hfix _)
  apply smallDefect_of_retraction H ((σ ^ n).symm.toMonoidHom.comp p) _ b i
  intro x
  rw [MonoidHom.comp_apply, hp]
  exact (σ ^ n).symm_apply_apply x

end FreeGroup.FixedInertia

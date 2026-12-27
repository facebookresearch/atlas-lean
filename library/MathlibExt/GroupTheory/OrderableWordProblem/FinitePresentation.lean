/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Adjoining a transitive family of free generators

Given an action of a group on a transitive set, form the semidirect product
by the free group on that set. A single extra letter suffices. Its conjugates
give the other generators, and it has to commute with its stabilizer. We prove
finite presentability when the acting group is finitely presented and the
stabilizer is finitely generated.
-/

noncomputable section

namespace MathlibExt.GroupTheory.OrderableWordProblem

variable {H B G X : Type} [Group H] [Group B] [Group G]

-- The prospective relations are commutations between two finite sets.
-- To prove completeness, lift the two factor maps to the quotient by just
-- those relations and use the universal property of the free product.
private lemma joinPresentation [Group.IsFinitelyPresented H] [Group.IsFinitelyPresented B]
    (i : H →* G) (j : B →* G) (S : Set H) (T : Set B) (hs : S.Finite) (ht : T.Finite)
    (hc : ∀ s ∈ S, ∀ t ∈ T, Commute (i s) (j t))
    (gen : ∀ U : Subgroup G, (∀ h, i h ∈ U) → (∀ b, j b ∈ U) → U = ⊤)
    (lift : ∀ (M : Type) [Group M] (a : H →* M) (b : B →* M),
      (∀ s ∈ Subgroup.closure S, ∀ t ∈ Subgroup.closure T, Commute (a s) (b t)) →
      ∃ f : G →* M, f.comp i = a ∧ f.comp j = b) :
    Group.IsFinitelyPresented G := by
  let p := Monoid.Coprod.lift i j
  have surj : Function.Surjective p := by
    apply MonoidHom.range_eq_top.mp
    exact gen _ (fun h => ⟨Monoid.Coprod.inl h, rfl⟩) (fun b => ⟨Monoid.Coprod.inr b, rfl⟩)
  apply Group.IsFinitelyPresented.of_surjective p surj
  let u : H →* Monoid.Coprod H B := Monoid.Coprod.inl
  let v : B →* Monoid.Coprod H B := Monoid.Coprod.inr
  let rel := fun x : H × B => u x.1 * v x.2 * (u x.1)⁻¹ * (v x.2)⁻¹
  let N := Subgroup.normalClosure (rel '' (S ×ˢ T))
  let q := QuotientGroup.mk' N
  refine ⟨_, (hs.prod ht).image rel, le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_⟩
  · rintro _ ⟨⟨s, t⟩, ⟨hs', ht'⟩, rfl⟩
    apply MonoidHom.mem_ker.mpr
    simp only [rel, map_mul, map_inv, p, u, v, Monoid.Coprod.lift_apply_inl,
      Monoid.Coprod.lift_apply_inr, (hc s hs' t ht').mul_inv_cancel, mul_inv_cancel]
  · have comm : ∀ s ∈ S, ∀ t ∈ T, Commute (q.comp u s) (q.comp v t) := by
      intro s hs' t ht'
      have h : q (rel (s, t)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure
          ⟨(s, t), ⟨hs', ht'⟩, rfl⟩)
      simp only [rel, ← commutatorElement_def, map_commutatorElement,
        commutatorElement_eq_one_iff_commute] at h
      exact h
    -- Centralizers are unchanged when their defining sets generate subgroups.
    have extended (s) (hs : s ∈ Subgroup.closure S) (t) (ht : t ∈ Subgroup.closure T) :
        Commute (q.comp u s) (q.comp v t) := by
      have h : (Subgroup.closure S).map (q.comp u) ≤ Subgroup.centralizer (q.comp v '' T) := by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact (comm x hx y hy).symm
      rw [← Subgroup.centralizer_closure, ← MonoidHom.map_closure] at h
      exact (h (Subgroup.mem_map_of_mem _ hs) _ (Subgroup.mem_map_of_mem _ ht)).symm
    obtain ⟨f, hi, hj⟩ := lift _ (q.comp u) (q.comp v) extended
    have hf : f.comp p = q := Monoid.Coprod.hom_ext hi hj
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    change q x = 1
    rw [← hf, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]

private lemma generators (H : Type) [Group H] [h : Group.IsFinitelyPresented H] :
    ∃ S : Set H, Subgroup.closure S = ⊤ ∧ S.Finite := by
  obtain ⟨n, f, hf, _⟩ := h.out
  exact Group.fg_iff.mp (Group.fg_of_surjective hf)

/-- The direct product of two finitely presented groups is finitely presented. -/
public lemma product_presentation [Group.IsFinitelyPresented H] [Group.IsFinitelyPresented B] :
    Group.IsFinitelyPresented (H × B) := by
  obtain ⟨S, hs, hsf⟩ := generators H
  obtain ⟨T, ht, htf⟩ := generators B
  refine joinPresentation (MonoidHom.inl H B) (MonoidHom.inr H B) S T hsf htf ?_ ?_ ?_
  · intro s _ t _
    simp [Commute, SemiconjBy]
  · intro U hu hv
    apply (Subgroup.eq_top_iff' _).mpr
    rintro ⟨a, b⟩
    simpa using U.mul_mem (hu a) (hv b)
  · intro M _ a b h
    have he (x y) : Commute (a x) (b y) :=
      h x (by rw [hs]; exact Subgroup.mem_top _) y (by rw [ht]; exact Subgroup.mem_top _)
    exact ⟨a.noncommCoprod b he, a.noncommCoprod_comp_inl b he, a.noncommCoprod_comp_inr b he⟩

variable (p : H →* Equiv.Perm X)

/-- Relabeling free generators by a permutation action gives a group action by
automorphisms of the free group. -/
@[expose] public def freeAction : H →* MulAut (FreeGroup X) where
  toFun g := FreeGroup.freeGroupCongr (p g)
  map_one' := by rw [map_one]; exact FreeGroup.freeGroupCongr_refl
  map_mul' g h := by
    rw [map_mul]
    apply MulEquiv.ext
    intro w
    exact (FreeGroup.map.comp (p h) (p g) w).symm

/-- The free group on the permuted set, extended by the acting group. -/
public abbrev Extension := SemidirectProduct (FreeGroup X) H (freeAction p)

/-- The canonical copy of the acting group in its extension. -/
public abbrev actor : H →* Extension p := SemidirectProduct.inr

/-- A free generator at a point of the permuted set in the extension. -/
@[expose] public def vertex (x : X) : Extension p := SemidirectProduct.inl (FreeGroup.of x)

/-- Conjugating a vertex by the copy of a group element acts on its index. -/
public lemma move_vertex (g : H) (x : X) :
    actor p g * vertex p x * (actor p g)⁻¹ = vertex p (p g x) := by
  rw [actor, vertex, ← map_inv, ← SemidirectProduct.inl_aut]
  change SemidirectProduct.inl (FreeGroup.map (p g) (FreeGroup.of x)) = _
  rw [FreeGroup.map.of]
  rfl

/-- A group element in the canonical copy commutes with a vertex precisely when
it fixes its index. -/
public lemma commute_vertex (g : H) (x : X) :
    Commute (actor p g) (vertex p x) ↔ p g x = x := by
  rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, move_vertex,
    vertex, vertex, SemidirectProduct.inl_inj, FreeGroup.of_injective.eq_iff]

-- Transport the image of the extra generator. Two transporters differ by
-- a stabilizer element, so the prescribed value is independent of the choice.
private lemma extend (x : X) (ht : ∀ y, ∃ h, p h x = y)
    (a : H →* G) (z : G) (hc : ∀ h, p h x = x → Commute (a h) z) :
    ∃ f : Extension p →* G, f.comp (actor p) = a ∧ f (vertex p x) = z := by
  choose t he using ht
  let b (y : X) := a (t y) * z * (a (t y))⁻¹
  have val (g : H) : b (p g x) = a g * z * (a g)⁻¹ := by
    have h := hc (g⁻¹ * t (p g x)) (by simp [he])
    have hh := h.mul_inv_cancel
    rw [map_mul, map_inv] at hh
    calc
      b (p g x) = a g * ((a g)⁻¹ * a (t (p g x)) * z *
          ((a g)⁻¹ * a (t (p g x)))⁻¹) * (a g)⁻¹ := by unfold b; group
      _ = _ := by rw [hh]
  have eq (g : H) : (FreeGroup.lift b).comp (freeAction p g).toMonoidHom =
      (MulAut.conj (a g)).toMonoidHom.comp (FreeGroup.lift b) := by
    apply FreeGroup.ext_hom
    intro y
    change FreeGroup.lift b (FreeGroup.map (p g) (FreeGroup.of y)) =
      MulAut.conj (a g) (FreeGroup.lift b (FreeGroup.of y))
    rw [FreeGroup.map.of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      MulAut.conj_apply, ← he y, ← Equiv.Perm.mul_apply, ← map_mul, val, val, map_mul]
    group
  refine ⟨SemidirectProduct.lift (FreeGroup.lift b) a eq,
    SemidirectProduct.lift_comp_inr _ _ _, ?_⟩
  rw [vertex, SemidirectProduct.lift_inl, FreeGroup.lift_apply_of]
  simpa using val 1

/-- Suppose the acting group is finitely presented, the orbit of `x` is all of
`X`, and the stabilizer of `x` is generated by a finite set `S`. Then the extension
by the free group on `X` is finitely presented. -/
public lemma extension_presentation [Group.IsFinitelyPresented H]
    (x : X) (ht : ∀ y, ∃ h, p h x = y) (S : Set H) (hs : S.Finite)
    (fix : ∀ h ∈ S, p h x = x) (span : ∀ h, p h x = x → h ∈ Subgroup.closure S) :
    Group.IsFinitelyPresented (Extension p) := by
  let j := FreeGroup.lift (fun _ : Unit => vertex p x)
  refine joinPresentation (actor p) j S {FreeGroup.of ()} hs (Set.finite_singleton _) ?_ ?_ ?_
  · rintro h hh t (rfl : t = _)
    rw [show j (FreeGroup.of ()) = vertex p x from FreeGroup.lift_apply_of]
    exact (commute_vertex p _ _).mpr (fix h hh)
  · intro U hu hv
    have hx : vertex p x ∈ U := by simpa [j] using hv (FreeGroup.of ())
    have all (w : FreeGroup X) : (SemidirectProduct.inl w : Extension p) ∈ U := by
      induction w using FreeGroup.induction_on with
      | one => rw [map_one]; exact U.one_mem
      | of y =>
        obtain ⟨g, rfl⟩ := ht y
        change vertex p (p g x) ∈ U
        rw [← move_vertex]
        exact U.mul_mem (U.mul_mem (hu _) hx) (U.inv_mem (hu _))
      | inv_of i h => rw [map_inv]; exact U.inv_mem h
      | mul a b ha hb => rw [map_mul]; exact U.mul_mem ha hb
    apply (Subgroup.eq_top_iff' _).mpr
    intro y
    rw [← SemidirectProduct.inl_left_mul_inr_right y]
    exact U.mul_mem (all _) (hu _)
  · intro M _ a b hc
    obtain ⟨f, hf, he⟩ := extend p x ht a (b (FreeGroup.of ())) (fun h hh =>
      hc h (span h hh) _ (Subgroup.subset_closure rfl))
    refine ⟨f, hf, FreeGroup.ext_hom _ _ ?_⟩
    rintro ⟨⟩
    simpa [j] using he

end MathlibExt.GroupTheory.OrderableWordProblem

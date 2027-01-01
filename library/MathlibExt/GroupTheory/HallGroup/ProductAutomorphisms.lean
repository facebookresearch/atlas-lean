/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import MathlibExt.GroupTheory.HallGroup.SwapRecognition

/-!
# Automorphisms of a countable product of infinite symmetric groups

Conjugacy classes of single transpositions recover the coordinates. Within a coordinate,
the swaps through one point recover that point. This gives an action on the coordinates
whose kernel consists of inner automorphisms, without any generation hypothesis on swaps.
-/

open Equiv Equiv.Perm

namespace HallGroup

variable {X : Type} [DecidableEq X]

private theorem conj_edge (g : ℕ → Perm X) (i : ℕ) (x y : X) :
    g * edge i x y * g⁻¹ = edge i (g i x) (g i y) := by
  funext k
  by_cases hk : k = i
  · subst k; simp [edge, swap_apply_apply]
  · simp [edge, hk]

private def Sends (α : MulAut (ℕ → Perm X)) (i j : ℕ) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ a b, a ≠ b ∧ α (edge i x y) = edge j a b

variable [Infinite X] {α β : MulAut (ℕ → Perm X)} {i j k : ℕ}

private theorem sends_exists (α : MulAut (ℕ → Perm X)) (i : ℕ) : ∃ j, Sends α i j := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨j, a, b, hab, he⟩ := map_edge α i hxy
  refine ⟨j, ?_⟩
  intro z w hzw
  obtain ⟨g, rfl, rfl⟩ := MulAction.is_two_pretransitive_iff.mp
    (Perm.isMultiplyPretransitive X 2) hxy hzw
  let u : ℕ → Perm X := fun _ => g
  refine ⟨_, _, (α u j).injective.ne hab, ?_⟩
  change α (edge i (u i x) (u i y)) = _
  rw [← conj_edge, map_mul, map_mul, map_inv, he, conj_edge]

private theorem Sends.unique (h : Sends α i j) (h' : Sends α i k) : j = k := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨a, b, hab, he⟩ := h hxy
  obtain ⟨c, d, _, hf⟩ := h' hxy
  by_contra hjk
  have e := congrFun (he.symm.trans hf) j
  exact hab (swap_eq_one_iff.mp (by simpa [edge, hjk] using e))

omit [Infinite X] in
private theorem Sends.comp (h : Sends α j k) (h' : Sends β i j) : Sends (α * β) i k := by
  intro x y hxy
  obtain ⟨a, b, hab, he⟩ := h' hxy
  rw [MulAut.mul_apply, he]
  exact h hab

omit [Infinite X] in
private theorem sends_one (i : ℕ) : Sends (1 : MulAut (ℕ → Perm X)) i i :=
  fun x y h => ⟨x, y, h, rfl⟩

private noncomputable def coord (α : MulAut (ℕ → Perm X)) (i : ℕ) :=
  (sends_exists α i).choose

private theorem sends_coord (α : MulAut (ℕ → Perm X)) (i : ℕ) : Sends α i (coord α i) :=
  (sends_exists α i).choose_spec

private theorem coord_one (i : ℕ) : coord (1 : MulAut (ℕ → Perm X)) i = i :=
  (sends_coord _ i).unique (sends_one i)

private theorem coord_mul (α β : MulAut (ℕ → Perm X)) (i : ℕ) :
    coord (α * β) i = coord α (coord β i) :=
  (sends_coord _ i).unique ((sends_coord α _).comp (sends_coord β i))

private noncomputable def action (X : Type) [DecidableEq X] [Infinite X] :
    MulAut (ℕ → Perm X) →* Perm ℕ where
  toFun α :=
    { toFun := coord α
      invFun := coord α⁻¹
      left_inv := fun i => by rw [← coord_mul, inv_mul_cancel, coord_one]
      right_inv := fun i => by rw [← coord_mul, mul_inv_cancel, coord_one] }
  map_one' := Perm.ext coord_one
  map_mul' α β := Perm.ext (coord_mul α β)

private theorem action_conj (g : ℕ → Perm X) : action X (MulAut.conj g) = 1 := by
  apply Perm.ext
  intro i
  apply (sends_coord (MulAut.conj g) i).unique
  intro x y hxy
  exact ⟨_, _, (g i).injective.ne hxy, conj_edge g i x y⟩

section Stars

variable {x y z a b c : X}

omit [Infinite X] in
private theorem third_edge (i : ℕ) (hxz : x ≠ z) (hyz : y ≠ z) :
    edge i x y * edge i x z * (edge i x y)⁻¹ = edge i y z := by
  rw [conj_edge]
  simp [edge, swap_apply_of_ne_of_ne hxz.symm hyz.symm]

omit [Infinite X] in
private theorem meet (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : α (edge i x y) = edge i a b) :
    α (edge i x z) i a ≠ a ∨ α (edge i x z) i b ≠ b := by
  by_contra! h
  have ht := congrArg α (third_edge i hxy hyz.symm)
  rw [map_mul, map_mul, map_inv, he, conj_edge, h.1, h.2, ← he] at ht
  have hh := congrArg (fun p : Perm X => p x) (congrFun (α.injective ht) i)
  exact hxy.symm (by simpa [edge, swap_apply_of_ne_of_ne hxz hxy] using hh)

omit [Infinite X] in
private theorem orient {u v : X} (h : swap u v a ≠ a) :
    ∃ c, a ≠ c ∧ swap u v = swap a c := by
  obtain ⟨huv, rfl | rfl⟩ := swap_apply_ne_self_iff.mp h
  · exact ⟨_, huv, rfl⟩
  · exact ⟨_, huv.symm, swap_comm ..⟩

private def Center (α : MulAut (ℕ → Perm X)) (i : ℕ) (x a : X) : Prop :=
  ∀ ⦃w : X⦄, x ≠ w → α (edge i x w) i a ≠ a

omit [Infinite X] in
private theorem center_of_two (h : Sends α i i) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (he : α (edge i x y) = edge i a b)
    (hf : α (edge i x z) = edge i a c) : ∃! r, Center α i x r := by
  have hbc : b ≠ c := by
    rintro rfl
    have h' := congrFun (α.injective (he.trans hf.symm)) i
    exact hyz (swap_injective_of_left x (by simpa [edge] using h'))
  refine ⟨a, ?_, ?_⟩
  · intro w hxw
    by_cases hyw : y = w
    · subst w; rw [he]; simpa [edge] using hab.symm
    by_cases hzw : z = w
    · subst w; rw [hf]; simpa [edge] using hac.symm
    by_contra ha
    have hb := (meet hxy hxw hyw he).resolve_left (not_not.mpr ha)
    have hc := (meet hxz hxw hzw hf).resolve_left (not_not.mpr ha)
    obtain ⟨u, v, _, hg⟩ := h hxw
    rw [hg, edge, Pi.mulSingle_eq_same] at hb hc
    obtain ⟨d, _, hbd⟩ := orient hb
    rw [hbd] at hc
    have hcd := (swap_apply_ne_self_iff.mp hc).2.resolve_left hbc.symm
    subst d
    have ht := congrArg α (third_edge i hxz hyz)
    rw [map_mul, map_mul, map_inv, he, hf, third_edge i hac hbc] at ht
    rw [show edge i u v = edge i b c by unfold edge; rw [hbd], ht] at hg
    have hh := congrArg (fun p : Perm X => p x) (congrFun (α.injective hg) i)
    exact hxw.symm (by simpa [edge, swap_apply_of_ne_of_ne hxy hxz] using hh)
  · intro r hr
    have hb := hr hxy
    have hc := hr hxz
    rw [he, edge, Pi.mulSingle_eq_same, swap_apply_ne_self_iff] at hb
    rw [hf, edge, Pi.mulSingle_eq_same, swap_apply_ne_self_iff] at hc
    grind

private theorem center_exists (h : Sends α i i) (x : X) : ∃! r, Center α i x r := by
  obtain ⟨y, hy⟩ := (Set.finite_singleton x).exists_notMem
  obtain ⟨z, hz⟩ := (show Set.Finite {x, y} by simp).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy hz
  have hxy : x ≠ y := Ne.symm hy
  have hxz : x ≠ z := Ne.symm hz.1
  have hyz : y ≠ z := Ne.symm hz.2
  obtain ⟨a, b, hab, he⟩ := h hxy
  obtain ⟨u, v, _, hf⟩ := h hxz
  have hm := meet hxy hxz hyz he
  rw [hf, edge, Pi.mulSingle_eq_same] at hm
  rcases hm with ha | hb
  · obtain ⟨c, hac, hc⟩ := orient ha
    exact center_of_two h hxy hxz hyz hab hac he (by rw [hf]; unfold edge; rw [hc])
  · obtain ⟨c, hbc, hc⟩ := orient hb
    exact center_of_two h hxy hxz hyz hab.symm hbc (by rw [he]; unfold edge; rw [swap_comm a b])
      (by rw [hf]; unfold edge; rw [hc])

end Stars

private theorem implement (h : Sends α i i) :
    ∃! s : Perm X, ∀ g, α g i = s * g i * s⁻¹ := by
  choose s hs using fun x => (center_exists h x).exists
  -- Transport the common endpoint by conjugation, even for permutations of infinite support.
  have equivariant (g : ℕ → Perm X) (x : X) : α g i (s x) = s (g i x) := by
    refine (center_exists h _).unique ?_ (hs _)
    intro y hy
    obtain ⟨z, rfl⟩ := (g i).surjective y
    have hxz : x ≠ z := fun he => hy (congrArg (g i) he)
    rw [← conj_edge, map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
      Perm.mul_apply, Perm.mul_apply, Perm.inv_def, symm_apply_apply]
    exact (α g i).injective.ne (hs x hxz)
  have surj : Function.Surjective s := by
    intro y
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨g, hg⟩ := α.surjective (fun _ => swap (s x) y)
    exact ⟨g i x, by rw [← equivariant, hg, swap_apply_left]⟩
  have inj : Function.Injective s := by
    intro x y he
    by_contra hxy
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    obtain ⟨u, rfl⟩ := surj a
    obtain ⟨v, rfl⟩ := surj b
    have huv : u ≠ v := fun e => hab (congrArg s e)
    obtain ⟨p, rfl, rfl⟩ := MulAction.is_two_pretransitive_iff.mp
      (Perm.isMultiplyPretransitive X 2) hxy huv
    apply hab
    exact (equivariant (fun _ => p) x).symm.trans
      ((congrArg (α (fun _ => p) i) he).trans (equivariant (fun _ => p) y))
  let p := Equiv.ofBijective s ⟨inj, surj⟩
  refine ⟨p, ?_, ?_⟩
  · intro g
    apply Perm.ext
    intro y
    obtain ⟨x, rfl⟩ := p.surjective y
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def, symm_apply_apply]
    exact equivariant g x
  · intro q hq
    apply Perm.ext
    intro x
    refine (center_exists h x).unique ?_ (hs x)
    intro w hxw
    rw [hq, edge, Pi.mulSingle_eq_same, ← swap_apply_apply, swap_apply_left]
    exact q.injective.ne hxw.symm

/-- **The coordinate action.** For an infinite set `X`, automorphisms of the countable
power of its full symmetric group act on the indices. Inner automorphisms act trivially,
and every automorphism acting trivially is conjugation by a unique element of the product. -/
public theorem coordinate_action (X : Type) [Infinite X] :
    ∃ ρ : MulAut (ℕ → Perm X) →* Perm ℕ, (∀ g, ρ (MulAut.conj g) = 1) ∧
      ∀ α, ρ α = 1 → ∃! g, MulAut.conj g = α := by
  classical
  refine ⟨action X, action_conj, fun α ha => ?_⟩
  have hs (i) : Sends α i i := by
    have he : coord α i = i := DFunLike.congr_fun ha i
    simpa only [he] using sends_coord α i
  choose g hg using fun i => (implement (hs i)).exists
  refine ⟨g, MulEquiv.ext fun x => funext fun i => (hg i x).symm, ?_⟩
  intro f hf
  funext i
  apply (implement (hs i)).unique _ (hg i)
  intro x
  rw [← hf]
  rfl

end HallGroup

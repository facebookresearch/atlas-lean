/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.DeepSections
import Mathlib.Tactic.Group

/-!
# Local motion and commutation

Let `H` have finite index in the binary group. Suppose a subgroup of `H` is normalized
by a finite-index subgroup of `H` with full section at a vertex. If the first subgroup
moves a point in the subtree, every element of its centralizer in `H` fixes the subtree
pointwise. A double commutator isolates motion on a moved subtree, and the full section
hypothesis lets us transport such subtrees.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup

variable {H : Subgroup Γ} {K N : Subgroup H} {u v : List Bool}

/-- Conjugation by every element of `K` sends `N` into itself. -/
def Stable (K N : Subgroup H) : Prop :=
  ∀ k ∈ K, ∀ g ∈ N, k⁻¹ * g * k ∈ N

/-- Some element moves a vertex in the indicated subtree. -/
def Active (N : Subgroup H) (v : List Bool) : Prop :=
  ∃ g ∈ N, ∃ w, v <+: w ∧ act g.val w ≠ w

/-- Inactivity at a vertex is pointwise fixation of its subtree by every element. -/
theorem inactive_iff : ¬ Active N v ↔ ∀ g ∈ N, Silent g.val v :=
  ⟨fun h g hg w hw => by_contra fun he => h ⟨g, hg, w, hw, he⟩,
    fun h ⟨g, hg, w, hw, he⟩ => he (h g hg w hw)⟩

/-- An element supported on one subtree commutes with an element of
the ambient subgroup fixing that subtree pointwise. -/
theorem commute_silent {g x : H} (hg : Silent g.val v) (hx : x ∈ rigid H v) :
    Commute g x := Subtype.ext (hg.commutes hx).eq

/-- Commutation with all elements of a rigid subgroup implies
pointwise fixation when the ambient subgroup has finite index. -/
theorem silent_of_rigid [H.FiniteIndex] {g : H}
    (h : ∀ x ∈ rigid H v, Commute g x) : Silent g.val v := by
  apply silent_of_commutes H
  exact fun x hx hs => congrArg H.subtype (h ⟨x, hx⟩ hs).eq

/-- Keep a nonidentity element supported on a prescribed subtree inside
a finite-index subgroup of a finite-index subgroup. -/
theorem nested_rigid [H.FiniteIndex] (K : Subgroup H) [K.FiniteIndex] (v : List Bool) :
    ∃ x ∈ K, x ∈ rigid H v ∧ x.val ≠ 1 := by
  have := nested_index K
  obtain ⟨_, ⟨x, hx, rfl⟩, hs, hn⟩ := exists_rigid (K.map H.subtype) v
  exact ⟨x, hx, hs, hn⟩

private lemma noncommuting [H.FiniteIndex] (K : Subgroup H) [K.FiniteIndex] (v : List Bool) :
    ∃ x ∈ K, ∃ y ∈ K, x ∈ rigid H v ∧ y ∈ rigid H v ∧ ¬ Commute x y := by
  obtain ⟨x, hx, hs, hn⟩ := nested_rigid K v
  have hm : ∃ u, act x.val u ≠ u :=
    not_forall.mp fun he => hn (act_ext he)
  obtain ⟨u, hu⟩ := hm
  obtain ⟨y, hy, ht, he⟩ := nested_rigid K u
  refine ⟨x, hx, y, hy, hs, Supported.up ht (hs _ hu), fun hc => hu ?_⟩
  exact fixes_of_commute ht he (congrArg H.subtype hc.eq)

/-- A moved vertex supports a nonidentity element of the moving subgroup
if it is normalized by a finite-index subgroup of the finite-index ambient group. -/
theorem Stable.localize [H.FiniteIndex] [K.FiniteIndex] (hs : Stable K N)
    {g : H} (hg : g ∈ N) (hm : act g.val v ≠ v) :
    ∃ x ∈ N, x ∈ rigid H v ∧ x.val ≠ 1 := by
  obtain ⟨x, hx, y, hy, hr, ht, hn⟩ := noncommuting K v
  let z := g⁻¹ * x⁻¹ * g
  have hz : Supported z.val (act g.val v) := Supported.conj ((rigid H v).inv_mem hr) g.val
  have hc : Commute z y := commute_silent (hz.silent (apart_of_ne (act_length _ _) hm)) ht
  have hd : z * x ∈ N := by
    unfold z
    rw [mul_assoc, mul_assoc]
    exact N.mul_mem (N.inv_mem hg) (hs x hx _ hg)
  have he : x⁻¹ * y⁻¹ * x * y ∈ N := by
    have hh := N.mul_mem (N.inv_mem hd) (hs y hy _ hd)
    rw [mul_inv_rev, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ z⁻¹ y⁻¹,
      hc.inv_left.inv_right.eq] at hh
    convert hh using 1
    group
  have hm' := (rigid H v).mul_mem ((rigid H v).mul_mem
    ((rigid H v).mul_mem ((rigid H v).inv_mem hr) ((rigid H v).inv_mem ht)) hr) ht
  refine ⟨_, he, hm', fun h => hn ?_⟩
  have ht' : x⁻¹ * y⁻¹ * x * y = 1 := Subtype.ext h
  change x * y = y * x
  calc
    _ = y * x * (x⁻¹ * y⁻¹ * x * y) := by group
    _ = _ := by rw [ht', mul_one]

/-- Conjugates move the transported vertices in the right action. -/
theorem moves_conj {x : Γ} (h : act x v ≠ v) (g : Γ) :
    act (g⁻¹ * x * g) (act g v) ≠ act g v := by
  rw [act_mul, act_mul, undo]
  exact fun he => h (g.val.symm.injective he)

/-- Suppose `H` has finite index, `K` has finite index in `H`, and `K` normalizes `N` and has
full section at `v`. If `N` is active at `v`, every element of `H` centralizing `N` fixes the
subtree pointwise. -/
theorem Stable.silent [H.FiniteIndex] [K.FiniteIndex] (hs : Stable K N)
    (hf : FullSection (K.map H.subtype) v) (ha : Active N v)
    {g : H} (hc : ∀ x ∈ N, Commute g x) : Silent g.val v := by
  obtain ⟨x, hx, _, ⟨r, rfl⟩, hm⟩ := ha
  rintro _ ⟨t, rfl⟩
  by_contra hn
  obtain ⟨z, hz, _⟩ := transport (v := r ++ t) (w := t ++ r) (by simp [add_comm]) 1
  obtain ⟨_, ⟨k, hk, rfl⟩, he, hu⟩ := hf z
  have he' : act k.val ((v ++ r) ++ t) = (v ++ t) ++ r := by
    change act (H.subtype k) _ = _
    rw [List.append_assoc, act_append, he, hu, hz, List.append_assoc]
  have hh : act (k⁻¹ * x * k).val ((v ++ t) ++ r) ≠ (v ++ t) ++ r := by
    rw [← he']
    exact moves_conj (move_below hm (List.prefix_append _ _)) k.val
  obtain ⟨y, hy, ht, hne⟩ := hs.localize (hs k hk x hx) hh
  exact move_below hn (List.prefix_append _ r)
    (fixes_of_commute ht hne (congrArg H.subtype (hc _ hy).eq))

/-- Inside a finite-index subgroup `H`, suppose `K` has finite index in `H`, normalizes `N`, and
has full section at `v`. If `N` is active there, every subgroup commuting with `N` is inactive
there. -/
theorem Stable.excludes [H.FiniteIndex] [K.FiniteIndex] (hs : Stable K N)
    (hf : FullSection (K.map H.subtype) v) (ha : Active N v)
    {M : Subgroup H} (hc : ∀ x ∈ M, ∀ y ∈ N, Commute x y) : ¬ Active M v :=
  inactive_iff.mpr fun x hx => hs.silent hf ha (hc x hx)

end MathlibExt.GroupTheory.BinaryBranchShift

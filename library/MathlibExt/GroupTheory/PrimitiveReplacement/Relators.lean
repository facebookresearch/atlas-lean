/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.GroupTheory.PrimitiveReplacement.Separation
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Concentrating a normally generating tuple in simple quotients

For each slot choose a nonabelian finite simple group, with different orders for different
slots. We arrange that every surjection onto that group kills the other entries of the tuple.
We process **kernels**, not surjections: different maps with the same kernel impose the same
constraint and cannot be treated as independent.
-/

open Subgroup Function

namespace FreeGroup

variable {ι G S : Type*} [Group G] [Group S]

/-- Keeping one surviving entry fixed, prescribe the other images while retaining membership
in each of the previously treated subgroups. -/
private theorem adjust [IsSimpleGroup S] {f : G →* S} (hf : Surjective f)
    (hnc : ¬ IsMulCommutative S) {s : Set (Subgroup G)} (hs : s.Finite)
    (hsep : ∀ N ∈ s, N.Normal ∧ ¬ N ≤ f.ker)
    {r : ι → G} (hr : normalClosure (Set.range r) = ⊤) {j : ι} (hj : f (r j) ≠ 1)
    (v : ι → S) (hv : v j = f (r j)) :
    ∃ q : ι → G, normalClosure (Set.range q) = ⊤ ∧
      (∀ N ∈ s, ∀ k, r k ∈ N → q k ∈ N) ∧ ∀ k, f (q k) = v k := by
  classical
  let D := normalClosure {r j}
  have hD : ¬ D ≤ f.ker := fun h ↦ hj (MonoidHom.mem_ker.mp
    (h (subset_normalClosure (Set.mem_singleton _))))
  have him := map_sInf_eq_top_of_isSimpleGroup hf hnc (hs.insert D)
    (Set.forall_mem_insert.mpr ⟨⟨inferInstance, hD⟩, hsep⟩)
  rw [sInf_insert] at him
  have lift (k : ι) : ∃ u ∈ D ⊓ sInf s, (k = j → u = 1) ∧ f (r k * u) = v k := by
    by_cases hk : k = j
    · subst k
      exact ⟨1, one_mem _, fun _ ↦ rfl, by rw [mul_one, hv]⟩
    have hy : (f (r k))⁻¹ * v k ∈ (D ⊓ sInf s).map f := him ▸ mem_top _
    obtain ⟨u, hu, he⟩ := mem_map.mp hy
    exact ⟨u, hu, fun h ↦ (hk h).elim, by rw [_root_.map_mul, he, mul_inv_cancel_left]⟩
  choose u hu hj' he using lift
  let q := fun k ↦ r k * u k
  refine ⟨q, ?_, fun N hN k hk ↦ N.mul_mem hk (mem_sInf.mp (hu k).2 N hN), he⟩
  -- Recover the old tuple: the unchanged entry still normally generates all multipliers.
  let M := normalClosure (Set.range q)
  have hsub : D ≤ M := by
    apply normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    have heq : q j = r j := by simp [q, hj' j rfl]
    exact subset_normalClosure ⟨j, heq⟩
  apply top_unique
  rw [← hr]
  apply normalClosure_le_normal
  refine Set.range_subset_iff.mpr fun k ↦ ?_
  exact (M.mul_mem_cancel_right (hsub (hu k).1)).mp (subset_normalClosure ⟨k, rfl⟩)

private theorem ker_eq_of_le {T : Type*} [Group T] [IsSimpleGroup S]
    {g : G →* S} (hg : Surjective g) {f : G →* T} (hf : f.ker ≠ ⊤)
    (hle : g.ker ≤ f.ker) : f.ker = g.ker := by
  have : (f.ker.map g).Normal := Normal.map inferInstance g hg
  rcases Normal.eq_bot_or_eq_top (f.ker.map g) with h | h
  · exact le_antisymm ((Subgroup.map_eq_bot_iff _).mp h) hle
  · exact (hf (by rw [← comap_map_eq_self hle, h, comap_top])).elim

variable {A : ι → Type*} [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)]

private theorem concentrate (hnc : ∀ i, ¬ IsMulCommutative (A i))
    (hcard : Injective fun i ↦ Nat.card (A i))
    {s : Set (Subgroup G)} (hs : s.Finite)
    (hker : ∀ K ∈ s, ∃ i, ∃ f : G →* A i, Surjective f ∧ f.ker = K)
    (r₀ : ι → G) (h₀ : normalClosure (Set.range r₀) = ⊤) :
    ∃ r : ι → G, normalClosure (Set.range r) = ⊤ ∧
      ∀ i (f : G →* A i), Surjective f → f.ker ∈ s → ∀ k, k ≠ i → r k ∈ f.ker := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨r₀, h₀, fun _ _ _ h ↦ h.elim⟩
  | @insert K s hK hs ih =>
    obtain ⟨r, hr, hold⟩ := ih fun L hL ↦ hker L (Set.mem_insert_of_mem _ hL)
    obtain ⟨i, f, hf, rfl⟩ := hker K (Set.mem_insert _ _)
    have hproper : f.ker ≠ ⊤ := QuotientGroup.nontrivial_iff.mp
      (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv.nontrivial
    have hsep : ∀ L ∈ s, L.Normal ∧ ¬ L ≤ f.ker := by
      intro L hL
      obtain ⟨j, g, hg, rfl⟩ := hker L (Set.mem_insert_of_mem _ hL)
      exact ⟨inferInstance, fun h ↦ hK ((ker_eq_of_le hg hproper h).symm ▸ hL)⟩
    -- Copy a surviving image to every slot, then use slot i to clear all others.
    have hex : ∃ j, f (r j) ≠ 1 := by
      by_contra! h
      apply hproper
      apply top_unique
      rw [← hr]
      exact normalClosure_le_normal (Set.range_subset_iff.mpr fun k ↦ MonoidHom.mem_ker.mpr (h k))
    obtain ⟨j, hj⟩ := hex
    obtain ⟨p, hp, hkeep, him⟩ := adjust hf (hnc i) hs hsep hr hj (fun _ ↦ f (r j)) rfl
    have hi : f (p i) ≠ 1 := by rw [him]; exact hj
    obtain ⟨q, hq, hkeep', hval⟩ := adjust hf (hnc i) hs hsep hp hi
      (update (fun _ ↦ 1) i (f (p i))) (update_self ..)
    refine ⟨q, hq, ?_⟩
    intro l g hg hmem k hk
    rcases Set.mem_insert_iff.mp hmem with heq | hprev
    · have hli : l = i := by
        apply hcard
        change Nat.card (A l) = Nat.card (A i)
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hg).toEquiv,
          ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv, heq]
      rw [heq, MonoidHom.mem_ker, hval, update_of_ne (hli ▸ hk)]
    · exact hkeep' _ hprev k (hkeep _ hprev k (hold l g hg hprev k hk))

/-- Given finite nonabelian simple groups of distinct orders indexed by a finite set of
letters, the free group on those letters has a normally generating tuple such that every
surjection onto the group at `i` kills all entries except the one at `i`. -/
public theorem exists_normalGenerators_for_simple_quotients [Finite ι] (A : ι → Type*)
    [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)] [∀ i, Finite (A i)]
    (hnc : ∀ i, ¬ IsMulCommutative (A i)) (hcard : Injective fun i ↦ Nat.card (A i)) :
    ∃ r : ι → FreeGroup ι, normalClosure (Set.range r) = ⊤ ∧
      ∀ i (f : FreeGroup ι →* A i), Surjective f → ∀ k, k ≠ i → f (r k) = 1 := by
  let kernels (i : ι) := {K | ∃ f : FreeGroup ι →* A i, Surjective f ∧ f.ker = K}
  have hs : (⋃ i, kernels i).Finite := by
    apply Set.finite_iUnion
    intro i
    have : Finite (FreeGroup ι →* A i) := Finite.of_equiv (ι → A i) FreeGroup.lift
    apply (Set.finite_range (fun f : FreeGroup ι →* A i ↦ f.ker)).subset
    rintro K ⟨f, _, rfl⟩
    exact Set.mem_range_self f
  have h₀ : normalClosure (Set.range (of : ι → FreeGroup ι)) = ⊤ :=
    top_unique ((closure_range_of ι).symm.le.trans closure_le_normalClosure)
  obtain ⟨r, hr, h⟩ := concentrate hnc hcard hs (fun _ hK ↦ Set.mem_iUnion.mp hK) of h₀
  exact ⟨r, hr, fun i f hf k hk ↦ MonoidHom.mem_ker.mp
    (h i f hf (Set.mem_iUnion.mpr ⟨i, f, hf, rfl⟩) k hk)⟩

end FreeGroup

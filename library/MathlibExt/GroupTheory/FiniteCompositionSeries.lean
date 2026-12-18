/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Minimal
import Mathlib.Order.RelSeries

/-!
# Composition series of finite groups

Choose a maximal proper normal subgroup at each stage. Its quotient is simple by the
correspondence theorem, and strict descent terminates because the group is finite.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
  version 4.01, Chapter 6, p. 87.
-/

namespace Subgroup

private theorem exists_normal_simple_quotient (H : Type*) [Group H] [Finite H] [Nontrivial H] :
    ∃ N : Subgroup H, N ≠ ⊤ ∧ ∃ _ : N.Normal, IsSimpleGroup (H ⧸ N) := by
  obtain ⟨N, ⟨hN, hproper⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun K : Subgroup H ↦ K.Normal ∧ K ≠ ⊤) ⟨⊥, inferInstance, bot_ne_top⟩
  have := QuotientGroup.nontrivial_iff.mpr hproper
  refine ⟨N, hproper, hN, ⟨fun K hK ↦ ?_⟩⟩
  let q := QuotientGroup.mk' N
  have inj := Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  by_cases h : K.comap q = ⊤
  · exact Or.inr (inj (h.trans (Subgroup.comap_top q).symm))
  · have hle : N ≤ K.comap q := QuotientGroup.le_comap_mk' N K
    have heq := le_antisymm (hmax ⟨hK.comap q, h⟩ hle) hle
    exact Or.inl (inj (by simpa [q] using heq))

/-- **Existence of a composition series.** Every finite group admits a chain from the trivial
subgroup to the whole group in which each subgroup is normal in its successor and the quotient
is simple. The trivial group admits the chain of length zero.

Source: J. S. Milne, *Group Theory*, Chapter 6, p. 87. -/
public theorem exists_composition_series (G : Type*) [Group G] [Finite G] :
    ∃ (n : ℕ) (s : Fin (n + 1) → Subgroup G), s 0 = ⊥ ∧ s (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, s i.castSucc ≤ s i.succ ∧ ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
        IsSimpleGroup (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) := by
  let r : SetRel (Subgroup G) (Subgroup G) :=
    {p | p.1 ≤ p.2 ∧ ∃ _ : (p.1.subgroupOf p.2).Normal, IsSimpleGroup (p.2 ⧸ p.1.subgroupOf p.2)}
  have chain (H : Subgroup G) : ∃ s : RelSeries r, s.head = ⊥ ∧ s.last = H := by
    induction H using WellFoundedLT.induction with
    | ind H ih =>
      by_cases h : H = ⊥
      · exact ⟨.singleton r ⊥, rfl, h.symm⟩
      have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr h
      obtain ⟨N, hproper, hN, hs⟩ := exists_normal_simple_quotient H
      let K := N.map H.subtype
      have hKH : K < H := calc
        K < (⊤ : Subgroup H).map H.subtype := map_subtype_lt_map_subtype.mpr hproper.lt_top
        _ = H := by simp [Subgroup.map_top]
      obtain ⟨s, h0, hlast⟩ := ih K hKH
      have hback : K.subgroupOf H = N := comap_map_eq_self_of_injective Subtype.val_injective N
      have step : (s.last, H) ∈ r := by
        rw [hlast]
        exact ⟨hKH.le, hback ▸ ⟨hN, hs⟩⟩
      exact ⟨s.snoc H step, by simpa using h0, by simp⟩
  obtain ⟨s, h0, hn⟩ := chain ⊤
  exact ⟨s.length, s, h0, hn, s.step⟩

end Subgroup

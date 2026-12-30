/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.Limit
import Mathlib.Tactic

/-!
# Joins of centralizers

In a scheduled group, each nontrivial proper centralizer lies between
a block center and the corresponding block. Incomparable centralizers
in the same interval generate the block. Those in different intervals
generate the whole group. A proper block larger than its center yields
a failure of the modular law.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

variable {G : Type} [Group G] {M N A B : Subgroup G}

/-- Both a block and its center are centralizers in the ambient group.
The center is the centralizer of the block. -/
public theorem Block.centralizers (h : Block M) :
    (∃ X : Set G, M = Subgroup.centralizer X) ∧ Z M = Subgroup.centralizer (M : Set G) := by
  obtain ⟨a, ha, hn⟩ := h.center
  obtain ⟨hx, hc⟩ := mem_Z.mp ha
  refine ⟨⟨{a}, le_antisymm ?_ ?_⟩, inf_eq_right.mpr ?_⟩
  · intro x hxm
    exact Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; exact (hc x hxm).symm)
  · intro x hxc
    exact h.mal.comm hx hn (Subgroup.mem_centralizer_iff.mp hxc a rfl)
  · intro x hxc
    exact h.mal.comm hx hn (Subgroup.mem_centralizer_iff.mp hxc a hx)

namespace Scheduled

variable (h : Scheduled G)

include h in
private theorem interval (ha : ∃ X : Set G, A = Subgroup.centralizer X)
    (h₀ : A ≠ ⊥) (h₁ : A ≠ ⊤) :
    ∃ M : Subgroup G, Block M ∧ Z M ≤ A ∧ A ≤ M ∧
      ∃ X ⊆ (M : Set G), A = Subgroup.centralizer X := by
  obtain ⟨⟨a, hmem⟩, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h₀
  have hn : a ≠ 1 := fun e ↦ hne (Subtype.ext e)
  obtain ⟨M, hm, hx⟩ := h.cover hn
  obtain ⟨X, he⟩ := ha
  rw [he] at hmem h₁ ⊢
  have hs : X ⊆ (M : Set G) := fun x h' ↦
    hm.mal.comm hx hn (Subgroup.mem_centralizer_iff.mp hmem x h').symm
  obtain ⟨x, hxx, hx1⟩ : ∃ x ∈ X, x ≠ 1 := by
    by_contra! hc
    exact h₁ (Subgroup.centralizer_eq_top_iff_subset.mpr fun y hy ↦
      (hc y hy).symm ▸ (Subgroup.center G).one_mem)
  refine ⟨M, hm, ?_, ?_, X, hs, rfl⟩
  · exact fun c hc ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ (mem_Z.mp hc).2 y (hs hy)
  · exact fun y hy ↦ hm.mal.comm (hs hxx) hx1 (Subgroup.mem_centralizer_iff.mp hy x hxx)

include h in
/-- In a scheduled group the subgroup join of any two centralizers is a centralizer. -/
public theorem join (ha : ∃ X : Set G, A = Subgroup.centralizer X)
    (hb : ∃ Y : Set G, B = Subgroup.centralizer Y) :
    ∃ X : Set G, A ⊔ B = Subgroup.centralizer X := by
  by_cases hab : A ≤ B
  · rwa [sup_eq_right.mpr hab]
  by_cases hba : B ≤ A
  · rwa [sup_eq_left.mpr hba]
  obtain ⟨M, hm, hza, ham, _⟩ :=
    h.interval ha (by rintro rfl; exact hab bot_le) (by rintro rfl; exact hba le_top)
  obtain ⟨N, hn, hzb, hbn, Y, hy, he⟩ :=
    h.interval hb (by rintro rfl; exact hba bot_le) (by rintro rfl; exact hab le_top)
  by_cases hd : M = N
  · subst N
    obtain ⟨a, haa, hab'⟩ := Set.not_subset.mp (show ¬ (A : Set G) ⊆ B from hab)
    obtain ⟨b, hbb, hba'⟩ := Set.not_subset.mp (show ¬ (B : Set G) ⊆ A from hba)
    have hnc : a * b ≠ b * a := by
      intro hc
      apply hab'
      rw [he]
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy'
      by_contra hne
      have hyb := Subgroup.mem_centralizer_iff.mp (he ▸ hbb : b ∈ Subgroup.centralizer Y) y hy'
      exact hba' (hza (hm.full.two (hy hy') (ham haa) hne (hbn hbb) hyb hc))
    have hs : A ⊔ B = M := le_antisymm (sup_le ham hbn)
      (hm.full _ (hza.trans le_sup_left) _ (ham haa) _ (hbn hbb) hnc
        ((show A ≤ A ⊔ B from le_sup_left) haa) ((show B ≤ A ⊔ B from le_sup_right) hbb))
    rw [hs]
    exact hm.centralizers.1
  · have ht := (h.generate hm hn hd).symm.le.trans (sup_le_sup hza hzb)
    exact ⟨∅, (top_unique ht).trans
      (Subgroup.centralizer_eq_top_iff_subset.mpr (Set.empty_subset _)).symm⟩

include h in
/-- For distinct blocks `M` and `N` of a scheduled group, if `M` is larger
than its center, the modular identity fails for `Z M`, `Z N`, and `M`. -/
public theorem failure (hm : Block M) (hn : Block N) (hd : M ≠ N) (hc : Z M ≠ M) :
    (Z M ⊔ Z N) ⊓ M ≠ Z M ⊔ (Z N ⊓ M) := by
  have hb : Z N ⊓ M = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    by_contra hne
    exact hd (hm.unique hn hx.2 (mem_Z.mp hx.1).1 hne)
  rw [h.generate hm hn hd, top_inf_eq, hb, sup_bot_eq]
  exact hc.symm

end Scheduled

end MathlibExt.GroupTheory.CentralizerBlocks

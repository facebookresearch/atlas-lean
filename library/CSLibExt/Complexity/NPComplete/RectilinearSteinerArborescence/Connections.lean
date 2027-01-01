/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Contact
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Glue

/-!
# Extending the checked neighborhood of a square

An extension keeps the sites and holes near the square. Any violation of the support
condition in the full footprint must already have both absent parents in the checked
part. This property is preserved by joining two extensions whose only possible contacts
lie in the neighborhood.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint

/-- Both coordinates have absolute value at most twelve. -/
def Small (z : Site) : Prop := z.1.natAbs ≤ 12 ∧ z.2.natAbs ≤ 12

/-- The full footprint contains its holes among its sites and includes the smaller footprint's
holes. Its central sites and holes occur in the smaller footprint. Distinctness of sites lifts
to the full footprint. If a point outside the full hole list has two predecessor holes, both
already occur in the smaller hole list. -/
structure Extends (F C : Footprint) : Prop where
  included : F.Included
  sub : C.holes ⊆ F.holes
  sites : ∀ z ∈ F.sites, Small z → z ∈ C.sites
  holes : ∀ z ∈ F.holes, Small z → z ∈ C.holes
  nodup : C.sites.Nodup → F.sites.Nodup
  support : ∀ z, left z ∈ F.holes → below z ∈ F.holes →
    z ∈ F.holes ∨ (left z ∈ C.holes ∧ below z ∈ C.holes)

/-- Any pair of sites from the two footprints differing by at most one in each coordinate lies
entirely in the central square. -/
def Apart (F G : Footprint) := ∀ p ∈ F.sites, ∀ q ∈ G.sites,
  Near p q → Small p ∧ Small q

variable {F G C D : Footprint}

/-- A footprint containing its own holes among its sites extends itself. -/
theorem Extends.refl (h : F.Included) : Extends F F := by
  exact ⟨h, fun _ hm => hm, fun _ hm _ => hm, fun _ hm _ => hm,
    fun hd => hd, fun _ hl hb => .inr ⟨hl, hb⟩⟩

/-- If `F` extends `C`, `G` extends `D`, and `F` and `G` are apart, their join extends the join
of `C` and `D`. -/
theorem Extends.join (hf : Extends F C) (hg : Extends G D) (ha : Apart F G) :
    Extends (F.join G) (C.join D) := by
  refine ⟨join_included hf.included hg.included, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact List.mem_append.mpr ((List.mem_append.mp hz).imp (fun h => hf.sub h) (fun h => hg.sub h))
  · intro z hz hs
    exact List.mem_append.mpr ((List.mem_append.mp hz).imp (fun h => hf.sites z h hs)
      (fun h => hg.sites z h hs))
  · intro z hz hs
    exact List.mem_append.mpr ((List.mem_append.mp hz).imp (fun h => hf.holes z h hs)
      (fun h => hg.holes z h hs))
  · intro hd
    obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append'.mp hd
    refine List.nodup_append'.mpr ⟨hf.nodup h₁, hg.nodup h₂, ?_⟩
    intro z hz hz'
    have hs := (ha z hz z hz' (by simp [Near])).1
    exact h₃ (hf.sites z hz hs) (hg.sites z hz' hs)
  · intro z hl hb
    have hn : Near (left z) (below z) := by simp [Near, left, below]
    have hn' : Near (below z) (left z) := by simp [Near, left, below]
    rcases List.mem_append.mp hl with hf₁ | hg₁ <;> rcases List.mem_append.mp hb with hf₂ | hg₂
    · exact (hf.support z hf₁ hf₂).imp (List.mem_append_left _) fun h =>
        ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2⟩
    · have hs := ha _ (hf.included hf₁) _ (hg.included hg₂) hn
      exact .inr ⟨List.mem_append_left _ (hf.holes _ hf₁ hs.1),
        List.mem_append_right _ (hg.holes _ hg₂ hs.2)⟩
    · have hs := ha _ (hf.included hf₂) _ (hg.included hg₁) hn'
      exact .inr ⟨List.mem_append_right _ (hg.holes _ hg₁ hs.2),
        List.mem_append_left _ (hf.holes _ hf₂ hs.1)⟩
    · exact (hg.support z hg₁ hg₂).imp (List.mem_append_right _) fun h =>
        ⟨List.mem_append_right _ h.1, List.mem_append_right _ h.2⟩

/-- If `F` extends a sound footprint `C`, then `F` is sound. -/
theorem Extends.sound (h : Extends F C) (hc : C.Sound) : F.Sound := by
  refine ⟨h.nodup hc.1, fun z hl hb => ?_⟩
  exact (h.support z hl hb).elim id fun h' => h.sub (hc.2 z h'.1 h'.2)

/-- If all near pairs from `F` and `G` are central, the same holds in the opposite order. -/
theorem Apart.symm (h : Apart F G) : Apart G F := by
  intro p hp q hq hn
  exact (h q hq p hp (by unfold Near at hn ⊢; omega)).symm

/-- If both `F` and `G` are apart from `C`, their join is apart from `C`. -/
theorem Apart.join_left (h : Apart F C) (h' : Apart G C) : Apart (F.join G) C := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (h' p)

/-- If `F` is apart from both `C` and `D`, it is apart from their join. -/
theorem Apart.join_right (h : Apart F C) (h' : Apart F D) : Apart F (C.join D) := by
  exact (h.symm.join_left h'.symm).symm

/-- If every site of `F` satisfies `|x + 2y| ≤ 10` and every site of `G` satisfies `|2x + y| ≤
10`, then `F` and `G` are apart. -/
theorem apart_cross (hf : ∀ z ∈ F.sites, (z.1 + 2 * z.2).natAbs ≤ 10)
    (hg : ∀ z ∈ G.sites, (2 * z.1 + z.2).natAbs ≤ 10) : Apart F G := by
  intro p hp q hq hn
  have h₁ := hf p hp
  have h₂ := hg q hq
  unfold Near at hn
  unfold Small
  omega

/-- If both coordinates of every site of `F` have absolute value at most four, `F` is apart from
any footprint. -/
theorem apart_center (hf : ∀ z ∈ F.sites, z.1.natAbs ≤ 4 ∧ z.2.natAbs ≤ 4) : Apart F G := by
  intro p hp q _ hn
  have h := hf p hp
  unfold Near at hn
  unfold Small
  omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

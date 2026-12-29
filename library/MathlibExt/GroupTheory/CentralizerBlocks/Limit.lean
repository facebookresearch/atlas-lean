/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.Schedule
import Mathlib.Tactic

/-!
# Blocks in a scheduled group

Two nonidentity elements belong together if they have a common
nonidentity commuter. Any finite number of such witnesses can be included
when scheduling a triple. This yields subgroups with malnormality tested
on a prescribed finite set. To pass centers to the limit in a nonabelian
subgroup, include a noncommuting pair in that set.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

variable {G : Type} [Group G]

namespace Scheduled

private def Related (u x : G) : Prop :=
  ∃ a : G, a ≠ 1 ∧ u * a = a * u ∧ x * a = a * x

private lemma together {M : Subgroup G} (hm : Shape M) {u x : G}
    (hu : u ∈ M) (hx : x ∈ M) : Related u x := by
  obtain ⟨a, ha, hn⟩ := hm.center
  have hc := (mem_Z.mp ha).2
  exact ⟨a, hn, hc _ hu, hc _ hx⟩

private structure Piece (u : G) (s : Set G) (M : Subgroup G) : Prop where
  shape : Shape M
  mem : u ∈ M
  test : ∀ g ∈ s, ∀ x : G, x ≠ 1 → x ∈ M → g * x * g⁻¹ ∈ M → g ∈ M
  hit : ∀ x ∈ s, Related u x → x ∈ M

private noncomputable def witness (u x : G) : G :=
  Classical.epsilon fun a ↦ a ≠ 1 ∧ u * a = a * u ∧ x * a = a * x

private lemma piece {H : Type} [Group H] {f : H →* G} (hf : Function.Injective f)
    {M : Subgroup H} (hm : Block M) {u : G} (hu : u ≠ 1) (hx : u ∈ M.map f)
    {s : Set G} (hs : s ⊆ f.range) (hw : witness u '' s ⊆ f.range) :
    Piece u s (M.map f) := by
  have test : ∀ g ∈ f.range, ∀ x : G, x ≠ 1 → x ∈ M.map f →
      g * x * g⁻¹ ∈ M.map f → g ∈ M.map f := by
    rintro _ ⟨g, rfl⟩ _ hn ⟨x, hxm, rfl⟩ ⟨b, hb, he⟩
    rw [← map_inv, ← map_mul, ← map_mul] at he
    exact ⟨g, hm.mal g x (fun e ↦ hn (by rw [e, map_one])) hxm (hf he ▸ hb), rfl⟩
  refine ⟨hm.toShape.map hf, hx, fun g hg ↦ test g (hs hg), ?_⟩
  intro x hxs hr
  obtain ⟨ha, ha1, ha2⟩ : witness u x ≠ 1 ∧ u * witness u x = witness u x * u ∧
      x * witness u x = witness u x * x := Classical.epsilon_spec hr
  have hm' := test _ (hw ⟨x, hxs, rfl⟩) u hu hx (by rwa [← ha1, mul_inv_cancel_right])
  exact test x (hs hxs) _ ha hm' (by rwa [ha2, mul_inv_cancel_right])

variable (h : Scheduled G) {u v : G} (hu : u ≠ 1) (hv : v ≠ 1)

include h hu hv in
private theorem pair (z : G) {s : Set G} (hs : s.Finite) :
    ∃ M N : Subgroup G, Piece u s M ∧ Piece v s N ∧ (M = N ∨ z ∈ Z M ⊔ Z N) := by
  obtain ⟨H, g, f, M, N, hi, ht, hm, hn, hx, hy, hz⟩ :=
    h u v z hu hv _ (hs.union ((hs.image (witness u)).union (hs.image (witness v))))
  refine ⟨_, _, piece hi hm hu hx (fun _ a ↦ ht (.inl a)) (fun _ a ↦ ht (.inr (.inl a))),
    piece hi hn hv hy (fun _ a ↦ ht (.inl a)) (fun _ a ↦ ht (.inr (.inr a))), ?_⟩
  rcases hz with rfl | hz
  · exact Or.inl rfl
  rw [Subgroup.map_sup] at hz
  exact Or.inr ((sup_le_sup (map_Z f M) (map_Z f N)) hz)

include h hu in
private theorem single {s : Set G} (hs : s.Finite) : ∃ M : Subgroup G, Piece u s M := by
  obtain ⟨M, _, hm, _⟩ := pair h hu hu 1 hs
  exact ⟨M, hm⟩

private def hull (h : Scheduled G) (hu : u ≠ 1) : Subgroup G where
  carrier := {x | Related u x}
  one_mem' := ⟨u, hu, rfl, by simp⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨M, hm⟩ := single h hu (show ({x, y} : Set G).Finite by simp)
    exact together hm.shape hm.mem
      (M.mul_mem (hm.hit x (by simp) hx) (hm.hit y (by simp) hy))
  inv_mem' := by
    intro x hx
    obtain ⟨M, hm⟩ := single h hu (Set.finite_singleton x)
    exact together hm.shape hm.mem (M.inv_mem (hm.hit x rfl hx))

private lemma member : u ∈ hull h hu := ⟨u, hu, rfl, rfl⟩

private lemma sub {s : Set G} {M : Subgroup G} (hm : Piece u s M) : M ≤ hull h hu :=
  fun _ hx ↦ together hm.shape hm.mem hx

private theorem mal : Malnormal (hull h hu) := by
  intro g x hn hx hy
  obtain ⟨M, hm⟩ := single h hu (show ({g, x, g * x * g⁻¹} : Set G).Finite by simp)
  exact sub h hu hm (hm.test g (by simp) x hn (hm.hit x (by simp) hx)
    (hm.hit _ (by simp) hy))

-- A finite set suffices to certify that the center of any such piece
-- is also central in the hull.
private theorem stable : ∃ s : Set G, s.Finite ∧
    ∀ t : Set G, s ⊆ t → ∀ M : Subgroup G, Piece u t M → Z M ≤ Z (hull h hu) := by
  by_cases hc : ∀ x ∈ hull h hu, ∀ y ∈ hull h hu, x * y = y * x
  · refine ⟨∅, Set.finite_empty, fun _ _ _ hm c hcm ↦ ?_⟩
    have ha := sub h hu hm (mem_Z.mp hcm).1
    exact mem_Z.mpr ⟨ha, fun x hx ↦ hc _ hx _ ha⟩
  push Not at hc
  obtain ⟨x, hx, y, hy, hn⟩ := hc
  refine ⟨{x, y}, by simp, ?_⟩
  intro t ht M hm c hcm
  have ha := sub h hu hm (mem_Z.mp hcm).1
  refine mem_Z.mpr ⟨ha, ?_⟩
  intro d hd
  obtain ⟨N, hN⟩ := single h hu (show ({x, y, c, d} : Set G).Finite by simp)
  have he := hN.shape.full.two (hN.hit x (by simp) hx) (hN.hit y (by simp) hy)
    hn (hN.hit c (by simp) ha) ((mem_Z.mp hcm).2 _ (hm.hit x (ht (by simp)) hx))
    ((mem_Z.mp hcm).2 _ (hm.hit y (ht (by simp)) hy))
  exact (mem_Z.mp he).2 d (hN.hit d (by simp) hd)

private theorem block : Block (hull h hu) := by
  obtain ⟨s, hs, keep⟩ := stable h hu
  obtain ⟨M, hm⟩ := single h hu hs
  obtain ⟨c, hc, hn⟩ := hm.shape.center
  refine ⟨⟨⟨c, keep s Set.Subset.rfl M hm hc, hn⟩, ?_⟩, mal h hu⟩
  intro A ha x hx y hy hne hax hay z hz
  obtain ⟨N, hn⟩ := single h hu (((hs.insert z).insert y).insert x)
  have hl : s ⊆ insert x (insert y (insert z s)) := by
    intro a ha
    simp [ha]
  exact hn.shape.full A ((keep _ hl N hn).trans ha) _ (hn.hit x (by simp) hx)
    _ (hn.hit y (by simp) hy) hne hax hay (hn.hit z (by simp) hz)

include h hu in
/-- In a scheduled group every nonidentity element belongs to a block. -/
public theorem cover : ∃ M : Subgroup G, Block M ∧ u ∈ M :=
  ⟨hull h hu, block h hu, member h hu⟩

include h in
/-- In a scheduled group the centers of any two distinct blocks generate the group. -/
public theorem generate {A B : Subgroup G} (ha : Block A) (hb : Block B) (hd : A ≠ B) :
    Z A ⊔ Z B = ⊤ := by
  obtain ⟨x, hx, hne⟩ := ha.center
  obtain ⟨y, hy, hne'⟩ := hb.center
  have ea := ha.unique (block h hne) (mem_Z.mp hx).1 (member h hne) hne
  have eb := hb.unique (block h hne') (mem_Z.mp hy).1 (member h hne') hne'
  obtain ⟨s, hs, ks⟩ := stable h hne
  obtain ⟨t, ht, kt⟩ := stable h hne'
  apply top_unique
  intro z _
  obtain ⟨M, N, hm, hn, e | hz⟩ := pair h hne hne' z (hs.union ht)
  · subst N
    have hy' := sub h hne hm hn.mem
    rw [← ea] at hy'
    exact (hd (ha.unique hb hy' (mem_Z.mp hy).1 hne')).elim
  rw [ea, eb]
  exact (sup_le_sup (ks _ Set.subset_union_left M hm) (kt _ Set.subset_union_right N hn)) hz

end Scheduled

end MathlibExt.GroupTheory.CentralizerBlocks

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.CaseOneFamily

/-!
# Clean vertices of clusters

A vertex of a cluster is clean when no edge of `T#` separating two of the cluster's leaves below
it separates two leaves of another cluster. Leaves are clean, cleanness passes down, and an
unclean vertex has an overlap pair strictly below it.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

section defs

variable (T₀ T₁ : UTree X)

/- The leaves of the cluster rooted at `c` below `w`. -/
noncomputable def piece (c w : List Bool) : Finset X := cladeOf T₀ (Scl ℓ M T₀ c) w

/- A vertex of the tree of the cluster rooted at `c`. -/
def InCl (c w : List Bool) : Prop :=
  c ∈ CR ℓ M T₀ ∧ c <+: w ∧ (piece ℓ M T₀ c w).Nonempty

/- A clean vertex of the cluster rooted at `c`. -/
def CleanV (c w : List Bool) : Prop :=
  ∀ e, Sep₁ T₁ e (piece ℓ M T₀ c w) → ∀ c' ∈ CR ℓ M T₀, c' ≠ c → ¬Sep₁ T₁ e (Scl ℓ M T₀ c')

end defs

variable {T₀ T₁ : UTree X}

theorem piece_sub (c w : List Bool) : piece ℓ M T₀ c w ⊆ Scl ℓ M T₀ c := Finset.filter_subset _ _

theorem mem_piece {c w : List Bool} {x : X} :
    x ∈ piece ℓ M T₀ c w ↔ x ∈ Scl ℓ M T₀ c ∧ w <+: uaddr T₀ x := by
  simp [piece, cladeOf]

theorem piece_mono {c w w' : List Bool} (h : w <+: w') :
    piece ℓ M T₀ c w' ⊆ piece ℓ M T₀ c w := fun x hx => by
  rw [mem_piece] at hx ⊢; exact ⟨hx.1, h.trans hx.2⟩

/- Cleanness passes down. -/
theorem CleanV.mono {c w w' : List Bool} (h : CleanV ℓ M T₀ T₁ c w) (hw : w <+: w') :
    CleanV ℓ M T₀ T₁ c w' := fun e he => h e (he.mono (piece_mono ℓ M hw))

/- A clean vertex gives a clean leaf set. -/
theorem CleanV.piece {c w : List Bool} (hc : c ∈ CR ℓ M T₀) (h : CleanV ℓ M T₀ T₁ c w)
    {S : Finset X} (hS : S ⊆ piece ℓ M T₀ c w) : CleanPiece ℓ M T₀ T₁ S :=
  ⟨c, hc, hS.trans (piece_sub ℓ M c w), fun e he c' hc' hne => h e (he.mono hS) c' hc' hne⟩

variable (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)
  (hnd₀ : T₀.labels.Nodup)

include hL₀ in
/- The leaf of a cluster is clean. -/
theorem cleanV_leaf {c : List Bool} {x : X} : CleanV ℓ M T₀ T₁ c (uaddr T₀ x) := by
  intro e ⟨a, ha, a', ha', h1, h2⟩
  have hp : ∀ {b : X}, b ∈ piece ℓ M T₀ c (uaddr T₀ x) → b = x := fun hb => by
    have := ((mem_piece ℓ M).mp hb).2
    exact uaddr_inj (hL₀ _) (hL₀ _) (eq_of_leaf_prefix (usub_uaddr (hL₀ x)) this
      (by rw [usub_uaddr (hL₀ _)]; rfl))
  rw [hp ha, ← hp ha'] at h1
  exact absurd h1 h2

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ in
/- **An unclean vertex has an overlap pair strictly below it.** -/
theorem opair_below (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {c u : List Bool} (hc : c ∈ CR ℓ M T₀) (h : ¬CleanV ℓ M T₀ T₁ c u) :
    ∃ v, u <+: v ∧ u ≠ v ∧ (c, v) ∈ Opairs ℓ M T₀ T₁ := by
  classical
  simp only [CleanV, not_forall, not_not] at h
  obtain ⟨f, ⟨x, hx, x', hx', hfx, hfx'⟩, c', hc', hne, hsep⟩ := h
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
  have hxS := piece_sub ℓ M _ u hx
  have hx'S := piece_sub ℓ M _ u hx'
  obtain ⟨v, ⟨y, hy, hyv⟩, ⟨y', hy', hy'v⟩, hR⟩ := realize hpos₀ hpos₁ hL₀ hL₁
    (scl_match ℓ M hL₀ hnd₀ hℓ hMM a) hxS hx'S hfx hfx'
  have hne1 : (cladeOf T₀ (Scl ℓ M T₀ (croot ℓ M T₀ a)) v).Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨hy, hyv⟩⟩
  have hne2 : cladeOf T₀ (Scl ℓ M T₀ (croot ℓ M T₀ a)) v ≠ Scl ℓ M T₀ (croot ℓ M T₀ a) := by
    intro h; rw [← h] at hy'; exact hy'v (Finset.mem_filter.mp hy').2
  -- the realizing vertex lies strictly below `u`
  have hsplit : ¬(v <+: uaddr T₀ x ↔ v <+: uaddr T₀ x') := fun hh =>
    ((hR x hxS x' hx'S).mp hh |>.mp hfx |> hfx')
  have hux := ((mem_piece ℓ M).mp hx).2
  have hux' := ((mem_piece ℓ M).mp hx').2
  have hvbelow : u <+: v ∧ u ≠ v := by
    have side : ∀ {b b' : X}, u <+: uaddr T₀ b → u <+: uaddr T₀ b' → v <+: uaddr T₀ b →
        ¬v <+: uaddr T₀ b' → u <+: v ∧ u ≠ v := by
      intro b b' hb hb' h1 h2
      rcases prefix_or_prefix hb h1 with k | k
      · exact ⟨k, fun he => h2 (he ▸ hb')⟩
      · exact absurd (k.trans hb') h2
    by_cases h1 : v <+: uaddr T₀ x
    · exact side hux hux' h1 fun h2 => hsplit ⟨fun _ => h2, fun _ => h1⟩
    · have h2 : v <+: uaddr T₀ x' := by
        by_contra h2; exact hsplit ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      exact side hux' hux h2 h1
  obtain ⟨v', hC, hR', hcl⟩ := exists_canon hR hne1 hne2
  -- the canonical vertex extends `v`
  have hvv' : v <+: v' := by
    have hv' := hC.2.2
    have hL : ((cladeOf T₀ (Scl ℓ M T₀ (croot ℓ M T₀ a)) v').toList.map (uaddr T₀)) ≠ [] := by
      obtain ⟨z, hz⟩ := hC.1
      intro h0
      have : uaddr T₀ z ∈ (cladeOf T₀ (Scl ℓ M T₀ (croot ℓ M T₀ a)) v').toList.map (uaddr T₀) :=
        List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩
      rw [h0] at this; simp at this
    rw [hv']
    refine (prefix_lcpL hL).mpr fun z hz => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    rw [Finset.mem_toList, hcl] at hb
    exact (Finset.mem_filter.mp hb).2
  refine ⟨v', hvbelow.1.trans hvv', fun he => ?_, ?_⟩
  · rw [← he] at hvv'
    exact hvbelow.2 (hvbelow.1.eq_of_length (le_antisymm hvbelow.1.length_le hvv'.length_le))
  · simp only [Opairs, Finset.mem_filter, Finset.mem_product]
    obtain ⟨z, hz⟩ := hC.1
    have hz' := Finset.mem_filter.mp hz
    exact ⟨⟨hc, mem_vset (hL₀ z) hz'.2⟩, hC, f, hR', c', hc', hne, hsep⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted

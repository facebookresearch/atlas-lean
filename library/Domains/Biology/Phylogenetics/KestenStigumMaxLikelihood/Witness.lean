/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.CleanVert

/-!
# Witnesses near clean vertices

Below a clean vertex of a cluster, within `2ℓ + 1` levels, lies a vertex that is a candidate for a
clean leaf set containing the pruned subtree below it: a leaf, or a binary vertex on an
`ℓ`-level below a child of a binary clean vertex.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]
variable {T₀ T₁ : UTree X} (hL₀ : ∀ x : X, x ∈ T₀.labels) (hnd₀ : T₀.labels.Nodup)

include hL₀ hnd₀ in
/- The pruned subtree at a vertex of a cluster holds exactly the cluster's leaves below it. -/
theorem gpA_inCl (hℓ : 1 ≤ ℓ) {c w : List Bool} (h : InCl ℓ M T₀ c w) :
    ∃ W, gpA ℓ M T₀ w = some W ∧ W.labels.toFinset = piece ℓ M T₀ c w := by
  obtain ⟨hc, hcw, ⟨x, hx⟩⟩ := h
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨P, hP, hPl, -⟩ := clLeaves_spec ℓ M hL₀ a
  have hScl : Scl ℓ M T₀ (croot ℓ M T₀ a) = P.labels.toFinset := by
    rw [scl_croot ℓ M hL₀ hnd₀ hℓ, hPl]
  obtain ⟨s, rfl⟩ := hcw
  have hxP : x ∈ P.labels := by
    rw [← List.mem_toFinset, ← hScl]; exact ((mem_piece ℓ M).mp hx).1
  obtain ⟨W, hW, -, hWP⟩ := gpA_desc ℓ M hℓ hnd₀ s hP hxP ((mem_piece ℓ M).mp hx).2
  refine ⟨W, hW, ?_⟩
  ext y
  rw [List.mem_toFinset, mem_piece, hScl, List.mem_toFinset]
  constructor
  · intro hy; exact ⟨hWP y hy, (gpA_labels_below ℓ M hnd₀ hW hy).2⟩
  · rintro ⟨hy, hyw⟩
    obtain ⟨W', hW', hyW', -⟩ := gpA_desc ℓ M hℓ hnd₀ s hP hy hyw
    rw [hW] at hW'; cases hW'; exact hyW'

/- A pruned subtree on an `ℓ`-level is not unary. -/
theorem gpA_not_unary (hℓ : 2 ≤ ℓ) {T : UTree X} {w : List Bool} {a : ℝ} {s : RTreeU X}
    (h : gpA ℓ M T w = some (.unary a s)) : offs ℓ w.length ≠ ℓ := by
  intro ho
  obtain ⟨t, ht, hg⟩ : ∃ t, usub T w = some t ∧ gp ℓ M (offs ℓ w.length) t = some (.unary a s) := by
    simp only [gpA] at h
    rcases ht : usub T w with _ | t
    · rw [ht] at h; simp at h
    · rw [ht] at h; exact ⟨t, rfl, h⟩
  have hD := denseOff_gp hg
  rw [ho] at hD
  have h1 := hD.1 rfl
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [cnt] at h1
  have h2 := cnt_le_pow s m
  have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have h4 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h5 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

include hL₀ in
/- A vertex of a cluster at a leaf of `T⁰` is that leaf's address. -/
theorem inCl_leaf {c u : List Bool} (h : InCl ℓ M T₀ c u) {x : X}
    (hu : usub T₀ u = some (.leaf x)) : u = uaddr T₀ x ∧ x ∈ piece ℓ M T₀ c u := by
  obtain ⟨-, -, ⟨y, hy⟩⟩ := h
  have hyu := ((mem_piece ℓ M).mp hy).2
  have e := eq_of_leaf_prefix hu hyu (by rw [usub_uaddr (hL₀ y)]; rfl)
  have hxy : x = y := by
    rw [← e, usub_uaddr (hL₀ y)] at hu; exact (RTree.leaf.inj (Option.some.inj hu)).symm
  subst hxy
  exact ⟨e.symm, hy⟩

/- A vertex of a cluster not at a leaf of `T⁰` has a child in the cluster toward each of its
leaves. -/
theorem inCl_child {c u : List Bool} (h : InCl ℓ M T₀ c u) {x : X}
    (hx : x ∈ piece ℓ M T₀ c u) (hne : u ≠ uaddr T₀ x) :
    ∃ b : Bool, InCl ℓ M T₀ c (u ++ [b]) ∧ x ∈ piece ℓ M T₀ c (u ++ [b]) := by
  have hux := ((mem_piece ℓ M).mp hx).2
  obtain ⟨b, hb⟩ := exists_child_prefix hux hne
  have hx' : x ∈ piece ℓ M T₀ c (u ++ [b]) := (mem_piece ℓ M).mpr ⟨((mem_piece ℓ M).mp hx).1, hb⟩
  exact ⟨b, ⟨h.1, h.2.1.trans (List.prefix_append _ _), ⟨x, hx'⟩⟩, hx'⟩

/- **Down to an `ℓ`-level**: below a vertex of a cluster, within `ℓ` levels, lies a vertex of the
cluster that is a leaf or on an `ℓ`-level. -/
theorem down_to_level (hℓ : 1 ≤ ℓ) :
    ∀ n : ℕ, ∀ {c u : List Bool}, offs ℓ u.length = n → InCl ℓ M T₀ c u →
      ∃ w, u <+: w ∧ w.length ≤ u.length + n ∧ InCl ℓ M T₀ c w ∧
        ((∃ x, w = uaddr T₀ x ∧ x ∈ piece ℓ M T₀ c w) ∨ offs ℓ w.length = ℓ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c u hn hu
    have hoff : 1 ≤ offs ℓ u.length ∧ offs ℓ u.length ≤ ℓ := by
      unfold offs; have := Nat.mod_lt u.length (by omega : 0 < ℓ); omega
    by_cases hnl : n = ℓ
    · exact ⟨u, List.prefix_refl _, by omega, hu, Or.inr (hn.trans hnl)⟩
    obtain ⟨x, hx⟩ := hu.2.2
    by_cases hleaf : u = uaddr T₀ x
    · exact ⟨u, List.prefix_refl _, by omega, hu, Or.inl ⟨x, hleaf, hx⟩⟩
    obtain ⟨b, hb, -⟩ := inCl_child ℓ M hu hx hleaf
    have hn' : offs ℓ (u ++ [b]).length = nextR ℓ n := by
      rw [List.length_append, List.length_singleton, offs_succ hℓ, hn]
    by_cases h1 : n = 1
    · have : nextR ℓ n = ℓ := by unfold nextR; simp [h1]
      exact ⟨u ++ [b], List.prefix_append _ _, by simp; omega, hb, Or.inr (hn'.trans this)⟩
    · have : nextR ℓ n = n - 1 := by unfold nextR; simp [h1]
      obtain ⟨w, hw, hwl, hwc, hwo⟩ := ih (n - 1) (by omega) (hn'.trans this) hb
      exact ⟨w, (List.prefix_append _ _).trans hw, by simp at hwl; omega, hwc, hwo⟩

variable (T₀ T₁) in
/- A **witness** at `y` for the cluster rooted at `c`: a clean leaf set of the cluster for which
`y` is a candidate with image `y₁`, holding the pruned subtree `Y` at `y`, whose image lies on the
side of every edge of `T#` shared by two leaves below `y`. -/
def IsWit (c y : List Bool) (S : Finset X) (y₁ : List Bool) (Y : RTreeU X) : Prop :=
  S ⊆ Scl ℓ M T₀ c ∧ CleanPiece ℓ M T₀ T₁ S ∧ Cand T₀ T₁ S y y₁ ∧ gpA ℓ M T₀ y = some Y ∧
    (∀ x ∈ Y.labels, x ∈ S) ∧ Shape T₀ T₁ S Y y y₁ ∧
    ∃ a1 ∈ piece ℓ M T₀ c y, ∃ a2 ∈ piece ℓ M T₀ c y, ∀ e,
      (e ∈ ancE (uaddr T₁ a1) ↔ e ∈ ancE (uaddr T₁ a2)) → (e ∈ ancE y₁ ↔ e ∈ ancE (uaddr T₁ a1))

theorem gpA_uaddr {T : UTree X} (hL : ∀ x : X, x ∈ T.labels) (x : X) :
    gpA ℓ M T (uaddr T x) = some (.leaf x) := by
  simp [gpA, usub_uaddr (hL x), gp]

include hL₀ in
theorem wit_leaf {c : List Bool} (hc : c ∈ CR ℓ M T₀) {x : X}
    (hx : x ∈ piece ℓ M T₀ c (uaddr T₀ x)) :
    IsWit ℓ M T₀ T₁ c (uaddr T₀ x) {x} (uaddr T₁ x) (.leaf x) := by
  have hxS := ((mem_piece ℓ M).mp hx).1
  refine ⟨Finset.singleton_subset_iff.mpr hxS, ⟨c, hc, Finset.singleton_subset_iff.mpr hxS,
    fun e ⟨a, ha, a', ha', h1, h2⟩ => ?_⟩, Or.inl ⟨x, by simp, rfl, rfl⟩, gpA_uaddr ℓ M hL₀ x,
    fun y hy => by simp [RTreeU.labels, RTreeU.leaves] at hy; simp [hy],
    Or.inl ⟨x, by simp, rfl, rfl, rfl⟩, x, hx, x, hx, fun e _ => Iff.rfl⟩
  rw [Finset.mem_singleton] at ha ha'
  subst ha ha'
  exact absurd h1 h2

include hL₀ hnd₀ in
/- **A witness below a clean vertex.** -/
theorem exists_wit (hL₁ : ∀ x : X, x ∈ T₁.labels) (hℓ : 2 ≤ ℓ) {c u : List Bool}
    (hu : InCl ℓ M T₀ c u)
    (hcl : CleanV ℓ M T₀ T₁ c u) :
    ∃ y S y₁ Y, u <+: y ∧ y.length ≤ u.length + 2 * ℓ + 1 ∧ IsWit ℓ M T₀ T₁ c y S y₁ Y := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hc := hu.1
  obtain ⟨w, huw, hwl, hw, hwo⟩ := down_to_level ℓ M hℓ1 _ rfl hu
  have hoffu : offs ℓ u.length ≤ ℓ := by unfold offs; omega
  rcases hwo with ⟨x, rfl, hx⟩ | hwo
  · exact ⟨_, _, _, _, huw, by omega, wit_leaf ℓ M hL₀ hc hx⟩
  obtain ⟨W, hW, hWl⟩ := gpA_inCl ℓ M hL₀ hnd₀ hℓ1 hw
  rcases W with x | ⟨a, s⟩ | ⟨a, W0, b, W1⟩
  · have e := gpA_leaf ℓ M hnd₀ hW
    subst e
    have hx : x ∈ piece ℓ M T₀ c (uaddr T₀ x) := by
      rw [← hWl]; simp [RTreeU.labels, RTreeU.leaves]
    exact ⟨_, _, _, _, huw, by omega, wit_leaf ℓ M hL₀ hc hx⟩
  · exact absurd hwo (gpA_not_unary ℓ M hℓ hW)
  · have hch := node_children ℓ M hℓ1 hnd₀ hW
    have inP : ∀ z ∈ (RTreeU.node a W0 b W1).labels, z ∈ piece ℓ M T₀ c w := fun z hz => by
      rw [← hWl]; exact List.mem_toFinset.mpr hz
    obtain ⟨x0, hx0, hx0b⟩ := hch false
    obtain ⟨x1, hx1, hx1b⟩ := hch true
    have hq : InCl ℓ M T₀ c (w ++ [false]) := ⟨hc, hw.2.1.trans (List.prefix_append _ _),
      ⟨x0, (mem_piece ℓ M).mpr ⟨((mem_piece ℓ M).mp (inP x0 hx0)).1, hx0b⟩⟩⟩
    obtain ⟨y, hqy, hyl, hy, hyo⟩ := down_to_level ℓ M hℓ1 _ rfl hq
    have hoffq : offs ℓ (w ++ [false]).length ≤ ℓ := by unfold offs; omega
    have hlen : (w ++ [false]).length = w.length + 1 := by simp
    rcases hyo with ⟨x, rfl, hx⟩ | hyo
    · exact ⟨_, _, _, _, (huw.trans (List.prefix_append _ _)).trans hqy, by omega,
        wit_leaf ℓ M hL₀ hc hx⟩
    obtain ⟨Y, hY, hYl⟩ := gpA_inCl ℓ M hL₀ hnd₀ hℓ1 hy
    rcases Y with z | ⟨a', s'⟩ | ⟨a', Y0, b', Y1⟩
    · have e := gpA_leaf ℓ M hnd₀ hY
      subst e
      have hz : z ∈ piece ℓ M T₀ c (uaddr T₀ z) := by
        rw [← hYl]; simp [RTreeU.labels, RTreeU.leaves]
      exact ⟨_, _, _, _, (huw.trans (List.prefix_append _ _)).trans hqy, by omega,
        wit_leaf ℓ M hL₀ hc hz⟩
    · exact absurd hyo (gpA_not_unary ℓ M hℓ hY)
    · have hchY := node_children ℓ M hℓ1 hnd₀ hY
      have inY : ∀ z ∈ (RTreeU.node a' Y0 b' Y1).labels, z ∈ piece ℓ M T₀ c y := fun z hz => by
        rw [← hYl]; exact List.mem_toFinset.mpr hz
      obtain ⟨a1, ha1, ha1b⟩ := hchY false
      obtain ⟨a2, ha2, ha2b⟩ := hchY true
      have hwy : w <+: y := (List.prefix_append _ _).trans hqy
      have sub : piece ℓ M T₀ c y ⊆ piece ℓ M T₀ c w := piece_mono ℓ M hwy
      have hx1y : ¬y <+: uaddr T₀ x1 := fun h => by
        have := prefix_singleton_eq (hqy.trans h) hx1b; simp at this
      refine ⟨y, piece ℓ M T₀ c w, med (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ x1),
        .node a' Y0 b' Y1, huw.trans hwy, by omega, piece_sub ℓ M c w,
        (hcl.mono ℓ M huw).piece ℓ M hc subset_rfl,
        Or.inr ⟨a1, sub (inY a1 ha1), a2, sub (inY a2 ha2), x1, inP x1 hx1, ha1b, ha2b, hx1y,
          rfl⟩, hY, fun z hz => sub (inY z hz), Or.inr ⟨hchY, x1, inP x1 hx1, hx1y⟩,
        a1, inY a1 ha1, a2, inY a2 ha2, fun e he => ?_⟩
      have n1 : uaddr T₁ a1 ≠ [] := ne_nil_of_usub (usub_uaddr (hL₁ a1))
      have n2 : uaddr T₁ a2 ≠ [] := ne_nil_of_usub (usub_uaddr (hL₁ a2))
      have n3 : uaddr T₁ x1 ≠ [] := ne_nil_of_usub (usub_uaddr (hL₁ x1))
      rw [mem_ancE_med n1 n2 n3]
      by_cases k : e ∈ ancE (uaddr T₁ a1)
      · have k' := he.mp k; tauto
      · have k' : e ∉ ancE (uaddr T₁ a2) := fun h => k (he.mpr h); tauto

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted

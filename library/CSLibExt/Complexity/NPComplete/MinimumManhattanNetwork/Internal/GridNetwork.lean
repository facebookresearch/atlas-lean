/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Routes
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Convex.Between
import Mathlib.Order.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Networks on a grid and walks along its unit edges

A network lies on the grid of two finite sets of reals when the ends of its segments have their
abscissae in the first set and their ordinates in the second (`GridNet`).

* A network of axis-parallel segments on a grid that contains an inner point of a unit edge contains
  the whole edge (`GridNet.horizontal_of_mem`, `GridNet.vertical_of_mem`).
* Every network can be moved onto the grid of two nonempty finite sets of reals without getting
  longer (`exists_projNet`), and shortest routes in a network of axis-parallel segments move with it
  (`ShortestRoute.project`).
* If such a network on a grid contains a shortest route from a grid point to another one neither to
  the left of nor below it, then some walk along unit edges between the two has the midpoints of all
  its edges in the network (`ShortestRoute.upWalk`). A reflection reduces routes that go right and
  down to this case.
-/

/-!
## Unit edges of a grid

For finite sets `Sx` and `Sy` of reals, a horizontal unit edge is a segment at a height of `Sy`
between two consecutive elements of `Sx`, and a vertical unit edge is a segment at an abscissa of
`Sx` between two consecutive elements of `Sy`. A network of axis-parallel segments whose ends all
have their coordinates in `Sx` and `Sy` (a grid network) contains a whole unit edge as soon as it
contains an inner point of it (`GridNet.horizontal_of_mem`, `GridNet.vertical_of_mem`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

/-- The numbers `a < b` are elements of the finite set `S`, and no element of `S` lies strictly
between them. -/
@[expose] public def Consecutive (S : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ c ∈ S, c ≤ a ∨ b ≤ c

/-- The network `N` lies on the grid `Sx × Sy`: the ends of all its segments have their abscissae in
`Sx` and their ordinates in `Sy`. -/
@[expose] public def GridNet (Sx Sy : Finset ℝ) (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  ∀ s ∈ N, s.1.1 ∈ Sx ∧ s.2.1 ∈ Sx ∧ s.1.2 ∈ Sy ∧ s.2.2 ∈ Sy

/-- Two pairs of consecutive elements of a finite set are equal, or the open intervals between them
are disjoint. -/
public theorem Consecutive.disjoint_or_eq {S : Finset ℝ} {a b a' b' : ℝ} (h : Consecutive S a b)
    (h' : Consecutive S a' b') : (a = a' ∧ b = b') ∨ Disjoint (Ioo a b) (Ioo a' b') := by
  obtain ⟨ha, hb, hab, hgap⟩ := h
  obtain ⟨ha', hb', hab', hgap'⟩ := h'
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · rcases hgap a' ha' with h₁ | h₁
    · exact absurd h₁ (not_le.mpr hlt)
    · exact Or.inr (Set.disjoint_left.mpr fun x hx hx' =>
        absurd (hx.2.trans_le h₁) (not_lt.mpr hx'.1.le))
  · subst heq
    rcases lt_trichotomy b b' with hb₁ | hb₂ | hb₃
    · rcases hgap' b hb with h₁ | h₁
      · exact absurd h₁ (not_le.mpr hab)
      · exact absurd h₁ (not_le.mpr hb₁)
    · exact Or.inl ⟨rfl, hb₂⟩
    · rcases hgap b' hb' with h₁ | h₁
      · exact absurd h₁ (not_le.mpr hab')
      · exact absurd h₁ (not_le.mpr hb₃)
  · rcases hgap' a ha with h₁ | h₁
    · exact absurd h₁ (not_le.mpr hgt)
    · exact Or.inr (Set.disjoint_left.mpr fun x hx hx' =>
        absurd (hx'.2.trans_le h₁) (not_lt.mpr hx.1.le))

/-- In a network of axis-parallel segments on the grid `Sx × Sy`, a segment that contains a point
`(x, h)` with `x` strictly between two consecutive elements `a < b` of `Sx` is horizontal at height
`h`, and its abscissae include all of `[a, b]`. -/
public theorem GridNet.horizontal_of_mem {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {a b h x : ℝ}
    (hab : Consecutive Sx a b) (hx : x ∈ Ioo a b) {s : (ℝ × ℝ) × (ℝ × ℝ)} (hs : s ∈ N)
    (hm : (x, h) ∈ segment ℝ s.1 s.2) :
    s.1.2 = s.2.2 ∧ s.1.2 = h ∧ Icc a b ⊆ uIcc s.1.1 s.2.1 := by
  obtain ⟨g₁, g₂, -, -⟩ := hG s hs
  obtain ⟨-, -, -, hgap⟩ := hab
  rcases hN s hs with hv | hh
  · obtain ⟨e, -⟩ := (mem_segment_of_fst_eq hv).mp hm
    have e' : x = s.1.1 := e
    rcases hgap _ g₁ with c | c
    · exact absurd (e' ▸ c) (not_le.mpr hx.1)
    · exact absurd (e' ▸ c) (not_le.mpr hx.2)
  · obtain ⟨e, hxs⟩ := (mem_segment_of_snd_eq hh).mp hm
    refine ⟨hh, e.symm, ?_⟩
    rw [mem_uIcc] at hxs
    intro y hy
    rw [mem_uIcc]
    rcases hxs with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩
    · left
      constructor
      · rcases hgap _ g₁ with d | d
        · linarith [hy.1]
        · linarith [hx.2]
      · rcases hgap _ g₂ with d | d
        · linarith [hx.1]
        · linarith [hy.2]
    · right
      constructor
      · rcases hgap _ g₂ with d | d
        · linarith [hy.1]
        · linarith [hx.2]
      · rcases hgap _ g₁ with d | d
        · linarith [hx.1]
        · linarith [hy.2]

/-- In a network of axis-parallel segments on the grid `Sx × Sy`, a segment that contains a point
`(g, y)` with `y` strictly between two consecutive elements `a < b` of `Sy` is vertical at abscissa
`g`, and its ordinates include all of `[a, b]`. -/
public theorem GridNet.vertical_of_mem {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {a b g y : ℝ}
    (hab : Consecutive Sy a b) (hy : y ∈ Ioo a b) {s : (ℝ × ℝ) × (ℝ × ℝ)} (hs : s ∈ N)
    (hm : (g, y) ∈ segment ℝ s.1 s.2) :
    s.1.1 = s.2.1 ∧ s.1.1 = g ∧ Icc a b ⊆ uIcc s.1.2 s.2.2 := by
  obtain ⟨-, -, g₁, g₂⟩ := hG s hs
  obtain ⟨-, -, -, hgap⟩ := hab
  rcases hN s hs with hv | hh
  · obtain ⟨e, hys⟩ := (mem_segment_of_fst_eq hv).mp hm
    refine ⟨hv, e.symm, ?_⟩
    rw [mem_uIcc] at hys
    intro z hz
    rw [mem_uIcc]
    rcases hys with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩
    · left
      constructor
      · rcases hgap _ g₁ with d | d
        · linarith [hz.1]
        · linarith [hy.2]
      · rcases hgap _ g₂ with d | d
        · linarith [hy.1]
        · linarith [hz.2]
    · right
      constructor
      · rcases hgap _ g₂ with d | d
        · linarith [hz.1]
        · linarith [hy.2]
      · rcases hgap _ g₁ with d | d
        · linarith [hy.1]
        · linarith [hz.2]
  · obtain ⟨e, -⟩ := (mem_segment_of_snd_eq hh).mp hm
    have e' : y = s.1.2 := e
    rcases hgap _ g₁ with c | c
    · exact absurd (e' ▸ c) (not_le.mpr hy.1)
    · exact absurd (e' ▸ c) (not_le.mpr hy.2)

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## One-dimensional rounding onto a finite set

For finitely many pairs of reals and a finite nonempty set `S`, some monotone map of the line
into `S` that fixes `S` does not increase the total distance of the pairs (`exists_rounding`).

The proof starts from the map sending every real to the largest number at most it among `S` and the
coordinates of the pairs (or to the least of these numbers if there is none), which changes no
distance of a pair. Then it removes, one at a time, each value that is not in `S`, sending it to its
nearest remaining neighbour below or above. As a function of the new position of the removed value
between its two neighbours, the total distance is affine, so one of the two moves does not increase
it. A value with neighbours on one side only can be moved there without increasing any distance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Rounding

open Function (update update_self update_of_ne update_apply)

-- The total distance of a list of pairs of reals after applying `f` to both coordinates.
noncomputable def spread (f : ℝ → ℝ) (L : List (ℝ × ℝ)) : ℝ :=
  (L.map fun p => |f p.1 - f p.2|).sum

-- `update id r t` sends the value `r` to `t` and fixes every other real.
theorem update_id_of_ne {r t y : ℝ} (h : y ≠ r) : update id r t y = y :=
  update_of_ne h t id

-- The distance to a point `β` outside the open interval `(l, u)` is affine on `[l, u]`: its value
-- at `r` is the weighted mean of its values at `l` and `u`.
theorem weighted_abs {l r u β : ℝ} (hl : l < r) (hu : r < u) (hβ : β ≤ l ∨ u ≤ β) :
    (u - r) * |l - β| + (r - l) * |u - β| = (u - l) * |r - β| := by
  rcases hβ with h | h
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

-- The same for the distance of two elements of a finite set `A` when `r` is moved to `l` or to `u`.
-- Here `l < r < u`, and every other element of `A` is at most `l` or at least `u`.
theorem weighted_term {A : Finset ℝ} {l r u : ℝ} (hl : l < r) (hu : r < u)
    (hgap : ∀ y ∈ A, y ≠ r → y ≤ l ∨ u ≤ y) {α β : ℝ} (hα : α ∈ A) (hβ : β ∈ A) :
    (u - r) * |update id r l α - update id r l β| + (r - l) * |update id r u α - update id r u β| =
      (u - l) * |α - β| := by
  by_cases ha : α = r <;> by_cases hb : β = r
  · subst ha; subst hb; simp
  · subst ha
    rw [update_self, update_self, update_id_of_ne hb, update_id_of_ne hb]
    exact weighted_abs hl hu (hgap β hβ hb)
  · subst hb
    rw [update_self, update_self, update_id_of_ne ha, update_id_of_ne ha, abs_sub_comm α,
      abs_sub_comm α, abs_sub_comm α]
    exact weighted_abs hl hu (hgap α hα ha)
  · rw [update_id_of_ne ha, update_id_of_ne ha, update_id_of_ne hb, update_id_of_ne hb]
    ring

theorem weighted_spread {A : Finset ℝ} {l r u : ℝ} (hl : l < r) (hu : r < u)
    (hgap : ∀ y ∈ A, y ≠ r → y ≤ l ∨ u ≤ y) {g : ℝ → ℝ} (hg : ∀ x, g x ∈ A) :
    ∀ L : List (ℝ × ℝ), (u - r) * spread (update id r l ∘ g) L +
      (r - l) * spread (update id r u ∘ g) L = (u - l) * spread g L
  | [] => by simp [spread]
  | p :: L => by
    have h := weighted_spread hl hu hgap hg L
    have t := weighted_term (A := A) hl hu hgap (hg p.1) (hg p.2)
    simp only [spread, List.map_cons, List.sum_cons, Function.comp_apply] at h ⊢
    linarith

-- If every element of `A` other than `r` is at least `u`, moving `r` up to `u` does not increase
-- the distance of two elements of `A`.
theorem up_term {A : Finset ℝ} {r u : ℝ} (hu : r < u) (hgap : ∀ y ∈ A, y ≠ r → u ≤ y)
    {α β : ℝ} (hα : α ∈ A) (hβ : β ∈ A) :
    |update id r u α - update id r u β| ≤ |α - β| := by
  by_cases ha : α = r <;> by_cases hb : β = r
  · subst ha; subst hb; simp
  · subst ha
    have := hgap β hβ hb
    rw [update_self, update_id_of_ne hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · subst hb
    have := hgap α hα ha
    rw [update_self, update_id_of_ne ha, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [update_id_of_ne ha, update_id_of_ne hb]

-- If every element of `A` other than `r` is at most `l`, moving `r` down to `l` does not increase
-- the distance of two elements of `A`.
theorem down_term {A : Finset ℝ} {l r : ℝ} (hl : l < r) (hgap : ∀ y ∈ A, y ≠ r → y ≤ l)
    {α β : ℝ} (hα : α ∈ A) (hβ : β ∈ A) :
    |update id r l α - update id r l β| ≤ |α - β| := by
  by_cases ha : α = r <;> by_cases hb : β = r
  · subst ha; subst hb; simp
  · subst ha
    have := hgap β hβ hb
    rw [update_self, update_id_of_ne hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · subst hb
    have := hgap α hα ha
    rw [update_self, update_id_of_ne ha, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [update_id_of_ne ha, update_id_of_ne hb]

theorem spread_le_of_term {g h : ℝ → ℝ} (hterm : ∀ x y, |h x - h y| ≤ |g x - g y|) :
    ∀ L : List (ℝ × ℝ), spread h L ≤ spread g L
  | [] => le_rfl
  | p :: L => by
    have := spread_le_of_term hterm L
    simp only [spread, List.map_cons, List.sum_cons] at this ⊢
    linarith [hterm p.1 p.2]

-- Removing one value. Let `g` be a monotone map with values in a finite set `A`, and let `A` have
-- an element other than `r`. Then some such element `t` can replace the value `r` of `g` so that
-- the map stays monotone and its spread does not grow.
theorem remove_value (L : List (ℝ × ℝ)) {A : Finset ℝ} {r : ℝ}
    (hne : (A.erase r).Nonempty) {g : ℝ → ℝ} (hg : Monotone g) (hgA : ∀ x, g x ∈ A) :
    ∃ t ∈ A.erase r, Monotone (update id r t ∘ g) ∧ spread (update id r t ∘ g) L ≤ spread g L := by
  classical
  set B := A.erase r
  set lo := B.filter (· < r)
  set hi := B.filter (r < ·)
  have hB : ∀ y ∈ A, y ≠ r → y ∈ B := fun y hy hyr => Finset.mem_erase.mpr ⟨hyr, hy⟩
  have hsplit : ∀ y ∈ B, y ∈ lo ∨ y ∈ hi := by
    intro y hy
    have hyr : y ≠ r := (Finset.mem_erase.mp hy).1
    rcases lt_or_gt_of_ne hyr with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hy, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hy, h⟩)
  -- Monotonicity of the move to a neighbour.
  have mono_of : ∀ t, (∀ y ∈ A, y < r → y ≤ t) → (∀ y ∈ A, r < y → t ≤ y) →
      Monotone (update id r t ∘ g) := by
    intro t h₁ h₂ x y hxy
    have hle := hg hxy
    simp only [Function.comp_apply, update_apply, id_eq]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact h₂ _ (hgA y) (lt_of_le_of_ne (ha ▸ hle) (Ne.symm hb))
    · exact h₁ _ (hgA x) (lt_of_le_of_ne (hb ▸ hle) ha)
    · exact hle
  by_cases hlo : lo.Nonempty <;> by_cases hhi : hi.Nonempty
  · -- Both neighbours exist.
    set l := lo.max' hlo
    set u := hi.min' hhi
    have hlm : l ∈ lo := lo.max'_mem hlo
    have hum : u ∈ hi := hi.min'_mem hhi
    have hlr : l < r := (Finset.mem_filter.mp hlm).2
    have hur : r < u := (Finset.mem_filter.mp hum).2
    have hgap : ∀ y ∈ A, y ≠ r → y ≤ l ∨ u ≤ y := by
      intro y hy hyr
      rcases hsplit y (hB y hy hyr) with h | h
      · exact Or.inl (lo.le_max' y h)
      · exact Or.inr (hi.min'_le y h)
    have hmono_l : Monotone (update id r l ∘ g) := mono_of l
      (fun y hy h => lo.le_max' y (Finset.mem_filter.mpr ⟨hB y hy (ne_of_lt h), h⟩))
      (fun y _ h => (le_of_lt hlr).trans (le_of_lt h))
    have hmono_u : Monotone (update id r u ∘ g) := mono_of u
      (fun y _ h => (le_of_lt h).trans (le_of_lt hur))
      (fun y hy h => hi.min'_le y (Finset.mem_filter.mpr ⟨hB y hy (ne_of_gt h), h⟩))
    have hw := weighted_spread hlr hur hgap hgA L
    by_cases hc : spread (update id r l ∘ g) L ≤ spread g L
    · exact ⟨l, (Finset.mem_filter.mp hlm).1, hmono_l, hc⟩
    · refine ⟨u, (Finset.mem_filter.mp hum).1, hmono_u, ?_⟩
      by_contra hc'
      have h₁ := lt_of_not_ge hc
      have h₂ := lt_of_not_ge hc'
      nlinarith
  · -- Only a lower neighbour: nothing lies above `r`.
    set l := lo.max' hlo
    have hlm : l ∈ lo := lo.max'_mem hlo
    have hlr : l < r := (Finset.mem_filter.mp hlm).2
    have hgap : ∀ y ∈ A, y ≠ r → y ≤ l := by
      intro y hy hyr
      rcases hsplit y (hB y hy hyr) with h | h
      · exact lo.le_max' y h
      · exact absurd ⟨y, h⟩ hhi
    refine ⟨l, (Finset.mem_filter.mp hlm).1, mono_of l
      (fun y hy h => lo.le_max' y (Finset.mem_filter.mpr ⟨hB y hy (ne_of_lt h), h⟩))
      (fun y hy h => absurd ⟨y, Finset.mem_filter.mpr ⟨hB y hy (ne_of_gt h), h⟩⟩ hhi), ?_⟩
    exact spread_le_of_term (fun x y => down_term hlr hgap (hgA x) (hgA y)) L
  · -- Only an upper neighbour: nothing lies below `r`.
    set u := hi.min' hhi
    have hum : u ∈ hi := hi.min'_mem hhi
    have hur : r < u := (Finset.mem_filter.mp hum).2
    have hgap : ∀ y ∈ A, y ≠ r → u ≤ y := by
      intro y hy hyr
      rcases hsplit y (hB y hy hyr) with h | h
      · exact absurd ⟨y, h⟩ hlo
      · exact hi.min'_le y h
    refine ⟨u, (Finset.mem_filter.mp hum).1, mono_of u
      (fun y hy h => absurd ⟨y, Finset.mem_filter.mpr ⟨hB y hy (ne_of_lt h), h⟩⟩ hlo)
      (fun y hy h => hi.min'_le y (Finset.mem_filter.mpr ⟨hB y hy (ne_of_gt h), h⟩)), ?_⟩
    exact spread_le_of_term (fun x y => up_term hur hgap (hgA x) (hgA y)) L
  · -- No neighbour: impossible, `A` minus `r` is nonempty.
    obtain ⟨y, hy⟩ := hne
    rcases hsplit y hy with h | h
    · exact absurd ⟨y, h⟩ hlo
    · exact absurd ⟨y, h⟩ hhi

-- Repeated removal. Let `S` be nonempty and contained in the finite set `A`. A monotone map with
-- values in `A` that fixes `S` can be replaced by a monotone map with values in `S` that fixes `S`,
-- of no larger spread. The proof is by induction on the number `n` of the elements of `A` outside
-- `S`.
theorem reduce_to (L : List (ℝ × ℝ)) (S : Finset ℝ) (hS : S.Nonempty) :
    ∀ (n : ℕ) (A : Finset ℝ) (g : ℝ → ℝ), (A \ S).card = n → S ⊆ A → Monotone g →
      (∀ x, g x ∈ A) → (∀ x ∈ S, g x = x) →
        ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, f x ∈ S) ∧ (∀ x ∈ S, f x = x) ∧
          spread f L ≤ spread g L := by
  classical
  intro n
  induction n with
  | zero =>
    intro A g hn hSA hg hgA hfix
    have hsub : A ⊆ S := by
      intro y hy
      by_contra hyS
      have : y ∈ A \ S := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
      rw [Finset.card_eq_zero] at hn
      rw [hn] at this
      exact absurd this (Finset.notMem_empty y)
    exact ⟨g, hg, fun x => hsub (hgA x), hfix, le_rfl⟩
  | succ n ih =>
    intro A g hn hSA hg hgA hfix
    obtain ⟨r, hr⟩ : (A \ S).Nonempty := by
      rw [← Finset.card_pos, hn]; exact Nat.succ_pos n
    obtain ⟨hrA, hrS⟩ := Finset.mem_sdiff.mp hr
    have hne : (A.erase r).Nonempty := by
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, Finset.mem_erase.mpr ⟨fun h => hrS (h ▸ hs), hSA hs⟩⟩
    obtain ⟨t, ht, hmono, hle⟩ := remove_value L hne hg hgA
    have hcard : ((A.erase r) \ S).card = n := by
      have : (A.erase r) \ S = (A \ S).erase r := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [this, Finset.card_erase_of_mem hr, hn, Nat.add_sub_cancel]
    have hSB : S ⊆ A.erase r := fun y hy =>
      Finset.mem_erase.mpr ⟨fun h => hrS (h ▸ hy), hSA hy⟩
    have hvals : ∀ x, (update id r t ∘ g) x ∈ A.erase r := by
      intro x
      simp only [Function.comp_apply, update_apply, id_eq]
      split_ifs with h
      · exact ht
      · exact Finset.mem_erase.mpr ⟨h, hgA x⟩
    have hfix' : ∀ x ∈ S, (update id r t ∘ g) x = x := by
      intro x hx
      simp only [Function.comp_apply]
      rw [hfix x hx]
      exact update_id_of_ne (by rintro rfl; exact hrS hx)
    obtain ⟨f, hf, hfS, hffix, hfle⟩ :=
      ih (A.erase r) (update id r t ∘ g) hcard hSB hmono hvals hfix'
    exact ⟨f, hf, hfS, hffix, hfle.trans hle⟩

-- The largest element of `A` at most `x`, or the least element of `A` when there is none.
noncomputable def floorIn (A : Finset ℝ) (hA : A.Nonempty) (x : ℝ) : ℝ :=
  if h : (A.filter (· ≤ x)).Nonempty then (A.filter (· ≤ x)).max' h else A.min' hA

theorem floorIn_mem (A : Finset ℝ) (hA : A.Nonempty) (x : ℝ) : floorIn A hA x ∈ A := by
  classical
  unfold floorIn
  split_ifs with h
  · exact (Finset.mem_filter.mp ((A.filter (· ≤ x)).max'_mem h)).1
  · exact A.min'_mem hA

theorem floorIn_of_mem (A : Finset ℝ) (hA : A.Nonempty) {x : ℝ} (hx : x ∈ A) :
    floorIn A hA x = x := by
  classical
  have hm : x ∈ A.filter (· ≤ x) := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
  unfold floorIn
  split_ifs with h
  · exact le_antisymm (Finset.mem_filter.mp ((A.filter (· ≤ x)).max'_mem h)).2
      ((A.filter (· ≤ x)).le_max' x hm)
  · exact absurd ⟨x, hm⟩ h

theorem floorIn_mono (A : Finset ℝ) (hA : A.Nonempty) : Monotone (floorIn A hA) := by
  classical
  intro x y hxy
  unfold floorIn
  by_cases hx : (A.filter (· ≤ x)).Nonempty
  · have hy : (A.filter (· ≤ y)).Nonempty := by
      obtain ⟨z, hz⟩ := hx
      exact ⟨z, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        (Finset.mem_filter.mp hz).2.trans hxy⟩⟩
    simp only [hx, hy, ↓reduceDIte]
    have hm := (A.filter (· ≤ x)).max'_mem hx
    exact (A.filter (· ≤ y)).le_max' _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,
      (Finset.mem_filter.mp hm).2.trans hxy⟩)
  · simp only [hx, ↓reduceDIte]
    split_ifs with hy
    · exact A.min'_le _ (Finset.mem_filter.mp ((A.filter (· ≤ y)).max'_mem hy)).1
    · exact le_rfl

theorem le_floorIn (A : Finset ℝ) (hA : A.Nonempty) {s x : ℝ} (hs : s ∈ A) (hsx : s ≤ x) :
    s ≤ floorIn A hA x := by
  classical
  have hm : s ∈ A.filter (· ≤ x) := Finset.mem_filter.mpr ⟨hs, hsx⟩
  unfold floorIn
  split_ifs with h
  · exact (A.filter (· ≤ x)).le_max' s hm
  · exact absurd ⟨s, hm⟩ h

theorem floorIn_le (A : Finset ℝ) (hA : A.Nonempty) {s x : ℝ} (hs : s ∈ A) (hsx : s ≤ x) :
    floorIn A hA x ≤ x := by
  classical
  have hm : s ∈ A.filter (· ≤ x) := Finset.mem_filter.mpr ⟨hs, hsx⟩
  unfold floorIn
  split_ifs with h
  · exact (Finset.mem_filter.mp ((A.filter (· ≤ x)).max'_mem h)).2
  · exact absurd ⟨s, hm⟩ h

-- The coordinates of a list of pairs.
noncomputable def coords (L : List (ℝ × ℝ)) : Finset ℝ :=
  (L.flatMap fun p => [p.1, p.2]).toFinset

theorem spread_eq_of_fix {g : ℝ → ℝ} :
    ∀ L : List (ℝ × ℝ), (∀ x ∈ coords L, g x = x) →
      spread g L = (L.map fun p => |p.1 - p.2|).sum
  | [] => fun _ => rfl
  | p :: L => fun h => by
    have h₁ : g p.1 = p.1 := h _ (by simp [coords])
    have h₂ : g p.2 = p.2 := h _ (by simp [coords])
    have hL := spread_eq_of_fix L (fun x hx => h x (by
      simp only [coords, List.mem_toFinset, List.mem_flatMap] at hx ⊢
      obtain ⟨q, hq, hxq⟩ := hx
      exact ⟨q, List.mem_cons_of_mem p hq, hxq⟩))
    simp only [spread, List.map_cons, List.sum_cons] at hL ⊢
    rw [h₁, h₂, hL]

-- One-dimensional rounding. For finitely many pairs of reals and a finite nonempty set `S`, some
-- monotone map of the line into `S` that fixes `S` does not increase the sum of the distances of
-- the pairs.
theorem exists_rounding (L : List (ℝ × ℝ)) (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, f x ∈ S) ∧ (∀ x ∈ S, f x = x) ∧
      (L.map fun p => |f p.1 - f p.2|).sum ≤ (L.map fun p => |p.1 - p.2|).sum := by
  classical
  set A := S ∪ coords L
  have hA : A.Nonempty := hS.mono Finset.subset_union_left
  obtain ⟨f, hf, hfS, hfix, hle⟩ := reduce_to L S hS _ A (floorIn A hA) rfl
    Finset.subset_union_left (floorIn_mono A hA) (floorIn_mem A hA)
    (fun x hx => floorIn_of_mem A hA (Finset.mem_union_left _ hx))
  refine ⟨f, hf, hfS, hfix, ?_⟩
  have := spread_eq_of_fix (g := floorIn A hA) L
    (fun x hx => floorIn_of_mem A hA (Finset.mem_union_right _ hx))
  unfold spread at hle this
  linarith

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Rounding

/-!
## Projecting networks onto a grid

Apply monotone maps `f` and `g` to the two coordinates of every endpoint of a network. When `f` and
`g` are the roundings of `Rounding.exists_rounding` onto two nonempty finite sets, the projected
network is no longer than the original one (`exists_projNet`). Shortest routes carry over, for
monotone maps with values in finite sets: if a network of axis-parallel segments contains a shortest
route between two points, the projected network contains one between their images
(`ShortestRoute.project`). The proof follows the route segment by segment. Where a segment leaves
the fibre of the projection of its start, a single network segment covers points on both sides
(`exists_segment_across`), and the projection of that segment carries the new route one step
further.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

/-- The image of a network under `Prod.map f g`, which applies `f` to abscissae and `g` to
ordinates: every segment is replaced by the one between the images of its ends. -/
@[expose] public def projNet (f g : ℝ → ℝ) (N : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  N.map fun s => (Prod.map f g s.1, Prod.map f g s.2)

/-- If all segments of a network are axis-parallel, so are those of its image under
`Prod.map f g`. -/
public theorem projNet_axis {f g : ℝ → ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) :
    ∀ s ∈ projNet f g N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  rcases hN t ht with h | h
  · exact Or.inl (congrArg f h)
  · exact Or.inr (congrArg g h)

/-- For finite nonempty sets `Sx` and `Sy` of real numbers and a network `N`, there are monotone
maps `f` and `g` of the real line, with values in `Sx` and `Sy` and fixing the elements of these
sets, for which the image of `N` under `Prod.map f g` is not longer than `N`. -/
public theorem exists_projNet (N : List ((ℝ × ℝ) × (ℝ × ℝ))) {Sx Sy : Finset ℝ} (hx : Sx.Nonempty)
    (hy : Sy.Nonempty) :
    ∃ f g : ℝ → ℝ, Monotone f ∧ Monotone g ∧ (∀ x, f x ∈ Sx) ∧ (∀ x ∈ Sx, f x = x) ∧
      (∀ y, g y ∈ Sy) ∧ (∀ y ∈ Sy, g y = y) ∧ netLength (projNet f g N) ≤ netLength N := by
  obtain ⟨f, hf, hfS, hfix, hfle⟩ :=
    Rounding.exists_rounding (N.map fun s => (s.1.1, s.2.1)) Sx hx
  obtain ⟨g, hg, hgS, hgix, hgle⟩ :=
    Rounding.exists_rounding (N.map fun s => (s.1.2, s.2.2)) Sy hy
  refine ⟨f, g, hf, hg, hfS, hfix, hgS, hgix, ?_⟩
  rw [netLength_eq, netLength_eq]
  simp only [List.map_map, Function.comp_def] at hfle hgle
  simp only [projNet, Prod.map_fst, Prod.map_snd, List.map_map, Function.comp_def]
  linarith

/-- If all values of `f` lie in `Sx` and all values of `g` in `Sy`, the image of every network under
`Prod.map f g` lies on the grid `Sx × Sy`. -/
public theorem gridNet_projNet {Sx Sy : Finset ℝ} {f g : ℝ → ℝ} (hf : ∀ x, f x ∈ Sx)
    (hg : ∀ y, g y ∈ Sy) (M : List ((ℝ × ℝ) × (ℝ × ℝ))) : GridNet Sx Sy (projNet f g M) := by
  intro s hs
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨hf _, hf _, hg _, hg _⟩

theorem InRect.map {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) {p z q : ℝ × ℝ}
    (h : InRect p z q) : InRect (Prod.map f g p) (Prod.map f g z) (Prod.map f g q) :=
  ⟨hf.mapsTo_uIcc h.1, hg.mapsTo_uIcc h.2⟩

theorem map_mem_segment {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) {a b z : ℝ × ℝ}
    (hab : a.1 = b.1 ∨ a.2 = b.2) (hz : z ∈ segment ℝ a b) :
    Prod.map f g z ∈ segment ℝ (Prod.map f g a) (Prod.map f g b) := by
  rcases hab with h | h
  · obtain ⟨h₁, h₂⟩ := (mem_segment_of_fst_eq h).mp hz
    rw [mem_segment_of_fst_eq (congrArg f h)]
    exact ⟨congrArg f h₁, hg.mapsTo_uIcc h₂⟩
  · obtain ⟨h₂, h₁⟩ := (mem_segment_of_snd_eq h).mp hz
    rw [mem_segment_of_snd_eq (congrArg g h)]
    exact ⟨congrArg g h₂, hf.mapsTo_uIcc h₁⟩

theorem mem_netUnion_filter {M : List ((ℝ × ℝ) × (ℝ × ℝ))} {c : (ℝ × ℝ) × (ℝ × ℝ) → Bool}
    {x : ℝ × ℝ} : x ∈ netUnion (M.filter c) ↔ ∃ t ∈ M, c t = true ∧ x ∈ segment ℝ t.1 t.2 := by
  simp only [netUnion, mem_iUnion, List.mem_filter, exists_prop, and_assoc]

-- A segment across a dividing property. If a segment from a point with property `P` to a point
-- without it is covered by finitely many segments, one covering segment contains a point with `P`
-- and a point of the covered segment without `P`.
theorem exists_segment_across {M : List ((ℝ × ℝ) × (ℝ × ℝ))} {a b : ℝ × ℝ}
    (hcov : segment ℝ a b ⊆ netUnion M) (P : ℝ × ℝ → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ t ∈ M, ∃ u ∈ segment ℝ t.1 t.2, ∃ z ∈ segment ℝ t.1 t.2,
      P u ∧ ¬ P z ∧ z ∈ segment ℝ a b := by
  classical
  -- Covering segments that meet the segment in a point with, resp. without, the property.
  let cP : (ℝ × ℝ) × (ℝ × ℝ) → Bool := fun t =>
    decide (∃ x ∈ segment ℝ a b, x ∈ segment ℝ t.1 t.2 ∧ P x)
  let cQ : (ℝ × ℝ) × (ℝ × ℝ) → Bool := fun t =>
    decide (∃ x ∈ segment ℝ a b, x ∈ segment ℝ t.1 t.2 ∧ ¬ P x)
  have cover : segment ℝ a b ⊆ netUnion (M.filter cP) ∪ netUnion (M.filter cQ) := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hcov hx)
    by_cases hP : P x
    · exact Or.inl (mem_netUnion_filter.mpr ⟨t, ht, decide_eq_true ⟨x, hx, hxt, hP⟩, hxt⟩)
    · exact Or.inr (mem_netUnion_filter.mpr ⟨t, ht, decide_eq_true ⟨x, hx, hxt, hP⟩, hxt⟩)
  have hbV : b ∈ netUnion (M.filter cQ) := by
    rcases cover (right_mem_segment ℝ a b) with h | h
    · obtain ⟨t, ht, -, hbt⟩ := mem_netUnion_filter.mp h
      exact mem_netUnion_filter.mpr
        ⟨t, ht, decide_eq_true ⟨b, right_mem_segment ℝ a b, hbt, hb⟩, hbt⟩
    · exact h
  by_cases haV : a ∈ netUnion (M.filter cQ)
  · obtain ⟨t, ht, hc, hat⟩ := mem_netUnion_filter.mp haV
    obtain ⟨w, hw, hwt, hnw⟩ := of_decide_eq_true hc
    exact ⟨t, ht, a, hat, w, hwt, ha, hnw, hw⟩
  · obtain ⟨z, hz, hzV, hpz⟩ := segment_first_mem (isClosed_netUnion _) (isClosed_netUnion _)
      cover haV ⟨b, right_mem_segment ℝ a b, hbV⟩
    by_cases hPz : P z
    · obtain ⟨t, ht, hc, hzt⟩ := mem_netUnion_filter.mp hzV
      obtain ⟨w, hw, hwt, hnw⟩ := of_decide_eq_true hc
      exact ⟨t, ht, z, hzt, w, hwt, hPz, hnw, hw⟩
    · obtain ⟨t, ht, hc, hzt⟩ := mem_netUnion_filter.mp (hpz (right_mem_segment ℝ a z))
      obtain ⟨w, -, hwt, hpw⟩ := of_decide_eq_true hc
      exact ⟨t, ht, w, hwt, z, hzt, hpw, hPz, hz⟩

-- One step of a projected route. Let a network contain a shortest route from `p` to `q`, and let
-- the images of `p` and `q` differ. Then in the rectangle of `p` and `q` there is a point `z` with
-- an image other than that of `p`, such that the network contains a shortest route from `z` to `q`,
-- and one of its segments contains both `z` and a point with the image of `p`.
theorem ShortestRoute.step {M : List ((ℝ × ℝ) × (ℝ × ℝ))} {f g : ℝ → ℝ} {p q : ℝ × ℝ}
    (h : ShortestRoute (netUnion M) p q) (hne : Prod.map f g p ≠ Prod.map f g q) :
    ∃ z, InRect p z q ∧ Prod.map f g z ≠ Prod.map f g p ∧ ShortestRoute (netUnion M) z q ∧
      ∃ t ∈ M, ∃ u ∈ segment ℝ t.1 t.2, Prod.map f g u = Prod.map f g p ∧
        z ∈ segment ℝ t.1 t.2 := by
  obtain ⟨w, hl, hw, hd⟩ := h
  induction w generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (congrArg (Prod.map f g) hl) hne
  | cons r w ih =>
    obtain ⟨⟨hax, hseg⟩, hrw⟩ := isRectilinearPathIn_cons_cons.mp hw
    obtain ⟨hr, hlen⟩ := shortest_cons_cons hl hd
    have hrl : (r :: w).getLast? = some q := by simpa using hl
    by_cases hpr : Prod.map f g r = Prod.map f g p
    · obtain ⟨z, hz, hzp, hzq, t, ht, u, hu, hup, hzt⟩ := ih (hpr ▸ hne) hrl hrw hlen
      exact ⟨z, InRect.mono hr (inRect_right p q) hz, hzp.trans_eq hpr, hzq, t, ht, u, hu,
        hup.trans hpr, hzt⟩
    · obtain ⟨t, ht, u, hu, z, hzt, hup, hzp, hz⟩ :=
        exists_segment_across hseg (fun x => Prod.map f g x = Prod.map f g p) rfl hpr
      have hzr : InRect p z r := inRect_of_mem_segment hz
      have hzq : ShortestRoute (netUnion M) z q := by
        have r₁ : ShortestRoute (netUnion M) z r := ShortestRoute.of_segment
          (by
            rcases hax with h | h
            · exact Or.inl (((mem_segment_of_fst_eq h).mp hz).1.trans h)
            · exact Or.inr (((mem_segment_of_snd_eq h).mp hz).1.trans h))
          (((convex_segment p r).segment_subset hz (right_mem_segment ℝ p r)).trans hseg)
        exact r₁.trans ⟨w, hrl, hrw, hlen⟩ (hzr.shift hr)
      exact ⟨z, hzr.trans hr, hzp, hzq, t, ht, u, hu, hup, hzt⟩

/-- The points of the grid `Sx × Sy` in the closed rectangle with opposite corners `p` and `q`. -/
@[expose] public noncomputable def gridIn (Sx Sy : Finset ℝ) (p q : ℝ × ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (Sx ×ˢ Sy).filter fun z => InRect p z q

/-- If all segments of `M` are axis-parallel, their union contains a shortest route from `p` to `q`,
and `f` and `g` are monotone maps of the real line with values in the finite sets `Sx` and `Sy`,
then the union of the image of `M` under `Prod.map f g` contains a shortest route between the images
of `p` and `q`, where `n` is any bound for the number of grid points in the closed rectangle of
these two images. -/
public theorem ShortestRoute.project {M : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hM : ∀ t ∈ M, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) {f g : ℝ → ℝ} (hf : Monotone f)
    (hg : Monotone g) {Sx Sy : Finset ℝ} (hfS : ∀ x, f x ∈ Sx) (hgS : ∀ y, g y ∈ Sy) :
    ∀ (n : ℕ) (p q : ℝ × ℝ), (gridIn Sx Sy (Prod.map f g p) (Prod.map f g q)).card ≤ n →
      ShortestRoute (netUnion M) p q →
      ShortestRoute (netUnion (projNet f g M)) (Prod.map f g p) (Prod.map f g q) := by
  classical
  intro n
  induction n with
  | zero =>
    intro p q hn _
    have hmem : Prod.map f g p ∈ gridIn Sx Sy (Prod.map f g p) (Prod.map f g q) := by
      unfold gridIn
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfS _, hgS _⟩, inRect_left _ _⟩
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  | succ n ih =>
    intro p q hn h
    by_cases hpq : Prod.map f g p = Prod.map f g q
    · rw [← hpq]
      exact ShortestRoute.refl _ _
    obtain ⟨z, hz, hzp, hzq, t, ht, u, hu, hup, hzt⟩ := h.step hpq
    have hzR : InRect (Prod.map f g p) (Prod.map f g z) (Prod.map f g q) := hz.map hf hg
    -- The projected rectangle from `z` has fewer grid points: it misses the projection of `p`.
    have hsub :
        gridIn Sx Sy (Prod.map f g z) (Prod.map f g q) ⊂
          gridIn Sx Sy (Prod.map f g p) (Prod.map f g q) := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨Prod.map f g p, ?_, ?_⟩
      · intro w hw
        unfold gridIn at hw ⊢
        obtain ⟨hw₁, hw₂⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hw₁, InRect.mono hzR (inRect_right _ _) hw₂⟩
      · unfold gridIn
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfS _, hgS _⟩, inRect_left _ _⟩
      · intro hmem
        unfold gridIn at hmem
        have hpz : InRect (Prod.map f g z) (Prod.map f g p) (Prod.map f g q) :=
          (Finset.mem_filter.mp hmem).2
        apply hzp
        have e₁ := hzR.1
        have e₂ := hzR.2
        have e₃ := hpz.1
        have e₄ := hpz.2
        rw [mem_uIcc] at e₁ e₂ e₃ e₄
        refine Prod.ext ?_ ?_
        · rcases e₁ with e₁ | e₁ <;> rcases e₃ with e₃ | e₃ <;> linarith [e₁.1, e₁.2, e₃.1, e₃.2]
        · rcases e₂ with e₂ | e₂ <;> rcases e₄ with e₄ | e₄ <;> linarith [e₂.1, e₂.2, e₄.1, e₄.2]
    have hcard := Finset.card_lt_card hsub
    have rest := ih z q (by omega) hzq
    -- The projected step along the projection of the segment `t`.
    have htax := hM t ht
    have hPu := map_mem_segment hf hg htax hu
    have hPz := map_mem_segment hf hg htax hzt
    rw [hup] at hPu
    have hmem : (Prod.map f g t.1, Prod.map f g t.2) ∈ projNet f g M :=
      List.mem_map_of_mem (f := fun s => (Prod.map f g s.1, Prod.map f g s.2)) ht
    have hstep : ShortestRoute (netUnion (projNet f g M)) (Prod.map f g p) (Prod.map f g z) := by
      apply ShortestRoute.of_segment
      · rcases htax with e | e
        · exact Or.inl ((((mem_segment_of_fst_eq (congrArg f e)).mp hPu).1).trans
            (((mem_segment_of_fst_eq (congrArg f e)).mp hPz).1).symm)
        · exact Or.inr ((((mem_segment_of_snd_eq (congrArg g e)).mp hPu).1).trans
            (((mem_segment_of_snd_eq (congrArg g e)).mp hPz).1).symm)
      · exact ((convex_segment _ _).segment_subset hPu hPz).trans (segment_subset_netUnion hmem)
    exact hstep.trans rest hzR

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Unit walks in grid networks

Let a grid network of axis-parallel segments contain a shortest route from a grid point `p` to a
different grid point `q` with `p.1 ≤ q.1` and `p.2 ≤ q.2`. Then one of the unit edges leading right
or up from `p` has its midpoint in the network, its other end is not past `q`, and the network
contains a shortest route from this end to `q` (`ShortestRoute.unitStep`). Repeating this gives a
walk along unit edges (`ShortestRoute.upWalk`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set Rounding

theorem consecutive_iff_covBy {S : Finset ℝ} {a b : ℝ} :
    Consecutive S a b ↔ ∃ (ha : a ∈ S) (hb : b ∈ S), (⟨a, ha⟩ : S) ⋖ ⟨b, hb⟩ := by
  constructor
  · rintro ⟨ha, hb, hab, h⟩
    exact ⟨ha, hb, hab, fun c h₁ h₂ => (h c c.2).elim (not_le.mpr h₁) (not_le.mpr h₂)⟩
  · rintro ⟨ha, hb, hab, h⟩
    refine ⟨ha, hb, hab, fun c hc => ?_⟩
    by_contra hn
    rw [not_or, not_le, not_le] at hn
    exact h (c := ⟨c, hc⟩) hn.1 hn.2

theorem exists_next {S : Finset ℝ} {a c : ℝ} (ha : a ∈ S) (hc : c ∈ S) (hac : a < c) :
    ∃ b, Consecutive S a b ∧ b ≤ c := by
  obtain ⟨b, hb, hbc⟩ := exists_covBy_le_of_lt (show (⟨a, ha⟩ : S) < ⟨c, hc⟩ from hac)
  exact ⟨b, consecutive_iff_covBy.mpr ⟨ha, b.2, hb⟩, hbc⟩

-- Two points of one axis-parallel segment of a network are joined by a shortest route.
theorem ShortestRoute.of_mem_segment {M : List ((ℝ × ℝ) × (ℝ × ℝ))} {t : (ℝ × ℝ) × (ℝ × ℝ)}
    (ht : t ∈ M) (hax : t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) {a c : ℝ × ℝ}
    (ha : a ∈ segment ℝ t.1 t.2) (hc : c ∈ segment ℝ t.1 t.2) :
    ShortestRoute (netUnion M) a c := by
  refine ShortestRoute.of_segment ?_
    (((convex_segment _ _).segment_subset ha hc).trans (segment_subset_netUnion ht))
  rcases hax with h | h
  · exact Or.inl (((mem_segment_of_fst_eq h).mp ha).1.trans
      ((mem_segment_of_fst_eq h).mp hc).1.symm)
  · exact Or.inr (((mem_segment_of_snd_eq h).mp ha).1.trans
      ((mem_segment_of_snd_eq h).mp hc).1.symm)

-- The lower end of a grid interval through a point is at most the floor of the point.
theorem min_le_floorIn {S : Finset ℝ} (hS : S.Nonempty) {a b y : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hy : y ∈ uIcc a b) : min a b ≤ floorIn S hS y := by
  have hmy : min a b ≤ y := hy.1
  rcases min_choice a b with hm | hm <;> rw [hm] at hmy ⊢
  · exact le_floorIn S hS ha hmy
  · exact le_floorIn S hS hb hmy

-- A unit step. Let a grid network of axis-parallel segments contain a shortest route from a grid
-- point `p` to a different grid point `q` with `p.1 ≤ q.1` and `p.2 ≤ q.2`. Then a unit edge leads
-- right or up from `p`, not past `q`, with its midpoint in the network, and the network contains a
-- shortest route from its other end to `q`.
theorem ShortestRoute.unitStep {Sx Sy : Finset ℝ} {M : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hM : ∀ t ∈ M, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) (hG : GridNet Sx Sy M) {p q : ℝ × ℝ}
    (hp : p.1 ∈ Sx ∧ p.2 ∈ Sy) (hq : q.1 ∈ Sx ∧ q.2 ∈ Sy) (hpq : p.1 ≤ q.1 ∧ p.2 ≤ q.2)
    (hne : p ≠ q) (h : ShortestRoute (netUnion M) p q) :
    (∃ b, Consecutive Sx p.1 b ∧ b ≤ q.1 ∧ ((p.1 + b) / 2, p.2) ∈ netUnion M ∧
        ShortestRoute (netUnion M) (b, p.2) q) ∨
      (∃ b, Consecutive Sy p.2 b ∧ b ≤ q.2 ∧ (p.1, (p.2 + b) / 2) ∈ netUnion M ∧
        ShortestRoute (netUnion M) (p.1, b) q) := by
  have hSx : Sx.Nonempty := ⟨p.1, hp.1⟩
  have hSy : Sy.Nonempty := ⟨p.2, hp.2⟩
  have hPp : Prod.map (floorIn Sx hSx) (floorIn Sy hSy) p = p :=
    Prod.ext (floorIn_of_mem Sx hSx hp.1) (floorIn_of_mem Sy hSy hp.2)
  have hPq : Prod.map (floorIn Sx hSx) (floorIn Sy hSy) q = q :=
    Prod.ext (floorIn_of_mem Sx hSx hq.1) (floorIn_of_mem Sy hSy hq.2)
  obtain ⟨z, hz, hzp, hzq, t, ht, u, hu, hup, hzt⟩ :=
    h.step (f := floorIn Sx hSx) (g := floorIn Sy hSy) (by rw [hPp, hPq]; exact hne)
  rw [hPp] at hup hzp
  have hu₁ : floorIn Sx hSx u.1 = p.1 := congrArg Prod.fst hup
  have hu₂ : floorIn Sy hSy u.2 = p.2 := congrArg Prod.snd hup
  have hz₁ := hz.1
  have hz₂ := hz.2
  rw [uIcc_of_le hpq.1, mem_Icc] at hz₁
  rw [uIcc_of_le hpq.2, mem_Icc] at hz₂
  obtain ⟨gt₁, gt₂, gt₃, gt₄⟩ := hG t ht
  rcases hM t ht with hv | hh
  · -- `t` is vertical at the abscissa `p.1`.
    obtain ⟨e₁, hu₂'⟩ := (mem_segment_of_fst_eq hv).mp hu
    obtain ⟨e₂, hz₂'⟩ := (mem_segment_of_fst_eq hv).mp hzt
    have hzx : z.1 = p.1 := by
      rw [e₂, ← hu₁, e₁, floorIn_of_mem Sx hSx gt₁]
    have hzy : floorIn Sy hSy z.2 ≠ p.2 := by
      intro hy
      apply hzp
      refine Prod.ext ?_ hy
      change floorIn Sx hSx z.1 = p.1
      rw [hzx]
      exact floorIn_of_mem Sx hSx hp.1
    have hlt : p.2 < floorIn Sy hSy z.2 :=
      lt_of_le_of_ne (le_floorIn Sy hSy hp.2 hz₂.1) (Ne.symm hzy)
    obtain ⟨b, hb, hbc⟩ := exists_next hp.2 (floorIn_mem Sy hSy z.2) hlt
    have hbz : b ≤ z.2 := hbc.trans (floorIn_le Sy hSy hp.2 hz₂.1)
    have hlow : min t.1.2 t.2.2 ≤ p.2 := hu₂ ▸ min_le_floorIn hSy gt₃ gt₄ hu₂'
    have hhigh : b ≤ max t.1.2 t.2.2 := hbz.trans hz₂'.2
    have hsub : ∀ y, p.2 ≤ y → y ≤ b → (p.1, y) ∈ segment ℝ t.1 t.2 := by
      intro y h₁ h₂
      rw [mem_segment_of_fst_eq hv]
      exact ⟨by rw [← hzx, e₂], hlow.trans h₁, h₂.trans hhigh⟩
    right
    refine ⟨b, hb, hbz.trans hz₂.2, ?_, ?_⟩
    · exact segment_subset_netUnion ht (hsub _ (by linarith [hb.2.2.1]) (by linarith [hb.2.2.1]))
    · have r₁ := ShortestRoute.of_mem_segment ht (Or.inl hv) (hsub b (le_of_lt hb.2.2.1) le_rfl) hzt
      refine r₁.trans hzq ⟨?_, ?_⟩
      · rw [hzx]; exact left_mem_uIcc
      · rw [uIcc_of_le (hbz.trans hz₂.2), mem_Icc]; exact ⟨hbz, hz₂.2⟩
  · -- `t` is horizontal at the height `p.2`.
    obtain ⟨e₁, hu₁'⟩ := (mem_segment_of_snd_eq hh).mp hu
    obtain ⟨e₂, hz₁'⟩ := (mem_segment_of_snd_eq hh).mp hzt
    have hzy : z.2 = p.2 := by
      rw [e₂, ← hu₂, e₁, floorIn_of_mem Sy hSy gt₃]
    have hzx : floorIn Sx hSx z.1 ≠ p.1 := by
      intro hx
      apply hzp
      refine Prod.ext hx ?_
      change floorIn Sy hSy z.2 = p.2
      rw [hzy]
      exact floorIn_of_mem Sy hSy hp.2
    have hlt : p.1 < floorIn Sx hSx z.1 :=
      lt_of_le_of_ne (le_floorIn Sx hSx hp.1 hz₁.1) (Ne.symm hzx)
    obtain ⟨b, hb, hbc⟩ := exists_next hp.1 (floorIn_mem Sx hSx z.1) hlt
    have hbz : b ≤ z.1 := hbc.trans (floorIn_le Sx hSx hp.1 hz₁.1)
    have hlow : min t.1.1 t.2.1 ≤ p.1 := hu₁ ▸ min_le_floorIn hSx gt₁ gt₂ hu₁'
    have hhigh : b ≤ max t.1.1 t.2.1 := hbz.trans hz₁'.2
    have hsub : ∀ x, p.1 ≤ x → x ≤ b → (x, p.2) ∈ segment ℝ t.1 t.2 := by
      intro x h₁ h₂
      rw [mem_segment_of_snd_eq hh]
      exact ⟨by rw [← hzy, e₂], hlow.trans h₁, h₂.trans hhigh⟩
    left
    refine ⟨b, hb, hbz.trans hz₁.2, ?_, ?_⟩
    · exact segment_subset_netUnion ht (hsub _ (by linarith [hb.2.2.1]) (by linarith [hb.2.2.1]))
    · have r₁ := ShortestRoute.of_mem_segment ht (Or.inr hh) (hsub b (le_of_lt hb.2.2.1) le_rfl) hzt
      refine r₁.trans hzq ⟨?_, ?_⟩
      · rw [uIcc_of_le (hbz.trans hz₁.2), mem_Icc]; exact ⟨hbz, hz₁.2⟩
      · rw [hzy]; exact left_mem_uIcc

/-- A unit walk from `p` to `q` that goes right and up: every step to the right leads from an
element `a` of `Sx` to the next one `b` at an unchanged ordinate `y`, every step up leads from an
element `c` of `Sy` to the next one `d` at an unchanged abscissa `x`, and the midpoint of every step
lies in `U`; the list `Eh` holds the steps to the right as `((a, b), y)`, and `Ev` the steps up as
`((c, d), x)`. -/
public inductive UpWalk (Sx Sy : Finset ℝ) (U : Set (ℝ × ℝ)) :
    ℝ × ℝ → ℝ × ℝ → List ((ℝ × ℝ) × ℝ) → List ((ℝ × ℝ) × ℝ) → Prop
  | refl (p : ℝ × ℝ) : UpWalk Sx Sy U p p [] []
  | right {p q : ℝ × ℝ} {Eh Ev : List ((ℝ × ℝ) × ℝ)} (b : ℝ) : Consecutive Sx p.1 b →
      ((p.1 + b) / 2, p.2) ∈ U → UpWalk Sx Sy U (b, p.2) q Eh Ev →
      UpWalk Sx Sy U p q (((p.1, b), p.2) :: Eh) Ev
  | up {p q : ℝ × ℝ} {Eh Ev : List ((ℝ × ℝ) × ℝ)} (b : ℝ) : Consecutive Sy p.2 b →
      (p.1, (p.2 + b) / 2) ∈ U → UpWalk Sx Sy U (p.1, b) q Eh Ev →
      UpWalk Sx Sy U p q Eh (((p.2, b), p.1) :: Ev)

/-- If `M` is a network of axis-parallel segments on the grid `Sx × Sy`, and its union contains a
shortest route from a grid point `p` to a grid point `q` with `p.1 ≤ q.1` and `p.2 ≤ q.2`, then a
unit walk that goes right and up leads from `p` to `q` with the midpoints of all its steps in this
union, where `n` is any bound for the number of grid points in the closed rectangle of `p` and
`q`. -/
public theorem ShortestRoute.upWalk {Sx Sy : Finset ℝ} {M : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hM : ∀ t ∈ M, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) (hG : GridNet Sx Sy M) :
    ∀ (n : ℕ) (p q : ℝ × ℝ), (gridIn Sx Sy p q).card ≤ n → p.1 ∈ Sx ∧ p.2 ∈ Sy →
      q.1 ∈ Sx ∧ q.2 ∈ Sy → p.1 ≤ q.1 ∧ p.2 ≤ q.2 → ShortestRoute (netUnion M) p q →
        ∃ Eh Ev, UpWalk Sx Sy (netUnion M) p q Eh Ev := by
  classical
  intro n
  induction n with
  | zero =>
    intro p q hn hp _ _ _
    have hmem : p ∈ gridIn Sx Sy p q := by
      unfold gridIn
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, inRect_left _ _⟩
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  | succ n ih =>
    intro p q hn hp hq hpq h
    by_cases hne : p = q
    · subst hne; exact ⟨[], [], UpWalk.refl p⟩
    -- The grid rectangle from the next point misses `p`.
    have shrink : ∀ p' : ℝ × ℝ, p'.1 ∈ Sx ∧ p'.2 ∈ Sy → InRect p p' q → p' ≠ p →
        (gridIn Sx Sy p' q).card ≤ n := by
      intro p' hp' hr hne'
      have hsub : gridIn Sx Sy p' q ⊂ gridIn Sx Sy p q := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨p, ?_, ?_⟩
        · intro w hw
          unfold gridIn at hw ⊢
          obtain ⟨hw₁, hw₂⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨hw₁, InRect.mono hr (inRect_right _ _) hw₂⟩
        · unfold gridIn
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, inRect_left _ _⟩
        · intro hmem
          unfold gridIn at hmem
          have hpz : InRect p' p q := (Finset.mem_filter.mp hmem).2
          apply hne'
          have e₁ := hr.1
          have e₂ := hr.2
          have e₃ := hpz.1
          have e₄ := hpz.2
          rw [mem_uIcc] at e₁ e₂ e₃ e₄
          refine Prod.ext ?_ ?_
          · rcases e₁ with e₁ | e₁ <;> rcases e₃ with e₃ | e₃ <;> linarith [e₁.1, e₁.2, e₃.1, e₃.2]
          · rcases e₂ with e₂ | e₂ <;> rcases e₄ with e₄ | e₄ <;> linarith [e₂.1, e₂.2, e₄.1, e₄.2]
      have := Finset.card_lt_card hsub
      omega
    rcases h.unitStep hM hG hp hq hpq hne with ⟨b, hb, hbq, hmid, hrest⟩ | ⟨b, hb, hbq, hmid, hrest⟩
    · have hr : InRect p (b, p.2) q := by
        refine ⟨?_, left_mem_uIcc⟩
        rw [uIcc_of_le hpq.1, mem_Icc]; exact ⟨le_of_lt hb.2.2.1, hbq⟩
      obtain ⟨Eh, Ev, w⟩ := ih (b, p.2) q
        (shrink _ ⟨hb.2.1, hp.2⟩ hr (fun e => absurd (congrArg Prod.fst e) (ne_of_gt hb.2.2.1)))
        ⟨hb.2.1, hp.2⟩ hq ⟨hbq, hpq.2⟩ hrest
      exact ⟨_, _, UpWalk.right b hb hmid w⟩
    · have hr : InRect p (p.1, b) q := by
        refine ⟨left_mem_uIcc, ?_⟩
        rw [uIcc_of_le hpq.2, mem_Icc]; exact ⟨le_of_lt hb.2.2.1, hbq⟩
      obtain ⟨Eh, Ev, w⟩ := ih (p.1, b) q
        (shrink _ ⟨hp.1, hb.2.1⟩ hr (fun e => absurd (congrArg Prod.snd e) (ne_of_gt hb.2.2.1)))
        ⟨hp.1, hb.2.1⟩ hq ⟨hpq.1, hbq⟩ hrest
      exact ⟨_, _, UpWalk.up b hb hmid w⟩

/-- If `U ∪ V` contains a shortest route from `p` to `q`, and no point of `V` lies in the closed
rectangle with opposite corners `p` and `q`, then `U` contains one. -/
public theorem ShortestRoute.restrict {U V : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ShortestRoute (U ∪ V) p q) (hV : ∀ z, InRect p z q → z ∉ V) : ShortestRoute U p q := by
  obtain ⟨w, hl, hw, hd⟩ := h
  induction w generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact ShortestRoute.refl U p
  | cons r w ih =>
    obtain ⟨⟨hax, hseg⟩, hrw⟩ := isRectilinearPathIn_cons_cons.mp hw
    obtain ⟨hr, hlen⟩ := shortest_cons_cons hl hd
    have hsub : segment ℝ p r ⊆ U := by
      intro z hz
      rcases hseg hz with h | h
      · exact h
      · exact absurd h (hV z ((inRect_of_mem_segment hz).trans hr))
    have rest := ih (fun z hz => hV z (InRect.mono hr (inRect_right p q) hz))
      (by simpa using hl) hrw hlen
    exact (ShortestRoute.of_segment hax hsub).trans rest hr

/-- If a unit walk that goes right and up leads from `p` to `q`, then `p.1 ≤ q.1` and
`p.2 ≤ q.2`. -/
public theorem UpWalk.le {Sx Sy : Finset ℝ} {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    {Eh Ev : List ((ℝ × ℝ) × ℝ)} (w : UpWalk Sx Sy U p q Eh Ev) : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  induction w with
  | refl p => exact ⟨le_rfl, le_rfl⟩
  | right b hb _ _ ih => exact ⟨(le_of_lt hb.2.2.1).trans ih.1, ih.2⟩
  | up b hb _ _ ih => exact ⟨ih.1, (le_of_lt hb.2.2.1).trans ih.2⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Reflection in the horizontal axis

The reflection `(x, y) ↦ (x, -y)` maps segments to segments, and the shortest routes in a network
to shortest routes in the reflected network (`ShortestRoute.flipY`). It turns a route going right
and down into one going right and up, to which `ShortestRoute.upWalk` applies.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

/-- The reflection `(x, y) ↦ (x, -y)` of the plane. -/
@[expose] public def flipY : ℝ × ℝ → ℝ × ℝ := Prod.map id Neg.neg

/-- The reflection of a network: `flipY` is applied to both ends of every segment. -/
@[expose] public def flipNet (M : List ((ℝ × ℝ) × (ℝ × ℝ))) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  projNet id Neg.neg M

/-- Reflecting a point twice gives the point back. -/
@[simp] public theorem flipY_flipY (p : ℝ × ℝ) : flipY (flipY p) = p :=
  Function.Involutive.prodMap (f := id) (fun _ => rfl) neg_involutive p

-- The reflection of `z` lies on the segment between the reflections of `a` and `b` exactly when `z`
-- lies on the segment between `a` and `b`.
theorem flipY_mem_segment {a b z : ℝ × ℝ} :
    flipY z ∈ segment ℝ (flipY a) (flipY b) ↔ z ∈ segment ℝ a b := by
  rw [mem_segment_iff_wbtw, mem_segment_iff_wbtw]
  have h := ((LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)).toAffineEquiv.wbtw_map_iff
    (x := a) (y := z) (z := b)
  exact h

/-- The reflection of a point lies in the union of the reflected network exactly when the point lies
in the union of the network. -/
public theorem mem_netUnion_flipNet {M : List ((ℝ × ℝ) × (ℝ × ℝ))} {z : ℝ × ℝ} :
    flipY z ∈ netUnion (flipNet M) ↔ z ∈ netUnion M := by
  simp only [netUnion, flipNet, projNet, mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, hz⟩
    exact ⟨t, ht, flipY_mem_segment.mp hz⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨_, ⟨t, ht, rfl⟩, flipY_mem_segment.mpr hz⟩

-- The reflection preserves the `L₁` distance of two points.
theorem l1Dist_flipY (a b : ℝ × ℝ) : l1Dist (flipY a) (flipY b) = l1Dist a b := by
  simp only [l1Dist, flipY, Prod.map_fst, Prod.map_snd, id_eq, ← neg_sub', abs_neg]

theorem segment_flipY_subset (a b : ℝ × ℝ) :
    segment ℝ (flipY a) (flipY b) ⊆ flipY '' segment ℝ a b := by
  intro z hz
  refine ⟨flipY z, ?_, flipY_flipY z⟩
  rw [← flipY_mem_segment, flipY_flipY]
  exact hz

/-- If `U` contains a shortest route from `p` to `q`, then the reflection of `U` contains one
between the reflections of `p` and `q`. -/
public theorem ShortestRoute.image_flipY {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ShortestRoute U p q) :
    ShortestRoute (Internal.flipY '' U) (Internal.flipY p) (Internal.flipY q) :=
  h.map l1Dist_flipY (fun _ _ hab => hab.imp id (congrArg Neg.neg)) segment_flipY_subset

/-- If the union of a network contains a shortest route from `p` to `q`, then the union of the
reflected network contains one between the reflections of `p` and `q`. -/
public theorem ShortestRoute.flipY {M : List ((ℝ × ℝ) × (ℝ × ℝ))} {p q : ℝ × ℝ}
    (h : ShortestRoute (netUnion M) p q) :
    ShortestRoute (netUnion (flipNet M)) (Internal.flipY p) (Internal.flipY q) :=
  h.image_flipY.mono (by rintro _ ⟨z, hz, rfl⟩; exact mem_netUnion_flipNet.mpr hz)

/-- If all segments of a network are axis-parallel, so are those of the reflected network. -/
public theorem flipNet_axis {M : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hM : ∀ t ∈ M, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) :
    ∀ t ∈ flipNet M, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2 :=
  projNet_axis hM

/-- If a network lies on the grid `Sx × Sy`, the reflected network lies on the grid of `Sx` and the
set of the negatives of the elements of `Sy`. -/
public theorem GridNet.flipNet {Sx Sy : Finset ℝ} {M : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hG : GridNet Sx Sy M) : GridNet Sx (Sy.image Neg.neg) (Internal.flipNet M) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hG s hs
  exact ⟨h₁, h₂, Finset.mem_image_of_mem _ h₃, Finset.mem_image_of_mem _ h₄⟩

/-- If `a < b` are consecutive elements of `S`, then `-b < -a` are consecutive elements of the set
of the negatives of the elements of `S`. -/
public theorem Consecutive.neg {S : Finset ℝ} {a b : ℝ} (h : Consecutive S a b) :
    Consecutive (S.image Neg.neg) (-b) (-a) := by
  obtain ⟨ha, hb, hab, hgap⟩ := h
  refine ⟨Finset.mem_image_of_mem _ hb, Finset.mem_image_of_mem _ ha, neg_lt_neg hab, ?_⟩
  intro c hc
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  rcases hgap c' hc' with h | h
  · exact Or.inr (neg_le_neg h)
  · exact Or.inl (neg_le_neg h)

/-- An element `a` of a finite set `S` has at most one next element: if `a < b` and `a < b'` are
consecutive elements of `S`, then `b = b'`. -/
public theorem Consecutive.unique {S : Finset ℝ} {a b b' : ℝ} (h : Consecutive S a b)
    (h' : Consecutive S a b') : b = b' := by
  obtain ⟨_, _, h⟩ := consecutive_iff_covBy.mp h
  obtain ⟨_, _, h'⟩ := consecutive_iff_covBy.mp h'
  exact congrArg Subtype.val (h.unique_right h')

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

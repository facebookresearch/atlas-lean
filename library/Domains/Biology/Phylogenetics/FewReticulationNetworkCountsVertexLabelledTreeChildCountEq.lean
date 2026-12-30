/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Vertex-labelled tree-child networks with one, two or three reticulations

The number of tree-child networks with `k` reticulation vertices on `2 * n + 1` labelled vertices,
in closed form: for `k = 1` and `k = 2` when `1 ≤ n`, and for `k = 3` when `2 ≤ n`.
-/

public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

section Helpers

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Planted networks -/

/-- The conditions on the parameters of a planted network: the sentinel `s` and the disjoint sets
`R` and `M`, which do not contain `s`, consist of active vertices, those of `A`. -/
private structure Admissible (s : V) (A R M : Finset V) : Prop where
  s_mem : s ∈ A
  R_sub : R ⊆ A
  M_sub : M ⊆ A
  s_R : s ∉ R
  s_M : s ∉ M
  disj : ∀ v ∈ R, v ∉ M

private theorem Admissible.card_union {s : V} {A R M : Finset V} (ok : Admissible s A R M) :
    #(insert s (R ∪ M)) = #R + #M + 1 := by
  rw [card_insert_of_notMem (by simp [ok.s_R, ok.s_M]),
    card_union_of_disjoint (disjoint_left.mpr ok.disj)]

private theorem Admissible.union_sub {s : V} {A R M : Finset V} (ok : Admissible s A R M) :
    insert s (R ∪ M) ⊆ A :=
  insert_subset ok.s_mem (union_subset ok.R_sub ok.M_sub)

omit [DecidableEq V] in
private theorem Admissible.card_le {s : V} {A R M : Finset V} (ok : Admissible s A R M) :
    #R + #M + 1 ≤ #A := by
  classical
  exact ok.card_union ▸ card_le_card ok.union_sub

/-- `v` is `u` or a descendant of `u`, where `G v` is the set of parents of `v`. -/
private def Desc (G : V → Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ G b) u v

omit [DecidableEq V] in
private theorem Desc.mono {G H : V → Finset V} (hGH : ∀ {a b}, a ∈ G b → a ∈ H b) {u v : V}
    (h : Desc G u v) : Desc H u v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hGH h)

omit [DecidableEq V] in
private theorem Desc.rank_le {G : V → Finset V} {rk : V → ℕ}
    (hrk : ∀ v, ∀ u ∈ G v, rk u < rk v) {u v : V} (h : Desc G u v) : rk u ≤ rk v := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (hrk _ _ h).le

variable [Fintype V]

/-- The children of `u`, where `G v` is the set of parents of `v`. -/
private def children (G : V → Finset V) (u : V) : Finset V := {v | u ∈ G v}

@[simp] private theorem mem_children {G : V → Finset V} {u v : V} :
    v ∈ children G u ↔ u ∈ G v := by
  simp [children]

/-- Planted tree-child networks, given by their parent sets. The sentinel `s` stands above the
root, `A` is the set of active vertices, which contains `s`, `R` is the set of reticulations and
`M` is the set of the other vertices with exactly one child. -/
private structure IsPlanted (s : V) (A R M : Finset V) (G : V → Finset V) : Prop where
  sub : ∀ v, G v ⊆ A
  off : ∀ v, v ∉ A → G v = ∅
  top : G s = ∅
  two : ∀ v ∈ R, #(G v) = 2
  one : ∀ v ∈ A, v ≠ s → v ∉ R → #(G v) = 1
  rank : ∃ rk : V → ℕ, ∀ v, ∀ u ∈ G v, rk u < rk v
  child_s : #(children G s) = 1
  child_R : ∀ v ∈ R, #(children G v) = 1
  child_M : ∀ v ∈ M, #(children G v) = 1
  child : ∀ v ∈ A, v ≠ s → v ∉ R → v ∉ M → #(children G v) = 0 ∨ #(children G v) = 2
  tree : ∀ u v, u ∈ G v → ∃ w, w ∉ R ∧ u ∈ G w

open Classical in
/-- The finite set of planted networks with given parameters. -/
private noncomputable def planted (s : V) (A R M : Finset V) : Finset (V → Finset V) :=
  {G | IsPlanted s A R M G}

@[simp] private theorem mem_planted {s : V} {A R M : Finset V} {G : V → Finset V} :
    G ∈ planted s A R M ↔ IsPlanted s A R M G := by
  simp [planted]

open Classical in
/-- The lowest reticulations: those with no other reticulation and no vertex of `M` below. -/
private noncomputable def lowest (R M : Finset V) (G : V → Finset V) : Finset V :=
  {ρ ∈ R | ∀ v, Desc G ρ v → (v ∈ R → v = ρ) ∧ v ∉ M}

private theorem mem_lowest {R M : Finset V} {G : V → Finset V} {ρ : V} :
    ρ ∈ lowest R M G ↔ ρ ∈ R ∧ ∀ v, Desc G ρ v → (v ∈ R → v = ρ) ∧ v ∉ M := by
  simp [lowest]

private theorem card_lowest_le {R M : Finset V} {G : V → Finset V} : #(lowest R M G) ≤ #R :=
  card_le_card fun _ h => (mem_lowest.mp h).1

namespace IsPlanted

variable {s : V} {A R M : Finset V} {G : V → Finset V}

private theorem mem_left (h : IsPlanted s A R M G) {u v : V} (huv : u ∈ G v) : u ∈ A :=
  h.sub v huv

private theorem mem_right (h : IsPlanted s A R M G) {u v : V} (huv : u ∈ G v) : v ∈ A := by
  by_contra hv
  rw [h.off v hv] at huv
  exact notMem_empty _ huv

private theorem ne (h : IsPlanted s A R M G) {u v : V} (huv : u ∈ G v) : u ≠ v := by
  obtain ⟨rk, hrk⟩ := h.rank
  rintro rfl
  exact lt_irrefl _ (hrk _ _ huv)

private theorem ne_top (h : IsPlanted s A R M G) {u v : V} (huv : u ∈ G v) : v ≠ s := by
  rintro rfl
  rw [h.top] at huv
  exact notMem_empty _ huv

/-- The only child of a vertex with one child is not a reticulation. -/
private theorem child_notMem (h : IsPlanted s A R M G) {u v : V} (hu : #(children G u) = 1)
    (huv : u ∈ G v) : v ∉ R := by
  obtain ⟨w, hw, hw'⟩ := h.tree u v huv
  obtain ⟨c, hc⟩ := card_eq_one.mp hu
  have h1 : v ∈ children G u := mem_children.mpr huv
  have h2 : w ∈ children G u := mem_children.mpr hw'
  rw [hc, mem_singleton] at h1 h2
  rwa [h1, ← h2]

private theorem nonempty (h : IsPlanted s A R M G) {v : V} (hv : v ∈ A) (hvs : v ≠ s) :
    (G v).Nonempty := by
  rw [← card_pos]
  by_cases hvR : v ∈ R
  · rw [h.two v hvR]
    exact two_pos
  · rw [h.one v hv hvs hvR]
    exact one_pos

private theorem desc (h : IsPlanted s A R M G) {v : V} (hv : v ∈ A) : Desc G s v := by
  obtain ⟨rk, hrk⟩ := h.rank
  induction hn : rk v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    subst hn
    by_cases hvs : v = s
    · rw [hvs]
      exact .refl
    · obtain ⟨p, hp⟩ := h.nonempty hv hvs
      exact (ih _ (hrk v p hp) (h.mem_left hp) rfl).tail hp

/-- If the child of the sentinel has no child, then there is no other vertex. -/
private theorem eq_or_eq (h : IsPlanted s A R M G) {c w : V} (hc : s ∈ G c)
    (hl : children G c = ∅) (hw : w ∈ A) : w = s ∨ w = c := by
  induction h.desc hw with
  | refl => exact Or.inl rfl
  | @tail a b _ hab ih =>
    rcases ih (h.mem_left hab) with rfl | rfl
    · obtain ⟨d, hd⟩ := card_eq_one.mp h.child_s
      have h1 : c ∈ children G a := mem_children.mpr hc
      have h2 : b ∈ children G a := mem_children.mpr hab
      rw [hd, mem_singleton] at h1 h2
      exact Or.inr (h2.trans h1.symm)
    · have h2 : b ∈ children G a := mem_children.mpr hab
      rw [hl] at h2
      exact absurd h2 (notMem_empty _)

end IsPlanted

/-! ### Vertices with one child -/

section Unary

variable {s u v : V} {A R M : Finset V} {G : V → Finset V}

/-- Insert the vertex `u` on the edge above `v`. -/
private def subdivide (u v : V) (G : V → Finset V) (w : V) : Finset V :=
  if w = v then {u} else G (Equiv.swap u v w)

/-- Suppress the vertex `u`, whose only child is `v`. -/
private def suppress (u v : V) (G : V → Finset V) (w : V) : Finset V :=
  if w = u then ∅ else G (Equiv.swap u v w)

private theorem card_children_subdivide {x : V} (hu : G u = ∅) (hx : x ≠ u) :
    #(children (subdivide u v G) x) = #(children G x) := by
  refine Finset.card_equiv (Equiv.swap u v) fun w => ?_
  simp only [mem_children, subdivide]
  split_ifs with h
  · subst h
    simp [hu, hx]
  · rfl

private theorem children_subdivide_self (hG : ∀ w, u ∉ G w) :
    children (subdivide u v G) u = {v} := by
  ext w
  simp only [mem_children, subdivide, mem_singleton]
  split_ifs with h
  · simp [h]
  · simp [h, hG]

private theorem card_children_suppress {x : V} (hv : G v = {u}) (hx : x ≠ u) :
    #(children (suppress u v G) x) = #(children G x) := by
  refine Finset.card_equiv (Equiv.swap u v) fun w => ?_
  simp only [mem_children, suppress]
  split_ifs with h
  · subst h
    simp [hv, hx]
  · rfl

private theorem isPlanted_subdivide (ok : Admissible s A R M) (hu : u ∈ M)
    (h : IsPlanted s (A.erase u) R (M.erase u) G) (hvA : v ∈ A) (hvu : v ≠ u) (hvs : v ≠ s)
    (hvR : v ∉ R) : IsPlanted s A R M (subdivide u v G) := by
  have huA := ok.M_sub hu
  have hus : u ≠ s := fun h' => ok.s_M (h' ▸ hu)
  have huR : u ∉ R := fun h' => ok.disj u h' hu
  have hGu : G u = ∅ := h.off u (notMem_erase u A)
  have huG : ∀ w, u ∉ G w := fun w hw => absurd (h.sub w hw) (notMem_erase u A)
  have hne : ∀ {w}, w ≠ v → w ≠ u → subdivide u v G w = G w := fun {w} h1 h2 => by
    rw [subdivide, ite_eq_right h1, Equiv.swap_apply_of_ne_of_ne h2 h1]
  have hiu : subdivide u v G u = G v := by
    rw [subdivide, ite_eq_right (Ne.symm hvu), Equiv.swap_apply_left]
  have hiv : subdivide u v G v = {u} := ite_eq_left rfl
  constructor
  · intro w x hx
    by_cases hwv : w = v
    · rw [hwv, hiv, mem_singleton] at hx
      exact hx ▸ huA
    · rw [subdivide, ite_eq_right hwv] at hx
      exact mem_of_mem_erase (h.sub _ hx)
  · intro w hw
    rw [hne (w := w) (fun h' => hw (h'.symm ▸ hvA)) (fun h' => hw (h'.symm ▸ huA))]
    exact h.off w fun h' => hw (mem_of_mem_erase h')
  · rw [hne (Ne.symm hvs) (Ne.symm hus)]
    exact h.top
  · intro w hw
    rw [hne (fun h' => hvR (h' ▸ hw)) (fun h' => huR (h' ▸ hw))]
    exact h.two w hw
  · intro w hwA hws hwR
    by_cases hwv : w = v
    · rw [hwv, hiv, card_singleton]
    by_cases hwu : w = u
    · rw [hwu, hiu]
      exact h.one v (mem_erase.mpr ⟨hvu, hvA⟩) hvs hvR
    · rw [hne hwv hwu]
      exact h.one w (mem_erase.mpr ⟨hwu, hwA⟩) hws hwR
  · obtain ⟨rk, hrk⟩ := h.rank
    refine ⟨fun w => if w = u then 2 * rk v + 1 else 2 * rk w + 2, fun w x hx => ?_⟩
    by_cases hwv : w = v
    · rw [hwv, hiv, mem_singleton] at hx
      simp [hx, hwv, hvu]
    by_cases hwu : w = u
    · rw [hwu, hiu] at hx
      have hxu : x ≠ u := fun h' => huG v (h' ▸ hx)
      have := hrk v x hx
      simp only [hxu, hwu, ite_true, ite_false]
      omega
    · rw [hne hwv hwu] at hx
      have hxu : x ≠ u := fun h' => huG w (h' ▸ hx)
      have := hrk w x hx
      simp only [hxu, hwu, ite_false]
      omega
  · rw [card_children_subdivide hGu (Ne.symm hus)]
    exact h.child_s
  · intro w hw
    rw [card_children_subdivide hGu fun h' => huR (h' ▸ hw)]
    exact h.child_R w hw
  · intro w hw
    by_cases hwu : w = u
    · rw [hwu, children_subdivide_self huG, card_singleton]
    · rw [card_children_subdivide hGu hwu]
      exact h.child_M w (mem_erase.mpr ⟨hwu, hw⟩)
  · intro w hwA hws hwR hwM
    have hwu : w ≠ u := fun h' => hwM (h' ▸ hu)
    rw [card_children_subdivide hGu hwu]
    exact h.child w (mem_erase.mpr ⟨hwu, hwA⟩) hws hwR fun h' => hwM (mem_of_mem_erase h')
  · intro x w hx
    by_cases hxu : x = u
    · exact ⟨v, hvR, by rw [hiv, hxu]; exact mem_singleton_self u⟩
    · have hwv : w ≠ v := by
        rintro rfl
        rw [hiv, mem_singleton] at hx
        exact hxu hx
      rw [subdivide, ite_eq_right hwv] at hx
      obtain ⟨y, hyR, hy⟩ := h.tree x _ hx
      have hyu : y ≠ u := by
        rintro rfl
        rw [hGu] at hy
        exact absurd hy (notMem_empty _)
      by_cases hyv : y = v
      · exact ⟨u, huR, by rw [hiu, ← hyv]; exact hy⟩
      · exact ⟨y, hyR, by rw [hne hyv hyu]; exact hy⟩

private theorem isPlanted_suppress (ok : Admissible s A R M) (hu : u ∈ M)
    (h : IsPlanted s A R M G) (hv : children G u = {v}) :
    IsPlanted s (A.erase u) R (M.erase u) (suppress u v G) ∧ (v ∈ A ∧ v ≠ u ∧ v ≠ s ∧ v ∉ R) ∧
      subdivide u v (suppress u v G) = G := by
  have huA := ok.M_sub hu
  have hus : u ≠ s := fun h' => ok.s_M (h' ▸ hu)
  have huR : u ∉ R := fun h' => ok.disj u h' hu
  have hchild : ∀ w, u ∈ G w ↔ w = v := fun w => by rw [← mem_children, hv, mem_singleton]
  have huv : u ∈ G v := (hchild v).mpr rfl
  have hvA := h.mem_right huv
  have hvu : v ≠ u := (h.ne huv).symm
  have hvs := h.ne_top huv
  have hvR := h.child_notMem (h.child_M u hu) huv
  have hGv : G v = {u} := by
    obtain ⟨p, hp⟩ := card_eq_one.mp (h.one v hvA hvs hvR)
    rw [hp, mem_singleton] at huv
    rw [hp, huv]
  have hne : ∀ {w}, w ≠ v → w ≠ u → suppress u v G w = G w := fun {w} h1 h2 => by
    rw [suppress, ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
  have hdu : suppress u v G u = ∅ := ite_eq_left rfl
  have hdv : suppress u v G v = G u := by
    rw [suppress, ite_eq_right hvu, Equiv.swap_apply_right]
  have hud : ∀ w, u ∉ suppress u v G w := by
    intro w hw
    by_cases hwu : w = u
    · rw [hwu, hdu] at hw
      exact absurd hw (notMem_empty _)
    · rw [suppress, ite_eq_right hwu, hchild, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hw
      exact hwu hw
  refine ⟨?_, ⟨hvA, hvu, hvs, hvR⟩, ?_⟩
  · constructor
    · intro w x hx
      have hxu : x ≠ u := fun h' => hud w (h' ▸ hx)
      refine mem_erase.mpr ⟨hxu, ?_⟩
      by_cases hwu : w = u
      · rw [hwu, hdu] at hx
        exact absurd hx (notMem_empty _)
      · rw [suppress, ite_eq_right hwu] at hx
        exact h.sub _ hx
    · intro w hw
      by_cases hwu : w = u
      · rw [hwu, hdu]
      · have hwA : w ∉ A := fun h' => hw (mem_erase.mpr ⟨hwu, h'⟩)
        rw [hne (w := w) (fun h' => hwA (h'.symm ▸ hvA)) hwu]
        exact h.off w hwA
    · rw [hne (Ne.symm hvs) (Ne.symm hus)]
      exact h.top
    · intro w hw
      rw [hne (fun h' => hvR (h' ▸ hw)) (fun h' => huR (h' ▸ hw))]
      exact h.two w hw
    · intro w hwA hws hwR
      obtain ⟨hwu, hwA⟩ := mem_erase.mp hwA
      by_cases hwv : w = v
      · rw [hwv, hdv]
        exact h.one u huA hus huR
      · rw [hne hwv hwu]
        exact h.one w hwA hws hwR
    · obtain ⟨rk, hrk⟩ := h.rank
      refine ⟨rk, fun w x hx => ?_⟩
      by_cases hwu : w = u
      · rw [hwu, hdu] at hx
        exact absurd hx (notMem_empty _)
      by_cases hwv : w = v
      · rw [hwv, hdv] at hx
        rw [hwv]
        exact (hrk u x hx).trans (hrk v u huv)
      · rw [hne hwv hwu] at hx
        exact hrk w x hx
    · rw [card_children_suppress hGv (Ne.symm hus)]
      exact h.child_s
    · intro w hw
      rw [card_children_suppress hGv fun h' => huR (h' ▸ hw)]
      exact h.child_R w hw
    · intro w hw
      obtain ⟨hwu, hwM⟩ := mem_erase.mp hw
      rw [card_children_suppress hGv hwu]
      exact h.child_M w hwM
    · intro w hwA hws hwR hwM
      obtain ⟨hwu, hwA⟩ := mem_erase.mp hwA
      rw [card_children_suppress hGv hwu]
      exact h.child w hwA hws hwR fun h' => hwM (mem_erase.mpr ⟨hwu, h'⟩)
    · intro x w hx
      have hxu : x ≠ u := fun h' => hud w (h' ▸ hx)
      have hwu : w ≠ u := by
        rintro rfl
        rw [hdu] at hx
        exact absurd hx (notMem_empty _)
      rw [suppress, ite_eq_right hwu] at hx
      obtain ⟨y, hyR, hy⟩ := h.tree x _ hx
      have hyv : y ≠ v := by
        rintro rfl
        rw [hGv, mem_singleton] at hy
        exact hxu hy
      by_cases hyu : y = u
      · exact ⟨v, hvR, by rw [hdv, ← hyu]; exact hy⟩
      · exact ⟨y, hyR, by rw [hne hyv hyu]; exact hy⟩
  · funext w
    by_cases hwv : w = v
    · rw [hwv, subdivide, ite_eq_left rfl, hGv]
    · have : Equiv.swap u v w ≠ u := by
        rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
        exact hwv
      rw [subdivide, ite_eq_right hwv, suppress, ite_eq_right this, Equiv.swap_apply_self]

/-- Suppressing the vertex `u` of `M` leaves a network together with the edge that `u`
subdivided. -/
private theorem card_planted_mark (ok : Admissible s A R M) (hu : u ∈ M) :
    #(planted s A R M) = #(planted s (A.erase u) R (M.erase u)) * (#A - 2 - #R) := by
  have huA := ok.M_sub hu
  have hus : u ≠ s := fun h' => ok.s_M (h' ▸ hu)
  have hcard : #(((A.erase u).erase s) \ R) = #A - 2 - #R := by
    rw [card_sdiff_of_subset, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hus, ok.s_mem⟩),
      card_erase_of_mem huA]
    · rfl
    · intro w hw
      exact mem_erase.mpr ⟨fun h' => ok.s_R (h' ▸ hw), mem_erase.mpr
        ⟨fun h' => ok.disj w hw (h' ▸ hu), ok.R_sub hw⟩⟩
  rw [← hcard, ← card_product]
  refine (card_bij (fun p _ => subdivide u p.2 p.1) ?_ ?_ ?_).symm
  · rintro ⟨G, v⟩ hp
    simp only [mem_product, mem_planted, mem_sdiff, mem_erase] at hp
    exact mem_planted.mpr (isPlanted_subdivide ok hu hp.1 hp.2.1.2.2 hp.2.1.2.1 hp.2.1.1 hp.2.2)
  · rintro ⟨G, v⟩ hp ⟨G', v'⟩ hp' heq
    simp only [mem_product, mem_planted, mem_sdiff, mem_erase] at hp hp' heq
    have hG : ∀ w, u ∉ G w := fun w hw => absurd (hp.1.sub w hw) (notMem_erase u A)
    have hG' : ∀ w, u ∉ G' w := fun w hw => absurd (hp'.1.sub w hw) (notMem_erase u A)
    have hv : v = v' := by
      have := congrArg (fun H => children H u) heq
      simpa [children_subdivide_self hG, children_subdivide_self hG'] using this
    subst hv
    refine Prod.ext (funext fun w => ?_) rfl
    by_cases hwu : w = u
    · subst hwu
      exact (hp.1.off w (notMem_erase w A)).trans (hp'.1.off w (notMem_erase w A)).symm
    · have hw' : Equiv.swap u v w ≠ v := by
        rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
        exact hwu
      have := congrFun heq (Equiv.swap u v w)
      simpa [subdivide, hw'] using this
  · intro H hH
    rw [mem_planted] at hH
    obtain ⟨v, hv⟩ := card_eq_one.mp (hH.child_M u hu)
    obtain ⟨h1, ⟨hvA, hvu, hvs, hvR⟩, h3⟩ := isPlanted_suppress ok hu hH hv
    refine ⟨(suppress u v H, v), ?_, h3⟩
    simp only [mem_product, mem_planted, mem_sdiff, mem_erase]
    exact ⟨h1, ⟨hvs, hvu, hvA⟩, hvR⟩

end Unary

/-! ### Leaves of planted binary trees -/

section Leaves

variable {s p l : V} {A : Finset V} {G : V → Finset V}

/-- Half of the active vertices of a planted binary tree are leaves. -/
private theorem IsPlanted.two_mul_card_leaves (h : IsPlanted s A ∅ ∅ G) (hs : s ∈ A) :
    2 * #{l ∈ A.erase s | children G l = ∅} = #A := by
  have h1 : ∑ u ∈ A, #(children G u) = ∑ v ∈ A, #(G v) := by
    have h0 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := A)
      fun u v => u ∈ G v
    refine Eq.trans (sum_congr rfl fun u _ => ?_) (h0.trans (sum_congr rfl fun v _ => ?_))
    · congr 1
      ext v
      simpa [bipartiteAbove] using h.mem_right
    · congr 1
      ext u
      simpa [bipartiteBelow] using h.mem_left
  have h2 : ∑ v ∈ A.erase s, #(G v) = #(A.erase s) := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun v hv =>
      h.one v (mem_of_mem_erase hv) (ne_of_mem_erase hv) (notMem_empty v)
  have h3 : ∑ u ∈ A.erase s, #(children G u) =
      ∑ u ∈ A.erase s, if children G u = ∅ then 0 else 2 := by
    refine sum_congr rfl fun u hu => ?_
    split_ifs with h0
    · rw [h0, card_empty]
    · exact (h.child u (mem_of_mem_erase hu) (ne_of_mem_erase hu) (notMem_empty u)
        (notMem_empty u)).resolve_left (mt card_eq_zero.mp h0)
  rw [← add_sum_erase _ _ hs, ← add_sum_erase _ _ hs, h.top, card_empty, h.child_s, h2, h3,
    sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul] at h1
  have h4 := card_filter_add_card_filter_not (s := A.erase s) fun u => children G u = ∅
  have h5 := card_erase_of_mem hs
  have h6 := card_pos.mpr ⟨s, hs⟩
  omega

private theorem isPlanted_addLeaf (hl : l ∈ A) (hls : l ≠ s) (hp : p ∈ A) (hps : p ≠ s)
    (hpl : p ≠ l) (h : IsPlanted s (A.erase l) ∅ {p} G) :
    IsPlanted s A ∅ ∅ (Function.update G l {p}) ∧ children (Function.update G l {p}) l = ∅ := by
  have hlG : ∀ w, l ∉ G w := fun w hw => absurd (h.sub w hw) (notMem_erase l A)
  have hne : ∀ {w}, w ≠ l → Function.update G l {p} w = G w := fun {w} hw =>
    Function.update_of_ne hw _ _
  have hll : Function.update G l {p} l = {p} := Function.update_self _ _ _
  have hk : ∀ {x}, x ≠ p → children (Function.update G l {p}) x = children G x := by
    intro x hx
    ext w
    rw [mem_children, mem_children]
    by_cases hw : w = l
    · rw [hw, hll, h.off l (notMem_erase l A)]
      simp [hx]
    · rw [hne hw]
  have hkp : children (Function.update G l {p}) p = insert l (children G p) := by
    ext w
    rw [mem_children, mem_insert, mem_children]
    by_cases hw : w = l
    · rw [hw, hll]
      simp
    · rw [hne hw]
      simp [hw]
  have hlp : l ∉ children G p := by
    rw [mem_children, h.off l (notMem_erase l A)]
    exact notMem_empty p
  refine ⟨?_, ?_⟩
  · constructor
    · intro w x hx
      by_cases hw : w = l
      · rw [hw, hll, mem_singleton] at hx
        exact hx ▸ hp
      · rw [hne hw] at hx
        exact mem_of_mem_erase (h.sub w hx)
    · intro w hw
      rw [hne (w := w) fun h' => hw (h'.symm ▸ hl)]
      exact h.off w fun h' => hw (mem_of_mem_erase h')
    · rw [hne (Ne.symm hls)]
      exact h.top
    · exact fun w hw => absurd hw (notMem_empty w)
    · intro w hwA hws hwR
      by_cases hw : w = l
      · rw [hw, hll, card_singleton]
      · rw [hne hw]
        exact h.one w (mem_erase.mpr ⟨hw, hwA⟩) hws hwR
    · obtain ⟨rk, hrk⟩ := h.rank
      refine ⟨fun w => if w = l then rk p + 1 else rk w, fun w x hx => ?_⟩
      by_cases hw : w = l
      · rw [hw, hll, mem_singleton] at hx
        simp [hx, hw, hpl]
      · rw [hne hw] at hx
        have hxl : x ≠ l := fun h' => hlG w (h' ▸ hx)
        simpa only [hw, hxl, ite_false] using hrk w x hx
    · rw [hk (Ne.symm hps)]
      exact h.child_s
    · exact fun w hw => absurd hw (notMem_empty w)
    · exact fun w hw => absurd hw (notMem_empty w)
    · intro w hwA hws hwR _
      by_cases hwp : w = p
      · right
        rw [hwp, hkp, card_insert_of_notMem hlp, h.child_M p (mem_singleton_self p)]
      rw [hk hwp]
      by_cases hw : w = l
      · left
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx
        rw [hw, mem_children] at hx
        exact hlG x hx
      · exact h.child w (mem_erase.mpr ⟨hw, hwA⟩) hws hwR (by simpa using hwp)
    · exact fun x w hx => ⟨w, notMem_empty w, hx⟩
  · rw [hk (Ne.symm hpl), eq_empty_iff_forall_notMem]
    intro x hx
    exact hlG x (mem_children.mp hx)

private theorem isPlanted_delLeaf (hl : l ∈ A) (hls : l ≠ s) (hA : 2 < #A)
    (h : IsPlanted s A ∅ ∅ G) (hk : children G l = ∅) :
    ∃ p, p ∈ A ∧ p ≠ s ∧ p ≠ l ∧ G l = {p} ∧
      IsPlanted s (A.erase l) ∅ {p} (Function.update G l ∅) := by
  obtain ⟨p, hp⟩ := card_eq_one.mp (h.one l hl hls (notMem_empty l))
  have hpl : p ∈ G l := hp ▸ mem_singleton_self p
  have hpA := h.mem_left hpl
  have hne' := h.ne hpl
  have hlG : ∀ w, l ∉ G w := fun w hw => by
    have := mem_children.mpr hw
    rw [hk] at this
    exact absurd this (notMem_empty _)
  have hps : p ≠ s := by
    rintro rfl
    have h1 : A ⊆ {p, l} := fun w hw => by
      rcases h.eq_or_eq hpl hk hw with rfl | rfl <;> simp
    have h2 := card_le_card h1
    have h3 := card_le_two (a := p) (b := l)
    omega
  have hne : ∀ {w}, w ≠ l → Function.update G l ∅ w = G w := fun {w} hw =>
    Function.update_of_ne hw _ _
  have hll : Function.update G l ∅ l = ∅ := Function.update_self _ _ _
  have hk1 : ∀ {x}, x ≠ p → children (Function.update G l ∅) x = children G x := by
    intro x hx
    ext w
    rw [mem_children, mem_children]
    by_cases hw : w = l
    · rw [hw, hll, hp]
      simp [hx]
    · rw [hne hw]
  have hkp : children (Function.update G l ∅) p = (children G p).erase l := by
    ext w
    rw [mem_children, mem_erase, mem_children]
    by_cases hw : w = l
    · rw [hw, hll]
      simp
    · rw [hne hw]
      simp [hw]
  refine ⟨p, hpA, hps, hne', hp, ?_⟩
  constructor
  · intro w x hx
    by_cases hw : w = l
    · rw [hw, hll] at hx
      exact absurd hx (notMem_empty _)
    · rw [hne hw] at hx
      exact mem_erase.mpr ⟨fun h' => hlG w (h' ▸ hx), h.sub w hx⟩
  · intro w hw
    by_cases hwl : w = l
    · rw [hwl, hll]
    · rw [hne hwl]
      exact h.off w fun h' => hw (mem_erase.mpr ⟨hwl, h'⟩)
  · rw [hne (Ne.symm hls)]
    exact h.top
  · exact fun w hw => absurd hw (notMem_empty w)
  · intro w hwA hws hwR
    obtain ⟨hwl, hwA⟩ := mem_erase.mp hwA
    rw [hne hwl]
    exact h.one w hwA hws hwR
  · obtain ⟨rk, hrk⟩ := h.rank
    refine ⟨rk, fun w x hx => ?_⟩
    by_cases hw : w = l
    · rw [hw, hll] at hx
      exact absurd hx (notMem_empty _)
    · rw [hne hw] at hx
      exact hrk w x hx
  · rw [hk1 (Ne.symm hps)]
    exact h.child_s
  · exact fun w hw => absurd hw (notMem_empty w)
  · intro w hw
    rw [mem_singleton] at hw
    have hlk : l ∈ children G p := mem_children.mpr hpl
    rw [hw, hkp, card_erase_of_mem hlk]
    rcases h.child p hpA hps (notMem_empty p) (notMem_empty p) with h' | h'
    · exact absurd (card_eq_zero.mp h' ▸ hlk) (notMem_empty _)
    · rw [h']
  · intro w hwA hws hwR hwp
    rw [hk1 (by simpa using hwp)]
    exact h.child w (mem_of_mem_erase hwA) hws hwR (notMem_empty w)
  · exact fun x w hx => ⟨w, notMem_empty w, hx⟩

/-- Removing a leaf leaves a tree in which its parent has one child. -/
private theorem card_mul_card_planted (hs : s ∈ A) (hA : 2 < #A) :
    #A * #(planted s A ∅ ∅) = 2 * ∑ l ∈ A.erase s, ∑ p ∈ (A.erase s).erase l,
      #(planted s (A.erase l) ∅ {p}) := by
  have h1 : ∀ l ∈ A.erase s, ∑ p ∈ (A.erase s).erase l, #(planted s (A.erase l) ∅ {p}) =
      #{G ∈ planted s A ∅ ∅ | children G l = ∅} := by
    intro l hl
    obtain ⟨hls, hl⟩ := mem_erase.mp hl
    rw [← card_sigma]
    refine card_bij (fun x _ => Function.update x.2 l {x.1}) ?_ ?_ ?_
    · rintro ⟨p, G⟩ hx
      simp only [mem_sigma, mem_erase, mem_planted] at hx
      obtain ⟨⟨hpl, hps, hp⟩, h⟩ := hx
      simp only [mem_filter, mem_planted]
      exact isPlanted_addLeaf hl hls hp hps hpl h
    · rintro ⟨p, G⟩ hx ⟨p', G'⟩ hx' heq
      simp only [mem_sigma, mem_erase, mem_planted] at hx hx' heq
      have hp : p = p' := by simpa using congrFun heq l
      subst hp
      have : G = G' := funext fun w => by
        by_cases hw : w = l
        · rw [hw, hx.2.off l (notMem_erase l A), hx'.2.off l (notMem_erase l A)]
        · simpa [hw] using congrFun heq w
      rw [this]
    · intro G hG
      simp only [mem_filter, mem_planted] at hG
      obtain ⟨p, hpA, hps, hpl, hp, h⟩ := isPlanted_delLeaf hl hls hA hG.1 hG.2
      refine ⟨⟨p, Function.update G l ∅⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_erase, mem_planted]
        exact ⟨⟨hpl, hps, hpA⟩, h⟩
      · simp [← hp]
  rw [sum_congr rfl h1]
  simp only [card_filter]
  rw [sum_comm, mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun G hG => ?_
  rw [← card_filter]
  exact ((mem_planted.mp hG).two_mul_card_leaves hs).symm

end Leaves

/-! ### Lowest reticulations -/

/-- Hang the planted tree `T` on `W` below the vertices `q` of the network `G`. -/
private def glue (ρ : V) (W q : Finset V) (T G : V → Finset V) (v : V) : Finset V :=
  if v = ρ then q else if v ∈ W then T v else G v

/-- Restrict the parent sets to `W`, forgetting the parents of `ρ`. -/
private def below (ρ : V) (W : Finset V) (G : V → Finset V) (v : V) : Finset V :=
  if v ∈ W ∧ v ≠ ρ then G v else ∅

/-- Restrict the parent sets to the complement of `W`. -/
private def above (W : Finset V) (G : V → Finset V) (v : V) : Finset V :=
  if v ∈ W then ∅ else G v

/-- The conditions on the vertex set `W` of a tree hung below the vertices `q`. -/
private structure Hang (s : V) (A R M : Finset V) (ρ : V) (W q : Finset V) : Prop where
  ρ_R : ρ ∈ R
  ρ_W : ρ ∈ W
  W_A : W ⊆ A
  s_W : s ∉ W
  W_R : ∀ v ∈ W, v ∈ R → v = ρ
  W_M : ∀ v ∈ W, v ∉ M
  q_A : q ⊆ A
  q_W : ∀ v ∈ q, v ∉ W
  q_s : s ∉ q
  q_R : ∀ v ∈ q, v ∉ R
  q_M : ∀ v ∈ q, v ∉ M
  q_card : #q = 2

section Glue

variable {s ρ : V} {A R M W q : Finset V} {T G : V → Finset V}

omit [Fintype V] in
private theorem glue_root : glue ρ W q T G ρ = q := ite_eq_left rfl

omit [Fintype V] in
private theorem glue_in {v : V} (hv : v ∈ W) (hvρ : v ≠ ρ) : glue ρ W q T G v = T v := by
  rw [glue, ite_eq_right hvρ, ite_eq_left hv]

omit [Fintype V] in
private theorem glue_out {v : V} (hρ : ρ ∈ W) (hv : v ∉ W) : glue ρ W q T G v = G v := by
  have hvρ : v ≠ ρ := fun h' => hv (h' ▸ hρ)
  rw [glue, ite_eq_right hvρ, ite_eq_right hv]

private theorem children_glue_in (H : Hang s A R M ρ W q) (hT : IsPlanted ρ W ∅ ∅ T)
    (hG : IsPlanted s (A \ W) (R.erase ρ) (M ∪ q) G) {x : V} (hx : x ∈ W) :
    children (glue ρ W q T G) x = children T x := by
  ext v
  rw [mem_children, mem_children]
  by_cases hvρ : v = ρ
  · rw [hvρ, glue_root, hT.top]
    simpa using fun h' => H.q_W x h' hx
  by_cases hv : v ∈ W
  · rw [glue_in hv hvρ]
  · rw [glue_out H.ρ_W hv, hT.off v hv]
    simpa using fun h' => (mem_sdiff.mp (hG.sub v h')).2 hx

private theorem children_glue_out (H : Hang s A R M ρ W q) (hT : IsPlanted ρ W ∅ ∅ T)
    (hG : IsPlanted s (A \ W) (R.erase ρ) (M ∪ q) G) {x : V} (hx : x ∉ W) (hxq : x ∉ q) :
    children (glue ρ W q T G) x = children G x := by
  ext v
  rw [mem_children, mem_children]
  by_cases hvρ : v = ρ
  · rw [hvρ, glue_root, hG.off ρ fun h' => (mem_sdiff.mp h').2 H.ρ_W]
    simpa using hxq
  by_cases hv : v ∈ W
  · rw [glue_in hv hvρ, hG.off v fun h' => (mem_sdiff.mp h').2 hv]
    simpa using fun h' => hx (hT.sub v h')
  · rw [glue_out H.ρ_W hv]

private theorem card_children_glue (H : Hang s A R M ρ W q) (hT : IsPlanted ρ W ∅ ∅ T)
    (hG : IsPlanted s (A \ W) (R.erase ρ) (M ∪ q) G) {x : V} (hxq : x ∈ q) :
    #(children (glue ρ W q T G) x) = 2 := by
  have hρ : ρ ∉ children G x := by
    rw [mem_children, hG.off ρ fun h' => (mem_sdiff.mp h').2 H.ρ_W]
    exact notMem_empty x
  have : children (glue ρ W q T G) x = insert ρ (children G x) := by
    ext v
    rw [mem_children, mem_insert, mem_children]
    by_cases hvρ : v = ρ
    · rw [hvρ, glue_root]
      simpa using hxq
    by_cases hv : v ∈ W
    · rw [glue_in hv hvρ, hG.off v fun h' => (mem_sdiff.mp h').2 hv]
      simpa [hvρ] using fun h' => H.q_W x hxq (hT.sub v h')
    · rw [glue_out H.ρ_W hv]
      simp [hvρ]
  rw [this, card_insert_of_notMem hρ, hG.child_M x (mem_union_right M hxq)]

private theorem isPlanted_glue (H : Hang s A R M ρ W q) (hT : IsPlanted ρ W ∅ ∅ T)
    (hG : IsPlanted s (A \ W) (R.erase ρ) (M ∪ q) G) : IsPlanted s A R M (glue ρ W q T G) := by
  have hGW : ∀ {x v}, x ∈ G v → x ∉ W ∧ v ∉ W := fun {x v} hx =>
    ⟨(mem_sdiff.mp (hG.mem_left hx)).2, (mem_sdiff.mp (hG.mem_right hx)).2⟩
  have hchild : ∀ {x v}, x ∈ G v → ∃ w, w ∉ R ∧ x ∈ glue ρ W q T G w := fun {x v} hx => by
    obtain ⟨w, hwR, hw⟩ := hG.tree x v hx
    have hwW := (hGW hw).2
    refine ⟨w, fun h' => hwR (mem_erase.mpr ⟨fun h'' => hwW (h'' ▸ H.ρ_W), h'⟩), ?_⟩
    rw [glue_out H.ρ_W hwW]
    exact hw
  constructor
  · intro v x hx
    by_cases hvρ : v = ρ
    · rw [hvρ, glue_root] at hx
      exact H.q_A hx
    by_cases hv : v ∈ W
    · rw [glue_in hv hvρ] at hx
      exact H.W_A (hT.sub v hx)
    · rw [glue_out H.ρ_W hv] at hx
      exact (mem_sdiff.mp (hG.sub v hx)).1
  · intro v hv
    rw [glue_out H.ρ_W fun h' => hv (H.W_A h')]
    exact hG.off v fun h' => hv (mem_sdiff.mp h').1
  · rw [glue_out H.ρ_W H.s_W]
    exact hG.top
  · intro v hv
    by_cases hvρ : v = ρ
    · rw [hvρ, glue_root]
      exact H.q_card
    · rw [glue_out H.ρ_W fun h' => hvρ (H.W_R v h' hv)]
      exact hG.two v (mem_erase.mpr ⟨hvρ, hv⟩)
  · intro v hvA hvs hvR
    have hvρ : v ≠ ρ := fun h' => hvR (h' ▸ H.ρ_R)
    by_cases hv : v ∈ W
    · rw [glue_in hv hvρ]
      exact hT.one v hv hvρ (notMem_empty v)
    · rw [glue_out H.ρ_W hv]
      exact hG.one v (mem_sdiff.mpr ⟨hvA, hv⟩) hvs fun h' => hvR (mem_of_mem_erase h')
  · obtain ⟨rk, hrk⟩ := hG.rank
    obtain ⟨rt, hrt⟩ := hT.rank
    refine ⟨fun v => if v ∈ W then univ.sup rk + 1 + rt v else rk v, fun v x hx => ?_⟩
    by_cases hvρ : v = ρ
    · rw [hvρ, glue_root] at hx
      have := le_sup (f := rk) (mem_univ x)
      simp only [hvρ, H.ρ_W, H.q_W x hx, ite_true, ite_false]
      omega
    by_cases hv : v ∈ W
    · rw [glue_in hv hvρ] at hx
      have := hrt v x hx
      simp only [hv, hT.sub v hx, ite_true]
      omega
    · rw [glue_out H.ρ_W hv] at hx
      simpa only [hv, (hGW hx).1, ite_false] using hrk v x hx
  · rw [children_glue_out H hT hG H.s_W H.q_s]
    exact hG.child_s
  · intro v hv
    by_cases hvρ : v = ρ
    · rw [hvρ, children_glue_in H hT hG H.ρ_W]
      exact hT.child_s
    · rw [children_glue_out H hT hG (fun h' => hvρ (H.W_R v h' hv)) fun h' => H.q_R v h' hv]
      exact hG.child_R v (mem_erase.mpr ⟨hvρ, hv⟩)
  · intro v hv
    rw [children_glue_out H hT hG (fun h' => H.W_M v h' hv) fun h' => H.q_M v h' hv]
    exact hG.child_M v (mem_union_left q hv)
  · intro v hvA hvs hvR hvM
    have hvρ : v ≠ ρ := fun h' => hvR (h' ▸ H.ρ_R)
    by_cases hv : v ∈ W
    · rw [children_glue_in H hT hG hv]
      exact hT.child v hv hvρ (notMem_empty v) (notMem_empty v)
    by_cases hvq : v ∈ q
    · exact Or.inr (card_children_glue H hT hG hvq)
    · rw [children_glue_out H hT hG hv hvq]
      exact hG.child v (mem_sdiff.mpr ⟨hvA, hv⟩) hvs (fun h' => hvR (mem_of_mem_erase h'))
        fun h' => (mem_union.mp h').elim hvM hvq
  · intro x v hx
    by_cases hvρ : v = ρ
    · rw [hvρ, glue_root] at hx
      obtain ⟨w, hw⟩ := card_pos.mp ((hG.child_M x (mem_union_right M hx)).symm ▸ one_pos)
      exact hchild (mem_children.mp hw)
    by_cases hv : v ∈ W
    · exact ⟨v, fun h' => hvρ (H.W_R v hv h'), hx⟩
    · rw [glue_out H.ρ_W hv] at hx
      exact hchild hx

private theorem desc_glue (H : Hang s A R M ρ W q) (hT : IsPlanted ρ W ∅ ∅ T)
    (hG : IsPlanted s (A \ W) (R.erase ρ) (M ∪ q) G) {v : V} :
    Desc (glue ρ W q T G) ρ v ↔ v ∈ W := by
  constructor
  · intro h
    induction h with
    | refl => exact H.ρ_W
    | @tail a b _ hab ih =>
      by_contra hb
      rw [glue_out H.ρ_W hb] at hab
      exact (mem_sdiff.mp (hG.mem_left hab)).2 ih
  · intro hv
    refine (hT.desc hv).mono fun {a b} hab => ?_
    rw [glue_in (hT.mem_right hab) (hT.ne_top hab)]
    exact hab

/-- The lowest reticulations of the network left after removing a tree hung below `q`. -/
private theorem lowest_above {H : V → Finset V} (h : Hang s A R M ρ W q)
    (hG : IsPlanted s (A \ W) (R.erase ρ) (M ∪ q) G) (hρ : H ρ = q)
    (hin : ∀ v ∈ W, v ≠ ρ → H v ⊆ W) (hout : ∀ v, v ∉ W → H v = G v) :
    lowest (R.erase ρ) (M ∪ q) G = (lowest R M H).erase ρ := by
  have hGH : ∀ {a b}, a ∈ G b → a ∈ H b := fun {a b} hab => by
    rwa [hout b (mem_sdiff.mp (hG.mem_right hab)).2]
  ext σ
  rw [mem_erase, mem_lowest, mem_lowest, mem_erase, and_assoc, and_congr_right_iff]
  intro hσρ
  rw [and_congr_right_iff]
  intro hσR
  have hσW : σ ∉ W := fun h' => hσρ (h.W_R σ h' hσR)
  have key : (∀ v, Desc G σ v → v ∉ q) → ∀ v, Desc H σ v → Desc G σ v ∧ v ∉ W := by
    intro hq v hv
    induction hv with
    | refl => exact ⟨.refl, hσW⟩
    | @tail a b _ hab ih =>
      obtain ⟨hσa, haW⟩ := ih
      have hbW : b ∉ W := fun hb => by
        by_cases hbρ : b = ρ
        · rw [hbρ, hρ] at hab
          exact hq a hσa hab
        · exact haW (hin b hb hbρ hab)
      rw [hout b hbW] at hab
      exact ⟨hσa.tail hab, hbW⟩
  constructor
  · intro hs v hv
    obtain ⟨hv, hvW⟩ := key (fun v hv => fun h' => (hs v hv).2 (mem_union_right M h')) v hv
    exact ⟨fun hvR => (hs v hv).1 (mem_erase.mpr ⟨fun h' => hvW (h' ▸ h.ρ_W), hvR⟩),
      fun h' => (hs v hv).2 (mem_union_left q h')⟩
  · intro hs v hv
    have hv' : Desc H σ v := Desc.mono hGH hv
    refine ⟨fun hvR => (hs v hv').1 (mem_of_mem_erase hvR), fun h' => ?_⟩
    rcases mem_union.mp h' with h' | h'
    · exact (hs v hv').2 h'
    · exact hσρ ((hs ρ (hv'.tail (hρ ▸ h'))).1 h.ρ_R).symm

end Glue

open Classical in
/-- The descendants of `ρ`. -/
private noncomputable def lower (G : V → Finset V) (ρ : V) : Finset V := {v | Desc G ρ v}

omit [DecidableEq V] in
@[simp] private theorem mem_lower {G : V → Finset V} {ρ v : V} : v ∈ lower G ρ ↔ Desc G ρ v := by
  simp [lower]

section Split

variable {s ρ : V} {A R M : Finset V} {G : V → Finset V}

/-- The parents of a descendant other than `ρ` itself are descendants of `ρ`. -/
private theorem parents_lower (h : IsPlanted s A R M G) (hρ : ρ ∈ lowest R M G) {v : V}
    (hv : Desc G ρ v) (hvρ : v ≠ ρ) : G v ⊆ lower G ρ := by
  obtain ⟨hρR, hs⟩ := mem_lowest.mp hρ
  rcases Relation.ReflTransGen.cases_tail hv with h' | ⟨c, hc, hcv⟩
  · exact absurd h' hvρ
  · have h1 := h.one v (h.mem_right hcv) (h.ne_top hcv) fun h' => hvρ ((hs v hv).1 h')
    obtain ⟨p, hp⟩ := card_eq_one.mp h1
    intro x hx
    simp only [hp, mem_singleton] at hx hcv
    rw [hx, ← hcv, mem_lower]
    exact hc

private theorem hang_lower (ok : Admissible s A R M) (h : IsPlanted s A R M G)
    (hρ : ρ ∈ lowest R M G) : Hang s A R M ρ (lower G ρ) (G ρ) := by
  obtain ⟨hρR, hs⟩ := mem_lowest.mp hρ
  obtain ⟨rk, hrk⟩ := h.rank
  constructor
  · exact hρR
  · rw [mem_lower]
    exact .refl
  · intro v hv
    rw [mem_lower] at hv
    rcases Relation.ReflTransGen.cases_tail hv with h' | ⟨c, _, hc⟩
    · exact h' ▸ ok.R_sub hρR
    · exact h.mem_right hc
  · intro hs'
    rw [mem_lower] at hs'
    rcases Relation.ReflTransGen.cases_tail hs' with h' | ⟨c, _, hc⟩
    · exact ok.s_R (h' ▸ hρR)
    · exact h.ne_top hc rfl
  · exact fun v hv => (hs v (mem_lower.mp hv)).1
  · exact fun v hv => (hs v (mem_lower.mp hv)).2
  · exact h.sub ρ
  · intro v hv hv'
    have := (mem_lower.mp hv').rank_le hrk
    exact absurd (hrk ρ v hv) (not_lt.mpr this)
  · exact fun h' => h.child_notMem h.child_s h' hρR
  · exact fun v hv h' => h.child_notMem (h.child_R v h') hv hρR
  · exact fun v hv h' => h.child_notMem (h.child_M v h') hv hρR
  · exact h.two ρ hρR

omit [Fintype V] in
private theorem below_eq {W : Finset V} {v : V} (hv : v ∈ W) (hvρ : v ≠ ρ) : below ρ W G v = G v :=
  ite_eq_left ⟨hv, hvρ⟩

omit [Fintype V] in
private theorem above_eq {W : Finset V} {v : V} (hv : v ∉ W) : above W G v = G v := ite_eq_right hv

private theorem isPlanted_below (ok : Admissible s A R M) (h : IsPlanted s A R M G)
    (hρ : ρ ∈ lowest R M G) : IsPlanted ρ (lower G ρ) ∅ ∅ (below ρ (lower G ρ) G) := by
  have H := hang_lower ok h hρ
  have hk : ∀ {x}, x ∈ lower G ρ → children (below ρ (lower G ρ) G) x = children G x := by
    intro x hx
    ext v
    rw [mem_children, mem_children, below]
    split_ifs with hv
    · exact Iff.rfl
    · refine ⟨fun h' => absurd h' (notMem_empty x), fun h' => absurd ⟨?_, ?_⟩ hv⟩
      · rw [mem_lower] at hx ⊢
        exact hx.tail h'
      · rintro rfl
        exact H.q_W x h' hx
  constructor
  · intro v
    unfold below
    split_ifs with hv
    · exact parents_lower h hρ (mem_lower.mp hv.1) hv.2
    · exact empty_subset _
  · exact fun v hv => ite_eq_right fun h' => hv h'.1
  · exact ite_eq_right fun h' => h'.2 rfl
  · exact fun v hv => absurd hv (notMem_empty v)
  · intro v hv hvρ _
    rw [below_eq hv hvρ]
    exact h.one v (H.W_A hv) (fun h' => H.s_W (h' ▸ hv)) fun h' => hvρ (H.W_R v hv h')
  · obtain ⟨rk, hrk⟩ := h.rank
    refine ⟨rk, fun v x hx => ?_⟩
    unfold below at hx
    split_ifs at hx
    · exact hrk v x hx
    · exact absurd hx (notMem_empty x)
  · rw [hk H.ρ_W]
    exact h.child_R ρ H.ρ_R
  · exact fun v hv => absurd hv (notMem_empty v)
  · exact fun v hv => absurd hv (notMem_empty v)
  · intro v hv hvρ _ _
    rw [hk hv]
    exact h.child v (H.W_A hv) (fun h' => H.s_W (h' ▸ hv)) (fun h' => hvρ (H.W_R v hv h'))
      (H.W_M v hv)
  · exact fun x v hx => ⟨v, notMem_empty v, hx⟩

private theorem isPlanted_above (ok : Admissible s A R M) (h : IsPlanted s A R M G)
    (hρ : ρ ∈ lowest R M G) :
    IsPlanted s (A \ lower G ρ) (R.erase ρ) (M ∪ G ρ) (above (lower G ρ) G) := by
  have H := hang_lower ok h hρ
  have hcl : ∀ {x v}, x ∈ G v → x ∈ lower G ρ → v ∈ lower G ρ := by
    intro x v hx hxW
    rw [mem_lower] at hxW ⊢
    exact hxW.tail hx
  have hk : ∀ {x}, x ∉ lower G ρ → children (above (lower G ρ) G) x = (children G x).erase ρ := by
    intro x hx
    ext v
    rw [mem_children, mem_erase, mem_children, above]
    split_ifs with hv
    · refine ⟨fun h' => absurd h' (notMem_empty x), fun h' => absurd ?_ hx⟩
      exact parents_lower h hρ (mem_lower.mp hv) h'.1 h'.2
    · exact ⟨fun h' => ⟨fun h'' => hv (h'' ▸ H.ρ_W), h'⟩, fun h' => h'.2⟩
  have hk' : ∀ {x}, x ∉ lower G ρ → x ∉ G ρ → children (above (lower G ρ) G) x = children G x := by
    intro x hx hxq
    rw [hk hx, erase_eq_of_notMem]
    rwa [mem_children]
  constructor
  · intro v x hx
    unfold above at hx
    split_ifs at hx with hv
    · exact absurd hx (notMem_empty x)
    · exact mem_sdiff.mpr ⟨h.sub v hx, fun h' => hv (hcl hx h')⟩
  · intro v hv
    unfold above
    split_ifs with hvW
    · rfl
    · exact h.off v fun h' => hv (mem_sdiff.mpr ⟨h', hvW⟩)
  · rw [above_eq H.s_W]
    exact h.top
  · intro v hv
    obtain ⟨hvρ, hvR⟩ := mem_erase.mp hv
    rw [above_eq fun h' => hvρ (H.W_R v h' hvR)]
    exact h.two v hvR
  · intro v hv hvs hvR
    obtain ⟨hvA, hvW⟩ := mem_sdiff.mp hv
    rw [above_eq hvW]
    exact h.one v hvA hvs fun h' => hvR (mem_erase.mpr ⟨fun h'' => hvW (h'' ▸ H.ρ_W), h'⟩)
  · obtain ⟨rk, hrk⟩ := h.rank
    refine ⟨rk, fun v x hx => ?_⟩
    unfold above at hx
    split_ifs at hx
    · exact absurd hx (notMem_empty x)
    · exact hrk v x hx
  · rw [hk' H.s_W H.q_s]
    exact h.child_s
  · intro v hv
    obtain ⟨hvρ, hvR⟩ := mem_erase.mp hv
    rw [hk' (fun h' => hvρ (H.W_R v h' hvR)) fun h' => H.q_R v h' hvR]
    exact h.child_R v hvR
  · intro v hv
    by_cases hvq : v ∈ G ρ
    · have hρv : ρ ∈ children G v := mem_children.mpr hvq
      rw [hk (H.q_W v hvq), card_erase_of_mem hρv]
      rcases h.child v (H.q_A hvq) (fun h' => H.q_s (h' ▸ hvq)) (H.q_R v hvq) (H.q_M v hvq) with
        h' | h'
      · exact absurd (card_eq_zero.mp h' ▸ hρv) (notMem_empty _)
      · rw [h']
    · have hvM := (mem_union.mp hv).resolve_right hvq
      rw [hk' (fun h' => H.W_M v h' hvM) hvq]
      exact h.child_M v hvM
  · intro v hv hvs hvR hvM
    obtain ⟨hvA, hvW⟩ := mem_sdiff.mp hv
    rw [hk' hvW fun h' => hvM (mem_union_right M h')]
    exact h.child v hvA hvs
      (fun h' => hvR (mem_erase.mpr ⟨fun h'' => hvW (h'' ▸ H.ρ_W), h'⟩))
      fun h' => hvM (mem_union_left _ h')
  · intro x v hx
    unfold above at hx
    split_ifs at hx with hv
    · exact absurd hx (notMem_empty x)
    · obtain ⟨w, hwR, hw⟩ := h.tree x v hx
      have hwW : w ∉ lower G ρ := fun hwW =>
        hv (hcl hx (parents_lower h hρ (mem_lower.mp hwW) (fun h' => hwR (h' ▸ H.ρ_R)) hw))
      exact ⟨w, fun h' => hwR (mem_of_mem_erase h'), by rwa [above_eq hwW]⟩

private theorem glue_below_above (hρW : ρ ∈ lower G ρ) :
    glue ρ (lower G ρ) (G ρ) (below ρ (lower G ρ) G) (above (lower G ρ) G) = G := by
  funext v
  by_cases hvρ : v = ρ
  · rw [hvρ, glue_root]
  by_cases hv : v ∈ lower G ρ
  · rw [glue_in hv hvρ, below_eq hv hvρ]
  · rw [glue_out hρW hv, above_eq hv]

private theorem below_glue {W q : Finset V} {T : V → Finset V} (hT : IsPlanted ρ W ∅ ∅ T) :
    below ρ W (glue ρ W q T G) = T := by
  funext v
  by_cases hv : v ∈ W ∧ v ≠ ρ
  · rw [below_eq hv.1 hv.2, glue_in hv.1 hv.2]
  · rw [below, ite_eq_right hv]
    by_cases hvρ : v = ρ
    · rw [hvρ, hT.top]
    · rw [hT.off v fun h' => hv ⟨h', hvρ⟩]

omit [Fintype V] in
private theorem above_glue {W q : Finset V} {T : V → Finset V} (hρ : ρ ∈ W)
    (hG : ∀ v ∈ W, G v = ∅) : above W (glue ρ W q T G) = G := by
  funext v
  by_cases hv : v ∈ W
  · rw [above, ite_eq_left hv, hG v hv]
  · rw [above_eq hv, glue_out hρ hv]

end Split

omit [Fintype V] in
private theorem hang_of_subset {s ρ : V} {A R M W q : Finset V} (ok : Admissible s A R M)
    (hρ : ρ ∈ R) (hW : W ⊆ A \ insert s (R ∪ M)) (hq : q ⊆ (A \ insert s (R ∪ M)) \ W)
    (hq2 : #q = 2) :
    Hang s A R M ρ (insert ρ W) q := by
  have hX : ∀ {v}, v ∈ A \ insert s (R ∪ M) → v ∈ A ∧ v ≠ s ∧ v ∉ R ∧ v ∉ M := by
    intro v hv
    simpa [not_or] using hv
  have hWX : ∀ v ∈ W, v ∈ A ∧ v ≠ s ∧ v ∉ R ∧ v ∉ M := fun v hv => hX (hW hv)
  have hqX : ∀ v ∈ q, v ∈ A ∧ v ≠ s ∧ v ∉ R ∧ v ∉ M := fun v hv => hX (mem_sdiff.mp (hq hv)).1
  constructor
  · exact hρ
  · exact mem_insert_self ρ W
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ok.R_sub hρ
    · exact (hWX v hv).1
  · intro hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ok.s_R hρ
    · exact (hWX s hs).2.1 rfl
  · intro v hv hvR
    rcases mem_insert.mp hv with rfl | hv
    · rfl
    · exact absurd hvR (hWX v hv).2.2.1
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ok.disj v hρ
    · exact (hWX v hv).2.2.2
  · exact fun v hv => (hqX v hv).1
  · intro v hv hvW
    rcases mem_insert.mp hvW with rfl | hvW
    · exact (hqX v hv).2.2.1 hρ
    · exact (mem_sdiff.mp (hq hv)).2 hvW
  · exact fun hs => (hqX s hs).2.1 rfl
  · exact fun v hv => (hqX v hv).2.2.1
  · exact fun v hv => (hqX v hv).2.2.2
  · exact hq2

/-- A network with a chosen lowest reticulation is a planted tree hung below two vertices of a
network with one reticulation less. -/
private theorem sum_lowest {N : Type*} [AddCommMonoid N] {s : V} {A R M : Finset V}
    (ok : Admissible s A R M) (φ : ℕ → N) :
    ∑ G ∈ planted s A R M, ∑ _ρ ∈ lowest R M G, φ (#(lowest R M G) - 1) =
      ∑ ρ ∈ R, ∑ W ∈ (A \ insert s (R ∪ M)).powerset,
        ∑ q ∈ powersetCard 2 ((A \ insert s (R ∪ M)) \ W),
          #(planted ρ (insert ρ W) ∅ ∅) • ∑ G ∈ planted s (A \ insert ρ W) (R.erase ρ) (M ∪ q),
            φ #(lowest (R.erase ρ) (M ∪ q) G) := by
  classical
  have h1 : ∀ G ∈ planted s A R M, ∑ _ρ ∈ lowest R M G, φ (#(lowest R M G) - 1) =
      ∑ ρ ∈ R, if ρ ∈ lowest R M G then φ (#(lowest R M G) - 1) else 0 := by
    intro G _
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext ρ
    rw [mem_filter]
    exact ⟨fun h => ⟨(mem_lowest.mp h).1, h⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun ρ hρ => ?_
  simp only [← sum_const (M := N)]
  simp only [← sum_product', sum_sigma']
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ => glue ρ (insert ρ x.1) x.2.1 x.2.2.1 x.2.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨W, q, T, G⟩ hx
    simp only [mem_sigma, mem_powerset, mem_powersetCard, mem_product, mem_planted] at hx
    obtain ⟨hW, ⟨hq, hq2⟩, hT, hG⟩ := hx
    have H := hang_of_subset ok hρ hW hq hq2
    rw [mem_filter, mem_planted, mem_lowest]
    refine ⟨isPlanted_glue H hT hG, hρ, fun v hv => ?_⟩
    have hvW := (desc_glue H hT hG).mp hv
    exact ⟨H.W_R v hvW, H.W_M v hvW⟩
  · rintro ⟨W, q, T, G⟩ hx ⟨W', q', T', G'⟩ hx' heq
    simp only [mem_sigma, mem_powerset, mem_powersetCard, mem_product, mem_planted] at hx hx' heq
    obtain ⟨hW, ⟨hq, hq2⟩, hT, hG⟩ := hx
    obtain ⟨hW', ⟨hq', hq2'⟩, hT', hG'⟩ := hx'
    have H := hang_of_subset ok hρ hW hq hq2
    have H' := hang_of_subset ok hρ hW' hq' hq2'
    have hWW : insert ρ W = insert ρ W' := by
      ext v
      rw [← desc_glue H hT hG, heq, desc_glue H' hT' hG']
    have hρW : ∀ {U : Finset V}, U ⊆ A \ insert s (R ∪ M) → ρ ∉ U := fun hU h' => by
      have := hU h'
      simp [hρ] at this
    have hWW' : W = W' := by
      rw [← erase_insert (hρW hW), ← erase_insert (hρW hW'), hWW]
    subst hWW'
    have hqq : q = q' := by
      have := congrFun heq ρ
      rwa [glue_root, glue_root] at this
    subst hqq
    have hTT : T = T' := by
      rw [← below_glue (G := G) (q := q) hT, heq, below_glue hT']
    have hoff : ∀ v ∈ insert ρ W, v ∉ A \ insert ρ W := fun v hv h' => (mem_sdiff.mp h').2 hv
    have hGG : G = G' := by
      rw [← above_glue (T := T) (q := q) H.ρ_W fun v hv => hG.off v (hoff v hv), heq,
        above_glue H.ρ_W fun v hv => hG'.off v (hoff v hv)]
    subst hTT hGG
    rfl
  · intro G hG
    rw [mem_filter, mem_planted] at hG
    obtain ⟨h, hs⟩ := hG
    have H := hang_lower ok h hs
    have hins := insert_erase H.ρ_W
    have hX : ∀ {v}, v ∈ A → v ≠ s → v ∉ R → v ∉ M → v ∈ A \ insert s (R ∪ M) := by
      intro v h1 h2 h3 h4
      simp [h1, h2, h3, h4]
    refine ⟨⟨(lower G ρ).erase ρ, G ρ, below ρ (lower G ρ) G, above (lower G ρ) G⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_powerset, mem_powersetCard, mem_product, mem_planted]
      rw [hins]
      refine ⟨?_, ⟨?_, H.q_card⟩, isPlanted_below ok h hs, isPlanted_above ok h hs⟩
      · intro v hv
        obtain ⟨hvρ, hvW⟩ := mem_erase.mp hv
        exact hX (H.W_A hvW) (fun h' => H.s_W (h' ▸ hvW)) (fun h' => hvρ (H.W_R v hvW h'))
          (H.W_M v hvW)
      · intro v hv
        exact mem_sdiff.mpr ⟨hX (H.q_A hv) (fun h' => H.q_s (h' ▸ hv)) (H.q_R v hv) (H.q_M v hv),
          fun h' => H.q_W v hv (mem_of_mem_erase h')⟩
    · simp only
      rw [hins]
      exact glue_below_above H.ρ_W
  · rintro ⟨W, q, T, G⟩ hx
    simp only [mem_sigma, mem_powerset, mem_powersetCard, mem_product, mem_planted] at hx
    obtain ⟨hW, ⟨hq, hq2⟩, hT, hG⟩ := hx
    have H := hang_of_subset ok hρ hW hq hq2
    simp only
    have hmem : ρ ∈ lowest R M (glue ρ (insert ρ W) q T G) := by
      rw [mem_lowest]
      refine ⟨hρ, fun v hv => ?_⟩
      have hvW := (desc_glue H hT hG).mp hv
      exact ⟨H.W_R v hvW, H.W_M v hvW⟩
    rw [lowest_above H hG glue_root (fun v hv hvρ => ?_) (fun v hv => glue_out H.ρ_W hv),
      card_erase_of_mem hmem]
    rw [glue_in hv hvρ]
    exact hT.sub v

/-! ### The number of planted binary trees -/

/-- The number of planted binary trees on `n` vertices with a given sentinel, divided by
`(n - 1)!`. -/
private def treeCoeff (n : ℕ) : ℚ :=
  if n % 2 = 0 ∧ n ≠ 0 then (catalan (n / 2 - 1) : ℚ) / 2 ^ (n / 2 - 1) else 0

private theorem treeCoeff_even (i : ℕ) : treeCoeff (2 * i + 2) = (catalan i : ℚ) / 2 ^ i := by
  have h1 : (2 * i + 2) % 2 = 0 ∧ 2 * i + 2 ≠ 0 := by omega
  have h2 : (2 * i + 2) / 2 - 1 = i := by omega
  rw [treeCoeff, ite_eq_left h1, h2]

private theorem treeCoeff_odd (i : ℕ) : treeCoeff (2 * i + 1) = 0 := by
  rw [treeCoeff, ite_eq_right (by omega)]

private theorem treeCoeff_zero : treeCoeff 0 = 0 := by
  rw [treeCoeff, ite_eq_right (by omega)]

private theorem treeCoeff_rec (n : ℕ) :
    ((n : ℚ) + 3) * treeCoeff (n + 3) = 2 * n * treeCoeff (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · rw [show 2 * i + 3 = 2 * (i + 1) + 1 by ring, treeCoeff_odd, treeCoeff_odd]
    ring
  · rw [show 2 * i + 1 + 3 = 2 * (i + 1) + 2 by ring, show 2 * i + 1 + 1 = 2 * i + 2 by ring,
      treeCoeff_even, treeCoeff_even]
    have h1 := succ_mul_catalan_eq_centralBinom i
    have h2 := succ_mul_catalan_eq_centralBinom (i + 1)
    have h3 := Nat.succ_mul_centralBinom_succ i
    have h4 : ((i : ℚ) + 1) * catalan i = Nat.centralBinom i := by exact_mod_cast h1
    have h5 : ((i : ℚ) + 1 + 1) * catalan (i + 1) = Nat.centralBinom (i + 1) := by
      exact_mod_cast h2
    have h6 : ((i : ℚ) + 1) * Nat.centralBinom (i + 1) =
        2 * (2 * i + 1) * Nat.centralBinom i := by exact_mod_cast h3
    have h7 : ((i : ℚ) + 1) ≠ 0 := by positivity
    have h8 : ((i : ℚ) + 2) * catalan (i + 1) = 2 * (2 * i + 1) * catalan i := by
      apply mul_left_cancel₀ h7
      linear_combination ((i : ℚ) + 1) * h5 + h6 - 2 * (2 * (i : ℚ) + 1) * h4
    rw [pow_succ]
    push_cast
    field_simp
    linear_combination 2 * h8

private theorem planted_eq_empty {s : V} {A R M : Finset V} (hs : s ∈ A) (hA : #A ≤ 1) :
    planted s A R M = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro G hG
  rw [mem_planted] at hG
  obtain ⟨c, hc⟩ := card_pos.mp (hG.child_s.symm ▸ one_pos)
  rw [mem_children] at hc
  exact hG.ne_top hc (card_le_one.mp hA _ (hG.mem_right hc) _ hs)

private theorem card_planted_pair {s c : V} (hc : c ≠ s) : #(planted s {s, c} ∅ ∅) = 1 := by
  rw [card_eq_one]
  refine ⟨fun v => if v = c then {s} else ∅, ?_⟩
  ext G
  rw [mem_planted, mem_singleton]
  constructor
  · intro h
    funext v
    by_cases hv : v = c
    · subst hv
      obtain ⟨p, hp⟩ := h.nonempty (v := v) (by simp) hc
      have h1 := h.one v (by simp) hc (notMem_empty v)
      have h2 := h.ne hp
      have h3 := h.mem_left hp
      have h4 : p = s := by simpa [h2] using h3
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      rw [hx, mem_singleton] at hp
      simp [hx, ← hp, h4]
    · by_cases hvs : v = s
      · subst hvs
        simp [h.top, hv]
      · simp [hv, h.off v (by simp [hv, hvs])]
  · rintro rfl
    have hk : ∀ x, children (fun v => if v = c then ({s} : Finset V) else ∅) x =
        if x = s then {c} else ∅ := by
      intro x
      ext v
      by_cases hv : v = c <;> by_cases hx : x = s <;> simp [hv, hx]
    constructor
    · intro v
      split_ifs <;> simp
    · intro v hv
      have : v ≠ c := by
        rintro rfl
        simp at hv
      simp [this]
    · simp [Ne.symm hc]
    · simp
    · intro v hv hvs _
      have : v = c := by simpa [hvs] using hv
      simp [this]
    · refine ⟨fun v => if v = c then 1 else 0, fun v x hx => ?_⟩
      by_cases hv : v = c
      · have : x = s := by simpa [hv] using hx
        simp [hv, this, Ne.symm hc]
      · simp [hv] at hx
    · simp [hk]
    · simp
    · simp
    · intro v _ hvs _ _
      simp [hk, hvs]
    · exact fun x v hx => ⟨v, notMem_empty v, hx⟩

/-- The number of planted binary trees on `A` with a given sentinel. -/
private theorem card_planted_empty (s : V) (A : Finset V) (hs : s ∈ A) :
    (#(planted s A ∅ ∅) : ℚ) = (#A - 1).factorial * treeCoeff #A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    have hpos := card_pos.mpr ⟨s, hs⟩
    rcases Nat.lt_or_ge 2 #A with hA | hA
    · obtain ⟨n, hn⟩ : ∃ n, #A = n + 3 := ⟨#A - 3, by omega⟩
      have h1 := card_mul_card_planted hs hA
      have h2 : ∀ l ∈ A.erase s, ∀ p ∈ (A.erase s).erase l,
          (#(planted s (A.erase l) ∅ {p}) : ℚ) = n.factorial * treeCoeff (n + 1) * n := by
        intro l hl p hp
        simp only [mem_erase] at hl hp
        have ok : Admissible s (A.erase l) ∅ {p} :=
          ⟨mem_erase.mpr ⟨Ne.symm hl.1, hs⟩, empty_subset _,
            singleton_subset_iff.mpr (mem_erase.mpr ⟨hp.1, hp.2.2⟩), notMem_empty s,
            fun h => hp.2.1 (mem_singleton.mp h).symm, fun v hv => absurd hv (notMem_empty v)⟩
        have hc1 : #(A.erase l) = n + 2 := by
          rw [card_erase_of_mem hl.2, hn]
          rfl
        have hc2 : #((A.erase l).erase p) = n + 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hp.1, hp.2.2⟩), hc1]
          rfl
        have h3 := card_planted_mark ok (mem_singleton_self p)
        rw [hc1, card_empty, show ({p} : Finset V).erase p = ∅ by simp] at h3
        have h4 := ih _ (by omega) ((A.erase l).erase p)
          (mem_erase.mpr ⟨Ne.symm hp.2.1, mem_erase.mpr ⟨Ne.symm hl.1, hs⟩⟩) rfl
        rw [h3, Nat.cast_mul, h4, hc2]
        simp
      have h5 : (#A : ℚ) * #(planted s A ∅ ∅) = 2 * ∑ l ∈ A.erase s, ∑ p ∈ (A.erase s).erase l,
          (#(planted s (A.erase l) ∅ {p}) : ℚ) := by exact_mod_cast h1
      have h6 : ∀ l ∈ A.erase s, ∑ p ∈ (A.erase s).erase l,
          (#(planted s (A.erase l) ∅ {p}) : ℚ) =
            (n + 1) * (n.factorial * treeCoeff (n + 1) * n) := by
        intro l hl
        rw [sum_congr rfl (h2 l hl), sum_const, card_erase_of_mem hl, card_erase_of_mem hs, hn,
          nsmul_eq_mul]
        push_cast
        ring
      rw [sum_congr rfl h6, sum_const, card_erase_of_mem hs, hn, nsmul_eq_mul] at h5
      rw [hn, show n + 3 - 1 = n + 1 + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]
      have h7 := treeCoeff_rec n
      have h8 : ((n : ℚ) + 3) ≠ 0 := by positivity
      apply mul_left_cancel₀ h8
      push_cast at h5 ⊢
      linear_combination h5 - ((n : ℚ) + 1 + 1) * ((n : ℚ) + 1) * n.factorial * h7
    · rcases Nat.lt_or_ge 1 #A with h1 | h1
      · have h2 : #A = 2 := by omega
        obtain ⟨c, hc⟩ : ∃ c, A.erase s = {c} := card_eq_one.mp (by rw [card_erase_of_mem hs, h2])
        have hcs : c ≠ s := by
          have : c ∈ A.erase s := hc ▸ mem_singleton_self c
          exact ne_of_mem_erase this
        have hAc : A = {s, c} := by rw [← insert_erase hs, hc]
        rw [h2, hAc, card_planted_pair hcs, show (2 : ℕ) = 2 * 0 + 2 by rfl, treeCoeff_even]
        simp
      · have h2 : #A = 2 * 0 + 1 := by omega
        rw [planted_eq_empty hs h1, h2, treeCoeff_odd]
        simp

/-! ### Normalized counts -/

section Counts

open PowerSeries

private theorem coeff_natCast_mul (c n : ℕ) (f : ℚ⟦X⟧) :
    coeff n ((c : ℚ⟦X⟧) * f) = c * coeff n f := by
  rw [← map_natCast C, coeff_C_mul]

private theorem coeff_ofNat_mul (c n : ℕ) [c.AtLeastTwo] (f : ℚ⟦X⟧) :
    coeff n ((ofNat(c) : ℚ⟦X⟧) * f) = ofNat(c) * coeff n f :=
  coeff_natCast_mul c n f

/-- The derivation `X * d/dX`, which multiplies the coefficient of `X ^ n` by `n`. -/
private noncomputable def θ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative

private theorem coeff_θ (n : ℕ) (f : ℚ⟦X⟧) : coeff n (θ f) = n * coeff n f := by
  change coeff n (X * derivative f) = _
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- The power series with the coefficients `treeCoeff`. -/
private noncomputable def treeSeries : ℚ⟦X⟧ := PowerSeries.mk treeCoeff

variable (V) in
/-- The coefficient of `X ^ n` in `f` is `1 / n!` times the number of planted networks on `n` given
vertices besides the sentinel with `k` reticulations and `m` vertices in `M`, each counted with the
number of its `j`-tuples of distinct lowest reticulations. The second clause states this for each
choice of `R` and `M`, by symmetry. -/
private def Counts (j k m : ℕ) (f : ℚ⟦X⟧) : Prop :=
  (∀ n < k + m, coeff n f = 0) ∧
    ∀ (s : V) (A R M : Finset V), Admissible s A R M → #R = k → #M = m →
      ∑ G ∈ planted s A R M, ((#(lowest R M G)).descFactorial j : ℚ) =
        k.factorial * m.factorial * (#A - 1 - k - m).factorial * coeff (#A - 1) f

private theorem Counts.zero_of_lt {j k m : ℕ} (h : k < j) : Counts V j k m 0 := by
  refine ⟨fun n _ => by simp, fun s A R M _ hR _ => ?_⟩
  rw [map_zero, mul_zero]
  refine sum_eq_zero fun G _ => ?_
  rw [Nat.descFactorial_of_lt (lt_of_le_of_lt card_lowest_le (hR ▸ h)), Nat.cast_zero]

private theorem counts_tree {f : ℚ⟦X⟧} (hf : X * f = treeSeries) : Counts V 0 0 0 f := by
  refine ⟨fun n hn => absurd hn (by omega), fun s A R M ok hR hM => ?_⟩
  rw [card_eq_zero] at hR hM
  subst hR hM
  have h1 : coeff (#A - 1) f = treeCoeff #A := by
    have := congrArg (coeff (#A - 1 + 1)) hf
    rwa [coeff_succ_X_mul, treeSeries, coeff_mk,
      Nat.sub_add_cancel (card_pos.mpr ⟨s, ok.s_mem⟩)] at this
  simp only [Nat.descFactorial_zero, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one]
  rw [card_planted_empty s A ok.s_mem, h1]
  simp

/-- One more vertex in `M`. -/
private theorem Counts.mark {k m : ℕ} {f : ℚ⟦X⟧} (h : Counts V 0 k m f) :
    ∃ g, ((m : ℚ⟦X⟧) + 1) * g = X * (θ f - (k : ℚ⟦X⟧) * f) ∧ Counts V 0 k (m + 1) g := by
  have hm : (m + 1 : ℚ) ≠ 0 := by positivity
  have hc : ∀ n, coeff (n + 1) (C ((m + 1 : ℚ)⁻¹) * (X * (θ f - (k : ℚ⟦X⟧) * f))) =
      (m + 1 : ℚ)⁻¹ * ((n - k) * coeff n f) := by
    intro n
    rw [coeff_C_mul, coeff_succ_X_mul, map_sub, coeff_θ, coeff_natCast_mul]
    ring
  refine ⟨C ((m + 1 : ℚ)⁻¹) * (X * (θ f - (k : ℚ⟦X⟧) * f)), ?_, fun n hn => ?_,
    fun s A R M ok hR hM => ?_⟩
  · rw [← map_natCast C m, ← map_one C, ← map_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hm,
      map_one, one_mul]
  · rcases n with _ | n
    · simp
    · rw [hc, h.1 n (by omega)]
      ring
  · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < #M by omega)
    have hle := ok.card_le
    obtain ⟨x, hx⟩ : ∃ x, #A = x + k + m + 2 := ⟨#A - (k + m + 2), by omega⟩
    have ok' : Admissible s (A.erase u) R (M.erase u) :=
      ⟨mem_erase.mpr ⟨fun h' => ok.s_M (h' ▸ hu), ok.s_mem⟩,
        fun v hv => mem_erase.mpr ⟨fun h' => ok.disj v hv (h' ▸ hu), ok.R_sub hv⟩,
        erase_subset_erase u ok.M_sub, ok.s_R, fun h' => ok.s_M (mem_of_mem_erase h'),
        fun v hv h' => ok.disj v hv (mem_of_mem_erase h')⟩
    have h1 := h.2 s (A.erase u) R (M.erase u) ok' hR (by rw [card_erase_of_mem hu, hM]; rfl)
    simp only [Nat.descFactorial_zero, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one] at h1 ⊢
    rw [card_planted_mark ok hu, Nat.cast_mul, h1, card_erase_of_mem (ok.M_sub hu), hx, hR,
      show x + k + m + 2 - 1 - 1 - k - m = x by omega,
      show x + k + m + 2 - 1 - k - (m + 1) = x by omega,
      show x + k + m + 2 - 2 - k = x + m by omega,
      show x + k + m + 2 - 1 - 1 = x + k + m by omega,
      show x + k + m + 2 - 1 = x + k + m + 1 by omega, hc, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- One more reticulation, chosen among the lowest ones. -/
private theorem Counts.peel {j k m : ℕ} {f : ℚ⟦X⟧} (h : Counts V j k (m + 2) f) (c : ℕ)
    (hc : (m + 2).choose 2 = c) :
    Counts V (j + 1) (k + 1) m ((c : ℚ⟦X⟧) * (treeSeries * f)) := by
  refine ⟨fun n hn => ?_, fun s A R M ok hR hM => ?_⟩
  · rw [coeff_natCast_mul, coeff_mul, sum_eq_zero, mul_zero]
    rintro ⟨a, b⟩ hab
    rw [mem_antidiagonal] at hab
    rw [h.1 b (by simp only at hab; omega), mul_zero]
  · have hle := ok.card_le
    obtain ⟨x, hx⟩ : ∃ x, #A = x + k + m + 2 := ⟨#A - (k + m + 2), by omega⟩
    have hXc : #(A \ insert s (R ∪ M)) = x := by
      rw [card_sdiff_of_subset ok.union_sub, ok.card_union]
      omega
    have h1 : ∀ G ∈ planted s A R M, ((#(lowest R M G)).descFactorial (j + 1) : ℚ) =
        ∑ _ρ ∈ lowest R M G, ((#(lowest R M G) - 1).descFactorial j : ℚ) := by
      intro G _
      rw [sum_const, nsmul_eq_mul]
      cases #(lowest R M G) with
      | zero => simp
      | succ c =>
        rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
        push_cast
        rfl
    rw [sum_congr rfl h1, sum_lowest ok fun c => (c.descFactorial j : ℚ)]
    have h2 : ∀ ρ ∈ R, ∀ W ∈ (A \ insert s (R ∪ M)).powerset,
        ∀ q ∈ powersetCard 2 ((A \ insert s (R ∪ M)) \ W),
          (#(planted ρ (insert ρ W) ∅ ∅) • ∑ G ∈ planted s (A \ insert ρ W) (R.erase ρ) (M ∪ q),
            ((#(lowest (R.erase ρ) (M ∪ q) G)).descFactorial j : ℚ)) =
          (#W).factorial * treeCoeff (#W + 1) * (k.factorial * (m + 2).factorial *
            (x - #W - 2).factorial * coeff (x + k + m - #W) f) := by
      intro ρ hρ W hW q hq
      rw [mem_powerset] at hW
      obtain ⟨hq, hq2⟩ := mem_powersetCard.mp hq
      have H := hang_of_subset ok hρ hW hq hq2
      have hρW : ρ ∉ W := fun h' => by simpa [hρ] using hW h'
      have hWx : #W ≤ x := hXc ▸ card_le_card hW
      have ok' : Admissible s (A \ insert ρ W) (R.erase ρ) (M ∪ q) := by
        refine ⟨mem_sdiff.mpr ⟨ok.s_mem, H.s_W⟩, fun v hv => ?_, fun v hv => ?_,
          fun h' => ok.s_R (mem_of_mem_erase h'),
          fun h' => (mem_union.mp h').elim ok.s_M H.q_s, fun v hv h' => ?_⟩
        · obtain ⟨hvρ, hvR⟩ := mem_erase.mp hv
          exact mem_sdiff.mpr ⟨ok.R_sub hvR, fun h' => hvρ (H.W_R v h' hvR)⟩
        · rcases mem_union.mp hv with hv | hv
          · exact mem_sdiff.mpr ⟨ok.M_sub hv, fun h' => H.W_M v h' hv⟩
          · exact mem_sdiff.mpr ⟨H.q_A hv, H.q_W v hv⟩
        · have hvR := mem_of_mem_erase hv
          exact (mem_union.mp h').elim (ok.disj v hvR) fun h'' => H.q_R v h'' hvR
      have h3 := h.2 s _ _ _ ok' (by rw [card_erase_of_mem hρ, hR]; rfl)
        (by rw [card_union_of_disjoint (disjoint_right.mpr H.q_M), hM, hq2])
      rw [nsmul_eq_mul, h3, card_planted_empty ρ _ (mem_insert_self ρ W),
        card_sdiff_of_subset H.W_A, card_insert_of_notMem hρW, hx, Nat.add_sub_cancel,
        show x + k + m + 2 - (#W + 1) - 1 - k - (m + 2) = x - #W - 2 by omega,
        show x + k + m + 2 - (#W + 1) - 1 = x + k + m - #W by omega]
    rw [sum_congr rfl fun ρ hρ => sum_congr rfl fun W hW => sum_congr rfl (h2 ρ hρ W hW)]
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℚ, ∀ w, g w = ((x - w).choose 2 : ℚ) *
        (w.factorial * treeCoeff (w + 1) * (k.factorial * (m + 2).factorial *
          (x - w - 2).factorial * coeff (x + k + m - w) f)) := ⟨_, fun _ => rfl⟩
    have h3 : ∀ W ∈ (A \ insert s (R ∪ M)).powerset,
        ∑ _q ∈ powersetCard 2 ((A \ insert s (R ∪ M)) \ W),
          ((#W).factorial * treeCoeff (#W + 1) * (k.factorial * (m + 2).factorial *
            (x - #W - 2).factorial * coeff (x + k + m - #W) f) : ℚ) = g #W := by
      intro W hW
      rw [mem_powerset] at hW
      rw [sum_const, card_powersetCard, card_sdiff_of_subset hW, hXc, nsmul_eq_mul, hg]
    have h4 : ∑ a ∈ range (x + k + m + 1 + 1),
        coeff a treeSeries * coeff (x + k + m + 1 - a) f =
          ∑ w ∈ range (x + 1), treeCoeff (w + 1) * coeff (x + k + m - w) f := by
      rw [sum_range_succ', treeSeries, coeff_mk, treeCoeff_zero, zero_mul, add_zero]
      symm
      refine sum_subset_zero_on_sdiff (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
      · rw [mem_range] at hw ⊢
        omega
      · rw [mem_sdiff, mem_range, mem_range] at hw
        rw [h.1 _ (by omega), mul_zero]
      · rw [coeff_mk, show x + k + m + 1 - (w + 1) = x + k + m - w by omega]
    rw [sum_congr rfl fun ρ _ => sum_congr rfl h3, sum_const, hR, sum_powerset_apply_card, hXc,
      nsmul_eq_mul, hx, show x + k + m + 2 - 1 - (k + 1) - m = x by omega,
      show x + k + m + 2 - 1 = x + k + m + 1 by omega, coeff_natCast_mul, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a treeSeries * coeff b f) (x + k + m + 1), h4, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    rw [nsmul_eq_mul, hg, Nat.factorial_succ k, ← hc]
    have h5 : ((m + 2).factorial : ℚ) = (m + 2).choose 2 * 2 * m.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ m + 2 by omega)
      rw [Nat.add_sub_cancel, Nat.factorial_two] at this
      exact_mod_cast this.symm
    rcases Nat.lt_or_ge (x - w) 2 with hlt | hge
    · rw [h.1 _ (by omega : x + k + m - w < k + (m + 2))]
      ring
    · have h6 : ((x - w).choose 2 : ℚ) * 2 * (x - w - 2).factorial = (x - w).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial hge
        rw [Nat.factorial_two] at this
        exact_mod_cast this
      have h7 : (x.choose w : ℚ) * w.factorial * (x - w).factorial = x.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show w ≤ x by omega)
      rw [h5, ← h7, ← h6]
      push_cast
      ring

private theorem lowest_nonempty {s : V} {A R : Finset V} {G : V → Finset V}
    (h : IsPlanted s A R ∅ G) (hR : R.Nonempty) : (lowest R ∅ G).Nonempty := by
  obtain ⟨rk, hrk⟩ := h.rank
  obtain ⟨ρ, hρ, hmax⟩ := exists_max_image R rk hR
  refine ⟨ρ, mem_lowest.mpr ⟨hρ, fun v hv => ⟨fun hvR => ?_, notMem_empty v⟩⟩⟩
  rcases Relation.ReflTransGen.cases_tail hv with h' | ⟨c, hc, hcv⟩
  · exact h'
  · have h1 := Desc.rank_le hrk hc
    have h2 := hrk v c hcv
    exact absurd (hmax v hvR) (by omega)

/-- Inclusion and exclusion over the lowest reticulations, of which there are at least one and at
most `k`. -/
private theorem Counts.of_lowest {k : ℕ} {f₁ f₂ f₃ : ℚ⟦X⟧} (h₁ : Counts V 1 k 0 f₁)
    (h₂ : Counts V 2 k 0 f₂) (h₃ : Counts V 3 k 0 f₃) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    ∃ g, 6 * g = 6 * f₁ - 3 * f₂ + f₃ ∧ Counts V 0 k 0 g := by
  have hc : ∀ n, coeff n (C (1 / 6 : ℚ) * (6 * f₁ - 3 * f₂ + f₃)) =
      coeff n f₁ - 1 / 2 * coeff n f₂ + 1 / 6 * coeff n f₃ := by
    intro n
    rw [coeff_C_mul, map_add, map_sub, coeff_ofNat_mul, coeff_ofNat_mul]
    ring
  refine ⟨C (1 / 6 : ℚ) * (6 * f₁ - 3 * f₂ + f₃), ?_, fun n hn => ?_, fun s A R M ok hR hM => ?_⟩
  · rw [← mul_assoc, ← map_ofNat C 6, ← map_mul]
    norm_num
  · rw [hc, h₁.1 n hn, h₂.1 n hn, h₃.1 n hn]
    ring
  · have : ∑ G ∈ planted s A R M, ((#(lowest R M G)).descFactorial 0 : ℚ) =
        ∑ G ∈ planted s A R M, ((#(lowest R M G)).descFactorial 1 : ℚ) -
          1 / 2 * ∑ G ∈ planted s A R M, ((#(lowest R M G)).descFactorial 2 : ℚ) +
          1 / 6 * ∑ G ∈ planted s A R M, ((#(lowest R M G)).descFactorial 3 : ℚ) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun G hG => ?_
      rw [card_eq_zero] at hM
      subst hM
      have h1 := card_pos.mpr
        (lowest_nonempty (mem_planted.mp hG) (card_pos.mp (hR.symm ▸ hk)))
      have h2 := card_lowest_le (R := R) (M := ∅) (G := G)
      rw [hR] at h2
      have h3 := h2.trans hk3
      generalize #(lowest R ∅ G) = c at h1 h3
      interval_cases c <;> norm_num [Nat.descFactorial]
    rw [this, h₁.2 s A R M ok hR hM, h₂.2 s A R M ok hR hM, h₃.2 s A R M ok hR hM, hc]
    ring

end Counts

/-! ### The power series of the planted binary trees -/

section Series

open PowerSeries

private theorem θ_X : θ (X : ℚ⟦X⟧) = X := by
  change (X : ℚ⟦X⟧) * derivative X = X
  rw [derivative_X, mul_one]

private theorem θ_natCast_mul (c : ℕ) (f : ℚ⟦X⟧) : θ ((c : ℚ⟦X⟧) * f) = c * θ f := by
  ext n
  rw [coeff_θ, coeff_natCast_mul, coeff_natCast_mul, coeff_θ]
  ring

private theorem θ_ofNat_mul (c : ℕ) [c.AtLeastTwo] (f : ℚ⟦X⟧) :
    θ ((ofNat(c) : ℚ⟦X⟧) * f) = ofNat(c) * θ f :=
  θ_natCast_mul c f

private theorem ofNat_ne_zero (c : ℕ) [c.AtLeastTwo] : (ofNat(c) : ℚ⟦X⟧) ≠ 0 := by
  rw [← map_ofNat C c, Ne, map_eq_zero_iff C C_injective]
  exact OfNat.ofNat_ne_zero c

/-- Uniqueness for a linear differential equation. -/
private theorem eq_zero_of_θ_eq {U : ℚ⟦X⟧} (h0 : coeff 0 U = 0)
    (h : (1 - 2 * X ^ 2) * θ U = -4 * X ^ 2 * U) : U = 0 := by
  have h1 : θ U = X * (X * (2 * θ U)) - X * (X * (4 * U)) := by linear_combination h
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h2 := congrArg (coeff n) h1
    rw [coeff_θ, map_sub] at h2
    match n with
    | 0 => exact h0
    | 1 => simpa using h2
    | n + 2 =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_ofNat_mul,
        coeff_ofNat_mul, coeff_θ, ih n (by omega)] at h2
      refine (mul_eq_zero.mp (h2.trans (by ring))).resolve_left ?_
      exact_mod_cast (n + 1).succ_ne_zero

private theorem θ_treeSeries : (1 - 2 * X ^ 2) * θ treeSeries = 2 * X ^ 2 * (1 - treeSeries) := by
  have h1 : θ treeSeries = X * (X * (2 * θ treeSeries)) + X * (X * (2 * 1)) -
      X * (X * (2 * treeSeries)) := by
    ext n
    rw [coeff_θ, map_sub, map_add]
    match n with
    | 0 => simp
    | 1 =>
      rw [treeSeries, coeff_mk, treeCoeff_odd 0]
      simp
    | n + 2 =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
        coeff_succ_X_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_θ, treeSeries,
        coeff_mk, coeff_mk, coeff_one]
      rcases n with _ | n
      · rw [treeCoeff_zero, show 0 + 2 = 2 * 0 + 2 by rfl, treeCoeff_even]
        norm_num
      · have := treeCoeff_rec n
        push_cast
        rw [show n + 1 + 2 = n + 3 by ring]
        linear_combination this
  linear_combination h1

/-- The power series `Q = (1 - 2 * X ^ 2) ^ (-1 / 2)`, the inverse of `1 - treeSeries`. -/
private structure IsInvSqrt (Q : ℚ⟦X⟧) : Prop where
  inv : Q * (1 - treeSeries) = 1
  sq : Q ^ 2 * (1 - 2 * X ^ 2) = 1
  θ_eq : θ Q = Q ^ 3 - Q

private theorem exists_isInvSqrt : ∃ Q, IsInvSqrt Q := by
  have h1 : (1 - treeSeries) ^ 2 = 1 - 2 * X ^ 2 := by
    rw [← sub_eq_zero]
    apply eq_zero_of_θ_eq
    · simp [treeSeries, treeCoeff_zero]
    · have h2 : θ ((1 - treeSeries) ^ 2 - (1 - 2 * X ^ 2)) =
          -2 * (1 - treeSeries) * θ treeSeries + 4 * X ^ 2 := by
        rw [show ((1 - treeSeries) ^ 2 - (1 - 2 * X ^ 2) : ℚ⟦X⟧) =
          treeSeries * treeSeries - treeSeries - treeSeries + (X * X + X * X) by ring]
        simp only [map_sub, map_add, Derivation.leibniz, θ_X, smul_eq_mul]
        ring
      rw [h2]
      linear_combination -2 * (1 - treeSeries) * θ_treeSeries
  have h2 := PowerSeries.inv_mul_cancel (1 - treeSeries) (by simp [treeSeries, treeCoeff_zero])
  generalize (1 - treeSeries)⁻¹ = Q at h2
  have h3 : Q ^ 2 * (1 - 2 * X ^ 2) = 1 := by
    linear_combination -Q ^ 2 * h1 + (Q * (1 - treeSeries) + 1) * h2
  refine ⟨Q, h2, h3, ?_⟩
  have h4 := congrArg θ h2
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul] at h4
  linear_combination Q * h4 + (2 * X ^ 2 * Q ^ 3 - θ Q) * h2 + Q ^ 4 * θ_treeSeries -
    (Q ^ 2 * θ treeSeries + Q) * h3

namespace IsInvSqrt

private theorem θ_mono {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) (a b : ℕ) :
    θ (X ^ a * Q ^ b) =
      ((a : ℚ⟦X⟧) - (b : ℚ⟦X⟧)) * (X ^ a * Q ^ b) + (b : ℚ⟦X⟧) * (X ^ a * Q ^ (b + 2)) := by
  have h1 : θ (X ^ a) = (a : ℚ⟦X⟧) * X ^ a := by
    rw [Derivation.leibniz_pow, θ_X, smul_eq_mul, nsmul_eq_mul]
    cases a with
    | zero => simp
    | succ a => rw [Nat.add_sub_cancel, pow_succ]
  have h2 : θ (Q ^ b) = (b : ℚ⟦X⟧) * (Q ^ (b + 2) - Q ^ b) := by
    rw [Derivation.leibniz_pow, h.θ_eq, smul_eq_mul, nsmul_eq_mul]
    cases b with
    | zero => simp
    | succ b =>
      rw [Nat.add_sub_cancel]
      ring
  rw [Derivation.leibniz, h1, h2, smul_eq_mul, smul_eq_mul]
  ring

private theorem two_mul_mono {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) (a b : ℕ) :
    2 * (X ^ (a + 2) * Q ^ (b + 2)) = X ^ a * Q ^ (b + 2) - X ^ a * Q ^ b := by
  linear_combination -X ^ a * Q ^ b * h.sq

private theorem coeff_right {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) (a b n : ℕ) :
    (b : ℚ) * coeff n (X ^ a * Q ^ (b + 2)) =
      ((n : ℚ) - a + b) * coeff n (X ^ a * Q ^ b) := by
  have := congrArg (coeff n) (h.θ_mono a b)
  rw [coeff_θ, sub_mul, map_add, map_sub, coeff_natCast_mul, coeff_natCast_mul,
    coeff_natCast_mul] at this
  linear_combination -this

private theorem coeff_diag {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) (a b j n : ℕ) :
    (∏ i ∈ range j, 2 * ((b : ℚ) + 2 * i)) * coeff n (X ^ (a + 2 * j) * Q ^ (b + 2 * j)) =
      (∏ i ∈ range j, ((n : ℚ) - a - 2 * i)) * coeff n (X ^ a * Q ^ b) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := congrArg (coeff n) (h.two_mul_mono (a + 2 * j) (b + 2 * j))
    have h2 := h.coeff_right (a + 2 * j) (b + 2 * j) n
    rw [coeff_ofNat_mul, map_sub] at h1
    push_cast at h2
    rw [prod_range_succ, prod_range_succ, show a + 2 * (j + 1) = a + 2 * j + 2 by ring,
      show b + 2 * (j + 1) = b + 2 * j + 2 by ring]
    linear_combination ((n : ℚ) - a - 2 * j) * ih +
      (∏ i ∈ range j, 2 * ((b : ℚ) + 2 * i)) * (((b : ℚ) + 2 * j) * h1 + h2)

private theorem coeff_two {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) (a n : ℕ) :
    2 * coeff n (X ^ (a + 2) * Q ^ 2) = coeff n (X ^ a * Q ^ 2) - coeff n (X ^ a : ℚ⟦X⟧) := by
  have h1 := congrArg (coeff n) (h.two_mul_mono a 0)
  rwa [coeff_ofNat_mul, map_sub, zero_add, pow_zero, mul_one] at h1

private theorem coeff_base_one {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) (n : ℕ) :
    coeff (2 * n + 1) (X ^ 1 * Q ^ 1) = ((2 * n).choose n : ℚ) / 2 ^ n := by
  have h1 : θ treeSeries = 2 * (X * (X ^ 1 * Q ^ 1)) := by
    linear_combination (2 * X ^ 2 * Q) * h.inv + Q ^ 2 * θ_treeSeries - θ treeSeries * h.sq
  have h2 := congrArg (coeff (2 * n + 1 + 1)) h1
  rw [coeff_θ, coeff_ofNat_mul, coeff_succ_X_mul, treeSeries, coeff_mk,
    show 2 * n + 1 + 1 = 2 * n + 2 by ring, treeCoeff_even] at h2
  have h3 : ((n : ℚ) + 1) * catalan n = (2 * n).choose n := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom n).trans (Nat.centralBinom_eq_two_mul_choose n)
  rw [← h3]
  push_cast at h2
  linear_combination -(1 / 2 : ℚ) * h2

private theorem coeff_base_two {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) (n : ℕ) :
    coeff (2 * n + 1) (X ^ 1 * Q ^ 2) = (2 : ℚ) ^ n := by
  have h1 : X ^ 1 * Q ^ 2 = X + X * (X * (2 * (X ^ 1 * Q ^ 2))) := by
    linear_combination X * h.sq
  induction n with
  | zero =>
    rw [h1, map_add, coeff_succ_X_mul, coeff_X]
    simp
  | succ n ih =>
    rw [h1, map_add, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, coeff_succ_X_mul,
      coeff_succ_X_mul, coeff_ofNat_mul, ih, coeff_X, ite_eq_right (by omega), pow_succ]
    ring

end IsInvSqrt

end Series

/-! ### Networks as planted networks -/

section Transfer

open PowerSeries
open Digraph.SecondNeighborhood (outDegree)

variable {W : Type*} [DecidableEq W] [Fintype W]

open Classical in
/-- The parent sets of a network with a sentinel `none` above its root. -/
private noncomputable def plant (G : Digraph W) (r : W) : Option W → Finset (Option W)
  | none => ∅
  | some v => if v = r then {none} else ({u | G.Adj u v} : Finset W).map .some

section Plant

variable {G : Digraph W} {r : W}

private theorem plant_root : plant G r (some r) = {none} := ite_eq_left rfl

private theorem some_mem_plant {u v : W} (hv : v ≠ r) :
    some u ∈ plant G r (some v) ↔ G.Adj u v := by
  simp [plant, hv]

private theorem none_mem_plant {v : W} : none ∈ plant G r (some v) ↔ v = r := by
  by_cases hv : v = r <;> simp [plant, hv]

private theorem card_plant {v : W} (hv : v ≠ r) : #(plant G r (some v)) = inDegree G v := by
  classical
  simp only [plant, hv, ite_false, card_map]
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem card_children_plant (hr : ∀ u, ¬ G.Adj u r) (u : W) :
    #(children (plant G r) (some u)) = outDegree G u := by
  classical
  have h1 : children (plant G r) (some u) = ({v | G.Adj u v} : Finset W).map .some := by
    ext v
    rw [mem_children]
    cases v with
    | none => simp [plant]
    | some v =>
      by_cases hv : v = r
      · subst hv
        simp [plant_root, hr]
      · rw [some_mem_plant hv]
        simp
  rw [h1, card_map, outDegree, Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp

omit [DecidableEq W] [Fintype W] in
private theorem not_adj_root [Finite W] (h : IsNetwork G r) (u : W) : ¬ G.Adj u r := by
  intro hu
  have := h.2.2.1
  rw [inDegree, Finite.card_eq_zero_iff] at this
  exact this.false ⟨u, hu⟩

private theorem isPlanted_plant (h : IsTreeChild G r) {R : Finset W}
    (hR : ∀ v, v ∈ R ↔ IsReticulation G v) : IsPlanted none univ (R.map .some) ∅ (plant G r) := by
  obtain ⟨hN, htc⟩ := h
  have hr := not_adj_root hN
  obtain ⟨hac, hreach, hin, hout, hdeg⟩ := hN
  have hRr : r ∉ R := by
    rw [hR, IsReticulation, hin]
    norm_num
  have hret : ∀ v ∈ R, v ≠ r ∧ inDegree G v = 2 ∧ outDegree G v = 1 := by
    intro v hv
    have hvr : v ≠ r := fun h' => hRr (h' ▸ hv)
    rw [hR, IsReticulation] at hv
    rcases hdeg v hvr with h' | h'
    · omega
    · exact ⟨hvr, h'⟩
  have hnret : ∀ v ∉ R, v ≠ r → inDegree G v = 1 ∧ (outDegree G v = 0 ∨ outDegree G v = 2) := by
    intro v hv hvr
    rw [hR, IsReticulation] at hv
    exact (hdeg v hvr).resolve_right fun h' => hv h'.1
  constructor
  · exact fun v => subset_univ _
  · exact fun v hv => absurd (mem_univ v) hv
  · rfl
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    obtain ⟨hwr, h2, _⟩ := hret w hw
    exact (card_plant hwr).trans h2
  · intro v _ hv hvR
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hv
    by_cases hvr : v = r
    · rw [hvr, plant_root, card_singleton]
    · rw [card_plant hvr]
      exact (hnret v (fun h' => hvR (mem_map_of_mem _ h')) hvr).1
  · obtain ⟨σ, hσ⟩ := hac.exists_isTopologicalOrder
    refine ⟨fun v => v.elim 0 fun v => σ v + 1, fun v u hu => ?_⟩
    cases v with
    | none => simp [plant] at hu
    | some v =>
      cases u with
      | none => simp
      | some u =>
        by_cases hv : v = r
        · subst hv
          simp [plant_root] at hu
        · rw [some_mem_plant hv] at hu
          have := Fin.lt_def.mp (hσ hu)
          simpa using this
  · rw [card_eq_one]
    refine ⟨some r, ?_⟩
    ext v
    rw [mem_children, mem_singleton]
    cases v with
    | none => simp [plant]
    | some v => rw [none_mem_plant, Option.some_inj]
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    exact (card_children_plant hr w).trans (hret w hw).2.2
  · exact fun v hv => absurd hv (notMem_empty v)
  · intro v _ hv hvR _
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hv
    rw [card_children_plant hr]
    by_cases hvr : v = r
    · rw [hvr]
      exact Or.inr hout
    · exact (hnret v (fun h' => hvR (mem_map_of_mem _ h')) hvr).2
  · intro u v hu
    cases v with
    | none => simp [plant] at hu
    | some v =>
      cases u with
      | none => exact ⟨some r, by simpa using hRr, by simp [plant_root]⟩
      | some u =>
        have hv : v ≠ r := by
          rintro rfl
          simp [plant_root] at hu
        rw [some_mem_plant hv] at hu
        have h1 : outDegree G u ≠ 0 := by
          rw [← card_children_plant hr, card_ne_zero]
          exact ⟨some v, mem_children.mpr ((some_mem_plant hv).mpr hu)⟩
        obtain ⟨w, hw, hwR⟩ := htc u h1
        have hwr : w ≠ r := fun h' => hr u (h' ▸ hw)
        exact ⟨some w, by simpa [hR] using hwR, (some_mem_plant hwr).mpr hw⟩

private theorem exists_plant {R : Finset W} {F : Option W → Finset (Option W)}
    (h : IsPlanted none univ (R.map .some) ∅ F) (hR : R.Nonempty) :
    ∃ (G : Digraph W) (r : W), IsTreeChild G r ∧ (∀ v, v ∈ R ↔ IsReticulation G v) ∧
      plant G r = F := by
  classical
  obtain ⟨c, hc⟩ := card_eq_one.mp h.child_s
  have hcF : none ∈ F c := mem_children.mp (hc ▸ mem_singleton_self c)
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp (h.ne_top hcF)
  have hrR : r ∉ R := by simpa using h.child_notMem h.child_s hcF
  have hroot : ∀ v, none ∈ F (some v) ↔ v = r := fun v => by
    rw [← mem_children, hc, mem_singleton, Option.some_inj]
  have hFr : F (some r) = {none} := by
    obtain ⟨p, hp⟩ := card_eq_one.mp (h.one (some r) (mem_univ _) (by simp) (by simpa using hrR))
    rw [hp, mem_singleton] at hcF
    rw [hp, hcF]
  let G : Digraph W := ⟨fun u v => some u ∈ F (some v)⟩
  have hplant : plant G r = F := by
    funext v
    cases v with
    | none => exact h.top.symm
    | some v =>
      by_cases hv : v = r
      · rw [hv, plant_root, hFr]
      · ext u
        cases u with
        | none => rw [none_mem_plant, hroot]
        | some u => exact some_mem_plant hv
  have hr : ∀ u, ¬ G.Adj u r := fun u hu => by
    change some u ∈ F (some r) at hu
    simp [hFr] at hu
  have hinr : inDegree G r = 0 := by
    rw [inDegree, Finite.card_eq_zero_iff]
    exact ⟨fun u => hr u.1 u.2⟩
  have hin : ∀ v, v ≠ r → inDegree G v = #(F (some v)) := fun v hv => by
    rw [← card_plant hv, hplant]
  have hout : ∀ v, outDegree G v = #(children F (some v)) := fun v => by
    rw [← card_children_plant hr, hplant]
  have hin2 : ∀ v ∈ R, v ≠ r ∧ inDegree G v = 2 := fun v hv => by
    have hvr : v ≠ r := fun h' => hrR (h' ▸ hv)
    exact ⟨hvr, (hin v hvr).trans (h.two _ (mem_map_of_mem _ hv))⟩
  have hin1 : ∀ v ∉ R, v ≠ r → inDegree G v = 1 := fun v hv hvr =>
    (hin v hvr).trans (h.one _ (mem_univ _) (by simp) (by simpa using hv))
  have hret : ∀ v, v ∈ R ↔ IsReticulation G v := by
    intro v
    refine ⟨fun hv => (hin2 v hv).2, fun hv => by_contra fun hvR => ?_⟩
    rw [IsReticulation] at hv
    by_cases hvr : v = r
    · rw [hvr] at hv
      omega
    · have := hin1 v hvR hvr
      omega
  have hout2 : ∀ v ∉ R, outDegree G v = 0 ∨ outDegree G v = 2 := fun v hv => by
    rw [hout]
    exact h.child _ (mem_univ _) (by simp) (by simpa using hv) (notMem_empty _)
  refine ⟨G, r, ⟨⟨?_, ?_, hinr, ?_, ?_⟩, ?_⟩, hret, hplant⟩
  · obtain ⟨rk, hrk⟩ := h.rank
    have key : ∀ {a b}, Relation.TransGen G.Adj a b → rk (some a) < rk (some b) := by
      intro a b hab
      induction hab with
      | single h' => exact hrk _ _ h'
      | tail _ h' ih => exact ih.trans (hrk _ _ h')
    exact fun v hv => lt_irrefl _ (key hv)
  · have key : ∀ {x}, Desc F none x → ∀ v, x = some v → Relation.ReflTransGen G.Adj r v := by
      intro x hx
      induction hx with
      | refl => exact fun v hv => by cases hv
      | @tail a b _ hab ih =>
        rintro v rfl
        cases a with
        | none => exact ((hroot v).mp hab) ▸ .refl
        | some u => exact (ih u rfl).tail hab
    exact fun v => key (h.desc (mem_univ (some v))) v rfl
  · refine (hout2 r hrR).resolve_left fun h0 => ?_
    rw [hout, card_eq_zero] at h0
    obtain ⟨ρ, hρ⟩ := hR
    rcases h.eq_or_eq hcF h0 (mem_univ (some ρ)) with h' | h'
    · cases h'
    · exact hrR (Option.some_inj.mp h' ▸ hρ)
  · intro v hv
    by_cases hvR : v ∈ R
    · exact Or.inr ⟨(hin2 v hvR).2, (hout v).trans (h.child_R _ (mem_map_of_mem _ hvR))⟩
    · exact Or.inl ⟨hin1 v hvR hv, hout2 v hvR⟩
  · intro v hv
    rw [hout, card_ne_zero] at hv
    obtain ⟨w, hw⟩ := hv
    obtain ⟨w', hw'R, hw'⟩ := h.tree _ w (mem_children.mp hw)
    obtain ⟨w', rfl⟩ := Option.ne_none_iff_exists'.mp (h.ne_top hw')
    exact ⟨w', hw', by simpa [hret] using hw'R⟩

private theorem plant_injective {G' : Digraph W} {r' : W} (h : IsNetwork G r) (h' : IsNetwork G' r')
    (heq : plant G r = plant G' r') : G = G' ∧ r = r' := by
  have hr : r = r' := by
    rw [← none_mem_plant (G := G'), ← heq, plant_root]
    exact mem_singleton_self none
  subst hr
  refine ⟨?_, rfl⟩
  ext u v
  by_cases hv : v = r
  · subst hv
    exact iff_of_false (not_adj_root h u) (not_adj_root h' u)
  · rw [← some_mem_plant hv, heq, some_mem_plant hv]

end Plant

/-- The vertex-labelled counts, from the normalized counts of planted networks. -/
private theorem vertexLabelledTreeChildCount_eq_coeff {k n : ℕ} {f : ℚ⟦X⟧}
    (hf : Counts (Option (Fin n)) 0 k 0 f) (hk : 1 ≤ k) :
    (vertexLabelledTreeChildCount k n : ℚ) = n.factorial * coeff n f := by
  classical
  have h1 : vertexLabelledTreeChildCount k n =
      #((powersetCard k (univ : Finset (Fin n))).biUnion fun R =>
        planted none univ (R.map .some) ∅) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, vertexLabelledTreeChildCount]
    have hcard : ∀ G : Digraph (Fin n), reticulationCount G = #{v | IsReticulation G v} := by
      intro G
      rw [reticulationCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Nat.card_eq_of_bijective (fun p => ⟨plant p.1.1 p.1.2, ?_⟩) ⟨?_, ?_⟩
    · rw [mem_biUnion]
      refine ⟨univ.filter fun v => IsReticulation p.1.1 v, ?_,
        mem_planted.mpr (isPlanted_plant p.2.1 fun v => by simp)⟩
      rw [mem_powersetCard]
      exact ⟨subset_univ _, (hcard _).symm.trans p.2.2⟩
    · rintro ⟨⟨G, r⟩, h, _⟩ ⟨⟨G', r'⟩, h', _⟩ heq
      obtain ⟨rfl, rfl⟩ := plant_injective h.1 h'.1 (congrArg Subtype.val heq)
      rfl
    · rintro ⟨F, hF⟩
      obtain ⟨R, hR, hF⟩ := mem_biUnion.mp hF
      obtain ⟨-, hR⟩ := mem_powersetCard.mp hR
      obtain ⟨G, r, h, hret, rfl⟩ := exists_plant (mem_planted.mp hF)
        (card_pos.mp (by rw [hR]; exact hk))
      refine ⟨⟨(G, r), h, ?_⟩, rfl⟩
      rw [hcard, ← hR]
      congr 1
      ext v
      simp [hret]
  have h2 : ∀ R ∈ powersetCard k (univ : Finset (Fin n)),
      (#(planted none univ (R.map .some) ∅) : ℚ) =
        k.factorial * (n - k).factorial * coeff n f := by
    intro R hR
    obtain ⟨-, hR⟩ := mem_powersetCard.mp hR
    have := hf.2 none univ (R.map .some) ∅
      ⟨mem_univ _, subset_univ _, empty_subset _, by simp, notMem_empty _,
        fun v _ => notMem_empty v⟩ (by rw [card_map, hR]) card_empty
    simpa using this
  have h3 : (vertexLabelledTreeChildCount k n : ℚ) =
      ∑ R ∈ powersetCard k (univ : Finset (Fin n)), (#(planted none univ (R.map .some) ∅) : ℚ) := by
    rw [h1, card_biUnion, Nat.cast_sum]
    intro R _ R' _ hne
    rw [Function.onFun, disjoint_left]
    intro F hF hF'
    refine hne ?_
    ext v
    rw [mem_planted] at hF hF'
    have key : ∀ {S : Finset (Fin n)}, IsPlanted none univ (S.map .some) ∅ F →
        (v ∈ S ↔ #(F (some v)) = 2) := by
      intro S hS
      refine ⟨fun hv => hS.two _ (mem_map_of_mem _ hv), fun hv => by_contra fun hvS => ?_⟩
      have := hS.one (some v) (mem_univ _) (by simp) (by simpa using hvS)
      omega
    rw [key hF, key hF']
  rw [h3, sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rcases Nat.lt_or_ge n k with hlt | hge
  · rw [hf.1 n (by omega)]
    ring
  · have : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hge
    rw [← this]
    ring

end Transfer

/-! ### The closed forms -/

section ClosedForms

open PowerSeries

variable (V) in
/-- The power series of the tree-child networks with one, two and three reticulations. -/
private theorem closed_forms {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) :
    Counts V 0 1 0 (X ^ 3 * Q ^ 3 - X ^ 3 * Q ^ 2) ∧
    (∃ f, 2 * f = 15 * (X ^ 7 * Q ^ 7) - 16 * (X ^ 7 * Q ^ 6) + X ^ 7 * Q ^ 5 ∧
      Counts V 0 2 0 f) ∧
    ∃ f, 2 * f = 315 * (X ^ 11 * Q ^ 11) - 384 * (X ^ 11 * Q ^ 10) + 35 * (X ^ 11 * Q ^ 9) +
      34 * (X ^ 11 * Q ^ 8) ∧ Counts V 0 3 0 f := by
  have p1 : treeSeries * Q = Q - 1 := by linear_combination -h.inv
  have p2 : treeSeries ^ 2 * Q ^ 2 = (Q - 1) ^ 2 := by rw [← mul_pow, p1]
  have p3 : treeSeries ^ 3 * Q ^ 3 = (Q - 1) ^ 3 := by rw [← mul_pow, p1]
  -- no reticulation
  obtain ⟨f₀, e₀⟩ : ∃ f : ℚ⟦X⟧, X * f = treeSeries := by
    refine ⟨PowerSeries.mk fun n => treeCoeff (n + 1), ?_⟩
    ext n
    cases n with
    | zero => simp [treeSeries, treeCoeff_zero]
    | succ n => rw [coeff_succ_X_mul, coeff_mk, treeSeries, coeff_mk]
  obtain ⟨f01, h01, c01⟩ := (counts_tree (V := V) e₀).mark
  obtain ⟨f02, h02, c02⟩ := c01.mark
  obtain ⟨f03, h03, c03⟩ := c02.mark
  obtain ⟨f04, h04, c04⟩ := c03.mark
  obtain ⟨f05, h05, c05⟩ := c04.mark
  obtain ⟨f06, h06, c06⟩ := c05.mark
  push_cast at h01 h02 h03 h04 h05 h06
  have e01 : f01 = Q - 1 := by
    have d := congrArg θ e₀
    rw [Derivation.leibniz, θ_X, smul_eq_mul, smul_eq_mul] at d
    linear_combination h01 + d - e₀ + Q * h.inv + Q ^ 2 * θ_treeSeries -
      (θ treeSeries + 1 - treeSeries) * h.sq
  have e02 : 2 * f02 = 2 * (X ^ 3 * Q ^ 3) := by
    have d := congrArg θ e01
    rw [map_sub, h.θ_eq, Derivation.map_one_eq_zero] at d
    linear_combination h02 + X * d + X * Q * h.sq
  have e03 : 6 * f03 = 6 * (X ^ 4 * Q ^ 5) := by
    have d := congrArg θ e02
    simp only [θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination 2 * h03 + X * d
  have e04 : 24 * f04 = 30 * (X ^ 5 * Q ^ 7) - 6 * (X ^ 5 * Q ^ 5) := by
    have d := congrArg θ e03
    simp only [θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination 6 * h04 + X * d
  have e05 : 120 * f05 = 210 * (X ^ 6 * Q ^ 9) - 90 * (X ^ 6 * Q ^ 7) := by
    have d := congrArg θ e04
    simp only [map_sub, θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination 24 * h05 + X * d
  have e06 : 720 * f06 =
      1890 * (X ^ 7 * Q ^ 11) - 1260 * (X ^ 7 * Q ^ 9) + 90 * (X ^ 7 * Q ^ 7) := by
    have d := congrArg θ e05
    simp only [map_sub, θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination 120 * h06 + X * d
  -- one reticulation
  obtain ⟨f10, h10, c10⟩ := (c02.peel 1 rfl).of_lowest (Counts.zero_of_lt (by norm_num))
    (Counts.zero_of_lt (by norm_num)) le_rfl (by norm_num)
  push_cast at h10
  have e10 : f10 = X ^ 3 * Q ^ 3 - X ^ 3 * Q ^ 2 := by
    apply mul_left_cancel₀ (ofNat_ne_zero 6)
    linear_combination h10 + 3 * treeSeries * e02 + 6 * X ^ 3 * Q ^ 2 * p1
  obtain ⟨f11, h11, c11⟩ := c10.mark
  obtain ⟨f12, h12, c12⟩ := c11.mark
  obtain ⟨f13, h13, c13⟩ := c12.mark
  obtain ⟨f14, h14, c14⟩ := c13.mark
  push_cast at h11 h12 h13 h14
  have e11 : f11 = 3 * (X ^ 4 * Q ^ 5) - 2 * (X ^ 4 * Q ^ 4) - X ^ 4 * Q ^ 3 := by
    have d := congrArg θ e10
    simp only [map_sub, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination h11 + X * d - X * e10
  have e12 : 2 * f12 =
      15 * (X ^ 5 * Q ^ 7) - 8 * (X ^ 5 * Q ^ 6) - 9 * (X ^ 5 * Q ^ 5) + 2 * (X ^ 5 * Q ^ 4) := by
    have d := congrArg θ e11
    simp only [map_sub, θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination h12 + X * d - X * e11
  have e13 : 6 * f13 =
      105 * (X ^ 6 * Q ^ 9) - 48 * (X ^ 6 * Q ^ 8) - 90 * (X ^ 6 * Q ^ 7) + 24 * (X ^ 6 * Q ^ 6) +
      9 * (X ^ 6 * Q ^ 5) := by
    have d := congrArg θ e12
    simp only [map_sub, map_add, θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination 2 * h13 + X * d - X * e12
  have e14 : 24 * f14 =
      945 * (X ^ 7 * Q ^ 11) - 384 * (X ^ 7 * Q ^ 10) - 1050 * (X ^ 7 * Q ^ 9) +
      288 * (X ^ 7 * Q ^ 8) + 225 * (X ^ 7 * Q ^ 7) - 24 * (X ^ 7 * Q ^ 6) := by
    have d := congrArg θ e13
    simp only [map_sub, map_add, θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination 6 * h14 + X * d - X * e13
  -- two reticulations
  obtain ⟨f20, h20, c20⟩ := (c12.peel 1 rfl).of_lowest ((c04.peel 6 rfl).peel 1 rfl)
    (Counts.zero_of_lt (by norm_num)) (by norm_num) (by norm_num)
  push_cast at h20
  have e20 : 2 * f20 = 15 * (X ^ 7 * Q ^ 7) - 16 * (X ^ 7 * Q ^ 6) + X ^ 7 * Q ^ 5 := by
    apply mul_left_cancel₀ (ofNat_ne_zero 12)
    linear_combination 4 * h20 + 12 * treeSeries * e12 - 3 * treeSeries ^ 2 * e04 +
      12 * X ^ 5 * (15 * Q ^ 6 - 8 * Q ^ 5 - 9 * Q ^ 4 + 2 * Q ^ 3) * p1 -
      3 * X ^ 5 * (30 * Q ^ 5 - 6 * Q ^ 3) * p2 +
      (90 * X ^ 5 * Q ^ 5 - 96 * X ^ 5 * Q ^ 4 + 6 * X ^ 5 * Q ^ 3) * h.sq
  obtain ⟨f21, h21, c21⟩ := c20.mark
  obtain ⟨f22, h22, c22⟩ := c21.mark
  push_cast at h21 h22
  have e21 : 2 * f21 =
      105 * (X ^ 8 * Q ^ 9) - 96 * (X ^ 8 * Q ^ 8) - 25 * (X ^ 8 * Q ^ 7) +
      16 * (X ^ 8 * Q ^ 6) := by
    have d := congrArg θ e20
    simp only [map_sub, map_add, θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination 2 * h21 + X * d - 2 * X * e20
  have e22 : 4 * f22 =
      945 * (X ^ 9 * Q ^ 11) - 768 * (X ^ 9 * Q ^ 10) - 490 * (X ^ 9 * Q ^ 9) +
      288 * (X ^ 9 * Q ^ 8) + 25 * (X ^ 9 * Q ^ 7) := by
    have d := congrArg θ e21
    simp only [map_sub, map_add, θ_ofNat_mul, h.θ_mono, Nat.cast_ofNat] at d
    linear_combination 2 * h22 + X * d - 2 * X * e21
  -- three reticulations
  obtain ⟨f30, h30, c30⟩ := (c22.peel 1 rfl).of_lowest ((c14.peel 6 rfl).peel 1 rfl)
    (((c06.peel 15 rfl).peel 6 rfl).peel 1 rfl) (by norm_num) (by norm_num)
  push_cast at h30
  have e30 : 2 * f30 =
      315 * (X ^ 11 * Q ^ 11) - 384 * (X ^ 11 * Q ^ 10) + 35 * (X ^ 11 * Q ^ 9) +
      34 * (X ^ 11 * Q ^ 8) := by
    apply mul_left_cancel₀ (ofNat_ne_zero 24)
    linear_combination 8 * h30 + 12 * treeSeries * e22 - 6 * treeSeries ^ 2 * e14 +
      treeSeries ^ 3 * e06 +
      12 * X ^ 9 * (945 * Q ^ 10 - 768 * Q ^ 9 - 490 * Q ^ 8 + 288 * Q ^ 7 + 25 * Q ^ 6) * p1 -
      6 * X ^ 7 * (945 * Q ^ 9 - 384 * Q ^ 8 - 1050 * Q ^ 7 + 288 * Q ^ 6 + 225 * Q ^ 5 -
        24 * Q ^ 4) * p2 +
      X ^ 7 * (1890 * Q ^ 8 - 1260 * Q ^ 6 + 90 * Q ^ 4) * p3 +
      (3780 * X ^ 9 * Q ^ 9 - 3780 * X ^ 7 * Q ^ 9 - 4608 * X ^ 9 * Q ^ 8 + 7974 * X ^ 7 * Q ^ 8 +
        420 * X ^ 9 * Q ^ 7 - 3348 * X ^ 7 * Q ^ 7 + 408 * X ^ 9 * Q ^ 6 - 2160 * X ^ 7 * Q ^ 6 +
        1368 * X ^ 7 * Q ^ 5 - 54 * X ^ 7 * Q ^ 4) * h.sq
  exact ⟨e10 ▸ c10, ⟨f20, e20, c20⟩, f30, e30, c30⟩

end ClosedForms

/-! ### The coefficients -/

section Coefficients

open PowerSeries

private theorem coeff_count_one {Q : ℚ⟦X⟧} (h : IsInvSqrt Q) {n : ℕ} (hn : 1 ≤ n) :
    coeff (2 * n + 1) (X ^ 3 * Q ^ 3 - X ^ 3 * Q ^ 2) =
      ((2 * n).choose n : ℚ) / 2 ^ n * n - 2 ^ n * (1 / 2) := by
  have h1 := h.coeff_diag 1 1 1 (2 * n + 1)
  have h2 := h.coeff_two 1 (2 * n + 1)
  rw [h.coeff_base_one, prod_range_one, prod_range_one] at h1
  rw [h.coeff_base_two, coeff_X_pow, ite_eq_right (by omega)] at h2
  push_cast at h1
  rw [map_sub]
  linear_combination h1 / 2 - h2 / 2

private theorem mul_div_three_mul {n : ℕ} (hn : 1 ≤ n) (a : ℚ) :
    2 * (n : ℚ) - 1 ≠ 0 ∧ (2 * (n : ℚ) - 1) * (a / (3 * (2 * n - 1))) = a / 3 := by
  have h0 : 2 * (n : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  exact ⟨h0, by field_simp⟩

private theorem coeff_count_two {Q f : ℚ⟦X⟧} (h : IsInvSqrt Q)
    (hf : 2 * f = 15 * (X ^ 7 * Q ^ 7) - 16 * (X ^ 7 * Q ^ 6) + X ^ 7 * Q ^ 5) {n : ℕ}
    (hn : 1 ≤ n) :
    coeff (2 * n + 1) f = ((2 * n).choose n : ℚ) / 2 ^ n *
      ((n * (n - 1) * (n - 2) * (3 * n - 1)) / (3 * (2 * n - 1))) -
        2 ^ n * ((1 / 2) * (n - 1) * (n - 2)) := by
  have h1 := h.coeff_diag 1 1 3 (2 * n + 1)
  have h2 := h.coeff_right 7 5 (2 * n + 1)
  have h3 := h.coeff_two 1 (2 * n + 1)
  have h4 := h.coeff_diag 3 2 2 (2 * n + 1)
  rw [h.coeff_base_one] at h1
  rw [h.coeff_base_two, coeff_X_pow, ite_eq_right (by omega)] at h3
  simp only [prod_range_succ, prod_range_zero] at h1 h4
  push_cast at h1 h2 h4
  have h5 := congrArg (coeff (2 * n + 1)) hf
  simp only [map_add, map_sub, coeff_ofNat_mul] at h5
  apply mul_left_cancel₀ (mul_div_three_mul hn 0).1
  rw [mul_sub, mul_left_comm, (mul_div_three_mul hn _).2]
  linear_combination (2 * (n : ℚ) - 1) / 2 * h5 - h2 / 2 + (3 * (n : ℚ) - 1) / 24 * h1 -
    (2 * (n : ℚ) - 1) / 4 * h4 - (2 * (n : ℚ) - 1) * (n - 1) * (n - 2) / 2 * h3

private theorem coeff_count_three {Q f : ℚ⟦X⟧} (h : IsInvSqrt Q)
    (hf : 2 * f = 315 * (X ^ 11 * Q ^ 11) - 384 * (X ^ 11 * Q ^ 10) + 35 * (X ^ 11 * Q ^ 9) +
      34 * (X ^ 11 * Q ^ 8)) {n : ℕ} (hn : 2 ≤ n) :
    coeff (2 * n + 1) f = ((2 * n).choose n : ℚ) / 2 ^ n *
      ((n ^ 2 * (n - 1) * (n - 2) * (n - 3) * (n - 4)) / (3 * (2 * n - 1))) -
        2 ^ n * ((1 / 192) * (n - 2) * (n - 3) * (n - 4) * (48 * n - 65)) := by
  have h1 := h.coeff_diag 1 1 5 (2 * n + 1)
  have h2 := h.coeff_right 11 9 (2 * n + 1)
  have h3 := h.coeff_two 1 (2 * n + 1)
  have h4 := h.coeff_diag 3 2 4 (2 * n + 1)
  have h5 := h.coeff_two 3 (2 * n + 1)
  have h6 := h.coeff_diag 5 2 3 (2 * n + 1)
  rw [h.coeff_base_one] at h1
  rw [h.coeff_base_two, coeff_X_pow, ite_eq_right (by omega)] at h3
  rw [coeff_X_pow, ite_eq_right (by omega)] at h5
  simp only [prod_range_succ, prod_range_zero] at h1 h4 h6
  push_cast at h1 h2 h4 h6
  have h7 := congrArg (coeff (2 * n + 1)) hf
  simp only [map_add, map_sub, coeff_ofNat_mul] at h7
  apply mul_left_cancel₀ (mul_div_three_mul (one_le_two.trans hn) 0).1
  rw [mul_sub, mul_left_comm, (mul_div_three_mul (one_le_two.trans hn) _).2]
  linear_combination (2 * (n : ℚ) - 1) / 2 * h7 - 35 / 2 * h2 + (n : ℚ) / 96 * h1 -
    (2 * (n : ℚ) - 1) / 32 * h4 + 17 * (2 * (n : ℚ) - 1) / 384 * h6 +
    17 * (2 * (n : ℚ) - 1) * (n - 2) * (n - 3) * (n - 4) / 96 * h5 -
    (2 * (n : ℚ) - 1) * (n - 2) * (n - 3) * (n - 4) * (48 * n - 65) / 192 * h3

end Coefficients

end Helpers

/-- **Explicit counts of tree-child networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (4) with Theorem 3). Extracting the coefficients of the
generating functions,

$$T_{k,2n+1} = (2n+1)!\Bigl(2^{-n}\binom{2n}{n}\tilde r_k^{[T]}(n)
- 2^n\,\tilde p_k^{[T]}(n)\Bigr),$$

with $\tilde r_1^{[T]}(n) = n$ and $\tilde p_1^{[T]}(n) = \tfrac12$;
$\tilde r_2^{[T]}(n) = \frac{n(n-1)(n-2)(3n-1)}{3(2n-1)}$ and
$\tilde p_2^{[T]}(n) = \tfrac12 (n-1)(n-2)$;
$\tilde r_3^{[T]}(n) = \frac{n^2(n-1)(n-2)(n-3)(n-4)}{3(2n-1)}$ and
$\tilde p_3^{[T]}(n) = \tfrac{1}{192}(n-2)(n-3)(n-4)(48n-65)$. The formulas are stated for
$n \ge 1$ when $k = 1, 2$ and for $n \ge 2$ when $k = 3$, where the source prints no range: at
$n = 1$ the $k = 3$ right-hand side is $-\tfrac{17}{16}\cdot 3!$ rather than the count $0$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (4) and Theorem 3; the range of $n$ is derived here from the generating functions of
Theorem 1. -/
theorem vertexLabelledTreeChildCount_eq (n : ℕ) (hn : 1 ≤ n) :
    ((vertexLabelledTreeChildCount 1 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n * n - 2 ^ n * (1 / 2))) ∧
    ((vertexLabelledTreeChildCount 2 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
            ((n * (n - 1) * (n - 2) * (3 * n - 1)) / (3 * (2 * n - 1))) -
          2 ^ n * ((1 / 2) * (n - 1) * (n - 2)))) ∧
    (2 ≤ n →
      (vertexLabelledTreeChildCount 3 (2 * n + 1) : ℚ) =
        (2 * n + 1).factorial *
          ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
              ((n ^ 2 * (n - 1) * (n - 2) * (n - 3) * (n - 4)) / (3 * (2 * n - 1))) -
            2 ^ n * ((1 / 192) * (n - 2) * (n - 3) * (n - 4) * (48 * n - 65)))) := by
  obtain ⟨Q, h⟩ := exists_isInvSqrt
  obtain ⟨c1, ⟨f, hf, c2⟩, g, hg, c3⟩ := closed_forms (Option (Fin (2 * n + 1))) h
  have hc : (2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n = (2 * n).choose n / 2 ^ n := by
    rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
  rw [hc]
  refine ⟨?_, ?_, fun hn2 => ?_⟩
  · rw [vertexLabelledTreeChildCount_eq_coeff c1 le_rfl, coeff_count_one h hn]
  · rw [vertexLabelledTreeChildCount_eq_coeff c2 one_le_two, coeff_count_two h hf hn]
  · rw [vertexLabelledTreeChildCount_eq_coeff c3 (by norm_num), coeff_count_three h hg hn2]

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Potential
public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Partitions
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One step of the triangle-free construction

A move accepts an open edge, discards one, or does nothing. An acceptance
closes the chosen edge and the two stars that would complete triangles with
it. The relation between a chosen edge and an edge it closes is symmetric.
This lets a separate discard weight bring the total closure weight of each
open edge to the same value.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The neighbors of `x` in the finite set of unordered pairs `E`. -/
def nbr (E : Finset (Sym2 V)) (x : V) : Finset V :=
  Finset.univ.filter (fun y ↦ s(x, y) ∈ E)

@[simp] theorem mem_nbr {E : Finset (Sym2 V)} {x y : V} :
    y ∈ nbr E x ↔ s(x, y) ∈ E := by simp [nbr]

theorem nbr_mono {E F : Finset (Sym2 V)} (h : E ⊆ F) (x : V) : nbr E x ⊆ nbr F x :=
  fun _ e ↦ mem_nbr.mpr (h (mem_nbr.mp e))

/-- Accepted and open pairs in one round. -/
structure Board (V : Type) where
  kept : Finset (Sym2 V)
  free : Finset (Sym2 V)

/-- Acceptance, discard, or idling. Under balanced weights, a pair outside
the open set has zero mass for both acceptance and discard. -/
abbrev Move (V : Type) := Option (Sym2 V ⊕ Sym2 V)

namespace Board

variable (s : Board V)

/-- Both sets are loopless and disjoint. No kept or open pair has a common
neighbor along two kept edges. -/
structure Legal (s : Board V) : Prop where
  kept_ne : ∀ x, s(x, x) ∉ s.kept
  free_ne : ∀ x, s(x, x) ∉ s.free
  excl : ∀ e ∈ s.free, e ∉ s.kept
  path : ∀ x y z, s(x, y) ∈ s.kept ∨ s(x, y) ∈ s.free →
    s(x, z) ∈ s.kept → s(y, z) ∈ s.kept → False

/-- Begin a round with every pair of distinct vertices open and none kept. -/
def start (V : Type) [Fintype V] [DecidableEq V] : Board V :=
  ⟨∅, Finset.univ.filter fun e ↦ ¬ e.IsDiag⟩

theorem start_legal : (start V).Legal := by
  constructor <;> simp [start]

/-- Pairs closed by accepting an edge, before restriction to open pairs. -/
def closes : Sym2 V → Finset (Sym2 V) :=
  Sym2.lift ⟨fun c d ↦ insert s(c, d) ((nbr s.kept d).image (Sym2.mk c) ∪
    (nbr s.kept c).image (Sym2.mk d)), fun c d ↦ by
      dsimp only
      rw [Sym2.eq_swap, Finset.union_comm]⟩

theorem closes_mk (c d : V) : s.closes s(c, d) =
    insert s(c, d) ((nbr s.kept d).image (Sym2.mk c) ∪ (nbr s.kept c).image (Sym2.mk d)) :=
  rfl

theorem mem_closes (u v c d : V) : s(u, v) ∈ s.closes s(c, d) ↔
    s(u, v) = s(c, d) ∨ (u = c ∧ s(d, v) ∈ s.kept) ∨ (u = d ∧ s(c, v) ∈ s.kept) ∨
      (v = c ∧ s(d, u) ∈ s.kept) ∨ (v = d ∧ s(c, u) ∈ s.kept) := by
  simp only [closes_mk, Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_nbr,
    Sym2.eq_iff]
  grind

theorem closes_symm (e f : Sym2 V) : e ∈ s.closes f ↔ f ∈ s.closes e := by
  induction e using Sym2.ind with | _ u v =>
  induction f using Sym2.ind with | _ c d =>
  rw [mem_closes, mem_closes, Sym2.eq_iff, Sym2.eq_iff]
  have hs (x y : V) : s(x, y) = s(y, x) := Sym2.eq_swap
  grind

/-- Pairs removed from the open set, possibly including pairs already closed. -/
def removed : Move V → Finset (Sym2 V)
  | none => ∅
  | some (.inl e) => s.closes e
  | some (.inr e) => {e}

/-- The kept set grows only at acceptance. The free set loses the removed pairs. -/
def play (a : Move V) : Board V where
  kept := match a with
    | some (.inl e) => insert e s.kept
    | _ => s.kept
  free := s.free \ s.removed a

theorem kept_subset (a : Move V) : s.kept ⊆ (s.play a).kept := by
  rcases a with _ | (e | e) <;> simp [play]

theorem free_subset (a : Move V) : (s.play a).free ⊆ s.free := Finset.sdiff_subset

private theorem accept_path (hs : s.Legal) (c d : V) (he : s(c, d) ∈ s.free)
    (x y z : V) (h : s(x, y) ∈ (s.play (some (.inl s(c, d)))).kept ∨
      s(x, y) ∈ (s.play (some (.inl s(c, d)))).free)
    (hx : s(x, z) ∈ (s.play (some (.inl s(c, d)))).kept)
    (hy : s(y, z) ∈ (s.play (some (.inl s(c, d)))).kept) : False := by
  simp only [play, removed, Finset.mem_sdiff, Finset.mem_insert, mem_closes] at h hx hy
  have hn (u v) (h : s(u, v) ∈ s.kept ∨ s(u, v) ∈ s.free) : u ≠ v := by
    rintro rfl
    exact h.elim (hs.kept_ne _) (hs.free_ne _)
  have hxy : x ≠ y := hn x y (by grind)
  have hxz : x ≠ z := hn x z (by grind)
  have hyz : y ≠ z := hn y z (by grind)
  have hp := hs.path
  have hs' (u v : V) : s(u, v) = s(v, u) := Sym2.eq_swap
  grind [Sym2.eq_iff]

theorem legal_accept (hs : s.Legal) {e : Sym2 V} (he : e ∈ s.free) :
    (s.play (some (.inl e))).Legal := by
  induction e using Sym2.ind with | _ c d =>
  refine ⟨?_, fun x h ↦ hs.free_ne x (s.free_subset _ h), ?_, s.accept_path hs c d he⟩
  · intro x h
    rcases Finset.mem_insert.mp h with h | h
    · exact hs.free_ne x (h.symm ▸ he)
    · exact hs.kept_ne x h
  · intro e h h'
    obtain ⟨hf, hn⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_insert.mp h' with rfl | h'
    · exact hn (Finset.mem_insert_self _ _)
    · exact hs.excl e hf h'

theorem legal_discard (hs : s.Legal) (e : Sym2 V) :
    (s.play (some (.inr e))).Legal :=
  ⟨hs.kept_ne, fun x h ↦ hs.free_ne x (s.free_subset _ h),
    fun f h ↦ hs.excl f (s.free_subset _ h), fun x y z h ↦
      hs.path x y z (h.imp_right (fun h ↦ s.free_subset _ h))⟩

/-- Discard weight for an open pair after accounting for the acceptances
that would close it, each of weight `p`. -/
def discard (p r : ℝ) (e : Sym2 V) : ℝ :=
  r - p * (s.free ∩ s.closes e).card

/-- The weighted move rule assigns mass `p` to each acceptance of an open pair,
its complementary discard weight to each discard of an open pair, and the
remaining mass to idling. -/
structure Balanced (p r : ℝ) (w : Weights (Move V)) : Prop where
  accept : ∀ e, w.mass (some (.inl e)) = if e ∈ s.free then p else 0
  reject : ∀ e, w.mass (some (.inr e)) = if e ∈ s.free then s.discard p r e else 0

variable {p r : ℝ} {w : Weights (Move V)}

/-- Nonnegative acceptance mass and nonnegative discard weights on open
pairs give a balanced rule if `r` times the number of open pairs is at most one. -/
theorem balance (hp : 0 ≤ p) (hd : ∀ e ∈ s.free, 0 ≤ s.discard p r e)
    (hr : (s.free.card : ℝ) * r ≤ 1) : ∃ w, s.Balanced p r w := by
  let A (e : Sym2 V) := if e ∈ s.free then p else 0
  let D (e : Sym2 V) := if e ∈ s.free then s.discard p r e else 0
  have ht : (∑ e, A e) + (∑ e, D e) ≤ 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ e, if e ∈ s.free then r else 0 := by
        apply Finset.sum_le_sum
        intro e _
        by_cases he : e ∈ s.free
        · have hi : e ∈ s.free ∩ s.closes e := by
            refine Finset.mem_inter.mpr ⟨he, ?_⟩
            induction e using Sym2.ind with | _ c d =>
            exact Finset.mem_insert_self _ _
          have ho : (1 : ℝ) ≤ (s.free ∩ s.closes e).card := by
            exact_mod_cast Finset.card_pos.mpr ⟨e, hi⟩
          simp only [A, D, he, ↓reduceIte, discard]
          linarith [mul_le_mul_of_nonneg_left ho hp]
        · simp [A, D, he]
      _ ≤ _ := by simpa [← Finset.sum_filter] using hr
  let mass : Move V → ℝ
    | none => 1 - ((∑ e, A e) + ∑ e, D e)
    | some (.inl e) => A e
    | some (.inr e) => D e
  have hn (a) : 0 ≤ mass a := by
    rcases a with _ | (e | e)
    · exact sub_nonneg.mpr ht
    · by_cases h : e ∈ s.free <;> simp [mass, A, h, hp]
    · by_cases h : e ∈ s.free
      · simpa [mass, D, h] using hd e h
      · simp [mass, D, h]
  have hs : ∑ a, mass a = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    exact sub_add_cancel _ _
  exact ⟨⟨mass, hn, hs⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {s}

/-- Positive-mass moves of a balanced rule preserve legality. -/
theorem Balanced.legal (hw : s.Balanced p r w) (hs : s.Legal) {a : Move V}
    (ha : 0 < w.mass a) : (s.play a).Legal := by
  rcases a with _ | (e | e)
  · simpa [play, removed] using hs
  · apply s.legal_accept hs
    by_contra hn
    simp [hw.accept, hn] at ha
  · exact s.legal_discard hs e

/-- Under balanced weights, split a mean with zero idle term into
acceptance and discard sums over the open pairs. -/
theorem Balanced.mean (hw : s.Balanced p r w) (f : Move V → ℝ) (hf : f none = 0) :
    w.mean f = p * (∑ e ∈ s.free, f (some (.inl e))) +
      ∑ e ∈ s.free, s.discard p r e * f (some (.inr e)) := by
  rw [Weights.mean, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [hf, mul_zero, zero_add, hw.accept, hw.reject, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]

/-- Indicator that the move accepts a pair in `F`. -/
def hit (F : Finset (Sym2 V)) : Move V → ℝ
  | some (.inl e) => if e ∈ F then 1 else 0
  | _ => 0

omit [Fintype V] in
theorem hit_zero_one (F : Finset (Sym2 V)) (a : Move V) : hit F a = 0 ∨ hit F a = 1 := by
  rcases a with _ | (e | e) <;> simp [hit]
  tauto

theorem Balanced.mean_hit (hw : s.Balanced p r w) (F : Finset (Sym2 V)) :
    w.mean (hit F) = p * (s.free ∩ F).card := by
  rw [hw.mean _ rfl]
  simp [hit]

/-- Indicator that an unordered pair belongs to the set removed by a move. -/
def gone (s : Board V) (e : Sym2 V) (a : Move V) : ℝ :=
  if e ∈ s.removed a then 1 else 0

/-- For balanced weights, each open pair is removed with total mass `r`. -/
theorem Balanced.mean_gone (hw : s.Balanced p r w) {e : Sym2 V} (he : e ∈ s.free) :
    w.mean (s.gone e) = r := by
  rw [hw.mean _ (by simp [gone, removed])]
  have h1 : (∑ f ∈ s.free, s.gone e (some (.inl f))) =
      ((s.free ∩ s.closes e).card : ℝ) := by
    simp only [gone, removed, s.closes_symm e, Finset.sum_boole, Finset.filter_mem_eq_inter]
  rw [h1]
  simp only [gone, removed, Finset.mem_singleton, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    he, ↓reduceIte, discard]
  ring

/-- An upper bound on the number of acceptances that close a pair in terms
of its two mixed neighborhood counts. -/
theorem threats (s : Board V) (x y : V) :
    (s.free ∩ s.closes s(x, y)).card ≤
      (nbr s.free x ∩ nbr s.kept y).card + (nbr s.free y ∩ nbr s.kept x).card + 1 := by
  have h (u v) : s.free ∩ (nbr s.kept v).image (Sym2.mk u) ⊆
      (nbr s.free u ∩ nbr s.kept v).image (Sym2.mk u) := by
    intro e he
    obtain ⟨hf, hg⟩ := Finset.mem_inter.mp he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨mem_nbr.mpr hf, hz⟩, rfl⟩
  have hm (u v) := (Finset.card_le_card (h u v)).trans Finset.card_image_le
  have hu := (Finset.card_union_le _ _).trans (Nat.add_le_add (hm x y) (hm y x))
  rw [← Finset.inter_union_distrib_left] at hu
  rw [closes_mk]
  by_cases he : s(x, y) ∈ s.free
  · rw [Finset.inter_insert_of_mem he]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hu _)
  · rw [Finset.inter_insert_of_notMem he]
    exact hu.trans (Nat.le_succ _)

/-- Number of pairs of `F` lost from the open set at a move. -/
def loss (s : Board V) (F : Finset (Sym2 V)) (a : Move V) : ℝ :=
  ((s.free ∩ F) ∩ s.removed a).card

theorem loss_sub (s : Board V) (F : Finset (Sym2 V)) (a : Move V) :
    (((s.play a).free ∩ F).card : ℝ) = (s.free ∩ F).card - s.loss F a := by
  have he : (s.play a).free ∩ F = (s.free ∩ F) \ s.removed a := by
    ext
    simp only [play, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [he, loss, eq_sub_iff_add_eq, ← Nat.cast_add, Finset.card_sdiff_add_card_inter]

theorem Balanced.mean_loss (hw : s.Balanced p r w) (F : Finset (Sym2 V)) :
    w.mean (s.loss F) = r * (s.free ∩ F).card := by
  have he : s.loss F = fun a ↦ ∑ e ∈ s.free ∩ F, s.gone e a := by
    funext a
    simp [loss, gone]
  rw [he, Weights.mean_sum]
  refine (Finset.sum_congr rfl (g := fun _ ↦ r) ?_).trans ?_
  · exact fun e he ↦ hw.mean_gone (Finset.mem_inter.mp he).1
  · simp [mul_comm]

/-- For a legal board the increase of the kept count on `F` lies between
the indicator of accepting an open pair in `F` and that of accepting any pair
in `F`. These bounds also cover zero-weight moves. -/
theorem hit_bounds (hs : s.Legal) (F : Finset (Sym2 V)) (a : Move V) :
    hit (s.free ∩ F) a ≤ (((s.play a).kept ∩ F).card : ℝ) - (s.kept ∩ F).card ∧
      (((s.play a).kept ∩ F).card : ℝ) - (s.kept ∩ F).card ≤ hit F a := by
  rcases a with _ | (e | e)
  · simp [hit, play]
  · simp only [hit, play, Finset.mem_inter]
    rw [Finset.inter_comm (insert e _), Finset.inter_comm s.kept]
    by_cases he : e ∈ F
    · rw [Finset.inter_insert_of_mem he]
      by_cases hk : e ∈ s.kept
      · have hn : e ∉ s.free := fun h ↦ hs.excl e h hk
        simp [he, hn, Finset.insert_eq_of_mem (Finset.mem_inter.mpr ⟨he, hk⟩)]
      · rw [Finset.card_insert_of_notMem (by simp [hk]), Nat.cast_add, Nat.cast_one]
        by_cases ho : e ∈ s.free <;> simp [he, ho]
    · simp [Finset.inter_insert_of_notMem he, he]
  · simp [hit, play]

end Board

end MathlibExt.Combinatorics.TriangleRamseyMinimal

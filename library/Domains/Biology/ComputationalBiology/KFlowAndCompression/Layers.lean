/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.FlowDecomposition
public import CSLibExt.Complexity.KFlowAndCompression.Selection
import Mathlib.Tactic

/-!
# Simultaneous subset sums as flows

The first cut fixes the multiset of path weights. Each subsequent pair of parallel arcs
selects a subset independently of every other layer.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel

open Cslib.Complexity PolynomialEncoding MetaMathlibExt.BitstringEncoding

/-- There exists a subset of indices of the list `W` whose weights sum to `z`. Distinct
indices may carry equal weights. -/
def Attained (W : List ℕ) (z : ℕ) : Prop :=
  ∃ S : Finset (Fin W.length), ∑ i ∈ S, W.get i = z

/-- First the prescribed weights, then two arcs per target. -/
def layers (W : List ℕ) (S : ℕ) (T : List ℕ) : NetworkCode :=
  (0, T.length + 1, W.map (fun w => ((0, 1), w)) ++
    (T.zipIdx.map (fun p => ((p.2 + 1, p.2 + 2), p.1)) ++
      T.zipIdx.map (fun p => ((p.2 + 1, p.2 + 2), S - p.1))))

open MathlibExt.Combinatorics.Graph.ArcNetwork Finset

private abbrev arcs (W T : List ℕ) := (layers W W.sum T).2.2
private abbrev Edge (W T : List ℕ) := Fin (arcs W T).length

variable {W T : List ℕ}

private theorem arc_length (W T : List ℕ) :
    (arcs W T).length = W.length + (T.length + T.length) := by
  simp [arcs, layers]

private def initial (T : List ℕ) (i : Fin W.length) : Edge W T :=
  ⟨i.val, by rw [arc_length]; omega⟩

private def side (W : List ℕ) (j : Fin T.length) (b : Bool) : Edge W T :=
  ⟨W.length + (if b then 0 else T.length) + j.val, by rw [arc_length]; split <;> omega⟩

private theorem initial_data (i : Fin W.length) :
    arcTail (arcs W T) (initial T i) = 0 ∧ arcHead (arcs W T) (initial T i) = 1 ∧
    arcFlow (arcs W T) (initial T i) = W.get i := by
  simp [arcTail, arcHead, arcFlow, arcs, layers, List.get_eq_getElem, initial,
    List.getElem_append_left, i.isLt]

private theorem side_data (j : Fin T.length) (b : Bool) :
    arcTail (arcs W T) (side W j b) = j.val + 1 ∧
    arcHead (arcs W T) (side W j b) = j.val + 2 ∧
    arcFlow (arcs W T) (side W j b) = if b then T.get j else W.sum - T.get j := by
  cases b <;>
    simp [arcTail, arcHead, arcFlow, arcs, layers, List.get_eq_getElem, side,
      j.isLt, add_assoc]

private theorem edge_cases (e : Edge W T) : (∃ i, e = initial T i) ∨ ∃ j b, e = side W j b := by
  have he : e.val < W.length + (T.length + T.length) := e.isLt.trans_eq (arc_length _ _)
  by_cases h : e.val < W.length
  · exact Or.inl ⟨⟨e.val, h⟩, rfl⟩
  right
  by_cases hj : e.val < W.length + T.length
  · exact ⟨⟨e.val - W.length, by omega⟩, true, Fin.ext (by simp [side]; omega)⟩
  · exact ⟨⟨e.val - (W.length + T.length), by omega⟩, false, Fin.ext (by simp [side]; omega)⟩

private theorem levels (e : Edge W T) :
    arcHead (arcs W T) e = arcTail (arcs W T) e + 1 ∧ arcTail (arcs W T) e ≤ T.length := by
  rcases edge_cases e with ⟨i, rfl⟩ | ⟨j, b, rfl⟩
  · rw [(initial_data i).1, (initial_data i).2.1]; simp
  · rw [(side_data j b).1, (side_data j b).2.1]; exact ⟨rfl, j.isLt⟩

private theorem rank (e : Edge W T) : id (arcTail (arcs W T) e) < id (arcHead (arcs W T) e) := by
  rw [(levels e).1]; exact Nat.lt_succ_self _

private theorem dag (hne : W ≠ []) :
    IsSTDag (arcTail (arcs W T)) (arcHead (arcs W T)) 0 (T.length + 1) := by
  have atLevel (j : ℕ) (hj : j ≤ T.length) : ∃ e : Edge W T, arcTail (arcs W T) e = j := by
    cases j with
    | zero => exact ⟨initial T ⟨0, List.length_pos_iff.mpr hne⟩, (initial_data _).1⟩
    | succ j => exact ⟨side W ⟨j, hj⟩ true, (side_data _ _).1⟩
  refine ⟨⟨id, rank⟩, fun e => ?_, fun e => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [(levels e).1]; omega
  · have := (levels e).2; omega
  · obtain ⟨a, ha⟩ := atLevel (arcTail (arcs W T) e - 1) (by have := (levels e).2; omega)
    exact ⟨a, by rw [(levels a).1, ha]; omega⟩
  · exact atLevel _ (by have := levels e; omega)

private theorem first_unique {p : List (Edge W T)}
    (h : IsArcWalk (arcTail (arcs W T)) (arcHead (arcs W T)) 0 (T.length + 1) p)
    {i j : Fin W.length} (hi : initial T i ∈ p) (hj : initial T j ∈ p) : i = j := by
  let pred := fun e : Edge W T => decide (arcTail (arcs W T) e < 1 ∧ 1 ≤ arcHead (arcs W T) e)
  have he : p.countP pred = 1 := countP_cross_eq_one rank h (show 0 < 1 by decide)
    (Nat.succ_pos _)
  rw [List.countP_eq_length_filter, List.length_eq_one_iff] at he
  obtain ⟨a, ha⟩ := he
  have hx (u : Fin W.length) (hu : initial T u ∈ p) : initial T u = a := by
    rw [← List.mem_singleton, ← ha]
    exact List.mem_filter.mpr ⟨hu, by simp [pred, (initial_data u).1, (initial_data u).2.1]⟩
  exact Fin.ext (congrArg (fun e : Edge W T => e.val) ((hx i hi).trans (hx j hj).symm))

private theorem targets_of_decomposition (hw : ∀ w ∈ W, 0 < w)
    (h : HasFlowDecomposition (arcTail (arcs W T)) (arcHead (arcs W T)) 0 (T.length + 1)
      (arcFlow (arcs W T)) W.length) : ∀ z ∈ T, Attained W z := by
  obtain ⟨k, hk, p, w, hp⟩ := h
  obtain ⟨walk, _, load⟩ := isFlowDecomposition_iff.mp hp
  have used (i : Fin W.length) : ∃ a, initial T i ∈ p a := by
    by_contra! hn
    have he := load (initial T i)
    rw [(initial_data i).2.2] at he
    have hz (a) := List.count_eq_zero.mpr (hn a)
    simp only [hz, mul_zero, sum_const_zero] at he
    exact (hw _ (List.get_mem W i)).ne' he
  choose g hg using used
  have hinj : Function.Injective g := by
    intro i j hij
    exact first_unique (walk (g j)) (hij ▸ hg i) (hg j)
  have heq : W.length = k := le_antisymm (by simpa using Fintype.card_le_of_injective g hinj) hk
  let π := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hinj, by simp [heq]⟩)
  have formula (e : Edge W T) : arcFlow (arcs W T) e =
      ∑ i, if e ∈ p (g i) then w (g i) else 0 := by
    rw [load, ← Equiv.sum_comp π]
    refine sum_congr rfl fun i _ => ?_
    change w (g i) * (p (g i)).count e = _
    split
    · rename_i hm
      rw [List.count_eq_one_of_mem (IsArcWalk.nodup_of_rank id rank (walk (g i))) hm, mul_one]
    · rename_i hm
      rw [List.count_eq_zero.mpr hm, mul_zero]
  have hwg (i : Fin W.length) : w (g i) = W.get i := by
    rw [← (initial_data (T := T) i).2.2, formula, sum_eq_single_of_mem i (mem_univ _)]
    · simp [hg i]
    · intro j _ hne
      have hn : initial T i ∉ p (g j) := fun hmem => hne (first_unique (walk _) (hg j) hmem)
      simp [hn]
  intro z hz
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hz
  refine ⟨Finset.univ.filter fun i => side W j true ∈ p (g i), ?_⟩
  rw [Finset.sum_filter, ← show arcFlow (arcs W T) (side W j true) = T.get j from
    (side_data j true).2.2, formula]
  simp_rw [hwg]

private theorem serial_walk {E : Type} (a b : E → ℕ) {n : ℕ} (start : ℕ) (f : Fin n → E)
    (ha : ∀ i, a (f i) = start + i.val) (hb : ∀ i, b (f i) = start + i.val + 1) :
    IsArcWalk a b start (start + n) (List.ofFn f) := by
  induction n generalizing start with
  | zero => simpa using (walk_nil (tail := a) (head := b) (o := start))
  | succ n ih =>
    rw [List.ofFn_succ]
    apply walk_cons_mk (by simpa using ha 0)
    rw [hb, Fin.val_zero, add_zero, show start + (n + 1) = start + 1 + n by omega]
    exact ih (start + 1) _ (fun i => by rw [ha]; simp; omega) (fun i => by rw [hb]; simp; omega)

private theorem decomposition_of_targets (hw : ∀ w ∈ W, 0 < w)
    (h : ∀ z ∈ T, Attained W z) :
    HasFlowDecomposition (arcTail (arcs W T)) (arcHead (arcs W T)) 0 (T.length + 1)
      (arcFlow (arcs W T)) W.length := by
  choose S hs using fun j => h (T.get j) (T.get_mem j)
  let pick (i : Fin W.length) (j : Fin T.length) := side W j (decide (i ∈ S j))
  let p := fun i => initial T i :: List.ofFn (pick i)
  have walk (i) : IsArcWalk (arcTail (arcs W T)) (arcHead (arcs W T)) 0 (T.length + 1) (p i) := by
    apply walk_cons_mk (initial_data i).1
    rw [(initial_data i).2.1, Nat.add_comm T.length]
    apply serial_walk
    · intro j; unfold pick; rw [(side_data j _).1, Nat.add_comm]
    · intro j; unfold pick; rw [(side_data j _).2.1]; omega
  refine ⟨W.length, le_rfl, p, W.get, isFlowDecomposition_iff.mpr
    ⟨walk, fun i => hw _ (W.get_mem i), fun e => ?_⟩⟩
  have counts (i) : W.get i * (p i).count e = if e ∈ p i then W.get i else 0 := by
    by_cases he : e ∈ p i
    · rw [List.count_eq_one_of_mem (IsArcWalk.nodup_of_rank id rank (walk i)) he]
      simp [he]
    · simp [he, List.count_eq_zero.mpr he]
  simp_rw [counts]
  rcases edge_cases e with ⟨i, rfl⟩ | ⟨j, b, rfl⟩
  · have iff (a) : initial T i ∈ p a ↔ i = a := by
      constructor
      · exact fun he => first_unique (walk a) he List.mem_cons_self
      · rintro rfl; exact List.mem_cons_self
    simp [iff, (initial_data i).2.2]
  · have iff (i) : side W j b ∈ p i ↔ decide (i ∈ S j) = b := by
      unfold p
      rw [List.mem_cons, List.mem_ofFn]
      constructor
      · rintro (he | ⟨l, he⟩)
        · have he' := congrArg (arcTail (arcs W T)) he
          rw [(side_data j _).1, (initial_data i).1] at he'
          omega
        · have he' := congrArg (arcTail (arcs W T)) he
          unfold pick at he he'
          rw [(side_data l _).1, (side_data j _).1] at he'
          have hl : l = j := Fin.ext (by omega)
          subst l
          have hv := congrArg (fun e : Edge W T => e.val) he
          simp only [side] at hv
          cases hchoice : decide (i ∈ S j) <;> cases b <;> simp only [hchoice, Bool.false_eq_true,
            ↓reduceIte] at hv ⊢ <;> omega
      · intro he
        exact Or.inr ⟨j, by simp [pick, he]⟩
    rw [(side_data j b).2.2]
    simp_rw [iff]
    cases b
    · have total : W.sum = ∑ i : Fin W.length, W.get i := by rw [← List.sum_ofFn, List.ofFn_get]
      have hsum := sum_add_sum_compl (S j) W.get
      rw [hs] at hsum
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      rw [total, ← hsum, Nat.add_sub_cancel_left]
      rw [← Finset.sum_filter]
      congr 1
      ext; simp
    · simp only [↓reduceIte, decide_eq_true_eq]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, hs]

/-- For a nonempty list of positive weights, at most `W.length` paths suffice exactly
when each target is a subset sum. -/
theorem layers_iff (W T : List ℕ) (hne : W ≠ []) (hw : ∀ w ∈ W, 0 < w) :
    kfdParam (bitEncode (layers W W.sum T)) W.length = true ↔ ∀ z ∈ T, Attained W z := by
  classical
  rw [kfdParam, bitDecode_bitEncode]
  change decide (IsSTDag (arcTail (arcs W T)) (arcHead (arcs W T)) 0 (T.length + 1) ∧
    HasFlowDecomposition (arcTail (arcs W T)) (arcHead (arcs W T)) 0 (T.length + 1)
      (arcFlow (arcs W T)) W.length) = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨fun h => targets_of_decomposition hw h.2,
    fun h => ⟨dag hne, decomposition_of_targets hw h⟩⟩

end Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel

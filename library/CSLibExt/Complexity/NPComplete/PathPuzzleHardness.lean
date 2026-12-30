/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PathPuzzleDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to PATH PUZZLE

Use the exact four-item packing instance from the three-coloring reduction. Each item
contributes a strip of consecutive one-cell columns. A path across the board must visit
that entire strip on one row. Two-cell columns on either side allow the path to reach
any bin row and return. The strip lengths separate the contribution of these moves,
the number of items, and their total weight. This packing argument is derived here.

## References

J. Bosboom, E. D. Demaine, M. L. Demaine, A. Hesterberg, R. Kimball and J. Kopinsky,
*Path puzzles: discrete tomography with a path constraint is hard*, Graphs and Combinatorics
36 (2020), 251–267, doi:10.1007/s00373-019-02092-5, Theorem 3.4 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathPuzzle

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory

/-! ### Building paths a column at a time -/

-- The exit is in the next column. The two lists record column sizes and visited rows.
private inductive Strip (h : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Prop
  | nil {a} : a < h → Strip h a a [] []
  | one {a b cs rs} : Strip h a b cs rs → Strip h a b (1 :: cs) (a :: rs)
  | two {a b d cs rs} : a < h → (a + 1 = b ∨ b + 1 = a) → Strip h b d cs rs →
      Strip h a d (2 :: cs) (a :: b :: rs)

variable {h a b d : ℕ} {cs rs cs' rs' : List ℕ}

private theorem Strip.left (u : Strip h a b cs rs) : a < h := by
  induction u with
  | nil ha | two ha => exact ha
  | one _ ih => exact ih

private theorem Strip.join (u : Strip h a b cs rs) (v : Strip h b d cs' rs') :
    Strip h a d (cs ++ cs') (rs ++ rs') := by
  induction u with
  | nil => exact v
  | one _ ih => exact .one (ih v)
  | two ha e _ ih => exact .two ha e (ih v)

private theorem Strip.back (u : Strip h a b cs rs) : Strip h b a cs.reverse rs.reverse := by
  induction u with
  | nil ha => exact .nil ha
  | one v ih => simpa using ih.join (.one (.nil v.left))
  | two ha e v ih => simpa using ih.join (.two v.left e.symm (.nil ha))

private theorem Strip.straight (ha : a < h) (n : ℕ) :
    Strip h a a (List.replicate n 1) (List.replicate n a) := by
  induction n with
  | zero => exact .nil ha
  | succ _ ih => simpa only [List.replicate_succ] using Strip.one ih

-- Keep the tail strictly to the right of each new column. In particular, a vertical
-- move cannot return to a previously visited vertex.
private theorem Strip.walk (u : Strip h a b cs rs) (w c : ℕ) (hw : c + cs.length < w) :
    ∃ x y : Fin h × Fin w, x.1.val = a ∧ x.2.val = c ∧ y.1.val = b ∧
      y.2.val = c + cs.length ∧
      ∃ W : (SimpleGraph.pathGraph h □ SimpleGraph.pathGraph w).Walk x y,
        W.support.Nodup ∧ (∀ z ∈ W.support, c ≤ z.2.val) ∧
        W.support.map (fun z => z.1.val) = rs ++ [b] ∧
        ∀ j : ℕ, W.support.countP (fun z => z.2.val = c + j) = (cs ++ [1]).getD j 0 := by
  induction u generalizing c with
  | @nil a ha =>
    let x : Fin h × Fin w := (⟨a, ha⟩, ⟨c, hw⟩)
    refine ⟨x, x, rfl, rfl, rfl, rfl, .nil, by simp, by simp [x], rfl, ?_⟩
    rintro (_ | j) <;> simp [x]
  | @one a b cs rs v ih =>
    simp only [List.length_cons] at hw ⊢
    obtain ⟨x, y, hx, hc, hy, hw', W, hn, hl, hr, ht⟩ := ih (c + 1) (by omega)
    let z : Fin h × Fin w := (x.1, ⟨c, by omega⟩)
    have hz : (SimpleGraph.pathGraph h □ SimpleGraph.pathGraph w).Adj z x :=
      Or.inr ⟨SimpleGraph.pathGraph_adj.mpr (.inl hc.symm), rfl⟩
    have h0 : W.support.countP (fun t => t.2.val = c) = 0 :=
      List.countP_eq_zero.mpr fun t h => by have := hl t h; simp; omega
    refine ⟨z, y, hx, rfl, hy, by omega, .cons hz W, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun h => (Nat.not_succ_le_self c) (hl z h), hn⟩
    · simp only [SimpleGraph.Walk.support_cons, List.forall_mem_cons]
      exact ⟨le_rfl, fun t h => (Nat.le_succ _).trans (hl t h)⟩
    · simp only [SimpleGraph.Walk.support_cons, List.map_cons, hr, z, hx, List.cons_append]
    · rintro (_ | j)
      · simp [z, h0]
      · rw [show c + (j + 1) = c + 1 + j by omega]
        simp [ht, z, show c ≠ c + 1 + j by omega]
  | @two a b d cs rs ha e v ih =>
    simp only [List.length_cons] at hw ⊢
    obtain ⟨x, y, hx, hc, hy, hw', W, hn, hl, hr, ht⟩ := ih (c + 1) (by omega)
    let z : Fin h × Fin w := (x.1, ⟨c, by omega⟩)
    let t : Fin h × Fin w := (⟨a, ha⟩, z.2)
    have hz : (SimpleGraph.pathGraph h □ SimpleGraph.pathGraph w).Adj z x :=
      Or.inr ⟨SimpleGraph.pathGraph_adj.mpr (.inl hc.symm), rfl⟩
    have he : (SimpleGraph.pathGraph h □ SimpleGraph.pathGraph w).Adj t z :=
      Or.inl ⟨SimpleGraph.pathGraph_adj.mpr (by change a + 1 = x.1.val ∨ _; rwa [hx]), rfl⟩
    have h0 : W.support.countP (fun s => s.2.val = c) = 0 :=
      List.countP_eq_zero.mpr fun s h => by have := hl s h; simp; omega
    have hm (s : Fin h × Fin w) (hs : s.2.val = c) : s ∉ W.support :=
      fun h => by have := hl s h; omega
    refine ⟨t, y, rfl, rfl, hy, by omega, .cons he (.cons hz W), ?_, ?_, ?_, ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨he.ne, hm t rfl⟩, hm z rfl, hn⟩
    · simp only [SimpleGraph.Walk.support_cons, List.forall_mem_cons]
      exact ⟨le_rfl, le_rfl, fun s h => (Nat.le_succ _).trans (hl s h)⟩
    · simp only [SimpleGraph.Walk.support_cons, List.map_cons, hr, t, z, hx, List.cons_append]
    · rintro (_ | j)
      · simp [t, z, h0]
      · rw [show c + (j + 1) = c + 1 + j by omega]
        simp [ht, t, z, show c ≠ c + 1 + j by omega]

/-! ### Encoding the packing -/

-- Starting on row zero, take two steps down at a time until reaching row 2*j.
-- Spend the remaining steps bouncing between 2*j and 2*j+1.
private def trip (p j : ℕ) : List ℕ :=
  (List.range p).flatMap fun i =>
    [2 * min i j, 2 * min i j + 1, 2 * min i j + 1, 2 * min (i + 1) j]

private theorem reach {p : ℕ} (j : Fin p) :
    Strip (2 * p) 0 (2 * j.val) (List.replicate (2 * p) 2) (trip p j) := by
  suffices ∀ k, Strip (2 * p) 0 (2 * min k j.val) (List.replicate (2 * k) 2) (trip k j) by
    simpa [Nat.min_eq_right j.isLt.le] using this p
  intro k
  induction k with
  | zero => exact .nil (by have := j.isLt; omega)
  | succ k ih =>
    have step : Strip (2 * p) (2 * min k j.val) (2 * min (k + 1) j.val) [2, 2]
        [2 * min k j.val, 2 * min k j.val + 1, 2 * min k j.val + 1, 2 * min (k + 1) j.val] :=
      .two (by omega) (.inl rfl) (.two (by omega) (by omega) (.nil (by omega)))
    rw [Nat.mul_succ, List.replicate_add, trip, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    exact ih.join step

-- The two flanks use 8*p cells per item. Dividing a row clue by the scale discards
-- all flank visits and the last column. Modulo 4*p+5 the quotient counts items.
private def scale (p : ℕ) := 8 * p * (4 * p) + 2

private def width (p a : ℕ) := scale p * ((4 * p + 5) * a + 1)

private def block (p a : ℕ) :=
  List.replicate (2 * p) 2 ++ (List.replicate (width p a) 1 ++ List.replicate (2 * p) 2)

-- Four items make a round trip per bin. The last column adds one visit to row zero.
private def padding (p r : ℕ) :=
  8 * ((List.range p).flatMap (trip p)).count r + (if r = 0 then 1 else 0)

private def clue (p B r : ℕ) :=
  padding p r + if r % 2 = 0 then scale p * ((4 * p + 5) * B + 4) else 0

private def board (p B : ℕ) (xs : List ℕ) : PathPuzzleInstance :=
  let cs := xs.flatMap (block p)
  ((List.range (2 * p)).map (clue p B), cs ++ [1], ((0, 0), 2), ((0, cs.length), 3))

private theorem doors {p : ℕ} (hp : 0 < p) (B : ℕ) (xs : List ℕ) :
    WellFormed (board p B xs) := by
  simp [WellFormed, IsDoor, board, hp]

private theorem padding_lt (p r : ℕ) : padding p r < scale p := by
  have ht (j : ℕ) : (trip p j).length = p * 4 := by
    simp [trip, List.length_flatMap, List.sum_replicate]
  have hl : ((List.range p).flatMap (trip p)).length = p * (p * 4) := by
    simp [List.length_flatMap, ht, List.sum_replicate]
  have hc : ((List.range p).flatMap (trip p)).count r ≤ p * (p * 4) :=
    List.count_le_length.trans hl.le
  unfold padding scale
  rw [show 8 * p * (4 * p) = 8 * (p * (p * 4)) by ring]
  split <;> omega

private theorem layout {p : ℕ} (hp : 0 < p) (xs : List ℕ) (f : Fin xs.length → Fin p) :
    ∃ rs, Strip (2 * p) 0 0 (xs.flatMap (block p)) rs ∧ ∀ r : ℕ,
      rs.count r = ∑ i : Fin xs.length, (2 * (trip p (f i)).count r +
        if 2 * (f i).val = r then width p (xs.get i) else 0) := by
  induction xs with
  | nil => exact ⟨[], .nil (by omega), by simp⟩
  | cons x xs ih =>
    obtain ⟨rs, hs, hr⟩ := ih (fun i => f i.succ)
    have u := reach (f 0)
    have v := Strip.straight (show 2 * (f 0).val < 2 * p by omega) (width p x)
    have t := (u.join (v.join u.back)).join hs
    rw [List.reverse_replicate] at t
    refine ⟨_, t, fun r => ?_⟩
    erw [Fin.sum_univ_succ (n := xs.length)]
    have tail (i : Fin xs.length) : (x :: xs).get i.succ = xs.get i := rfl
    simp only [List.count_append, List.count_replicate, beq_iff_eq, List.count_reverse, hr,
      tail, List.get_cons_zero]
    ring

private theorem bin_sum {p : ℕ} {xs : List ℕ} (f : Fin xs.length → Fin p) (j : Fin p) :
    (∑ i ∈ Finset.univ.filter (fun i => f i = j), width p (xs.get i)) =
      scale p * ((4 * p + 5) * (∑ i ∈ Finset.univ.filter (fun i => f i = j), xs.get i) +
        (Finset.univ.filter (fun i => f i = j)).card) := by
  simp only [width, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one]

private theorem packing_path {p B : ℕ} (hp : 0 < p) {xs : List ℕ} (pack : ExactFourBin p B xs) :
    PathPuzzleFeasible (board p B xs) := by
  obtain ⟨f, hc, hw⟩ := pack
  obtain ⟨rs, hs, hr⟩ := layout hp xs f
  have counts (r : ℕ) (h : r < 2 * p) : (rs ++ [0]).count r = clue p B r := by
    have H : (∑ i, 2 * (trip p (f i)).count r) =
        8 * ((List.range p).flatMap (trip p)).count r := by
      rw [← Finset.sum_fiberwise Finset.univ f, List.count_flatMap,
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
        ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ _i ∈ Finset.univ.filter (fun i => f i = j), 2 * (trip p j).count r := by
          exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by simp [hc]; ring
    have G : (∑ i, if 2 * (f i).val = r then width p (xs.get i) else 0) =
        if r % 2 = 0 then scale p * ((4 * p + 5) * B + 4) else 0 := by
      split
      · let j : Fin p := ⟨r / 2, by omega⟩
        have eq (i : Fin xs.length) : 2 * (f i).val = r ↔ f i = j := by
          rw [Fin.ext_iff]; dsimp [j]; omega
        simp only [eq, ← Finset.sum_filter, bin_sum, hc, hw]
      · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
    rw [List.count_append, hr, Finset.sum_add_distrib, H, G, clue, padding]
    simp [List.count_cons, show 0 = r ↔ r = 0 from eq_comm, add_right_comm]
  let i := board p B xs
  have len : i.1.length = 2 * p := by simp [i, board]
  have hs' : Strip i.1.length 0 0 (xs.flatMap (block p)) rs := len.symm ▸ hs
  obtain ⟨x, y, hx, hx', hy, hy', W, hn, _, hrow, hcol⟩ :=
    hs'.walk i.2.1.length 0 (by simp [i, board])
  refine ⟨x, y, Prod.ext hx hx', Prod.ext hy (hy'.trans (Nat.zero_add _)), W,
    W.isPath_def.mpr hn, ?_, ?_⟩
  · intro r
    have h := counts r (r.isLt.trans_eq len)
    rw [← hrow, List.count_eq_countP, List.countP_map] at h
    change W.support.countP (fun v => v.1 = r) = i.1[r.val]
    have H : i.1[r.val] = clue p B r := by simp [i, board]
    rw [H, ← h]
    congr 1
  · intro c
    have h := hcol c.val
    rw [Nat.zero_add, List.getD_eq_getElem _ _ (show c.val <
      (xs.flatMap (block p) ++ [1]).length from c.isLt)] at h
    exact h

/-! ### Recovering the bins from any path -/

private def link (h : ℕ) (u v : List ℕ) : Prop := ∃ r < h, r ∈ u ∧ r ∈ v

private def column {i : PathPuzzleInstance} (L : List (Cell i)) (c : Fin i.2.1.length) :=
  (L.filter fun v => v.2 = c).map fun v => v.1.val

private theorem count_columns {i : PathPuzzleInstance} (L : List (Cell i)) (r : Fin i.1.length) :
    (List.ofFn (column L)).flatten.count r.val = L.countP (fun v => v.1 = r) := by
  rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
  induction L with
  | nil => simp [column]
  | cons v L ih =>
    have aux (c : Fin i.2.1.length) :
        (column (v :: L) c).count r.val = (column L c).count r.val +
          if v.2 = c then (if v.1 = r then 1 else 0) else 0 := by
      by_cases h : v.2 = c <;>
        simp [column, h, List.count_cons, ← Fin.ext_iff]
    simp only [Function.comp_apply] at ih ⊢
    simp [aux, Finset.sum_add_distrib, ih, List.countP_cons]

-- Every vertical cut has a horizontal path edge crossing it. No monotonicity
-- assumption on the solution is needed, even in the two-cell columns.
private theorem trace_columns {p B : ℕ} {xs : List ℕ} (sol : PathPuzzleFeasible (board p B xs)) :
    ∃ T : List (List ℕ), T.map List.length = xs.flatMap (block p) ++ [1] ∧
      T.IsChain (link (2 * p)) ∧ ∀ r < 2 * p, T.flatten.count r = clue p B r := by
  let i := board p B xs
  have len : i.1.length = 2 * p := by simp [i, board]
  change PathPuzzleFeasible i at sol
  obtain ⟨x, y, hx, hy, W, _, hr, hc⟩ := sol
  refine ⟨List.ofFn (column W.support), ?_, List.isChain_iff_getElem.mpr ?_, ?_⟩
  · rw [List.map_ofFn]
    change _ = i.2.1
    convert List.ofFn_get i.2.1 using 2
    funext c
    simp only [Function.comp_apply, column, List.length_map, ← List.countP_eq_length_filter]
    exact hc c
  · intro c h
    have hx0 : x.2.val = 0 := congrArg Prod.snd hx
    have hy0 : y.2.val + 1 = i.2.1.length := by
      change y.2.val + 1 = (xs.flatMap (block p) ++ [1]).length
      rw [show y.2.val = (xs.flatMap (block p)).length from congrArg Prod.snd hy]
      simp
    rw [List.length_ofFn] at h
    obtain ⟨e, he, hu, hv⟩ := W.exists_boundary_dart {v | v.2.val ≤ c}
      (show x.2.val ≤ c by omega) (show ¬y.2.val ≤ c by omega)
    change e.fst.2.val ≤ c at hu
    change ¬e.snd.2.val ≤ c at hv
    have adj := SimpleGraph.boxProd_adj.mp e.adj
    simp only [SimpleGraph.pathGraph_adj] at adj
    obtain ⟨eq₁, eq₂, eq₃⟩ : e.fst.2.val = c ∧ e.snd.2.val = c + 1 ∧ e.fst.1 = e.snd.1 := by
      rcases adj with ⟨_, ha⟩ | ⟨ha, hb⟩
      · omega
      · exact ⟨by omega, by omega, hb⟩
    rw [List.getElem_ofFn, List.getElem_ofFn]
    refine ⟨_, e.fst.1.isLt.trans_eq len, List.mem_map.mpr ⟨e.fst, List.mem_filter.mpr
      ⟨W.dart_fst_mem_support_of_mem_darts he, decide_eq_true (Fin.ext eq₁)⟩, rfl⟩,
      List.mem_map.mpr ⟨e.snd, List.mem_filter.mpr
      ⟨W.dart_snd_mem_support_of_mem_darts he, decide_eq_true (Fin.ext eq₂)⟩, ?_⟩⟩
    exact congrArg Fin.val eq₃.symm
  · intro r h
    let j : Fin i.1.length := ⟨r, h.trans_eq len.symm⟩
    refine (count_columns W.support j).trans ((hr j).trans ?_)
    change i.1[r] = _
    simp [i, board]

private theorem single_run {T : List (List ℕ)} {n : ℕ} (hn : 2 ≤ n)
    (hs : T.map List.length = List.replicate n 1) (hc : T.IsChain (link h)) :
    ∃ r < h, T.flatten = List.replicate n r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, List.replicate_succ, List.replicate_succ] at hs
  obtain ⟨x, l, rfl, hx, hl⟩ := List.map_eq_cons_iff.mp hs
  obtain ⟨y, l, rfl, _, _⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hx
  have hr : r < h := by
    obtain ⟨a, ha, hmem, _⟩ := (List.isChain_cons_cons.mp hc).1
    rwa [List.mem_singleton.mp hmem] at ha
  refine ⟨r, hr, ?_⟩
  have aux : ∀ (m : ℕ) (l : List (List ℕ)), ([r] :: l).IsChain (link h) →
      l.map List.length = List.replicate m 1 → l.flatten = List.replicate m r := by
    intro m
    induction m with
    | zero => intro l _ hl; simp at hl; simp [hl]
    | succ m ih =>
      intro l hc hl
      rw [List.replicate_succ] at hl
      obtain ⟨z, t, rfl, hz, ht⟩ := List.map_eq_cons_iff.mp hl
      obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hz
      obtain ⟨⟨a, _, ha, hb⟩, hc⟩ := List.isChain_cons_cons.mp hc
      have := (List.mem_singleton.mp hb).symm.trans (List.mem_singleton.mp ha)
      subst u
      simp [ih t hc ht, List.replicate_succ]
  rw [Nat.add_comm, List.flatten_cons, aux (k + 1) _ hc (by rwa [List.replicate_succ]),
    List.replicate_succ]
  rfl

private theorem recover {p : ℕ} (xs : List ℕ) {T : List (List ℕ)}
    (ht : T.map List.length = xs.flatMap (block p) ++ [1]) (hc : T.IsChain (link (2 * p))) :
    ∃ (f : Fin xs.length → Fin (2 * p)) (extra : List ℕ), extra.length = 8 * p * xs.length + 1 ∧
      ∀ r : ℕ, T.flatten.count r = extra.count r +
        ∑ i : Fin xs.length, if (f i).val = r then width p (xs.get i) else 0 := by
  induction xs generalizing T with
  | nil =>
    exact ⟨Fin.elim0, T.flatten, by simp [List.length_flatten, ht], by simp⟩
  | cons a xs ih =>
    rw [List.flatMap_cons, List.append_assoc] at ht
    obtain ⟨U, V, rfl, hu, hv⟩ := List.map_eq_append_iff.mp ht
    obtain ⟨f, extra, he, hf⟩ := ih hv hc.right_of_append
    have h := hc.left_of_append
    unfold block at hu
    obtain ⟨L, S, rfl, hl, hs⟩ := List.map_eq_append_iff.mp hu
    obtain ⟨M, R, rfl, hm, hr⟩ := List.map_eq_append_iff.mp hs
    have hw : 2 ≤ width p a :=
      (show 2 ≤ scale p by unfold scale; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨j, hj, hM⟩ := single_run hw hm h.right_of_append.left_of_append
    refine ⟨Fin.cons (α := fun _ => Fin (2 * p)) ⟨j, hj⟩ f,
      L.flatten ++ R.flatten ++ extra, ?_, fun r => ?_⟩
    · simp only [List.length_append, he, List.length_flatten, hl, hr, List.sum_replicate,
        smul_eq_mul, List.length_cons]
      ring
    · erw [Fin.sum_univ_succ (n := xs.length)]
      have tail (i : Fin xs.length) : (a :: xs).get i.succ = xs.get i := rfl
      simp only [List.flatten_append, List.count_append, hM, List.count_replicate, beq_iff_eq,
        hf, Fin.cons_zero, Fin.cons_succ, List.get_cons_zero, tail]
      ring

private theorem path_packing {p B : ℕ} {xs : List ℕ} (hlen : xs.length = 4 * p)
    (sol : PathPuzzleFeasible (board p B xs)) : ExactFourBin p B xs := by
  obtain ⟨T, ht, hc, hr⟩ := trace_columns sol
  obtain ⟨g, extra, he, hg⟩ := recover xs ht hc
  have hs : 0 < scale p := by unfold scale; omega
  have he' (r : ℕ) : extra.count r < scale p := by
    rw [hlen] at he
    exact List.count_le_length.trans_lt (by unfold scale; omega)
  have even (i : Fin xs.length) : (g i).val % 2 = 0 := by
    by_contra hn
    have h := hr _ (g i).isLt
    rw [hg, clue, ite_eq_right hn, add_zero] at h
    have hle : width p (xs.get i) ≤ padding p (g i) := by
      rw [← h]
      refine le_trans ?_ (Nat.le_add_left _ _)
      simpa using Finset.single_le_sum
        (f := fun j => if (g j).val = (g i).val then width p (xs.get j) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (padding_lt p (g i)).not_ge ((Nat.le_mul_of_pos_right _ (by omega)).trans hle)
  let f : Fin xs.length → Fin p := fun i => ⟨(g i).val / 2, by omega⟩
  have bins (j : Fin p) : (Finset.univ.filter (fun i => f i = j)).card = 4 ∧
      (∑ i ∈ Finset.univ.filter (fun i => f i = j), xs.get i) = B := by
    have eq (i : Fin xs.length) : (g i).val = 2 * j.val ↔ f i = j := by
      have := even i
      rw [Fin.ext_iff]; dsimp [f]; omega
    have h := hr (2 * j.val) (by omega)
    rw [hg, clue, ite_eq_left (by omega)] at h
    simp only [eq, ← Finset.sum_filter, bin_sum] at h
    have h' := congrArg (· / scale p) h
    rw [Nat.add_mul_div_left _ _ hs, Nat.add_mul_div_left _ _ hs,
      Nat.div_eq_of_lt (he' _), Nat.div_eq_of_lt (padding_lt _ _), zero_add, zero_add] at h'
    have small : (Finset.univ.filter (fun i => f i = j)).card < 4 * p + 5 := by
      have := Finset.card_filter_le Finset.univ (fun i => f i = j)
      simp [hlen] at this
      omega
    have hmod := congrArg (· % (4 * p + 5)) h'
    rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (by omega)] at hmod
    rw [hmod] at h'
    exact ⟨hmod, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h')⟩
  exact ⟨f, fun j => (bins j).1, fun j => (bins j).2⟩

/-! ### The coordinate multiplicities of the three-coloring construction -/

open Finset

-- Push a test function through the port labels. At the endpoints the two exceptional
-- values are A and B; the remaining vertices are numbered consecutively by dummyRank.
private theorem ports {n u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (A B : ℕ) (F : ℕ → ℕ) :
    (∑ w ∈ range n, if w = u then A else if w = v then B else F (dummyRank u v w)) =
      A + B + ∑ w ∈ range (n - 2), F w := by
  let idx (w : ℕ) := if w = u then 0 else if w = v then 1 else 2 + dummyRank u v w
  have hi : Set.InjOn idx ↑(range n) := by
    intro a _ b _ hab
    dsimp only [idx] at hab
    split_ifs at hab <;> try omega
    unfold dummyRank at hab
    split_ifs at hab <;> omega
  have he : (range n).image idx = range n := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr hi).ge
    intro i h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    rw [mem_range] at hw ⊢
    dsimp only [idx, dummyRank]
    split_ifs <;> omega
  let g (i : ℕ) := if i = 0 then A else if i = 1 then B else F (i - 2)
  calc
    _ = ∑ w ∈ range n, g (idx w) := by
      apply sum_congr rfl
      intro w _
      by_cases h : w = u
      · simp [g, idx, h]
      by_cases k : w = v
      · simp [g, idx, k, Ne.symm huv]
      simp [g, idx, h, k, show 2 + dummyRank u v w ≠ 1 by omega]
    _ = ∑ w ∈ range n, g w := by rw [← sum_image hi, he]
    _ = _ := by
      have h : n = 2 + (n - 2) := by omega
      conv => lhs; rw [h, sum_range_add]
      simp [g, sum_range_succ, show ∀ w : ℕ, 2 + w ≠ 1 by intro; omega]

private theorem rect (F : ℕ → ℕ) (m n : ℕ) :
    (∑ e ∈ range m, ∑ v ∈ range n, F (e * n + v)) = ∑ i ∈ range (m * n), F i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem rotate (F : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range m, F ((i + 1) % m)) = ∑ i ∈ range m, F i := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, sum_range_succ' F, Nat.mod_self]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hi))]

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)

private def gridScore (F : ℕ → ℕ) (n e : ℕ) :=
  ∑ c ∈ range 3, ∑ v ∈ range n, F (3 * (e * n + v) + c)

private theorem grid_total (F : ℕ → ℕ) (n m : ℕ) :
    (∑ e ∈ range m, gridScore F n e) = ∑ i ∈ range (3 * n * m), F i := by
  unfold gridScore
  simp_rw [sum_comm (s := range 3) (t := range n)]
  rw [rect (fun i => ∑ c ∈ range 3, F (3 * i + c)) m n]
  simp_rw [Nat.mul_comm 3, rect F, show n * 3 * m = m * n * 3 by ring]

private def port (u v b c w : ℕ) : ℕ × ℕ :=
  if w = u then (b, b + c) else if w = v then (b + 1, b + c)
  else (b + 3 + dummyRank u v w, b + 3 + dummyRank u v w)

private theorem per_edge {n u v : ℕ} (hn : 3 ≤ n) (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (b : ℕ) (F G H : ℕ → ℕ) :
    (∑ c ∈ range 3, (F (b + 2) + G (b + c) + H (b + n) +
      ∑ w ∈ range n, (F (port u v b c w).1 + G (port u v b c w).2 + H (b + w)))) =
      3 * ∑ w ∈ range (n + 1), (F (b + w) + G (b + w) + H (b + w)) := by
  have x (c : ℕ) : (∑ w ∈ range n, F (port u v b c w).1) =
      F b + F (b + 1) + ∑ w ∈ range (n - 2), F (b + 3 + w) := by
    rw [← ports hu hv huv _ _ (fun w => F (b + 3 + w))]
    apply sum_congr rfl; intro w _; unfold port; split_ifs <;> rfl
  have y (c : ℕ) : (∑ w ∈ range n, G (port u v b c w).2) =
      G (b + c) + G (b + c) + ∑ w ∈ range (n - 2), G (b + 3 + w) := by
    rw [← ports hu hv huv _ _ (fun w => G (b + 3 + w))]
    apply sum_congr rfl; intro w _; unfold port; split_ifs <;> rfl
  have split3 (f : ℕ → ℕ) : (∑ w ∈ range (n + 1), f (b + w)) =
      f b + f (b + 1) + f (b + 2) + ∑ w ∈ range (n - 2), f (b + 3 + w) := by
    rw [show n + 1 = 3 + (n - 2) by omega, sum_range_add]
    simp [sum_range_succ, Nat.add_assoc]
  simp only [sum_add_distrib, x, y, split3 F, split3 G, sum_range_succ (fun w => H (b + w)) n]
  simp only [sum_const, card_range, smul_eq_mul, sum_range_succ _ 2,
    sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero, Nat.add_zero]
  ring

private theorem by_edge (n : ℕ) (es : Edges) (f : Triple → ℕ) :
    let m := es.length
    let base e := 3 * n * m + e * (n + 1)
    let g e w c := 3 * (e * n + w) + c
    ((colorTriples n es).map f).sum = ∑ e ∈ range m, ∑ c ∈ range 3,
      (f (base e + 2, base e + c, base e + n) +
        (∑ w ∈ range n, f (g e w c, g e w c, base e + w)) +
        (∑ w ∈ range n, f (g e w c, g ((e + 1) % m) w c, g e w c)) +
        (∑ w ∈ range n, let uv := es.getD e (0, 0)
          let z := port uv.1 uv.2 (base e) c w
          f (z.1, z.2, g e w c))) := by
  intro m base g
  have grid (A : ℕ → ℕ → Triple) :
      (((List.range n).flatMap fun w => (List.range m).map (A w)).map f).sum =
        ∑ e ∈ range m, ∑ w ∈ range n, f (A w e) := by
    rw [sum_comm]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
        List.sum_append, sum_range_succ, ih, List.map_map, ← List.sum_toFinset _ List.nodup_range,
        List.toFinset_range]
      rfl
  have free (c : ℕ) : ((freeTriples n m c).map f).sum =
      ∑ e ∈ range m, f (base e + 2, base e + c, base e + n) := by
    rw [freeTriples, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rfl
  have ports_eq (c : ℕ) : portTriples n es c = (List.range n).flatMap fun w =>
      (List.range m).map fun e =>
        let uv := es.getD e (0, 0)
        let z := port uv.1 uv.2 (base e) c w
        (z.1, z.2, g e w c) := by
    apply List.flatMap_congr; intro w _
    apply List.map_congr_left; intro e _
    dsimp only [port, base, g, m]
    split_ifs <;> rfl
  have three (G : ℕ → ℕ) : (∑ c ∈ range 3, G c) = G 0 + G 1 + G 2 := by
    simp [sum_range_succ]
  dsimp only [base, g, m] at grid free ports_eq ⊢
  simp only [colorTriples, List.map_append, List.sum_append, free, ports_eq, passTriples,
    absorbTriples, grid, sum_add_distrib]
  simp only [three, sum_add_distrib]

-- In each coordinate the first 3*n*m labels occur twice and each remaining label
-- occurs three times. Sum arbitrary test functions first, then specialize to indicators.
private def total (n m : ℕ) (F : ℕ → ℕ) :=
  2 * (∑ i ∈ range (3 * n * m), F i) +
    3 * (∑ i ∈ range (m * (n + 1)), F (3 * n * m + i))

private theorem histogram {n : ℕ} {es : Edges} (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (F G H : ℕ → ℕ) :
    ((colorTriples n es).map (fun t => F t.1 + G t.2.1 + H t.2.2)).sum =
      total n es.length F + total n es.length G + total n es.length H := by
  let m := es.length
  let b (e : ℕ) := 3 * n * m + e * (n + 1)
  rw [by_edge]
  calc
    _ = ∑ e ∈ range m, (3 * (∑ w ∈ range (n + 1),
        (F (b e + w) + G (b e + w) + H (b e + w))) +
        2 * gridScore F n e + gridScore G n e + gridScore G n ((e + 1) % m) +
        2 * gridScore H n e) := by
      apply sum_congr rfl
      intro e h
      have hm : es.getD e (0, 0) ∈ es := by
        rw [List.getD_eq_getElem _ _ (mem_range.mp h)]; exact List.getElem_mem _
      obtain ⟨hu, hv, huv⟩ := he _ hm
      rw [← per_edge hn hu hv huv (b e)]
      simp only [gridScore, b, m, sum_add_distrib]
      ring
    _ = _ := by
      have edges (f : ℕ → ℕ) :
          (∑ e ∈ range m, ∑ w ∈ range (n + 1), f (b e + w)) =
          ∑ i ∈ range (m * (n + 1)), f (3 * n * m + i) := by
        simp only [b, Nat.add_assoc]
        exact rect (fun i => f (3 * n * m + i)) m (n + 1)
      simp only [sum_add_distrib, ← mul_sum, rotate (gridScore G n), grid_total, edges, total, m]
      ring

private theorem frequency {n m : ℕ} {ts : List Triple} {coord : Triple → ℕ}
    (eq : ∀ F, (ts.map fun t => F (coord t)).sum = total n m F) :
    (∀ t ∈ ts, coord t < (4 * n + 1) * m) ∧
    ∀ i < (4 * n + 1) * m, (ts.filter (fun t => decide (coord t = i))).length =
      if i < 3 * n * m then 2 else 3 := by
  have aux (i : ℕ) : (ts.filter (fun t => decide (coord t = i))).length =
      if i < 3 * n * m then 2 else if i < (4 * n + 1) * m then 3 else 0 := by
    let F := fun j : ℕ => if j = i then 1 else 0
    have hs : (∑ j ∈ range ((4 * n + 1) * m), F j) =
        (∑ j ∈ range (3 * n * m), F j) + ∑ j ∈ range (m * (n + 1)), F (3 * n * m + j) := by
      rw [show (4 * n + 1) * m = 3 * n * m + m * (n + 1) by ring, sum_range_add]
    have ht (k : ℕ) : (∑ j ∈ range k, F j) = if i < k then 1 else 0 := by simp [F]
    rw [ht, ht] at hs
    have h (l : List Triple) : (l.filter (fun t => decide (coord t = i))).length =
        (l.map fun t => F (coord t)).sum := by
      induction l with
      | nil => rfl
      | cons t l ih => by_cases h : coord t = i <;> simp [h, F, ih, add_comm]
    rw [h ts, eq, total, ht]
    split_ifs at hs ⊢ <;> omega
  constructor
  · intro t ht
    have h' : 3 * n * m ≤ (4 * n + 1) * m := Nat.mul_le_mul_right m (by omega)
    have hm : t ∈ ts.filter (fun u => decide (coord u = coord t)) :=
      List.mem_filter.mpr ⟨ht, by simp⟩
    have := List.length_pos_of_mem hm
    rw [aux] at this
    split_ifs at this <;> omega
  · intro i hi; simp [aux, hi]

private theorem color_bins {n : ℕ} {es : Edges} (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let p := (colorTriples n es).length
    let B := binTarget ((4 * n + 1) * es.length)
    0 < p ∧ (colorItems n es).length = 4 * p ∧ (colorItems n es).sum = p * B ∧
      ((edgeGraph n es).Colorable 3 ↔ ExactFourBin p B (colorItems n es)) := by
  intro p B
  have hz : total n es.length (fun _ => 0) = 0 := by simp [total]
  have hx := frequency (n := n) (m := es.length) (ts := colorTriples n es)
    (coord := Prod.fst) (fun F => by simpa [hz] using histogram hn he F (fun _ => 0) (fun _ => 0))
  have hy := frequency (n := n) (m := es.length) (ts := colorTriples n es)
    (coord := (·.2.1)) (fun F => by simpa [hz] using histogram hn he (fun _ => 0) F (fun _ => 0))
  have ht := frequency (n := n) (m := es.length) (ts := colorTriples n es)
    (coord := (·.2.2)) (fun F => by simpa [hz] using histogram hn he (fun _ => 0) (fun _ => 0) F)
  let q := (4 * n + 1) * es.length
  let cut := 3 * n * es.length
  have hq : 1 ≤ q := by dsimp [q]; nlinarith
  have hc : cut ≤ q := Nat.mul_le_mul_right _ (by omega)
  have hp : (colorTriples n es).length = 3 * q - cut := by
    have h : (colorTriples n es).length = 2 * (3 * n * es.length) +
        3 * (es.length * (n + 1)) := by
      simpa [total, List.sum_replicate] using
        histogram hn he (fun _ => 1) (fun _ => 0) (fun _ => 0)
    have heq : (colorTriples n es).length + cut = 3 * q := by rw [h]; dsimp [cut, q]; ring
    omega
  have hbounds (t : Triple) (h : t ∈ colorTriples n es) :=
    And.intro (hx.1 t h) (And.intro (hy.1 t h) (ht.1 t h))
  refine ⟨by unfold p; omega, (fourBinItems_length_and_pos q cut _ hq hc hp).1,
    fourBinItems_sum q cut _ hq hc hp hbounds hx.2 hy.2 ht.2,
    (colorable_iff_threeDM n es hn hm he).trans ?_⟩
  exact threeDM_iff_exactFourBin q cut (colorTriples n es) hq hbounds hx.2 hy.2 ht.2

/-! ### Polynomial-time construction on the bit encodings -/

open Polynomial

variable {α : Type} [BitstringEncoding α]

private theorem poly_min {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => min (f a) (g a)) := by
  exact (((hf.pair hg).comp PolyRaw.natLt).ite hf hg).congr fun x => by
    simp only [decide_eq_true_eq]; split <;> omega

private theorem poly_count {l : α → List ℕ} {r : α → ℕ} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw (fun a => (l a).count (r a)) := by
  have h : PolyRaw (fun a => (l a).flatMap fun i => if i = r a then [i] else []) := by
    refine PolyRaw.listFlatMap hl ?_
    simpa only [decide_eq_true_eq] using
      ((PolyRaw.snd.pair (PolyRaw.fst.comp hr)).comp PolyRaw.natEq).ite
        PolyRaw.snd.singleton PolyRaw.nil
  refine (h.comp PolyRaw.length).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons i t ih => by_cases hi : i = r a <;> simp [hi, ih]

private theorem poly_trip {p j : α → ℕ}
    (hp : PolyRaw (fun a => List.range (p a))) (hj : PolyRaw j) :
    PolyRaw (fun a => trip (p a) (j a)) := by
  unfold trip
  refine PolyRaw.listFlatMap hp ?_
  have h : PolyRaw (fun z : α × ℕ => j z.1) := PolyRaw.fst.comp hj
  have a := (PolyRaw.const 2).natMul (poly_min PolyRaw.snd h)
  have b := a.natAdd (PolyRaw.const 1)
  have c := (PolyRaw.const 2).natMul (poly_min (PolyRaw.snd.natAdd (PolyRaw.const 1)) h)
  exact a.cons (b.cons (b.cons c.singleton))

private theorem poly_scale {p : α → ℕ} (hp : PolyRaw p) : PolyRaw (fun a => scale (p a)) :=
  (((PolyRaw.const 8).natMul hp).natMul ((PolyRaw.const 4).natMul hp)).natAdd (PolyRaw.const 2)

private theorem poly_clue {p B r : α → ℕ} (hp : PolyRaw p)
    (hpr : PolyRaw (fun a => List.range (p a))) (hB : PolyRaw B) (hr : PolyRaw r) :
    PolyRaw (fun a => clue (p a) (B a) (r a)) := by
  have ht : PolyRaw (fun a => (List.range (p a)).flatMap (trip (p a))) :=
    PolyRaw.listFlatMap hpr (poly_trip (p := fun z : α × ℕ => p z.1)
      (PolyRaw.fst.comp hpr) PolyRaw.snd)
  have zero {f : α → ℕ} (hf : PolyRaw f) := (hf.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have hd := ((PolyRaw.const 8).natMul (poly_count ht hr)).natAdd
    ((zero hr).ite (PolyRaw.const 1) (PolyRaw.const 0))
  have he := zero ((hr.pair (PolyRaw.const 2)).comp BinaryNatArith.natMod_raw)
  have hw := (poly_scale hp).natMul
    (((((PolyRaw.const 4).natMul hp).natAdd (PolyRaw.const 5)).natMul hB).natAdd (PolyRaw.const 4))
  simpa only [clue, padding, decide_eq_true_eq] using hd.natAdd (he.ite hw (PolyRaw.const 0))

private theorem poly_val {q d e i j k : α → ℕ} (hq : PolyRaw q) (hd : PolyRaw d)
    (he : PolyRaw e) (hi : PolyRaw i) (hj : PolyRaw j) (hk : PolyRaw k) :
    PolyRaw (fun x => binVal (q x) (d x) (e x) (i x) (j x) (k x)) := by
  have hr := (PolyRaw.const 4).natMul hq
  have hr2 := hr.natMul hr
  have nine : PolyRaw (fun _ : α => (9 : ℕ)) := PolyRaw.const 9
  simp only [binVal, pow_succ, pow_zero, one_mul]
  exact ((((hd.natMul (nine.natMul (hr2.natMul hr))).natAdd (he.natMul (nine.natMul hr2))).natAdd
    (hi.natMul (nine.natMul hr))).natAdd (hj.natMul nine)).natAdd hk

private theorem poly_target {q : α → ℕ} (hq : PolyRaw q) :
    PolyRaw (fun a => binTarget (q a)) := by
  have d := hq.natSub (PolyRaw.const 1)
  exact poly_val hq (PolyRaw.const 85) d d d (PolyRaw.const 5)

private theorem poly_items {q cut : α → ℕ} {ts : α → List Triple}
    (hq : PolyRaw q) (hr : PolyRaw (fun a => List.range (q a)))
    (hc : PolyRaw cut) (ht : PolyRaw ts) :
    PolyRaw (fun a => fourBinItems (q a) (cut a) (ts a)) := by
  have side {f g : α × ℕ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun a => (List.range (q a)).flatMap fun i =>
        if i < cut a then [f (a, i), g (a, i)] else [f (a, i), g (a, i), g (a, i)]) := by
    refine PolyRaw.listFlatMap hr ?_
    have h := (PolyRaw.snd.pair (PolyRaw.fst.comp hc)).comp PolyRaw.natLt
    simpa only [decide_eq_true_eq] using h.ite (hf.cons hg.singleton)
      (hf.cons (hg.cons hg.singleton))
  have a : PolyRaw (fun x : α × ℕ => q x.1) := PolyRaw.fst.comp hq
  have d := (a.natSub (PolyRaw.const 1)).natSub PolyRaw.snd
  have z := PolyRaw.const (α := α × ℕ) (0 : ℕ)
  have x (k : ℕ) := poly_val a (PolyRaw.const 1) z z d (PolyRaw.const k)
  have y (k : ℕ) := poly_val a (PolyRaw.const 4) z d z (PolyRaw.const k)
  have w (k : ℕ) := poly_val a (PolyRaw.const 16) d z z (PolyRaw.const k)
  have t : PolyRaw (fun a => tItems (q a) (ts a)) := by
    unfold tItems
    refine PolyRaw.listMap ht ?_
    exact poly_val (PolyRaw.fst.comp hq) (PolyRaw.const 64) (PolyRaw.snd_snd.comp PolyRaw.snd)
      (PolyRaw.snd_snd.comp PolyRaw.fst) PolyRaw.snd_fst (PolyRaw.const 1)
  exact (((side (x 2) (x 1)).append (side (y 2) (y 1))).append (side (w 0) (w 2))).append t

-- Carry the two size parameters as list lengths. When expanding a binary item into
-- columns, cap it at the total weight of a valid instance, even on arbitrary inputs.
private abbrev Data := List ℕ × List Triple × List ℕ

private def puzzle (a : Data) : PathPuzzleInstance :=
  let p := a.2.1.length
  let B := binTarget a.1.length
  board p B (a.2.2.map (min (p * B)))

private theorem poly_copies {f : α → ℕ} (hf : PolyRaw (fun a => List.range (f a))) (v : ℕ) :
    PolyRaw (fun a => List.replicate (f a) v) := by
  have h : PolyRaw (fun a => (List.range (f a)).map fun _ => v) :=
    PolyRaw.listMap hf (PolyRaw.const v)
  exact h.congr fun a => by simp

private theorem poly_puzzle : PolyRaw puzzle := by
  let p (a : Data) := a.2.1.length
  let B (a : Data) := binTarget a.1.length
  have hp : PolyRaw p := PolyRaw.snd_fst.comp PolyRaw.length
  have hr : PolyRaw (fun a => List.range (p a)) := PolyRaw.snd_fst.comp PolyRaw.rangeLength
  have hB : PolyRaw B := poly_target (PolyRaw.fst.comp PolyRaw.length)
  have ht : PolyRaw (fun a => List.range (2 * p a)) := by
    refine PolyRaw.range ((PolyRaw.const 2).natMul hp) (2 * X) ?_
    intro a
    have h := PolyRaw.length_le_encode_list a.2.1
    simp only [p, eval_mul, eval_ofNat, eval_X, PolyRaw.encode_prod, List.length_append,
      length_delimit]
    omega
  have rows : PolyRaw (fun a => (List.range (2 * p a)).map (clue (p a) (B a))) :=
    PolyRaw.listMap ht (poly_clue (PolyRaw.fst.comp hp) (PolyRaw.fst.comp hr)
      (PolyRaw.fst.comp hB) PolyRaw.snd)
  have hp' : PolyRaw (fun z : Data × ℕ => p z.1) := PolyRaw.fst.comp hp
  have size := poly_min (hp'.natMul (PolyRaw.fst.comp hB)) PolyRaw.snd
  have hwidth : PolyRaw (fun z : Data × ℕ =>
      width (p z.1) (min (p z.1 * B z.1) z.2)) :=
    (poly_scale hp').natMul (((((PolyRaw.const 4).natMul hp').natAdd
      (PolyRaw.const 5)).natMul size).natAdd (PolyRaw.const 1))
  have runs : PolyRaw (fun z : Data × ℕ =>
      List.range (width (p z.1) (min (p z.1 * B z.1) z.2))) := by
    let R : Polynomial ℕ := 4 * X
    let bound : Polynomial ℕ := 85 * (9 * R ^ 3) + X * (9 * R ^ 2) + X * (9 * R) + X * 9 + 5
    refine PolyRaw.range hwidth ((8 * X * (4 * X) + 2) * ((4 * X + 5) * (X * bound) + 1)) ?_
    intro z
    have hp₁ : p z.1 ≤ (bitEncode z).length := by
      have := PolyRaw.length_le_encode_list z.1.2.1
      simp only [p, PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have hq : z.1.1.length ≤ (bitEncode z).length := by
      have := PolyRaw.length_le_encode_list z.1.1
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have hd : z.1.1.length - 1 ≤ (bitEncode z).length := by omega
    simp only [width, scale, B, binTarget, binVal, bound, R, eval_add, eval_mul, eval_pow,
      eval_ofNat, eval_X, eval_one]
    gcongr
    exact (min_le_left _ _).trans (by gcongr)
  have pad := poly_copies (f := fun z : Data × ℕ => 2 * p z.1) (PolyRaw.fst.comp ht) 2
  have cols : PolyRaw (fun a : Data => (a.2.2.map (min (p a * B a))).flatMap (block (p a))) := by
    simp only [List.flatMap_map]
    refine PolyRaw.listFlatMap PolyRaw.snd_snd ?_
    exact pad.append ((poly_copies runs 1).append pad)
  exact rows.pair ((cols.append (PolyRaw.const [1])).pair ((PolyRaw.const ((0, 0), 2)).pair
    (((PolyRaw.const 0).pair (cols.comp PolyRaw.length)).pair (PolyRaw.const 3))))

private def data (n : ℕ) (es : Edges) : Data :=
  (List.range ((4 * n + 1) * es.length), colorTriples n es, colorItems n es)

private theorem poly_data : PolyRaw (fun a : List Bool × Edges => data a.1.length a.2) := by
  have hn : PolyRaw (fun a : List Bool × Edges => a.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hm : PolyRaw (fun a : List Bool × Edges => a.2.length) := PolyRaw.snd.comp PolyRaw.length
  have hq := (((PolyRaw.const 4).natMul hn).natAdd (PolyRaw.const 1)).natMul hm
  have hc := ((PolyRaw.const 3).natMul hn).natMul hm
  have hr := PolyRaw.range hq ((4 * X + 1) * X) (fun a => by
    have := PolyRaw.length_le_encode_list a.1
    have := PolyRaw.length_le_encode_list a.2
    simp only [eval_mul, eval_X, eval_add, eval_ofNat, eval_one, PolyRaw.encode_prod,
      List.length_append, length_delimit]
    gcongr <;> omega)
  have ht := ExactCoverBy3Sets.poly_triples
  exact hr.pair (ht.pair (poly_items hq hr hc ht))

private theorem correct {n : ℕ} {es : Edges} (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = pathPuzzleDec (bitEncode (puzzle (data n es))) := by
  obtain ⟨hp, hl, hs, hiff⟩ := color_bins hn hm he
  have hcap : (colorItems n es).map
      (min ((colorTriples n es).length * binTarget ((4 * n + 1) * es.length))) =
      colorItems n es := by
    rw [← hs]
    exact (List.map_congr_left (g := id) fun _ h => Nat.min_eq_right (List.le_sum_of_mem h)).trans
      (List.map_id _)
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [data, puzzle, List.length_range, hcap, pathPuzzleDec, bitDecode_bitEncode,
    decide_eq_true_eq, doors hp, true_and, hiff]
  exact ⟨fun h => packing_path hp h.2,
    fun h => ⟨fun e hx => ⟨(he e hx).1, (he e hx).2.1⟩, path_packing hl h⟩⟩

/-- **SAT reduces to PATH PUZZLE with complete row and column information.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bosboom, Demaine, Demaine, Hesterberg, Kimball and Kopinsky
(2020), Theorem 3.4. -/
public theorem satDec_polyManyOneRed_pathPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathPuzzleDec := by
  let readInput (a : List Bool × List (List Bool × List Bool)) :=
    (a.1, a.2.map fun e => (e.1.length, e.2.length))
  have hread : PolyRaw readInput := by
    unfold readInput
    refine PolyRaw.pair PolyRaw.fst (PolyRaw.listMap
      (f := fun _ (e : List Bool × List Bool) => (e.1.length, e.2.length)) PolyRaw.snd ?_)
    exact (PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)
  obtain ⟨f, hf, hf'⟩ := hread.comp (poly_data.comp poly_puzzle)
  let frame := StreamScan.scan ExactCoverBy3Sets.frameStep (fun _ => []) none
  have hframe : IsPolyTime frame := StreamScan.polyScan _ _ _
  refine ⟨f ∘ frame ∘ reduceCol, (isPolyTime_reduceCol.comp hframe).comp hf, fun x => ?_⟩
  have H (n : ℕ) (es : Edges) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
      (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
      col3Dec (encodeE n es) = pathPuzzleDec (f (frame (encodeE n es))) := by
    rw [show frame (encodeE n es) = _ from ExactCoverBy3Sets.frameGraph_eq n es, hf']
    simpa [readInput, List.map_map, Function.comp_def] using correct hn hm he
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    apply H _ _ h.three_le
    · rw [List.length_reverse]
      exact List.length_pos_of_mem h.palette.1
    · simpa only [List.mem_reverse] using h.em_lt
  · exact H 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
      (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.PathPuzzle

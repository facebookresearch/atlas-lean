/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FloodItDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Forall2
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# FLOOD-IT belongs to NP

Record the first time each tile joins the flooded region and its distance from the origin in
that region at that time. The verifier checks a local condition: every non-origin tile has a
neighbour with an earlier time or the same time and a smaller distance. Tiles with equal times
must have equal initial colors. Conversely these conditions suffice: play that common color at
each recorded time, filling gaps arbitrarily. Induction on time and then distance shows each
tile joins by its recorded time.

The verifier never enumerates times up to the binary bound `k`: even a large time has at most
as many bits as `k`. It checks the square shape by checking consecutive coordinates in row-major
order against a sentinel, without computing the square of the binary side length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FloodIt

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Tile (n : ℕ) := Fin n × Fin n

section Play

variable {n : ℕ} {u v : Tile n} {b : Tile n → ℕ}

private theorem same_adj : (SameColorGraph b).Adj u v ↔ (Grid n).Adj u v ∧ b u = b v := by
  rw [SameColorGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ => h.elim id fun p => ⟨p.1.symm, p.2.symm⟩, fun h => ⟨h.1.ne, .inl h⟩⟩

variable [NeZero n]

private theorem region_iff : Region b v ↔ (SameColorGraph b).Reachable 0 v := by
  constructor
  · rintro ⟨t, h, h', ht⟩
    rwa [show t = 0 from Prod.ext (Fin.ext h) (Fin.ext h')] at ht
  · exact fun h => ⟨0, rfl, rfl, h⟩

private theorem in_start (b : Tile n → ℕ) : Region b 0 := region_iff.2 (.refl _)

private theorem region_color (hv : Region b v) : b v = b 0 := by
  rw [region_iff, SimpleGraph.reachable_iff_reflTransGen] at hv
  induction hv with
  | refl => rfl
  | tail _ he ih => exact (same_adj.mp he).2.symm.trans ih

private theorem grow (hu : Region b u) (h : (Grid n).Adj u v) (e : b v = b 0) :
    Region b v :=
  region_iff.mpr ((region_iff.mp hu).trans
    (same_adj.mpr ⟨h, (region_color hu).trans e.symm⟩).reachable)

private theorem retained (a : ℕ) (hv : Region b v) : Region (flood b a) v := by
  classical
  rw [region_iff, SimpleGraph.reachable_iff_reflTransGen] at hv
  induction hv with
  | refl => exact in_start _
  | @tail u v hu he ih =>
    have h : Region b v := region_iff.mpr ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr
      (hu.tail he))
    exact grow ih (same_adj.mp he).1 (by simp [flood, h, in_start])

/-- Move `j > 0` plays `f j`; time zero is the initial board. -/
private noncomputable def play (b : Tile n → ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  ((List.range t).map fun j => f (j + 1)).foldl flood b

omit [NeZero n] in
private theorem play_succ (b : Tile n → ℕ) (f : ℕ → ℕ) (t : ℕ) :
    play b f (t + 1) = flood (play b f t) (f (t + 1)) := by
  simp [play, List.range_succ]

variable {f : ℕ → ℕ} {s t : ℕ}

private theorem persists (h : s ≤ t) (hv : Region (play b f s) v) : Region (play b f t) v := by
  induction h with
  | refl => exact hv
  | step _ ih => rw [play_succ]; exact retained _ ih

omit [NeZero n] in
private theorem unchanged (h : ∀ j < t, ¬ Region (play b f j) v) : play b f t v = b v := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [play_succ, flood, ite_eq_right (h t (by omega))]
    exact ih fun j hj => h j (by omega)

/-- Local requirements on times and depths. Depth breaks ties within one monochromatic layer. -/
private structure Schedule (b : Tile n → ℕ) (k : ℕ) (time depth : Tile n → ℕ) : Prop where
  start : time 0 = 0
  bound : ∀ x, time x ≤ k
  agree : ∀ x y, time x = time y → b x = b y
  parent : ∀ x, x ≠ 0 → ∃ y, (Grid n).Adj x y ∧
    (time y < time x ∨ time y = time x ∧ depth y < depth x)

private theorem realize {c k : ℕ} {time depth : Tile n → ℕ} (h : Schedule b k time depth)
    (hb : ∀ x, b x < c) : ∃ moves : List ℕ, moves.length ≤ k ∧ (∀ a ∈ moves, a < c) ∧
      ∀ x y, moves.foldl flood b x = moves.foldl flood b y := by
  classical
  let pick (t : ℕ) : Tile n := if ht : ∃ x, time x = t then ht.choose else 0
  let f (t : ℕ) := b (pick t)
  have color (x : Tile n) : play b f (time x) 0 = b x := by
    cases ht : time x with
    | zero => exact h.agree _ _ (h.start.trans ht.symm)
    | succ t =>
      rw [play_succ, flood, ite_eq_left (in_start _)]
      have hex : ∃ y, time y = t + 1 := ⟨x, ht⟩
      exact h.agree _ _ (by simp only [pick, dite_eq_left hex, hex.choose_spec, ht])
  have join (x : Tile n) : Region (play b f (time x)) x := by
    induction x using WellFounded.induction
        (InvImage.wf (fun x => (time x, depth x))
          (inferInstance : WellFoundedRelation (ℕ × ℕ)).wf) with
    | h x ih =>
      by_cases hx : x = 0
      · subst x; exact in_start _
      obtain ⟨y, hadj, hlt⟩ := h.parent x hx
      have hy : Region (play b f (time x)) y := by
        rcases hlt with hlt | ⟨he, hd⟩
        · exact persists hlt.le (ih y (Prod.Lex.left _ _ hlt))
        · refine persists he.le (ih y ?_)
          change Prod.Lex (· < ·) (· < ·) (time y, depth y) (time x, depth x)
          rw [he]
          exact Prod.Lex.right _ hd
      by_cases he : ∃ j < time x, Region (play b f j) x
      · obtain ⟨j, hj, hr⟩ := he
        exact persists hj.le hr
      exact grow hy hadj.symm (by
        rw [color, unchanged (fun j hj hr => he ⟨j, hj, hr⟩)])
  refine ⟨(List.range k).map fun j => f (j + 1), by simp, ?_, fun x y => ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact hb _
  · exact (region_color (persists (h.bound x) (join x))).trans
      (region_color (persists (h.bound y) (join y))).symm

private theorem extract {k : ℕ} {moves : List ℕ} (hk : moves.length ≤ k)
    (h : ∀ x y, moves.foldl flood b x = moves.foldl flood b y) :
    ∃ time depth, Schedule b k time depth ∧ ∀ x, depth x < n * n := by
  classical
  let f (j : ℕ) := moves.getD (j - 1) 0
  have hm : (List.range moves.length).map (fun j => f (j + 1)) = moves := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp [f, List.getElem?_eq_getElem hi']
  have hfinal (x : Tile n) : Region (play b f moves.length) x := by
    rw [play, hm, region_iff]
    have hg : Grid n ≤ SameColorGraph (moves.foldl flood b) :=
      fun u v e => same_adj.mpr ⟨e, h u v⟩
    exact (((SimpleGraph.preconnected_pathGraph n).boxProd
      (SimpleGraph.preconnected_pathGraph n)) 0 x).mono hg
  have hex (x : Tile n) : ∃ t, Region (play b f t) x := ⟨_, hfinal x⟩
  let time (x : Tile n) := Nat.find (hex x)
  let G (t : ℕ) := SameColorGraph (play b f t)
  let depth (x : Tile n) := (G (time x)).dist x 0
  have hr (x : Tile n) : (G (time x)).Reachable x 0 :=
    (region_iff.mp (Nat.find_spec (hex x))).symm
  have hc (x : Tile n) : b x = play b f (time x) 0 := by
    exact (unchanged (b := b) (v := x) (f := f) (t := time x)
      (fun _ => Nat.find_min (hex x))).symm.trans (region_color (Nat.find_spec (hex x)))
  refine ⟨time, depth, ⟨Nat.eq_zero_of_le_zero (Nat.find_min' (hex 0) (in_start _)),
    fun x => (Nat.find_min' (hex x) (hfinal x)).trans hk, ?_, ?_⟩, ?_⟩
  · intro x y he
    rw [hc x, hc y, he]
  · intro x hx
    obtain ⟨p, hp⟩ := (hr x).exists_walk_length_eq_dist
    cases p with
    | nil => exact (hx rfl).elim
    | @cons _ y _ he q =>
      have hy : time y ≤ time x := Nat.find_min' (hex y) (region_iff.mpr q.reachable.symm)
      refine ⟨y, (same_adj.mp he).1, hy.lt_or_eq.imp_right fun e => ⟨e, ?_⟩⟩
      simp only [depth, e, ← hp, SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_of_le (SimpleGraph.dist_le q)
  · intro x
    obtain ⟨p, hp, hlen⟩ := (hr x).exists_path_of_dist
    simpa [hlen, depth] using hp.length_lt

end Play

/-! ### A table in row-major order -/

/-- Row, column, initial color, time and depth. -/
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ

private def row (a : Entry) := a.1
private def col (a : Entry) := a.2.1
private def ink (a : Entry) := a.2.2.1
private def stamp (a : Entry) := a.2.2.2.1
private def level (a : Entry) := a.2.2.2.2
private def index (n : ℕ) (a : Entry) := n * row a + col a
private def marker (n : ℕ) : Entry := (n, 0, 0, 0, 0)

/-- The marker precedes the top left tile and follows the bottom right tile. -/
private def follows (n : ℕ) (a b : Entry) : Bool :=
  if row a = n then decide (row b = 0) && decide (col b = 0)
  else (decide (row a = row b) && decide (col a + 1 = col b)) ||
    (decide (col a + 1 = n) && decide (row a + 1 = row b) && decide (col b = 0))

private theorem coords {n i j r s : ℕ} (hj : j < n) (hs : s < n)
    (he : n * i + j = n * r + s) : i = r ∧ j = s := by
  have h := congrArg (· % n) he
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hs] at h
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by omega), h⟩

private theorem follows_iff {n : ℕ} {a b : Entry} (ha : row a < n) (hj : col a < n)
    (hs : col b < n) : follows n a b = true ↔ index n b = index n a + 1 := by
  simp only [follows, ite_eq_right ha.ne, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, index]
  constructor
  · rintro (⟨hr, hc⟩ | ⟨⟨he, hr⟩, hc⟩)
    · rw [← hr, ← hc, Nat.add_assoc]
    · rw [← hr, hc, Nat.mul_succ]; omega
  · intro he
    rcases (Nat.succ_le_of_lt hj).lt_or_eq with h | h
    · exact Or.inl (coords h hs (by omega))
    · have e := coords (show 0 < n by omega) hs (i := row a + 1) (r := row b)
        (by rw [Nat.mul_succ]; omega)
      exact Or.inr ⟨⟨h, e.1⟩, e.2.symm⟩

/-- Checking neighbouring entries is enough to verify every address and the total length. -/
private theorem layout {n : ℕ} (hn : 0 < n) {R : List Entry}
    (hb : ∀ a ∈ R, row a < n ∧ col a < n) :
    List.Forall₂ (fun a b => follows n a b = true) (marker n :: R) (R ++ [marker n]) ↔
      R.length = n * n ∧ ∀ j (hj : j < R.length), index n R[j] = j := by
  let L := R ++ [marker n]
  have hlen : L.length = R.length + 1 := by simp [L]
  have hlast : L[R.length]'(by omega) = marker n := by simp [L]
  have hcol (j) (hj : j < L.length) : col L[j] < n := by
    by_cases h : j < R.length
    · rw [show L[j] = R[j] from List.getElem_append_left h]
      exact (hb _ (List.getElem_mem _)).2
    · obtain rfl : j = R.length := by omega
      rw [hlast]; exact hn
  have first : follows n (marker n) L[0] = true ↔ index n L[0] = 0 := by
    have hr : row (marker n) = n := rfl
    simp only [follows, ite_eq_left hr, Bool.and_eq_true, decide_eq_true_eq]
    simp [index, hn.ne']
  have step (j) (hj : j + 1 < L.length) : follows n L[j] L[j+1] = true ↔
      index n L[j+1] = index n L[j] + 1 := by
    have hr : j < R.length := by omega
    have ha : row L[j] < n := by
      rw [show L[j] = R[j] from List.getElem_append_left hr]
      exact (hb _ (List.getElem_mem _)).1
    exact follows_iff ha (hcol _ _) (hcol _ _)
  rw [← List.isChain_cons_append_singleton_iff_forall₂, List.cons_append]
  change (marker n :: L).IsChain _ ↔ _
  rw [List.isChain_iff_getElem]
  have he : (∀ j (hj : j < L.length), index n L[j] = j) ↔
      R.length = n * n ∧ ∀ j (hj : j < R.length), index n R[j] = j := by
    constructor
    · intro h
      have hend := h R.length (by omega)
      rw [hlast] at hend
      refine ⟨by simpa [index, marker, row, col] using hend.symm, fun j hj => ?_⟩
      rw [← show L[j]'(by omega) = R[j] from List.getElem_append_left hj]
      exact h j _
    · rintro ⟨hl, h⟩ j hj
      by_cases hr : j < R.length
      · rw [show L[j] = R[j] from List.getElem_append_left hr]; exact h j hr
      · obtain rfl : j = R.length := by omega
        rw [hlast]; simpa [index, marker, row, col] using hl.symm
  rw [← he]
  constructor
  · intro h j hj
    induction j with
    | zero => exact first.mp (h 0 (by simp; omega))
    | succ j ih => rw [(step j hj).mp (h (j+1) (by simp; omega)), ih (by omega)]
  · rintro h (_ | j) hj
    · exact first.mpr (h 0 _)
    · simp only [List.length_cons] at hj
      exact (step j (by omega)).mpr (by rw [h, h])

private def earlier (a b : Entry) : Bool :=
  ((decide (row a + 1 = row b) || decide (row b + 1 = row a)) && decide (col a = col b) ||
    (decide (col a + 1 = col b) || decide (col b + 1 = col a)) && decide (row a = row b)) &&
  (decide (stamp b < stamp a) || decide (stamp b = stamp a) && decide (level b < level a))

private def compatible (a b : Entry) : Bool :=
  !decide (stamp a = stamp b) || decide (ink a = ink b)

private def localCheck (n c k : ℕ) (R : List Entry) (a : Entry) : Bool :=
  decide (row a < n) && decide (col a < n) && decide (ink a < c) && !decide (k < stamp a) &&
  R.all (compatible a) &&
    (if row a = 0 ∧ col a = 0 then decide (stamp a = 0) else R.any (earlier a))

private def Checks (n c k : ℕ) (colors : List ℕ) (R : List Entry) : Prop :=
  0 < n ∧ R.map ink = colors ∧
  List.Forall₂ (fun a b => follows n a b = true) (marker n :: R) (R ++ [marker n]) ∧
  ∀ a ∈ R, localCheck n c k R a = true

section Table

variable {n c k : ℕ} {colors : List ℕ} {R : List Entry}

private def entry (b t d : Tile n → ℕ) (x : Tile n) : Entry :=
  (x.1, x.2, b x, t x, d x)

private def table (b t d : Tile n → ℕ) : List Entry :=
  List.ofFn fun j => entry b t d (finProdFinEquiv.symm j)

private theorem mem_table {b t d : Tile n → ℕ} {a : Entry} :
    a ∈ table b t d ↔ ∃ x, entry b t d x = a := by
  rw [table, List.mem_ofFn]
  exact ⟨fun ⟨_, he⟩ => ⟨_, he⟩, fun ⟨x, he⟩ => ⟨finProdFinEquiv x, by simpa using he⟩⟩

private theorem table_index (b t d : Tile n → ℕ) {j : ℕ} (hj : j < (table b t d).length) :
    index n (table b t d)[j] = j := by
  have he := congrArg Fin.val ((finProdFinEquiv (m := n) (n := n)).apply_symm_apply
    ⟨j, by simpa [table] using hj⟩)
  simp only [table, List.getElem_ofFn]
  simp only [index, row, col, entry, Nat.add_comm (n * _)]
  exact he

private theorem table_colors (t d : Tile n → ℕ) (hl : colors.length = n * n) :
    (table (board (n, colors, k)) t d).map ink = colors := by
  apply List.ext_getElem (by simp [table, hl])
  intro j hj hj'
  rw [List.getElem_map]
  have he := table_index (board (n, colors, k)) t d (j := j) (by simpa using hj)
  simp only [table, List.getElem_ofFn, ink, entry, board, index, row, col] at he ⊢
  rw [Nat.mul_comm, he, List.getD_eq_getElem _ _ hj']

private theorem recover (hl : R.length = n * n) (hi : ∀ j (hj : j < R.length), index n R[j] = j)
    (hb : ∀ a ∈ R, row a < n ∧ col a < n) (he : R.map ink = colors) (k : ℕ) :
    ∃ t d, R = table (board (n, colors, k)) t d := by
  subst colors
  let get (x : Tile n) := R[(finProdFinEquiv x).val]'(hl.symm ▸ (finProdFinEquiv x).isLt)
  refine ⟨stamp ∘ get, level ∘ get, ?_⟩
  apply List.ext_getElem (by simp [hl, table])
  intro j hj hj'
  let x : Tile n := finProdFinEquiv.symm ⟨j, hl ▸ hj⟩
  have hx : (finProdFinEquiv x).val = j := by simp only [x, Equiv.apply_symm_apply]
  have hget : get x = R[j] := by simp only [get, hx]
  have hi' : n * x.1.val + x.2.val = j := by rw [Nat.add_comm]; exact hx
  have hc := coords (hb _ (List.getElem_mem hj)).2 x.2.isLt ((hi j hj).trans hi'.symm)
  have he : board (n, R.map ink, k) x = ink R[j] := by
    simp only [board, Nat.mul_comm _ n, hi']
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  simp only [table, List.getElem_ofFn]
  change R[j] = (x.1.val, x.2.val, board (n, R.map ink, k) x, stamp (get x), level (get x))
  rw [he, hget, ← hc.1, ← hc.2]
  rfl

private theorem table_ok [NeZero n] {b t d : Tile n → ℕ} :
    (∀ a ∈ table b t d, localCheck n c k (table b t d) a = true) ↔
      (∀ x, b x < c) ∧ Schedule b k t d := by
  have compat (x) : (table b t d).all (compatible (entry b t d x)) = true ↔
      ∀ y, t x = t y → b x = b y := by
    simp only [List.all_eq_true, mem_table, forall_exists_index, forall_apply_eq_imp_iff,
      compatible, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      ← imp_iff_not_or]
    rfl
  have parent (x) : (table b t d).any (earlier (entry b t d x)) = true ↔
      ∃ y, (Grid n).Adj x y ∧ (t y < t x ∨ t y = t x ∧ d y < d x) := by
    have he : (table b t d).any (earlier (entry b t d x)) = true ↔
        ∃ y, earlier (entry b t d x) (entry b t d y) = true := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a, ha, hp⟩
        obtain ⟨y, rfl⟩ := mem_table.mp ha
        exact ⟨y, hp⟩
      · rintro ⟨y, hy⟩
        exact ⟨_, mem_table.mpr ⟨y, rfl⟩, hy⟩
    rw [he]
    simp only [earlier, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Grid,
      SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    rfl
  have start (x : Tile n) : (row (entry b t d x) = 0 ∧ col (entry b t d x) = 0) ↔ x = 0 := by
    rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]; rfl
  simp only [mem_table, forall_exists_index, forall_apply_eq_imp_iff, localCheck,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, compat, start, ite_eq_iff, parent]
  simp only [row, col, stamp, ink, entry, Fin.isLt, true_and]
  constructor
  · intro h
    refine ⟨fun x => (h x).1.1.1, ?_, fun x => (h x).1.1.2, fun x => (h x).1.2, ?_⟩
    · simpa using (h 0).2
    · intro x hx
      simpa [hx] using (h x).2
  · rintro ⟨hc, hs⟩ x
    refine ⟨⟨⟨hc x, hs.bound x⟩, hs.agree x⟩, ?_⟩
    by_cases hx : x = 0
    · simp [hx, hs.start]
    · simpa [hx] using hs.parent x hx

private theorem sound (h : Checks n c k colors R) :
    WellFormed c (n, colors, k) ∧ FloodItFeasible c (n, colors, k) := by
  obtain ⟨hn, he, hstep, hlocal⟩ := h
  let : NeZero n := ⟨hn.ne'⟩
  have hb : ∀ a ∈ R, row a < n ∧ col a < n := by
    intro a ha
    have := hlocal a ha
    simp only [localCheck, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1
  obtain ⟨hl, hi⟩ := (layout hn hb).mp hstep
  have hw : WellFormed c (n, colors, k) := by
    refine ⟨hn, by simp [← he, hl], ?_⟩
    intro a ha
    rw [← he] at ha
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp ha
    have := hlocal e he'
    simp only [localCheck, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.2
  obtain ⟨t, d, rfl⟩ := recover hl hi hb he k
  obtain ⟨hc, hs⟩ := table_ok.mp hlocal
  exact ⟨hw, realize hs hc⟩

private theorem complete (hw : WellFormed c (n, colors, k))
    (hf : FloodItFeasible c (n, colors, k)) :
    ∃ R, Checks n c k colors R ∧ R.length = colors.length ∧
      ∀ a ∈ R, row a < n ∧ col a < n ∧ ink a < c ∧ stamp a ≤ k ∧ level a < n * n := by
  obtain ⟨hn, hl, hc⟩ := hw
  obtain ⟨moves, hk, _, hwin⟩ := hf
  dsimp only at hn hl hc hk hwin
  let : NeZero n := ⟨hn.ne'⟩
  let b := board (n, colors, k)
  have hb (x : Tile n) : b x < c := by
    have hi : x.1.val * n + x.2.val < colors.length := by
      rw [hl, Nat.mul_comm, Nat.add_comm]; exact (finProdFinEquiv x).isLt
    apply hc
    simp only [b, board]
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  obtain ⟨t, d, hs, hd⟩ := extract hk hwin
  have hcoord : ∀ a ∈ table b t d, row a < n ∧ col a < n := by
    intro a ha
    obtain ⟨x, rfl⟩ := mem_table.mp ha
    exact ⟨x.1.isLt, x.2.isLt⟩
  refine ⟨table b t d, ⟨hn, table_colors t d hl, (layout hn hcoord).mpr
    ⟨by simp [table], fun _ hj => table_index b t d hj⟩, table_ok.mpr ⟨hb, hs⟩⟩,
    by simp [table, hl], ?_⟩
  intro a ha
  obtain ⟨x, rfl⟩ := mem_table.mp ha
  exact ⟨x.1.isLt, x.2.isLt, hb x, hs.bound x, hd x⟩

end Table

/-! ### Bit length of a certificate -/

open Cslib.Complexity.PolynomialEncoding

private theorem short {n c k : ℕ} {colors : List ℕ} {x : List Bool}
    (hx : bitDecode x = some ((n, colors, k) : FloodItInstance))
    (hw : WellFormed c (n, colors, k))
    (hf : FloodItFeasible c (n, colors, k)) :
    ∃ R, Checks n c k colors R ∧ (bitEncode R).length ≤ 27 * (x.length + c + 1) ^ 2 := by
  obtain ⟨R, h, hl, hb⟩ := complete hw hf
  have hlen := decoded_middle_list_length_le hx
  have hk : k.size ≤ x.length + 1 := by
    have hd := (decode_pair_fields (decode_pair_fields hx).2).2
    rw [← Option.some.inj hd, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le x)) _)
  let B := x.length + c + 1
  have hn : n ≤ x.length := by
    have hn : 0 < n := hw.1
    have he : colors.length = n * n := hw.2.1
    nlinarith
  have he : colors.length = n * n := hw.2.1
  have hB : 0 < B := Nat.succ_pos _
  have size (a : ℕ) (ha : a < B) : a.size ≤ B := Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
  refine ⟨R, h, (MaximumLeafSpanningTree.length_encode_list_le R (B := 9 * B + 4) ?_).trans ?_⟩
  · intro a ha
    obtain ⟨hr, hs, hi, ht, hd⟩ := hb a ha
    have br := size (row a) (by unfold B; omega)
    have bs := size (col a) (by unfold B; omega)
    have bi := size (ink a) (by unfold B; omega)
    have bt : (stamp a).size ≤ B := (Nat.size_le_size ht).trans (by unfold B; omega)
    have bd := size (level a) (by unfold B; omega)
    change (delimit (bitEncode (row a)) ++ (delimit (bitEncode (col a)) ++
      (delimit (bitEncode (ink a)) ++ (delimit (bitEncode (stamp a)) ++
        bitEncode (level a))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  · change R.length * _ ≤ 27 * B ^ 2
    have : R.length ≤ B := by unfold B; omega
    nlinarith

/-! ### Reading the table on raw strings -/

private abbrev Bits := List Bool

private def readEntry (p : Bits) : Entry :=
  (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (firstFrame (afterFrame (afterFrame p))),
    decodeNat (firstFrame (afterFrame (afterFrame (afterFrame p)))),
    decodeNat (afterFrame (afterFrame (afterFrame (afterFrame p)))))

private def rawMarker (N : Bits) : Bits := delimit N ++ [false, false, false]

private def readStep (N a b : Bits) := follows (decodeNat N) (readEntry a) (readEntry b)
private def readColor (_ctx a b : Bits) := decide (ink (readEntry a) = decodeNat b)
private def readEarlier (a b : Bits) := earlier (readEntry a) (readEntry b)
private def readCompat (a b : Bits) := compatible (readEntry a) (readEntry b)

/-- The context is the side length and move bound, each framed, followed by the table. -/
private def readLocal (c : ℕ) (ctx p : Bits) :=
  let a := readEntry p
  let R := afterFrame (afterFrame ctx)
  decide (row a < decodeNat (firstFrame ctx)) && decide (col a < decodeNat (firstFrame ctx)) &&
    decide (ink a < c) && !decide (decodeNat (firstFrame (afterFrame ctx)) < stamp a) &&
    allF readCompat p R &&
    (if row a = 0 ∧ col a = 0 then decide (stamp a = 0) else anyF readEarlier p R)

private def readFields (c : ℕ) (N C K R : Bits) :=
  decide (0 < decodeNat N) && all2 readColor [] R C &&
    all2 readStep N (delimit (rawMarker N) ++ R) (R ++ delimit (rawMarker N)) &&
    allF (readLocal c) (delimit N ++ (delimit K ++ R)) R

private def verify (c : ℕ) (q : Bits × Bits) :=
  (bitDecode (α := FloodItInstance) q.1).isSome && (bitDecode (α := List Entry) q.2).isSome &&
    readFields c (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

private theorem readEntry_eq {p : Bits} {a : Entry} (ha : bitDecode p = some a) :
    readEntry p = a := by
  obtain ⟨r, s, i, t, d⟩ := a
  obtain ⟨hr, h⟩ := decode_pair_fields ha
  obtain ⟨hs, h⟩ := decode_pair_fields h
  obtain ⟨hi, h⟩ := decode_pair_fields h
  obtain ⟨ht, hd⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hr) (Prod.ext (Option.some.inj hs)
    (Prod.ext (Option.some.inj hi) (Prod.ext (Option.some.inj ht) (Option.some.inj hd))))

private theorem add_marker {w : Bits} {R : List Entry} (hw : bitDecode w = some R) (N : Bits) :
    bitDecode (delimit (rawMarker N) ++ w) = some (marker (decodeNat N) :: R) ∧
    bitDecode (w ++ delimit (rawMarker N)) = some (R ++ [marker (decodeNat N)]) := by
  have hm : bitDecode (rawMarker N) = some (marker (decodeNat N)) := by
    rw [rawMarker, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit]
    rfl
  constructor
  · rw [decode_list_delimit, hm, hw]; rfl
  · obtain ⟨bs, hb, hf⟩ := Option.bind_eq_some_iff.mp hw
    have he : w ++ delimit (rawMarker N) = ((bs ++ [rawMarker N]).map delimit).flatten := by
      rw [blocks_decode_sound hb]; simp
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
      (List.mapM_eq_some_iff_forall₂.mp hf) (List.Forall₂.cons hm .nil))

private theorem readLocal_eq (c : ℕ) (N K : Bits) {w p : Bits} {R : List Entry} {a : Entry}
    (hw : bitDecode w = some R) (ha : bitDecode p = some a) :
    readLocal c (delimit N ++ (delimit K ++ w)) p =
      localCheck (decodeNat N) c (decodeNat K) R a := by
  simp only [readLocal, localCheck, readEntry_eq ha, firstFrame_delimit, afterFrame_delimit]
  have hc : allF readCompat p w = R.all (compatible a) := by
    refine allF_decode hw fun q b hb => ?_
    rw [readCompat, readEntry_eq ha, readEntry_eq hb]
  have he : anyF readEarlier p w = R.any (earlier a) := by
    refine anyF_decode hw fun q b hb => ?_
    rw [readEarlier, readEntry_eq ha, readEntry_eq hb]
  rw [hc, he]

private theorem paired {α β : Type} (l : List α) (r : List β) (P : α → β → Bool) :
    (decide (l.length = r.length) && (l.zip r).all fun p => P p.1 p.2) = true ↔
      List.Forall₂ (fun a b => P a b = true) l r := by
  simp only [List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Prod.forall]

private theorem verify_iff (c : ℕ) {n k : ℕ} {colors : List ℕ} {R : List Entry} {x w : Bits}
    (hx : bitDecode x = some ((n, colors, k) : FloodItInstance)) (hw : bitDecode w = some R) :
    verify c (x, w) = true ↔ Checks n c k colors R := by
  obtain ⟨hN, h⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields h
  obtain ⟨hL, hR⟩ := add_marker hw (firstFrame x)
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, readFields]
  rw [all2_decode (Q := fun a b => decide (ink a = b)) hw hC (fun p q a b ha hb => by
        rw [readColor, readEntry_eq ha, Option.some.inj hb]),
    all2_decode (Q := follows (decodeNat (firstFrame x))) hL hR (fun p q a b ha hb => by
        rw [readStep, readEntry_eq ha, readEntry_eq hb]),
    allF_decode hw (fun p a ha => readLocal_eq c _ _ hw ha)]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    paired R colors (fun a b => decide (ink a = b)), paired _ _ (follows _)]
  simp only [List.all_eq_true, Option.some.inj hN, Option.some.inj hK,
    decide_eq_true_eq, Checks, and_assoc]
  rw [← List.forall₂_map_left_iff (R := (· = ·)) (f := ink), List.forall₂_eq_eq_eq]

/-! ### Polynomial time on the actual encoding -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ResourceConstrainedScheduling (polyAddEq)

private theorem polyStep : IsPolyTime fun s => readStep (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have hN := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have ra := ha.comp polyFirstFrame
  have rb := hb.comp polyFirstFrame
  have ca := (ha.comp polyAfterFrame).comp polyFirstFrame
  have cb := (hb.comp polyAfterFrame).comp polyFirstFrame
  have hz := polyConst []
  have ho := polyConst [true]
  have h := polyIteB (polyNatEq ra hN) (combine Bool.and (polyNatEq rb hz) (polyNatEq cb hz))
    (combine Bool.or (combine Bool.and (polyNatEq ra rb) (polyAddEq ca ho cb))
      (combine Bool.and (combine Bool.and (polyAddEq ca ho hN) (polyAddEq ra ho rb))
        (polyNatEq cb hz)))
  simp only [decide_eq_true_eq] at h
  exact h

private theorem polyEarlier : IsPolyTime fun s => readEarlier (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ra := hF.comp hF
  have rb := hA.comp hF
  have ca := (hF.comp hA).comp hF
  have cb := (hA.comp hA).comp hF
  have a := ((hF.comp hA).comp hA).comp hA
  have b := ((hA.comp hA).comp hA).comp hA
  have ta := a.comp hF
  have tb := b.comp hF
  have ho := polyConst [true]
  exact combine Bool.and (combine Bool.or
    (combine Bool.and (combine Bool.or (polyAddEq ra ho rb) (polyAddEq rb ho ra))
      (polyNatEq ca cb))
    (combine Bool.and (combine Bool.or (polyAddEq ca ho cb) (polyAddEq cb ho ca))
      (polyNatEq ra rb)))
    (combine Bool.or (polyNatLt tb ta)
      (combine Bool.and (polyNatEq tb ta) (polyNatLt (b.comp hA) (a.comp hA))))

private theorem polyLocal (c : ℕ) :
    IsPolyTime fun s => readLocal c (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hF.comp hF
  have hK := (hF.comp hA).comp hF
  have hR := (hF.comp hA).comp hA
  have hr := hA.comp hF
  have hs := (hA.comp hA).comp hF
  have ha := (hA.comp hA).comp hA
  have hi := ha.comp hF
  have ht := (ha.comp hA).comp hF
  have hc := polyNatLt hi (polyConst (bitEncode c))
  have he : decodeNat (bitEncode c) = c := Option.some.inj (bitDecode_bitEncode c)
  rw [he] at hc
  have hz := polyConst []
  have hcompat : IsPolyTime fun s => readCompat (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((hR.comp hA).comp hF) ht)) (polyNatEq (hR.comp hF) hi)
  have h := polyIteB (combine Bool.and (polyNatEq hr hz) (polyNatEq hs hz))
    (polyNatEq ht hz) (polyAnyF polyEarlier hA hR)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt hr hN) (polyNatLt hs hN)) hc)
      (polyNotB (polyNatLt hK ht))) (polyAllF hcompat hA hR)) h

private theorem polyFields (c : ℕ) {N C K R : Bits → Bits} (hn : IsPolyTime N)
    (hc : IsPolyTime C) (hk : IsPolyTime K) (hr : IsPolyTime R) :
    IsPolyTime fun s => readFields c (N s) (C s) (K s) (R s) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have hcolor : IsPolyTime fun s => readColor (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (((ha.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame) hb
  have hm := polyPack hn (polyConst [false, false, false])
  have hl := polyAll2 polyStep hn (polyPack hm hr)
    (StreamScan.polyAppend hr (hm.comp StreamScan.polyDelimit))
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) hn) (polyAll2 hcolor (polyConst []) hr hc)) hl)
    (polyAllF (polyLocal c) (polyPack hn (polyPack hk hr)) hr)

private theorem polyVerify (c : ℕ) : IsPolyTime (verify c) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ht := hx.comp polyAfterFrame
  have hfields := polyFields c (hx.comp polyFirstFrame) (ht.comp polyFirstFrame)
    (ht.comp polyAfterFrame) hw
  have hn := polyDecodable_nat
  have hi : PolyDecodable FloodItInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hn) hn)
  have hr : PolyDecodable (List Entry) := polyDecodable_list (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hr _ hw)) hfields) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

-- Membership itself does not need the lower bound on the palette size in the stated result.
/-- **FLOOD-IT belongs to NP for every fixed number of colors `c ≥ 3`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem floodIt_mem_NP (c : ℕ) (_hc : 3 ≤ c) :
    floodItDec c ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 27 * (Polynomial.X + Polynomial.C c + 1) ^ 2, verify c, polyVerify c,
    fun x => ?_⟩
  cases hx : bitDecode (α := FloodItInstance) x with
  | none => simp [floodItDec, hx, verify]
  | some i =>
    obtain ⟨n, colors, k⟩ := i
    simp only [floodItDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, h, hb⟩ := short hx hw hf
      exact ⟨bitEncode R, by simpa using hb, (verify_iff c hx (bitDecode_bitEncode R)).mpr h⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List Entry) w with
      | none => simp [verify, hw] at hv
      | some R => exact sound ((verify_iff c hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.FloodIt

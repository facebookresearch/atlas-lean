/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FloodItDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.Enum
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

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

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

-- The position just past the last entry must be the sentinel (n, 0).
private def check (c : ℕ) (z : FloodItInstance × List Entry) : Bool :=
  let n := z.1.1
  let R := z.2
  decide (0 < n) && decide (R.map ink = z.1.2.1) &&
    decide (R.length / n = n ∧ R.length % n = 0) &&
    R.zipIdx.all (fun p => decide (row p.1 = p.2 / n ∧ col p.1 = p.2 % n)) &&
    R.all (localCheck n c z.1.2.2 R)

attribute [local fun_prop] BinaryNatGcd.mod2

private theorem polyCheck (c : ℕ) : PolyRaw (check c) := by
  delta check localCheck earlier compatible row col ink stamp level
  fun_prop

section Table

variable {n c k : ℕ} {colors : List ℕ} {R : List Entry}

private theorem check_iff : check c ((n, colors, k), R) = true ↔
    0 < n ∧ R.map ink = colors ∧ R.length = n * n ∧
    (∀ j (hj : j < R.length), row R[j] = j / n ∧ col R[j] = j % n) ∧
    ∀ a ∈ R, localCheck n c k R a = true := by
  by_cases hn : 0 < n
  · have hend : R.length / n = n ∧ R.length % n = 0 ↔ R.length = n * n := by
      rw [Nat.div_mod_unique hn, Nat.zero_add, and_iff_left hn, eq_comm]
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.forall_mem_zipIdx', hend, and_assoc]
  · simp [check, hn]

private def entry (b t d : Tile n → ℕ) (x : Tile n) : Entry :=
  (x.1, x.2, b x, t x, d x)

private def table (b t d : Tile n → ℕ) : List Entry :=
  List.ofFn fun j => entry b t d (finProdFinEquiv.symm j)

private theorem mem_table {b t d : Tile n → ℕ} {a : Entry} :
    a ∈ table b t d ↔ ∃ x, entry b t d x = a := by
  rw [table, List.mem_ofFn]
  exact ⟨fun ⟨_, he⟩ => ⟨_, he⟩, fun ⟨x, he⟩ => ⟨finProdFinEquiv x, by simpa using he⟩⟩

private theorem table_colors (t d : Tile n → ℕ) (hl : colors.length = n * n) :
    (table (board (n, colors, k)) t d).map ink = colors := by
  apply List.ext_getElem (by simp [table, hl])
  intro j hj hj'
  simp only [List.getElem_map, table, List.getElem_ofFn]
  change colors.getD (j / n * n + j % n) 0 = colors[j]
  rw [Nat.div_add_mod', List.getD_eq_getElem _ _ hj']

private theorem recover (hl : R.length = n * n)
    (hi : ∀ j (hj : j < R.length), row R[j] = j / n ∧ col R[j] = j % n)
    (he : R.map ink = colors) (k : ℕ) : ∃ t d, R = table (board (n, colors, k)) t d := by
  subst colors
  let get (x : Tile n) := R[(finProdFinEquiv x).val]'(hl.symm ▸ (finProdFinEquiv x).isLt)
  refine ⟨stamp ∘ get, level ∘ get, ?_⟩
  apply List.ext_getElem (by simp [hl, table])
  intro j hj hj'
  let x : Tile n := finProdFinEquiv.symm ⟨j, hl ▸ hj⟩
  have hget : get x = R[j] := by simp only [get, x, Equiv.apply_symm_apply]
  have he : board (n, R.map ink, k) x = ink R[j] := by
    change (R.map ink).getD (j / n * n + j % n) 0 = _
    rw [Nat.div_add_mod', List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  simp only [table, List.getElem_ofFn]
  change R[j] = (j / n, j % n, board (n, R.map ink, k) x, stamp (get x), level (get x))
  rw [he, hget, ← (hi j hj).1, ← (hi j hj).2]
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

private theorem sound (h : check c ((n, colors, k), R) = true) :
    WellFormed c (n, colors, k) ∧ FloodItFeasible c (n, colors, k) := by
  obtain ⟨hn, he, hl, hi, hlocal⟩ := check_iff.mp h
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t, d, rfl⟩ := recover hl hi he k
  obtain ⟨hc, hs⟩ := table_ok.mp hlocal
  refine ⟨⟨hn, by simp [← he, hl], ?_⟩, realize hs hc⟩
  intro a ha
  rw [← he] at ha
  obtain ⟨e, he', rfl⟩ := List.mem_map.mp ha
  obtain ⟨x, rfl⟩ := mem_table.mp he'
  exact hc x

private theorem complete (hw : WellFormed c (n, colors, k))
    (hf : FloodItFeasible c (n, colors, k)) :
    ∃ R, check c ((n, colors, k), R) = true ∧
      (bitEncode R).length ≤ (bitEncode (n, colors, k)).length *
        (4 * (bitEncode (n, colors, k)).length + 1) := by
  obtain ⟨hn, hl, hc⟩ := hw
  obtain ⟨moves, hk, _, hwin⟩ := hf
  dsimp only at hn hl hc hk hwin
  let : NeZero n := ⟨hn.ne'⟩
  let b : Tile n → ℕ := board (n, colors, k)
  have hb (x : Tile n) : b x ∈ colors := by
    have hi : x.1.val * n + x.2.val < colors.length := by
      rw [hl, Nat.mul_comm, Nat.add_comm]; exact (finProdFinEquiv x).isLt
    simp only [b, board]
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  obtain ⟨t, d, hs, hd⟩ := extract (n := n) (b := b) hk hwin
  refine ⟨table b t d, check_iff.mpr ⟨hn, table_colors t d hl, by simp [table], ?_,
    table_ok.mpr ⟨fun x => hc _ (hb x), hs⟩⟩, ?_⟩
  · intro j hj
    simp only [table, List.getElem_ofFn]
    exact ⟨rfl, rfl⟩
  · have hlen := length_le_length_bitEncode colors
    have hsize : ∀ a ∈ table b t d,
        (bitEncode a).length ≤ 2 * (bitEncode (n, colors, k)).length := by
      intro a ha
      obtain ⟨x, rfl⟩ := mem_table.mp ha
      have hrow := Nat.size_le_size x.1.isLt.le
      have hcol := Nat.size_le_size x.2.isLt.le
      have hink := length_bitEncode_le_of_mem (hb x)
      have htime := Nat.size_le_size (hs.bound x)
      have hdepth := (size_le_self (d x)).trans (hd x).le
      simp only [entry, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hink ⊢
      omega
    refine (length_bitEncode_list_le hsize).trans (Nat.mul_le_mul ?_ (by omega))
    simp only [table, List.length_ofFn, length_bitEncode_prod]
    omega

end Table

/-- **FLOOD-IT belongs to NP for every fixed number of colors `c : ℕ`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem floodIt_mem_NP (c : ℕ) :
    floodItDec c ∈ Cslib.Complexity.NP := by
  have a := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed c i ∧ FloodItFeasible c i)
    (polyCanonical_prod a (polyCanonical_prod (polyCanonical_list a) a))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list d) d))
    (polyCanonical_list (polyCanonical_prod a (polyCanonical_prod a
      (polyCanonical_prod a (polyCanonical_prod a a)))))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d
      (polyDecodable_prod d (polyDecodable_prod d d)))))
    ?_ (polyCheck c) (fun _ _ => sound) (Polynomial.X * (Polynomial.C 4 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := FloodItInstance) x <;> simp [floodItDec, hx]
  · rintro ⟨n, colors, k⟩ ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.FloodIt

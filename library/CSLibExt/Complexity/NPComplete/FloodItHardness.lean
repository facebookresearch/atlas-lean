/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FloodItDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceHardness
import Mathlib.Data.List.Chain

/-!
# SAT reduces to FLOOD-IT

A vertex cover specifies a common supersequence of words in three colors. Each word
occupies a half-diamond on the top edge of a square. The layers reached by flooding
are exactly the prefixes of the words that occur as subsequences of the moves.

Source: R. Clifford, M. Jalsenius, A. Montanaro, and B. Sach,
"The complexity of flood filling games", Theory of Computing Systems 50(1) (2012), 72-92,
doi:10.1007/s00224-011-9339-2 (arXiv:1001.4420, Theorem 1) (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.FloodIt

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal
open SimpleGraph List

/-! ### Flooding a board of nested layers -/

private abbrev Cell (n : ℕ) := Fin n × Fin n

section Layers

variable {n : ℕ} [NeZero n]

-- Each tile stores the colors from its own layer out to the background, in reverse
-- order of play. Going to a neighbor can add or remove at most one layer.
private structure Layers (p : Cell n → List ℕ) : Prop where
  start : p 0 = []
  distinct : ∀ x, (p x ++ [2]).IsChain (· ≠ ·)
  step : ∀ {x y}, (Grid n).Adj x y → p y = (p x).tail ∨ (p y).tail = p x ∨ p y = p x
  route : ∀ (Q : Cell n → Prop), Q 0 →
    (∀ x y, (Grid n).Adj x y → (p x).Sublist (p y) → Q x → Q y) → ∀ x, Q x

private theorem border {l m : List ℕ} (hc : (l ++ [2]).IsChain (· ≠ ·))
    (ht : l.tail.Sublist m) (he : l.headD 2 = m.headD 2) : l.Sublist m := by
  cases l with
  | nil => simp
  | cons b l =>
    cases m with
    | nil =>
      have h : l = [] := by simpa using ht
      subst l
      exact ((isChain_cons_cons.mp hc).1 he).elim
    | cons a m =>
      change b = a at he
      subst b
      rcases sublist_cons_iff.mp ht with h | ⟨r, h, -⟩
      · exact .cons_cons a h
      · change l = a :: r at h
        simp [h] at hc

private theorem reached {p : Cell n → List ℕ} (hp : Layers p) {m : List ℕ}
    {b : Cell n → ℕ} (inside : ∀ x, (p x).Sublist m → b x = m.headD 2)
    (outside : ∀ x, ¬ (p x).Sublist m → b x = (p x).headD 2) (v : Cell n) :
    Region b v ↔ (p v).Sublist m := by
  have adj {x y} : (SameColorGraph b).Adj x y ↔ (Grid n).Adj x y ∧ b x = b y := by
    rw [SameColorGraph, fromRel_adj]
    exact ⟨fun ⟨_, h⟩ => h.elim id fun e => ⟨e.1.symm, e.2.symm⟩, fun h => ⟨h.1.ne, .inl h⟩⟩
  constructor
  · rintro ⟨t, h, h', ht⟩
    rw [show t = 0 from Prod.ext (Fin.ext h) (Fin.ext h'), reachable_iff_reflTransGen] at ht
    induction ht with
    | refl => simp [hp.start]
    | @tail x y _ edge ih =>
      obtain ⟨hxy, e⟩ := adj.mp edge
      rcases hp.step hxy with h | h | h
      · rw [h]; exact (tail_sublist _).trans ih
      · by_contra bad
        exact bad (border (hp.distinct y) (h ▸ ih)
          ((outside y bad).symm.trans (e.symm.trans (inside x ih))))
      · rwa [h]
  · refine hp.route (fun x => (p x).Sublist m → Region b x)
      (fun _ => ⟨0, rfl, rfl, .refl _⟩) ?_ v
    intro x y e h ih hy
    have hx := h.trans hy
    obtain ⟨t, h₁, h₂, r⟩ := ih hx
    exact ⟨t, h₁, h₂, r.trans (adj.mpr ⟨e, (inside x hx).trans (inside y hy).symm⟩).reachable⟩

private theorem play_layers {p : Cell n → List ℕ} (hp : Layers p) (moves : List ℕ) :
    let b := moves.foldl flood (fun x => (p x).headD 2)
    (∀ x, Region b x ↔ (p x).Sublist moves.reverse) ∧
      (∀ x, (p x).Sublist moves.reverse → b x = moves.reverse.headD 2) ∧
      ∀ x, ¬ (p x).Sublist moves.reverse → b x = (p x).headD 2 := by
  classical
  induction moves using reverseRecOn with
  | nil =>
    have h : ∀ x, (p x).Sublist [] → (p x).headD 2 = ([] : List ℕ).headD 2 := by
      intro x hx
      simp [show p x = [] by simpa using hx]
    exact ⟨reached hp h (fun _ _ => rfl), h, fun _ _ => rfl⟩
  | append_singleton m a ih =>
    simp only [foldl_append, foldl_cons, foldl_nil, reverse_append, reverse_singleton,
      singleton_append, headD_cons]
    have eq (x : Cell n) := ih.1 x
    let b := m.foldl flood (fun x => (p x).headD 2)
    have hin : ∀ x, (p x).Sublist (a :: m.reverse) → flood b a x = a := by
      intro x hx
      unfold flood
      split
      · rfl
      · next h =>
        have hn := mt (eq x).mpr h
        obtain ⟨r, hr, -⟩ := (sublist_cons_iff.mp hx).resolve_left hn
        exact (ih.2.2 x hn).trans (by rw [hr, headD_cons])
    have hout : ∀ x, ¬ (p x).Sublist (a :: m.reverse) → flood b a x = (p x).headD 2 := by
      intro x hx
      have hn : ¬ (p x).Sublist m.reverse := fun h => hx (.cons _ h)
      rw [flood, ite_eq_right (mt (eq x).mp hn)]
      exact ih.2.2 x hn
    exact ⟨reached hp (m := a :: m.reverse) hin hout, hin, hout⟩

end Layers

/-! ### Half-diamonds along the top edge -/

private def width (b : ℕ) := 2 * b + 1

private def offset (b j : ℕ) := (j - b) + (b - j)

private def layersAt (ws : List (List ℕ)) (b r j : ℕ) :=
  (ws.getD (j / width b) []).reverse.drop (r + offset b (j % width b))

private def Valid (b : ℕ) (w : List ℕ) : Prop :=
  w.length ≤ b ∧ (2 :: w).IsChain (· ≠ ·) ∧ ∀ a ∈ w, a < 3

section Square

variable {ws : List (List ℕ)} {b : ℕ} (hw : ∀ w ∈ ws, Valid b w)

include hw

private theorem strip_valid (i : ℕ) : Valid b (ws.getD i []) := by
  by_cases hi : i < ws.length
  · rw [getD_eq_getElem _ _ hi]
    exact hw _ (getElem_mem _)
  · rw [getD_eq_default _ _ (by omega)]
    simp [Valid]

private theorem outside_diamond (r j : ℕ) (h : b ≤ r + offset b (j % width b)) :
    layersAt ws b r j = [] := by
  apply drop_eq_nil_of_le
  rw [length_reverse]
  exact (strip_valid hw _).1.trans h

private theorem along_row (r j : ℕ) :
    layersAt ws b r (j + 1) = (layersAt ws b r j).tail ∨
    (layersAt ws b r (j + 1)).tail = layersAt ws b r j ∨
    layersAt ws b r (j + 1) = layersAt ws b r j := by
  have pos : 0 < width b := by unfold width; omega
  have h := Nat.mod_lt j pos
  by_cases endStrip : j % width b + 1 = width b
  · have hm : (j + 1) % width b = 0 := by
      rw [← Nat.div_add_mod j (width b), Nat.add_assoc, endStrip, Nat.mul_add_mod, Nat.mod_self]
    right; right
    rw [outside_diamond hw _ _ (by rw [hm]; simp [offset]),
      outside_diamond hw _ _ (by unfold offset; unfold width at *; omega)]
  · have lt : j % width b + 1 < width b := by omega
    have hd : (j + 1) / width b = j / width b := by
      conv_lhs => rw [← Nat.div_add_mod j (width b), Nat.add_assoc,
        Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.add_zero]
    have hm : (j + 1) % width b = j % width b + 1 := by
      conv_lhs => rw [← Nat.div_add_mod j (width b), Nat.add_assoc,
        Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
    simp only [layersAt, hd, hm, tail_drop]
    by_cases hmid : j % width b < b
    · right; left; congr 1; unfold offset; omega
    · left; congr 1; unfold offset; omega

private theorem diamond_layers {n : ℕ} [NeZero n] (hb : b < n) :
    Layers (fun x : Cell n => layersAt ws b x.1 x.2) := by
  have col (r : ℕ) : layersAt ws b r 0 = [] :=
    outside_diamond hw _ _ (by simp [offset])
  have down (r j : ℕ) : layersAt ws b (r + 1) j = (layersAt ws b r j).tail := by
    rw [layersAt, layersAt, tail_drop, Nat.add_right_comm r 1]
  refine ⟨col 0, ?_, ?_, ?_⟩
  · intro x
    let w := ws.getD (x.2.val / width b) []
    have hc : (w.reverse ++ [2]).IsChain (· ≠ ·) := by
      rw [← reverse_cons, isChain_reverse]
      exact (strip_valid hw _).2.1.imp fun _ _ e => Ne.symm e
    let d := x.1.val + offset b (x.2.val % width b)
    change (w.reverse.drop d ++ [2]).IsChain _
    by_cases h : d ≤ w.reverse.length
    · rw [← drop_append_of_le_length h]; exact hc.drop _
    · rw [drop_eq_nil_of_le (by omega)]; simp
  · intro x y h
    rw [boxProd_adj, pathGraph_adj, pathGraph_adj] at h
    rcases h with ⟨hr, hj⟩ | ⟨hj, hr⟩
    · rw [hj]
      rcases hr with h | h
      · rw [← h]; exact .inl (down ..)
      · rw [← h]; exact .inr (.inl (down ..).symm)
    · rw [hr]
      rcases hj with h | h
      · rw [← h]; exact along_row hw _ _
      · rw [← h]
        exact (along_row hw y.1 y.2).elim (fun e => .inr (.inl e.symm))
          (fun e => e.elim (fun e => .inl e.symm) (fun e => .inr (.inr e.symm)))
  · intro Q start step x
    let last : Fin n := ⟨n - 1, by omega⟩
    have bottom (j : ℕ) : layersAt ws b last j = [] :=
      outside_diamond hw _ _ (by dsimp [last]; omega)
    have left (r : ℕ) (h : r < n) : Q (⟨r, h⟩, 0) := by
      induction r with
      | zero => exact start
      | succ r ih =>
        apply step _ _ _ _ (ih (by omega))
        · exact boxProd_adj.mpr (.inl ⟨pathGraph_adj.mpr (.inl rfl), rfl⟩)
        · simp [col]
    have across (j : ℕ) (h : j < n) : Q (last, ⟨j, h⟩) := by
      induction j with
      | zero => exact left _ _
      | succ j ih =>
        apply step _ _ _ _ (ih (by omega))
        · exact boxProd_adj.mpr (.inr ⟨pathGraph_adj.mpr (.inl rfl), rfl⟩)
        · simp [bottom]
    have up (d : ℕ) (r : Fin n) (hd : r.val + d = last.val) : Q (r, x.2) := by
      induction d generalizing r with
      | zero => rw [show r = last from Fin.ext hd]; exact across _ _
      | succ d ih =>
        have h : r.val + 1 < n := by omega
        apply step _ _ _ _ (ih ⟨r.val + 1, h⟩ (by dsimp; omega))
        · exact boxProd_adj.mpr (.inl ⟨pathGraph_adj.mpr (.inr rfl), rfl⟩)
        · dsimp only
          rw [down]; exact tail_sublist _
    exact up (last.val - x.1.val) x.1 (by dsimp [last]; omega)

end Square

private def square (ws : List (List ℕ)) (b k : ℕ) : FloodItInstance :=
  let n := width b * ws.length
  (n, (range (n * n)).map (fun i => (layersAt ws b (i / n) (i % n)).headD 2), k)

private theorem square_colors {ws : List (List ℕ)} {b k : ℕ} (x : Cell (width b * ws.length)) :
    board (square ws b k) x = (layersAt ws b x.1 x.2).headD 2 := by
  let n := width b * ws.length
  have hn : 0 < n := Nat.zero_lt_of_lt x.1.isLt
  have hi : x.1.val * n + x.2.val < n * n := by
    have h := Nat.mul_le_mul_right n x.1.isLt
    rw [Nat.succ_mul] at h
    change x.1.val * n + n ≤ n * n at h
    omega
  change ((range (n * n)).map (fun i => (layersAt ws b (i / n) (i % n)).headD 2)).getD
    (x.1.val * n + x.2.val) 0 = _
  simp only [getD_eq_getElem?_getD, getElem?_map, getElem?_range hi,
    Option.map_some, Option.getD_some]
  rw [Nat.mul_comm x.1.val, Nat.mul_add_div hn, Nat.div_eq_of_lt x.2.isLt,
    Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt, Nat.add_zero]

private theorem square_correct {ws : List (List ℕ)} {c b k : ℕ} (hc : 3 ≤ c)
    (hne : 0 < ws.length) (hw : ∀ w ∈ ws, Valid b w) :
    (WellFormed c (square ws b k) ∧ FloodItFeasible c (square ws b k)) ↔
      ∃ m : List ℕ, m.length ≤ k ∧ (∀ a ∈ m, a < c) ∧ ∀ w ∈ ws, w.Sublist m := by
  let n := width b * ws.length
  have hb : b < n := lt_of_lt_of_le (by unfold width; omega : b < width b)
    (Nat.le_mul_of_pos_right _ hne)
  have : NeZero n := ⟨by omega⟩
  let p (x : Cell n) := layersAt ws b x.1 x.2
  have hp : Layers p := diamond_layers hw hb
  have form : WellFormed c (square ws b k) := by
    refine ⟨by change 0 < n; omega, by simp [square], ?_⟩
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_map.mp ha
    generalize hl : layersAt ws b (i / n) (i % n) = l
    cases l with
    | nil => exact lt_of_lt_of_le (by decide : 2 < 3) hc
    | cons a t =>
      have h : a ∈ layersAt ws b (i / n) (i % n) := by rw [hl]; simp
      exact lt_of_lt_of_le ((strip_valid hw _).2.2 a (mem_reverse.mp (mem_of_mem_drop h))) hc
  rw [and_iff_right form, FloodItFeasible, funext (square_colors (ws := ws) (b := b) (k := k))]
  apply exists_congr
  intro m
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  let f := m.foldl flood (fun x => (p x).headD 2)
  obtain ⟨hr, hi, -⟩ := play_layers hp m
  constructor
  · intro flat w hw'
    obtain ⟨i, h, rfl⟩ := mem_iff_getElem.mp hw'
    have all (x : Cell n) : Region f x := by
      refine hp.route (Region f) ⟨0, rfl, rfl, .refl _⟩ ?_ x
      rintro u v e - ⟨t, ht, ht', r⟩
      have a : (SameColorGraph f).Adj u v := by
        rw [SameColorGraph, fromRel_adj]
        exact ⟨e.ne, .inl ⟨e, flat u v⟩⟩
      exact ⟨t, ht, ht', r.trans a.reachable⟩
    have hcol : width b * i + b < n := by
      have hh := Nat.mul_le_mul_left (width b) h
      rw [Nat.mul_succ] at hh
      unfold n width at *; omega
    have ok := (hr (0, ⟨width b * i + b, hcol⟩)).mp (all _)
    have lt : b < width b := by unfold width; omega
    simpa [p, layersAt, Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.div_eq_of_lt lt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt lt, offset, getElem?_eq_getElem h] using ok
  · intro all x y
    have ok (v : Cell n) : (p v).Sublist m.reverse := by
      refine (drop_sublist _ _).trans (Sublist.reverse ?_)
      rw [getD_eq_getElem _ _ (Nat.div_lt_of_lt_mul v.2.isLt)]
      exact all _ (getElem_mem _)
    exact (hi x (ok x)).trans (hi y (ok y)).symm

/-! ### Forcing a vertex cover with three colors

Reuse the binary gap argument from `ShortestCommonSupersequenceHardness`. Replace
zeros by `02` and ones by `1`. The first demand forces `2n` copies each of `0` and
`2`; the second forces `n + k + 1` copies of `1` without adjacent equal colors.
Thus deleting the separators (and any other colors) recovers the binary gap test.
-/

open ShortestCommonSupersequence (spine spine_sublist edgeWord
  twoOnes edge_fits gaps_of_twoOnes odd_budget occupied)

private def run (n : ℕ) (w : List ℕ) := (replicate n w).flatten

private def backbone (n : ℕ) := 1 :: run n [0, 2, 0, 2, 1]

private def quota (t : ℕ) := 1 :: run t [0, 1]

private def link (n i j : ℕ) :=
  run (2 * i + 1) [0, 2] ++ 1 :: (run (2 * (j - i - 1) + 1) [0, 2] ++
    1 :: run (2 * (n - j - 1) + 1) [0, 2])

private def demands (n k : ℕ) (es : List (ℕ × ℕ)) :=
  backbone n :: quota (n + k) :: es.map (fun e => link n e.1 e.2)

private def limit (n k : ℕ) := 5 * n + 1 + k

private theorem run_succ (n : ℕ) (w : List ℕ) : run (n + 1) w = w ++ run n w := by
  rw [run, replicate_succ, flatten_cons, run]

private theorem run_last (n : ℕ) (w : List ℕ) : run (n + 1) w = run n w ++ w := by
  rw [run, replicate_succ', flatten_append, run]; simp

private theorem demands_valid (n k : ℕ) (es : List (ℕ × ℕ)) :
    ∀ w ∈ demands n k es, Valid (demands n k es).flatten.length w := by
  intro w hw
  refine ⟨?_, ?_⟩
  · obtain ⟨s, t, h⟩ := mem_iff_append.mp hw
    rw [h, flatten_append, flatten_cons, length_append, length_append]; omega
  have front (i : ℕ) : (2 :: backbone i).IsChain (· ≠ ·) := by
    unfold backbone
    induction i with
    | zero => simp [run]
    | succ i ih => simpa [run_succ] using ih
  have count (i : ℕ) : (2 :: quota i).IsChain (· ≠ ·) := by
    unfold quota
    induction i with
    | zero => simp [run]
    | succ i ih => simpa [run_succ] using ih
  have chain (v : List ℕ) (hv : (2 :: v).IsChain (· ≠ ·)) (i : ℕ) :
      (2 :: (run i [0, 2] ++ v)).IsChain (· ≠ ·) := by
    induction i with
    | zero => exact hv
    | succ i ih => simpa [run_succ] using ih
  have one (v : List ℕ) (hv : (2 :: v).IsChain (· ≠ ·)) (i : ℕ) :
      (2 :: 1 :: (run (i + 1) [0, 2] ++ v)).IsChain (· ≠ ·) := by
    simpa [run_succ] using chain v hv i
  simp only [demands, mem_cons, mem_map] at hw
  rcases hw with rfl | rfl | ⟨⟨i, j⟩, _, rfl⟩
  · refine ⟨front n, ?_⟩
    intro a ha
    simp [backbone, run, mem_flatten, mem_replicate] at ha
    omega
  · refine ⟨count _, ?_⟩
    intro a ha
    simp [quota, run, mem_flatten, mem_replicate] at ha
    omega
  · constructor
    · unfold link
      apply chain
      apply one
      simpa using one [] (isChain_singleton _) (2 * (n - j - 1))
    · intro a ha
      simp [link, run, mem_flatten, mem_replicate] at ha
      omega

private def spell (v : Bool) : List ℕ := if v then [1] else [0, 2]

private def eraseSep : ℕ → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

private theorem read_spell (w : List Bool) : (w.flatMap spell).filterMap eraseSep = w := by
  induction w with
  | nil => rfl
  | cons v w ih => cases v <;> simp [spell, eraseSep, ih]

private theorem spell_base (n : ℕ) : (spine ∅ n).flatMap spell = backbone n := by
  unfold backbone
  induction n with
  | zero => rfl
  | succ n ih => rw [spine, flatMap_append, ih, run_last]; simp [spell]

private theorem spell_link (n i j : ℕ) : (edgeWord n i j).flatMap spell = link n i j := by
  simp [edgeWord, twoOnes, link, flatMap_replicate, spell, run]

private theorem spelling (s : Finset ℕ) (n : ℕ) :
    let w := (spine s n).flatMap spell
    w.length = limit n ((Finset.range n).filter (· ∈ s)).card ∧
      (quota (n + ((Finset.range n).filter (· ∈ s)).card)).Sublist w := by
  induction n with
  | zero => exact ⟨rfl, .refl _⟩
  | succ n ih =>
    obtain ⟨hlen, hsub⟩ := ih
    simp only [spine, flatMap_append, Finset.range_add_one, Finset.filter_insert]
    by_cases h : n ∈ s
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
      constructor
      · rw [length_append, hlen]; simp [spell, limit]; omega
      · rw [show n + 1 + (((Finset.range n).filter (· ∈ s)).card + 1) =
          n + ((Finset.range n).filter (· ∈ s)).card + 1 + 1 by omega, quota, run_last,
          run_last, ← cons_append, ← cons_append, append_assoc]
        exact hsub.append (by decide)
    · rw [ite_eq_right h, ite_eq_right h]
      constructor
      · rw [length_append, hlen]; simp [spell, limit]; omega
      · rw [Nat.add_right_comm n 1, quota, run_last, ← cons_append]
        exact hsub.append (by decide)

private theorem unspell {m : List ℕ} {n k : ℕ} (hl : m.length ≤ limit n k)
    (hs : (backbone n).Sublist m) (hq : (quota (n + k)).Sublist m) :
    (m.filterMap eraseSep).count false = 2 * n ∧ (m.filterMap eraseSep).count true ≤ n + 1 + k := by
  have zeros (t : ℕ) : (backbone t).count 0 = 2 * t ∧ (backbone t).count 2 = 2 * t := by
    unfold backbone
    induction t with
    | zero => simp [run]
    | succ t ih => simp [run_succ] at *; omega
  have ones (t : ℕ) : (quota t).count 1 = t + 1 := by
    unfold quota
    induction t with
    | zero => simp [run]
    | succ t ih => simp [run_succ] at *; omega
  have total (w : List ℕ) : w.count 0 + w.count 1 + w.count 2 ≤ w.length ∧
      (w.filterMap eraseSep).count false = w.count 0 ∧
      (w.filterMap eraseSep).count true = w.count 1 := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rcases a with _ | _ | _ | a <;> simp [eraseSep, ih.2.1, ih.2.2] <;> omega
  have h₀ := hs.count_le 0
  have h₂ := hs.count_le 2
  have h₁ := hq.count_le 1
  rw [(zeros n).1] at h₀
  rw [(zeros n).2] at h₂
  rw [ones] at h₁
  have := total m
  unfold limit at hl
  omega

private def puzzle (n k : ℕ) (es : List (ℕ × ℕ)) : FloodItInstance :=
  let ws := demands n k es
  square ws ws.flatten.length (limit n k)

private theorem puzzle_correct {m n k c : ℕ} {bits : List Bool} (hc : 3 ≤ c)
    (hlen : bits.length = (pairs n).length) (hn : n ≤ m) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) =
      floodItDec c (bitEncode (puzzle m k (CliqueCorrect.edgesOfBits n bits))) := by
  classical
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hlen,
    floodItDec, bitDecode_bitEncode, decide_eq_true_eq, puzzle,
    square_correct hc (by simp [demands]) (demands_valid m k _)]
  simp only [demands, forall_mem_cons, forall_mem_map]
  constructor
  · rintro ⟨s, hs, cover⟩
    let t := s.image Fin.val
    have ht : ((Finset.range m).filter (· ∈ t)).card = k := by
      have he : (Finset.range m).filter (· ∈ t) = t := by
        ext i
        rw [Finset.mem_filter, and_iff_right_iff_imp]
        intro hi
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (v.isLt.trans_le hn)
      rw [he, Finset.card_image_of_injective _ Fin.val_injective, hs]
    obtain ⟨len, sub⟩ := spelling t m
    rw [ht] at len sub
    refine ⟨(spine t m).flatMap spell, len.le, ?_, ?_, sub, ?_⟩
    · intro a ha
      obtain ⟨v, -, h⟩ := mem_flatMap.mp ha
      cases v <;> simp [spell] at h <;> omega
    · rw [← spell_base]; exact (spine_sublist t m).flatMap _
    · rintro ⟨i, j⟩ he
      obtain ⟨hij, hj⟩ := CliqueCorrect.edge_increasing he
      let a : Fin n := ⟨i, hij.trans hj⟩
      let b : Fin n := ⟨j, hj⟩
      have e : (toGraph n bits).Adj a b :=
        ⟨fun h => hij.ne (congrArg Fin.val h), (CliqueCorrect.mem_edges hlen hij hj).mp he⟩
      rw [← spell_link]
      exact (edge_fits (s := t) hij (hj.trans_le hn) ((cover e).imp
        (Finset.mem_image_of_mem Fin.val) (Finset.mem_image_of_mem Fin.val))).flatMap _
  · rintro ⟨u, hu, -, base, quota', edges⟩
    obtain ⟨hz, ho⟩ := unspell hu base quota'
    rw [← spell_base] at base
    have hbase := base.filterMap eraseSep
    rw [read_spell] at hbase
    let s := Finset.univ.filter fun i : Fin n => 2 * i.val + 1 ∈ occupied (u.filterMap eraseSep)
    have bound : s.card ≤ k := by
      refine le_trans ?_ (odd_budget hz ho hbase)
      apply Finset.card_le_card_of_injOn (Fin.castLE hn) _ (Fin.castLE_injective hn).injOn
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq bound (by simpa using hk)
    have hit (i j : Fin n) (hij : i.val < j.val) (h : (toGraph n bits).Adj i j) :
        i ∈ t ∨ j ∈ t := by
      have he := edges (i.val, j.val) ((CliqueCorrect.mem_edges hlen hij j.isLt).mpr h.2)
      rw [← spell_link] at he
      have hs := he.filterMap eraseSep
      rw [read_spell, edgeWord] at hs
      have hg := gaps_of_twoOnes hs (by dsimp; omega)
      dsimp only at hg
      rw [show 2 * i.val + 1 + (2 * (j.val - i.val - 1) + 1) + 1 = 2 * j.val + 1 by omega] at hg
      exact hg.imp (fun hi => hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
        (fun hj => hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    refine ⟨t, ht, ?_⟩
    intro i j h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h.ne) with hij | hij
    · exact hit i j hij h
    · exact (hit j i hij h.symm).symm

/-! ### Computing the square on the canonical encoding -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem poly_get {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw (fun p : List α × ℕ => p.1.getD p.2 d) := by
  have head : PolyRaw (fun l : List α => l.headD d) := by
    refine ⟨fun x => if x.isEmpty then bitEncode d else firstFrame x,
      polyIte polyIsEmpty (polyConst _) polyFirstFrame, ?_⟩
    rintro (_ | ⟨a, l⟩)
    · rfl
    · have ne : (delimit (bitEncode a) ++ bitEncode l).isEmpty = false := by
        rw [isEmpty_eq_false_iff]
        intro e
        have := congrArg List.length e
        simp at this
      simp only [PolyRaw.encode_cons, ne, Bool.false_eq_true, ite_false, firstFrame_delimit,
        headD_cons]
  exact (PolyRaw.dropTakeOne.comp head).congr fun ⟨l, i⟩ => by
    simp [headD_eq_head?_getD, head?_eq_getElem?]

private theorem poly_layer : PolyRaw (fun p : List ℕ × ℕ => (p.1.reverse.drop p.2).headD 2) := by
  have len : PolyRaw (fun p : List ℕ × ℕ => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have ix := (len.natSub (PolyRaw.const 1)).natSub PolyRaw.snd
  refine (PolyRaw.ite ((PolyRaw.snd.pair len).comp PolyRaw.natLt)
    ((PolyRaw.fst.pair ix).comp (poly_get 2)) (PolyRaw.const 2)).congr fun ⟨w, d⟩ => ?_
  simp only [headD_eq_head?_getD, head?_drop, getD_eq_getElem?_getD, decide_eq_true_eq]
  split
  · next h => rw [getElem?_reverse h]
  · next h => rw [getElem?_eq_none (by rw [length_reverse]; omega)]; rfl

private theorem poly_mod {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (a : PolyRaw f) (b : PolyRaw g) : PolyRaw (fun x => f x % g x) :=
  (a.natSub (b.natMul (a.natDiv b))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

-- Carry the radius in unary, so the row-major range stays polynomial on *all* inputs.
private abbrev Layout := List ℕ × List (List ℕ) × ℕ

private theorem poly_square : PolyRaw (fun p : Layout => square p.2.1 p.1.length p.2.2) := by
  let side (p : Layout) := width p.1.length * p.2.1.length
  have hb : PolyRaw (fun p : Layout => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hw : PolyRaw (fun p : Layout => width p.1.length) :=
    ((PolyRaw.const 2).natMul hb).comp PolyRaw.succ
  have hn : PolyRaw side := hw.natMul (PolyRaw.snd_fst.comp PolyRaw.length)
  have indices := PolyRaw.range (hn.natMul hn)
    (((Polynomial.C 2 * Polynomial.X + 1) * Polynomial.X) ^ 2) (fun p => by
      have small : side p ≤ (2 * (bitEncode p).length + 1) * (bitEncode p).length := by
        have := PolyRaw.length_le_encode_list p.1
        have := PolyRaw.length_le_encode_list p.2.1
        simp only [PolyRaw.encode_prod p, PolyRaw.encode_prod p.2, length_append, length_delimit]
        unfold side width
        exact Nat.mul_le_mul (by omega) (by omega)
      simpa [sq] using Nat.mul_le_mul small small)
  let color (p : Layout) (i : ℕ) :=
    (layersAt p.2.1 p.1.length (i / side p) (i % side p)).headD 2
  have cell : PolyRaw (fun q : Layout × ℕ => color q.1 q.2) := by
    have r : PolyRaw (fun q : Layout × ℕ => q.2 / side q.1) :=
      PolyRaw.snd.natDiv (PolyRaw.fst.comp hn)
    have j : PolyRaw (fun q : Layout × ℕ => q.2 % side q.1) :=
      poly_mod PolyRaw.snd (PolyRaw.fst.comp hn)
    have z := poly_mod j (PolyRaw.fst.comp hw)
    have l : PolyRaw (fun q : Layout × ℕ => q.1.1.length) := PolyRaw.fst.comp hb
    have d := r.natAdd ((z.natSub l).natAdd (l.natSub z))
    have w := ((PolyRaw.fst.comp PolyRaw.snd_fst).pair
      (j.natDiv (PolyRaw.fst.comp hw))).comp (poly_get ([] : List ℕ))
    exact (w.pair d).comp poly_layer
  exact hn.pair ((PolyRaw.listMap (f := color) indices cell).pair PolyRaw.snd_snd)

private theorem poly_run {α : Type} [BitstringEncoding α] (w : List ℕ) {f : α → ℕ}
    (hf : PolyRaw f) (h : ∀ a, f a ≤ 2 * (bitEncode a).length + 1) :
    PolyRaw (fun a => run (f a) w) := by
  have r := PolyRaw.range hf (Polynomial.C 2 * Polynomial.X + 1) (by simpa using h)
  refine ((PolyRaw.listMap (f := fun _ _ => w) r (PolyRaw.const w)).comp PolyRaw.flatten).congr ?_
  intro a
  simp [map_const', run]

private theorem poly_min {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (a : PolyRaw f) (b : PolyRaw g) : PolyRaw (fun x => min (f x) (g x)) :=
  (a.natSub (a.natSub b)).congr fun _ => by omega

private abbrev Input := List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ

-- The extra unary field bounds the interpreted graph order. Clip the binary lengths
-- before replicating, even though the conversion never supplies oversized endpoints.
private def output (p : Input) : FloodItInstance :=
  let m := p.1.length
  let k := p.2.2.2.1
  if p.2.1 < k then (0, [], 0) else
    puzzle m (min k m) (p.2.2.1.map (fun e => (min e.1 m, min e.2 m)))

private theorem input_bound (p : Input) : p.1.length ≤ (bitEncode p).length := by
  have := PolyRaw.length_le_encode_list p.1
  rw [PolyRaw.encode_prod p, length_append, length_delimit]; omega

private theorem poly_link :
    PolyRaw (fun q : Input × (ℕ × ℕ) =>
      link q.1.1.length (min q.2.1 q.1.1.length) (min q.2.2 q.1.1.length)) := by
  have m : PolyRaw (fun q : Input × (ℕ × ℕ) => q.1.1.length) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.length)
  have i := poly_min PolyRaw.snd_fst m
  have j := poly_min PolyRaw.snd_snd m
  have bound (q : Input × (ℕ × ℕ)) : q.1.1.length ≤ (bitEncode q).length := by
    have := input_bound q.1
    rw [PolyRaw.encode_prod q, length_append, length_delimit]; omega
  have a := poly_run [0, 2] (((PolyRaw.const 2).natMul i).comp PolyRaw.succ)
    (fun q => by have := bound q; omega)
  have b := poly_run [0, 2] (((PolyRaw.const 2).natMul
    ((j.natSub i).natSub (PolyRaw.const 1))).comp PolyRaw.succ)
    (fun q => by have := bound q; omega)
  have d := poly_run [0, 2] (((PolyRaw.const 2).natMul
    ((m.natSub j).natSub (PolyRaw.const 1))).comp PolyRaw.succ)
    (fun q => by have := bound q; omega)
  exact a.append (PolyRaw.cons (PolyRaw.const 1) (b.append (PolyRaw.cons (PolyRaw.const 1) d)))

private theorem poly_output : PolyRaw output := by
  let m (p : Input) := p.1.length
  let k (p : Input) := p.2.2.2.1
  let es (p : Input) := p.2.2.1.map (fun e => (min e.1 (m p), min e.2 (m p)))
  have hm : PolyRaw m := PolyRaw.fst.comp PolyRaw.length
  have hk : PolyRaw k := PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd_fst)
  have ht := poly_min hk hm
  have spineP : PolyRaw (fun p => backbone (m p)) :=
    PolyRaw.cons (PolyRaw.const 1) (poly_run _ hm (fun p => by
      have := input_bound p; unfold m; omega))
  have quotaP : PolyRaw (fun p => quota (m p + min (k p) (m p))) :=
    PolyRaw.cons (PolyRaw.const 1) (poly_run _ (hm.natAdd ht) (fun p => by
      have := input_bound p; unfold m; omega))
  have he : PolyRaw (fun p : Input => p.2.2.1) := PolyRaw.snd.comp PolyRaw.snd_fst
  have tailP : PolyRaw (fun p => (es p).map fun e => link (m p) e.1 e.2) := by
    refine (PolyRaw.listMap (f := fun (p : Input) (e : ℕ × ℕ) =>
      link (m p) (min e.1 (m p)) (min e.2 (m p))) he poly_link).congr ?_
    intro p
    simp only [es, List.map_map, Function.comp_def]
  have ws := PolyRaw.cons spineP (PolyRaw.cons quotaP tailP)
  have budget : PolyRaw (fun p => limit (m p) (min (k p) (m p))) :=
    (((PolyRaw.const 5).natMul hm).comp PolyRaw.succ).natAdd ht
  have build := ((ws.comp PolyRaw.flatten).pair (ws.pair budget)).comp poly_square
  have test := (PolyRaw.snd_fst.pair hk).comp PolyRaw.natLt
  exact (PolyRaw.ite test (PolyRaw.const ((0, [], 0) : FloodItInstance)) build).congr
    fun p => by simp only [decide_eq_true_eq]; rfl

/-! ### Conversion from the bit-string language

As in the reduction to Steiner tree on chordal graphs, the clique converter both
checks the adjacency word and provides the edge list. Pad the vertex set with
isolated vertices to the input length, and reject oversized covers before padding.
-/

private theorem from_cover {c : ℕ} (hc : 3 ≤ c) :
    Cslib.Complexity.PolyManyOneRed vertexCoverDec (floodItDec c) := by
  obtain ⟨F, hF, evaluates⟩ := poly_output
  let convert := CliqueCorrect.cliqueToDensest
  let reduce (x : List Bool) :=
    if (convert x).isEmpty then [] else F (delimit (bitEncode x) ++ convert x)
  have convP : IsPolyTime convert := CliqueReduction.isPolyTime_cliqueToDensest
  refine ⟨reduce, polyIte (convP.comp polyIsEmpty) (polyConst [])
    ((polyPack polyEncode convP).comp hF), fun x => ?_⟩
  have bad : floodItDec c [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    unfold vertexCoverDec
    simpa only [reduce, convert, CliqueCorrect.cliqueToDensest, hx, isEmpty_nil, ↓reduceIte,
      bad] using (kgDec_of_decodeKG_eq_none (P := fun n k G => ∃ s : Finset (Fin n),
      s.card = k ∧ G.IsVertexCover (s : Set (Fin n))) hx)
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    obtain rfl := decodeKG_eq_some_iff.mp hx
    let x := encodeKG k n bits
    change vertexCoverDec x = floodItDec c (reduce x)
    by_cases hl : bits.length = (pairs n).length
    · let es := CliqueCorrect.edgesOfBits n bits
      let d := (n, es, k, k.choose 2)
      have conv : convert x = bitEncode d := by
        simp [convert, x, CliqueCorrect.cliqueToDensest, hl, es, d]
      have nz : (bitEncode d).isEmpty = false := by
        change (delimit (bitEncode n) ++ _).isEmpty = false
        cases bitEncode n <;> rfl
      simp only [reduce, conv, nz, Bool.false_eq_true, ↓reduceIte]
      rw [← PolyRaw.encode_pair, evaluates]
      by_cases hk : k ≤ n
      · have hm : n ≤ x.length := by simp [x, encodeKG]; omega
        have keep : es.map (fun e => (min e.1 x.length, min e.2 x.length)) = es := by
          refine (List.map_congr_left ?_).trans (List.map_id es)
          intro e he
          obtain ⟨hij, hj⟩ := CliqueCorrect.edge_increasing he
          rw [min_eq_left ((hij.trans hj).le.trans hm), min_eq_left (hj.le.trans hm)]
          rfl
        simp only [output, d, not_lt.mpr hk, ↓reduceIte, min_eq_left (hk.trans hm), keep]
        exact puzzle_correct hc hl hm hk
      · have reject : vertexCoverDec x = false := by
          rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
          rintro ⟨-, s, rfl, -⟩
          exact hk (by simpa using Finset.card_le_univ s)
        rw [reject]
        simp [output, d, lt_of_not_ge hk, floodItDec, WellFormed]
    · have conv : convert x = [] := by simp [convert, CliqueCorrect.cliqueToDensest, x, hl]
      simp only [reduce, conv, isEmpty_nil, ↓reduceIte, bad]
      rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **SAT reduces to FLOOD-IT for every fixed number of colors `c ≥ 3`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Clifford, Jalsenius, Montanaro, and Sach (2012), Theorem 1.
-/
public theorem satDec_polyManyOneRed_floodIt (c : ℕ) (_hc : 3 ≤ c) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (floodItDec c) := by
  exact ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans (from_cover _hc)

end MetaMathlibExt.Complexity.NPComplete.FloodIt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Perm.Subperm

/-!
# SAT reduces to TOURNAMENT FIXING (balanced knockout tournaments)

We give a polynomial-time many-one reduction to balanced knockout tournament fixing,
with the full list of pairwise outcomes in the output encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixing

section Knockout

variable (i : BalancedKnockoutTournamentFixingInstance)

/-- The final of a tournament on `s ++ t`, where `s` fills the first half. -/
theorem knockoutWinner_succ_append {r : ℕ} {s t : List ℕ} (hs : s.length = 2 ^ r) :
    knockoutWinner i (r + 1) (s ++ t) =
      if (knockoutWinner i r s, knockoutWinner i r t) ∈ i.2.1 then knockoutWinner i r s
      else knockoutWinner i r t := by
  simp only [knockoutWinner, List.take_left' hs, List.drop_left' hs]

/-- The winner of a tournament is one of its players. -/
theorem knockoutWinner_mem : ∀ {r : ℕ} {s : List ℕ}, s.length = 2 ^ r → knockoutWinner i r s ∈ s
  | 0, s, hs => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hs)
    simp [knockoutWinner]
  | r + 1, s, hs => by
    have h1 : (s.take (2 ^ r)).length = 2 ^ r := by
      rw [List.length_take, hs, pow_succ]; omega
    have h2 : (s.drop (2 ^ r)).length = 2 ^ r := by
      rw [List.length_drop, hs, pow_succ]; omega
    have m1 := knockoutWinner_mem h1
    have m2 := knockoutWinner_mem h2
    simp only [knockoutWinner]
    split_ifs
    · exact List.mem_of_mem_take m1
    · exact List.mem_of_mem_drop m2

/-- `x` wins the balanced knockout tournament with `r` rounds on the players of `s` under some
seeding of them. -/
def CanWin (r : ℕ) (s : List ℕ) (x : ℕ) : Prop :=
  ∃ t : List ℕ, t.Perm s ∧ knockoutWinner i r t = x

theorem feasible_iff_canWin :
    BalancedKnockoutTournamentFixingFeasible i ↔ CanWin i i.1 (List.range (2 ^ i.1)) i.2.2 :=
  Iff.rfl

theorem canWin_zero {s : List ℕ} {x : ℕ} (hs : s.length = 1) : CanWin i 0 s x ↔ s = [x] := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hs
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.perm_singleton] at ht
    subst ht
    simp [knockoutWinner]
  · intro h
    refine ⟨[a], List.Perm.refl _, ?_⟩
    simp only [List.cons.injEq, and_true] at h
    simp [knockoutWinner, h]

theorem canWin_of_halves {r : ℕ} {a b s : List ℕ} {x y : ℕ} (hab : (a ++ b).Perm s)
    (ha : a.length = 2 ^ r) (hx : CanWin i r a x) (hy : CanWin i r b y) (hxy : (x, y) ∈ i.2.1) :
    CanWin i (r + 1) s x := by
  obtain ⟨a', ha', rfl⟩ := hx
  obtain ⟨b', hb', rfl⟩ := hy
  refine ⟨a' ++ b', (ha'.append hb').trans hab, ?_⟩
  rw [knockoutWinner_succ_append i (ha'.length_eq.trans ha)]
  simp [hxy]

theorem CanWin.perm {r : ℕ} {s s' : List ℕ} {x : ℕ} (h : CanWin i r s x) (hs : s.Perm s') :
    CanWin i r s' x := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.trans hs, rfl⟩

theorem CanWin.mem {r : ℕ} {s : List ℕ} {x : ℕ} (h : CanWin i r s x) (hs : s.length = 2 ^ r) :
    x ∈ s := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ht.subset (knockoutWinner_mem i (ht.length_eq.trans hs))

/-- One step of the recursion: in a well-formed instance, `x` wins on `2^(r+1)` distinct players
exactly when they split into two halves, `x` wins on one and beats a winner of the other. -/
theorem canWin_succ_iff (hi : WellFormed i) {r : ℕ} {s : List ℕ} {x : ℕ} (hn : s.Nodup)
    (hlt : ∀ z ∈ s, z < 2 ^ i.1) (hl : s.length = 2 ^ (r + 1)) :
    CanWin i (r + 1) s x ↔ ∃ a b : List ℕ, ∃ y : ℕ, (a ++ b).Perm s ∧ a.length = 2 ^ r ∧
      CanWin i r a x ∧ CanWin i r b y ∧ (x, y) ∈ i.2.1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htl : t.length = 2 ^ (r + 1) := ht.length_eq.trans hl
    have h1 : (t.take (2 ^ r)).length = 2 ^ r := by
      rw [List.length_take, htl, pow_succ]; omega
    have h2 : (t.drop (2 ^ r)).length = 2 ^ r := by
      rw [List.length_drop, htl, pow_succ]; omega
    have hsplit : (t.take (2 ^ r) ++ t.drop (2 ^ r)).Perm s := by
      rw [List.take_append_drop]; exact ht
    have m1 := knockoutWinner_mem i h1
    have m2 := knockoutWinner_mem i h2
    have htn : t.Nodup := ht.nodup_iff.2 hn
    have hne : knockoutWinner i r (t.take (2 ^ r)) ≠ knockoutWinner i r (t.drop (2 ^ r)) := by
      intro h
      rw [← List.take_append_drop (2 ^ r) t] at htn
      exact List.disjoint_of_nodup_append htn m1 (h ▸ m2)
    have hlt1 := hlt _ (ht.subset (List.mem_of_mem_take m1))
    have hlt2 := hlt _ (ht.subset (List.mem_of_mem_drop m2))
    simp only [knockoutWinner]
    split_ifs with hxy
    · exact ⟨_, _, _, hsplit, h1, ⟨_, List.Perm.refl _, rfl⟩, ⟨_, List.Perm.refl _, rfl⟩, hxy⟩
    · have hyx := (hi.2.2.1 _ hlt1 _ hlt2 hne).resolve_left hxy
      refine ⟨_, _, _, ?_, h2, ⟨_, List.Perm.refl _, rfl⟩, ⟨_, List.Perm.refl _, rfl⟩, hyx⟩
      exact List.perm_append_comm.trans hsplit
  · rintro ⟨a, b, y, hab, ha, hx, hy, hxy⟩
    exact canWin_of_halves i hab ha hx hy hxy

end Knockout

open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding Computability

-- Each live block has a clause row and a variable column. The address writes the
-- index in the low half and its bitwise complement in the high half. All live
-- addresses thus have the same Hamming weight; all other blocks are padding.
private def depth (x : ℕ) := ((encodeNat x).filter id).length

private def width (w : List Bool) := w.length + 1

private def bits (n : ℕ) := (n * n).size

private def radix (n : ℕ) := 2 ^ bits n

private def blocks (n : ℕ) := radix n * radix n

private def rounds (n : ℕ) := bits n + bits n + 3

private def addr (n i j : ℕ) := (radix n - 1 - (i + n * j)) * radix n + (i + n * j)

private def row (n b : ℕ) := b % radix n % n

private def col (n b : ℕ) := b % radix n / n

private def live (n b : ℕ) : Bool :=
  decide (row n b < n) && decide (col n b < n) && decide (addr n (row n b) (col n b) = b)

private def rot (n i : ℕ) := if i + 1 < n then i + 1 else 0

private def shift (n b : ℕ) :=
  if live n b then addr n (rot n (row n b)) (col n b) else b

-- Rows past the last clause impose no condition.
private def literal (w : List Bool) (i j : ℕ) (v : Bool) : Bool :=
  match (decodeCNF w)[i]? with
  | none => true
  | some c => decide (c[j]? = some (some v))

private def clauseWire (w : List Bool) (a b : ℕ) (v : Bool) : Bool :=
  let n := width w
  if live n b then live n a && decide (row n a = row n b) &&
    (!decide (col n b = 0) || literal w (row n b) (col n a) v)
  else decide (a = b)

-- Allowed wins from role t in block a to role u in block b. Roles 1 and 4
-- represent false and true. Role 5 in column zero tests the clause; role 6
-- in every column tests the cyclic implications between successive copies.
private def wire (w : List Bool) (a t b u : ℕ) : Bool :=
  (decide (t = 0) && (decide (u = 0) || (decide (a = b) &&
    (decide (u = 1) || decide (u = 2) || decide (u = 4))))) ||
  (decide (t = 2) && decide (a = b) && decide (u = 3)) ||
  (decide (t = 6) && decide (a = b) && decide (u = 7)) ||
  ((decide (t = 1) || decide (t = 4)) &&
    ((decide (u = 5) && clauseWire w a b (decide (t = 4))) ||
     (decide (u = 6) && decide ((if t = 4 then a else shift (width w) a) = b))))

private def node (b t : ℕ) := 8 * b + t

private def link (w : List Bool) (x y : ℕ) := wire w (x / 8) (x % 8) (y / 8) (y % 8)

private def up (w : List Bool) (x y : ℕ) := decide (depth y = depth x + 1) && link w x y
-- Complete the tournament: non-wires favour greater depth, ties favour smaller ids.
private def wins (w : List Bool) (x y : ℕ) :=
  up w x y || (!up w y x && (decide (depth y < depth x) ||
    (decide (depth y = depth x) && decide (x < y))))

private def matrix (w : List Bool) (m : ℕ) :=
  (List.range m).flatMap fun x => (List.range m).flatMap fun y =>
    if wins w x y then [(x, y)] else []

private def game (w : List Bool) : BalancedKnockoutTournamentFixingInstance :=
  (rounds (width w), matrix w (8 * blocks (width w)), 0)

private theorem size_game (n : ℕ) : 2 ^ rounds n = 8 * blocks n := by
  rw [rounds, pow_add, pow_add, mul_comm]
  rfl

private theorem mem_matrix {w : List Bool} {m x y : ℕ} :
    (x, y) ∈ matrix w m ↔ x < m ∧ y < m ∧ wins w x y = true := by
  simp only [matrix, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, hb, by assumption⟩
    · simp at h
  · rintro ⟨hx, hy, h⟩
    exact ⟨x, hx, y, hy, by simp [h]⟩

private theorem nodup_matrix (w : List Bool) (m : ℕ) : (matrix w m).Nodup := by
  unfold matrix
  refine List.nodup_flatMap.mpr ⟨fun x _ => List.nodup_flatMap.mpr ⟨fun y _ => ?_, ?_⟩, ?_⟩
  · split <;> simp
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro a b h e ha hb
    dsimp only at ha hb
    split at ha <;> split at hb <;> simp_all
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro a b h e ha hb
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hb
    split at hi <;> split at hj <;> simp_all

private theorem game_wf (w : List Bool) : WellFormed (game w) := by
  simp only [game, WellFormed, size_game]
  refine ⟨nodup_matrix _ _, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, hw⟩ := mem_matrix.mp he
    refine ⟨hx, hy, ?_, ?_⟩
    · change x ≠ y
      rintro rfl
      simp [wins, up] at hw
    · intro hr
      have hv := (mem_matrix.mp hr).2.2
      simp only [wins, up, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hw hv
      grind
  · intro x hx y hy hne
    rw [mem_matrix, mem_matrix]
    simp only [hx, hy, true_and, wins, up, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    grind
  · unfold blocks radix
    positivity

private theorem depth_zero : depth 0 = 0 := rfl

private theorem depth_even (x : ℕ) : depth (2 * x) = depth x := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · rfl
  simp [depth, Karp.Emit3.encodeNat_bit0 x h]

private theorem depth_odd (x : ℕ) : depth (2 * x + 1) = depth x + 1 := by
  simp [depth, Karp.Emit3.encodeNat_bit1]

private theorem depth_join (r x y : ℕ) (hy : y < 2 ^ r) :
    depth (x * 2 ^ r + y) = depth x + depth y := by
  induction r generalizing y with
  | zero => simp only [pow_zero] at hy; rw [show y = 0 by omega]; simp [depth_zero]
  | succ r ih =>
    rw [pow_succ] at hy ⊢
    have h := ih (y / 2) (by omega)
    rw [← mul_assoc]
    rcases show y = 2 * (y / 2) ∨ y = 2 * (y / 2) + 1 by omega with e | e
    · rw [show x * 2 ^ r * 2 + y = 2 * (x * 2 ^ r + y / 2) by omega,
        depth_even, h, show depth y = depth (y / 2) from (congrArg depth e).trans (depth_even _)]
    · have he : depth y = depth (y / 2) + 1 := (congrArg depth e).trans (depth_odd _)
      rw [show x * 2 ^ r * 2 + y = 2 * (x * 2 ^ r + y / 2) + 1 by omega,
        depth_odd, h, he, add_assoc]

private theorem depth_compl (r x : ℕ) (hx : x < 2 ^ r) :
    depth (2 ^ r - 1 - x) + depth x = r := by
  induction r generalizing x with
  | zero => simp only [pow_zero] at hx; rw [show x = 0 by omega]; rfl
  | succ r ih =>
    rw [pow_succ] at hx ⊢
    have h := ih (x / 2) (by omega)
    rcases show x = 2 * (x / 2) ∨ x = 2 * (x / 2) + 1 by omega with e | e
    · have he := (congrArg depth e).trans (depth_even _)
      rw [show 2 ^ r * 2 - 1 - x = 2 * (2 ^ r - 1 - x / 2) + 1 by omega,
        depth_odd, he]; omega
    · have he := (congrArg depth e).trans (depth_odd _)
      rw [show 2 ^ r * 2 - 1 - x = 2 * (2 ^ r - 1 - x / 2) by omega,
        depth_even, he]; omega

private theorem index_lt {n i j : ℕ} (hi : i < n) (hj : j < n) :
    i + n * j < radix n := by
  have h := Nat.mul_le_mul_left n hj
  rw [Nat.mul_succ] at h
  exact lt_of_lt_of_le (by omega : i + n * j < n * n) (Nat.lt_size_self (n * n)).le

private theorem addr_spec {n i j : ℕ} (hi : i < n) (hj : j < n) :
    addr n i j < blocks n ∧ row n (addr n i j) = i ∧ col n (addr n i j) = j ∧
      depth (addr n i j) = bits n := by
  have hx := index_lt hi hj
  have he : addr n i j % radix n = i + n * j := by
    rw [addr, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right (radix n)
      (show radix n - 1 - (i + n * j) + 1 ≤ radix n by omega)
    rw [Nat.succ_mul] at h
    unfold addr blocks
    omega
  · rw [row, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · rw [col, he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  · rw [addr, radix, depth_join _ _ _ hx, depth_compl _ _ hx]

private theorem live_addr {n i j : ℕ} (hi : i < n) (hj : j < n) : live n (addr n i j) = true := by
  obtain ⟨_, hr, hc, _⟩ := addr_spec hi hj
  simp [live, hr, hc, hi, hj]

private theorem live_spec {n a : ℕ} (h : live n a = true) :
    row n a < n ∧ col n a < n ∧ addr n (row n a) (col n a) = a := by
  simpa [live, and_assoc] using h

private def weight (s : List ℕ) := (s.map depth).sum

private def vol (r : ℕ) := weight (List.range (2 ^ r))

private theorem vol_succ (r : ℕ) : vol (r + 1) = vol r + vol r + 2 ^ r := by
  unfold vol weight
  rw [pow_succ, mul_two, List.range_add, List.map_append, List.sum_append, List.map_map]
  have h : (List.range (2 ^ r)).map (depth ∘ fun x => 2 ^ r + x) =
      (List.range (2 ^ r)).map (fun x => depth x + 1) := by
    apply List.map_congr_left
    intro x hx
    have hj := depth_join r 1 x (List.mem_range.mp hx)
    simpa [show depth 1 = 1 by rfl, add_comm] using hj
  rw [h, List.sum_map_add]
  simp [add_assoc]

-- The rank of a player counts wins; foe a k loses to a after exactly k wins.
private def Chart (w : List Bool) (r : ℕ) (s : List ℕ) (x : ℕ) : Prop :=
  ∃ (rank : ℕ → ℕ) (foe : ℕ → ℕ → ℕ), rank x = r ∧
    (∀ a ∈ s, rank a ≤ r ∧ ∀ k < rank a,
      foe a k ∈ s ∧ rank (foe a k) = k ∧ link w a (foe a k) = true) ∧
    ∀ b ∈ s, b ≠ x → ∃ a ∈ s, ∃ k < rank a, foe a k = b

private theorem chart_join {w : List Bool} {r x y : ℕ} {a b : List ℕ}
    (ha : Chart w r a x) (hb : Chart w r b y) (hx : x ∈ a) (hy : y ∈ b)
    (hd : a.Disjoint b) (he : link w x y = true) : Chart w (r + 1) (a ++ b) x := by
  obtain ⟨p, f, hp, hf, hf'⟩ := ha
  obtain ⟨q, g, hq, hg, hg'⟩ := hb
  let R := fun z => if z = x then r + 1 else if z ∈ a then p z else q z
  let F := fun z k => if z = x ∧ k = r then y else if z ∈ a then f z k else g z k
  have ra {z} (hz : z ∈ a) (hn : z ≠ x) : R z = p z := by simp [R, hz, hn]
  have rb {z} (hz : z ∈ b) : R z = q z := by
    have hn : z ≠ x := by rintro rfl; exact hd hx hz
    have ho : z ∉ a := fun h => hd h hz
    simp [R, hn, ho]
  have rx : R x = r + 1 := by simp [R]
  have fa {z k} (hz : z ∈ a) (hk : k < p z) : F z k = f z k := by
    have hkr := hk.trans_le (hf z hz).1
    simp [F, hz, hkr.ne]
  have fb {z k} (hz : z ∈ b) : F z k = g z k := by
    have hn : z ≠ x := by rintro rfl; exact hd hx hz
    have ho : z ∉ a := fun h => hd h hz
    simp [F, hn, ho]
  have pa {z} (hz : z ∈ a) : p z ≤ R z ∧ R z ≤ r + 1 := by
    by_cases h : z = x
    · rw [h, hp, rx]; omega
    · rw [ra hz h]; exact ⟨le_rfl, (hf z hz).1.trans (Nat.le_succ _)⟩
  refine ⟨R, F, rx, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · refine ⟨(pa hz).2, fun k hk => ?_⟩
      by_cases h : k < p z
      · obtain ⟨hm, hfk, hl⟩ := (hf z hz).2 k h
        have hn : f z k ≠ x := by
          intro heq; rw [heq, hp] at hfk; have := (hf z hz).1; omega
        rw [fa hz h, ra hm hn]
        exact ⟨List.mem_append_left _ hm, hfk, hl⟩
      · have hzx : z = x := by by_contra e; rw [ra hz e] at hk; contradiction
        subst z
        have hkr : k = r := by omega
        subst k
        rw [show F x r = y by simp [F], rb hy]
        exact ⟨List.mem_append_right _ hy, hq, he⟩
    · rw [rb hz]
      refine ⟨(hg z hz).1.trans (Nat.le_succ _), fun k hk => ?_⟩
      obtain ⟨hm, hgk, hl⟩ := (hg z hz).2 k hk
      rw [fb hz, rb hm]
      exact ⟨List.mem_append_right _ hm, hgk, hl⟩
  · intro z hz hn
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨u, hu, k, hk, hku⟩ := hf' z hz hn
      exact ⟨u, List.mem_append_left _ hu, k, hk.trans_le (pa hu).1, (fa hu hk).trans hku⟩
    · by_cases h : z = y
      · exact ⟨x, List.mem_append_left _ hx, r, by omega, by simp [F, h]⟩
      obtain ⟨u, hu, k, hk, hku⟩ := hg' z hz h
      exact ⟨u, List.mem_append_right _ hu, k, by rwa [rb hu], (fb hu).trans hku⟩

-- A win can raise depth by at most one, and only a wire raises it. Equality in
-- the total depth bound forces equality in both halves and on the final edge.
private theorem chart_bound {w : List Bool} {r x : ℕ} {s : List ℕ}
    (hn : s.Nodup) (hlt : ∀ z ∈ s, z < 2 ^ (game w).1) (hl : s.length = 2 ^ r)
    (h : CanWin (game w) r s x) :
    weight s ≤ vol r + depth x * 2 ^ r ∧
      (weight s = vol r + depth x * 2 ^ r → Chart w r s x) := by
  induction r generalizing x s with
  | zero =>
    rw [canWin_zero _ (by simpa using hl)] at h
    subst s
    refine ⟨by simp [vol, weight, depth_zero], fun _ => ?_⟩
    exact ⟨fun _ => 0, fun _ _ => 0, rfl, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨a, b, y, hab, ha, hx, hy, he⟩ :=
      (canWin_succ_iff _ (game_wf w) hn hlt hl).mp h
    have hb : b.length = 2 ^ r := by
      have hh := hab.length_eq.trans hl
      rw [List.length_append, pow_succ] at hh
      omega
    obtain ⟨hna, hnb, hd⟩ := List.nodup_append.mp (hab.nodup_iff.mpr hn)
    obtain ⟨la, ca⟩ := ih hna (fun z hz => hlt _ (hab.subset (List.mem_append_left _ hz))) ha hx
    obtain ⟨lb, cb⟩ := ih hnb (fun z hz => hlt _ (hab.subset (List.mem_append_right _ hz))) hb hy
    have hw := (mem_matrix.mp he).2.2
    have hlk : depth y ≤ depth x + 1 ∧ (depth y = depth x + 1 → link w x y = true) := by
      simp only [wins, up, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
      grind
    have hwgt : weight s = weight a + weight b := by
      rw [weight, ← (hab.map depth).sum_eq, List.map_append, List.sum_append]; rfl
    have hm := Nat.mul_le_mul_right (2 ^ r) hlk.1
    rw [Nat.add_mul, one_mul] at hm
    rw [hwgt, vol_succ, pow_succ, ← mul_assoc]
    refine ⟨by omega, fun heq => ?_⟩
    have hyx : depth y = depth x + 1 := by
      by_contra hne
      have hh := Nat.mul_le_mul_right (2 ^ r) (show depth y ≤ depth x by omega)
      have := Nat.two_pow_pos r
      omega
    obtain ⟨p, f, hp, hf, hp'⟩ := chart_join (ca (by omega)) (cb (by omega))
      (hx.mem _ ha) (hy.mem _ hb) (List.disjoint_iff_ne.mpr hd) (hlk.2 hyx)
    refine ⟨p, f, hp, ?_, ?_⟩
    · intro z hz
      obtain ⟨hz', hz''⟩ := hf z (hab.symm.subset hz)
      exact ⟨hz', fun k hk => ⟨hab.subset (hz'' k hk).1, (hz'' k hk).2⟩⟩
    · intro z hz hn'
      obtain ⟨u, hu, h⟩ := hp' z (hab.symm.subset hz) hn'
      exact ⟨u, hab.subset hu, h⟩

private theorem game_chart {w : List Bool} (h : BalancedKnockoutTournamentFixingFeasible (game w)) :
    Chart w (rounds (width w)) (List.range (8 * blocks (width w))) 0 := by
  have hh := (chart_bound List.nodup_range (fun _ hz => List.mem_range.mp hz) List.length_range
    ((feasible_iff_canWin _).mp h)).2 (by
      change _ = _ + depth 0 * _
      rw [depth_zero, zero_mul, add_zero]; rfl)
  simpa only [game, size_game] using hh

private theorem node_div {b t : ℕ} (ht : t < 8) : node b t / 8 = b := by unfold node; omega

private theorem node_mod {b t : ℕ} (ht : t < 8) : node b t % 8 = t := by unfold node; omega

-- The chart on the entire player set, with the losing round indexed by rank.
private structure Play (w : List Bool) where
  rank : ℕ → ℕ
  foe : ℕ → ℕ → ℕ
  step : ∀ x < 8 * blocks (width w), ∀ k < rank x,
    foe x k < 8 * blocks (width w) ∧ rank (foe x k) = k ∧ link w x (foe x k) = true
  cover : ∀ y < 8 * blocks (width w), y ≠ 0 → ∃ x < 8 * blocks (width w),
    foe x (rank y) = y ∧ rank y < rank x ∧ link w x y = true

private theorem play_of_game {w : List Bool}
    (h : BalancedKnockoutTournamentFixingFeasible (game w)) : Nonempty (Play w) := by
  obtain ⟨r, f, _, hf, hc⟩ := game_chart h
  simp only [List.mem_range] at hf hc
  refine ⟨⟨r, f, fun x hx => (hf x hx).2, ?_⟩⟩
  intro y hy hn
  obtain ⟨x, hx, k, hk, rfl⟩ := hc y hy hn
  obtain ⟨_, hr, hw⟩ := (hf x hx).2 k hk
  exact ⟨x, hx, by rw [hr], by rwa [hr], hw⟩

namespace Play
variable {w : List Bool} (p : Play w)

private theorem leaf {x : ℕ} (hx : x < 8 * blocks (width w))
    (ht : x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) : p.rank x = 0 := by
  by_contra! hn
  have hl := (p.step x hx 0 (by omega)).2.2
  rcases ht with h | h | h <;> simp [link, wire, h] at hl

private theorem short {x : ℕ} (hx : x < 8 * blocks (width w))
    (ht : x % 8 = 2 ∨ x % 8 = 6) : p.rank x ≤ 1 := by
  by_contra! hn
  obtain ⟨hy, hr, hl⟩ := p.step x hx 1 hn
  have he : p.foe x 1 % 8 = 3 ∨ p.foe x 1 % 8 = 5 ∨ p.foe x 1 % 8 = 7 := by
    rcases ht with h | h <;> simp [link, wire, h] at hl <;> tauto
  exact Nat.zero_ne_one ((p.leaf hy he).symm.trans hr)

private theorem cap {x : ℕ} (hx : x < 8 * blocks (width w))
    (ht : x % 8 = 1 ∨ x % 8 = 4) : p.rank x ≤ 2 := by
  by_contra! hn
  obtain ⟨hy, hr, hl⟩ := p.step x hx 2 hn
  have he : p.foe x 2 % 8 = 5 ∨ p.foe x 2 % 8 = 6 := by
    rcases ht with h | h <;> simp [link, wire, h] at hl <;> tauto
  rcases he with h | h
  · have := p.leaf hy (.inr (.inl h)); omega
  · have := p.short hy (.inr h); omega

private theorem anchored {b t : ℕ} (hb : b < blocks (width w))
    (ht : t = 1 ∨ t = 2 ∨ t = 4) : p.foe (node b 0) (p.rank (node b t)) = node b t := by
  obtain ⟨x, _, he, _, hl⟩ := p.cover (node b t) (by unfold node; omega) (by unfold node; omega)
  have hh : x % 8 = 0 ∧ x / 8 = b := by
    rw [link, node_div (by omega), node_mod (by omega)] at hl
    rcases ht with h | h | h <;> simpa [wire, h] using hl
  rw [show node b 0 = x by unfold node; omega]
  exact he

private theorem fixed {b : ℕ} (hb : b < blocks (width w)) : p.rank (node b 2) = 1 := by
  obtain ⟨x, hx, _, hr, hl⟩ := p.cover (node b 3) (by unfold node; omega) (by unfold node; omega)
  rw [link, node_div (by decide), node_mod (by decide)] at hl
  have hh : x % 8 = 2 ∧ x / 8 = b := by simpa [wire] using hl
  have := p.short hx (.inl hh.1)
  rw [show node b 2 = x by unfold node; omega]
  omega

-- Roles 1, 2 and 4 all lose to the same player, hence have distinct ranks.
-- Role 2 reserves rank one, leaving only rank two for a literal that wins.
private theorem chosen {x : ℕ} (hx : x < 8 * blocks (width w))
    (ht : x % 8 = 1 ∨ x % 8 = 4) (hr : 0 < p.rank x) : p.rank x = 2 := by
  have hc := p.cap hx ht
  have hb : x / 8 < blocks (width w) := by omega
  have h1 := p.anchored hb (t := x % 8) (by omega)
  have h2 := p.anchored hb (t := 2) (by omega)
  rw [show node (x / 8) (x % 8) = x by unfold node; omega] at h1
  rw [p.fixed hb] at h2
  by_contra! hn
  rw [show p.rank x = 1 by omega, h2] at h1
  unfold node at h1
  omega

private def vote (p : Play w) (b : ℕ) := decide (p.rank (node b 4) = 2)

private theorem vote_eq {x : ℕ} (hx : x < 8 * blocks (width w))
    (ht : x % 8 = 1 ∨ x % 8 = 4) (hr : 0 < p.rank x) :
    p.vote (x / 8) = decide (x % 8 = 4) := by
  have hc := p.chosen hx ht hr
  have hb : x / 8 < blocks (width w) := by omega
  rcases ht with h | h
  · have h1 := p.anchored hb (t := 1) (by omega)
    have h2 := p.anchored hb (t := 4) (by omega)
    rw [show node (x / 8) 1 = x by unfold node; omega, hc] at h1
    have hn : p.rank (node (x / 8) 4) ≠ 2 := by
      intro he
      rw [he, h1] at h2
      unfold node at h2; omega
    simp [vote, h, hn]
  · simp [vote, h, show node (x / 8) 4 = x by unfold node; omega, hc]

end Play

private theorem rot_lt {i n : ℕ} (hi : i < n) : rot n i < n := by
  unfold rot; split <;> omega

private theorem rot_inj {i j n : ℕ} (hi : i < n) (hj : j < n) (he : rot n i = rot n j) :
    i = j := by unfold rot at he; split_ifs at he <;> omega

private theorem shift_addr {n i j : ℕ} (hi : i < n) (hj : j < n) :
    shift n (addr n i j) = addr n (rot n i) j := by
  obtain ⟨_, hr, hc, _⟩ := addr_spec hi hj
  simp [shift, live_addr hi hj, hr, hc]

private theorem shift_inj (n : ℕ) : Function.Injective (shift n) := by
  have aux (a : ℕ) : live n (shift n a) = live n a := by
    by_cases h : live n a = true
    · obtain ⟨hi, hj, _⟩ := live_spec h
      simp [shift, h, live_addr (rot_lt hi) hj]
    · simp [shift, h]
  intro a b he
  have heq := (aux a).symm.trans ((congrArg (live n) he).trans (aux b))
  by_cases ha : live n a = true
  · have hb := heq.symm.trans ha
    obtain ⟨hi, hj, ea⟩ := live_spec ha
    obtain ⟨hk, hl, eb⟩ := live_spec hb
    simp only [shift, ha, hb, ↓reduceIte] at he
    obtain ⟨_, h1, h2, _⟩ := addr_spec (rot_lt hi) hj
    obtain ⟨_, h3, h4, _⟩ := addr_spec (rot_lt hk) hl
    rw [he, h3] at h1
    rw [he, h4] at h2
    rw [rot_inj hi hk h1.symm, ← h2, eb] at ea
    exact ea.symm
  · simpa [shift, ← heq, ha] using he

private theorem rot_const (n : ℕ) (f : ℕ → Bool)
    (h : ∀ i < n, f i = true → f (rot n i) = true) (i : ℕ) (hi : i < n) : f i = f 0 := by
  have mono (a b : ℕ) (hab : a ≤ b) (hb : b < n) (ha : f a = true) : f b = true := by
    induction b, hab using Nat.le_induction with
    | base => exact ha
    | succ b hab ih => simpa [rot, hb] using h b (by omega) (ih (by omega))
  have hf : f i = true → f 0 = true := by
    intro he
    have ht := h (n - 1) (by omega) (mono i (n - 1) (by omega) (by omega) he)
    simpa [rot, show ¬n - 1 + 1 < n by omega] using ht
  exact Bool.eq_iff_iff.mpr ⟨hf, mono 0 i (by omega) hi⟩

namespace Play
variable {w : List Bool} (p : Play w)

private theorem implies {a : ℕ} (ha : live (width w) a = true) (hv : p.vote a = true) :
    p.vote (shift (width w) a) = true := by
  obtain ⟨hi, hj, _⟩ := live_spec ha
  have hb : shift (width w) a < blocks (width w) := by
    simpa [shift, ha] using (addr_spec (rot_lt hi) hj).1
  obtain ⟨x, hx, _, h, hl⟩ := p.cover (node (shift (width w) a) 6)
    (by unfold node; omega) (by unfold node; omega)
  rw [link, node_div (by decide), node_mod (by decide)] at hl
  have hl : (x % 8 = 1 ∨ x % 8 = 4) ∧
      (if x % 8 = 4 then x / 8 else shift (width w) (x / 8)) = shift (width w) a := by
    simpa [wire] using hl
  have hvx := p.vote_eq hx hl.1 (by omega)
  by_cases he : x % 8 = 4
  · have hs : x / 8 = shift (width w) a := by simpa [he] using hl.2
    rw [← hs, hvx]; simp [he]
  · have hs : shift (width w) (x / 8) = shift (width w) a := by simpa [he] using hl.2
    rw [shift_inj _ hs, hv] at hvx
    simp [he] at hvx

private theorem column {i j : ℕ} (hi : i < width w) (hj : j < width w) :
    p.vote (addr (width w) i j) = p.vote (addr (width w) 0 j) := by
  apply rot_const (width w) (fun k => p.vote (addr (width w) k j)) _ i hi
  intro k hk h
  simpa only [shift_addr hk hj] using p.implies (live_addr hk hj) h

private theorem reads {i : ℕ} (hi : i < width w) :
    ∃ j < width w, literal w i j (p.vote (addr (width w) 0 j)) = true := by
  have hz : 0 < width w := by unfold width; omega
  obtain ⟨hb, hr, hc, _⟩ := addr_spec hi hz
  obtain ⟨x, hx, _, h, hl⟩ := p.cover (node (addr (width w) i 0) 5)
    (by unfold node; omega) (by unfold node; omega)
  rw [link, node_div (by decide), node_mod (by decide)] at hl
  have hl : (x % 8 = 1 ∨ x % 8 = 4) ∧
      (live (width w) (x / 8) = true ∧ row (width w) (x / 8) = i) ∧
      literal w i (col (width w) (x / 8)) (decide (x % 8 = 4)) = true := by
    simpa [wire, clauseWire, live_addr hi hz, hr, hc] using hl
  obtain ⟨ht, ⟨ha, he⟩, hlit⟩ := hl
  obtain ⟨_, hj, ea⟩ := live_spec ha
  rw [he] at ea
  refine ⟨_, hj, ?_⟩
  rw [← p.column hi hj, ea, p.vote_eq hx ht (by omega)]
  exact hlit

end Play

-- A choice of truth values and of a witnessing column for every row.
private structure Plan (w : List Bool) where
  value : ℕ → Bool
  pick : ℕ → ℕ
  bound : ∀ i, pick i < width w
  sat : ∀ i, literal w i (pick i) (value (pick i)) = true

private theorem plan_exists {w : List Bool} (h : SAT w) : Nonempty (Plan w) := by
  obtain ⟨a, ha⟩ := h
  let v := fun j : ℕ => a[j]?.getD false
  have pick (i : ℕ) : ∃ j < width w, literal w i j (v j) = true := by
    cases he : (decodeCNF w)[i]? with
    | none => exact ⟨0, by unfold width; omega, by simp [literal, he]⟩
    | some c =>
      have hc := List.mem_of_getElem? he
      obtain ⟨j, b, hj, hb⟩ := ha c hc
      have hl := length_le_of_mem_decodeAux w [] c hc
      have hk := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_nil, zero_add] at hl
      exact ⟨j, by unfold width; omega, by simp [literal, he, v, hb, hj]⟩
  choose f hf hs using pick
  exact ⟨⟨v, f, hf, hs⟩⟩

namespace Plan
variable {w : List Bool} (p : Plan w)

-- Exchange the clause test with the chosen column. The two players for
-- an implication move together, and only the false columns rotate.
private def swapCol (i : ℕ) := Equiv.swap 0 (p.pick i)

private def clauseDest (b : ℕ) :=
  let n := width w
  if live n b then addr n (row n b) (p.swapCol (row n b) (col n b)) else b

private def truth (b : ℕ) := p.value (col (width w) b)

private def impDest (b : ℕ) := if p.truth b then b else shift (width w) b

private theorem swap_lt {i j : ℕ} (hj : j < width w) : p.swapCol i j < width w := by
  have := p.bound i
  rw [swapCol, Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem clause_addr {i j : ℕ} (hi : i < width w) (hj : j < width w) :
    p.clauseDest (addr (width w) i j) = addr (width w) i (p.swapCol i j) := by
  obtain ⟨_, hr, hc, _⟩ := addr_spec hi hj
  simp [clauseDest, live_addr hi hj, hr, hc]

private theorem clause_inj : Function.Injective p.clauseDest := by
  have inv : Function.LeftInverse p.clauseDest p.clauseDest := by
    intro b
    by_cases h : live (width w) b = true
    · obtain ⟨hi, hj, he⟩ := live_spec h
      rw [← he, p.clause_addr hi hj, p.clause_addr hi (p.swap_lt hj)]
      simp [swapCol]
    · simp [clauseDest, h]
  exact inv.injective

private theorem clause_prop {a : ℕ} (ha : a < blocks (width w)) :
    p.clauseDest a < blocks (width w) ∧ depth (p.clauseDest a) = depth a ∧
      clauseWire w a (p.clauseDest a) (p.truth a) = true := by
  by_cases h : live (width w) a = true
  · obtain ⟨hi, hj, he⟩ := live_spec h
    obtain ⟨_, _, _, hd⟩ := addr_spec hi hj
    obtain ⟨hb, hr, hc, hd'⟩ := addr_spec hi (p.swap_lt (i := row (width w) a) hj)
    have hv := live_addr hi (p.swap_lt (i := row (width w) a) hj)
    rw [he] at hd
    simp only [clauseDest, h, ↓reduceIte, hb, hd', hd, clauseWire, hv, hr, hc, truth,
      true_and, decide_true, Bool.true_and, Bool.or_eq_true]
    by_cases e : p.swapCol (row (width w) a) (col (width w) a) = 0
    · have heq : col (width w) a = p.pick (row (width w) a) := by
        apply (p.swapCol (row (width w) a)).injective
        rw [e]; simp [swapCol]
      exact Or.inr (by rw [heq]; exact p.sat _)
    · exact Or.inl (by simp [e])
  · simp [clauseDest, h, ha, clauseWire]

private theorem imp_inj : Function.Injective p.impDest := by
  have aux (a : ℕ) : p.truth (p.impDest a) = p.truth a := by
    by_cases h : live (width w) a = true
    · obtain ⟨hi, hj, _⟩ := live_spec h
      have hc := (addr_spec (rot_lt hi) hj).2.2.1
      unfold impDest
      split
      · rfl
      · simp [truth, shift, h, hc]
    · simp [impDest, shift, h]
  intro a b he
  have ht := (aux a).symm.trans ((congrArg p.truth he).trans (aux b))
  unfold impDest at he
  rw [ht] at he
  split at he
  · exact he
  · exact shift_inj _ he

private theorem imp_prop {a : ℕ} (ha : a < blocks (width w)) :
    p.impDest a < blocks (width w) ∧ depth (p.impDest a) = depth a := by
  unfold impDest
  split
  · exact ⟨ha, rfl⟩
  by_cases h : live (width w) a = true
  · obtain ⟨hi, hj, he⟩ := live_spec h
    obtain ⟨hb, _, _, hd⟩ := addr_spec (rot_lt hi) hj
    have hda := (addr_spec hi hj).2.2.2
    rw [he] at hda
    simp [shift, h, hb, hd, hda]
  · simp [shift, h, ha]

private def dest (t b : ℕ) :=
  if t = 5 then p.clauseDest b else if t = 6 ∨ t = 7 then p.impDest b else b

private def seat (x : ℕ) := node (p.dest (x % 8) (x / 8)) (x % 8)

private theorem seat_node (b t : ℕ) (ht : t < 8) : p.seat (node b t) = node (p.dest t b) t := by
  rw [seat, node_div ht, node_mod ht]

private theorem seat_perm :
    ((List.range (8 * blocks (width w))).map p.seat).Perm (List.range (8 * blocks (width w))) := by
  have inj (t : ℕ) : Function.Injective (p.dest t) := by
    intro a b he
    unfold dest at he
    split at he
    · exact p.clause_inj he
    split at he
    · exact p.imp_inj he
    · exact he
  have hs : Function.Injective p.seat := by
    intro a b he
    unfold seat node at he
    have ht : a % 8 = b % 8 := by omega
    rw [ht] at he
    have hh : a / 8 = b / 8 := inj (b % 8) (by omega)
    omega
  apply List.Subperm.perm_of_length_le _ (by simp)
  apply List.Nodup.subperm (List.nodup_range.map hs)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hy ⊢
  have hb : y / 8 < blocks (width w) := by omega
  have hc := (p.clause_prop hb).1
  have hi := (p.imp_prop hb).1
  unfold seat dest node
  split_ifs <;> omega

end Plan

private theorem depth_node {b t : ℕ} (ht : t < 8) : depth (node b t) = depth b + depth t := by
  rw [node, mul_comm]; exact depth_join 3 b t ht

private theorem beats_node {w : List Bool} {a b t u : ℕ} (ha : a < blocks (width w))
    (hb : b < blocks (width w)) (ht : t < 8) (hu : u < 8)
    (hd : depth b + depth u = depth a + depth t + 1) (hw : wire w a t b u = true) :
    (node a t, node b u) ∈ (game w).2.1 := by
  apply mem_matrix.mpr
  refine ⟨by unfold node; omega, by unfold node; omega, ?_⟩
  rw [wins, Bool.or_eq_true]
  left
  rw [up, link, node_div ht, node_mod ht, node_div hu, node_mod hu, hw, depth_node ht,
    depth_node hu, hd]
  simp

private theorem win_eight (i : BalancedKnockoutTournamentFixingInstance) {a b c d e f g h : ℕ}
    (ab : (a, b) ∈ i.2.1) (cd : (c, d) ∈ i.2.1) (ac : (a, c) ∈ i.2.1)
    (ef : (e, f) ∈ i.2.1) (gh : (g, h) ∈ i.2.1) (eg : (e, g) ∈ i.2.1)
    (ae : (a, e) ∈ i.2.1) : CanWin i 3 [a, b, c, d, e, f, g, h] a := by
  refine ⟨_, List.Perm.refl _, ?_⟩
  have ht (x y : ℕ) : List.take 1 [x, y] = [x] := rfl
  simp [knockoutWinner, List.take_succ_cons, List.drop_succ_cons, ht, ab, cd, ac, ef, gh, eg, ae]

private theorem swap_perm (a b : ℕ) (m l : List ℕ) :
    (a :: (m ++ b :: l)).Perm (b :: (m ++ a :: l)) :=
  (List.Perm.cons a List.perm_middle).trans
    ((List.Perm.swap b a _).trans (List.Perm.cons b List.perm_middle.symm))

namespace Plan
variable {w : List Bool} (p : Plan w)

private theorem seats (b : ℕ) :
    (List.range' (8 * b) 8).map p.seat = [node b 0, node b 1, node b 2, node b 3, node b 4,
      node (p.clauseDest b) 5, node (p.impDest b) 6, node (p.impDest b) 7] := by
  change [p.seat (node b 0), p.seat (node b 1), p.seat (node b 2), p.seat (node b 3),
    p.seat (node b 4), p.seat (node b 5), p.seat (node b 6), p.seat (node b 7)] = _
  simp only [seat_node _ _ _ (by decide : 0 < 8), seat_node _ _ _ (by decide : 1 < 8),
    seat_node _ _ _ (by decide : 2 < 8), seat_node _ _ _ (by decide : 3 < 8),
    seat_node _ _ _ (by decide : 4 < 8), seat_node _ _ _ (by decide : 5 < 8),
    seat_node _ _ _ (by decide : 6 < 8), seat_node _ _ _ (by decide : 7 < 8)]
  rfl

private theorem win_block {b : ℕ} (hb : b < blocks (width w)) :
    CanWin (game w) 3 ((List.range' (8 * b) 8).map p.seat) (node b 0) := by
  obtain ⟨hc, ec, hv⟩ := p.clause_prop hb
  obtain ⟨hi, ei⟩ := p.imp_prop hb
  have edge {t u : ℕ} (ht : t < 8) (hu : u < 8) (hd : depth u = depth t + 1)
      (hw : wire w b t b u = true) : (node b t, node b u) ∈ (game w).2.1 :=
    beats_node hb hb ht hu (by rw [hd, add_assoc]) hw
  have h01 := edge (t := 0) (u := 1) (by decide) (by decide) rfl (by simp [wire])
  have h02 := edge (t := 0) (u := 2) (by decide) (by decide) rfl (by simp [wire])
  have h04 := edge (t := 0) (u := 4) (by decide) (by decide) rfl (by simp [wire])
  have h23 := edge (t := 2) (u := 3) (by decide) (by decide) rfl (by simp [wire])
  have h67 := beats_node (t := 6) (u := 7) hi hi (by decide) (by decide) rfl (by simp [wire])
  rw [seats]
  cases e : p.truth b with
  | true =>
    rw [e] at hv
    refine win_eight _ h01 h23 h02 ?_ h67 ?_ h04
    · exact beats_node hb hc (by decide) (by decide) (by rw [ec]; rfl) (by simp [wire, hv])
    · exact beats_node hb hi (by decide) (by decide) (by rw [ei]; rfl) (by simp [wire, impDest, e])
  | false =>
    rw [e] at hv
    refine CanWin.perm _ (win_eight _ h04 h23 h02 ?_ h67 ?_ h01)
      (.cons _ (swap_perm _ _ [node b 2, node b 3] [node (p.clauseDest b) 5,
        node (p.impDest b) 6, node (p.impDest b) 7]))
    · exact beats_node hb hc (by decide) (by decide) (by rw [ec]; rfl) (by simp [wire, hv])
    · exact beats_node hb hi (by decide) (by decide) (by rw [ei]; rfl) (by simp [wire, impDest, e])

-- An aligned interval of blocks can elect the anchor of its first block.
private theorem win_blocks (r k : ℕ) (hk : k * 2 ^ r + 2 ^ r ≤ blocks (width w)) :
    CanWin (game w) (r + 3) ((List.range' (8 * (k * 2 ^ r)) (8 * 2 ^ r)).map p.seat)
      (node (k * 2 ^ r) 0) := by
  induction r generalizing k with
  | zero =>
    simp only [pow_zero, mul_one] at hk ⊢
    exact p.win_block hk
  | succ r ih =>
    have e₀ : 2 * k * 2 ^ r = k * 2 ^ (r + 1) := by ring
    have e₁ : (2 * k + 1) * 2 ^ r = k * 2 ^ (r + 1) + 2 ^ r := by ring
    have he : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, mul_two]
    have hz := Nat.two_pow_pos r
    have h₀ := ih (2 * k) (by rw [e₀]; omega)
    have h₁ := ih (2 * k + 1) (by rw [e₁]; omega)
    rw [e₀] at h₀
    rw [e₁] at h₁
    refine canWin_of_halves _ ?_ ?_ h₀ h₁ ?_
    · have hh := List.range'_append (s := 8 * (k * 2 ^ (r + 1))) (step := 1)
        (m := 8 * 2 ^ r) (n := 8 * 2 ^ r)
      rw [one_mul] at hh
      rw [← List.map_append, Nat.mul_add 8, hh, ← mul_add, ← he]
    · simp [pow_add, mul_comm]
    · refine beats_node (by omega) (by omega) (by decide) (by decide) ?_ (by simp [wire])
      have h0 := depth_join r (2 * k) 0 hz
      have h1 := depth_join r (2 * k + 1) 0 hz
      rw [e₀, add_zero, depth_even, depth_zero, add_zero] at h0
      rw [e₁, add_zero, depth_odd, depth_zero, add_zero] at h1
      rw [h0, h1, depth_zero, add_zero, add_zero]

end Plan

private theorem complete (w : List Bool) (h : SAT w) :
    BalancedKnockoutTournamentFixingFeasible (game w) := by
  obtain ⟨p⟩ := plan_exists h
  have he : 2 ^ (bits (width w) + bits (width w)) = blocks (width w) := by rw [pow_add]; rfl
  have hw := p.win_blocks (bits (width w) + bits (width w)) 0 (by simp [he])
  rw [zero_mul, mul_zero, he, ← List.range_eq_range'] at hw
  rw [feasible_iff_canWin]
  change CanWin (game w) (rounds (width w)) (List.range (2 ^ rounds (width w))) 0
  rw [size_game]
  exact hw.perm _ p.seat_perm

private theorem clause_count (w : List Bool) (cur : Clause) :
    (decodeAux w cur).length ≤ w.length := by
  induction w, cur using decodeAux.induct with
  | case1 r cur ih | case2 r cur ih | case3 _ r cur ih =>
    rw [decodeAux]; simp only [List.length_cons]; omega
  | case4 r cur h1 h2 h3 => simp [decodeAux.eq_4 r cur h1 h2 h3]

private theorem sound (w : List Bool) (h : BalancedKnockoutTournamentFixingFeasible (game w)) :
    SAT w := by
  obtain ⟨p⟩ := play_of_game h
  let v := fun j => p.vote (addr (width w) 0 j)
  refine ⟨(List.range (width w)).map v, fun c hc => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have hcl : (decodeCNF w).length ≤ w.length := clause_count w []
  obtain ⟨j, hj, hl⟩ := p.reads (i := i) (by unfold width; omega)
  refine ⟨j, v j, ?_, ?_⟩
  · simpa [literal, hi, v] using hl
  · rw [List.getElem?_map, List.getElem?_range hj]; rfl

section Polynomial

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

variable {α : Type} [BitstringEncoding α] {x y : α → ℕ} {b c : α → Bool}

private theorem rawEq (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => decide (x a = y a)) := (hx.pair hy).comp PolyRaw.natEq

private theorem rawLt (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => decide (x a < y a)) := (hx.pair hy).comp PolyRaw.natLt

private theorem rawMod (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => x a % y a) := (hx.pair hy).comp BinaryNatArith.natMod_raw

private theorem rawAnd (hb : PolyRaw b) (hc : PolyRaw c) :
    PolyRaw (fun a => b a && c a) := PolyRaw.boolOp (· && ·) hb hc

private theorem rawOr (hb : PolyRaw b) (hc : PolyRaw c) :
    PolyRaw (fun a => b a || c a) := PolyRaw.boolOp (· || ·) hb hc

private theorem rawNot (hb : PolyRaw b) : PolyRaw (fun a => !b a) :=
  PolyRaw.boolOp (fun u _ => !u) hb hb

private theorem rawSize : PolyRaw (fun n : ℕ => n.size) := by
  have he : PolyRaw (fun n : ℕ => encodeNat n) := PolyRaw.of_nat polyEncode
  exact (he.comp PolyRaw.length).congr fun n => BinaryNatEncoding.length_encodeNat n

private theorem rawDepth : PolyRaw depth := by
  have he : PolyRaw (fun n : ℕ => encodeNat n) := PolyRaw.of_nat polyEncode
  have hf : PolyRaw (fun w : List Bool => w.filter id) := by
    refine (PolyRaw.of_bits (polyScan (fun (_ : Unit) b => ((), if b then [true] else []))
      (fun _ => []) ())).congr ?_
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [scan, ih]
  exact (he.comp hf).comp PolyRaw.length

private theorem rawPower : PolyRaw (fun n : ℕ => 2 ^ n.size) := by
  refine ⟨_, polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => [true]) (), ?_⟩
  intro n
  have h (w : List Bool) : scan (fun (_ : Unit) _ => ((), [false])) (fun _ => [true]) () w =
      List.replicate w.length false ++ [true] := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, ih, List.replicate_succ]
  rw [h, BinaryNatEncoding.length_bitEncode, PolyRaw.encode_nat, Karp.Emit3.encodeNat_two_pow]

private def pairs (w : List Bool) :=
  (scan (fun q b => (!q, if q then [b] else [])) (fun _ => []) true w).zip
    (scan (fun q b => (!q, if q then [b] else [])) (fun _ => []) false w)

private theorem rawPairs : PolyRaw pairs :=
  ((PolyRaw.of_bits (polyScan (fun q b => (!q, if q then [b] else [])) (fun _ => []) true)).pair
    (PolyRaw.of_bits (polyScan (fun q b => (!q, if q then [b] else [])) (fun _ => []) false))).comp
    PolyRaw.zip

private theorem pairs_cons (a b : Bool) (r : List Bool) :
    pairs (a :: b :: r) = (a, b) :: pairs r := rfl

-- The counters are the remaining row and one-based column. The flags give
-- the desired sign, whether the row has ended and whether the slot matched.
private abbrev Cursor := (ℕ × ℕ) × Bool × Bool × Bool

private def advance (s : Cursor) (z : Bool × Bool) : Cursor :=
  if s.2.2.1 then s
  else if !z.1 && !z.2 then
    if decide (s.1.1 = 0) then (s.1, s.2.1, true, s.2.2.2)
    else ((s.1.1 - 1, s.1.2), s.2)
  else if decide (s.1.1 = 0) then
    ((s.1.1, s.1.2 - 1), s.2.1, false,
      if decide (s.1.2 = 1) then z.1 && (z.2 ^^ s.2.1) else s.2.2.2)
  else s

private def cursor (i j : ℕ) (v : Bool) (cur : Clause) : Cursor :=
  ((i, if i = 0 then j + 1 - cur.length else j + 1), v, false,
    decide (i = 0) && decide (cur.reverse[j]? = some (some v)))

private def result (s : Cursor) := !s.2.2.1 || s.2.2.2

private theorem finished (r : List (Bool × Bool)) (s : Cursor) (h : s.2.2.1 = true) :
    r.foldl advance s = s := by
  induction r with
  | nil => rfl
  | cons z r ih => rw [List.foldl_cons, show advance s z = s by simp [advance, h], ih]

private theorem advance_slot (i j : ℕ) (v : Bool) (cur : Clause) (a b : Bool)
    (hab : a = true ∨ b = true) :
    advance (cursor i j v cur) (a, b) =
      cursor i j v ((if a then some (!b) else none) :: cur) := by
  have he : (!a && !b) = false := by rcases hab with h | h <;> simp [h]
  by_cases hi : i = 0
  · subst i
    have hj : j + 1 - (cur.length + 1) = j + 1 - cur.length - 1 := by omega
    simp only [advance, cursor, he, Bool.false_eq_true, decide_true, Bool.true_and, ↓reduceIte,
      List.length_cons, hj, List.reverse_cons]
    rcases lt_trichotomy j cur.length with h | h | h
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [show j + 1 - cur.length ≠ 1 by omega]
    · subst j
      rw [List.getElem?_append_right (by simp : cur.reverse.length ≤ cur.length)]
      cases a <;> cases b <;> cases v <;> simp
    · rw [List.getElem?_eq_none_iff.mpr (by simp; omega : cur.reverse.length ≤ j),
        List.getElem?_eq_none_iff.mpr (by simp; omega)]
      simp [show j + 1 - cur.length ≠ 1 by omega]
  · simp [advance, cursor, he, hi]

private theorem read_literal (w : List Bool) (cur : Clause) (i j : ℕ) (v : Bool) :
    result ((pairs w).foldl advance (cursor i j v cur)) =
      match (decodeAux w cur)[i]? with
      | none => true
      | some c => decide (c[j]? = some (some v)) := by
  induction w, cur using decodeAux.induct generalizing i with
  | case1 r cur ih =>
    rw [pairs_cons, List.foldl_cons, decodeAux]
    cases i with
    | zero => rw [finished _ _ (by simp [advance, cursor])]; simp [advance, result, cursor]
    | succ i =>
      have he : advance (cursor (i + 1) j v cur) (false, false) = cursor i j v [] := by
        simp [advance, cursor]
      rw [he, ih, List.getElem?_cons_succ]
  | case2 r cur ih =>
    rw [pairs_cons, List.foldl_cons, advance_slot _ _ _ _ _ _ (Or.inr rfl), decodeAux]
    exact ih i
  | case3 b r cur ih =>
    rw [pairs_cons, List.foldl_cons, advance_slot _ _ _ _ _ _ (Or.inl rfl), decodeAux]
    exact ih i
  | case4 r cur h1 h2 h3 =>
    rw [decodeAux.eq_4 r cur h1 h2 h3]
    have hp : pairs r = [] := by
      rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
      · rfl
      · rfl
      · cases a <;> cases b <;> grind
    rw [hp]; simp [result, cursor]

private theorem rawAdvance : PolyRaw (fun z : Cursor × Bool × Bool => advance z.1 z.2) := by
  have hs : PolyRaw (fun z : Cursor × Bool × Bool => z.1) := PolyRaw.fst
  have hi := hs.comp PolyRaw.fst
  have hj := hi.comp PolyRaw.snd
  have hu := hi.comp PolyRaw.fst
  have hv := (hs.comp PolyRaw.snd).comp PolyRaw.fst
  have hd := (hs.comp PolyRaw.snd).comp PolyRaw.snd
  have ha : PolyRaw (fun z : Cursor × Bool × Bool => z.2.1) := PolyRaw.snd_fst
  have hb : PolyRaw (fun z : Cursor × Bool × Bool => z.2.2) := PolyRaw.snd_snd
  have hz := rawEq hu (PolyRaw.const 0)
  have he := rawAnd (rawNot ha) (rawNot hb)
  have hn := hd.comp PolyRaw.snd
  have hl := (rawEq hj (PolyRaw.const 1)).ite (rawAnd ha (PolyRaw.boolOp (· ^^ ·) hb hv)) hn
  exact (hd.comp PolyRaw.fst).ite hs (he.ite
    (hz.ite (hi.pair (hv.pair ((PolyRaw.const true).pair hn)))
      (((hu.natSub (PolyRaw.const 1)).pair hj).pair (hs.comp PolyRaw.snd)))
    (hz.ite ((hu.pair (hj.natSub (PolyRaw.const 1))).pair
      (hv.pair ((PolyRaw.const false).pair hl))) hs))

private theorem advance_le (s : Cursor) (z : Bool × Bool) :
    (bitEncode (advance s z)).length ≤ (bitEncode s).length := by
  have hi : (advance s z).1.1 ≤ s.1.1 ∧ (advance s z).1.2 ≤ s.1.2 := by
    unfold advance; split_ifs <;> simp
  have hx := Nat.size_le_size hi.1
  have hy := Nat.size_le_size hi.2
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_bool,
    List.length_cons, List.length_nil, BinaryNatEncoding.length_bitEncode]
  omega

private theorem rawFold : PolyRaw (fun p : Cursor × List (Bool × Bool) =>
    p.2.foldl advance p.1) := by
  have le (s : Cursor) (l : List (Bool × Bool)) :
      (bitEncode (l.foldl advance s)).length ≤ (bitEncode s).length := by
    induction l generalizing s with
    | nil => exact le_rfl
    | cons z l ih => exact (ih _).trans (advance_le s z)
  apply PolyRaw.foldl rawAdvance Polynomial.X
  intro s l
  apply (le s l).trans
  rw [Polynomial.eval_X, PolyRaw.encode_pair s l, List.length_append, length_delimit]; omega

private theorem rawLiteral {w : α → List Bool} {i j : α → ℕ} {v : α → Bool}
    (hw : PolyRaw w) (hi : PolyRaw i) (hj : PolyRaw j) (hv : PolyRaw v) :
    PolyRaw (fun a => literal (w a) (i a) (j a) (v a)) := by
  have hinit : PolyRaw (fun a => cursor (i a) (j a) (v a) []) := by
    refine ((hi.pair (hj.comp PolyRaw.succ)).pair
      (hv.pair (PolyRaw.const (false, false)))).congr ?_
    intro a; simp [cursor]
  have h := ((hinit.pair (hw.comp rawPairs)).comp rawFold).comp PolyRaw.snd_snd
  refine (rawOr (rawNot (h.comp PolyRaw.fst)) (h.comp PolyRaw.snd)).congr ?_
  intro a
  exact read_literal (w a) [] (i a) (j a) (v a)

private theorem rawRadix (hx : PolyRaw x) : PolyRaw (fun a => radix (x a)) :=
  (hx.natMul hx).comp rawPower

private theorem rawRow (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => row (x a) (y a)) := rawMod (rawMod hy (rawRadix hx)) hx

private theorem rawCol (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => col (x a) (y a)) := (rawMod hy (rawRadix hx)).natDiv hx

private theorem rawAddr {z : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw (fun a => addr (x a) (y a) (z a)) := by
  have hk := hy.natAdd (hx.natMul hz)
  have hr := rawRadix hx
  exact (((hr.natSub (PolyRaw.const 1)).natSub hk).natMul hr).natAdd hk

private theorem rawLive (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => live (x a) (y a)) := by
  have hr := rawRow hx hy
  have hc := rawCol hx hy
  exact rawAnd (rawAnd (rawLt hr hx) (rawLt hc hx)) (rawEq (rawAddr hx hr hc) hy)

private theorem rawShift (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => shift (x a) (y a)) := by
  have hr := (rawRow hx hy).comp PolyRaw.succ
  have hrot : PolyRaw (fun a => rot (x a) (row (x a) (y a))) := by
    exact ((rawLt hr hx).ite hr (PolyRaw.const 0)).congr fun a => by simp [rot]
  exact (rawLive hx hy).ite (rawAddr hx hrot (rawCol hx hy)) hy

variable {w : α → List Bool}

private theorem rawWidth (hw : PolyRaw w) : PolyRaw (fun a => width (w a)) :=
  (hw.comp PolyRaw.length).comp PolyRaw.succ

private theorem rawClause (hw : PolyRaw w) (hx : PolyRaw x) (hy : PolyRaw y) (hb : PolyRaw b) :
    PolyRaw (fun a => clauseWire (w a) (x a) (y a) (b a)) := by
  have hn := rawWidth hw
  have hr := rawRow hn hy
  exact (rawLive hn hy).ite
    (rawAnd (rawAnd (rawLive hn hx) (rawEq (rawRow hn hx) hr))
      (rawOr (rawNot (rawEq (rawCol hn hy) (PolyRaw.const 0)))
        (rawLiteral hw hr (rawCol hn hx) hb))) (rawEq hx hy)

private theorem rawWire {t u : α → ℕ} (hw : PolyRaw w) (hx : PolyRaw x) (ht : PolyRaw t)
    (hy : PolyRaw y) (hu : PolyRaw u) :
    PolyRaw (fun a => wire (w a) (x a) (t a) (y a) (u a)) := by
  have et (k : ℕ) := rawEq ht (PolyRaw.const k)
  have eu (k : ℕ) := rawEq hu (PolyRaw.const k)
  have eq := rawEq hx hy
  have hd : PolyRaw (fun a => if t a = 4 then x a else shift (width (w a)) (x a)) := by
    exact ((et 4).ite hx (rawShift (rawWidth hw) hx)).congr fun a => by simp
  have h₀ := rawAnd (et 0) (rawOr (eu 0) (rawAnd eq (rawOr (rawOr (eu 1) (eu 2)) (eu 4))))
  have h₂ := rawAnd (rawAnd (et 2) eq) (eu 3)
  have h₆ := rawAnd (rawAnd (et 6) eq) (eu 7)
  have h₅ := rawAnd (eu 5) (rawClause hw hx hy (et 4))
  exact rawOr (rawOr (rawOr h₀ h₂) h₆)
    (rawAnd (rawOr (et 1) (et 4)) (rawOr h₅ (rawAnd (eu 6) (rawEq hd hy))))

private theorem rawUp (hw : PolyRaw w) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => up (w a) (x a) (y a)) := by
  have h := PolyRaw.const (α := α) 8
  exact rawAnd (rawEq (hy.comp rawDepth) ((hx.comp rawDepth).comp PolyRaw.succ))
    (rawWire hw (hx.natDiv h) (rawMod hx h) (hy.natDiv h) (rawMod hy h))

private theorem rawWins (hw : PolyRaw w) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => wins (w a) (x a) (y a)) := by
  have dx := hx.comp rawDepth
  have dy := hy.comp rawDepth
  exact rawOr (rawUp hw hx hy) (rawAnd (rawNot (rawUp hw hy hx))
    (rawOr (rawLt dy dx) (rawAnd (rawEq dy dx) (rawLt hx hy))))

private theorem power_le (n : ℕ) (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have hs := Nat.size_pos.mpr hn
  have h := Nat.lt_size.mp (show n.size - 1 < n.size by omega)
  calc
    2 ^ n.size = 2 * 2 ^ (n.size - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
    _ ≤ _ := by omega

private theorem rawRange : PolyRaw (fun w : List Bool => List.range (8 * blocks (width w))) := by
  have hw : PolyRaw (fun w : List Bool => w) := PolyRaw.id
  have hr := rawRadix (rawWidth hw)
  refine ((PolyRaw.const 8).natMul (hr.natMul hr)).range
    (8 * (2 * ((Polynomial.X + 1) * (Polynomial.X + 1))) ^ 2) ?_
  intro w
  have hn : width w ≤ (bitEncode w).length + 1 := Nat.succ_le_succ (PolyRaw.length_le_encode_list w)
  have h : radix (width w) ≤ 2 * (((bitEncode w).length + 1) * ((bitEncode w).length + 1)) :=
    (power_le _ (by unfold width; positivity)).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn))
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

private theorem rawMatrix : PolyRaw (fun w : List Bool => matrix w (8 * blocks (width w))) := by
  refine PolyRaw.listFlatMap (h := fun w => List.range (8 * blocks (width w)))
    (f := fun w x => (List.range (8 * blocks (width w))).flatMap fun y =>
      if wins w x y then [(x, y)] else []) rawRange ?_
  have hw : PolyRaw (fun a : List Bool × ℕ => a.1) := PolyRaw.fst
  refine PolyRaw.listFlatMap (h := fun a : List Bool × ℕ => List.range (8 * blocks (width a.1)))
    (f := fun a y => if wins a.1 a.2 y then [(a.2, y)] else []) (hw.comp rawRange) ?_
  have hz : PolyRaw (fun a : (List Bool × ℕ) × ℕ => a.1) := PolyRaw.fst
  have hx := hz.comp PolyRaw.snd
  exact (rawWins (hz.comp hw) hx PolyRaw.snd).ite (hx.pair PolyRaw.snd).singleton PolyRaw.nil

private theorem polyGame : PolyRaw game := by
  have hn := rawWidth (PolyRaw.id (α := List Bool))
  have hk := (hn.natMul hn).comp rawSize
  exact ((hk.natAdd hk).natAdd (PolyRaw.const 3)).pair (rawMatrix.pair (PolyRaw.const 0))

end Polynomial

private theorem denseSatDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.DenseSAT.denseSatDec
      balancedKnockoutTournamentFixingDec := by
  refine ⟨fun w => bitEncode (game w), polyGame.isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun w => ?_⟩
  simp only [denseSatDec, balancedKnockoutTournamentFixingDec, bitDecode_bitEncode]
  exact decide_eq_decide.mpr ⟨fun h => ⟨game_wf w, complete w h⟩, fun h => sound w h.2⟩

/-- **SAT reduces to TOURNAMENT FIXING (balanced knockout tournaments).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Aziz, Gaspers, Mackenzie, Mattei, Stursberg and Walsh
(2014), Theorem 1. -/
public theorem satDec_polyManyOneRed_balancedKnockoutTournamentFixing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec balancedKnockoutTournamentFixingDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP) denseSatDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixing

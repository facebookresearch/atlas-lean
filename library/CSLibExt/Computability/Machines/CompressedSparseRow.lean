/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.List.OfFn

import Mathlib.Data.BitVec
import Mathlib.Data.List.TakeDrop

/-!
# Compressed sparse rows for a directed multigraph

A row lists the target and natural weight of each outgoing arc in order. Repeated entries
are separate arcs. For unweighted graphs one can use weight one throughout.
-/

@[expose] public section

namespace Cslib.Computability.Machines.WordRAM.CSR

variable {n : ℕ} (G : Fin n → List (Fin n × ℕ))

/-- The number of arcs in rows strictly before position `i`. -/
def offset (i : Fin (n + 1)) : ℕ :=
  ((List.ofFn G).take i.val).flatten.length

/-- The compressed-sparse-row encoding of a directed multigraph with vertices `Fin n`.
It stores the vertex count, all `n + 1` offsets in order, and one target and weight per
arc, including parallel copies. These are unsigned word values. The scan below requires
that each value fit the chosen width and the memory hold the whole encoding.

Source: T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, "Introduction to Algorithms",
3rd ed., MIT Press, 2009 (not read; unverified).

Source: R. E. Tarjan, "Data Structures and Network Algorithms", SIAM, 1983
(not read; unverified). -/
def words : List ℕ :=
  [n] ++ List.ofFn (offset G) ++
    (List.ofFn G).flatten.flatMap (fun a => [a.1.val, a.2])

/-- With `m` arc occurrences, the encoding has exactly `n + 2 + 2 * m` words. -/
theorem length_words : (words G).length = n + 2 + 2 * (List.ofFn G).flatten.length := by
  simp only [words, List.length_append, List.length_ofFn, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate_nat]
  omega

/-- Offsets start at zero, increase by the out-degree of each row, and end at the total
arc count. Equal consecutive offsets represent an empty row. -/
theorem offsets : offset G 0 = 0 ∧ Monotone (offset G) ∧
    offset G (Fin.last n) = (List.ofFn G).flatten.length ∧
    ∀ u : Fin n, offset G u.succ = offset G u.castSucc + (G u).length := by
  have next (u : Fin n) : offset G u.succ = offset G u.castSucc + (G u).length := by
    simp [offset, List.take_add_one, u.isLt]
  have last : offset G (Fin.last n) = (List.ofFn G).flatten.length := by
    rw [offset, List.take_of_length_le (by simp)]
  refine ⟨by simp [offset], ?_, last, next⟩
  exact Fin.monotone_iff_le_succ.mpr fun u => (next u).symm ▸ Nat.le_add_right _ _

/-- An arc slot lies in row `u` precisely when it has a unique index in that row. -/
theorem slot_iff (u : Fin n) (j : ℕ) :
    offset G u.castSucc ≤ j ∧ j < offset G u.succ ↔
      ∃! k : Fin (G u).length, j = offset G u.castSucc + k.val := by
  rw [(offsets G).2.2.2 u]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨⟨j - offset G u.castSucc, by omega⟩, by simp [Nat.add_sub_of_le ha], ?_⟩
    intro k hk
    apply Fin.ext
    simp [hk]
  · rintro ⟨k, rfl, _⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.isLt _⟩

/-- The header stores offset `i` immediately after the vertex count and the preceding offsets. -/
theorem get_offset (i : Fin (n + 1)) : (words G)[i.val + 1]? = some (offset G i) := by
  unfold words
  rw [List.getElem?_append_left (by simp), List.singleton_append,
    List.getElem?_cons_succ, List.getElem?_ofFn, dite_eq_left i.isLt]

/-- At each index of a row, the two words beginning at the corresponding pair address
are exactly that occurrence's target and weight. -/
theorem get_pair (u : Fin n) (k : ℕ) (hk : k < (G u).length) :
    let a := n + 2 + 2 * (offset G u.castSucc + k)
    (words G)[a]? = some (G u)[k].1.val ∧ (words G)[a + 1]? = some (G u)[k].2 := by
  have hrow : (List.ofFn G).flatten[offset G u.castSucc + k]? = some (G u)[k] := by
    have hs : (List.ofFn G).flatten = ((List.ofFn G).take u.val).flatten ++
        (G u ++ ((List.ofFn G).drop (u.val + 1)).flatten) := by
      conv => lhs; rw [← List.take_append_drop u.val (List.ofFn G)]
      rw [List.flatten_append, List.drop_eq_getElem_cons (by simp)]
      simp
    rw [hs, List.getElem?_append_right (by exact Nat.le_add_right _ _)]
    simp only [offset, Fin.val_castSucc, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hp (l : List (Fin n × ℕ)) (j : ℕ) (a : Fin n × ℕ) (ha : l[j]? = some a) :
      let z := l.flatMap (fun b => [b.1.val, b.2])
      z[2 * j]? = some a.1.val ∧ z[2 * j + 1]? = some a.2 := by
    induction l generalizing j with
    | nil => simp at ha
    | cons b l ih =>
      cases j with
      | zero => simp at ha; subst b; simp
      | succ j => simpa [Nat.mul_succ] using ih j (by simpa using ha)
  have hlen : ([n] ++ List.ofFn (offset G)).length = n + 2 := by simp
  dsimp only [words]
  rw [List.getElem?_append_right (by rw [hlen]; omega),
    List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
    Nat.add_assoc, Nat.add_sub_cancel_left]
  exact hp _ _ _ hrow

variable {w S : ℕ}

/-- The first literal supplies the query vertex. The remaining instructions load both
offsets and the vertex count, initialize a cursor and a countdown, and at each pass put
the next target and weight into registers 5 and 6. The guard is at position 12. -/
def program (u : ℕ) : List Instruction :=
  [.literal 0 u, .literal 4 1, .compute 0 .add 0 4, .load 1 0,
   .compute 0 .add 0 4, .load 2 0, .load 3 3, .compute 3 .add 3 4,
   .compute 3 .add 3 4, .compute 3 .add 3 1, .compute 3 .add 3 1, .compute 2 .sub 2 1,
   .branch 2 19 13, .load 5 3, .compute 3 .add 3 4, .load 6 3,
   .compute 3 .add 3 4, .compute 2 .sub 2 4, .branch 4 12 12]

/-- Execute exactly the first `t` instructions along the run, without requiring a halt at
that point. Fetching past the program or accessing an invalid cell fails. -/
def prefixRun (p : List Instruction) : ℕ → State w S → Option (State w S)
  | 0, s => some s
  | t + 1, s => do
    let i ← p[s.pc]?
    let s' ← step i s
    prefixRun p t s'

/-- Executing a prefix and then requiring an exact halt after the remaining steps agrees
with `WordRAM.runExact` for the total time. -/
theorem runExact_add (p : List Instruction) (t k : ℕ) (s : State w S) :
    runExact p (t + k) s = (prefixRun p t s).bind (runExact p k) := by
  induction t generalizing s with
  | zero => simp [prefixRun]
  | succ t ih => simp [Nat.succ_add, runExact_succ, prefixRun, ih, Option.bind_assoc]

private lemma prefixRun_add (p : List Instruction) (t k : ℕ) (s : State w S) :
    prefixRun p (t + k) s = (prefixRun p t s).bind (prefixRun p k) := by
  induction t generalizing s with
  | zero => simp [prefixRun]
  | succ t ih => simp [Nat.succ_add, prefixRun, ih, Option.bind_assoc]

private def readAt (mem : Fin S → BitVec w) (x : BitVec w) :=
  if h : x.toNat < S then some (mem ⟨x.toNat, h⟩) else none

private lemma load_eq (s : State w S) (d a : ℕ) :
    step (.load d a) s = (readAt s.mem (s.reg a)).map fun x =>
      {s with pc := s.pc + 1, reg := Function.update s.reg d x} := by
  simp only [step_load, readAt]
  split <;> rfl

private lemma loop (u ptr d : ℕ) (s : State w S) (hpc : s.pc = 12)
    (hc : s.reg 2 = BitVec.ofNat w (d + 1)) (hp : s.reg 3 = BitVec.ofNat w ptr)
    (ho : s.reg 4 = BitVec.ofNat w 1) (hd : d + 1 < 2 ^ w)
    (x y : BitVec w) (hx : readAt s.mem (BitVec.ofNat w ptr) = some x)
    (hy : readAt s.mem (BitVec.ofNat w (ptr + 1)) = some y) :
    ∃ r, prefixRun (program u) 7 s = some r ∧ r.pc = 12 ∧ r.mem = s.mem ∧
      r.reg 2 = BitVec.ofNat w d ∧ r.reg 3 = BitVec.ofNat w (ptr + 2) ∧
      r.reg 4 = BitVec.ofNat w 1 ∧ r.reg 5 = x ∧ r.reg 6 = y := by
  have hne : BitVec.ofNat w (d + 1) ≠ BitVec.ofNat w 0 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt hd] at hh
  have hnext : BitVec.ofNat w (d + 1) - BitVec.ofNat w 1 = BitVec.ofNat w d := by
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  simp [prefixRun, program, hpc, step_branch, step_compute, load_eq, Function.update,
    hc, hp, ho, hne, hx, hy, ← BitVec.ofNat_add, hnext]

private lemma setup (u n off d : ℕ) (mem : Fin S → BitVec w)
    (hn : readAt mem (BitVec.ofNat w 0) = some (BitVec.ofNat w n))
    (hl : readAt mem (BitVec.ofNat w (u + 1)) = some (BitVec.ofNat w off))
    (hr : readAt mem (BitVec.ofNat w (u + 2)) = some (BitVec.ofNat w (off + d))) :
    ∃ s, prefixRun (program u) 12 ⟨0, fun _ => 0, mem⟩ = some s ∧ s.pc = 12 ∧
      s.mem = mem ∧ s.reg 2 = BitVec.ofNat w d ∧
      s.reg 3 = BitVec.ofNat w (n + 2 + 2 * off) ∧ s.reg 4 = BitVec.ofNat w 1 := by
  have he : BitVec.ofNat w (off + d) - BitVec.ofNat w off = BitVec.ofNat w d := by
    rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_sub_cancel]
  rw [show n + 2 + 2 * off = n + 1 + 1 + off + off by omega]
  have reads : ∃ s, prefixRun (program u) 7 ⟨0, fun _ => 0, mem⟩ = some s ∧
      s.pc = 7 ∧ s.mem = mem ∧ s.reg 1 = BitVec.ofNat w off ∧
      s.reg 2 = BitVec.ofNat w (off + d) ∧ s.reg 3 = BitVec.ofNat w n ∧
      s.reg 4 = BitVec.ofNat w 1 := by
    simp [prefixRun, program, step_literal, step_compute, load_eq, Function.update, hn, hl, hr,
      ← BitVec.ofNat_add]
  obtain ⟨s, hs, hpc, hm, h1, h2, h3, h4⟩ := reads
  rw [prefixRun_add _ 7 5, hs]
  simp [prefixRun, program, step_compute, Function.update, hpc, hm, h1, h2, h3, h4,
    ← BitVec.ofNat_add, he]

/-- The word-RAM input at width `w`, indexed by the positions of the CSR sequence. -/
def input (w : ℕ) (a : Fin (words G).length) : BitVec w :=
  BitVec.ofNat w (words G)[a.val]

/-- If all stored numbers fit, the unsigned input words recover the encoding exactly. -/
theorem input_toNat (fit : ∀ x ∈ words G, x < 2 ^ w) (a : Fin (words G).length) :
    (input G w a).toNat = (words G)[a.val] :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (fit _ (List.getElem_mem a.isLt)))

/-- The initial state of `WordRAM.RunsIn` on the CSR input, with zero padding. -/
def initial (w S : ℕ) : State w S :=
  ⟨0, fun _ => 0, fun a => if h : a.val < (words G).length then input G w ⟨a.val, h⟩ else 0⟩

private lemma read_word (space : (words G).length ≤ S) (addr : S ≤ 2 ^ w)
    (fit : ∀ x ∈ words G, x < 2 ^ w) {i x : ℕ} (h : (words G)[i]? = some x) :
    readAt (initial G w S).mem (BitVec.ofNat w i) = some (BitVec.ofNat w x) ∧ x < 2 ^ w := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have hs := hi.trans_le space
  refine ⟨?_, fit _ (List.getElem_mem hi)⟩
  simp [readAt, initial, input, Nat.mod_eq_of_lt (hs.trans_le addr), hs, hi]

/-- When the encoding fits in addressable memory and every number fits a word, scanning
row `u` on the word RAM takes exactly `13 + 7 * (G u).length` steps. After each pass,
registers 5 and 6 hold the next target and weight in row order, including repeated arcs.
An empty row still takes the twelve setup instructions and one guard test. -/
theorem enumerate (width cells : ℕ → ℕ) (space : ∀ r, r ≤ cells r ∧ cells r ≤ 2 ^ width r)
    (fit : ∀ x ∈ words G, x < 2 ^ width (words G).length) (u : Fin n) :
    (∃ s, RunsIn (program u.val) width cells (input G (width (words G).length))
      (13 + 7 * (G u).length) s) ∧
    ∀ k (hk : k < (G u).length), ∃ s,
      prefixRun (program u.val) (12 + 7 * (k + 1))
        (initial G (width (words G).length) (cells (words G).length)) = some s ∧
      (s.reg 5).toNat = (G u)[k].1.val ∧ (s.reg 6).toNat = (G u)[k].2 := by
  let W := width (words G).length
  let S := cells (words G).length
  let start := initial G W S
  let b := offset G u.castSucc
  have read := @read_word n G W S (space _).1 (space _).2 fit
  have hn := (read (show (words G)[0]? = some n by rfl)).1
  have hl := (read (get_offset G u.castSucc)).1
  have hr := read (get_offset G u.succ)
  rw [(offsets G).2.2.2 u] at hr
  have inv (k : ℕ) (hk : k ≤ (G u).length) :
      ∃ s, prefixRun (program u.val) (12 + 7 * k) start = some s ∧
        s.pc = 12 ∧ s.mem = start.mem ∧
        s.reg 2 = BitVec.ofNat W ((G u).length - k) ∧
        s.reg 3 = BitVec.ofNat W (n + 2 + 2 * (b + k)) ∧ s.reg 4 = BitVec.ofNat W 1 ∧
        ∀ i (hi : i < (G u).length), k = i + 1 →
          (s.reg 5).toNat = (G u)[i].1.val ∧ (s.reg 6).toNat = (G u)[i].2 := by
    induction k with
    | zero =>
      obtain ⟨s, hs, hpc, hm, hc, hp, ho⟩ :=
        setup u.val n b (G u).length start.mem hn hl hr.1
      exact ⟨s, hs, hpc, hm, hc, hp, ho, by omega⟩
    | succ k ih =>
      obtain ⟨s, hs, hpc, hm, hc, hp, ho, _⟩ := ih (by omega)
      obtain ⟨hx, hy⟩ := get_pair G u k hk
      obtain ⟨ht, ht'⟩ := read hx
      obtain ⟨hw, hw'⟩ := read hy
      change readAt start.mem _ = _ at ht hw
      rw [← hm] at ht hw
      let d := (G u).length - (k + 1)
      have hd : (G u).length - k = d + 1 := by unfold d; omega
      rw [hd] at hc
      have bound : d + 1 < 2 ^ W := by
        have h : b + (G u).length < 2 ^ W := hr.2
        omega
      obtain ⟨r, hstep, rpc, rm, rc, rp, ro, rx, ry⟩ :=
        loop u.val _ d s hpc hc hp ho bound _ _ ht hw
      rw [show 12 + 7 * (k + 1) = 12 + 7 * k + 7 by omega, prefixRun_add, hs]
      rw [show n + 2 + 2 * (b + k) + 2 = n + 2 + 2 * (b + (k + 1)) by omega] at rp
      refine ⟨r, hstep, rpc, rm.trans hm, rc, rp, ro, ?_⟩
      rintro i hi he
      obtain rfl := Nat.succ.inj he
      rw [rx, ry, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht',
        Nat.mod_eq_of_lt hw']
      exact ⟨rfl, rfl⟩
  constructor
  · obtain ⟨s, hs, hpc, _, hc, _⟩ := inv (G u).length le_rfl
    rw [Nat.sub_self] at hc
    refine ⟨{s with pc := 19}, ?_⟩
    rw [runsIn_iff]
    refine ⟨space, ?_⟩
    change runExact _ _ start = _
    rw [show 13 + 7 * (G u).length = 12 + 7 * (G u).length + 1 by omega, runExact_add, hs]
    simp [runExact_succ, runExact_zero, program, hpc, hc, step_branch]
  · intro k hk
    obtain ⟨s, hs, _, _, _, _, _, hout⟩ := inv (k + 1) hk
    exact ⟨s, hs, hout k hk rfl⟩

end Cslib.Computability.Machines.WordRAM.CSR

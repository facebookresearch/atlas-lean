/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.MultiwordCounter

/-!
# Scanning a multiword counter for decrement and zero testing

For a stored counter at least as large as the initial borrow (zero or one), `scan` subtracts
that borrow and tests the result for zero. The scan keeps the original length, including
any high zero digits. Each digit takes eight word-RAM instructions after six for setup.
-/

@[expose] public section

namespace Cslib.Computability.Machines.WordRAM.MultiwordCounter

variable {w S : ℕ}

/-- Instructions for a scan with initial borrow `b`. Registers 0 and 1 are the length words,
2 is the address, 3 the borrow, 4 the running OR and 5 holds the literal one reduced to word
width. The entry branch tests the OR of the length words; the loop compares the incremented
address with just the low length word. -/
def scan (b : Bool) : List Instruction :=
  [.literal 2 0, .literal 3 b.toNat, .literal 4 0, .literal 5 1,
   .compute 6 .or 0 1, .branch 6 14 6,
   .load 6 2, .compute 7 .xor 6 3, .compute 3 .lt 6 3, .store 2 7,
   .compute 4 .or 4 7, .compute 2 .add 2 5, .compute 6 .eq 2 0, .branch 6 6 14]

private theorem digits_update {mem : Fin S → BitVec w} {i ℓ N : ℕ} {j : Fin S}
    (h : DigitsAt mem i ℓ N) (hj : j.val < i) (d : BitVec w) :
    DigitsAt (Function.update mem j d) i ℓ N := by
  induction ℓ generalizing i N with
  | zero => exact h
  | succ ℓ ih =>
    obtain ⟨hi, hd, ht⟩ := h
    exact ⟨hi, by rw [Function.update_of_ne (Fin.ne_of_val_ne hj.ne')]; exact hd,
      ih ht (by omega)⟩

private theorem round (b : Bool) (s : State w S) (t i : ℕ) (hi : i < S)
    (pc : s.pc = 6) (addr : (s.reg 2).toNat = i) (one : s.reg 5 = 1) :
    let x := s.mem ⟨i, hi⟩
    let d := x ^^^ s.reg 3
    ∃ u, runExact (scan b) (t + 8) s = runExact (scan b) t u ∧
      u.pc = (if (if s.reg 2 + 1 = s.reg 0 then (1 : BitVec w) else 0) = 0 then 6 else 14) ∧
      u.mem = Function.update s.mem ⟨i, hi⟩ d ∧ u.reg 0 = s.reg 0 ∧ u.reg 1 = s.reg 1 ∧
      u.reg 2 = s.reg 2 + 1 ∧ u.reg 3 = (if x.toNat < (s.reg 3).toNat then 1 else 0) ∧
      u.reg 4 = s.reg 4 ||| d ∧ u.reg 5 = 1 := by
  let x := s.mem ⟨i, hi⟩
  let d := x ^^^ s.reg 3
  let r := Function.update (Function.update (Function.update s.reg 6 x) 7 d) 3
    (if x.toNat < (s.reg 3).toNat then 1 else 0)
  have first : runExact (scan b) (t + 8) s =
      runExact (scan b) (t + 4) ⟨10, r, Function.update s.mem ⟨i, hi⟩ d⟩ := by
    rw [runExact_succ, pc, show (scan b)[6]? = some (.load 6 2) from rfl,
      Option.bind_some, step_load, addr, dite_eq_left hi, Option.bind_some]
    conv_lhs => simp only [pc, Nat.reduceAdd]
    rw [runExact_succ, show (scan b)[7]? = some (.compute 7 .xor 6 3) from rfl,
      Option.bind_some, step_compute, Op.eval_xor, Option.bind_some]
    rw [runExact_succ, show (scan b)[8]? = some (.compute 3 .lt 6 3) from rfl,
      Option.bind_some, step_compute, Op.eval_lt, Option.bind_some]
    rw [runExact_succ, show (scan b)[9]? = some (.store 2 7) from rfl,
      Option.bind_some, step_store]
    change (if h : (s.reg 2).toNat < S then some (State.mk 10 r
      (Function.update s.mem ⟨(s.reg 2).toNat, h⟩ d)) else none).bind _ = _
    rw [addr, dite_eq_left hi, Option.bind_some]
  rw [first]
  generalize hm : Function.update s.mem ⟨i, hi⟩ d = mem
  have rr : r 2 = s.reg 2 := rfl
  have rr' : r 5 = 1 := one
  have rr₀ : r 0 = s.reg 0 := rfl
  simp (disch := decide) only [scan, runExact_succ, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.bind_some, step_compute, step_branch, Nat.reduceAdd,
    Function.update_self, Function.update_of_ne, Op.eval_or, Op.eval_eq, Op.eval_add, rr, rr', rr₀]
  exact ⟨_, rfl, rfl, hm.symm, rfl, rfl, rfl, rfl, rfl, one⟩

private theorem borrow_digit {x c : BitVec w} {N : ℕ} (hw : 0 < w)
    (hc : c.toNat ≤ 1) (hx : x.toNat = (N + c.toNat) % 2) :
    let r : BitVec w := if x.toNat < c.toNat then 1 else 0
    (x ^^^ c).toNat = N % 2 ∧ r.toNat ≤ 1 ∧ (N + c.toNat) / 2 = N / 2 + r.toNat := by
  rw [BitVec.toNat_xor]
  rcases (show x.toNat = 0 ∨ x.toNat = 1 by omega) with h | h <;>
    rcases (show c.toNat = 0 ∨ c.toNat = 1 by omega) with h' | h' <;>
    simp [h, h', Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')] <;> omega

-- The unprocessed suffix holds the desired output suffix N plus the outstanding borrow.
-- The address may wrap to zero only on the final step of a full-array scan.
private theorem loop (b : Bool) (s : State w S) (i ℓ N : ℕ) (hs : S ≤ 2 ^ w)
    (hw : 0 < ℓ → 0 < w) (hℓ : i + ℓ ≤ S) (pc : s.pc = if ℓ = 0 then 14 else 6)
    (stop : (s.reg 0).toNat = (i + ℓ) % 2 ^ w) (addr : (s.reg 2).toNat = i % 2 ^ w)
    (one : s.reg 5 = 1) (hc : (s.reg 3).toNat ≤ 1)
    (digits : DigitsAt s.mem i ℓ (N + (s.reg 3).toNat)) :
    ∃ u, runExact (scan b) (8 * ℓ) s = some u ∧ u.reg 0 = s.reg 0 ∧ u.reg 1 = s.reg 1 ∧
      DigitsAt u.mem i ℓ N ∧ (u.reg 4 = 0 ↔ s.reg 4 = 0 ∧ N = 0) ∧
      ∀ j : Fin S, j.val < i ∨ i + ℓ ≤ j.val → u.mem j = s.mem j := by
  induction ℓ generalizing s i N with
  | zero =>
    rw [DigitsAt] at digits
    have : N = 0 := by omega
    exact ⟨s, by simp [runExact_zero, scan, pc], rfl, rfl, this, by simp [this], fun _ _ => rfl⟩
  | succ ℓ ih =>
    have hw' := hw (by omega)
    rw [Nat.mod_eq_of_lt (show i < 2 ^ w by omega)] at addr
    obtain ⟨hi, hx, ht⟩ := digits
    obtain ⟨u, he, hp, hm, h₀, h₁, h₂, h₃, h₄, h₅⟩ :=
      round b s (8 * ℓ) i hi (by simpa using pc) addr one
    obtain ⟨hd, hb, hv⟩ := borrow_digit hw' hc hx
    rw [← h₃] at hb hv
    have ha : (u.reg 2).toNat = (i + 1) % 2 ^ w := by
      rw [h₂, BitVec.toNat_add, addr, show (1 : BitVec w).toNat = 1 from BitVec.toNat_one hw']
    have hpc : u.pc = if ℓ = 0 then 14 else 6 := by
      have heq : s.reg 2 + 1 = s.reg 0 ↔ ℓ = 0 := by
        rw [← h₂, BitVec.toNat_eq, ha, stop]
        by_cases hz : ℓ = 0
        · simp [hz]
        rw [Nat.mod_eq_of_lt (show i + 1 < 2 ^ w by omega)]
        rcases (hℓ.trans hs).eq_or_lt with hl | hl
        · rw [hl, Nat.mod_self]; omega
        rw [Nat.mod_eq_of_lt hl]; omega
      rw [hp, if_congr heq rfl rfl]
      split <;> simp [hw'.ne']
    rw [hv] at ht
    obtain ⟨v, run, v₀, v₁, vd, vf, frame⟩ := ih u (i + 1) (N / 2) (fun _ => hw')
      (by omega) hpc (by rw [h₀, stop, show i + 1 + ℓ = i + (ℓ + 1) by omega]) ha h₅ hb
      (by rw [hm]; exact digits_update ht (Nat.lt_succ_self i) _)
    refine ⟨v, by rw [Nat.mul_succ, he, run], v₀.trans h₀, v₁.trans h₁, ⟨hi, ?_, vd⟩, ?_, ?_⟩
    · rw [frame _ (Or.inl (Nat.lt_succ_self i)), hm, Function.update_self, hd]
    · rw [vf, h₄, show (0 : BitVec w) = 0#w from rfl, BitVec.or_eq_zero_iff]
      have hz : s.mem ⟨i, hi⟩ ^^^ s.reg 3 = 0#w ↔ N % 2 = 0 := by
        rw [BitVec.toNat_eq, hd, BitVec.toNat_zero]
      rw [hz, and_assoc, show N % 2 = 0 ∧ N / 2 = 0 ↔ N = 0 by omega]
    · intro j hj
      have hji : j.val ≠ i := by omega
      rw [frame _ (by omega), hm, Function.update_of_ne (Fin.ne_of_val_ne hji)]

private theorem setup (s : State w S) (b : Bool) (t : ℕ) :
    ∃ u, runExact (scan b) (t + 6) { s with pc := 0 } = runExact (scan b) t u ∧
      u.pc = (if s.reg 0 ||| s.reg 1 = 0 then 14 else 6) ∧ u.mem = s.mem ∧
      u.reg 0 = s.reg 0 ∧ u.reg 1 = s.reg 1 ∧ u.reg 2 = 0 ∧
      u.reg 3 = BitVec.ofNat w b.toNat ∧ u.reg 4 = 0 ∧ u.reg 5 = 1 := by
  rw [runExact_succ, show (scan b)[0]? = some (.literal 2 0) from rfl,
    Option.bind_some, step_literal, Option.bind_some]
  rw [runExact_succ, show (scan b)[1]? = some (.literal 3 b.toNat) from rfl,
    Option.bind_some, step_literal, Option.bind_some]
  rw [runExact_succ, show (scan b)[2]? = some (.literal 4 0) from rfl,
    Option.bind_some, step_literal, Option.bind_some]
  rw [runExact_succ, show (scan b)[3]? = some (.literal 5 1) from rfl,
    Option.bind_some, step_literal, Option.bind_some]
  rw [runExact_succ, show (scan b)[4]? = some (.compute 6 .or 0 1) from rfl,
    Option.bind_some, step_compute, Op.eval_or, Option.bind_some]
  rw [runExact_succ, show (scan b)[5]? = some (.branch 6 14 6) from rfl,
    Option.bind_some, step_branch, Option.bind_some]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Decrement and zero test.** For a stored `ℓ`-digit counter `N` and a Boolean `b` with
`b.toNat ≤ N`, starting `scan b` at instruction zero returns `N - b.toNat` at the same length
in exactly `8*ℓ + 6` instructions. Register 4 is zero exactly for a zero result, and memory
beyond the `ℓ` digits is unchanged. Thus `true` decrements a positive counter and tests the
result, while `false` tests any counter, including the empty one.

Source: *Multiword counters on the word RAM*, decrement and zero-test clause. The program
and exact count are derived here. -/
theorem run_scan {s : State w S} {ℓ N : ℕ} (h : Stores s ℓ N) (b : Bool) (hb : b.toNat ≤ N) :
    ∃ u, runExact (scan b) (8 * ℓ + 6) { s with pc := 0 } = some u ∧
      Stores u ℓ (N - b.toNat) ∧ (u.reg 4 = 0 ↔ N - b.toNat = 0) ∧
      ∀ j : Fin S, ℓ ≤ j.val → u.mem j = s.mem j := by
  obtain ⟨hs, hℓ, h₀, h₁, hd⟩ := h
  obtain ⟨u, he, hp, hm, r₀, r₁, r₂, r₃, r₄, r₅⟩ := setup s b (8 * ℓ)
  have hw : 0 < ℓ → 0 < w := by
    intro hl
    by_contra! hz
    have := (s.reg 1).isLt
    rw [h₁, show w = 0 by omega, pow_zero, Nat.div_one] at this
    omega
  have hz : s.reg 0 ||| s.reg 1 = 0 ↔ ℓ = 0 := by
    rw [show (0 : BitVec w) = 0#w from rfl, BitVec.or_eq_zero_iff, BitVec.toNat_eq,
      BitVec.toNat_eq (x := s.reg 1), BitVec.toNat_zero, h₀, h₁]
    constructor
    · rintro ⟨hmod, hdiv⟩
      simpa [hmod, hdiv] using (Nat.mod_add_div ℓ (2 ^ w)).symm
    · rintro rfl; simp
  have hc : (u.reg 3).toNat = b.toNat := by
    rw [r₃, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    cases b with
    | false => exact Nat.pow_pos (by decide)
    | true =>
      apply Nat.one_lt_two_pow
      apply (hw _).ne'
      by_contra! hzero
      rw [show ℓ = 0 by omega, DigitsAt] at hd
      exact Nat.not_succ_le_zero _ (hd ▸ hb : 1 ≤ 0)
  obtain ⟨v, run, v₀, v₁, vd, vf, frame⟩ := loop b u 0 ℓ (N - b.toNat) hs hw (by omega)
    (by rw [hp, if_congr hz rfl rfl]) (by rw [r₀, h₀, Nat.zero_add]) (by simp [r₂]) r₅
    (by rw [hc]; cases b <;> decide) (by rw [hm, hc, Nat.sub_add_cancel hb]; exact hd)
  exact ⟨v, he.trans run, ⟨hs, hℓ, by rw [v₀, r₀, h₀], by rw [v₁, r₁, h₁], vd⟩,
    by simpa [r₄] using vf, fun j hj => (frame j (Or.inr (by omega))).trans (congrFun hm j)⟩

/-- For every natural `n` and positive `N` stored at the binary length of `loopCount n`,
`scan true` from instruction zero decrements `N` in at most `32*n+14` instructions at
unchanged length. Register 4 is zero exactly when `N` was one. -/
theorem decrement_loopCount {s : State w S} {n N : ℕ}
    (h : Stores s (loopCount n).size N) (hN : 0 < N) :
    ∃ t ≤ 32 * n + 14, ∃ u, runExact (scan true) t { s with pc := 0 } = some u ∧
      Stores u (loopCount n).size (N - 1) ∧ (u.reg 4 = 0 ↔ N = 1) := by
  obtain ⟨u, run, out, flag, _⟩ := run_scan h true hN
  exact ⟨_, by have := (size_loopCount n).2; omega, u, run, out,
    flag.trans (show N - 1 = 0 ↔ N = 1 by omega)⟩

end Cslib.Computability.Machines.WordRAM.MultiwordCounter

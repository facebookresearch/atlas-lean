/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Cycle
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import Mathlib.Tactic

/-!
# Runs on packed tapes

The search keeps one number for each cell of the tapes of many machines. For the runs both sides of
the tape are packed into one number each, so that the kernel has to handle only a few terms in each
step. The runs also find the machines that repeat a configuration, up to a shift of the tape.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

variable {γ : Type}

/-! ### Sides as numbers -/

section Kernel

/-- More than `W` copies of a column. -/
noncomputable def spread (n W m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) m (fun j ih =>
    (fun x => Nat.lor x (Nat.shiftLeft x (Nat.mul (Nat.pow 2 j) n))) ih) (Nat.succ (Nat.log2 W))

/-- Configurations of `n` lanes in which both sides are numbers: the digit with number `k * n + i`
is the cell with number `k` of lane `i`. -/
structure Packed where
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  c : ℕ
  l : ℕ
  r : ℕ

/-- Lanes in `mIn` push `w`, lanes in `mOut` pop a cell; `MIn` and `MOut` are copies of these sets
for all cells. -/
def push (n x MIn MOut w : ℕ) : ℕ :=
  Nat.xor (Nat.xor x (Nat.land MIn (Nat.xor x (Nat.lor (Nat.shiftLeft x n) w))))
    (Nat.land MOut (Nat.xor x (Nat.shiftRight x n)))

/-- The new value of the cell `c` under the head when the lanes in `mR` move right and those in `mL`
move left. -/
def under (c mR mL l r : ℕ) : ℕ :=
  Nat.xor (Nat.xor c (Nat.xor (Nat.land mR c) (Nat.land mR r)))
    (Nat.xor (Nat.land mL c) (Nat.land mL l))

/-- The last part of a step: `w`, `d` and `n0`, `n1`, `n2` are the selected instruction. -/
noncomputable def Packed.finish (n W : ℕ) (s : Packed) (k : Packed → ℕ → ℕ → ℕ → γ)
    (w d n0 n1 n2 : ℕ) : γ :=
  let act := Nat.land (full n) (Nat.lor n0 (Nat.lor n1 n2))
  let mR := Nat.land act d
  let mL := Nat.xor act mR
  let MR := spread n W mR
  let ML := spread n W mL
  let w := Nat.land act w
  k ⟨Nat.xor s.s0 (Nat.land act (Nat.xor s.s0 n0)), Nat.xor s.s1 (Nat.land act (Nat.xor s.s1 n1)),
    Nat.xor s.s2 (Nat.land act (Nat.xor s.s2 n2)), under s.c mR mL s.l s.r, push n s.l MR ML w,
    push n s.r ML MR w⟩ act mR mL

/-- Whether a side has at most `W` cells. -/
def fitsIn (n W x : ℕ) : Bool := Nat.beq (Nat.shiftRight x (Nat.mul W n)) 0

/-- Evaluate a configuration. -/
noncomputable def Packed.force (s : Packed) (k : γ) : γ :=
  busyBeaverOnes_five_wanted.force s.s0 (busyBeaverOnes_five_wanted.force s.s1
    (busyBeaverOnes_five_wanted.force s.s2 (busyBeaverOnes_five_wanted.force s.c
      (busyBeaverOnes_five_wanted.force s.l (busyBeaverOnes_five_wanted.force s.r k)))))

/-- Go on with a number of cells that is large enough for two sides. -/
noncomputable def room (n W l r : ℕ) (k : ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    ((fun W => and (and (fitsIn n W l) (fitsIn n W r)) (k W)) (Nat.succ (Nat.mul 2 W))) (k W)
    (and (fitsIn n W l) (fitsIn n W r))

end Kernel

/-! ### One lane -/

theorem testBit_spread {n m i : ℕ} (hm : m < 2 ^ n) (hi : i < n) (W k : ℕ) :
    (spread n W m).testBit (k * n + i) =
      (decide (k < 2 ^ Nat.succ (Nat.log2 W)) && m.testBit i) := by
  unfold spread
  generalize Nat.succ (Nat.log2 W) = lg
  induction lg generalizing k with
  | zero =>
    change m.testBit (k * n + i) = _
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num)
        (show n ≤ (k + 1) * n + i by nlinarith)))]
      simp
  | succ j ih =>
    change (Nat.lor _ (Nat.shiftLeft _ (2 ^ j * n))).testBit _ = _
    rw [testBit_lor, testBit_shl, ih, pow_succ]
    rcases Nat.lt_or_ge k (2 ^ j) with hk | hk
    · rw [decide_eq_true hk, decide_eq_false (show ¬ 2 ^ j * n ≤ k * n + i by nlinarith),
        decide_eq_true (show k < 2 ^ j * 2 by omega)]
      simp
    · have h₁ : 2 ^ j * n ≤ k * n := Nat.mul_le_mul_right n hk
      rw [decide_eq_true (show 2 ^ j * n ≤ k * n + i by omega),
        show k * n + i - 2 ^ j * n = (k - 2 ^ j) * n + i by rw [Nat.sub_mul]; omega, ih,
        decide_eq_false (show ¬ k < 2 ^ j by omega), Bool.false_and, Bool.false_or, Bool.true_and]
      congr 1
      exact decide_eq_decide.mpr (by omega)

/-- The cells of lane `i` of a side. -/
def cells (n i x : ℕ) : List Bool := (List.range x).map fun k => x.testBit (k * n + i)

theorem testBit_of_le {n W x k i : ℕ} (hx : x < 2 ^ (W * n)) (hk : W ≤ k) :
    x.testBit (k * n + i) = false :=
  Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num)
    ((Nat.mul_le_mul_right n hk).trans (Nat.le_add_right _ _))))

theorem getD_cells {n i : ℕ} (hi : i < n) (x k : ℕ) :
    (cells n i x).getD k false = x.testBit (k * n + i) := by
  unfold cells
  by_cases hk : k < x
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hk)]
    refine (testBit_of_le (W := x) ?_ (by omega)).symm
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

theorem lt_of_fitsIn {n W x : ℕ} (h : fitsIn n W x = true) : x < 2 ^ (W * n) := by
  have h : x >>> (W * n) = 0 := Nat.eq_of_beq_eq_true h
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h

theorem room_sound {n W l r : ℕ} {k : ℕ → Bool} (h : room n W l r k = true) :
    ∃ W', W ≤ W' ∧ k W' = true ∧ l < 2 ^ (W' * n) ∧ r < 2 ^ (W' * n) := by
  unfold room at h
  cases hf : and (fitsIn n W l) (fitsIn n W r) with
  | true =>
    rw [hf] at h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hf
    exact ⟨W, le_rfl, h, lt_of_fitsIn h₁, lt_of_fitsIn h₂⟩
  | false =>
    rw [hf] at h
    obtain ⟨h', hk⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h'
    exact ⟨Nat.succ (Nat.mul 2 W), by change W ≤ 2 * W + 1; omega, hk, lt_of_fitsIn h₁,
      lt_of_fitsIn h₂⟩

theorem testBit_push {n W x mIn mOut w i : ℕ} (hi : i < n) (hx : x < 2 ^ (W * n))
    (hIn : mIn < 2 ^ n) (hOut : mOut < 2 ^ n) (hw : w < 2 ^ n) (k : ℕ)
    (hd : and (mIn.testBit i) (mOut.testBit i) = false) :
    (push n x (spread n W mIn) (spread n W mOut) w).testBit
      (k * n + i) = bif mIn.testBit i then (match k with
        | 0 => w.testBit i
        | k + 1 => x.testBit (k * n + i))
      else bif mOut.testBit i then x.testBit ((k + 1) * n + i) else x.testBit (k * n + i) := by
  have hL : (Nat.lor (Nat.shiftLeft x n) w).testBit (k * n + i) = match k with
      | 0 => w.testBit i
      | k + 1 => x.testBit (k * n + i) := by
    rw [testBit_lor, testBit_shl]
    cases k with
    | zero => simp [Nat.not_le.mpr hi]
    | succ k =>
      have h₁ : n ≤ (k + 1) * n + i := by nlinarith
      have h₂ : (k + 1) * n + i - n = k * n + i := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [decide_eq_true h₁, h₂, Nat.testBit_lt_two_pow (hw.trans_le
        (Nat.pow_le_pow_right (by norm_num) h₁)), Bool.true_and, Bool.or_false]
  have hR : (Nat.shiftRight x n).testBit (k * n + i) = x.testBit ((k + 1) * n + i) := by
    rw [testBit_shr]
    congr 1
    ring
  unfold push
  rw [testBit_xor', testBit_xor', testBit_land, testBit_land, testBit_xor', testBit_xor', hL, hR,
    testBit_spread hIn hi, testBit_spread hOut hi]
  have hlt : W < 2 ^ Nat.succ (Nat.log2 W) := Nat.lt_log2_self
  by_cases hk : k < 2 ^ Nat.succ (Nat.log2 W)
  · rw [decide_eq_true hk, Bool.true_and, Bool.true_and]
    cases h₁ : mIn.testBit i <;> cases h₂ : mOut.testBit i
    · simp
    · simp
    · simp
    · rw [h₁, h₂] at hd
      exact absurd hd (by simp)
  · have h₀ : x.testBit (k * n + i) = false := testBit_of_le hx (by omega)
    have h₁ : x.testBit ((k + 1) * n + i) = false := testBit_of_le hx (by omega)
    rw [decide_eq_false hk, h₀, h₁]
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h₂ : x.testBit (k * n + i) = false := testBit_of_le hx (by omega)
    simp only [h₂]
    cases mIn.testBit i <;> cases mOut.testBit i <;> rfl

/-- One step of every lane whose instruction is defined. -/
noncomputable def packedStep (t : Tab ℕ) (n W : ℕ) (s : Packed) (k : Packed → ℕ → ℕ → ℕ → γ) : γ :=
  select Nat.land Nat.lor Nat.xor t s.s0 s.s1 s.s2 s.c (s.finish n W k)

theorem select_lanes (t : Tab ℕ) (s0 s1 s2 c : ℕ) : ∃ w d n0 n1 n2,
    (∀ {γ : Type} (k : ℕ → ℕ → ℕ → ℕ → ℕ → γ),
      select Nat.land Nat.lor Nat.xor t s0 s1 s2 c k = k w d n0 n1 n2) ∧
    ∀ (i : ℕ) {γ : Type} (k : Bool → Bool → Bool → Bool → Bool → γ),
      select and or xor (t.lane i) (s0.testBit i) (s1.testBit i) (s2.testBit i) (c.testBit i) k =
        k (w.testBit i) (d.testBit i) (n0.testBit i) (n1.testBit i) (n2.testBit i) := by
  refine ⟨_, _, _, _, _, fun k => rfl, fun i γ k => ?_⟩
  have h := isHom_testBit i
  simp only [map_dot h, h.a, h.x]
  rfl

/-- The configuration of lane `i`. -/
def Packed.lane (n i : ℕ) (s : Packed) : Cfg Bool :=
  ⟨s.s0.testBit i, s.s1.testBit i, s.s2.testBit i, s.c.testBit i, cells n i s.l, cells n i s.r⟩

/-- Two descriptions of the same configuration. -/
structure Cfg.Same (s s' : Cfg Bool) : Prop where
  bits : (s'.s0, s'.s1, s'.s2, s'.c) = (s.s0, s.s1, s.s2, s.c)
  l : ∀ n, s'.l.getD n false = s.l.getD n false
  r : ∀ n, s'.r.getD n false = s.r.getD n false

theorem CfgFits.same {s s' : Cfg Bool} {c : Config 5} {q : Fin 5} (h : CfgFits s c q)
    (hs : s.Same s') : CfgFits s' c q := h.congr hs.bits hs.l hs.r

theorem Reaches.same {M : Machine 5} {T : Tab Bool} {P : Fin 5 → Prop} {t n : ℕ} {s s' : Cfg Bool}
    (h : Reaches M T P t n s) (hs : s.Same s') : Reaches M T P t n s' := by
  obtain ⟨j, hj, q, hq, hfit, hjn⟩ := h
  refine ⟨j, hj, q, hq, hfit.same hs, ?_⟩
  have := hs.bits
  simp only [Prod.mk.injEq] at this
  rwa [this.2.2.2]

theorem getD_shiftSide {mIn mOut w : Bool} {xs : List Bool} (hd : and mIn mOut = false) (k : ℕ) :
    (shiftSide and xor mIn mOut w xs).getD k false = bif mIn then (match k with
        | 0 => w
        | k + 1 => xs.getD k false)
      else bif mOut then xs.getD (k + 1) false else xs.getD k false := by
  cases mIn
  · cases mOut
    · exact shiftSide_hold w xs k
    · exact shiftSide_out w xs k
  · cases mOut
    · rw [shiftSide_in]
      cases k <;> rfl
    · exact absurd hd (by simp)

theorem push_lt {n W x MIn MOut w : ℕ} (hx : x < 2 ^ (W * n)) (hw : w < 2 ^ n) :
    push n x MIn MOut w < 2 ^ (Nat.succ W * n) := by
  have h₀ : 2 ^ (W * n) ≤ 2 ^ (Nat.succ W * n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right n (Nat.le_succ W))
  have h₁ : 2 ^ n ≤ 2 ^ (Nat.succ W * n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left n (Nat.succ_pos W))
  have hx := hx.trans_le h₀
  unfold push
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx ?_) ?_
  · refine lt_of_le_of_lt Nat.and_le_right (Nat.xor_lt_two_pow hx (Nat.or_lt_two_pow ?_
      (hw.trans_le h₁)))
    change x <<< n < _
    rw [Nat.shiftLeft_eq, show Nat.succ W * n = W * n + n by rw [Nat.succ_mul], pow_add]
    exact Nat.mul_lt_mul_of_pos_right ‹x < 2 ^ (W * n)› (Nat.two_pow_pos n)
  · refine lt_of_le_of_lt Nat.and_le_right (Nat.xor_lt_two_pow hx ?_)
    change x >>> n < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hx

/-- Bounds for a packed configuration with `W` cells on each side. -/
def Packed.Small (n W : ℕ) (s : Packed) : Prop := s.l < 2 ^ (W * n) ∧ s.r < 2 ^ (W * n)

theorem packedStep_lanes (t : Tab ℕ) (n W : ℕ) {s : Packed} (hs : s.Small n W) :
    ∃ s' act mR mL, (∀ {γ : Type} (k : Packed → ℕ → ℕ → ℕ → γ),
      packedStep t n W s k = k s' act mR mL) ∧ s'.Small n (Nat.succ W) ∧ mR < 2 ^ n ∧ mL < 2 ^ n ∧
      (∀ i, and (mR.testBit i) (mL.testBit i) = false) ∧ ∀ i < n, ∃ s₁, Cfg.Same s₁ (s'.lane n i) ∧
        withStep and or xor false (t.lane i) (s.lane n i) (fun s a b c => (s, a, b, c)) =
          (s₁, act.testBit i, mR.testBit i, mL.testBit i) := by
  obtain ⟨w, d, n0, n1, n2, hk, hlane⟩ := select_lanes t s.s0 s.s1 s.s2 s.c
  set act := Nat.land (full n) (Nat.lor n0 (Nat.lor n1 n2)) with hact
  set mR := Nat.land act d with hR
  set mL := Nat.xor act mR with hL
  set w' := Nat.land act w with hw'
  have hfull : full n < 2 ^ n := by
    have : full n = 2 ^ n - 1 := by
      change 1 <<< n - 1 = _
      rw [Nat.one_shiftLeft]
    have := Nat.two_pow_pos n
    omega
  have hact₀ : act < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hfull
  have hR₀ : mR < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hact₀
  have hL₀ : mL < 2 ^ n := Nat.xor_lt_two_pow hact₀ hR₀
  have hw₀ : w' < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hact₀
  have hdis : ∀ i, and (mR.testBit i) (mL.testBit i) = false := by
    intro i
    rw [hL, testBit_xor', hR, testBit_land]
    cases act.testBit i <;> cases d.testBit i <;> rfl
  have hdis' : ∀ i, and (mL.testBit i) (mR.testBit i) = false := fun i => by
    rw [Bool.and_comm]
    exact hdis i
  refine ⟨_, act, mR, mL, fun k => hk _, ⟨push_lt hs.1 hw₀, push_lt hs.2 hw₀⟩, hR₀,
    hL₀, hdis, fun i hi => ?_⟩
  have hone : (full n).testBit i = true := by rw [testBit_full, decide_eq_true hi]
  have e₁ : act.testBit i = or (n0.testBit i) (or (n1.testBit i) (n2.testBit i)) := by
    rw [hact, testBit_land, hone, Bool.true_and, testBit_lor, testBit_lor]
  have e₂ : mR.testBit i = and (act.testBit i) (d.testBit i) := by rw [hR, testBit_land]
  have e₃ : mL.testBit i = xor (act.testBit i) (mR.testBit i) := by rw [hL, testBit_xor']
  have h₀ : ∀ x, hd false (cells n i x) = x.testBit i := fun x => by
    rw [hd_eq_getD, getD_cells hi, Nat.zero_mul, Nat.zero_add]
  have hside : ∀ {mIn mOut x : ℕ}, mIn < 2 ^ n → mOut < 2 ^ n → x < 2 ^ (W * n) →
      (∀ i, and (mIn.testBit i) (mOut.testBit i) = false) →
      (mIn.testBit i = true → act.testBit i = true) → ∀ k,
      (cells n i (push n x (spread n W mIn)
        (spread n W mOut) w')).getD k false =
      (shiftSide and xor (mIn.testBit i) (mOut.testBit i) (w.testBit i) (cells n i x)).getD k
        false := by
    intro mIn mOut x h₁ h₂ hx hd ha k
    rw [getD_cells hi, testBit_push hi hx h₁ h₂ hw₀ k (hd i), getD_shiftSide (hd i)]
    simp only [getD_cells hi]
    cases h : mIn.testBit i with
    | false => rfl
    | true =>
      cases k with
      | zero => rw [hw', testBit_land, ha h, Bool.true_and]
      | succ k => rfl
  have haL : mL.testBit i = true → act.testBit i = true := fun h => by
    rw [e₃, e₂] at h
    revert h
    cases act.testBit i <;> simp
  have haR : mR.testBit i = true → act.testBit i = true := fun h => by
    rw [e₂, Bool.and_eq_true_iff] at h
    exact h.1
  refine ⟨⟨xor (s.s0.testBit i) (and (act.testBit i) (xor (s.s0.testBit i) (n0.testBit i))),
    xor (s.s1.testBit i) (and (act.testBit i) (xor (s.s1.testBit i) (n1.testBit i))),
    xor (s.s2.testBit i) (and (act.testBit i) (xor (s.s2.testBit i) (n2.testBit i))),
    xor (xor (s.c.testBit i) (and (mR.testBit i) (xor (s.c.testBit i) (s.r.testBit i))))
      (and (mL.testBit i) (xor (s.c.testBit i) (s.l.testBit i))),
    shiftSide and xor (mR.testBit i) (mL.testBit i) (w.testBit i) (cells n i s.l),
    shiftSide and xor (mL.testBit i) (mR.testBit i) (w.testBit i) (cells n i s.r)⟩,
    ⟨?_, hside hR₀ hL₀ hs.1 hdis haR, hside hL₀ hR₀ hs.2 hdis' haL⟩, ?_⟩
  · change ((Nat.xor s.s0 (Nat.land act (Nat.xor s.s0 n0))).testBit i,
      (Nat.xor s.s1 (Nat.land act (Nat.xor s.s1 n1))).testBit i,
      (Nat.xor s.s2 (Nat.land act (Nat.xor s.s2 n2))).testBit i,
      (under s.c mR mL s.l s.r).testBit i) = _
    simp only [testBit_xor', testBit_land, under, Prod.mk.injEq, true_and]
    generalize mR.testBit i = x
    generalize mL.testBit i = y
    cases x <;> cases y <;> simp
  · rw [withStep]
    refine (hlane i _).trans ?_
    simp only [busyBeaverOnes_five_wanted.finish, ← e₁, ← e₂, ← e₃, Packed.lane, h₀]

/-! ### Plain runs -/

/-- Run all lanes for `p` steps; `W` is a bound for the numbers of cells on each side. -/
noncomputable def runP (t : Tab ℕ) (n : ℕ) (k : ℕ → Packed → Bool) (p : ℕ) : ℕ → Packed → Bool :=
  Nat.rec (motive := fun _ => ℕ → Packed → Bool) k (fun _ ih W s => packedStep t n W s
    fun s' _ _ _ => s'.force (room n W s'.l s'.r fun W' => ih W' s')) p

theorem Packed.force_eq (s : Packed) (k : γ) : s.force k = k := by
  simp only [Packed.force, busyBeaverOnes_five_wanted.force_eq]

theorem runP_sound {t : Tab ℕ} {n p W : ℕ} {s : Packed} {k : ℕ → Packed → Bool}
    (hs : s.Small n W) (h : runP t n k p W s = true) :
    ∃ W' s', k W' s' = true ∧ s'.Small n W' ∧ ∀ i < n, ∀ M P τ m, TabFits (t.lane i) M →
      Closed (t.lane i) P → Reaches M (t.lane i) P τ m (s.lane n i) →
      Reaches M (t.lane i) P τ (m + p) (s'.lane n i) := by
  induction p generalizing W s with
  | zero => exact ⟨W, s, h, hs, fun _ _ _ _ _ _ _ _ h => h⟩
  | succ p ih =>
    obtain ⟨s₁, act, mR, mL, hk, -, -, -, -, hlane⟩ := packedStep_lanes t n W hs
    have h := (hk _).symm.trans h
    rw [Packed.force_eq] at h
    obtain ⟨W₁, -, h, hs₁⟩ := room_sound h
    obtain ⟨W', s', hk', hs', H⟩ := ih hs₁ h
    refine ⟨W', s', hk', hs', fun i hi M P τ m hT hP h => ?_⟩
    rw [Nat.add_comm p, ← Nat.add_assoc]
    apply H i hi M P τ (m + 1) hT hP
    obtain ⟨s₂, _, _, _, h₂, h₂', _⟩ := h.succ hT hP
    obtain ⟨s₃, hsame, h₃⟩ := hlane i hi
    obtain rfl : s₂ = s₃ := congrArg Prod.fst (h₂.symm.trans h₃)
    exact h₂'.same hsame

/-! ### Runs with a marker -/

/-- The marker tape and the sets of cells visited to the left and to the right of the marker. -/
structure Marks where
  c : ℕ
  l : ℕ
  r : ℕ
  el : ℕ
  er : ℕ

/-- The marker after a step to the right on `mR` and to the left on `mL`. -/
noncomputable def Marks.step (n W : ℕ) (m : Marks) (mR mL : ℕ) : Marks :=
  (fun MR ML => (fun l r => ⟨Nat.land (full n) (under m.c mR mL m.l m.r), l, r, Nat.lor m.el r,
    Nat.lor m.er l⟩) (push n m.l MR ML m.c) (push n m.r ML MR m.c))
    (spread n W mR) (spread n W mL)

/-- Evaluate a marker. -/
noncomputable def Marks.force (m : Marks) (k : γ) : γ :=
  busyBeaverOnes_five_wanted.force m.c (busyBeaverOnes_five_wanted.force m.l
    (busyBeaverOnes_five_wanted.force m.r (busyBeaverOnes_five_wanted.force m.el
      (busyBeaverOnes_five_wanted.force m.er k))))

/-- The lanes in which one of the first `2 ^ lg` cells is set. -/
noncomputable def anyCell (n lg : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x) (fun j ih x =>
    (fun m => ih (Nat.lor (Nat.land x (full m)) (Nat.shiftRight x m)))
      (Nat.mul (Nat.pow 2 j) n)) lg

/-- The lanes where `s` is not a repetition of `s₀`; no side has more than `W` cells. -/
noncomputable def differP (n W : ℕ) (s₀ s : Packed) (m : Marks) : ℕ :=
  (fun lg dl dr => Nat.lor
    (Nat.lor (Nat.lor (Nat.xor s.s0 s₀.s0) (Nat.xor s.s1 s₀.s1))
      (Nat.lor (Nat.xor s.s2 s₀.s2) (Nat.xor s.c s₀.c)))
    (Nat.land (anyCell n lg (Nat.lor m.r (Nat.lor dr (Nat.land m.el dl))))
      (anyCell n lg (Nat.lor m.l (Nat.lor dl (Nat.land m.er dr))))))
    (Nat.succ (Nat.log2 W)) (Nat.xor s.l s₀.l) (Nat.xor s.r s₀.r)

/-- Run all lanes for `p` steps and collect the lanes that repeat `s₀`. -/
noncomputable def loopP (t : Tab ℕ) (n : ℕ) (s₀ : Packed) (k : ℕ → Packed → ℕ → Bool) (p : ℕ) :
    ℕ → Packed → Marks → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Packed → Marks → ℕ → Bool) (fun W s _ acc => k W s acc)
    (fun _ ih W s m acc => packedStep t n W s fun s' act mR mL => s'.force ((fun m' => m'.force
      (room n W (Nat.lor s'.l s'.r) (Nat.lor m'.l m'.r) fun W' =>
        (fun acc' => force acc' (ih W' s' m' acc'))
          (Nat.lor acc (Nat.land act (Nat.xor (full n) (differP n W' s₀ s' m'))))))
      (m.step n W mR mL))) p

theorem anyCell_eq_false {n i : ℕ} (hi : i < n) {lg x : ℕ}
    (h : (anyCell n lg x).testBit i = false) : ∀ k < 2 ^ lg, x.testBit (k * n + i) = false := by
  induction lg generalizing x with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    rw [Nat.zero_mul, Nat.zero_add]
    exact h
  | succ j ih =>
    have h := ih (x := Nat.lor (Nat.land x (full (2 ^ j * n))) (Nat.shiftRight x (2 ^ j * n))) h
    intro k hk
    rcases Nat.lt_or_ge k (2 ^ j) with hlt | hge
    · have := h k hlt
      rw [testBit_lor, Bool.or_eq_false_iff, testBit_land, testBit_full,
        decide_eq_true (show k * n + i < 2 ^ j * n by nlinarith), Bool.and_true] at this
      exact this.1
    · have := h (k - 2 ^ j) (by rw [pow_succ] at hk; omega)
      rw [testBit_lor, Bool.or_eq_false_iff, testBit_shr] at this
      rw [← this.2]
      congr 1
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right n hge
      omega

/-- The marker of lane `i`. -/
def Marks.lane (n i : ℕ) (m : Marks) : Mark Bool :=
  ⟨m.c.testBit i, cells n i m.l, cells n i m.r, cells n i m.el, cells n i m.er⟩

theorem Marks.force_eq (m : Marks) (k : γ) : m.force k = k := by
  simp only [Marks.force, busyBeaverOnes_five_wanted.force_eq]

/-- Bounds for a marker with `W` cells on each side. -/
structure Marks.Small (n W : ℕ) (m : Marks) : Prop where
  c : m.c < 2 ^ n
  l : m.l < 2 ^ (W * n)
  r : m.r < 2 ^ (W * n)

theorem full_lt (n : ℕ) : full n < 2 ^ n := by
  have : full n = 2 ^ n - 1 := by
    change 1 <<< n - 1 = _
    rw [Nat.one_shiftLeft]
  have := Nat.two_pow_pos n
  omega

theorem Marks.step_fits {n W mR mL : ℕ} {m : Marks} (hm : m.Small n W) (hR : mR < 2 ^ n)
    (hL : mL < 2 ^ n) (hd : ∀ i, and (mR.testBit i) (mL.testBit i) = false) {i : ℕ} (hi : i < n)
    {M : Machine 5} {τ j : ℕ} (hLR : mL.testBit i = !mR.testBit i)
    (hhead : (run M (τ + j + 1)).head = (run M (τ + j)).head + (dir (mR.testBit i)).shift)
    (h : MarkFits M τ j (m.lane n i)) : MarkFits M τ (j + 1) ((m.step n W mR mL).lane n i) := by
  have hd' : ∀ i, and (mL.testBit i) (mR.testBit i) = false := fun i => by
    rw [Bool.and_comm]
    exact hd i
  have h₁ := h.c
  have h₂ : ∀ k, m.l.testBit (k * n + i) = _ := fun k => (getD_cells hi _ _).symm.trans (h.l k)
  have h₃ : ∀ k, m.r.testBit (k * n + i) = _ := fun k => (getD_cells hi _ _).symm.trans (h.r k)
  change m.c.testBit i = _ at h₁
  have hl : ∀ k : ℕ, ((m.step n W mR mL).lane n i).l.getD k false =
      decide ((run M τ).head = (run M (τ + (j + 1))).head - 1 - k) := by
    intro k
    refine (getD_cells hi _ k).trans ((testBit_push hi hm.l hR hL hm.c k (hd i)).trans ?_)
    simp only [h₁, h₂]
    rw [hLR, ← Nat.add_assoc, hhead]
    cases mR.testBit i
    · simp only [dir, Move.shift, Bool.cond_false, Bool.not_false, Bool.cond_true]
      congr 1
      push_cast
      apply propext
      constructor <;> intro _ <;> linarith
    · cases k <;>
      · simp only [dir, Move.shift, Bool.cond_true]
        congr 1
        push_cast
        apply propext
        constructor <;> intro _ <;> linarith
  have hr : ∀ k : ℕ, ((m.step n W mR mL).lane n i).r.getD k false =
      decide ((run M τ).head = (run M (τ + (j + 1))).head + 1 + k) := by
    intro k
    refine (getD_cells hi _ k).trans ((testBit_push hi hm.r hL hR hm.c k (hd' i)).trans ?_)
    simp only [h₁, h₃]
    rw [hLR, ← Nat.add_assoc, hhead]
    cases mR.testBit i
    · cases k <;>
      · simp only [dir, Move.shift, Bool.cond_false, Bool.not_false, Bool.cond_true]
        congr 1
        push_cast
        apply propext
        constructor <;> intro _ <;> linarith
    · simp only [dir, Move.shift, Bool.cond_true, Bool.not_true, Bool.cond_false]
      congr 1
      push_cast
      apply propext
      constructor <;> intro _ <;> linarith
  refine ⟨?_, hl, hr, fun k hk => ?_, fun k hk => ?_⟩
  · change (Nat.land (full n) (under m.c mR mL m.l m.r)).testBit i = _
    have h₄ := h₂ 0
    have h₅ := h₃ 0
    rw [Nat.zero_mul, Nat.zero_add] at h₄ h₅
    simp only [testBit_land, testBit_full, decide_eq_true hi, Bool.true_and, under, testBit_xor',
      hLR, h₁, h₄, h₅, Nat.cast_zero, sub_zero, add_zero]
    rw [← Nat.add_assoc, hhead]
    cases mR.testBit i
    · simp [dir, Move.shift, ← sub_eq_add_neg]
    · simp [dir, Move.shift]
  · refine (getD_cells hi _ k).trans ((testBit_lor _ _ _).trans ?_)
    rw [Bool.or_eq_true_iff]
    obtain ⟨i', hi', hle⟩ := hk
    rcases Nat.lt_or_ge i' (j + 1) with hlt | hge
    · exact .inl ((getD_cells hi _ k).symm.trans (h.el k ⟨i', by omega, hle⟩))
    · have : i' = j + 1 := by omega
      subst this
      rcases eq_or_lt_of_le hle with heq | hlt
      · right
        refine (getD_cells hi _ k).symm.trans ((hr k).trans ?_)
        rw [decide_eq_true_iff]
        omega
      · left
        refine (getD_cells hi _ k).symm.trans (h.el k ⟨j, le_rfl, ?_⟩)
        have : (dir (mR.testBit i)).shift ≥ -1 := by cases mR.testBit i <;> simp [dir, Move.shift]
        rw [← Nat.add_assoc] at hlt
        omega
  · refine (getD_cells hi _ k).trans ((testBit_lor _ _ _).trans ?_)
    rw [Bool.or_eq_true_iff]
    obtain ⟨i', hi', hle⟩ := hk
    rcases Nat.lt_or_ge i' (j + 1) with hlt | hge
    · exact .inl ((getD_cells hi _ k).symm.trans (h.er k ⟨i', by omega, hle⟩))
    · have : i' = j + 1 := by omega
      subst this
      rcases eq_or_lt_of_le hle with heq | hlt
      · right
        refine (getD_cells hi _ k).symm.trans ((hl k).trans ?_)
        rw [decide_eq_true_iff]
        omega
      · left
        refine (getD_cells hi _ k).symm.trans (h.er k ⟨j, le_rfl, ?_⟩)
        have : (dir (mR.testBit i)).shift ≤ 1 := by cases mR.testBit i <;> simp [dir, Move.shift]
        rw [← Nat.add_assoc] at hlt
        omega

theorem differP_eq_false {n W : ℕ} {s₀ s : Packed} {m : Marks} (h₀ : s₀.Small n W)
    (hs : s.Small n W) (hl : m.l < 2 ^ (W * n)) (hr : m.r < 2 ^ (W * n)) {i : ℕ} (hi : i < n)
    (h : (differP n W s₀ s m).testBit i = false) :
    ((s.lane n i).s0, (s.lane n i).s1, (s.lane n i).s2, (s.lane n i).c) =
      ((s₀.lane n i).s0, (s₀.lane n i).s1, (s₀.lane n i).s2, (s₀.lane n i).c) ∧
    ((∀ k, (m.lane n i).r.getD k false = false ∧
        (s.lane n i).r.getD k false = (s₀.lane n i).r.getD k false ∧
        ((m.lane n i).el.getD k false = true →
          (s.lane n i).l.getD k false = (s₀.lane n i).l.getD k false)) ∨
      ∀ k, (m.lane n i).l.getD k false = false ∧
        (s.lane n i).l.getD k false = (s₀.lane n i).l.getD k false ∧
        ((m.lane n i).er.getD k false = true →
          (s.lane n i).r.getD k false = (s₀.lane n i).r.getD k false)) := by
  unfold differP at h
  simp only [testBit_lor, testBit_land, testBit_xor', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hd⟩ := h
  have hW : ∀ k, 2 ^ Nat.succ (Nat.log2 W) ≤ k → W ≤ k := fun k hk =>
    (Nat.lt_log2_self (n := W)).le.trans hk
  have key : ∀ {a x y e z w : ℕ}, a < 2 ^ (W * n) → x < 2 ^ (W * n) → y < 2 ^ (W * n) →
      z < 2 ^ (W * n) → w < 2 ^ (W * n) →
      (anyCell n (Nat.succ (Nat.log2 W)) (Nat.lor a (Nat.lor (Nat.xor x y)
        (Nat.land e (Nat.xor z w))))).testBit i = false →
      ∀ k, a.testBit (k * n + i) = false ∧ x.testBit (k * n + i) = y.testBit (k * n + i) ∧
        (e.testBit (k * n + i) = true → z.testBit (k * n + i) = w.testBit (k * n + i)) := by
    intro a x y e z w ha hx hy hz hw h k
    rcases Nat.lt_or_ge k (2 ^ Nat.succ (Nat.log2 W)) with hlt | hge
    · have := anyCell_eq_false hi h k hlt
      simp only [testBit_lor, testBit_land, testBit_xor', Bool.or_eq_false_iff,
        Bool.and_eq_false_iff] at this
      obtain ⟨h₁, h₂, h₃⟩ := this
      refine ⟨h₁, by simpa using h₂, fun he => ?_⟩
      rcases h₃ with h₃ | h₃
      · rw [he] at h₃
        exact absurd h₃ (by simp)
      · simpa using h₃
    · have hk := hW k hge
      rw [testBit_of_le ha hk, testBit_of_le hx hk, testBit_of_le hy hk, testBit_of_le hz hk,
        testBit_of_le hw hk]
      simp
  refine ⟨?_, ?_⟩
  · simp only [Packed.lane, Prod.mk.injEq]
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
  · simp only [Packed.lane, Marks.lane, getD_cells hi]
    exact hd.imp (key hr hs.2 h₀.2 hs.1 h₀.1) (key hl hs.1 h₀.1 hs.2 h₀.2)

theorem Packed.Small.mono {n W W' : ℕ} {s : Packed} (h : s.Small n W) (hW : W ≤ W') :
    s.Small n W' :=
  have hp := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.mul_le_mul_right n hW)
  ⟨h.1.trans_le hp, h.2.trans_le hp⟩

/-- The invariant of `loopP` for one lane. -/
structure LoopInv (M : Machine 5) (T : Tab Bool) (P : Fin 5 → Prop) (τ j : ℕ) (s : Cfg Bool)
    (m : Mark Bool) (acc : Bool) : Prop where
  reach : Reaches M T P τ j s
  mark : MarkFits M τ j m ∨
    ∀ q, (s.s0, s.s1, s.s2) = bitsOf q → T.code q s.c = (false, false, false)
  acc : acc = true → ¬ Halts M

theorem loopP_sound {t : Tab ℕ} {n p W : ℕ} {s₀ s : Packed} {m : Marks} {acc : ℕ}
    {k : ℕ → Packed → ℕ → Bool} (h₀ : s₀.Small n W) (hs : s.Small n W) (hm : m.Small n W)
    (h : loopP t n s₀ k p W s m acc = true) :
    ∃ W' s' acc', k W' s' acc' = true ∧ s'.Small n W' ∧ ∀ i < n, ∀ M P τ j q₀,
      TabFits (t.lane i) M → Closed (t.lane i) P → CfgFits (s₀.lane n i) (run M τ) q₀ →
      LoopInv M (t.lane i) P τ j (s.lane n i) (m.lane n i) (acc.testBit i) →
      Reaches M (t.lane i) P τ (j + p) (s'.lane n i) ∧ (acc'.testBit i = true → ¬ Halts M) := by
  induction p generalizing W s m acc with
  | zero => exact ⟨W, s, acc, h, hs, fun _ _ _ _ _ _ _ _ _ _ h => ⟨h.reach, h.acc⟩⟩
  | succ p ih =>
    obtain ⟨s₁, act, mR, mL, hk, -, hR, hL, hdis, hlane⟩ := packedStep_lanes t n W hs
    have h := (hk _).symm.trans h
    rw [Packed.force_eq] at h
    beta_reduce at h
    rw [Marks.force_eq] at h
    obtain ⟨W₁, hW, h, hsize, hsize'⟩ := room_sound h
    rw [busyBeaverOnes_five_wanted.force_eq] at h
    have hs₁ : s₁.Small n W₁ := ⟨lt_of_le_of_lt Nat.left_le_or hsize,
      lt_of_le_of_lt Nat.right_le_or hsize⟩
    have hl : (m.step n W mR mL).l < 2 ^ (W₁ * n) := lt_of_le_of_lt Nat.left_le_or hsize'
    have hr : (m.step n W mR mL).r < 2 ^ (W₁ * n) := lt_of_le_of_lt Nat.right_le_or hsize'
    obtain ⟨W', s', acc', hk', hs', H⟩ := ih (h₀.mono hW) hs₁
      ⟨lt_of_le_of_lt Nat.and_le_left (full_lt n), hl, hr⟩ h
    refine ⟨W', s', acc', hk', hs', fun i hi M P τ j q₀ hT hP hfit₀ hinv => ?_⟩
    rw [Nat.add_comm p, ← Nat.add_assoc]
    apply H i hi M P τ (j + 1) q₀ hT hP hfit₀
    obtain ⟨s₂, act', mR', mL', h₂, hreach, hstay, hmove⟩ := hinv.reach.succ hT hP
    obtain ⟨s₃, hsame, h₃⟩ := hlane i hi
    have heq := h₂.symm.trans h₃
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hone : (full n).testBit i = true := by rw [testBit_full, decide_eq_true hi]
    have hcode : ∀ q, (s₂.s0, s₂.s1, s₂.s2) = bitsOf q →
        (((s₁.lane n i).s0, (s₁.lane n i).s1, (s₁.lane n i).s2) = bitsOf q ∧
          (s₁.lane n i).c = s₂.c) := by
      intro q hq
      have := hsame.bits
      simp only [Prod.mk.injEq] at this
      exact ⟨by rw [this.1, this.2.1, this.2.2.1]; exact hq, this.2.2.2⟩
    cases hact : act.testBit i with
    | false =>
      obtain ⟨-, -, j', hj', q, hfit, hc⟩ := hstay hact
      refine ⟨hreach.same hsame, .inr fun q' hq' => ?_, fun ha => ?_⟩
      · obtain ⟨hq, hc'⟩ := hcode q hfit.bits
        have : q' = q := bitsOf_injective (hq'.symm.trans hq)
        rw [this, hc']
        exact hc
      · rw [testBit_lor, testBit_land, hact, Bool.false_and, Bool.or_false] at ha
        exact hinv.acc ha
    | true =>
      obtain ⟨q, q', hfit, hfit', hLR, hhead⟩ := hmove hact
      have hmark : MarkFits M τ j (m.lane n i) := by
        rcases hinv.mark with hmark | hstuck
        · exact hmark
        · obtain ⟨s₄, hs₄, -, -⟩ := hfit.stay (hstuck q hfit.bits) fun s a b c => (s, a, b, c)
          rw [h₂] at hs₄
          simp only [Prod.mk.injEq] at hs₄
          rw [hact] at hs₄
          exact absurd hs₄.2.1 (by simp)
      have hmark' := Marks.step_fits hm hR hL hdis hi hLR hhead hmark
      refine ⟨hreach.same hsame, .inl hmark', fun ha => ?_⟩
      rw [testBit_lor, testBit_land, hact, Bool.true_and, testBit_xor', hone, Bool.true_xor,
        Bool.or_eq_true_iff, Bool.not_eq_true'] at ha
      rcases ha with ha | ha
      · exact hinv.acc ha
      · obtain ⟨hb, hd⟩ := differP_eq_false (h₀.mono hW) hs₁ hl hr hi ha
        exact not_halts_of_repeat hfit₀ (hfit'.same hsame) hmark' j.succ_pos hb hd

/-! ### Packing -/

section Kernel

/-- Pack the cells of a side. -/
noncomputable def packSide (n : ℕ) (xs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih =>
    Nat.lor (Nat.shiftLeft ih n) (Nat.land (full n) x)) xs

/-- The cells of a packed side with at most `W` cells. -/
noncomputable def unpackSide (n W : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih x =>
    Bool.rec (motive := fun _ => List ℕ) (Nat.land (full n) x :: ih (Nat.shiftRight x n)) []
      (Nat.beq x 0)) W

/-- Pack both sides of the configurations. -/
noncomputable def Cfg.pack (n : ℕ) (s : Cfg ℕ) : Packed :=
  ⟨s.s0, s.s1, s.s2, s.c, packSide n s.l, packSide n s.r⟩

/-- The configurations with one number for each cell. -/
noncomputable def Packed.unpack (n W : ℕ) (s : Packed) : Cfg ℕ :=
  ⟨s.s0, s.s1, s.s2, s.c, unpackSide n W s.l, unpackSide n W s.r⟩

/-- The larger number of cells of the two sides. -/
noncomputable def Cfg.width (s : Cfg ℕ) : ℕ :=
  Nat.add s.l.length (Nat.sub s.r.length s.l.length)

end Kernel

theorem testBit_packSide {n i : ℕ} (hi : i < n) (xs : List ℕ) (k : ℕ) :
    (packSide n xs).testBit (k * n + i) = (xs.map fun x => x.testBit i).getD k false := by
  induction xs generalizing k with
  | nil => simp [packSide]
  | cons x xs ih =>
    change (Nat.lor (Nat.shiftLeft (packSide n xs) n) (Nat.land (full n) x)).testBit _ = _
    rw [testBit_lor, testBit_shl, testBit_land, testBit_full]
    cases k with
    | zero => simp [hi]
    | succ k =>
      have h₁ : n ≤ (k + 1) * n + i := by nlinarith
      have h₂ : (k + 1) * n + i - n = k * n + i := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [decide_eq_true h₁, h₂, ih, decide_eq_false (show ¬ (k + 1) * n + i < n by omega)]
      simp

theorem getD_unpackSide {n W i : ℕ} (hi : i < n) {x : ℕ} (hx : x < 2 ^ (W * n)) (k : ℕ) :
    ((unpackSide n W x).map fun x => x.testBit i).getD k false = x.testBit (k * n + i) := by
  induction W generalizing x k with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp [unpackSide]
  | succ W ih =>
    change ((Bool.rec (motive := fun _ => List ℕ) (Nat.land (full n) x ::
      unpackSide n W (Nat.shiftRight x n)) [] (Nat.beq x 0) : List ℕ).map _).getD k false = _
    cases h : Nat.beq x 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true h]
      simp
    | false =>
      cases k with
      | zero =>
        change (Nat.land (full n) x).testBit i = _
        rw [testBit_land, testBit_full, decide_eq_true hi, Bool.true_and, Nat.zero_mul,
          Nat.zero_add]
      | succ k =>
        refine (ih (x := Nat.shiftRight x n) ?_ k).trans ?_
        · change x >>> n < _
          rw [Nat.shiftRight_eq_div_pow]
          refine Nat.div_lt_of_lt_mul ?_
          rwa [← pow_add, show n + W * n = (W + 1) * n by ring]
        · rw [testBit_shr]
          congr 1
          ring

theorem Cfg.pack_same {n i : ℕ} (hi : i < n) (s : Cfg ℕ) : (s.lane i).Same ((s.pack n).lane n i) :=
  ⟨rfl, fun k => (getD_cells hi _ k).trans (testBit_packSide hi _ k),
    fun k => (getD_cells hi _ k).trans (testBit_packSide hi _ k)⟩

theorem Packed.unpack_same {n W i : ℕ} (hi : i < n) {s : Packed} (hs : s.Small n W) :
    (s.lane n i).Same ((s.unpack n W).lane i) :=
  ⟨rfl, fun k => (getD_unpackSide hi hs.1 k).trans (getD_cells hi _ k).symm,
    fun k => (getD_unpackSide hi hs.2 k).trans (getD_cells hi _ k).symm⟩

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

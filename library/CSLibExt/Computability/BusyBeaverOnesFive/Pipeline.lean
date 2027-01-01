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
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.KernelEval
import Mathlib.Tactic

/-!
# Putting the search together

The first levels of the search are run once; the batch of machines that wait after them is split
into parts, and each part is searched to the end on its own.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- Search the levels of `ls` and pass on the waiting machines and the hard tables. -/
noncomputable def go (ls : List (List Stage)) : Batch → Hard → (Batch → Hard → Bool) → Bool :=
  List.rec (motive := fun _ => Batch → Hard → (Batch → Hard → Bool) → Bool) (fun b h k => k b h)
    (fun l _ ih b h k => level l b fun w d => ih w (h.append d) k) ls

theorem go_sound {ls : List (List Stage)} {b : Batch} {h : Hard} {k : Batch → Hard → Bool}
    (H : go ls b h k = true) : ∃ b' h', k b' h' = true ∧
      (h'.Good → h.Good ∧ ∀ τ, τ + (ls.map duration).sum < 4098 →
        b'.Settled (τ + (ls.map duration).sum) → b.Settled τ) := by
  induction ls generalizing b h with
  | nil => exact ⟨b, h, H, fun hg => ⟨hg, fun τ _ hs => by simpa using hs⟩⟩
  | cons l ls ih =>
    obtain ⟨w, d, hwd, H₁⟩ := level_sound (k := fun w d => go ls w (h.append d) k) H
    obtain ⟨b', h', hk, H₂⟩ := ih hwd
    refine ⟨b', h', hk, fun hg => ?_⟩
    obtain ⟨hh, hset⟩ := H₂ hg
    obtain ⟨hh, hd⟩ := Hard.append_good hh
    refine ⟨hh, fun τ hτ hs => ?_⟩
    have e : ((l :: ls).map duration).sum = duration l + (ls.map duration).sum := by simp
    rw [e] at hτ hs
    exact H₁ τ (by omega) (hset _ (by omega) (by rwa [Nat.add_assoc]))
      fun i hi _ M t q _ hM _ => hd i hi M hM

/-- The lanes from `a` to `a + n - 1`. -/
noncomputable def rng (a n : ℕ) : ℕ := Nat.shiftLeft (full n) a

theorem testBit_rng (a n i : ℕ) : (rng a n).testBit i = (decide (a ≤ i) && decide (i < a + n)) := by
  unfold rng
  rw [testBit_shl, testBit_full]
  by_cases h : a ≤ i
  · simp only [h, decide_true, Bool.true_and]
    exact Bool.eq_iff_iff.mpr (by simp; omega)
  · simp [h]

/-- No tables. -/
def Hard.empty : Hard := ⟨0, Tab.none⟩

/-- The machines after their first step `1RB`. -/
def root : Batch :=
  ⟨1, ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, .all 0,
    ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, .all 0⟩, 0, 0, 0, ⟨0, 1, 0, 0, [1], []⟩⟩

theorem good_of_root_settled (h : root.Settled 1) (N : Machine 5)
    (hN : N 0 0 = (1, .right, some 1)) : Good N := by
  have hfit : TabFits (root.t.lane 0) N := by
    intro q a
    fin_cases q <;> cases a <;>
      first
      | exact .inl rfl
      | exact .inr ⟨1, rfl, (show N 0 (sym false) = _ from hN).trans rfl⟩
  have hrun : CfgFits (root.s.lane 0) (run N 1) 1 := by
    have hstep := step_of_state_some N (show (initial 5).state = some 0 from rfl)
    rw [show (initial 5).tape (initial 5).head = 0 from rfl, hN] at hstep
    refine ⟨?_, rfl, ?_, fun n => ?_, fun n => ?_⟩
    · rw [run_succ, run_zero, hstep]
    · rw [run_succ, run_zero, hstep]
      rfl
    · rw [run_succ, run_zero, hstep]
      change Function.update (fun _ => (0 : Fin 2)) 0 1 ((0 : ℤ) + 1 - 1 - n) = _
      cases n with
      | zero => rfl
      | succ n =>
        rw [Function.update_of_ne (by push_cast; omega)]
        cases n <;> rfl
    · rw [run_succ, run_zero, hstep]
      change Function.update (fun _ => (0 : Fin 2)) 0 1 ((0 : ℤ) + 1 + 1 + n) = _
      rw [Function.update_of_ne (by omega)]
      cases n <;> rfl
  refine h 0 (by decide) ?_ N 1 1 le_rfl hfit hrun
  refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun q a hq => ?_,
    fun q a q' hq => ?_, fun q hq => ?_⟩
  · fin_cases q <;> cases a <;> trivial
  · fin_cases q <;> cases a <;> fin_cases q' <;> trivial
  · fin_cases q <;> trivial

/-! ### Tables as one number -/

deriving instance DecidableEq for Ten
deriving instance DecidableEq for Tab
deriving instance DecidableEq for Hard

/-- Numbers of `n` bits as one number, the first one in the lowest digits. -/
noncomputable def packList (n : ℕ) (xs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun x _ ih j => Nat.lor (Nat.shiftLeft x (Nat.mul j n)) (ih (Nat.succ j))) xs 0

/-- The columns in a fixed order. -/
def Ten.list (t : Ten ℕ) : List ℕ :=
  [t.a0, t.a1, t.b0, t.b1, t.c0, t.c1, t.d0, t.d1, t.e0, t.e1]

/-- The columns of a table in a fixed order. -/
def Tab.list (t : Tab ℕ) : List ℕ := t.w.list ++ t.d.list ++ t.n0.list ++ t.n1.list ++ t.n2.list

/-- A list of tables as one number: the number of lanes in the low 32 bits, then the 50 columns. -/
noncomputable def Hard.pack (h : Hard) : ℕ :=
  Nat.add (Nat.mod h.n (Nat.pow 2 32)) (Nat.shiftLeft (packList h.n h.t.list) 32)

/-- Hand over a list of tables. -/
noncomputable def Hard.hand (h : Hard) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun n _ => busyBeaverOnes_five_wanted.found n) (Nat.add h.pack 1)

/-- Ten columns of `n` bits from a number. -/
noncomputable def Ten.unpack (n x j : ℕ) : Ten ℕ :=
  (fun c : ℕ → ℕ => ⟨c j, c (j + 1), c (j + 2), c (j + 3), c (j + 4), c (j + 5), c (j + 6),
    c (j + 7), c (j + 8), c (j + 9)⟩) fun i => Nat.land (Nat.shiftRight x (Nat.mul i n)) (full n)

/-- The list of tables of a number. -/
noncomputable def Hard.unpack (x : ℕ) : Hard :=
  (fun n => (fun y => ⟨n, ⟨Ten.unpack n y 0, Ten.unpack n y 10, Ten.unpack n y 20,
    Ten.unpack n y 30, Ten.unpack n y 40⟩⟩) (Nat.shiftRight x 32)) (Nat.mod x (Nat.pow 2 32))

/-! ### Batches as one number -/

deriving instance DecidableEq for Cfg
deriving instance DecidableEq for Batch

/-- The fields of a batch in a fixed order. -/
def Batch.fields (b : Batch) : List ℕ :=
  b.t.list ++ [b.u2, b.u3, b.u4, b.s.s0, b.s.s1, b.s.s2, b.s.c] ++ b.s.l ++ b.s.r

/-- A batch as one number: the number of lanes, the lengths of both sides of the tape, then the
fields. -/
noncomputable def Batch.pack (b : Batch) : ℕ :=
  Nat.add (Nat.mod b.n (Nat.pow 2 32)) (Nat.shiftLeft (Nat.add (Nat.mod b.s.l.length (Nat.pow 2 32))
    (Nat.shiftLeft (Nat.add (Nat.mod b.s.r.length (Nat.pow 2 32))
      (Nat.shiftLeft (packList b.n b.fields) 32)) 32)) 32)

/-- Hand over a batch. -/
noncomputable def Batch.hand (b : Batch) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun n _ => busyBeaverOnes_five_wanted.found n) (Nat.add b.pack 1)

/-- `k` numbers of `n` bits from position `j * n` on. -/
noncomputable def unpackList (n x : ℕ) (k : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih j => Nat.land (Nat.shiftRight x (Nat.mul j n)) (full n) :: ih (Nat.succ j)) k

/-- The batch of a number. -/
noncomputable def Batch.unpack (x : ℕ) : Batch :=
  (fun n ll lr y => (fun f : ℕ → ℕ =>
    (⟨n, ⟨⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9⟩,
      ⟨f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19⟩,
      ⟨f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29⟩,
      ⟨f 30, f 31, f 32, f 33, f 34, f 35, f 36, f 37, f 38, f 39⟩,
      ⟨f 40, f 41, f 42, f 43, f 44, f 45, f 46, f 47, f 48, f 49⟩⟩, f 50, f 51, f 52,
      ⟨f 53, f 54, f 55, f 56, unpackList n y ll 57, unpackList n y lr (57 + ll)⟩⟩ : Batch))
    fun i => Nat.land (Nat.shiftRight y (Nat.mul i n)) (full n))
  (Nat.mod x (Nat.pow 2 32)) (Nat.mod (Nat.shiftRight x 32) (Nat.pow 2 32))
  (Nat.mod (Nat.shiftRight x 64) (Nat.pow 2 32)) (Nat.shiftRight x 96)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

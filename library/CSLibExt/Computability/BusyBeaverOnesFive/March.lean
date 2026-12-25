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
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Weights
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import Mathlib.Tactic

/-!
# Cycles

A machine runs forever if after some steps it is in the same state again, with the same cells on
the right and the same nearest cells on the left, and has not left these cells to the left.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

section Kernel

/-- One step on the scanned cell `s`, with the cells `l` on the left and `r` on the right; it is
`false` if the head leaves `l` or the instruction is undefined. -/
noncomputable def marchStep (go : St → List Bool → List Bool → Bool) (t : Ten Ins) (q : St)
    (l : List Bool) (s : Bool) (r : List Bool) : Bool :=
  Ins.rec (motive := fun _ => Bool) false (fun w d q' => Bool.rec (motive := fun _ => Bool)
    (List.rec (motive := fun _ => Bool) false (fun s' l' _ => go q' l' (s' :: w :: r)) l)
    (go q' (w :: l) r) d) (look t q s)

/-- Take `n` steps and pass on the configuration; there are blank cells right of `r`. -/
noncomputable def march (t : Ten Ins) (k : St → List Bool → List Bool → Bool) (n : ℕ) :
    St → List Bool → List Bool → Bool :=
  Nat.rec (motive := fun _ => St → List Bool → List Bool → Bool) k (fun _ ih q l r =>
    List.rec (motive := fun _ => Bool) (marchStep ih t q l false [])
      (fun s r' _ => marchStep ih t q l s r') r) n

/-- `n` blank cells. -/
noncomputable def blanks (n : ℕ) : List Bool :=
  Nat.rec (motive := fun _ => List Bool) [] (fun _ ih => false :: ih) n

/-- The first `n` cells. -/
noncomputable def nearest (n : ℕ) : List Bool → List Bool :=
  Nat.rec (motive := fun _ => List Bool → List Bool) (fun _ => []) (fun _ ih l =>
    List.rec (motive := fun _ => List Bool) [] (fun b l' _ => b :: ih l') l) n

/-- Whether the cells `l` start with `u`. -/
noncomputable def startsWith (u : List Bool) : List Bool → Bool :=
  List.rec (motive := fun _ => List Bool → Bool) (fun _ => true) (fun b _ ih l =>
    List.rec (motive := fun _ => Bool) false (fun b' l' _ => and (sameBit b b') (ih l')) l) u

/-- Whether the cells `r` and `r'` are equal, up to blank cells at the end. -/
noncomputable def sameCells (r : List Bool) : List Bool → Bool :=
  List.rec (motive := fun _ => List Bool → Bool)
    (fun r' => List.rec (motive := fun _ => Bool) true (fun b _ ih => and (not b) ih) r')
    (fun b _ ih r' => List.rec (motive := fun _ => Bool) (and (not b) (ih []))
      (fun b' r'' _ => and (sameBit b b') (ih r'')) r') r

/-- After `a` steps, which start with `N` blank cells on the left, the machine is in a cycle of
`n + 1` steps in which the head stays within the `j` nearest cells on the left. -/
noncomputable def cycleCheck (t : Ten Ins) (N a j n : ℕ) : Bool :=
  march t (fun q l r => (fun u => march t (fun q' l' r' =>
    and (same q q') (and (startsWith u l') (sameCells r r'))) (Nat.succ n) q u r) (nearest j l))
    a .a (blanks N) []

end Kernel

theorem march_sound {t : Ten Ins} {k : St → List Bool → List Bool → Bool} {n : ℕ} {q : St}
    {l r : List Bool} (h : march t k n q l r = true) : ∃ q' l' r', k q' l' r' = true ∧
      ∀ L, t.program.go n ⟨l ++ L, q.fin, r⟩ = some ⟨l' ++ L, q'.fin, r'⟩ := by
  induction n generalizing q l r with
  | zero => exact ⟨q, l, r, h, fun _ => rfl⟩
  | succ n ih =>
    have h : marchStep (march t k n) t q l (r.headD false) r.tail = true := by
      cases r <;> exact h
    unfold marchStep at h
    have hl := look_eq t q (r.headD false)
    generalize look t q (r.headD false) = i at h hl
    cases i with
    | stop => exact absurd h (by simp)
    | go w d q' =>
      have hP : t.program q.fin (r.headD false) = some (w, d, q'.fin) := by
        rw [Ten.program, ← hl]
        rfl
      have step : ∀ L c, Program.act L r (some (w, d, q'.fin)) = some c →
          t.program.go (n + 1) ⟨L, q.fin, r⟩ = t.program.go n c := fun L c hc => by
        change (t.program.next ⟨L, q.fin, r⟩).bind _ = _
        rw [Program.next, hP, hc]
        rfl
      cases d with
      | true =>
        obtain ⟨q₁, l₁, r₁, hk, H⟩ := ih (show march t k n q' (w :: l) r.tail = true from h)
        exact ⟨q₁, l₁, r₁, hk, fun L => (step _ _ rfl).trans (H L)⟩
      | false =>
        cases l with
        | nil => exact absurd h (by simp)
        | cons s' l =>
          obtain ⟨q₁, l₁, r₁, hk, H⟩ :=
            ih (show march t k n q' l (s' :: w :: r.tail) = true from h)
          exact ⟨q₁, l₁, r₁, hk, fun L => (step _ _ rfl).trans (H L)⟩

theorem blanks_eq (n : ℕ) : blanks n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (false :: ·) ih

theorem nearest_append (n : ℕ) (l : List Bool) : ∃ v, l = nearest n l ++ v := by
  induction n generalizing l with
  | zero => exact ⟨l, rfl⟩
  | succ n ih =>
    cases l with
    | nil => exact ⟨[], rfl⟩
    | cons b l =>
      obtain ⟨v, hv⟩ := ih l
      exact ⟨v, congrArg (b :: ·) hv⟩

theorem startsWith_sound {u l : List Bool} (h : startsWith u l = true) : ∃ v, l = u ++ v := by
  induction u generalizing l with
  | nil => exact ⟨l, rfl⟩
  | cons b u ih =>
    cases l with
    | nil => exact absurd h (by simp [startsWith])
    | cons b' l =>
      obtain ⟨hb, h⟩ := Bool.and_eq_true_iff.mp
        (show and (sameBit b b') (startsWith u l) = true from h)
      obtain ⟨v, rfl⟩ := ih h
      exact ⟨v, by rw [sameBit_eq hb]; rfl⟩

theorem sameCells_sound {r r' : List Bool} (h : sameCells r r' = true) (n : ℕ) :
    r'.getD n false = r.getD n false := by
  induction r generalizing r' n with
  | nil =>
    induction r' generalizing n with
    | nil => rfl
    | cons b r' ih =>
      obtain ⟨hb, h⟩ := Bool.and_eq_true_iff.mp (show and (not b) (sameCells [] r') = true from h)
      cases n with
      | zero => simpa using hb
      | succ n => simpa using ih h n
  | cons b r ih =>
    cases r' with
    | nil =>
      obtain ⟨hb, h⟩ := Bool.and_eq_true_iff.mp (show and (not b) (sameCells r []) = true from h)
      cases n with
      | zero => simpa using hb
      | succ n => simpa using ih h n
    | cons b' r' =>
      obtain ⟨hb, h⟩ := Bool.and_eq_true_iff.mp
        (show and (sameBit b b') (sameCells r r') = true from h)
      cases n with
      | zero => simpa using (sameBit_eq hb).symm
      | succ n => simpa using ih h n

theorem not_halts_of_cycleCheck {t : Ten Ins} {N a j n : ℕ} (h : cycleCheck t N a j n = true)
    {M : Machine 5} (hM : t.program.Fits M) : ¬ Halts M := by
  obtain ⟨q, l, r, hk, H⟩ := march_sound h
  obtain ⟨q', l', r', hk', H'⟩ := march_sound hk
  simp only [Bool.and_eq_true_iff] at hk'
  obtain ⟨hq, hl, hr⟩ := hk'
  obtain rfl := same_eq hq
  obtain ⟨v, hv⟩ := nearest_append j l
  obtain ⟨v', rfl⟩ := startsWith_sound hl
  refine hM.not_halts (q₀ := 0) (fun c => ∃ L, c = ⟨nearest j l ++ L, q.fin, r⟩)
    ⟨_, ?_, v, rfl⟩ ?_
  · rw [← hv]
    refine .trans (.congr (l' := blanks N ++ []) 0 (fun n => ?_) fun _ => rfl) ?_
    · rw [List.append_nil, blanks_eq]
      by_cases hn : n < N <;> simp [hn]
    · have := H []
      rw [List.append_nil l] at this
      exact .of a this
  · rintro _ ⟨L, rfl⟩
    refine ⟨_, .trans (.of n (H' L)) (.congr (l' := nearest j l ++ (v' ++ L)) (r' := r) _
      (fun n => by rw [List.append_assoc]) (sameCells_sound hr)), _, rfl⟩

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

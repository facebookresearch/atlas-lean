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
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cascade
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeRun
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeSound
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeMacro
import Mathlib.Tactic

/-!
# Checking macros and the run of the cascade machine

A table of macros is checked one by one: each macro is run on its own items with the macros before
it. The final behaviour of the machine is a cycle that uses up a long counter; it is described by a
family of macros. The run itself consists of events, at which a particle leaves the right end of the
tape with the wrong phase.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

open Cslib.BusyBeaver Program

section Kernel

/-- Two rows are the same. -/
noncomputable def eqZone (r : Zone) : Zone → Bool :=
  Zone.rec (motive := fun _ => Zone → Bool)
    (fun k r' => Zone.rec (motive := fun _ => Bool) (Nat.beq k) (fun _ => false)
      (fun _ _ _ _ => false) (fun _ => false) r')
    (fun n r' => Zone.rec (motive := fun _ => Bool) (fun _ => false) (Nat.beq n)
      (fun _ _ _ _ => false) (fun _ => false) r')
    (fun _ _ iha ihb r' => Zone.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false)
      (fun a b _ _ => and (iha a) (ihb b)) (fun _ => false) r')
    (fun i r' => Zone.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false)
      (fun _ _ _ _ => false) (Nat.beq i) r') r

/-- Everything that is described by `y` is described by `x`. -/
noncomputable def covers (x : Items) : Items → Bool :=
  Items.rec (motive := fun _ => Items → Bool)
    (fun y => Items.rec (motive := fun _ => Bool) true false false (fun _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) y)
    (fun _ => true)
    (fun y => Items.rec (motive := fun _ => Bool) false false true (fun _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) y)
    (fun a _ ih y => Items.rec (motive := fun _ => Bool) false false false
      (fun a' y _ => and (Nat.beq a a') (ih y)) (fun _ _ _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) y)
    (fun d c _ ih y => Items.rec (motive := fun _ => Bool) false false false (fun _ _ _ => false)
      (fun d' c' y _ => and (Nat.beq d d') (and (Nat.beq c c') (ih y))) (fun _ _ _ => false)
      (fun _ _ _ => false) y)
    (fun r _ ih y => Items.rec (motive := fun _ => Bool) false false false (fun _ _ _ => false)
      (fun _ _ _ _ => false) (fun r' y _ => and (eqZone r r') (ih y))
      (fun _ _ _ => false) y)
    (fun r _ ih y => Items.rec (motive := fun _ => Bool) false false false (fun _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ => false)
      (fun r' y _ => and (eqZone r r') (ih y)) y) x

/-- The macros before the number `k`. -/
noncomputable def below (T : Table) (k i : ℕ) : Macro := pickB (Nat.blt i k) (look T i) .none

/-- Run a macro on its own items and compare the result. -/
noncomputable def checkMacro (T R : ℕ → Macro) (n : ℕ) (h : Hints) (M : Macro) : Bool :=
  Macro.rec (motive := fun _ => Bool) true
    (fun b t b' p x => and (Nat.ble 1 b) (Outcome.rec (motive := fun _ => Bool) false
      (fun _ f y => and (Nat.beq f (Nat.mul 1024 b')) (covers x y)) (fun _ _ _ _ => false)
      (fun _ _ _ => false) (run T R n h (Nat.mul 1024 b) t p)))
    (fun b t e p x => and (Nat.ble 1 b) (Outcome.rec (motive := fun _ => Bool) false
      (fun _ _ _ => false) (fun _ t' f y => and (Nat.beq t' 1)
        (and (Nat.beq f (Nat.mul 1024 e)) (covers x y)))
      (fun _ _ _ => false) (run T R n h (Nat.mul 1024 b) (Nat.succ t) p))) M

/-- Check the macros from the number `i` on, with one list of hints for each. -/
noncomputable def checkFrom (T : Table) (R : ℕ → Macro) (n : ℕ) (hs : List Hints) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun h _ ih i => and (checkMacro (below T i) R n h (look T i)) (ih (Nat.succ i))) hs

/-- `k` events from `x` to `x₁`. -/
noncomputable def events (T R : ℕ → Macro) (n : ℕ) (x₁ : Items) (k : ℕ) : Hints → Items → Bool :=
  Nat.rec (motive := fun _ => Hints → Items → Bool) (fun _ x => covers x₁ x)
    (fun _ ih h x => Outcome.rec (motive := fun _ => Bool) false (fun _ _ _ => false)
      (fun h _ e y => ih h (.digit 2 e y)) (fun _ _ _ => false)
      (run T R n h 2048 (Nat.pow 2 115) x)) k

end Kernel

/-! ### Comparing lists -/

theorem eqZone_eq {r r' : Zone} (h : eqZone r r' = true) : r = r' := by
  induction r generalizing r' with
  | leaf k =>
    cases r' with
    | leaf k' => rw [Nat.eq_of_beq_eq_true h]
    | pow _ => exact Bool.noConfusion h
    | node _ _ => exact Bool.noConfusion h
    | var _ => exact Bool.noConfusion h
  | pow n =>
    cases r' with
    | pow n' => rw [Nat.eq_of_beq_eq_true h]
    | leaf _ => exact Bool.noConfusion h
    | node _ _ => exact Bool.noConfusion h
    | var _ => exact Bool.noConfusion h
  | node a b iha ihb =>
    cases r' with
    | node a' b' =>
      obtain ⟨h₁, h₂⟩ := and_true_iff h
      rw [iha h₁, ihb h₂]
    | leaf _ => exact Bool.noConfusion h
    | pow _ => exact Bool.noConfusion h
    | var _ => exact Bool.noConfusion h
  | var i =>
    cases r' with
    | var i' => rw [Nat.eq_of_beq_eq_true h]
    | leaf _ => exact Bool.noConfusion h
    | pow _ => exact Bool.noConfusion h
    | node _ _ => exact Bool.noConfusion h

theorem covers_spec {ρ : Val} {x y : Items} {L : List Bool} (h : covers x y = true)
    (hy : Sat ρ y L) : Sat ρ x L := by
  induction x generalizing y L with
  | hole => cases y <;> first | exact hy | exact Bool.noConfusion h
  | any => trivial
  | blank => cases y <;> first | exact hy | exact Bool.noConfusion h
  | stat a x ih =>
    cases y with
    | stat a' y =>
      obtain ⟨h₁, h₂⟩ := and_true_iff h
      obtain rfl := Nat.eq_of_beq_eq_true h₁
      obtain ⟨l, hy, rfl⟩ := hy
      exact ⟨l, ih h₂ hy, rfl⟩
    | hole => exact Bool.noConfusion h
    | any => exact Bool.noConfusion h
    | blank => exact Bool.noConfusion h
    | digit _ _ _ => exact Bool.noConfusion h
    | zone _ _ => exact Bool.noConfusion h
    | comb _ _ => exact Bool.noConfusion h
  | digit d c x ih =>
    cases y with
    | digit d' c' y =>
      obtain ⟨h₁, h₂⟩ := and_true_iff h
      obtain ⟨h₂, h₃⟩ := and_true_iff h₂
      obtain rfl := Nat.eq_of_beq_eq_true h₁
      obtain rfl := Nat.eq_of_beq_eq_true h₂
      obtain ⟨hd, l, hy, rfl⟩ := hy
      exact ⟨hd, l, ih h₃ hy, rfl⟩
    | hole => exact Bool.noConfusion h
    | any => exact Bool.noConfusion h
    | blank => exact Bool.noConfusion h
    | stat _ _ => exact Bool.noConfusion h
    | zone _ _ => exact Bool.noConfusion h
    | comb _ _ => exact Bool.noConfusion h
  | zone r x ih =>
    cases y with
    | zone r' y =>
      obtain ⟨h₁, h₂⟩ := and_true_iff h
      obtain rfl := eqZone_eq h₁
      obtain ⟨hr, l, hy, rfl⟩ := hy
      exact ⟨hr, l, ih h₂ hy, rfl⟩
    | hole => exact Bool.noConfusion h
    | any => exact Bool.noConfusion h
    | blank => exact Bool.noConfusion h
    | stat _ _ => exact Bool.noConfusion h
    | digit _ _ _ => exact Bool.noConfusion h
    | comb _ _ => exact Bool.noConfusion h
  | comb r x ih =>
    cases y with
    | comb r' y =>
      obtain ⟨h₁, h₂⟩ := and_true_iff h
      obtain rfl := eqZone_eq h₁
      obtain ⟨hr, l, hy, rfl⟩ := hy
      exact ⟨hr, l, ih h₂ hy, rfl⟩
    | hole => exact Bool.noConfusion h
    | any => exact Bool.noConfusion h
    | blank => exact Bool.noConfusion h
    | stat _ _ => exact Bool.noConfusion h
    | digit _ _ _ => exact Bool.noConfusion h
    | zone _ _ => exact Bool.noConfusion h

/-! ### Tables of macros -/

section Tables

variable {T R : ℕ → Macro}

theorem checkMacro_spec (hT : ∀ i, (T i).Valid) (hR : ∀ i, (R i).Valid) {n : ℕ} {h : Hints}
    {M : Macro} (hM : checkMacro T R n h M = true) : M.Valid := by
  cases M with
  | none => trivial
  | good b t b' p x =>
    intro ρ L hL
    obtain ⟨hb, hM⟩ := and_true_iff hM
    have hb' : ρ.of (Nat.mul 1024 b) = b := of_mul ρ b
    have S := run_spec hT hR ρ n h (Nat.mul 1024 b) t p L (by rw [hb']; exact le_of_ble hb) hL
    revert hM S
    generalize run T R n h (Nat.mul 1024 b) t p = o
    intro hM S
    cases o with
    | done k f y =>
      obtain ⟨h₁, h₂⟩ := and_true_iff hM
      obtain rfl := Nat.eq_of_beq_eq_true h₁
      obtain ⟨L', h₃, h₄⟩ := S
      rw [hb', show ρ.of (Nat.mul 1024 b') = b' from of_mul ρ b'] at h₄
      exact ⟨L', covers_spec h₂ h₃, h₄⟩
    | fail => exact Bool.noConfusion hM
    | wrong _ _ _ _ => exact Bool.noConfusion hM
    | used _ _ _ => exact Bool.noConfusion hM
  | bad b t e p x =>
    intro ρ L hL
    obtain ⟨hb, hM⟩ := and_true_iff hM
    have hb' : ρ.of (Nat.mul 1024 b) = b := of_mul ρ b
    have S := run_spec hT hR ρ n h (Nat.mul 1024 b) (Nat.succ t) p L
      (by rw [hb']; exact le_of_ble hb) hL
    revert hM S
    generalize run T R n h (Nat.mul 1024 b) (Nat.succ t) p = o
    intro hM S
    cases o with
    | wrong k t' f y =>
      obtain ⟨h₁, h₂⟩ := and_true_iff hM
      obtain ⟨h₂, h₃⟩ := and_true_iff h₂
      obtain rfl := Nat.eq_of_beq_eq_true h₁
      obtain rfl := Nat.eq_of_beq_eq_true h₂
      obtain ⟨t₀, b₁, L₁, L', h₄, -, h₅, h₆, h₇⟩ := S
      obtain rfl : t₀ = t := by omega
      rw [hb'] at h₆ h₇
      rw [show ρ.of (Nat.mul 1024 e) = e from of_mul ρ e] at h₇
      exact ⟨b₁, L₁, L', covers_spec h₃ h₅, h₆, h₇⟩
    | fail => exact Bool.noConfusion hM
    | done _ _ _ => exact Bool.noConfusion hM
    | used _ _ _ => exact Bool.noConfusion hM

/-- The macros with numbers below `k` are valid. -/
def ValidTo (T : Table) (k : ℕ) : Prop := ∀ i < k, (look T i).Valid

theorem ValidTo.below {T : Table} {k : ℕ} (h : ValidTo T k) (i : ℕ) :
    (cascade.below T k i).Valid := by
  unfold cascade.below
  cases hi : Nat.blt i k with
  | false => trivial
  | true => exact h i (le_of_ble hi)

theorem checkFrom_spec {T : Table} (hR : ∀ i, (R i).Valid) {n : ℕ} {hs : List Hints} {k : ℕ}
    (hT : ValidTo T k) (h : checkFrom T R n hs k = true) : ValidTo T (k + hs.length) := by
  induction hs generalizing k with
  | nil => exact hT
  | cons h₀ hs ih =>
    obtain ⟨h₁, h₂⟩ := and_true_iff h
    have := checkMacro_spec hT.below hR h₁
    rw [List.length_cons, show k + (hs.length + 1) = k + 1 + hs.length by omega]
    refine ih (fun i hi => ?_) h₂
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hT i hi
    · exact this

end Tables

/-! ### The final cycle -/

/-- The items behind the counter that is used up in the final cycle; every number is 1024 times
the number of words. -/
def cycleTail : Items := .stat 3072 <| .digit 2 75776 <| .stat 1024 <| .digit 1 15817728 <|
  .stat 1024 <| .stat 3812352 <| .digit 3 27103232 <| .stat 12690432 <| .digit 0 22664192 <|
  .stat 14910464 <| .digit 0 21554176 <| .stat 15465472 <| .digit 2 21276672 <|
  .stat 15602688 <| .digit 1 21208064 <| .stat 15637504 <| .digit 3 21190656 <|
  .stat 15645696 <| .digit 3 21186560 <| .stat 15647744 <| .digit 1 21185536 .any

/-- One period of the final cycle. -/
def period : Macro := .good 1 215779 601 (.digit 1 110584833 cycleTail)
  (.stat 3150848 <| .stat 6300672 <| .stat 147747840 <| .stat 63132672 <| .stat 1024 <|
    .digit 1 103425 cycleTail)

/-- The row that one period puts in front of the counter. -/
def periodRow : Zone := .node (.leaf 1537) (.node (.leaf 3075) (.node (.leaf 72141) (.leaf 30825)))

/-- `n` periods of the final cycle. -/
noncomputable def periods (n : ℕ) : Macro :=
  pickB (Nat.beq n 0) .none (.good 1 (Nat.mul 215779 n) 601
    (.digit 1 (Nat.add (Nat.mul 110481408 n) 103425) cycleTail)
    (.zone (optNode (optPow (Nat.pred n)) periodRow) (.stat 1024 (.digit 1 103425 cycleTail))))

/-- All numbers are known. -/
def Items.Plain : Items → Prop
  | .any => True
  | .stat a x => a % 1024 = 0 ∧ x.Plain
  | .digit _ c x => c % 1024 = 0 ∧ x.Plain
  | _ => False

theorem Sat.change {ρ ρ' : Val} {x : Items} {L : List Bool} (hx : x.Plain) (h : Sat ρ x L) :
    Sat ρ' x L := by
  have key : ∀ a : ℕ, a % 1024 = 0 → ρ.of a = ρ'.of a := fun a ha => by
    unfold Val.of
    rw [ite_eq_left ha, ite_eq_left ha]
  induction x generalizing L with
  | any => trivial
  | stat a x ih =>
    obtain ⟨l, h, rfl⟩ := h
    exact ⟨l, ih hx.2 h, by rw [key a hx.1]⟩
  | digit d c x ih =>
    obtain ⟨hd, l, h, rfl⟩ := h
    exact ⟨hd, l, ih hx.2 h, by rw [key c hx.1]⟩
  | hole => exact hx.elim
  | blank => exact hx.elim
  | zone _ _ => exact hx.elim
  | comb _ _ => exact hx.elim

theorem cycleTail_plain : cycleTail.Plain := by
  simp [cycleTail, Items.Plain]

/-- The rows of `n` periods. -/
def periodRows (n : ℕ) : List ℕ := (List.replicate n [1537, 3075, 72141, 30825, 299]).flatten

theorem Runs.periods (h : period.Valid) (ρ : Val) (n v : ℕ) {l : List Bool}
    (hl : Sat ρ cycleTail l) : ∃ l', Sat ρ cycleTail l' ∧
      Runs true (215779 * (n + 1)) 1 (dig 1 (w (107892 * (n + 1) + 101 + 2 * v) l)) 601
        (statCells (periodRows n ++ [1537, 3075, 72141, 30825])
          (sep (w 1 (dig 1 (w (101 + 2 * v) l'))))) := by
  have one : ∀ v l, Sat ρ cycleTail l → ∃ l', Sat ρ cycleTail l' ∧
      Runs true 215779 1 (dig 1 (w (107993 + 2 * v) l)) 601
        (statCells [1537, 3075, 72141, 30825] (sep (w 1 (dig 1 (w (101 + 2 * v) l'))))) := by
    intro v l hl
    obtain ⟨L', h₁, h₂⟩ := h ⟨fun _ => v, fun _ => [], []⟩ (dig 1 (w (107993 + 2 * v) l))
      ⟨by omega, l, hl.change cycleTail_plain, rfl⟩
    obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, l', h₃, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h₁
    exact ⟨l', h₃.change cycleTail_plain, h₂⟩
  induction n generalizing l with
  | zero => exact one v l hl
  | succ n ih =>
    obtain ⟨l₁, h₁, h₂⟩ := one (v + 53946 * (n + 1)) l hl
    obtain ⟨l₂, h₃, h₄⟩ := ih h₁
    refine ⟨l₂, h₃, ?_⟩
    rw [show 107892 * (n + 1) + 101 + 2 * v = 101 + 2 * (v + 53946 * (n + 1)) by ring] at h₄
    have h₅ := row_static h₄ [1537, 3075, 72141, 30825] 600
    rw [show 107892 * (n + 1 + 1) + 101 + 2 * v = 107993 + 2 * (v + 53946 * (n + 1)) by ring,
      show 215779 * (n + 1 + 1) = 215779 + 215779 * (n + 1) by ring]
    refine h₂.trans ?_
    rw [show periodRows (n + 1) = [1537, 3075, 72141, 30825] ++ [299] ++ periodRows n from rfl,
      List.append_assoc, statCells_append, statCells_append]
    exact h₅

theorem periods_valid (h : period.Valid) (n : ℕ) : (cascade.periods n).Valid := by
  cases n with
  | zero => trivial
  | succ n =>
    intro ρ L hL
    obtain ⟨-, l, hl, rfl⟩ := hL
    obtain ⟨l', h₁, h₂⟩ := Runs.periods h ρ n (ρ.num 1) hl
    have h₃ : ρ.of (Nat.add (Nat.mul 110481408 (n + 1)) 103425) =
        107892 * (n + 1) + 101 + 2 * ρ.num 1 := by
      change ρ.of (110481408 * (n + 1) + 103425) = _
      rw [show 110481408 * (n + 1) + 103425 = 1 + 1024 * (107892 * (n + 1) + 101) by ring, of_add]
      change 1 / 1024 + 2 * (if 1 % 1024 = 0 then 0 else ρ.num (1 % 1024)) + _ = _
      norm_num
      ring
    rw [h₃]
    refine ⟨_, ⟨full_optNode ρ (full_optPow ρ n) ⟨trivial, trivial, trivial, trivial⟩, _,
      sat_stat (sat_digit (n := 101 + 2 * ρ.num 1) h₁ (by omega) ?_) (of_one ρ), ?_⟩, h₂⟩
    · change 103425 / 1024 + 2 * (if 103425 % 1024 = 0 then 0 else ρ.num (103425 % 1024)) = _
      norm_num
    · change _ = statCells ((optNode (optPow n) periodRow).den ρ) _
      rw [den_optNode, den_optPow]
      rfl

/-! ### The right end of the tape -/

/-- A particle comes over `b` words to `L`; to its right there is one more word. -/
def atEnd (b : ℕ) (L : List Bool) : Conf := back L 1 (w b (w 1 []))

theorem end_A (L : List Bool) : cascade.Reach ⟨true :: L, 0, []⟩ (back L 1 (w 1 [])) := .of 4 rfl

theorem end_C (L : List Bool) : cascade.Reach₁ ⟨true :: L, 2, []⟩ (back (true :: L) 1 (w 1 [])) :=
  .of 4 rfl

theorem One.atEnd {b h : ℕ} {L L' : List Bool} (H : One false b h L L') :
    cascade.Reach (cascade.atEnd b L) (cascade.atEnd (h + 1) L') := by
  have h₁ := (end_A (w 1 (w h L'))).trans ((back_w 1 _ _).trans (back_w h L' _))
  rw [← w_add h 1] at h₁
  exact (H (w 1 [])).trans ((word false (w h L') []).trans h₁)

/-- A particle with the wrong phase at the right end makes a new digit. -/
theorem One.event {b h : ℕ} {L L' : List Bool} (H : One true b h L L') :
    cascade.Reach₁ (cascade.atEnd b L) (cascade.atEnd 2 (dig 2 (w h L'))) := by
  have h₁ : cascade.Reach (back (true :: w 1 (w h L')) 1 (w 1 []))
      ⟨true :: mid (w 1 (w h L')), 0, []⟩ :=
    one_digit (b := 0) (w 1 (w h L')) []
  have h₂ : cascade.Reach (back (mid (w 1 (w h L'))) 1 (w 1 []))
      ⟨true :: w 2 (true :: true :: w h L'), 0, []⟩ := one_mid 1 h L' []
  have h₃ := (end_A (w 2 (true :: true :: w h L'))).trans (back_w 2 _ _)
  exact ((H (w 1 [])).trans (word true (w h L') [])).trans₁ ((end_C _).trans (h₁.trans
    ((end_A _).trans (h₂.trans h₃))))

theorem Runs.atEnd {t b b' : ℕ} {L L' : List Bool} (H : Runs false t b L b' L') :
    cascade.Reach (cascade.atEnd b L) (cascade.atEnd b' L') := by
  induction t generalizing b L with
  | zero =>
    obtain ⟨rfl, rfl⟩ := H
    exact .refl _
  | succ t ih =>
    obtain ⟨h, M, h₁, h₂⟩ := H
    exact h₁.atEnd.trans (ih h₂)

theorem events_spec {T R : ℕ → Macro} (hT : ∀ i, (T i).Valid) (hR : ∀ i, (R i).Valid) (ρ : Val)
    {n k : ℕ} {h : Hints} {x x₁ : Items} {L : List Bool} (hx : Sat ρ x L)
    (hk : events T R n x₁ k h x = true) :
    ∃ L₁, Sat ρ x₁ L₁ ∧ cascade.Reach (cascade.atEnd 2 L) (cascade.atEnd 2 L₁) ∧
      (1 ≤ k → cascade.Reach₁ (cascade.atEnd 2 L) (cascade.atEnd 2 L₁)) := by
  induction k generalizing h x L with
  | zero => exact ⟨L, covers_spec hk hx, .refl _, fun h => absurd h (by omega)⟩
  | succ k ih =>
    have S := run_spec hT hR ρ n h 2048 (Nat.pow 2 115) x L (by rw [of_two]; omega) hx
    change Outcome.rec (motive := fun _ => Bool) false (fun _ _ _ => false)
      (fun h _ e y => events T R n x₁ k h (.digit 2 e y)) (fun _ _ _ => false)
      (run T R n h 2048 (Nat.pow 2 115) x) = true at hk
    revert hk S
    generalize run T R n h 2048 (Nat.pow 2 115) x = o
    intro S hk
    cases o with
    | wrong h' t e y =>
      rw [of_two] at S
      obtain ⟨t₀, b₁, L', L₂, -, -, h₁, h₂, h₃⟩ := S
      obtain ⟨L₁, h₄, h₅, -⟩ := ih (sat_digit h₁ (by omega) rfl) hk
      have h₆ := (Runs.atEnd h₂).trans₁ (h₃.event.trans h₅)
      exact ⟨L₁, h₄, h₆.reach, fun _ => h₆⟩
    | fail => exact Bool.noConfusion hk
    | done _ _ _ => exact Bool.noConfusion hk
    | used _ _ _ => exact Bool.noConfusion hk

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

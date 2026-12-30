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
import Mathlib.Tactic

/-!
# Tables for runs of one machine

The kernel runs a machine on lists of cells. For this the code of its table is turned into ten
instructions with states of their own type, so that one step takes only a few reductions.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- The states. -/
inductive St
  | a | b | c | d | e

/-- The number of a state. -/
def St.fin : St → Fin 5
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4

/-- An instruction. -/
inductive Ins
  | stop
  | go (w d : Bool) (q : St)

/-- The written symbol, the movement and the next state of an instruction. -/
def Ins.act : Ins → Option (Bool × Bool × Fin 5)
  | .stop => none
  | .go w d q => some (w, d, q.fin)

/-- The instruction of the mirror image. -/
def Ins.flip : Ins → Ins
  | .stop => .stop
  | .go w d q => .go w (!d) q

section Kernel

variable {γ : Type}

/-- Evaluate a number before going on. -/
noncomputable def lit (x : ℕ) (k : ℕ → γ) : γ :=
  Nat.rec (motive := fun _ => γ) (k 0) (fun n _ => k (Nat.succ n)) x

/-- The instruction of the state `q` for the symbol `s`. -/
noncomputable def look (t : Ten Ins) (q : St) (s : Bool) : Ins :=
  St.rec (motive := fun _ => Ins) (Bool.rec (motive := fun _ => Ins) t.a0 t.a1 s)
    (Bool.rec (motive := fun _ => Ins) t.b0 t.b1 s) (Bool.rec (motive := fun _ => Ins) t.c0 t.c1 s)
    (Bool.rec (motive := fun _ => Ins) t.d0 t.d1 s)
    (Bool.rec (motive := fun _ => Ins) t.e0 t.e1 s) q

/-- Whether two states are equal. -/
noncomputable def same (q q' : St) : Bool :=
  St.rec (motive := fun _ => Bool)
    (St.rec (motive := fun _ => Bool) true false false false false q')
    (St.rec (motive := fun _ => Bool) false true false false false q')
    (St.rec (motive := fun _ => Bool) false false true false false q')
    (St.rec (motive := fun _ => Bool) false false false true false q')
    (St.rec (motive := fun _ => Bool) false false false false true q') q

/-- Whether two truth values are equal. -/
noncomputable def sameBit (b b' : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false b') b' b

/-- Turn a number into a state. -/
noncomputable def withSt (n : ℕ) (k : St → γ) : γ :=
  pickB (Nat.beq n 1) (k .a) (pickB (Nat.beq n 2) (k .b) (pickB (Nat.beq n 3) (k .c)
    (pickB (Nat.beq n 4) (k .d) (k .e))))

/-- Turn the digits of an instruction into the instruction and its mirror image. -/
noncomputable def withIns (I : ℕ) (k : Ins → Ins → γ) : γ :=
  pickB (Nat.blt I 4) (k .stop .stop) (withSt (Nat.div I 4) fun q =>
    pickB (Nat.beq (Nat.mod I 2) 1)
      (pickB (Nat.beq (Nat.mod (Nat.div I 2) 2) 1) (k (.go true true q) (.go true false q))
        (k (.go true false q) (.go true true q)))
      (pickB (Nat.beq (Nat.mod (Nat.div I 2) 2) 1) (k (.go false true q) (.go false false q))
        (k (.go false false q) (.go false true q))))

/-- Turn the code of a table into the table and its mirror image. -/
noncomputable def withTable (T : ℕ) (k : Ten Ins → Ten Ins → γ) : γ :=
  withIns (digits T 1 0) fun a0 a0' => withIns (digits T 1 1) fun a1 a1' =>
  withIns (digits T 2 0) fun b0 b0' => withIns (digits T 2 1) fun b1 b1' =>
  withIns (digits T 3 0) fun c0 c0' => withIns (digits T 3 1) fun c1 c1' =>
  withIns (digits T 4 0) fun d0 d0' => withIns (digits T 4 1) fun d1 d1' =>
  withIns (digits T 5 0) fun e0 e0' => withIns (digits T 5 1) fun e1 e1' =>
  k ⟨a0, a1, b0, b1, c0, c1, d0, d1, e0, e1⟩ ⟨a0', a1', b0', b1', c0', c1', d0', d1', e0', e1'⟩

/-- The number of undefined instructions. -/
noncomputable def gaps (T : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun c ih => Nat.add ih (Nat.add
    (pickB (Nat.blt (digits T (Nat.succ c) 0) 4) 1 0)
    (pickB (Nat.blt (digits T (Nat.succ c) 1) 4) 1 0))) 5

end Kernel

/-! ### The machine of a table -/

/-- The machine with the given instructions. -/
def Ten.program (t : Ten Ins) : Program := fun q a => (t.at q a).act

theorem lit_eq {γ : Type} (x : ℕ) (k : ℕ → γ) : lit x k = k x := by cases x <;> rfl

theorem look_eq (t : Ten Ins) (q : St) (s : Bool) : look t q s = t.at q.fin s := by
  cases q <;> cases s <;> rfl

theorem same_eq {q q' : St} (h : same q q' = true) : q = q' := by
  cases q <;> cases q' <;> first | rfl | exact absurd h (by decide)

theorem sameBit_eq {b b' : Bool} (h : sameBit b b' = true) : b = b' := by
  cases b <;> cases b' <;> first | rfl | exact absurd h (by decide)

/-- The instruction of the machine for a state and a symbol, when it is defined in the code. -/
theorem fits_digits {T : ℕ} {M : Machine 5} (hM : TabFits (codeTab T) M) (q : Fin 5) (a : Bool) :
    digits T (q.val + 1) a.toNat < 4 ∨ ∃ q' : Fin 5,
      digits T (q.val + 1) a.toNat / 4 = q'.val + 1 ∧
      M q (sym a) = (sym (decide (digits T (q.val + 1) a.toNat % 2 = 1)),
        dir (decide (digits T (q.val + 1) a.toNat / 2 % 2 = 1)), some q') := by
  obtain ⟨h1, h2, h3⟩ := codeTab_at T q a
  have hI : digits T (q.val + 1) a.toNat < 32 := Nat.mod_lt _ (by omega)
  rcases hM q a with h | ⟨q', hc, h⟩
  · left
    rw [h3] at h
    revert h
    generalize digits T (q.val + 1) a.toNat = I at *
    interval_cases I <;> decide
  · right
    rw [h3] at hc
    rw [h1, h2] at h
    refine ⟨q', bitsOf_eq hI hc, ?_⟩
    rw [h]
    simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, pow_one]

/-- The instruction with the given digits. -/
noncomputable def insOf (I : ℕ) : Ins := withIns I fun i _ => i

theorem withIns_eq {γ : Type} {I : ℕ} (hI : I < 32) (k : Ins → Ins → γ) :
    withIns I k = k (insOf I) (insOf I).flip := by
  interval_cases I <;> rfl

theorem insOf_act_eq_none {I : ℕ} (hI : I < 32) : (insOf I).act = none ↔ I < 4 := by
  constructor
  · intro h
    interval_cases I <;> first | decide | exact absurd h (Option.some_ne_none _)
  · intro h
    interval_cases I <;> rfl

theorem insOf_act {I : ℕ} (hI : I < 32) {q' : Fin 5} (hq : I / 4 = q'.val + 1) :
    (insOf I).act = some (decide (I % 2 = 1), decide (I / 2 % 2 = 1), q') := by
  have hq' := q'.isLt
  obtain ⟨q, hlt⟩ := q'
  change I / 4 = q + 1 at hq
  change q < 5 at hq'
  obtain rfl : q = I / 4 - 1 := by omega
  interval_cases I <;> first | rfl | omega

/-- The table with code `T`. -/
noncomputable def table (T : ℕ) : Ten Ins :=
  ⟨insOf (digits T 1 0), insOf (digits T 1 1), insOf (digits T 2 0), insOf (digits T 2 1),
    insOf (digits T 3 0), insOf (digits T 3 1), insOf (digits T 4 0), insOf (digits T 4 1),
    insOf (digits T 5 0), insOf (digits T 5 1)⟩

theorem table_at (T : ℕ) (q : Fin 5) (a : Bool) :
    (table T).at q a = insOf (digits T (q.val + 1) a.toNat) := by
  fin_cases q <;> cases a <;> rfl

theorem table_fits {T : ℕ} {M : Machine 5} (hM : TabFits (codeTab T) M) :
    (table T).program.Fits M := by
  intro q a w d q' h
  have hI : digits T (q.val + 1) a.toNat < 32 := Nat.mod_lt _ (by omega)
  rw [Ten.program, table_at] at h
  rcases fits_digits hM q a with hlt | ⟨q₁, hq, hM⟩
  · rw [(insOf_act_eq_none hI).mpr hlt] at h
    exact nomatch h
  · rw [insOf_act hI hq] at h
    cases h
    exact hM

theorem Ins.flip_flip (i : Ins) : i.flip.flip = i := by
  cases i with
  | stop => rfl
  | go w d q => cases d <;> rfl

theorem withTable_eq {γ : Type} (T : ℕ) (k : Ten Ins → Ten Ins → γ) :
    withTable T k = k (table T) ((table T).map Ins.flip) := by
  have hd : ∀ c a, digits T c a < 32 := fun c a => Nat.mod_lt _ (by omega)
  simp only [withTable, withIns_eq (hd _ _)]
  rfl

theorem map_flip_flip (t : Ten Ins) : (t.map Ins.flip).map Ins.flip = t := by
  simp [Ten.map, Ins.flip_flip]

theorem act_flip (i : Ins) : i.flip.act = i.act.map fun x => (x.1, !x.2.1, x.2.2) := by
  cases i <;> rfl

theorem flip_program {t t' : Ten Ins} (h : t' = t.map Ins.flip) (q : Fin 5) (a : Bool) :
    t'.program q a = (t.program q a).map fun x => (x.1, !x.2.1, x.2.2) := by
  rw [Ten.program, Ten.program, h, Ten.at_map, act_flip]

theorem Program.After.congr {P : Program} {l l' r r' : List Bool} (q : Fin 5)
    (hl : ∀ n, l.getD n false = l'.getD n false) (hr : ∀ n, r.getD n false = r'.getD n false) :
    P.After 0 ⟨l, q, r⟩ ⟨l', q, r'⟩ := fun _ _ _ hC =>
  ⟨hC.state, fun n => (hC.left n).trans (congrArg sym (hl n)),
    fun n => (hC.right n).trans (congrArg sym (hr n))⟩

theorem Program.Reach.congr {P : Program} {l l' r r' : List Bool} (q : Fin 5)
    (hl : ∀ n, l.getD n false = l'.getD n false) (hr : ∀ n, r.getD n false = r'.getD n false) :
    P.Reach ⟨l, q, r⟩ ⟨l', q, r'⟩ := (After.congr q hl hr).reach

namespace Program

/-- The mirror image of a configuration. -/
def _root_.Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.Conf.flip (c : Conf) : Conf :=
  back c.r c.q c.l

theorem Describes.flip {c : Conf} {C : Config 5} (h : Describes c C) :
    Describes c.flip (mirrorConfig C) := by
  refine ⟨h.state, fun n => ?_, fun n => ?_⟩
  · change C.tape (-(-C.head - 1 - n)) = sym (c.r.tail.getD n false)
    rw [getD_tail, ← h.right]
    congr 1
    push_cast
    ring
  · change C.tape (-(-C.head + n)) = sym ((c.r.headD false :: c.l).getD n false)
    cases n with
    | zero =>
      rw [List.getD_cons_zero, headD_eq, ← h.right]
      congr 1
      push_cast
      ring
    | succ n =>
      rw [List.getD_cons_succ, ← h.left]
      congr 1
      push_cast
      ring

theorem Describes.of_flip {c : Conf} {C : Config 5} (h : Describes c.flip C) :
    Describes c (mirrorConfig C) := by
  have := h.flip
  refine ⟨this.state, fun n => (this.left n).trans (congrArg sym ?_),
    fun n => (this.right n).trans (congrArg sym ?_)⟩
  · rfl
  · cases n with
    | zero => exact (headD_eq c.r).symm ▸ rfl
    | succ n => exact getD_tail c.r n

theorem Fits.mirror {P P' : Program} (hP' : ∀ q a w d q', P' q a = some (w, d, q') →
    P q a = some (w, !d, q')) {M : Machine 5} (hM : P.Fits M) : P'.Fits (mirror M) := by
  intro q a w d q' h
  have := hM q a w (!d) q' (hP' _ _ _ _ _ h)
  simp only [busyBeaverOnes_five_wanted.mirror, this]
  cases d <;> rfl

theorem Describes.flip_iterate {d : Conf} {M : Machine 5} {C : Config 5} {n : ℕ}
    (h : Describes d ((step (mirror M))^[n] (mirrorConfig C))) :
    Describes d.flip ((step M)^[n] C) := by
  have key : (step (mirror M))^[n] (mirrorConfig C) = mirrorConfig ((step M)^[n] C) := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        mirrorConfig_step]
  rw [key] at h
  have := h.flip
  rwa [show mirrorConfig (mirrorConfig ((step M)^[n] C)) = (step M)^[n] C by
    simp [mirrorConfig]] at this

variable {P P' : Program}

theorem After.flip (hP' : ∀ q a w d q', P' q a = some (w, d, q') → P q a = some (w, !d, q'))
    {n : ℕ} {c d : Conf} (h : P'.After n c d) : P.After n c.flip d.flip := fun _ hM _ hC =>
  (h _ (hM.mirror hP') _ hC.of_flip).flip_iterate

theorem Reach₁.flip (hP' : ∀ q a w d q', P' q a = some (w, d, q') → P q a = some (w, !d, q'))
    {c d : Conf} (h : P'.Reach₁ c d) : P.Reach₁ c.flip d.flip := fun _ hM _ hC =>
  (h _ (hM.mirror hP') _ hC.of_flip).imp fun _ => Describes.flip_iterate

end Program

theorem of_flip_program {t t' : Ten Ins} (h : t' = t.map Ins.flip) {q : Fin 5} {a w d : Bool}
    {q' : Fin 5} (hq : t'.program q a = some (w, d, q')) : t.program q a = some (w, !d, q') := by
  rw [flip_program h] at hq
  obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp hq
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rw [hx]
  simp

theorem fits_mirror {t : Ten Ins} {M : Machine 5} (hM : t.program.Fits M) :
    (t.map Ins.flip).program.Fits (mirror M) :=
  hM.mirror fun _ _ _ _ _ h => of_flip_program rfl h

/-! ### The only undefined instruction -/

theorem gaps_eq (T : ℕ) : gaps T = ∑ q : Fin 5, ∑ a : Bool,
    if digits T (q.val + 1) a.toNat < 4 then 1 else 0 := by
  have h : ∀ x : ℕ, pickB (Nat.blt x 4) 1 0 = if x < 4 then 1 else 0 := by
    intro x
    split
    · rename_i h
      rw [(Nat.blt_eq ..).mpr h]
      rfl
    · rename_i h
      cases hx : Nat.blt x 4 with
      | true => exact absurd ((Nat.blt_eq ..).mp hx) h
      | false => rfl
  simp only [Fin.sum_univ_five, Fintype.sum_bool, ← h]
  change (((((0 + (_ + _)) + (_ + _)) + (_ + _)) + (_ + _)) + (_ + _)) = _
  simp only [Nat.zero_add, Bool.toNat_true, Bool.toNat_false]
  rw [Nat.add_comm (pickB _ 1 0) (pickB _ 1 0), Nat.add_comm (pickB (Nat.blt (digits T 2 0) 4) 1 0),
    Nat.add_comm (pickB (Nat.blt (digits T 3 0) 4) 1 0),
    Nat.add_comm (pickB (Nat.blt (digits T 4 0) 4) 1 0),
    Nat.add_comm (pickB (Nat.blt (digits T 5 0) 4) 1 0)]
  rfl

theorem defined_of_gaps {T : ℕ} (h : gaps T = 1) {q : Fin 5} {a : Bool}
    (hq : digits T (q.val + 1) a.toNat < 4) {q' : Fin 5} {a' : Bool} (hne : (q', a') ≠ (q, a)) :
    4 ≤ digits T (q'.val + 1) a'.toNat := by
  by_contra hlt
  rw [gaps_eq, ← Fintype.sum_prod_type'
    (fun (q : Fin 5) (a : Bool) => if digits T (q.val + 1) a.toNat < 4 then 1 else 0)] at h
  have := Finset.add_le_sum (s := Finset.univ) (f := fun x : Fin 5 × Bool =>
    if digits T (x.1.val + 1) x.2.toNat < 4 then 1 else 0) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (q', a')) (Finset.mem_univ (q, a)) hne
  rw [h] at this
  simp only [ite_eq_left hq, ite_eq_left (Nat.lt_of_not_le hlt)] at this
  omega

/-- If the only undefined instruction does not halt, then the machine never halts. -/
theorem state_ne_none_of_gap {T : ℕ} (hT : gaps T = 1) {M : Machine 5}
    (hM : TabFits (codeTab T) M) {q : Fin 5} {a : Bool} (hq : digits T (q.val + 1) a.toNat < 4)
    (hnext : (M q (sym a)).2.2 ≠ none) {C : Config 5} (hC : C.state ≠ none) (t : ℕ) :
    ((step M)^[t] C).state ≠ none := by
  have hdef : ∀ q' a', (M q' (sym a')).2.2 ≠ none := by
    intro q' a'
    by_cases hne : (q', a') = (q, a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      exact hnext
    · obtain ⟨q₂, _, h⟩ := (fits_digits hM q' a').resolve_left
        (Nat.not_lt.mpr (defined_of_gaps hT hq hne))
      rw [h]
      simp
  induction t with
  | zero => exact hC
  | succ t ih =>
    obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.mp ih
    rw [Function.iterate_succ_apply', step_of_state_some M hq']
    obtain ⟨a', ha'⟩ : ∃ a', ((step M)^[t] C).tape ((step M)^[t] C).head = sym a' := by
      generalize ((step M)^[t] C).tape ((step M)^[t] C).head = x
      fin_cases x
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    rw [ha']
    exact hdef q' a'

/-- When the only undefined instruction is about to be used, the machine halts at once or never. -/
theorem goodAt_of_gap {T : ℕ} (hT : gaps T = 1) {M : Machine 5} (hM : TabFits (codeTab T) M)
    {q : Fin 5} {a : Bool} (hq : digits T (q.val + 1) a.toNat < 4) {C : Config 5}
    (hstate : C.state = some q) (hscan : C.tape C.head = sym a) (hfew : Few (step M C).tape) :
    GoodAt 1 M C := by
  have hC : C.state ≠ none := by simp [hstate]
  by_cases hnext : (M q (sym a)).2.2 = none
  · have hstep : (step M C).state = none := by
      rw [step_of_state_some M hstate, hscan]
      exact hnext
    refine goodAt_of_step (n := 0) hC fun t _ => ?_
    rw [iterate_of_state_none hstep]
    exact ⟨hfew, hstep⟩
  · exact goodAt_of_not_halts (state_ne_none_of_gap hT hM hq hnext hC)

theorem goodAt_of_iterate' {M : Machine 5} {C : Config 5} {m n : ℕ} {q : Fin 5}
    (hq : ((step M)^[n] C).state = some q) (h : GoodAt m M ((step M)^[n] C)) :
    GoodAt (m + n) M C := by
  refine goodAt_of_iterate n (fun k hk h0 => ?_) h
  have : (step M)^[n] C = (step M)^[k] C := by
    rw [show n = n - k + k by omega, Function.iterate_add_apply]
    exact iterate_of_state_none h0 _
  rw [this, h0] at hq
  exact absurd hq (by simp)

theorem Describes.few {M : Machine 5} {c : Conf} {C : Config 5} (h : Program.Describes c C)
    (hc : c.l.count true + c.r.count true ≤ 4097) : Few (step M C).tape := by
  refine ⟨insert C.head ((onesFrom c.l 0).image (fun k => C.head - 1 - k) ∪ onesFrom c.r C.head),
    ?_, fun i hi => ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have h₁ := Finset.card_union_le ((onesFrom c.l 0).image (fun k => C.head - 1 - k))
      (onesFrom c.r C.head)
    have h₂ := Finset.card_image_le (s := onesFrom c.l 0) (f := fun k => C.head - 1 - k)
    rw [card_onesFrom] at h₁ h₂
    omega
  · rw [Finset.mem_insert, Finset.mem_union]
    by_cases hh : i = C.head
    · exact .inl hh
    · rw [step_of_state_some M h.state] at hi
      change Function.update C.tape C.head _ i = 1 at hi
      rw [Function.update_of_ne hh] at hi
      right
      rcases lt_or_gt_of_ne hh with hlt | hgt
      · left
        rw [Finset.mem_image]
        refine ⟨C.head - 1 - i, ?_, by ring⟩
        rw [mem_onesFrom]
        refine ⟨by omega, ?_⟩
        have := h.left (C.head - 1 - i).toNat
        rw [show C.head - 1 - ((C.head - 1 - i).toNat : ℤ) = i by omega, hi] at this
        rw [show C.head - 1 - i - 0 = C.head - 1 - i by ring]
        revert this
        cases c.l.getD (C.head - 1 - i).toNat false <;> decide
      · right
        rw [mem_onesFrom]
        refine ⟨by omega, ?_⟩
        have := h.right (i - C.head).toNat
        rw [show C.head + ((i - C.head).toNat : ℤ) = i by omega, hi] at this
        revert this
        cases c.r.getD (i - C.head).toNat false <;> decide

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

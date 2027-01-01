/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Slots
import Mathlib.Tactic.Abel

/-!
# A permutation model of register equations

The register equations hold in a permutation group in which the word of a nonhalting initial
state is nontrivial.
-/

@[expose] public noncomputable section

namespace CounterGroup.Model

open Function Polynomial Cslib.Decidability Equiv

abbrev Slot := ℕ × Bool
abbrev D := Slot → R
abbrev Perms := Perm (D × K)

def onSlots (g : Perm D) : Perms := g.prodCongr (Equiv.refl K)

def plus (f : D → K) : Perms where
  toFun x := (x.1, f x.1 + x.2)
  invFun x := (x.1, x.2 - f x.1)
  left_inv := by intro; simp
  right_inv := by intro; simp

theorem plus_add (f g : D → K) : plus (fun x => f x + g x) = plus f * plus g := by
  ext x : 1
  exact Prod.ext rfl (add_assoc _ _ _)

theorem plus_commute (f g : D → K) : Commute (plus f) (plus g) := by
  rw [Commute, SemiconjBy, ← plus_add, ← plus_add]
  simp only [add_comm]

theorem plus_zero : plus (fun _ => 0) = 1 := by ext x : 1; exact Prod.ext rfl (zero_add _)

theorem onSlots_plus (g : Perm D) (f : D → K) :
    MulAut.conj (onSlots g) (plus f) = plus (fun x => f (g.symm x)) := by
  ext ⟨x, k⟩ : 1
  change (g (g.symm x), f (g.symm x) + k) = _
  rw [apply_symm_apply]; rfl

def scale (s : Slot) (a : Rˣ) : Perm D where
  toFun v := update v s (↑a⁻¹ * v s)
  invFun v := update v s (↑a * v s)
  left_inv := by intro; simp [← mul_assoc]
  right_inv := by intro; simp [← mul_assoc]

def addSlot (s : Slot) (a : R) : Perm D where
  toFun v := update v s (v s + a)
  invFun v := update v s (v s - a)
  left_inv := by intro; simp
  right_inv := by intro; simp

def inputs (b : ℕ → Bool) (v : D) : Inputs := fun i => read (v (i, b i))

def state (l : List ℕ) (b : ℕ → Bool) (f : Contents → K) :=
  plus fun v => extend l (inputs b v) f

def main (l : List ℕ) := state l (fun _ => false)

def weight (p : List CounterInstr) (j : ℕ) (v : Contents) : K := by
  classical
  exact if ∃ t, p.length ≤ (counterExecN p t ⟨j, v⟩).pc then 0 else 1

def tape (p : List CounterInstr) : Tape Perms where
  q j := main (axes p) (weight p j)
  t i := onSlots (scale (i, false) (unit X))
  u i := onSlots (scale (i, false) (unit 0))
  c i := onSlots (addSlot (i, false) (-1))

theorem input_change (v : D) (b : ℕ → Bool) (i : ℕ) (a : R) :
    inputs b (update v (i, b i) a) = update (inputs b v) i (read a) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [inputs]
  · simp [inputs, hj]

theorem tick_eq (p : List CounterInstr) {l : List ℕ} (hd : l.Nodup) {i : ℕ} (hi : i ∈ l)
    (f : Contents → K) : (tape p).tick i (main l f) = main l (fun r => f (bump i r)) := by
  unfold Tape.tick diff tape main state
  dsimp only
  rw [onSlots_plus, onSlots_plus, mul_inv_eq_iff_eq_mul, ← plus_add]
  congr 1
  funext v
  let b : ℕ → Bool := fun _ => false
  change extend l (inputs b (update v (i, b i) ((unit X : R) * v (i, b i)))) f =
    extend l (inputs b v) _ + extend l (inputs b (update v (i, b i) ((unit 0 : R) * v (i, b i)))) f
  rw [input_change, input_change, ← extend_tick hd hi,
    sub_eq_iff_eq_add.mp (read_tick _)]
  apply extend_add hd hi

theorem close_eq (p : List CounterInstr) {l : List ℕ} (hd : l.Nodup) {i : ℕ} (hi : i ∈ l)
    (f : Contents → K) :
    (tape p).close i (main l f) = main (l.erase i) (fun r => f (update r i 0)) := by
  unfold Tape.close diff tape main state
  dsimp only
  rw [onSlots_plus, map_one, MulAut.one_apply, mul_inv_eq_iff_eq_mul, ← plus_add]
  congr 1
  funext v
  let b : ℕ → Bool := fun _ => false
  change extend l (inputs b (update v (i, b i) (v (i, b i) - -1))) f =
    extend _ (inputs b v) _ + extend l (inputs b v) f
  rw [input_change, ← extend_close hd hi (inputs b v) f 0, pow_zero, sub_neg_eq_add,
    read_add, read_one, add_comm (read _), extend_add hd hi]
  exact congrArg (_ + ·) (congrArg (fun w => extend l w f) (update_eq_self i (inputs b v)))

theorem block_eq (p : List CounterInstr) {l : List ℕ} (hd : l.Nodup) {i : ℕ} (hi : i ∈ l)
    (n : ℕ) (f : Contents → K) :
    (tape p).block i n (main l f) = main (l.erase i) (fun r => f (update r i n)) := by
  have e : ((tape p).tick i)^[n] (main l f) = main l (fun r => f ((bump i)^[n] r)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, tick_eq _ hd hi]
      rfl
  rw [Tape.block, e, close_eq _ hd hi]
  congr 1
  funext r
  suffices (bump i)^[n] (update r i 0) = update r i n by rw [this]
  clear e
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih]; simp [bump]

theorem run_eq (p : List CounterInstr) {l : List ℕ} (hd : l.Nodup) (v : Contents)
    (f : Contents → K) : (tape p).run v l (main l f) =
      plus (fun _ => f (fun i => if i ∈ l then v i else 0)) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => simp [Tape.run, main, state, extend, Pi.zero_def]
  | append_singleton l i ih =>
    obtain ⟨hl, -, hne⟩ := List.nodup_append.mp hd
    have hni : i ∉ l := fun hi => hne i hi i (by simp) rfl
    have er : (l ++ [i]).erase i = l := by simp [List.erase_append_right, hni]
    change List.foldr _ _ (l ++ [i]) = _
    rw [List.foldr_append]
    change (tape p).run v l ((tape p).block i (v i) (main _ f)) = _
    rw [block_eq p hd (by simp), er, ih hl]
    congr 1
    ext _ : 1
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem weight_step (p : List CounterInstr) (s : CounterState) :
    weight p s.pc s.regs = weight p (counterStep p s).pc (counterStep p s).regs := by
  classical
  have e : (∃ t, p.length ≤ (counterExecN p t s).pc) ↔
      ∃ t, p.length ≤ (counterExecN p t (counterStep p s)).pc := by
    constructor
    · rintro ⟨_ | t, ht⟩
      · change p.length ≤ s.pc at ht
        rw [counterStep_sticky ht]
        exact ⟨0, ht⟩
      · exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩; exact ⟨t+1, ht⟩
  exact if_congr e rfl rfl

theorem weight_halt (p : List CounterInstr) {j : ℕ} (hj : p.length ≤ j) : weight p j = 0 := by
  classical
  funext v
  exact ite_eq_left ⟨0, hj⟩

theorem state_zero (l : List ℕ) (b : ℕ → Bool) : state l b 0 = 1 := by
  have h (v : Inputs) : extend l v 0 = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [extend]
      change (v i).sum (fun _ a => a * extend l v 0) = 0
      simp [ih, Polynomial.sum_def]
  unfold state
  simp only [h, plus_zero]

theorem rules (p : List CounterInstr) : (tape p).rules p := by
  have hd : (axes p).Nodup := List.nodup_dedup _
  constructor
  · intro j a ha
    have hi := mem_axes ha
    have hw (v : Contents) := weight_step p ⟨j, v⟩
    simp only [counterStep, ha] at hw
    cases a <;> simp only [reg] at hi
    case inc i =>
      change main _ _ = (tape p).tick i (main _ _)
      rw [tick_eq p hd hi]
      exact congrArg _ (funext hw)
    case dec i =>
      change (tape p).close i (main _ _) = (tape p).close i (main _ _) ∧
        (tape p).tick i (main _ _) = main _ _
      rw [close_eq p hd hi, close_eq p hd hi, tick_eq p hd hi]
      constructor
      · apply congrArg (main _); funext r; simpa using hw (update r i 0)
      · apply congrArg (main _); funext r; simpa [bump] using hw (bump i r)
    case jz i k =>
      change (tape p).close i (main _ _) = (tape p).close i (main _ _) ∧
        (tape p).tick i (main _ _) = (tape p).tick i (main _ _)
      rw [close_eq p hd hi, close_eq p hd hi, tick_eq p hd hi, tick_eq p hd hi]
      constructor
      · apply congrArg (main _); funext r; simpa using hw (update r i 0)
      · apply congrArg (main _); funext r; simpa [bump] using hw (bump i r)
  · intro j hj
    change main _ (weight p j) = 1
    rw [weight_halt p hj]; exact state_zero _ _

theorem sound (p : List CounterInstr) (x : ℕ) (h : (tape p).encode p (counterInit [x]) = 1) :
    ∃ t, p.length ≤ (counterExecN p t (counterInit [x])).pc := by
  classical
  let v := (counterInit [x]).regs
  have ev : (fun i => if i ∈ axes p then v i else 0) = v := by
    funext i; cases i <;> simp [v, axes, counterInit, List.getD]
  change (tape p).run v (axes p) (main (axes p) (weight p 0)) = 1 at h
  rw [run_eq p (l := axes p) (List.nodup_dedup _) v, ev] at h
  have he := congrArg (fun g : Perms => (g (0, 0)).2) h
  change weight p 0 v + 0 = 0 at he
  rw [add_zero] at he
  by_contra hn
  exact one_ne_zero ((ite_eq_right hn).symm.trans he)

end CounterGroup.Model

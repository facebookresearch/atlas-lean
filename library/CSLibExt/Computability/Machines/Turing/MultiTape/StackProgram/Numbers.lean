/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Loops

/-!
# Numbers in stack programs

Programs of the language of `StackProgram` that turn a binary number into unary marks, compare two
binary numbers, count the letters of a grid of the input in binary, and write a word once for every
mark of a stack, with their exact effect on stores.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Turing.MultiTapeTM.StackProgram

open _root_.Turing

variable {K σ : Type} [DecidableEq K] {x : List Bool} {B : ℕ}

/-! ### From binary to unary -/

/-- The program that turns the binary number on the stack `c`, its most significant bit on top, into
marks on the stack `r`, with the help of a stack `t` that must be empty at the start: it removes the
bits of `c` one after the other, and for each of them it doubles the number of marks on `r` and adds
one mark if the bit is `true`. -/
def unaryP (c r t : K) : Prog K σ :=
  .loop (fun _ _ s => (s c).isSome)
    (mulP r t 2 ;; .ite (fun _ _ s => decide (s c = some true)) (pushP r fun _ _ _ => true) skip ;;
      popP c)

/-- Let `c`, `r` and `t` be three distinct stacks of a store `S` whose stacks have length at most
`B`, `t` being empty, `r` holding `v` marks `true`, and `c` holding `m` bits that write the number
`N`, the most significant bit on top, where `v * 2 ^ m + N ≤ B`. The program `unaryP c r t` leaves
`v * 2 ^ m + N` marks on `r`, empties `c` and changes nothing else, every stack staying of length at
most `B`. For `v = 0` it turns a binary number into marks. -/
lemma exec_unaryP {c r t : K} (hcr : c ≠ r) (hct : c ≠ t) (hrt : r ≠ t) {S : Store K σ x}
    (hS : S.Fits B) (ht : S.stk t = []) {v : ℕ} (hr : S.stk r = List.replicate v true)
    (h : v * 2 ^ (S.stk c).length + natOf (S.stk c).reverse ≤ B) :
    Exec x B (unaryP c r t) S ((S.set r (List.replicate
      (v * 2 ^ (S.stk c).length + natOf (S.stk c).reverse) true)).set c []) := by
  obtain ⟨l, hl⟩ : ∃ l, S.stk c = l := ⟨_, rfl⟩
  induction l generalizing S v with
  | nil =>
    refine (Exec.loopF hS (by simp [Store.eval, hl])).congr rfl ?_
    refine Store.ext rfl (funext fun k => ?_) rfl rfl
    by_cases hkc : k = c
    · subst hkc; simp [hl]
    · by_cases hkr : k = r
      · subst hkr; simp [hkc, hl, hr]
      · simp [hkc, hkr]
  | cons b l ih =>
    have hval : v * 2 ^ (S.stk c).length + natOf (S.stk c).reverse =
        (2 * v + b.toNat) * 2 ^ l.length + natOf l.reverse := by
      rw [hl, List.reverse_cons, natOf_append, List.length_cons, List.length_reverse, pow_succ]
      simp only [natOf_cons, natOf_nil]
      ring
    have hle : 2 * v + b.toNat ≤ B := by
      have h1 : 2 * v + b.toNat ≤ (2 * v + b.toNat) * 2 ^ l.length :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      omega
    have h1 := exec_mulP hrt 2 hS hr ht (by omega)
    set S₁ := S.set r (List.replicate (2 * v) true) with hS₁
    have h2 : Exec x B (.ite (fun _ _ s => decide (s c = some true)) (pushP r fun _ _ _ => true)
        skip) S₁ (S.set r (List.replicate (2 * v + b.toNat) true)) := by
      cases b with
      | true =>
        have h3 := exec_pushP (a := r) (f := fun _ _ _ => true) h1.fits.2
          (by simp only [Bool.toNat_true] at hle; simp [hS₁]; omega)
        refine .iteT h1.fits.2 (by simp [Store.eval, hS₁, hcr, hl]) (h3.congr rfl ?_)
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hkr : k = r
        · subst hkr; simp [hS₁, Store.eval, List.replicate_succ]
        · simp [hS₁, hkr]
      | false => exact .iteF h1.fits.2 (by simp [Store.eval, hS₁, hcr, hl]) (exec_skip h1.fits.2)
    have h3 := exec_popP (a := c) h2.fits.2
    have h4 := ih (S := (S.set r (List.replicate (2 * v + b.toNat) true)).set c
      ((S.set r (List.replicate (2 * v + b.toNat) true)).stk c).tail) (v := 2 * v + b.toNat)
      h3.fits.2 (by simp [hct.symm, hrt.symm, ht]) (by simp [hcr.symm])
      (by simp only [Store.set_stk, ↓reduceIte, hcr, hl, List.tail_cons]; omega)
      (by simp [hcr, hl])
    refine .loopT hS (by simp [Store.eval, hl]) (.seq h1 (.seq h2 h3)) (h4.congr rfl ?_)
    refine Store.ext rfl (funext fun k => ?_) rfl rfl
    by_cases hkc : k = c
    · subst hkc; simp
    · by_cases hkr : k = r
      · subst hkr
        simp only [Store.set_stk, hkc, ↓reduceIte, hcr, hl, List.tail_cons]
        rw [← hl, hval]
      · simp [hkc, hkr]

/-! ### Comparing two numbers -/

private lemma natOf_head_tail (l : List Bool) :
    natOf l = (l.head?.getD false).toNat + 2 * natOf l.tail := by
  cases l <;> simp

/-- The program that compares the binary numbers on the stacks `a` and `b`, their least significant
bits on top. Until both stacks are empty, it removes their tops, an empty stack reading as `false`,
and if the two bits differ, it puts the bit of `b` into the register with `put`. -/
def ltP (a b : K) (put : σ → Bool → σ) : Prog K σ :=
  .loop (fun _ _ t => (t a).isSome || (t b).isSome) <| .act fun r _ t =>
    ⟨if (t a).getD false = (t b).getD false then r else put r ((t b).getD false),
      fun k => if k = a ∨ k = b then .pop else .keep, 0, none⟩

/-- **Comparison of binary numbers.** Let `get` read a flag of the register and `put` replace it, so
that `get (put r v) = v` for every register `r` and every bit `v`. On a store `S` whose stacks have
length at most `B`, the program `ltP a b put` empties the stacks `a` and `b` and changes nothing
else but the register, every stack staying of length at most `B`. Afterwards the flag is `true`
exactly when the binary number on `a`, least significant bit on top, was smaller than the one on
`b`, or both were equal and the flag was `true` before. -/
lemma exec_ltP {a b : K} {get : σ → Bool} {put : σ → Bool → σ} (hgp : ∀ r v, get (put r v) = v)
    {S : Store K σ x} (hS : S.Fits B) :
    ∃ r', Exec x B (ltP a b put) S (((S.set a []).set b []).setReg r') ∧
      (get r' = true ↔ natOf (S.stk a) < natOf (S.stk b) ∨
        natOf (S.stk a) = natOf (S.stk b) ∧ get S.reg = true) := by
  obtain ⟨n, hn⟩ : ∃ n, (S.stk a).length + (S.stk b).length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h0 : S.stk a = [] ∧ S.stk b = []
    · refine ⟨S.reg, (Exec.loopF hS (by simp [Store.eval, h0.1, h0.2])).congr rfl ?_, ?_⟩
      · refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hkb : k = b
        · subst hkb; simp [h0.2]
        · by_cases hka : k = a
          · subst hka; simp [hkb, h0.1]
          · simp [hkb, hka]
      · rw [h0.1, h0.2]; simp
    · have hc : S.eval (fun _ _ t => (t a).isSome || (t b).isSome) = true := by
        rcases ha : S.stk a with _ | ⟨c, l⟩
        · rcases hb : S.stk b with _ | ⟨c, l⟩
          · exact absurd ⟨ha, hb⟩ h0
          · simp [Store.eval, hb]
        · simp [Store.eval, ha]
      set c := (S.stk a).head?.getD false with hcdef
      set c' := (S.stk b).head?.getD false with hc'def
      set r₁ := if c = c' then S.reg else put S.reg c' with hr₁
      set S₁ := ((S.set a (S.stk a).tail).set b (S.stk b).tail).setReg r₁ with hS₁
      have hF : S₁.Fits B := by
        intro k
        simp only [hS₁, Store.setReg_stk, Store.set_stk]
        have h1 := hS a
        have h2 := hS b
        split_ifs
        · simp; omega
        · simp; omega
        · exact hS k
      have h1 : Exec x B (.act fun r _ t =>
          ⟨if (t a).getD false = (t b).getD false then r else put r ((t b).getD false),
            fun k => if k = a ∨ k = b then .pop else .keep, 0, none⟩) S S₁ := by
        refine exec_act hS hF ?_
        refine Store.ext rfl (funext fun k => ?_) (moveInputPos_zero _) (List.append_nil _)
        by_cases hkb : k = b
        · subst hkb; simp [Act.run, Store.eval, hS₁]
        · by_cases hka : k = a
          · subst hka; simp [Act.run, Store.eval, hS₁, hkb]
          · simp [Act.run, Store.eval, hS₁, hkb, hka]
      have hab : S₁.stk a = (S.stk a).tail ∧ S₁.stk b = (S.stk b).tail := by
        constructor
        · by_cases h : a = b
          · subst h; simp [hS₁]
          · simp [hS₁, h]
        · simp [hS₁]
      have hlt : (S₁.stk a).length + (S₁.stk b).length < n := by
        rw [hab.1, hab.2, List.length_tail, List.length_tail]
        have : (S.stk a).length ≠ 0 ∨ (S.stk b).length ≠ 0 := by
          by_contra h
          rw [not_or, not_not, not_not] at h
          exact h0 ⟨List.eq_nil_of_length_eq_zero h.1, List.eq_nil_of_length_eq_zero h.2⟩
        omega
      obtain ⟨r', h2, h3⟩ := ih _ hlt hF rfl
      refine ⟨r', .loopT hS hc h1 (h2.congr rfl ?_), h3.trans ?_⟩
      · refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hkb : k = b
        · subst hkb; simp
        · by_cases hka : k = a
          · subst hka; simp [hkb]
          · simp [hkb, hka, hS₁]
      · rw [hab.1, hab.2, natOf_head_tail (S.stk a), natOf_head_tail (S.stk b), ← hcdef, ← hc'def]
        have hr₁' : S₁.reg = r₁ := rfl
        rw [hr₁', hr₁]
        cases c <;> cases c' <;> simp [hgp] <;> omega

/-! ### Words without last zeros -/

/-- The word `l` without the letters `false` at its end, behind the last `true`. -/
def strip (l : List Bool) : List Bool := (l.reverse.dropWhile (· == false)).reverse

/-- A binary word `l`, least significant bit first, without the letters `false` at its end is the
binary form `Computability.encodeNat` of the number `natOf l` that `l` writes. -/
lemma strip_eq (l : List Bool) : strip l = Computability.encodeNat (natOf l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    cases b with
    | false =>
      have h : strip (l ++ [false]) = strip l := by simp [strip]
      rw [h, ih, natOf_append]
      simp
    | true =>
      have h : strip (l ++ [true]) = l ++ [true] := by simp [strip]
      rw [h]
      exact (Canon.encodeNat_natOf (by simp [Canon])).symm

/-! ### Writing a word for every mark -/

/-- The program that writes the word `w` on the output once for every mark on the stack `a`. The
marks are kept, with the help of a stack `b` that must be empty at the start. -/
def emitMarks (a b : K) (w : List Bool) : Prog K σ := forEach a b (emitW w)

/-- Let `a ≠ b` be stacks of a store `S` whose stacks have length at most `B`, `a` holding `n` marks
`true` and `b` being empty. The program `emitMarks a b w` writes the word `w` on the output `n`
times and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_emitMarks {a b : K} (hab : a ≠ b) (w : List Bool) {S : Store K σ x} (hS : S.Fits B)
    {n : ℕ} (ha : S.stk a = List.replicate n true) (hb : S.stk b = []) :
    Exec x B (emitMarks a b w) S (S.write (List.replicate n w).flatten) := by
  have key := exec_forEach (x := x) (B := B) (p := (emitW w : Prog K σ)) hab
    (fun i => S.write (List.replicate i w).flatten) n (fun _ => ha) (fun _ => hb) hS
    (fun i _ R R' _ _ hF => by
      refine (exec_emitW w hF).congr rfl ?_
      refine Store.ext rfl rfl rfl ?_
      change S.out ++ _ = S.out ++ _ ++ w
      rw [List.replicate_succ', List.flatten_append, List.append_assoc]
      simp)
  exact key.congr (by simp) rfl

/-! ### Counting the letters of a grid -/

/-- **Counting the letters of a grid.** Let the input word have a grid of `n` letters with step
`step`, and let `a ≠ t` be empty stacks of a store `S` whose stacks have length at most `B` and
whose input head is at position `1`, `n` having fewer than `B` bits. The program that increments the
binary number on `a` once for every letter of the grid leaves the binary form of `n` on `a`, least
significant bit on top, and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_countGrid {n step : ℕ} (hx : Grid x n step) {a t : K} (hat : a ≠ t) {S : Store K σ x}
    (hS : S.Fits B) (hpos : S.pos = 1) (ha : S.stk a = []) (ht : S.stk t = [])
    (hB : (Computability.encodeNat n).length + 1 ≤ B) :
    Exec x B (forInput step (incP a t)) S (S.set a (Computability.encodeNat n)) := by
  have hlen : ∀ i ≤ n, (Computability.encodeNat i).length ≤ (Computability.encodeNat n).length := by
    intro i hi
    have h1 := (length_encodeNat_le_iff (n := n)).mp le_rfl
    exact length_encodeNat_le_iff.mpr (hi.trans_lt h1)
  have key := exec_forInput (B := B) (p := (incP a t : Prog K σ)) hx
    (fun i => S.set a (Computability.encodeNat i))
    (hS.set (by have := hlen 0 (by omega); omega))
    (fun i hi hF => by
      have hF' : ((S.set a (Computability.encodeNat i)).setPos (hx.pos i)).Fits B := hF
      have h := exec_incP hat hF' (by simp [hat.symm, ht])
        (by
          have := hlen i (by omega)
          simp only [Store.setPos_stk, Store.set_stk, ↓reduceIte]
          omega)
      refine h.congr rfl ?_
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hka : k = a
      · subst hka; simp [incBits_encodeNat]
      · simp [hka])
  refine key.congr ?_ ?_
  · refine Store.ext rfl (funext fun k => ?_) (by simp [hpos]) rfl
    by_cases hka : k = a
    · subst hka
      simp [ha, encodeNat_eq_nil.mpr rfl]
    · simp [hka]
  · exact Store.ext rfl rfl (by simp [hpos]) rfl

/-! ### Moving behind a grid -/

/-- The program that moves the input head one step to the right of the letter that ends a grid with
step `step`: to position `1`, then `step` steps to the right as long as the head is on a letter
`true`, and then one step to the right. -/
def behindP (step : ℕ) : Prog K σ :=
  rewindP ;; .loop (fun _ i _ => decide (i = some true)) (rangeP (fun _ => moveP 1) step) ;; moveP 1

private lemma iterate_move_posAt (i m : ℕ) :
    (fun p => moveInputPos p 1)^[m] (posAt x i) = posAt x (i + m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, move_posAt, Nat.add_assoc]

omit [DecidableEq K] in
/-- Let the input word `x` have a grid of `n` letters with step `step`. On a store `S` whose stacks
have length at most `B`, the program `behindP step` moves the input head to the letter of `x` with
index `step * n + 1`, counted from `0`, or right of the word if there is none, and changes nothing
else, every stack staying of length at most `B`. -/
lemma exec_behindP {n step : ℕ} (hx : Grid x n step) {S : Store K σ x} (hS : S.Fits B) :
    Exec x B (behindP step) S (S.setPos (posAt x (step * n + 1))) := by
  have h1 := exec_rewindP hS
  have h2 := exec_loop (x := x) (B := B) (c := fun _ i _ => decide (i = some true))
    (p := (rangeP (fun _ => moveP 1) step : Prog K σ)) (fun i => S.setPos (posAt x (step * i))) n hS
    (fun i hi => by
      simp only [Store.eval, Store.setPos_pos, inputAt_posAt]
      simpa using hx.letter i hi)
    (fun i hi => by
      refine (exec_moves step (S := S.setPos (posAt x (step * i))) hS).congr rfl ?_
      rw [Store.setPos_pos, iterate_move_posAt, Nat.mul_succ]
      rfl)
    (by
      simp only [Store.eval, Store.setPos_pos, inputAt_posAt]
      simpa using hx.stop)
  have h3 := exec_moveP (d := 1) h2.fits.2
  refine .seq h1 (.seq (h2.congr ?_ rfl) (h3.congr rfl ?_))
  · refine Store.ext rfl rfl (Fin.ext ?_) rfl
    simp [posAt]
  · rw [Store.setPos_pos, move_posAt]
    rfl

end Cslib.Turing.MultiTapeTM.StackProgram

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Fixed-radix conversion by long division -/

@[expose] public section
namespace RadixDivision

/-- **One big-endian long-division pass.**
Given source radix $b$, divisor $c$, incoming remainder $r$ and the remaining source digits,
combine each digit with the incoming remainder before taking the next quotient digit and
remainder. The quotient has the original width, possibly with leading zeros.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(a), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This division pass is part of the
conversion algorithm supplied here. -/
def pass (b c : Nat) : Nat → List Nat → List Nat × Nat
  | r,[] => ([],r)
  | r,x::xs => let t := r*b+x; let z := pass b c (t%c) xs; (t/c :: z.1,z.2)

private def big (b : Nat) : List Nat → Nat
  | [] => 0 | x::xs => x*b^xs.length+big b xs
private theorem divpass (b c r : Nat) (xs : List Nat) (hc : 0 < c) (hr : r < c)
    (valid : ∀ x ∈ xs, x < b) :
    let z := pass b c r xs
    z.1.length = xs.length ∧ (∀ x ∈ z.1, x < b) ∧ z.2<c ∧
      r*b^xs.length+big b xs = c*big b z.1+z.2 := by
  induction xs generalizing r with
  | nil => simp [pass,big,hr]
  | cons x xs ih =>
    let t := r*b+x; have digit := valid x (by simp)
    have tl := ih (t%c) (Nat.mod_lt _ hc) (fun y hy => valid y (by simp [hy]))
    obtain ⟨len,ok,rem,eq⟩ := tl
    have dm := Nat.mod_add_div t c
    have bound : t/c<b := (Nat.div_lt_iff_lt_mul hc).2 (by dsimp [t]; nlinarith)
    change (_::(pass b c (t%c) xs).1).length = _ ∧ _
    refine ⟨by simp [len],?_,rem,?_⟩
    · intro d hd; rcases List.mem_cons.mp hd with h|h
      · exact h ▸ bound
      · exact ok d h
    · change r*b^(x::xs).length+(x*b^xs.length+big b xs) =
          c*(t/c*b^(pass b c (t%c) xs).1.length+big b (pass b c (t%c) xs).1)+(pass b c (t%c) xs).2
      rw [len,List.length_cons,pow_succ]; have mult := congrArg (· * b^xs.length) dm
      dsimp [t] at mult eq ⊢; nlinarith only [mult,eq]

/-- **Collect target digits, least significant first.**
`digits b c k w` runs at most `k` passes. One pass emits its remainder and reuses the
quotient for the next pass; once every quotient digit is zero, it returns the emitted digits.
With zero passes available it returns `none` without examining the input, and if the passes
run out before the quotient becomes zero the result is `none`, with no partial result. With at
least one pass available, zero (including empty source input) emits a single zero digit. Fuel
counts full source-width passes, not arithmetic on arbitrary-size integers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(a), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Repeated long division realizes the
change of base asked about in the exercise. -/
def digits (b c : Nat) : Nat → List Nat → Option (List Nat)
  | 0,_ => none
  | k+1,w => let z := pass b c 0 w
             if z.1.all (· == 0) then some [z.2] else (digits b c k z.1).map (z.2::·)

private theorem zero_iff (b : Nat) (pos : 0 < b) (w : List Nat) :
    w.all (· == 0) = true ↔ big b w = 0 := by
  induction w with | nil => simp [big] | cons a w ih => simp [big,ih,Nat.ne_of_gt pos]
private theorem limited (b : Nat) (w : List Nat) (ok : ∀ x ∈ w, x < b) : big b w < b^w.length := by
  induction w with
  | nil => simp [big]
  | cons a w ih =>
    have ha := ok a (by simp); have h := ih (fun x hx => ok x (by simp [hx]))
    simp [big,pow_succ]; nlinarith [Nat.mul_le_mul_right (b^w.length) (show a+1 ≤ b by omega)]

/-- **Bounded conversion preserves the value and emits valid target digits.**
For source and target bases at least two, and only valid source digits, $b|w|+1$ full-width
passes suffice. The output is nonempty, has the same value (interpreted low-first), and has
no high zero unless it represents zero. Quotient widths never grow, so the digit-update
budget is at most $|w|(b|w|+1)$, quadratic in input width for fixed source radix. It does
not bound bit-operation costs for bases supplied as arbitrary-size inputs. The lower bound
on the source radix specifies a positional numeral system; digit validity alone suffices
for the numerical bound used in the proof.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(a), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This verifies a numeral converter
underlying the exercise, not a uniform machine theorem. -/
theorem conversion (b c : Nat) (_hb : 2 ≤ b) (hc : 2 ≤ c) (w : List Nat)
    (ok : ∀ x ∈ w, x < b) :
    ∃ out, digits b c (b*w.length+1) w = some out ∧ out ≠ [] ∧ (∀ x ∈ out, x<c) ∧
      out.foldr (fun x a => x+c*a) 0 = w.foldl (fun a x => a*b+x) 0 ∧
      (out.getLast? = some 0 → out = [0]) := by
  have value (xs : List Nat) (r : Nat) :
      xs.foldl (fun a x => a*b+x) r = r*b^xs.length+big b xs := by
    induction xs generalizing r with
    | nil => simp [big]
    | cons a xs ih => rw [List.foldl_cons,ih,List.length_cons,pow_succ,big]; ring
  have loops (k : Nat) (xs : List Nat) (v : ∀ x ∈ xs, x < b)
      (size : big b xs < c^k) (fuel : 0 < k) :
      ∃ out, digits b c k xs = some out ∧ out ≠ [] ∧ (∀ x ∈ out, x<c) ∧
        out.foldr (fun x a => x+c*a) 0 = big b xs ∧ (out.getLast? = some 0 → out=[0]) := by
    induction k generalizing xs with
    | zero => omega
    | succ k ih =>
      obtain ⟨_,valid,rem,eq⟩ := divpass b c 0 xs (by omega) (by omega) v
      let z := pass b c 0 xs
      change 0*_+big b xs = c*big b z.1+z.2 at eq; simp only [Nat.zero_mul,Nat.zero_add] at eq
      by_cases h : big b z.1 = 0
      · have chk := (zero_iff b (by omega) z.1).2 h
        refine ⟨[z.2],?_,by simp,by simpa using rem,by simp [eq,h],by simp⟩
        change (if z.1.all _ then some [z.2] else _) = _
        rw [ite_eq_left chk]
      · have chk := mt (zero_iff b (by omega) z.1).1 h
        rw [pow_succ] at size
        have small : big b z.1 < c^k := by nlinarith
        have positive : 0 < k := by
          by_contra! zero
          have ke : k=0 := by omega
          rw [ke,pow_zero] at small; omega
        obtain ⟨o,eo,ne,range,ev,can⟩ := ih z.1 valid small positive
        change digits b c k z.1 = some o at eo
        change _ = big b z.1 at ev
        refine ⟨z.2::o,?_,by simp,?_,?_,?_⟩
        · change (if z.1.all _ then _ else (digits b c k z.1).map (z.2::·)) = _
          rw [ite_eq_right chk,eo]; rfl
        · exact List.forall_mem_cons.mpr ⟨rem,range⟩
        · change z.2+c*_ = _; rw [ev,eq,Nat.add_comm]
        · cases o with
          | nil => contradiction
          | cons x os =>
            intro last; have e := can (by simpa using last)
            rw [e] at ev; simp at ev; exact (h ev.symm).elim
  have exp : b ≤ c^b := by
    exact (Nat.lt_two_pow_self (n := b)).le.trans (Nat.pow_le_pow_left hc b)
  have upper := (limited b w ok).trans_le (Nat.pow_le_pow_left exp w.length)
  have enough : big b w < c^(b*w.length+1) := by rw [←pow_mul] at upper; rw [pow_succ]; nlinarith
  obtain ⟨out,e,n,r,v,can⟩ := loops _ w ok enough (by omega)
  exact ⟨out,e,n,r,by simpa [value] using v,can⟩

end RadixDivision

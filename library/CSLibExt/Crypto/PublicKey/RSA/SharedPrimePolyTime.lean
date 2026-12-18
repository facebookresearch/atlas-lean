/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.Computable
import CSLibExt.Crypto.PublicKey.RSA.SharedPrime
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.BitOps
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Factoring RSA moduli that share a prime, with a polynomial-time gcd

`Cslib.Crypto.PublicKey.RSA.Key.gcd_n_eq_of_shared_prime_polyTime` states two facts. The gcd of two
natural numbers is computable in polynomial time (`Turing.TM2ComputableInPolyTime`), with the input
encoded by `Computability.encodingProd` of two copies of `Computability.encodingNatBool` and the
output by `Computability.encodingNatBool`. And two RSA moduli `p * q₁` and `p * q₂`, with `p`, `q₁`
and `q₂` prime and `q₁ ≠ q₂`, have gcd `p`, and dividing each of them by it gives `q₁` and `q₂`;
this second fact is `Key.gcd_n_eq_of_shared_prime`.

For the first fact this file builds a `Turing.FinTM2` that runs the binary gcd algorithm, and proves
that on the encoding of `(x, y)`, a list of length `n`, it halts within `7 n ^ 2 + 18 n + 13` steps
with the binary encoding of `Nat.gcd x y` on its output stack and every other stack empty. In the
source (§3.3), Euclid's algorithm computes a gcd very efficiently, and product and remainder trees
compute the pairwise gcds of many moduli. The machine here treats one pair of numbers and runs the
binary gcd algorithm instead, which needs only comparisons, subtractions and halvings of bit
strings.

## Implementation notes

The machine has seven stacks: the input (bits tagged by `Sum.inl` and `Sum.inr`, as in
`Computability.encodingProd`), the output, the two operands `a` and `b` (least significant bit on
top, as in `Computability.encodeNat`), two scratch stacks and a unary counter of common factors of
two. It splits the input into the operands with `MetaMathlibExt.TM2Program.moveB`, removes the
common factors of two, makes `a` odd, and then repeats: remove the factors of two from `b`; if
`b = 0`, stop; compare `a` and `b` in one least-significant-bit-first pass (the borrow of `b - a`),
swap them when `a > b` while moving them back, and replace `b` by `b - a` in a second pass. Every
round removes at least one bit from the operands, so there are at most `n` rounds of `O(n)` steps.
Finally the machine moves `a` to the output stack and pushes one bit `false` per counted factor of
two on top of it, which gives the binary encoding of the gcd.

## References

* [N. Heninger, Z. Durumeric, E. Wustrow and J. A. Halderman, *Mining Your Ps and Qs: Detection of
  Widespread Weak Keys in Network Devices* (§2.1, §3.3)][heninger2012mining]
-/

namespace Cslib.Crypto.PublicKey.RSA.Key

open Turing Function Computability MetaMathlibExt.TM2Program
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat encodeNat_eq_cons encodeNat_zero)
open MetaMathlibExt.BinaryNatEncoding (length_encodeNat)

/-! ### Binary encodings of natural numbers -/

private theorem encodeNat_two_mul_add_one (n : ℕ) :
    encodeNat (2 * n + 1) = true :: encodeNat n := by
  have h : (2 * n + 1) % 2 = 1 := by omega
  rw [encodeNat_eq_cons (by omega), decide_eq_true h, show (2 * n + 1) / 2 = n by omega]

private theorem encodeNat_two_mul {n : ℕ} (h : n ≠ 0) :
    encodeNat (2 * n) = false :: encodeNat n := by
  have h2 : ¬(2 * n) % 2 = 1 := by omega
  rw [encodeNat_eq_cons (by omega), decide_eq_false h2, show 2 * n / 2 = n by omega]

private theorem encodeNat_ne_nil {x : ℕ} (h : 0 < x) : encodeNat x ≠ [] := by
  rw [encodeNat_eq_cons h.ne']
  exact List.cons_ne_nil _ _

private theorem encodeNat_two_pow_mul (k : ℕ) {g : ℕ} (hg : 0 < g) :
    encodeNat (2 ^ k * g) = List.replicate k false ++ encodeNat g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, encodeNat_two_mul (by positivity), ih,
      List.replicate_succ, List.cons_append]

private theorem length_encodeNat_two_pow_mul (j : ℕ) {x : ℕ} (hx : 0 < x) :
    (encodeNat (2 ^ j * x)).length = j + (encodeNat x).length := by
  rw [encodeNat_two_pow_mul j hx, List.length_append, List.length_replicate]

private theorem length_encodeNat_le {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  simpa only [length_encodeNat] using Nat.size_le_size h

private theorem exists_odd_part (y : ℕ) : ∃ j y', y = 2 ^ j * y' ∧ (y' = 0 ∨ y' % 2 = 1) ∧
    encodeNat y = List.replicate j false ++ encodeNat y' := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact ⟨0, 0, by simp, Or.inl rfl, by simp⟩
  · obtain ⟨j, y', hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
    exact ⟨j, y', rfl, Or.inr (Nat.odd_iff.mp hodd), encodeNat_two_pow_mul j hodd.pos⟩

private theorem bitsVal_nil : bitsVal [] = 0 := rfl

private theorem bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = b.toNat + 2 * bitsVal l := by
  cases b <;> simp [bitsVal]; omega

private theorem getLast?_encodeNat (n : ℕ) : (encodeNat n).getLast? ≠ some false := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [encodeNat_zero]
    · rw [encodeNat_eq_cons hn.ne', List.getLast?_cons]
      rcases Nat.eq_zero_or_pos (n / 2) with h2 | h2
      · have : n % 2 = 1 := by omega
        simp [h2, encodeNat_zero, this]
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp
          (mt List.getLast?_eq_none_iff.mp (encodeNat_ne_nil h2))
        have := ih (n / 2) (by omega)
        rw [hc] at this ⊢
        simpa using this

private theorem exists_eq_encodeNat_append (l : List Bool) :
    ∃ j, l = encodeNat (bitsVal l) ++ List.replicate j false := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons b l ih =>
    obtain ⟨j, hj⟩ := ih
    cases b with
    | false =>
      by_cases h0 : bitsVal l = 0
      · refine ⟨j + 1, ?_⟩
        have hb : bitsVal (false :: l) = 0 := by simp [bitsVal_cons, h0]
        rw [h0, encodeNat_zero, List.nil_append] at hj
        rw [hb, encodeNat_zero, List.nil_append, hj, List.replicate_succ]
      · refine ⟨j, ?_⟩
        rw [bitsVal_cons, Bool.toNat_false, zero_add, encodeNat_two_mul h0, List.cons_append,
          ← hj]
    | true =>
      refine ⟨j, ?_⟩
      rw [bitsVal_cons, Bool.toNat_true, add_comm, encodeNat_two_mul_add_one, List.cons_append,
        ← hj]

/-! ### A parallel pass over two bit lists -/

/-- Borrow out of the bit subtraction `y - x - c`. -/
private def borrow (x y c : Bool) : Bool := (!y && (x || c)) || (x && y && c)

/-- Difference bit of the bit subtraction `y - x - c`. -/
private def diffBit (x y c : Bool) : Bool := xor (xor y x) c

private theorem diffBit_borrow (x y c : Bool) :
    (diffBit x y c).toNat + x.toNat + c.toNat = y.toNat + 2 * (borrow x y c).toNat := by
  cases x <;> cases y <;> cases c <;> rfl

private theorem lt_borrow_iff (x y c : Bool) (m n : ℕ) :
    n < m + (borrow x y c).toNat ↔ y.toNat + 2 * n < x.toNat + 2 * m + c.toNat := by
  cases x <;> cases y <;> cases c <;> simp [borrow] <;> omega

private theorem borrow_le (x y c : Bool) (m n : ℕ)
    (h : x.toNat + 2 * m + c.toNat ≤ y.toNat + 2 * n) : m + (borrow x y c).toNat ≤ n := by
  cases x <;> cases y <;> cases c <;> simp only [borrow, Bool.toNat_false, Bool.toNat_true,
    Bool.not_false, Bool.not_true, Bool.or_false, Bool.or_true, Bool.and_false,
    Bool.and_true] at h ⊢ <;> omega

/-- The bits that a pass pushes: the two lists are read in parallel, least significant bit
first, with a missing bit read as `false`; while the second list has a bit, the pass pushes
`o x y c`, where `c` is the borrow of `y - x` so far. -/
private def passOut (o : Bool → Bool → Bool → Bool) : Bool → List Bool → List Bool → List Bool
  | _, [], [] => []
  | c, x :: xs, [] => passOut o (borrow x false c) xs []
  | c, [], y :: ys => o false y c :: passOut o (borrow false y c) [] ys
  | c, x :: xs, y :: ys => o x y c :: passOut o (borrow x y c) xs ys

private theorem passOut_snd (c : Bool) (xs ys : List Bool) :
    passOut (fun _ y _ => y) c xs ys = ys := by
  induction c, xs, ys using passOut.induct <;> simp [passOut, *]

private theorem length_passOut (o : Bool → Bool → Bool → Bool) (c : Bool)
    (xs ys : List Bool) : (passOut o c xs ys).length = ys.length := by
  induction c, xs, ys using passOut.induct <;> simp [passOut, *]

private theorem bitsVal_passOut_diffBit (c : Bool) (xs ys : List Bool)
    (h : bitsVal xs + c.toNat ≤ bitsVal ys) :
    bitsVal (passOut diffBit c xs ys) + bitsVal xs + c.toNat = bitsVal ys := by
  induction c, xs, ys using passOut.induct with
  | case1 c =>
    simp only [bitsVal_nil, passOut] at h ⊢
    omega
  | case2 c x xs ih =>
    simp only [bitsVal_nil, bitsVal_cons] at h ih ⊢
    have h1 := ih (borrow_le x false c _ 0 (by rw [Bool.toNat_false]; omega))
    rw [passOut]
    omega
  | case3 c y ys ih =>
    simp only [bitsVal_nil, bitsVal_cons] at h ih ⊢
    have h1 := ih (borrow_le false y c 0 _ (by rw [Bool.toNat_false]; omega))
    have hb := diffBit_borrow false y c
    rw [Bool.toNat_false] at hb
    rw [passOut, bitsVal_cons]
    omega
  | case4 c x xs y ys ih =>
    simp only [bitsVal_cons] at h ih ⊢
    have h1 := ih (borrow_le x y c _ _ (by omega))
    have hb := diffBit_borrow x y c
    rw [passOut, bitsVal_cons]
    omega

/-! ### The binary gcd machine -/

/-- Stacks of the binary gcd machine: input, output, the two operands, two scratch stacks and
a unary counter of the common factors of two. -/
private inductive GcdStk | inp | out | a | b | ta | tb | cnt
  deriving DecidableEq

private instance instFintypeGcdStk : Fintype GcdStk where
  elems := ⟨↑[GcdStk.inp, .out, .a, .b, .ta, .tb, .cnt], by decide⟩
  complete := fun k => by cases k <;> decide

/-- Stack alphabets of the binary gcd machine: the input stack holds tagged bits and every
other stack holds bits. -/
@[reducible] private def GcdΓ : GcdStk → Type
  | .inp => Bool ⊕ Bool
  | _ => Bool

/-- Labels of the binary gcd machine. -/
private inductive GcdLab
  | splitA | splitB | loadA | loadB | zero | common | oddA | stripB | head | cmp
  | keepA | keepB | swapA | swapB | subInit | sub | stripT | backB | backA
  | outA | outB | outT | outC | fin
  deriving DecidableEq

private instance instFintypeGcdLab : Fintype GcdLab where
  elems := ⟨↑[GcdLab.splitA, .splitB, .loadA, .loadB, .zero, .common, .oddA, .stripB, .head,
    .cmp, .keepA, .keepB, .swapA, .swapB, .subInit, .sub, .stripT, .backB, .backA, .outA, .outB,
    .outT, .outC, .fin], by decide⟩
  complete := fun l => by cases l <;> decide

/-- State of the binary gcd machine: the last bits read from the two operands and a borrow. -/
private structure GcdSt where
  x : Option Bool
  y : Option Bool
  c : Bool
  deriving DecidableEq, Fintype

private instance instFlagGcdSt : Flag GcdSt := ⟨fun b => ⟨none, none, b⟩, GcdSt.c, fun _ => rfl⟩

/-- The initial (and final) state of the binary gcd machine. -/
private def s₀ : GcdSt := ⟨none, none, false⟩

/-- One round of a parallel pass over the operand stacks: pop a bit of each operand; if both
were empty, exit to `next`; otherwise push the bit of `a` (if any) on `ta`, push `o x y c` on
`tb` if `b` had a bit, update the borrow `c` of `b - a`, and loop. -/
private def passStmt (o : Bool → Bool → Bool → Bool) (self : GcdLab) (next : GcdSt → GcdLab) :
    TM2.Stmt GcdΓ GcdLab GcdSt :=
  let upd : TM2.Stmt GcdΓ GcdLab GcdSt :=
    .load (fun s => { s with c := borrow (s.x.getD false) (s.y.getD false) s.c })
      (.goto fun _ => self)
  let pushY : TM2.Stmt GcdΓ GcdLab GcdSt :=
    .branch (fun s => s.y.isSome)
      (.push .tb (fun s => o (s.x.getD false) (s.y.getD false) s.c) upd) upd
  .pop .a (fun s v => { s with x := v }) <|
    .pop .b (fun s v => { s with y := v }) <|
      .branch (fun s => s.x.isSome || s.y.isSome)
        (.branch (fun s => s.x.isSome) (.push .ta (fun s => s.x.getD false) pushY) pushY)
        (.goto next)

/-- Pop the stack `k` while its top decodes to the bit `false`, then go to `next`. -/
private def stripStmt (k : GcdStk) (d : GcdΓ k → Option Bool) (self next : GcdLab) :
    TM2.Stmt GcdΓ GcdLab GcdSt :=
  .peek k (fun s v => { s with y := v.bind d }) <|
    .branch (fun s => decide (s.y = some false))
      (.pop k (fun s _ => s) (.goto fun _ => self)) (.goto fun _ => next)

/-- The program of the binary gcd machine. -/
private def gcdProg : GcdLab → TM2.Stmt GcdΓ GcdLab GcdSt
  | .splitA => moveB .inp .ta Sum.getLeft? id .splitA .splitB
  | .splitB => moveB .inp .tb Sum.getRight? id .splitB .loadA
  | .loadA => moveB .ta .a some id .loadA .loadB
  | .loadB => moveB .tb .b some id .loadB .zero
  | .zero =>
    .peek .a (fun s v => { s with x := v }) <| .peek .b (fun s v => { s with y := v }) <|
      .branch (fun s => s.x.isNone) (.goto fun _ => .outB) <|
        .branch (fun s => s.y.isNone) (.goto fun _ => .outA) (.goto fun _ => .common)
  | .common =>
    .peek .a (fun s v => { s with x := v }) <| .peek .b (fun s v => { s with y := v }) <|
      .branch (fun s => decide (s.x = some false) && decide (s.y = some false))
        (.pop .a (fun s _ => s) <| .pop .b (fun s _ => s) <| .push .cnt (fun _ => true) <|
          .goto fun _ => .common)
        (.goto fun _ => .oddA)
  | .oddA => stripStmt .a some .oddA .stripB
  | .stripB => stripStmt .b some .stripB .head
  | .head =>
    .peek .b (fun s v => { s with y := v }) <|
      .branch (fun s => s.y.isNone) (.goto fun _ => .outA)
        (.load (fun _ => s₀) <| .goto fun _ => .cmp)
  | .cmp => passStmt (fun _ y _ => y) .cmp fun s => if s.c then .swapA else .keepA
  | .keepA => moveB .ta .a some id .keepA .keepB
  | .keepB => moveB .tb .b some id .keepB .subInit
  | .swapA => moveB .ta .b some id .swapA .swapB
  | .swapB => moveB .tb .a some id .swapB .subInit
  | .subInit => .load (fun _ => s₀) <| .goto fun _ => .sub
  | .sub => passStmt diffBit .sub fun _ => .stripT
  | .stripT => stripStmt .tb some .stripT .backB
  | .backB => moveB .tb .b some id .backB .backA
  | .backA => moveB .ta .a some id .backA .stripB
  | .outA => moveB .a .ta some id .outA .outT
  | .outB => moveB .b .ta some id .outB .outT
  | .outT => moveB .ta .out some id .outT .outC
  | .outC => moveB .cnt .out some (fun _ => false) .outC .fin
  | .fin => .load (fun _ => s₀) .halt

/-- Contents of the seven stacks of the binary gcd machine. -/
private def stk (i : List (Bool ⊕ Bool)) (o a b ta tb cn : List Bool) : ∀ k, List (GcdΓ k)
  | .inp => i
  | .out => o
  | .a => a
  | .b => b
  | .ta => ta
  | .tb => tb
  | .cnt => cn

@[simp] private theorem update_stk_inp (i l : List (Bool ⊕ Bool)) (o a b ta tb cn : List Bool) :
    update (stk i o a b ta tb cn) .inp l = stk l o a b ta tb cn := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_stk_out (i : List (Bool ⊕ Bool)) (o a b ta tb cn l : List Bool) :
    update (stk i o a b ta tb cn) .out l = stk i l a b ta tb cn := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_stk_a (i : List (Bool ⊕ Bool)) (o a b ta tb cn l : List Bool) :
    update (stk i o a b ta tb cn) .a l = stk i o l b ta tb cn := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_stk_b (i : List (Bool ⊕ Bool)) (o a b ta tb cn l : List Bool) :
    update (stk i o a b ta tb cn) .b l = stk i o a l ta tb cn := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_stk_ta (i : List (Bool ⊕ Bool)) (o a b ta tb cn l : List Bool) :
    update (stk i o a b ta tb cn) .ta l = stk i o a b l tb cn := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_stk_tb (i : List (Bool ⊕ Bool)) (o a b ta tb cn l : List Bool) :
    update (stk i o a b ta tb cn) .tb l = stk i o a b ta l cn := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_stk_cnt (i : List (Bool ⊕ Bool)) (o a b ta tb cn l : List Bool) :
    update (stk i o a b ta tb cn) .cnt l = stk i o a b ta tb l := by
  funext k
  cases k <;> rfl

/-! ### Runs of the building blocks -/

/-- A run of `moveB` in the binary gcd machine, with the final stacks as two updates. -/
private theorem move_run {self next : GcdLab} {src dst : GcdStk} {d : GcdΓ src → Option Bool}
    {g : Bool → GcdΓ dst} (hp : gcdProg self = moveB src dst d g self next) (hne : src ≠ dst)
    (p : List Bool) (xs A : List (GcdΓ src)) (v : GcdSt) (S : ∀ k, List (GcdΓ k))
    (hS : S src = xs ++ A) (hxs : IsBitBlock d xs p) (hA : EndsBitBlock d A) :
    ∃ v', Run gcdProg (p.length + 1) ⟨some self, v, S⟩
      ⟨some next, v', update (update S src A) dst ((p.map g).reverse ++ S dst)⟩ := by
  obtain ⟨v', S', hrun, h1, h2, h3⟩ := moveB_run hp hne p xs A v S hS hxs hA
  refine ⟨v', ?_⟩
  have hS' : S' = update (update S src A) dst ((p.map g).reverse ++ S dst) := by
    funext k
    by_cases hk : k = dst
    · subst hk
      rw [update_self, h2]
    · rw [update_of_ne hk]
      by_cases hk' : k = src
      · subst hk'
        rw [update_self, h1]
      · rw [update_of_ne hk', h3 k hk' hk]
  rw [← hS']
  exact hrun

/-- A run of `stripStmt`: it pops `n` symbols `false` and stops at the first other symbol. -/
private theorem strip_run {self next : GcdLab} {k : GcdStk} {d : GcdΓ k → Option Bool}
    {z : GcdΓ k} (hp : gcdProg self = stripStmt k d self next) (hz : d z = some false)
    (rest : List (GcdΓ k)) (hrest : rest.head?.bind d ≠ some false) :
    ∀ (n : ℕ) (v : GcdSt) (S : ∀ k, List (GcdΓ k)), S k = List.replicate n z ++ rest →
      ∃ v', Run gcdProg (n + 1) ⟨some self, v, S⟩ ⟨some next, v', update S k rest⟩ := by
  intro n
  induction n with
  | zero =>
    intro v S hS
    rw [List.replicate_zero, List.nil_append] at hS
    refine ⟨{ v with y := rest.head?.bind d }, Run.single ?_⟩
    have hu : update S k rest = S := by rw [← hS, update_eq_self]
    simp [hp, stripStmt, TM2.stepAux, hS, hrest, hu]
  | succ n ih =>
    intro v S hS
    obtain ⟨v', h⟩ := ih { v with y := some false } (update S k (List.replicate n z ++ rest))
      (by rw [update_self])
    refine ⟨v', Run.head ?_ (by rwa [update_idem] at h)⟩
    simp [TM2.step, hp, stripStmt, TM2.stepAux, hS, List.replicate_succ, hz]

/-- A run of a parallel pass, with the borrow `c` of `b - a` in the state. -/
private theorem pass_run {o : Bool → Bool → Bool → Bool} {self : GcdLab}
    {next : GcdSt → GcdLab} (hp : gcdProg self = passStmt o self next)
    (i : List (Bool ⊕ Bool)) (out cn : List Bool) :
    ∀ (c : Bool) (xs ys : List Bool) (ta tb : List Bool) (v : GcdSt), v.c = c →
      Run gcdProg (max xs.length ys.length + 1) ⟨some self, v, stk i out xs ys ta tb cn⟩
        ⟨some (next ⟨none, none, decide (bitsVal ys < bitsVal xs + c.toNat)⟩),
          ⟨none, none, decide (bitsVal ys < bitsVal xs + c.toNat)⟩,
          stk i out [] [] (xs.reverse ++ ta) ((passOut o c xs ys).reverse ++ tb) cn⟩ := by
  intro c xs ys
  induction c, xs, ys using passOut.induct with
  | case1 c =>
    intro ta tb v hv
    have hc : decide (bitsVal [] < bitsVal [] + c.toNat) = c := by cases c <;> rfl
    rw [hc]
    refine Run.single ?_
    obtain ⟨vx, vy, vc⟩ := v
    subst hv
    simp [hp, passStmt, TM2.stepAux, stk, passOut]
  | case2 c x xs ih =>
    intro ta tb v hv
    have h := ih (x :: ta) tb ⟨some x, none, borrow x false c⟩ rfl
    have hc : decide (bitsVal [] < bitsVal xs + (borrow x false c).toNat) =
        decide (bitsVal [] < bitsVal (x :: xs) + c.toNat) := by
      rw [decide_eq_decide, lt_borrow_iff]
      simp only [bitsVal_nil, bitsVal_cons, Bool.toNat_false]
    rw [hc] at h
    have hstep : TM2.step gcdProg ⟨some self, v, stk i out (x :: xs) [] ta tb cn⟩ =
        some ⟨some self, ⟨some x, none, borrow x false c⟩,
          stk i out xs [] (x :: ta) tb cn⟩ := by
      obtain ⟨vx, vy, vc⟩ := v
      subst hv
      simp [TM2.step, hp, passStmt, TM2.stepAux, stk]
    rw [show (x :: xs).reverse ++ ta = xs.reverse ++ x :: ta by simp, passOut]
    exact (Run.head hstep h).of_eq (by simp)
  | case3 c y ys ih =>
    intro ta tb v hv
    have h := ih ta (o false y c :: tb) ⟨none, some y, borrow false y c⟩ rfl
    have hc : decide (bitsVal ys < bitsVal [] + (borrow false y c).toNat) =
        decide (bitsVal (y :: ys) < bitsVal [] + c.toNat) := by
      rw [decide_eq_decide, lt_borrow_iff]
      simp only [bitsVal_nil, bitsVal_cons, Bool.toNat_false]
    rw [hc] at h
    have hstep : TM2.step gcdProg ⟨some self, v, stk i out [] (y :: ys) ta tb cn⟩ =
        some ⟨some self, ⟨none, some y, borrow false y c⟩,
          stk i out [] ys ta (o false y c :: tb) cn⟩ := by
      obtain ⟨vx, vy, vc⟩ := v
      subst hv
      simp [TM2.step, hp, passStmt, TM2.stepAux, stk]
    rw [passOut, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (Run.head hstep h).of_eq (by simp)
  | case4 c x xs y ys ih =>
    intro ta tb v hv
    have h := ih (x :: ta) (o x y c :: tb) ⟨some x, some y, borrow x y c⟩ rfl
    have hc : decide (bitsVal ys < bitsVal xs + (borrow x y c).toNat) =
        decide (bitsVal (y :: ys) < bitsVal (x :: xs) + c.toNat) := by
      rw [decide_eq_decide, lt_borrow_iff]
      simp only [bitsVal_cons]
    rw [hc] at h
    have hstep : TM2.step gcdProg ⟨some self, v, stk i out (x :: xs) (y :: ys) ta tb cn⟩ =
        some ⟨some self, ⟨some x, some y, borrow x y c⟩,
          stk i out xs ys (x :: ta) (o x y c :: tb) cn⟩ := by
      obtain ⟨vx, vy, vc⟩ := v
      subst hv
      simp [TM2.step, hp, passStmt, TM2.stepAux, stk]
    rw [show (x :: xs).reverse ++ ta = xs.reverse ++ x :: ta by simp, passOut,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (Run.head hstep h).of_eq (by simp)

/-! ### Runs of the phases -/

private theorem input_run (x y : ℕ) :
    ∃ v, Run gcdProg (2 * (encodeNat x).length + 2 * (encodeNat y).length + 4)
      ⟨some .splitA, s₀, stk ((encodeNat x).map Sum.inl ++ (encodeNat y).map Sum.inr)
        [] [] [] [] [] []⟩
      ⟨some .zero, v, stk [] [] (encodeNat x) (encodeNat y) [] [] []⟩ := by
  obtain ⟨v₁, h₁⟩ := move_run (self := .splitA) (src := .inp) (dst := .ta) rfl (by decide)
    (encodeNat x) ((encodeNat x).map Sum.inl) ((encodeNat y).map Sum.inr) s₀
    (stk ((encodeNat x).map Sum.inl ++ (encodeNat y).map Sum.inr) [] [] [] [] [] []) rfl
    (by simp [IsBitBlock, Function.comp_def])
    (by cases encodeNat y <;> simp [EndsBitBlock])
  obtain ⟨v₂, h₂⟩ := move_run (self := .splitB) (src := .inp) (dst := .tb) rfl (by decide)
    (encodeNat y) ((encodeNat y).map Sum.inr) [] v₁
    (stk ((encodeNat y).map Sum.inr) [] [] [] (encodeNat x).reverse [] []) (by simp [stk])
    (by simp [IsBitBlock, Function.comp_def]) (by simp [EndsBitBlock])
  obtain ⟨v₃, h₃⟩ := move_run (self := .loadA) (src := .ta) (dst := .a) rfl (by decide)
    (encodeNat x).reverse (encodeNat x).reverse [] v₂
    (stk [] [] [] [] (encodeNat x).reverse (encodeNat y).reverse []) (by simp [stk]) rfl rfl
  obtain ⟨v₄, h₄⟩ := move_run (self := .loadB) (src := .tb) (dst := .b) rfl (by decide)
    (encodeNat y).reverse (encodeNat y).reverse [] v₃
    (stk [] [] (encodeNat x) [] [] (encodeNat y).reverse []) (by simp [stk]) rfl rfl
  simp only [update_stk_inp, update_stk_ta, update_stk_tb, update_stk_a, update_stk_b, stk,
    List.map_id_fun, id_eq, List.append_nil, List.reverse_reverse] at h₁ h₂ h₃ h₄
  refine ⟨v₄, (h₁.trans (h₂.trans (h₃.trans h₄))).of_eq ?_⟩
  simp only [List.length_reverse]
  omega

private theorem zero_run (a b : List Bool) (v : GcdSt) :
    Run gcdProg 1 ⟨some .zero, v, stk [] [] a b [] [] []⟩
      ⟨some (if a = [] then .outB else if b = [] then .outA else .common),
        ⟨a.head?, b.head?, v.c⟩, stk [] [] a b [] [] []⟩ := by
  refine Run.single ?_
  cases a <;> cases b <;> simp [gcdProg, TM2.stepAux, stk]

private theorem outA_run (l C : List Bool) (v : GcdSt) :
    ∃ v', Run gcdProg (l.length + 1) ⟨some .outA, v, stk [] [] l [] [] [] C⟩
      ⟨some .outT, v', stk [] [] [] [] l.reverse [] C⟩ := by
  obtain ⟨v₁, h₁⟩ := move_run (self := .outA) (src := .a) (dst := .ta) rfl (by decide) l l [] v
    (stk [] [] l [] [] [] C) (by simp [stk]) rfl rfl
  simp only [update_stk_a, update_stk_ta, stk, List.map_id_fun, id_eq, List.append_nil] at h₁
  exact ⟨v₁, h₁⟩

private theorem outB_run (l C : List Bool) (v : GcdSt) :
    ∃ v', Run gcdProg (l.length + 1) ⟨some .outB, v, stk [] [] [] l [] [] C⟩
      ⟨some .outT, v', stk [] [] [] [] l.reverse [] C⟩ := by
  obtain ⟨v₁, h₁⟩ := move_run (self := .outB) (src := .b) (dst := .ta) rfl (by decide) l l [] v
    (stk [] [] [] l [] [] C) (by simp [stk]) rfl rfl
  simp only [update_stk_b, update_stk_ta, stk, List.map_id_fun, id_eq, List.append_nil] at h₁
  exact ⟨v₁, h₁⟩

private theorem outT_run (l : List Bool) (k : ℕ) (v : GcdSt) :
    Run gcdProg (l.length + k + 3)
      ⟨some .outT, v, stk [] [] [] [] l.reverse [] (List.replicate k true)⟩
      ⟨none, s₀, stk [] (List.replicate k false ++ l) [] [] [] [] []⟩ := by
  obtain ⟨v₁, h₁⟩ := move_run (self := .outT) (src := .ta) (dst := .out) rfl (by decide)
    l.reverse l.reverse [] v (stk [] [] [] [] l.reverse [] (List.replicate k true))
    (by simp [stk]) rfl rfl
  obtain ⟨v₂, h₂⟩ := move_run (self := .outC) (src := .cnt) (dst := .out) (g := fun _ => false)
    (next := .fin) rfl (by decide) (List.replicate k true) (List.replicate k true) [] v₁
    (stk [] l [] [] [] [] (List.replicate k true)) (by simp [stk]) rfl rfl
  have h₃ : Run gcdProg 1 ⟨some .fin, v₂, stk [] (List.replicate k false ++ l) [] [] [] [] []⟩
      ⟨none, s₀, stk [] (List.replicate k false ++ l) [] [] [] [] []⟩ :=
    Run.single (by simp [gcdProg, TM2.stepAux])
  simp only [update_stk_ta, update_stk_out, update_stk_cnt, stk, List.map_id_fun, id_eq,
    List.append_nil, List.reverse_reverse, List.map_const', List.reverse_replicate,
    List.length_replicate, List.length_reverse] at h₁ h₂
  exact (h₁.trans (h₂.trans h₃)).of_eq (by omega)

private theorem common_run : ∀ (x y : ℕ), 0 < x → 0 < y → ∀ (C : List Bool) (v : GcdSt),
    ∃ j x' y' v', x = 2 ^ j * x' ∧ y = 2 ^ j * y' ∧ (x' % 2 = 1 ∨ y' % 2 = 1) ∧
      Run gcdProg (j + 1) ⟨some .common, v, stk [] [] (encodeNat x) (encodeNat y) [] [] C⟩
        ⟨some .oddA, v', stk [] [] (encodeNat x') (encodeNat y') [] []
          (List.replicate j true ++ C)⟩ := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hx hy C v
    by_cases he : x % 2 = 0 ∧ y % 2 = 0
    · obtain ⟨j, x', y', v', hx', hy', hodd, hrun⟩ :=
        ih (x / 2) (by omega) (y / 2) (by omega) (by omega) (true :: C)
          ⟨some false, some false, v.c⟩
      refine ⟨j + 1, x', y', v', ?_, ?_, hodd, ?_⟩
      · rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc, ← hx']
        omega
      · rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc, ← hy']
        omega
      · have hstep :
            TM2.step gcdProg ⟨some .common, v, stk [] [] (encodeNat x) (encodeNat y) [] [] C⟩ =
              some ⟨some .common, ⟨some false, some false, v.c⟩,
                stk [] [] (encodeNat (x / 2)) (encodeNat (y / 2)) [] [] (true :: C)⟩ := by
          rw [encodeNat_eq_cons hx.ne', encodeNat_eq_cons hy.ne']
          have h1 : decide (x % 2 = 1) = false := by simp only [decide_eq_false_iff_not]; omega
          have h2 : decide (y % 2 = 1) = false := by simp only [decide_eq_false_iff_not]; omega
          rw [h1, h2]
          simp [TM2.step, gcdProg, TM2.stepAux, stk]
        rw [show List.replicate (j + 1) true ++ C = List.replicate j true ++ true :: C by
          simp [List.replicate_succ']]
        exact Run.head hstep hrun
    · refine ⟨0, x, y, ⟨(encodeNat x).head?, (encodeNat y).head?, v.c⟩, by simp, by simp,
        by omega, Run.single ?_⟩
      rw [encodeNat_eq_cons hx.ne', encodeNat_eq_cons hy.ne']
      simp [gcdProg, TM2.stepAux, stk]
      omega

private theorem oddA_run (x : ℕ) (hx : 0 < x) (b C : List Bool) (v : GcdSt) :
    ∃ j x' v', x = 2 ^ j * x' ∧ x' % 2 = 1 ∧
      Run gcdProg (j + 1) ⟨some .oddA, v, stk [] [] (encodeNat x) b [] [] C⟩
        ⟨some .stripB, v', stk [] [] (encodeNat x') b [] [] C⟩ := by
  obtain ⟨j, x', hx', hodd, henc⟩ := exists_odd_part x
  have hodd' : x' % 2 = 1 := hodd.resolve_left (by rintro rfl; simp at hx'; omega)
  obtain ⟨v', h⟩ := strip_run (self := .oddA) (k := .a) (d := some) (z := false) rfl rfl
    (encodeNat x') (by rw [encodeNat_eq_cons (by omega)]; simp [hodd']) j v
    (stk [] [] (encodeNat x) b [] [] C) henc
  exact ⟨j, x', v', hx', hodd', by simpa using h⟩

private theorem stripB_run (y : ℕ) (a C : List Bool) (v : GcdSt) :
    ∃ j y' v', y = 2 ^ j * y' ∧ (y' = 0 ∨ y' % 2 = 1) ∧
      (encodeNat y).length = j + (encodeNat y').length ∧
      Run gcdProg (j + 1) ⟨some .stripB, v, stk [] [] a (encodeNat y) [] [] C⟩
        ⟨some .head, v', stk [] [] a (encodeNat y') [] [] C⟩ := by
  obtain ⟨j, y', hy', hodd, henc⟩ := exists_odd_part y
  have hh : (encodeNat y').head?.bind some ≠ some false := by
    rcases hodd with rfl | hodd
    · simp [encodeNat_zero]
    · rw [encodeNat_eq_cons (by omega)]
      simp [hodd]
  obtain ⟨v', h⟩ := strip_run (self := .stripB) (k := .b) (d := some) (z := false) rfl rfl
    (encodeNat y') hh j v (stk [] [] a (encodeNat y) [] [] C) henc
  exact ⟨j, y', v', hy', hodd, by simp [henc], by simpa using h⟩

private theorem stripT_run (l ta C : List Bool) (v : GcdSt) :
    ∃ j v', l.length = (encodeNat (bitsVal l)).length + j ∧
      Run gcdProg (j + 1) ⟨some .stripT, v, stk [] [] [] [] ta l.reverse C⟩
        ⟨some .backB, v', stk [] [] [] [] ta (encodeNat (bitsVal l)).reverse C⟩ := by
  obtain ⟨j, hj⟩ := exists_eq_encodeNat_append l
  have hh : (encodeNat (bitsVal l)).reverse.head?.bind some ≠ some false := by
    simpa using getLast?_encodeNat (bitsVal l)
  have hrev : l.reverse = List.replicate j false ++ (encodeNat (bitsVal l)).reverse := by
    conv_lhs => rw [hj]
    simp
  obtain ⟨v', h⟩ := strip_run (self := .stripT) (k := .tb) (d := some) (z := false) rfl rfl
    (encodeNat (bitsVal l)).reverse hh j v (stk [] [] [] [] ta l.reverse C) hrev
  refine ⟨j, v', ?_, by simpa using h⟩
  conv_lhs => rw [hj]
  simp

/-! ### The main loop -/

private theorem head_run_nil (l C : List Bool) (v : GcdSt) :
    Run gcdProg 1 ⟨some .head, v, stk [] [] l [] [] [] C⟩
      ⟨some .outA, { v with y := none }, stk [] [] l [] [] [] C⟩ :=
  Run.single (by simp [gcdProg, TM2.stepAux, stk])

private theorem head_run_cons (l : List Bool) (y : Bool) (ys C : List Bool) (v : GcdSt) :
    Run gcdProg 1 ⟨some .head, v, stk [] [] l (y :: ys) [] [] C⟩
      ⟨some .cmp, s₀, stk [] [] l (y :: ys) [] [] C⟩ :=
  Run.single (by simp [gcdProg, TM2.stepAux, stk])

private theorem cmp_run (a b : ℕ) (C : List Bool) :
    Run gcdProg (max (encodeNat a).length (encodeNat b).length + 1)
      ⟨some .cmp, s₀, stk [] [] (encodeNat a) (encodeNat b) [] [] C⟩
      ⟨some (if b < a then .swapA else .keepA), ⟨none, none, decide (b < a)⟩,
        stk [] [] [] [] (encodeNat a).reverse (encodeNat b).reverse C⟩ := by
  have h := pass_run (self := .cmp) (o := fun _ y _ => y)
    (next := fun s => if s.c then .swapA else .keepA) rfl [] [] C false (encodeNat a)
    (encodeNat b) [] [] s₀ rfl
  simp only [bitsVal_encodeNat, Bool.toNat_false, add_zero, passOut_snd, List.append_nil,
    decide_eq_true_eq] at h
  exact h

private theorem restore_run (a b : ℕ) (C : List Bool) (v : GcdSt) :
    ∃ v', Run gcdProg ((encodeNat a).length + (encodeNat b).length + 2)
      ⟨some (if b < a then .swapA else .keepA), v,
        stk [] [] [] [] (encodeNat a).reverse (encodeNat b).reverse C⟩
      ⟨some .subInit, v', stk [] [] (encodeNat (min a b)) (encodeNat (max a b)) [] [] C⟩ := by
  by_cases h : b < a
  · simp only [h, ↓reduceIte, min_eq_right h.le, max_eq_left h.le]
    obtain ⟨v₁, h₁⟩ := move_run (self := .swapA) (src := .ta) (dst := .b) rfl (by decide)
      (encodeNat a).reverse (encodeNat a).reverse [] v
      (stk [] [] [] [] (encodeNat a).reverse (encodeNat b).reverse C) (by simp [stk]) rfl rfl
    obtain ⟨v₂, h₂⟩ := move_run (self := .swapB) (src := .tb) (dst := .a) rfl (by decide)
      (encodeNat b).reverse (encodeNat b).reverse [] v₁
      (stk [] [] [] (encodeNat a) [] (encodeNat b).reverse C) (by simp [stk]) rfl rfl
    simp only [update_stk_ta, update_stk_tb, update_stk_a, update_stk_b, stk, List.map_id_fun,
      id_eq, List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂
    exact ⟨v₂, (h₁.trans h₂).of_eq (by omega)⟩
  · have hab : a ≤ b := by omega
    simp only [h, ↓reduceIte, min_eq_left hab, max_eq_right hab]
    obtain ⟨v₁, h₁⟩ := move_run (self := .keepA) (src := .ta) (dst := .a) rfl (by decide)
      (encodeNat a).reverse (encodeNat a).reverse [] v
      (stk [] [] [] [] (encodeNat a).reverse (encodeNat b).reverse C) (by simp [stk]) rfl rfl
    obtain ⟨v₂, h₂⟩ := move_run (self := .keepB) (src := .tb) (dst := .b) rfl (by decide)
      (encodeNat b).reverse (encodeNat b).reverse [] v₁
      (stk [] [] (encodeNat a) [] [] (encodeNat b).reverse C) (by simp [stk]) rfl rfl
    simp only [update_stk_ta, update_stk_tb, update_stk_a, update_stk_b, stk, List.map_id_fun,
      id_eq, List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂
    exact ⟨v₂, (h₁.trans h₂).of_eq (by omega)⟩

private theorem subInit_run (v : GcdSt) (S : ∀ k, List (GcdΓ k)) :
    Run gcdProg 1 ⟨some .subInit, v, S⟩ ⟨some .sub, s₀, S⟩ :=
  Run.single (by simp [gcdProg, TM2.stepAux])

private theorem sub_run (a b : ℕ) (hab : a ≤ b) (C : List Bool) :
    ∃ r v', bitsVal r = b - a ∧ r.length = (encodeNat b).length ∧
      Run gcdProg (max (encodeNat a).length (encodeNat b).length + 1)
        ⟨some .sub, s₀, stk [] [] (encodeNat a) (encodeNat b) [] [] C⟩
        ⟨some .stripT, v', stk [] [] [] [] (encodeNat a).reverse r.reverse C⟩ := by
  have h := pass_run (self := .sub) (o := diffBit) (next := fun _ => .stripT) rfl [] [] C false
    (encodeNat a) (encodeNat b) [] [] s₀ rfl
  simp only [List.append_nil] at h
  have hv := bitsVal_passOut_diffBit false (encodeNat a) (encodeNat b)
    (by simp [bitsVal_encodeNat, hab])
  rw [bitsVal_encodeNat, bitsVal_encodeNat, Bool.toNat_false, add_zero] at hv
  exact ⟨_, _, by omega, length_passOut _ _ _ _, h⟩

private theorem back_run (a d : ℕ) (C : List Bool) (v : GcdSt) :
    ∃ v', Run gcdProg ((encodeNat d).length + (encodeNat a).length + 2)
      ⟨some .backB, v, stk [] [] [] [] (encodeNat a).reverse (encodeNat d).reverse C⟩
      ⟨some .stripB, v', stk [] [] (encodeNat a) (encodeNat d) [] [] C⟩ := by
  obtain ⟨v₁, h₁⟩ := move_run (self := .backB) (src := .tb) (dst := .b) rfl (by decide)
    (encodeNat d).reverse (encodeNat d).reverse [] v
    (stk [] [] [] [] (encodeNat a).reverse (encodeNat d).reverse C) (by simp [stk]) rfl rfl
  obtain ⟨v₂, h₂⟩ := move_run (self := .backA) (src := .ta) (dst := .a) rfl (by decide)
    (encodeNat a).reverse (encodeNat a).reverse [] v₁
    (stk [] [] [] (encodeNat d) (encodeNat a).reverse [] C) (by simp [stk]) rfl rfl
  simp only [update_stk_ta, update_stk_tb, update_stk_a, update_stk_b, stk, List.map_id_fun,
    id_eq, List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂
  exact ⟨v₂, (h₁.trans h₂).of_eq (by omega)⟩

/-- One round of the main loop: from two odd operands `a` and `b` to `min a b` and the odd part
of `max a b - min a b`. -/
private theorem iter_run (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 1) (C : List Bool)
    (v : GcdSt) :
    ∃ a' b' v', a' % 2 = 1 ∧ (b' = 0 ∨ b' % 2 = 1) ∧ Nat.gcd a' b' = Nat.gcd a b ∧
      (encodeNat a').length + (encodeNat b').length <
        (encodeNat a).length + (encodeNat b).length ∧
      RunLe gcdProg (7 * ((encodeNat a).length + (encodeNat b).length) + 10)
        ⟨some .head, v, stk [] [] (encodeNat a) (encodeNat b) [] [] C⟩
        ⟨some .head, v', stk [] [] (encodeNat a') (encodeNat b') [] [] C⟩ := by
  set a₁ := min a b with ha₁
  set b₁ := max a b with hb₁
  have hab₁ : a₁ ≤ b₁ := min_le_max
  have ha₁o : a₁ % 2 = 1 := by
    rw [ha₁]
    rcases min_choice a b with h | h <;> rw [h] <;> assumption
  have hb₁o : b₁ % 2 = 1 := by
    rw [hb₁]
    rcases max_choice a b with h | h <;> rw [h] <;> assumption
  have hlen : (encodeNat a₁).length + (encodeNat b₁).length =
      (encodeNat a).length + (encodeNat b).length := by
    rcases le_total a b with h | h
    · rw [ha₁, hb₁, min_eq_left h, max_eq_right h]
    · rw [ha₁, hb₁, min_eq_right h, max_eq_left h, add_comm]
  obtain ⟨y, ys, hys⟩ : ∃ y ys, encodeNat b = y :: ys :=
    ⟨_, _, encodeNat_eq_cons (show b ≠ 0 by omega)⟩
  have h₁ := head_run_cons (encodeNat a) y ys C v
  rw [← hys] at h₁
  have h₂ := cmp_run a b C
  obtain ⟨v₃, h₃⟩ := restore_run a b C ⟨none, none, decide (b < a)⟩
  have h₄ := subInit_run v₃ (stk [] [] (encodeNat a₁) (encodeNat b₁) [] [] C)
  obtain ⟨r, v₅, hr, hrl, h₅⟩ := sub_run a₁ b₁ hab₁ C
  obtain ⟨j, v₆, hj, h₆⟩ := stripT_run r (encodeNat a₁).reverse C v₅
  rw [hr] at hj h₆
  obtain ⟨v₇, h₇⟩ := back_run a₁ (b₁ - a₁) C v₆
  obtain ⟨k, b', v₈, hb', hb'o, hk, h₈⟩ := stripB_run (b₁ - a₁) (encodeNat a₁) C v₇
  have hle := length_encodeNat_le (show b₁ - a₁ ≤ b₁ by omega)
  have hlt : (encodeNat b').length < (encodeNat b₁).length := by
    rcases Nat.eq_zero_or_pos (b₁ - a₁) with h0 | hpos
    · have : b' = 0 := by
        rw [h0] at hb'
        exact (mul_eq_zero.mp hb'.symm).resolve_left (by positivity)
      rw [this, encodeNat_zero]
      exact List.length_pos_iff.mpr (encodeNat_ne_nil (show 0 < b₁ by omega))
    · have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [pow_zero, one_mul] at hb'
          rcases hb'o with h | h <;> omega
        · exact hk0
      omega
  have hgcd : Nat.gcd a₁ b' = Nat.gcd a b := by
    have hcop : Nat.Coprime (2 ^ k) a₁ :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha₁o))
    rw [← hcop.gcd_mul_left_cancel_right b', ← hb', Nat.gcd_sub_self_right hab₁, ha₁, hb₁]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Nat.gcd_comm]
  refine ⟨a₁, b', v₈, ha₁o, hb'o, hgcd, by omega, ?_⟩
  have hrun := h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans (h₇.trans h₈))))))
  refine hrun.le ?_
  have hm₁ : max (encodeNat a).length (encodeNat b).length ≤
      (encodeNat a).length + (encodeNat b).length := by omega
  have hm₂ : max (encodeNat a₁).length (encodeNat b₁).length ≤
      (encodeNat a).length + (encodeNat b).length := by omega
  omega

/-- The main loop: from an odd `a` and a `b` that is odd or zero to `gcd a b`, in at most
`μ (7 W + 10) + 1` steps when the two encodings have total length at most `μ ≤ W`. -/
private theorem loop_run (W : ℕ) (C : List Bool) : ∀ μ, μ ≤ W → ∀ (a b : ℕ) (v : GcdSt),
    a % 2 = 1 → (b = 0 ∨ b % 2 = 1) → (encodeNat a).length + (encodeNat b).length ≤ μ →
    ∃ v', RunLe gcdProg (μ * (7 * W + 10) + 1)
      ⟨some .head, v, stk [] [] (encodeNat a) (encodeNat b) [] [] C⟩
      ⟨some .outA, v', stk [] [] (encodeNat (Nat.gcd a b)) [] [] [] C⟩ := by
  intro μ
  induction μ with
  | zero =>
    intro _ a b v ha _ hL
    have := List.length_pos_iff.mpr (encodeNat_ne_nil (show 0 < a by omega))
    omega
  | succ μ ih =>
    intro hμ a b v ha hb hL
    rcases hb with rfl | hb
    · rw [encodeNat_zero, Nat.gcd_zero_right]
      exact ⟨_, (head_run_nil (encodeNat a) C v).le (by omega)⟩
    · obtain ⟨a', b', v', ha', hb', hg, hlt, hrun⟩ := iter_run a b ha hb C v
      obtain ⟨v'', hrun'⟩ := ih (by omega) a' b' v' ha' hb' (by omega)
      rw [hg] at hrun'
      refine ⟨v'', (hrun.trans hrun').mono ?_⟩
      rw [Nat.add_one_mul μ]
      omega

/-- The whole run of the binary gcd machine, from the input encoding of `(x, y)` to the halting
configuration with the encoding of `gcd x y` on the output stack. -/
private theorem gcd_run (x y : ℕ) :
    RunLe gcdProg (7 * ((encodeNat x).length + (encodeNat y).length) *
        ((encodeNat x).length + (encodeNat y).length) +
        18 * ((encodeNat x).length + (encodeNat y).length) + 13)
      ⟨some .splitA, s₀, stk ((encodeNat x).map Sum.inl ++ (encodeNat y).map Sum.inr)
        [] [] [] [] [] []⟩
      ⟨none, s₀, stk [] (encodeNat (Nat.gcd x y)) [] [] [] [] []⟩ := by
  set N := (encodeNat x).length + (encodeNat y).length with hN
  obtain ⟨v₁, h₁⟩ := input_run x y
  have h₂ := zero_run (encodeNat x) (encodeNat y) v₁
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [encodeNat_zero] at h₁ h₂ ⊢
    simp only [↓reduceIte] at h₂
    obtain ⟨v₃, h₃⟩ := outB_run (encodeNat y) [] ⟨none, (encodeNat y).head?, v₁.c⟩
    have h₄ := outT_run (encodeNat y) 0 v₃
    simp only [List.replicate_zero, List.nil_append, add_zero] at h₄
    rw [Nat.gcd_zero_left]
    refine (h₁.trans (h₂.trans (h₃.trans h₄))).le ?_
    simp only [List.length_nil] at hN ⊢
    omega
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [encodeNat_zero] at h₁ h₂ ⊢
    simp only [encodeNat_ne_nil hx, ↓reduceIte] at h₂
    obtain ⟨v₃, h₃⟩ := outA_run (encodeNat x) [] ⟨(encodeNat x).head?, none, v₁.c⟩
    have h₄ := outT_run (encodeNat x) 0 v₃
    simp only [List.replicate_zero, List.nil_append, add_zero] at h₄
    rw [Nat.gcd_zero_right]
    refine (h₁.trans (h₂.trans (h₃.trans h₄))).le ?_
    simp only [List.length_nil] at hN ⊢
    omega
  simp only [encodeNat_ne_nil hx, encodeNat_ne_nil hy, ↓reduceIte] at h₂
  obtain ⟨j, x', y', v₃, hx', hy', hodd, h₃⟩ :=
    common_run x y hx hy [] ⟨(encodeNat x).head?, (encodeNat y).head?, v₁.c⟩
  rw [List.append_nil] at h₃
  have hx'0 : 0 < x' := by
    rcases Nat.eq_zero_or_pos x' with h | h
    · rw [h, mul_zero] at hx'
      omega
    · exact h
  have hy'0 : 0 < y' := by
    rcases Nat.eq_zero_or_pos y' with h | h
    · rw [h, mul_zero] at hy'
      omega
    · exact h
  obtain ⟨i, x'', v₄, hx'', hx''o, h₄⟩ :=
    oddA_run x' hx'0 (encodeNat y') (List.replicate j true) v₃
  obtain ⟨k, y'', v₅, hy'', hy''o, hk, h₅⟩ :=
    stripB_run y' (encodeNat x'') (List.replicate j true) v₄
  have hx''0 : 0 < x'' := by omega
  have hlx := length_encodeNat_two_pow_mul j hx'0
  have hly := length_encodeNat_two_pow_mul j hy'0
  have hlx' := length_encodeNat_two_pow_mul i hx''0
  rw [← hx'] at hlx
  rw [← hy'] at hly
  rw [← hx''] at hlx'
  obtain ⟨v₆, h₆⟩ := loop_run N (List.replicate j true) N le_rfl x'' y'' v₅ hx''o
    hy''o (by omega)
  set g := Nat.gcd x'' y'' with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hx''0
  have hgl : (encodeNat g).length ≤ (encodeNat x'').length :=
    length_encodeNat_le (Nat.gcd_le_left y'' hx''0)
  obtain ⟨v₇, h₇⟩ := outA_run (encodeNat g) (List.replicate j true) v₆
  have h₈ := outT_run (encodeNat g) j v₇
  have hgcd : Nat.gcd x y = 2 ^ j * g := by
    have hc₁ : Nat.Coprime (2 ^ i) y' := by
      rcases hodd with h | h
      · have hi : i = 0 := by
          rcases Nat.eq_zero_or_pos i with hi | hi
          · exact hi
          · exfalso
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            rw [hx'', show 2 ^ (i' + 1) * x'' = 2 * (2 ^ i' * x'') by ring] at h
            omega
        simp [hi]
      · exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h))
    have hc₂ : Nat.Coprime (2 ^ k) x'' :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hx''o))
    rw [hx', hy', Nat.gcd_mul_left, hx'', hc₁.gcd_mul_left_cancel, hy'',
      hc₂.gcd_mul_left_cancel_right]
  rw [hgcd, encodeNat_two_pow_mul j hg0]
  have hA := h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  refine ((hA.le le_rfl).trans (h₆.trans ((h₇.le le_rfl).trans (h₈.le le_rfl)))).mono ?_
  have hNN : N * (7 * N + 10) = 7 * N * N + 10 * N := by ring
  omega

/-- The binary gcd machine as a bundled `FinTM2`. -/
private def gcdTM : FinTM2 where
  K := GcdStk
  k₀ := .inp
  k₁ := .out
  Γ := GcdΓ
  Λ := GcdLab
  main := .splitA
  σ := GcdSt
  initialState := s₀
  Γk₀Fin := (inferInstance : Fintype (Bool ⊕ Bool))
  m := gcdProg

private theorem initList_gcdTM (l : List (Bool ⊕ Bool)) :
    initList gcdTM l = ⟨some .splitA, s₀, stk l [] [] [] [] [] []⟩ := by
  simp only [initList]
  congr 1
  funext k
  cases k <;> rfl

private theorem haltList_gcdTM (l : List Bool) :
    haltList gcdTM l = ⟨none, s₀, stk [] l [] [] [] [] []⟩ := by
  simp only [haltList]
  congr 1
  funext k
  cases k <;> rfl

/-- The binary gcd machine computes `Nat.gcd` in at most `7 n ^ 2 + 18 n + 13` steps on inputs
of length `n`. -/
private noncomputable def gcdComputable :
    TM2ComputableInPolyTime (encodingProd encodingNatBool encodingNatBool).encode
      encodingNatBool.encode (fun x : ℕ × ℕ => Nat.gcd x.1 x.2) where
  tm := gcdTM
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 7 * Polynomial.X ^ 2 + Polynomial.C 18 * Polynomial.X + Polynomial.C 13
  outputsFun := fun p => by
    obtain ⟨x, y⟩ := p
    have h := gcd_run x y
    unfold RunLe at h
    refine { steps := h.choose, evals_in_steps := ?_, steps_le_m := ?_ }
    · change (flip bind (TM2.step gcdProg))^[_] (some (initList gcdTM _)) =
        Option.map (haltList gcdTM) (some _)
      erw [List.map_id, List.map_id, initList_gcdTM, Option.map_some, haltList_gcdTM]
      exact h.choose_spec.2
    · have h₁ := h.choose_spec.1
      change h.choose ≤ Polynomial.eval ((encodeNat x).map Sum.inl ++
        (encodeNat y).map Sum.inr).length (Polynomial.C 7 * Polynomial.X ^ 2 +
          Polynomial.C 18 * Polynomial.X + Polynomial.C 13)
      simp only [List.length_append, List.length_map, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith [h₁]

/-! ### The statement -/

-- The statement keeps the wanted binder names `hp` to `hqq`, though it never refers to them.
set_option linter.unusedVariables false in
/-- **Factoring RSA moduli that share a prime.** The gcd of two natural numbers is computable
in polynomial time in the length of their binary encodings. The input encoding tags the bits
of each component using Mathlib's product encoding; the output uses its binary natural-number
encoding. If two RSA moduli are `p * q₁` and `p * q₂`, where `p`, `q₁` and `q₂` are prime and
`q₁ ≠ q₂`, their gcd is `p`, and division by it recovers `q₁` and `q₂`. The existing RSA key
model requires distinct prime factors within each key. Consequently pairwise gcds factor keys
whose low-entropy generation repeats a prime with distinct remaining prime factors.

Source: N. Heninger, Z. Durumeric, E. Wustrow and J. A. Halderman,
"Mining Your Ps and Qs: Detection of Widespread Weak Keys in Network Devices",
Proceedings of the 21st USENIX Security Symposium, 2012, Sections 2.1 and 3.3. -/
public theorem gcd_n_eq_of_shared_prime_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd Computability.encodingNatBool
        Computability.encodingNatBool).encode
      Computability.encodingNatBool.encode
      (fun x : ℕ × ℕ => Nat.gcd x.1 x.2)) ∧
    ∀ (k₁ k₂ : Key) (p q₁ q₂ : ℕ),
      ∀ (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
        (hn₁ : k₁.n = p * q₁) (hn₂ : k₂.n = p * q₂) (hqq : q₁ ≠ q₂),
      Nat.gcd k₁.n k₂.n = p ∧
        k₁.n / Nat.gcd k₁.n k₂.n = q₁ ∧
        k₂.n / Nat.gcd k₁.n k₂.n = q₂ :=
  ⟨⟨gcdComputable⟩, fun _ _ _ _ _ hp hq₁ hq₂ hn₁ hn₂ hqq =>
    gcd_n_eq_of_shared_prime hp hq₁ hq₂ hn₁ hn₂ hqq⟩

end Cslib.Crypto.PublicKey.RSA.Key

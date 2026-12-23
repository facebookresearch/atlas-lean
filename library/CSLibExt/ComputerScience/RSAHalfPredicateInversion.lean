/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.HalfPredicate
public import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Program
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Polynomial-time RSA half-predicate inversion

`Cslib.Crypto.PublicKey.RSA.halfBit_oracle_inverts_rsa_polyTime` gives a polynomial-time
finite decoder and the reductions from perfect half-bit and parity oracles to RSA inversion.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.Assumptions

section Helpers

open Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat encodeNat_eq_cons encodeNat_zero)

-- Read the least significant answer first. Each round computes a rounded average.
private def average (N a : ℕ) (b : Bool) := (a + b.toNat * N + 1) / 2

private theorem fold_average (N a : ℕ) (bs : List Bool) :
    bs.reverse.foldl (average N) a =
      (halfDigits bs.length (fun k => bs.getD k false) * N + a + (2 ^ bs.length - 1)) /
        2 ^ bs.length := by
  induction bs using List.reverseRecOn generalizing a with
  | nil => simp [halfDigits]
  | append_singleton bs b ih =>
    have he : halfDigits bs.length (fun k => (bs ++ [b]).getD k false) =
        halfDigits bs.length (fun k => bs.getD k false) := by
      apply halfDigits_congr
      intro k hk
      simp [List.getD, List.getElem?_append_left hk]
    have hb : (bs ++ [b]).getD bs.length false = b := by simp [List.getD]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih, List.length_append, List.length_singleton, halfDigits_succ, he, hb]
    generalize halfDigits bs.length (fun k => bs.getD k false) = c
    rw [pow_succ, mul_comm (2 ^ bs.length) 2, ← Nat.div_div_eq_div_mul]
    congr 1
    have hp : 0 < 2 ^ bs.length := by positivity
    unfold average
    rw [add_mul, mul_assoc]
    omega

private theorem value_cons (x : Bool) (xs : List Bool) :
    bitsVal (x :: xs) = 2 * bitsVal xs + x.toNat := by cases x <;> rfl

private def digit (b c x y : Bool) : Bool :=
  decide ((y.toNat + b.toNat * x.toNat + c.toNat) % 2 = 1)

private def carry (b c x y : Bool) : Bool :=
  decide (2 ≤ y.toNat + b.toNat * x.toNat + c.toNat)

private theorem column (b c x y : Bool) :
    2 * (carry b c x y).toNat + (digit b c x y).toNat =
      y.toNat + b.toNat * x.toNat + c.toNat := by
  cases b <;> cases c <;> cases x <;> cases y <;> rfl

private inductive Tape | inp | answers | modulus | acc | left | right
  deriving DecidableEq

private instance : Fintype Tape where
  elems := ⟨↑[Tape.inp, .answers, .modulus, .acc, .left, .right], by decide⟩
  complete := fun k => by cases k <;> decide

private inductive Phase
  | readN | readBits | loop | flip (b : Bool) | add (b c skip : Bool) | finish
  deriving Fintype

private abbrev Reg := Option Bool × Option Bool
private abbrev Word := List Bool
private abbrev Config := TM2.Cfg (fun _ : Tape => Bool) Phase Reg
private abbrev Instr := TM2.Stmt (fun _ : Tape => Bool) Phase Reg

private def cfg (p : Phase) (i q n a u v : Word) : Config :=
  ⟨some p, (none, none), fun
    | .inp => i
    | .answers => q
    | .modulus => n
    | .acc => a
    | .left => u
    | .right => v⟩

private def jump (p : Phase) : Instr := .load (fun _ => (none, none)) (.goto fun _ => p)

-- Keep the operands most significant bit first between rounds. The scratch stacks
-- reverse them for the addition. An initial carry rounds up, and skipping the first
-- output bit divides by two.
private def program : Phase → Instr
  | .readN =>
    .pop .inp (fun _ x => (x, none)) <|
      .branch (fun s => s.1.getD false)
        (.pop .inp (fun _ x => (x, none)) <|
          .push .modulus (fun s => s.1.getD false) <| .push .acc (fun _ => false) (jump .readN))
        (jump .readBits)
  | .readBits =>
    .pop .inp (fun _ x => (x, none)) <|
      .branch (fun s => s.1.isSome)
        (.pop .inp (fun _ x => (x, none)) <| .pop .inp (fun s _ => s) <|
          .push .answers (fun s => s.1.getD false) (jump .readBits))
        (jump .loop)
  | .loop =>
    .pop .answers (fun _ x => (x, none)) <|
      .branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.getD false) (jump (.flip true)) (jump (.flip false)))
        (jump .finish)
  | .flip b =>
    .pop .modulus (fun _ x => (x, none)) <| .pop .acc (fun s y => (s.1, y)) <|
      .branch (fun s => s.1.isSome)
        (.push .left (fun s => s.1.getD false) <| .push .right (fun s => s.2.getD false)
          (jump (.flip b)))
        (jump (.add b true true))
  | .add b c skip =>
    let next : Instr := .branch (fun s => carry b c (s.1.getD false) (s.2.getD false))
      (jump (.add b true false)) (jump (.add b false false))
    .pop .left (fun _ x => (x, none)) <| .pop .right (fun s y => (s.1, y)) <|
      .branch (fun s => s.1.isSome)
        (.push .modulus (fun s => s.1.getD false) <|
          if skip then next else
            .push .acc (fun s => digit b c (s.1.getD false) (s.2.getD false)) next)
        (if skip then jump .loop else .push .acc (fun _ => c) (jump .loop))
  | .finish =>
    .pop .modulus (fun s _ => s) <| .pop .acc (fun _ x => (x, none)) <|
      .branch (fun s => s.1.isSome)
        (.peek .inp (fun s y => (s.1, y)) <|
          .branch (fun s => s.1.getD false || s.2.isSome)
            (.push .inp (fun s => s.1.getD false) (jump .finish)) (jump .finish))
        (.load (fun _ => (none, none)) .halt)

private theorem tick {p : Phase} {i q n a u v : Word} {d : Config}
    (hl : (TM2.stepAux (program p) (none, none) (cfg p i q n a u v).stk).l = d.l)
    (hs : (TM2.stepAux (program p) (none, none) (cfg p i q n a u v).stk).var = d.var)
    (ht : ∀ k, (TM2.stepAux (program p) (none, none) (cfg p i q n a u v).stk).stk k =
      d.stk k) : Run program 1 (cfg p i q n a u v) d := by
  apply Run.single
  change TM2.stepAux (program p) (none, none) (cfg p i q n a u v).stk = d
  have h := funext ht
  generalize TM2.stepAux (program p) (none, none) (cfg p i q n a u v).stk = e at *
  cases e
  cases d
  simp only at hl hs h
  rw [hl, hs, h]

private theorem read_modulus (n i u v : Word) :
    Run program (n.length + 1) (cfg .readN (delimit n ++ i) [] u v [] [])
      (cfg .readBits i [] (n.reverse ++ u) (List.replicate n.length false ++ v) [] []) := by
  induction n generalizing u v with
  | nil => exact tick rfl rfl (fun k => by cases k <;> rfl)
  | cons x xs ih =>
    have h : Run program 1 (cfg .readN (delimit (x :: xs) ++ i) [] u v [] [])
        (cfg .readN (delimit xs ++ i) [] (x :: u) (false :: v) [] []) :=
      tick rfl rfl (fun k => by cases k <;> rfl)
    simp only [List.reverse_cons, List.append_assoc, List.length_cons,
      List.replicate_succ', List.singleton_append]
    apply (h.trans (ih (x :: u) (false :: v))).of_eq
    omega

private theorem read_answers (bs q n a : Word) :
    Run program (bs.length + 1) (cfg .readBits (bitEncode bs) q n a [] [])
      (cfg .loop [] (bs.reverse ++ q) n a [] []) := by
  induction bs generalizing q with
  | nil => exact tick rfl rfl (fun k => by cases k <;> rfl)
  | cons b bs ih =>
    have h : Run program 1 (cfg .readBits (bitEncode (b :: bs)) q n a [] [])
        (cfg .readBits (bitEncode bs) (b :: q) n a [] []) :=
      tick rfl rfl (fun k => by cases k <;> rfl)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply (h.trans (ih _)).of_eq
    omega

private theorem flip_run (b : Bool) (q n a u v : Word) (ha : a.length = n.length) :
    Run program (n.length + 1) (cfg (.flip b) [] q n a u v)
      (cfg (.add b true true) [] q [] [] (n.reverse ++ u) (a.reverse ++ v)) := by
  induction n generalizing a u v with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero ha
    exact tick rfl rfl (fun k => by cases k <;> rfl)
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons y ys =>
      have h : Run program 1 (cfg (.flip b) [] q (x :: xs) (y :: ys) u v)
          (cfg (.flip b) [] q xs ys (x :: u) (y :: v)) :=
        tick rfl rfl (fun k => by cases k <;> rfl)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      apply (h.trans (ih ys _ _ (Nat.succ.inj ha))).of_eq
      omega

private theorem add_step (b c skip x y : Bool) (q n a u v : Word) :
    Run program 1 (cfg (.add b c skip) [] q n a (x :: u) (y :: v))
      (cfg (.add b (carry b c x y) false) [] q (x :: n)
        (if skip then a else digit b c x y :: a) u v) := by
  cases skip <;> cases b <;> cases c <;> cases x <;> cases y <;>
    exact tick rfl rfl (fun k => by cases k <;> rfl)

-- The full sum has one extra column. Only the first call skips its low bit.
private theorem add_run (b c skip : Bool) (q n a u v : Word) (hv : v.length = u.length) :
    ∃ z : Word, z.length = u.length + 1 ∧
      bitsVal z = bitsVal v + b.toNat * bitsVal u + c.toNat ∧
      Run program (u.length + 1) (cfg (.add b c skip) [] q n a u v)
        (cfg .loop [] q (u.reverse ++ n) ((if skip then z.tail else z).reverse ++ a) [] []) := by
  induction u generalizing c skip n a v with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hv
    refine ⟨[c], rfl, by simp [value_cons, show bitsVal [] = 0 from rfl], ?_⟩
    cases skip <;> exact tick rfl rfl (fun k => by cases k <;> rfl)
  | cons x xs ih =>
    cases v with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨z, hz, he, hr⟩ := ih (carry b c x y) false (x :: n)
        (if skip then a else digit b c x y :: a) ys (Nat.succ.inj hv)
      refine ⟨digit b c x y :: z, by simp [hz], ?_, ?_⟩
      · rw [value_cons, he, value_cons, value_cons, mul_add b.toNat, mul_left_comm b.toNat 2]
        have := column b c x y
        omega
      · have h := (add_step b c skip x y q n a xs ys).trans hr
        cases skip <;> simpa [Nat.add_comm] using h

private theorem round_run (b : Bool) (q n a : Word) (ha : a.length = n.length) :
    ∃ z : Word, z.length = n.length ∧ bitsVal z = average (bitsVal n) (bitsVal a) b ∧
      Run program (2 * n.length + 3) (cfg .loop [] (b :: q) n.reverse a.reverse [] [])
        (cfg .loop [] q n.reverse z.reverse [] []) := by
  have h : Run program 1 (cfg .loop [] (b :: q) n.reverse a.reverse [] [])
      (cfg (.flip b) [] q n.reverse a.reverse [] []) := by
    cases b <;> exact tick rfl rfl (fun k => by cases k <;> rfl)
  have hf := flip_run b q n.reverse a.reverse [] [] (by simp [ha])
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hf
  obtain ⟨z, hz, he, hr⟩ := add_run b true true q [] [] n a ha
  simp only [ite_true, List.append_nil] at hr
  refine ⟨z.tail, by simp [hz], ?_, ?_⟩
  · unfold average
    rw [← show bitsVal z = bitsVal a + b.toNat * bitsVal n + 1 from he]
    cases z with
    | nil => simp at hz
    | cons x xs => cases x <;> simp [value_cons]; omega
  · apply ((h.trans hf).trans hr).of_eq
    omega

-- Emit a canonical binary word by suppressing zeros until the first set bit.
private theorem finish_step (x y : Bool) (n a : Word) (m : ℕ) :
    Run program 1 (cfg .finish (encodeNat m) [] (x :: n) (y :: a) [] [])
      (cfg .finish (encodeNat (2 * m + y.toNat)) [] n a [] []) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases y <;> exact tick rfl rfl (fun k => by cases k <;> rfl)
  have e : encodeNat (2 * m + y.toNat) = y :: encodeNat m := by
    rw [encodeNat_eq_cons (by omega)]
    have ht : y.toNat ≤ 1 := by cases y <;> decide
    rw [show (2 * m + y.toNat) / 2 = m by omega]
    congr 1
    cases y <;> simp [show (2 * m + 1) % 2 = 1 by omega]
  rw [e, encodeNat_eq_cons hm.ne']
  cases y <;> exact tick rfl rfl (fun k => by cases k <;> rfl)

private theorem finish_run (n a r s : Word) (ha : a.length = n.length) :
    Run program n.length (cfg .finish [] [] (n.reverse ++ r) (a.reverse ++ s) [] [])
      (cfg .finish (encodeNat (bitsVal a)) [] r s [] []) := by
  induction n generalizing a r s with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero ha
    exact Run.zero _
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons y ys =>
      rw [value_cons, List.reverse_cons, List.reverse_cons, List.append_assoc,
        List.append_assoc, List.singleton_append, List.singleton_append]
      exact (ih ys (x :: r) (y :: s) (Nat.succ.inj ha)).trans (finish_step x y r s _)

private def machine : FinTM2 where
  K := Tape
  k₀ := .inp
  k₁ := .inp
  Γ := fun _ => Bool
  Λ := Phase
  main := .readN
  σ := Reg
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private theorem loop_run (q n a : Word) (ha : a.length = n.length) :
    Run program (q.length * (2 * n.length + 3) + (n.length + 2))
      (cfg .loop [] q n.reverse a.reverse [] [])
      (haltList machine (encodeNat (q.foldl (average (bitsVal n)) (bitsVal a)))) := by
  induction q generalizing a with
  | nil =>
    have h : Run program 1 (cfg .loop [] [] n.reverse a.reverse [] [])
        (cfg .finish [] [] n.reverse a.reverse [] []) :=
      tick rfl rfl (fun k => by cases k <;> rfl)
    have hf := finish_run n a [] [] ha
    simp only [List.append_nil] at hf
    have ht : Run program 1 (cfg .finish (encodeNat (bitsVal a)) [] [] [] [] [])
        (haltList machine (encodeNat (bitsVal a))) :=
      tick rfl rfl (fun k => by cases k <;> rfl)
    apply ((h.trans hf).trans ht).of_eq
    simp [Nat.add_comm, Nat.add_left_comm]
  | cons b q ih =>
    obtain ⟨z, hz, he, hr⟩ := round_run b q n a ha
    rw [List.foldl_cons, ← he]
    apply (hr.trans (ih z hz)).of_eq
    rw [List.length_cons]
    ring

private theorem value_zeros (m : ℕ) : bitsVal (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, value_cons, ih]

private theorem decode_run (N : ℕ) (bs : Word) :
    Run program (N.size + 1 + (bs.length + 1) + (bs.length * (2 * N.size + 3) + (N.size + 2)))
      (initList machine (bitEncode (N, bs)))
      (haltList machine (encodeNat (halfDecode N bs.length (fun k => bs.getD k false)))) := by
  have hi : initList machine (bitEncode (N, bs)) =
      cfg .readN (delimit (encodeNat N) ++ bitEncode bs) [] [] [] [] [] := by
    simp only [initList, cfg]
    congr 1
    funext k
    cases k <;> rfl
  have hn := read_modulus (encodeNat N) (bitEncode bs) [] []
  have hb := read_answers bs [] (encodeNat N).reverse (List.replicate N.size false)
  have hl := loop_run bs.reverse (encodeNat N) (List.replicate N.size false) (by simp)
  simp only [List.append_nil, List.reverse_replicate, List.length_reverse,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat, bitsVal_encodeNat, value_zeros,
    fold_average, add_zero] at hn hb hl
  rw [hi]
  exact (hn.trans hb).trans hl

private theorem input_length (N : ℕ) (bs : Word) :
    (bitEncode (N, bs)).length = 2 * N.size + 1 + 3 * bs.length := by
  have h : (bitEncode bs).length = 3 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change (true :: b :: false :: bitEncode bs).length = _
      simp only [List.length_cons, ih]
      omega
  change (delimit (encodeNat N) ++ bitEncode bs).length = _
  rw [List.length_append, length_delimit, MetaMathlibExt.BinaryNatEncoding.length_encodeNat, h]

private noncomputable def decoder :
    TM2ComputableInPolyTime bitEncode bitEncode (fun p : ℕ × List Bool =>
      halfDecode p.1 p.2.length (fun k => p.2.getD k false)) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := (Polynomial.X + Polynomial.C 2) ^ 2
  outputsFun := fun ⟨N, bs⟩ => by
    refine { steps := N.size + 1 + (bs.length + 1) + (bs.length * (2 * N.size + 3) +
      (N.size + 2)), evals_in_steps := ?_, steps_le_m := ?_ }
    · change (flip bind (TM2.step program))^[_] (some (initList machine _)) =
        Option.map (haltList machine) (some _)
      erw [List.map_id, List.map_id, Option.map_some]
      exact decode_run N bs
    · simp only [input_length, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      nlinarith

end Helpers

/-- **Polynomial-time recovery and RSA inversion from the half predicate.**
For odd `N ≤ 2 ^ m`, the bits `halfBit N x (2 ^ k)` for `k < m` determine every
`x < N`. The existing `halfDecode` recovers `x` in polynomial time from the finite
input `(N, bits)`, using the canonical binary natural-number and list encodings;
the input length is proportional to `N.size + bits.length`. Its value is
`(c * N + 2 ^ m - 1) / 2 ^ m`, where `c = halfDigits m (fun k => bits.getD k false)`.
Oddness is necessary: for positive even `N`, `N / 2` and zero have identical answers.

For an RSA key with odd modulus, a perfect half-predicate oracle on encrypted
canonical representatives yields inversion by querying `2 ^ (k * e) * y` for
`k < m`. Half and least-significant-bit oracles convert to each other with one
query. The corresponding adversaries win `rsaGame` with probability one when
all keys in the distribution's support have odd moduli. The polynomial-time
clause concerns finite-input decoding; oracle correctness is required on every
plaintext, with no noisy-predictor assumption.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, Exercise 12.21; W. Alexi, B. Chor, O. Goldreich and C.-P. Schnorr,
*RSA and Rabin Functions: Certain Parts Are as Hard as the Whole*, SIAM Journal
on Computing 17(2) (1988), 194–209, Theorem 1 and its Section 5 corollary. -/
public theorem halfBit_oracle_inverts_rsa_polyTime :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (fun input : ℕ × List Bool =>
        halfDecode input.1 input.2.length (fun k => input.2.getD k false)) ∧
    (∀ (N m x : ℕ) (bits : List Bool), Odd N → N ≤ 2 ^ m → x < N →
      bits.length = m → (∀ k < m, bits.getD k false = halfBit N x (2 ^ k)) →
      halfDecode N bits.length (fun k => bits.getD k false) = x ∧
        ∀ x' < N, (∀ k < m, halfBit N x' (2 ^ k) = halfBit N x (2 ^ k)) → x' = x) ∧
    (∀ N : ℕ, Even N → 0 < N →
      0 < N / 2 ∧ N / 2 < N ∧ ∀ r, halfBit N (N / 2) r = halfBit N 0 r) ∧
    (∀ (key : Key) (m : ℕ) (O : ZMod key.n → Bool), Odd key.n → key.n ≤ 2 ^ m →
      (∀ w : ZMod key.n, O (key.encrypt w) = decide (key.n < 2 * w.val)) →
      ∀ x : ZMod key.n,
        (∀ k, (2 : ZMod key.n) ^ (k * key.e) * key.encrypt x = key.encrypt (2 ^ k * x)) ∧
          halfInvert key.publicKey m O (key.encrypt x) = x) ∧
    (∀ (key : Key) (O : ZMod key.n → Bool), Odd key.n →
      ((∀ w : ZMod key.n, O (key.encrypt w) = decide (w.val % 2 = 1)) →
        ∀ w : ZMod key.n, O (2 ^ key.e * key.encrypt w) = decide (key.n < 2 * w.val)) ∧
      ((∀ w : ZMod key.n, O (key.encrypt w) = decide (key.n < 2 * w.val)) →
        ∀ w : ZMod key.n, O (2⁻¹ ^ key.e * key.encrypt w) = decide (w.val % 2 = 1))) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S] (gen : PMF Key)
      (O : (pk : PubKey) → ZMod pk.n → Bool), (∀ key ∈ gen.support, Odd key.n) →
      ((∀ key ∈ gen.support, ∀ w : ZMod key.n,
          O key.publicKey (key.encrypt w) = decide (key.n < 2 * w.val)) →
        winProb (rsaGame gen (halfAdversary (S := S) O)) = 1) ∧
      ((∀ key ∈ gen.support, ∀ w : ZMod key.n,
          O key.publicKey (key.encrypt w) = decide (w.val % 2 = 1)) →
        winProb (rsaGame gen (lsbAdversary (S := S) O)) = 1))
    := by
  obtain ⟨recover, even, invert, convert, games⟩ := halfBit_oracle_inverts_rsa
  refine ⟨⟨decoder⟩, ?_, fun _ => even, fun key _ => invert key, convert, fun _ _ _ => games⟩
  intro N m x bits hN hm hx hlen hbits
  obtain ⟨hd, hu⟩ := recover hN hm hx
  refine ⟨?_, hu⟩
  rw [hlen, halfDecode, halfDigits_congr hbits]
  exact hd

end Cslib.Crypto.PublicKey.RSA

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.GoldwasserMicali
public import CSLibExt.Crypto.PublicKey.RSA
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Crypto.Framework.LazySampling
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.NumberTheory.ModularSquareRootCounts

/-!
# Composite Jacobi symbol, pseudosquares and Blum integers

For a positive integer `N`, this module defines the units modulo `N` with Jacobi symbol `+1`
(`jacobiPositive`), the square units (`quadraticResidues`) and the pseudosquares, the units of the
first set outside the second (`pseudosquares`). For RSA keys, with distinct primes `p`, `q` and
modulus `N = p q`, it defines Blum keys (`IsBlum`); the residuosity experiment that discloses only
`N`, the challenge, a unary security parameter and fair random bits, run through
`GoldwasserMicali.qrExp` with a hidden unit `y` (`modulusExp`) or by uniform sampling
(`uniformModulusExp`); and the quadratic residuosity assumption for a family of key distributions
(`QuadraticResiduosityAssumption`).

## Main results

* `compositeJacobi`: one deterministic polynomial-time `TM2` machine computes the Jacobi symbol
  `J(x | N)` from the binary encodings of `N` and `x`; under the quadratic residuosity assumption,
  polynomial-time distinguishers have negligible advantage between the two worlds of
  `uniformModulusExp`; and for an RSA key with odd primes, `IsBlum` means `p ≡ q ≡ 3 (mod 4)`,
  the Jacobi symbol of a unit is the product of its Legendre symbols at `p` and `q`, and for a
  pseudosquare `y` the two worlds of `GoldwasserMicali.qrExp` are a uniform square and a uniform
  pseudosquare.
* `compositeJacobi_key`: the last three facts for every RSA key, its primes odd or not. At the
  prime `2` the Legendre symbol is Mathlib's, the quadratic character of `ZMod 2` (`1` at odd
  numbers, `0` at even ones), not the Kronecker symbol.
* `bijOn_sq_quadraticResidues`: modulo a Blum integer `N`, each square unit has exactly four
  square roots, exactly one of them a square unit, so squaring permutes the square units; `-1` is
  a pseudosquare; and there are `φ(N) / 4` square units and `φ(N) / 4` pseudosquares.

## Proof outline

* The machine runs the binary algorithm for the Jacobi symbol on one bit string: two sign bits,
  then the bits of two numbers `a` and `m`, at first `x` and `N`, interleaved and zero-padded,
  least significant first. Each step is two finite-state scans (`StreamScan.scan`). The first
  reads the whole string and decides the step; the second halves `a` or `m`, replaces `a` by
  `a - m` or `(a, m)` by `(m - a, a)`, and updates the sign. The sign times `J(a | m)` never changes
  (`jacobiSym.even_odd`, `jacobiSym.quadratic_reciprocity_if`, `jacobiSym.mod_left'`). The step is
  iterated a linear number of times (`IsPolyTime.iterate`): the potential
  `2 (size a + size m) + a % 2 + 1` drops at every step that changes the state.
* A unit modulo `p q` is a square exactly when its quadratic characters modulo `p` and modulo `q`
  are both `1` (`GoldwasserMicali.isSquare_iff_euler` with Euler's criterion). So the
  pseudosquares are the units whose two characters are `-1`, and for a pseudosquare `y` they are
  `y` times the squares. In a finite commutative group, `x ↦ c x²` sends the uniform distribution
  to the uniform distribution on its image, since all its fibres have the size of the kernel of
  squaring.
* On the keys that a family satisfying the assumption samples, the two worlds of `modulusExp` are
  those of `uniformModulusExp`, so the assumption's bound carries over.
* Modulo a Blum integer, four units square to `1` (`ZMod.card_sq_eq_one_all`: each odd prime
  factor contributes a factor of two), and every fibre of squaring over a square has that size.
  Since `-1` is not a square modulo `p` or `q`, the Chinese remainder theorem shows that the only
  square among them is `1`, so squaring is injective on the finite set of square units and hence
  a permutation of it.
  Counting fibres shows that `φ(N)` is four times the number of square units, and the
  pseudosquares are `-1` times the squares.

## References

* [S. Goldwasser and S. Micali, *Probabilistic Encryption*][goldwasser1984probabilistic]
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][katz2020modern]
* [K. Ireland and M. Rosen,
  *A Classical Introduction to Modern Number Theory*][ireland1990classical]
* [L. Blum, M. Blum and M. Shub,
  *A Simple Unpredictable Pseudo-Random Number Generator*][blum1986simple]
* [S. Goldwasser and M. Bellare, *Lecture Notes on Cryptography*][goldwasser2008lecture]
* [O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*][goldreich2001foundations]
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.CompositeJacobi

open Cslib.Crypto.Framework
open Cslib.Crypto.PublicKey
open Cslib.Probability.PMF (uniformOfFinset uniformOfFintype)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan)

local instance (key : RSA.Key) : NeZero key.n := ⟨Nat.ne_of_gt key.n_pos⟩

/-- Units modulo `N` with Jacobi symbol `+1`. -/
noncomputable def jacobiPositive (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ := by
  classical
  exact Finset.univ.filter fun x => jacobiSym ((x : ZMod N).val : ℤ) N = 1

/-- Quadratic residues among the units modulo `N`. -/
noncomputable def quadraticResidues (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ := by
  classical
  exact Finset.univ.filter IsSquare

/-- Pseudosquares are Jacobi-positive units that are not squares. -/
noncomputable def pseudosquares (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ := by
  classical
  exact jacobiPositive N \ quadraticResidues N

/-- An RSA modulus is a Blum integer when both prime factors are `3` modulo `4`. -/
def IsBlum (key : RSA.Key) : Prop := key.p % 4 = 3 ∧ key.q % 4 = 3

/-- The residuosity experiment with only the modulus and challenge disclosed, together with
unary security parameter and uniformly sampled random bits. -/
noncomputable def modulusExp (gen : PMF RSA.Key) (y : (key : RSA.Key) → (ZMod key.n)ˣ)
    (n m : ℕ) (D : List Bool × ℕ × ℕ × List Bool → Bool) (b : Bool) : PMF Bool :=
  gen.bind fun key =>
    GoldwasserMicali.qrExp (PMF.pure (y key, key.p, key.q))
      (uniformOfFintype (Fin m → Bool))
      (fun _ z r => D (List.replicate n true, key.n, (z : ZMod key.n).val, List.ofFn r)) b

/-- Sample a uniform residue or pseudosquare, disclosing the modulus, challenge, unary
security parameter and independent fair random bits. The empty-set branch is unreachable
for keys supported by a family satisfying `QuadraticResiduosityAssumption`. -/
noncomputable def uniformModulusExp (gen : PMF RSA.Key) (n m : ℕ)
    (D : List Bool × ℕ × ℕ × List Bool → Bool) (b : Bool) : PMF Bool := by
  classical
  exact gen.bind fun key =>
    let s := if b then pseudosquares key.n else quadraticResidues key.n
    if hs : s.Nonempty then
      (uniformOfFintype (Fin m → Bool)).bind fun r =>
        (uniformOfFinset s hs).map fun z =>
          D (List.replicate n true, key.n, (z : ZMod key.n).val, List.ofFn r)
    else PMF.pure false

/-- The quadratic residuosity assumption for a family of modulus distributions. Valid sampled
keys have distinct odd prime factors and a pseudosquare `y`. Modulus bit lengths grow at least
as the security parameter and are polynomially bounded in it. Every uniform polynomial-time
bitstring distinguisher, using any polynomial number of independent fair random bits, has
negligible advantage. Only the modulus, challenge and unary parameter are public; `y` and the
factorization are hidden.

This defines a computational assumption; it does not assert its truth. The family and its
validity and size conditions make explicit the asymptotic convention in Katz and Lindell,
*Introduction to Modern Cryptography*, 3rd edition, 2020. -/
def QuadraticResiduosityAssumption (gen : ℕ → PMF RSA.Key)
    (y : (key : RSA.Key) → (ZMod key.n)ˣ) : Prop :=
  (∀ n key, key ∈ (gen n).support →
    Odd key.p ∧ Odd key.q ∧ y key ∈ pseudosquares key.n) ∧
  (∃ sizeBound : Polynomial ℕ, ∀ n key, key ∈ (gen n).support →
    n ≤ key.n.size ∧ key.n.size ≤ sizeBound.eval n) ∧
  ∀ (D : List Bool × ℕ × ℕ × List Bool → Bool), IsPolyTime D →
    ∀ coins : Polynomial ℕ, ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      advantage (modulusExp (gen n) y n (coins.eval n) D true)
        (modulusExp (gen n) y n (coins.eval n) D false) ≤ 1 / (n : ℝ) ^ c

/-! ### Bit strings for the Jacobi machine -/

/-- Value of a bit list read least significant bit first. -/
private def bv : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bv l

/-- The low `L` bits of `a` and of `m`, interleaved, least significant pair first. -/
private def pe : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | L + 1, a, m => decide (a % 2 = 1) :: decide (m % 2 = 1) :: pe L (a / 2) (m / 2)

private theorem pe_succ (L a m : ℕ) :
    pe (L + 1) a m = decide (a % 2 = 1) :: decide (m % 2 = 1) :: pe L (a / 2) (m / 2) := rfl

private theorem length_pe (L a m : ℕ) : (pe L a m).length = 2 * L := by
  induction L generalizing a m with
  | zero => rfl
  | succ L ih => simp [pe_succ, ih]; ring

/-- A scan step reading pairs of bits: the first bit of a pair is buffered. -/
private def pairStep {P : Type} (ps : P → Bool → Bool → P × List Bool) :
    Option Bool × P → Bool → (Option Bool × P) × List Bool
  | (none, p), x => ((some x, p), [])
  | (some x, p), y => ((none, (ps p x y).1), (ps p x y).2)

private theorem scan_pair {P : Type} (ps : P → Bool → Bool → P × List Bool)
    (fin : Option Bool × P → List Bool) (p : P) (x y : Bool) (l : List Bool) :
    scan (pairStep ps) fin (none, p) (x :: y :: l) =
      (ps p x y).2 ++ scan (pairStep ps) fin (none, (ps p x y).1) l := rfl

private theorem scan_nil {Q : Type} (step : Q → Bool → Q × List Bool) (fin : Q → List Bool)
    (q : Q) : scan step fin q [] = fin q := rfl

/-! ### Applying one step to the interleaved pairs -/

/-- State of the pass applying a step: the position (`0`, `1` the mode pairs, `2` the new sign,
`3` the old sign, `4` the lowest number pair, `5` the others), the mode bits and a carried bit
(a borrow, or the bit delayed by a halving). -/
private structure BS where
  idx : Fin 6
  u1 : Bool
  u2 : Bool
  w1 : Bool
  w2 : Bool
  c : Bool

private instance instFiniteBS : Finite BS :=
  Finite.of_injective (fun p : BS => (p.idx, p.u1, p.u2, p.w1, p.w2, p.c))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

/-- Borrow out of the one-bit subtraction `x - y - c`. -/
private def borrow (x y c : Bool) : Bool := (!x && (y || c)) || (y && c)

/-- One number pair `(x, y)` under the mode: halve `m` (`u1 u2`), halve `a` (`u1`, not `u2`),
subtract `a` from `m` and swap (`w1 w2`), subtract `m` from `a` (`w1`), or copy. -/
private def bNum (p : BS) (x y : Bool) : BS × List Bool :=
  if p.u1 then
    if p.u2 then ({ p with idx := 5, c := x }, if p.idx = 4 then [] else [p.c, y])
    else ({ p with idx := 5, c := y }, if p.idx = 4 then [] else [x, p.c])
  else if p.w1 then
    if p.w2 then ({ p with idx := 5, c := borrow y x p.c }, [y ^^ x ^^ p.c, x])
    else ({ p with idx := 5, c := borrow x y p.c }, [x ^^ y ^^ p.c, y])
  else ({ p with idx := 5 }, [x, y])

/-- One pair of the pass applying a step: read the mode, copy the new sign, drop the old one,
then transform the number pairs. -/
private def bPair (p : BS) (x y : Bool) : BS × List Bool :=
  if p.idx = 0 then ({ p with idx := 1, u1 := x, u2 := y }, [])
  else if p.idx = 1 then ({ p with idx := 2, w1 := x, w2 := y }, [])
  else if p.idx = 2 then ({ p with idx := 3 }, [x, y])
  else if p.idx = 3 then ({ p with idx := 4 }, [])
  else bNum p x y

/-- The end of the pass: a halving flushes its delayed bit as the top pair. -/
private def bFin : Option Bool × BS → List Bool
  | (none, p) => if p.idx = 5 ∧ p.u1 then (if p.u2 then [p.c, false] else [false, p.c]) else []
  | (some _, _) => []

private theorem bPair_num (p : BS) (h : p.idx = 4 ∨ p.idx = 5) (x y : Bool) :
    bPair p x y = bNum p x y := by
  rcases h with h | h <;> simp [bPair, h]

private theorem pass_copy (L : ℕ) : ∀ (a m : ℕ) (i : Fin 6) (u2 w2 c : Bool), (i = 4 ∨ i = 5) →
    scan (pairStep bPair) bFin (none, ⟨i, false, u2, false, w2, c⟩) (pe L a m) = pe L a m := by
  induction L with
  | zero => intro a m i u2 w2 c _; simp [pe, scan_nil, bFin]
  | succ L ih =>
    intro a m i u2 w2 c hi
    rw [pe_succ, scan_pair, bPair_num _ hi]
    simp only [bNum, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ _ 5 u2 w2 c (Or.inr rfl)]
    rfl

private theorem pass_halveA (L : ℕ) : ∀ (a m : ℕ) (w1 w2 c : Bool), a < 2 ^ L →
    scan (pairStep bPair) bFin (none, ⟨5, true, false, w1, w2, c⟩) (pe L a m) =
      pe (L + 1) a (2 * m + if c then 1 else 0) := by
  induction L with
  | zero =>
    intro a m w1 w2 c ha
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    cases c <;> simp [pe, scan_nil, bFin]
  | succ L ih =>
    intro a m w1 w2 c ha
    rw [pe_succ, scan_pair, bPair_num _ (Or.inr rfl)]
    simp only [bNum, ↓reduceIte, Bool.false_eq_true, show ((5 : Fin 6) = 4) = False by decide]
    rw [ih (a / 2) (m / 2) w1 w2 _ (by rw [pow_succ] at ha; omega), pe_succ (L + 1)]
    have e1 : 2 * (m / 2) + (if decide (m % 2 = 1) = true then 1 else 0) = m := by
      by_cases h : m % 2 = 1 <;> simp [h] <;> omega
    have e2 : (2 * m + if c = true then 1 else 0) / 2 = m := by
      cases c
      · simp
      · simp only [↓reduceIte]
        omega
    have e3 : decide ((2 * m + if c = true then 1 else 0) % 2 = 1) = c := by
      cases c <;> simp
    simp only [List.cons_append, List.nil_append, e1, e2, e3]

private theorem pass_halveM (L : ℕ) : ∀ (a m : ℕ) (w1 w2 c : Bool), m < 2 ^ L →
    scan (pairStep bPair) bFin (none, ⟨5, true, true, w1, w2, c⟩) (pe L a m) =
      pe (L + 1) (2 * a + if c then 1 else 0) m := by
  induction L with
  | zero =>
    intro a m w1 w2 c hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    cases c <;> simp [pe, scan_nil, bFin]
  | succ L ih =>
    intro a m w1 w2 c hm
    rw [pe_succ, scan_pair, bPair_num _ (Or.inr rfl)]
    simp only [bNum, ↓reduceIte, show ((5 : Fin 6) = 4) = False by decide]
    rw [ih (a / 2) (m / 2) w1 w2 _ (by rw [pow_succ] at hm; omega), pe_succ (L + 1)]
    have e1 : 2 * (a / 2) + (if decide (a % 2 = 1) = true then 1 else 0) = a := by
      by_cases h : a % 2 = 1 <;> simp [h] <;> omega
    have e2 : (2 * a + if c = true then 1 else 0) / 2 = a := by
      cases c
      · simp
      · simp only [↓reduceIte]
        omega
    have e3 : decide ((2 * a + if c = true then 1 else 0) % 2 = 1) = c := by
      cases c <;> simp
    simp only [List.cons_append, List.nil_append, e1, e2, e3]

/-- One bit of the subtraction `a - m - c`. -/
private theorem sub_bit (a m : ℕ) (c : Bool) (h : m + (if c then 1 else 0) ≤ a) :
    decide ((a - m - if c then 1 else 0) % 2 = 1) =
        (decide (a % 2 = 1) ^^ decide (m % 2 = 1) ^^ c) ∧
      (a - m - if c then 1 else 0) / 2 =
        a / 2 - m / 2 - (if borrow (decide (a % 2 = 1)) (decide (m % 2 = 1)) c then 1 else 0) ∧
      m / 2 + (if borrow (decide (a % 2 = 1)) (decide (m % 2 = 1)) c then 1 else 0) ≤ a / 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> cases c <;>
    simp [ha, hm, borrow] at h ⊢ <;> omega

private theorem pass_subA (L : ℕ) : ∀ (a m : ℕ) (i : Fin 6) (u2 c : Bool), (i = 4 ∨ i = 5) →
    m + (if c then 1 else 0) ≤ a →
    scan (pairStep bPair) bFin (none, ⟨i, false, u2, true, false, c⟩) (pe L a m) =
      pe L (a - m - if c then 1 else 0) m := by
  induction L with
  | zero => intro a m i u2 c _ _; simp [pe, scan_nil, bFin]
  | succ L ih =>
    intro a m i u2 c hi h
    obtain ⟨e1, e2, e3⟩ := sub_bit a m c h
    rw [pe_succ, scan_pair, bPair_num _ hi]
    simp only [bNum, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ _ 5 u2 _ (Or.inr rfl) e3, pe_succ, e1, e2]
    rfl

private theorem pass_subSwap (L : ℕ) : ∀ (a m : ℕ) (i : Fin 6) (u2 c : Bool), (i = 4 ∨ i = 5) →
    a + (if c then 1 else 0) ≤ m →
    scan (pairStep bPair) bFin (none, ⟨i, false, u2, true, true, c⟩) (pe L a m) =
      pe L (m - a - if c then 1 else 0) a := by
  induction L with
  | zero => intro a m i u2 c _ _; simp [pe, scan_nil, bFin]
  | succ L ih =>
    intro a m i u2 c hi h
    obtain ⟨e1, e2, e3⟩ := sub_bit m a c h
    rw [pe_succ, scan_pair, bPair_num _ hi]
    simp only [bNum, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ _ 5 u2 _ (Or.inr rfl) e3, pe_succ, e1, e2]
    rfl

/-- The abstract effect of a mode on the pair of numbers. -/
private def op (u1 u2 w1 w2 : Bool) (a m : ℕ) : ℕ × ℕ :=
  if u1 then (if u2 then (a, m / 2) else (a / 2, m))
  else if w1 then (if w2 then (m - a, a) else (a - m, m))
  else (a, m)

private theorem pass_num (L a m : ℕ) (u1 u2 w1 w2 : Bool) (ha : a < 2 ^ (L + 1))
    (hm : m < 2 ^ (L + 1)) (hs : u1 = false → w1 = true → if w2 then a ≤ m else m ≤ a) :
    scan (pairStep bPair) bFin (none, ⟨4, u1, u2, w1, w2, false⟩) (pe (L + 1) a m) =
      pe (L + 1) (op u1 u2 w1 w2 a m).1 (op u1 u2 w1 w2 a m).2 := by
  cases u1
  · cases w1
    · simpa [op] using pass_copy (L + 1) a m 4 u2 w2 false (Or.inl rfl)
    · cases w2
      · simpa [op] using pass_subA (L + 1) a m 4 u2 false (Or.inl rfl) (by simpa using hs rfl rfl)
      · simpa [op] using
          pass_subSwap (L + 1) a m 4 u2 false (Or.inl rfl) (by simpa using hs rfl rfl)
  · rw [pe_succ, scan_pair, bPair_num _ (Or.inl rfl)]
    cases u2
    · simp only [bNum, ↓reduceIte, Bool.false_eq_true, List.nil_append, op]
      rw [pass_halveA L (a / 2) (m / 2) w1 w2 _ (by rw [pow_succ] at ha; omega)]
      congr 1
      by_cases h : m % 2 = 1 <;> simp [h] <;> omega
    · simp only [bNum, ↓reduceIte, List.nil_append, op]
      rw [pass_halveM L (a / 2) (m / 2) w1 w2 _ (by rw [pow_succ] at hm; omega)]
      congr 1
      by_cases h : a % 2 = 1 <;> simp [h] <;> omega

/-- The pass reads the mode and the new sign, then applies the mode to the number pairs. -/
private theorem pass_run (L a m : ℕ) (u1 u2 w1 w2 z' n' z n : Bool) (ha : a < 2 ^ (L + 1))
    (hm : m < 2 ^ (L + 1)) (hs : u1 = false → w1 = true → if w2 then a ≤ m else m ≤ a) :
    scan (pairStep bPair) bFin (none, ⟨0, false, false, false, false, false⟩)
        (u1 :: u2 :: w1 :: w2 :: z' :: n' :: z :: n :: pe (L + 1) a m) =
      z' :: n' :: pe (L + 1) (op u1 u2 w1 w2 a m).1 (op u1 u2 w1 w2 a m).2 := by
  rw [scan_pair, scan_pair, scan_pair, scan_pair]
  simp only [bPair, ↓reduceIte, Fin.isValue, show ((1 : Fin 6) = 0) = False by decide,
    show ((2 : Fin 6) = 0) = False by decide, show ((2 : Fin 6) = 1) = False by decide,
    show ((3 : Fin 6) = 0) = False by decide, show ((3 : Fin 6) = 1) = False by decide,
    show ((3 : Fin 6) = 2) = False by decide, List.nil_append, List.cons_append]
  rw [pass_num L a m u1 u2 w1 w2 ha hm hs]

/-! ### Deciding the next step -/

/-- State of the decision pass: the position (`0` the sign, `1`, `2`, `3` the three lowest
number pairs, `4` the others), the sign bits, the low bits `a₀ a₁` and `m₀ m₁ m₂`, and whether
`a = 0`, whether `m < 2` and whether `m ≤ a` on the pairs read so far. -/
private structure DS where
  idx : Fin 5
  z : Bool
  n : Bool
  a0 : Bool
  a1 : Bool
  m0 : Bool
  m1 : Bool
  m2 : Bool
  aZ : Bool
  mH : Bool
  ge : Bool

private instance instFiniteDS : Finite DS :=
  Finite.of_injective
    (fun p : DS => (p.idx, p.z, p.n, p.a0, p.a1, p.m0, p.m1, p.m2, p.aZ, p.mH, p.ge))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

/-- The comparison `m ≤ a` after reading one more pair `(x, y)` above the pairs read so far. -/
private def geU (g x y : Bool) : Bool := if x = y then g else x

/-- One pair of the decision pass: record the sign, the low bits and the three flags. -/
private def dPair (p : DS) (x y : Bool) : DS × List Bool :=
  if p.idx = 0 then ({ p with idx := 1, z := x, n := y }, [])
  else if p.idx = 1 then
    ({ p with idx := 2, a0 := x, m0 := y, aZ := p.aZ && !x, ge := geU p.ge x y }, [])
  else if p.idx = 2 then
    ({ p with
        idx := 3, a1 := x, m1 := y, aZ := p.aZ && !x, mH := p.mH && !y
        ge := geU p.ge x y }, [])
  else if p.idx = 3 then
    ({ p with
        idx := 4, m2 := y, aZ := p.aZ && !x, mH := p.mH && !y
        ge := geU p.ge x y }, [])
  else ({ p with aZ := p.aZ && !x, mH := p.mH && !y, ge := geU p.ge x y }, [])

/-- The six decision bits: two mode pairs and the new sign. -/
private def dOut (p : DS) : List Bool :=
  if p.z || p.mH then [false, false, false, false, p.z, p.n]
  else if !p.m0 then
    if !p.a0 then [false, false, false, false, true, p.n]
    else [true, true, false, false, p.z, p.n]
  else if p.aZ then [false, false, false, false, true, p.n]
  else if !p.a0 then [true, false, false, false, p.z, p.n ^^ (p.m1 ^^ p.m2)]
  else if p.ge then [false, false, true, false, p.z, p.n]
  else [false, false, true, true, p.z, p.n ^^ (p.a1 && p.m1)]

/-- The decision pass writes its six bits at the end. -/
private def dFin : Option Bool × DS → List Bool
  | (_, p) => dOut p

private theorem zero_bits (a : ℕ) (b : Bool) :
    (b && !decide (a % 2 = 1) && decide (a / 2 = 0)) = (b && decide (a = 0)) := by
  cases b
  · rfl
  · rw [Bool.eq_iff_iff]; simp; omega

private theorem ge_bits (a m : ℕ) (g : Bool) :
    (if a / 2 = m / 2 then geU g (decide (a % 2 = 1)) (decide (m % 2 = 1))
      else decide (m / 2 < a / 2)) =
      (if a = m then g else decide (m < a)) := by
  by_cases h : a / 2 = m / 2
  · rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have : a = m := by omega
      simp [this, geU]
    · have : a ≠ m := by omega
      simp only [h, this, ha, hm, geU, ↓reduceIte]
      rw [Bool.eq_iff_iff]; simp; omega
    · have : a ≠ m := by omega
      simp only [h, this, ha, hm, geU, ↓reduceIte]
      rw [Bool.eq_iff_iff]; simp; omega
    · have : a = m := by omega
      simp [this, geU]
  · have : a ≠ m := by omega
    simp only [h, this, ↓reduceIte, decide_eq_decide]
    omega

private theorem dec_high (L : ℕ) : ∀ (a m : ℕ) (z n a0 a1 m0 m1 m2 aZ mH ge : Bool),
    a < 2 ^ L → m < 2 ^ L →
    scan (pairStep dPair) dFin (none, ⟨4, z, n, a0, a1, m0, m1, m2, aZ, mH, ge⟩) (pe L a m) =
      dOut ⟨4, z, n, a0, a1, m0, m1, m2, aZ && decide (a = 0), mH && decide (m = 0),
        if a = m then ge else decide (m < a)⟩ := by
  induction L with
  | zero =>
    intro a m z n a0 a1 m0 m1 m2 aZ mH ge ha hm
    have ha0 : a = 0 := by simpa using ha
    have hm0 : m = 0 := by simpa using hm
    subst ha0 hm0
    simp [pe, scan_nil, dFin]
  | succ L ih =>
    intro a m z n a0 a1 m0 m1 m2 aZ mH ge ha hm
    rw [pe_succ, scan_pair]
    simp only [dPair, show ((4 : Fin 5) = 0) = False by decide,
      show ((4 : Fin 5) = 1) = False by decide, show ((4 : Fin 5) = 2) = False by decide,
      show ((4 : Fin 5) = 3) = False by decide, ↓reduceIte, List.nil_append]
    rw [ih (a / 2) (m / 2) _ _ _ _ _ _ _ _ _ _ (by rw [pow_succ] at ha; omega)
      (by rw [pow_succ] at hm; omega), zero_bits, zero_bits, ge_bits]

/-- The decision pass starts with all three flags set. -/
private def dInit : DS := ⟨0, false, false, false, false, false, false, false, true, true, true⟩

/-- The decision flags of the state with sign bits `z`, `n` and numbers `a`, `m`. -/
private def dSem (z n : Bool) (a m : ℕ) : DS :=
  ⟨4, z, n, decide (a % 2 = 1), decide (a / 2 % 2 = 1), decide (m % 2 = 1),
    decide (m / 2 % 2 = 1), decide (m / 2 / 2 % 2 = 1), decide (a = 0), decide (m / 2 = 0),
    decide (m ≤ a)⟩

private theorem dec_run (L a m : ℕ) (z n : Bool) (ha : a < 2 ^ (L + 3)) (hm : m < 2 ^ (L + 3)) :
    scan (pairStep dPair) dFin (none, dInit) (z :: n :: pe (L + 3) a m) = dOut (dSem z n a m) := by
  rw [show L + 3 = L + 2 + 1 from rfl, pe_succ, show L + 2 = L + 1 + 1 from rfl, pe_succ,
    pe_succ, scan_pair, scan_pair, scan_pair, scan_pair]
  simp only [dPair, dInit, ↓reduceIte, Fin.isValue, show ((1 : Fin 5) = 0) = False by decide,
    show ((2 : Fin 5) = 0) = False by decide, show ((2 : Fin 5) = 1) = False by decide,
    show ((3 : Fin 5) = 0) = False by decide, show ((3 : Fin 5) = 1) = False by decide,
    show ((3 : Fin 5) = 2) = False by decide, List.nil_append]
  have h8 : ∀ x : ℕ, x < 2 ^ (L + 3) → x / 2 / 2 / 2 < 2 ^ L := by
    intro x hx
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    rw [pow_add] at hx
    exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hx)
  rw [dec_high L _ _ _ _ _ _ _ _ _ _ _ _ (h8 a ha) (h8 m hm), zero_bits, zero_bits, zero_bits,
    zero_bits, zero_bits, ge_bits, ge_bits, ge_bits]
  simp only [dSem, Bool.true_and]
  congr 2
  by_cases h : a = m
  · simp [h]
  · simp only [h, ↓reduceIte, decide_eq_decide]
    omega

/-! ### One step of the binary algorithm -/

/-- The abstract step on the sign bits `z` (the answer is `0`), `n` (the answer is negated) and
the numbers `a`, `m`, where the answer is the sign times the Jacobi symbol `J(a | m)`. -/
private def jstep : Bool × Bool × ℕ × ℕ → Bool × Bool × ℕ × ℕ
  | (z, n, a, m) =>
    if z = true ∨ m / 2 = 0 then (z, n, a, m)
    else if m % 2 = 0 then
      if a % 2 = 0 then (true, n, a, m) else (z, n, a, m / 2)
    else if a = 0 then (true, n, a, m)
    else if a % 2 = 0 then
      (z, n ^^ (decide (m / 2 % 2 = 1) ^^ decide (m / 2 / 2 % 2 = 1)), a / 2, m)
    else if m ≤ a then (z, n, a - m, m)
    else (z, n ^^ (decide (a / 2 % 2 = 1) && decide (m / 2 % 2 = 1)), m - a, a)

private theorem dOut_spec (z n : Bool) (a m : ℕ) : ∃ u1 u2 w1 w2 : Bool,
    dOut (dSem z n a m) = [u1, u2, w1, w2, (jstep (z, n, a, m)).1, (jstep (z, n, a, m)).2.1] ∧
    op u1 u2 w1 w2 a m = ((jstep (z, n, a, m)).2.2.1, (jstep (z, n, a, m)).2.2.2) ∧
    (u1 = false → w1 = true → if w2 then a ≤ m else m ≤ a) := by
  by_cases h1 : z = true ∨ m ≤ 1
  · refine ⟨false, false, false, false, ?_, ?_, by simp⟩
    · simp [dOut, dSem, jstep, h1]
    · simp [op, jstep, h1]
  have h1' : z = false ∧ 1 < m := by simp at h1; omega
  have hz : z = false := h1'.1
  have hm1 : ¬ m ≤ 1 := by omega
  by_cases h2 : m % 2 = 0
  · by_cases h3 : a % 2 = 0
    · refine ⟨false, false, false, false, ?_, ?_, by simp⟩
      · simp [dOut, dSem, jstep, hz, hm1, h2, h3]
      · simp [op, jstep, hz, hm1, h2, h3]
    · refine ⟨true, true, false, false, ?_, ?_, by simp⟩
      · simp [dOut, dSem, jstep, hz, hm1, h2, h3]
      · simp [op, jstep, hz, hm1, h2, h3]
  have h2' : m % 2 = 1 := by omega
  by_cases h4 : a = 0
  · refine ⟨false, false, false, false, ?_, ?_, by simp⟩
    · simp [dOut, dSem, jstep, hz, hm1, h2', h4]
    · simp [op, jstep, hz, hm1, h2, h4]
  by_cases h5 : a % 2 = 0
  · refine ⟨true, false, false, false, ?_, ?_, by simp⟩
    · simp [dOut, dSem, jstep, hz, hm1, h2', h4, h5]
    · simp [op, jstep, hz, hm1, h2, h4, h5]
  have h5' : a % 2 = 1 := by omega
  by_cases h6 : m ≤ a
  · refine ⟨false, false, true, false, ?_, ?_, by simp [h6]⟩
    · simp [dOut, dSem, jstep, hz, hm1, h2', h4, h5', h6]
    · simp [op, jstep, hz, hm1, h2, h4, h5, h6]
  · refine ⟨false, false, true, true, ?_, ?_, by simp; omega⟩
    · simp [dOut, dSem, jstep, hz, hm1, h2', h4, h5', h6]
    · simp [op, jstep, hz, hm1, h2, h4, h5, h6]

/-! ### The step on bit strings -/

/-- The bit string of a state: its two sign bits, then `L + 3` number pairs. -/
private def encS (st : Bool × Bool × ℕ × ℕ) (L : ℕ) : List Bool :=
  st.1 :: st.2.1 :: pe (L + 3) st.2.2.1 st.2.2.2

/-- The decision pass on a whole state. -/
private def decS : List Bool → List Bool := scan (pairStep dPair) dFin (none, dInit)

/-- The pass applying the decision written in front of a state. -/
private def passS : List Bool → List Bool :=
  scan (pairStep bPair) bFin (none, ⟨0, false, false, false, false, false⟩)

/-- One zero per input bit. -/
private def zerosS : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) ()

private theorem zerosS_eq (l : List Bool) : zerosS l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih => exact congrArg (false :: ·) ih

private theorem zipWith_xor_replicate (l : List Bool) (k : ℕ) :
    List.zipWith xor l (List.replicate k false) = l.take k := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih => cases k <;> simp [List.replicate_succ, ih]

/-- One step on bit strings: compute the decision, apply it, and cut the result to the length
of the input (which changes nothing on states, and bounds the length in general). -/
private def stepF (s : List Bool) : List Bool := List.zipWith xor (passS (decS s ++ s)) (zerosS s)

private theorem stepF_encS (st : Bool × Bool × ℕ × ℕ) (L : ℕ) (ha : st.2.2.1 < 2 ^ (L + 3))
    (hm : st.2.2.2 < 2 ^ (L + 3)) : stepF (encS st L) = encS (jstep st) L := by
  obtain ⟨z, n, a, m⟩ := st
  obtain ⟨u1, u2, w1, w2, hd, hop, hs⟩ := dOut_spec z n a m
  have hp : passS (decS (encS (z, n, a, m) L) ++ encS (z, n, a, m) L) =
      encS (jstep (z, n, a, m)) L := by
    unfold decS passS encS
    rw [dec_run L a m z n ha hm, hd]
    simp only [List.cons_append, List.nil_append]
    rw [show L + 3 = L + 2 + 1 from rfl, pass_run (L + 2) a m u1 u2 w1 w2 _ _ z n ha hm hs, hop]
  unfold stepF
  rw [hp, zerosS_eq, zipWith_xor_replicate, List.take_of_length_le]
  simp [encS, length_pe]

private theorem jstep_lt (st : Bool × Bool × ℕ × ℕ) (B : ℕ) (ha : st.2.2.1 < B)
    (hm : st.2.2.2 < B) : (jstep st).2.2.1 < B ∧ (jstep st).2.2.2 < B := by
  obtain ⟨z, n, a, m⟩ := st
  simp only at ha hm
  simp only [jstep]
  split_ifs <;> simp <;> omega

private theorem stepF_iter (k : ℕ) : ∀ (st : Bool × Bool × ℕ × ℕ) (L : ℕ),
    st.2.2.1 < 2 ^ (L + 3) → st.2.2.2 < 2 ^ (L + 3) →
    stepF^[k] (encS st L) = encS (jstep^[k] st) L := by
  induction k with
  | zero => intro st L _ _; rfl
  | succ k ih =>
    intro st L ha hm
    obtain ⟨ha', hm'⟩ := jstep_lt st _ ha hm
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepF_encS st L ha hm,
      ih _ L ha' hm']

/-! ### Termination of the abstract step -/

/-- A bound on the number of steps left: it drops by at least one at every step that changes the
state. -/
private def pot (st : Bool × Bool × ℕ × ℕ) : ℕ :=
  if st.1 = true ∨ st.2.2.2 / 2 = 0 then 0
  else 2 * (st.2.2.1.size + st.2.2.2.size) + st.2.2.1 % 2 + 1

private theorem jstep_done (st : Bool × Bool × ℕ × ℕ) (h : st.1 = true ∨ st.2.2.2 / 2 = 0) :
    jstep st = st := by
  obtain ⟨z, n, a, m⟩ := st
  simp only [jstep]
  rw [ite_eq_left h]

private theorem size_half (a : ℕ) (ha : a ≠ 0) : (a / 2).size < a.size := by
  have h1 : 0 < a.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero ha)
  obtain ⟨k, hk⟩ : ∃ k, a.size = k + 1 := ⟨a.size - 1, by omega⟩
  have h2 : a < 2 ^ (k + 1) := hk ▸ Nat.lt_size_self a
  have h3 : (a / 2).size ≤ k := Nat.size_le.mpr (by rw [pow_succ] at h2; omega)
  omega

private theorem pot_le (z n : Bool) (a m : ℕ) :
    pot (z, n, a, m) ≤ 2 * (a.size + m.size) + a % 2 + 1 := by
  unfold pot
  split_ifs <;> simp

private theorem pot_lt (st : Bool × Bool × ℕ × ℕ) (h : ¬(st.1 = true ∨ st.2.2.2 / 2 = 0)) :
    pot (jstep st) < pot st := by
  obtain ⟨z, n, a, m⟩ := st
  simp only at h
  have hpot : pot (z, n, a, m) = 2 * (a.size + m.size) + a % 2 + 1 := by
    simp only [pot, ite_eq_right h]
  have hm0 : m ≠ 0 := by omega
  rw [hpot]
  simp only [jstep, ite_eq_right h]
  split_ifs with h2 h3 h4 h5 h6
  · simp [pot]
  · have := pot_le z n a (m / 2)
    have := size_half m hm0
    omega
  · simp [pot]
  · have := pot_le z (n ^^ (decide (m / 2 % 2 = 1) ^^ decide (m / 2 / 2 % 2 = 1))) (a / 2) m
    have := size_half a h4
    omega
  · have := pot_le z n (a - m) m
    have := Nat.size_le_size (Nat.sub_le a m)
    have : (a - m) % 2 = 0 := by omega
    omega
  · have := pot_le z (n ^^ (decide (a / 2 % 2 = 1) && decide (m / 2 % 2 = 1))) (m - a) a
    have := Nat.size_le_size (Nat.sub_le m a)
    have : (m - a) % 2 = 0 := by omega
    omega

private theorem iterate_done (k : ℕ) : ∀ st : Bool × Bool × ℕ × ℕ, pot st ≤ k →
    (jstep^[k] st).1 = true ∨ (jstep^[k] st).2.2.2 / 2 = 0 := by
  induction k with
  | zero =>
    intro st h
    by_contra hc
    simp only [pot, Function.iterate_zero, id_eq] at h hc
    rw [ite_eq_right hc] at h
    omega
  | succ k ih =>
    intro st h
    by_cases hd : st.1 = true ∨ st.2.2.2 / 2 = 0
    · rw [Function.iterate_fixed (jstep_done st hd)]
      exact hd
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have := pot_lt st hd; omega)

/-! ### Correctness of the abstract step -/

/-- The sign `0`, `-1` or `1` given by the sign bits. -/
private def sgn (z n : Bool) : ℤ := if z then 0 else if n then -1 else 1

/-- The answer represented by a state. -/
private def ans (st : Bool × Bool × ℕ × ℕ) : ℤ := sgn st.1 st.2.1 * jacobiSym st.2.2.1 st.2.2.2

private theorem jacobiSym_two (a : ℕ) : jacobiSym a 2 = if a % 2 = 0 then 0 else 1 := by
  rw [jacobiSym.mod_left]
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have : (a : ℤ) % ((2 : ℕ) : ℤ) = 0 := by omega
    rw [this, jacobiSym.zero_left (by norm_num), ite_eq_left h]
  · have : (a : ℤ) % ((2 : ℕ) : ℤ) = 1 := by omega
    rw [this, jacobiSym.one_left, ite_eq_right (by omega)]

private theorem jacobiSym_even_right (a m : ℕ) (hm : m % 2 = 0) (hm0 : m ≠ 0) :
    jacobiSym a m = (if a % 2 = 0 then 0 else 1) * jacobiSym a (m / 2) := by
  conv_lhs => rw [show m = 2 * (m / 2) by omega]
  rw [jacobiSym.mul_right' _ (by norm_num) (by omega), jacobiSym_two]

private theorem ans_jstep (st : Bool × Bool × ℕ × ℕ) : ans (jstep st) = ans st := by
  obtain ⟨z, n, a, m⟩ := st
  by_cases h : z = true ∨ m / 2 = 0
  · rw [jstep_done _ h]
  have hz : z = false := by simpa using (not_or.mp h).1
  have hm1 : 1 < m := by have := (not_or.mp h).2; omega
  subst hz
  simp only [jstep, ite_eq_right h]
  split_ifs with h2 h3 h4 h5 h6
  · simp [ans, sgn, jacobiSym_even_right a m h2 (by omega), h3]
  · simp [ans, sgn, jacobiSym_even_right a m h2 (by omega), h3]
  · subst h4
    simp [ans, sgn, jacobiSym.zero_left hm1]
  · have hm2 : m % 2 = 1 := by omega
    have he := jacobiSym.even_odd (a := (a : ℤ)) (b := m) (by omega) hm2
    have hc : (decide (m / 2 % 2 = 1) ^^ decide (m / 2 / 2 % 2 = 1)) =
        decide (m % 8 = 3 ∨ m % 8 = 5) := by
      rw [Bool.eq_iff_iff]; simp; omega
    have hd : ((a : ℤ) / 2) = ((a / 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [hd] at he
    simp only [ans, sgn, Bool.false_eq_true, ↓reduceIte, hc, ← he]
    by_cases h8 : m % 8 = 3 ∨ m % 8 = 5 <;> cases n <;> simp [h8]
  · have hm2 : m % 2 = 1 := by omega
    have : jacobiSym ((a - m : ℕ) : ℤ) m = jacobiSym a m := by
      apply jacobiSym.mod_left'
      push_cast [h6]
      exact Int.sub_emod_right _ _
    simp [ans, this]
  · have hm2 : m % 2 = 1 := by omega
    have ha2 : a % 2 = 1 := by omega
    have hr := jacobiSym.quadratic_reciprocity_if ha2 hm2
    have hmod : jacobiSym ((m - a : ℕ) : ℤ) a = jacobiSym m a := by
      apply jacobiSym.mod_left'
      push_cast [show a ≤ m by omega]
      exact Int.sub_emod_right _ _
    have hc : (decide (a / 2 % 2 = 1) && decide (m / 2 % 2 = 1)) =
        decide (a % 4 = 3 ∧ m % 4 = 3) := by
      rw [Bool.eq_iff_iff]; simp; omega
    simp only [ans, sgn, Bool.false_eq_true, ↓reduceIte, hc, hmod, ← hr]
    by_cases h4 : a % 4 = 3 ∧ m % 4 = 3 <;> cases n <;> simp [h4]

private theorem ans_iterate (k : ℕ) : ∀ st : Bool × Bool × ℕ × ℕ, ans (jstep^[k] st) = ans st := by
  induction k with
  | zero => intro st; rfl
  | succ k ih => intro st; rw [Function.iterate_succ_apply, ih, ans_jstep]

private theorem ans_done (st : Bool × Bool × ℕ × ℕ) (h : st.1 = true ∨ st.2.2.2 / 2 = 0) :
    ans st = sgn st.1 st.2.1 := by
  obtain ⟨z, n, a, m⟩ := st
  rcases h with h | h
  · simp only at h
    simp [ans, sgn, h]
  · simp only at h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp [ans]

/-! ### The initial state -/

/-- Spread the bits after the first self-delimited block to the even positions. -/
private def uS : List Bool → List Bool :=
  scan (fun (q : Fin 3) (b : Bool) =>
    if q = 0 then (if b then 1 else 2, []) else if q = 1 then (0, []) else (2, [b, false]))
    (fun _ => []) 0

/-- Spread the payload bits of the first self-delimited block to the odd positions. -/
private def vS : List Bool → List Bool :=
  scan (fun (q : Fin 3) (b : Bool) =>
    if q = 0 then (if b then 1 else 2, []) else if q = 1 then (0, [false, b]) else (2, []))
    (fun _ => []) 0

/-- Zero padding: two zeros per input bit, and three zero pairs more. -/
private def zS : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false, false]))
    (fun _ => [false, false, false, false, false, false]) ()

/-- The initial sign bits: the answer is `+1` times the Jacobi symbol. -/
private def hS : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => [false, false]) ()

private theorem hS_eq (l : List Bool) : hS l = [false, false] := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

private theorem zS_eq (l : List Bool) : zS l = List.replicate (2 * (l.length + 3)) false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change false :: false :: zS l = _
    rw [ih, show 2 * ((b :: l).length + 3) = 2 * (l.length + 3) + 1 + 1 by simp; ring]
    rfl

private theorem uS_tail (r : List Bool) :
    scan (fun (q : Fin 3) (b : Bool) =>
      if q = 0 then (if b then 1 else 2, []) else if q = 1 then (0, []) else (2, [b, false]))
      (fun _ => []) 2 r = r.flatMap fun b => [b, false] := by
  induction r with
  | nil => rfl
  | cons b r ih => exact congrArg ([b, false] ++ ·) ih

private theorem uS_eq (l r : List Bool) :
    uS (MetaMathlibExt.BitstringEncoding.delimit l ++ r) = r.flatMap fun b => [b, false] := by
  induction l with
  | nil => exact uS_tail r
  | cons b l ih => exact ih

private theorem vS_tail (r : List Bool) :
    scan (fun (q : Fin 3) (b : Bool) =>
      if q = 0 then (if b then 1 else 2, []) else if q = 1 then (0, [false, b]) else (2, []))
      (fun _ => []) 2 r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih => exact ih

private theorem vS_eq (l r : List Bool) :
    vS (MetaMathlibExt.BitstringEncoding.delimit l ++ r) = l.flatMap fun b => [false, b] := by
  induction l with
  | nil => exact vS_tail r
  | cons b l ih => exact congrArg ([false, b] ++ ·) ih

private theorem pe_zero_zero (k : ℕ) : pe k 0 0 = List.replicate (2 * k) false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pe_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]; rfl

private theorem spreadA_eq (r : List Bool) (k : ℕ) :
    (r.flatMap fun b => [b, false]) ++ List.replicate (2 * k) false =
      pe (r.length + k) (bv r) 0 := by
  induction r with
  | nil => simp [bv, pe_zero_zero]
  | cons b r ih =>
    rw [List.flatMap_cons, List.append_assoc, ih, show (b :: r).length + k = r.length + k + 1 by
      simp; ring, pe_succ]
    rcases b with _ | _
    · simp [bv]
    · simp [bv]
      congr 1
      omega

private theorem spreadM_eq (l : List Bool) (k : ℕ) :
    (l.flatMap fun b => [false, b]) ++ List.replicate (2 * k) false =
      pe (l.length + k) 0 (bv l) := by
  induction l with
  | nil => simp [bv, pe_zero_zero]
  | cons b l ih =>
    rw [List.flatMap_cons, List.append_assoc, ih, show (b :: l).length + k = l.length + k + 1 by
      simp; ring, pe_succ]
    rcases b with _ | _
    · simp [bv]
    · simp [bv]
      congr 1
      omega

private theorem zip_pe (L₁ : ℕ) : ∀ (L₂ a m : ℕ),
    List.zipWith xor (pe L₁ a 0) (pe L₂ 0 m) = pe (min L₁ L₂) a m := by
  induction L₁ with
  | zero => intro L₂ a m; simp [pe]
  | succ L₁ ih =>
    intro L₂ a m
    cases L₂ with
    | zero => simp [pe]
    | succ L₂ =>
      rw [pe_succ, pe_succ, show min (L₁ + 1) (L₂ + 1) = min L₁ L₂ + 1 by omega, pe_succ]
      simp [ih]

/-- The initial state built from the encoding of `(N, x)`. -/
private def initS (s : List Bool) : List Bool :=
  hS s ++ List.zipWith xor (uS s ++ zS s) (vS s ++ zS s)

private theorem initS_eq (l r : List Bool) :
    initS (MetaMathlibExt.BitstringEncoding.delimit l ++ r) =
      encS (false, false, bv r, bv l)
        (min r.length l.length + (MetaMathlibExt.BitstringEncoding.delimit l ++ r).length) := by
  unfold initS
  rw [hS_eq, uS_eq, vS_eq, zS_eq, spreadA_eq, spreadM_eq, zip_pe]
  simp only [encS, List.cons_append, List.nil_append]
  congr 3
  omega

/-! ### Reading the answer -/

/-- Read the two sign bits and write whether the answer is `1` and whether it is `-1`. -/
private def outS : List Bool → List Bool :=
  scan (fun (q : Option (Option Bool)) (b : Bool) =>
    match q with
    | none => (some (some b), [])
    | some (some z) => (some none, [!z && !b, !z && b])
    | some none => (some none, []))
    (fun _ => []) none

private theorem outS_tail (l : List Bool) :
    scan (fun (q : Option (Option Bool)) (b : Bool) =>
      match q with
      | none => (some (some b), [])
      | some (some z) => (some none, [!z && !b, !z && b])
      | some none => (some none, []))
      (fun _ => []) (some none) l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

private theorem outS_eq (z n : Bool) (l : List Bool) :
    outS (z :: n :: l) = [decide (sgn z n = 1), decide (sgn z n = -1)] := by
  change [!z && !n, !z && n] ++ _ = _
  rw [outS_tail]
  cases z <;> cases n <;> simp [sgn]

/-! ### Assembling the machine -/

private theorem bv_encodePosNum (p : PosNum) : bv (Computability.encodePosNum p) = p := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [Computability.encodePosNum, bv, ih]; ring
  | bit1 p ih => simp [Computability.encodePosNum, bv, ih]; ring

private theorem bv_encodeNat (n : ℕ) : bv (Computability.encodeNat n) = n := by
  change bv (Computability.encodeNum (n : Num)) = n
  rcases h : (n : Num) with _ | p
  · have := congrArg (fun k : Num => (k : ℕ)) h
    simp at this
    simp [Computability.encodeNum, bv, ← this]
  · have := congrArg (fun k : Num => (k : ℕ)) h
    simp only [Num.to_of_nat, Num.cast_pos] at this
    simp [Computability.encodeNum, bv_encodePosNum, this]

private theorem length_bitEncode_list (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  simp [Cslib.Complexity.DenseSAT.Converter.bitEncode_list,
    Cslib.Complexity.DenseSAT.Converter.encSnd, mul_comm]

private theorem length_stepF_le (s : List Bool) : (stepF s).length ≤ s.length := by
  unfold stepF
  rw [List.length_zipWith, zerosS_eq, List.length_replicate]
  exact min_le_right _ _

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.ZipXor in
private theorem polyZip {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => List.zipWith xor (f x) (g x)) :=
  (((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst).comp
    isPolyTime_zipWith_xor

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem poly_stepF : IsPolyTime stepF := by
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  have ha : IsPolyTime (fun s => decS s ++ s) := polyAppend (polyScan _ _ _) hid
  exact polyZip (ha.comp (polyScan _ _ _)) (polyScan _ _ _)

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem poly_initS : IsPolyTime initS := by
  have hz : IsPolyTime zS := polyScan _ _ _
  exact polyAppend (polyScan _ _ _)
    (polyZip (polyAppend (polyScan _ _ _) hz) (polyAppend (polyScan _ _ _) hz))

/-- Run the step once more than the length of the encoding of the initial state. -/
private def iterF (s : List Bool) : List Bool :=
  stepF^[(bitEncode s).length + 1] s

/-- The whole computation on the encoding of `(N, x)`. -/
private def jacF (s : List Bool) : List Bool := outS (iterF (initS s))

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem poly_jacF : IsPolyTime jacF := by
  have hit : IsPolyTime iterF :=
    IsPolyTime.iterate poly_stepF 0 fun b => by
      rw [length_bitEncode_list, length_bitEncode_list]
      have := length_stepF_le b
      omega
  exact (poly_initS.comp hit).comp (polyScan _ _ _)

private theorem jacF_eq (N x : ℕ) :
    jacF (bitEncode (N, x)) = [decide (jacobiSym x N = 1), decide (jacobiSym x N = -1)] := by
  set l := Computability.encodeNat N
  set r := Computability.encodeNat x
  have hs : bitEncode (N, x) = MetaMathlibExt.BitstringEncoding.delimit l ++ r := rfl
  set L := min r.length l.length + (MetaMathlibExt.BitstringEncoding.delimit l ++ r).length
  have hL : r.length ≤ L + 3 ∧ l.length ≤ L + 3 := by
    simp only [L, List.length_append, MetaMathlibExt.BitstringEncoding.length_delimit]
    omega
  have hx : x < 2 ^ (L + 3) :=
    Nat.size_le.mp (MetaMathlibExt.BinaryNatEncoding.length_encodeNat x ▸ hL.1)
  have hN : N < 2 ^ (L + 3) :=
    Nat.size_le.mp (MetaMathlibExt.BinaryNatEncoding.length_encodeNat N ▸ hL.2)
  have hinit : initS (bitEncode (N, x)) = encS (false, false, x, N) L := by
    rw [hs, initS_eq, bv_encodeNat, bv_encodeNat]
  set k := (bitEncode (encS (false, false, x, N) L)).length + 1
  have hk : pot (false, false, x, N) ≤ k := by
    have h1 := pot_le false false x N
    have h2 : x.size ≤ L + 3 := Nat.size_le.mpr hx
    have h3 : N.size ≤ L + 3 := Nat.size_le.mpr hN
    have h4 : k = 3 * (2 + 2 * (L + 3)) + 1 := by
      simp only [k, length_bitEncode_list, encS, List.length_cons, length_pe]
      ring
    have : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have hdone := iterate_done k _ hk
  have hans := ans_iterate k (false, false, x, N)
  rw [ans_done _ hdone] at hans
  unfold jacF iterF
  rw [hinit, stepF_iter k _ L hx hN]
  change outS ((jstep^[k] (false, false, x, N)).1 :: (jstep^[k] (false, false, x, N)).2.1 :: _) = _
  rw [outS_eq, hans]
  simp [ans, sgn]

/-- A polynomial-time machine computing the Jacobi symbol `J(x | N)` from the encoding of
`(N, x)`, with output bits telling whether it is `1` and whether it is `-1`. -/
private theorem jacobi_machine :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun input : ℕ × ℕ => bitEncode input)
      (fun z : ℤ => [decide (z = 1), decide (z = -1)])
      (fun input => jacobiSym (input.2 : ℤ) input.1)) := by
  obtain ⟨m⟩ := Cslib.Complexity.Preimage.raw_computable poly_jacF
  refine ⟨{ m with outputsFun := fun a => ?_ }⟩
  have h := m.outputsFun (bitEncode a)
  rw [show jacF (bitEncode a) = [decide (jacobiSym a.2 a.1 = 1), decide (jacobiSym a.2 a.1 = -1)]
    from jacF_eq a.1 a.2] at h
  exact h

/-! ### Uniform squares -/

open scoped ENNReal in
/-- In a finite commutative group, `c x²` for a uniform `x` is uniform on the coset `c G²`:
all fibres of squaring have the same size. -/
private theorem map_uniform_mul_sq {G : Type} [CommGroup G] [Fintype G] (c : G) (S : Finset G)
    (hS : ∀ z, z ∈ S ↔ ∃ x, c * x ^ 2 = z) (hs : S.Nonempty) :
    (uniformOfFintype G).map (fun x => c * x ^ 2) = uniformOfFinset S hs := by
  classical
  set K := (Finset.univ.filter fun x : G => x ^ 2 = 1).card with hK
  have hfib : ∀ z ∈ S, (Finset.univ.filter fun x : G => c * x ^ 2 = z).card = K := by
    intro z hz
    obtain ⟨w, rfl⟩ := (hS z).1 hz
    have h := MonoidHom.card_fiber_eq_of_mem_range (powMonoidHom 2 : G →* G)
      (x := w ^ 2) (y := 1) ⟨w, rfl⟩ ⟨1, one_pow 2⟩
    simp only [powMonoidHom_apply] at h
    rw [hK, ← h]
    congr 1
    ext x
    simp
  have hcard : Fintype.card G = S.card * K := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun x => c * x ^ 2) (t := S)
      (fun x _ => (hS _).2 ⟨x, rfl⟩), Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hK0 : K ≠ 0 := by
    rw [hK, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨1, by simp⟩
  ext z
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFinset_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply]
  by_cases hz : z ∈ S
  · rw [ite_eq_left hz, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    have h1 : (Finset.univ.filter fun x => z = c * x ^ 2).card = K := by
      rw [← hfib z hz]
      congr 1
      ext x
      simp [eq_comm]
    rw [h1, hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)),
      mul_comm ((S.card : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simpa using hK0) (by simp), one_mul]
  · rw [ite_eq_right hz]
    refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hz ((hS z).2 ⟨x, h.symm⟩)

/-! ### Legendre symbols of units modulo `p q` -/

/-- The quadratic character modulo a prime factor `p` of `N`, on the units modulo `N`. -/
private noncomputable def chi {N : ℕ} (p : ℕ) (hp : p.Prime) (h : p ∣ N) (x : (ZMod N)ˣ) : ℤ :=
  haveI := Fact.mk hp
  quadraticChar (ZMod p) (ZMod.castHom h (ZMod p) (x : ZMod N))

private theorem chi_mul {N : ℕ} (p : ℕ) (hp : p.Prime) (h : p ∣ N) (x y : (ZMod N)ˣ) :
    chi p hp h (x * y) = chi p hp h x * chi p hp h y := by
  have := Fact.mk hp
  rw [chi, chi, chi, Units.val_mul, map_mul, map_mul]

private theorem chi_one {N : ℕ} (p : ℕ) (hp : p.Prime) (h : p ∣ N) : chi p hp h 1 = 1 := by
  have := Fact.mk hp
  rw [chi, Units.val_one, map_one, map_one]

private theorem castHom_ne_zero {N : ℕ} (p : ℕ) (hp : p.Prime) (h : p ∣ N) (x : (ZMod N)ˣ) :
    ZMod.castHom h (ZMod p) (x : ZMod N) ≠ 0 :=
  have := Fact.mk hp
  (x.isUnit.map (ZMod.castHom h (ZMod p))).ne_zero

private theorem chi_dichotomy {N : ℕ} (p : ℕ) (hp : p.Prime) (h : p ∣ N) (x : (ZMod N)ˣ) :
    chi p hp h x = 1 ∨ chi p hp h x = -1 :=
  have := Fact.mk hp
  quadraticChar_dichotomy (castHom_ne_zero p hp h x)

private theorem legendreSym_eq_chi {N : ℕ} [NeZero N] (p : ℕ) (hp : p.Prime) (h : p ∣ N)
    (x : (ZMod N)ˣ) : @legendreSym p ⟨hp⟩ ((x : ZMod N).val : ℤ) = chi p hp h x := by
  have := Fact.mk hp
  rw [legendreSym, chi, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

private theorem dvd_n_left (key : RSA.Key) : key.p ∣ key.n := dvd_mul_right key.p key.q

private theorem dvd_n_right (key : RSA.Key) : key.q ∣ key.n := dvd_mul_left key.q key.p

/-- The Jacobi symbol of a unit modulo `p q` is the product of its two Legendre symbols. -/
private theorem jacobiSym_eq_mul (key : RSA.Key) (x : (ZMod key.n)ˣ) :
    jacobiSym ((x : ZMod key.n).val : ℤ) key.n =
      @legendreSym key.p ⟨key.hp⟩ ((x : ZMod key.n).val : ℤ) *
      @legendreSym key.q ⟨key.hq⟩ ((x : ZMod key.n).val : ℤ) := by
  have := Fact.mk key.hp
  have := Fact.mk key.hq
  have : NeZero key.p := ⟨key.hp.ne_zero⟩
  have : NeZero key.q := ⟨key.hq.ne_zero⟩
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
  exact jacobiSym.mul_right _ key.p key.q

/-- A unit modulo `p q` is a square exactly when both of its Legendre symbols are `1`. -/
private theorem isSquare_iff_chi (key : RSA.Key) (x : (ZMod key.n)ˣ) :
    IsSquare x ↔ chi key.p key.hp (dvd_n_left key) x = 1 ∧
      chi key.q key.hq (dvd_n_right key) x = 1 := by
  have := Fact.mk key.hp
  have := Fact.mk key.hq
  have h := GoldwasserMicali.isSquare_iff_euler (p := key.p) (q := key.q) key.hpq x
  have e1 := ZMod.euler_criterion key.p (castHom_ne_zero key.p key.hp (dvd_n_left key) x)
  have e2 := ZMod.euler_criterion key.q (castHom_ne_zero key.q key.hq (dvd_n_right key) x)
  rw [ZMod.castHom_apply] at e1 e2
  refine h.trans ?_
  rw [chi, chi, quadraticChar_one_iff_isSquare (castHom_ne_zero key.p key.hp _ x),
    quadraticChar_one_iff_isSquare (castHom_ne_zero key.q key.hq _ x), ZMod.castHom_apply,
    ZMod.castHom_apply, e1, e2]
  exact Iff.rfl

/-- Pseudosquares modulo `p q` are the units whose two Legendre symbols are `-1`. -/
private theorem mem_pseudosquares_iff (key : RSA.Key) (z : (ZMod key.n)ˣ) :
    z ∈ pseudosquares key.n ↔ chi key.p key.hp (dvd_n_left key) z = -1 ∧
      chi key.q key.hq (dvd_n_right key) z = -1 := by
  simp only [pseudosquares, jacobiPositive, quadraticResidues, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [jacobiSym_eq_mul, legendreSym_eq_chi key.p key.hp (dvd_n_left key),
    legendreSym_eq_chi key.q key.hq (dvd_n_right key), isSquare_iff_chi]
  rcases chi_dichotomy key.p key.hp (dvd_n_left key) z with h1 | h1 <;>
    rcases chi_dichotomy key.q key.hq (dvd_n_right key) z with h2 | h2 <;>
    simp [h1, h2]

/-- For a pseudosquare `y`, the pseudosquares are the coset `y` times the squares. -/
private theorem mem_pseudosquares_iff_mul (key : RSA.Key) (y : (ZMod key.n)ˣ)
    (hy : y ∈ pseudosquares key.n) (z : (ZMod key.n)ˣ) :
    z ∈ pseudosquares key.n ↔ ∃ x, y * x ^ 2 = z := by
  obtain ⟨hyp, hyq⟩ := (mem_pseudosquares_iff key y).1 hy
  have hinv : ∀ (p : ℕ) (hp : p.Prime) (h : p ∣ key.n), chi p hp h y = -1 →
      chi p hp h y⁻¹ = -1 := by
    intro p hp h hy1
    have := chi_mul p hp h y⁻¹ y
    rw [inv_mul_cancel, chi_one, hy1] at this
    linarith
  constructor
  · intro hz
    obtain ⟨hzp, hzq⟩ := (mem_pseudosquares_iff key z).1 hz
    obtain ⟨r, hr⟩ := (isSquare_iff_chi key (y⁻¹ * z)).2
      ⟨by rw [chi_mul, hinv _ _ _ hyp, hzp]; norm_num,
        by rw [chi_mul, hinv _ _ _ hyq, hzq]; norm_num⟩
    exact ⟨r, by rw [sq, ← hr, mul_inv_cancel_left]⟩
  · rintro ⟨x, rfl⟩
    rw [mem_pseudosquares_iff key, chi_mul, chi_mul, sq, chi_mul, chi_mul, hyp, hyq]
    rcases chi_dichotomy key.p key.hp (dvd_n_left key) x with h1 | h1 <;>
      rcases chi_dichotomy key.q key.hq (dvd_n_right key) x with h2 | h2 <;> simp [h1, h2]

private theorem mem_quadraticResidues_iff (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) :
    z ∈ quadraticResidues N ↔ ∃ x, 1 * x ^ 2 = z := by
  simp only [quadraticResidues, Finset.mem_filter, Finset.mem_univ, true_and, one_mul, sq]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-! ### The residuosity experiment with a pseudosquare -/

/-- For a pseudosquare `y`, the two worlds of `qrExp` with `y` hidden are a uniform residue and a
uniform pseudosquare. -/
private theorem qrExp_eq (key : RSA.Key) (y : (ZMod key.n)ˣ) (hy : y ∈ pseudosquares key.n)
    (b : Bool) :
    ∃ hs : (if b then pseudosquares key.n else quadraticResidues key.n).Nonempty,
      ∀ (R : Type) (coins : PMF R) (D : (ZMod key.n)ˣ → R → Bool),
        GoldwasserMicali.qrExp (PMF.pure (y, key.p, key.q)) coins (fun _ z r => D z r) b =
          coins.bind fun r =>
            (uniformOfFinset
              (if b then pseudosquares key.n else quadraticResidues key.n) hs).map
              (fun z => D z r) := by
  set S := if b then pseudosquares key.n else quadraticResidues key.n with hSdef
  have hS : ∀ z, z ∈ S ↔ ∃ x, (if b then y else 1) * x ^ 2 = z := by
    intro z
    cases b
    · exact mem_quadraticResidues_iff key.n z
    · exact mem_pseudosquares_iff_mul key y hy z
  have hs : S.Nonempty := ⟨if b then y else 1, (hS _).2 ⟨1, by simp⟩⟩
  refine ⟨hs, fun R coins D => ?_⟩
  simp only [GoldwasserMicali.qrExp, PMF.pure_bind]
  congr 1
  funext r
  have hg : (fun x : (ZMod key.n)ˣ => D (if b then y * x ^ 2 else x ^ 2) r) =
      (fun z => D z r) ∘ fun x => (if b then y else 1) * x ^ 2 := by
    funext x
    cases b <;> simp
  rw [hg, ← PMF.map_comp, map_uniform_mul_sq _ S hS hs]

/-- Mapping after a monadic coercion of a distribution is mapping the composite. -/
private theorem map_bind_pure {α β γ : Type} (g : β → γ) (f : α → β) (P : PMF α) :
    PMF.map g (P >>= fun a => pure (f a)) = PMF.map (g ∘ f) P :=
  PMF.map_comp f P g

/-- Under the residuosity assumption, the direct uniform experiment is the modulus
experiment. -/
private theorem uniformModulusExp_eq (gen : ℕ → PMF RSA.Key)
    (y : (key : RSA.Key) → (ZMod key.n)ˣ) (hQ : QuadraticResiduosityAssumption gen y)
    (D : List Bool × ℕ × ℕ × List Bool → Bool) (n m : ℕ) (b : Bool) :
    uniformModulusExp (gen n) n m D b = modulusExp (gen n) y n m D b := by
  unfold uniformModulusExp modulusExp
  refine Cslib.Crypto.Framework.LazySampling.bind_congr_support _ fun key hkey => ?_
  obtain ⟨-, -, hy⟩ := hQ.1 n key hkey
  obtain ⟨hs, he⟩ := qrExp_eq key (y key) hy b
  dsimp only
  rw [dite_eq_left hs, he]
  simp only [map_bind_pure]
  rfl

private theorem uniform_negligible (gen : ℕ → PMF RSA.Key)
    (y : (key : RSA.Key) → (ZMod key.n)ˣ) (hQ : QuadraticResiduosityAssumption gen y)
    (D : List Bool × ℕ × ℕ × List Bool → Bool) (hD : IsPolyTime D) (coins : Polynomial ℕ)
    (c : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      advantage (uniformModulusExp (gen n) n (coins.eval n) D true)
        (uniformModulusExp (gen n) n (coins.eval n) D false) ≤ 1 / (n : ℝ) ^ c := by
  simp only [uniformModulusExp_eq gen y hQ D]
  exact hQ.2.2 D hD coins c

/-! ### Squaring modulo a Blum integer -/

/-- Modulo a prime `p ≡ 3 (mod 4)`, `-1` has quadratic character `-1`. -/
private theorem chi_neg_one {N : ℕ} (p : ℕ) (hp : p.Prime) (h : p ∣ N) (hp4 : p % 4 = 3) :
    chi p hp h (-1) = -1 := by
  have := Fact.mk hp
  rcases chi_dichotomy p hp h (-1) with h1 | h1
  · exfalso
    rw [chi, Units.val_neg, Units.val_one, map_neg, map_one,
      quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)] at h1
    exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp h1 hp4
  · exact h1

/-- Modulo a prime `p ≡ 3 (mod 4)`, a square unit whose square is `1` is `1`, since `-1` is not
a square. -/
private theorem eq_one_of_sq_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {a b : (ZMod p)ˣ}
    (hab : a = b ^ 2) (ha : a ^ 2 = 1) : a = 1 := by
  have h1 : (a : ZMod p) * a = 1 := by
    rw [← pow_two, ← Units.val_pow_eq_pow_val, ha, Units.val_one]
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · exact Units.ext h
  · exfalso
    refine (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨(b : ZMod p), ?_⟩ hp
    rw [← h, hab, Units.val_pow_eq_pow_val, pow_two]

/-- The Chinese remainder theorem `RSA.Key.crt` on the units modulo `p q`. -/
private noncomputable def unitsCrt (key : RSA.Key) :
    (ZMod key.n)ˣ ≃* (ZMod key.p)ˣ × (ZMod key.q)ˣ :=
  (Units.mapEquiv key.crt.toMulEquiv).trans MulEquiv.prodUnits

/-- Modulo a Blum integer, a square unit whose square is `1` is `1`. -/
private theorem eq_one_of_isSquare_of_sq_eq_one (key : RSA.Key) (hB : IsBlum key)
    {k : (ZMod key.n)ˣ} (hk : IsSquare k) (hk2 : k ^ 2 = 1) : k = 1 := by
  have := Fact.mk key.hp
  have := Fact.mk key.hq
  obtain ⟨s, rfl⟩ := hk
  apply (unitsCrt key).injective
  have hc : unitsCrt key (s * s) = unitsCrt key s ^ 2 := by rw [map_mul, pow_two]
  have h2 := congrArg (unitsCrt key) hk2
  rw [map_pow, map_one, hc] at h2
  rw [map_one, hc]
  refine Prod.ext ?_ ?_
  · exact eq_one_of_sq_eq_one hB.1 (b := (unitsCrt key s).1) (Prod.pow_fst _ _)
      (by rw [← Prod.pow_fst, h2, Prod.fst_one])
  · exact eq_one_of_sq_eq_one hB.2 (b := (unitsCrt key s).2) (Prod.pow_snd _ _)
      (by rw [← Prod.pow_snd, h2, Prod.snd_one])

/-- Squaring maps the square units into themselves. -/
private theorem mapsTo_sq (N : ℕ) [NeZero N] :
    Set.MapsTo (fun x : (ZMod N)ˣ => x ^ 2) (quadraticResidues N : Set (ZMod N)ˣ)
      (quadraticResidues N : Set (ZMod N)ˣ) := fun x _ => by
  exact (mem_quadraticResidues_iff N _).2 ⟨x, one_mul _⟩

/-- Modulo a Blum integer, squaring is injective on the square units. -/
private theorem injOn_sq (key : RSA.Key) (hB : IsBlum key) :
    Set.InjOn (fun x : (ZMod key.n)ˣ => x ^ 2) (quadraticResidues key.n : Set (ZMod key.n)ˣ) := by
  have hsq : ∀ z ∈ quadraticResidues key.n, IsSquare z := fun z hz => by
    obtain ⟨s, rfl⟩ := (mem_quadraticResidues_iff _ z).1 hz
    exact ⟨s, by rw [one_mul, sq]⟩
  intro a ha b hb hab
  replace ha := hsq a ha
  replace hb := hsq b hb
  simp only at hab
  have h1 : (a * b⁻¹) ^ 2 = 1 := by rw [mul_pow, hab, inv_pow, mul_inv_cancel]
  exact mul_inv_eq_one.mp (eq_one_of_isSquare_of_sq_eq_one key hB (ha.mul hb.inv) h1)

/-- The square roots in `ZMod N` of a unit are the coercions of its square roots among the
units. -/
private theorem card_roots_eq (N : ℕ) [NeZero N] (x : (ZMod N)ˣ) :
    (Finset.univ.filter fun r : ZMod N => r ^ 2 = (x : ZMod N)).card =
      (Finset.univ.filter fun r : (ZMod N)ˣ => r ^ 2 = x).card := by
  have hs : (Finset.univ.filter fun r : ZMod N => r ^ 2 = (x : ZMod N)) =
      (Finset.univ.filter fun r : (ZMod N)ˣ => r ^ 2 = x).map
        ⟨Units.val, Units.val_injective⟩ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hr
      have hu : IsUnit r := (isUnit_pow_iff two_ne_zero).mp (hr ▸ x.isUnit)
      exact ⟨hu.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hr]),
        hu.unit_spec⟩
    · rintro ⟨a, ha, rfl⟩
      show (a : ZMod N) ^ 2 = x
      rw [← Units.val_pow_eq_pow_val, ha]
  rw [hs, Finset.card_map]

/-! ### The statements -/

/-- **Jacobi symbols and the residuosity experiment modulo `p q`.** Let `key` be an RSA key, with
distinct primes `p` and `q` and modulus `N = p q`; the primes need not be odd. The symbols are
Mathlib's: the Legendre symbol of an integer `a` at a prime `ℓ` is the quadratic character of
`ZMod ℓ` at `a`, so at `ℓ = 2` it is `1` for odd `a` and `0` for even `a` (not the Kronecker
symbol), and the Jacobi symbol `J(a | N)` is the product of the Legendre symbols of `a` at the
prime factors of `N`, counted with multiplicity. Then:

* `IsBlum key` holds exactly when `p ≡ 3 (mod 4)` and `q ≡ 3 (mod 4)`;
* for every unit `x` modulo `N`, with representative `r` in `[0, N)`, the Jacobi symbol
  `J(r | N)` is the product of the Legendre symbols of `r` at `p` and at `q`;
* for every pseudosquare `y` and every bit `b`, let `S` be the set of pseudosquares if `b` is
  true and the set of square units otherwise. Then `S` is nonempty, and for every type `R`, every
  distribution `coins` on `R` and every `D : (ZMod N)ˣ → R → Bool`, the experiment
  `GoldwasserMicali.qrExp` with the key `(y, p, q)`, the coins `coins` and the distinguisher that
  ignores `y` and outputs `D z r` is the distribution of `D z r` for `r` drawn from `coins` and
  `z` drawn independently and uniformly from `S`.

For odd primes these are the last three claims of `compositeJacobi`.

Source: for odd primes, the second and third items are in [S. Goldwasser and S. Micali,
*Probabilistic Encryption* (§3.1, p. 279; §6.1, p. 291; §6.3,
pp. 293–294)][goldwasser1984probabilistic]; the first item restates the definition of `IsBlum`,
and the case of the prime `2` is derived here. -/
theorem compositeJacobi_key (key : RSA.Key) :
    (IsBlum key ↔ key.p ≡ 3 [MOD 4] ∧ key.q ≡ 3 [MOD 4]) ∧
    (∀ x : (ZMod key.n)ˣ,
      jacobiSym ((x : ZMod key.n).val : ℤ) key.n =
        @legendreSym key.p ⟨key.hp⟩ ((x : ZMod key.n).val : ℤ) *
        @legendreSym key.q ⟨key.hq⟩ ((x : ZMod key.n).val : ℤ)) ∧
    ∀ y : (ZMod key.n)ˣ, y ∈ pseudosquares key.n → ∀ b : Bool,
      ∃ hs : (if b then pseudosquares key.n else quadraticResidues key.n).Nonempty,
        ∀ (R : Type) (coins : PMF R) (D : (ZMod key.n)ˣ → R → Bool),
          GoldwasserMicali.qrExp (PMF.pure (y, key.p, key.q)) coins (fun _ z r => D z r) b =
            coins.bind fun r =>
              (uniformOfFinset
                (if b then pseudosquares key.n else quadraticResidues key.n) hs).map
                (fun z => D z r) :=
  ⟨Iff.rfl, jacobiSym_eq_mul key, qrExp_eq key⟩

-- `hy` is the wanted statement's binder name; no later part of the statement mentions it.
set_option linter.unusedVariables false in
/-- **Composite Jacobi symbols and the pseudosquare experiment.** For `N = p q` with distinct
odd primes, the Jacobi symbol of a unit is the product of its Legendre symbols at `p` and `q`.
One deterministic polynomial-time machine computes the symbol from the binary encodings of
`N` and a natural-number representative, without receiving either factor. Its two output bits
record whether the symbol is `+1` and whether it is `-1` (both false means zero).

`jacobiPositive` is the set of units with symbol `+1`, `quadraticResidues` the square units,
and `pseudosquares` their set difference. The Blum characterization is
`IsBlum key ↔ p ≡ q ≡ 3 (mod 4)`. For any pseudosquare `y`, the two worlds of the existing
`GoldwasserMicali.qrExp`, with `y` hidden from the
observer, are exactly a uniform residue and a uniform pseudosquare. Under
`QuadraticResiduosityAssumption`, every uniform polynomial-time distinguisher with a polynomial
number of random bits has negligible advantage between the direct uniform experiments
`uniformModulusExp`, which disclose only `N`, the challenge and the unary security parameter.
Nonemptiness of the residue set follows from `1`; that of pseudosquares is witnessed by `y`.
Hardness is an assumption, not a conclusion of this statement.

Sources: S. Goldwasser and S. Micali, “Probabilistic Encryption”, Journal of Computer and
System Sciences 28(2), 1984, 270–299; J. Katz and Y. Lindell, *Introduction to Modern
Cryptography*, 3rd edition, CRC Press, 2020; K. Ireland and M. Rosen, *A Classical Introduction
to Modern Number Theory*, 2nd edition, Graduate Texts in Mathematics 84, Springer, 1990. -/
theorem compositeJacobi :
  Nonempty (Turing.TM2ComputableInPolyTime
    (fun input : ℕ × ℕ => bitEncode input)
    (fun z : ℤ => [decide (z = 1), decide (z = -1)])
    (fun input => jacobiSym (input.2 : ℤ) input.1)) ∧
  (∀ (gen : ℕ → PMF RSA.Key) (y : (key : RSA.Key) → (ZMod key.n)ˣ),
    QuadraticResiduosityAssumption gen y →
    ∀ (D : List Bool × ℕ × ℕ × List Bool → Bool), IsPolyTime D →
      ∀ coins : Polynomial ℕ, ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        advantage (uniformModulusExp (gen n) n (coins.eval n) D true)
          (uniformModulusExp (gen n) n (coins.eval n) D false) ≤ 1 / (n : ℝ) ^ c) ∧
  ∀ (key : RSA.Key), Odd key.p → Odd key.q →
    (IsBlum key ↔ key.p ≡ 3 [MOD 4] ∧ key.q ≡ 3 [MOD 4]) ∧
    (∀ x : (ZMod key.n)ˣ,
      jacobiSym ((x : ZMod key.n).val : ℤ) key.n =
        @legendreSym key.p ⟨key.hp⟩ ((x : ZMod key.n).val : ℤ) *
        @legendreSym key.q ⟨key.hq⟩ ((x : ZMod key.n).val : ℤ)) ∧
    ∀ (y : (ZMod key.n)ˣ) (hy : y ∈ pseudosquares key.n) (b : Bool),
      ∃ hs : (if b then pseudosquares key.n else quadraticResidues key.n).Nonempty,
        ∀ (R : Type) (coins : PMF R) (D : (ZMod key.n)ˣ → R → Bool),
          GoldwasserMicali.qrExp (PMF.pure (y, key.p, key.q)) coins (fun _ z r => D z r) b =
            coins.bind fun r =>
              (uniformOfFinset
                (if b then pseudosquares key.n else quadraticResidues key.n) hs).map
                (fun z => D z r) :=
  ⟨jacobi_machine, uniform_negligible, fun key _ _ => compositeJacobi_key key⟩

/-- **Squaring permutes the quadratic residues modulo a Blum integer.** Let `key` be an RSA key
whose distinct primes `p` and `q` are both `3` modulo `4` (`IsBlum key`), and let `N = p q`.
Write `QR_N` for the square units modulo `N` (`quadraticResidues`) and `QNR_N^{+1}` for the
pseudosquares, the units with Jacobi symbol `+1` that are not squares (`pseudosquares`). Then:

* every `x` in `QR_N` has exactly four square roots in `ZMod N`, and exactly one unit `r` in
  `QR_N` satisfies `r ^ 2 = x`;
* `r ↦ r ^ 2` maps `QR_N` bijectively onto `QR_N`;
* `-1` is a pseudosquare;
* `4 |QR_N| = φ(N)` and `4 |QNR_N^{+1}| = φ(N)`, so each of the two sets has `φ(N) / 4`
  elements.

The statement does not involve the exponents of the key. Any two distinct primes form a key with
`e = d = 1`, so every Blum integer is the modulus `N` of a key with `IsBlum key`.

Source: [L. Blum, M. Blum and M. Shub, *A Simple Unpredictable Pseudo-Random Number Generator*
(§7, Lemma 1 and the paragraph before it, pp. 372–373)][blum1986simple] (not read; unverified)
for the first two items and for the count of square units, for distinct primes
`p ≡ q ≡ 3 (mod 4)`. The first two items are also in
[S. Goldwasser and M. Bellare, *Lecture Notes on Cryptography* (§2.3.5, Definition 2.45 and
Lemma 2.46 with its proof, pp. 32–33)][goldwasser2008lecture], for distinct odd primes
`p ≡ q ≡ 3 (mod 4)`; their Definition 2.45 also asks the two primes to have the same bit length,
which the proof of Lemma 2.46 does not use. Four square roots of every square modulo a product
of two primes are also stated in
[Goldwasser and Bellare (Appendix C.6, Fact C.25, p. 262)][goldwasser2008lecture]. The same
notes state the third item for `p ≡ 3 (mod 8)` and `q ≡ 7 (mod 8)`
[Goldwasser and Bellare (§10.4.2, item 1, p. 174)][goldwasser2008lecture]; for every Blum
integer it is derived here, and so is the count of pseudosquares. These facts about Blum
integers are also credited to
[J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][katz2020modern]
(not read; unverified) and to [O. Goldreich, *Foundations of Cryptography, Volume 1: Basic
Tools* (Appendix A.2.4)][goldreich2001foundations] (not read; unverified). -/
theorem bijOn_sq_quadraticResidues (key : RSA.Key) (hB : IsBlum key) :
    (∀ x ∈ quadraticResidues key.n,
      (Finset.univ.filter fun r : ZMod key.n => r ^ 2 = (x : ZMod key.n)).card = 4 ∧
      ∃! r : (ZMod key.n)ˣ, r ∈ quadraticResidues key.n ∧ r ^ 2 = x) ∧
    Set.BijOn (fun r : (ZMod key.n)ˣ => r ^ 2) (quadraticResidues key.n : Set (ZMod key.n)ˣ)
      (quadraticResidues key.n : Set (ZMod key.n)ˣ) ∧
    -1 ∈ pseudosquares key.n ∧
    4 * (quadraticResidues key.n).card = key.n.totient ∧
    4 * (pseudosquares key.n).card = key.n.totient := by
  classical
  have hinj := injOn_sq key hB
  have hbij : Set.BijOn (fun r : (ZMod key.n)ˣ => r ^ 2)
      (quadraticResidues key.n : Set (ZMod key.n)ˣ)
      (quadraticResidues key.n : Set (ZMod key.n)ˣ) :=
    ((quadraticResidues key.n).finite_toSet.injOn_iff_bijOn_of_mapsTo (mapsTo_sq key.n)).mp hinj
  -- Exactly four units square to `1`: `p` and `q` are odd, so the count of
  -- `ZMod.card_sq_eq_one_all` is `1 * 2 ^ 2`, and every square root of `1` is a unit.
  have hK : (Finset.univ.filter fun r : (ZMod key.n)ˣ => r ^ 2 = 1).card = 4 := by
    have hp2 : key.p ≠ 2 := by have := hB.1; omega
    have hq2 : key.q ≠ 2 := by have := hB.2; omega
    have h2 : key.n.factorization 2 = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun h => ?_
      rcases (Nat.prime_two.dvd_mul).mp h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two key.hp).mp h).symm
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two key.hq).mp h).symm
    have hpf : key.n.primeFactors.erase 2 = {key.p, key.q} := by
      rw [show key.n = key.p * key.q from rfl, Nat.primeFactors_mul key.hp.ne_zero
        key.hq.ne_zero, key.hp.primeFactors, key.hq.primeFactors, ← Finset.insert_eq]
      exact Finset.erase_eq_of_notMem (by simp [hp2.symm, hq2.symm])
    have hc := ZMod.card_sq_eq_one_all (Nat.ne_of_gt key.n_pos)
    rw [h2, hpf, Finset.card_pair key.hpq, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at hc
    have hr := card_roots_eq key.n 1
    simp only [Units.val_one] at hr
    rw [← hr, hc]
    norm_num
  have hfib : ∀ x ∈ quadraticResidues key.n,
      (Finset.univ.filter fun r : (ZMod key.n)ˣ => r ^ 2 = x).card = 4 := by
    intro x hx
    obtain ⟨w, rfl⟩ := (mem_quadraticResidues_iff _ x).mp hx
    have h := MonoidHom.card_fiber_eq_of_mem_range (powMonoidHom 2 : (ZMod key.n)ˣ →* _)
      (x := 1 * w ^ 2) (y := 1) ⟨w, (one_mul _).symm⟩ ⟨1, one_pow 2⟩
    simp only [powMonoidHom_apply] at h
    rw [h]
    exact hK
  have hneg : (-1 : (ZMod key.n)ˣ) ∈ pseudosquares key.n :=
    (mem_pseudosquares_iff key _).2
      ⟨chi_neg_one key.p key.hp (dvd_n_left key) hB.1,
        chi_neg_one key.q key.hq (dvd_n_right key) hB.2⟩
  have hqr : 4 * (quadraticResidues key.n).card = key.n.totient := by
    have hc := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (f := fun r : (ZMod key.n)ˣ => r ^ 2) (t := quadraticResidues key.n)
      (fun x _ => (mem_quadraticResidues_iff _ _).2 ⟨x, one_mul _⟩)
    rw [← ZMod.card_units_eq_totient, ← Finset.card_univ, hc, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hps : pseudosquares key.n = (quadraticResidues key.n).map (mulLeftEmbedding (-1)) := by
    ext z
    rw [mem_pseudosquares_iff_mul key _ hneg, Finset.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x ^ 2, (mem_quadraticResidues_iff _ _).2 ⟨x, one_mul _⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨w, rfl⟩ := (mem_quadraticResidues_iff _ a).1 ha
      exact ⟨w, by rw [one_mul]; rfl⟩
  refine ⟨fun x hx => ⟨(card_roots_eq key.n x).trans (hfib x hx), ?_⟩, hbij, hneg, hqr, ?_⟩
  · obtain ⟨r, hr, hrx⟩ := hbij.surjOn (Finset.mem_coe.mpr hx)
    exact ⟨r, ⟨hr, hrx⟩, fun s ⟨hs, hsx⟩ => hinj hs hr (hsx.trans hrx.symm)⟩
  · rw [hps, Finset.card_map, hqr]

end Cslib.Crypto.PublicKey.CompositeJacobi

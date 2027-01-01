/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The greatest common divisor of binary natural numbers is polynomial-time

Natural numbers are encoded in binary by `Computability.encodeNat`. This module proves that the
greatest common divisor $(a, b) \mapsto \gcd(a, b)$ is raw polynomial-time
(`Cslib.Complexity.PolynomialEncoding.BinaryNatGcd.polyRaw_natGcd`), so that it composes with
other maps on encodings, and polynomial-time (`isPolyTime_natGcd`).

The algorithm is Euclid's: the step $(x, y) \mapsto (y, x \bmod y)$ for $y \ne 0$, with
$(x, 0)$ fixed, run from $(\max(a, b), \min(a, b))$. Two steps at least halve the first
component, so $2(s(a) + s(b))$ steps reach $(\gcd(a, b), 0)$, where $s(n)$ is the bit length of
$n$. The steps are run as a left fold over a list of that length, the bits of $a$ and $b$ twice
over, and no component ever exceeds $\max(a, b)$, which bounds the state.

* `polyRaw_bits`: the bit list of a natural number is raw polynomial-time.
* `foldl_const_eq_iterate`: a left fold that ignores the list elements iterates its step.
* `iterate_gcdStep_eq`: enough Euclid steps reach $(\gcd(a, b), 0)$.
* `polyRaw_natGcd`, `isPolyTime_natGcd`: the greatest common divisor is polynomial-time.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.BinaryNatGcd

set_option autoImplicit false

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith

/-! ### Bit lists -/

-- The scan that frames every bit of a raw string as a one-bit payload.
private def bitStep (_ : Unit) (b : Bool) : Unit × List Bool := ((), [true, b, false])

private theorem scan_bitStep (x : List Bool) :
    scan bitStep (fun _ => []) () x = bitEncode x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [PolyRaw.encode_cons, ← ih]
    rfl

/-- **The bit list of a natural number is raw polynomial-time.** The map sending $n$ to its
binary digits, least significant first, as a list of booleans, is raw polynomial-time.

Source: derived here. -/
theorem polyRaw_bits : PolyRaw (fun n : ℕ => Computability.encodeNat n) :=
  ⟨scan bitStep (fun _ => []) (), polyScan _ _ _, fun _ => scan_bitStep _⟩

/-! ### Folds that ignore the list -/

/-- **A fold that ignores the elements iterates its step.** Folding a list with a step that does
not read the element applies the step once per element. -/
theorem foldl_const_eq_iterate {γ δ : Type} (g : γ → γ) (l : List δ) (c : γ) :
    l.foldl (fun c _ => g c) c = g^[l.length] c := by
  induction l generalizing c with
  | nil => rfl
  | cons d l ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

/-! ### Euclid's algorithm -/

/-- **One Euclid step.** $(x, y) \mapsto (y, x \bmod y)$ for $y \ne 0$; $(x, 0)$ is fixed. -/
def gcdStep (s : ℕ × ℕ) : ℕ × ℕ := if s.2 = 0 then s else (s.2, s.1 % s.2)

theorem gcd_gcdStep (s : ℕ × ℕ) : Nat.gcd (gcdStep s).1 (gcdStep s).2 = Nat.gcd s.1 s.2 := by
  unfold gcdStep
  split_ifs with h
  · rfl
  · simp only
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact Nat.gcd_comm _ _

theorem gcd_iterate_gcdStep (j : ℕ) (s : ℕ × ℕ) :
    Nat.gcd (gcdStep^[j] s).1 (gcdStep^[j] s).2 = Nat.gcd s.1 s.2 := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih, gcd_gcdStep]

theorem iterate_gcdStep_of_snd (j : ℕ) (s : ℕ × ℕ) (h : s.2 = 0) : gcdStep^[j] s = s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, show gcdStep s = s by simp [gcdStep, h], ih]

-- Every two steps from `(x, y)` with `y ≤ x` at least halve the first component, so `2k` steps
-- from `x < 2 ^ k` reach a zero second component.
private theorem snd_iterate_gcdStep :
    ∀ (k x y : ℕ), y ≤ x → x < 2 ^ k → (gcdStep^[2 * k] (x, y)).2 = 0 := by
  intro k
  induction k with
  | zero =>
    intro x y hy hx
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    rfl
  | succ k ih =>
    intro x y hy hx
    by_cases h0 : y = 0
    · rw [iterate_gcdStep_of_snd _ _ h0]
      exact h0
    have e1 : gcdStep (x, y) = (y, x % y) := by simp [gcdStep, h0]
    by_cases h1 : x % y = 0
    · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply, e1,
        iterate_gcdStep_of_snd _ _ h1]
      exact h1
    · have e2 : gcdStep (y, x % y) = (x % y, y % (x % y)) := by simp [gcdStep, h1]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply,
        Function.iterate_succ_apply, e1, e2]
      have hm : x % y < y := Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
      have hm2 : x % y + y ≤ x := by
        have := Nat.mod_add_div x y
        have hd : 1 ≤ x / y := (Nat.one_le_div_iff (Nat.pos_of_ne_zero h0)).mpr hy
        nlinarith
      apply ih
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h1)).le
      · rw [pow_succ] at hx
        omega

/-- **Euclid's algorithm terminates in linearly many steps.** For $y \le x < 2^k$ and
$j \ge 2k$, $j$ Euclid steps from $(x, y)$ give $(\gcd(x, y), 0)$. -/
theorem iterate_gcdStep_eq {k x y j : ℕ} (hy : y ≤ x) (hx : x < 2 ^ k) (hj : 2 * k ≤ j) :
    gcdStep^[j] (x, y) = (Nat.gcd x y, 0) := by
  have h2 := snd_iterate_gcdStep k x y hy hx
  have hg := gcd_iterate_gcdStep (2 * k) (x, y)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm, Function.iterate_add_apply,
    iterate_gcdStep_of_snd _ _ h2]
  ext
  · rw [← hg, h2, Nat.gcd_zero_right]
  · exact h2

-- Neither component of the Euclid steps exceeds the larger initial component.
private theorem iterate_gcdStep_le (j : ℕ) (s : ℕ × ℕ) :
    (gcdStep^[j] s).1 ≤ max s.1 s.2 ∧ (gcdStep^[j] s).2 ≤ max s.1 s.2 := by
  induction j generalizing s with
  | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hs : max (gcdStep s).1 (gcdStep s).2 ≤ max s.1 s.2 := by
      unfold gcdStep
      split_ifs with h
      · exact le_rfl
      · simp only
        have := Nat.mod_lt s.1 (Nat.pos_of_ne_zero h)
        exact max_le (le_max_right _ _) (by omega)
    exact ⟨(ih _).1.trans hs, (ih _).2.trans hs⟩

/-- **Bit length of a maximum.** For all natural numbers $a$ and $b$, the bit length of
$\max(a, b)$ is at most the sum of the bit lengths of $a$ and $b$.

Source: derived here. -/
theorem size_max_le (a b : ℕ) : (max a b).size ≤ a.size + b.size := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-! ### Polynomial time -/

-- Elaborated before the expected type is used: the expected type of a composite does not
-- determine its factors.
/-- **Composition of raw polynomial-time maps.** If $f : \alpha \to \beta$ and
$g : \beta \to \gamma$ are raw polynomial-time, then so is $a \mapsto g(f(a))$.

Source: derived here. -/
@[elab_without_expected_type]
theorem pcomp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => g (f a)) := PolyRaw.comp hf hg

/-- **Raw binary addition.** The map $(a, b) \mapsto a + b$ is raw polynomial-time.

Source: derived here. -/
theorem raw_natAdd : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := natAdd_raw

/-- **Raw binary truncated subtraction.** The map $(a, b) \mapsto a \mathbin{\dot -} b$ is raw
polynomial-time.

Source: derived here. -/
theorem raw_natSub : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) := natSub_raw

/-- **Raw binary multiplication.** The map $(a, b) \mapsto a b$ is raw polynomial-time.

Source: derived here. -/
theorem raw_natMul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := natMul_raw

/-- **Raw binary division.** The map $(a, b) \mapsto \lfloor a / b \rfloor$, which is $0$ when
$b = 0$, is raw polynomial-time.

Source: derived here. -/
theorem raw_natDiv : PolyRaw (fun p : ℕ × ℕ => p.1 / p.2) := natDiv_raw

/-- **Raw binary remainder.** The map $(a, b) \mapsto a \bmod b$ is raw polynomial-time.

Source: derived here. -/
theorem raw_natMod : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := natMod_raw

/-- **Raw binary comparison.** The test $(a, b) \mapsto [a \le b]$ is raw polynomial-time.

Source: derived here. -/
theorem raw_natLe : PolyRaw (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := natLe_raw

/-- **Raw zero test.** The test $n \mapsto [n = 0]$ is raw polynomial-time.

Source: derived here. -/
theorem raw_natEqZero : PolyRaw (fun n : ℕ => decide (n = 0)) := natEqZero_raw

section Ops

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- **Sums of raw polynomial-time values.** If $f, g : \alpha \to \mathbb{N}$ are raw
polynomial-time, then so is $a \mapsto f(a) + g(a)$.

Source: derived here. -/
theorem add2 {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a + g a) := pcomp (PolyRaw.pair hf hg) raw_natAdd

/-- **Truncated differences of raw polynomial-time values.** If $f, g : \alpha \to \mathbb{N}$
are raw polynomial-time, then so is $a \mapsto f(a) \mathbin{\dot -} g(a)$.

Source: derived here. -/
theorem sub2 {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a - g a) := pcomp (PolyRaw.pair hf hg) raw_natSub

/-- **Products of raw polynomial-time values.** If $f, g : \alpha \to \mathbb{N}$ are raw
polynomial-time, then so is $a \mapsto f(a) g(a)$.

Source: derived here. -/
theorem mul2 {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a * g a) := pcomp (PolyRaw.pair hf hg) raw_natMul

/-- **Quotients of raw polynomial-time values.** If $f, g : \alpha \to \mathbb{N}$ are raw
polynomial-time, then so is $a \mapsto \lfloor f(a) / g(a) \rfloor$.

Source: derived here. -/
theorem div2 {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a / g a) := pcomp (PolyRaw.pair hf hg) raw_natDiv

/-- **Remainders of raw polynomial-time values.** If $f, g : \alpha \to \mathbb{N}$ are raw
polynomial-time, then so is $a \mapsto f(a) \bmod g(a)$.

Source: derived here. -/
theorem mod2 {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) := pcomp (PolyRaw.pair hf hg) raw_natMod

/-- **Comparisons of raw polynomial-time values.** If $f, g : \alpha \to \mathbb{N}$ are raw
polynomial-time, then so is the test $a \mapsto [f(a) \le g(a)]$.

Source: derived here. -/
theorem le2 {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≤ g a)) := pcomp (PolyRaw.pair hf hg) raw_natLe

/-- **Strict comparisons of raw polynomial-time values.** If $f, g : \alpha \to \mathbb{N}$ are
raw polynomial-time, then so is the test $a \mapsto [f(a) < g(a)]$.

Source: derived here. -/
theorem lt2 {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := pcomp (PolyRaw.pair hf hg) PolyRaw.natLt

/-- **Equality tests of raw polynomial-time values.** If $f, g : \alpha \to \mathbb{N}$ are raw
polynomial-time, then so is the test $a \mapsto [f(a) = g(a)]$.

Source: derived here. -/
theorem eq2 {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := pcomp (PolyRaw.pair hf hg) PolyRaw.natEq

/-- **Case distinction on a decidable proposition.** If the test $a \mapsto [P(a)]$ and the maps
$f, g : \alpha \to \beta$ are raw polynomial-time, then so is the map sending $a$ to $f(a)$ when
$P(a)$ holds and to $g(a)$ otherwise.

Source: derived here. -/
theorem ite_dec {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hp : PolyRaw (fun a => decide (P a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if P a then f a else g a) :=
  (PolyRaw.ite hp hf hg).congr fun a => by by_cases h : P a <;> simp [h]

/-- **Negation is raw polynomial-time.** The map $b \mapsto \lnot b$ on Booleans is raw
polynomial-time.

Source: derived here. -/
theorem raw_not : PolyRaw (fun b : Bool => !b) :=
  PolyRaw.boolOp (fun x _ => !x) PolyRaw.id PolyRaw.id

open Cslib.Complexity.PolynomialEncoding.FrameLoop in
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst) in
/-- **The head of a list with a default is raw polynomial-time.** For every $d \in \beta$, the map
sending a list to its first element, or to $d$ when the list is empty, is raw polynomial-time.

Source: derived here. -/
theorem raw_headD (d : β) : PolyRaw (fun l : List β => l.headD d) := by
  refine ⟨fun x => if x.isEmpty then bitEncode d else firstFrame x,
    polyIte polyIsEmpty (polyConst _) polyFirstFrame, fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons a l =>
    rw [PolyRaw.encode_cons]
    have h : (delimit (bitEncode a) ++ bitEncode l).isEmpty = false := by
      cases bitEncode a <;> rfl
    simp [h]

omit [BitstringEncoding β] in
/-- **An entry of a list as the head of a suffix.** For a list $l$, a position $k$ and a default
$d$, the entry of $l$ at $k$, or $d$ when $k$ is out of range, is the head with default $d$ of the
list of at most one element starting at position $k$.

Source: derived here. -/
theorem getD_eq_headD (l : List β) (k : ℕ) (d : β) :
    l.getD k d = ((l.drop k).take 1).headD d := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.getD_cons_succ, List.drop_succ_cons]
      exact ih k

/-- **List entries with a default are raw polynomial-time.** For every $d \in \beta$, the map
sending a list $l$ and a position $k$ to the entry of $l$ at $k$, or to $d$ when $k$ is out of
range, is raw polynomial-time.

Source: derived here. -/
theorem raw_getD (d : β) : PolyRaw (fun p : List β × ℕ => p.1.getD p.2 d) :=
  (pcomp PolyRaw.dropTakeOne (raw_headD d)).congr fun _ => (getD_eq_headD _ _ _).symm

end Ops

private theorem raw_gcdStep : PolyRaw gcdStep :=
  (PolyRaw.ite (pcomp (PolyRaw.snd (α := ℕ) (β := ℕ)) raw_natEqZero) PolyRaw.id
    (PolyRaw.pair PolyRaw.snd raw_natMod)).congr fun s => by
      by_cases h : s.2 = 0 <;> simp [gcdStep, h]

-- The Euclid steps as a fold over a list of bits.
private theorem raw_gcdFold :
    PolyRaw (fun p : (ℕ × ℕ) × List Bool => p.2.foldl (fun c a => gcdStep (c, a).1) p.1) := by
  refine PolyRaw.foldl (pcomp PolyRaw.fst raw_gcdStep) (Polynomial.C 3 * Polynomial.X +
    Polynomial.C 1) fun c l => ?_
  simp only
  rw [foldl_const_eq_iterate]
  obtain ⟨h1, h2⟩ := iterate_gcdStep_le l.length c
  have s1 := Nat.size_le_size h1
  have s2 := Nat.size_le_size h2
  have sm := size_max_le c.1 c.2
  have hc := BinaryNatEncoding.bitEncode_pair_nat_length c
  rw [BinaryNatEncoding.bitEncode_pair_nat_length, PolyRaw.encode_pair c l, List.length_append,
    length_delimit, hc]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- **The greatest common divisor is raw polynomial-time.** The map $(a, b) \mapsto \gcd(a, b)$
on pairs of natural numbers in binary is computed on encodings by a polynomial-time map of bit
strings.

Source: derived here. -/
theorem polyRaw_natGcd : PolyRaw (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hmax : PolyRaw (fun p : ℕ × ℕ => max p.1 p.2) :=
    (PolyRaw.ite raw_natLe PolyRaw.snd PolyRaw.fst).congr fun p => by
      by_cases h : p.1 ≤ p.2 <;> simp [max_def, h]
  have hmin : PolyRaw (fun p : ℕ × ℕ => min p.1 p.2) :=
    (PolyRaw.ite raw_natLe PolyRaw.fst PolyRaw.snd).congr fun p => by
      by_cases h : p.1 ≤ p.2 <;> simp [min_def, h]
  have ha : PolyRaw (fun p : ℕ × ℕ => Computability.encodeNat p.1) := pcomp PolyRaw.fst polyRaw_bits
  have hb : PolyRaw (fun p : ℕ × ℕ => Computability.encodeNat p.2) := pcomp PolyRaw.snd polyRaw_bits
  have hl : PolyRaw (fun p : ℕ × ℕ => Computability.encodeNat p.1 ++ Computability.encodeNat p.1 ++
      Computability.encodeNat p.2 ++ Computability.encodeNat p.2) :=
    PolyRaw.append (PolyRaw.append (PolyRaw.append ha ha) hb) hb
  refine (pcomp (pcomp (PolyRaw.pair (PolyRaw.pair hmax hmin) hl) raw_gcdFold)
    PolyRaw.fst).congr fun p => ?_
  simp only
  rw [foldl_const_eq_iterate]
  have hx : max p.1 p.2 < 2 ^ (p.1.size + p.2.size) := by
    rcases le_total p.1 p.2 with h | h
    · rw [max_eq_right h]
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [max_eq_left h]
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [iterate_gcdStep_eq (min_le_max) hx
    (by simp only [List.length_append, BinaryNatEncoding.length_encodeNat]; omega)]
  rcases le_total p.1 p.2 with h | h
  · simp [max_eq_right h, min_eq_left h, Nat.gcd_comm]
  · simp [max_eq_left h, min_eq_right h]

/-- **The greatest common divisor is polynomial-time.** The map $(a, b) \mapsto \gcd(a, b)$ on
pairs of natural numbers is polynomial-time computable for the binary encodings.

Source: derived here. -/
theorem isPolyTime_natGcd : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) :=
  polyRaw_natGcd.isPolyTime

end Cslib.Complexity.PolynomialEncoding.BinaryNatGcd

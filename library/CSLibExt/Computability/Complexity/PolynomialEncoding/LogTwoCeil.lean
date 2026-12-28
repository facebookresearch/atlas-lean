/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import MathlibExt.NumberTheory.LogTwoSeparation
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Computing $\lceil M \ln 2 \rceil$ in polynomial time

For a natural number $M \ge 1$, the ceiling $\lceil M \ln 2 \rceil$ equals
$\lfloor M N_t / D_t \rfloor + 1$, where $N_t / D_t = \sum_{i < t} 2^{-(i+1)} / (i + 1)$ is a
partial sum of the series $\ln 2 = \sum_{i \ge 1} 1/(i \, 2^i)$ with
$t = 1000 (M + 2)^3 + M + 1$ terms. The partial sum is within $2^{-t}$ of $\ln 2$, and the
effective separation of $M \ln 2$ from the integers in
`MathlibExt/NumberTheory/LogTwoSeparation.lean` shows that this precision determines the floor.
Since $t$ is polynomial in $M$, the ceiling is computed in polynomial time from a value $M$ that
is polynomially bounded in the input length.

This module also records raw polynomial-time closure under binary addition, multiplication and
division of natural numbers and under evaluation of a fixed polynomial with natural-number
coefficients.

Source: derived here, from the series $-\ln(1 - x) = \sum_{i \ge 1} x^i / i$ at $x = 1/2$.

## Main results

* `Cslib.Complexity.PolynomialEncoding.ceil_mul_log_two_eq`: the formula for the ceiling.
* `Cslib.Complexity.PolynomialEncoding.PolyRaw.ceil_mul_log_two`: the ceiling of $g(a) \ln 2$
  is raw polynomial-time when $g$ is and $1 \le g(a)$ is polynomially bounded in the input length.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open MetaMathlibExt.TM2Composition (eval_mono)

set_option autoImplicit false

variable {α : Type} [BitstringEncoding α]

/-! ### Binary arithmetic and polynomial evaluation -/

namespace PolyRaw

/-- **Sums of raw polynomial-time maps to natural numbers.** If $f, g : \alpha \to \mathbb{N}$ are
raw polynomial-time, then so is $a \mapsto f(a) + g(a)$. -/
theorem natAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a + g a) :=
  comp (pair hf hg) BinaryNatArith.natAdd_raw

/-- **Products of raw polynomial-time maps to natural numbers.** If $f, g : \alpha \to \mathbb{N}$
are raw polynomial-time, then so is $a \mapsto f(a) \cdot g(a)$. -/
theorem natMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a * g a) :=
  comp (pair hf hg) BinaryNatArith.natMul_raw

/-- **Quotients of raw polynomial-time maps to natural numbers.** If $f, g : \alpha \to \mathbb{N}$
are raw polynomial-time, then so is $a \mapsto \lfloor f(a) / g(a) \rfloor$, which is $0$ when $g(a)
= 0$. -/
theorem natDiv {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a / g a) :=
  comp (pair hf hg) BinaryNatArith.natDiv_raw

/-- **The middle projection of a triple is raw polynomial-time.** The map $(b, c, d) \mapsto c$ is
raw polynomial-time. -/
theorem snd_fst {β γ δ : Type} [BitstringEncoding β] [BitstringEncoding γ] [BitstringEncoding δ] :
    PolyRaw (fun p : β × γ × δ => p.2.1) :=
  comp snd fst

/-- **The last projection of a triple is raw polynomial-time.** The map $(b, c, d) \mapsto d$ is raw
polynomial-time. -/
theorem snd_snd {β γ δ : Type} [BitstringEncoding β] [BitstringEncoding γ] [BitstringEncoding δ] :
    PolyRaw (fun p : β × γ × δ => p.2.2) :=
  comp snd snd

/-- **Truncated differences of raw polynomial-time maps to natural numbers.** If $f, g : \alpha \to
\mathbb{N}$ are raw polynomial-time, then so is $a \mapsto f(a) \mathbin{\dot -} g(a)$, which is $0$
when $f(a) \le g(a)$. -/
theorem natSub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a - g a) :=
  comp (pair hf hg) BinaryNatArith.natSub_raw

/-- **Evaluation of a fixed polynomial is raw polynomial-time.** For a polynomial $q$ with
natural-number coefficients and a raw polynomial-time map $g : \alpha \to \mathbb{N}$, the map
$a \mapsto q(g(a))$ is raw polynomial-time.

Source: derived here. -/
theorem polyEval (q : Polynomial ℕ) {g : α → ℕ} (hg : PolyRaw g) :
    PolyRaw (fun a => q.eval (g a)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact (natAdd hp hq).congr fun a => (Polynomial.eval_add).symm
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    induction n with
    | zero => simpa using const (α := α) c
    | succ n ih => exact (natMul ih hg).congr fun a => by ring

end PolyRaw

/-! ### Partial sums of the series for $\ln 2$ -/

/-- **One step of the partial sums for $\ln 2$.** For the series
$\ln 2 = \sum_{i \ge 1} 1/(i \, 2^i)$, the state $(2^i, N, D)$ with
$N / D = \sum_{l < i} 2^{-(l+1)}/(l+1)$ becomes the state for $i + 1$, with the term of index $i$
added over the denominator $D (i + 1) 2^{i+1}$. -/
def lnTwoStep (st : ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  (2 * st.1, st.2.1 * ((i + 1) * (2 * st.1)) + st.2.2, st.2.2 * ((i + 1) * (2 * st.1)))

/-- **The partial sums for $\ln 2$.** The state $(2^t, N_t, D_t)$ reached from $(1, 0, 1)$ after
$t$ steps of the partial-sum recurrence, with $N_t / D_t = \sum_{i < t} 2^{-(i+1)}/(i+1)$. -/
def lnTwoApprox (t : ℕ) : ℕ × ℕ × ℕ := (List.range t).foldl lnTwoStep (1, 0, 1)

/-- **The state after $t$ steps**: $(2^t, N_t, D_t)$ with $D_t > 0$ and
$N_t / D_t = \sum_{i < t} 2^{-(i+1)}/(i+1)$. -/
theorem lnTwoApprox_spec (t : ℕ) :
    (lnTwoApprox t).1 = 2 ^ t ∧ 0 < (lnTwoApprox t).2.2 ∧
      ((lnTwoApprox t).2.1 : ℝ) / (lnTwoApprox t).2.2 =
        ∑ i ∈ Finset.range t, (1 / 2 : ℝ) ^ (i + 1) / (i + 1) := by
  induction t with
  | zero => simp [lnTwoApprox]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hstep : lnTwoApprox (t + 1) = lnTwoStep (lnTwoApprox t) t := by
      simp only [lnTwoApprox, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    rw [hstep]
    set st := lnTwoApprox t
    have hP : 0 < st.1 := by rw [h1]; positivity
    refine ⟨by simp only [lnTwoStep, h1, pow_succ]; ring, ?_, ?_⟩
    · simp only [lnTwoStep]
      positivity
    · rw [Finset.sum_range_succ, ← h3]
      simp only [lnTwoStep, h1]
      push_cast
      have hD : (0 : ℝ) < st.2.2 := by exact_mod_cast h2
      rw [one_div_pow]
      field_simp
      ring

/-- **Error of the partial sums**: $\left|\sum_{i < t} 2^{-(i+1)}/(i+1) - \ln 2\right| \le 2^{-t}$.
-/
theorem abs_sum_sub_log_two_le (t : ℕ) :
    |∑ i ∈ Finset.range t, (1 / 2 : ℝ) ^ (i + 1) / (i + 1) - Real.log 2| ≤ (1 / 2) ^ t := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num) t
  rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← sub_eq_add_neg] at h
  have he : (1 / 2 : ℝ) ^ (t + 1) / (1 - 1 / 2) = (1 / 2) ^ t := by rw [pow_succ]; ring
  rwa [he] at h

/-- **Precision for $\lceil M \ln 2 \rceil$.** The number $t = 1000 (M + 2)^3 + M + 1$ of terms of
the partial sum for $\ln 2$ used to compute $\lceil M \ln 2 \rceil$. -/
def logTwoBits (M : ℕ) : ℕ := 1000 * (M + 2) ^ 3 + M + 1

/-- **The ceiling of $M \ln 2$ from a partial sum.** For a natural number $M \ge 1$, with
$(2^t, N, D)$ the state after $t = 1000 (M + 2)^3 + M + 1$ steps,
$\lceil M \ln 2 \rceil = \lfloor M N / D \rfloor + 1$.

Source: derived here. -/
theorem ceil_mul_log_two_eq (M : ℕ) (hM : 1 ≤ M) :
    ⌈(M : ℝ) * Real.log 2⌉₊ =
      M * (lnTwoApprox (logTwoBits M)).2.1 / (lnTwoApprox (logTwoBits M)).2.2 + 1 := by
  obtain ⟨-, hD, hS⟩ := lnTwoApprox_spec (logTwoBits M)
  set N := (lnTwoApprox (logTwoBits M)).2.1
  set D := (lnTwoApprox (logTwoBits M)).2.2
  set S := ∑ i ∈ Finset.range (logTwoBits M), (1 / 2 : ℝ) ^ (i + 1) / (i + 1)
  set x := (M : ℝ) * Real.log 2 with hx
  have hy : ((M * N : ℕ) : ℝ) / D = M * S := by rw [Nat.cast_mul, mul_div_assoc, hS]
  have herr : |x - M * S| ≤ M * (1 / 2) ^ logTwoBits M := by
    rw [hx, ← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_sum_sub_log_two_le _) (Nat.cast_nonneg _)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ (1000 * (M + 2) ^ 3) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hE]; positivity
  have hsmall : M * (1 / 2 : ℝ) ^ logTwoBits M < 1 / E := by
    have hM2 : (M : ℝ) < 2 ^ (M + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := M)).trans
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hsplit : (1 / 2 : ℝ) ^ logTwoBits M = 1 / E * (1 / 2 ^ (M + 1)) := by
      rw [logTwoBits, hE, show 1000 * (M + 2) ^ 3 + M + 1 = 1000 * (M + 2) ^ 3 + (M + 1) by ring,
        pow_add, one_div_pow, one_div_pow]
    rw [hsplit]
    have h2pos : (0 : ℝ) < 2 ^ (M + 1) := by positivity
    have : (M : ℝ) * (1 / 2 ^ (M + 1)) < 1 := by
      rw [mul_one_div, div_lt_one h2pos]; exact hM2
    have hE1 : 0 < 1 / E := by positivity
    nlinarith
  have hclose := lt_of_le_of_lt herr hsmall
  set j0 := ⌊x⌋₊ with hj0
  have hx0 : 0 ≤ x := by positivity
  have hj0le : (j0 : ℝ) ≤ x := Nat.floor_le hx0
  have hj0lt : x < j0 + 1 := Nat.lt_floor_add_one x
  have hxM : x < M := by
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [hx]; nlinarith
  have hj0M : j0 < M := by exact_mod_cast hj0le.trans_lt hxM
  have hs0 := LogTwoSeparation.one_div_two_pow_le_abs_mul_log_two_sub M j0 hM (by omega)
  have hs1 := LogTwoSeparation.one_div_two_pow_le_abs_mul_log_two_sub M (j0 + 1) hM (by omega)
  rw [← hE, ← hx] at hs0 hs1
  rw [abs_of_nonneg (by linarith)] at hs0
  push_cast at hs1
  rw [abs_of_neg (by linarith)] at hs1
  rw [abs_lt] at hclose
  have hfloor : M * N / D = j0 := by
    rw [← (Nat.floor_div_eq_div (M * N) D : ⌊((M * N : ℕ) : ℝ) / (D : ℝ)⌋₊ = _), hy]
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  have hceil : ⌈x⌉₊ = j0 + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith
  rw [hceil, hfloor]

/-! ### Polynomial time -/

/-- **Bit length of a product.** For all natural numbers $a$ and $b$, the bit length of $a b$ is
at most the sum of the bit lengths of $a$ and $b$.

Source: derived here. -/
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by norm_num)
    (le_max_left a.size b.size))
  have hb := (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by norm_num)
    (le_max_right a.size b.size))
  omega

private theorem size_two : (2 : ℕ).size ≤ 2 := Nat.size_le.mpr (by norm_num)

private theorem size_one : (1 : ℕ).size ≤ 1 := Nat.size_le.mpr (by norm_num)

-- One step: the power grows by at most two bits, the fraction by at most `size i + size P + 5`.
private theorem lnTwoStep_size (st : ℕ × ℕ × ℕ) (i : ℕ) :
    (lnTwoStep st i).1.size ≤ st.1.size + 2 ∧
      max (lnTwoStep st i).2.1.size (lnTwoStep st i).2.2.size ≤
        max st.2.1.size st.2.2.size + i.size + st.1.size + 5 := by
  obtain ⟨P, N, D⟩ := st
  simp only [lnTwoStep]
  have h2P := size_mul_le 2 P
  have hi1 := size_add_le i 1
  have hd := size_mul_le (i + 1) (2 * P)
  have hNd := size_mul_le N ((i + 1) * (2 * P))
  have hDd := size_mul_le D ((i + 1) * (2 * P))
  have hadd := size_add_le (N * ((i + 1) * (2 * P))) D
  have := size_two
  have := size_one
  constructor <;> omega

private theorem lnTwoFold_size (l : List ℕ) (st : ℕ × ℕ × ℕ) :
    (l.foldl lnTwoStep st).1.size ≤ st.1.size + 2 * l.length ∧
      max (l.foldl lnTwoStep st).2.1.size (l.foldl lnTwoStep st).2.2.size ≤
        max st.2.1.size st.2.2.size + (l.map Nat.size).sum +
          l.length * (st.1.size + 2 * l.length + 5) := by
  induction l generalizing st with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hA, hS⟩ := lnTwoStep_size st i
    obtain ⟨hA', hS'⟩ := ih (lnTwoStep st i)
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    have hmul : l.length * ((lnTwoStep st i).1.size + 2 * l.length + 5) ≤
        l.length * (st.1.size + 2 * l.length + 7) :=
      Nat.mul_le_mul_left _ (by omega)
    constructor
    · omega
    · have e : (l.length + 1) * (st.1.size + 2 * (l.length + 1) + 5) =
          l.length * (st.1.size + 2 * l.length + 7) + (st.1.size + 2 * l.length + 7) := by ring
      rw [e]
      omega

private theorem length_encode_nat3 (st : ℕ × ℕ × ℕ) :
    (bitEncode st).length = 2 * st.1.size + 1 + (2 * st.2.1.size + 1 + st.2.2.size) := by
  obtain ⟨P, N, D⟩ := st
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode]

private theorem length_encode_natList (l : List ℕ) :
    (bitEncode l).length = 2 * (l.map Nat.size).sum + l.length := by
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons i l ih =>
    simp only [PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, ih, List.map_cons, List.sum_cons, List.length_cons]
    ring

-- Each addition grows the accumulator by at most the bit length of the summand plus one.
theorem PolyRaw.listSumNat : PolyRaw (fun l : List ℕ => l.sum) := by
  have bound (l : List ℕ) (c : ℕ) :
      (l.foldl (· + ·) c).size ≤ c.size + (l.map Nat.size).sum + l.length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
      have := size_add_le c a
      exact (ih (c + a)).trans (by omega)
  have h := PolyRaw.foldl (f := fun p : ℕ × ℕ => p.1 + p.2)
    (PolyRaw.natAdd PolyRaw.fst PolyRaw.snd) Polynomial.X fun c l => by
      simp only [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode, length_encode_natList]
      exact (bound l c).trans (by omega)
  exact ((PolyRaw.pair (PolyRaw.const 0) PolyRaw.id).comp h).congr fun l => by
    rw [List.sum_eq_foldl]

private theorem lnTwoFold_length (st : ℕ × ℕ × ℕ) (l : List ℕ) :
    (bitEncode (l.foldl (fun c a => lnTwoStep (c, a).1 (c, a).2) st)).length ≤
      (Polynomial.C 9 * Polynomial.X ^ 2 + Polynomial.C 27 * Polynomial.X + Polynomial.C 2).eval
        (bitEncode (st, l)).length := by
  have hfold : (l.foldl (fun c a => lnTwoStep (c, a).1 (c, a).2) st) = l.foldl lnTwoStep st :=
    rfl
  rw [hfold, length_encode_nat3, PolyRaw.encode_pair, List.length_append, length_delimit,
    length_encode_nat3, length_encode_natList]
  obtain ⟨hA, hS⟩ := lnTwoFold_size l st
  set E := 2 * (2 * st.1.size + 1 + (2 * st.2.1.size + 1 + st.2.2.size)) + 1 +
    (2 * (l.map Nat.size).sum + l.length)
  have hLE : l.length ≤ E := by omega
  have hAE : st.1.size ≤ E := by omega
  have hmul : l.length * (st.1.size + 2 * l.length + 5) ≤ E * (3 * E + 5) :=
    Nat.mul_le_mul hLE (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hsq : E * (3 * E + 5) = 3 * E ^ 2 + 5 * E := by ring
  omega

/-- **The partial sums for $\ln 2$ are raw polynomial-time** in a polynomially bounded number of
terms. If $t : \alpha \to \mathbb{N}$ is raw polynomial-time with $t(a) \le r(|e(a)|)$ for a
polynomial $r$, then $a \mapsto (2^{t(a)}, N_{t(a)}, D_{t(a)})$ is raw polynomial-time.

Source: derived here. -/
theorem PolyRaw.lnTwoApprox {t : α → ℕ} (ht : PolyRaw t) (r : Polynomial ℕ)
    (hr : ∀ a, t a ≤ r.eval (bitEncode a).length) :
    PolyRaw (fun a => lnTwoApprox (t a)) := by
  have hfst : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hN : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.1) :=
    PolyRaw.comp (f := fun p : (ℕ × ℕ × ℕ) × ℕ => p.1) PolyRaw.fst PolyRaw.snd_fst
  have hD : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.2) :=
    PolyRaw.comp (f := fun p : (ℕ × ℕ × ℕ) × ℕ => p.1) PolyRaw.fst PolyRaw.snd_snd
  have hi : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.2) := PolyRaw.snd
  have h2P : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => 2 * p.1.1) :=
    PolyRaw.natMul (PolyRaw.const 2) hfst
  have hd : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => (p.2 + 1) * (2 * p.1.1)) :=
    PolyRaw.natMul (PolyRaw.natAdd hi (PolyRaw.const 1)) h2P
  have hf : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => lnTwoStep p.1 p.2) :=
    PolyRaw.pair h2P (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natMul hN hd) hD)
      (PolyRaw.natMul hD hd))
  have hfold := PolyRaw.foldl hf _ lnTwoFold_length
  exact (PolyRaw.comp (f := fun a => (((1, 0, 1) : ℕ × ℕ × ℕ), List.range (t a)))
    (PolyRaw.pair (PolyRaw.const (1, 0, 1)) (PolyRaw.range ht r hr)) hfold).congr fun _ => rfl

/-- **The ceiling of $g(a) \ln 2$ is raw polynomial-time.** Let $g : \alpha \to \mathbb{N}$ be raw
polynomial-time with $1 \le g(a) \le r(|e(a)|)$ for a polynomial $r$, where $e$ is the canonical
bitstring encoding. Then $a \mapsto \lceil g(a) \ln 2 \rceil$ is raw polynomial-time.

Source: derived here. -/
theorem PolyRaw.ceil_mul_log_two {g : α → ℕ} (hg : PolyRaw g) (r : Polynomial ℕ)
    (hr : ∀ a, g a ≤ r.eval (bitEncode a).length) (h1 : ∀ a, 1 ≤ g a) :
    PolyRaw (fun a => ⌈(g a : ℝ) * Real.log 2⌉₊) := by
  let tP : Polynomial ℕ :=
    Polynomial.C 1000 * (Polynomial.X + Polynomial.C 2) ^ 3 + Polynomial.X + Polynomial.C 1
  have htP : ∀ M, tP.eval M = logTwoBits M := by
    intro M
    simp [tP, logTwoBits]
  have ht : PolyRaw (fun a => logTwoBits (g a)) :=
    (PolyRaw.polyEval tP hg).congr fun a => htP (g a)
  have htr : ∀ a, logTwoBits (g a) ≤ (tP.comp r).eval (bitEncode a).length := by
    intro a
    rw [Polynomial.eval_comp, ← htP]
    exact eval_mono tP (hr a)
  have hap := PolyRaw.lnTwoApprox ht _ htr
  have hN0 : PolyRaw (fun st : ℕ × ℕ × ℕ => st.2.1) := PolyRaw.snd_fst
  have hD0 : PolyRaw (fun st : ℕ × ℕ × ℕ => st.2.2) := PolyRaw.snd_snd
  have hN := PolyRaw.comp hap hN0
  have hD := PolyRaw.comp hap hD0
  refine (PolyRaw.comp (PolyRaw.natDiv (PolyRaw.natMul hg hN) hD) PolyRaw.succ).congr
    fun a => ?_
  exact (ceil_mul_log_two_eq (g a) (h1 a)).symm

end Cslib.Complexity.PolynomialEncoding

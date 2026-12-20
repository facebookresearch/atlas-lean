/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
public import CSLibExt.Computability.Complexity.PolyTimeKit.Loop
public import Mathlib.Data.Nat.Sqrt
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The polynomial-time kit: subtraction, division, square roots, powers of two and shifts

Closure lemmas for `MetaMathlibExt.ComplexityTheory.IsPolyTime` of truncated subtraction, the
predecessor, division, the integer square root, powers of two with a polynomially bounded
exponent, binary shifts, `max` and the number of binary digits `Nat.size`, on natural numbers in
Mathlib's binary encoding (`Computability.encodeNat`, least significant bit first), and of
branching on a decidable proposition whose indicator is polynomial-time (`polyIfProp`). It also
bounds the number of binary digits of sums and products.

The operations are bounded loops (`polyIterate`) over the bits, whose states stay polynomially
bounded:

* subtraction is the schoolbook method with a borrow, least significant bit first;
* division is binary long division, which halves a shifted copy of the divisor at each step;
* the square root is the digit-by-digit method, which computes
  $\lfloor\sqrt{\lfloor n / 4^i \rfloor}\rfloor$ for $i$ from $\mathrm{size}(n)$ down to $0$;
* $2^k$ doubles $1$ exactly $k$ times, and $\lfloor n / 2^k \rfloor$ halves $n$ at most
  $\mathrm{size}(n)$ times.

See D. E. Knuth, *The Art of Computer Programming, Vol. 2: Seminumerical Algorithms*, 3rd ed.,
Addison-Wesley, 1997, §4.3.1, for the classical algorithms.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- **Branching on a decidable proposition.** Let $\alpha$ be a polynomial-time decodable type and
$P$ a decidable predicate on $\alpha$ whose indicator, the map sending $a$ to true when $P(a)$ holds
and to false otherwise, is polynomial-time computable. If $f, g : \alpha \to \beta$ are
polynomial-time computable, then so is the map sending $a$ to $f(a)$ when $P(a)$ holds and to $g(a)$
otherwise. -/
theorem polyIfProp [Decodable α] {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : IsPolyTime fun a => decide (P a)) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => if P a then f a else g a := by
  simpa only [decide_eq_true_eq] using polyIf hP hf hg

/-! ### Sizes of sums and products -/

/-- **Size of a sum.** $\mathrm{size}(m + n) \le \max(\mathrm{size}(m), \mathrm{size}(n)) + 1$. -/
theorem size_add_le (m n : ℕ) : (m + n).size ≤ max m.size n.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have hm := (Nat.size_le).mp (le_max_left m.size n.size)
  have hn := (Nat.size_le).mp (le_max_right m.size n.size)
  omega

-- $\mathrm{size}(m n) \le \mathrm{size}(m) + \mathrm{size}(n)$.
private theorem size_mul_le (m n : ℕ) : (m * n).size ≤ m.size + n.size := by
  rw [Nat.size_le, pow_add]
  have hm := (Nat.size_le).mp (le_refl m.size)
  have hn := (Nat.size_le).mp (le_refl n.size)
  calc m * n ≤ m * (2 ^ n.size - 1) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ m.size * 2 ^ n.size := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · calc m * (2 ^ n.size - 1) < m * 2 ^ n.size :=
              Nat.mul_lt_mul_of_pos_left (by have := Nat.one_le_two_pow (n := n.size); omega) hm0
          _ ≤ 2 ^ m.size * 2 ^ n.size := Nat.mul_le_mul_right _ hm.le

/-! ### Maximum and number of digits -/

/-- **The maximum is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is
$a \mapsto \max(f(a), g(a))$. -/
theorem polyMaxNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => max (f a) (g a) := by
  convert polyIf (polyLeNat hf hg) hg hf using 2 with a
  simp [max_def]

/-- **The number of binary digits is polynomial-time.** If $f : \alpha \to \mathbb{N}$ is
polynomial-time computable, then so is $a \mapsto \mathrm{size}(f(a))$, where $\mathrm{size}(n)$ is
the number of binary digits of $n$, the least $k$ with $n < 2^k$. -/
theorem polySizeNat {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).size :=
  IsPolyTime.comp (g := Nat.size) hf (polyEncoded polyLengthBinary fun n => by
    simp only [BinaryNatEncoding.length_bitEncode]
    rfl)

/-! ### Subtraction -/

-- One step of schoolbook subtraction with a borrow, least significant bit first. The state holds
-- the unread parts of the two numbers, the borrow, the place value and the difference so far;
-- the context in the first component is ignored.
private def subStep (t : ℕ × ℕ × ℕ × Bool × ℕ × ℕ) : ℕ × ℕ × Bool × ℕ × ℕ :=
  (t.2.1 / 2, t.2.2.1 / 2,
    decide (t.2.1 % 2 < t.2.2.1 % 2 + if t.2.2.2.1 then 1 else 0),
    t.2.2.2.2.1 + t.2.2.2.2.1,
    t.2.2.2.2.2 + if decide ((t.2.1 % 2 + t.2.2.1 % 2 + if t.2.2.2.1 then 1 else 0) % 2 = 1)
      then t.2.2.2.2.1 else 0)

private theorem poly_subStep : IsPolyTime subStep := by
  have hx : IsPolyTime fun t : ℕ × ℕ × ℕ × Bool × ℕ × ℕ => t.2.1 := polyFst (polySnd isPolyTime_id)
  have hy : IsPolyTime fun t : ℕ × ℕ × ℕ × Bool × ℕ × ℕ => t.2.2.1 :=
    polyFst (polySnd (polySnd isPolyTime_id))
  have hc : IsPolyTime fun t : ℕ × ℕ × ℕ × Bool × ℕ × ℕ => t.2.2.2.1 :=
    polyFst (polySnd (polySnd (polySnd isPolyTime_id)))
  have hp : IsPolyTime fun t : ℕ × ℕ × ℕ × Bool × ℕ × ℕ => t.2.2.2.2.1 :=
    polyFst (polySnd (polySnd (polySnd (polySnd isPolyTime_id))))
  have hv : IsPolyTime fun t : ℕ × ℕ × ℕ × Bool × ℕ × ℕ => t.2.2.2.2.2 :=
    polySnd (polySnd (polySnd (polySnd (polySnd isPolyTime_id))))
  have hcb : IsPolyTime fun t : ℕ × ℕ × ℕ × Bool × ℕ × ℕ => (if t.2.2.2.1 then 1 else 0 : ℕ) :=
    polyIf hc (isPolyTime_const 1) (isPolyTime_const 0)
  exact polyProd (polyDiv2Nat hx) (polyProd (polyDiv2Nat hy)
    (polyProd (polyLtNat (polyMod2Nat hx) (polyAddNat (polyMod2Nat hy) hcb))
      (polyProd (polyAddNat hp hp) (polyAddNat hv (polyIf (polyEqNat (polyMod2Nat
        (polyAddNat (polyAddNat (polyMod2Nat hx) (polyMod2Nat hy)) hcb)) (isPolyTime_const 1))
        hp (isPolyTime_const 0))))))

-- One bit of the borrow recurrence, on the low parts `A, B < P` and the next bits `x, y`.
private theorem sub_bit (A B P x y : ℕ) (hA : A < P) (hB : B < P) (hx : x < 2) (hy : y < 2) :
    decide (x < y + if decide (A < B) then 1 else 0) = decide (A + P * x < B + P * y) ∧
    ((if B ≤ A then A - B else P + A - B) +
        if decide ((x + y + if decide (A < B) then 1 else 0) % 2 = 1) then P else 0) =
      if B + P * y ≤ A + P * x then A + P * x - (B + P * y)
      else P + P + (A + P * x) - (B + P * y) := by
  interval_cases x <;> interval_cases y <;> by_cases h : A < B <;> simp [h] <;> split_ifs <;>
    omega

private theorem subStep_iter (c a b : ℕ) : ∀ j : ℕ,
    (fun s => subStep (c, s))^[j] (a, b, false, 1, 0) =
      (a / 2 ^ j, b / 2 ^ j, decide (a % 2 ^ j < b % 2 ^ j), 2 ^ j,
        if b % 2 ^ j ≤ a % 2 ^ j then a % 2 ^ j - b % 2 ^ j else 2 ^ j + a % 2 ^ j - b % 2 ^ j)
  | 0 => by simp [Nat.mod_one]
  | j + 1 => by
    rw [Function.iterate_succ_apply', subStep_iter c a b j]
    have ha : a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * (a / 2 ^ j % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hb : b % 2 ^ (j + 1) = b % 2 ^ j + 2 ^ j * (b / 2 ^ j % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hda : a / 2 ^ (j + 1) = a / 2 ^ j / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have hdb : b / 2 ^ (j + 1) = b / 2 ^ j / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    obtain ⟨h1, h2⟩ := sub_bit (a % 2 ^ j) (b % 2 ^ j) (2 ^ j) (a / 2 ^ j % 2) (b / 2 ^ j % 2)
      (Nat.mod_lt _ (Nat.two_pow_pos j)) (Nat.mod_lt _ (Nat.two_pow_pos j))
      (Nat.mod_lt _ two_pos) (Nat.mod_lt _ two_pos)
    rw [ha, hb, hda, hdb, hp]
    simp only [subStep, Prod.mk.injEq, true_and]
    exact ⟨h1, h2⟩

private theorem polySubNat_pair : IsPolyTime fun p : ℕ × ℕ => p.1 - p.2 := by
  have hloop := polyIterate (ι := ℕ × ℕ) (γ := ℕ) (σ := ℕ × ℕ × Bool × ℕ × ℕ)
    (ctx := fun _ => 0) (init := fun p => (p.1, p.2, false, 1, 0))
    (k := fun p => p.1.size + p.2.size) (step := subStep) (isPolyTime_const 0)
    (polyProd (polyFst isPolyTime_id) (polyProd (polySnd isPolyTime_id)
      (polyProd (isPolyTime_const false) (polyProd (isPolyTime_const 1) (isPolyTime_const 0)))))
    (polyAddNat (polySizeNat (polyFst isPolyTime_id)) (polySizeNat (polySnd isPolyTime_id)))
    poly_subStep
    Polynomial.X (fun p => by
      simp only [Polynomial.eval_X, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega)
    (Polynomial.C 5 * Polynomial.X + Polynomial.C 9) (fun p j hj => by
      have hj' : j ≤ p.1.size + p.2.size := hj
      change (bitEncode ((fun s => subStep (0, s))^[j] (p.1, p.2, false, 1, 0))).length ≤ _
      rw [subStep_iter]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, length_bitEncode_bool]
      have h1 := Nat.size_le_size (Nat.div_le_self p.1 (2 ^ j))
      have h2 := Nat.size_le_size (Nat.div_le_self p.2 (2 ^ j))
      have h3 : (2 ^ j).size = j + 1 := Nat.size_pow
      have h4 : (if p.2 % 2 ^ j ≤ p.1 % 2 ^ j then p.1 % 2 ^ j - p.2 % 2 ^ j
          else 2 ^ j + p.1 % 2 ^ j - p.2 % 2 ^ j).size ≤ j + 1 := by
        rw [Nat.size_le, pow_succ]
        have := Nat.mod_lt p.1 (Nat.two_pow_pos j)
        split_ifs <;> omega
      omega)
  have h := polyIf (polyLeNat (polySnd isPolyTime_id) (polyFst isPolyTime_id))
    (polySnd (polySnd (polySnd (polySnd hloop)))) (isPolyTime_const (0 : ℕ))
  convert h using 2 with p
  simp only [id_eq]
  rw [subStep_iter]
  have ha : p.1 % 2 ^ (p.1.size + p.2.size) = p.1 :=
    Nat.mod_eq_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  have hb : p.2 % 2 ^ (p.1.size + p.2.size) = p.2 :=
    Nat.mod_eq_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  rw [ha, hb]
  by_cases h : p.2 ≤ p.1
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- **Truncated subtraction is polynomial-time.** Let $\alpha$ be a polynomial-time decodable
type. If $f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is
$a \mapsto f(a) \mathbin{\dot-} g(a) = \max(f(a) - g(a), 0)$. -/
theorem polySubNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a - g a :=
  IsPolyTime.comp (g := fun p : ℕ × ℕ => p.1 - p.2) (polyProd hf hg) polySubNat_pair

/-- **The predecessor is polynomial-time.** If $f : \alpha \to \mathbb{N}$ is polynomial-time
computable, then so is $a \mapsto f(a) \mathbin{\dot-} 1$. -/
theorem polyPredNat {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime fun a => f a - 1 :=
  IsPolyTime.comp (g := fun n : ℕ => n - 1) hf (polySubNat isPolyTime_id (isPolyTime_const 1))

/-! ### Powers of two and shifts -/

private theorem iterate_double (c j : ℕ) : (fun s : ℕ => (c, s).2 + (c, s).2)^[j] 1 = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    change 2 ^ j + 2 ^ j = 2 ^ j * 2
    omega

/-- **Powers of two with a bounded exponent are polynomial-time.** Let $\alpha$ be a
polynomial-time decodable type with canonical encoding $e$, let $k : \alpha \to \mathbb{N}$ be
polynomial-time computable, and let $p$ be a polynomial with natural coefficients such that
$k(a) \le p(|e(a)|)$ for every $a$. Then $a \mapsto 2^{k(a)}$ is polynomial-time computable. -/
theorem polyPow2Nat [Decodable α] {k : α → ℕ} (hk : IsPolyTime k) (p : Polynomial ℕ)
    (hb : ∀ a, k a ≤ p.eval (bitEncode a).length) : IsPolyTime fun a => 2 ^ k a := by
  have h := polyIterate (ι := α) (γ := ℕ) (σ := ℕ) (ctx := fun _ => 0) (init := fun _ => 1)
    (k := k) (step := fun t => t.2 + t.2) (isPolyTime_const 0) (isPolyTime_const 1) hk
    (polyAddNat (polySnd isPolyTime_id) (polySnd isPolyTime_id)) p hb (p + 1) (fun a j hj => by
      rw [iterate_double, BinaryNatEncoding.length_bitEncode, Nat.size_pow, Polynomial.eval_add,
        Polynomial.eval_one]
      have := hb a
      omega)
  convert h using 2 with a
  exact (iterate_double 0 (k a)).symm

-- Let $\alpha$ be a polynomial-time decodable type with canonical encoding $e$, let $f, k : \alpha
-- \to \mathbb{N}$ be polynomial-time computable, and let $p$ be a polynomial with natural
-- coefficients such that $k(a) \le p(|e(a)|)$ for every $a$. Then $a \mapsto f(a) \cdot 2^{k(a)}$
-- is polynomial-time computable.
private theorem polyShiftLeftNat [Decodable α] {f k : α → ℕ} (hf : IsPolyTime f) (hk : IsPolyTime k)
    (p : Polynomial ℕ) (hb : ∀ a, k a ≤ p.eval (bitEncode a).length) :
    IsPolyTime fun a => f a * 2 ^ k a :=
  polyMulNat hf (polyPow2Nat hk p hb)

private theorem iterate_half (c n : ℕ) :
    ∀ j : ℕ, (fun s : ℕ => (c, s).2 / 2)^[j] n = n / 2 ^ j
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', iterate_half c n j, pow_succ, ← Nat.div_div_eq_div_mul]

-- Let $\alpha$ be a polynomial-time decodable type. If $f, k : \alpha \to \mathbb{N}$ are
-- polynomial-time computable, then so is $a \mapsto \lfloor f(a) / 2^{k(a)} \rfloor$. No bound on
-- $k$ is needed: the quotient is $0$ once $2^{k(a)} > f(a)$.
private theorem polyShiftRightNat [Decodable α] {f k : α → ℕ} (hf : IsPolyTime f)
    (hk : IsPolyTime k) :
    IsPolyTime fun a => f a / 2 ^ k a := by
  obtain ⟨q, hq⟩ := polyLengthBound hf
  have hs : ∀ a, (f a).size ≤ q.eval (bitEncode a).length := fun a =>
    (BinaryNatEncoding.length_bitEncode (f a)).symm.trans_le (hq a)
  have h := polyIterate (ι := α) (γ := ℕ) (σ := ℕ) (ctx := fun _ => 0) (init := f)
    (k := fun a => min (k a) (f a).size) (step := fun t => t.2 / 2) (isPolyTime_const 0) hf
    (polyMinNat hk (polySizeNat hf)) (polyDiv2Nat (polySnd isPolyTime_id)) q
    (fun a => (min_le_right _ _).trans (hs a)) q (fun a j _ => by
      rw [iterate_half, BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (hs a))
  convert h using 2 with a
  rw [iterate_half]
  rcases le_total (k a) (f a).size with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle, Nat.div_eq_of_lt (Nat.lt_size_self _), Nat.div_eq_of_lt
      ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos hle))]

/-! ### Division and remainder -/

-- One step of binary long division: halve the shifted divisor `D` and subtract it from the
-- remainder `r` when it fits, appending the quotient bit to `q`. The context is ignored.
private def divStep (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.2.1 / 2 ≤ t.2.2.2 then (t.2.1 / 2, 2 * t.2.2.1 + 1, t.2.2.2 - t.2.1 / 2)
  else (t.2.1 / 2, 2 * t.2.2.1, t.2.2.2)

private theorem poly_divStep : IsPolyTime divStep := by
  have hD : IsPolyTime fun t : ℕ × ℕ × ℕ × ℕ => t.2.1 / 2 :=
    polyDiv2Nat (polyFst (polySnd isPolyTime_id))
  have hq : IsPolyTime fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1 := polyFst (polySnd (polySnd isPolyTime_id))
  have hr : IsPolyTime fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2 := polySnd (polySnd (polySnd isPolyTime_id))
  have h2q : IsPolyTime fun t : ℕ × ℕ × ℕ × ℕ => 2 * t.2.2.1 := polyMulNat (isPolyTime_const 2) hq
  exact polyIfProp (polyLeNat hD hr)
    (polyProd hD (polyProd (polyAddNat h2q (isPolyTime_const 1)) (polySubNat hr hD)))
    (polyProd hD (polyProd h2q hr))

private theorem div_bit (n D : ℕ) (hD : 0 < D) :
    (if D ≤ n % (2 * D) then (D, 2 * (n / (2 * D)) + 1, n % (2 * D) - D)
      else (D, 2 * (n / (2 * D)), n % (2 * D))) = (D, n / D, n % D) := by
  have h1 := Nat.mod_add_div n (2 * D)
  have h2 := Nat.mod_lt n (show 0 < 2 * D by omega)
  have h3 : 2 * D * (n / (2 * D)) = 2 * (D * (n / (2 * D))) := by ring
  have h4 : D * (2 * (n / (2 * D)) + 1) = 2 * (D * (n / (2 * D))) + D := by ring
  have h5 : D * (2 * (n / (2 * D))) = 2 * (D * (n / (2 * D))) := by ring
  split_ifs with h
  · rw [((Nat.div_mod_unique hD).mpr ⟨by omega, by omega⟩ :
      n / D = 2 * (n / (2 * D)) + 1 ∧ n % D = n % (2 * D) - D).1,
      ((Nat.div_mod_unique hD).mpr ⟨by omega, by omega⟩ :
      n / D = 2 * (n / (2 * D)) + 1 ∧ n % D = n % (2 * D) - D).2]
  · rw [((Nat.div_mod_unique hD).mpr ⟨by omega, by omega⟩ :
      n / D = 2 * (n / (2 * D)) ∧ n % D = n % (2 * D)).1,
      ((Nat.div_mod_unique hD).mpr ⟨by omega, by omega⟩ :
      n / D = 2 * (n / (2 * D)) ∧ n % D = n % (2 * D)).2]

private theorem divStep_iter (c n e m : ℕ) (he : 0 < e) : ∀ t ≤ m,
    (fun s => divStep (c, s))^[t] (e * 2 ^ m, n / (e * 2 ^ m), n % (e * 2 ^ m)) =
      (e * 2 ^ (m - t), n / (e * 2 ^ (m - t)), n % (e * 2 ^ (m - t)))
  | 0, _ => rfl
  | t + 1, ht => by
    rw [Function.iterate_succ_apply', divStep_iter c n e m he t (by omega)]
    have hm : m - t = (m - (t + 1)) + 1 := by omega
    rw [hm, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have hD : 0 < e * 2 ^ (m - (t + 1)) := Nat.mul_pos he (Nat.two_pow_pos _)
    rw [← div_bit n _ hD]
    simp only [divStep, Nat.mul_div_cancel_left _ two_pos]

private theorem divLoop_eq (c n d j : ℕ) (hj : j ≤ n.size) :
    (fun s => divStep (c, s))^[j] (max d 1 * 2 ^ n.size, 0, n) =
      (max d 1 * 2 ^ (n.size - j), n / (max d 1 * 2 ^ (n.size - j)),
        n % (max d 1 * 2 ^ (n.size - j))) := by
  have hlt : n < max d 1 * 2 ^ n.size :=
    (Nat.lt_size_self n).trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have h := divStep_iter c n (max d 1) n.size (by omega) j hj
  rwa [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt] at h

private theorem size_max_one_le (d : ℕ) : (max d 1).size ≤ d.size + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [max_eq_left (by omega)]
    omega

-- Binary long division of `n` by `max d 1`, on inputs `(n, d)`.
private theorem polyDivLoop : IsPolyTime fun p : ℕ × ℕ =>
    (fun s => divStep (0, s))^[p.1.size] (max p.2 1 * 2 ^ p.1.size, 0, p.1) := by
  have he : IsPolyTime fun p : ℕ × ℕ => max p.2 1 :=
    polyMaxNat (polySnd isPolyTime_id) (isPolyTime_const 1)
  have hm : IsPolyTime fun p : ℕ × ℕ => p.1.size := polySizeNat (polyFst isPolyTime_id)
  have hmb : ∀ p : ℕ × ℕ, p.1.size ≤ Polynomial.X.eval (bitEncode p).length := fun p => by
    simp only [Polynomial.eval_X, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  exact polyIterate (ι := ℕ × ℕ) (γ := ℕ) (σ := ℕ × ℕ × ℕ) (ctx := fun _ => 0)
    (init := fun p => (max p.2 1 * 2 ^ p.1.size, 0, p.1)) (k := fun p => p.1.size)
    (step := divStep) (isPolyTime_const 0)
    (polyProd (polyShiftLeftNat he hm Polynomial.X hmb) (polyProd (isPolyTime_const 0)
      (polyFst isPolyTime_id)))
    hm poly_divStep Polynomial.X hmb (Polynomial.C 5 * Polynomial.X + Polynomial.C 6)
    (fun p j hj => by
      have hj' : j ≤ p.1.size := hj
      change (bitEncode ((fun s => divStep (0, s))^[j]
        (max p.2 1 * 2 ^ p.1.size, 0, p.1))).length ≤ _
      rw [divLoop_eq 0 p.1 p.2 j hj']
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have h1 := size_mul_le (max p.2 1) (2 ^ (p.1.size - j))
      have h2 := Nat.size_pow (n := p.1.size - j)
      have h3 := size_max_one_le p.2
      have h4 := Nat.size_le_size (Nat.div_le_self p.1 (max p.2 1 * 2 ^ (p.1.size - j)))
      have h5 := Nat.size_le_size (Nat.mod_le p.1 (max p.2 1 * 2 ^ (p.1.size - j)))
      omega)

private theorem polyDivNat_pair : IsPolyTime fun p : ℕ × ℕ => p.1 / p.2 := by
  have h := polyIfProp (P := fun p : ℕ × ℕ => p.2 = 0)
    (polyEqNat (polySnd isPolyTime_id) (isPolyTime_const 0)) (isPolyTime_const 0)
    (polyFst (polySnd polyDivLoop))
  convert h using 2 with p
  rw [divLoop_eq 0 p.1 p.2 _ le_rfl, Nat.sub_self, pow_zero, Nat.mul_one]
  split_ifs with h0
  · rw [h0, Nat.div_zero]
  · rw [max_eq_left (by omega)]

/-- **Division is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathbb{N}$ are polynomial-time computable, then so is
$a \mapsto \lfloor f(a) / g(a) \rfloor$, with the convention $n / 0 = 0$. -/
theorem polyDivNat [Decodable α] {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a / g a :=
  IsPolyTime.comp (g := fun p : ℕ × ℕ => p.1 / p.2) (polyProd hf hg) polyDivNat_pair

/-! ### Square roots -/

-- One step of the digit-by-digit square root: with context `n` and state `(i, x)` where
-- `x = ⌊√⌊n / 4^i⌋⌋`, move to `(i - 1, ⌊√⌊n / 4^(i - 1)⌋⌋)`.
private def sqrtStep (t : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (t.2.1 - 1, if (2 * t.2.2 + 1) * (2 * t.2.2 + 1) ≤ t.1 / 2 ^ (2 * (t.2.1 - 1))
    then 2 * t.2.2 + 1 else 2 * t.2.2)

private theorem poly_sqrtStep : IsPolyTime sqrtStep := by
  have hn : IsPolyTime fun t : ℕ × ℕ × ℕ => t.1 := polyFst isPolyTime_id
  have hi : IsPolyTime fun t : ℕ × ℕ × ℕ => t.2.1 - 1 :=
    polySubNat (polyFst (polySnd isPolyTime_id)) (isPolyTime_const 1)
  have hx : IsPolyTime fun t : ℕ × ℕ × ℕ => 2 * t.2.2 :=
    polyMulNat (isPolyTime_const 2) (polySnd (polySnd isPolyTime_id))
  have hu : IsPolyTime fun t : ℕ × ℕ × ℕ => 2 * t.2.2 + 1 := polyAddNat hx (isPolyTime_const 1)
  exact polyProd hi (polyIfProp (polyLeNat (polyMulNat hu hu)
    (polyShiftRightNat hn (polyMulNat (isPolyTime_const 2) hi))) hu hx)

private theorem sqrt_bit (N : ℕ) :
    (if (2 * Nat.sqrt (N / 4) + 1) * (2 * Nat.sqrt (N / 4) + 1) ≤ N then 2 * Nat.sqrt (N / 4) + 1
      else 2 * Nat.sqrt (N / 4)) = Nat.sqrt N := by
  have h1 : Nat.sqrt (N / 4) * Nat.sqrt (N / 4) ≤ N / 4 := Nat.sqrt_le _
  have h2 : N / 4 < (Nat.sqrt (N / 4) + 1) * (Nat.sqrt (N / 4) + 1) := Nat.lt_succ_sqrt _
  generalize Nat.sqrt (N / 4) = s at h1 h2 ⊢
  have h3 : 4 * (s * s) ≤ N := by omega
  have h4 : N < 4 * ((s + 1) * (s + 1)) := by omega
  split_ifs with h
  · exact Nat.eq_sqrt.mpr ⟨h, by nlinarith⟩
  · exact Nat.eq_sqrt.mpr ⟨by nlinarith, by nlinarith⟩

private theorem sqrtStep_iter (n m : ℕ) : ∀ t ≤ m,
    (fun s => sqrtStep (n, s))^[t] (m, Nat.sqrt (n / 2 ^ (2 * m))) =
      (m - t, Nat.sqrt (n / 2 ^ (2 * (m - t))))
  | 0, _ => rfl
  | t + 1, ht => by
    rw [Function.iterate_succ_apply', sqrtStep_iter n m t (by omega)]
    have hm : 2 * (m - t) = 2 * (m - (t + 1)) + 2 := by omega
    have h4 : n / 2 ^ (2 * (m - t)) = n / 2 ^ (2 * (m - (t + 1))) / 4 := by
      rw [hm, pow_add, Nat.div_div_eq_div_mul]; rfl
    simp only [sqrtStep, Nat.sub_sub, h4, sqrt_bit]

private theorem sqrtLoop_eq (n j : ℕ) (hj : j ≤ n.size) :
    (fun s => sqrtStep (n, s))^[j] (n.size, 0) =
      (n.size - j, Nat.sqrt (n / 2 ^ (2 * (n.size - j)))) := by
  have h0 : Nat.sqrt (n / 2 ^ (2 * n.size)) = 0 := by
    rw [Nat.div_eq_of_lt, Nat.sqrt_zero]
    exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have h := sqrtStep_iter n n.size j hj
  rwa [h0] at h

private theorem polySqrt : IsPolyTime fun n : ℕ => Nat.sqrt n := by
  have h := polySnd <| polyIterate (ι := ℕ) (γ := ℕ) (σ := ℕ × ℕ) (ctx := fun n => n)
    (init := fun n => (n.size, 0)) (k := fun n => n.size) (step := sqrtStep) isPolyTime_id
    (polyProd (polySizeNat isPolyTime_id) (isPolyTime_const 0)) (polySizeNat isPolyTime_id)
    poly_sqrtStep
    Polynomial.X (fun n => by
      simp only [Polynomial.eval_X, BinaryNatEncoding.length_bitEncode, le_refl])
    (Polynomial.C 3 * Polynomial.X + 1) (fun n j hj => by
      have hj' : j ≤ n.size := hj
      change (bitEncode ((fun s => sqrtStep (n, s))^[j] (n.size, 0))).length ≤ _
      rw [sqrtLoop_eq n j hj']
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      have h1 := size_le_self (n.size - j)
      have h2 : (Nat.sqrt (n / 2 ^ (2 * (n.size - j)))).size ≤ n.size :=
        Nat.size_le_size ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
      omega)
  convert h using 2 with n
  rw [sqrtLoop_eq n n.size le_rfl, Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one]

/-- **The integer square root is polynomial-time.** If $f : \alpha \to \mathbb{N}$ is
polynomial-time computable, then so is $a \mapsto \lfloor \sqrt{f(a)} \rfloor$. -/
theorem polySqrtNat {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime fun a => Nat.sqrt (f a) :=
  IsPolyTime.comp (g := Nat.sqrt) hf polySqrt

end Cslib.Complexity.PolyTimeKit

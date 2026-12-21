/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import MathlibExt.Combinatorics.Enumerative.ToeplitzHessenbergDetGenFun
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Horadam recurrence for composition sums

For complex parameters with `(q - r) ^ 2 = 4 * s * (p - 1) ≠ 0`, weighted composition sums
satisfy the Horadam recurrence from degree three onward. The first two positive-degree
coefficients agree with the sequence with seeds `p` and `q`, so the sums give that sequence
at every positive index.

## References

- Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Theorem 1, identity (12) and its converse,
  p. 6 (proof on p. 7). https://math.colgate.edu/~integers/z97/z97.pdf

Here the generating-function identity is obtained directly from compositions, without using
Toeplitz–Hessenberg determinants. The forward identity uses `horadam_composition_sum_recurrence`
from this module.
-/

namespace MetaMathlibExt

open scoped BigOperators

/-!
## The determinant generating function

For a sequence in a field with nonzero superdiagonal entry, the determinant series with zero
constant coefficient satisfies the rescaled generating-function identity below.

## References

* Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Lemma 2, p. 4, equation (6).
  https://math.colgate.edu/~integers/z97/z97.pdf#page=4
* Taras Goy and Mark Shattuck, *Determinants of Toeplitz–Hessenberg Matrices with Generalized
  Leonardo Number Entries*, Annales Mathematicae Silesianae 38 (2024), no. 2, pp. 284–313,
  Lemma 2.2, p. 287, equation (2.3), is reference [10] of Article A97.
  https://doi.org/10.2478/amsil-2023-0027
* `MathlibExt.Combinatorics.Enumerative.ToeplitzHessenbergDetGenFun` already proves the
  denominator-free recurrence `toeplitzHessenbergDet_genFun`. Its source is Taras Goy and
  Mark Shattuck, *Determinants of Toeplitz-Hessenberg Matrices with Fuss-Catalan Entries*,
  Journal of Integer Sequences 29 (2026), Article 26.1.2, pp. 1–23, Lemma 2, p. 4.
-/

open PowerSeries in
/-- **Trudi's formula as a generating function.** Let $K$ be a field and $a_0, a_1, a_2, \dots$
a sequence in $K$ with $a_0 \ne 0$. For $n \ge 1$ let $A_n$ be the $n \times n$
Toeplitz–Hessenberg matrix whose $(i, j)$ entry is $a_{i-j+1}$ if $j \le i + 1$ and $0$
otherwise. In the ring of formal power series over $K$, let $f(x) = \sum_{n \ge 1} \det(A_n) x^n$,
$g(x) = \sum_{i \ge 1} a_i x^i$ and $h(x) = a_0^{-1} g(-a_0 x)$. Then $f(x)(1 + h(x)) = -h(x)$,
that is, $f(x) = -h(x)/(1 + h(x))$.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Lemma 2. -/
public theorem toeplitzHessenberg_det_generatingFunction {K : Type*} [Field K]
    (a : ℕ → K) (ha0 : a 0 ≠ 0) :
    PowerSeries.mk (fun n => if n = 0 then 0 else
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then a ((i : ℕ) + 1 - (j : ℕ)) else 0)) *
      (1 + PowerSeries.C (a 0)⁻¹ *
        PowerSeries.rescale (-a 0) (PowerSeries.mk fun i => if i = 0 then 0 else a i)) =
    -(PowerSeries.C (a 0)⁻¹ *
        PowerSeries.rescale (-a 0) (PowerSeries.mk fun i => if i = 0 then 0 else a i)) := by
  let f := mk (fun n => if n = 0 then 0 else toeplitzHessenbergDet a n)
  let H := mk (fun i => if i = 0 then 0 else a i * (-a 0) ^ (i - 1))
  let h := C (a 0)⁻¹ * rescale (-a 0) (mk fun i => if i = 0 then 0 else a i)
  change f * (1 + h) = -h
  have hf : f = H + H * f := toeplitzHessenbergDet_genFun a
  have hH : H = -h := by
    ext i
    cases i with
    | zero => simp only [H, h, coeff_mk, map_neg, coeff_C_mul, coeff_rescale, ite_true,
        pow_zero, mul_zero, neg_zero]
    | succ i =>
      simp only [H, h, coeff_mk, map_neg, coeff_C_mul, coeff_rescale, Nat.succ_ne_zero,
        ite_false, Nat.succ_sub_one, pow_succ]
      field_simp [ha0]
  rw [hH] at hf
  linear_combination hf

namespace horadam_composition_sum_recurrence

open PowerSeries

private def prepend (n : ℕ) (p : Σ i : Fin (n + 1), Composition (n - i.val)) :
    Composition (n + 1) :=
  ((Composition.single (p.1.val + 1) (Nat.succ_pos _)).append p.2).cast (by
    have := p.1.isLt
    omega)

-- Splitting off the first block gives the composition/series identity, as in
-- `MathlibExt.NumberTheory.GibonacciCompositionSum`.
private lemma prepend_bijective (n : ℕ) : Function.Bijective (prepend n) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    have hblocks := congrArg Composition.blocks h
    change (i.val + 1) :: c.blocks = (j.val + 1) :: d.blocks at hblocks
    obtain ⟨hij, hcd⟩ := List.cons.inj hblocks
    have : i = j := Fin.ext (by omega)
    subst j
    rw [Composition.ext hcd]
  · rintro ⟨l, hpos, hsum⟩
    obtain _ | ⟨b, l⟩ := l
    · simp at hsum
    cases b with
    | zero => simp at hpos
    | succ i =>
      simp only [List.sum_cons] at hsum
      let c : Composition (n - i) :=
        ⟨l, fun h => hpos (List.mem_cons_of_mem _ h), by omega⟩
      exact ⟨⟨⟨i, by omega⟩, c⟩, rfl⟩

private noncomputable def compositionSum (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ c : Composition n, (c.blocks.map w).prod

private lemma compositionSeries (w : ℕ → ℂ) :
    mk (compositionSum w) = 1 + X * (mk (fun j => w (j + 1)) * mk (compositionSum w)) := by
  ext n
  cases n with
  | zero => simp [compositionSum, (Composition.blocks_eq_nil _).mpr rfl, composition_card]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mk, coeff_one, ite_eq_right (Nat.succ_ne_zero _),
      zero_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (mk fun k => w (k + 1)) * coeff j (mk (compositionSum w)))]
    simp only [coeff_mk]
    let e := Equiv.ofBijective (prepend n) (prepend_bijective n)
    unfold compositionSum
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (((i.val + 1) :: c.blocks).map w).prod = _
    rw [List.map_cons, List.prod_cons]

private def blockWeight (q d e : ℂ) (j : ℕ) : ℂ := ((q + e) * j - e) * d ^ (j - 1)

private lemma compositionSum_eq (q d e : ℂ) (n : ℕ) :
    compositionSum (blockWeight q d e) n =
      ∑ c : Composition n, d ^ (n - c.length) *
        ∏ i : Fin c.length, ((q + e) * (c.blocksFun i : ℂ) - e) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum : ∑ i : Fin c.length, (c.blocksFun i - 1) = n - c.length := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => c.one_le_blocksFun i), c.sum_blocksFun]
    simp
  rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, blockWeight, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hsum, mul_comm]

-- The affine coefficients have zero second difference after removing the common powers.
private lemma affineGeometricSeries {R : Type*} [CommRing R] (u v z : R) :
    mk (fun n => (u + v * (n : R)) * z ^ n) *
        (1 - C (2 * z) * X + C (z ^ 2) * X ^ 2) = C u + C ((v - u) * z) * X := by
  let W := mk (fun n => (u + v * (n : R)) * z ^ n)
  change W * _ = _
  rw [mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, pow_two X, ← mul_assoc]
  ext n
  rcases n with _ | _ | n
  · simp [W]
  · simp [W]
    ring
  · simp only [map_add (coeff _), map_sub (coeff _), coeff_mk, coeff_succ_mul_X, coeff_mul_C,
      coeff_C, Nat.succ_ne_zero, ite_false, W, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

-- The block series is X * W. Its geometric denominator is (1 - dX)^2.
private lemma weightedSeries (q d e : ℂ) :
    mk (compositionSum (blockWeight q d e)) *
        (1 - C (2 * d + q) * X - C (e * d - d ^ 2) * X ^ 2) =
      1 - C (2 * d) * X + C (d ^ 2) * X ^ 2 := by
  let S := mk (compositionSum (blockWeight q d e))
  let W := mk (fun j => blockWeight q d e (j + 1))
  let T : ℂ⟦X⟧ := 1 - C d * X
  change S * _ = _
  have hT : T ^ 2 = 1 - C (2 * d) * X + C (d ^ 2) * X ^ 2 := by
    rw [show 2 * d = d + d by ring, map_add, map_pow]
    dsimp [T]
    ring
  have hW : W * T ^ 2 = C q + C (e * d) * X := by
    have hcoeff : W = mk (fun n => (q + (q + e) * (n : ℂ)) * d ^ n) := by
      ext n
      simp only [W, blockWeight, coeff_mk, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring
    rw [hT, hcoeff]
    simpa only [add_sub_cancel_left] using affineGeometricSeries q (q + e) d
  have hS : S - X * (W * S) = 1 := sub_eq_iff_eq_add.mpr (compositionSeries _)
  have hden : (1 - C (2 * d + q) * X - C (e * d - d ^ 2) * X ^ 2 : ℂ⟦X⟧) =
      T ^ 2 - X * (C q + C (e * d) * X) := by
    simp only [hT, map_add, map_sub]
    ring
  calc
    S * _ = (S - X * (W * S)) * T ^ 2 := by rw [hden, ← hW]; ring
    _ = _ := by rw [hS, one_mul, hT]

/-- Coefficients of `weightedSeries`, that is, of
`S(X) (1 - (2d + q) X - (ed - d²) X²) = 1 - 2d X + d² X²`
with `S = compositionSum (blockWeight q d e)`: `S 0 = 1`, `S 1 - S 0 (2d + q) = -2d`,
`S 2 - S 1 (2d + q) - S 0 (ed - d²) = d²`, and
`S (k + 3) - S (k + 2) (2d + q) - S (k + 1) (ed - d²) = 0` for every `k`. -/
private lemma weightedSum_coeff (q d e : ℂ) :
    let S := compositionSum (blockWeight q d e)
    S 0 = 1 ∧ S 1 - S 0 * (2 * d + q) = -(2 * d) ∧
      S 2 - S 1 * (2 * d + q) - S 0 * (e * d - d ^ 2) = d ^ 2 ∧
      ∀ k, S (k + 3) - S (k + 2) * (2 * d + q) - S (k + 1) * (e * d - d ^ 2) = 0 := by
  have h := weightedSeries q d e
  rw [mul_sub, mul_sub, mul_one, ← mul_assoc, ← mul_assoc] at h
  have hc (n : ℕ) := congrArg (coeff (n + 1)) h
  simp only [map_add (coeff _), map_sub (coeff _), coeff_succ_mul_X, coeff_mul_C,
    coeff_mul_X_pow', coeff_C] at hc
  exact ⟨by simpa [coeff_zero_mul_X, coeff_mul_X_pow'] using congrArg (coeff 0) h,
    by simpa using hc 0, by simpa using hc 1, fun k => by simpa using hc (k + 2)⟩

private lemma weightedSum_recurrence (q d e : ℂ) (n : ℕ) (hn : 3 ≤ n) :
    let S := compositionSum (blockWeight q d e)
    S n = (2 * d + q) * S (n - 1) + (e * d - d ^ 2) * S (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [Nat.reduceSubDiff]
  linear_combination (weightedSum_coeff q d e).2.2.2 k

end horadam_composition_sum_recurrence

/-!
## Affine-geometric Toeplitz–Hessenberg entries

For any commutative ring and parameters $a,b,c,d$, the determinant series with superdiagonal
$a$ and entries $(bi+c)d^i$ for $i>0$ satisfies the quadratic-denominator identity below.

## References

* Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Lemma 3, pp. 4–5, equation (7).
  https://math.colgate.edu/~integers/z97/z97.pdf#page=4
* `MathlibExt.Combinatorics.Enumerative.ToeplitzHessenbergDetGenFun` proves the recurrence
  `toeplitzHessenbergDet_genFun`, the division-free form of the identity in Taras Goy and
  Mark Shattuck, *Determinants of Toeplitz-Hessenberg Matrices with Fuss-Catalan Entries*,
  Journal of Integer Sequences 29 (2026), Article 26.1.2, pp. 1–23, Lemma 2, p. 4.
-/

open PowerSeries horadam_composition_sum_recurrence in
/-- **Generating function of Toeplitz–Hessenberg determinants with entries $(bk + c)d^k$.** Let
$R$ be a commutative ring and $a, b, c, d \in R$. Put $t_0 = a$ and $t_k = (bk + c) d^k$ for
$k \ge 1$, and for $n \ge 1$ let $u_n$ be the determinant of the $n \times n$ matrix whose
$(i, j)$ entry is $t_{i-j+1}$ if $j \le i + 1$ and $0$ otherwise. Then the formal power series
$u(x) = \sum_{n \ge 1} u_n x^n$ over $R$ satisfies
$$u(x) \bigl(1 + d(2a - b - c) x + a d^2 (a - c) x^2\bigr) = d x (b + c + a c d x).$$
Since the second factor on the left has constant term $1$, this says
$u(x) = dx(b + c + acdx)/(1 + d(2a - b - c)x + ad^2(a - c)x^2)$.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Lemma 3. -/
public theorem toeplitzHessenberg_det_linear_mul_pow_generatingFunction
    {R : Type*} [CommRing R] (a b c d : R) :
    PowerSeries.mk (fun n => if n = 0 then 0 else
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : R) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0)) *
      (1 + PowerSeries.C (d * (2 * a - b - c)) * X +
        PowerSeries.C (a * d ^ 2 * (a - c)) * X ^ 2) =
    PowerSeries.C d * X * (PowerSeries.C (b + c) + PowerSeries.C (a * c * d) * X) := by
  let t : ℕ → R := fun i => if i = 0 then a else (b * (i : R) + c) * d ^ i
  let F := mk (fun n => if n = 0 then 0 else toeplitzHessenbergDet t n)
  let q := -a * d
  let W := mk (fun n => ((b + c) + b * (n : R)) * q ^ n)
  let H := C d * (X * W)
  let P : PowerSeries R := 1 - C (2 * q) * X + C (q ^ 2) * X ^ 2
  let N := C d * X * (C (b + c) + C (a * c * d) * X)
  change F * _ = N
  have hH : mk (fun i => if i = 0 then 0 else t i * (-t 0) ^ (i - 1)) = H := by
    ext i
    cases i with
    | zero => simp only [H, coeff_mk, ite_true, coeff_C_mul, coeff_zero_X_mul, mul_zero]
    | succ i =>
      simp only [H, W, t, q, coeff_mk, coeff_C_mul, coeff_succ_X_mul, Nat.succ_ne_zero,
        ite_false, ite_true, Nat.succ_sub_one, Nat.cast_succ, pow_succ, mul_pow]
      ring
  have hf : F = H + H * F := by
    rw [← hH]
    exact toeplitzHessenbergDet_genFun t
  have hW : W * P = C (b + c) + C (a * c * d) * X := by
    have he : (b - (b + c)) * q = a * c * d := by dsimp [q]; ring
    simpa only [he] using affineGeometricSeries (b + c) b q
  have hN : H * P = N := by
    calc
      H * P = C d * X * (W * P) := by dsimp only [H]; ring
      _ = N := by rw [hW]
  have hP : P - N = 1 + C (d * (2 * a - b - c)) * X + C (a * d ^ 2 * (a - c)) * X ^ 2 := by
    dsimp only [P, N, q]
    simp only [map_mul, map_neg, map_pow, map_add, map_sub]
    ring
  rw [← hP]
  linear_combination P * hf + (1 + F) * hN

/-- If $(q - r)^2 = 4s(p - 1)$ and $4s(p - 1) \ne 0$, then $d = (r - q)/2$ and $e = 2ps/(r - q)$
satisfy $2d + q = r$, $ed = ps$ and $ed - d^2 = s$. -/
private lemma horadam_params (p q r s : ℂ) (h : (q - r) ^ 2 = 4 * s * (p - 1))
    (h0 : 4 * s * (p - 1) ≠ 0) :
    2 * ((r - q) / 2) + q = r ∧ 2 * p * s / (r - q) * ((r - q) / 2) = p * s ∧
      2 * p * s / (r - q) * ((r - q) / 2) - ((r - q) / 2) ^ 2 = s := by
  have hne : r - q ≠ 0 := sub_ne_zero.mpr fun hrq => h0 (by simpa [hrq] using h.symm)
  have he : 2 * p * s / (r - q) * ((r - q) / 2) = p * s := by field_simp [hne]
  refine ⟨by ring, he, ?_⟩
  rw [he]
  linear_combination (-1 / 4 : ℂ) * h

open horadam_composition_sum_recurrence in
/-- **Horadam composition sums satisfy the Horadam recurrence.** Let $p, q, r, s$ be complex
numbers with $(q - r)^2 = 4s(p - 1)$ and $4s(p - 1) \ne 0$, put $e = 2ps/(r - q)$, and for every
natural number $m$ let
$$w_m = \sum_c \bigl((r - q)/2\bigr)^{m - \ell(c)} \prod_{j \in c} \bigl((q + e) j - e\bigr),$$
where $c$ runs over the compositions of $m$ (ordered tuples of positive integers with sum $m$),
$\ell(c)$ is the number of parts of $c$ and the product runs over the parts $j$ of $c$. Then
$w_n = r w_{n-1} + s w_{n-2}$ for every $n \ge 3$.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 1 (`integers-2025-A97-thm-1`). -/
public theorem horadam_composition_sum_recurrence (p q r s : ℂ)
    (h : (q - r) ^ 2 = 4 * s * (p - 1)) (h0 : 4 * s * (p - 1) ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    ∑ c : Composition n, ((r - q) / 2) ^ (n - c.length) *
        ∏ i : Fin c.length,
          ((q + 2 * p * s / (r - q)) * (c.blocksFun i : ℂ) - 2 * p * s / (r - q)) =
      r * ∑ c : Composition (n - 1), ((r - q) / 2) ^ (n - 1 - c.length) *
        ∏ i : Fin c.length,
          ((q + 2 * p * s / (r - q)) * (c.blocksFun i : ℂ) - 2 * p * s / (r - q)) +
      s * ∑ c : Composition (n - 2), ((r - q) / 2) ^ (n - 2 - c.length) *
        ∏ i : Fin c.length,
          ((q + 2 * p * s / (r - q)) * (c.blocksFun i : ℂ) - 2 * p * s / (r - q)) := by
  let d := (r - q) / 2
  let e := 2 * p * s / (r - q)
  obtain ⟨hr, -, hs⟩ := horadam_params p q r s h h0
  have hrec := weightedSum_recurrence q d e n hn
  dsimp only at hrec
  rw [hr, hs] at hrec
  simpa only [compositionSum_eq, d, e] using hrec

open PowerSeries horadam_composition_sum_recurrence in
/-- **Horadam sequences as composition sums.** Let $p, q, r, s$ be complex numbers with
$(q - r)^2 = 4s(p - 1)$ and $4s(p - 1) \ne 0$, and let $(v_k)_{k \ge 0}$ be the complex sequence
with $v_0 = p$, $v_1 = q$ and $v_{k+2} = r v_{k+1} + s v_k$ for every $k \ge 0$. Put
$e = 2ps/(r - q)$. Then for every $n \ge 1$,
$$v_n = \sum_c \bigl((r - q)/2\bigr)^{n - \ell(c)} \prod_{j \in c} \bigl((q + e) j - e\bigr),$$
where $c$ runs over the compositions of $n$ (ordered tuples of positive integers with sum $n$),
$\ell(c)$ is the number of parts of $c$ and the product runs over the parts $j$ of $c$.

In the source this is identity (12), a sum over $\alpha$ with
$\alpha_1 + 2\alpha_2 + \dots + n\alpha_n = n$ weighted by multinomial coefficients, which is the
same number.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 1 (`integers-2025-A97-thm-1`). -/
public theorem horadam_eq_composition_sum (p q r s : ℂ)
    (h : (q - r) ^ 2 = 4 * s * (p - 1)) (h0 : 4 * s * (p - 1) ≠ 0) (v : ℕ → ℂ)
    (hv0 : v 0 = p) (hv1 : v 1 = q) (hv : ∀ k, v (k + 2) = r * v (k + 1) + s * v k)
    (n : ℕ) (hn : 1 ≤ n) :
    v n = ∑ c : Composition n, ((r - q) / 2) ^ (n - c.length) *
      ∏ i : Fin c.length,
        ((q + 2 * p * s / (r - q)) * (c.blocksFun i : ℂ) - 2 * p * s / (r - q)) := by
  let d := (r - q) / 2
  let e := 2 * p * s / (r - q)
  let S := compositionSum (blockWeight q d e)
  obtain ⟨hr, he, -⟩ := horadam_params p q r s h h0
  -- The constant coefficient is for the empty composition. The next two give the seeds.
  obtain ⟨hzero, h1, h2, -⟩ := weightedSum_coeff q d e
  have hone : S 1 = q := by linear_combination h1 + (2 * d + q) * hzero
  have htwo : S 2 = r * q + p * s := by
    linear_combination h2 + (2 * d + q) * hone + (e * d - d ^ 2) * hzero + q * hr + he
  have hrec (m : ℕ) (hm : 3 ≤ m) : S m = r * S (m - 1) + s * S (m - 2) := by
    simpa only [S, compositionSum_eq, d, e] using
      horadam_composition_sum_recurrence p q r s h h0 m hm
  have agree (k : ℕ) : v (k + 1) = S (k + 1) ∧ v (k + 2) = S (k + 2) := by
    induction k with
    | zero => exact ⟨hv1.trans hone.symm, by rw [hv 0, hv0, hv1, htwo, mul_comm s p]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 2 = k + 3 by omega, hrec (k + 3) (by omega),
        show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, ← ih.1, ← ih.2]
      exact hv (k + 1)
  have heq := (agree (n - 1)).1
  rw [Nat.sub_add_cancel hn] at heq
  simpa only [S, compositionSum_eq, d, e] using heq

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Spec

/-!
# An arithmetic reference implementation of the AKS test

`aksRef` computes the AKS test (`Cslib.Algorithms.Lean.AKS.aksTest`) using only arithmetic on
natural numbers, in the form a machine with natural-number registers runs it:

* perfect powers are detected with integer roots found by binary search (`rootFloor`);
* the modulus search checks $n^k \bmod r \ne 1$ by repeated multiplication (`goodRef`);
* a polynomial of degree less than $r$ with coefficients in $[0, n)$ is packed into one natural
  number, its coefficient $c_i$ in the bits $[iw, (i+1)w)$ for the width
  $w = 2 \operatorname{size}(n) + \operatorname{size}(r) + 1$ (Kronecker substitution). Products
  of packed polynomials are products of natural numbers; `polyMulMod` folds the product modulo
  $X^r - 1$ and reduces each coefficient modulo $n$, and `polyPowLoop` raises to the power $n$
  by repeated squaring.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AKS.Ref

/- **Binary search for an integer root.** With `lo ^ b ≤ n < hi ^ b`, halve the interval
`[lo, hi)` at most `fuel` times, keeping that invariant, and return the lower end. -/
def rootSearch (n b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      if ((lo + hi) / 2) ^ b ≤ n then rootSearch n b fuel ((lo + hi) / 2) hi
      else rootSearch n b fuel lo ((lo + hi) / 2)
    else lo

/- **Integer roots.** The floor of the `b`-th root of `n`, for `b ≥ 1`, by binary search on
`[0, n + 1)`. -/
def rootFloor (n b : ℕ) : ℕ := rootSearch n b (Nat.size n + 1) 0 (n + 1)

/- **Perfect-power test.** Some exponent `b` with `2 ≤ b ≤ size n` has `rootFloor n b ^ b = n`. -/
def perfectPowerRef (n : ℕ) : Bool :=
  (List.range' 2 (Nat.size n - 1)).any fun b => rootFloor n b ^ b == n

/- **Powers modulo `r`.** Starting from `x`, multiply by `n` modulo `r` up to `k` times, and
return false as soon as a product is `1`, true otherwise. -/
def orderLoop (n r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => if x * n % r = 1 then false else orderLoop n r k (x * n % r)

/- **AKS-modulus test.** `n ^ k % r ≠ 1` for `1 ≤ k ≤ size n ^ 2`. -/
def goodRef (n r : ℕ) : Bool := orderLoop n r (Nat.size n ^ 2) 1

/- **Bounded search for an AKS modulus.** Return the first `r'` among `r, …, r + fuel - 1` with
`goodRef n r'`, or `r + fuel`. -/
def findR (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if goodRef n r then r else findR n fuel (r + 1)

/- **The AKS modulus.** The search of `aksR` with `goodRef` for the modulus test. -/
def aksRRef (n : ℕ) : ℕ := findR n (Nat.size n ^ 5 + 2) 2

/- **Small-factor test.** Some `a` with `2 ≤ a ≤ min r (n - 1)` has `gcd a n > 1`. -/
def smallFactorRef (n r : ℕ) : Bool :=
  (List.range' 2 (min r (n - 1) - 1)).any fun a => 1 < Nat.gcd a n

/- **Coefficient width.** The number of bits per packed coefficient. -/
def width (n r : ℕ) : ℕ := 2 * Nat.size n + Nat.size r + 1

/- **Coefficient reduction.** Read `k` coefficients of width `pw = 2 ^ w` from `s`, lowest first,
reduce each modulo `n`, and add them, packed, to `acc`, the next one at place value `sh`. -/
def reduceCoeffs (n pw : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc
  | k + 1, s, acc, sh => reduceCoeffs n pw k (s / pw) (acc + s % pw % n * sh) (sh * pw)

/- **Normal form.** The `r` lowest packed coefficients of `s`, each reduced modulo `n`. -/
def normalize (n r pw s : ℕ) : ℕ := reduceCoeffs n pw r s 0 1

/- **Product modulo `X ^ r - 1` and `n`.** Multiply two packed polynomials, fold the product
modulo $X^r - 1$ by adding its high half (the coefficients of $X^r, X^{r+1}, \dots$) to its low
half, and reduce each coefficient modulo `n`. -/
def polyMulMod (n r pw a b : ℕ) : ℕ :=
  normalize n r pw (a * b % pw ^ r + a * b / pw ^ r)

/- **Repeated squaring.** For `fuel` rounds: multiply the accumulator `acc` by `base` when `e`
is odd, square `base` and halve `e`. -/
def polyPowLoop (n r pw : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, base, acc =>
    polyPowLoop n r pw fuel (e / 2) (polyMulMod n r pw base base)
      (if e % 2 = 1 then polyMulMod n r pw acc base else acc)

/- **The packed AKS congruence test.** Compare the packed normal forms of $(X + a)^n$ and of
$X^n + a$ modulo $X^r - 1$ and $n$. -/
def polyCheckRef (n r a : ℕ) : Bool :=
  polyPowLoop n r (2 ^ width n r) (Nat.size n) n
      (normalize n r (2 ^ width n r) ((2 ^ width n r) ^ (1 % r) + a))
      (normalize n r (2 ^ width n r) 1) ==
    normalize n r (2 ^ width n r) ((2 ^ width n r) ^ (n % r) + a)

/-- **The AKS primality test in natural-number arithmetic.** The arithmetic AKS test runs the AKS
test on a natural number $n$ with $s$ binary digits using operations on natural numbers only. It
detects perfect powers through integer $b$-th roots found by binary search for $2 \le b \le s$,
finds the modulus $r$ by repeated multiplication modulo $r$, and checks each congruence on
polynomials of degree less than $r$ with coefficients in $[0, n)$ packed into one natural number,
$w = 2s + \operatorname{size}(r) + 1$ bits per coefficient: it raises $X + a$ to the power $n$ by
repeated squaring, multiplying packed polynomials as natural numbers, folding each product modulo
$X^r - 1$ and reducing its coefficients modulo $n$.

Source: derived here, implementing the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P* (p. 784)][agrawal2004primes] with Kronecker substitution. -/
def aksRef (n : ℕ) : Bool :=
  if n < 2 then false
  else if perfectPowerRef n then false
  else if smallFactorRef n (aksRRef n) then false
  else if n ≤ aksRRef n then true
  else (List.range' 1 (congBound n (aksRRef n))).all fun a => polyCheckRef n (aksRRef n) a

end Cslib.Algorithms.Lean.AKS.Ref

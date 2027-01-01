/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import MathlibExt.Probability.BerryEsseenUpperBound.Envelope
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A checker for the integral bound of the envelope

A natural number `a` stands for the real number `a / 10 ^ 14`. The function `envelopeUp` bounds the
envelope of the smoothing error from above on a box of parameters and a cell of integration, for
`l ≤ min 1 m`, and `checkBox` compares a sum of such bounds with the wanted integral bound on a box
of parameters `m` and `l`. A table lists boxes that cover a range of `m` and all `l` in `(0, 1]`. If
a table passes `TableChecked`, then `HasIntegralBound m l` holds for all `m` in its range and all
`l` such that `0 < l ≤ 1`, `l ≤ m` and `m ^ 2` is a natural multiple of `l ^ 2`
(`hasIntegralBound_of_tableChecked`).

The functions on natural numbers use `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div` and `Nat.pow`
directly in the places where they are evaluated most often, because the Lean kernel evaluates these
on numerals in one step. In those places `a / b` rounded up is written `(a + b - 1) / b`, which is
Mathlib's `a ⌈/⌉ b` by definition; everywhere else it is written `a ⌈/⌉ b`.
-/

@[expose] public section

open MeasureTheory Real Set

namespace MathlibExt.Probability.BerryEsseenUpperBound

/-! ### Arithmetic with directed rounding -/

/-- **Fixed-point scale.** The number $10^{14}$. A natural number $a$ stands for the real number
$a / 10^{14}$. -/
def scale : ℕ := 100000000000000

/-- **Fixed-point product, rounded up.** The least integer that is at least $a b / 10^{14}$. -/
def mulUp (a b : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add (Nat.mul a b) scale) 1) scale

/-- **Fixed-point product, rounded down.** The integer part of $a b / 10^{14}$. -/
def mulDown (a b : ℕ) : ℕ := Nat.div (Nat.mul a b) scale

/-- **Fixed-point quotient, rounded up.** For natural numbers $a$ and $b > 0$, the least integer
that is at least $10^{14} a / b$; it is $0$ for $b = 0$. -/
def divUp (a b : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add (Nat.mul a scale) b) 1) b

/-- **Fixed-point quotient, rounded down.** For natural numbers $a$ and $b > 0$, the integer part of
$10^{14} a / b$; it is $0$ for $b = 0$. -/
def divDown (a b : ℕ) : ℕ := Nat.div (Nat.mul a scale) b

/-- **Fixed-point upper bound for a square root.** For the number $a$, which stands for
$x = a / 10^{14}$, the result of five steps of Newton's iteration $z \mapsto (z + x / z) / 2$ for
$\sqrt{x}$ from the starting value $(x + 1) / 2$, with every quotient rounded up. -/
def sqrtUp (a : ℕ) : ℕ :=
  let step := fun z => Nat.div (Nat.sub (Nat.add (Nat.add z (divUp a z)) 2) 1) 2
  step (step (step (step (step (Nat.add a scale ⌈/⌉ 2)))))

/-- **Fixed-point upper bound for a negative exponential.** For the number $a$, which stands for
$x = a / 10^{14}$, the number $1 / (1 + x / 4096)$ raised to the power $4096 = 16^3$ in three steps,
with every rounding upwards except the one of $x / 4096$, which is downwards. -/
def expNegUp (a : ℕ) : ℕ :=
  let pow16 := fun b =>
    Nat.div (Nat.sub (Nat.add (Nat.pow b 16) (Nat.pow scale 15)) 1) (Nat.pow scale 15)
  pow16 (pow16 (pow16 (divUp scale (Nat.add scale (Nat.div a 4096)))))

/-- **Fixed-point lower bound for $\pi$.** The number $3.1415 \cdot 10^{14}$. -/
def piDown : ℕ := 314150000000000

/-- **Fixed-point upper bound for $\pi$.** The number $3.1416 \cdot 10^{14}$. -/
def piUp : ℕ := 314160000000000

/-! ### Bounds for the envelope on a cell -/

/-- **Fixed-point upper bound for the kernel weight.** An upper bound for the kernel weight at every
real number $t \le 1$ with $a \le 10^{14} t \le b$. -/
def kernelWeightUp (a b : ℕ) : ℕ :=
  let d := scale - a
  let s := divUp (mulUp b (divUp (2 * scale) (scale + a) + 3 * d ⌈/⌉ 2)) piDown
  sqrtUp (mulUp d d + mulUp s s)

/-- **Fixed-point lower bound for the shape function of the modulus bound.** A lower bound for the
shape function at every real number of $[0, 1]$ that is at most $a / 10^{14}$. The number $0.2362$
is the value at $3/5$. -/
def modulusShapeDown (a : ℕ) : ℕ :=
  bif Nat.ble (5 * a) (3 * scale) then scale - mulUp 127300000000000 a
  else
    let d := scale - a
    Nat.min 23620000000000 (mulDown (mulDown d d) (scale + 2 * mulDown a d))

/-- **Fixed-point lower bound for the truncated series of the logarithm.** A lower bound for
`negLogRatio` at every real number of $[0, 1]$ that is at least $a / 10^{14}$. -/
def negLogRatioDown (a : ℕ) : ℕ :=
  let r := divDown a (2 * scale - a)
  let s := mulDown r r
  mulDown (scale + r) (scale + Nat.div s 3 + Nat.div (mulDown s s) 5)

/-- **Fixed-point lower bound for the decay rate.** A lower bound for the decay rate at
$(l \pi t)^2$ and $s((1 + l) t / 2)$, where $s$ is the shape function of the modulus bound, for all
real numbers $l$ and $t$ of $[0, 1]$ with $c \le 10^{14} l \le k$ and $a \le 10^{14} t \le b$. -/
def decayRateDown (c k a b : ℕ) : ℕ :=
  let h := modulusShapeDown (mulUp (scale + k) b ⌈/⌉ 2)
  let x := mulDown c (mulDown piDown a)
  Nat.min scale (mulDown h (negLogRatioDown (Nat.min (mulDown (mulDown x x) h) scale)))

/-- **Fixed-point upper bound for the envelope.** An upper bound for the envelope at $m$, $l$ and
$t$ for all real numbers with $p \le 10^{14} m \le q$, $c \le 10^{14} l \le k$ and
$a \le 10^{14} t \le b$ such that $0 < t \le 1$ and $l \le \min(1, m)$. If the lower bound for
$\pi t$ is $0$, only the second of the two numbers in the definition of the envelope is used. -/
def envelopeUp (p q c k a b : ℕ) : ℕ :=
  let r := decayRateDown c k a b
  let w := kernelWeightUp (scale - b) (scale - a)
  let x := mulDown piDown a
  let y := mulDown p x
  let g := expNegUp (Nat.div (mulDown y y) 2)
  let s := mulUp (3 * mulUp k k) (mulUp piUp b) ⌈/⌉ 4
  let e := expNegUp (Nat.div (mulDown (mulDown (mulDown p p - mulUp k k) (mulDown x x)) r) 2)
  let u := mulUp (mulUp (mulUp (mulUp (scale - a) w) (mulUp q q))
    (mulUp (mulUp piUp piUp) piUp)) (mulUp b b) ⌈/⌉ 6
  let low := mulUp (mulUp u (sqrtUp (scale + mulUp s s))) e + mulUp (kernelWeightUp a b) g
  let v := mulUp (divUp (scale - a) a) w
  bif Nat.beq x 0 then low
  else Nat.min (mulUp v (expNegUp (Nat.div (mulDown (mulDown y y) r) 2)) + divUp g x) low

/-- **Fixed-point upper bound for the tail term.** An upper bound for
$e^{-(\pi m)^2/2} / (\pi (\pi m)^2)$ for every real number $m \ge p / 10^{14}$, if
$p \ge 10^{14} / 2$. -/
def tailUp (p : ℕ) : ℕ :=
  let y := mulDown piDown p
  divUp (expNegUp (Nat.div (mulDown y y) 2)) (mulDown piDown (mulDown y y))

/-! ### Upper sums and the checks -/

/-- **Upper sum over a block.** For $a \le b \le 10^{14}$, a number $z$ such that some function that
is at least the envelope between $a / 10^{14}$ and $b / 10^{14}$ has an integral of at most
$z / 10^{14}$ there. The interval is halved $n$ times, which gives $2^n$ cells, and each cell
contributes its length times the bound `envelopeUp` on it. The first four arguments bound $m$ and
$l$ as in `envelopeUp`, and the statement holds for all such $m$ and $l$ with $l \le \min(1, m)$. -/
def blockSum (p q c k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => mulUp (b - a) (envelopeUp p q c k a b)
  | n + 1, a, b =>
    let d := Nat.div (Nat.add a b) 2
    blockSum p q c k n a d + blockSum p q c k n d b

/-- **Upper sum over a graded grid.** For $r \le 10^{14}$, the sum of the upper sums over blocks
that cover the points of $[0, 1]$ at distance at most $r / 10^{14}$ from $0$ and those at distance
at most $r / 10^{14}$ from $1$. The distance $r$ is halved $j$ times. This cuts each of the two
parts into $j + 1$ blocks, each at most as long as the next one away from the endpoint, and every
block has $2^n$ cells. The first four arguments bound $m$ and $l$ as in `envelopeUp`. -/
def gridSum (p q c k n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => blockSum p q c k n 0 r + blockSum p q c k n (scale - r) scale
  | j + 1, r =>
    let h := Nat.div r 2
    gridSum p q c k n j h + (blockSum p q c k n h r + blockSum p q c k n (scale - r) (scale - h))

/-- **Check of a box.** The box is the set of all pairs $(m, l)$ of real numbers with
$p \le 10^{14} m \le q$ and $c \le 10^{14} l \le k$. The check passes in two cases.

In the first case, $q^2 < (i + 1) c^2$, where $i$ is the integer part of $(p^2 - 1) / k^2$ if $p$
and $k$ are positive, and $0$ otherwise. For positive $p$ and $k$ this says that no integer $j$
satisfies both $p^2 \le j k^2$ and $j c^2 \le q^2$, so that $m^2 / l^2$ is an integer at no point of
the box with $l > 0$.

In the second case, $p \ge 10^{14} / 2$, and the upper sum over the graded grid with $2 (j + 1)$
blocks of $2^n$ cells, plus the bound for the tail term, is at most $0.5129$ after multiplication by
$q / 10^{14}$. -/
def checkBox (p q c k n j : ℕ) : Bool :=
  Nat.blt (q * q) ((Nat.div (p * p - 1) (k * k) + 1) * (c * c)) ||
    (Nat.ble scale (2 * p) &&
      Nat.ble (mulUp q (gridSum p q c k n j (Nat.div scale 2) + tailUp p)) 51290000000000)

/-- **Check of a row.** A row covers the pairs $(m, l)$ with $p \le 10^{14} m < q$ and
$c \le 10^{14} l \le k$ by a list of boxes that follow each other in $m$. An entry $(r, n, j)$ of
the list is the box that starts where the one before it ends, or at $p$ if it is the first, and ends
at $r$; the numbers $n$ and $j$ describe its grid. Every box has to pass its check, and the last one
has to end at $q$. The arguments are $c$, $k$, $q$, $p$ and the list, in this order. -/
def checkRow (c k q : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | p, [] => Nat.beq p q
  | p, (r, n, j) :: boxes => checkBox p r c k n j && checkRow c k q r boxes

/-- **Checked strip.** A strip covers the pairs $(m, l)$ with $p \le 10^{14} m < q$ and
$c < 10^{14} l \le 10^{14}$ by a list of rows that follow each other in $l$. An entry `(k, boxes)`
of the list is the row that starts where the one before it ends, or at $c$ if it is the first, and
ends at $k$. Every row has to pass its check, and the last one has to end at $10^{14}$. The
arguments are $p$, $q$, $c$ and the list, in this order. -/
def StripChecked (p q : ℕ) : ℕ → List (ℕ × List (ℕ × ℕ × ℕ)) → Prop
  | c, [] => c = scale
  | c, (k, boxes) :: rows => checkRow c k q p boxes = true ∧ StripChecked p q k rows

/-- **Checked table.** A table covers the pairs $(m, l)$ with $p \le 10^{14} m < q$ and
$0 < l \le 1$ by a list of strips that follow each other in $m$. An entry `(r, rows)` of the list is
the strip that starts where the one before it ends, or at $p$ if it is the first, and ends at $r$.
Every strip has to be checked, and the last one has to end at $q$. The arguments are $q$, $p$ and
the list, in this order. -/
def TableChecked (q : ℕ) : ℕ → List (ℕ × List (ℕ × List (ℕ × ℕ × ℕ))) → Prop
  | p, [] => p = q
  | p, (r, rows) :: strips => StripChecked p r 0 rows ∧ TableChecked q r strips

/-! ### Soundness of the arithmetic -/

/-- The real number `a / 10 ^ 14`. -/
private noncomputable def toReal (a : ℕ) : ℝ := (a : ℝ) / scale

/-- The real number `x` is nonnegative and at most `a / 10 ^ 14`. -/
private def IsUpper (x : ℝ) (a : ℕ) : Prop := 0 ≤ x ∧ x ≤ toReal a

/-- The real number `x` is at least `a / 10 ^ 14`. -/
private def IsLower (x : ℝ) (a : ℕ) : Prop := toReal a ≤ x

private lemma scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

private lemma toReal_nonneg (a : ℕ) : 0 ≤ toReal a := by unfold toReal; positivity

private lemma toReal_scale : toReal scale = 1 := div_self scale_pos.ne'

private lemma toReal_zero : toReal 0 = 0 := by simp [toReal]

private lemma toReal_add (a b : ℕ) : toReal (a + b) = toReal a + toReal b := by
  rw [toReal, toReal, toReal, Nat.cast_add, add_div]

private lemma toReal_mono {a b : ℕ} (h : a ≤ b) : toReal a ≤ toReal b := by
  unfold toReal
  gcongr

private lemma toReal_sub {a b : ℕ} (h : b ≤ a) : toReal (a - b) = toReal a - toReal b := by
  rw [toReal, toReal, toReal, Nat.cast_sub h, sub_div]

private lemma toReal_sub_le (a b : ℕ) : toReal a - toReal b ≤ toReal (a - b) := by
  rcases le_total b a with h | h
  · exact (toReal_sub h).symm.le
  · exact le_trans (sub_nonpos.mpr (toReal_mono h)) (toReal_nonneg _)

section Arithmetic

variable {x y : ℝ} {a b : ℕ}

private lemma IsUpper.refl (a : ℕ) : IsUpper (toReal a) a := ⟨toReal_nonneg _, le_rfl⟩

private lemma IsLower.refl (a : ℕ) : IsLower (toReal a) a := le_rfl

private lemma IsLower.nonneg (h : IsLower x a) : 0 ≤ x := le_trans (toReal_nonneg a) h

private lemma IsLower.one : IsLower 1 scale := toReal_scale.le

private lemma IsUpper.one : IsUpper 1 scale := ⟨zero_le_one, toReal_scale.ge⟩

private lemma IsUpper.add (hx : IsUpper x a) (hy : IsUpper y b) : IsUpper (x + y) (a + b) :=
  ⟨add_nonneg hx.1 hy.1, by rw [toReal_add]; exact add_le_add hx.2 hy.2⟩

private lemma IsLower.add (hx : IsLower x a) (hy : IsLower y b) : IsLower (x + y) (a + b) := by
  rw [IsLower, toReal_add]
  exact add_le_add hx hy

private lemma IsUpper.sub (hx : IsUpper x a) (hy : IsLower y b) (h : y ≤ x) :
    IsUpper (x - y) (a - b) :=
  ⟨sub_nonneg.mpr h, (sub_le_sub hx.2 hy).trans (toReal_sub_le a b)⟩

private lemma IsLower.sub (hx : IsLower x a) (hy : IsUpper y b) (h : y ≤ x) :
    IsLower (x - y) (a - b) := by
  rcases le_total b a with h' | h'
  · rw [IsLower, toReal_sub h']
    exact sub_le_sub hx hy.2
  · rw [IsLower, Nat.sub_eq_zero_of_le h', toReal_zero]
    exact sub_nonneg.mpr h

private lemma div_mul_le (a b : ℕ) : ((Nat.div a b : ℕ) : ℝ) * b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

private lemma le_ceilDiv_mul (a b : ℕ) (hb : 0 < b) : (a : ℝ) ≤ (a ⌈/⌉ b : ℕ) * b := by
  have h := Nat.mod_add_div (a + b - 1) b
  have h' := Nat.mod_lt (a + b - 1) hb
  have h'' : a ≤ (a + b - 1) / b * b := by rw [mul_comm]; omega
  exact_mod_cast h''

private lemma IsUpper.mul (hx : IsUpper x a) (hy : IsUpper y b) :
    IsUpper (x * y) (mulUp a b) := by
  refine ⟨mul_nonneg hx.1 hy.1, (mul_le_mul hx.2 hy.2 hy.1 (toReal_nonneg _)).trans ?_⟩
  have h := le_ceilDiv_mul (Nat.mul a b) scale (by decide)
  have h' : ((Nat.mul a b : ℕ) : ℝ) = a * b := Nat.cast_mul a b
  rw [h'] at h
  unfold toReal mulUp
  have := scale_pos
  field_simp
  rwa [mul_comm (scale : ℝ)]

private lemma IsLower.mul (hx : IsLower x a) (hy : IsLower y b) :
    IsLower (x * y) (mulDown a b) := by
  apply le_trans _ (mul_le_mul hx hy (toReal_nonneg _) hx.nonneg)
  have h := div_mul_le (Nat.mul a b) scale
  have h' : ((Nat.mul a b : ℕ) : ℝ) = a * b := Nat.cast_mul a b
  rw [h'] at h
  unfold toReal mulDown
  have := scale_pos
  field_simp
  exact h

private lemma IsUpper.sq (hx : IsUpper x a) : IsUpper (x ^ 2) (mulUp a a) := by
  rw [pow_two]
  exact hx.mul hx

private lemma IsLower.sq (hx : IsLower x a) : IsLower (x ^ 2) (mulDown a a) := by
  rw [pow_two]
  exact hx.mul hx

private lemma IsUpper.div (hx : IsUpper x a) (hy : IsLower y b) (hb : 0 < b) :
    IsUpper (x / y) (divUp a b) := by
  have h0 : 0 < toReal b := by have := scale_pos; unfold toReal; positivity
  refine ⟨div_nonneg hx.1 hy.nonneg, ((div_le_div_of_nonneg_right hx.2 hy.nonneg).trans
    (div_le_div_of_nonneg_left (toReal_nonneg _) h0 hy)).trans ?_⟩
  have h := le_ceilDiv_mul (Nat.mul a scale) b hb
  have h' : ((Nat.mul a scale : ℕ) : ℝ) = a * scale := Nat.cast_mul a scale
  rw [h'] at h
  unfold toReal divUp
  have := scale_pos
  field_simp
  rwa [mul_comm (b : ℝ)]

private lemma IsLower.div (hx : IsLower x a) (hy : IsUpper y b) (hy' : 0 < y) :
    IsLower (x / y) (divDown a b) := by
  have h0 := hy'.trans_le hy.2
  apply le_trans _ ((div_le_div_of_nonneg_left (toReal_nonneg _) hy' hy.2).trans
    (div_le_div_of_nonneg_right hx hy.1))
  have h := div_mul_le (Nat.mul a scale) b
  have h' : ((Nat.mul a scale : ℕ) : ℝ) = a * scale := Nat.cast_mul a scale
  rw [h'] at h
  have hb : 0 < (b : ℝ) := by
    by_contra! hh
    exact h0.not_ge (div_nonpos_of_nonpos_of_nonneg hh scale_pos.le)
  unfold toReal divDown
  have := scale_pos
  field_simp
  rwa [mul_comm (scale : ℝ)]

private lemma IsUpper.nat_mul (hx : IsUpper x a) (k : ℕ) : IsUpper ((k : ℝ) * x) (k * a) := by
  refine ⟨mul_nonneg (by positivity) hx.1, ?_⟩
  rw [toReal, Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx.2 (by positivity)

private lemma IsLower.nat_mul (hx : IsLower x a) (k : ℕ) : IsLower ((k : ℝ) * x) (k * a) := by
  rw [IsLower, toReal, Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

private lemma IsUpper.div_nat (hx : IsUpper x a) {k : ℕ} (hk : 0 < k) :
    IsUpper (x / k) (a ⌈/⌉ k) := by
  refine ⟨div_nonneg hx.1 (by positivity),
    (div_le_div_of_nonneg_right hx.2 (by positivity : (0 : ℝ) ≤ k)).trans ?_⟩
  have := scale_pos
  unfold toReal
  field_simp
  rw [mul_comm (k : ℝ)]
  exact le_ceilDiv_mul a k hk

private lemma IsLower.div_nat (hx : IsLower x a) {k : ℕ} (hk : 0 < k) :
    IsLower (x / k) (Nat.div a k) := by
  apply le_trans _ (div_le_div_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ k))
  have := scale_pos
  unfold toReal
  field_simp
  exact div_mul_le a k

private lemma IsUpper.mono (ha : IsUpper x a) (h : a ≤ b) : IsUpper x b :=
  ⟨ha.1, ha.2.trans (toReal_mono h)⟩

private lemma IsLower.anti (ha : IsLower x a) (h : b ≤ a) : IsLower x b := (toReal_mono h).trans ha

private lemma IsLower.min (hx : IsLower x a) (hy : IsLower y b) :
    IsLower (min x y) (Nat.min a b) :=
  le_min (hx.anti (Nat.min_le_left _ _)) (hy.anti (Nat.min_le_right _ _))

private lemma IsUpper.min (hx : IsUpper x a) (hy : IsUpper y b) :
    IsUpper (min x y) (Nat.min a b) := by
  refine ⟨le_min hx.1 hy.1, ?_⟩
  rcases le_total a b with h | h
  · rw [show Nat.min a b = a from Nat.min_eq_left h]
    exact (min_le_left _ _).trans hx.2
  · rw [show Nat.min a b = b from Nat.min_eq_right h]
    exact (min_le_right _ _).trans hy.2

private lemma isLower_pi : IsLower π piDown := by
  have := pi_gt_d4
  norm_num [IsLower, toReal, piDown, scale]
  linarith

private lemma isUpper_pi : IsUpper π piUp := by
  have := pi_lt_d4
  refine ⟨pi_pos.le, ?_⟩
  norm_num [toReal, piUp, scale]
  linarith

/-- One step of Newton's iteration with quotients rounded up gives an upper bound for the square
root, and a positive number, from any positive number. -/
private lemma IsUpper.sqrt_step (ha : IsUpper x a) {z : ℕ} (hz : 0 < z) :
    IsUpper (√x) (Nat.add z (divUp a z) ⌈/⌉ 2) ∧
      0 < Nat.add z (divUp a z) ⌈/⌉ 2 := by
  have hy : 0 < toReal z := by have := scale_pos; unfold toReal; positivity
  have h : √x ≤ (toReal z + x / toReal z) / 2 := by
    field_simp
    nlinarith [sq_nonneg (√x - toReal z), Real.sq_sqrt ha.1]
  have h' := ((IsUpper.refl z).add (ha.div (IsLower.refl _) hz)).div_nat (by decide : 0 < 2)
  norm_num only [Nat.cast_ofNat] at h'
  refine ⟨⟨Real.sqrt_nonneg _, h.trans h'.2⟩, Nat.div_pos ?_ two_pos⟩
  change 2 ≤ z + divUp a z + 2 - 1
  omega

private lemma IsUpper.sqrt (ha : IsUpper x a) : IsUpper (√x) (sqrtUp a) := by
  have h0 : 0 < Nat.add a scale ⌈/⌉ 2 := by
    refine Nat.div_pos ?_ two_pos
    change 2 ≤ a + 100000000000000 + 2 - 1
    omega
  exact (ha.sqrt_step (ha.sqrt_step (ha.sqrt_step (ha.sqrt_step
    (ha.sqrt_step h0).2).2).2).2).1

private lemma IsUpper.pow_sixteen (ha : IsUpper x a) :
    IsUpper (x ^ 16) (Nat.pow a 16 ⌈/⌉ Nat.pow scale 15) := by
  refine ⟨pow_nonneg ha.1 _, (pow_le_pow_left₀ ha.1 ha.2 16).trans ?_⟩
  have h := le_ceilDiv_mul (Nat.pow a 16) (Nat.pow scale 15) (by decide)
  have h1 : ((Nat.pow a 16 : ℕ) : ℝ) = (a : ℝ) ^ 16 := Nat.cast_pow a 16
  have h2 : ((Nat.pow scale 15 : ℕ) : ℝ) = (scale : ℝ) ^ 15 := Nat.cast_pow scale 15
  rw [h1, h2] at h
  have := scale_pos
  unfold toReal
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (a : ℝ) ^ 16 * scale ≤ ((Nat.pow a 16 ⌈/⌉ Nat.pow scale 15 : ℕ) * scale ^ 15) * scale := by
        gcongr
    _ = _ := by ring

/-- A fixed-point lower bound for `x` gives a fixed-point upper bound for `exp (-x)`. -/
private lemma IsLower.exp_neg (ha : IsLower x a) : IsUpper (exp (-x)) (expNegUp a) := by
  have h1 := IsLower.one.add (ha.div_nat (by decide : 0 < 4096))
  norm_num only [Nat.cast_ofNat] at h1
  have h2 : IsLower (exp (x / 4096)) (scale + Nat.div a 4096) :=
    le_trans h1 (by linarith [add_one_le_exp (x / 4096)])
  have he := (IsUpper.one.div h2
    (Nat.add_pos_left (by decide : 0 < scale) _)).pow_sixteen.pow_sixteen.pow_sixteen
  rw [one_div, ← Real.exp_neg, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul,
    show ((16 * 16 * 16 : ℕ) : ℝ) * -(x / 4096) = -x by norm_num; ring] at he
  exact he

private lemma IsLower.half (hx : IsLower x a) : IsLower (x / 2) (Nat.div a 2) := by
  simpa only [Nat.cast_ofNat] using hx.div_nat (by decide : 0 < 2)

private lemma IsUpper.half (hx : IsUpper x a) : IsUpper (x / 2) (a ⌈/⌉ 2) := by
  simpa only [Nat.cast_ofNat] using hx.div_nat (by decide : 0 < 2)

private lemma IsUpper.two_mul (hx : IsUpper x a) : IsUpper (2 * x) (2 * a) := by
  simpa only [Nat.cast_ofNat] using hx.nat_mul 2

private lemma IsLower.two_mul (hx : IsLower x a) : IsLower (2 * x) (2 * a) := by
  simpa only [Nat.cast_ofNat] using hx.nat_mul 2

private lemma IsUpper.three_mul (hx : IsUpper x a) : IsUpper (3 * x) (3 * a) := by
  simpa only [Nat.cast_ofNat] using hx.nat_mul 3

private lemma IsUpper.cube (hx : IsUpper x a) : IsUpper (x ^ 3) (mulUp (mulUp a a) a) := by
  rw [pow_succ]
  exact hx.sq.mul hx

private lemma IsUpper.two : IsUpper 2 (2 * scale) := by
  simpa only [mul_one] using IsUpper.one.two_mul

/-! ### Soundness of the bounds on a cell -/

private lemma isUpper_kernelWeight (ha : IsLower x a) (hb : IsUpper x b) (hl : x ≤ 1) :
    IsUpper (kernelWeight x) (kernelWeightUp a b) := by
  have ht := IsUpper.one.sub ha hl
  have hp : 0 < scale + a := Nat.add_pos_left (by decide : 0 < scale) a
  have hr := (IsUpper.two.div (IsLower.one.add ha) hp).add ht.three_mul.half
  have hi := (hb.mul hr).div isLower_pi (by decide)
  rw [show 3 * (1 - x) / 2 = 3 / 2 * (1 - x) by ring] at hi
  exact (ht.sq.add hi.sq).sqrt

/-- The polynomial `(1 - x) ^ 2 * (1 + 2 * x * (1 - x))` is nonincreasing on `[0, 1]`. -/
private lemma shape_polynomial_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (1 - t) ^ 2 * (1 + 2 * t * (1 - t)) ≤ (1 - s) ^ 2 * (1 + 2 * s * (1 - s)) := by
  have h0 : 0 ≤ t := hs.trans hst
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht
  have h2 : 0 ≤ 1 - s := by linarith
  have h : 0 ≤ (t - s) * ((1 - s) * t + (1 - t) * s + 2 * (1 - s) * (1 - t) * t +
      2 * (1 - s) ^ 2 * s + 2 * (1 - s) * (1 - t) * s + 2 * (1 - t) ^ 2 * t) :=
    mul_nonneg (sub_nonneg.mpr hst) (by positivity)
  linarith

private lemma isLower_modulusShape (hx : IsUpper x a) (hl : x ≤ 1) :
    IsLower (modulusShape x) (modulusShapeDown a) := by
  have h1 : IsUpper (1273 / 1000) 127300000000000 := by norm_num [IsUpper, toReal, scale]
  have h2 : IsLower (1 - 1273 / 1000 * (3 / 5)) 23620000000000 := by
    norm_num [IsLower, toReal, scale]
  have h3 (hs : x ≤ 3 / 5) : 1 - 1273 / 1000 * (3 / 5) ≤ 1 - 1273 / 1000 * x := by linarith
  unfold modulusShapeDown modulusShape
  cases h : Nat.ble (5 * a) (3 * scale)
  · rw [Bool.cond_false]
    rcases le_total a scale with ha | ha
    · have ha' : toReal a ≤ 1 := (toReal_mono ha).trans toReal_scale.le
      have hd := IsLower.one.sub (IsUpper.refl a) ha'
      have hn := hd.sq.mul (IsLower.one.add ((IsLower.refl a).mul hd).two_mul)
      rw [← mul_assoc] at hn
      split_ifs with hs
      · exact (h2.anti (Nat.min_le_left _ _)).trans (h3 hs)
      · exact (hn.anti (Nat.min_le_right _ _)).trans (shape_polynomial_le hx.1 hx.2 ha')
    · have h0 : scale - a = 0 := Nat.sub_eq_zero_of_le ha
      have h4 : mulDown (mulDown (scale - a) (scale - a))
          (scale + 2 * mulDown a (scale - a)) = 0 := by
        rw [h0, mulDown, show mulDown 0 0 = 0 by decide]
        exact (congrArg (Nat.div · scale) (Nat.zero_mul _)).trans (Nat.zero_div _)
      have h5 : 0 ≤ 1 - x := sub_nonneg.mpr hl
      have h6 := hx.1
      refine ((IsLower.refl 0).anti ((Nat.min_le_right _ _).trans h4.le)).trans ?_
      rw [toReal_zero]
      split_ifs with hs
      · linarith
      · positivity
  · have ha : toReal a ≤ 3 / 5 := by
      have hh : (5 : ℝ) * (a : ℝ) ≤ 3 * (scale : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h
      rw [toReal, div_le_iff₀ scale_pos]
      linarith
    rw [Bool.cond_true, ite_eq_left (hx.2.trans ha)]
    exact IsLower.one.sub (h1.mul hx) (by linarith [hx.2])

private lemma isLower_negLogRatio (h : IsLower x a) (hl : x ≤ 1) :
    IsLower (negLogRatio x) (negLogRatioDown a) := by
  have hp : 0 < 2 - x := by linarith
  have hr : IsLower (x / (2 - x)) (divDown a (2 * scale - a)) :=
    h.div (IsUpper.two.sub h (by linarith)) hp
  have hd := (IsLower.one.add hr).mul ((IsLower.one.add (hr.sq.div_nat (by decide : 0 < 3))).add
    (hr.sq.sq.div_nat (by decide : 0 < 5)))
  norm_num only [Nat.cast_ofNat] at hd
  rw [show 1 + x / (2 - x) = 2 / (2 - x) by field_simp; ring, ← pow_mul] at hd
  exact hd

private lemma isLower_decayRate {l t : ℝ} {c k : ℕ} (ha : IsLower t a) (hb : IsUpper t b)
    (ht : t ≤ 1) (hc : IsLower l c) (hk : IsUpper l k) (hl : l ≤ 1) :
    IsLower (decayRate ((l * (π * t)) ^ 2) (modulusShape ((1 + l) * t / 2)))
      (decayRateDown c k a b) := by
  have hs := isLower_modulusShape (((IsUpper.one.add hk).mul hb).half)
    (by nlinarith [hb.1, hk.1])
  have hp := ((hc.mul (isLower_pi.mul ha)).sq.mul hs).min IsLower.one
  exact IsLower.one.min (hs.mul (isLower_negLogRatio hp (min_le_right _ _)))

private lemma isUpper_normalCharFun (h : IsLower x a) :
    IsUpper (normalCharFun x) (expNegUp (Nat.div (mulDown a a) 2)) := by
  rw [normalCharFun, neg_div]
  exact h.sq.half.exp_neg

private lemma envelope_le_toReal {m l t : ℝ} {p q c k : ℕ} (hp : IsLower m p) (hq : IsUpper m q)
    (hc : IsLower l c) (hk : IsUpper l k) (hl : l ≤ 1) (hlm : l ≤ m) (ha : IsLower t a)
    (hb : IsUpper t b) (ht : 0 < t) (ht' : t ≤ 1) :
    envelope m l t ≤ toReal (envelopeUp p q c k a b) := by
  have hx := isLower_pi.mul ha
  have hx' := isUpper_pi.mul hb
  have hr := isLower_decayRate ha hb ht' hc hk hl
  have hw := isUpper_kernelWeight (IsLower.one.sub hb ht') (IsUpper.one.sub ha ht') (by linarith)
  have hg := isUpper_normalCharFun (hp.mul hx)
  have hsq := hp.sq.sub hk.sq (by nlinarith [hk.1])
  have h1 := ((hsq.mul hx.sq).mul hr).half.exp_neg
  rw [← neg_div, ← neg_mul, ← neg_mul] at h1
  have h2 := (((IsUpper.one.sub ha ht').mul hw).mul hq.sq).mul isUpper_pi.cube
  have h3 := (h2.mul hb.sq).div_nat (by decide : 0 < 6)
  have h4 := (hk.sq.three_mul.mul hx').div_nat (by decide : 0 < 4)
  norm_num only [Nat.cast_ofNat] at h3 h4
  have h5 := ((h3.mul (IsUpper.one.add h4.sq).sqrt).mul h1).add
    ((isUpper_kernelWeight ha hb ht').mul hg)
  unfold envelope envelopeUp
  dsimp only
  cases h : Nat.beq (mulDown piDown a) 0
  · have hx0 : 0 < mulDown piDown a := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h)
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · exact absurd hx0 (by decide)
      · exact h0
    have h6 := ((hp.mul hx).sq.mul hr).half.exp_neg
    rw [← neg_div, ← neg_mul] at h6
    have h7 := ((((IsUpper.one.sub ha ht').div ha ha0).mul hw).mul h6).add (hg.div hx hx0)
    rw [Bool.cond_false]
    exact (h7.min h5).2
  · rw [Bool.cond_true]
    exact le_trans (min_le_right _ _) h5.2

private lemma isUpper_tail {m : ℝ} {p : ℕ} (hm : IsLower m p) (hp : scale ≤ 2 * p) :
    IsUpper (normalCharFun (π * m) / (π * (π * m) ^ 2)) (tailUp p) := by
  have hx := isLower_pi.mul hm
  apply (isUpper_normalCharFun hx).div (isLower_pi.mul hx.sq)
  have hq : 50000000000000 ≤ p := by
    have : 100000000000000 ≤ 2 * p := hp
    omega
  have mon {a b c : ℕ} (h : a ≤ b) : mulDown c a ≤ mulDown c b :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have h1 := mon (c := piDown) hq
  exact lt_of_lt_of_le
    (by decide : 0 < mulDown piDown (mulDown (mulDown piDown 50000000000000)
      (mulDown piDown 50000000000000)))
    (mon (Nat.div_le_div_right (Nat.mul_le_mul h1 h1)))

end Arithmetic

/-! ### Soundness of the upper sums -/

/-- The pair `(m, l)` lies in the box with corners `(p, c)` and `(q, k)`, in units of `10 ^ (-14)`,
and satisfies `l ≤ 1` and `l ≤ m`. -/
private structure InBox (m l : ℝ) (p q c k : ℕ) : Prop where
  le_m : IsLower m p
  m_le : IsUpper m q
  le_l : IsLower l c
  l_le : IsUpper l k
  l_le_one : l ≤ 1
  l_le_m : l ≤ m

/-- Some function is integrable from `a / 10 ^ 14` to `b / 10 ^ 14`, is there at least the envelope
at `m` and `l`, and has an integral of at most `z / 10 ^ 14`. -/
private def HasUpperSum (m l : ℝ) (a b z : ℕ) : Prop :=
  ∃ E : ℝ → ℝ, IntegrableOn E (Ioc (toReal a) (toReal b)) ∧
    (∀ t ∈ Ioc (toReal a) (toReal b), envelope m l t ≤ E t) ∧
      (∫ t in Ioc (toReal a) (toReal b), E t) ≤ toReal z

section UpperSums

variable {m l : ℝ} {p q c k a b : ℕ}

private lemma HasUpperSum.join {r z w : ℕ} (har : a ≤ r) (hrb : r ≤ b)
    (hL : HasUpperSum m l a r z) (hR : HasUpperSum m l r b w) : HasUpperSum m l a b (z + w) := by
  obtain ⟨F, hF, hf, hu⟩ := hL
  obtain ⟨G, hG, hg, hv⟩ := hR
  let E := fun t => if t ≤ toReal r then F t else G t
  have he : EqOn E F (Ioc (toReal a) (toReal r)) := fun t ht => ite_eq_left ht.2
  have he' : EqOn E G (Ioc (toReal r) (toReal b)) := fun t ht => ite_eq_right (not_le.mpr ht.1)
  have hi := (integrableOn_congr_fun he measurableSet_Ioc).mpr hF
  have hi' := (integrableOn_congr_fun he' measurableSet_Ioc).mpr hG
  have h := Ioc_union_Ioc_eq_Ioc (toReal_mono har) (toReal_mono hrb)
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [← h, integrableOn_union]
    exact ⟨hi, hi'⟩
  · rw [← h]
    rintro t (ht | ht)
    · rw [he ht]
      exact hf t ht
    · rw [he' ht]
      exact hg t ht
  · have hd : Disjoint (Ioc (toReal a) (toReal r)) (Ioc (toReal r) (toReal b)) :=
      disjoint_left.mpr fun t h1 h2 => h2.1.not_ge h1.2
    rw [← h, setIntegral_union hd measurableSet_Ioc hi hi',
      setIntegral_congr_fun measurableSet_Ioc he, setIntegral_congr_fun measurableSet_Ioc he',
      toReal_add]
    exact add_le_add hu hv

private lemma hasUpperSum_blockSum (h : InBox m l p q c k) (n : ℕ) (hab : a ≤ b)
    (hb : b ≤ scale) : HasUpperSum m l a b (blockSum p q c k n a b) := by
  induction n generalizing a b with
  | zero =>
    refine ⟨fun _ => toReal (envelopeUp p q c k a b), integrable_const _, ?_, ?_⟩
    · intro t ht
      have hp := (toReal_nonneg _).trans_lt ht.1
      exact envelope_le_toReal h.le_m h.m_le h.le_l h.l_le h.l_le_one h.l_le_m ht.1.le
        ⟨hp.le, ht.2⟩ hp (ht.2.trans ((toReal_mono hb).trans toReal_scale.le))
    · rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul,
        max_eq_left (sub_nonneg.mpr (toReal_mono hab)), ← toReal_sub hab]
      exact ((IsUpper.refl _).mul (IsUpper.refl _)).2
  | succ n ih =>
    have h1 : a ≤ (a + b) / 2 := by omega
    have h2 : (a + b) / 2 ≤ b := by omega
    exact HasUpperSum.join h1 h2 (ih h1 (h2.trans hb)) (ih h2 hb)

private lemma exists_hasUpperSum_gridSum (h : InBox m l p q c k) (n j r : ℕ) (hr : r ≤ scale) :
    ∃ z w, HasUpperSum m l 0 r z ∧ HasUpperSum m l (scale - r) scale w ∧
      z + w = gridSum p q c k n j r := by
  induction j generalizing r with
  | zero =>
    exact ⟨_, _, hasUpperSum_blockSum h n (Nat.zero_le _) hr,
      hasUpperSum_blockSum h n (Nat.sub_le _ _) le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨z, w, hz, hw, he⟩ := ih (r / 2) (by omega)
    have h1 : r / 2 ≤ r := by omega
    have h2 : scale - r ≤ scale - r / 2 := by omega
    refine ⟨_, _, hz.join (Nat.zero_le _) h1 (hasUpperSum_blockSum h n h1 hr),
      (hasUpperSum_blockSum h n h2 (Nat.sub_le _ _)).join h2 (Nat.sub_le _ _) hw, ?_⟩
    change _ = gridSum p q c k n j (r / 2) + (blockSum p q c k n (r / 2) r +
      blockSum p q c k n (scale - r) (scale - r / 2))
    rw [← he]
    omega

private lemma hasIntegralBound_of_gridSum_le (h : InBox m l p q c k) (hp : scale ≤ 2 * p)
    (hm : 0 < m) {n j : ℕ}
    (ht : mulUp q (gridSum p q c k n j (Nat.div scale 2) + tailUp p) ≤ 51290000000000) :
    HasIntegralBound m l := by
  obtain ⟨z, w, hz, hw, he⟩ := exists_hasUpperSum_gridSum h n j (Nat.div scale 2)
    (Nat.div_le_self _ _)
  rw [show scale - Nat.div scale 2 = Nat.div scale 2 by decide] at hw
  have ha := hz.join (Nat.zero_le _) (Nat.div_le_self _ _) hw
  rw [he] at ha
  obtain ⟨E, hi, hb, hu⟩ := ha
  rw [toReal_zero, toReal_scale] at hi hb hu
  refine ⟨E, hi.mono_set Ioo_subset_Ioc_self, fun t ht => hb t (Ioo_subset_Ioc_self ht), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, le_div_iff₀ hm, mul_comm]
  have hv := (IsUpper.refl (gridSum p q c k n j (Nat.div scale 2))).add (isUpper_tail h.le_m hp)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hu _) hm.le)
  apply le_trans ((h.m_le.mul hv).mono ht).2
  norm_num [toReal, scale]

/-! ### Soundness of the checks -/

/-- Let `i` be the quotient of `p * p - 1` by `k * k` in the natural numbers. If
`q ^ 2 < (i + 1) * c ^ 2`, then `m ^ 2` is not a natural multiple of `l ^ 2` for any pair `(m, l)`
in the box with `0 < m`. -/
private lemma InBox.sq_ne (h : InBox m l p q c k) (hm : 0 < m)
    (hi : q * q < (Nat.div (p * p - 1) (k * k) + 1) * (c * c)) (j : ℕ) : m ^ 2 ≠ j * l ^ 2 := by
  intro hr
  have h0 := pow_pos scale_pos 2
  have h1 : Nat.div (p * p - 1) (k * k) * (k * k) ≤ p * p - 1 := Nat.div_mul_le_self _ _
  generalize Nat.div (p * p - 1) (k * k) = i at hi h1
  rcases le_or_gt j i with hj | hj
  · have h2 : m ^ 2 ≤ i * toReal k ^ 2 := by
      rw [hr]
      gcongr
      · exact h.l_le.1
      · exact h.l_le.2
    have h3 : (i : ℝ) * toReal k ^ 2 ≤ ((p * p - 1 : ℕ) : ℝ) / scale ^ 2 := by
      rw [toReal, div_pow, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ h0.le
      rw [pow_two]
      exact_mod_cast h1
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp only [mul_zero, Nat.zero_sub, Nat.cast_zero, zero_div] at h3
      exact (pow_pos hm 2).not_ge (h2.trans h3)
    · have h4 : ((p * p - 1 : ℕ) : ℝ) / scale ^ 2 < toReal p ^ 2 := by
        rw [toReal, div_pow]
        apply div_lt_div_of_pos_right _ h0
        rw [pow_two]
        exact_mod_cast Nat.sub_lt (Nat.mul_pos hp hp) one_pos
      exact h4.not_ge ((pow_le_pow_left₀ (toReal_nonneg _) h.le_m 2).trans (h2.trans h3))
  · have h2 : ((i : ℝ) + 1) * toReal c ^ 2 ≤ m ^ 2 := by
      rw [hr]
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj
      gcongr
      · exact toReal_nonneg _
      · exact h.le_l
    have h3 : toReal q ^ 2 < ((i : ℝ) + 1) * toReal c ^ 2 := by
      rw [toReal, toReal, div_pow, div_pow, ← mul_div_assoc]
      apply div_lt_div_of_pos_right _ h0
      rw [pow_two, pow_two]
      exact_mod_cast hi
    exact h3.not_ge (h2.trans (pow_le_pow_left₀ hm.le h.m_le.2 2))

private lemma hasIntegralBound_of_checkBox {n j : ℕ} (hb : checkBox p q c k n j = true)
    (h : InBox m l p q c k) (hm : 0 < m) (hr : ∃ i : ℕ, m ^ 2 = i * l ^ 2) :
    HasIntegralBound m l := by
  rw [checkBox, Bool.or_eq_true, Bool.and_eq_true] at hb
  rcases hb with hb | ⟨hp, ht⟩
  · obtain ⟨i, hi⟩ := hr
    exact absurd hi (h.sq_ne hm (Nat.le_of_ble_eq_true hb) i)
  · exact hasIntegralBound_of_gridSum_le h (Nat.le_of_ble_eq_true hp) hm
      (Nat.le_of_ble_eq_true ht)

private lemma hasIntegralBound_of_checkRow {boxes : List (ℕ × ℕ × ℕ)}
    (hb : checkRow c k q p boxes = true) (hp : IsLower m p) (hq : m < toReal q)
    (hc : IsLower l c) (hk : IsUpper l k) (hl : l ≤ 1) (hlm : l ≤ m) (hm : 0 < m)
    (hr : ∃ i : ℕ, m ^ 2 = i * l ^ 2) : HasIntegralBound m l := by
  induction boxes generalizing p with
  | nil =>
    rw [checkRow] at hb
    rw [Nat.eq_of_beq_eq_true hb] at hp
    exact absurd hq (not_lt.mpr hp)
  | cons box boxes ih =>
    obtain ⟨r, n, j⟩ := box
    rw [checkRow, Bool.and_eq_true] at hb
    rcases le_total m (toReal r) with h | h
    · exact hasIntegralBound_of_checkBox hb.1 ⟨hp, ⟨hm.le, h⟩, hc, hk, hl, hlm⟩ hm hr
    · exact ih hb.2 h

private lemma hasIntegralBound_of_stripChecked {rows : List (ℕ × List (ℕ × ℕ × ℕ))}
    (hb : StripChecked p q c rows) (hp : IsLower m p) (hq : m < toReal q) (hc : toReal c < l)
    (hl : l ≤ 1) (hlm : l ≤ m) (hr : ∃ i : ℕ, m ^ 2 = i * l ^ 2) : HasIntegralBound m l := by
  induction rows generalizing c with
  | nil =>
    rw [StripChecked] at hb
    rw [hb, toReal_scale] at hc
    exact absurd hc (not_lt.mpr hl)
  | cons row rows ih =>
    obtain ⟨k, boxes⟩ := row
    rw [StripChecked] at hb
    have h0 := (toReal_nonneg c).trans_lt hc
    rcases le_or_gt l (toReal k) with h | h
    · exact hasIntegralBound_of_checkRow hb.1 hp hq hc.le ⟨h0.le, h⟩ hl hlm (h0.trans_le hlm) hr
    · exact ih hb.2 h

end UpperSums

/-- **Soundness of the checks.** Suppose that a table for the range from $p$ to $q$ is checked. Let
$m$ and $l$ be real numbers with $p \le 10^{14} m < q$, $0 < l \le 1$ and $l \le m$, such that $m^2$
is a natural multiple of $l^2$. Then the envelope has the integral bound at $m$ and $l$. -/
theorem hasIntegralBound_of_tableChecked {p q : ℕ}
    {table : List (ℕ × List (ℕ × List (ℕ × ℕ × ℕ)))} (ht : TableChecked q p table) {m l : ℝ}
    (hp : (p : ℝ) / scale ≤ m) (hq : m < (q : ℝ) / scale) (hl : 0 < l) (hl' : l ≤ 1) (hlm : l ≤ m)
    (hr : ∃ i : ℕ, m ^ 2 = i * l ^ 2) : HasIntegralBound m l := by
  induction table generalizing p with
  | nil =>
    rw [TableChecked] at ht
    rw [ht] at hp
    exact absurd hq (not_lt.mpr hp)
  | cons strip strips ih =>
    obtain ⟨r, rows⟩ := strip
    rw [TableChecked] at ht
    rcases lt_or_ge m ((r : ℝ) / scale) with h | h
    · exact hasIntegralBound_of_stripChecked ht.1 hp h (by rwa [toReal_zero]) hl' hlm hr
    · exact ih ht.2 h

end MathlibExt.Probability.BerryEsseenUpperBound

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# q-hypergeometric terms and q-proper hypergeometric terms

A sequence `t` on the integers `k ≥ k₀` is `q`-hypergeometric if it eventually satisfies a
first-order recurrence with the denominator cleared: there are polynomials `p` and `s` with `s ≠ 0`
and an integer `N ≥ k₀` such that `s (q ^ k) * t (k + 1) = p (q ^ k) * t k` for every `k ≥ N` with
`s (q ^ k) ≠ 0`. Unlike the ratio `t (k + 1) / t k`, the recurrence also constrains `t` at its
zeros: the indicator of the even integers has ratio `0` wherever the ratio is defined, but it is not
`q`-hypergeometric.

A function of two integers `n` and `k` on a set of pairs of integers is `q`-proper hypergeometric if
at every point of the set it is the product of a polynomial in `q ^ n` and `q ^ k`, a ratio of
finite products of `q`-Pochhammer symbols whose indices are integer-affine, that is, of the form
`a * n + b * k + c` with integers `a`, `b` and `c`, a power of `q` with quadratic exponent, and a
power `ξ ^ k`. The formula has to make sense at every point of the set; see `IsQProperTerm`.

The coefficient field `K` has characteristic zero and contains the base `q`, which is nonzero and
not a root of unity. This covers a scalar `q` in a field, and also an indeterminate `q` over a field
`K₀`: there `K` is `RatFunc K₀` and `q` is `RatFunc.X`, by `RatFunc.X_ne_zero` and
`not_isOfFinOrder_ratFunc_X`.

## Main definitions

* `qPochhammerInt a q m`: the `q`-Pochhammer symbol `(a; q)_m` for an integer `m`.
* `IsQHypergeometricTerm`: `q`-hypergeometric terms on an integer tail.
* `IsQProperTerm`: `q`-proper hypergeometric terms on a set of pairs of integers.

## Main results

* `isQHypergeometricTerm_iff`: the recurrence can be taken with a denominator `s (q ^ k)` that is
  nonzero at every index `k` from some `N ≥ k₀` onwards.
* `IsQProperTerm.isQHypergeometricTerm_right`, `IsQProperTerm.isQHypergeometricTerm_left`: fixing
  one variable of a `q`-proper term gives a `q`-hypergeometric term in the other on every integer
  tail that the slice of the domain contains. For fixed `n` the hypothesis is that `(n, k)` is in
  the domain for every `k ≥ k₀`, and for fixed `k` that `(n, k)` is in the domain for every
  `n ≥ n₀`. No slice of the domain `{(n, k) | Even (n + k)}` contains such a tail.

## References

* [G. Gasper and M. Rahman, *Basic Hypergeometric Series* (§1.2)][gasper2004basic]
  (not read; unverified).
* [T. H. Koornwinder, *On Zeilberger's algorithm and its q-analogue*
  (§2)][koornwinder1993zeilberger] (not read; unverified).
* [H. S. Wilf and D. Zeilberger, *An algorithmic proof theory for hypergeometric (ordinary and "q")
  multisum/integral identities* (§5)][wilf1992algorithmic] (not read; unverified).
* Wikipedia, *q-Pochhammer symbol* (Identities), https://en.wikipedia.org/wiki/Q-Pochhammer_symbol,
  for negative indices.
-/

@[expose] public section

open Filter Finset Polynomial

namespace MetaMathlibExt

variable {K : Type*} [Field K] {k₀ : ℤ}

/-- **The $q$-Pochhammer symbol at an integer index.** Let $a$ and $q$ be elements of a field. For
an integer $m \ge 0$,

$$(a; q)_m = \prod_{j=0}^{m-1} (1 - a q^j), \qquad
(a; q)_{-m} = \prod_{j=1}^{m} \frac{1}{1 - a q^{-j}}.$$

No condition is imposed on $a$ and $q$, and division by zero gives $0$. So the symbol is $0$ at a
negative index where some factor $1 - a q^{-j}$ vanishes. There its reciprocal is $0$ too, which is
the value of the product of the factors $1 - a q^{-j}$. For $a = q \ne 0$ this is the convention
$1/(q; q)_{-m} = 0$ for $m \ge 1$.

Source: [G. Gasper and M. Rahman, *Basic Hypergeometric Series* (§1.2)][gasper2004basic]
(not read; unverified); Wikipedia, *q-Pochhammer symbol* (Identities),
https://en.wikipedia.org/wiki/Q-Pochhammer_symbol, for negative indices. -/
def qPochhammerInt (a q : K) : ℤ → K
  | (m : ℕ) => ∏ j ∈ range m, (1 - a * q ^ j)
  | .negSucc m => (∏ j ∈ range (m + 1), (1 - a / q ^ (j + 1)))⁻¹

/-- **The $q$-Pochhammer symbol at a natural index.** For all elements $a$ and $q$ of a field and
every natural number $m$, the symbol `MetaMathlibExt.qPochhammerInt` satisfies
$(a; q)_m = \prod_{j=0}^{m-1} (1 - a q^j)$. -/
theorem qPochhammerInt_natCast (a q : K) (m : ℕ) :
    qPochhammerInt a q m = ∏ j ∈ range m, (1 - a * q ^ j) := rfl

/-- **The $q$-Pochhammer symbol at a negated natural index.** For all elements $a$ and $q$ of a
field and every natural number $m$, the symbol `MetaMathlibExt.qPochhammerInt` satisfies
$(a; q)_{-m} = \left(\prod_{j=0}^{m-1} (1 - a / q^{j+1})\right)^{-1}$, where division by zero gives
$0$. -/
theorem qPochhammerInt_neg_natCast (a q : K) (m : ℕ) :
    qPochhammerInt a q (-m) = (∏ j ∈ range m, (1 - a / q ^ (j + 1)))⁻¹ := by
  cases m with
  | zero => exact inv_one.symm
  | succ m => rfl

/-- **The symbol $(q; q)_m$ at a natural index.** For every element $q$ of a field and every natural
number $m$, the symbol $(q; q)_m$ of `MetaMathlibExt.qPochhammerInt` equals the finite
$q$-Pochhammer symbol `MathlibExt.qPochFin`, which is $\prod_{j=0}^{m-1} (1 - q^{j+1})$. -/
theorem qPochhammerInt_self_natCast (q : K) (m : ℕ) :
    qPochhammerInt q q m = MathlibExt.qPochFin q m := by
  simp only [qPochhammerInt_natCast, MathlibExt.qPochFin, pow_succ']

/-- **The convention $1/(q; q)_{-m} = 0$.** For every nonzero element $q$ of a field and every
natural number $m \ge 1$, the symbol `MetaMathlibExt.qPochhammerInt` satisfies
$1/(q; q)_{-m} = 0$, where division by zero gives $0$. -/
theorem inv_qPochhammerInt_self_neg {q : K} (hq₀ : q ≠ 0) {m : ℕ} (hm : 0 < m) :
    (qPochhammerInt q q (-m))⁻¹ = 0 := by
  rw [qPochhammerInt_neg_natCast, inv_inv]
  exact prod_eq_zero (mem_range.2 hm) (by simp [hq₀])

/-- **An indeterminate is not a root of unity.** For every field $K$, the indeterminate $X$ of the
field $K(X)$ of rational functions satisfies $X^n \ne 1$ for every integer $n \ge 1$. -/
theorem not_isOfFinOrder_ratFunc_X : ¬ IsOfFinOrder (RatFunc.X : RatFunc K) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h' : (X : K[X]) ^ n = 1 := RatFunc.algebraMap_injective K (by simpa using h)
  simpa [hn.ne'] using congrArg natDegree h'

/-- **$q$-hypergeometric term.** Let $K$ be a field of characteristic zero and let $q \in K$ be
nonzero and not a root of unity, so that $q^m \ne 1$ for every integer $m \ge 1$. Let $k_0$ be an
integer. A sequence $t$ with values in $K$, indexed by the integers $k \ge k_0$, is a
**$q$-hypergeometric term** if there are polynomials $p, s \in K[x]$ with $s \ne 0$ and an integer
$N \ge k_0$ such that

$$s(q^k)\, t(k+1) = p(q^k)\, t(k)$$

for every integer $k \ge N$ with $s(q^k) \ne 0$. The zero sequence qualifies.

For an indeterminate $q$ over a field $K_0$ of characteristic zero, $K$ is the field $K_0(q)$ of
rational functions. The recurrence makes sense for every field $K$ and every $q \in K$; the
arguments `_hchar`, `_hq₀` and `_hq` record the setting.

Source: [T. H. Koornwinder, *On Zeilberger's algorithm and its q-analogue*
(§2)][koornwinder1993zeilberger] (not read; unverified). -/
def IsQHypergeometricTerm [_hchar : CharZero K] {q : K} (_hq₀ : q ≠ 0) (_hq : ¬ IsOfFinOrder q)
    (t : Set.Ici k₀ → K) : Prop :=
  ∃ p s : K[X], s ≠ 0 ∧ ∃ N : Set.Ici k₀, ∀ k ≥ N, s.eval (q ^ k.val) ≠ 0 →
    s.eval (q ^ k.val) * t ⟨k.val + 1, Int.le_add_one k.property⟩ = p.eval (q ^ k.val) * t k

/-- **$q$-proper hypergeometric term.** Let $K$ be a field of characteristic zero and let $q \in K$
be nonzero and not a root of unity, so that $q^m \ne 1$ for every integer $m \ge 1$. Let $D$ be a
set of pairs of integers. A function $F : D \to K$ is a **$q$-proper hypergeometric term** if it can
be written as

$$F(n, k) = P(q^n, q^k)\,
\frac{\prod_{i=1}^{r} (\alpha_i; q)_{a_i n + b_i k + c_i}}
{\prod_{i=1}^{s} (\beta_i; q)_{u_i n + v_i k + w_i}}\,
q^{\lambda n^2 + \mu n k + \nu k^2}\, \xi^k$$

for every $(n, k) \in D$. Here $P \in K[X, Y]$ is a polynomial, $r$ and $s$ are natural numbers,
$a_i, b_i, c_i, u_i, v_i, w_i, 2\lambda, \mu, 2\nu$ are integers, and $\alpha_i, \beta_i, \xi$ are
nonzero elements of $K$. In Lean, `L`, `M` and `N` stand for $2\lambda$, $\mu$ and $2\nu$. The
symbols are those of `MetaMathlibExt.qPochhammerInt`, which allows negative indices.

The right-hand side has to make sense at every point of $D$:

* no symbol in the numerator has a pole: if $a_i n + b_i k + c_i = -m$ with $m \ge 1$, then
  $\alpha_i \ne q^j$ for $1 \le j \le m$;
* no positive-index denominator symbol vanishes: if $u_i n + v_i k + w_i = m$ with $m \ge 1$, then
  $\beta_i q^j \ne 1$ for $0 \le j < m$;
* the exponent $\lambda n^2 + \mu n k + \nu k^2$ is an integer, called `e` in Lean.

A symbol $(\beta_i; q)_{-m}$ with $m \ge 1$ in the denominator may have a pole. There
`MetaMathlibExt.qPochhammerInt` takes the value $0$, and so does its reciprocal, so $F(n, k) = 0$.
When $\beta_i = q$, this is the convention $1/(q; q)_{-m} = 0$ for $m \ge 1$.

For an indeterminate $q$ over a field $K_0$ of characteristic zero, $K$ is the field $K_0(q)$ of
rational functions. The arguments `_hchar`, `_hq₀` and `_hq` record the setting, and the formula
makes sense without them.

Source: [H. S. Wilf and D. Zeilberger, *An algorithmic proof theory for hypergeometric (ordinary and
"q") multisum/integral identities* (§5)][wilf1992algorithmic] (not read; unverified). The set $D$
and the three conditions are written out here. -/
def IsQProperTerm [_hchar : CharZero K] {q : K} (_hq₀ : q ≠ 0) (_hq : ¬ IsOfFinOrder q)
    {D : Set (ℤ × ℤ)} (F : D → K) : Prop :=
  ∃ (P : MvPolynomial (Fin 2) K) (r s : ℕ) (α : Fin r → Kˣ) (β : Fin s → Kˣ)
    (a b c : Fin r → ℤ) (u v w : Fin s → ℤ) (L M N : ℤ) (ξ : Kˣ),
    ∀ (n k : ℤ) (hnk : (n, k) ∈ D),
      (∀ i, ∀ j : ℕ, j < -(a i * n + b i * k + c i) → α i ≠ q ^ (j + 1)) ∧
      (∀ i, ∀ j : ℕ, j < u i * n + v i * k + w i → β i * q ^ j ≠ 1) ∧
      ∃ e : ℤ, 2 * e = L * n ^ 2 + 2 * M * n * k + N * k ^ 2 ∧
        F ⟨(n, k), hnk⟩ = P.eval ![q ^ n, q ^ k] *
          ((∏ i, qPochhammerInt (α i : K) q (a i * n + b i * k + c i)) /
            ∏ i, qPochhammerInt (β i : K) q (u i * n + v i * k + w i)) * q ^ e * ξ ^ k

variable {q : K}

-- A nonzero polynomial vanishes at only finitely many of the distinct points `q ^ k`.
private theorem eventually_eval_zpow_ne_zero (hq₀ : q ≠ 0) (hq : ¬ IsOfFinOrder q) {s : K[X]}
    (hs : s ≠ 0) : ∀ᶠ k : ℤ in atTop, s.eval (q ^ k) ≠ 0 := by
  have hinj : Function.Injective fun k : ℤ ↦ q ^ k := by
    have h := injective_zpow_iff_not_isOfFinOrder.2
      (mt Units.isOfFinOrder_val.2 (by simpa using hq : ¬ IsOfFinOrder (Units.mk0 q hq₀ : K)))
    exact fun i j hij ↦ h (Units.ext (by simpa using hij))
  exact atTop_le_cofinite
    (hinj.tendsto_cofinite.eventually (finite_setOfPred_isRoot hs).compl_mem_cofinite)

/-- **Nonvanishing denominators for $q$-hypergeometric terms.** Let $K$ be a field of characteristic
zero, let $q \in K$ be nonzero and not a root of unity, let $k_0$ be an integer, and let $t$ be a
sequence in $K$ indexed by the integers $k \ge k_0$. Then $t$ is a $q$-hypergeometric term if and
only if there are polynomials $p, s \in K[x]$ and an integer $N \ge k_0$ such that every integer
$k \ge N$ satisfies $s(q^k) \ne 0$ and $s(q^k)\, t(k+1) = p(q^k)\, t(k)$. -/
theorem isQHypergeometricTerm_iff [CharZero K] (hq₀ : q ≠ 0) (hq : ¬ IsOfFinOrder q)
    {t : Set.Ici k₀ → K} :
    IsQHypergeometricTerm hq₀ hq t ↔ ∃ p s : K[X], ∃ N : Set.Ici k₀, ∀ k ≥ N,
      s.eval (q ^ k.val) ≠ 0 ∧
        s.eval (q ^ k.val) * t ⟨k.val + 1, Int.le_add_one k.property⟩ =
          p.eval (q ^ k.val) * t k := by
  constructor
  · rintro ⟨p, s, hs, N, h⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_eval_zpow_ne_zero hq₀ hq hs)
    refine ⟨p, s, N ⊔ ⟨max k₀ M, Set.mem_Ici.2 (le_max_left _ _)⟩, fun k hk ↦ ?_⟩
    have hs' := hM k.val ((le_max_right k₀ M).trans (le_sup_right.trans hk))
    exact ⟨hs', h k (le_sup_left.trans hk) hs'⟩
  · rintro ⟨p, s, N, h⟩
    exact ⟨p, s, fun hs ↦ (h N le_rfl).1 (by simp [hs]), N, fun k hk _ ↦ (h k hk).2⟩

/-! ### Fixing one variable of a q-proper term

`HasRatio q f` says that, for large `k`, multiplying `f k` by a rational function of `q ^ k` without
zero or pole there gives `f (k + 1)`. Products and inverses keep this property, and each factor of a
`q`-proper term has it. -/

private def HasRatio (q : K) (f : ℤ → K) : Prop :=
  ∃ p s : K[X], ∀ᶠ k : ℤ in atTop, p.eval (q ^ k) ≠ 0 ∧ s.eval (q ^ k) ≠ 0 ∧
    s.eval (q ^ k) * f (k + 1) = p.eval (q ^ k) * f k

private theorem HasRatio.mul {f g : ℤ → K} (hf : HasRatio q f) (hg : HasRatio q g) :
    HasRatio q fun k ↦ f k * g k := by
  obtain ⟨p, s, h⟩ := hf
  obtain ⟨p', s', h'⟩ := hg
  refine ⟨p * p', s * s', ?_⟩
  filter_upwards [h, h'] with k ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
  simp only [eval_mul]
  exact ⟨mul_ne_zero h₁ h₁', mul_ne_zero h₂ h₂', by
    linear_combination s'.eval (q ^ k) * g (k + 1) * h₃ + p.eval (q ^ k) * f k * h₃'⟩

private theorem HasRatio.inv {f : ℤ → K} (hf : HasRatio q f) : HasRatio q fun k ↦ (f k)⁻¹ := by
  obtain ⟨p, s, h⟩ := hf
  refine ⟨s, p, h.mono fun k ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁, ?_⟩⟩
  beta_reduce
  rw [(eq_div_iff h₂).2 ((mul_comm _ _).trans h₃), inv_div, mul_div_assoc', mul_div_mul_left _ _ h₁,
    div_eq_mul_inv]

private theorem HasRatio.prod {ι : Type*} (S : Finset ι) {f : ι → ℤ → K}
    (h : ∀ i, HasRatio q (f i)) : HasRatio q fun k ↦ ∏ i ∈ S, f i k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, by simp⟩
  | insert i S hi ih => simpa only [prod_insert hi] using (h i).mul ih

private theorem hasRatio_eval (hq₀ : q ≠ 0) (hq : ¬ IsOfFinOrder q) (g : K[X]) :
    HasRatio q fun k ↦ g.eval (q ^ k) := by
  obtain rfl | hg := eq_or_ne g 0
  · exact ⟨1, 1, by simp⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_eval_zpow_ne_zero hq₀ hq hg)
    refine ⟨g.comp (C q * X), g, eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩⟩
    have hc : (g.comp (C q * X)).eval (q ^ k) = g.eval (q ^ (k + 1)) := by
      rw [eval_comp, eval_mul, eval_C, eval_X, zpow_add_one₀ hq₀, mul_comm]
    exact ⟨hc ▸ hN (k + 1) (by omega), hN k hk, by rw [hc, mul_comm]⟩

private theorem hasRatio_zpow (ξ : Kˣ) (l : ℤ) (d : ℕ) :
    HasRatio q fun k ↦ (ξ : K) ^ (l + d * k) :=
  ⟨C ((ξ : K) ^ d), 1, .of_forall fun k ↦ by
    simp [mul_add, ← add_assoc, zpow_add₀ ξ.ne_zero, mul_comm]⟩

private theorem hasRatio_quadratic (hq₀ : q ≠ 0) (e : ℤ → ℤ) (x y z : ℤ)
    (he : ∀ᶠ k in atTop, 2 * e k = x + y * k + z * k ^ 2) : HasRatio q fun k ↦ q ^ e k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨d, hd⟩ : ∃ d, y + z = 2 * d := ⟨e (N + 1) - e N - z * N, by
    linear_combination hN N le_rfl - hN (N + 1) (by omega)⟩
  have hstep : ∀ k ≥ N, e (k + 1) = d + k * z + e k := fun k hk ↦ by
    have : 2 * e (k + 1) = 2 * (d + k * z + e k) := by
      linear_combination hN (k + 1) (by omega) - hN k hk + hd
    omega
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · refine ⟨C (q ^ d) * X ^ m, 1, eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩⟩
    simp [hstep k hk, zpow_add₀ hq₀, zpow_mul, hq₀, zpow_ne_zero]
  · refine ⟨C (q ^ d), X ^ m, eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩⟩
    simp [hstep k hk, zpow_add₀ hq₀, zpow_mul, hq₀, zpow_ne_zero]
    field_simp

-- The recurrence `(a; q)_{m+1} = (1 - a q ^ m) (a; q)_m`, iterated.
private theorem qPochhammerInt_add_natCast (a : K) (m : ℤ) (l : ℕ)
    (h : ∀ i ∈ range l, 1 - a * q ^ (m + i) ≠ 0) :
    qPochhammerInt a q (m + l) = (∏ i ∈ range l, (1 - a * q ^ (m + i))) * qPochhammerInt a q m := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hstep : ∀ m : ℤ, 1 - a * q ^ m ≠ 0 →
        qPochhammerInt a q (m + 1) = (1 - a * q ^ m) * qPochhammerInt a q m := by
      intro m hm
      obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
      · rw [← Nat.cast_succ, qPochhammerInt_natCast, prod_range_succ, mul_comm]
        simp [qPochhammerInt_natCast]
      · cases m with
        | zero => simp [qPochhammerInt]
        | succ m =>
          rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring,
            qPochhammerInt_neg_natCast, qPochhammerInt_neg_natCast, prod_range_succ, mul_inv_rev]
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hm ⊢
          rw [mul_inv_cancel_left₀ hm]
    rw [prod_range_succ_comm, mul_assoc, ← ih fun i hi ↦ h i (mem_range.2 (by simp at hi; omega)),
      ← hstep _ (h l (by simp)), Nat.cast_succ, add_assoc]

private theorem hasRatio_qPochhammerInt (hq₀ : q ≠ 0) (hq : ¬ IsOfFinOrder q) {a : K}
    (ha : a ≠ 0) (b m : ℤ) : HasRatio q fun k ↦ qPochhammerInt a q (b * k + m) := by
  have hev (l : ℕ) (φ : ℕ → K[X]) (hφ : 0 < l → ∀ i, (φ i).eval 0 ≠ 0) :
      ∀ᶠ k : ℤ in atTop, (∏ i ∈ range l, φ i).eval (q ^ k) ≠ 0 :=
    eventually_eval_zpow_ne_zero hq₀ hq <| prod_ne_zero_iff.2 fun i hi h ↦
      hφ (Nat.zero_lt_of_lt (mem_range.1 hi)) i (by rw [h, eval_zero])
  obtain ⟨l, rfl | rfl⟩ := b.eq_nat_or_neg
  · let φ (i : ℕ) : K[X] := 1 - C (a * q ^ (m + i)) * X ^ l
    refine ⟨∏ i ∈ range l, φ i, 1, (hev l φ fun hl i ↦ by simp [φ, hl.ne']).mono fun k hk ↦ ?_⟩
    have he : ∀ i, (φ i).eval (q ^ k) = 1 - a * q ^ ((l * k + m : ℤ) + i) := fun i ↦ by
      simp only [φ, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
      rw [add_assoc, zpow_add₀ hq₀ (l * k), mul_comm (l : ℤ), zpow_mul, zpow_natCast]
      ring
    simp only [eval_prod, he] at hk ⊢
    refine ⟨hk, by simp, ?_⟩
    rw [eval_one, one_mul, ← qPochhammerInt_add_natCast a _ l (prod_ne_zero_iff.1 hk)]
    congr 1
    ring
  · let φ (i : ℕ) : K[X] := X ^ l - C (a * q ^ (m - l + i))
    refine ⟨X ^ (l * l), ∏ i ∈ range l, φ i,
      (hev l φ fun hl i ↦ by simp [φ, hl.ne', ha, hq₀, zpow_ne_zero]).mono fun k hk ↦ ?_⟩
    have he : ∀ i, (φ i).eval (q ^ k) =
        (q ^ k) ^ l * (1 - a * q ^ ((-l * (k + 1) + m : ℤ) + i)) := fun i ↦ by
      simp only [φ, eval_sub, eval_C, eval_pow, eval_X]
      rw [show (-l * (k + 1) + m : ℤ) + i = -(k * l) + (m - l + i) by ring,
        zpow_add₀ hq₀ (-(k * l)), zpow_neg, zpow_mul, zpow_natCast]
      field_simp
    simp only [eval_prod, he, prod_mul_distrib, prod_const, card_range, ← pow_mul] at hk ⊢
    refine ⟨by simp [hq₀, zpow_ne_zero], hk, ?_⟩
    rw [mul_assoc, ← qPochhammerInt_add_natCast a _ l
      (prod_ne_zero_iff.1 (right_ne_zero_of_mul hk)), eval_pow, eval_X]
    congr 2
    ring

-- The two theorems below are the directions `(x, y) = (0, 1)` and `(1, 0)`.
private theorem IsQProperTerm.isQHypergeometricTerm_line [CharZero K] {hq₀ : q ≠ 0}
    {hq : ¬ IsOfFinOrder q} {D : Set (ℤ × ℤ)} {F : D → K} (hF : IsQProperTerm hq₀ hq F)
    (n₀ m₀ : ℤ) (x y : ℕ) (h : ∀ j : Set.Ici k₀, (n₀ + x * j.val, m₀ + y * j.val) ∈ D) :
    IsQHypergeometricTerm hq₀ hq fun j : Set.Ici k₀ ↦ F ⟨_, h j⟩ := by
  obtain ⟨P, r, s, α, β, a, b, c, u, v, w, L, M, N, ξ, hF⟩ := hF
  -- Twice the exponent and the value of the formula, extended to every integer `j`.
  let Q (j : ℤ) : ℤ := L * (n₀ + x * j) ^ 2 + 2 * M * (n₀ + x * j) * (m₀ + y * j) +
    N * (m₀ + y * j) ^ 2
  let f (j : ℤ) : K := P.eval ![q ^ (n₀ + x * j), q ^ (m₀ + y * j)] *
    ((∏ i, qPochhammerInt (α i : K) q (a i * (n₀ + x * j) + b i * (m₀ + y * j) + c i)) /
      ∏ i, qPochhammerInt (β i : K) q (u i * (n₀ + x * j) + v i * (m₀ + y * j) + w i)) *
    q ^ (Q j / 2) * ξ ^ (m₀ + y * j)
  have hFf (j : Set.Ici k₀) : 2 * (Q j.val / 2) = Q j.val ∧ F ⟨_, h j⟩ = f j.val := by
    obtain ⟨-, -, e, he, hval⟩ := hF _ _ (h j)
    obtain rfl : e = Q j.val / 2 := by simp only [Q]; omega
    exact ⟨he, hval⟩
  have hP : HasRatio q fun j ↦ P.eval ![q ^ (n₀ + x * j), q ^ (m₀ + y * j)] := by
    convert hasRatio_eval hq₀ hq
      (MvPolynomial.aeval ![C (q ^ n₀) * X ^ x, C (q ^ m₀) * X ^ y] P) using 2 with j
    rw [← coe_evalRingHom, MvPolynomial.map_aeval, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext; simp
    · ext i
      fin_cases i <;> simp [zpow_add₀ hq₀, mul_comm _ j, zpow_mul]
  have hpoch (a : Kˣ) (b c d : ℤ) : HasRatio q fun j ↦
      qPochhammerInt (a : K) q (b * (n₀ + x * j) + c * (m₀ + y * j) + d) := by
    convert hasRatio_qPochhammerInt hq₀ hq a.ne_zero (b * x + c * y) (b * n₀ + c * m₀ + d) using 3
    ring
  have hQ : HasRatio q fun j ↦ q ^ (Q j / 2) := hasRatio_quadratic hq₀ _
    (L * n₀ ^ 2 + 2 * M * n₀ * m₀ + N * m₀ ^ 2)
    (2 * (L * n₀ * x + M * (n₀ * y + m₀ * x) + N * m₀ * y)) (L * x ^ 2 + 2 * M * x * y + N * y ^ 2)
    (eventually_atTop.2 ⟨k₀, fun j hj ↦ (hFf ⟨j, hj⟩).1.trans (by simp only [Q]; ring)⟩)
  obtain ⟨p, t, hpt⟩ : HasRatio q f := by
    simpa only [f, div_eq_mul_inv] using
      ((hP.mul ((HasRatio.prod univ fun i ↦ hpoch (α i) _ _ _).mul
        (HasRatio.prod univ fun i ↦ hpoch (β i) _ _ _).inv)).mul hQ).mul (hasRatio_zpow ξ m₀ y)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hpt
  refine (isQHypergeometricTerm_iff hq₀ hq).2
    ⟨p, t, ⟨max k₀ T, Set.mem_Ici.2 (le_max_left _ _)⟩, fun j hj ↦ ?_⟩
  obtain ⟨-, ht, hj⟩ := hT j.val ((le_max_right k₀ T).trans hj)
  exact ⟨ht, (congrArg _ (hFf ⟨j.val + 1, _⟩).2).trans (hj.trans (congrArg _ (hFf j).2.symm))⟩

/-- **$q$-proper terms are $q$-hypergeometric in the second variable.** Let $K$ be a field of
characteristic zero and let $q \in K$ be nonzero and not a root of unity. Let $F$ be a $q$-proper
hypergeometric term on a set $D$ of pairs of integers, and let $n$ and $k_0$ be integers such that
$(n, k) \in D$ for every integer $k \ge k_0$. Then $k \mapsto F(n, k)$, for $k \ge k_0$, is a
$q$-hypergeometric term. -/
theorem IsQProperTerm.isQHypergeometricTerm_right [CharZero K] {hq₀ : q ≠ 0}
    {hq : ¬ IsOfFinOrder q} {D : Set (ℤ × ℤ)} {F : D → K} (hF : IsQProperTerm hq₀ hq F) (n : ℤ)
    (h : ∀ k : Set.Ici k₀, (n, k.val) ∈ D) :
    IsQHypergeometricTerm hq₀ hq fun k : Set.Ici k₀ ↦ F ⟨(n, k.val), h k⟩ := by
  simpa using hF.isQHypergeometricTerm_line n 0 0 1 (by simpa using h)

/-- **$q$-proper terms are $q$-hypergeometric in the first variable.** Let $K$ be a field of
characteristic zero and let $q \in K$ be nonzero and not a root of unity. Let $F$ be a $q$-proper
hypergeometric term on a set $D$ of pairs of integers, and let $k$ and $n_0$ be integers such that
$(n, k) \in D$ for every integer $n \ge n_0$. Then $n \mapsto F(n, k)$, for $n \ge n_0$, is a
$q$-hypergeometric term. -/
theorem IsQProperTerm.isQHypergeometricTerm_left [CharZero K] {hq₀ : q ≠ 0}
    {hq : ¬ IsOfFinOrder q} {D : Set (ℤ × ℤ)} {F : D → K} (hF : IsQProperTerm hq₀ hq F) (k : ℤ)
    {n₀ : ℤ} (h : ∀ n : Set.Ici n₀, (n.val, k) ∈ D) :
    IsQHypergeometricTerm hq₀ hq fun n : Set.Ici n₀ ↦ F ⟨(n.val, k), h n⟩ := by
  simpa using hF.isQHypergeometricTerm_line 0 k 1 0 (by simpa using h)

end MetaMathlibExt

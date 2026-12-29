/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import MathlibExt.NumberTheory.HardyLittlewoodPrimeTuple
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Topology.Algebra.Support

/-!
# Maynard–Tao multidimensional Selberg sieve weights

For a tuple of $k$ natural shifts $h_1, \dots, h_k$, a level $N$ with Maynard's modulus
$W = \prod_{p \le \lfloor \log \log \log N \rfloor} p$, a residue $v_0$, a truncation level $R$
and a profile $F$ on $\mathbb R^k$, the Maynard–Tao weights give each $k$-tuple $\mathbf d$ of
divisors a coefficient $\lambda_{\mathbf d}$, a Selberg-type sum of $F$ at the points
$(\log r_i / \log R)_i$, and each natural number $n \equiv v_0 \pmod W$ the weight
$w_n = \bigl(\sum_{d_i \mid n + h_i} \lambda_{\mathbf d}\bigr)^2$, with $w_n = 0$ off that
residue class. `maynardTaoWeightPair` defines the pair $(\lambda, w)$ for all data, and
`maynardTaoSieveWeights` gives it, with its defining equations, for an admissible tuple of
$k \ge 2$ distinct shifts, $R \ge 2$ and a smooth compactly supported $F$ supported on Maynard's
simplex.

## Implementation notes

* `maynardTaoSieveWeights` is built from `maynardTaoWeightPair`, so its two defining equations
  hold by unfolding. It keeps the conditions on $k$, the shifts, $v_0$, $R$ and $F$ as part of its
  statement without using them.
* The sums over $r_i$ and $d_i$ run over $1 \le r_i, d_i \le \lfloor R \rfloor$, as in the
  statement of `maynardTaoSieveWeights`.

## References

* [J. Maynard, *Small gaps between primes* (arXiv version 3, Section 2, (2.4); Section 4, (4.1)
  and Proposition 4.1; Section 5, second paragraph)][maynard2013small].
-/

@[expose] public section

namespace WantedExt.NumberTheory.MaynardTaoSieveWeights

open scoped BigOperators ContDiff
open MathlibExt.NumberTheory.GPYMaynard

@[nolint docBlame]
noncomputable def wTrickModulus (N : ℕ) : ℕ :=
  primorial ⌊Real.log (Real.log (Real.log (N : ℝ)))⌋₊

@[nolint docBlame]
noncomputable def boundedTuples (k : ℕ) (R : ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Finset.Icc 1 ⌊R⌋₊

/-- **Maynard–Tao sieve weights for arbitrary data.** Let $k$, $h_1, \dots, h_k$, $N$ and $v_0$
be natural numbers, let $R$ be a real number and let $F \colon \mathbb R^k \to \mathbb R$ be any
function. Floors are taken in the natural numbers, so they are $0$ at negative arguments; the
logarithm of a nonzero real number $x$ is $\log |x|$, with $\log 0 = 0$; and a quotient by $0$ is
$0$. Let $W$ be the product of the primes $p \le \lfloor \log \log \log N \rfloor$. For a $k$-tuple
$\mathbf d = (d_1, \dots, d_k)$ of natural numbers whose entries are all positive and whose product
is squarefree and coprime to $W$,

$$\lambda_{\mathbf d} = \Bigl(\prod_i \mu(d_i)\Bigr) \Bigl(\prod_i d_i\Bigr) \sum_{\mathbf r}
\frac{\mu\bigl(\prod_i r_i\bigr)^2}{\prod_i \varphi(r_i)}
F\Bigl(\frac{\log r_1}{\log R}, \dots, \frac{\log r_k}{\log R}\Bigr),$$

where $\mathbf r$ runs over the $k$-tuples of natural numbers with $1 \le r_i \le \lfloor R \rfloor$
and $d_i \mid r_i$ for every $i$ and with $\prod_i r_i$ coprime to $W$, $\mu$ is the Möbius
function and $\varphi$ is Euler's totient function; for every other $\mathbf d$,
$\lambda_{\mathbf d} = 0$. For a natural number $n \equiv v_0 \pmod W$,

$$w_n = \Bigl(\sum_{\mathbf d} \lambda_{\mathbf d}\Bigr)^2,$$

where $\mathbf d$ runs over the $k$-tuples with $1 \le d_i \le \lfloor R \rfloor$ and
$d_i \mid n + h_i$ for every $i$; for every other $n$, $w_n = 0$. The pair $(\lambda, w)$ is
defined for all such data.

Source: introduced here, for the weights of [J. Maynard, *Small gaps between primes* (arXiv
version 3, Section 2, (2.4); Section 4, (4.1) and Proposition 4.1; Section 5, second
paragraph)][maynard2013small], stated there for an admissible set of $k$ distinct shifts, large
$N$, $R = N^{\theta/2 - \delta}$ and a smooth $F$ supported on
$\{x \in [0, 1]^k : \sum_i x_i \le 1\}$, with sums over all positive $r_i$ and $d_i$. -/
noncomputable def maynardTaoWeightPair (k : ℕ) (h : Fin k → ℕ) (N v₀ : ℕ) (R : ℝ)
    (F : (Fin k → ℝ) → ℝ) : ((Fin k → ℕ) → ℝ) × (ℕ → ℝ) :=
  let coeff : (Fin k → ℕ) → ℝ := fun d =>
    if (∀ i, 0 < d i) ∧ Squarefree (∏ i, d i) ∧
        Nat.Coprime (∏ i, d i) (wTrickModulus N) then
      (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) * (∏ i, (d i : ℝ)) *
        ∑ r ∈ boundedTuples k R,
          if (∀ i, d i ∣ r i) ∧ Nat.Coprime (∏ i, r i) (wTrickModulus N) then
            (ArithmeticFunction.moebius (∏ i, r i) : ℝ) ^ 2 /
              (∏ i, (Nat.totient (r i) : ℝ)) *
              F (fun i => Real.log (r i : ℝ) / Real.log R)
          else 0
    else 0
  (coeff, fun n =>
    if Nat.ModEq (wTrickModulus N) n v₀ then
      (∑ d ∈ boundedTuples k R, if ∀ i, d i ∣ n + h i then coeff d else 0) ^ 2
    else 0)

-- The eight hypotheses describe the setting and are not used: the weights are
-- `maynardTaoWeightPair`, which is defined for all data.
set_option linter.unusedVariables false in
/-- **Maynard–Tao multidimensional Selberg sieve weights.** For an admissible tuple of
`k ≥ 2` distinct natural shifts, `R ≥ 2`, and a smooth compactly supported profile on the
nonnegative orthant supported on `maynardSimplex k`, this object is the pair `(λ, w)` defined by
$$
\lambda_{\mathbf d} = \Bigl(\prod_i\mu(d_i)\Bigr)\Bigl(\prod_i d_i\Bigr)
\sum_{\substack{1\le r_i\le\lfloor R\rfloor\;\forall i\\
                 d_i\mid r_i\;\forall i,\ (\prod_i r_i,W)=1}}
\frac{\mu(\prod_i r_i)^2}{\prod_i\varphi(r_i)}
F\bigl((\log r_i/\log R)_i\bigr)
$$
when every `d_i` is positive, their product is squarefree and coprime to `W`; otherwise
`λ` is zero. Here `W = primorial ⌊log log log N⌋₊`, with the natural floor truncated at zero,
and `v₀` is any natural representative with every `v₀ + h_i` coprime to `W`.
For `n ≡ v₀ (mod W)`,
$$w_n = \left(\sum_{\substack{1\le d_i\le\lfloor R\rfloor\;\forall i\\
                             d_i\mid n+h_i\;\forall i}}\lambda_{\mathbf d}\right)^2;$$
off this residue class, `w_n = 0`. The finite coordinate bounds omit only zero terms of the
unbounded sums: simplex support gives `∏ r_i ≤ R`, and continuity on the orthant gives zero
on its face `∑ t_i = 1`. Each coordinate retains its own divisor variable. These finite sums
also apply when a translate `n + h_i` is zero. No nonvanishing assumptions from
`IsMaynardProfile` are required for this definition.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), no. 1, 383–413,
Sections 4–5, equations (4.2) and (5.2), <https://doi.org/10.4007/annals.2015.181.1.7>. -/
@[nolint unusedArguments]
noncomputable def maynardTaoSieveWeights (k : ℕ) (hk : 2 ≤ k) (h : Fin k → ℕ)
    (hdistinct : Function.Injective h)
    (hadmissible : MetaMathlibExt.IsAdmissibleFinset
      (Finset.univ.image fun i => (h i : ℤ)))
    (N v₀ : ℕ) (hv₀ : ∀ i, Nat.Coprime (v₀ + h i) (wTrickModulus N))
    (R : ℝ) (hR : 2 ≤ R) (F : (Fin k → ℝ) → ℝ)
    (hsmooth : ContDiffOn ℝ ∞ F {t | ∀ i, 0 ≤ t i})
    (hcompact : HasCompactSupport F)
    (hsupport : Function.support F ⊆ maynardSimplex k) :
    {weights : ((Fin k → ℕ) → ℝ) × (ℕ → ℝ) //
      (∀ d, weights.1 d =
        if (∀ i, 0 < d i) ∧ Squarefree (∏ i, d i) ∧
            Nat.Coprime (∏ i, d i) (wTrickModulus N) then
          (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) * (∏ i, (d i : ℝ)) *
            ∑ r ∈ boundedTuples k R,
              if (∀ i, d i ∣ r i) ∧ Nat.Coprime (∏ i, r i) (wTrickModulus N) then
                (ArithmeticFunction.moebius (∏ i, r i) : ℝ) ^ 2 /
                  (∏ i, (Nat.totient (r i) : ℝ)) *
                  F (fun i => Real.log (r i : ℝ) / Real.log R)
              else 0
        else 0) ∧
      (∀ n, weights.2 n =
        if Nat.ModEq (wTrickModulus N) n v₀ then
          (∑ d ∈ boundedTuples k R, if ∀ i, d i ∣ n + h i then weights.1 d else 0) ^ 2
        else 0)} :=
  ⟨maynardTaoWeightPair k h N v₀ R F, fun _ => rfl, fun _ => rfl⟩

end WantedExt.NumberTheory.MaynardTaoSieveWeights

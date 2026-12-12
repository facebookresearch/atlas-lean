/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import MathlibExt.NumberTheory.HardyLittlewoodPrimeTuple
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Topology.Algebra.Support

/-!
# Maynard–Tao multidimensional Selberg sieve weights
-/

@[expose] public section

namespace WantedExt.NumberTheory.MaynardTaoSieveWeights

open scoped BigOperators ContDiff
open MathlibExt.NumberTheory.GPYMaynard

noncomputable def wTrickModulus (N : ℕ) : ℕ :=
  primorial ⌊Real.log (Real.log (Real.log (N : ℝ)))⌋₊

noncomputable def boundedTuples (k : ℕ) (R : ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Finset.Icc 1 ⌊R⌋₊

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
def_wanted maynardTaoSieveWeights (k : ℕ) (hk : 2 ≤ k) (h : Fin k → ℕ)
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
        else 0)}

end WantedExt.NumberTheory.MaynardTaoSieveWeights

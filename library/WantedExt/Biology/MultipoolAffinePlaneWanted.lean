/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.MultipoolFalsePositive

/-!
# Affine-plane construction of multipools

The `n²` samples are arranged in an `n × n` grid by an equivalence
`X : Fin n × Fin n ≃ Fin (n ^ 2)`, so that `X (i, j)` is the sample `X_{i,j}`. The pools are the
lines of slope `m ∈ Fin n` and the columns (slope `∞`). The statements below give conditions
under which these families satisfy `WantedExt.Biology.MultipoolFalsePositiveWanted.IsMultipool`.
-/

@[expose] public section

namespace WantedExt.Biology.MultipoolAffinePlaneWanted

open WantedExt.Biology.MultipoolFalsePositiveWanted

/-- The pool `P(l, m)` for an arrangement `X : Fin n × Fin n ≃ Fin (n ^ 2)` of the `n ^ 2`
samples in an `n × n` grid (`X (i, j)` is the sample `X_{i,j}`), with `l : Fin n` and the slope
`m : Option (Fin n)`, where `none` stands for the slope `∞`. For `m = some m'` it is the sloped
line `{X_{j, (l + m' j) mod n} : j = 0, …, n - 1}`, that is, the samples `X (a, b)` with
`b = (l + m' * a) % n`. For `m = none` it is the column `{X_{l, j} : j = 0, …, n - 1}`, that is,
the samples `X (a, b)` with `a = l`.

Source: M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive
testing", Journal of Theoretical Biology 506 (2020), 110450, Section 4, Eqs. (4.6)–(4.7),
https://doi.org/10.1016/j.jtbi.2020.110450. -/
def slopedPool {n : ℕ} (X : Fin n × Fin n ≃ Fin (n ^ 2)) (l : Fin n) :
    Option (Fin n) → Finset (Fin (n ^ 2))
  | some m =>
    (Finset.univ.filter fun p : Fin n × Fin n => p.2.val = (l.val + m.val * p.1.val) % n).map
      X.toEmbedding
  | none =>
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 = l).map X.toEmbedding

/-- **Affine-plane multipool for prime pool size.** Let `n` be prime, arrange `N = n ^ 2`
samples in an `n × n` grid by `X`, and let `e` be any enumeration of the `n (n + 1)` index pairs
`(l, m)` with `l : Fin n` and `m : Option (Fin n)`, where `none` stands for the slope `∞`. Then
the pools `P(l, m)` of `slopedPool`, over all `l` and all slopes `m ∈ ℤ_n ∪ {∞}`, form an
`(n ^ 2, n, n + 1)`-multipool in the sense of `IsMultipool`.

Source: M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive
testing", Journal of Theoretical Biology 506 (2020), 110450, Section 4, Theorem 3,
https://doi.org/10.1016/j.jtbi.2020.110450. -/
theorem_wanted isMultipool_slopedPool_of_prime (n : ℕ) (hn : n.Prime)
    (X : Fin n × Fin n ≃ Fin (n ^ 2)) (e : Fin (n * (n + 1)) ≃ Fin n × Option (Fin n)) :
    IsMultipool n (n + 1) (fun j => slopedPool X (e j).1 (e j).2)

/-- **Affine-plane multipool from any `k` slopes.** Let `n` be prime, arrange `N = n ^ 2` samples
in an `n × n` grid by `X`, and let `S` be a set of `k` slopes in `ℤ_n ∪ {∞}`, where `none` stands
for the slope `∞`. Let `e` be any enumeration of the pairs `(l, m)` with `l : Fin n` and `m ∈ S`.
Then the pools `P(l, m)` of `slopedPool`, over all `l` and the slopes `m ∈ S`, form an
`(n ^ 2, n, k)`-multipool in the sense of `IsMultipool`.

Source: M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive
testing", Journal of Theoretical Biology 506 (2020), 110450, Section 4, Theorem 3,
https://doi.org/10.1016/j.jtbi.2020.110450. -/
theorem_wanted isMultipool_slopedPool_of_prime_of_slopes (n : ℕ) (hn : n.Prime)
    (X : Fin n × Fin n ≃ Fin (n ^ 2)) (S : Finset (Option (Fin n))) (k : ℕ)
    (hS : S.card = k) (e : Fin (n * k) ≃ Fin n × S) :
    IsMultipool n k (fun j => slopedPool X (e j).1 (e j).2)

/-- **Multiplicity-3 multipool for every pool size `n ≥ 2`.** Arrange `N = n ^ 2` samples in an
`n × n` grid by `X`, and let `e` be any enumeration of the pairs `(l, m)` with `l : Fin n` and
`m` one of the three slopes `0`, `1` and `∞` (`none`). Then the pools `P(l, m)` of `slopedPool`
form an `(n ^ 2, n, 3)`-multipool in the sense of `IsMultipool`: they are the lines of slope `0`,
the periodically continued diagonals of slope `1` and the columns (slope `∞`). Here `n` need not
be prime.

Source: M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive
testing", Journal of Theoretical Biology 506 (2020), 110450, Section 4, Theorem 2,
https://doi.org/10.1016/j.jtbi.2020.110450. -/
theorem_wanted isMultipool_slopedPool_three_slopes (n : ℕ) (hn : 2 ≤ n)
    (X : Fin n × Fin n ≃ Fin (n ^ 2)) (S : Finset (Option (Fin n)))
    (hS : S = {none, some ⟨0, by omega⟩, some ⟨1, by omega⟩})
    (e : Fin (n * 3) ≃ Fin n × S) :
    IsMultipool n 3 (fun j => slopedPool X (e j).1 (e j).2)

end WantedExt.Biology.MultipoolAffinePlaneWanted

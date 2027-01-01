/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biochemistry.AllostericEnsemble
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Flexibility of effective allosteric parameters

The target concerns simultaneous approximation, the parameter-count obstruction to exact
realisation, and exact realisation for two sites and two conformations.
-/

namespace Domains.Biology.Biochemistry.AllostericEnsemble

/-- **Flexibility for independent sites.** Consider equilibrium ensembles with positive
empty-state probabilities and positive binding constants that may depend on the site and
conformation but not on the occupied set. An output coordinate is a site `i` and a set `S`
of sites strictly greater than `i`. For empty `S` it is the effective bare constant at `i`
(in fixed inverse concentration units); otherwise it is the dimensionless effective
cooperativity at `i` given `S`.

* For any `n` and any positive values of all these coordinates, an ensemble with exactly
  $2^n$ conformations can achieve absolute error less than any given positive tolerance in
  every coordinate at once. For zero sites the output tuple is empty.
* There are $2^n-1$ outputs. For $N=m+1$ labelled conformations the $nN$ bare constants and
  the $m$ ratios of empty-state probabilities to that of conformation zero are free:
  each positive tuple specifies a unique such ensemble. If $nN+N-1 < 2^n-1$, some positive
  output tuple is not attained exactly.
* For two sites and two conformations every positive output triple is attained exactly.

The corrected count, the obstruction with that count and the two-site clause follow the ATLAS
page. The credit below is for the approximation target, not those additional clauses.

Source: [J. W. Biddle, R. Martinez-Corral, F. Wong and J. Gunawardena, *Allosteric conformational
ensembles have unlimited capacity for integrating information*, eLife 10 (2021), e65498
(Results, Eqs. 21–27 and Figs. 6–8; Materials and methods,
Lemmas 1–2 and Theorem 1) (not read; unverified)][biddle2021allosteric]. -/
public theorem_wanted allostericFlexibility :
    let Independent := fun {n N : ℕ} (E : BindingEnsemble n N) ↦
      ∀ c i S h, E.K c i S h = E.K c i ∅ (Finset.notMem_empty i)
    let Index := fun n : ℕ ↦ {x : Fin n × Finset (Fin n) // ∀ j ∈ x.2, x.1 < j}
    let output := fun {n N : ℕ} (E : BindingEnsemble n N) (x : Index n) ↦
      let i := x.val.1
      let S := x.val.2
      have h : i ∉ S := fun hi ↦ (lt_irrefl i) (x.property i hi)
      if S = ∅ then E.effectiveAssociation i S h else E.effectiveHOC i S h
    (∀ (n : ℕ) (t : Index n → ℝ), (∀ x, 0 < t x) → ∀ ε : ℝ, 0 < ε →
      ∃ E : BindingEnsemble n (2 ^ n), Independent E ∧ ∀ x, |output E x - t x| < ε) ∧
    (∀ n, Fintype.card (Index n) = 2 ^ n - 1) ∧
    (∀ n m : ℕ,
      let N := m + 1
      let Input := (Fin n × Fin N) ⊕ Fin m
      Fintype.card Input = n * N + N - 1 ∧
      (∀ u : Input → ℝ, (∀ j, 0 < u j) → ∃! E : BindingEnsemble n N,
        Independent E ∧
        (∀ i c, E.K c i ∅ (Finset.notMem_empty i) = u (.inl (i, c))) ∧
        (∀ c : Fin m, E.prob c.succ / E.prob 0 = u (.inr c))) ∧
      (n * N + N - 1 < 2 ^ n - 1 → ∃ t : Index n → ℝ, (∀ x, 0 < t x) ∧
        ∀ E : BindingEnsemble n N, Independent E → ∃ x, output E x ≠ t x)) ∧
    (∀ t : Index 2 → ℝ, (∀ x, 0 < t x) →
      ∃ E : BindingEnsemble 2 2, Independent E ∧ ∀ x, output E x = t x)

end Domains.Biology.Biochemistry.AllostericEnsemble

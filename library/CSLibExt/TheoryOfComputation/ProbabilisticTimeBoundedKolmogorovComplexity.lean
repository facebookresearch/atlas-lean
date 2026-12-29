/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Probabilistic time-bounded Kolmogorov complexity

This module defines the probabilistic time-bounded Kolmogorov complexity `pK^t` of Goldberg,
Kabanets, Lu and Oliveira (`probabilisticTimeBoundedKolmogorovComplexity`) for an abstract timed
execution interface `U`: `U p y w t = some x` means that the program `p`, with auxiliary input `y`
and public random string `w`, prints `x` within `t` steps.

* `publicRandomSuccessCount U t k x y` counts the random strings `w` of length `t` for which some
  program of length at most `k` prints `x`.
* The conditional measure `pK^t(x | y)` is the least `k` for which at least two thirds of the
  `2^t` random strings succeed, and infinity when there is no such `k`.
* `pK^t(x)` is `pK^t(x | y)` for the empty `y`, and for a time bound `t : ℕ → ℕ` that is a
  function of the length, `pK^t(x)` is `pK^{t(|x|)}(x)`.

The three measures are defined by these formulas, so the laws of the statement hold by `rfl`.

Source: introduced here, for pK^t of H. Goldberg, V. Kabanets, Z. Lu and I. C. Oliveira,
"Probabilistic Kolmogorov Complexity with Applications to Average-Case Complexity", ECCC
TR22-072, Definition 17, and Section 1.2.1 for a time bound that is a function of the length
(the copy on I. C. Oliveira's web page, the version read), which is stated there for RAM machines
of length exactly `k` that run on `(w, y)`: here the interface `U` takes the place of the machine
model, and the programs have length at most `k`. The definition is also given by S. Hirahara,
R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, STOC 2023, ECCC TR23-035, Section 2.1,
Equation (6) (not read).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted

-- The number of random strings `w` of length `t` for which some program of length at most `k`,
-- with auxiliary input `y`, prints `x` within `t` steps.
@[nolint docBlame]
noncomputable def publicRandomSuccessCount
    (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool))
    (t k : ℕ) (x y : List Bool) : ℕ :=
  Nat.card {w : Fin t → Bool //
    ∃ p : List Bool, p.length ≤ k ∧ U p y (List.ofFn w) t = some x}

/-- **Probabilistic time-bounded Kolmogorov complexity.** For an abstract timed execution
interface `U`, construct a triple `(pKc, pK, pKfun)` with values in `ℕ∞` satisfying

* `pKc t x y = inf {k : ℕ | 3 * publicRandomSuccessCount U t k x y ≥ 2 * 2^t}`,
  with natural bounds embedded in `ℕ∞` and the empty infimum equal to infinity;
* `pK t x = pKc t x []`;
* `pKfun t x = pK (t x.length) x`.

Here `U p y w t = some x` represents printing `x` within `t` steps, with program `p`,
separate auxiliary input `y`, and a read-only public random string `w`. The interface is
supplied as a surrogate: this declaration does not assert its universality, time efficiency,
or a step-counting implementation. In particular it is not the imported unbounded
`Cslib.Kolmogorov.U`; `Cslib.Kolmogorov.K` and
`Cslib.Kolmogorov.exists_K_le_of_partrec` retain their existing meanings.

The random tapes are the `2^t` uniformly distributed strings represented by
`Fin t → Bool`; `publicRandomSuccessCount` counts the successful ones.
A tape succeeds when there exists a program of length at most `k` for that
tape, so the program may depend on the public randomness shared by encoder and decoder.
The counting inequality expresses probability at least `2/3` exactly. The infimum is the
least feasible natural bound when one exists and infinity otherwise.

Sources: Halley Goldberg, Valentine Kabanets, Zhenjian Lu and Igor C. Oliveira,
"Probabilistic Kolmogorov Complexity with Applications to Average-Case Complexity",
CCC 2022, ECCC TR22-072, Definition 17; Shuichi Hirahara, Rahul Ilango, Zhenjian Lu,
Mikito Nanashima and Igor C. Oliveira, "A Duality Between One-Way Functions and
Average-Case Symmetry of Information", STOC 2023, ECCC TR23-035, Section 2.1,
Equation (6). Both sources define these measures for a fixed universal machine model
(RAM machines in the first, a time-optimal Turing machine in the second) and take
programs of length exactly `k`; this declaration takes an arbitrary interface `U` and
programs of length at most `k`. -/
noncomputable def probabilisticTimeBoundedKolmogorovComplexity
    (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool)) :
    {pK : (ℕ → List Bool → List Bool → ℕ∞) ×
        (ℕ → List Bool → ℕ∞) × ((ℕ → ℕ) → List Bool → ℕ∞) //
      (∀ (t : ℕ) (x y : List Bool),
        pK.1 t x y = sInf {n : ℕ∞ | ∃ k : ℕ,
          n = (k : ℕ∞) ∧ 3 * publicRandomSuccessCount U t k x y ≥ 2 * 2 ^ t}) ∧
      (∀ (t : ℕ) (x : List Bool), pK.2.1 t x = pK.1 t x []) ∧
      (∀ (t : ℕ → ℕ) (x : List Bool), pK.2.2 t x = pK.2.1 (t x.length) x)} :=
  let pKc : ℕ → List Bool → List Bool → ℕ∞ := fun t x y =>
    sInf {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ 3 * publicRandomSuccessCount U t k x y ≥ 2 * 2 ^ t}
  ⟨(pKc, fun t x => pKc t x [], fun t x => pKc (t x.length) x []),
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DeathBirthWeakSelection

/-!
# Transient amplifiers of selection and reducers of fixation under death-Birth updating

For death-Birth updating on a weighted undirected graph $G$ of size $N$, Allen et al. compare the
fixation probability $\rho_G(r)$ of a single mutant of fitness $r$ with the closed form
$\rho_{K_N}(r) = ((N - 1) / N) (1 - r^{-1}) / (1 - r^{-(N-1)})$ (`completeFixation`), which for
$N \ge 2$, $r > 0$ and $r \ne 1$ is the fixation probability of the complete graph $K_N$ (their
Eq (1); not proved here).

## Main definitions

* `IsTransientAmplifier ρ N`: for some $r^* > 1$, $\rho$ lies below $\rho_{K_N}$ for $0 < r < 1$
  and for $r > r^*$, and above it for $1 < r < r^*$.
* `IsReducerOfFixation ρ N`: $\rho$ lies below $\rho_{K_N}$ for every $r > 0$ with $r \ne 1$.

Both take any real function $\rho$ of the mutant fitness. For a graph with weight matrix `W` on
`N` vertices, $\rho$ is `DeathBirthMoran.fixationProb W`.

## References

* [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny, D. Parke,
  G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation for
  death-Birth updating on graphs* (Methods, Model: the Definition and
  Eq (1))][allen2020transient]
-/

@[expose] public section

namespace Domains.Biology.Ecology.DeathBirthFixationClasses

open Domains.Biology.Ecology.DeathBirthWeakSelection (completeFixation)

/-- **Transient amplifier of selection** for death-Birth updating. For a size $N$, a real
function $\rho$ of the mutant fitness $r$, not necessarily a probability (for a graph $G$ of size
$N$, its fixation probability $\rho_G$), is a transient amplifier of selection when there is
$r^* > 1$ with
$\rho(r) < \rho_{K_N}(r)$ for $0 < r < 1$ and for $r > r^*$, and $\rho(r) > \rho_{K_N}(r)$ for
$1 < r < r^*$. Here $\rho_{K_N}(r) = ((N - 1) / N) (1 - r^{-1}) / (1 - r^{-(N-1)})$
(`completeFixation N r`); for $N \ge 2$, $r > 0$ and $r \ne 1$ it is the death-Birth fixation
probability of the complete graph $K_N$ (the source's Eq (1); not proved here). A graph $G$ of
size $N$ is a transient amplifier of selection when its death-Birth fixation probability $\rho_G$,
as a function of $r$, satisfies this definition.

Source: [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation
for death-Birth updating on graphs* (Methods, Model: the Definition and
Eq (1))][allen2020transient]. -/
def IsTransientAmplifier (ρ : ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ rstar : ℝ, 1 < rstar ∧ (∀ r, 0 < r → r < 1 → ρ r < completeFixation N r) ∧
    (∀ r, rstar < r → ρ r < completeFixation N r) ∧
    ∀ r, 1 < r → r < rstar → completeFixation N r < ρ r

/-- **Reducer of fixation** for death-Birth updating. For a size $N$, a real function $\rho$ of
the mutant fitness $r$, not necessarily a probability (for a graph $G$ of size $N$, its fixation
probability $\rho_G$), is a reducer of fixation when $\rho(r) < \rho_{K_N}(r)$ for every $r > 0$
with $r \ne 1$. Here
$\rho_{K_N}(r) = ((N - 1) / N) (1 - r^{-1}) / (1 - r^{-(N-1)})$ (`completeFixation N r`); for
$N \ge 2$, $r > 0$ and $r \ne 1$ it is the death-Birth fixation probability of the complete graph
$K_N$ (the source's Eq (1); not proved here). A graph $G$ of size $N$ is a reducer of fixation when
its death-Birth fixation probability $\rho_G$, as a function of $r$, satisfies this definition.

Source: [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation
for death-Birth updating on graphs* (Methods, Model: the Definition and
Eq (1))][allen2020transient]. -/
def IsReducerOfFixation (ρ : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ r, 0 < r → r ≠ 1 → ρ r < completeFixation N r

end Domains.Biology.Ecology.DeathBirthFixationClasses

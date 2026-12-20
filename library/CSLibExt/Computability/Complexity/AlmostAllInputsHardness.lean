/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape

/-!
# Hardness on almost all inputs for probabilistic time

A function `f` sending each bitstring `x` to a bitstring of length `k(|x|)` cannot be computed in
probabilistic time `T` on almost all inputs when, for all constants `c₁` and `c₂`, every
random-tape machine running in time `c₁ * T + c₂` outputs exactly `f(x)` with probability less
than `2/3` on every long enough input `x`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Classes

open Cslib.Turing

/-- **Hardness of a multi-output function on almost all inputs for probabilistic time.** Let
$k, T : \mathbb{N} \to \mathbb{N}$ and let $f$ send each bitstring $x$ to a bitstring $f(x)$ of
length $k(|x|)$. The function $f$ cannot be computed in probabilistic time $T$ on almost all inputs
when for all $c_1, c_2 \in \mathbb{N}$ and every probabilistic algorithm $A$ running in time
$c_1 T(|x|) + c_2$ there is $n_0 \in \mathbb{N}$ such that every bitstring $x$ with
$|x| \ge n_0$ has $\Pr_r[A(x, r) = f(x)] < 2/3$, where the whole output string must equal $f(x)$.

Conventions: a probabilistic algorithm is a random-tape machine (`RandomTapeTM`) and $r$ is its
tape of independent fair bits (`tapeLaw`); running in time $T(|x|)$ means running in time
$c_1 T(|x|) + c_2$ for constants $c_1, c_2 \in \mathbb{N}$, as in the time classes `DTIME` and
`NTIME`, and that is `RunsInTime`, halting within $c_1 T(|x|) + c_2$ steps on every input $x$ and
every tape; $A(x, r)$ is the output word after $c_1 T(|x|) + c_2$ steps.

The Lean form of this hardness predicate is introduced here; the random-tape machines and their
tape law are the library's.

Source: as defined on the repository page [Hardness of a multi-output function on almost all
inputs for probabilistic time](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/TheoryOfComputation/pseudorandomness-and-one-way-functions/instance-wise-hardness-versus-randomness/almost-all-inputs-hardness.md),
which credits L. Chen and R. Tell (*Hardness vs Randomness, Revised: Uniform, Non-Black-Box, and
Instance-Wise*, FOCS 2021, ECCC TR21-080) (not read; unverified). -/
def IsHardOnAlmostAllInputs (k T : ℕ → ℕ) (f : (x : List Bool) → Fin (k x.length) → Bool) :
    Prop :=
  ∀ (c₁ c₂ w s : ℕ) (A : RandomTapeTM w s), A.RunsInTime (fun n ↦ c₁ * T n + c₂) →
    ∃ n₀ : ℕ, ∀ x : List Bool, n₀ ≤ x.length →
      RandomTapeTM.tapeLaw
        {r | (A.run x r (c₁ * T x.length + c₂)).output = List.ofFn (f x)} < 2 / 3

end Cslib.Complexity.Classes

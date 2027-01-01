/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy

@[expose] public section

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.CofinitenessSigmaThreeWanted

open Nat.Partrec (Code)

/-- **The cofiniteness index set is in Σ⁰₃.** Fix the standard numbering
$(\varphi_e)_{e\in\mathbb N}$ of partial recursive codes and write
$W_e=\mathrm{dom}(\varphi_e)$. Suppose the stage relation $m\in W_{e,s}$ is
computable jointly in $(e,m,s)$, is nondecreasing in $s$, and satisfies
$m\in W_e\iff\exists s\;m\in W_{e,s}$. Then
$\mathrm{COF}=\{e\in\mathbb N:\mathbb N\setminus W_e\text{ is finite}\}$
belongs to $\Sigma^0_3$, and for every $e$,
$e\in\mathrm{COF}\iff\exists n\;\forall m\;(m>n\to\exists s\;m\in W_{e,s})$.

Source: Arnold W. Miller, *Lecture Notes in Computability Theory*,
December 3, 2008, Proposition 7.3, Definition 38.1, and the membership half of
Proposition 40.3, https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf. Here $W_e$ uses
Mathlib's code enumeration with the stage relation taken as a hypothesis. -/
public theorem_wanted cofiniteness_sigma_three
    (stage : ℕ → ℕ → ℕ → Prop)
    (hcomputable : ComputablePred fun p : ℕ × ℕ × ℕ ↦ stage p.1 p.2.1 p.2.2)
    (hmono : ∀ e m s t : ℕ, s ≤ t → stage e m s → stage e m t)
    (happrox : ∀ e m : ℕ,
      ((Denumerable.ofNat Code e).eval m).Dom ↔ ∃ s : ℕ, stage e m s) :
    Cslib.Decidability.IsSigma 3
      (fun e : ℕ ↦ ((Denumerable.ofNat Code e).eval.Dom)ᶜ.Finite) ∧
    ∀ e : ℕ, ((Denumerable.ofNat Code e).eval.Dom)ᶜ.Finite ↔
      ∃ n : ℕ, ∀ m : ℕ, n < m → ∃ s : ℕ, stage e m s

end WantedExt.TheoryOfComputation.CofinitenessSigmaThreeWanted

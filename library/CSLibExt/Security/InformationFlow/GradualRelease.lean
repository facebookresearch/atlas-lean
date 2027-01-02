/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.InformationFlow.AttackerKnowledge

/-!
# Gradual release

`Cslib.Security.InformationFlow.GradualRelease Γ marks` says that a marked IMP command lets the
attacker's termination-insensitive knowledge change only at release events, the low events that
declassifying assignments emit. It is stated with the low-event semantics, trace language and
knowledge sets of `CSLibExt.Security.InformationFlow.AttackerKnowledge`.
-/

public section

namespace Cslib.Security.InformationFlow

variable {c : IMP.Cmd}

/-- **Gradual release.** For a security policy `Γ` and an IMP command $c$ with release marks
`marks`, the command satisfies gradual release if, for every initial low projection $M^0_L$
(represented by a store `low₀`) and every low trace $\vec\ell = \ell_1, \dots, \ell_n$ in
$L(c, M^0_L)$ (`traceLanguage Γ marks low₀`), the termination-insensitive knowledge
$k_\downarrow$ (`terminationInsensitiveKnowledge`) does not change at any event that is not a
release event: for every $i$ with $1 \le i \le n$ such that $\ell_i$ is not a release event,
$k_\downarrow(c, M^0_L, \vec\ell_{i-1}) = k_\downarrow(c, M^0_L, \vec\ell_i)$, where
$\vec\ell_i$ is the prefix $\ell_1, \dots, \ell_i$. Knowledge may be refined only at release
events.

The release events are the events `.release`, which a declassifying (marked) assignment to a low
variable emits. At the empty prefix $k_\downarrow$ is the initial knowledge $k(c, M^0_L)$
(`terminationInsensitiveKnowledge_nil`), which gives the convention
$k_\downarrow(c, M^0_L, \vec\ell_0) = k(c, M^0_L)$. The restriction to $n \ge 1$ is omitted: for
$n = 0$ the condition is vacuous.
Indexing positions from $0$, so that `events[i]` is $\ell_{i+1}$ and `events.take i` is
$\vec\ell_i$, is introduced here.

Source: as defined on the repository page `gradual-release.md` in
`graph/roadmap/ComputerScience/computer-security/declassification/`, which credits
[A. Askarov and A. Sabelfeld, *Gradual Release: Unifying Declassification, Encryption and Key
Release Policies* (Section 2, Definition 2)][askarov2007gradual] (not read; unverified). -/
def GradualRelease (Γ : Nat → Bool) (marks : CommandMarks c) : Prop :=
  ∀ (low₀ : IMP.State), ∀ events ∈ traceLanguage Γ marks low₀, ∀ (i : ℕ) (hi : i < events.length),
    (∀ low, events[i] ≠ .release low) →
      terminationInsensitiveKnowledge Γ marks low₀ (events.take i) =
        terminationInsensitiveKnowledge Γ marks low₀ (events.take (i + 1))

end Cslib.Security.InformationFlow

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Languages.OmegaLanguage
public import Mathlib.Data.Finset.Card

/-!
# Hyperproperties, hypersafety and k-safety

A trace set is a CSLib ω-language. As in `CSLibExt.Logics.LTL.FinitePrefix`, finite traces
are lists, and a list `u` is a prefix of a trace if the trace is `u ++ω w` for some infinite
suffix `w`. An observation is a finite set of such lists. Different prefixes may be realized
by different traces, and a trace set may contain traces that realize none of the prefixes.
The state type need not be inhabited, and both observations and trace sets may be empty.

## References

* Michael R. Clarkson and Fred B. Schneider, *Hyperproperties*, Journal of Computer Security
  18(6):1157–1210 (2010), §2.2 (hyperproperties and satisfaction), §3 (observations and
  hypersafety), §4 ($k$-safety), and §5 (hyperliveness).
  https://www.cs.cornell.edu/fbs/publications/Hyperproperties.pdf
-/

public section

namespace Cslib.Temporal

variable {State : Type*}

/-- **Hyperproperty.** A hyperproperty over `State` is a set of sets of infinite traces, using
`ωLanguage State` for each trace set. A trace set `T` satisfies `H` exactly when `T ∈ H`, including
when `T` is empty (Clarkson and Schneider, *Hyperproperties*, §2.2). -/
abbrev Hyperproperty (State : Type*) := Set (ωLanguage State)

private def Realizes (T : ωLanguage State) (M : Finset (List State)) : Prop :=
  ∀ u ∈ M, ∃ w : ωSequence State, u ++ω w ∈ T

/-- **Hypersafety.** Every trace set `T` outside `H` realizes a finite observation `M` such that
all trace sets realizing `M` are outside `H`. A trace set realizes `M` if each list in `M` is a
prefix of some trace in that set, possibly a different trace for each list. No nonemptiness
condition is imposed on trace sets, observations, or prefixes (Clarkson and Schneider,
*Hyperproperties*, §3). -/
def IsHypersafety (H : Set (ωLanguage State)) : Prop :=
  ∀ T ∉ H, ∃ M : Finset (List State), Realizes T M ∧ ∀ T', Realizes T' M → T' ∉ H

/-- **$k$-safety.** Every trace set `T` outside `H` realizes a finite observation `M` with at most
`k` distinct prefixes such that all trace sets realizing `M` are outside `H`. Realization requires
a trace extending each prefix, not necessarily the same trace for all prefixes. The bound is on
the size of the observation, not on prefix lengths; `k = 0` allows only the empty observation.
Trace sets and prefixes may also be empty (Clarkson and Schneider, *Hyperproperties*, §4). -/
def IsKSafety (k : ℕ) (H : Set (ωLanguage State)) : Prop :=
  ∀ T ∉ H, ∃ M : Finset (List State), M.card ≤ k ∧ Realizes T M ∧ ∀ T', Realizes T' M → T' ∉ H

/-- **Hyperliveness.** For every finite observation `M`, including the empty one, some trace set
in `H` has a trace extending each prefix in `M`. The extending trace may depend on the prefix.
The empty list is an allowed prefix; the empty observation requires only that some trace set
belong to `H` (Clarkson and Schneider, *Hyperproperties*, §5). -/
def IsHyperliveness (H : Set (ωLanguage State)) : Prop :=
  ∀ M : Finset (List State), ∃ T ∈ H, Realizes T M

private theorem realizes_iff_take {M : Finset (List State)} {T : ωLanguage State} :
    Realizes T M ↔ ∀ u ∈ M, ∃ t ∈ T, ωSequence.take u.length t = u := by
  constructor
  · intro h u hu
    obtain ⟨w, hw⟩ := h u hu
    refine ⟨u ++ω w, hw, ?_⟩
    simpa using (ωSequence.append_take (n := 0) u w).symm
  · intro h u hu
    obtain ⟨t, ht, heq⟩ := h u hu
    refine ⟨t.drop u.length, ?_⟩
    have happend := ωSequence.append_take_drop u.length t
    rw [heq] at happend
    rwa [happend]

/-- **Hypersafety via initial segments.** A hyperproperty is hypersafety exactly when each
violating trace set realizes a finite observation excluding every trace set that realizes it.
Here realization is tested by taking the initial segment of the required length on a trace
in the set for each observed list. -/
theorem isHypersafety_iff {H : Set (ωLanguage State)} : IsHypersafety H ↔
    ∀ T ∉ H, ∃ M : Finset (List State), (∀ u ∈ M, ∃ t ∈ T, ωSequence.take u.length t = u) ∧
      ∀ T', (∀ u ∈ M, ∃ t ∈ T', ωSequence.take u.length t = u) → T' ∉ H := by
  simp only [IsHypersafety, realizes_iff_take]

/-- **$k$-safety via initial segments.** A hyperproperty is $k$-safety exactly when each violating
trace set realizes a finite observation of size at most `k` that excludes every trace set
realizing it. Here realization is tested by taking the initial segment of the required length on
a trace in the set for each observed list. -/
theorem isKSafety_iff {k : ℕ} {H : Set (ωLanguage State)} : IsKSafety k H ↔
    ∀ T ∉ H, ∃ M : Finset (List State), M.card ≤ k ∧
      (∀ u ∈ M, ∃ t ∈ T, ωSequence.take u.length t = u) ∧
      ∀ T', (∀ u ∈ M, ∃ t ∈ T', ωSequence.take u.length t = u) → T' ∉ H := by
  simp only [IsKSafety, realizes_iff_take]

/-- **Hyperliveness via initial segments.** A hyperproperty is hyperliveness exactly when for
each finite observation there is a member trace set that realizes it, testing realization by
taking the initial segment of the required length on a trace in that set for each observed
list. -/
theorem isHyperliveness_iff {H : Set (ωLanguage State)} : IsHyperliveness H ↔
    ∀ M : Finset (List State), ∃ T ∈ H, ∀ u ∈ M, ∃ t ∈ T, ωSequence.take u.length t = u := by
  simp only [IsHyperliveness, realizes_iff_take]

end Cslib.Temporal

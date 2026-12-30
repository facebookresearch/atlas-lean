/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Rewriting.BottomUpSemiThue

/-!
# Membership in BU(k) is undecidable for length-increasing semi-Thue systems

The undecidability result of Durand and Sénizergues for bottom-up semi-Thue systems, stated over
the definitions of `CSLibExt.Computability.Rewriting.BottomUpSemiThue` and decidability by
multi-stack machines (`Cslib.Decidability.TM2Decidable`), and registered as a `theorem_wanted`.

* `lengthIncreasing_isBU_isBUMinus_undecidable`: for every `k ≥ 1`, no multi-stack machine
  decides, on length-increasing semi-Thue systems, whether a system is `BU(k)`, and none decides
  whether it is `BU⁻(k)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.Rewriting

/-- **Membership in $\mathrm{BU}(k)$ is undecidable for length-increasing semi-Thue systems.**
For every $k \ge 1$, it is undecidable whether a given finite length-increasing semi-Thue system
is $\mathrm{BU}(k)$, and likewise whether it is $\mathrm{BU}^-(k)$: no predicate on finite lists of
rules that is decidable by a multi-stack machine holds, on every length-increasing system $R$
(every rule $u \to v$ of $R$ has $|u| \le |v|$), exactly when $R$ is $\mathrm{BU}(k)$, and no such
predicate holds on them exactly when $R$ is $\mathrm{BU}^-(k)$. The bound $k$ is fixed and the
system is the input; its letters are natural numbers, so that a system over any finite alphabet
is an input once its letters are numbered.

Source: [I. Durand and G. Sénizergues, *Bottom-up rewriting for words and terms* (Theorem 5.11
in Section 5.2 ("Decidable/undecidable cases for semi-Thue systems"), with the numbering of
arXiv:0903.2554v2)][durand2015bottom] (not read; unverified). -/
public theorem_wanted lengthIncreasing_isBU_isBUMinus_undecidable (k : ℕ+) :
    (¬∃ p : List (Rule ℕ) → Prop, TM2Decidable p ∧
      ∀ R : List (Rule ℕ), LengthIncreasing R → (p R ↔ IsBU k R)) ∧
    ¬∃ p : List (Rule ℕ) → Prop, TM2Decidable p ∧
      ∀ R : List (Rule ℕ), LengthIncreasing R → (p R ↔ IsBUMinus k R)

end Cslib.Decidability.Rewriting

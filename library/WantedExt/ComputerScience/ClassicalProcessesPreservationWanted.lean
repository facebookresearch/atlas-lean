/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.ClassicalProcesses.SecondOrderReduction

/-!
# Subject reduction for second-order Classical Processes

Theorem 1 in §3.7 of Philip Wadler, *Propositions as Sessions*, Journal of Functional
Programming 24(2–3), 384–418, 2014, doi:10.1017/S095679681400001X. The corresponding result is
Theorem 1 of the ICFP 2012 version. This uses the full CP rules, not the exponential- and
quantifier-free `Cslib.ClassicalProcesses.HasType.preservation`.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.ClassicalProcesses.SecondOrder

/-- **Subject reduction for Classical Processes** (Wadler, Theorem 1).
For any finite typing environment `Γ` and full CP processes `p` and `q`, a one-step reduction
from `p` to `q` in `Γ` gives a typing of `q` in the same environment, with the same type on
every channel. `Step Γ p q` uses the source's derivation-level rules, including closure under
implicit weakening and contraction of client channels. The typing premises of its constructors are
for source components; such a component can itself be the entire reduct, as in `Step.oneBot`. -/
theorem_wanted Step.preservation {Atom : Type u} {Γ : Context Atom} {p q : Proc Atom}
    (h : Step Γ p q) : HasType Γ q

end Cslib.ClassicalProcesses.SecondOrder

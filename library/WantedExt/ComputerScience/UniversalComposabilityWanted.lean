/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.UniversalComposability

/-!
# The dummy adversary suffices

Canetti's claim about the dummy adversary is that a protocol UC-emulates another exactly when
the dummy adversary alone can be simulated: there is a universal adversary whose simulation
yields the simulation of every other one. One direction holds in any execution model, since the
dummy adversary is one of the adversaries the definition quantifies over, and is proved in
`Cslib.Crypto.Framework.UniversalComposability.ExecutionModel.UCEmulates.ucEmulatesDummy`. This
module states the other.

The statement carries the structure the source's proof uses, an
`ExecutionModel.Composition`: from a simulator $S_{\mathcal{D}}$ for the dummy adversary and an
arbitrary adversary $A$, the proof builds the simulator $A$ routed through $S_{\mathcal{D}}$,
and reads the two executions as executions against the environment that carries $A$. Nothing
here claims that an execution model admits such a composition; the statement assumes one.

## References

* R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school, Boston
  University, 2025, <https://www.bu.edu/riscs/files/2025/08/Canetti.pdf>: the slides "Towards
  proving the UC theorem: The Dummy Adversary" and "Proof of the dummy adversary claim".
-/

@[expose] public section

namespace WantedExt.ComputerScience.UniversalComposabilityWanted

open Cslib.Crypto.Framework.UniversalComposability

/-- **The dummy adversary suffices** (Canetti, the dummy-adversary claim). In an execution model
with a composition of machines, a protocol $\pi$ UC-emulates a protocol $\phi$ as soon as some
polynomial-time adversary simulates the dummy adversary against every polynomial-time
environment. With the converse, which holds in every model, this says that UC emulation is
equivalent to its dummy-adversary form.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Towards proving the UC theorem: The Dummy Adversary" (the
claim) and "Proof of the dummy adversary claim" (the construction the hypotheses carry). -/
theorem_wanted ucEmulates_of_ucEmulatesDummy (M : ExecutionModel) (C : M.Composition)
    (π φ : M.Protocol) (h : M.UCEmulatesDummy π φ) :
    M.UCEmulates π φ

/-- **UC emulation is simulation of the dummy adversary** (Canetti, the dummy-adversary claim,
as an equivalence). In an execution model with a composition of machines, the two forms of the
definition agree.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Towards proving the UC theorem: The Dummy Adversary". -/
theorem_wanted ucEmulates_iff_ucEmulatesDummy (M : ExecutionModel) (C : M.Composition)
    (π φ : M.Protocol) :
    M.UCEmulates π φ ↔ M.UCEmulatesDummy π φ

end WantedExt.ComputerScience.UniversalComposabilityWanted

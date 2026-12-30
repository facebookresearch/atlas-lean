/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

public section

namespace WantedExt.Logic.HanfFunctionWanted

universe u

/-- **Hanf function for abstract elementary classes.** For every infinite cardinal
$\theta$, the Hanf function has value $h(\theta)=\beth_{\operatorname{ord}((2^\theta)^+)}$.
Here $\kappa^+$ is the successor cardinal of $\kappa$, and $\operatorname{ord}(\kappa)$
is the least ordinal of cardinality $\kappa$.

Source: S. Vasey, *Shelah's eventual categoricity conjecture in universal classes: part I*,
Notation 1.6, *Annals of Pure and Applied Logic* (2017). -/
def_wanted hanfFunction :
    {h : {θ : Cardinal.{u} // Cardinal.aleph0 ≤ θ} → Cardinal.{u} //
      ∀ θ, h θ = Cardinal.beth (Cardinal.ord (Order.succ ((2 : Cardinal.{u}) ^ θ.val)))}

end WantedExt.Logic.HanfFunctionWanted

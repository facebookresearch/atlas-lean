/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section

namespace WantedExt.Analysis.SublogarithmicHarmonicRemovableSingularityWanted

open Filter Topology

/-- **Removable singularity for harmonic functions of sublogarithmic growth.** Let $U \subseteq
\mathbb{C}$ be open, $p \in U$, and $f$ a real-valued function harmonic on $U \setminus \{p\}$. If
$f(z)/\log|z-p| \to 0$ as $z \to p$ with $z \ne p$, then there exists a function $g$ harmonic on all
of $U$ that agrees with $f$ on $U \setminus \{p\}$.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10, §7.3.1, Theorem 7.3.1, pp. 183–184 (https://www.jirka.org/ca/ca.pdf#page=183). The boundary maximum/minimum principle used in the proof is posed as Exercise 7.1.11, p. 170 (https://www.jirka.org/ca/ca.pdf#page=170). -/
theorem_wanted exists_harmonicOnNhd_extension_of_sublogarithmic_growth
    (U : Set ℂ) (p : ℂ) (f : ℂ → ℝ)
    (hU : IsOpen U) (hp : p ∈ U)
    (hf : InnerProductSpace.HarmonicOnNhd f (U \ {p}))
    (hlim : Tendsto (fun z => f z / Real.log ‖z - p‖) (𝓝[≠] p) (𝓝 0)) :
    ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g U ∧ Set.EqOn g f (U \ {p})

end WantedExt.Analysis.SublogarithmicHarmonicRemovableSingularityWanted

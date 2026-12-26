/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.GroupTheory.KazhdanConstant

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GroupTheory

universe u

/-- **Regular-representation characterization of the finite-group Kazhdan constant.** For a
finite group `G` of order at least two and a nonempty subset `S`, the set
`kazhdanDisplacements G S hS` is nonempty, and the Kazhdan constant equals the infimum of
$\max_{s\in S}\|\lambda(s)v-v\|$ over unit vectors $v\in\ell^2(G)$ orthogonal to the constant
functions, where $(\lambda(g)v)(t)=v(g^{-1}t)$ is left translation. This orthogonal complement
contains unit vectors and no nonzero invariant vector, and the constant lies in $[0,2]$.

Source: M. Neuhauser, *Kazhdan Constants for Compact Groups*,
[Theorem 1](https://www.math.tugraz.at/~neuhauser/tmp/compact.pdf) (author copy, p. 2), for
reduction to the regular representation on the orthogonal complement of constants.
The source does not state the explicit finite-group nonemptiness and `[0, 2]` bound in this
form. Here `ℓ²(G)` uses counting measure instead of probability Haar measure. -/
theorem_wanted kazhdanConstant_regular_spec (G : Type u) [Group G] [Fintype G] [Nontrivial G]
    (S : Finset G) (hS : S.Nonempty) :
    let E := EuclideanSpace ℂ G
    let orthogonalToConstants (v : E) :=
      ∀ c : ℂ, inner ℂ (WithLp.toLp 2 (fun _ : G => c) : E) v = 0
    let translate (g : G) (v : E) : E := WithLp.toLp 2 (fun x : G => v (g⁻¹ * x))
    let regular : Set ℝ := {d | ∃ v : E, ‖v‖ = 1 ∧ orthogonalToConstants v ∧
      d = S.sup' hS (fun s => ‖translate s v - v‖)}
    (kazhdanDisplacements G S hS).Nonempty ∧ regular.Nonempty ∧
      (∀ v : E, orthogonalToConstants v → (∀ g : G, translate g v = v) → v = 0) ∧
      kazhdanConstant G S hS = sInf regular ∧ kazhdanConstant G S hS ∈ Set.Icc 0 2

end MathlibExt.GroupTheory

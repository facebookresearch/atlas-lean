/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.Basic
import MathlibExt.AlgebraicGeometry.TropicalVariety

/-!
# Archimedean amoebas

This module specifies the amoeba of a nonzero complex Laurent polynomial.
-/

namespace MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

/-- **Archimedean amoeba of a complex Laurent polynomial.** For a nonzero Laurent polynomial
`f` in `n` variables over `ℂ`, the amoeba is the closed subset of `ℝⁿ` consisting of the
vectors of natural logarithms of the complex moduli of the coordinates of torus zeros of `f`.
Each connected component of its complement is convex. The nonzero hypothesis restricts the
domain of the construction, although the image formula alone also makes sense for zero.

Source: [Israel M. Gelfand, Mikhail M. Kapranov, and Andrei V. Zelevinsky,
*Discriminants, Resultants, and Multidimensional Determinants* (Birkhäuser, 1994, Chapter 6,
Section 1, Definition 1.1 and Corollary 1.6,
pp. 194–197)][gkz1994discriminants] (not read; unverified).

Source: [Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*
(Graduate Studies in Mathematics 161, American Mathematical Society, 2015, Section 1.4,
pp. 17–19)][maclaganSturmfels2015tropical] (not read; unverified). -/
def_wanted archimedeanAmoeba {n : ℕ} (f : LaurentPoly ℂ n) (_hf : f ≠ 0) :
    {A : Set (Fin n → ℝ) //
      A = (fun z : Fin n → ℂˣ ↦ fun i ↦ Real.log ‖(z i : ℂ)‖) '' {z | evalTorus f z = 0} ∧
      IsClosed A ∧ ∀ w ∈ Aᶜ, Convex ℝ (connectedComponentIn Aᶜ w)}

end MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

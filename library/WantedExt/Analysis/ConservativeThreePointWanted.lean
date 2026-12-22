/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

namespace MathlibExt.Analysis.FiniteVolume

/-- The updated value at cell `j` is `U j - ratio * (F (U j, U (j + 1)) - F (U (j - 1), U j))`.
The flux difference is outgoing minus incoming. Integer indices and finite periodic grids are examples. -/
@[expose] public def threePointUpdate {ι : Type*} [AddGroupWithOne ι]
    (F : ℝ × ℝ → ℝ) (ratio : ℝ) (U : ι → ℝ) (j : ι) : ℝ :=
  U j - ratio * (F (U j, U (j + 1)) - F (U (j - 1), U j))

/-- **Conservative three-point finite-volume scheme and discrete mass conservation.**
For the scalar law `u_t + f(u)_x = 0`, the continuous numerical flux `F` witnesses
conservation form through `threePointUpdate`, with mesh ratio `Δt / Δx`. The diagonal
condition `F (u, u) = f u` expresses consistency; adding `LocallyLipschitz F` gives
locally Lipschitz consistency.

For integer-indexed cell averages, local Lipschitz continuity, an `ℓ¹` current state
(expressed by unordered real summability), and `f 0 = 0` ensure summable interface fluxes,
exact telescoping, a summable updated state, and conservation of width-weighted mass.
On a finite periodic grid the interface fluxes telescope and mass is conserved without
these additional assumptions. `NeZero N` specifies a nonempty periodic grid.

Source: R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University
Press, 2002, §4.1, pp. 64–67, and §12.9, pp. 237–239,
https://doi.org/10.1017/CBO9780511791253. -/
theorem_wanted threePoint_mass_eq
    (f : ℝ → ℝ) (hf : Continuous f)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hconsistent : ∀ u : ℝ, F (u, u) = f u)
    (Δx Δt : ℝ) (hΔx : 0 < Δx) (hΔt : 0 < Δt) :
    (∀ (hlocal : LocallyLipschitz F) (hzero : f 0 = 0)
        (U : ℕ → ℤ → ℝ) (n : ℕ) (hU : Summable (U n))
        (hupdate : ∀ j : ℤ,
          U (n + 1) j = threePointUpdate F (Δt / Δx) (U n) j),
      Summable (fun j : ℤ => F (U n j, U n (j + 1))) ∧
      (∑' j : ℤ, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 ∧
      Summable (U (n + 1)) ∧
      (∑' j : ℤ, U (n + 1) j * Δx) = ∑' j : ℤ, U n j * Δx) ∧
    (∀ (N : ℕ) [NeZero N] (U : ℕ → ZMod N → ℝ) (n : ℕ)
        (hupdate : ∀ j : ZMod N,
          U (n + 1) j = threePointUpdate F (Δt / Δx) (U n) j),
      (∑ j : ZMod N, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 ∧
      (∑ j : ZMod N, U (n + 1) j * Δx) = ∑ j : ZMod N, U n j * Δx)

end MathlibExt.Analysis.FiniteVolume

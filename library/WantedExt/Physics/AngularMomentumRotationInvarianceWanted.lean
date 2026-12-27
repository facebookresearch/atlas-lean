/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Angular momentum from rotation invariance -/

open Set
open scoped Matrix

namespace WantedExt.Physics

/-- Take `N` particles in `ℝ³`, a configuration being `x : Fin N → Fin 3 → ℝ`, with masses
`m i > 0` and a potential `V : (Fin N → Fin 3 → ℝ) → ℝ` of class `C²`. The Lagrangian is
`L t x v = ∑ i, (1 / 2) * m i * (v i ⬝ᵥ v i) - V x`, on the whole configuration space and for
all times. As in `WantedExt.Physics.noether_pointSymmetry_charge`, write `∂ᵥL t x v` for
`fderiv ℝ (fun w => L t x w) v` and `∂ₓL t x v` for `fderiv ℝ (fun y => L t y v) x`, and call a
solution on an open interval `I` (open, order connected and nonempty) a curve `q` that is `C²`
on `I` and satisfies the Euler–Lagrange equations
`d/dt ∂ᵥL t (q t) (q' t) = ∂ₓL t (q t) (q' t)` at every `t ∈ I`, with `q' = deriv q`. The
angular momentum is `J t = ∑ i, m i • (q t i ⨯₃ q' t i)`.

1. Suppose `V (fun i => R *ᵥ x i) = V x` for every `R` in `SO(3)` and every `x`. For each
   `ω : Fin 3 → ℝ`, the field `ξ x = fun i => ω ⨯₃ x i` satisfies the symmetry condition of
   `WantedExt.Physics.noether_pointSymmetry_charge` with `F = 0`:
   `∂ₓL t x v (ξ x) + ∂ᵥL t x v (fderiv ℝ ξ x v) = 0` for all `t`, `x`, `v`; its Noether charge
   is `∂ᵥL t x v (ξ x) = ω ⬝ᵥ ∑ i, m i • (x i ⨯₃ v i)`; and `J` is constant on `I` along every
   solution.
2. For every vector `n : Fin 3 → ℝ`, if `V (fun i => R *ᵥ x i) = V x` holds for every `R` in
   `SO(3)` with `R *ᵥ n = n` and every `x`, then `n ⬝ᵥ J` is constant on `I` along every
   solution. The vector `n` need not be a unit vector.

Sources (credited by the planned statement): E. Noether, "Invariante Variationsprobleme",
Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische
Klasse 1918, 235–257, https://eudml.org/doc/59024 (not read; unverified); V. I. Arnold,
*Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989, Chapter 4,
https://doi.org/10.1007/978-1-4757-2063-1 (not read; unverified). -/
public theorem_wanted angularMomentum_conserved_of_rotationInvariant {N : ℕ} (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (V : (Fin N → Fin 3 → ℝ) → ℝ) (hV : ContDiff ℝ 2 V)
    (L : ℝ → (Fin N → Fin 3 → ℝ) → (Fin N → Fin 3 → ℝ) → ℝ)
    (hL : ∀ t x v, L t x v = ∑ i, (1 / 2) * m i * (v i ⬝ᵥ v i) - V x) :
    ((∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x, V (fun i => R *ᵥ x i) = V x) →
      (∀ ω : Fin 3 → ℝ,
        (∀ t x v,
          fderiv ℝ (fun y => L t y v) x (fun i => ω ⨯₃ x i) +
            fderiv ℝ (fun w => L t x w) v
              (fderiv ℝ (fun y : Fin N → Fin 3 → ℝ => fun i => ω ⨯₃ y i) x v) = 0) ∧
        ∀ t x v, fderiv ℝ (fun w => L t x w) v (fun i => ω ⨯₃ x i) =
          ω ⬝ᵥ ∑ i, m i • (x i ⨯₃ v i)) ∧
      ∀ I : Set ℝ, IsOpen I ∧ I.OrdConnected ∧ I.Nonempty →
        ∀ q : ℝ → Fin N → Fin 3 → ℝ, ContDiffOn ℝ 2 q I →
          (∀ t ∈ I, deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
            fderiv ℝ (fun y => L t y (deriv q t)) (q t)) →
          ∀ s ∈ I, ∀ t ∈ I,
            ∑ i, m i • (q s i ⨯₃ deriv q s i) = ∑ i, m i • (q t i ⨯₃ deriv q t i)) ∧
    ∀ n : Fin 3 → ℝ,
      (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ n = n →
        ∀ x, V (fun i => R *ᵥ x i) = V x) →
      ∀ I : Set ℝ, IsOpen I ∧ I.OrdConnected ∧ I.Nonempty →
        ∀ q : ℝ → Fin N → Fin 3 → ℝ, ContDiffOn ℝ 2 q I →
          (∀ t ∈ I, deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
            fderiv ℝ (fun y => L t y (deriv q t)) (q t)) →
          ∀ s ∈ I, ∀ t ∈ I,
            n ⬝ᵥ ∑ i, m i • (q s i ⨯₃ deriv q s i) = n ⬝ᵥ ∑ i, m i • (q t i ⨯₃ deriv q t i)

end WantedExt.Physics

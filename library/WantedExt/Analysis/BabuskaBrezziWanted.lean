/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
public import MathlibExt.Analysis.InnerProductSpace.BanachNecasBabuska

namespace MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi

open BanachNecasBabuska

/-- **Babuška–Brezzi theorem for saddle-point problems.** On real Hilbert spaces `V` and `Q`,
let `a` and `b` be bounded bilinear forms on `V × V` and `V × Q`. The mixed equations
`a u w + b w p = f w` and `b u q = g q` have a unique solution `(u, p)` for every pair
of continuous linear functionals `f` and `g` if and only if `a` on the constraint kernel
satisfies a lower inf–sup bound and right nondegeneracy, and `b` satisfies a lower inf–sup
bound in the multiplier variable. The lower bounds use the dual norm, i.e., the supremum
of the absolute value on the closed unit ball. This formulation also covers the zero spaces.

If `a` is right nondegenerate on the constraint kernel, then for any positive lower bounds
`α` and `β` as above, the unique solution exists and satisfies
`‖u‖ ≤ α⁻¹ ‖f‖ + β⁻¹ (1 + ‖a‖ / α) ‖g‖` and
`‖p‖ ≤ β⁻¹ (1 + ‖a‖ / α) ‖f‖ + (‖a‖ / β²) (1 + ‖a‖ / α) ‖g‖`,
where `‖a‖` is the operator norm of the curried form.

See Guermond, *Math 661: Well-posedness and saddle point problems*, Theorems 30.1–30.2,
conditions (30.5)–(30.6), and estimates (30.7), specialized to Hilbert spaces. -/
theorem_wanted wellPosed_iff_and_estimates
    {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    ((∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ),
        ∃! z : V × Q, IsSolution a b f g z.1 z.2) ↔
      IsInfSup (kernelForm a b) ∧ IsNondegenerate (kernelForm a b) ∧ IsInfSup b.flip) ∧
    ∀ (α β : ℝ), 0 < α → 0 < β →
      (∀ v : LinearMap.ker b.toLinearMap, α * ‖v‖ ≤ ‖kernelForm a b v‖) →
      IsNondegenerate (kernelForm a b) → (∀ p : Q, β * ‖p‖ ≤ ‖b.flip p‖) →
      ∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ),
        ∃ u p, IsSolution a b f g u p ∧
          ‖u‖ ≤ α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖ ∧
          ‖p‖ ≤ β⁻¹ * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖

end MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi

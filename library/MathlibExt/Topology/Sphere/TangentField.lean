/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathlibExt.Geometry.Manifold.HairyBall

/-!
# Nowhere-zero continuous tangent fields on spheres

In odd dimensions, pair the real coordinates into complex ones. Multiplication by $i$ sends
each point to a nonzero vector orthogonal to it. In even dimensions the hairy ball theorem
rules out such a field.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Theorem 2.28,
  p. 135. Page numbers here are those of that edition.
-/

public section

namespace AlgebraicTopology

/-- **A sphere admits a nowhere-zero continuous tangent field exactly in odd dimension.**
For $n\ge 0$, let $S^n$ be the unit sphere in $\mathbb R^{n+1}$. There exists a continuous
map $v:S^n\to\mathbb R^{n+1}$ such that at every $x\in S^n$ the vector $v(x)$ is nonzero
and perpendicular to $x$ if and only if $n$ is odd.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Theorem 2.28, p. 135. -/
theorem exists_nonvanishing_tangentField_sphere_iff_odd (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    (∃ v : C(Metric.sphere (0 : E) 1, E), ∀ x, inner ℝ (v x) (x : E) = 0 ∧ v x ≠ 0) ↔ Odd n := by
  intro E
  constructor
  · rintro ⟨v, hv⟩
    by_contra hn
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
    have hdim : Module.finrank ℝ E = 2 * k + 1 := by simp [E, hk, two_mul]
    obtain ⟨x, hx⟩ := MathlibExt.Geometry.Manifold.HairyBallWanted.hairyBall_even_sphere_ambient
      hdim v v.continuous (fun x => (hv x).1)
    exact (hv x).2 hx
  · rintro ⟨k, hk⟩
    let F := EuclideanSpace ℂ (Fin (k + 1))
    let _ : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
    have hdim : n + 1 = Module.finrank ℝ F := by
      rw [← Module.finrank_mul_finrank ℝ ℂ F, Complex.finrank_real_complex]
      simp [F, hk, Nat.mul_add]
    let e : E ≃ₗᵢ[ℝ] F := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).equiv
      (stdOrthonormalBasis ℝ F) (finCongr hdim)
    let v : C(Metric.sphere (0 : E) 1, E) :=
      ⟨fun x => e.symm (Complex.I • e (x : E)), e.symm.continuous.comp
        ((e.continuous.comp continuous_subtype_val).const_smul Complex.I)⟩
    refine ⟨v, fun x => ⟨?_, ?_⟩⟩
    · rw [← e.inner_map_map, real_inner_comm]
      change inner ℝ (e (x : E)) (e (e.symm (Complex.I • e (x : E)))) = 0
      rw [e.apply_symm_apply]
      exact real_inner_I_smul_self ℂ (e (x : E))
    · have hx : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
      exact (map_ne_zero_iff e.symm e.symm.injective).2
        (smul_ne_zero Complex.I_ne_zero ((map_ne_zero_iff e e.injective).2 hx))

end AlgebraicTopology

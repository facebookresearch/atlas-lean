/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.StormerVerlet
import Mathlib.Tactic.Abel

/-!
# Symmetry and reversibility of the Störmer–Verlet method

The Störmer–Verlet step `stormerVerlet f h` is a bijection of `E × E` whose inverse is the step
with the opposite step size, `stormerVerlet f (-h)`. It is also reversible with respect to the
velocity reflection `(q, v) ↦ (q, -v)`: reflecting the output of a step gives the backward step
applied to the reflected input. Both hold for every acceleration `f` and every real step `h`.

## References

* [E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration illustrated by the
  Störmer–Verlet method*][hairer2003geometric]
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Symmetry and reversibility of the Störmer–Verlet method.** Let $E$ be a real vector
space, let $f : E \to E$ be any map, and for a real step $h$ (zero and negative steps
included) let $\Phi_h$ be the Störmer–Verlet step `stormerVerlet f h` for $\ddot q = f(q)$.
Then:

1. Symmetry: $\Phi_h$ is a bijection of $E \times E$ and $\Phi_{-h}$ is its inverse, that is
   $\Phi_{-h}(\Phi_h(z)) = z$ and $\Phi_h(\Phi_{-h}(z)) = z$ for every $z \in E \times E$.
2. Reversibility: with $\rho(q, v) = (q, -v)$, $\rho \circ \Phi_h = \Phi_{-h} \circ \rho$,
   which by part 1 is $\rho \circ \Phi_h = \Phi_h^{-1} \circ \rho$; equivalently,
   $\Phi_h(q, v) = (\hat q, \hat v)$ implies $\Phi_h(\hat q, -\hat v) = (q, -v)$.

Sources: [E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration illustrated by
the Störmer–Verlet method* (§2.1, pp. 10–11, (2.1), (2.3), (2.4), (2.6) and Theorem
2.1)][hairer2003geometric]:
(2.1) for part 1, (2.4) for $\rho \circ \Phi_h = \Phi_{-h} \circ \rho$, (2.3) and (2.6) for the
two other forms of part 2, and Theorem 2.1 for both parts, for the one-step formulation (1.5).
The source reads these relations off the update formulas. The arbitrary real vector space $E$
is this statement's generality, and the Lean proof, a direct computation with the three update
formulas, is derived here.

Source claims: the symplectic Euler methods (1.8) and (1.9) are not symmetric in the sense of
(2.1): the time reflection that leaves the Störmer–Verlet method unchanged turns each of them
into the other (§2.1, p. 10). The source credits Stoffer (1988) with first emphasizing the
importance of reversibility in numerical analysis (§2.1, p. 10). -/
theorem stormerVerlet_symmetric_and_reversible (f : E → E) (h : ℝ) :
    Function.Bijective (stormerVerlet f h) ∧
      Function.LeftInverse (stormerVerlet f (-h)) (stormerVerlet f h) ∧
      Function.RightInverse (stormerVerlet f (-h)) (stormerVerlet f h) ∧
      (fun z : E × E ↦ (z.1, -z.2)) ∘ stormerVerlet f h =
        stormerVerlet f (-h) ∘ (fun z : E × E ↦ (z.1, -z.2)) ∧
      ∀ q v q' v' : E, stormerVerlet f h (q, v) = (q', v') →
        stormerVerlet f h (q', -v') = (q, -v) := by
  -- The backward step undoes the forward step, for every step size.
  have hleft (k : ℝ) : Function.LeftInverse (stormerVerlet f (-k)) (stormerVerlet f k) := by
    rintro ⟨q, v⟩
    have hw : verletHalfVelocity f (-k) (q + k • verletHalfVelocity f k q v)
        (verletHalfVelocity f k (q + k • verletHalfVelocity f k q v)
          (verletHalfVelocity f k q v)) = verletHalfVelocity f k q v := by
      simp only [verletHalfVelocity, neg_div, neg_smul]
      abel
    have hq : q + k • verletHalfVelocity f k q v + -k • verletHalfVelocity f k q v = q := by
      rw [neg_smul, add_neg_cancel_right]
    simp only [stormerVerlet, hw, hq]
    simp only [verletHalfVelocity, neg_div, neg_smul]
    abel_nf
  -- Reflecting the velocity turns a forward step into a backward step.
  have hrho : (fun z : E × E ↦ (z.1, -z.2)) ∘ stormerVerlet f h =
      stormerVerlet f (-h) ∘ (fun z : E × E ↦ (z.1, -z.2)) := by
    funext z
    obtain ⟨q, v⟩ := z
    have hw : verletHalfVelocity f (-h) q (-v) = -verletHalfVelocity f h q v := by
      simp only [verletHalfVelocity, neg_div, neg_smul]
      abel
    simp only [Function.comp_apply, stormerVerlet, hw, smul_neg, neg_smul, neg_neg]
    simp only [verletHalfVelocity, neg_div, neg_smul]
    ext
    · rfl
    · simp only [neg_add_rev]
      abel
  have hright : Function.RightInverse (stormerVerlet f (-h)) (stormerVerlet f h) := by
    intro z
    simpa only [neg_neg] using hleft (-h) z
  refine ⟨⟨(hleft h).injective, hright.surjective⟩, hleft h, hright, hrho, ?_⟩
  intro q v q' v' hz
  have key := congrFun hrho (q, v)
  simp only [Function.comp_apply, hz] at key
  rw [key, hright]

end MathlibExt.Analysis.Numerical

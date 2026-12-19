/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Basic
public import MathlibExt.Analysis.PDE.HarmonicDecay

public section

namespace WantedExt.Analysis.HalfSpaceZeroDirichletWanted

/-- **Zero Dirichlet data in a half-space.** Let $H=\{x\in\mathbb R^n:x_n>0\}$ with $n\ge 1$.
For every $a\in\mathbb R$, the function $u_a(x)=a x_n$ on $\overline H$ is harmonic in $H$,
continuous on $\overline H$, and zero on $\{x_n=0\}$. Hence the Dirichlet problem on $H$ with
zero boundary values has infinitely many classical solutions,
pairwise distinct on $\overline H$.

Source: J. Kinnunen, *Partial Differential Equations*, Aalto University, 2025, §4.10,
Theorem 4.56 and Remark 4.57(2), p. 135 (bounded uniqueness and half-space counterexample);
Definition 4.1, p. 97 (classical harmonicity). -/
theorem_wanted halfSpace_zeroDirichlet_infinite {n : ℕ} :
    (∀ a : ℝ,
      MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn
        {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}
        (fun x => a * x (Fin.last n)) ∧
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin (n + 1)) => a * x (Fin.last n))
        (closure {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}) ∧
      ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        x (Fin.last n) = 0 → a * x (Fin.last n) = 0) ∧
    Set.Infinite
      ((fun u => (closure {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 <
        x (Fin.last n)}).domRestrict u) ''
        {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ |
          MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn
            {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} u ∧
          ContinuousOn u
            (closure {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}) ∧
          ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
            x (Fin.last n) = 0 → u x = 0})

end WantedExt.Analysis.HalfSpaceZeroDirichletWanted

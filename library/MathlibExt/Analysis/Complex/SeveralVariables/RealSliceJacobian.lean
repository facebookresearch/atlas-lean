/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# The holomorphic Jacobian on the real coordinate slice

Let `F : ℂⁿ → ℂᵐ` be holomorphic on an open set `U` and real at the real points of `U`. At a real
point `p` of `U`, the Jacobian matrix of the restriction `F_ℝ` of `F` to the real slice equals the
complex Jacobian matrix of `F`; in particular the complex Jacobian has real entries there.

## Main results

* `Complex.jacobianMatrix_re_comp_ofReal_eq_fderiv`: for `F_ℝ y = Re F(y)` on real vectors `y`,
  each entry `∂(F_ℝ)ᵢ/∂xⱼ(p)` of main's `MetaMathlibExt.jacobianMatrix` equals the complex
  Jacobian entry `∂Fᵢ/∂zⱼ(p) = DF(p)(eⱼ)ᵢ`, and the latter is real.

## Implementation notes

Along the real line `t ↦ p + t eⱼ` the map `F` has derivative `DF(p)(eⱼ)` at `t = 0`, by the chain
rule for the restriction of scalars of `DF(p)` to `ℝ`. Its real part is the Jacobian entry of
`F_ℝ`. Its imaginary part vanishes near `t = 0`, as those points of the line are real points of
`U`, so the imaginary part of `DF(p)(eⱼ)` is `0`. Taking real parts to define `F_ℝ` is harmless:
on the real slice the values of `F` are real.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.3) (not read; unverified)][lebl2026scv]
-/

open Filter Topology

public section

namespace Complex

/-- **The holomorphic Jacobian on the real coordinate slice.** Let $U \subseteq \mathbb{C}^n$ be
open and $F : \mathbb{C}^n \to \mathbb{C}^m$ holomorphic on $U$, with $F(U \cap \mathbb{R}^n)
\subseteq \mathbb{R}^m$: the components of $F$ are real at the real points of $U$. Let
$F_{\mathbb{R}}(y) = \operatorname{Re} F(y)$ for real vectors $y$, the restriction of $F$ to
$U \cap \mathbb{R}^n$ (on that set the values of $F$ are real). Then at every
$p \in U \cap \mathbb{R}^n$ and for all $1 \le i \le m$, $1 \le j \le n$, the real Jacobian entry
$\partial (F_{\mathbb{R}})_i / \partial x_j (p)$ equals the complex Jacobian entry
$\partial F_i / \partial z_j (p)$; in particular the complex Jacobian has real entries at $p$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.3, Exercise 1.3.3,
p. 30) (not read; unverified)][lebl2026scv]. The proof is derived here. -/
theorem jacobianMatrix_re_comp_ofReal_eq_fderiv {n m : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {F : (Fin n → ℂ) → (Fin m → ℂ)} (hF : DifferentiableOn ℂ F U)
    (hreal : ∀ y : Fin n → ℝ, (fun k => (y k : ℂ)) ∈ U → ∀ i, (F (fun k => (y k : ℂ)) i).im = 0)
    {x : Fin n → ℝ} (hx : (fun k => (x k : ℂ)) ∈ U) (i : Fin m) (j : Fin n) :
    (MetaMathlibExt.jacobianMatrix (fun y i => (F (fun k => (y k : ℂ)) i).re) x i j : ℂ) =
        fderiv ℂ F (fun k => (x k : ℂ)) (Pi.single j 1) i ∧
      (fderiv ℂ F (fun k => (x k : ℂ)) (Pi.single j 1) i).im = 0 := by
  set p : Fin n → ℂ := fun k => (x k : ℂ) with hp
  set A := fderiv ℂ F p with hA
  set e : Fin n → ℂ := Pi.single j 1 with he
  -- The real line through `p` in the direction `eⱼ`, as real vectors and as complex vectors.
  have hline (t : ℝ) : (fun k => ((x + t • (Pi.single j (1 : ℝ) : Fin n → ℝ)) k : ℂ)) =
      p + t • e := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [hp, he]
    · simp [hp, he, hk]
  -- Along that line, `F` has derivative `A eⱼ` at `t = 0`.
  have hFp : HasFDerivAt F (A.restrictScalars ℝ) p :=
    ((hF.differentiableAt (hU.mem_nhds hx)).hasFDerivAt).restrictScalars ℝ
  have hlin : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
    simp only [id, one_smul] at h
    exact h
  have hFp' : HasFDerivAt F (A.restrictScalars ℝ) (p + (0 : ℝ) • e) := by
    simpa using hFp
  have hcomp : HasDerivAt (fun t : ℝ => F (p + t • e)) (A e) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (l := F) (0 : ℝ) hFp' hlin
    exact h
  have hi : HasDerivAt (fun t : ℝ => F (p + t • e) i) (A e i) 0 := hasDerivAt_pi.1 hcomp i
  -- The real part gives the Jacobian entry of `F_ℝ`.
  have hre : HasDerivAt (fun t : ℝ => (F (p + t • e) i).re) (A e i).re 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (l := reCLM) (0 : ℝ) reCLM.hasFDerivAt hi
    exact h
  -- The imaginary part vanishes near `t = 0`, so its derivative there is `0`.
  have him : HasDerivAt (fun t : ℝ => (F (p + t • e) i).im) (A e i).im 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (l := imCLM) (0 : ℝ) imCLM.hasFDerivAt hi
    exact h
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (F (p + t • e) i).im = 0 := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, p + t • e ∈ U := by
      refine hlin.continuousAt.preimage_mem_nhds ?_
      simpa using hU.mem_nhds hx
    filter_upwards [hmem] with t ht
    rw [← hline t] at ht ⊢
    exact hreal _ ht i
  have him0 : (A e i).im = 0 :=
    him.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hjac : MetaMathlibExt.jacobianMatrix (fun y i => (F (fun k => (y k : ℂ)) i).re) x i j =
      (A e i).re := by
    rw [MetaMathlibExt.jacobianMatrix_apply]
    simp only [hline]
    exact hre.deriv
  refine ⟨?_, him0⟩
  rw [hjac]
  exact ext (by simp) (by simp [him0])

end Complex

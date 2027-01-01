/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Small bounded cutoffs in a fixed Sobolev gradient term

For $u \in W^{1,p}(\mathbb R^n)$ with $1 < p < \infty$ and cutoffs $0 \le v_j \le 1$ in
$W^{1,p}(\mathbb R^n)$ tending to zero in $L^p$, a subsequence tends to zero almost everywhere
and makes $\lVert v_{j_k} \nabla u \rVert_{L^p}$ tend to zero.

## Main results

* `small_bounded_cutoffs_sobolev_gradient`: the statement above.

## References

* [Juha Kinnunen, *Sobolev Spaces* (§4.5, proof of Theorem 4.34, step (3), p. 116, the
  subsequence and dominated-convergence estimate for $v_i \nabla u$)][kinnunen2026sobolev]
  (not read; unverified)
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem

namespace MathlibExt.Analysis.SobolevSmallCutoffs

/-- **Small bounded cutoffs in a fixed Sobolev gradient term.** Fix an integer $n \ge 1$, an
exponent $1 < p < \infty$, and a real Sobolev function $u \in W^{1,p}(\mathbb R^n)$ with weak
gradient $\nabla u$. Let $(v_j)_{j \ge 1}$ be real Sobolev functions in $W^{1,p}(\mathbb R^n)$ with
$0 \le v_j \le 1$ Lebesgue-almost everywhere and $v_j \to 0$ in $L^p(\mathbb R^n)$. Then there is a
subsequence $(v_{j_k})_{k \ge 1}$ converging to zero almost everywhere such that

$$
\lim_{k \to \infty} \lVert v_{j_k} \nabla u \rVert_{L^p(\mathbb R^n)} = 0.
$$

Here $W^{1,p}(\mathbb R^n)$ is main's `MemSobolevWk 1 p`, and the weak gradient is a vector field
$G : \mathbb R^n \to \mathbb R^n$ whose $i$-th coordinate is a weak first derivative of $u$ in
$L^p$ (`IsWeakDeriv u (fun x => G x i) (Pi.single i 1)` and `MemLp (fun x => G x i) p`, the form
in which `MemSobolevWk` provides first derivatives). $\lVert v \nabla u \rVert_{L^p}$ is
`eLpNorm (fun x => v x • G x) p` with the Euclidean norm, the sequence is indexed from $0$, and
the subsequence is $v \circ \varphi$ for a strictly increasing $\varphi$. The hypotheses $n \ge 1$
and $u \in W^{1,p}(\mathbb R^n)$ are kept because the page states them; the proof does not use
them, since the gradient hypothesis already carries the $L^p$ bound it needs, and the
weak-derivative relation in the gradient hypothesis is not used either.

Source: as stated on the repository page `graph/roadmap/Analysis/potential-theory/`
`capacity-and-asymmetry/capacity-and-zero-sobolev-boundary-values/`
`small-bounded-cutoffs-in-a-fixed-sobolev-gradient-term.md`, which credits [Juha Kinnunen,
*Sobolev Spaces* (§4.5, proof of Theorem 4.34, step (3), p. 116, the subsequence and
dominated-convergence estimate for $v_i \nabla u$)][kinnunen2026sobolev] (not read; unverified). -/
theorem small_bounded_cutoffs_sobolev_gradient {n : ℕ} (_hn : 1 ≤ n) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp : p < ∞) {u : E n → ℝ} (_hu : MemSobolevWk 1 p u) {G : E n → E n}
    (hG : ∀ i : Fin n, IsWeakDeriv u (fun x => G x i) (Pi.single i 1) ∧
      MemLp (fun x => G x i) p volume)
    {v : ℕ → E n → ℝ} (hv : ∀ j, MemSobolevWk 1 p (v j))
    (hv01 : ∀ j, ∀ᵐ x ∂volume, 0 ≤ v j x ∧ v j x ≤ 1)
    (hvLp : Tendsto (fun j => eLpNorm (v j) p volume) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ᵐ x ∂volume, Tendsto (fun k => v (φ k) x) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (fun x => v (φ k) x • G x) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hptop : p ≠ ∞ := hp.ne
  -- An almost everywhere convergent subsequence.
  have hmeas : TendstoInMeasure volume v atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 (by simpa using hvLp)
  obtain ⟨φ, hφ, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨φ, hφ, by simpa using hae, ?_⟩
  -- Dominated convergence for the `p`-th powers, with dominating function `|∇u|^p`.
  have hGLp : MemLp G p volume := MemLp.of_eval_piLp fun i => (hG i).2
  have hvmeas : ∀ j, AEStronglyMeasurable (v j) volume := fun j => (hv j).1.aestronglyMeasurable
  set q := p.toReal with hq
  have hq0 : 0 < q := ENNReal.toReal_pos hp0 hptop
  have hlint : Tendsto (fun k => ∫⁻ x, ‖v (φ k) x • G x‖ₑ ^ q ∂volume) atTop
      (𝓝 (∫⁻ _x : E n, (0 : ℝ≥0∞) ∂volume)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖G x‖ₑ ^ q) ?_ ?_ ?_ ?_
    · intro k
      exact (((hvmeas (φ k)).smul hGLp.aestronglyMeasurable).eNorm.pow_const q)
    · intro k
      filter_upwards [hv01 (φ k)] with x hx
      gcongr
      rw [eNorm_smul]
      calc ‖v (φ k) x‖ₑ * ‖G x‖ₑ ≤ 1 * ‖G x‖ₑ := by
            gcongr
            rw [Real.eNorm_eq_ofReal hx.1]
            exact ENNReal.ofReal_le_one.2 hx.2
        _ = ‖G x‖ₑ := one_mul _
    · exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hptop hGLp.eLpNorm_lt_top).ne
    · filter_upwards [hae] with x hx
      have h1 : Tendsto (fun k => ‖v (φ k) x • G x‖ₑ) atTop (𝓝 0) := by
        have h2 : Tendsto (fun k => v (φ k) x • G x) atTop (𝓝 ((0 : ℝ) • G x)) :=
          (by simpa using hx : Tendsto (fun k => v (φ k) x) atTop (𝓝 0)).smul_const (G x)
        rw [zero_smul] at h2
        simpa using h2.eNorm
      have h3 := ((ENNReal.continuous_rpow_const (y := q)).tendsto 0).comp h1
      rw [ENNReal.zero_rpow_of_pos hq0] at h3
      exact h3
  rw [lintegral_zero] at hlint
  have h4 := ((ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0).comp hlint
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h4
  refine h4.congr fun k => ?_
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (f := fun x => v (φ k) x • G x)
    ((hvmeas (φ k)).smul hGLp.aestronglyMeasurable)).symm

end MathlibExt.Analysis.SobolevSmallCutoffs

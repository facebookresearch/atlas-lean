/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AnalyticCyclePairings
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The largest ambient open set for the graph of an exponential

In $\mathbb{C}^2$ let $U = \{(z, w) : z \ne 0\}$ and let $X = \{(z, w) \in U : w = e^{1/z}\}$ be
the graph of $z \mapsto e^{1/z}$ over $U$. Then $X$ is a complex analytic subvariety of $U$, but
the same set $X$ is not an analytic subvariety of any open set $V \subseteq \mathbb{C}^2$ strictly
containing $U$. Being an analytic subvariety of an open set means being, near every point of that
open set and not just near points of the set, the common zero set of finitely many holomorphic
functions.

## Main statements

* `MathlibExt.SeveralComplexVariables.isAnalyticSet_expInvGraph_and_not_of_ssubset`: $X$ is an
  analytic subvariety of $U$, and of no open $V \supsetneq U$.

## Implementation notes

Points of $\mathbb{C}^2$ are those of
`MathlibExt.AlgebraicGeometry.KahlerClassGeometry.Coordinates 2`, with $z$ the coordinate of index
$0$ and $w$ the coordinate of index $1$. An open set $V$ is a complex manifold modelled on
$\mathbb{C}^2$ whose charts are the inclusion, and "analytic subvariety of $V$" is
`MathlibExt.AlgebraicGeometry.AnalyticCyclePairings.IsAnalyticSet 2 V`: for every point $x$ of $V$
there are an open neighbourhood $W$ of $x$ in $V$ and finitely many functions,
each infinitely complex differentiable on $W$ (equivalently, holomorphic on $W$, an open subset of
$\mathbb{C}^2$), whose common zero set in $W$ is the part of the set in $W$. The open set $U$ is
given by its points; since an open set is determined by its points, this is the page's $U$. In
both parts the set is $X$, as a set of points of the ambient open set: in $U$ the condition
$z \ne 0$ holds automatically, and in $V$ it is stated, since $1/0$ is $0$ by convention and
$e^{1/0}$ would be $1$.

The proof of the first part uses the single function $(z, w) \mapsto w - e^{1/z}$ on all of $U$.
For the second part, a point $(0, w_0)$ of $V$ outside $U$ is a limit of points of $X$. When
$w_0 \ne 0$ these are the points $(1/\zeta_k, w_0)$ with $\zeta_k = \log w_0 + 2\pi i (k + 1)$,
where $\log$ is the principal logarithm; when $w_0 = 0$ they are the points
$(-1/(k + 1), e^{-(k + 1)})$. Functions holomorphic near $(0, w_0)$ that vanish on $X$ near it are
continuous, so they vanish at $(0, w_0)$, which would put $(0, w_0)$ in $X$.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§6.5, Example 6.5.3, p. 183;
  Definition 6.5.1, p. 182)][lebl2026scv] (not read; unverified)
-/

@[expose] public section

open Set TopologicalSpace Filter Topology Real
open scoped Manifold ContDiff
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.AnalyticCyclePairings

namespace MathlibExt.SeveralComplexVariables

/-- **Largest ambient open set for the graph of an exponential.** In $\mathbb{C}^2$ let $U$ be the
open set of the points $(z, w)$ with $z \ne 0$, and let $X$ be the set of the points $(z, w)$ of
$U$ with $w = e^{1/z}$. Then $X$ is a complex analytic subvariety of $U$: every point of $U$ has an
open neighbourhood $W$ in $U$ with finitely many functions holomorphic on $W$ whose common zero set
in $W$ is $X \cap W$. But for every open set $V \subseteq \mathbb{C}^2$ with $U \subsetneq V$, the
same set $X$ is not an analytic subvariety of $V$: some point of $V$ has no open neighbourhood $W$
in $V$ with finitely many functions holomorphic on $W$ whose common zero set in $W$ is $X \cap W$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§6.5, Example 6.5.3, p. 183;
Definition 6.5.1, p. 182)][lebl2026scv] (not read; unverified). The proof is derived here. -/
theorem isAnalyticSet_expInvGraph_and_not_of_ssubset {U : Opens (Coordinates 2)}
    (hU : (U : Set (Coordinates 2)) = {p | p 0 ≠ 0}) :
    IsAnalyticSet 2 U
        {v | (v : Coordinates 2) 1 = Complex.exp (1 / (v : Coordinates 2) 0)} ∧
      ∀ V : Opens (Coordinates 2), (U : Set (Coordinates 2)) ⊂ V →
        ¬ IsAnalyticSet 2 V {v | (v : Coordinates 2) 0 ≠ 0 ∧
          (v : Coordinates 2) 1 = Complex.exp (1 / (v : Coordinates 2) 0)} := by
  have hchart : ∀ (W : Opens (Coordinates 2)) (x z : W),
      extChartAt 𝓘(ℂ, Coordinates 2) x z = (z : Coordinates 2) := by
    intro W x z
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
  have hsource : ∀ (W : Opens (Coordinates 2)) (x : W),
      (extChartAt 𝓘(ℂ, Coordinates 2) x).source = univ := by
    intro W x
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
  refine ⟨fun x => ?_, fun V hUV hV => ?_⟩
  · refine ⟨⊤, mem_univ _, by rw [hsource]; exact subset_univ _, 1,
      fun _ p => p 1 - Complex.exp (1 / p 0), fun _ => ?_, ?_⟩
    · have himg : (extChartAt 𝓘(ℂ, Coordinates 2) x) '' ((⊤ : Opens U) : Set U) ⊆
          {p : Coordinates 2 | p 0 ≠ 0} := by
        rintro _ ⟨z, -, rfl⟩
        rw [hchart]
        have hz : (z : Coordinates 2) ∈ (U : Set (Coordinates 2)) := z.2
        rwa [hU] at hz
      refine (ContDiffOn.sub (contDiff_piLp_apply 2).contDiffOn ?_).mono himg
      refine ContDiffOn.cexp (ContDiffOn.div contDiffOn_const
        (contDiff_piLp_apply 2).contDiffOn fun p hp => hp)
    · ext z
      simp only [mem_inter_iff, mem_ofPred_eq, Opens.coe_top, mem_univ, and_true]
      rw [hchart]
      simp [sub_eq_zero]
  · -- a point of `V` outside `U`
    obtain ⟨p, hpV, hpU⟩ := exists_of_ssubset hUV
    have hp0 : p 0 = 0 := by
      rw [hU] at hpU
      simpa using hpU
    -- a sequence of points of `X` tending to `p`
    have hpair : ∀ {a b : ℕ → ℂ}, Tendsto a atTop (𝓝 0) → Tendsto b atTop (𝓝 (p 1)) →
        Tendsto (fun k => (!₂[a k, b k] : Coordinates 2)) atTop (𝓝 p) := by
      intro a b ha hb
      have hc : Continuous fun ab : ℂ × ℂ => (!₂[ab.1, ab.2] : Coordinates 2) := by fun_prop
      have hp : (!₂[0, p 1] : Coordinates 2) = p := by
        ext i
        fin_cases i
        · exact hp0.symm
        · rfl
      rw [← hp]
      exact (hc.tendsto (0, p 1)).comp (ha.prodMk_nhds hb)
    obtain ⟨q, hqX, hq⟩ : ∃ q : ℕ → Coordinates 2,
        (∀ k, q k 0 ≠ 0 ∧ q k 1 = Complex.exp (1 / q k 0)) ∧ Tendsto q atTop (𝓝 p) := by
      rcases eq_or_ne (p 1) 0 with h0 | h0
      · refine ⟨fun k => !₂[-1 / ((k : ℂ) + 1), Complex.exp (-((k : ℂ) + 1))],
          fun k => ?_, hpair ?_ ?_⟩
        · have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          refine ⟨by simp [hk], ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          congr 1
          field_simp
        · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).neg
          rw [neg_zero] at h
          exact h.congr fun k => by rw [neg_div]
        · rw [h0]
          have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          have h2 := (Complex.continuous_ofReal.tendsto 0).comp h
          rw [Complex.ofReal_zero] at h2
          exact h2.congr fun k => by simp [Function.comp, Complex.ofReal_exp]
      · set ζ : ℕ → ℂ := fun k => Complex.log (p 1) + ((k : ℂ) + 1) * (2 * π * Complex.I)
          with hζ
        have hζim : ∀ k : ℕ, π * ((k : ℝ) + 1) ≤ (ζ k).im := by
          intro k
          have harg := Complex.neg_pi_lt_arg (p 1)
          have him : (ζ k).im = (p 1).arg + 2 * π * ((k : ℝ) + 1) := by
            simp [hζ, Complex.log_im]
            ring
          rw [him]
          nlinarith [Real.pi_pos]
        have hζne : ∀ k, ζ k ≠ 0 := by
          intro k h
          have := hζim k
          rw [h, Complex.zero_im] at this
          nlinarith [Real.pi_pos]
        refine ⟨fun k => !₂[1 / ζ k, p 1], fun k => ⟨by simp [hζne k], ?_⟩,
          hpair ?_ tendsto_const_nhds⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div_one_div]
          have h2πi : Complex.exp (((k : ℂ) + 1) * (2 * π * Complex.I)) = 1 := by
            exact_mod_cast Complex.exp_nat_mul_two_pi_mul_I (k + 1)
          simp only [hζ]
          rw [Complex.exp_add, Complex.exp_log h0, h2πi, mul_one]
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          have hb : Tendsto (fun k : ℕ => 1 / (π * ((k : ℝ) + 1))) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / π)
            rw [mul_zero] at this
            refine this.congr fun k => ?_
            field_simp
          refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hb
          rw [norm_div, norm_one]
          have h1 : π * ((k : ℝ) + 1) ≤ ‖ζ k‖ :=
            (hζim k).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
          exact one_div_le_one_div_of_le (by positivity) h1
    -- the local description of `X` near `p`
    obtain ⟨W, hxW, -, r, f, hf, hWeq⟩ := hV ⟨p, hpV⟩
    set O := (extChartAt 𝓘(ℂ, Coordinates 2) (⟨p, hpV⟩ : V)) '' (W : Set V) with hO
    have hOeq : O = Subtype.val '' (W : Set V) := by
      ext y
      simp only [hO, mem_image, hchart]
    have hOopen : IsOpen O := by
      rw [hOeq]
      exact V.isOpen.isOpenMap_subtype_val _ W.isOpen
    have hpO : p ∈ O := by
      rw [hOeq]
      exact ⟨⟨p, hpV⟩, hxW, rfl⟩
    -- each function of the description vanishes at `p`
    have hfp : ∀ i, f i p = 0 := by
      intro i
      have hcont : ContinuousAt (f i) p :=
        ((hf i).continuousOn).continuousAt (hOopen.mem_nhds hpO)
      have hev : ∀ᶠ k in atTop, f i (q k) = 0 := by
        filter_upwards [hq (hOopen.mem_nhds hpO)] with k hk
        rw [hOeq] at hk
        obtain ⟨z, hzW, hzq⟩ := hk
        have hzX : z ∈ {v : V | (v : Coordinates 2) 0 ≠ 0 ∧
            (v : Coordinates 2) 1 = Complex.exp (1 / (v : Coordinates 2) 0)} ∩ (W : Set V) := by
          refine ⟨?_, hzW⟩
          change (z : Coordinates 2) 0 ≠ 0 ∧ (z : Coordinates 2) 1 = _
          rw [hzq]
          exact hqX k
        rw [hWeq] at hzX
        have h := hzX.2 i
        rwa [hchart, hzq] at h
      exact tendsto_nhds_unique (hcont.tendsto.comp hq)
        (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))
    -- so `p` would lie in `X`
    have hmem : (⟨p, hpV⟩ : V) ∈ {v : V | (v : Coordinates 2) 0 ≠ 0 ∧
        (v : Coordinates 2) 1 = Complex.exp (1 / (v : Coordinates 2) 0)} ∩ (W : Set V) := by
      rw [hWeq]
      exact ⟨hxW, fun i => by rw [hchart]; exact hfp i⟩
    exact hmem.1.1 hp0

end MathlibExt.SeveralComplexVariables

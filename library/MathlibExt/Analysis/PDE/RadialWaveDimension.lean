/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A radial derivative raises the dimension of a radial wave by two

If a radial profile `u(r, t)` of class `C³` solves the radial wave equation in dimension `n ≥ 1`
with speed `c > 0`, `u_tt = c² (u_rr + (n - 1) / r · u_r)` for `r > 0` and `t` in an open interval
`I`, then `v(r, t) = u_r(r, t) / r` solves the radial wave equation in dimension `n + 2`,
`v_tt = c² (v_rr + (n + 1) / r · v_r)`, on the same region.

## Main results

* `MathlibExt.Analysis.PDE.RadialWaveDimension.radialWave_raise_dimension`: the statement.
* `MathlibExt.Analysis.PDE.RadialWaveDimension.radialWave_deriv_div`: the general identity it
  follows from, for every natural `n`, every real `c` and every open set of times, which also gives
  that `v` is of class `C²`.

## Implementation notes

Partial derivatives in `r` and `t` are the classical derivatives of the slices `s ↦ u s t` and
`τ ↦ u r τ`; on the open region they are values of the Fréchet derivative of `(r, t) ↦ u r t`
at `(1, 0)` and `(0, 1)`. Since mixed second derivatives of a `C²` function commute,
`v_tt = r⁻¹ ∂_r u_tt`; differentiating the equation in `r` and computing `v_r` and `v_rr` by the
quotient rule gives the claim. The proof uses neither `n ≥ 1` nor `c > 0`, nor that the open set of
times is an interval; `radialWave_deriv_div` states the identity without them.

The symmetry of mixed partial derivatives is used locally. Main's
`MetaMathlibExt.iterated_partialDeriv_commute` states it for functions of class `C²` on all of
`ℝⁿ`, while the profile here is only of class `C³` on the open region `r > 0`, `t ∈ I`, so the
local form comes from Mathlib's `ContDiffAt.isSymmSndFDerivAt`.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.RadialWaveDimension

open Set Filter Topology

/- The partial derivatives `∂_r G` and `∂_t G` of a function `G` of `(r, t)`, as values of its
Fréchet derivative. -/
private noncomputable def d₁ (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ G p (1, 0)

private noncomputable def d₂ (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ G p (0, 1)

/- Mixed partial derivatives of a `C²` function commute. -/
private theorem d₂_d₁ {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hG : ContDiffAt ℝ 2 G p) :
    d₂ (d₁ G) p = d₁ (d₂ G) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ w, HasFDerivAt (fun q => fderiv ℝ G q w) ((fderiv ℝ (fderiv ℝ G) p).flip w) p :=
    fun w => by simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  change fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p (0, 1) =
    fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (1, 0)
  rw [(h1 (1, 0)).fderiv, (h1 (0, 1)).fderiv]
  simp only [ContinuousLinearMap.flip_apply]
  exact (hG.isSymmSndFDerivAt (by simp)).eq _ _

-- The general identity behind `radialWave_raise_dimension`: it needs neither `n ≥ 1` nor `c > 0`,
-- the set of times need only be open, and it also gives that `v` is of class `C²`.
theorem radialWave_deriv_div {n : ℕ} {c : ℝ} {I : Set ℝ} (hI : IsOpen I) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Ioi 0 ×ˢ I))
    (hwave : ∀ r > 0, ∀ t ∈ I,
      deriv (fun τ => deriv (fun τ' => u r τ') τ) t =
        c ^ 2 * (deriv (fun s => deriv (fun s' => u s' t) s) r +
          ((n : ℝ) - 1) / r * deriv (fun s => u s t) r)) :
    let v : ℝ → ℝ → ℝ := fun r t => deriv (fun s => u s t) r / r
    ContDiffOn ℝ 2 (Function.uncurry v) (Ioi 0 ×ˢ I) ∧
      ∀ r > 0, ∀ t ∈ I,
        deriv (fun τ => deriv (fun τ' => v r τ') τ) t =
          c ^ 2 * (deriv (fun s => deriv (fun s' => v s' t) s) r +
            ((n : ℝ) + 1) / r * deriv (fun s => v s t) r) := by
  intro v
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ I) := isOpen_Ioi.prod hI
  -- the slices of a function of `(r, t)`, by the chain rule along `s ↦ (s, t)` and `τ ↦ (r, τ)`
  have slice₁ : ∀ {G : ℝ × ℝ → ℝ} {r t : ℝ}, DifferentiableAt ℝ G (r, t) →
      HasDerivAt (fun s => G (s, t)) (d₁ G (r, t)) r := fun {_ r t} hG =>
    hG.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have slice₂ : ∀ {G : ℝ × ℝ → ℝ} {r t : ℝ}, DifferentiableAt ℝ G (r, t) →
      HasDerivAt (fun τ => G (r, τ)) (d₂ G (r, t)) t := fun {_ r t} hG =>
    hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))
  set F := Function.uncurry u with hF
  -- regularity of the partial derivatives on the open region
  have hF1 : ContDiffOn ℝ 2 (d₁ F) (Ioi 0 ×ˢ I) :=
    (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hF2 : ContDiffOn ℝ 2 (d₂ F) (Ioi 0 ×ˢ I) :=
    (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hF11 : ContDiffOn ℝ 1 (d₁ (d₁ F)) (Ioi 0 ×ˢ I) :=
    (hF1.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hF21 : ContDiffOn ℝ 1 (d₂ (d₁ F)) (Ioi 0 ×ˢ I) :=
    (hF1.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hF22 : ContDiffOn ℝ 1 (d₂ (d₂ F)) (Ioi 0 ×ˢ I) :=
    (hF2.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have diff : ∀ {G : ℝ × ℝ → ℝ} {k : WithTop ℕ∞}, ContDiffOn ℝ k G (Ioi 0 ×ˢ I) → k ≠ 0 →
      ∀ p ∈ Ioi (0 : ℝ) ×ˢ I, DifferentiableAt ℝ G p :=
    fun hG hk p hp => (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt hk
  have near₁ : ∀ r > 0, ∀ t ∈ I, ∀ᶠ s in 𝓝 r, (s, t) ∈ Ioi (0 : ℝ) ×ˢ I := fun r hr t ht =>
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs => ⟨hs, ht⟩
  have near₂ : ∀ r > 0, ∀ t ∈ I, ∀ᶠ τ in 𝓝 t, (r, τ) ∈ Ioi (0 : ℝ) ×ˢ I := fun r hr t ht =>
    Filter.eventually_of_mem (hI.mem_nhds ht) fun τ hτ => ⟨hr, hτ⟩
  -- the classical partial derivatives of `u` are the Fréchet ones
  have e1 : ∀ r > 0, ∀ t ∈ I, deriv (fun s => u s t) r = d₁ F (r, t) := fun r hr t ht =>
    (slice₁ (diff hu (by norm_num) _ ⟨hr, ht⟩)).deriv
  have e11 : ∀ r > 0, ∀ t ∈ I,
      deriv (fun s => deriv (fun s' => u s' t) s) r = d₁ (d₁ F) (r, t) := fun r hr t ht => by
    rw [Filter.EventuallyEq.deriv_eq ((near₁ r hr t ht).mono fun s hs => e1 s hs.1 t hs.2)]
    exact (slice₁ (diff hF1 (by norm_num) _ ⟨hr, ht⟩)).deriv
  have e22 : ∀ r > 0, ∀ t ∈ I,
      deriv (fun τ => deriv (fun τ' => u r τ') τ) t = d₂ (d₂ F) (r, t) := fun r hr t ht => by
    have e2 : ∀ τ ∈ I, deriv (fun τ' => u r τ') τ = d₂ F (r, τ) := fun τ hτ =>
      (slice₂ (diff hu (by norm_num) _ ⟨hr, hτ⟩)).deriv
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun τ hτ => e2 τ hτ)]
    exact (slice₂ (diff hF2 (by norm_num) _ ⟨hr, ht⟩)).deriv
  -- the equation in terms of the Fréchet partial derivatives
  have hwave' : ∀ p ∈ Ioi (0 : ℝ) ×ˢ I,
      d₂ (d₂ F) p = c ^ 2 * (d₁ (d₁ F) p + ((n : ℝ) - 1) / p.1 * d₁ F p) := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    have := hwave r hr t ht
    rwa [e22 r hr t ht, e11 r hr t ht, e1 r hr t ht] at this
  -- `v` on the region
  have ev : ∀ r > 0, ∀ t ∈ I, v r t = d₁ F (r, t) / r := fun r hr t ht => by
    simp only [v, e1 r hr t ht]
  refine ⟨?_, fun r hr t ht => ?_⟩
  · refine (hF1.div contDiffOn_fst fun p hp => ne_of_gt hp.1).congr fun p hp => ?_
    rw [Pi.div_apply]
    exact ev p.1 hp.1 p.2 hp.2
  have hp : (r, t) ∈ Ioi (0 : ℝ) ×ˢ I := ⟨hr, ht⟩
  have hr0 : r ≠ 0 := ne_of_gt hr
  -- `v_r` and `v_rr`
  have hvr : ∀ s > 0, ∀ τ ∈ I, HasDerivAt (fun s' => v s' τ)
      ((d₁ (d₁ F) (s, τ) * s - d₁ F (s, τ) * 1) / s ^ 2) s := fun s hs τ hτ => by
    have h := (slice₁ (diff hF1 (by norm_num) _ ⟨hs, hτ⟩)).div (hasDerivAt_id s)
      (ne_of_gt hs)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [near₁ s hs τ hτ] with s' hs'
    exact ev s' hs'.1 τ hs'.2
  have e_vr : deriv (fun s => v s t) r = (d₁ (d₁ F) (r, t) * r - d₁ F (r, t) * 1) / r ^ 2 :=
    (hvr r hr t ht).deriv
  have e_vrr : deriv (fun s => deriv (fun s' => v s' t) s) r =
      ((d₁ (d₁ (d₁ F)) (r, t) * r + d₁ (d₁ F) (r, t) * 1 - d₁ (d₁ F) (r, t) * 1) * r ^ 2 -
        (d₁ (d₁ F) (r, t) * r - d₁ F (r, t) * 1) * (2 * r)) / (r ^ 2) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq ((near₁ r hr t ht).mono fun s hs =>
      (hvr s hs.1 t hs.2).deriv)]
    have hnum := ((slice₁ (diff hF11 (by norm_num) _ hp)).mul (hasDerivAt_id r)).sub
      ((slice₁ (diff hF1 (by norm_num) _ hp)).mul (hasDerivAt_const r (1 : ℝ)))
    have hden : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    refine Eq.trans ?_ (((hnum.div hden (pow_ne_zero 2 hr0)).deriv).trans ?_)
    · rfl
    · simp only [Pi.mul_apply, Pi.sub_apply, id, mul_zero, add_zero]
  -- `v_tt`
  have e_vtt : deriv (fun τ => deriv (fun τ' => v r τ') τ) t = d₂ (d₂ (d₁ F)) (r, t) / r := by
    have hvt : ∀ τ ∈ I, HasDerivAt (fun τ' => v r τ') (d₂ (d₁ F) (r, τ) / r) τ := fun τ hτ => by
      refine ((slice₂ (diff hF1 (by norm_num) _ ⟨hr, hτ⟩)).div_const
        r).congr_of_eventuallyEq ?_
      filter_upwards [near₂ r hr τ hτ] with τ' hτ'
      exact ev r hτ'.1 τ' hτ'.2
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun τ hτ => (hvt τ hτ).deriv)]
    exact ((slice₂ (diff hF21 (by norm_num) _ hp)).div_const r).deriv
  -- commuting the derivatives
  have hcomm : d₂ (d₂ (d₁ F)) (r, t) = d₁ (d₂ (d₂ F)) (r, t) := by
    have h1 : d₂ (d₁ F) =ᶠ[𝓝 (r, t)] d₁ (d₂ F) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact d₂_d₁ ((hu.contDiffAt (hU.mem_nhds hq)).of_le (by norm_num))
    have h2 : d₂ (d₂ (d₁ F)) (r, t) = d₂ (d₁ (d₂ F)) (r, t) := by
      simp only [d₂]
      rw [h1.fderiv_eq]
    rw [h2]
    exact d₂_d₁ (hF2.contDiffAt (hU.mem_nhds hp))
  -- differentiating the equation in `r`
  have e_diff : d₁ (d₂ (d₂ F)) (r, t) = c ^ 2 * (d₁ (d₁ (d₁ F)) (r, t) +
      (((n : ℝ) - 1) / r * d₁ (d₁ F) (r, t) + (-(((n : ℝ) - 1) * 1) / r ^ 2) * d₁ F (r, t))) := by
    have hlhs := slice₁ (diff hF22 (by norm_num) _ hp)
    have hrhs := (((slice₁ (diff hF11 (by norm_num) _ hp)).add
      (((hasDerivAt_const r ((n : ℝ) - 1)).div (hasDerivAt_id r) hr0).mul
        (slice₁ (diff hF1 (by norm_num) _ hp)))).const_mul (c ^ 2))
    refine hlhs.unique (hrhs.congr_of_eventuallyEq ?_) |>.trans ?_
    · filter_upwards [near₁ r hr t ht] with s hs
      exact hwave' (s, t) hs
    · simp only [Pi.div_apply, id, zero_mul, zero_sub]
      ring
  rw [e_vtt, hcomm, e_diff, e_vrr, e_vr]
  field_simp
  ring

/-- **A radial derivative raises the dimension of a radial wave by two.** Let $n \ge 1$ be an
integer, let $c > 0$, and let $I$ be an open interval of times. Suppose that a real profile
$u(r, t)$ of class $C^3$ for $r > 0$ and $t \in I$ solves the radial wave equation in dimension
$n$,

$$u_{tt} = c^2 \left(u_{rr} + \frac{n - 1}{r} u_r\right).$$

Then $v(r, t) = u_r(r, t) / r$ solves the radial wave equation in dimension $n + 2$ with the same
speed,

$$v_{tt} = c^2 \left(v_{rr} + \frac{n + 1}{r} v_r\right) \qquad (r > 0,\ t \in I).$$

Both equations concern the open region away from the center; nothing is asserted at $r = 0$. The
partial derivatives are the classical derivatives of the slices $s \mapsto u(s, t)$ and
$\tau \mapsto u(r, \tau)$, and the open interval $I$ is an open set containing every point between
two of its points. The hypotheses $n \ge 1$, $c > 0$ and that $I$ is an interval are part of the
statement; the proof uses none of them.

Source: [V. Ivrii, *Partial Differential Equations* (§2.3, Problem 14(a), (2.3.26), p. 53)
(not read; unverified)][ivrii2021pde]. -/
theorem radialWave_raise_dimension {n : ℕ} (_hn : 1 ≤ n) {c : ℝ} (_hc : 0 < c) {I : Set ℝ}
    (hIo : IsOpen I) (_hIc : I.OrdConnected) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Ioi 0 ×ˢ I))
    (hwave : ∀ r > 0, ∀ t ∈ I,
      deriv (fun τ => deriv (fun τ' => u r τ') τ) t =
        c ^ 2 * (deriv (fun s => deriv (fun s' => u s' t) s) r +
          ((n : ℝ) - 1) / r * deriv (fun s => u s t) r)) :
    let v : ℝ → ℝ → ℝ := fun r t => deriv (fun s => u s t) r / r
    ∀ r > 0, ∀ t ∈ I,
      deriv (fun τ => deriv (fun τ' => v r τ') τ) t =
        c ^ 2 * (deriv (fun s => deriv (fun s' => v s' t) s) r +
          ((n : ℝ) + 1) / r * deriv (fun s => v s t) r) :=
  (radialWave_deriv_div hIo hu hwave).2

end MathlibExt.Analysis.PDE.RadialWaveDimension

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.NondivergenceFormElliptic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import MathlibExt.Probability.Statistics.Longitudinal.GEE.Sandwich

/-!
# Sonic change of type for stationary sound

In the stationary acoustic model $((v \cdot \nabla)^2 - c^2 \Delta) u = 0$, with flow velocity $v$
and sound speed $c > 0$, the principal quadratic form at a point is
$Q(\xi) = c^2 |\xi|^2 - (v \cdot \xi)^2$. The equation is elliptic where the flow is subsonic,
$|v| < c$; where it is supersonic, $|v| > c$, the form has one negative direction and $n - 1$
positive ones, so, for $n \ge 2$, the equation is hyperbolic; and at a sonic point, $|v| = c$,
its only null direction is that of the flow.

## Main results

* `MathlibExt.Physics.SonicChangeOfType.sonic_change_of_type`: the three cases.

## Implementation notes

The type of the equation at a point depends only on its principal coefficient matrix there,
$c^2 I - v v^\top$. So the theorem takes the flow velocity $v \in \mathbb R^n$ at the point, and it
states ellipticity for the operator $(v \cdot \nabla)^2 - c^2 \Delta$ with that principal part
frozen: it is uniformly elliptic on $\mathbb R^n$ in the sense of
`MathlibExt.Analysis.PDE.NondivergenceFormElliptic.IsUniformlyElliptic`, with constant
$c^2 - |v|^2$. The other two cases are stated for the form $Q$ (`principalForm`): a unit vector
$e$ (the proof takes the flow direction) with $Q(e) < 0$, on whose $(n - 1)$-dimensional
orthogonal complement $Q$ is positive definite, the two being $Q$-orthogonal; and the null vectors
of $Q$, which form the line $\mathbb R v$. The proof writes $Q$ as the quadratic form of $c^2 I$
minus the rank-one operator $v v^\top$ (`ProbabilityTheory.GEE.inner_rankOne_apply`), which
multiplies the flow direction by $|v|^2$ and vanishes on its orthogonal complement. The three
statements hold in every dimension $n$; reading the second as hyperbolicity, and the change of
type, needs the page's $n \ge 2$.

The sound speed $c > 0$ is a parameter: no formula for it is used, so the Lean records no
dependency on the page of the speed of sound in an ideal gas
(`WantedExt.Physics.speedOfSound_idealGas`), nor on the page of the directional derivative
from the gradient (`Real.hasDerivAt_line_of_hasFDerivAt`), a theorem the statement does not use.

## References

* [V. Ivrii, *Partial Differential Equations* (University of Toronto APM346, snapshot of
  7 June 2021, §1.3.3, (1.3.20)–(1.3.23), pp. 13–14) (not read; unverified)][ivrii2021partial]
-/

@[expose] public section

noncomputable section

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NondivergenceFormElliptic (IsUniformlyElliptic)
open RealInnerProductSpace

namespace MathlibExt.Physics.SonicChangeOfType

variable {n : ℕ}

-- The principal quadratic form `Q(ξ) = c² |ξ|² - (v · ξ)²` at a point with flow velocity `v`; the
-- docstring of `sonic_change_of_type` states it.
@[nolint docBlame]
def principalForm (c : ℝ) (v ξ : E n) : ℝ := c ^ 2 * ‖ξ‖ ^ 2 - ⟪v, ξ⟫ ^ 2

-- The principal form is the quadratic form of `c² I - v vᵀ`.
private theorem principalForm_eq_inner (c : ℝ) (v ξ : E n) :
    principalForm c v ξ = ⟪c ^ 2 • ξ - InnerProductSpace.rankOne ℝ v v ξ, ξ⟫ := by
  rw [principalForm, inner_sub_left, ProbabilityTheory.GEE.inner_rankOne_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq]

-- Along the unit flow direction `e = v / |v|` and its orthogonal complement the principal form is
-- `Q(t e + w) = t² (c² - |v|²) + c² |w|²`.
private theorem principalForm_add (c : ℝ) {v : E n} (hv : v ≠ 0) (t : ℝ) {w : E n}
    (hw : ⟪‖v‖⁻¹ • v, w⟫ = 0) :
    principalForm c v (t • (‖v‖⁻¹ • v) + w) = t ^ 2 * (c ^ 2 - ‖v‖ ^ 2) + c ^ 2 * ‖w‖ ^ 2 := by
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  set e := ‖v‖⁻¹ • v with he
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm hv
  have hve : ⟪v, e⟫ = ‖v‖ := by
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hvw : ⟪v, w⟫ = 0 := by
    rw [he, real_inner_smul_left] at hw
    exact (mul_eq_zero.mp hw).resolve_left (inv_ne_zero hv0)
  -- The rank-one operator `v vᵀ` multiplies `e` by `|v|²` and kills `w`.
  have hAe : InnerProductSpace.rankOne ℝ v v e = ‖v‖ ^ 2 • e := by
    rw [InnerProductSpace.rankOne_apply, hve, he, smul_smul]
    congr 1
    field_simp
  have hAw : InnerProductSpace.rankOne ℝ v v w = 0 := by
    rw [InnerProductSpace.rankOne_apply, hvw, zero_smul]
  have hew : ⟪e, w⟫ = 0 := hw
  have hwe : ⟪w, e⟫ = 0 := by rw [real_inner_comm]; exact hew
  rw [principalForm_eq_inner, map_add, map_smul, hAe, hAw, add_zero]
  simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hew, hwe, real_inner_self_eq_norm_sq, he1]
  ring

/-- **Sonic change of type for stationary sound.** Consider the stationary acoustic model
$((v \cdot \nabla)^2 - c^2 \Delta) u = 0$ in $\mathbb R^n$ with sound speed $c > 0$, and a point
at which the flow velocity is $v \in \mathbb R^n$. Its principal quadratic form there is
$Q(\xi) = c^2 |\xi|^2 - (v \cdot \xi)^2$ (`principalForm`), the quadratic form of the principal
coefficient matrix $c^2 I - v v^\top$.

1. If $|v| < c$, the equation is elliptic: the operator with this principal part frozen,
   $(v \cdot \nabla)^2 u - c^2 \Delta u = -\sum_{i, j} (c^2 \delta_{ij} - v_i v_j)\,
   \partial_i \partial_j u$, is uniformly elliptic on $\mathbb R^n$ with constant $c^2 - |v|^2$.
2. If $|v| > c$, the principal form has one negative direction and $n - 1$ positive directions,
   so, for $n \ge 2$, the equation is hyperbolic: there is a unit vector $e$ with $Q(e) < 0$
   whose orthogonal complement has dimension $n - 1$, $Q$ is positive on its nonzero vectors,
   and $Q(t e + w) = t^2 Q(e) + Q(w)$ for every real $t$ and every $w$ orthogonal to $e$.
3. If $|v| = c$, there is one null direction, along the flow: $v \ne 0$, and $Q(\xi) = 0$
   exactly when $\xi$ is a multiple of $v$.

So, for $n \ge 2$, regions on opposite sides of a change of sign of $|v| - c$ have different
types, separated by a degeneracy of the principal part.

Source: [V. Ivrii, *Partial Differential Equations* (University of Toronto APM346, snapshot of
7 June 2021, §1.3.3, (1.3.20)–(1.3.23), pp. 13–14)
(not read; unverified)][ivrii2021partial]; the ellipticity constant $c^2 - |v|^2$ and the
splitting $Q(t e + w) = t^2 Q(e) + Q(w)$ are derived here. -/
theorem sonic_change_of_type (c : ℝ) (hc : 0 < c) (v : E n) :
    (‖v‖ < c → IsUniformlyElliptic n Set.univ
        (fun i j _ => (if i = j then c ^ 2 else 0) - v i * v j) (fun _ _ => 0) (fun _ => 0)
        (c ^ 2 - ‖v‖ ^ 2)
        (fun u x => ∑ i, ∑ j, v i * v j * partialDeriv i (partialDeriv j u) x -
          c ^ 2 * ∑ i, partialDeriv i (partialDeriv i u) x)) ∧
    (c < ‖v‖ → ∃ e : E n, ‖e‖ = 1 ∧ principalForm c v e < 0 ∧
        Module.finrank ℝ (ℝ ∙ e)ᗮ = n - 1 ∧
        (∀ w ∈ (ℝ ∙ e)ᗮ, w ≠ 0 → 0 < principalForm c v w) ∧
        ∀ (t : ℝ), ∀ w ∈ (ℝ ∙ e)ᗮ,
          principalForm c v (t • e + w) = t ^ 2 * principalForm c v e + principalForm c v w) ∧
    (‖v‖ = c → v ≠ 0 ∧ ∀ ξ, principalForm c v ξ = 0 ↔ ξ ∈ ℝ ∙ v) := by
  refine ⟨fun hsub => ?_, fun hsup => ?_, fun hson => ?_⟩
  · -- Subsonic: the frozen operator is uniformly elliptic.
    have hnorm : ‖v‖ ^ 2 = ∑ i, v i ^ 2 := EuclideanSpace.real_norm_sq_eq v
    refine ⟨⟨isOpen_univ, fun i j x _ => ?_, fun u _ x _ => ?_⟩, ?_, fun x _ ξ => ?_⟩
    · by_cases h : i = j
      · subst h; rfl
      · simp only [h, Ne.symm h, ↓reduceIte, mul_comm (v i)]
    · simp only [zero_mul, Finset.sum_const_zero, add_zero, sub_mul, Finset.sum_sub_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_sub, Finset.mul_sum]
    · nlinarith [norm_nonneg v]
    · have hrow : ∀ i, ∑ j, ((if i = j then c ^ 2 else 0) - v i * v j) * ξ i * ξ j =
          c ^ 2 * ξ i ^ 2 - v i * ξ i * ∑ j, v j * ξ j := by
        intro i
        have h1 : ∀ j, ((if i = j then c ^ 2 else 0) - v i * v j) * ξ i * ξ j =
            (if i = j then c ^ 2 * ξ i * ξ j else 0) - v i * ξ i * (v j * ξ j) := by
          intro j
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      have hsum : ∑ i, ∑ j, ((if i = j then c ^ 2 else 0) - v i * v j) * ξ i * ξ j =
          c ^ 2 * ∑ i, ξ i ^ 2 - (∑ i, v i * ξ i) ^ 2 := by
        rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, sq (∑ i, v i * ξ i)]
      have hcs : (∑ i, v i * ξ i) ^ 2 ≤ (∑ i, v i ^ 2) * ∑ i, ξ i ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      dsimp only
      rw [hsum, hnorm]
      nlinarith [hcs]
  · -- Supersonic: one negative direction, along the flow, and `n - 1` positive ones.
    have hv : v ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hsup
      exact absurd hsup (not_lt.mpr hc.le)
    set e := ‖v‖⁻¹ • v with he
    have he0 : e ≠ 0 := by
      rw [he]
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hv
    have hQ : ∀ (t : ℝ), ∀ w ∈ (ℝ ∙ e)ᗮ,
        principalForm c v (t • e + w) = t ^ 2 * (c ^ 2 - ‖v‖ ^ 2) + c ^ 2 * ‖w‖ ^ 2 :=
      fun t w hw => principalForm_add c hv t
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)
    have hQe : principalForm c v e = c ^ 2 - ‖v‖ ^ 2 := by
      have h := hQ 1 0 (Submodule.zero_mem _)
      rwa [one_smul, add_zero, norm_zero, one_pow, one_mul, zero_pow two_ne_zero, mul_zero,
        add_zero] at h
    have hQw : ∀ w ∈ (ℝ ∙ e)ᗮ, principalForm c v w = c ^ 2 * ‖w‖ ^ 2 := by
      intro w hw
      have h := hQ 0 w hw
      rwa [zero_smul, zero_add, zero_pow two_ne_zero, zero_mul, zero_add] at h
    refine ⟨e, norm_smul_inv_norm hv, ?_, ?_, fun w hw hw0 => ?_, fun t w hw => ?_⟩
    · rw [hQe]
      nlinarith
    · have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
      rw [finrank_span_singleton he0, finrank_euclideanSpace_fin] at h
      omega
    · rw [hQw w hw]
      have := norm_pos_iff.mpr hw0
      positivity
    · rw [hQ t w hw, hQe, hQw w hw]
  · -- Sonic: the null vectors are the multiples of `v`.
    have hv : v ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hson
      exact hc.ne hson
    refine ⟨hv, fun ξ => ?_⟩
    set e := ‖v‖⁻¹ • v with he
    have he1 : ‖e‖ = 1 := norm_smul_inv_norm hv
    -- Split `ξ` along the flow direction and its orthogonal complement.
    set w := ξ - ⟪e, ξ⟫ • e with hw
    have hew : ⟪e, w⟫ = 0 := by
      rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he1]
      ring
    have hξ : ξ = ⟪e, ξ⟫ • e + w := by rw [hw]; abel
    have hQ : principalForm c v ξ = c ^ 2 * ‖w‖ ^ 2 := by
      rw [hξ, principalForm_add c hv _ hew, hson]
      ring
    rw [hQ, Submodule.mem_span_singleton]
    constructor
    · intro h0
      have hw0 : w = 0 := by
        have : ‖w‖ ^ 2 = 0 := by
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h (pow_ne_zero 2 hc.ne')
          · exact h
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
      refine ⟨⟪e, ξ⟫ * ‖v‖⁻¹, ?_⟩
      calc (⟪e, ξ⟫ * ‖v‖⁻¹) • v = ⟪e, ξ⟫ • e + w := by rw [hw0, add_zero, he, smul_smul]
        _ = ξ := hξ.symm
    · rintro ⟨a, rfl⟩
      have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hw0 : w = 0 := by
        rw [hw, he, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          smul_smul, show ‖v‖⁻¹ * (a * ‖v‖ ^ 2) * ‖v‖⁻¹ = a by field_simp, sub_self]
      rw [hw0, norm_zero]
      ring

end MathlibExt.Physics.SonicChangeOfType

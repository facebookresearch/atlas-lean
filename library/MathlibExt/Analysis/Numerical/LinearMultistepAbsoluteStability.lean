/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistep
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.EReal.Basic
import MathlibExt.Analysis.ODE.TimeStepping.EulerStability
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Absolute stability of linear multistep methods

On the scalar test equation $y'=\lambda y$, the parameter is $w=h\lambda$ for a positive
real step $h$. The method must still determine its newest value: a drop in the degree of its
stability polynomial is instability, even if the remaining roots lie inside the unit disk.

## References

* [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§3.6, equation (78) and
  Definition 9; §4, Definition 10 and Exercise 6(a))][suli2022nsodes].
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

open Polynomial

variable {k : ℕ}

/-- **Stability polynomial.** For a $k$-step method with real characteristic polynomials
$ρ,σ$ and $w∈ℂ$, the stability polynomial is $π_w(z)=ρ(z)-wσ(z)$ over $ℂ$.

Source: [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§3.6, equation (78)
and Definition 9, p. 43; §4, Definition 10, p. 53)][suli2022nsodes]. Definition 10 treats the
complex parameter. -/
noncomputable def stabilityPolynomial (m : LinearMultistepData k) (w : ℂ) : Polynomial ℂ :=
  m.rho.map Complex.ofRealHom - C w * m.sigma.map Complex.ofRealHom

/-- **Absolute stability at a parameter.** For $w∈ℂ$, let $π_w=ρ-wσ$. A $k$-step method
is absolutely stable at $w$ if $\deg π_w=k$ and $|z|<1$ for every complex root $z$ of $π_w$.

Source: [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§3.6, equation (78)
and Definition 9, p. 43; §4, Definition 10, p. 53)][suli2022nsodes]. Definition 10 treats the
complex parameter. -/
def IsAbsolutelyStable (m : LinearMultistepData k) (w : ℂ) : Prop :=
  (m.stabilityPolynomial w).degree = k ∧ ∀ z : ℂ, (m.stabilityPolynomial w).IsRoot z → ‖z‖ < 1

/-- **Region of absolute stability.** The region is the set of all $w∈ℂ$ at which the
method is absolutely stable: $R_A=\{w∈ℂ : m.\mathrm{IsAbsolutelyStable}(w)\}$.

Source: [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§4, Definition 10,
p. 53)][suli2022nsodes]. -/
def absoluteStabilityRegion (m : LinearMultistepData k) : Set ℂ := {w | m.IsAbsolutelyStable w}

/-- **Membership in the stability region.** A complex parameter $w$ belongs to the stability
region of $m$ if and only if $m$ is absolutely stable at $w$.

Source: derived here. -/
@[simp] theorem mem_absoluteStabilityRegion {m : LinearMultistepData k} {w : ℂ} :
    w ∈ m.absoluteStabilityRegion ↔ m.IsAbsolutelyStable w := Iff.rfl

/-- **Interval of absolute stability.** For extended real endpoints $a,b$, this means
$a<b$ and every real $x$ with $a<x<b$, viewed in $ℂ$, belongs to the stability region of $m$.

Source: [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§3.6, equation (78)
and Definition 9, p. 43)][suli2022nsodes]. -/
def IsIntervalOfAbsoluteStability (m : LinearMultistepData k) (a b : EReal) : Prop :=
  a < b ∧ ∀ x : ℝ, a < (x : EReal) → (x : EReal) < b → (x : ℂ) ∈ m.absoluteStabilityRegion

/-- **Coefficients of the stability polynomial.** For each $w∈ℂ$ and $j∈ℕ$, the coefficient
of $z^j$ in $π_w$ is $ρ_j-wσ_j$, where $ρ_j,σ_j$ are the coefficients of $z^j$ in the
characteristic polynomials, viewed in $ℂ$.

Source: derived here. -/
theorem coeff_stabilityPolynomial (m : LinearMultistepData k) (w : ℂ) (j : ℕ) :
    (m.stabilityPolynomial w).coeff j = (m.rho.coeff j : ℂ) - w * (m.sigma.coeff j : ℂ) := by
  simp [stabilityPolynomial, coeff_C_mul, coeff_map]

private theorem reflected_root_iff {p : Polynomial ℂ} (hp : p.degree ≤ k) {z : ℂ} (hz : z ≠ 0) :
    (reflect k p).IsRoot z⁻¹ ↔ p.IsRoot z := by
  let _ := invertibleOfNonzero hz
  simpa only [IsRoot, invOf_eq_inv, eval₂_id] using
    (eval₂_reflect_eq_zero_iff (RingHom.id _) z k p (natDegree_le_of_degree_le hp))

-- Reflection sends roots of modulus at least one to the punctured closed unit disk. Its
-- value at zero detects a drop in degree, so no separate exceptional parameter is needed.
private theorem fullDegree_roots_iff {p : Polynomial ℂ} (hp : p.degree ≤ k) :
    (p.degree = k ∧ ∀ z : ℂ, p.IsRoot z → ‖z‖ < 1) ↔
      ∀ u : ℂ, ‖u‖ ≤ 1 → (reflect k p).eval u ≠ 0 := by
  have atZero : (reflect k p).eval 0 = p.coeff k := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
  constructor
  · rintro ⟨hdeg, hroots⟩ u hu hroot
    by_cases h : u = 0
    · subst u
      exact coeff_ne_zero_of_eq_degree hdeg (atZero ▸ hroot)
    · have hr := (reflected_root_iff hp (inv_ne_zero h)).mp (by simpa using hroot)
      have hn := hroots _ hr
      rw [norm_inv, inv_lt_one₀ (norm_pos_iff.mpr h)] at hn
      exact (not_lt_of_ge hu) hn
  · intro hall
    refine ⟨degree_eq_of_le_of_coeff_ne_zero hp ?_, ?_⟩
    · rw [← atZero]
      exact hall 0 (by simp)
    · intro z hz
      by_contra! hn
      have hpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hn
      apply hall z⁻¹ (by simpa [norm_inv, inv_le_one₀ hpos] using hn)
      exact (reflected_root_iff hp (norm_pos_iff.mp hpos)).mpr hz

section Coefficients

variable {hk : 0 < k} {α β : Fin (k + 1) → ℝ} {hα : α (Fin.last k) ≠ 0}
  {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}

local notation "M" => linearMultistepMethod k hk α β hα h₀

private theorem stabilityPolynomial_degree_le (w : ℂ) :
    ((M).stabilityPolynomial w).degree ≤ k := by
  apply (degree_le_iff_coeff_zero _ _).2
  intro j hj
  have hkj : k < j := by exact_mod_cast hj
  simp [coeff_stabilityPolynomial, coeff_rho, coeff_sigma, Nat.not_lt.mpr hkj]

/-- **Full degree criterion.** Let $k>0$, $α_k≠0$, and $α_0,β_0$ not both be zero. For the
method built from these real coefficients and every $w∈ℂ$, $\deg π_w=k$ if and only if $α_k-wβ_k≠0$.

Source: derived here. -/
theorem degree_stabilityPolynomial_eq_iff (w : ℂ) :
    ((M).stabilityPolynomial w).degree = k ↔
      (α (Fin.last k) : ℂ) - w * (β (Fin.last k) : ℂ) ≠ 0 := by
  have top : ((M).stabilityPolynomial w).coeff k =
      (α (Fin.last k) : ℂ) - w * (β (Fin.last k) : ℂ) := by
    simp [coeff_stabilityPolynomial, coeff_rho, coeff_sigma, Fin.last]
  rw [← top]
  exact ⟨coeff_ne_zero_of_eq_degree,
    degree_eq_of_le_of_coeff_ne_zero (stabilityPolynomial_degree_le w)⟩

/-- **Openness of the stability region.** Let $k>0$, $α_k≠0$, and $α_0,β_0$ not both be zero.
The absolute stability region of the method built from these real coefficients is open in $ℂ$.

Source: derived here. -/
theorem isOpen_absoluteStabilityRegion : IsOpen (M).absoluteStabilityRegion := by
  let F (t : ℂ × ℂ) := (reflect k ((M).stabilityPolynomial t.1)).eval t.2
  have hF : Continuous F := by
    simp only [F, stabilityPolynomial, reflect_sub, reflect_C_mul, eval_sub, eval_mul, eval_C]
    exact (Polynomial.continuous _).comp continuous_snd |>.sub
      (continuous_fst.mul ((Polynomial.continuous _).comp continuous_snd))
  have mem (w : ℂ) : w ∈ (M).absoluteStabilityRegion ↔
      ∀ u ∈ Metric.closedBall (0 : ℂ) 1, F (w, u) ≠ 0 := by
    simp only [mem_absoluteStabilityRegion, IsAbsolutelyStable,
      Metric.mem_closedBall, dist_zero_right, F]
    exact fullDegree_roots_iff (stabilityPolynomial_degree_le w)
  rw [isOpen_iff_forall_mem_open]
  intro w hw
  obtain ⟨U, V, hU, _, hwU, hV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := w)) (isCompact_closedBall (0 : ℂ) 1)
    (isOpen_ne_fun hF continuous_const) (by
      rintro ⟨a, u⟩ ⟨ha, hu⟩
      rw [show a = w from ha]
      exact (mem w).mp hw u hu)
  exact ⟨U, fun a ha ↦ (mem a).mpr fun u hu ↦ hUV ⟨ha, hV hu⟩, hU, hwU rfl⟩

/-- **Recurrence for the scalar test equation.** Let $k>0$, $α_k≠0$, and $α_0,β_0$ not both be zero.
For the method built from these real coefficients, any real $h$, complex $λ$, sequence
$y:ℕ→ℂ$ and $n∈ℕ$, the equation $∑_{j=0}^k α_j y_{n+j}=h∑_{j=0}^k β_j λ y_{n+j}$ holds
if and only if $∑_{j=0}^k [z^j]π_{hλ} \, y_{n+j}=0$, where $[z^j]$ denotes a coefficient.

Source: [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§3.6, recurrence
preceding (78), p. 43)][suli2022nsodes] derives the recurrence for $h>0$ and negative real $λ$,
noting the extension to $\operatorname{Re} λ<0$. The algebraic equivalence for every real $h$ and
complex $λ$ is derived here. -/
theorem testEquation_iff (h : ℝ) (lam : ℂ) (y : ℕ → ℂ) (n : ℕ) :
    (∑ j, (α j : ℂ) * y (n + j.val)) =
        h * ∑ j, (β j : ℂ) * (lam * y (n + j.val)) ↔
      (∑ j : Fin (k + 1), ((M).stabilityPolynomial (h * lam)).coeff j * y (n + j.val)) = 0 := by
  simp only [coeff_stabilityPolynomial, coeff_rho, coeff_sigma, dite_eq_left (Fin.isLt _)]
  rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  convert Iff.rfl using 2
  apply Finset.sum_congr rfl
  intro j _
  ring

end Coefficients

/-- **Newest value in the test recurrence.** Let $w∈ℂ$ and let $p_j$ denote the
coefficient of $z^j$ in the stability polynomial $π_w$ of a $k$-step method. If $\deg π_w=k$,
then for every $y:ℕ→ℂ$ and $n∈ℕ$, $∑_{j=0}^k p_j y_{n+j}=0$ if and only if
$y_{n+k}=-(∑_{j<k} p_j y_{n+j})/p_k$.

Source: derived here. -/
theorem testEquation_update_iff (m : LinearMultistepData k) (w : ℂ) (y : ℕ → ℂ) (n : ℕ)
    (hdeg : (m.stabilityPolynomial w).degree = k) :
    (∑ j : Fin (k + 1), (m.stabilityPolynomial w).coeff j * y (n + j.val)) = 0 ↔
      y (n + k) = -(∑ j : Fin k, (m.stabilityPolynomial w).coeff j * y (n + j.val)) /
        (m.stabilityPolynomial w).coeff k := by
  rw [Fin.sum_univ_castSucc, eq_div_iff (coeff_ne_zero_of_eq_degree hdeg)]
  simp only [Fin.val_last, Fin.val_castSucc]
  rw [mul_comm (y (n + k)), eq_neg_iff_add_eq_zero, add_comm]

/-- **Stability polynomial of explicit Euler.** If a one-step method has $ρ(z)=z-1$ and
$σ(z)=1$, then for every $w∈ℂ$ its stability polynomial is $π_w(z)=z-(1+w)$.

Source: [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§4, Definition 10,
p. 53, and Exercise 6(a), p. 54)][suli2022nsodes]. -/
theorem stabilityPolynomial_of_explicitEuler {m : LinearMultistepData 1}
    (hρ : m.rho = X - 1) (hσ : m.sigma = 1) (w : ℂ) :
    m.stabilityPolynomial w = X - C (1 + w) := by
  simp [stabilityPolynomial, hρ, hσ, sub_sub]

/-- **Stability disk of explicit Euler.** If a one-step method has $ρ(z)=z-1$ and $σ(z)=1$,
then its stability region is the open disk $\{w∈ℂ : |1+w|<1\}$.

Source: [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§4, Definition 10,
p. 53, and Exercise 6(a), p. 54)][suli2022nsodes]. -/
theorem absoluteStabilityRegion_of_explicitEuler {m : LinearMultistepData 1}
    (hρ : m.rho = X - 1) (hσ : m.sigma = 1) :
    m.absoluteStabilityRegion = {w : ℂ | ‖1 + w‖ < 1} := by
  ext w
  simp only [mem_absoluteStabilityRegion, IsAbsolutelyStable,
    stabilityPolynomial_of_explicitEuler hρ hσ, degree_X_sub_C, Nat.cast_one, true_and, IsRoot,
    eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_ofPred_eq, forall_eq]

open Filter Topology in
/-- **Decay criterion for explicit Euler.** For a one-step method with $ρ(z)=z-1$ and
$σ(z)=1$, any real $h>0$ and $λ∈ℂ$, the parameter $hλ$ belongs to its stability region if and
only if $(1+hλ)^n y₀→0$ as $n→∞$ for every $y₀∈ℂ$.

Source: [Endre Süli, *Numerical Solution of Ordinary Differential Equations* (§4, Definition 10,
p. 53, and Exercise 6(a), p. 54; §2.5, pp. 19–20)][suli2022nsodes]. Section 4 treats the region;
§2.5 treats decay of the Euler iterates for real negative $λ$. The equivalence for complex $λ$ is
derived here. -/
theorem explicitEuler_mem_iff_decay {m : LinearMultistepData 1}
    (hρ : m.rho = X - 1) (hσ : m.sigma = 1) {h : ℝ} (hh : 0 < h) (lam : ℂ) :
    (h : ℂ) * lam ∈ m.absoluteStabilityRegion ↔
      ∀ y₀ : ℂ, Tendsto (fun n : ℕ ↦ (1 + (h : ℂ) * lam) ^ n * y₀) atTop (𝓝 0) := by
  rw [absoluteStabilityRegion_of_explicitEuler hρ hσ]
  exact (ODE.TimeStepping.scalarEuler_complex_tendsto_zero_iff hh).symm

end MathlibExt.Analysis.Numerical.LinearMultistepData

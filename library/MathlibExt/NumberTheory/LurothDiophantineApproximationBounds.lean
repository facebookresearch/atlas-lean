/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MetricDiophantineApproximation
import MathlibExt.NumberTheory.LurothDiophantineApproximationDimHLurothWellApproximableSetBounds

/-!
# Dimension bounds from Lüroth denominator sets

For an approximation function with values in $(0,1]$, its lower and upper orders restricted to
Lüroth denominator sets give two-sided bounds on the dimension of its well approximable set.

## References

* [Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric Properties and
  Conjectures* (Theorem 8)][Lee2026Luroth]
-/

namespace MetaMathlibExt

open Filter MeasureTheory
open scoped ENNReal
open exists_not_antitone_dimH_lurothWellApproximableSet_eq_zero (digit_ge_two index_le_denominator)

private def denominators (k : ℕ) : Set ℕ :=
  {q | ∃ d : ℕ → ℕ, (∀ n, 2 ≤ d n) ∧ lurothDenominator d k = q}

-- Absorb the last two digits into one; the preceding product does not change.
private theorem denominators_antitone : Antitone denominators := by
  apply antitone_nat_of_succ_le
  rintro k q ⟨d, hd, rfl⟩
  let m := d (k + 1) * (d k * (d k - 1))
  let e (j : ℕ) := if j = k then m else d j
  have hk := hd k
  have hm : 2 ≤ m := (hd (k + 1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega)))
  have he (j : ℕ) : 2 ≤ e j := by
    by_cases hj : j = k <;> simp [e, hj, hm, hd]
  refine ⟨e, he, ?_⟩
  have hp : ∏ j ∈ Finset.range k, e j * (e j - 1) =
      ∏ j ∈ Finset.range k, d j * (d j - 1) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [e, (Finset.mem_range.mp hj).ne]
  simp only [lurothDenominator, hp, Finset.prod_range_succ, e, ite_eq_left rfl, m]
  ac_rfl

private theorem tendsto_denominator_within {x : ℝ} (hx : x ∈ Set.Ioc 0 1) (k : ℕ) :
    Tendsto (lurothDenominator (lurothDigitSeq x)) atTop (atTop ⊓ 𝓟 (denominators k)) := by
  refine tendsto_inf.mpr ⟨tendsto_atTop_mono (index_le_denominator hx) tendsto_id, ?_⟩
  apply tendsto_principal.mpr
  filter_upwards [eventually_ge_atTop k] with n hn
  exact denominators_antitone hn ⟨_, digit_ge_two hx, rfl⟩

private theorem wellApproximableSet_congr_within {ψ χ : ℕ → ℝ} {k : ℕ}
    (h : ψ =ᶠ[atTop ⊓ 𝓟 (denominators k)] χ) :
    lurothWellApproximableSet ψ = lurothWellApproximableSet χ := by
  ext x
  simp only [mem_lurothWellApproximableSet_iff]
  apply and_congr_right
  intro hx
  apply frequently_congr
  filter_upwards [(tendsto_denominator_within hx k).eventually h] with n hn
  rw [show ψ (lurothDenominator (lurothDigitSeq x) n) = _ from hn]

private noncomputable def orderRatio (ψ : ℕ → ℝ) (q : ℕ) : ℝ :=
  -Real.log (ψ q) / Real.log q

-- Extend the order ratio from the chosen denominator set, rather than the function itself:
-- copying a value of ψ to a different denominator would change the logarithmic scale.
private theorem bounds_at_level (ψ : ℕ → ℝ) (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1) (k : ℕ) :
    let F := atTop ⊓ 𝓟 (denominators k)
    let f := fun q => ENNReal.ofReal (orderRatio ψ q)
    (1 + limsup f F)⁻¹ ≤ dimH (lurothWellApproximableSet ψ) ∧
      dimH (lurothWellApproximableSet ψ) ≤ (1 + liminf f F)⁻¹ := by
  classical
  intro F f
  let r := (denominators k).piecewise id (lurothDenominator (lurothDigitSeq 1))
  have hr : Tendsto r atTop F := tendsto_id.piecewise (tendsto_inf_left
    (tendsto_denominator_within (x := 1) ⟨one_pos, le_rfl⟩ k))
  let χ (q : ℕ) := Real.exp (-(orderRatio ψ (r q) * Real.log q))
  have hχ1 (q : ℕ) : χ q ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hnonneg : 0 ≤ orderRatio ψ (r q) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hψ0 _).le (hψ1 _))) (Real.log_natCast_nonneg _)
    exact neg_nonpos.mpr (mul_nonneg hnonneg (Real.log_natCast_nonneg q))
  have hlog : ∀ᶠ q : ℕ in atTop, Real.log q ≠ 0 :=
    (eventually_gt_atTop 1).mono fun q hq => (Real.log_pos (by exact_mod_cast hq)).ne'
  have heq : χ =ᶠ[F] ψ := by
    apply eventually_inf_principal.mpr
    filter_upwards [hlog] with q hq hmem
    simp [χ, r, hmem, orderRatio, div_mul_cancel₀ _ hq, Real.exp_log (hψ0 q)]
  have hratio : (fun q : ℕ => ENNReal.ofReal (-Real.log (χ q) / Real.log q)) =ᶠ[atTop] f ∘ r := by
    filter_upwards [hlog] with q hq
    simp [orderRatio, χ, f, hq]
  obtain ⟨hl, hu⟩ := dimH_lurothWellApproximableSet_bounds χ (fun _ => Real.exp_pos _) hχ1
  rw [wellApproximableSet_congr_within heq] at hl hu
  rw [upperOrderAtInfinity, limsup_congr hratio] at hl
  rw [lowerOrderAtInfinity, liminf_congr hratio] at hu
  have hsup := hr.limsup_comp_le_limsup (u := f)
  have hinf := hr.liminf_le_liminf_comp (u := f)
  exact ⟨(ENNReal.inv_le_inv.mpr (add_le_add_right hsup 1)).trans hl,
    hu.trans (ENNReal.inv_le_inv.mpr (add_le_add_right hinf 1))⟩

/-- **Dimension bounds for Lüroth well approximable sets via denominators.** Let $\psi$ be a
function from the natural numbers to $(0, 1]$. Let $L(\psi)$ be the set of $x \in (0, 1]$ such
that $|x - P_n(x)/Q_n(x)| < \psi(Q_n(x))/Q_n(x)$ for infinitely many $n$, where $P_n(x)/Q_n(x)$
is the $n$-th Lüroth convergent of $x$ and $Q_n(x)$ its Lüroth denominator. For $k \ge 0$ let
$S_k$ be the set of numbers $d_k \prod_{j < k} d_j (d_j - 1)$, where $d_0, \ldots, d_k$ are
integers at least $2$ (the $k$-th Lüroth denominators, indexed from $0$). For $q \ge 2$ put
$r(q) = -\log \psi(q) / \log q$, and let
$\lambda_\psi = \liminf_{k \to \infty} \liminf_{q \in S_k, q \to \infty} r(q)$,
$\bar\lambda_\psi = \liminf_{k \to \infty} \limsup_{q \in S_k, q \to \infty} r(q)$,
$\tau_\psi = \liminf_{q \to \infty} r(q)$ and $\bar\tau_\psi = \limsup_{q \to \infty} r(q)$,
all taken in $[0, \infty]$. Then $\tau_\psi \le \lambda_\psi$, $\bar\lambda_\psi \le \bar\tau_\psi$
and $1/(1 + \bar\lambda_\psi) \le \dim_H L(\psi) \le 1/(1 + \lambda_\psi)$, where $1/\infty = 0$.

Since $S_k$ is indexed from $0$, it is the paper's $S_{k+1}$; this does not change the outer
limit inferior.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 8. -/
public theorem dimH_lurothWellApproximableSet_bounds_denominators (ψ : ℕ → ℝ)
    (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1) :
    let S : ℕ → Set ℕ := fun k =>
      {q | ∃ d : ℕ → ℕ, (∀ n, 2 ≤ d n) ∧ lurothDenominator d k = q}
    let f : ℕ → ℝ≥0∞ := fun q => ENNReal.ofReal (-Real.log (ψ q) / Real.log q)
    let lowerLam : ℝ≥0∞ := liminf (fun k => liminf f (atTop ⊓ Filter.principal (S k))) atTop
    let upperLam : ℝ≥0∞ := liminf (fun k => limsup f (atTop ⊓ Filter.principal (S k))) atTop
    lowerOrderAtInfinity ψ ≤ lowerLam ∧ upperLam ≤ upperOrderAtInfinity ψ ∧
      (1 + upperLam)⁻¹ ≤ dimH (lurothWellApproximableSet ψ) ∧
      dimH (lurothWellApproximableSet ψ) ≤ (1 + lowerLam)⁻¹ := by
  intro S f lowerLam upperLam
  let F (k : ℕ) := (atTop : Filter ℕ) ⊓ 𝓟 (S k)
  let g (t : ℝ≥0∞) := (1 + t)⁻¹
  have hg : Antitone g := fun _ _ h => ENNReal.inv_le_inv.mpr (add_le_add_right h 1)
  have hmap (a : ℕ → ℝ≥0∞) : g (liminf a atTop) = limsup (g ∘ a) atTop :=
    hg.map_liminf_of_continuousAt a (by dsimp [g]; fun_prop)
  have hlevel (k : ℕ) : g (limsup f (F k)) ≤ dimH (lurothWellApproximableSet ψ) ∧
      dimH (lurothWellApproximableSet ψ) ≤ g (liminf f (F k)) := bounds_at_level ψ hψ0 hψ1 k
  refine ⟨le_liminf_of_le (by isBoundedDefault) (.of_forall fun k => ?_),
    liminf_le_of_frequently_le' (.of_forall fun k => ?_), ?_, ?_⟩
  · exact liminf_le_liminf_of_le (u := f) (inf_le_left : F k ≤ atTop)
  · exact limsup_le_limsup_of_le (u := f) (inf_le_left : F k ≤ atTop)
  · change g (liminf (fun k => limsup f (F k)) atTop) ≤ _
    rw [hmap]
    exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun k => (hlevel k).1)
  · change _ ≤ g (liminf (fun k => liminf f (F k)) atTop)
    rw [hmap]
    exact le_limsup_of_frequently_le' (.of_forall fun k => (hlevel k).2)

end MetaMathlibExt

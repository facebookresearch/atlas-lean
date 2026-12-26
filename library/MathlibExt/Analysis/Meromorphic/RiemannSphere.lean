/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.FactorizedRational

/-!
# Meromorphic functions on the Riemann sphere are rational

A function `f : ℂ → ℂ` is meromorphic on the Riemann sphere `ℂ ∪ {∞}` when it is meromorphic on
`ℂ` (`MeromorphicOn f univ`) and meromorphic at `∞`, which means that `w ↦ f w⁻¹` is meromorphic at
`0`. Its order at `∞` is the order of `w ↦ f w⁻¹` at `0`.

## Main results

* `Polynomial.meromorphicOrderAt_eval`, `Polynomial.meromorphicOrderAt_eval_div`: the order of a
  nonzero polynomial at a point is its root multiplicity there, and the order of `p / q` is the
  difference of the root multiplicities (over any nontrivially normed field).
* `Polynomial.meromorphicOrderAt_eval_comp_inv`, `Polynomial.meromorphicOrderAt_eval_div_comp_inv`:
  at `∞`, a nonzero polynomial `p` has order `-p.natDegree`, and `p / q` has order
  `q.natDegree - p.natDegree`.
* `MeromorphicOn.exists_polynomial_eventuallyEq_div`: a function meromorphic on `ℂ` and at `∞`
  agrees, on a punctured neighbourhood of every point of `ℂ` and of `∞`, with `p / q` for
  polynomials `p` and `q ≠ 0`; if `f` is not locally zero at some point of `ℂ`, then `p ≠ 0`
  (`MeromorphicOn.exists_polynomial_eventuallyEq_div_of_ne_top`). Together with the converse
  (`Polynomial.meromorphicOn_univ_eval_div`, `Polynomial.meromorphicAt_eval_div_comp_inv`) this
  characterizes the meromorphic functions on the Riemann sphere as the rational functions
  (`meromorphicOn_univ_and_meromorphicAt_comp_inv_iff`).
  The same agreement on punctured neighbourhoods of the points of `ℂ` is restated as agreement on a
  codiscrete subset of `ℂ`, that is, outside a closed discrete subset
  (`MeromorphicOn.exists_polynomial_eventuallyEq_codiscrete_div`).
* `MeromorphicOn.finsum_meromorphicOrderAt_add_meromorphicOrderAt_comp_inv_eq_zero`: a function
  meromorphic on `ℂ` and at `∞` that is not locally zero at some point of `ℂ` has finitely many
  zeros and poles in `ℂ`, and its orders at the points of `ℂ` and at `∞` add up to `0`.
* `Polynomial.sum_rootMultiplicity_eq_natDegree`: the root multiplicities of a polynomial that
  splits, summed over a finite set containing its roots, add up to its degree.

The rationality is proved in the plane. When `f` is not locally zero at some point of `ℂ`, the
divisor of `f` on `ℂ` has finite support, since `f` has no zeros or poles near `∞`, so
`MeromorphicOn.extract_zeros_poles` writes `f` as a factorized rational function times an entire
function `g` without zeros. The function `g` is meromorphic at `∞`, so either `g` has a limit at
`∞` or `1 / g` tends to `0` there; by Liouville's theorem, `g` is constant in the first case and
the second case cannot occur.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter II, Section 2, Theorem 2.1 and Corollary 2.2.
* The orders of polynomials and rational functions at the points of `ℂ` and at `∞`, and the
  bookkeeping of the sum of the orders, are adapted from a Lean formalization by Tsutomu Okano
  (toskua).
-/

@[expose] public section

open Set Filter Polynomial
open scoped Topology

/-! ### Orders of polynomials and rational functions -/

namespace Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem analyticAt_eval (p : 𝕜[X]) (z : 𝕜) : AnalyticAt 𝕜 (fun w ↦ p.eval w) z :=
  AnalyticOnNhd.eval_polynomial p z (mem_univ z)

/-- The order at `z` of a nonzero polynomial function is its root multiplicity at `z`. -/
theorem meromorphicOrderAt_eval {p : 𝕜[X]} (hp : p ≠ 0) (z : 𝕜) :
    meromorphicOrderAt (fun w ↦ p.eval w) z = (p.rootMultiplicity z : ℤ) := by
  obtain ⟨s, hs, hdvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  rw [meromorphicOrderAt_eq_int_iff (p.analyticAt_eval z).meromorphicAt]
  refine ⟨fun w ↦ s.eval w, s.analyticAt_eval z, fun h ↦ hdvd (dvd_iff_isRoot.mpr h), ?_⟩
  refine Eventually.of_forall fun w ↦ ?_
  conv_lhs => rw [hs]
  simp [zpow_natCast]

/-- The order at `z` of a quotient `p / q` of nonzero polynomials is the root multiplicity of `p`
at `z` minus that of `q`. -/
theorem meromorphicOrderAt_eval_div {p q : 𝕜[X]} (hp : p ≠ 0) (hq : q ≠ 0) (z : 𝕜) :
    meromorphicOrderAt (fun w ↦ p.eval w / q.eval w) z =
      ((p.rootMultiplicity z : ℤ) - q.rootMultiplicity z : ℤ) := by
  change meromorphicOrderAt ((fun w ↦ p.eval w) / fun w ↦ q.eval w) z = _
  rw [meromorphicOrderAt_div (p.analyticAt_eval z).meromorphicAt
    (q.analyticAt_eval z).meromorphicAt, meromorphicOrderAt_eval hp, meromorphicOrderAt_eval hq]
  rfl

/-- For `w ≠ 0`, `p (w⁻¹) = w ^ (-p.natDegree) * (reverse p) (w)`. -/
theorem eval_inv_eq_zpow_mul_eval_reverse (p : 𝕜[X]) {w : 𝕜} (hw : w ≠ 0) :
    p.eval w⁻¹ = w ^ (-(p.natDegree : ℤ)) * p.reverse.eval w := by
  let _ : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have h := eval₂_reverse_mul_pow (RingHom.id 𝕜) w⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h
  rw [← eval₂_id, ← h, eval₂_id, zpow_neg, zpow_natCast, inv_pow, mul_comm]

/-- For every polynomial `p`, the function `w ↦ p (w⁻¹)` is meromorphic at `0`. -/
theorem meromorphicAt_eval_comp_inv (p : 𝕜[X]) : MeromorphicAt (fun w ↦ p.eval w⁻¹) 0 := by
  refine ((MeromorphicAt.id 0).zpow (-(p.natDegree : ℤ))).mul
    (p.reverse.analyticAt_eval 0).meromorphicAt |>.congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (p.eval_inv_eq_zpow_mul_eval_reverse hw).symm

/-- The order at `0` of `w ↦ p (w⁻¹)`, that is, the order at `∞` of a nonzero polynomial `p`, is
`-p.natDegree`. -/
theorem meromorphicOrderAt_eval_comp_inv {p : 𝕜[X]} (hp : p ≠ 0) :
    meromorphicOrderAt (fun w ↦ p.eval w⁻¹) 0 = (-(p.natDegree : ℤ) : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff p.meromorphicAt_eval_comp_inv]
  refine ⟨fun w ↦ p.reverse.eval w, p.reverse.analyticAt_eval 0, ?_, ?_⟩
  · change p.reverse.eval 0 ≠ 0
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hp
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [sub_zero, smul_eq_mul]
    exact p.eval_inv_eq_zpow_mul_eval_reverse hw

/-- The order at `0` of `w ↦ p (w⁻¹) / q (w⁻¹)`, that is, the order at `∞` of a quotient `p / q` of
nonzero polynomials, is `q.natDegree - p.natDegree`. -/
theorem meromorphicOrderAt_eval_div_comp_inv {p q : 𝕜[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    meromorphicOrderAt (fun w ↦ p.eval w⁻¹ / q.eval w⁻¹) 0 =
      ((q.natDegree : ℤ) - p.natDegree : ℤ) := by
  change meromorphicOrderAt ((fun w ↦ p.eval w⁻¹) / fun w ↦ q.eval w⁻¹) 0 = _
  rw [meromorphicOrderAt_div p.meromorphicAt_eval_comp_inv q.meromorphicAt_eval_comp_inv,
    meromorphicOrderAt_eval_comp_inv hp, meromorphicOrderAt_eval_comp_inv hq]
  rw [show ((q.natDegree : ℤ) - p.natDegree : ℤ) = -(p.natDegree : ℤ) - -(q.natDegree : ℤ) by ring]
  rfl

/-! ### Rational functions are meromorphic on the Riemann sphere -/

/-- A quotient `p / q` of polynomials is meromorphic on all of `𝕜`. -/
theorem meromorphicOn_univ_eval_div (p q : 𝕜[X]) :
    MeromorphicOn (fun w ↦ p.eval w / q.eval w) univ := fun z _ ↦
  (p.analyticAt_eval z).meromorphicAt.div (q.analyticAt_eval z).meromorphicAt

/-- A quotient `p / q` of polynomials is meromorphic at `∞`: `w ↦ p (w⁻¹) / q (w⁻¹)` is meromorphic
at `0`. -/
theorem meromorphicAt_eval_div_comp_inv (p q : 𝕜[X]) :
    MeromorphicAt (fun w ↦ p.eval w⁻¹ / q.eval w⁻¹) 0 :=
  p.meromorphicAt_eval_comp_inv.div q.meromorphicAt_eval_comp_inv

/-- The root multiplicities of a polynomial `p` that splits, summed over a finite set
containing its roots, add up to its degree. -/
theorem sum_rootMultiplicity_eq_natDegree {K : Type*} [Field K] [DecidableEq K] {p : K[X]}
    (hsplit : p.Splits) {S : Finset K} (hS : p.roots.toFinset ⊆ S) :
    ∑ z ∈ S, (p.rootMultiplicity z : ℤ) = p.natDegree := by
  have h : ∑ z ∈ S, p.rootMultiplicity z = p.natDegree := by
    simp_rw [← count_roots]
    rw [Multiset.sum_count_eq_card fun a ha ↦ hS (Multiset.mem_toFinset.mpr ha),
      hsplit.natDegree_eq_card_roots]
  exact_mod_cast h

end Polynomial

/-! ### Meromorphic functions on the Riemann sphere -/

namespace MeromorphicOn

variable {f : ℂ → ℂ}

/-- A property holding near `∞` holds on a punctured neighbourhood of some point of `ℂ`. -/
private theorem exists_eventually_nhdsNE_of_eventually_cobounded {P : ℂ → Prop}
    (h : ∀ᶠ z in Bornology.cobounded ℂ, P z) : ∃ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, P z := by
  rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at h
  obtain ⟨R, hR⟩ := h
  refine ⟨((max R 0 + 1 : ℝ) : ℂ), eventually_nhdsWithin_of_eventually_nhds ?_⟩
  have hopen : IsOpen {z : ℂ | max R 0 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds (by
    simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith)] with z hz
  exact hR ‖z‖ ((le_max_left R 0).trans hz.le) z rfl

/-- Two functions analytic at `z` that agree on a punctured neighbourhood of `z` agree at `z`. -/
private theorem apply_eq_of_eventuallyEq_nhdsNE {F G : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z)
    (hG : AnalyticAt ℂ G z) (h : F =ᶠ[𝓝[≠] z] G) : F z = G z :=
  tendsto_nhds_unique ((hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- If `f` is meromorphic at `∞` and not locally zero there, then near `∞` it is analytic and does
not vanish. -/
private theorem eventually_cobounded_analyticAt_ne_zero (hinf : MeromorphicAt (fun w ↦ f w⁻¹) 0)
    (hne : meromorphicOrderAt (fun w ↦ f w⁻¹) 0 ≠ ⊤) :
    ∀ᶠ z in Bornology.cobounded ℂ, AnalyticAt ℂ f z ∧ f z ≠ 0 := by
  have h₁ := hinf.eventually_analyticAt
  have h₂ := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hinf).mp hne
  filter_upwards [tendsto_inv₀_cobounded'.eventually (h₁.and h₂),
    Bornology.eventually_ne_cobounded 0] with z hz hz0
  refine ⟨?_, by simpa using hz.2⟩
  have h := hz.1.comp (analyticAt_inv (𝕜 := ℂ) hz0)
  simpa [Function.comp_def] using h

/-- If `f` is meromorphic on `ℂ` and at `∞`, and not locally zero at some point of `ℂ`, then it is
not locally zero at `∞`. -/
private theorem meromorphicOrderAt_comp_inv_ne_top (hf : MeromorphicOn f univ)
    (hne : ∃ z, meromorphicOrderAt f z ≠ ⊤) :
    meromorphicOrderAt (fun w ↦ f w⁻¹) 0 ≠ ⊤ := by
  intro htop
  rw [meromorphicOrderAt_eq_top_iff] at htop
  obtain ⟨z₀, hz₀⟩ := exists_eventually_nhdsNE_of_eventually_cobounded
    (tendsto_inv₀_cobounded'.eventually htop)
  obtain ⟨z, hz⟩ := hne
  refine hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z)
    (mem_univ z₀) hz (meromorphicOrderAt_eq_top_iff.mpr ?_)
  simpa using hz₀

/-- A finite product of powers `∏ (X - u) ^ n u` does not vanish off the points `u`. -/
private theorem eval_prod_X_sub_C_pow_ne_zero (S : Finset ℂ) (n : ℂ → ℕ) {z : ℂ} (hz : z ∉ S) :
    (∏ u ∈ S, (X - C u) ^ n u).eval z ≠ 0 := by
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro u hu
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hz (h ▸ hu))

/-- A finite product of powers `∏ (X - u) ^ n u` is a nonzero polynomial. -/
private theorem prod_X_sub_C_pow_ne_zero (S : Finset ℂ) (n : ℂ → ℕ) :
    ∏ u ∈ S, (X - C u) ^ n u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero _ (X_sub_C_ne_zero u)

/-- Off the support `S` of `d`, the factorized rational function `∏ (· - u) ^ d u` is the quotient
of the polynomials `∏ (X - u) ^ (d u)⁺` and `∏ (X - u) ^ (d u)⁻`. -/
private theorem factorizedRational_eq_eval_div {d : ℂ → ℤ} {S : Finset ℂ}
    (hS : ∀ u, d u ≠ 0 → u ∈ S) {z : ℂ} (hz : z ∉ S) :
    (∏ᶠ u, (· - u) ^ d u) z = (∏ u ∈ S, (X - C u) ^ (d u).toNat).eval z /
      (∏ u ∈ S, (X - C u) ^ (-d u).toNat).eval z := by
  have hfin : d.HasFiniteSupport := (S.finite_toSet.subset fun u hu ↦ hS u hu)
  change Function.factorizedRational d z = _
  rw [Function.FactorizedRational.finprod_eq_fun hfin]
  change ∏ᶠ u, (z - u) ^ d u = _
  rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
  · rw [eval_prod, eval_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hzu : z - u ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h ▸ hu)
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hzu, Int.toNat_sub_toNat_neg]
  · intro u hu
    by_contra huS
    exact hu (by simp [show d u = 0 from by_contra fun h ↦ huS (hS u h)])

/-- **Meromorphic functions on the Riemann sphere are rational.** Let `f : ℂ → ℂ` be meromorphic
on `ℂ` and at `∞` (that is, `w ↦ f w⁻¹` is meromorphic at `0`), and not locally zero at some point
of `ℂ`. Then there are nonzero polynomials `p` and `q` such that `f` agrees with `p / q` on a
punctured neighbourhood of every point of `ℂ`, and `w ↦ f w⁻¹` agrees with `w ↦ p w⁻¹ / q w⁻¹` on
a punctured neighbourhood of `0`. -/
theorem exists_polynomial_eventuallyEq_div_of_ne_top (hf : MeromorphicOn f univ)
    (hinf : MeromorphicAt (fun w ↦ f w⁻¹) 0) (hne : ∃ z, meromorphicOrderAt f z ≠ ⊤) :
    ∃ p q : ℂ[X], p ≠ 0 ∧ q ≠ 0 ∧ (∀ z, f =ᶠ[𝓝[≠] z] fun w ↦ p.eval w / q.eval w) ∧
      (fun w ↦ f w⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ p.eval w⁻¹ / q.eval w⁻¹ := by
  have hall : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z ↦ by
    obtain ⟨z₀, hz₀⟩ := hne
    exact hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z₀)
      (mem_univ z) hz₀
  -- Near `∞`, `f` is analytic and does not vanish.
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → AnalyticAt ℂ f z ∧ f z ≠ 0 := by
    have h :=
      eventually_cobounded_analyticAt_ne_zero hinf (meromorphicOrderAt_comp_inv_ne_top hf hne)
    rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at h
    obtain ⟨R, hR⟩ := h
    exact ⟨R, fun z hz ↦ hR ‖z‖ hz.le z rfl⟩
  -- Hence the divisor of `f` is supported in a closed ball, so it has finite support.
  set D := divisor f univ with hD
  have hDzero : ∀ z : ℂ, R < ‖z‖ → D z = 0 := by
    intro z hz
    obtain ⟨han, hne0⟩ := hR z hz
    have h0 : meromorphicOrderAt f z = (0 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff han.meromorphicAt]
      exact ⟨f, han, hne0, Eventually.of_forall fun w ↦ by simp⟩
    rw [hD, divisor_apply hf (mem_univ z), h0]
    rfl
  have hfin : D.support.Finite := by
    refine ((divisor f (Metric.closedBall 0 R)).finiteSupport
      (isCompact_closedBall 0 R)).subset fun z hz ↦ ?_
    have hzb : z ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      exact hz (hDzero z (not_le.mp h))
    rw [Function.mem_support, divisor_apply (hf.mono_set (subset_univ _)) hzb]
    rwa [Function.mem_support, hD, divisor_apply hf (mem_univ z)] at hz
  -- Write `f` as a factorized rational function times an entire function `g` without zeros.
  obtain ⟨g, hg, hg0, hfg⟩ := hf.extract_zeros_poles (fun u ↦ hall u) hfin
  set S := hfin.toFinset
  have hS : ∀ u, D u ≠ 0 → u ∈ S := fun u hu ↦ hfin.mem_toFinset.mpr hu
  have hSR : ∀ z : ℂ, R < ‖z‖ → z ∉ S := fun z hz h ↦ hfin.mem_toFinset.mp h (hDzero z hz)
  set P := ∏ u ∈ S, (X - C u) ^ (D u).toNat
  set Q := ∏ u ∈ S, (X - C u) ^ (-D u).toNat
  have hφ : ∀ z ∉ S, (∏ᶠ u, (· - u) ^ D u) z = P.eval z / Q.eval z := fun z hz ↦
    factorizedRational_eq_eval_div hS hz
  have hP0 : ∀ z ∉ S, P.eval z ≠ 0 := fun z hz ↦ eval_prod_X_sub_C_pow_ne_zero S _ hz
  have hQ0 : ∀ z ∉ S, Q.eval z ≠ 0 := fun z hz ↦ eval_prod_X_sub_C_pow_ne_zero S _ hz
  have hloc : ∀ z, f =ᶠ[𝓝[≠] z] (∏ᶠ u, (· - u) ^ D u) • g := fun z ↦ nhdsNE_le_codiscrete z hfg
  have hlarge : ∀ z : ℂ, R < ‖z‖ → g z = f z * Q.eval z / P.eval z := by
    intro z hz
    have hzS := hSR z hz
    have hDz : D z = 0 := by_contra fun h ↦ hzS (hS z h)
    have hφan : AnalyticAt ℂ (∏ᶠ u, (· - u) ^ D u) z :=
      Function.FactorizedRational.analyticAt (by rw [hDz])
    have heq := apply_eq_of_eventuallyEq_nhdsNE (hR z hz).1 (hφan.smul (hg z trivial)) (hloc z)
    rw [Pi.smul_apply', smul_eq_mul, hφ z hzS] at heq
    rw [heq]
    field_simp [hP0 z hzS, hQ0 z hzS]
  -- `g` is meromorphic at `∞`, hence constant by Liouville's theorem.
  have hgm : MeromorphicAt (fun w ↦ g w⁻¹) 0 := by
    refine ((hinf.mul Q.meromorphicAt_eval_comp_inv).div P.meromorphicAt_eval_comp_inv).congr ?_
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually (eventually_cobounded_le_norm (R + 1))]
      with w hw
    exact (hlarge w⁻¹ (by linarith)).symm
  have hgd : Differentiable ℂ g := fun z ↦ (hg z trivial).differentiableAt
  obtain ⟨c, hc⟩ : ∃ c, ∀ z, g z = c := by
    rcases le_or_gt 0 (meromorphicOrderAt (fun w ↦ g w⁻¹) 0) with h | h
    · obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hgm h
      have ht : Tendsto g (cocompact ℂ) (𝓝 c) := by
        rw [← Metric.cobounded_eq_cocompact]
        simpa [Function.comp_def] using hc.comp tendsto_inv₀_cobounded'
      exact ⟨c, fun z ↦ hgd.apply_eq_of_tendsto_cocompact z ht⟩
    · have ht : Tendsto (fun z ↦ (g z)⁻¹) (cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact]
        have h' := (tendsto_cobounded_of_meromorphicOrderAt_neg h).comp tendsto_inv₀_cobounded'
        simpa [Function.comp_def] using tendsto_inv₀_cobounded.comp h'
      have hginv : Differentiable ℂ fun z ↦ (g z)⁻¹ := fun z ↦ (hgd z).inv (hg0 ⟨z, trivial⟩)
      exact absurd (hginv.apply_eq_of_tendsto_cocompact 0 ht) (inv_ne_zero (hg0 ⟨0, trivial⟩))
  have hc0 : c ≠ 0 := hc 0 ▸ hg0 ⟨0, trivial⟩
  -- Conclude with `p = c • P` and `q = Q`.
  have hgerm : ∀ z, f =ᶠ[𝓝[≠] z] fun w ↦ (C c * P).eval w / Q.eval w := by
    intro z
    have hSz : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝 z :=
      (S.finite_toSet.sdiff).isClosed.compl_mem_nhds (by simp)
    filter_upwards [hloc z, mem_nhdsWithin_of_mem_nhds hSz, self_mem_nhdsWithin] with w h₁ h₂ h₃
    have hwS : w ∉ S := fun h ↦ h₂ ⟨h, h₃⟩
    rw [h₁, Pi.smul_apply', smul_eq_mul, hφ w hwS, hc w, eval_mul, eval_C]
    ring
  refine ⟨C c * P, Q, mul_ne_zero (C_ne_zero.mpr hc0) (prod_X_sub_C_pow_ne_zero S _),
    prod_X_sub_C_pow_ne_zero S _, hgerm, ?_⟩
  have hlarge' : ∀ z : ℂ, R < ‖z‖ → f z = (C c * P).eval z / Q.eval z := fun z hz ↦
    apply_eq_of_eventuallyEq_nhdsNE (hR z hz).1
      (((C c * P).analyticAt_eval z).div (Q.analyticAt_eval z) (hQ0 z (hSR z hz))) (hgerm z)
  filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually (eventually_cobounded_le_norm (R + 1))]
    with w hw
  exact hlarge' w⁻¹ (by linarith)

/-- **Meromorphic functions on the Riemann sphere are rational.** Let `f : ℂ → ℂ` be meromorphic
on `ℂ` and at `∞` (that is, `w ↦ f w⁻¹` is meromorphic at `0`). Then there are polynomials `p` and
`q ≠ 0` such that `f` agrees with `p / q` on a punctured neighbourhood of every point of `ℂ`, and
`w ↦ f w⁻¹` agrees with `w ↦ p w⁻¹ / q w⁻¹` on a punctured neighbourhood of `0`. -/
theorem exists_polynomial_eventuallyEq_div (hf : MeromorphicOn f univ)
    (hinf : MeromorphicAt (fun w ↦ f w⁻¹) 0) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ (∀ z, f =ᶠ[𝓝[≠] z] fun w ↦ p.eval w / q.eval w) ∧
      (fun w ↦ f w⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ p.eval w⁻¹ / q.eval w⁻¹ := by
  by_cases hne : ∃ z, meromorphicOrderAt f z ≠ ⊤
  · obtain ⟨p, q, -, hq, h⟩ := exists_polynomial_eventuallyEq_div_of_ne_top hf hinf hne
    exact ⟨p, q, hq, h⟩
  push Not at hne
  refine ⟨0, 1, one_ne_zero, fun z ↦ ?_, ?_⟩
  · filter_upwards [meromorphicOrderAt_eq_top_iff.mp (hne z)] with w hw
    simp [hw]
  · rcases hinf.eventually_eq_zero_or_eventually_ne_zero with h | h
    · filter_upwards [h] with w hw
      simp [hw]
    · obtain ⟨z₀, hz₀⟩ := exists_eventually_nhdsNE_of_eventually_cobounded
        (tendsto_inv₀_cobounded'.eventually h)
      obtain ⟨z, hz, hz'⟩ := ((meromorphicOrderAt_eq_top_iff.mp (hne z₀)).and hz₀).exists
      exact absurd hz (by simpa using hz')

/-- **Meromorphic functions on the Riemann sphere are rational**, codiscrete form. Let `f : ℂ → ℂ`
be meromorphic on `ℂ` and at `∞` (that is, `w ↦ f w⁻¹` is meromorphic at `0`). Then there are
polynomials `p` and `q ≠ 0` such that `f` agrees with `p / q` on a codiscrete subset of `ℂ` (that
is, outside a closed discrete subset of `ℂ`), and `w ↦ f w⁻¹` agrees with `w ↦ p w⁻¹ / q w⁻¹` on a
punctured neighbourhood of `0`. -/
theorem exists_polynomial_eventuallyEq_codiscrete_div (hf : MeromorphicOn f univ)
    (hinf : MeromorphicAt (fun w ↦ f w⁻¹) 0) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ f =ᶠ[codiscrete ℂ] (fun w ↦ p.eval w / q.eval w) ∧
      (fun w ↦ f w⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ p.eval w⁻¹ / q.eval w⁻¹ := by
  obtain ⟨p, q, hq, hz, h⟩ := hf.exists_polynomial_eventuallyEq_div hinf
  exact ⟨p, q, hq, eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr hz, h⟩

end MeromorphicOn

/-- **Characterization of the meromorphic functions on the Riemann sphere.** For `f : ℂ → ℂ`, the
conditions `MeromorphicOn f univ` and `MeromorphicAt (fun w ↦ f w⁻¹) 0` hold together exactly when
some quotient `p / q` of polynomials with `q ≠ 0` has the same punctured germ as `f` at every point
of `ℂ`, with `w ↦ p w⁻¹ / q w⁻¹` having the same punctured germ as `w ↦ f w⁻¹` at `0`. -/
theorem meromorphicOn_univ_and_meromorphicAt_comp_inv_iff {f : ℂ → ℂ} :
    (MeromorphicOn f univ ∧ MeromorphicAt (fun w ↦ f w⁻¹) 0) ↔
      ∃ p q : ℂ[X], q ≠ 0 ∧ (∀ z, f =ᶠ[𝓝[≠] z] fun w ↦ p.eval w / q.eval w) ∧
        (fun w ↦ f w⁻¹) =ᶠ[𝓝[≠] 0] fun w ↦ p.eval w⁻¹ / q.eval w⁻¹ := by
  refine ⟨fun h ↦ h.1.exists_polynomial_eventuallyEq_div h.2, ?_⟩
  rintro ⟨p, q, -, hz, hinf⟩
  exact ⟨fun z _ ↦ ((p.meromorphicOn_univ_eval_div q) z trivial).congr (hz z).symm,
    (p.meromorphicAt_eval_div_comp_inv q).congr hinf.symm⟩

/-! ### The sum of the orders -/

namespace MeromorphicOn

variable {f : ℂ → ℂ}

/-- **The sum of the orders on the Riemann sphere is zero.** Let `f : ℂ → ℂ` be meromorphic on `ℂ`
and at `∞` (that is, `w ↦ f w⁻¹` is meromorphic at `0`), and not locally zero at some point of
`ℂ`. Then `f` has nonzero order at only finitely many points of `ℂ`, and the sum of its orders at
the points of `ℂ` and its order at `∞`, the order of `w ↦ f w⁻¹` at `0`, is `0`. -/
theorem finsum_meromorphicOrderAt_add_meromorphicOrderAt_comp_inv_eq_zero
    (hf : MeromorphicOn f univ) (hinf : MeromorphicAt (fun w ↦ f w⁻¹) 0)
    (hne : ∃ z, meromorphicOrderAt f z ≠ ⊤) :
    {z | meromorphicOrderAt f z ≠ 0}.Finite ∧
      ∑ᶠ z, (meromorphicOrderAt f z).untop₀ + (meromorphicOrderAt (fun w ↦ f w⁻¹) 0).untop₀ =
        0 := by
  classical
  obtain ⟨p, q, hp, hq, hz, hinf'⟩ := hf.exists_polynomial_eventuallyEq_div_of_ne_top hinf hne
  have hord : ∀ z, meromorphicOrderAt f z =
      ((p.rootMultiplicity z : ℤ) - q.rootMultiplicity z : ℤ) := fun z ↦ by
    rw [meromorphicOrderAt_congr (hz z), meromorphicOrderAt_eval_div hp hq]
  set S := p.roots.toFinset ∪ q.roots.toFinset
  have hsub : {z | meromorphicOrderAt f z ≠ 0} ⊆ S := by
    intro z hz'
    by_contra hzS
    have hpz : p.rootMultiplicity z = 0 := rootMultiplicity_eq_zero fun h ↦
      hzS (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)))
    have hqz : q.rootMultiplicity z = 0 := rootMultiplicity_eq_zero fun h ↦
      hzS (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h)))
    exact hz' (by rw [hord, hpz, hqz]; rfl)
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun z hz' ↦ hsub fun h ↦ hz' (by
    rw [h]; rfl)]
  simp_rw [hord, WithTop.untop₀_coe]
  rw [meromorphicOrderAt_congr hinf', meromorphicOrderAt_eval_div_comp_inv hp hq,
    WithTop.untop₀_coe, Finset.sum_sub_distrib,
    Polynomial.sum_rootMultiplicity_eq_natDegree (IsAlgClosed.splits p) Finset.subset_union_left,
    Polynomial.sum_rootMultiplicity_eq_natDegree (IsAlgClosed.splits q) Finset.subset_union_right]
  ring

end MeromorphicOn

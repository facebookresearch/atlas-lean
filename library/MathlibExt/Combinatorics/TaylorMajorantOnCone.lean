/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Basic

import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import MathlibExt.Analysis.Complex.SeveralVariables.Germ.WeightedL1
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A Taylor majorant on a cone

On a closed cone `K ⊆ ℂ^d` where a homogeneous polynomial `A` of degree `α` has no zero away
from the origin, any holomorphic remainder `R` vanishing to order at least `α + 1` at `0` has a
Taylor series converging absolutely to `R` on a ball around `0` on which the termwise majorant
`∑_{|m| ≥ α + 1} |b_m x^m| / |A(x)|` is at most `1 / 2` across `K \ {0}`.

## Main results

* `MathlibExt.SeveralComplexVariables.exists_taylor_majorant_le_half_on_cone`: the local
  absolute convergence and `1 / 2` cone majorant estimate for higher-order analytic
  remainders relative to a homogeneous leading polynomial.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
  expanded second edition, Cambridge University Press, 2024 (§11.3, Lemma 11.36, authors' PDF
  p. 380)][pemantle2024acsv].
-/

@[expose] public noncomputable section

namespace MathlibExt.SeveralComplexVariables

open Filter Metric Set Topology
open scoped BigOperators Nat

private theorem eval_smul_of_isHomogeneous {d α : ℕ} {A : MvPolynomial (Fin d) ℂ}
    (hhom : A.IsHomogeneous α) (c : ℂ) (u : Fin d → ℂ) :
    MvPolynomial.eval (c • u) A = c ^ α * MvPolynomial.eval u A := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (∑ i ∈ m.support, m i) = α := by
    have hm' := hhom (MvPolynomial.mem_support_iff.1 hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hm'
  have hprod :
      (∏ i ∈ m.support, (c * u i) ^ m i) = c ^ α * ∏ i ∈ m.support, u i ^ m i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  ring

private theorem continuous_eval_mvPolynomial {d : ℕ} (A : MvPolynomial (Fin d) ℂ) :
    Continuous (fun u : Fin d → ℂ => MvPolynomial.eval u A) := by
  induction A using MvPolynomial.induction_on with
  | C a =>
      simp_rw [MvPolynomial.eval_C]
      exact continuous_const
  | add p q hp hq =>
      simp_rw [map_add]
      exact hp.add hq
  | mul_X p i hp =>
      simp_rw [map_mul, MvPolynomial.eval_X]
      exact hp.mul (continuous_apply i)

private theorem norm_monomial_le_pow {d : ℕ} (x : Fin d → ℂ) (m : Fin d →₀ ℕ) :
    ‖m.prod fun i k => x i ^ k‖ ≤ ‖x‖ ^ m.degree := by
  calc ‖m.prod fun i k => x i ^ k‖
      = polyradiusWeight (fun i => ‖x i‖) m := by
          rw [polyradiusWeight, Finsupp.prod, Finsupp.prod, norm_prod]
          exact Finset.prod_congr rfl fun i _ => norm_pow _ _
    _ ≤ polyradiusWeight (fun _ => ‖x‖) m :=
          polyradiusWeight_le_of_le (fun i => norm_nonneg _) (fun i => norm_le_pi_norm x i) m
    _ = ‖x‖ ^ m.degree := polyradiusWeight_const _ _

private theorem summable_half_pow_degree' (d : ℕ) :
    Summable fun m : Fin d →₀ ℕ => (1 / 2 : ℝ) ^ m.degree := by
  classical
  have hcard : ∀ (F : Finset (Fin d →₀ ℕ)) (k : ℕ),
      (F.filter fun m => m.degree = k).card ≤ (k + 1) ^ d := by
    intro F k
    have h := Finset.card_le_card_of_injOn (fun m i _ => m i)
      (s := F.filter fun m => m.degree = k)
      (t := Finset.univ.pi fun _ : Fin d => Finset.range (k + 1))
      (fun m hm => by
        rw [Finset.mem_coe, Finset.mem_pi]
        intro i _
        rw [Finset.mem_range, Nat.lt_succ_iff, ← (Finset.mem_filter.1 hm).2]
        exact Finsupp.le_degree i m)
      (fun m₁ _ m₂ _ h => Finsupp.ext fun i => congrFun (congrFun h i) (Finset.mem_univ i))
    rwa [Finset.card_pi, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin] at h
  have hpoly : Summable fun k : ℕ => ((k : ℝ) + 1) ^ d * (1 / 2 : ℝ) ^ k := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d (r := 1 / 2) (by norm_num)
    have h1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ (k + 1) :=
      (summable_nat_add_iff 1).2 h
    refine (h1.mul_left 2).congr fun k => ?_
    push_cast
    ring
  refine summable_of_sum_le (fun _ => by positivity)
    (c := ∑' k : ℕ, ((k : ℝ) + 1) ^ d * (1 / 2 : ℝ) ^ k) fun F => ?_
  have hmaps : ∀ m ∈ F, m.degree ∈ Finset.range (F.sup Finsupp.degree + 1) := fun m hm =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.degree) hm))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (hpoly.sum_le_tsum _ fun k _ => by positivity)
  rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2], Finset.sum_const,
    nsmul_eq_mul]
  gcongr
  exact_mod_cast hcard F k

private theorem exists_cone_lower_bound {d α : ℕ} {A : MvPolynomial (Fin d) ℂ}
    (hhom : A.IsHomogeneous α) {K : Set (Fin d → ℂ)} (hclosed : IsClosed K)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K)
    (hne : ∀ x ∈ K, x ≠ 0 → MvPolynomial.eval x A ≠ 0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x ∈ K, 0 < ‖x‖ →
      m₀ * ‖x‖ ^ α ≤ ‖MvPolynomial.eval x A‖ := by
  let S : Set (Fin d → ℂ) := K ∩ Metric.sphere (0 : Fin d → ℂ) 1
  rcases S.eq_empty_or_nonempty with hS | hSne
  · refine ⟨1, one_pos, fun x hxK hxpos => ?_⟩
    exfalso
    have hxmem : (‖x‖⁻¹ : ℝ) • x ∈ S := by
      refine ⟨hcone _ (inv_nonneg.2 (norm_nonneg x)) x hxK, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hxpos.ne']
    rw [hS] at hxmem
    exact hxmem
  · have : ProperSpace (Fin d → ℂ) := FiniteDimensional.proper ℂ (Fin d → ℂ)
    have hScomp : IsCompact S :=
      (isCompact_sphere (0 : Fin d → ℂ) 1).of_isClosed_subset
        (hclosed.inter isClosed_sphere) Set.inter_subset_right
    have hcont : ContinuousOn (fun u : Fin d → ℂ => ‖MvPolynomial.eval u A‖) S :=
      (continuous_eval_mvPolynomial A).norm.continuousOn
    obtain ⟨u₀, hu₀S, hu₀min⟩ := hScomp.exists_isMinOn hSne hcont
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S, mem_sphere_zero_iff_norm] using hu₀S.2
    have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hu₀_norm]; exact one_ne_zero)
    have hm₀ : 0 < ‖MvPolynomial.eval u₀ A‖ := norm_pos_iff.2 (hne u₀ hu₀S.1 hu₀_ne)
    refine ⟨‖MvPolynomial.eval u₀ A‖, hm₀, fun x hxK hxpos => ?_⟩
    let u : Fin d → ℂ := (‖x‖⁻¹ : ℝ) • x
    have huS : u ∈ S := by
      refine ⟨hcone _ (inv_nonneg.2 (norm_nonneg x)) x hxK, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hxpos.ne']
    have hmin : ‖MvPolynomial.eval u₀ A‖ ≤ ‖MvPolynomial.eval u A‖ := hu₀min huS
    have hxu : ((‖x‖ : ℝ) : ℂ) • u = x := by
      ext i
      simp only [u, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hxpos.ne',
        Complex.ofReal_one, one_mul]
    have heval : MvPolynomial.eval x A = ((‖x‖ : ℝ) : ℂ) ^ α * MvPolynomial.eval u A := by
      conv_lhs => rw [← hxu]
      exact eval_smul_of_isHomogeneous hhom _ u
    rw [heval, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
      mul_comm (‖x‖ ^ α)]
    exact mul_le_mul_of_nonneg_right hmin (pow_nonneg (norm_nonneg x) α)

private theorem hasSum_full_taylor {d : ℕ} {R : (Fin d → ℂ) → ℂ} {x : Fin d → ℂ}
    (hsumm : Summable fun m : Fin d →₀ ℕ => taylorCoeff R m * m.prod fun i k => x i ^ k)
    (hpart : HasSum
      (fun k : ℕ => ∑ m ∈ Finset.univ.image (exponentOf (n := d) (k := k)),
        taylorCoeff R m * m.prod fun i k => x i ^ k)
      (R x)) :
    HasSum (fun m : Fin d →₀ ℕ => taylorCoeff R m * m.prod fun i k => x i ^ k) (R x) := by
  classical
  let f : (Fin d →₀ ℕ) → ℂ := fun m => taylorCoeff R m * m.prod fun i k => x i ^ k
  have himage : ∀ (N : ℕ) (m : Fin d →₀ ℕ), m.degree < N ↔
      m ∈ (Finset.range N).biUnion fun k =>
        Finset.univ.image (exponentOf (n := d) (k := k)) := by
    intro N m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hm
      obtain ⟨j, hj⟩ := exists_exponentOf_eq m
      exact ⟨m.degree, hm, j, hj⟩
    · rintro ⟨k, hk, j, rfl⟩
      simpa [degree_exponentOf] using hk
  let F : ℕ → Finset (Fin d →₀ ℕ) := fun N =>
    (Finset.range N).biUnion fun k => Finset.univ.image (exponentOf (n := d) (k := k))
  have hsum_F : ∀ N, ∑ m ∈ F N, f m =
      ∑ k ∈ Finset.range N,
        ∑ m ∈ Finset.univ.image (exponentOf (n := d) (k := k)), f m := by
    intro N
    refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => ?_
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro m hm₁ hm₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 hm₁
    obtain ⟨j₂, _, hjm⟩ := Finset.mem_image.1 hm₂
    have hdeg : k₁ = k₂ := by
      have := congrArg Finsupp.degree hjm
      simpa [degree_exponentOf] using this.symm
    exact hne hdeg
  have hlim₁ : Tendsto (fun N => ∑ m ∈ F N, f m) atTop (𝓝 (R x)) := by
    simp_rw [hsum_F]
    exact hpart.tendsto_sum_nat
  have htendF : Tendsto F atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Finsupp.degree + 1, fun N hN m hm => ?_⟩
    exact (himage N m).1 ((Finset.le_sup (f := Finsupp.degree) hm).trans_lt hN)
  have hhas_tend :
      Tendsto (fun s : Finset (Fin d →₀ ℕ) => ∑ m ∈ s, f m) atTop
        (𝓝 (∑' m, f m)) := by
    rw [← SummationFilter.unconditional_filter (Fin d →₀ ℕ)]
    exact hsumm.hasSum
  have hlim₂ : Tendsto (fun N => ∑ m ∈ F N, f m) atTop (𝓝 (∑' m, f m)) :=
    hhas_tend.comp htendF
  have heq : ∑' m, f m = R x := tendsto_nhds_unique hlim₂ hlim₁
  rw [← heq]
  exact hsumm.hasSum

private theorem exists_taylor_majorant_le_half_on_cone_aux
    {d α : ℕ} (A : MvPolynomial (Fin d) ℂ) (hhom : A.IsHomogeneous α)
    (K : Set (Fin d → ℂ)) (hclosed : IsClosed K)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K)
    (hne : ∀ x ∈ K, x ≠ 0 → MvPolynomial.eval x A ≠ 0)
    (R : (Fin d → ℂ) → ℂ) (hR : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ R x)
    (horder : ∀ m : Fin d →₀ ℕ, m.degree ≤ α → taylorCoeff R m = 0) :
    let term (x : Fin d → ℂ) (m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree}) :=
      taylorCoeff R m.val * m.val.prod fun i k => x i ^ k
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin d → ℂ, ‖x‖ < ε →
      HasSum (term x) (R x) ∧ Summable (fun m => ‖term x m‖) ∧
      (x ∈ K → 0 < ‖x‖ →
        (∑' m, ‖term x m‖ / ‖MvPolynomial.eval x A‖) ≤ 1 / 2 ∧
        ‖R x / MvPolynomial.eval x A‖ ≤ 1 / 2 ∧ MvPolynomial.eval x A + R x ≠ 0) := by
  intro term
  have hR_an : AnalyticAt ℂ R 0 :=
    analyticAt_of_differentiableOn_of_mem_nhds
      (fun _ hx => DifferentiableAt.differentiableWithinAt hx) hR
  obtain ⟨C₀, r, hr, hbound₀⟩ := hasCauchyBound_taylorSeries hR_an
  set C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound : ∀ m : Fin d →₀ ℕ, ‖taylorCoeff R m‖ * r ^ m.degree ≤ C := fun m =>
    (hbound₀ m).trans (le_max_left _ _)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (eventually_hasSum_taylorCoeff hR_an)
  obtain ⟨m₀, hm₀, hcone_lb⟩ := exists_cone_lower_bound hhom hclosed hcone hne
  have hs0 : Summable fun m : Fin d →₀ ℕ => (1 / 2 : ℝ) ^ m.degree :=
    summable_half_pow_degree' d
  set S₀ : ℝ := ∑' m : Fin d →₀ ℕ, (1 / 2 : ℝ) ^ m.degree
  have hS₀ : 0 ≤ S₀ := tsum_nonneg fun _ => by positivity
  set ε : ℝ := min r₁ (min (r / 2) (m₀ * r ^ (α + 1) / (4 * (C * 2 ^ α * S₀ + 1))))
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, fun x hxε => ?_⟩
  have hxr₁ : ‖x‖ < r₁ := hxε.trans_le (min_le_left _ _)
  have hxr2 : ‖x‖ < r / 2 := hxε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxε₃ : ε ≤ m₀ * r ^ (α + 1) / (4 * (C * 2 ^ α * S₀ + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let fullTerm : (Fin d →₀ ℕ) → ℂ := fun m => taylorCoeff R m * m.prod fun i k => x i ^ k
  have hfull_le : ∀ m : Fin d →₀ ℕ, ‖fullTerm m‖ ≤ C * (1 / 2 : ℝ) ^ m.degree := by
    intro m
    calc ‖fullTerm m‖
        = ‖taylorCoeff R m‖ * ‖m.prod fun i k => x i ^ k‖ := norm_mul _ _
      _ ≤ ‖taylorCoeff R m‖ * ‖x‖ ^ m.degree := by
            gcongr
            exact norm_monomial_le_pow x m
      _ ≤ ‖taylorCoeff R m‖ * (r / 2) ^ m.degree := by gcongr
      _ = (‖taylorCoeff R m‖ * r ^ m.degree) * (1 / 2 : ℝ) ^ m.degree := by
            rw [div_pow, ← mul_div_assoc, div_eq_mul_one_div, one_div_pow]
      _ ≤ C * (1 / 2 : ℝ) ^ m.degree :=
            mul_le_mul_of_nonneg_right (hbound m) (by positivity)
  have hsumm_norm_full : Summable fun m : Fin d →₀ ℕ => ‖fullTerm m‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfull_le (hs0.mul_left C)
  have hsumm_full : Summable fullTerm := hsumm_norm_full.of_norm
  have hhas_full : HasSum fullTerm (R x) := by
    refine hasSum_full_taylor hsumm_full (hball₁ ?_)
    simpa [Metric.mem_ball, dist_zero_right] using hxr₁
  have hsub_supp : Function.support fullTerm ⊆ {m : Fin d →₀ ℕ | α + 1 ≤ m.degree} := by
    intro m hm
    by_contra hmle
    rw [Set.mem_ofPred_eq, not_le] at hmle
    have h0 := horder m (Nat.lt_succ_iff.1 hmle)
    exact hm (by simp [fullTerm, h0])
  have hhas_term : HasSum (term x) (R x) :=
    (hasSum_subtype_iff_of_support_subset hsub_supp).2 hhas_full
  have hsumm_norm_term : Summable fun m => ‖term x m‖ :=
    hsumm_norm_full.subtype fun m : Fin d →₀ ℕ => α + 1 ≤ m.degree
  refine ⟨hhas_term, hsumm_norm_term, fun hxK hxpos => ?_⟩
  have hAx_lb : m₀ * ‖x‖ ^ α ≤ ‖MvPolynomial.eval x A‖ := hcone_lb x hxK hxpos
  have hAx_pos : 0 < ‖MvPolynomial.eval x A‖ :=
    (mul_pos hm₀ (pow_pos hxpos α)).trans_le hAx_lb
  have hAx_ne : MvPolynomial.eval x A ≠ 0 := norm_ne_zero_iff.1 hAx_pos.ne'
  set K₀ : ℝ := 2 * C * 2 ^ α * ε / (m₀ * r ^ (α + 1))
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  have hterm_bound : ∀ m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree},
      ‖term x m‖ / ‖MvPolynomial.eval x A‖ ≤ K₀ * (1 / 2 : ℝ) ^ m.val.degree := by
    intro m
    set k : ℕ := m.val.degree - α
    have hk1 : 1 ≤ k := Nat.le_sub_of_add_le' m.property
    have hmdeg : m.val.degree = α + k := (Nat.add_sub_of_le (Nat.le_of_succ_le m.property)).symm
    have hpow_split :
        (‖x‖ / r) ^ m.val.degree = (‖x‖ ^ α / r ^ α) * (‖x‖ / r) ^ k := by
      rw [hmdeg, pow_add, div_pow]
    have hpow_k : (‖x‖ / r) ^ k ≤ (2 * ε / r) * (1 / 2 : ℝ) ^ k := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      rw [hk_eq, pow_succ', pow_succ']
      have h1 : ‖x‖ / r ≤ ε / r := div_le_div_of_nonneg_right hxε.le hr.le
      have hxr_half : ‖x‖ / r ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hr zero_lt_two]
        linarith
      have h2 : (‖x‖ / r) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) := by gcongr
      calc (‖x‖ / r) * (‖x‖ / r) ^ (k - 1)
          ≤ (ε / r) * (1 / 2 : ℝ) ^ (k - 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (2 * ε / r) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) := by ring
    have hhalf_k : (1 / 2 : ℝ) ^ k = 2 ^ α * (1 / 2 : ℝ) ^ m.val.degree := by
      rw [hmdeg, pow_add, ← mul_assoc]
      have : (2 : ℝ) ^ α * (1 / 2 : ℝ) ^ α = 1 := by
        rw [← mul_pow]
        norm_num
      rw [this, one_mul]
    have hnum : ‖term x m‖ ≤
        C * (‖x‖ ^ α / r ^ α) * ((2 * ε / r) * (1 / 2 : ℝ) ^ k) := by
      calc ‖term x m‖
          ≤ ‖taylorCoeff R m.val‖ * ‖x‖ ^ m.val.degree := by
              change ‖fullTerm m.val‖ ≤ _
              rw [norm_mul]
              gcongr
              exact norm_monomial_le_pow x m.val
        _ = (‖taylorCoeff R m.val‖ * r ^ m.val.degree) * (‖x‖ / r) ^ m.val.degree := by
              rw [div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
        _ ≤ C * (‖x‖ / r) ^ m.val.degree :=
              mul_le_mul_of_nonneg_right (hbound m.val) (by positivity)
        _ = C * (‖x‖ ^ α / r ^ α) * (‖x‖ / r) ^ k := by rw [hpow_split, mul_assoc]
        _ ≤ C * (‖x‖ ^ α / r ^ α) * ((2 * ε / r) * (1 / 2 : ℝ) ^ k) := by gcongr
    have hdiv :
        ‖term x m‖ / ‖MvPolynomial.eval x A‖ ≤
          (C * (‖x‖ ^ α / r ^ α) * ((2 * ε / r) * (1 / 2 : ℝ) ^ k)) /
            (m₀ * ‖x‖ ^ α) :=
      div_le_div₀ (by positivity) hnum (mul_pos hm₀ (pow_pos hxpos α)) hAx_lb
    refine hdiv.trans_eq ?_
    rw [hhalf_k]
    dsimp only [K₀]
    rw [pow_succ]
    field_simp [hm₀.ne', hr.ne', (pow_pos hxpos α).ne']
  have hsub_sum :
      (∑' m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree},
        (1 / 2 : ℝ) ^ m.val.degree) ≤ S₀ :=
    (hs0.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => by positivity) (fun _ => le_rfl) hs0
  have hK₀S₀ : K₀ * S₀ ≤ 1 / 2 := by
    calc K₀ * S₀ = (2 * (C * 2 ^ α * S₀) / (m₀ * r ^ (α + 1))) * ε := by
          simp only [K₀]; ring
      _ ≤ (2 * (C * 2 ^ α * S₀) / (m₀ * r ^ (α + 1))) *
            (m₀ * r ^ (α + 1) / (4 * (C * 2 ^ α * S₀ + 1))) :=
          mul_le_mul_of_nonneg_left hxε₃ (by positivity)
      _ = (C * 2 ^ α * S₀) / (2 * (C * 2 ^ α * S₀ + 1)) := by
          field_simp [hm₀.ne', hr.ne']; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [mul_nonneg hC (mul_nonneg (pow_nonneg (zero_le_two) α) hS₀)]
  have hsum_ratio : (∑' m, ‖term x m‖ / ‖MvPolynomial.eval x A‖) ≤ 1 / 2 := by
    calc (∑' m, ‖term x m‖ / ‖MvPolynomial.eval x A‖)
        ≤ ∑' m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree},
            K₀ * (1 / 2 : ℝ) ^ m.val.degree :=
          (hsumm_norm_term.div_const _).tsum_le_tsum hterm_bound
            ((hs0.subtype _).mul_left K₀)
      _ = K₀ * ∑' m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree},
            (1 / 2 : ℝ) ^ m.val.degree :=
          tsum_mul_left
      _ ≤ K₀ * S₀ := mul_le_mul_of_nonneg_left hsub_sum hK₀_nonneg
      _ ≤ 1 / 2 := hK₀S₀
  have hR_le : ‖R x / MvPolynomial.eval x A‖ ≤ 1 / 2 := by
    rw [norm_div, ← hhas_term.tsum_eq]
    calc ‖∑' m, term x m‖ / ‖MvPolynomial.eval x A‖
        ≤ (∑' m, ‖term x m‖) / ‖MvPolynomial.eval x A‖ :=
          div_le_div_of_nonneg_right (norm_tsum_le_tsum_norm hsumm_norm_term) hAx_pos.le
      _ = ∑' m, ‖term x m‖ / ‖MvPolynomial.eval x A‖ := by rw [← tsum_div_const]
      _ ≤ 1 / 2 := hsum_ratio
  have hne_sum : MvPolynomial.eval x A + R x ≠ 0 := by
    intro heq
    have hRneg : R x = -MvPolynomial.eval x A := eq_neg_of_add_eq_zero_right heq
    have h1 : ‖R x / MvPolynomial.eval x A‖ = 1 := by
      rw [hRneg, neg_div, div_self hAx_ne, norm_neg, norm_one]
    linarith
  exact ⟨hsum_ratio, hR_le, hne_sum⟩

/-- **Taylor majorant relative to a homogeneous polynomial.** Let $d \ge 1$ and $\alpha \ge 0$
be integers, with $\mathbb{C}^d$ (`Fin d → ℂ`) carrying the sup norm $\|x\|_\infty$. Suppose
$A$ is a nonzero homogeneous polynomial of degree $\alpha$ on $\mathbb{C}^d$. Let
$K \subseteq \mathbb{C}^d$ be closed and stable under scaling by nonnegative real scalars,
with $A(x) \ne 0$ for every $x \in K \setminus \{0\}$. Let $R$ be holomorphic near zero and
write $b_m$ for its Taylor coefficients (`taylorCoeff R m`) at zero. Assume $b_m = 0$ for
$|m| \le \alpha$, where $|m| = \sum_i m_i$ is the total degree.

There is an $\varepsilon > 0$ such that for $\|x\|_\infty < \varepsilon$ the series
$\sum_{|m| \ge \alpha+1} b_m x^m$ sums absolutely to $R(x)$. If also $x \in K$ and
$\|x\|_\infty > 0$, then

$$\sum_{|m| \ge \alpha+1} \frac{|b_m x^m|}{|A(x)|} \le \tfrac12, \qquad
  |R(x)/A(x)| \le \tfrac12, \qquad A(x)+R(x) \ne 0.$$

Lean does not require $d \ge 1$ or $A \ne 0$: when $d = 0$, $\|x\|_\infty > 0$ is impossible
and $b_0 = 0$ yields $R(0) = 0$; when $A = 0$, nonvanishing on $K \setminus \{0\}$ makes the
cone condition vacuous.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
expanded second edition, Cambridge University Press, 2024 (proof of Lemma 11.36, authors' PDF
p. 380)][pemantle2024acsv]. Local absolute convergence of $\sum_{|m| \ge \alpha+1} b_m x^m$
to $R(x)$ and the separate triangle inequality bound $|R(x)/A(x)| \le 1/2$ are derived here. -/
theorem exists_taylor_majorant_le_half_on_cone
    {d α : ℕ} (_hd : 1 ≤ d) (A : MvPolynomial (Fin d) ℂ) (_hA : A ≠ 0)
    (hhom : A.IsHomogeneous α) (K : Set (Fin d → ℂ)) (hclosed : IsClosed K)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K)
    (hne : ∀ x ∈ K, x ≠ 0 → MvPolynomial.eval x A ≠ 0)
    (R : (Fin d → ℂ) → ℂ) (hR : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ R x)
    (horder : ∀ m : Fin d →₀ ℕ, m.degree ≤ α → taylorCoeff R m = 0) :
    let term (x : Fin d → ℂ) (m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree}) :=
      taylorCoeff R m.val * m.val.prod fun i k => x i ^ k
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin d → ℂ, ‖x‖ < ε →
      HasSum (term x) (R x) ∧ Summable (fun m => ‖term x m‖) ∧
      (x ∈ K → 0 < ‖x‖ →
        (∑' m, ‖term x m‖ / ‖MvPolynomial.eval x A‖) ≤ 1 / 2 ∧
        ‖R x / MvPolynomial.eval x A‖ ≤ 1 / 2 ∧ MvPolynomial.eval x A + R x ≠ 0) :=
  exists_taylor_majorant_le_half_on_cone_aux A hhom K hclosed hcone hne R hR horder

end MathlibExt.SeveralComplexVariables

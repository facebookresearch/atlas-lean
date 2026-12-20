/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SiphonPersistence
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Monoid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Consistency of persistent reaction networks

The consistency condition asks for a strictly positive reaction vector annihilated by the
stoichiometry matrix. A conservative network with admissible rates has a bounded global
solution from the all-ones initial state. Persistence keeps its cluster points strictly
positive, giving positive eventual lower bounds on all reaction rates. A cluster point of
the time-averaged rates is strictly positive, and the integrated reaction equation shows
that its stoichiometric image is zero.

Sources: D. Angeli, P. De Leenheer, E. D. Sontag, "A Petri net approach to the study of
persistence in chemical reaction networks", Math. Biosci. 210 (2007) 598–618, Sections 2–5,
Definitions of persistence, P-semiflow, T-semiflow and siphon, Theorems 1 and 2
(arXiv:q-bio/0608019).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SiphonPersistenceWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced Filter Topology Set

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- For finitely many reactions (`[Fintype ρ]`), the associated Petri net is consistent: there
is a vector `v` with all entries positive and `Γ v = 0`, that is, `∑_{r : ρ} Γ_{jr} v_r = 0` for
every species `j`. -/
def IsConsistent [Fintype ρ] : Prop :=
  ∃ v : ρ → ℝ, (∀ r, 0 < v r) ∧ ∀ j, ∑ r, stoich N j r * v r = 0

private theorem eventual_rate_lower_bound {S ρ : Type*}
    [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {R : (S → ℝ) → ρ → ℝ} (hR : IsAdmissibleRate N R)
    (hpers : IsPersistent N R) {x₀ : S → ℝ} (hx₀ : ∀ j, 0 < x₀ j)
    {φ : ℝ → S → ℝ} (hφ : IsSolution N R x₀ φ) {K : Set (S → ℝ)}
    (hK : IsCompact K) (hmem : ∀ᶠ t in atTop, φ t ∈ K) :
    ∀ r, ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, a ≤ R (φ t) r := by
  let Ω := K ∩ {y | MapClusterPt y atTop φ}
  have hΩ : IsCompact Ω := hK.inter_right isClosed_setOfPred_clusterPt
  obtain ⟨y, hyK, hy⟩ :=
    hK.exists_mapClusterPt (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hmem))
  have hΩne : Ω.Nonempty := ⟨y, hyK, hy⟩
  have hpos (z : S → ℝ) (hz : z ∈ Ω) : ∀ j, 0 < z j :=
    hpers x₀ hx₀ φ hφ z hz.2
  obtain ⟨U, _, hU, hA⟩ := hR.analytic
  have hcont (r : ρ) (z : S → ℝ) (hz : z ∈ Ω) :
      ContinuousAt (fun x => R x r) z :=
    (hA r z (hU fun j => (hpos z hz j).le)).continuousAt
  have hnear : Tendsto φ atTop (𝓝ˢ Ω) :=
    hK.tendsto_nhdsSet_of_mapClusterPt hmem fun z hz hcluster => ⟨hz, hcluster⟩
  intro r
  obtain ⟨z, hz, hmin⟩ := hΩ.exists_isMinOn hΩne
    (fun z hz => (hcont r z hz).continuousWithinAt)
  have hrpos : 0 < R z r := hR.pos_of_reactants_pos r z
    (fun j => (hpos z hz j).le) (fun j _ => hpos z hz j)
  refine ⟨R z r / 2, half_pos hrpos, ?_⟩
  have hneigh : {w | R z r / 2 < R w r} ∈ 𝓝ˢ Ω := by
    apply mem_nhdsSet_iff_forall.mpr
    intro w hw
    exact continuousAt_const.eventually_lt (hcont r w hw)
      ((half_lt_self hrpos).trans_le (hmin hw))
  exact (hnear.eventually hneigh).mono fun _ h => h.le

private theorem exists_bounded_solution {S ρ : Type*} [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {R : (S → ℝ) → ρ → ℝ}
    (hR : IsAdmissibleRate N R) (hcons : IsConservative N) :
    ∃ φ : ℝ → S → ℝ, ∃ b : S → ℝ,
      IsSolution N R (fun _ => 1) φ ∧ ∀ t, 0 ≤ t → φ t ∈ Icc 0 b := by
  classical
  obtain ⟨w, hw, hwΓ⟩ := hcons
  let mass : ℝ := ∑ j, w j
  let b (j : S) : ℝ := mass / w j
  have hb (j : S) : 1 ≤ b j := by
    apply (le_div_iff₀ (hw j)).mpr
    simpa using (Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ j))
  let P (x : S → ℝ) (j : S) : ℝ := max 0 (min (x j) (b j))
  have hP (x : S → ℝ) : P x ∈ Icc 0 b := by
    exact ⟨fun j => le_max_left _ _, fun j => max_le ((hb j).trans' zero_le_one)
      (min_le_right _ _)⟩
  have hPlip : LipschitzWith 1 P := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact ((LipschitzWith.id.min_const (b j)).const_max 0).dist_le_mul (x j) (y j) |>.trans
      (by simpa using dist_le_pi_dist x y j)
  obtain ⟨U, hUopen, hU, hA⟩ := hR.analytic
  have hCd : ContDiffOn ℝ 1 (field N R) U := by
    apply contDiffOn_pi.mpr
    intro j
    exact ContDiffOn.sum fun r _ => contDiffOn_const.mul ((hA r).contDiffOn hUopen.uniqueDiffOn)
  have hboxCd : ContDiffOn ℝ 1 (field N R) (Icc (0 : S → ℝ) b) :=
    hCd.mono (fun x hx => hU hx.1)
  obtain ⟨C, hC⟩ := hboxCd.exists_lipschitzOnWith
    (by simp) (convex_Icc (0 : S → ℝ) b) isCompact_Icc
  have hlip : LipschitzWith (C * 1) (field N R ∘ P) :=
    lipschitzOnWith_univ.mp (hC.comp hPlip.lipschitzOnWith fun x _ => hP x)
  obtain ⟨φ, ⟨hφ0, hφder⟩, _⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ x => field N R (P x)) 0 (fun _ => 1) (C * 1)
      (hlip.continuous.comp continuous_snd) (fun _ => hlip)
  have hnonneg (t : ℝ) (ht : 0 ≤ t) (j : S) : 0 ≤ φ t j := by
    by_contra! hneg
    let ε := -φ t j / (2 * (t + 1))
    have ht1 : 0 < t + 1 := by linarith
    have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (mul_pos (by norm_num) ht1)
    have hB (u : ℝ) : HasDerivAt (fun s : ℝ => ε * (s + 1)) ε u := by
      simpa using ((hasDerivAt_id u).add_const 1).const_mul ε
    have hboundary (u : ℝ) (hu : u ∈ Ico 0 t)
        (heq : -φ u j = ε * (u + 1)) : -field N R (P (φ u)) j < ε := by
      have hxi : φ u j ≤ 0 := by nlinarith [mul_nonneg hε.le (by linarith [hu.1] : 0 ≤ u + 1)]
      have hzero : P (φ u) j = 0 := by
        dsimp [P]
        exact max_eq_left ((min_le_left _ _).trans hxi)
      have hterms (r : ρ) : 0 ≤ stoich N j r * R (P (φ u)) r := by
        by_cases hj : 0 < N.src r j
        · rw [hR.zero_of_reactant_zero r _ (hP _).1 ⟨j, hj, hzero⟩, mul_zero]
        · have hsrc : N.src r j = 0 := Nat.eq_zero_of_not_pos hj
          have hr : 0 ≤ R (P (φ u)) r := by
            by_cases hz : ∃ k, 0 < N.src r k ∧ P (φ u) k = 0
            · exact (hR.zero_of_reactant_zero r _ (hP _).1 hz).ge
            · exact (hR.pos_of_reactants_pos r _ (hP _).1 fun k hk =>
                lt_of_le_of_ne ((hP _).1 k) fun h => hz ⟨k, hk, h.symm⟩).le
          simpa [stoich, hsrc] using mul_nonneg (Nat.cast_nonneg (N.prod r j)) hr
      have hF : 0 ≤ field N R (P (φ u)) j := Finset.sum_nonneg fun r _ => hterms r
      linarith
    have hbound : -φ t j ≤ ε * (t + 1) :=
      image_le_of_deriv_right_lt_deriv_boundary
        (fun u _ => ((hasDerivAt_pi.mp (hφder u)) j).neg.continuousAt.continuousWithinAt)
        (fun u _ => ((hasDerivAt_pi.mp (hφder u)) j).neg.hasDerivWithinAt)
        (by change -φ 0 j ≤ ε * (0 + 1); rw [hφ0]; dsimp; linarith) hB hboundary ⟨ht, le_rfl⟩
    have hden : t + 1 ≠ 0 := by linarith
    have hvalue : ε * (t + 1) = -φ t j / 2 := by dsimp [ε]; field_simp
    rw [hvalue] at hbound
    linarith
  have hzero (x : S → ℝ) : ∑ j, w j * field N R (P x) j = 0 := by
    calc
      ∑ j, w j * field N R (P x) j =
          ∑ r, (∑ j, w j * stoich N j r) * R (P x) r := by
        simp only [field, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [hwΓ]
  have hderMass (u : ℝ) : HasDerivAt (fun s => ∑ j, w j * φ s j) 0 u :=
    (HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pi.mp (hφder u)) j).const_mul (w j)).congr_deriv
      (hzero (φ u))
  have hmass (t : ℝ) (ht : 0 ≤ t) : ∑ j, w j * φ t j = mass := by
    have heq := constant_of_has_deriv_right_zero
      (fun u _ => (hderMass u).continuousAt.continuousWithinAt)
      (fun u _ => (hderMass u).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simpa [hφ0, mass] using heq
  have hbox (t : ℝ) (ht : 0 ≤ t) : φ t ∈ Icc 0 b := by
    refine ⟨hnonneg t ht, fun j => (le_div_iff₀ (hw j)).mpr ?_⟩
    rw [mul_comm, ← hmass t ht]
    exact Finset.single_le_sum (fun k _ => mul_nonneg (hw k).le (hnonneg t ht k))
      (Finset.mem_univ j)
  refine ⟨φ, b, ⟨hφ0, fun t ht => ⟨(hbox t ht).1, ?_⟩⟩, hbox⟩
  have heq : P (φ t) = φ t := by
    funext j
    dsimp [P]
    rw [min_eq_left ((hbox t ht).2 j), max_eq_right (hnonneg t ht j)]
  simpa [heq] using (hφder t).hasDerivWithinAt

private theorem consistency_of_bounded_solution {S ρ : Type*}
    [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {R : (S → ℝ) → ρ → ℝ} (hR : IsAdmissibleRate N R)
    (hpers : IsPersistent N R) {x₀ : S → ℝ} (hx₀ : ∀ j, 0 < x₀ j)
    {φ : ℝ → S → ℝ} (hφ : IsSolution N R x₀ φ) {b : S → ℝ}
    (hbox : ∀ t, 0 ≤ t → φ t ∈ Set.Icc 0 b) : IsConsistent N := by
  classical
  obtain ⟨U, _, hU, hA⟩ := hR.analytic
  have hcontR (r : ρ) : ContinuousOn (fun x => R x r) (Set.Ici (0 : S → ℝ)) :=
    fun x hx => (hA r x (hU hx)).continuousAt.continuousWithinAt
  have hcontφ : ContinuousOn φ (Set.Ici 0) :=
    fun t ht => (hφ.2 t ht).2.continuousWithinAt
  have hcont (r : ρ) : ContinuousOn (fun t => R (φ t) r) (Set.Ici 0) :=
    (hcontR r).comp hcontφ (fun t ht => (hφ.2 t ht).1)
  have hint (r : ρ) (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) :
      IntervalIntegrable (fun s => R (φ s) r) MeasureTheory.volume a t :=
    ContinuousOn.intervalIntegrable_of_Icc hat
      ((hcont r).mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha)))
  have hnonneg (r : ρ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ R (φ t) r := by
    by_cases hz : ∃ j, 0 < N.src r j ∧ φ t j = 0
    · exact (hR.zero_of_reactant_zero r _ (hφ.2 t ht).1 hz).ge
    · exact (hR.pos_of_reactants_pos r _ (hφ.2 t ht).1 fun j hj =>
        lt_of_le_of_ne ((hφ.2 t ht).1 j) fun h => hz ⟨j, hj, h.symm⟩).le
  have hflux (j : S) (t : ℝ) (ht : 0 ≤ t) :
      ∑ r, stoich N j r * (∫ s in 0..t, R (φ s) r) = φ t j - x₀ j := by
    have hFint : IntervalIntegrable (fun s => field N R (φ s) j)
        MeasureTheory.volume 0 t :=
      by
        convert IntervalIntegrable.sum Finset.univ (fun r _ =>
          (hint r 0 t le_rfl ht).const_mul (stoich N j r)) using 1
        funext s
        simp only [field, Finset.sum_apply]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun s => φ s j) ht
      ((continuous_apply j).comp_continuousOn hcontφ |>.mono Set.Icc_subset_Ici_self)
      (fun s hs => ((hasDerivWithinAt_pi.mp (hφ.2 s hs.1.le).2) j).mono
        (fun u hu => hs.1.le.trans hu.le)) hFint
    rw [hφ.1] at hFTC
    rw [← hFTC]
    simp only [field]
    rw [intervalIntegral.integral_finsetSum
      (fun r _ => (hint r 0 t le_rfl ht).const_mul (stoich N j r))]
    simp only [intervalIntegral.integral_const_mul]
  let A (t : ℝ) (r : ρ) := (∫ s in 0..t, R (φ s) r) / t
  choose a ha hlate using
    (eventual_rate_lower_bound N hR hpers hx₀ hφ isCompact_Icc
      ((eventually_ge_atTop 0).mono fun t ht => hbox t ht))
  choose M hM using (fun r => isCompact_Icc.exists_bound_of_continuousOn
    ((hcontR r).mono Set.Icc_subset_Ici_self))
  have hupper (r : ρ) (t : ℝ) (ht : 0 < t) : A t r ≤ M r := by
    apply (div_le_iff₀ ht).mpr
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (fun s hs => hM r (φ s) (hbox s
        (by
          have hh : s ∈ Set.Ioc 0 t := by simpa [Set.uIoc_of_le ht.le] using hs
          exact hh.1.le)))
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_pos ht] using hnorm)
  have hlower (r : ρ) : ∀ᶠ t in atTop, a r / 2 ≤ A t r := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlate r)
    let T₀ := max T 0
    have hT₀ : 0 ≤ T₀ := le_max_right _ _
    filter_upwards [eventually_ge_atTop (max (2 * T₀) 1)] with t ht
    have htpos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
    have hTt : T₀ ≤ t := by linarith [(le_max_left _ _).trans ht]
    have hpre : 0 ≤ ∫ s in 0..T₀, R (φ s) r :=
      intervalIntegral.integral_nonneg hT₀ (fun s hs => hnonneg r s hs.1)
    have htail : a r * (t - T₀) ≤ ∫ s in T₀..t, R (φ s) r := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on hTt intervalIntegrable_const
          (hint r T₀ t hT₀ hTt) (fun s hs => hT s ((le_max_left _ _).trans hs.1))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint r 0 T₀ le_rfl hT₀) (hint r T₀ t hT₀ hTt)
    apply (le_div_iff₀ htpos).mpr
    have hmul := mul_nonneg (ha r).le
      (by linarith [(le_max_left _ _).trans ht] : 0 ≤ t - 2 * T₀)
    linarith
  have hAbox : ∀ᶠ t in atTop, A t ∈ Set.Icc (fun r => a r / 2) M := by
    filter_upwards [Filter.eventually_all.mpr hlower, eventually_gt_atTop (0 : ℝ)] with t hl ht
    exact ⟨hl, fun r => hupper r t ht⟩
  obtain ⟨v, hv, hcluster⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hAbox.frequently
  refine ⟨v, fun r => (half_pos (ha r)).trans_le (hv.1 r), fun j => ?_⟩
  have hlim : Tendsto (fun t => (φ t j - x₀ j) / t) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      ((eventually_ge_atTop 0).mono fun t ht => sub_le_sub_right ((hbox t ht).1 j) _)
      ((eventually_ge_atTop 0).mono fun t ht => sub_le_sub_right ((hbox t ht).2 j) _)
      tendsto_id
  have hsumlim : Tendsto (fun t => ∑ r, stoich N j r * A t r) atTop (𝓝 0) := by
    have heq : (fun t => (φ t j - x₀ j) / t) =ᶠ[atTop]
        (fun t => ∑ r, stoich N j r * A t r) := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [A, ← mul_div_assoc, ← Finset.sum_div, hflux j t ht]
    exact hlim.congr' heq
  have hsumcont : ContinuousAt (fun z : ρ → ℝ => ∑ r, stoich N j r * z r) v := by
    exact (continuous_finsetSum Finset.univ fun r _ =>
      continuous_const.mul (continuous_apply r)).continuousAt
  by_contra hne
  exact (clusterPt_iff_not_disjoint.mp
    ((hcluster.continuousAt_comp hsumcont).clusterPt.mono hsumlim))
    (disjoint_nhds_nhds.mpr hne)

/-- **Necessary condition for persistence** (Angeli–De Leenheer–Sontag 2007, Theorem 1). For
admissible rates `R`, a conservative and persistent network has a consistent associated Petri
net.

Source: D. Angeli, P. De Leenheer, E. D. Sontag, Math. Biosci. 210 (2007) 598–618,
Theorem 1. -/
public theorem isConsistent_of_isPersistent [Fintype S] [DecidableEq S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsAdmissibleRate N R) (hcons : IsConservative N)
    (hpers : IsPersistent N R) :
    IsConsistent N
    := by
  obtain ⟨φ, b, hφ, hbox⟩ := exists_bounded_solution N hR hcons
  exact consistency_of_bounded_solution N hR hpers (fun _ => zero_lt_one) hφ hbox

end WantedExt.Biology.Biophysics.SiphonPersistenceWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Vaccine confidence in a SIRS epidemic

The vaccination rate per susceptible or recovered individual falls linearly with vaccinated
coverage. We restrict the unit simplex to coverage at most the confidence parameter `κ`.
`equilibria_and_global_stability` gives the reproduction numbers, the equilibrium classification
and the sharp criterion for global asymptotic stability of the disease-free point.

The proof uses the faces of this truncated simplex for invariance. A strict Lyapunov function
combines the infected fraction, the square of the recovered fraction and the vaccination deficit.
This also handles the critical case, without an exponential decay assumption.

## References

* [C. H. Leung, M. E. Gibbs and P. E. Paré, *The impact of vaccine hesitancy on epidemic
  spreading* (arXiv:2109.14000, Lemma 2.1, Propositions 1–3, Lemma 3.2 and
  Theorem 1)][leung2021impact] (not read; unverified).
-/

@[expose] public noncomputable section

open Set Filter Topology MathlibExt.Analysis.ODE
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

namespace Domains.Biology.Epidemiology.VaccineConfidenceSIRS

/-- The four population fractions, in order: susceptible, infected, recovered, vaccinated. -/
abbrev State := Fin 4 → ℝ

/-- Positive transmission, recovery, immunity loss and vaccination rates, and positive vaccine
confidence. Confidence is not required to be at most one. -/
structure Params where
  β : ℝ
  γ : ℝ
  ω : ℝ
  ρ : ℝ
  κ : ℝ
  hβ : 0 < β
  hγ : 0 < γ
  hω : 0 < ω
  hρ : 0 < ρ
  hκ : 0 < κ

variable (p : Params)

/-- The admissible population simplex: the vaccinated fraction cannot exceed `κ`. -/
def admissible : Set State :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧
    x 0 + x 1 + x 2 + x 3 = 1 ∧ x 3 ≤ p.κ}

/-- SIRS with vaccination of susceptibles and recovered individuals at rate `ρ (1 - V / κ)`. -/
def field (x : State) : State :=
  let q := p.ρ * (1 - x 3 / p.κ)
  ![-p.β * x 0 * x 1 - q * x 0 + p.ω * x 2, p.β * x 0 * x 1 - p.γ * x 1,
    p.γ * x 1 - p.ω * x 2 - q * x 2, q * (x 0 + x 2)]

/-- Next-generation spectral radius at susceptible fraction `s`: the one infectious class
produces infections at rate `β s` and leaves at rate `γ`. Take `s = 1` for the basic number. -/
def reproductionNumber (s : ℝ) : ℝ :=
  R0 ((p.β * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (p.γ • 1)

/-- Disease-free state at the maximal feasible coverage. -/
def diseaseFree : State := ![1 - min 1 p.κ, 0, 0, min 1 p.κ]

/-- Candidate endemic state `(γ / β, a / (1 + γ / ω), a / (1 + ω / γ), κ)` with
`a = 1 - κ - γ / β`. It describes an endemic equilibrium only when `a > 0`. -/
def endemic : State :=
  let a := 1 - p.κ - p.γ / p.β
  ![p.γ / p.β, a / (1 + p.γ / p.ω), a / (1 + p.ω / p.γ), p.κ]

/-- Global asymptotic stability relative to the admissible set: Lyapunov stability and
convergence of every forward solution starting in the set. -/
def GloballyAsymptoticallyStable (e : State) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ → State,
    IsIntegralCurveOn u (fun _ => field p) (Ici 0) → u 0 ∈ admissible p →
    dist (u 0) e < δ → ∀ t, 0 ≤ t → dist (u t) e < ε) ∧
  ∀ u : ℝ → State, IsIntegralCurveOn u (fun _ => field p) (Ici 0) → u 0 ∈ admissible p →
    Tendsto u atTop (𝓝 e)

private theorem lipschitz_field : LocallyLipschitz (field p) := by
  suffices ContDiff ℝ 1 (field p) from this.locallyLipschitz
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [field] <;> fun_prop (disch := exact p.hκ.ne')

private def faces : Fin 7 → State →L[ℝ] ℝ :=
  let e : Fin 4 → State →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let m := e 0 + e 1 + e 2 + e 3
  ![-e 0, -e 1, -e 2, -e 3, m, -m, e 3]

private def bounds : Fin 7 → ℝ := ![0, 0, 0, 0, 1, -1, p.κ]

private theorem admissible_eq : admissible p = polyhedron faces (bounds p) := by
  ext x
  simp [admissible, polyhedron, faces, bounds, Fin.forall_fin_succ, le_antisymm_iff,
    and_assoc]
  grind

private theorem compact_admissible : IsCompact (admissible p) := by
  have hc : IsClosed (admissible p) := by rw [admissible_eq]; exact isClosed_polyhedron _ _
  refine (isCompact_Icc (a := (0 : State)) (b := fun _ => 1)).of_isClosed_subset hc ?_
  rintro x ⟨hs, hi, hr, hv, hm, -⟩
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

private theorem inward (x : State) (hx : x ∈ polyhedron faces (bounds p))
    (i : Fin 7) (hi : faces i x = bounds p i) : faces i (field p x) ≤ 0 := by
  rw [← admissible_eq] at hx
  obtain ⟨hs, hI, hr, hv, hm, hk⟩ := hx
  have hq : 0 ≤ p.ρ * (1 - x 3 / p.κ) :=
    mul_nonneg p.hρ.le (sub_nonneg.mpr ((div_le_one p.hκ).mpr hk))
  have hsum : field p x 0 + field p x 1 + field p x 2 + field p x 3 = 0 := by
    dsimp [field]
    ring
  fin_cases i <;> simp [faces, bounds] at hi
  · simpa [faces, field, hi] using mul_nonneg p.hω.le hr
  · simp [faces, field, hi]
  · simpa [faces, field, hi] using mul_nonneg p.hγ.le hI
  · simpa [faces, field] using mul_nonneg hq (add_nonneg hs hr)
  · simp [faces, hsum]
  · change -(field p x 0 + field p x 1 + field p x 2 + field p x 3) ≤ 0
    rw [hsum, neg_zero]
  · simp [faces, field, hi, div_self p.hκ.ne']

/-- From each admissible state there is a forward solution remaining in the admissible set. -/
theorem forwardInvariant : IsForwardInvariant (field p) (admissible p) := by
  have hb := (compact_admissible p).isBounded
  rw [admissible_eq] at hb ⊢
  intro x hx
  obtain ⟨u, hu, h⟩ := exists_forward_solution_polyhedron (lipschitz_field p) hb (inward p) 0 hx
  exact ⟨u, fun t ht => (h t ht).2.hasDerivWithinAt, hu, fun t ht => (h t ht).1⟩

/-- Every solution on a forward half-line starting in the admissible set stays there. -/
theorem stays_admissible {a : ℝ} {u : ℝ → State}
    (hu : IsIntegralCurveOn u (fun _ => field p) (Ici a)) (hx : u a ∈ admissible p)
    (t : ℝ) (ht : a ≤ t) : u t ∈ admissible p := by
  rw [admissible_eq] at hx ⊢
  exact mapsTo_polyhedron (lipschitz_field p) (inward p)
    (fun s hs => (hu s hs.1).mono Icc_subset_Ici_self) hx (show t ∈ Icc a t from ⟨ht, le_rfl⟩)

private theorem vaccination_stops {x : State} (he : field p x = 0) :
    x 3 = p.κ ∨ x 0 + x 2 = 0 := by
  have hv : p.ρ * (1 - x 3 / p.κ) * (x 0 + x 2) = 0 := congrFun he 3
  simpa [mul_eq_zero, p.hρ.ne', sub_eq_zero, eq_comm (a := (1 : ℝ)),
    div_eq_one_iff_eq p.hκ.ne'] using hv

private theorem diseaseFree_of_zero {x : State} (hx : x ∈ admissible p)
    (hi : x 1 = 0) (hr : x 2 = 0) (hv : x 3 = p.κ ∨ x 0 + x 2 = 0) :
    x = diseaseFree p := by
  obtain ⟨hs, -, -, -, hm, hk⟩ := hx
  have he : x 3 = min 1 p.κ := by
    rcases hv with h | h
    · rw [min_eq_right (by linarith : p.κ ≤ 1)]; exact h
    · rw [min_eq_left (by linarith : 1 ≤ p.κ)]; linarith
  funext i
  fin_cases i <;> dsimp [diseaseFree] <;> linarith

/-- An admissible equilibrium has no infection exactly when it is the state with coverage
`min 1 κ` and all remaining individuals susceptible. -/
theorem diseaseFree_iff (x : State) :
    x ∈ admissible p ∧ field p x = 0 ∧ x 1 = 0 ↔ x = diseaseFree p := by
  constructor
  · rintro ⟨hx, he, hi⟩
    apply diseaseFree_of_zero p hx hi _ (vaccination_stops p he)
    have hr : p.γ * x 1 - p.ω * x 2 - p.ρ * (1 - x 3 / p.κ) * x 2 = 0 := congrFun he 2
    have hq := mul_nonneg p.hρ.le (sub_nonneg.mpr ((div_le_one p.hκ).mpr hx.2.2.2.2.2))
    apply (mul_eq_zero.mp (show (p.ω + p.ρ * (1 - x 3 / p.κ)) * x 2 = 0 by
      rw [hi] at hr; linarith)).resolve_left (add_pos_of_pos_of_nonneg p.hω hq).ne'
  · rintro rfl
    refine ⟨?_, ?_, rfl⟩
    · exact ⟨sub_nonneg.mpr (min_le_left _ _), le_rfl, le_rfl,
        le_min zero_le_one p.hκ.le, by simp [diseaseFree], min_le_right _ _⟩
    · funext i
      rcases le_total 1 p.κ with h | h
      · fin_cases i <;> simp [field, diseaseFree, min_eq_left h]
      · fin_cases i <;> simp [field, diseaseFree, min_eq_right h, div_self p.hκ.ne']

private theorem endemic_properties (h : p.κ < 1 - p.γ / p.β) :
    endemic p ∈ admissible p ∧ field p (endemic p) = 0 ∧
    (∀ i, 0 < endemic p i) ∧ endemic p 1 / endemic p 2 = p.ω / p.γ := by
  have ha : 0 < 1 - p.κ - p.γ / p.β := by linarith
  have hb := p.hβ
  have hg := p.hγ
  have hw := p.hω
  have hk := p.hκ
  have hpos : ∀ i, 0 < endemic p i := by
    intro i
    fin_cases i <;> dsimp [endemic] <;> positivity
  have hratio : p.γ * endemic p 1 = p.ω * endemic p 2 := by
    dsimp [endemic]
    field_simp
    ring
  refine ⟨⟨(hpos 0).le, (hpos 1).le, (hpos 2).le, (hpos 3).le, ?_, le_rfl⟩, ?_, hpos, ?_⟩
  · dsimp [endemic]
    field_simp
    ring
  · have hs : p.β * endemic p 0 = p.γ := mul_div_cancel₀ _ hb.ne'
    have hv : endemic p 3 = p.κ := rfl
    funext i
    fin_cases i <;> dsimp [field] <;>
      simp [hv, div_self hk.ne', neg_mul, hs, hratio]
  · rw [div_eq_div_iff (hpos 2).ne' hg.ne']
    linarith

/-- A state is an admissible equilibrium with positive infected fraction if and only if
confidence is below `1 - γ / β` and the state is `endemic p`. -/
theorem endemic_iff (x : State) :
    x ∈ admissible p ∧ field p x = 0 ∧ 0 < x 1 ↔ p.κ < 1 - p.γ / p.β ∧ x = endemic p := by
  constructor
  · rintro ⟨hx, he, hi⟩
    obtain ⟨-, -, hr, -, hm, -⟩ := hx
    have hI : p.β * x 0 * x 1 - p.γ * x 1 = 0 := congrFun he 1
    have hs : x 0 = p.γ / p.β := by
      rw [eq_div_iff p.hβ.ne']
      apply mul_right_cancel₀ hi.ne'
      linarith
    have hv := (vaccination_stops p he).resolve_right
      (add_pos_of_pos_of_nonneg (hs.symm ▸ div_pos p.hγ p.hβ : 0 < x 0) hr).ne'
    have hR : p.γ * x 1 - p.ω * x 2 - p.ρ * (1 - x 3 / p.κ) * x 2 = 0 := congrFun he 2
    rw [hv, div_self p.hκ.ne', sub_self, mul_zero, zero_mul, sub_zero] at hR
    have hm' : 1 - p.κ - p.γ / p.β = x 1 + x 2 := by linarith
    refine ⟨by linarith, ?_⟩
    have hg := p.hγ
    have hw := p.hω
    funext i
    fin_cases i <;> dsimp [endemic]
    · exact hs
    · rw [hm', eq_div_iff (by positivity)]
      field_simp
      linarith
    · rw [hm', eq_div_iff (by positivity)]
      field_simp
      linarith
    · exact hv
  · rintro ⟨h, rfl⟩
    obtain ⟨hx, he, hp, -⟩ := endemic_properties p h
    exact ⟨hx, he, hp 1⟩

-- The square term absorbs the inflow from I to R. The last term pays for transient growth
-- of I before coverage reaches the ceiling.
private def energy (x : State) : ℝ :=
  p.γ * x 1 + p.β / 2 * x 2 ^ 2 + p.β ^ 2 * p.κ / p.ρ * (min 1 p.κ - x 3)

private theorem energy_pos {x : State} (hx : x ∈ admissible p) (hne : x ≠ diseaseFree p) :
    0 < energy p x := by
  obtain ⟨hs, hi, hr, hv, hm, hk⟩ := hx
  have hd : 0 ≤ min 1 p.κ - x 3 := sub_nonneg.mpr (le_min (by linarith) hk)
  have hb := p.hβ
  have hg := p.hγ
  have hk' := p.hκ
  have hρ := p.hρ
  unfold energy
  rcases hi.eq_or_lt with hi | hi
  · rcases hr.eq_or_lt with hr | hr
    · have hd' : 0 < min 1 p.κ - x 3 := hd.lt_of_ne fun h => hne (by
        funext i
        fin_cases i <;> dsimp [diseaseFree] <;> linarith)
      positivity
    · positivity
  · positivity

private theorem energy_deriv (x : State) :
    fderiv ℝ (energy p) x (field p x) =
      p.γ * (p.β * (x 0 + x 2) - p.γ) * x 1 -
        p.β * (p.ω + p.ρ * (1 - x 3 / p.κ)) * x 2 ^ 2 -
        p.β * (p.κ - x 3) * (p.β * (x 0 + x 2)) := by
  have d (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have h := (((d 1).const_mul p.γ).fun_add (((d 2).pow 2).const_mul (p.β / 2))).fun_add
    (((d 3).const_sub (min 1 p.κ)).const_mul (p.β ^ 2 * p.κ / p.ρ))
  unfold energy
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, neg_apply, smul_eq_mul,
    nsmul_eq_mul]
  dsimp [field]
  have := p.hκ
  have := p.hρ
  field_simp
  ring

private theorem energy_strict (h : (1 - p.κ) * p.β ≤ p.γ) {x : State}
    (hx : x ∈ admissible p) (hne : x ≠ diseaseFree p) :
    fderiv ℝ (energy p) x (field p x) < 0 := by
  rw [energy_deriv]
  obtain ⟨hs, hi, hr, hv, hm, hk⟩ := hx
  let T := p.β * (x 0 + x 2)
  have ht : 0 ≤ T := mul_nonneg p.hβ.le (add_nonneg hs hr)
  have hq := mul_nonneg p.hρ.le (sub_nonneg.mpr ((div_le_one p.hκ).mpr hk))
  have hc := mul_pos p.hβ (add_pos_of_pos_of_nonneg p.hω hq)
  have hR := mul_nonneg hc.le (sq_nonneg (x 2))
  have hd := mul_nonneg p.hβ.le (sub_nonneg.mpr hk)
  have hV := mul_nonneg hd ht
  change p.γ * (T - p.γ) * x 1 - _ - p.β * (p.κ - x 3) * T < 0
  rcases hi.eq_or_lt with hi | hi
  · by_contra! hn
    have hzero : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show p.β * (p.ω + p.ρ * (1 - x 3 / p.κ)) * x 2 ^ 2 = 0 by
        rw [← hi, mul_zero] at hn; linarith)).resolve_left hc.ne')
    have hstop : p.β * (p.κ - x 3) * T = 0 := by rw [← hi, mul_zero] at hn; linarith
    apply hne (diseaseFree_of_zero p ⟨hs, hi.le, hr, hv, hm, hk⟩ hi.symm hzero ?_)
    simpa [T, mul_eq_zero, p.hβ.ne', sub_eq_zero, eq_comm (a := p.κ)] using hstop
  -- If the combined susceptible and recovered pool is small, the first term is negative.
  -- Otherwise use the threshold and the simplex identity to compare it with vaccination.
  rcases lt_or_ge T p.γ with hlt | hge
  · have ha := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.hγ (sub_neg.mpr hlt)) hi
    linarith
  · have hgap : T - p.γ < p.β * (p.κ - x 3) := by
      unfold T
      linarith [mul_pos p.hβ hi, congrArg (p.β * ·) hm]
    have ha : p.γ * (T - p.γ) * x 1 < p.β * (p.κ - x 3) * T := by
      calc
        _ ≤ p.γ * (T - p.γ) := mul_le_of_le_one_right
          (mul_nonneg p.hγ.le (sub_nonneg.mpr hge)) (by linarith)
        _ < p.γ * (p.β * (p.κ - x 3)) := mul_lt_mul_of_pos_left hgap p.hγ
        _ ≤ _ := by rw [mul_comm p.γ]; exact mul_le_mul_of_nonneg_left hge hd
    linarith

private theorem stable_of_threshold (h : (1 - p.κ) * p.β ≤ p.γ) :
    GloballyAsymptoticallyStable p (diseaseFree p) := by
  have he := ((diseaseFree_iff p _).mpr rfl).2.1
  have hdiff : Differentiable ℝ (energy p) := by unfold energy; fun_prop
  have hd (x : State) (_ : x ∈ admissible p) := (hdiff x).hasFDerivAt
  have hdec (x : State) (hx : x ∈ admissible p) :
      fderiv ℝ (energy p) x (field p x) ≤ 0 := by
    by_cases hx' : x = diseaseFree p
    · rw [hx', he, map_zero]
    exact (energy_strict p h hx hx').le
  constructor
  · intro ε hε
    -- On the compact part outside the ε-ball the energy has a strictly positive minimum.
    let A := admissible p ∩ {x | ε ≤ dist x (diseaseFree p)}
    by_cases ha : A.Nonempty
    · have hca : IsCompact A := (compact_admissible p).inter_right
        (isClosed_le continuous_const (continuous_id.dist continuous_const))
      obtain ⟨y, hy, hmin⟩ := hca.exists_isMinOn ha hdiff.continuous.continuousOn
      have hy' : y ≠ diseaseFree p := by
        intro hy'
        have := hy.2
        simp [hy', hε.not_ge] at this
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
        (hdiff.continuous.continuousAt (x := diseaseFree p)) _ (energy_pos p hy.1 hy')
      refine ⟨δ, hδ, fun u hu hu₀ hδu t ht => ?_⟩
      have hmem := stays_admissible p hu hu₀
      have hle := hu.lyapunov_le_of_nonpos hmem hd (fun _ _ => hdec) ht
      have hzero : energy p (diseaseFree p) = 0 := by simp [energy, diseaseFree]
      have hlt := hball hδu
      rw [hzero, Real.dist_eq, sub_zero] at hlt
      exact lt_of_not_ge fun hge => (not_lt.mpr (hmin (show u t ∈ A from ⟨hmem t ht, hge⟩)))
        (hle.trans_lt ((le_abs_self _).trans_lt hlt))
    · exact ⟨1, one_pos, fun u hu hu₀ _ t ht =>
        lt_of_not_ge fun hge => ha ⟨u t, stays_admissible p hu hu₀ t ht, hge⟩⟩
  · intro u hu hu₀
    obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (compact_admissible p) (lipschitz_field p).locallyLipschitzOn
    refine tendsto_of_lasalle (compact_admissible p) hL (forwardInvariant p) hu
      (stays_admissible p hu hu₀) hd hdec ?_
    intro x hx
    obtain ⟨hx', hz⟩ := largestForwardInvariantSubset_subset hx
    exact show x = diseaseFree p from by_contra fun hn => (energy_strict p h hx' hn).ne hz

/-- The disease-free equilibrium is globally asymptotically stable exactly at or below the
confidence-adjusted threshold. Above it, the endemic constant solution prevents attraction. -/
theorem stable_iff : GloballyAsymptoticallyStable p (diseaseFree p) ↔
    (1 - p.κ) * p.β / p.γ ≤ 1 := by
  rw [div_le_one p.hγ]
  refine ⟨fun h => ?_, stable_of_threshold p⟩
  by_contra! ht
  have hk : p.κ < 1 - p.γ / p.β := by
    rw [lt_sub_comm, div_lt_iff₀ p.hβ]
    exact ht
  obtain ⟨hx, he, hp, -⟩ := endemic_properties p hk
  have hu : IsIntegralCurveOn (fun _ => endemic p) (fun _ => field p) (Ici 0) := by
    intro t _
    simpa only [he] using (hasDerivWithinAt_const t (Ici 0) (endemic p))
  have heq : endemic p = diseaseFree p := tendsto_nhds_unique tendsto_const_nhds (h.2 _ hu hx)
  have := hp 1
  simp [heq, diseaseFree] at this

/-- In the SIRS model with positive rates and confidence `κ > 0`, the basic reproduction
number is `β / γ` and the effective number on the admissible simplex is bounded by
`(1 - V) β / γ`. The unique disease-free equilibrium has coverage `min 1 κ`. A positive
infected equilibrium exists exactly when `κ < 1 - γ / β`, equivalently `(1 - κ) β / γ > 1`.
It is then uniquely `endemic p`, strictly positive in every coordinate with `I / R = ω / γ`.
The disease-free point is globally asymptotically stable on this simplex exactly when
`(1 - κ) β / γ ≤ 1`.

Source: [C. H. Leung, M. E. Gibbs and P. E. Paré, *The impact of vaccine hesitancy on epidemic
spreading* (arXiv:2109.14000, Lemma 2.1, Propositions 1–3, Lemma 3.2 and
Theorem 1)][leung2021impact] (not read; unverified). -/
theorem equilibria_and_global_stability :
    reproductionNumber p 1 = p.β / p.γ ∧
    (∀ x ∈ admissible p, reproductionNumber p (x 0) ≤ (1 - x 3) * p.β / p.γ) ∧
    (∀ x, x ∈ admissible p ∧ field p x = 0 ∧ x 1 = 0 ↔ x = diseaseFree p) ∧
    (p.κ < 1 - p.γ / p.β ↔ 1 < (1 - p.κ) * p.β / p.γ) ∧
    (∀ x, x ∈ admissible p ∧ field p x = 0 ∧ 0 < x 1 ↔ p.κ < 1 - p.γ / p.β ∧ x = endemic p) ∧
    (p.κ < 1 - p.γ / p.β → (∀ i, 0 < endemic p i) ∧ endemic p 1 / endemic p 2 = p.ω / p.γ) ∧
    (GloballyAsymptoticallyStable p (diseaseFree p) ↔ (1 - p.κ) * p.β / p.γ ≤ 1) := by
  refine ⟨?_, ?_, diseaseFree_iff p, ?_, endemic_iff p,
    fun h => (endemic_properties p h).2.2, stable_iff p⟩
  · unfold reproductionNumber
    rw [mul_one, R0_smul_one_of_nonneg p.hβ.le p.hγ]
  · rintro x ⟨hs, hi, hr, -, hm, -⟩
    unfold reproductionNumber
    rw [R0_smul_one_of_nonneg (mul_nonneg p.hβ.le hs) p.hγ, mul_comm p.β]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) p.hβ.le) p.hγ.le
  · rw [lt_sub_comm, div_lt_iff₀ p.hβ, one_lt_div p.hγ]

end Domains.Biology.Epidemiology.VaccineConfidenceSIRS

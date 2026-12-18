/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ApproximateCoupling
import MathlibExt.Probability.ProbabilityMassFunction.DifferenceLemma

/-! # Maximal couplings of discrete laws -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.Probability.TotalVariationCoupling

variable {α : Type*}

private lemma residual_total (p q : PMF α) :
    (∑' x, (p x - q x)) + (∑' x, min (p x) (q x)) = 1 := by
  rw [← tsum_add, tsum_congr (fun _ ↦ tsub_add_min), p.tsum_coe]

private lemma joint_exists (p q : PMF α) :
    ∃ r : PMF (α × α), IsCoupling p q r ∧
      r.toOuterMeasure {z | z.1 ≠ z.2} ≤ ∑' x, (p x - q x) := by
  classical
  let a := fun x ↦ p x - q x
  let b := fun x ↦ q x - p x
  let c := fun x ↦ min (p x) (q x)
  let d := ∑' x, a x
  have hc : (∑' x, c x) ≠ ⊤ := ne_top_of_le_ne_top p.tsum_coe_ne_top
    (tsum_le_tsum fun x ↦ min_le_left (p x) (q x))
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top p.tsum_coe_ne_top (tsum_le_tsum fun _ ↦ tsub_le_self)
  have hb : ∑' x, b x = d := by
    apply (ENNReal.add_left_inj hc).mp
    calc
      _ = 1 := by simpa only [b, c, min_comm] using residual_total q p
      _ = _ := (residual_total p q).symm
  -- The residual product is normalized by its total mass, or vanishes identically if d = 0.
  have hcancel {v : ℝ≥0∞} (hv : v ≤ d) : v * d * d⁻¹ = v := by
    by_cases hz : d = 0
    · have hv0 : v = 0 := le_antisymm (hz ▸ hv) zero_le
      simp [hv0]
    · rw [mul_assoc, ENNReal.mul_inv_cancel hz hd, mul_one]
  let R (x y : α) := (if x = y then c x else 0) + a x * b y * d⁻¹
  have hrow (x) : ∑' y, R x y = p x := by
    simp only [R, tsum_add, tsum_ite_eq', ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hb,
      hcancel (le_tsum a x)]
    exact (add_comm _ _).trans tsub_add_min
  have hcol (y) : ∑' x, R x y = q y := by
    simp only [R, tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right]
    change c y + d * b y * d⁻¹ = q y
    have hby : b y ≤ d := hb ▸ le_tsum b y
    rw [mul_comm d, hcancel hby, add_comm]
    simpa only [c, b, min_comm] using (tsub_add_min (a := q y) (b := p y))
  let r : PMF (α × α) := ⟨fun z ↦ R z.1 z.2, by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [tsum_prod, tsum_congr hrow, p.tsum_coe]⟩
  have hrval (z : α × α) : r z = R z.1 z.2 := rfl
  refine ⟨r, ⟨PMF.ext fun x ↦ ?_, PMF.ext fun y ↦ ?_⟩, ?_⟩
  · rw [PMF.map_apply, tsum_prod']
    rw [tsum_eq_single x]
    · simpa only [ite_true, hrval] using hrow x
    · intro i hi; simp [Ne.symm hi]
  · rw [PMF.map_apply, tsum_prod', tsum_comm]
    rw [tsum_eq_single y]
    · simpa only [ite_true, hrval] using hcol y
    · intro j hj; simp [Ne.symm hj]
  · rw [r.toOuterMeasure_apply, tsum_prod']
    calc
      _ ≤ ∑' x, ∑' y, a x * b y * d⁻¹ := by
        apply tsum_le_tsum; intro x; apply tsum_le_tsum; intro y
        change ({z : α × α | z.1 ≠ z.2}.indicator (⇑r) (x, y)) ≤ a x * b y * d⁻¹
        by_cases h : x = y
        · simp [h]
        · rw [indicator_of_mem (show (x, y) ∈ {z : α × α | z.1 ≠ z.2} from h)]
          simp only [hrval, R, ite_eq_right h, zero_add, le_refl]
      _ = d := by
        apply tsum_congr; intro x
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hb, hcancel (le_tsum a x)]

private lemma event_bound {p q : PMF α} {r : PMF (α × α)} (hr : IsCoupling p q r) (s : Set α) :
    p.toOuterMeasure s ≤ q.toOuterMeasure s + r.toOuterMeasure {z | z.1 ≠ z.2} := by
  obtain ⟨rfl, rfl⟩ := hr
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_le_add_of_sdiff_eq
  ext ⟨x, y⟩
  by_cases h : x = y <;> simp [h]

private lemma attaining_event (p q : PMF α) :
    ∃ s, p.toOuterMeasure s = q.toOuterMeasure s + (∑' x, (p x - q x)) := by
  classical
  let s := {x | q x ≤ p x}
  refine ⟨s, ?_⟩
  rw [p.toOuterMeasure_apply, q.toOuterMeasure_apply, ← tsum_add]
  apply tsum_congr; intro x
  by_cases hx : q x ≤ p x
  · simp [s, hx, add_tsub_cancel_of_le hx]
  · simp [s, hx, tsub_eq_zero_of_le (le_of_not_ge hx)]

private lemma event_ne_top {β : Type*} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≠ ⊤ := by
  rw [p.toOuterMeasure_apply]; exact p.tsum_coe_indicator_ne_top s

/-- **Maximal couplings realize statistical distance.** For discrete probability laws $p,q$ on
an arbitrary set, the minimum disagreement probability of a coupling is
$\sum_x(p(x)-q(x))_+=\sup_S(p(S)-q(S))$. A coupling with disagreement at most $\varepsilon$
exists exactly when $p(S)\le q(S)+\varepsilon$ for every event $S$. On a finite set the minimum
is $\tfrac12\sum_x|p(x)-q(x)|$.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing
Times*, 2nd ed., [§§4.1–4.2, Propositions 4.2 and 4.7 and their proofs, pp. 48–52](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=64).
The book treats finite state spaces; the discrete laws here can have infinite support. -/
theorem maximal_discrete_coupling (p q : PMF α) :
    let d := ∑' x, (p x - q x)
    IsLeast {v | ∃ r : PMF (α × α), IsCoupling p q r ∧ r.toOuterMeasure {z | z.1 ≠ z.2} = v} d ∧
    d.toReal = ⨆ s : Set α, ((p.toOuterMeasure s).toReal - (q.toOuterMeasure s).toReal) ∧
    (∀ ε, CoupledWithin p q ε ↔ ∀ s, p.toOuterMeasure s ≤ q.toOuterMeasure s + ε) ∧
    (∀ [Fintype α], d.toReal =
      MarkovMixing.tvDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) := by
  classical
  intro d
  obtain ⟨s, hs⟩ := attaining_event p q
  obtain ⟨r, hr, hrd⟩ := joint_exists p q
  change p.toOuterMeasure s = q.toOuterMeasure s + d at hs
  have low {w : PMF (α × α)} (hw : IsCoupling p q w) : d ≤ w.toOuterMeasure {z | z.1 ≠ z.2} := by
    apply (ENNReal.add_le_add_iff_left (event_ne_top q s)).mp
    rw [← hs]; exact event_bound hw s
  have heq : r.toOuterMeasure {z | z.1 ≠ z.2} = d := le_antisymm hrd (low hr)
  have hd : d ≠ ⊤ := heq ▸ event_ne_top r _
  have upper (t : Set α) :
      (p.toOuterMeasure t).toReal - (q.toOuterMeasure t).toReal ≤ d.toReal := by
    have h := event_bound hr t
    rw [heq] at h
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨event_ne_top q t, hd⟩) h
    rw [ENNReal.toReal_add (event_ne_top q t) hd] at hh
    linarith
  refine ⟨⟨⟨r, hr, heq⟩, ?_⟩, le_antisymm ?_ (ciSup_le upper), ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact low hw
  · have h := le_ciSup (f := fun t ↦ (p.toOuterMeasure t).toReal - (q.toOuterMeasure t).toReal)
        ⟨d.toReal, by rintro _ ⟨t, rfl⟩; exact upper t⟩ s
    rwa [hs, ENNReal.toReal_add (event_ne_top q s) hd, add_sub_cancel_left] at h
  · intro ε; constructor
    · rintro ⟨w, hw, hε⟩ t; exact (event_bound hw t).trans (add_le_add le_rfl hε)
    · intro hall
      refine ⟨r, hr, heq.trans_le ((ENNReal.add_le_add_iff_left (event_ne_top q s)).mp ?_)⟩
      rw [← hs]; exact hall s
  · intro _
    let _ : MeasurableSpace α := ⊤
    obtain ⟨w, hw, hmin⟩ := exists_maximal_coupling p q
    apply le_antisymm
    · rw [← hmin, w.toMeasure_apply_eq_toOuterMeasure]
      exact ENNReal.toReal_mono (event_ne_top w _) (low hw)
    · have h := tvDist_le_prob_ne hr
      rwa [r.toMeasure_apply_eq_toOuterMeasure, heq] at h

end MathlibExt.Probability.TotalVariationCoupling

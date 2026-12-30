/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.DerivedSet
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivatives of entire functions vanishing on discrete sets (Erdős Problem 229)

Source: T. F. Bloom, Erdős Problems, Problem #229, https://www.erdosproblems.com/229 (status PROVED
(LEAN)). UnsolvedMath record UM-30006781 (`EP-229`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

We approximate on expanding disks by polynomials. To introduce an exterior zero at `a`, multiply
by a power of `1 - (X/a)^N W/W(a)`, where `W` vanishes to high order at the old interpolation
points. This factor is nearly one on the disk, preserves the old derivatives, and gives the new
zero any required multiplicity. An extra zero at each positive integer rules out polynomials,
since the value at the origin remains one.
-/

@[expose] public section

namespace MathlibExt.Analysis.EntireDerivativesVanishingOnSetsErdosProblem229Wanted

/-- Erdős Problem 229: for every sequence `(S_n)` of subsets of `ℂ` without finite limit points
there are a transcendental (non-polynomial) entire function `f` and integers `k_n ≥ 0` with
`f^{(k_n)} = 0` on `S_n` for every `n`. -/
def entireDerivativesVanishOnDiscreteSets : Prop :=
  ∀ S : ℕ → Set ℂ, (∀ n, derivedSet (S n) = ∅) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) ∧
      ∀ n, ∃ k : ℕ, ∀ z ∈ S n, iteratedDeriv k f z = 0

open Polynomial Filter Set Metric
open scoped Topology

private theorem finite_disk {s : Set ℂ} (hs : derivedSet s = ∅) (r : ℝ) :
    (s ∩ closedBall 0 r).Finite := by
  by_contra hi
  have hi' : (s ∩ closedBall 0 r).Infinite := hi
  obtain ⟨x, _, hx⟩ := hi'.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 r)
    inter_subset_right
  have hx' : x ∈ derivedSet s := hx.mono (Filter.principal_mono.mpr inter_subset_left)
  simp [hs] at hx'

-- A normalized high monomial is tiny on the disk but equals one at the exterior point.
private theorem exterior_cutoff (p W : ℂ[X]) (K : ℕ) {r : ℝ} {a : ℂ}
    (ha : r < ‖a‖) (hW : W.eval a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ[X], p ∣ q ∧ W ∣ q - p ∧ (X - C a) ^ K ∣ q ∧
      ∀ z : ℂ, ‖z‖ ≤ r → ‖q.eval z - p.eval z‖ ≤ ε := by
  rcases lt_or_ge r 0 with hr | hr
  · -- empty disk: the cutoff with exponent `N = 0` suffices
    let u := 1 - W * C (W.eval a)⁻¹
    have hvu : W ∣ u - 1 := ⟨-C (W.eval a)⁻¹, by dsimp [u]; ring⟩
    have hvpow : W ∣ u ^ K - 1 := hvu.trans (by simpa using sub_dvd_pow_sub_pow u 1 K)
    have hlin : X - C a ∣ u := dvd_iff_isRoot.mpr (by simp [IsRoot, u, hW])
    refine ⟨p * u ^ K, dvd_mul_right .., ?_,
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hlin K) p,
      fun z hz => absurd ((norm_nonneg z).trans hz) (not_le.mpr hr)⟩
    simpa only [mul_sub, mul_one] using dvd_mul_of_dvd_right hvpow p
  have ha₀ := hr.trans_lt ha
  have hane := norm_pos_iff.mp ha₀
  let v := W * C (W.eval a)⁻¹
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    p.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    v.continuous.continuousOn
  let L := max 1 M
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  have hc : ContinuousAt (fun u : ℂ => (1 - u) ^ K) 0 := by fun_prop
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (ε / L) (div_pos hε hL)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr ha₀.le) ((div_lt_one ha₀).2 ha)
  have ht' : Tendsto (fun n : ℕ => B * (r / ‖a‖) ^ n) atTop (𝓝 0) := by
    simpa using ht.const_mul B
  obtain ⟨N, hN⟩ := (ht'.eventually_lt_const hδ).exists
  let H := v * (X * C a⁻¹) ^ N
  let u := 1 - H
  have hHa : H.eval a = 1 := by simp [H, v, hW, hane]
  have hvu : W ∣ u - 1 := by
    refine ⟨-(C (W.eval a)⁻¹ * (X * C a⁻¹) ^ N), ?_⟩
    dsimp [u, H, v]
    ring
  have hvpow : W ∣ u ^ K - 1 := hvu.trans (by simpa using sub_dvd_pow_sub_pow u 1 K)
  have hlin : X - C a ∣ u := dvd_iff_isRoot.mpr (by simp [IsRoot, u, hHa])
  refine ⟨p * u ^ K, dvd_mul_right .., ?_, dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hlin K) p, ?_⟩
  · simpa only [mul_sub, mul_one] using dvd_mul_of_dvd_right hvpow p
  intro z hz
  have hz' : z ∈ closedBall (0 : ℂ) r := by simpa using hz
  have hHz : ‖H.eval z‖ < δ := calc
    ‖H.eval z‖ = ‖v.eval z‖ * (‖z‖ / ‖a‖) ^ N := by
      simp only [H, eval_mul, eval_pow, eval_X, eval_C, norm_mul, norm_pow, norm_inv,
        div_eq_mul_inv]
    _ ≤ B * (r / ‖a‖) ^ N := by
      exact mul_le_mul (hB z hz') (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hz (norm_nonneg _)) N) (by positivity)
        ((norm_nonneg _).trans (hB z hz'))
    _ < δ := hN
  have hnear : ‖(1 - H.eval z) ^ K - 1‖ ≤ ε / L := by
    simpa [dist_eq_norm] using (hd (show dist (H.eval z) 0 < δ by simpa using hHz)).le
  calc
    _ = ‖p.eval z‖ * ‖(1 - H.eval z) ^ K - 1‖ := by
      rw [← norm_mul, mul_sub, mul_one]; simp [u]
    _ ≤ L * (ε / L) := mul_le_mul ((hM z hz').trans (le_max_right ..)) hnear (norm_nonneg _) hL.le
    _ = ε := by field_simp [hL.ne']

private theorem exterior_cutoffs (W : ℂ[X]) (K : ℕ) {r : ℝ} (B : Finset ℂ)
    (hext : ∀ a ∈ B, r < ‖a‖ ∧ W.eval a ≠ 0) (p : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ[X], p ∣ q ∧ W ∣ q - p ∧ (∀ a ∈ B, (X - C a) ^ K ∣ q) ∧
      ∀ z : ℂ, ‖z‖ ≤ r → ‖q.eval z - p.eval z‖ ≤ ε := by
  classical
  induction B using Finset.induction_on generalizing p ε with
  | empty => exact ⟨p, dvd_rfl, by simp, by simp, fun _ _ => by simpa using hε.le⟩
  | @insert a B ha ih =>
    have ha' := hext a (Finset.mem_insert_self ..)
    obtain ⟨t, hpt, hWt, htB, ht⟩ := ih (fun b hb => hext b (Finset.mem_insert_of_mem hb)) p
      (half_pos hε)
    obtain ⟨q, htq, hWq, hqa, hq⟩ := exterior_cutoff t W K ha'.1 ha'.2 (half_pos hε)
    refine ⟨q, hpt.trans htq, ?_, ?_, ?_⟩
    · simpa only [sub_add_sub_cancel] using dvd_add hWq hWt
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hqa
      · exact (htB b hb).trans htq
    · intro z hz
      have := norm_add_le (q.eval z - t.eval z) (t.eval z - p.eval z)
      rw [sub_add_sub_cancel] at this
      linarith [hq z hz, ht z hz]

private structure Step (S : ℕ → Set ℂ) (n : ℕ) (p q : ℂ[X]) : Prop where
  divides : p ∣ q
  origin : q.eval 0 = p.eval 0
  root : q.eval ((n + 1 : ℕ) : ℂ) = 0
  small : ∀ z : ℂ, ‖z‖ ≤ n → ‖q.eval z - p.eval z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)
  old : ∀ j ≤ n, ∀ z ∈ S j, ‖z‖ ≤ n → (X - C z) ^ (p.natDegree + 2) ∣ q - p
  fresh : ∀ j ≤ n, ∀ z ∈ S j, (n : ℝ) < ‖z‖ → ‖z‖ ≤ (n : ℝ) + 1 →
    (X - C z) ^ (p.natDegree + 2) ∣ q

private theorem step_exists (S : ℕ → Set ℂ) (hS : ∀ j, derivedSet (S j) = ∅) (n : ℕ)
    (p : ℂ[X]) : ∃ q, Step S n p q := by
  classical
  let F := (Finset.range (n + 1)).biUnion fun j => (finite_disk (hS j) (n + 1)).toFinset
  have inF {j : ℕ} (hj : j ≤ n) {z : ℂ} (hz : z ∈ S j) (hd : ‖z‖ ≤ (n : ℝ) + 1) : z ∈ F := by
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hz, by simpa using hd⟩
  let A := insert 0 (F.filter fun z => ‖z‖ ≤ (n : ℝ))
  let b : ℂ := ((n + 1 : ℕ) : ℂ)
  let B := insert b (F.filter fun z => (n : ℝ) < ‖z‖)
  let K := p.natDegree + 2
  let W : ℂ[X] := ∏ w ∈ A, (X - C w) ^ K
  have hb : (n : ℝ) < ‖b‖ := by
    rw [show b = ((n + 1 : ℕ) : ℂ) from rfl, Complex.norm_natCast]
    exact_mod_cast Nat.lt_succ_self n
  have hin {w : ℂ} (hw : w ∈ A) : ‖w‖ ≤ n := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp
    · exact (Finset.mem_filter.mp hw).2
  have hout {w : ℂ} (hw : w ∈ B) : (n : ℝ) < ‖w‖ := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hb
    · exact (Finset.mem_filter.mp hw).2
  have hdvd {w : ℂ} (hw : w ∈ A) : (X - C w) ^ K ∣ W := Finset.dvd_prod_of_mem _ hw
  have hnz {a : ℂ} (ha : a ∈ B) : W.eval a ≠ 0 := by
    simp only [W, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ (sub_ne_zero.mpr fun he =>
      (hout ha).not_ge (he ▸ hin hw))
  obtain ⟨q, hpq, hW, hB, hsmall⟩ := exterior_cutoffs W K B
    (fun a ha => ⟨hout ha, hnz ha⟩) p (show 0 < (1 / 2 : ℝ) ^ (n + 1) by positivity)
  have firstRoot {a : ℂ} {q : ℂ[X]} (h : (X - C a) ^ K ∣ q) : q.eval a = 0 :=
    dvd_iff_isRoot.mp ((dvd_pow_self _ (show K ≠ 0 by dsimp [K]; omega)).trans h)
  refine ⟨q, hpq, ?_, firstRoot (hB b (Finset.mem_insert_self ..)), hsmall, ?_, ?_⟩
  · have h := firstRoot ((hdvd (Finset.mem_insert_self (0 : ℂ) _)).trans hW)
    simpa only [eval_sub, sub_eq_zero] using h
  · intro j hj z hz hd
    have hzA : z ∈ A := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨inF hj hz (by linarith), hd⟩)
    exact (hdvd hzA).trans hW
  · intro j hj z hz hlo hhi
    exact hB z (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨inF hj hz hhi, hlo⟩))

private theorem jet_zero (a : ℂ) (k : ℕ) (p : ℂ[X]) (h : (X - C a) ^ (k + 1) ∣ p) :
    (derivative^[k] p).eval a = 0 := by
  induction k generalizing p with
  | zero => exact dvd_iff_isRoot.mp (by simpa using h)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    obtain ⟨t, rfl⟩ := h
    rw [derivative_mul, derivative_pow]
    apply dvd_add
    · apply dvd_mul_of_dvd_left
      simp only [Nat.add_sub_cancel, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
      exact dvd_mul_left ..
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private theorem poly_limit (p : ℕ → ℂ[X])
    (h : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ n →
      ‖(p (n + 1)).eval z - (p n).eval z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformlyOn (fun n => (p n).eval) f atTop univ := by
  let b (n : ℕ) := (1 / 2 : ℝ) ^ n
  have step (n : ℕ) : b n = b (n + 1) + b (n + 1) := by dsimp [b]; rw [pow_succ]; ring
  have bound {z : ℂ} {n m : ℕ} (hn : ‖z‖ ≤ n) (hm : n ≤ m) :
      dist ((p m).eval z) ((p n).eval z) ≤ b n - b m := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hz := hn.trans (Nat.cast_le.mpr hm)
      have hd : dist ((p (m + 1)).eval z) ((p m).eval z) ≤ b (m + 1) := by
        simpa only [dist_eq_norm, b] using h m z hz
      linarith [dist_triangle ((p (m + 1)).eval z) ((p m).eval z) ((p n).eval z), step m]
  have small (r ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, r < n ∧ b n < ε :=
    ((tendsto_natCast_atTop_atTop.eventually_gt_atTop r).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).eventually_lt_const hε)).exists
  have hb (m : ℕ) : 0 ≤ b m := by dsimp [b]; positivity
  have cauchy (z : ℂ) : CauchySeq (fun n => (p n).eval z) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn, hεn⟩ := small ‖z‖ ε hε
    exact ⟨n, fun m hm => (bound hn.le hm).trans_lt (by linarith [hb m])⟩
  choose f hf using fun z => cauchySeq_tendsto_of_complete (cauchy z)
  have lim {n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ n) : dist (f z) ((p n).eval z) ≤ b n := by
    apply le_of_tendsto ((hf z).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (bound hz hm).trans (sub_le_self _ (hb m))
  refine ⟨f, TendstoLocallyUniformly.tendstoLocallyUniformlyOn ?_⟩
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x => ?_
  obtain ⟨n, hn, hεn⟩ := small ‖x‖ (ε / 2) (half_pos hε)
  refine ⟨ball (0 : ℂ) n, isOpen_ball.mem_nhds (by simpa using hn), ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm z hz
  have hz' : ‖z‖ ≤ n := by simpa using (ball_subset_closedBall hz : z ∈ closedBall 0 n)
  linarith [dist_triangle_right (f z) ((p m).eval z) ((p n).eval z), lim hz', bound hz' hm, hb m]

private theorem jet_limit (p : ℕ → ℂ[X]) {f : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn (fun n => (p n).eval) f atTop univ) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => (derivative^[k] (p n)).eval)
      (iteratedDeriv k f) atTop univ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hd := ih.deriv (.of_forall fun n => (derivative^[k] (p n)).differentiableOn) isOpen_univ
    have d (q : ℂ[X]) : deriv q.eval = q.derivative.eval := by
      funext z
      rw [Polynomial.deriv]
    simpa only [Function.comp_def, iteratedDeriv_succ, Function.iterate_succ_apply', d] using hd

/--
Resolved true: Barth and Schneider (Theorem 1) proved that for any sequence `(S_k)` of subsets of
`ℂ` without finite limit points there are positive integers `n_k` and a transcendental entire
function `f` with `f^{(n_k)}(z) = 0` for `z ∈ S_k`; erdosproblems.com/229 lists the problem as
proved. Source: T. F. Bloom, Erdős Problems, Problem #229, https://www.erdosproblems.com/229 (status
PROVED (LEAN)); resolution: K. F. Barth and W. J. Schneider, On a problem of Erdős concerning the
zeros of the derivatives of an entire function, Proc. Amer. Math. Soc. 32 (1972), 229-232, Theorem
1: for any sequence of sets without finite limit points there are positive integers n_k and a
transcendental entire f with f^{(n_k)} = 0 on S_k,
https://doi.org/10.1090/S0002-9939-1972-0293089-7.
-/
public theorem entireDerivativesVanishOnDiscreteSets_holds :
    entireDerivativesVanishOnDiscreteSets := by
  classical
  intro S hS
  let p : ℕ → ℂ[X] := Nat.rec 1 fun n q => (step_exists S hS n q).choose
  have h (n : ℕ) : Step S n (p n) (p (n + 1)) := (step_exists S hS n (p n)).choose_spec
  have hor (n : ℕ) : (p n).eval 0 = 1 := by
    induction n with
    | zero => simp [p]
    | succ n ih => exact (h n).origin.trans ih
  have hp (n : ℕ) : p n ≠ 0 := fun he => by simpa [he] using hor n
  have deg : Monotone fun n => (p n).natDegree :=
    monotone_nat_of_le_succ fun n => natDegree_le_of_dvd (h n).divides (hp (n + 1))
  obtain ⟨f, hf⟩ := poly_limit p fun n => (h n).small
  refine ⟨f, differentiableOn_univ.mp (hf.differentiableOn (.of_forall fun n =>
    (p n).differentiableOn) isOpen_univ), ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have vf : v ≠ 0 := by
      intro he
      have ht := hf.tendsto_at (Set.mem_univ (0 : ℂ))
      have hv0 : f 0 = 1 := tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hor n).symm)
      simp [he, hv 0] at hv0
    apply (finite_setOfPred_isRoot vf).not_infinite
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ))
    · intro n m he
      exact Nat.succ.inj (Nat.cast_injective he)
    · intro n
      let z : ℂ := ((n + 1 : ℕ) : ℂ)
      have hr (m : ℕ) (hm : n + 1 ≤ m) : (p m).eval z = 0 := by
        induction m, hm using Nat.le_induction with
        | base => exact (h n).root
        | succ m _ ih =>
          obtain ⟨u, hu⟩ := (h m).divides
          simp [hu, ih]
      change v.eval z = 0
      rw [← hv]
      apply tendsto_nhds_unique (hf.tendsto_at (Set.mem_univ z))
      exact tendsto_const_nhds.congr' <|
        (eventually_ge_atTop (n + 1)).mono fun m hm => (hr m hm).symm
  · intro j
    let k := (p j).natDegree + 1
    refine ⟨k, fun z hz => ?_⟩
    have zero_jet (m : ℕ) (hm : j ≤ m) (hd : ‖z‖ ≤ m) : (derivative^[k] (p m)).eval z = 0 := by
      induction m, hm using Nat.le_induction with
      | base => rw [iterate_derivative_eq_zero (Nat.lt_succ_self _), eval_zero]
      | succ m hm ih =>
        have he : k + 1 ≤ (p m).natDegree + 2 := Nat.add_le_add_right (deg hm) 2
        by_cases hzm : ‖z‖ ≤ m
        · have hdiff := jet_zero z k _ ((pow_dvd_pow _ he).trans ((h m).old j hm z hz hzm))
          rw [iterate_derivative_sub, eval_sub, ih hzm, sub_zero] at hdiff
          exact hdiff
        · exact jet_zero z k _ ((pow_dvd_pow _ he).trans
            ((h m).fresh j hm z hz (lt_of_not_ge hzm) (by simpa using hd)))
    apply tendsto_nhds_unique ((jet_limit p hf k).tendsto_at (Set.mem_univ z))
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop j).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z‖) |>.mono fun m hm =>
        (zero_jet m hm.1 hm.2).symm)

end MathlibExt.Analysis.EntireDerivativesVanishingOnSetsErdosProblem229Wanted

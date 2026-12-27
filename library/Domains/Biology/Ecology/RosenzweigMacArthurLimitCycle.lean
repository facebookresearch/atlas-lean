/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.RosenzweigMacArthur
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Domains.Biology.Epidemiology.SIRExistence
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.BoundedFlow
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.SmoothDependence
import MathlibExt.Analysis.ODE.ThresholdBarrier
import MathlibExt.Dynamics.PoincareBendixson

/-!
# The Rosenzweig–MacArthur model above the enrichment threshold

With all parameters positive, `D₀ < m`, and `a + 2λ < K`, the positive coexistence equilibrium
is Lyapunov unstable, and the positive quadrant contains a unique nonconstant periodic orbit
that attracts positive solutions starting sufficiently close to it.

## References

* [K.-S. Cheng, *Uniqueness of a Limit Cycle for a Predator-Prey System* (§2, Lemma 2;
  §3, Theorem 1, equations (21)–(33))][cheng1981uniqueness]
-/

namespace WantedExt.Biology.Ecology.RosenzweigMacArthurWanted.Params

open Domains.Biology.Ecology.RosenzweigMacArthur (Params)
open MathlibExt.Biology.Epidemiology.SEIRVital (volterra hasDerivAt_volterra)
open Set

private noncomputable def energy (p : Params) (q : ℝ × ℝ) : ℝ :=
  p.a / (p.a + p.lam) * volterra p.lam q.1 + volterra p.coexistenceEq.2 q.2 / p.y

private theorem energy_deriv {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hlK : p.lam < p.K) (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 < (z t).1) (hx : 0 < (z t).2) :
    HasDerivAt (fun s => energy p (z s))
      (p.a * p.γ / ((p.a + p.lam) * p.K * (p.a + (z t).1)) *
        ((z t).1 - p.lam) ^ 2 * (p.K - p.a - p.lam - (z t).1)) t := by
  have hl := p.lam_pos hm
  have he := p.coexistenceEq_snd_pos hm hlK
  have h₁ := ((hasDerivAt_volterra hl.ne' hS.ne').comp t (hz.hasDerivAt_fst ht)).const_mul
    (p.a / (p.a + p.lam))
  have h₂ := ((hasDerivAt_volterra he.ne' hx.ne').comp t (hz.hasDerivAt_snd ht)).div_const p.y
  apply (h₁.add h₂).congr_deriv
  rw [p.rate_sub_eq hm (add_pos p.a_pos hS)]
  change _ + (1 - (p.γ * p.y / p.m * (1 - p.lam / p.K) * (p.a + p.lam)) / _) * _ / _ = _
  field_simp [hS.ne', hx.ne', (add_pos p.a_pos hl).ne', (add_pos p.a_pos hS).ne',
    p.y_pos.ne', p.K_pos.ne', p.m_pos.ne']
  ring

-- A monotone periodic observable is constant. Applied to the energy, this forces prey on a cycle
-- to reach the far side of the reflected break-even density.
private theorem eq_initial_of_monotone_return {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : ∀ t, 0 ≤ t → f (t + T) = f t) (hmono : MonotoneOn f (Ici 0))
    {s : ℝ} (hs : 0 ≤ s) : f s = f 0 := by
  have returns (n : ℕ) : f (n * T) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => simpa [Nat.cast_succ, add_mul, hper _ (mul_nonneg n.cast_nonneg hT.le)] using ih
  obtain ⟨n, hn⟩ := exists_nat_ge (s / T)
  have hsT : s ≤ n * T := (div_le_iff₀ hT).mp hn
  exact le_antisymm ((hmono hs (hs.trans hsT) hsT).trans_eq (returns n)) (hmono le_rfl hs hs)

private theorem deriv_zero_of_constant_forward {f : ℝ → ℝ} {t v : ℝ} (ht : 0 ≤ t)
    (h : HasDerivAt f v t) (hc : ∀ s, 0 ≤ s → f s = f 0) : v = 0 := by
  have hz : HasDerivWithinAt f 0 (Ici 0) t :=
    (hasDerivWithinAt_const t (Ici 0) (f 0)).congr hc (hc t ht)
  exact (h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
    (hz.derivWithin (uniqueDiffOn_Ici 0 t ht))

private theorem constant_of_prey_constant {p : Params} {z : ℝ → ℝ × ℝ} (hz : p.IsSolution z)
    (hS₀ : 0 < (z 0).1) (hS : ∀ t, 0 ≤ t → (z t).1 = (z 0).1) :
    ∀ t, 0 ≤ t → z t = z 0 := by
  intro t ht
  have h₁ := deriv_zero_of_constant_forward ht (hz.hasDerivAt_fst ht) hS
  have h₀ := deriv_zero_of_constant_forward le_rfl (hz.hasDerivAt_fst le_rfl) hS
  rw [hS t ht] at h₁
  apply Prod.ext (hS t ht)
  have hcoef : 0 < p.m / p.y * (z 0).1 / (p.a + (z 0).1) :=
    div_pos (mul_pos (div_pos p.m_pos p.y_pos) hS₀) (add_pos p.a_pos hS₀)
  apply (mul_left_cancel₀ hcoef.ne' : _ * (z t).2 = _ * (z 0).2 → _)
  linear_combination h₀ - h₁

private theorem periodic_prey_exceeds_reflection {p : Params} {z : ℝ → ℝ × ℝ} {T : ℝ}
    (hm : p.D₀ < p.m) (hlK : p.lam < p.K) (hz : p.IsSolution z) (hS₀ : 0 < (z 0).1)
    (hx₀ : 0 < (z 0).2) (hT : 0 < T) (hper : ∀ t, 0 ≤ t → z (t + T) = z t)
    (hn : ∃ t, 0 ≤ t ∧ z t ≠ z 0) : ∃ t, 0 ≤ t ∧ p.K - p.a - p.lam < (z t).1 := by
  by_contra! hb
  let S (t : ℝ) := (z t).1
  let b := p.K - p.a - p.lam
  let k (t : ℝ) := p.a * p.γ / ((p.a + p.lam) * p.K * (p.a + S t))
  let E (t : ℝ) := energy p (z t)
  have hk (t : ℝ) (ht : 0 ≤ t) : 0 < k t :=
    div_pos (mul_pos p.a_pos p.γ_pos) (mul_pos (mul_pos (add_pos p.a_pos (p.lam_pos hm))
      p.K_pos) (add_pos p.a_pos (hz.fst_pos hS₀ ht)))
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E (k t * (S t - p.lam) ^ 2 * (b - S t)) t :=
    energy_deriv hm hlK hz ht (hz.fst_pos hS₀ ht) (hz.snd_pos hS₀ hx₀ ht)
  have hmono : MonotoneOn E (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht =>
      mul_nonneg (mul_nonneg (hk t (interior_subset ht)).le (sq_nonneg _))
        (sub_nonneg.mpr (hb t (interior_subset ht)))
  have hc (t : ℝ) (ht : 0 ≤ t) : E t = E 0 := eq_initial_of_monotone_return hT
    (fun s hs => congrArg (energy p) (hper s hs)) hmono ht
  have hsub : S '' Ici 0 ⊆ ({p.lam, b} : Set ℝ) := by
    rintro _ ⟨t, ht, rfl⟩
    have hzero := deriv_zero_of_constant_forward ht (hd t ht) hc
    rcases mul_eq_zero.mp hzero with hh | hh
    · exact Or.inl (sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
        ((mul_eq_zero.mp hh).resolve_left (hk t ht).ne')))
    · exact Or.inr (sub_eq_zero.mp hh).symm
  have hconn : IsPreconnected (S '' Ici 0) := isPreconnected_Ici.image S hz.continuousOn_fst
  have hsingle := hconn.isDiscrete_iff_subsingleton.mp
    ((((finite_singleton b).insert p.lam).subset hsub).isDiscrete)
  obtain ⟨t, ht, hne⟩ := hn
  exact hne (constant_of_prey_constant hz hS₀ (fun s hs => hsingle
    (mem_image_of_mem S hs) (mem_image_of_mem S (show (0 : ℝ) ∈ Ici 0 from le_rfl))) t ht)

open MathlibExt.Analysis.ODE

-- Global forward solutions: rescale biomass into the solid simplex and verify the boundary
-- inequalities.
private noncomputable def scaledField (p : Params) (M : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let q := p.m * (M * w 0) / (p.a + M * w 0)
  ![p.γ * w 0 * (1 - M * w 0 / p.K) - w 1 * q, w 1 * (q - p.D₀)]

private theorem scaled_extend (p : Params) {M : ℝ} (hM : 0 < M) :
    ∃ G : (Fin 2 → ℝ) → Fin 2 → ℝ, LocallyLipschitz G ∧
      EqOn (scaledField p M) G (solidSimplex (Fin 2)) := by
  let B := Icc (0 : Fin 2 → ℝ) 1
  have hB {w : Fin 2 → ℝ} (hw : w ∈ B) : p.a + M * w 0 ≠ 0 :=
    (add_pos_of_pos_of_nonneg p.a_pos (mul_nonneg hM.le (hw.1 0))).ne'
  have hF : ContDiffOn ℝ 1 (scaledField p M) B := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · simp only [scaledField, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
      fun_prop (disch := first | exact hB ‹_› | exact p.K_pos.ne')
    · simp only [scaledField, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop (disch := exact hB ‹_›)
  obtain ⟨K, hK⟩ := hF.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  obtain ⟨G, hG, hEq⟩ := hK.extend_pi
  refine ⟨G, hG.locallyLipschitz, fun w hw => hEq (show w ∈ B from ⟨hw.1, fun i => ?_⟩)⟩
  exact (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans hw.2

private theorem scaled_inward (p : Params) {M : ℝ} (hM : 0 < M)
    (hB : p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀) ≤ M)
    (w : Fin 2 → ℝ) : (∀ i, w i = 0 → 0 ≤ scaledField p M w i) ∧
      (∑ i, w i = 1 → ∑ i, scaledField p M w i ≤ 0) := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all [scaledField]
  · simp only [Fin.sum_univ_two]
    intro hw
    have hK := p.K_pos
    have hγ := p.γ_pos
    have hD := p.D₀_pos
    have h₁ := (div_le_iff₀ (by positivity)).mp hB
    have hmain : p.γ * w 0 * (1 - M * w 0 / p.K) - w 1 * p.D₀ ≤ 0 := by
      apply nonpos_of_mul_nonpos_left (b := 4 * p.γ * M * p.K) _ (by positivity)
      rw [show w 1 = 1 - w 0 by linarith]
      have hid : (p.γ * w 0 * (1 - M * w 0 / p.K) - (1 - w 0) * p.D₀) *
          (4 * p.γ * M * p.K) = p.K * (p.K * (p.γ + p.D₀) ^ 2 - M * (4 * p.γ * p.D₀)) -
          (2 * p.γ * M * w 0 - p.K * (p.γ + p.D₀)) ^ 2 := by field_simp; ring
      rw [hid]
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr h₁)).trans
        (sq_nonneg _))
    simpa [scaledField, mul_sub] using hmain

private theorem exists_solution (p : Params) {q : ℝ × ℝ} (hS : 0 < q.1) (hx : 0 < q.2) :
    ∃ z, z 0 = q ∧ p.IsSolution z := by
  let B := p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀)
  let M := max (q.1 + q.2 / p.y) B
  have hy := p.y_pos
  have hqM : q.1 + q.2 / p.y ≤ M := le_max_left ..
  have hM : 0 < M := (add_pos hS (div_pos hx hy)).trans_le hqM
  let w₀ : Fin 2 → ℝ := ![q.1 / M, q.2 / p.y / M]
  have hw₀ : w₀ ∈ solidSimplex (Fin 2) := by
    constructor
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, w₀]
        positivity
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, w₀]
        positivity
    · simpa [w₀, Fin.sum_univ_two, ← add_div] using (div_le_one hM).mpr hqM
  obtain ⟨G, hG, he⟩ := scaled_extend p hM
  obtain ⟨x, hx₀, hflow⟩ := exists_forward_solution_solidSimplex hG (fun w hw => by
    rw [← he hw]
    exact scaled_inward p hM (le_max_right ..) w) 0 hw₀
  refine ⟨fun t => (M * x t 0, (p.y * M) * x t 1), ?_, fun t ht => ?_⟩
  · change (M * x 0 0, p.y * M * x 0 1) = q
    rw [hx₀]
    ext <;> simp [w₀] <;> field_simp
  · obtain ⟨hw, hd⟩ := hflow t ht
    rw [← he hw] at hd
    have h := ((hasDerivAt_pi.mp hd 0).const_mul M).prodMk
      ((hasDerivAt_pi.mp hd 1).const_mul (p.y * M))
    apply h.congr_deriv
    have ha : p.a + M * x t 0 ≠ 0 :=
      (add_pos_of_pos_of_nonneg p.a_pos (mul_nonneg hM.le (hw.1 0))).ne'
    ext <;> simp [scaledField, Domains.Biology.Ecology.RosenzweigMacArthur.Params.field] <;>
      field_simp

private noncomputable def preyCoeff (p : Params) (q : ℝ × ℝ) : ℝ :=
  p.γ * q.1 * (p.K - p.a - p.lam - q.1) / (p.K * (p.a + q.1))

private noncomputable def lossCoeff (p : Params) (q : ℝ × ℝ) : ℝ :=
  p.m / p.y * q.1 / (p.a + q.1)

private noncomputable def gainCoeff (p : Params) (q : ℝ × ℝ) : ℝ :=
  q.2 * p.m * p.a / ((p.a + q.1) * (p.a + p.lam))

private theorem field_eq (p : Params) {q : ℝ × ℝ} (hm : p.D₀ < p.m) (hq : 0 < p.a + q.1) :
    p.field q = (preyCoeff p q * (q.1 - p.lam) - lossCoeff p q * (q.2 - p.coexistenceEq.2),
      gainCoeff p q * (q.1 - p.lam)) := by
  unfold Domains.Biology.Ecology.RosenzweigMacArthur.Params.field
  rw [p.rate_sub_eq hm hq]
  apply Prod.ext
  · simp only [preyCoeff, lossCoeff,
      Domains.Biology.Ecology.RosenzweigMacArthur.Params.coexistenceEq]
    field_simp [p.K_pos.ne', p.y_pos.ne', p.m_pos.ne', hq.ne']
    ring
  · dsimp [gainCoeff]
    ring

open Filter Topology Metric

-- The mixed term in this local quadratic controls the predator displacement even on the line
-- where the prey equals its equilibrium value.
private def quad (η d u v : ℝ) := u ^ 2 - η * u * v + d * v ^ 2
private def slope (A B C η d u v : ℝ) :=
  (2 * A - η * C) * u ^ 2 + (2 * d * C - 2 * B - η * A) * u * v + η * B * v ^ 2

private theorem hasDerivAt_quad {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t) (hS : 0 < (z t).1) (η d : ℝ) :
    HasDerivAt (fun s => quad η d ((z s).1 - p.lam) ((z s).2 - p.coexistenceEq.2))
      (slope (preyCoeff p (z t)) (lossCoeff p (z t)) (gainCoeff p (z t)) η d
        ((z t).1 - p.lam) ((z t).2 - p.coexistenceEq.2)) t := by
  have hd := hz t ht
  rw [field_eq p hm (add_pos p.a_pos hS)] at hd
  have hu := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hd).sub_const p.lam
  have hv := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hd).sub_const
    p.coexistenceEq.2
  apply (((hu.pow 2).sub ((hu.const_mul η).mul hv)).add ((hv.pow 2).const_mul d)).congr_deriv
  simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', slope]
  ring

private theorem slope_lower {A B C η d k : ℝ} (h₁ : 2 * k < 2 * A - η * C)
    (h₂ : |2 * d * C - 2 * B - η * A| < k) (h₃ : 2 * k < η * B) (u v : ℝ) :
    k * (u ^ 2 + v ^ 2) ≤ slope A B C η d u v := by
  let H := 2 * d * C - 2 * B - η * A
  have hk : 0 ≤ k := (abs_nonneg _).trans h₂.le
  have hl : -(k * (u ^ 2 + v ^ 2)) ≤ H * u * v := by
    have hsq : |u * v| ≤ u ^ 2 + v ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg (u - v),
        sq_nonneg u, sq_nonneg v]
    have h := mul_le_mul h₂.le hsq (abs_nonneg _) hk
    rw [← abs_mul, ← mul_assoc] at h
    exact (abs_le.mp h).1
  unfold slope
  nlinarith [mul_le_mul_of_nonneg_right h₁.le (sq_nonneg u),
    mul_le_mul_of_nonneg_right h₃.le (sq_nonneg v), show H = _ from rfl]

private theorem near_source {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) :
    ∃ η d k : ℝ, 0 < η ∧ 0 < d ∧ 0 < k ∧
      ∀ᶠ q in 𝓝 p.coexistenceEq, ∀ u v, k * (u ^ 2 + v ^ 2) ≤
        slope (preyCoeff p q) (lossCoeff p q) (gainCoeff p q) η d u v := by
  let e := p.coexistenceEq
  let A := preyCoeff p
  let B := lossCoeff p
  let C := gainCoeff p
  have hl := p.lam_pos hm
  have hx := p.coexistenceEq_snd_pos hm (by linarith [p.a_pos])
  have ha := add_pos p.a_pos hl
  have hA : 0 < A e :=
    div_pos (mul_pos (mul_pos p.γ_pos hl) (by change 0 < _ - _ - _ - p.lam; linarith))
    (mul_pos p.K_pos ha)
  have hB : 0 < B e := div_pos (mul_pos (div_pos p.m_pos p.y_pos) hl) ha
  have hC : 0 < C e := div_pos (mul_pos (mul_pos hx p.m_pos) p.a_pos) (mul_pos ha ha)
  let η := A e / C e
  let d := (2 * B e + η * A e) / (2 * C e)
  have hη : 0 < η := div_pos hA hC
  have hd : 0 < d := div_pos (add_pos (mul_pos two_pos hB) (mul_pos hη hA)) (mul_pos two_pos hC)
  let k := min (A e) (η * B e) / 4
  have hmin : 0 < min (A e) (η * B e) := lt_min hA (mul_pos hη hB)
  have hk : 0 < k := div_pos hmin (by norm_num)
  have h₁ : 2 * k < 2 * A e - η * C e := by
    rw [show η * C e = A e by dsimp [η]; field_simp]
    dsimp only [k]; linarith [min_le_left (A e) (η * B e)]
  have h₂ : |2 * d * C e - 2 * B e - η * A e| < k := by
    rw [show 2 * d * C e - 2 * B e - η * A e = 0 by dsimp [d]; field_simp; ring, abs_zero]
    exact hk
  have h₃ : 2 * k < η * B e := by dsimp only [k]; linarith [min_le_right (A e) (η * B e)]
  have hca : ContinuousAt A e := by
    unfold A preyCoeff; fun_prop (disch := exact (mul_pos p.K_pos ha).ne')
  have hcb : ContinuousAt B e := by unfold B lossCoeff; fun_prop (disch := exact ha.ne')
  have hcc : ContinuousAt C e := by
    unfold C gainCoeff; fun_prop (disch := exact (mul_pos ha ha).ne')
  refine ⟨η, d, k, hη, hd, hk, ?_⟩
  filter_upwards [((hca.const_mul 2).sub (hcc.const_mul η)).tendsto.eventually_const_lt h₁,
    (((hcc.const_mul (2 * d)).sub (hcb.const_mul 2)).sub
      (hca.const_mul η)).abs.tendsto.eventually_lt_const h₂,
    (hcb.const_mul η).tendsto.eventually_const_lt h₃] with q hq₁ hq₂ hq₃
  exact slope_lower hq₁ hq₂ hq₃

private theorem quad_upper {η d : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ d) (u v : ℝ) :
    quad η d u v ≤ (1 + η + d) * (u ^ 2 + v ^ 2) := by
  have h : - (u * v) ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]
  unfold quad
  nlinarith [mul_le_mul_of_nonneg_left h hη, mul_nonneg hd (sq_nonneg u), sq_nonneg v]

private theorem escape {p : Params} (hm : p.D₀ < p.m) (η d k R : ℝ)
    (hη : 0 < η) (hd : 0 < d) (hk : 0 < k)
    (hg : ∀ q ∈ ball p.coexistenceEq R, ∀ u v, k * (u ^ 2 + v ^ 2) ≤
      slope (preyCoeff p q) (lossCoeff p q) (gainCoeff p q) η d u v)
    {z : ℝ → ℝ × ℝ} (hz : p.IsSolution z) (hS : 0 < (z 0).1)
    (h₀ : 0 < quad η d ((z 0).1 - p.lam) ((z 0).2 - p.coexistenceEq.2)) :
    ∃ t : ℝ, 0 ≤ t ∧ R ≤ dist (z t) p.coexistenceEq := by
  by_contra! hball
  let Q (q : ℝ × ℝ) := quad η d (q.1 - p.lam) (q.2 - p.coexistenceEq.2)
  let W := fun t => Q (z t)
  let U := fun t => ((z t).1 - p.lam) ^ 2 + ((z t).2 - p.coexistenceEq.2) ^ 2
  let L := 1 + η + d
  have hL : 0 < L := by dsimp [L]; positivity
  have hdW (t : ℝ) (ht : 0 ≤ t) := hasDerivAt_quad hm hz ht (hz.fst_pos hS ht) η d
  have hD (t : ℝ) (ht : 0 ≤ t) : k * U t ≤ deriv W t := by
    rw [(hdW t ht).deriv]; exact hg _ (hball t ht) _ _
  have hmono : MonotoneOn W (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t ht => (hdW t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdW t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (mul_nonneg hk.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (hD t (interior_subset ht)))
  let c := k * (W 0 / L)
  have hc : 0 < c := mul_pos hk (div_pos h₀ hL)
  have hd' (t : ℝ) (ht : 0 ≤ t) : c ≤ deriv W t := by
    apply le_trans _ (hD t ht)
    apply mul_le_mul_of_nonneg_left _ hk.le
    rw [div_le_iff₀ hL, mul_comm]
    exact (hmono le_rfl ht ht).trans (quad_upper hη.le hd.le _ _)
  have hQc : Continuous Q := by unfold Q quad; fun_prop
  obtain ⟨b, hb⟩ := (isCompact_closedBall p.coexistenceEq R).bddAbove_image hQc.continuousOn
  let t := |b| / c + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hh := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le
    (f := fun s => -W s) (w := fun s => -deriv W s) (c := c) le_rfl ht
    (fun s hs =>
      (show DifferentiableAt ℝ W s from
        (hdW s hs).differentiableAt).hasDerivAt.neg.hasDerivWithinAt)
    (fun s hs => neg_le_neg (hd' s hs.1))
  have hWt : W t ≤ b := hb (mem_image_of_mem Q (ball_subset_closedBall (hball t ht)))
  have heq : c * (t - 0) = |b| + c := by dsimp only [t]; field_simp; ring
  change 0 < W 0 at h₀
  linarith [le_abs_self b]

private theorem positive_unstable (p : Params) (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) :
    0 < p.coexistenceEq.1 ∧ 0 < p.coexistenceEq.2 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ z : ℝ → ℝ × ℝ, p.IsSolution z ∧ 0 < (z 0).1 ∧
        0 < (z 0).2 ∧ dist (z 0) p.coexistenceEq < δ ∧
          ∃ t : ℝ, 0 ≤ t ∧ ε ≤ dist (z t) p.coexistenceEq) := by
  have hl := p.lam_pos hm
  have hx := p.coexistenceEq_snd_pos hm (by linarith [p.a_pos])
  obtain ⟨η, d, k, hη, hd, hk, hg⟩ := near_source hm hK
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hg
  refine ⟨hl, hx, R, hR, fun δ hδ => ?_⟩
  let q : ℝ × ℝ := (p.lam + δ / 2, p.coexistenceEq.2)
  have hS : 0 < q.1 := add_pos hl (half_pos hδ)
  obtain ⟨z, h₀, hz⟩ := exists_solution p hS (show 0 < q.2 from hx)
  refine ⟨z, hz, h₀ ▸ hS, h₀ ▸ hx, ?_, escape hm η d k R hη hd hk (fun _ h => hball h) hz
    (h₀ ▸ hS) ?_⟩
  · rw [h₀, Prod.dist_eq]
    change max (dist (p.lam + δ / 2) p.lam) (dist p.coexistenceEq.2 p.coexistenceEq.2) < δ
    simp [abs_of_pos hδ, hδ]
  · rw [h₀]
    simpa [quad, q] using sq_pos_of_pos (half_pos hδ)

private theorem lower_barrier {z : ℝ → ℝ × ℝ} {D B : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {v : ℝ → ℝ} (hD : IsCompact D) (hB : IsCompact B) (hBD : B ⊆ D)
    (hzD : MapsTo z (Ici 0) D) (hc : ContinuousOn f D) (hpos : ∀ q ∈ B, 0 < f q)
    (h₀ : 0 < f (z 0)) (hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => f (z s)) (v t) t)
    (hg : ∀ t, 0 ≤ t → z t ∉ B → 0 ≤ v t) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ D ∧ MapsTo z (Ici 0) K ∧ ∀ q ∈ K, 0 < f q := by
  obtain ⟨b, hb, hbound⟩ := hB.exists_forall_le' (hc.mono hBD) hpos
  let r := min b (f (z 0))
  have hr : 0 < r := lt_min hb h₀
  have hle (t : ℝ) (ht : 0 ≤ t) : -f (z t) ≤ -r :=
    ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0) (fun s hs => (hd s hs).neg)
      (neg_le_neg (min_le_right _ _)) (fun s hs hh _ => by
        rw [zero_mul, neg_nonpos]; apply hg s hs; intro h
        exact (lt_of_lt_of_le (neg_lt_neg_iff.mp hh) (min_le_left ..)).not_ge (hbound _ h)) t ht
  refine ⟨D ∩ f ⁻¹' Ici r, hD.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hD.isClosed isClosed_Ici) inter_subset_left,
    inter_subset_left, fun t ht => ⟨hzD ht, neg_le_neg_iff.mp (hle t ht)⟩,
    fun q hq => hr.trans_le hq.2⟩

-- A multiplicative weight excludes both axes from the compact set used in the planar limit-set
-- theorem.
private noncomputable def boundaryWeight (θ c : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ θ * q.2 * Real.exp (-c * q.2)

private noncomputable def boundaryRate (p : Params) (θ c : ℝ) (q : ℝ × ℝ) : ℝ :=
  θ * p.γ * (1 - q.1 / p.K) + (p.m * q.1 / (p.a + q.1) - p.D₀) -
    c * (p.m - p.D₀) * q.1 * q.2 / (p.a + q.1)

private theorem weight_deriv {p : Params} {z : ℝ → ℝ × ℝ} (hz : p.IsSolution z) {t : ℝ}
    (ht : 0 ≤ t) (hS : 0 < (z t).1) (θ : ℝ) {c : ℝ} (hc : c = θ * p.m / (p.y * p.a * p.D₀)) :
    HasDerivAt (fun s => boundaryWeight θ c (z s))
      (boundaryWeight θ c (z t) * boundaryRate p θ c (z t)) t := by
  have h₁ := hz.hasDerivAt_fst ht
  have h₂ := hz.hasDerivAt_snd ht
  apply (((h₁.rpow_const (p := θ) (Or.inl hS.ne')).mul h₂).mul (h₂.const_mul (-c)).exp).congr_deriv
  simp only [Pi.mul_apply, Real.rpow_sub_one hS.ne', boundaryWeight, boundaryRate]
  rw [hc]
  field_simp [p.y_pos.ne', p.a_pos.ne', p.D₀_pos.ne', p.K_pos.ne', hS.ne', (add_pos p.a_pos hS).ne']
  ring

private theorem rate_on_axes {p : Params} (hm : p.D₀ < p.m) (hlK : p.lam < p.K) {S x c : ℝ}
    (hS : 0 ≤ S) (hSK : S ≤ p.K) (h : S = 0 ∨ x = 0) :
    0 < boundaryRate p (p.m * p.K / (p.a + p.K) / p.γ) c (S, x) := by
  have ha := p.a_pos
  have hK := p.K_pos
  have hγ := p.γ_pos
  have hal := add_pos ha (p.lam_pos hm)
  have hak := add_pos ha hK
  have has := add_pos_of_pos_of_nonneg ha hS
  have hr : 0 < p.m * p.K / (p.a + p.K) - p.D₀ := by
    rw [p.rate_sub_eq hm hak]
    exact div_pos (mul_pos (mul_pos p.m_pos ha) (sub_pos.mpr hlK)) (mul_pos hak hal)
  have hcomp : p.m * S / (p.a + p.K) ≤ p.m * S / (p.a + S) :=
    div_le_div_of_nonneg_left (mul_nonneg p.m_pos.le hS) has (by linarith)
  have hzero : S * x = 0 := mul_eq_zero.mpr h
  change 0 < _ * p.γ * (1 - S / p.K) + (p.m * S / (p.a + S) - p.D₀) - c * _ * S * x / _
  rw [mul_assoc (c * _) S x, hzero, mul_zero, zero_div, sub_zero]
  have heq : p.m * p.K / (p.a + p.K) / p.γ * p.γ * (1 - S / p.K) =
      p.m * p.K / (p.a + p.K) - p.m * S / (p.a + p.K) := by field_simp
  linarith

private theorem interior_compact {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hlK : p.lam < p.K) (hS : 0 < (z 0).1) (hx : 0 < (z 0).2) (hz : p.IsSolution z)
    (hSK : (z 0).1 ≤ p.K) : ∃ D : Set (ℝ × ℝ), IsCompact D ∧ MapsTo z (Ici 0) D ∧
      ∀ q ∈ D, 0 < q.1 ∧ 0 < q.2 := by
  let X := p.y * max ((z 0).1 + (z 0).2 / p.y) (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀))
  let D := Icc (0 : ℝ) p.K ×ˢ Icc (0 : ℝ) X
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hzD : MapsTo z (Ici 0) D := by
    intro t ht
    exact ⟨⟨(hz.fst_pos hS ht).le, (hz.fst_le_max hS hx ht).trans (max_le hSK le_rfl)⟩,
      (hz.snd_pos hS hx ht).le, hz.snd_le_mul_max hS ht⟩
  let θ := p.m * p.K / (p.a + p.K) / p.γ
  let c := θ * p.m / (p.y * p.a * p.D₀)
  have hθ : 0 < θ := div_pos (div_pos (mul_pos p.m_pos p.K_pos) (add_pos p.a_pos p.K_pos)) p.γ_pos
  let V := boundaryWeight θ c
  let g := boundaryRate p θ c
  have hv {q : ℝ × ℝ} (hs : 0 < q.1) (hx : 0 < q.2) : 0 < V q :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hs θ) hx) (Real.exp_pos _)
  have hvc : Continuous V := by unfold V boundaryWeight; fun_prop (disch := exact hθ.le)
  have hgc : ContinuousOn g D := by
    have hn {q : ℝ × ℝ} (hq : q ∈ D) : p.a + q.1 ≠ 0 :=
      (add_pos_of_pos_of_nonneg p.a_pos hq.1.1).ne'
    unfold g boundaryRate
    fun_prop (disch := first | exact hn ‹_› | exact p.K_pos.ne')
  let B := D ∩ g ⁻¹' Iic 0
  have hb : IsCompact B := hD.of_isClosed_subset
    (hgc.preimage_isClosed_of_isClosed hD.isClosed isClosed_Iic) inter_subset_left
  have hpos (q : ℝ × ℝ) (hq : q ∈ B) : 0 < V q := by
    have haz (h : q.1 = 0 ∨ q.2 = 0) : False :=
      (rate_on_axes (c := c) hm hlK hq.1.1.1 hq.1.1.2 h).not_ge hq.2
    exact hv (lt_of_le_of_ne hq.1.1.1 fun hh => haz (Or.inl hh.symm))
      (lt_of_le_of_ne hq.1.2.1 fun hh => haz (Or.inr hh.symm))
  obtain ⟨K, hk, hsub, hzK, hV⟩ := lower_barrier hD hb inter_subset_left hzD hvc.continuousOn hpos
    (hv hS hx) (fun t ht => weight_deriv hz ht (hz.fst_pos hS ht) θ rfl)
    (fun t ht hh => mul_nonneg (hv (hz.fst_pos hS ht) (hz.snd_pos hS hx ht)).le
      (not_le.mp (fun h => hh ⟨hzD ht, h⟩)).le)
  refine ⟨K, hk, hzK, fun q hq => ?_⟩
  have hqD := hsub hq
  have h := hV q hq
  change 0 < q.1 ^ θ * q.2 * Real.exp (-c * q.2) at h
  exact ⟨lt_of_le_of_ne hqD.1.1 (fun hh => by simp [← hh, Real.zero_rpow hθ.ne'] at h),
    lt_of_le_of_ne hqD.2.1 (fun hh => by simp [← hh] at h)⟩

open MathlibExt.Biology.Epidemiology.SEIRVital (volterra_nonneg volterra_eq_zero_iff)

private theorem energy_pos_iff {p : Params} (hm : p.D₀ < p.m) (hlK : p.lam < p.K)
    {q : ℝ × ℝ} (hs : 0 < q.1) (hx : 0 < q.2) : 0 < energy p q ↔ q ≠ p.coexistenceEq := by
  have hl := p.lam_pos hm
  have he := p.coexistenceEq_snd_pos hm hlK
  have hfac := div_pos p.a_pos (add_pos p.a_pos hl)
  have h₁ := volterra_nonneg hl hs
  have h₂ := volterra_nonneg he hx
  constructor
  · rintro hp rfl
    simp [energy, (volterra_eq_zero_iff hl hl).mpr rfl, (volterra_eq_zero_iff he he).mpr rfl,
      show p.coexistenceEq.1 = p.lam from rfl] at hp
  · intro hn
    by_cases hfst : q.1 = p.lam
    · have hne : q.2 ≠ p.coexistenceEq.2 := fun h => hn (Prod.ext hfst h)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hfac.le h₁)
        (div_pos (lt_of_le_of_ne h₂ fun h => hne ((volterra_eq_zero_iff he hx).mp h.symm)) p.y_pos)
    · exact add_pos_of_pos_of_nonneg (mul_pos hfac (lt_of_le_of_ne h₁
        (fun h => hfst ((volterra_eq_zero_iff hl hs).mp h.symm)))) (div_nonneg h₂ p.y_pos.le)

private theorem zero_iff {p : Params} (hm : p.D₀ < p.m) {q : ℝ × ℝ} (hs : 0 < q.1)
    (hx : 0 < q.2) (hz : p.field q = 0) : q = p.coexistenceEq := by
  have hC : 0 < gainCoeff p q := div_pos (mul_pos (mul_pos hx p.m_pos) p.a_pos)
    (mul_pos (add_pos p.a_pos hs) (add_pos p.a_pos (p.lam_pos hm)))
  have hB : 0 < lossCoeff p q := div_pos (mul_pos (div_pos p.m_pos p.y_pos) hs) (add_pos p.a_pos hs)
  rw [field_eq p hm (add_pos p.a_pos hs)] at hz
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  change gainCoeff p q * (q.1 - p.lam) = 0 at h₂
  have hf := (mul_eq_zero.mp h₂).resolve_left hC.ne'
  change preyCoeff p q * (q.1 - p.lam) - lossCoeff p q * (q.2 - p.coexistenceEq.2) = 0 at h₁
  rw [hf, mul_zero, zero_sub, neg_eq_zero] at h₁
  exact Prod.ext (sub_eq_zero.mp hf) (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hB.ne'))

private theorem regular_compact {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hz : p.IsSolution z) (hS : 0 < (z 0).1) (hx : 0 < (z 0).2)
    (hSK : (z 0).1 ≤ p.K) (hn : z 0 ≠ p.coexistenceEq) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ MapsTo z (Ici 0) K ∧ ∀ q ∈ K,
      0 < q.1 ∧ 0 < q.2 ∧ p.field q ≠ 0 := by
  have hl := p.lam_pos hm
  have hlK : p.lam < p.K := by linarith [p.a_pos]
  obtain ⟨D, hD, hzD, hpos⟩ := interior_compact hm hlK hS hx hz hSK
  let B := D ∩ Prod.fst ⁻¹' Ici (p.K - p.a - p.lam)
  have hB : IsCompact B := hD.inter_right (isClosed_Ici.preimage continuous_fst)
  have hc : ContinuousOn (energy p) D := by
    intro q hq
    have h₁ := (hasDerivAt_volterra hl.ne' (hpos q hq).1.ne').continuousAt.comp
      (x := q) continuousAt_fst
    have h₂ :=
      (hasDerivAt_volterra (p.coexistenceEq_snd_pos hm hlK).ne' (hpos q hq).2.ne').continuousAt.comp
      (x := q) continuousAt_snd
    exact ((h₁.const_mul _).add (h₂.div_const _)).continuousWithinAt
  have hV (q : ℝ × ℝ) (hq : q ∈ B) : 0 < energy p q :=
    (energy_pos_iff hm hlK (hpos q hq.1).1 (hpos q hq.1).2).mpr fun he => by
      have h : p.K - p.a - p.lam ≤ q.1 := hq.2
      rw [he] at h
      change _ ≤ p.lam at h
      linarith
  obtain ⟨K, hk, hsub, hzK, hv⟩ := lower_barrier hD hB inter_subset_left hzD hc hV
    ((energy_pos_iff hm hlK hS hx).mpr hn) (fun t ht => energy_deriv hm hlK hz ht
      (hz.fst_pos hS ht) (hz.snd_pos hS hx ht)) (fun t ht hh => by
      have hlt : (z t).1 < p.K - p.a - p.lam := lt_of_not_ge fun h => hh ⟨hzD ht, h⟩
      have := p.a_pos; have := p.γ_pos; have := p.K_pos; have := hz.fst_pos hS ht
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le))
  exact ⟨K, hk, hzK, fun q hq => ⟨(hpos q (hsub hq)).1, (hpos q (hsub hq)).2, fun hh =>
    (energy_pos_iff hm hlK (hpos q (hsub hq)).1 (hpos q (hsub hq)).2).mp (hv q hq)
      (zero_iff hm (hpos q (hsub hq)).1 (hpos q (hsub hq)).2 hh)⟩⟩

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

-- Logarithmic coordinates give a smooth vector field on the whole plane without changing time.
private noncomputable def logField (p : Params) (w : ℝ × ℝ) : ℝ × ℝ :=
  (p.γ * (1 - Real.exp w.1 / p.K) - p.m / p.y * Real.exp w.2 / (p.a + Real.exp w.1),
    p.m * Real.exp w.1 / (p.a + Real.exp w.1) - p.D₀)

private noncomputable def logPair (q : ℝ × ℝ) : ℝ × ℝ := (Real.log q.1, Real.log q.2)
private noncomputable def expPair (w : ℝ × ℝ) : ℝ × ℝ := (Real.exp w.1, Real.exp w.2)

private theorem log_deriv {p : Params} {z : ℝ → ℝ × ℝ} (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 < (z t).1) (hx : 0 < (z t).2) : HasDerivAt (fun s => logPair (z s))
      (logField p (logPair (z t))) t := by
  apply (((hz.hasDerivAt_fst ht).log hS.ne').prodMk ((hz.hasDerivAt_snd ht).log hx.ne')).congr_deriv
  simp only [logField, logPair, Real.exp_log hS, Real.exp_log hx, Prod.mk.injEq]
  constructor <;> field_simp [hS.ne', hx.ne', (add_pos p.a_pos hS).ne', p.K_pos.ne', p.y_pos.ne']

private theorem exp_deriv {p : Params} {w : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt w (logField p (w t)) t) :
    HasDerivAt (fun s => expPair (w s)) (p.field (expPair (w t))) t := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := w t)).comp_hasDerivAt t h
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := w t)).comp_hasDerivAt t h
  apply (h₁.exp.prodMk h₂.exp).congr_deriv
  simp only [expPair, logField, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Domains.Biology.Ecology.RosenzweigMacArthur.Params.field,
      Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

private theorem log_regular {p : Params} {q : ℝ × ℝ} (hS : 0 < q.1) (hx : 0 < q.2)
    (hn : p.field q ≠ 0) : logField p (logPair q) ≠ 0 := by
  contrapose hn
  replace hn := Prod.ext_iff.mp hn
  simp only [logField, logPair, Real.exp_log hS, Real.exp_log hx,
    Prod.fst_zero, Prod.snd_zero] at hn
  apply Prod.ext
  · change p.γ * q.1 * _ - _ = 0
    linear_combination q.1 * hn.1
  · change q.2 * _ = 0
    rw [hn.2, mul_zero]

private noncomputable def toPlane : (ℝ × ℝ) ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

private noncomputable def chart (q : ℝ × ℝ) : Plane := toPlane (logPair q)
private noncomputable def unchart (w : Plane) : ℝ × ℝ := expPair (toPlane.symm w)

private theorem unchart_chart {q : ℝ × ℝ} (hs : 0 < q.1) (hx : 0 < q.2) : unchart (chart q) = q :=
    by
  simp [chart, unchart, expPair, logPair, Real.exp_log hs, Real.exp_log hx]

private theorem omega_cycle {p : Params} {z : ℝ → ℝ × ℝ} (hz : p.IsSolution z)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hmem : MapsTo z (Ici 0) K)
    (hreg : ∀ q ∈ K, 0 < q.1 ∧ 0 < q.2 ∧ p.field q ≠ 0) :
    ∃ β : ℝ → Plane, ∃ T > 0, (∀ t, β (t + T) = β t) ∧
      (∀ t, HasDerivAt (unchart ∘ β) (p.field (unchart (β t))) t) ∧
        (∀ t, p.field (unchart (β t)) ≠ 0) ∧
      (⋂ s : ℝ, closure ((chart ∘ z) '' Ici s)) = range β := by
  let F : Plane → Plane := fun w => toPlane (logField p (toPlane.symm w))
  have hlog : ContDiff ℝ 1 (logField p) := by
    unfold logField
    fun_prop (disch := first | exact p.K_pos.ne' | exact p.y_pos.ne' |
      exact fun _ => (add_pos p.a_pos (Real.exp_pos _)).ne')
  have hF : ContDiff ℝ 1 F := toPlane.contDiff.comp (hlog.comp toPlane.symm.contDiff)
  have hγ : IsIntegralCurveOn (chart ∘ z) (fun _ => F) (Ici 0) := by
    intro t ht
    have h := hreg _ (hmem ht)
    have h' := toPlane.hasFDerivAt.comp_hasDerivAt t (log_deriv hz ht h.1 h.2.1)
    simpa [F, chart, Function.comp_def] using h'.hasDerivWithinAt (s := Ici 0)
  have hChart : ContinuousOn chart K := by
    intro q hq
    exact (toPlane.continuousAt.comp (((Real.continuousAt_log (hreg q hq).1.ne').comp
      continuousAt_fst).prodMk ((Real.continuousAt_log (hreg q hq).2.1.ne').comp
      continuousAt_snd))).continuousWithinAt
  have hK' := hK.image_of_continuousOn hChart
  have hsub : (chart ∘ z) '' Ici 0 ⊆ chart '' K := by
    rintro _ ⟨t, ht, rfl⟩; exact mem_image_of_mem _ (hmem ht)
  have hω : (⋂ s : ℝ, closure ((chart ∘ z) '' Ici s)) ⊆ chart '' K :=
    (iInter_subset (fun s : ℝ => closure ((chart ∘ z) '' Ici s)) 0).trans
      (closure_minimal hsub hK'.isClosed)
  rcases poincare_bendixson F hF (chart ∘ z) hγ with hub | ⟨w, he, hw⟩ | ⟨T, hT, β, hb, hp, _, hωβ⟩
  · exact (hub (hK'.isBounded.subset hsub)).elim
  · obtain ⟨q, hq, rfl⟩ := hω hw
    have h := hreg q hq
    exact (log_regular h.1 h.2.1 h.2.2 (by simpa [F, chart] using he)).elim
  · refine ⟨β, T, hT, hp, fun t => ?_, ?_, hωβ⟩
    · exact exp_deriv
        (by simpa [F, Function.comp_def] using toPlane.symm.hasFDerivAt.comp_hasDerivAt t (hb t))
    · intro t
      have hm := hω (hωβ ▸ mem_range_self t)
      obtain ⟨q, hq, he⟩ := hm
      have h := hreg q hq
      rw [← he, unchart_chart h.1 h.2.1]
      exact h.2.2

private def Cycles (p : Params) (c : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧ p.IsSolution c ∧ 0 < (c 0).1 ∧ 0 < (c 0).2 ∧
    (∀ t, 0 ≤ t → c (t + T) = c t) ∧ ∃ t, 0 ≤ t ∧ c t ≠ c 0

private theorem cycles_of_omega {p : Params} {β : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hp : ∀ t, β (t + T) = β t)
    (hd : ∀ t, HasDerivAt (unchart ∘ β) (p.field (unchart (β t))) t)
    (hn : p.field (unchart (β 0)) ≠ 0) : Cycles p (unchart ∘ β) T := by
  refine ⟨hT, fun t _ => hd t, Real.exp_pos _, Real.exp_pos _,
    fun t _ => congrArg unchart (hp t), ?_⟩
  by_contra! hc
  apply hn
  have hzero := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (unchart (β 0))).congr hc (hc 0 le_rfl)
  exact ((hd 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
    (hzero.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))

private theorem range_image_forward {E : Type*} {w : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic w T) : range w = w '' Ici 0 :=
  Subset.antisymm ((hp.image_Icc hT 0).symm.subset.trans (image_mono Icc_subset_Ici_self))
    (image_subset_range ..)

private theorem near_cycle {p : Params} {c : ℝ → ℝ × ℝ} {T : ℝ} (hm : p.D₀ < p.m)
    (hT : 0 < T) (hp : Function.Periodic c T) (hd : ∀ t, HasDerivAt c (p.field (c t)) t)
    (hr : ∀ t, 0 < (c t).1 ∧ 0 < (c t).2 ∧ p.field (c t) ≠ 0) :
    ∃ δ > 0, ∀ q : ℝ × ℝ, infDist q (c '' Ici 0) < δ → q.1 ≤ p.K ∧ q ≠ p.coexistenceEq := by
  have hR : IsCompact (range c) := (hp.image_Icc hT 0) ▸
    isCompact_Icc.image_of_continuousOn (fun t _ => (hd t).continuousAt.continuousWithinAt)
  obtain ⟨_, ⟨t, rfl⟩, hmax⟩ := hR.exists_isMaxOn (range_nonempty _) continuous_fst.continuousOn
  have hm' (s : ℝ) : (c s).1 ≤ (c t).1 := hmax (mem_range_self s)
  have hlmax : IsLocalMax (fun s => (c s).1) t := Filter.Eventually.of_forall hm'
  have hder :=
    hlmax.hasDerivAt_eq_zero ((hasFDerivAt_fst (𝕜 := ℝ) (p := c t)).comp_hasDerivAt t (hd t))
  change p.γ * (c t).1 * (1 - (c t).1 / p.K) - p.m / p.y * (c t).2 *
    (c t).1 / (p.a + (c t).1) = 0 at hder
  have htop : (c t).1 < p.K := by
    by_contra! h
    have hneg := mul_nonpos_of_nonneg_of_nonpos (mul_pos p.γ_pos (hr t).1).le
      (sub_nonpos.mpr ((one_le_div p.K_pos).mpr h))
    have hpos := div_pos (mul_pos (mul_pos (div_pos p.m_pos p.y_pos) (hr t).2.1) (hr t).1)
      (add_pos p.a_pos (hr t).1)
    linarith
  have heq : p.field p.coexistenceEq = 0 := by
    rw [field_eq p hm (add_pos p.a_pos (p.lam_pos hm))]
    simp [show p.coexistenceEq.1 = p.lam from rfl]
  obtain ⟨r, hr₀, hrle⟩ := hR.exists_forall_le' (f := fun q => dist q p.coexistenceEq)
    (by fun_prop) fun q ⟨s, hh⟩ => dist_pos.mpr fun eq => (hr s).2.2 ((hh.trans eq) ▸ heq)
  refine ⟨min (p.K - (c t).1) r, lt_min (sub_pos.mpr htop) hr₀, fun q hq => ?_⟩
  rw [← range_image_forward hT hp] at hq
  obtain ⟨w, ⟨s, rfl⟩, hdist⟩ := (infDist_lt_iff (range_nonempty c)).mp hq
  refine ⟨?_, fun h => ?_⟩
  · have h := (lt_min_iff.mp hdist).1
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h
    linarith [(abs_lt.mp h.1).2, hm' s]
  · rw [h, dist_comm] at hdist
    exact ((lt_min_iff.mp hdist).2).not_ge (hrle _ (mem_range_self s))

private theorem approaches_some_cycle {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hz : p.IsSolution z) (hS : 0 < (z 0).1) (hx : 0 < (z 0).2)
    (hSK : (z 0).1 ≤ p.K) (hn : z 0 ≠ p.coexistenceEq) :
    ∃ w T, Cycles p w T ∧ Tendsto (fun t => infDist (z t) (w '' Ici 0)) atTop (𝓝 0) := by
  obtain ⟨K, hk, hmz, hreg⟩ := regular_compact hm hK hz hS hx hSK hn
  obtain ⟨β, T, hT, hp, hd, hf, hω⟩ := omega_cycle hz hk hmz hreg
  let w := unchart ∘ β
  let O := w '' Ici 0
  refine ⟨w, T, cycles_of_omega hT hp hd (hf 0), ?_⟩
  have hChart : ContinuousOn chart K := fun q hq =>
    (toPlane.continuousAt.comp (((Real.continuousAt_log (hreg q hq).1.ne').comp
      continuousAt_fst).prodMk ((Real.continuousAt_log (hreg q hq).2.1.ne').comp
      continuousAt_snd))).continuousWithinAt
  have hnear : Tendsto (chart ∘ z) atTop (𝓝ˢ (range β)) := by
    apply (hk.image_of_continuousOn hChart).tendsto_nhdsSet_of_mapClusterPt
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mem_image_of_mem chart (hmz ht)
    · intro q _ hq
      rw [← hω, mem_iInter]
      exact mapClusterPt_atTop_iff_forall_mem_closure.mp hq
  have hUn : Continuous unchart := by unfold unchart expPair; fun_prop
  have hgo : Tendsto (fun q => infDist (unchart q) O) (𝓝ˢ (range β)) (𝓝 0) := by
    rw [tendsto_iff_comap, nhdsSet_le]
    rintro q ⟨s, rfl⟩
    apply (tendsto_iff_comap.mp ?_)
    have hw : w s ∈ O := ((range_image_forward hT (show Function.Periodic w T from
      fun t => congrArg unchart (hp t))).subset) (mem_range_self s)
    have ht := ((continuous_infDist_pt O).comp hUn).continuousAt (x := β s) |>.tendsto
    change Tendsto (fun q => infDist (unchart q) O) (𝓝 (β s)) (𝓝 (infDist (w s) O)) at ht
    rwa [infDist_zero_of_mem hw] at ht
  refine (hgo.comp hnear).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact congrArg (fun q => infDist q O) (unchart_chart (hz.fst_pos hS ht) (hz.snd_pos hS hx ht))

private theorem cycle_with_neighborhood (p : Params) (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) :
    ∃ c T, Cycles p c T ∧ ∃ δ > 0, ∀ q : ℝ × ℝ, infDist q (c '' Ici 0) < δ →
      q.1 ≤ p.K ∧ q ≠ p.coexistenceEq := by
  let q := (p.K, (1 : ℝ))
  obtain ⟨z, h₀, hz⟩ := exists_solution p (q := q) p.K_pos zero_lt_one
  have hn : q ≠ p.coexistenceEq := fun hh => by
    have hk : p.K = p.lam := congrArg Prod.fst hh
    linarith [p.a_pos, p.lam_pos hm]
  obtain ⟨K, hk, hmz, hreg⟩ := regular_compact hm hK hz (h₀ ▸ p.K_pos) (h₀ ▸ zero_lt_one)
    (h₀ ▸ le_rfl) (h₀ ▸ hn)
  obtain ⟨β, T, hT, hp, hd, hf, -⟩ := omega_cycle hz hk hmz hreg
  refine ⟨_, _, cycles_of_omega hT hp hd (hf 0), near_cycle hm hT
    (fun t => congrArg unchart (hp t)) hd (fun t => ⟨Real.exp_pos _, Real.exp_pos _, hf t⟩)⟩

-- Over one period the logarithmic derivative integrates to zero, leaving only the weighted
-- isocline slope.
private noncomputable def divField (p : Params) (q : ℝ × ℝ) : ℝ :=
  deriv (fun S => (p.field (S, q.2)).1) q.1 + deriv (fun x => (p.field (q.1, x)).2) q.2

private theorem divField_eq (p : Params) {q : ℝ × ℝ} (hS : 0 < q.1) :
    divField p q = p.γ * (1 - 2 * q.1 / p.K) - p.m / p.y * q.2 * p.a / (p.a + q.1) ^ 2 +
      (p.m * q.1 / (p.a + q.1) - p.D₀) := by
  have ha := add_pos p.a_pos hS
  have hs := hasDerivAt_id' q.1
  have hfst := ((hs.const_mul p.γ).mul ((hs.div_const p.K).const_sub 1)).sub
    ((hs.const_mul (p.m / p.y * q.2)).div (hs.const_add p.a) ha.ne')
  have hsnd := (hasDerivAt_id' q.2).mul_const (p.m * q.1 / (p.a + q.1) - p.D₀)
  unfold divField
  change deriv (fun S => p.γ * S * (1 - S / p.K) - p.m / p.y * q.2 * S / (p.a + S)) q.1 +
    deriv (fun x => x * _) q.2 = _
  change HasDerivAt (fun S => p.γ * S * (1 - S / p.K) - p.m / p.y * q.2 * S /
    (p.a + S)) _ q.1 at hfst
  rw [hfst.deriv, hsnd.deriv]
  field_simp [ha.ne', p.y_pos.ne', p.K_pos.ne']
  ring

private noncomputable def divRemainder (p : Params) (q : ℝ × ℝ) : ℝ :=
  p.γ * q.1 / (p.K * (p.a + q.1)) * (p.K - p.a - 2 * q.1)

private noncomputable def logFactor (p : Params) (q : ℝ × ℝ) : ℝ :=
  Real.log q.1 - Real.log (p.a + q.1) + Real.log q.2

private theorem logFactor_deriv {p : Params} {z : ℝ → ℝ × ℝ} (hz : p.IsSolution z) {t : ℝ}
    (ht : 0 ≤ t) (hS : 0 < (z t).1) (hx : 0 < (z t).2) :
    HasDerivAt (fun s => logFactor p (z s)) (divField p (z t) - divRemainder p (z t)) t := by
  have h₁ := hz.hasDerivAt_fst ht
  have h₂ := hz.hasDerivAt_snd ht
  have ha := add_pos p.a_pos hS
  apply (((h₁.log hS.ne').sub ((h₁.const_add p.a).log ha.ne')).add (h₂.log hx.ne')).congr_deriv
  rw [divField_eq p hS]
  unfold divRemainder
  field_simp [ha.ne', hS.ne', hx.ne', p.K_pos.ne', p.y_pos.ne']
  ring

private theorem cycle_divergence_eq {p : Params} {z : ℝ → ℝ × ℝ} {T : ℝ} (hc : Cycles p z T) :
    (∫ t in 0..T, divField p (z t)) = ∫ t in 0..T, divRemainder p (z t) := by
  obtain ⟨hT, hz, hs, hx, hper, -⟩ := hc
  let I := Icc 0 T
  have hS (t : ℝ) (ht : t ∈ I) := hz.fst_pos hs ht.1
  have hX (t : ℝ) (ht : t ∈ I) := hz.snd_pos hs hx ht.1
  have hz₁ := hz.continuousOn_fst.mono (show I ⊆ Ici 0 from Icc_subset_Ici_self)
  have hz₂ := hz.continuousOn_snd.mono (show I ⊆ Ici 0 from Icc_subset_Ici_self)
  have hn {s : ℝ} (ht : s ∈ I) := (add_pos p.a_pos (hS s ht)).ne'
  have hA : ContinuousOn (fun t => divField p (z t)) I := by
    apply ContinuousOn.congr (f := fun t => p.γ * (1 - 2 * (z t).1 / p.K) -
      p.m / p.y * (z t).2 * p.a / (p.a + (z t).1) ^ 2 + (p.m * (z t).1 / (p.a + (z t).1) - p.D₀))
    · fun_prop (disch := first | exact fun _ h => hn h | exact fun _ h => pow_ne_zero 2 (hn h) |
        exact fun _ _ => p.K_pos.ne')
    · intro t ht; exact divField_eq _ (hS t ht)
  have hB : ContinuousOn (fun t => divRemainder p (z t)) I := by
    unfold divRemainder
    fun_prop (disch := exact fun _ h => mul_ne_zero p.K_pos.ne' (hn h))
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub (hA.intervalIntegrable_of_Icc hT.le)
    (hB.intervalIntegrable_of_Icc hT.le)]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => logFactor p (z t))
    (fun t ht => by
      rw [uIcc_of_le hT.le] at ht
      exact logFactor_deriv hz ht.1 (hS t ht) (hX t ht))
    ((hA.sub hB).intervalIntegrable_of_Icc hT.le)
  simpa [show z T = z 0 by simpa using hper 0 le_rfl] using hh

private noncomputable def psi (p : Params) (S : ℝ) : ℝ :=
  1 - p.D₀ / p.m * ((p.a + S) / S)

private theorem psi_eq (p : Params) (hm : p.D₀ < p.m) {S : ℝ} (hs : S ≠ 0) :
    psi p S = (p.m - p.D₀) / p.m * ((S - p.lam) / S) := by
  unfold psi Domains.Biology.Ecology.RosenzweigMacArthur.Params.lam
  rw [div_sub_one p.D₀_pos.ne']
  field_simp [p.m_pos.ne', p.D₀_pos.ne', (sub_pos.mpr hm).ne', hs]
  ring

-- The two outer arcs can be compared at the same predator density using a decreasing ratio on
-- each side of the break-even density.
private noncomputable def isocline (p : Params) (s : ℝ) : ℝ :=
  p.γ * p.y / p.m * (1 - s / p.K) * (p.a + s)

private noncomputable def isoclineSlope (p : Params) (s : ℝ) : ℝ :=
  p.γ * p.y / (p.m * p.K) * (p.K - p.a - 2 * s)

private theorem isocline_deriv (p : Params) (s : ℝ) :
    HasDerivAt (isocline p) (isoclineSlope p s) s := by
  have h := hasDerivAt_id' s
  apply ((((h.div_const p.K).const_sub 1).const_mul (p.γ * p.y / p.m)).mul
    (h.const_add p.a)).congr_deriv
  unfold isoclineSlope
  field_simp [p.K_pos.ne', p.m_pos.ne']
  ring

private noncomputable def wingRatio (p : Params) (s : ℝ) : ℝ :=
  s * isoclineSlope p s / (s - p.lam)

private theorem wingRatio_deriv (p : Params) {s : ℝ} (hs : s ≠ p.lam) :
    HasDerivAt (wingRatio p)
      (-(p.γ * p.y / (p.m * p.K)) * (2 * (s - p.lam) ^ 2 + p.lam * (p.K - p.a - 2 * p.lam)) /
        (s - p.lam) ^ 2) s := by
  have h := hasDerivAt_id' s
  have hd := (h.const_mul 2).const_sub (p.K - p.a)
  apply ((h.mul (hd.const_mul (p.γ * p.y / (p.m * p.K)))).div (h.sub_const p.lam)
    (sub_ne_zero.mpr hs)).congr_deriv
  simp only [Pi.mul_apply]
  ring

private theorem wingRatio_decreases {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K)
    {I : Set ℝ} (hc : Convex ℝ I) (hi : p.lam ∉ I) : StrictAntiOn (wingRatio p) I := by
  have hn (s : ℝ) (hs : s ∈ I) : s ≠ p.lam := fun h => hi (h ▸ hs)
  apply strictAntiOn_of_deriv_neg hc (fun s hs =>
    (wingRatio_deriv p (hn _ hs)).continuousAt.continuousWithinAt)
  intro s hs
  have h := hn s (interior_subset hs)
  rw [(wingRatio_deriv p h).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (div_pos (mul_pos p.γ_pos p.y_pos) (mul_pos p.m_pos p.K_pos)))
    (add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_pos (p.lam_pos hm) (by linarith)))) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

private theorem wingRatio_reflected_le {p : Params} (hK : p.a + 2 * p.lam < p.K)
    {s : ℝ} (hs : s < p.lam) (hG : 2 * s * (p.K - p.a - s) ≤ p.lam * (p.K - p.a)) :
    wingRatio p (p.K - p.a - s) ≤ wingRatio p s := by
  let r := p.K - p.a - s
  have hr : p.lam < r := by dsimp [r]; linarith
  have heq : wingRatio p r - wingRatio p s = isoclineSlope p s *
      (2 * s * r - p.lam * (p.K - p.a)) / ((p.lam - s) * (r - p.lam)) := by
    have h₁ := (sub_pos.mpr hs).ne'
    have h₂ := (sub_neg.mpr hs).ne
    have h₃ := (sub_pos.mpr hr).ne'
    have hrefl : isoclineSlope p r = -isoclineSlope p s := by dsimp [isoclineSlope, r]; ring
    dsimp only [wingRatio]
    rw [hrefl]
    field_simp [h₁, h₂, h₃]
    dsimp only [r]; ring
  have hpos : 0 ≤ isoclineSlope p s :=
    mul_nonneg (div_pos (mul_pos p.γ_pos p.y_pos) (mul_pos p.m_pos p.K_pos)).le (by linarith)
  apply sub_nonpos.mp
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.mpr hG))
    (mul_pos (sub_pos.mpr hs) (sub_pos.mpr hr)).le

private theorem central_integral_neg (p : Params) {a b : ℝ} (ha : a = (p.K - p.a) / 2)
    (hab : a < b) {N F : ℝ → ℝ} (hN : ContinuousOn N (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hpos : ∀ s ∈ Icc a b, 0 < N s) (hle : ∀ s ∈ Icc a b, N s ≤ F s)
    (hstrict : ∃ s ∈ Ioo a b, N s < F s) :
    (∫ s in a..b, isoclineSlope p s * (1 / N s - 1 / F s)) < 0 := by
  let f := fun s => isoclineSlope p s * (1 / N s - 1 / F s)
  have hFpos (s : ℝ) (hs : s ∈ Icc a b) := (hpos s hs).trans_le (hle s hs)
  have hfc : ContinuousOn f (Icc a b) := by
    unfold f isoclineSlope
    fun_prop (disch := first | exact fun _ hs => (hpos _ hs).ne' | exact fun _ hs =>
      (hFpos _ hs).ne')
  have hsg (s : ℝ) (hs : a < s) : isoclineSlope p s < 0 := mul_neg_of_pos_of_neg
    (div_pos (mul_pos p.γ_pos p.y_pos) (mul_pos p.m_pos p.K_pos)) (by linarith)
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := f) (g := fun _ => 0) hab hfc continuousOn_const (fun s hs =>
      mul_nonpos_of_nonpos_of_nonneg (hsg _ hs.1).le (sub_nonneg.mpr
        (one_div_le_one_div_of_le (hpos _ (Ioc_subset_Icc_self hs))
          (hle _ (Ioc_subset_Icc_self hs)))))
    (by obtain ⟨s, hs, hlt⟩ := hstrict
        exact ⟨s, Ioo_subset_Icc_self hs, mul_neg_of_neg_of_pos (hsg _ hs.1)
          (sub_pos.mpr (one_div_lt_one_div_of_lt (hpos _ (Ioo_subset_Icc_self hs)) hlt))⟩)
  simpa [f] using hh

private theorem cycle_log_width_eq_zero {p : Params} {z : ℝ → ℝ × ℝ} {T : ℝ} (hc : Cycles p z T)
    (hm : p.D₀ < p.m) (hlK : p.lam < p.K) :
    (∫ t in 0..T, isoclineSlope p (z t).1 * (p.field (z t)).1 * Real.log (z t).2) = 0 := by
  obtain ⟨hT, hz, hs, hx, hper, -⟩ := hc
  let W (t : ℝ) := (isocline p (z t).1 - isocline p p.lam) * Real.log (z t).2 - p.y * energy p (z t)
  let V (t : ℝ) := isoclineSlope p (z t).1 * (p.field (z t)).1 * Real.log (z t).2
  have hV (t : ℝ) (ht : 0 ≤ t) : HasDerivAt W (V t) t := by
    have hS := hz.fst_pos hs ht
    have hX := hz.snd_pos hs hx ht
    have hA := ((isocline_deriv p _).comp t (hz.hasDerivAt_fst ht)).sub_const (isocline p p.lam)
    have hE := (energy_deriv hm hlK hz ht hS hX).const_mul p.y
    apply ((hA.mul ((hz.hasDerivAt_snd ht).log hX.ne')).sub hE).congr_deriv
    simp only [Function.comp_apply, V,
      Domains.Biology.Ecology.RosenzweigMacArthur.Params.field]
    rw [p.rate_sub_eq hm (add_pos p.a_pos hS)]
    unfold isocline isoclineSlope
    field_simp [hX.ne', (add_pos p.a_pos hS).ne', (add_pos p.a_pos (p.lam_pos hm)).ne',
      p.K_pos.ne', p.m_pos.ne', p.y_pos.ne']
    ring
  have hcon : ContinuousOn V (Icc 0 T) := by
    have h₁ := hz.continuousOn_fst.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)
    have h₂ := hz.continuousOn_snd.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)
    unfold V isoclineSlope Domains.Biology.Ecology.RosenzweigMacArthur.Params.field
    fun_prop (disch := first | exact fun t ht => (hz.snd_pos hs hx ht.1).ne' |
      exact fun t ht => (add_pos p.a_pos (hz.fst_pos hs ht.1)).ne' | exact fun _ _ => p.K_pos.ne')
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W) (f' := V) (fun t ht => by
    rw [uIcc_of_le hT.le] at ht; exact hV t ht.1) (hcon.intervalIntegrable_of_Icc hT.le)
  simpa [W, V, show z T = z 0 by simpa using hper 0 le_rfl] using hv

private theorem no_second_fixed_point {P : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ P x)
    (hc : ∀ x ∈ Icc a b, P x = x → deriv P x < 1) (ha : P a = a) : P b ≠ b := by
  intro hb
  let g (x : ℝ) := P x - x
  have hg (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt g (deriv P x - 1) x :=
    (hd x hx).hasDerivAt.sub (hasDerivAt_id' x)
  have hle : ∀ ⦃x⦄, x ∈ Icc a b → g x ≤ 0 := image_le_of_deriv_right_lt_deriv_boundary
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (B := fun _ => 0)
    (by simp [g, ha]) (fun x => hasDerivAt_const x 0)
    (fun x hx hh => sub_neg.mpr (hc x (Ico_subset_Icc_self hx) (sub_eq_zero.mp hh)))
  have hb' := right_mem_Icc.mpr hab.le
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp (hg b hb')).1
  have hnn : 0 ≤ deriv P b - 1 := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    rw [slope_def_field, show g b = 0 by simp [g, hb], sub_zero]
    exact (div_nonneg_iff.mpr (Or.inr ⟨hle (Ioo_subset_Icc_self hx), sub_nonpos.mpr hx.2.le⟩)))
  linarith [hc b hb' hb]

private theorem periodic_prey_below_lam {p : Params} {z : ℝ → ℝ × ℝ} {T : ℝ} (hc : Cycles p z T)
    (hm : p.D₀ < p.m) : ∃ t, 0 ≤ t ∧ (z t).1 < p.lam := by
  obtain ⟨hT, hz, hs, hx, hp, hn⟩ := hc
  by_contra! hb
  have hd (t : ℝ) (ht : 0 ≤ t) := hz.hasDerivAt_snd ht
  have hk (t : ℝ) (ht : 0 ≤ t) : 0 < p.m * p.a / ((p.a + (z t).1) * (p.a + p.lam)) :=
    div_pos (mul_pos p.m_pos p.a_pos) (mul_pos (add_pos p.a_pos (hz.fst_pos hs ht))
      (add_pos p.a_pos (p.lam_pos hm)))
  have hprod (t : ℝ) (ht : 0 ≤ t) : p.m * (z t).1 / (p.a + (z t).1) - p.D₀ =
      p.m * p.a / ((p.a + (z t).1) * (p.a + p.lam)) * ((z t).1 - p.lam) := by
    rw [p.rate_sub_eq hm (add_pos p.a_pos (hz.fst_pos hs ht))]; ring
  have hmono : MonotoneOn (fun t => (z t).2) (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) hz.continuousOn_snd (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => by
      have ht₀ := interior_subset ht
      rw [hprod t ht₀]
      exact mul_nonneg (hz.snd_pos hs hx ht₀).le
        (mul_nonneg (hk t ht₀).le (sub_nonneg.mpr (hb t ht₀))))
  have hX (t : ℝ) (ht : 0 ≤ t) : (z t).2 = (z 0).2 := eq_initial_of_monotone_return hT
    (fun s hh => congrArg Prod.snd (hp s hh)) hmono ht
  have hS (t : ℝ) (ht : 0 ≤ t) : (z t).1 = p.lam := by
    have h := deriv_zero_of_constant_forward ht (hd t ht) hX
    rw [hprod t ht] at h
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hz.snd_pos hs hx ht).ne')).resolve_left
        (hk t ht).ne')
  obtain ⟨t, ht, hne⟩ := hn
  exact hne (Prod.ext ((hS t ht).trans (hS 0 le_rfl).symm) (hX t ht))

private theorem pred_rate_factored {p : Params} (hm : p.D₀ < p.m) {s : ℝ} (hs : 0 < s) :
    p.m * s / (p.a + s) - p.D₀ = (p.m - p.D₀) * (s - p.lam) / (p.a + s) := by
  have h := psi_eq p hm hs.ne'
  unfold psi at h
  have h' := congrArg (fun v => p.m * s / (p.a + s) * v) h
  field_simp [hs.ne', (add_pos p.a_pos hs).ne', p.m_pos.ne'] at h' ⊢
  linear_combination h'

private theorem outer_arc_bound {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hz : p.IsSolution z) (hs₀ : 0 < (z 0).1) (hx₀ : 0 < (z 0).2)
    {a b l : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hl : l < p.lam)
    (hG : 2 * l * (p.K - p.a - l) ≤ p.lam * (p.K - p.a))
    (hwing : ∀ t ∈ Icc a b, (z t).1 ≤ l ∨ p.K - p.a - l ≤ (z t).1) :
    (∫ t in a..b, divRemainder p (z t)) ≤ p.m / (p.y * (p.m - p.D₀)) * wingRatio p l *
      (Real.log (z b).2 - Real.log (z a).2) := by
  let rate (t : ℝ) := p.m * (z t).1 / (p.a + (z t).1) - p.D₀
  let k := p.m / (p.y * (p.m - p.D₀))
  have hk : 0 < k := div_pos p.m_pos (mul_pos p.y_pos (sub_pos.mpr hm))
  have hr : p.lam < p.K - p.a - l := by linarith
  have hc₁ := hz.continuousOn_fst.mono (show Icc a b ⊆ Ici 0 from fun t ht => ha.trans ht.1)
  have hS (t : ℝ) (ht : t ∈ Icc a b) := hz.fst_pos hs₀ (ha.trans ht.1)
  have hX (t : ℝ) (ht : t ∈ Icc a b) := hz.snd_pos hs₀ hx₀ (ha.trans ht.1)
  have hrc : ContinuousOn rate (Icc a b) := by
    unfold rate; fun_prop (disch := exact fun t ht => (add_pos p.a_pos (hS t ht)).ne')
  have hdc : ContinuousOn (fun t => divRemainder p (z t)) (Icc a b) := by
    unfold divRemainder
    fun_prop (disch := exact fun t ht => mul_ne_zero p.K_pos.ne' (add_pos p.a_pos (hS t ht)).ne')
  have hpt (t : ℝ) (ht : t ∈ Icc a b) : divRemainder p (z t) ≤ k * wingRatio p l * rate t := by
    have hrat := pred_rate_factored hm (hS t ht)
    have hn : (z t).1 ≠ p.lam := (hwing t ht).elim (fun h => (h.trans_lt hl).ne)
      (fun h => (hr.trans_le h).ne')
    have he : divRemainder p (z t) = k * wingRatio p (z t).1 * rate t := by
      unfold divRemainder k wingRatio isoclineSlope rate
      rw [hrat]; field_simp [p.K_pos.ne', p.m_pos.ne', p.y_pos.ne', (sub_pos.mpr hm).ne',
        (sub_ne_zero.mpr hn), (add_pos p.a_pos (hS t ht)).ne']
    rw [he]
    rcases hwing t ht with h | h
    · have hq := (wingRatio_decreases hm hK (convex_Iio p.lam) (lt_irrefl _)).antitoneOn
        (h.trans_lt hl) hl h
      apply mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hq hk.le)
      rw [show rate t = _ from hrat]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hm).le
        (sub_nonpos.mpr (h.trans hl.le))) (add_pos p.a_pos (hS t ht)).le
    · have hq := (wingRatio_decreases hm hK (convex_Ioi p.lam) (lt_irrefl _)).antitoneOn
        hr (hr.trans_le h) h
      apply mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hq.trans (wingRatio_reflected_le hK hl hG)) hk.le)
      rw [show rate t = _ from hrat]
      exact div_nonneg (mul_nonneg (sub_pos.mpr hm).le (sub_nonneg.mpr (hr.le.trans h)))
        (add_pos p.a_pos (hS t ht)).le
  have hint := intervalIntegral.integral_mono_on (μ :=
    MeasureTheory.volume) hab (hdc.intervalIntegrable_of_Icc hab)
    ((continuousOn_const.mul hrc).intervalIntegrable_of_Icc hab) hpt
  have hFTC : (∫ t in a..b, rate t) = Real.log (z b).2 - Real.log (z a).2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [uIcc_of_le hab] at ht
      apply ((hz.hasDerivAt_snd (ha.trans ht.1)).log (hX t ht).ne').congr_deriv
      dsimp only [rate]; field_simp [(hX t ht).ne']) (hrc.intervalIntegrable_of_Icc hab)
  simpa only [Pi.mul_apply, intervalIntegral.integral_const_mul, hFTC] using hint

private theorem isocline_reflect (p : Params) (s : ℝ) :
    isocline p (p.K - p.a - s) = isocline p s := by
  unfold isocline
  field_simp [p.K_pos.ne', p.m_pos.ne']
  ring

private theorem isoclineSlope_reflect (p : Params) (s : ℝ) :
    isoclineSlope p (p.K - p.a - s) = -isoclineSlope p s := by
  unfold isoclineSlope; ring

-- An integrating factor converts the difference of two branch graphs into a function whose
-- derivative changes sign only once.
private theorem crossing_of_decreasing_forcing {a b c : ℝ} {D A B G : ℝ → ℝ}
    (hac : a < c) (hcb : c ≤ b) (hDc : ContinuousOn D (Icc a b))
    (hAc : ContinuousOn A (Icc a b)) (hB : ∀ s ∈ Ioo a b, 0 < B s)
    (hG : StrictAntiOn G (Icc a b)) (hD : ∀ s ∈ Ioo a b,
      HasDerivAt D (A s * D s + B s * G s) s) (hDa : D a = 0) (hDz : D c = 0) :
    G c < 0 ∧ (∀ s ∈ Ioo a c, 0 < D s) ∧ ∀ s ∈ Ioc c b, D s < 0 := by
  have hab := hac.le.trans hcb
  let A₁ := fun x => A (max a (min b x))
  have hA₁ : Continuous A₁ := hAc.comp_continuous (by fun_prop)
    (fun x => ⟨le_max_left .., max_le hab (min_le_left ..)⟩)
  let μ := fun x => Real.exp (-(∫ s in a..x, A₁ s))
  have hμ (s : ℝ) : 0 < μ s := Real.exp_pos _
  have hdμ (s : ℝ) : HasDerivAt μ (μ s * (-A₁ s)) s :=
    (hA₁.integral_hasStrictDerivAt a s).hasDerivAt.neg.exp
  let W := fun s => μ s * D s
  have hwc : ContinuousOn W (Icc a b) := (continuous_iff_continuousAt.mpr
    (fun s => (hdμ s).continuousAt)).continuousOn.mul hDc
  have hw (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt W (μ s * B s * G s) s := by
    apply ((hdμ s).mul (hD s hs)).congr_deriv
    simp only [A₁, min_eq_right hs.2.le, max_eq_right hs.1.le]; ring
  have hwa : W a = 0 := by simp [W, hDa]
  have hwc₀ : W c = 0 := by simp [W, hDz]
  obtain ⟨m, hm, hfm⟩ := exists_hasDerivAt_eq_zero hac (hwc.mono (Icc_subset_Icc_right hcb))
    (hwa.trans hwc₀.symm) (fun s hs => hw s ⟨hs.1, hs.2.trans_le hcb⟩)
  have hmb : m < b := hm.2.trans_le hcb
  have hgm := (mul_eq_zero.mp hfm).resolve_left (mul_pos (hμ m) (hB m ⟨hm.1, hmb⟩)).ne'
  have hmi : m ∈ Icc a b := ⟨hm.1.le, hmb.le⟩
  have hneg (s : ℝ) (hms : m < s) (hsb : s ≤ b) : G s < 0 := by
    rw [← hgm]; exact hG hmi ⟨hm.1.le.trans hms.le, hsb⟩ hms
  have hmono : StrictMonoOn W (Icc a m) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hwc.mono (Icc_subset_Icc_right hmb.le))
    intro s hs
    rw [interior_Icc] at hs
    have ha' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans hmb⟩
    rw [(hw s ha').deriv]
    exact mul_pos (mul_pos (hμ s) (hB s ha')) (hgm ▸ hG (Ioo_subset_Icc_self ha') hmi hs.2)
  have hanti : StrictAntiOn W (Icc m b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (hwc.mono (Icc_subset_Icc_left hm.1.le))
    intro s hs; rw [interior_Icc] at hs
    have ha' : s ∈ Ioo a b := ⟨hm.1.trans hs.1, hs.2⟩
    rw [(hw s ha').deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (hμ s) (hB s ha')) (hneg s hs.1 hs.2.le)
  refine ⟨hneg c hm.2 hcb, fun s hs => ?_, fun s hs => ?_⟩
  · have hWs : 0 < W s := by
      rcases le_or_gt s m with hsm | hms
      · rw [← hwa]; exact hmono ⟨le_rfl, hm.1.le⟩ ⟨hs.1.le, hsm⟩ hs.1
      · rw [← hwc₀]; exact hanti ⟨hms.le, hs.2.le.trans hcb⟩ ⟨hm.2.le, hcb⟩ hs.2
    exact pos_of_mul_pos_right hWs (hμ s).le
  · have hWs : W s < 0 := hwc₀ ▸ hanti ⟨hm.2.le, hcb⟩ ⟨hm.2.le.trans hs.1.le, hs.2⟩ hs.1
    exact neg_of_mul_neg_right hWs (hμ s).le

private noncomputable def mirrorPolynomial (p : Params) (s : ℝ) : ℝ :=
  2 * s * (p.K - p.a - s) - p.lam * (p.K - p.a)

private theorem mirrorPolynomial_decreasing (p : Params) :
    StrictAntiOn (mirrorPolynomial p) (Ici ((p.K - p.a) / 2)) := by
  intro s hs t _ hst
  have h₁ : 0 < t + s - (p.K - p.a) := by change (p.K - p.a) / 2 ≤ s at hs; linarith
  unfold mirrorPolynomial
  nlinarith [mul_pos (sub_pos.mpr hst) h₁]

private noncomputable def graphSlope (p : Params) (s x : ℝ) : ℝ :=
  -((p.m - p.D₀) * p.y / p.m) * ((s - p.lam) / s) * x / (x - isocline p s)

private theorem compare_mirrors {p : Params} (hm : p.D₀ < p.m) {m b c σ : ℝ}
    (he : m = (p.K - p.a) / 2) (hmc : m < c) (hcb : c ≤ b) {X U : ℝ → ℝ}
    (hXc : ContinuousOn X (Icc m b)) (hUc : ContinuousOn U (Icc m b))
    (nozero : ∀ s ∈ Icc m b, 0 < s ∧ 0 < p.K - p.a - s ∧ X s ≠ isocline p s ∧ U s ≠ isocline p s)
    (hsg : ∀ s ∈ Ioo m b, 0 < U s ∧ 0 < σ / (U s - isocline p s))
    (hX : ∀ s ∈ Ioo m b, HasDerivAt X (graphSlope p s (X s)) s)
    (hU : ∀ s ∈ Ioo m b, HasDerivAt U (-graphSlope p (p.K - p.a - s) (U s)) s)
    (hstart : U m = X m) (hcross : U c = X c) :
    mirrorPolynomial p c < 0 ∧ (∀ s ∈ Ioo m c, 0 < σ * (U s - X s)) ∧
      ∀ s ∈ Ioc c b, σ * (U s - X s) < 0 := by
  let r := fun s => p.K - p.a - s
  let f := isocline p
  let k := (p.m - p.D₀) * p.y / p.m
  have hk : 0 < k := div_pos (mul_pos (sub_pos.mpr hm) p.y_pos) p.m_pos
  let A := fun s => k * ((s - p.lam) / s) * f s / ((X s - f s) * (U s - f s))
  let B := fun s => (σ / (U s - f s)) * k * U s / (s * r s)
  have hcA : ContinuousOn A (Icc m b) := by
    dsimp [A, f, isocline]
    fun_prop (disch := first
      | exact fun _ _ => p.K_pos.ne'
      | exact fun s hs => (nozero s hs).1.ne'
      | exact fun s hs => mul_ne_zero (sub_ne_zero.mpr (nozero s hs).2.2.1)
          (sub_ne_zero.mpr (nozero s hs).2.2.2))
  refine crossing_of_decreasing_forcing (c := c) (A := A) (B := B) hmc hcb
    (continuousOn_const.mul (hUc.sub hXc)) hcA (fun s hs => ?_)
    ((mirrorPolynomial_decreasing p).mono fun s hs => he ▸ hs.1) ?_
      (by simp [hstart]) (by simp [hcross])
  · have h := nozero s (Ioo_subset_Icc_self hs)
    exact div_pos (mul_pos (mul_pos (hsg s hs).2 hk) (hsg s hs).1) (mul_pos h.1 h.2.1)
  · intro s hs
    apply (((hU s hs).sub (hX s hs)).const_mul σ).congr_deriv
    have hh := nozero s (Ioo_subset_Icc_self hs)
    simp only [A, B, k, graphSlope, r, f, mirrorPolynomial, isocline_reflect]
    field_simp [hh.1.ne', hh.2.1.ne', sub_ne_zero.mpr hh.2.2.1,
      sub_ne_zero.mpr hh.2.2.2, p.m_pos.ne']
    ring

private theorem prey_velocity (p : Params) {q : ℝ × ℝ} (hs : 0 < q.1) :
    (p.field q).1 = p.m / p.y * q.1 / (p.a + q.1) * (isocline p q.1 - q.2) := by
  unfold Domains.Biology.Ecology.RosenzweigMacArthur.Params.field isocline
  dsimp
  field_simp [p.m_pos.ne', p.y_pos.ne', p.K_pos.ne', (add_pos p.a_pos hs).ne']

private theorem substitute_prey {p : Params} {z : ℝ → ℝ × ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : p.IsSolution z) (hs₀ : 0 < (z 0).1) {g : ℝ → ℝ}
    (hgc : ContinuousOn g ((fun t => (z t).1) '' Icc a b)) :
    (∫ t in a..b, g (z t).1 * (p.field (z t)).1) = ∫ s in (z a).1..(z b).1, g s := by
  apply intervalIntegral.integral_comp_mul_deriv'
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact hz.hasDerivAt_fst (ha.trans ht.1)
  · rw [uIcc_of_le hab]
    have hi : Icc a b ⊆ Ici 0 := fun t ht => ha.trans ht.1
    have hS := hz.continuousOn_fst.mono hi
    have hX := hz.continuousOn_snd.mono hi
    unfold Domains.Biology.Ecology.RosenzweigMacArthur.Params.field
    fun_prop (disch := first | exact fun _ _ => p.K_pos.ne' |
      exact fun t ht => (add_pos p.a_pos (hz.fst_pos hs₀ (hi ht))).ne')
  · rwa [uIcc_of_le hab]

private theorem central_arc_substitution {p : Params} {z : ℝ → ℝ × ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hz : p.IsSolution z) (hs₀ : 0 < (z 0).1) {X : ℝ → ℝ}
    (hx : ∀ t ∈ Icc a b, X (z t).1 = (z t).2)
    (hn : ∀ t ∈ Icc a b, isocline p (z t).1 ≠ (z t).2)
    (hc : ContinuousOn X ((fun t => (z t).1) '' Icc a b)) :
    (∫ t in a..b, divRemainder p (z t)) =
      ∫ s in (z a).1..(z b).1, isoclineSlope p s / (isocline p s - X s) := by
  let g := fun s => isoclineSlope p s / (isocline p s - X s)
  have hgc : ContinuousOn g ((fun t => (z t).1) '' Icc a b) := by
    apply ContinuousOn.div₀ (f := isoclineSlope p) (g := fun s => isocline p s - X s)
    · unfold isoclineSlope; fun_prop
    · exact ((continuous_iff_continuousAt.mpr (fun s =>
        (isocline_deriv p s).continuousAt)).continuousOn).sub hc
    · rintro s ⟨t, ht, rfl⟩; rw [hx t ht]; exact sub_ne_zero.mpr (hn t ht)
  rw [← substitute_prey ha hab hz hs₀ hgc]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  have hS := hz.fst_pos hs₀ (ha.trans ht.1)
  dsimp only [g]
  rw [hx t ht, prey_velocity p hS]
  unfold divRemainder isoclineSlope
  field_simp [sub_ne_zero.mpr (hn t ht), p.y_pos.ne', p.K_pos.ne', p.m_pos.ne',
    (add_pos p.a_pos hS).ne']

private theorem outer_arcs_cancel {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hz : p.IsSolution z) (hs₀ : 0 < (z 0).1) (hx₀ : 0 < (z 0).2)
    {a b c d l : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) (hl : l < p.lam)
    (hG : mirrorPolynomial p l ≤ 0) (hleft : ∀ t ∈ Icc a b, (z t).1 ≤ l)
    (hright : ∀ t ∈ Icc c d, p.K - p.a - l ≤ (z t).1) (hmatch₁ : (z a).2 = (z d).2)
    (hmatch₂ : (z b).2 = (z c).2) :
    (∫ t in a..b, divRemainder p (z t)) + (∫ t in c..d, divRemainder p (z t)) ≤ 0 := by
  have hG' := sub_nonpos.mp hG
  have h₁ := outer_arc_bound hm hK hz hs₀ hx₀ ha hab hl hG' (fun t ht => Or.inl (hleft t ht))
  have h₂ := outer_arc_bound hm hK hz hs₀ hx₀ hc hcd hl hG' (fun t ht => Or.inr (hright t ht))
  rw [hmatch₁, hmatch₂] at h₁
  linarith

-- Solutions meeting at one point agree thereafter; forward periodicity then identifies their
-- orbit sets.
private theorem forward_eq_of_initial {p : Params} {z w : ℝ → ℝ × ℝ} (hz : p.IsSolution z)
    (hw : p.IsSolution w) (hS : 0 < (z 0).1) (hx : 0 < (z 0).2) (h₀ : z 0 = w 0) :
    EqOn z w (Ici 0) := by
  have hSw := h₀ ▸ hS
  have hxw := h₀ ▸ hx
  have hlog : ContDiff ℝ 1 (logField p) := by
    unfold logField
    fun_prop (disch := first | exact p.K_pos.ne' | exact p.y_pos.ne' |
      exact fun _ => (add_pos p.a_pos (Real.exp_pos _)).ne')
  have he : EqOn (logPair ∘ z) (logPair ∘ w) (Ici 0) :=
    eqOn_Ici_of_isIntegralCurveOn hlog.locallyLipschitz
      (fun t ht => (log_deriv hz ht (hz.fst_pos hS ht) (hz.snd_pos hS hx ht)).hasDerivWithinAt)
      (fun t ht => (log_deriv hw ht (hw.fst_pos hSw ht) (hw.snd_pos hSw hxw ht)).hasDerivWithinAt)
      (congrArg logPair h₀)
  intro b hb
  simpa [Function.comp_apply, expPair, logPair, Real.exp_log (hz.fst_pos hS hb),
    Real.exp_log (hz.snd_pos hS hx hb), Real.exp_log (hw.fst_pos hSw hb),
    Real.exp_log (hw.snd_pos hSw hxw hb)] using congrArg expPair (he hb)

private theorem shift_preserves_orbit {z : ℝ → ℝ × ℝ} {T a : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (hp : ∀ t, 0 ≤ t → z (t + T) = z t) : (fun t => z (a + t)) '' Ici 0 = z '' Ici 0 := by
  have hperiod (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : z (t + n * T) = z t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        hp _ (add_nonneg ht (mul_nonneg n.cast_nonneg hT.le)), ih]
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact mem_image_of_mem _ (add_nonneg ha hs)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (a / T)
    have hn' := (div_le_iff₀ hT).mp hn
    refine ⟨s + n * T - a, by change 0 ≤ _; linarith [show 0 ≤ s from hs], ?_⟩
    simpa using hperiod s hs n

private theorem orbit_eq_of_meeting {p : Params} {z w : ℝ → ℝ × ℝ} {T T' a b : ℝ}
    (hzC : Cycles p z T) (hwC : Cycles p w T') (ha : 0 ≤ a) (hb : 0 ≤ b) (he : z a = w b) :
    z '' Ici 0 = w '' Ici 0 := by
  obtain ⟨hT, hz, hS, hx, hzp, -⟩ := hzC
  obtain ⟨hT', hw, -, -, hwp, -⟩ := hwC
  rw [← shift_preserves_orbit ha hT hzp, ← shift_preserves_orbit hb hT' hwp]
  apply image_congr
  apply forward_eq_of_initial (p := p)
  · exact fun t ht => HasDerivAt.comp_const_add a t (hz _ (add_nonneg ha ht))
  · exact fun t ht => HasDerivAt.comp_const_add b t (hw _ (add_nonneg hb ht))
  · simpa using hz.fst_pos hS ha
  · simpa using hz.snd_pos hS hx ha
  · simpa using he

private theorem later_visit {p : Params} {z : ℝ → ℝ × ℝ} (hz : p.IsSolution z)
    (hS : 0 < (z 0).1) (hx : 0 < (z 0).2) {β : ℝ → Plane}
    (homega : (⋂ s : ℝ, closure ((chart ∘ z) '' Ici s)) = range β)
    {O : Set (ℝ × ℝ)} (ho : IsOpen O) {s : ℝ} (hs : unchart (β s) ∈ O) (a : ℝ) (ha : 0 ≤ a) :
    ∃ t, a ≤ t ∧ z t ∈ O := by
  have h : β s ∈ closure ((chart ∘ z) '' Ici a) :=
    mem_iInter.mp (homega ▸ mem_range_self s) a
  have hun : Continuous unchart := by unfold unchart expPair; fun_prop
  obtain ⟨_, hq, t, ht, rfl⟩ := mem_closure_iff.mp h (unchart ⁻¹' O) (ho.preimage hun) hs
  exact ⟨t, ht, unchart_chart (hz.fst_pos hS (ha.trans ht)) (hz.snd_pos hS hx (ha.trans ht)) ▸ hq⟩

private theorem downward_crossing {F : ℝ → ℝ} {a b l : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ F t) (hhi : l < F a) (hlo : F b < l) :
    ∃ t ∈ Ioc a b, F t = l ∧ deriv F t ≤ 0 := by
  let K := Icc a b ∩ F ⁻¹' Iic l
  have hcont : ContinuousOn F (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  let t := sInf K
  have ht : t ∈ K := hK.sInf_mem ⟨b, ⟨hab, le_rfl⟩, hlo.le⟩
  have hat : a < t := lt_of_le_of_ne ht.1.1 (fun he => hhi.not_ge (he ▸ ht.2))
  have hpre (s : ℝ) (hs : s ∈ Ioo a t) : l < F s := lt_of_not_ge (fun hh =>
    hs.2.not_ge (csInf_le hK.bddBelow (show s ∈ K from ⟨⟨hs.1.le, hs.2.le.trans ht.1.2⟩, hh⟩)))
  have hFt : F t = l := le_antisymm ht.2 (ge_of_tendsto
    ((hd t ht.1).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t)))
    (mem_of_superset (Ioo_mem_nhdsLT hat) (fun s hs => (hpre s hs).le)))
  refine ⟨t, ⟨hat, ht.1.2⟩, hFt, le_of_tendsto
    (hasDerivAt_iff_tendsto_slope_left_right.mp (hd t ht.1).hasDerivAt).1 ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  rw [slope_def_field, hFt]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hpre s hs).le) (sub_nonpos.mpr hs.2.le)

private theorem upper_ray_late {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hz : p.IsSolution z) (hS : 0 < (z 0).1) (hx : 0 < (z 0).2)
    (hSK : (z 0).1 ≤ p.K) (hn : z 0 ≠ p.coexistenceEq) (a : ℝ) (ha : 0 ≤ a) :
    ∃ t, a < t ∧ (z t).1 = p.lam ∧ p.coexistenceEq.2 < (z t).2 := by
  obtain ⟨K, hk, hmz, hreg⟩ := regular_compact hm hK hz hS hx hSK hn
  obtain ⟨β, T, hT, hp, hd, hf, homega⟩ := omega_cycle hz hk hmz hreg
  have hcy := cycles_of_omega hT hp hd (hf 0)
  obtain ⟨s₁, _, hs₁⟩ := periodic_prey_below_lam hcy hm
  obtain ⟨s₂, _, hs₂⟩ := periodic_prey_exceeds_reflection hm (by linarith [p.a_pos, p.lam_pos hm])
    hcy.2.1 hcy.2.2.1 hcy.2.2.2.1 hT hcy.2.2.2.2.1 hcy.2.2.2.2.2
  have hhi : p.lam < (unchart (β s₂)).1 := by change _ < (unchart (β s₂)).1 at hs₂; linarith
  obtain ⟨u, hu, hU⟩ := later_visit hz hS hx homega (isOpen_Ioi.preimage continuous_fst) hhi a ha
  obtain ⟨v, hv, hV⟩ :=
    later_visit hz hS hx homega (isOpen_Iio.preimage continuous_fst) hs₁ u (ha.trans hu)
  obtain ⟨t, ht, hs, hle⟩ := downward_crossing (F := fun t => (z t).1) hv
    (fun t ht => (hz.hasDerivAt_fst (ha.trans (hu.trans ht.1))).differentiableAt) hU hV
  have ht₀ := ha.trans (hu.trans ht.1.le)
  have hpos := hz.fst_pos hS ht₀
  have h₁ : HasDerivAt (fun s => (z s).1) (p.field (z t)).1 t := hz.hasDerivAt_fst ht₀
  rw [h₁.deriv, prey_velocity p hpos, hs] at hle
  have hcoef :=
    div_pos (mul_pos (div_pos p.m_pos p.y_pos) (p.lam_pos hm)) (add_pos p.a_pos (p.lam_pos hm))
  have hxs : p.coexistenceEq.2 ≤ (z t).2 := sub_nonpos.mp (nonpos_of_mul_nonpos_right hle hcoef)
  refine ⟨t, hu.trans_lt ht.1, hs, lt_of_le_of_ne hxs fun hh => (hreg _ (hmz ht₀)).2.2 ?_⟩
  rw [field_eq p hm (add_pos p.a_pos hpos), hs, hh]
  simp

private def hitsUpper (p : Params) (z : ℝ → ℝ × ℝ) (t : ℝ) : Prop :=
  (z t).1 = p.lam ∧ p.coexistenceEq.2 < (z t).2

private def isFirstUpperReturn (p : Params) (z : ℝ → ℝ × ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ hitsUpper p z τ ∧ ∀ t, 0 < t → hitsUpper p z t → τ ≤ t

private theorem exists_first_upper_return {p : Params} {z : ℝ → ℝ × ℝ} (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hz : p.IsSolution z) (hu : hitsUpper p z 0) :
    ∃ τ, isFirstUpperReturn p z τ := by
  obtain ⟨hs, hhi⟩ := hu
  have hl := p.lam_pos hm
  have hlK : p.lam < p.K := by linarith [p.a_pos]
  have hS : 0 < (z 0).1 := hs ▸ hl
  have hx := (p.coexistenceEq_snd_pos hm hlK).trans hhi
  have hsk : (z 0).1 ≤ p.K := hs ▸ hlK.le
  have hn : z 0 ≠ p.coexistenceEq := fun h => hhi.ne (congrArg Prod.snd h).symm
  have hsign : (p.field (z 0)).1 < 0 := by
    rw [prey_velocity p hS, hs]
    apply mul_neg_of_pos_of_neg
      (div_pos (mul_pos (div_pos p.m_pos p.y_pos) hl) (add_pos p.a_pos hl))
    exact sub_neg.mpr hhi
  have hd : HasDerivAt (fun t => (z t).1) (p.field (z 0)).1 0 := hz.hasDerivAt_fst le_rfl
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (z t).1 < p.lam := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually_lt_const hsign,
      self_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field, hs, sub_zero] at ht
    have hneg := (div_lt_iff₀ (show 0 < t from htpos)).mp ht
    linarith
  obtain ⟨d, hd₀, hsep⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hlt
  let T := Ici d ∩ z ⁻¹' (({p.lam} : Set ℝ) ×ˢ Ici p.coexistenceEq.2)
  have hc : IsClosed T := (show ContinuousOn z (Ici d) from fun t ht =>
    (hz t (hd₀.le.trans ht)).continuousAt.continuousWithinAt).preimage_isClosed_of_isClosed
      isClosed_Ici (isClosed_singleton.prod isClosed_Ici)
  obtain ⟨t, htd, htS, htx⟩ := upper_ray_late hm hK hz hS hx hsk hn d hd₀.le
  have hT : T.Nonempty := ⟨t, htd.le, htS, htx.le⟩
  have hb : BddBelow T := ⟨d, fun _ h => h.1⟩
  have hmemb := hc.csInf_mem hT hb
  have ht₀ : 0 < sInf T := hd₀.trans_le hmemb.1
  have he : (z (sInf T)).1 = p.lam := hmemb.2.1
  have hxle : p.coexistenceEq.2 ≤ (z (sInf T)).2 := hmemb.2.2
  obtain ⟨K, -, hmz, hreg⟩ := regular_compact hm hK hz hS hx hsk hn
  have hxn : p.coexistenceEq.2 ≠ (z (sInf T)).2 := fun hh => (hreg _ (hmz ht₀.le)).2.2 (by
    rw [field_eq p hm (add_pos p.a_pos (hz.fst_pos hS ht₀.le)), he, hh]; simp)
  refine ⟨sInf T, ht₀,
    ⟨he, lt_of_le_of_ne hxle hxn⟩, fun s hpos hhit => csInf_le hb ⟨?_, hhit.1, hhit.2.le⟩⟩
  exact le_of_not_gt fun hu => (hsep ⟨hpos, hu⟩).ne hhit.1

private def returnRelation (p : Params) (x v : ℝ) : Prop :=
  ∃ (z : ℝ → ℝ × ℝ) (τ : ℝ), p.IsSolution z ∧ z 0 = (p.lam, x) ∧ isFirstUpperReturn p z τ ∧
    (z τ).2 = v

private theorem unique_return_height {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K)
    {x : ℝ} (hx : p.coexistenceEq.2 < x) : ∃! v, returnRelation p x v := by
  have hl := p.lam_pos hm
  have hx' := (p.coexistenceEq_snd_pos hm (by linarith [p.a_pos])).trans hx
  obtain ⟨z, hz₀, hz⟩ := exists_solution p (q := (p.lam, x)) hl hx'
  obtain ⟨τ, hτ⟩ := exists_first_upper_return hm hK hz (show hitsUpper p z 0 by
    simp only [hitsUpper, hz₀, true_and]; exact hx)
  refine ⟨(z τ).2, ⟨z, τ, hz, hz₀, hτ, rfl⟩, ?_⟩
  rintro v ⟨w, t, hw, hw₀, ht, rfl⟩
  have he := forward_eq_of_initial hz hw (hz₀ ▸ hl) (hz₀ ▸ hx') (hz₀.trans hw₀.symm)
  have hh (s : ℝ) (hs : 0 ≤ s) : hitsUpper p z s ↔ hitsUpper p w s := by
    simp only [hitsUpper, he hs]
  have h₁ := hτ.2.2 t ht.1 ((hh t ht.1.le).mpr ht.2.1)
  have h₂ := ht.2.2 τ hτ.1 ((hh τ hτ.1.le).mp hτ.2.1)
  rw [le_antisymm h₂ h₁, he hτ.1.le]

private noncomputable def upperReturnMap (p : Params) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ v, returnRelation p x v then h.choose else x

private theorem upperReturn_spec {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K)
    {x : ℝ} (hx : p.coexistenceEq.2 < x) :
    returnRelation p x (upperReturnMap p x) ∧ p.coexistenceEq.2 < upperReturnMap p x := by
  have h := (unique_return_height hm hK hx).exists
  have hr : returnRelation p x (upperReturnMap p x) := by
    simpa [upperReturnMap, h] using h.choose_spec
  refine ⟨hr, ?_⟩
  obtain ⟨z, τ, -, -, ht, he⟩ := hr
  exact he ▸ ht.2.1.2

private theorem fixed_point_gives_cycle {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K)
    {x : ℝ} (hx : p.coexistenceEq.2 < x) (hfix : upperReturnMap p x = x) :
    ∃ z T, z 0 = (p.lam, x) ∧ Cycles p z T := by
  obtain ⟨z, τ, hz, hz₀, hτ, he⟩ := (upperReturn_spec hm hK hx).1
  have hl := p.lam_pos hm
  have hx' := (p.coexistenceEq_snd_pos hm (by linarith [p.a_pos])).trans hx
  have hS : 0 < (z 0).1 := hz₀ ▸ hl
  have hX : 0 < (z 0).2 := hz₀ ▸ hx'
  have hret : z τ = z 0 := (Prod.ext hτ.2.1.1 (he.trans hfix)).trans hz₀.symm
  have hshift : p.IsSolution (fun t => z (τ + t)) :=
    fun t ht => HasDerivAt.comp_const_add τ t (hz _ (add_nonneg hτ.1.le ht))
  have hper := forward_eq_of_initial hz hshift hS hX (by simpa using hret.symm)
  refine ⟨z, τ, hz₀, hτ.1, hz, hS, hX, fun t ht => by simpa [add_comm] using (hper ht).symm, ?_⟩
  by_contra! hc
  have hzero := deriv_zero_of_constant_forward (t := 0) le_rfl (hz.hasDerivAt_fst le_rfl)
    (fun t ht => congrArg Prod.fst (hc t ht))
  change (p.field (z 0)).1 = 0 at hzero
  rw [prey_velocity p hS, hz₀] at hzero
  have hcoef := div_pos (mul_pos (div_pos p.m_pos p.y_pos) hl) (add_pos p.a_pos hl)
  exact (mul_neg_of_pos_of_neg hcoef (sub_neg.mpr (show isocline p p.lam < x from hx))).ne hzero

-- A smooth cutoff agrees with the field on a neighborhood of every forward trajectory for nearby
-- initial heights.
private theorem bounded_extension (p : Params) {M : ℝ} (hM : 0 < M) :
    ∃ G : (ℝ × ℝ) → ℝ × ℝ, ContDiff ℝ 1 G ∧ (∃ b : ℝ, ∀ q, ‖G q‖ ≤ b) ∧
      ∀ q ∈ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M, G =ᶠ[𝓝 q] p.field := by
  let o := (M / 2, M / 2)
  let χ : ContDiffBump o :=
    ⟨M / 2 + p.a / 4, M / 2 + p.a / 2, by linarith [p.a_pos], by linarith [p.a_pos]⟩
  let G (q : ℝ × ℝ) := χ q • p.field q
  have hc : ContDiff ℝ 1 G := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hn : p.a + q.1 ≠ 0
    · apply χ.contDiffAt.smul
      unfold Domains.Biology.Ecology.RosenzweigMacArthur.Params.field
      fun_prop (disch := first | exact hn | exact p.K_pos.ne' | exact p.y_pos.ne')
    · have hout : χ.rOut < dist q o := by
        change M / 2 + p.a / 2 < max |q.1 - M / 2| |q.2 - M / 2|
        have hzero := not_ne_iff.mp hn
        exact lt_of_lt_of_le (by linarith [neg_le_abs (q.1 - M / 2), p.a_pos]) (le_max_left _ _)
      apply (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq
      filter_upwards
        [(continuous_id.dist continuous_const).continuousAt.tendsto.eventually_const_lt hout] with
          y hy
      change χ.rOut < dist y o at hy
      simp [G, χ.zero_of_le_dist hy.le]
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall o χ.rOut).exists_bound_of_continuousOn hc.continuous.continuousOn
  refine ⟨G, hc, ⟨max C 0, fun q => ?_⟩, fun q hq => ?_⟩
  · by_cases h : q ∈ closedBall o χ.rOut
    · exact (hC q h).trans (le_max_left ..)
    · have h' := χ.zero_of_le_dist (lt_of_not_ge h).le
      simp [G, h']
  · have hdist : q ∈ ball o χ.rIn := by
      change max |q.1 - M / 2| |q.2 - M / 2| < M / 2 + p.a / 4
      rw [max_lt_iff, abs_lt, abs_lt]
      obtain ⟨⟨hs, hs'⟩, hx, hx'⟩ := hq
      constructor <;> constructor <;> linarith [p.a_pos]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hdist] with y hy
    change χ y = 1 at hy
    simp [G, hy]

private abbrev State := ℝ × ℝ

private structure SectionFlow (p : Params) (x : ℝ) where
  G : State → State
  F : ℝ × State → State
  smoothG : ContDiff ℝ 1 G
  smoothF : ContDiff ℝ 1 F
  init : ∀ q, F (0, q) = q
  vel : ∀ q t, HasDerivAt (fun s => F (s, q)) (G (F (t, q))) t
  agrees : ∀ᶠ y in 𝓝 x, ∀ t, 0 ≤ t → G =ᶠ[𝓝 (F (t, (p.lam, y)))] p.field

private theorem sectionFlow_exists {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K)
    {x : ℝ} (hx : p.coexistenceEq.2 < x) : Nonempty (SectionFlow p x) := by
  let X := p.y * max (p.lam + (x + 1) / p.y) (p.K * (p.γ + p.D₀) ^ 2 / (4 * p.γ * p.D₀))
  let M := max p.K X
  have hM : 0 < M := p.K_pos.trans_le (le_max_left ..)
  obtain ⟨G, hG, ⟨b, hb⟩, heg⟩ := bounded_extension p hM
  obtain ⟨φ, hi, hv, -⟩ := ODE.exists_global_flow_of_bounded hG.locallyLipschitz hb
  let F (q : ℝ × State) := φ q.1 q.2
  have hFc : ContDiffOn ℝ 1 F (univ ×ˢ univ) := ODE.contDiffOn_one_solutions (V := G) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ hG.contDiffOn (mapsTo_univ ..)
    (fun q _ => hi q) (fun q _ t _ => (hv q t).hasDerivWithinAt) trivial
  have hl := p.lam_pos hm
  have hlK : p.lam < p.K := by linarith [p.a_pos]
  have hx₀ := (p.coexistenceEq_snd_pos hm hlK).trans hx
  refine ⟨⟨G, F, hG, by apply contDiffOn_univ.mp; simpa using hFc, hi, hv, ?_⟩⟩
  filter_upwards [Ioo_mem_nhds hx₀ (show x < x + 1 by linarith)] with y hy
  obtain ⟨z, hz₀, hz⟩ := exists_solution p (q := (p.lam, y)) hl hy.1
  have hS : 0 < (z 0).1 := hz₀ ▸ hl
  have hX : 0 < (z 0).2 := hz₀ ▸ hy.1
  have hbox (t : ℝ) (ht : 0 ≤ t) : z t ∈ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M := by
    refine ⟨⟨(hz.fst_pos hS ht).le, ?_⟩, (hz.snd_pos hS hX ht).le, ?_⟩
    · have h := hz.fst_le_max hS hX ht; rw [hz₀] at h
      exact (h.trans (max_le hlK.le le_rfl)).trans (le_max_left ..)
    · have h := hz.snd_le_mul_max hS ht; rw [hz₀] at h
      apply h.trans ((le_max_right p.K X).trans' ?_)
      exact mul_le_mul_of_nonneg_left (max_le_max (add_le_add_right
        (div_le_div_of_nonneg_right hy.2.le p.y_pos.le) _) le_rfl) p.y_pos.le
  have he : EqOn z (fun t => F (t, (p.lam, y))) (Ici 0) :=
    eqOn_Ici_of_isIntegralCurveOn hG.locallyLipschitz
      (fun t ht => ((hz t ht).congr_deriv (heg _ (hbox t ht)).self_of_nhds.symm).hasDerivWithinAt)
      (fun t _ => (hv _ t).hasDerivWithinAt) (hz₀.trans (hi _).symm)
  intro t ht; rw [← show z t = F (t, (p.lam, y)) from he ht]; exact heg _ (hbox _ ht)

-- Transversality gives a differentiable hitting time. Compactness over one flight excludes an
-- earlier hit for neighboring starts.
private theorem implicit_time {f : ℝ × ℝ → ℝ} {a b d : ℝ} (hf : ContDiff ℝ 1 f)
    (hd : HasDerivAt (fun t => f (a, t)) d b) (hn : d ≠ 0) :
    ∃ τ : ℝ → ℝ, τ a = b ∧ DifferentiableAt ℝ τ a ∧
      (∀ᶠ y in 𝓝 a, f (y, τ y) = f (a, b)) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (a, b), f q = f (a, b) ↔ τ q.1 = q.2 := by
  let L := fderiv ℝ f (a, b)
  have hL : HasStrictFDerivAt f L (a, b) := hf.hasStrictFDerivAt one_ne_zero
  let B := L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hB : HasFDerivAt (fun t => f (a, t)) B b := by
    have h := hL.hasFDerivAt.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro s
    simp [B]
  have hBe : B 1 = d := hB.hasDerivAt.unique hd
  have hBi : B.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · apply ContinuousLinearMap.ext_ring
      simp [hBe, hn]
    · apply ContinuousLinearMap.ext_ring
      simp [hBe, hn]
  have hi := hL.eventually_apply_eq_iff_implicitFunctionOfProdDomain hBi
  exact ⟨_, hi.self_of_nhds.mp rfl,
    (hL.hasStrictFDerivAt_implicitFunctionOfProdDomain hBi).differentiableAt,
    hL.eventually_apply_implicitFunctionOfProdDomain hBi, hi⟩

private noncomputable def SectionFlow.trajectory {p : Params} {x : ℝ}
    (D : SectionFlow p x) (y t : ℝ) :=
  D.F (t, (p.lam, y))

private theorem SectionFlow.solution {p : Params} {x : ℝ} (D : SectionFlow p x) :
    ∀ᶠ y in 𝓝 x, p.IsSolution (D.trajectory y) := by
  filter_upwards [D.agrees] with y hy t ht
  exact (D.vel _ t).congr_deriv (hy _ ht).self_of_nhds

private theorem SectionFlow.local_hit {p : Params} {x t : ℝ} (D : SectionFlow p x)
    (ht : 0 ≤ t) (hh : hitsUpper p (D.trajectory x) t) (hm : p.D₀ < p.m) :
    ∃ τ : ℝ → ℝ, τ x = t ∧ DifferentiableAt ℝ τ x ∧
      (∀ᶠ y in 𝓝 x, (D.trajectory y (τ y)).1 = p.lam) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (x, t), (D.trajectory q.1 q.2).1 = p.lam ↔ τ q.1 = q.2 := by
  have hsol := D.solution.self_of_nhds
  have hS : 0 < (D.trajectory x t).1 := hh.1 ▸ p.lam_pos hm
  have hfst : HasDerivAt (fun s => (D.trajectory x s).1) (p.field (D.trajectory x t)).1 t :=
    hsol.hasDerivAt_fst ht
  have hneg : (p.field (D.trajectory x t)).1 < 0 := by
    rw [prey_velocity p hS]
    exact mul_neg_of_pos_of_neg
      (div_pos (mul_pos (div_pos p.m_pos p.y_pos) hS) (add_pos p.a_pos hS))
      (sub_neg.mpr (hh.1 ▸ hh.2))
  let f (q : ℝ × ℝ) := (D.trajectory q.1 q.2).1
  have hfc : ContDiff ℝ 1 f := by
    dsimp [f, trajectory]; exact contDiff_fst.comp (D.smoothF.comp (by fun_prop))
  simpa only [f, hh.1] using implicit_time hfc hfst hneg.ne

private theorem SectionFlow.return_germ {p : Params} {x : ℝ} (D : SectionFlow p x)
    (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) (hx : p.coexistenceEq.2 < x) :
    ∃ T τ, isFirstUpperReturn p (D.trajectory x) T ∧ τ x = T ∧ DifferentiableAt ℝ τ x ∧
      ∀ᶠ y in 𝓝 x, isFirstUpperReturn p (D.trajectory y) (τ y) ∧
        upperReturnMap p y = (D.trajectory y (τ y)).2 := by
  let z := D.trajectory
  have hi (y : ℝ) : z y 0 = (p.lam, y) := D.init _
  have hstart : hitsUpper p (z x) 0 := by simp [hitsUpper, hi, hx]
  have hz := D.solution.self_of_nhds
  obtain ⟨T, hT⟩ := exists_first_upper_return hm hK hz hstart
  obtain ⟨τ, hτ, hd, hh, hu⟩ := D.local_hit hT.1.le hT.2.1 hm
  obtain ⟨σ, hσ, _, _, hzero⟩ := D.local_hit le_rfl hstart hm
  have hσz : ∀ᶠ y in 𝓝 x, σ y = 0 := by
    have hmem : Tendsto (fun y : ℝ => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hmem.eventually hzero] with y hy
    exact hy.mp (congrArg Prod.fst (hi y))
  have htra : Continuous (fun q : ℝ × ℝ => z q.1 q.2) := D.smoothF.continuous.comp (by fun_prop)
  have htm (u : ℝ) : ContinuousAt (fun q : ℝ × ℝ => (q.1, q.2 * τ q.1)) (x, u) :=
    continuousAt_fst.prodMk (continuousAt_snd.mul (hd.continuousAt.comp continuousAt_fst))
  have hhpos : ∀ᶠ y in 𝓝 x, p.coexistenceEq.2 < (z y (τ y)).2 := by
    have hc := (continuous_snd.comp htra).continuousAt.comp (continuousAt_id.prodMk hd.continuousAt)
    apply hc.tendsto.eventually_const_lt
    change p.coexistenceEq.2 < (D.trajectory x (τ x)).2
    rw [hτ]; exact hT.2.1.2
  let S := ({p.lam} : Set ℝ) ×ˢ Ici p.coexistenceEq.2
  have hSc : IsClosed S := isClosed_singleton.prod isClosed_Ici
  have hl := p.lam_pos hm
  have hlK : p.lam < p.K := by linarith [p.a_pos]
  have hxp := (p.coexistenceEq_snd_pos hm hlK).trans hx
  have hne : z x 0 ≠ p.coexistenceEq :=
    fun he => hx.ne (congrArg Prod.snd ((hi x).symm.trans he)).symm
  obtain ⟨K, -, hmz, hreg⟩ :=
    regular_compact (z := z x) hm hK hz (hi x ▸ hl) (hi x ▸ hxp) (hi x ▸ hlK.le) hne
  have hull : ∀ᶠ y in 𝓝 x, ∀ u ∈ Icc (0 : ℝ) 1, hitsUpper p (z y) (u * τ y) →
      u * τ y = 0 ∨ u * τ y = τ y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu'
    rcases hu'.1.eq_or_lt with hh₀ | hh₀
    · subst u
      have hm' : Tendsto (fun q : ℝ × ℝ => (q.1, q.2 * τ q.1)) (𝓝 (x, 0)) (𝓝 (x, 0)) := by
        simpa using (htm 0).tendsto
      filter_upwards [hm'.eventually hzero,
        continuousAt_fst.tendsto.eventually hσz] with q hq hq₀ hh'
      exact Or.inl ((hq.mp hh'.1).symm.trans hq₀)
    rcases hu'.2.lt_or_eq with hh₁ | hh₁
    · have htu : 0 < u * T := mul_pos hh₀ hT.1
      have hlt : u * T < T := by simpa using mul_lt_mul_of_pos_right hh₁ hT.1
      have hnot : z x (u * T) ∉ S := by
        intro he
        have hS : (z x (u * T)).1 = p.lam := he.1
        have hX : p.coexistenceEq.2 ≤ (z x (u * T)).2 := he.2
        rcases hX.lt_or_eq with h | h
        · exact hlt.not_ge (hT.2.2 _ htu ⟨hS, h⟩)
        · apply (hreg _ (hmz htu.le)).2.2
          rw [field_eq p hm (hS ▸ add_pos p.a_pos hl), hS, h]; simp
      have hv := (htra.continuousAt.comp (htm u)).tendsto.eventually (hSc.isOpen_compl.mem_nhds
        (show z x (u * τ x) ∈ Sᶜ by simpa [hτ] using hnot))
      filter_upwards [hv] with q hq hh'
      exact (hq ⟨hh'.1, hh'.2.le⟩).elim
    · subst u
      have hm' : Tendsto (fun q : ℝ × ℝ => (q.1, q.2 * τ q.1)) (𝓝 (x, 1)) (𝓝 (x, T)) := by
        simpa [hτ] using (htm 1).tendsto
      filter_upwards [hm'.eventually hu] with q hq hh'
      exact Or.inr (hq.mp hh'.1).symm
  refine ⟨T, τ, hT, hτ, hd, ?_⟩
  filter_upwards [hull, hhpos, hh, D.solution, Ioi_mem_nhds hx,
    hd.continuousAt.tendsto.eventually_const_lt (show 0 < τ x from hτ ▸ hT.1)]
    with y hy hpos hpre hsol hy₀ hτy
  have hfirst : isFirstUpperReturn p (z y) (τ y) := by
    refine ⟨hτy, ⟨hpre, hpos⟩, fun t ht hhit => ?_⟩
    by_contra! hsmall
    have hu' : t / τ y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.le hτy.le, (div_le_one hτy).mpr hsmall.le⟩
    have eq := div_mul_cancel₀ t hτy.ne'
    have hh' := hy _ hu' (by rwa [eq])
    rw [eq] at hh'; exact hh'.elim ht.ne' hsmall.ne
  exact ⟨hfirst, (unique_return_height hm hK hy₀).unique (upperReturn_spec hm hK hy₀).1
    ⟨z y, τ y, hsol, hi y, hfirst, rfl⟩⟩

-- The wedge of the velocity and the variation with respect to the initial height satisfies a
-- scalar linear equation.
private def wedge (u v : State) : ℝ := u.1 * v.2 - u.2 * v.1
private noncomputable def trace₂ (L : State →L[ℝ] State) : ℝ := (L (1, 0)).1 + (L (0, 1)).2

private theorem wedge_trace (L : State →L[ℝ] State) (u v : State) :
    wedge (L u) v + wedge u (L v) = trace₂ L * wedge u v := by
  have decomp (w : State) : L w = w.1 • L (1, 0) + w.2 • L (0, 1) := by
    rw [← L.map_smul, ← L.map_smul, ← map_add]; congr 1; ext <;> simp
  simp only [decomp u, decomp v, trace₂, wedge, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

private theorem column_wedge_deriv {u v : ℝ → State} {L : State →L[ℝ] State} {t : ℝ}
    (hu : HasDerivAt u (L (u t)) t) (hv : HasDerivAt v (L (v t)) t) :
    HasDerivAt (fun s => wedge (u s) (v s)) (trace₂ L * wedge (u t) (v t)) t := by
  have u₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := u t)).comp_hasDerivAt t hu
  have u₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := u t)).comp_hasDerivAt t hu
  have v₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := v t)).comp_hasDerivAt t hv
  have v₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := v t)).comp_hasDerivAt t hv
  apply ((u₁.mul v₂).sub (u₂.mul v₁)).congr_deriv
  rw [← wedge_trace]
  simp only [wedge, Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

private noncomputable def SectionFlow.variation {p : Params} {x : ℝ}
    (D : SectionFlow p x) (t : ℝ) : State :=
  fderiv ℝ (fun q => D.F (t, q)) (p.lam, x) (0, 1)

private theorem SectionFlow.wronskian {p : Params} {x T : ℝ} (D : SectionFlow p x) (hT : 0 ≤ T) :
    wedge (D.G (D.trajectory x T)) (D.variation T) = (D.G (p.lam, x)).1 *
      Real.exp (∫ t in 0..T, trace₂ (fderiv ℝ D.G (D.trajectory x t))) := by
  let z := D.trajectory x
  let g (t : ℝ) := trace₂ (fderiv ℝ D.G (z t))
  let W (t : ℝ) := wedge (D.G (z t)) (D.variation t)
  have hθ (q : State) (_ : q ∈ (univ : Set State)) :
      IsIntegralCurveOn (fun s => D.F (s, q)) (fun _ => D.G) univ :=
        fun s _ => (D.vel q s).hasDerivWithinAt
  have hv (t : ℝ) : HasDerivAt D.variation (fderiv ℝ D.G (z t) (D.variation t)) t :=
    ODE.hasDerivAt_fderiv_solutions_apply (θ := D.F) (t₀ := 0) isOpen_univ isOpen_univ isOpen_univ
      ordConnected_univ D.smoothG.contDiffOn (mapsTo_univ ..)
        (fun q _ => D.init q) hθ trivial trivial trivial _
  have hw (t : ℝ) : HasDerivAt W (g t * W t) t := column_wedge_deriv
    (((D.smoothG.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (D.vel _ t)) (hv t)
  have hz : Continuous z := continuous_iff_continuousAt.mpr (fun t => (D.vel _ t).continuousAt)
  have hc : Continuous g := by
    have hf := D.smoothG.continuous_fderiv one_ne_zero
    unfold g trace₂
    fun_prop
  have hsol := MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt hc.continuousOn
    (fun t _ => hw t) T (right_mem_Icc.mpr hT)
  have he : D.variation 0 = (0, 1) := by unfold variation; simp [D.init]
  have hw₀ : W 0 = (D.G (p.lam, x)).1 := by dsimp [W, z, trajectory]; rw [he, D.init]; simp [wedge]
  exact hsol.trans (by rw [hw₀])

private theorem trace_field {p : Params} {G : State → State} {q : State}
    (hs : DifferentiableAt ℝ G q)
    (he : G =ᶠ[𝓝 q] p.field) : trace₂ (fderiv ℝ G q) = divField p q := by
  have h₁ :=
    hs.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
  have h₂ :=
    hs.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := G q)).comp_hasDerivAt q.1 h₁
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := G q)).comp_hasDerivAt q.2 h₂
  have he₁ : (fun s => (p.field (s, q.2)).1) =ᶠ[𝓝 q.1] (fun s => (G (s, q.2)).1) := by
    filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y :=
      q.2))).tendsto.eventually he] with s h
    exact congrArg Prod.fst h.symm
  have he₂ : (fun v => (p.field (q.1, v)).2) =ᶠ[𝓝 q.2] (fun v => (G (q.1, v)).2) := by
    filter_upwards [((continuousAt_const (y :=
      q.1)).prodMk continuousAt_id).tendsto.eventually he] with s h
    exact congrArg Prod.snd h.symm
  unfold trace₂ divField
  rw [(hx.congr_of_eventuallyEq he₁).deriv, (hy.congr_of_eventuallyEq he₂).deriv]
  rfl

private theorem SectionFlow.variable_time {p : Params} {x : ℝ} (D : SectionFlow p x)
    {τ : ℝ → ℝ} (hd : DifferentiableAt ℝ τ x) : HasDerivAt (fun y => D.trajectory y (τ y))
      (deriv τ x • D.G (D.trajectory x (τ x)) + D.variation (τ x)) x := by
  have hθ (q : State) (_ : q ∈ (univ : Set State)) :
      IsIntegralCurveOn (fun s => D.F (s, q)) (fun _ => D.G) univ :=
        fun s _ => (D.vel q s).hasDerivWithinAt
  have hf := ODE.hasFDerivAt_solutions (θ := D.F) (t₀ := 0) (t := τ x) (x := (p.lam, x))
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ D.smoothG.contDiffOn (mapsTo_univ ..)
    (fun q _ => D.init q) hθ trivial trivial trivial
  have hinit := ODE.hasFDerivAt_solutions_initial (θ := D.F) (t₀ := 0) (t := τ x) (x := (p.lam, x))
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ D.smoothG.contDiffOn (mapsTo_univ ..)
    (fun q _ => D.init q) hθ trivial trivial trivial
  apply (hf.comp_hasDerivAt x
    (hd.hasDerivAt.prodMk ((hasDerivAt_const x p.lam).prodMk (hasDerivAt_id' x)))).congr_deriv
  simp [variation, trajectory, hinit.fderiv, ContinuousLinearMap.coprod_apply]

private theorem predator_velocity_on_section (p : Params) (hm : p.D₀ < p.m) (v : ℝ) :
    (p.field (p.lam, v)).2 = 0 := by
  change v * (p.m * p.lam / (p.a + p.lam) - p.D₀) = 0
  rw [p.rate_sub_eq hm (add_pos p.a_pos (p.lam_pos hm))]; simp

private theorem upper_return_multiplier {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K)
    {x : ℝ} (hx : p.coexistenceEq.2 < x) : ∃ z T, p.IsSolution z ∧ z 0 = (p.lam, x) ∧
      isFirstUpperReturn p z T ∧ z T = (p.lam, upperReturnMap p x) ∧
      HasDerivAt (upperReturnMap p) ((p.field (z 0)).1 / (p.field (z T)).1 *
        Real.exp (∫ t in 0..T, divField p (z t))) x := by
  obtain ⟨D⟩ := sectionFlow_exists hm hK hx
  let z := D.trajectory x
  obtain ⟨T, τ, hfirst, hτ, hd, hP⟩ := D.return_germ hm hK hx
  have h₀ : z 0 = (p.lam, x) := D.init _
  have he : z T = (p.lam, upperReturnMap p x) :=
    Prod.ext hfirst.2.1.1 (by simpa [hτ] using hP.self_of_nhds.2.symm)
  have hf (t : ℝ) (ht : 0 ≤ t) : D.G (z t) = p.field (z t) :=
    (D.agrees.self_of_nhds _ ht).self_of_nhds
  have hG₂ : (D.G (z T)).2 = 0 := by
    rw [hf T hfirst.1.le, he]
    exact predator_velocity_on_section p hm _
  have hG₁ : (p.field (z T)).1 < 0 := by
    have hl := p.lam_pos hm
    rw [he, prey_velocity p hl]
    apply mul_neg_of_pos_of_neg
      (div_pos (mul_pos (div_pos p.m_pos p.y_pos) hl) (add_pos p.a_pos hl))
    exact sub_neg.mpr (upperReturn_spec hm hK hx).2
  have heI : (∫ t in 0..T, trace₂ (fderiv ℝ D.G (z t))) = ∫ t in 0..T, divField p (z t) :=
    intervalIntegral.integral_congr fun t ht => trace_field (D.smoothG.differentiable one_ne_zero _)
      (D.agrees.self_of_nhds _ (by rw [uIcc_of_le hfirst.1.le] at ht; exact ht.1))
  have hW := D.wronskian hfirst.1.le
  change (D.G (z T)).1 * (D.variation T).2 - (D.G (z T)).2 * (D.variation T).1 =
    (D.G (p.lam, x)).1 * Real.exp (∫ t in 0..T, trace₂ (fderiv ℝ D.G (z t))) at hW
  rw [hG₂, zero_mul, sub_zero, ← h₀, hf 0 le_rfl, hf T hfirst.1.le, heI] at hW
  have hV := (hasFDerivAt_snd (𝕜 := ℝ) (p := z (τ x))).comp_hasDerivAt x (D.variable_time hd)
  refine ⟨z, T, D.solution.self_of_nhds, h₀, hfirst, he,
    (hV.congr_of_eventuallyEq (hP.mono fun y hy => hy.2)).congr_deriv ?_⟩
  change deriv τ x * (D.G (z (τ x))).2 + (D.variation (τ x)).2 = _
  rw [hτ, hG₂, mul_zero, zero_add, div_mul_eq_mul_div, eq_div_iff hG₁.ne, mul_comm]
  exact hW

private theorem first_speed_neg {p : Params} (hm : p.D₀ < p.m)
    {x : ℝ} (hx : p.coexistenceEq.2 < x) :
    (p.field (p.lam, x)).1 < 0 := by
  have hl := p.lam_pos hm
  rw [prey_velocity p hl]
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos (div_pos p.m_pos p.y_pos) hl) (add_pos p.a_pos hl))
    (sub_neg.mpr hx)

private theorem upperReturn_inc {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) :
    StrictMonoOn (upperReturnMap p) (Ioi p.coexistenceEq.2) ∧
    ∀ x ∈ Ioi p.coexistenceEq.2, DifferentiableAt ℝ (upperReturnMap p) x := by
  have hd (x : ℝ) (hx : p.coexistenceEq.2 < x) : DifferentiableAt ℝ (upperReturnMap p) x ∧
      0 < deriv (upperReturnMap p) x := by
    obtain ⟨z, T, -, h₀, -, he, h⟩ := upper_return_multiplier hm hK hx
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv, h₀, he]
    exact mul_pos (div_pos_of_neg_of_neg (first_speed_neg hm hx)
      (first_speed_neg hm (upperReturn_spec hm hK hx).2)) (Real.exp_pos _)
  exact ⟨strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx =>
    (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).2), fun x hx => (hd x hx).1⟩

private theorem forward_orbit_compact {p : Params} {z : ℝ → State} {T : ℝ} (hc : Cycles p z T) :
    IsCompact (z '' Ici 0) := by
  obtain ⟨hT, hz, -, -, hp, -⟩ := hc
  have iter (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : z (s + n * T) = z s := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hp _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)), ih]
  have hEq : z '' Ici 0 = z '' Icc 0 T := by
    apply Subset.antisymm _ (image_mono Icc_subset_Ici_self)
    rintro _ ⟨t, ht, rfl⟩
    let n := ⌊t / T⌋₊
    have h₁ : (n : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
    have h₂ : t < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
    refine ⟨t - n * T, ⟨sub_nonneg.mpr h₁, by linarith⟩, ?_⟩
    simpa using (iter _ (sub_nonneg.mpr h₁) n).symm
  rw [hEq]
  exact isCompact_Icc.image_of_continuousOn (fun t ht =>
    (hz t ht.1).continuousAt.continuousWithinAt)

private theorem no_eq_on_cycle {p : Params} {z : ℝ → State} {T : ℝ} (hc : Cycles p z T)
    (hm : p.D₀ < p.m) : p.coexistenceEq ∉ z '' Ici 0 := by
  obtain ⟨hT, hz, hs, hx, hp, hn⟩ := hc
  rintro ⟨t, ht, he⟩
  have hzero : p.field p.coexistenceEq = 0 := by
    rw [field_eq p hm (add_pos p.a_pos (p.lam_pos hm))]
    simp [show p.coexistenceEq.1 = p.lam from rfl]
  have hs' : p.IsSolution (fun s => z (t + s)) :=
    fun s h => HasDerivAt.comp_const_add t s (hz _ (add_nonneg ht h))
  have hconst : p.IsSolution (fun _ => p.coexistenceEq) :=
    fun s _ => hzero ▸ hasDerivAt_const s p.coexistenceEq
  have hE := forward_eq_of_initial hs' hconst (by simpa using hz.fst_pos hs ht)
    (by simpa using hz.snd_pos hs hx ht) (by simpa using he)
  have hr := shift_preserves_orbit ht hT hp
  have hsame (s : ℝ) (hs : 0 ≤ s) : z s = p.coexistenceEq := by
    obtain ⟨r, hr', he'⟩ := hr.symm.subset (mem_image_of_mem z hs); exact he'.symm.trans (hE hr')
  obtain ⟨s, h, hne⟩ := hn
  exact hne ((hsame s h).trans (hsame 0 le_rfl).symm)

-- Each periodic orbit has a compact invariant set of section heights. Its least height moves
-- upwards, so its set of heights that move upwards has a greatest element, a fixed point.
private theorem fixed_on_compact {P : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (hp : MapsTo P K K) (hmono : MonotoneOn P K) (hc : ContinuousOn P K) : ∃ x ∈ K, P x = x := by
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
  let A := {x ∈ K | x ≤ P x}
  have hA : IsCompact A := by
    have hclosed := (hc.sub continuous_id.continuousOn).preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_Ici (a := (0 : ℝ)))
    apply hK.of_isClosed_subset _ (show A ⊆ K from fun _ h => h.1)
    convert hclosed using 1
    ext x; simp [A, sub_nonneg]
  obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn ⟨x₀, hx₀, hmin (hp hx₀)⟩ continuous_id.continuousOn
  have hx' : P x ∈ A := ⟨hp hx.1, hmono hx.1 (hp hx.1) hx.2⟩
  exact ⟨x, hx.1, le_antisymm (hmax hx') hx.2⟩

private theorem cycle_has_fixed_height {p : Params} {z : ℝ → State} {T : ℝ} (hc : Cycles p z T)
    (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) :
    ∃ v, p.coexistenceEq.2 < v ∧ (p.lam, v) ∈ z '' Ici 0 ∧ upperReturnMap p v = v := by
  let O := z '' Ici 0
  let S := ({p.lam} : Set ℝ) ×ˢ Ici p.coexistenceEq.2
  let K := Prod.snd '' (O ∩ S)
  have hKc : IsCompact K := ((forward_orbit_compact hc).inter_right
    (isClosed_singleton.prod isClosed_Ici)).image continuous_snd
  have hmem (v : ℝ) : v ∈ K ↔ (p.lam, v) ∈ O ∧ p.coexistenceEq.2 ≤ v := by
    constructor
    · rintro ⟨q, ⟨ho, hs, hv⟩, rfl⟩
      have he : p.lam = q.1 := Eq.symm (show q.1 = p.lam from hs)
      exact ⟨by simpa [he] using ho, hv⟩
    · rintro ⟨ho, hx⟩; exact ⟨_, ⟨ho, rfl, hx⟩, rfl⟩
  have hno := no_eq_on_cycle hc hm
  have hgt (v : ℝ) (hv : v ∈ K) : p.coexistenceEq.2 < v := by
    obtain ⟨ho, hle⟩ := (hmem v).mp hv
    exact lt_of_le_of_ne hle (fun h => hno (show (p.lam, p.coexistenceEq.2) ∈ O by rwa [h]))
  have hl := p.lam_pos hm
  have hlK : p.lam < p.K := by linarith [p.a_pos]
  obtain ⟨s, hs, hsl⟩ := periodic_prey_below_lam hc hm
  have hsol := hc.2.1
  let u := fun t => z (s + t)
  have hu : p.IsSolution u := fun t ht => HasDerivAt.comp_const_add s t (hsol _ (add_nonneg hs ht))
  have hu₀ : u 0 = z s := by simp [u]
  have hne : u 0 ≠ p.coexistenceEq := fun h => hno ⟨s, hs, hu₀.symm.trans h⟩
  obtain ⟨t, ht, hS, hx⟩ := upper_ray_late hm hK hu (hu₀ ▸ hsol.fst_pos hc.2.2.1 hs)
    (hu₀ ▸ hsol.snd_pos hc.2.2.1 hc.2.2.2.1 hs) (hu₀ ▸ (hsl.trans hlK).le) hne 0 le_rfl
  have hKn : K.Nonempty :=
    ⟨(u t).2, ⟨u t, ⟨mem_image_of_mem z (add_nonneg hs ht.le), hS, hx.le⟩, rfl⟩⟩
  have hp : MapsTo (upperReturnMap p) K K := by
    intro v hv
    obtain ⟨w, τ, hw, hw₀, hτ, he⟩ := (upperReturn_spec hm hK (hgt v hv)).1
    obtain ⟨t₀, ht₀, htV⟩ := ((hmem v).mp hv).1
    have hsw : p.IsSolution (fun r => z (t₀ + r)) :=
      fun t ht => HasDerivAt.comp_const_add t₀ t (hsol _ (add_nonneg ht₀ ht))
    have hE :=
      forward_eq_of_initial hw hsw (hw₀ ▸ hl)
        (hw₀ ▸ (p.coexistenceEq_snd_pos hm hlK).trans (hgt v hv))
      (by simpa only [add_zero] using hw₀.trans htV.symm) hτ.1.le
    exact (hmem _).mpr ⟨⟨t₀ + τ, add_nonneg ht₀ hτ.1.le, hE.symm.trans (Prod.ext hτ.2.1.1 he)⟩,
      (upperReturn_spec hm hK (hgt v hv)).2.le⟩
  have hP := upperReturn_inc hm hK
  obtain ⟨v, hv, hh⟩ := fixed_on_compact hKc hKn hp (hP.1.monotoneOn.mono fun y hy => hgt y hy)
    (fun y hy => (hP.2 y (hgt y hy)).continuousAt.continuousWithinAt)
  exact ⟨v, hgt v hv, ((hmem v).mp hv).1, hh⟩

private theorem fixed_return_deriv {p : Params} (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K)
    {x : ℝ} (hx : p.coexistenceEq.2 < x) (hfix : upperReturnMap p x = x) :
    ∃ z T, Cycles p z T ∧ z 0 = (p.lam, x) ∧ isFirstUpperReturn p z T ∧
      deriv (upperReturnMap p) x = Real.exp (∫ t in 0..T, divField p (z t)) := by
  obtain ⟨z, T, hz, hz₀, hT, hzT, hd⟩ := upper_return_multiplier hm hK hx
  obtain ⟨w, T', hw₀, hw⟩ := fixed_point_gives_cycle hm hK hx hfix
  have hS := hw.2.2.1
  have hX := hw.2.2.2.1
  have he := forward_eq_of_initial hw.2.1 hz hS hX (hw₀.trans hz₀.symm)
  have hstart : z T = z 0 := by rw [hzT, hz₀, hfix]
  have hav : p.IsSolution (fun t => z (T + t)) :=
    fun t ht => HasDerivAt.comp_const_add T t (hz _ (add_nonneg hT.1.le ht))
  have hp :=
    forward_eq_of_initial hz hav (he le_rfl ▸ hS) (he le_rfl ▸ hX) (by simpa using hstart.symm)
  obtain ⟨s, hs, hn⟩ := hw.2.2.2.2.2
  refine ⟨z, T, ⟨hT.1, hz, he le_rfl ▸ hS, he le_rfl ▸ hX,
    fun t ht => by simpa [add_comm] using (hp ht).symm, s, hs,
      (he hs ▸ he le_rfl ▸ hn)⟩, hz₀, hT, ?_⟩
  rw [hd.deriv, hstart, hz₀, div_self (first_speed_neg hm hx).ne, one_mul]

private theorem orbit_uniqueness_of_negative {p : Params} (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K)
    (hneg : ∀ z T, Cycles p z T → hitsUpper p z 0 → isFirstUpperReturn p z T →
      (∫ t in 0..T, divField p (z t)) < 0) {c w : ℝ → State} {T U : ℝ}
    (hc : Cycles p c T) (hw : Cycles p w U) : w '' Ici 0 = c '' Ici 0 := by
  obtain ⟨x, hx, hcX, hxP⟩ := cycle_has_fixed_height hc hm hK
  obtain ⟨y, hy, hwY, hyP⟩ := cycle_has_fixed_height hw hm hK
  have hlt (v : ℝ) (hv : p.coexistenceEq.2 < v) (hp : upperReturnMap p v = v) : deriv
    (upperReturnMap p) v < 1 := by
    obtain ⟨z, t, hzt, he, ht, hd⟩ := fixed_return_deriv hm hK hv hp
    rw [hd, Real.exp_lt_one_iff]
    exact hneg z t hzt (by simp only [hitsUpper, he, true_and]; exact hv) ht
  have hnot (a b : ℝ) (ha : p.coexistenceEq.2 < a) (hab : a < b) := no_second_fixed_point hab
    (fun v h => (upperReturn_inc hm hK).2 v (ha.trans_le h.1)) (fun v h => hlt v (ha.trans_le h.1))
  have heq : x = y := le_antisymm (le_of_not_gt fun h => hnot y x hy h hyP hxP)
    (le_of_not_gt fun h => hnot x y hx h hxP hyP)
  obtain ⟨a, ha, haz⟩ := hcX
  obtain ⟨b, hb, hbw⟩ := hwY
  apply orbit_eq_of_meeting hw hc hb ha
  rw [hbw, haz, heq]

private theorem slope_sides {f : ℝ → ℝ} {c d : ℝ} (h : HasDerivAt f d c) (hd : 0 < d) :
    (∀ᶠ s in 𝓝[<] c, f s < f c) ∧ ∀ᶠ s in 𝓝[>] c, f c < f s := by
  have hh := hasDerivAt_iff_tendsto_slope_left_right.mp h
  constructor
  · filter_upwards [hh.1.eventually_const_lt hd, self_mem_nhdsWithin] with s hs hsc
    rw [slope_def_field] at hs
    obtain h | h := div_pos_iff.mp hs
    · exact (sub_pos.mp h.2).not_gt hsc |>.elim
    · exact sub_neg.mp h.1
  · filter_upwards [hh.2.eventually_const_lt hd, self_mem_nhdsWithin] with s hs hsc
    rw [slope_def_field] at hs
    exact sub_pos.mp ((div_pos_iff.mp hs).resolve_right (fun h => (sub_pos.mpr hsc).not_gt h.2)).1

private theorem upcross_signs {a b c : ℝ} {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, DifferentiableAt ℝ f s) (hsg : ∀ s ∈ Ioo a b, f s = 0 → 0 < deriv f s)
    (hc : c ∈ Ioo a b) (h₀ : f c = 0) : (∀ s ∈ Ioo a c, f s < 0) ∧ ∀ s ∈ Ioo c b, 0 < f s := by
  have single (u v : ℝ) (hu : a < u) (huv : u < v) (hv : v < b) (hzero : f u = 0) : f v ≠ 0 := by
    let P (s : ℝ) := s - f s
    have hP (s : ℝ) (hs : s ∈ Icc u v) : HasDerivAt P (1 - deriv f s) s :=
      (hasDerivAt_id' s).sub (hd s ⟨hu.trans_le hs.1, hs.2.trans_lt hv⟩).hasDerivAt
    have hne := no_second_fixed_point huv (fun s hs => (hP s hs).differentiableAt) (fun s hs h => by
      have hfs : f s = 0 := by change s - f s = s at h; linarith
      rw [(hP s hs).deriv]
      linarith [hsg _ ⟨hu.trans_le hs.1, hs.2.trans_lt hv⟩ hfs]) (by simp [P, hzero])
    intro h; exact hne (by simp [P, h])
  obtain ⟨hbefore, hafter⟩ := slope_sides (hd c hc).hasDerivAt (hsg c hc h₀)
  constructor
  · intro s hs
    by_contra! hnonneg
    obtain ⟨u, hneg, hu⟩ := (hbefore.and (Ioo_mem_nhdsLT hs.2)).exists
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hu.1.le (hcont.mono
      (Icc_subset_Icc hs.1.le (hu.2.trans hc.2).le)) (show (0 : ℝ) ∈ Icc
        (f u) (f s) from ⟨h₀ ▸ hneg.le, hnonneg⟩)
    exact single r c (hs.1.trans_le hr.1) (hr.2.trans_lt hu.2) hc.2 he h₀
  · intro s hs
    by_contra! hnonpos
    obtain ⟨u, hpos, hu⟩ := (hafter.and (Ioo_mem_nhdsGT hs.1)).exists
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hu.2.le (hcont.mono
      (Icc_subset_Icc (hc.1.trans hu.1).le hs.2.le)) (show (0 : ℝ) ∈ Icc
        (f s) (f u) from ⟨hnonpos, h₀ ▸ hpos.le⟩)
    exact single c r hc.1 (hu.1.trans_le hr.1) (hr.2.trans_lt hs.2) h₀ he

private noncomputable def nullGap (p : Params) (z : ℝ → State) (t : ℝ) : ℝ :=
    (z t).2 - isocline p (z t).1

private theorem gap_diff {p : Params} {z : ℝ → State} (hz : p.IsSolution z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (nullGap p z) ((p.field (z t)).2 - isoclineSlope p (z t).1 * (p.field (z t)).1) t :=
  (hz.hasDerivAt_snd ht).sub ((isocline_deriv p _).comp t (hz.hasDerivAt_fst ht))

-- On a first-return cycle there is just one lower crossing. The signs at nullcline crossings then
-- give exactly two prey turning points.
private theorem lower_cross_once {p : Params} {z : ℝ → State} {T : ℝ} (hc : Cycles p z T)
    (hm : p.D₀ < p.m) (hu : hitsUpper p z 0) (hf : isFirstUpperReturn p z T) :
    ∃ J ∈ Ioo 0 T, (z J).1 = p.lam ∧ (z J).2 < p.coexistenceEq.2 ∧
      (∀ t ∈ Ioo 0 J, (z t).1 < p.lam) ∧ ∀ t ∈ Ioo J T, p.lam < (z t).1 := by
  let S (t : ℝ) := (z t).1
  have hsol := hc.2.1
  have hl := p.lam_pos hm
  have h0 : z 0 = (p.lam, (z 0).2) := Prod.ext hu.1 rfl
  have hT := hc.1
  have hT₀ : z T = z 0 := by simpa using hc.2.2.2.2.1 0 le_rfl
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt S (p.field (z t)).1 t := hsol.hasDerivAt_fst ht
  have hn : (p.field (z 0)).1 < 0 := h0 ▸ first_speed_neg hm hu.2
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) (hs : S t = p.lam) : (z t).2 < p.coexistenceEq.2 := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · exact no_eq_on_cycle hc hm ⟨t, ht.1.le, Prod.ext hs h.symm⟩
    · exact ht.2.not_ge (hf.2.2 t ht.1 ⟨hs, h⟩)
  have hneg0 := (slope_sides (hd 0 le_rfl).neg (neg_pos.mpr hn)).2
  have hnegT := (slope_sides (hd T hT.le).neg (neg_pos.mpr (hT₀ ▸ hn))).1
  obtain ⟨a, hSa, ha⟩ := (hneg0.and (Ioo_mem_nhdsGT (half_pos hT))).exists
  obtain ⟨b, hSb, hb⟩ := (hnegT.and (Ioo_mem_nhdsLT (half_lt_self hT))).exists
  have hSc : ContinuousOn S (Icc 0 T) := fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
  have hSa' : S a < p.lam := (neg_lt_neg_iff.mp hSa).trans_eq hu.1
  have hSb' : p.lam < S b := by
    have hh := neg_lt_neg_iff.mp hSb
    change S T < S b at hh
    simpa [S, hT₀, hu.1] using hh
  obtain ⟨J, hJ, heq⟩ := intermediate_value_Icc (ha.2.trans hb.1).le
    (hSc.mono (Icc_subset_Icc ha.1.le hb.2.le))
      (show p.lam ∈ Icc (S a) (S b) from ⟨hSa'.le, hSb'.le⟩)
  have hj : J ∈ Ioo 0 T := ⟨ha.1.trans_le hJ.1, hJ.2.trans_lt hb.2⟩
  let f := fun t => S t - p.lam
  have hdf (t : ℝ) (ht : t ∈ Ioo 0 T) := (hd t ht.1.le).sub_const p.lam
  have hsign (t : ℝ) (ht : t ∈ Ioo 0 T) (h : f t = 0) : 0 < deriv f t := by
    have hs := sub_eq_zero.mp h
    have hgt := he t ht hs
    change (z t).1 = p.lam at hs
    rw [(hdf t ht).deriv, prey_velocity p (hs ▸ hl), hs]
    exact mul_pos (div_pos (mul_pos (div_pos p.m_pos p.y_pos) hl) (add_pos p.a_pos hl))
      (sub_pos.mpr hgt)
  obtain ⟨h₁, h₂⟩ := upcross_signs (f := f) (hSc.sub continuousOn_const) (fun t ht =>
    (hdf t ht).differentiableAt)
    hsign hj (sub_eq_zero.mpr heq)
  exact ⟨J, hj, heq, he J hj heq, fun t ht => sub_neg.mp (h₁ t ht),
    fun t ht => sub_pos.mp (h₂ t ht)⟩

private theorem split_upcross {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t) (hsg : ∀ t ∈ Ioo a b, f t = 0 → 0 < deriv f t)
    (ha : f a < 0) (hb : 0 < f b) : ∃ c ∈ Ioo a b, f c = 0 ∧
      (∀ s ∈ Ioo a c, f s < 0) ∧ ∀ s ∈ Ioo c b, 0 < f s := by
  obtain ⟨c, hc, h₀⟩ :=
    intermediate_value_Icc hab.le hcont (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  have hh : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 (fun h => ha.ne (h ▸ h₀)),
    lt_of_le_of_ne hc.2 (fun h => hb.ne' (h ▸ h₀))⟩
  exact ⟨c, hh, h₀, upcross_signs hcont hd hsg hh h₀⟩

private theorem two_turns {p : Params} {z : ℝ → State} {T : ℝ} (hc : Cycles p z T)
    (hm : p.D₀ < p.m) (hu : hitsUpper p z 0) (hf : isFirstUpperReturn p z T) :
    ∃ L R, 0 < L ∧ L < R ∧ R < T ∧ nullGap p z L = 0 ∧ nullGap p z R = 0 ∧
      (∀ s ∈ Ioo L R, nullGap p z s < 0) ∧ (∀ s ∈ Ioo R (T + L), 0 < nullGap p z s) := by
  let H := nullGap p z
  obtain ⟨J, hj, hS, hX, hl, hr⟩ := lower_cross_once hc hm hu hf
  have hT : z T = z 0 := by simpa using hc.2.2.2.2.1 0 le_rfl
  have h₀ : 0 < H 0 := by dsimp [H, nullGap]; rw [hu.1]; exact sub_pos.mpr hu.2
  have hJ : H J < 0 := by dsimp [H, nullGap]; rw [hS]; exact sub_neg.mpr hX
  have hTT : 0 < H T := by simpa [H, nullGap, hT] using h₀
  have hcont : ContinuousOn H (Ici 0) := fun t ht =>
    (gap_diff hc.2.1 ht).continuousAt.continuousWithinAt
  have hsign (t : ℝ) (ht : 0 ≤ t) (hz : H t = 0) : deriv H t =
      (z t).2 * ((p.m - p.D₀) * ((z t).1 - p.lam) / (p.a + (z t).1)) := by
    have hs := hc.2.1.fst_pos hc.2.2.1 ht
    have he : (p.field (z t)).1 = 0 := by rw [prey_velocity p hs, sub_eq_zero.mp hz]; simp
    rw [(gap_diff hc.2.1 ht).deriv, he, mul_zero, sub_zero]
    change (z t).2 * _ = _
    rw [pred_rate_factored hm hs]
  have hss (t : ℝ) (ht : 0 ≤ t) := hc.2.1.snd_pos hc.2.2.1 hc.2.2.2.1 ht
  have hsS (t : ℝ) (ht : 0 ≤ t) := add_pos p.a_pos (hc.2.1.fst_pos hc.2.2.1 ht)
  obtain ⟨L, hL, hzL, hbef, haft⟩ := split_upcross (f := fun t => -H t) hj.1
    (hcont.neg.mono Icc_subset_Ici_self) (fun t ht =>
      (gap_diff hc.2.1 ht.1.le).neg.differentiableAt)
    (fun t ht he => by rw [deriv.fun_neg, neg_pos, hsign t ht.1.le (neg_eq_zero.mp he)]; exact
      mul_neg_of_pos_of_neg (hss t ht.1.le) (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sub_pos.mpr hm) (sub_neg.mpr (hl t ht))) (hsS t ht.1.le)))
    (neg_neg_of_pos h₀) (neg_pos.mpr hJ)
  obtain ⟨R, hR, hzR, hbef', haft'⟩ := split_upcross (f := H) hj.2
    (hcont.mono (fun t ht => hj.1.le.trans ht.1)) (fun t ht =>
      (gap_diff hc.2.1 (hj.1.trans ht.1).le).differentiableAt)
    (fun t ht he => by
      have ht₀ := (hj.1.trans ht.1).le
      rw [hsign t ht₀ he]
      exact mul_pos (hss t ht₀)
        (div_pos (mul_pos (sub_pos.mpr hm) (sub_pos.mpr (hr t ht))) (hsS t ht₀))) hJ hTT
  refine ⟨L, R, hL.1, hL.2.trans hR.1, hR.2, neg_eq_zero.mp hzL,
    hzR, fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_trichotomy t J with h | rfl | h
    · exact neg_pos.mp (haft t ⟨ht.1, h⟩)
    · exact hJ
    · exact hbef' t ⟨h, ht.2⟩
  · rcases lt_trichotomy t T with h | rfl | h
    · exact haft' t ⟨ht.1, h⟩
    · exact hTT
    · have hb := neg_neg_iff_pos.mp (hbef (t - T) ⟨by linarith, by linarith [ht.2]⟩)
      have he := hc.2.2.2.2.1 (t - T) (by linarith)
      rw [sub_add_cancel] at he
      simpa only [H, nullGap, ← he] using hb

private structure Branch (z : ℝ → State) (a b l r : ℝ) where
  time : ℝ → ℝ
  continuous : Continuous time
  mem : ∀ s, time s ∈ Icc a b
  right_inv : ∀ s ∈ Icc l r, (z (time s)).1 = s
  left_inv : ∀ t ∈ Icc a b, time (z t).1 = t
  range_eq : (fun t => (z t).1) '' Icc a b = Icc l r
  interior_mem : ∀ s ∈ Ioo l r, time s ∈ Ioo a b

-- Invert prey density on each monotone time interval; predator density is thus a continuous
-- graph, differentiable away from the turning points.
private theorem make_branch {z : ℝ → State} {a b l r : ℝ} (hlr : l ≤ r)
    (hc : ContinuousOn (fun t => (z t).1) (Icc a b)) (hi : InjOn (fun t => (z t).1) (Icc a b))
    (he : (fun t => (z t).1) '' Icc a b = Icc l r)
    (hend : ((z a).1 = l ∧ (z b).1 = r) ∨ ((z a).1 = r ∧ (z b).1 = l)) :
    Nonempty (Branch z a b l r) := by
  let S := fun t => (z t).1
  have hbij : BijOn S (Icc a b) (Icc l r) :=
    ⟨mapsTo_iff_image_subset.mpr he.subset, hi, he.symm.subset⟩
  let e := hbij.equiv S
  have hec : Continuous e := hc.domRestrict.subtype_mk _
  let E := e.toHomeomorphOfContinuousClosed hec hec.isClosedMap
  have happ (q : Icc a b) : (E q : ℝ) = S q := rfl
  let t := fun x => (E.symm (projIcc l r hlr x) : ℝ)
  have hrinv (s : ℝ) (hs : s ∈ Icc l r) : S (t s) = s := by
    dsimp only [t]; rw [projIcc_of_mem hlr hs, ← happ, E.apply_symm_apply]
  refine ⟨⟨t, continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc),
    fun s => (E.symm (projIcc l r hlr s)).property, hrinv, fun s hs => ?_, he, fun s hs => ?_⟩⟩
  · exact hi (E.symm (projIcc l r hlr (S s))).property hs (hrinv _ (hbij.mapsTo hs))
  · have hmem := (E.symm (projIcc l r hlr s)).property
    have hh := hrinv s (Ioo_subset_Icc_self hs)
    change (z (t s)).1 = s at hh
    refine ⟨lt_of_le_of_ne hmem.1 (fun h => ?_), lt_of_le_of_ne hmem.2 (fun h => ?_)⟩
    · rw [← h] at hh
      rcases hend with h | h <;> rcases h with ⟨hh₁, -⟩ <;> rw [hh₁] at hh <;> linarith [hs.1, hs.2]
    · rw [h] at hh
      rcases hend with h | h <;> rcases h with ⟨-, hh₂⟩ <;> rw [hh₂] at hh <;> linarith [hs.1, hs.2]

private def Branch.pred {z : ℝ → State} {a b l r : ℝ} (B : Branch z a b l r) (s : ℝ) :=
    (z (B.time s)).2

private theorem Branch.pred_cont {p : Params} {z : ℝ → State} {a b l r : ℝ} (B : Branch z a b l r)
    (ha : 0 ≤ a) (hz : p.IsSolution z) : Continuous B.pred :=
  hz.continuousOn_snd.comp_continuous B.continuous (fun s => ha.trans (B.mem s).1)

private theorem Branch.pred_deriv {p : Params} {z : ℝ → State}
    {a b l r s : ℝ} (B : Branch z a b l r)
    (ha : 0 ≤ a) (hz : p.IsSolution z) (hm : p.D₀ < p.m) (hS : 0 < (z 0).1) (hs : s ∈ Ioo l r)
    (he : B.pred s ≠ isocline p s) : HasDerivAt B.pred (graphSlope p s (B.pred s)) s := by
  let t := B.time s
  have ht := ha.trans (B.mem s).1
  have h₁ := hz.fst_pos hS ht
  have h := B.right_inv s (Ioo_subset_Icc_self hs)
  have hss : 0 < s := h ▸ h₁
  have hve := prey_velocity p h₁
  rw [h] at hve
  have hn : (p.field (z t)).1 ≠ 0 :=
    hve ▸ mul_ne_zero (div_pos (mul_pos (div_pos p.m_pos p.y_pos) hss)
    (add_pos p.a_pos hss)).ne' (sub_ne_zero.mpr he.symm)
  have htime := HasDerivAt.of_local_left_inverse (f := fun t => (z t).1) B.continuous.continuousAt
    (show HasDerivAt (fun u => (z u).1) (p.field (z t)).1 t from hz.hasDerivAt_fst ht) hn
    (mem_of_superset (Icc_mem_nhds hs.1 hs.2) (fun y hy => B.right_inv y hy))
  apply ((hz.hasDerivAt_snd ht).comp s htime).congr_deriv
  dsimp only [t] at hve ⊢
  rw [hve, h, pred_rate_factored hm hss]
  unfold graphSlope pred
  rw [← neg_sub (isocline p s) (z (B.time s)).2]
  change (z (B.time s)).2 ≠ isocline p s at he
  field_simp [hss.ne', (add_pos p.a_pos hss).ne', p.y_pos.ne', p.m_pos.ne', sub_ne_zero.mpr he.symm]

private theorem image_window {z : ℝ → State} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (hp : ∀ s, 0 ≤ s → z (s + T) = z s) : z '' Ici 0 = z '' Icc a (T + a) := by
  have hiter (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : z (s + n * T) = z s := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hp _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)), ih]
  apply Subset.antisymm _ (image_mono (show Icc a (T + a) ⊆ Ici 0 from fun t ht => ha.trans ht.1))
  intro q hq
  obtain ⟨s, hs, rfl⟩ := (shift_preserves_orbit ha hT hp).symm.subset hq
  let n := ⌊s / T⌋₊
  have h₁ : (n : ℝ) * T ≤ s := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hs hT.le))
  have h₂ : s < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  refine ⟨a + s - n * T, ⟨by linarith, by linarith⟩, ?_⟩
  simpa using (hiter _ (by linarith : 0 ≤ a + s - n * T) n).symm

private structure Oval (p : Params) (z : ℝ → State) (T : ℝ) where
  L : ℝ
  R : ℝ
  hL : 0 < L
  hLR : L < R
  hR : R < T
  hleft : 0 < (z L).1
  hlow : (z L).1 < (p.K - p.a) / 2
  hhigh : (p.K - p.a) / 2 < (z R).1
  hright : (z R).1 < p.K
  lower : Branch z L R (z L).1 (z R).1
  upper : Branch z R (T + L) (z L).1 (z R).1
  inc : StrictMonoOn (fun t => (z t).1) (Icc L R)
  dec : StrictAntiOn (fun t => (z t).1) (Icc R (T + L))
  turnL : (z L).2 = isocline p (z L).1
  turnR : (z R).2 = isocline p (z R).1
  lowGap : ∀ t ∈ Ioo L R, (z t).2 < isocline p (z t).1
  upGap : ∀ t ∈ Ioo R (T + L), isocline p (z t).1 < (z t).2

private theorem oval_exists {p : Params} {z : ℝ → State} {T : ℝ} (hc : Cycles p z T)
    (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) (hu : hitsUpper p z 0)
      (hf : isFirstUpperReturn p z T) :
    Nonempty (Oval p z T) := by
  obtain ⟨L, R, hL, hLR, hR, heL, heR, hneg, hpos⟩ := two_turns hc hm hu hf
  let S := fun t => (z t).1
  have lc := hc.2.1.continuousOn_fst
  have hT := hc.1
  have hp := hc.2.2.2.2.1
  have hSL := hc.2.1.fst_pos hc.2.2.1 hL.le
  have hzL : z (T + L) = z L := by simpa [add_comm] using hp L hL.le
  have hSgn (t : ℝ) (ht : 0 ≤ t) : deriv S t = - (p.m / p.y * S t / (p.a + S t)) * nullGap p z t :=
    by
    rw [(hc.2.1.hasDerivAt_fst ht).deriv]
    have hh := prey_velocity p (hc.2.1.fst_pos hc.2.2.1 ht)
    change (p.field (z t)).1 = _
    rw [hh]; dsimp [S, nullGap]; ring
  have hcoef (t : ℝ) (ht : 0 ≤ t) := div_pos
    (mul_pos (div_pos p.m_pos p.y_pos) (hc.2.1.fst_pos hc.2.2.1 ht))
      (add_pos p.a_pos (hc.2.1.fst_pos hc.2.2.1 ht))
  have hi : StrictMonoOn S (Icc L R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (lc.mono (fun t ht => hL.le.trans ht.1))
    intro t ht; rw [interior_Icc] at ht
    rw [hSgn t (hL.trans ht.1).le]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hcoef t (hL.trans ht.1).le)) (hneg t ht)
  have ha : StrictAntiOn S (Icc R (T + L)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (lc.mono (fun t ht =>
      (hL.trans hLR).le.trans ht.1))
    intro t ht; rw [interior_Icc] at ht
    rw [hSgn t ((hL.trans hLR).trans ht.1).le]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hcoef t ((hL.trans hLR).trans ht.1).le))
      (hpos t ht)
  have hRT : R < T + L := by linarith
  have hsr := hi (left_mem_Icc.mpr hLR.le) (right_mem_Icc.mpr hLR.le) hLR
  have hlo := lc.mono (show Icc L R ⊆ Ici 0 from fun t ht => hL.le.trans ht.1)
  have hup := lc.mono (show Icc R (T + L) ⊆ Ici 0 from fun t ht => (hL.trans hLR).le.trans ht.1)
  have hrange : S '' Icc R (T + L) = Icc (S L) (S R) := by
    simpa only [S, hzL] using hup.image_Icc_of_antitoneOn hRT.le ha.antitoneOn
  obtain ⟨bot⟩ :=
    make_branch hsr.le hlo hi.injOn (hlo.image_Icc_of_monotoneOn hLR.le hi.monotoneOn)
      (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨top⟩ := make_branch hsr.le hup ha.injOn hrange (Or.inr ⟨rfl, congrArg Prod.fst hzL⟩)
  have hbnd (s : ℝ) (hs : 0 ≤ s) : S L ≤ S s ∧ S s ≤ S R := by
    obtain ⟨t, ht, he⟩ := (image_window hL.le hT hp).subset (mem_image_of_mem z hs)
    have hst : S t = S s := congrArg Prod.fst he
    rw [← hst]; rcases le_total t R with h | h
    · exact bot.range_eq.subset (mem_image_of_mem S (show t ∈ Icc L R from ⟨ht.1, h⟩))
    · exact hrange.subset (mem_image_of_mem S (show t ∈ Icc R (T + L) from ⟨h, ht.2⟩))
  obtain ⟨lo, hlo', hlo''⟩ := periodic_prey_below_lam hc hm
  obtain ⟨rr, hrr', hrr''⟩ :=
    periodic_prey_exceeds_reflection hm (by linarith [p.a_pos, p.lam_pos hm])
    hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.1 hp hc.2.2.2.2.2
  have hleft : S L < (p.K - p.a) / 2 := by change S lo < p.lam at hlo''; linarith [(hbnd lo hlo').1]
  have hright : (p.K - p.a) / 2 < S R := by change _ < S rr at hrr''; linarith [(hbnd rr hrr').2]
  have hRpos := hc.2.1.fst_pos hc.2.2.1 (hL.trans hLR).le
  have hRpred := hc.2.1.snd_pos hc.2.2.1 hc.2.2.2.1 (hL.trans hLR).le
  have he := sub_eq_zero.mp heR
  have hless : S R < p.K := by
    by_contra! hge
    have hnp : 1 - (z R).1 / p.K ≤ 0 := sub_nonpos.mpr ((one_le_div p.K_pos).mpr hge)
    have h := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (div_pos (mul_pos p.γ_pos p.y_pos) p.m_pos).le hnp) (add_pos p.a_pos hRpos).le
    exact hRpred.not_ge (he ▸ h)
  exact ⟨⟨L, R, hL, hLR, hR, hSL, hleft, hright, hless, bot, top, hi, ha, sub_eq_zero.mp heL, he,
    fun t ht => sub_neg.mp (hneg t ht), fun t ht => sub_pos.mp (hpos t ht)⟩⟩

private noncomputable def mid (p : Params) := (p.K - p.a) / 2
private noncomputable def mir (p : Params) (s : ℝ) := p.K - p.a - s

private theorem shifted_integral {u : ℝ → ℝ} {a T : ℝ} (ha : 0 ≤ a) (ht : 0 < T)
    (hc : ContinuousOn u (Ici 0)) (hp : ∀ t, 0 ≤ t → u (t + T) = u t) :
    (∫ t in a..(T + a), u t) = ∫ t in 0..T, u t := by
  have hi (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) := (hc.mono
    (show Icc s t ⊆ Ici 0 from fun q h => hs.trans h.1)).intervalIntegrable_of_Icc (μ :=
      MeasureTheory.volume) hst
  have h₁ :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 a le_rfl ha)
      (hi a (T + a) ha (by linarith))
  have h₂ :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 T le_rfl ht.le)
      (hi T (T + a) ht.le (by linarith))
  have h₃ : (∫ t in T..(T + a), u t) = ∫ t in 0..a, u t := by
    have he := intervalIntegral.integral_comp_add_right (a := 0) (b := a) u T
    rw [zero_add, add_comm a T] at he
    rw [← he]; apply intervalIntegral.integral_congr
    intro t h; rw [uIcc_of_le ha] at h; exact hp t h.1
  linarith

private structure Profile (p : Params) (l r σ : ℝ) where
  X : ℝ → ℝ
  hc : ContinuousOn X (Icc l r)
  pos : ∀ s ∈ Icc l r, 0 < X s
  left : X l = isocline p l
  right : X r = isocline p r
  side : ∀ s ∈ Ioo l r, 0 < σ * (X s - isocline p s)
  deriv : ∀ s ∈ Ioo l r, HasDerivAt X (graphSlope p s (X s)) s

private theorem Oval.profiles {p : Params} {z : ℝ → State} {T : ℝ} (O : Oval p z T)
    (hc : Cycles p z T) (hm : p.D₀ < p.m) :
    ∃ (A : Profile p (z O.L).1 (z O.R).1 1) (B : Profile p (z O.L).1 (z O.R).1 (-1)),
      A.X = O.upper.pred ∧ B.X = O.lower.pred := by
  let l := (z O.L).1
  let r := (z O.R).1
  have hTL : z (T + O.L) = z O.L := by simpa [add_comm] using hc.2.2.2.2.1 O.L O.hL.le
  have hTL' := congrArg Prod.fst hTL
  have hRL := (O.hL.trans O.hLR).le
  have hRT : O.R ≤ T + O.L := by linarith [O.hL, O.hR]
  have htL : O.upper.time l = T + O.L := by
    simpa only [l, hTL'] using O.upper.left_inv _ (right_mem_Icc.mpr hRT)
  have htR := O.upper.left_inv _ (left_mem_Icc.mpr hRT)
  have hbL := O.lower.left_inv _ (left_mem_Icc.mpr O.hLR.le)
  have hbR := O.lower.left_inv _ (right_mem_Icc.mpr O.hLR.le)
  have hpos (t : ℝ) (ht : 0 ≤ t) := hc.2.1.snd_pos hc.2.2.1 hc.2.2.2.1 ht
  have hUp (s : ℝ) (hs : s ∈ Ioo l r) : isocline p s < O.upper.pred s := by
    have h := O.upGap _ (O.upper.interior_mem s hs)
    rwa [O.upper.right_inv s (Ioo_subset_Icc_self hs)] at h
  have hLo (s : ℝ) (hs : s ∈ Ioo l r) : O.lower.pred s < isocline p s := by
    have h := O.lowGap _ (O.lower.interior_mem s hs)
    rwa [O.lower.right_inv s (Ioo_subset_Icc_self hs)] at h
  refine ⟨⟨O.upper.pred,
    (O.upper.pred_cont hRL hc.2.1).continuousOn, fun s _ => hpos _ (hRL.trans (O.upper.mem s).1),
    ?_, ?_, fun s hs => by simpa using sub_pos.mpr (hUp s hs), fun s hs =>
    O.upper.pred_deriv hRL hc.2.1 hm hc.2.2.1 hs (hUp s hs).ne'⟩,
    ⟨O.lower.pred,
      (O.lower.pred_cont O.hL.le hc.2.1).continuousOn,
        fun s _ => hpos _ (O.hL.le.trans (O.lower.mem s).1),
    ?_, ?_, fun s hs => by simpa using sub_pos.mpr (hLo s hs), fun s hs =>
    O.lower.pred_deriv O.hL.le hc.2.1 hm hc.2.2.1 hs (hLo s hs).ne⟩, rfl, rfl⟩
  · change (z (O.upper.time l)).2 = _; rw [htL, hTL, O.turnL]
  · change (z (O.upper.time (z O.R).1)).2 = _; rw [htR, O.turnR]
  · change (z (O.lower.time (z O.L).1)).2 = _; rw [hbL, O.turnL]
  · change (z (O.lower.time (z O.R).1)).2 = _; rw [hbR, O.turnR]

private theorem Oval.width_balance {p : Params} {z : ℝ → State} {T : ℝ} (O : Oval p z T)
    (hc : Cycles p z T) (hm : p.D₀ < p.m) (hlK : p.lam < p.K) :
    (∫ s in (z O.L).1..(z O.R).1,
      isoclineSlope p s * (Real.log (O.upper.pred s) - Real.log (O.lower.pred s))) = 0 := by
  let V := fun t => isoclineSlope p (z t).1 * (p.field (z t)).1 * Real.log (z t).2
  have hz₁ := hc.2.1.continuousOn_fst
  have hz₂ := hc.2.1.continuousOn_snd
  have hs₀ := hc.2.2.1
  have hx₀ := hc.2.2.2.1
  have hvc : ContinuousOn V (Ici 0) := by
    unfold V isoclineSlope Domains.Biology.Ecology.RosenzweigMacArthur.Params.field
    fun_prop (disch := first | exact fun t ht => (hc.2.1.snd_pos hs₀ hx₀ ht).ne' |
      exact fun t ht =>
        (add_pos p.a_pos (hc.2.1.fst_pos hs₀ ht)).ne' | exact fun _ _ => p.K_pos.ne')
  have hI :=
    shifted_integral (u := V) O.hL.le hc.1 hvc (fun t ht => by simp only [V, hc.2.2.2.2.1 t ht])
  rw [cycle_log_width_eq_zero hc hm hlK] at hI
  have hRT : O.R ≤ T + O.L := by linarith [O.hL, O.hR]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hvc.mono (show Icc O.L O.R ⊆ Ici 0 from fun _ h =>
      O.hL.le.trans h.1)).intervalIntegrable_of_Icc O.hLR.le)
    ((hvc.mono (show Icc O.R (T + O.L) ⊆ Ici 0 from fun _ h =>
      (O.hL.trans O.hLR).le.trans h.1)).intervalIntegrable_of_Icc hRT)
  have hg {a b l r : ℝ} (B : Branch z a b l r) (ha : 0 ≤ a) :
      Continuous (fun s => isoclineSlope p s * Real.log (B.pred s)) := by
    have hBp := B.pred_cont ha hc.2.1
    have hpos : ∀ s, B.pred s ≠ 0 := fun s => (hc.2.1.snd_pos hs₀ hx₀ (ha.trans (B.mem s).1)).ne'
    unfold isoclineSlope; fun_prop (disch := exact hpos)
  have sub {a b l r : ℝ} (B : Branch z a b l r) (ha : 0 ≤ a) (hab : a ≤ b) : (∫ t in a..b, V t) =
      ∫ s in (z a).1..(z b).1, isoclineSlope p s * Real.log (B.pred s) := by
    rw [← substitute_prey ha hab hc.2.1 hs₀ (hg B ha).continuousOn]
    apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le hab] at ht
    dsimp [V, Branch.pred]; rw [B.left_inv t ht]; ring
  have hTL : z (T + O.L) = z O.L := by simpa [add_comm] using hc.2.2.2.2.1 O.L O.hL.le
  rw [hI, sub O.lower O.hL.le O.hLR.le, sub O.upper (O.hL.trans O.hLR).le hRT, hTL,
    intervalIntegral.integral_symm (a := (z O.L).1) (b := (z O.R).1)] at hsplit
  simp_rw [mul_sub, intervalIntegral.integral_sub
    ((hg O.upper (O.hL.trans O.hLR).le).intervalIntegrable _ _)
    ((hg O.lower O.hL.le).intervalIntegrable _ _)]
  linarith

private noncomputable def Profile.gap {p : Params} {l r σ : ℝ} (A : Profile p l r σ) (s : ℝ) :=
  σ * (A.X (mir p s) - A.X s)

private theorem Profile.rule {p : Params} {l r σ s : ℝ} (A : Profile p l r σ) (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hl : 0 < l) (hr : r < p.K) (hs : s ∈ Ioo l r)
    (hs' : mir p s ∈ Ioo l r) (hms : mid p ≤ s) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ HasDerivAt A.gap (a * A.gap s + b * mirrorPolynomial p s) s := by
  let u := mir p s
  let X := A.X s
  let U := A.X u
  let f := isocline p s
  let k := (p.m - p.D₀) * p.y / p.m
  have hk : 0 < k := div_pos (mul_pos (sub_pos.mpr hm) p.y_pos) p.m_pos
  have hs₀ := hl.trans hs.1
  have hu₀ := hl.trans hs'.1
  have hfpos : 0 < f := mul_pos (mul_pos (div_pos (mul_pos p.γ_pos p.y_pos) p.m_pos)
    (sub_pos.mpr ((div_lt_one p.K_pos).mpr (hs.2.trans hr)))) (add_pos p.a_pos hs₀)
  have hX : 0 < σ * (X - f) := A.side s hs
  have hU : 0 < σ * (U - f) := by simpa [U, u, mir, f, isocline_reflect] using A.side _ hs'
  have hx' := (mul_ne_zero_iff.mp hX.ne').2
  have hu' := (mul_ne_zero_iff.mp hU.ne').2
  have hprod : 0 < (X - f) * (U - f) := by
    rcases mul_pos_iff.mp hX with h | h
    · exact mul_pos h.2 ((mul_pos_iff.mp hU).resolve_right (fun hh => h.1.not_gt hh.1)).2
    · exact mul_pos_of_neg_of_neg h.2
        ((mul_pos_iff.mp hU).resolve_left (fun hh => h.1.not_gt hh.1)).2
  have hratio : 0 < σ / (U - f) := div_pos_iff.mpr (mul_pos_iff.mp hU)
  have hsl : p.lam < s := by dsimp [mid] at hms; linarith
  let a := k * ((s - p.lam) / s) * f / ((X - f) * (U - f))
  let b := (σ / (U - f)) * k * U / (s * u)
  refine ⟨a, b, (div_pos (mul_pos (mul_pos hk (div_pos (sub_pos.mpr hsl) hs₀)) hfpos) hprod).le,
    div_pos (mul_pos (mul_pos hratio hk) (A.pos u (Ioo_subset_Icc_self hs'))) (mul_pos hs₀ hu₀), ?_⟩
  have huD := (A.deriv u hs').comp s ((hasDerivAt_id' s).const_sub (p.K - p.a))
  apply ((huD.sub (A.deriv s hs)).const_mul σ).congr_deriv
  dsimp only [a, b, Profile.gap, mirrorPolynomial, u, k, mir, Function.comp_apply, graphSlope]
  rw [isocline_reflect]
  dsimp [X, U, f, u, mir] at *
  field_simp [p.m_pos.ne', hs₀.ne', hu₀.ne', hx', hu']
  ring

private theorem Profile.gap_cont {p : Params} {l r σ v : ℝ} (A : Profile p l r σ)
    (hl : l < mid p) (hv₁ : v ≤ r) (hv₂ : v ≤ mir p l) (hr : mid p < r) :
    ContinuousOn A.gap (Icc (mid p) v) := by
  have hsrc : Icc (mid p) v ⊆ Icc l r := Icc_subset_Icc hl.le hv₁
  have href : MapsTo (mir p) (Icc (mid p) v) (Icc l r) := by
    intro s hs; dsimp [mid, mir] at *; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact continuousOn_const.mul ((A.hc.comp (by unfold mir; fun_prop) href).sub (A.hc.mono hsrc))

private theorem gap_nonneg_of_end {m e : ℝ} {D G : ℝ → ℝ} (hc : ContinuousOn D (Icc m e))
    (hm : D m = 0) (he : 0 ≤ D e) (hg : StrictAntiOn G (Ici m))
    (hd : ∀ t ∈ Ico m e, ∃ α β : ℝ, 0 ≤ α ∧ 0 < β ∧ HasDerivAt D (α * D t + β * G t) t) :
    ∀ t ∈ Icc m e, 0 ≤ D t := by
  intro t ht
  by_contra! hneg
  have hte : t < e := lt_of_le_of_ne ht.2 (fun h => hneg.not_ge (h ▸ he))
  have hgn : G t < 0 := by
    by_contra! hG
    have hle := image_le_of_deriv_right_lt_deriv_boundary (f :=
      fun s => - D s) (f' := fun s => -deriv D s)
      ((hc.mono (Icc_subset_Icc_right ht.2)).neg) (fun s hs => by
        obtain ⟨α, β, -, -, hh⟩ :=
          hd s ⟨hs.1, hs.2.trans_le ht.2⟩; rw [hh.deriv]; exact hh.neg.hasDerivWithinAt)
      (B := fun _ => 0) (by simp [hm]) (fun s => hasDerivAt_const s 0) (fun s hs hh => by
        obtain ⟨α, β, -, hb, hh'⟩ := hd s ⟨hs.1, hs.2.trans_le ht.2⟩
        rw [hh'.deriv, neg_eq_zero.mp hh, mul_zero, zero_add, neg_lt_zero]
        exact mul_pos hb (hG.trans_lt (hg hs.1 ht.1 hs.2))) (right_mem_Icc.mpr ht.1)
    linarith
  have hle := image_le_of_deriv_right_lt_deriv_boundary (f := D) (f' := deriv D)
    (hc.mono (Icc_subset_Icc_left ht.1)) (fun s hs => by
      obtain ⟨α, β, -, -, hh⟩ :=
        hd s ⟨ht.1.trans hs.1, hs.2⟩; rw [hh.deriv]; exact hh.hasDerivWithinAt)
    (B := fun _ => D t) le_rfl (fun s => hasDerivAt_const s (D t)) (fun s hs hh => by
      obtain ⟨α, β, ha, hb, hh'⟩ := hd s ⟨ht.1.trans hs.1, hs.2⟩
      rw [hh'.deriv, hh]
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hneg.le)
        (mul_neg_of_pos_of_neg hb ((hg.antitoneOn ht.1 (ht.1.trans hs.1) hs.1).trans_lt hgn)))
          (right_mem_Icc.mpr ht.2)
  linarith

private theorem mirror_mid (p : Params) : mir p (mid p) = mid p := by unfold mid mir; ring
private theorem mirror_invol (p : Params) (s : ℝ) : mir p (mir p s) = s := by unfold mir; ring

private theorem Profile.side_closed {p : Params} {l r σ : ℝ} (A : Profile p l r σ) {s : ℝ}
    (hs : s ∈ Icc l r) : 0 ≤ σ * (A.X s - isocline p s) := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, A.left]
  rcases hs.2.lt_or_eq with h' | h'
  · exact (A.side s ⟨h, h'⟩).le
  · simp [h', A.right]

private theorem Profile.start_pos {p : Params} {l r σ : ℝ} (A : Profile p l r σ) (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hl : 0 < l) (hr : r < p.K) (hlm : l < mid p) (hmr : mid p < r) :
    ∀ᶠ s in 𝓝[>] (mid p), 0 < A.gap s := by
  have hh : mid p ∈ Ioo l r := ⟨hlm, hmr⟩
  obtain ⟨a, b, -, hb, hd⟩ := A.rule hm hK hl hr hh (by rwa [mirror_mid]) le_rfl
  have h₀ : A.gap (mid p) = 0 := by simp [gap, mirror_mid]
  rw [h₀, mul_zero, zero_add] at hd
  have hg : 0 < mirrorPolynomial p (mid p) := by
    have h₁ : 0 < mid p - p.lam := by dsimp [mid]; linarith
    have hh' : mirrorPolynomial p (mid p) = 2 * mid p * (mid p - p.lam) := by
      dsimp [mid, mirrorPolynomial]
      ring
    rw [hh']; exact mul_pos (mul_pos two_pos (hl.trans hlm)) h₁
  simpa only [h₀] using (slope_sides hd (mul_pos hb hg)).2

private theorem Profile.encloses {p : Params} {l r σ : ℝ} (A : Profile p l r σ) (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hl : 0 < l) (hr : r < p.K) (hlm : l < mid p) (hmr : mid p < r)
    (hend : r ≤ mir p l) : ∀ s ∈ Icc (mid p) r, 0 ≤ A.gap s := by
  have hr' : mir p r ∈ Icc l r := by dsimp [mir, mid] at *; constructor <;> linarith
  refine gap_nonneg_of_end (A.gap_cont hlm le_rfl hend hmr) (by simp [gap, mirror_mid]) ?_
    (mirrorPolynomial_decreasing p)
      (fun s hs => A.rule hm hK hl hr ⟨hlm.trans_le hs.1, hs.2⟩ ?_ hs.1)
  · simpa [gap, A.right, mir, isocline_reflect] using A.side_closed hr'
  · dsimp [mir, mid] at *; constructor <;> linarith [hs.1, hs.2]

-- If the right arc ended first, both reflected graphs would enclose it. The integrated log widths
-- would then violate balance, even counting the entire reflected tail.
private theorem reflected_left_inside {p : Params} {l r : ℝ}
    (A : Profile p l r 1) (B : Profile p l r (-1))
    (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) (hl : 0 < l) (hr : r < p.K)
    (hlm : l < mid p) (hmr : mid p < r)
    (hbalance : (∫ s in l..r, isoclineSlope p s * (Real.log (A.X s) - Real.log (B.X s))) = 0) :
    mir p l < r := by
  by_contra! hend
  let M := mid p
  let e := mir p l
  have hMe : M < e := by dsimp [M, e, mid, mir] at *; linarith
  let W (s : ℝ) := Real.log (A.X s) - Real.log (B.X s)
  let f (s : ℝ) := (-isoclineSlope p s) * W s
  let f' (s : ℝ) := (-isoclineSlope p s) * W (mir p s)
  have hWc : ContinuousOn W (Icc l r) :=
    (A.hc.log (fun s hs => (A.pos s hs).ne')).sub (B.hc.log (fun s hs => (B.pos s hs).ne'))
  have hWpos (s : ℝ) (hs : s ∈ Icc l r) : 0 ≤ W s := by
    apply sub_nonneg.mpr (Real.log_le_log (B.pos s hs) _)
    have hh := A.side_closed hs; have hh' := B.side_closed hs
    linarith
  have hsrc (s : ℝ) (hs : s ∈ Icc M e) : mir p s ∈ Icc l r := by
    dsimp [M, e, mid, mir] at *; constructor <;> linarith [hs.1, hs.2]
  have hfc : ContinuousOn f (Icc l r) := by unfold f isoclineSlope; fun_prop
  have hWc' := hWc.comp (f := mir p) (s := Icc M e) (by unfold mir; fun_prop) hsrc
  have hfc' : ContinuousOn f' (Icc M e) := by
    apply ContinuousOn.mul _ hWc'; unfold isoclineSlope; fun_prop
  have hrefl : (∫ s in M..e, f' s) = ∫ s in l..M, isoclineSlope p s * W s := by
    have hh := intervalIntegral.integral_comp_sub_left (a := M) (b :=
      e) (fun s => isoclineSlope p s * W s) (p.K - p.a)
    have hn : p.K - p.a - e = l := mirror_invol p l
    rw [hn, show p.K - p.a - M = M from mirror_mid p] at hh
    simpa only [f', mir, isoclineSlope_reflect] using hh
  have hh' := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (((hfc.mono (Icc_subset_Icc_right hmr.le)).intervalIntegrable_of_Icc hlm.le))
    (((hfc.mono (Icc_subset_Icc_left hlm.le)).intervalIntegrable_of_Icc hmr.le))
  have hbal : (∫ s in M..r, f s) = ∫ s in M..e, f' s := by
    rw [hrefl]; simp only [f, neg_mul, intervalIntegral.integral_neg] at hh' ⊢
    change (∫ s in l..r, isoclineSlope p s * W s) = 0 at hbalance
    linarith
  have hsg (s : ℝ) (hs : M ≤ s) : 0 ≤ -isoclineSlope p s := neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (div_pos (mul_pos p.γ_pos p.y_pos) (mul_pos p.m_pos p.K_pos)).le
      (by dsimp [M, mid] at hs; linarith))
  have hge (s : ℝ) (hs : s ∈ Icc M r) : W s ≤ W (mir p s) := by
    have h₁ := A.encloses hm hK hl hr hlm hmr hend s hs
    have h₂ := B.encloses hm hK hl hr hlm hmr hend s hs
    have hS : s ∈ Icc l r := ⟨hlm.le.trans hs.1, hs.2⟩
    have hS' := hsrc s ⟨hs.1, hs.2.trans hend⟩
    dsimp only [Profile.gap, one_mul, neg_one_mul, neg_nonneg, sub_nonneg] at h₁ h₂
    exact sub_le_sub (Real.log_le_log (A.pos _ hS) (by linarith))
      (Real.log_le_log (B.pos _ hS') (by linarith))
  obtain ⟨s, ⟨hA, hB⟩, hs⟩ := (((A.start_pos hm hK hl hr hlm hmr).and
    (B.start_pos hm hK hl hr hlm hmr)).and (Ioo_mem_nhdsGT hmr)).exists
  have hs₁ : s ∈ Icc M r := Ioo_subset_Icc_self hs
  have hs' : s ∈ Icc l r := ⟨hlm.le.trans hs₁.1, hs₁.2⟩
  have hs'' := hsrc s ⟨hs₁.1, hs₁.2.trans hend⟩
  have hgt : W s < W (mir p s) := by
    simp only [Profile.gap, one_mul, neg_one_mul, neg_sub, sub_pos] at hA hB
    exact sub_lt_sub (Real.log_lt_log (A.pos _ hs') hA) (Real.log_lt_log (B.pos _ hs'') hB)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hmr
    (hfc.mono (Icc_subset_Icc_left hlm.le)) (hfc'.mono (Icc_subset_Icc_right hend))
    (fun s hs => mul_le_mul_of_nonneg_left (hge s (Ioc_subset_Icc_self hs)) (hsg s hs.1.le))
    ⟨s, hs₁, mul_lt_mul_of_pos_left hgt (neg_pos.mpr (mul_neg_of_pos_of_neg
      (div_pos (mul_pos p.γ_pos p.y_pos) (mul_pos p.m_pos p.K_pos))
        (by dsimp [mid] at hs; linarith [hs.1])))⟩
  have htail := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := f') hend
    (fun s hs => mul_nonneg (hsg s (hmr.le.trans hs.1))
      (hWpos _ (hsrc _ ⟨hmr.le.trans hs.1, hs.2⟩)))
  have hjoin := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hfc'.mono (Icc_subset_Icc_right hend)).intervalIntegrable_of_Icc hmr.le)
    ((hfc'.mono (Icc_subset_Icc_left hmr.le)).intervalIntegrable_of_Icc hend)
  linarith

private structure Match {p : Params} {l r σ : ℝ} (A : Profile p l r σ) where
  s : ℝ
  hm : mid p < s
  he : s < mir p l
  matched : A.X (mir p s) = A.X s
  poly : mirrorPolynomial p s < 0
  gap_pos : ∀ y ∈ Ioo (mid p) s, 0 < A.gap y

private theorem Profile.crossing {p : Params} {l r σ : ℝ} (A : Profile p l r σ) (hm : p.D₀ < p.m)
    (hK : p.a + 2 * p.lam < p.K) (hl : 0 < l) (hr : r < p.K)
      (hlm : l < mid p) (hend : mir p l < r) :
    Nonempty (Match A) := by
  let m := mid p
  let e := mir p l
  have hme : m < e := by dsimp [m, e, mid, mir] at *; linarith
  have hmr := hme.trans hend
  have hc := A.gap_cont hlm hend.le le_rfl hmr
  have hE : A.gap e < 0 := by
    have h := A.side e ⟨hlm.trans hme, hend⟩
    have he : isocline p l = isocline p e := (isocline_reflect p l).symm
    simp only [Profile.gap, e, mirror_invol, A.left]; change σ * (isocline p l - A.X e) < 0
    rw [he]; linarith
  obtain ⟨u, hgap, hu⟩ := ((A.start_pos hm hK hl hr hlm hmr).and (Ioo_mem_nhdsGT hme)).exists
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hu.2.le (hc.mono (Icc_subset_Icc_left hu.1.le))
    (show (0 : ℝ) ∈ Icc (A.gap e) (A.gap u) from ⟨hE.le, hgap.le⟩)
  have hms := hu.1.trans_le hs.1
  have hse := lt_of_le_of_ne hs.2 (fun h => hE.ne (h ▸ he))
  have hdom (y : ℝ) (hy : y ∈ Icc m s) : y ∈ Ioo l r ∧ mir p y ∈ Ioo l r := by
    dsimp [m, e, mid, mir] at *
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
  have hσ : σ ≠ 0 := (mul_ne_zero_iff.mp (A.side m ⟨hlm, hmr⟩).ne').1
  have hmatched := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hσ)
  have hne (y : ℝ) (hy : y ∈ Ioo l r) : A.X y ≠ isocline p y :=
    sub_ne_zero.mp (mul_ne_zero_iff.mp (A.side y hy).ne').2
  have hmir (y : ℝ) : isocline p (mir p y) = isocline p y := isocline_reflect p y
  obtain ⟨hpoly, hcentral, -⟩ := compare_mirrors (p := p) (σ := σ) (X :=
    A.X) (U := fun y => A.X (mir p y))
    hm (m := m) rfl hms (le_rfl (a := s))
    (A.hc.mono (fun y hy => Ioo_subset_Icc_self (hdom y hy).1))
    (A.hc.comp (by unfold mir; fun_prop) (fun y hy => Ioo_subset_Icc_self (hdom y hy).2))
    (fun y hy => ⟨hl.trans (hdom y hy).1.1, hl.trans (hdom y hy).2.1, hne _ (hdom y hy).1,
      hmir y ▸ hne _ (hdom y hy).2⟩)
    (fun y hy => ⟨A.pos _ (Ioo_subset_Icc_self (hdom y (Ioo_subset_Icc_self hy)).2),
      hmir y ▸ div_pos_iff.mpr (mul_pos_iff.mp (A.side _ (hdom y (Ioo_subset_Icc_self hy)).2))⟩)
    (fun y hy => A.deriv y (hdom y (Ioo_subset_Icc_self hy)).1)
    (fun y hy => by
      have hh :=
        (A.deriv _ (hdom y (Ioo_subset_Icc_self hy)).2).comp y
          ((hasDerivAt_id' y).const_sub (p.K - p.a))
      simpa [mir, Function.comp_def] using hh) (by simp [m, mirror_mid]) hmatched
  exact ⟨⟨s, hms, hse, hmatched, hpoly, hcentral⟩⟩

private theorem Match.paired_neg {p : Params} {l r σ : ℝ} {A : Profile p l r σ} (P : Match A)
    (hend : mir p l < r) :
    (∫ u in mir p P.s..P.s, isoclineSlope p u / (σ * (A.X u - isocline p u))) < 0 := by
  let m := mid p
  let c := P.s
  let c' := mir p c
  have hcm : c' < m := by dsimp [c', m, mir, mid, c]; have := P.hm; dsimp [mid] at this; linarith
  have hl : l < c' := by dsimp [c', mir, c]; have := P.he; dsimp [mir] at this; linarith
  have hcr : c < r := P.he.trans hend
  have hsub (u : ℝ) (hu : u ∈ Icc c' c) : u ∈ Ioo l r := ⟨hl.trans_le hu.1, hu.2.trans_lt hcr⟩
  have hinc : Icc m c ⊆ Icc c' c := Icc_subset_Icc_left hcm.le
  have hmir : MapsTo (mir p) (Icc m c) (Icc c' c) := by
    intro u hu
    dsimp [m, c', mid, mir] at *
    have hm := P.hm
    dsimp [mid] at hm; exact ⟨by linarith [hu.2], by dsimp [c] at *; linarith [hu.1]⟩
  let N (s : ℝ) := σ * (A.X s - isocline p s)
  let g (s : ℝ) := isoclineSlope p s / N s
  have hn (s : ℝ) (hs : s ∈ Icc c' c) : 0 < N s := A.side _ (hsub s hs)
  have hNc : ContinuousOn N (Icc c' c) := by
    have hA := A.hc.mono (show Icc c' c ⊆ Icc l r from Icc_subset_Icc hl.le hcr.le)
    unfold N isocline; fun_prop
  have hgc : ContinuousOn g (Icc c' c) := by
    unfold g isoclineSlope; fun_prop (disch := exact fun s hs => (hn s hs).ne')
  have hrel (s : ℝ) : N (mir p s) - N s = A.gap s := by
    simp only [N, Profile.gap, mir, isocline_reflect]
    ring
  have hle (s : ℝ) (hs : s ∈ Icc m c) : N s ≤ N (mir p s) := by
    rcases hs.1.eq_or_lt with h | h
    · simp [← h, m, mirror_mid]
    rcases hs.2.lt_or_eq with h' | h'
    · exact sub_nonneg.mp (hrel s ▸ (P.gap_pos s ⟨h, h'⟩).le)
    · rw [h']
      dsimp only [N, c]; rw [P.matched, show isocline p (mir p P.s) = _ from isocline_reflect p P.s]
  have hstrict : ∃ s ∈ Ioo m c, N s < N (mir p s) := by
    obtain ⟨s, hs, hs'⟩ := exists_between P.hm
    exact ⟨s, ⟨hs, hs'⟩, sub_pos.mp (hrel s ▸ P.gap_pos s ⟨hs, hs'⟩)⟩
  have hneg := central_integral_neg p (a := m) rfl P.hm (hNc.mono hinc)
    (hNc.comp (by unfold mir; fun_prop) hmir) (fun s hs => hn s (hinc hs)) hle hstrict
  have hf (s : ℝ) : isoclineSlope p s * (1 / N s - 1 / N (mir p s)) = g s + g (mir p s) := by
    unfold g; rw [show isoclineSlope p (mir p s) = _ from isoclineSlope_reflect p s]; ring
  have hik := (hgc.mono hinc).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) P.hm.le
  have hfk :=
    (hgc.comp (by unfold mir; fun_prop) hmir).intervalIntegrable_of_Icc (μ :=
      MeasureTheory.volume) P.hm.le
  change (∫ s in m..c, isoclineSlope p s * (1 / N s - 1 / N (mir p s))) < 0 at hneg
  simp_rw [hf] at hneg
  change IntervalIntegrable g MeasureTheory.volume m c at hik
  change IntervalIntegrable (fun s => g (mir p s)) MeasureTheory.volume m c at hfk
  rw [intervalIntegral.integral_add hik hfk] at hneg
  have heq := intervalIntegral.integral_comp_sub_left (a := m) (b := c) g (p.K - p.a)
  rw [show p.K - p.a - m = m from mirror_mid p] at heq
  change (∫ s in m..c, g (mir p s)) = ∫ s in c'..m, g s at heq
  rw [heq, add_comm, intervalIntegral.integral_add_adjacent_intervals
    ((hgc.mono (Icc_subset_Icc_right P.hm.le)).intervalIntegrable_of_Icc hcm.le) hik] at hneg
  exact hneg

private theorem Match.coords {p : Params} {l r σ : ℝ} {A : Profile p l r σ} (P : Match A)
    (hl : 0 < l) (hlm : l < mid p) (hend : mir p l < r) (hK : p.a + 2 * p.lam < p.K) :
    P.s ∈ Ioo l r ∧ mir p P.s ∈ Ioo l r ∧ mir p P.s < P.s ∧
      mir p P.s < p.lam ∧ mirrorPolynomial p (mir p P.s) ≤ 0 := by
  have h₁ := hlm.trans P.hm
  have h₂ := P.he.trans hend
  have hmir : l < mir p P.s := by have := P.he; dsimp [mir] at *; linarith
  have hma : mir p P.s < P.s := by have := P.hm; dsimp [mid, mir] at *; linarith
  have heq : mirrorPolynomial p P.s = P.s * (mir p P.s - p.lam) + mir p P.s * (P.s - p.lam) := by
    unfold mirrorPolynomial mir; ring
  have hsl : p.lam < P.s := by have := P.hm; dsimp [mid] at this; linarith
  have hmirLam : mir p P.s < p.lam := by
    by_contra! h
    have hh := add_nonneg (mul_nonneg (hl.trans h₁).le (sub_nonneg.mpr h))
      (mul_nonneg (hl.trans hmir).le (sub_nonneg.mpr hsl.le))
    exact P.poly.not_ge (heq ▸ hh)
  have hrefl : mirrorPolynomial p (mir p P.s) = mirrorPolynomial p P.s := by
    unfold mirrorPolynomial mir
    ring
  exact ⟨⟨h₁, h₂⟩, ⟨hmir, hma.trans h₂⟩, hma, hmirLam, hrefl ▸ P.poly.le⟩

-- The two central contributions are strictly negative, and the matched outer contributions have
-- nonpositive sum.
private theorem oval_negative {p : Params} {z : ℝ → State} {T : ℝ} (O : Oval p z T)
    (hc : Cycles p z T) (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) :
    (∫ t in 0..T, divField p (z t)) < 0 := by
  let l := (z O.L).1
  let r := (z O.R).1
  obtain ⟨A, B, hA, hB⟩ := O.profiles hc hm
  have hbal := O.width_balance hc hm (by linarith [p.a_pos, p.lam_pos hm])
  rw [← hA, ← hB] at hbal
  have hr := reflected_left_inside A B hm hK O.hleft O.hright O.hlow O.hhigh hbal
  obtain ⟨Q⟩ := A.crossing hm hK O.hleft O.hright O.hlow hr
  obtain ⟨P⟩ := B.crossing hm hK O.hleft O.hright O.hlow hr
  obtain ⟨hQ, hQ', hQQ, hQl, hQG⟩ := Q.coords O.hleft O.hlow hr hK
  obtain ⟨hP, hP', hPP, hPl, hPG⟩ := P.coords O.hleft O.hlow hr hK
  let a := O.lower.time (mir p P.s)
  let b := O.lower.time P.s
  let c := O.upper.time Q.s
  let d := O.upper.time (mir p Q.s)
  have ha := O.lower.interior_mem _ hP'; have hb := O.lower.interior_mem _ hP
  have hc' := O.upper.interior_mem _ hQ; have hd := O.upper.interior_mem _ hQ'
  have hSa : (z a).1 = mir p P.s := O.lower.right_inv _ (Ioo_subset_Icc_self hP')
  have hSb : (z b).1 = P.s := O.lower.right_inv _ (Ioo_subset_Icc_self hP)
  have hSc : (z c).1 = Q.s := O.upper.right_inv _ (Ioo_subset_Icc_self hQ)
  have hSd : (z d).1 = mir p Q.s := O.upper.right_inv _ (Ioo_subset_Icc_self hQ')
  have hab : a < b :=
    (O.inc.lt_iff_lt (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)).mp
      (by change (z a).1 < (z b).1; rwa [hSa, hSb])
  have hbc : b < c := hb.2.trans hc'.1
  have hcd : c < d := by
    by_contra! h
    have hh := O.dec.antitoneOn (Ioo_subset_Icc_self hd) (Ioo_subset_Icc_self hc') h
    change (z c).1 ≤ (z d).1 at hh; rw [hSc, hSd] at hh; exact hQQ.not_ge hh
  have hda : d < T + a := hd.2.trans (by have := ha.1; dsimp only [a]; linarith)
  have ha₀ : 0 < a := O.hL.trans ha.1
  have hb₀ := ha₀.trans hab
  have hc₀ := hb₀.trans hbc
  have hd₀ := hc₀.trans hcd
  let V := fun t => divRemainder p (z t)
  have hbot : (∫ t in a..b, V t) < 0 := by
    have hEq := central_arc_substitution (X := B.X) ha₀.le hab.le hc.2.1 hc.2.2.1
      (fun t ht => by rw [hB]; unfold Branch.pred; rw [O.lower.left_inv t
        ⟨ha.1.le.trans ht.1, ht.2.trans hb.2.le⟩])
      (fun t ht => (O.lowGap t ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩).ne')
      (B.hc.mono
        (show _ ⊆ Icc l r from
          (image_mono (Icc_subset_Icc ha.1.le hb.2.le)).trans O.lower.range_eq.subset))
    change (∫ t in a..b, V t) = _ at hEq
    rw [hEq, hSa, hSb]
    simpa only [neg_one_mul, neg_sub] using P.paired_neg hr
  have htop : (∫ t in c..d, V t) < 0 := by
    have hEq := central_arc_substitution (X := A.X) hc₀.le hcd.le hc.2.1 hc.2.2.1
      (fun t ht => by rw [hA]; unfold Branch.pred; rw [O.upper.left_inv t
        ⟨hc'.1.le.trans ht.1, ht.2.trans hd.2.le⟩])
      (fun t ht => (O.upGap t ⟨hc'.1.trans_le ht.1, ht.2.trans_lt hd.2⟩).ne)
      (A.hc.mono
        (show _ ⊆ Icc l r from
          (image_mono (Icc_subset_Icc hc'.1.le hd.2.le)).trans O.upper.range_eq.subset))
    change (∫ t in c..d, V t) = _ at hEq
    rw [hEq, hSc, hSd, intervalIntegral.integral_symm]
    have hh := Q.paired_neg hr
    simp only [one_mul] at hh
    convert hh using 1
    rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr
    intro s _
    change - (isoclineSlope p s / (isocline p s - A.X s)) = _
    rw [← div_neg, neg_sub]
  let k := max (mir p P.s) (mir p Q.s)
  have hk : k < p.lam := max_lt hPl hQl
  have hG : mirrorPolynomial p k ≤ 0 := by
    rcases max_choice (mir p P.s)
      (mir p Q.s) with h | h <;> dsimp only [k] <;> rw [h] <;> assumption
  have hmatchP : (z a).2 = (z b).2 := by simpa only [hB, Branch.pred] using P.matched
  have hmatchQ : (z d).2 = (z c).2 := by simpa only [hA, Branch.pred] using Q.matched
  have hp := hc.2.2.2.2.1
  have hTa : z (T + a) = z a := by simpa [add_comm] using hp a ha₀.le
  have hwing := outer_arcs_cancel hm hK hc.2.1 hc.2.2.1 hc.2.2.2.1 hd₀.le hda.le hb₀.le hbc.le hk hG
    (fun t ht => by
      rcases le_or_gt t (T + O.L) with hh | hh
      · have h := O.dec.antitoneOn (Ioo_subset_Icc_self hd) ⟨hd.1.le.trans ht.1, hh⟩ ht.1
        change (z t).1 ≤ (z d).1 at h
        rw [hSd] at h
        exact h.trans (le_max_right ..)
      · have hs : t - T ∈ Icc O.L O.R :=
          ⟨by linarith, by have := ha.2; change a < O.R at this; linarith [ht.2]⟩
        have h :=
          O.inc.monotoneOn hs (Ioo_subset_Icc_self ha) (by change t - T ≤ a; linarith [ht.2])
        have he := hp (t - T) (O.hL.le.trans hs.1); rw [sub_add_cancel] at he
        change (z (t - T)).1 ≤ (z a).1 at h
        rw [hSa] at h
        rw [he]; exact h.trans (le_max_left ..))
    (fun t ht => by
      rcases le_or_gt t O.R with hh | hh
      · have h := O.inc.monotoneOn (Ioo_subset_Icc_self hb) ⟨hb.1.le.trans ht.1, hh⟩ ht.1
        have hk₁ := le_max_left (mir p P.s) (mir p Q.s)
        change (z b).1 ≤ (z t).1 at h
        rw [hSb] at h
        exact le_trans (by dsimp [k, mir] at hk₁ ⊢; linarith) h
      · have h := O.dec.antitoneOn ⟨hh.le, ht.2.trans hc'.2.le⟩ (Ioo_subset_Icc_self hc') ht.2
        have hk₂ := le_max_right (mir p P.s) (mir p Q.s)
        exact le_trans (by dsimp [k, mir] at *; linarith) (hSc ▸ h)) hmatchQ (by rwa [hTa])
  have hvc : ContinuousOn V (Ici 0) := by
    have hS := hc.2.1.continuousOn_fst; unfold V divRemainder
    fun_prop (disch :=
      exact fun s hs => mul_ne_zero p.K_pos.ne' (add_pos p.a_pos (hc.2.1.fst_pos hc.2.2.1 hs)).ne')
  have hI (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :=
    (hvc.mono (show Icc x y ⊆ Ici 0 from fun _ h => hx.trans h.1)).intervalIntegrable_of_Icc (μ :=
      MeasureTheory.volume) hxy
  have hshift :=
    shifted_integral (u := V) ha₀.le hc.1 hvc (fun t ht => congrArg (divRemainder p) (hp t ht))
  rw [cycle_divergence_eq hc]
  change (∫ t in 0..T, V t) < 0
  change (∫ t in d..(T + a), V t) + (∫ t in b..c, V t) ≤ 0 at hwing
  rw [← hshift, ← intervalIntegral.integral_add_adjacent_intervals
    (hI a d ha₀.le ((hab.trans hbc).trans hcd).le) (hI d (T + a) hd₀.le hda.le),
    ← intervalIntegral.integral_add_adjacent_intervals (hI a c ha₀.le (hab.trans hbc).le)
      (hI c d hc₀.le hcd.le),
    ← intervalIntegral.integral_add_adjacent_intervals (hI a b ha₀.le hab.le)
      (hI b c hb₀.le hbc.le)]
  linarith

variable (p : Params)

/-- **Case (iii): paradox of enrichment and Cheng's unique limit cycle.** For positive parameters
with `m > D₀` and `K > a + 2λ`,
(1) the coexistence equilibrium `(λ, x*)` has both coordinates positive and is Lyapunov unstable:
there is `ε > 0` such that for every `δ > 0` some solution on `[0, ∞)` with positive initial
densities starts within `δ` of it and is at distance at least `ε` at some time `t ≥ 0`;
(2) existence: there is a nonconstant periodic solution `c` with positive coordinates and period
`T > 0` (`c (t + T) = c t` for all `t ≥ 0`, and `c t ≠ c 0` for some `t ≥ 0`); (3) uniqueness:
every nonconstant periodic solution with positive initial densities has the same orbit
`{c t | t ≥ 0}`; (4) stability: there is `δ > 0` such that every solution with positive initial
densities whose initial point is within distance `δ` of this orbit approaches it, i.e. its
distance to the orbit tends to `0`.

Source: Cheng (1981), Theorem 1. -/
public theorem unique_limit_cycle (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) :
    0 < p.coexistenceEq.1 ∧ 0 < p.coexistenceEq.2 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ z : ℝ → ℝ × ℝ, p.IsSolution z ∧ 0 < (z 0).1 ∧
        0 < (z 0).2 ∧ dist (z 0) p.coexistenceEq < δ ∧
          ∃ t : ℝ, 0 ≤ t ∧ ε ≤ dist (z t) p.coexistenceEq) ∧
      ∃ c : ℝ → ℝ × ℝ, ∃ T : ℝ, 0 < T ∧ p.IsSolution c ∧ 0 < (c 0).1 ∧ 0 < (c 0).2 ∧
        (∀ t, 0 ≤ t → c (t + T) = c t) ∧ (∃ t, 0 ≤ t ∧ c t ≠ c 0) ∧
        (∀ w : ℝ → ℝ × ℝ, ∀ T' : ℝ, 0 < T' → p.IsSolution w → 0 < (w 0).1 → 0 < (w 0).2 →
          (∀ t, 0 ≤ t → w (t + T') = w t) → (∃ t, 0 ≤ t ∧ w t ≠ w 0) →
          w '' Set.Ici 0 = c '' Set.Ici 0) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → ℝ × ℝ, p.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
          infDist (z 0) (c '' Set.Ici 0) < δ →
          Tendsto (fun t => infDist (z t) (c '' Set.Ici 0)) atTop (𝓝 0) := by
  have hneg (z : ℝ → State) (T : ℝ) (hc : Cycles p z T) (hu : hitsUpper p z 0)
      (hf : isFirstUpperReturn p z T) : (∫ t in 0..T, divField p (z t)) < 0 := by
    obtain ⟨O⟩ := oval_exists hc hm hK hu hf
    exact oval_negative O hc hm hK
  have huniq : ∀ c w T U, Cycles p c T → Cycles p w U → w '' Ici 0 = c '' Ici 0 :=
    fun _ _ _ _ hc hw => orbit_uniqueness_of_negative hm hK hneg hc hw
  obtain ⟨hl, hx, hi⟩ := positive_unstable p hm hK
  obtain ⟨c, T, hc, δ, hδ, hnear⟩ := cycle_with_neighborhood p hm hK
  have hc' := hc
  obtain ⟨hT, hz, hs, hx', hp, hn⟩ := hc'
  refine ⟨hl, hx, hi, c, T, hT, hz, hs, hx', hp, hn,
    fun w T' hT' hw h₁ h₂ hper hnc => huniq c w T T' hc ⟨hT', hw, h₁, h₂, hper, hnc⟩,
    δ, hδ, fun z hsol hS hx₀ hdist => ?_⟩
  obtain ⟨hSK, hne⟩ := hnear _ hdist
  obtain ⟨w, T', hw, ht⟩ := approaches_some_cycle hm hK hsol hS hx₀ hSK hne
  rwa [huniq c w T T' hc hw] at ht

end WantedExt.Biology.Ecology.RosenzweigMacArthurWanted.Params

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.ZeroBoundarySobolev
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuity and energy for a zero-boundary Sobolev evolution

On a single full-measure set, differences in the dual are integrals of the weak derivative.
Polarization on a tagged partition then gives the energy identity. Tags are chosen using
an integral error estimate; neither of the fixed endpoints needs to be a Lebesgue point.
-/

open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.PDE.ZeroBoundarySobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace MathlibExt.Analysis.PDE.BochnerEnergyTrace

variable {n : ℕ} (U : TopologicalSpace.Opens (E n))

/-- Real `L²` on `U` for Lebesgue measure. -/
public abbrev H := Lp ℝ 2 (volume.restrict (U : Set (E n)))

/-- The zero-boundary Sobolev space of order one and exponent two with its Sobolev norm. -/
public abbrev V := SobolevZero 1 2 U le_rfl (by norm_num) (by norm_num)

/-- The continuous real dual of `V U`, with the operator norm. -/
public abbrev D := V U →L[ℝ] ℝ

/-- The inclusion of the zero-boundary space into real `L²`. -/
@[expose] public def inc : V U →L[ℝ] H U := SobolevZero.toLp

/-- The distributional time derivative of `u` is `g` in the dual of `V U`, using the `L²`
inner product for the inclusion into the dual and scalar tests supported inside `(0,T)`. -/
@[expose] public def weakTime (T : ℝ) (u : ℝ → V U) (g : ℝ → D U) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
    (∫ t in Ioo 0 T, deriv ψ t • ((innerSL ℝ (inc U (u t))).comp (inc U))) =
      -∫ t in Ioo 0 T, ψ t • g t

/-! ## Choosing the partition -/

-- Each interior tag is charged once on each side. The increments of `P` pay both charges;
-- `R` accounts for the integrated errors between tags. The two outer endpoints stay fixed.
private theorem mesh {A : Set ℝ} {e P R F : ℝ → ℝ} {a b h : ℝ} (hh : 0 < h)
    (tag : ∀ x, a ≤ x → x + h ≤ b → ∃ z ∈ A, x < z ∧ z < x + h ∧ h * e z ≤ P (x + h) - P x)
    (localBound : ∀ s ∈ A, ∀ t ∈ A, a ≤ s → s ≤ t → t ≤ b → t - s ≤ 2 * h →
      |F t - F s| ≤ R t - R s + 3 * h * (e s + e t))
    (N : ℕ) (x y s t : ℝ) (hlen : y = x + N * h) (hs : s ∈ A) (ht : t ∈ A)
    (has : a ≤ s) (hsx : s ≤ x) (hxs : x ≤ s + h) (hyt : y ≤ t) (hty : t ≤ y + h)
    (htb : t ≤ b) :
    |F t - F s| ≤ R t - R s + 3 * h * (e s + e t) + 6 * (P y - P x) := by
  induction N generalizing x s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hlen
    subst y
    simpa using localBound s hs t ht has (hsx.trans hyt) htb (by linarith)
  | succ N ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hlen
    have hx : x + h ≤ y := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hh.le]
    obtain ⟨z, hz, hxz, hzx, he⟩ := tag x (has.trans hsx) (hx.trans (hyt.trans htb))
    have hsz := hsx.trans hxz.le
    have hzt := ih (x + h) z (by linarith) hz (has.trans hsz) hzx.le (by linarith)
    have hfirst := localBound s hs z hz has hsz (by linarith) (by linarith)
    linarith [abs_sub_le (F t) (F z) (F s)]

private abbrev time (T : ℝ) := (volume : Measure ℝ).restrict (Ioo 0 T)

variable {T a b : ℝ}

private theorem onInterval {X : Type} [NormedAddCommGroup X] {f : ℝ → X}
    (hf : Integrable f (time T)) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable f volume a b := by
  have hc : IntegrableOn f (Icc 0 T) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hf
  exact (hc.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem primitive_sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}
    (hf : Integrable f (time T)) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    (∫ t in (0 : ℝ)..b, f t) - (∫ t in (0 : ℝ)..a, f t) = ∫ t in a..b, f t := by
  have h0 := left_mem_Icc.mpr (ha.1.trans ha.2)
  exact intervalIntegral.integral_interval_sub_left (onInterval hf h0 hb) (onInterval hf h0 ha)

private theorem goodTag {A : Set ℝ} (hA : ∀ᵐ x ∂time T, x ∈ A) {e : ℝ → ℝ}
    (he : Integrable e (time T)) (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) :
    ∃ z ∈ A, a < z ∧ z < b ∧ (b - a) * e z ≤ ∫ x in a..b, e x := by
  have sub : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha hb
  have good := (ae_restrict_of_ae_restrict_of_subset sub hA).and
    (ae_restrict_mem (μ := volume) measurableSet_Ioo)
  have hne : (volume : Measure ℝ).restrict (Ioo a b) ≠ 0 := by
    rw [← ae_neBot, ae_restrict_neBot, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨z, hz, hz'⟩ := exists_notMem_null_le_average hne
    (he.mono_measure (Measure.restrict_mono_set _ sub)) (ae_iff.mp good)
  obtain ⟨hzA, hza, hzb⟩ := not_not.mp hz
  refine ⟨z, hzA, hza, hzb, ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab.le), smul_eq_mul] at hz'
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact (le_inv_mul_iff₀ (sub_pos.mpr hab)).mp hz'

private theorem total_le {f : ℝ → ℝ} (hf : Integrable f (time T)) (hn : ∀ t, 0 ≤ f t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in a..b, f t) ≤ ∫ t, f t ∂time T := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_set hf (ae_of_all _ hn) (Filter.Eventually.of_forall
    (fun x hx => Ioo_subset_Ioo ha hb hx))

private theorem tagCost {X : Type} [NormedAddCommGroup X] {x y u v : X} {r : ℝ}
    (h : ‖u - v‖ ≤ r) : ‖x - y‖ ^ 2 ≤ 3 * (‖x - u‖ ^ 2 + r ^ 2 + ‖y - v‖ ^ 2) := by
  have hx : ‖x - y‖ ≤ ‖x - u‖ + r + ‖y - v‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub u v y
    rw [norm_sub_rev v y] at this
    linarith [norm_sub_le_norm_sub_add_norm_sub x u y]
  apply (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans
  nlinarith [sq_nonneg (‖x - u‖ - r), sq_nonneg (‖x - u‖ - ‖y - v‖), sq_nonneg (‖y - v‖ - r)]

private theorem errorBound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) (x y z p q w : X) {r : ℝ} (hr : 0 < r)
    (hp : ‖p - w‖ ≤ r) (hq : ‖q - w‖ ≤ r) :
    |r * (L (x + y) - 2 * L z)| ≤
      (r ^ 2 * ‖L‖ ^ 2 + 3 * ‖z - w‖ ^ 2) +
      (3 * r ^ 2 + 3 / 2 * (‖x - p‖ ^ 2 + ‖y - q‖ ^ 2)) := by
  have bound (v : X) : 2 * (r * |L v|) ≤ r ^ 2 * ‖L‖ ^ 2 + ‖v‖ ^ 2 := by
    have hv := L.le_opNorm v
    rw [Real.norm_eq_abs] at hv
    nlinarith [mul_le_mul_of_nonneg_left hv hr.le, sq_nonneg (r * ‖L‖ - ‖v‖)]
  rw [show L (x + y) - 2 * L z = L (x - z) + L (y - z) by simp only [map_add, map_sub]; ring,
    abs_mul, abs_of_pos hr]
  nlinarith [bound (x - z), bound (y - z), tagCost (x := x) (y := z) hp,
    tagCost (x := y) (y := z) hq,
    mul_le_mul_of_nonneg_left (abs_add_le (L (x - z)) (L (y - z))) hr.le]

section Energy

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {u : ℝ → X} {g : ℝ → X →L[ℝ] ℝ} {A : Set ℝ} {Q : ℝ → ℝ}

/-- Specialize `ContinuousLinearMap.memLp_of_bilin` to the dual pairing of two `L²` maps. -/
private theorem integrablePair (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T)) :
    Integrable (fun t => 2 * g t (u t)) (time T) := by
  exact (memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ).memLp_of_bilin 1 hu hg)).const_mul 2

-- Young's inequality is applied to both endpoint errors before integration. `r` controls
-- both the oscillation of the continuous approximation and the weight of the dual term.
private theorem localError (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T))
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b)
    (hq : Q b - Q a = ∫ t in a..b, g t (u a + u b))
    (p : ℝ → X) (hp : MemLp p 2 (time T)) {r h : ℝ} (hr : 0 < r) (hlen : b - a ≤ 2 * h)
    (hosc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖p s - p t‖ ≤ r) :
    let e := fun t => ‖u t - p t‖ ^ 2
    let cost := fun t => r ^ 2 * ‖g t‖ ^ 2 + 3 * e t
    |r * (Q b - Q a - ∫ t in a..b, 2 * g t (u t))| ≤
      (∫ t in a..b, cost t) + 3 * r ^ 2 * (b - a) + 3 * h * (e a + e b) := by
  intro e cost
  have hi : Integrable e (time T) := (hu.sub hp).norm.integrable_sq
  have hc : Integrable cost (time T) :=
    (hg.norm.integrable_sq.const_mul _).add (hi.const_mul _)
  have heval : Integrable (fun t => g t (u a + u b)) (time T) :=
    (ContinuousLinearMap.apply ℝ ℝ (u a + u b)).integrable_comp (hg.integrable (by norm_num))
  have hi' := (onInterval heval ha hb).sub (onInterval (integrablePair hu hg) ha hb)
  let c := 3 * r ^ 2 + 3 / 2 * (e a + e b)
  have hc' : IntervalIntegrable (fun _ => c) volume a b := intervalIntegrable_const
  rw [hq, ← intervalIntegral.integral_sub (onInterval heval ha hb)
    (onInterval (integrablePair hu hg) ha hb), ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  apply (intervalIntegral.integral_mono_on hab (hi'.const_mul r).abs
    ((onInterval hc ha hb).add hc') (fun t ht => errorBound (g t) _ _ _ _ _ _ hr
      (hosc _ (left_mem_Icc.mpr hab) t ht) (hosc _ (right_mem_Icc.mpr hab) t ht))).trans
  rw [intervalIntegral.integral_add (onInterval hc ha hb) hc', intervalIntegral.integral_const,
    smul_eq_mul]
  have hn : 0 ≤ e a + e b := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold c
  linarith [mul_le_mul_of_nonneg_right hlen hn]

private theorem taggedEstimate (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T))
    (hA : ∀ᵐ t ∂time T, t ∈ A) (ha : a ∈ A) (hb : b ∈ A)
    (ha0 : 0 ≤ a) (hbT : b ≤ T) (hab : a < b)
    (hq : ∀ s ∈ A, ∀ t ∈ A, Q t - Q s = ∫ y in s..t, g y (u s + u t))
    {r : ℝ} (hr : 0 < r) :
    r * |Q b - Q a - ∫ t in a..b, 2 * g t (u t)| ≤
      r ^ 2 * ((∫ t, ‖g t‖ ^ 2 ∂time T) + 3 * (b - a) + 12) := by
  have hu' : MemLp u (ENNReal.ofReal 2) (time T) := by norm_num; exact hu
  obtain ⟨p, _, he, hpc, hp⟩ := hu'.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num) (show 0 < r ^ 2 by positivity)
  norm_num at he hp
  let e := fun t => ‖u t - p t‖ ^ 2
  let P := fun x => ∫ t in (0 : ℝ)..x, e t
  let cost := fun t => r ^ 2 * ‖g t‖ ^ 2 + 3 * e t
  let R := fun x => (∫ t in (0 : ℝ)..x, cost t) + 3 * r ^ 2 * x
  let F := fun x => r * (Q x - ∫ t in (0 : ℝ)..x, 2 * g t (u t))
  have hi : Integrable e (time T) := (hu.sub hp).norm.integrable_sq
  have hc : Integrable cost (time T) :=
    (hg.norm.integrable_sq.const_mul _).add (hi.const_mul _)
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hpc.continuousOn (s := Icc a b))) r hr
  have hpos : 0 < e a + e b + 1 := by unfold e; positivity
  let d := min (δ / 2) (r ^ 2 / (e a + e b + 1))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / d)
  have hn : (0 : ℝ) < N := lt_trans (div_pos (sub_pos.mpr hab) hd) hN
  let h := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hn
  have hs : h < d := (div_lt_iff₀ hn).mpr (by nlinarith [(div_lt_iff₀ hd).mp hN])
  have hδ' := hs.trans_le (min_le_left _ _)
  have het := (lt_div_iff₀ hpos).mp (hs.trans_le (min_le_right _ _))
  have bound : |F b - F a| ≤ R b - R a + 3 * h * (e a + e b) + 6 * (P b - P a) := by
    refine mesh (a := a) (b := b) hh ?_ ?_ N a b a b ?_ ha hb le_rfl le_rfl (by linarith)
      le_rfl (by linarith) le_rfl
    · intro x hax hxb
      obtain ⟨z, hz, h1, h2, h3⟩ := goodTag hA hi (ha0.trans hax) (hxb.trans hbT)
        (show x < x + h by linarith)
      refine ⟨z, hz, h1, h2, ?_⟩
      unfold P
      rw [primitive_sub hi (sub ⟨hax, by linarith⟩) (sub ⟨by linarith, hxb⟩)]
      simpa only [add_sub_cancel_left] using h3
    · intro s hs t ht has hst htb hlen
      have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
      have s0 := sub (hsub (left_mem_Icc.mpr hst))
      have t0 := sub (hsub (right_mem_Icc.mpr hst))
      have hloc := localError hu hg s0 t0 hst (hq s hs t ht) p hp hr hlen
        (fun x hx y hy => by
          rw [← dist_eq_norm]
          apply hmod x (hsub hx) y (hsub hy)
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
      unfold F R
      rw [← mul_sub, sub_sub_sub_comm, primitive_sub (integrablePair hu hg) s0 t0,
        add_sub_add_comm, primitive_sub hc s0 t0, ← mul_sub]
      exact hloc
    · unfold h
      field_simp
      ring
  have a0 := sub (left_mem_Icc.mpr hab.le)
  have b0 := sub (right_mem_Icc.mpr hab.le)
  unfold F R P at bound
  rw [← mul_sub, sub_sub_sub_comm, primitive_sub (integrablePair hu hg) a0 b0,
    abs_mul, abs_of_pos hr, add_sub_add_comm, primitive_sub hc a0 b0,
    primitive_sub hi a0 b0] at bound
  have hle : (∫ t in a..b, e t) ≤ r ^ 2 :=
    (total_le hi (fun _ => sq_nonneg _) ha0 hab.le hbT).trans he
  have hgl := total_le hg.norm.integrable_sq (fun _ => sq_nonneg _) ha0 hab.le hbT
  unfold cost at bound
  rw [intervalIntegral.integral_add ((onInterval hg.norm.integrable_sq a0 b0).const_mul _)
    ((onInterval hi a0 b0).const_mul _), intervalIntegral.integral_const_mul (r ^ 2),
    intervalIntegral.integral_const_mul (3 : ℝ)] at bound
  linarith [mul_le_mul_of_nonneg_left hgl (sq_nonneg r)]

private theorem energyIdentity (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T))
    (hA : ∀ᵐ t ∂time T, t ∈ A) (sub : A ⊆ Icc 0 T)
    (hq : ∀ s ∈ A, ∀ t ∈ A, Q t - Q s = ∫ y in s..t, g y (u s + u t))
    (ha : a ∈ A) (hb : b ∈ A) : Q b - Q a = ∫ t in a..b, 2 * g t (u t) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, ← this hb ha (le_of_not_ge hab)]
    ring
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let K := (∫ t, ‖g t‖ ^ 2 ∂time T) + 3 * (b - a) + 12
  have hk : 0 < K := by
    have := integral_nonneg (μ := time T) (f := fun t => ‖g t‖ ^ 2) (fun _ => sq_nonneg _)
    unfold K
    linarith
  by_contra hne
  let d := |Q b - Q a - ∫ t in a..b, 2 * g t (u t)|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  let r := d / (2 * K)
  have hr : 0 < r := by unfold r; positivity
  have hle : r * d ≤ r ^ 2 * K := taggedEstimate hu hg hA ha hb (sub ha).1 (sub hb).2 hab hq hr
  have hmul : r * (2 * K) = d := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_pos hr hd, congrArg (fun z => r * z) hmul]

end Energy

/-! ## Recovering a primitive in the dual -/

section Distribution

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem testPrimitive (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioo 0 T) (hi : ∫ t in Ioo 0 T, f t = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 T ∧ deriv ψ = f := by
  let F := fun t => ∫ x in (0 : ℝ)..t, f x
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have hder : deriv F = f := funext fun t => (hF t).deriv
  let K := insert (T / 2) (tsupport f)
  have hk : IsCompact K := IsCompact.insert hc _
  have kne : K.Nonempty := ⟨_, mem_insert _ _⟩
  have incl : K ⊆ Ioo 0 T := insert_subset (by constructor <;> linarith) hs
  obtain ⟨l, hmin⟩ := hk.exists_isLeast kne
  obtain ⟨r, hmax⟩ := hk.exists_isGreatest kne
  have h0 := (incl hmin.1).1
  have ht := (incl hmax.1).2
  have supp : Function.support F ⊆ Icc l r := by
    intro t hne
    change F t ≠ 0 at hne
    constructor
    · by_contra! hl
      apply hne
      have hz : EqOn f (fun _ => 0) (uIcc 0 t) := by
        intro x hx
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact (hx.2.trans_lt (max_lt h0 hl)).not_ge (hmin.2 (mem_insert_of_mem _ hm))
      exact (intervalIntegral.integral_congr hz).trans intervalIntegral.integral_zero
    · by_contra! hr
      apply hne
      have hz : EqOn f (fun _ => 0) (uIcc T t) := by
        intro x hx
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact ((lt_min ht hr).trans_le hx.1).not_ge (hmax.2 (mem_insert_of_mem _ hm))
      unfold F
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf.continuous.intervalIntegrable 0 T)
        (hf.continuous.intervalIntegrable T t), intervalIntegral.integral_congr hz,
        intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, hi]
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun t => (hF t).differentiableAt, hder.symm ▸ hf⟩,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc supp, ?_, hder⟩
  exact (closure_minimal supp isClosed_Icc).trans (Icc_subset_Ioo h0 ht)

private theorem primitiveWeak {g : ℝ → Y} (hg : Integrable g (time T))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ioo 0 T) :
    (∫ t in Ioo 0 T, deriv ψ t • ∫ s in (0 : ℝ)..t, g s) = -∫ t in Ioo 0 T, ψ t • g t := by
  let K := fun t s => if s < t then deriv ψ t • g s else 0
  have hd := (contDiff_infty_iff_deriv.mp hψ).2.continuous
  have hdi : Integrable (deriv ψ) (time T) :=
    (hd.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hi : Integrable (Function.uncurry K) ((time T).prod (time T)) := by
    have ho : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    exact (hdi.smul_prod hg).indicator ho
  calc
    _ = ∫ t, ∫ s, K t s ∂time T ∂time T := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T))]
        with t ht
      have hset : Ioo 0 T ∩ Iio t = Ioo 0 t := by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩
      change _ = ∫ s in Ioo 0 T, (Iio t).indicator (fun s => deriv ψ t • g s) s
      rw [setIntegral_indicator measurableSet_Iio, hset, integral_smul,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫ s, ∫ t, K t s ∂time T ∂time T := integral_integral_swap hi
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T))]
        with s hs'
      have hset : Ioo 0 T ∩ Ioi s = Ioo s T := by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; constructor
        · exact fun h => ⟨h.2, h.1.2⟩
        · exact fun h => ⟨⟨hs'.1.trans h.1, h.2⟩, h.1⟩
      have hT : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl T (hs h).2
      change (∫ t in Ioo 0 T, (Ioi s).indicator (fun t => deriv ψ t • g s) t) = _
      rw [setIntegral_indicator measurableSet_Ioi, hset, integral_smul_const,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs'.2.le,
        intervalIntegral.integral_deriv_eq_sub (fun t _ => (contDiff_infty_iff_deriv.mp hψ).1 t)
          (hd.intervalIntegrable _ _), hT, zero_sub, neg_smul]

omit [CompleteSpace Y] in
private theorem testIntegrable {v : ℝ → Y} (hv : Integrable v (time T))
    {ψ : ℝ → ℝ} (hc : Continuous ψ) : Integrable (fun t => ψ t • v t) (time T) := by
  have hv' : IntegrableOn v (Icc 0 T) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hv
  exact (hv'.continuousOn_smul hc.continuousOn isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem weakConstant (hT : 0 < T) {v : ℝ → Y} (hv : Integrable v (time T))
    (hz : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, deriv ψ t • v t) = 0) : ∃ c, ∀ᵐ t ∂time T, v t = c := by
  let b : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by linarith, by linarith⟩
  let ρ := b.normed volume
  have hd : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hs : tsupport ρ ⊆ Ioo 0 T := by
    rw [show tsupport ρ = Metric.closedBall (T / 2) (T / 4) from b.tsupport_normed_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    constructor <;> linarith
  have hone : (∫ t in Ioo 0 T, ρ t) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (hs h)]
    exact b.integral_normed
  let c := ∫ t in Ioo 0 T, ρ t • v t
  refine ⟨c, ?_⟩
  have hi : Integrable (fun t => v t - c) (time T) := hv.sub (integrable_const c)
  have he := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (IntegrableOn.locallyIntegrableOn hi) (μ := volume)
  suffices ∀ᵐ t ∂volume, t ∈ Ioo 0 T → v t - c = 0 by
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (this.mono fun _ h ht => sub_eq_zero.mp (h ht))
  apply he
  intro ψ hψ hc hsub
  let d := ∫ t in Ioo 0 T, ψ t
  have hdρ : ContDiff ℝ ∞ (fun t => d • ρ t) :=
    (show ContDiff ℝ ∞ (fun _ : ℝ => d) from contDiff_const).smul hd
  have hρ : HasCompactSupport (fun t => d • ρ t) :=
    HasCompactSupport.smul_left (f := fun _ => d) b.hasCompactSupport_normed
  have htest : tsupport (fun t => ψ t - d • ρ t) ⊆ Ioo 0 T :=
    (tsupport_sub ψ (fun t => d • ρ t)).trans
      (union_subset hsub ((tsupport_smul_subset_right (fun _ => d) ρ).trans hs))
  have hz' : (∫ t in Ioo 0 T, ψ t - d • ρ t) = 0 := by
    rw [integral_sub ((hψ.continuous.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      ((hdρ.continuous.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self),
      integral_smul, hone, smul_eq_mul, mul_one, sub_self]
  obtain ⟨φ, hφ, hφc, hφs, hφd⟩ := testPrimitive hT (hψ.sub hdρ) (hc.sub hρ) htest hz'
  have hzero := hz φ hφ hφc hφs
  rw [hφd] at hzero
  simp only [sub_smul, smul_assoc] at hzero
  have hdv : Integrable (fun t => d • (ρ t • v t)) (time T) :=
    (testIntegrable hv hd.continuous).smul d
  rw [integral_sub (testIntegrable hv hψ.continuous) hdv, integral_smul] at hzero
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) (by
    intro t ht
    rw [image_eq_zero_of_notMem_tsupport (f := ψ) (fun h => ht (hsub h)), zero_smul])]
  simp only [smul_sub]
  rw [integral_sub (testIntegrable hv hψ.continuous)
    (testIntegrable (integrable_const c) hψ.continuous), integral_smul_const]
  exact hzero

end Distribution

private def dual (v : V U) : D U := (innerSL ℝ (inc U v)).comp (inc U)

variable {U} {u : ℝ → V U} {g : ℝ → D U} {A : Set ℝ}

private theorem goodTimes (hT : 0 < T) (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T))
    (hw : weakTime U T u g) :
    ∃ A ⊆ Icc 0 T, (∀ᵐ t ∂time T, t ∈ A) ∧
      ∀ s ∈ A, ∀ t ∈ A, dual U (u t) - dual U (u s) = ∫ x in s..t, g x := by
  let J := fun t => dual U (u t)
  let G := fun t => ∫ x in (0 : ℝ)..t, g x
  have hJ : Integrable J (time T) := by
    let P := (ContinuousLinearMap.compL ℝ (V U) (H U) ℝ).flip (inc U)
    exact ((P.comp ((innerSL ℝ).comp (inc U))).integrable_comp (hu.integrable (by norm_num)))
  have hgi := hg.integrable (by norm_num)
  have hG : Integrable G (time T) := by
    have hi : IntegrableOn g (uIcc 0 T) := by
      rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioo]; exact hgi
    have hc := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le hT.le] at hc
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨c, hc⟩ := weakConstant hT (hJ.sub hG) (by
    intro ψ hψ hψc hs
    have hd := (contDiff_infty_iff_deriv.mp hψ).2.continuous
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (testIntegrable hJ hd) (testIntegrable hG hd)]
    exact sub_eq_zero.mpr ((hw ψ hψ hψc hs).trans (primitiveWeak hgi ψ hψ hs).symm))
  refine ⟨{t | t ∈ Icc 0 T ∧ J t - G t = c}, fun _ h => h.1, ?_, ?_⟩
  · filter_upwards [hc, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T))]
      with t ht ht'
    exact ⟨Ioo_subset_Icc_self ht', ht⟩
  · intro s hs t ht
    have h1 : J t - G t = c := ht.2
    have h2 : J s - G s = c := hs.2
    change J t - J s = _
    rw [← primitive_sub hgi hs.1 ht.1]
    change J t - J s = G t - G s
    rw [sub_eq_iff_eq_add.mp h1, sub_eq_iff_eq_add.mp h2, add_sub_add_left_eq_sub]

private theorem paired (x y : V U) (hg : IntervalIntegrable g volume a b)
    (he : dual U y - dual U x = ∫ t in a..b, g t) :
    ‖inc U y‖ ^ 2 - ‖inc U x‖ ^ 2 = ∫ t in a..b, g t (x + y) := by
  have h : ‖inc U y‖ ^ 2 - ‖inc U x‖ ^ 2 = (dual U y - dual U x) (x + y) := by
    simp only [sub_apply, dual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      map_add, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (inc U y) (inc U x)]
    ring
  rw [h, he]
  exact ((ContinuousLinearMap.apply ℝ ℝ (x + y)).intervalIntegral_comp_comm hg).symm

/-! ## Strong continuity and the trace bound -/

private theorem variation (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T))
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    |∫ t in a..b, 2 * g t (u t)| ≤ ∫ t in a..b, ‖g t‖ ^ 2 + ‖u t‖ ^ 2 := by
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  apply intervalIntegral.integral_mono_on hab (onInterval (integrablePair hu hg) ha hb).abs
    (onInterval (hg.norm.integrable_sq.add hu.norm.integrable_sq) ha hb)
  intro t _
  have ht := (g t).le_opNorm (u t)
  rw [Real.norm_eq_abs] at ht
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Pi.add_apply]
  nlinarith [sq_nonneg (‖g t‖ - ‖u t‖)]

private theorem uniformOnGood (hT : 0 ≤ T) (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T))
    (hA : ∀ᵐ t ∂time T, t ∈ A) (sub : A ⊆ Icc 0 T)
    (hd : ∀ s ∈ A, ∀ t ∈ A, dual U (u t) - dual U (u s) = ∫ x in s..t, g x)
    (he : ∀ s ∈ A, ∀ t ∈ A, ‖inc U (u t)‖ ^ 2 - ‖inc U (u s)‖ ^ 2 =
      ∫ x in s..t, 2 * g x (u x)) : UniformContinuousOn (fun t => inc U (u t)) A := by
  let v := fun t => inc U (u t)
  let j := fun t => ‖g t‖ ^ 2 + ‖u t‖ ^ 2
  let P := fun t => ∫ x in (0 : ℝ)..t, j x
  have hj : Integrable j (time T) := hg.norm.integrable_sq.add hu.norm.integrable_sq
  have hgi := hg.integrable (by norm_num)
  have bound (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ A) (hab : a < b) :
      dist (v a) (v b) ^ 2 ≤ 8 * (P b - P a) := by
    obtain ⟨z, hz, haz, hzb, htag⟩ := goodTag hA hu.norm.integrable_sq (sub ha).1 (sub hb).2 hab
    have hjab := onInterval hj (sub ha) (sub hb)
    have hgab := onInterval hgi.norm (sub ha) (sub hb)
    have hnorm : 2 * (∫ t in a..b, ‖g t‖) * ‖u z‖ ≤ (∫ t in a..b, j t) := by
      have h1 := onInterval hg.norm.integrable_sq (sub ha) (sub hb)
      have h2 := onInterval hu.norm.integrable_sq (sub ha) (sub hb)
      have hk : IntervalIntegrable (fun _ => ‖u z‖ ^ 2) volume a b := intervalIntegrable_const
      have hle := intervalIntegral.integral_mono_on hab.le (hgab.const_mul (2 * ‖u z‖))
        (h1.add hk) (by
          intro t _
          change 2 * ‖u z‖ * ‖g t‖ ≤ ‖g t‖ ^ 2 + ‖u z‖ ^ 2
          nlinarith [sq_nonneg (‖g t‖ - ‖u z‖)])
      rw [intervalIntegral.integral_add h1 hk, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at hle
      unfold j
      rw [intervalIntegral.integral_add h1 h2]
      linarith
    have hsub (s : ℝ) (hs : s ∈ A) (t : ℝ) (ht : t ∈ A) (hsa : a ≤ s) (hst : s ≤ t)
        (htb : t ≤ b) : |‖v t‖ ^ 2 - ‖v s‖ ^ 2| ≤ (∫ x in a..b, j x) ∧
        ‖dual U (u t) - dual U (u s)‖ ≤ ∫ x in a..b, ‖g x‖ := by
      unfold v
      rw [he s hs t ht, hd s hs t ht]
      exact ⟨(variation hu hg (sub hs) (sub ht) hst).trans
        (intervalIntegral.integral_mono_interval hsa hst htb
          (ae_of_all _ fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)) hjab),
        (intervalIntegral.norm_integral_le_integral_norm hst).trans
          (intervalIntegral.integral_mono_interval hsa hst htb (ae_of_all _ fun _ => norm_nonneg _)
            hgab)⟩
    have osc (y : ℝ) (hy : |‖v y‖ ^ 2 - ‖v z‖ ^ 2| ≤ ∫ x in a..b, j x)
        (hd' : ‖dual U (u y) - dual U (u z)‖ ≤ ∫ x in a..b, ‖g x‖) :
        ‖v y - v z‖ ^ 2 ≤ 2 * ∫ x in a..b, j x := by
      have h := (dual U (u y) - dual U (u z)).le_opNorm (u z)
      rw [Real.norm_eq_abs] at h
      have hle := (neg_le_abs _).trans
        (h.trans (mul_le_mul_of_nonneg_right hd' (norm_nonneg _)))
      simp only [dual, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq] at hle
      unfold v at hy ⊢
      rw [norm_sub_sq_real]
      linarith only [hle, hnorm, (le_abs_self _).trans hy]
    obtain ⟨ha₁, ha₂⟩ := hsub a ha z hz le_rfl haz.le hzb.le
    rw [abs_sub_comm] at ha₁
    rw [norm_sub_rev] at ha₂
    obtain ⟨hb₁, hb₂⟩ := hsub z hz b hb haz.le hzb.le le_rfl
    have hdist := dist_triangle_right (v a) (v b) (v z)
    simp only [dist_eq_norm] at hdist ⊢
    unfold P
    rw [primitive_sub hj (sub ha) (sub hb)]
    apply (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans
    nlinarith only [osc a ha₁ ha₂, osc b hb₁ hb₂, sq_nonneg (‖v a - v z‖ - ‖v b - v z‖)]
  have hc : ContinuousOn P (Icc 0 T) := by
    have hj' : IntegrableOn j (uIcc 0 T) := by
      rw [uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioo]; exact hj
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hj'
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε ^ 2 / 8) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb hab
  have hlt := hm a (sub ha) b (sub hb) hab
  rw [Real.dist_eq, abs_lt] at hlt
  change dist (v a) (v b) < ε
  rcases lt_trichotomy a b with hl | rfl | hl
  · nlinarith only [bound a ha b hb hl, hlt.1, hε]
  · simpa using hε
  · rw [dist_comm]
    nlinarith only [bound b hb a ha hl, hlt.2, hε]

private theorem extendGood {Y : Type} [NormedAddCommGroup Y] [CompleteSpace Y]
    {v : ℝ → Y} (hT : 0 < T) (hA : ∀ᵐ t ∂time T, t ∈ A) (sub : A ⊆ Icc 0 T)
    (hc : UniformContinuousOn v A) :
    ∃ w : ℝ → Y, ContinuousOn w (Icc 0 T) ∧ w =ᵐ[time T] v := by
  classical
  let B := {x : Icc 0 T | (x : ℝ) ∈ A}
  have hcl : Ioo 0 T ⊆ closure A := by
    intro x hx
    apply mem_closure_iff.mpr
    intro O hO hxO
    have hopen := hO.inter (isOpen_Ioo (a := 0) (b := T))
    have hne : volume (O ∩ Ioo 0 T) ≠ 0 := hopen.measure_ne_zero _ ⟨x, hxO, hx⟩
    have : (ae (volume.restrict (O ∩ Ioo 0 T))).NeBot := ae_restrict_neBot.mpr hne
    obtain ⟨z, hz, hz'⟩ := ((ae_restrict_mem (μ := volume) hopen.measurableSet).and
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hA)).exists
    exact ⟨z, hz.1, hz'⟩
  have hd : Dense B := by
    intro x
    rw [closure_subtype]
    have hsub : A ⊆ Subtype.val '' B := fun t ht => ⟨⟨t, sub ht⟩, ht, rfl⟩
    apply closure_mono hsub
    apply closure_minimal hcl isClosed_closure
    rw [closure_Ioo hT.ne]
    exact x.2
  let φ : B → Y := fun x => v x.val.val
  have hφ : UniformContinuous φ := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
    exact ⟨δ, hδ, fun {x y} hxy => h _ x.2 _ y.2 hxy⟩
  let w : ℝ → Y := fun t => if ht : t ∈ Icc 0 T then hd.extend φ ⟨t, ht⟩ else 0
  refine ⟨w, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · have eq : (Icc 0 T).domRestrict w = hd.extend φ := by
      funext t
      simp only [domRestrict, w, dite_eq_left t.2]
    rw [eq]
    exact (hd.uniformContinuous_extend hφ).continuous
  · filter_upwards [hA] with t ht
    simp only [w, dite_eq_left (sub ht)]
    exact hd.extend_eq hφ.continuous (⟨⟨t, sub ht⟩, ht⟩ : B)

private theorem normIntegral {X : Type} [NormedAddCommGroup X] {v : ℝ → X}
    (hv : MemLp v 2 (time T)) : (∫ t, ‖v t‖ ^ 2 ∂time T) = lpNorm v 2 (time T) ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
  have h : 0 ≤ ∫ t, ‖v t‖ ^ 2 ∂time T := integral_nonneg (fun t => sq_nonneg _)
  norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt h]

private theorem traceBound (hT : 0 < T) (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T))
    {w : ℝ → H U} (hae : w =ᵐ[time T] (fun t => inc U (u t)))
    (he : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = ∫ x in s..t, 2 * g x (u x)) :
    ∀ t ∈ Icc 0 T, ‖w t‖ ≤ Real.sqrt (1 + 1 / T) * (lpNorm u 2 (time T) + lpNorm g 2 (time T)) := by
  intro t ht
  -- An average over the original curve suffices; no time endpoint has a prescribed value.
  obtain ⟨z, hz, hz0, hzT, htag⟩ := goodTag (A := {t | w t = inc U (u t)}) hae
    hu.norm.integrable_sq le_rfl le_rfl hT
  have hinc : ‖inc U (u z)‖ ≤ ‖u z‖ := by
    apply ((inc U).le_opNorm _).trans
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold inc SobolevZero.toLp
    apply LinearMap.mkContinuous_norm_le
    norm_num
  let e := lpNorm u 2 (time T)
  let d := lpNorm g 2 (time T)
  have he' : 0 ≤ e := lpNorm_nonneg
  have hd : 0 ≤ d := lpNorm_nonneg
  have hz' : ‖w z‖ ^ 2 ≤ e ^ 2 / T := by
    rw [sub_zero, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at htag
    rw [show w z = inc U (u z) from hz]
    apply (pow_le_pow_left₀ (norm_nonneg _) hinc 2).trans
    rw [le_div_iff₀ hT, mul_comm, show e ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂time T from (normIntegral hu).symm]
    exact htag
  have delta (s : ℝ) (hs : s ∈ Icc 0 T) (r : ℝ) (hr : r ∈ Icc 0 T) (hsr : s ≤ r) :
      |‖w r‖ ^ 2 - ‖w s‖ ^ 2| ≤ e ^ 2 + d ^ 2 := by
    rw [he s hs r hr]
    apply (variation hu hg hs hr hsr).trans
    have hj : Integrable (fun x => ‖g x‖ ^ 2 + ‖u x‖ ^ 2) (time T) :=
      hg.norm.integrable_sq.add hu.norm.integrable_sq
    apply (total_le hj (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hs.1 hsr hr.2).trans
    rw [integral_add hg.norm.integrable_sq hu.norm.integrable_sq, normIntegral hu,
      normIntegral hg, add_comm]
  have hab : ‖w t‖ ^ 2 - ‖w z‖ ^ 2 ≤ e ^ 2 + d ^ 2 := by
    have hzI : z ∈ Icc 0 T := ⟨hz0.le, hzT.le⟩
    rcases le_total z t with h | h
    · exact (le_abs_self _).trans (delta z hzI t ht h)
    · exact (abs_sub_le_iff.mp (delta t ht z hzI h)).2
  have hn : 0 ≤ 1 / T := by positivity
  have h1 : ‖w t‖ ^ 2 ≤ (1 + 1 / T) * e ^ 2 + d ^ 2 := by
    linarith [show e ^ 2 / T = 1 / T * e ^ 2 by ring]
  change ‖w t‖ ≤ Real.sqrt (1 + 1 / T) * (e + d)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [h1, mul_nonneg hn (sq_nonneg d),
    mul_le_mul_of_nonneg_left (show e ^ 2 + d ^ 2 ≤ (e + d) ^ 2 by nlinarith)
      (show 0 ≤ 1 + 1 / T by positivity)]

private theorem trace (hT : 0 < T) (hu : MemLp u 2 (time T)) (hg : MemLp g 2 (time T))
    (hw : weakTime U T u g) :
    ∃ w : ℝ → H U, ContinuousOn w (Icc 0 T) ∧ w =ᵐ[time T] (fun t => inc U (u t)) ∧
      (∀ t ∈ Icc 0 T, ‖w t‖ ≤ Real.sqrt (1 + 1 / T) *
        (lpNorm u 2 (time T) + lpNorm g 2 (time T))) ∧
      AbsolutelyContinuousOnInterval (fun t => ‖w t‖ ^ 2) 0 T ∧
      ∀ᵐ t ∂time T, HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * g t (u t)) t := by
  obtain ⟨A, sub, hA, hd⟩ := goodTimes hT hu hg hw
  have he (s : ℝ) (hs : s ∈ A) (t : ℝ) (ht : t ∈ A) :
      ‖inc U (u t)‖ ^ 2 - ‖inc U (u s)‖ ^ 2 = ∫ x in s..t, 2 * g x (u x) :=
    energyIdentity (Q := fun x => ‖inc U (u x)‖ ^ 2) hu hg hA sub
      (fun a ha b hb => paired _ _ (onInterval (hg.integrable (by norm_num)) (sub ha) (sub hb))
        (hd a ha b hb)) hs ht
  obtain ⟨w, hc, hae⟩ := extendGood hT hA sub (uniformOnGood hT.le hu hg hA sub hd he)
  have : (ae (time T)).NeBot := ae_restrict_neBot.mpr (by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hT)).ne')
  obtain ⟨a, ha⟩ := hA.exists
  let j := fun x => 2 * g x (u x)
  let c := ‖inc U (u a)‖ ^ 2
  let P := fun x => (∫ y in a..x, j y) + c
  have hi := integrablePair hu hg
  have hint : IntervalIntegrable j volume 0 T :=
    onInterval hi (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le)
  have hai : a ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact sub ha
  have hac : AbsolutelyContinuousOnInterval P 0 T :=
    (hint.absolutelyContinuousOnInterval_intervalIntegral hai).add
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hP : EqOn P (fun t => ‖w t‖ ^ 2) (Icc 0 T) := by
    apply Measure.eqOn_Icc_of_ae_eq volume hT.ne _ _ (hc.norm.pow 2)
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [hA, hae] with t ht hwt
      change P t = ‖w t‖ ^ 2
      rw [hwt]
      exact (sub_eq_iff_eq_add.mp (he a ha t ht)).symm
    · simpa only [uIcc_of_le hT.le] using hac.continuousOn
  refine ⟨w, hc, hae, traceBound hT hu hg hae ?_, hac.congr ?_, ?_⟩
  · intro s hs t ht
    rw [← show P s = ‖w s‖ ^ 2 from hP hs, ← show P t = ‖w t‖ ^ 2 from hP ht]
    unfold P
    rw [add_sub_add_right_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (onInterval hi (sub ha) ht)
      (onInterval hi (sub ha) hs)
  · rw [uIcc_of_le hT.le]; exact hP
  · rw [time, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht
    intro ht'
    have hit : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht'
    apply ((ht hit a hai).add_const c).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with s hs
    exact (hP hs).symm

/-! ## Cylinder representatives -/

private theorem orderZero {f : E n → ℝ} (hf : MemLp f 2 (volume.restrict (U : Set (E n)))) :
    sobolevNorm 0 2 U f ≤ eLpNorm f 2 (volume.restrict (U : Set (E n))) := by
  have hi : LocallyIntegrableOn f (U : Set (E n)) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))
  rw [sobolevNorm, multiIndices_zero, Finset.sum_singleton]
  exact iInf₂_le f ⟨hf.aestronglyMeasurable, isWeakDerivOn_zero_self hi⟩

private theorem cylinderRep {w : ℝ → H U} {f : ℝ → E n → ℝ}
    (hw : ContinuousOn w (Icc 0 T)) (hae : w =ᵐ[time T] (fun t => inc U (u t)))
    (hf : MemLqSobolev 2 1 2 T U f) (hrep : ∀ᵐ t ∂time T,
      MemH10On U (f t) ∧ f t =ᵐ[volume.restrict (U : Set (E n))] inc U (u t)) :
    ∃ F : ℝ → E n → ℝ, F =ᵐ[time T] f ∧ MemLqSobolev 2 1 2 T U F ∧
      (∀ᵐ t ∂time T, MemH10On U (F t)) ∧
      (∀ t ∈ Icc 0 T, F t =ᵐ[volume.restrict (U : Set (E n))] w t) ∧ MemCSobolev 0 T U F := by
  classical
  let μ := volume.restrict (U : Set (E n))
  let F : ℝ → E n → ℝ := fun t => if f t =ᵐ[μ] w t then f t else w t
  have hf' : F =ᵐ[time T] f := by
    filter_upwards [hae, hrep] with t ht htf
    have hft : f t =ᵐ[μ] w t := by rw [ht]; exact htf.2
    simp only [F, hft, ite_true]
  have hFw (t : ℝ) : F t =ᵐ[μ] w t := by
    unfold F
    split
    · assumption
    · rfl
  have hLp (t : ℝ) : MemLp (F t) 2 μ := (Lp.memLp (w t)).ae_eq (hFw t).symm
  refine ⟨F, hf', ?_, ?_, fun t _ => hFw t, ?_⟩
  · obtain ⟨hm, hsp, hn⟩ := hf
    refine ⟨hm.congr ?_, ?_, ?_⟩
    · unfold cylinder
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μ)).ae hf'] with p hp
      exact congrFun hp.symm p.2
    · filter_upwards [hf', hsp] with t ht htf
      rwa [ht]
    · unfold lqSobolevNorm at hn ⊢
      exact (eLpNorm_congr_ae (hf'.fun_comp (sobolevNorm 1 2 (U : Set (E n))))).trans_lt hn
  · filter_upwards [hf', hrep] with t ht htf
    obtain ⟨hlp, hd⟩ := htf.1
    rw [ht]
    exact ⟨hlp, hd⟩
  · refine ⟨fun t _ => ⟨hLp t, (orderZero (U := U) (hLp t)).trans_lt (hLp t)⟩, ?_⟩
    intro t ht
    have hlim : Tendsto (fun s => ENNReal.ofReal ‖w s - w t‖) (𝓝[Icc 0 T] t) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun s => w s - w t) (Icc 0 T) t :=
        (hw t ht).sub continuousWithinAt_const
      simpa using ENNReal.tendsto_ofReal hc.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun s => ?_)
    apply (orderZero (U := U) ((hLp s).sub (hLp t))).trans
    have he : F s - F t =ᵐ[μ] ⇑(w s - w t) :=
      ((hFw s).sub (hFw t)).trans (Lp.coeFn_sub _ _).symm
    rw [eLpNorm_congr_ae he, ← Lp.eNorm_def, ofReal_norm]

/-- Lions–Magenes trace and energy identity. For positive `T` there is a positive constant
independent of the dimension and open set `U`. A square-integrable zero-boundary Sobolev
curve with square-integrable weak time derivative in its dual has a continuous `L²` trace on
`[0,T]` bounded by that constant times the sum of the two time norms. Its squared norm is
absolutely continuous with derivative twice the dual pairing almost everywhere. A supplied
mixed Sobolev representative with almost everywhere `H¹₀` slices representing the curve can
be modified on a null set of times to represent the trace at every time, preserving both
memberships and giving order-zero Sobolev continuity. -/
public theorem bochnerEnergyTrace (T : ℝ) : 0 < T →
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (U : TopologicalSpace.Opens (E n))
      (u : ℝ → V U) (g : ℝ → D U),
      let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
      MemLp u 2 μ → MemLp g 2 μ → weakTime U T u g →
      ∃ w : ℝ → H U, ContinuousOn w (Icc 0 T) ∧ w =ᵐ[μ] (fun t => inc U (u t)) ∧
        (∀ f : ℝ → E n → ℝ, MemLqSobolev 2 1 2 T U f →
          (∀ᵐ t ∂μ, MemH10On U (f t) ∧ f t =ᵐ[volume.restrict (U : Set (E n))] inc U (u t)) →
          ∃ F : ℝ → E n → ℝ, F =ᵐ[μ] f ∧ MemLqSobolev 2 1 2 T U F ∧
            (∀ᵐ t ∂μ, MemH10On U (F t)) ∧ (∀ t ∈ Icc 0 T,
              F t =ᵐ[volume.restrict (U : Set (E n))] w t) ∧ MemCSobolev 0 T U F) ∧
        (∀ t ∈ Icc 0 T, ‖w t‖ ≤ C * (lpNorm u 2 μ + lpNorm g 2 μ)) ∧
        AbsolutelyContinuousOnInterval (fun t => ‖w t‖ ^ 2) 0 T ∧
        ∀ᵐ t ∂μ, HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * g t (u t)) t := by
  intro hT
  refine ⟨Real.sqrt (1 + 1 / T), by positivity, ?_⟩
  intro n U u g μ hu hg hw
  obtain ⟨w, hc, hae, hb, hac, hd⟩ := trace hT hu hg hw
  exact ⟨w, hc, hae, fun _ hf hrep => cylinderRep hc hae hf hrep, hb, hac, hd⟩

end MathlibExt.Analysis.PDE.BochnerEnergyTrace

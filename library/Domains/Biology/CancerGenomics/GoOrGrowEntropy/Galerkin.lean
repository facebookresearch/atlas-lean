/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Roots
public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Spatial
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# A Galerkin step in the entropy variable

The entropy is the sum of two scaled copies of `x log x`. Its tangent inequality controls
both the time difference and the switching term. Testing by the entropy variable gives the
sign needed to apply Brouwer's theorem on the coefficient space.
-/

open Real Filter Metric Set MeasureTheory Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

variable {n : ℕ} {Ω : Set (E n)} {ρ : E n → ℝ} {p₀ε v₀ε : ℝ → E n → ℝ}

/-- Entropy for a migrating density `x` at cutoff `K`, with `0 log 0 = 0`. -/
@[expose] public noncomputable def cutoffEntropy (K x : ℝ) : ℝ :=
  x * log x + K * ((1 - x / K) * log (1 - x / K))

/-- For fixed `K`, the cutoff entropy is continuous, including at `0` and `K`. -/
public lemma continuous_cutoffEntropy (K : ℝ) : Continuous (cutoffEntropy K) := by
  exact continuous_mul_log.add (continuous_const.mul (continuous_mul_log.comp
    (show Continuous (fun x : ℝ => 1 - x / K) by fun_prop)))

-- The supporting line inequality from `Real.self_sub_one_le_mul_log` after rescaling by `x`.
private lemma entropy_line {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    x * log x - y * log y ≤ (log x + 1) * (x - y) := by
  rcases hy.eq_or_lt with h | h
  · subst y; simp; linarith
  have h₁ := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (div_nonneg hy hx.le)) hx.le
  rw [log_div h.ne' hx.ne', mul_sub, mul_div_cancel₀ _ hx.ne', ← mul_assoc,
    mul_div_cancel₀ _ hx.ne'] at h₁
  linarith only [h₁]

/-- At positive cutoff `K`, the cutoff entropy of `x ∈ [0,K]` lies between `x − exp 1` and `x²`. -/
public lemma cutoffEntropy_bounds {K x : ℝ} (hK : 0 < K) (hx : x ∈ Icc 0 K) :
    x - exp 1 ≤ cutoffEntropy K x ∧ cutoffEntropy K x ≤ x ^ 2 := by
  have h₀ := div_nonneg hx.1 hK.le
  have h₁ := sub_nonneg.mpr ((div_le_one hK).mpr hx.2)
  constructor
  · have h := entropy_line (exp_pos 1) hx.1
    rw [log_exp] at h
    have ht := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log h₁) hK.le
    rw [sub_right_comm, sub_self, zero_sub, mul_neg, mul_div_cancel₀ _ hK.ne'] at ht
    unfold cutoffEntropy
    linarith only [ht, h]
  · have ht := mul_nonpos_of_nonneg_of_nonpos hK.le (mul_log_nonpos h₁ (sub_le_self _ h₀))
    unfold cutoffEntropy
    linarith only [ht, mul_le_mul_of_nonneg_left (log_le_self hx.1) hx.1]

/-- For positive cutoff `K` and old density `o ∈ [0,K]`, the entropy increment to the density
at entropy variable `q` is at most the corresponding density increment times `q`. -/
public lemma cutoffEntropy_increment {K o : ℝ} (hK : 0 < K) (ho : o ∈ Icc 0 K) (q : ℝ) :
    cutoffEntropy K (cutoffDensity K q) - cutoffEntropy K o ≤ (cutoffDensity K q - o) * q := by
  set m := cutoffDensity K q
  have hm : m ∈ Ioo 0 K := cutoffDensity_mem hK q
  have hmc := sub_pos.mpr ((div_lt_one hK).mpr hm.2)
  have hoc := sub_nonneg.mpr ((div_le_one hK).mpr ho.2)
  have hq : log m - log (1 - m / K) = q := by
    rw [← log_div hm.1.ne' hmc.ne', div_eq_iff hmc.ne' |>.mpr
      (show m = exp q * (1 - m / K) by unfold m cutoffDensity; field_simp; ring), log_exp]
  have h₁ := entropy_line hm.1 ho.1
  have h₂ := mul_le_mul_of_nonneg_left (entropy_line hmc hoc) hK.le
  have he : K * ((1 - m / K) - (1 - o / K)) = o - m := by field_simp; ring
  rw [← mul_assoc K (log _ + 1), mul_right_comm K, he] at h₂
  unfold cutoffEntropy
  linarith only [h₁, h₂, congrArg (fun t => (m - o) * t) hq]

/-- When `K > 0` is at least `λA/γ`, `0 ≤ p ≤ A` and `0 ≤ h`, the cutoff entropy increment from
any `o ∈ [0,K]` is bounded by the migrating time residual times `q` plus a term linear in `h`
independent of `K` and `q`. -/
public theorem switching_estimate (P : Parameters) {A K h o p : ℝ} (hK : 0 < K)
    (hcap : P.lam * A / P.γ ≤ K) (hh : 0 ≤ h) (ho : o ∈ Icc 0 K) (hp : p ∈ Icc 0 A) (q : ℝ) :
    let m := cutoffDensity K q
    cutoffEntropy K m - cutoffEntropy K o ≤
      (m - o - h * (P.lam * p - P.γ * m)) * q + h * (P.γ * ((P.lam * A / P.γ) ^ 2 + exp 1)) := by
  intro m
  have hr := div_nonneg (mul_nonneg P.lam_pos.le hp.1) P.γ_pos.le
  have hra := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp.2 P.lam_pos.le) P.γ_pos.le
  have hrK : P.lam * p / P.γ ∈ Icc 0 K := ⟨hr, hra.trans hcap⟩
  have hm : m ∈ Icc 0 K := Ioo_subset_Icc_self (cutoffDensity_mem hK q)
  have haux : (P.lam * p - P.γ * m) * q ≤ P.γ * ((P.lam * A / P.γ) ^ 2 + exp 1) := by
    have he : P.lam * p - P.γ * m = P.γ * (P.lam * p / P.γ - m) := by
      rw [mul_sub, mul_div_cancel₀ _ P.γ_pos.ne']
    rw [he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ P.γ_pos.le
    have h₁ := cutoffEntropy_increment hK hrK q
    have h₂ := (cutoffEntropy_bounds hK hrK).2.trans (pow_le_pow_left₀ hr hra 2)
    have h₃ := (cutoffEntropy_bounds hK hm).1
    change cutoffEntropy K m - _ ≤ (m - _) * q at h₁
    linarith only [h₁, h₂, h₃, hm.1]
  have ho' : cutoffEntropy K m - cutoffEntropy K o ≤ (m - o) * q := cutoffEntropy_increment hK ho q
  linarith only [ho', mul_le_mul_of_nonneg_left haux hh]

private lemma zero_on_ball {k : ℕ} {F : E k → E k} (hf : Continuous F) {R : ℝ} (hR : 0 < R)
    (hout : ∀ a, ‖a‖ = R → 0 ≤ ⟪F a, a⟫) : ∃ a, F a = 0 := by
  by_contra! hn
  let G : E k → E k := fun a => -(R / ‖F a‖) • F a
  have hp (a) := norm_pos_iff.mpr (hn a)
  have hG : Continuous G := (continuous_const.div hf.norm (fun a => (hp a).ne')).neg.smul hf
  have hnorm (a) : ‖G a‖ = R := by
    unfold G
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_pos hR (hp a)).le,
      div_mul_cancel₀ _ (hp a).ne']
  have hmap : MapsTo G (closedBall 0 R) (closedBall 0 R) := by
    intro a _
    rw [mem_closedBall, dist_zero_right, hnorm]
  obtain ⟨a, _, ha⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall 0 R) (convex_closedBall 0 R) ⟨0, mem_closedBall_self hR.le⟩
    hG.continuousOn hmap
  have h := hout a (ha ▸ hnorm a)
  have hh : ⟪F a, G a⟫ < 0 := by
    unfold G
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hR (hp a))) (sq_pos_of_pos (hp a))
  rw [ha] at hh
  exact h.not_gt hh

/-- A continuous field on a finite real coefficient space vanishes somewhere if its pairing
with the coefficient vector dominates a strictly positive multiple of the squared norm minus a
constant. -/
public theorem exists_galerkin_zero {k : ℕ} {F : E k → E k} (hf : Continuous F) {c C : ℝ}
    (hc : 0 < c) (h : ∀ a, c * ‖a‖ ^ 2 - C ≤ ⟪F a, a⟫) : ∃ a, F a = 0 := by
  let R := |C / c| + 1
  apply zero_on_ball hf (R := R) (by unfold R; positivity)
  intro a ha
  apply le_trans _ (h a)
  rw [ha, sub_nonneg, mul_comm c, ← div_le_iff₀ hc]
  have h₁ : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg _)
  exact ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)).trans
    (by nlinarith only [h₁] : R ≤ R ^ 2)

@[expose] public section

/-- Fixed data of the entropy scheme: a smooth bounded domain, model parameters and diffusivity,
approximants determining the two boxes, and a positive lower diffusivity bound on that slab
satisfying the strict repellence condition. -/
structure EntropyModel (n : ℕ) where
  /-- Spatial domain. -/
  Ω : Set (E n)
  /-- Defining function. -/
  ρ : E n → ℝ
  domain : IsSmoothBoundedDomain Ω ρ
  /-- Model parameters. -/
  P : Parameters
  /-- Diffusivity. -/
  D : ℝ → ℝ → ℝ → ℝ
  diffusion : DiffusivityAssumption D
  /-- Family determining the proliferation box. -/
  p₀ε : ℝ → E n → ℝ
  /-- Family determining the tissue box. -/
  v₀ε : ℝ → E n → ℝ
  /-- Lower diffusivity bound. -/
  d : ℝ
  d_pos : 0 < d
  lower : ∀ m p v, 0 ≤ m → p ∈ Icc 0 (pBound P Ω p₀ε) → v ∈ Icc 0 (vBound Ω v₀ε) → d ≤ D m p v
  small : P.c₂ < 4 * P.γ * d / (P.μ * pBound P Ω p₀ε ^ 2)

namespace EntropyModel

variable (M : EntropyModel n)

/-- Upper bound on proliferating cells in the entropy scheme. -/
noncomputable abbrev A := pBound M.P M.Ω M.p₀ε

/-- Upper bound on tissue in the entropy scheme. -/
noncomputable abbrev L := vBound M.Ω M.v₀ε

/-- The entropy domain is open, as the strict sublevel set of the defining function. -/
lemma open_domain : IsOpen M.Ω := by
  rw [M.domain.2.1]
  exact isOpen_lt M.domain.1.continuous continuous_const

/-- Spatial derivative in the `i`th coordinate, taken within the closure. -/
noncomputable def dx (f : E n → ℝ) (i : Fin n) (x : E n) : ℝ :=
  fderivWithin ℝ f (closure M.Ω) x (EuclideanSpace.single i 1)

/-- With positive cutoff `K` at least `λA/γ`, a state has three `C¹` fields in the boxes
`[0,K]`, `[0,A]`, and `[0,L]` on the closure of the domain. -/
structure State (K : ℝ) where
  /-- Migrating density. -/
  m : E n → ℝ
  /-- Proliferating density. -/
  p : E n → ℝ
  /-- Tissue density. -/
  v : E n → ℝ
  pos : 0 < K
  cap : M.P.lam * M.A / M.P.γ ≤ K
  cm : ContDiffOn ℝ 1 m (closure M.Ω)
  cp : ContDiffOn ℝ 1 p (closure M.Ω)
  cv : ContDiffOn ℝ 1 v (closure M.Ω)
  bm : ∀ x ∈ closure M.Ω, m x ∈ Icc 0 K
  bp : ∀ x ∈ closure M.Ω, p x ∈ Icc 0 M.A
  bv : ∀ x ∈ closure M.Ω, v x ∈ Icc 0 M.L

variable {M} {K h : ℝ}

/-- Pointwise entropy plus gradient energy, shifted by `1 + exp 1`. -/
noncomputable def State.energy (u : M.State K) (x : E n) : ℝ :=
  1 + exp 1 + cutoffEntropy K (u.m x) +
    ∑ i, gradientEnergy M.P (u.v x) (M.dx u.p i x) (M.dx u.v i x)

/-- A time step is positive and both growth factors over one step are less than one. -/
structure Admissible (M : EntropyModel n) (h : ℝ) : Prop where
  pos : 0 < h
  p : h * M.P.μ < 1
  v : h * M.P.μv < 1

/-- New state for an admissible step from `o`, using the prescribed `C¹` entropy field `q`. -/
noncomputable def State.advance (o : M.State K) (hh : M.Admissible h)
    (q : E n → ℝ) (hq : ContDiffOn ℝ 1 q (closure M.Ω)) : M.State K := by
  let m := fun x => cutoffDensity K (q x)
  have hc := update_contDiffOn M.P o.pos hh.pos.le hh.p hh.v hq o.cp o.cv
    (fun x hx => (o.bp x hx).1) (fun x hx => (o.bv x hx).1)
  have hb (x) (hx : x ∈ closure M.Ω) := update_spec M.P hh.pos.le hh.p hh.v
    (cutoffDensity_mem o.pos (q x)).1.le (o.bp x hx) (o.bv x hx)
  exact ⟨m, fun x => pUpdate M.P h (m x) (o.p x) (o.v x),
    fun x => vUpdate M.P h (m x) (o.p x) (o.v x), o.pos, o.cap, hc.1, hc.2.1, hc.2.2,
    fun x _ => Ioo_subset_Icc_self (cutoffDensity_mem o.pos (q x)),
    fun x hx => (hb x hx).1, fun x hx => (hb x hx).2.1⟩

/-- Cutoff flux in direction `i`, with the same mobility in diffusion and both taxis terms. -/
noncomputable def State.flux (u : M.State K) (q : E n → ℝ) (i : Fin n) (x : E n) : ℝ :=
  let a := u.m x * (1 - u.m x / K)
  M.D (u.m x) (u.p x) (u.v x) * a * M.dx q i x -
    M.P.c₁ * u.v x / (1 + u.v x) * a * M.dx u.v i x + M.P.c₂ * a * M.dx u.p i x

/-- The three weighted squared gradients at a step, summed over spatial directions. -/
noncomputable def State.dissipation (u : M.State K) (q : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, (u.m x * (1 - u.m x / K) * (M.dx q i x) ^ 2 +
    u.m x * (M.dx u.p i x) ^ 2 + u.m x * (M.dx u.v i x) ^ 2)

/-- Unpenalized migrating residual for a step from `o` to `u`, tested against `φ`. -/
noncomputable def State.residual (o u : M.State K) (h : ℝ) (q φ : E n → ℝ) (x : E n) : ℝ :=
  (u.m x - o.m x - h * (M.P.lam * u.p x - M.P.γ * u.m x)) * φ x +
    h * ∑ i, u.flux q i x * M.dx φ i x

private lemma gradient_lower (M : EntropyModel n) :
    ∃ b > 0, ∀ {v : ℝ}, v ∈ Icc 0 M.L → ∀ y z : ℝ,
      b * (y ^ 2 + z ^ 2) ≤ gradientEnergy M.P v y z := by
  let A := M.P.c₂ / M.P.γ / 2
  let B := M.P.c₁ / M.P.α / (2 * (1 + M.L))
  have hL : 0 < M.L := zero_lt_one.trans_le (one_le_vBound M.Ω M.v₀ε)
  have hA : 0 < A := div_pos (div_pos M.P.c₂_pos M.P.γ_pos) (by norm_num)
  have hB : 0 < B := div_pos (div_pos M.P.c₁_pos M.P.α_pos) (by positivity)
  refine ⟨min A B, lt_min hA hB, ?_⟩
  intro v hv y z
  have hv₀ := hv.1
  have hB' : B ≤ M.P.c₁ / M.P.α / (2 * (1 + v)) :=
    div_le_div_of_nonneg_left (div_pos M.P.c₁_pos M.P.α_pos).le (by positivity)
      (by linarith only [hv.2])
  unfold gradientEnergy
  rw [mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg y)).trans_eq
      (by unfold A; ring)
  · exact (mul_le_mul_of_nonneg_right ((min_le_right A B).trans hB') (sq_nonneg z)).trans_eq
      (by ring)

/-- The shifted energy controls `1 + m` plus a fixed positive multiple of both unweighted
gradient squares on the closure, independently of the cutoff. -/
theorem energy_lower (M : EntropyModel n) :
    ∃ b > 0, ∀ {K : ℝ} (u : M.State K) (x : E n), x ∈ closure M.Ω →
      1 + u.m x + b * ∑ i, ((M.dx u.p i x) ^ 2 + (M.dx u.v i x) ^ 2) ≤ u.energy x := by
  obtain ⟨b, hb, h⟩ := gradient_lower M
  refine ⟨b, hb, ?_⟩
  intro K u x hx
  unfold State.energy
  rw [Finset.mul_sum]
  exact add_le_add (by linarith only [(cutoffEntropy_bounds u.pos (u.bm x hx)).1])
    (Finset.sum_le_sum fun i _ => h (u.bv x hx) _ _)

/-- The shifted energy on the closure is at least one. -/
lemma State.one_le_energy (u : M.State K) {x : E n} (hx : x ∈ closure M.Ω) : 1 ≤ u.energy x := by
  obtain ⟨b, hb, h⟩ := energy_lower M
  exact (le_add_of_le_of_nonneg (le_add_of_nonneg_right (u.bm x hx).1) (by positivity)).trans
    (h u x hx)

/-- The dissipation is nonnegative at every point of the closure. -/
lemma State.dissipation_nonneg (u : M.State K) (q : E n → ℝ) {x : E n} (hx : x ∈ closure M.Ω) :
    0 ≤ u.dissipation q x := by
  have hm := u.bm x hx
  have hm₀ := hm.1
  have ha := sub_nonneg.mpr ((div_le_one u.pos).mpr hm.2)
  unfold State.dissipation
  positivity

private lemma sum_dissipation (M : EntropyModel n) :
    ∃ δ > 0, ∃ C > 0, ∀ {K h : ℝ} (o : M.State K) (hh : M.Admissible h)
      (q : E n → ℝ) (hq : ContDiffOn ℝ 1 q (closure M.Ω)) (x : E n), x ∈ M.Ω →
      let u := o.advance hh q hq
      (∑ i, gradientEnergy M.P (u.v x) (M.dx u.p i x) (M.dx u.v i x)) -
        (∑ i, gradientEnergy M.P (o.v x) (M.dx o.p i x) (M.dx o.v i x)) +
        h * δ * u.dissipation q x ≤
      h * ((∑ i, u.flux q i x * M.dx q i x) + C *
        ((∑ i, ((M.dx u.p i x) ^ 2 + (M.dx u.v i x) ^ 2)) +
          ∑ i, ((M.dx o.p i x) ^ 2 + (M.dx o.v i x) ^ 2))) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := discrete_dissipation M.P M.Ω M.p₀ε M.v₀ε M.d_pos M.small
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro K hstep o hh q hq x hx u
  have hx' := subset_closure hx
  have hn : closure M.Ω ∈ 𝓝 x := mem_of_superset (M.open_domain.mem_nhds hx) subset_closure
  have he := update_spec M.P hh.pos.le hh.p hh.v (cutoffDensity_mem o.pos (q x)).1.le
    (o.bp x hx') (o.bv x hx')
  unfold State.dissipation
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hd := update_derivatives M.P o.pos hh.pos.le hh.p hh.v hq o.cp o.cv o.bp o.bv hn
    (EuclideanSpace.single i 1)
  unfold State.flux dx
  simp only [fderivWithin_of_mem_nhds hn, ← add_assoc]
  exact h hh.pos.le o.pos (u.bm x hx') (u.bp x hx').1 (u.bv x hx') (o.bp x hx')
    (o.bv x hx').1 (M.lower _ _ _ (u.bm x hx').1 (u.bp x hx') (u.bv x hx'))
    he.2.2.1 he.2.2.2 hd.2.1 hd.2.2

/-- For any entropy model there are positive constants `δ,C` uniform over all states, admissible
steps and `C¹` entropy fields. At each interior point the energy increment plus `hδ` times
the dissipation is at most the residual tested by the entropy field plus `hC` times the old and
new energies. -/
theorem advance_estimate (M : EntropyModel n) :
    ∃ δ > 0, ∃ C > 0, ∀ {K h : ℝ} (o : M.State K) (hh : M.Admissible h)
      (q : E n → ℝ) (hq : ContDiffOn ℝ 1 q (closure M.Ω)) (x : E n), x ∈ M.Ω →
      let u := o.advance hh q hq
      u.energy x - o.energy x + h * δ * u.dissipation q x ≤
        o.residual u h q q x + h * C * (u.energy x + o.energy x) := by
  obtain ⟨δ, hδ, C, hC, hs⟩ := sum_dissipation M
  obtain ⟨b, hb, hl⟩ := energy_lower M
  let B := M.P.γ * ((M.P.lam * M.A / M.P.γ) ^ 2 + exp 1)
  have hB : 0 < B := mul_pos M.P.γ_pos (by positivity)
  refine ⟨δ, hδ, C / b + B, by positivity, ?_⟩
  intro K h o hh q hq x hx u
  have hx' := subset_closure hx
  have hgrad (v : M.State K) :
      C * (∑ i, ((M.dx v.p i x) ^ 2 + (M.dx v.v i x) ^ 2)) ≤ C / b * v.energy x := by
    have h₁ := hl v x hx'
    field_simp
    linarith only [h₁, (v.bm x hx').1]
  have hrest := mul_le_mul_of_nonneg_left (show 1 ≤ u.energy x + o.energy x from
    (u.one_le_energy hx').trans (le_add_of_nonneg_right (zero_le_one.trans (o.one_le_energy hx'))))
    (mul_nonneg hh.pos.le hB.le)
  have he := switching_estimate M.P o.pos o.cap hh.pos.le (o.bm x hx') (u.bp x hx') (q x)
  change cutoffEntropy K (u.m x) - _ ≤ (u.m x - _ - _ * (_ - _ * u.m x)) * _ + h * B at he
  have hd := hs o hh q hq x hx
  have hg := mul_le_mul_of_nonneg_left (add_le_add (hgrad u) (hgrad o)) hh.pos.le
  unfold State.residual State.energy at *
  linarith only [he, hd, hg, hrest]

section Solve

variable {k : ℕ}

/-- Finite linear combination of test fields with real Euclidean coefficients. -/
noncomputable def trial (φ : Fin k → E n → ℝ) (a : E k) (x : E n) : ℝ :=
  ∑ j, a j * φ j x

variable {φ : Fin k → E n → ℝ}

/-- Every trial field is `C¹` on the closure when the test fields are. -/
lemma trial_smooth (M : EntropyModel n) (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)) (a : E k) :
    ContDiffOn ℝ 1 (trial φ a) (closure M.Ω) := by
  unfold trial
  apply ContDiffOn.sum
  exact fun j _ => contDiffOn_const.mul (hφ j)

private lemma dx_trial (M : EntropyModel n) (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω))
    (a : E k) (i : Fin n) {x : E n} (hx : x ∈ closure M.Ω) :
    M.dx (trial φ a) i x = ∑ j, a j * M.dx (φ j) i x := by
  have hs := M.domain.uniqueDiffOn_closure x hx
  have hd (j) := (hφ j).differentiableOn one_ne_zero x hx
  unfold dx trial
  rw [fderivWithin_fun_sum (A := fun j x => a j * φ j x) hs
    (fun j _ => (hd j).const_mul _), sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderivWithin_const_mul hs (hd j), smul_apply, smul_eq_mul]

private lemma dx_family (M : EntropyModel n) {f : E k → E n → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (univ ×ˢ closure M.Ω)) (i : Fin n) :
    ContinuousOn (fun p : E k × E n => M.dx (f p.1) i p.2) (univ ×ˢ closure M.Ω) := by
  have hs := M.domain.uniqueDiffOn_closure
  have hprod := UniqueDiffOn.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E k)) hs
  have h := (hf.continuousOn_fderivWithin hprod le_rfl).clm_apply
    (continuousOn_const (c := ((0 : E k), (EuclideanSpace.single i (1 : ℝ) : E n))))
  apply h.congr
  rintro ⟨a, x⟩ hx
  have hd := (hf.differentiableOn one_ne_zero (a, x) hx).hasFDerivWithinAt
  have he := hd.comp (s := closure M.Ω) x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) a x).hasFDerivWithinAt (fun _ hy => ⟨mem_univ _, hy⟩)
  unfold dx
  change fderivWithin ℝ (Function.uncurry f ∘ fun y => (a, y)) (closure M.Ω) x _ = _
  rw [he.fderivWithin (hs x hx.2)]
  rfl

/-- Each coordinate derivative within the closure is continuous there for a `C¹` field. -/
lemma dx_continuous (M : EntropyModel n) {f : E n → ℝ} (hf : ContDiffOn ℝ 1 f (closure M.Ω))
    (i : Fin n) : ContinuousOn (M.dx f i) (closure M.Ω) :=
  (hf.continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl).clm_apply continuousOn_const

/-- Energy of a state is continuous up to the boundary. -/
lemma State.energy_continuous (u : M.State K) : ContinuousOn u.energy (closure M.Ω) := by
  apply (continuousOn_const.add ((continuous_cutoffEntropy K).comp_continuousOn
    u.cm.continuousOn)).add
  apply continuousOn_finsetSum
  intro i _
  have hp := M.dx_continuous u.cp i
  have hv := M.dx_continuous u.cv i
  have hc := u.cv.continuousOn
  unfold gradientEnergy
  apply ContinuousOn.add
  · fun_prop
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div (hv.pow 2) (by fun_prop)
  intro x hx
  have := (u.bv x hx).1
  exact (show 0 < 2 * (1 + u.v x) by positivity).ne'

/-- Dissipation is continuous on the closure for a state and a `C¹` entropy field. -/
lemma State.dissipation_continuous (u : M.State K) {q : E n → ℝ}
    (hq : ContDiffOn ℝ 1 q (closure M.Ω)) : ContinuousOn (u.dissipation q) (closure M.Ω) := by
  unfold State.dissipation
  apply continuousOn_finsetSum
  intro i _
  have hd := M.dx_continuous hq i
  have hp := M.dx_continuous u.cp i
  have hv := M.dx_continuous u.cv i
  have hm := u.cm.continuousOn
  fun_prop

private lemma residual_family (o : M.State K) (hh : M.Admissible h)
    (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)) {ψ : E n → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (closure M.Ω)) :
    ContinuousOn (fun p : E k × E n =>
      let q := trial φ p.1
      o.residual (o.advance hh q (trial_smooth M hφ p.1)) h q ψ p.2) (univ ×ˢ closure M.Ω) := by
  let S := (univ : Set (E k)) ×ˢ closure M.Ω
  let q := trial φ
  let u := fun a => o.advance hh (q a) (trial_smooth M hφ a)
  have hq : ContDiffOn ℝ 1 (Function.uncurry q) S := by
    change ContDiffOn ℝ 1 (fun p : E k × E n => ∑ j, p.1 j * φ j p.2) S
    apply ContDiffOn.sum
    intro j _
    have ha : ContDiffOn ℝ 1 (fun p : E k × E n => p.1 j) S :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        (contDiff_fst : ContDiff ℝ 1 (@Prod.fst (E k) (E n)))).contDiffOn
    exact ha.mul ((hφ j).comp (s := S) contDiffOn_snd fun _ hp => hp.2)
  have ho : ContDiffOn ℝ 1 (fun p : E k × E n => o.p p.2) S :=
    o.cp.comp (s := S) contDiffOn_snd fun _ hp => hp.2
  have hw : ContDiffOn ℝ 1 (fun p : E k × E n => o.v p.2) S :=
    o.cv.comp (s := S) contDiffOn_snd fun _ hp => hp.2
  have hs := update_contDiffOn M.P o.pos hh.pos.le hh.p hh.v hq ho hw
    (fun _ hp => (o.bp _ hp.2).1) (fun _ hp => (o.bv _ hp.2).1)
  have hm : ContinuousOn (fun p : E k × E n => (u p.1).m p.2) S := hs.1.continuousOn
  have hp : ContinuousOn (fun p : E k × E n => (u p.1).p p.2) S := hs.2.1.continuousOn
  have hv : ContinuousOn (fun p : E k × E n => (u p.1).v p.2) S := hs.2.2.continuousOn
  have hD : ContinuousOn (fun p : E k × E n => M.D ((u p.1).m p.2) ((u p.1).p p.2)
      ((u p.1).v p.2)) S := M.diffusion.1.continuousOn.comp (hm.prodMk (hp.prodMk hv))
        (fun p h => ⟨((u p.1).bm _ h.2).1, ((u p.1).bp _ h.2).1, ((u p.1).bv _ h.2).1⟩)
  have hc : ContinuousOn (fun p : E k × E n => M.P.c₁ * (u p.1).v p.2 /
      (1 + (u p.1).v p.2)) S := (continuousOn_const.mul hv).div (continuousOn_const.add hv)
        (fun p h => (add_pos_of_pos_of_nonneg one_pos ((u p.1).bv _ h.2).1).ne')
  have hψ' (f : E n → ℝ) (hf : ContinuousOn f (closure M.Ω)) :
      ContinuousOn (fun p : E k × E n => f p.2) S :=
    hf.comp (s := S) continuousOn_snd fun _ hp => hp.2
  change ContinuousOn (fun p : E k × E n => o.residual (u p.1) h (q p.1) ψ p.2) S
  unfold State.residual
  apply ContinuousOn.add
  · exact ((hm.sub (hψ' _ o.cm.continuousOn)).sub (continuousOn_const.mul
      ((continuousOn_const.mul hp).sub (continuousOn_const.mul hm)))).mul (hψ' _ hψ.continuousOn)
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_finsetSum
  intro i _
  have hdp := dx_family M (f := fun a => (u a).p) hs.2.1 i
  have hdv := dx_family M (f := fun a => (u a).v) hs.2.2 i
  have hdq := dx_family M hq i
  have ha : ContinuousOn (fun p : E k × E n => (u p.1).m p.2 * (1 - (u p.1).m p.2 / K)) S :=
    hm.mul (continuousOn_const.sub (hm.div_const K))
  exact ((((hD.mul ha).mul hdq).sub ((hc.mul ha).mul hdv)).add
    ((continuousOn_const.mul ha).mul hdp)).mul (hψ' _ (M.dx_continuous hψ i))

private lemma integral_family (M : EntropyModel n) {f : E k → E n → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ closure M.Ω)) :
    Continuous (fun a => ∫ x in M.Ω, f a x) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc := (isCompact_closedBall a 1).prod M.domain.2.2.2.1.isCompact_closure
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (hf.mono (prod_mono (subset_univ _) subset_rfl))
  apply continuousAt_of_dominated (bound := fun _ => B)
  · refine Eventually.of_forall fun b => ?_
    have h : ContinuousOn (f b) (closure M.Ω) :=
      hf.comp (s := closure M.Ω) (f := fun x => (b, x)) (by fun_prop)
        (fun _ hx => ⟨mem_univ _, hx⟩)
    exact (h.mono subset_closure).aestronglyMeasurable M.open_domain.measurableSet
  · filter_upwards [closedBall_mem_nhds a one_pos] with b hb
    exact ae_restrict_of_forall_mem M.open_domain.measurableSet fun x hx =>
      hB (b, x) ⟨hb, subset_closure hx⟩
  · exact integrableOn_const M.domain.2.2.2.1.measure_lt_top.ne
  · apply ae_restrict_of_forall_mem M.open_domain.measurableSet
    intro x hx
    exact (hf.comp_continuous (f := fun b : E k => (b, x)) (by fun_prop)
      (fun _ => ⟨mem_univ _, subset_closure hx⟩)).continuousAt

private lemma residual_trial (o : M.State K) (hh : M.Admissible h)
    (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)) (a : E k) :
    let q := trial φ a
    let u := o.advance hh q (trial_smooth M hφ a)
    (∫ x in M.Ω, o.residual u h q q x) =
      ∑ j, a j * ∫ x in M.Ω, o.residual u h q (φ j) x := by
  intro q u
  have hi (j) : IntegrableOn (o.residual u h q (φ j)) M.Ω := by
    have hc : ContinuousOn (o.residual u h q (φ j)) (closure M.Ω) :=
      (residual_family o hh hφ (hφ j)).comp (s := closure M.Ω)
        (f := fun x : E n => (a, x)) (by fun_prop) (fun _ hx => ⟨mem_univ _, hx⟩)
    exact (hc.integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure
  have he : EqOn (o.residual u h q q) (fun x => ∑ j, a j * o.residual u h q (φ j) x) M.Ω := by
    intro x hx
    unfold State.residual
    rw [show q = trial φ a from rfl]
    simp only [dx_trial M hφ a _ (subset_closure hx), mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [trial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [setIntegral_congr_fun M.open_domain.measurableSet he,
    integral_finsetSum _ (fun j _ => (hi j).const_mul (a j))]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

/-- Total shifted energy of one state. -/
noncomputable def State.total (u : M.State K) : ℝ := ∫ x in M.Ω, u.energy x

/-- Integrated dissipation for a state and entropy field. -/
noncomputable def State.loss (u : M.State K) (q : E n → ℝ) : ℝ := ∫ x in M.Ω, u.dissipation q x

private lemma integrated_estimate (M : EntropyModel n) :
    ∃ δ > 0, ∃ C > 0, ∀ {K h : ℝ} (o : M.State K) (hh : M.Admissible h)
      {k : ℕ} {φ : Fin k → E n → ℝ} (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)) (a : E k),
      let q := trial φ a
      let u := o.advance hh q (trial_smooth M hφ a)
      u.total - o.total + h * δ * u.loss q ≤
        (∫ x in M.Ω, o.residual u h q q x) + h * C * (u.total + o.total) := by
  obtain ⟨δ, hδ, C, hC, he⟩ := advance_estimate M
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro K h o hh k φ hφ a q u
  have hi {f : E n → ℝ} (hf : ContinuousOn f (closure M.Ω)) : IntegrableOn f M.Ω :=
    (hf.integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure
  have ho := hi o.energy_continuous
  have hu := hi u.energy_continuous
  have hd := hi (u.dissipation_continuous (trial_smooth M hφ a))
  have hr : IntegrableOn (o.residual u h q q) M.Ω := hi
    ((residual_family o hh hφ (trial_smooth M hφ a)).comp (s := closure M.Ω)
      (f := fun x : E n => (a, x)) (by fun_prop) (fun _ hx => ⟨mem_univ _, hx⟩))
  have hineq := setIntegral_mono_on ((hu.sub ho).add (hd.const_mul (h * δ)))
    (hr.add ((hu.add ho).const_mul (h * C))) M.open_domain.measurableSet (he o hh q
      (trial_smooth M hφ a))
  have hadd : IntegrableOn (fun x => u.energy x + o.energy x) M.Ω := hu.add ho
  simp only [Pi.add_apply] at hineq
  rw [integral_add (hu.sub ho) (hd.const_mul _), integral_add hr (hadd.const_mul _),
    integral_const_mul, integral_const_mul] at hineq
  simp only [Pi.sub_apply] at hineq
  rw [integral_sub hu ho, integral_add hu ho] at hineq
  exact hineq

private lemma pairing (o : M.State K) (hh : M.Admissible h)
    (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)) (ε : ℝ) (a : E k) :
    let q := trial φ a
    let u := o.advance hh q (trial_smooth M hφ a)
    let F : E k := WithLp.toLp 2 (fun j : Fin k =>
      (∫ x in M.Ω, o.residual u h q (φ j) x) + h * ε * a j)
    ⟪F, a⟫ = (∫ x in M.Ω, o.residual u h q q x) + h * ε * ‖a‖ ^ 2 := by
  intro q u F
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
  have he : (∫ x in M.Ω, o.residual u h q q x) =
      ∑ j, a j * ∫ x in M.Ω, o.residual u h q (φ j) x := residual_trial o hh hφ a
  rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
  change ((∫ x in M.Ω, o.residual u h q (φ j) x) + h * ε * a j) * a j = _
  ring

/-- For every fixed model there are positive `δ,C` independent of the state, cutoff, time step,
penalty and finite test family. For each admissible step with `hC ≤ 1`, positive `ε` and `C¹`
test fields on the closure, there is a coefficient vector solving the Galerkin equations with
penalty `hε` on the coefficients. Its updated state satisfies the energy inequality including
both the weighted dissipation and the coefficient penalty. No linear independence is required. -/
theorem exists_step (M : EntropyModel n) :
    ∃ δ > 0, ∃ C > 0, ∀ {K h ε : ℝ} (o : M.State K) (hh : M.Admissible h),
      h * C ≤ 1 → 0 < ε → ∀ {k : ℕ} {φ : Fin k → E n → ℝ}
      (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)), ∃ a : E k,
      let q := trial φ a
      let u := o.advance hh q (trial_smooth M hφ a)
      (∀ j, (∫ x in M.Ω, o.residual u h q (φ j) x) + h * ε * a j = 0) ∧
      u.total - o.total + h * δ * u.loss q + h * ε * ‖a‖ ^ 2 ≤ h * C * (u.total + o.total) := by
  obtain ⟨δ, hδ, C, hC, hstep⟩ := integrated_estimate M
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro K h ε o hh hsmall hε k φ hφ
  let u := fun a => o.advance hh (trial φ a) (trial_smooth M hφ a)
  let F : E k → E k := fun a => WithLp.toLp 2 (fun j : Fin k =>
    (∫ x in M.Ω, o.residual (u a) h (trial φ a) (φ j) x) + h * ε * a j)
  have hf : Continuous F := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    apply continuous_pi
    intro j
    have hres := integral_family M (f := fun a => o.residual (u a) h (trial φ a) (φ j))
      (residual_family o hh hφ (hφ j))
    exact hres.add (continuous_const.mul (PiLp.continuous_apply 2 _ j))
  have hp (a : E k) : ⟪F a, a⟫ =
      (∫ x in M.Ω, o.residual (u a) h (trial φ a) (trial φ a) x) + h * ε * ‖a‖ ^ 2 :=
    pairing o hh hφ ε a
  have hcoercive (a : E k) : h * ε * ‖a‖ ^ 2 - (1 + h * C) * o.total ≤ ⟪F a, a⟫ := by
    have hE : 0 ≤ (u a).total := integral_nonneg_of_ae
      (ae_restrict_of_forall_mem M.open_domain.measurableSet fun x hx =>
        zero_le_one.trans ((u a).one_le_energy (subset_closure hx)))
    have hD : 0 ≤ (u a).loss (trial φ a) := integral_nonneg_of_ae
      (ae_restrict_of_forall_mem M.open_domain.measurableSet fun x hx =>
        (u a).dissipation_nonneg _ (subset_closure hx))
    have hscore := hstep o hh hφ a
    dsimp only at hscore
    rw [hp]
    unfold u at *
    linarith only [hscore, mul_nonneg (sub_nonneg.mpr hsmall) hE,
      mul_nonneg (mul_pos hh.pos hδ).le hD]
  obtain ⟨a, ha⟩ := exists_galerkin_zero hf (mul_pos hh.pos hε) hcoercive
  refine ⟨a, fun j => congrArg (fun v : E k => v j) ha, ?_⟩
  have he := hp a
  rw [ha, inner_zero_left] at he
  have hscore := hstep o hh hφ a
  dsimp only at hscore ⊢
  unfold u at he
  linarith only [he, hscore]

end Solve

end EntropyModel

end

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

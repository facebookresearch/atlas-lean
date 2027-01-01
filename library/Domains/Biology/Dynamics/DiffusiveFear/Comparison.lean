/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear.Regularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Comparison for the clipped diffusive model

At a positive maximum over both components and both signs, compare the excess
with a multiple of `exp(A t) (b + ρ(x))`. The spatial factor has strictly positive
outward derivative. The comparison uses joint continuity on the closed cylinder,
but needs derivatives on the lateral boundary only within each spatial slice.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.DiffusiveFear

open Set Filter Topology Metric Real MeasureTheory InnerProductSpace Laplacian
open scoped NNReal ContDiff
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "D" => fderiv ℝ
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
  {p : Model} {a b d t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {u v : ℝ → EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ}

/-- The spatial regularity, heat equation with source `q`, and zero normal derivative
of a scalar component at time `t`. No time regularity at the frontier is imposed. -/
structure Component (Ω : Set X) (ρ : X → ℝ) (d : ℝ) (f : ℝ → X → ℝ) (q : X → ℝ) (t : ℝ) : Prop where
  /-- Interior spatial regularity. -/
  space : ContDiffOn ℝ 2 (f t) Ω
  /-- Spatial regularity up to the frontier. -/
  closed : ContDiffOn ℝ 1 (f t) (closure Ω)
  /-- The pointwise heat equation. -/
  time : ∀ x ∈ Ω, HasDerivAt (fun s => f s x) (d * Δ (f t) x + q x) t
  /-- Homogeneous Neumann data within the closed domain. -/
  normal : ∀ x ∈ frontier Ω, fderivWithin ℝ (f t) (closure Ω) x (gradient ρ x) = 0

/-- The two clipped diffusion equations hold at time `t`, with `C¹` regularity at
all interior space-time points of this slice and the stated scalar regularity and
boundary conditions for each component. -/
structure SolvesAt (Ω : Set X) (ρ : X → ℝ) (p : Model) (u : ℝ → X → Fin 2 → ℝ) (t : ℝ) : Prop where
  /-- Joint interior regularity. -/
  joint : ∀ i, ∀ x ∈ Ω, ContDiffAt ℝ 1 (fun z : ℝ × X => u z.1 z.2 i) (t,x)
  /-- Spatial slices, evolution and boundary derivative. -/
  component : ∀ i, Component Ω ρ (p.d i) (fun s x => u s x i)
    (fun x => p.reaction (u t x) i) t

namespace Collar

variable (c : Collar Ω ρ)

/-- A correction with admissible data on a window of length at most one satisfies
the clipped equations on every strictly interior time slice. -/
theorem Corrects.solves {c : Collar Ω ρ} {F : X → Fin 2 → ℝ} {G : ℝ → X → Fin 2 → ℝ}
    {h B : ℝ} (hg : c.Corrects p h B F G) (hf : p.Box Ω F) (hh : h ≤ 1) (ht : t ∈ Ioo 0 h) :
    SolvesAt Ω ρ p (c.state p F G) t := by
  refine ⟨fun i x hx => (hg.joint hf hh i).contDiffAt
    ((isOpen_Ioo.prod c.isOpen).mem_nhds ⟨ht,hx⟩),fun i => ?_⟩
  have h₁ := hg.boundary_regular hf hh (Ioo_subset_Ioc_self ht) i
  exact ⟨hg.interior_slice hf hh (Ioo_subset_Ioc_self ht) i,h₁.1.contDiffOn,
    fun _ hx => hg.time_eq hf hh ht hx i,h₁.2⟩

private lemma component_const (z : ℝ) : Component Ω ρ d (fun _ _ => z) (fun _ => 0) t := by
  refine ⟨contDiffOn_const,contDiffOn_const,fun x _ => ?_,fun x _ => ?_⟩
  · simpa using hasDerivAt_const t z
  · simp

include c in
private lemma component_sub {f g : ℝ → X → ℝ} {r s : X → ℝ}
    (hf : Component Ω ρ d f r t) (hg : Component Ω ρ d g s t) :
    Component Ω ρ d (fun t x => f t x - g t x) (fun x => r x - s x) t := by
  refine ⟨hf.space.sub hg.space,hf.closed.sub hg.closed,fun x hx => ?_,fun x hx => ?_⟩
  · have h := c.isOpen.mem_nhds hx
    refine ((hf.time x hx).fun_sub (hg.time x hx)).congr_deriv ?_
    change _ = d * Δ (f t - g t) x + _
    rw [(hf.space.contDiffAt h).laplacian_sub (hg.space.contDiffAt h)]
    ring
  · have h := frontier_subset_closure hx
    have hd := (hf.closed.differentiableOn one_ne_zero x h).hasFDerivWithinAt.fun_sub
      (hg.closed.differentiableOn one_ne_zero x h).hasFDerivWithinAt
    rw [hd.fderivWithin (c.uniqueDiff _ h), sub_apply,hf.normal x hx,hg.normal x hx,sub_self]

include c in
private lemma boundary_exclusion {f : ℝ → X → ℝ} {q : X → ℝ}
    (hf : Component Ω ρ d f q t) (hx : x ∈ frontier Ω) {m : ℝ} (hm : 0 < m) (B : ℝ)
    (hmax : IsMaxOn (fun y => f t y - m * (B + ρ y)) (closure Ω) x) : False := by
  have hn := (c.formula x (subset_tsupport _ (show c.χ x ≠ 0 by
    rw [(c.near x hx).eq_of_nhds]; exact one_ne_zero))).1
  have hneg : D ρ x (-gradient ρ x) < 0 := by
    rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  have hc := c.inward hx hneg
  have ht : -gradient ρ x ∈ posTangentConeAt (closure Ω) x :=
    mem_posTangentConeAt_of_frequently_mem ((hc.mono fun _ h => subset_closure h).frequently)
  have h₁ := (hf.closed.differentiableOn one_ne_zero x
    (frontier_subset_closure hx)).hasFDerivWithinAt
  have h₂ := (((c.smooth.differentiable (by simp) x).hasFDerivAt.const_add B).const_mul m)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos (h₁.fun_sub h₂.hasFDerivWithinAt) ht
  rw [sub_apply, map_neg, hf.normal x hx, neg_zero, smul_apply, smul_eq_mul] at h
  linarith [mul_neg_of_pos_of_neg hm hneg]

include c in
private lemma inner_max {f : ℝ → X → ℝ} {q : X → ℝ}
    (hf : Component Ω ρ d f q t) (hx : x ∈ Ω) {m B : ℝ}
    (hmax : IsMaxOn (fun y => f t y - m * (B + ρ y)) (closure Ω) x) :
    Δ (f t) x ≤ m * Δ ρ x := by
  have h := c.isOpen.mem_nhds hx
  have h₁ := hf.space.contDiffAt h
  have h₂ : ContDiffAt ℝ 2 ρ x := (c.smooth.of_le (by simp)).contDiffAt
  have hc : ContDiffAt ℝ 2 (fun _ : X => B) x := contDiffAt_const
  have ha : ContDiffAt ℝ 2 ((fun _ : X => B) + ρ) x := hc.add h₂
  have hm : ContDiffAt ℝ 2 (m • ((fun _ : X => B) + ρ)) x := contDiffAt_const.smul ha
  have hneg := laplacian_nonpos_of_isLocalMax (h₁.sub hm)
    (hmax.isLocalMax (mem_of_superset h subset_closure))
  change Δ (f t - m • ((fun _ : X => B) + ρ)) x ≤ 0 at hneg
  rw [h₁.laplacian_sub hm, laplacian_smul m ha, hc.laplacian_add h₂,
    laplacian_const,Pi.zero_apply,zero_add,smul_eq_mul] at hneg
  exact sub_nonpos.mp hneg

private lemma time_max {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v t)
    (ha : a < t) (hb : t ≤ b) (hmax : IsMaxOn f (Icc a b) t) : 0 ≤ v := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hf.tendsto_slope_zero_left ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show a - t < 0 by linarith))] with u hu hu'
  change u < 0 at hu
  have h : f (t + u) ≤ f t := hmax (show t + u ∈ Icc a b by constructor <;> linarith)
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hu.le) (sub_nonpos.mpr h)

include c in
private lemma barriers : ∃ B R : ℝ, 0 ≤ R ∧ ∀ x ∈ closure Ω, 1 ≤ B + ρ x ∧ Δ ρ x ≤ R := by
  have hd : ContDiff ℝ ∞ (D ρ) := c.smooth.fderiv_right (by simp)
  have hl : Continuous (Δ ρ) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact continuous_finsetSum _ fun _ _ =>
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨B,hB⟩ := c.compact.exists_bound_of_continuousOn c.smooth.continuous.continuousOn
  obtain ⟨R,hR⟩ := c.compact.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨1+B,|R|,abs_nonneg _,fun x hx => ?_⟩
  constructor
  · have h := hB x hx
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  · exact (le_abs_self _).trans ((hR x hx).trans (le_abs_self _))

include c in
private lemma maximum {I : Type} [Finite I] {D₀ : I → ℝ} {f q : I → ℝ → X → ℝ} {K : ℝ}
    (hd : ∀ i, 0 < D₀ i) (hcont : ∀ i, ContinuousOn (Function.uncurry (f i)) (Icc a b ×ˢ closure Ω))
    (h₀ : ∀ i, ∀ x ∈ closure Ω, f i a x ≤ 0)
    (he : ∀ i, ∀ t ∈ Ioc a b, Component Ω ρ (D₀ i) (f i) (q i t) t)
    (hr : ∀ i, ∀ t ∈ Ioc a b, ∀ x ∈ Ω, 0 < f i t x → (∀ j, f j t x ≤ f i t x) →
      q i t x ≤ K * f i t x) : ∀ i, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, f i t x ≤ 0 := by
  intro j t ht x hx
  by_contra! hj
  have : Nonempty I := ⟨j⟩
  obtain ⟨B,R,hR,hbar⟩ := c.barriers
  obtain ⟨k,hk⟩ := Finite.exists_max D₀
  let A := K + D₀ k * R + 1
  let P := fun (s : ℝ) (y : X) => exp (A * s) * (B + ρ y)
  have hp : ∀ s, ∀ y ∈ closure Ω, 0 < P s y := fun s y hy =>
    mul_pos (exp_pos _) (lt_of_lt_of_le zero_lt_one (hbar _ hy).1)
  let F := fun i (z : ℝ × X) => f i z.1 z.2 / P z.1 z.2
  let S := Icc a b ×ˢ closure Ω
  have hF : ∀ i, ContinuousOn (F i) S := by
    intro i
    have hr := c.smooth.continuous
    exact (hcont i).div (show ContinuousOn (Function.uncurry P) S by
      unfold Function.uncurry P; fun_prop) (fun z hz => (hp _ _ hz.2).ne')
  have hn : S.Nonempty := ⟨(t,x),ht,hx⟩
  choose z hz hmax using fun i => (isCompact_Icc.prod c.compact).exists_isMaxOn hn (hF i)
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => F i (z i))
  let s := (z i).1
  let y := (z i).2
  let m := F i (z i)
  have hs : s ∈ Icc a b := (hz i).1
  have hy : y ∈ closure Ω := (hz i).2
  have hle : ∀ l, ∀ r ∈ Icc a b, ∀ w ∈ closure Ω, f l r w ≤ m * P r w := by
    intro l r hr w hw
    exact (div_le_iff₀ (hp _ _ hw)).mp ((hmax l (show (r,w) ∈ S from ⟨hr,hw⟩)).trans (hi l))
  have hm : 0 < m := pos_of_mul_pos_left (hj.trans_le (hle j t ht x hx)) (hp t x hx).le
  have heq : f i s y = m * P s y := (div_mul_cancel₀ _ (hp s y hy).ne').symm
  have hv : 0 < f i s y := heq.symm ▸ mul_pos hm (hp s y hy)
  have hsa : a < s := hs.1.lt_of_ne fun h => (not_lt.mpr (h₀ i y hy)) (h.symm ▸ hv)
  have hs' : s ∈ Ioc a b := ⟨hsa,hs.2⟩
  let N := m * exp (A * s)
  have hN : 0 < N := mul_pos hm (exp_pos _)
  have heq' : f i s y = N * (B + ρ y) := by rw [heq]; unfold N P; ring
  have hX : IsMaxOn (fun w => f i s w - N * (B + ρ w)) (closure Ω) y := by
    intro w hw
    change f i s w - N * (B + ρ w) ≤ f i s y - N * (B + ρ y)
    rw [heq',sub_self,sub_nonpos]
    exact (hle i s hs w hw).trans_eq (mul_assoc _ _ _).symm
  have hy' : y ∈ Ω := by
    by_contra h
    have hfr : y ∈ frontier Ω := by rw [c.isOpen.frontier_eq]; exact ⟨hy,h⟩
    exact c.boundary_exclusion (he i s hs') hfr hN B hX
  have hΔ := c.inner_max (he i s hs') hy' hX
  have hq := hr i s hs' y hy' hv (fun l => (hle l s hs y hy).trans_eq heq.symm)
  have hT : IsMaxOn (fun r => f i r y - m * P r y) (Icc a b) s := by
    intro r hr
    change f i r y - m * P r y ≤ f i s y - m * P s y
    rw [heq,sub_self]
    exact sub_nonpos.mpr (hle i r hr y hy)
  have hD := ((((hasDerivAt_id' s).const_mul A).exp.mul_const (B + ρ y)).const_mul m)
  have htime := time_max (((he i s hs').time y hy').fun_sub hD) hsa hs.2 hT
  have hlim : D₀ i * Δ (f i s) y ≤ D₀ k * R * f i s y := by
    calc
      _ ≤ D₀ i * (N * Δ ρ y) := mul_le_mul_of_nonneg_left hΔ (hd i).le
      _ ≤ D₀ i * (N * R) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbar _ hy).2 hN.le) (hd i).le
      _ = D₀ i * R * N := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hk i) hR) (by
        rw [heq']; exact le_mul_of_one_le_right hN.le (hbar _ hy).1) hN.le
          (mul_nonneg (hd k).le hR)
  have htime' : 0 ≤ D₀ i * Δ (f i s) y + q i s y - A * f i s y := by
    rw [heq']
    unfold N
    convert htime using 1
    ring
  unfold A at htime'
  linarith

private lemma reaction_sign (p : Model) (z : Fin 2 → ℝ) (i : Fin 2) :
    (p.L < z i → p.reaction z i ≤ 0) ∧ (z i < 0 → 0 ≤ p.reaction z i) := by
  have hL := zero_le_one.trans p.one
  obtain ⟨ha,hb,hc,hk,hm⟩ := p.pos
  have h₀ := (p.clip_mem z 0).1
  have h₁ := (p.clip_mem z 1).1
  have htop : p.L < z i → p.clip z i = p.L := fun hi => by
    rw [Model.clip, min_eq_left hi.le,max_eq_right hL]
  have hbot : z i < 0 → p.clip z i = 0 := fun hi => by
    rw [Model.clip,max_eq_left ((min_le_right _ _).trans hi.le)]
  fin_cases i
  · change (p.L < z 0 → p.b * p.clip z 0 * (1 - p.clip z 0 - p.c * p.clip z 1) ≤ 0) ∧
      (z 0 < 0 → 0 ≤ p.b * p.clip z 0 * (1 - p.clip z 0 - p.c * p.clip z 1))
    constructor
    · intro h
      have he : p.clip z 0 = p.L := htop h
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le hL)
        (by linarith [p.one,mul_nonneg hc.le h₁])
    · intro h
      rw [show p.clip z 0 = 0 from hbot h,mul_zero,zero_mul]
  · change (p.L < z 1 → p.clip z 1 * (1 / (1 + p.k * p.clip z 0) - p.clip z 1 -
        p.a * p.clip z 0 - p.m * p.clip z 0 * p.clip z 1) ≤ 0) ∧
      (z 1 < 0 → 0 ≤ p.clip z 1 * (1 / (1 + p.k * p.clip z 0) - p.clip z 1 -
        p.a * p.clip z 0 - p.m * p.clip z 0 * p.clip z 1))
    constructor
    · intro h
      have hdiv : 1 / (1 + p.k * p.clip z 0) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_right (by positivity)
      refine mul_nonpos_of_nonneg_of_nonpos h₁ ?_
      linarith [p.one,show p.clip z 1 = p.L from htop h,mul_nonneg ha.le h₀,
        mul_nonneg (mul_nonneg hm.le h₀) h₁]
    · intro h
      rw [show p.clip z 1 = 0 from hbot h,zero_mul]

include c in
/-- For a jointly continuous solution of the clipped model on a closed cylinder
satisfying the equations after its initial time, values initially in the box remain
in it throughout the cylinder, including the lateral boundary. -/
theorem invariant (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ closure Ω))
    (h₀ : ∀ x ∈ closure Ω, ∀ i, u a x i ∈ Icc 0 p.L)
    (he : ∀ t ∈ Ioc a b, SolvesAt Ω ρ p u t) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, ∀ i, u t x i ∈ Icc 0 p.L := by
  have hu' := continuousOn_pi.mp hu
  have h₁ := c.maximum (f := fun i t x => u t x i - p.L)
    (q := fun i t x => p.reaction (u t x) i - 0) (K := 0) p.hd
    (fun i => (hu' i).sub continuousOn_const)
    (fun i x hx => sub_nonpos.mpr (h₀ x hx i).2)
    (fun i t ht => c.component_sub ((he t ht).component i) (component_const p.L))
    (fun i t _ x _ h _ => by rw [sub_zero,zero_mul]; exact (reaction_sign p _ i).1 (sub_pos.mp h))
  have h₂ := c.maximum (f := fun i t x => 0 - u t x i)
    (q := fun i t x => 0 - p.reaction (u t x) i) (K := 0) p.hd
    (fun i => continuousOn_const.sub (hu' i))
    (fun i x hx => sub_nonpos.mpr (h₀ x hx i).1)
    (fun i t ht => c.component_sub (component_const 0) ((he t ht).component i))
    (fun i t _ x _ h _ => by
      rw [zero_mul]; exact sub_nonpos.mpr ((reaction_sign p _ i).2 (sub_pos.mp h)))
  exact fun t ht x hx i => ⟨sub_nonpos.mp (h₂ i t ht x hx),sub_nonpos.mp (h₁ i t ht x hx)⟩

include c in
/-- Two jointly continuous solutions of the clipped model on a closed cylinder
agree everywhere on that cylinder if they agree on the closed initial slice and
both satisfy the equations after the initial time. -/
theorem comparison (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ closure Ω))
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ closure Ω))
    (h₀ : ∀ x ∈ closure Ω, u a x = v a x)
    (he : ∀ t ∈ Ioc a b, SolvesAt Ω ρ p u t) (he' : ∀ t ∈ Ioc a b, SolvesAt Ω ρ p v t) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, u t x = v t x := by
  obtain ⟨K,hK,-⟩ := p.reaction_bounds
  let f := fun (j : Bool × Fin 2) (s : ℝ) (x : X) =>
    if j.1 then u s x j.2 - v s x j.2 else v s x j.2 - u s x j.2
  let q := fun (j : Bool × Fin 2) (s : ℝ) (x : X) =>
    if j.1 then p.reaction (u s x) j.2 - p.reaction (v s x) j.2
    else p.reaction (v s x) j.2 - p.reaction (u s x) j.2
  have hcont : ∀ j, ContinuousOn (Function.uncurry (f j)) (Icc a b ×ˢ closure Ω) := by
    rintro ⟨_ | _,i⟩
    · exact (continuousOn_pi.mp hv i).sub (continuousOn_pi.mp hu i)
    · exact (continuousOn_pi.mp hu i).sub (continuousOn_pi.mp hv i)
  have h₁ : ∀ j, ∀ t ∈ Ioc a b, Component Ω ρ (p.d j.2) (f j) (q j t) t := by
    rintro ⟨_ | _,i⟩ t ht
    · exact c.component_sub ((he' t ht).component i) ((he t ht).component i)
    · exact c.component_sub ((he t ht).component i) ((he' t ht).component i)
  have hh : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, f j t x ≤ 0 := by
    refine c.maximum (K := K) (fun j => p.hd j.2) hcont
      (fun j x hx => by simp [f,h₀ x hx]) h₁ ?_
    intro j t _ x _ hpos hmax
    have hn : ‖u t x - v t x‖ ≤ f j t x := by
      refine (pi_norm_le_iff_of_nonneg hpos.le).mpr fun i => ?_
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
      exact ⟨by linarith [show v t x i - u t x i ≤ f j t x from hmax (false,i)],hmax (true,i)⟩
    have hr := (norm_le_pi_norm (p.reaction (u t x) - p.reaction (v t x)) j.2).trans
      ((hK.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hn K.coe_nonneg))
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hr
    unfold q
    split
    · exact hr.2
    · linarith [hr.1]
  intro t ht x hx
  funext i
  exact le_antisymm (sub_nonpos.mp (hh (true,i) t ht x hx)) (sub_nonpos.mp (hh (false,i) t ht x hx))

end Collar

end Domains.Biology.Dynamics.DiffusiveFear

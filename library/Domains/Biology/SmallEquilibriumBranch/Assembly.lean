/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SmallEquilibriumBranch.Model
public import Domains.Biology.SmallEquilibriumBranch.Maximum
import MathlibExt.Analysis.Calculus.CoupledLoadBranch
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The stationary branch and its kill level

Solve for the two diffusion loads in the algebra of continuous functions on the closure.
Compare the fields at a given mass with any positive stationary pair. In the difference of
the interaction terms, keep the other pair's nonnegative protumour field on the left. The
remaining coefficient then involves only the constructed field, which is small uniformly.
-/

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
open MathlibExt.Analysis.Calculus.CoupledLoadBranch (loads increasing inverse)
open SmallEquilibriumBranch.Classical SmallEquilibriumBranch.Comparison
open WantedExt.Biology.SmallTumourEquilibriumWanted

noncomputable section
namespace SmallEquilibriumBranch.Assembly

variable {d : ℕ} {m : ImmuneModel d} {μ ℓ a : ℝ} {x : Space d} {C R : Space d → ℝ}

/-- An admissible model has a bounded open domain of positive dimension with local regular
`C³` defining functions. -/
public lemma domain (hm : Admissible m) : Domain m.Ω := by
  obtain ⟨hd, ⟨ho, _, hc, hb⟩, _⟩ := hm
  refine ⟨hd, ho, hc, ?_⟩
  intro x hx
  obtain ⟨U, hu, hxU, ρ, hr, h0, hg, he, _⟩ := hb x hx
  refine ⟨ρ, hr.contDiffAt (hu.mem_nhds hxU), h0, hg, ?_⟩
  filter_upwards [hu.mem_nhds hxU] with y hy
  have hh := Set.ext_iff.mp he y
  simpa [hy] using hh

private def cytokine (m : ImmuneModel d) (μ : ℝ) := m.ψ μ / m.τ
private def weight (m : ImmuneModel d) (x : Space d) := m.k_r * m.θ x
private def velocity (m : ImmuneModel d) (x : Space d) :=
  m.χ x • gradientWithin m.Φ (closure m.Ω) x
private def compression (m : ImmuneModel d) (x : Space d) :=
  ∑ i : Fin d, (fderivWithin ℝ (velocity m) (closure m.Ω) x (EuclideanSpace.single i 1)) i
private def drift (m : ImmuneModel d) (μ : ℝ) (x : Space d) :=
  gradient m.D x + m.f μ • velocity m x
private def reaction (m : ImmuneModel d) (μ : ℝ) (R : Space d → ℝ) (x : Space d) :=
  m.γ + cytokine m μ * weight m x + m.k_c * R x - m.f μ * compression m x
private def reactionR (m : ImmuneModel d) (μ : ℝ) (x : Space d) :=
  m.γ_r - m.f μ * compression m x
private def kill (m : ImmuneModel d) (C : Space d → ℝ) := ∫ x in m.Ω, m.δ x * C x

private structure Data (m : ImmuneModel d) : Prop where
  H : Domain m.Ω
  conn : IsConnected m.Ω
  diff : ContDiffOn ℝ 2 m.D (closure m.Ω)
  elliptic : ∃ a > 0, ∀ x ∈ closure m.Ω, a ≤ m.D x
  vel : ContDiffOn ℝ 2 (velocity m) (closure m.Ω)
  act : ContDiffOn ℝ 1 m.S (closure m.Ω)
  src : ContDiffOn ℝ 1 m.S_r (closure m.Ω)
  inter : ContDiffOn ℝ 1 (weight m) (closure m.Ω)
  delta : ContinuousOn m.δ (closure m.Ω)
  signs : ∀ x ∈ m.Ω, 0 ≤ m.S x ∧ 0 ≤ m.S_r x ∧ 0 ≤ weight m x ∧ 0 ≤ m.δ x
  source : ∃ x ∈ m.Ω, 0 < m.S x
  response : 0 < derivWithin m.g (Ici 0) 0
  target : ∃ x ∈ m.Ω, 0 < m.δ x
  gamma : 0 < m.γ
  gammaR : 0 < m.γ_r
  coupling : 0 ≤ m.k_c
  cyto : ∀ μ ≥ 0, 0 ≤ cytokine m μ
  smooth : ∃ r > 0, ContDiffOn ℝ 1 m.f (Icc 0 r) ∧ ContDiffOn ℝ 1 m.g (Icc 0 r) ∧
    ContDiffOn ℝ 1 (cytokine m) (Icc 0 r)
  zero : m.f 0 = 0 ∧ m.g 0 = 0 ∧ cytokine m 0 = 0

private lemma data (hm : Admissible m) (hΦ : IsPotential m) : Data m := by
  have H := domain hm
  obtain ⟨_, hΩ, ⟨⟨r, hr, hs⟩, hnon, hf, hg, hi, _⟩, h, ⟨a, ha, hD⟩, hn,
    ⟨x, hx, hpos⟩, htarget, hγ, hγr, hkr, hkc, hτ⟩ := hm
  have hsx := (hn x hx).2.2.2.1
  have hgp := pos_of_mul_pos_left hpos hsx
  have hsp := pos_of_mul_pos_right hpos hgp.le
  refine ⟨H, hΩ.2.1, h _ (by simp), ⟨a, ha, fun x hx => (hD x hx).1⟩, ?_,
    (h m.S (by simp)).of_le (by norm_num), (h m.S_r (by simp)).of_le (by norm_num),
    contDiffOn_const.mul ((h m.θ (by simp)).of_le (by norm_num)),
    (h m.δ (by simp)).continuousOn, ?_, ⟨x, hx, hsp⟩, hgp, htarget, hγ, hγr, hkc,
    fun y hy => div_nonneg ((hnon m.ψ (by simp)).2 y hy) hτ.le, ⟨r, hr, ?_, ?_, ?_⟩,
    hf, hg, by simp [cytokine, hi]⟩
  · have hd := hΦ.1.fderivWithin H.unique (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    let L := (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv
    exact (h m.χ (by simp)).smul (L.contDiff.comp_contDiffOn hd)
  · intro y hy
    obtain ⟨_, hθ, hδ, hS, hSr⟩ := hn _ hy
    exact ⟨hS, hSr, mul_nonneg hkr hθ, hδ⟩
  · exact (hs _ (by simp)).of_le (by norm_num)
  · exact (hs _ (by simp)).of_le (by norm_num)
  · exact ((hs m.ψ (by simp)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).div_const _

private lemma Data.compress (h : Data m) : ContDiffOn ℝ 1 (compression m) (closure m.Ω) := by
  apply ContDiffOn.sum
  intro i _
  have hd := h.vel.fderivWithin h.H.unique (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn (hd.clm_apply contDiffOn_const)

private lemma Data.diff_pos (h : Data m) (x) (hx : x ∈ m.Ω) : 0 < m.D x := by
  obtain ⟨a, ha, he⟩ := h.elliptic
  exact ha.trans_le (he _ (subset_closure hx))

private def transport (m : ImmuneModel d) (C : Space d → ℝ) (x : Space d) :=
  fluxDivergence (fun y => (C y * m.χ y) • gradient m.Φ y) x
private def diffusion (m : ImmuneModel d) (C : Space d → ℝ) (x : Space d) :=
  fluxDivergence (fun y => m.D y • gradient C y) x

private lemma transport_eq (h : Data m) (hC : ContDiffOn ℝ 2 C (closure m.Ω)) (hx : x ∈ m.Ω) :
    transport m C x = C x * compression m x + ⟪gradient C x, velocity m x⟫ := by
  have hx' := mem_of_superset (h.H.op.mem_nhds hx) subset_closure
  have he : (fun y => (C y * m.χ y) • gradient m.Φ y) =ᶠ[𝓝 x]
      (fun y => C y • velocity m y) := by
    filter_upwards [h.H.op.mem_nhds hx] with y hy
    rw [velocity, gradientWithin, fderivWithin_of_mem_nhds
      (mem_of_superset (h.H.op.mem_nhds hy) subset_closure), mul_smul]
    rfl
  have hc : compression m x = fluxDivergence (velocity m) x := by
    unfold compression fluxDivergence
    rw [fderivWithin_of_mem_nhds hx']
  rw [transport, fluxDivergence, he.fderiv_eq, hc, inner_gradient_left]
  exact divergence_smul ((hC.contDiffAt hx').differentiableAt (by norm_num))
    ((h.vel.contDiffAt hx').differentiableAt (by norm_num))

private lemma op_eq (h : Data m) (hC : ContDiffOn ℝ 2 C (closure m.Ω)) (hx : x ∈ m.Ω)
    (q : Space d → ℝ) (μ : ℝ) :
    op m.D (drift m μ) q C x = (q x + m.f μ * compression m x) * C x -
      m.f μ * transport m C x - diffusion m C x := by
  have hx' := mem_of_superset (h.H.op.mem_nhds hx) subset_closure
  have hc := hC.contDiffAt hx'
  have hd := (h.diff.contDiffAt hx').differentiableAt (by norm_num)
  have hg := ((gradient_c1 h.H.op (hC.mono subset_closure)).contDiffAt
    (h.H.op.mem_nhds hx)).differentiableAt one_ne_zero
  have he : diffusion m C x = m.D x * Laplacian.laplacian C x +
      fderiv ℝ C x (gradient m.D x) := by
    change fluxDivergence (fun y => m.D y • gradient C y) x = _
    rw [divergence_smul hd hg, divergence_gradient hc, ← inner_gradient_left,
      ← inner_gradient_left, real_inner_comm]
  rw [he, transport_eq h hC hx, inner_gradient_left, op, drift, map_add, map_smul, smul_eq_mul]
  ring

private structure System (m : ImmuneModel d) (μ : ℝ) (C R : Space d → ℝ) : Prop where
  c2 : ContDiffOn ℝ 2 C (closure m.Ω)
  r2 : ContDiffOn ℝ 2 R (closure m.Ω)
  zero : ∀ x ∈ frontier m.Ω, C x = 0 ∧ R x = 0
  first : ∀ x ∈ m.Ω, op m.D (drift m μ) (reaction m μ R) C x = m.g μ * m.S x
  second : ∀ x ∈ m.Ω, op m.D (drift m μ) (reactionR m μ) R x =
    cytokine m μ * (m.S_r x + weight m x * C x)

private def Small (m : ImmuneModel d) (μ : ℝ) (C R : Space d → ℝ) (a : ℝ) :=
  0 < a ∧ 4 * a ≤ m.γ ∧ 4 * a ≤ m.γ_r ∧ 0 < μ ∧ 0 < m.g μ ∧
    ∀ x ∈ m.Ω, |m.f μ * compression m x| ≤ a ∧ |cytokine m μ * weight m x| ≤ a ∧
      |m.k_c * C x| ≤ a ∧ |m.k_c * R x| ≤ a

private lemma System.first_eq (h : Data m) (hs : System m μ C R) (hx : x ∈ m.Ω) :
    m.γ * C x + m.k_r * cytokine m μ * m.θ x * C x + m.k_c * C x * R x -
      m.f μ * transport m C x - diffusion m C x = m.g μ * m.S x := by
  rw [← hs.first x hx, op_eq h hs.c2 hx, reaction, weight]; ring

private lemma System.second_eq (h : Data m) (hs : System m μ C R) (hx : x ∈ m.Ω) :
    m.γ_r * R x - m.f μ * transport m R x - diffusion m R x =
      cytokine m μ * (m.S_r x + m.k_r * m.θ x * C x) := by
  have e := hs.second x hx
  rw [op_eq h hs.r2 hx, reactionR, sub_add_cancel] at e
  exact e

private lemma unpack (h : Data m) {I : ℝ} (ht : Stationary m μ ℓ C R I) :
    System m μ C R ∧ (∀ x ∈ m.Ω, 0 ≤ R x) ∧ kill m C = ℓ := by
  obtain ⟨hC, hR, hs, _, hz, he, he', rfl, _, hk⟩ := ht
  refine ⟨⟨hC, hR, hz, fun x hx => ?_, fun x hx => ?_⟩, fun x hx => (hs x hx).2, hk⟩
  · rw [op_eq h hC hx, ← he x hx]
    unfold reaction cytokine weight transport diffusion
    ring
  · rw [op_eq h hR hx, reactionR, sub_add_cancel]
    exact he' x hx

private lemma Small.first_bound (h : Data m) (hb : Small m μ C R a) {R' : Space d → ℝ}
    (hr : ∀ x ∈ m.Ω, -a ≤ m.k_c * R' x) : ∀ x ∈ m.Ω, 2 * a ≤ reaction m μ R' x := by
  obtain ⟨_, hγ, _, hμ, _, hsmall⟩ := hb
  intro x hx
  have hθ := mul_nonneg (h.cyto _ hμ.le) (h.signs x hx).2.2.1
  rw [reaction]
  linarith [(abs_le.mp (hsmall x hx).1).2, hr x hx]

private lemma Small.second_bound (hb : Small m μ C R a) :
    ∀ x ∈ m.Ω, 2 * a ≤ reactionR m μ x := by
  obtain ⟨ha, _, hγ, _, _, hsmall⟩ := hb
  intro x hx
  rw [reactionR]; linarith [(abs_le.mp (hsmall x hx).1).2]

private lemma Data.drift_cont (h : Data m) (μ : ℝ) : ContinuousOn (drift m μ) m.Ω :=
  (gradient_c1 h.H.op (h.diff.mono subset_closure)).continuousOn.add
    ((h.vel.continuousOn.mono subset_closure).const_smul (m.f μ))

private lemma Data.pos (h : Data m) {q u : Space d → ℝ} {B : Space d → Space d}
    (ha : 0 < a) (hq : ∀ x ∈ m.Ω, a ≤ q x) (hc : ContinuousOn q m.Ω) (hB : ContinuousOn B m.Ω)
    (hu : ContDiffOn ℝ 2 u (closure m.Ω)) (hz : ∀ x ∈ frontier m.Ω, u x = 0)
    (he : ∀ x ∈ m.Ω, 0 ≤ op m.D B q u x) (hp : ∃ x ∈ m.Ω, 0 < op m.D B q u x) :
    ∀ x ∈ m.Ω, 0 < u x := by
  have hn := nonnegative h.H.op h.H.compact ha (fun x hx => (h.diff_pos x hx).le) hq hu hz he
  exact positive h.H.op h.H.compact h.conn (h.diff.continuousOn.mono subset_closure) h.diff_pos
    hB hc (fun x hx => ha.trans_le (hq x hx)) hu hn he hp

private lemma signs (h : Data m) (hs : System m μ C R) (hb : Small m μ C R a) :
    ∀ x ∈ m.Ω, 0 < C x ∧ 0 ≤ R x := by
  have ha := mul_pos (by norm_num : (0 : ℝ) < 2) hb.1
  have hq := hb.first_bound h (R' := R)
    (fun x hx => (abs_le.mp (hb.2.2.2.2.2 x hx).2.2.2).1)
  have hc : ContinuousOn (reaction m μ R) m.Ω :=
    (((continuousOn_const.add (continuousOn_const.mul h.inter.continuousOn)).add
      (continuousOn_const.mul hs.r2.continuousOn)).sub
      (continuousOn_const.mul h.compress.continuousOn)).mono subset_closure
  have hgp := hb.2.2.2.2.1
  have hp : ∀ x ∈ m.Ω, 0 < C x := by
    apply h.pos ha hq hc (h.drift_cont μ) hs.c2 (fun x hx => (hs.zero x hx).1)
    · intro x hx
      rw [hs.first x hx]
      exact mul_nonneg hgp.le (h.signs x hx).1
    obtain ⟨x, hx, hS⟩ := h.source
    exact ⟨x, hx, by rw [hs.first _ hx]; exact mul_pos hgp hS⟩
  have hr := nonnegative h.H.op h.H.compact ha (fun x hx => (h.diff_pos x hx).le)
    hb.second_bound hs.r2 (fun x hx => (hs.zero x hx).2) (B := drift m μ) (by
      intro x hx
      rw [hs.second x hx]
      exact mul_nonneg (h.cyto _ hb.2.2.2.1.le) (add_nonneg (h.signs x hx).2.1
        (mul_nonneg (h.signs x hx).2.2.1 (hp x hx).le)))
  exact fun x hx => ⟨hp x hx, hr x (subset_closure hx)⟩

private lemma same (h : Data m) (hs : System m μ C R) (hb : Small m μ C R a)
    {C' R' : Space d → ℝ} {I : ℝ} (ht : Stationary m μ ℓ C' R' I) : kill m C = ℓ := by
  obtain ⟨hs', hr, hk⟩ := unpack h ht
  let P := C' - C
  let Q := R' - R
  have ha := hb.1
  have h2a := mul_pos (by norm_num : (0 : ℝ) < 2) ha
  have hD (x) (hx : x ∈ m.Ω) := (h.diff_pos _ hx).le
  have hP : ContDiffOn ℝ 2 P (closure m.Ω) := hs'.c2.sub hs.c2
  have hQ : ContDiffOn ℝ 2 Q (closure m.Ω) := hs'.r2.sub hs.r2
  obtain ⟨z, hz, hm⟩ := h.H.compact.exists_isMaxOn (h.conn.nonempty.mono subset_closure)
    (f := fun x => max |P x| |Q x|) (hP.continuousOn.abs.sup hQ.continuousOn.abs)
  let M := max |P z| |Q z|
  have hp (x) (hx : x ∈ closure m.Ω) : |P x| ≤ M := (le_max_left _ _).trans (hm hx)
  have hq (x) (hx : x ∈ closure m.Ω) : |Q x| ≤ M := (le_max_right _ _).trans (hm hx)
  have hM := (abs_nonneg _).trans (hp z hz)
  have hh := mul_nonneg ha.le hM
  have b' := hb.first_bound h (R' := R') fun x hx =>
    (neg_nonpos.mpr ha.le).trans (mul_nonneg h.coupling (hr _ hx))
  have heP (x) (hx : x ∈ m.Ω) : |op m.D (drift m μ) (reaction m μ R') P x| ≤ a * M := by
    have hn := mem_of_superset (h.H.op.mem_nhds hx) subset_closure
    have he : op m.D (drift m μ) (reaction m μ R') P x = -(m.k_c * C x * Q x) := by
      rw [show P = C' - C from rfl, op_sub _ _ _ (hs'.c2.contDiffAt hn) (hs.c2.contDiffAt hn),
        hs'.first _ hx, ← hs.first _ hx]
      simp only [op, reaction, Q, Pi.sub_apply]
      ring
    rw [he, abs_neg, abs_mul]
    exact mul_le_mul (hb.2.2.2.2.2 x hx).2.2.1 (hq x (subset_closure hx)) (abs_nonneg _) ha.le
  have heQ (x) (hx : x ∈ m.Ω) : |op m.D (drift m μ) (reactionR m μ) Q x| ≤ a * M := by
    have hn := mem_of_superset (h.H.op.mem_nhds hx) subset_closure
    have he : op m.D (drift m μ) (reactionR m μ) Q x = cytokine m μ * weight m x * P x := by
      rw [show Q = R' - R from rfl, op_sub _ _ _ (hs'.r2.contDiffAt hn) (hs.r2.contDiffAt hn),
        hs'.second _ hx, hs.second _ hx, show P x = C' x - C x from rfl]
      ring
    rw [he, abs_mul]
    exact mul_le_mul (hb.2.2.2.2.2 x hx).2.1 (hp x (subset_closure hx)) (abs_nonneg _) ha.le
  have h1 := bound h.H.op h.H.compact h2a hh hD b' hP
    (fun x hx => by simp [P, (hs'.zero _ hx).1, (hs.zero _ hx).1]) heP z hz
  have h2 := bound h.H.op h.H.compact h2a hh hD hb.second_bound hQ
    (fun x hx => by simp [Q, (hs'.zero _ hx).2, (hs.zero _ hx).2]) heQ z hz
  have hm' : 2 * a * M ≤ a * M := by
    change 2 * a * max |P z| |Q z| ≤ _
    rw [mul_max_of_nonneg _ _ h2a.le]
    exact max_le h1 h2
  have hz' : M ≤ 0 := by nlinarith
  refine Eq.trans (setIntegral_congr_fun h.H.op.measurableSet ?_) hk
  intro x hx
  have hx' : C' x - C x = 0 := abs_nonpos_iff.mp ((hp x (subset_closure hx)).trans hz')
  exact congrArg (m.δ x * ·) (sub_eq_zero.mp hx').symm

private lemma kill_integrable (h : Data m) (hc : ContinuousOn C (closure m.Ω)) :
    IntegrableOn (fun x => m.δ x * C x) m.Ω :=
  (h.delta.mul hc).integrableOn_of_subset_isCompact h.H.compact h.H.op.measurableSet
    subset_closure ((measure_mono subset_closure).trans_lt h.H.compact.measure_lt_top).ne

private lemma stationary (h : Data m) (hs : System m μ C R) (hb : Small m μ C R a) :
    Stationary m μ (kill m C) C R (cytokine m μ) :=
  ⟨hs.c2, hs.r2, signs h hs hb, h.cyto _ hb.2.2.2.1.le, hs.zero,
    fun _ hx => hs.first_eq h hx, fun _ hx => hs.second_eq h hx, rfl,
    kill_integrable h hs.c2.continuousOn, rfl⟩

private abbrev Scalar (m : ImmuneModel d) := C(↥(closure m.Ω), ℝ)
private abbrev Vector (m : ImmuneModel d) := C(↥(closure m.Ω), Space d)

private def bundle {f : Space d → ℝ} (hf : ContinuousOn f (closure m.Ω)) : Scalar m :=
  ⟨_, hf.domRestrict⟩

private lemma nconst (m : ImmuneModel d) (r : ℝ) : Nice m.Ω (fun _ => r) :=
  nice_of_c1 contDiffOn_const

private lemma nadd {u v : Space d → ℝ} (hu : Nice m.Ω u) (hv : Nice m.Ω v) :
    Nice m.Ω (fun x => u x + v x) := by
  have h0 := (nconst m 0).sub hv
  exact (hu.sub h0).congr (by intro x _; simp)

private lemma nmul {u v : Space d → ℝ} (hu : Nice m.Ω u) (hv : Nice m.Ω v) :
    Nice m.Ω (fun x => u x * v x) := hu.bilin hv (ContinuousLinearMap.mul ℝ ℝ)

private lemma kill_pos (h : Data m) (hc : ContinuousOn C (closure m.Ω))
    (hp : ∀ x ∈ m.Ω, 0 < C x) : 0 < kill m C := by
  have hi := kill_integrable h hc
  have hn : 0 ≤ᵐ[volume.restrict m.Ω] (fun x => m.δ x * C x) := by
    filter_upwards [ae_restrict_mem h.H.op.measurableSet] with x hx
    exact mul_nonneg (h.signs x hx).2.2.2 (hp _ hx).le
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro he
  have heq : EqOn (fun x => m.δ x * C x) 0 m.Ω := Measure.eqOn_open_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm) h.H.op
    ((h.delta.mul hc).mono subset_closure) continuousOn_const
  obtain ⟨x, hx, hd⟩ := h.target
  exact (mul_pos hd (hp _ hx)).ne' (heq hx)

section Linear

variable [CompactSpace (closure m.Ω)]

private lemma observation (h : Data m) : ∃ L : Scalar m →L[ℝ] ℝ,
    ∀ u, L u = kill m (field u) := by
  let L : Scalar m →ₗ[ℝ] ℝ :=
    { toFun := fun u => kill m (field u)
      map_add' := by
        intro u v
        unfold kill
        rw [← integral_add (kill_integrable h (field_cont u)) (kill_integrable h (field_cont v))]
        apply setIntegral_congr_fun h.H.op.measurableSet
        intro x hx
        simp [field_of_mem _ (subset_closure hx), mul_add]
      map_smul' := by
        intro a u
        unfold kill
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        apply setIntegral_congr_fun h.H.op.measurableSet
        intro x hx
        simp [field_of_mem _ (subset_closure hx), mul_left_comm] }
  obtain ⟨K, hK⟩ := h.H.compact.exists_bound_of_continuousOn h.delta
  have hb : volume m.Ω < ⊤ := (measure_mono subset_closure).trans_lt h.H.compact.measure_lt_top
  have hbound (u : Scalar m) : ‖L u‖ ≤ K * volume.real m.Ω * ‖u‖ := by
    rw [mul_right_comm]
    apply norm_setIntegral_le_of_norm_le_const hb
    intro x hx
    rw [norm_mul, field_of_mem _ (subset_closure hx)]
    exact mul_le_mul (hK x (subset_closure hx)) (u.norm_coe_le_norm _) (norm_nonneg _)
      ((norm_nonneg _).trans (hK x (subset_closure hx)))
  exact ⟨L.mkContinuous _ hbound, fun _ => rfl⟩

private lemma advection (h : Data m) (T : Scalar m →L[ℝ] Scalar m) (G : Scalar m →L[ℝ] Vector m) :
    ∃ J : Scalar m →L[ℝ] Scalar m, ∀ f, ∀ x ∈ closure m.Ω,
      field (J f) x = field (T f) x * compression m x + ⟪field (G f) x, velocity m x⟫ := by
  let H := bundle h.compress.continuousOn
  let W : Vector m := ⟨_, h.vel.continuousOn.domRestrict⟩
  let L : Vector m →ₗ[ℝ] Scalar m :=
    { toFun := fun u => ⟨fun x => ⟪u x, W x⟫, u.continuous.inner W.continuous⟩
      map_add' := by intro u v; ext x; simp [inner_add_left]
      map_smul' := by intro a u; ext x; simp [real_inner_smul_left] }
  have hb (u : Vector m) : ‖L u‖ ≤ ‖W‖ * ‖u‖ := by
    apply ((L u).norm_le (by positivity)).mpr
    intro x
    rw [mul_comm]
    exact (norm_inner_le_norm (u x) (W x)).trans
      (mul_le_mul (u.norm_coe_le_norm x) (W.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
  refine ⟨((ContinuousLinearMap.mul ℝ (Scalar m)).flip H).comp T + (L.mkContinuous _ hb).comp G,
    fun f x hx => ?_⟩
  rw [field_of_mem _ hx, field_of_mem _ hx, field_of_mem _ hx]
  rfl

private structure Solver (m : ImmuneModel d) [CompactSpace (closure m.Ω)] (γ : ℝ) where
  T : Scalar m →L[ℝ] Scalar m
  J : Scalar m →L[ℝ] Scalar m
  nice : ∀ f, Nice m.Ω (field (T f)) ∧ Nice m.Ω (field (J f))
  zero : ∀ f, ∀ x ∈ frontier m.Ω, field (T f) x = 0
  eqn : ∀ f, Nice m.Ω (field f) → ContDiffOn ℝ 2 (field (T f)) (closure m.Ω) ∧
    ∀ x ∈ m.Ω, γ * field (T f) x - diffusion m (field (T f)) x = field f x ∧
      transport m (field (T f)) x = field (J f) x

private lemma solver (h : Data m) {γ : ℝ} (hγ : 0 < γ) : Nonempty (Solver m γ) := by
  obtain ⟨a, ha, hell⟩ := h.elliptic
  obtain ⟨T, G, hu⟩ := resolver h.H h.diff ha hell hγ
  obtain ⟨J, hJ⟩ := advection h T G
  refine ⟨⟨T, J, fun f => ?_, fun f => (hu f).2.2.1, fun f hf => ?_⟩⟩
  · obtain ⟨ht, hg, _⟩ := hu f
    have h1 := nmul (m := m) ht (nice_of_c1 h.compress)
    have h2 := hg.bilin (nice_of_c1 (h.vel.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
      (innerSL ℝ)
    exact ⟨ht, (nadd (m := m) h1 h2).congr (hJ f)⟩
  · obtain ⟨hc, he⟩ := (hu f).2.2.2.2 hf
    refine ⟨hc, fun x hx => ⟨he _ hx, ?_⟩⟩
    rw [transport_eq h hc hx, ((hu f).2.2.2.1 x hx).gradient, hJ f x (subset_closure hx)]

private lemma system_of_loads (h : Data m) (U : Solver m m.γ) (V : Solver m m.γ_r)
    {P Q : Scalar m}
    (e1 : P = m.g μ • bundle h.act.continuousOn + m.f μ • U.J P -
      cytokine m μ • (bundle h.inter.continuousOn * U.T P) - m.k_c • (U.T P * V.T Q))
    (e2 : Q = cytokine m μ • (bundle h.src.continuousOn + bundle h.inter.continuousOn * U.T P) +
      m.f μ • V.J Q) : System m μ (field (U.T P)) (field (V.T Q)) := by
  let C := field (U.T P)
  let R := field (V.T Q)
  have ep (x) (hx : x ∈ closure m.Ω) : field P x =
      m.g μ * m.S x + m.f μ * field (U.J P) x - cytokine m μ * (weight m x * C x) -
        m.k_c * (C x * R x) := by
    simp only [C, R, field_of_mem _ hx]
    exact congrArg (fun u : Scalar m => u ⟨x, hx⟩) e1
  have eq (x) (hx : x ∈ closure m.Ω) : field Q x =
      cytokine m μ * (m.S_r x + weight m x * C x) + m.f μ * field (V.J Q) x := by
    simp only [C, field_of_mem _ hx]
    exact congrArg (fun u : Scalar m => u ⟨x, hx⟩) e2
  obtain ⟨hC, hJ⟩ := U.nice P
  obtain ⟨hR, hK⟩ := V.nice Q
  have hw := nmul (m := m) (nice_of_c1 h.inter) hC
  have hnP : Nice m.Ω (field P) :=
    (((nadd (nmul (nconst m _) (nice_of_c1 h.act)) (nmul (nconst m _) hJ)).sub
      (nmul (nconst m _) hw)).sub (nmul (nconst m _) (nmul hC hR))).congr ep
  have hnQ : Nice m.Ω (field Q) :=
    (nadd (nmul (nconst m _) (nadd (nice_of_c1 h.src) hw)) (nmul (nconst m _) hK)).congr eq
  obtain ⟨hc, he⟩ := U.eqn P hnP
  obtain ⟨hr, hf⟩ := V.eqn Q hnQ
  refine ⟨hc, hr, fun x hx => ⟨U.zero P x hx, V.zero Q x hx⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := (he x hx).1
    rw [ep x (subset_closure hx)] at h1
    rw [op_eq h hc hx, (he x hx).2, reaction]
    unfold C R at h1
    linarith only [h1]
  · have h1 := (hf x hx).1
    rw [eq x (subset_closure hx)] at h1
    rw [op_eq h hr hx, (hf x hx).2, reactionR]
    unfold C at h1
    linarith only [h1]

private lemma start (h : Data m) (U : Solver m m.γ) :
    0 < kill m (field (U.T (bundle h.act.continuousOn))) := by
  let P := bundle h.act.continuousOn
  have e (x) (hx : x ∈ closure m.Ω) : field P x = m.S x := field_of_mem P hx
  have hp : Nice m.Ω (field P) := (nice_of_c1 h.act).congr e
  obtain ⟨hc, he⟩ := U.eqn P hp
  let C := field (U.T P)
  have h0 (x) (hx : x ∈ m.Ω) : op m.D (drift m 0) (fun _ => m.γ) C x = m.S x := by
    rw [op_eq h hc hx, h.zero.1, zero_mul, zero_mul, add_zero, sub_zero]
    exact (he x hx).1.trans (e x (subset_closure hx))
  apply kill_pos h hc.continuousOn
  refine h.pos h.gamma (q := fun _ => m.γ) (fun _ _ => le_rfl) continuousOn_const
    (h.drift_cont 0) hc (U.zero P) ?_ ?_
  · intro x hx; rw [h0 x hx]; exact (h.signs x hx).1
  · obtain ⟨x, hx, hpos⟩ := h.source
    exact ⟨x, hx, by rw [h0 x hx]; exact hpos⟩

private lemma increasing_kill (h : Data m) (U : Solver m m.γ) {P : ℝ → Scalar m} {r : ℝ}
    (hr : 0 < r) (hP : ContDiffOn ℝ 1 P (Icc 0 r))
    (hd : HasDerivWithinAt P (derivWithin m.g (Ici 0) 0 • bundle h.act.continuousOn) (Ici 0) 0) :
    let L := fun μ => kill m (field (U.T (P μ)))
    ContinuousOn L (Icc 0 r) ∧ ∃ t ∈ Ioc 0 r, StrictMonoOn L (Icc 0 t) := by
  obtain ⟨J, hJ⟩ := observation h
  let K := J.comp U.T
  have he : (fun μ => kill m (field (U.T (P μ)))) = K ∘ P :=
    funext fun μ => (hJ (U.T (P μ))).symm
  dsimp only
  rw [he]
  have hK : ContDiffOn ℝ 1 (K ∘ P) (Icc 0 r) := K.contDiff.comp_contDiffOn hP
  refine ⟨hK.continuousOn, increasing hr hK ?_⟩
  have hd' := (K.hasFDerivAt.comp_hasDerivWithinAt 0 hd).derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [hd', map_smul, smul_eq_mul, show K = J.comp U.T from rfl,
    ContinuousLinearMap.comp_apply, hJ]
  exact mul_pos h.response (start h U)

private lemma small_on_interval (h : Data m) {C R : ℝ → Scalar m} {r : ℝ}
    (hr : 0 < r) (hf : ContinuousOn m.f (Icc 0 r)) (hi : ContinuousOn (cytokine m) (Icc 0 r))
    (hg : StrictMonoOn m.g (Icc 0 r)) (hc : ContinuousOn C (Icc 0 r))
    (hR : ContinuousOn R (Icc 0 r)) (hc0 : C 0 = 0) (hr0 : R 0 = 0) :
    ∃ t ∈ Ioc 0 r, ∀ μ ∈ Ioo 0 t, ∃ a, Small m μ (field (C μ)) (field (R μ)) a := by
  let a := min m.γ m.γ_r / 4
  have ha := div_pos (lt_min h.gamma h.gammaR) (by norm_num : (0 : ℝ) < 4)
  have h0 := left_mem_Icc.mpr hr.le
  have near {Y : ℝ → Scalar m} (hy : ContinuousOn Y (Icc 0 r)) (he : Y 0 = 0) :
      ∀ᶠ μ in 𝓝[≥] (0 : ℝ), ‖Y μ‖ < a := by
    have ht := ((hy 0 h0).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr)).norm
    exact ht (gt_mem_nhds (show ‖Y 0‖ < a by rw [he, norm_zero]; exact ha))
  let H := bundle h.compress.continuousOn
  let A := bundle h.inter.continuousOn
  have h1 := near (Y := fun μ => m.f μ • H) (hf.smul continuousOn_const) (by simp [h.zero.1])
  have h2 := near (Y := fun μ => cytokine m μ • A) (hi.smul continuousOn_const)
    (by simp [h.zero.2.2])
  have h3 := near (Y := fun μ => m.k_c • C μ) (hc.const_smul m.k_c) (by simp [hc0])
  have h4 := near (Y := fun μ => m.k_c • R μ) (hR.const_smul m.k_c) (by simp [hr0])
  have he := (eventually_mem_set.mpr (Icc_mem_nhdsGE hr)).and (h1.and (h2.and (h3.and h4)))
  obtain ⟨t, ht, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp he
  refine ⟨t, ⟨ht, (hsub (right_mem_Icc.mpr ht.le)).1.2⟩, fun μ hμ => ?_⟩
  obtain ⟨hm, h1, h2, h3, h4⟩ := hsub (Ioo_subset_Icc_self hμ)
  have hpos := hg h0 hm hμ.1
  rw [h.zero.2.1] at hpos
  refine ⟨a, ha, ?_, ?_, hμ.1, hpos, fun x hx => ?_⟩
  · unfold a; linarith [min_le_left m.γ m.γ_r]
  · unfold a; linarith [min_le_right m.γ m.γ_r]
  · let y : closure m.Ω := ⟨x, subset_closure hx⟩
    have hh {F : Scalar m} (hF : ‖F‖ < a) : |F y| ≤ a := (F.norm_coe_le_norm y).trans hF.le
    rw [field_of_mem _ (subset_closure hx), field_of_mem _ (subset_closure hx)]
    exact ⟨hh h1, hh h2, hh h3, hh h4⟩

end Linear

private lemma family (h : Data m) :
    ∃ (s : ℝ) (C R : ℝ → Space d → ℝ), 0 < s ∧ kill m (C 0) = 0 ∧
      ContinuousOn (fun μ => kill m (C μ)) (Icc 0 s) ∧
      StrictMonoOn (fun μ => kill m (C μ)) (Icc 0 s) ∧
      ∀ μ ∈ Ioo 0 s, System m μ (C μ) (R μ) ∧ ∃ a, Small m μ (C μ) (R μ) a := by
  let : CompactSpace (closure m.Ω) := isCompact_iff_compactSpace.mp h.H.compact
  obtain ⟨U⟩ := solver h h.gamma
  obtain ⟨V⟩ := solver h h.gammaR
  obtain ⟨r, hr, hf, hg, hi⟩ := h.smooth
  obtain ⟨hf0, hg0, hi0⟩ := h.zero
  obtain ⟨s, hs, P, Q, hP, hQ, hP0, hQ0, hd, he⟩ := loads U.T V.T U.J V.J
    (bundle h.inter.continuousOn) (bundle h.act.continuousOn) (bundle h.src.continuousOn)
    m.k_c hr hf hg hi hf0 hg0 hi0
  obtain ⟨hc, t, ht, hm⟩ := increasing_kill h U hs.1 hP hd
  obtain ⟨q, hq, hg'⟩ := increasing hr hg h.response
  let b := min t q
  have hb : 0 < b := lt_min ht.1 hq.1
  have hbs := (min_le_left t q).trans ht.2
  have hbr := hbs.trans hs.2
  let C := U.T ∘ P
  let R := V.T ∘ Q
  have hC : ContinuousOn C (Icc 0 b) := U.T.continuous.comp_continuousOn
    (hP.continuousOn.mono (Icc_subset_Icc_right hbs))
  have hR : ContinuousOn R (Icc 0 b) := V.T.continuous.comp_continuousOn
    (hQ.continuousOn.mono (Icc_subset_Icc_right hbs))
  have hC0 : C 0 = 0 := by simp [C, hP0]
  have hR0 : R 0 = 0 := by simp [R, hQ0]
  obtain ⟨l, hl, hsmall⟩ := small_on_interval h hb (hf.continuousOn.mono (Icc_subset_Icc_right hbr))
    (hi.continuousOn.mono (Icc_subset_Icc_right hbr))
    (hg'.mono (Icc_subset_Icc_right (min_le_right _ _))) hC hR hC0 hR0
  have hls := hl.2.trans hbs
  refine ⟨l, fun μ => field (C μ), fun μ => field (R μ), hl.1, ?_,
    hc.mono (Icc_subset_Icc_right hls), hm.mono (Icc_subset_Icc_right
      (hl.2.trans (min_le_left _ _))), fun μ hμ => ?_⟩
  · simp [kill, hC0, field]
  · have hz := he μ (Icc_subset_Icc_right hls (Ioo_subset_Icc_self hμ))
    exact ⟨system_of_loads h U V hz.1 hz.2, hsmall μ hμ⟩

/-- Under admissibility and the potential hypothesis there is a positive interval of kill
levels with a strictly increasing stationary mass selection, unique among positive stationary
masses in a fixed small interval. -/
public theorem selection (hm : Admissible m) (hΦ : IsPotential m) :
    ∃ ℓStar μStar : ℝ, 0 < ℓStar ∧ 0 < μStar ∧ ∃ μBar : ℝ → ℝ,
      StrictMonoOn μBar (Ioo 0 ℓStar) ∧ ∀ ℓ ∈ Ioo 0 ℓStar, μBar ℓ ∈ Ioo 0 μStar ∧
        ∃ C C_r : Space d → ℝ, ∃ I : ℝ, Stationary m (μBar ℓ) ℓ C C_r I ∧
          ∀ μ ∈ Ioo 0 μStar,
            (∃ C' C_r' : Space d → ℝ, ∃ I' : ℝ, Stationary m μ ℓ C' C_r' I') →
            μ = μBar ℓ := by
  have h := data hm hΦ
  obtain ⟨s, C, R, hs, h0, hc, hm', hsys⟩ := family h
  obtain ⟨hk, b, hmono, hb⟩ := inverse hs h0 hc hm'
  refine ⟨kill m (C s), s, hk, hs, b, hmono, fun ℓ hℓ => ?_⟩
  obtain ⟨hμ, he⟩ := hb ℓ hℓ
  obtain ⟨S, a, ha⟩ := hsys _ hμ
  refine ⟨hμ, C (b ℓ), R (b ℓ), cytokine m (b ℓ), ?_, ?_⟩
  · have hstat := stationary h S ha
    change kill m (C (b ℓ)) = ℓ at he
    rwa [he] at hstat
  rintro μ hμ' ⟨C', R', I', ht⟩
  obtain ⟨S', a', ha'⟩ := hsys μ hμ'
  exact hm'.injOn (Ioo_subset_Icc_self hμ') (Ioo_subset_Icc_self hμ)
    ((same h S' ha' ht).trans he.symm)

end SmallEquilibriumBranch.Assembly

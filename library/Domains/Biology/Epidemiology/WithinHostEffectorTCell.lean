/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Analysis.ODE.PlanarLinearization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibria of the within-host effector T-cell model

The virus-free and positive equilibria, their planar linearizations and local exponential
stability for forward solutions in the stable regimes.
-/

namespace Domains.Biology.Epidemiology.WithinHostEffectorTCell

open Set MathlibExt.Analysis.ODE MathlibExt.Biology.Dynamics.PlanarStability

variable {p K c cT s δ r : ℝ} {G : ℝ → ℝ}

private theorem effector_root {M a : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hr : 0 < r)
    (hG : G 0 = 0) (hcont : ContinuousOn G (Ici 0)) (hmono : StrictMonoOn G (Ici 0))
    (hB : 0 < M - a) :
    ∃! v, v ∈ Ioo 0 (M - a) ∧ G v = δ / r * (1 - a / (M - v)) := by
  let G₀ := fun v => δ / r * (1 - a / (M - v))
  let D := Icc 0 (M - a)
  have hden (v : ℝ) (hv : v ∈ D) : 0 < M - v := by linarith [hv.2]
  have hsub : D ⊆ Ici 0 := fun _ h => h.1
  have hanti : StrictAntiOn G₀ D := by
    intro x _ y hy hxy
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left
      (div_lt_div_of_pos_left ha (hden y hy) (sub_lt_sub_left hxy M)) 1) (div_pos hδ hr)
  have hinc : StrictMonoOn (fun v => G v - G₀ v) D := by
    intro x hx y hy hxy
    exact sub_lt_sub (hmono (hsub hx) (hsub hy) hxy) (hanti hx hy hxy)
  have hc : ContinuousOn G₀ D := by
    exact continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.sub continuousOn_id) fun v hv => (hden v hv).ne'))
  have hl : G 0 - G₀ 0 < 0 := by
    rw [hG, zero_sub, neg_lt_zero]
    dsimp [G₀]
    rw [sub_zero]
    exact mul_pos (div_pos hδ hr) (sub_pos.mpr ((div_lt_one (by linarith : 0 < M)).mpr
      (by linarith)))
  have hu : 0 < G (M - a) - G₀ (M - a) := by
    have h := hmono self_mem_Ici hB.le hB
    simpa [G₀, sub_sub_cancel, ha.ne', hG] using h
  obtain ⟨v, hv, he⟩ := intermediate_value_Ioo hB.le ((hcont.mono hsub).sub hc)
    (show (0 : ℝ) ∈ Ioo (G 0 - G₀ 0) (G (M - a) - G₀ (M - a)) from ⟨hl, hu⟩)
  refine ⟨v, ⟨hv, sub_eq_zero.mp he⟩, ?_⟩
  rintro w ⟨hw, hwG⟩
  exact hinc.injOn (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self hv)
    ((sub_eq_zero.mpr hwG).trans he.symm)

private theorem effector_nullclines {v T : ℝ} (hp : 0 < p) (hK : 0 < K) (hcT : 0 < cT)
    (hs : 0 < s) (hδ : 0 < δ) (hr : 0 < r) (hv : 0 < v) (hG : 0 < G v) :
    let M := (p - c) * K / p
    let a := cT * (s / δ) * K / p
    (0 < T ∧ v * (p * (1 - v / K) - cT * T - c) = 0 ∧ s + T * (r * G v - δ) = 0) ↔
      v < M - a ∧ G v = δ / r * (1 - a / (M - v)) ∧ T = p * (M - v) / (cT * K) := by
  intro M a
  have ha : 0 < a := by unfold a; positivity
  have line : v * (p * (1 - v / K) - cT * T - c) = 0 ↔ T = p * (M - v) / (cT * K) := by
    rw [mul_eq_zero, or_iff_right hv.ne']
    unfold M
    field_simp
    constructor <;> intro h <;> linarith
  have curve (hm : 0 < M - v) :
      s + p * (M - v) / (cT * K) * (r * G v - δ) = 0 ↔
        G v = δ / r * (1 - a / (M - v)) := by
    unfold a
    field_simp
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨ht, h₁, h₂⟩
    have hT := line.mp h₁
    rw [hT] at ht h₂
    have hm : 0 < M - v := by
      rw [lt_div_iff₀ (by positivity), zero_mul, mul_pos_iff_of_pos_left hp] at ht
      exact ht
    have he := (curve hm).mp h₂
    rw [he, mul_pos_iff_of_pos_left (div_pos hδ hr), sub_pos, div_lt_one hm] at hG
    exact ⟨by linarith, he, hT⟩
  · rintro ⟨hb, he, hT⟩
    have hm : 0 < M - v := by linarith
    refine ⟨hT.symm ▸ div_pos (mul_pos hp hm) (mul_pos hcT hK), line.mpr hT, ?_⟩
    rw [hT]
    exact (curve hm).mpr he

private theorem effector_linearization (p K c cT s δ r v T : ℝ) (hG : DifferentiableAt ℝ G v) :
    let F := fun z : ℝ × ℝ => (z.1 * (p * (1 - z.1 / K) - cT * z.2 - c),
      s + z.2 * (r * G z.1 - δ))
    DifferentiableAt ℝ F (v, T) ∧ ∀ u w : ℝ, fderiv ℝ F (v, T) (u, w) =
      ((p * (1 - v / K) - cT * T - c - p * v / K) * u + -(cT * v) * w,
        r * T * deriv G v * u + (r * G v - δ) * w) := by
  intro F
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := (v, T))
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := (v, T))
  have hg := hG.hasDerivAt.comp_hasFDerivAt (v, T) hx
  have h₁ := hx.mul (((((hx.mul_const K⁻¹).const_sub 1).const_mul p).sub
    (hy.const_mul cT)).sub_const c)
  have h₂ := (hy.mul ((hg.const_mul r).sub_const δ)).const_add s
  have h := h₁.prodMk h₂
  refine ⟨h.differentiableAt, fun u w => ?_⟩
  rw [show fderiv ℝ F (v, T) = _ from h.fderiv]
  apply Prod.ext <;> simp [div_eq_mul_inv] <;> ring

/-- **Threshold and stability in the within-host effector T-cell model.**
Viral load `V ≥ 0` and T-cell level `T > 0` follow the field `F` below. All seven parameters
are positive. The activation `G` vanishes at zero and has positive derivative on the positive
half-line. The Jacobian at zero is understood for an extension of `G` differentiable at zero.
The model's boundedness and positive non-immune clearance assumptions are retained; neither
is needed for the conclusions.

At `(0, s / δ)` the eigenvalues are `ℓ = p - c - cT * (s / δ)` and `-δ`. For `ℓ < 0` this
is a stable node, degenerate in the sense of a repeated eigenvalue exactly at `ℓ = -δ`.
At `ℓ = 0` it is nonhyperbolic (a zero eigenvalue); for `ℓ > 0` it is a saddle.
A positive equilibrium exists exactly for `c < p` and `0 < ℓ`. It is unique, with viral load
the unique intersection of `G` and `G₀` in `(0, M - a)` and T-cell level `p * (M - V) / (cT * K)`.
Its Jacobian has the negative trace and positive determinant below. It is a stable node for
nonnegative discriminant and a stable focus (spiral) otherwise. Types refer to the linearization.
Local stability in each stable case is exponential for all nearby forward solutions of `F`;
existence of such solutions is not asserted.

Source: [A. E. S. Almocera, G. Quiroz and E. A. Hernandez-Vargas, *Stability analysis in
COVID-19 within-host model with immune response* (Section 2, Eqs. (1)–(18), Theorems 1–3,
Lemmas 1–3) (not read; unverified)][almocera2021stability]. Exponential estimates derived here. -/
public theorem threshold_and_stability_of_infected (p K c cT s δ r : ℝ) (G : ℝ → ℝ)
    (hp : 0 < p) (hK : 0 < K) (_hc : 0 < c) (hcT : 0 < cT) (hs : 0 < s)
    (hδ : 0 < δ) (hr : 0 < r) (_hb : ∃ B : ℝ, ∀ v ≥ 0, |G v| ≤ B)
    (hG : G 0 = 0) (hd : DifferentiableAt ℝ G 0) (hG' : ∀ v > 0, 0 < deriv G v) :
    let F := fun z : ℝ × ℝ => (z.1 * (p * (1 - z.1 / K) - cT * z.2 - c),
      s + z.2 * (r * G z.1 - δ))
    let jac := fun (e : ℝ × ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) =>
      DifferentiableAt ℝ F e ∧ ∀ u w : ℝ, fderiv ℝ F e (u, w) =
        (J 0 0 * u + J 0 1 * w, J 1 0 * u + J 1 1 * w)
    let T₀ := s / δ
    let ℓ := p - c - cT * T₀
    let E₀ : ℝ × ℝ := (0, T₀)
    let J₀ := !![ℓ, 0; r * T₀ * deriv G 0, -δ]
    let M := (p - c) * K / p
    let a := cT * T₀ * K / p
    let G₀ := fun v => δ / r * (1 - a / (M - v))
    let root := fun v => v ∈ Ioo 0 (M - a) ∧ G v = G₀ v
    let infected := fun e : ℝ × ℝ => 0 < e.1 ∧ 0 < e.2 ∧ F e = 0
    F E₀ = 0 ∧ jac E₀ J₀ ∧
    (∀ z : ℂ, z ∈ spectrum ℂ (J₀.map (algebraMap ℝ ℂ)) ↔ z = ↑ℓ ∨ z = ↑(-δ)) ∧
    (J₀.trace ^ 2 - 4 * J₀.det = 0 ↔ ℓ = -δ) ∧
    (ℓ < 0 → linearType J₀.trace J₀.det = .stableNode ∧ IsLocallyExponentiallyStable F E₀) ∧
    (ℓ = 0 → linearType J₀.trace J₀.det = .degenerate) ∧
    (0 < ℓ → linearType J₀.trace J₀.det = .saddle) ∧
    ((∃ e, infected e) ↔ c < p ∧ 0 < ℓ) ∧
    ∀ e, infected e →
      let V := e.1
      let T := e.2
      let J := !![-(p * V / K), -(cT * V); r * T * deriv G V, -(s / T)]
      (∀ e', infected e' → e' = e) ∧ T = p * (M - V) / (cT * K) ∧
      root V ∧ (∀ v, root v → v = V) ∧ jac e J ∧
      J.trace = -(p * V / K + s / T) ∧ J.trace < 0 ∧
      J.det = p * s * V / (K * T) + cT * r * V * T * deriv G V ∧ 0 < J.det ∧
      J.IsHurwitz ∧ IsLocallyExponentiallyStable F e ∧
      linearType J.trace J.det = (if 0 ≤ J.trace ^ 2 - 4 * J.det then .stableNode
        else .stableFocus) := by
  intro F jac T₀ ℓ E₀ J₀ M a G₀ root infected
  have hE₀ : F E₀ = 0 := by
    ext <;> simp [F, E₀, T₀, hG, hδ.ne']
  have hj₀ : jac E₀ J₀ := by
    obtain ⟨h, he⟩ := effector_linearization p K c cT s δ r 0 T₀ hd
    refine ⟨h, fun u w => ?_⟩
    rw [he u w]
    simp [J₀, ℓ, hG, sub_right_comm p (cT * T₀) c]
  have htri : J₀ 0 1 = 0 ∨ J₀ 1 0 = 0 := Or.inl rfl
  obtain ⟨hnode, -, hsaddle, hzero⟩ := linearType_of_triangular htri
  refine ⟨hE₀, hj₀, mem_spectrum_iff_of_triangular htri, ?_, ?_, ?_, ?_, ?_⟩
  · have hdisc : J₀.trace ^ 2 - 4 * J₀.det = (ℓ + δ) ^ 2 := by
      simp [J₀, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
    rw [hdisc, sq_eq_zero_iff, eq_neg_iff_add_eq_zero]
  · intro hℓ
    have hn := hnode hℓ (neg_lt_zero.mpr hδ)
    have hH := (isHurwitz_iff_isLinearlyStable J₀).mpr
      (isLinearlyStable_iff_linearType.mpr (Or.inl hn))
    exact ⟨hn, PlanarLinearization.isLocallyExponentiallyStable_of_hasFDerivAt hE₀
      hj₀.1.hasFDerivAt hj₀.2 hH⟩
  · intro hℓ
    exact hzero (mul_eq_zero_of_left hℓ _)
  · exact fun hℓ => hsaddle (mul_neg_of_pos_of_neg hℓ (neg_lt_zero.mpr hδ))
  have hc : ContinuousOn G (Ici 0) := by
    intro v hv
    rcases eq_or_lt_of_le (mem_Ici.mp hv) with h | h
    · subst v
      exact hd.continuousAt.continuousWithinAt
    exact (differentiableAt_of_deriv_ne_zero (hG' v h).ne').continuousAt.continuousWithinAt
  have hm : StrictMonoOn G (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _) hc (by
    rw [interior_Ici]; exact hG')
  have ha : 0 < a := by unfold a T₀; positivity
  have hB : 0 < M - a ↔ c < p ∧ 0 < ℓ := by
    rw [show M - a = ℓ * K / p by unfold M a ℓ; ring, div_pos_iff_of_pos_right hp,
      mul_pos_iff_of_pos_right hK]
    exact ⟨fun h => ⟨by unfold ℓ at h; linarith [mul_pos hcT (div_pos hs hδ)], h⟩, And.right⟩
  have heq (e : ℝ × ℝ) : infected e ↔ root e.1 ∧ e.2 = p * (M - e.1) / (cT * K) := by
    have h (hv : 0 < e.1) := effector_nullclines (c := c) (T := e.2) hp hK hcT hs hδ hr hv
      (hG ▸ hm self_mem_Ici hv.le hv : 0 < G e.1)
    simp only [infected, F, Prod.mk_eq_zero, root, mem_Ioo]
    constructor
    · rintro ⟨hv, hrest⟩
      obtain ⟨hb, he, ht⟩ := (h hv).mp hrest
      exact ⟨⟨⟨hv, hb⟩, he⟩, ht⟩
    · rintro ⟨⟨⟨hv, hb⟩, he⟩, ht⟩
      exact ⟨hv, (h hv).mpr ⟨hb, he, ht⟩⟩
  have hroot (hb : 0 < M - a) : ∃! v, root v := effector_root ha hδ hr hG hc hm hb
  constructor
  · rw [← hB]
    constructor
    · rintro ⟨e, he⟩
      exact lt_trans ((heq e).mp he).1.1.1 ((heq e).mp he).1.1.2
    · intro hb
      obtain ⟨v, hv, -⟩ := hroot hb
      exact ⟨(v, p * (M - v) / (cT * K)), (heq _).mpr ⟨hv, rfl⟩⟩
  rintro ⟨v, t⟩ he V T J
  obtain ⟨hv, ht, hF⟩ := he
  obtain ⟨hV, hT⟩ := (heq (v, t)).mp ⟨hv, ht, hF⟩
  have huniq := hroot (lt_trans hv hV.1.2)
  have hu (w : ℝ) (hw : root w) : w = V := huniq.unique hw hV
  have hGv := hG' V hv
  have hj : jac (v, t) J := by
    have h₁ : p * (1 - V / K) - cT * T - c = 0 :=
      (mul_eq_zero.mp (congrArg Prod.fst hF)).resolve_left hv.ne'
    have h₂ : r * G V - δ = -(s / T) := by
      have h : s + T * (r * G V - δ) = 0 := congrArg Prod.snd hF
      rw [← neg_div, eq_div_iff ht.ne']
      linarith
    obtain ⟨h, happ⟩ := effector_linearization p K c cT s δ r V T
      (differentiableAt_of_deriv_ne_zero hGv.ne')
    refine ⟨h, fun u w => ?_⟩
    rw [happ u w, h₁, zero_sub, h₂]
    rfl
  have htr : J.trace = -(p * V / K + s / T) := by
    simp [J, Matrix.trace_fin_two]; ring
  have hdet : J.det = p * s * V / (K * T) + cT * r * V * T * deriv G V := by
    simp [J, Matrix.det_fin_two]; ring
  have hv' : 0 < V := hv
  have ht' : 0 < T := ht
  have hneg : J.trace < 0 := by rw [htr]; exact neg_lt_zero.mpr (by positivity)
  have hpos : 0 < J.det := by rw [hdet]; positivity
  have hH := (isHurwitz_iff_trace_neg_and_det_pos J).mpr ⟨hneg, hpos⟩
  refine ⟨?_, hT, hV, hu, hj, htr, hneg, hdet, hpos, hH,
    PlanarLinearization.isLocallyExponentiallyStable_of_hasFDerivAt hF hj.1.hasFDerivAt hj.2 hH,
    ?_⟩
  · intro e' he'
    obtain ⟨hw, ht'⟩ := (heq _).mp he'
    exact Prod.ext (hu _ hw) (ht'.trans (by rw [hu _ hw]; exact hT.symm))
  · split
    · exact linearType_eq_stableNode_iff.mpr ⟨hpos, hneg, by linarith⟩
    · exact linearType_eq_stableFocus_iff.mpr ⟨hpos, hneg, by linarith⟩

end Domains.Biology.Epidemiology.WithinHostEffectorTCell

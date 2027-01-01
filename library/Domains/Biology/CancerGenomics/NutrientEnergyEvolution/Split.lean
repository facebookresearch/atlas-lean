/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A stabilized implicit step for a pair of fields

A continuous local energy depends on a real spatial coefficient. A uniform quadratic
support estimate makes its shifted gradient invertible pointwise. Bounded variations
at the two-dimensional minima identify this inverse before passing to function spaces.
A second, auxiliary shift makes the iteration a contraction on `L²`; it cancels at
the fixed point. The resulting potential belongs to the form domain, with no initial
integrability hypothesis on the gradient of the density.

The implicit equation gives the minimum of the discrete functional. Testing with
the potential itself, rather than merely comparing that minimum with the old state,
retains the full dissipation term even for an indefinite nonlocal operator.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Split

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace NNReal ENNReal

/-- The values of the two real fields at one spatial point. -/
abbrev Pair := EuclideanSpace ℝ (Fin 2)

/-- A family of energies with a continuous supporting field and a uniform positive
quadratic margin. The energy and field at the origin do not depend on the coefficient. -/
structure Density where
  /-- The local energy at a coefficient and a pair of values. -/
  F : ℝ → Pair → ℝ
  /-- Its supporting vector. -/
  g : ℝ → Pair → Pair
  /-- Uniform modulus. -/
  δ : ℝ
  /-- Strict positivity of the modulus. -/
  pos : 0 < δ
  /-- Joint continuity of the density. -/
  value : Continuous (Function.uncurry F)
  /-- Joint continuity of the supporting field. -/
  field : Continuous (Function.uncurry g)
  /-- Energy of the zero pair. -/
  zero : ∀ a, F a 0 = F 0 0
  /-- Supporting vector at the zero pair. -/
  origin : ∀ a, g a 0 = g 0 0
  /-- A uniform quadratic support at every point. -/
  support : ∀ a u v, F a u + ⟪g a u, v - u⟫ + δ / 2 * ‖v - u‖ ^ 2 ≤ F a v

variable (p : Density)

private theorem tilt (a c : ℝ) (b u v : Pair) :
    (p.F a u + c / 2 * ‖u‖ ^ 2 - ⟪b,u⟫) + ⟪p.g a u + c • u - b,v - u⟫ +
      (p.δ + c) / 2 * ‖v - u‖ ^ 2 ≤ p.F a v + c / 2 * ‖v‖ ^ 2 - ⟪b,v⟫ := by
  have h := p.support a u v
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, inner_sub_right u,
    real_inner_self_eq_norm_sq, inner_sub_right b, real_inner_comm v u]
  rw [norm_sub_sq_real] at h ⊢
  linarith only [h]

private theorem local_zero {f : Pair → ℝ} {g : Pair → Pair} {d : ℝ} (hd : 0 < d)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u v, f u + ⟪g u, v - u⟫ + d / 2 * ‖v - u‖ ^ 2 ≤ f v) :
    ∃ u, g u = 0 := by
  have hb : Bornology.IsBounded {v | f v ≤ f 0} := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨2 * ‖g 0‖ / d, ?_⟩
    intro v hv
    change f v ≤ f 0 at hv
    have e := h 0 v
    rw [sub_zero] at e
    have b := (abs_le.mp (abs_real_inner_le_norm (g 0) v)).1
    by_cases hz : v = 0
    · rw [hz, norm_zero]; positivity
    apply (le_div_iff₀ hd).mpr
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp
    linarith only [e, b, hv]
  obtain ⟨u, hu⟩ := hf.exists_forall_le_of_isBounded 0 hb
  refine ⟨u, ?_⟩
  let v (t : ℝ) := u - t • g u
  have hv : Continuous v := continuous_const.sub (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t => ⟪g (v t), g u⟫) (𝓝[>] (0 : ℝ)) (𝓝 ⟪g u, g u⟫) := by
    have hh := ((hg.comp hv).inner (continuous_const (y := g u)) (𝕜 := ℝ)).tendsto 0
    simpa only [Function.comp_apply, v, zero_smul, sub_zero] using hh.mono_left nhdsWithin_le_nhds
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine le_antisymm (le_of_tendsto ht ?_) real_inner_self_nonneg
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : 0 < t := ht'
  have e := h (v t) u
  have he : u - v t = t • g u := sub_sub_cancel _ _
  rw [he, real_inner_smul_right] at e
  have hq := mul_nonneg (half_pos hd).le (sq_nonneg ‖t • g u‖)
  exact nonpos_of_mul_nonpos_right (by linarith only [e, hq, hu (v t)] :
    t * ⟪g (v t), g u⟫ ≤ 0) ht0

/-- At every coefficient the supporting field plus any nonnegative multiple of the
identity attains each pair of values. -/
theorem local_exists (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (b : Pair) :
    ∃ u, p.g a u + c • u = b := by
  have cf : Continuous (p.F a) := p.value.comp (continuous_const.prodMk continuous_id)
  have cg : Continuous (p.g a) := p.field.comp (continuous_const.prodMk continuous_id)
  have f : Continuous (fun u => p.F a u + c / 2 * ‖u‖ ^ 2 - ⟪b, u⟫) := by fun_prop
  have g : Continuous (fun u => p.g a u + c • u - b) := by fun_prop
  obtain ⟨u, hu⟩ := local_zero (add_pos_of_pos_of_nonneg p.pos hc) f g (tilt p a c b)
  exact ⟨u, sub_eq_zero.mp hu⟩

/-- The inverse of a nonnegatively shifted local field, for each coefficient. -/
def prox (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (b : Pair) : Pair :=
  (local_exists p c hc a b).choose

/-- The shifted field at its pointwise inverse is the supplied right hand side. -/
theorem prox_eq (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (b : Pair) :
    p.g a (prox p c hc a b) + c • prox p c hc a b = b :=
  (local_exists p c hc a b).choose_spec

/-- For any real shift `c`, the distance of the shifted field values is at least `δ + c` times
the distance of the arguments. -/
theorem expands (a c : ℝ) (u v : Pair) :
    (p.δ + c) * ‖u - v‖ ≤ ‖p.g a u + c • u - (p.g a v + c • v)‖ := by
  by_cases he : u = v
  · simp [he]
  have h := tilt p a c 0 u v
  have k := tilt p a c 0 v u
  rw [sub_zero, norm_sub_rev v u, ← neg_sub u v, inner_neg_right] at h
  rw [sub_zero] at k
  have e := (le_abs_self _).trans
    (abs_real_inner_le_norm (p.g a u + c • u - (p.g a v + c • v)) (u - v))
  rw [inner_sub_left] at e
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).mp
  linarith only [h, k, e]

private theorem error (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (b v : Pair) :
    ‖prox p c hc a b - v‖ ≤ (p.δ + c)⁻¹ * ‖b - (p.g a v + c • v)‖ := by
  apply (le_inv_mul_iff₀ (add_pos_of_pos_of_nonneg p.pos hc)).mpr
  simpa only [prox_eq] using expands p a c (prox p c hc a b) v

/-- Joint continuity of the inverse in the spatial coefficient and right hand side
for each fixed nonnegative shift. -/
theorem continuous_prox (c : ℝ) (hc : 0 ≤ c) : Continuous (Function.uncurry (prox p c hc)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, b⟩
  let v := prox p c hc a b
  have g : Continuous (fun x : ℝ × Pair => p.g x.1 v) :=
    p.field.comp (continuous_fst.prodMk continuous_const)
  have h : Continuous (fun x : ℝ × Pair => (p.δ + c)⁻¹ * ‖x.2 - (p.g x.1 v + c • v)‖) :=
    continuous_const.mul (continuous_snd.sub (g.add continuous_const)).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => error p c hc x.1 x.2 v) ?_
  simpa only [v, prox_eq, sub_self, norm_zero, mul_zero] using h.tendsto (a, b)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The real Hilbert space of square-integrable pairs. -/
abbrev State {X : Type} [MeasurableSpace X] (μ : Measure X) := Lp Pair 2 μ

variable {a : X → ℝ}

private theorem inverse (ha : AEStronglyMeasurable a μ) (c : ℝ) (hc : 0 ≤ c) :
    ∃ P : State μ → State μ,
      (∀ b, ∀ᵐ x ∂μ, p.g (a x) (P b x) + c • P b x = b x) ∧
      ∀ b d, ‖P b - P d‖ ≤ (p.δ + c)⁻¹ * ‖b - d‖ := by
  let f (b : State μ) (x : X) := prox p c hc (a x) (b x)
  have hd := add_pos_of_pos_of_nonneg p.pos hc
  have hm (b : State μ) : MemLp (f b) 2 μ := by
    have h := (Lp.memLp b).sub (memLp_const (p.g 0 0))
    apply (h.norm.const_mul (p.δ + c)⁻¹).mono
    · exact (continuous_prox p c hc).comp_aestronglyMeasurable
        (ha.prodMk (Lp.aestronglyMeasurable b))
    · filter_upwards with x
      simp only [Pi.sub_apply, Real.norm_eq_abs, abs_mul, abs_norm, abs_of_pos (inv_pos.mpr hd)]
      simpa only [f, sub_zero, smul_zero, add_zero, p.origin] using error p c hc (a x) (b x) 0
  let P (b : State μ) := (hm b).toLp (f b)
  have eq (b : State μ) : ∀ᵐ x ∂μ, P b x = f b x := (hm b).coeFn_toLp
  refine ⟨P, ?_, ?_⟩
  · intro b
    filter_upwards [eq b] with x hx
    rw [hx]
    exact prox_eq _ _ _ _ _
  · intro b d
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (P b) (P d), Lp.coeFn_sub b d, eq b, eq d] with x h k u v
    rw [h, k, Pi.sub_apply, Pi.sub_apply, u, v]
    simpa only [f, prox_eq] using error p c hc (a x) (b x) (f d x)

private theorem damping {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H →L[ℝ] H) (hr : ∀ u, 0 ≤ ⟪u, R u⟫) {d : ℝ} (hd : 0 < d) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ u, ‖r • u - R u‖ ≤ (r + d / 2) * ‖u‖ := by
  let r := ‖R‖ ^ 2 / d
  have h : 0 ≤ r := by unfold r; positivity
  have e : r * d = ‖R‖ ^ 2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨r, h, fun u => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg h, real_inner_smul_left]
  have b := pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm u) 2
  have k := mul_nonneg h (hr u)
  nlinarith only [b, k, congrArg (fun t : ℝ => t * ‖u‖ ^ 2) e, sq_nonneg (d * ‖u‖)]

private theorem solve (ha : AEStronglyMeasurable a μ) (R : State μ →L[ℝ] State μ)
    (hr : ∀ u, 0 ≤ ⟪u, R u⟫) (b : State μ) {S : ℝ} (hs : 0 ≤ S) :
    ∃ z : State μ, ∀ᵐ x ∂μ, p.g (a x) (z x) = (b - S • z - R z) x := by
  have hd := add_pos_of_pos_of_nonneg p.pos hs
  obtain ⟨r, hr0, damp⟩ := damping R hr hd
  obtain ⟨P, hP, lip⟩ := inverse p ha (S + r) (add_nonneg hs hr0)
  let T (u : State μ) := b + (r • u - R u)
  have hp : 0 < p.δ + (S + r) := by linarith
  let K : ℝ≥0 := ⟨(p.δ + (S + r))⁻¹ * (r + (p.δ + S) / 2), by positivity⟩
  have h : ContractingWith K (fun u => P (T u)) := by
    constructor
    · apply NNReal.coe_lt_coe.mp
      rw [NNReal.coe_one]
      exact (inv_mul_lt_iff₀ hp).mpr (by linarith)
    · apply lipschitzWith_iff_norm_sub_le.mpr
      intro u v
      have he : T u - T v = r • (u - v) - R (u - v) := by
        rw [smul_sub, map_sub]
        unfold T
        abel
      refine (lip _ _).trans ?_
      rw [he]
      change _ ≤ ((p.δ + (S + r))⁻¹ * (r + (p.δ + S) / 2)) * ‖u - v‖
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (damp _) (inv_pos.mpr hp).le
  let z := ContractingWith.fixedPoint _ h
  have hz : P (T z) = z := h.fixedPoint_isFixedPt
  have he : b - S • z - R z = T z - (S + r) • z := by
    rw [add_smul]
    unfold T
    abel
  refine ⟨z, ?_⟩
  rw [he]
  filter_upwards [hP (T z), Lp.coeFn_sub (T z) ((S + r) • z), Lp.coeFn_smul (S + r) z]
    with x hx hu hv
  rw [hz] at hx
  rw [hu, Pi.sub_apply, hv, Pi.smul_apply]
  exact eq_sub_of_add_eq hx

/-- The square-integrable pair `w` agrees almost everywhere with the supporting field at `z`. -/
def Represents (a : X → ℝ) (z w : State μ) : Prop := ∀ᵐ x ∂μ, p.g (a x) (z x) = w x

/-- The integral of the local density. -/
def localEnergy (a : X → ℝ) (z : State μ) := ∫ x, p.F (a x) (z x) ∂μ

/-- For a finite measure and almost everywhere strongly measurable coefficient, the local
density is integrable if the state and its supporting field both belong to `L²`. -/
theorem finite (ha : AEStronglyMeasurable a μ) {z w : State μ} (hw : Represents p a z w) :
    Integrable (fun x => p.F (a x) (z x)) μ := by
  have l := (integrable_const (μ := μ) (p.F 0 0)).add
    (Integrable.const_inner (𝕜 := ℝ) (p.g 0 0) ((Lp.memLp z).integrable (by norm_num)))
  have u := (integrable_const (μ := μ) (p.F 0 0)).add (L2.integrable_inner (𝕜 := ℝ) w z)
  refine integrable_of_le_of_le
    (p.value.comp_aestronglyMeasurable (ha.prodMk (Lp.aestronglyMeasurable z))) ?_ ?_ l u
  · filter_upwards with x
    have h := p.support (a x) 0 (z x)
    rw [p.origin, p.zero, sub_zero] at h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (half_pos p.pos).le (sq_nonneg _))) h
  · filter_upwards [hw] with x hx
    have h := p.support (a x) (z x) 0
    rw [p.zero, hx, zero_sub, inner_neg_right, norm_neg] at h
    simp only [Pi.add_apply]
    linarith only [h, mul_nonneg (half_pos p.pos).le (sq_nonneg ‖z x‖)]

/-- For a finite measure and almost everywhere strongly measurable coefficient, the
integral has quadratic support at any state with a square-integrable supporting field,
against every comparison state of integrable local density. -/
theorem integral_support (ha : AEStronglyMeasurable a μ) {z w : State μ} (hw : Represents p a z w)
    {v : State μ} (hv : Integrable (fun x => p.F (a x) (v x)) μ) :
    localEnergy p a z + ⟪w, v - z⟫ + p.δ / 2 * ‖v - z‖ ^ 2 ≤ localEnergy p a v := by
  have hz := finite p ha hw
  have hi := L2.integrable_inner (𝕜 := ℝ) w (v - z)
  have hq := L2.integrable_inner (𝕜 := ℝ) (v - z) (v - z)
  have hl : Integrable (fun x => p.F (a x) (z x) + ⟪w x, (v - z) x⟫) μ := hz.add hi
  unfold localEnergy
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul,
    ← integral_add hz hi, ← integral_add hl (hq.const_mul (p.δ / 2))]
  apply integral_mono_ae (hl.add (hq.const_mul _)) hv
  filter_upwards [hw, Lp.coeFn_sub v z] with x hx he
  simp only [Pi.add_apply, he, Pi.sub_apply, ← hx, real_inner_self_eq_norm_sq]
  exact p.support _ _ _

/-- For an almost everywhere strongly measurable coefficient on a finite measure space, two
square-integrable supporting fields satisfy the integrated strong monotonicity inequality with
the modulus of the density. -/
theorem monotone (ha : AEStronglyMeasurable a μ) {z v w b : State μ}
    (hz : Represents p a z w) (hv : Represents p a v b) :
    p.δ * ‖z - v‖ ^ 2 ≤ ⟪w - b, z - v⟫ := by
  have h := integral_support p ha hz (finite p ha hv)
  have k := integral_support p ha hv (finite p ha hz)
  rw [norm_sub_rev v z, ← neg_sub z v, inner_neg_right] at h
  rw [inner_sub_left]
  linarith only [h, k]

/-- For an almost everywhere strongly measurable spatial coefficient and finite space and time
measures, the supporting-field relation almost everywhere in time is closed under strong
convergence of square-integrable states and bounded weak convergence of the supporting fields
in the same path space. -/
theorem closed_graph (ha : AEStronglyMeasurable a μ) {ι : Type} [MeasurableSpace ι]
    {ν : Measure ι} [IsFiniteMeasure ν] {u w : ℕ → Lp (State μ) 2 ν} {x b : Lp (State μ) 2 ν}
    (h : ∀ n, ∀ᵐ t ∂ν, Represents p a (u n t) (w n t)) (hx : Tendsto u atTop (𝓝 x))
    {K : ℝ} (hk : ∀ n, ‖w n‖ ≤ K) (hb : ∀ v, Tendsto (fun n => ⟪w n, v⟫) atTop (𝓝 ⟪b, v⟫)) :
    ∀ᵐ t ∂ν, Represents p a (x t) (b t) := by
  obtain ⟨P, hP, hl⟩ := inverse p ha 0 le_rfl
  let c : ℝ≥0 := ⟨(p.δ + 0)⁻¹, inv_nonneg.2 (by simpa using p.pos.le)⟩
  have lip : LipschitzWith c P := lipschitzWith_iff_norm_sub_le.2 hl
  have hm : MemLp (fun t => P (b t)) 2 ν := by
    have h' := ((Lp.memLp b).norm.const_mul (c : ℝ)).add (memLp_const ‖P 0‖)
    refine h'.mono' (lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable b)) ?_
    filter_upwards with t
    have h₁ := hl (b t) 0
    rw [sub_zero] at h₁
    exact (norm_le_norm_sub_add (P (b t)) (P 0)).trans (add_le_add h₁ le_rfl)
  let v := hm.toLp _
  have hv : ∀ᵐ t ∂ν, Represents p a (v t) (b t) := by
    filter_upwards [hm.coeFn_toLp] with t ht
    change Represents p a (hm.toLp _ t) _
    rw [ht]
    simpa only [Represents, zero_smul, add_zero] using hP (b t)
  have hineq (n) : p.δ * ‖u n - v‖ ^ 2 ≤ ⟪w n - b, u n - v⟫ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) _ _).const_mul _)
      (L2.integrable_inner (𝕜 := ℝ) _ _) ?_
    filter_upwards [h n, hv, Lp.coeFn_sub (u n) v, Lp.coeFn_sub (w n) b] with t ht hy h₁ h₂
    rw [real_inner_self_eq_norm_sq, h₁, h₂, Pi.sub_apply, Pi.sub_apply]
    exact monotone p ha ht hy
  have h₀ : Tendsto (fun n => ⟪w n, u n - x⟫) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hlim := (tendsto_iff_norm_sub_tendsto_zero.1 hx).const_mul K
    rw [mul_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hk n) (norm_nonneg _))
  have hlim : Tendsto (fun n => ⟪w n - b, u n - v⟫) atTop (𝓝 0) := by
    have ht := (h₀.add (hb (x - v))).sub
      ((tendsto_const_nhds (x := b)).inner (hx.sub_const v))
    rw [zero_add, sub_self] at ht
    refine ht.congr fun n => ?_
    rw [inner_sub_left, ← inner_add_right, sub_add_sub_cancel]
  have e := le_of_tendsto_of_tendsto (((hx.sub_const v).norm.pow 2).const_mul p.δ)
    hlim (Eventually.of_forall hineq)
  have he : x = v := sub_eq_zero.1 (norm_eq_zero.1 (by
    by_contra hne
    exact (mul_pos p.pos (sq_pos_of_ne_zero hne)).not_ge e))
  rwa [he]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] State μ) {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Apply the inverse form to the state pairing divided by a time step. -/
def lift (h : ℝ) (hb : IsCoercive B) : State μ →L[ℝ] V :=
  h⁻¹ • (hb.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint j))

omit [IsFiniteMeasure μ] in
/-- For a positive step and coercive continuous bilinear form on a real Hilbert space, the lift
solves the scaled variational equation against every form-domain vector. -/
theorem lift_eq {h : ℝ} (hh : 0 < h) (hb : IsCoercive B) (d : State μ) (v : V) :
    h * B (lift j h hb d) v = ⟪d, j v⟫ := by
  let A := hb.continuousLinearEquivOfBilin
  let w := ContinuousLinearMap.adjoint j d
  change h * B (h⁻¹ • A.symm w) v = _
  rw [← hb.continuousLinearEquivOfBilin_apply, map_smul, real_inner_smul_left,
    mul_inv_cancel_left₀ hh.ne']
  change ⟪A (A.symm w), v⟫ = _
  rw [A.apply_symm_apply]
  exact j.adjoint_inner_left v d

omit [CompleteSpace V] in
private theorem positive (hb : IsCoercive B) (y : V) : 0 ≤ B y y := by
  obtain ⟨c, hc, e⟩ := hb
  exact le_trans (by positivity) (e y)

variable (L : State μ →L[ℝ] State μ) (o : State μ)

/-- Local energy minus half the interaction pairing. -/
def energy (a : X → ℝ) (z : State μ) := localEnergy p a z - ⟪z, L z⟫ / 2

/-- The stabilized functional at a trial state `v` with old value `o`. The first-order
nonlocal term is frozen, and the final term is the inverse form penalty. -/
def objective (a : X → ℝ) (S h : ℝ) (hb : IsCoercive B) (v : State μ) :=
  localEnergy p a v + S / 2 * ‖v - o‖ ^ 2 - ⟪L o,v - o⟫ +
    h / 2 * B (lift j h hb (v - o)) (lift j h hb (v - o))

private theorem minimal (ha : AEStronglyMeasurable a μ) {S h : ℝ} (hh : 0 < h)
    (hb : IsCoercive B) (sym : ∀ y v, B y v = B v y) (z : State μ)
    (hw : Represents p a z (L o - S • (z - o) - j (lift j h hb (z - o)))) (v : State μ)
    (hv : Integrable (fun x => p.F (a x) (v x)) μ) :
    objective p j L o a S h hb z + (p.δ + S) / 2 * ‖v - z‖ ^ 2 ≤
      objective p j L o a S h hb v := by
  let Q := lift j h hb
  let y := Q (z - o)
  let u := Q (v - z)
  have e := integral_support p ha hw hv
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
    real_inner_comm (v - z) (j (lift j h hb (z - o))), ← lift_eq j hh hb] at e
  have eq : Q (v - o) = u + y := by
    unfold u y
    rw [← map_add, sub_add_sub_cancel]
  have nf : ‖v - o‖ ^ 2 = ‖z - o‖ ^ 2 + 2 * ⟪z - o, v - z⟫ + ‖v - z‖ ^ 2 := by
    rw [← norm_add_sq_real, add_comm (z - o), sub_add_sub_cancel]
  have il : ⟪L o, v - o⟫ = ⟪L o, v - z⟫ + ⟪L o, z - o⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have pen : B (Q (v - o)) (Q (v - o)) = B u u + 2 * B u y + B y y := by
    rw [eq, map_add B, add_apply, map_add, map_add, sym y u]
    ring
  unfold objective
  rw [nf, il, pen]
  change localEnergy p a z +
    (⟪L o, v - z⟫ - S * ⟪z - o, v - z⟫ - h * B u y) +
    p.δ / 2 * ‖v - z‖ ^ 2 ≤ _ at e
  change localEnergy p a z + S / 2 * ‖z - o‖ ^ 2 - ⟪L o, z - o⟫ + h / 2 * B y y + _ ≤ _
  linarith only [e, mul_nonneg hh.le (positive hb u)]

private theorem decrease (ha : AEStronglyMeasurable a μ) {S h : ℝ} (hh : 0 < h)
    (hb : IsCoercive B) (sym : ∀ z v, ⟪z, L v⟫ = ⟪v, L z⟫)
    (shift : ∀ d, 0 ≤ ⟪d, L d⟫ + S * ‖d‖ ^ 2) (z : State μ)
    (hw : Represents p a z (L o - S • (z - o) - j (lift j h hb (z - o))))
    (ho : Integrable (fun x => p.F (a x) (o x)) μ) :
    energy p L a z + h * B (lift j h hb (z - o)) (lift j h hb (z - o)) +
      (p.δ + S) / 2 * ‖z - o‖ ^ 2 ≤ energy p L a o := by
  have e := integral_support p ha hw ho
  rw [norm_sub_rev o z, ← neg_sub z o, inner_neg_right, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm (z - o) (j (lift j h hb (z - o))), ← lift_eq j hh hb] at e
  have hq := shift (z - o)
  have hl : ⟪z - o, L (z - o)⟫ = ⟪z, L z⟫ - ⟪o, L o⟫ - 2 * ⟪L o, z - o⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_comm z (L o), real_inner_comm o (L o), sym o z]
    ring
  rw [hl] at hq
  unfold energy
  linarith only [e, hq]

/-- On a finite measure space with an almost everywhere strongly measurable coefficient,
a positive step, a continuous linear map `j` from a real Hilbert space, a symmetric
coercive form on that space and a symmetric interaction made nonnegative by the shift
`S ≥ 0`, every old state of integrable local
energy admits a minimizing step. The new supporting field is represented in `L²`,
the potential satisfies the balance against all form-domain vectors, and the energy
bound includes the full form dissipation and the quadratic increment. -/
theorem step (ha : AEStronglyMeasurable a μ) {S h : ℝ} (hs : 0 ≤ S) (hh : 0 < h)
    (hb : IsCoercive B) (sym : ∀ y v, B y v = B v y) (sl : ∀ z v, ⟪z, L v⟫ = ⟪v, L z⟫)
    (shift : ∀ d, 0 ≤ ⟪d, L d⟫ + S * ‖d‖ ^ 2) (ho : Integrable (fun x => p.F (a x) (o x)) μ) :
    ∃ (z : State μ) (y : V), Integrable (fun x => p.F (a x) (z x)) μ ∧
      Represents p a z (L o - S • (z - o) + j y) ∧
      (∀ v, ⟪z - o, j v⟫ + h * B y v = 0) ∧
      (∀ v : State μ, Integrable (fun x => p.F (a x) (v x)) μ →
        objective p j L o a S h hb z ≤ objective p j L o a S h hb v) ∧
      energy p L a z + h * B y y + (p.δ + S) / 2 * ‖z - o‖ ^ 2 ≤ energy p L a o := by
  let Q := lift j h hb
  let R := j.comp Q
  have hr (u : State μ) : 0 ≤ ⟪u, R u⟫ := by
    change 0 ≤ ⟪u, j (Q u)⟫
    rw [← lift_eq j hh hb]
    exact mul_nonneg hh.le (positive hb _)
  obtain ⟨z, hz⟩ := solve p ha R hr (L o + S • o + R o) hs
  have eq : L o + S • o + R o - S • z - R z = L o - S • (z - o) - j (Q (z - o)) := by
    change _ = L o - S • (z - o) - R (z - o)
    rw [map_sub, smul_sub]
    abel
  rw [eq] at hz
  have hw : Represents p a z (L o - S • (z - o) - j (Q (z - o))) := hz
  refine ⟨z, -Q (z - o), finite p ha hw, ?_, ?_, ?_, ?_⟩
  · rw [map_neg, ← sub_eq_add_neg]
    exact hw
  · intro v
    rw [map_neg B, neg_apply, mul_neg]
    unfold Q
    rw [lift_eq j hh hb, add_neg_cancel]
  · intro v hv
    have he := minimal p j L o ha hh hb sym z hw v hv
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (half_pos (add_pos_of_pos_of_nonneg p.pos hs)).le (sq_nonneg _))) he
  · rw [map_neg B, neg_apply, map_neg, neg_neg]
    exact decrease p j L o ha hh hb sl shift z hw ho

section Coupled

open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

/-- Local part of the two-field free energy with quadratic coefficient `b`. -/
def density (P : Params) (b : ℝ) (z : Pair) : ℝ :=
  P.A * P.Ψ (z 0) + b / 2 * z 0 ^ 2 + z 1 ^ 2 / 2 + P.χ * z 1 * (1 - z 0)

/-- The two potential components before subtraction of the nonlocal operator. -/
def potentials (P : Params) (b : ℝ) (z : Pair) : Pair :=
  WithLp.toLp 2 ![P.A * deriv P.Ψ (z 0) + b * z 0 - P.χ * z 1, z 1 + P.χ * (1 - z 0)]

private theorem tangent (P : Params) (hp : ContDiff ℝ 2 P.Ψ) {b c : ℝ}
    (hb : ∀ s, c ≤ P.A * deriv (deriv P.Ψ) s + b) (x y : ℝ) :
    P.A * P.Ψ x + b / 2 * x ^ 2 + (P.A * deriv P.Ψ x + b * x) * (y - x) +
      c / 2 * (y - x) ^ 2 ≤ P.A * P.Ψ y + b / 2 * y ^ 2 := by
  let f (t : ℝ) := P.A * P.Ψ t + (b - c) / 2 * t ^ 2
  let g (t : ℝ) := P.A * deriv P.Ψ t + (b - c) * t
  have df (t : ℝ) : HasDerivAt f (g t) t := by
    have u := ((hp.differentiable (by simp) t).hasDerivAt.const_mul P.A)
    have v := ((hasDerivAt_id' t).pow 2).const_mul ((b - c) / 2)
    convert u.add v using 1
    unfold g
    norm_num
    ring
  have dg (t : ℝ) : HasDerivAt g (P.A * deriv (deriv P.Ψ) t + (b - c)) t := by
    have u := (hp.differentiable_deriv_two t).hasDerivAt.const_mul P.A
    have v := (hasDerivAt_id' t).const_mul (b - c)
    rw [mul_one] at v
    exact u.add v
  have eq : deriv f = g := funext fun t => (df t).deriv
  have cv : ConvexOn ℝ univ f := by
    apply convexOn_of_deriv2_nonneg' convex_univ
    · exact (show Differentiable ℝ f from fun t => (df t).differentiableAt).differentiableOn
    · rw [eq]
      exact (show Differentiable ℝ g from fun t => (dg t).differentiableAt).differentiableOn
    · intro t _
      change 0 ≤ deriv (deriv f) t
      rw [eq, (dg t).deriv]
      linarith only [hb t]
  have hs : g x * (y - x) ≤ f y - f x := by
    rcases lt_trichotomy x y with h | h | h
    · have q := cv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h (df x)
      rw [slope_def_field] at q
      exact (le_div_iff₀ (sub_pos.mpr h)).mp q
    · subst y; simp
    · have q := cv.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h (df x)
      rw [slope_def_field] at q
      linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp q]
  unfold f g at hs
  linarith only [hs]

private theorem margin {c χ : ℝ} (h : χ ^ 2 < c) : ∃ d : ℝ, 0 < d ∧
    ∀ u v : ℝ, d * (u ^ 2 + v ^ 2) ≤ c * u ^ 2 + v ^ 2 - 2 * χ * u * v := by
  let d := min (1 / 2 : ℝ) ((c - χ ^ 2) / (1 + 2 * χ ^ 2))
  have h0 := sub_pos.mpr h
  have hd : 0 < d := by unfold d; positivity
  have h₁ : 2 * d ≤ 1 := by linarith only [show d ≤ 1 / 2 from min_le_left _ _]
  have h₂ : d * (1 + 2 * χ ^ 2) ≤ c - χ ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < 1 + 2 * χ ^ 2)).mp (min_le_right _ _)
  refine ⟨d, hd, ?_⟩
  intro u v
  have hv : v ^ 2 ≤ 2 * (v - χ * u) ^ 2 + 2 * χ ^ 2 * u ^ 2 := by
    linarith only [sq_nonneg (v - 2 * χ * u)]
  linarith only [mul_le_mul_of_nonneg_left hv hd.le,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v - χ * u)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]

private theorem supports (P : Params) (hp : ContDiff ℝ 2 P.Ψ) {b c d : ℝ}
    (hb : ∀ s, c ≤ P.A * deriv (deriv P.Ψ) s + b)
    (hd : ∀ u v : ℝ, d * (u ^ 2 + v ^ 2) ≤ c * u ^ 2 + v ^ 2 - 2 * P.χ * u * v)
    (u v : Pair) : density P b u + ⟪potentials P b u, v - u⟫ + d / 2 * ‖v - u‖ ^ 2 ≤
      density P b v := by
  have h := tangent P hp hb (u 0) (v 0)
  have k := hd (v 0 - u 0) (v 1 - u 1)
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [potentials, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.sub_apply, Real.inner_apply, density]
  linarith only [h, k]

private theorem threshold (P : Params) (hp : ContDiff ℝ 2 P.Ψ) (hn : volume.restrict P.Ω ≠ 0)
    (c : ℝ) (hc : ∀ s, ∀ᵐ x ∂volume.restrict P.Ω,
      c ≤ P.A * deriv (deriv P.Ψ) s + P.B * P.kernelMass x) :
    ∃ b : ℝ, (∀ s, c ≤ P.A * deriv (deriv P.Ψ) s + b) ∧
      ∀ᵐ x ∂volume.restrict P.Ω, b ≤ P.B * P.kernelMass x := by
  let f (s : ℝ) := c - P.A * deriv (deriv P.Ψ) s
  have h₂ : ContDiff ℝ 1 (deriv P.Ψ) := (contDiff_succ_iff_deriv.mp hp).2.2
  have cf : Continuous f := continuous_const.sub
    (continuous_const.mul (h₂.continuous_deriv (by simp)))
  have all : ∀ᵐ x ∂volume.restrict P.Ω, ∀ s : ℝ, f s ≤ P.B * P.kernelMass x := by
    have rat : ∀ᵐ x ∂volume.restrict P.Ω, ∀ r : ℚ, f r ≤ P.B * P.kernelMass x := by
      apply ae_all_iff.mpr
      intro r
      filter_upwards [hc r] with x hx
      unfold f
      linarith only [hx]
    filter_upwards [rat] with x hx
    intro s
    exact Rat.denseRange_cast.induction_on s (isClosed_le cf continuous_const) hx
  have := ae_neBot.mpr hn
  obtain ⟨x, hx⟩ := all.exists
  have hb : BddAbove (Set.range f) := ⟨P.B * P.kernelMass x, by
    rintro _ ⟨s, rfl⟩; exact hx s⟩
  refine ⟨sSup (Set.range f), ?_, ?_⟩
  · intro s
    have h := le_csSup hb (Set.mem_range_self s)
    unfold f at h
    linarith only [h]
  · filter_upwards [all] with y hy
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨s, rfl⟩
    exact hy s

/-- On a domain of nonzero measure the model convexity condition gives a single
uniformly supported density agreeing with the free-energy integrand and its two
local potential components before the nonlocal term, simultaneously for every state
outside one spatial null set. No integrability of the derivative is assumed. -/
theorem model (P : Params) (hp : P.ConvexityHypothesis) (hn : volume.restrict P.Ω ≠ 0) :
    ∃ D : Density, ∀ᵐ x ∂volume.restrict P.Ω, ∀ z : Pair,
      D.F (P.B * P.kernelMass x) z = density P (P.B * P.kernelMass x) z ∧
      D.g (P.B * P.kernelMass x) z = potentials P (P.B * P.kernelMass x) z := by
  obtain ⟨hψ, c, hc, h⟩ := hp
  obtain ⟨b, hb, ha⟩ := threshold P hψ hn c h
  obtain ⟨d, hd, hm⟩ := margin hc
  let F (r : ℝ) := density P (max b r)
  let G (r : ℝ) := potentials P (max b r)
  have x : Continuous (fun u : ℝ × Pair => u.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_snd
  have y : Continuous (fun u : ℝ × Pair => u.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_snd
  have cf : Continuous (Function.uncurry F) := by
    have q := hψ.continuous
    unfold Function.uncurry F density
    fun_prop
  have cg : Continuous (Function.uncurry G) := by
    have q := hψ.continuous_deriv (by norm_num)
    unfold Function.uncurry G potentials
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi_iff.mpr
    intro i
    fin_cases i
    · change Continuous (fun u : ℝ × Pair =>
        P.A * deriv P.Ψ (u.2 0) + max b u.1 * u.2 0 - P.χ * u.2 1)
      fun_prop
    · change Continuous (fun u : ℝ × Pair => u.2 1 + P.χ * (1 - u.2 0))
      fun_prop
  have zf (r : ℝ) : F r 0 = F 0 0 := by simp [F, density]
  have zg (r : ℝ) : G r 0 = G 0 0 := by simp [G, potentials]
  have support (r : ℝ) (u v : Pair) :
      F r u + ⟪G r u, v - u⟫ + d / 2 * ‖v - u‖ ^ 2 ≤ F r v :=
    supports P hψ (c := c) (fun s => (hb s).trans (add_le_add_right (le_max_left _ _) _)) hm u v
  refine ⟨⟨F, G, d, hd, cf, cg, zf, zg, support⟩, ?_⟩
  filter_upwards [ha] with x hx
  intro z
  simp only [F, G, max_eq_right hx, and_self]

end Coupled

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Split

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Uniform
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compactness of the nutrient trajectories

Testing each discrete balance yields a common modulus up to the mesh error. The rate
estimate is used on a block of cells, not just on the full time interval.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Compactness

open MeasureTheory Set Topology Filter Metric Neumann Kernel Step
open Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Uniform
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {p : Params} {m : Model p} {q T : ℝ} {z : X p.Ω}

/-- State at the right grid endpoint above `t`, including the initial value at `t = 0`. -/
def path (s : Flow m T) (t : ℝ) := s.x (s.index t)

private theorem weighted_upper {Ω : Set (E 3)} {a : E 3 → ℝ} {C : ℝ}
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ C) (v : H Ω) : weighted a v v ≤ C * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
    ((L2.integrable_inner (𝕜 := ℝ) v v).const_mul _) (ae_of_all _ fun x => ?_)
  · change 0 ≤ a x * v x * v x
    rw [mul_assoc, ← sq]; exact mul_nonneg (ha x).1 (sq_nonneg _)
  · change a x * v x * v x ≤ C * ⟪v x, v x⟫
    rw [Real.inner_apply, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (ha x).2 (sq_nonneg _)

private theorem clip_nonneg (hq : p.ExistenceHypotheses q) (s : Flow m T) (n : ℕ) :
    (∀ x, 0 ≤ clip p s.R (s.x n) x) ∧ IntegrableOn (clip p s.R (s.x n)) p.Ω := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨_, -, h⟩ := hq.source_growth
  have hp (x) : 0 ≤ clip p s.R (s.x n) x := le_min (h _).1 s.cut
  have hc : Continuous fun z : Split.Pair => min (p.P (z 0)) s.R :=
    (hq.source_continuous.comp (PiLp.continuous_apply 2 _ 0)).min continuous_const
  refine ⟨hp, (integrable_const s.R).mono'
    (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (s.x n))) ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (hp x)]
  exact min_le_right _ _

set_option maxHeartbeats 500000 in
-- The two gradient sums and the reaction pairing use different graph projections.
private theorem test_upper (hq : p.ExistenceHypotheses q) {v : Fields p.Ω} {D : ℝ}
    (hv : ∀ᵐ x ∂volume.restrict p.Ω, |gap p.Ω v x| ≤ D) :
    ∃ B > (0 : ℝ), ∀ (s : Flow m T) (n : ℕ), s.τ ≤ 1 →
      frozen p s.R s.τ (s.x n) v v ≤ B * (1 + ∫ x in p.Ω, clip p s.R (s.x n) x) := by
  obtain ⟨a, A, ha, hA, hm⟩ := hq.mobility_m.2
  obtain ⟨b, B, hb, hB, hn⟩ := hq.mobility_n.2
  let H := A * dirichlet (v 0) + B * dirichlet (v 1) + ‖inclusion p.Ω v‖ ^ 2
  have h₀ (j : Fin 2) : 0 ≤ dirichlet (v j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ H := by unfold H; exact add_nonneg (add_nonneg (mul_nonneg hA.le (h₀ 0))
    (mul_nonneg hB.le (h₀ 1))) (sq_nonneg _)
  refine ⟨H + D ^ 2 + 1, by positivity, fun s n ht => ?_⟩
  let c := clip p s.R (s.x n)
  obtain ⟨hc, hi⟩ := clip_nonneg hq s n
  have hI : 0 ≤ ∫ x in p.Ω, c x := integral_nonneg hc
  have hgap : weighted c (gap p.Ω v) (gap p.Ω v) ≤ D ^ 2 * ∫ x in p.Ω, c x := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hi.const_mul _) ?_
    · change 0 ≤ c x * gap p.Ω v x * gap p.Ω v x
      rw [mul_assoc, ← sq]; exact mul_nonneg (hc x) (sq_nonneg _)
    filter_upwards [hv] with x hx
    rw [mul_assoc, ← sq, mul_comm (D ^ 2)]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.2 (hx.trans (le_abs_self _))) (hc x)
  have diff {l : ℝ → ℝ} {M : ℝ} (h : ∀ x, 0 ≤ l x ∧ l x ≤ M) (w : V p.Ω) :
      (∑ i, weighted (atOld l (s.x n)) (grad p.Ω i w) (grad p.Ω i w)) ≤ M * dirichlet w := by
    unfold dirichlet; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => weighted_upper (fun x => h (s.x n x 0)) _
  have hsum := add_le_add (diff (l := p.m) (M := A)
    (fun x => ⟨ha.le.trans (hm x).1, (hm x).2⟩) (v 0)) (diff (l := p.n) (M := B)
    (fun x => ⟨hb.le.trans (hn x).1, (hn x).2⟩) (v 1))
  unfold frozen diss
  rw [real_inner_self_eq_norm_sq]
  refine (add_le_add (add_le_add hsum hgap)
    (mul_le_of_le_one_left (sq_nonneg _) ht)).trans ?_
  have hh := mul_nonneg hH hI
  unfold H at hh ⊢
  linarith only [hh, hI, sq_nonneg D]

private theorem rate_block (F : Family m T z) (hq : p.ExistenceHypotheses q) {ε : ℝ} (he : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n (a b : ℕ), a ≤ b → b ≤ (F.s n).N →
      (F.s n).τ * (∑ i ∈ Finset.Ico a b, (1 + ∫ x in p.Ω,
        clip p (F.s n).R ((F.s n).x i) x)) ≤ C * ((b : ℝ) * (F.s n).τ - a * (F.s n).τ) + ε := by
  obtain ⟨C, hc, h⟩ := (F.rates hq).2 ε he
  refine ⟨1 + C * volume.real p.Ω, by positivity, fun n a b hab hb => ?_⟩
  let s := F.s n
  let l := (a : ℝ) * s.τ
  let r := (b : ℝ) * s.τ
  have hl : 0 ≤ l := mul_nonneg (Nat.cast_nonneg _) s.pos.le
  have hr : l ≤ r := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) s.pos.le
  have ht : r ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) s.pos.le).trans_eq s.grid
  let D := Ioc l r ×ˢ p.Ω
  let μ := (volume : Measure ℝ).prod (volume : Measure (E 3))
  have hsub : D ⊆ Ioc 0 T ×ˢ p.Ω := prod_mono (Ioc_subset_Ioc hl ht) Subset.rfl
  have hset : (cylinder p.Ω T).restrict D = μ.restrict D := by
    rw [cylinder, Measure.prod_restrict, Measure.restrict_restrict_of_subset hsub]
  have hreal : (cylinder p.Ω T).real D = (r - l) * volume.real p.Ω := by
    rw [← measureReal_restrict_apply_univ, hset, measureReal_restrict_apply_univ]
    simp only [μ, D, measureReal_prod_prod, Real.volume_real_Ioc, max_eq_left (sub_nonneg.2 hr)]
  have hi (i) := (clip_nonneg hq s i).2
  obtain ⟨hl', el⟩ := s.sample_sum hi a
  obtain ⟨hr', er⟩ := s.sample_sum hi b
  have hμ : cylinder p.Ω r = cylinder p.Ω l + μ.restrict D := by
    unfold cylinder D μ
    rw [← Ioc_union_Ioc_eq_Ioc hl hr, Measure.restrict_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, Measure.add_prod, Measure.prod_restrict,
      Measure.prod_restrict]
  have hi' : Integrable s.rate (μ.restrict D) := by
    rw [← hset]; exact ((F.rates hq).1 n).2.restrict
  have e : (∫ w, s.rate w ∂cylinder p.Ω r) = (∫ w, s.rate w ∂cylinder p.Ω l) +
      ∫ w, s.rate w ∂μ.restrict D := by
    rw [hμ]; exact integral_add_measure hl' hi'
  change (∫ w, s.rate w ∂cylinder p.Ω l) = _ at el
  change (∫ w, s.rate w ∂cylinder p.Ω r) = _ at er
  rw [el, er] at e
  have hD := h n D
  rw [hreal, hset] at hD
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hab, mul_one, Finset.sum_Ico_eq_sub _ hab]
  unfold l r s at *
  linarith only [hD, e]

private theorem discrete_test (F : Family m T z) (hq : p.ExistenceHypotheses q) (n : ℕ)
    (v : Fields p.Ω) {ε : ℝ} (he : 0 < ε) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ (F.s n).N) :
    |⟪(F.s n).x b - (F.s n).x a, inclusion p.Ω v⟫| ≤ ε * F.A +
      ε⁻¹ * ((F.s n).τ * ∑ i ∈ Finset.Ico a b, frozen p (F.s n).R (F.s n).τ ((F.s n).x i) v v) := by
  let s := F.s n
  let w := inclusion p.Ω v
  let g (i) := ⟪s.x i, w⟫
  let H (i) := frozen p s.R s.τ (s.x i) v v
  have step (i) : |g (i+1) - g i| ≤ s.τ * (ε * s.cost i + ε⁻¹ * H i) := by
    have h : ⟪s.x (i+1) - s.x i, w⟫ + s.τ * frozen p s.R s.τ (s.x i) (s.y i) v = 0 :=
      (s.step i).equation v
    unfold g
    rw [← inner_sub_left, eq_neg_of_add_eq_zero_left h, abs_neg, abs_mul, abs_of_pos s.pos]
    exact mul_le_mul_of_nonneg_left (test_cost hq s.cut s.pos _ he _ _) s.pos.le
  have hsum := (Finset.abs_sum_le_sum_abs _ (Finset.Ico a b)).trans
    (Finset.sum_le_sum fun i _ => step i)
  rw [Finset.sum_Ico_sub g hab, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hsub : Finset.Ico a b ⊆ Finset.range s.N := fun i hi =>
    Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hb)
  have hc (i) : 0 ≤ s.cost i := by
    obtain ⟨d, hd, hh⟩ := diss_bound hq
    obtain ⟨h₀, h₁⟩ := hh s.R s.cut s.τ (s.x i) (s.y i)
    have hg : 0 ≤ dissGrad (s.y i) := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (add_nonneg (add_nonneg (mul_nonneg hd.le hg) h₀)
      (mul_nonneg s.pos.le (sq_nonneg _))).trans h₁
  have hle : s.τ * ∑ i ∈ Finset.Ico a b, s.cost i ≤ F.A :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => hc i)) s.pos.le).trans (F.bounds n).2.2.1
  rw [inner_sub_left]
  refine hsum.trans ?_
  change s.τ * _ ≤ ε * F.A + ε⁻¹ * (s.τ * ∑ i ∈ Finset.Ico a b, H i)
  linarith only [mul_le_mul_of_nonneg_left hle he.le]

/-- Eventual uniform control of the time oscillation of a fixed state pairing. -/
def Controlled (F : Family m T z) (u : X p.Ω) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, |b - a| < δ →
    |⟪path (F.s n) b - path (F.s n) a, u⟫| ≤ ε

private theorem controlled_test (F : Family m T z) (hq : p.ExistenceHypotheses q)
    {v : Fields p.Ω} {D : ℝ} (hv : ∀ᵐ x ∂volume.restrict p.Ω, |gap p.Ω v x| ≤ D) :
    Controlled F (inclusion p.Ω v) := by
  intro ε he
  obtain ⟨B, hb, h⟩ := test_upper (m := m) (T := T) hq hv
  obtain ⟨r, hr, hr'⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) F.A
  obtain ⟨η, hη, hη'⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (r⁻¹ * B)
  obtain ⟨C, hc, hC⟩ := rate_block F hq hη
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (2 * r⁻¹ * B * C)
  refine ⟨δ, hd, ?_⟩
  filter_upwards [F.mesh.eventually (gt_mem_nhds hd), F.mesh.eventually (gt_mem_nhds one_pos)]
    with n hτ hτ'
  let s := F.s n
  have aux (a) (ha : a ∈ Icc 0 T) (b) (hb' : b ∈ Icc 0 T) (hab : a ≤ b) (hx : |b - a| < δ) :
      |⟪path s b - path s a, inclusion p.Ω v⟫| ≤ ε := by
    have hidx : s.index a ≤ s.index b := Nat.ceil_mono (div_le_div_of_nonneg_right hab s.pos.le)
    have hnb := (s.rounds hb').2.2.2
    have hlen : s.right b - s.right a ≤ 2 * δ := by
      have hmesh : s.τ < δ := hτ
      linarith only [(abs_lt.1 hx).2, (s.rounds ha).1, (s.rounds hb').2.1, hmesh]
    have hsum := Finset.sum_le_sum (s := Finset.Ico (s.index a) (s.index b))
      fun i _ => h s i (le_of_lt hτ')
    rw [← Finset.mul_sum] at hsum
    have hblock := hC n _ _ hidx hnb
    have hc' : s.τ * ∑ i ∈ Finset.Ico (s.index a) (s.index b), frozen p s.R s.τ (s.x i) v v ≤
        B * (C * (2 * δ) + η) := by
      refine (mul_le_mul_of_nonneg_left hsum s.pos.le).trans ?_
      rw [mul_left_comm s.τ B]
      exact mul_le_mul_of_nonneg_left (hblock.trans
        (add_le_add (mul_le_mul_of_nonneg_left hlen hc.le) le_rfl)) hb.le
    refine (discrete_test F hq n v hr hidx hnb).trans ?_
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' (inv_nonneg.2 hr.le))).trans ?_
    linarith only [hr', hη', hd']
  intro a ha b hb' hx
  rcases le_total a b with hle | hle
  · exact aux a ha b hb' hle hx
  · rw [← neg_sub, inner_neg_left, abs_neg]
    exact aux b hb' a ha hle ((abs_sub_comm a b).trans_lt hx)

private theorem test_dense (hΩ : IsBoundedC2Domain p.Ω) : Dense
    {u : X p.Ω | ∃ v : Fields p.Ω, u = inclusion p.Ω v ∧
      ∃ D : ℝ, ∀ᵐ x ∂volume.restrict p.Ω, |gap p.Ω v x| ≤ D} := by
  have hd : DenseRange (value p.Ω) := by
    let K := LinearMap.range (value p.Ω).toLinearMap
    have he : K.topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff]
      refine eq_bot_iff.2 fun f hf => ?_
      refine (Submodule.mem_bot ℝ).2 (separate (domain hΩ).1 f fun φ h => ?_)
      exact (K.mem_orthogonal' f).1 hf _ ⟨smooth hΩ.2.1 ⟨φ, h.1⟩, rfl⟩
    intro x
    change x ∈ K.topologicalClosure
    rw [he]; exact Submodule.mem_top
  have hs := hd.comp (Neumann.dense hΩ) (value p.Ω).continuous
  intro w
  refine Metric.mem_closure_iff.2 fun ε he => ?_
  choose f hf using fun i : Fin 2 =>
    Metric.denseRange_iff.1 hs (coord p.Ω i w) (ε / 2) (half_pos he)
  let v : Fields p.Ω := WithLp.toLp 2 fun i => smooth hΩ.2.1 (f i)
  have hval (i : Fin 2) : ⇑(value p.Ω (v i)) =ᵐ[volume.restrict p.Ω] (f i).val :=
    (smooth_weak hΩ.2.1 (f i).2).1.coeFn_toLp
  obtain ⟨D, hD⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn
    ((f 0).2.continuous.sub (f 1).2.continuous).continuousOn
  refine ⟨inclusion p.Ω v, ⟨v, rfl, D, ?_⟩, ?_⟩
  · have e : gap p.Ω v = value p.Ω (v 0) - value p.Ω (v 1) :=
      map_sub (value p.Ω) (v 0) (v 1)
    rw [e]
    filter_upwards [Lp.coeFn_sub (value p.Ω (v 0)) (value p.Ω (v 1)), hval 0, hval 1,
      ae_restrict_mem (domain hΩ).1.measurableSet] with x hx h0 h1 hxΩ
    rw [hx, Pi.sub_apply, h0, h1]
    exact hD x (subset_closure hxΩ)
  · have h (i : Fin 2) : ‖coord p.Ω i (w - inclusion p.Ω v)‖ < ε / 2 := by
      have h' : coord p.Ω i (inclusion p.Ω v) = value p.Ω (v i) :=
        Lp.ext ((coord_ae i _).trans ((inclusion_ae v).mono fun _ hx => hx i))
      rw [map_sub, h', ← dist_eq_norm]
      exact hf i
    rw [dist_eq_norm]
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := norm_pair (w - inclusion p.Ω v)
    nlinarith only [h₂, pow_le_pow_left₀ (norm_nonneg _) h₀.le 2,
      pow_le_pow_left₀ (norm_nonneg _) h₁.le 2, he, norm_nonneg (w - inclusion p.Ω v)]

/-- For trajectories under the existence hypotheses, every fixed state pairing has
uniformly small oscillation on short intervals once the mesh is sufficiently fine. -/
theorem controlled (F : Family m T z) (hq : p.ExistenceHypotheses q) (u : X p.Ω) :
    Controlled F u := by
  intro ε he
  obtain ⟨r, hr, h⟩ := exists_pos_mul_lt (half_pos he) (2 * √F.A)
  obtain ⟨_, ⟨v, rfl, D, hv⟩, hdist⟩ := Metric.mem_closure_iff.1 (test_dense m.dom u) r hr
  obtain ⟨δ, hd, hl⟩ := controlled_test F hq hv (ε / 2) (half_pos he)
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hl] with n hn a ha b hb hδ
  let w := path (F.s n) b - path (F.s n) a
  let t := inclusion p.Ω v
  have hx (x) : ‖path (F.s n) x‖ ≤ √F.A := Real.le_sqrt_of_sq_le ((F.bounds n).1 _)
  have hw : ‖w‖ ≤ 2 * √F.A := (norm_sub_le _ _).trans
    ((add_le_add (hx b) (hx a)).trans_eq (two_mul _).symm)
  have he' := (abs_real_inner_le_norm w (u - t)).trans
    (mul_le_mul hw (show ‖u - t‖ ≤ r from (dist_eq_norm u t).symm.trans_le hdist.le)
      (norm_nonneg _) (by positivity))
  have hh : |⟪w, t⟫| ≤ ε / 2 := hn a ha b hb hδ
  rw [inner_sub_right] at he'
  change |⟪w, u⟫| ≤ ε
  exact (abs_le.2 (by constructor <;> linarith only [h, (abs_le.1 he').1, (abs_le.1 he').2,
    (abs_le.1 hh).1, (abs_le.1 hh).2]))

/-! ## Recovering a weak path at every time -/

/-- Time measure on the half-open evolution interval. -/
abbrev time (T : ℝ) := volume.restrict (Ioc (0 : ℝ) T)

/-- The grid path is strongly measurable in the Hilbert space of states. -/
theorem path_meas (s : Flow m T) : StronglyMeasurable (path s) := by
  let _ : MeasurableSpace (X p.Ω) := borel (X p.Ω)
  have : BorelSpace (X p.Ω) := ⟨rfl⟩
  have hs : StronglyMeasurable s.x := stronglyMeasurable_iff_measurable_separable.2
    ⟨measurable_of_countable _, (countable_range _).isSeparable⟩
  exact hs.comp_measurable (show Measurable s.index from (measurable_id.div_const s.τ).nat_ceil)

private theorem path_l2 (F : Family m T z) (n : ℕ) : MemLp (path (F.s n)) 2 (time T) :=
  MemLp.of_bound (path_meas _).aestronglyMeasurable (√F.A)
    (ae_of_all _ fun _ => Real.le_sqrt_of_sq_le ((F.bounds n).1 _))

private theorem path_bound (F : Family m T z) (n : ℕ) :
    ‖(path_l2 F n).toLp _‖ ^ 2 ≤ volume.real (Ioc 0 T) * F.A := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine (integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _) (integrable_const F.A)
    ?_).trans_eq ?_
  · filter_upwards [(path_l2 F n).coeFn_toLp] with t ht
    rw [real_inner_self_eq_norm_sq, ht]
    exact (F.bounds n).1 _
  · rw [time, setIntegral_const, smul_eq_mul]

private theorem interval_test (F : Family m T z) (n : ℕ) (u : X p.Ω) (D : Set ℝ)
    (hD : MeasurableSet D) :
    ⟪(path_l2 F n).toLp _, indicatorConstLp 2 hD (measure_lt_top (time T) D).ne u⟫ =
      ∫ t in D, ⟪path (F.s n) t, u⟫ ∂time T := by
  rw [L2.inner_def, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [(path_l2 F n).coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hD)
    (hμs := (measure_lt_top (time T) D).ne) (c := u)] with t ht hu
  rw [ht, hu]
  by_cases h : t ∈ D <;> simp [h]

private theorem near (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) {δ : ℝ} (hd : 0 < δ) :
    ∃ D : Set ℝ, MeasurableSet D ∧ 0 < (time T).real D ∧
      ∀ r ∈ D, r ∈ Icc 0 T ∧ |r - t| < δ := by
  let a := max 0 (t - δ / 2)
  let b := min T (t + δ / 2)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : b ≤ T := min_le_left _ _
  have hab : a < b := max_lt (lt_min hT (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  have hs : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha hb
  refine ⟨Ioc a b, measurableSet_Ioc, ?_, ?_⟩
  · rw [time, measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 hs,
      Real.volume_real_Ioc]
    exact lt_of_lt_of_le (sub_pos.2 hab) (le_max_left _ _)
  · intro r hr
    refine ⟨Ioc_subset_Icc_self (hs hr), abs_lt.2 ?_⟩
    have h₁ := (le_max_right 0 (t - δ / 2)).trans hr.1.le
    have h₂ := hr.2.trans (min_le_right T (t + δ / 2))
    constructor <;> linarith

private theorem integral_close {D : Set ℝ} (hD : MeasurableSet D) {f : ℝ → ℝ} {c ε : ℝ}
    (hi : Integrable f (time T)) (h : ∀ t ∈ D, |f t - c| ≤ ε) :
    |(∫ t in D, f t ∂time T) - (time T).real D * c| ≤ (time T).real D * ε := by
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_sub hi.restrict (integrableOn_const
    (measure_lt_top (time T) D).ne), ← Real.norm_eq_abs, mul_comm]
  have he := norm_integral_le_of_norm_le_const (μ := (time T).restrict D)
    (f := fun t => f t - c) (C := ε) ((ae_restrict_mem hD).mono fun t ht => h t ht)
  rwa [measureReal_restrict_apply_univ] at he

private theorem cauchy_time (F : Family m T z) (hq : p.ExistenceHypotheses q) (hT : 0 < T)
    {r : ℕ → ℕ} (hr : StrictMono r) {v : Lp (X p.Ω) 2 (time T)}
    (hw : ∀ g, Tendsto (fun k => ⟪(path_l2 F (r k)).toLp _, g⟫) atTop (𝓝 ⟪v, g⟫))
    {t : ℝ} (ht : t ∈ Icc 0 T) (u : X p.Ω) :
    CauchySeq (fun k => ⟪path (F.s (r k)) t, u⟫) := by
  refine Metric.cauchySeq_iff.2 fun ε he => ?_
  obtain ⟨δ, hd, hc⟩ := controlled F hq u (ε / 3) (by positivity)
  obtain ⟨D, hD, hp, hδ⟩ := near hT ht hd
  let d := (time T).real D
  let f (n : ℕ) (s : ℝ) := ⟪path (F.s (r n)) s, u⟫
  let I (n : ℕ) := ∫ s in D, f n s ∂time T
  let g := indicatorConstLp 2 hD (measure_lt_top (time T) D).ne u
  have hI : CauchySeq I := ((hw g).congr fun n => interval_test F (r n) u D hD).cauchySeq
  have hh : ∀ᶠ n in atTop, |I n - d * f n t| ≤ d * (ε / 3) := by
    filter_upwards [hr.tendsto_atTop.eventually hc] with n hn
    refine integral_close hD (((path_l2 F (r n)).integrable (by norm_num)).inner_const u) ?_
    intro s hs
    have h := hn t ht s (hδ s hs).1 (hδ s hs).2
    rwa [inner_sub_left] at h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hI (d * (ε / 3)) (mul_pos hp (by positivity))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hh
  refine ⟨max N M, fun i hi j hj => ?_⟩
  have h := hN i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj)
  have a := abs_le.1 (hM i (le_trans (le_max_right _ _) hi))
  have b := abs_le.1 (hM j (le_trans (le_max_right _ _) hj))
  rw [Real.dist_eq] at h
  change dist (f i t) (f j t) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;> linarith only [a.1, a.2, b.1, b.2,
    (abs_lt.1 h).1, (abs_lt.1 h).2]

/-- A bounded weakly continuous trajectory with the prescribed initial value and pointwise
weak convergence along a strictly increasing subsequence of grids on the closed interval. -/
structure Limit (F : Family m T z) where
  /-- Grid extraction. -/
  r : ℕ → ℕ
  /-- Strict increase of the extraction. -/
  mono : StrictMono r
  /-- State at each time, arbitrary outside the closed interval. -/
  u : ℝ → X p.Ω
  /-- Initial value. -/
  initial : u 0 = z
  /-- The uniform state bound persists at each time in the closed interval. -/
  bound : ∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 ≤ F.A
  /-- Weak continuity on the closed interval. -/
  continuous : ∀ w, ContinuousOn (fun t => ⟪u t, w⟫) (Icc 0 T)
  /-- Weak convergence at each time on the closed interval. -/
  weak : ∀ t ∈ Icc 0 T, ∀ w, Tendsto (fun k => ⟪path (F.s (r k)) t, w⟫) atTop (𝓝 ⟪u t, w⟫)

/-- Under the existence assumptions at positive final time a discrete family has a
subsequence converging weakly at every time to a bounded weakly continuous path. -/
theorem path_limit (F : Family m T z) (hq : p.ExistenceHypotheses q) (hT : 0 < T) :
    Nonempty (Limit F) := by
  classical
  obtain ⟨r, hr, v, -, hw⟩ := extract (fun n => (path_l2 F n).toLp _) (path_bound F)
  have point (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ x : X p.Ω, ‖x‖ ^ 2 ≤ F.A ∧
      ∀ w, Tendsto (fun k => ⟪path (F.s (r k)) t, w⟫) atTop (𝓝 ⟪x, w⟫) := by
    obtain ⟨ρ, hρ, x, hx, hp⟩ := extract (fun k => path (F.s (r k)) t)
      (K := F.A) (fun k => (F.bounds (r k)).1 _)
    refine ⟨x, hx, fun w => ?_⟩
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchy_time F hq hT hr hw ht w)
    exact (tendsto_nhds_unique (ha.comp hρ.tendsto_atTop) (hp w)) ▸ ha
  choose u hb he using fun t : Icc 0 T => point t t.property
  let f (t : ℝ) := if h : t ∈ Icc 0 T then u ⟨t, h⟩ else 0
  have hlim (t) (ht : t ∈ Icc 0 T) (w) :
      Tendsto (fun k => ⟪path (F.s (r k)) t, w⟫) atTop (𝓝 ⟪f t, w⟫) := by
    simpa only [f, ht, ↓reduceDIte] using he ⟨t, ht⟩ w
  refine ⟨⟨r, hr, f, ?_, ?_, ?_, hlim⟩⟩
  · have hl : Tendsto (fun k => path (F.s (r k)) 0) atTop (𝓝 z) := by
      simpa [path, Flow.index, Function.comp_def] using F.initial.comp hr.tendsto_atTop
    apply ext_inner_right ℝ
    intro w
    exact tendsto_nhds_unique (hlim _ ⟨le_rfl, hT.le⟩ w) (hl.inner tendsto_const_nhds)
  · intro t ht
    simpa only [f, ht, ↓reduceDIte] using hb ⟨t, ht⟩
  · intro w
    refine Metric.continuousOn_iff.2 fun t ht ε hε => ?_
    obtain ⟨δ, hd, hc⟩ := controlled F hq w (ε / 2) (half_pos hε)
    refine ⟨δ, hd, fun a ha h => ?_⟩
    rw [Real.dist_eq] at h ⊢
    refine lt_of_le_of_lt (le_of_tendsto ((hlim a ha w).sub (hlim t ht w)).abs ?_)
      (half_lt_self hε)
    filter_upwards [hr.tendsto_atTop.eventually hc] with n hn
    simpa only [inner_sub_left] using hn t ht a ha h

/-! ## Strong convergence of the grid states -/

/-- Integrate a scalar quantity that is constant on cells, up to a grid endpoint. -/
theorem time_sum (s : Flow m T) (f : ℕ → ℝ) (k : ℕ) :
    Integrable (fun t => f (s.slot t)) (time (k * s.τ)) ∧
      (∫ t, f (s.slot t) ∂time (k * s.τ)) = s.τ * ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [time]
  | succ k ih =>
    let a := (k : ℝ) * s.τ
    let b := ((k+1 : ℕ) : ℝ) * s.τ
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) s.pos.le
    have he : b - a = s.τ := by simp [a, b, add_mul]
    have hab : a ≤ b := sub_nonneg.1 (he.symm ▸ s.pos.le)
    have eq : time b = time a + volume.restrict (Ioc a b) := by
      unfold time
      rw [← Ioc_union_Ioc_eq_Ioc ha hab, Measure.restrict_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    have h : (fun t => f (s.slot t)) =ᵐ[volume.restrict (Ioc a b)] fun _ => f k :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => congrArg f (s.slot_on k ht)
    have hi := (integrableOn_const (μ := volume) (s := Ioc a b) (C := f k) (by simp)).congr h.symm
    rw [eq, integrable_add_measure, integral_add_measure ih.1 hi, integral_congr_ae h,
      setIntegral_const, Real.volume_real_Ioc, he, max_eq_left s.pos.le, smul_eq_mul,
      Finset.sum_range_succ, mul_add]
    exact ⟨⟨ih.1, hi⟩, congrArg (· + s.τ * f k) ih.2⟩

private theorem graph_time (F : Family m T z) (n : ℕ) :
    Integrable (fun t => ‖(F.s n).u ((F.s n).index t)‖ ^ 2) (time T) ∧
    (∫ t, ‖(F.s n).u ((F.s n).index t)‖ ^ 2 ∂time T) ≤ F.A := by
  let s := F.s n
  have h := time_sum s (fun i => ‖s.u (i+1)‖ ^ 2) s.N
  rw [s.grid] at h
  have e : (fun t => ‖s.u (s.index t)‖ ^ 2) =ᵐ[time T] fun t => ‖s.u (s.slot t + 1)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [s.next_index ht.1]
  refine ⟨h.1.congr e.symm, (integral_congr_ae e).trans_le (h.2.trans_le ?_)⟩
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) s.pos.le) (F.bounds n).2.2.2
  intro i _
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

namespace Limit

variable {F : Family m T z} (l : Limit F)

/-- Under the existence hypotheses the pairing with each state test converges uniformly on the
closed time interval along the extraction. -/
theorem uniform (hq : p.ExistenceHypotheses q) (w : X p.Ω) :
    TendstoUniformlyOn (fun n t => ⟪path (F.s (l.r n)) t, w⟫) (fun t => ⟪l.u t, w⟫)
      atTop (Icc 0 T) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε he x hx => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨δ, hd, h⟩ := controlled F hq w _ he'
  obtain ⟨r, hr, hc⟩ := Metric.continuousOn_iff.1 (l.continuous w) x hx _ he'
  refine ⟨ball x (min δ r) ∩ Icc 0 T, inter_mem (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds _ (lt_min hd hr))) self_mem_nhdsWithin, ?_⟩
  filter_upwards [l.mono.tendsto_atTop.eventually h, Metric.tendsto_nhds.1 (l.weak x hx w) _ he']
    with k hk h₁ t ht
  have hdist := lt_min_iff.1 (mem_ball.1 ht.1)
  have h₂ := hc t ht.2 hdist.2
  have h₃ := hk x hx t ht.2 (by simpa [Real.dist_eq] using hdist.1)
  rw [inner_sub_left] at h₃
  rw [Real.dist_eq] at h₁ h₂ ⊢
  rw [abs_lt]
  constructor <;> linarith only [(abs_lt.1 h₁).1, (abs_lt.1 h₁).2, (abs_lt.1 h₂).1,
    (abs_lt.1 h₂).2, (abs_le.1 h₃).1, (abs_le.1 h₃).2]

private theorem uniform_tests (hq : p.ExistenceHypotheses q) {S : Set (X p.Ω)} (hs : IsCompact S)
    {ε : ℝ} (he : 0 < ε) : ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T, ∀ w ∈ S,
      |⟪path (F.s (l.r i)) t - path (F.s (l.r j)) t, w⟫| ≤ ε := by
  obtain ⟨r, hr, hd⟩ := exists_pos_mul_lt (half_pos he) (2 * √F.A)
  obtain ⟨s, hf, hcov⟩ := Metric.totallyBounded_iff.1 hs.totallyBounded r hr
  have ht : ∀ᶠ n in atTop, ∀ w ∈ s, ∀ t ∈ Icc 0 T,
      dist ⟪l.u t, w⟫ ⟪path (F.s (l.r n)) t, w⟫ < ε / 4 :=
    hf.eventually_all.2 fun w _ =>
      Metric.tendstoUniformlyOn_iff.1 (l.uniform hq w) _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  refine ⟨N, fun i hi j hj t hT w hw => ?_⟩
  obtain ⟨v, hv, hr'⟩ := mem_iUnion₂.1 (hcov hw)
  let x := path (F.s (l.r i)) t
  let y := path (F.s (l.r j)) t
  have h₁ : |⟪l.u t, v⟫ - ⟪x, v⟫| < ε / 4 := hN i hi v hv t hT
  have h₂ : |⟪l.u t, v⟫ - ⟪y, v⟫| < ε / 4 := hN j hj v hv t hT
  have hx : ‖x‖ ≤ √F.A := Real.le_sqrt_of_sq_le ((F.bounds (l.r i)).1 _)
  have hy : ‖y‖ ≤ √F.A := Real.le_sqrt_of_sq_le ((F.bounds (l.r j)).1 _)
  have hxy : ‖x - y‖ ≤ 2 * √F.A := (norm_sub_le _ _).trans
    ((add_le_add hx hy).trans_eq (two_mul _).symm)
  have h3 := (abs_real_inner_le_norm (x - y) (w - v)).trans (mul_le_mul hxy
    ((dist_eq_norm w v).symm.trans_le (mem_ball.1 hr').le) (norm_nonneg _) (by positivity))
  rw [inner_sub_right, inner_sub_left x y v] at h3
  change |⟪x - y, w⟫| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [hd, (abs_lt.1 h₁).1, (abs_lt.1 h₁).2, (abs_lt.1 h₂).1,
    (abs_lt.1 h₂).2, (abs_le.1 h3).1, (abs_le.1 h3).2]

private theorem gap_estimate (hq : p.ExistenceHypotheses q) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      ‖path (F.s (l.r i)) t - path (F.s (l.r j)) t‖ ^ 2 ≤ ε *
        (1 + ‖(F.s (l.r i)).u ((F.s (l.r i)).index t)‖ ^ 2 +
          ‖(F.s (l.r j)).u ((F.s (l.r j)).index t)‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨C, hc, h⟩ := sampling m.dom
  obtain ⟨r, hr, hr'⟩ := exists_pos_mul_lt (half_pos he) C
  let d := min r 1
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hr one_pos, min_le_right _ _⟩
  have hc' : C * d ^ 2 ≤ ε / 2 := (mul_le_mul_of_nonneg_left
    (show d ^ 2 ≤ r from (by nlinarith [hd.1, hd.2, show d ≤ r from min_le_left _ _]))
    hc.le).trans hr'.le
  obtain ⟨S, hs, -, hh⟩ := h d hd
  let M := volume.real p.Ω + 4 * F.A
  obtain ⟨η, hη, hη'⟩ := exists_pos_mul_lt (half_pos he) (C * M)
  have aux (k : Fin 2) := l.uniform_tests hq
    (hs.image (coord p.Ω k).adjoint.continuous) hη
  choose N hN using aux
  refine ⟨max (N 0) (N 1), fun i hi j hj t ht => ?_⟩
  let u (n : ℕ) := (F.s (l.r n)).u ((F.s (l.r n)).index t)
  let x (n : ℕ) := path (F.s (l.r n)) t
  let v := u i - u j
  have ex : inclusion p.Ω v = x i - x j := map_sub _ _ _
  have rep (k : Fin 2) : coord p.Ω k (x i - x j) = value p.Ω (v k) := by
    rw [← ex]
    exact Lp.ext ((coord_ae k _).trans ((inclusion_ae v).mono fun _ h => h k))
  have hb (n) : ‖x n‖ ≤ √F.A := Real.le_sqrt_of_sq_le ((F.bounds (l.r n)).1 _)
  have hx : ‖x i - x j‖ ^ 2 ≤ 4 * F.A := by
    have hm := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (x i) (x j)).trans
      (add_le_add (hb i) (hb j))) 2
    nlinarith only [hm, Real.sq_sqrt F.pos.le]
  have hcomp (k : Fin 2) (hk : N k ≤ max (N 0) (N 1)) :
      ‖value p.Ω (v k)‖ ^ 2 ≤ C * (d ^ 2 * dirichlet (v k) + η * M) := by
    have htest (w) (hw : w ∈ S) : |⟪value p.Ω (v k), w⟫| ≤ η := by
      rw [← rep, ← ContinuousLinearMap.adjoint_inner_right]
      exact hN k i (hk.trans hi) j (hk.trans hj) t ht _ ⟨w, hw, rfl⟩
    refine (hh (v k) η hη.le htest).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ hη.le)) hc.le)
    let w := value p.Ω (v k)
    have hnorm : ‖w‖ ^ 2 ≤ 4 * F.A := by
      rw [norm_pair] at hx
      unfold w; rw [← rep]
      fin_cases k
      · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hx
      · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hx
    have hsq : (∫ x in p.Ω, w x ^ 2) = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [Real.inner_apply, sq]
    have hi : IntegrableOn (fun x => 1 + w x ^ 2) p.Ω :=
      (integrable_const _).add (Lp.memLp w).integrable_sq
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi ?_).trans ?_
    · filter_upwards with a
      change |w a| ≤ 1 + w a ^ 2
      nlinarith [sq_abs (w a), sq_nonneg (|w a| - 1)]
    · rw [integral_add (integrable_const _) (Lp.memLp w).integrable_sq, hsq,
        setIntegral_const, smul_eq_mul, mul_one]
      exact add_le_add le_rfl hnorm
  have hg : 0 ≤ dissGrad v := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv : dissGrad v ≤ 2 * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) := by
    have hle : dissGrad v ≤ ‖v‖ ^ 2 := (le_add_of_nonneg_left (sq_nonneg _)).trans_eq
      (norm_fields v).symm
    have hsub := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i) (u j)) 2
    unfold v at hle
    linarith only [hle, hsub, sq_nonneg (‖u i‖ - ‖u j‖)]
  change ‖x i - x j‖ ^ 2 ≤ ε * (1 + ‖u i‖ ^ 2 + ‖u j‖ ^ 2)
  rw [norm_pair, rep 0, rep 1]
  have h₁ := mul_le_mul_of_nonneg_right hc' hg
  have h₂ := mul_le_mul_of_nonneg_left hv he.le
  unfold dissGrad at h₁ h₂
  linarith only [hcomp 0 (le_max_left _ _), hcomp 1 (le_max_right _ _), hη', h₁, h₂]

private theorem cauchy (hq : p.ExistenceHypotheses q) :
    CauchySeq (fun k => (path_l2 F (l.r k)).toLp _) := by
  refine Metric.cauchySeq_iff.2 fun ε he => ?_
  obtain ⟨δ, hd, hδ⟩ := exists_pos_mul_lt (sq_pos_of_pos he) ((time T).real univ + F.A + F.A)
  obtain ⟨N, hN⟩ := l.gap_estimate hq hd
  refine ⟨N, fun i hi j hj => ?_⟩
  let x (n) := (path_l2 F (l.r n)).toLp _
  let G (n) (t) := ‖(F.s (l.r n)).u ((F.s (l.r n)).index t)‖ ^ 2
  have hint (n) : Integrable (G n) (time T) := (graph_time F (l.r n)).1
  have hsum : Integrable (fun t => 1 + G i t) (time T) := (integrable_const _).add (hint i)
  have hsum' : Integrable (fun t => 1 + G i t + G j t) (time T) := hsum.add (hint j)
  have hnorm : ‖x i - x j‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hbound : ∀ᵐ t ∂time T, ⟪(x i - x j) t, (x i - x j) t⟫ ≤ δ * (1 + G i t + G j t) := by
      filter_upwards [Lp.coeFn_sub (x i) (x j), (path_l2 F (l.r i)).coeFn_toLp,
        (path_l2 F (l.r j)).coeFn_toLp, ae_restrict_mem measurableSet_Ioc] with t ht h₁ h₂ h₃
      rw [real_inner_self_eq_norm_sq, ht, Pi.sub_apply, show x i t = _ from h₁,
        show x j t = _ from h₂]
      exact hN i hi j hj t (Ioc_subset_Icc_self h₃)
    refine lt_of_le_of_lt (integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
      (hsum'.const_mul δ) hbound) ?_
    rw [integral_const_mul, integral_add hsum (hint j), integral_add (integrable_const _) (hint i),
      integral_const, smul_eq_mul, mul_one, mul_comm δ]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl ?_) ?_)
      hd.le) hδ
    · exact (graph_time F _).2
    · exact (graph_time F _).2
  rw [dist_eq_norm]
  exact lt_of_not_ge fun h => hnorm.not_ge (pow_le_pow_left₀ he.le h 2)

/-- Under the existence hypotheses the weakly continuous limit is square-integrable in time and
the integral of the squared state error of the selected right-endpoint paths tends to zero. -/
theorem strong (hq : p.ExistenceHypotheses q) :
    MemLp l.u 2 (time T) ∧ Tendsto (fun k =>
      ∫ t, ‖path (F.s (l.r k)) t - l.u t‖ ^ 2 ∂time T) atTop (𝓝 0) := by
  let x (k) := (path_l2 F (l.r k)).toLp _
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (l.cauchy hq)
  obtain ⟨ρ, hρ, h⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' x u).1 hu)).exists_seq_tendsto_ae
  have hrep (k) : ⇑(x k) =ᵐ[time T] path (F.s (l.r k)) := (path_l2 _ _).coeFn_toLp
  have he : ⇑u =ᵐ[time T] l.u := by
    filter_upwards [h, ae_all_iff.2 hrep, ae_restrict_mem measurableSet_Ioc] with t ht hr ht'
    apply ext_inner_right ℝ
    intro w
    have hw := l.weak t (Ioc_subset_Icc_self ht') w
    refine tendsto_nhds_unique (ht.inner tendsto_const_nhds) ((hw.comp hρ.tendsto_atTop).congr ?_)
    intro n
    change ⟪path (F.s (l.r (ρ n))) t, w⟫ = ⟪x (ρ n) t, w⟫
    rw [hr]
  refine ⟨(Lp.memLp u).ae_eq he, ?_⟩
  have hs := (tendsto_iff_norm_sub_tendsto_zero.1 hu).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hs
  refine hs.congr fun k => ?_
  change ‖x k - u‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (x k) u, hrep k, he] with t ht hx hy
  rw [real_inner_self_eq_norm_sq, ht, Pi.sub_apply, hx, hy]

end Limit

/-! ## Scalar cylinder representatives -/

variable {Ω : Set (E 3)}

/-- A square-integrable scalar field on the time-space cylinder. -/
abbrev Q (Ω : Set (E 3)) (T : ℝ) := Lp ℝ 2 (cylinder Ω T)

/-- A square-integrable time path of spatial scalar `L²` classes. -/
abbrev Curves (Ω : Set (E 3)) (T : ℝ) := Lp (H Ω) 2 (time T)

/-- A cylinder field and a path of spatial classes agree on almost every slice. -/
def Slices (u : Curves Ω T) (f : Q Ω T) : Prop :=
  ∀ᵐ t ∂time T, ⇑(u t) =ᵐ[volume.restrict Ω] fun x => f (t, x)

private theorem slices_exists (f : Q Ω T) : ∃ u : Curves Ω T, Slices u f := by
  classical
  have hf : Integrable (fun w => f w ^ 2) ((time T).prod (volume.restrict Ω)) :=
    (Lp.memLp f).integrable_sq
  obtain ⟨N, hs, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.1 hf.prod_right_ae)
  let g := (Prod.fst ⁻¹' Nᶜ).indicator (⇑f)
  have hg : StronglyMeasurable g :=
    (Lp.stronglyMeasurable f).indicator (hm.compl.preimage measurable_fst)
  have hl (t : ℝ) : MemLp (fun x => g (t, x)) 2 (volume.restrict Ω) := by
    by_cases h : t ∈ N
    · simp [g, h]
    have hi : Integrable (fun x => f (t, x) ^ 2) (volume.restrict Ω) :=
      by_contra fun e => h (hs e)
    have hm' := hg.comp_measurable (measurable_const (a := t) |>.prodMk measurable_id)
    refine (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).2 ?_
    simpa [g, h, Function.comp_def] using hi
  let u (t : ℝ) := (hl t).toLp _
  have hu (t) : ⇑(u t) =ᵐ[volume.restrict Ω] fun x => g (t, x) := (hl t).coeFn_toLp
  have he : ∀ᵐ t ∂time T, ⇑(u t) =ᵐ[volume.restrict Ω] fun x => f (t, x) := by
    have hN : ∀ᵐ t ∂time T, t ∉ N := ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hn)
    filter_upwards [hN] with t ht
    simpa [g, ht] using hu t
  have hd (v : H Ω) : Measurable fun t => dist (u t) v := by
    let G (w : ℝ × E 3) := (g w - v w.2) ^ 2
    have hG : StronglyMeasurable G := ((hg.sub ((Lp.stronglyMeasurable v).comp_measurable
      measurable_snd)).measurable.pow_const 2).stronglyMeasurable
    have eq : (fun t => dist (u t) v) = fun t => √(∫ x in Ω, G (t, x)) := by
      funext t
      have e : ⇑(u t - v) =ᵐ[volume.restrict Ω] fun x => g (t, x) - v x :=
        (Lp.coeFn_sub _ _).trans ((hu t).sub (Filter.EventuallyEq.refl _ _))
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (u t - v)), ← real_inner_self_eq_norm_sq,
        pairing e e]
      simp only [G, sq]
    rw [eq]; exact hG.integral_prod_right'.measurable.sqrt
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hm' : StronglyMeasurable u := by
    let B := {s : Set (H Ω) | ∃ v r, s = ball v r}
    have hb : TopologicalSpace.IsTopologicalBasis B := by
      apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      · rintro _ ⟨v, r, rfl⟩; exact isOpen_ball
      · intro v s hv ho
        obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 ho _ hv
        exact ⟨ball v r, ⟨v, r, rfl⟩, mem_ball_self hr, h⟩
    let _ : MeasurableSpace (H Ω) := borel (H Ω)
    have : BorelSpace (H Ω) := ⟨rfl⟩
    apply Measurable.stronglyMeasurable
    change @Measurable _ _ _ (borel (H Ω)) u
    rw [hb.borel_eq_generateFrom]
    apply measurable_generateFrom
    rintro _ ⟨v, r, rfl⟩
    exact measurableSet_lt (hd v) measurable_const
  have hi : MemLp u 2 (time T) := by
    refine (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).2
      (hf.integral_prod_left.congr ?_)
    filter_upwards [he] with t ht
    rw [← real_inner_self_eq_norm_sq, pairing ht ht]; simp only [sq]
  refine ⟨hi.toLp _, ?_⟩
  filter_upwards [hi.coeFn_toLp, he] with t ht ht'
  rw [ht]; exact ht'

private theorem slices_unique {u v : Curves Ω T} {f : Q Ω T} (hu : Slices u f) (hv : Slices v f) :
    u = v := by
  apply Lp.ext
  filter_upwards [hu, hv] with t ht ht'
  exact Lp.ext (ht.trans ht'.symm)

private theorem slices_norm {u : Curves Ω T} {f : Q Ω T} (h : Slices u f) : ‖u‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  have hi : Integrable (fun w => ⟪f w, f w⟫) ((time T).prod (volume.restrict Ω)) :=
    L2.integrable_inner (𝕜 := ℝ) f f
  refine Eq.trans ?_ (integral_prod _ hi).symm
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [pairing ht ht]; simp only [Real.inner_apply]

private theorem slice_map (Ω : Set (E 3)) (T : ℝ) :
    ∃ L : Q Ω T →ₗᵢ[ℝ] Curves Ω T, ∀ f, Slices (L f) f := by
  choose L hL using fun f : Q Ω T => slices_exists f
  refine ⟨{ toFun := L, map_add' := ?_, map_smul' := ?_, norm_map' := fun f =>
    slices_norm (hL f) }, hL⟩
  · intro f g
    apply slices_unique (hL (f + g))
    filter_upwards [hL f, hL g, Lp.coeFn_add (L f) (L g),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)] with t hf hg ht he
    rw [ht, Pi.add_apply]
    exact ((Lp.coeFn_add _ _).trans (hf.add hg)).trans (Filter.EventuallyEq.symm he)
  · intro a f
    apply slices_unique (hL (a • f))
    filter_upwards [hL f, Lp.coeFn_smul a (L f), Measure.ae_ae_of_ae_prod
      (Lp.coeFn_smul a f)] with t hf ht he
    change ⇑((a • L f) t) =ᵐ[volume.restrict Ω] _
    rw [ht, Pi.smul_apply]
    filter_upwards [Lp.coeFn_smul a (L f t), hf, he] with x hx hy hz
    rw [hx, hz, Pi.smul_apply, Pi.smul_apply, hy]

set_option maxHeartbeats 450000 in
-- The density induction compares two nested levels of scalar representatives.
/-- Spatial sections give a real linear isometric equivalence between cylinder `L²`
and the time `L²` space of spatial `L²` classes. Section equality holds for almost
every time and almost every spatial point at such times. -/
theorem fubini (Ω : Set (E 3)) (T : ℝ) :
    ∃ L : Q Ω T ≃ₗᵢ[ℝ] Curves Ω T, ∀ f, Slices (L f) f := by
  obtain ⟨L, hL⟩ := slice_map Ω T
  have hs : Function.Surjective L := by
    refine Lp.induction (by norm_num : (2 : ENNReal) ≠ ⊤) (fun u : Curves Ω T => u ∈ range L)
      ?_ ?_ L.isometry.isClosedEmbedding.isClosed_range
    · intro v D hD hμ
      rw [Lp.simpleFunc.coe_indicatorConst]
      let g := (Prod.fst ⁻¹' D).indicator (fun w : ℝ × E 3 => v w.2)
      have hg : MemLp g 2 (cylinder Ω T) := ((Lp.memLp v).comp_snd (time T)).indicator
        (hD.preimage measurable_fst).nullMeasurableSet
      refine ⟨hg.toLp _, slices_unique (hL _) ?_⟩
      filter_upwards [indicatorConstLp_coeFn (hs := hD) (hμs := hμ.ne) (p := 2) (c := v),
        Measure.ae_ae_of_ae_prod hg.coeFn_toLp] with t ht he
      rw [ht]
      by_cases h : t ∈ D
      · simpa [g, h] using Filter.EventuallyEq.symm he
      · simp only [indicator_of_notMem h]
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω), he] with x hx hy
        exact hx.trans (by simp [hy, g, h])
    · rintro f g hf hg - ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨u + v, by rw [map_add, hu, hv]⟩
  exact ⟨LinearIsometryEquiv.ofSurjective L hs, hL⟩

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Compactness

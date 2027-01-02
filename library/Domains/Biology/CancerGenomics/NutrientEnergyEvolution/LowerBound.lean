/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Compactness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limits of the discrete state, potentials, and dissipation

The state converges strongly in the space of square-integrable paths. The graph bound
supplies the missing derivatives. The inverse of the local supporting field then identifies
the weak limit of the potentials without a square-integrable initial potential.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.LowerBound

open MeasureTheory Set Topology Filter Neumann Kernel Step Compactness
open Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Uniform
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {p : Params} {m : Model p} {q T : ℝ} {z : X p.Ω} {F : Family m T z}

/-- Square-integrable paths with values in a normed additive commutative group. -/
abbrev Paths (G : Type) [NormedAddCommGroup G] (T : ℝ) := Lp G 2 (time T)

section Hilbert

variable {G : Type} [NormedAddCommGroup G]

/-- The time path taking value `f i` on cell `i` belongs to `L²`. -/
theorem cells_mem (s : Flow m T) (f : ℕ → G) : MemLp (fun t => f (s.slot t)) 2 (time T) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hs : StronglyMeasurable f := stronglyMeasurable_iff_measurable_separable.2
    ⟨measurable_of_countable _, (countable_range _).isSeparable⟩
  have hj : Measurable s.index := (measurable_id.div_const s.τ).nat_ceil
  have hk : Measurable s.slot := (measurable_of_countable (fun i : ℕ => i - 1)).comp hj
  have hi := (time_sum s (fun i => ‖f i‖ ^ 2) s.N).1
  rw [s.grid] at hi
  exact (memLp_two_iff_integrable_sq_norm (hs.comp_measurable hk).aestronglyMeasurable).2 hi

/-- The `L²` class of the path taking the value `f i` on cell `i`. -/
def cells (s : Flow m T) (f : ℕ → G) : Paths G T := (cells_mem s f).toLp _

/-- On almost every time slice the cell path takes its prescribed value. -/
theorem cells_ae (s : Flow m T) (f : ℕ → G) :
    ⇑(cells s f) =ᵐ[time T] fun t => f (s.slot t) := (cells_mem s f).coeFn_toLp

variable {B : Type} [InnerProductSpace ℝ G] [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- For values in a real inner product space the squared norm of the cell path equals the step
size times the sum of squared norms over the grid. -/
theorem cells_norm (s : Flow m T) (f : ℕ → G) :
    ‖cells s f‖ ^ 2 = s.τ * ∑ i ∈ Finset.range s.N, ‖f i‖ ^ 2 := by
  have h := (time_sum s (fun i => ‖f i‖ ^ 2) s.N).2
  rw [s.grid] at h
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← h]
  apply integral_congr_ae
  filter_upwards [cells_ae s f] with t ht
  rw [real_inner_self_eq_norm_sq, ht]

private theorem weak_image [CompleteSpace G] [CompleteSpace B] {u : ℕ → G} {x : G}
    (h : ∀ w, Tendsto (fun k => ⟪u k, w⟫) atTop (𝓝 ⟪x, w⟫)) (L : G →L[ℝ] B) (v : B) :
    Tendsto (fun k => ⟪L (u k), v⟫) atTop (𝓝 ⟪L x, v⟫) := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using h (L.adjoint v)

end Hilbert

/-- State on the new side of each cell, as a time path in the state space. -/
def current (s : Flow m T) := cells s fun i => s.x (i + 1)

/-- Discrete potential path, including both fields and their gradients. -/
def potential (s : Flow m T) := cells s s.y

private theorem graph_bounds (F : Family m T z) (n : ℕ) :
    ‖cells (F.s n) (fun i => (F.s n).u (i+1))‖ ^ 2 ≤ F.A ∧
    ‖potential (F.s n)‖ ^ 2 ≤ F.A ∧
    ‖current (F.s n) - cells (F.s n) (F.s n).x‖ ^ 2 ≤ (F.s n).τ * F.A := by
  let s := F.s n
  have e : current s - cells s s.x = cells s (fun i => s.x (i+1) - s.x i) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (current s) (cells s s.x), cells_ae s s.x,
      cells_ae s (fun i => s.x (i+1)), cells_ae s (fun i => s.x (i+1) - s.x i)] with t ht ha hb hc
    rw [ht, Pi.sub_apply, ha, current, hb, hc]
  rw [e, potential, cells_norm, cells_norm, cells_norm]
  have h := (F.bounds n).2.2.2
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_left (F.bounds n).2.1 s.pos.le⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) s.pos.le) h
    intro i _
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) s.pos.le) h
    intro i _
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem paths_strong (l : Limit F) (hq : p.ExistenceHypotheses q)
    (x : Paths (X p.Ω) T) (hx : ⇑x =ᵐ[time T] l.u) :
    Tendsto (fun n => current (F.s (l.r n))) atTop (𝓝 x) ∧
    Tendsto (fun n => cells (F.s (l.r n)) (F.s (l.r n)).x) atTop (𝓝 x) := by
  let s (n) := F.s (l.r n)
  have hn : Tendsto (fun n => current (s n)) atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht := (l.strong hq).2.sqrt
    rw [Real.sqrt_zero] at ht
    refine ht.congr fun n => ?_
    rw [← Real.sqrt_sq (norm_nonneg (current (s n) - x)), ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [hx, Lp.coeFn_sub (current (s n)) x,
      cells_ae (s n) (fun i => (s n).x (i + 1)), ae_restrict_mem measurableSet_Ioc]
      with t h₁ h₂ h₃ h₄
    rw [real_inner_self_eq_norm_sq, h₂, Pi.sub_apply, current, h₁, h₃, (s n).next_index h₄.1]
    rfl
  have hd : Tendsto (fun n => current (s n) - cells (s n) (s n).x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have ht := ((F.mesh.comp l.mono.tendsto_atTop).mul_const F.A).sqrt
    rw [zero_mul, Real.sqrt_zero] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le
      (graph_bounds F (l.r n)).2.2) ht
  refine ⟨hn, ?_⟩
  simpa only [sub_zero, sub_sub_cancel] using hn.sub hd

set_option maxHeartbeats 570000 in
-- The path and pointwise representatives involve two nested quotient spaces.
private theorem identify (s : ℕ → Flow m T) {x : Paths (X p.Ω) T} {y : Paths (Fields p.Ω) T}
    (hn : Tendsto (fun n => current (s n)) atTop (𝓝 x))
    (ho : Tendsto (fun n => cells (s n) (s n).x) atTop (𝓝 x))
    {K : ℝ} (hk : ∀ n, ‖potential (s n)‖ ≤ K)
    (hw : ∀ w, Tendsto (fun n => ⟪potential (s n), w⟫) atTop (𝓝 ⟪y, w⟫)) :
    ∀ᵐ t ∂time T, Split.Represents m.D (coeff p) (x t) (m.L (x t) + inclusion p.Ω (y t)) := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  let J := (inclusion p.Ω).compLpL 2 (time T)
  let L := m.L.compLpL 2 (time T)
  let d (n) := current (s n) - cells (s n) (s n).x
  let b (n) := L (cells (s n) (s n).x) - ‖m.L‖ • d n
  let w (n) := b n + J (potential (s n))
  have hd : Tendsto b atTop (𝓝 (L x)) := by
    simpa only [b, d, Function.comp_apply, sub_self, smul_zero, sub_zero] using
      (L.continuous.continuousAt.tendsto.comp ho).sub ((hn.sub ho).const_smul ‖m.L‖)
  obtain ⟨M, hM⟩ := hd.norm.bddAbove_range
  have hw' (n) : ‖w n‖ ≤ M + ‖J‖ * K :=
    (norm_add_le _ _).trans (add_le_add (hM ⟨n, rfl⟩) ((J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hk n) (norm_nonneg _))))
  have ht (v) : Tendsto (fun n => ⟪w n, v⟫) atTop (𝓝 ⟪L x + J y, v⟫) := by
    simp only [w, inner_add_left]
    exact (hd.inner tendsto_const_nhds).add (weak_image hw J v)
  have he (n) : ∀ᵐ t ∂time T, Split.Represents m.D (coeff p) (current (s n) t) (w n t) := by
    let a := s n
    let o := cells a a.x
    filter_upwards [Lp.coeFn_add (b n) (J (potential a)),
      Lp.coeFn_sub (L o) (‖m.L‖ • d n), Lp.coeFn_smul ‖m.L‖ (d n),
      Lp.coeFn_sub (current a) o, m.L.coeFn_compLpL o,
      (inclusion p.Ω).coeFn_compLpL (potential a), cells_ae a a.x,
      cells_ae a (fun i => a.x (i+1)), cells_ae a a.y] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    change d n t = current a t - o t at h₄
    change b n t = L o t - (‖m.L‖ • d n) t at h₂
    change J (potential a) t = inclusion p.Ω (potential a t) at h₆
    change L o t = m.L (o t) at h₅
    change w n t = b n t + J (potential a) t at h₁
    change o t = a.x (a.slot t) at h₇
    change current a t = a.x (a.slot t + 1) at h₈
    change potential a t = a.y (a.slot t) at h₉
    change Split.Represents m.D (coeff p) (current a t) (w n t)
    simp only [h₁, h₂, h₃, Pi.smul_apply, h₄, h₅, h₆, h₇, h₈, h₉]
    exact (a.step (a.slot t)).potential
  have h := Split.closed_graph m.D m.coeff_meas he hn hw' ht
  filter_upwards [h, Lp.coeFn_add (L x) (J y), m.L.coeFn_compLpL x,
    (inclusion p.Ω).coeFn_compLpL y] with t h₁ h₂ h₃ h₄
  change L x t = m.L (x t) at h₃
  change J y t = inclusion p.Ω (y t) at h₄
  simpa only [h₂, Pi.add_apply, h₃, h₄] using h₁

/-- A subsequence of the weak path limit, with graph-valued state and potential paths. -/
structure Evolution (F : Family m T z) extends Limit F where
  /-- Graph-valued representative of the state. -/
  Z : Paths (Fields p.Ω) T
  /-- Weak limit of the graph-valued potentials. -/
  Y : Paths (Fields p.Ω) T
  /-- Identification with the weakly continuous representative. -/
  state : ∀ᵐ t ∂time T, inclusion p.Ω (Z t) = u t
  /-- The nonlinear potential relation on almost every slice. -/
  local_field : ∀ᵐ t ∂time T, Split.Represents m.D (coeff p) (u t) (m.L (u t) + inclusion p.Ω (Y t))
  /-- Weak convergence of the potentials on paths. -/
  weak_field : ∀ w, Tendsto (fun k => ⟪potential (F.s (r k)), w⟫) atTop (𝓝 ⟪Y, w⟫)

/-- Under the existence assumptions and at positive final time, a family has a limit
whose potentials satisfy the original supporting-field equation almost everywhere. -/
theorem evolution (F : Family m T z) (hq : p.ExistenceHypotheses q) (hT : 0 < T) :
    Nonempty (Evolution F) := by
  obtain ⟨l⟩ := path_limit F hq hT
  let s (n) := F.s (l.r n)
  let f (n) := cells (s n) fun i => (s n).u (i+1)
  obtain ⟨r, hr, Z, -, hZ⟩ := extract f (K := F.A) (fun n => (graph_bounds F (l.r n)).1)
  obtain ⟨ρ, hρ, Y, -, hY⟩ := extract (fun n => potential (s (r n))) (K := F.A)
    (fun n => (graph_bounds F (l.r (r n))).2.1)
  let j := (inclusion p.Ω).compLpL 2 (time T)
  let x := (l.strong hq).1.toLp _
  have hx : ⇑x =ᵐ[time T] l.u := (l.strong hq).1.coeFn_toLp
  obtain ⟨hn, ho⟩ := paths_strong l hq x hx
  have e : j Z = x := by
    apply ext_inner_right ℝ
    intro v
    have he (n) : j (f n) = current (s n) := by rfl
    have hw := weak_image hZ j v
    simp only [he] at hw
    exact tendsto_nhds_unique hw ((hn.comp hr.tendsto_atTop).inner tendsto_const_nhds)
  let θ := r ∘ ρ
  have hθ := (hr.comp hρ).tendsto_atTop
  let l' : Limit F := { l with
    r := l.r ∘ θ
    mono := l.mono.comp (hr.comp hρ)
    weak := fun t ht w => (l.weak t ht w).comp hθ }
  refine ⟨⟨l', Z, Y, ?_, ?_, hY⟩⟩
  · filter_upwards [(inclusion p.Ω).coeFn_compLpL Z, hx] with t ht hu
    exact ht.symm.trans ((congrArg (fun v : Paths (X p.Ω) T => v t) e).trans hu)
  · have hi := identify (fun n => s (θ n)) (hn.comp hθ) (ho.comp hθ)
      (fun n => Real.le_sqrt_of_sq_le (graph_bounds F (l.r (θ n))).2.1) hY
    filter_upwards [hi, hx] with t ht hu
    rwa [hu] at ht

/-! ## Spatial projections of paths -/

variable {Ω : Set (E 3)}

/-- Linear isometry from time paths of spatial scalar classes to cylinder classes. -/
def flatten (Ω : Set (E 3)) (T : ℝ) : Curves Ω T ≃ₗᵢ[ℝ] Q Ω T := (fubini Ω T).choose.symm

/-- A scalar projection of a time path, represented on the cylinder. -/
def project {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G →L[ℝ] H Ω) :
    Paths G T →L[ℝ] Q Ω T :=
  (flatten Ω T).toContinuousLinearEquiv.toContinuousLinearMap.comp (L.compLpL 2 (time T))

/-- Spatial representatives of the projection agree almost everywhere on almost every slice. -/
theorem project_ae {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G →L[ℝ] H Ω)
    (x : Paths G T) :
    ∀ᵐ t ∂time T, ⇑(L (x t)) =ᵐ[volume.restrict Ω] fun a => project L x (t, a) := by
  let e := (fubini Ω T).choose
  let v := L.compLpL 2 (time T) x
  have h : Slices (e (e.symm v)) (e.symm v) := (fubini Ω T).choose_spec _
  rw [e.apply_symm_apply] at h
  filter_upwards [h, L.coeFn_compLpL x] with t ht he
  rw [← he]
  exact ht

/-- Two almost everywhere strongly measurable fields on the cylinder that agree on almost
all slices agree for the product measure. -/
theorem from_slices {f g : ℝ × E 3 → ℝ} (hf : AEStronglyMeasurable f (cylinder Ω T))
    (hg : AEStronglyMeasurable g (cylinder Ω T))
    (h : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict Ω, f (t, x) = g (t, x)) : f =ᵐ[cylinder Ω T] g := by
  have h' : hf.mk f =ᵐ[(time T).prod (volume.restrict Ω)] hg.mk g := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk, Measure.ae_ae_of_ae_prod hg.ae_eq_mk, h]
      with t ht ht' he
    filter_upwards [ht, ht', he] with x hx hx' h₁
    exact hx.symm.trans (h₁.trans hx')
  exact hf.ae_eq_mk.trans (h'.trans hg.ae_eq_mk.symm)

/-- For a continuous linear projection from a real inner product space to spatial `L²`,
measurable representatives of the cell values give the projected path almost everywhere on the
cylinder. -/
theorem project_cells {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : G →L[ℝ] H p.Ω) (s : Flow m T) (f : ℕ → G) {g : ℕ → E 3 → ℝ}
    (hg : ∀ i, Measurable (g i)) (he : ∀ i, ⇑(L (f i)) =ᵐ[volume.restrict p.Ω] g i) :
    ⇑(project L (cells s f)) =ᵐ[cylinder p.Ω T] s.sample g := by
  refine from_slices (Lp.aestronglyMeasurable _) (s.sample_measurable hg).aestronglyMeasurable ?_
  filter_upwards [project_ae L (cells s f), cells_ae s f] with t ht hu
  rw [hu] at ht
  exact ht.symm.trans (he (s.slot t))

/-- Spatial convolution of an almost everywhere strongly measurable field is almost
everywhere strongly measurable on the cylinder under the kernel hypotheses. -/
theorem conv_meas (hk : p.KernelHypotheses) {u : ℝ → E 3 → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u) (cylinder p.Ω T)) :
    AEStronglyMeasurable (fun w => p.kernelConv (u w.1) w.2) (cylinder p.Ω T) := by
  have hj := hk.locallyIntegrable.aestronglyMeasurable
  let G (z : (ℝ × E 3) × E 3) := hj.mk p.J (z.2 - z.1.2) * hu.mk (Function.uncurry u) (z.1.1, z.2)
  have hm : StronglyMeasurable G := (hj.stronglyMeasurable_mk.comp_measurable
    (measurable_snd.sub (measurable_snd.comp measurable_fst))).mul
    (hu.stronglyMeasurable_mk.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  refine (hm.integral_prod_right' (ν := volume.restrict p.Ω)).aestronglyMeasurable.congr ?_
  have he := Measure.ae_ae_of_ae_prod hu.ae_eq_mk
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with w hw
  apply integral_congr_ae
  have hx := (measurePreserving_sub_right volume w.2).quasiMeasurePreserving.ae_eq_comp hj.ae_eq_mk
  filter_upwards [ae_restrict_of_ae hx, hw] with y hy hu'
  change p.J (y - w.2) = hj.mk p.J (y - w.2) at hy
  unfold G
  rw [← hy, ← hu', ← neg_sub w.2 y, hk.symm]; rfl

/-- Scalar component of the graph pair. -/
def field (Ω : Set (E 3)) (j : Fin 2) : Fields Ω →L[ℝ] H Ω :=
  (value Ω).comp (PiLp.proj 2 _ j)

/-- Scalar derivative of a component of the graph pair. -/
def derivative (Ω : Set (E 3)) (j : Fin 2) (i : Fin 3) : Fields Ω →L[ℝ] H Ω :=
  (grad Ω i).comp (PiLp.proj 2 _ j)

/-- An almost everywhere strongly measurable scalar field agreeing with a graph component
almost everywhere in space at almost every time belongs to `L²` in time with square-integrable
weak spatial derivatives given by the projected gradients. -/
theorem graph_mem (x : Paths (Fields Ω) T) (j : Fin 2) {u : ℝ → E 3 → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u) (cylinder Ω T))
    (he : ∀ᵐ t ∂time T, ⇑(field Ω j (x t)) =ᵐ[volume.restrict Ω] u t) :
    IsL2H1 Ω T u (fun i t a => project (derivative Ω j i) x (t, a)) := by
  have hq := project_ae (field Ω j) x
  have e : ⇑(project (field Ω j) x) =ᵐ[cylinder Ω T] Function.uncurry u := by
    refine from_slices (Lp.aestronglyMeasurable _) hu ?_
    filter_upwards [hq, he] with t ht ht'
    exact ht.symm.trans ht'
  simp only [IsL2H1, ← cylinder_eq, restrict_Ioo_eq_restrict_Ioc]
  have hder (i) : MemLp (fun w => project (derivative Ω j i) x w) 2 (cylinder Ω T) := Lp.memLp _
  refine ⟨(Lp.memLp (project (field Ω j) x)).ae_eq e, hder, ?_⟩
  filter_upwards [he, ae_all_iff.2 (fun i => project_ae (derivative Ω j i) x)] with t ht hd
  exact (Neumann.mem_iff (w := (x t j).val) (u := u t)
    (Du := fun i a => project (derivative Ω j i) x (t, a)) ht hd).1 (x t j).property

/-! ## Representatives at all times and the potential equations -/

/-- For the model data, the supporting-field equation and representatives of the state
components identify the two graph values almost everywhere as the chemical potential and
shifted nutrient. -/
theorem potentials_ae {x : X p.Ω} {v : Fields p.Ω} {f g : E 3 → ℝ}
    (hf : ⇑(coord p.Ω 0 x) =ᵐ[volume.restrict p.Ω] f)
    (hg : ⇑(coord p.Ω 1 x) =ᵐ[volume.restrict p.Ω] g)
    (hw : Split.Represents m.D (coeff p) x (m.L x + inclusion p.Ω v)) :
    ⇑(field p.Ω 0 v) =ᵐ[volume.restrict p.Ω] p.chemicalPotential f g ∧
    ⇑(field p.Ω 1 v) =ᵐ[volume.restrict p.Ω] fun a => g a + p.χ * (1 - f a) := by
  have a : ∀ᵐ y ∂volume.restrict p.Ω, value p.Ω (v 0) y = p.chemicalPotential f g y ∧
      value p.Ω (v 1) y = g y + p.χ * (1 - f y) := by
    filter_upwards [hw, m.local_eq, (coord_ae 0 x).symm.trans hf, (coord_ae 1 x).symm.trans hg,
      m.L_ae x hf, Lp.coeFn_add (m.L x) (inclusion p.Ω v), inclusion_ae v]
      with y hy hloc h₀ h₁ hl he hv
    rw [he, Pi.add_apply, coeff, (hloc (x y)).2] at hy
    have h := congrArg (fun u : Split.Pair => u 0) hy
    have k := congrArg (fun u : Split.Pair => u 1) hy
    change x y 0 = f y at h₀
    change x y 1 = g y at h₁
    simp [Split.potentials, hl.1, hl.2, h₀, h₁, hv] at h k
    unfold Params.chemicalPotential
    constructor <;> linarith only [h, k]
  exact ⟨a.mono fun _ h => h.1, a.mono fun _ h => h.2⟩

set_option maxHeartbeats 580000 in
-- Identify the graph elements by their spatial classes before differentiating.
private theorem affine_grad (hΩ : IsBoundedC2Domain Ω) {u v w : V Ω} {c : ℝ}
    (h : ⇑(value Ω w) =ᵐ[volume.restrict Ω] fun a => value Ω v a + c * (1 - value Ω u a))
    (i : Fin 3) : grad Ω i w = grad Ω i v - c • grad Ω i u := by
  let hc := isL2WeakGradientOn_const hΩ.2.1.measure_lt_top.ne 1
  let b := bundle hc
  have hb : ⇑(value Ω b) =ᵐ[volume.restrict Ω] fun _ => 1 := hc.1.coeFn_toLp
  have hz : grad Ω i b = 0 := Lp.ext ((hc.2 i).1.coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 _).symm)
  have hw : w = v + c • (b - u) := by
    apply value_injective (domain hΩ).1
    rw [map_add, map_smul, map_sub]
    apply Lp.ext
    filter_upwards [h, hb, Lp.coeFn_add (value Ω v) (c • (value Ω b - value Ω u)),
      Lp.coeFn_smul c (value Ω b - value Ω u), Lp.coeFn_sub (value Ω b) (value Ω u)]
      with x hx h₀ h₁ h₂ h₃
    simp only [hx, h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₀, smul_eq_mul]
  rw [hw, map_add, map_smul, map_sub, hz, zero_sub, smul_neg, sub_eq_add_neg]

private theorem field_coord (x : Fields Ω) (j : Fin 2) :
    field Ω j x = coord Ω j (inclusion Ω x) := by
  symm
  exact Lp.ext ((coord_ae j _).trans ((inclusion_ae x).mono fun _ h => h j))

namespace Evolution

variable (e : Evolution F)

/-- State component using the cylinder projection on its good slices and the weak
path representative at every other time. -/
def rep (j : Fin 2) (t : ℝ) : E 3 → ℝ := by
  classical
  let f := fun a => project (field p.Ω j) e.Z (t, a)
  exact if ⇑(coord p.Ω j (e.u t)) =ᵐ[volume.restrict p.Ω] f then f else ⇑(coord p.Ω j (e.u t))

/-- At every time the patched representative equals the weak path component almost everywhere
in space. -/
theorem slice (j : Fin 2) (t : ℝ) :
    ⇑(coord p.Ω j (e.u t)) =ᵐ[volume.restrict p.Ω] e.rep j t := by
  classical
  unfold rep
  dsimp only
  split
  · assumption
  · exact EventuallyEq.rfl

/-- The patched state component agrees with the projection almost everywhere on the cylinder. -/
theorem rep_ae (j : Fin 2) : ⇑(project (field p.Ω j) e.Z) =ᵐ[cylinder p.Ω T]
    Function.uncurry (e.rep j) := by
  classical
  have h : ∀ᵐ t ∂time T, ⇑(coord p.Ω j (e.u t)) =ᵐ[volume.restrict p.Ω]
      fun a => project (field p.Ω j) e.Z (t, a) := by
    filter_upwards [e.state, project_ae (field p.Ω j) e.Z] with t ht hp
    simpa only [field_coord, ht] using hp
  have ha : ∀ᵐ w ∂(time T).prod (volume.restrict p.Ω),
      ⇑(coord p.Ω j (e.u w.1)) =ᵐ[volume.restrict p.Ω]
        fun a => project (field p.Ω j) e.Z (w.1, a) := Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [ha] with w hw
  simp only [rep, Function.uncurry, hw, ↓reduceIte]

/-- Each component is weakly continuous with bounded spatial second moments on the closed time
interval. -/
theorem continuous_rep (j : Fin 2) : IsWeaklyContinuousL2On p.Ω T (e.rep j) := by
  have hm (t) := (Lp.memLp _).ae_eq (e.slice j t)
  refine ⟨fun t _ => hm t, ⟨‖coord p.Ω j‖ ^ 2 * F.A, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have eq := pairing (e.slice j t) (e.slice j t)
    simp only [real_inner_self_eq_norm_sq, ← sq] at eq
    change (∫ a in p.Ω, e.rep j t a ^ 2) ≤ _
    rw [← eq]
    have h := pow_le_pow_left₀ (norm_nonneg _) ((coord p.Ω j).le_opNorm (e.u t)) 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (e.bound t ht) (sq_nonneg _))
  · intro ζ hζ
    refine (e.continuous ((coord p.Ω j).adjoint (hζ.toLp _))).congr ?_
    intro t _
    exact (pairing (e.slice j t) hζ.coeFn_toLp).symm.trans
      ((coord p.Ω j).adjoint_inner_right _ _).symm

/-- Space-time square integrability of each state component and its weak derivatives. -/
theorem state_mem (j : Fin 2) : IsL2H1 p.Ω T (e.rep j)
    (fun i t a => project (derivative p.Ω j i) e.Z (t, a)) := by
  refine graph_mem e.Z j ((Lp.aestronglyMeasurable _).congr (e.rep_ae j)) ?_
  filter_upwards [e.state] with t ht
  simpa only [field_coord, ht] using e.slice j t

/-- Space-time square integrability of the chemical potential with the projected gradient. -/
theorem potential_mem : IsL2H1 p.Ω T (fun t => p.chemicalPotential (e.rep 0 t) (e.rep 1 t))
    (fun i t a => project (derivative p.Ω 0 i) e.Y (t, a)) := by
  have hf := (Lp.aestronglyMeasurable _).congr (e.rep_ae 0)
  have hg := (Lp.aestronglyMeasurable _).congr (e.rep_ae 1)
  refine graph_mem e.Y 0 ?_ ?_
  · have hd := m.cvx.1.continuous_deriv (by norm_num)
    exact (((hd.comp_aestronglyMeasurable hf).const_mul p.A).add
      ((m.coeff_meas.comp_snd).mul hf) |>.sub ((conv_meas m.ker hf).const_mul p.B)).sub
        (hg.const_mul p.χ)
  · filter_upwards [e.local_field] with t ht
    exact (potentials_ae (e.slice 0 t) (e.slice 1 t) ht).1

set_option maxHeartbeats 650000 in
-- Converting the two spatial representatives requires three graph projections.
/-- Almost everywhere on the cylinder, the second potential has gradient equal to the nutrient
gradient minus the chemotaxis parameter times the phase gradient. -/
theorem second_gradient (i : Fin 3) : ⇑(project (derivative p.Ω 1 i) e.Y) =ᵐ[cylinder p.Ω T]
    fun w => project (derivative p.Ω 1 i) e.Z w - p.χ * project (derivative p.Ω 0 i) e.Z w := by
  refine from_slices (Lp.aestronglyMeasurable _)
    ((Lp.aestronglyMeasurable _).sub ((Lp.aestronglyMeasurable _).const_mul p.χ)) ?_
  filter_upwards [e.local_field, e.state, project_ae (derivative p.Ω 1 i) e.Y,
    project_ae (derivative p.Ω 1 i) e.Z, project_ae (derivative p.Ω 0 i) e.Z]
    with t ht he h₁ h₂ h₃
  have hr (j) : ⇑(value p.Ω (e.Z t j)) =ᵐ[volume.restrict p.Ω] e.rep j t := by
    change ⇑(field p.Ω j (e.Z t)) =ᵐ[volume.restrict p.Ω] _
    simpa only [field_coord, he] using e.slice j t
  have h := (potentials_ae (e.slice 0 t) (e.slice 1 t) ht).2
  have eq := affine_grad m.dom (u := e.Z t 0) (v := e.Z t 1) (w := e.Y t 1) (c := p.χ)
    (by filter_upwards [h, hr 0, hr 1] with a ha hb hc; rw [hb, hc]; exact ha) i
  change ⇑(grad p.Ω i (e.Y t 1)) =ᵐ[volume.restrict p.Ω] _ at h₁
  rw [eq] at h₁
  let b := grad p.Ω i (e.Z t 1)
  let c := grad p.Ω i (e.Z t 0)
  filter_upwards [h₁, h₂, h₃, Lp.coeFn_sub b (p.χ • c), Lp.coeFn_smul p.χ c]
    with a ha hb hc hd hf
  change b a = _ at hb
  change c a = _ at hc
  exact ha.symm.trans (hd.trans (by simp only [Pi.sub_apply, hf, Pi.smul_apply, hb, hc,
    smul_eq_mul]))

set_option maxHeartbeats 650000 in
-- Both graph projections are composed with the section isometry.
/-- Almost everywhere on the cylinder, the projected potential difference equals the chemical
potential minus the shifted nutrient. -/
theorem gap_ae : ⇑(project (gap p.Ω) e.Y) =ᵐ[cylinder p.Ω T] fun w =>
    p.chemicalPotential (e.rep 0 w.1) (e.rep 1 w.1) w.2 -
      (e.rep 1 w.1 w.2 + p.χ * (1 - e.rep 0 w.1 w.2)) := by
  have hm := e.potential_mem.1.aestronglyMeasurable
  rw [← cylinder_eq] at hm
  have hf := (Lp.aestronglyMeasurable _).congr (e.rep_ae 0)
  have hg := (Lp.aestronglyMeasurable _).congr (e.rep_ae 1)
  refine from_slices (Lp.aestronglyMeasurable _) (hm.sub
    (hg.add (((aestronglyMeasurable_const (b := (1 : ℝ))).sub hf).const_mul p.χ))) ?_
  filter_upwards [e.local_field, project_ae (gap p.Ω) e.Y] with t ht he
  obtain ⟨h₀, h₁⟩ := potentials_ae (e.slice 0 t) (e.slice 1 t) ht
  have eq : gap p.Ω (e.Y t) = field p.Ω 0 (e.Y t) - field p.Ω 1 (e.Y t) :=
    map_sub (value p.Ω) _ _
  rw [eq] at he
  exact he.symm.trans ((Lp.coeFn_sub _ _).trans (h₀.sub h₁))

end Evolution

/-! ## Square roots of the exchange rates -/

section Weights

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

private theorem root_size {f : α → ℝ} (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x) :
    MemLp (fun x => √(f x)) 2 μ ∧
    eLpNorm (fun x => √(f x)) 2 μ = ENNReal.ofReal √(∫ x, f x ∂μ) := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hi : MemLp (fun x => √(f x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    simpa only [Real.sq_sqrt (hp _)] using hf
  refine ⟨hi, ?_⟩
  have ht : ‖hi.toLp _‖ ^ 2 = ∫ x, f x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, ← sq, Real.sq_sqrt (hp x)]
  rw [← ht, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp]
  exact (ENNReal.ofReal_toReal (MemLp.eLpNorm_lt_top hi).ne).symm

private theorem weights [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, (∀ x, 0 ≤ f n x) ∧ Integrable (f n) μ)
    (hb : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n (D : Set α),
      (∫ x in D, f n x ∂μ) ≤ C * μ.real D + ε)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∃ (w : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ), (∀ n, ⇑(w n) =ᵐ[μ] fun x => √(f n x)) ∧
      ⇑v =ᵐ[μ] (fun x => √(g x)) ∧ Tendsto w atTop (𝓝 v) := by
  let u (n) (x) := √(f n x)
  let v (x) := √(g x)
  have hr (n) : MemLp (u n) 2 μ := (root_size (hf n).2 (hf n).1).1
  have ha : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := ht.mono fun _ h => h.sqrt
  have hui : UniformIntegrable u 2 μ := by
    constructor
    · refine unifIntegrable_iff.2 fun ε hε => ?_
      by_cases h : ε = ⊤
      · exact ⟨1, one_pos, fun _ _ _ => h.symm ▸ le_top⟩
      have hp := ENNReal.toReal_pos hε.ne' h
      obtain ⟨C, hc, hC⟩ := hb _ (half_pos (sq_pos_of_pos hp))
      obtain ⟨δ, hd, hδ⟩ := exists_pos_mul_lt (half_pos (sq_pos_of_pos hp)) C
      refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hd, fun n D hD => ?_⟩
      have he : μ.real D ≤ δ := ENNReal.toReal_le_of_le_ofReal hd.le hD
      have hl : (∫ x in D, f n x ∂μ) ≤ ε.toReal ^ 2 := by
        linarith only [hC n D, hδ, mul_le_mul_of_nonneg_left he hc.le]
      rw [show eLpNorm (u n) 2 (μ.restrict D) = _ from
        (root_size (μ := μ.restrict D) (hf n).2.restrict (hf n).1).2]
      exact (ENNReal.ofReal_le_iff_le_toReal h).2 ((Real.sqrt_le_sqrt hl).trans_eq
        (Real.sqrt_sq hp.le))
    · obtain ⟨C, -, hC⟩ := hb 1 one_pos
      refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := √(C * μ.real univ + 1)))
      intro n
      have h := hC n univ
      rw [Measure.restrict_univ] at h
      exact (root_size (hf n).2 (hf n).1).2.trans_le (ENNReal.ofReal_le_ofReal
        (Real.sqrt_le_sqrt h))
  have hv := hui.memLp_of_ae_tendsto ha
  let w (n) := (hr n).toLp _
  have he (n) : ⇑(w n) =ᵐ[μ] u n := (hr n).coeFn_toLp
  refine ⟨w, hv.toLp _, he, hv.coeFn_toLp, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm w v hv).2
  have htight : UnifTight u 2 μ := fun ε _ => ⟨univ, (measure_lt_top _ _).ne, by simp⟩
  have ht' := tendsto_Lp_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (hr n).aestronglyMeasurable) hv hui.unifIntegrable htight ha
  exact ht'.congr fun n => eLpNorm_congr_ae ((he n).symm.sub EventuallyEq.rfl)

end Weights

/-! ## Diffusion and exchange components -/

/-- The exchange term and the two groups of three diffusion terms. -/
abbrev Term := Option (Fin 3 ⊕ Fin 3)

/-- Projection onto a potential difference or a scalar gradient. -/
def component (Ω : Set (E 3)) : Term → Fields Ω →L[ℝ] H Ω
  | none => gap Ω
  | some (.inl i) => derivative Ω 0 i
  | some (.inr i) => derivative Ω 1 i

/-- The phase-dependent coefficient of a dissipation term. -/
def factor (p : Params) : Term → ℝ → ℝ
  | none => p.P
  | some (.inl _) => p.m
  | some (.inr _) => p.n

/-- The reaction coefficient is clipped, with the diffusion coefficients unchanged. -/
def cutoff (p : Params) (R : ℝ) : Term → ℝ → ℝ
  | none => fun a => min (p.P a) R
  | some i => factor p (some i)

/-- The coefficient on a cell, sampled at the old phase. -/
def weight (s : Flow m T) (i : Term) (w : ℝ × E 3) := cutoff p s.R i (s.phase w)

private theorem nonneg (hq : p.ExistenceHypotheses q) (i : Term) (a : ℝ) :
    0 ≤ factor p i a := by
  rcases i with _ | (i | i)
  · obtain ⟨_, _, h⟩ := hq.source_growth
    exact (h a).1
  · obtain ⟨_, _, h, _, hb⟩ := hq.mobility_m.2
    exact h.le.trans (hb a).1
  · obtain ⟨_, _, h, _, hb⟩ := hq.mobility_n.2
    exact h.le.trans (hb a).1

private theorem weight_bound (hq : p.ExistenceHypotheses q) (s : Flow m T) (i : Term) :
    ∃ C : ℝ, Continuous (cutoff p s.R i) ∧ ∀ a, 0 ≤ cutoff p s.R i a ∧ cutoff p s.R i a ≤ C := by
  rcases i with _ | (i | i)
  · exact ⟨s.R, hq.source_continuous.min continuous_const,
      fun a => ⟨le_min (nonneg hq none a) s.cut, min_le_right _ _⟩⟩
  · obtain ⟨_, M, -, -, hb⟩ := hq.mobility_m.2
    exact ⟨M, hq.mobility_m.1, fun a => ⟨nonneg hq (some (.inl i)) a, (hb a).2⟩⟩
  · obtain ⟨_, M, -, -, hb⟩ := hq.mobility_n.2
    exact ⟨M, hq.mobility_n.1, fun a => ⟨nonneg hq (some (.inr i)) a, (hb a).2⟩⟩

private theorem weight_control (F : Family m T z) (hq : p.ExistenceHypotheses q) (i : Term) :
    (∀ n, (∀ w, 0 ≤ weight (F.s n) i w) ∧ Integrable (weight (F.s n) i) (cylinder p.Ω T)) ∧
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n (D : Set (ℝ × E 3)),
      (∫ w in D, weight (F.s n) i w ∂cylinder p.Ω T) ≤ C * (cylinder p.Ω T).real D + ε := by
  cases i with
  | none => exact F.rates hq
  | some j =>
    have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
    obtain ⟨C, hm, hb⟩ := weight_bound hq (F.s 0) (some j)
    have hi (n) : Integrable (weight (F.s n) (some j)) (cylinder p.Ω T) := by
      have hx : Measurable (F.s n).phase := (F.s n).sample_measurable fun i =>
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp
          (Lp.stronglyMeasurable ((F.s n).x i)).measurable
      refine (integrable_const C).mono' (hm.measurable.comp hx).aestronglyMeasurable ?_
      filter_upwards with w
      have h := hb ((F.s n).phase w)
      exact (Real.norm_of_nonneg h.1).trans_le h.2
    refine ⟨fun n => ⟨fun _ => nonneg hq (some j) _, hi n⟩,
      fun ε he => ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun n D => ?_⟩⟩
    refine (integral_mono (hi n).restrict (integrable_const (max C 1))
      (fun w => (hb ((F.s n).phase w)).2.trans (le_max_left _ _))).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact le_add_of_nonneg_right he.le

private theorem phase_limit (e : Evolution F) (hq : p.ExistenceHypotheses q) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ w ∂cylinder p.Ω T,
      Tendsto (fun n => (F.s (e.r (r n))).phase w) atTop (𝓝 (e.rep 0 w.1 w.2)) := by
  let x := (inclusion p.Ω).compLpL 2 (time T) e.Z
  have hx : ⇑x =ᵐ[time T] e.u := ((inclusion p.Ω).coeFn_compLpL e.Z).trans e.state
  let L : Paths (X p.Ω) T →L[ℝ] Q p.Ω T := project (coord p.Ω 0)
  let s (n) := F.s (e.r n)
  let f (n) := L (cells (s n) (s n).x)
  have hf (n) : ⇑(f n) =ᵐ[cylinder p.Ω T] (s n).phase := by
    refine project_cells _ _ _ ?_ (fun i => coord_ae 0 ((s n).x i))
    exact fun i => (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp
      (Lp.stronglyMeasurable ((s n).x i)).measurable
  have he : ⇑(L x) =ᵐ[cylinder p.Ω T] Function.uncurry (e.rep 0) := by
    refine from_slices (Lp.aestronglyMeasurable _) ((Lp.aestronglyMeasurable _).congr
      (e.rep_ae 0)) ?_
    filter_upwards [project_ae (coord p.Ω 0) x, hx] with t ht ht'
    rw [ht'] at ht
    exact ht.symm.trans (e.slice 0 t)
  have h : Tendsto f atTop (𝓝 (L x)) := L.continuous.continuousAt.tendsto.comp
    (paths_strong e.toLimit hq x hx).2
  obtain ⟨r, hr, ht⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f (L x)).1 h)).exists_seq_tendsto_ae
  refine ⟨r, hr, ?_⟩
  filter_upwards [ht, he, ae_all_iff.2 hf] with a ha hb hc
  rw [hb] at ha
  exact ha.congr fun n => hc _

private theorem weight_limit (e : Evolution F) (hq : p.ExistenceHypotheses q) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ i : Term, ∃ (w : ℕ → Q p.Ω T) (v : Q p.Ω T),
      (∀ n, ⇑(w n) =ᵐ[cylinder p.Ω T] fun x => √(weight (F.s (e.r (r n))) i x)) ∧
      ⇑v =ᵐ[cylinder p.Ω T] (fun x => √(factor p i (e.rep 0 x.1 x.2))) ∧ Tendsto w atTop (𝓝 v) := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨r, hr, ht⟩ := phase_limit e hq
  let s (n) := F.s (e.r (r n))
  refine ⟨r, hr, fun i => ?_⟩
  obtain ⟨hi, hb⟩ := weight_control F hq i
  have ht' : ∀ᵐ w ∂cylinder p.Ω T, Tendsto (fun n => weight (s n) i w) atTop
      (𝓝 (factor p i (e.rep 0 w.1 w.2))) := by
    filter_upwards [ht] with w hw
    cases i with
    | some j => exact (weight_bound hq (s 0) (some j)).choose_spec.1.continuousAt.tendsto.comp hw
    | none =>
      have hP := hq.source_continuous.continuousAt.tendsto.comp hw
      have hR : Tendsto (fun n => (s n).R) atTop atTop :=
        F.level.comp (e.mono.comp hr).tendsto_atTop
      refine hP.congr' ?_
      filter_upwards [hP.eventually (gt_mem_nhds (lt_add_one _)),
        hR.eventually (eventually_ge_atTop (p.P (e.rep 0 w.1 w.2) + 1))] with n hn hm
      exact (min_eq_left (le_trans hn.le hm)).symm
  apply weights (fun n => hi (e.r (r n))) _ ht'
  intro ε he
  obtain ⟨C, hc, h⟩ := hb ε he
  exact ⟨C, hc, fun n => h (e.r (r n))⟩

/-! ## Testing products on a finite measure space -/

section Products

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

private theorem test_strong {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ} (h : Tendsto u atTop (𝓝 v))
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, ⇑(u n) =ᵐ[μ] f n) (hg : ⇑v =ᵐ[μ] g)
    {d : ℕ → α → ℝ} {e : α → ℝ} (hd : ∀ n, AEStronglyMeasurable (d n) μ)
    (he : AEStronglyMeasurable e μ) {C : ℝ} (hb : ∀ n, ∀ᵐ x ∂μ, |d n x| ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 (e x))) :
    ∃ (w : ℕ → Lp ℝ 2 μ) (b : Lp ℝ 2 μ), (∀ n, ⇑(w n) =ᵐ[μ] fun x => f n x * d n x) ∧
      ⇑b =ᵐ[μ] (fun x => g x * e x) ∧ Tendsto w atTop (𝓝 b) := by
  have hb' : ∀ᵐ x ∂μ, |e x| ≤ C := by
    filter_upwards [ht, ae_all_iff.2 hb] with x hx h
    exact le_of_tendsto hx.abs (Eventually.of_forall h)
  have hd' (n) := memLp_top_of_bound (hd n) C (hb n)
  have he' := memLp_top_of_bound he C hb'
  have hm (n) : MemLp (fun x => f n x * d n x) 2 μ := ((Lp.memLp _).ae_eq (hf n)).mul (hd' n)
  have hv : MemLp g 2 μ := (Lp.memLp _).ae_eq hg
  have hm' : MemLp (fun x => g x * e x) 2 μ := hv.mul he'
  have hm'' (n) : MemLp (fun x => g x * d n x) 2 μ := hv.mul (hd' n)
  let w (n) := (hm n).toLp _
  let y (n) := (hm'' n).toLp _
  let b := hm'.toLp _
  have hw (n) : ⇑(w n) =ᵐ[μ] fun x => f n x * d n x := (hm n).coeFn_toLp
  have hy (n) : ⇑(y n) =ᵐ[μ] fun x => g x * d n x := (hm'' n).coeFn_toLp
  have ha : ⇑b =ᵐ[μ] fun x => g x * e x := hm'.coeFn_toLp
  refine ⟨w, b, hw, ha, ?_⟩
  have h₁ : Tendsto (fun n => w n - y n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hh := (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul |C|
    rw [mul_zero] at hh
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Lp.norm_le_mul_norm_of_ae_le_mul ?_) hh
    filter_upwards [Lp.coeFn_sub (w n) (y n), Lp.coeFn_sub (u n) v, hw n, hy n, hf n, hg, hb n]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [h₁, h₂, Pi.sub_apply, h₃, h₄, h₅, h₆, ← sub_mul, norm_mul, Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h₇.trans (le_abs_self _)) (abs_nonneg _)
  have h₂ : Tendsto y atTop (𝓝 b) := by
    let F (n) (x) := (g x * d n x - g x * e x) ^ 2
    have hF (n) : AEStronglyMeasurable (F n) μ :=
      ((hm'' n).sub hm').integrable_sq.aestronglyMeasurable
    have hle (n) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ (2 * C) ^ 2 * g x ^ 2 := by
      filter_upwards [hb n, hb'] with x hx hx'
      rw [Real.norm_of_nonneg (show 0 ≤ F n x from sq_nonneg _)]
      unfold F
      rw [← mul_sub, mul_pow, mul_comm (g x ^ 2)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply sq_le_sq.2
      exact (abs_sub (d n x) (e x)).trans ((add_le_add hx hx').trans
        ((two_mul C).symm.trans_le (le_abs_self _)))
    have h0 : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
      filter_upwards [ht] with x hx
      simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using
        (((hx.const_mul (g x)).sub_const (g x * e x)).pow 2)
    have hl := tendsto_integral_of_dominated_convergence _ hF
      (hv.integrable_sq.const_mul ((2 * C) ^ 2)) hle h0
    rw [integral_zero] at hl
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hs := hl.sqrt
    rw [Real.sqrt_zero] at hs
    refine hs.congr fun n => ?_
    rw [← Real.sqrt_sq (norm_nonneg (y n - b)), ← real_inner_self_eq_norm_sq,
      pairing (Lp.coeFn_sub _ _) (Lp.coeFn_sub _ _)]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [hy n, ha] with x hx hx'
    simp only [F, Pi.sub_apply, hx, hx', sq]
  simpa only [sub_add_cancel, zero_add] using h₁.add h₂

private theorem paired {u v : ℕ → Lp ℝ 2 μ} {a b : Lp ℝ 2 μ} {C : ℝ} (hc : ∀ n, ‖u n‖ ≤ C)
    (hu : ∀ w, Tendsto (fun n => ⟪u n, w⟫) atTop (𝓝 ⟪a, w⟫)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => ⟪u n, v n⟫) atTop (𝓝 ⟪a, b⟫) := by
  have ht : Tendsto (fun n => ⟪u n, v n - b⟫) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul C
    rw [mul_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _))
  simpa only [← inner_add_right, sub_add_cancel, zero_add] using ht.add (hu b)

private theorem product_weak [IsFiniteMeasure μ] {u v w : ℕ → Lp ℝ 2 μ} {a b : Lp ℝ 2 μ}
    {C D : ℝ} (hc : ∀ n, ‖u n‖ ≤ C) (hd : ∀ n, ‖w n‖ ^ 2 ≤ D)
    (hu : ∀ y, Tendsto (fun n => ⟪u n, y⟫) atTop (𝓝 ⟪a, y⟫)) (hv : Tendsto v atTop (𝓝 b))
    (hw : ∀ n, ⇑(w n) =ᵐ[μ] fun x => u n x * v n x) :
    ∃ c : Lp ℝ 2 μ, ⇑c =ᵐ[μ] (fun x => a x * b x) ∧
      ∀ y, Tendsto (fun n => ⟪w n, y⟫) atTop (𝓝 ⟪c, y⟫) := by
  have he (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) (c : Lp ℝ 2 μ)
      (h : ∀ y, Tendsto (fun n => ⟪w (r n), y⟫) atTop (𝓝 ⟪c, y⟫)) :
      ⇑c =ᵐ[μ] fun x => a x * b x := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp c).integrable (by norm_num))
      ((Lp.memLp a).integrable_mul (Lp.memLp b)) ?_
    intro D hD hμ
    let d := D.indicator (fun _ => (1 : ℝ))
    have hm : AEStronglyMeasurable d μ := aestronglyMeasurable_const.indicator hD
    have hb : ∀ᵐ x ∂μ, |d x| ≤ 1 := ae_of_all _ fun x => by
      by_cases h : x ∈ D <;> simp [h, d]
    obtain ⟨z, t, hz, ht, hl⟩ := test_strong hv (fun _ => EventuallyEq.rfl) EventuallyEq.rfl
      (fun _ => hm) hm (fun _ => hb) (ae_of_all _ fun _ => tendsto_const_nhds)
    let y := indicatorConstLp (μ := μ) 2 hD hμ.ne (1 : ℝ)
    have hy : ⇑y =ᵐ[μ] d := indicatorConstLp_coeFn
    have h' := (paired hc hu hl).comp hr
    have eq (n) : ⟪w (r n), y⟫ = ⟪u (r n), z (r n)⟫ := by
      rw [pairing (hw _) hy, pairing EventuallyEq.rfl (hz _)]
      simp only [mul_assoc]
    have e := tendsto_nhds_unique (h y) (h'.congr fun n => (eq n).symm)
    rw [pairing EventuallyEq.rfl hy, pairing EventuallyEq.rfl ht] at e
    rw [← integral_indicator hD, ← integral_indicator hD]
    convert e using 1 <;> apply integral_congr_ae <;> filter_upwards with x <;>
      by_cases hx : x ∈ D <;> simp [d, hx]
  obtain ⟨r, hr, c, -, h⟩ := extract w hd
  have h' := he r hr.tendsto_atTop c h
  refine ⟨c, h', fun y => tendsto_of_subseq_tendsto fun ns hn => ?_⟩
  obtain ⟨s, hs, v', -, hv'⟩ := extract (fun n => w (ns n)) (fun n => hd (ns n))
  have eq : v' = c := Lp.ext ((he (ns ∘ s) (hn.comp hs.tendsto_atTop) v' hv').trans h'.symm)
  exact ⟨s, eq ▸ hv' y⟩

end Products

/-! ## Dissipation on the grid -/

/-- Spatial weight of one dissipation term on a fixed time cell. -/
def spatial (s : Flow m T) (i : Term) (n : ℕ) (a : E 3) := cutoff p s.R i (s.x n a 0)

/-- Contribution of a frozen term tested against a fixed spatial scalar field. -/
def entry (s : Flow m T) (i : Term) (n : ℕ) (v : H p.Ω) :=
  weighted (spatial s i n) (component p.Ω i (s.y n)) v

private theorem spatial_top (hq : p.ExistenceHypotheses q) (s : Flow m T) (i : Term) (n : ℕ) :
    MemLp (spatial s i n) ⊤ (volume.restrict p.Ω) := by
  obtain ⟨C, hc, h⟩ := weight_bound hq s i
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp
    (Lp.stronglyMeasurable (s.x n)).measurable
  refine memLp_top_of_bound (hc.measurable.comp hm).aestronglyMeasurable C ?_
  filter_upwards with a
  exact (Real.norm_of_nonneg (h (s.x n a 0)).1).trans_le (h _).2

private theorem entry_integrable (hq : p.ExistenceHypotheses q) (s : Flow m T)
    (i : Term) (n : ℕ) (v : H p.Ω) :
    IntegrableOn (fun a => spatial s i n a * component p.Ω i (s.y n) a * v a) p.Ω := by
  have h : MemLp (fun a => spatial s i n a * component p.Ω i (s.y n) a) 2
      (volume.restrict p.Ω) := (spatial_top hq s i n).mul (Lp.memLp _)
  exact h.integrable_mul (Lp.memLp v)

private theorem term_sum (s : Flow m T) (n : ℕ) (v : Fields p.Ω) :
    frozen p s.R s.τ (s.x n) (s.y n) v = (∑ i, entry s i n (component p.Ω i v)) +
      s.τ * ⟪inclusion p.Ω (s.y n), inclusion p.Ω v⟫ := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, add_comm (entry s none n _)]
  rfl

private theorem costs (hq : p.ExistenceHypotheses q) (s : Flow m T) (n : ℕ) :
    (∀ i, 0 ≤ entry s i n (component p.Ω i (s.y n))) ∧
    (∑ i, entry s i n (component p.Ω i (s.y n))) ≤ s.cost n := by
  refine ⟨fun i => integral_nonneg fun a => ?_, ?_⟩
  · change 0 ≤ spatial s i n a * component p.Ω i (s.y n) a * component p.Ω i (s.y n) a
    rw [mul_assoc, ← sq]
    exact mul_nonneg ((weight_bound hq s i).choose_spec.2 _).1 (sq_nonneg _)
  · rw [Flow.cost, term_sum, real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg s.pos.le (sq_nonneg _))

/-- Potential difference or gradient of the discrete potential on the cylinder. -/
def observation (s : Flow m T) (i : Term) := project (component p.Ω i) (potential s)

private theorem observation_ae (s : Flow m T) (i : Term) :
    ⇑(observation s i) =ᵐ[cylinder p.Ω T] s.sample (fun n => ⇑(component p.Ω i (s.y n))) := by
  exact project_cells _ _ _ (fun n => (Lp.stronglyMeasurable _).measurable)
    (fun _ => EventuallyEq.rfl)

private theorem cylinder_mono {a : ℝ} (ha : a ≤ T) : cylinder Ω a ≤ cylinder Ω T := by
  rw [cylinder_eq, cylinder_eq]
  exact Measure.restrict_mono_set _ (prod_mono (Ioo_subset_Ioo le_rfl ha) Subset.rfl)

private theorem grid_cost (hq : p.ExistenceHypotheses q) (s : Flow m T) (i : Term)
    {k : ℕ} (hk : k ≤ s.N) :
    Integrable (fun w => weight s i w * observation s i w ^ 2) (cylinder p.Ω (k * s.τ)) ∧
    (∫ w, weight s i w * observation s i w ^ 2 ∂cylinder p.Ω (k * s.τ)) =
      s.τ * ∑ n ∈ Finset.range k, entry s i n (component p.Ω i (s.y n)) := by
  have hi (n) := entry_integrable hq s i n (component p.Ω i (s.y n))
  have h := s.sample_sum hi k
  have hb : k * s.τ ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) s.pos.le).trans_eq s.grid
  have he : (fun w => weight s i w * observation s i w ^ 2) =ᵐ[cylinder p.Ω (k * s.τ)]
      s.sample (fun n a => spatial s i n a * component p.Ω i (s.y n) a *
        component p.Ω i (s.y n) a) := by
    filter_upwards [(observation_ae s i).filter_mono (ae_mono (cylinder_mono hb))] with w hw
    rw [hw, sq, ← mul_assoc]; rfl
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

private theorem product_bound (F : Family m T z) (hq : p.ExistenceHypotheses q) (n : ℕ)
    (i : Term) : ∃ u : Q p.Ω T, ‖u‖ ^ 2 ≤ F.A ∧ ⇑u =ᵐ[cylinder p.Ω T]
      fun w => observation (F.s n) i w * √(weight (F.s n) i w) := by
  let s := F.s n
  have h := grid_cost hq s i (k := s.N) le_rfl
  rw [s.grid] at h
  let f (w) := observation s i w * √(weight s i w)
  have he (w) : f w ^ 2 = weight s i w * observation s i w ^ 2 := by
    unfold f
    have hp : 0 ≤ weight s i w := ((weight_bound hq s i).choose_spec.2 (s.phase w)).1
    rw [mul_pow, Real.sq_sqrt hp, mul_comm]
  have hm : Measurable (weight s i) := (weight_bound hq s i).choose_spec.1.measurable.comp
    (s.sample_measurable fun k => (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp
      (Lp.stronglyMeasurable (s.x k)).measurable)
  have hf : MemLp f 2 (cylinder p.Ω T) := (memLp_two_iff_integrable_sq
    ((Lp.aestronglyMeasurable _).mul hm.sqrt.aestronglyMeasurable)).2
      (h.1.congr (ae_of_all _ fun w => (he w).symm))
  refine ⟨hf.toLp _, ?_, hf.coeFn_toLp⟩
  rw [← real_inner_self_eq_norm_sq, pairing hf.coeFn_toLp hf.coeFn_toLp]
  simp only [← sq, he, h.2]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) s.pos.le) (F.bounds n).2.2.1
  exact fun j _ => (Finset.single_le_sum (fun k _ => (costs hq s j).1 k)
    (Finset.mem_univ i)).trans (costs hq s j).2

/-- A common extraction along which each square root coefficient converges strongly
and the corresponding weighted potential differences or gradients converge weakly. -/
structure Fluxes (e : Evolution F) where
  /-- Subsequence of the evolution's grids. -/
  r : ℕ → ℕ
  /-- Strict increase of the subsequence. -/
  mono : StrictMono r
  /-- Discrete square root coefficients. -/
  a : Term → ℕ → Q p.Ω T
  /-- Limiting square root coefficients. -/
  b : Term → Q p.Ω T
  /-- Discrete weighted projections. -/
  c : Term → ℕ → Q p.Ω T
  /-- Limiting weighted projections. -/
  d : Term → Q p.Ω T
  /-- Coefficient formula on each grid. -/
  a_eq : ∀ i n, ⇑(a i n) =ᵐ[cylinder p.Ω T] fun w => √(weight (F.s (e.r (r n))) i w)
  /-- Coefficient formula for the limit. -/
  b_eq : ∀ i, ⇑(b i) =ᵐ[cylinder p.Ω T] fun w => √(factor p i (e.rep 0 w.1 w.2))
  /-- Weighted projection formula on each grid. -/
  c_eq : ∀ i n, ⇑(c i n) =ᵐ[cylinder p.Ω T] fun w => observation (F.s (e.r (r n))) i w * a i n w
  /-- Weighted projection formula for the limit. -/
  d_eq : ∀ i, ⇑(d i) =ᵐ[cylinder p.Ω T] fun w => project (component p.Ω i) e.Y w * b i w
  /-- Strong convergence of each coefficient. -/
  strong : ∀ i, Tendsto (a i) atTop (𝓝 (b i))
  /-- Uniform bound for each weighted projection. -/
  bound : ∀ i n, ‖c i n‖ ^ 2 ≤ F.A
  /-- Weak convergence of each weighted projection. -/
  weak : ∀ i v, Tendsto (fun n => ⟪c i n, v⟫) atTop (𝓝 ⟪d i, v⟫)

/-- Every evolution under the existence hypotheses has a further extraction carrying
all seven weighted limits. -/
theorem fluxes (e : Evolution F) (hq : p.ExistenceHypotheses q) : Nonempty (Fluxes e) := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨r, hr, h⟩ := weight_limit e hq
  choose a b ha hb hl using h
  let s (n) := F.s (e.r (r n))
  choose c hc hc' using fun i n => product_bound F hq (e.r (r n)) i
  have he (i n) : ⇑(c i n) =ᵐ[cylinder p.Ω T] fun w => observation (s n) i w * a i n w := by
    filter_upwards [hc' i n, ha i n] with w hw hw'
    rw [hw']; exact hw
  have aux (i) : ∃ d : Q p.Ω T,
      ⇑d =ᵐ[cylinder p.Ω T] (fun w => project (component p.Ω i) e.Y w * b i w) ∧
      ∀ y, Tendsto (fun n => ⟪c i n, y⟫) atTop (𝓝 ⟪d, y⟫) := by
    let L : Paths (Fields p.Ω) T →L[ℝ] Q p.Ω T := project (component p.Ω i)
    have hh (n) : ‖observation (s n) i‖ ≤ ‖L‖ * √F.A := (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
        (graph_bounds F (e.r (r n))).2.1) (norm_nonneg _))
    exact product_weak hh (hc i) (fun y => (weak_image e.weak_field L y).comp hr.tendsto_atTop)
      (hl i) (he i)
  choose d hd hw using aux
  exact ⟨⟨r, hr, a, b, c, d, ha, hb, he, hd, hl, hc, hw⟩⟩

/-! ## Limits on initial time intervals -/

/-- Cylinder prefix through a fixed time, with no restriction on the spatial variable. -/
def slab (t : ℝ) : Set (ℝ × E 3) := Prod.fst ⁻¹' Ioc 0 t

/-- Restriction to a shorter time interval is restriction of the cylinder measure. -/
theorem restrict_slab {t : ℝ} (ht : t ≤ T) :
    (cylinder Ω T).restrict (slab t) = cylinder Ω t := by
  have hs : slab t = Ioc 0 t ×ˢ (univ : Set (E 3)) := by ext; simp [slab]
  unfold cylinder
  rw [hs, ← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht)]

private theorem grid_test (hq : p.ExistenceHypotheses q) (s : Flow m T) (i : Term)
    (v : H p.Ω) {k : ℕ} (hk : k ≤ s.N) :
    (∫ w, weight s i w * observation s i w * v w.2 ∂cylinder p.Ω (k * s.τ)) =
      s.τ * ∑ n ∈ Finset.range k, entry s i n v := by
  have h := (s.sample_sum (fun n => entry_integrable hq s i n v) k).2
  have hb : k * s.τ ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) s.pos.le).trans_eq s.grid
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [(observation_ae s i).filter_mono (ae_mono (cylinder_mono hb))] with w hw
  rw [hw]; rfl

private theorem balance_grid (s : Flow m T) (v : Fields p.Ω) (k : ℕ) :
    ⟪s.x k, inclusion p.Ω v⟫ = ⟪s.x 0, inclusion p.Ω v⟫ -
      ((∑ i, s.τ * ∑ n ∈ Finset.range k, entry s i n (component p.Ω i v)) +
        s.τ * (s.τ * ∑ n ∈ Finset.range k, ⟪inclusion p.Ω (s.y n), inclusion p.Ω v⟫)) := by
  let g (n) := ⟪s.x n, inclusion p.Ω v⟫
  have h (n) : g (n+1) - g n = -s.τ * ((∑ i, entry s i n (component p.Ω i v)) +
      s.τ * ⟪inclusion p.Ω (s.y n), inclusion p.Ω v⟫) := by
    rw [← term_sum, neg_mul]
    unfold g; rw [← inner_sub_left]
    exact eq_neg_of_add_eq_zero_left ((s.step n).equation v)
  have hh := Finset.sum_congr (s₁ := Finset.range k) rfl (fun i _ => h i)
  rw [Finset.sum_range_sub g, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_comm, neg_mul, mul_add, Finset.mul_sum _ _ s.τ] at hh
  unfold g at hh
  linarith only [hh]

set_option maxHeartbeats 430000 in
-- The estimate expands the graph norm and sums on the two endpoint ranges.
private theorem mass_bound (F : Family m T z) (n : ℕ) (v : Fields p.Ω) {k : ℕ}
    (hk : k ≤ (F.s n).N) :
    |(F.s n).τ * ∑ j ∈ Finset.range k, ⟪inclusion p.Ω ((F.s n).y j), inclusion p.Ω v⟫| ≤
      F.A + T * ‖inclusion p.Ω v‖ ^ 2 := by
  let s := F.s n
  let w := inclusion p.Ω v
  have h (j) : |⟪inclusion p.Ω (s.y j), w⟫| ≤ ‖s.y j‖ ^ 2 + ‖w‖ ^ 2 := by
    have h₁ : ‖inclusion p.Ω (s.y j)‖ ^ 2 ≤ ‖s.y j‖ ^ 2 := by
      rw [norm_fields]
      exact le_add_of_nonneg_right (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith only [h₁, sq_nonneg (‖inclusion p.Ω (s.y j)‖ - ‖w‖), sq_nonneg ‖w‖,
      sq_nonneg ‖s.y j‖]
  have hg : s.τ * ∑ j ∈ Finset.range k, ‖s.y j‖ ^ 2 ≤ F.A := by
    have hi := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (f := fun j => ‖s.y j‖ ^ 2) fun _ _ _ => sq_nonneg _
    refine (mul_le_mul_of_nonneg_left hi s.pos.le).trans ?_
    have hy := (graph_bounds F n).2.1
    rw [potential, cells_norm] at hy
    exact hy
  have ht : k * s.τ ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) s.pos.le).trans_eq s.grid
  rw [abs_mul, abs_of_pos s.pos]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => h j)) s.pos.le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_add, ← mul_assoc, mul_comm s.τ (k : ℝ)]
  exact add_le_add hg (mul_le_mul_of_nonneg_right ht (sq_nonneg _))

namespace Fluxes

variable {e : Evolution F} (h : Fluxes e)

/-- The grids on the common subsequence. -/
def grid (n : ℕ) := F.s (e.r (h.r n))

/-- The limiting weighted projection times its limiting square root coefficient. -/
def flux (i : Term) (w : ℝ × E 3) := h.d i w * h.b i w

/-- Each flux is integrable on the cylinder. -/
theorem integrable (i : Term) : Integrable (h.flux i) (cylinder p.Ω T) := by
  exact (Lp.memLp (h.d i)).integrable_mul (Lp.memLp (h.b i))

/-- Under the existence hypotheses the flux equals the full coefficient times the projected
field almost everywhere on the cylinder. -/
theorem flux_eq (hq : p.ExistenceHypotheses q) (i : Term) : h.flux i =ᵐ[cylinder p.Ω T]
    fun w => factor p i (e.rep 0 w.1 w.2) * project (component p.Ω i) e.Y w := by
  filter_upwards [h.d_eq i, h.b_eq i] with w hd hb
  simp only [flux, hd, hb]
  have aux (x y : ℝ) (hy : 0 ≤ y) : x * √y * √y = y * x := by
    rw [mul_assoc, ← sq, Real.sq_sqrt hy, mul_comm]
  exact aux _ _ (nonneg hq i _)

private theorem mesh : Tendsto (fun n => (h.grid n).τ) atTop (𝓝 0) := by
  exact F.mesh.comp (e.mono.comp h.mono).tendsto_atTop

private theorem test_limit (hq : p.ExistenceHypotheses q) (i : Term) (v : H p.Ω)
    {C : ℝ} (hv : ∀ᵐ a ∂volume.restrict p.Ω, |v a| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => (h.grid n).τ * ∑ j ∈ Finset.range ((h.grid n).index t),
      entry (h.grid n) i j v) atTop (𝓝 (∫ w, h.flux i w * v w.2 ∂cylinder p.Ω t)) := by
  let s := h.grid
  let d (a : ℝ) := (slab a).indicator (fun w => v w.2)
  have hm (a : ℝ) : AEStronglyMeasurable (d a) (cylinder p.Ω T) :=
    ((Lp.aestronglyMeasurable v).comp_snd).indicator (measurableSet_Ioc.preimage measurable_fst)
  have hb (n) : ∀ᵐ w ∂cylinder p.Ω T, |d ((s n).right t) w| ≤ |C| := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hv] with w hw
    by_cases ha : w ∈ slab ((s n).right t)
    · simp only [d, indicator_of_mem ha]; exact hw.trans (le_abs_self _)
    · simp only [d, indicator_of_notMem ha, abs_zero]; exact abs_nonneg _
  have he (w : ℝ × E 3) : Tendsto (fun n => d ((s n).right t) w) atTop (𝓝 (d t w)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases h₁ : 0 < w.1
    · rcases le_or_gt w.1 t with hw | hw
      · filter_upwards with n
        have h₂ : w ∈ slab t := ⟨h₁, hw⟩
        have h₃ : w ∈ slab ((s n).right t) := ⟨h₁, hw.trans ((s n).rounds ht).1⟩
        simp only [d, indicator_of_mem h₂, indicator_of_mem h₃]
      · filter_upwards [h.mesh.eventually (gt_mem_nhds (sub_pos.2 hw))] with n hn
        have h₂ : w ∉ slab t := fun hx => hw.not_ge hx.2
        have h₃ : w ∉ slab ((s n).right t) := by
          have hτ : (s n).τ < w.1 - t := hn
          exact fun hx => not_lt_of_ge hx.2 (by linarith only [hτ, ((s n).rounds ht).2.1])
        simp only [d, indicator_of_notMem h₂, indicator_of_notMem h₃]
    · exact Eventually.of_forall fun n => by simp [d, slab, h₁]
  obtain ⟨u, b, hu, hb', hl⟩ := test_strong (h.strong i) (h.a_eq i) (h.b_eq i)
    (fun n => hm ((s n).right t)) (hm t) hb (ae_of_all _ he)
  have hp := paired (fun n => Real.le_sqrt_of_sq_le (h.bound i n)) (h.weak i) hl
  have H : ⟪h.d i, b⟫ = ∫ w, h.flux i w * v w.2 ∂cylinder p.Ω t := by
    have h' : ⇑b =ᵐ[cylinder p.Ω T] fun w => h.b i w * d t w := by
      filter_upwards [hb', h.b_eq i] with w hw hw'
      rw [hw, hw']
    rw [pairing EventuallyEq.rfl h', ← restrict_slab ht.2,
      ← integral_indicator (show MeasurableSet (slab t) from
        measurableSet_Ioc.preimage measurable_fst)]
    apply integral_congr_ae
    filter_upwards with w
    by_cases h' : w ∈ slab t <;> simp [d, flux, h', mul_assoc]
  rw [H] at hp
  refine hp.congr fun n => ?_
  have hR := (s n).rounds ht
  have hz : (s n).right t = ((s n).index t : ℝ) * (s n).τ := rfl
  rw [← grid_test hq (s n) i v hR.2.2.2, ← hz, ← restrict_slab hR.2.2.1,
    ← integral_indicator (show MeasurableSet (slab ((s n).right t)) from
      measurableSet_Ioc.preimage measurable_fst), pairing (h.c_eq i n) (hu n)]
  apply integral_congr_ae
  filter_upwards [h.a_eq i n] with w hw
  have hh : 0 ≤ weight (s n) i w := ((weight_bound hq (s n) i).choose_spec.2 _).1
  change h.a i n w = √(weight (s n) i w) at hw
  change observation (s n) i w * h.a i n w * (√(weight (s n) i w) * d ((s n).right t) w) = _
  by_cases hg : w ∈ slab ((s n).right t)
  · simp only [d, hw, indicator_of_mem hg]
    linear_combination observation (s n) i w * v w.2 * Real.sq_sqrt hh
  · simp [d, hg]

/-- Under the existence hypotheses the weak balance holds at every time in the closed interval
for graph tests with essentially bounded projections. -/
theorem balance (hq : p.ExistenceHypotheses q) (v : Fields p.Ω)
    (hv : ∀ i, ∃ C : ℝ, ∀ᵐ a ∂volume.restrict p.Ω, |component p.Ω i v a| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪e.u t, inclusion p.Ω v⟫ = ⟪z, inclusion p.Ω v⟫ -
      ∑ i, ∫ w, h.flux i w * component p.Ω i v w.2 ∂cylinder p.Ω t := by
  let s := h.grid
  let k (n) := (s n).index t
  have hn := (e.mono.comp h.mono).tendsto_atTop
  let y := inclusion p.Ω v
  have h₁ : Tendsto (fun n => ⟪(s n).x (k n), y⟫) atTop (𝓝 ⟪e.u t, y⟫) :=
    (e.weak t ht y).comp h.mono.tendsto_atTop
  have h₂ : Tendsto (fun n => ⟪(s n).x 0, y⟫) atTop (𝓝 ⟪z, y⟫) :=
    (F.initial.comp hn).inner tendsto_const_nhds
  have h₃ := tendsto_finsetSum Finset.univ (fun i _ =>
    h.test_limit hq i (component p.Ω i v) (hv i).choose_spec ht)
  have h₄ : Tendsto (fun n => (s n).τ * ((s n).τ * ∑ j ∈ Finset.range (k n),
      ⟪inclusion p.Ω ((s n).y j), y⟫)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have h' := h.mesh.mul_const (F.A + T * ‖y‖ ^ 2)
    rw [zero_mul] at h'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (s n).pos]
    exact mul_le_mul_of_nonneg_left (mass_bound F (e.r (h.r n)) v ((s n).rounds ht).2.2.2)
      (s n).pos.le
  have hl := h₂.sub (h₃.add h₄)
  rw [add_zero] at hl
  exact tendsto_nhds_unique h₁ (hl.congr fun n => (balance_grid (s n) v (k n)).symm)

end Fluxes

/-! ## Weak lower bounds at fixed times -/

private theorem exhausted {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hp : ∀ x, 0 ≤ f x) (D : ℕ → Set α)
    (hd : Monotone D) (hc : ∀ x, ∃ n, x ∈ D n) {B : ℝ}
    (hb : ∀ n, Integrable ((D n).indicator f) μ ∧ (∫ x, (D n).indicator f x ∂μ) ≤ B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  let g (n) := (D n).indicator f
  let G (n) (x) := ENNReal.ofReal (g n x)
  have hi (n) : Integrable (g n) μ := (hb n).1
  have hg (n) : 0 ≤ᵐ[μ] g n := ae_of_all _ fun x => by
    by_cases h : x ∈ D n
    · exact (hp x).trans_eq (indicator_of_mem h f).symm
    · exact le_of_eq (indicator_of_notMem h f).symm
  have hm (n) : AEMeasurable (G n) μ := ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    (hi n).aestronglyMeasurable.aemeasurable
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (ENNReal.ofReal (f x))) := by
    filter_upwards with x
    obtain ⟨n, hn⟩ := hc x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with j hj
    simp [G, g, hd hj hn]
  have mono : ∀ᵐ x ∂μ, Monotone (fun n => G n x) := by
    filter_upwards with x i j hij
    by_cases h : x ∈ D i
    · simp [G, g, h, hd hij h]
    · simp [G, g, h]
  have h₁ := lintegral_tendsto_of_tendsto_of_monotone hm mono ht
  have h₂ : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := by
    refine le_of_tendsto h₁ (Eventually.of_forall fun n => ?_)
    exact (ofReal_integral_eq_lintegral_ofReal (hi n) (hg n)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hb n).2)
  have h₃ : 0 ≤ᵐ[μ] f := ae_of_all _ hp
  have h₄ := (integral_nonneg_of_ae (hg 0)).trans (hb 0).2
  exact ⟨⟨hf, (hasFiniteIntegral_iff_ofReal h₃).2 (lt_of_le_of_lt h₂ ENNReal.ofReal_lt_top)⟩,
    (integral_eq_lintegral_of_nonneg_ae h₃ hf).trans_le (ENNReal.toReal_le_of_le_ofReal h₄ h₂)⟩

private theorem local_lower (m : Model p) {x : ℕ → X p.Ω} {u : X p.Ω}
    (hw : ∀ w, Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 ⟪u, w⟫)) (hf : ∀ n, m.Finite (x n))
    {b : ℕ → ℝ} {B : ℝ} (hl : Tendsto b atTop (𝓝 B))
    (hb : ∀ n, Split.localEnergy m.D (coeff p) (x n) ≤ b n) :
    m.Finite u ∧ Split.localEnergy m.D (coeff p) u ≤ B := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  let μ := volume.restrict p.Ω
  let c := m.D.g 0 0
  let M (v : X p.Ω) (a : E 3) := m.D.F 0 0 + ⟪c, v a⟫
  let f (v : X p.Ω) (a : E 3) := m.D.F (coeff p a) (v a) - M v a
  let g (a : E 3) := m.D.g (coeff p a) (u a) - c
  have hi (v : X p.Ω) : Integrable (M v) μ := (integrable_const _).add
    (Integrable.const_inner (𝕜 := ℝ) c ((Lp.memLp v).integrable (by norm_num)))
  have hp (v : X p.Ω) (a) : 0 ≤ f v a := by
    have h := m.D.support (coeff p a) 0 (v a)
    rw [sub_zero, m.D.zero, m.D.origin] at h
    exact sub_nonneg.2 ((le_add_of_nonneg_right
      (mul_nonneg (half_pos m.D.pos).le (sq_nonneg _))).trans h)
  have hv (n) : Integrable (f (x n)) μ := (hf n).sub (hi _)
  have hm := m.coeff_meas.prodMk (Lp.aestronglyMeasurable u)
  have hfm : AEStronglyMeasurable (f u) μ :=
    (m.D.value.comp_aestronglyMeasurable hm).sub (hi _).aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ :=
    (m.D.field.comp_aestronglyMeasurable hm).sub aestronglyMeasurable_const
  let D (n : ℕ) := {a | ‖hgm.mk g a‖ ≤ n}
  have hd (n) : MeasurableSet (D n) := measurableSet_le hgm.measurable_mk.norm measurable_const
  have hlim : Tendsto (fun n => ∫ a, M (x n) a ∂μ) atTop (𝓝 (∫ a, M u a ∂μ)) := by
    let v : X p.Ω := (memLp_const (μ := μ) (p := 2) c).toLp _
    have he (z : X p.Ω) : (∫ a, M z a ∂μ) = (∫ _ : E 3, m.D.F 0 0 ∂μ) + ⟪z, v⟫ := by
      unfold M μ
      rw [integral_add (integrable_const _) (Integrable.const_inner (𝕜 := ℝ) c
        ((Lp.memLp z).integrable (by norm_num))), real_inner_comm v z, L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [(memLp_const (μ := μ) (p := 2) c).coeFn_toLp] with a ha
      change ⟪c, z a⟫ = ⟪v a, z a⟫
      exact congrArg (fun b => ⟪b, z a⟫) ha.symm
    simp only [he]
    exact (hw v).const_add _
  let K := B - ∫ a, M u a ∂μ
  have aux (j) : Integrable ((D j).indicator (f u)) μ ∧
      (∫ a, (D j).indicator (f u) a ∂μ) ≤ K := by
    have ht : MemLp ((D j).indicator g) 2 μ := by
      refine MemLp.of_bound (hgm.indicator (hd j)) j ?_
      filter_upwards [hgm.ae_eq_mk] with a ha
      by_cases h : a ∈ D j
      · rw [indicator_of_mem h, ha]; exact h
      · rw [indicator_of_notMem h, norm_zero]; positivity
    let w : X p.Ω := ht.toLp _
    let F (n : ℕ) (a : E 3) := f (x n) a + ⟪(u - x n) a, w a⟫
    have hF (n) : Integrable (F n) μ := (hv n).add (L2.integrable_inner (𝕜 := ℝ) _ _)
    have hle (n) : ∀ᵐ a ∂μ, (D j).indicator (f u) a ≤ F n a := by
      filter_upwards [ht.coeFn_toLp, Lp.coeFn_sub u (x n)] with a ha hv'
      unfold F w
      rw [ha, hv', Pi.sub_apply]
      by_cases h : a ∈ D j
      · rw [indicator_of_mem h, indicator_of_mem h]
        have h₀ := m.D.support (coeff p a) (u a) (x n a)
        have h₁ := (le_add_of_nonneg_right
          (mul_nonneg (half_pos m.D.pos).le (sq_nonneg _))).trans h₀
        unfold f M g c
        rw [real_inner_comm _ (u a - x n a), inner_sub_left, inner_sub_right, inner_sub_right]
        rw [inner_sub_right] at h₁
        linarith only [h₁]
      · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_right, add_zero]
        exact hp _ _
    have hj : Integrable ((D j).indicator (f u)) μ := by
      refine (hF 0).mono' (hfm.indicator (hd j)) ?_
      filter_upwards [hle 0] with a ha
      refine (Real.norm_of_nonneg ?_).trans_le ha
      by_cases h : a ∈ D j <;> simp [h, hp]
    refine ⟨hj, ge_of_tendsto ((hl.sub hlim).add
      ((tendsto_const_nhds (x := ⟪u, w⟫)).sub (hw w))) ?_ |>.trans ?_⟩
    · filter_upwards with n
      refine (integral_mono_ae hj (hF n) (hle n)).trans ?_
      unfold F
      rw [integral_add (hv n) (L2.integrable_inner (𝕜 := ℝ) _ _), ← L2.inner_def, inner_sub_left]
      unfold f
      rw [integral_sub (hf n) (hi _)]
      exact add_le_add (sub_le_sub (hb n) le_rfl) le_rfl
    · simp [K]
  have hD : Monotone D := by
    intro i j h a ha
    exact (show ‖hgm.mk g a‖ ≤ i from ha).trans (Nat.cast_le.2 h)
  obtain ⟨hfi, hle⟩ := exhausted hfm (hp u) D hD (fun a => exists_nat_ge ‖hgm.mk g a‖) aux
  have hu : m.Finite u := (hfi.add (hi u)).congr (ae_of_all _ fun a => sub_add_cancel _ _)
  unfold f K at hle
  rw [integral_sub hu (hi _)] at hle
  refine ⟨hu, ?_⟩
  unfold Split.localEnergy
  unfold μ at hle
  linarith only [hle]

private theorem compact_tests {x : ℕ → H Ω} {A : ℝ} (ha : ∀ n, ‖x n‖ ≤ A)
    (hw : ∀ w, Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 0)) {S : Set (H Ω)} (hs : IsCompact S)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ w ∈ S, |⟪x n, w⟫| ≤ ε := by
  obtain ⟨δ, hd, hδ⟩ := exists_pos_mul_lt (half_pos he) A
  obtain ⟨D, hf, h⟩ := Metric.totallyBounded_iff.1 hs.totallyBounded δ hd
  have ht : ∀ᶠ n in atTop, ∀ w ∈ D, |⟪x n, w⟫| < ε / 2 := hf.eventually_all.2 fun w _ =>
    (hw w).abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using half_pos he))
  filter_upwards [ht] with n hn w hw
  obtain ⟨v, hv, hdist⟩ := mem_iUnion₂.1 (h hw)
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  have h' := (abs_real_inner_le_norm (x n) (w - v)).trans (mul_le_mul (ha n)
    ((dist_eq_norm w v).symm.trans_le (Metric.mem_ball.1 hdist).le) (norm_nonneg _) hA)
  rw [inner_sub_right] at h'
  exact (abs_le.2 (by constructor <;> linarith only [hδ, (abs_le.1 h').1, (abs_le.1 h').2,
    (abs_lt.1 (hn v hv)).1, (abs_lt.1 (hn v hv)).2]))

private theorem compact_value (hΩ : IsBoundedC2Domain Ω) {v : ℕ → V Ω} {A : ℝ}
    (ha : ∀ n, ‖v n‖ ≤ A) (hw : ∀ w, Tendsto (fun n => ⟪value Ω (v n), w⟫) atTop (𝓝 0)) :
    Tendsto (fun n => value Ω (v n)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  obtain ⟨C, hc, h⟩ := sampling hΩ
  have hb (n) : ‖value Ω (v n)‖ ^ 2 + dirichlet (v n) ≤ A ^ 2 :=
    (norm_sq (v n)).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
  have hval (n) : ‖value Ω (v n)‖ ≤ A := (sq_le_sq₀ (norm_nonneg _) hA).1
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hb n))
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  obtain ⟨r, hr, hr'⟩ := exists_pos_mul_lt (half_pos (sq_pos_of_pos he)) (C * A ^ 2)
  let t := min r 1
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hr one_pos, min_le_right _ _⟩
  obtain ⟨S, hs, -, hh⟩ := h t ht
  obtain ⟨δ, hd, hδ⟩ := exists_pos_mul_lt (half_pos (sq_pos_of_pos he))
    (C * (volume.real Ω + A ^ 2))
  filter_upwards [compact_tests hval hw hs hd] with n hn
  let u := value Ω (v n)
  have hi : IntegrableOn (fun a => 1 + u a ^ 2) Ω :=
    (integrable_const _).add (Lp.memLp u).integrable_sq
  have h₁ : (∫ a in Ω, |u a|) ≤ volume.real Ω + A ^ 2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi ?_).trans ?_
    · filter_upwards with a
      change |u a| ≤ 1 + u a ^ 2
      nlinarith [sq_abs (u a), sq_nonneg (|u a| - 1)]
    · have h₂ : (∫ a in Ω, u a ^ 2) = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [sq, Real.inner_apply]
      rw [integral_add (integrable_const _) (Lp.memLp u).integrable_sq, setIntegral_const,
        smul_eq_mul, mul_one, h₂]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hval n) 2)
  have h₂ : t ^ 2 * dirichlet (v n) ≤ r * A ^ 2 := by
    have h₃ : t ^ 2 ≤ r := by nlinarith [ht.1, ht.2, show t ≤ r from min_le_left _ _]
    exact mul_le_mul h₃ ((le_add_of_nonneg_left (sq_nonneg _)).trans (hb n))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hr.le
  have h₃ := (hh (v n) δ hd.le hn).trans (mul_le_mul_of_nonneg_left
    (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hd.le)) hc.le)
  rw [dist_zero_right]
  exact lt_of_not_ge fun h₄ => by
    linarith only [pow_le_pow_left₀ he.le h₄ 2, h₃, hr', hδ]

private theorem interaction_limit (m : Model p) {x : ℕ → X p.Ω} {u : X p.Ω}
    {A : ℝ} (ha : ∀ n, ‖x n‖ ≤ A)
    (hw : ∀ w, Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 ⟪u, w⟫)) :
    Tendsto (fun n => ⟪x n, m.L (x n)⟫) atTop (𝓝 ⟪u, m.L u⟫) := by
  let L := m.T.comp (coord p.Ω 0)
  let v (n) := L (x n - u)
  have ha' (n) : ‖v n‖ ≤ ‖L‖ * (A + ‖u‖) := (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (ha n) le_rfl))
      (norm_nonneg _))
  have hw' (w) : Tendsto (fun n => ⟪value p.Ω (v n), w⟫) atTop (𝓝 0) := by
    let b := L.adjoint ((value p.Ω).adjoint w)
    have h := (hw b).sub_const ⟪u, b⟫
    rw [sub_self] at h
    refine h.congr fun n => ?_
    rw [← inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right]
    exact ContinuousLinearMap.adjoint_inner_right L _ _
  have hl := compact_value m.dom ha' hw'
  let c := coord p.Ω 0
  let y := value p.Ω (m.T (c u))
  have hy : Tendsto (fun n => value p.Ω (m.T (c (x n)))) atTop (𝓝 y) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa only [v, L, c, y, ContinuousLinearMap.comp_apply, map_sub] using
      tendsto_zero_iff_norm_tendsto_zero.1 hl
  have hh := paired (fun n => ((c.le_opNorm (x n)).trans
    (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)))) (weak_image hw c) hy
  simp only [m.L_inner]
  exact hh.const_mul _

/-- For bounded weak convergence of finite-energy states and a converging sequence of
upper bounds, the limiting state has finite energy bounded by the limiting upper bound. -/
theorem energy_lower (m : Model p) {x : ℕ → X p.Ω} {u : X p.Ω}
    {A : ℝ} (ha : ∀ n, ‖x n‖ ≤ A) (hw : ∀ w, Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 ⟪u, w⟫))
    (hf : ∀ n, m.Finite (x n)) {b : ℕ → ℝ} {B : ℝ} (hl : Tendsto b atTop (𝓝 B))
    (hb : ∀ n, m.energy (x n) ≤ b n) : m.Finite u ∧ m.energy u ≤ B := by
  have h := hl.add ((interaction_limit m ha hw).div_const 2)
  have hb' (n) := sub_le_iff_le_add.1 (hb n)
  obtain ⟨h₁, h₂⟩ := local_lower m hw hf h hb'
  exact ⟨h₁, sub_le_iff_le_add.2 h₂⟩

namespace Fluxes

variable {e : Evolution F} (h : Fluxes e)

/-- Sum of the seven integrated squares on the cylinder through `t`. -/
def spent (t : ℝ) := ∑ i, ∫ w, h.d i w ^ 2 ∂cylinder p.Ω t

private theorem grid_squares (hq : p.ExistenceHypotheses q) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑ i, ∫ w, h.c i n w ^ 2 ∂cylinder p.Ω t) ≤
      (h.grid n).τ * ∑ j ∈ Finset.range ((h.grid n).index t), (h.grid n).cost j := by
  let s := h.grid n
  let k := s.index t
  have hr := s.rounds ht
  have hb : cylinder p.Ω (k * s.τ) ≤ cylinder p.Ω T := cylinder_mono hr.2.2.1
  have hi (i) : (∫ w, h.c i n w ^ 2 ∂cylinder p.Ω t) ≤
      s.τ * ∑ j ∈ Finset.range k, entry s i j (component p.Ω i (s.y j)) := by
    refine (integral_mono_measure (cylinder_mono hr.1) (ae_of_all _ fun _ => sq_nonneg _)
      ((Lp.memLp (h.c i n)).integrable_sq.mono_measure hb)).trans_eq ?_
    refine Eq.trans (integral_congr_ae ?_) (grid_cost hq s i hr.2.2.2).2
    filter_upwards [(h.c_eq i n).filter_mono (ae_mono hb), (h.a_eq i n).filter_mono (ae_mono hb)]
      with w hw ha
    have hp : 0 ≤ weight s i w := ((weight_bound hq s i).choose_spec.2 _).1
    change h.c i n w = observation s i w * h.a i n w at hw
    change h.a i n w = √(weight s i w) at ha
    rw [hw, ha, mul_pow, Real.sq_sqrt hp, mul_comm]
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum, Finset.sum_comm] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => (costs hq s j).2) s.pos.le)

private theorem mixed_limit (i : Term) {t : ℝ} (ht : t ≤ T) :
    Tendsto (fun n => ∫ w, (2 * h.c i n w * h.d i w - h.d i w ^ 2) ∂cylinder p.Ω t)
      atTop (𝓝 (∫ w, h.d i w ^ 2 ∂cylinder p.Ω t)) := by
  have hs : MeasurableSet (slab t) := measurableSet_Ioc.preimage measurable_fst
  have hi := (Lp.memLp (h.d i)).indicator hs.nullMeasurableSet
  let v := hi.toLp _
  have he (u : Q p.Ω T) : ⟪u, v⟫ = ∫ w, u w * h.d i w ∂cylinder p.Ω t := by
    rw [pairing EventuallyEq.rfl hi.coeFn_toLp, ← restrict_slab ht, ← integral_indicator hs]
    simp only [indicator_mul_right]
  have hl := h.weak i v
  simp only [he, ← sq] at hl
  let D := ∫ w, h.d i w ^ 2 ∂cylinder p.Ω t
  have ht' : 2 * D - D = D := by ring
  have hh := (hl.const_mul 2).sub_const D
  rw [ht'] at hh
  refine hh.congr fun n => ?_
  have hc : Integrable (fun w => h.c i n w * h.d i w) (cylinder p.Ω t) :=
    ((Lp.memLp (h.c i n)).integrable_mul (Lp.memLp (h.d i))).mono_measure (cylinder_mono ht)
  have hd := (Lp.memLp (h.d i)).integrable_sq.mono_measure (cylinder_mono ht)
  simp only [mul_assoc (2 : ℝ), D]
  rw [integral_sub (hc.const_mul 2) hd, integral_const_mul]

/-- Under the existence hypotheses, at each time on the closed interval the state has finite
energy and its energy plus all seven integrated squares is bounded by the initial energy. -/
theorem decrease (hq : p.ExistenceHypotheses q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    m.Finite (e.u t) ∧ m.energy (e.u t) + h.spent t ≤ m.energy z := by
  let s := h.grid
  let x (n) := path (s n) t
  let d (i : Term) (n) (w) := 2 * h.c i n w * h.d i w - h.d i w ^ 2
  let S (n) := ∑ i, ∫ w, d i n w ∂cylinder p.Ω t
  have hs : Tendsto S atTop (𝓝 (h.spent t)) :=
    tendsto_finsetSum Finset.univ fun i _ => h.mixed_limit i ht.2
  have he (n) : m.energy (x n) ≤ m.energy ((s n).x 0) - S n := by
    have hcmp (i : Term) : (∫ w, d i n w ∂cylinder p.Ω t) ≤
        ∫ w, h.c i n w ^ 2 ∂cylinder p.Ω t := by
      have hc := (Lp.memLp (h.c i n)).mono_measure (cylinder_mono ht.2)
      have hd := (Lp.memLp (h.d i)).mono_measure (cylinder_mono ht.2)
      have hi : Integrable (fun w => 2 * h.c i n w * h.d i w) (cylinder p.Ω t) :=
        (hc.const_mul 2).integrable_mul hd
      refine integral_mono (hi.sub hd.integrable_sq) hc.integrable_sq ?_
      intro w
      change 2 * h.c i n w * h.d i w - h.d i w ^ 2 ≤ h.c i n w ^ 2
      linarith only [sq_nonneg (h.c i n w - h.d i w)]
    have h₁ : S n ≤ _ := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hcmp i).trans
      (h.grid_squares hq n ht)
    have h₂ := (s n).decrease ((s n).index t)
    exact le_sub_iff_add_le.2 ((add_le_add le_rfl h₁).trans
      ((le_add_of_nonneg_right (mul_nonneg (half_pos (add_pos_of_pos_of_nonneg m.D.pos
        (norm_nonneg _))).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans h₂))
  have hw (w) : Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 ⟪e.u t, w⟫) :=
    (e.weak t ht w).comp h.mono.tendsto_atTop
  have hi : Tendsto (fun n => m.energy ((s n).x 0)) atTop (𝓝 (m.energy z)) :=
    F.initial_energy.comp (e.mono.comp h.mono).tendsto_atTop
  obtain ⟨hf, hb⟩ := energy_lower m (fun n => Real.le_sqrt_of_sq_le
    ((F.bounds (e.r (h.r n))).1 _)) hw (fun n => (s n).finite _) (hi.sub hs) he
  exact ⟨hf, le_sub_iff_add_le.1 hb⟩

set_option maxHeartbeats 550000 in
-- The finite sum specializes to two projected gradients and a potential difference.
/-- Under the existence hypotheses, the limiting sum of squares agrees almost everywhere on the
cylinder with the dissipation of the model. -/
theorem dissipation_eq (hq : p.ExistenceHypotheses q) : p.dissipation (e.rep 0) (e.rep 1)
    (fun i t x => project (derivative p.Ω 0 i) e.Z (t, x))
    (fun i t x => project (derivative p.Ω 1 i) e.Z (t, x))
    (fun i t x => project (derivative p.Ω 0 i) e.Y (t, x)) =ᵐ[cylinder p.Ω T]
    fun w => ∑ i, h.d i w ^ 2 := by
  filter_upwards [ae_all_iff.2 h.d_eq, ae_all_iff.2 h.b_eq, e.gap_ae,
    ae_all_iff.2 e.second_gradient] with w hd hb hg hz
  have aux (i : Term) : h.d i w ^ 2 = factor p i (e.rep 0 w.1 w.2) *
      project (component p.Ω i) e.Y w ^ 2 := by
    have aux' (x y : ℝ) (hy : 0 ≤ y) : (x * √y) ^ 2 = y * x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hy, mul_comm]
    simp only [hd i, hb i]
    exact aux' _ _ (nonneg hq i _)
  simp only [Fintype.sum_option, Fintype.sum_sum_type, aux, factor, component, hg, hz,
    ← Finset.mul_sum, Params.dissipation]
  have aux' (a b c x y : ℝ) : a + b + c * (x - y) ^ 2 = c * (y - x) ^ 2 + (a + b) := by
    ring
  exact aux' _ _ _ _ _

end Fluxes

/-! ## The two scalar balances -/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)

/-- Test only component `j` of the graph pair. -/
def test (j : Fin 2) (v : V Ω) : Fields Ω := PiLp.single 2 j v

/-- Pairing a state against a single-component graph test amounts to testing that
component of the state against the value of the scalar test. -/
theorem test_inner (j : Fin 2) (v : V Ω) (x : X Ω) :
    ⟪x, inclusion Ω (test j v)⟫ = ⟪coord Ω j x, value Ω v⟫ := by
  rw [inner_pair, ← field_coord, ← field_coord]
  have h (i) : field Ω i (test j v) = if i = j then value Ω v else 0 := by
    change value Ω (test j v i) = _
    by_cases e : i = j <;> simp [test, PiLp.single_apply, e]
  simp only [h]
  fin_cases j <;> simp

/-- A globally continuous function is essentially bounded on the bounded connected regular `C²`
domain. -/
theorem test_bound (hΩ : IsBoundedC2Domain Ω) {f : E 3 → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ᵐ a ∂volume.restrict Ω, |f a| ≤ C := by
  obtain ⟨C, hC⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, (ae_restrict_mem (domain hΩ).1.measurableSet).mono fun x hx =>
    hC x (subset_closure hx)⟩

set_option maxHeartbeats 420000 in
-- Each derivative is projected through the scalar and pair graph spaces.
private theorem test_components (hΩ : IsBoundedC2Domain Ω) {ζ : E 3 → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (j : Fin 2) :
    let u := test j (smooth hΩ.2.1 ⟨ζ, hζ⟩)
    (∀ i, ∃ C : ℝ, ∀ᵐ a ∂volume.restrict Ω, |component Ω i u a| ≤ C) ∧
    (⇑(gap Ω u) =ᵐ[volume.restrict Ω] fun a => if j = 0 then ζ a else -ζ a) ∧
    ∀ k i, ⇑(derivative Ω k i u) =ᵐ[volume.restrict Ω]
      fun a => if k = j then partialDeriv i ζ a else 0 := by
  let v := smooth hΩ.2.1 ⟨ζ, hζ⟩
  let u := test j v
  have hv : ⇑(value Ω v) =ᵐ[volume.restrict Ω] ζ := (smooth_weak hΩ.2.1 hζ).1.coeFn_toLp
  have hg : ⇑(gap Ω u) =ᵐ[volume.restrict Ω] fun a => if j = 0 then ζ a else -ζ a := by
    change ⇑(value Ω (u 0 - u 1)) =ᵐ[volume.restrict Ω] _
    fin_cases j
    · simpa [u, test, PiLp.single_apply] using hv
    · have e : ⇑(-(value Ω v)) =ᵐ[volume.restrict Ω] fun a => -ζ a :=
        (Lp.coeFn_neg (value Ω v)).trans hv.neg
      simpa [u, test, PiLp.single_apply] using e
  have hd (k i) : ⇑(derivative Ω k i u) =ᵐ[volume.restrict Ω]
      fun a => if k = j then partialDeriv i ζ a else 0 := by
    change ⇑(grad Ω i (u k)) =ᵐ[volume.restrict Ω] _
    by_cases e : k = j
    · have h : ⇑(grad Ω i v) =ᵐ[volume.restrict Ω] partialDeriv i ζ :=
        ((smooth_weak hΩ.2.1 hζ).2 i).1.coeFn_toLp
      simpa [u, test, PiLp.single_apply, e] using h
    · have hz : ⇑(0 : H Ω) =ᵐ[volume.restrict Ω] fun _ => 0 := Lp.coeFn_zero ℝ 2 _
      simpa [u, test, PiLp.single_apply, e] using hz
  refine ⟨?_, hg, hd⟩
  have aux (k i) : ∃ C : ℝ, ∀ᵐ a ∂volume.restrict Ω, |derivative Ω k i u a| ≤ C := by
    have hc : Continuous (partialDeriv i ζ) :=
      (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C, hC⟩ := test_bound hΩ hc
    refine ⟨|C|, ?_⟩
    filter_upwards [hC, hd k i] with a ha he
    rw [he]
    split
    · exact ha.trans (le_abs_self _)
    · rw [abs_zero]; exact abs_nonneg _
  rintro (_ | (i | i))
  · obtain ⟨C, hC⟩ := test_bound hΩ hζ.continuous
    refine ⟨C, ?_⟩
    filter_upwards [hC, hg] with a ha he
    change |gap Ω u a| ≤ C
    rw [he]; split <;> simpa only [abs_neg] using ha
  · exact aux 0 i
  · exact aux 1 i

namespace Fluxes

variable {e : Evolution F} (h : Fluxes e)

set_option maxHeartbeats 460000 in
-- The combined balance is expressed using the representatives of all test projections.
private theorem balance_integral (hq : p.ExistenceHypotheses q) {t : ℝ} (ht : t ∈ Icc 0 T)
    {ζ : E 3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (j : Fin 2) :
    let v := test j (smooth m.dom.2.1 ⟨ζ, hζ⟩)
    (∫ a in p.Ω, e.rep j t a * ζ a) = ⟪coord p.Ω j z, value p.Ω (v j)⟫ -
      ∫ w, ∑ i, h.flux i w * component p.Ω i v w.2 ∂cylinder p.Ω t := by
  let f := smooth m.dom.2.1 ⟨ζ, hζ⟩
  let v := test j f
  have hv := (test_components m.dom hζ j).1
  have hm (i) : Integrable (fun w => h.flux i w * component p.Ω i v w.2) (cylinder p.Ω t) := by
    obtain ⟨C, hC⟩ := hv i
    have hi := (h.integrable i).mono_measure (cylinder_mono ht.2)
    have hc : AEStronglyMeasurable (fun w => component p.Ω i v w.2) (cylinder p.Ω t) :=
      (Lp.aestronglyMeasurable _).comp_snd
    refine ((hi.norm).mul_const C).mono' (hi.aestronglyMeasurable.mul hc) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hC] with w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have hh := h.balance hq v hv ht
  rw [test_inner, test_inner] at hh
  have hf : ⇑(value p.Ω f) =ᵐ[volume.restrict p.Ω] ζ := (smooth_weak m.dom.2.1 hζ).1.coeFn_toLp
  change (∫ a in p.Ω, e.rep j t a * ζ a) = ⟪coord p.Ω j z, value p.Ω (v j)⟫ - _
  rw [← pairing (e.slice j t) hf, show v j = f from PiLp.single_eq_same _ _ _,
    integral_finsetSum _ (fun i _ => hm i)]
  exact hh

/-- Under the existence hypotheses the exchange flux equals the negative of the source almost
everywhere on the cylinder. -/
theorem source_eq (hq : p.ExistenceHypotheses q) : h.flux none =ᵐ[cylinder p.Ω T]
    fun w => -p.source (e.rep 0 w.1) (e.rep 1 w.1) w.2 := by
  filter_upwards [h.flux_eq hq none, e.gap_ae] with w hw hg
  simp only [hw, factor, component, hg, Params.source]
  ring

set_option maxHeartbeats 1350000 in
-- The scalar weak equations specialize all seven projections at the two test components.
include h in
/-- Under the existence hypotheses the state and projected gradients give a weak solution for
any initial data representing the given initial state. -/
theorem solution (hq : p.ExistenceHypotheses q) {f g : E 3 → ℝ}
    (hf : ⇑(coord p.Ω 0 z) =ᵐ[volume.restrict p.Ω] f)
    (hg : ⇑(coord p.Ω 1 z) =ᵐ[volume.restrict p.Ω] g) :
    p.IsWeakSolution T f g (e.rep 0) (e.rep 1)
      (fun i t x => project (derivative p.Ω 0 i) e.Z (t, x))
      (fun i t x => project (derivative p.Ω 1 i) e.Z (t, x))
      (fun i t x => project (derivative p.Ω 0 i) e.Y (t, x)) := by
  have hm (i) : h.flux (some (.inl i)) =ᵐ[cylinder p.Ω T] fun w =>
      p.m (e.rep 0 w.1 w.2) * project (derivative p.Ω 0 i) e.Y w := h.flux_eq hq _
  have hn (i) : h.flux (some (.inr i)) =ᵐ[cylinder p.Ω T] fun w => p.n (e.rep 0 w.1 w.2) *
      (project (derivative p.Ω 1 i) e.Z w - p.χ * project (derivative p.Ω 0 i) e.Z w) := by
    filter_upwards [h.flux_eq hq (some (.inr i)), e.second_gradient i] with w hw he
    simp only [hw, factor, component, he]
  have hs := h.source_eq hq
  refine ⟨e.state_mem 0, e.state_mem 1, e.potential_mem, e.continuous_rep 0, e.continuous_rep 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h₀ := e.slice 0 0
    rw [e.initial] at h₀
    exact h₀.symm.trans hf
  · have h₀ := e.slice 1 0
    rw [e.initial] at h₀
    exact h₀.symm.trans hg
  · intro i
    simp only [IntegrableOn, ← cylinder_eq]
    exact (h.integrable _).congr (hm i)
  · intro i
    simp only [IntegrableOn, ← cylinder_eq]
    exact (h.integrable _).congr (hn i)
  · simp only [IntegrableOn, ← cylinder_eq]
    apply (h.integrable none).neg.congr
    filter_upwards [hs] with w hw
    simp only [Pi.neg_apply, hw, neg_neg]
  · intro t ht ζ hζ
    let v := test 0 (smooth m.dom.2.1 ⟨ζ, hζ⟩)
    have he := h.balance_integral hq ht hζ 0
    have hv : ⇑(value p.Ω (v 0)) =ᵐ[volume.restrict p.Ω] ζ := by
      rw [show v 0 = smooth m.dom.2.1 ⟨ζ, hζ⟩ from PiLp.single_eq_same _ _ _]
      exact (smooth_weak m.dom.2.1 hζ).1.coeFn_toLp
    simp only [← pairing hf hv, ← cylinder_eq]
    refine he.trans (congrArg (⟪coord p.Ω 0 z, value p.Ω (v 0)⟫ - ·) (integral_congr_ae ?_))
    obtain ⟨-, h₀, hd⟩ := test_components m.dom hζ 0
    refine Filter.Eventually.filter_mono (ae_mono (cylinder_mono ht.2)) ?_
    filter_upwards [hs, ae_all_iff.2 hm, Measure.quasiMeasurePreserving_snd.ae h₀,
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun k => ae_all_iff.2 (hd k))]
      with w hw h₁ h₂ h₃
    simp only [Fintype.sum_option, Fintype.sum_sum_type, component, h₁, h₂, h₃, hw,
      ↓reduceIte, one_ne_zero, mul_zero, Finset.sum_const_zero,
      add_zero, mul_assoc, ← Finset.mul_sum]
    ring
  · intro t ht ζ hζ
    let v := test 1 (smooth m.dom.2.1 ⟨ζ, hζ⟩)
    have he := h.balance_integral hq ht hζ 1
    have hv : ⇑(value p.Ω (v 1)) =ᵐ[volume.restrict p.Ω] ζ := by
      rw [show v 1 = smooth m.dom.2.1 ⟨ζ, hζ⟩ from PiLp.single_eq_same _ _ _]
      exact (smooth_weak m.dom.2.1 hζ).1.coeFn_toLp
    simp only [← pairing hg hv, ← cylinder_eq]
    refine he.trans (congrArg (⟪coord p.Ω 1 z, value p.Ω (v 1)⟫ - ·) (integral_congr_ae ?_))
    obtain ⟨-, h₀, hd⟩ := test_components m.dom hζ 1
    refine Filter.Eventually.filter_mono (ae_mono (cylinder_mono ht.2)) ?_
    filter_upwards [hs, ae_all_iff.2 hn, Measure.quasiMeasurePreserving_snd.ae h₀,
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun k => ae_all_iff.2 (hd k))]
      with w hw h₁ h₂ h₃
    simp only [Fintype.sum_option, Fintype.sum_sum_type, component, h₁, h₂, h₃, hw,
      ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
      Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum]
    ring

end Fluxes

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.LowerBound

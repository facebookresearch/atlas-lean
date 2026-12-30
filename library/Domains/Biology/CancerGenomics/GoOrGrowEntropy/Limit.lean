/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Compactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.NatFloor
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time grids for the entropy approximation

Use the new state on each half-open interval `[ih,(i+1)h)`. Its reaction terms use the old
values of the cross variables. The difference of the test values at the two ends of a cell
accounts for the full time derivative, not a sampled difference quotient.
-/

open MeasureTheory Set Filter Topology Real
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

variable {n k : ℕ} {M : EntropyModel n} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}

section Grid

private lemma cell_index (hh : 0 < h) {i : ℕ} {t : ℝ}
    (ht : t ∈ Ico (i * h) ((i + 1 : ℕ) * h)) : ⌊t / h⌋₊ = i := by
  have ht₀ := (mul_nonneg (Nat.cast_nonneg i) hh.le).trans ht.1
  refine (Nat.floor_eq_iff (div_nonneg ht₀ hh.le)).mpr ⟨(le_div_iff₀ hh).mpr ht.1, ?_⟩
  exact (div_lt_iff₀ hh).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using ht.2)

private lemma grid_integral_aux (hh : 0 < h) (f : ℕ → ℝ) (N : ℕ) :
    IntegrableOn (fun t : ℝ => f ⌊t / h⌋₊) (Ico 0 (N * h)) ∧
    (∫ t in Ico (0 : ℝ) (N * h), f ⌊t / h⌋₊) = ∑ i ∈ Finset.range N, h * f i := by
  have hle : 0 ≤ (N : ℝ) * h := by positivity
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ico_of_le hle).mp
    simpa only [div_eq_mul_inv, inv_inv, zero_mul] using
      (intervalIntegrable_comp_natFloor f 0 N).comp_mul_right (c := h⁻¹)
  · rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_div (fun x => f ⌊x⌋₊) hh.ne', zero_div,
      mul_div_cancel_right₀ _ hh.ne', intervalIntegral.integral_comp_natFloor_eq_sum,
      smul_eq_mul, Finset.mul_sum]

/-- Exact integral of a scalar step function on a grid with positive spacing `h`, up to `Nh`,
by rescaling `intervalIntegral.integral_comp_natFloor_eq_sum`. -/
theorem grid_integral (hh : 0 < h) (f : ℕ → ℝ) (N : ℕ) :
    IntegrableOn (fun t : ℝ => f ⌊t / h⌋₊) (Ioo 0 (N * h)) ∧
    (∫ t in Ioo (0 : ℝ) (N * h), f ⌊t / h⌋₊) = ∑ i ∈ Finset.range N, h * f i := by
  obtain ⟨hi, he⟩ := grid_integral_aux hh f N
  exact ⟨hi.mono_set Ioo_subset_Ico_self, integral_Ico_eq_integral_Ioo.symm.trans he⟩

private lemma grid_space_integrable_aux {Ω : Set (E n)} (hΩ : IsOpen Ω) (hh : 0 < h)
    {f : ℕ → E n → ℝ} (hf : ∀ i, IntegrableOn (f i) Ω) (N : ℕ) :
    IntegrableOn (fun z : E n × ℝ => f ⌊z.2 / h⌋₊ z.1) (Ω ×ˢ Ico 0 (N * h)) := by
  induction N with
  | zero => simp
  | succ i ih =>
    let J := Ico (i * h) ((i + 1 : ℕ) * h)
    have hj : IsFiniteMeasure (volume.restrict J) :=
      isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
    have hu := Ico_union_Ico_eq_Ico (show (0 : ℝ) ≤ i * h by positivity)
      (show (i : ℝ) * h ≤ (i + 1 : ℕ) * h by push_cast; linarith)
    rw [← hu, prod_union, integrableOn_union]
    refine ⟨ih, ?_⟩
    have hi : IntegrableOn (fun z : E n × ℝ => f i z.1) (Ω ×ˢ J) := by
      unfold IntegrableOn
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hf i).comp_fst _
    exact hi.congr_fun (fun z hz => by simp only [cell_index hh (i := i) hz.2])
      (hΩ.measurableSet.prod measurableSet_Ico)

/-- A grid of spatially integrable fields on an open set defines an integrable cylinder field
on every interval `(0,Nh)` for positive `h`, and its integral is the weighted sum of the slice
integrals. -/
theorem grid_space_integral {Ω : Set (E n)} (hΩ : IsOpen Ω) (hh : 0 < h)
    {f : ℕ → E n → ℝ} (hf : ∀ i, IntegrableOn (f i) Ω) (N : ℕ) :
    IntegrableOn (fun z : E n × ℝ => f ⌊z.2 / h⌋₊ z.1) (Ω ×ˢ Ioo 0 (N * h)) ∧
    (∫ z in Ω ×ˢ Ioo (0 : ℝ) (N * h), f ⌊z.2 / h⌋₊ z.1) =
      ∑ i ∈ Finset.range N, h * ∫ x in Ω, f i x := by
  have hi := (grid_space_integrable_aux hΩ hh hf N).mono_set
    (prod_mono subset_rfl Ioo_subset_Ico_self)
  refine ⟨hi, ?_⟩
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm _ hi]
  exact (grid_integral hh (fun i => ∫ x in Ω, f i x) N).2

private lemma grid_time_aux (hh : 0 < h) (a : ℕ → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (N : ℕ) :
    IntegrableOn (fun t : ℝ => a (⌊t / h⌋₊ + 1) * deriv f t) (Ico 0 (N * h)) ∧
    (∫ t in Ico (0 : ℝ) (N * h), a (⌊t / h⌋₊ + 1) * deriv f t) =
      ∑ i ∈ Finset.range N, a (i + 1) * (f ((i + 1 : ℕ) * h) - f (i * h)) := by
  induction N with
  | zero => simp
  | succ i ih =>
    let J := Ico (i * h) ((i + 1 : ℕ) * h)
    let g (t : ℝ) := a (⌊t / h⌋₊ + 1) * deriv f t
    have hle : (i : ℝ) * h ≤ (i + 1 : ℕ) * h := by push_cast; linarith
    have hu := Ico_union_Ico_eq_Ico (show (0 : ℝ) ≤ i * h by positivity) hle
    have hd : Continuous (deriv f) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply
        (show Continuous (fun _ : ℝ => (1 : ℝ)) from continuous_const)
    have hdiff := hf.differentiable one_ne_zero
    have hI : IntervalIntegrable (deriv f) volume (i * h) ((i + 1 : ℕ) * h) :=
      hd.intervalIntegrable _ _
    have he : EqOn g (fun t => a (i + 1) * deriv f t) J := by
      intro t ht
      simp only [g, cell_index hh (i := i) ht]
    have hc : IntegrableOn (fun t => a (i + 1) * deriv f t) J :=
      ((intervalIntegrable_iff_integrableOn_Ico_of_le hle).mp hI).const_mul (a (i + 1))
    have hi : IntegrableOn g J := hc.congr_fun he.symm measurableSet_Ico
    have hcell : (∫ t in J, g t) = a (i + 1) * (f ((i + 1 : ℕ) * h) - f (i * h)) := by
      rw [setIntegral_congr_fun measurableSet_Ico he, integral_const_mul,
        integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle]
      exact congrArg (a (i + 1) * ·) (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hdiff t).hasDerivAt) hI)
    have hdis : Disjoint (Ico 0 (i * h)) J :=
      Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1
    rw [← hu, integrableOn_union, setIntegral_union hdis measurableSet_Ico ih.1 hi, ih.2,
      Finset.sum_range_succ]
    exact ⟨⟨ih.1, hi⟩, congrArg (_ + ·) hcell⟩

/-- Discrete summation by parts for the right states at positive step `h`. A `C¹` test vanishing
at the last grid point gives the negative time derivative integral and the negative initial term. -/
theorem grid_time_identity (hh : 0 < h) (a : ℕ → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (N : ℕ)
    (hend : f (N * h) = 0) :
    (∑ i ∈ Finset.range N, (a (i + 1) - a i) * f (i * h)) =
      -(∫ t in Ioo (0 : ℝ) (N * h), a (⌊t / h⌋₊ + 1) * deriv f t) - a 0 * f 0 := by
  rw [← integral_Ico_eq_integral_Ioo, (grid_time_aux hh a hf N).2]
  have he := Finset.sum_range_sub (fun i : ℕ => a i * f (i * h)) N
  rw [hend, mul_zero, Nat.cast_zero, zero_mul] at he
  have hsum : (∑ i ∈ Finset.range N, (a (i + 1) - a i) * f (i * h)) +
      (∑ i ∈ Finset.range N, a (i + 1) * (f ((i + 1 : ℕ) * h) - f (i * h))) =
      0 - a 0 * f 0 := by
    rw [← he, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith only [hsum]

end Grid

/-- The three scalar fields, in the order in which their weak identities are stated. -/
inductive Component
  | migrating
  | proliferating
  | tissue
  deriving DecidableEq

/-- The three labels form a finite index set for the simultaneous moment estimates. -/
instance instFintypeComponent : Fintype Component :=
  ⟨{.migrating, .proliferating, .tissue}, by intro c; cases c <;> simp⟩

/-- Value of one component of a state. -/
def State.value (u : M.State K) : Component → E n → ℝ
  | .migrating => u.m
  | .proliferating => u.p
  | .tissue => u.v

/-- Reaction rates evaluated at the new fields, using the old cross variables. -/
noncomputable def State.reaction (o u : M.State K) (c : Component) (x : E n) : ℝ :=
  match c with
  | .migrating => M.P.lam * u.p x - M.P.γ * u.m x
  | .proliferating => M.P.μ * u.p x * (1 - (u.m x + u.p x) - M.P.η₁ * o.v x) -
      M.P.lam * u.p x + M.P.γ * u.m x
  | .tissue => -M.P.α * u.m x * u.v x - M.P.β * o.p x * u.v x + M.P.μv * u.v x * (1 - u.v x)

/-- The spatial integrand of the tested right hand side of one discrete equation. -/
noncomputable def State.testRhs (o u : M.State K) (q : E n → ℝ) (c : Component)
    (ψ : E n → ℝ) (x : E n) : ℝ :=
  o.reaction u c x * ψ x - if c = .migrating then ∑ i, u.flux q i x * M.dx ψ i x else 0

/-- Each component is `C¹` on the domain closure. -/
lemma State.value_smooth (u : M.State K) (c : Component) :
    ContDiffOn ℝ 1 (u.value c) (closure M.Ω) := by
  cases c
  · exact u.cm
  · exact u.cp
  · exact u.cv

private lemma State.energy_dominates (u : M.State K) {x : E n} (hx : x ∈ closure M.Ω) :
    1 + u.m x ≤ u.energy x := by
  obtain ⟨b, hb, he⟩ := M.energy_lower
  exact (le_add_of_nonneg_right (by positivity)).trans (he u x hx)

private lemma flux_control (M : EntropyModel n) :
    ∃ B > 0, ∀ {K : ℝ} (u : M.State K) (q : E n → ℝ) (i : Fin n) (x : E n), x ∈ closure M.Ω →
      |u.flux q i x| ≤ B * (u.energy x + u.dissipation q x) := by
  have hA := pBound_pos M.P M.Ω M.p₀ε
  have hL : 0 < M.L := one_pos.trans_le (one_le_vBound _ _)
  obtain ⟨D, _, hD, _, hb⟩ := (M.diffusion.2 M.A M.L hA hL).2
  refine ⟨D + M.P.c₁ + M.P.c₂, add_pos (add_pos hD M.P.c₁_pos) M.P.c₂_pos, ?_⟩
  intro K u q i x hx
  let a := u.m x * (1 - u.m x / K)
  let F (j) := a * M.dx q j x ^ 2 + u.m x * M.dx u.p j x ^ 2 + u.m x * M.dx u.v j x ^ 2
  have hm := (u.bm x hx).1
  have hv := (u.bv x hx).1
  have ha : 0 ≤ a := mul_nonneg hm (sub_nonneg.mpr ((div_le_one u.pos).mpr (u.bm x hx).2))
  have ham : a ≤ u.m x := mul_le_of_le_one_right hm (sub_le_self _ (div_nonneg hm u.pos.le))
  have hF : F i ≤ u.dissipation q x :=
    Finset.single_le_sum (f := F) (fun j _ => by unfold F; positivity) (Finset.mem_univ i)
  have hi (y : ℝ) (hy : a * y ^ 2 ≤ F i) : a * |y| ≤ u.energy x + u.dissipation q x := by
    have ht : |y| ≤ 1 + y ^ 2 := by
      linarith only [sq_nonneg (|y| - 1), sq_abs y, sq_nonneg y]
    linarith only [mul_le_mul_of_nonneg_left ht ha, ham, hy, hF, u.energy_dominates hx]
  have hq := hi (M.dx q i x) (by
    unfold F
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hp := hi (M.dx u.p i x) (by
    unfold F
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right ham (sq_nonneg _))) (by positivity))
  have hz := hi (M.dx u.v i x) (by
    unfold F
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ham (sq_nonneg _)))
  have hd := hb _ _ _ hm (u.bp x hx) (u.bv x hx)
  have hd₀ := M.d_pos.trans_le (M.lower _ _ _ hm (u.bp x hx) (u.bv x hx))
  have h₁ := M.P.c₁_pos
  have h₂ := M.P.c₂_pos
  have hc : M.P.c₁ * u.v x / (1 + u.v x) ≤ M.P.c₁ :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold State.flux
  dsimp only
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  change |M.D _ _ _ * a * _| + |M.P.c₁ * u.v x / (1 + u.v x) * a * _| +
    |M.P.c₂ * a * _| ≤ _
  simp only [abs_mul, abs_div, abs_of_pos hd₀, abs_of_nonneg ha, abs_of_pos h₁,
    abs_of_nonneg hv, abs_of_pos (show 0 < 1 + u.v x by positivity), abs_of_pos h₂]
  linarith only [mul_le_mul_of_nonneg_right hd.2 (mul_nonneg ha (abs_nonneg (M.dx q i x))),
    mul_le_mul_of_nonneg_left hq hD.le, mul_le_mul_of_nonneg_left hp h₂.le,
    mul_le_mul_of_nonneg_left hz h₁.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg ha (abs_nonneg (M.dx u.v i x)))]

private lemma reaction_control (M : EntropyModel n) :
    ∃ B > 0, ∀ {K : ℝ} (o u : M.State K) (c : Component) (x : E n), x ∈ closure M.Ω →
      |o.reaction u c x| ≤ B * u.energy x := by
  have hA : 0 < M.A := pBound_pos _ _ _
  have hL : 0 < M.L := one_pos.trans_le (one_le_vBound _ _)
  have hμ := M.P.μ_pos
  have hη := M.P.η₁_pos
  have hγ := M.P.γ_pos
  have hl := M.P.lam_pos
  have hα := M.P.α_pos
  have hβ := M.P.β_pos
  have hμv := M.P.μv_pos
  let D := M.P.lam * M.A + M.P.γ
  let F := M.P.μ * M.A * (1 + M.A + M.P.η₁ * M.L)
  let H := M.P.α * M.L + M.P.β * M.A * M.L + M.P.μv * M.L * (1 + M.L)
  have hd : 0 < D := by unfold D; positivity
  have hf : 0 < F := by unfold F; positivity
  have hh : 0 < H := by unfold H; positivity
  refine ⟨D + F + H, by positivity, ?_⟩
  intro K o u c x hx
  have hm := (u.bm x hx).1
  have hp := (u.bp x hx).1
  have hv := (u.bv x hx).1
  have hu := (o.bp x hx).1
  have hw := (o.bv x hx).1
  have hE := u.energy_dominates hx
  have he := u.one_le_energy hx
  have he' := zero_le_one.trans he
  have hlp : M.P.lam * u.p x + M.P.γ * u.m x ≤ D * u.energy x := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (u.bp x hx).2 hl.le,
      mul_le_mul_of_nonneg_left he (mul_pos hl hA).le, mul_le_mul_of_nonneg_left hE hγ.le, hγ]
  cases c with
  | migrating =>
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (mul_nonneg hl.le hp), abs_of_nonneg (mul_nonneg hγ.le hm)]
    exact hlp.trans (mul_le_mul_of_nonneg_right (by linarith) he')
  | proliferating =>
    have hsum : |1 - (u.m x + u.p x) - M.P.η₁ * o.v x| ≤
        (1 + M.A + M.P.η₁ * M.L) * u.energy x := by
      rw [abs_le]
      constructor <;> linarith only [hE, (u.bp x hx).2, hm, hp, mul_nonneg hη.le hw,
        mul_le_mul_of_nonneg_left (o.bv x hx).2 hη.le, mul_le_mul_of_nonneg_left he hA.le,
        mul_le_mul_of_nonneg_left he (mul_pos hη hL).le, mul_pos hη hL, hA]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left (u.bp x hx).2 hμ.le) hsum
      (abs_nonneg _) (mul_pos hμ hA).le
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_mul, abs_of_nonneg (mul_nonneg hμ.le hp), abs_of_nonneg (mul_nonneg hl.le hp),
      abs_of_nonneg (mul_nonneg hγ.le hm)]
    unfold F
    linarith only [hprod, hlp, mul_nonneg hh.le he']
  | tissue =>
    have hmE := (le_add_of_nonneg_left zero_le_one).trans hE
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hmE hα.le) (u.bv x hx).2 hv
      (mul_pos hα (one_pos.trans_le he)).le
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (o.bp x hx).2 hβ.le) (u.bv x hx).2 hv
      (mul_pos hβ hA).le
    have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left (u.bv x hx).2 hμv.le)
      (show |1 - u.v x| ≤ 1 + M.L by rw [abs_le]; constructor <;> linarith [(u.bv x hx).2])
      (abs_nonneg _) (mul_pos hμv hL).le
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    simp only [abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg hm, abs_of_nonneg hv,
      abs_of_pos hβ, abs_of_nonneg hu, abs_of_pos hμv]
    unfold H
    linarith only [h₁, h₂, h₃, mul_nonneg (add_pos hd hf).le he',
      mul_le_mul_of_nonneg_left he (show 0 ≤ M.P.β * M.A * M.L + M.P.μv * M.L * (1 + M.L)
        by positivity)]

private lemma component_control (M : EntropyModel n) :
    ∃ B > 0, ∀ {K : ℝ} (u : M.State K) (c : Component) (x : E n), x ∈ closure M.Ω →
      |u.value c x| ≤ B * u.energy x := by
  have hA : 0 < M.A := pBound_pos _ _ _
  have hL : 0 < M.L := one_pos.trans_le (one_le_vBound _ _)
  refine ⟨1 + M.A + M.L, by positivity, ?_⟩
  intro K u c x hx
  have h : 1 + M.A + M.L ≤ (1 + M.A + M.L) * u.energy x :=
    le_mul_of_one_le_right (by positivity) (u.one_le_energy hx)
  cases c with
  | migrating =>
    rw [State.value, abs_of_nonneg (u.bm x hx).1]
    exact ((le_add_of_nonneg_left zero_le_one).trans (u.energy_dominates hx)).trans
      (le_mul_of_one_le_left (zero_le_one.trans (u.one_le_energy hx)) (by linarith))
  | proliferating =>
    rw [State.value, abs_of_nonneg (u.bp x hx).1]
    exact (u.bp x hx).2.trans ((by linarith : M.A ≤ 1 + M.A + M.L).trans h)
  | tissue =>
    rw [State.value, abs_of_nonneg (u.bv x hx).1]
    exact (u.bv x hx).2.trans ((by linarith : M.L ≤ 1 + M.A + M.L).trans h)

private lemma test_control (M : EntropyModel n) {ψ : E n → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (closure M.Ω)) :
    ∃ B > 0, ∀ x ∈ closure M.Ω, |ψ x| ≤ B ∧ ∀ i, |M.dx ψ i x| ≤ B := by
  have hc := M.domain.2.2.2.1.isCompact_closure
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (hψ.continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl)
  refine ⟨max 1 (max A B), one_pos.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  constructor
  · rw [← Real.norm_eq_abs]
    exact (hA x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro i
  rw [← Real.norm_eq_abs]
  apply ((fderivWithin ℝ ψ (closure M.Ω) x).le_opNorm (EuclideanSpace.single i 1)).trans
  simpa using (hB x hx).trans ((le_max_right A B).trans (le_max_right 1 _))

private lemma tested_bounds (M : EntropyModel n) :
    ∃ B > 0, ∀ {ψ : E n → ℝ} {L : ℝ}, 0 < L →
      (∀ x ∈ closure M.Ω, |ψ x| ≤ L ∧ ∀ i, |M.dx ψ i x| ≤ L) →
      ∀ {K : ℝ} (o u : M.State K) (q : E n → ℝ) (c : Component) (x : E n),
      x ∈ closure M.Ω → |u.value c x * ψ x| ≤ B * L * u.energy x ∧
        |o.testRhs u q c ψ x| ≤ B * L * (u.energy x + u.dissipation q x) := by
  obtain ⟨D, hD, hd⟩ := flux_control M
  obtain ⟨R, hR, hr⟩ := reaction_control M
  obtain ⟨A, hA, ha⟩ := component_control M
  refine ⟨A + R + n * D, by positivity, ?_⟩
  intro ψ L hL hl K o u q c x hx
  have he := zero_le_one.trans (u.one_le_energy hx)
  have hs := u.dissipation_nonneg q hx
  have h₀ := mul_le_mul (ha u c x hx) (hl _ hx).1 (abs_nonneg _) (mul_nonneg hA.le he)
  have h₁ := mul_le_mul (hr o u c x hx) (hl _ hx).1 (abs_nonneg _) (mul_nonneg hR.le he)
  have h₂ : |∑ i, u.flux q i x * M.dx ψ i x| ≤
      n * (D * (u.energy x + u.dissipation q x) * L) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hconst (i : Fin n) : |u.flux q i x * M.dx ψ i x| ≤
        D * (u.energy x + u.dissipation q x) * L := by
      rw [abs_mul]
      exact mul_le_mul (hd u q i x hx) ((hl x hx).2 i) (abs_nonneg _) (by positivity)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hconst i)
  constructor
  · rw [abs_mul]
    linarith only [h₀, show 0 ≤ (R + n * D) * L * u.energy x by positivity]
  unfold State.testRhs
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have h₃ : |if c = .migrating then ∑ i, u.flux q i x * M.dx ψ i x else 0| ≤
      n * (D * (u.energy x + u.dissipation q x) * L) := by
    split
    · exact h₂
    · rw [abs_zero]; positivity
  linarith only [h₁, h₃, show 0 ≤ A * (u.energy x + u.dissipation q x) * L by positivity,
    show 0 ≤ R * u.dissipation q x * L by positivity]

section Moments

/-- The spatial moment of one component of a state against a real test function. -/
noncomputable def State.moment (u : M.State K) (c : Component) (ψ : E n → ℝ) : ℝ :=
  ∫ x in M.Ω, u.value c x * ψ x

/-- A `C¹` test times the value of a state is integrable on the spatial domain. -/
lemma State.integrable_moment (u : M.State K) (c : Component) {ψ : E n → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (closure M.Ω)) :
    IntegrableOn (fun x => u.value c x * ψ x) M.Ω := by
  exact (((u.value_smooth c).continuousOn.mul hψ.continuousOn).integrableOn_compact
    M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure

/-- For two states and `C¹` test and entropy fields on the closure, the tested reaction and
flux integrand is continuous on the closure. -/
lemma State.continuous_testRhs (o u : M.State K) (c : Component) {q ψ : E n → ℝ}
    (hq : ContDiffOn ℝ 1 q (closure M.Ω)) (hψ : ContDiffOn ℝ 1 ψ (closure M.Ω)) :
    ContinuousOn (o.testRhs u q c ψ) (closure M.Ω) := by
  have hm := u.cm.continuousOn
  have hp := u.cp.continuousOn
  have hv := u.cv.continuousOn
  have hop := o.cp.continuousOn
  have hov := o.cv.continuousOn
  have hD : ContinuousOn (fun x => M.D (u.m x) (u.p x) (u.v x)) (closure M.Ω) :=
    M.diffusion.1.continuousOn.comp (hm.prodMk (hp.prodMk hv))
      (fun x hx => ⟨(u.bm x hx).1, (u.bp x hx).1, (u.bv x hx).1⟩)
  have ha : ContinuousOn (fun x => u.m x * (1 - u.m x / K)) (closure M.Ω) := by fun_prop
  have hc : ContinuousOn (fun x => M.P.c₁ * u.v x / (1 + u.v x)) (closure M.Ω) :=
    (continuousOn_const.mul hv).div (continuousOn_const.add hv)
      (fun x hx => (add_pos_of_pos_of_nonneg one_pos (u.bv x hx).1).ne')
  have hr : ContinuousOn (o.reaction u c) (closure M.Ω) := by
    cases c <;> unfold reaction <;> dsimp only <;> fun_prop
  have hf (i) : ContinuousOn (u.flux q i) (closure M.Ω) :=
    (((hD.mul ha).mul (M.dx_continuous hq i)).sub ((hc.mul ha).mul
      (M.dx_continuous u.cv i))).add ((continuousOn_const.mul ha).mul (M.dx_continuous u.cp i))
  unfold testRhs
  by_cases h : c = .migrating
  · simp only [ite_eq_left h]
    apply (hr.mul hψ.continuousOn).sub
    exact continuousOn_finsetSum _ fun i _ => (hf i).mul (M.dx_continuous hψ i)
  · simp only [ite_eq_right h, sub_zero]
    exact hr.mul hψ.continuousOn

/-- For `C¹` test and entropy fields and states with the same cutoff, the absolute moment and
absolute integral of the tested right hand side are bounded by a common model constant times a
positive uniform bound on the test and its coordinate derivatives, times the new energy and the
sum of new energy and loss, respectively. -/
lemma State.integral_estimates (M : EntropyModel n) :
    ∃ B > 0, ∀ {ψ : E n → ℝ} {L : ℝ}, ContDiffOn ℝ 1 ψ (closure M.Ω) → 0 < L →
      (∀ x ∈ closure M.Ω, |ψ x| ≤ L ∧ ∀ i, |M.dx ψ i x| ≤ L) →
      ∀ {K : ℝ} (o u : M.State K) {q : E n → ℝ}, ContDiffOn ℝ 1 q (closure M.Ω) →
      ∀ c : Component, |u.moment c ψ| ≤ B * L * u.total ∧
        |∫ x in M.Ω, o.testRhs u q c ψ x| ≤ B * L * (u.total + u.loss q) := by
  obtain ⟨B, hB, h⟩ := tested_bounds M
  refine ⟨B, hB, ?_⟩
  intro ψ L hψ hL hψ' K o u q hq c
  have hb := h hL hψ' (K := K)
  have hi {f : E n → ℝ} (hf : ContinuousOn f (closure M.Ω)) : IntegrableOn f M.Ω :=
    (hf.integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure
  have he := hi u.energy_continuous
  have hd := hi (u.dissipation_continuous hq)
  constructor
  · unfold moment total
    rw [← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_on (u.integrable_moment c hψ).abs (he.const_mul _)
        M.open_domain.measurableSet (fun x hx => (hb o u q c x (subset_closure hx)).1))
  · unfold total loss
    rw [← integral_add he hd, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_on (hi (o.continuous_testRhs u c hq hψ)).abs ((he.add hd).const_mul _)
        M.open_domain.measurableSet (fun x hx => (hb o u q c x (subset_closure hx)).2))

namespace Trajectory

variable (t : M.Trajectory K h ε δ C φ)

/-- The energy bound at grid index `N`. -/
noncomputable def ceiling (N : ℕ) : ℝ := (t.u 0).total * exp (4 * C * N * h)

/-- Cumulative estimate for the right states, including both their energies and their spatial
losses but without the coefficient penalties. -/
lemma sum_budget (N : ℕ) :
    (∑ i ∈ Finset.range N, h * ((t.u (i + 1)).total + (t.u (i + 1)).loss (t.q i))) ≤
      (N * h + δ⁻¹) * t.ceiling N := by
  have hh := t.step.pos
  have hd := t.margin
  have hc := t.growth
  have he (j : ℕ) := (t.u j).mass_bounds.1.trans (t.u j).mass_bounds.2
  have hunif (i : ℕ) (hi : i ∈ Finset.range N) : (t.u (i + 1)).total ≤ t.ceiling N := by
    have hp := Finset.sum_nonneg (s := Finset.range (i + 1)) (fun j _ => t.cost_nonneg j)
    apply ((le_add_of_nonneg_right hp).trans (t.cumulative (i + 1))).trans
    apply mul_le_mul_of_nonneg_left _ (he 0)
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (by positivity)) hh.le
  have htot : (∑ i ∈ Finset.range N, h * (t.u (i + 1)).total) ≤ N * h * t.ceiling N := by
    have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
      mul_le_mul_of_nonneg_left (hunif i hi) hh.le)
    simpa [mul_assoc] using hsum
  have hloss : (∑ i ∈ Finset.range N, h * (t.u (i + 1)).loss (t.q i)) ≤ δ⁻¹ * t.ceiling N := by
    rw [le_inv_mul_iff₀ hd, Finset.mul_sum]
    apply le_trans _ (t.cumulative N)
    apply le_add_of_nonneg_of_le (he N)
    refine Finset.sum_le_sum fun i _ => ?_
    unfold cost
    rw [← mul_assoc, mul_comm δ h]
    exact le_add_of_nonneg_right (mul_nonneg (mul_pos hh t.penalty).le (sq_nonneg _))
  simp only [mul_add, Finset.sum_add_distrib, add_mul]
  exact add_le_add htot hloss

/-- The moving and proliferating populations and the tissue satisfy the tested step equations
at every grid index. Only the migrating equation includes the coefficient penalty term. -/
lemma test_balance (c : Component) (i : ℕ) (j : Fin k) :
    (t.u (i + 1)).moment c (φ j) - (t.u i).moment c (φ j) =
      h * (∫ x in M.Ω, (t.u i).testRhs (t.u (i + 1)) (t.q i) c (φ j) x) -
        if c = .migrating then h * ε * t.a i j else 0 := by
  let o := t.u i
  let u := t.u (i + 1)
  let q := t.q i
  have hq : ContDiffOn ℝ 1 q (closure M.Ω) := trial_smooth M t.smooth _
  have hu := u.integrable_moment c (t.smooth j)
  have ho := o.integrable_moment c (t.smooth j)
  have hr := ((o.continuous_testRhs u c hq (t.smooth j)).integrableOn_compact
    M.domain.2.2.2.1.isCompact_closure (μ := volume)).mono_set subset_closure
  have he (x) (hx : x ∈ M.Ω) : u.p x - o.p x = h * o.reaction u .proliferating x ∧
      u.v x - o.v x = h * o.reaction u .tissue x := by
    unfold u
    rw [t.advance i]
    exact (update_spec M.P t.step.pos.le t.step.p t.step.v
      (cutoffDensity_mem o.pos (q x)).1.le (o.bp x (subset_closure hx))
      (o.bv x (subset_closure hx))).2.2
  have hres : (∫ x in M.Ω, u.value c x * φ j x - o.value c x * φ j x -
      h * o.testRhs u q c (φ j) x) = -(if c = .migrating then h * ε * t.a i j else 0) := by
    cases c with
    | migrating =>
      apply Eq.trans _ (eq_neg_of_add_eq_zero_left (t.balance i j))
      apply setIntegral_congr_fun M.open_domain.measurableSet
      intro x _
      simp only [State.value, State.testRhs, State.reaction, State.residual, ↓reduceIte, u, o, q,
        Trajectory.q]
      ring
    | proliferating =>
      simp only [State.testRhs, State.value, reduceCtorEq, ↓reduceIte, sub_zero, neg_zero]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      rw [← sub_mul, (he x hx).1, mul_assoc, sub_self]
    | tissue =>
      simp only [State.testRhs, State.value, reduceCtorEq, ↓reduceIte, sub_zero, neg_zero]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      rw [← sub_mul, (he x hx).2, mul_assoc, sub_self]
  have hi : IntegrableOn (fun x => u.value c x * φ j x - o.value c x * φ j x) M.Ω := hu.sub ho
  rw [integral_sub hi (hr.const_mul _), integral_sub hu ho, integral_const_mul] at hres
  unfold State.moment
  unfold o u q at hres
  linarith only [hres]

/-- For a fixed `C¹` test `ψ` there is a positive constant `B` uniform in the other trial
functions, the scheme parameters, the component, and the number of steps. Whenever `ψ` occurs
in the trial family, the absolute initial moment plus its total variation through index `N` is
bounded by `B` times the initial energy and integrated budget bound, plus the accumulated
penalty bound. -/
theorem variation_estimate (M : EntropyModel n) {ψ : E n → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (closure M.Ω)) :
    ∃ B > 0, ∀ {k : ℕ} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}
      (t : M.Trajectory K h ε δ C φ), (∃ j, φ j = ψ) → ∀ c : Component, ∀ N : ℕ,
      |(t.u 0).moment c ψ| + (∑ i ∈ Finset.range N,
        |(t.u (i + 1)).moment c ψ - (t.u i).moment c ψ|) ≤
      B * ((t.u 0).total + (N * h + δ⁻¹) * t.ceiling N) + √(N * h * ε * t.ceiling N) := by
  obtain ⟨A, hA, htest⟩ := State.integral_estimates M
  obtain ⟨L, hL, hl⟩ := test_control M hψ
  let B := A * L
  have hB : 0 < B := mul_pos hA hL
  refine ⟨B, hB, ?_⟩
  intro k K h ε δ C φ t hj c N
  have hb := htest hψ hL hl (K := K)
  change ∀ (o u : M.State K) {q : E n → ℝ}, ContDiffOn ℝ 1 q (closure M.Ω) →
    ∀ c, |u.moment c ψ| ≤ B * u.total ∧
      |∫ x in M.Ω, o.testRhs u q c ψ x| ≤ B * (u.total + u.loss q) at hb
  obtain ⟨j, rfl⟩ := hj
  have h₀ := (hb (t.u 0) (t.u 0) hψ c).1
  have hh := t.step.pos
  have hε := t.penalty
  have hi (i : ℕ) : |(t.u (i + 1)).moment c (φ j) - (t.u i).moment c (φ j)| ≤
      B * (h * ((t.u (i + 1)).total + (t.u (i + 1)).loss (t.q i))) + h * ε * ‖t.a i‖ := by
    have hq : ContDiffOn ℝ 1 (t.q i) (closure M.Ω) := trial_smooth M t.smooth _
    have he := (hb (t.u i) (t.u (i + 1)) hq c).2
    rw [t.test_balance c i j]
    apply (abs_sub _ _).trans
    apply add_le_add
    · rw [abs_mul, abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_left he hh.le).trans_eq (by ring)
    split
    · rw [abs_mul, abs_of_pos (mul_pos hh hε), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (t.a i) j) (mul_pos hh hε).le
    · rw [abs_zero]; positivity
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hp : (∑ i ∈ Finset.range N, h * ε * ‖t.a i‖) ≤ √(N * h * ε * t.ceiling N) :=
    t.penalty_sum N
  linarith only [h₀, hsum, hp, mul_le_mul_of_nonneg_left (t.sum_budget N) hB.le]

end Trajectory

end Moments

/-- A sequence of trajectories with common dissipation and growth constants, bounded initial
energies, steps tending to zero and steps and penalties at most one. Every spatial probe appears
in all sufficiently late trial families. -/
structure Approximation (M : EntropyModel n) (P : M.Probes) where
  /-- Cutoff on each grid. -/
  K : ℕ → ℝ
  /-- Time steps. -/
  h : ℕ → ℝ
  /-- Coefficient penalties. -/
  ε : ℕ → ℝ
  /-- Trial dimensions. -/
  k : ℕ → ℕ
  /-- Trial fields. -/
  φ : ∀ l, Fin (k l) → E n → ℝ
  /-- Uniform dissipation margin. -/
  δ : ℝ
  /-- Uniform growth coefficient. -/
  C : ℝ
  /-- Uniform initial energy bound. -/
  B : ℝ
  /-- The discrete solutions. -/
  path : ∀ l, M.Trajectory (K l) (h l) (ε l) δ C (φ l)
  initial : ∀ l, ((path l).u 0).total ≤ B
  step_le : ∀ l, h l ≤ 1
  penalty_le : ∀ l, ε l ≤ 1
  mesh : Tendsto h atTop (𝓝 0)
  probes : ∀ j, ∀ᶠ l in atTop, ∃ i, φ l i = P.ψ j

namespace Approximation

variable {P : M.Probes} (F : M.Approximation P)

/-- Energy bound through the first grid point strictly past a nonnegative horizon `T`. -/
noncomputable def bound (T : ℝ) := F.B * exp (4 * F.C * (T + 1))

/-- Number of grid cells through the one containing `T ≥ 0`, counting that starting at `T`
when `T` is a grid point. For negative `T` this returns one. -/
noncomputable def count (T : ℝ) (l : ℕ) := ⌊T / F.h l⌋₊ + 1

/-- For a nonnegative time horizon `T`, the end of its last cell lies in `(T,T+1]`. -/
lemma count_bounds {T : ℝ} (hT : 0 ≤ T) (l : ℕ) :
    (F.count T l : ℝ) * F.h l ∈ Ioc T (T + 1) := by
  have hh := (F.path l).step.pos
  have hlo := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (T / F.h l))
  have hhi := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hT hh.le))
  unfold count
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨hlo, by linarith only [hhi, F.step_le l]⟩

/-- Uniform upper bound on the exponential estimate through the last cell of `[0,T]`,
for a nonnegative horizon `T`. -/
lemma ceiling_le {T : ℝ} (hT : 0 ≤ T) (l N : ℕ) (hN : N ≤ F.count T l) :
    (F.path l).ceiling N ≤ F.bound T := by
  have hi := (F.path l).step.pos
  have he := ((F.path l).u 0).mass_bounds
  have hb := (he.1.trans he.2).trans (F.initial l)
  have ht := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hi.le).trans (F.count_bounds hT l).2
  unfold Trajectory.ceiling bound
  apply mul_le_mul (F.initial l) _ (exp_pos _).le hb
  rw [exp_le_exp, mul_assoc (4 * F.C)]
  exact mul_le_mul_of_nonneg_left ht (mul_pos (by norm_num) (F.path l).growth).le

/-- Every state through the last cell of a nonnegative horizon `T` satisfies the common energy
bound, independently of the grid. -/
lemma total_le {T : ℝ} (hT : 0 ≤ T) (l N : ℕ) (hN : N ≤ F.count T l) :
    ((F.path l).u N).total ≤ F.bound T := by
  have hc := (F.path l).cumulative N
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (F.path l).cost_nonneg _)).trans
    (hc.trans (F.ceiling_le hT l N hN))

private lemma variation_bound (c : Component) (j : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, ∀ l, |((F.path l).u 0).moment c (P.ψ j)| + (∑ i ∈ Finset.range (F.count T l),
      |((F.path l).u (i + 1)).moment c (P.ψ j) - ((F.path l).u i).moment c (P.ψ j)|) ≤ B := by
  have hψ : ContDiffOn ℝ 1 (P.ψ j) (closure M.Ω) :=
    (P.smooth j).contDiffOn.of_le (by simp)
  obtain ⟨A, hA, ha⟩ := Trajectory.variation_estimate M hψ
  let V (l) := |((F.path l).u 0).moment c (P.ψ j)| + ∑ i ∈ Finset.range (F.count T l),
    |((F.path l).u (i + 1)).moment c (P.ψ j) - ((F.path l).u i).moment c (P.ψ j)|
  let D := A * (F.B + (T + 1 + F.δ⁻¹) * F.bound T) + √((T + 1) * F.bound T)
  have h : ∀ᶠ l in atTop, V l ≤ D := by
    filter_upwards [F.probes j] with l hl
    have hδ := (F.path l).margin
    have ht := (F.count_bounds hT.le l).2
    have hb := F.ceiling_le hT.le l _ le_rfl
    have hu := ((F.path l).u 0).mass_bounds
    have hc : 0 ≤ (F.path l).ceiling (F.count T l) :=
      mul_nonneg (hu.1.trans hu.2) (exp_pos _).le
    apply (ha (F.path l) hl c (F.count T l)).trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (add_le_add (F.initial l) (mul_le_mul
        (add_le_add_left ht _) hb hc (by positivity))) hA.le
    · apply Real.sqrt_le_sqrt
      exact mul_le_mul ((mul_le_of_le_one_right
        (mul_nonneg (Nat.cast_nonneg _) (F.path l).step.pos.le) (F.penalty_le l)).trans ht) hb hc
        (by positivity)
  obtain ⟨B, hB⟩ := (isBoundedUnder_of_eventually_le h).bddAbove_range
  exact ⟨B, fun l => hB (mem_range_self l)⟩

/-- The old and new moments along a single subsequence converge to the same real limit for
every component and probe at almost every positive time. -/
theorem moments : ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ c : Component, ∀ j, ∃ a : ℝ,
      Tendsto (fun l => ((F.path (σ l)).u ⌊t / F.h (σ l)⌋₊).moment c (P.ψ j)) atTop (𝓝 a) ∧
      Tendsto (fun l => ((F.path (σ l)).u (⌊t / F.h (σ l)⌋₊ + 1)).moment c (P.ψ j))
        atTop (𝓝 a) := by
  obtain ⟨σ, hσ, h⟩ := select_grid_moments (a := fun p : Component × ℕ =>
    fun l i => ((F.path l).u i).moment p.1 (P.ψ p.2)) (fun l => (F.path l).step.pos) F.mesh
    (fun p _ hT => F.variation_bound p.1 p.2 hT)
  exact ⟨σ, hσ, h.mono fun _ ht c j => ht (c, j)⟩

end Approximation

/-- A state value is nonnegative on the domain closure. -/
lemma State.value_nonneg (u : M.State K) (c : Component) {x : E n} (hx : x ∈ closure M.Ω) :
    0 ≤ u.value c x := by
  cases c
  · exact (u.bm x hx).1
  · exact (u.bp x hx).1
  · exact (u.bv x hx).1

/-- Shifted square root used to put all three fields into the same class of bounded slices. -/
noncomputable def State.root (u : M.State K) (c : Component) (x : E n) : ℝ := √(1 + u.value c x)

/-- The shifted square root is `C¹` on the closure, also at zeros of a component. -/
lemma State.root_smooth (u : M.State K) (c : Component) :
    ContDiffOn ℝ 1 (u.root c) (closure M.Ω) := by
  apply (contDiffOn_const.add (u.value_smooth c)).sqrt
  exact fun x hx => (add_pos_of_pos_of_nonneg one_pos (u.value_nonneg c hx)).ne'

/-- On the closure the square recovers the original field plus one. -/
lemma State.root_sq (u : M.State K) (c : Component) {x : E n} (hx : x ∈ closure M.Ω) :
    u.root c x ^ 2 = 1 + u.value c x := sq_sqrt (add_nonneg zero_le_one (u.value_nonneg c hx))

private lemma root_moment_bound (M : EntropyModel n) :
    ∃ B > 0, ∀ {K : ℝ} (u : M.State K) (c : Component),
      (∫ x in M.Ω, u.root c x ^ 2) ≤ B * u.total := by
  obtain ⟨B, hB, h⟩ := component_control M
  refine ⟨1 + B, by positivity, ?_⟩
  intro K u c
  have he := (u.energy_continuous.integrableOn_compact
    (μ := volume) M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure
  unfold State.total
  rw [← integral_const_mul]
  apply setIntegral_mono_on (M.integrable_sq (u.root_smooth c).continuousOn) (he.const_mul _)
    M.open_domain.measurableSet
  intro x hx
  have hx' := subset_closure hx
  rw [u.root_sq c hx']
  linarith only [u.one_le_energy hx', (le_abs_self _).trans (h u c x hx')]

private lemma root_gradient_bound (M : EntropyModel n) :
    ∃ B > 0, ∀ {K : ℝ} (u : M.State K) (c : Component), c ≠ .migrating →
      (∫ x in M.Ω, ‖fderivWithin ℝ (u.root c) (closure M.Ω) x‖ ^ 2) ≤ B * u.total := by
  obtain ⟨B, hB, h⟩ := state_gradient_bound M
  refine ⟨B, hB, ?_⟩
  intro K u c hc
  have he : (∫ x in M.Ω, ‖fderivWithin ℝ (u.value c) (closure M.Ω) x‖ ^ 2) ≤ B * u.total := by
    apply le_trans _ (h u)
    cases c with
    | migrating => exact False.elim (hc rfl)
    | proliferating => exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
    | tissue => exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  apply le_trans _ he
  have hf := (u.value_smooth c).continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (M.integrable_sq hf.norm)
  apply ae_restrict_of_forall_mem M.open_domain.measurableSet
  intro x hx
  have hx' := subset_closure hx
  have hu := M.domain.uniqueDiffOn_closure x hx'
  have hplus := add_pos_of_pos_of_nonneg one_pos (u.value_nonneg c hx')
  have hd := ((u.value_smooth c).differentiableOn one_ne_zero x hx').hasFDerivWithinAt
  have heq := ((hd.const_add 1).sqrt hplus.ne').fderivWithin hu
  change ‖fderivWithin ℝ (u.root c) (closure M.Ω) x‖ ^ 2 ≤
    ‖fderivWithin ℝ (u.value c) (closure M.Ω) x‖ ^ 2
  unfold State.root
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hs : 1 ≤ √(1 + u.value c x) := Real.one_le_sqrt.mpr
    (le_add_of_nonneg_right (u.value_nonneg c hx'))
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
    (one_div_le_one_div_of_le one_pos (by linarith : 1 ≤ 2 * √(1 + u.value c x)) |>.trans
      (by norm_num))) 2

namespace Trajectory

variable (t : M.Trajectory K h ε δ C φ)

/-- Select the right state or its predecessor in a cell. -/
def sample (right : Bool) (j : ℕ) := t.u (if right then j + 1 else j)

/-- A common size estimate on one time cell. -/
noncomputable def size (j : ℕ) :=
  (t.u j).total + (t.u (j + 1)).total + (t.u (j + 1)).loss (t.q j)

/-- Each endpoint energy is at most the cell size. -/
lemma sample_total_le (right : Bool) (j : ℕ) : (t.sample right j).total ≤ t.size j := by
  have hn (i) := (t.u i).mass_bounds.1.trans (t.u i).mass_bounds.2
  have hd := (t.u (j + 1)).loss_nonneg (t.q j)
  unfold sample size
  split <;> linarith only [hn j, hn (j + 1), hd]

/-- Every cell size is nonnegative. -/
lemma size_nonneg (j : ℕ) : 0 ≤ t.size j :=
  ((t.u j).mass_bounds.1.trans (t.u j).mass_bounds.2).trans (t.sample_total_le false j)

private lemma migrating_root (j : ℕ) :
    (∫ x in M.Ω, ‖fderivWithin ℝ ((t.u (j + 1)).root .migrating) (closure M.Ω) x‖ ^ 2) ≤
      t.size j := by
  let u := t.u (j + 1)
  have h := t.weighted_gradient_bound j (c := 1) zero_le_one
  have hp : 0 ≤ ∫ x in M.Ω, ∑ i, (√(u.m x) * M.dx u.p i x) ^ 2 :=
    integral_nonneg fun _ => by positivity
  have hv : 0 ≤ ∫ x in M.Ω, ∑ i, (√(u.m x) * M.dx u.v i x) ^ 2 :=
    integral_nonneg fun _ => by positivity
  have hg : 0 ≤ ∫ x in M.Ω, ‖fderivWithin ℝ (fun y => √(1 + u.m y)) (closure M.Ω) x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have he (i) := (t.u i).mass_bounds.1.trans (t.u i).mass_bounds.2
  change (∫ x in M.Ω, ‖fderivWithin ℝ (fun y => √(1 + u.m y)) (closure M.Ω) x‖ ^ 2) ≤ _
  dsimp only at h
  unfold u size at *
  linarith only [hp, hv, hg, h, he j, he (j + 1)]

/-- The three right square roots and both nondiffusing left square roots on any time cell
satisfy `BoundedSlice` with a model constant times the cell size. -/
theorem sample_bound (M : EntropyModel n) :
    ∃ B > 0, ∀ {k : ℕ} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}
      (t : M.Trajectory K h ε δ C φ) (j : ℕ) (right : Bool) (c : Component),
      (c = .migrating → right = true) →
        M.BoundedSlice (B * t.size j) ((t.sample right j).root c) := by
  obtain ⟨A, hA, ha⟩ := root_moment_bound M
  obtain ⟨D, hD, hd⟩ := root_gradient_bound M
  refine ⟨1 + A + D, by positivity, ?_⟩
  intro k K h ε δ C φ t j right c he
  have hs := t.size_nonneg j
  have hu := t.sample_total_le right j
  refine ⟨(t.sample right j).root_smooth c, (ha _ _).trans ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hu hA.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) hs)
  by_cases h : c = .migrating
  · subst c
    rw [he rfl]
    exact (t.migrating_root j).trans (le_mul_of_one_le_left hs (by linarith))
  · exact ((hd _ c h).trans (mul_le_mul_of_nonneg_left hu hD.le)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hs)

/-- Bound the integrated cell sizes through time `Nh` by the exponential estimate. -/
lemma sum_size (N : ℕ) :
    (∑ i ∈ Finset.range N, h * t.size i) ≤ (2 * N * h + δ⁻¹) * t.ceiling N := by
  have hh := t.step.pos
  have hc := t.growth
  have h₀ := (t.u 0).mass_bounds.1.trans (t.u 0).mass_bounds.2
  have hsum : (∑ i ∈ Finset.range N, h * (t.u i).total) ≤ N * h * t.ceiling N := by
    have htop (i) (hi : i ∈ Finset.range N) : (t.u i).total ≤ t.ceiling N := by
      have hp := Finset.sum_nonneg (s := Finset.range i) (fun j _ => t.cost_nonneg j)
      apply ((le_add_of_nonneg_right hp).trans (t.cumulative i)).trans
      apply mul_le_mul_of_nonneg_left _ h₀
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) (by positivity)) hh.le
    simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.range N)
      (fun i hi => mul_le_mul_of_nonneg_left (htop i hi) hh.le)
  have h₁ := add_le_add hsum (t.sum_budget N)
  unfold size
  simp only [add_assoc, mul_add, Finset.sum_add_distrib] at h₁ ⊢
  linarith only [h₁]

end Trajectory

namespace Approximation

variable {P : M.Probes} (F : M.Approximation P)

/-- The shifted square root on the cell indexed by `⌊t/h⌋₊`, with endpoint chosen by `right`. -/
noncomputable def field (right : Bool) (c : Component) (l : ℕ) (x : E n) (t : ℝ) : ℝ :=
  ((F.path l).sample right ⌊t / F.h l⌋₊).root c x

/-- Spatial budget on the time cell containing `t`. -/
noncomputable def size (l : ℕ) (t : ℝ) := (F.path l).size ⌊t / F.h l⌋₊

/-- For a positive horizon `T`, the cell sizes are integrable in time with one positive upper
bound on their integrals for the entire refining family. -/
lemma size_bound {T : ℝ} (hT : 0 < T) :
    ∃ B > 0, ∀ l, IntegrableOn (F.size l) (Ioo 0 T) ∧ (∫ t in Ioo 0 T, F.size l t) ≤ B := by
  let D := (2 * (T + 1) + F.δ⁻¹) * F.bound T
  refine ⟨|D| + 1, by positivity, ?_⟩
  intro l
  let N := F.count T l
  have hh := (F.path l).step.pos
  have hδ := (F.path l).margin
  have hN := F.count_bounds hT.le l
  have hsub : Ioo 0 T ⊆ Ioo 0 (N * F.h l) := Ioo_subset_Ioo_right hN.1.le
  obtain ⟨hi, he⟩ := grid_integral hh (F.path l).size N
  refine ⟨hi.mono_set hsub, ?_⟩
  apply (setIntegral_mono_set hi (ae_of_all _ fun _ => (F.path l).size_nonneg _)
    (ae_of_all _ hsub)).trans
  rw [he]
  have h₀ := ((F.path l).u 0).mass_bounds
  have hc : 0 ≤ (F.path l).ceiling N := mul_nonneg (h₀.1.trans h₀.2) (exp_pos _).le
  apply ((F.path l).sum_size N).trans
  apply le_trans _ ((le_abs_self D).trans (le_add_of_nonneg_right one_pos.le))
  unfold D
  exact mul_le_mul (by unfold N; linarith only [hN.2]) (F.ceiling_le hT.le l N le_rfl) hc
    (by positivity)

private lemma field_integrable (right : Bool) (c : Component) {T : ℝ} (hT : 0 < T) (l : ℕ) :
    IntegrableOn (fun z : E n × ℝ => F.field right c l z.1 z.2 ^ 2) (M.Ω ×ˢ Ioo 0 T) := by
  have hi (i : ℕ) := M.integrable_sq (((F.path l).sample right i).root_smooth c).continuousOn
  have h := grid_space_integral M.open_domain (F.path l).step.pos
    (f := fun i x => ((F.path l).sample right i).root c x ^ 2) hi (F.count T l)
  exact h.1.mono_set (prod_mono subset_rfl (Ioo_subset_Ioo_right (F.count_bounds hT.le l).1.le))

private lemma sample_moment (right : Bool) (c : Component) (j l : ℕ) (t : ℝ) :
    (∫ x in M.Ω, F.field right c l x t ^ 2 * P.ψ j x) =
      (∫ x in M.Ω, P.ψ j x) + ((F.path l).sample right ⌊t / F.h l⌋₊).moment c (P.ψ j) := by
  let u := (F.path l).sample right ⌊t / F.h l⌋₊
  have hs : ContDiffOn ℝ 1 (P.ψ j) (closure M.Ω) := (P.smooth j).contDiffOn.of_le (by simp)
  have hi := (hs.continuousOn.integrableOn_compact (μ := volume)
    M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure
  unfold State.moment
  rw [← integral_add hi (u.integrable_moment c hs)]
  apply setIntegral_congr_fun M.open_domain.measurableSet
  intro x hx
  change u.root c x ^ 2 * P.ψ j x = P.ψ j x + u.value c x * P.ψ j x
  rw [u.root_sq c (subset_closure hx), add_mul, one_mul]

set_option maxHeartbeats 650000 in
-- Comparing both ends at once requires elaborating four dependent families of trial fields.
/-- In dimension at most three, a refining family has a single subsequence for all components
and positive finite horizons. The squares of each allowed pair of sampled shifted roots approach
each other in `L¹` on every such cylinder. The migrating component uses right states only, and
both endpoints are allowed for the other two. -/
theorem cylinder_cauchy (hn : n ≤ 3) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ T : ℝ, 0 < T → ∀ c : Component, ∀ a b : Bool,
      (c = .migrating → a = true) → (c = .migrating → b = true) →
      Tendsto (fun p : ℕ × ℕ => ∫ z in M.Ω ×ˢ Ioo 0 T,
        |F.field a c (σ p.1) z.1 z.2 ^ 2 - F.field b c (σ p.2) z.1 z.2 ^ 2|) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, hm⟩ := F.moments
  refine ⟨σ, hσ, ?_⟩
  intro T hT c a b ha hb
  obtain ⟨D, hD, hd⟩ := F.size_bound hT
  obtain ⟨A, hA, h₁⟩ := Trajectory.sample_bound M
  obtain ⟨B, hB, h₂⟩ := root_moment_bound M
  let C := 2 * A * D + B * |F.bound T|
  let r := fun p : ℕ × ℕ => fun t => A * (F.size (σ p.1) t + F.size (σ p.2) t)
  have hi (p : ℕ × ℕ) : IntegrableOn (r p) (Ioo 0 T) :=
    (((hd (σ p.1)).1.add (hd (σ p.2)).1).const_mul A)
  have he (p : ℕ × ℕ) : (∫ t in Ioo 0 T, r p t) ≤ C := by
    unfold r C
    rw [integral_const_mul, integral_add (hd _).1 (hd _).1]
    linarith only [mul_le_mul_of_nonneg_left (hd (σ p.1)).2 hA.le,
      mul_le_mul_of_nonneg_left (hd (σ p.2)).2 hA.le, mul_nonneg hB.le (abs_nonneg (F.bound T))]
  have hs (l) (t) (right) (hr : c = .migrating → right = true) :=
    h₁ (F.path l) ⌊t / F.h l⌋₊ right c hr
  have hbound (l) (t : ℝ) (ht : t ∈ Ioo 0 T) (right : Bool) :
      (∫ x in M.Ω, F.field right c l x t ^ 2) ≤ C := by
    apply (h₂ ((F.path l).sample right ⌊t / F.h l⌋₊) c).trans
    have hj := Nat.floor_mono (div_le_div_of_nonneg_right ht.2.le (F.path l).step.pos.le)
    have hk : (if right then ⌊t / F.h l⌋₊ + 1 else ⌊t / F.h l⌋₊) ≤ F.count T l := by
      unfold count
      split <;> omega
    exact (mul_le_mul_of_nonneg_left ((F.total_le hT.le _ _ hk).trans (le_abs_self _)) hB.le).trans
      (le_add_of_nonneg_left (by positivity))
  refine P.cylinder hn (B := C) (T := T) (r := r) (l := atTop)
    (f := fun p : ℕ × ℕ => F.field a c (σ p.1)) (g := fun p : ℕ × ℕ => F.field b c (σ p.2))
    (by unfold C; positivity) (fun p => F.field_integrable a c hT (σ p.1))
    (fun p => F.field_integrable b c hT (σ p.2)) hi he ?_ ?_
  · intro p t ht
    have hl := hs (σ p.1) t a ha
    have hr := hs (σ p.2) t b hb
    have hp (l) : 0 ≤ F.size l t := (F.path l).size_nonneg _
    have hl' : A * F.size (σ p.1) t ≤ r p t :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hp _)) hA.le
    have hr' : A * F.size (σ p.2) t ≤ r p t :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp _)) hA.le
    exact ⟨⟨hl.1, hl.2.1.trans hl', hl.2.2.trans hl'⟩,
      ⟨hr.1, hr.2.1.trans hr', hr.2.2.trans hr'⟩, hbound _ t ht _, hbound _ t ht _⟩
  · filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hm] with t ht
    intro j
    obtain ⟨v, hv, hw⟩ := ht c j
    have hlim (right : Bool) : Tendsto (fun l => ∫ x in M.Ω,
        F.field right c (σ l) x t ^ 2 * P.ψ j x) atTop (𝓝 ((∫ x in M.Ω, P.ψ j x) + v)) := by
      simp_rw [F.sample_moment]
      cases right
      · exact hv.const_add _
      · exact hw.const_add _
    rw [← prod_atTop_atTop_eq]
    simpa only [Function.comp_def, sub_self] using
      ((hlim a).comp (tendsto_fst (g := (atTop : Filter ℕ)))).sub
        ((hlim b).comp (tendsto_snd (f := (atTop : Filter ℕ))))

section Strong

private lemma same_limit {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a b : ℕ → X → ℝ} {u : X → ℝ} (ha : ∀ i, Integrable (a i) μ)
    (hb : ∀ i, Integrable (b i) μ) (hu : Integrable u μ)
    (he : Tendsto (fun i => ∫ x, |a i x - b i x| ∂μ) atTop (𝓝 0))
    (ht : Tendsto (fun i => ∫ x, |b i x - u x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, |a i x - u x| ∂μ) atTop (𝓝 0) := by
  have hh := he.add ht
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro i
  have hi : Integrable (fun x => |a i x - b i x|) μ := ((ha i).sub (hb i)).abs
  have hj : Integrable (fun x => |b i x - u x|) μ := ((hb i).sub hu).abs
  change (∫ x, |a i x - u x| ∂μ) ≤ (∫ x, |a i x - b i x| ∂μ) + ∫ x, |b i x - u x| ∂μ
  rw [← integral_add hi hj]
  exact integral_mono ((ha i).sub hu).abs (hi.add hj)
    (fun x => abs_sub_le (a i x) (b i x) (u x))

private lemma cylinder_limit {a : ℕ → E n × ℝ → ℝ}
    (ha : ∀ T : ℝ, 0 < T → ∀ j, IntegrableOn (a j) (M.Ω ×ˢ Ioo 0 T))
    (hc : ∀ T : ℝ, 0 < T → Tendsto (fun p : ℕ × ℕ =>
      ∫ z in M.Ω ×ˢ Ioo 0 T, |a p.1 z - a p.2 z|) atTop (𝓝 0)) :
    ∃ v : E n × ℝ → ℝ, ∀ T : ℝ, 0 < T → IntegrableOn v (M.Ω ×ˢ Ioo 0 T) ∧
      Tendsto (fun j => ∫ z in M.Ω ×ˢ Ioo 0 T, |a j z - v z|) atTop (𝓝 0) := by
  let Q := fun T : ℝ => M.Ω ×ˢ Ioo 0 T
  have hm (T) : MeasurableSet (Q T) := M.open_domain.measurableSet.prod measurableSet_Ioo
  have hmono {S T : ℝ} (h : S ≤ T) : Q S ⊆ Q T := prod_mono subset_rfl (Ioo_subset_Ioo_right h)
  have hh (i : ℕ) : 0 < (i : ℝ) + 1 := by positivity
  choose u hu hl using fun i : ℕ => integral_limit (ha _ (hh i)) (hc _ (hh i))
  have hlim (i : ℕ) {T : ℝ} (ht : T ≤ i + (1 : ℝ)) :
      Tendsto (fun j => ∫ z in Q T, |a j z - u i z|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hl i)
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    intro j
    exact setIntegral_mono_set (((ha _ (hh i) j).sub (hu i)).abs)
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ (hmono ht))
  have heq (i j : ℕ) (hij : i ≤ j) :
      u i =ᵐ[volume.restrict (Q (i + 1))] u j := by
    have ht : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
    have hsym : Tendsto (fun l => ∫ z in Q (i + 1), |u i z - a l z|) atTop (𝓝 0) := by
      simp_rw [abs_sub_comm (u i _)]
      exact hl i
    have hj := IntegrableOn.mono_set (hu j) (hmono ht)
    have ht' := same_limit (a := fun _ => u i) (fun _ => hu i) (ha _ (hh i)) hj hsym (hlim j ht)
    have hzero : (∫ z in Q (i + 1), |u i z - u j z|) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds ht'
    have h := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg (u i z - u j z))
      ((hu i).sub hj).abs).mp hzero
    filter_upwards [h] with z hz
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  let v (z : E n × ℝ) := u ⌊z.2⌋₊ z
  refine ⟨v, ?_⟩
  intro T hT
  obtain ⟨j, hj⟩ := exists_nat_gt T
  have ht : T ≤ (j : ℝ) + 1 := by linarith
  have he : v =ᵐ[volume.restrict (Q T)] u j := by
    have hcons : ∀ᵐ z ∂volume, ∀ i : ℕ, i ≤ j → z ∈ Q (i + 1) → u i z = u j z := by
      apply ae_all_iff.mpr
      intro i
      by_cases h : i ≤ j
      · exact ((ae_restrict_iff' (hm _)).mp (heq i j h)).mono fun _ hz _ => hz
      exact ae_of_all _ fun _ hi => False.elim (h hi)
    filter_upwards [ae_restrict_mem (hm T), ae_restrict_of_ae hcons] with z hz h
    have hz₀ := hz.2.1
    have hi : ⌊z.2⌋₊ ≤ j := by
      exact_mod_cast (Nat.floor_le hz₀.le).trans (hz.2.2.trans hj).le
    exact h _ hi ⟨hz.1, hz₀, Nat.lt_floor_add_one _⟩
  refine ⟨(IntegrableOn.mono_set (hu j) (hmono ht)).congr he.symm, (hlim j ht).congr' ?_⟩
  apply Eventually.of_forall
  intro i
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

/-- The sampled density itself, with `right` choosing the endpoint of the time cell. -/
noncomputable def density (right : Bool) (c : Component) (l : ℕ) (z : E n × ℝ) : ℝ :=
  ((F.path l).sample right ⌊z.2 / F.h l⌋₊).value c z.1

/-- Each sampled field is integrable over each finite cylinder. -/
lemma density_integrable (right : Bool) (c : Component) {T : ℝ} (hT : 0 < T) (l : ℕ) :
    IntegrableOn (F.density right c l) (M.Ω ×ˢ Ioo 0 T) := by
  have hi (i : ℕ) := ((((F.path l).sample right i).value_smooth c).continuousOn.integrableOn_compact
    (μ := volume) M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure
  have h := grid_space_integral M.open_domain (F.path l).step.pos
    (f := fun i => ((F.path l).sample right i).value c) hi (F.count T l)
  exact h.1.mono_set (prod_mono subset_rfl (Ioo_subset_Ioo_right (F.count_bounds hT.le l).1.le))

/-- For a refining family in dimension at most three there is one subsequence on which each
right interpolant converges strongly in `L¹` on every finite cylinder to a single field on
space-time. The lagged proliferating and tissue interpolants have the same limits. -/
theorem strong_limits (hn : n ≤ 3) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : Component → E n × ℝ → ℝ,
      ∀ c : Component, ∀ T : ℝ, 0 < T → IntegrableOn (v c) (M.Ω ×ˢ Ioo 0 T) ∧
      ∀ a : Bool, (c = .migrating → a = true) → Tendsto
        (fun j => ∫ z in M.Ω ×ˢ Ioo 0 T, |F.density a c (σ j) z - v c z|) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, h⟩ := F.cylinder_cauchy hn
  have hc (T : ℝ) (hT : 0 < T) (c : Component) (a : Bool) (ha : c = .migrating → a = true) :
      Tendsto (fun p : ℕ × ℕ => ∫ z in M.Ω ×ˢ Ioo 0 T,
        |F.density a c (σ p.1) z - F.density true c (σ p.2) z|) atTop (𝓝 0) := by
    apply (h T hT c a true ha (fun _ => rfl)).congr'
    apply Eventually.of_forall
    intro p
    apply setIntegral_congr_fun (M.open_domain.measurableSet.prod measurableSet_Ioo)
    intro z hz
    simp only [field, density, State.root_sq _ _ (subset_closure hz.1), add_sub_add_left_eq_sub]
  choose v hv using fun c => cylinder_limit (M := M) (a := F.density true c ∘ σ)
    (fun _ hT j => F.density_integrable true c hT (σ j))
    (fun T hT => hc T hT c true (fun _ => rfl))
  refine ⟨σ, hσ, v, ?_⟩
  intro c T hT
  obtain ⟨hi, ht⟩ := hv c T hT
  refine ⟨hi, ?_⟩
  intro a ha
  have hdiag : Tendsto (fun i : ℕ => (i, i)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_id.prodMk tendsto_id
  exact same_limit (fun i => F.density_integrable a c hT (σ i))
    (fun i => F.density_integrable true c hT (σ i)) hi ((hc T hT c a ha).comp hdiag) ht

end Strong

end Approximation

section Initial

variable {m₀ p₀ v₀ : E n → ℝ} {m₀ε : ℝ → E n → ℝ}

private lemma initial_gradient_bound {f : ℝ → E n → ℝ} {g : E n → ℝ} (M : EntropyModel n)
    (ht : TendstoW12 M.Ω f g) (hc : ∀ a ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ 3 (f a) (closure M.Ω)) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] 0, (∑ i, ∫ x in M.Ω, M.dx (f a) i x ^ 2) ≤ B := by
  obtain ⟨_, G, hG, _, hlim⟩ := ht
  let μ := volume.restrict M.Ω
  let b (i) := 1 + eLpNorm (G i) 2 μ
  have hsmall : ∀ᶠ a in 𝓝[>] 0, ∀ i, eLpNorm (fun x => partialDeriv i (f a) x - G i x) 2 μ < 1 :=
    eventually_all.mpr fun i => (hlim i).eventually (gt_mem_nhds zero_lt_one)
  refine ⟨∑ i, (b i).toReal ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos, hsmall] with a ha hs
  apply Finset.sum_le_sum
  intro i _
  have hf : ContDiffOn ℝ 1 (f a) (closure M.Ω) := (hc a ha).of_le (by norm_num)
  have hd : MemLp (M.dx (f a) i) 2 μ := by
    have hdm : AEStronglyMeasurable (M.dx (f a) i) μ :=
      ((M.dx_continuous hf i).mono subset_closure).aestronglyMeasurable M.open_domain.measurableSet
    exact (memLp_two_iff_integrable_sq hdm).mpr (M.integrable_dx_sq hf i)
  have hsub : M.dx (f a) i - G i =ᵐ[μ] fun x => partialDeriv i (f a) x - G i x := by
    apply ae_restrict_of_forall_mem M.open_domain.measurableSet
    intro x hx
    simp only [Pi.sub_apply, dx, partialDeriv,
      fderivWithin_of_mem_nhds (mem_of_superset (M.open_domain.mem_nhds hx) subset_closure)]
  have hle : eLpNorm (M.dx (f a) i) 2 μ ≤ b i := by
    calc
      _ = eLpNorm (M.dx (f a) i - G i + G i) 2 μ := by rw [sub_add_cancel]
      _ ≤ eLpNorm (M.dx (f a) i - G i) 2 μ + eLpNorm (G i) 2 μ :=
        eLpNorm_add_le (by norm_num)
      _ ≤ b i := add_le_add ((eLpNorm_congr_ae hsub).trans_le (hs i).le) le_rfl
  have hb : b i ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, (hG i).1.eLpNorm_ne_top⟩
  have hnorm := ENNReal.toReal_mono hb hle
  rw [← Lp.norm_toLp _ hd, CDIS.norm_toLp_two] at hnorm
  exact (Real.sqrt_le_iff.mp hnorm).2

private lemma initial_energy_bound (u : M.State K) {R : ℝ} (hR : ∀ x ∈ M.Ω, u.m x ≤ R) :
    u.total ≤ (1 + exp 1 + R ^ 2) * volume.real M.Ω +
      M.P.c₂ / M.P.γ * (∑ i, ∫ x in M.Ω, M.dx u.p i x ^ 2) +
      M.P.c₁ / M.P.α * (∑ i, ∫ x in M.Ω, M.dx u.v i x ^ 2) := by
  let b := M.P.c₂ / M.P.γ
  let d := M.P.c₁ / M.P.α
  let A := 1 + exp 1 + R ^ 2
  have hb : 0 < b := div_pos M.P.c₂_pos M.P.γ_pos
  have hd : 0 < d := div_pos M.P.c₁_pos M.P.α_pos
  have hp (i) := M.integrable_dx_sq u.cp i
  have hv (i) := M.integrable_dx_sq u.cv i
  let gp x := ∑ i, M.dx u.p i x ^ 2
  let gv x := ∑ i, M.dx u.v i x ^ 2
  have hip : IntegrableOn gp M.Ω := integrable_finsetSum _ (fun i _ => hp i)
  have hiv : IntegrableOn gv M.Ω := integrable_finsetSum _ (fun i _ => hv i)
  have hconst : IntegrableOn (fun _ => A) M.Ω :=
    integrableOn_const M.domain.2.2.2.1.measure_lt_top.ne
  have hi : IntegrableOn (fun x => A + b * gp x) M.Ω := hconst.add (hip.const_mul b)
  have hi' : IntegrableOn (fun x => A + b * gp x + d * gv x) M.Ω := hi.add (hiv.const_mul d)
  have hle (x : E n) (hx : x ∈ M.Ω) : u.energy x ≤ A + b * gp x + d * gv x := by
    have hx' := subset_closure hx
    have hm := u.bm x hx'
    have h₁ := (cutoffEntropy_bounds u.pos hm).2.trans (pow_le_pow_left₀ hm.1 (hR x hx) 2)
    have h₂ := (u.bv x hx').1
    unfold State.energy gp gv
    rw [add_assoc A, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply add_le_add (add_le_add le_rfl h₁)
    apply Finset.sum_le_sum
    intro i _
    exact add_le_add (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) (by norm_num)) hb.le)
      (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) (by linarith only [h₂])) hd.le)
  apply (integral_mono_of_nonneg (ae_restrict_of_forall_mem M.open_domain.measurableSet
    (fun x hx => zero_le_one.trans (u.one_le_energy (subset_closure hx)))) hi'
    (ae_restrict_of_forall_mem M.open_domain.measurableSet hle)).trans
  rw [integral_add hi (hiv.const_mul d), integral_add hconst (hip.const_mul b), setIntegral_const,
    smul_eq_mul, mul_comm _ A, integral_const_mul, integral_const_mul]
  unfold gp gv
  rw [integral_finsetSum _ (fun i _ => hp i), integral_finsetSum _ (fun i _ => hv i)]

private lemma initial_boxes (M : EntropyModel n)
    (hε : ApproxData M.Ω M.ρ m₀ p₀ v₀ m₀ε M.p₀ε M.v₀ε)
    (hp : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.p₀ε a x = y})
    (hv : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.v₀ε a x = y})
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {x : E n} (hx : x ∈ closure M.Ω) :
    M.p₀ε a x ∈ Icc 0 M.A ∧ M.v₀ε a x ∈ Icc 0 M.L := by
  obtain ⟨_, hpc, hvc, hpos, _⟩ := hε.1 a ha
  exact ⟨⟨(hpos x hx).2.1.le, _root_.le_on_closure (g := fun _ => M.A)
    (fun _ hy => le_pBound M.P hp ha hy) hpc.continuousOn continuousOn_const hx⟩,
    ⟨(hpos x hx).2.2.le, _root_.le_on_closure (g := fun _ => M.L)
      (fun _ hy => le_vBound hv ha hy) hvc.continuousOn continuousOn_const hx⟩⟩

/-- For the prescribed initial data and approximants, with both nondiffusing families bounded
above on the domain, there is a positive bound `B`. For every sufficiently small positive
approximation parameter and every cutoff at least `B`, the corresponding three approximants
are an initial state with total energy at most `B`. -/
theorem initial_states (M : EntropyModel n) (h₀ : InitialData M.Ω m₀ p₀ v₀)
    (hε : ApproxData M.Ω M.ρ m₀ p₀ v₀ m₀ε M.p₀ε M.v₀ε)
    (hp : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.p₀ε a x = y})
    (hv : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.v₀ε a x = y}) :
    ∃ B > 0, ∀ᶠ a in 𝓝[>] 0, ∀ K : ℝ, B ≤ K → ∃ u : M.State K,
      u.m = m₀ε a ∧ u.p = M.p₀ε a ∧ u.v = M.v₀ε a ∧ u.total ≤ B := by
  obtain ⟨L, hL⟩ := M.domain.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn h₀.1
  obtain ⟨U, hU⟩ := initial_gradient_bound M hε.2.2.2.2.1 (fun a ha => (hε.1 a ha).2.1)
  obtain ⟨V, hV⟩ := initial_gradient_bound M hε.2.2.2.2.2 (fun a ha => (hε.1 a ha).2.2.1)
  let R := L + 1
  let H := (1 + exp 1 + R ^ 2) * volume.real M.Ω + M.P.c₂ / M.P.γ * U + M.P.c₁ / M.P.α * V
  let B := max (max 1 R) (max (M.P.lam * M.A / M.P.γ) H)
  have hb : 0 < B := one_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨B, hb, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos, hU, hV,
    Metric.tendstoUniformlyOn_iff.mp hε.2.1 1 one_pos] with a ha hu hv' hc
  intro K hK
  obtain ⟨hmc, hpc, hvc, hpos, _⟩ := hε.1 a ha
  have hm (x) (hx : x ∈ closure M.Ω) : m₀ε a x ≤ R := by
    have h := hc x hx
    rw [Real.dist_eq] at h
    unfold R
    linarith only [neg_le_abs (m₀ x - m₀ε a x), h, (le_abs_self _).trans (hL x hx)]
  have hR : R ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hcap : M.P.lam * M.A / M.P.γ ≤ K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hbox := fun x hx => initial_boxes M hε hp hv ha (x := x) hx
  let u : M.State K := ⟨m₀ε a, M.p₀ε a, M.v₀ε a, hb.trans_le hK, hcap,
    hmc.of_le (by norm_num), hpc.of_le (by norm_num), hvc.of_le (by norm_num),
    fun x hx => ⟨(hpos x hx).1.le, (hm x hx).trans hR⟩,
    fun x hx => (hbox x hx).1, fun x hx => (hbox x hx).2⟩
  refine ⟨u, rfl, rfl, rfl, (initial_energy_bound u (R := R)
    (fun _ hx => hm _ (subset_closure hx))).trans ?_⟩
  apply le_trans _ (show H ≤ B from (le_max_right _ _).trans (le_max_right _ _))
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu
    (div_pos M.P.c₂_pos M.P.γ_pos).le))
    (mul_le_mul_of_nonneg_left hv' (div_pos M.P.c₁_pos M.P.α_pos).le)

end Initial

section TrialSelection

open Metric BoundedContinuousFunction
open scoped ContDiff

/-- Value and unrestricted spatial derivative of a test field. -/
noncomputable def jet (f : E n → ℝ) (x : E n) := (f x, fderiv ℝ f x)

/-- Spatial `C¹` test functions with jet bounded by `L` and `L`-Lipschitz on the closure. -/
def TestClass (M : EntropyModel n) (L : ℝ) (f : E n → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∀ x ∈ closure M.Ω, ‖jet f x‖ ≤ L) ∧
    ∀ x ∈ closure M.Ω, ∀ y ∈ closure M.Ω, dist (jet f x) (jet f y) ≤ L * dist x y

private lemma test_net (M : EntropyModel n) {r : ℝ} (hr : 0 < r) (L : ℝ) :
    ∃ s : Set (E n → ℝ), s.Finite ∧ (∀ f ∈ s, ContDiff ℝ 1 f) ∧
      ∀ f, M.TestClass L f → ∃ g ∈ s, ∀ x ∈ closure M.Ω, dist (jet f x) (jet g x) ≤ r := by
  classical
  let S := closure M.Ω
  let X := {f | M.TestClass L f}
  let : CompactSpace S := isCompact_iff_compactSpace.mp M.domain.2.2.2.1.isCompact_closure
  let J (f : X) : S →ᵇ ℝ × (E n →L[ℝ] ℝ) := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => jet f.val x, (f.property.1.continuous.prodMk
      (f.property.1.continuous_fderiv one_ne_zero)).comp continuous_subtype_val⟩
  have hJ (f : range J) (x y : S) : dist (f.val x) (f.val y) ≤ L * dist x y := by
    obtain ⟨g, hg⟩ := f.property
    rw [← hg]
    exact g.property.2.2 _ x.property _ y.property
  have hqc : Equicontinuous (fun f : range J => ⇑f.val) :=
    Metric.equicontinuous_of_continuity_modulus (fun t => L * t)
      (by simpa using (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).const_mul L) _
      (fun x y f => hJ f x y)
  have hcomp : IsCompact (closure (range J)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 L)
      (isCompact_closedBall _ _) _ _ hqc
    rintro _ x ⟨f, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact f.property.2.1 _ x.property
  obtain ⟨t, hsub, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hcomp.totallyBounded.subset subset_closure) r hr
  choose f hf using fun y : t => hsub y.property
  let : Fintype t := hfin.fintype
  refine ⟨range (fun y : t => (f y).val), finite_range _, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (f y).property.1
  intro g hg
  let u : X := ⟨g, hg⟩
  obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.mp (hcov (mem_range_self u))
  refine ⟨(f ⟨y, hy⟩).val, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  intro x hx
  have h := BoundedContinuousFunction.dist_coe_le_dist (f := J u)
    (g := J (f ⟨y, hy⟩)) (⟨x, hx⟩ : S)
  exact h.trans (by rw [hf]; exact (mem_ball.mp hdist).le)

/-- A smooth space-time test on a nonnegative finite interval has its slices in one common
spatial test class. -/
theorem test_class_uniform (M : EntropyModel n) {T : ℝ} (hT : 0 ≤ T)
    {ψ : E n → ℝ → ℝ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ∃ L > 0, ∀ t ∈ Icc 0 T, M.TestClass L (fun x => ψ x t) := by
  let V := Function.uncurry ψ
  let J (p : E n × ℝ) := (V p, (fderiv ℝ V p).comp (ContinuousLinearMap.inl ℝ (E n) ℝ))
  have hc : ContDiff ℝ 1 J := by
    have hd : ContDiff ℝ 1 (fderiv ℝ V) := hψ.fderiv_right (by simp)
    exact (hψ.of_le (by simp)).prodMk (hd.clm_comp contDiff_const)
  have he (t : ℝ) (x : E n) : jet (fun y => ψ y t) x = J (x, t) := by
    have h := (hψ.differentiable (by simp) (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    exact Prod.ext rfl h.fderiv
  obtain ⟨r, hr⟩ := M.domain.2.2.2.1.closure.subset_closedBall 0
  let S := closedBall (0 : E n) r ×ˢ Icc 0 T
  have hs : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hcv : Convex ℝ S := (convex_closedBall _ _).prod (convex_Icc _ _)
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn hc.continuous.continuousOn
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (hc.continuous_fderiv one_ne_zero).continuousOn
  let L := max (max (T + 1) A) B
  refine ⟨L, lt_of_lt_of_le (by linarith : 0 < T + 1)
    ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro t ht
  refine ⟨(hψ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_prodMk_left t), ?_, ?_⟩
  · intro x hx
    rw [he]
    exact (hA (x, t) ⟨hr hx, ht⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  intro x hx y hy
  have hle := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hc.differentiable one_ne_zero p) hB (x := (y, t)) (y := (x, t))
    ⟨hr hy, ht⟩ ⟨hr hx, ht⟩
  rw [he, he, dist_eq_norm]
  rw [← dist_eq_norm (x, t) (y, t), dist_prod_same_right] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

private lemma trial_family (M : EntropyModel n) (P : M.Probes) (l : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, ∃ φ : Fin k → E n → ℝ, (∀ i, ContDiff ℝ 1 (φ i)) ∧
      (∃ i, φ i = fun _ => 1) ∧ (∀ j < l, ∃ i, φ i = P.ψ j) ∧
      ∀ f, M.TestClass l f → ∃ i, ∀ x ∈ closure M.Ω, dist (jet f x) (jet (φ i) x) ≤ r := by
  classical
  obtain ⟨s, hs, hc, hnet⟩ := test_net M hr l
  let t := insert (fun _ : E n => (1 : ℝ)) (s ∪ P.ψ '' (Iio l))
  have ht : t.Finite := (hs.union ((finite_Iio l).image P.ψ)).insert _
  let : Fintype t := ht.fintype
  let e := Fintype.equivFin t
  let φ (i) := (e.symm i).val
  have hrange (f) (hf : f ∈ t) : ∃ i, φ i = f := ⟨e ⟨f, hf⟩, by simp [φ]⟩
  refine ⟨_, φ, ?_, hrange _ (mem_insert _ _),
    fun j hj => hrange _ (mem_insert_of_mem _ (Or.inr (mem_image_of_mem P.ψ
      (show j ∈ Iio l from hj)))), ?_⟩
  · intro i
    have hm : φ i ∈ t := (e.symm i).property
    rcases hm with he | hmem | ⟨j, _, he⟩
    · rw [he]; exact contDiff_const
    · exact hc _ hmem
    · rw [← he]; exact (P.smooth j).of_le (by simp)
  intro f hf
  obtain ⟨g, hg, he⟩ := hnet f hf
  obtain ⟨i, rfl⟩ := hrange g (mem_insert_of_mem _ (Or.inl hg))
  exact ⟨i, he⟩

/-- Conditions tying a refining trajectory family to the initial data and to the test spaces.
The penalties go to zero and cutoffs to infinity. The constant one is a test on each grid,
and at level `l` the trial fields approximate jets from `TestClass l` to within `h²`. -/
structure Refines {P : M.Probes} (F : M.Approximation P) (m₀ p₀ v₀ : E n → ℝ) : Prop where
  cutoffs : Tendsto F.K atTop atTop
  penalties : Tendsto F.ε atTop (𝓝 0)
  constant : ∀ l, ∃ i, F.φ l i = fun _ => 1
  regular : ∀ l i, ContDiff ℝ 1 (F.φ l i)
  nets : ∀ l : ℕ, ∀ f, M.TestClass l f → ∃ i, ∀ x ∈ closure M.Ω,
    dist (jet f x) (jet (F.φ l i) x) ≤ F.h l ^ 2
  init_m : TendstoUniformlyOn (fun l => ((F.path l).u 0).m) m₀ atTop (closure M.Ω)
  init_p : TendstoUniformlyOn (fun l => ((F.path l).u 0).p) p₀ atTop (closure M.Ω)
  init_v : TendstoUniformlyOn (fun l => ((F.path l).u 0).v) v₀ atTop (closure M.Ω)

private lemma small_steps (M : EntropyModel n) (C : ℝ) :
    ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
      ∀ l, M.Admissible (h l) ∧ h l ≤ 1 ∧ h l * C ≤ 1 / 2 := by
  let f (l : ℕ) := 1 / ((l : ℝ) + 1)
  have ht : Tendsto f atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun l =>
      show 0 < f l by unfold f; positivity⟩
  have hs (A : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ t : ℝ in 𝓝[>] 0, t * A < b := by
    have hc : Continuous (fun t : ℝ => t * A) := by fun_prop
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hb))
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] 0, M.Admissible t ∧ t ≤ 1 ∧ t * C ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos, hs M.P.μ one_pos, hs M.P.μv one_pos,
      hs C (by norm_num : (0 : ℝ) < 1 / 2)] with t ht hp hv hC
    exact ⟨⟨ht.1, hp, hv⟩, ht.2.le, hC.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually hgood)
  exact ⟨fun l => f (l + N), ht.comp (tendsto_atTop_mono
    (fun l : ℕ => Nat.le_add_right l N) tendsto_id), fun l => hN _ (Nat.le_add_left _ _)⟩

/-- The given initial data, their approximations and the upper bounds on the approximating
proliferating and tissue densities on `Ω` for parameters in `(0,1)` supply a refining family
with uniformly bounded initial energies for any dense sequence of probes. -/
theorem exists_refinement (M : EntropyModel n) (P : M.Probes) {m₀ p₀ v₀ : E n → ℝ}
    {m₀ε : ℝ → E n → ℝ} (h₀ : InitialData M.Ω m₀ p₀ v₀)
    (hε : ApproxData M.Ω M.ρ m₀ p₀ v₀ m₀ε M.p₀ε M.v₀ε)
    (hp : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.p₀ε a x = y})
    (hv : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.v₀ε a x = y}) :
    ∃ F : M.Approximation P, Refines F m₀ p₀ v₀ := by
  obtain ⟨δ, _, C, _, hs⟩ := M.exists_trajectory
  obtain ⟨B, _, hB⟩ := M.initial_states h₀ hε hp hv
  obtain ⟨h, ht, hh⟩ := small_steps M C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually hB)
  let K (l : ℕ) := B + l
  let r (l : ℕ) := h (l + N)
  have hr : Tendsto r atTop (𝓝[>] 0) := ht.comp
    (tendsto_atTop_mono (fun l : ℕ => Nat.le_add_right l N) tendsto_id)
  have hstep (l) := (hh (l + N)).1
  have hle (l) := (hh (l + N)).2.1
  choose u hm hu hw he using fun l : ℕ => hN (l + N) (Nat.le_add_left _ _) (K l)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  choose k φ hφ hconst hprobe hnet using fun l => trial_family M P l (sq_pos_of_pos (hstep l).pos)
  choose t ht₀ using fun l => hs (hstep l) (hh (l + N)).2.2 (hstep l).pos
    (fun i => (hφ l i).contDiffOn) (u l)
  have hini (l) : ((t l).u 0).total ≤ B := by rw [ht₀]; exact he l
  have hprobes (j) : ∀ᶠ l in atTop, ∃ i, φ l i = P.ψ j :=
    (eventually_gt_atTop j).mono fun l hl => hprobe l j hl
  let F : M.Approximation P := ⟨K, r, r, k, φ, δ, C, B, t, hini, hle, hle,
    hr.mono_right nhdsWithin_le_nhds, hprobes⟩
  refine ⟨F, ⟨tendsto_atTop_add_const_left atTop B tendsto_natCast_atTop_atTop,
    hr.mono_right nhdsWithin_le_nhds, hconst, hφ, hnet, ?_, ?_, ?_⟩⟩
  · change TendstoUniformlyOn (fun l => ((t l).u 0).m) _ _ _
    simp_rw [ht₀, hm]
    exact fun s hs => hr.eventually (hε.2.1 s hs)
  · change TendstoUniformlyOn (fun l => ((t l).u 0).p) _ _ _
    simp_rw [ht₀, hu]
    exact fun s hs => hr.eventually (hε.2.2.1 s hs)
  · change TendstoUniformlyOn (fun l => ((t l).u 0).v) _ _ _
    simp_rw [ht₀, hw]
    exact fun s hs => hr.eventually (hε.2.2.2.1 s hs)

end TrialSelection

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

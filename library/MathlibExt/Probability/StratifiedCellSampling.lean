/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.ProportionalStratification

/-!
# Stratified sampling with one point in each cell

The integral of a function $f$ over the unit cube $[0,1]^d$ is estimated by dividing the cube into
the $n = m^d$ cells of side $1/m$, drawing one uniform point $U_k$ in each cell $c_k$,
independently, and averaging: $\frac{1}{n} \sum_k f(U_k)$. This module bounds the mean squared error
of this estimate for a continuously differentiable $f$, and gives the limit of this error multiplied
by $m^{d+2}$.

## Main results

* `stratified_cell_sampling`: the mean squared error is at most $\sum_i G_i^2 / (12\, m^{d+2})$ for
  every $m \ge 1$ when $|\partial_i f| \le G_i$ on the cube, and $m^{d+2}$ times it tends to
  $\frac{1}{12} \int \sum_i (\partial_i f)^2$ as $m \to \infty$.

## Implementation notes

The cell with index $k : \{0, \dots, m - 1\}^d$ is `cell m k`, a product of half-open intervals. The
error is $n^{-2} \sum_k \mathrm{Var}_k f$, where $\mathrm{Var}_k$ is the variance under the uniform
law on cell $k$, by the variance of the stratified estimator with one draw in each cell
(`Stratification.variance_proportional_of_indep`). The uniform law on a cell is the product of the
uniform laws on its sides.

* For the bound, the variance of a function of independent coordinates that is $G_i$-Lipschitz in
  coordinate $i$ is at most $\sum_i G_i^2 h^2 / 12$ on a cell of side $h$: by induction on $d$, the
  variance is the mean of the variances in the first coordinate plus the variance of the mean in the
  first coordinate, and in one coordinate $\mathrm{Var}\, g \le E (g - g(c))^2 \le G^2 h^2 / 12$,
  with $c$ the middle of the interval.
* For the limit, on a cell with corner $z$ let $L(x) = Df(z)\, x$. Then
  $\mathrm{Var}\, L = h^2 \sum_i (\partial_i f(z))^2 / 12$, and $|\mathrm{Var} f - \mathrm{Var} L|$
  is at most the oscillation of $f - L$ times the sum of the oscillations of $f$ and $L$ on the
  cell, which is $o(h^2)$ by the mean value theorem and the uniform continuity of $Df$ on the cube.
  The sum over the cells is then a Riemann sum of $\sum_i (\partial_i f)^2$.

## References

* S. Haber, *A Modified Monte-Carlo Quadrature*, Mathematics of Computation 20 (1966) (not read;
  unverified)
* A. Carpentier and R. Munos, *Adaptive Stratified Sampling for Monte-Carlo Integration of
  Differentiable Functions*, Advances in Neural Information Processing Systems 25 (2012) (not read;
  unverified)
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExt.Probability.StratifiedCellSampling

/-! ### The uniform law on an interval -/

section Interval

variable {h : ℝ}

-- The uniform law on `[a, a + h)`.
private def unif (a h : ℝ) : Measure ℝ := volume[|Ico a (a + h)]

private theorem volume_Ico_add (a : ℝ) : volume (Ico a (a + h)) = ENNReal.ofReal h := by
  rw [Real.volume_Ico, add_sub_cancel_left]

private theorem isProbabilityMeasure_unif (a : ℝ) (hh : 0 < h) : IsProbabilityMeasure (unif a h) :=
  cond_isProbabilityMeasure_of_finite (by rw [volume_Ico_add]; simpa using hh)
    (by rw [volume_Ico_add]; exact ENNReal.ofReal_ne_top)

private theorem ae_unif (a : ℝ) : ∀ᵐ x ∂(unif a h), x ∈ Ico a (a + h) :=
  ae_cond_mem measurableSet_Ico

-- An integral against the uniform law is an average over the interval.
private theorem integral_unif (a : ℝ) (hh : 0 < h) (g : ℝ → ℝ) :
    ∫ x, g x ∂(unif a h) = h⁻¹ * ∫ x in a..a + h, g x := by
  rw [unif, ProbabilityTheory.cond, integral_smul_measure, volume_Ico_add, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hh.le, smul_eq_mul, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

private theorem integral_id_unif (a : ℝ) (hh : 0 < h) : ∫ x, x ∂(unif a h) = a + h / 2 := by
  rw [integral_unif a hh, integral_id]
  field_simp
  ring

private theorem integral_sub_sq_unif (a : ℝ) (hh : 0 < h) :
    ∫ x, (x - (a + h / 2)) ^ 2 ∂(unif a h) = h ^ 2 / 12 := by
  rw [integral_unif a hh, intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
  field_simp
  ring

-- A function bounded on the interval is integrable for the uniform law.
private theorem integrable_unif (a : ℝ) (hh : 0 < h) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (unif a h)) {C : ℝ} (hC : ∀ x ∈ Ico a (a + h), |g x| ≤ C) :
    Integrable g (unif a h) := by
  have := isProbabilityMeasure_unif a hh
  exact Integrable.of_bound hg C (by filter_upwards [ae_unif a] with x hx using hC x hx)

-- The variance of `x ↦ c x` under the uniform law is `c² h² / 12`.
private theorem variance_mul_unif (a c : ℝ) (hh : 0 < h) :
    Var[fun x => c * x; unif a h] = c ^ 2 * (h ^ 2 / 12) := by
  rw [show (fun x : ℝ => c * x) = fun x => c * id x from rfl, variance_const_mul,
    variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq]
  rw [integral_id_unif a hh, integral_sub_sq_unif a hh]

-- A function that is `G`-Lipschitz on the interval has variance at most `G² h² / 12`.
private theorem variance_unif_le (a : ℝ) (hh : 0 < h) {g : ℝ → ℝ} {G : ℝ} (hg : Measurable g)
    (hG : ∀ s ∈ Ico a (a + h), ∀ t ∈ Ico a (a + h), |g t - g s| ≤ G * |t - s|) :
    Var[g; unif a h] ≤ G ^ 2 * (h ^ 2 / 12) := by
  have := isProbabilityMeasure_unif a hh
  have hc : a + h / 2 ∈ Ico a (a + h) := ⟨by linarith, by linarith⟩
  calc Var[g; unif a h] = Var[fun x => g x - g (a + h / 2); unif a h] :=
        (variance_sub_const hg.aestronglyMeasurable _).symm
    _ ≤ ∫ x, (g x - g (a + h / 2)) ^ 2 ∂(unif a h) :=
        variance_le_expectation_sq (hg.sub measurable_const).aestronglyMeasurable
    _ ≤ ∫ x, G ^ 2 * (x - (a + h / 2)) ^ 2 ∂(unif a h) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) ?_ ?_
        · refine integrable_unif a hh (by fun_prop) (C := G ^ 2 * h ^ 2) fun x hx => ?_
          have : |x - (a + h / 2)| ≤ h := by
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          rw [abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg G)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        · filter_upwards [ae_unif a] with x hx
          calc (g x - g (a + h / 2)) ^ 2 = |g x - g (a + h / 2)| ^ 2 := (sq_abs _).symm
            _ ≤ (G * |x - (a + h / 2)|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hG _ hc x hx) 2
            _ = G ^ 2 * (x - (a + h / 2)) ^ 2 := by rw [mul_pow, sq_abs]
    _ = G ^ 2 * (h ^ 2 / 12) := by rw [integral_const_mul, integral_sub_sq_unif a hh]

end Interval

/-! ### Boxes -/

section Box

variable {d : ℕ} {h : ℝ}

-- The box `∏ i, [a i, a i + h)`.
private def box (a : Fin d → ℝ) (h : ℝ) : Set (Fin d → ℝ) :=
  Set.pi univ fun i => Ico (a i) (a i + h)

private theorem measurableSet_box (a : Fin d → ℝ) : MeasurableSet (box a h) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

-- The uniform law on a box is the product of the uniform laws on its sides.
private theorem cond_box (a : Fin d → ℝ) (hh : 0 < h) :
    volume[|box a h] = Measure.pi fun i => unif (a i) h := by
  have : ∀ i, IsProbabilityMeasure (unif (a i) h) := fun i => isProbabilityMeasure_unif (a i) hh
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [cond_apply (measurableSet_box a), box, ← Set.pi_inter_distrib, volume_pi_pi, volume_pi_pi]
  simp only [unif, cond_apply measurableSet_Ico, volume_Ico_add, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

private theorem ae_box (a : Fin d → ℝ) (hh : 0 < h) :
    ∀ᵐ x ∂(Measure.pi fun i => unif (a i) h), x ∈ box a h := by
  rw [← cond_box a hh]
  exact ae_cond_mem (measurableSet_box a)

private theorem cons_mem_box {a : Fin (d + 1) → ℝ} {s : ℝ} {y : Fin d → ℝ} :
    (Fin.cons s y : Fin (d + 1) → ℝ) ∈ box a h ↔
      s ∈ Ico (a 0) (a 0 + h) ∧ y ∈ box (fun j => a j.succ) h := by
  simp [box, Fin.forall_fin_succ]

private theorem update_mem_box {a : Fin d → ℝ} {y : Fin d → ℝ} (hy : y ∈ box a h) (j : Fin d)
    {t : ℝ} (ht : t ∈ Ico (a j) (a j + h)) : Function.update y j t ∈ box a h := by
  intro i _
  rcases eq_or_ne i j with rfl | hij
  · simpa using ht
  · simpa [Function.update_of_ne hij] using hy i (mem_univ i)

end Box

/-! ### The variance of a function of independent uniform coordinates -/

section Tensorization

variable {h : ℝ}

-- `F` is `G i`-Lipschitz in its coordinate `i` on the box.
private def CoordLip {d : ℕ} (a : Fin d → ℝ) (h : ℝ) (F : (Fin d → ℝ) → ℝ) (G : Fin d → ℝ) :
    Prop :=
  ∀ x ∈ box a h, ∀ i, ∀ t ∈ Ico (a i) (a i + h),
    |F (Function.update x i t) - F x| ≤ G i * |t - x i|

-- For a probability measure, `∫ (X - m)² = Var X + (E X - m)²`.
private theorem integral_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (m : ℝ) :
    ∫ ω, (X ω - m) ^ 2 ∂μ = Var[X; μ] + (μ[X] - m) ^ 2 := by
  have hi : Integrable X μ := hX.integrable one_le_two
  have hi2 : Integrable (fun ω => X ω ^ 2) μ := hX.integrable_sq
  have e : (fun ω => (X ω - m) ^ 2) = fun ω => (X ω ^ 2 - 2 * m * X ω) + m ^ 2 := by
    funext ω; ring
  rw [e, integral_add (f := fun ω => X ω ^ 2 - 2 * m * X ω) (g := fun _ => m ^ 2)
      (hi2.sub (hi.const_mul _)) (integrable_const _),
    integral_sub (f := fun ω => X ω ^ 2) (g := fun ω => 2 * m * X ω) hi2 (hi.const_mul _),
    integral_const_mul, integral_const, variance_eq_sub hX]
  simp only [Pi.pow_apply, probReal_univ, smul_eq_mul, one_mul]
  ring

-- **Tensorization of the variance.** Under the product of the uniform laws on the sides of a
-- box, a function that is `G i`-Lipschitz in each coordinate `i` has variance at most
-- `(∑ i, G i²) h² / 12`. Induction on the dimension: the variance is the mean of the variances in
-- the first coordinate plus the variance of the mean in the first coordinate.
private theorem variance_pi_le (hh : 0 < h) : ∀ (d : ℕ) (a : Fin d → ℝ) (F : (Fin d → ℝ) → ℝ)
    (G : Fin d → ℝ) (C : ℝ), Measurable F → (∀ x ∈ box a h, |F x| ≤ C) → CoordLip a h F G →
    Var[F; Measure.pi fun i => unif (a i) h] ≤ (∑ i, G i ^ 2) * (h ^ 2 / 12)
  | 0, a, F, G, C, _, _, _ => by
      rw [Measure.pi_of_empty, variance_dirac]
      simp
  | d + 1, a, F, G, C, hF, hC, hL => by
      have : ∀ i, IsProbabilityMeasure (unif (a i) h) := fun i =>
        isProbabilityMeasure_unif (a i) hh
      set μ0 := unif (a 0) h with hμ0
      set ν := Measure.pi fun j : Fin d => unif (a j.succ) h with hν
      set a' : Fin d → ℝ := fun j => a j.succ with ha'
      let c : ℝ × (Fin d → ℝ) → Fin (d + 1) → ℝ := fun p => Fin.cons p.1 p.2
      have hmp : MeasurePreserving c (μ0.prod ν) (Measure.pi fun i => unif (a i) h) := by
        have := (measurePreserving_piFinSuccAbove (fun i : Fin (d + 1) => unif (a i) h) 0).symm
        simp only [Fin.succAbove_zero] at this
        convert this using 1
        ext p
        simp [c, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hc : Measurable c := hmp.measurable
      set Φ : ℝ × (Fin d → ℝ) → ℝ := fun p => F (c p) with hΦdef
      have hΦ : Measurable Φ := hF.comp hc
      have hsupp : ∀ᵐ p ∂(μ0.prod ν), c p ∈ box a h :=
        hmp.quasiMeasurePreserving.ae (ae_box a hh)
      have hΦi : Integrable Φ (μ0.prod ν) :=
        Integrable.of_bound hΦ.aestronglyMeasurable C (by
          filter_upwards [hsupp] with p hp using hC _ hp)
      set Ψ : (Fin d → ℝ) → ℝ := fun y => ∫ s, Φ (s, y) ∂μ0 with hΨdef
      have hΨ : Measurable Ψ := (hΦ.stronglyMeasurable.integral_prod_left' (μ := μ0)).measurable
      set m := ∫ p, Φ p ∂(μ0.prod ν) with hm
      have hmΨ : m = ∫ y, Ψ y ∂ν := integral_prod_symm Φ hΦi
      -- The slices in the first coordinate.
      have hslice : ∀ y ∈ box a' h, ∀ s ∈ Ico (a 0) (a 0 + h), |Φ (s, y)| ≤ C := fun y hy s hs =>
        hC _ (cons_mem_box.mpr ⟨hs, hy⟩)
      have hsm : ∀ y, Measurable fun s => Φ (s, y) := fun y => hΦ.comp measurable_prodMk_right
      have hsi : ∀ y ∈ box a' h, Integrable (fun s => Φ (s, y)) μ0 := fun y hy =>
        integrable_unif (a 0) hh (hsm y).aestronglyMeasurable (hslice y hy)
      have hΨC : ∀ y ∈ box a' h, |Ψ y| ≤ C := by
        intro y hy
        have := norm_integral_le_of_norm_le_const (μ := μ0) (f := fun s => Φ (s, y)) (C := C)
          (by filter_upwards [ae_unif (a 0)] with s hs using hslice y hy s hs)
        simpa using this
      have hΨL : CoordLip a' h Ψ (fun j => G j.succ) := by
        intro y hy j t ht
        have hy' := update_mem_box hy j ht
        rw [hΨdef]
        dsimp only
        rw [← integral_sub (hsi _ hy') (hsi _ hy)]
        have := norm_integral_le_of_norm_le_const (μ := μ0)
          (f := fun s => Φ (s, Function.update y j t) - Φ (s, y)) (C := G j.succ * |t - y j|)
          (by
            filter_upwards [ae_unif (a 0)] with s hs
            have hx : (Fin.cons s y : Fin (d + 1) → ℝ) ∈ box a h := cons_mem_box.mpr ⟨hs, hy⟩
            have := hL _ hx j.succ t ht
            simpa [Φ, c, Fin.cons_update] using this)
        simpa using this
      have hvar : ∀ y ∈ box a' h, Var[fun s => Φ (s, y); μ0] ≤ G 0 ^ 2 * (h ^ 2 / 12) := by
        intro y hy
        refine variance_unif_le (a 0) hh (hsm y) fun s hs t ht => ?_
        have hx : (Fin.cons s y : Fin (d + 1) → ℝ) ∈ box a h := cons_mem_box.mpr ⟨hs, hy⟩
        have := hL _ hx 0 t ht
        simpa [Φ, c, Fin.update_cons_zero] using this
      have hIH := variance_pi_le hh d a' Ψ (fun j => G j.succ) C hΨ hΨC hΨL
      have hΨi : MemLp Ψ 2 ν :=
        MemLp.of_bound hΨ.aestronglyMeasurable C (by
          filter_upwards [ae_box a' hh] with y hy using hΨC y hy)
      have hsq : Integrable (fun y => (Ψ y - m) ^ 2) ν := (hΨi.sub (memLp_const m)).integrable_sq
      calc Var[F; Measure.pi fun i => unif (a i) h]
          = Var[Φ; μ0.prod ν] := by
            rw [← hmp.map_eq, variance_map hF.aemeasurable hc.aemeasurable]
            rfl
        _ = ∫ y, ∫ s, (Φ (s, y) - m) ^ 2 ∂μ0 ∂ν := by
            rw [variance_eq_integral hΦ.aemeasurable,
              integral_prod_symm (fun p => (Φ p - m) ^ 2)]
            refine Integrable.of_bound (by fun_prop) ((C + |m|) ^ 2) ?_
            filter_upwards [hsupp] with p hp
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            exact (abs_sub _ _).trans (by linarith [hC _ hp])
        _ ≤ ∫ y, (G 0 ^ 2 * (h ^ 2 / 12) + (Ψ y - m) ^ 2) ∂ν := by
            refine integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun y => integral_nonneg fun s => sq_nonneg _) ?_ ?_
            · exact (integrable_const _).add hsq
            · filter_upwards [ae_box a' hh] with y hy
              have hy2 : MemLp (fun s => Φ (s, y)) 2 μ0 :=
                MemLp.of_bound (hsm y).aestronglyMeasurable C (by
                  filter_upwards [ae_unif (a 0)] with s hs using hslice y hy s hs)
              rw [integral_sub_sq_eq hy2 m]
              exact add_le_add (hvar y hy) le_rfl
        _ = G 0 ^ 2 * (h ^ 2 / 12) + Var[Ψ; ν] := by
            rw [integral_add (integrable_const _) hsq, integral_const,
              variance_eq_integral hΨ.aemeasurable, ← hmΨ]
            simp
        _ ≤ G 0 ^ 2 * (h ^ 2 / 12) + (∑ j : Fin d, G j.succ ^ 2) * (h ^ 2 / 12) := by gcongr
        _ = (∑ i, G i ^ 2) * (h ^ 2 / 12) := by rw [Fin.sum_univ_succ]; ring

end Tensorization

/-! ### The cells -/

section Cells

variable {d m : ℕ}

/-- **Cell of the grid of side $1/m$ on the unit cube.** For natural numbers $d$ and $m$ and an
index $k \in \{0, \dots, m - 1\}^d$, the cell is the product $\prod_{i=1}^{d} [k_i/m, (k_i + 1)/m)$
of half-open intervals; for $d = 0$ it is the single point of $\mathbb{R}^0$.

Source: introduced here as notation. -/
def cell (m : ℕ) (k : Fin d → Fin m) : Set (Fin d → ℝ) :=
  Set.pi univ fun i => Ico (((k i : ℕ) : ℝ) / m) (((k i : ℕ) + 1) / m)

-- The lower corner of a cell.
private def corner (m : ℕ) (k : Fin d → Fin m) : Fin d → ℝ := fun i => ((k i : ℕ) : ℝ) / m

private theorem cell_eq_box (m : ℕ) (k : Fin d → Fin m) : cell m k = box (corner m k) (1 / m) := by
  unfold cell box corner
  simp only [add_div]

private theorem measurableSet_cell (m : ℕ) (k : Fin d → Fin m) : MeasurableSet (cell m k) :=
  cell_eq_box m k ▸ measurableSet_box _

private theorem cell_subset_Icc (hm : 0 < m) (k : Fin d → Fin m) :
    cell m k ⊆ Icc (0 : Fin d → ℝ) 1 := by
  intro x hx
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · intro i
    have := (hx i (mem_univ i)).1
    exact le_trans (by positivity) this
  · intro i
    have h1 := (hx i (mem_univ i)).2
    have h2 : ((k i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (k i).isLt
    have : (((k i : ℕ) : ℝ) + 1) / m ≤ 1 := by rw [div_le_one hm']; exact h2
    exact (h1.trans_le this).le

private theorem corner_mem_cell (hm : 0 < m) (k : Fin d → Fin m) : corner m k ∈ cell m k := by
  rw [cell_eq_box]
  intro i _
  have : (0 : ℝ) < 1 / m := by positivity
  exact ⟨le_rfl, by linarith⟩

-- Two points of a cell are at distance less than `1 / m`.
private theorem norm_sub_le_of_mem_cell (hm : 0 < m) {k : Fin d → Fin m} {x y : Fin d → ℝ}
    (hx : x ∈ cell m k) (hy : y ∈ cell m k) : ‖x - y‖ ≤ 1 / m := by
  rw [cell_eq_box] at hx hy
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h1 := hx i (mem_univ i)
  have h2 := hy i (mem_univ i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem disjoint_cell (hm : 0 < m) {k k' : Fin d → Fin m} (hk : k ≠ k') :
    Disjoint (cell m k) (cell m k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hk
  funext i
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := hx i (mem_univ i)
  have h2 := hx' i (mem_univ i)
  simp only [mem_Ico, div_le_iff₀ hm', lt_div_iff₀ hm'] at h1 h2
  apply Fin.ext
  have b1 : (k i : ℕ) < k' i + 1 := by
    exact_mod_cast (show ((k i : ℕ) : ℝ) < (k' i : ℕ) + 1 by linarith)
  have b2 : (k' i : ℕ) < k i + 1 := by
    exact_mod_cast (show ((k' i : ℕ) : ℝ) < (k i : ℕ) + 1 by linarith)
  omega

-- The cells cover the half-open cube.
private theorem exists_mem_cell (hm : 0 < m) {x : Fin d → ℝ}
    (hx : x ∈ Set.pi univ fun _ => Ico (0 : ℝ) 1) : ∃ k : Fin d → Fin m, x ∈ cell m k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : ∀ i, ⌊x i * m⌋₊ < m := fun i => by
    have h := hx i (mem_univ i)
    have : x i * m < m := by nlinarith [h.2]
    exact (Nat.floor_lt (by nlinarith [h.1])).mpr this
  refine ⟨fun i => ⟨⌊x i * m⌋₊, hlt i⟩, fun i _ => ?_⟩
  have h := hx i (mem_univ i)
  simp only [mem_Ico, div_le_iff₀ hm', lt_div_iff₀ hm']
  exact ⟨Nat.floor_le (by nlinarith [h.1]), Nat.lt_floor_add_one _⟩

private theorem volume_cell (m : ℕ) (k : Fin d → Fin m) :
    volume (cell m k) = ENNReal.ofReal (1 / m) ^ d := by
  rw [cell_eq_box, box, volume_pi_pi]
  simp

private theorem volume_Icc_unit : volume (Icc (0 : Fin d → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]
  simp

private instance isProbabilityMeasure_cube :
    IsProbabilityMeasure (volume.restrict (Icc (0 : Fin d → ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_Icc_unit]⟩

-- The cells of side `1 / m` stratify the uniform law on the unit cube.
private def strat (hm : 0 < m) :
    Stratification (volume.restrict (Icc (0 : Fin d → ℝ) 1)) (Fin d → Fin m) where
  cell := cell m
  measurableSet_cell := measurableSet_cell m
  disjoint _ _ hk := disjoint_cell hm hk
  covers := by
    have h := (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ => 0) (g := fun _ => 1)).mem_iff
    rw [← volume_pi] at h
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h] with x hx hxe
    obtain ⟨k, hk⟩ := exists_mem_cell hm (hxe.mpr hx)
    exact mem_iUnion.mpr ⟨k, hk⟩
  mass_ne_zero k := by
    rw [Measure.restrict_apply (measurableSet_cell m k),
      inter_eq_left.mpr (cell_subset_Icc hm k), volume_cell]
    simp [hm.ne']

private theorem strat_weight (hm : 0 < m) (k : Fin d → Fin m) :
    (strat hm).weight k = (1 / m) ^ d := by
  simp only [Stratification.weight, strat, measureReal_def, Measure.restrict_apply
    (measurableSet_cell m k), inter_eq_left.mpr (cell_subset_Icc hm k), volume_cell,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / m by positivity)]

-- The uniform law on a cell is the product of the uniform laws on its sides.
private theorem cond_cell (hm : 0 < m) (k : Fin d → Fin m) :
    volume[|cell m k] = Measure.pi fun i => unif (corner m k i) (1 / m) := by
  rw [← cond_box _ (by positivity), cell_eq_box]

private theorem cond_cube_cell (hm : 0 < m) (k : Fin d → Fin m) :
    (volume.restrict (Icc (0 : Fin d → ℝ) 1))[|cell m k] = volume[|cell m k] := by
  simp only [ProbabilityTheory.cond, Measure.restrict_apply (measurableSet_cell m k),
    Measure.restrict_restrict (measurableSet_cell m k), inter_eq_left.mpr (cell_subset_Icc hm k)]

end Cells

/-! ### The error of the estimator -/

section Error

variable {d m : ℕ} {f : (Fin d → ℝ) → ℝ}

private theorem exists_bound_cube (hf : Continuous f) :
    ∃ C, ∀ x ∈ Icc (0 : Fin d → ℝ) 1, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x hx => by simpa using hC x hx⟩

-- The mean squared error is `n⁻² ∑ₖ Var_k f`, with `n = m ^ d` and `Var_k f` the variance of `f`
-- under the uniform law on cell `k`, by `Stratification.variance_proportional_of_indep` with one
-- draw in each cell.
private theorem error_eq (hf : Continuous f) (hm : 0 < m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : (Fin d → Fin m) → Ω → Fin d → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ k, HasLaw (U k) volume[|cell m k] P) :
    ∫ ω, ((∑ k, f (U k ω)) / (m : ℝ) ^ d - ∫ x in Icc 0 1, f x) ^ 2 ∂P =
      (∑ k, Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)]) / ((m : ℝ) ^ d) ^ 2 := by
  set μ := volume.restrict (Icc (0 : Fin d → ℝ) 1) with hμ
  set S := strat (d := d) hm with hS
  obtain ⟨C, hC⟩ := exists_bound_cube hf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfμ : MemLp f 2 μ :=
    MemLp.of_bound hf.aestronglyMeasurable C (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simpa using hC x hx)
  have hn : 0 < m ^ d := pow_pos hm d
  have hk : ∀ j : Fin d → Fin m, (((fun _ => 1) j : ℕ) : ℝ) = ((m ^ d : ℕ) : ℝ) * S.weight j := by
    intro j
    rw [strat_weight]
    push_cast
    rw [← mul_pow, mul_one_div_cancel hm'.ne', one_pow]
  have hcond : ∀ k, μ[|S.cell k] = volume[|cell m k] := cond_cube_cell hm
  let X : (Σ _ : Fin d → Fin m, Fin 1) → Ω → Fin d → ℝ := fun t => U t.1
  have hX : ∀ t, HasLaw (X t) μ[|S.cell t.1] P := fun t => by
    rw [hcond]
    exact hlaw t.1
  have hi : iIndepFun X P := by
    refine hindep.precomp (g := fun t : Σ _ : Fin d → Fin m, Fin 1 => t.1) ?_
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    simp only at hab
    subst hab
    simp [Subsingleton.elim a2 b2]
  have hvar := S.variance_proportional_of_indep (k := fun _ => 1) hfμ hn hk hX hi
  have hest : (fun ω => S.estimator f (fun _ => 1) fun t => X t ω) =
      fun ω => (∑ k, f (U k ω)) / (m : ℝ) ^ d := by
    funext ω
    rw [S.estimator_eq_mean f hn hk, Fintype.sum_sigma]
    simp [X]
  rw [hest] at hvar
  have hfk : ∀ k, MemLp (fun ω => f (U k ω)) 2 P := fun k =>
    (hlaw k).memLp_comp (hcond k ▸ S.memLp_cond hfμ k)
  have hsum : MemLp (fun ω => (∑ k, f (U k ω)) / (m : ℝ) ^ d) 2 P := by
    simp_rw [div_eq_mul_inv]
    exact (memLp_finsetSum _ fun k _ => hfk k).mul_const _
  have hmean : ∫ ω, (∑ k, f (U k ω)) / (m : ℝ) ^ d ∂P = ∫ x, f x ∂μ := by
    rw [integral_div, integral_finsetSum _ fun k _ => (hfk k).integrable one_le_two,
      S.integral_eq_sum_cond (hfμ.integrable one_le_two), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [strat_weight, hcond, ← (hlaw k).integral_comp hf.aestronglyMeasurable, one_div_pow,
      one_div_mul_eq_div]
    rfl
  rw [show (∫ x in Icc 0 1, f x) = ∫ x, f x ∂μ from rfl, integral_sub_sq_eq hsum, hmean, sub_self,
    hvar, Stratification.withinVariance]
  have hw : ∀ j, S.weight j * Var[f; μ[|S.cell j]] =
      (1 / m) ^ d * Var[f; Measure.pi fun i => unif (corner m j i) (1 / m)] := fun j => by
    rw [hcond, cond_cell hm, hS, strat_weight]
  rw [show (∑ j, S.weight j * Var[f; (volume.restrict (Icc (0 : Fin d → ℝ) 1))[|S.cell j]]) =
      ∑ j, (1 / m) ^ d * Var[f; Measure.pi fun i => unif (corner m j i) (1 / m)] from
    Finset.sum_congr rfl fun j _ => hw j, ← Finset.mul_sum]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, one_div_pow, one_div_mul_eq_div, div_div, sq]

-- A bound on the partial derivatives on the unit cube makes `f` Lipschitz in each coordinate on
-- each cell.
private theorem coordLip_of_fderiv (hf : ContDiff ℝ 1 f) (hm : 0 < m) {G : Fin d → ℝ}
    (hG : ∀ x ∈ Icc (0 : Fin d → ℝ) 1, ∀ i, |fderiv ℝ f x (Pi.single i 1)| ≤ G i)
    (k : Fin d → Fin m) : CoordLip (corner m k) (1 / m) f G := by
  intro x hx i t ht
  have hd : ∀ τ, HasDerivAt (fun τ => f (Function.update x i τ))
      (fderiv ℝ f (Function.update x i τ) (Pi.single i 1)) τ := fun τ =>
    ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_update x i τ)
  have hxi : x i ∈ Ico (corner m k i) (corner m k i + 1 / m) := hx i (mem_univ i)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => f (Function.update x i τ)) (fun τ _ => (hd τ).hasDerivWithinAt)
    (fun τ hτ => by
      have hmem : Function.update x i τ ∈ cell m k := by
        rw [cell_eq_box]
        exact update_mem_box hx i hτ
      simpa [Real.norm_eq_abs] using hG _ (cell_subset_Icc hm k hmem) i)
    (convex_Ico _ _) hxi ht
  simpa [Real.norm_eq_abs, Function.update_eq_self] using this

-- Item 1 for one `m`.
private theorem error_le (hf : ContDiff ℝ 1 f) (hm : 0 < m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : (Fin d → Fin m) → Ω → Fin d → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ k, HasLaw (U k) volume[|cell m k] P) {G : Fin d → ℝ}
    (hG : ∀ x ∈ Icc (0 : Fin d → ℝ) 1, ∀ i, |fderiv ℝ f x (Pi.single i 1)| ≤ G i) :
    ∫ ω, ((∑ k, f (U k ω)) / (m : ℝ) ^ d - ∫ x in Icc 0 1, f x) ^ 2 ∂P ≤
      (∑ i, G i ^ 2) / (12 * (m : ℝ) ^ (d + 2)) := by
  rw [error_eq hf.continuous hm hindep hlaw]
  obtain ⟨C, hC⟩ := exists_bound_cube hf.continuous
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv : ∀ k : Fin d → Fin m, Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)] ≤
      (∑ i, G i ^ 2) * ((1 / m) ^ 2 / 12) := fun k =>
    variance_pi_le (by positivity) d (corner m k) f G C hf.continuous.measurable
      (fun x hx => hC x (cell_subset_Icc hm k (by rw [cell_eq_box]; exact hx)))
      (coordLip_of_fderiv hf hm hG k)
  calc (∑ k, Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)]) / ((m : ℝ) ^ d) ^ 2
      ≤ (∑ _k : Fin d → Fin m, (∑ i, G i ^ 2) * ((1 / m) ^ 2 / 12)) / ((m : ℝ) ^ d) ^ 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => hv k) (by positivity)
    _ = (∑ i, G i ^ 2) / (12 * (m : ℝ) ^ (d + 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

end Error

/-! ### The limit -/

section Limit

variable {d m : ℕ} {f : (Fin d → ℝ) → ℝ}

-- If `|φ - c| ≤ ε` almost surely, then `|E φ - c| ≤ ε`.
private theorem abs_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {φ : Ω → ℝ} (hφ : Integrable φ ρ) {c ε : ℝ}
    (h : ∀ᵐ ω ∂ρ, |φ ω - c| ≤ ε) : |∫ ω, φ ω ∂ρ - c| ≤ ε := by
  have e : ∫ ω, φ ω ∂ρ - c = ∫ ω, (φ ω - c) ∂ρ := by
    rw [integral_sub hφ (integrable_const c), integral_const]
    simp
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun ω => φ ω - c) h
  simpa using this

-- If `X`, `Y` and `X - Y` vary by at most `a`, `b` and `r` on a set that carries the probability
-- measure, then `|Var X - Var Y| ≤ r (a + b)`.
private theorem abs_variance_sub_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {S : Set Ω} (hS : ∀ᵐ ω ∂ρ, ω ∈ S) {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) {a b r : ℝ} (hXo : ∀ x ∈ S, ∀ y ∈ S, |X x - X y| ≤ a)
    (hYo : ∀ x ∈ S, ∀ y ∈ S, |Y x - Y y| ≤ b)
    (hRo : ∀ x ∈ S, ∀ y ∈ S, |(X x - Y x) - (X y - Y y)| ≤ r) :
    |Var[X; ρ] - Var[Y; ρ]| ≤ r * (a + b) := by
  obtain ⟨x0, hx0⟩ := hS.exists
  have hr : 0 ≤ r := by simpa using hRo x0 hx0 x0 hx0
  have bound : ∀ {Z : Ω → ℝ} {c : ℝ}, Measurable Z → (∀ x ∈ S, ∀ y ∈ S, |Z x - Z y| ≤ c) →
      MemLp Z 2 ρ := fun {Z c} hZ hZo =>
    MemLp.of_bound hZ.aestronglyMeasurable (|Z x0| + c) (by
      filter_upwards [hS] with x hx
      have := hZo x hx x0 hx0
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (Z x) (Z x0)])
  have hXm := bound hX hXo
  have hYm := bound hY hYo
  have hXi := hXm.integrable one_le_two
  have hYi := hYm.integrable one_le_two
  have cen : ∀ {Z : Ω → ℝ} {c : ℝ}, Integrable Z ρ → (∀ x ∈ S, ∀ y ∈ S, |Z x - Z y| ≤ c) →
      ∀ x ∈ S, |Z x - ∫ ω, Z ω ∂ρ| ≤ c := fun {Z c} hZi hZo x hx => by
    rw [abs_sub_comm]
    exact abs_integral_sub_le hZi (by filter_upwards [hS] with y hy using hZo y hy x hx)
  have hcX := cen hXi hXo
  have hcY := cen hYi hYo
  have hcR := cen (hXi.sub hYi) hRo
  have h1 : Integrable (fun ω => (X ω - ∫ x, X x ∂ρ) ^ 2) ρ :=
    (hXm.sub (memLp_const _)).integrable_sq
  have h2 : Integrable (fun ω => (Y ω - ∫ x, Y x ∂ρ) ^ 2) ρ :=
    (hYm.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral hX.aemeasurable, variance_eq_integral hY.aemeasurable,
    ← integral_sub h1 h2]
  have := norm_integral_le_of_norm_le_const (μ := ρ) (C := r * (a + b))
    (f := fun ω => (X ω - ∫ ω, X ω ∂ρ) ^ 2 - (Y ω - ∫ ω, Y ω ∂ρ) ^ 2) (by
      filter_upwards [hS] with x hx
      have hR := hcR x hx
      rw [integral_sub' hXi hYi] at hR
      simp only [Pi.sub_apply] at hR
      rw [Real.norm_eq_abs, show (X x - ∫ ω, X ω ∂ρ) ^ 2 - (Y x - ∫ ω, Y ω ∂ρ) ^ 2 =
        ((X x - Y x) - ((∫ ω, X ω ∂ρ) - ∫ ω, Y ω ∂ρ)) * ((X x - ∫ ω, X ω ∂ρ) +
          (Y x - ∫ ω, Y ω ∂ρ)) by ring, abs_mul]
      exact mul_le_mul hR ((abs_add_le _ _).trans (add_le_add (hcX x hx) (hcY x hx)))
        (abs_nonneg _) hr)
  simpa using this

-- The variance of a linear form under the uniform law on a box.
private theorem variance_clm {h : ℝ} (hh : 0 < h) (a : Fin d → ℝ) (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    Var[fun x => L x; Measure.pi fun i => unif (a i) h] =
      (∑ i, L (Pi.single i 1) ^ 2) * (h ^ 2 / 12) := by
  have : ∀ i, IsProbabilityMeasure (unif (a i) h) := fun i => isProbabilityMeasure_unif (a i) hh
  have e : (fun x => L x) = ∑ i, fun x : Fin d → ℝ => (fun t => L (Pi.single i 1) * t) (x i) := by
    funext x
    rw [Finset.sum_apply]
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : Fin d → ℝ) = x i • (Pi.single i 1 : Fin d → ℝ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  rw [e, variance_sum_pi fun i => ?_]
  · simp only [variance_mul_unif _ _ hh, Finset.sum_mul]
  · refine MemLp.of_bound (by fun_prop) (|L (Pi.single i 1)| * (|a i| + h)) ?_
    filter_upwards [ae_unif (a i)] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (a i), ht.1], by linarith [le_abs_self (a i), ht.2]⟩

-- On one cell, `m² Var f` is within `2 B ε` of `g(z) / 12`, where `z` is the corner of the cell,
-- `g = ∑ i, (∂ᵢ f)²`, `B` bounds `‖Df‖` on the cube and `‖Df(x) - Df(z)‖ ≤ ε` on the cell.
private theorem cell_estimate (hf : ContDiff ℝ 1 f) (hm : 0 < m) (k : Fin d → Fin m) {B ε : ℝ}
    (hB : ∀ x ∈ Icc (0 : Fin d → ℝ) 1, ‖fderiv ℝ f x‖ ≤ B)
    (hε : ∀ x ∈ cell m k, ‖fderiv ℝ f x - fderiv ℝ f (corner m k)‖ ≤ ε) :
    |(m : ℝ) ^ 2 * Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)] -
      (∑ i, fderiv ℝ f (corner m k) (Pi.single i 1) ^ 2) / 12| ≤ 2 * B * ε := by
  set z := corner m k with hz
  set L := fderiv ℝ f z with hL
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hzc : z ∈ cell m k := corner_mem_cell hm k
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z (cell_subset_Icc hm k hzc))
  have hε0 : 0 ≤ ε := by simpa using (norm_nonneg _).trans (hε z hzc)
  have hconv : Convex ℝ (cell m k) := by
    rw [cell_eq_box]
    exact convex_pi fun i _ => convex_Ico _ _
  have osc : ∀ {F : (Fin d → ℝ) → ℝ} {C : ℝ}, Differentiable ℝ F →
      (∀ x ∈ cell m k, ‖fderiv ℝ F x‖ ≤ C) → 0 ≤ C →
      ∀ x ∈ cell m k, ∀ y ∈ cell m k, |F x - F y| ≤ C / m := by
    intro F C hF hC hC0 x hx y hy
    have := hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hF w) hC hy hx
    rw [Real.norm_eq_abs] at this
    calc |F x - F y| ≤ C * ‖x - y‖ := this
      _ ≤ C * (1 / m) := mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_cell hm hx hy) hC0
      _ = C / m := by ring
  have : ∀ i, IsProbabilityMeasure (unif (z i) (1 / m)) := fun i =>
    isProbabilityMeasure_unif _ (by positivity)
  have hρS : ∀ᵐ x ∂(Measure.pi fun i => unif (z i) (1 / m)), x ∈ cell m k := by
    rw [cell_eq_box]
    exact ae_box z (by positivity)
  have hfd := osc hdiff (fun x hx => hB x (cell_subset_Icc hm k hx)) hB0
  have hLd : ∀ x ∈ cell m k, ∀ y ∈ cell m k, |L x - L y| ≤ B / m := fun x hx y hy => by
    rw [← map_sub]
    calc |L (x - y)| ≤ ‖L‖ * ‖x - y‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (x - y)
      _ ≤ B * (1 / m) := mul_le_mul (hB z (cell_subset_Icc hm k hzc))
          (norm_sub_le_of_mem_cell hm hx hy) (norm_nonneg _) hB0
      _ = B / m := by ring
  have hRd := osc (F := fun x => f x - L x) (hdiff.sub L.differentiable) (fun x hx => by
      rw [fderiv_fun_sub (hdiff x) L.differentiableAt, ContinuousLinearMap.fderiv]
      exact hε x hx) hε0
  have hvar := abs_variance_sub_le hρS hf.continuous.measurable L.continuous.measurable hfd hLd hRd
  rw [variance_clm (by positivity) z L] at hvar
  rw [show (m : ℝ) ^ 2 * Var[f; Measure.pi fun i => unif (z i) (1 / m)] -
      (∑ i, L (Pi.single i 1) ^ 2) / 12 = (m : ℝ) ^ 2 * (Var[f; Measure.pi fun i => unif (z i)
        (1 / m)] - (∑ i, L (Pi.single i 1) ^ 2) * ((1 / m) ^ 2 / 12)) by field_simp,
    abs_mul, abs_of_pos (by positivity)]
  calc (m : ℝ) ^ 2 * |Var[f; Measure.pi fun i => unif (z i) (1 / m)] -
        (∑ i, L (Pi.single i 1) ^ 2) * ((1 / m) ^ 2 / 12)|
      ≤ (m : ℝ) ^ 2 * (ε / m * (B / m + B / m)) := by gcongr
    _ = 2 * B * ε := by field_simp; ring

-- The Riemann sum of a function at the corners of the cells.
private theorem riemann_estimate (hm : 0 < m) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) {ε : ℝ}
    (hε : ∀ k : Fin d → Fin m, ∀ x ∈ cell m k, |g x - g (corner m k)| ≤ ε) :
    |(∑ k, g (corner m k)) / (m : ℝ) ^ d - ∫ x in Icc 0 1, g x| ≤ ε := by
  set S := strat (d := d) hm with hS
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hgμ : Integrable g (volume.restrict (Icc (0 : Fin d → ℝ) 1)) :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  rw [show (∫ x in Icc 0 1, g x) = _ from S.integral_eq_sum_cond hgμ, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  have hk : ∀ k, |g (corner m k) / (m : ℝ) ^ d - S.weight k *
      ∫ x, g x ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1))[|S.cell k]| ≤ (1 / m) ^ d * ε := by
    intro k
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : Fin d → ℝ) 1))[|S.cell k] :=
      cond_isProbabilityMeasure (S.mass_ne_zero k)
    have hae : ∀ᵐ x ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1))[|S.cell k], x ∈ cell m k :=
      ae_cond_mem (measurableSet_cell m k)
    have h1 := abs_integral_sub_le (S.integrable_cond hgμ k) (c := g (corner m k)) (ε := ε)
      (by filter_upwards [hae] with x hx using hε k x hx)
    rw [hS, strat_weight, show g (corner m k) / (m : ℝ) ^ d = (1 / m) ^ d * g (corner m k) by
      rw [one_div_pow, one_div_mul_eq_div], ← mul_sub, abs_mul, abs_of_pos (by positivity),
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc |∑ k, (g (corner m k) / (m : ℝ) ^ d - S.weight k *
        ∫ x, g x ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1))[|S.cell k])|
      ≤ ∑ k, |g (corner m k) / (m : ℝ) ^ d - S.weight k *
        ∫ x, g x ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1))[|S.cell k]| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d → Fin m, (1 / m) ^ d * ε := Finset.sum_le_sum fun k _ => hk k
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, ← mul_pow, mul_one_div_cancel hm'.ne', one_pow, one_mul]

-- Item 2.
private theorem tendsto_error (hf : ContDiff ℝ 1 f) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : (m : ℕ) → (Fin d → Fin m) → Ω → Fin d → ℝ}
    (hindep : ∀ m, 0 < m → iIndepFun (U m) P)
    (hlaw : ∀ m, 0 < m → ∀ k, HasLaw (U m k) volume[|cell m k] P) :
    Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (d + 2) *
        ∫ ω, ((∑ k, f (U m k ω)) / (m : ℝ) ^ d - ∫ x in Icc 0 1, f x) ^ 2 ∂P) Filter.atTop
      (nhds ((∫ x in Icc 0 1, ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) / 12)) := by
  set g : (Fin d → ℝ) → ℝ := fun x => ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2 with hgdef
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hg : Continuous g :=
    continuous_finsetSum _ fun i _ => (hDf.clm_apply continuous_const).pow 2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hDf.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hUD := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hDf.continuousOn)
  have hUg := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hg.continuousOn)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ1, hδ1, h1⟩ := hUD (η / (4 * (B + 1))) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := hUg η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ1 + 1 / δ2)
  refine ⟨N + 1, fun m hm => ?_⟩
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmN : (N : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hlt : ∀ {δ : ℝ}, 0 < δ → 1 / δ ≤ 1 / δ1 + 1 / δ2 → 1 / (m : ℝ) < δ := fun {δ} hδ hle => by
    rw [div_lt_iff₀ hm', ← div_lt_iff₀' hδ]
    linarith
  have hd1 : 1 / (m : ℝ) < δ1 := hlt hδ1 (by linarith [one_div_pos.mpr hδ2])
  have hd2 : 1 / (m : ℝ) < δ2 := hlt hδ2 (by linarith [one_div_pos.mpr hδ1])
  have hdist : ∀ k : Fin d → Fin m, ∀ x ∈ cell m k, dist x (corner m k) ≤ 1 / m := fun k x hx => by
    rw [dist_eq_norm]
    exact norm_sub_le_of_mem_cell hm0 hx (corner_mem_cell hm0 k)
  have hcube : ∀ k : Fin d → Fin m, ∀ x ∈ cell m k, x ∈ Icc (0 : Fin d → ℝ) 1 := fun k x hx =>
    cell_subset_Icc hm0 k hx
  have hcell : ∀ k : Fin d → Fin m, ∀ x ∈ cell m k,
      ‖fderiv ℝ f x - fderiv ℝ f (corner m k)‖ ≤ η / (4 * (B + 1)) := fun k x hx => by
    rw [← dist_eq_norm]
    exact (h1 x (hcube k x hx) _ (hcube k _ (corner_mem_cell hm0 k))
      ((hdist k x hx).trans_lt hd1)).le
  have hgc : ∀ k : Fin d → Fin m, ∀ x ∈ cell m k, |g x - g (corner m k)| ≤ η := fun k x hx => by
    rw [← Real.dist_eq]
    exact (h2 x (hcube k x hx) _ (hcube k _ (corner_mem_cell hm0 k))
      ((hdist k x hx).trans_lt hd2)).le
  have hR := riemann_estimate hm0 hg hgc
  rw [Real.dist_eq, error_eq hf.continuous hm0 (hindep m hm0) (hlaw m hm0)]
  rw [show (m : ℝ) ^ (d + 2) * ((∑ k, Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)]) /
      ((m : ℝ) ^ d) ^ 2) = (∑ k, (m : ℝ) ^ 2 *
        Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)]) / (m : ℝ) ^ d by
    rw [← Finset.mul_sum]
    field_simp
    ring]
  have hA : |(∑ k, (m : ℝ) ^ 2 * Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)]) /
      (m : ℝ) ^ d - (∑ k, g (corner m k) / 12) / (m : ℝ) ^ d| ≤
        2 * B * (η / (4 * (B + 1))) := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (pow_pos hm' d),
      div_le_iff₀ (pow_pos hm' d)]
    calc |∑ k, ((m : ℝ) ^ 2 * Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)] -
          g (corner m k) / 12)|
        ≤ ∑ k, |(m : ℝ) ^ 2 * Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)] -
          g (corner m k) / 12| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d → Fin m, 2 * B * (η / (4 * (B + 1))) :=
          Finset.sum_le_sum fun k _ => cell_estimate hf hm0 k hB (hcell k)
      _ = 2 * B * (η / (4 * (B + 1))) * (m : ℝ) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hT : |(∑ k, g (corner m k) / 12) / (m : ℝ) ^ d - (∫ x in Icc 0 1, g x) / 12| ≤ η / 12 := by
    rw [show (∑ k, g (corner m k) / 12) / (m : ℝ) ^ d - (∫ x in Icc 0 1, g x) / 12 =
      ((∑ k, g (corner m k)) / (m : ℝ) ^ d - ∫ x in Icc 0 1, g x) / 12 by
        rw [← Finset.sum_div]; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    exact div_le_div_of_nonneg_right hR (by norm_num)
  have hBη : 2 * B * (η / (4 * (B + 1))) < η / 2 := by
    rw [show 2 * B * (η / (4 * (B + 1))) = η / 2 * (B / (B + 1)) by field_simp; ring]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  calc |(∑ k, (m : ℝ) ^ 2 * Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)]) /
        (m : ℝ) ^ d - (∫ x in Icc 0 1, g x) / 12|
      ≤ |(∑ k, (m : ℝ) ^ 2 * Var[f; Measure.pi fun i => unif (corner m k i) (1 / m)]) /
          (m : ℝ) ^ d - (∑ k, g (corner m k) / 12) / (m : ℝ) ^ d| +
        |(∑ k, g (corner m k) / 12) / (m : ℝ) ^ d - (∫ x in Icc 0 1, g x) / 12| :=
        abs_sub_le _ _ _
    _ < η := by linarith

end Limit

/-! ### The theorem -/

/-- **With independent uniform points, one in each of the $n = m^d$ cells of side $1/m$ of the unit
cube, the mean squared error of the estimate of the integral of a continuously differentiable
function with $|\partial_i f| \le G_i$ on the cube is at most $\sum_i G_i^2 / (12\, m^{d+2})$, of
order $n^{-1-2/d}$ for $d \ge 1$, and $m^{d+2}$ times it has an explicit limit.** Let $d \ge 0$, let
$f : \mathbb{R}^d \to \mathbb{R}$ be continuously differentiable, with partial derivatives
$\partial_i f$, and let $I = \int_{[0,1]^d} f$. For $m \ge 1$, the unit cube is divided into the
$n = m^d$ cells $c_k = \prod_{i=1}^{d} [k_i/m, (k_i + 1)/m)$, $k \in \{0, \dots, m - 1\}^d$. Let
$(U_{m,k})_k$ be independent random points, $U_{m,k}$ uniform on $c_k$, and let $$e_m =
E\Bigl[\Bigl(\frac{1}{n} \sum_k f(U_{m,k}) - I\Bigr)^2\Bigr]$$ be the mean squared error of the
estimate $\frac{1}{n} \sum_k f(U_{m,k})$ of $I$. Then:

1. if $|\partial_i f| \le G_i$ on $[0,1]^d$ for every $i$, then
   $e_m \le \sum_i G_i^2 / (12\, m^{d+2})$ for every $m \ge 1$, where $m^{d+2} = n^{1+2/d}$ when
   $d \ge 1$;
2. $m^{d+2} e_m \to \frac{1}{12} \int_{[0,1]^d} \sum_i (\partial_i f)^2$ as $m \to \infty$.

For a linear $f$ the bound of item 1 with $G_i = |\partial_i f|$ is the limit of item 2, so the
constant $1/12$ of item 1 cannot be improved.

Source: one uniform point in each cell of a regular grid, for a continuously differentiable
function, with a mean squared error of order $n^{-1-2/d}$, is from S. Haber, *A Modified Monte-Carlo
Quadrature*, Mathematics of Computation 20 (1966) (not read; unverified). Derived here, with their
proofs: the bound of item 1 with the constant $1/12$, and the limit of item 2. Adaptive stratified
sampling for differentiable functions is the subject of A. Carpentier and R. Munos, *Adaptive
Stratified Sampling for Monte-Carlo Integration of Differentiable Functions*, Advances in Neural
Information Processing Systems 25 (2012) (not read; unverified). -/
theorem stratified_cell_sampling {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : (m : ℕ) → (Fin d → Fin m) → Ω → Fin d → ℝ}
    (hindep : ∀ m, 0 < m → iIndepFun (U m) P)
    (hlaw : ∀ m, 0 < m → ∀ k, HasLaw (U m k) volume[|cell m k] P) :
    (∀ m, 0 < m → ∀ G : Fin d → ℝ,
      (∀ x ∈ Icc (0 : Fin d → ℝ) 1, ∀ i, |fderiv ℝ f x (Pi.single i 1)| ≤ G i) →
      ∫ ω, ((∑ k, f (U m k ω)) / (m : ℝ) ^ d - ∫ x in Icc 0 1, f x) ^ 2 ∂P ≤
        (∑ i, G i ^ 2) / (12 * (m : ℝ) ^ (d + 2))) ∧
    Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (d + 2) *
        ∫ ω, ((∑ k, f (U m k ω)) / (m : ℝ) ^ d - ∫ x in Icc 0 1, f x) ^ 2 ∂P) Filter.atTop
      (nhds ((∫ x in Icc 0 1, ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) / 12)) := by
  -- `P` is a probability measure, because the law of the point of the only cell for `m = 1` is one.
  have : IsProbabilityMeasure volume[|cell 1 (0 : Fin d → Fin 1)] :=
    cond_isProbabilityMeasure_of_finite (by rw [volume_cell]; simp) (by rw [volume_cell]; simp)
  have : IsProbabilityMeasure P := (hlaw 1 one_pos 0).isProbabilityMeasure
  exact ⟨fun m hm _ hG => error_le hf hm (hindep m hm) (hlaw m hm) hG,
    tendsto_error hf hindep hlaw⟩

end MathlibExt.Probability.StratifiedCellSampling

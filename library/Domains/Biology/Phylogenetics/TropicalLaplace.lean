/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Probability.Distributions.HomogeneousGamma
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tropical Laplace density and radial law

The projective torus with $e=n+1$ coordinates is represented by $n$ real coordinates:
subtract the first entry and omit it. Volume is product Lebesgue measure in the remaining
coordinates. For a tree with $m$ leaves, the $e=\binom m2$ entries are pairwise distances.
The ambient distribution does not restrict volume to trees.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Phylogenetics.TropicalLaplace

open MeasureTheory ProbabilityTheory Finset Real

variable {n : ℕ}

/-- Coordinates of the class of $v$ modulo addition of a constant to every entry.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus* (torus). -/
def project (v : Fin (n + 1) → ℝ) : Fin n → ℝ := fun j => v j.succ - v 0

/-- The tropical distance on the chart with first coordinate zero. Both extrema include
that zero coordinate, also when there are no free coordinates.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus* (metric). -/
def tropicalDist (x y : Fin n → ℝ) : ℝ :=
  let z : Fin (n + 1) → ℝ := Fin.cons 0 (x - y)
  univ.sup' univ_nonempty z - univ.inf' univ_nonempty z

private lemma spread_le_iff (z : Fin (n + 1) → ℝ) (r : ℝ) :
    univ.sup' univ_nonempty z - univ.inf' univ_nonempty z ≤ r ↔
      ∀ j k, z j - z k ≤ r := by
  rw [sub_le_iff_le_add, sup'_le_iff]
  simp only [mem_univ, forall_true_left, ← sub_le_iff_le_add', le_inf'_iff]
  exact forall_congr' fun j => forall_congr' fun k => by constructor <;> intro h <;> linarith

/-- For any two representatives the chart distance is the range of their differences.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus* (metric). -/
theorem tropicalDist_project (v w : Fin (n + 1) → ℝ) :
    tropicalDist (project v) (project w) =
      univ.sup' univ_nonempty (v - w) - univ.inf' univ_nonempty (v - w) := by
  have h (j : Fin (n + 1)) : (Fin.cons 0 (project v - project w) : Fin (n + 1) → ℝ) j =
      (v - w) j - (v - w) 0 := by
    cases j using Fin.cases <;> simp [project]
    ring
  apply eq_of_forall_ge_iff
  intro r
  simp only [tropicalDist, spread_le_iff, h, sub_sub_sub_cancel_right]

/-- The tropical distance is nonnegative, symmetric, separates points in the chart and
satisfies the triangle inequality.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus* (metric). -/
theorem tropicalDist_metric (x y z : Fin n → ℝ) :
    0 ≤ tropicalDist x y ∧ tropicalDist x y = tropicalDist y x ∧
      (tropicalDist x y = 0 ↔ x = y) ∧
      tropicalDist x z ≤ tropicalDist x y + tropicalDist y z := by
  let v (u : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons 0 u
  have h (a b : Fin n → ℝ) (r : ℝ) : tropicalDist a b ≤ r ↔
      ∀ j k, (v a j - v b j) - (v a k - v b k) ≤ r := by
    have hp (u : Fin n → ℝ) : project (v u) = u := by ext; simp [project, v]
    rw [← hp a, ← hp b, tropicalDist_project, spread_le_iff, hp, hp]
    rfl
  have bound (a b : Fin n → ℝ) := (h a b _).mp le_rfl
  refine ⟨by simpa using bound x y 0 0, ?_, ?_, ?_⟩
  · exact le_antisymm ((h x y _).mpr fun j k => by linarith [bound y x k j])
      ((h y x _).mpr fun j k => by linarith [bound x y k j])
  · constructor
    · intro he
      ext j
      have h₁ := bound x y j.succ 0
      have h₂ := bound x y 0 j.succ
      simp only [v, Fin.cons_zero, Fin.cons_succ, he] at h₁ h₂
      linarith
    · rintro rfl
      exact le_antisymm ((h x x _).mpr fun j k => by simp) (by simpa using bound x x 0 0)
  · exact (h x z _).mpr fun j k => by linarith [bound x y j k, bound y z j k]

private lemma continuous_tropicalDist (w : Fin n → ℝ) : Continuous (fun x => tropicalDist x w) := by
  let f (j : Fin (n + 1)) (x : Fin n → ℝ) := (Fin.cons 0 (x - w) : Fin (n + 1) → ℝ) j
  have hf (j) (_ : j ∈ univ) : Continuous (f j) := by
    cases j using Fin.cases <;> simp only [f, Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  exact (Continuous.finset_sup'_apply univ_nonempty hf).sub
    (Continuous.finset_inf'_apply univ_nonempty hf)

private lemma tropicalDist_smul_zero (a : ℝ) (ha : 0 ≤ a) (x : Fin n → ℝ) :
    tropicalDist (a • x) 0 = a * tropicalDist x 0 := by
  have h : (Fin.cons 0 (a • x) : Fin (n + 1) → ℝ) =
      fun j => a * (Fin.cons 0 x : Fin (n + 1) → ℝ) j := by
    ext j
    cases j using Fin.cases <;> simp
  simp only [tropicalDist, sub_zero, h, mul_sub, mul₀_sup' ha]
  congr 1
  let z : Fin (n + 1) → ℝ := Fin.cons 0 x
  obtain ⟨j, hj, he⟩ := exists_mem_eq_inf' univ_nonempty z
  refine le_antisymm ?_ (le_inf' _ _ fun k hk => mul_le_mul_of_nonneg_left (inf'_le z hk) ha)
  rw [he]
  exact inf'_le _ hj

/-- The ambient tropical Laplace density at $x$ with centre $w$ and scale $σ>0$, relative
 to Lebesgue measure in the $n$ free coordinates, with denominator $(n+1)!σ^n$.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(normalising constant). -/
def laplaceDensity (w : Fin n → ℝ) (σ : ℝ) (x : Fin n → ℝ) : ℝ :=
  exp (-tropicalDist x w / σ) / ((n + 1).factorial * σ ^ n)

/-- With $n>0$ free coordinates, $i>0$ integral and $σ,c>0$, the ambient probability density
$c\exp(-d_{\rm tr}(x,w)^i/(iσ^i))$ gives the $i$th power of tropical distance to the centre
gamma shape $n/i$ and rate $1/(iσ^i)$. The Laplace and normal cases use $i=1,2$ respectively.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(distance law). The extension to all positive integer powers is derived here. -/
theorem hasLaw_tropicalDist_pow (hn : 0 < n) {i : ℕ} (hi : 0 < i)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) (w : Fin n → ℝ)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity fun x => ENNReal.ofReal
      (c * exp (-(tropicalDist x w ^ i) / (i * σ ^ i)))) :
    HasLaw (fun x => tropicalDist x w ^ i)
      (gammaMeasure (n / (i : ℝ)) ((i : ℝ) * σ ^ i)⁻¹) μ := by
  have h (x : Fin n → ℝ) : tropicalDist (x - w) 0 = tropicalDist x w := by
    simp only [tropicalDist, sub_zero]
  have hr : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  simpa only [hr, h] using hasLaw_pow_of_homogeneous_exp_density (ν := volume) (μ := μ)
    (hr.symm ▸ hn) hi hσ hc (fun x => tropicalDist x 0) w
    ((continuous_tropicalDist 0).pow i).measurable tropicalDist_smul_zero (by simpa only [h])

open scoped ENNReal

-- For fixed x, slide an interval of length t over all n+1 entries, including 0.
-- The length of the set of admissible shifts is the positive part of t minus the spread.
private lemma lintegral_sliding_box (n : ℕ) (t : ℝ) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (t - tropicalDist x 0)) = ENNReal.ofReal t ^ (n + 1) := by
  let box (u : ℝ) := Set.Icc (fun _ : Fin n => -u) (fun _ => t - u)
  let f (x : Fin n → ℝ) (u : ℝ) := (box u).indicator (fun _ => (1 : ℝ≥0∞)) x
  have slice (x : Fin n → ℝ) : ENNReal.ofReal (t - tropicalDist x 0) =
      ∫⁻ u in Set.Icc 0 t, f x u := by
    let z : Fin (n + 1) → ℝ := Fin.cons 0 x
    let lo := univ.inf' univ_nonempty z
    let hi := univ.sup' univ_nonempty z
    have h (u : ℝ) : u ∈ Set.Icc 0 t ∧ x ∈ box u ↔ u ∈ Set.Icc (-lo) (t - hi) := by
      change (0 ≤ u ∧ u ≤ t) ∧ ((∀ j, -u ≤ x j) ∧ ∀ j, x j ≤ t - u) ↔
        -lo ≤ u ∧ u ≤ t - hi
      rw [neg_le, le_sub_comm]
      simp only [lo, hi, le_inf'_iff, sup'_le_iff, mem_univ, forall_true_left,
        Fin.forall_fin_succ, z, Fin.cons_zero, Fin.cons_succ, neg_nonpos, sub_nonneg]
      tauto
    rw [← lintegral_indicator measurableSet_Icc]
    have he : (Set.Icc 0 t).indicator (f x) =
        (Set.Icc (-lo) (t - hi)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext u
      simp only [f, Set.indicator, ← ite_and, h]
    rw [he, lintegral_indicator_const measurableSet_Icc, one_mul, Real.volume_Icc]
    simp only [tropicalDist, sub_zero, lo, hi, z, sub_sub_eq_add_sub, sub_neg_eq_add]
    congr 1
    ring
  simp_rw [slice]
  have hm : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.1 ∈ box p.2} := by
    exact (measurableSet_le (by fun_prop : Measurable fun p : (Fin n → ℝ) × ℝ =>
      fun _ : Fin n => -p.2) measurable_fst).inter
      (measurableSet_le measurable_fst (by fun_prop : Measurable fun p : (Fin n → ℝ) × ℝ =>
        fun _ : Fin n => t - p.2))
  rw [lintegral_lintegral_swap (f := f) (measurable_const.indicator hm).aemeasurable]
  have vol (u : ℝ) : (∫⁻ x, f x u) = ENNReal.ofReal t ^ n := by
    change (∫⁻ x, (box u).indicator (fun _ => (1 : ℝ≥0∞)) x) = _
    rw [lintegral_indicator_const measurableSet_Icc, one_mul, Real.volume_Icc_pi]
    simp
  simp_rw [vol]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, pow_succ]

private lemma exp_moment (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ t : ℝ, ENNReal.ofReal t ^ (n + 1) * ENNReal.ofReal (exp (-t / σ))).toReal =
      σ ^ (n + 2) * (n + 1).factorial := by
  let f (t : ℝ) := t ^ (n + 1) * exp (-(σ⁻¹ * t))
  have h (t : ℝ) : ENNReal.ofReal t ^ (n + 1) * ENNReal.ofReal (exp (-t / σ)) =
      (Set.Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (f u)) t := by
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht, show -t / σ = -(σ⁻¹ * t) by ring]
      unfold f
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ht.le]
    · rw [Set.indicator_of_notMem ht, ENNReal.ofReal_of_nonpos (le_of_not_gt ht),
        zero_pow (Nat.succ_ne_zero _), zero_mul]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ioi, ← integral_eq_lintegral_of_nonneg_ae]
  · have he := integral_rpow_mul_exp_neg_mul_Ioi (a := ((n + 1 : ℕ) : ℝ) + 1)
      (by positivity) (inv_pos.mpr hσ)
    rw [one_div, inv_inv, Gamma_nat_eq_factorial, add_sub_cancel_right,
      ← Nat.cast_add_one, rpow_natCast] at he
    simpa only [rpow_natCast] using he
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := ht
    change 0 ≤ f t
    unfold f
    positivity
  · unfold f; fun_prop

/-- Over the whole torus with $n$ free coordinates and product Lebesgue volume, the integral
of the Laplace kernel about any centre at scale $σ>0$ is $(n+1)!σ^n$.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(normalising constant). -/
theorem integral_tropicalLaplace (w : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, exp (-tropicalDist x w / σ)) = (n + 1).factorial * σ ^ n := by
  have shift (x : Fin n → ℝ) : tropicalDist x w = tropicalDist (x - w) 0 := by
    simp only [tropicalDist, sub_zero]
  simp_rw [shift]
  rw [integral_sub_right_eq_self (fun x => exp (-tropicalDist x 0 / σ)) w]
  let g (t : ℝ) := ENNReal.ofReal (exp (-t / σ))
  let K := ∫⁻ t : ℝ, ENNReal.ofReal t * g t
  have hK : K.toReal = σ ^ 2 := by simpa [K, g] using exp_moment 0 hσ
  -- Integrating the sliding length against the exponential gives K times the kernel.
  have inner (d : ℝ) : (∫⁻ t : ℝ, ENNReal.ofReal (t - d) * g t) = g d * K := by
    rw [← lintegral_add_right_eq_self (fun t => ENNReal.ofReal (t - d) * g t) d,
      ← lintegral_const_mul' _ _ (show g d ≠ ⊤ from ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun t => ?_
    rw [add_sub_cancel_right, show g (t + d) = g d * g t by
      unfold g
      rw [show -(t + d) / σ = -d / σ + -t / σ by ring, exp_add,
        ENNReal.ofReal_mul (exp_pos _).le], mul_left_comm]
  have hc := continuous_tropicalDist (0 : Fin n → ℝ)
  have swap := lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun (x : Fin n → ℝ) (t : ℝ) => ENNReal.ofReal (t - tropicalDist x 0) * g t)
    (by unfold Function.uncurry g; fun_prop)
  simp_rw [inner, lintegral_mul_const' (g _) _ ENNReal.ofReal_ne_top,
    lintegral_sliding_box] at swap
  rw [lintegral_mul_const K (by unfold g; fun_prop)] at swap
  have he := congrArg ENNReal.toReal swap
  rw [ENNReal.toReal_mul, hK, exp_moment n hσ] at he
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le) (by fun_prop)]
  apply mul_right_cancel₀ (pow_ne_zero 2 hσ.ne')
  exact he.trans (by ring)

/-- At positive scale and any centre, the ambient tropical Laplace density defines a
probability measure in the $n$ free coordinates. -/
theorem isProbabilityMeasure_laplaceDensity (w : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (laplaceDensity w σ x)) := by
  constructor
  have hc := continuous_tropicalDist w
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ENNReal.toReal_eq_one_iff,
    ← integral_eq_lintegral_of_nonneg_ae]
  · unfold laplaceDensity
    rw [integral_div, integral_tropicalLaplace w hσ, div_self (by positivity)]
  · exact ae_of_all _ fun x => by change 0 ≤ laplaceDensity w σ x; unfold laplaceDensity; positivity
  · unfold laplaceDensity; fun_prop

/-- At positive scale on the torus with $n>0$ free coordinates, the tropical distance to the
Laplace centre has gamma shape $n$ and rate $1/σ$.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(distance law, Laplace case). -/
theorem hasLaw_tropicalDist_laplace (hn : 0 < n) (w : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun x => tropicalDist x w) (gammaMeasure n σ⁻¹)
      (volume.withDensity fun x => ENNReal.ofReal (laplaceDensity w σ x)) := by
  have := isProbabilityMeasure_laplaceDensity w hσ
  simpa only [pow_one, Nat.cast_one, one_mul, div_one] using hasLaw_tropicalDist_pow hn
    (i := 1) one_pos hσ (c := ((n + 1).factorial * σ ^ n)⁻¹) (by positivity) w
    (μ := volume.withDensity fun x => ENNReal.ofReal (laplaceDensity w σ x))
    (by simp only [laplaceDensity, pow_one, Nat.cast_one, one_mul, div_eq_inv_mul])

open Cslib.Bioinformatics.Phylogenetics.Splits

/-- In coordinates $x=b-a$, $y=c-a$ for a triple of pairwise distances, the three
ultrametric inequalities describe the rays $(-s,0),(0,-s),(s,s)$ for $s≥0$.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(three-leaf example). -/
theorem three_point_iff_rays (a b c : ℝ) :
    (a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b) ↔
      ∃ s : ℝ, 0 ≤ s ∧ ((b - a = -s ∧ c - a = 0) ∨ (b - a = 0 ∧ c - a = -s) ∨
        (b - a = s ∧ c - a = s)) := by
  constructor
  · simp only [le_max_iff]
    rintro ⟨h₁, h₂, h₃⟩
    by_cases h : a < b
    · exact ⟨b - a, by linarith, Or.inr (Or.inr ⟨rfl, by grind⟩)⟩
    by_cases h' : a = b
    · exact ⟨a - c, by grind, Or.inr (Or.inl ⟨by grind, by ring⟩)⟩
    · exact ⟨a - b, by linarith, Or.inl ⟨by ring, by grind⟩⟩
  · simp only [le_max_iff]
    grind

/-- For any pair ordering beginning with $(a,b)$ and containing $(a,c),(b,c)$ at distinct
free positions $j,k$, projected distances of dated trees on a nonempty finite taxon set have
ambient Lebesgue measure zero. This includes the vector of all pairs on at least three leaves.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(ambient measure). -/
theorem volume_project_datedTree_eq_zero {X : Type} [Fintype X] [Nonempty X]
    (pairs : Fin (n + 1) → X × X) {j k : Fin n} (hjk : j ≠ k) (a b c : X)
    (h₀ : pairs 0 = (a, b)) (hj : pairs j.succ = (a, c)) (hk : pairs k.succ = (b, c)) :
    volume {x : Fin n → ℝ | ∃ d : X → X → ℝ, IsDatedTreeMetric d ∧
      x = project (fun l => d (pairs l).1 (pairs l).2)} = 0 := by
  let e (l : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj l
  have hnull (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (v : Fin n → ℝ) (hv : f v ≠ 0) :
      volume {x | f x = 0} = 0 := by
    refine Measure.addHaar_submodule volume f.ker fun h => hv ?_
    exact LinearMap.mem_ker.mp (show v ∈ f.ker by rw [h]; trivial)
  have h₁ := hnull (e j) 1 (by simp [e])
  have h₂ := hnull (e k) 1 (by simp [e])
  have h₃ := hnull (e j - e k) (Pi.single j 1) (by simp [e, hjk.symm])
  refine measure_mono_null ?_ (measure_union_null h₁ (measure_union_null h₂ h₃))
  rintro x ⟨d, hd, rfl⟩
  have hu := (isUltrametric_iff_isDatedTreeMetric d).mpr hd
  have ht := hu.three_point a c b
  have hs := hu.three_point b a c
  rw [hu.symm c b] at ht
  rw [hu.symm b a] at hs
  obtain ⟨s, _, hr⟩ := (three_point_iff_rays _ _ _).mp ⟨ht, hu.three_point a b c, hs⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, LinearMap.sub_apply, e, LinearMap.proj_apply,
    project, h₀, hj, hk]
  grind

/-- Along each ray of tropical unit speed from the origin the Laplace kernel at scale $σ>0$
has integral $σ$ in the ray parameter, in contrast to the two-dimensional ambient integral.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(three-leaf example). The arbitrary-dimensional ray formula is derived here. -/
theorem integral_tropicalLaplace_ray (v : Fin n → ℝ) (hv : tropicalDist v 0 = 1)
    {σ : ℝ} (hσ : 0 < σ) :
    (∫ s : ℝ in Set.Ioi 0, exp (-tropicalDist (s • v) 0 / σ)) = σ := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi one_pos (inv_pos.mpr hσ)
  simp only [sub_self, rpow_zero, one_mul, one_div, inv_inv, rpow_one, Gamma_one, mul_one] at he
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_) he
  rw [tropicalDist_smul_zero _ (le_of_lt hs), hv, mul_one, show -s / σ = -(σ⁻¹ * s) by ring]

end Domains.Biology.Phylogenetics.TropicalLaplace

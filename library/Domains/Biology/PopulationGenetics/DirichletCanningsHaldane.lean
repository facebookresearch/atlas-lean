/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Fixation in Dirichlet-type Cannings models

For positive parental weights with a finite exponential moment, the fixation probability of
one mutant is asymptotic to twice the selection coefficient divided by the normalized second
moment under moderately strong selection.

We compare the binomial generating function with powers of the Laplace transform of one
weight. A quadratic correction absorbs the error from atypical total weights. The second-order
Taylor expansion of the transform determines where the comparison changes direction, giving
matching bounds on the limiting ratio of fixation probability to selection strength.
-/

@[expose] public section

namespace WantedExt.Biology.DirichletCanningsHaldaneWanted

open MeasureTheory Filter Asymptotics

/-- The **Dirichlet-type paintbox** `W_i = y_i / ∑_ℓ y_ℓ` built from positive values
`y_1, …, y_N`. Real division returns `0` when the denominator is `0`, which happens only on a
null set when the `y_ℓ` are almost surely positive. -/
noncomputable def paintboxWeight {N : ℕ} (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  y i / ∑ ℓ, y ℓ

/-- The probability that a child picks a beneficial parent when the individuals `i < k` are
beneficial, the others are wildtype, and parent `i` is chosen with probability proportional to
`W i` if beneficial and to `(1 - s) W i` if wildtype:
`(∑_{i < k} W_i) / (∑_{i < k} W_i + (1 - s) ∑_{i ≥ k} W_i)`. The probability reading needs
`W_i ≥ 0` and `0 ≤ s ≤ 1`. Real division returns `0` at a zero denominator. -/
noncomputable def beneficialParentProb {N : ℕ} (s : ℝ) (k : ℕ) (W : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N with i.val < k, W i) /
    ((∑ i : Fin N with i.val < k, W i) + (1 - s) * ∑ i : Fin N with k ≤ i.val, W i)

/-- The one-generation transition matrix of the number of beneficial individuals in the
Dirichlet-type Cannings model with population size `N` and selection coefficient `s`, on the
states `0, …, N`. Its entry `(k, j)` is
`E[C(N, j) p_k(W)^j (1 - p_k(W))^(N - j)]`, the probability that a binomial
`Bin(N, p_k(W))` count equals `j`, averaged over the paintbox `W_i = Y_i / ∑ Y_ℓ` built from
independent `Y_1, …, Y_N` with common law `μ`, and `p_k(W)` is the probability of picking a
beneficial parent (`beneficialParentProb`). The binomial and probability readings need `μ` to
be a probability law of a positive variable and `0 ≤ s ≤ 1`, the model's setting; the definition
assumes neither. A nonintegrable integrand gives the junk value `0`. -/
noncomputable def transitionMatrix (μ : Measure ℝ) [SigmaFinite μ] (N : ℕ) (s : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k j => ∫ y, ((N.choose j : ℕ) : ℝ) *
      beneficialParentProb s k (paintboxWeight y) ^ (j : ℕ) *
      (1 - beneficialParentProb s k (paintboxWeight y)) ^ (N - j)
    ∂(Measure.pi fun _ : Fin N => μ)

/-- The **fixation probability** `P(X_τ = N)` of a single beneficial mutant (`X_0 = 1`) in the
Dirichlet-type Cannings model with population size `N` and selection coefficient `s`:
`sup_g P(X_g = N) = sup_g (K^g)_{1, N}` for the transition matrix `K = transitionMatrix μ N s`
of the number of beneficial individuals, the paintboxes of distinct generations being
independent. In the model's setting (`μ` a probability law of a positive variable and
`0 ≤ s < 1`), this supremum equals `P(X_τ = N)` because `N` is absorbing, so the events
`{X_g = N}` increase to `{τ < ∞, X_τ = N}`. Outside that setting the real supremum of an
unbounded family is `0`. -/
noncomputable def fixationProb (μ : Measure ℝ) [SigmaFinite μ] (N : ℕ) (s : ℝ) : ℝ :=
  ⨆ g : ℕ, (transitionMatrix μ N s ^ g) 1 (Fin.last N)

/-- The ratio `E[Y²] / E[Y]²` for a random variable `Y` with law `μ`, that is,
`(∫ y² dμ) / (∫ y dμ)²`. When `E[Y²] < ∞`, this ratio is the source's `ρ²`, which it defines as
the large-`N` limit of the neutral offspring variance of the Dirichlet-type Cannings model
(Remark 1(c), Eq. (10)); that limit is not proved here. Nonintegrable integrals and division by
zero are totalized to `0`. -/
noncomputable def rhoSq (μ : Measure ℝ) : ℝ :=
  (∫ y, y ^ 2 ∂μ) / (∫ y, y ∂μ) ^ 2

open ProbabilityTheory Real
open scoped Topology

private noncomputable def mass (n : ℕ) (p : ℝ) (j : ℕ) :=
  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

private lemma generating (n : ℕ) (p q : ℝ) :
    ∑ j ∈ Finset.range (n + 1), mass n p j * q ^ j = (1 - (1 - q) * p) ^ n := by
  rw [show 1 - (1 - q) * p = p * q + (1 - p) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  unfold mass
  ring

private lemma totalMass (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), mass n p j = 1 := by
  simpa using generating n p 1

private lemma shift (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 2), mass (n + 1) p j * (j : ℝ) * f j =
      (n + 1 : ℝ) * p * ∑ j ∈ Finset.range (n + 1), mass n p j * f (j + 1) := by
  rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : ((n + 1).choose (j + 1) : ℝ) * (j + 1 : ℝ) =
      (n + 1 : ℝ) * n.choose j := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
  simp only [mass, Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right, pow_succ]
  linear_combination p ^ j * p * (1 - p) ^ (n - j) * f (j + 1) * h

private lemma firstMoment (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), mass n p j * (j : ℝ) = n * p := by
  cases n with
  | zero => simp
  | succ n => simpa [totalMass] using shift n p (fun _ => 1)

private lemma secondMoment (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), mass n p j * (j : ℝ) ^ 2 =
      (n : ℝ) * p * (((n : ℝ) - 1) * p + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    simp_rw [sq, ← mul_assoc, shift n p (fun j => (j : ℝ))]
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Finset.sum_add_distrib,
      firstMoment, totalMass, add_sub_cancel_right]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {N : ℕ}

private noncomputable abbrev law (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :=
  Measure.pi fun _ : Fin N => μ

private noncomputable abbrev part (k : ℕ) (y : Fin N → ℝ) :=
  ∑ i : Fin N with i.val < k, y i

private noncomputable abbrev prob (s : ℝ) (k : ℕ) (y : Fin N → ℝ) :=
  beneficialParentProb s k (paintboxWeight y)

private lemma good (h : ∀ᵐ y ∂μ, 0 < y) :
    ∀ᵐ y ∂law μ N, ∀ i, 0 < y i :=
  ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae h

private lemma sums {y : Fin N → ℝ} (hy : ∀ i, 0 < y i) (hN : 0 < N) (k : ℕ) :
    0 < ∑ i, y i ∧ 0 ≤ part k y ∧ part k y ≤ ∑ i, y i := by
  have instLocalAuto1 : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact ⟨Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty,
    Finset.sum_nonneg (fun i _ => (hy i).le),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => (hy i).le)⟩

private lemma prob_eq {y : Fin N → ℝ} (hy : ∀ i, 0 < y i) (hN : 0 < N)
    (s : ℝ) (k : ℕ) :
    prob s k y = part k y / ((1 - s) * (∑ i, y i) + s * part k y) := by
  have ht := (sums hy hN k).1
  have he : (∑ i : Fin N with k ≤ i.val, y i) = (∑ i, y i) - part k y := by
    have e := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < k) y
    simp only [not_lt] at e
    unfold part
    exact eq_sub_of_add_eq' e
  unfold prob beneficialParentProb paintboxWeight
  rw [← Finset.sum_div, ← Finset.sum_div, he, ← mul_div_assoc, ← add_div,
    div_div_div_cancel_right₀ ht.ne']
  unfold part
  congr 1
  ring

private lemma bounds {y : Fin N → ℝ} (hy : ∀ i, 0 < y i) (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (k : ℕ) :
    part k y / (∑ i, y i) ≤ prob s k y ∧ prob s k y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ht, ha, hle⟩ := sums hy hN k
  rw [prob_eq hy hN]
  have hd := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs') ht) (mul_nonneg hs ha)
  refine ⟨div_le_div_of_nonneg_left ha hd ?_, div_nonneg ha hd.le, (div_le_one hd).2 ?_⟩
  · nlinarith
  · nlinarith

private lemma neutral (h : ∀ᵐ y ∂μ, 0 < y) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    Integrable (fun y => part k y / ∑ i, y i) (law μ N) ∧
    (N : ℝ) * (∫ y, part k y / (∑ i, y i) ∂law μ N) = k := by
  let w (i : Fin N) (y : Fin N → ℝ) := y i / ∑ l, y l
  have wi (i) : Integrable (w i) (law μ N) := by
    refine (integrable_const (1 : ℝ)).mono' (by
      unfold w
      apply Measurable.aestronglyMeasurable
      fun_prop) ?_
    filter_upwards [good h] with y hy
    have ht := (sums hy hN k).1
    unfold w
    rw [Real.norm_of_nonneg (div_nonneg (hy i).le ht.le), div_le_one ht]
    exact Finset.single_le_sum (f := y) (fun l _ => (hy l).le) (Finset.mem_univ i)
  let a : Fin N := ⟨0, hN⟩
  let m := ∫ y, w a y ∂law μ N
  have same (i : Fin N) : (∫ y, w i y ∂law μ N) = m := by
    let e := Equiv.swap a i
    rw [← (measurePreserving_piCongrLeft (fun _ : Fin N => μ) e).integral_comp' (w i)]
    apply integral_congr_ae
    filter_upwards with y
    have hi : i = e a := by simp [e]
    unfold w
    rw [hi, MeasurableEquiv.piCongrLeft_apply_apply,
      ← Equiv.sum_comp e (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e y)]
    simp only [MeasurableEquiv.piCongrLeft_apply_apply]
  have aux (S : Finset (Fin N)) :
      Integrable (fun y => (∑ i ∈ S, y i) / ∑ i, y i) (law μ N) ∧
      (∫ y, (∑ i ∈ S, y i) / (∑ i, y i) ∂law μ N) = S.card * m := by
    simp_rw [Finset.sum_div]
    refine ⟨integrable_finsetSum _ (fun i _ => wi i), ?_⟩
    rw [integral_finsetSum S (fun i _ => wi i)]
    simp [same]
  have hm : (N : ℝ) * m = 1 := by
    have hh := (aux Finset.univ).2.symm
    rw [Finset.card_univ, Fintype.card_fin] at hh
    rw [hh]
    refine (integral_congr_ae (g := fun _ => (1 : ℝ)) ?_).trans (by simp)
    filter_upwards [good h] with y hy
    exact div_self (sums hy hN k).1.ne'
  obtain ⟨hi, he⟩ := aux (Finset.univ.filter fun i : Fin N => i.val < k)
  refine ⟨hi, ?_⟩
  unfold part
  rw [he, Fin.card_filter_val_lt, min_eq_right hk, mul_left_comm, hm, mul_one]

private lemma row (h : ∀ᵐ y ∂μ, 0 < y) (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (k : Fin (N + 1)) (f : ℕ → ℝ) :
    Integrable (fun y => ∑ j ∈ Finset.range (N + 1), mass N (prob s k y) j * f j)
      (law μ N) ∧
    ∑ j, transitionMatrix μ N s k j * f j.val =
      ∫ y, ∑ j ∈ Finset.range (N + 1), mass N (prob s k y) j * f j ∂law μ N := by
  have hi (j : ℕ) : Integrable (fun y => mass N (prob s k y) j * f j) (law μ N) := by
    apply Integrable.mul_const
    refine (integrable_const (N.choose j : ℝ)).mono' ?_ ?_
    · unfold mass prob beneficialParentProb paintboxWeight
      fun_prop
    filter_upwards [good h] with y hy
    obtain ⟨hp, hp'⟩ := (bounds hy hN hs hs' k).2
    have hn := sub_nonneg.mpr hp'
    unfold mass
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hn (by linarith))).trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hp hp'))
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j),
    ← Fin.sum_univ_eq_sum_range (fun j => ∫ y, mass N (prob s k y) j * f j ∂law μ N)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const]
  rfl

private noncomputable abbrev meanY (μ : Measure ℝ) := ∫ y, y ∂μ
private noncomputable abbrev moment (μ : Measure ℝ) := ∫ y, y ^ 2 ∂μ
private noncomputable abbrev M (μ : Measure ℝ) := mgf (fun x : ℝ => x) μ
private abbrev domain (μ : Measure ℝ) := interior (integrableExpSet (fun x : ℝ => x) μ)

private lemma expansion (h : 0 ∈ domain μ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      |M μ x - (1 + meanY μ * x + moment μ / 2 * x ^ 2)| ≤ ε * x ^ 2 := by
  obtain ⟨a, b, ⟨ha, hb⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds h)
  have hz : (0 : ℝ) ∈ Set.Ioo a b := ⟨ha, hb⟩
  have hc : ContDiffOn ℝ (↑(2 : ℕ)) (M μ) (Set.Ioo a b) :=
    fun x hx => (analyticAt_mgf (sub hx)).contDiffAt.contDiffWithinAt
  have ht := (taylor_isLittleO (convex_Ioo a b) hz hc).bound he
  rw [isOpen_Ioo.nhdsWithin_eq hz] at ht
  filter_upwards [ht] with x hx
  have h₁ : iteratedDeriv 1 (M μ) 0 = meanY μ := by
    simpa [meanY, M] using iteratedDeriv_mgf_zero h 1
  have h₂ : iteratedDeriv 2 (M μ) 0 = moment μ := iteratedDeriv_mgf_zero h 2
  have h₀ : M μ 0 = 1 := by simp [M]
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_of_isOpen isOpen_Ioo hz, iteratedDerivWithin_of_isOpen isOpen_Ioo hz,
    h₁, h₂, h₀] at hx
  norm_num [smul_eq_mul, Nat.factorial, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)] at hx
  convert hx using 2; ring_nf

private lemma mgf_product (k : ℕ) (hk : k ≤ N) (x : ℝ)
    (hx : x ∈ domain μ) :
    Integrable (fun y => exp (x * part k y)) (law μ N) ∧
    (∫ y, exp (x * part k y) ∂law μ N) = M μ x ^ k := by
  let g (i : Fin N) (t : ℝ) := if i.val < k then exp (x * t) else 1
  have hg (i : Fin N) : Integrable (g i) μ := by
    by_cases hij : i.val < k
    · have hi : Integrable (fun t => exp (x * t)) μ := interior_subset hx
      simpa only [g, ite_eq_left hij] using hi
    · simp [g, hij]
  have he : (fun y : Fin N → ℝ => exp (x * part k y)) =
      fun y => ∏ i, g i (y i) := by
    ext y
    simp [part, Finset.mul_sum, Real.exp_sum, g, Finset.prod_filter]
  rw [he]
  refine ⟨Integrable.fintype_prod hg, ?_⟩
  rw [integral_fintype_prod_eq_prod g]
  have hi (i : Fin N) : (∫ t, g i t ∂μ) = if i.val < k then M μ x else 1 := by
    by_cases h' : i.val < k <;> simp [g, h', M, mgf]
  simp_rw [hi]
  rw [← Finset.prod_filter, Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hk]

private lemma kernel (h : ∀ᵐ y ∂μ, 0 < y) (hN : 0 < N) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) :
    (∀ i j, 0 ≤ transitionMatrix μ N s i j) ∧
    (∀ i, ∑ j, transitionMatrix μ N s i j = 1) ∧
    transitionMatrix μ N s (Fin.last N) (Fin.last N) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold transitionMatrix
    rw [Matrix.of_apply]
    apply integral_nonneg_of_ae
    filter_upwards [good h] with y hy
    obtain ⟨ha, hb⟩ := (bounds hy hN hs hs' i).2
    change 0 ≤ mass N (prob s i y) j
    have := sub_nonneg.mpr hb
    unfold mass
    positivity
  · intro i
    simpa [totalMass] using (row h hN hs hs' i (fun _ => 1)).2
  · unfold transitionMatrix
    rw [Matrix.of_apply]
    refine (integral_congr_ae (g := fun _ => (1 : ℝ)) ?_).trans (by simp)
    filter_upwards [good h] with y hy
    have he : prob s N y = 1 := by
      rw [prob_eq hy hN, show part N y = ∑ i, y i by simp [part]]
      rw [show (1 - s) * (∑ i, y i) + s * ∑ i, y i = ∑ i, y i by ring]
      exact div_self (sums hy hN N).1.ne'
    change mass N (prob s N y) N = 1
    simp [mass, he]

private lemma harmonic (K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hn : ∀ i j, 0 ≤ K i j) (ht : ∀ i, ∑ j, K i j = 1)
    (ha : K (Fin.last N) (Fin.last N) = 1) :
    ∃ F : Fin (N + 1) → ℝ, (∀ i, F i = ⨆ g : ℕ, (K ^ g) i (Fin.last N)) ∧
      (∀ i, F i ∈ Set.Icc (0 : ℝ) 1) ∧ F (Fin.last N) = 1 ∧
      ∀ i, ∑ j, K i j * F j = F i := by
  let u (n : ℕ) (i : Fin (N + 1)) := (K ^ n) i (Fin.last N)
  have step (n i) : u (n + 1) i = ∑ j, K i j * u n j := by
    unfold u
    rw [pow_succ', Matrix.mul_apply]
  have bound (n i) : u n i ∈ Set.Icc (0 : ℝ) 1 := by
    induction n generalizing i with
    | zero => simp [u, Matrix.one_apply]; split <;> simp
    | succ n ih =>
      rw [step]
      exact ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hn i j) (ih j).1,
        (Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hn i j) (ih j).2).trans_eq (ht i)⟩
  have mono (i) : Monotone (fun n => u n i) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing i with
    | zero =>
      change u 0 i ≤ u 1 i
      simp only [u, pow_zero, pow_one, Matrix.one_apply]
      split
      · subst i; exact ha.ge
      · exact hn _ _
    | succ n ih =>
      rw [step (n + 1), step n]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hn i j)
  have bd (i) : BddAbove (Set.range fun n => u n i) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (bound n i).2⟩
  let F (i) := ⨆ n, u n i
  have lim (i) : Tendsto (fun n => u n i) atTop (𝓝 (F i)) :=
    tendsto_atTop_ciSup (mono i) (bd i)
  have fb (i) : F i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(bound 0 i).1.trans (le_ciSup (bd i) 0), ciSup_le fun n => (bound n i).2⟩
  refine ⟨F, fun _ => rfl, fb, le_antisymm (fb _).2 ?_, ?_⟩
  · simpa [u] using le_ciSup (bd (Fin.last N)) 0
  intro i
  have lh := tendsto_finsetSum Finset.univ (fun j _ => (lim j).const_mul (K i j))
  simp_rw [← step] at lh
  exact tendsto_nhds_unique lh ((lim i).comp (tendsto_add_atTop_nat 1))

private lemma comparison {K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hn : ∀ i j, 0 ≤ K i j) (ht : ∀ i, ∑ j, K i j = 1)
    (f g : Fin (N + 1) → ℝ)
    (h₀ : f 0 ≤ g 0) (h₁ : f (Fin.last N) ≤ g (Fin.last N))
    (hd : ∀ i, 0 < i.val → i.val < N →
      f i - g i < ∑ j, K i j * (f j - g j)) (i) : f i ≤ g i := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun j => f j - g j)
    Finset.univ_nonempty
  apply sub_nonpos.mp
  refine (ha i (Finset.mem_univ _)).trans ?_
  by_cases h : a.val = 0
  · rw [show a = 0 from Fin.ext h]
    exact sub_nonpos.mpr h₀
  by_cases h' : a.val = N
  · rw [show a = Fin.last N from Fin.ext h']
    exact sub_nonpos.mpr h₁
  have he := hd a (by omega) (by omega)
  have hb := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ha j hj) (hn a j)
  rw [← Finset.sum_mul, ht, one_mul] at hb
  exact (he.not_ge hb).elim

private lemma drift (h : ∀ᵐ y ∂μ, 0 < y) (hN : 0 < N) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) (k : Fin (N + 1)) (ha : 0 < k.val) (hb : k.val < N) :
    (k.val : ℝ) ^ 2 + 1 / 2 ≤ ∑ j, transitionMatrix μ N s k j * (j.val : ℝ) ^ 2 := by
  obtain ⟨hi, he⟩ := row h hN hs hs' k (fun j => (j : ℝ) ^ 2)
  simp_rw [secondMoment] at hi he
  rw [he]
  obtain ⟨hw, hm⟩ := neutral h hN k hb.le
  let b := ((N : ℝ) - 1) * (k.val : ℝ) / N
  let w (y : Fin N → ℝ) := part k y / ∑ i, y i
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by positivity
  have hk : (1 : ℝ) ≤ k.val := by exact_mod_cast ha
  have hk' : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast hb
  have hc : 0 ≤ 1 + 2 * b := by
    unfold b
    have := sub_nonneg.mpr hn
    positivity
  calc
    _ ≤ (1 + 2 * b) * (k.val : ℝ) - b * k.val := by
      unfold b
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
    _ = ∫ y, ((1 + 2 * b) * ((N : ℝ) * w y) - b * k.val) ∂law μ N := by
      rw [integral_sub ((hw.const_mul _).const_mul _) (integrable_const _),
        integral_const_mul, integral_const_mul, integral_const]
      rw [hm]
      simp
    _ ≤ _ := by
      apply integral_mono_ae (((hw.const_mul _).const_mul _).sub (integrable_const _)) hi
      filter_upwards [good h] with y hy
      let p := prob s k y
      have hw' : w y ≤ p := (bounds hy hN hs hs' k).1
      refine (sub_le_sub (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw' hn'.le) hc) (le_refl _)).trans ?_
      change (1 + 2 * b) * ((N : ℝ) * p) - b * k.val ≤
        N * p * (((N : ℝ) - 1) * p + 1)
      unfold b
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg ((N : ℝ) * p - k.val))]

-- The second moment grows by at least 1/2 in the interior. Subtracting the quadratic
-- correction makes the comparison strict even with a one-step error of e.
private lemma corrected {K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hn : ∀ i j, 0 ≤ K i j) (ht : ∀ i, ∑ j, K i j = 1)
    (hd : ∀ i : Fin (N + 1), 0 < i.val → i.val < N →
      (i.val : ℝ) ^ 2 + 1 / 2 ≤ ∑ j, K i j * (j.val : ℝ) ^ 2)
    (f : Fin (N + 1) → ℝ) {e : ℝ} (he : 0 < e)
    (hz : f 0 ≤ 0) (hb : f (Fin.last N) ≤ 0)
    (hf : ∀ i : Fin (N + 1), 0 < i.val → i.val < N → f i ≤ (∑ j, K i j * f j) + e) :
    f 1 ≤ 3 * e * (N : ℝ) ^ 2 := by
  let g (i : Fin (N + 1)) := 3 * e * ((N : ℝ) ^ 2 - (i.val : ℝ) ^ 2)
  refine (comparison hn ht f g ?_ ?_ ?_ 1).trans ?_
  · refine hz.trans ?_
    simp only [g, Fin.val_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    positivity
  · simpa [g] using hb
  · intro i hi hi'
    have hsum : ∑ j, K i j * (f j - g j) =
        (∑ j, K i j * f j) - 3 * e * ((N : ℝ) ^ 2 -
          ∑ j, K i j * (j.val : ℝ) ^ 2) := by
      simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, one_mul]
      simp_rw [mul_left_comm (K i _) (3 * e), ← Finset.mul_sum]
    rw [hsum]
    unfold g
    linarith only [hf i hi hi', he, mul_le_mul_of_nonneg_left (hd i hi hi') he.le]
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

private lemma sandwich (h : ∀ᵐ y ∂μ, 0 < y) (hN : 0 < N) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) {e q : ℝ} (he : 0 < e) (hq : 0 ≤ q)
    (hqe : q ^ N ≤ e) (L U : Prop)
    (hr : ∀ i : Fin (N + 1), 0 < i.val → i.val < N →
      (L → ∑ j, transitionMatrix μ N s i j * q ^ j.val ≤ q ^ i.val + e) ∧
      (U → q ^ i.val ≤ (∑ j, transitionMatrix μ N s i j * q ^ j.val) + e)) :
    (L → 1 - q - 4 * e * (N : ℝ) ^ 2 ≤ fixationProb μ N s) ∧
    (U → fixationProb μ N s ≤ 1 - q + 4 * e * (N : ℝ) ^ 2) := by
  obtain ⟨hn, ht, ha⟩ := kernel h hN hs hs'
  obtain ⟨F, hF, fb, fl, fh⟩ := harmonic _ hn ht ha
  have fz : F 0 = 0 := by
    let K := transitionMatrix μ N s
    have hzero (j) (hj : j ≠ (0 : Fin (N + 1))) : K 0 j = 0 := by
      have hj' : j.val ≠ 0 := fun e => hj (Fin.ext e)
      change (∫ y, mass N (prob s 0 y) j.val ∂law μ N) = 0
      simp [mass, prob, beneficialParentProb, zero_pow hj']
    have hu (n : ℕ) : (K ^ n) 0 (Fin.last N) = 0 := by
      induction n with
      | zero =>
        have ne : (0 : Fin (N + 1)) ≠ Fin.last N := by
          intro hh
          exact hN.ne (congrArg Fin.val hh)
        simp [ne]
      | succ n ih =>
        rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single 0]
        · rw [ih, mul_zero]
        · intro j _ hj
          rw [hzero j hj, zero_mul]
        · simp
    -- The harmonic function at zero is determined by the initial column.
    rw [hF]
    change (⨆ n : ℕ, (K ^ n) 0 (Fin.last N)) = 0
    simp [hu]
  have hi : (1 : Fin (N + 1)).val = 1 := by
    change 1 % (N + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hne : e ≤ e * (N : ℝ) ^ 2 :=
    le_mul_of_one_le_right he.le (one_le_pow₀ (by exact_mod_cast hN))
  change (L → _ ≤ ⨆ g : ℕ, (transitionMatrix μ N s ^ g) 1 (Fin.last N)) ∧
    (U → (⨆ g : ℕ, (transitionMatrix μ N s ^ g) 1 (Fin.last N)) ≤ _)
  rw [← hF 1]
  constructor
  · intro hl
    have hc := corrected hn ht (drift h hN hs hs') (fun j => 1 - q ^ j.val - F j) he
      (by simp [fz]) (by simp only [fl, Fin.val_last]; linarith [pow_nonneg hq N]) (by
        intro i hi hi'
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ht, fh]
        linarith [(hr i hi hi').1 hl])
    rw [hi, pow_one] at hc
    linarith
  · intro hu
    have hc := corrected hn ht (drift h hN hs hs') (fun j => F j - (1 - q ^ j.val) - e) he
      (by simp [fz]; linarith) (by simp [fl]; linarith) (by
        intro i hi hi'
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, fh]
        linarith [(hr i hi hi').2 hu])
    rw [hi, pow_one] at hc
    linarith

-- Compare the generating function with the exponential of the beneficial weight A.
-- Truncating A at B times the population size leaves an exponentially small remainder.
private lemma upperStep {s t a A T B m d n : ℝ} (N : ℕ) (hn : n = N)
    (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) (hA : 0 ≤ A) (hT : 0 < T)
    (hB : 0 < B) (hp : 0 ≤ 1 - t * (A / ((1 - s) * T + s * A)))
    (ht : a * s * ((1 - s) * (m + d * s) + s * B) ≤ t)
    (h : T ≤ (m + d * s) * n) :
    (1 - t * (A / ((1 - s) * T + s * A))) ^ N ≤
      exp (-a * s * A) + exp (-a * B * s * n) := by
  have hn' : 0 ≤ n := by rw [hn]; positivity
  have hD := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs') hT) (mul_nonneg hs.le hA)
  let u := min A (B * n)
  have hu : 0 ≤ u := le_min hA (by positivity)
  have hh : a * s * u * ((1 - s) * T + s * A) ≤ n * t * A := by
    calc
      _ ≤ a * s * A * ((1 - s) * ((m + d * s) * n) + s * (B * n)) := by
        have h₁ := mul_le_mul (min_le_left A (B * n)) h hT.le hA
        have h₂ := mul_le_mul_of_nonneg_right (min_le_right A (B * n)) hA
        unfold u
        linarith only [mul_le_mul_of_nonneg_left h₁
          (show 0 ≤ a * s * (1 - s) by have := sub_pos.mpr hs'; positivity),
          mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a * s * s by positivity)]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hn' hA)]
  calc
    _ ≤ exp (-(t * (A / ((1 - s) * T + s * A)))) ^ N := by
      apply pow_le_pow_left₀ hp _ N
      linarith only [Real.add_one_le_exp (-(t * (A / ((1 - s) * T + s * A))))]
    _ ≤ exp (-a * s * u) := by
      rw [← exp_nat_mul, ← hn, exp_le_exp, mul_neg, ← mul_div_assoc, ← mul_div_assoc,
        neg_mul, neg_mul, neg_le_neg_iff, le_div_iff₀ hD]
      simpa only [mul_assoc] using hh
    _ ≤ _ := by
      unfold u
      rcases le_total A (B * n) with h' | h'
      · rw [min_eq_left h']
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [min_eq_right h', show -a * s * (B * n) = -a * B * s * n by ring]
        exact le_add_of_nonneg_left (exp_pos _).le

private lemma lowerStep {s t a A T B m d C n : ℝ} (N : ℕ) (hn : n = N) (hn' : 0 < n)
    (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) (hA : 0 ≤ A) (hT : 0 < T)
    (ht₀ : 0 ≤ t) (ht' : t ≤ C * s)
    (hp : 0 ≤ 1 - t * (A / ((1 - s) * T + s * A)))
    (ht : t ≤ a * s * ((1 - s) * (m - d * s) - C * s * B))
    (h : (m - d * s) * n ≤ T) :
    exp (-a * s * A) ≤ (1 - t * (A / ((1 - s) * T + s * A))) ^ N +
      exp (-a * B * s * n) := by
  have nn : 0 ≤ n := by rw [hn]; positivity
  by_cases hb : A ≤ B * n
  · refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
    have hD := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs') hT) (mul_nonneg hs.le hA)
    let D := (1 - s) * T + s * A
    have hd : t * n ≤ a * s * (D - t * A) := by
      refine (mul_le_mul_of_nonneg_right ht nn).trans ?_
      rw [mul_assoc (a * s)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold D
      linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs'.le),
        mul_le_mul_of_nonneg_left hb ht₀, mul_le_mul_of_nonneg_right ht' (hA.trans hb),
        mul_nonneg hs.le hA]
    have he : exp (-(a * s * A / n)) ≤ 1 - t * (A / D) := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp)
      have hd' : 0 < D := hD
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hd hA]
    have hh := pow_le_pow_left₀ (exp_pos _).le he N
    rw [← exp_nat_mul, ← hn, mul_neg, mul_div_cancel₀ _ hn'.ne', ← neg_mul, ← neg_mul] at hh
    exact hh
  · refine le_add_of_nonneg_of_le (pow_nonneg hp N) (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hb) (mul_pos ha hs).le]

-- An exponential majorant for either tail of the total weight, depending on the sign of x.
private lemma tail (N : ℕ) {x b z : ℝ} (hx : x ∈ domain μ)
    (hm : M μ x ≤ exp (x * b - z)) :
    ∃ R : (Fin N → ℝ) → ℝ, Integrable R (law μ N) ∧
      (∫ y, R y ∂law μ N) ≤ exp (-z * N) ∧
      ∀ y, 0 ≤ R y ∧ (0 ≤ x * ((∑ i, y i) - b * N) → 1 ≤ R y) := by
  obtain ⟨hi, he⟩ := mgf_product (μ := μ) N (le_refl N) x hx
  have hall (y : Fin N → ℝ) : part N y = ∑ i, y i := by simp [part]
  simp_rw [hall] at hi he
  refine ⟨_, hi.mul_const (exp (-(x * b * N))), ?_, ?_⟩
  · rw [integral_mul_const, he]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mgf_pos (interior_subset hx)).le hm N) (exp_pos _).le).trans_eq ?_
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  intro y
  rw [← exp_add]
  exact ⟨(exp_pos _).le, fun h => Real.one_le_exp_iff.mpr (by linarith)⟩

private lemma moments (h : ∀ᵐ y ∂μ, 0 < y)
    (hexp : ∃ r : ℝ, 0 < r ∧ Integrable (fun y => exp (r * y)) μ) :
    0 ∈ domain μ ∧ 0 < meanY μ ∧ 0 < moment μ := by
  obtain ⟨r, hr, hi⟩ := hexp
  have hneg : -1 ∈ integrableExpSet (fun x : ℝ => x) μ := by
    change Integrable (fun y => exp (-1 * y)) μ
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [h] with y hy
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    linarith
  have hd : 0 ∈ domain μ := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) hr) ?_)
    exact Set.Ioo_subset_Icc_self.trans
      ((convex_integrableExpSet (X := fun x : ℝ => x) (μ := μ)).ordConnected.out hneg hi)
  have hp (f : ℝ → ℝ) (hf : ∀ᵐ x ∂μ, 0 < f x) (hfi : Integrable f μ) :
      0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hf.mono fun _ h' => h'.le) hfi,
      show μ (Function.support f) = 1 from
        (measure_congr (show Function.support f =ᵐ[μ] Set.univ from
          hf.mono fun _ h' => iff_of_true h'.ne' (Set.mem_univ _))).trans measure_univ]
    · exact zero_lt_one
  exact ⟨hd, hp _ h (integrable_of_mem_interior_integrableExpSet hd),
    hp _ (h.mono fun _ h' => pow_pos h' 2) (integrable_pow_of_mem_interior_integrableExpSet hd 2)⟩

private lemma integrateStep {f g R : (Fin N → ℝ) → ℝ} {e : ℝ}
    (hi : Integrable f (law μ N)) (hj : Integrable g (law μ N))
    (hr : Integrable R (law μ N)) (he : (∫ y, R y ∂law μ N) ≤ e)
    (h : ∀ᵐ y ∂law μ N, f y ≤ g y + e + R y) :
    (∫ y, f y ∂law μ N) ≤ (∫ y, g y ∂law μ N) + 2 * e := by
  have hj' : Integrable (fun y => g y + e) (law μ N) := hj.add (integrable_const e)
  have hR : Integrable (fun y => g y + e + R y) (law μ N) := hj'.add hr
  have hh := integral_mono_ae hi hR h
  rw [integral_add hj' hr, integral_add hj (integrable_const e),
    integral_const, probReal_univ, one_smul] at hh
  linarith

private lemma estimate (h : ∀ᵐ y ∂μ, 0 < y) (hN : 0 < N)
    {s a d C u e : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) (hd : 0 < d)
    (hu : 0 < u) (he : 0 < e)
    (hx : -a * s ∈ domain μ) (hm : u * s ∈ domain μ) (hn : -u * s ∈ domain μ)
    (hm' : M μ (u * s) ≤ exp (u * s * (meanY μ + d * s) - (u * s) ^ 2))
    (hn' : M μ (-u * s) ≤ exp (-u * s * (meanY μ - d * s) - (u * s) ^ 2))
    (hz : exp (-((u * s) ^ 2) * N) ≤ e) (hz' : exp (-a * d * s * N) ≤ e)
    (hq : M μ (-a * s) ^ N ≤ e)
    (ht : 0 ≤ 1 - M μ (-a * s)) (hc : 1 - M μ (-a * s) ≤ C * s)
    (L U : Prop)
    (hl : L → a * s * ((1 - s) * (meanY μ + d * s) + s * d) ≤ 1 - M μ (-a * s))
    (hr : U → 1 - M μ (-a * s) ≤ a * s * ((1 - s) * (meanY μ - d * s) - C * s * d)) :
    (L → 1 - M μ (-a * s) - 4 * (2 * e) * (N : ℝ) ^ 2 ≤ fixationProb μ N s) ∧
    (U → fixationProb μ N s ≤ 1 - M μ (-a * s) + 4 * (2 * e) * (N : ℝ) ^ 2) := by
  let q := M μ (-a * s)
  have hq₀ : 0 < q := mgf_pos (interior_subset hx)
  refine sandwich h hN hs.le hs' (e := 2 * e) (by positivity) hq₀.le ?_ L U ?_
  · exact hq.trans (by linarith)
  intro k _ hk
  obtain ⟨hi, heq⟩ := row h hN hs.le hs' k (fun j => q ^ j)
  simp_rw [generating] at hi heq
  obtain ⟨hj, hjq⟩ := mgf_product k hk.le _ hx (N := N)
  have hpb (y : Fin N → ℝ) (hy : ∀ i, 0 < y i) :
      1 - (1 - q) * prob s k y ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hp, hp'⟩ := (bounds hy hN hs.le hs' k).2
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right ht hp').trans (sub_le_self _ hq₀.le)),
      sub_le_self _ (mul_nonneg ht hp)⟩
  rw [heq, show q ^ k.val = _ from hjq.symm]
  constructor
  · intro hL
    obtain ⟨R, hiR, heR, hR⟩ := tail N hm hm'
    apply integrateStep hi hj hiR (heR.trans hz)
    filter_upwards [good h] with y hy
    obtain ⟨hT, hA, _⟩ := sums hy hN k
    obtain ⟨hp, hp'⟩ := hpb y hy
    by_cases h' : (∑ i, y i) ≤ (meanY μ + d * s) * N
    · rw [prob_eq hy hN] at hp ⊢
      exact (upperStep N rfl hs hs' ha hA hT hd hp (hl hL) h').trans
        ((add_le_add le_rfl hz').trans (le_add_of_nonneg_right (hR y).1))
    · have hb : 1 ≤ R y := (hR y).2
        (mul_nonneg (mul_pos hu hs).le (sub_nonneg.mpr (le_of_not_ge h')))
      exact (pow_le_one₀ hp hp').trans (hb.trans (le_add_of_nonneg_left (by positivity)))
  · intro hU
    obtain ⟨R, hiR, heR, hR⟩ := tail N hn hn'
    apply integrateStep hj hi hiR (heR.trans hz)
    filter_upwards [good h] with y hy
    obtain ⟨hT, hA, _⟩ := sums hy hN k
    have hp := (hpb y hy).1
    by_cases h' : (meanY μ - d * s) * N ≤ ∑ i, y i
    · rw [prob_eq hy hN] at hp ⊢
      exact (lowerStep N rfl (by positivity) hs hs' ha hA hT ht hc hp (hr hU) h').trans
        ((add_le_add le_rfl hz').trans (le_add_of_nonneg_right (hR y).1))
    · have hb : 1 ≤ R y := (hR y).2
        (mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (sub_nonpos.mpr (le_of_not_ge h')))
      have hx' : -a * s * part k y ≤ 0 := by
        rw [neg_mul, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg (mul_pos ha hs).le hA)
      exact (exp_le_one_iff.mpr hx').trans
        (hb.trans (le_add_of_nonneg_left (add_nonneg (pow_nonneg hp _) he.le)))

private lemma decay {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ) + η) ≤ s →
      exp (-c * s ^ 2 * N) ≤ s ^ 2 / (N : ℝ) ^ 2 := by
  have ht := ((isLittleO_log_rpow_atTop (show 0 < 2 * η by positivity)).bound
    (show 0 < c / 3 by positivity))
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually ht]
    with N hN hlog
  intro s hs
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hpow : (N : ℝ) ^ (2 * η) ≤ s ^ 2 * N := by
    calc
      _ = ((N : ℝ) ^ (-(1 / 2 : ℝ) + η)) ^ 2 * N := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add_one hp.ne']
        norm_num
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _) hp.le
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hn), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hlog
  have hb : 1 ≤ s ^ 2 * N :=
    (Real.one_le_rpow hn (by positivity : 0 ≤ 2 * η)).trans hpow
  calc
    _ ≤ exp (-(3 * log N)) := by
      apply exp_le_exp.mpr
      linarith only [hlog, mul_le_mul_of_nonneg_left hpow hc.le]
    _ = ((N : ℝ) ^ 3)⁻¹ := by
      rw [exp_neg, show 3 * log N = ((3 : ℕ) : ℝ) * log N by norm_num,
        exp_nat_mul, exp_log hp]
    _ ≤ _ := by
      field_simp
      linarith

private lemma smallErrors {η a d u m : ℝ} (hη : 0 < η)
    (ha : 0 < a) (hd : 0 < d) (hu : 0 < u) (hm : 0 < m) :
    ∀ᶠ N : ℕ in atTop, ∀ s q : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ) + η) ≤ s →
      0 < s → s < 1 → a * m / 2 * s ≤ 1 - q → 0 ≤ q →
      exp (-((u * s) ^ 2) * N) ≤ s ^ 2 / (N : ℝ) ^ 2 ∧
      exp (-a * d * s * N) ≤ s ^ 2 / (N : ℝ) ^ 2 ∧
      q ^ N ≤ s ^ 2 / (N : ℝ) ^ 2 := by
  filter_upwards [decay hη (pow_pos hu 2), decay hη (mul_pos ha hd),
    decay hη (show 0 < a * m / 2 by positivity)] with N h₁ h₂ h₃
  intro s q hs hs₀ hs₁ hq hq₀
  have hh : s ^ 2 ≤ s := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, ← neg_mul]
    exact h₁ s hs
  · refine le_trans (exp_le_exp.mpr ?_) (h₂ s hs)
    exact mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left hh (mul_pos ha hd).le]) (by positivity)
  · have hq' : q ≤ exp (-(a * m / 2) * s ^ 2) := by
      apply le_trans _ (add_one_le_exp _)
      linarith only [hq, mul_le_mul_of_nonneg_left hh (show 0 ≤ a * m / 2 by positivity)]
    refine (pow_le_pow_left₀ hq₀ hq' N).trans ?_
    rw [← exp_nat_mul, mul_comm (N : ℝ)]
    exact h₃ s hs

private lemma coefficients {a m v d s q : ℝ} (ha : 0 < a) (hm : 0 < m) (hv : 0 < v)
    (hd : 0 < d) (hs : 0 < s)
    (hgap : d * (a + (a * m + 1) + 3) = |m - v * a / 2|)
    (hsmall : ((v / 2 + d) * a ^ 2) * s < min (a * m / 2) 1)
    (hq : |q - (1 + m * (-a * s) + v / 2 * (-a * s) ^ 2)| ≤ d * (-a * s) ^ 2) :
    a * m / 2 * s ≤ 1 - q ∧ 1 - q ≤ (a * m + 1) * s ∧
    |1 - q - a * m * s| ≤ ((v / 2 + d) * a ^ 2) * s ^ 2 ∧
    (v * a / 2 < m → a * s * ((1 - s) * (m + d * s) + s * d) ≤ 1 - q) ∧
    (m < v * a / 2 → 1 - q ≤ a * s * ((1 - s) * (m - d * s) - (a * m + 1) * s * d)) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hq
  have h₃ : |1 - q - a * m * s| ≤ ((v / 2 + d) * a ^ 2) * s ^ 2 := by
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, show 0 < v * a ^ 2 * s ^ 2 by positivity]
  obtain ⟨hl, hu⟩ := lt_min_iff.mp hsmall
  refine ⟨?_, ?_, h₃, ?_, ?_⟩
  · linarith only [(abs_le.mp h₃).1, mul_lt_mul_of_pos_right hl hs]
  · linarith only [(abs_le.mp h₃).2, mul_lt_mul_of_pos_right hu hs]
  · intro h
    rw [abs_of_pos (sub_pos.mpr h)] at hgap
    have hg : (v / 2 + d) * a + 2 * d ≤ m := by
      linarith only [hgap, hd, show 0 < d * a * m by positivity]
    linarith only [h₂, mul_le_mul_of_nonneg_right hg (show 0 ≤ a * s ^ 2 by positivity),
      show 0 < a * d * s ^ 3 by positivity]
  · intro h
    rw [abs_of_neg (sub_neg.mpr h)] at hgap
    have hg : m + d + (a * m + 1) * d ≤ (v / 2 - d) * a := by
      linarith only [hgap, hd]
    linarith only [h₁, mul_le_mul_of_nonneg_right hg (show 0 ≤ a * s ^ 2 by positivity),
      show 0 < a * d * s ^ 3 by positivity]

private lemma mgf_bounds (h : 0 ∈ domain μ) {u d : ℝ}
    (hu : u * (moment μ / 2 + 2) = d) :
    ∀ᶠ s in 𝓝 (0 : ℝ), u * s ∈ domain μ ∧ -u * s ∈ domain μ ∧
      M μ (u * s) ≤ exp (u * s * (meanY μ + d * s) - (u * s) ^ 2) ∧
      M μ (-u * s) ≤ exp (-u * s * (meanY μ - d * s) - (u * s) ^ 2) := by
  have ht (b : ℝ) : Tendsto (fun s : ℝ => b * s) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).const_mul b
  have ho : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ domain μ := isOpen_interior.mem_nhds h
  have he := expansion h zero_lt_one
  filter_upwards [(ht u).eventually ho, (ht (-u)).eventually ho, (ht u).eventually he,
    (ht (-u)).eventually he] with s h₁ h₂ h₃ h₄
  refine ⟨h₁, h₂, ?_, ?_⟩
  · apply le_trans _ (add_one_le_exp _)
    linarith only [(abs_le.mp h₃).2, congrArg (fun z => z * u * s ^ 2) hu]
  · apply le_trans _ (add_one_le_exp _)
    linarith only [(abs_le.mp h₄).2, congrArg (fun z => z * u * s ^ 2) hu]

-- Each tilt a yields a one-sided bound with slope a times the mean weight.
-- Its direction changes when a times the second moment equals twice the mean.
private lemma slope (h : ∀ᵐ y ∂μ, 0 < y) (h₀ : 0 ∈ domain μ)
    (hm : 0 < meanY μ) (hv : 0 < moment μ)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 4)) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hb : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (-(1 / 2 : ℝ) + η) ≤ s N)
    {a : ℝ} (ha : 0 < a) (hne : meanY μ ≠ moment μ * a / 2) :
    ∃ K : ℝ, ∀ᶠ N in atTop,
      (moment μ * a / 2 < meanY μ →
        a * meanY μ - K * s N ≤ fixationProb μ N (s N) / s N) ∧
      (meanY μ < moment μ * a / 2 →
        fixationProb μ N (s N) / s N ≤ a * meanY μ + K * s N) := by
  let m := meanY μ
  let v := moment μ
  let d := |m - v * a / 2| / (a + (a * m + 1) + 3)
  have hd : 0 < d := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by unfold m; positivity)
  have hgap : d * (a + (a * m + 1) + 3) = |m - v * a / 2| :=
    div_mul_cancel₀ _ (by unfold m; positivity)
  let u := d / (v / 2 + 2)
  have hu : 0 < u := by unfold u v; positivity
  have hud : u * (v / 2 + 2) = d := div_mul_cancel₀ _ (by unfold v; positivity)
  let D := (v / 2 + d) * a ^ 2
  refine ⟨D + 8, ?_⟩
  have ht : Tendsto (fun N => -a * s N) atTop (𝓝 0) := by simpa using hs.const_mul (-a)
  have ht' : Tendsto (fun N => D * s N) atTop (𝓝 0) := by simpa using hs.const_mul D
  have ho : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ domain μ := isOpen_interior.mem_nhds h₀
  filter_upwards [eventually_ge_atTop 1, hs.eventually_lt_const zero_lt_one,
    ht.eventually ho, ht.eventually (expansion h₀ hd), hs.eventually (mgf_bounds h₀ hud),
    ht'.eventually_lt_const (show 0 < min (a * m / 2) 1 by unfold m; positivity),
    smallErrors hη.1 ha hd hu hm] with N hN hs' hx hex hmgs hsmall herrors
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs₀ : 0 < s N := lt_of_lt_of_le (by positivity) (hb N hN)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := coefficients ha hm hv hd hs₀ hgap hsmall hex
  obtain ⟨hz, hz', hq⟩ := herrors (s N) _ (hb N hN) hs₀ hs' h₁
    (mgf_pos (interior_subset hx)).le
  obtain ⟨hp, hn', hp', hn''⟩ := hmgs
  have ht₀ := le_trans (show 0 ≤ a * meanY μ / 2 * s N by positivity) h₁
  obtain ⟨hl, hr⟩ := estimate h hN hs₀ hs' ha hd hu (by positivity : 0 < (s N) ^ 2 / (N : ℝ) ^ 2)
    hx hp hn' hp' hn'' hz hz' hq ht₀ h₂ _ _ h₄ h₅
  have he : 4 * (2 * (s N ^ 2 / (N : ℝ) ^ 2)) * (N : ℝ) ^ 2 = 8 * s N ^ 2 := by
    field_simp
    ring
  rw [he] at hl hr
  change |1 - M μ (-a * s N) - a * meanY μ * s N| ≤ D * s N ^ 2 at h₃
  constructor
  · intro h'
    rw [le_div_iff₀ hs₀]
    linarith only [hl h', (abs_le.mp h₃).1]
  · intro h'
    rw [div_le_iff₀ hs₀]
    linarith only [hr h', (abs_le.mp h₃).2]

/-- **Haldane's formula in Dirichlet-type Cannings models under moderately strong selection.**
Let `Y` be a random variable with law `μ`, `P(Y > 0) = 1` and `E e^{hY} < ∞` for some `h > 0`,
and let the population of size `N` evolve by the Dirichlet-type paintbox
`W_i = Y_i / ∑_ℓ Y_ℓ` (with `Y_1, …, Y_N` independent copies of `Y`, drawn afresh each
generation), wildtype weights reduced to `(1 - s_N) W_i`, and each of the `N` children picking
its parent independently with probability proportional to the modified weights and inheriting
its type. Fix `η ∈ (0, 1/4)` and suppose `N^{-1/2 + η} ≤ s_N ≤ N^{-η}` for every `N ≥ 1`. Then
the fixation probability of a single beneficial mutant satisfies
`P(X_τ = N) ∼ 2 s_N / ρ²` as `N → ∞`, where `ρ² = E[Y²] / E[Y]²`.

The constant case `Y ≡ c` is the Wright–Fisher model (`ρ² = 1`); `Y ∼ Gamma(κ)` gives the
Dirichlet`(κ, …, κ)` paintbox with `ρ² = 1 + 1/κ`.

Source: F. Boenkost, A. González Casanova, C. Pokalyuk, A. Wakolbinger, *Haldane's formula in
Cannings models: the case of moderately strong selection*, J. Math. Biol. 83 (2021), 70,
https://doi.org/10.1007/s00285-021-01698-9 (the selection model of Sect. 2.2–2.3, Eqs. (4)–(6);
Definition 1, Eqs. (7), (8), (10), (12) and Theorem 1). -/
public theorem fixationProb_isEquivalent_two_mul_div_rhoSq
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ y ∂μ, 0 < y)
    (hexp : ∃ h : ℝ, 0 < h ∧ Integrable (fun y => Real.exp (h * y)) μ)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    (s : ℕ → ℝ)
    (hs : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (-(1 / 2 : ℝ) + η) ≤ s N ∧ s N ≤ (N : ℝ) ^ (-η)) :
    (fun N => fixationProb μ N (s N)) ~[atTop] fun N => 2 * s N / rhoSq μ
    := by
  obtain ⟨h₀, hm, hv⟩ := moments hpos hexp
  have hs₀ (N : ℕ) (hN : 1 ≤ N) : 0 < s N :=
    lt_of_lt_of_le (by positivity) (hs N hN).1
  have ht : Tendsto s atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop hη₀).comp tendsto_natCast_atTop_atTop)
    · exact (eventually_ge_atTop 1).mono fun N hN => (hs₀ N hN).le
    · exact (eventually_ge_atTop 1).mono fun N hN => (hs N hN).2
  have hsl (a : ℝ) (ha : 0 < a) := slope hpos h₀ hm hv (η := η) ⟨hη₀, hη₁⟩ ht
    (fun N hN => (hs N hN).1) ha
  let r := 2 * meanY μ / moment μ
  have hr : 0 < r := by unfold r; positivity
  have lim : Tendsto (fun N => fixationProb μ N (s N) / s N) atTop (𝓝 (r * meanY μ)) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨a, ha, ha'⟩ := exists_between
        (max_lt hr ((div_lt_iff₀ hm).mpr hb))
      obtain ⟨ha₀, ha₁⟩ := max_lt_iff.mp ha
      have hlt : moment μ * a / 2 < meanY μ := by
        linarith only [(lt_div_iff₀ hv).mp ha']
      obtain ⟨K, hK⟩ := hsl a ha₀ hlt.ne'
      have hl : Tendsto (fun N => a * meanY μ - K * s N) atTop (𝓝 (a * meanY μ)) := by
        simpa using (tendsto_const_nhds (x := a * meanY μ)).sub (ht.const_mul K)
      filter_upwards [hK, hl.eventually_const_lt ((div_lt_iff₀ hm).mp ha₁)] with N hN hb'
      exact hb'.trans_le (hN.1 hlt)
    · intro b hb
      obtain ⟨a, ha, ha'⟩ := exists_between ((lt_div_iff₀ hm).mpr hb)
      have hlt : meanY μ < moment μ * a / 2 := by
        linarith only [(div_lt_iff₀ hv).mp ha]
      obtain ⟨K, hK⟩ := hsl a (hr.trans ha) hlt.ne
      have hl : Tendsto (fun N => a * meanY μ + K * s N) atTop (𝓝 (a * meanY μ)) := by
        simpa using (tendsto_const_nhds (x := a * meanY μ)).add (ht.const_mul K)
      filter_upwards [hK, hl.eventually_lt_const ((lt_div_iff₀ hm).mp ha')] with N hN hb'
      exact (hN.2 hlt).trans_lt hb'
  apply isEquivalent_of_tendsto_one
  have hl := lim.div_const (r * meanY μ)
  rw [div_self (mul_pos hr hm).ne'] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  change fixationProb μ N (s N) / s N / (r * meanY μ) =
    fixationProb μ N (s N) / (2 * s N / rhoSq μ)
  have hs' := hs₀ N hN
  change _ = _ / (2 * s N / (moment μ / meanY μ ^ 2))
  unfold r
  field_simp

end WantedExt.Biology.DirichletCanningsHaldaneWanted

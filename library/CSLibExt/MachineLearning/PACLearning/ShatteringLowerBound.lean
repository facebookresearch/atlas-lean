/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Occam
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Probability.Distributions.Uniform
import CSLibExt.MachineLearning.PACLearning.TraceCard
import MathlibExt.Probability.LearningTheory.NoFreeLunch

/-!
# Shattering lower bound for PAC learning

Let $\mathcal H$ be a class of binary classifiers on a measurable space $X$ in which singletons are
measurable, and let $C \subseteq X$ be a finite set of size $2k$ with $k \ge 1$. For a target
$f : X \to \{0, 1\}$ write $\mathcal D_f$ for the uniform law on the pairs $(x, f(x))$, $x \in C$
(`uniformLabeled`).

* No free lunch (`exists_lintegral_error_ge`): for every learner $A$ that receives $m \le k$
  examples, some target $f$ has $L_{\mathcal D_f}(f) = 0$ and
  $\mathbb{E}_{S \sim \mathcal D_f^m} L_{\mathcal D_f}(A(S)) \ge 1/4$.
* A random variable with values in $[0, 1]$ and expectation at least $1/4$ is at least $1/8$ with
  probability at least $1/7$ (`one_seventh_le_measure_of_quarter_le_lintegral`).
* If $\mathcal H$ shatters $C$, every target agrees on $C$ with some $h \in \mathcal H$
  (`exists_mem_eqOn_of_setShatters`), so $\mathcal D_f$ is realizable by $\mathcal H$
  (`uniformLabeled_mem_realizableFamily`).
* Hence, if $\mathcal H$ shatters a set of size $2k$, every learner with $m \le k$ examples has, on
  some realizable law, error at least $1/8$ with probability at least $1/7$
  (`shattering_lower_bound`), and even error greater than $1/8$ with probability greater than $1/7$
  (`shattering_lower_bound_lt`). So it is not an $(\varepsilon, \delta) = (1/8, 1/7)$ PAC learner on
  the realizable laws (`not_isPACLearnerFor_of_setShatters`).
* A class of infinite VC dimension shatters sets of every size
  (`exists_card_eq_setShatters_of_not_hasFiniteVCDim`), so it is not PAC learnable
  (`not_isPACLearnable_of_not_hasFiniteVCDim`).

The no-free-lunch bound averages over the targets that vanish outside $C$: for each sample, at least
$k$ points of $C$ are unseen, and on each unseen point half of the targets disagree with the learner
(`nfl_average`, applied after extending the sample points to $k$ distinct points). For the strict
form with $k \ge 2$, the samples whose points are all equal leave $2k - 1 > k$ points unseen, so the
expectation exceeds $1/4$ for some target; for $k = 1$ the error is a multiple of $1/2$, and the
probability of a positive error is at least $1/4$.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-! ### The uniform labelled law on a finite set -/

/-- **Uniform labelled law: for a finite set $C \subseteq X$ and a target $f : X \to \{0, 1\}$,
the law $\mathcal D_f$ on $X \times \{0, 1\}$ that gives mass $1/|C|$ to each pair $(x, f(x))$ with
$x \in C$.** It is the zero measure when $C$ is empty.

Source: introduced here as notation. -/
noncomputable def uniformLabeled (C : Finset X) (f : X → Bool) : Measure (X × Bool) :=
  (C.card : ℝ≥0∞)⁻¹ • ∑ w ∈ C, Measure.dirac (w, f w)

omit [MeasurableSingletonClass X] in
/-- **For a finite set $C \subseteq X$, empty or not, and a target $f : X \to \{0, 1\}$, the uniform
labelled law $\mathcal D_f$ is the uniform law on the finite set of the pairs $(x, f(x))$,
$x \in C$.**

Source: derived here. -/
theorem uniformLabeled_eq_uniformOfFinset (C : Finset X) (f : X → Bool) :
    uniformLabeled C f = Measure.uniformOfFinset
      (C.map ⟨fun w ↦ (w, f w), fun _ _ h ↦ congrArg Prod.fst h⟩) := by
  simp only [uniformLabeled, Measure.uniformOfFinset, Finset.smul_sum, Finset.card_map,
    Finset.sum_map]
  rfl

-- The uniform labelled law of a set `s`: the proportion of points `w ∈ C` with `(w, f w) ∈ s`.
private theorem uniformLabeled_apply (C : Finset X) (f : X → Bool) (s : Set (X × Bool)) :
    uniformLabeled C f s = (C.card : ℝ≥0∞)⁻¹ * ∑ w ∈ C, s.indicator 1 (w, f w) := by
  simp [uniformLabeled, Measure.dirac_apply]

-- On a nonempty set the uniform labelled law is a probability law.
private theorem isProbabilityMeasure_uniformLabeled {C : Finset X} (hC : C.Nonempty)
    (f : X → Bool) : IsProbabilityMeasure (uniformLabeled C f) := by
  refine ⟨?_⟩
  rw [uniformLabeled_apply]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hC.card_pos.ne') (ENNReal.natCast_ne_top _)

-- The error of a hypothesis under the uniform labelled law: the proportion of disagreements on
-- `C`.
private theorem error_uniformLabeled (C : Finset X) (f h : X → Bool) :
    error (uniformLabeled C f) h =
      (C.card : ℝ≥0∞)⁻¹ * (C.filter fun w ↦ h w ≠ f w).card := by
  rw [error, uniformLabeled_apply, ← Finset.sum_boole]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [Set.indicator_apply]

-- The product of copies of the uniform labelled law is the uniform law on the labelled samples
-- drawn from `C`.
private theorem pi_uniformLabeled {C : Finset X} (hC : C.Nonempty) (f : X → Bool) (m : ℕ) :
    Measure.pi (fun _ : Fin m ↦ uniformLabeled C f) =
      ((C.card : ℝ≥0∞) ^ m)⁻¹ • ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ C),
        Measure.dirac (fun j ↦ (x j, f (x j))) := by
  have := isProbabilityMeasure_uniformLabeled hC f
  refine Measure.pi_eq fun t _ ↦ ?_
  simp only [uniformLabeled_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.inv_pow, Finset.prod_univ_sum]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  simp only [Measure.dirac_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : ∀ j, (x j, f (x j)) ∈ t j
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 hx)]
    simp [Set.indicator_of_mem (hx _)]
  · rw [Set.indicator_of_notMem (fun h ↦ hx (Set.mem_univ_pi.1 h))]
    obtain ⟨j, hj⟩ := not_forall.1 hx
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Set.indicator_of_notMem hj])).symm

/-! ### No free lunch -/

-- A target on `C`, extended by `false` outside `C`.
private def extend [DecidableEq X] (C : Finset X) (f : C → Bool) (w : X) : Bool :=
  if h : w ∈ C then f ⟨w, h⟩ else false

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
-- For a sample of points of a set `C` of size `n`, at most `j ≤ n` of them distinct, summed over
-- the targets on `C`, the learner disagrees with the target on at least `(n - j) 2^(n - 1)` pairs
-- (target, point of `C`).
private theorem sum_card_disagree_ge [DecidableEq X] {n j m : ℕ} {C : Finset X}
    (hC : C.card = n) (A : Learner X Bool m) (x : Fin m → X) (hx : ∀ i, x i ∈ C)
    (hxj : (Finset.univ.image x).card ≤ j) (hjn : j ≤ n) :
    (n - j) * 2 ^ (n - 1) ≤ ∑ f : C → Bool,
      (C.filter fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w ≠ extend C f w).card := by
  -- Extend the points of the sample to `j` distinct points of `C`.
  set s := Finset.univ.image fun i ↦ (⟨x i, hx i⟩ : C) with hs
  have himage : Finset.univ.image x = s.image Subtype.val := by
    rw [hs, Finset.image_image]
    rfl
  have hscard : s.card ≤ j := by
    rwa [himage, Finset.card_image_of_injective _ Subtype.val_injective] at hxj
  have hcardC : Fintype.card C = n := by simp [hC]
  obtain ⟨u, hsu, -, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hscard
    (by rw [Finset.card_univ, hcardC]; exact hjn)
  set e := (Finset.equivFinOfCardEq hu).symm with he
  set y : Fin j → C := fun l ↦ (e l : C) with hy
  have hyinj : Function.Injective y := Subtype.val_injective.comp e.injective
  set jj : Fin m → Fin j := fun i ↦ e.symm ⟨⟨x i, hx i⟩, hsu (Finset.mem_image_of_mem _
    (Finset.mem_univ i))⟩ with hjj
  have hyj : ∀ i, y (jj i) = ⟨x i, hx i⟩ := fun i ↦ by simp [hy, hjj]
  -- The learner on `C` that reads the sample at the designated positions.
  set L : (Fin j → C × Bool) → C → Bool := fun S w ↦
    A (fun i ↦ ((S (jj i)).1.val, (S (jj i)).2)) w.val with hL
  have hLf : ∀ f : C → Bool, L (sampleOf y f) =
      fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w.val := fun f ↦ by
    funext w
    simp only [hL, sampleOf, hyj, extend, hx, dite_true]
  have hnfl := nfl_average L y hyinj
  rw [hcardC] at hnfl
  rw [← hnfl]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [hLf]
  calc errCount y f (fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w.val)
      ≤ (Finset.univ.filter fun w : C ↦ A (fun i ↦ (x i, extend C f (x i))) w.val ≠ f w).card :=
        Finset.card_le_card fun t ht ↦ by
          simp only [Finset.mem_filter] at ht ⊢
          exact ⟨ht.1, ht.2.2⟩
    _ ≤ (C.filter fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w ≠ extend C f w).card := by
        refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
          Subtype.val_injective.injOn
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
        exact ⟨w.2, by simpa [extend, w.2] using hw⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
-- For some target on a set `C` of size `2k`, the disagreements of a learner with `m ≤ k` examples,
-- summed over the `(2k)^m` samples of points of `C`, number at least `((2k)^m k + (k - 1)) / 2`.
-- The term `k - 1` comes from a sample whose points are all equal.
private theorem exists_sum_card_disagree_ge [DecidableEq X] {k m : ℕ} (hk : 0 < k) (hmk : m ≤ k)
    {C : Finset X} (hC : C.card = 2 * k) (A : Learner X Bool m) :
    ∃ f : C → Bool, (2 * k) ^ m * k + (k - 1) ≤ 2 * ∑ x ∈ Fintype.piFinset fun _ : Fin m ↦ C,
      (C.filter fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w ≠ extend C f w).card := by
  set P := Fintype.piFinset fun _ : Fin m ↦ C with hP
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.1 (show 0 < C.card by omega)
  set x₀ : Fin m → X := fun _ ↦ w₀ with hx₀
  have h1 : ∀ x ∈ P, k * 2 ^ (2 * k - 1) + (if x = x₀ then (k - 1) * 2 ^ (2 * k - 1) else 0) ≤
      ∑ f : C → Bool,
        (C.filter fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w ≠ extend C f w).card := by
    intro x hx
    split_ifs with h
    · have h2 := sum_card_disagree_ge hC A x (fun i ↦ Fintype.mem_piFinset.1 hx i) (j := 1)
        (by
          refine (Finset.card_le_card (t := {w₀}) fun w hw ↦ ?_).trans (by simp)
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
          simp [h, hx₀]) (by omega)
      rwa [← Nat.add_mul, show k + (k - 1) = 2 * k - 1 by omega]
    · have h2 := sum_card_disagree_ge hC A x (fun i ↦ Fintype.mem_piFinset.1 hx i) (j := k)
        (Finset.card_image_le.trans (by simpa using hmk)) (by omega)
      rw [show 2 * k - k = k by omega] at h2
      rwa [add_zero]
  have h2 := Finset.sum_le_sum h1
  have hx₀P : x₀ ∈ P := Fintype.mem_piFinset.2 fun _ ↦ hw₀
  rw [Finset.sum_comm, Finset.sum_add_distrib, Finset.sum_ite_eq' P x₀, ite_eq_left hx₀P] at h2
  simp only [Finset.sum_const, hP, Fintype.card_piFinset_const, hC, smul_eq_mul] at h2
  have hsum : ∑ _f : C → Bool, ((2 * k) ^ m * k + (k - 1)) ≤ ∑ f : C → Bool, 2 * ∑ x ∈ P,
      (C.filter fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w ≠ extend C f w).card := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, hC, smul_eq_mul, show 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) by
        rw [← pow_succ']; congr 1; omega]
    calc 2 * 2 ^ (2 * k - 1) * ((2 * k) ^ m * k + (k - 1)) =
          2 * ((2 * k) ^ m * (k * 2 ^ (2 * k - 1)) + (k - 1) * 2 ^ (2 * k - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 h2
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨f, hf⟩

-- The expected error of a learner under the uniform labelled law: the disagreements with the target
-- on `C`, summed over the samples of points of `C`, divided by the number of samples and by `|C|`.
private theorem lintegral_error_uniformLabeled {C : Finset X} (hCne : C.Nonempty) {m : ℕ}
    (A : Learner X Bool m) (f : X → Bool) :
    ∫⁻ S, error (uniformLabeled C f) (A S) ∂(Measure.pi fun _ : Fin m ↦ uniformLabeled C f) =
      ENNReal.ofReal ((∑ x ∈ Fintype.piFinset fun _ : Fin m ↦ C,
        (C.filter fun w ↦ A (fun i ↦ (x i, f (x i))) w ≠ f w).card : ℕ) /
          ((C.card : ℝ) ^ m * C.card)) := by
  have hc : (0 : ℝ) < C.card := Nat.cast_pos.2 hCne.card_pos
  rw [pi_uniformLabeled hCne, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, error_uniformLabeled, smul_eq_mul]
  rw [← Finset.mul_sum, ← Nat.cast_sum, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hc.le, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.mul_inv
      (Or.inl (pow_ne_zero _ (Nat.cast_ne_zero.2 hCne.card_pos.ne')))
      (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))), mul_comm, ← div_eq_mul_inv]

/-- **No free lunch in expectation: on a measurable space $X$ in which singletons are measurable,
for a finite set $C \subseteq X$ of size $2k$ with $k \ge 1$, a sample size $m \le k$ and a learner
$A$ that receives $m$ labelled examples, some target $f : X \to \{0, 1\}$ has error $0$ under the
uniform law $\mathcal D_f$ on the pairs $(x, f(x))$, $x \in C$, and
$\mathbb{E}_{S \sim \mathcal D_f^m}\, L_{\mathcal D_f}(A(S)) \ge 1/4$.** Here $L_{\mathcal D}(h)$ is
the probability under $\mathcal D$ that $h$ disagrees with the label, and the expectation is a lower
Lebesgue integral, so the learner need not be measurable.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem exists_lintegral_error_ge {k m : ℕ} (hk : 0 < k) (hmk : m ≤ k) {C : Finset X}
    (hC : C.card = 2 * k) (A : Learner X Bool m) :
    ∃ f : X → Bool, error (uniformLabeled C f) f = 0 ∧
      1 / 4 ≤ ∫⁻ S, error (uniformLabeled C f) (A S)
        ∂(Measure.pi fun _ : Fin m ↦ uniformLabeled C f) := by
  have : DecidableEq X := Classical.decEq X
  obtain ⟨f, hf⟩ := exists_sum_card_disagree_ge hk hmk hC A
  refine ⟨extend C f, by simp [error_uniformLabeled], ?_⟩
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hfR : ((2 * k : ℕ) : ℝ) ^ m * k ≤ 2 * ((∑ x ∈ Fintype.piFinset fun _ : Fin m ↦ C,
      (C.filter fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w ≠ extend C f w).card : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_right _ _).trans hf
  rw [lintegral_error_uniformLabeled (Finset.card_pos.1 (by omega)), hC,
    show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
  push_cast at hfR ⊢
  linarith

-- For a set of size `2k` with `k ≥ 2`, the expected error in the no-free-lunch bound exceeds `1/4`:
-- the samples whose points are all equal leave more than `k` points unseen.
private theorem exists_lintegral_error_gt {k m : ℕ} (hk : 2 ≤ k) (hmk : m ≤ k) {C : Finset X}
    (hC : C.card = 2 * k) (A : Learner X Bool m) :
    ∃ f : X → Bool, 1 / 4 < ∫⁻ S, error (uniformLabeled C f) (A S)
      ∂(Measure.pi fun _ : Fin m ↦ uniformLabeled C f) := by
  have : DecidableEq X := Classical.decEq X
  obtain ⟨f, hf⟩ := exists_sum_card_disagree_ge (by omega) hmk hC A
  refine ⟨extend C f, ?_⟩
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hfR : ((2 * k : ℕ) : ℝ) ^ m * k < 2 * ((∑ x ∈ Fintype.piFinset fun _ : Fin m ↦ C,
      (C.filter fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w ≠ extend C f w).card : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_add_of_pos_right (show 0 < k - 1 by omega)).trans_le hf
  rw [lintegral_error_uniformLabeled (Finset.card_pos.1 (by omega)), hC,
    show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  have hlt : (1 / 4 : ℝ) < ((∑ x ∈ Fintype.piFinset fun _ : Fin m ↦ C,
      (C.filter fun w ↦ A (fun i ↦ (x i, extend C f (x i))) w ≠ extend C f w).card : ℕ) : ℝ) /
        (((2 * k : ℕ) : ℝ) ^ m * ((2 * k : ℕ) : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    push_cast at hfR ⊢
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff ((by norm_num : (0 : ℝ) < 1 / 4).trans hlt)).2 hlt

/-! ### From the expectation to a probability -/

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
-- For a function `Z` with values in `[0, 1]`, `E[Z] ≤ 1/8 + (7/8) P(Z > 1/8)`, with the lower
-- integral and the outer measure; in real numbers.
private theorem toReal_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ≥0∞} (hZ : ∀ ω, Z ω ≤ 1) :
    ∫⁻ ω, Z ω ∂μ ≠ ⊤ ∧ (∫⁻ ω, Z ω ∂μ).toReal ≤ 1 / 8 + 7 / 8 * (μ {ω | 1 / 8 < Z ω}).toReal := by
  set B := {ω | 1 / 8 < Z ω} with hB
  have hpt : ∀ ω, Z ω ≤ 1 / 8 + B.indicator (fun _ ↦ 7 / 8) ω := fun ω ↦ by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      refine (hZ ω).trans (le_of_eq ?_)
      rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 7 = 8 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact not_lt.1 hω
  have hint : ∫⁻ ω, Z ω ∂μ ≤ 1 / 8 + 7 / 8 * μ B := by
    calc ∫⁻ ω, Z ω ∂μ ≤ ∫⁻ ω, (1 / 8 + B.indicator (fun _ ↦ 7 / 8) ω) ∂μ := lintegral_mono hpt
      _ = 1 / 8 + ∫⁻ ω, B.indicator (fun _ ↦ 7 / 8) ω ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 / 8 + 7 / 8 * μ B := by
          gcongr
          exact lintegral_indicator_const_le B _
  have hfin : μ B ≠ ⊤ := measure_ne_top μ B
  have hreal := ENNReal.toReal_mono (by finiteness) hint
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul] at hreal
  norm_num at hreal ⊢
  exact ⟨ne_top_of_le_ne_top (by finiteness) hint, hreal⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- **For a probability measure $\mu$ and a function $Z$ with values in $[0, 1]$ whose lower
integral is at least $1/4$, the outer measure of $\{Z \ge 1/8\}$ is at least $1/7$.** The function
need not be measurable.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem one_seventh_le_measure_of_quarter_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ≥0∞} (hZ : ∀ ω, Z ω ≤ 1)
    (h : 1 / 4 ≤ ∫⁻ ω, Z ω ∂μ) : 1 / 7 ≤ μ {ω | 1 / 8 ≤ Z ω} := by
  obtain ⟨hfin, hle⟩ := toReal_lintegral_le μ hZ
  have h4 := ENNReal.toReal_mono hfin h
  have hsub : {ω | 1 / 8 < Z ω} ⊆ {ω | 1 / 8 ≤ Z ω} := Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt
  refine le_trans ?_ (measure_mono hsub)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _),
    show (1 / 7 : ℝ≥0∞).toReal = 1 / 7 by norm_num]
  rw [show (1 / 4 : ℝ≥0∞).toReal = 1 / 4 by norm_num] at h4
  linarith

/-! ### Shattered sets -/

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- **If a class $\mathcal H$ of binary classifiers on $X$ shatters a finite set $C$, every target
$f : X \to \{0, 1\}$ agrees on $C$ with some $h \in \mathcal H$.**

Source: derived here, from the fact that a class shatters a finite set exactly when it realizes
every trace on it (traceFamily_eq_univ_iff); in substance, S. Shalev-Shwartz and S. Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press (2014). -/
theorem exists_mem_eqOn_of_setShatters {H : ConceptClass X Bool} {C : Finset X}
    (hsh : SetShatters H ↑C) (f : X → Bool) : ∃ h ∈ H, ∀ w ∈ C, h w = f w := by
  have ht : (Finset.univ.filter fun w : C ↦ f w = true) ∈ traceFamily H C := by
    rw [traceFamily_eq_univ_iff.2 hsh]
    exact Finset.mem_univ _
  obtain ⟨h, hH, hh⟩ := mem_traceFamily.1 ht
  exact ⟨h, hH, fun w hw ↦ Bool.eq_iff_iff.2 (by simpa using (hh ⟨w, hw⟩).symm)⟩

/-- **If a class $\mathcal H$ of binary classifiers on a measurable space $X$ in which singletons
are measurable shatters a finite set $C$, then for every target $f$ the uniform law on the pairs
$(x, f(x))$, $x \in C$, is realizable by $\mathcal H$: some $h \in \mathcal H$ has error $0$ under
it.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem uniformLabeled_mem_realizableFamily {H : ConceptClass X Bool} {C : Finset X}
    (hsh : SetShatters H ↑C) (f : X → Bool) : uniformLabeled C f ∈ realizableFamily H := by
  obtain ⟨h, hH, hh⟩ := exists_mem_eqOn_of_setShatters hsh f
  refine ⟨h, hH, ?_⟩
  rw [error_uniformLabeled, Finset.filter_false_of_mem fun w hw ↦ by simp [hh w hw]]
  simp

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- **A class $\mathcal H$ of binary classifiers of infinite VC dimension shatters a finite set of
every size $N$.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem exists_card_eq_setShatters_of_not_hasFiniteVCDim {H : ConceptClass X Bool}
    (hH : ¬ HasFiniteVCDim H) (N : ℕ) : ∃ C : Finset X, C.card = N ∧ SetShatters H ↑C := by
  rw [hasFiniteVCDim_iff] at hH
  obtain ⟨W, hW⟩ := not_forall.1 (not_exists.1 hH N)
  obtain ⟨hsh, hcard⟩ := not_imp.1 hW
  rw [not_le] at hcard
  obtain ⟨C, hCW, hC⟩ := Finset.exists_subset_card_eq hcard.le
  exact ⟨C, hC, hsh.subset (Finset.coe_subset.2 hCW)⟩

/-! ### The lower bound -/

/-- **Shattering lower bound for PAC learning, strict form: if a class $\mathcal H$ of binary
classifiers on a measurable space $X$ in which singletons are measurable shatters a set of size $2k$
with $k \ge 1$, then for every learner $A$ that receives $m \le k$ labelled examples there is a
probability law $\mathcal D$ on $X \times \{0, 1\}$, realizable by $\mathcal H$, under which, with
outer probability greater than $1/7$ over $m$ independent draws $S$, the error
$L_{\mathcal D}(A(S))$ is greater than $1/8$.** Here $L_{\mathcal D}(h)$ is the probability under
$\mathcal D$ that $h$ disagrees with the label.

Source: derived here; with "at least" in both places, in substance, S. Shalev-Shwartz and S.
Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press
(2014). -/
theorem shattering_lower_bound_lt {H : ConceptClass X Bool} {k m : ℕ} (hk : 0 < k) (hmk : m ≤ k)
    {C : Finset X} (hC : C.card = 2 * k) (hsh : SetShatters H ↑C) (A : Learner X Bool m) :
    ∃ D : Measure (X × Bool), IsProbabilityMeasure D ∧ D ∈ realizableFamily H ∧
      1 / 7 < (Measure.pi fun _ : Fin m ↦ D) {S | 1 / 8 < error D (A S)} := by
  have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
  have h7 : ∀ a : ℝ≥0∞, a ≠ ⊤ → (1 / 7 : ℝ) < a.toReal → 1 / 7 < a := fun a ha h ↦ by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) ha]
    simpa using h
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- A set of two points: the error is a multiple of `1/2`.
    obtain rfl : k = 1 := by omega
    obtain ⟨f, -, hf⟩ := exists_lintegral_error_ge one_pos hmk hC A
    have := isProbabilityMeasure_uniformLabeled hCne f
    refine ⟨uniformLabeled C f, this, uniformLabeled_mem_realizableFamily hsh f, ?_⟩
    set μ := Measure.pi fun _ : Fin m ↦ uniformLabeled C f
    set B := {S | 1 / 8 < error (uniformLabeled C f) (A S)} with hB
    have hpt : ∀ S, error (uniformLabeled C f) (A S) ≤ B.indicator (fun _ ↦ 1) S := fun S ↦ by
      by_cases hS : S ∈ B
      · rw [Set.indicator_of_mem hS]
        exact prob_le_one
      · rw [Set.indicator_of_notMem hS]
        have h8 : error (uniformLabeled C f) (A S) ≤ 1 / 8 := not_lt.1 hS
        rw [error_uniformLabeled, hC] at h8 ⊢
        rcases Nat.eq_zero_or_pos (C.filter fun w ↦ A S w ≠ f w).card with h0 | h0
        · simp [h0]
        · refine absurd (h8.trans_lt ?_) (lt_irrefl _)
          calc (1 / 8 : ℝ≥0∞) < ((2 * 1 : ℕ) : ℝ≥0∞)⁻¹ * 1 := by
                rw [mul_one, one_div, ENNReal.inv_lt_inv]
                norm_num
            _ ≤ _ := by
                gcongr
                exact_mod_cast h0
    have hint := hf.trans ((lintegral_mono hpt).trans (lintegral_indicator_const_le B 1))
    rw [one_mul] at hint
    refine lt_of_lt_of_le ?_ hint
    rw [one_div, one_div, ENNReal.inv_lt_inv]
    norm_num
  · obtain ⟨f, hf⟩ := exists_lintegral_error_gt hk2 hmk hC A
    have := isProbabilityMeasure_uniformLabeled hCne f
    refine ⟨uniformLabeled C f, this, uniformLabeled_mem_realizableFamily hsh f,
      h7 _ (measure_ne_top _ _) ?_⟩
    obtain ⟨hfin, hle⟩ := toReal_lintegral_le (Measure.pi fun _ : Fin m ↦ uniformLabeled C f)
      (Z := fun S ↦ error (uniformLabeled C f) (A S)) (fun _ ↦ prob_le_one)
    have h4 := (ENNReal.toReal_lt_toReal (by finiteness) hfin).2 hf
    rw [show (1 / 4 : ℝ≥0∞).toReal = 1 / 4 by norm_num] at h4
    linarith

/-- **Shattering lower bound for PAC learning: if a class $\mathcal H$ of binary classifiers on a
measurable space $X$ in which singletons are measurable shatters a set of size $2k$ with $k \ge 1$,
then for every learner $A$ that receives $m \le k$ labelled examples there is a probability law
$\mathcal D$ on $X \times \{0, 1\}$, realizable by $\mathcal H$, under which, with outer probability
at least $1/7$ over $m$ independent draws $S$, the error $L_{\mathcal D}(A(S))$ is at least $1/8$.**
Here $L_{\mathcal D}(h)$ is the probability under $\mathcal D$ that $h$ disagrees with the label.

Source: derived here, from the strict form (shattering_lower_bound_lt); in substance, S.
Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
Cambridge University Press (2014). -/
theorem shattering_lower_bound {H : ConceptClass X Bool} {k m : ℕ} (hk : 0 < k) (hmk : m ≤ k)
    {C : Finset X} (hC : C.card = 2 * k) (hsh : SetShatters H ↑C) (A : Learner X Bool m) :
    ∃ D : Measure (X × Bool), IsProbabilityMeasure D ∧ D ∈ realizableFamily H ∧
      1 / 7 ≤ (Measure.pi fun _ : Fin m ↦ D) {S | 1 / 8 ≤ error D (A S)} := by
  obtain ⟨D, hD, hreal, hlow⟩ := shattering_lower_bound_lt hk hmk hC hsh A
  exact ⟨D, hD, hreal, hlow.le.trans (measure_mono (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt))⟩

/-- **No learner with $m \le k$ examples is an $(\varepsilon, \delta) = (1/8, 1/7)$ PAC learner,
over the realizable laws, for a class $\mathcal H$ of binary classifiers that shatters a set of size
$2k$ with $k \ge 1$, on a measurable space in which singletons are measurable.** An
$(\varepsilon, \delta)$ PAC learner has, under every law of the family, error greater than the
optimal error plus $\varepsilon$ with outer probability at most $\delta$; the optimal error is $0$
on a realizable law.

Source: derived here, from the strict form of the shattering lower bound
(shattering_lower_bound_lt); in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding
Machine Learning: From Theory to Algorithms*, Cambridge University Press (2014). -/
theorem not_isPACLearnerFor_of_setShatters {H : ConceptClass X Bool} {k m : ℕ} (hk : 0 < k)
    (hmk : m ≤ k) {C : Finset X} (hC : C.card = 2 * k) (hsh : SetShatters H ↑C) :
    ¬ IsPACLearnerFor m ⟨1 / 8, by norm_num, by norm_num⟩ ⟨1 / 7, by norm_num, by norm_num⟩ H
      (realizableFamily H) := by
  rintro ⟨A, hA⟩
  obtain ⟨D, hD, hreal, hlow⟩ := shattering_lower_bound_lt hk hmk hC hsh A
  have hup := hA D hreal
  rw [optimalError_eq_zero_of_mem_realizableFamily hreal, zero_add] at hup
  refine absurd (hlow.trans_le (le_trans (le_of_eq ?_) hup)) ?_
  · congr 1
    ext S
    simp
  · simp

/-- **A class $\mathcal H$ of binary classifiers of infinite VC dimension, on a measurable space in
which singletons are measurable, is not PAC learnable over its realizable laws.**

Source: derived here, from the exclusion of $(1/8, 1/7)$ PAC learners
(not_isPACLearnerFor_of_setShatters); in substance, S. Shalev-Shwartz and S. Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press (2014). -/
theorem not_isPACLearnable_of_not_hasFiniteVCDim {H : ConceptClass X Bool}
    (hH : ¬ HasFiniteVCDim H) : ¬ IsPACLearnable H (realizableFamily H) := by
  intro hpac
  obtain ⟨m, hm⟩ := hpac ⟨1 / 8, by norm_num, by norm_num⟩ ⟨1 / 7, by norm_num, by norm_num⟩
  obtain ⟨C, hC, hsh⟩ := exists_card_eq_setShatters_of_not_hasFiniteVCDim hH (2 * (m + 1))
  exact not_isPACLearnerFor_of_setShatters (Nat.succ_pos m) (Nat.le_succ m) hC hsh hm

end Cslib.MachineLearning.PACLearning

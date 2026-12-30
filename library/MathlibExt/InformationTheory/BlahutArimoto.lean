/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange
public import MathlibExt.InformationTheory.MutualInformation
public import MathlibExt.Probability.ProbabilityMassFunction.SeparationDistance
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.InformationTheory.MeasurePinsker
import Mathlib.Topology.Order.Lattice

/-!
# Blahut–Arimoto capacity brackets for discrete channels

Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
§5.6, pp. 102–103, the capacity iteration and (5.29).
-/

@[expose] public noncomputable section

section
namespace InformationTheory.BlahutArimoto

open ProbabilityTheory MeasureTheory Real Finset
open MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange (expectation)
open MetaMathlibExt (pmfReal)
open scoped ENNReal

variable {X Y : Type*}

/-- **The masses of a probability mass function as real numbers.** For a probability mass function
$p$ on a set $X$ and a point $x \in X$, the real number $p(x)$. It is another name for
`MetaMathlibExt.pmfReal`.

Source: introduced here as notation. -/
abbrev mass (p : PMF X) (x : X) := pmfReal p x

private lemma mass_pos {p : PMF X} {x : X} (h : p x ≠ 0) : 0 < mass p x :=
  ENNReal.toReal_pos h (p.apply_ne_top x)

private abbrev joint (W : X → PMF Y) (p : PMF X) := p.bind fun x ↦ (W x).map (Prod.mk x)

private lemma joint_apply (W : X → PMF Y) (p : PMF X) (x : X) (y : Y) :
    joint W p (x, y) = p x * W x y := by
  classical
  rw [joint, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y] <;> simp +contextual [eq_comm]
  · intro x' hx'; simp [PMF.map_apply, Ne.symm hx']

variable [Fintype X]

private lemma mass_sum (p : PMF X) : ∑ x, mass p x = 1 := by
  have h : ∑ x, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), h, ENNReal.toReal_one]

/-- **The mean of a real function under a probability mass function.** For a probability mass
function $p$ on a finite set $X$ and a real function $f$ on $X$, the sum $\sum_x p(x) f(x)$. It is
another name for
`MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.expectation`.

Source: introduced here as notation. -/
abbrev avg (p : PMF X) (f : X → ℝ) := expectation p f

/-- **The cross term of two probability mass functions.** For probability mass functions $p$ and
$q$ on a finite set $X$, the sum $\sum_x p(x) \log q(x)$, with the natural logarithm and
$\log 0 = 0$.

Source: introduced here as notation. -/
def cross (p q : PMF X) := avg p (fun x ↦ log (mass q x))

private lemma avg_sub (p : PMF X) (f g : X → ℝ) :
    avg p (fun x ↦ f x - g x) = avg p f - avg p g := by
  simp [avg, expectation, mul_sub, sum_sub_distrib]

private lemma avg_const (p : PMF X) (c : ℝ) : avg p (fun _ ↦ c) = c := by
  rw [avg, expectation, ← sum_mul, mass_sum, one_mul]

private lemma mass_bind (p : PMF X) (W : X → PMF Y) (y : Y) :
    mass (p.bind W) y = ∑ x, mass p x * mass (W x) y := by
  simp only [mass, pmfReal, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦
    ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)), ENNReal.toReal_mul]

omit [Fintype X] in
private lemma row_ac (W : X → PMF Y) (p : PMF X) (hp : ∀ x, p x ≠ 0) (x : X) :
    ∀ y, (p.bind W) y = 0 → W x y = 0 := fun y hy ↦ by
  by_contra hw
  exact (show (p.bind W) y ≠ 0 from (p.mem_support_bind_iff W y).2 ⟨x, hp x, hw⟩) hy

variable [Fintype Y]

/-- **The mean of the means under the laws of a family is the mean under their mixture.** For a
probability mass function $p$ on a finite set $X$, probability mass functions $W_x$ on a finite set
$Y$ for $x \in X$, their mixture $q = \sum_x p(x) W_x$ and a real function $g$ on $Y$,
$\sum_x p(x) \sum_y W_x(y) g(y) = \sum_y q(y) g(y)$.

Source: derived here. -/
lemma avg_bind (p : PMF X) (W : X → PMF Y) (g : Y → ℝ) :
    avg p (fun x ↦ avg (W x) g) = avg (p.bind W) g := by
  simp only [avg, expectation, mass_bind, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

/-- **Information at an input law.** For a finite channel $W$ and input distribution $p$,
this is the mutual information in nats of the joint law $p(x)W(y\mid x)$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §5.6, (5.29). -/
def information (W : X → PMF Y) (p : PMF X) := mutualInfo (p.bind fun x ↦ (W x).map (Prod.mk x))

/-- **The information is the mean cross term of the laws minus the cross term of their mixture.**
For finite sets $X$ and $Y$, probability mass functions $W_x$ on $Y$ for $x \in X$ and a
probability mass function $p$ on $X$, with the mixture $q = \sum_x p(x) W_x$,
$$I(p) = \sum_x p(x) \sum_y W_x(y) \log W_x(y) - \sum_y q(y) \log q(y),$$
with the natural logarithm and $0 \log 0 = 0$: the entropy of the mixture minus the mean entropy
of the laws, in nats.

Source: derived here. -/
lemma information_eq (W : X → PMF Y) (p : PMF X) :
    information W p = avg p (fun x ↦ cross (W x) (W x)) - cross (p.bind W) (p.bind W) := by
  have hf : (joint W p).map Prod.fst = p := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (p.bind fun x ↦ (W x).map (Function.const Y x)) = p
    simp [PMF.bind_pure]
  have hs : (joint W p).map Prod.snd = p.bind W := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (p.bind fun x ↦ (W x).map id) = _
    simp only [PMF.map_id]
  have hj : (∑ z, negMulLog (mass (joint W p) z)) = (∑ x, negMulLog (mass p x)) +
      ∑ x, mass p x * ∑ y, negMulLog (mass (W x) y) := by
    rw [Fintype.sum_prod_type]
    simp_rw [mass, pmfReal, joint_apply, ENNReal.toReal_mul, negMulLog_mul, sum_add_distrib,
      ← sum_mul, ← mul_sum, mass_sum, one_mul]
  change mutualInfo (joint W p) = _
  rw [mutualInfo, finiteMutualInformation_eq, hf, hs]
  simp only [shannonEntropy, hj, add_div, sub_mul, add_mul,
    div_mul_cancel₀ _ (log_pos one_lt_two).ne']
  simp only [avg, expectation, cross, negMulLog_def, neg_mul, sum_neg_distrib, mul_neg]
  ring

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Channel row divergence.** At input distribution $p$, the score of row $x$ is the KL
divergence in nats from $W_x$ to the output law $Wp$, using zero for an infinite divergence.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §5.6, (5.29), for inputs of full support; the
value zero for an infinite divergence is this definition's convention. -/
def score (W : X → PMF Y) (p : PMF X) (x : X) :=
  (klDiv (W x).toMeasure (p.bind W).toMeasure).toReal

/-- **The relative entropy of two probability mass functions on a finite set, read as a real
number, is a difference of cross terms when the second charges every point that the first
charges.** For probability mass functions $u$ and $v$ on a finite set $X$ with measurable
singletons, such that $u(x) = 0$ whenever $v(x) = 0$, the relative entropy in nats of the induced
measures, read as a real number, is
$\sum_x u(x) \log u(x) - \sum_x u(x) \log v(x)$, with the natural logarithm and $\log 0 = 0$.

Source: derived here. -/
lemma kl_eq {u v : PMF X} (h : ∀ x, v x = 0 → u x = 0) :
    (klDiv u.toMeasure v.toMeasure).toReal = cross u u - cross u v := by
  rw [toReal_klDiv_toMeasure h]
  simp only [cross, avg, expectation, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : u x = 0
  · simp [hx, mass, pmfReal]
  · rw [log_div (mass_pos hx).ne' (mass_pos (mt (h x) hx)).ne', mul_sub]

section
omit [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma score_identity (W : X → PMF Y) (p u : PMF X) (hp : ∀ x, p x ≠ 0) :
    avg u (score W p) = information W u +
      (klDiv (u.bind W).toMeasure (p.bind W).toMeasure).toReal := by
  have h (y : Y) (hy : (p.bind W) y = 0) : (u.bind W) y = 0 := by
    simp [PMF.bind_apply, fun x ↦ row_ac W p hp x y hy]
  have hscore : score W p = fun x ↦ cross (W x) (W x) - cross (W x) (p.bind W) :=
    funext fun x ↦ kl_eq (row_ac W p hp x)
  rw [hscore, avg_sub, information_eq, kl_eq h]
  have hcross : avg u (fun x ↦ cross (W x) (p.bind W)) = cross (u.bind W) (p.bind W) :=
    avg_bind u W _
  rw [hcross]
  ring

/-- The average row score against a reference output is the candidate's information plus
its output divergence. -/
private lemma sum_score_eq (W : X → PMF Y) (p u : PMF X) (hp : ∀ x, p x ≠ 0) :
    ∑ x, (u x).toReal * score W p x = information W u +
      (klDiv (u.bind W).toMeasure (p.bind W).toMeasure).toReal := score_identity W p u hp

end

omit [Fintype X] [Fintype Y] [MeasurableSingletonClass Y] in
private lemma output_dpi [Finite X] (W : X → PMF Y) (u p : PMF X) (hp : ∀ x, p x ≠ 0) :
    (klDiv (u.bind W).toMeasure (p.bind W).toMeasure).toReal ≤
      (klDiv u.toMeasure p.toMeasure).toReal := by
  let _ := Fintype.ofFinite X
  let κ : Kernel X Y := ⟨fun x ↦ (W x).toMeasure, .of_discrete⟩
  let : IsMarkovKernel κ := ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (W x).toMeasure)⟩
  have hb (a : PMF X) : (a.bind W).toMeasure = κ ∘ₘ a.toMeasure := by
    ext s hs
    rw [PMF.toMeasure_bind_apply _ _ _ hs, tsum_fintype,
      Measure.bind_apply hs κ.measurable.aemeasurable,
      lintegral_fintype]
    exact sum_congr rfl fun x _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]; apply mul_comm
  rw [hb, hb]
  exact ENNReal.toReal_mono (klDiv_ne_top (toMeasure_absolutelyContinuous fun x hx ↦ (hp x hx).elim)
    Integrable.of_finite) (klDiv_comp_right_le _ _ κ)

private abbrev weight (W : X → PMF Y) (p : PMF X) (x : X) := mass p x * exp (score W p x)

section
omit [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

private lemma normalizer_pos (W : X → PMF Y) (p : PMF X) : 0 < ∑ x, weight W p x := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact sum_pos' (fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le)
    ⟨x, mem_univ _, mul_pos (mass_pos ((PMF.mem_support_iff _ _).mp hx)) (exp_pos _)⟩

/-- **Blahut–Arimoto input update.** For finite input and output alphabets, multiply each input
mass by the exponential of its row score, then normalize. On inputs with positive mass at every
symbol, these are the row KL divergences in nats.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §5.6, the capacity iteration immediately before
(5.29), which the source states as an alternation of two updates rather than in this
single-step form. -/
def step (W : X → PMF Y) (p : PMF X) : PMF X := PMF.ofFintype
  (fun x ↦ ENNReal.ofReal ((p x).toReal * exp (score W p x) /
      ∑ i, (p i).toReal * exp (score W p i))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le) (normalizer_pos W p).le),
      ← sum_div, div_self (normalizer_pos W p).ne', ENNReal.ofReal_one])

private lemma step_apply_real (W : X → PMF Y) (p : PMF X) (x : X) :
    ((step W p) x).toReal = (p x).toReal * exp (score W p x) /
      ∑ i, (p i).toReal * exp (score W p i) := by
  rw [step, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le) (normalizer_pos W p).le

private lemma step_full_support (W : X → PMF Y) (p : PMF X) (hp : ∀ x, p x ≠ 0) (x : X) :
    step W p x ≠ 0 := by
  apply (ENNReal.ofReal_pos.mpr _).ne'
  exact div_pos (mul_pos (mass_pos (hp x)) (exp_pos _)) (normalizer_pos W p)

end

omit [MeasurableSingletonClass Y] [Fintype Y] in
private lemma tilt_identity (W : X → PMF Y) (p u : PMF X) (hp : ∀ x, p x ≠ 0) :
    (klDiv u.toMeasure p.toMeasure).toReal - (klDiv u.toMeasure (step W p).toMeasure).toReal =
      avg u (score W p) - log (∑ x, weight W p x) := by
  have h (x : X) : log (mass (step W p) x) - log (mass p x) =
      score W p x - log (∑ i, weight W p i) := by
    rw [mass, pmfReal, step_apply_real, log_div (mul_pos (mass_pos (hp x)) (exp_pos _)).ne'
      (normalizer_pos W p).ne', log_mul (mass_pos (hp x)).ne' (exp_pos _).ne', log_exp]; ring
  rw [kl_eq (fun x hx ↦ (hp x hx).elim), kl_eq (fun x hx ↦ (step_full_support W p hp x hx).elim)]
  calc
    _ = cross u (step W p) - cross u p := by ring
    _ = avg u (fun x ↦ log (mass (step W p) x) - log (mass p x)) := (avg_sub ..).symm
    _ = _ := by simp_rw [h]; rw [avg_sub, avg_const]

/-- The gap to any candidate input telescopes against the decrease of its input KL. -/
private theorem telescoping (W : X → PMF Y) (p u : PMF X) (hp : ∀ x, p x ≠ 0) :
    information W u - information W (step W p) ≤
      (klDiv u.toMeasure p.toMeasure).toReal - (klDiv u.toMeasure (step W p).toMeasure).toReal := by
  have h₁ := tilt_identity W p (step W p) hp
  rw [klDiv_self, ENNReal.toReal_zero, sub_zero, score_identity W p _ hp] at h₁
  have h₂ := output_dpi W (step W p) p hp
  rw [tilt_identity W p u hp, score_identity W p u hp]
  linarith [ENNReal.toReal_nonneg (a := klDiv (u.bind W).toMeasure (p.bind W).toMeasure)]

/-- The next input has at least as much mutual information as the current input. -/
private theorem information_le_step (W : X → PMF Y) (p : PMF X) (hp : ∀ x, p x ≠ 0) :
    information W p ≤ information W (step W p) := by
  have h := telescoping W p p hp
  rw [klDiv_self, ENNReal.toReal_zero] at h
  linarith [ENNReal.toReal_nonneg (a := klDiv p.toMeasure (step W p).toMeasure)]

end InformationTheory.BlahutArimoto

end

section
namespace InformationTheory.BlahutArimoto
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Finite channel capacity.** The single-letter capacity in nats is the supremum of
input–output mutual information over input distributions.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §5.6, (5.29). -/
def capacity (W : X → PMF Y) : ℝ := ⨆ u : PMF X, information W u

/-- **The information is at most the logarithm of the number of outputs.** For finite sets $X$ and
$Y$, probability mass functions $W_x$ on $Y$ for $x \in X$ and a probability mass function $p$ on
$X$, the information satisfies $I(p) \le \log |Y|$, with the natural logarithm.

Source: derived here. -/
lemma info_bound (W : X → PMF Y) (p : PMF X) : information W p ≤ log (Fintype.card Y) := by
  let J := p.bind fun x ↦ (W x).map (Prod.mk x)
  change finiteMutualInformation J * log 2 ≤ _
  rw [finiteMutualInformation_eq_sub_finiteConditionalEntropy]
  have h := shannonEntropy_le_logb_card (J.map Prod.snd)
  have h' := finiteConditionalEntropy_nonneg J
  rw [logb] at h
  exact (le_div_iff₀ (log_pos one_lt_two)).mp (by linarith)

/-- **The information is at most the capacity.** For finite sets $X$ and $Y$, probability mass
functions $W_x$ on $Y$ for $x \in X$ and a probability mass function $p$ on $X$, the information
satisfies $I(p) \le C$, where $C = \sup_u I(u)$ is the capacity, the supremum over the probability
mass functions $u$ on $X$.

Source: derived here. -/
lemma information_le_capacity (W : X → PMF Y) (p : PMF X) : information W p ≤ capacity W :=
  le_ciSup ⟨_, Set.forall_mem_range.mpr (info_bound W)⟩ p

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable (W : X → PMF Y) (p₀ : PMF X) (h₀ : ∀ x, p₀ x ≠ 0)

/-- **Blahut–Arimoto input iterates.** For finite input and output alphabets, start with the
supplied input law at time zero and apply the normalized exponential update once at each
subsequent time.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §5.6, the capacity iteration. -/
def iterate : ℕ → PMF X
  | 0 => p₀
  | n + 1 => step W (iterate n)

local notation "P" => iterate W p₀

omit [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
include h₀ in
private lemma iterate_full_support (n : ℕ) : ∀ x, P n x ≠ 0 := by
  induction n with | zero => exact h₀ | succ n ih => exact step_full_support W _ ih

include h₀ in
private lemma monotone_information : Monotone fun n ↦ information W (P n) :=
  monotone_nat_of_le_succ fun n ↦ information_le_step W _ (iterate_full_support W p₀ h₀ n)

include h₀ in
/-- The gap to any candidate at step `n` is at most its initial KL divided by `n`, for `n>0`. -/
private lemma gap_mul_le_kl (u : PMF X) (n : ℕ) :
    n * (information W u - information W (P n)) ≤ (klDiv u.toMeasure p₀.toMeasure).toReal := by
  let K (j : ℕ) := (klDiv u.toMeasure (P j).toMeasure).toReal
  suffices h : (n : ℝ) * (information W u - information W (P n)) ≤ K 0 - K n by
    exact h.trans (sub_le_self _ ENNReal.toReal_nonneg)
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : information W u - information W (P (n + 1)) ≤ K n - K (n + 1) :=
      telescoping W _ u (iterate_full_support W p₀ h₀ n)
    have hm := monotone_information W p₀ h₀ (Nat.le_succ n)
    rw [Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]

include h₀ in
-- Telescope against each fixed candidate, then take the supremum.
private theorem tendsto_information :
    Tendsto (fun n ↦ information W (P n)) atTop (𝓝 (capacity W)) := by
  let L := ⨆ n, information W (P n)
  have hb : BddAbove (Set.range fun n ↦ information W (P n)) :=
    ⟨_, Set.forall_mem_range.mpr (fun n ↦ information_le_capacity W (P n))⟩
  have hL : L = capacity W := by
    let : Nonempty (PMF X) := ⟨p₀⟩
    refine le_antisymm (ciSup_le fun n ↦ information_le_capacity W (P n)) (ciSup_le fun u ↦ ?_)
    by_contra! h
    obtain ⟨n, hn⟩ :=
      exists_nat_gt ((klDiv u.toMeasure p₀.toMeasure).toReal / (information W u - L))
    have hpos := sub_pos.mpr h
    have hI : information W (P n) ≤ L := le_ciSup hb n
    nlinarith [(div_lt_iff₀ hpos).mp hn, gap_mul_le_kl W p₀ h₀ u n,
      mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg (α := ℝ) n)]
  rw [← hL]; exact tendsto_atTop_ciSup (monotone_information W p₀ h₀) hb

/-- The normalizing constant in the exponential update. -/
private def normalizer (p : PMF X) := ∑ x, (p x).toReal * exp (score W p x)

include h₀ in
private lemma log_normalizer_bounds : information W p₀ ≤ log (normalizer W p₀) ∧
    log (normalizer W p₀) ≤ information W (step W p₀) := by
  have hz : 0 < normalizer W p₀ := by
    obtain ⟨x, hx⟩ := p₀.support_nonempty
    exact sum_pos' (fun i _ ↦ by positivity) ⟨x, mem_univ _, mul_pos
      (ENNReal.toReal_pos (h₀ x) (p₀.apply_ne_top x)) (exp_pos _)⟩
  have hr (x : X) : log ((p₀ x).toReal / ((step W p₀) x).toReal) =
      log (normalizer W p₀) - score W p₀ x := by
    have hx := ENNReal.toReal_pos (h₀ x) (p₀.apply_ne_top x)
    rw [step_apply_real]; change log (_ / (_ * _ / normalizer W p₀)) = _
    rw [log_div hx.ne' (div_pos (mul_pos hx (exp_pos _)) hz).ne',
      log_div (mul_pos hx (exp_pos _)).ne' hz.ne', log_mul hx.ne' (exp_pos _).ne', log_exp]; ring
  have hm := mass_sum p₀
  have h := toReal_klDiv_toMeasure (p := p₀) (q := step W p₀)
    (fun x hx ↦ (step_full_support W p₀ h₀ x hx).elim)
  simp only [hr, mul_sub, sum_sub_distrib, ← sum_mul, hm, one_mul, sum_score_eq W p₀ p₀ h₀,
    klDiv_self, ENNReal.toReal_zero, add_zero] at h
  have ht := telescoping W p₀ p₀ h₀
  rw [klDiv_self, ENNReal.toReal_zero] at ht
  constructor <;> linarith [ENNReal.toReal_nonneg (a := klDiv p₀.toMeasure (step W p₀).toMeasure)]

include h₀ in
private theorem tendsto_log_normalizer :
    Tendsto (fun n ↦ log (normalizer W (P n))) atTop (𝓝 (capacity W)) := by
  have hb n := log_normalizer_bounds W (P n) (iterate_full_support W p₀ h₀ n)
  have ht := tendsto_information W p₀ h₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht (ht.comp (tendsto_add_atTop_nat 1))
    (fun n ↦ (hb n).1) (fun n ↦ (hb n).2)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
include h₀ in
private lemma capacity_le_max_score [Nonempty X] :
    capacity W ≤ univ.sup' univ_nonempty (score W p₀) := by
  let : Nonempty (PMF X) := ⟨p₀⟩
  apply ciSup_le; intro u
  let M := univ.sup' univ_nonempty (score W p₀)
  have h : ∑ i, (u i).toReal * score W p₀ i ≤ ∑ i, (u i).toReal * M :=
    sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_sup' (score W p₀) (mem_univ i))
      ENNReal.toReal_nonneg
  rw [← sum_mul, mass_sum, one_mul, sum_score_eq W p₀ u h₀] at h
  change information W u ≤ M
  linarith [ENNReal.toReal_nonneg (a := klDiv (u.bind W).toMeasure (p₀.bind W).toMeasure)]

end InformationTheory.BlahutArimoto

end

section
namespace InformationTheory

open Filter Finset Real
open scoped Topology

/-- Pointwise convergence of output masses implies convergence of a finite row's divergence
in nats, provided the limiting output has nonzero mass wherever the row does. No condition
is needed on output symbols outside the support of the row. -/
private theorem tendsto_row_divergence_of_support {Y : Type*} [Fintype Y]
    (w : Y → ℝ) {q : ℕ → Y → ℝ} {q' : Y → ℝ}
    (hq : ∀ y, Tendsto (fun n ↦ q n y) atTop (𝓝 (q' y)))
    (hs : ∀ y, w y ≠ 0 → q' y ≠ 0) :
    Tendsto (fun n ↦ ∑ y, w y * log (w y / q n y)) atTop
      (𝓝 (∑ y, w y * log (w y / q' y))) := by
  apply tendsto_finsetSum
  intro y _
  by_cases hy : w y = 0
  · simp [hy]
  · exact tendsto_const_nhds.mul ((tendsto_const_nhds.div (hq y) (hs y hy)).log
      (div_ne_zero hy (hs y hy)))

/-- A bounded-above sequence cannot have increments tending to a strictly positive limit. -/
private lemma increment_limit_nonpos {u : ℕ → ℝ} {B l : ℝ} (hu : ∀ n, u n ≤ B)
    (h : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 l)) : l ≤ 0 := by
  by_contra! hl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_const_lt (half_lt_self hl))
  have hsum (k : ℕ) : u N + k * (l / 2) ≤ u (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hN (N + k) (Nat.le_add_right _ _)
      rw [Nat.cast_succ, Nat.add_succ]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((B - u N) / (l / 2))
  linarith [hsum k, hu (N + k), (div_lt_iff₀ (half_pos hl)).mp hk]

/-- Under the exponential update with full-support input masses, a row divergence cannot
converge above the limit of the log normalizer. -/
private theorem row_limit_le_of_exp_update {p d Z : ℕ → ℝ} {d' C : ℝ}
    (hp : ∀ n, 0 < p n) (hp₁ : ∀ n, p n ≤ 1)
    (hstep : ∀ n, p (n + 1) = p n * exp (d n) / Z n)
    (hd : Tendsto d atTop (𝓝 d')) (hZ : Tendsto (fun n ↦ log (Z n)) atTop (𝓝 C)) :
    d' ≤ C := by
  apply sub_nonpos.mp
  apply increment_limit_nonpos (u := fun n ↦ log (p n)) (B := 0)
    (fun n ↦ log_nonpos (hp n).le (hp₁ n))
  refine (hd.sub hZ).congr fun n ↦ ?_
  have hz : Z n ≠ 0 := by
    intro hz
    have h := hstep n
    simp [hz, (hp (n + 1)).ne'] at h
  rw [hstep n, log_div (mul_pos (hp n) (exp_pos _)).ne' hz,
    log_mul (hp n).ne' (exp_pos _).ne', log_exp]
  ring

/-- **Convergence of the upper certificate** from the row limits, the convergence of
`log Z` and a convergent lower estimate `I` beneath the row maximum. -/
private theorem tendsto_max_row_of_exp_update {X : Type*} [Fintype X] [Nonempty X]
    {p d : ℕ → X → ℝ} {d' : X → ℝ} {I Z : ℕ → ℝ} {C : ℝ}
    (hp : ∀ n x, 0 < p n x) (hp₁ : ∀ n x, p n x ≤ 1)
    (hstep : ∀ n x, p (n + 1) x = p n x * exp (d n x) / Z n)
    (hd : ∀ x, Tendsto (fun n ↦ d n x) atTop (𝓝 (d' x)))
    (hZ : Tendsto (fun n ↦ log (Z n)) atTop (𝓝 C))
    (hI : Tendsto I atTop (𝓝 C)) (hle : ∀ n, I n ≤ univ.sup' univ_nonempty (d n)) :
    Tendsto (fun n ↦ univ.sup' univ_nonempty (d n)) atTop (𝓝 C) := by
  have hm : Tendsto (fun n ↦ univ.sup' univ_nonempty (d n)) atTop
      (𝓝 (univ.sup' univ_nonempty d')) :=
    Tendsto.finset_sup'_nhds_apply univ_nonempty (fun x _ ↦ hd x)
  have hub : univ.sup' univ_nonempty d' ≤ C := univ.sup'_le _ _ fun x _ ↦
    row_limit_le_of_exp_update (fun n ↦ hp n x) (fun n ↦ hp₁ n x) (fun n ↦ hstep n x) (hd x) hZ
  rwa [le_antisymm hub (le_of_tendsto_of_tendsto' hI hm hle)] at hm

end InformationTheory

end

section
namespace InformationTheory.BlahutArimoto
open Real Filter Finset MeasureTheory
open scoped ENNReal Topology
open MathlibExt.InformationTheory.MeasurePinsker

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
private lemma tendsto_bind_mass [Finite X] {p : ℕ → PMF X} {u : PMF X}
    (h : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (u x))) (W : X → PMF Y) (y : Y) :
    Tendsto (fun n ↦ (p n |>.bind W) y) atTop (𝓝 ((u.bind W) y)) := by
  let _ := Fintype.ofFinite X
  simp_rw [PMF.bind_apply, tsum_fintype]
  exact tendsto_finsetSum _ fun x _ ↦ ENNReal.Tendsto.mul_const (h x) (.inr ((W x).apply_ne_top y))

private lemma tendsto_entropy {p : ℕ → PMF X} {u : PMF X}
    (h : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (u x))) :
    Tendsto (fun n ↦ shannonEntropy (p n)) atTop (𝓝 (shannonEntropy u)) := by
  exact (tendsto_finsetSum _ fun x _ ↦ continuous_negMulLog.continuousAt.tendsto.comp
    ((ENNReal.tendsto_toReal (u.apply_ne_top x)).comp (h x))).div_const _

private lemma tendsto_information_mass (W : X → PMF Y) {p : ℕ → PMF X} {u : PMF X}
    (h : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (u x))) :
    Tendsto (fun n ↦ information W (p n)) atTop (𝓝 (information W u)) := by
  let J (a : PMF X) := a.bind fun x ↦ (W x).map (Prod.mk x)
  have hj := tendsto_bind_mass h (fun x ↦ (W x).map (Prod.mk x))
  have hm (f : X × Y → X) := tendsto_bind_mass hj (fun z ↦ PMF.pure (f z))
  have hk (f : X × Y → Y) := tendsto_bind_mass hj (fun z ↦ PMF.pure (f z))
  change Tendsto (fun n ↦ mutualInfo (J (p n))) _ (𝓝 (mutualInfo (J u)))
  simp_rw [mutualInfo, finiteMutualInformation_eq]
  exact (((tendsto_entropy (hm Prod.fst)).add (tendsto_entropy (hk Prod.snd))).sub
    (tendsto_entropy hj)).mul_const _

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- An information-maximizing BA trajectory converges even in its input coordinates. A cluster
point attains capacity, and telescoping makes its reverse KL to the iterates nonincreasing. -/
private theorem exists_input_limit_of_step (W : X → PMF Y) (p : ℕ → PMF X) {C : ℝ}
    (hp : ∀ n x, p n x ≠ 0) (hs : ∀ n, p (n + 1) = step W (p n))
    (hI : Tendsto (fun n ↦ information W (p n)) atTop (𝓝 C))
    (hC : ∀ n, information W (p n) ≤ C) :
    ∃ u : PMF X, information W u = C ∧ ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (u x)) := by
  obtain ⟨v, k, hk, hv⟩ := CompactSpace.tendsto_subseq (fun n x ↦ p n x)
  have hv' := tendsto_pi_nhds.mp hv
  have hv₁ : ∑ x, v x = 1 := by
    apply tendsto_nhds_unique (tendsto_finsetSum univ fun x _ ↦ hv' x)
    exact tendsto_const_nhds.congr fun j ↦ by
      change 1 = ∑ x, p (k j) x
      simpa only [tsum_fintype] using (p (k j)).tsum_coe.symm
  let u := PMF.ofFintype v hv₁
  have hu (x) : Tendsto (fun j ↦ p (k j) x) atTop (𝓝 (u x)) := hv' x
  have hopt := tendsto_nhds_unique (tendsto_information_mass W hu) (hI.comp hk.tendsto_atTop)
  let D n := klDiv u.toMeasure (p n).toMeasure
  have hfin n : D n ≠ ⊤ := klDiv_ne_top (toMeasure_absolutelyContinuous fun x hx ↦ (hp n x hx).elim)
    Integrable.of_finite
  have hdec : Antitone fun n ↦ (D n).toReal := by
    apply antitone_nat_of_succ_le; intro n
    have h := telescoping W (p n) u (hp n)
    rw [← hs, hopt] at h
    dsimp [D]; linarith [hC (n + 1)]
  have hD : Tendsto (fun n ↦ (D n).toReal) atTop (𝓝 0) := by
    apply (tendsto_iff_tendsto_subseq_of_antitone hdec hk.tendsto_atTop).mpr
    simp only [Function.comp_def, D, toReal_klDiv_toMeasure (fun x hx ↦ (hp _ x hx).elim)]
    have h := tendsto_row_divergence_of_support (fun x ↦ (u x).toReal)
      (fun x ↦ (ENNReal.tendsto_toReal (u.apply_ne_top x)).comp (hu x)) (fun _ ↦ id)
    simpa [div_self, apply_ite] using h
  refine ⟨u, hopt, fun x ↦ ?_⟩
  have hlim : Tendsto (fun n ↦ dist ((p n x).toReal) ((u x).toReal)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa only [zero_div, sqrt_zero] using (hD.div_const 2).sqrt)
    rw [dist_comm, Real.dist_eq]
    calc _ = |u.toMeasure.real {x} - (p n).toMeasure.real {x}| := by simp [toMeasure_real_singleton]
         _ ≤ _ := (abs_sub_le_totalVariationDist (measurableSet_singleton x)).trans
                    (totalVariationDist_le_sqrt_klDiv (hfin n))
  simpa only [Function.comp_def, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_iff_dist_tendsto_zero.mpr hlim)

private lemma bind_ne_zero_of_mem {A B : Type*} {p : PMF A} {W : A → PMF B} {x y}
    (hx : p x ≠ 0) (hy : W x y ≠ 0) : (p.bind W) y ≠ 0 :=
  (p.mem_support_bind_iff W y).2 ⟨x, hx, hy⟩

/-- A single missing output forces row divergence to grow: the other cross-entropy
terms are nonnegative, since each reference mass is at most one. -/
private lemma cross_atom_le {r q : PMF Y} (hac : ∀ z, q z = 0 → r z = 0) (y : Y) :
    ∑ z, (r z).toReal * log (r z).toReal - (r y).toReal * log (q y).toReal ≤
      (klDiv r.toMeasure q.toMeasure).toReal := by
  rw [toReal_klDiv_toMeasure hac]
  have he z : (r z).toReal * log ((r z).toReal / (q z).toReal) =
      (r z).toReal * log (r z).toReal + (r z).toReal * (-log (q z).toReal) := by
    by_cases h : r z = 0
    · simp [h]
    · rw [log_div (ENNReal.toReal_pos h (r.apply_ne_top z)).ne'
          (ENNReal.toReal_pos (mt (hac z) h) (q.apply_ne_top z)).ne']; ring
  simp_rw [he, sum_add_distrib, sub_eq_add_neg, ← mul_neg]; gcongr
  have hq z : (q z).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one z)
  exact single_le_sum (fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (neg_nonneg.mpr (log_nonpos ENNReal.toReal_nonneg (hq z)))) (mem_univ y)

omit [Fintype Y] in
/-- The BA output law converges, and the limiting output charges every active symbol,
without a positivity assumption on the channel rows. -/
private theorem exists_output_limit [Finite Y] (W : X → PMF Y) (p₀ : PMF X) (h₀ : ∀ x, p₀ x ≠ 0) :
    ∃ Q : PMF Y, (∀ y, Tendsto (fun n ↦ (((iterate W p₀ n).bind W) y).toReal) atTop
      (𝓝 (Q y).toReal)) ∧ ∀ x y, W x y ≠ 0 → Q y ≠ 0 := by
  let _ := Fintype.ofFinite Y
  let p := iterate W p₀
  have hp := iterate_full_support W p₀ h₀
  obtain ⟨u, _, hu⟩ := exists_input_limit_of_step W p hp (fun _ ↦ rfl)
    (tendsto_information W p₀ h₀) (fun n ↦ information_le_capacity W (p n))
  let q (n : ℕ) := (p n).bind W
  have hq y := (ENNReal.tendsto_toReal ((u.bind W).apply_ne_top y)).comp (tendsto_bind_mass hu W y)
  refine ⟨u.bind W, hq, fun x y hw hz ↦ ?_⟩
  have hux : u x = 0 := by_contra fun h ↦ bind_ne_zero_of_mem h hw hz
  have hac n z : q n z = 0 → W x z = 0 := fun h ↦
    by_contra fun h' ↦ bind_ne_zero_of_mem (hp n x) h' h
  have hpos n := ENNReal.toReal_pos (mt (hac n y) hw) ((q n).apply_ne_top y)
  have hlog : Tendsto (fun n ↦ log (q n y).toReal) atTop atBot := by
    apply tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hpos⟩)
    have h : Tendsto (fun n ↦ (q n y).toReal) atTop (𝓝 (((u.bind W) y).toReal)) := hq y
    rwa [hz, ENNReal.toReal_zero] at h
  have hw' := ENNReal.toReal_pos hw ((W x).apply_ne_top y)
  let S := ∑ z, (W x z).toReal * log (W x z).toReal
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hlog.eventually_le_atBot ((S - capacity W) / (W x y).toReal))
  have hinc (n) (hn : N ≤ n) : (p n x).toReal ≤ (p (n + 1) x).toReal := by
    have hsc : capacity W ≤ score W (p n) x := by
      have h := cross_atom_le (hac n) y
      change S - _ ≤ score W (p n) x at h
      linarith [(le_div_iff₀ hw').mp (hN n hn), mul_comm (log (q n y).toReal) (W x y).toReal]
    have hzpos : 0 < normalizer W (p n) := sum_pos' (fun i _ ↦ by positivity)
      ⟨x, mem_univ _, mul_pos (ENNReal.toReal_pos (hp n x) ((p n).apply_ne_top x)) (exp_pos _)⟩
    have hZ := (log_normalizer_bounds W (p n) (hp n)).2.trans (information_le_capacity W _)
    change _ ≤ ((step W (p n)) x).toReal
    rw [step_apply_real]; apply (le_div_iff₀ hzpos).mpr
    exact mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hzpos).mp (hZ.trans hsc))
      ENNReal.toReal_nonneg
  have hlow : ∀ᶠ n in atTop, (p N x).toReal ≤ (p n x).toReal := by
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (hinc n hn)
  have h := ge_of_tendsto ((ENNReal.tendsto_toReal (u.apply_ne_top x)).comp (hu x)) hlow
  rw [hux, ENNReal.toReal_zero] at h
  exact (ENNReal.toReal_pos (hp N x) ((p N).apply_ne_top x)).not_ge h

end InformationTheory.BlahutArimoto

end

section
namespace InformationTheory.BlahutArimoto
open Filter Finset Real MeasureTheory
open scoped Topology

/-- **Convergence of the Blahut–Arimoto capacity bounds.** For a finite discrete channel, start
from an input distribution positive at every symbol. At each iterate the mutual information
is a lower bound for capacity and the maximum row divergence against the current output law
is an upper bound, all in nats. The lower bounds are nondecreasing and both bounds converge
to capacity.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §5.6, (5.29) and the sentence after it, which
states the convergence and refers to the source's reference [113]; the full-support
hypothesis is this statement's. -/
theorem capacity_brackets_converge {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : X → PMF Y) (p₀ : PMF X) (h₀ : ∀ x, p₀ x ≠ 0) :
    let P := iterate W p₀
    let I := fun n ↦ information W (P n)
    let U := fun n ↦ univ.sup' univ_nonempty (score W (P n))
    (∀ n, I n ≤ capacity W ∧ capacity W ≤ U n) ∧ Monotone I ∧
      Tendsto I atTop (𝓝 (capacity W)) ∧ Tendsto U atTop (𝓝 (capacity W)) := by
  let P := iterate W p₀
  have hp := iterate_full_support W p₀ h₀
  have hI := tendsto_information W p₀ h₀
  have hb n := And.intro (information_le_capacity W (P n)) (capacity_le_max_score W (P n) (hp n))
  refine ⟨hb, monotone_information W p₀ h₀, hI, ?_⟩
  obtain ⟨Q, hQ, hsup⟩ := exists_output_limit W p₀ h₀
  refine tendsto_max_row_of_exp_update (p := fun n x ↦ (P n x).toReal)
    (d := fun n ↦ score W (P n))
    (d' := fun x ↦ ∑ y, (W x y).toReal * log ((W x y).toReal / (Q y).toReal))
    (fun n x ↦ ENNReal.toReal_pos (hp n x) ((P n).apply_ne_top x))
    (fun n x ↦ by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((P n).coe_le_one x))
    (fun n x ↦ step_apply_real W (P n) x) ?_ (tendsto_log_normalizer W p₀ h₀) hI
    (fun n ↦ (hb n).1.trans (hb n).2)
  intro x
  have hac n y : (P n |>.bind W) y = 0 → W x y = 0 := fun hy ↦ by_contra fun hw ↦
    (show (P n |>.bind W) y ≠ 0 from ((P n).mem_support_bind_iff W y).2 ⟨x, hp n x, hw⟩) hy
  simp_rw [score, toReal_klDiv_toMeasure (hac _)]
  exact tendsto_row_divergence_of_support _ hQ fun y hw ↦
    (ENNReal.toReal_pos (hsup x y (fun h ↦ hw (by simp [h]))) (Q.apply_ne_top y)).ne'

end InformationTheory.BlahutArimoto

end

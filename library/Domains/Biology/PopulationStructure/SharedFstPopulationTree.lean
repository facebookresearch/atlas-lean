/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Kernel.PathMoments
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared and non-shared coancestry on a population tree

Only the subtree spanned by the root and two sampled populations matters. Write its paths
as a common trunk followed by two private tails; each list is ordered away from the root.
An edge carries a transition law depending only on the current parent frequency, even when the
whole ancestral history is known. This is the factorization used in the supplemental proof;
regression and variance conditional on the parent alone do not assert it.

At a frequency `x` a reference allele is Bernoulli with mean `x`. For two draws independent
conditional on their frequencies `x,y`, the probability of two reference alleles is `x*y`.
At equal marginal means `p` and joint reference mass `j`, the mismatch probability is `2*(p-j)`.
When `0 < p < 1`, the Pearson correlation of the indicators is `(j-p²)/(p*(1-p))`.
Within one population the conditional mismatch probability is `2*x*(1-x)`.

Mary-Huard and Balding, *Fast and accurate joint inference of coancestry parameters for
populations and/or individuals*, PLoS Genetics 19 (2023), e1010054, Theorem 1 and S1 Text.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel
open scoped ProbabilityTheory unitInterval BigOperators

namespace PopulationTree

local notation "freq" => (Subtype.val : I → ℝ)
local notation "het" => (fun x : I ↦ (x : ℝ) * (1 - (x : ℝ)))

/-- A branch has drift in `[0,1]` and a Markov transition on frequencies in `[0,1]`:
from parent `x` the conditional mean is `x` and the variance is `drift*x*(1-x)`.
Using this same kernel after any history reaching `x` is the branch Markov hypothesis.

Sources: Mary-Huard and Balding (2023), Eq. (8) and S1, Lemma 1,
https://doi.org/10.1371/journal.pgen.1010054. -/
structure DriftBranch where
  /-- The fraction of parental Bernoulli variance contributed by this edge, in `[0,1]`.

Sources: Mary-Huard and Balding (2023), Eq. (8), doi:10.1371/journal.pgen.1010054. -/
  drift : I
  /-- The transition sends the parent frequency to the law of the child frequency.

Sources: Mary-Huard and Balding (2023), S1, Lemma 1, doi:10.1371/journal.pgen.1010054.s001. -/
  transition : Kernel I I
  /-- At every parent frequency the outgoing law has mass one.

Sources: Mary-Huard and Balding (2023), S1, Lemma 1, doi:10.1371/journal.pgen.1010054.s001. -/
  markov : IsMarkovKernel transition
  /-- At every parent frequency `x`, the expected child frequency is `x`.

Sources: Mary-Huard and Balding (2023), Eq. (8), doi:10.1371/journal.pgen.1010054. -/
  mean : ∀ x, (∫ y, freq y ∂transition x) = freq x
  /-- At every parent frequency `x`, the child variance is `drift*x*(1-x)`.

Sources: Mary-Huard and Balding (2023), Eq. (8), doi:10.1371/journal.pgen.1010054. -/
  var_eq : ∀ x, variance freq (transition x) = (drift : ℝ) * het x

attribute [instance] DriftBranch.markov

local notation "law" => pathKernel DriftBranch.transition

/-- For a finite list of branches, the surviving fraction is the product of `1-drift`
over its edges, with empty product one.

Sources: Mary-Huard and Balding (2023), Eqs. (12)–(13), doi:10.1371/journal.pgen.1010054. -/
noncomputable def survival (path : List DriftBranch) : ℝ :=
  (path.map fun b ↦ 1 - (b.drift : ℝ)).prod

private theorem freqLp (μ : Measure I) [IsFiniteMeasure μ] : MemLp freq 2 μ :=
  memLp_of_bounded (.of_forall fun x : I ↦ x.property) measurable_subtype_coe.aestronglyMeasurable 2

private theorem integral_het (μ : Measure I) [IsProbabilityMeasure μ] :
    (∫ x, het x ∂μ) = (∫ x, freq x ∂μ) - (∫ x, freq x ∂μ) ^ 2 - variance freq μ := by
  have h := freqLp μ
  rw [show het = (fun x : I ↦ freq x - freq x ^ 2) from funext fun x ↦ by ring,
    integral_sub (h.integrable one_le_two) h.integrable_sq, variance_eq_sub h]
  simp only [Pi.pow_apply]
  ring

/-- Along any finite Markov path from frequency `p ∈ [0,1]`, each edge preserving its input
mean and contributing variance `drift*x*(1-x)`, the mean stays `p`, the expected `x*(1-x)`
is its ancestral value times survival, and the variance is the complementary fraction.
The statements include monomorphic starting frequencies and complete drift.

Sources: Mary-Huard and Balding (2023), S1, Lemma 1, doi:10.1371/journal.pgen.1010054.s001. -/
theorem path_moments (path : List DriftBranch) (p : I) :
    (∫ y, freq y ∂law path p) = freq p ∧
    (∫ y, het y ∂law path p) = survival path * het p ∧
    variance freq (law path p) = (1 - survival path) * het p := by
  have hmean : (∫ y, freq y ∂law path p) = freq p := by
    simpa using integral_pathKernel_of_eigen DriftBranch.transition (fun _ ↦ 1) freq
      measurable_subtype_coe (fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg x.2.1] using x.2.2)
      (fun b x ↦ by simpa using b.mean x) path p
  have hhet := integral_pathKernel_of_eigen DriftBranch.transition
    (fun b ↦ 1 - (b.drift : ℝ)) het (by fun_prop) (C := 1) (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2))]
      exact (mul_le_of_le_one_right x.2.1 (sub_le_self 1 x.2.1)).trans x.2.2)
    (fun b x ↦ by rw [integral_het, b.mean, b.var_eq]; ring) path p
  change (∫ y, het y ∂law path p) = survival path * het p at hhet
  refine ⟨hmean, hhet, ?_⟩
  rw [integral_het, hmean] at hhet
  linarith only [hhet]

/-- Given allele frequencies `x,y ∈ [0,1]`, sample two independent Boolean reference
indicators. The probability of two reference alleles is `x*y`, and the probability of
unequal alleles is `x*(1-y)+y*(1-x)`, including when either frequency is zero or one.

Sources: Mary-Huard and Balding (2023), allele sampling in Eqs. (2)–(3) and S1,
doi:10.1371/journal.pgen.1010054. -/
theorem allele_draw_probabilities (x y : I) :
    let draw := fun (g : Bool → Bool → ℝ) ↦ ∫ a, ∫ b, g a b
      ∂bernoulliMeasure true false y ∂bernoulliMeasure true false x
    draw (fun a b ↦ if a && b then 1 else 0) = freq x * freq y ∧
    draw (fun a b ↦ if a = b then 0 else 1) = freq x * (1 - freq y) + freq y * (1 - freq x) := by
  simp [integral_bernoulliMeasure, smul_eq_mul, mul_comm]

/-- Given a trunk `trunk` and a kernel `J` of the two tip frequencies conditional on their
common ancestor, average `x*y` first over `J` and then over the ancestral frequency.
This is the joint reference mass of independent Bernoulli draws given the two frequencies
when `J` is a probability kernel.

Sources: Mary-Huard and Balding (2023), Eq. (2) and S1, proof of (12),
doi:10.1371/journal.pgen.1010054. -/
noncomputable def jointReference (trunk : List DriftBranch) (J : Kernel I (I × I)) (p : I) : ℝ :=
  ∫ m, ∫ z, freq z.1 * freq z.2 ∂J m ∂law trunk p

/-- Under a trunk transition and a conditional joint law of the tip frequencies, average
`x*(1-y)+y*(1-x)` over the tips and then the common ancestor. For a probability kernel
this is the mismatch probability of independent Bernoulli draws given the frequencies.

Sources: Mary-Huard and Balding (2023), Eq. (3) and S1, proof of (13),
doi:10.1371/journal.pgen.1010054. -/
noncomputable def betweenMismatch (s : List DriftBranch) (J : Kernel I (I × I)) (p : I) : ℝ :=
  ∫ m, ∫ z, freq z.1 * (1 - freq z.2) + freq z.2 * (1 - freq z.1) ∂J m ∂law s p

/-- For a Markov descent path and starting frequency `p`, the mismatch probability of two
conditionally independent Bernoulli draws from its endpoint is the expectation of `2*x*(1-x)`.

Sources: Mary-Huard and Balding (2023), Eq. (3) and S1 proof of (13),
doi:10.1371/journal.pgen.1010054. -/
noncomputable def withinMismatch (path : List DriftBranch) (p : I) : ℝ :=
  2 * ∫ y, het y ∂law path p

/-- For a Markov descent path from `p`, the correlation of two conditionally independent
allele indicators is `(E[x²] - p²)/(p*(1-p))`, where `x` is the terminal frequency.
This is a Pearson correlation only for `p*(1-p) ≠ 0`; Lean's total ratio is zero otherwise.

Sources: Mary-Huard and Balding (2023), Eq. (2) and S1, doi:10.1371/journal.pgen.1010054. -/
noncomputable def withinCorrelation (path : List DriftBranch) (p : I) : ℝ :=
  ((∫ y, freq y ^ 2 ∂law path p) - freq p ^ 2) / het p

private theorem withinCorrelation_eq (path : List DriftBranch) (p : I) (hp : het p ≠ 0) :
    withinCorrelation path p = 1 - survival path := by
  have ⟨hm, _, hv⟩ := path_moments path p
  rw [variance_eq_sub (freqLp _), hm] at hv
  exact (div_eq_iff hp).2 hv

local notation "firstFreq" => (fun z : I × I ↦ freq (Prod.fst z))
local notation "secondFreq" => (fun z : I × I ↦ freq (Prod.snd z))

private theorem coordinateLp (μ : Measure (I × I)) [IsFiniteMeasure μ] :
    MemLp firstFreq 2 μ ∧ MemLp secondFreq 2 μ :=
  ⟨memLp_of_bounded (.of_forall fun z : I × I ↦ z.1.property)
      (measurable_subtype_coe.comp measurable_fst).aestronglyMeasurable 2,
    memLp_of_bounded (.of_forall fun z : I × I ↦ z.2.property)
      (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable 2⟩

private theorem coordinateMeans (l r : List DriftBranch) (J : Kernel I (I × I))
    (hl : J.fst = law l) (hr : J.snd = law r) (m : I) :
    (∫ z, firstFreq z ∂J m) = freq m ∧ (∫ z, secondFreq z ∂J m) = freq m := by
  constructor
  · have h := (path_moments l m).1
    rwa [← hl, Kernel.fst_apply, integral_map measurable_fst.aemeasurable
      measurable_subtype_coe.aestronglyMeasurable] at h
  · have h := (path_moments r m).1
    rwa [← hr, Kernel.snd_apply, integral_map measurable_snd.aemeasurable
      measurable_subtype_coe.aestronglyMeasurable] at h

private theorem jointReference_eq (s l r : List DriftBranch) (J : Kernel I (I × I))
    [IsMarkovKernel J] (hl : J.fst = law l) (hr : J.snd = law r)
    (hc : ∀ m, covariance firstFreq secondFreq (J m) = 0) (p : I) :
    jointReference s J p = ∫ m, freq m ^ 2 ∂law s p :=
  integral_mixedMoment_of_covariance_zero J _ _ _ freq
    (fun m ↦ (coordinateLp (J m)).1) (fun m ↦ (coordinateLp (J m)).2)
    (fun m ↦ (coordinateMeans l r J hl hr m).1) (fun m ↦ (coordinateMeans l r J hl hr m).2) hc

/-- For a trunk and private tails of Markov branches, a probability coupling with those
tail marginals and zero conditional covariance at every ancestral frequency has between-tip
mismatch `2 * survival(trunk) * p*(1-p)` at every root frequency, without division.

Sources: Mary-Huard and Balding (2023), S1, proof of Eq. (13),
doi:10.1371/journal.pgen.1010054.s001. -/
theorem betweenMismatch_eq (s l r : List DriftBranch) (J : Kernel I (I × I)) [IsMarkovKernel J]
    (hl : J.fst = law l) (hr : J.snd = law r)
    (hc : ∀ m, covariance firstFreq secondFreq (J m) = 0) (p : I) :
    betweenMismatch s J p = 2 * (survival s * het p) := by
  rw [← (path_moments s p).2.1, ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro m
  change (∫ z, freq z.1 * (1 - freq z.2) + freq z.2 * (1 - freq z.1) ∂J m) = 2 * het m
  have ⟨hf, hg⟩ := coordinateLp (J m)
  have ⟨hmf, hmg⟩ := coordinateMeans l r J hl hr m
  have hx := hc m
  rw [covariance_eq_sub hf hg, hmf, hmg, sub_eq_zero] at hx
  have he : (fun z : I × I ↦ freq z.1 * (1 - freq z.2) + freq z.2 * (1 - freq z.1)) =
      fun z ↦ (firstFreq z + secondFreq z) - 2 * (firstFreq z * secondFreq z) := by
    funext z
    ring
  have hsub := integral_sub ((hf.integrable one_le_two).add (hg.integrable one_le_two))
    ((hf.integrable_mul hg).const_mul 2)
  simp only [Pi.add_apply, Pi.mul_apply] at hsub hx
  rw [he, hsub, integral_add (hf.integrable one_le_two) (hg.integrable one_le_two),
    integral_const_mul, hmf, hmg, hx]
  ring

/-- **Shared Fst.** From nonmonomorphic root `p`, let `s` be the path to the most recent
common ancestor and `l,r` the two private tails. Branch transition laws obey the Markov
and moment conditions of `DriftBranch`. At every ancestral frequency the joint tip law `J`
has the two tail laws as marginals and zero tip covariance. For conditionally independent
allele draws the correlation equals the normalized ancestral variance, hence one minus the
product of `1-drift` on the common path. The private paths may be empty.

Sources: Mary-Huard and Balding (2023), Theorem 1, Eq. (12), and S1 Text,
https://doi.org/10.1371/journal.pgen.1010054. -/
theorem shared_fst (s l r : List DriftBranch) (J : Kernel I (I × I)) [IsMarkovKernel J]
    (hl : J.fst = law l) (hr : J.snd = law r)
    (hc : ∀ m, covariance (fun z : I × I ↦ freq z.1) (fun z ↦ freq z.2) (J m) = 0)
    (p : I) (hp : het p ≠ 0) :
    (jointReference s J p - freq p ^ 2) / het p = variance freq (law s p) / het p ∧
    variance freq (law s p) / het p = 1 - survival s := by
  have ⟨hm, _, hv⟩ := path_moments s p
  refine ⟨?_, (div_eq_iff hp).2 hv⟩
  rw [jointReference_eq s l r J hl hr hc, variance_eq_sub (freqLp _), hm]
  rfl

/-- **Non-shared Fst.** Under the same branch Markov and moment assumptions, let the tip
coupling `J` given the common ancestor have the two private-path laws as marginals and
zero covariance at every ancestral frequency. Assume `p*(1-p) ≠ 0` at the root and nonzero
survival on the common trunk, so between-tip mismatch is nonzero. Hudson's within/between
mismatch contrast for independent allele draws then depends only on the two private paths.
For any common-ancestor frequency `m` with `m*(1-m) ≠ 0`, it also equals the mean of the two
within-tip correlations conditional on `m`. No correlation is claimed at a monomorphic `m`.

Sources: Mary-Huard and Balding (2023), Theorem 1, Eq. (13), Eq. (3), and S1 Text,
https://doi.org/10.1371/journal.pgen.1010054. -/
theorem nonshared_fst (s l r : List DriftBranch) (J : Kernel I (I × I)) [IsMarkovKernel J]
    (hl : J.fst = law l) (hr : J.snd = law r)
    (hc : ∀ m, covariance (fun z : I × I ↦ freq z.1) (fun z ↦ freq z.2) (J m) = 0)
    (p : I) (hp : het p ≠ 0) (hs : survival s ≠ 0) :
    let between := betweenMismatch s J p
    let hudson := 1 - (withinMismatch (s ++ l) p + withinMismatch (s ++ r) p) / (2 * between)
    between ≠ 0 ∧ hudson = 1 - (survival l + survival r) / 2 ∧
      ∀ m : I, het m ≠ 0 → hudson = (withinCorrelation l m + withinCorrelation r m) / 2 := by
  intro between hudson
  have hb : between = 2 * (survival s * het p) := betweenMismatch_eq s l r J hl hr hc p
  have hneq : between ≠ 0 := hb ▸ mul_ne_zero (by norm_num) (mul_ne_zero hs hp)
  have hhud : hudson = 1 - (survival l + survival r) / 2 := by
    dsimp only [hudson]
    rw [withinMismatch, withinMismatch, (path_moments (s ++ l) p).2.1,
      (path_moments (s ++ r) p).2.1, hb]
    have happ (t : List DriftBranch) : survival (s ++ t) = survival s * survival t := by
      simp [survival, List.prod_append]
    rw [happ, happ]
    apply congrArg (fun x : ℝ ↦ 1 - x)
    apply (div_eq_div_iff (mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (mul_ne_zero hs hp))) (by norm_num)).2
    ring
  refine ⟨hneq, hhud, fun m h ↦ ?_⟩
  rw [hhud, withinCorrelation_eq l m h, withinCorrelation_eq r m h]
  ring

/-- **Independent descent (star tree).** For two single branches from a nonmonomorphic
root `p`, assume the joint tip probability kernel has those branch laws as marginals and
zero conditional covariance at every root frequency. For independent draws conditional
on the tips, between-tip Wright correlation is zero, within-tip Wright correlation is the
first tip's drift, and twice Hudson's contrast is the sum of the two drifts.

Sources: Mary-Huard and Balding (2023), Eqs. (2)–(4), doi:10.1371/journal.pgen.1010054. -/
theorem star_fst (b c : DriftBranch) (J : Kernel I (I × I)) [IsMarkovKernel J]
    (hl : J.fst = law [b]) (hr : J.snd = law [c])
    (hc : ∀ m, covariance (fun z : I × I ↦ freq z.1) (fun z ↦ freq z.2) (J m) = 0)
    (p : I) (hp : het p ≠ 0) :
    let j := jointReference [] J p
    (j - freq p ^ 2) / het p = 0 ∧ withinCorrelation [b] p = (b.drift : ℝ) ∧
      2 * (1 - (withinMismatch [b] p + withinMismatch [c] p) / (2 * betweenMismatch [] J p)) =
        (b.drift : ℝ) + c.drift := by
  intro j
  have hw := shared_fst [] [b] [c] J hl hr hc p hp
  have hh := nonshared_fst [] [b] [c] J hl hr hc p hp (by simp [survival])
  refine ⟨?_, ?_, ?_⟩
  · simpa [j, survival] using hw.1.trans hw.2
  · simp [withinCorrelation_eq _ _ hp, survival]
  · have h := hh.2.1
    simp only [List.nil_append, survival, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at h
    rw [h]
    ring

set_option maxRecDepth 100000 in
/-- **Four equiprobable outcomes satisfying (8) but not (12) or (13).** The vertices
`0,1,2,3,4` are respectively the root, the common ancestor, the intermediate vertex on the
left, and the left and right tips. The four columns below give the whole joint frequency law.
Conditional expectation is the average over outcomes in the same frequency fiber. Every
edge has its prescribed conditional mean and variance; every distinct pair has zero
covariance given its common ancestor. Nevertheless, with independent Bernoulli draws given
the frequencies, the left/right Wright and Hudson coefficients are respectively `1/8` and
`5/14`, neither the predicted `1/4`. The root allele-indicator variance `p*(1-p)` is `1/4`,
and the between-tip mismatch probability is `7/16`.

Sources: Counterexample derived here to the parent-only reading of Mary-Huard and Balding
(2023), Eq. (8); definitions (2)–(3), comparisons (12)–(13), doi:10.1371/journal.pgen.1010054. -/
theorem parent_only_counterexample :
    let f : Fin 5 → Fin 4 → ℚ := ![![1/2, 1/2, 1/2, 1/2], ![1/4, 1/4, 3/4, 3/4],
      ![0, 1/2, 1/2, 1], ![0, 3/4, 1/4, 1], ![1/4, 1/4, 3/4, 3/4]]
    let parent : Fin 4 → Fin 5 := ![0, 1, 2, 1]
    let θ : Fin 4 → ℚ := ![1/4, 1/3, 1/4, 0]
    let avg := fun (g : Fin 4 → ℚ) ↦ (∑ i, g i) / 4
    let cond := fun (v : Fin 5) (w : Fin 4) (g : Fin 4 → ℚ) ↦
      (∑ i, if f v i = f v w then g i else 0) / (∑ i, if f v i = f v w then (1 : ℚ) else 0)
    let mismatch := fun (i j : Fin 5) ↦ avg (fun w ↦
      f i w * (1 - f j w) + f j w * (1 - f i w))
    let p := avg (f 3)
    let wright := (avg (fun w ↦ f 3 w * f 4 w) - p ^ 2) / (p * (1 - p))
    let hudson := 1 - (mismatch 3 3 + mismatch 4 4) / (2 * mismatch 3 4)
    (∀ v w, 0 ≤ f v w ∧ f v w ≤ 1) ∧ (∀ e, 0 ≤ θ e ∧ θ e ≤ 1) ∧
    (∀ e w,
      let a := f (parent e) w
      cond (parent e) w (f e.succ) = a ∧
        cond (parent e) w (fun i ↦ (f e.succ i - a) ^ 2) = θ e * a * (1 - a)) ∧
    (∀ i j : Fin 5, i < j → ∀ w,
      let m := if j = 4 ∧ i ≠ 0 then 1 else i
      cond m w (fun k ↦ f i k * f j k) = cond m w (f i) * cond m w (f j)) ∧
    p = 1/2 ∧ avg (f 4) = p ∧ mismatch 3 4 = 7/16 ∧
    wright = 1/8 ∧ θ 0 = 1/4 ∧ wright ≠ θ 0 ∧
    hudson = 5/14 ∧ 1 - ((1 - θ 1) * (1 - θ 2) + (1 - θ 3)) / 2 = 1/4 ∧
    hudson ≠ 1 - ((1 - θ 1) * (1 - θ 2) + (1 - θ 3)) / 2 := by
  decide +kernel

end PopulationTree

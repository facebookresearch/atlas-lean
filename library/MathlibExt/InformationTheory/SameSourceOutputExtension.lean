/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Field
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.InformationTheory.ExtractorSamplerTradeoff
public import MathlibExt.InformationTheory.PublicSeedReuse
public import MathlibExt.Probability.FiniteDist
import Mathlib.Tactic

/-!
# Extending output from the same weak source with two independent seeds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196: two extractors use independent seeds on the same bit-string source,
losing entropy after the first output. Here finite atom caps give the conditioning argument and
the base-two threshold is recovered separately. -/

public section

namespace MathlibExt.InformationTheory.SameSourceOutputExtension

open Finset Real
variable {X S T A B : Type*}

/-- **Finite probability table.** A real-valued table on a finite alphabet is a probability law
if its entries are nonnegative and their sum is one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196, assumes a weak source on bit strings. This supporting definition
represents a law on any finite input alphabet by normalized nonnegative real masses. -/
abbrev Law [Fintype X] (P : X → ℝ) : Prop := MathlibExt.Probability.FiniteDist.IsDist P

/-- **Uniform atom mass.** On a nonempty finite alphabet the uniform table has the reciprocal
of the alphabet size at every point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196, compares the combined bit output with uniform; here the reference
law on a nonempty finite alphabet assigns reciprocal cardinality to each atom. -/
noncomputable abbrev uniform [Fintype X] : X → ℝ := PublicSeedReuse.uniform X

/-- **Total variation on finite tables.** For two real-valued tables on a finite alphabet this
is `MathlibExt.Probability.MarkovMixing.tvDist`, half the sum of the absolute pointwise
differences. No normalization is required, so it also applies to subprobability tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196, bounds statistical error of the concatenated output. Here the finite
half-ℓ₁ expression is defined also for subprobability tables used in the conditioning argument.
-/
noncomputable abbrev tv [Fintype X] (P R : X → ℝ) : ℝ :=
  MathlibExt.Probability.MarkovMixing.tvDist P R

private theorem tv_eq [Fintype X] (P R : X → ℝ) : tv P R = (∑ x, |P x - R x|) / 2 :=
  MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two P R

/-- **Law produced by one independent uniform seed.** For fixed input $x$, count the seeds
for which the extractor $F$ produces each particular output $a$, divide by the seed-space
size, and then average over input law $P$. The seed alphabet is finite and nonempty in the
extractor guarantees below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196: Extᵢ(X,U_dᵢ) uses an independent uniform seed. Here the law is
written by counting the seeds giving each output for each input, then averaging under the common
source. -/
noncomputable abbrev output [Fintype X] [Fintype S] [DecidableEq A] (F : X → S → A) (P : X → ℝ)
    (a : A) : ℝ := _root_.InformationTheory.ExtractorSampler.law F P a

private theorem output_eq_sum [Fintype X] [Fintype S] [DecidableEq A]
    (F : X → S → A) (P : X → ℝ) (a : A) :
    output F P a = ∑ x, P x * ((univ.filter fun s ↦ F x s = a).card / (Fintype.card S : ℝ)) := by
  unfold output _root_.InformationTheory.ExtractorSampler.law
    _root_.InformationTheory.ExtractorSampler.mean
  apply sum_congr rfl
  intro x _
  have aux : (∑ s : S, if F x s = a then (1 : ℝ) else 0) =
      ((univ.filter fun s ↦ F x s = a).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  apply congrArg (· / (Fintype.card S : ℝ))
  refine Eq.trans ?_ aux
  apply sum_congr rfl
  intro s _
  by_cases h : F x s = a <;> simp [h]

/-- **Extractor with a maximum atom bound.** For every normalized input table with all masses
at most $u$, the independent uniform seed must produce a table within $e$ of uniform in total
variation. Setting $u=2^{-k}$ gives the usual threshold of $k$ bits of min-entropy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196, assumes ordinary (kᵢ,εᵢ) extractors on bit strings. Here thresholds
are arbitrary atom caps u (u=2^(−k) in bits) on normalized real tables. -/
abbrev Extracts [Fintype X] [Fintype S] [Fintype A] [DecidableEq A] (u e : ℝ) (F : X → S → A) :=
  _root_.InformationTheory.ExtractorSampler.Extractor F u e

private noncomputable def frac [Fintype S] [DecidableEq A] (F : X → S → A) (x : X) (a : A) : ℝ :=
  (univ.filter fun s ↦ F x s = a).card / (Fintype.card S : ℝ)

private theorem frac_law [Fintype S] [Nonempty S] [Fintype A] [DecidableEq A] (F : X → S → A)
    (x : X) : Law (frac F x) := by
  constructor
  · intro a; dsimp [frac]; positivity
  · simp only [frac, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp [Fintype.card_ne_zero]

private theorem marginal_law [Fintype X] [Fintype S] [Nonempty S] [Fintype A] [DecidableEq A]
    (F : X → S → A) {P : X → ℝ} (hP : Law P) : Law (output F P) := by
  rw [show output F P = (fun a ↦ ∑ x, P x * frac F x a) from funext (output_eq_sum F P)]
  constructor
  · exact fun a ↦ sum_nonneg fun x _ ↦ mul_nonneg (hP.1 x) ((frac_law F x).1 a)
  · rw [sum_comm]; simpa only [← mul_sum, (frac_law F _).2, mul_one] using hP.2

private theorem u_law [Fintype X] [Nonempty X] : Law (uniform (X := X)) := by
  constructor
  · intro; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp [uniform, PublicSeedReuse.uniform, Fintype.card_ne_zero]

private theorem frac_le [Fintype S] [Nonempty S] [DecidableEq A] (F : X → S → A) (x a) :
    frac F x a ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr; exact_mod_cast card_le_univ _

private theorem scale [Fintype X] (P Q : X → ℝ) {m : ℝ} (hm : 0 ≤ m) :
    tv (fun x ↦ m * P x) (fun x ↦ m * Q x) = m * tv P Q := by
  simp only [tv_eq, ← mul_sub, abs_mul, abs_of_nonneg hm, ← mul_sum]; ring

/-- **A conditioning certificate with an exceptional output set.** Let $P$ be a source law
with maximum atom at most $u$, let $F$ have independent uniform seed and nonempty output
alphabet $A$, and fix $\eta>0$. The total probability of outputs lighter than $\eta/|A|$ is
at most $\eta$. On every remaining output the posterior source is normalized and its maximum
mass is at most $u|A|/\eta$. Zero-probability outputs never require a posterior law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Proof of Lemma 6.38, p. 196, invoking Lemma 6.30: conditioning loses at most
m₁+log₂(1/ε₃) bits except with probability ε₃. Here first-output atoms below η/|A| have total
mass ≤η; the others have normalized posteriors capped at u|A|/η. -/
theorem leakage [Fintype X] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [DecidableEq A]
    (F : X → S → A) (P : X → ℝ) {u η : ℝ} (hP : Law P) (hu : ∀ x, P x ≤ u) (hη : 0 < η) :
    let M := output F P
    let bad := univ.filter fun a ↦ M a < η / Fintype.card A
    let post a x := P x * ((univ.filter fun s ↦ F x s = a).card / (Fintype.card S : ℝ)) / M a
    (∑ a ∈ bad, M a) ≤ η ∧ ∀ a ∉ bad, Law (post a) ∧ ∀ x, post a x ≤ u * Fintype.card A / η := by
  intro M bad post
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · calc _ ≤ ∑ _a ∈ bad, η / Fintype.card A := sum_le_sum fun a ha ↦ (mem_filter.mp ha).2.le
         _ = bad.card * (η / Fintype.card A) := by simp
         _ ≤ (Fintype.card A : ℝ) * (η / Fintype.card A) :=
           mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bad.card_le_univ) (by positivity)
         _ = η := by field_simp
  · intro a ha; have hm : η / Fintype.card A ≤ M a := le_of_not_gt fun h ↦
      ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hm' : 0 < M a := (div_pos hη hA).trans_le hm
    constructor
    · refine ⟨fun x ↦ div_nonneg (mul_nonneg (hP.1 x) ((frac_law F x).1 a)) hm'.le, ?_⟩
      dsimp only [post]; rw [← sum_div, ← output_eq_sum]; exact div_self hm'.ne'
    · intro x; change P x * frac F x a / M a ≤ _
      apply (div_le_div_of_nonneg_left (mul_nonneg (hP.1 x) ((frac_law F x).1 a))
        (div_pos hη hA) hm).trans
      rw [div_div_eq_mul_div]; gcongr
      exact (mul_le_of_le_one_right (hP.1 x) (frac_le F x a)).trans (hu x)

variable [Fintype X] [Fintype S] [Nonempty S] [Fintype T] [Nonempty T] [Fintype A] [Nonempty A]
  [DecidableEq A] [Fintype B] [Nonempty B] [DecidableEq B]

omit [Nonempty S] [Nonempty T] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
private theorem paired (F : X → S → A) (G : X → T → B) (P : X → ℝ) (a : A) (b : B) :
    output (fun x (v : S × T) ↦ (F x v.1, G x v.2)) P (a,b) =
      ∑ x, P x * frac F x a * frac G x b := by
  rw [output_eq_sum]; unfold frac; apply sum_congr rfl; intro x _
  have he : (univ.filter fun v : S × T ↦ (F x v.1, G x v.2) = (a,b)) =
      (univ.filter fun s ↦ F x s = a) ×ˢ (univ.filter fun t ↦ G x t = b) := by
    simpa [Prod.mk.injEq] using filter_product (s := univ) (t := univ) (F x · = a) (G x · = b)
  rw [he, card_product, Fintype.card_prod]; push_cast; ring

/-- **Two independent seeds on the same source.** Let $F,G$ use seeds from nonempty finite
spaces $S,T$ on one common input. Suppose $F$ extracts at atom cap $u$ with error $e_1$ and
$G$ extracts at cap $u|A|/\eta$ with nonnegative error $e_2$, where $A$ is the first output
alphabet and $\eta>0$. Returning both outputs using a uniform seed in $S\times T$ is an
extractor at the original cap $u$ with statistical error at most $e_1+e_2+\eta$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196: concatenate two outputs on the same source using fresh independent
seeds, with errors ε₁+ε₂+ε₃. Here arbitrary finite alphabets give this bound as e₁+e₂+η at caps
u and u|A|/η, not a seed-recycling construction. -/
theorem extension (F : X → S → A) (G : X → T → B) {u e₁ e₂ η : ℝ} (hη : 0 < η) (he₂ : 0 ≤ e₂)
    (hF : Extracts u e₁ F) (hG : Extracts (u * Fintype.card A / η) e₂ G) :
    Extracts u (e₁ + e₂ + η) (fun x (v : S × T) ↦ (F x v.1, G x v.2)) := by
  intro P hbounds hsumP
  have hP : Law P := ⟨fun x ↦ (hbounds x).1, hsumP⟩
  have hcap : ∀ x, P x ≤ u := fun x ↦ (hbounds x).2
  let M := output F P
  let R a b := ∑ x, P x * frac F x a * frac G x b
  let bad := univ.filter fun a ↦ M a < η / Fintype.card A
  let Q a x := P x * frac F x a / M a
  obtain ⟨hbad,hpost⟩ := leakage F P hP hcap hη
  have hM := marginal_law F hP
  have row (a : A) : tv (R a) (fun b : B ↦ M a * uniform b) ≤
      M a * e₂ + (if a ∈ bad then M a else 0) := by
    by_cases ha : a ∈ bad
    · rw [ite_eq_left ha]; apply le_trans (b := M a)
      · rw [tv_eq]; apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        have hnon (b : B) : 0 ≤ R a b := sum_nonneg fun x _ ↦
          mul_nonneg (mul_nonneg (hP.1 x) ((frac_law F x).1 a)) ((frac_law G x).1 b)
        have hr : ∑ b, R a b = M a := by
          dsimp [R]; rw [sum_comm]; simp only [← mul_sum, (frac_law G _).2, mul_one]
          exact (output_eq_sum F P a).symm
        calc _ ≤ ∑ b : B, (R a b + M a * uniform b) := sum_le_sum fun b _ ↦ by
               have hmb : 0 ≤ M a * uniform b := mul_nonneg (hM.1 a) (u_law.1 b)
               simpa only [abs_of_nonneg (hnon b), abs_of_nonneg hmb] using
                 abs_sub (R a b) (M a * uniform b)
             _ = _ := by rw [sum_add_distrib, hr, ← mul_sum, u_law.2]; ring
      · linarith [mul_nonneg (hM.1 a) he₂]
    · rw [ite_eq_right ha, add_zero]; obtain ⟨hQ,hcap'⟩ := hpost a ha
      have hm : M a ≠ 0 := ne_of_gt ((div_pos hη (Nat.cast_pos.mpr Fintype.card_pos)).trans_le
        (show η / Fintype.card A ≤ M a by simpa [bad] using ha))
      have hr : R a = fun b ↦ M a * output G (Q a) b := by
        funext b; rw [output_eq_sum]; change _ = M a * ∑ x, Q a x * frac G x b
        rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by dsimp [Q]; field_simp
      have bound := hG (Q a) (fun x ↦ ⟨hQ.1 x, hcap' x⟩) hQ.2
      simp only [one_div] at bound
      rw [hr,scale _ _ (hM.1 a), tv_eq]; exact mul_le_mul_of_nonneg_left bound (hM.1 a)
  have hu (a : A) (b : B) : uniform (a,b) = uniform a * uniform b := by
    simp [uniform, PublicSeedReuse.uniform, Fintype.card_prod, mul_comm]
  have hsum := sum_le_sum (s := univ) (fun a _ ↦ row a)
  rw [sum_add_distrib, ← sum_mul, hM.2, one_mul, sum_ite_mem, univ_inter] at hsum
  simp only [one_div]
  change (∑ z, |output (fun x (v : S × T) ↦ (F x v.1, G x v.2)) P z - uniform z|) / 2 ≤ _
  rw [Fintype.sum_prod_type]; simp only [paired, hu]; change
    (∑ a, ∑ b, |R a b - uniform a * uniform b|) / 2 ≤ _
  rw [sum_div]; calc _ ≤ ∑ a, (tv (R a) (fun b ↦ M a * uniform b) + |M a - uniform a| / 2) := by
                      apply sum_le_sum; intro a _
                      have ht := sum_le_sum (s := univ) fun b _ ↦
                        abs_sub_le (R a b) (M a * uniform b) (uniform a * uniform b)
                      simp only [sum_add_distrib, ← sub_mul, abs_mul, abs_of_nonneg (u_law.1 _),
                        ← mul_sum, u_law.2, mul_one] at ht
                      rw [tv_eq]; linarith
                    _ ≤ _ := by
                      rw [sum_add_distrib, ← sum_div]
                      have hfirst := hF P hbounds hsumP
                      simp only [one_div] at hfirst
                      change (∑ a, |M a - uniform a|) / 2 ≤ e₁ at hfirst
                      linarith

/-- **Bit-length extension at the residual min-entropy threshold.**
Let the first output have $m_1$ bits, the first extractor threshold be $k_1$ bits, and
$0<\eta\le1$, with nonnegative errors $e_1, e_2$ for the two extractors. A second extractor for
threshold $k_1-m_1-\log_2(1/\eta)$, applied to the *same* source with an independent seed,
extends the output by its entire output length. The pair is within $e_1+e_2+\eta$ of uniform for
every source of min-entropy at least $k_1$. The two seed lengths add. The bound $\eta\le1$ keeps
the threshold loss nonnegative; the proof does not use it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196: the second threshold is k₁−m₁−log₂(1/ε₃); the seed and output
lengths add. This bit specialization takes ε₃=η>0 with η≤1 by convention; that upper bound is
not used in the proof. -/
theorem bit_extension {m₁ m₂ d₁ d₂ : ℕ} (F : X → (Fin d₁ → Bool) → Fin m₁ → Bool)
    (G : X → (Fin d₂ → Bool) → Fin m₂ → Bool) {k e₁ e₂ η : ℝ} (hη : 0 < η) (_hη₁ : η ≤ 1)
    (he₂ : 0 ≤ e₂) (hF : Extracts (2 ^ (-k)) e₁ F)
    (hG : Extracts (2 ^ (-(k - m₁ - logb 2 (1 / η)))) e₂ G) :
    Extracts (2 ^ (-k)) (e₁ + e₂ + η) (fun x (v : (Fin d₁ → Bool) × (Fin d₂ → Bool)) ↦
      (F x v.1, G x v.2)) := by
  apply extension F G hη he₂ hF
  convert hG using 1
  rw [show -(k - m₁ - logb 2 (1 / η)) = -k + m₁ + logb 2 (1 / η) by ring,
    rpow_add (by norm_num : 0 < (2 : ℝ)), rpow_add (by norm_num : 0 < (2 : ℝ)),
    rpow_logb (by norm_num) (by norm_num) (by positivity), rpow_natCast]
  simp [div_eq_mul_inv]

end MathlibExt.InformationTheory.SameSourceOutputExtension

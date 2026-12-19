/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Hypergeometric
public import MathlibExt.Probability.Statistics.MultipleTesting.PermutationPValue
public import MathlibExt.Probability.Statistics.SplitConformal
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A rarefied reference test for compositional counts

The response in each row is its target count after sampling from the target and reference
categories without replacement. All rows are sampled to the smallest augmented total. A zero
minimum gives no test. Otherwise the exact rejection probability is the sum over rejected
response vectors of the product of the row hypergeometric masses for each vector. The
implementation computes this sum in rational arithmetic without enumerating subsets of reads.

## References

* [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional counts
data, with application to microbiome studies* (Ann. Appl. Stat. 16(4), 2022, pp.
2648–2671)][brill2022differential].
* [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional counts
data, with application to microbiome studies* (arXiv v5, §§2–3 and Appendix
A)][brill2020differentialv5]. Section and result numbers follow this version.
-/

@[expose] public section

namespace Domains.Biology.Omics.RarefiedReference

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics
open scoped MathlibExt.Probability.Statistics.SplitConformal

/-- **Reference contrast.** A finite set of reference categories and one target category
outside it, fixed before applying the test.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§§2–3)][brill2020differentialv5]. -/
structure Contrast (C : Type*) where
  reference : Finset C
  target : C
  outside : target ∉ reference

variable {C I Ω T : Type*} [DecidableEq C]

/-- **Augmented set.** Insert the target into the reference set.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§2)][brill2020differentialv5]. -/
def Contrast.augmented (c : Contrast C) : Finset C := insert c.target c.reference

/-- **Augmented total.** For counts `x`, sum `x a` over the target and reference categories.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§3.1)][brill2020differentialv5]. -/
def Contrast.total (c : Contrast C) (x : C → ℕ) : ℕ := ∑ a ∈ c.augmented, x a

/-- **Splitting the augmented total.** The target lies outside the reference set, so the
total equals its count plus the sum of the reference counts.

Source: derived here. -/
theorem Contrast.total_eq (c : Contrast C) (x : C → ℕ) :
    c.total x = x c.target + ∑ a ∈ c.reference, x a := sum_insert c.outside

/-- **Set mass.** Sum the real point masses of a categorical PMF `p` over a finite set `s`.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§2)][brill2020differentialv5]. -/
noncomputable def setMass (s : Finset C) (p : PMF C) : ℝ := ∑ a ∈ s, (p a).toReal

/-- **Within-set composition.** For `a ∈ s` take the real point mass `p(a)` divided by
`setMass s p`; real division gives zero at zero denominator.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§2)][brill2020differentialv5] for positive
mass. The value at zero mass comes from totalized division in Lean. -/
noncomputable def composition (s : Finset C) (p : PMF C) (a : s) : ℝ :=
  (p a).toReal / setMass s p

/-- **Reference set under a law.** The reference mass is positive `μ`-almost everywhere
and its entire normalized composition is independent of trait `y` under `μ`.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (Definition 2.1)][brill2020differentialv5]. -/
def Contrast.IsReference [MeasurableSpace Ω] [MeasurableSpace T] (c : Contrast C)
    (μ : Measure Ω) (p : Ω → PMF C) (y : Ω → T) : Prop :=
  (∀ᵐ w ∂μ, 0 < setMass c.reference (p w)) ∧
    IndepFun (fun w ↦ composition c.reference (p w)) y μ

/-- **Augmented null.** The normalized vector on the target-plus-reference set is
independent of `y` under `μ`.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (equation (2.2))][brill2020differentialv5]. -/
def Contrast.AugmentedNull [MeasurableSpace Ω] [MeasurableSpace T] (c : Contrast C)
    (μ : Measure Ω) (p : Ω → PMF C) (y : Ω → T) : Prop :=
  IndepFun (fun w ↦ composition c.augmented (p w)) y μ

/-- **Joint null for conditioning.** The augmented composition is independent under `μ`
of the tuple `(trait, original depth, augmented mass)`, not merely of each coordinate.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (equation (2.2); Appendix A, proof of
Proposition 1)][brill2020differentialv5] conditions on the totals. The joint independence
assumption is a sufficient strengthening introduced here for the stratum-wise bound; the paper
does not assume it. -/
def Contrast.JointNull [MeasurableSpace Ω] [MeasurableSpace T] (c : Contrast C)
    (μ : Measure Ω) (p : Ω → PMF C) (y : Ω → T) (depth : Ω → ℕ) : Prop :=
  IndepFun (fun w ↦ composition c.augmented (p w))
    (fun w ↦ (y w, depth w, setMass c.augmented (p w))) μ

/-- **Joint null implies the augmented null.** Independence of the composition from the
tuple implies independence from its trait coordinate under the same measure.

Source: derived here. -/
theorem Contrast.JointNull.augmentedNull [MeasurableSpace Ω] [MeasurableSpace T]
    {c : Contrast C} {μ : Measure Ω} {p : Ω → PMF C} {y : Ω → T} {depth : Ω → ℕ}
    (h : c.JointNull μ p y depth) : c.AugmentedNull μ p y :=
  h.comp measurable_id measurable_fst

/-- **Target share.** The target's real mass divided by the augmented mass, as a number
in `[0,1]`, totalized to zero at zero augmented mass.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§3.1)][brill2020differentialv5] for positive
augmented mass; the zero-mass convention is specific to this definition. -/
noncomputable def Contrast.targetShare (c : Contrast C) (p : PMF C) : Set.Icc (0 : ℝ) 1 :=
  let a := setMass c.augmented p
  have h : (p c.target).toReal ≤ a := Finset.single_le_sum
    (f := fun b ↦ (p b).toReal) (fun b _ ↦ ENNReal.toReal_nonneg) (mem_insert_self _ _)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg.trans h
  ⟨(p c.target).toReal / a, div_nonneg ENNReal.toReal_nonneg ha, by
    rcases ha.eq_or_lt with hz | hpos
    · simp [← hz]
    · exact (div_le_one hpos).2 h⟩

/-- **Common depth.** For a finite nonempty set of rows, the minimum of their totals `t i`.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§3.1)][brill2020differentialv5]. -/
def commonDepth [Fintype I] [Nonempty I] (t : I → ℕ) : ℕ :=
  (univ.image t).min' (univ_nonempty.image t)

/-- **Common depth is feasible.** The minimum of a finite nonempty family of totals is at
most the total in each row.

Source: derived here. -/
theorem commonDepth_le [Fintype I] [Nonempty I] (t : I → ℕ) (i : I) : commonDepth t ≤ t i :=
  min'_le _ _ (mem_image_of_mem t (mem_univ i))

-- Exact arithmetic for the computable test. Restricting the support to `Fin (d + 1)`
-- rules out a hit count larger than the draw before taking the natural subtraction.
local notation "hitWeight" => fun (t u d : ℕ) (k : Fin (d + 1)) ↦
  ((Nat.choose u (Fin.val k) : ℚ) * Nat.choose (t - u) (d - Fin.val k)) / Nat.choose t d

private theorem cast_hitWeight (t u d : ℕ) (k : Fin (d + 1)) :
    (hitWeight t u d k : ℝ) = hypergeometricReal t u d k := by
  rw [hypergeometricReal_of_le (Nat.le_of_lt_succ k.isLt)]
  simp

variable [Fintype I] [DecidableEq I]

/-- **Conditional rejection probability.** Given counts `x` and fixed traits `y`, return
`none` if the minimum augmented total `d` is zero. Otherwise sum over rejected response vectors
in `{0,…,d}ᴵ`, weighting each by the product of its without-replacement row probabilities.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§3.1)][brill2020differentialv5] gives the
sampling procedure; the exact rational sum is derived here. -/
def Contrast.testProbability [Nonempty I] (c : Contrast C) (x : I → C → ℕ) (y : I → T)
    (reject : (I → ℕ) → (I → T) → Bool) : Option ℚ :=
  let t i := c.total (x i)
  let d := commonDepth t
  if d = 0 then none else some (∑ z : I → Fin (d + 1),
    if reject (fun i ↦ (z i).val) y then ∏ i, hitWeight (t i) (x i c.target) d (z i) else 0)

/-- **Hypergeometric representation.** For positive common depth `d`, the exact test
probability, cast to `ℝ`, is the sum over rejected hit vectors of the product of the
`hypergeometricReal (c.total (x i)) (x i c.target) d (z i)` masses.

Source: derived here. -/
theorem Contrast.testProbability_hypergeometric [Nonempty I] (c : Contrast C) (x : I → C → ℕ)
    (y : I → T) (reject : (I → ℕ) → (I → T) → Bool)
    (h : 0 < commonDepth (fun i ↦ c.total (x i))) :
    let d := commonDepth (fun i ↦ c.total (x i))
    (((c.testProbability x y reject).getD 0 : ℚ) : ℝ) = ∑ z : I → Fin (d + 1),
      if reject (fun i ↦ (z i).val) y then
        ∏ i, hypergeometricReal (c.total (x i)) (x i c.target) d (z i) else 0 := by
  simp [Contrast.testProbability, h.ne', apply_ite Rat.cast, ← cast_hitWeight]

/-- **Certain rejection.** For positive common depth on a finite nonempty family of rows,
an always-reject rule gives `some 1`, even when row totals differ.

Source: derived here. -/
theorem Contrast.testProbability_always [Nonempty I] (c : Contrast C) (x : I → C → ℕ) (y : I → T)
    (h : 0 < commonDepth (fun i ↦ c.total (x i))) :
    c.testProbability x y (fun _ _ ↦ true) = some 1 := by
  let t i := c.total (x i)
  let d := commonDepth t
  have hs (i : I) : ∑ k : Fin (d + 1), hitWeight (t i) (x i c.target) d k = 1 := by
    apply Rat.cast_injective (α := ℝ)
    rw [show ((∑ k : Fin (d + 1), hitWeight (t i) (x i c.target) d k : ℚ) : ℝ) =
        ∑ k : Fin (d + 1), (hitWeight (t i) (x i c.target) d k : ℝ) from
      map_sum (Rat.castHom ℝ) _ _, Rat.cast_one]
    simp_rw [cast_hitWeight]
    rw [Fin.sum_univ_eq_sum_range]
    apply sum_hypergeometricReal _ (commonDepth_le t i)
    dsimp [t]
    rw [c.total_eq]
    omega
  simp only [Contrast.testProbability, h.ne', ite_false, ite_true, Option.some.injEq]
  change (∑ z : I → Fin (d + 1), ∏ i, hitWeight (t i) (x i c.target) d (z i)) = 1
  rw [← Fintype.prod_sum (fun (i : I) (k : Fin (d + 1)) ↦ hitWeight (t i) (x i c.target) d k)]
  simp [hs]

/-- **Computable permutation p-value.** At fixed traits, divide the number of index
permutations whose score is at least the observed score by the number of all permutations.
Ties and the identity are included; the real cast equals `MultipleTesting.permutationPValue`
for the coordinate action.

Source: derived here from the finite-group permutation p-value. -/
def permutationPValue (score : (I → ℕ) → (I → T) → ℚ) (z : I → ℕ) (y : I → T) : ℚ :=
  ((univ.filter fun e : Equiv.Perm I ↦ score z y ≤ score (z ∘ e) y).card : ℚ) /
    Fintype.card (Equiv.Perm I)

/-- **Agreement with the group-action p-value.** For any rational score and fixed traits,
the real cast of the computable p-value equals the library p-value for coordinate permutations
of the response.

Source: derived here by reindexing through inversion. -/
theorem permutationPValue_eq (score : (I → ℕ) → (I → T) → ℚ) (z : I → ℕ) (y : I → T) :
    (permutationPValue score z y : ℝ) = MultipleTesting.permutationPValue (Equiv.Perm I)
      (fun v ↦ (score v y : ℝ)) z := by
  have hc : (univ.filter fun e : Equiv.Perm I ↦ score z y ≤ score (z ∘ e) y).card =
      (univ.filter fun e : Equiv.Perm I ↦ score z y ≤ score (e • z) y).card := by
    apply card_equiv (Equiv.inv (Equiv.Perm I))
    intro e
    simp only [mem_filter, mem_univ, true_and]
    change _ ↔ score z y ≤ score (z ∘ ⇑((e⁻¹ : Equiv.Perm I)⁻¹ : Equiv.Perm I)) y
    rw [inv_inv]
  simp only [permutationPValue, MultipleTesting.permutationPValue, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_le, hc]

/-- **Rarefied permutation test.** For each possible vector of rarefied counts compare its
own upper-tail p-value to `cutoff` (inclusive), then sum the probabilities of rejection. A
zero minimum gives `none`.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§3.1)][brill2020differentialv5] gives the
rarefaction procedure; the permutation rule is derived here. -/
def Contrast.permutationTest [Nonempty I] (c : Contrast C) (x : I → C → ℕ) (y : I → T)
    (score : (I → ℕ) → (I → T) → ℚ) (cutoff : ℚ) : Option ℚ :=
  c.testProbability x y fun z labels ↦ decide (permutationPValue score z labels ≤ cutoff)

/-- **Orbit calibration.** At every response vector and fixed trait vector, at most
`α * |Perm(I)|` permutations yield rejection, counting permutations with multiplicity.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§3.1, step 3)][brill2020differentialv5]
requires level control without specifying orbit calibration. The orbit condition is defined here. -/
def OrbitCalibrated (reject : (I → ℕ) → (I → T) → Bool) (α : ℝ) : Prop :=
  ∀ (z : I → ℕ) (y : I → T),
    (((univ : Finset (Equiv.Perm I)).filter (fun e : Equiv.Perm I ↦ reject (z ∘ e) y)).card : ℝ) ≤
      α * Fintype.card (Equiv.Perm I)

/-- **Calibration including ties.** For any rational score and `0 ≤ α`, rejecting when the
upper-tail permutation p-value is at most `α` is orbit-calibrated at `α`.

Source: derived here from `MultipleTesting.card_filter_rankCount_le`. -/
theorem permutationPValue_calibrated (score : (I → ℕ) → (I → T) → ℚ) (α : ℝ) (hα : 0 ≤ α) :
    OrbitCalibrated (fun z y ↦ decide ((permutationPValue score z y : ℝ) ≤ α)) α := by
  intro z y
  let G := Equiv.Perm I
  let s (e : G) : ℝ := score (z ∘ e) y
  let N := Fintype.card G
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hrank (e : G) : (permutationPValue score (z ∘ e) y : ℝ) =
      ((univ.filter fun f : G ↦ s e ≤ s f).card : ℝ) / N := by
    have hc : (univ.filter fun f : G ↦ score (z ∘ e) y ≤ score ((z ∘ e) ∘ f) y).card =
        (univ.filter fun f : G ↦ score (z ∘ e) y ≤ score (z ∘ f) y).card := by
      apply card_equiv (Equiv.mulLeft e)
      intro f
      simp only [mem_filter, mem_univ, true_and]
      rfl
    simp only [permutationPValue, Rat.cast_div, Rat.cast_natCast, s, Rat.cast_le, hc, N, G]
  simp only [decide_eq_true_eq]
  refine le_trans ?_ (Nat.floor_le (mul_nonneg hα hN.le))
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card fun e he ↦ ?_)
    (MultipleTesting.card_filter_rankCount_le G s ⌊α * N⌋₊)
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  exact Nat.le_floor ((div_le_iff₀ hN).mp ((hrank e) ▸ he))

end Domains.Biology.Omics.RarefiedReference

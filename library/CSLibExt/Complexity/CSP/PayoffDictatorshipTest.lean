/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.CSP.BasicSDP
public import MathlibExt.Probability.ProbabilityMassFunction.NoiseOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Finset.Max

/-!
# Dictatorship tests for generalized CSPs

Fix a positive alphabet size `q`, a word length `R` and a finite family of `k`-ary payoffs in
`[0,1]`. A test is a generalized CSP on the words. Its constraint law may correlate the payoff
index and all the queries. Given the queries, sample each answer independently, even at repeated
queries. Completeness takes the minimum over dictators when `R > 0`. For a real threshold `τ`
and a natural cutoff `d`, soundness takes the supremum over tables with every degree-at-most-`d`
influence at most `τ`. Both extrema are in `[0,1]`, including the empty infimum `1` and empty
supremum `0`.

Unlike `Cslib.Complexity.CSP.DictatorshipTest`, this is a test at a fixed length, not a mixture
of independent column laws for one predicate. We use uniform input words for influence, as in
the roadmap's Boolean cube prerequisite, and sum over labels as in `DictatorshipTest.IsQuasirandom`,
but truncate by degree rather than applying noise.

## References

The ATLAS roadmap page *Dictatorship tests and their completeness and soundness*
(`sdp-optimality-and-approximation-resistance/dictatorship-test.md`) cites:

* S. Khot, G. Kindler, E. Mossel, R. O'Donnell, "Optimal inapproximability results for MAX-CUT
  and other 2-variable CSPs?", SIAM Journal on Computing 37 (2007) 319-357 (not read; unverified).
* [P. Raghavendra, "Optimal algorithms and inapproximability results for every CSP?",
  STOC (2008)][raghavendra2008optimal] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Complexity.CSP

/-- **Generalized CSP dictatorship test.** For a positive alphabet size `q`, word length `R` and
finite family of `k`-ary payoffs in `[0,1]`, a test is a joint distribution on a payoff index and
an ordered `k`-tuple of words in `[q]^R`. Repeated words and arity zero are allowed.

Source: ATLAS, *Dictatorship tests and their completeness and soundness*, opening definition. -/
abbrev PayoffDictatorshipTest {q k : ℕ} (R : ℕ) {Λ : Type*} [hq : NeZero q] [instΛ : Fintype Λ]
    (payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1) :=
  PayoffInstance (Fin R → Fin q) payoff

namespace PayoffDictatorshipTest

variable {q k R : ℕ} {Λ : Type*} [hq : NeZero q] [instΛ : Fintype Λ]
  {payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1}

/-- **Test value.** For a test on length-`R` words over `q > 0` labels with a finite family of
`k`-ary payoffs in `[0,1]`, let `F` assign a label distribution to each word. Average the payoff
first over independent answers drawn from `F` at each query position, then over the test's joint
law of payoff and queries. No SDP feasibility condition is imposed on the local laws.

Source: ATLAS, *Dictatorship tests and their completeness and soundness*, formula for the value. -/
noncomputable def score (T : PayoffDictatorshipTest R payoff)
    (F : (Fin R → Fin q) → PMF (Fin q)) : unitInterval :=
  let μ (c : Λ × (Fin k → Fin R → Fin q)) : PMF (Fin k → Fin q) :=
    PMF.ofFintype (fun a ↦ ∏ i, F (c.2 i) (a i)) (by
      rw [← Fintype.prod_sum (fun i b ↦ F (c.2 i) b)]
      exact Finset.prod_eq_one fun i _ ↦ by simpa only [tsum_fintype] using (F (c.2 i)).tsum_coe)
  ⟨T.sdpObjective μ, Finset.sum_nonneg fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (payoff c.1 a).2.1),
    T.sdpObjective_le_one μ⟩

/-- For a test on length-`R` words over `q > 0` labels with a finite family of `k`-ary payoffs
in `[0,1]` and any table `F` of label distributions, each answer tuple contributes its payoff
weighted by the constraint mass and the product of the `k` answer masses. -/
theorem score_eq_sum (T : PayoffDictatorshipTest R payoff)
    (F : (Fin R → Fin q) → PMF (Fin q)) :
    (T.score F : ℝ) = ∑ c, (T.constraints c).toReal *
      ∑ a : Fin k → Fin q, (∏ i, (F (c.2 i) (a i)).toReal) * (payoff c.1 a).val := by
  simp only [score, PayoffInstance.sdpObjective, PMF.ofFintype_apply, ENNReal.toReal_prod]

/-- For a test on length-`R` words over `q > 0` labels with a finite family of `k`-ary payoffs
in `[0,1]`, using point masses at the labels of an assignment `x` gives its ordinary CSP value. -/
theorem score_pure (T : PayoffDictatorshipTest R payoff) (x : (Fin R → Fin q) → Fin q) :
    (T.score (fun z ↦ PMF.pure (x z)) : ℝ) = T.value x := by
  rw [score_eq_sum, PayoffInstance.value_eq_sum]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg (_ * ·) ?_
  rw [Finset.sum_eq_single (x ∘ c.2)]
  · simp
  · intro a _ ha
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    change a i ≠ x (c.2 i) at hi
    simp [PMF.pure_apply, hi]
  · simp

/-- **Completeness.** For a test on length-`R` words over `q > 0` labels and a finite family of
`k`-ary payoffs in `[0,1]`, take the infimum in `[0,1]` of the scores of the point-mass tables
returning the label at a single coordinate. This is a minimum for `R > 0` and `1` for `R = 0`.

Source: ATLAS, *Dictatorship tests and their completeness and soundness*, completeness formula. -/
noncomputable def completeness (T : PayoffDictatorshipTest R payoff) : unitInterval :=
  ⨅ j : Fin R, T.score (fun z ↦ PMF.pure (z j))

/-- For a test on length-`R` words over `q > 0` labels and a finite family of `k`-ary payoffs
in `[0,1]`, completeness is `1` at length zero. At positive length it is the least of the ordinary
CSP values of the coordinate projections. -/
theorem completeness_spec (T : PayoffDictatorshipTest R payoff) :
    (R = 0 → T.completeness = 1) ∧
    (0 < R → IsLeast (Set.range fun j : Fin R ↦ T.value (fun z ↦ z j)) (T.completeness : ℝ)) := by
  constructor
  · rintro rfl
    exact le_antisymm T.completeness.property.2 (le_iInf fun j ↦ Fin.elim0 j)
  intro hR
  let f (j : Fin R) := T.score (fun z ↦ PMF.pure (z j))
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ f ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  have hmin : f j = T.completeness :=
    le_antisymm (le_iInf fun i ↦ hj i (Finset.mem_univ i)) (iInf_le f j)
  refine ⟨⟨j, (T.score_pure (fun z ↦ z j)).symm.trans (congrArg Subtype.val hmin)⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact le_trans (show (T.completeness : ℝ) ≤ (f i : ℝ) from iInf_le f i)
    (T.score_pure (fun z ↦ z i)).le

variable {A : Type*} [instA : Fintype A]

/-- **Degree cutoff for a test response.** For a real function `f` on length-`R` words over a
finite alphabet `A` and `d : ℕ`, project orthogonally onto the real span of functions each depending
on at most `d` positions. The Euclidean inner product weights all words equally. -/
noncomputable def degreePart (d : ℕ) (f : (Fin R → A) → ℝ) : (Fin R → A) → ℝ :=
  let U := Submodule.span ℝ {v : EuclideanSpace ℝ (Fin R → A) |
    ∃ S : Finset (Fin R), S.card ≤ d ∧ DependsOn v.ofLp (S : Set (Fin R))}
  (U.starProjection (WithLp.toLp 2 f)).ofLp

/-- For a finite alphabet `A`, if a real function on length-`R` words depends only on positions
in a set `S` of cardinality at most `d`, the degree-`d` cutoff fixes it. -/
theorem degreePart_of_dependsOn {d : ℕ} {f : (Fin R → A) → ℝ} {S : Finset (Fin R)}
    (hS : S.card ≤ d) (hf : DependsOn f (S : Set (Fin R))) : degreePart d f = f := by
  unfold degreePart
  dsimp only
  change _ = (WithLp.toLp 2 f).ofLp
  apply congrArg WithLp.ofLp
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨S, hS, hf⟩)

/-- **Degree-bounded coordinate influence.** For a table `F` of label distributions on length-`R`
words over a nonempty finite alphabet `A`, coordinate `j` and natural cutoff `d`, truncate each
label probability to degree at most `d`. Sum its influences over labels, using the uniform product
law on words and the expected variance in position `j`.

Source: ATLAS, *Dictatorship tests and their completeness and soundness*, influence bound. The
sum over labels follows `DictatorshipTest.IsQuasirandom`; the degree cutoff replaces noise. -/
noncomputable def degreeInfluence [hne : Nonempty A] (F : (Fin R → A) → PMF A) (d : ℕ)
    (j : Fin R) : ℝ :=
  ∑ a, (PMF.uniformFintype A).influence j (degreePart d fun z ↦ (F z a).toReal)

/-- For any distribution `p` on a nonempty finite alphabet `A`, the table returning `p` at every
length-`R` word has zero influence at every coordinate `j` and every natural cutoff `d`. -/
theorem degreeInfluence_const [hne : Nonempty A] (p : PMF A) (d : ℕ) (j : Fin R) :
    degreeInfluence (fun _ ↦ p) d j = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have h : degreePart d (fun _ : Fin R → A ↦ (p a).toReal) = (fun _ ↦ (p a).toReal) :=
    degreePart_of_dependsOn (S := ∅) (Nat.zero_le _) (fun _ _ _ ↦ rfl)
  rw [h, PMF.influence]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [← Finset.sum_mul]
  simp [PMF.uniformFintype_apply, Fintype.card_ne_zero]

/-- **Soundness at a degree cutoff.** For a test on length-`R` words over `q > 0` labels with a
finite family of `k`-ary payoffs in `[0,1]`, a real `τ` and a natural `d`, take the supremum in
`[0,1]` of the scores of all distribution-valued tables whose degree-at-most-`d` influence is at
most `τ` at every coordinate. An empty class has supremum `0`.

Source: ATLAS, *Dictatorship tests and their completeness and soundness*, soundness formula. -/
noncomputable def soundness (T : PayoffDictatorshipTest R payoff) (τ : ℝ) (d : ℕ) : unitInterval :=
  ⨆ (F : (Fin R → Fin q) → PMF (Fin q)) (_ : ∀ j, degreeInfluence F d j ≤ τ), T.score F

/-- For a test on length-`R` words over `q > 0` labels with a finite family of `k`-ary payoffs
in `[0,1]`, real `τ`, natural `d` and `s ∈ [0,1]`, soundness is at most `s` exactly when every
table of label distributions with all degree-at-most-`d` influences at most `τ` scores at most
`s`. -/
theorem soundness_le_iff (T : PayoffDictatorshipTest R payoff) (τ : ℝ) (d : ℕ) (s : unitInterval) :
    T.soundness τ d ≤ s ↔
      ∀ F, (∀ j, degreeInfluence F d j ≤ τ) → T.score F ≤ s := by
  simp only [soundness, iSup_le_iff]

end PayoffDictatorshipTest

end Cslib.Complexity.CSP

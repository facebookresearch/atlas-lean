/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.HiCContactMapSummaries
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for Hi-C contact-map summaries

Every definition is evaluated by unfolding it on small contact maps:

* `contacts4` (rows `10, 4, 3, 1`, `4, 8, 5, 2`, `3, 5, 6, 7`, `1, 2, 7, 9`) with valid bins
  `valid4 = {0, 1, 3}`: `P(0) = 9`, `P(1) = 4`, `P(2) = 2`, `P(3) = 1`, while over all bins
  `P(1) = 16 / 3`; with no valid pair `P(1) = 0`. The observed separations are `{1, 2, 3}`, and
  `{2}` for the valid bins `{0, 2}`, and none for one bin. With a constant kernel the smoothed
  curve is the mean `7 / 3` of `P(1), P(2), P(3)` and its local slope is `0`; with the kernel
  `exp (-u)` the weight of separation `t` at `1` is `t`, so the smoothed value at `1` is
  `(4 + 2 * 2 + 3 * 1) / 6 = 11 / 6`. The
  observed-over-expected map is `3 / 2` at `(0, 2)` and `(2, 0)`, `1` at `(0, 1)` (not the
  observed `4`) and `(1, 3)`, and `2 / 3` at the filtered bin `(2, 2)`. With the classes
  `0, 1, 1, 0` the saddle at classes `0, 1` is `(1 + 3 / 2 + 1 + 7 / 4) / 4 = 21 / 16`.
* `contacts3` (rows `5, 1, 3`, `1, 5, 1`, `3, 1, 5`): `P(1) = 1`, `P(2) = 3`, and with the kernel
  `1 + u` the local slope at `1` is `2 log 2 / ((2 - log 2) (4 - 3 log 2))`.
* `contacts2` (rows `2, 1` and `1, 2`) has the all-ones observed-over-expected map, with
  eigenvectors `![1, 1]` (eigenvalue `2`) and `![1, -1]` (eigenvalue `0`). With the phasing track
  `![0, 3]`, `![-1, 1]` is a compartment profile, `![1, -1]` (wrong sign) and `![0, 1]` (not an
  eigenvector) are not; in the family `![1, 1], ![1, -1]` the selected profile is `![-1, 1]`,
  the phased second member, and not the phased first member `![1, 1]`; families with a zero
  member or with the non-eigenvector `![0, 1]` select no profile, and `0` is not a profile.
* `contactsAsym` (rows `2, 1` and `3, 2`) has observed-over-expected map with rows `1, 1` and
  `3, 1`, so with classes `0, 1` the saddle is `1` at `(0, 1)` and `3` at `(1, 0)`.
* With the track `![1, 0, -1, 0]`, the family `![1, 1, -1, -1], ![1, -1, 0, 0]` (absolute
  correlations `1 / √2` and `1 / 2`) is in phasing order and the reversed family is not; so is
  the family whose first member is negated (correlation `-1 / √2`).
-/

@[expose] public section

namespace DomainsTest.Biology.Omics.HiCContactMapSummaries

open MetaMathlibExt Domains.Biology.Omics.HiCContactMapSummaries Matrix

/-- **Four-bin test contact map.** The symmetric matrix with rows `10, 4, 3, 1`, `4, 8, 5, 2`,
`3, 5, 6, 7` and `1, 2, 7, 9`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", Fig 2 (contact maps with unmappable bins). -/
def contacts4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![10, 4, 3, 1; 4, 8, 5, 2; 3, 5, 6, 7; 1, 2, 7, 9]

/-- **Valid bins of the four-bin map.** The bins `0`, `1` and `3`; bin `2` is filtered out.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (filtered-out bins). -/
def valid4 : Finset (Fin 4) := {0, 1, 3}

/-- **Classes of the four bins.** The classes `0, 1, 1, 0`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 (bins grouped into classes). -/
def classes4 : Fin 4 → Fin 2 := ![0, 1, 1, 0]

/-- **Three-bin test contact map.** The symmetric matrix with rows `5, 1, 3`, `1, 5, 1` and
`3, 1, 5`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraphs 1–2 (`P(s)` and its derivative). -/
def contacts3 : Matrix (Fin 3) (Fin 3) ℝ := !![5, 1, 3; 1, 5, 1; 3, 1, 5]

/-- **Two-bin test contact map.** The symmetric matrix with rows `2, 1` and `1, 2`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", Fig 3 (eigenvectors of observed-over-expected maps). -/
def contacts2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- **Two-bin phasing track.** The track with values `0` and `3`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (a phasing track such as GC content). -/
def track2 : Fin 2 → ℝ := ![0, 3]

/-- **Two eigenvectors of the two-bin map.** The family `![1, 1]`, `![1, -1]`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (an arbitrary number of eigenvectors). -/
def eigenFamily2 : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, -1]]

/-- **Non-symmetric two-bin test map.** The matrix with rows `2, 1` and `3, 2`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 (pairs of classes `p, q`). -/
def contactsAsym : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 3, 2]

/-- **Four-bin phasing track.** The track with values `1, 0, -1, 0`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (sorting eigenvectors by their correlation with a phasing
track). -/
def track4 : Fin 4 → ℝ := ![1, 0, -1, 0]

/-! ### Expected contact frequency -/

private theorem pairs4_zero : offsetPairs valid4 0 = {(0, 0), (1, 1), (3, 3)} := by decide
private theorem pairs4_one : offsetPairs valid4 1 = {(0, 1)} := by decide
private theorem pairs4_two : offsetPairs valid4 2 = {(1, 3)} := by decide
private theorem pairs4_three : offsetPairs valid4 3 = {(0, 3)} := by decide

private theorem expected4_zero : expected contacts4 valid4 0 = 9 := by
  rw [expected, offsetMean, pairs4_zero]
  norm_num [contacts4]

private theorem expected4_one : expected contacts4 valid4 1 = 4 := by
  rw [expected, offsetMean, pairs4_one]
  simp [contacts4]

private theorem expected4_two : expected contacts4 valid4 2 = 2 := by
  rw [expected, offsetMean, pairs4_two]
  simp [contacts4]

private theorem expected4_three : expected contacts4 valid4 3 = 1 := by
  rw [expected, offsetMean, pairs4_three]
  simp [contacts4]

example : expected contacts4 valid4 0 = 9 := expected4_zero
example : expected contacts4 valid4 1 = 4 := expected4_one
example : expected contacts4 valid4 2 = 2 := expected4_two
example : expected contacts4 valid4 3 = 1 := expected4_three

/-- Over all four bins, `P(1) = (4 + 5 + 7) / 3 = 16 / 3`, which differs from the valid-bin
value `4`. -/
example : expected contacts4 Finset.univ 1 = 16 / 3 ∧ expected contacts4 valid4 1 ≠ 16 / 3 := by
  refine ⟨?_, by rw [expected4_one]; norm_num⟩
  rw [expected, offsetMean,
    show offsetPairs (Finset.univ : Finset (Fin 4)) 1 = {(0, 1), (1, 2), (2, 3)} by decide]
  norm_num [contacts4]

/-- With no valid pair at separation `1`, `P(1)` is Lean's `0`. -/
example : expected contacts4 {0} 1 = 0 := by
  rw [expected, offsetMean, show offsetPairs ({0} : Finset (Fin 4)) 1 = ∅ by decide]
  simp

/-! ### Observed separations, smoothing and the local slope -/

private theorem observed4 : observedSeparations valid4 = {1, 2, 3} := by decide

example : observedSeparations valid4 = {1, 2, 3} := observed4
example : observedSeparations ({0, 2} : Finset (Fin 4)) = {2} := by decide
example : observedSeparations ({1} : Finset (Fin 4)) = ∅ := by decide

private theorem smoothed4_const (s : ℝ) :
    smoothedExpected (fun _ => 1) contacts4 valid4 s = 7 / 3 := by
  rw [smoothedExpected, logKernelSmooth, observed4]
  norm_num [Finset.sum_insert, expected4_one, expected4_two, expected4_three]

/-- With a constant kernel the smoothed curve is the mean `(4 + 2 + 1) / 3` of the observed
`P(s)`, at every `s`. -/
example : smoothedExpected (fun _ => 1) contacts4 valid4 10 = 7 / 3 := smoothed4_const 10

/-- With a constant kernel the smoothed curve is constant, so its local slope is `0`. -/
example : localSlope (fun _ => 1) contacts4 valid4 2 = 0 := by
  rw [localSlope, logLogSlope]
  simp only [smoothed4_const]
  exact deriv_const _ _

/-- With the kernel `exp (-u)` the weight of separation `t` at `1` is `exp (log t) = t`, so the
smoothed value at `1` is `(1 * 4 + 2 * 2 + 3 * 1) / (1 + 2 + 3) = 11 / 6`; weights taken on the
linear scale, `exp (t - 1)`, would give a different value. -/
example : smoothedExpected (fun u => Real.exp (-u)) contacts4 valid4 1 = 11 / 6 := by
  have hw : ∀ t : ℕ, 0 < t → Real.exp (-(Real.log 1 - Real.log (t : ℝ))) = t := by
    intro t ht
    rw [Real.log_one, zero_sub, neg_neg, Real.exp_log (by exact_mod_cast ht)]
  rw [smoothedExpected, logKernelSmooth, observed4, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hw 1 one_pos, hw 2 two_pos,
    hw 3 three_pos, expected4_one, expected4_two, expected4_three]
  norm_num

private theorem observed3 : observedSeparations (Finset.univ : Finset (Fin 3)) = {1, 2} := by
  decide

private theorem expected3_one : expected contacts3 Finset.univ 1 = 1 := by
  rw [expected, offsetMean,
    show offsetPairs (Finset.univ : Finset (Fin 3)) 1 = {(0, 1), (1, 2)} by decide]
  simp [contacts3]

private theorem expected3_two : expected contacts3 Finset.univ 2 = 3 := by
  rw [expected, offsetMean, show offsetPairs (Finset.univ : Finset (Fin 3)) 2 = {(0, 2)} by decide]
  simp [contacts3]

private theorem smoothed3 (u : ℝ) :
    smoothedExpected (fun u => 1 + u) contacts3 Finset.univ (Real.exp u) =
      (4 * u + (4 - 3 * Real.log 2)) / (2 * u + (2 - Real.log 2)) := by
  rw [smoothedExpected, logKernelSmooth, observed3, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), expected3_one, expected3_two]
  simp only [Nat.cast_one, Nat.cast_ofNat, Real.log_one, Real.log_exp, sub_zero]
  congr 1 <;> ring

/-- With the kernel `1 + u`, the smoothed curve of `contacts3` at `e^u` is
`(4 u + 4 - 3 log 2) / (2 u + 2 - log 2)`, and its local slope at `1` is
`2 log 2 / ((2 - log 2) (4 - 3 log 2))`. -/
example : localSlope (fun u => 1 + u) contacts3 Finset.univ 1 =
    2 * Real.log 2 / ((2 - Real.log 2) * (4 - 3 * Real.log 2)) := by
  have hl : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
    linarith
  have h1 : 2 - Real.log 2 ≠ 0 := by linarith
  have h2 : 4 - 3 * Real.log 2 ≠ 0 := by linarith
  have hfun : (fun u => Real.log (smoothedExpected (fun u => 1 + u) contacts3 Finset.univ
      (Real.exp u))) = fun u => Real.log ((4 * u + (4 - 3 * Real.log 2)) /
        (2 * u + (2 - Real.log 2))) := by
    funext u
    rw [smoothed3]
  rw [localSlope, logLogSlope, Real.log_one, hfun]
  have hN : HasDerivAt (fun u : ℝ => 4 * u + (4 - 3 * Real.log 2)) (4 * 1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_mul (4 : ℝ)).add_const (4 - 3 * Real.log 2)
  have hD : HasDerivAt (fun u : ℝ => 2 * u + (2 - Real.log 2)) (2 * 1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).add_const (2 - Real.log 2)
  have hD0 : 2 * (0 : ℝ) + (2 - Real.log 2) ≠ 0 := by linarith
  have hQ0 : (4 * (0 : ℝ) + (4 - 3 * Real.log 2)) / (2 * 0 + (2 - Real.log 2)) ≠ 0 := by
    apply div_ne_zero <;> linarith
  refine ((hN.div hD hD0).log hQ0).deriv.trans ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-! ### Observed-over-expected map -/

example : observedOverExpected contacts4 valid4 0 2 = 3 / 2 := by
  have h : ((2 : Fin 4) : ℤ) - ((0 : Fin 4) : ℤ) = 2 := by decide
  simp only [observedOverExpected, divOffsetMean, Matrix.of_apply, h]
  rw [show (2 : ℤ).natAbs = 2 from rfl, ← expected, expected4_two]
  simp [contacts4]

example : observedOverExpected contacts4 valid4 2 0 = 3 / 2 := by
  have h : ((0 : Fin 4) : ℤ) - ((2 : Fin 4) : ℤ) = -2 := by decide
  simp only [observedOverExpected, divOffsetMean, Matrix.of_apply, h]
  rw [show (-2 : ℤ).natAbs = 2 from rfl, ← expected, expected4_two]
  simp [contacts4]

/-- The observed-over-expected value at `(0, 1)` is `4 / 4 = 1`, not the observed `4`. -/
example : observedOverExpected contacts4 valid4 0 1 = 1 ∧
    observedOverExpected contacts4 valid4 0 1 ≠ contacts4 0 1 := by
  have h : ((1 : Fin 4) : ℤ) - ((0 : Fin 4) : ℤ) = 1 := by decide
  have hv : observedOverExpected contacts4 valid4 0 1 = 1 := by
    simp only [observedOverExpected, divOffsetMean, Matrix.of_apply, h]
    rw [show (1 : ℤ).natAbs = 1 from rfl, ← expected, expected4_one]
    simp [contacts4]
  refine ⟨hv, ?_⟩
  rw [hv]
  simp [contacts4]

example : observedOverExpected contacts4 valid4 1 3 = 1 := by
  have h : ((3 : Fin 4) : ℤ) - ((1 : Fin 4) : ℤ) = 2 := by decide
  simp only [observedOverExpected, divOffsetMean, Matrix.of_apply, h]
  rw [show (2 : ℤ).natAbs = 2 from rfl, ← expected, expected4_two]
  simp [contacts4]

/-- The filtered bin `2` still gets a value: `contacts4 2 2 / P(0) = 6 / 9`. -/
example : observedOverExpected contacts4 valid4 2 2 = 2 / 3 := by
  simp only [observedOverExpected, divOffsetMean, Matrix.of_apply, sub_self, Int.natAbs_zero]
  rw [← expected, expected4_zero]
  norm_num [contacts4]

/-! ### Compartment profiles -/

private theorem oe2 : observedOverExpected contacts2 Finset.univ = !![1, 1; 1, 1] := by
  have p0 : offsetPairs (Finset.univ : Finset (Fin 2)) 0 = {(0, 0), (1, 1)} := by decide
  have p1 : offsetPairs (Finset.univ : Finset (Fin 2)) 1 = {(0, 1)} := by decide
  have e0 : offsetMean contacts2 Finset.univ 0 = 2 := by
    rw [offsetMean, p0]
    norm_num [contacts2]
  have e1 : offsetMean contacts2 Finset.univ 1 = 1 := by
    rw [offsetMean, p1]
    simp [contacts2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [observedOverExpected, divOffsetMean, e0, e1] <;>
    norm_num [contacts2]

private theorem ci2_pos : centeredInner Finset.univ ![(1 : ℝ), -1] track2 = -3 := by
  norm_num [centeredInner, Finset.expect_eq_sum_div_card, track2]

private theorem ci2_neg : centeredInner Finset.univ ![(-1 : ℝ), 1] track2 = 3 := by
  norm_num [centeredInner, Finset.expect_eq_sum_div_card, track2]

private theorem phase2 : phaseBy Finset.univ track2 ![1, -1] = ![-1, 1] := by
  simp only [phaseBy, ci2_pos]
  norm_num

/-- `![-1, 1]`, the eigenvector `![1, -1]` (eigenvalue `0`) phased by `![0, 3]`, is a
compartment profile. -/
example : IsCisCompartmentProfile contacts2 Finset.univ track2 ![-1, 1] := by
  refine ⟨![1, -1], 0, ?_, ?_, phase2.symm⟩
  · intro h
    have := congrFun h 0
    simp at this
  · rw [oe2]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The wrongly oriented eigenvector `![1, -1]` is not a compartment profile. -/
example : ¬ IsCisCompartmentProfile contacts2 Finset.univ track2 ![1, -1] := by
  rintro ⟨v, μ, -, -, hx⟩
  unfold phaseBy at hx
  split_ifs at hx with h
  · subst hx
    rw [ci2_pos] at h
    norm_num at h
  · have hv : v = ![-1, 1] := by
      rw [← neg_neg v, ← hx]
      norm_num
    rw [hv, ci2_neg] at h
    norm_num at h

/-- `![0, 1]` has positive correlation with `![0, 3]` but is not an eigenvector of the
all-ones map, so it is not a compartment profile. -/
example : ¬ IsCisCompartmentProfile contacts2 Finset.univ track2 ![0, 1] := by
  rintro ⟨v, μ, -, he, hx⟩
  rw [oe2] at he
  have hv : v = ![0, 1] ∨ v = ![0, -1] := by
    unfold phaseBy at hx
    split_ifs at hx
    · exact Or.inl hx.symm
    · right
      rw [← neg_neg v, ← hx]
      norm_num
  rcases hv with rfl | rfl
  · have := congrFun he 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
  · have := congrFun he 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

private theorem corr2_first : setCorrelation Finset.univ (eigenFamily2 0) track2 = 0 := by
  simp [setCorrelation, centeredInner, Finset.expect_eq_sum_div_card, eigenFamily2, track2]

private theorem corr2_second : setCorrelation Finset.univ (eigenFamily2 1) track2 = -1 := by
  have h1 : centeredInner Finset.univ (eigenFamily2 1) (eigenFamily2 1) = 2 := by
    norm_num [centeredInner, Finset.expect_eq_sum_div_card, eigenFamily2]
  have h2 : centeredInner Finset.univ track2 track2 = 9 / 2 := by
    norm_num [centeredInner, Finset.expect_eq_sum_div_card, track2]
  have h3 : centeredInner Finset.univ (eigenFamily2 1) track2 = -3 := ci2_pos
  have hs : √(2 : ℝ) * √(9 / 2) = 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (9 / 2) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [setCorrelation, h1, h2, h3, hs]
  norm_num

/-- In the family `![1, 1], ![1, -1]`, the second member has absolute correlation `1` with the
track and the first `0`, so the selected profile is the phased second member `![-1, 1]`. -/
example : IsPhasedCompartmentProfile contacts2 Finset.univ track2 eigenFamily2 ![-1, 1] := by
  refine ⟨fun k => ?_, 1, fun l => ?_, phase2.symm⟩
  · fin_cases k
    · refine ⟨fun h => by simpa [eigenFamily2] using congrFun h 0, 2, ?_⟩
      rw [oe2]
      ext i
      fin_cases i <;> simp [eigenFamily2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · refine ⟨fun h => by simpa [eigenFamily2] using congrFun h 0, 0, ?_⟩
      rw [oe2]
      ext i
      fin_cases i <;> simp [eigenFamily2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases l
    · simp only [Fin.zero_eta, corr2_first, corr2_second]
      norm_num
    · exact le_rfl

/-- The phased first member `![1, 1]` (the eigenvector of the largest eigenvalue) is not the
selected profile. -/
example : ¬ IsPhasedCompartmentProfile contacts2 Finset.univ track2 eigenFamily2 ![1, 1] := by
  rintro ⟨-, k, hk, hx⟩
  fin_cases k
  · have := hk 1
    simp only [Fin.zero_eta, corr2_first, corr2_second] at this
    norm_num at this
  · have h : phaseBy Finset.univ track2 (eigenFamily2 1) = ![-1, 1] := phase2
    simp only [Fin.mk_one, h] at hx
    have := congrFun hx 0
    norm_num at this

private theorem corr4_wide :
    setCorrelation Finset.univ ![(1 : ℝ), 1, -1, -1] track4 = 2 / (2 * √2) := by
  have h1 : centeredInner Finset.univ ![(1 : ℝ), 1, -1, -1] ![1, 1, -1, -1] = 4 := by
    norm_num [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four]
  have h2 : centeredInner Finset.univ track4 track4 = 2 := by
    norm_num [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four, track4]
  have h3 : centeredInner Finset.univ ![(1 : ℝ), 1, -1, -1] track4 = 2 := by
    norm_num [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four, track4]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [setCorrelation, h1, h2, h3, h4]

private theorem corr4_narrow : setCorrelation Finset.univ ![(1 : ℝ), -1, 0, 0] track4 = 1 / 2 := by
  have h1 : centeredInner Finset.univ ![(1 : ℝ), -1, 0, 0] ![1, -1, 0, 0] = 2 := by
    norm_num [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four]
  have h2 : centeredInner Finset.univ track4 track4 = 2 := by
    norm_num [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four, track4]
  have h3 : centeredInner Finset.univ ![(1 : ℝ), -1, 0, 0] track4 = 1 := by
    simp [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four, track4]
  rw [setCorrelation, h1, h2, h3, Real.mul_self_sqrt (by norm_num)]

private theorem half_lt_corr4_wide : (1 : ℝ) / 2 < 2 / (2 * √2) := by
  have hs : √(2 : ℝ) < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- The family `![1, 1, -1, -1], ![1, -1, 0, 0]` is in phasing order for the track
`![1, 0, -1, 0]`. -/
example : IsPhasingOrder Finset.univ track4 ![![1, 1, -1, -1], ![1, -1, 0, 0]] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact le_rfl
  · change |setCorrelation Finset.univ ![(1 : ℝ), -1, 0, 0] track4| ≤
      |setCorrelation Finset.univ ![(1 : ℝ), 1, -1, -1] track4|
    rw [corr4_narrow, corr4_wide, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
    exact half_lt_corr4_wide.le
  · exact absurd hab (by decide)
  · exact le_rfl

/-- The reversed family is not in phasing order. -/
example : ¬ IsPhasingOrder Finset.univ track4 ![![1, -1, 0, 0], ![1, 1, -1, -1]] := by
  intro h
  have h01 := h (show (0 : Fin 2) ≤ 1 by decide)
  change |setCorrelation Finset.univ ![(1 : ℝ), 1, -1, -1] track4| ≤
    |setCorrelation Finset.univ ![(1 : ℝ), -1, 0, 0] track4| at h01
  rw [corr4_narrow, corr4_wide, abs_of_pos (by norm_num), abs_of_pos (by positivity)] at h01
  exact absurd h01 (not_le.2 half_lt_corr4_wide)

/-! ### Saddles -/

private theorem oeAsym : observedOverExpected contactsAsym Finset.univ = !![1, 1; 3, 1] := by
  have p0 : offsetPairs (Finset.univ : Finset (Fin 2)) 0 = {(0, 0), (1, 1)} := by decide
  have p1 : offsetPairs (Finset.univ : Finset (Fin 2)) 1 = {(0, 1)} := by decide
  have e0 : offsetMean contactsAsym Finset.univ 0 = 2 := by
    rw [offsetMean, p0]
    norm_num [contactsAsym]
  have e1 : offsetMean contactsAsym Finset.univ 1 = 1 := by
    rw [offsetMean, p1]
    simp [contactsAsym]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [observedOverExpected, divOffsetMean, e0, e1] <;>
    norm_num [contactsAsym]

/-- With classes `0, 1`, the saddle of `contactsAsym` at `(0, 1)` is its observed-over-expected
value `1` at `(0, 1)`. -/
example : saddle contactsAsym Finset.univ ![(0 : Fin 2), 1] 0 1 = 1 := by
  rw [saddle, classBlockMean, oeAsym,
    show classBlockPairs Finset.univ ![(0 : Fin 2), 1] 0 1 = {((0 : Fin 2), (1 : Fin 2))} by
      decide]
  simp

/-- At `(1, 0)` the saddle is `3`: the first class indexes rows. -/
example : saddle contactsAsym Finset.univ ![(0 : Fin 2), 1] 1 0 = 3 := by
  rw [saddle, classBlockMean, oeAsym,
    show classBlockPairs Finset.univ ![(0 : Fin 2), 1] 1 0 = {((1 : Fin 2), (0 : Fin 2))} by
      decide]
  simp

/-- With the classes `0, 1, 1, 0`, the saddle of `contacts4` at classes `0, 1` averages the
observed-over-expected values `1, 3 / 2, 1, 7 / 4` at `(0, 1), (0, 2), (3, 1), (3, 2)`. -/
example : saddle contacts4 valid4 classes4 0 1 = 21 / 16 := by
  have d01 : ((1 : Fin 4) : ℤ) - ((0 : Fin 4) : ℤ) = 1 := by decide
  have d02 : ((2 : Fin 4) : ℤ) - ((0 : Fin 4) : ℤ) = 2 := by decide
  have d31 : ((1 : Fin 4) : ℤ) - ((3 : Fin 4) : ℤ) = -2 := by decide
  have d32 : ((2 : Fin 4) : ℤ) - ((3 : Fin 4) : ℤ) = -1 := by decide
  have e1 : offsetMean contacts4 valid4 1 = 4 := expected4_one
  have e2 : offsetMean contacts4 valid4 2 = 2 := expected4_two
  have hc : ({(0, 1), (0, 2), (3, 1), (3, 2)} : Finset (Fin 4 × Fin 4)).card = 4 := by decide
  rw [saddle, classBlockMean,
    show classBlockPairs Finset.univ classes4 0 1 = {(0, 1), (0, 2), (3, 1), (3, 2)} by decide,
    hc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [observedOverExpected, divOffsetMean, Matrix.of_apply, d01, d02, d31, d32]
  rw [show (1 : ℤ).natAbs = 1 from rfl, show (2 : ℤ).natAbs = 2 from rfl,
    show (-2 : ℤ).natAbs = 2 from rfl, show (-1 : ℤ).natAbs = 1 from rfl, e1, e2]
  norm_num [contacts4]

/-- A family with a zero member has no selected profile, although `0` satisfies the eigenvector
equation of every matrix. -/
example : ¬ IsPhasedCompartmentProfile contacts2 Finset.univ track2 ![![1, -1], 0] ![-1, 1] := by
  rintro ⟨hu, -⟩
  exact (hu 1).1 (by simp)

/-- A family with a member that is not an eigenvector has no selected profile: `![0, 1]` is not an
eigenvector of the all-ones map, although its absolute correlation `1` with the track ties with
that of `![1, -1]`. -/
example :
    ¬ IsPhasedCompartmentProfile contacts2 Finset.univ track2 ![![1, -1], ![0, 1]] ![-1, 1] := by
  rintro ⟨hu, -⟩
  obtain ⟨-, μ, he⟩ := hu 1
  rw [oe2] at he
  have h0 := congrFun he 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- The zero vector is not a compartment profile, although it satisfies the eigenvector equation. -/
example : ¬ IsCisCompartmentProfile contacts2 Finset.univ track2 0 := by
  rintro ⟨v, μ, hv, -, hx⟩
  rcases phaseBy_eq_or_eq_neg Finset.univ v track2 with h | h <;> rw [h] at hx
  · exact hv hx.symm
  · exact hv (neg_eq_zero.mp hx.symm)

/-- With the negatively correlated first member `![-1, -1, 1, 1]` (correlation `-1 / √2`), the
family is still in phasing order: the order compares absolute correlations. -/
example : IsPhasingOrder Finset.univ track4 ![![-1, -1, 1, 1], ![1, -1, 0, 0]] := by
  have hneg : setCorrelation Finset.univ ![(-1 : ℝ), -1, 1, 1] track4 = -(2 / (2 * √2)) := by
    rw [show ![(-1 : ℝ), -1, 1, 1] = -![1, 1, -1, -1] by ext i; fin_cases i <;> simp,
      setCorrelation_neg_left, corr4_wide]
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact le_rfl
  · change |setCorrelation Finset.univ ![(1 : ℝ), -1, 0, 0] track4| ≤
      |setCorrelation Finset.univ ![(-1 : ℝ), -1, 1, 1] track4|
    rw [corr4_narrow, hneg, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
    exact half_lt_corr4_wide.le
  · exact absurd hab (by decide)
  · exact le_rfl

end DomainsTest.Biology.Omics.HiCContactMapSummaries

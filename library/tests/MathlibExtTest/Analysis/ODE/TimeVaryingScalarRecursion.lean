/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.TimeVaryingScalarRecursion

/-!
# Tests for scalar linear recursions with time-varying multipliers

Concrete checks of `MathlibExt.Analysis.ODE.TimeVaryingScalarRecursion` on the recursion
`x 0 = 6`, `x (k + 1) = a k * x k` with alternating multipliers `a = 1/2, 1/3, 1/2, …`
(`x = 6, 3, 1, 1/2, …`), on a recursion with a negative multiplier, and on constant random
multipliers under a point mass. The negative examples show that the multiplier order in the
closed form matters, that the geometric bound needs a rate covering every multiplier, and that
multipliers equal to `1` do not give the strict drop.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open MathlibExt.Analysis.ODE.TimeVaryingScalarRecursion

namespace MathlibExtTest.Analysis.ODE.TimeVaryingScalarRecursion

/-- **Alternating test multipliers.** `alt j = 1/2` for even `j` and `alt j = 1/3` for odd `j`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1 (time-varying factors `f(i)`).
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def alt (j : ℕ) : ℝ := if j % 2 = 0 then 1 / 2 else 1 / 3

/-- **Test recursion with alternating multipliers.** `xs 0 = 6` and
`xs (k + 1) = alt k * xs k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def xs : ℕ → ℝ
  | 0 => 6
  | k + 1 => alt k * xs k

/-- **Test recursion with a negative multiplier.** `ys 0 = 4` and `ys (k + 1) = -(1/2) * ys k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def ys : ℕ → ℝ
  | 0 => 4
  | k + 1 => -(1 / 2) * ys k

private theorem xs_succ (k : ℕ) : xs (k + 1) = alt k * xs k := rfl

private theorem alt_mem (j : ℕ) : alt j ∈ Set.Ico 0 1 := by
  unfold alt
  split_ifs <;> constructor <;> norm_num

private theorem abs_alt_le (j : ℕ) : |alt j| ≤ 1 / 2 := by
  unfold alt
  split_ifs <;> norm_num [abs_of_pos]

/-- Direct values of the fixtures. -/
example : xs 1 = 3 ∧ xs 2 = 1 ∧ xs 3 = 1 / 2 ∧ ys 2 = 1 ∧ alt 4 = 1 / 2 ∧ alt 5 = 1 / 3 := by
  norm_num [xs, ys, alt]

/-- The closed form at `k = 3`: `6 * (1/2 * 1/3 * 1/2) = 1/2`. -/
example : xs 0 * ∏ j ∈ range 3, alt j = 1 / 2 := by
  rw [← eq_mul_prod_range xs_succ 3]
  norm_num [xs, alt]

/-- The multipliers must be taken in order: shifting them by one gives `6 / 18 = 1/3`. -/
example : xs 3 ≠ xs 0 * ∏ j ∈ range 3, alt (j + 1) := by
  norm_num [xs, alt, prod_range_succ]

/-- The geometric bound with rate `1/2`. -/
example : |xs 4| ≤ 6 * (1 / 2) ^ 4 := by
  have h := abs_le_abs_mul_pow xs_succ abs_alt_le 4
  norm_num [xs] at h ⊢
  linarith

/-- A rate smaller than one of the multipliers fails: `xs 1 = 3 > 6 * (1/3)`. -/
example : ¬ |xs 1| ≤ |xs 0| * (1 / 3) ^ 1 := by
  norm_num [xs, alt]

example : 0 < xs 5 :=
  pos_of_pos xs_succ (by norm_num [xs]) (fun j => (alt_mem j).1.lt_of_ne
    (by unfold alt; split_ifs <;> norm_num)) 5

example : xs 1 < xs 0 := lt_of_mem_Ico xs_succ (by norm_num [xs]) alt_mem le_rfl

example : xs 7 ≤ xs 0 :=
  le_of_mem_Icc xs_succ (by norm_num [xs]) (fun j => ⟨(alt_mem j).1, (alt_mem j).2.le⟩) 7

/-- With every multiplier equal to `1`, the bound `x k ≤ x 0` holds with equality, so the
strict drop of `lt_of_mem_Ico` needs multipliers less than `1`. -/
example : (fun _ : ℕ => (5 : ℝ)) 3 ≤ (fun _ : ℕ => (5 : ℝ)) 0 ∧
    ¬ (fun _ : ℕ => (5 : ℝ)) 3 < (fun _ : ℕ => (5 : ℝ)) 0 :=
  ⟨le_of_mem_Icc (x := fun _ => 5) (a := fun _ => 1) (fun _ => by norm_num) (by norm_num)
    (fun _ => ⟨zero_le_one, le_rfl⟩) 3, lt_irrefl _⟩

example : Tendsto xs atTop (𝓝 0) := tendsto_zero xs_succ abs_alt_le (by norm_num)

example : Summable xs := summable xs_succ abs_alt_le (by norm_num)

/-- The partial sum `6 + 3 + 1 = 10` is at most `6 / (1 - 1/2) = 12`. -/
example : ∑ j ∈ range 3, |xs j| ≤ 12 := by
  have h := sum_range_abs_le xs_succ abs_alt_le (by norm_num) 3
  norm_num [xs] at h ⊢
  linarith

/-- The partial sum `6 + 3 + 1 = 10` exceeds `6 / (1 - 1/3) = 9`, so the rate must cover every
multiplier. -/
example : ¬ ∑ j ∈ range 3, |xs j| ≤ |xs 0| / (1 - 1 / 3) := by
  norm_num [xs, alt, sum_range_succ, abs_of_pos]

example : ys 3 = -(1 / 2) ∧ Tendsto ys atTop (𝓝 0) :=
  ⟨by norm_num [ys], tendsto_zero (x := ys) (a := fun _ => -(1 / 2)) (fun _ => rfl)
    (ρ := 1 / 2) (fun _ => by norm_num [abs_of_pos]) (by norm_num)⟩

private theorem iIndepFun_unit {ι : Type*} (f : ι → Unit → ℝ) :
    iIndepFun f (Measure.dirac ()) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  simp [Set.indicator_apply, Finset.prod_boole]

/-- Constant multipliers `3/2` under a point mass: the theorem gives `(3/2) ^ 3`, which agrees
with the direct value of the integral. -/
example : ∫ ω, ∏ j ∈ range 3, (fun (_ : ℕ) (_ : Unit) => (3 / 2 : ℝ)) j ω ∂Measure.dirac () =
    27 / 8 := by
  rw [integral_prod_range_eq_pow (m := 3 / 2) (iIndepFun_unit _) (fun _ => measurable_const)
    (fun _ => by simp)]
  norm_num

example : ∫ ω, ∏ j ∈ range 3, (fun (_ : ℕ) (_ : Unit) => (3 / 2 : ℝ)) j ω ∂Measure.dirac () =
    27 / 8 := by
  simp
  norm_num

/-- A random recursion with constant multiplier `3/2` started at `2`: mean `2 * (3/2) ^ 2`. -/
example : ∫ ω, (fun (k : ℕ) (_ : Unit) => 2 * (3 / 2 : ℝ) ^ k) 2 ω ∂Measure.dirac () = 9 / 2 := by
  rw [integral_eq_mul_pow (M := fun _ _ => 3 / 2) (m := 3 / 2) (X := fun k _ => 2 * (3 / 2 : ℝ) ^ k)
    (c := 2) (iIndepFun_unit _) (fun _ => measurable_const)
    (fun _ => by simp) (fun _ => by simp) (fun k _ => by ring)]
  norm_num

end MathlibExtTest.Analysis.ODE.TimeVaryingScalarRecursion

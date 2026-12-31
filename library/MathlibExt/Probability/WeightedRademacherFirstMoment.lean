/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.RademacherEnfloType.Cube
import MathlibExt.Analysis.Fourier.AntipodalWalsh
import MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Expect

/-!
# First absolute moment of a weighted Rademacher sum

For independent fair signs $\varepsilon_j$ and real weights $v_j$, the mean absolute value of
$\sum_j \varepsilon_j v_j$ is at most its root mean square $\bigl(\sum_j v_j^2\bigr)^{1/2}$. How
much smaller can it be?

At most by the factor $\sqrt 2$:
$\bigl(\sum_j v_j^2\bigr)^{1/2} \le \sqrt 2\, \mathbb{E}\,|\sum_j \varepsilon_j v_j|$ for every
$k \ge 0$ and every real $v$.

* `sqrt_sum_sq_le_sqrt_two_mul_integral_abs`: for every $k \ge 0$ and every $v \in \mathbb{R}^k$,
  zero included,
  $\bigl(\sum_j v_j^2\bigr)^{1/2} \le \sqrt 2\, \mathbb{E}\,|\sum_j \varepsilon_j v_j|$ under the
  product law of independent fair signs.

## References

F. Bach, *Learning Theory from First Principles*, MIT Press, 2024.

A. De, I. Diakonikolas and R. A. Servedio, *A Robust Khintchine Inequality, and Algorithms for
Computing Optimal Constants in Fourier Analysis and High-Dimensional Geometry*, SIAM Journal on
Discrete Mathematics 30 (2016).

R. Latała and K. Oleszkiewicz, *On the best constant in the Khinchin–Kahane inequality*, Studia
Mathematica 109 (1994).

S. J. Szarek, *On the best constants in the Khinchin inequality*, Studia Mathematica 58 (1976).
-/

@[expose] public section

open MeasureTheory Finset BooleanCube
open scoped BigOperators
open MathlibExt.Analysis.RademacherEnfloTypeWanted.RademacherEnfloType

namespace MathlibExt.Probability.WeightedRademacherFirstMoment

-- Boolean values as signs: true is the sign 1 and false the sign -1.
private def boolSign : Bool ≃ ({-1, 1} : Set ℤ) where
  toFun b := if b then ⟨1, by simp⟩ else ⟨-1, by simp⟩
  invFun s := decide ((s : ℤ) = 1)
  left_inv b := by cases b <;> rfl
  right_inv s := by
    obtain ⟨s, hs | hs⟩ := s
    · subst hs
      rfl
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      rfl

-- The real value of the sign of a Boolean value is its cube value.
private lemma signReal_boolSign (b : Bool) : signReal (boolSign b) = cubeVal b := by
  cases b <;> simp [boolSign, signReal]

/-- **For a nonnegative function $f$ on the sign vectors $\{-1, 1\}^k$, its expectation under the
product Rademacher distribution is its average $2^{-k} \sum_\varepsilon f(\varepsilon)$.**

Source: derived here. -/
theorem integral_eq_sum_div {k : ℕ} (f : (Fin k → ({-1, 1} : Set ℤ)) → ℝ)
    (hf : ∀ ε, 0 ≤ f ε) :
    ∫ ε, f ε ∂rademacherProductDistribution (Fin k) = (∑ ε, f ε) / 2 ^ k := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf)
    Measurable.of_discrete.aestronglyMeasurable, lintegral_rademacherProductDistribution,
    ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  simp only [ENNReal.toReal_ofReal (hf _)]
  rw [div_eq_inv_mul]

-- The weighted sign sum on the Boolean cube.
private noncomputable def signSum {k : ℕ} (v : Fin k → ℝ) (x : BoolCube k) : ℝ :=
  ∑ j, cubeVal (x j) * v j

-- Flipping coordinate `i` changes the weighted sign sum by `2 v i` in absolute value.
private lemma abs_signSum_sub_flip {k : ℕ} (v : Fin k → ℝ) (x : BoolCube k) (i : Fin k) :
    |signSum v x - signSum v (flipCoord x i)| = 2 * |v i| := by
  have h : signSum v x - signSum v (flipCoord x i) = 2 * (cubeVal (x i) * v i) := by
    rw [signSum, signSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [flipCoord_apply_self, cubeVal_not]
      ring
    · intro j _ hj
      rw [flipCoord_apply_of_ne x hj, sub_self]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h, abs_mul, abs_mul, abs_cubeVal, abs_two, one_mul]

-- The mean square of the weighted sign sum is the sum of the squared weights.
private lemma expect_sq_signSum {k : ℕ} (v : Fin k → ℝ) :
    𝔼 x, |signSum v x| ^ 2 = ∑ j, v j ^ 2 := by
  have h := MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.sum_rademacher_sq_real k v
  have hterm : ∀ x : BoolCube k, |signSum v x| ^ 2 = (∑ i, (if x i then v i else -v i)) ^ 2 := by
    intro x
    rw [sq_abs, signSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  rw [expect_eq_sum_div_two_pow]
  simp only [hterm]
  rw [h]
  field_simp

-- Each influence of the absolute sign sum is at most the squared weight.
private lemma boolInfluence_abs_signSum_le {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    boolInfluence (fun x => |signSum v x|) i ≤ v i ^ 2 := by
  rw [boolInfluence]
  calc 𝔼 x, ((|signSum v x| - |signSum v (flipCoord x i)|) / 2) ^ 2
      ≤ 𝔼 _x : BoolCube k, v i ^ 2 := by
        refine Finset.expect_le_expect fun x _ => ?_
        have h1 := abs_abs_sub_abs_le_abs_sub (signSum v x) (signSum v (flipCoord x i))
        rw [abs_signSum_sub_flip] at h1
        have h2 : |(|signSum v x| - |signSum v (flipCoord x i)|) / 2| ≤ |v i| := by
          rw [abs_div, abs_two]
          linarith
        calc ((|signSum v x| - |signSum v (flipCoord x i)|) / 2) ^ 2
            = |(|signSum v x| - |signSum v (flipCoord x i)|) / 2| ^ 2 := (sq_abs _).symm
          _ ≤ |v i| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = v i ^ 2 := sq_abs _
    _ = v i ^ 2 := Finset.expect_const Finset.univ_nonempty _

-- The absolute sign sum has no Fourier weight on the sets of odd size.
private lemma boolFourierCoeff_abs_signSum_odd {k : ℕ} (v : Fin k → ℝ) (S : Finset (Fin k))
    (hS : Odd S.card) : boolFourierCoeff k (fun x => |signSum v x|) S = 0 := by
  have heven : (fun x : BoolCube k => |signSum v (fun i => !(x i))|) =
      fun x => |signSum v x| := by
    funext x
    have : signSum v (fun i => !(x i)) = -signSum v x := by
      simp only [signSum, cubeVal_not, neg_mul, Finset.sum_neg_distrib]
    rw [this, abs_neg]
  have h := coeff_flip_all (fun x => |signSum v x|) S
  rw [heven, hS.neg_one_pow] at h
  linarith

/-- **For independent fair signs $\varepsilon_1, \dots, \varepsilon_k$ and every real vector $v$,
zero included,
$\bigl(\sum_j v_j^2\bigr)^{1/2} \le \sqrt 2\, \mathbb{E}\,\bigl|\sum_j \varepsilon_j v_j\bigr|$.**
Let $k \ge 0$ and $v = (v_1, \dots, v_k)$ a vector of real numbers, and let
$\varepsilon_1, \dots, \varepsilon_k$ be independent signs, each equal to $1$ or $-1$ with
probability $1/2$. Then

$$\Bigl(\sum_{j=1}^{k} v_j^2\Bigr)^{1/2} \le
  \sqrt{2}\; \mathbb{E}\,\Bigl|\sum_{j=1}^{k} \varepsilon_j v_j\Bigr|.$$

For $v = 0$, and in particular for $k = 0$, both sides are $0$.

Source: in substance, the inequality with the constant $\sqrt 2$, which is the best one, is in S. J.
Szarek, *On the best constants in the Khinchin inequality*, Studia Mathematica 58 (1976); it is also
in F. Bach, *Learning Theory from First Principles*, MIT Press, 2024. The proof with Fourier
coefficients on the cube is, in substance, that of R. Latała and K. Oleszkiewicz, *On the best
constant in the Khinchin–Kahane inequality*, Studia Mathematica 109 (1994), followed here in its
form for unit vectors in A. De, I. Diakonikolas and R. A. Servedio, *A Robust Khintchine Inequality,
and Algorithms for Computing Optimal Constants in Fourier Analysis and High-Dimensional Geometry*,
SIAM Journal on Discrete Mathematics 30 (2016). Derived here: the case $k = 0$. -/
theorem sqrt_sum_sq_le_sqrt_two_mul_integral_abs {k : ℕ} (v : Fin k → ℝ) :
    √(∑ j, v j ^ 2) ≤
      √2 * ∫ ε, |∑ j, signReal (ε j) * v j| ∂rademacherProductDistribution (Fin k) := by
  -- The mean of the absolute sum as an average over the Boolean cube.
  have hmean : ∫ ε, |∑ j, signReal (ε j) * v j| ∂rademacherProductDistribution (Fin k) =
      𝔼 x, |signSum v x| := by
    rw [integral_eq_sum_div _ fun _ => abs_nonneg _, expect_eq_sum_div_two_pow]
    congr 1
    refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ => boolSign) _ _ fun x => ?_).symm
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, signReal_boolSign, signSum]
  rw [hmean]
  set F : BoolCube k → ℝ := fun x => |signSum v x| with hF
  have hm : 0 ≤ 𝔼 x, F x := Finset.expect_nonneg fun x _ => abs_nonneg _
  -- The variance is at most half the total influence, which is at most the sum of squares.
  have hvar : boolVariance F ≤ (∑ j, v j ^ 2) / 2 := by
    have hI : boolTotalInfluence F ≤ ∑ j, v j ^ 2 :=
      Finset.sum_le_sum fun i _ => boolInfluence_abs_signSum_le v i
    have hle : boolVariance F ≤ boolTotalInfluence F / 2 := by
      rw [boolVariance_eq_sum_sq, boolTotalInfluence_eq_sum_card_mul_sq, Finset.sum_filter,
        Finset.sum_div]
      refine Finset.sum_le_sum fun S _ => ?_
      split_ifs with hS
      · rcases Nat.even_or_odd S.card with he | ho
        · have h2 : (2 : ℝ) ≤ S.card := by
            have hpos := hS.card_pos
            obtain ⟨m, hm⟩ := he
            have : 2 ≤ S.card := by omega
            exact_mod_cast this
          have := sq_nonneg (boolFourierCoeff k F S)
          nlinarith
        · rw [boolFourierCoeff_abs_signSum_odd v S ho]
          simp
      · have := sq_nonneg (boolFourierCoeff k F S)
        positivity
    linarith
  have hsq : 𝔼 x, F x ^ 2 = ∑ j, v j ^ 2 := expect_sq_signSum v
  rw [boolVariance_eq_expect_sq_sub_sq, hsq] at hvar
  have h2 : ∑ j, v j ^ 2 ≤ 2 * (𝔼 x, F x) ^ 2 := by linarith
  calc √(∑ j, v j ^ 2) ≤ √(2 * (𝔼 x, F x) ^ 2) := Real.sqrt_le_sqrt h2
    _ = √2 * 𝔼 x, F x := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hm]

end MathlibExt.Probability.WeightedRademacherFirstMoment

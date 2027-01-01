/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Calibration of an anonymous exceptional sample

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, p. 24; §3.5.4, moments of sample counts, pp. 68–69. Vadhan
considers independent samples and their moments. The exceptional-draw model and recovery from
three count statistics are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ShuffledExceptionalDrawCalibration

/-- **Anonymous count statistics for one exceptional trial.** With exceptional
positive probability $p$ and $k$ background probabilities $q$, record the expected count
and the expected numbers of ordered distinct positive pairs and triples. Within a batch all
trials are independent. For a categorical batch apply this table separately to each label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, p. 24; §3.5.4, moments of sample counts, pp. 68–69. Vadhan
studies independent samples and second moments. The three anonymous count readouts are defined
here. -/
def readout (k p q : ℝ) : ℝ × ℝ × ℝ :=
  (p+k*q,2*k*p*q+k*(k-1)*q^2,3*k*(k-1)*p*q^2+k*(k-1)*(k-2)*q^3)

/-- **Three moments identify the exceptional and background laws.** In a shuffled
batch containing one exceptional draw and at least two independent draws from a common
background law, the first three factorial moments of the count of each letter recover its
probabilities in both laws. After the first two moments only, the exceptional-minus-background
difference can reverse sign while the pooled mean stays fixed. This ambiguity occurs for
strictly interior probabilities; the third moment distinguishes the sign unless it is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, p. 24; §3.5.4, moments of sample counts, pp. 68–69. Vadhan
discusses independent oracle samples and moment calculations. Recovery of the exceptional draw
from unordered count statistics is proved here. -/
theorem identify (n : ℕ) (many : 2 ≤ n) :
    let k : ℝ := n; let m := k+1
    (∀ p q u v : ℝ,readout k p q=readout k u v ↔ p=u ∧ q=v) ∧
      (∀ p q : ℝ,let z := readout k p q; let d := p-q
        z.1^2-m*(z.1^2-z.2.1)= -k*d^2 ∧
        m^2*(z.1^3-3*z.1*z.2.1/2+z.2.2/2)-3*m*z.1*(z.1^2-z.2.1)+2*z.1^3=k*(k-1)*d^3) ∧
      ∃ p q u v : ℝ,p∈Set.Ioo (0:ℝ) 1 ∧ q∈Set.Ioo (0:ℝ) 1 ∧ u∈Set.Ioo (0:ℝ) 1 ∧ v∈Set.Ioo (0:ℝ) 1 ∧
        p≠u ∧ (readout k p q).1=(readout k u v).1 ∧ (readout k p q).2.1=(readout k u v).2.1 := by
  intro k m
  have big : (2:ℝ) ≤ k := by dsimp [k]; exact_mod_cast many
  have pos : 0 < k*(k-1) := mul_pos (by linarith) (by linarith)
  let cube := fun z : ℝ × ℝ × ℝ ↦ m^2*(z.1^3-3*z.1*z.2.1/2+z.2.2/2)-3*m*z.1*(z.1^2-z.2.1)+2*z.1^3
  have calcC (p q : ℝ) : cube (readout k p q)=k*(k-1)*(p-q)^3 := by dsimp [cube,m,readout]; ring
  refine ⟨?_,fun p q ↦ ⟨by dsimp [readout,m]; ring,calcC p q⟩,?_⟩
  · intro p q u v; constructor
    · intro obs; have e := congrArg cube obs; rw [calcC,calcC] at e
      have diff := (show Odd (3:ℕ) by decide).strictMono_pow.injective (mul_left_cancel₀ pos.ne' e)
      have mean := congrArg Prod.fst obs; change p+k*q=u+k*v at mean
      have zero : (k+1)*(q-v)=0 := by linear_combination mean-diff
      have same := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (by linarith))
      exact ⟨by linarith only [diff,same],same⟩
    · rintro ⟨rfl,rfl⟩; rfl
  · let h := 1/(4*(k+1)); have small : 0 < h := div_pos one_pos (by linarith)
    have scale : h*(k+1)=1/4 := by dsimp [h]; field_simp [show k+1≠0 by linarith]
    refine ⟨1/2+k*h,1/2-h,1/2-k*h,1/2+h,?_,?_,?_,?_,?_,?_,?_⟩
    · constructor <;> nlinarith only [scale,small,mul_pos (by linarith : 0 < k) small]
    · constructor <;> nlinarith only [scale,small,mul_pos (by linarith : 0 < k) small]
    · constructor <;> nlinarith only [scale,small,mul_pos (by linarith : 0 < k) small]
    · constructor <;> nlinarith only [scale,small,mul_pos (by linarith : 0 < k) small]
    · intro eq; linarith only [eq,mul_pos (by linarith : 0 < k) small]
    · dsimp [readout]; ring
    · dsimp [readout]; ring

end MathlibExt.Probability.ShuffledExceptionalDrawCalibration

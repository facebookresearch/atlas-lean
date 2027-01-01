/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.AdversarialLinearLosses
import MathlibExt.Probability.EXP3
import Mathlib.Tactic.FinCases

/-!
# Tests for adversarial bandits with linear losses

* Exact numbers on the two arms $1$ and $-1$ of a line with the uniform design: in the first round
  every arm has probability $1/2$, and after the first arm is played with the loss $1/2$ the
  estimated losses are $1/2$ and $-1/2$.
* The tuned bound on the two sign arms, $2 \sqrt{3 n \log 2}$, and its value $0$ for $n = 0$.
* One arm: the tuned bound is $0$.
* A hundred arms with the features $i/99$ on a line: the design on the last arm has every
  sensitivity at most $1$ and the tuned bound is $2 \sqrt{3 n \log 100}$; the arms span the line,
  and the theorem on designs of sensitivities at most $d$ gives the same bound for a design that it
  provides.
* Unit vectors: for probabilities that are all nonzero, the estimate is the importance-weighted
  estimate of Exp3, for positive design weights item 2 of the estimate theorem gives its weighted
  identity, which is its unbiasedness when the design weights sum to $1$, and on three arms the
  uniform design has every sensitivity $3$ and gives the bound
  $(1 - 3\eta) \log 3 / \eta + 9 \eta n$ for $0 < \eta \le 1/3$ and $\gamma = 3\eta$.
* A design with information matrix $(1/d) I$ and features of Euclidean norm at most $1$: for $\eta d
  \le \gamma$ the regret is at most $2 \gamma n + \log k / \eta + \eta d n$.

The examples for arbitrary loss vectors assume the bounds on the losses, and the examples for a
range of parameters assume that range: $0 < \eta \le 1/3$ on three unit vectors, nonzero
probabilities for the importance-weighted estimate, positive design weights and $0 < \gamma \le 1$
for the weighted identity, and, for the design with information matrix $(1/d) I$, $k \ge 1$,
$d \ge 1$, that matrix, the bounds on the features, $\eta > 0$ and $\eta d \le \gamma$. The other
hypotheses of the theorems are proved.
-/

namespace CSLibExtTest.AdversarialLinearLosses

open Finset Matrix OptimalDesign Cslib.MachineLearning.Bandit.Adversarial
open Cslib.MachineLearning.Bandit.Adversarial.LinearLosses

/-! ### A design whose information matrix is a multiple of the identity -/

-- If the information matrix is `c • 1` with `c ≠ 0`, it is invertible and every sensitivity is
-- `(a_i ⬝ a_i) / c`.
private theorem sensitivity_of_eq_smul_one {k d : ℕ} {a : Fin k → Fin d → ℝ} {w : Fin k → ℝ}
    {c : ℝ} (h : informationMatrix a w = c • 1) (hc : c ≠ 0) :
    IsUnit (informationMatrix a w) ∧ ∀ i, sensitivity a w i = c⁻¹ * (a i ⬝ᵥ a i) := by
  have hinv : (informationMatrix a w)⁻¹ = c⁻¹ • 1 := by
    rw [h]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 ?_, fun i ↦ ?_⟩
  · rw [h, det_smul, det_one, mul_one]
    exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ hc))
  · rw [sensitivity, hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### Two arms `1` and `-1` on a line -/

/-- The two features `1` and `-1` in dimension `1`. -/
noncomputable def signArms : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]

/-- The uniform design on two arms. -/
noncomputable def halfDesign : {w : Fin 2 → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by norm_num⟩

-- Every probability vector on the two sign arms has the information matrix `1`.
private theorem signArms_info (w : Fin 2 → ℝ) (hw : ∑ i, w i = 1) :
    informationMatrix signArms w = (1 : ℝ) • 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Fin.sum_univ_two] at hw
  simp [informationMatrix, Fin.sum_univ_two, signArms, hw]

-- For the uniform design every sensitivity is `1`.
private theorem signArms_sensitivity :
    IsUnit (informationMatrix signArms halfDesign.1) ∧
      ∀ i, sensitivity signArms halfDesign.1 i = 1 := by
  obtain ⟨h1, h2⟩ := sensitivity_of_eq_smul_one (signArms_info _ halfDesign.2.2) one_ne_zero
  refine ⟨h1, fun i ↦ ?_⟩
  rw [h2]
  fin_cases i <;> norm_num [signArms]

/-- Exact numbers: in the first round every exploration parameter and every learning rate give
the two sign arms the probability `1/2`. -/
example (γ : Set.Icc (0 : ℝ) 1) (η : ℝ) (h : Fin 0 → Fin 2 × ℝ) (i : Fin 2) :
    (designExp2 signArms halfDesign γ η 0 h i).toReal = 1 / 2 := by
  rw [designExp2_apply_toReal]
  simp [playProb, exp3HedgeProb, cumEstimate, halfDesign]
  ring

/-- Exact numbers: after the first arm is played and its loss `1/2` is observed, the
estimated losses of the two sign arms are `1/2` and `-1/2`. -/
example (γ η : ℝ) :
    cumEstimate signArms halfDesign.1 γ η 1 ![(0, 1 / 2)] = ![1 / 2, -1 / 2] := by
  have hP : ∑ i, playProb halfDesign.1 γ η 0 i = 1 := by
    simp [playProb, exp3HedgeProb, halfDesign]
    ring
  have hinv := signArms_info _ hP
  ext i
  simp only [cumEstimate, Pi.zero_apply, zero_add, lossEstimate, hinv]
  fin_cases i <;> norm_num [signArms]

/-- On the two sign arms with the uniform design, every sensitivity is `1`, so the tuned bound reads
`2 √(3 n log 2)` for every horizon `n` and every loss table with losses in `[-1, 1]`. -/
example (n : ℕ) (y : Fin n → Fin 1 → ℝ) (hy : ∀ t i, |signArms i ⬝ᵥ y t| ≤ 1) :
    lossRegret (designExp2 signArms halfDesign
        (Set.projIcc 0 1 zero_le_one (√(Real.log 2 / (3 * n)) * 1)) (√(Real.log 2 / (3 * n))))
      (fun t i ↦ signArms i ⬝ᵥ y t) ≤ 2 * √(3 * n * Real.log 2) := by
  have h := lossRegret_designExp2_tuned signArms halfDesign signArms_sensitivity.1 (g := 1)
    (fun i ↦ (signArms_sensitivity.2 i).le) y hy
  have e : ((1 : ℕ) : ℝ) + 2 * 1 = 3 := by norm_num
  rw [e, Nat.cast_ofNat] at h
  exact h

/-- With no rounds the regret of the tuned policy is at most `0`. -/
example (y : Fin 0 → Fin 1 → ℝ) :
    lossRegret (designExp2 signArms halfDesign
        (Set.projIcc 0 1 zero_le_one (√(Real.log 2 / (3 * (0 : ℕ))) * 1))
        (√(Real.log 2 / (3 * (0 : ℕ))))) (fun t i ↦ signArms i ⬝ᵥ y t) ≤ 0 := by
  have h := lossRegret_designExp2_tuned signArms halfDesign signArms_sensitivity.1 (g := 1)
    (fun i ↦ (signArms_sensitivity.2 i).le) y fun t ↦ t.elim0
  have e : ((1 : ℕ) : ℝ) + 2 * 1 = 3 := by norm_num
  rw [e, Nat.cast_ofNat] at h
  simpa using h

/-! ### One arm -/

/-- One arm with the feature `1` in dimension `1`. -/
noncomputable def oneArm : Fin 1 → Fin 1 → ℝ := ![![1]]

/-- The only design on one arm. -/
noncomputable def oneDesign : {w : Fin 1 → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp⟩

/-- With one arm the tuned bound is `0`: here `log 1 = 0`. -/
example (n : ℕ) (y : Fin n → Fin 1 → ℝ) (hy : ∀ t i, |oneArm i ⬝ᵥ y t| ≤ 1) :
    lossRegret (designExp2 oneArm oneDesign
        (Set.projIcc 0 1 zero_le_one (√(Real.log 1 / (3 * n)) * 1)) (√(Real.log 1 / (3 * n))))
      (fun t i ↦ oneArm i ⬝ᵥ y t) ≤ 0 := by
  have hinfo : informationMatrix oneArm oneDesign.1 = (1 : ℝ) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [informationMatrix, oneArm, oneDesign]
  obtain ⟨h1, h2⟩ := sensitivity_of_eq_smul_one hinfo one_ne_zero
  have h := lossRegret_designExp2_tuned oneArm oneDesign h1 (g := 1)
    (fun i ↦ by rw [h2]; fin_cases i; simp [oneArm]) y hy
  have e : ((1 : ℕ) : ℝ) + 2 * 1 = 3 := by norm_num
  rw [e, Nat.cast_one] at h
  simpa using h

/-! ### A hundred arms on a line -/

/-- A hundred arms on a line: arm `i` has the feature `i / 99` in dimension `1`. -/
noncomputable def lineArms : Fin 100 → Fin 1 → ℝ := fun i _ ↦ (i : ℝ) / 99

/-- The design that puts all its mass on the last arm, whose feature is `1`. -/
noncomputable def lastDesign : {w : Fin 100 → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
  ⟨fun i ↦ if i = 99 then 1 else 0, fun _ ↦ ite_nonneg zero_le_one le_rfl, by simp⟩

-- The last arm alone has the information matrix `1`, and every sensitivity is at most `1`.
private theorem lastDesign_sensitivity :
    IsUnit (informationMatrix lineArms lastDesign.1) ∧
      ∀ i, sensitivity lineArms lastDesign.1 i ≤ 1 := by
  have hinfo : informationMatrix lineArms lastDesign.1 = (1 : ℝ) • 1 := by
    rw [informationMatrix]
    simp only [lastDesign, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ext i j
    fin_cases i
    fin_cases j
    rw [vecMulVec_apply]
    norm_num [lineArms]
  obtain ⟨h1, h2⟩ := sensitivity_of_eq_smul_one hinfo one_ne_zero
  refine ⟨h1, fun i ↦ ?_⟩
  rw [h2]
  have hi : (i : ℝ) ≤ 99 := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  simp only [inv_one, one_mul, dotProduct, lineArms, Finset.univ_unique, Finset.sum_singleton]
  rw [div_mul_div_comm, div_le_one (by norm_num)]
  nlinarith

/-- On a hundred arms on a line, the design on the last arm has every sensitivity at most the
dimension `1`, and the tuned bound reads `2 √(3 n log 100)`. -/
example (n : ℕ) (y : Fin n → Fin 1 → ℝ) (hy : ∀ t i, |lineArms i ⬝ᵥ y t| ≤ 1) :
    lossRegret (designExp2 lineArms lastDesign
        (Set.projIcc 0 1 zero_le_one (√(Real.log 100 / (3 * n)) * 1))
        (√(Real.log 100 / (3 * n)))) (fun t i ↦ lineArms i ⬝ᵥ y t) ≤
      2 * √(3 * n * Real.log 100) := by
  have h := lossRegret_designExp2_tuned lineArms lastDesign lastDesign_sensitivity.1 (g := 1)
    lastDesign_sensitivity.2 y hy
  have e : ((1 : ℕ) : ℝ) + 2 * 1 = 3 := by norm_num
  rw [e, Nat.cast_ofNat] at h
  exact h

/-! ### Unit vectors: the ordinary bandit -/

/-- The unit vectors of `ℝ^k` as the features of `k` arms. -/
noncomputable def unitArms (k : ℕ) : Fin k → Fin k → ℝ := fun i ↦ Pi.single i 1

-- For unit vectors the information matrix is diagonal.
private theorem unitArms_info {k : ℕ} (w : Fin k → ℝ) :
    informationMatrix (unitArms k) w = diagonal w := by
  ext i j
  simp only [informationMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, unitArms,
    Pi.single_apply, smul_eq_mul, diagonal_apply, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte]
    exact sum_eq_zero fun l _ ↦ by split_ifs with h1 h2 <;> simp_all

-- For unit vectors and nonzero probabilities, the estimate is the importance-weighted estimate.
private theorem lossEstimate_unitArms {k : ℕ} (P l : Fin k → ℝ) (hP : ∀ j, P j ≠ 0)
    (b i : Fin k) :
    lossEstimate (unitArms k) P b (l b) i = MathlibExt.Probability.EXP3.lossEst P l b i := by
  have hinv : (informationMatrix (unitArms k) P)⁻¹ = diagonal fun j ↦ (P j)⁻¹ := by
    rw [unitArms_info]
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun j ↦ inv_mul_cancel₀ (hP j))
  rw [lossEstimate, hinv, MathlibExt.Probability.EXP3.lossEst]
  by_cases hbi : b = i
  · subst hbi
    simp [unitArms, div_eq_inv_mul]
  · simp [unitArms, hbi]

/-- For unit vectors and probabilities that are all nonzero, the estimate is the
importance-weighted estimate of Exp3: the loss of the played arm divided by its probability,
and `0` for the other arms. -/
example {k : ℕ} (P l : Fin k → ℝ) (hP : ∀ j, P j ≠ 0) (b i : Fin k) :
    lossEstimate (unitArms k) P b (l b) i = MathlibExt.Probability.EXP3.lossEst P l b i :=
  lossEstimate_unitArms P l hP b i

/-- The uniform design on three unit vectors. -/
noncomputable def thirdDesign : {w : Fin 3 → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
  ⟨fun _ ↦ 1 / 3, fun _ ↦ by norm_num, by norm_num⟩

/-- On three unit vectors with the uniform design every sensitivity is `3`, the number of arms,
so for `0 < η ≤ 1/3` and `γ = 3 η` the regret is at most `(1 - 3η) log 3 / η + 3 η n + 6 η n`:
with unit vectors the dimension is the number of arms. -/
example {η : ℝ} (hη : 0 < η) (hη3 : η ≤ 1 / 3) (n : ℕ) (y : Fin n → Fin 3 → ℝ)
    (hy : ∀ t i, |unitArms 3 i ⬝ᵥ y t| ≤ 1) :
    lossRegret (designExp2 (unitArms 3) thirdDesign ⟨3 * η, by constructor <;> linarith⟩ η)
      (fun t i ↦ unitArms 3 i ⬝ᵥ y t) ≤ (1 - 3 * η) * Real.log 3 / η + 3 * η * n + 6 * η * n := by
  have hinfo : informationMatrix (unitArms 3) thirdDesign.1 = (1 / 3 : ℝ) • 1 := by
    rw [unitArms_info]
    ext i j
    simp [diagonal_apply, Matrix.one_apply, thirdDesign]
  obtain ⟨h1, h2⟩ := sensitivity_of_eq_smul_one hinfo (by norm_num)
  have hs : ∀ j, η * sensitivity (unitArms 3) thirdDesign.1 j ≤ 3 * η := fun j ↦ by
    rw [h2]
    simp [unitArms]
    linarith
  have h := lossRegret_designExp2_le (unitArms 3) thirdDesign h1
    ⟨3 * η, by constructor <;> linarith⟩ hη hs y hy
  simp only [Nat.cast_ofNat] at h
  linarith

/-- For unit vectors and positive design weights, item 2 of the estimate theorem gives the identity
`∑_b P_b ℓ̂_b(i) = ℓ_i` for the importance-weighted estimate of Exp3 and the play weights `P`; when
the design weights sum to `1`, the `P_b` are the probabilities of the policy and this is the
unbiasedness of the estimate. -/
example {k : ℕ} {π : Fin k → ℝ} (hπ : ∀ i, 0 < π i) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (η : ℝ) (S l : Fin k → ℝ) (i : Fin k) :
    ∑ b, playProb π γ η S b * MathlibExt.Probability.EXP3.lossEst (playProb π γ η S) l b i =
      l i := by
  have hV : IsUnit (informationMatrix (unitArms k) π) := by
    rw [unitArms_info, isUnit_diagonal]
    exact Pi.isUnit_iff.2 fun j ↦ (hπ j).ne'.isUnit
  have h := (estimate_spec (unitArms k) (fun j ↦ (hπ j).le) hV hγ0 hγ1 η S l).2.1 i
  have hP : ∀ j, playProb π γ η S j ≠ 0 := fun j ↦ by
    have h1 : 0 ≤ (1 - γ) * exp3HedgeProb η S j := mul_nonneg (by linarith)
      (div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    have h2 : 0 < γ * π j := mul_pos hγ0 (hπ j)
    simp only [playProb]
    linarith
  simp only [unitArms, single_one_dotProduct] at h
  rw [← h]
  exact sum_congr rfl fun b _ ↦ by rw [← lossEstimate_unitArms _ l hP b i]

/-! ### Exploration in coordinates where the information matrix is `I / d` -/

/-- If the design has the information matrix `(1/d) I` and every feature has Euclidean norm at most
`1`, then every sensitivity is at most `d`; for `η d ≤ γ` the regret is at most `2 γ n + log k / η +
η d n`. -/
example {k d : ℕ} [NeZero k] [NeZero d] (a : Fin k → Fin d → ℝ)
    (π : {w : Fin k → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})
    (hJ : informationMatrix a π.1 = (d : ℝ)⁻¹ • 1) (ha : ∀ i, a i ⬝ᵥ a i ≤ 1)
    (γ : Set.Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) (hηγ : η * d ≤ γ) {n : ℕ}
    (y : Fin n → Fin d → ℝ) (hy : ∀ t i, |a i ⬝ᵥ y t| ≤ 1) :
    lossRegret (designExp2 a π γ η) (fun t i ↦ a i ⬝ᵥ y t) ≤
      2 * γ * n + Real.log k / η + η * d * n := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  obtain ⟨h1, h2⟩ := sensitivity_of_eq_smul_one hJ (inv_ne_zero hd)
  have hs : ∀ j, η * sensitivity a π.1 j ≤ γ := fun j ↦ by
    rw [h2, inv_inv]
    have := mul_le_mul_of_nonneg_left (ha j) (mul_nonneg hη.le (Nat.cast_nonneg d))
    nlinarith
  have h := lossRegret_designExp2_le a π h1 γ hη hs y hy
  have hL : 0 ≤ Real.log k / η :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne k)))) hη.le
  have e : (1 - (γ : ℝ)) * Real.log k / η = Real.log k / η - γ * (Real.log k / η) := by ring
  have := mul_nonneg γ.2.1 hL
  linarith

/-- The hundred arms on a line span the line, so a design with every sensitivity at most `1`
exists, and with it the bound `2 √(3 · 1 · n log 100)` holds for every horizon `n`. -/
example : ∃ π : {w : Fin 100 → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1},
    IsUnit (informationMatrix lineArms π.1) ∧ (∀ j, sensitivity lineArms π.1 j ≤ 1) ∧
      ∀ (n : ℕ) (y : Fin n → Fin 1 → ℝ), (∀ t i, |lineArms i ⬝ᵥ y t| ≤ 1) →
        lossRegret (designExp2 lineArms π (Set.projIcc 0 1 zero_le_one
            (√(Real.log 100 / (3 * 1 * n)) * 1)) (√(Real.log 100 / (3 * 1 * n))))
          (fun t i ↦ lineArms i ⬝ᵥ y t) ≤ 2 * √(3 * 1 * n * Real.log 100) := by
  have hspan : Submodule.span ℝ (Set.range lineArms) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = x 0 • lineArms 99 := by
      ext i
      fin_cases i
      simp [lineArms]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨99, rfl⟩)
  have h := exists_design_lossRegret_le lineArms hspan
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  exact h

end CSLibExtTest.AdversarialLinearLosses

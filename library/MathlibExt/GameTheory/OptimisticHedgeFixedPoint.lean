/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Optimistic multiplicative weights: equalizing fixed points

Optimistic multiplicative weights (OMWU) in a two-player zero-sum game with loss matrix
`A ∈ ℝ^{m × n}` (the row player minimizes `⟨p, A q⟩`, the column player maximizes it), with
constant step size `η`, in the form of Lazarsfeld, Barakat, Piliouras, Varvitsiotis and Wibisono,
*When and Why is Optimistic Multiplicative Weights Slow? The Geometry of Energy Dissipation*
(arXiv:2605.13242v1, 2026), §3: for `t ≥ 1`,

* `p_t(i) ∝ p_{t-1}(i) exp(-η (2 (A q_{t-1})_i - (A q_{t-2})_i))`,
* `q_t(j) ∝ q_{t-1}(j) exp( η (2 (Aᵀ p_{t-1})_j - (Aᵀ p_{t-2})_j))`,

with `w_{-1} = w_0`. Its duality gap (§2 of the same paper) is
`DG(p, q) = max_j (Aᵀ p)_j - min_i (A q)_i`. For mixed strategies it is nonnegative
(`dualityGap_nonneg`); that it vanishes exactly at Nash equilibria is not proved here. The loss
and payoff vectors `rowLoss A q` and `colGain A p` are Mathlib's `A *ᵥ q` and `p ᵥ* A`
(`rowLoss_eq_mulVec`, `colGain_eq_vecMul`).

This file proves a fixed-point fact, not a convergence rate: a profile of mixed strategies at
which both payoff vectors are constant (an equalizing, hence Nash, profile) is fixed by OMWU for
every step size, so its duality gap is `0` at every time; conversely an interior profile that one
step from `(w, w)` (current and previous profile both `w`) with `η ≠ 0` returns unchanged is
equalizing. Matching pennies at the uniform profile is the instance. Some non-uniform starts in
the same game move at the first step, and the start `(uniform, (2/3, 1/3))` has gap `1 / 3`
(pure starts, by contrast, stay put, since multiplicative updates preserve supports; this is not
proved here. A pure start can be a fixed point with positive gap: `(e₀, e₀)` in matching pennies
has gap `2`, which is why the converse assumes an interior profile).

## Main results

* `omwu_of_equalizing`, `dualityGap_omwu_of_equalizing`: equalizing profiles are fixed, with
  duality gap `0` at every time.
* `omwu_one`, `omwu_succ_succ`: the optimistic recursion with `w_{-1} = w_0`.
* `dualityGap_nonneg`: the duality gap of mixed strategies is nonnegative.
* `Equalizing.deviation_eq`: at an equalizing profile, no unilateral deviation to real weights
  summing to `1` (in particular to a mixed strategy) changes the value `pᵀ A q`, so equalizing
  profiles are Nash equilibria.
* `equalizing_of_omwuStep_eq`, `dualityGap_eq_zero_of_omwuStep_eq`: an interior profile fixed by
  one step with `η ≠ 0` from `(w, w)` (current and previous profile both `w`) is equalizing, with
  duality gap `0`. At `η = 0` every profile whose weights sum to `1` for each player is fixed
  (not proved here).
* `Examples.pennies_uniform`: matching pennies from the uniform profile, all times, all step
  sizes.
* `Examples.pennies_moves_row`, `Examples.pennies_moves_col`,
  `Examples.dualityGap_pennies_half_twoThirds`: from a non-uniform start the first step moves
  strictly (each player in its own direction), and the gap at `(uniform, (2/3, 1/3))` is `1 / 3`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.OptimisticHedge

open Finset Real

variable {m n : ℕ}

/-- The row player's loss vector `A q`. -/
def rowLoss (A : Fin m → Fin n → ℝ) (q : Fin n → ℝ) (i : Fin m) : ℝ := ∑ j, A i j * q j

/-- The column player's payoff vector `Aᵀ p`. -/
def colGain (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (j : Fin n) : ℝ := ∑ i, A i j * p i

/-- The row loss vector is Mathlib's matrix-vector product `A *ᵥ q`. -/
theorem rowLoss_eq_mulVec (A : Fin m → Fin n → ℝ) (q : Fin n → ℝ) :
    rowLoss A q = Matrix.mulVec (Matrix.of A) q := by
  funext i
  simp [rowLoss, Matrix.mulVec, dotProduct]

/-- The column payoff vector is Mathlib's vector-matrix product `p ᵥ* A`. -/
theorem colGain_eq_vecMul (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) :
    colGain A p = Matrix.vecMul p (Matrix.of A) := by
  funext j
  simp [colGain, Matrix.vecMul, dotProduct, mul_comm]

/-- Exponential reweighting `p(i) e^{g(i)} / ∑_l p(l) e^{g(l)}`. -/
noncomputable def expWeight {d : ℕ} (p g : Fin d → ℝ) : Fin d → ℝ :=
  fun i => p i * exp (g i) / ∑ l, p l * exp (g l)

/-- One OMWU step from the current profile `w` and the previous profile `w'`. -/
noncomputable def omwuStep (A : Fin m → Fin n → ℝ) (η : ℝ) (w w' : (Fin m → ℝ) × (Fin n → ℝ)) :
    (Fin m → ℝ) × (Fin n → ℝ) :=
  (expWeight w.1 fun i => -η * (2 * rowLoss A w.2 i - rowLoss A w'.2 i),
   expWeight w.2 fun j => η * (2 * colGain A w.1 j - colGain A w'.1 j))

/-- The pair (previous, current) of OMWU profiles at time `t`, with `w_{-1} = w_0`. -/
noncomputable def omwuPairs (A : Fin m → Fin n → ℝ) (η : ℝ) (w₀ : (Fin m → ℝ) × (Fin n → ℝ)) :
    ℕ → ((Fin m → ℝ) × (Fin n → ℝ)) × ((Fin m → ℝ) × (Fin n → ℝ))
  | 0 => (w₀, w₀)
  | t + 1 => ((omwuPairs A η w₀ t).2, omwuStep A η (omwuPairs A η w₀ t).2 (omwuPairs A η w₀ t).1)

/-- The OMWU profile `w_t`. -/
noncomputable def omwu (A : Fin m → Fin n → ℝ) (η : ℝ) (w₀ : (Fin m → ℝ) × (Fin n → ℝ))
    (t : ℕ) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (omwuPairs A η w₀ t).2

/-- The duality gap `max_j (Aᵀ p)_j - min_i (A q)_i` of a pair `(p, q)` of real vectors, for
nonzero dimensions `m` and `n`. -/
noncomputable def dualityGap [NeZero m] [NeZero n] (A : Fin m → Fin n → ℝ)
    (w : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  univ.sup' univ_nonempty (colGain A w.1) - univ.inf' univ_nonempty (rowLoss A w.2)

@[simp]
theorem omwu_zero (A : Fin m → Fin n → ℝ) (η : ℝ) (w₀ : (Fin m → ℝ) × (Fin n → ℝ)) :
    omwu A η w₀ 0 = w₀ := rfl

/-- The first step uses `w_{-1} = w_0`, so the optimistic correction is the plain gradient. -/
theorem omwu_one (A : Fin m → Fin n → ℝ) (η : ℝ) (w₀ : (Fin m → ℝ) × (Fin n → ℝ)) :
    omwu A η w₀ 1 = omwuStep A η w₀ w₀ := rfl

/-- **The optimistic recursion**: `w_{t+2}` is the step from `w_{t+1}` with the previous profile
`w_t`. -/
theorem omwu_succ_succ (A : Fin m → Fin n → ℝ) (η : ℝ) (w₀ : (Fin m → ℝ) × (Fin n → ℝ))
    (t : ℕ) : omwu A η w₀ (t + 2) = omwuStep A η (omwu A η w₀ (t + 1)) (omwu A η w₀ t) := rfl

/-- **The duality gap of mixed strategies is nonnegative**: both extremes bracket `pᵀ A q`. -/
theorem dualityGap_nonneg [NeZero m] [NeZero n] (A : Fin m → Fin n → ℝ)
    {w : (Fin m → ℝ) × (Fin n → ℝ)} (hp0 : ∀ i, 0 ≤ w.1 i) (hq0 : ∀ j, 0 ≤ w.2 j)
    (hp : ∑ i, w.1 i = 1) (hq : ∑ j, w.2 j = 1) : 0 ≤ dualityGap A w := by
  have hval : ∑ i, w.1 i * rowLoss A w.2 i = ∑ j, w.2 j * colGain A w.1 j := by
    simp only [rowLoss, colGain, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hlo : univ.inf' univ_nonempty (rowLoss A w.2) ≤ ∑ i, w.1 i * rowLoss A w.2 i := by
    calc univ.inf' univ_nonempty (rowLoss A w.2)
        = ∑ i, w.1 i * univ.inf' univ_nonempty (rowLoss A w.2) := by rw [← sum_mul, hp, one_mul]
      _ ≤ ∑ i, w.1 i * rowLoss A w.2 i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ i)) (hp0 i)
  have hhi : ∑ j, w.2 j * colGain A w.1 j ≤ univ.sup' univ_nonempty (colGain A w.1) := by
    calc ∑ j, w.2 j * colGain A w.1 j
        ≤ ∑ j, w.2 j * univ.sup' univ_nonempty (colGain A w.1) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ j)) (hq0 j)
      _ = univ.sup' univ_nonempty (colGain A w.1) := by rw [← sum_mul, hq, one_mul]
  unfold dualityGap
  linarith

/-- Reweighting real weights that sum to `1` by a constant leaves them unchanged. -/
theorem expWeight_const {d : ℕ} {p g : Fin d → ℝ} (hp : ∑ i, p i = 1) {c : ℝ}
    (hg : ∀ i, g i = c) : expWeight p g = p := by
  funext i
  have hs : ∑ l, p l * exp (g l) = exp c := by
    simp only [hg, ← sum_mul, hp, one_mul]
  rw [expWeight, hs, hg i, mul_div_cancel_right₀ _ (exp_pos c).ne']

/-- Reweighting positive weights gives positive weights: if `p(i) > 0` for every `i`, then
`expWeight p g i > 0` for every `i` and every `g`. -/
theorem expWeight_pos {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, 0 < p i) (g : Fin d → ℝ) (i : Fin d) :
    0 < expWeight p g i := by
  have : Nonempty (Fin d) := ⟨i⟩
  exact div_pos (mul_pos (hp i) (exp_pos _))
    (sum_pos (fun l _ => mul_pos (hp l) (exp_pos _)) univ_nonempty)

/-- Reweighting positive weights on a nonempty index set gives weights that sum to `1`. -/
theorem sum_expWeight {d : ℕ} [NeZero d] {p : Fin d → ℝ} (hp : ∀ i, 0 < p i) (g : Fin d → ℝ) :
    ∑ i, expWeight p g i = 1 := by
  have hZ : 0 < ∑ l, p l * exp (g l) :=
    sum_pos (fun l _ => mul_pos (hp l) (exp_pos _)) univ_nonempty
  simp only [expWeight, ← sum_div]
  exact div_self hZ.ne'

/-- Reweighting positive weights by `g` and then by `h` is reweighting them by `g + h`. -/
theorem expWeight_expWeight {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, 0 < p i) (g h : Fin d → ℝ) :
    expWeight (expWeight p g) h = expWeight p (fun i => g i + h i) := by
  funext i
  have : Nonempty (Fin d) := ⟨i⟩
  have hZ : 0 < ∑ l, p l * exp (g l) :=
    sum_pos (fun l _ => mul_pos (hp l) (exp_pos _)) univ_nonempty
  have hZ' : 0 < ∑ l, p l * (exp (g l) * exp (h l)) :=
    sum_pos (fun l _ => mul_pos (hp l) (mul_pos (exp_pos _) (exp_pos _))) univ_nonempty
  have hden : ∑ l, p l * exp (g l) / (∑ k, p k * exp (g k)) * exp (h l) =
      (∑ l, p l * (exp (g l) * exp (h l))) / ∑ k, p k * exp (g k) := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun l _ => by ring
  simp only [expWeight, exp_add]
  rw [hden]
  field_simp

/-- A profile `(p, q)` is **equalizing** when `p` and `q` are mixed strategies (nonnegative
weights summing to `1`) and the row loss vector `A q` and the column payoff vector `Aᵀ p` are
both constant. -/
def Equalizing (A : Fin m → Fin n → ℝ) (w : (Fin m → ℝ) × (Fin n → ℝ)) : Prop :=
  (∀ i, 0 ≤ w.1 i) ∧ (∀ j, 0 ≤ w.2 j) ∧ (∑ i, w.1 i = 1) ∧ (∑ j, w.2 j = 1) ∧
    (∃ v, ∀ i, rowLoss A w.2 i = v) ∧ (∃ v, ∀ j, colGain A w.1 j = v)

theorem omwuStep_of_equalizing {A : Fin m → Fin n → ℝ} {w : (Fin m → ℝ) × (Fin n → ℝ)}
    (hw : Equalizing A w) (η : ℝ) : omwuStep A η w w = w := by
  obtain ⟨-, -, hp, hq, ⟨v, hv⟩, ⟨v', hv'⟩⟩ := hw
  refine Prod.ext (expWeight_const hp (c := -η * (2 * v - v)) fun i => by rw [hv]) ?_
  exact expWeight_const hq (c := η * (2 * v' - v')) fun j => by rw [hv']

/-- **Equalizing profiles are fixed by OMWU**: started there, OMWU stays there at every time,
for every step size. -/
theorem omwu_of_equalizing {A : Fin m → Fin n → ℝ} {w : (Fin m → ℝ) × (Fin n → ℝ)}
    (hw : Equalizing A w) (η : ℝ) (t : ℕ) : omwu A η w t = w := by
  have : ∀ t, omwuPairs A η w t = (w, w) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [omwuPairs, ih, omwuStep_of_equalizing hw η]
  simp [omwu, this]

/-- **Unilateral deviations from an equalizing profile keep the value**: if `(p, q)` is
equalizing, then `p'ᵀ A q = pᵀ A q` for all real weights `p'` summing to `1`, and
`pᵀ A q' = pᵀ A q` for all real weights `q'` summing to `1`. In particular no mixed deviation
changes the value (the row player's loss, the column player's payoff). -/
theorem Equalizing.deviation_eq {A : Fin m → Fin n → ℝ} {w : (Fin m → ℝ) × (Fin n → ℝ)}
    (hw : Equalizing A w) {p' : Fin m → ℝ} {q' : Fin n → ℝ} (hp' : ∑ i, p' i = 1)
    (hq' : ∑ j, q' j = 1) :
    ∑ i, p' i * rowLoss A w.2 i = ∑ i, w.1 i * rowLoss A w.2 i ∧
      ∑ j, q' j * colGain A w.1 j = ∑ j, w.2 j * colGain A w.1 j := by
  obtain ⟨-, -, hp, hq, ⟨v, hv⟩, ⟨v', hv'⟩⟩ := hw
  simp only [hv, hv', ← sum_mul, hp, hq, hp', hq', and_self]

/-- At an equalizing profile the duality gap is `0`. -/
theorem dualityGap_of_equalizing [NeZero m] [NeZero n] {A : Fin m → Fin n → ℝ}
    {w : (Fin m → ℝ) × (Fin n → ℝ)} (hw : Equalizing A w) : dualityGap A w = 0 := by
  obtain ⟨-, -, hp, hq, ⟨v, hv⟩, ⟨v', hv'⟩⟩ := hw
  have hvv : v = v' := by
    have h1 : ∑ i, w.1 i * rowLoss A w.2 i = v := by simp only [hv, ← sum_mul, hp, one_mul]
    have h2 : ∑ j, w.2 j * colGain A w.1 j = v' := by simp only [hv', ← sum_mul, hq, one_mul]
    have h3 : ∑ i, w.1 i * rowLoss A w.2 i = ∑ j, w.2 j * colGain A w.1 j := by
      simp only [rowLoss, colGain, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    linarith
  have e1 : colGain A w.1 = fun _ => v' := funext hv'
  have e2 : rowLoss A w.2 = fun _ => v := funext hv
  simp only [dualityGap, e1, e2, sup'_const, inf'_const, hvv, sub_self]

/-- **Duality gap `0` at every time** from an equalizing start. -/
theorem dualityGap_omwu_of_equalizing [NeZero m] [NeZero n] {A : Fin m → Fin n → ℝ}
    {w : (Fin m → ℝ) × (Fin n → ℝ)} (hw : Equalizing A w) (η : ℝ) (t : ℕ) :
    dualityGap A (omwu A η w t) = 0 := by
  rw [omwu_of_equalizing hw]
  exact dualityGap_of_equalizing hw

/-- Positive weights fixed by exponential reweighting have a constant reweighting vector. -/
theorem const_of_expWeight_eq {d : ℕ} {p g : Fin d → ℝ} (hp0 : ∀ i, 0 < p i)
    (h : expWeight p g = p) (i j : Fin d) : g i = g j := by
  have hZ : 0 < ∑ l, p l * exp (g l) :=
    sum_pos (fun l _ => mul_pos (hp0 l) (exp_pos _)) ⟨i, mem_univ i⟩
  have key : ∀ i, exp (g i) = ∑ l, p l * exp (g l) := by
    intro i
    have := congrFun h i
    rw [expWeight, div_eq_iff hZ.ne'] at this
    exact mul_left_cancel₀ (hp0 i).ne' (by linarith)
  exact exp_injective ((key i).trans (key j).symm)

/-- **Interior one-step fixed points are equalizing**: if `w` has positive coordinates summing to
`1` for each player and one OMWU step from `(w, w)` returns `w` with `η ≠ 0`, then `w` is
equalizing. -/
theorem equalizing_of_omwuStep_eq {A : Fin m → Fin n → ℝ} {η : ℝ} (hη : η ≠ 0)
    {w : (Fin m → ℝ) × (Fin n → ℝ)} (hp0 : ∀ i, 0 < w.1 i) (hq0 : ∀ j, 0 < w.2 j)
    (hp : ∑ i, w.1 i = 1) (hq : ∑ j, w.2 j = 1) (h : omwuStep A η w w = w) : Equalizing A w := by
  refine ⟨fun i => (hp0 i).le, fun j => (hq0 j).le, hp, hq, ?_, ?_⟩
  · rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => (IsEmpty.false i).elim⟩
    refine ⟨rowLoss A w.2 i₀, fun i => ?_⟩
    have := const_of_expWeight_eq hp0 (congrArg Prod.fst h) i i₀
    have e : ∀ i, 2 * rowLoss A w.2 i - rowLoss A w.2 i = rowLoss A w.2 i := fun i => by ring
    simp only [e] at this
    exact mul_left_cancel₀ (neg_ne_zero.2 hη) this
  · rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j₀⟩⟩
    · exact ⟨0, fun j => (IsEmpty.false j).elim⟩
    refine ⟨colGain A w.1 j₀, fun j => ?_⟩
    have := const_of_expWeight_eq hq0 (congrArg Prod.snd h) j j₀
    have e : ∀ j, 2 * colGain A w.1 j - colGain A w.1 j = colGain A w.1 j := fun j => by ring
    simp only [e] at this
    exact mul_left_cancel₀ hη this

/-- **Interior one-step fixed points have duality gap `0`**: an interior profile that one step with
`η ≠ 0` from `(w, w)` returns unchanged has duality gap `0`. -/
theorem dualityGap_eq_zero_of_omwuStep_eq [NeZero m] [NeZero n] {A : Fin m → Fin n → ℝ} {η : ℝ}
    (hη : η ≠ 0) {w : (Fin m → ℝ) × (Fin n → ℝ)} (hp0 : ∀ i, 0 < w.1 i)
    (hq0 : ∀ j, 0 < w.2 j) (hp : ∑ i, w.1 i = 1) (hq : ∑ j, w.2 j = 1)
    (h : omwuStep A η w w = w) : dualityGap A w = 0 :=
  dualityGap_of_equalizing (equalizing_of_omwuStep_eq hη hp0 hq0 hp hq h)

/-! ### Matching pennies -/

namespace Examples

/-- Matching pennies as a loss matrix for the row player. -/
def pennies : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]

/-- The uniform distribution on two actions. -/
noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

theorem pennies_equalizing : Equalizing pennies (half, half) := by
  refine ⟨fun _ => by norm_num [half], fun _ => by norm_num [half], ?_, ?_, ⟨0, fun i => ?_⟩,
    ⟨0, fun j => ?_⟩⟩
  · simp [half]
  · simp [half]
  · fin_cases i <;> simp [rowLoss, pennies, half, Fin.sum_univ_two]
  · fin_cases j <;> simp [colGain, pennies, half, Fin.sum_univ_two]

/-- **Matching pennies from uniform play**: for every step size and every time, OMWU stays at the
uniform profile and its duality gap is `0`. -/
theorem pennies_uniform (η : ℝ) (t : ℕ) :
    omwu pennies η (half, half) t = (half, half) ∧
      dualityGap pennies (omwu pennies η (half, half) t) = 0 :=
  ⟨omwu_of_equalizing pennies_equalizing η t,
    dualityGap_omwu_of_equalizing pennies_equalizing η t⟩

/-- A non-uniform column strategy `(2/3, 1/3)`. -/
noncomputable def twoThirds : Fin 2 → ℝ := ![2 / 3, 1 / 3]

/-- **Not every start is fixed**: from `p₀` uniform and `q₀ = (2/3, 1/3)`, one OMWU step with
`η > 0` lowers the row player's probability of action `0` strictly below `1 / 2`. -/
theorem pennies_moves_row {η : ℝ} (hη : 0 < η) :
    (omwu pennies η (half, twoThirds) 1).1 0 < 1 / 2 := by
  have hr0 : rowLoss pennies twoThirds 0 = 1 / 3 := by
    simp [rowLoss, pennies, twoThirds, Fin.sum_univ_two]; norm_num
  have hr1 : rowLoss pennies twoThirds 1 = -(1 / 3) := by
    simp [rowLoss, pennies, twoThirds, Fin.sum_univ_two]; norm_num
  have hlt : exp (-η * (2 * (1 / 3) - 1 / 3)) < exp (-η * (2 * -(1 / 3) - -(1 / 3))) :=
    exp_lt_exp.2 (by nlinarith)
  simp only [omwu, omwuPairs, omwuStep, expWeight, Fin.sum_univ_two, hr0, hr1, half]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [exp_pos (-η * (2 * (1 / 3) - 1 / 3))]

/-- **The column player moves the other way**: from `p₀ = (2/3, 1/3)` and `q₀` uniform, one step
with `η > 0` raises the maximizing column player's probability of action `0` strictly above
`1 / 2` (its payoff vector is `(1/3, -1/3)`). -/
theorem pennies_moves_col {η : ℝ} (hη : 0 < η) :
    1 / 2 < (omwu pennies η (twoThirds, half) 1).2 0 := by
  have hc0 : colGain pennies twoThirds 0 = 1 / 3 := by
    simp [colGain, pennies, twoThirds, Fin.sum_univ_two]; norm_num
  have hc1 : colGain pennies twoThirds 1 = -(1 / 3) := by
    simp [colGain, pennies, twoThirds, Fin.sum_univ_two]; norm_num
  have hlt : exp (η * (2 * -(1 / 3) - -(1 / 3))) < exp (η * (2 * (1 / 3) - 1 / 3)) :=
    exp_lt_exp.2 (by nlinarith)
  simp only [omwu, omwuPairs, omwuStep, expWeight, Fin.sum_univ_two, hc0, hc1, half]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [exp_pos (η * (2 * -(1 / 3) - -(1 / 3)))]

/-- From `p₀` uniform and `q₀ = (2/3, 1/3)` the duality gap is `1 / 3`. -/
theorem dualityGap_pennies_half_twoThirds : dualityGap pennies (half, twoThirds) = 1 / 3 := by
  have e1 : colGain pennies half = fun _ => 0 := by
    funext j; fin_cases j <;> simp [colGain, pennies, half, Fin.sum_univ_two]
  have e2 : univ.inf' univ_nonempty (rowLoss pennies twoThirds) = -(1 / 3) := by
    refine le_antisymm (inf'_le_of_le _ (mem_univ 1) ?_) (le_inf' _ _ fun i _ => ?_)
    · simp [rowLoss, pennies, twoThirds, Fin.sum_univ_two]; norm_num
    · fin_cases i <;> simp [rowLoss, pennies, twoThirds, Fin.sum_univ_two] <;> norm_num
  simp only [dualityGap, e1, sup'_const, e2]
  norm_num

end Examples

end MathlibExt.GameTheory.OptimisticHedge

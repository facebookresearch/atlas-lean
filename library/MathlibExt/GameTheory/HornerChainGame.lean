/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BlockAffineCostRealization
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.Linarith

/-!
# Datta's Horner-chain game

Datta encodes a real algebraic set as the totally mixed Nash equilibria of a three-player game.
Let `F_1, …, F_r` be real polynomials in `n` variables, none of them constant, whose common zeros
lie in the open simplex. Each `F_j` is evaluated by Horner's rule one variable at a time: with
`Q_k` the coefficient of `x₁ ^ k` in `F_j`, a polynomial in the remaining variables,
`F_j = (⋯(Q_{d} x₁ + Q_{d - 1}) x₁ + ⋯) x₁ + Q_0`, and each `Q_k` is evaluated in the same way.
Each step multiplies an earlier value, or a constant, by a variable and adds another earlier value
or a constant; the last step of the chain of `F_j` computes `F_j`. Datta's Horner-chain game gives
the first player (Alice) a slack strategy and one strategy for each variable, the second (Bob) a
slack strategy and one for each intermediate step, and the third (Critter) a slack strategy and one
for each step. Its costs are prescribed by block-affine realization: Critter's indifference
equations are the chain equations, in Alice's weights and Bob's rescaled weights `s_t b_t + δ_t`,
and the final equations `F_j = 0`; Bob's and Alice's indifference equations pin Critter's weights.
The totally mixed equilibria are the common zeros of the `F_j`, with Bob's weights the rescaled
Horner values and Critter's weights pinned to `1/(D + 1)` except for `max(r - n, 0)` of them.

## Main definitions and results

* `HornerChain.hornerChainGame`: Datta's Horner-chain game.
* `HornerChain.exists_isTotallyMixedNash_hornerChainGame_iff`: its totally mixed Nash equilibria
  encode the common zeros.

## Implementation notes

* **The chain of one polynomial.** `Step n d` is the type of the steps of the Horner chain of a
  polynomial in `n` variables with degree bounds `d`: the `d 0` Horner steps in the first variable,
  and the steps of the chains of the `d 0 + 1` coefficients, by recursion on `n` through
  `MvPolynomial.finSuccEquiv`. It has `∏ i, (1 + d i) - 1` elements (`card_step_add_one`). For a
  polynomial `P`, `root`, `var`, `mul` and `add` give the result of the chain and each step's
  variable and operands, a constant or a step; `val` gives each step's value at a point. Each value
  is the variable times the first operand's value plus the second's (`val_eq`), and the result is
  `P` when its degrees are within the bounds (`opVal_root`).
* **The system.** The chains of `F_1, …, F_r`, with `d_ij` the highest power of `x_i` in `F_j`,
  make up `SysStep F`, with `D = ∑_j (∏_i (1 + d_ij) - 1)` elements (`numSteps`, `card_sysStep`).
  The last step of each chain is final (`IsFinal`); the others are the intermediate steps
  (`Inter`), `D - r` of them (`card_inter`). No step uses a final step as an operand, and values
  satisfying the equations of the intermediate steps are the values of the steps
  (`eq_sysVal_of_forall`), which is solving the chain step by step.
* **The game.** Alice's pure strategies are `Option (Fin n)`, Bob's `Option (Inter F)` and Critter's
  `Option (SysStep F)`, with `none` the slack strategy (`Act`). The prescribed expected costs
  `prescribedCost` are block-affine and avoid the player's own block, so `hornerChainGame` realizes
  them by `eval_costPolynomial_some_eq_of_blockAffine`. Bob's strategy `t` pins Critter's weight of
  the step `t`, and Alice's strategy `i`, for `i < r` in the `0`-based indexing, the weight of the
  final step of `F_i`, so `min(D, n + D - r)` weights are pinned; the final steps of `F_j` with `j ≥
  n` are free (`IsFree`), `r - n` of them (`card_isFree`). The players have `n + 1`, `D - r + 1` and
  `D + 1` pure strategies (`card_act_alice`, `card_act_bob`, `card_act_critter`).
* **The rescaling constants** `s_t ≠ 0` and `δ_t` are arguments of `hornerChainGame`. When the
  common zeros lie in the open simplex, constants exist for which every rescaled Horner value
  `(v_t(x) - δ_t)/s_t` is positive with sum less than `1` at every common zero
  (`exists_admissible`): the values are continuous, hence bounded on `[0, 1]^n`. Datta says this is
  possible since the common zeros lie in `(0, 1)^n`. Without that hypothesis, constants exist that
  are admissible at the common zeros in the open simplex (`exists_admissible_simplex`), and
  `exists_isTotallyMixedNash_hornerChainGame_iff_simplex` characterizes the equilibria by those
  common zeros.
* **Corrections of Datta's Theorem 5 and its proof.**
  - Datta's Theorem 5 sets `D = -1 + ∑_j ∏_i (1 + d_ij)`, but his proof uses
    `∏_i (1 + d_ij) - 1` equations for each `F_j`, and his Theorem 2, the case `d_ij = d`, has
    `D = m((1 + d)^n - 1)`. The two agree only for one polynomial: for `x - 1/2` and `2x - 1`,
    Theorem 5's `D` is `3` and the chains have `2` steps. Here `D = ∑_j (∏_i (1 + d_ij) - 1)`.
  - A constant `F_j` has no Horner step, so no equation would encode `F_j = 0`; with a nonzero
    constant the game would encode the zeros of the others. Theorem 5 states no condition on
    constancy; here no `F_j` is constant.
  - Datta's proof pins the weights to `1/D`, which leaves Critter's slack weight `0` when `r ≤ n`;
    they are pinned to `1/(D + 1)` here.

Public helpers: `Step`, `lift`, `root`, `var`, `mul`, `add`, `val`, `opVal`, `degreeBounds`,
`SysStep`, `IsFinal`, `Inter`, `numSteps`, `sysVar`, `sysMul`, `sysAdd`, `sysVal`, `Player`,
`IsFree`, `Act`, `aVar`, `bVar`, `cVar`, `lhs`, `opPoly`, `pin`, `prescribedCost`,
`card_step_add_one`, `val_eq`, `opVal_root`, `card_sysStep`, `sysVal_eq`, `sysVal_of_isFinal`,
`eq_sysVal_of_forall`, `exists_isFinal`, `card_isFinal`, `card_inter`, `card_isFree`,
`card_act_alice`, `card_act_bob`, `card_act_critter`, `continuous_val`, `exists_admissible_simplex`,
`exists_isTotallyMixedNash_hornerChainGame_iff_simplex` and `exists_admissible`.

## References

* Ruchira S. Datta, *Universality of Nash equilibria*, Mathematics of Operations Research 28(3)
  (2003), 424–432; numbering of arXiv:math/0301001 (the version read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MixedNashExistence.HornerChain

open Convexity Finset MvPolynomial

/-! ### The Horner chain of one polynomial -/

-- The steps of the Horner chain for `n` variables with degree bounds `d`: the `d 0` Horner steps
-- in the first variable, and the steps of the chains of the `d 0 + 1` coefficients.
@[nolint docBlame]
def Step : (n : ℕ) → (Fin n → ℕ) → Type
  | 0, _ => Empty
  | n + 1, d => Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))

instance instFintypeStep : (n : ℕ) → (d : Fin n → ℕ) → Fintype (Step n d)
  | 0, _ => inferInstanceAs (Fintype Empty)
  | n + 1, d =>
    haveI := instFintypeStep n (Fin.tail d)
    inferInstanceAs (Fintype (Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))))

instance instDecidableEqStep : (n : ℕ) → (d : Fin n → ℕ) → DecidableEq (Step n d)
  | 0, _ => inferInstanceAs (DecidableEq Empty)
  | n + 1, d =>
    haveI := instDecidableEqStep n (Fin.tail d)
    inferInstanceAs (DecidableEq (Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))))

-- There are `∏ i, (1 + d i) - 1` steps.
theorem card_step_add_one : ∀ (n : ℕ) (d : Fin n → ℕ),
    Fintype.card (Step n d) + 1 = ∏ i, (1 + d i)
  | 0, d => by
    rw [show Fintype.card (Step 0 d) = Fintype.card Empty from Fintype.card_congr (Equiv.refl _)]
    simp
  | n + 1, d => by
    have ih := card_step_add_one n (Fin.tail d)
    rw [show Fintype.card (Step (n + 1) d) =
        Fintype.card (Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) from
        Fintype.card_congr (Equiv.refl _), Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fin.prod_univ_succ]
    simp only [Fin.tail] at ih
    rw [← ih]
    ring

-- The step operand `lift t o` of the chain of `P`: the operand `o` of the chain of the coefficient
-- `Q_t`.
@[nolint docBlame]
def lift {n : ℕ} {d : Fin (n + 1) → ℕ} (t : Fin (d 0 + 1)) :
    ℝ ⊕ Step n (Fin.tail d) → ℝ ⊕ Step (n + 1) d :=
  Sum.map id fun s => (Sum.inr (t, s) : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))

-- The result of the chain of `P`: a constant when `P` is constant, otherwise its last step.
@[nolint docBlame]
noncomputable def root : (n : ℕ) → (d : Fin n → ℕ) → MvPolynomial (Fin n) ℝ → ℝ ⊕ Step n d
  | 0, _, P => Sum.inl (P.coeff 0)
  | n + 1, d, P =>
    if h : 0 < d 0 then
      Sum.inr (Sum.inl ⟨0, h⟩ : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
    else lift 0 (root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff 0))

-- The variable that a step multiplies by.
@[nolint docBlame]
def var : (n : ℕ) → (d : Fin n → ℕ) → Step n d → Fin n
  | 0, _, s => (s : Empty).elim
  | n + 1, d, s =>
    match (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) with
    | Sum.inl _ => 0
    | Sum.inr (_, s') => (var n (Fin.tail d) s').succ

-- The operand that a step multiplies by the variable.
@[nolint docBlame]
noncomputable def mul : (n : ℕ) → (d : Fin n → ℕ) → MvPolynomial (Fin n) ℝ → Step n d →
    ℝ ⊕ Step n d
  | 0, _, _, s => (s : Empty).elim
  | n + 1, d, P, s =>
    match (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) with
    | Sum.inl e =>
      if h : e.val + 1 < d 0 then
        Sum.inr (Sum.inl ⟨e.val + 1, h⟩ : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
      else lift (Fin.last (d 0)) (root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff (d 0)))
    | Sum.inr (t, s') => lift t (mul n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff t) s')

-- The operand that a step adds.
@[nolint docBlame]
noncomputable def add : (n : ℕ) → (d : Fin n → ℕ) → MvPolynomial (Fin n) ℝ → Step n d →
    ℝ ⊕ Step n d
  | 0, _, _, s => (s : Empty).elim
  | n + 1, d, P, s =>
    match (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) with
    | Sum.inl e => lift e.castSucc (root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff e))
    | Sum.inr (t, s') => lift t (add n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff t) s')

-- The value at `x` of the step `s` of the chain of `P`. The Horner step `e` in the first
-- variable has the value `∑_{e ≤ k ≤ d 0} x₀ ^ (k - e) Q_k(x₁, …)`.
@[nolint docBlame]
noncomputable def val : (n : ℕ) → (d : Fin n → ℕ) → MvPolynomial (Fin n) ℝ → (Fin n → ℝ) →
    Step n d → ℝ
  | 0, _, _, _, s => (s : Empty).elim
  | n + 1, d, P, x, s =>
    match (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) with
    | Sum.inl e =>
      ∑ k ∈ Ico e.val (d 0 + 1), x 0 ^ (k - e.val) *
        Sum.elim id (val n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff k) (Fin.tail x))
          (root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff k))
    | Sum.inr (t, s') => val n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff t) (Fin.tail x) s'

-- The value of an operand: a constant, or the value of a step.
@[nolint docBlame]
noncomputable def opVal (n : ℕ) (d : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    ℝ ⊕ Step n d → ℝ :=
  Sum.elim id (val n d P x)

-- A bound on the ranks of the steps.
private def bound : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, d => bound n (Fin.tail d) + d 0 + 1

-- The rank of a step: its operands have smaller ranks.
private def rank : (n : ℕ) → (d : Fin n → ℕ) → Step n d → ℕ
  | 0, _, s => (s : Empty).elim
  | n + 1, d, s =>
    match (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) with
    | Sum.inl e => bound n (Fin.tail d) + (d 0 - e.val)
    | Sum.inr (_, s') => rank n (Fin.tail d) s'


/-! ### Properties of the Horner chain -/

private theorem lift_inl {n : ℕ} {d : Fin (n + 1) → ℕ} (t : Fin (d 0 + 1)) (c : ℝ) :
    lift t (Sum.inl c : ℝ ⊕ Step n (Fin.tail d)) = Sum.inl c := rfl

private theorem lift_eq_inr {n : ℕ} {d : Fin (n + 1) → ℕ} {t : Fin (d 0 + 1)}
    {o : ℝ ⊕ Step n (Fin.tail d)} {u : Step (n + 1) d} (h : lift t o = Sum.inr u) :
    ∃ u', o = Sum.inr u' ∧
      u = (Sum.inr (t, u') : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) := by
  cases o with
  | inl c => exact absurd h (fun h' => by cases h')
  | inr u' => exact ⟨u', rfl, (Sum.inr_injective h).symm⟩

private theorem opVal_lift {n : ℕ} {d : Fin (n + 1) → ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (x : Fin (n + 1) → ℝ) (t : Fin (d 0 + 1)) (o : ℝ ⊕ Step n (Fin.tail d)) :
    opVal (n + 1) d P x (lift t o) =
      opVal n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff t) (Fin.tail x) o := by
  cases o with
  | inl c => rfl
  | inr s => rfl

-- Each step's value is the variable times the first operand's value plus the second's.
theorem val_eq : ∀ (n : ℕ) (d : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (s : Step n d),
    val n d P x s = x (var n d s) * opVal n d P x (mul n d P s) + opVal n d P x (add n d P s)
  | 0, _, _, _, s => (s : Empty).elim
  | n + 1, d, P, x, s => by
    obtain e | ⟨t, s'⟩ := (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
    · set R : ℕ → ℝ := fun k => opVal n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff k) (Fin.tail x)
        (root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff k)) with hR
      have hval : ∀ e' : Fin (d 0), val (n + 1) d P x (Sum.inl e') =
          ∑ k ∈ Ico e'.val (d 0 + 1), x 0 ^ (k - e'.val) * R k := fun e' => rfl
      have hadd : opVal (n + 1) d P x (add (n + 1) d P (Sum.inl e)) = R e := by
        change opVal (n + 1) d P x (lift e.castSucc _) = _
        rw [opVal_lift]
        rfl
      rw [hval, hadd]
      change _ = x 0 * _ + _
      have hsplit : ∑ k ∈ Ico e.val (d 0 + 1), x 0 ^ (k - e.val) * R k =
          R e + x 0 * ∑ k ∈ Ico (e.val + 1) (d 0 + 1), x 0 ^ (k - (e.val + 1)) * R k := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Nat.sub_self, pow_zero, one_mul,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [← mul_assoc, ← pow_succ', show k - (e.val + 1) + 1 = k - e.val by omega]
      rw [hsplit, add_comm]
      congr 1
      by_cases h : e.val + 1 < d 0
      · have hmul : mul (n + 1) d P (Sum.inl e) =
            Sum.inr (Sum.inl ⟨e.val + 1, h⟩ :
              Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) := by
          change (if h : e.val + 1 < d 0 then _ else _) = _
          simp only [h, ↓reduceDIte]
          rfl
        rw [hmul]
        congr 1
      · have hmul : mul (n + 1) d P (Sum.inl e) =
            lift (Fin.last (d 0)) (root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff (d 0))) := by
          change (if h : e.val + 1 < d 0 then _ else _) = _
          simp only [h, ↓reduceDIte]
        have hIco : Ico (e.val + 1) (d 0 + 1) = {d 0} := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_singleton]
          omega
        rw [hmul, opVal_lift, Fin.val_last, hIco, Finset.sum_singleton,
          show d 0 - (e.val + 1) = 0 by omega, pow_zero, one_mul]
    · have ih := val_eq n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff t) (Fin.tail x) s'
      change val n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff t) (Fin.tail x) s' =
        x (var n (Fin.tail d) s').succ *
          opVal (n + 1) d P x (lift t (mul n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff t) s')) +
          opVal (n + 1) d P x (lift t (add n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff t) s'))
      rw [opVal_lift, opVal_lift, ih]
      rfl

-- The chain computes `P` when the degree bounds hold.
theorem opVal_root : ∀ (n : ℕ) (d : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ),
    (∀ i, P.degreeOf i ≤ d i) → ∀ x : Fin n → ℝ, opVal n d P x (root n d P) = eval x P
  | 0, d, P, _, x => by
    change P.coeff 0 = eval x P
    conv_rhs => rw [eq_C_of_isEmpty P]
    rw [eval_C]
  | n + 1, d, P, hP, x => by
    set Q := finSuccEquiv ℝ n P with hQ
    have hdeg : ∀ k, ∀ j, (Q.coeff k).degreeOf j ≤ Fin.tail d j := fun k j =>
      (degreeOf_coeff_finSuccEquiv P j k).trans (hP j.succ)
    have ih : ∀ k, opVal n (Fin.tail d) (Q.coeff k) (Fin.tail x)
        (root n (Fin.tail d) (Q.coeff k)) = eval (Fin.tail x) (Q.coeff k) := fun k =>
      opVal_root n (Fin.tail d) (Q.coeff k) (hdeg k) (Fin.tail x)
    have heval : eval x P = ∑ k ∈ range (d 0 + 1), eval (Fin.tail x) (Q.coeff k) * x 0 ^ k := by
      conv_lhs => rw [← Fin.cons_self_tail x]
      rw [eval_eq_eval_mv_eval', Polynomial.eval_eq_sum_range' (n := d 0 + 1)]
      · simp only [Polynomial.coeff_map]
        rfl
      · calc (Polynomial.map (eval (Fin.tail x)) ((finSuccEquiv ℝ n) P)).natDegree
            ≤ ((finSuccEquiv ℝ n) P).natDegree := Polynomial.natDegree_map_le
          _ = P.degreeOf 0 := natDegree_finSuccEquiv P
          _ < d 0 + 1 := Nat.lt_succ_of_le (hP 0)
    rw [heval]
    by_cases h : 0 < d 0
    · have hroot : root (n + 1) d P =
          Sum.inr (Sum.inl ⟨0, h⟩ : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) := by
        change (if h : 0 < d 0 then _ else _) = _
        simp only [h, ↓reduceDIte]
        rfl
      rw [hroot]
      change ∑ k ∈ Ico 0 (d 0 + 1), x 0 ^ (k - 0) * opVal n (Fin.tail d) (Q.coeff k) (Fin.tail x)
        (root n (Fin.tail d) (Q.coeff k)) = _
      rw [← Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih, Nat.sub_zero, mul_comm]
    · have hroot : root (n + 1) d P = lift 0 (root n (Fin.tail d) (Q.coeff 0)) := by
        change (if h : 0 < d 0 then _ else _) = _
        simp only [h, ↓reduceDIte]
        rfl
      have hd : d 0 = 0 := by omega
      rw [hroot, opVal_lift]
      simp only [Fin.val_zero]
      rw [ih, hd, Finset.sum_range_one, pow_zero, mul_one]

-- A bound on the ranks.
private theorem rank_lt_bound : ∀ (n : ℕ) (d : Fin n → ℕ) (s : Step n d), rank n d s < bound n d
  | 0, _, s => (s : Empty).elim
  | n + 1, d, s => by
    obtain e | ⟨t, s'⟩ := (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
    · change bound n (Fin.tail d) + (d 0 - e.val) < bound n (Fin.tail d) + d 0 + 1
      omega
    · change rank n (Fin.tail d) s' < bound n (Fin.tail d) + d 0 + 1
      have := rank_lt_bound n (Fin.tail d) s'
      omega

-- The operands of a step have smaller ranks.
private theorem rank_lt_of_mul_eq : ∀ (n : ℕ) (d : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ)
    (s t : Step n d), mul n d P s = Sum.inr t → rank n d t < rank n d s
  | 0, _, _, s, _ => (s : Empty).elim
  | n + 1, d, P, s, t => by
    obtain e | ⟨t₀, s'⟩ := (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
    · intro h
      change (if h : e.val + 1 < d 0 then _ else _) = _ at h
      split_ifs at h with he
      · obtain rfl := Sum.inr_injective h
        change bound n (Fin.tail d) + (d 0 - (e.val + 1)) < bound n (Fin.tail d) + (d 0 - e.val)
        omega
      · obtain ⟨u', -, rfl⟩ := lift_eq_inr h
        change rank n (Fin.tail d) u' < bound n (Fin.tail d) + (d 0 - e.val)
        have := rank_lt_bound n (Fin.tail d) u'
        omega
    · intro h
      obtain ⟨u', hu', rfl⟩ := lift_eq_inr h
      exact rank_lt_of_mul_eq n (Fin.tail d) _ s' u' hu'

private theorem rank_lt_of_add_eq : ∀ (n : ℕ) (d : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ)
    (s t : Step n d), add n d P s = Sum.inr t → rank n d t < rank n d s
  | 0, _, _, s, _ => (s : Empty).elim
  | n + 1, d, P, s, t => by
    obtain e | ⟨t₀, s'⟩ := (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
    · intro h
      obtain ⟨u', -, rfl⟩ := lift_eq_inr h
      change rank n (Fin.tail d) u' < bound n (Fin.tail d) + (d 0 - e.val)
      have := rank_lt_bound n (Fin.tail d) u'
      omega
    · intro h
      obtain ⟨u', hu', rfl⟩ := lift_eq_inr h
      exact rank_lt_of_add_eq n (Fin.tail d) _ s' u' hu'

-- The last step has the largest rank.
private theorem rank_le_of_root_eq : ∀ (n : ℕ) (d : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ)
    (r : Step n d), root n d P = Sum.inr r → ∀ s, rank n d s ≤ rank n d r
  | 0, _, _, r, _ => (r : Empty).elim
  | n + 1, d, P, r, hr => by
    intro s
    by_cases h : 0 < d 0
    · have hroot : root (n + 1) d P =
          Sum.inr (Sum.inl ⟨0, h⟩ : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d))) := by
        change (if h : 0 < d 0 then _ else _) = _
        simp only [h, ↓reduceDIte]
        rfl
      obtain rfl := Sum.inr_injective (hroot.symm.trans hr)
      obtain e | ⟨t, s'⟩ := (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
      · change bound n (Fin.tail d) + (d 0 - e.val) ≤ bound n (Fin.tail d) + (d 0 - 0)
        omega
      · change rank n (Fin.tail d) s' ≤ bound n (Fin.tail d) + (d 0 - 0)
        have := rank_lt_bound n (Fin.tail d) s'
        omega
    · have hroot : root (n + 1) d P =
          lift 0 (root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff 0)) := by
        change (if h : 0 < d 0 then _ else _) = _
        simp only [h, ↓reduceDIte]
      obtain ⟨r', hr', rfl⟩ := lift_eq_inr (hroot.symm.trans hr)
      obtain e | ⟨t, s'⟩ := (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
      · exact absurd e.isLt (by omega)
      · exact rank_le_of_root_eq n (Fin.tail d) _ r' hr' s'

-- So no step uses the last step as an operand.
private theorem mul_ne_root {n : ℕ} {d : Fin n → ℕ} {P : MvPolynomial (Fin n) ℝ} {r : Step n d}
    (hr : root n d P = Sum.inr r) (s : Step n d) : mul n d P s ≠ Sum.inr r := fun h =>
  absurd (rank_le_of_root_eq n d P r hr s) (not_le.2 (rank_lt_of_mul_eq n d P s r h))

private theorem add_ne_root {n : ℕ} {d : Fin n → ℕ} {P : MvPolynomial (Fin n) ℝ} {r : Step n d}
    (hr : root n d P = Sum.inr r) (s : Step n d) : add n d P s ≠ Sum.inr r := fun h =>
  absurd (rank_le_of_root_eq n d P r hr s) (not_le.2 (rank_lt_of_add_eq n d P s r h))

-- When some degree bound is positive, the result of the chain is a step.
private theorem exists_root_eq_inr : ∀ (n : ℕ) (d : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ),
    (∃ i, 0 < d i) → ∃ r, root n d P = Sum.inr r
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, d, P, ⟨i, hi⟩ => by
    by_cases h : 0 < d 0
    · refine ⟨Sum.inl ⟨0, h⟩, ?_⟩
      change (if h : 0 < d 0 then _ else _) = _
      simp only [h, ↓reduceDIte]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.succ = i :=
        Fin.exists_succ_eq.2 fun h0 => h (h0 ▸ hi)
      obtain ⟨r', hr'⟩ := exists_root_eq_inr n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff 0)
        ⟨j, hi⟩
      refine ⟨Sum.inr (0, r'), ?_⟩
      change (if h : 0 < d 0 then _ else _) = _
      simp only [h, ↓reduceDIte, hr']
      rfl

-- The values are continuous in the point.
theorem continuous_val : ∀ (n : ℕ) (d : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ)
    (s : Step n d), Continuous fun x => val n d P x s
  | 0, _, _, s => (s : Empty).elim
  | n + 1, d, P, s => by
    have htail : Continuous fun x : Fin (n + 1) → ℝ => Fin.tail x :=
      continuous_pi fun i => continuous_apply _
    obtain e | ⟨t, s'⟩ := (s : Fin (d 0) ⊕ (Fin (d 0 + 1) × Step n (Fin.tail d)))
    · change Continuous fun x : Fin (n + 1) → ℝ => ∑ k ∈ Ico e.val (d 0 + 1), x 0 ^ (k - e.val) *
        Sum.elim id (val n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff k) (Fin.tail x))
          (root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff k))
      refine continuous_multiset_sum _ fun k _ => ((continuous_apply 0).pow _).mul ?_
      cases root n (Fin.tail d) ((finSuccEquiv ℝ n P).coeff k) with
      | inl c => exact continuous_const
      | inr r => exact (continuous_val n (Fin.tail d) _ r).comp htail
    · exact (continuous_val n (Fin.tail d) _ s').comp htail


/-! ### The Horner chains of a system of polynomials -/

section System

variable {n r : ℕ} (F : Fin r → MvPolynomial (Fin n) ℝ)

-- The degree bounds of the chain of `F_j`: the highest power `d_ij` of `x_i` in `F_j`.
@[nolint docBlame]
noncomputable def degreeBounds (j : Fin r) : Fin n → ℕ := fun i => (F j).degreeOf i

-- The steps of the Horner chains of `F_1, …, F_r`.
@[nolint docBlame]
abbrev SysStep : Type := Σ j : Fin r, Step n (degreeBounds F j)

-- A step is final when it is the last step of its chain, whose equation is `F_j = 0`.
@[nolint docBlame]
def IsFinal (s : SysStep F) : Prop := root n (degreeBounds F s.1) (F s.1) = Sum.inr s.2

open Classical in
noncomputable instance : DecidablePred (IsFinal F) := fun _ => inferInstance

-- The intermediate steps: the steps that are not final.
@[nolint docBlame]
abbrev Inter : Type := {s : SysStep F // ¬IsFinal F s}

-- The number `D = ∑_j (∏_i (1 + d_ij) - 1)` of steps.
@[nolint docBlame]
noncomputable def numSteps : ℕ := ∑ j, (∏ i, (1 + degreeBounds F j i) - 1)

-- The variable, the operands and the value of a step of the system.
@[nolint docBlame]
noncomputable def sysVar (s : SysStep F) : Fin n := var n (degreeBounds F s.1) s.2

@[nolint docBlame]
noncomputable def sysMul (s : SysStep F) : ℝ ⊕ SysStep F :=
  Sum.map id (Sigma.mk s.1) (mul n (degreeBounds F s.1) (F s.1) s.2)

@[nolint docBlame]
noncomputable def sysAdd (s : SysStep F) : ℝ ⊕ SysStep F :=
  Sum.map id (Sigma.mk s.1) (add n (degreeBounds F s.1) (F s.1) s.2)

@[nolint docBlame]
noncomputable def sysVal (x : Fin n → ℝ) (s : SysStep F) : ℝ :=
  val n (degreeBounds F s.1) (F s.1) x s.2

theorem card_sysStep : Fintype.card (SysStep F) = numSteps F := by
  rw [Fintype.card_sigma, numSteps]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := card_step_add_one n (degreeBounds F j)
  omega

private theorem elim_map_sigma (x : Fin n → ℝ) (j : Fin r) (o : ℝ ⊕ Step n (degreeBounds F j)) :
    Sum.elim id (sysVal F x) (Sum.map id (Sigma.mk j) o) =
      opVal n (degreeBounds F j) (F j) x o := by
  cases o <;> rfl

theorem sysVal_eq (x : Fin n → ℝ) (s : SysStep F) :
    sysVal F x s = x (sysVar F s) * Sum.elim id (sysVal F x) (sysMul F s) +
      Sum.elim id (sysVal F x) (sysAdd F s) := by
  rw [sysMul, sysAdd, elim_map_sigma, elim_map_sigma]
  exact val_eq n (degreeBounds F s.1) (F s.1) x s.2

-- The value of the final step of the chain of `F_j` is `F_j`.
theorem sysVal_of_isFinal {s : SysStep F} (hs : IsFinal F s) (x : Fin n → ℝ) :
    sysVal F x s = eval x (F s.1) := by
  have := opVal_root n (degreeBounds F s.1) (F s.1) (fun i => le_rfl) x
  rw [hs] at this
  exact this

-- No step uses a final step as an operand.
private theorem sysMul_ne_of_isFinal {t : SysStep F} (ht : IsFinal F t) (s : SysStep F) :
    sysMul F s ≠ Sum.inr t := by
  intro h
  obtain ⟨j, s'⟩ := s
  obtain ⟨j', t'⟩ := t
  cases hm : mul n (degreeBounds F j) (F j) s' with
  | inl c => rw [sysMul, hm] at h; cases h
  | inr u =>
    rw [sysMul, hm] at h
    simp only [Sum.map_inr, Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, hu⟩ := h
    obtain rfl := eq_of_heq hu
    exact mul_ne_root ht s' hm

private theorem sysAdd_ne_of_isFinal {t : SysStep F} (ht : IsFinal F t) (s : SysStep F) :
    sysAdd F s ≠ Sum.inr t := by
  intro h
  obtain ⟨j, s'⟩ := s
  obtain ⟨j', t'⟩ := t
  cases hm : add n (degreeBounds F j) (F j) s' with
  | inl c => rw [sysAdd, hm] at h; cases h
  | inr u =>
    rw [sysAdd, hm] at h
    simp only [Sum.map_inr, Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, hu⟩ := h
    obtain rfl := eq_of_heq hu
    exact add_ne_root ht s' hm

private theorem rank_lt_of_sysMul_eq {s t : SysStep F} (h : sysMul F s = Sum.inr t) :
    rank n (degreeBounds F t.1) t.2 < rank n (degreeBounds F s.1) s.2 := by
  obtain ⟨j, s'⟩ := s
  cases hm : mul n (degreeBounds F j) (F j) s' with
  | inl c => rw [sysMul, hm] at h; cases h
  | inr u =>
    rw [sysMul, hm] at h
    simp only [Sum.map_inr, Sum.inr.injEq] at h
    subst h
    exact rank_lt_of_mul_eq n _ _ s' u hm

private theorem rank_lt_of_sysAdd_eq {s t : SysStep F} (h : sysAdd F s = Sum.inr t) :
    rank n (degreeBounds F t.1) t.2 < rank n (degreeBounds F s.1) s.2 := by
  obtain ⟨j, s'⟩ := s
  cases hm : add n (degreeBounds F j) (F j) s' with
  | inl c => rw [sysAdd, hm] at h; cases h
  | inr u =>
    rw [sysAdd, hm] at h
    simp only [Sum.map_inr, Sum.inr.injEq] at h
    subst h
    exact rank_lt_of_add_eq n _ _ s' u hm

-- Solving the chain equations step by step: values satisfying the equations of the intermediate
-- steps, and equal to the values at the final steps, are the values.
theorem eq_sysVal_of_forall (x : Fin n → ℝ) (Y : SysStep F → ℝ)
    (hY : ∀ s, ¬IsFinal F s →
      Y s = x (sysVar F s) * Sum.elim id Y (sysMul F s) + Sum.elim id Y (sysAdd F s))
    (hYf : ∀ s, IsFinal F s → Y s = sysVal F x s) : ∀ s, Y s = sysVal F x s := by
  suffices h : ∀ k, ∀ s : SysStep F, rank n (degreeBounds F s.1) s.2 < k → Y s = sysVal F x s from
    fun s => h _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ k ih =>
    intro s hs
    by_cases hf : IsFinal F s
    · exact hYf s hf
    have hop : ∀ o : ℝ ⊕ SysStep F, (∀ t, o = Sum.inr t →
        rank n (degreeBounds F t.1) t.2 < rank n (degreeBounds F s.1) s.2) →
        Sum.elim id Y o = Sum.elim id (sysVal F x) o := by
      intro o ho
      cases o with
      | inl c => rfl
      | inr t => exact ih t (by have := ho t rfl; omega)
    rw [hY s hf, sysVal_eq, hop _ fun t ht => rank_lt_of_sysMul_eq F ht,
      hop _ fun t ht => rank_lt_of_sysAdd_eq F ht]

-- A nonconstant polynomial involves some variable.
private theorem exists_degreeOf_pos {P : MvPolynomial (Fin n) ℝ} (hP : ∀ c : ℝ, P ≠ C c) :
    ∃ i, 0 < P.degreeOf i := by
  by_contra h
  simp only [not_exists, not_lt, Nat.le_zero] at h
  refine hP (P.coeff 0) (totalDegree_eq_zero_iff_eq_C.1 ?_)
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have hm0 : m = 0 := by
    ext i
    exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i hm).trans (h i).le)
  simp [hm0]

-- When no `F_j` is constant, each chain has a final step.
theorem exists_isFinal (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) (j : Fin r) :
    ∃ s : Step n (degreeBounds F j), IsFinal F ⟨j, s⟩ :=
  exists_root_eq_inr n (degreeBounds F j) (F j) (exists_degreeOf_pos (hF j))

end System


/-! ### The game -/

-- The three players, Alice, Bob and Critter in Datta's names.
@[nolint docBlame]
inductive Player
  | alice
  | bob
  | critter
  deriving DecidableEq

instance : Fintype Player :=
  ⟨{.alice, .bob, .critter}, fun p => by cases p <;> simp⟩

section Game

variable {n r : ℕ} (F : Fin r → MvPolynomial (Fin n) ℝ)

-- A system step is free when it is the final step of a chain `F_j` with `j ≥ n`: its weight is
-- not pinned.
@[nolint docBlame]
def IsFree (s : SysStep F) : Prop := IsFinal F s ∧ n ≤ s.1.val

open Classical in
noncomputable instance : DecidablePred (IsFree F) := fun _ => inferInstance

-- The pure strategies: Alice's `n + 1`, Bob's slack strategy and one for each intermediate step,
-- Critter's slack strategy and one for each step.
@[nolint docBlame]
def Act : Player → Type
  | .alice => Option (Fin n)
  | .bob => Option (Inter F)
  | .critter => Option (SysStep F)

noncomputable instance instFintypeAct : ∀ p, Fintype (Act F p)
  | .alice => inferInstanceAs (Fintype (Option (Fin n)))
  | .bob => inferInstanceAs (Fintype (Option (Inter F)))
  | .critter => inferInstanceAs (Fintype (Option (SysStep F)))

noncomputable instance instDecidableEqAct : ∀ p, DecidableEq (Act F p)
  | .alice => inferInstanceAs (DecidableEq (Option (Fin n)))
  | .bob => inferInstanceAs (DecidableEq (Option (Inter F)))
  | .critter => inferInstanceAs (DecidableEq (Option (SysStep F)))

instance instNonemptyAct : ∀ p, Nonempty (Act F p)
  | .alice => ⟨(none : Option (Fin n))⟩
  | .bob => ⟨(none : Option (Inter F))⟩
  | .critter => ⟨(none : Option (SysStep F))⟩

-- The variables of the weights of Alice's, Bob's and Critter's strategies.
@[nolint docBlame]
def aVar (i : Fin n) : Σ p, Act F p := ⟨.alice, (some i : Option (Fin n))⟩

@[nolint docBlame]
def bVar (t : Inter F) : Σ p, Act F p := ⟨.bob, (some t : Option (Inter F))⟩

@[nolint docBlame]
def cVar (s : SysStep F) : Σ p, Act F p := ⟨.critter, (some s : Option (SysStep F))⟩

-- The rescaled value `s_t b_t + δ_t` of an intermediate step, in Bob's weights; `0` at a final
-- step.
@[nolint docBlame]
noncomputable def lhs (sc δ : Inter F → ℝ) (s : SysStep F) : MvPolynomial (Σ p, Act F p) ℝ :=
  if h : IsFinal F s then 0 else C (sc ⟨s, h⟩) * X (bVar F ⟨s, h⟩) + C (δ ⟨s, h⟩)

-- An operand of a step, in Bob's weights.
@[nolint docBlame]
noncomputable def opPoly (sc δ : Inter F → ℝ) : ℝ ⊕ SysStep F → MvPolynomial (Σ p, Act F p) ℝ :=
  Sum.elim C (lhs F sc δ)

-- The polynomial `c_s - 1/(D + 1)` pinning Critter's weight of the step `s`.
@[nolint docBlame]
noncomputable def pin (s : SysStep F) : MvPolynomial (Σ p, Act F p) ℝ :=
  X (cVar F s) - C (1 / ((numSteps F : ℝ) + 1))

-- The prescribed expected cost of each pure strategy: `0` for the slack strategies; for Alice's
-- strategy `i < r`, the pin of the final step of the chain of `F_i`; for Bob's strategy `t`, the
-- pin of the step `t`; for Critter's strategy `s`, its chain equation.
@[nolint docBlame]
noncomputable def prescribedCost (sc δ : Inter F → ℝ) : ∀ p, Act F p → MvPolynomial (Σ p, Act F p) ℝ
  | .alice, a =>
    match (a : Option (Fin n)) with
    | none => 0
    | some i =>
      if h : i.val < r then
        match root n (degreeBounds F ⟨i.val, h⟩) (F ⟨i.val, h⟩) with
        | Sum.inr s => pin F ⟨⟨i.val, h⟩, s⟩
        | Sum.inl _ => 0
      else 0
  | .bob, a =>
    match (a : Option (Inter F)) with
    | none => 0
    | some t => pin F t.1
  | .critter, a =>
    match (a : Option (SysStep F)) with
    | none => 0
    | some s =>
      lhs F sc δ s - (X (aVar F (sysVar F s)) * opPoly F sc δ (sysMul F s) +
        opPoly F sc δ (sysAdd F s))


/-- **Datta's three-player Horner-chain game.** Let $F_1, \dots, F_r$ be real polynomials in $n$
variables, none of them constant, let $d_{ij}$ be the highest power of $x_i$ in $F_j$, and set
$D = \sum_{j=1}^r \bigl(\prod_{i=1}^n (1 + d_{ij}) - 1\bigr)$. Expanding each $F_j$ by Horner's
rule one variable at a time, in the first variable with coefficients that are polynomials in the
others, which are expanded in the same way, gives a chain of $D$ steps, each multiplying an
earlier step's value or a constant by a variable and adding another earlier step's value or a
constant. The last step of the chain of $F_j$ computes $F_j$; the other $D - r$ steps are the
intermediate steps. *Datta's Horner-chain game* is the three-player game in which
- the first player has $n + 1$ pure strategies, a slack strategy and one strategy for each
  variable, whose weights $a_1, \dots, a_n$ play the role of $x_1, \dots, x_n$;
- the second player has $D - r + 1$ pure strategies, a slack strategy and one strategy for each
  intermediate step $t$, whose weight $b_t$ stands for the value $s_t b_t + \delta_t$ of the step,
  for given constants $s_t$ and $\delta_t$;
- the third player has $D + 1$ pure strategies, a slack strategy and one strategy for each step $t$,
  with weights $c_0$ and $c_t$.

Each pure strategy has a prescribed cost, a polynomial in the weights. A slack strategy costs $0$.
The third player's strategy $t$ costs the chain equation of the step $t$ in $a$ and the rescaled
$b$: the value $s_t b_t + \delta_t$ of an intermediate step, or $0$ for the last step of a chain,
minus the variable times the first operand plus the second, where an operand is a constant or the
value $s_u b_u + \delta_u$ of an intermediate step $u$. The second player's strategy $t$ costs
$c_t - 1/(D + 1)$. The first player's strategy $i$ costs $c_t - 1/(D + 1)$ for the last step $t$ of
the chain of $F_i$ when $i \le r$, and $0$ when $i > r$. The game's cost of a pure profile to a
player is the prescribed cost of the player's strategy, evaluated at the profile's vertex (each
player's weight $1$ on her strategy in the profile and $0$ on her other strategies).

Source: introduced here, for the game of Ruchira S. Datta, "Universality of Nash equilibria",
*Mathematics of Operations Research* 28(3) (2003), 424–432 (the proof of Theorem 5), which is built
there for $m$ polynomial equations from the same chain equations, with the third player's weights
pinned to $1/D$ (numbering of arXiv:math/0301001, the version read). -/
noncomputable def hornerChainGame (sc δ : Inter F → ℝ) : Player → (∀ p, Act F p) → ℝ :=
  fun p s => eval (fun v => if v.2 = s v.1 then 1 else 0) (prescribedCost F sc δ p (s p))

/-! ### Block-affinity and the variables of the prescribed costs -/

-- Every monomial has degree at most one in each player's block of variables.
private def IsBlockAffine (q : MvPolynomial (Σ p, Act F p) ℝ) : Prop :=
  ∀ m ∈ q.support, ∀ p, ∑ b, m ⟨p, b⟩ ≤ 1

private theorem sum_single_apply (v : Σ p, Act F p) (p : Player) :
    ∑ b : Act F p, (Finsupp.single v 1 : (Σ p, Act F p) →₀ ℕ) ⟨p, b⟩ =
      if v.1 = p then 1 else 0 := by
  obtain ⟨p', b'⟩ := v
  by_cases hp : p' = p
  · subst hp
    simp [Finsupp.single_apply]
  · rw [if_neg hp]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finsupp.single_apply]
    exact if_neg fun h => hp (congrArg Sigma.fst h).symm

private theorem isBlockAffine_zero : IsBlockAffine F 0 := by
  intro m hm
  simp at hm

private theorem isBlockAffine_C (c : ℝ) : IsBlockAffine F (C c) := by
  intro m hm p
  classical
  rw [support_C] at hm
  split_ifs at hm
  · simp at hm
  · rw [Finset.mem_singleton] at hm
    simp [hm]

private theorem isBlockAffine_add {q q' : MvPolynomial (Σ p, Act F p) ℝ} (hq : IsBlockAffine F q)
    (hq' : IsBlockAffine F q') : IsBlockAffine F (q + q') := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact hq m h
  · exact hq' m h

private theorem isBlockAffine_sub {q q' : MvPolynomial (Σ p, Act F p) ℝ} (hq : IsBlockAffine F q)
    (hq' : IsBlockAffine F q') : IsBlockAffine F (q - q') := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_sub _ q q' hm) with h | h
  · exact hq m h
  · exact hq' m h

private theorem isBlockAffine_C_mul {q : MvPolynomial (Σ p, Act F p) ℝ} (hq : IsBlockAffine F q)
    (c : ℝ) : IsBlockAffine F (C c * q) := by
  intro m hm
  rw [C_mul'] at hm
  exact hq m (support_smul hm)

private theorem isBlockAffine_X (v : Σ p, Act F p) : IsBlockAffine F (X v) := by
  intro m hm p
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  rw [sum_single_apply]
  split_ifs <;> omega

private theorem isBlockAffine_X_mul_X {v w : Σ p, Act F p} (hvw : v.1 ≠ w.1) :
    IsBlockAffine F (X v * X w) := by
  intro m hm p
  rw [X, X, monomial_mul_monomial, one_mul] at hm
  rw [Finset.mem_singleton.1 (support_monomial_subset hm)]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, sum_single_apply]
  split_ifs with h1 h2 <;> first | omega | exact absurd (h1.trans h2.symm) hvw

-- The variables of a polynomial avoid the block of the player `p`.
private def Avoids (p : Player) (q : MvPolynomial (Σ p, Act F p) ℝ) : Prop := ∀ v ∈ q.vars, v.1 ≠ p

private theorem avoids_zero (p : Player) : Avoids F p 0 := by
  intro v hv
  simp at hv

private theorem avoids_C (p : Player) (c : ℝ) : Avoids F p (C c) := by
  intro v hv
  simp at hv

private theorem avoids_X {p : Player} {v : Σ p, Act F p} (hv : v.1 ≠ p) : Avoids F p (X v) := by
  intro w hw
  rw [vars_X, Finset.mem_singleton] at hw
  rwa [hw]

private theorem avoids_add {p : Player} {q q' : MvPolynomial (Σ p, Act F p) ℝ} (hq : Avoids F p q)
    (hq' : Avoids F p q') : Avoids F p (q + q') := by
  classical
  intro v hv
  rcases Finset.mem_union.1 (vars_add_subset q q' hv) with h | h
  · exact hq v h
  · exact hq' v h

private theorem avoids_sub {p : Player} {q q' : MvPolynomial (Σ p, Act F p) ℝ} (hq : Avoids F p q)
    (hq' : Avoids F p q') : Avoids F p (q - q') := by
  classical
  intro v hv
  rcases Finset.mem_union.1 (MvPolynomial.vars_sub_subset q hv) with h | h
  · exact hq v h
  · exact hq' v h

private theorem avoids_mul {p : Player} {q q' : MvPolynomial (Σ p, Act F p) ℝ} (hq : Avoids F p q)
    (hq' : Avoids F p q') : Avoids F p (q * q') := by
  classical
  intro v hv
  rcases Finset.mem_union.1 (vars_mul q q' hv) with h | h
  · exact hq v h
  · exact hq' v h

variable (sc δ : Inter F → ℝ)

private theorem isBlockAffine_lhs (s : SysStep F) : IsBlockAffine F (lhs F sc δ s) := by
  unfold lhs
  split_ifs
  · exact isBlockAffine_zero F
  · exact isBlockAffine_add F (isBlockAffine_C_mul F (isBlockAffine_X F _) _) (isBlockAffine_C F _)

private theorem isBlockAffine_opPoly (o : ℝ ⊕ SysStep F) : IsBlockAffine F (opPoly F sc δ o) := by
  cases o with
  | inl c => exact isBlockAffine_C F c
  | inr t => exact isBlockAffine_lhs F sc δ t

private theorem isBlockAffine_X_mul_opPoly (i : Fin n) (o : ℝ ⊕ SysStep F) :
    IsBlockAffine F (X (aVar F i) * opPoly F sc δ o) := by
  cases o with
  | inl c =>
    change IsBlockAffine F (X (aVar F i) * C c)
    rw [mul_comm]
    exact isBlockAffine_C_mul F (isBlockAffine_X F _) c
  | inr t =>
    change IsBlockAffine F (X (aVar F i) * lhs F sc δ t)
    unfold lhs
    split_ifs
    · rw [mul_zero]
      exact isBlockAffine_zero F
    · rw [mul_add, ← mul_assoc, mul_comm (X (aVar F i)) (C _), mul_assoc, mul_comm (X _) (C _)]
      exact isBlockAffine_add F
        (isBlockAffine_C_mul F (isBlockAffine_X_mul_X F (by simp [aVar, bVar])) _)
        (isBlockAffine_C_mul F (isBlockAffine_X F _) _)

private theorem isBlockAffine_pin (s : SysStep F) : IsBlockAffine F (pin F s) :=
  isBlockAffine_sub F (isBlockAffine_X F _) (isBlockAffine_C F _)

private theorem isBlockAffine_g : ∀ p a, IsBlockAffine F (prescribedCost F sc δ p a)
  | .alice, a => by
    cases a with
    | none => exact isBlockAffine_zero F
    | some i =>
      change IsBlockAffine F (if h : i.val < r then _ else 0)
      split_ifs with h
      · split
        · exact isBlockAffine_pin F _
        · exact isBlockAffine_zero F
      · exact isBlockAffine_zero F
  | .bob, a => by
    cases a with
    | none => exact isBlockAffine_zero F
    | some t => exact isBlockAffine_pin F _
  | .critter, a => by
    cases a with
    | none => exact isBlockAffine_zero F
    | some s =>
      exact isBlockAffine_sub F (isBlockAffine_lhs F sc δ s)
        (isBlockAffine_add F (isBlockAffine_X_mul_opPoly F sc δ _ _)
          (isBlockAffine_opPoly F sc δ _))

private theorem avoids_lhs {p : Player} (hp : p ≠ .bob) (s : SysStep F) :
    Avoids F p (lhs F sc δ s) := by
  unfold lhs
  split_ifs
  · exact avoids_zero F p
  · exact avoids_add F (avoids_mul F (avoids_C F p _) (avoids_X F (Ne.symm hp)))
      (avoids_C F p _)

private theorem avoids_opPoly {p : Player} (hp : p ≠ .bob) (o : ℝ ⊕ SysStep F) :
    Avoids F p (opPoly F sc δ o) := by
  cases o with
  | inl c => exact avoids_C F p c
  | inr t => exact avoids_lhs F sc δ hp t

private theorem avoids_pin {p : Player} (hp : p ≠ .critter) (s : SysStep F) :
    Avoids F p (pin F s) :=
  avoids_sub F (avoids_X F (Ne.symm hp)) (avoids_C F p _)

private theorem avoids_g : ∀ p a, ∀ v ∈ (prescribedCost F sc δ p a).vars, v.1 ≠ p
  | .alice, a => by
    cases a with
    | none => exact avoids_zero F _
    | some i =>
      change Avoids F .alice (if h : i.val < r then _ else 0)
      split_ifs with h
      · split
        · exact avoids_pin F (by decide) _
        · exact avoids_zero F _
      · exact avoids_zero F _
  | .bob, a => by
    cases a with
    | none => exact avoids_zero F _
    | some t => exact avoids_pin F (by decide) _
  | .critter, a => by
    cases a with
    | none => exact avoids_zero F _
    | some s =>
      exact avoids_sub F (avoids_lhs F sc δ (by decide) s)
        (avoids_add F (avoids_mul F (avoids_X F (by simp [aVar]))
            (avoids_opPoly F sc δ (by decide) _))
          (avoids_opPoly F sc δ (by decide) _))


/-! ### The totally mixed equilibria -/

private theorem forall_player {P : Player → Prop} : (∀ p, P p) ↔ P .alice ∧ P .bob ∧ P .critter :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h1, h2, h3⟩ p => by cases p <;> assumption⟩

private theorem sum_act_alice (f : Act F .alice → ℝ) :
    ∑ u, f u = f (none : Option (Fin n)) + ∑ i : Fin n, f (some i) :=
  Fintype.sum_option f

private theorem sum_act_bob (f : Act F .bob → ℝ) :
    ∑ u, f u = f (none : Option (Inter F)) + ∑ t : Inter F, f (some t) :=
  Fintype.sum_option f

private theorem sum_act_critter (f : Act F .critter → ℝ) :
    ∑ u, f u = f (none : Option (SysStep F)) + ∑ s : SysStep F, f (some s) :=
  Fintype.sum_option f

variable {F sc δ}

private theorem eval_lhs (x : ∀ p, Act F p → ℝ) (s : SysStep F) :
    eval (fun v => x v.1 v.2) (lhs F sc δ s) =
      if h : IsFinal F s then 0 else sc ⟨s, h⟩ * x .bob (some ⟨s, h⟩) + δ ⟨s, h⟩ := by
  unfold lhs
  split_ifs <;> simp [bVar]

private theorem eval_pin (x : ∀ p, Act F p → ℝ) (s : SysStep F) :
    eval (fun v => x v.1 v.2) (pin F s) = x .critter (some s) - 1 / ((numSteps F : ℝ) + 1) := by
  simp [pin, cVar]

-- The final step of the chain of `F_j`, when `F_j` is not constant.
private theorem isFinal_iff_root {s : SysStep F} :
    IsFinal F s ↔ root n (degreeBounds F s.1) (F s.1) = Sum.inr s.2 := Iff.rfl

variable (sc δ) in
private theorem eval_g_alice (x : ∀ p, Act F p → ℝ) (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) (i : Fin n) :
    eval (fun v => x v.1 v.2) (prescribedCost F sc δ .alice (some i)) = 0 ↔
      ∀ s : SysStep F, IsFinal F s → s.1.val = i.val →
        x .critter (some s) = 1 / ((numSteps F : ℝ) + 1) := by
  change eval _ (if h : i.val < r then _ else 0) = 0 ↔ _
  split_ifs with h
  · obtain ⟨s₀, hs₀⟩ := exists_isFinal F hF ⟨i.val, h⟩
    rw [isFinal_iff_root] at hs₀
    rw [hs₀]
    change eval _ (pin F ⟨⟨i.val, h⟩, s₀⟩) = 0 ↔ _
    rw [eval_pin, sub_eq_zero]
    constructor
    · rintro hx ⟨j, s⟩ hs hj
      obtain rfl : j = ⟨i.val, h⟩ := Fin.ext hj
      rw [isFinal_iff_root, hs₀] at hs
      obtain rfl := Sum.inr_injective hs
      exact hx
    · intro hx
      exact hx ⟨⟨i.val, h⟩, s₀⟩ hs₀ rfl
  · rw [map_zero]
    simp only [true_iff]
    intro s _ hs
    exact absurd (hs ▸ s.1.isLt) h


variable (sc δ) in
-- The characterization without the hypothesis that the common zeros lie in the open simplex:
-- the first player's weights on the variables are then positive with sum less than `1`, and the
-- constants are asked to be admissible only at the common zeros in the open simplex.
theorem exists_isTotallyMixedNash_hornerChainGame_iff_simplex (hF : ∀ j, ∀ c : ℝ, F j ≠ C c)
    (hsc : ∀ t, sc t ≠ 0)
    (hadm : ∀ a : Fin n → ℝ, (∀ j, eval a (F j) = 0) → (∀ i, 0 < a i) → ∑ i, a i < 1 →
      (∀ t, 0 < (sysVal F a t.1 - δ t) / sc t) ∧ ∑ t, (sysVal F a t.1 - δ t) / sc t < 1)
    (x : ∀ p, Act F p → ℝ) :
    (∃ σ : ∀ p, StdSimplex ℝ (Act F p), (∀ p u, (σ p).weights u = x p u) ∧
        IsTotallyMixedNash (hornerChainGame F sc δ) σ) ↔
      (∀ j, eval (fun i => x .alice (some i)) (F j) = 0) ∧ (∀ i, 0 < x .alice (some i)) ∧
      ∑ i, x .alice (some i) < 1 ∧ x .alice none = 1 - ∑ i, x .alice (some i) ∧
      (∀ t, x .bob (some t) = (sysVal F (fun i => x .alice (some i)) t.1 - δ t) / sc t) ∧
      x .bob none = 1 - ∑ t, x .bob (some t) ∧
      (∀ s, ¬IsFree F s → x .critter (some s) = 1 / ((numSteps F : ℝ) + 1)) ∧
      (∀ s, IsFree F s → 0 < x .critter (some s)) ∧
      0 < x .critter none ∧ x .critter none + ∑ s, x .critter (some s) = 1 := by
  rw [(eval_costPolynomial_some_eq_of_blockAffine (prescribedCost F sc δ) (isBlockAffine_g F sc δ)
    (avoids_g F sc δ) (hornerChainGame F sc δ) fun p s => rfl).2 x]
  set w : (Σ p, Act F p) → ℝ := fun v => x v.1 v.2 with hw
  set a : Fin n → ℝ := fun i => x .alice (some i) with ha
  set L : SysStep F → ℝ := fun s => eval w (lhs F sc δ s) with hL
  have hop : ∀ o, eval w (opPoly F sc δ o) = Sum.elim id L o := by
    intro o
    cases o with
    | inl c => exact eval_C c
    | inr t => rfl
  have hcrit : ∀ s, eval w (prescribedCost F sc δ .critter (some s)) =
      L s - (a (sysVar F s) * Sum.elim id L (sysMul F s) + Sum.elim id L (sysAdd F s)) := by
    intro s
    change eval w (lhs F sc δ s - (X (aVar F (sysVar F s)) * opPoly F sc δ (sysMul F s) +
      opPoly F sc δ (sysAdd F s))) = _
    rw [map_sub, map_add, map_mul, hop, hop, eval_X]
    rfl
  have hLi : ∀ t : Inter F, L t.1 = sc t * x .bob (some t) + δ t := by
    intro t
    change eval w (lhs F sc δ t.1) = _
    rw [eval_lhs]
    split_ifs with h
    · exact absurd h t.2
    · rfl
  have hLf : ∀ s, IsFinal F s → L s = 0 := by
    intro s hs
    change eval w (lhs F sc δ s) = _
    rw [eval_lhs]
    split_ifs
    rfl
  -- The operands of a step are constants or intermediate steps.
  have hmulI : ∀ s t, sysMul F s = Sum.inr t → ¬IsFinal F t := fun s t h hf =>
    sysMul_ne_of_isFinal F hf s h
  have haddI : ∀ s t, sysAdd F s = Sum.inr t → ¬IsFinal F t := fun s t h hf =>
    sysAdd_ne_of_isFinal F hf s h
  have helim : ∀ (f f' : SysStep F → ℝ) (o : ℝ ⊕ SysStep F),
      (∀ t, o = Sum.inr t → f t = f' t) → Sum.elim id f o = Sum.elim id f' o := by
    intro f f' o h
    cases o with
    | inl c => rfl
    | inr t => exact h t rfl
  have heq : (∀ p (u v : Act F p),
      eval w (prescribedCost F sc δ p u) = eval w (prescribedCost F sc δ p v)) ↔
      (∀ i : Fin n, eval w (prescribedCost F sc δ .alice (some i)) = 0) ∧
      (∀ t : Inter F, eval w (prescribedCost F sc δ .bob (some t)) = 0) ∧
      (∀ s : SysStep F, eval w (prescribedCost F sc δ .critter (some s)) = 0) := by
    rw [forall_player]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i => (h1 (some i) none).trans (map_zero _),
        fun t => (h2 (some t) none).trans (map_zero _),
        fun s => (h3 (some s) none).trans (map_zero _)⟩
    · rintro ⟨h1, h2, h3⟩
      have e1 : ∀ u : Act F .alice, eval w (prescribedCost F sc δ .alice u) = 0 := fun u =>
        match (u : Option (Fin n)) with
        | none => map_zero _
        | some i => h1 i
      have e2 : ∀ u : Act F .bob, eval w (prescribedCost F sc δ .bob u) = 0 := fun u =>
        match (u : Option (Inter F)) with
        | none => map_zero _
        | some t => h2 t
      have e3 : ∀ u : Act F .critter, eval w (prescribedCost F sc δ .critter u) = 0 := fun u =>
        match (u : Option (SysStep F)) with
        | none => map_zero _
        | some s => h3 s
      exact ⟨fun u v => (e1 u).trans (e1 v).symm, fun u v => (e2 u).trans (e2 v).symm,
        fun u v => (e3 u).trans (e3 v).symm⟩
  rw [heq]
  constructor
  · rintro ⟨hpos, hsum, ha', hb', hc'⟩
    obtain ⟨hpa, hpb, hpc⟩ := forall_player.1 hpos
    obtain ⟨hsa, hsb, hsc'⟩ := forall_player.1 hsum
    rw [sum_act_alice] at hsa
    rw [sum_act_bob] at hsb
    rw [sum_act_critter] at hsc'
    -- Solve the chain equations.
    set Y : SysStep F → ℝ := fun s => if IsFinal F s then sysVal F a s else L s with hY
    have hYsol : ∀ s, Y s = sysVal F a s := by
      refine eq_sysVal_of_forall F a Y (fun s hs => ?_) (fun s hs => by simp [hY, hs])
      have h0 := hc' s
      rw [hcrit] at h0
      have hYL : ∀ o : ℝ ⊕ SysStep F, (∀ t, o = Sum.inr t → ¬IsFinal F t) →
          Sum.elim id Y o = Sum.elim id L o := fun o ho =>
        helim Y L o fun t ht => by simp [hY, ho t ht]
      rw [hYL _ (hmulI s), hYL _ (haddI s)]
      simp only [hY, hs, ↓reduceIte]
      linarith
    have hYL' : ∀ o : ℝ ⊕ SysStep F, (∀ t, o = Sum.inr t → ¬IsFinal F t) →
        Sum.elim id L o = Sum.elim id (sysVal F a) o := fun o ho =>
      helim L (sysVal F a) o fun t ht => by
        have := hYsol t
        simp only [hY, ho t ht, ↓reduceIte] at this
        exact this
    refine ⟨fun j => ?_, fun i => hpa (some i), by linarith [hpa none], by linarith, fun t => ?_,
      by linarith, fun s hs => ?_, fun s _ => hpc (some s), hpc none, hsc'⟩
    · obtain ⟨s₀, hs₀⟩ := exists_isFinal F hF j
      have h0 := hc' ⟨j, s₀⟩
      rw [hcrit, hLf _ hs₀, hYL' _ (hmulI _), hYL' _ (haddI _), ← sysVal_eq,
        sysVal_of_isFinal F hs₀] at h0
      linarith
    · have := hYsol t.1
      simp only [hY, t.2, ↓reduceIte] at this
      rw [hLi] at this
      rw [eq_div_iff (hsc t)]
      linarith
    · by_cases hf : IsFinal F s
      · have hlt : s.1.val < n := by
          by_contra hge
          exact hs ⟨hf, by omega⟩
        exact (eval_g_alice sc δ x hF ⟨s.1.val, hlt⟩).1 (ha' ⟨s.1.val, hlt⟩) s hf rfl
      · have h0 := hb' ⟨s, hf⟩
        change eval w (pin F s) = 0 at h0
        rw [eval_pin] at h0
        linarith
  · rintro ⟨hFa, hapos, hasum, hA0, hB, hB0, hCpin, hCfree, hC0, hCsum⟩
    obtain ⟨hbpos, hbsum⟩ := hadm a hFa hapos hasum
    have hD : (0 : ℝ) < 1 / ((numSteps F : ℝ) + 1) := by positivity
    have hLv : ∀ s, ¬IsFinal F s → L s = sysVal F a s := by
      intro s hs
      rw [hLi ⟨s, hs⟩, hB ⟨s, hs⟩, mul_div_cancel₀ _ (hsc _)]
      ring
    have hLo : ∀ o : ℝ ⊕ SysStep F, (∀ t, o = Sum.inr t → ¬IsFinal F t) →
        Sum.elim id L o = Sum.elim id (sysVal F a) o := fun o ho =>
      helim L (sysVal F a) o fun t ht => hLv t (ho t ht)
    have hbsum' : ∑ t, x .bob (some t) < 1 := by
      rw [Finset.sum_congr rfl fun t _ => hB t]
      exact hbsum
    refine ⟨forall_player.2 ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩,
      forall_player.2 ⟨?_, ?_, ?_⟩, fun i => ?_, fun t => ?_, fun s => ?_⟩
    · match (u : Option (Fin n)) with
      | none => change 0 < x .alice none; rw [hA0]; linarith
      | some i => exact hapos i
    · match (u : Option (Inter F)) with
      | none => change 0 < x .bob none; rw [hB0]; linarith
      | some t => change 0 < x .bob (some t); rw [hB t]; exact hbpos t
    · match (u : Option (SysStep F)) with
      | none => exact hC0
      | some s =>
        change 0 < x .critter (some s)
        by_cases hs : IsFree F s
        · exact hCfree s hs
        · rw [hCpin s hs]
          exact hD
    · rw [sum_act_alice, hA0]
      ring
    · rw [sum_act_bob, hB0]
      ring
    · rw [sum_act_critter]
      exact hCsum
    · exact (eval_g_alice sc δ x hF i).2 fun s hs hsi =>
        hCpin s fun hfree => by have := hfree.2; omega
    · change eval w (pin F t.1) = 0
      rw [eval_pin, hCpin t.1 fun hfree => t.2 hfree.1, sub_self]
    · rw [hcrit, hLo _ (hmulI s), hLo _ (haddI s), ← sysVal_eq]
      by_cases hf : IsFinal F s
      · rw [hLf s hf, sysVal_of_isFinal F hf, hFa]
        ring
      · rw [hLv s hf, sub_self]


variable (sc δ) in
/-- **Totally mixed equilibria of the Horner-chain game encode the zero set.** Let
$F_1, \dots, F_r$ be real polynomials in $n$ variables, none of them constant, whose common zeros
lie in the open simplex $\{x : x_i > 0 \text{ for all } i,\ \sum_i x_i < 1\}$, let $d_{ij}$ be the
highest power of $x_i$ in $F_j$ and $D = \sum_j \bigl(\prod_i (1 + d_{ij}) - 1\bigr)$, and let $G$
be Datta's Horner-chain game of $F_1, \dots, F_r$ for constants $s_t \ne 0$ and $\delta_t$ such
that, at every common zero $x$, the rescaled Horner values $(v_t(x) - \delta_t)/s_t$ of the
intermediate steps $t$, where $v_t(x)$ is the value of the step at $x$, are positive with sum less
than $1$. A profile of weights $a_0, a_1, \dots, a_n$ of the first player, $b_0$ and $b_t$ of the
second and $c_0$ and $c_t$ of the third is that of a totally mixed Nash equilibrium of $G$ exactly
when
- $x = (a_1, \dots, a_n)$ satisfies $F_j(x) = 0$ for all $j$, and $a_0 = 1 - \sum_i a_i$;
- the second player's weights are the rescaled Horner values $b_t = (v_t(x) - \delta_t)/s_t$, and
  $b_0 = 1 - \sum_t b_t$;
- the third player's weights $c_t$ equal $1/(D + 1)$, except at the last steps of the chains of
  the $F_j$ with $j > n$, $\max(r - n, 0)$ of them, where they are constrained only by $c_t > 0$,
  together with $c_0 > 0$ and $c_0 + \sum_t c_t = 1$.

Source's version: Theorem 5 states, with $D = -1 + \sum_j \prod_i (1 + d_{ij})$ and no condition
on constancy, that some three-player game with $n + 1$, $D - m + 1$ and $D + 1$ pure strategies has
its set of totally mixed equilibria isomorphic to the zero set. Its proof builds the game from
$\prod_i (1 + d_{ij}) - 1$ chain equations for each $F_j$, solves them one step at a time to set the
second player's weights at each point of the zero set, and pins weights of the third player to
$1/D$, leaving $m - n$ of them free when $m > n$. Here $D$ counts the proof's equations, which is
Theorem 5's $D$ only for $m = 1$; no $F_j$ is constant, since a constant $F_j$ has no step and
nothing would encode $F_j = 0$; and the weights are pinned to $1/(D + 1)$, since $1/D$ leaves the
third player's slack weight $0$ when $m \le n$.

Source: Ruchira S. Datta, "Universality of Nash equilibria", *Mathematics of Operations Research*
28(3) (2003), 424–432, Theorem 5 and its proof (numbering of arXiv:math/0301001, the version
read). -/
theorem exists_isTotallyMixedNash_hornerChainGame_iff (hF : ∀ j, ∀ c : ℝ, F j ≠ C c)
    (hZ : ∀ a : Fin n → ℝ, (∀ j, eval a (F j) = 0) → (∀ i, 0 < a i) ∧ ∑ i, a i < 1)
    (hsc : ∀ t, sc t ≠ 0)
    (hadm : ∀ a : Fin n → ℝ, (∀ j, eval a (F j) = 0) →
      (∀ t, 0 < (sysVal F a t.1 - δ t) / sc t) ∧ ∑ t, (sysVal F a t.1 - δ t) / sc t < 1)
    (x : ∀ p, Act F p → ℝ) :
    (∃ σ : ∀ p, StdSimplex ℝ (Act F p), (∀ p u, (σ p).weights u = x p u) ∧
        IsTotallyMixedNash (hornerChainGame F sc δ) σ) ↔
      (∀ j, eval (fun i => x .alice (some i)) (F j) = 0) ∧
      x .alice none = 1 - ∑ i, x .alice (some i) ∧
      (∀ t, x .bob (some t) = (sysVal F (fun i => x .alice (some i)) t.1 - δ t) / sc t) ∧
      x .bob none = 1 - ∑ t, x .bob (some t) ∧
      (∀ s, ¬IsFree F s → x .critter (some s) = 1 / ((numSteps F : ℝ) + 1)) ∧
      (∀ s, IsFree F s → 0 < x .critter (some s)) ∧
      0 < x .critter none ∧ x .critter none + ∑ s, x .critter (some s) = 1 := by
  rw [exists_isTotallyMixedNash_hornerChainGame_iff_simplex sc δ hF hsc
    (fun a ha _ _ => hadm a ha) x]
  constructor
  · rintro ⟨h1, -, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨hp, hs⟩ := hZ _ h1
    exact ⟨h1, hp, hs, h2⟩

/-! ### Counting strategies, and the rescaling constants -/

variable (F)

-- The final step of the chain of `F_j`, when no `F_j` is constant.
private noncomputable def finalStep (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) (j : Fin r) : SysStep F :=
  ⟨j, (exists_isFinal F hF j).choose⟩

private theorem isFinal_finalStep (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) (j : Fin r) :
    IsFinal F (finalStep F hF j) :=
  (exists_isFinal F hF j).choose_spec

private theorem eq_finalStep (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) {s : SysStep F} (hs : IsFinal F s) :
    s = finalStep F hF s.1 := by
  obtain ⟨j, s'⟩ := s
  exact Sigma.ext rfl (heq_of_eq (Sum.inr_injective (hs.symm.trans (isFinal_finalStep F hF j))))

theorem card_isFinal (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) :
    Fintype.card {s : SysStep F // IsFinal F s} = r := by
  have := Fintype.card_of_bijective (f := fun j : Fin r =>
    (⟨finalStep F hF j, isFinal_finalStep F hF j⟩ : {s : SysStep F // IsFinal F s}))
      ⟨fun j j' h => congrArg (fun u : {s : SysStep F // IsFinal F s} => u.1.1) h,
        fun ⟨s, hs⟩ => ⟨s.1, Subtype.ext (eq_finalStep F hF hs).symm⟩⟩
  rw [Fintype.card_fin] at this
  exact this.symm

theorem card_inter (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) : Fintype.card (Inter F) = numSteps F - r := by
  rw [Fintype.card_subtype_compl, card_sysStep, card_isFinal F hF]

theorem card_isFree (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) :
    Fintype.card {s : SysStep F // IsFree F s} = r - n := by
  have hbij : Function.Bijective (fun k : Fin (r - n) =>
      (⟨finalStep F hF ⟨n + k.val, by omega⟩, isFinal_finalStep F hF _,
        Nat.le_add_right n k.val⟩ : {s : SysStep F // IsFree F s})) := by
    refine ⟨fun k k' h => ?_, fun ⟨s, hs⟩ => ⟨⟨s.1.val - n, by
      have := s.1.isLt; have := hs.2; omega⟩, ?_⟩⟩
    · have := congrArg (fun u : {s : SysStep F // IsFree F s} => u.1.1.val) h
      exact Fin.ext (by simpa [finalStep] using this)
    · refine Subtype.ext ?_
      change finalStep F hF _ = s
      refine Eq.trans ?_ (eq_finalStep F hF hs.1).symm
      have h2 := hs.2
      congr 1
      ext
      simp only
      omega
  have := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin] at this
  exact this.symm

theorem card_act_alice : Fintype.card (Act F .alice) = n + 1 := by
  change Fintype.card (Option (Fin n)) = n + 1
  rw [Fintype.card_option, Fintype.card_fin]

theorem card_act_bob (hF : ∀ j, ∀ c : ℝ, F j ≠ C c) :
    Fintype.card (Act F .bob) = numSteps F - r + 1 := by
  change Fintype.card (Option (Inter F)) = _
  rw [Fintype.card_option, card_inter F hF]

theorem card_act_critter : Fintype.card (Act F .critter) = numSteps F + 1 := by
  change Fintype.card (Option (SysStep F)) = _
  rw [Fintype.card_option, card_sysStep]

-- Admissible rescaling constants exist for the common zeros in the open simplex: the values of the
-- intermediate steps are bounded there.
theorem exists_admissible_simplex :
    ∃ sc δ : Inter F → ℝ, (∀ t, sc t ≠ 0) ∧ ∀ a : Fin n → ℝ, (∀ j, eval a (F j) = 0) →
      (∀ i, 0 < a i) → ∑ i, a i < 1 →
      (∀ t, 0 < (sysVal F a t.1 - δ t) / sc t) ∧ ∑ t, (sysVal F a t.1 - δ t) / sc t < 1 := by
  have hKc : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hbound : ∀ t : Inter F, ∃ M, ∀ a ∈ Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
      ‖sysVal F a t.1‖ ≤ M := fun t =>
    hKc.exists_bound_of_continuousOn (continuous_val n _ _ _).continuousOn
  choose M hM using hbound
  obtain ⟨B, hB0, hBM⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, M t ≤ B :=
    ⟨∑ t, |M t|, Finset.sum_nonneg fun t _ => abs_nonneg _, fun t => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun t => |M t|) (fun t _ => abs_nonneg _) (Finset.mem_univ t))⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Fintype.card (Inter F) = N := ⟨_, rfl⟩
  have hden : (0 : ℝ) < (2 * B + 2) * (N + 1) := by positivity
  refine ⟨fun _ => (2 * B + 2) * (N + 1), fun _ => -(B + 1), fun _ => hden.ne',
    fun a _ hpos hsum => ?_⟩
  have haK : a ∈ Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := fun i _ =>
    ⟨(hpos i).le,
      (Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)).trans hsum.le⟩
  have hval : ∀ t : Inter F, |sysVal F a t.1| ≤ B := fun t => by
    have := hM t a haK
    rw [Real.norm_eq_abs] at this
    exact this.trans (hBM t)
  have hterm : ∀ t : Inter F, 0 < (sysVal F a t.1 - -(B + 1)) / ((2 * B + 2) * (N + 1)) ∧
      (sysVal F a t.1 - -(B + 1)) / ((2 * B + 2) * (N + 1)) ≤ 1 / ((N : ℝ) + 1) := by
    intro t
    obtain ⟨h1, h2⟩ := abs_le.1 (hval t)
    refine ⟨div_pos (by linarith) hden, ?_⟩
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith
  refine ⟨fun t => (hterm t).1, ?_⟩
  have hs : ∑ t : Inter F, (sysVal F a t.1 - -(B + 1)) / ((2 * B + 2) * (N + 1)) ≤
      ∑ _t : Inter F, 1 / ((N : ℝ) + 1) := Finset.sum_le_sum fun t _ => (hterm t).2
  rw [Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul] at hs
  have hlt : (N : ℝ) * (1 / ((N : ℝ) + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact hs.trans_lt hlt

-- When the common zeros lie in the open simplex, admissible constants exist for all of them.
theorem exists_admissible
    (hZ : ∀ a : Fin n → ℝ, (∀ j, eval a (F j) = 0) → (∀ i, 0 < a i) ∧ ∑ i, a i < 1) :
    ∃ sc δ : Inter F → ℝ, (∀ t, sc t ≠ 0) ∧ ∀ a : Fin n → ℝ, (∀ j, eval a (F j) = 0) →
      (∀ t, 0 < (sysVal F a t.1 - δ t) / sc t) ∧ ∑ t, (sysVal F a t.1 - δ t) / sc t < 1 := by
  obtain ⟨sc, δ, hsc, hadm⟩ := exists_admissible_simplex F
  exact ⟨sc, δ, hsc, fun a ha => hadm a ha (hZ a ha).1 (hZ a ha).2⟩

end Game

end MathlibExt.GameTheory.MixedNashExistence.HornerChain

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RandomReshuffling
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Cslib.Probability.PMF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Conditional law of the next reshuffling order

In a random reshuffling run, each epoch draws a fresh order of the labels, uniformly and
independently of the previous epochs. Hence the order of any epoch is uniform over the `n!`
permutations conditionally on every positive-probability history of the previous orders.

## Main results

* `RandomReshuffling.orderPrefix_lt`: an index below an epoch boundary is an epoch index.
* `RandomReshuffling.orderPrefix`: the orders of the epochs before a boundary.
* `RandomReshuffling.epoch_iteration`: the conditional law of the next order is `1 / n!`.

## References

* K. Mishchenko, A. Khaled and P. Richtárik,
  *Random Reshuffling: Simple Analysis with Vast Improvements*, Advances in Neural Information
  Processing Systems 33 (2020), equation (1) and §1.1, p. 2, Algorithm 1.
-/

@[expose] public section

namespace RandomReshuffling

open scoped ENNReal

open Cslib.MachineLearning (randomReshuffling randomReshuffling_law_apply)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

-- An index below an epoch boundary `t ≤ T` is an epoch index below `T`.
theorem orderPrefix_lt (T : ℕ) (t : Fin (T + 1)) (j : Fin t.val) : j.val < T :=
  Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp t.isLt)

/-- **Order prefix.** For an order history `ω` of `T` epochs and an epoch boundary `t ≤ T`, the
orders `ω 0, …, ω (t - 1)` of the epochs before `t`; for `t = 0` it is the empty history. -/
def orderPrefix (n T : ℕ) (ω : Fin T → Equiv.Perm (Fin n)) (t : Fin (T + 1)) :
    Fin t.val → Equiv.Perm (Fin n) :=
  fun j => ω ⟨j.val, orderPrefix_lt T t j⟩

/-- For a step function `E`, an initial point `x₀` and an order history `π`, there is exactly
one pair of epoch starts and prefix traces starting at `x₀` and following `E` along `π`. -/
private theorem exists_unique_consistent (n d T : ℕ)
    (E : (Fin d → ℝ) → Equiv.Perm (Fin n) → Fin (n + 1) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (π : Fin T → Equiv.Perm (Fin n)) :
    ∃! p : ((Fin (T + 1) → Fin d → ℝ) × (Fin T → Fin (n + 1) → Fin d → ℝ)),
      p.1 0 = x₀ ∧ ∀ t : Fin T,
        p.2 t = E (p.1 t.castSucc) (π t) ∧ p.1 t.succ = p.2 t (Fin.last n) := by
  let xs : Fin (T + 1) → Fin d → ℝ :=
    Fin.induction (motive := fun _ => Fin d → ℝ) x₀ (fun t ih => E ih (π t) (Fin.last n))
  let ys : Fin T → Fin (n + 1) → Fin d → ℝ := fun t => E (xs t.castSucc) (π t)
  have hxs0 : xs 0 = x₀ := by
    change Fin.induction (motive := fun _ => Fin d → ℝ) x₀
      (fun t ih => E ih (π t) (Fin.last n)) 0 = x₀
    exact Fin.induction_zero _ _
  have hstep : ∀ t : Fin T, xs t.succ = E (xs t.castSucc) (π t) (Fin.last n) := by
    intro t
    change Fin.induction (motive := fun _ => Fin d → ℝ) x₀
      (fun t ih => E ih (π t) (Fin.last n)) t.succ = E (xs t.castSucc) (π t) (Fin.last n)
    exact Fin.induction_succ _ _ t
  have hcons : ∀ t : Fin T, ys t = E (xs t.castSucc) (π t) ∧ xs t.succ = ys t (Fin.last n) :=
    fun t => ⟨rfl, hstep t⟩
  refine ⟨(xs, ys), ⟨hxs0, hcons⟩, ?_⟩
  rintro ⟨xs', ys'⟩ ⟨hxs0', hcons'⟩
  dsimp only at hxs0' hcons'
  have hxs : xs' = xs := by
    funext u
    induction u using Fin.induction with
    | zero => rw [hxs0', hxs0]
    | succ t ih =>
      rw [(hcons' t).2, (hcons' t).1, ih, ← (hcons t).1, ← (hcons t).2]
  subst hxs
  congr 1
  funext t
  rw [(hcons' t).1]

/-- If `U` gives every point mass `(C : ℝ≥0∞)⁻¹`, then `PMF.map g U b` is the size of the
`g`-fiber over `b` times `(C : ℝ≥0∞)⁻¹`. -/
private theorem map_uniform_apply {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (U : PMF α) (C : ℕ) (hU : ∀ a, U a = (C : ℝ≥0∞)⁻¹) (b : β) :
    PMF.map g U b = (Fintype.card {a // b = g a} : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply]
  simp only [hU]
  have hite : ∀ a : α, (if b = g a then (C : ℝ≥0∞)⁻¹ else 0)
      = (if b = g a then (1 : ℝ≥0∞) else 0) * (C : ℝ≥0∞)⁻¹ := by
    intro a
    by_cases h : b = g a <;> simp [h]
  simp_rw [hite, ENNReal.tsum_mul_right, tsum_fintype, Finset.sum_boole]
  congr 1
  rw [Fintype.card_subtype]

/-- The order histories whose past equals `history` are
`(Fintype.card (Equiv.Perm (Fin n))) ^ (T - t.val)` in number. -/
private theorem card_fiber_past (n T : ℕ) (t : Fin T)
    (history : Fin t.val → Equiv.Perm (Fin n)) :
    Fintype.card {ω : Fin T → Equiv.Perm (Fin n) // history = orderPrefix n T ω t.castSucc}
      = (Fintype.card (Equiv.Perm (Fin n))) ^ (T - t.val) := by
  let E : {ω : Fin T → Equiv.Perm (Fin n) // history = orderPrefix n T ω t.castSucc} ≃
      (Fin (T - t.val) → Equiv.Perm (Fin n)) :=
    { toFun := fun ω j => ω.1 ⟨t.val + j.val, by have ht := t.isLt; have hj := j.isLt; omega⟩,
      invFun := fun q =>
        ⟨fun i => if h : i.val < t.val then history ⟨i.val, h⟩
            else q ⟨i.val - t.val, by have hi := i.isLt; omega⟩,
          by
            funext j
            simp only [orderPrefix]
            have hj : j.val < t.val := j.isLt
            rw [dite_eq_left hj]⟩,
      left_inv := by
        rintro ⟨ω, hω⟩
        apply Subtype.ext
        funext i
        dsimp only
        by_cases hi : i.val < t.val
        · rw [dite_eq_left hi, hω]
          simp only [orderPrefix]
        · rw [dite_eq_right hi]
          congr 1
          refine Fin.ext ?_
          change t.val + (i.val - t.val) = i.val
          omega,
      right_inv := by
        intro q
        funext j
        dsimp only
        have hneg : ¬ t.val + j.val < t.val := by omega
        rw [dite_eq_right hneg]
        congr 1
        refine Fin.ext ?_
        change t.val + j.val - t.val = j.val
        omega }
  refine (Fintype.card_congr E).trans ?_
  rw [Fintype.card_pi_const]

/-- The order histories with past `history` and `t`-th order `σ` are
`(Fintype.card (Equiv.Perm (Fin n))) ^ (T - t.val - 1)` in number. -/
private theorem card_fiber_joint (n T : ℕ) (t : Fin T)
    (history : Fin t.val → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Fintype.card {ω : Fin T → Equiv.Perm (Fin n) //
        (history, σ) = (orderPrefix n T ω t.castSucc, ω t)}
      = (Fintype.card (Equiv.Perm (Fin n))) ^ (T - t.val - 1) := by
  let E : {ω : Fin T → Equiv.Perm (Fin n) //
        (history, σ) = (orderPrefix n T ω t.castSucc, ω t)} ≃
      (Fin (T - t.val - 1) → Equiv.Perm (Fin n)) :=
    { toFun := fun ω j => ω.1 ⟨t.val + 1 + j.val, by omega⟩,
      invFun := fun q =>
        ⟨fun i => if h₁ : i.val < t.val then history ⟨i.val, h₁⟩
            else if h₂ : i.val = t.val then σ
            else q ⟨i.val - (t.val + 1), by omega⟩,
          by
            rw [Prod.mk.injEq]
            constructor
            · funext j
              simp only [orderPrefix]
              have hj : j.val < t.val := j.isLt
              rw [dite_eq_left hj]
            · dsimp only
              rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]⟩,
      left_inv := by
        rintro ⟨ω, hω⟩
        have h12 : history = orderPrefix n T ω t.castSucc ∧ σ = ω t := by
          rw [← Prod.mk.injEq]
          exact hω
        have h1 : history = orderPrefix n T ω t.castSucc := h12.1
        have h2 : σ = ω t := h12.2
        apply Subtype.ext
        funext i
        dsimp only
        by_cases hi : i.val < t.val
        · rw [dite_eq_left hi, h1]
          simp only [orderPrefix]
        · rw [dite_eq_right hi]
          by_cases hi2 : i.val = t.val
          · rw [dite_eq_left hi2]
            have hit : i = t := Fin.ext hi2
            rw [hit, h2]
          · rw [dite_eq_right hi2]
            congr 1
            refine Fin.ext ?_
            change t.val + 1 + (i.val - (t.val + 1)) = i.val
            omega,
      right_inv := by
        intro q
        funext j
        dsimp only
        have hneg1 : ¬ t.val + 1 + j.val < t.val := by omega
        rw [dite_eq_right hneg1]
        have hneg2 : ¬ t.val + 1 + j.val = t.val := by omega
        rw [dite_eq_right hneg2]
        congr 1
        refine Fin.ext ?_
        change t.val + 1 + j.val - (t.val + 1) = j.val
        omega }
  refine (Fintype.card_congr E).trans ?_
  rw [Fintype.card_pi_const]

/-- The ratio of the joint mass to the past mass is `(p : ℝ≥0∞)⁻¹` when the fiber sizes are
successive powers of `p` and the past has positive mass. -/
private theorem ratio_eq (N₁ N₂ C p k : ℕ) (A B : ℝ≥0∞)
    (h1 : A = (N₁ : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹)
    (h2 : B = (N₂ : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹)
    (hpos : 0 < A)
    (hN1 : N₁ = p ^ k) (hN2 : N₂ = p ^ (k - 1))
    (hk : 1 ≤ k) (hp0 : p ≠ 0) (hC0 : C ≠ 0) :
    B / A = (p : ℝ≥0∞)⁻¹ := by
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have hCinv_top : (C : ℝ≥0∞)⁻¹ ≠ ∞ := by
    rw [ne_eq, ENNReal.inv_eq_top]
    exact Nat.cast_ne_zero.mpr hC0
  have hA0 : A ≠ 0 := ne_of_gt hpos
  have hAtop : A ≠ ∞ := by
    rw [h1]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top N₁) hCinv_top
  have h1p : (1 : ℝ≥0∞) / (p : ℝ≥0∞) = (p : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv, one_mul]
  have hN1N2 : N₁ = p * N₂ := by
    rw [hN1, hN2]
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hN1eq : (N₁ : ℝ≥0∞) = (p : ℝ≥0∞) * (N₂ : ℝ≥0∞) := by exact_mod_cast hN1N2
  rw [← h1p, ENNReal.div_eq_div_iff hp_ne hp_top hA0 hAtop, h1, h2, mul_one, hN1eq]
  ring

/-- The order history law of a random reshuffling run is the uniform distribution: every
history carries the mass of its unique consistent completion. -/
private theorem orders_eq_uniform (n d T : ℕ) [NeZero n] (f : Fin n → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k)) (γ : ℝ) (hγ : 0 < γ) (x₀ : Fin d → ℝ) :
    PMF.map Prod.fst (randomReshuffling f hf γ hγ x₀ T).val.law
      = uniformOfFintype (Fin T → Equiv.Perm (Fin n)) := by
  ext ω
  obtain ⟨⟨xs, ys⟩, hcons, huniq'⟩ :=
    exists_unique_consistent n d T (randomReshuffling f hf γ hγ x₀ T).val.epoch x₀ ω
  dsimp only at hcons huniq'
  rw [PMF.map_apply, tsum_eq_single (ω, xs, ys)]
  · have hfst0 : ω = Prod.fst (ω, xs, ys) := rfl
    rw [ite_eq_left hfst0, randomReshuffling_law_apply, ite_eq_left hcons,
      uniformOfFintype_apply]
    congr 1
    congr 1
    rw [Fintype.card_pi_const, Fintype.card_perm, Fintype.card_fin]
  · intro b hb
    obtain ⟨π', xs', ys'⟩ := b
    dsimp only at hb ⊢
    by_cases hfst : ω = π'
    · rw [ite_eq_left hfst]
      subst hfst
      rw [randomReshuffling_law_apply, ite_eq_right]
      intro hcon
      apply hb
      rw [huniq' (xs', ys') hcon]
    · rw [ite_eq_right hfst]

/-- Unfolded form of `RandomReshuffling.epoch_iteration`, with the order law and the past
function written out. -/
private theorem epoch_iteration_aux (n d T : ℕ) [NeZero n] (f : Fin n → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k)) (γ : ℝ) (hγ : 0 < γ) (x₀ : Fin d → ℝ) (t : Fin T)
    (history : Fin t.val → Equiv.Perm (Fin n))
    (hpos : 0 < PMF.map (fun ω : Fin T → Equiv.Perm (Fin n) => orderPrefix n T ω t.castSucc)
      (PMF.map Prod.fst (randomReshuffling f hf γ hγ x₀ T).val.law) history)
    (σ : Equiv.Perm (Fin n)) :
    PMF.map (fun ω : Fin T → Equiv.Perm (Fin n) => (orderPrefix n T ω t.castSucc, ω t))
        (PMF.map Prod.fst (randomReshuffling f hf γ hγ x₀ T).val.law) (history, σ) /
      PMF.map (fun ω : Fin T → Equiv.Perm (Fin n) => orderPrefix n T ω t.castSucc)
        (PMF.map Prod.fst (randomReshuffling f hf γ hγ x₀ T).val.law) history
      = (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  have hOrders : PMF.map Prod.fst (randomReshuffling f hf γ hγ x₀ T).val.law
      = uniformOfFintype (Fin T → Equiv.Perm (Fin n)) :=
    orders_eq_uniform n d T f hf γ hγ x₀
  rw [hOrders] at hpos ⊢
  have hU : ∀ a : Fin T → Equiv.Perm (Fin n),
      uniformOfFintype (Fin T → Equiv.Perm (Fin n)) a
        = ((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℕ) : ℝ≥0∞)⁻¹ :=
    fun a => uniformOfFintype_apply a
  have hmap1 := map_uniform_apply
    (fun ω : Fin T → Equiv.Perm (Fin n) => orderPrefix n T ω t.castSucc)
    (uniformOfFintype (Fin T → Equiv.Perm (Fin n)))
    (Fintype.card (Fin T → Equiv.Perm (Fin n))) hU history
  have hmap2 := map_uniform_apply
    (fun ω : Fin T → Equiv.Perm (Fin n) => (orderPrefix n T ω t.castSucc, ω t))
    (uniformOfFintype (Fin T → Equiv.Perm (Fin n)))
    (Fintype.card (Fin T → Equiv.Perm (Fin n))) hU (history, σ)
  have hN1 := card_fiber_past n T t history
  have hN2 := card_fiber_joint n T t history σ
  have hp_eq : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hp0 : Fintype.card (Equiv.Perm (Fin n)) ≠ 0 := by
    rw [hp_eq]
    exact Nat.factorial_ne_zero n
  have hCT : Fintype.card (Fin T → Equiv.Perm (Fin n))
      = Fintype.card (Equiv.Perm (Fin n)) ^ T := Fintype.card_pi_const _ _
  have hC0 : Fintype.card (Fin T → Equiv.Perm (Fin n)) ≠ 0 := by
    rw [hCT]
    exact pow_ne_zero _ hp0
  have hk : 1 ≤ T - t.val := by
    have ht := t.isLt
    omega
  rw [← hp_eq]
  exact ratio_eq _ _ _ _ _ _ _ hmap1 hmap2 hpos hN1 hN2 hk hp0 hC0

/-- **Conditional law of the next reshuffling order.** Let `n ≥ 1`, let `f k : ℝ^d → ℝ` be
differentiable for each label `k : Fin n` (label `k + 1` in one-based notation), and fix a step
size `γ > 0`, an initial point `x₀` and a number `T` of epochs. In the random reshuffling run
`Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T`, take the law of its order history
(the first component of its joint law). For every epoch `t < T` and every history of the
orders before `t` with positive probability, each order `σ` of the `n` labels is the order of
epoch `t` with conditional probability `1 / n!`, the joint mass of the history and `σ` divided
by the mass of the history.

Source: K. Mishchenko, A. Khaled and P. Richtárik, *Random Reshuffling: Simple Analysis with
Vast Improvements*, Advances in Neural Information Processing Systems 33 (2020), equation (1)
and §1.1, p. 2, Algorithm 1. Mishchenko, Khaled and Richtárik assume after (1) that each
component is "differentiable and smooth"; the fresh draw of each epoch's order in §1.1,
Algorithm 1, does not use smoothness. -/
public theorem epoch_iteration (n d T : ℕ) [NeZero n] (f : Fin n → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k)) (γ : ℝ) (hγ : 0 < γ) (x₀ : Fin d → ℝ) :
    let orders : PMF (Fin T → Equiv.Perm (Fin n)) :=
      PMF.map Prod.fst (Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T).val.law
    ∀ t : Fin T,
      let past := fun ω : Fin T → Equiv.Perm (Fin n) => orderPrefix n T ω t.castSucc
      ∀ history : Fin t.val → Equiv.Perm (Fin n), 0 < PMF.map past orders history →
        ∀ σ : Equiv.Perm (Fin n),
          PMF.map (fun ω => (past ω, ω t)) orders (history, σ) / PMF.map past orders history =
            (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  intro orders t past history hpos σ
  exact epoch_iteration_aux n d T f hf γ hγ x₀ t history hpos σ

end RandomReshuffling

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.ParallelRepetition.Rounding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# Products of projection games

The collision value of a product game factors through the operator of one factor; combined with
the rounding theorem this gives the multiplicative step of parallel repetition: the collision
value of `G × H` is at most `(1 - (1 - v)² / 16)` times that of `H` when `G` has value at most
`v`.

Source: I. Dinur and D. Steurer, "Analytical approach to parallel repetition", arXiv:1305.1979v3
(2014; STOC 2014), Theorem 3.3 combined with Theorem 1.10, as in the proof of Theorem 1.8 (§4.3).
-/

@[expose] public section

open Finset

namespace Cslib.Complexity.Hastad.ParallelRepetition

namespace ProjGame

variable {U V A B E U' V' A' B' E' : Type*}

/-- **Product of projection games.** Edges, endpoints and labels are pairs, and the projection
of `(e, e')` is `(a, a') ↦ (proj e a, proj e' a')`. -/
def prod (G : ProjGame U V A B E) (H : ProjGame U' V' A' B' E') :
    ProjGame (U × U') (V × V') (A × A') (B × B') (E × E') where
  eu p := (G.eu p.1, H.eu p.2)
  ev p := (G.ev p.1, H.ev p.2)
  proj p a := (G.proj p.1 a.1, H.proj p.2 a.2)

variable [Fintype E] [DecidableEq V] [Fintype A] [DecidableEq B]
  [Fintype E'] [DecidableEq V'] [Fintype A'] [DecidableEq B']
  (G : ProjGame U V A B E) (H : ProjGame U' V' A' B' E')

private lemma ite_sum_eq {ι : Type*} (s : Finset ι) (p : Prop) [Decidable p] (X : ι → ℝ) :
    (if p then ∑ i ∈ s, X i else 0) = ∑ i ∈ s, if p then X i else 0 := by
  split_ifs <;> simp

/-- Kernel form of the operator:
`op f v b = ∑ e, ∑ a, [ev e = v ∧ proj e a = b] · (deg v)⁻¹ · f (eu e) a`. -/
lemma op_eq {U V A B E : Type*} [Fintype E] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : ProjGame U V A B E) (f : U → A → ℝ) (v : V) (b : B) :
    G.op f v b = ∑ e, ∑ a,
      if G.ev e = v ∧ G.proj e a = b then (G.deg v)⁻¹ * f (G.eu e) a else 0 := by
  unfold op push
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : G.ev e = v
  · rw [ite_eq_left h, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h' : G.proj e a = b <;> simp [h, h']
  · simp [h]

/-- The operator commutes with finite sums of functions. -/
lemma op_sum {ι : Type*} [Fintype ι] (F : ι → U' → A' → ℝ) (v' : V') (b' : B') :
    H.op (fun u' a' => ∑ i, F i u' a') v' b' = ∑ i, H.op (F i) v' b' := by
  simp only [op_eq, mul_sum, ite_sum_eq univ]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  conv_rhs => rw [sum_comm]

omit [Fintype A] [DecidableEq B] [Fintype A'] [DecidableEq B'] in
/-- Degrees multiply in products: `deg_{G×H} (v, v') = deg_G v · deg_H v'`. -/
lemma deg_prod (v : V) (v' : V') : (G.prod H).deg (v, v') = G.deg v * H.deg v' := by
  unfold deg
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
  simp only [prod, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **Tensor factorization of the operator.** `op_{G×H} f (v, v') (b, b')` equals
`op_G (fun u a => op_H (fun u' a' => f (u, u') (a, a')) v' b') v b`. -/
lemma op_prod (f : U × U' → A × A' → ℝ) (v : V) (v' : V') (b : B) (b' : B') :
    (G.prod H).op f (v, v') (b, b') =
      G.op (fun u a => H.op (fun u' a' => f (u, u') (a, a')) v' b') v b := by
  simp only [op_eq, deg_prod, Fintype.sum_prod_type, mul_sum, ite_sum_eq univ]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun e' _ => sum_congr rfl fun a' _ => ?_
  simp only [prod, Prod.mk.injEq]
  by_cases h1 : G.ev e = v <;> by_cases h2 : G.proj e a = b <;>
    by_cases h3 : H.ev e' = v' <;> by_cases h4 : H.proj e' a' = b' <;>
    simp [h1, h2, h3, h4]; ring

variable [Fintype B] [Fintype B']

/-- **Collision value of a product.**
`coll_{G×H} f = ∑ e', ∑ b', |E'|⁻¹ · coll_G (fun u a => op_H (f (u, ·) (a, ·)) (ev' e') b')`. -/
lemma coll_prod (f : U × U' → A × A' → ℝ) :
    (G.prod H).coll f = ∑ e', ∑ b', (Fintype.card E' : ℝ)⁻¹ *
      G.coll (fun u a => H.op (fun u' a' => f (u, u') (a, a')) (H.ev e') b') := by
  set X : E → E' → B → B' → ℝ := fun e e' b b' =>
    G.op (fun u a => H.op (fun u' a' => f (u, u') (a, a')) (H.ev e') b') (G.ev e) b ^ 2
  have hL : (G.prod H).coll f = ∑ e, ∑ e', ∑ b, ∑ b',
      ((Fintype.card E : ℝ)⁻¹ * (Fintype.card E' : ℝ)⁻¹) * X e e' b b' := by
    unfold coll
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e' _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    simp only [X]
    rw [show (G.prod H).ev (e, e') = (G.ev e, H.ev e') from rfl, op_prod]
  have hR : ∑ e', ∑ b', (Fintype.card E' : ℝ)⁻¹ *
      G.coll (fun u a => H.op (fun u' a' => f (u, u') (a, a')) (H.ev e') b') =
      ∑ e', ∑ b', ∑ e, ∑ b, ((Fintype.card E : ℝ)⁻¹ * (Fintype.card E' : ℝ)⁻¹) * X e e' b b' := by
    refine sum_congr rfl fun e' _ => sum_congr rfl fun b' _ => ?_
    unfold coll
    rw [← mul_assoc, mul_comm (Fintype.card E' : ℝ)⁻¹, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
  rw [hL, hR, sum_comm]
  refine sum_congr rfl fun e' _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  conv_rhs => rw [sum_comm]

/-- **Multiplicative step.** If `G` has value at most `v ∈ [0, 1]` and every fractional
assignment of `H` has collision value at most `c > 0`, then every fractional assignment of
`G × H` has collision value at most `(1 - (1 - v) ^ 2 / 16) * c`. -/
theorem coll_prod_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hval : G.ValLe v) {c : ℝ} (hc : 0 < c)
    (hH : ∀ g : U' → A' → ℝ, (∀ u a, 0 ≤ g u a) → (∀ u, ∑ a, g u a ≤ 1) → H.coll g ≤ c)
    (f : U × U' → A × A' → ℝ) (hf0 : ∀ u a, 0 ≤ f u a) (hf1 : ∀ u, ∑ a, f u a ≤ 1) :
    (G.prod H).coll f ≤ (1 - (1 - v) ^ 2 / 16) * c := by
  set w : E' × B' → ℝ := fun _ => (Fintype.card E' : ℝ)⁻¹ / c
  set h : E' × B' → U → A → ℝ := fun ω u a =>
    H.op (fun u' a' => f (u, u') (a, a')) (H.ev ω.1) ω.2
  have hw : ∀ ω, 0 ≤ w ω := fun ω => by positivity
  have hh : ∀ ω u a, 0 ≤ h ω u a := fun ω u a =>
    H.op_nonneg (fun u' a' => hf0 _ _) _ _
  have hN : ∀ u, ∑ ω, w ω * (∑ a, h ω u a) ^ 2 ≤ 1 := by
    intro u
    set g : U' → A' → ℝ := fun u' a' => ∑ a, f (u, u') (a, a')
    have hg0 : ∀ u' a', 0 ≤ g u' a' := fun u' a' => sum_nonneg fun a _ => hf0 _ _
    have hg1 : ∀ u', ∑ a', g u' a' ≤ 1 := by
      intro u'
      have := hf1 (u, u')
      rw [Fintype.sum_prod_type] at this
      simp only [g]
      rw [sum_comm]
      exact this
    have hsum : ∀ ω : E' × B', ∑ a, h ω u a = H.op g (H.ev ω.1) ω.2 := by
      intro ω
      simp only [h, g]
      rw [op_sum]
    simp_rw [hsum]
    have := hH g hg0 hg1
    unfold coll at this
    rw [Fintype.sum_prod_type]
    simp only [w, ← mul_sum]
    rw [div_eq_mul_inv, mul_comm _ c⁻¹, mul_assoc]
    calc c⁻¹ * ((Fintype.card E' : ℝ)⁻¹ * ∑ e', ∑ b', H.op g (H.ev e') b' ^ 2)
        ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ hc.ne'
  have hA := G.sum_coll_le hv0 hv1 hval w hw h hh hN
  rw [coll_prod]
  have : ∑ e', ∑ b', (Fintype.card E' : ℝ)⁻¹ *
      G.coll (fun u a => H.op (fun u' a' => f (u, u') (a, a')) (H.ev e') b') =
      c * ∑ ω, w ω * G.coll (h ω) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun e' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    simp only [w, h]
    field_simp
  rw [this, mul_comm]
  exact mul_le_mul_of_nonneg_right hA hc.le

end ProjGame

end Cslib.Complexity.Hastad.ParallelRepetition

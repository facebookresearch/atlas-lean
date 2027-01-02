/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.HomDensity

/-!
# Controlling functions with few graph differences

Bounded sets of points sampled greedily, and the control of a family of partial functions between
finite abelian groups whose graphs have small difference sets. These are auxiliary results for
`MathlibExt.Combinatorics.Additive.SzemerediGowersBound`.

* `expect_expect_update`: replacing the `i`-th coordinate of a uniformly distributed point of `X^d`
  by an independent uniform value does not change the average of a real function, for every finite
  nonempty type `X`.
* `NearlyLinearOn D r ρ e`, for `r : G → H` and a seminorm `ρ` on `H`: there is `L : G → H` with
  `L 0 = 0`, with `ρ (L (x + y) - (L x + L y)) ≤ e` for all `x` and `y`, and with
  `ρ (r x - r y - L (x - y)) ≤ e` for all `x` and `y` in `D`.
* `exists_controlling_set`: let `B ≥ 4`, let `G` and `H` be finite abelian groups and, for `y` in a
  finite nonempty type, let `S y ⊆ G` and `r y : G → H` be such that the graph of `r y` over `S y`
  has at most `B |G|` differences. Then there are a set `A ⊆ G` of at most `B ^ 874` elements and
  sets `D y ⊆ S y` such that the density of `S y \ D y` is at most `3 / B` on average over `y`, and
  such that `NearlyLinearOn (D y) (r y) ρ (24 * ε)` holds for every `y`, every seminorm `ρ` on `H`
  and every `ε ≥ 0` with `ρ (r y a) ≤ ε` for all `a ∈ A ∩ S y`. Within this family, equal pairs
  `(S y, r y)` receive equal subsets `D y`.
* `pair_samples`: let `16 ≤ B` and `B ^ 5 ≤ M` and, for `y` in a finite nonempty type, let `S y` be
  a subset of `{0, …, M - 1}`. Then there is a set `A` of at most `B ^ 13` points such that those
  `y` for which `A` does not contain two distinct points of `S y` at distance at most `B ^ 5`
  contribute at most `3 / B ^ 4` to the average density of the `S y`.
-/

open scoped BigOperators Pointwise
open Finset MathlibExt.Combinatorics.SimpleGraph.GraphLimits

namespace MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal

section

variable {G H T U : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype T] [Fintype U]

open Classical in
-- The real number `1` if `P` holds and `0` otherwise.
private noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

@[simp] private lemma ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
@[simp] private lemma ind_of_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
private lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
private lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num
private lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · rw [ind_of_true hp, ind_of_true (h hp)]
  · rw [ind_of_false hp]; exact ind_nonneg _
private lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hp : P
  · rw [ind_of_true hp, one_mul, propext (and_iff_right hp)]
  · rw [ind_of_false hp, zero_mul, ind_of_false (fun h => hp h.1)]

private lemma dens_eq_expect {A : Type*} [Fintype A] (S : Finset A) :
    (S.dens : ℝ) = 𝔼 x, ind (x ∈ S) := by
  rw [← expect_indicator_one]
  exact expect_congr rfl fun x _ => by by_cases h : x ∈ S <;> simp [h]

private lemma cast_dens_le_one {A : Type*} [Fintype A] (S : Finset A) : (S.dens : ℝ) ≤ 1 := by
  exact_mod_cast dens_le_one

-- Uniformly resampling coordinate `i` preserves the average.
public lemma expect_expect_update {d : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (f : (Fin d → X) → ℝ) (i : Fin d) :
    (𝔼 x, 𝔼 y, f (Function.update x i y)) = 𝔼 x, f x := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [sum_sum_update, mul_div_cancel_left₀ _ hX]

private def IsEquidistributed (a : T → G) := ∀ f : G → ℝ, (𝔼 t, f (a t)) = 𝔼 x, f x

private lemma flat_translate {a : T → G} (ha : IsEquidistributed a) (x : G) :
    IsEquidistributed (fun t => x + a t) := by
  intro f
  rw [ha (fun y => f (x + y))]
  exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl

private noncomputable def link (r : G → H) (x y : G) := (x - y, r x - r y)
private noncomputable def rate (S : Finset G) (r : G → H) (z : G × H) :=
  𝔼 v, ind (v ∈ S ∧ z.1 + v ∈ S ∧ r (z.1 + v) - r v = z.2)

open Classical in
/-- The set of differences of points of the graph of `r` over `S`. -/
@[expose] public noncomputable def graphDifferences (S : Finset G) (r : G → H) :=
  (S.image fun x => (x, r x)) - (S.image fun x => (x, r x))

private lemma rate_id (S : Finset G) (r : G → H) (z : G × H) :
    (𝔼 x, 𝔼 y, ind (x ∈ S ∧ y ∈ S ∧ link r x y = z)) * Fintype.card G = rate S r z := by
  classical
  rw [expect_comm, expect_mul]
  refine expect_congr rfl fun y _ => ?_
  rw [Fintype.expect_eq_sum_div_card, div_mul_cancel₀ _ (by positivity)]
  rw [sum_eq_single (z.1 + y)]
  · simp [link, Prod.ext_iff, and_comm, and_left_comm, and_assoc]
  · intro x _ hn
    apply ind_of_false
    rintro ⟨_, _, h⟩
    exact hn (sub_eq_iff_eq_add.mp (congrArg Prod.fst h))
  · simp

private lemma collision {S : Finset G} {r : G → H} {K : ℝ} (hK : 0 < K)
    (hd : ((graphDifferences S r).card : ℝ) ≤ K * Fintype.card G) (a : T → G) (b : U → G)
    (ha : IsEquidistributed a) (hb : IsEquidistributed b) (P : T → Prop) (Q : U → Prop)
    (hp : ∀ t, P t → a t ∈ S) (hq : ∀ u, Q u → b u ∈ S) :
    ((𝔼 t, ind (P t)) * (𝔼 u, ind (Q u))) ^ 2 / K ≤
    𝔼 t, 𝔼 u, ind (P t ∧ Q u) * rate S r (link r (a t) (b u)) := by
  classical
  let D := graphDifferences S r
  let W (z : G × H) := 𝔼 t, 𝔼 u, ind (P t ∧ Q u ∧ link r (a t) (b u) = z)
  have hw (z) : 0 ≤ W z := expect_nonneg fun t _ => expect_nonneg fun u _ => ind_nonneg _
  have hf (f : G × H → ℝ) : (∑ z ∈ D, W z * f z) =
      𝔼 t, 𝔼 u, ind (P t ∧ Q u) * f (link r (a t) (b u)) := by
    unfold W
    simp only [expect_mul, ← expect_sum_comm]
    refine expect_congr rfl fun t _ => expect_congr rfl fun u _ => ?_
    by_cases h : P t ∧ Q u
    · have he : link r (a t) (b u) ∈ D :=
        sub_mem_sub (mem_image_of_mem _ (hp _ h.1)) (mem_image_of_mem _ (hq _ h.2))
      simp [ind, h.1, h.2, he]
    · simp only [← and_assoc, h, ind, zero_mul, false_and, sum_const_zero, ite_false]
  have hh (z) : W z * Fintype.card G ≤ rate S r z := by
    rw [← rate_id]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    let L (x y : G) := ind (x ∈ S ∧ y ∈ S ∧ link r x y = z)
    calc
      _ ≤ 𝔼 t, 𝔼 u, L (a t) (b u) := expect_le_expect fun t _ => expect_le_expect fun u _ =>
        ind_mono fun h => ⟨hp t h.1, hq u h.2.1, h.2.2⟩
      _ = _ := by simp_rw [hb (L _)]; exact ha (fun x => 𝔼 y, L x y)
  have he : (∑ z ∈ D, W z) = (𝔼 t, ind (P t)) * (𝔼 u, ind (Q u)) := by
    simpa only [mul_one, ind_and, ← mul_expect, ← expect_mul] using hf (fun _ => 1)
  rw [← he, ← hf, div_le_iff₀ hK]
  have hcs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) W
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  apply hcs.trans
  calc
    _ ≤ (K * Fintype.card G) * ∑ z ∈ D, W z ^ 2 := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (∑ z ∈ D, W z * (W z * Fintype.card G)) * K := by simp_rw [← mul_assoc, sq, ← sum_mul]; ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hh z) (hw z))
        hK.le

-- The additive tests constructed below read a labelling of `G` at one uniformly distributed point
-- and at a bounded number of other points, all chosen independently of the labelling.
private structure Probe (G H T : Type*) [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype T] where
  shift : T → G
  flat : IsEquidistributed shift
  sites : T → Finset G
  value : (G → H) → T → H
  width : ℕ
  size : ∀ t, (sites t).card ≤ width
  bound : ∀ (r : G → H) (t : T) (ρ : H → ℝ) (ε : ℝ),
    (∀ u v, ρ (u - v) ≤ ρ u + ρ v) → (∀ x ∈ sites t, ρ (r x) ≤ ε) → ρ (value r t) ≤ width * ε

namespace Probe

variable (P : Probe G H T) (Q : Probe G H U)

private def success (S : Finset G) (r : G → H) (x : G) (y : H) (t : T) :=
  x + P.shift t ∈ S ∧ P.sites t ⊆ S ∧ r (x + P.shift t) + P.value r t = y

private noncomputable def prob (S : Finset G) (r : G → H) (x : G) (y : H) :=
  𝔼 t, ind (P.success S r x y t)

private lemma prob_nn (S : Finset G) (r : G → H) (x : G) (b : H) : 0 ≤ P.prob S r x b :=
  expect_nonneg fun _ _ => ind_nonneg _

variable [Nonempty T] [Nonempty U]

open Classical in
private noncomputable def sub : Probe G H (T × U × G) where
  shift := fun z => P.shift z.1 - Q.shift z.2.1 + z.2.2
  flat := by
    intro f
    rw [← univ_product_univ, expect_product]
    have he (t : T) (u : U) : (𝔼 v, f (P.shift t - Q.shift u + v)) = 𝔼 v, f v :=
      Fintype.expect_equiv (Equiv.addLeft _) _ _ fun _ => rfl
    simp only [← univ_product_univ, expect_product, he, Fintype.expect_const]
  sites := fun z => insert z.2.2 (P.sites z.1 ∪ Q.sites z.2.1)
  value := fun r z => P.value r z.1 - Q.value r z.2.1 - r z.2.2
  width := P.width + Q.width + 1
  size := by
    rintro ⟨t, u, v⟩
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (P.size t) (Q.size u))) 1)
  bound := by
    rintro r ⟨t, u, v⟩ ρ ε hρ hs
    have h1 := P.bound r t ρ ε hρ (fun x hx => hs x (mem_insert_of_mem (mem_union_left _ hx)))
    have h2 := Q.bound r u ρ ε hρ (fun x hx => hs x (mem_insert_of_mem (mem_union_right _ hx)))
    have h3 := hs v (mem_insert_self _ _)
    refine (hρ _ _).trans (le_trans (add_le_add (hρ _ _) h3) ?_)
    push_cast; linarith

private lemma prob_sub {S : Finset G} {r : G → H} {K : ℝ} (hK : 0 < K)
    (hd : ((graphDifferences S r).card : ℝ) ≤ K * Fintype.card G) (x y : G) (b c : H) :
    (P.prob S r x b * Q.prob S r y c) ^ 2 / K ≤ (P.sub Q).prob S r (x - y) (b - c) := by
  classical
  have h := collision hK hd _ _ (flat_translate P.flat x) (flat_translate Q.flat y)
    (P.success S r x b) (Q.success S r y c) (fun t ht => ht.1) (fun u hu => hu.1)
  apply h.trans
  unfold prob
  rw [← univ_product_univ, expect_product]
  refine expect_le_expect fun t _ => ?_
  rw [← univ_product_univ, expect_product]
  refine expect_le_expect fun u _ => ?_
  rw [rate, mul_expect]
  refine expect_le_expect fun v _ => ?_
  rw [← ind_and]
  apply ind_mono
  rintro ⟨⟨⟨hx, hs, he⟩, ⟨hy, ht, hf⟩⟩, hv, ha, hb⟩
  simp only [success, sub, link] at ha hb ⊢
  rw [show x - y + (P.shift t - Q.shift u + v) = x + P.shift t - (y + Q.shift u) + v by abel]
  refine ⟨ha, insert_subset hv (union_subset hs ht), ?_⟩
  rw [← he, ← hf, show r (x + P.shift t - (y + Q.shift u) + v) = _ from sub_eq_iff_eq_add.mp hb]
  abel

open Classical in
private noncomputable def base : Probe G H (G × G) where
  shift := fun z => -z.1 + z.2
  flat := by
    intro f
    rw [← univ_product_univ, expect_product]
    have he (u : G) : (𝔼 v, f (-u + v)) = 𝔼 v, f v :=
      Fintype.expect_equiv (Equiv.addLeft _) _ _ fun _ => rfl
    simp only [he, Fintype.expect_const]
  sites := fun z => {z.1, z.2}
  value := fun r z => r z.1 - r z.2
  width := 2
  size := fun _ => card_le_two
  bound := by
    rintro r ⟨x, y⟩ ρ ε hρ hs
    refine (hρ _ _).trans ?_
    push_cast
    rw [two_mul]
    exact add_le_add (hs x (by simp)) (hs y (by simp))

private lemma base_prob (S : Finset G) (r : G → H) (x : G) :
    Probe.base.prob S r x (r x) = 𝔼 y, ind (y ∈ S) * rate S r (link r x y) := by
  classical
  rw [prob, ← univ_product_univ, expect_product]
  refine expect_congr rfl fun y _ => ?_
  rw [rate, mul_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [← ind_and]
  apply congrArg ind
  simp only [success, base, link, insert_subset_iff, singleton_subset_iff, ← add_assoc,
    ← sub_eq_add_neg]
  have he : r (x - y + v) + (r y - r v) = r x ↔ r (x - y + v) - r v = r x - r y := by
    rw [eq_sub_iff_add_eq, show r (x - y + v) - r v + r y = r (x - y + v) + (r y - r v) by abel]
  rw [he]
  apply propext
  tauto

private lemma prob_sum [Fintype H] (S : Finset G) (r : G → H) (x : G) :
    ∑ y, P.prob S r x y ≤ 1 := by
  classical
  unfold prob
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun t _ => ?_
  calc
    _ ≤ ∑ y, ind (r (x + P.shift t) + P.value r t = y) :=
      sum_le_sum fun y _ => ind_mono fun h => h.2.2
    _ = 1 := by simp [ind]

end Probe

open Classical in
private noncomputable def popular (S : Finset G) (r : G → H) (σ : ℝ) :=
  S.filter (fun x => σ ≤ Probe.base.prob S r x (r x))

open Classical in
private lemma few_unpopular {S : Finset G} {r : G → H} {K δ σ : ℝ} (hK : 0 < K)
    (hd : ((graphDifferences S r).card : ℝ) ≤ K * Fintype.card G) (hδ : 0 < δ)
    (hs : δ ≤ S.dens) (hσ : 0 ≤ σ) : (S \ popular S r σ).dens * δ ^ 2 ≤ K * σ := by
  let D := S \ popular S r σ
  have hc := collision hK hd (id : G → G) id (fun _ => rfl) (fun _ => rfl)
    (fun x => x ∈ D) (fun y => y ∈ S) (fun _ h => (mem_sdiff.mp h).1) (fun _ h => h)
  have hu : ((D.dens : ℝ) * S.dens) ^ 2 / K ≤ D.dens * σ := by
    simp only [dens_eq_expect]
    apply hc.trans
    conv_rhs => rw [expect_mul]
    refine expect_le_expect fun x _ => ?_
    simp only [id_eq, ind_and, mul_assoc, ← mul_expect, ← Probe.base_prob]
    by_cases h : x ∈ D
    · have h1 : Probe.base.prob S r x (r x) < σ :=
        lt_of_not_ge fun hh => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, hh⟩)
      exact mul_le_mul_of_nonneg_left h1.le (ind_nonneg _)
    · rw [ind_of_false h, zero_mul, zero_mul]
  by_cases hD : 0 < (D.dens : ℝ)
  · rw [div_le_iff₀ hK, mul_pow] at hu
    apply le_of_mul_le_mul_left _ hD
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hs 2) (sq_nonneg (D.dens : ℝ))
    change (D.dens : ℝ) * (D.dens * δ ^ 2) ≤ _
    linarith
  · have he := le_antisymm (not_lt.mp hD) (NNRat.cast_nonneg D.dens)
    change (D.dens : ℝ) * _ ≤ _
    rw [he, zero_mul]
    positivity

end

section

variable {G H T Y Z : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype T]
    [Nonempty T] [Fintype Y]

-- If every `y` of nonzero weight passes a random test with probability at least `η`, then some set
-- of at most `n` tests is failed entirely by at most the proportion `1 / (1 + n η)` of the weight.
private lemma exists_sample (R : Y → T → Prop) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (η : ℝ) (hη : 0 < η)
    (hr : ∀ y, w y ≠ 0 → η ≤ 𝔼 t, ind (R y t)) (n : ℕ) :
    ∃ S : Finset T, S.card ≤ n ∧
      (1 + (n : ℝ) * η) * (𝔼 y, w y * ind (∀ t ∈ S, ¬ R y t)) ≤ 𝔼 y, w y := by
  classical
  let V (S : Finset T) (y : Y) := w y * ind (∀ t ∈ S, ¬ R y t)
  have step (S : Finset T) : ∃ t : T, (𝔼 y, V (insert t S) y) + η * (𝔼 y, V S y) ≤ 𝔼 y, V S y := by
    have he (y : Y) : η * V S y ≤ 𝔼 t, (V S y - V (insert t S) y) := by
      by_cases hy : w y = 0
      · simp [V, hy]
      by_cases hh : ∀ t ∈ S, ¬ R y t
      · have hs (t : T) : V S y - V (insert t S) y = ind (R y t) * w y := by
          unfold V
          have hx : (∀ u ∈ insert t S, ¬ R y u) ↔ ¬ R y t := by
            rw [forall_mem_insert, and_iff_left hh]
          rw [ind_of_true hh, propext hx]
          by_cases ht : R y t <;> simp [ht, ind]
        simp_rw [hs]
        unfold V
        rw [← expect_mul, ind_of_true hh, mul_one]
        exact mul_le_mul_of_nonneg_right (hr y hy) (hw _)
      · have hz (t : T) : ¬ ∀ u ∈ insert t S, ¬ R y u :=
          fun h => hh fun u hu => h _ (mem_insert_of_mem hu)
        simp only [V, ind_of_false hh, ind_of_false (hz _), mul_zero, sub_zero,
          Fintype.expect_const, le_refl]
    have h1 := expect_le_expect (s := univ) fun y _ => he y
    rw [← mul_expect, expect_comm] at h1
    obtain ⟨t, _, ht⟩ := exists_le_of_le_expect univ_nonempty h1
    rw [expect_sub_distrib] at ht
    exact ⟨t, by linarith⟩
  induction n with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    simp [ind]
  | succ n ih =>
    obtain ⟨S, hS, hbound⟩ := ih
    obtain ⟨t, ht⟩ := step S
    refine ⟨insert t S, (card_insert_le _ _).trans (by omega), ?_⟩
    have hm : (𝔼 y, V (insert t S) y) ≤ 𝔼 y, V S y := by
      refine expect_le_expect fun y _ => mul_le_mul_of_nonneg_left (ind_mono ?_) (hw y)
      exact fun h u hu => h _ (mem_insert_of_mem hu)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg hn hη.le)
    have he := mul_le_mul_of_nonneg_left hm hη.le
    change (1 + (n : ℝ) * η) * (𝔼 y, V S y) ≤ _ at hbound
    change (1 + ((n + 1 : ℕ) : ℝ) * η) * (𝔼 y, V (insert t S) y) ≤ _
    rw [Nat.cast_succ]
    linarith only [hh, he, ht, hbound]

private lemma avg_prod [Fintype Z] (f : Y × Z → ℝ) : (𝔼 x, f x) = 𝔼 y, 𝔼 z, f (y, z) := by
  rw [← univ_product_univ, expect_product]

variable [Nonempty Y]

-- Some bounded set of parameters attains, for most `y`, every `b` of probability at least `η`.
private lemma Probe.samples [Finite H] (P : Probe G H T) (S : Y → Finset G) (r : Y → G → H)
    (x : Y → G) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ B : Finset T, B.card ≤ n ∧
      (1 + (n : ℝ) * η) * η * (𝔼 y, ind (¬ ∀ b : H, η ≤ P.prob (S y) (r y) (x y) b →
        ∃ t ∈ B, P.success (S y) (r y) (x y) b t)) ≤ 1 := by
  classical
  let _ := Fintype.ofFinite H
  let W (y : Y) (b : H) := P.prob (S y) (r y) (x y) b
  let R (y : Y) (b : H) := P.success (S y) (r y) (x y) b
  let w (y : Y × H) := ind (η ≤ W y.1 y.2)
  have hw (p : Y × H) : 0 ≤ w p := ind_nonneg _
  obtain ⟨B, hB, h⟩ := exists_sample (fun p : Y × H => R p.1 p.2) w hw η hη
    (fun p hp => le_of_not_gt fun hh => hp (ind_of_false hh.not_ge)) n
  let bad (y : Y) := ¬ ∀ b : H, η ≤ W y b → ∃ t ∈ B, R y b t
  let V (y : Y × H) := w y * ind (∀ t ∈ B, ¬ R y.1 y.2 t)
  have hp (y : Y) : ind (bad y) ≤ ∑ b : H, V (y, b) := by
    have h0 (b : H) (_ : b ∈ univ) : 0 ≤ V (y, b) := mul_nonneg (hw _) (ind_nonneg _)
    by_cases he : bad y
    · rw [ind_of_true he]
      unfold bad at he
      push Not at he
      obtain ⟨b, hb, hn⟩ := he
      apply le_trans _ (single_le_sum h0 (mem_univ b))
      change 1 ≤ ind (η ≤ W y b) * ind (∀ t ∈ B, ¬ R y b t)
      rw [ind_of_true hb, ind_of_true hn, one_mul]
    · rw [ind_of_false he]; exact sum_nonneg h0
  have hl (y : Y) : η * ∑ b : H, w (y, b) ≤ 1 := by
    rw [mul_sum]
    apply le_trans _ (P.prob_sum (S y) (r y) (x y))
    refine sum_le_sum fun b _ => ?_
    by_cases hb : η ≤ W y b
    · simpa only [w, ind_of_true hb, mul_one] using hb
    · simp only [w, ind_of_false hb, mul_zero]; exact P.prob_nn _ _ _ _
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  change (1 + (n : ℝ) * η) * (𝔼 p, V p) ≤ 𝔼 p, w p at h
  rw [avg_prod, avg_prod w] at h
  have hsum : (𝔼 y, ind (bad y)) / Fintype.card H ≤ 𝔼 y, 𝔼 b, V (y, b) := by
    rw [div_eq_mul_inv, expect_mul]
    refine expect_le_expect fun y _ => ?_
    rw [Fintype.expect_eq_sum_div_card, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hp y) hcard.le
  have hle : η * (𝔼 y, 𝔼 b, w (y, b)) ≤ 1 / Fintype.card H := by
    rw [mul_expect]
    refine expect_le univ_nonempty fun y _ => ?_
    rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hl y) hcard.le
  have he := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum
    (by positivity : (0 : ℝ) ≤ 1 + n * η)).trans h) hη.le).trans hle
  refine ⟨B, hB, ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hcard] at he
  rw [mul_left_comm] at he
  simpa only [mul_assoc] using he

private def Covers (C D : Finset G) : Prop := ∀ x : G, ∃ c ∈ C, ∃ a ∈ D, ∃ b ∈ D, x = c + a - b

private lemma cover_rows (D : Y → Finset G) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ C : Finset G, C.card ≤ n + 1 ∧ (0 : G) ∈ C ∧
      (1 + (n : ℝ) * η) * η * (𝔼 y, ind (η ≤ (D y).dens ∧ ¬ Covers C (D y))) ≤ 1 := by
  classical
  let w (z : Y × G) := ind (η ≤ (D z.1).dens)
  let R (z : Y × G) (c : G) := z.2 - c ∈ D z.1
  have hh (z : Y × G) (hz : w z ≠ 0) : η ≤ 𝔼 c, ind (R z c) := by
    have hz' : η ≤ (D z.1).dens := le_of_not_gt (fun he => hz (ind_of_false he.not_ge))
    refine hz'.trans_eq ?_
    rw [dens_eq_expect]
    symm
    exact Fintype.expect_equiv (Equiv.subLeft z.2) _ _ (fun _ => rfl)
  obtain ⟨B, hB, h⟩ := exists_sample R w (fun _ => ind_nonneg _) η hη hh n
  let C := insert (0 : G) B
  refine ⟨C, (card_insert_le _ _).trans (by omega), mem_insert_self _ _, ?_⟩
  have h0 : (𝔼 z, w z) ≤ 1 := expect_le univ_nonempty fun _ _ => ind_le_one _
  apply le_trans _ (h.trans h0)
  rw [avg_prod, mul_assoc, mul_expect]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine expect_le_expect fun y _ => ?_
  by_cases hbad : η ≤ (D y).dens ∧ ¬ Covers C (D y)
  · rw [ind_of_true hbad, mul_one]
    obtain ⟨x, hx⟩ := not_forall.mp hbad.2
    apply hbad.1.trans
    have he : ((D y).dens : ℝ) = 𝔼 b, ind (b - x ∈ D y) := by
      rw [dens_eq_expect]; symm; exact Fintype.expect_equiv (Equiv.subRight x) _ _ fun _ => rfl
    rw [he]
    refine expect_le_expect fun b _ => ?_
    change _ ≤ ind (η ≤ (D y).dens) * ind _
    rw [ind_of_true hbad.1, one_mul]
    exact ind_mono fun hb c hc hr => hx ⟨c, mem_insert_of_mem hc, b - c, hr, b - x, hb, by abel⟩
  · rw [ind_of_false hbad, mul_zero]
    exact expect_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)

open Classical in
private lemma Probe.anchors [Finite H] (P : Probe G H T) (S : Y → Finset G) (r : Y → G → H)
    (E : Finset G) (hE : E.Nonempty) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ A : Finset G, A.card ≤ E.card * n * (P.width + 1) ∧
      (1 + (n : ℝ) * η) * η * (𝔼 y, ind (¬ ∀ x ∈ E, ∀ b, η ≤ P.prob (S y) (r y) x b →
          ∃ t, P.success (S y) (r y) x b t ∧ x + P.shift t ∈ A ∧ P.sites t ⊆ A)) ≤ E.card := by
  let _ : Nonempty E := hE.to_subtype
  obtain ⟨B, hB, h⟩ := P.samples (fun z : Y × E => S z.1) (fun z => r z.1) (fun z => z.2.val) hη n
  let V (z : G × T) := insert (z.1 + P.shift z.2) (P.sites z.2)
  let A := (E ×ˢ B).biUnion V
  have hsize : A.card ≤ E.card * n * (P.width + 1) := by
    calc
      _ ≤ ∑ z ∈ E ×ˢ B, (V z).card := card_biUnion_le
      _ ≤ ∑ _ ∈ E ×ˢ B, (P.width + 1) := sum_le_sum fun z _ =>
        (card_insert_le _ _).trans (Nat.add_le_add_right (P.size _) _)
      _ ≤ _ := by rw [sum_const, card_product, smul_eq_mul]; gcongr
  refine ⟨A, hsize, ?_⟩
  let bad (z : Y × E) := ¬ ∀ b, η ≤ P.prob (S z.1) (r z.1) z.2.val b →
    ∃ t ∈ B, P.success (S z.1) (r z.1) z.2.val b t
  have h' : (1 + (n : ℝ) * η) * η * (𝔼 y, ∑ x : E, ind (bad (y, x))) ≤ E.card := by
    change (1 + (n : ℝ) * η) * η * (𝔼 z, ind (bad z)) ≤ 1 at h
    rw [avg_prod] at h
    simp only [Fintype.expect_eq_sum_div_card (ι := E), Fintype.card_coe, div_eq_mul_inv,
      ← expect_mul] at h
    have he0 : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ he0, one_mul] at h
    exact h
  apply le_trans _ h'
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine expect_le_expect fun y _ => ?_
  by_cases hs : ∃ x : E, bad (y, x)
  · obtain ⟨x, hx⟩ := hs
    apply le_trans (ind_le_one _)
    apply le_trans _
      (single_le_sum (f := fun x : E => ind (bad (y, x))) (fun _ _ => ind_nonneg _) (mem_univ x))
    rw [ind_of_true hx]
  · apply le_trans _ (sum_nonneg fun _ _ => ind_nonneg _)
    apply le_of_eq
    apply ind_of_false
    push Not at hs
    apply not_not.mpr
    intro x hx b hb
    have hgood := hs ⟨x, hx⟩
    obtain ⟨t, ht, he⟩ := hgood b hb
    have ht' : V (x, t) ⊆ A := subset_biUnion_of_mem V (mem_product.mpr ⟨hx, ht⟩)
    exact ⟨t, he, ht' (mem_insert_self _ _), (subset_insert _ _).trans ht'⟩

end

section

variable {G H T Y : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype T]

private def Probe.Reads (P : Probe G H T) (S : Finset G) (r : G → H) (E A : Finset G) (η : ℝ) :=
  ∀ x ∈ E, ∀ b, η ≤ P.prob S r x b → ∃ t, P.success S r x b t ∧ x + P.shift t ∈ A ∧ P.sites t ⊆ A

private lemma Probe.Reads.bound {P : Probe G H T} {S : Finset G} {r : G → H} {E A : Finset G}
    {η : ℝ} (h : P.Reads S r E A η) (ρ : AddGroupSeminorm H) {ε : ℝ}
    (he : ∀ a ∈ A, a ∈ S → ρ (r a) ≤ ε) {x : G} (hx : x ∈ E) {b : H} (hb : η ≤ P.prob S r x b) :
    ρ b ≤ (P.width + 1 : ℝ) * ε := by
  obtain ⟨t, ⟨hxs, hs, hb'⟩, ha, ht⟩ := h x hx b hb
  rw [← hb']
  have he' := P.bound r t ρ ε (map_sub_le_add ρ) (fun a ha => he _ (ht ha) (hs ha))
  exact (map_add_le_add ρ _ _).trans ((add_le_add (he _ ha hxs) he').trans_eq (by ring))

namespace Probe

variable [Nonempty T]

private noncomputable def heavy (P : Probe G H T) (S : Finset G) (r : G → H) (η : ℝ) :
    Set (G × H) :=
  {z | η ≤ P.prob S r z.1 z.2}

private lemma heavy_sub {S : Finset G} {r : G → H} {K : ℝ} (hK : 0 < K)
    (hd : ((graphDifferences S r).card : ℝ) ≤ K * Fintype.card G) (P : Probe G H T) {u : ℕ}
    {a b : G × H} (ha : a ∈ P.heavy S r (K⁻¹ ^ u)) (hb : b ∈ P.heavy S r (K⁻¹ ^ u)) :
    a - b ∈ (P.sub P).heavy S r (K⁻¹ ^ (u * 4 + 1)) := by
  change (K⁻¹) ^ u ≤ _ at ha hb
  apply le_trans _ (P.prob_sub P hK hd a.1 b.1 a.2 b.2)
  rw [pow_succ, pow_mul, ← div_eq_mul_inv, show 4 = 2 * 2 by decide, pow_mul, sq (K⁻¹ ^ u)]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul ha hb (by positivity)
    (prob_nn _ _ _ _ _)) _) hK.le

private abbrev T1 (G : Type*) := (G × G) × (G × G) × G
private abbrev T2 (G : Type*) := T1 G × T1 G × G
private abbrev T3 (G : Type*) := T2 G × T2 G × G

private noncomputable def p1 : Probe G H (T1 G) := base.sub base
private noncomputable def p2 : Probe G H (T2 G) := p1.sub p1
private noncomputable def p3 : Probe G H (T3 G) := p2.sub p2

end Probe

open Probe

/-- On `D`, differences of `r` agree up to `e` with an `e`-additive map vanishing at zero. -/
@[expose] public def NearlyLinearOn (D : Finset G) (r : G → H) (ρ : AddGroupSeminorm H) (e : ℝ) :
    Prop :=
  ∃ L : G → H, L 0 = 0 ∧ (∀ x y, ρ (L (x + y) - (L x + L y)) ≤ e) ∧
    (∀ x ∈ D, ∀ y ∈ D, ρ (r x - r y - L (x - y)) ≤ e)

open Classical in
private lemma controlled_row {S C A : Finset G} {r : G → H} {K : ℝ} (hK : 0 < K)
    (hd : ((graphDifferences S r).card : ℝ) ≤ K * Fintype.card G) (hc : 0 ∈ C)
    (hcvr : Covers C (popular S r (K⁻¹ ^ 6))) (hread : p3.Reads S r (C + C - C) A (K⁻¹ ^ 405))
    (ρ : AddGroupSeminorm H) {ε : ℝ} (he : ∀ a ∈ A, a ∈ S → ρ (r a) ≤ ε) :
    NearlyLinearOn (popular S r (K⁻¹ ^ 6)) r ρ (24 * ε) := by
  let D := popular S r (K⁻¹ ^ 6)
  have h1 (x : G) (hx : x ∈ D) (y : G) (hy : y ∈ D) :
      (x - y, r x - r y) ∈ p1.heavy S r (K⁻¹ ^ 25) :=
        heavy_sub hK hd base (a := (x, r x)) (b := (y, r y))
        (u := 6) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  obtain ⟨_, _, u, hu, _⟩ := hcvr 0
  have hz : ((0 : G), (0 : H)) ∈ p1.heavy S r (K⁻¹ ^ 25) := by simpa using h1 u hu u hu
  have hsel (x : G) : ∃ c ∈ C, ∃ w : H, (x = 0 → w = 0) ∧ (x - c, w) ∈ p1.heavy S r (K⁻¹ ^ 25) := by
    by_cases he : x = 0
    · subst x; exact ⟨0, hc, 0, fun _ => rfl, by simpa using hz⟩
    obtain ⟨c, hc', a, ha, b, hb, hx⟩ := hcvr x
    refine ⟨c, hc', r a - r b, fun h => (he h).elim, ?_⟩
    rw [show x - c = a - b by rw [hx]; abel]
    exact h1 a ha b hb
  choose c hC L hL hmem using hsel
  have h2 {x y : G × H} (hx : x ∈ p1.heavy S r (K⁻¹ ^ 25)) (hy : y ∈ p1.heavy S r (K⁻¹ ^ 25)) :
      x - y ∈ p2.heavy S r (K⁻¹ ^ 101) := heavy_sub hK hd p1 hx hy
  have h3 {x y : G × H} (hx : x ∈ p2.heavy S r (K⁻¹ ^ 101)) (hy : y ∈ p2.heavy S r (K⁻¹ ^ 101))
      (hm : x.1 - y.1 ∈ C + C - C) : ρ (x.2 - y.2) ≤ 24 * ε := by
    have h' := heavy_sub hK hd p2 hx hy
    have hv : ((p3 (G := G) (H := H)).width : ℝ) + 1 = 24 := by
      change ((23 : ℕ) : ℝ) + 1 = 24; norm_num
    rw [← hv]
    exact hread.bound ρ he hm (b := x.2 - y.2) h'
  refine ⟨L, hL 0 rfl, fun x y => ?_, fun x hx y hy => ?_⟩
  · have h' := h3 (h2 (hmem (x + y)) (hmem x)) (h2 (hmem y) hz)
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h'
    rw [← sub_sub]
    apply h'
    rw [show x + y - c (x + y) - (x - c x) - (y - c y) = c x + c y - c (x + y) by abel]
    exact sub_mem_sub (add_mem_add (hC _) (hC _)) (hC _)
  · have h' := h3 (h2 (h1 _ hx _ hy) (hmem (x - y))) (h2 hz hz)
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_sub_cancel] at h'
    exact h' (by simpa using sub_mem_sub (add_mem_add (hC (x - y)) hc) hc)

open Classical in
private lemma dense_popular {K : ℝ} (hk : 4 ≤ K) {S : Finset G} {r : G → H}
    (hd : ((graphDifferences S r).card : ℝ) ≤ K * Fintype.card G) (hs : K⁻¹ ≤ S.dens) :
    ((S \ popular S r (K⁻¹ ^ 6)).dens : ℝ) ≤ K⁻¹ ∧ K⁻¹ ^ 2 ≤ (popular S r (K⁻¹ ^ 6)).dens := by
  have hk0 : 0 < K := by linarith
  let D := popular S r (K⁻¹ ^ 6)
  have h := few_unpopular hk0 hd (by positivity) hs (by positivity : 0 ≤ K⁻¹ ^ 6)
  have h1 : ((S \ D).dens : ℝ) ≤ K⁻¹ ^ 3 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (K⁻¹) ^ 2)
    refine h.trans_eq ?_
    field_simp
  have h2 : (S.dens : ℝ) = (S \ D).dens + D.dens := by
    exact_mod_cast (dens_sdiff_add_dens_eq_dens (filter_subset _ _)).symm
  have h3 : K⁻¹ ^ 2 + K⁻¹ ^ 3 ≤ K⁻¹ := by field_simp; nlinarith
  change ((S \ D).dens : ℝ) ≤ K⁻¹ ∧ K⁻¹ ^ 2 ≤ (D.dens : ℝ)
  constructor <;> linarith [sq_nonneg K⁻¹]

private lemma sample_mass {K u : ℝ} (hk : 4 ≤ K) {a n b : ℕ} (hn : b + 2 * a + 1 ≤ n) (hu : 0 ≤ u)
    (hs : (1 + K ^ n * (K⁻¹ ^ a)) * K⁻¹ ^ a * u ≤ K ^ b) : u ≤ K⁻¹ := by
  have k0 : 0 < K := by linarith
  have hk1 : 1 ≤ K := by linarith
  have h0 : K ^ n * K⁻¹ ^ a * K⁻¹ ^ a * u ≤ K ^ b := by
    apply le_trans _ hs
    gcongr; linarith
  rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv] at h0
  have hle := pow_le_pow_right₀ hk1 hn
  rw [pow_add, pow_add, pow_mul', pow_one] at hle
  field_simp at h0 ⊢
  have hh := (mul_le_mul_of_nonneg_right hle hu).trans h0
  apply le_of_mul_le_mul_left _ (show 0 < K ^ b * (K ^ a) ^ 2 by positivity)
  linarith only [hh]

open Classical in
-- For `B ≥ 4`, the small-difference families have a common control set of size ≤ `B ^ 874`.
public theorem exists_controlling_set [Finite H] [Fintype Y] [Nonempty Y] {B : ℕ} (hB : 4 ≤ B)
    (S : Y → Finset G) (r : Y → G → H)
    (hd : ∀ y, ((graphDifferences (S y) (r y)).card : ℝ) ≤ B * (Fintype.card G : ℝ)) :
    ∃ (A : Finset G) (D : Y → Finset G), A.card ≤ B ^ 874 ∧ (∀ y, D y ⊆ S y) ∧
      (∀ y z, S y = S z → r y = r z → D y = D z) ∧
      (𝔼 y, ((S y \ D y).dens : ℝ)) ≤ 3 / (B : ℝ) ∧
      ∀ (y : Y) (ρ : AddGroupSeminorm H) (ε : ℝ), 0 ≤ ε →
        (∀ a ∈ A, a ∈ S y → ρ (r y a) ≤ ε) → NearlyLinearOn (D y) (r y) ρ (24 * ε) := by
  have hb : (4 : ℝ) ≤ B := by exact_mod_cast hB
  have h0 : 0 < B := by omega
  let δ := (B : ℝ)⁻¹
  let T (y : Y) := popular (S y) (r y) (δ ^ 6)
  obtain ⟨C, hC, hc, hmiss⟩ := cover_rows T (by positivity : 0 < δ ^ 2) (B ^ 6)
  let E := C + C - C
  have he : E.Nonempty := ⟨_, sub_mem_sub (add_mem_add hc hc) hc⟩
  have hc7 : C.card ≤ B ^ 7 := by
    rw [pow_succ B 6]
    nlinarith [show 0 < B ^ 6 by positivity]
  have he21 : E.card ≤ B ^ 21 := by
    calc
      _ ≤ (C.card * C.card) * C.card := card_sub_le.trans (Nat.mul_le_mul_right _ card_add_le)
      _ ≤ (B ^ 7 * B ^ 7) * B ^ 7 := by gcongr
      _ = _ := by ring
  obtain ⟨A, hA, hfail⟩ :=
    (Probe.p3 (G := G) (H := H)).anchors S r E he (by positivity : 0 < δ ^ 405) (B ^ 850)
  let miss (y : Y) := δ ^ 2 ≤ (T y).dens ∧ ¬ Covers C (T y)
  let fail (y : Y) := ¬ p3.Reads (S y) (r y) E A (δ ^ 405)
  let good (y : Y) := δ ≤ (S y).dens ∧ ¬ miss y ∧ ¬ fail y
  let D (y : Y) := if good y then T y else ∅
  refine ⟨A, D, ?_, ?_, fun y z hs hr => ?_, ?_, ?_⟩
  · apply hA.trans
    change E.card * B ^ 850 * 24 ≤ B ^ 874
    calc
      _ ≤ B ^ 21 * B ^ 850 * B ^ 3 := by
        gcongr; exact (by decide : 24 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hB 3)
      _ = _ := by rw [← pow_add, ← pow_add]
  · intro y; unfold D; split
    · exact filter_subset _ _
    · exact empty_subset _
  · simp only [D, good, fail, miss, T, hs, hr]
  · have hmiss' : (𝔼 y, ind (miss y)) ≤ δ := by
      apply sample_mass (a := 2) (b := 0) (n := 6) hb (by decide)
        (expect_nonneg fun _ _ => ind_nonneg _)
      rw [pow_zero]; rw [Nat.cast_pow] at hmiss; exact hmiss
    have hfail' : (𝔼 y, ind (fail y)) ≤ δ := by
      apply sample_mass (a := 405) (b := 21) (n := 850) hb (by decide)
        (expect_nonneg fun _ _ => ind_nonneg _)
      push_cast at hfail
      exact hfail.trans (by exact_mod_cast he21)
    have h1 (y : Y) : ((S y \ D y).dens : ℝ) ≤ δ + ind (miss y) + ind (fail y) := by
      have hδ : 0 ≤ δ := by unfold δ; positivity
      by_cases hm : miss y
      · rw [ind_of_true hm]; linarith [cast_dens_le_one (S y \ D y), ind_nonneg (fail y)]
      by_cases hf : fail y
      · rw [ind_of_true hf]; linarith [cast_dens_le_one (S y \ D y), ind_nonneg (miss y)]
      rw [ind_of_false hm, ind_of_false hf, add_zero, add_zero]
      by_cases hh : δ ≤ (S y).dens
      · rw [show D y = T y from ite_eq_left ⟨hh, hm, hf⟩]
        exact (dense_popular hb (hd y) hh).1
      · have hu : D y = ∅ := ite_eq_right fun h => hh h.1
        rw [hu, sdiff_empty]; exact le_of_not_ge hh
    apply (expect_le_expect fun y _ => h1 y).trans
    rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, div_eq_mul_inv]
    change _ ≤ 3 * δ
    linarith
  · intro y ρ ε hε ha
    unfold D
    split
    next hh =>
      have ht := (dense_popular hb (hd y) hh.1).2
      have hcv : Covers C (T y) := by_contra fun h => hh.2.1 ⟨ht, h⟩
      exact controlled_row (by positivity) (hd y) hc hcv (not_not.mp hh.2.2) ρ ha
    next =>
      refine ⟨fun _ => 0, rfl, fun x z => ?_, by simp⟩
      simpa only [add_zero, sub_self, map_zero] using by positivity

end

section

variable {B M : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]

private def hasMate (K : ℕ) (S : Fin M → Prop) (x : Fin M) :=
  S x ∧ ∃ z : Fin M, S z ∧ x ≠ z ∧ x.val / K = z.val / K

/-- Two distinct points of `A` at distance at most `K` both satisfy `S`. -/
@[expose] public def PairAt (K : ℕ) (S : Fin M → Prop) (A : Finset (Fin M)) :=
  ∃ x ∈ A, ∃ z ∈ A, S x ∧ S z ∧ x.val < z.val ∧ z.val - x.val ≤ K

open Classical in
private lemma mate_bound [NeZero M] {K : ℕ} (hk : 0 < K) (hm : K ≤ M) (S : Fin M → Prop) :
    (dens {x | S x} : ℝ) ≤ dens {x | hasMate K S x} + 2 / (K : ℝ) := by
  let D := univ.filter S \ univ.filter (hasMate K S)
  have hD : D.card ≤ (range (M / K + 1)).card := by
    apply card_le_card_of_injOn (fun x : Fin M => x.val / K)
    · exact fun x _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le))
    · intro x hx y hy he
      by_contra h
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      have hy := (mem_filter.mp (mem_sdiff.mp hy).1).2
      exact hn (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, y, hy, h, he⟩)
  have hsize : (D.dens : ℝ) ≤ 2 / (K : ℝ) := by
    rw [nnratCast_dens, Fintype.card_fin,
      div_le_div_iff₀ (by exact_mod_cast NeZero.pos M : (0 : ℝ) < M) (by positivity)]
    rw [card_range] at hD
    exact_mod_cast (show D.card * K ≤ 2 * M by nlinarith [Nat.div_mul_le_self M K])
  have h : (dens {x | S x} : ℝ) ≤ D.dens + dens {x | hasMate K S x} := by
    exact_mod_cast dens_le_dens_sdiff_add_dens
  linarith

open Classical in
-- For `16 ≤ B` and `B ^ 5 ≤ M`, ≤ `B ^ 13` samples miss pair mass ≤ `3 / B ^ 4`.
public lemma pair_samples [NeZero M] (S : Y → Fin M → Prop) (hb : 16 ≤ B) (hm : B ^ 5 ≤ M) :
    ∃ A : Finset (Fin M), A.card ≤ B ^ 13 ∧
      (𝔼 y, if PairAt (B ^ 5) (S y) A then 0 else (dens {x | S y x} : ℝ)) ≤ 3 / (B : ℝ) ^ 4 := by
  have hb0 : 0 < B := by omega
  have hbr : (16 : ℝ) ≤ B := by exact_mod_cast hb
  let K := B ^ 5
  let v := ((B : ℝ) ^ 4)⁻¹
  have hv : 0 < v := by unfold v; positivity
  have hK : 0 < K := by unfold K; positivity
  let w (y : Y) := ind (2 * v ≤ dens {x | S y x})
  have hη (y) (hy : w y ≠ 0) : v ≤ 𝔼 t, ind (hasMate K (S y) t) := by
    have hs : 2 * v ≤ dens {x | S y x} := le_of_not_gt fun h => hy (ind_of_false h.not_ge)
    have hu : 2 / (K : ℝ) ≤ v := by
      unfold K v; push_cast; field_simp; linarith
    have he : (dens {x | hasMate K (S y) x} : ℝ) = 𝔼 t, ind (hasMate K (S y) t) := by
      rw [dens_eq_expect]; simp only [mem_filter, mem_univ, true_and]
    linarith [mate_bound hK hm (S y)]
  obtain ⟨C, hC, h⟩ :=
    exists_sample (fun y => hasMate K (S y)) w (fun _ => ind_nonneg _) v hv hη (B ^ 8)
  let X (x : Fin M) := univ.filter fun z : Fin M => x.val / K = z.val / K
  have hs (x : Fin M) : (X x).card ≤ K := by
    apply le_trans _ (card_range K).le
    apply card_le_card_of_injOn (fun t : Fin M => t.val % K)
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hK)
    intro t ht u hu he
    obtain h1 := (mem_filter.mp ht).2
    obtain h2 := (mem_filter.mp hu).2
    apply Fin.ext
    have h3 := Nat.mod_add_div t.val K
    have h4 := Nat.mod_add_div u.val K
    rw [← h1] at h3; rw [← h2] at h4
    change t.val % K = u.val % K at he
    omega
  let A := C.biUnion X
  have hA : A.card ≤ B ^ 13 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum fun x _ => hs x).trans
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hC).trans_eq (pow_add B 8 5).symm
  have hcover (y : Y) (x : Fin M) (hx : x ∈ C) (he : hasMate K (S y) x) : PairAt K (S y) A := by
    obtain ⟨h1, z, h2, hn, he⟩ := he
    have ha : x ∈ A := mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hb : z ∈ A := mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    have h3 := Nat.mod_add_div x.val K
    have h4 := Nat.mod_add_div z.val K
    rw [← he] at h4
    have h5 := Nat.mod_lt x.val hK
    have h6 := Nat.mod_lt z.val hK
    rcases lt_or_gt_of_ne (show x.val ≠ z.val from fun h => hn (Fin.ext h)) with hl | hl
    · exact ⟨x, ha, z, hb, h1, h2, hl, by omega⟩
    · exact ⟨z, hb, x, ha, h2, h1, hl, by omega⟩
  let V (y : Y) := w y * ind (∀ t ∈ C, ¬ hasMate K (S y) t)
  have hV (y) : 0 ≤ V y := mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have hw : (𝔼 y, V y) ≤ v := by
    have h1 : (𝔼 y, w y) ≤ 1 := expect_le univ_nonempty fun _ _ => ind_le_one _
    have he : ((B ^ 8 : ℕ) : ℝ) * v = (B : ℝ) ^ 4 := by unfold v; push_cast; field_simp
    change (1 + ((B ^ 8 : ℕ) : ℝ) * v) * (𝔼 y, V y) ≤ _ at h
    rw [he] at h
    have h2 := expect_nonneg (s := univ) fun y _ => hV y
    unfold v
    rw [← one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ 4)]
    linarith
  refine ⟨A, hA, ?_⟩
  have hp (y : Y) : (if PairAt K (S y) A then 0 else (dens {x | S y x} : ℝ)) ≤ 2 * v + V y := by
    split_ifs with hpair
    · linarith [hV y]
    by_cases hd : 2 * v ≤ dens {x | S y x}
    · have he : ∀ t ∈ C, ¬ hasMate K (S y) t := fun t ht h => hpair (hcover _ t ht h)
      have h1 : V y = 1 := by unfold V w; rw [ind_of_true hd, ind_of_true he, one_mul]
      linarith [cast_dens_le_one {x | S y x}]
    · exact (le_of_not_ge hd).trans (le_add_of_nonneg_right (hV y))
  apply (expect_le_expect fun y _ => hp y).trans
  rw [expect_add_distrib, Fintype.expect_const, div_eq_mul_inv]
  change 2 * v + _ ≤ 3 * v
  linarith

end

end MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal

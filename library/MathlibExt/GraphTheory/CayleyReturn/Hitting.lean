/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Walk
public import MathlibExt.GraphTheory.CayleyReturn.Displacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First hits in the finite word model

On a regular Cayley graph, splitting a word after the first step relates the sum of the
first-return probabilities through time `n + 1` to the average of `hit Γ n` over the generators.
A visit at time zero counts as a hit.
-/

@[expose] public section

open Finset MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {k n : ℕ} (Γ : RegularCayleyGraph G k)

/-- For a regular Cayley graph `Γ`, `hit Γ n x` is the probability of hitting the identity by
time `n` from `x`, counting a visit at time zero. -/
def hit : ℕ → G → ℝ
  | 0 => point
  | n + 1 => fun x ↦ if x = 1 then 1 else avg Γ.gen (hit n) x

private def first (x : G) (w : Fin n → Γ.gen) : Prop :=
  x * (List.ofFn fun i ↦ (w i : G)).prod = 1 ∧ ∀ (m : ℕ) (h : m < n),
    x * (List.ofFn fun i : Fin m ↦ (w (Fin.castLE h.le i) : G)).prod ≠ 1

private def killed (n : ℕ) (x : G) : ℝ := by
  classical
  exact (∑ w : Fin n → Γ.gen, if first Γ x w then (1:ℝ) else 0) / (k:ℝ)^n

private abbrev join (s : Γ.gen) (w : Fin n → Γ.gen) : Fin (n + 1) → Γ.gen := Fin.cons s w

private lemma first_cons (x : G) (s : Γ.gen) (w : Fin n → Γ.gen) :
    first Γ x (join Γ s w) ↔ x ≠ 1 ∧ first Γ (x * s) w := by
  unfold first
  unfold join
  rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero, ← mul_assoc]
  simp only [Fin.cons_succ]
  have he (m) (h : m < n) :
      x * (List.ofFn fun i : Fin (m+1) ↦
        (join Γ s w (Fin.castLE (Nat.succ_le_succ h.le) i) : G)).prod =
      x * s * (List.ofFn fun i : Fin m ↦ (w (Fin.castLE h.le i) : G)).prod := by
    rw [List.ofFn_succ, List.prod_cons]
    simp [join, Fin.castLE_succ, mul_assoc]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨by simpa using hb 0 (by omega),ha,fun m h ↦ by rw [← he m h]; exact hb _ (by omega)⟩
  · rintro ⟨hx,ha,hb⟩
    refine ⟨ha,?_⟩
    rintro (_ | m) hm
    · simpa using hx
    · rw [he m (by omega)]; exact hb _ (by omega)

private lemma first_tail (s : Γ.gen) (w : Fin n → Γ.gen) :
    ((List.ofFn fun i ↦ (join Γ s w i : G)).prod = 1 ∧
      ∀ (m : ℕ) (hm : m ∈ range (n + 1)), 0 < m →
        (List.ofFn fun i : Fin m ↦
          (join Γ s w (Fin.castLE (mem_range.mp hm).le i) : G)).prod ≠ 1) ↔ first Γ s w := by
  unfold join
  rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero]
  simp only [Fin.cons_succ, first]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h m hm
    have he := h (m+1) (mem_range.mpr (by omega)) (by omega)
    rw [List.ofFn_succ, List.prod_cons] at he
    simpa [Fin.castLE_succ] using he
  · rintro h (_ | m) hm hp
    · omega
    · have hmn := mem_range.mp hm
      rw [List.ofFn_succ, List.prod_cons]
      simpa [Fin.castLE_succ] using h m (by omega)

private lemma head_average (P : (Fin (n + 1) → Γ.gen) → Prop) [DecidablePred P]
    (x : G) (h : ∀ s w, P (join Γ s w) ↔ first Γ (x * s) w) :
    (∑ w, if P w then (1:ℝ) else 0) / (k:ℝ)^(n + 1) = avg Γ.gen (killed Γ n) x := by
  classical
  let e := Fin.consEquiv (n := n) (fun _ ↦ ↥Γ.gen)
  rw [← e.sum_comp (fun w ↦ if P w then (1:ℝ) else 0), Fintype.sum_prod_type,
    avg, ← sum_coe_sort Γ.gen, Γ.regular]
  have he (s : Γ.gen) (w : Fin n → Γ.gen) : (if P (e (s,w)) then (1:ℝ) else 0) =
      if first Γ (x * s) w then 1 else 0 := if_congr (h s w) rfl rfl
  simp_rw [he]
  simp only [killed, div_eq_mul_inv, ← sum_mul, pow_succ, mul_inv_rev]
  ring

private lemma killed_zero : killed Γ 0 = point := by
  classical
  funext x
  simp [killed, first, point]

private lemma killed_succ (n : ℕ) (x : G) : killed Γ (n + 1) x =
    if x = 1 then 0 else avg Γ.gen (killed Γ n) x := by
  classical
  by_cases hx : x = 1
  · rw [ite_eq_left hx, killed, sum_eq_zero, zero_div]
    intro w _
    have hn : ¬first Γ x w := fun h ↦ (h.2 0 (by omega)) (by simp [hx])
    simp [hn]
  · simp only [hx, ite_false, killed]
    exact head_average Γ (first Γ x) x (by intro s w; simpa [hx] using first_cons Γ x s w)

private lemma firstReturnProb_succ (n : ℕ) :
    firstReturnProb Γ (n + 1) = avg Γ.gen (killed Γ n) 1 := by
  classical
  unfold firstReturnProb
  rw [ite_eq_left (Nat.succ_pos _), Fintype.card_subtype, ← sum_boole]
  apply head_average
  intro s w
  rw [one_mul]
  exact first_tail Γ s w

private lemma avg_sub (f g : G → ℝ) (x : G) :
    avg Γ.gen (f - g) x = avg Γ.gen f x - avg Γ.gen g x := by
  simp [avg, sum_sub_distrib, sub_div]

private lemma hit_diff (n : ℕ) : hit Γ (n + 1) - hit Γ n = killed Γ (n + 1) := by
  induction n with
  | zero =>
    funext x
    rw [Pi.sub_apply, hit, hit, killed_succ, killed_zero]
    by_cases hx : x = 1 <;> simp [point, hx, avg, hit]
  | succ n ih =>
    funext x
    rw [Pi.sub_apply, hit, killed_succ, ← ih, avg_sub]
    conv_lhs => rhs; rw [hit]
    by_cases hx : x = 1 <;> simp [hx]

/-- For a regular Cayley graph `Γ`, the sum of first-return probabilities from time zero through
time `n + 1` equals the average of `hit Γ n` over the generators, with empty average zero. -/
theorem partial_return (n : ℕ) :
    ∑ i ∈ range (n + 2), firstReturnProb Γ i = avg Γ.gen (hit Γ n) 1 := by
  induction n with
  | zero =>
    rw [sum_range_succ, sum_range_one, firstReturnProb_succ, killed_zero, hit]
    simp [firstReturnProb]
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega, sum_range_succ, ih,
      firstReturnProb_succ Γ (n + 1), ← hit_diff, avg_sub]
    ring

end

end MathlibExt.GraphTheory.CayleyReturn

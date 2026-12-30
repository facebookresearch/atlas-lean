/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Matching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random matchings of variable occurrences and clause positions

The finite position and token sets have separate roles. Token labels and the partition of
positions into clauses are fixed, and the bijection between the sets is uniform.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Filter Topology Occupancy Rates
open scoped BigOperators

/-- Finite clause, position and signed token types, with as many positions as tokens. -/
structure Frame (n : ℕ) where
  /-- Clause identifiers. -/
  C : Type
  /-- Distinct clause positions. -/
  P : Type
  /-- Distinct signed occurrences. -/
  T : Type
  /-- Enumeration of the clauses. -/
  [cfin : Fintype C]
  /-- Enumeration of the positions. -/
  [pfin : Fintype P]
  /-- Enumeration of the tokens. -/
  [tfin : Fintype T]
  /-- Clause containing each position. -/
  clause : P → C
  /-- Variable and sign carried by a token. -/
  label : T → Letter n
  /-- There are as many positions as tokens. -/
  balanced : Fintype.card P = Fintype.card T

attribute [instance] Frame.cfin Frame.pfin Frame.tfin

variable {n m : ℕ}

namespace Frame

open Classical in
/-- Number of positions assigned to a clause. -/
def arity (F : Frame n) (c : F.C) : ℕ := ∑ p, if F.clause p = c then 1 else 0

/-- Clause count of a specified arity, viewed as a real number. -/
def num (F : Frame n) (k : ℕ) : ℝ := ∑ c, if F.arity c = k then 1 else 0

/-- Every clause has two or three occurrences. -/
def Valid (F : Frame n) : Prop := ∀ c, F.arity c = 2 ∨ F.arity c = 3

/-- An assignment satisfies all clauses of the specified matching. -/
def Holds (F : Frame n) (π : F.P ≃ F.T) : Prop :=
  ∃ a : Fin n → Bool, ∀ c : F.C, ∃ p : F.P, F.clause p = c ∧
    a (F.label (π p)).1 = (F.label (π p)).2

open Classical in
/-- Indicator that a specified matching is unsatisfiable. -/
def loss (F : Frame n) (π : F.P ≃ F.T) : ℝ := if F.Holds π then 0 else 1

open Classical in
/-- Expected loss under a uniformly chosen matching. -/
def failure (F : Frame n) : ℝ := 𝔼 π, F.loss π

-- The failure probability lies between zero and one.
theorem failure_mem (F : Frame n) : F.failure ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have : Nonempty (F.P ≃ F.T) := ⟨Fintype.equivOfCardEq F.balanced⟩
  constructor
  · exact expect_nonneg fun π _ => by unfold loss; split <;> simp
  · exact expect_le univ_nonempty fun π _ => by unfold loss; split <;> simp

private def ofWord (w : Word n (m * 3)) : Frame n where
  C := Fin m
  P := Positions m
  T := Tokens m
  clause := Prod.fst
  label := w
  balanced := by simp [Positions, Tokens]

private theorem ofWord_arity (w : Word n (m * 3)) (c : Fin m) : (ofWord w).arity c = 3 := by
  classical
  let e : {p : (ofWord w).P // (ofWord w).clause p = c} ≃ Fin 3 :=
    { toFun := fun p => p.val.2
      invFun := fun k => ⟨(c,k), rfl⟩
      left_inv := by
        rintro ⟨⟨x,y⟩,h⟩
        change x = c at h
        subst x
        rfl
      right_inv := fun _ => rfl }
  unfold arity
  rw [sum_boole, ← Fintype.card_subtype]
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

private theorem ofWord_valid (w : Word n (m * 3)) : (ofWord w).Valid :=
  fun c => Or.inr (ofWord_arity w c)

private theorem ofWord_nums (w : Word n (m * 3)) :
    (ofWord w).num 2 = 0 ∧ (ofWord w).num 3 = m := by
  have he (a : ℕ) : (ofWord w).num a = ∑ _c : Fin m, if 3 = a then (1 : ℝ) else 0 := by
    unfold num
    exact sum_congr rfl fun c _ => by rw [ofWord_arity w c]
  simp [he]

private theorem ofWord_failure (w : Word n (m * 3)) : (ofWord w).failure = badMatching w := by
  classical
  unfold failure badMatching
  let e : ((ofWord w).P ≃ (ofWord w).T) ≃ Arrangement m := Equiv.refl _
  refine Fintype.expect_equiv e _ _ fun π => ?_
  change (ofWord w).loss π = fail (w ∘ π)
  have hiff : (ofWord w).Holds π ↔ Solvable (w ∘ π) := by
    constructor
    · rintro ⟨a,h⟩
      refine ⟨a, fun c => ?_⟩
      obtain ⟨⟨c',k⟩, he, hk⟩ := h c
      change c' = c at he
      subst c'
      exact ⟨k,hk⟩
    · rintro ⟨a,h⟩
      refine ⟨a, fun c => ?_⟩
      obtain ⟨k,hk⟩ := h c
      exact ⟨(c,k),rfl,hk⟩
  simp only [loss, fail, hiff]

-- On a valid frame the binary and ternary arities account for all positions.
theorem num_identity (F : Frame n) (h : F.Valid) :
    2 * F.num 2 + 3 * F.num 3 = (Fintype.card F.P : ℝ) := by
  classical
  have he (c : F.C) : 2 * (if F.arity c = 2 then (1 : ℝ) else 0) +
      3 * (if F.arity c = 3 then (1 : ℝ) else 0) =
      ∑ p, if F.clause p = c then (1 : ℝ) else 0 := by
    have hsum : (F.arity c : ℝ) = ∑ p, if F.clause p = c then (1 : ℝ) else 0 := by
      unfold arity
      push_cast
      rfl
    rw [← hsum]
    rcases h c with h₂|h₃ <;> simp [*]
  rw [num, num, mul_sum, mul_sum, ← sum_add_distrib]
  simp only [he]
  rw [sum_comm]
  simp

end Frame

/-- A pair of clause densities and upper bounds for the signed degree frequencies. -/
structure Point where
  /-- Reference binary clause density. -/
  two : ℝ
  /-- Reference ternary clause density. -/
  three : ℝ
  /-- Reference upper bound for a mixed cell. -/
  bound : ℕ → ℕ → ℝ

/-- The reference data at local time `u` in a slab. -/
def point (s : Slab) (u : ℝ) : Point := ⟨s.twos u, s.threes u, s.bound u⟩

/-- The frame is valid, obeys the moment bound and lies in the specified neighbourhood. -/
def Fits (F : Frame n) (p : Point) (b M : ℝ) (K : ℕ) (δ : ℝ) : Prop :=
  F.Valid ∧ stat F.label (expWeight b) ≤ M*n ∧
  |F.num 2 - n * p.two| ≤ δ*n ∧ |F.num 3 - n * p.three| ≤ δ*n ∧
  ∀ ij ∈ square K, stat F.label (cell ij.1 ij.2) ≤ n * (p.bound ij.1 ij.2 + δ)

/-- Uniformly small failure near the point for each positive moment bound at large `n`. -/
def Safe (b : ℝ) (p : Point) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ F : Frame n, Fits F p b M K δ → F.failure ≤ ε

private theorem Safe.mono {b : ℝ} {p p' : Point} (hs : Safe b p') (h₂ : p.two = p'.two)
    (h₃ : p.three = p'.three) (hb : ∀ i j, 1 ≤ i → 1 ≤ j → p.bound i j ≤ p'.bound i j) :
    Safe b p := by
  intro M hM ε hε
  obtain ⟨K,δ,hδ,h⟩ := hs M hM ε hε
  refine ⟨K,δ,hδ,?_⟩
  filter_upwards [h] with n hn
  rintro F ⟨hv,he,hx,hy,hd⟩
  rw [h₂] at hx
  rw [h₃] at hy
  refine hn F ⟨hv,he,hx,hy, fun ij hij => (hd ij hij).trans ?_⟩
  simp only [square, mem_product, mem_Ico] at hij
  exact mul_le_mul_of_nonneg_left (add_le_add_left (hb _ _ hij.1.1 hij.2.1) _)
    (Nat.cast_nonneg _)

private theorem safe_join {s t : Slab} {b : ℝ} (hs : Good s) (hj : checkJoin s t = true)
    (h : Safe b (point t 0)) : Safe b (point s 1) := by
  obtain ⟨ha,hy,_,hd⟩ := join_values hs hj
  exact h.mono (by simp [point, Slab.twos, ha, hy])
    (by simp [point, Slab.threes, ha, hy]) hd

-- The start check and safety at the first point give uniform success on typical words.
theorem uniform_of_start {s : Slab} {b : ℝ} (h₀ : checkStart s = true)
    (h : Safe b (point s 0)) : UniformSuccess b := by
  obtain ⟨_,_,_,h₃,h₂,hb⟩ := start_values h₀
  intro M hM ε hε
  obtain ⟨K,δ,hδ,hh⟩ := h M hM ε hε
  refine ⟨K,δ,hδ,?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ δ * n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/δ))] with n hn
    exact (div_le_iff₀' hδ).mp hn
  filter_upwards [hh,hlarge] with n hn hδn
  intro w hw
  rw [← Frame.ofWord_failure]
  obtain ⟨he₂,he₃⟩ := Frame.ofWord_nums w
  refine hn _ ⟨Frame.ofWord_valid w,hw.1,?_,?_,?_⟩
  · simp only [point, he₂, h₂, mul_zero, sub_zero, abs_zero]
    positivity
  · rw [he₃]
    simp only [point, h₃, lengthAt]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (by positivity : 0 ≤ (352/100 : ℝ) * n),
      Nat.lt_floor_add_one ((352/100 : ℝ) * n)]
  · intro ij hij
    refine (hw.2 ij hij).trans ?_
    simp only [square, mem_product, mem_Ico] at hij
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hb _ _ hij.1.1 hij.2.1) _)
      (Nat.cast_nonneg _)

-- Terminal safety and one-slab propagation give safety at the start of any certified path.
theorem safe_of_path {b : ℝ}
    (hlast : ∀ s, Good s → Final s → Safe b (point s 1))
    (hstep : ∀ s, Good s → Safe b (point s 1) → Safe b (point s 0))
    {s : Slab} (hp : Rates.Path s) : Safe b (point s 0) := by
  induction hp with
  | last hs hf => exact hstep _ hs (hlast _ hs hf)
  | step t hs hj _ ih => exact hstep _ hs (safe_join hs hj ih)

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

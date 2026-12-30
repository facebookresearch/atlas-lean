/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.PoissonApprox
public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From independent occurrences to a uniform assignment of prescribed signed degrees

The random matching is a second, independent randomisation. Only upper bounds on the mixed
cells are required for the first draw; an exponential moment controls large degrees.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Occupancy

noncomputable section

open Finset Rates Filter Topology
open scoped BigOperators

/-- The three indexed positions of every clause. -/
abbrev Positions (m : ℕ) := Fin m × Fin 3

/-- Distinct occurrences before they receive their positions. -/
abbrev Tokens (m : ℕ) := Fin (m * 3)

/-- A bijection assigning one token to each position. -/
abbrev Arrangement (m : ℕ) := Positions m ≃ Tokens m

-- Each finite position set admits a bijection with its token set.
private instance instArrangementNonempty (m : ℕ) : Nonempty (Arrangement m) := by
  exact ⟨Fintype.equivFinOfCardEq (by simp [Positions])⟩

variable {n m k : ℕ}

open Classical in
/-- Failure indicator of a slot array. -/
def fail (F : Slots n m) : ℝ := if Solvable F then 0 else 1

/-- Mean failure over all arrangements of a fixed word. -/
def badMatching (w : Word n (m * 3)) : ℝ := 𝔼 π : Arrangement m, fail (w ∘ π)

private theorem badMatching_le (w : Word n (m * 3)) : badMatching w ≤ 1 := by
  apply expect_le univ_nonempty
  intro π _
  unfold fail
  split <;> simp

open Classical in
private theorem badSlots_eq (n m : ℕ) : badSlots n m = 𝔼 w : Word n (m*3), badMatching w := by
  have he : badSlots n m = 𝔼 F : Slots n m, fail F := by
    rw [badSlots, Fintype.card_subtype, expect_eq_sum_div_card, card_univ, ← sum_boole]
    simp only [fail, ite_not]
  rw [he]
  have h (π : Arrangement m) : (𝔼 w : Word n (m*3), fail (w ∘ π)) =
      𝔼 F : Slots n m, fail F := by
    exact Fintype.expect_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Letter n))) _ _
      (fun _ => rfl)
  unfold badMatching
  rw [expect_comm]
  simp only [h, expect_const univ_nonempty]

/-- The word obeys exponential and mixed-frequency bounds. -/
def Typical (w : Word n k) (b M : ℝ) (K : ℕ) (δ : ℝ) : Prop :=
  stat w (expWeight b) ≤ M*n ∧ ∀ p ∈ square K,
    stat w (cell p.1 p.2) ≤ n * (freq p.1 * freq p.2 + δ)

private def violation (w : Word n k) (δ : ℝ) (p : ℕ × ℕ) : ℝ :=
  (stat w (cell p.1 p.2) - n * (freq p.1 * freq p.2)) ^ 2 / ((n:ℝ)*δ)^2

private def cost (w : Word n k) (b M : ℝ) (K : ℕ) (δ : ℝ) : ℝ :=
  stat w (expWeight b) / (M*n) + ∑ p ∈ square K, violation w δ p

private theorem cost_le [NeZero n] {k : ℕ} {b M : ℝ} {K : ℕ} {δ : ℝ}
    (hb : 1 ≤ b) (hM : 0 < M) (hδ : 0 < δ) (hk : (k : ℝ) ≤ q * n) (hl : q * n ≤ (k : ℝ) + 3) :
    (𝔼 w : Word n k, cost w b M K δ) ≤ Real.exp (q*(b-1))/M +
      (square K).card * (1280 / δ^2) / (n : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  unfold cost
  rw [expect_add_distrib, expect_sum_comm]
  apply add_le_add
  · simp only [div_eq_mul_inv, ← expect_mul]
    refine (mul_le_mul_of_nonneg_right (expWeight_bound hb hk) (by positivity)).trans ?_
    field_simp
    exact le_rfl
  · have h (p : ℕ × ℕ) : (𝔼 w : Word n k, violation w δ p) ≤ (1280 / δ^2) / n := by
      unfold violation
      simp only [div_eq_mul_inv, ← expect_mul]
      refine (mul_le_mul_of_nonneg_right (mean_square p.1 p.2 hk hl) (by positivity)).trans ?_
      field_simp
      exact le_rfl
    refine (sum_le_sum fun p _ => h p).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_div_assoc]

private theorem pointwise [NeZero n] {w : Word n (m * 3)} {b M : ℝ} {K : ℕ} {δ ε : ℝ}
    (hb : 1 ≤ b) (hM : 0 < M) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (h : Typical w b M K δ → badMatching w ≤ ε) :
    badMatching w ≤ ε + cost w b M K δ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have he : 0 ≤ stat w (expWeight b) := by
    apply sum_nonneg
    intro _ _
    exact pow_nonneg (zero_le_one.trans hb) _
  have h₀ : 0 ≤ stat w (expWeight b) / (M*n) := div_nonneg he (by positivity)
  have hv (p) : 0 ≤ violation w δ p := by unfold violation; positivity
  have h₁ := sum_nonneg (s := square K) (fun p _ => hv p)
  by_cases ht : Typical w b M K δ
  · exact (h ht).trans (le_add_of_nonneg_right (add_nonneg h₀ h₁))
  refine (badMatching_le w).trans (le_add_of_nonneg_of_le hε ?_)
  unfold cost
  by_cases hs : stat w (expWeight b) ≤ M*n
  · obtain ⟨p,hp,hbad⟩ : ∃ p ∈ square K,
        n * (freq p.1 * freq p.2 + δ) < stat w (cell p.1 p.2) := by
      by_contra! hh
      exact ht ⟨hs,hh⟩
    apply le_add_of_nonneg_of_le h₀
    refine le_trans ?_ (single_le_sum (f := violation w δ) (fun p _ => hv p) hp)
    rw [violation, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact le_add_of_le_of_nonneg ((one_le_div (by positivity)).mpr (not_le.mp hs).le) h₁

/-- Number of clauses at density 3.52 rounded down. -/
def lengthAt (n : ℕ) : ℕ := ⌊(352 / 100 : ℝ) * n⌋₊

private theorem length_bounds (n : ℕ) : ((lengthAt n * 3 : ℕ) : ℝ) ≤ q * n ∧
    q * n ≤ ((lengthAt n * 3 : ℕ) : ℝ) + 3 := by
  have h := Nat.floor_le (by positivity : 0 ≤ (352 / 100 : ℝ) * n)
  have h' := Nat.lt_floor_add_one ((352 / 100 : ℝ) * n)
  unfold q lengthAt
  push_cast
  constructor <;> linarith

/-- Uniformly small failure on suitable typical sets for all large populations. -/
def UniformSuccess (b : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ w : Word n (lengthAt n * 3),
      Typical w b M K δ → badMatching w ≤ ε

-- For `b ≥ 1`, uniform success on typical words implies vanishing slot failure at density 3.52.
theorem tendsto_badSlots {b : ℝ} (hb : 1 ≤ b) (h : UniformSuccess b) :
    Tendsto (fun n : ℕ => badSlots n (lengthAt n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _))
  intro ε hε
  let M := Real.exp (q*(b-1)) / (ε/3)
  have hM : 0 < M := by unfold M; positivity
  have hval : Real.exp (q*(b-1))/M = ε/3 := by unfold M; field_simp
  obtain ⟨K,δ,hδ,hh⟩ := h M hM (ε/3) (by positivity)
  have ht : Tendsto (fun n : ℕ => (square K).card * (1280 / δ^2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hh, eventually_ge_atTop 1, (tendsto_order.mp ht).2 (ε/3) (by positivity)] with
    n hgood hn hsmall
  have : NeZero n := ⟨by omega⟩
  rw [badSlots_eq]
  have he := expect_le_expect (s := univ)
    (fun w _ => pointwise hb hM hδ (by positivity : 0 ≤ ε/3) (hgood w))
  rw [expect_add_distrib, expect_const univ_nonempty] at he
  have hc := cost_le (K := K) hb hM hδ (length_bounds n).1 (length_bounds n).2
  rw [hval] at hc
  exact he.trans_lt (by linarith)

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Occupancy

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Transitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grouping the exposure averages by clause size and signed variable
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Occupancy
open scoped BigOperators

variable {n : ℕ}

namespace Census

/-- Number of tokens in the two queues. -/
def waiting (x : Census n) : ℕ := x.q false + x.q true

/-- Sum a quantity over all the free tokens. -/
def weighted (x : Census n) (f : Fin n → Bool → ℝ) : ℝ :=
  ∑ v, ∑ b, (x.d v b : ℝ) * f v b

/-- Total number of tokens, pending and free. -/
def supply (x : Census n) : ℕ := x.waiting + ∑ v, ∑ b, x.d v b

/-- Equality of the position and token counts in the census. -/
def Balanced (x : Census n) : Prop := x.mass = x.supply

/-- There are neither pending occurrences nor positions in retired clauses. -/
def Quiet (x : Census n) : Prop := x.waiting = 0 ∧ x.trash = 0

/-- Decrement one free degree and enqueue the chosen truth value for that occurrence. -/
def solo (x : Census n) (v : Fin n) (b c : Bool) : Census n :=
  { x with d := x.dec v b, q := fun a => x.q a + if c = a then 1 else 0 }

end Census

namespace Board

variable {B : Board n}

open Classical in
-- On a proper board, group positions by retired, binary and ternary status.
theorem by_position (h : B.Proper) (f : ℕ → ℝ) :
    (∑ p : B.P, f (B.kind p)) = (B.dust : ℝ) * f 0 +
      2 * (B.clauses 2 : ℝ) * f 2 + 3 * (B.clauses 3 : ℝ) * f 3 := by
  classical
  have h₀ (k : ℕ) : (∑ p : B.P,
      if B.live (B.clause p) ∧ B.arity (B.clause p) = k then (1 : ℝ) else 0) =
      (k : ℝ) * (B.clauses k : ℝ) := by
    rw [← sum_fiberwise univ B.clause]
    unfold clauses
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have hcard : #{p | B.clause p = c} = B.arity c := by
      unfold Frame.arity; rw [sum_boole, Nat.cast_id]
    by_cases hc : B.live c ∧ B.arity c = k
    · have he : (∑ p ∈ univ.filter (fun p => B.clause p = c),
          if B.live (B.clause p) ∧ B.arity (B.clause p) = k then (1 : ℝ) else 0) =
          ∑ _p ∈ univ.filter (fun p => B.clause p = c), (1 : ℝ) := by
        refine sum_congr rfl fun p hp => ?_
        simp [(mem_filter.mp hp).2,hc]
      rw [he,sum_const,hcard,hc.2]
      simp [hc]
    · have hz : (∑ p ∈ univ.filter (fun p => B.clause p = c),
          if B.live (B.clause p) ∧ B.arity (B.clause p) = k then (1 : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun p hp => ?_
        simp [(mem_filter.mp hp).2,hc]
      rw [hz]; simp [hc]
  have ha := h₀ 2
  have hb := h₀ 3
  norm_num only [Nat.cast_ofNat] at ha hb
  rw [← ha, ← hb, dust]
  push_cast
  rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : B.live (B.clause p)
  · rcases h _ hp with h'|h' <;> simp [kind,hp,h']
  · simp [kind,hp]

-- On a proper board, `mass` counts the available positions.
theorem Proper.mass_eq (h : B.Proper) : B.snap.mass = B.size := by
  have he := by_position h (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  suffices (B.snap.mass : ℝ) = (B.size : ℝ) by exact_mod_cast this
  simp only [Census.mass,snap,size,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

-- The sum over tokens splits into pending and free counts.
theorem by_token (B : Board n) (f : Fin n → Bool → ℝ) (z : ℝ) :
    (∑ t, if B.mark t = none then f (B.label t).1 (B.label t).2 else z) =
    B.snap.weighted f + (B.snap.waiting : ℝ) * z := by
  simp only [Census.weighted,Census.waiting,snap,pending,deg, Nat.cast_sum, Nat.cast_add,
    Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_mul,add_mul]
  rw [show (∑ v, ∑ b, ∑ t : B.T,
      (if B.mark t = none ∧ B.label t = (v,b) then (1 : ℝ) else 0) * f v b) =
      ∑ t : B.T, ∑ v, ∑ b, (if B.mark t = none ∧ B.label t = (v,b) then (1 : ℝ) else 0) * f v b by
    simp_rw [sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset B.T))]
    rw [sum_comm]]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rcases h : B.label t with ⟨v,b⟩
  cases hm : B.mark t with
  | none =>
    cases b <;> simp [ite_mul, zero_mul]
  | some b => cases b <;> simp

-- The free and pending tokens together account for every position.
theorem supply_eq (B : Board n) : B.snap.supply = B.size := by
  have he := by_token B (fun _ _ => 1) 1
  simp only [ite_self,sum_const,card_univ,nsmul_eq_mul,mul_one,Census.weighted] at he
  rw [Census.supply,add_comm,size,B.balanced]
  exact_mod_cast he.symm

-- Equal numbers of tokens and positions in the count representation.
theorem Proper.balanced (h : B.Proper) : B.snap.Balanced := h.mass_eq.trans (B.supply_eq.symm)

-- A zero dust count implies cleanliness.
theorem clean_of_zero (h : B.dust = 0) : B.Clean := by
  classical
  intro p
  by_contra hp
  rw [dust, Fintype.sum_eq_add_sum_subtype_ne _ p] at h
  simp [hp] at h

-- With no pending tokens every mark is free.
theorem free_of_zero (h : B.snap.waiting = 0) (t : B.T) : B.mark t = none := by
  classical
  simp only [Census.waiting,snap,pending] at h
  rw [Fintype.sum_eq_add_sum_subtype_ne _ t,
    Fintype.sum_eq_add_sum_subtype_ne (fun x => if B.mark x = some true then 1 else 0) t] at h
  cases he : B.mark t with
  | none => rfl
  | some b => cases b <;> simp [he] at h

-- Every nonempty pending queue supplies a token with that mark.
theorem pending_pos {b : Bool} (h : 0 < B.pending b) : ∃ t, B.mark t = some b := by
  simpa [pending, sum_boole,card_pos,Finset.Nonempty] using h

-- A positive dust count supplies a retired slot.
theorem dust_pos (h : 0 < B.dust) : ∃ p, ¬B.live (B.clause p) := by
  by_contra! he
  exact h.ne' (clean_dust he)

/-- Keep exactly the live clauses of a clean board and forget its marks. -/
def close (B : Board n) (hc : B.Clean) : Frame n := by
  classical
  exact { C := {c : B.C // B.live c}
          P := B.P
          T := B.T
          clause := fun p => ⟨B.clause p,hc p⟩
          label := B.label
          balanced := B.balanced }

-- The live arity counts of a closed board are unchanged.
private theorem close_arity (hc : B.Clean) (c : (B.close hc).C) :
    (B.close hc).arity c = B.arity c.val := by
  classical
  rcases c with ⟨y,hy⟩
  unfold Frame.arity
  exact sum_congr rfl fun p _ => by
    simp only [close, Subtype.mk.injEq]

-- Closing a clean proper board gives a valid frame.
theorem Proper.close_valid (h : B.Proper) (hc : B.Clean) : (B.close hc).Valid := by
  intro c
  rw [close_arity]
  exact h _ c.property

-- On a clean board, closing preserves the live clause counts.
theorem close_counts (hc : B.Clean) (k : ℕ) : (B.close hc).num k = B.clauses k := by
  classical
  unfold Frame.num clauses
  push_cast
  simp only [close_arity]
  let f := fun c : B.C => if B.arity c = k then (1 : ℝ) else 0
  have he := sum_subtype (univ.filter B.live) (p := B.live) (F := (B.close hc).cfin)
    (fun _ => by simp) f
  rw [sum_filter] at he
  exact he.symm.trans (sum_congr rfl fun c _ => by by_cases hh : B.live c <;> simp [f,hh])

-- With no dust or pending tokens, failure of the closed frame bounds the board risk from above.
theorem risk_close (g : Bool) (hc : B.Clean) (hw : B.snap.waiting = 0) :
    B.risk g ≤ (B.close hc).failure := by
  classical
  let e : (B.P ≃ B.T) ≃ ((B.close hc).P ≃ (B.close hc).T) := Equiv.refl _
  have he : (B.close hc).failure = 𝔼 π : B.P ≃ B.T, (B.close hc).loss π :=
    (Fintype.expect_equiv e (fun π => (B.close hc).loss π) _ (fun _ => rfl)).symm
  rw [he,risk]
  refine expect_le_expect fun π _ => ?_
  have hs : (B.close hc).Holds π → B.Finish π g (fun _ => False) := by
    rintro ⟨a,ha⟩
    refine Or.inl ⟨a,fun c h _ => ?_⟩
    obtain ⟨p,hp,hx⟩ := ha ⟨c,h⟩
    refine ⟨p,congrArg Subtype.val hp,?_⟩
    simp only [Lit,free_of_zero hw,↓reduceIte]
    exact hx
  unfold cost Frame.loss
  split_ifs <;> simp_all

end Board

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

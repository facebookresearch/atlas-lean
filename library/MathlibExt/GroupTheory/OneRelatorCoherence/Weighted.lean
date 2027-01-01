/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus

/-!
# Weighted Magnus rewriting
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.Weighted

open FreeGroup MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus

variable {X : Type*} (S : Set X) [DecidablePred (· ∈ S)] (w : X → ℤ)

-- Sign attached to a letter or its inverse.
def sg (b : Bool) : ℤ := if b then 1 else -1

-- Total signed weight of the letters in a word.
def wt : List (X × Bool) → ℤ
  | [] => 0
  | (x, b) :: L => sg b * w x + wt L

-- Keep the letters outside S, recording the height at the start of the oriented edge.
def rew : ℤ → List (X × Bool) → List (({x : X // x ∉ S} × ℤ) × Bool)
  | _, [] => []
  | h, (x, b) :: L =>
    if hx : x ∈ S then rew (h + sg b * w x) L
    else ((⟨x, hx⟩, if b then h else h - w x), b) :: rew (h + sg b * w x) L

-- Weights add under concatenation.
theorem wt_append (L₁ L₂ : List (X × Bool)) : wt w (L₁ ++ L₂) = wt w L₁ + wt w L₂ := by
  induction L₁ with
  | nil => simp [wt]
  | cons p L ih => obtain ⟨x, b⟩ := p; simp only [List.cons_append, wt, ih]; ring

-- Concatenation shifts the starting height of the second word by the first weight.
theorem rew_append (h : ℤ) (L₁ L₂ : List (X × Bool)) :
    rew S w h (L₁ ++ L₂) = rew S w h L₁ ++ rew S w (h + wt w L₁) L₂ := by
  induction L₁ generalizing h with
  | nil => simp [rew, wt]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    by_cases hx : x ∈ S
    · simp only [List.cons_append, rew, hx, dite_true, wt, ih, add_assoc]
    · simp only [List.cons_append, rew, hx, dite_false, wt, ih, add_assoc]

-- The length loss is the number of occurrences of letters of S.
theorem length_rew (h : ℤ) (L : List (X × Bool)) :
    (rew S w h L).length + L.countP (fun p => p.1 ∈ S) = L.length := by
  induction L generalizing h with
  | nil => simp [rew]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    have := ih (h + sg b * w x)
    by_cases hx : x ∈ S
    · simp only [rew, hx, dite_true, List.length_cons, List.countP_cons, decide_true, ite_true]
      omega
    · simp only [rew, hx, dite_false, List.length_cons, List.countP_cons, decide_false,
        Bool.false_eq_true, ite_false]
      omega

-- A letter outside S still occurs with the same sign at some height.
theorem exists_mem_rew (h : ℤ) (L : List (X × Bool)) (x : X) (hx : x ∉ S) (b : Bool)
    (hL : (x, b) ∈ L) : ∃ k, ((⟨x, hx⟩, k), b) ∈ rew S w h L := by
  induction L generalizing h with
  | nil => simp at hL
  | cons p L ih =>
    obtain ⟨y, c⟩ := p
    rcases List.mem_cons.mp hL with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact ⟨_, by simp only [rew, hx, dite_false]; exact List.mem_cons_self⟩
    · obtain ⟨k, hk⟩ := ih (h + sg c * w y) h1
      refine ⟨k, ?_⟩
      by_cases hy : y ∈ S
      · simp only [rew, hy, dite_true]; exact hk
      · simp only [rew, hy, dite_false]; exact List.mem_cons_of_mem _ hk

private theorem mem_of_mem_rew (h : ℤ) (L : List (X × Bool)) (q) (hq : q ∈ rew S w h L) :
    ((q.1.1 : X), q.2) ∈ L := by
  induction L generalizing h with
  | nil => simp [rew] at hq
  | cons p L ih =>
    obtain ⟨y, c⟩ := p
    by_cases hy : y ∈ S
    · simp only [rew, hy, dite_true] at hq
      exact List.mem_cons_of_mem _ (ih _ hq)
    · simp only [rew, hy, dite_false] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ hq)

private def start (q : ({x : X // x ∉ S} × ℤ) × Bool) : ℤ := if q.2 then q.1.2 else q.1.2 + w q.1.1

private theorem start_head (y : X) (hy : y ∈ S) (b : Bool) (L : List (X × Bool))
    (hS : ∀ p ∈ L, p.1 ∈ S → p.1 = y) (hL : IsReduced ((y, b) :: L)) (h : ℤ)
    (q) (hq : q ∈ (rew S w h ((y, b) :: L)).head?) :
    ∃ m : ℕ, 0 < m ∧ start S w q = h + m * (sg b * w y) := by
  induction L generalizing h b with
  | nil => simp [rew, hy] at hq
  | cons p L ih =>
    obtain ⟨x, c⟩ := p
    have e : rew S w h ((y, b) :: (x, c) :: L) = rew S w (h + sg b * w y) ((x, c) :: L) := by
      rw [rew, dite_eq_left hy]
    rw [e] at hq
    by_cases hx : x ∈ S
    · obtain rfl : x = y := hS (x, c) List.mem_cons_self hx
      have hbc : b = c := (isReduced_cons_cons.mp hL).1 rfl
      subst hbc
      obtain ⟨m, hm, h1⟩ := ih b (fun p hp => hS p (List.mem_cons_of_mem _ hp))
        (isReduced_cons_cons.mp hL).2 _ hq
      exact ⟨m + 1, by omega, by rw [h1]; push_cast; ring⟩
    · simp only [rew, hx, dite_false, List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      subst hq
      refine ⟨1, one_pos, ?_⟩
      cases c <;> simp [start]

private theorem isReduced_rew (y : X) (hy : y ∈ S) (hw : w y ≠ 0) (L : List (X × Bool))
    (hS : ∀ p ∈ L, p.1 ∈ S → p.1 = y) (hL : IsReduced L) (h : ℤ) :
    IsReduced (rew S w h L) := by
  induction L generalizing h with
  | nil => simp [rew]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    have hL' : IsReduced L := hL.tail
    have hS' : ∀ p ∈ L, p.1 ∈ S → p.1 = y := fun p hp => hS p (List.mem_cons_of_mem _ hp)
    by_cases hx : x ∈ S
    · simp only [rew, hx, dite_true]
      exact ih hS' hL' _
    · simp only [rew, hx, dite_false]
      unfold FreeGroup.IsReduced
      rw [List.isChain_cons]
      refine ⟨fun q hq => ?_, ih hS' hL' _⟩
      intro hxq
      by_contra hne
      -- the next letter starts at the height reached after `(x, b)`
      have hst : start S w q = h + sg b * w x := by
        obtain ⟨⟨z, k⟩, c⟩ := q
        simp only at hxq hne
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxq
        cases b <;> cases c <;> simp [start, sg] at hne ⊢
        ring
      rcases L with _ | ⟨⟨z, c⟩, L⟩
      · simp [rew] at hq
      · by_cases hz : z ∈ S
        · obtain rfl : z = y := hS' (z, c) List.mem_cons_self hz
          obtain ⟨m, hm, h1⟩ := start_head S w z hz c L
            (fun p hp => hS' p (List.mem_cons_of_mem _ hp)) hL' _ q hq
          rw [hst] at h1
          have h2 : (m : ℤ) * (sg c * w z) = 0 := by linarith
          rcases mul_eq_zero.mp h2 with h3 | h3
          · exact hm.ne' (by exact_mod_cast h3)
          · rcases mul_eq_zero.mp h3 with h4 | h4
            · cases c <;> simp [sg] at h4
            · exact hw h4
        · simp only [rew, hz, dite_false, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hq
          subst hq
          have hxz : x = z := by
            have := congrArg (fun p => (p.1 : X)) hxq
            simpa using this
          exact hne ((isReduced_cons_cons.mp hL).1 hxz)

-- For a word of total weight zero, rewriting preserves cyclic reduction when the only letters
-- removed are occurrences of one distinguished generator of nonzero weight.
theorem isCyclicallyReduced_rew (y : X) (hy : y ∈ S) (hw : w y ≠ 0) (L : List (X × Bool))
    (hS : ∀ p ∈ L, p.1 ∈ S → p.1 = y) (hL : IsCyclicallyReduced L) (h0 : wt w L = 0) (h : ℤ) :
    IsCyclicallyReduced (rew S w h L) := by
  apply isCyclicallyReduced_of_isReduced_append_self
  have := isReduced_rew S w y hy hw (L ++ L) (fun p hp => by
    rcases List.mem_append.mp hp with hp | hp <;> exact hS p hp) (isReduced_append_self hL) h
  rwa [rew_append, h0, add_zero] at this

section Identity

variable {G : Type*} [Group G] (π : FreeGroup X →* G) (p : ℤ → G) (y : X)
  (hp : ∀ h, p h * π (FreeGroup.of y) = p (h + w y))
  (γ : FreeGroup ({x : X // x ∉ S} × ℤ) →* G)
  (hγ : ∀ q, γ (FreeGroup.of q) = p q.2 * π (FreeGroup.of q.1) * (p (q.2 + w q.1))⁻¹)

-- Evaluation of a rewritten word with the chosen paths between heights.
include hp hγ in
theorem rew_identity (L : List (X × Bool)) (hS : ∀ q ∈ L, q.1 ∈ S → q.1 = y) (h : ℤ) :
    γ (FreeGroup.mk (rew S w h L)) * p (h + wt w L) = p h * π (FreeGroup.mk L) := by
  induction L generalizing h with
  | nil => simp [rew, wt, ← FreeGroup.one_eq_mk]
  | cons q L ih =>
    obtain ⟨x, b⟩ := q
    replace ih := ih fun q hq => hS q (List.mem_cons_of_mem _ hq)
    conv_rhs => rw [← List.singleton_append, ← FreeGroup.mul_mk, _root_.map_mul]
    rw [wt, ← add_assoc]
    by_cases hx : x ∈ S
    · obtain rfl : x = y := hS (x, b) List.mem_cons_self hx
      simp only [rew, hx, dite_true]
      rw [ih, ← mul_assoc]
      congr 1
      cases b with
      | true =>
        change _ = p h * π (FreeGroup.of x)
        rw [hp h]; simp [sg]
      | false =>
        change _ = p h * π (FreeGroup.of x)⁻¹
        rw [_root_.map_inv, eq_mul_inv_iff_mul_eq, hp]
        congr 1; simp [sg]
    · simp only [rew, hx, dite_false]
      rw [← List.singleton_append, ← FreeGroup.mul_mk, _root_.map_mul, mul_assoc, ih,
        ← mul_assoc, ← mul_assoc]
      congr 1
      cases b with
      | true =>
        change γ (FreeGroup.of _) * _ = p h * π (FreeGroup.of x)
        rw [hγ]
        simp [sg]
      | false =>
        change γ (FreeGroup.of _)⁻¹ * _ = p h * π (FreeGroup.of x)⁻¹
        rw [_root_.map_inv, hγ, _root_.map_inv]
        simp [sg, sub_eq_add_neg, mul_assoc]

end Identity

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.Weighted

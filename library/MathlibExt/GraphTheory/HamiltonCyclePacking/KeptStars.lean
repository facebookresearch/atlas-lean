/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.KeptQuantiles
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LateRegular

import MathlibExt.GraphTheory.HamiltonCyclePacking.LogMoments
import MathlibExt.GraphTheory.HamiltonCyclePacking.LocalLemma
import MathlibExt.GraphTheory.HamiltonCyclePacking.Gap
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialTail
import Mathlib.Tactic

/-!
# Low retained degrees in stars of a fixed host
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {α : Type*} [DecidableEq α] {E F H : Finset α} {p : ℝ} {n m t : ℕ}

/- The counts on disjoint sets are independent. -/
private theorem pr_small_product (h : Disjoint F H) (t : ℕ) :
    pr E p (fun S => #(S ∩ F) ≤ t ∧ #(S ∩ H) ≤ t) =
      pr E p (fun S => #(S ∩ F) ≤ t) * pr E p (fun S => #(S ∩ H) ≤ t) := by
  classical
  rw [pr_eq_ex, pr_eq_ex, pr_eq_ex, ← ex_mul_of_disjoint _ _ h]
  · refine ex_congr fun S _ => ?_
    by_cases h1 : #(S ∩ F) ≤ t <;> simp [h1]
  · intro S; simp
  · intro S; simp

/-- For `0 ≤ p ≤ 1`, two `m`-element subsets of `E` sharing at most one element both have selected
count at most `t` with probability at most the square of `binC m p (t + 1)`. -/
theorem pr_small_product_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : #(F ∩ H) ≤ 1)
    (hf : F ⊆ E) (hh : H ⊆ E) (ht : #F = m) (ht' : #H = m) (t : ℕ) :
    pr E p (fun S => #(S ∩ F) ≤ t ∧ #(S ∩ H) ≤ t) ≤ binC m p (t + 1) ^ 2 := by
  have hd : Disjoint (F \ H) H := sdiff_disjoint
  refine le_trans (pr_mono (B := fun S => #(S ∩ (F \ H)) ≤ t ∧ #(S ∩ H) ≤ t) h0 h1
    (fun S _ hs => ⟨(card_le_card (inter_subset_inter Subset.rfl sdiff_subset)).trans hs.1,
      hs.2⟩)) ?_
  rw [pr_small_product hd, sq]
  have hF : pr E p (fun S => #(S ∩ F) ≤ t + 1) = binC m p (t + 1) := by
    rw [pr_card_inter_le hf, ht]
  have hH : pr E p (fun S => #(S ∩ H) ≤ t + 1) = binC m p (t + 1) := by
    rw [pr_card_inter_le hh, ht']
  refine mul_le_mul (le_trans (pr_mono h0 h1 ?_) hF.le)
    (le_trans (pr_mono h0 h1 (fun _ _ h => h.trans (Nat.le_succ _))) hH.le)
    (pr_nonneg h0 h1) (by rw [← hF]; exact pr_nonneg h0 h1)
  intro S _ hs
  have h2 : S ∩ F ⊆ (S ∩ (F \ H)) ∪ (F ∩ H) := by
    intro x hx
    simp only [mem_union, mem_inter, mem_sdiff] at hx ⊢
    tauto
  exact (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add hs h))

/-- For `0 ≤ p ≤ 1`, if each of `n` sets of size `m` in `E` meets at most `D` sets of the family
and `n * binC m p t > 0`, all selected counts exceed `t` with probability at most
`D / (n * binC m p t)`. -/
theorem pr_no_small_stars {D : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (F : Fin n → Finset α) (hF : ∀ v, F v ⊆ E) (hm : ∀ v, #(F v) = m)
    (hd : ∀ v, (#{w | ¬ Disjoint (F v) (F w)} : ℝ) ≤ D)
    (hb : 0 < (n : ℝ) * binC m p t) :
    pr E p (fun S => ∀ v, t < #(S ∩ F v)) ≤ D / (n * binC m p t) := by
  classical
  let b := binC m p t
  let P (v : Fin n) (S : Finset α) := #(S ∩ F v) ≤ t
  let Z (S : Finset α) : ℝ := ∑ v, if P v S then 1 else 0
  let μ := n * b
  have hb' : 0 ≤ b := binC_mono_nonneg h0 h1 _
  have hP (v) : pr E p (P v) = b := by unfold P b; rw [pr_card_inter_le (hF v), hm v]
  have hZ : ex E p Z = μ := by
    unfold Z
    rw [ex_sum]
    have h2 (v) : ex E p (fun S => if P v S then 1 else 0) = b :=
      (ex_ite_eq_pr _ _ (P v)).trans (hP v)
    simp [h2, μ]
  have hZ2 : ex E p (fun S => Z S ^ 2) ≤ D * μ + μ ^ 2 := by
    have h2 : ∀ S, Z S ^ 2 = ∑ u, ∑ v, if P u S ∧ P v S then (1 : ℝ) else 0 := by
      intro S
      simp only [Z, sq, sum_mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases h1 : P u S <;> by_cases h2 : P v S <;> simp [h1, h2]
    simp only [h2]
    rw [ex_sum]
    refine le_trans (sum_le_sum (g := fun _ => D * b + n * b ^ 2) fun u _ => ?_) ?_
    · rw [ex_sum]
      have h3 (v) : pr E p (fun S => P u S ∧ P v S) ≤
          (if ¬ Disjoint (F u) (F v) then b else 0) + b ^ 2 := by
        by_cases h : Disjoint (F u) (F v)
        · rw [ite_eq_right (not_not.mpr h), zero_add, sq,
            show b * b = pr E p (P u) * pr E p (P v) by rw [hP, hP]]
          exact (pr_small_product h t).le
        · rw [ite_eq_left h]
          exact (pr_mono h0 h1 (fun S _ h => h.1) (B := P u)).trans
            ((hP u).le.trans (le_add_of_nonneg_right (sq_nonneg _)))
      refine le_trans (sum_le_sum fun v _ => (ex_ite_eq_pr E p
        (fun S => P u S ∧ P v S)).le.trans (h3 v)) ?_
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (hd u) hb') _
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold μ; exact le_of_eq (by ring)
  let A (S : Finset α) := ∀ v, t < #(S ∩ F v)
  have hkey : ex E p (fun S => μ ^ 2 * if A S then 1 else 0) ≤
      ex E p fun S => (Z S ^ 2 + (-(2 * μ)) * Z S) + μ ^ 2 := by
    refine ex_mono h0 h1 fun S _ => ?_
    by_cases hs : A S
    · have hz : Z S = 0 := sum_eq_zero fun v _ => ite_eq_right (not_le.mpr (hs v))
      rw [ite_eq_left hs, hz]; linarith
    · rw [ite_eq_right hs, mul_zero]; nlinarith [sq_nonneg (Z S - μ)]
  rw [ex_const_mul, ex_ite_eq_pr, ex_add, ex_add, ex_const_mul, ex_const, hZ] at hkey
  change pr E p A ≤ D / μ
  apply (le_div_iff₀ hb).mpr
  apply le_of_mul_le_mul_right _ (show 0 < μ from hb)
  linarith

variable {R G : Finset (Sym2 (Fin n))}

/-- The vertices reachable from `x` by at most `j` edges. -/
def hop (G : Finset (Sym2 (Fin n))) (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | j + 1 => (hop G x j).biUnion fun y => insert y ({v | s(y, v) ∈ G} : Finset (Fin n))

private theorem hop_self (G : Finset (Sym2 (Fin n))) (x : Fin n) (j : ℕ) : x ∈ hop G x j := by
  induction j with
  | zero => simp [hop]
  | succ j ih => exact mem_biUnion.mpr ⟨x, ih, mem_insert_self _ _⟩

private theorem hop_step {x y z : Fin n} {j : ℕ} (hy : y ∈ hop G x j) (hz : s(y, z) ∈ G) :
    z ∈ hop G x (j + 1) := mem_biUnion.mpr ⟨y, hy, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,
      hz⟩)⟩

/-- Under the degree bound `D`, at most `(D + 1) ^ j` vertices lie within `j` hops of a vertex. -/
theorem card_hop {D : ℝ} (hd : ∀ x, (#{v | s(x, v) ∈ G} : ℝ) ≤ D) (x : Fin n) (j : ℕ) :
    (#(hop G x j) : ℝ) ≤ (D + 1) ^ j := by
  have hd0 := (Nat.cast_nonneg (α := ℝ) _).trans (hd x)
  induction j with
  | zero => simp [hop]
  | succ j ih =>
    rw [hop, pow_succ]
    refine le_trans (Nat.cast_le.mpr card_biUnion_le) (le_trans ?_
      (mul_le_mul_of_nonneg_right ih (by positivity)))
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    have h1 := Nat.cast_le (α := ℝ) |>.mpr (card_insert_le v {p | s(v, p) ∈ G})
    push_cast at h1; linarith [hd v]

/-- In a loopless graph, `X` is apart if no two distinct members are within four hops. -/
theorem apart_of_hop {X : Finset (Fin n)} (hg : ∀ e ∈ G, ¬ e.IsDiag)
    (hs : ∀ x ∈ X, ∀ y ∈ X, y ∈ hop G x 4 → x = y) : Apart G X := by
  constructor
  · intro x hx y hy he
    have h := hs x hx y hy (hop_step (hop_self G x 3) he)
    exact hg _ he (by simp [h])
  · intro v
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, h1⟩ := mem_filter.mp hx
    obtain ⟨hy, h2⟩ := mem_filter.mp hy
    rw [Sym2.eq_swap] at h2
    exact hs x hx y hy (hop_step (hop_step (hop_self G x 2) h1) h2)
  · intro v
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, p, h1, h2⟩ := mem_filter.mp hx
    obtain ⟨hy, q, h3, h4⟩ := mem_filter.mp hy
    rw [Sym2.eq_swap] at h1 h2
    exact hs x hx y hy (hop_step (hop_step (hop_step (hop_step (hop_self G x 0) h2) h1) h3) h4)

end MathlibExt.GraphTheory.HamiltonCyclePacking

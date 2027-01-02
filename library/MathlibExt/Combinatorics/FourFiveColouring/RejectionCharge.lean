/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.WeightedHypergraphMoment
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Weighted rejection charges in a single round

An activated forbidden configuration can account for the rejection of any of its members.
Give each configuration the sum of its member weights. Double counting bounds its mean using
the maximum one-coordinate degree and the total weight, not the number of configurations
times the largest weight. Nonempty derivative bounds use unweighted link counts.
-/

@[expose] public section

namespace FourFiveColouring

namespace RejectionCharge

open Finset

private theorem interchange {E : Type*} [Fintype E] [DecidableEq E] (F : Finset (Finset E))
    (a : E → ℝ) : (∑ S ∈ F, ∑ e ∈ S, a e) = ∑ e, ((F.filter (e ∈ ·)).card : ℝ) * a e := by
  calc
    _ = ∑ S ∈ F, ∑ e, if e ∈ S then a e else 0 := sum_congr rfl fun S _ => by simp
    _ = _ := by rw [sum_comm]; simp only [← sum_filter, sum_const, nsmul_eq_mul]

/- The total mass of rejected coordinates is at most the mass of activated witness sets,
counting each witness with the sum of its coordinate weights. Every rejected coordinate must
belong to a fully activated witness and all coordinate weights must be nonnegative. -/
private theorem rejected_le {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (A D : Finset E)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hw : ∀ e ∈ D, ∃ S ∈ F, S ⊆ A ∧ e ∈ S) :
    (∑ e ∈ D, a e) ≤ ∑ S ∈ F with S ⊆ A, ∑ e ∈ S, a e := by
  calc
    _ ≤ ∑ e ∈ D, ∑ S ∈ F with S ⊆ A, if e ∈ S then a e else 0 := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨S,hS,hA,heS⟩ := hw e he
      exact (ite_eq_left (t := a e) (e := 0) heS).symm.le.trans
        (single_le_sum (f := fun U => if e ∈ U then a e else 0)
          (fun U _ => by split <;> first | exact ha e | exact le_rfl) (mem_filter.mpr ⟨hS,hA⟩))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun S _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp hj).2) (fun j _ _ => ha j)

/-- **Moment bound for weight carried by rejection witnesses.** Let $F$ be $k$-uniform with degree
at most $d\geq0$ and normalized nonempty links at most $L_j\geq0$. Assume every charged label lies
in a completed member of $F$ under a finite nonnegative law with inclusion masses $q^{|T|}$,
$q\geq0$. For nonnegative label weights bounded by $B\geq0$ with total at most $U$, the mass of
charged weight at least $t>0$ is at most $(\sum_{j=0}^k(kr)^j A_j/t)^r$ with $A_0=dUq^k$ and
$A_j=kBL_j$ otherwise.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω] (F : Finset (Finset E))
    {k : ℕ} (hk : ∀ S ∈ F, S.card = k) (X D : Ω → Finset E) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e)
    {B U d q t : ℝ} (hB : ∀ e, a e ≤ B) (hB₀ : 0 ≤ B) (hU : (∑ e, a e) ≤ U)
    (hd : ∀ e, ((F.filter (e ∈ ·)).card : ℝ) ≤ d) (hd₀ : 0 ≤ d) (hq : 0 ≤ q)
    (L : ℕ → ℝ) (hL : ∀ j ≤ k, 0 ≤ L j) (hlink : ∀ T : Finset E, T.Nonempty → T.card ≤ k →
      ((F.filter (T ⊆ ·)).card : ℝ) * q ^ (k - T.card) ≤ L T.card)
    (hwit : ∀ ω e, e ∈ D ω → ∃ S ∈ F, S ⊆ X ω ∧ e ∈ S)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hlaw : ∀ T : Finset E, (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card)
    (r : ℕ) (ht : 0 < t) :
    (∑ ω, if t ≤ ∑ e ∈ D ω, a e then w ω else 0) ≤
      ((∑ j ∈ range (k + 1), ((k * r : ℕ) : ℝ) ^ j *
        (if j = 0 then d * U * q ^ k else (k:ℝ) * B * L j)) / t) ^ r := by
  classical
  let b (S : Finset E) := ∑ e ∈ S, a e
  let M (j : ℕ) := if j = 0 then d * U * q ^ k else (k:ℝ) * B * L j
  have hU₀ := (sum_nonneg (s := univ) (fun e _ => ha e)).trans hU
  have hb (S : Finset E) (_ : S ∈ F) : 0 ≤ b S := sum_nonneg fun e _ => ha e
  have hb' (S : Finset E) (hS : S ∈ F) : b S ≤ (k:ℝ) * B := by
    exact (sum_le_sum (fun e (_ : e ∈ S) => hB e)).trans_eq (by simp [hk S hS])
  have hM (j : ℕ) (hj : j ≤ k) : 0 ≤ M j := by
    dsimp [M]; split
    · positivity
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB₀) (hL j hj)
  have links (T : Finset E) (hc : T.card ≤ k) :
      (∑ S ∈ F with T ⊆ S, b S) * q ^ (k - T.card) ≤ M T.card := by
    by_cases hem : T = ∅
    · subst T
      simp only [empty_subset, filter_true, card_empty, Nat.sub_zero, M, ite_true]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
      rw [show (∑ S ∈ F, b S) = _ from interchange F a]
      calc
        _ ≤ ∑ e, d * a e := sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hd e) (ha e)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hU hd₀
    · have hT := Finset.nonempty_iff_ne_empty.mpr hem
      have hn := (card_pos.mpr hT).ne'
      simp only [M, ite_eq_right hn]
      calc
        _ ≤ (∑ _S ∈ F with T ⊆ _S, (k:ℝ) * B) * q ^ (k - T.card) :=
          mul_le_mul_of_nonneg_right (sum_le_sum fun S hS => hb' S (mem_filter.mp hS).1)
            (pow_nonneg hq _)
        _ = (k:ℝ) * B * (((F.filter (T ⊆ ·)).card:ℝ) * q ^ (k - T.card)) := by simp; ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlink T hT hc) (mul_nonneg (Nat.cast_nonneg _) hB₀)
  refine le_trans ?_ (WeightedHypergraphMoment.upperTail_le F b hb X w hw hq hlaw hk M hM links
    r ht)
  refine sum_le_sum fun ω _ => ?_
  split <;> rename_i hh
  · rw [ite_eq_left (hh.trans (rejected_le F (X ω) (D ω) a ha (hwit ω)))]
  · split <;> first | exact hw ω | rfl

end RejectionCharge

end FourFiveColouring

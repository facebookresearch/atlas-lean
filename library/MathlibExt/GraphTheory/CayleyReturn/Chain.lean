/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Contraction
public import MathlibExt.GraphTheory.CayleyReturn.Displacement
public import MathlibExt.GraphTheory.CayleyReturn.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Descent through short commutators

The descent starts with `Steps S`, `Steps A`, `Steps B`, `q ≥ 1`, and `B ⊆ S ^ r`. Write
`D = 4 + 2 * l` and `C = A ^ (2 ^ n)`. The size and radius conditions are `|S ^ N| ≤ k < 2^l`,
`C * C ⊆ S ^ N`, and `r * D^(h+1) ≤ w ≤ N`. With `NoBox` on `S ^ (r * D^h)`,
`k² / (2 * q^(2^h)) < 1`, and `Moves A n (S ^ (h*w)) (allowance q h 0) (1 / (2*q)) s` for every
`s ∈ B`, the chain yields a pair of commuting elements whose cyclic subgroups have a product
covering `spanSteps B` by finitely many right translates.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

/-- The input bound at level `i` is `4^(h - i) * q^(2^h - 2^i)`, with both subtractions in the
natural numbers. -/
noncomputable def allowance (q : ℝ) (h i : ℕ) := (4 : ℝ) ^ (h - i) * q ^ (2 ^ h - 2 ^ i : ℕ)

private lemma allowance_succ {i h : ℕ} (hi : i < h) (q : ℝ) :
    2 * (2 * q ^ (2 ^ i : ℕ)) * allowance q h (i + 1) = allowance q h i := by
  have hp : 2 ^ (i+1) ≤ (2 : ℕ) ^ h := Nat.pow_le_pow_right (by decide) hi
  have he : 2 ^ h - 2 ^ i = 2 ^ i + (2 ^ h - 2 ^ (i+1)) := by
    rw [pow_succ] at hp ⊢
    omega
  unfold allowance
  rw [he, pow_add q, show h - i = h - (i+1) + 1 by omega, pow_succ]
  ring

variable {G : Type*} [Group G] [DecidableEq G] {S A B : Finset G}

/-- Let `S`, `A`, and `B` be finite inverse-closed sets containing the identity. Suppose
`q ≥ 1`, `B ⊆ S ^ r`, `|S ^ N| ≤ k < 2^l`, and `A ^ (2 ^ n) * A ^ (2 ^ n) ⊆ S ^ N`. Put
`D = 4 + 2 * l`. Assume `r * D^(h+1) ≤ w ≤ N`, `NoBox` on `S ^ (r * D^h)`, and
`k² / (2 * q^(2^h)) < 1`. If every `s ∈ B` satisfies
`Moves A n (S ^ (h*w)) (allowance q h 0) (1 / (2*q)) s`, then `PairCover (spanSteps B)` holds.
That is, there exist two commuting elements such that finitely many right translates of the
product of their cyclic subgroups cover `spanSteps B`. -/
theorem chain_cover (hs : Steps S) (ha : Steps A) (hb : Steps B)
    {k N n l r h w : ℕ} {q : ℝ} (hq : 1 ≤ q) (hc : B ⊆ S ^ r)
    (hcard : #(S ^ N) ≤ k) (hcount : k < 2 ^ l)
    (hsupp : A ^ (2 ^ n) * A ^ (2 ^ n) ⊆ S ^ N)
    (hcost : r * (4 + 2 * l) ^ (h + 1) ≤ w) (hw : w ≤ N)
    (hbox : NoBox (G := G) ↑(S ^ (r * (4 + 2 * l) ^ h) : Finset G))
    (hsmall : (k : ℝ) * (k * (1 / (2 * q ^ (2 ^ h : ℕ)))) < 1)
    (hm : ∀ s ∈ B, Moves A n (S ^ (h * w)) (allowance q h 0) (1 / (2 * q)) s) :
    PairCover (spanSteps B) := by
  let R (i : ℕ) := r * (4 + 2 * l) ^ i
  have hr (i : ℕ) (hi : i ≤ h) : R i * (4 + 2 * l) ≤ w := by
    refine le_trans ?_ hcost
    unfold R
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hq' : 0 < q := by linarith
  have aux (j i : ℕ) (hij : i + j = h) (T : Finset G) (ht : Steps T) (htc : T ⊆ S ^ R i)
      (htm : ∀ s ∈ T, Moves A n (S ^ (j*w)) (allowance q h i) (1 / (2 * q^(2^i : ℕ))) s) :
      LowRank ↑(S ^ R h : Finset G) (spanSteps T) := by
    induction j generalizing i T with
    | zero =>
      simp only [Nat.add_zero] at hij
      subst i
      exact Or.inl (finite_of_moves ha ht (hs.pow _).one (by simp [allowance])
        (by positivity) hsmall hsupp hcard htm)
    | succ j ih =>
      have hi : i < h := by omega
      have hc' : brackets T l ⊆ S ^ R (i+1) := by
        simpa only [R, pow_succ, mul_assoc] using brackets_cost ht htc l
      have hlen : R (i+1) * l ≤ N := by
        have he := hr (i+1) hi
        exact (Nat.mul_le_mul_left _ (show l ≤ 4 + 2 * l by omega)).trans (he.trans hw)
      have hsub : brackets T l ^ l ⊆ S ^ N := by
        refine (pow_subset_pow_left hc').trans ?_
        rw [← pow_mul]
        exact pow_subset_pow_right hs.one hlen
      have hcom := commutator_le_brackets ht
        ((card_le_card hsub).trans_lt (hcard.trans_lt hcount))
      have hsub' : T ⊆ S ^ R h := htc.trans (pow_subset_pow_right hs.one
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi.le)))
      refine LowRank.ascend hbox hsub' span_brackets_le hcom
        (ih (i+1) (by omega) _ (ht.brackets l) hc' ?_)
      have he : 1 ≤ 2 * q ^ (2 ^ i : ℕ) := by
        linarith [one_le_pow₀ (n := 2 ^ i) hq]
      have hlen' : R i * (l+3) + j*w ≤ (j+1)*w := by
        have he' := (Nat.mul_le_mul_left (R i) (show l+3 ≤ 4+2 * l by omega)).trans (hr i hi.le)
        rw [Nat.succ_mul]; omega
      have hh := moves_brackets hs ht htc he (by unfold allowance; positivity)
        (allowance_succ hi q).le hlen' htm
      have herr : 2 / (2 * q ^ (2 ^ i : ℕ)) ^ 2 = 1 / (2 * q ^ (2 ^ (i+1) : ℕ)) := by
        rw [pow_succ 2 i, pow_mul]
        ring
      rw [herr] at hh
      exact hh
  exact (aux h 0 (by simp) B hb (by simpa [R]) (by simpa using hm)).pair

end MathlibExt.GraphTheory.CayleyReturn

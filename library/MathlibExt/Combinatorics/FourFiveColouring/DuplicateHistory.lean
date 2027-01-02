/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.DuplicateCharge
public import MathlibExt.Combinatorics.FourFiveColouring.DuplicateTail
public import MathlibExt.Combinatorics.FourFiveColouring.HistoryUnion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! A single historical activation envelope controls residual multiplicities for every round. -/

@[expose] public section

namespace FourFiveColouring

namespace DuplicateDiagrams

open Finset HistoryUnion

/-- **Uniform excess of original pair witnesses.** At one root of a four-uniform conflict system,
suppose all $j$-pin triple links have size at most $Ld^{3-j}$ for $0\leq j\leq3$, improved by a
factor $n$ for $j=1,2$, with $L,d,n>0$. Suppose every old set lies in an envelope with inclusion
masses $q^{|P|}$ under nonnegative weights, $q\geq0$, $qd\leq Q$, $Q\geq1$. In any of the
histories the original witness count exceeds the distinct pair count by more than $2C(L,Q)d/\sqrt
n$ with total mass at most $2n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem excess_any_round {E Ω I : Type*} [DecidableEq E] [Fintype Ω] (C : Finset (Finset E))
    (hC : ∀ S ∈ C, S.card = 4) (e : E) (c : ℕ → ℕ)
    (hc : ∀ P, (link (triples C e) P).card ≤ c P.card) {L d n : ℕ}
    (hL : 0 < L) (hd : 0 < d) (hn : 0 < n) (hcap : ∀ j ≤ 3, c j ≤ L * d ^ (3 - j))
    (hsave : ∀ j, 1 ≤ j → j ≤ 2 → c j * n ≤ L * d ^ (3 - j))
    (M H : I → Ω → Finset E) (X : Ω → Finset E) (hdom : ∀ i ω, M i ω ⊆ X ω)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {q Q : ℝ} (hq : 0 ≤ q) (hQ : 1 ≤ Q)
    (hprob : q * d ≤ Q) (hlaw : ∀ P : Finset E, (∑ ω, if P ⊆ X ω then w ω else 0) = q ^ P.card) :
    mass w (fun ω => ∃ i, ((RootedPairs.pairs C (M i ω) (H i ω) e).card : ℝ) +
      2 * (cost L Q * d / Real.sqrt n) < (RootedPairs.originals C (M i ω) (H i ω) e).card) ≤
        2 / (n : ℝ) ^ 10 := by
  classical
  let F := triples C e
  let θ := cost L Q * d / Real.sqrt n
  let v (k : ℕ) (S : Finset E) : ℝ := ((rows F k).filter (fun u => need u ⊆ S)).card
  have tails (k : ℕ) (hk : k = 3 ∨ k = 4) :
      (∑ ω, if θ ≤ v k (X ω) then w ω else 0) ≤ 1 / (n : ℝ) ^ 10 :=
    collision_tail F (triples_uniform C hC e) c hc hL hd hn hk hcap hsave X X
      (fun _ => Subset.rfl) w hw hq hQ hprob hlaw
  have mono (k : ℕ) (i : I) (ω : Ω) : v k (M i ω) ≤ v k (X ω) := by
    apply Nat.cast_le.mpr (card_le_card ?_)
    exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans (hdom i ω)⟩
  have hit (i : I) (ω : Ω)
      (h : ((RootedPairs.pairs C (M i ω) (H i ω) e).card : ℝ) + 2 * θ <
        (RootedPairs.originals C (M i ω) (H i ω) e).card) : θ ≤ v 3 (X ω) ∨ θ ≤ v 4 (X ω) := by
    have charge : ((RootedPairs.originals C (M i ω) (H i ω) e).card : ℝ) ≤
        (RootedPairs.pairs C (M i ω) (H i ω) e).card + v 3 (M i ω) + v 4 (M i ω) := by
      dsimp [v,F]
      exact_mod_cast originals_le C hC (M i ω) (H i ω) e
    by_contra! hh
    linarith only [charge,h,hh.1,hh.2,mono 3 i ω,mono 4 i ω]
  unfold mass
  calc
    _ ≤ ∑ ω, ((if θ ≤ v 3 (X ω) then w ω else 0) + (if θ ≤ v 4 (X ω) then w ω else 0)) := by
      apply sum_le_sum
      intro ω _
      split
      · rename_i h
        obtain ⟨i,hi⟩ := h
        rcases hit i ω hi with ha | hb
        · rw [ite_eq_left ha]; split <;> linarith [hw ω]
        · rw [ite_eq_left hb]; split <;> linarith [hw ω]
      · split <;> split <;> linarith [hw ω]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (tails 3 (Or.inl rfl)) (tails 4 (Or.inr rfl))).trans_eq (by ring)

/-- **Union bound over all possible roots.** For nonnegative weights on a finite space, if there
are at most $n^5$ roots, $n>0$, and each root has exceptional mass at most $2n^{-10}$, the mass of
any exceptional root is at most $2n^{-5}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem union_roots {E Ω : Type*} [Fintype Ω] (R : Finset E) (bad : E → Ω → Prop)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {n : ℕ} (hn : 0 < n) (hR : R.card ≤ n ^ 5)
    (hroot : ∀ e ∈ R, mass w (bad e) ≤ 2 / (n : ℝ) ^ 10) :
    mass w (fun ω => ∃ e ∈ R, bad e ω) ≤ 2 / (n : ℝ) ^ 5 := by
  classical
  calc
    _ ≤ ∑ ω, ∑ e ∈ R, if bad e ω then w ω else 0 := by
      unfold mass
      apply sum_le_sum
      intro ω _
      have nonneg (e : E) : 0 ≤ (if bad e ω then w ω else 0) := by
        split <;> first | exact hw ω | rfl
      split
      · rename_i h
        obtain ⟨e,he,hb⟩ := h
        exact (ite_eq_left (t := w ω) (e := 0) hb).symm.le.trans
          (single_le_sum (fun u _ => nonneg u) he)
      · exact sum_nonneg fun e _ => nonneg e
    _ = ∑ e ∈ R, mass w (bad e) := sum_comm
    _ ≤ ∑ _e ∈ R, 2 / (n : ℝ) ^ 10 := sum_le_sum hroot
    _ = (R.card : ℝ) * (2 / (n : ℝ) ^ 10) := by simp
    _ ≤ (n : ℝ) ^ 5 * (2 / (n : ℝ) ^ 10) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hR) (by positivity)
    _ = _ := by field_simp

end DuplicateDiagrams

end FourFiveColouring

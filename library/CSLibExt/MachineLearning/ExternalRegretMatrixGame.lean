/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Regret
public import MathlibExt.GameTheory.ZeroSumMinimax

import Mathlib.Tactic.Linarith

/-!
# External regret in finite matrix games

For nonempty finite action sets, arbitrary real matrix losses, and `T > 0` rounds of mixed play,
a row learner with cumulative external regret at most `R` has average expected loss at most
its row-minimizing minimax value plus `R / T`. In a constant-sum game the same bound applies to
the column player's own loss, with the complementary value; together the bounds give a two-sided
estimate for the row player's average loss.

## References

* Avrim Blum and Yishay Mansour, *Learning, Regret Minimization, and Equilibria*, in *Algorithmic
  Game Theory*, Cambridge University Press, 2007, pp. 79–102, §4.4, Theorem 4.9
  (https://doi.org/10.1017/CBO9780511800481.006). The bound here allows arbitrary real losses.
* Guillermo Owen, *Game Theory*, 2nd ed., Academic Press, 1982, cited in the proof of Theorem 4.9
  for the minimax comparison. Here we use the mixed saddle strategies directly.
-/

public section

namespace Cslib.MachineLearning

open Convexity Matrix
open MathlibExt.GameTheory.Regret

private theorem loss_map_equiv {I J I' J' : Type*} [Fintype I] [Fintype J]
    [Fintype I'] [Fintype J'] (e : I ≃ I') (f : J ≃ J') (M : Matrix I' J' ℝ)
    (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) :
    (p.map e).weights ⬝ᵥ (M *ᵥ (q.map f).weights) =
      p.weights ⬝ᵥ ((fun i j => M (e i) (f j) : Matrix I J ℝ) *ᵥ q.weights) := by
  let A : Matrix I J ℝ := fun i j => M (e i) (f j)
  change (p.map e).weights ⬝ᵥ (M *ᵥ (q.map f).weights) = p.weights ⬝ᵥ (A *ᵥ q.weights)
  rw [dot_mulVec_eq_sum_sum _ M, dot_mulVec_eq_sum_sum _ A]
  symm
  refine Fintype.sum_equiv f _ _ fun j => Fintype.sum_equiv e _ _ fun i => ?_
  simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective e.injective,
    Finsupp.mapDomain_apply_of_injective f.injective, A]

-- Use the saddle-point form of von Neumann's theorem, with signs reversed for losses.
private theorem exists_loss_saddle {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) :
    ∃ (p : StdSimplex ℝ I) (q : StdSimplex ℝ J),
      (∀ y : StdSimplex ℝ J, p.weights ⬝ᵥ (M *ᵥ y.weights) ≤ p.weights ⬝ᵥ (M *ᵥ q.weights)) ∧
      ∀ x : StdSimplex ℝ I, p.weights ⬝ᵥ (M *ᵥ q.weights) ≤ x.weights ⬝ᵥ (M *ᵥ q.weights) := by
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let A : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card J)) ℝ :=
    fun i j => M (e.symm i) (f.symm j)
  obtain ⟨p, q, hp, hq⟩ := matrixGame_exists_isSaddlePointOn
    Fintype.card_pos Fintype.card_pos (-A)
  have heval (x : StdSimplex ℝ (Fin (Fintype.card I)))
      (y : StdSimplex ℝ (Fin (Fintype.card J))) :
      (x.map e.symm).weights ⬝ᵥ (M *ᵥ (y.map f.symm).weights) =
        x.weights ⬝ᵥ (A *ᵥ y.weights) :=
    loss_map_equiv e.symm f.symm M x y
  refine ⟨p.map e.symm, q.map f.symm, fun y => ?_, fun x => ?_⟩
  · have hy : (y.map f).map f.symm = y := by
      rw [StdSimplex.map_map, show (fun j => f.symm (f j)) = id from funext f.symm_apply_apply,
        StdSimplex.map_id]
    have h := hq (y.map f)
    simpa only [neg_mulVec, dotProduct_neg, neg_le_neg_iff, ← heval, hy] using h
  · have hx : (x.map e).map e.symm = x := by
      rw [StdSimplex.map_map, show (fun i => e.symm (e i)) = id from funext e.symm_apply_apply,
        StdSimplex.map_id]
    have h := hp (x.map e)
    simpa only [neg_mulVec, dotProduct_neg, neg_le_neg_iff, ← heval, hx] using h

-- The two saddle guarantees pin down the infimum of suprema.
private theorem minimax_eq_saddle {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) (v : ℝ)
    (hp : ∀ y : StdSimplex ℝ J, p.weights ⬝ᵥ (M *ᵥ y.weights) ≤ v)
    (hq : ∀ x : StdSimplex ℝ I, v ≤ x.weights ⬝ᵥ (M *ᵥ q.weights)) :
    (⨅ x : StdSimplex ℝ I, ⨆ y : StdSimplex ℝ J, x.weights ⬝ᵥ (M *ᵥ y.weights)) = v := by
  have : Nonempty (StdSimplex ℝ I) := ⟨p⟩
  have : Nonempty (StdSimplex ℝ J) := ⟨q⟩
  have hlower (x : StdSimplex ℝ I) :
      v ≤ ⨆ y : StdSimplex ℝ J, x.weights ⬝ᵥ (M *ᵥ y.weights) := by
    apply le_ciSup_of_le (f := fun y : StdSimplex ℝ J => x.weights ⬝ᵥ (M *ᵥ y.weights)) ?_ q (hq x)
    apply (isCompact_range ?_).bddAbove
    simp only [dotProduct, mulVec]
    fun_prop
  exact le_antisymm ((ciInf_le ⟨v, Set.forall_mem_range.2 hlower⟩ p).trans (ciSup_le hp))
    (le_ciInf hlower)

private theorem complementary_loss {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (c : ℝ) (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) :
    q.weights ⬝ᵥ ((fun j i => c - M i j : Matrix J I ℝ) *ᵥ p.weights) =
      c - p.weights ⬝ᵥ (M *ᵥ q.weights) := by
  let C : Matrix J I ℝ := fun _ _ => c
  change q.weights ⬝ᵥ ((C - Mᵀ) *ᵥ p.weights) = _
  have hc : C *ᵥ p.weights = fun _ => c := by
    funext j
    change (∑ i, c * p.weights i) = c
    rw [← Finset.mul_sum, p.total_of_fintype, mul_one]
  rw [sub_mulVec, dotProduct_sub, dotProduct_transpose_mulVec, hc]
  simp only [dotProduct, ← Finset.sum_mul, q.total_of_fintype, one_mul]

private theorem average_loss_le_of_comparator {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    {T : ℕ} (hT : 0 < T) (M : Matrix I J ℝ) (p : Fin T → StdSimplex ℝ I)
    (q : Fin T → StdSimplex ℝ J) (x : StdSimplex ℝ I) {v R : ℝ}
    (hx : ∀ y : StdSimplex ℝ J, x.weights ⬝ᵥ (M *ᵥ y.weights) ≤ v)
    (hR : externalRegret (fun t => (p t).weights) (fun t => M *ᵥ (q t).weights) ≤ R) :
    (∑ t, (p t).weights ⬝ᵥ (M *ᵥ (q t).weights)) / T ≤ v + R / T := by
  let loss := fun t => M *ᵥ (q t).weights
  have h := (expectedLoss_sub_weightedCumulative_le_externalRegret
    (fun t => (p t).weights) loss x.weights (isSimplex_weights x)).trans hR
  have hcomm : (∑ i, x.weights i * cumulativeLoss loss i) =
      ∑ t, x.weights ⬝ᵥ loss t := by
    simp only [cumulativeLoss, Finset.mul_sum, dotProduct]
    exact Finset.sum_comm
  rw [hcomm] at h
  have hxsum : (∑ t, x.weights ⬝ᵥ loss t) ≤ (T : ℝ) * v := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun t _ => hx (q t))
  have htotal : (∑ t, (p t).weights ⬝ᵥ loss t) ≤ v * T + R := by
    rw [expectedLoss] at h
    change (∑ t, ∑ i, (p t).weights i * loss t i) - (∑ t, x.weights ⬝ᵥ loss t) ≤ R at h
    rw [mul_comm v]
    unfold dotProduct
    linarith only [h, hxsum]
  have hT' : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  simpa [add_div, hT'.ne'] using div_le_div_of_nonneg_right htotal hT'.le

/-- **Average loss of an external-regret learner in a matrix game.** For a real loss matrix `M`
on nonempty finite action types, let `v` be the infimum over mixed row strategies of the supremum
over mixed column strategies of the row loss. For any real constant `c`, the complementary
transposed loss matrix `N j i = c - M i j` has row-minimizing value `c - v`.

For arbitrary mixed play over `T > 0` rounds, each player's stage loss vector is its own loss
matrix applied to the opponent's current mixture. If the row player's cumulative external regret
is at most `R₁`, its average expected loss is at most `v + R₁ / T`, without a regret guarantee
for the column player. If the column player's cumulative external regret is at most `R₂`, its
average expected loss is at most `c - v + R₂ / T` and the row average is at least `v - R₂ / T`.
Thus with both guarantees the row average lies in `[v - R₂ / T, v + R₁ / T]`.

This is the finite-horizon bound of Avrim Blum and Yishay Mansour, *Learning, Regret Minimization,
and Equilibria*, §4.4, Theorem 4.9, with unrestricted real losses and the constant-sum bounds
written explicitly. -/
theorem average_loss_bounds_of_external_regret {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) (c : ℝ) :
    let v := ⨅ x : StdSimplex ℝ I, ⨆ y : StdSimplex ℝ J, x.weights ⬝ᵥ (M *ᵥ y.weights)
    let N : Matrix J I ℝ := fun j i => c - M i j
    (⨅ y : StdSimplex ℝ J, ⨆ x : StdSimplex ℝ I, y.weights ⬝ᵥ (N *ᵥ x.weights)) = c - v ∧
    ∀ {T : ℕ}, 0 < T → ∀ (p : Fin T → StdSimplex ℝ I) (q : Fin T → StdSimplex ℝ J) (R₁ R₂ : ℝ),
      let L₁ := (∑ t, (p t).weights ⬝ᵥ (M *ᵥ (q t).weights)) / (T : ℝ)
      let L₂ := (∑ t, (q t).weights ⬝ᵥ (N *ᵥ (p t).weights)) / (T : ℝ)
      (externalRegret (fun t => (p t).weights) (fun t => M *ᵥ (q t).weights) ≤ R₁ →
        L₁ ≤ v + R₁ / T) ∧
      (externalRegret (fun t => (q t).weights) (fun t => N *ᵥ (p t).weights) ≤ R₂ →
        L₂ ≤ c - v + R₂ / T ∧ v - R₂ / T ≤ L₁) := by
  intro v N
  obtain ⟨x, y, hx, hy⟩ := exists_loss_saddle M
  have hv : x.weights ⬝ᵥ (M *ᵥ y.weights) = v := (minimax_eq_saddle M x y _ hx hy).symm
  have hx' (q : StdSimplex ℝ J) : x.weights ⬝ᵥ (M *ᵥ q.weights) ≤ v := hv ▸ hx q
  have hy' (p : StdSimplex ℝ I) : v ≤ p.weights ⬝ᵥ (M *ᵥ y.weights) := hv ▸ hy p
  have hN (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) :
      q.weights ⬝ᵥ (N *ᵥ p.weights) = c - p.weights ⬝ᵥ (M *ᵥ q.weights) :=
    complementary_loss M c p q
  have hyN (p : StdSimplex ℝ I) : y.weights ⬝ᵥ (N *ᵥ p.weights) ≤ c - v :=
    (hN p y).trans_le (sub_le_sub_left (hy' p) c)
  have hxN (q : StdSimplex ℝ J) : c - v ≤ q.weights ⬝ᵥ (N *ᵥ x.weights) :=
    (sub_le_sub_left (hx' q) c).trans_eq (hN x q).symm
  refine ⟨minimax_eq_saddle N y x _ hyN hxN, ?_⟩
  intro T hT p q R₁ R₂
  constructor
  · exact average_loss_le_of_comparator hT M p q x hx'
  · intro hR₂
    have hcol := average_loss_le_of_comparator hT N q p y hyN hR₂
    refine ⟨hcol, ?_⟩
    have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    have hsum : (∑ t, (q t).weights ⬝ᵥ (N *ᵥ (p t).weights)) / (T : ℝ) =
        c - (∑ t, (p t).weights ⬝ᵥ (M *ᵥ (q t).weights)) / (T : ℝ) := by
      simp_rw [hN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_comm (T : ℝ) c, mul_div_cancel_right₀ _ hT']
    rw [hsum] at hcol
    change v - R₂ / (T : ℝ) ≤ (∑ t, (p t).weights ⬝ᵥ (M *ᵥ (q t).weights)) / (T : ℝ)
    linarith only [hcol]

end Cslib.MachineLearning

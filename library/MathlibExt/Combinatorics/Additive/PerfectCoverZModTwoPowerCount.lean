/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.PerfectCoverCoordinateOrders
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting perfect covers of cyclic 2-groups

Each perfect cover has one element from each nontrivial additive order class. In particular,
there is one odd element, and the one-odd-element counting lemma gives the recurrence.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 2 (statement p. 3, proof p. 9).
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

/-- **The perfect cover count is invariant under isomorphism.** Isomorphic abelian groups have
the same number of perfect covers. -/
public theorem PerfectSubsetSumCover.count_congr {G K : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup K] [DecidableEq K] (e : G ≃+ K) : count G = count K := by
  unfold count
  apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.finsetCongr e.toEquiv) ?_)
  intro S
  rw [Equiv.finsetCongr_apply]
  have h (x : G) :
      coverCount (fun y : S.map e.toEquiv.toEmbedding => (y : K)) (e x) =
        coverCount (fun y : S => (y : G)) x := by
    rw [← coverCount_reindex (S.equivMap e.toEquiv.toEmbedding)]
    unfold coverCount
    congr 1
    apply Finset.filter_congr
    intro I _
    change (∑ i ∈ I, e (i : G)) = e x ↔ (∑ i ∈ I, (i : G)) = x
    rw [← map_sum, e.injective.eq_iff]
  change (∀ x : G, coverCount (fun y : S => (y : G)) x = 1) ↔
    ∀ x : K, coverCount (fun y : S.map e.toEquiv.toEmbedding => (y : K)) x = 1
  constructor
  · intro hS x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (h y).trans (hS y)
  · intro hS x
    exact (h x).symm.trans (hS (e x))

private theorem odd_val_iff_full_order {n : ℕ} (x : ZMod (2 ^ (n + 1))) :
    Odd x.val ↔ addOrderOf x = 2 ^ (n + 1) := by
  have hpos : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  have hhalf : (2 ^ n : ℕ) • x = 0 ↔ Even x.val := by
    conv_lhs =>
      rw [← ZMod.natCast_zmod_val x, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      lhs
      rw [pow_succ]
    rw [Nat.mul_dvd_mul_iff_left hpos, even_iff_two_dvd]
  have hfull : (2 ^ (n + 1) : ℕ) • x = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [← Nat.not_even_iff_odd, ← hhalf]
  refine ⟨fun h => addOrderOf_eq_prime_pow h hfull, fun h hz => ?_⟩
  have hd := addOrderOf_dvd_of_nsmul_eq_zero hz
  rw [h] at hd
  exact Nat.not_dvd_of_pos_of_lt hpos (Nat.pow_lt_pow_right (by decide) n.lt_succ_self) hd

private theorem card_filter_odd_eq_one {n : ℕ} {S : Finset (ZMod 1 × ZMod (2 ^ (n + 1)))}
    (hS : IsPerfectCover S) : (S.filter fun x => Odd x.2.val).card = 1 := by
  classical
  have hcard : S.card = n + 1 := by
    apply Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    calc
      2 ^ S.card = (Finset.univ : Finset (Finset S)).card := by simp
      _ = ∑ x : ZMod 1 × ZMod (2 ^ (n + 1)), coverCount (fun i : S => i.val) x :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ = 2 ^ (n + 1) := by
        simp [show ∀ x, coverCount (fun i : S => i.val) x = 1 from hS, ZMod.card]
  -- There are as many members as nontrivial orders; the chosen representatives exhaust the cover.
  have horders (j : Fin (n + 1)) : ∃ i : S, addOrderOf i.val.2 = 2 ^ (j.val + 1) :=
    exists_snd_addOrderOf_of_isPerfectMCover (r := 0) (by simp) hS
      (j.val + 1) (by omega) (by omega)
  choose f hf using horders
  have hinj : Function.Injective f := by
    intro j k hjk
    apply Fin.ext
    apply Nat.succ.inj
    exact Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
      ((hf j).symm.trans ((congrArg (fun i : S => addOrderOf i.val.2) hjk).trans (hf k)))
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩).2
  rw [Finset.card_eq_one_iff_existsUnique]
  refine ⟨(f (Fin.last n)).val, Finset.mem_filter.mpr ⟨(f (Fin.last n)).2, ?_⟩, ?_⟩
  · exact (odd_val_iff_full_order _).mpr (hf (Fin.last n))
  · intro x hx
    obtain ⟨j, hj⟩ := hsurj (⟨x, (Finset.mem_filter.mp hx).1⟩ : S)
    have hodd := (odd_val_iff_full_order x.2).mp (Finset.mem_filter.mp hx).2
    have horder := hf j
    rw [hj] at horder
    have hjlast : j = Fin.last n := Fin.ext (Nat.succ.inj
      (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) (horder.symm.trans hodd)))
    rw [hjlast] at hj
    exact (congrArg Subtype.val hj).symm

private theorem count_prod_succ (n : ℕ) :
    count (ZMod 1 × ZMod (2 ^ (n + 1))) = 2 ^ n * count (ZMod 1 × ZMod (2 ^ n)) := by
  classical
  calc
    _ = Nat.card {S : Finset (ZMod 1 × ZMod (2 ^ (n + 1))) //
          IsPerfectCover S ∧ (S.filter fun x => Odd x.2.val).card = 1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun S =>
        ⟨fun h => ⟨h, card_filter_odd_eq_one h⟩, And.left⟩)
    _ = _ := by
      simpa using card_perfectCover_one_odd (H := ZMod 1) (m := 0) (n := n + 1)
        (by simp) (by omega)

/-- **Number of perfect covers of a cyclic 2-group.** For every $n \ge 0$, the cyclic group
$\mathbb{Z}_{2^n}$ has exactly $2^{n(n-1)/2}$ perfect covers.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 2
(`jis-2025-25.7.8-thm-2`). -/
public theorem count_zmod_two_pow (n : ℕ) :
    count (ZMod (2 ^ n)) = 2 ^ (n * (n - 1) / 2) := by
  rw [← count_congr (AddEquiv.uniqueProd : ZMod 1 × ZMod (2 ^ n) ≃+ ZMod (2 ^ n)),
    ← Finset.sum_range_id]
  induction n with
  | zero =>
      rw [count_eq_card_filter]
      decide
  | succ n ih => rw [count_prod_succ, Finset.sum_range_succ, pow_add, ih, mul_comm]

end MetaMathlibExt

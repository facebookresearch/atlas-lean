/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RichTuples
import MathlibExt.GraphTheory.RamseyInducedSizes.CollisionGraph
import MathlibExt.GraphTheory.RamseyInducedSizes.UniformPetals
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Equally weighted matchings with diverse neighbourhoods

A rich reservoir supplies many tuples with large common neighbourhoods. Pigeonholing their
weights, taking a sunflower and deleting conflicts yields a matching with a common weight
and pairwise separation in neighbourhood multiplicity.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Let `U` be rich, `A ⊆ U`, and let the vertex-weight sums of its `K`-subsets take values in
`colors`. Suppose `K ≥ 1`, `q ≥ 1`, `q^K ≤ d`, `q^K * (q t) ≤ U.card`, and `p ≥ 2`. If the
number of `K`-subsets exceeds the exceptional-tuple allowance plus `colors.card` times the
sunflower threshold, there is a matching of equally large nonempty subsets of `A` of size at
most `K`, all with the same weight, with at least `t` multiplicity disagreements on `U` for
each distinct pair. The matching size times `b + 1` is at least `p`. -/
public theorem diverse_weighted_matching {V T : Type*} [DecidableEq V] [AddCancelCommMonoid T]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U A : Finset V) (w : V → T) (colors : Finset T)
    {K p d q b t : ℕ} (hAU : A ⊆ U) (hr : RichOn G U d q b) (hK : 1 ≤ K) (hq : 1 ≤ q)
    (hp : 2 ≤ p) (hd : q ^ K ≤ d) (ht : q ^ K * (q * t) ≤ U.card)
    (hw : ∀ x ∈ A.powersetCard K, ∑ v ∈ x, w v ∈ colors)
    (hnum : b * U.card ^ (K - 1) + colors.card * (K.factorial * (p - 1) ^ K) < A.card.choose K) :
    ∃ M : Finset (Finset V), ∃ k : ℕ, ∃ z : T, 0 < k ∧ k ≤ K ∧ p ≤ M.card * (b + 1) ∧
      (M : Set (Finset V)).Pairwise Disjoint ∧ (∀ x ∈ M, x ⊆ A ∧ x.card = k ∧ ∑ v ∈ x, w v = z) ∧
      (M : Set (Finset V)).Pairwise (fun x y => t ≤ (disagreements G U x y).card) := by
  classical
  let good (x : Finset V) := U.card ≤ q ^ K * (common G U x).card
  let S := (A.powersetCard K).filter good
  have hpoor := poorCommon_card_le G U hr hq (K - 1)
    ((Nat.pow_le_pow_right hq (Nat.sub_le K 1)).trans hd)
  rw [Nat.sub_add_cancel hK] at hpoor
  have hex : (A.powersetCard K).filter (fun x => ¬good x) ⊆ poorCommon G U q K := by
    intro x hx
    obtain ⟨hA, hbad⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨powersetCard_mono hAU hA, lt_of_not_ge hbad⟩
  have hsize : colors.card * (K.factorial * (p - 1) ^ K) < S.card := by
    have hsplit := card_filter_add_card_filter_not (s := A.powersetCard K) good
    change S.card + _ = _ at hsplit
    rw [card_powersetCard] at hsplit
    have hbad := (card_le_card hex).trans hpoor
    omega
  let sumw (x : Finset V) := ∑ v ∈ x, w v
  obtain ⟨z, _, hcolor⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := sumw) (fun x hx => hw x (mem_filter.mp hx).1) hsize
  obtain ⟨C, P, k, z', hk, hkK, hPc, hPd, hP⟩ := equal_weight_petals (S.filter (sumw · = z)) w z hp
    (fun x hx => ⟨(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hx).1).1).2,
      (mem_filter.mp hx).2⟩) hcolor
  have hlarge (x : Finset V) (hx : x ∈ P) : x ⊆ A ∧ U.card ≤ q ^ K * (common G U x).card := by
    have hfull := mem_filter.mp (mem_filter.mp (hP x hx).2.2.2).1
    have hxA := (mem_powersetCard.mp hfull.1).1
    refine ⟨subset_union_left.trans hxA, hfull.2.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
    intro v hv
    obtain ⟨hvU, hh⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvU, fun a ha => hh a (mem_union_left _ ha)⟩
  let near (x y : Finset V) := (disagreements G U x y).card < t
  have hnear : ∀ x ∈ P, (P.filter (near x)).card ≤ b := by
    intro x hx
    have hc := (hlarge x hx).2
    have hxc := (hP x hx).1
    apply few_close_disjoint G U x hr (card_pos.mp (hxc.symm ▸ hk))
      (hc.trans (Nat.mul_le_mul_right _ hd)) (P.filter (near x))
      (fun _ hy _ hz => hPd (mem_filter.mp hy).1 (mem_filter.mp hz).1)
    intro y hy
    obtain ⟨hyP, hynear⟩ := mem_filter.mp hy
    refine ⟨(hlarge y hyP).1.trans hAU, (hP y hyP).1.trans hxc.symm, ?_⟩
    have hqt := Nat.le_of_mul_le_mul_left (ht.trans hc) (pow_pos hq K)
    exact (Nat.mul_lt_mul_of_pos_left hynear hq).trans_le hqt
  have hsym ⦃x y : Finset V⦄ : near x y → near y x := by
    dsimp only [near, disagreements]
    simp only [ne_comm (a := (x.filter _).card)]
    exact id
  obtain ⟨M, hMP, hMc, hMd⟩ := select_few_conflicts P near hsym b hnear
  exact ⟨M, k, z', hk, hkK, hPc ▸ hMc, fun _ hx _ hy => hPd (hMP hx) (hMP hy),
    fun x hx => ⟨(hlarge x (hMP hx)).1, (hP x (hMP hx)).1, (hP x (hMP hx)).2.1⟩,
    fun _ hx _ hy hne => le_of_not_gt (hMd hx hy hne)⟩

end MathlibExt.GraphTheory.RamseyInducedSizes

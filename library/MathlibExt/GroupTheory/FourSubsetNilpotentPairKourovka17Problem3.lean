/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
import MathlibExt.GroupTheory.FourSubsetNilpotentPair.CentralSeries
import MathlibExt.GroupTheory.FourSubsetNilpotentPair.RankBounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A group with a nilpotent pair in every four-element subset

Enumerate pairs of words whose second word has even exponent sums. For each such pair,
impose all sufficiently long commutator chains, allowing the length to grow with the index.
The second letter contributes twice the weight of the first. Thus at `t = 3/5` the cost per
slot is `t + t² < 1`, making the total cost small enough to force infinitude. Two power
relations then rule out nilpotence of the whole group.
-/

noncomputable section

namespace FourSubsetNilpotentPair

open PresentedGroup Subgroup
open scoped commutatorElement

local notation "W" => FreeGroup Bool
local notation "t" => (3 / 5 : ℚ)

private abbrev Pair := W × {v : W // parity v = 1}

private theorem enumeration : ∃ e : ℕ → Pair, Function.Surjective e := by
  have : Countable W := FreeGroup.toWord_injective.countable
  have : Nonempty Pair := ⟨1, 1, map_one parity⟩
  exact exists_surjective_nat Pair

private def len (i : ℕ) := 100 * (1 + i)

private lemma len_eq (i : ℕ) : len i = 100 * (i + 1) := by rw [len, add_comm]

private def power (b : Bool) : W := FreeGroup.of b ^ 64

private def batch (i : ℕ) (f : Fin (len i) → Bool) : W :=
  let p := enumeration.choose i
  chain p.1 p.2.val ⁅p.1, p.2.val⁆ f

private def rels : Set W := {r | r ∈ Set.range power ∨ ∃ i, r ∈ Set.range (batch i)}

private abbrev ExampleGroup := PresentedGroup rels

-- A finite family of constraints for layer n. The remaining batches start above that layer.
private abbrev Row (n : ℕ) := Bool ⊕ (Σ i : Fin n, Fin (len i) → Bool)

private def word (n : ℕ) : Row n → W := Sum.elim power fun p ↦ batch p.1 p.2

private def slot (b : Bool) : ℕ := if b then 2 else 1

private def costDegree {m : ℕ} (f : Fin m → Bool) := 3 + ∑ j, slot (f j)

private def degree (n : ℕ) : Row n → ℕ := Sum.elim (fun _ ↦ 64) fun p ↦ costDegree p.2

private lemma weight_chain {x y z : W} (hy : parity y = 1) {k m : ℕ} (hz : Weight rels z k)
    (f : Fin m → Bool) : Weight rels (chain x y z f) (k + ∑ j, slot (f j)) := by
  induction m generalizing z k with
  | zero => simpa [chain] using hz
  | succ m ih =>
    have h : Weight rels (if f 0 then y else x) (slot (f 0)) := by
      cases f 0
      · exact weight_one rels x
      · exact weight_two rels hy
    rw [chain, Fin.sum_univ_succ, ← add_assoc]
    exact ih (hz.comm h) _

private lemma weight_batch (i : ℕ) (f : Fin (len i) → Bool) :
    Weight rels (batch i f) (costDegree f) := by
  let p := enumeration.choose i
  exact weight_chain (x := p.1) (k := 3) p.2.property
    ((weight_one rels p.1).comm (weight_two rels p.2.property)) f

private lemma weight_power (b : Bool) : Weight rels (power b) 64 := by
  have h := (weight_one rels (FreeGroup.of b)).sq.sq.sq.sq.sq.sq
  simp only [← pow_mul] at h
  exact h

private lemma row_cover (n : ℕ) (r : W) (hr : r ∈ rels) :
    r ∈ Set.range (word n) ∨ ∃ k ≥ n + 1, Weight rels r k := by
  rcases hr with ⟨b, rfl⟩ | ⟨i, f, rfl⟩
  · exact Or.inl ⟨.inl b, rfl⟩
  by_cases hi : i < n
  · exact Or.inl ⟨.inr ⟨⟨i, hi⟩, f⟩, rfl⟩
  have h : len i ≤ ∑ j, slot (f j) := by
    calc
      len i = ∑ _ : Fin (len i), (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by unfold slot; split <;> decide
  refine Or.inr ⟨costDegree f, ?_, weight_batch i f⟩
  unfold costDegree
  have hl : n + 1 ≤ len i := by rw [len_eq]; omega
  exact (hl.trans h).trans (Nat.le_add_left _ _)

private lemma batch_cost (m : ℕ) :
    ∑ f : Fin m → Bool, t ^ costDegree f = t ^ 3 * (24 / 25) ^ m := by
  have fact : (∑ f : Fin m → Bool, ∏ j, t ^ slot (f j)) = (24 / 25 : ℚ) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ t ^ slot b)]
    norm_num [Fintype.sum_bool, slot, div_pow]
  simp only [costDegree, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, fact]

private lemma total_cost (n : ℕ) : ∑ i, t ^ degree n i ≤ 1 / 10 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sigma]
  change t ^ 64 + t ^ 64 + (∑ i : Fin n, ∑ f : Fin (len i) → Bool, t ^ costDegree f) ≤ _
  simp only [batch_cost]
  simp only [len_eq, pow_mul]
  have hb : (24 / 25 : ℚ) ^ 100 ≤ 1 / 32 := by norm_num
  have he : ∑ i : Fin n, t ^ 3 * ((24 / 25 : ℚ) ^ 100) ^ (i.val + 1) ≤
      ∑ i : Fin n, (1 / 32 : ℚ) ^ (i.val + 1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (mul_le_of_le_one_left (by positivity) (by norm_num : t ^ 3 ≤ 1)).trans
      (pow_le_pow_left₀ (by positivity) hb _)
  refine (add_le_add_right he _).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (1 / 32 : ℚ) ^ (i + 1))]
  simp only [pow_succ (1 / 32 : ℚ), ← Finset.sum_mul]
  have hg := geom_sum_mul (1 / 32 : ℚ) n
  have hp : 0 ≤ (1 / 32 : ℚ) ^ n := by positivity
  linarith

private theorem infinite_example : Infinite ExampleGroup := by
  apply infinite_of_weight rels word degree _ _ row_cover total_cost
  · rintro n (b | ⟨i, f⟩)
    · exact Nat.zero_lt_succ _
    · change 0 < 3 + ∑ j, slot (f j)
      omega
  · rintro n (b | ⟨i, f⟩)
    · exact weight_power b
    · exact weight_batch i f

-- Work with representatives, so the parity test needs no choice of a quotient coordinate map.
private lemma good_pair (u v : W) (hv : parity v = 1) :
    Group.IsNilpotent (closure {mk rels u, mk rels v}) := by
  obtain ⟨i, hi⟩ := enumeration.choose_spec (u, ⟨v, hv⟩)
  apply nilpotent_of_chains (n := len i)
  intro f
  have hr : batch i f ∈ rels := Or.inr ⟨i, f, rfl⟩
  have he := one_of_mem hr
  simpa only [batch, hi, map_chain, map_commutatorElement] using he

private lemma same_tag (u v : W) (he : parity u = parity v) :
    Group.IsNilpotent (closure {mk rels u, mk rels v}) := by
  have h := good_pair u (u⁻¹ * v) (by rw [map_mul, map_inv, he, inv_mul_cancel])
  rw [map_mul, map_inv] at h
  suffices ∀ x y : ExampleGroup, closure {x, x⁻¹ * y} = closure {x, y} by
    rwa [this] at h
  intro x y
  apply le_antisymm <;> rw [closure_le]
  · have hx : x ∈ closure ({x, y} : Set ExampleGroup) := subset_closure (by simp)
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr
      (mul_mem (inv_mem hx) (subset_closure (by simp))))
  · have hx : x ∈ closure ({x, x⁻¹ * y} : Set ExampleGroup) := subset_closure (by simp)
    have hy : x⁻¹ * y ∈ closure ({x, x⁻¹ * y} : Set ExampleGroup) := subset_closure (by simp)
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr (by simpa using mul_mem hx hy))

private lemma four (s : Finset ExampleGroup) (hs : s.card = 4) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Group.IsNilpotent (closure {x, y}) := by
  classical
  obtain ⟨lift, hspl⟩ := (mk_surjective rels).hasRightInverse
  have hl (x : ExampleGroup) : mk rels (lift x) = x := hspl x
  let tag := fun x ↦ parity (lift x)
  by_cases h : ∃ y ∈ s, tag y = 1
  · obtain ⟨y, hy, he⟩ := h
    obtain ⟨x, hx, hxy⟩ := Finset.exists_mem_ne (show 1 < s.card by omega) y
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    rw [← hl x, ← hl y]
    exact good_pair (lift x) (lift y) he
  let tags := (Finset.univ : Finset (Multiplicative (ZMod 2 × ZMod 2))).erase 1
  have hc : tags.card < s.card := by
    rw [hs]
    decide
  have hm : Set.MapsTo tag ↑s ↑tags := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun e ↦ h ⟨x, hx, e⟩, Finset.mem_univ _⟩
  obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  refine ⟨x, hx, y, hy, hne, ?_⟩
  rw [← hl x, ← hl y]
  exact same_tag (lift x) (lift y) he

private theorem not_nilpotent : ¬ Group.IsNilpotent ExampleGroup := by
  intro h
  have hf : Finite ExampleGroup := by
    refine finite_of_nilpotent _ _ (Set.finite_range _) (closure_range_of rels) ?_
    rintro _ ⟨b, rfl⟩
    have hr : power b ∈ rels := Or.inl ⟨b, rfl⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨64, by decide, by
      simpa only [power, map_pow, PresentedGroup.of] using one_of_mem hr⟩
  exact infinite_example.not_finite hf

end FourSubsetNilpotentPair

@[expose] public section

namespace MathlibExt.GroupTheory.FourSubsetNilpotentPairKourovka17Problem3Wanted

/-!
Source: *The Kourovka Notebook*, 21st issue, Problem 17.3 (not read; unverified).
UnsolvedMath record UM-00701305 (`KOU-17.3`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The two elements are required to be distinct (one element always generates a nilpotent subgroup).
Groups are taken in `Type`.
-/

/-- **Kourovka Problem 17.3 (Abdollahi's question on nilpotent pairs).** The proposition that for
every group $G$ in which every $4$-element subset contains two distinct elements generating a
nilpotent subgroup, every subgroup of $G$ generated by two elements is nilpotent. -/
def fourSubsetNilpotentPairTwoGeneratedNilpotent : Prop :=
  ∀ (G : Type) [Group G],
    (∀ s : Finset G, s.card = 4 →
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Group.IsNilpotent (Subgroup.closure {x, y})) →
    ∀ x y : G, Group.IsNilpotent (Subgroup.closure {x, y})

/--
**Negative answer to Kourovka Problem 17.3.** There exists a group $G$ in `Type` such that
every four-element subset of $G$ contains two distinct elements generating a nilpotent subgroup,
yet there exist $x,y \in G$ generating a nonnilpotent subgroup.

The presentation in `FourSubsetNilpotentPair` gives the counterexample here. The group is
infinite and generated by two elements of finite order, so it cannot be nilpotent.

Source: *The Kourovka Notebook*, 21st issue, Problem 17.3 (not read; unverified).
The published resolution is A. I. Sozutov, *Two observations on groups with Engel elements*,
Siberian Math. J. 60 (2019), no. 6, 1099–1100, abstract (not read; unverified).
-/
public theorem fourSubsetNilpotentPairTwoGeneratedNilpotent_refuted :
    ¬ fourSubsetNilpotentPairTwoGeneratedNilpotent := by
  intro h
  have hg : Subgroup.closure ({PresentedGroup.of false, PresentedGroup.of true} :
      Set FourSubsetNilpotentPair.ExampleGroup) = ⊤ := by
    have he : ({PresentedGroup.of false, PresentedGroup.of true} :
        Set FourSubsetNilpotentPair.ExampleGroup) = Set.range PresentedGroup.of := by
      ext x
      simp
    rw [he, PresentedGroup.closure_range_of]
  have hn := h _ FourSubsetNilpotentPair.four (PresentedGroup.of false) (PresentedGroup.of true)
  rw [hg, Group.isNilpotent_top] at hn
  exact FourSubsetNilpotentPair.not_nilpotent hn

end MathlibExt.GroupTheory.FourSubsetNilpotentPairKourovka17Problem3Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.Additive.MaximalDistinctSumFreeSets
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Setoid.Partition
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import MathlibExt.Combinatorics.Additive.LargeSumFreeSets
import MathlibExt.Combinatorics.SimpleGraph.MaximalIndependentSets
import MathlibExt.GroupTheory.FiniteAbelian.SubgroupCount

/-!
# Sharp upper bound on maximal distinct sum-free sets

Let $G$ be the product of an odd-order finite abelian group, $r_1$ cyclic factors of orders
$2^{α_i}$ with $α_i ≥ 2$, and $r_2$ factors of order two, with $r = r_1 + r_2 ≥ 1$.
For every positive error tolerance the sharp upper bound holds once $n = |G|$ is sufficiently
large and $n/2^r$ is at least an absolute constant.

## References

* [N. Hassler and A. Treglown, *Notes on Sum-Free Sets in Abelian Groups*
  (Theorem 5, §5.1)][HasslerTreglown2026SumFree].
-/

namespace MetaMathlibExt.MaximalDistinctSumFreeEvenOrder

open Finset

section Graph

variable {V : Type*} [Fintype V] (Γ : SimpleGraph V)

private noncomputable abbrev misOn (X : Finset V) := MaximalIndependentSets.family Γ X

private theorem mem_misOn {X I : Finset V} : I ∈ misOn Γ X ↔ I ⊆ X ∧
    (∀ u ∈ I, ∀ v ∈ I, ¬ Γ.Adj u v) ∧ ∀ v ∈ X, v ∉ I → ∃ u ∈ I, Γ.Adj u v := by
  rw [misOn, MaximalIndependentSets.mem_family]
  constructor
  · rintro ⟨hIX, hi, hd⟩
    refine ⟨hIX, fun u hu v hv h => hi hu hv h.ne h, fun v hv ho => ?_⟩
    obtain ⟨u, hu, he | he⟩ := hd v hv
    · exact (ho (he ▸ hu)).elim
    · exact ⟨u, hu, he⟩
  · rintro ⟨hIX, hi, hd⟩
    refine ⟨hIX, fun u hu v hv _ => hi u hu v hv, fun v hv => ?_⟩
    by_cases h : v ∈ I
    · exact ⟨v, h, Or.inl rfl⟩
    · obtain ⟨u, hu, ha⟩ := hd v hv h
      exact ⟨u, hu, Or.inr ha⟩

end Graph

variable {G : Type*} [AddCommGroup G]

private theorem dsf_mono {S T : Set G} (h : IsDistinctSumFreeSet T) (hST : S ⊆ T) :
    IsDistinctSumFreeSet S :=
  fun x hx y hy hxy h1 h2 hz => h x (hST hx) y (hST hy) hxy h1 h2 (hST hz)

/-- A family of pairwise incompatible distinct sum-free sets gives as many maximal ones. -/
private theorem card_le_maxDistinctSumFreeCount [Finite G] {ι : Type*} [Fintype ι] (S : ι → Set G)
    (hS : ∀ i, IsDistinctSumFreeSet (S i))
    (hinc : ∀ i j, i ≠ j → ¬ IsDistinctSumFreeSet (S i ∪ S j)) :
    Fintype.card ι ≤ maxDistinctSumFreeCount G := by
  classical
  let := Fintype.ofFinite G
  choose M hsub hmax using fun i ↦ Finite.exists_le_maximal (hS i)
  let extend (i : ι) : {T : Set G | Maximal IsDistinctSumFreeSet T} := ⟨M i, hmax i⟩
  have inj : Function.Injective extend := by
    intro i j h
    by_contra hne
    have hM : M i = M j := congrArg Subtype.val h
    exact hinc i j hne (dsf_mono (hmax j).prop
      (Set.union_subset (hM ▸ hsub i) (hsub j)))
  have := Fintype.card_le_of_injective extend inj
  rw [maxDistinctSumFreeCount, ← Set.fintypeCard_eq_ncard]
  simpa using this

section Blocks

variable (ψ : G →+ ZMod 2) (s : G)

/-- The odd coset. -/
private abbrev Odd' := {x : G // ψ x = 1}

/-- Blocks: `x ≈ y` iff `y ∈ (x + {0, s}) ∪ (-x + {0, s})`. -/
private def blockRel (x y : G) : Prop := (y - x = 0 ∨ y - x = s) ∨ (y + x = 0 ∨ y + x = s)

variable {s}

private theorem blockRel_equivalence (hs : s + s = 0) :
    Equivalence (blockRel s : G → G → Prop) where
  refl _ := Or.inl (Or.inl (sub_self _))
  symm {x y} h := by
    have hs' : -s = s := neg_eq_of_add_eq_zero_left hs
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inl (by rw [← neg_sub, h, neg_zero]))
    · exact Or.inl (Or.inr (by rw [← neg_sub, h, hs']))
    · exact Or.inr (Or.inl (by rw [add_comm, h]))
    · exact Or.inr (Or.inr (by rw [add_comm, h]))
  trans {x _y w} h₁ h₂ := by
    have hs' : -s = s := neg_eq_of_add_eq_zero_left hs
    have e1 : w - x = (w - _y) + (_y - x) := by abel
    have e2 : w + x = (w + _y) - (_y - x) := by abel
    have e3 : w + x = (w - _y) + (_y + x) := by abel
    have e4 : w - x = (w + _y) - (_y + x) := by abel
    rcases h₁ with (h₁ | h₁) | (h₁ | h₁) <;> rcases h₂ with (h₂ | h₂) | (h₂ | h₂)
    · exact Or.inl (Or.inl (by rw [e1, h₁, h₂, add_zero]))
    · exact Or.inl (Or.inr (by rw [e1, h₁, h₂, add_zero]))
    · exact Or.inr (Or.inl (by rw [e2, h₁, h₂, sub_zero]))
    · exact Or.inr (Or.inr (by rw [e2, h₁, h₂, sub_zero]))
    · exact Or.inl (Or.inr (by rw [e1, h₁, h₂, zero_add]))
    · exact Or.inl (Or.inl (by rw [e1, h₁, h₂, hs]))
    · exact Or.inr (Or.inr (by rw [e2, h₁, h₂, zero_sub, hs']))
    · exact Or.inr (Or.inl (by rw [e2, h₁, h₂, sub_self]))
    · exact Or.inr (Or.inl (by rw [e3, h₁, h₂, add_zero]))
    · exact Or.inr (Or.inr (by rw [e3, h₁, h₂, add_zero]))
    · exact Or.inl (Or.inl (by rw [e4, h₁, h₂, sub_zero]))
    · exact Or.inl (Or.inr (by rw [e4, h₁, h₂, sub_zero]))
    · exact Or.inr (Or.inr (by rw [e3, h₁, h₂, zero_add]))
    · exact Or.inr (Or.inl (by rw [e3, h₁, h₂, hs]))
    · exact Or.inl (Or.inr (by rw [e4, h₁, h₂, zero_sub, hs']))
    · exact Or.inl (Or.inl (by rw [e4, h₁, h₂, sub_self]))

/-- The block setoid on the odd coset. -/
private def blockSetoid (hs : s + s = 0) : Setoid (Odd' ψ) where
  r x y := blockRel s (x : G) y
  iseqv := ⟨fun _ => (blockRel_equivalence hs).refl _,
    fun h => (blockRel_equivalence hs).symm h, fun h₁ h₂ => (blockRel_equivalence hs).trans h₁ h₂⟩

end Blocks

section Lower

variable [Fintype G] [DecidableEq G] (ψ : G →+ ZMod 2) {s : G}

omit [Fintype G] [DecidableEq G] in
private theorem psi_neg_one (x : G) (hx : ψ x = 1) : ψ (-x) = 1 := by
  rw [map_neg, hx]; decide

/-- The block of `x` as a finset of `G`. -/
private def blockFinset (s x : G) : Finset G := {x, x + s, -x, -x + s}

omit [Fintype G] in
private theorem blockRel_iff_mem (x y : G) : blockRel s x y ↔ y ∈ blockFinset s x := by
  simp only [blockRel, blockFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (by rw [← h]; abel))
    · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h]; abel)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (sub_self _))
    · exact Or.inl (Or.inr (by abel))
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (by abel))

omit [Fintype G] in
private theorem card_blockFinset (hs : s + s = 0) (x : G) :
    (blockFinset s x).card = 1 ∨ (blockFinset s x).card = 2 ∨ (blockFinset s x).card = 4 := by
  have hs' : -s = s := neg_eq_of_add_eq_zero_left hs
  by_cases h0 : s = 0
  · subst h0
    have hb : blockFinset 0 x = {x, -x} := by ext; simp [blockFinset]
    rw [hb]
    by_cases hx : x = -x
    · left
      rw [← hx, Finset.pair_eq_singleton, Finset.card_singleton]
    · right; left
      rw [Finset.card_pair hx]
  · have hxs : x ≠ x + s := fun h => h0 (by simpa using h.symm)
    have hnxs : -x ≠ -x + s := fun h => h0 (by simpa using h.symm)
    by_cases hm : -x = x ∨ -x = x + s
    · right; left
      have hsub : blockFinset s x = {x, x + s} := by
        ext y
        simp only [blockFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · rcases hm with hm | hm
            · exact Or.inl (h.trans hm)
            · exact Or.inr (h.trans hm)
          · rcases hm with hm | hm
            · exact Or.inr (by rw [h, hm])
            · exact Or.inl (by rw [h, hm, add_assoc, hs, add_zero])
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      rw [hsub, Finset.card_pair hxs]
    · right; right
      push Not at hm
      have h1 : -x + s ≠ x := fun h => hm.2 (by
        have := congrArg (· + s) h
        simp only [add_assoc, hs, add_zero] at this
        exact this)
      have h2 : -x + s ≠ x + s := fun h => hm.1 (by simpa using h)
      have n1 : x ∉ ({x + s, -x, -x + s} : Finset G) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hxs, fun h => hm.1 h.symm, fun h => h1 h.symm⟩
      have n2 : x + s ∉ ({-x, -x + s} : Finset G) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hm.2 h.symm, fun h => h2 h.symm⟩
      rw [blockFinset, Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
        Finset.card_pair hnxs]

omit [Fintype G] in
private theorem mem_blockFinset_psi (hψs : ψ s = 0) {x y : G} (hx : ψ x = 1)
    (hy : y ∈ blockFinset s x) : ψ y = 1 := by
  simp only [blockFinset, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact hx
  · rw [map_add, hx, hψs, add_zero]
  · exact psi_neg_one ψ x hx
  · rw [map_add, psi_neg_one ψ x hx, hψs, add_zero]

private theorem pow_le_sq_mul (c : ℕ) (hc : c = 1 ∨ c = 2 ∨ c = 4) :
    2 ^ c ≤ c ^ 2 * (if c = 1 then 2 else 1) := by
  rcases hc with rfl | rfl | rfl <;> decide

/-- The lower-bound count: `2 ^ |odd coset| ≤ 2 · (f*_max G) ^ 2`. -/
private theorem two_pow_card_odd_le (hψs : ψ s = 0) (hs : s + s = 0)
    (hsing : ∀ x y : G, ψ x = 1 → ψ y = 1 → (blockFinset s x).card = 1 →
      (blockFinset s y).card = 1 → x = y) :
    2 ^ Fintype.card (Odd' ψ) ≤ 2 * (maxDistinctSumFreeCount G) ^ 2 := by
  classical
  let r := blockSetoid ψ hs
  have hr : ∀ x y : Odd' ψ, (Quotient.mk r x = Quotient.mk r y) ↔ (y : G) ∈ blockFinset s x := by
    intro x y
    rw [Quotient.eq]
    exact blockRel_iff_mem _ _
  let C := ∀ q : Quotient r, {x : Odd' ψ // Quotient.mk r x = q}
  let seed (c : C) : Set G := {0, s} ∪ Set.range (fun q => (((c q).1 : Odd' ψ) : G))
  have hval : ∀ (c : C) q, ψ (((c q).1 : Odd' ψ) : G) = 1 := fun c q => (c q).1.2
  -- same block forces the same chosen element
  have one (c : C) (q q' : Quotient r) (h : (((c q').1 : Odd' ψ) : G) ∈ blockFinset s ((c q).1)) :
      (((c q').1 : Odd' ψ) : G) = ((c q).1 : G) := by
    have hq : q = q' := by
      rw [← (c q).2, ← (c q').2]
      exact (hr _ _).mpr h
    subst hq
    rfl
  have hψ0 : ψ (0 : G) = 0 := map_zero ψ
  have key1 : ∀ c, IsDistinctSumFreeSet (seed c) := by
    intro c x hx y hy hxy h1 h2 hz
    simp only [seed, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range] at hx hy hz
    -- ψ-values
    have psi_seed : ∀ g, ((g = 0 ∨ g = s) ∨ ∃ q, (((c q).1 : Odd' ψ) : G) = g) →
        (ψ g = 0 ↔ (g = 0 ∨ g = s)) := by
      rintro g (hg | ⟨q, rfl⟩)
      · rcases hg with rfl | rfl
        · simp [hψ0]
        · simp [hψs]
      · rw [hval]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro (h | h)
          · have := hval c q; rw [h, hψ0] at this; exact absurd this (by decide)
          · have := hval c q; rw [h, hψs] at this; exact absurd this (by decide)
    rcases hx with (hx0 | hxs) | ⟨q, rfl⟩
    · exact h2 (by rw [hx0, zero_add])
    · rcases hy with (hy0 | hys) | ⟨q', rfl⟩
      · exact h1 (by rw [hy0, add_zero])
      · exact hxy (hxs.trans hys.symm)
      · rw [hxs] at h1 h2 hz hxy
        rcases hz with (hz | hz) | ⟨q'', hz⟩
        · have := congrArg ψ hz; simp only [map_add, hψs, hval, hψ0] at this
          exact absurd this (by decide)
        · have := congrArg ψ hz; simp only [map_add, hψs, hval] at this
          exact absurd this (by decide)
        · have hm : (((c q'').1 : Odd' ψ) : G) ∈ blockFinset s ((c q').1) := by
            rw [hz]; simp [blockFinset, add_comm]
          exact h2 ((one c q' q'' hm).symm.trans hz |>.symm)
    · rcases hy with (hy0 | hys) | ⟨q', rfl⟩
      · exact h1 (by rw [hy0, add_zero])
      · rw [hys] at h1 h2 hz hxy
        rcases hz with (hz | hz) | ⟨q'', hz⟩
        · have := congrArg ψ hz; simp only [map_add, hψs, hval, hψ0] at this
          exact absurd this (by decide)
        · have := congrArg ψ hz; simp only [map_add, hψs, hval] at this
          exact absurd this (by decide)
        · have hm : (((c q'').1 : Odd' ψ) : G) ∈ blockFinset s ((c q).1) := by
            rw [hz]; simp [blockFinset]
          exact h1 ((one c q q'' hm).symm.trans hz |>.symm)
      · rcases hz with (hz | hz) | ⟨q'', hz⟩
        · have hm : (((c q').1 : Odd' ψ) : G) ∈ blockFinset s ((c q).1) := by
            simp only [blockFinset, Finset.mem_insert, Finset.mem_singleton]
            right; right; left; exact eq_neg_of_add_eq_zero_right hz
          exact hxy (one c q q' hm).symm
        · have hm : (((c q').1 : Odd' ψ) : G) ∈ blockFinset s ((c q).1) := by
            simp only [blockFinset, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; rw [← hz]; abel
          exact hxy (one c q q' hm).symm
        · have := congrArg ψ hz; simp only [map_add, hval] at this
          exact absurd this (by decide)
  have key2 : ∀ c c', c ≠ c' → ¬ IsDistinctSumFreeSet (seed c ∪ seed c') := by
    intro c c' hne hfree
    obtain ⟨q, hq⟩ : ∃ q, c q ≠ c' q := by
      by_contra h; push Not at h; exact hne (funext h)
    set u : G := (((c q).1 : Odd' ψ) : G) with hu
    set u' : G := (((c' q).1 : Odd' ψ) : G) with hu'
    have huu : u ≠ u' := fun h => hq (Subtype.ext (Subtype.ext h))
    have hblock : u' ∈ blockFinset s u := by
      have := (c q).2.trans (c' q).2.symm
      exact (hr _ _).mp this
    have hus : ψ u = 1 := hval c q
    have hus' : ψ u' = 1 := hval c' q
    have mu : u ∈ seed c ∪ seed c' := Or.inl (Or.inr ⟨q, rfl⟩)
    have mu' : u' ∈ seed c ∪ seed c' := Or.inr (Or.inr ⟨q, rfl⟩)
    have m0 : (0 : G) ∈ seed c ∪ seed c' := Or.inl (Or.inl (Or.inl rfl))
    have ms : s ∈ seed c ∪ seed c' := Or.inl (Or.inl (Or.inr rfl))
    have hne0 : ∀ g : G, ψ g = 1 → g ≠ 0 := fun g hg h => by
      rw [h, hψ0] at hg; exact absurd hg (by decide)
    have hnes : ∀ g : G, ψ g = 1 → g ≠ s := fun g hg h => by
      rw [h, hψs] at hg; exact absurd hg (by decide)
    simp only [blockFinset, Finset.mem_insert, Finset.mem_singleton] at hblock
    rcases hblock with h | h | h | h
    · exact huu h.symm
    · -- u' = u + s
      refine hfree u mu s ms (hnes u hus) (fun e => huu (by rw [h, e])) ?_ (h ▸ mu')
      · intro e; have := congrArg ψ e; rw [map_add, hus, hψs] at this
        exact absurd this (by decide)
    · -- u' = -u
      refine hfree u mu u' mu' huu (fun e => hne0 u hus ?_) (fun e => hne0 u' hus' ?_) ?_
      · rw [h] at e; rw [← e]; abel
      · rw [h] at e ⊢; rw [← e]; abel
      · rw [h, add_neg_cancel]; exact m0
    · -- u' = -u + s
      refine hfree u mu u' mu' huu (fun e => hnes u hus ?_) (fun e => hnes u' hus' ?_) ?_
      · rw [h] at e; rw [← e]; abel
      · rw [h] at e ⊢; rw [← e]; abel
      · rw [h]; abel_nf; exact ms
  have hcard : Fintype.card C ≤ maxDistinctSumFreeCount G :=
    card_le_maxDistinctSumFreeCount seed key1 key2
  have hC : Fintype.card C = ∏ q, Fintype.card {x : Odd' ψ // Quotient.mk r x = q} :=
    Fintype.card_pi
  have hclass : ∀ x : Odd' ψ, Fintype.card {y : Odd' ψ // Quotient.mk r y = Quotient.mk r x} =
      (blockFinset s x).card := by
    intro x
    rw [← Fintype.card_coe (blockFinset s (x : G))]
    refine Fintype.card_congr
      { toFun := fun y => ⟨(y.1 : G), (hr x y.1).mp y.2.symm⟩
        invFun := fun g => ⟨⟨g.1, mem_blockFinset_psi ψ hψs x.2 g.2⟩,
          ((hr x ⟨g.1, mem_blockFinset_psi ψ hψs x.2 g.2⟩).mpr g.2).symm⟩
        left_inv := fun y => rfl
        right_inv := fun g => rfl }
  have hsum : Fintype.card (Odd' ψ) = ∑ q, Fintype.card {x : Odd' ψ // Quotient.mk r x = q} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm
  have hcq : ∀ q : Quotient r, Fintype.card {x : Odd' ψ // Quotient.mk r x = q} = 1 ∨
      Fintype.card {x : Odd' ψ // Quotient.mk r x = q} = 2 ∨
      Fintype.card {x : Odd' ψ // Quotient.mk r x = q} = 4 := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => rw [hclass x]; exact card_blockFinset hs x
  set e : Quotient r → ℕ := fun q =>
    if Fintype.card {x : Odd' ψ // Quotient.mk r x = q} = 1 then 2 else 1 with he
  have hprod_e : ∏ q, e q ≤ 2 := by
    have hfilter : (Finset.univ.filter fun q : Quotient r =>
        Fintype.card {x : Odd' ψ // Quotient.mk r x = q} = 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      induction a using Quotient.inductionOn with
      | h x =>
        induction b using Quotient.inductionOn with
        | h y =>
          rw [hclass] at ha hb
          have := hsing x y x.2 y.2 ha hb
          rw [show x = y from Subtype.ext this]
    calc ∏ q, e q = ∏ q ∈ Finset.univ.filter (fun q : Quotient r =>
          Fintype.card {x : Odd' ψ // Quotient.mk r x = q} = 1), 2 := by
          rw [Finset.prod_filter]
      _ = 2 ^ (Finset.univ.filter fun q : Quotient r =>
          Fintype.card {x : Odd' ψ // Quotient.mk r x = q} = 1).card := Finset.prod_const 2
      _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hfilter
      _ = 2 := by norm_num
  calc 2 ^ Fintype.card (Odd' ψ)
      = ∏ q, 2 ^ Fintype.card {x : Odd' ψ // Quotient.mk r x = q} := by
        rw [hsum, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ q, (Fintype.card {x : Odd' ψ // Quotient.mk r x = q} ^ 2 * e q) :=
        Finset.prod_le_prod fun q _ => pow_le_sq_mul _ (hcq q)
    _ = (∏ q, Fintype.card {x : Odd' ψ // Quotient.mk r x = q}) ^ 2 * ∏ q, e q := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ (maxDistinctSumFreeCount G) ^ 2 * 2 := by
        rw [← hC]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hcard 2) hprod_e
    _ = 2 * (maxDistinctSumFreeCount G) ^ 2 := by ring

omit [DecidableEq G] in
private theorem card_odd_mul_two (hψ : Function.Surjective ψ) :
    Fintype.card (Odd' ψ) * 2 = Fintype.card G := by
  classical
  obtain ⟨g, hg⟩ := hψ 1
  have h1 : Fintype.card {x : G // ψ x = 1} = Fintype.card {x : G // ψ x = 0} := by
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1 - g, by rw [map_sub, x.2, hg, sub_self]⟩
        invFun := fun x => ⟨x.1 + g, by rw [map_add, x.2, hg, zero_add]⟩
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  have hcompl : Fintype.card {x : G // ¬ ψ x = 1} = Fintype.card {x : G // ψ x = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · intro h
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (ψ x) with h' | h'
      · exact h'
      · exact absurd h' h
    · intro h; rw [h]; decide
  have := Fintype.card_subtype_compl (fun x : G => ψ x = 1)
  have hle := Fintype.card_subtype_le (fun x : G => ψ x = 1)
  change Fintype.card {x : G // ψ x = 1} * 2 = _
  omega

omit [Fintype G] in
private theorem block_card_one_imp {s x : G} (h : (blockFinset s x).card = 1) :
    s = 0 ∧ x + x = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hx : x ∈ blockFinset s x := by simp [blockFinset]
  have hxs : x + s ∈ blockFinset s x := by simp [blockFinset]
  have hnx : -x ∈ blockFinset s x := by simp [blockFinset]
  rw [ha, Finset.mem_singleton] at hx hxs hnx
  refine ⟨by simpa using hxs.trans hx.symm, ?_⟩
  have : -x = x := hnx.trans hx.symm
  calc x + x = -x + x := by rw [this]
    _ = 0 := neg_add_cancel x

omit [DecidableEq G] in
/-- **Proposition 2** (Hassler–Treglown): if `ψ : G → ℤ₂` is onto, then
`f*_max(G) ≥ 2 ^ ((|G| - 2) / 4)`. -/
public theorem two_rpow_le_of_index_two (hψ : Function.Surjective ψ) :
    (2 : ℝ) ^ (((Fintype.card G : ℝ) - 2) / 4) ≤ maxDistinctSumFreeCount G := by
  classical
  have hkey : 2 ^ Fintype.card (Odd' ψ) ≤ 2 * (maxDistinctSumFreeCount G) ^ 2 := by
    by_cases hex : ∃ s : G, ψ s = 0 ∧ s ≠ 0 ∧ s + s = 0
    · obtain ⟨s, hψs, hs0, hs⟩ := hex
      exact two_pow_card_odd_le ψ hψs hs fun x y _ _ hx _ => absurd (block_card_one_imp hx).1 hs0
    · push Not at hex
      refine two_pow_card_odd_le ψ (map_zero ψ) (add_zero 0) fun x y hx hy hxc hyc => ?_
      have h1 := (block_card_one_imp hxc).2
      have h2 := (block_card_one_imp hyc).2
      by_contra hne
      have := hex (x - y) (by rw [map_sub, hx, hy, sub_self]) (sub_ne_zero.mpr hne)
      apply this
      calc x - y + (x - y) = (x + x) - (y + y) := by abel
        _ = 0 := by rw [h1, h2, sub_self]
  have hcard := card_odd_mul_two ψ hψ
  set f := maxDistinctSumFreeCount G
  set m := Fintype.card (Odd' ψ)
  have hn : (Fintype.card G : ℝ) = 2 * m := by rw [← hcard]; push_cast; ring
  have hkeyR : (2 : ℝ) ^ (m : ℝ) ≤ 2 * (f : ℝ) ^ 2 := by
    rw [Real.rpow_natCast]; exact_mod_cast hkey
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  rw [hn]
  have hsq : ((2 : ℝ) ^ ((2 * (m : ℝ) - 2) / 4)) ^ 2 ≤ (f : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (2 * (m : ℝ) - 2) / 4 * ((2 : ℕ) : ℝ) = (m : ℝ) - 1 := by push_cast; ring
    rw [this, Real.rpow_sub (by norm_num), Real.rpow_one]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) hf0 (by norm_num)).mp hsq

end Lower

section Removal

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The tripartite graph of `F`: `(i, x) ~ (j, y)` for `i < j` when `y - x ∈ F`. -/
private def triGraph (F : Finset G) : SimpleGraph (Fin 3 × G) where
  Adj u v := (u.1 < v.1 ∧ v.2 - u.2 ∈ F) ∨ (v.1 < u.1 ∧ u.2 - v.2 ∈ F)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

private instance decTriGraphAdj (F : Finset G) : DecidableRel (triGraph F).Adj := fun u v => by
  unfold triGraph; infer_instance

/-- Schur pairs of `F`: `(a, b)` with `a, b, a + b ∈ F`. -/
private def schurPairs (F : Finset G) : Finset (G × G) :=
  (F ×ˢ F).filter fun p => p.1 + p.2 ∈ F

omit [Fintype G] [DecidableEq G] in
private theorem triGraph_adj_same {F : Finset G} {u v : Fin 3 × G} (h : (triGraph F).Adj u v) :
    u.1 ≠ v.1 := by
  rcases h with h | h
  · exact ne_of_lt h.1
  · exact (ne_of_lt h.1).symm

/-- Triangles of the tripartite graph come from Schur pairs. -/
private theorem card_cliqueFinset_triGraph_le (F : Finset G) :
    ((triGraph F).cliqueFinset 3).card ≤ Fintype.card G * (schurPairs F).card := by
  classical
  let T : Finset (G × G × G) := (univ ×ˢ univ ×ˢ univ).filter fun p =>
    p.2.1 - p.1 ∈ F ∧ p.2.2 - p.2.1 ∈ F ∧ p.2.2 - p.1 ∈ F
  let mk : G × G × G → Finset (Fin 3 × G) := fun p => {(0, p.1), (1, p.2.1), (2, p.2.2)}
  have hsub : (triGraph F).cliqueFinset 3 ⊆ T.image mk := by
    intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    have h1 := triGraph_adj_same hab
    have h2 := triGraph_adj_same hac
    have h3 := triGraph_adj_same hbc
    -- the three parts are a permutation of 0,1,2
    have key : ∀ p q r : Fin 3 × G, (triGraph F).Adj p q → (triGraph F).Adj p r →
        (triGraph F).Adj q r → p.1 = 0 → q.1 = 1 → r.1 = 2 →
        ({p, q, r} : Finset (Fin 3 × G)) ∈ T.image mk := by
      intro p q r hpq hpr hqr hp hq hr
      refine mem_image.mpr ⟨(p.2, q.2, r.2), ?_, ?_⟩
      · simp only [T, mem_filter, mem_product, mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · rcases hpq with h | h
          · exact h.2
          · exact absurd h.1 (by rw [hp, hq]; decide)
        · rcases hqr with h | h
          · exact h.2
          · exact absurd h.1 (by rw [hq, hr]; decide)
        · rcases hpr with h | h
          · exact h.2
          · exact absurd h.1 (by rw [hp, hr]; decide)
      · simp only [mk]
        rw [show ((0 : Fin 3), p.2) = p from Prod.ext hp.symm rfl,
          show ((1 : Fin 3), q.2) = q from Prod.ext hq.symm rfl,
          show ((2 : Fin 3), r.2) = r from Prod.ext hr.symm rfl]
    have hall : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have perm : ∀ x y z : Fin 3 × G, ({x, y, z} : Finset (Fin 3 × G)) = {y, x, z} ∧
        ({x, y, z} : Finset (Fin 3 × G)) = {x, z, y} := fun x y z =>
      ⟨Finset.insert_comm _ _ _, by rw [Finset.pair_comm]⟩
    rcases hall a.1 with ha | ha | ha <;> rcases hall b.1 with hb | hb | hb <;>
      rcases hall c.1 with hc | hc | hc <;>
      try first
      | exact absurd (ha.trans hb.symm) h1
      | exact absurd (ha.trans hc.symm) h2
      | exact absurd (hb.trans hc.symm) h3
    · exact key a b c hab hac hbc ha hb hc
    · rw [(perm a b c).2]; exact key a c b hac hab hbc.symm ha hc hb
    · rw [(perm a b c).1]; exact key b a c hab.symm hbc hac hb ha hc
    · have : ({a, b, c} : Finset (Fin 3 × G)) = {c, a, b} := by
        ext; simp only [mem_insert, mem_singleton]; tauto
      rw [this]; exact key c a b hac.symm hbc.symm hab hc ha hb
    · have : ({a, b, c} : Finset (Fin 3 × G)) = {b, c, a} := by
        ext; simp only [mem_insert, mem_singleton]; tauto
      rw [this]; exact key b c a hbc hab.symm hac.symm hb hc ha
    · have : ({a, b, c} : Finset (Fin 3 × G)) = {c, b, a} := by
        ext; simp only [mem_insert, mem_singleton]; tauto
      rw [this]; exact key c b a hbc.symm hac.symm hab.symm hc hb ha
  have hT : T.card = Fintype.card G * (schurPairs F).card := by
    rw [← card_univ, ← card_product]
    refine card_bij (fun p _ => (p.1, p.2.1 - p.1, p.2.2 - p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [T, mem_filter, mem_product, mem_univ, true_and] at hp
      simp only [schurPairs, mem_product, mem_univ, mem_filter, true_and]
      refine ⟨⟨hp.1, hp.2.1⟩, ?_⟩
      rw [show p.2.1 - p.1 + (p.2.2 - p.2.1) = p.2.2 - p.1 by abel]; exact hp.2.2
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have e2 : p.2.1 = q.2.1 := by rw [h1] at h2; exact sub_left_injective h2
      have e3 : p.2.2 = q.2.2 := by rw [e2] at h3; exact sub_left_injective h3
      exact Prod.ext h1 (Prod.ext e2 e3)
    · intro q hq
      simp only [schurPairs, mem_product, mem_univ, mem_filter, true_and] at hq
      refine ⟨(q.1, q.1 + q.2.1, q.1 + q.2.1 + q.2.2), ?_, ?_⟩
      · simp only [T, mem_filter, mem_product, mem_univ, true_and]
        refine ⟨by simpa using hq.1.1, by simpa using hq.1.2, ?_⟩
        rw [show q.1 + q.2.1 + q.2.2 - q.1 = q.2.1 + q.2.2 by abel]; exact hq.2
      · simp
  calc ((triGraph F).cliqueFinset 3).card ≤ (T.image mk).card := card_le_card hsub
    _ ≤ T.card := card_image_le
    _ = _ := hT

/-- Source part of the `p`-th pair of parts. -/
private def srcP : Fin 3 → Fin 3 := ![0, 1, 0]
/-- Target part of the `p`-th pair of parts. -/
private def dstP : Fin 3 → Fin 3 := ![1, 2, 2]

private theorem srcP_lt_dstP (p : Fin 3) : srcP p < dstP p := by fin_cases p <;> decide

private theorem src_dst_inj {p q : Fin 3} (h1 : srcP p = srcP q) (h2 : dstP p = dstP q) :
    p = q := by
  fin_cases p <;> fin_cases q <;> simp_all [srcP, dstP]

/-- **Arithmetic removal lemma for Schur triples**, from the triangle removal lemma. -/
private theorem exists_removal (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ (G : Type*) [AddCommGroup G]
    [Fintype G] [DecidableEq G] (F : Finset G),
    ((schurPairs F).card : ℝ) ≤ δ * (Fintype.card G : ℝ) ^ 2 →
    ∃ R ⊆ F, (R.card : ℝ) ≤ ε * Fintype.card G ∧ IsSumFreeSet ((F \ R : Finset G) : Set G) := by
  set ε' := ε / 27 with hε'
  have hε'pos : 0 < ε' := by positivity
  refine ⟨SimpleGraph.triangleRemovalBound ε', SimpleGraph.triangleRemovalBound_pos hε'pos, ?_⟩
  intro G _ _ _ F hF
  classical
  set n := Fintype.card G with hn
  have hnpos : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hδ := SimpleGraph.triangleRemovalBound_pos hε'pos
  -- few triangles
  have htri : (((triGraph F).cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound ε' * (Fintype.card (Fin 3 × G) : ℝ) ^ 3 := by
    have h1 : (((triGraph F).cliqueFinset 3).card : ℝ) ≤ n * (schurPairs F).card := by
      exact_mod_cast card_cliqueFinset_triGraph_le F
    have hcard : (Fintype.card (Fin 3 × G) : ℝ) = 3 * n := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hcard]
    calc (((triGraph F).cliqueFinset 3).card : ℝ) ≤ n * (schurPairs F).card := h1
      _ ≤ n * (SimpleGraph.triangleRemovalBound ε' * n ^ 2) := mul_le_mul_of_nonneg_left hF hnR.le
      _ < SimpleGraph.triangleRemovalBound ε' * (3 * n) ^ 3 := by nlinarith [pow_pos hnR 3]
  obtain ⟨G', hG'le, hdec, hedges, hfree⟩ := (triGraph F).triangle_removal htri
  -- removed edges
  let removed : Fin 3 → G → G → Prop := fun p x a =>
    ¬ G'.Adj (srcP p, x) (dstP p, x + a)
  let rc : Fin 3 → G → ℕ := fun p a => (univ.filter fun x => removed p x a).card
  have hadjF : ∀ p x a, a ∈ F → (triGraph F).Adj (srcP p, x) (dstP p, x + a) := by
    intro p x a ha
    left
    exact ⟨srcP_lt_dstP p, by simpa using ha⟩
  -- total removed
  have htotal : (∑ a ∈ F, ∑ p, (rc p a : ℝ)) < 9 * ε' * n ^ 2 := by
    let S : Finset (Fin 3 × G × G) := (univ ×ˢ univ ×ˢ F).filter fun t => removed t.1 t.2.1 t.2.2
    have hS : S.card = ∑ a ∈ F, ∑ p, rc p a := by
      rw [Finset.sum_comm]
      simp only [rc, S]
      rw [card_filter, sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_product_right]
      refine sum_congr rfl fun a _ => ?_
      rw [card_filter]
    have hinj : S.card ≤ ((triGraph F).edgeFinset \ G'.edgeFinset).card := by
      refine card_le_card_of_injOn (fun t => s((srcP t.1, t.2.1), (dstP t.1, t.2.1 + t.2.2)))
        ?_ ?_
      · intro t ht
        simp only [S, mem_product, mem_univ, true_and, coe_filter,
          Set.mem_ofPred_eq] at ht
        simp only [coe_sdiff, Set.mem_sdiff, mem_coe, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        exact ⟨hadjF _ _ _ ht.1, ht.2⟩
      · intro t ht t' ht' h
        simp only [Sym2.eq_iff, Prod.mk.injEq] at h
        rcases h with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
        · have hp := src_dst_inj h1 h3
          rw [h2] at h4
          exact Prod.ext hp (Prod.ext h2 (add_left_cancel h4))
        · exfalso
          have := srcP_lt_dstP t.1
          have := srcP_lt_dstP t'.1
          rw [h1] at *; rw [h3] at *
          omega
    have hsub : G'.edgeFinset ⊆ (triGraph F).edgeFinset := SimpleGraph.edgeFinset_mono hG'le
    have hcd : (((triGraph F).edgeFinset \ G'.edgeFinset).card : ℝ) =
        ((triGraph F).edgeFinset.card : ℝ) - G'.edgeFinset.card := by
      rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    have hcard : ((Fintype.card (Fin 3 × G) ^ 2 : ℕ) : ℝ) = 9 * n ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hcard] at hedges
    calc (∑ a ∈ F, ∑ p, (rc p a : ℝ)) = (S.card : ℝ) := by rw [hS]; push_cast; rfl
      _ ≤ (((triGraph F).edgeFinset \ G'.edgeFinset).card : ℝ) := by exact_mod_cast hinj
      _ = _ := hcd
      _ < ε' * (9 * n ^ 2) := hedges
      _ = 9 * ε' * n ^ 2 := by ring
  -- bad labels
  set R := F.filter fun a => ∃ p, n ≤ 3 * rc p a with hR
  refine ⟨R, filter_subset _ _, ?_, ?_⟩
  · have hle : (R.card : ℝ) * n ≤ 3 * ∑ a ∈ F, ∑ p, (rc p a : ℝ) := by
      calc (R.card : ℝ) * n = ∑ a ∈ R, (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ R, 3 * ∑ p, (rc p a : ℝ) := by
            refine sum_le_sum fun a ha => ?_
            obtain ⟨p, hp⟩ := (mem_filter.mp ha).2
            have : (rc p a : ℝ) ≤ ∑ q, (rc q a : ℝ) :=
              single_le_sum (f := fun q => (rc q a : ℝ)) (fun q _ => Nat.cast_nonneg _)
                (mem_univ p)
            have hp' : (n : ℝ) ≤ 3 * rc p a := by exact_mod_cast hp
            linarith
        _ ≤ ∑ a ∈ F, 3 * ∑ p, (rc p a : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (f := fun a => 3 * ∑ p, (rc p a : ℝ))
              (filter_subset _ _) fun a _ _ =>
                mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
        _ = 3 * ∑ a ∈ F, ∑ p, (rc p a : ℝ) := by rw [mul_sum]
    have h27 : (R.card : ℝ) * n < 27 * ε' * n * n := by
      calc (R.card : ℝ) * n ≤ 3 * ∑ a ∈ F, ∑ p, (rc p a : ℝ) := hle
        _ < 3 * (9 * ε' * n ^ 2) := by linarith
        _ = 27 * ε' * n * n := by ring
    have : (R.card : ℝ) < 27 * ε' * n := lt_of_mul_lt_mul_right h27 hnR.le
    rw [hε'] at this
    linarith
  · intro a ha b hb hab
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at ha hb hab
    have notR : ∀ c, c ∈ F → c ∉ R → ∀ p, 3 * rc p c < n := by
      intro c hc hcR p
      by_contra h
      push Not at h
      exact hcR (mem_filter.mpr ⟨hc, p, h⟩)
    have h0 := notR a ha.1 ha.2 0
    have h1 := notR b hb.1 hb.2 1
    have h2 := notR (a + b) hab.1 hab.2 2
    -- every x loses an edge
    have hcov : ∀ x : G, removed 0 x a ∨ removed 1 (x + a) b ∨ removed 2 x (a + b) := by
      intro x
      by_contra h
      push Not at h
      obtain ⟨e0, e1, e2⟩ := h
      simp only [removed, not_not] at e0 e1 e2
      apply hfree {((0 : Fin 3), x), ((1 : Fin 3), x + a), ((2 : Fin 3), x + a + b)}
      rw [SimpleGraph.is3Clique_triple_iff]
      refine ⟨by simpa [srcP, dstP] using e0, ?_, ?_⟩
      · simpa [srcP, dstP, add_assoc] using e2
      · simpa [srcP, dstP] using e1
    have hcount : n ≤ rc 0 a + rc 1 b + rc 2 (a + b) := by
      have hb' : (univ.filter fun x => removed 1 (x + a) b).card = rc 1 b := by
        refine card_bij (fun x _ => x + a) ?_ ?_ ?_
        · intro x hx; simpa using hx
        · intro x _ y _ h; exact add_right_cancel h
        · intro y hy
          refine ⟨y - a, ?_, by abel⟩
          simpa using hy
      calc n = (univ : Finset G).card := (card_univ).symm
        _ ≤ ((univ.filter fun x => removed 0 x a) ∪ (univ.filter fun x => removed 1 (x + a) b) ∪
            (univ.filter fun x => removed 2 x (a + b))).card := by
            refine card_le_card fun x _ => ?_
            rcases hcov x with h | h | h <;> simp [h]
        _ ≤ (univ.filter fun x => removed 0 x a).card +
            (univ.filter fun x => removed 1 (x + a) b).card +
            (univ.filter fun x => removed 2 x (a + b)).card :=
            (card_union_le _ _).trans (by gcongr; exact card_union_le _ _)
        _ = rc 0 a + rc 1 b + rc 2 (a + b) := by rw [hb']
    omega

end Removal

section Greedy

variable {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (τ : ℕ)

/-- The greedy container process: repeatedly take a vertex of degree at least `τ` in the current
set; if it is in `Y`, record it and delete its closed neighbourhood, otherwise delete it. Returns
the final set and the recorded vertices. -/
private noncomputable def greedy (Y : Finset V) (A : Finset V) : Finset V × Finset V :=
  if h : ∃ v ∈ A, τ ≤ (A.filter (Γ.Adj v)).card then
    if Classical.choose h ∈ Y then
      ((greedy Y (A \ insert (Classical.choose h) (A.filter (Γ.Adj (Classical.choose h))))).1,
        insert (Classical.choose h)
          (greedy Y (A \ insert (Classical.choose h) (A.filter (Γ.Adj (Classical.choose h))))).2)
    else greedy Y (A.erase (Classical.choose h))
  else (A, ∅)
termination_by A.card
decreasing_by
  · exact card_lt_card (sdiff_ssubset (insert_subset (Classical.choose_spec h).1
      (filter_subset _ _)) ⟨_, mem_insert_self _ _⟩)
  · exact card_erase_lt_of_mem (Classical.choose_spec h).1

variable {Γ τ}

private theorem greedy_spec (Y A : Finset V) :
    (greedy Γ τ Y A).1 ⊆ A ∧ (greedy Γ τ Y A).2 ⊆ A ∩ Y ∧
    (∀ v ∈ (greedy Γ τ Y A).1, ((greedy Γ τ Y A).1.filter (Γ.Adj v)).card < τ) ∧
    (τ + 1) * (greedy Γ τ Y A).2.card + (greedy Γ τ Y A).1.card ≤ A.card := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rw [greedy]
    split_ifs with h hv
    · set v := Classical.choose h
      have hvA : v ∈ A := (Classical.choose_spec h).1
      have hdeg : τ ≤ (A.filter (Γ.Adj v)).card := (Classical.choose_spec h).2
      set A' := A \ insert v (A.filter (Γ.Adj v))
      have hsub : insert v (A.filter (Γ.Adj v)) ⊆ A := insert_subset hvA (filter_subset _ _)
      have hA' : A' ⊂ A := sdiff_ssubset hsub ⟨_, mem_insert_self _ _⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih A' hA'
      refine ⟨h1.trans (sdiff_subset), ?_, h3, ?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_inter.mpr ⟨hvA, hv⟩
        · have := h2 hw
          exact mem_inter.mpr ⟨sdiff_subset (mem_inter.mp this).1, (mem_inter.mp this).2⟩
      · have hvnot : v ∉ (greedy Γ τ Y A').2 := fun hm =>
          (mem_sdiff.mp (mem_inter.mp (h2 hm)).1).2 (mem_insert_self _ _)
        rw [card_insert_of_notMem hvnot]
        have hcard : A'.card + (insert v (A.filter (Γ.Adj v))).card = A.card := by
          rw [card_sdiff_of_subset hsub]; exact Nat.sub_add_cancel (card_le_card hsub)
        have hins : (insert v (A.filter (Γ.Adj v))).card = (A.filter (Γ.Adj v)).card + 1 := by
          rw [card_insert_of_notMem]; simp
        nlinarith
    · set v := Classical.choose h
      have hvA : v ∈ A := (Classical.choose_spec h).1
      obtain ⟨h1, h2, h3, h4⟩ := ih (A.erase v) (erase_ssubset hvA)
      refine ⟨h1.trans (erase_subset _ _), fun w hw => ?_, h3, ?_⟩
      · have := h2 hw
        exact mem_inter.mpr ⟨erase_subset _ _ (mem_inter.mp this).1, (mem_inter.mp this).2⟩
      · have := card_erase_of_mem hvA
        omega
    · push Not at h
      refine ⟨Subset.rfl, by simp, fun v hv => h v hv, by simp⟩

private theorem greedy_pos {Y A : Finset V} (h : ∃ v ∈ A, τ ≤ (A.filter (Γ.Adj v)).card)
    (hv : Classical.choose h ∈ Y) :
    greedy Γ τ Y A = ((greedy Γ τ Y (A \ insert (Classical.choose h)
      (A.filter (Γ.Adj (Classical.choose h))))).1, insert (Classical.choose h)
        (greedy Γ τ Y (A \ insert (Classical.choose h)
          (A.filter (Γ.Adj (Classical.choose h))))).2) := by
  rw [greedy, dite_eq_left_of_eq_true (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true hv)]

private theorem greedy_neg {Y A : Finset V} (h : ∃ v ∈ A, τ ≤ (A.filter (Γ.Adj v)).card)
    (hv : Classical.choose h ∉ Y) :
    greedy Γ τ Y A = greedy Γ τ Y (A.erase (Classical.choose h)) := by
  rw [greedy, dite_eq_left_of_eq_true (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false hv)]

private theorem greedy_stop {Y A : Finset V} (h : ¬ ∃ v ∈ A, τ ≤ (A.filter (Γ.Adj v)).card) :
    greedy Γ τ Y A = (A, ∅) := by
  rw [greedy, dite_eq_right_of_eq_false (eq_false h)]

/-- Running the process with its own recorded vertices in place of `Y` gives the same run. -/
private theorem greedy_self_aux (I A : Finset V) : ∀ J : Finset V,
    (∀ v ∈ A, v ∈ J ↔ v ∈ (greedy Γ τ I A).2) → greedy Γ τ J A = greedy Γ τ I A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro J hJ
    by_cases h : ∃ v ∈ A, τ ≤ (A.filter (Γ.Adj v)).card
    · set v := Classical.choose h with hvdef
      have hvA : v ∈ A := (Classical.choose_spec h).1
      by_cases hvI : v ∈ I
      · have hsub : insert v (A.filter (Γ.Adj v)) ⊆ A := insert_subset hvA (filter_subset _ _)
        have hA' := sdiff_ssubset hsub ⟨_, mem_insert_self _ _⟩
        set A' := A \ insert v (A.filter (Γ.Adj v)) with hA'def
        have hI := greedy_pos (Γ := Γ) (τ := τ) h hvI
        rw [← hvdef, ← hA'def] at hI
        have hvJ : v ∈ J := (hJ v hvA).mpr (by rw [hI]; exact mem_insert_self _ _)
        rw [greedy_pos h hvJ, hI]
        have := ih A' hA' J fun w hw => by
          have hwv : w ≠ v := fun e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_self _ _)
          rw [hJ w (sdiff_subset hw), hI]
          simp [hwv]
        rw [this]
      · have hI := greedy_neg (Γ := Γ) (τ := τ) h hvI
        rw [← hvdef] at hI
        have hvJ : v ∉ J := fun hv => by
          have := (hJ v hvA).mp hv
          rw [hI] at this
          have := (greedy_spec (Γ := Γ) (τ := τ) I (A.erase v)).2.1 this
          exact (mem_erase.mp (mem_inter.mp this).1).1 rfl
        rw [greedy_neg h hvJ, hI]
        exact ih _ (erase_ssubset hvA) J fun w hw => by
          rw [hJ w (erase_subset _ _ hw), hI]
    · rw [greedy_stop h, greedy_stop h]

private theorem greedy_self (I A : Finset V) : greedy Γ τ (greedy Γ τ I A).2 A = greedy Γ τ I A :=
  greedy_self_aux I A _ fun _ _ => Iff.rfl

/-- Independent sets survive: the recorded vertices plus the final set contain `I ∩ A`. -/
private theorem greedy_cover (I A : Finset V) (hI : ∀ u ∈ I, ∀ w ∈ I, ¬ Γ.Adj u w) :
    I ∩ A ⊆ (greedy Γ τ I A).1 ∪ (greedy Γ τ I A).2 := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rw [greedy]
    split_ifs with h hv
    · set v := Classical.choose h
      have hvA : v ∈ A := (Classical.choose_spec h).1
      have hsub : insert v (A.filter (Γ.Adj v)) ⊆ A := insert_subset hvA (filter_subset _ _)
      have hA' := sdiff_ssubset hsub ⟨_, mem_insert_self _ _⟩
      intro w hw
      obtain ⟨hwI, hwA⟩ := mem_inter.mp hw
      by_cases hwv : w = v
      · subst hwv; exact mem_union_right _ (mem_insert_self _ _)
      · have hwA' : w ∈ A \ insert v (A.filter (Γ.Adj v)) := by
          refine mem_sdiff.mpr ⟨hwA, ?_⟩
          simp only [mem_insert, mem_filter, not_or, not_and]
          exact ⟨hwv, fun _ hadj => hI v hv w hwI hadj⟩
        rcases mem_union.mp (ih _ hA' (mem_inter.mpr ⟨hwI, hwA'⟩)) with h' | h'
        · exact mem_union_left _ h'
        · exact mem_union_right _ (mem_insert_of_mem h')
    · set v := Classical.choose h
      have hvA : v ∈ A := (Classical.choose_spec h).1
      intro w hw
      obtain ⟨hwI, hwA⟩ := mem_inter.mp hw
      have hwv : w ≠ v := fun e => hv (e ▸ hwI)
      exact ih _ (erase_ssubset hvA) (mem_inter.mpr ⟨hwI, mem_erase.mpr ⟨hwv, hwA⟩⟩)
    · intro w hw; exact mem_union_left _ (mem_inter.mp hw).2

end Greedy

section Triples

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Ordered distinct Schur pairs inside `C`. -/
private def dTriples (C : Finset G) : Finset (G × G) :=
  (C ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ≠ p.1 ∧ p.1 + p.2 ≠ p.2 ∧ p.1 + p.2 ∈ C

/-- Number of distinct Schur pairs of `C` through `v`. -/
private def tdeg (C : Finset G) (v : G) : ℕ :=
  ((dTriples C).filter fun p => v = p.1 ∨ v = p.2 ∨ v = p.1 + p.2).card

/-- The distinct link graph of `T` on `G`. -/
private def linkG (T : Finset G) : SimpleGraph G where
  Adj x y := DistinctLinkAdj (T : Set G) x y
  symm := ⟨fun x y ⟨hxy, s, hs, hxs, hys, h⟩ => ⟨hxy.symm, s, hs, hys, hxs, by
    rcases h with h | h | h
    · exact Or.inl (by rw [add_comm]; exact h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

private noncomputable instance decLinkGAdj (T : Finset G) : DecidableRel (linkG T).Adj :=
  fun x y => by
    unfold linkG DistinctLinkAdj; exact Classical.dec _

omit [Fintype G] in
private theorem mem_dTriples {C : Finset G} {p : G × G} : p ∈ dTriples C ↔ p.1 ∈ C ∧ p.2 ∈ C ∧
    p.1 ≠ p.2 ∧ p.1 + p.2 ≠ p.1 ∧ p.1 + p.2 ≠ p.2 ∧ p.1 + p.2 ∈ C := by
  simp [dTriples, and_assoc]

omit [Fintype G] in
private theorem dTriples_card_le_sum_tdeg (C : Finset G) :
    (dTriples C).card ≤ ∑ v ∈ C, tdeg C v := by
  rw [card_eq_sum_card_fiberwise (f := fun p : G × G => p.1) (t := C)
    (fun p hp => (mem_dTriples.mp hp).1)]
  refine sum_le_sum fun v _ => card_le_card fun p hp => ?_
  simp only [mem_filter] at hp ⊢
  exact ⟨hp.1, Or.inl hp.2.symm⟩

private theorem tdeg_le (C : Finset G) (v : G) : tdeg C v ≤ 3 * Fintype.card G := by
  unfold tdeg
  have hsub : ((dTriples C).filter fun p => v = p.1 ∨ v = p.2 ∨ v = p.1 + p.2) ⊆
      (univ.image fun y => (v, y)) ∪ (univ.image fun x => (x, v)) ∪
        (univ.image fun x => (x, v - x)) := by
    intro p hp
    simp only [mem_filter] at hp
    simp only [mem_union, mem_image, mem_univ, true_and]
    rcases hp.2 with h | h | h
    · left; left; exact ⟨p.2, by rw [h]⟩
    · left; right; exact ⟨p.1, by rw [h]⟩
    · right; exact ⟨p.1, by rw [h]; ext <;> simp⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ Fintype.card G + Fintype.card G + Fintype.card G := by
        gcongr <;> exact card_image_le.trans (card_univ.le)
    _ = 3 * Fintype.card G := by ring

omit [Fintype G] [DecidableEq G] in
private theorem linkG_deg_le (T X : Finset G) (x : G) :
    (X.filter ((linkG T).Adj x)).card ≤ 3 * T.card := by
  classical
  have hsub : X.filter ((linkG T).Adj x) ⊆
      (T.image fun t => t - x) ∪ (T.image fun t => x + t) ∪ (T.image fun t => x - t) := by
    intro y hy
    obtain ⟨-, ⟨-, t, ht, -, -, h⟩⟩ := mem_filter.mp hy
    simp only [mem_union, mem_image]
    rcases h with h | h | h
    · left; left; exact ⟨t, ht, by rw [← h]; abel⟩
    · left; right; exact ⟨t, ht, h⟩
    · right; exact ⟨t, ht, by rw [← h]; abel⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ T.card + T.card + T.card :=
        Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
    _ = 3 * T.card := by ring

/-- Ordered adjacent pairs of `linkG T` inside `X`. -/
private noncomputable def eLink (T X : Finset G) : Finset (G × G) :=
  (X ×ˢ X).filter fun p => (linkG T).Adj p.1 p.2

omit [Fintype G] in
/-- Each Schur pair through a seed vertex gives an adjacent pair of the other two elements. -/
private theorem sum_tdeg_le_eLink (T C : Finset G) :
    ∑ t ∈ T, tdeg C t ≤ 3 * (eLink T C).card := by
  classical
  let Q : Finset (G × (G × G)) := (T ×ˢ dTriples C).filter fun q =>
    q.1 = q.2.1 ∨ q.1 = q.2.2 ∨ q.1 = q.2.1 + q.2.2
  have hQ : Q.card = ∑ t ∈ T, tdeg C t := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun t _ => ?_
    rw [tdeg, card_filter]
  let Φ : G × (G × G) → G × G := fun q =>
    if q.1 = q.2.1 then (q.2.2, q.2.1 + q.2.2)
    else if q.1 = q.2.2 then (q.2.1, q.2.1 + q.2.2) else (q.2.1, q.2.2)
  have hmaps : ∀ q ∈ Q, Φ q ∈ eLink T C := by
    intro q hq
    simp only [Q, mem_filter, mem_product] at hq
    obtain ⟨⟨htT, hp⟩, hcase⟩ := hq
    obtain ⟨h1, h2, hne, hne1, hne2, h3⟩ := mem_dTriples.mp hp
    simp only [eLink, mem_filter, mem_product]
    by_cases ha : q.1 = q.2.1
    · simp only [Φ, ite_eq_left ha]
      refine ⟨⟨h2, h3⟩, Ne.symm hne2, q.1, htT, ?_, ?_, Or.inr (Or.inl ?_)⟩
      · rw [ha]; exact Ne.symm hne
      · rw [ha]; exact hne1
      · rw [ha, add_comm]
    · by_cases hb : q.1 = q.2.2
      · simp only [Φ, ite_eq_right ha, ite_eq_left hb]
        refine ⟨⟨h1, h3⟩, Ne.symm hne1, q.1, htT, ?_, ?_, Or.inr (Or.inl ?_)⟩
        · rw [hb]; exact hne
        · rw [hb]; exact hne2
        · rw [hb]
      · have hc : q.1 = q.2.1 + q.2.2 := by tauto
        simp only [Φ, ite_eq_right ha, ite_eq_right hb]
        exact ⟨⟨h1, h2⟩, hne, q.1, htT, Ne.symm ha, Ne.symm hb, Or.inl hc.symm⟩
  have hfib : ∀ b ∈ eLink T C, (Q.filter fun q => Φ q = b).card ≤ 3 := by
    intro b _
    have hsub : Q.filter (fun q => Φ q = b) ⊆
        {(b.2 - b.1, (b.2 - b.1, b.1)), (b.2 - b.1, (b.1, b.2 - b.1)),
          (b.1 + b.2, (b.1, b.2))} := by
      intro q hq
      simp only [Q, mem_filter, mem_product] at hq
      obtain ⟨⟨⟨-, -⟩, hcase⟩, hΦ⟩ := hq
      simp only [mem_insert, mem_singleton]
      by_cases ha : q.1 = q.2.1
      · simp only [Φ, ite_eq_left ha] at hΦ
        left
        rw [← hΦ]
        ext
        · simp [ha]
        · simp
        · simp
      · by_cases hb : q.1 = q.2.2
        · simp only [Φ, ite_eq_right ha, ite_eq_left hb] at hΦ
          right; left
          rw [← hΦ]
          ext
          · simp [hb]
          · simp
          · simp
        · have hc : q.1 = q.2.1 + q.2.2 := by tauto
          simp only [Φ, ite_eq_right ha, ite_eq_right hb] at hΦ
          right; right
          rw [← hΦ]
          ext
          · simp [hc]
          · simp
          · simp
    exact (card_le_card hsub).trans (card_le_three)
  rw [← hQ]
  exact card_le_mul_card_image_of_maps_to hmaps 3 hfib

end Triples

section Step

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Vertices of `C` in many distinct Schur pairs of `C`. -/
private noncomputable def highDeg (δ : ℝ) (C : Finset G) : Finset G :=
  C.filter fun v => δ * Fintype.card G / 2 ≤ (tdeg C v : ℝ)

private theorem card_highDeg {δ : ℝ} (hδ : 0 < δ) (C : Finset G)
    (hC : δ * (Fintype.card G : ℝ) ^ 2 ≤ (dTriples C).card) :
    δ * Fintype.card G / 6 ≤ (highDeg δ C).card := by
  classical
  set n := Fintype.card G
  set D := highDeg δ C
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hsum : ((dTriples C).card : ℝ) ≤ ∑ v ∈ C, (tdeg C v : ℝ) := by
    exact_mod_cast dTriples_card_le_sum_tdeg C
  have hsplit : ∑ v ∈ C, (tdeg C v : ℝ) = ∑ v ∈ D, (tdeg C v : ℝ) +
      ∑ v ∈ C.filter (fun v => ¬ (δ * n / 2 ≤ (tdeg C v : ℝ))), (tdeg C v : ℝ) :=
    (sum_filter_add_sum_filter_not C _ _).symm
  have hlow : ∑ v ∈ C.filter (fun v => ¬ (δ * n / 2 ≤ (tdeg C v : ℝ))), (tdeg C v : ℝ) ≤
      n * (δ * n / 2) := by
    calc _ ≤ ∑ v ∈ C.filter (fun v => ¬ (δ * n / 2 ≤ (tdeg C v : ℝ))), δ * n / 2 :=
          sum_le_sum fun v hv => le_of_lt (not_le.mp (mem_filter.mp hv).2)
      _ = (C.filter (fun v => ¬ (δ * n / 2 ≤ (tdeg C v : ℝ)))).card * (δ * n / 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ n * (δ * n / 2) := by
          gcongr
          exact_mod_cast (card_le_card (filter_subset _ _)).trans (card_le_univ C)
  have hhigh : ∑ v ∈ D, (tdeg C v : ℝ) ≤ D.card * (3 * n) := by
    calc _ ≤ ∑ v ∈ D, (3 * n : ℝ) := sum_le_sum fun v _ => by exact_mod_cast tdeg_le C v
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  nlinarith

/-- For a seed of high-degree vertices the final set is much smaller than `C`. -/
private theorem card_greedy_final {δ : ℝ} (C T₁ J : Finset G) (hT₁ : T₁ ⊆ highDeg δ C)
    (τ : ℕ) (hτ : (τ : ℝ) ≤ T₁.card * δ / 12) (hT₁ne : 0 < T₁.card) :
    ((greedy (linkG T₁) τ J C).1.card : ℝ) ≤ C.card - δ * Fintype.card G / 72 := by
  classical
  set n := Fintype.card G
  set fin := (greedy (linkG T₁) τ J C).1
  set d := T₁.card
  obtain ⟨hfinC, -, hdeg, -⟩ := greedy_spec (Γ := linkG T₁) (τ := τ) J C
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hT₁ne
  -- many edges in C
  have hsumdeg : (d : ℝ) * (δ * n / 2) ≤ ∑ t ∈ T₁, (tdeg C t : ℝ) := by
    calc (d : ℝ) * (δ * n / 2) = ∑ _t ∈ T₁, δ * n / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun t ht => (mem_filter.mp (hT₁ ht)).2
  have heC : (d : ℝ) * (δ * n / 2) ≤ 3 * (eLink T₁ C).card := by
    have := sum_tdeg_le_eLink T₁ C
    have : (∑ t ∈ T₁, (tdeg C t : ℝ)) ≤ 3 * (eLink T₁ C).card := by exact_mod_cast this
    linarith
  -- few edges in the final set
  have hefin : ((eLink T₁ fin).card : ℝ) ≤ τ * n := by
    have : (eLink T₁ fin).card ≤ ∑ u ∈ fin, (fin.filter ((linkG T₁).Adj u)).card := by
      rw [eLink, card_eq_sum_card_fiberwise (f := fun p : G × G => p.1) (t := fin)
        (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
      refine sum_le_sum fun u _ => ?_
      refine card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
      · simp only [mem_filter, mem_product, coe_filter, Set.mem_ofPred_eq] at hp
        exact mem_filter.mpr ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
      · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) h
    have h2 : ∑ u ∈ fin, (fin.filter ((linkG T₁).Adj u)).card ≤ fin.card * τ := by
      calc _ ≤ ∑ _u ∈ fin, τ := sum_le_sum fun u hu => (hdeg u hu).le
        _ = _ := by rw [sum_const, smul_eq_mul]
    have h3 : fin.card ≤ n := card_le_univ _
    have : ((eLink T₁ fin).card : ℝ) ≤ fin.card * τ := by exact_mod_cast this.trans h2
    have h3' : (fin.card : ℝ) ≤ n := by exact_mod_cast h3
    nlinarith [Nat.cast_nonneg (α := ℝ) τ]
  -- edges touching the removed part
  have hdiff : ((eLink T₁ C).card : ℝ) ≤ (eLink T₁ fin).card + 2 * ((C \ fin).card * (3 * d)) := by
    have hsplit : eLink T₁ C ⊆ eLink T₁ fin ∪
        ((eLink T₁ C).filter fun p => p.1 ∈ C \ fin) ∪
        ((eLink T₁ C).filter fun p => p.2 ∈ C \ fin) := by
      intro p hp
      simp only [eLink, mem_filter, mem_product] at hp
      simp only [mem_union, eLink, mem_filter, mem_product, mem_sdiff]
      by_cases h1 : p.1 ∈ fin
      · by_cases h2 : p.2 ∈ fin
        · left; left; exact ⟨⟨h1, h2⟩, hp.2⟩
        · right; exact ⟨⟨hp.1, hp.2⟩, hp.1.2, h2⟩
      · left; right; exact ⟨⟨hp.1, hp.2⟩, hp.1.1, h1⟩
    have hA : ((eLink T₁ C).filter fun p => p.1 ∈ C \ fin).card ≤ (C \ fin).card * (3 * d) := by
      rw [card_eq_sum_card_fiberwise (f := fun p : G × G => p.1) (t := C \ fin)
        (s := (eLink T₁ C).filter fun p => p.1 ∈ C \ fin) (fun p hp => (mem_filter.mp hp).2)]
      calc _ ≤ ∑ _u ∈ C \ fin, 3 * d := sum_le_sum fun u _ => by
            refine (card_le_card_of_injOn (fun p => p.2) (t := C.filter ((linkG T₁).Adj u))
              (fun p hp => ?_) (fun p hp q hq h => ?_)).trans (linkG_deg_le T₁ C u)
            · simp only [coe_filter, mem_filter, eLink, mem_product, Set.mem_ofPred_eq] at hp ⊢
              exact ⟨hp.1.1.1.2, hp.2 ▸ hp.1.1.2⟩
            · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hp hq
              exact Prod.ext (hp.2.trans hq.2.symm) h
        _ = _ := by rw [sum_const, smul_eq_mul]
    have hB : ((eLink T₁ C).filter fun p => p.2 ∈ C \ fin).card ≤ (C \ fin).card * (3 * d) := by
      rw [card_eq_sum_card_fiberwise (f := fun p : G × G => p.2) (t := C \ fin)
        (s := (eLink T₁ C).filter fun p => p.2 ∈ C \ fin) (fun p hp => (mem_filter.mp hp).2)]
      calc _ ≤ ∑ _u ∈ C \ fin, 3 * d := sum_le_sum fun u _ => by
            refine (card_le_card_of_injOn (fun p => p.1) (t := C.filter ((linkG T₁).Adj u))
              (fun p hp => ?_) (fun p hp q hq h => ?_)).trans (linkG_deg_le T₁ C u)
            · simp only [coe_filter, mem_filter, eLink, mem_product, Set.mem_ofPred_eq] at hp ⊢
              exact ⟨hp.1.1.1.1, (hp.2 ▸ hp.1.1.2 : (linkG T₁).Adj _ u).symm⟩
            · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hp hq
              exact Prod.ext h (hp.2.trans hq.2.symm)
        _ = _ := by rw [sum_const, smul_eq_mul]
    have := (card_le_card hsplit).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have : (eLink T₁ C).card ≤ (eLink T₁ fin).card + 2 * ((C \ fin).card * (3 * d)) := by omega
    exact_mod_cast this
  have hcard : (fin.card : ℝ) = C.card - (C \ fin).card := by
    rw [card_sdiff_of_subset hfinC, Nat.cast_sub (card_le_card hfinC)]; ring
  have hτ' : (τ : ℝ) * n ≤ d * δ * n / 12 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  -- conclude
  have key : (d : ℝ) * (δ * n / 72) ≤ d * (C \ fin).card := by nlinarith
  have : δ * n / 72 ≤ (C \ fin).card := le_of_mul_le_mul_left key hdpos
  rw [hcard]; linarith

end Step

section Family

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- One container step. -/
private noncomputable def stepFam (δ β : ℝ) (d τ : ℕ) (C : Finset G) : Finset (Finset G) :=
  ((univ : Finset G).powerset.filter (fun X => (X.card : ℝ) < β * Fintype.card G)).image
      (fun X => (C \ highDeg δ C) ∪ X) ∪
  (((highDeg δ C).powersetCard d) ×ˢ
      ((univ : Finset G).powerset.filter
        (fun J => (J.card : ℝ) ≤ Fintype.card G / (τ + 1)))).image
      (fun p => (greedy (linkG p.1) τ p.2 C).1 ∪ p.2 ∪ p.1)

/-- A bound on the size of a step family, independent of the set. -/
private noncomputable def stepBound (G : Type*) [Fintype G] (β : ℝ) (d τ : ℕ) : ℕ :=
  ((univ : Finset G).powerset.filter (fun X => (X.card : ℝ) < β * Fintype.card G)).card +
  ((univ : Finset G).powersetCard d).card *
    ((univ : Finset G).powerset.filter (fun J => (J.card : ℝ) ≤ Fintype.card G / (τ + 1))).card

private theorem card_stepFam_le (δ β : ℝ) (d τ : ℕ) (C : Finset G) :
    (stepFam δ β d τ C).card ≤ stepBound G β d τ := by
  unfold stepFam stepBound
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans ?_))
  rw [card_product]
  exact Nat.mul_le_mul_right _ (card_le_card (powersetCard_mono (subset_univ _)))

private theorem stepFam_small {δ β : ℝ} {d τ : ℕ} (hδ : 0 < δ) (C : Finset G)
    (hC : δ * (Fintype.card G : ℝ) ^ 2 ≤ (dTriples C).card) (hβ : β ≤ δ / 12)
    (hτ : (τ : ℝ) ≤ d * δ / 12) (hd : 0 < d)
    (hsmall : (Fintype.card G : ℝ) / (τ + 1) + d ≤ δ * Fintype.card G / 144) :
    ∀ P ∈ stepFam δ β d τ C, (P.card : ℝ) ≤ C.card - δ * Fintype.card G / 144 := by
  classical
  set n := Fintype.card G
  have hD := card_highDeg hδ C hC
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  intro P hP
  rcases mem_union.mp hP with h | h
  · obtain ⟨X, hX, rfl⟩ := mem_image.mp h
    have hXc : (X.card : ℝ) < β * n := (mem_filter.mp hX).2
    have hsub : highDeg δ C ⊆ C := filter_subset _ _
    have hsd : ((C \ highDeg δ C).card : ℝ) = C.card - (highDeg δ C).card := by
      rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    have := card_union_le (C \ highDeg δ C) X
    have : (((C \ highDeg δ C) ∪ X).card : ℝ) ≤ (C \ highDeg δ C).card + X.card := by
      exact_mod_cast this
    nlinarith
  · obtain ⟨⟨T₁, J⟩, hp, rfl⟩ := mem_image.mp h
    simp only [mem_product, mem_powersetCard, mem_filter] at hp
    obtain ⟨⟨hT₁D, hT₁c⟩, -, hJc⟩ := hp
    have hfin := card_greedy_final C T₁ J hT₁D τ (by rw [hT₁c]; exact hτ)
      (by rw [hT₁c]; exact hd)
    have h1 := card_union_le ((greedy (linkG T₁) τ J C).1 ∪ J) T₁
    have h2 := card_union_le (greedy (linkG T₁) τ J C).1 J
    have h3 : ((greedy (linkG T₁) τ J C).1 ∪ J ∪ T₁).card ≤
        (greedy (linkG T₁) τ J C).1.card + J.card + T₁.card := h1.trans (Nat.add_le_add_right h2 _)
    have : ((((greedy (linkG T₁) τ J C).1 ∪ J) ∪ T₁).card : ℝ) ≤
        (greedy (linkG T₁) τ J C).1.card + J.card + T₁.card := by exact_mod_cast h3
    rw [hT₁c] at this
    simp only
    linarith

private theorem stepFam_cover {δ β : ℝ} {d τ : ℕ} (C : Finset G)
    (hβd : (d : ℝ) ≤ β * Fintype.card G)
    (S : Finset G) (hSC : S ⊆ C) (hS : IsDistinctSumFreeSet (S : Set G)) :
    ∃ P ∈ stepFam δ β d τ C, S ⊆ P := by
  classical
  set n := Fintype.card G
  set D := highDeg δ C
  by_cases hsmall : ((S ∩ D).card : ℝ) < β * n
  · refine ⟨(C \ D) ∪ (S ∩ D), mem_union_left _ (mem_image.mpr ⟨S ∩ D, ?_, rfl⟩), ?_⟩
    · exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hsmall⟩
    · intro x hx
      by_cases hxD : x ∈ D
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxD⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hSC hx, hxD⟩)
  · push Not at hsmall
    have hdle : d ≤ (S ∩ D).card := by
      have : (d : ℝ) ≤ (S ∩ D).card := hβd.trans hsmall
      exact_mod_cast this
    obtain ⟨T₁, hT₁sub, hT₁c⟩ := exists_subset_card_eq hdle
    set I := S \ T₁
    have hind : ∀ u ∈ I, ∀ w ∈ I, ¬ (linkG T₁).Adj u w := by
      intro u hu w hw ⟨huw, t, ht, hut, hwt, h⟩
      have huS : u ∈ S := (mem_sdiff.mp hu).1
      have hwS : w ∈ S := (mem_sdiff.mp hw).1
      have htS : t ∈ S := (mem_inter.mp (hT₁sub ht)).1
      rcases h with h | h | h
      · exact hS u huS w hwS huw (by rw [h]; exact Ne.symm hut) (by rw [h]; exact Ne.symm hwt)
          (by rw [h]; exact htS)
      · exact hS u huS t htS hut (by rw [h]; exact Ne.symm huw) (by rw [h]; exact hwt)
          (by rw [h]; exact hwS)
      · exact hS w hwS t htS hwt (by rw [h]; exact huw) (by rw [h]; exact hut)
          (by rw [h]; exact huS)
    obtain ⟨-, -, -, hcnt⟩ := greedy_spec (Γ := linkG T₁) (τ := τ) I C
    set J := (greedy (linkG T₁) τ I C).2
    refine ⟨(greedy (linkG T₁) τ J C).1 ∪ J ∪ T₁, mem_union_right _ (mem_image.mpr
      ⟨(T₁, J), mem_product.mpr ⟨mem_powersetCard.mpr ⟨fun x hx => (mem_inter.mp (hT₁sub hx)).2,
        hT₁c⟩, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩⟩, rfl⟩), ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      have : (τ + 1) * J.card ≤ n := by
        have := card_le_univ C
        omega
      have : ((τ + 1) * J.card : ℝ) ≤ n := by exact_mod_cast this
      linarith
    · rw [greedy_self]
      intro x hx
      by_cases hxT : x ∈ T₁
      · exact mem_union_right _ hxT
      · have := greedy_cover (Γ := linkG T₁) (τ := τ) I C hind
          (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx, hxT⟩, hSC hx⟩)
        exact mem_union_left _ this

/-- Iterating the step. -/
private theorem containers_iter {δ β : ℝ} {d τ : ℕ} (hδ : 0 < δ) (hβ : β ≤ δ / 12)
    (hτ : (τ : ℝ) ≤ d * δ / 12) (hd : 0 < d)
    (hsmall : (Fintype.card G : ℝ) / (τ + 1) + d ≤ δ * Fintype.card G / 144)
    (hβd : (d : ℝ) ≤ β * Fintype.card G) (k : ℕ) :
    ∀ C : Finset G, (C.card : ℝ) ≤ k * (δ * Fintype.card G / 144) →
      ∃ 𝓕 : Finset (Finset G), 𝓕.card ≤ (max (stepBound G β d τ) 1) ^ k ∧
        (∀ F ∈ 𝓕, ((dTriples F).card : ℝ) < δ * (Fintype.card G : ℝ) ^ 2) ∧
        ∀ S ⊆ C, IsDistinctSumFreeSet (S : Set G) → ∃ F ∈ 𝓕, S ⊆ F := by
  classical
  set n := Fintype.card G
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  induction k with
  | zero =>
    intro C hC
    have hC0 : C = ∅ := by
      rw [← card_eq_zero]; have : (C.card : ℝ) ≤ 0 := by simpa using hC
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    subst hC0
    refine ⟨{∅}, by simp, fun F hF => ?_, fun S hS _ => ⟨∅, mem_singleton_self _, hS⟩⟩
    rw [mem_singleton] at hF; subst hF
    simp only [dTriples, empty_product, filter_empty, card_empty, Nat.cast_zero]; positivity
  | succ k ih =>
    intro C hC
    by_cases hfew : ((dTriples C).card : ℝ) < δ * (n : ℝ) ^ 2
    · refine ⟨{C}, ?_, fun F hF => by rw [mem_singleton.mp hF]; exact hfew,
        fun S hS _ => ⟨C, mem_singleton_self _, hS⟩⟩
      rw [card_singleton]; exact Nat.one_le_pow _ _ (by omega)
    · push Not at hfew
      have hsm := stepFam_small (β := β) (d := d) hδ C hfew hβ hτ hd hsmall
      have IH : ∀ P ∈ stepFam δ β d τ C, ∃ 𝓕 : Finset (Finset G),
          𝓕.card ≤ (max (stepBound G β d τ) 1) ^ k ∧
          (∀ F ∈ 𝓕, ((dTriples F).card : ℝ) < δ * (n : ℝ) ^ 2) ∧
          ∀ S ⊆ P, IsDistinctSumFreeSet (S : Set G) → ∃ F ∈ 𝓕, S ⊆ F := by
        intro P hP
        refine ih P ?_
        have := hsm P hP
        push_cast at hC ⊢
        linarith
      choose! f hf using IH
      refine ⟨(stepFam δ β d τ C).biUnion f, ?_, ?_, ?_⟩
      · calc ((stepFam δ β d τ C).biUnion f).card ≤ ∑ P ∈ stepFam δ β d τ C, (f P).card :=
            card_biUnion_le
          _ ≤ ∑ _P ∈ stepFam δ β d τ C, (max (stepBound G β d τ) 1) ^ k :=
            sum_le_sum fun P hP => (hf P hP).1
          _ = (stepFam δ β d τ C).card * (max (stepBound G β d τ) 1) ^ k := by
            rw [sum_const, smul_eq_mul]
          _ ≤ (max (stepBound G β d τ) 1) * (max (stepBound G β d τ) 1) ^ k :=
            Nat.mul_le_mul_right _ ((card_stepFam_le δ β d τ C).trans (le_max_left _ _))
          _ = _ := by ring
      · intro F hF
        obtain ⟨P, hP, hFP⟩ := mem_biUnion.mp hF
        exact (hf P hP).2.1 F hFP
      · intro S hSC hS
        obtain ⟨P, hP, hSP⟩ := stepFam_cover (δ := δ) (τ := τ) C hβd S hSC hS
        obtain ⟨F, hF, hSF⟩ := (hf P hP).2.2 S hSP hS
        exact ⟨F, mem_biUnion.mpr ⟨P, hP, hF⟩, hSF⟩

end Family

section Asymptotic

private theorem log_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have := Real.log_le_rpow_div hy (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at this
  linarith

/-- Subsets of size at most `K ≤ x n` number at most `exp ((x + 2 √x) n)`. -/
private theorem card_small_subsets_le {α : Type*} [Fintype α] {x K : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hK : K ≤ x * Fintype.card α) :
    (((univ : Finset α).powerset.filter (fun X => (X.card : ℝ) ≤ K)).card : ℝ) ≤
      Real.exp ((x + 2 * Real.sqrt x) * Fintype.card α) := by
  classical
  set n := Fintype.card α
  have hsum : ∑ X ∈ (univ : Finset α).powerset, x ^ X.card = (x + 1) ^ n := by
    have := Finset.sum_pow_mul_eq_add_pow x (1 : ℝ) (univ : Finset α)
    simpa using this
  -- each small subset weighs at least `x ^ K`
  have hK0 : 0 ≤ K ∨ K < 0 := le_or_gt 0 K
  have hw : ∀ X ∈ (univ : Finset α).powerset.filter (fun X => (X.card : ℝ) ≤ K),
      (1 : ℝ) ≤ x ^ X.card * x ^ (-K) := by
    intro X hX
    have hXK : (X.card : ℝ) ≤ K := (mem_filter.mp hX).2
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by linarith)
  have hcard : (((univ : Finset α).powerset.filter (fun X => (X.card : ℝ) ≤ K)).card : ℝ) ≤
      (x + 1) ^ n * x ^ (-K) := by
    calc _ = ∑ X ∈ (univ : Finset α).powerset.filter (fun X => (X.card : ℝ) ≤ K), (1 : ℝ) := by
          simp
      _ ≤ ∑ X ∈ (univ : Finset α).powerset.filter (fun X => (X.card : ℝ) ≤ K),
          x ^ X.card * x ^ (-K) := sum_le_sum hw
      _ ≤ ∑ X ∈ (univ : Finset α).powerset, x ^ X.card * x ^ (-K) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ => by positivity
      _ = (x + 1) ^ n * x ^ (-K) := by rw [← sum_mul, hsum]
  have h1 : (x + 1) ^ n ≤ Real.exp (x * n) := by
    calc (x + 1) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) n
      _ = Real.exp (x * n) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hlog : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rw [le_div_iff₀ hx0]; linarith)
  have h2 : x ^ (-K) ≤ Real.exp (2 * Real.sqrt x * n) := by
    rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have hlx : Real.log x = - Real.log (1 / x) := by rw [one_div, Real.log_inv]; ring
    rw [hlx]
    have hb := log_le_two_sqrt (y := 1 / x) (by positivity)
    have hsq : Real.sqrt (1 / x) * x = Real.sqrt x := by
      rw [Real.sqrt_div' 1 hx0.le, Real.sqrt_one]
      field_simp
      rw [Real.sq_sqrt hx0.le]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc -Real.log (1 / x) * -K = K * Real.log (1 / x) := by ring
      _ ≤ (x * n) * Real.log (1 / x) := by
          rcases hK0 with h | h
          · exact mul_le_mul_of_nonneg_right hK hlog
          · nlinarith
      _ ≤ (x * n) * (2 * Real.sqrt (1 / x)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * (Real.sqrt (1 / x) * x) * n := by ring
      _ = 2 * Real.sqrt x * n := by rw [hsq]
  calc _ ≤ (x + 1) ^ n * x ^ (-K) := hcard
    _ ≤ Real.exp (x * n) * Real.exp (2 * Real.sqrt x * n) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem choose_le_exp (n d : ℕ) :
    ((n.choose d : ℕ) : ℝ) ≤ Real.exp (2 * d * Real.sqrt n) := by
  have h1 : ((n.choose d : ℕ) : ℝ) ≤ (n : ℝ) ^ d := by exact_mod_cast Nat.choose_le_pow n d
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · simp [Nat.choose_eq_zero_of_lt hd]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    calc ((n.choose d : ℕ) : ℝ) ≤ (n : ℝ) ^ d := h1
      _ = Real.exp (d * Real.log n) := by
          rw [← Real.exp_log hnR, ← Real.exp_natCast_mul, Real.exp_log hnR]
      _ ≤ Real.exp (2 * d * Real.sqrt n) := by
          apply Real.exp_le_exp.mpr
          have := log_le_two_sqrt (y := n) hnR.le
          have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
          nlinarith

end Asymptotic

section Final

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private theorem stepBound_le {β : ℝ} {d τ : ℕ} {y : ℝ} (hβ0 : 0 < β) (hβy : β ≤ y) (hy1 : y ≤ 1)
    (hτy : 1 / ((τ : ℝ) + 1) ≤ y) :
    ((max (stepBound G β d τ) 1 : ℕ) : ℝ) ≤
      2 * Real.exp (2 * d * Real.sqrt (Fintype.card G) + 3 * Real.sqrt y * Fintype.card G) := by
  classical
  set n := Fintype.card G
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hy0 : 0 < y := lt_of_lt_of_le hβ0 hβy
  have hsq : ∀ x, 0 < x → x ≤ y → x + 2 * Real.sqrt x ≤ 3 * Real.sqrt y := by
    intro x hx hxy
    have h1 : x ≤ Real.sqrt x := by
      have : x ≤ 1 := hxy.trans hy1
      have hs1 : Real.sqrt x ≤ 1 := (Real.sqrt_le_sqrt this).trans_eq Real.sqrt_one
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.le).symm
        _ ≤ Real.sqrt x * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg x)
        _ = Real.sqrt x := mul_one _
    have h2 : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
    linarith
  have hA : (((univ : Finset G).powerset.filter (fun X => (X.card : ℝ) < β * n)).card : ℝ) ≤
      Real.exp (3 * Real.sqrt y * n) := by
    refine le_trans (Nat.cast_le.mpr (card_le_card (fun X hX => mem_filter.mpr
      ⟨(mem_filter.mp hX).1, le_of_lt (mem_filter.mp hX).2⟩)))
      ((card_small_subsets_le hβ0 (hβy.trans hy1) le_rfl).trans ?_)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hsq β hβ0 hβy) hn)
  have hτpos : (0 : ℝ) < 1 / ((τ : ℝ) + 1) := by positivity
  have hB : (((univ : Finset G).powerset.filter
      (fun J => (J.card : ℝ) ≤ n / (τ + 1))).card : ℝ) ≤ Real.exp (3 * Real.sqrt y * n) := by
    refine (card_small_subsets_le hτpos (hτy.trans hy1)
      (by rw [div_mul_eq_mul_div, one_mul])).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hsq _ hτpos hτy) hn)
  have hC : (((univ : Finset G).powersetCard d).card : ℝ) ≤ Real.exp (2 * d * Real.sqrt n) := by
    rw [card_powersetCard, card_univ]; exact choose_le_exp n d
  have hsb : (stepBound G β d τ : ℝ) ≤ Real.exp (3 * Real.sqrt y * n) +
      Real.exp (2 * d * Real.sqrt n) * Real.exp (3 * Real.sqrt y * n) := by
    unfold stepBound
    push_cast
    exact add_le_add hA (mul_le_mul hC hB (Nat.cast_nonneg _) (by positivity))
  have he1 : (1 : ℝ) ≤ Real.exp (2 * d * Real.sqrt n) := Real.one_le_exp (by positivity)
  have he2 : (1 : ℝ) ≤ Real.exp (3 * Real.sqrt y * n) := Real.one_le_exp (by positivity)
  have hprod : Real.exp (2 * d * Real.sqrt n) * Real.exp (3 * Real.sqrt y * n) =
      Real.exp (2 * d * Real.sqrt n + 3 * Real.sqrt y * n) := (Real.exp_add _ _).symm
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le ?_ ?_
  · rw [hprod] at hsb
    have : Real.exp (3 * Real.sqrt y * n) ≤ Real.exp (2 * d * Real.sqrt n + 3 * Real.sqrt y * n) :=
      Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ 2 * d * Real.sqrt n by positivity])
    linarith
  · have : (1 : ℝ) ≤ Real.exp (2 * d * Real.sqrt n + 3 * Real.sqrt y * n) := by
      rw [← hprod]; nlinarith
    linarith

/-- **Container lemma** (few distinct Schur triples, at most `exp (η n)` containers). -/
private theorem exists_containers {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : ∃ n₀ : ℕ,
    ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G], n₀ ≤ Fintype.card G →
      ∃ 𝓕 : Finset (Finset G), (𝓕.card : ℝ) ≤ Real.exp (η * Fintype.card G) ∧
        (∀ F ∈ 𝓕, ((dTriples F).card : ℝ) < δ * (Fintype.card G : ℝ) ^ 2) ∧
        ∀ S : Finset G, IsDistinctSumFreeSet (S : Set G) → ∃ F ∈ 𝓕, S ⊆ F := by
  set k : ℕ := ⌈144 / δ⌉₊ with hk
  have hk1 : (144 / δ : ℝ) ≤ k := Nat.le_ceil _
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  set y : ℝ := min 1 ((η / (12 * k)) ^ 2) with hy
  have hy0 : 0 < y := lt_min one_pos (by positivity)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hsqy : 3 * Real.sqrt y * k ≤ η / 4 := by
    have : Real.sqrt y ≤ η / (12 * k) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact min_le_right _ _
    have h := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 3 * k)
    field_simp at h ⊢
    nlinarith
  set β : ℝ := min y (δ / 12) with hβ
  have hβ0 : 0 < β := lt_min hy0 (by positivity)
  set T₀ : ℝ := max (1 / y) (288 / δ) with hT₀
  have hT₀pos : 0 < T₀ := lt_max_of_lt_right (by positivity)
  set d : ℕ := ⌈12 * (T₀ + 1) / δ⌉₊ + 1 with hd
  have hdpos : 0 < d := Nat.succ_pos _
  have hdR : 12 * (T₀ + 1) / δ ≤ (d : ℝ) := by
    rw [hd]; push_cast; linarith [Nat.le_ceil (12 * (T₀ + 1) / δ)]
  set τ : ℕ := ⌊(d : ℝ) * δ / 12⌋₊ with hτ
  have hτle : (τ : ℝ) ≤ d * δ / 12 := Nat.floor_le (by positivity)
  have hτge : T₀ < (τ : ℝ) + 1 := by
    have h1 := Nat.lt_floor_add_one ((d : ℝ) * δ / 12)
    have h2 : T₀ + 1 ≤ (d : ℝ) * δ / 12 := by
      rw [div_le_iff₀ hδ] at hdR; linarith
    rw [← hτ] at h1
    linarith
  have hτy : 1 / ((τ : ℝ) + 1) ≤ y := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / y ≤ T₀ := le_max_left _ _
    rw [div_le_iff₀ hy0] at this
    nlinarith
  have hτδ : 1 / ((τ : ℝ) + 1) ≤ δ / 288 := by
    rw [div_le_iff₀ (by positivity)]
    have : 288 / δ ≤ T₀ := le_max_right _ _
    rw [div_le_iff₀ hδ] at this
    nlinarith
  set M : ℝ := max (d / β) (max (288 * d / δ) (max ((4 * d * k / η) ^ 2) (4 * k / η))) with hM
  refine ⟨⌈M⌉₊ + 1, ?_⟩
  intro G _ _ _ hn
  classical
  set n := Fintype.card G with hnn
  have hnM : M < n := by
    have := Nat.le_ceil M
    have : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have h1 : d / β < n := lt_of_le_of_lt (le_max_left _ _) hnM
  have h2 : 288 * d / δ < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hnM
  have h3 : (4 * d * k / η) ^ 2 < n := lt_of_le_of_lt
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hnM
  have h4 : 4 * k / η < n := lt_of_le_of_lt
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hnM
  have hβd : (d : ℝ) ≤ β * n := by rw [div_lt_iff₀ hβ0] at h1; linarith
  have hsmall : (n : ℝ) / (τ + 1) + d ≤ δ * n / 144 := by
    have e1 : (n : ℝ) / (τ + 1) ≤ δ * n / 288 := by
      rw [div_eq_mul_one_div]
      calc (n : ℝ) * (1 / (τ + 1)) ≤ n * (δ / 288) := mul_le_mul_of_nonneg_left hτδ hnpos.le
        _ = δ * n / 288 := by ring
    have e2 : (d : ℝ) ≤ δ * n / 288 := by
      rw [div_lt_iff₀ hδ] at h2; linarith
    linarith
  obtain ⟨𝓕, hcard, htri, hcov⟩ := containers_iter (G := G) hδ (min_le_right _ _) hτle hdpos
    hsmall hβd k univ (by
      rw [card_univ]
      have h144 : (144 / δ) * (δ * n / 144) = n := by field_simp
      have : (n : ℝ) ≤ k * (δ * n / 144) := by
        calc (n : ℝ) = (144 / δ) * (δ * n / 144) := h144.symm
          _ ≤ k * (δ * n / 144) := mul_le_mul_of_nonneg_right hk1 (by positivity)
      exact this)
  refine ⟨𝓕, ?_, htri, fun S hS => hcov S (subset_univ S) hS⟩
  -- the size bound
  have hN := stepBound_le (G := G) (d := d) (τ := τ) hβ0 (min_le_left _ _) hy1 hτy
  have hcardR : (𝓕.card : ℝ) ≤ ((max (stepBound G β d τ) 1 : ℕ) : ℝ) ^ k := by
    exact_mod_cast hcard
  have hpow : ((max (stepBound G β d τ) 1 : ℕ) : ℝ) ^ k ≤
      (2 * Real.exp (2 * d * Real.sqrt n + 3 * Real.sqrt y * n)) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN k
  have hexp : (2 * Real.exp (2 * d * Real.sqrt n + 3 * Real.sqrt y * n)) ^ k ≤
      Real.exp (η * n) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    have h2k : (2 : ℝ) ^ k ≤ Real.exp (k * 1) := by
      calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
        _ = Real.exp (k * 1) := (Real.exp_natCast_mul k 1).symm
    have hsqn : Real.sqrt n ≤ n * (η / (4 * d * k)) := by
      have hs : 4 * d * k / η < Real.sqrt n := by
        rw [Real.lt_sqrt (by positivity)]; exact h3
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
      have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
      rw [div_lt_iff₀ hη] at hs
      have hdk : (0 : ℝ) < 4 * d * k := by positivity
      have h1 : (1 : ℝ) ≤ Real.sqrt n * η / (4 * d * k) := by
        rw [le_div_iff₀ hdk]; linarith
      calc Real.sqrt n = Real.sqrt n * 1 := (mul_one _).symm
        _ ≤ Real.sqrt n * (Real.sqrt n * η / (4 * d * k)) :=
            mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
        _ = (Real.sqrt n * Real.sqrt n) * (η / (4 * d * k)) := by ring
        _ = n * (η / (4 * d * k)) := by rw [this]
    have hk' : (k : ℝ) ≤ η * n / 4 := by rw [div_lt_iff₀ hη] at h4; linarith
    calc (2 : ℝ) ^ k * Real.exp (k * (2 * d * Real.sqrt n + 3 * Real.sqrt y * n))
        ≤ Real.exp (k * 1) * Real.exp (k * (2 * d * Real.sqrt n + 3 * Real.sqrt y * n)) :=
          mul_le_mul_of_nonneg_right h2k (by positivity)
      _ = Real.exp (k + 2 * d * k * Real.sqrt n + 3 * Real.sqrt y * k * n) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (η * n) := by
          apply Real.exp_le_exp.mpr
          have e1 : 2 * d * k * Real.sqrt n ≤ η * n / 2 := by
            have : (2 * d * k : ℝ) * Real.sqrt n ≤ 2 * d * k * (n * (η / (4 * d * k))) :=
              mul_le_mul_of_nonneg_left hsqn (by positivity)
            have hdk : (0 : ℝ) < d * k := by positivity
            calc 2 * d * k * Real.sqrt n ≤ 2 * d * k * (n * (η / (4 * d * k))) := this
              _ = η * n / 2 := by field_simp; ring
          have e2 : 3 * Real.sqrt y * k * n ≤ η / 4 * n := mul_le_mul_of_nonneg_right hsqy hnpos.le
          nlinarith
  exact hcardR.trans (hpow.trans hexp)

end Final

section Induce

variable {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

omit [DecidableEq V] [DecidableRel Γ.Adj] in
private theorem card_misOn_le_induce (X : Finset V) :
    (misOn Γ X).card ≤ maxIndepSetCount (Γ.induce (X : Set V)) :=
  MaximalIndependentSets.family_card_le_induced Γ X (Y := (X : Set V)) (fun _ => Iff.rfl)

omit [Fintype V] [DecidableEq V] in
private theorem degree_induce (X : Finset V) [DecidableRel (Γ.induce (X : Set V)).Adj]
    (v : (X : Set V)) : (Γ.induce (X : Set V)).degree v = (X.filter (Γ.Adj v.1)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun w _ => w.1) (fun w hw => ?_) (fun w _ w' _ h => Subtype.ext h)
    (fun y hy => ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hw
    exact mem_filter.mpr ⟨w.2, hw⟩
  · obtain ⟨hyX, hadj⟩ := mem_filter.mp hy
    exact ⟨⟨y, hyX⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hadj, rfl⟩

end Induce

section Odd

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (ψ : G →+ ZMod 2)

/-- The odd coset as a finset. -/
private def oddF : Finset G := univ.filter fun x => ψ x = 1

omit [Fintype G] [DecidableEq G] in
private theorem psi_one_ne_zero {x t : G} (hx : ψ x = 1) (ht : ψ t = 0) : x ≠ t := by
  rintro rfl; rw [hx] at ht; exact absurd ht (by decide)

variable {ψ}

omit [Fintype G] [DecidableEq G] in
private theorem linkG_adj_odd {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {x y : G} (hx : ψ x = 1)
    (hy : ψ y = 1) :
    (linkG T).Adj x y ↔ x ≠ y ∧ ∃ t ∈ T, (x + y = t ∨ x + t = y ∨ y + t = x) := by
  constructor
  · rintro ⟨hxy, t, ht, -, -, h⟩; exact ⟨hxy, t, ht, h⟩
  · rintro ⟨hxy, t, ht, h⟩
    exact ⟨hxy, t, ht, psi_one_ne_zero ψ hx (hT t ht), psi_one_ne_zero ψ hy (hT t ht), h⟩

omit [Fintype G] [DecidableEq G] in
private theorem psi_add_odd {x t : G} (hx : ψ x = 1) (ht : ψ t = 0) : ψ (x + t) = 1 := by
  rw [map_add, hx, ht, add_zero]

omit [Fintype G] [DecidableEq G] in
private theorem psi_sub_odd {x t : G} (hx : ψ x = 1) (ht : ψ t = 0) : ψ (t - x) = 1 := by
  rw [map_sub, hx, ht]; decide

omit [Fintype G] [DecidableEq G] in
private theorem psi_sub_odd' {x t : G} (hx : ψ x = 1) (ht : ψ t = 0) : ψ (x - t) = 1 := by
  rw [map_sub, hx, ht, sub_zero]

/-- The nonzero translation set `(T ∪ -T) \ {0}`. -/
private def transSet (T : Finset G) : Finset G := (T ∪ T.image Neg.neg).erase 0

omit [Fintype G] in
private theorem mem_transSet {T : Finset G} {e : G} :
    e ∈ transSet T ↔ e ≠ 0 ∧ (e ∈ T ∨ -e ∈ T) := by
  simp only [transSet, mem_erase, mem_union, mem_image]
  constructor
  · rintro ⟨h0, h | ⟨t, ht, rfl⟩⟩
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr (by rwa [neg_neg])⟩
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr ⟨-e, h, neg_neg e⟩⟩

omit [Fintype G] in
private theorem transSet_psi {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {e : G} (he : e ∈ transSet T) :
    ψ e = 0 := by
  rcases (mem_transSet.mp he).2 with h | h
  · exact hT e h
  · have := hT _ h; rwa [map_neg, neg_eq_zero] at this

/-- Neighbours in the odd coset. -/
private theorem nbr_subset {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {x : G} (hx : ψ x = 1) :
    (oddF ψ).filter ((linkG T).Adj x) ⊆ T.image (fun t => t - x) ∪ (transSet T).image (x + ·) := by
  intro y hy
  obtain ⟨hyo, hadj⟩ := mem_filter.mp hy
  have hy1 : ψ y = 1 := (mem_filter.mp hyo).2
  obtain ⟨hxy, t, ht, h⟩ := (linkG_adj_odd hT hx hy1).mp hadj
  simp only [mem_union, mem_image]
  rcases h with h | h | h
  · left; exact ⟨t, ht, by rw [← h]; abel⟩
  · right; refine ⟨t, mem_transSet.mpr ⟨fun h0 => hxy ?_, Or.inl ht⟩, h⟩
    rw [← h, h0, add_zero]
  · right; refine ⟨-t, mem_transSet.mpr ⟨fun h0 => hxy ?_, Or.inr (by rwa [neg_neg])⟩, ?_⟩
    · rw [neg_eq_zero] at h0; rw [← h, h0, add_zero]
    · rw [← h]; abel

private theorem deg_le {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {x : G} (hx : ψ x = 1) :
    ((oddF ψ).filter ((linkG T).Adj x)).card ≤ (transSet T).card + T.card := by
  refine (card_le_card (nbr_subset hT hx)).trans ((card_union_le _ _).trans ?_)
  rw [add_comm]
  exact Nat.add_le_add card_image_le card_image_le

private theorem trans_subset_nbr {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {x : G} (hx : ψ x = 1) :
    (transSet T).image (x + ·) ⊆ (oddF ψ).filter ((linkG T).Adj x) := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := mem_image.mp hy
  have he0 := transSet_psi hT he
  have hy1 : ψ (x + e) = 1 := psi_add_odd hx he0
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy1⟩, (linkG_adj_odd hT hx hy1).mpr ?_⟩
  obtain ⟨hne, h⟩ := mem_transSet.mp he
  refine ⟨fun h' => hne (by simpa using h'.symm), ?_⟩
  rcases h with h | h
  · exact ⟨e, h, Or.inr (Or.inl rfl)⟩
  · exact ⟨-e, h, Or.inr (Or.inr (by abel))⟩

private theorem deg_ge {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {x : G} (hx : ψ x = 1) :
    (transSet T).card ≤ ((oddF ψ).filter ((linkG T).Adj x)).card := by
  rw [← card_image_of_injective _ (add_right_injective x)]
  exact card_le_card (trans_subset_nbr hT hx)

/-- Values `2x` for which the degree may drop. -/
private def badSet (T : Finset G) : Finset G := T ∪ (T ×ˢ transSet T).image fun p => p.1 - p.2

private theorem deg_eq {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {x : G} (hx : ψ x = 1)
    (hgen : x + x ∉ badSet T) :
    ((oddF ψ).filter ((linkG T).Adj x)).card = (transSet T).card + T.card := by
  refine le_antisymm (deg_le hT hx) ?_
  have hdisj : Disjoint ((transSet T).image (x + ·)) (T.image fun t => t - x) := by
    rw [disjoint_left]
    intro y hy1 hy2
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy1
    obtain ⟨t, ht, h⟩ := mem_image.mp hy2
    apply hgen
    refine mem_union_right _ (mem_image.mpr ⟨(t, e), mem_product.mpr ⟨ht, he⟩, ?_⟩)
    simp only
    rw [show t - e = (t - x) + x - e by abel, h]; abel
  have hsub : (transSet T).image (x + ·) ∪ T.image (fun t => t - x) ⊆
      (oddF ψ).filter ((linkG T).Adj x) := by
    refine union_subset (trans_subset_nbr hT hx) fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    have hy1 : ψ (t - x) = 1 := psi_sub_odd hx (hT t ht)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy1⟩, (linkG_adj_odd hT hx hy1).mpr
      ⟨fun h => hgen (mem_union_left _ ?_), t, ht, Or.inl (by abel)⟩⟩
    rw [show x + x = x + (t - x) by rw [← h]]; abel_nf; exact ht
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective x),
    card_image_of_injective _ (sub_left_injective)] at this
  exact this

/-- The number of `x` with `2x` in a set `B` is at most `|B|` times the number of `2`-torsion
elements. -/
private theorem card_double_mem_le (B : Finset G) :
    (univ.filter fun x : G => x + x ∈ B).card ≤
      B.card * (univ.filter fun x : G => x + x = 0).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun x : G => x + x) (t := B)
    (s := univ.filter fun x : G => x + x ∈ B) (fun x hx => (mem_filter.mp hx).2)]
  calc _ ≤ ∑ _b ∈ B, (univ.filter fun x : G => x + x = 0).card := by
        refine sum_le_sum fun b _ => ?_
        by_cases hne : ((univ.filter fun x : G => x + x ∈ B).filter fun x => x + x = b).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          have hx₀b : x₀ + x₀ = b := (mem_filter.mp hx₀).2
          refine card_le_card_of_injOn (fun x => x - x₀) (fun x hx => ?_)
            (fun x _ y _ h => sub_left_injective h)
          have hxb : x + x = b := (mem_filter.mp hx).2
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
          rw [show x - x₀ + (x - x₀) = (x + x) - (x₀ + x₀) by abel, hxb, hx₀b, sub_self]
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    _ = _ := by rw [sum_const, smul_eq_mul]

end Odd

section BlockX

variable {V : Type*} [Fintype V] (Γ : SimpleGraph V)

/-- Block lemma on a finset. -/
private theorem card_misOn_le_prod (X : Finset V) (r : Setoid V) [DecidableRel r.r]
    (hadj : ∀ x ∈ X, ∀ y ∈ X, Γ.Adj x y → r x y) :
    (misOn Γ X).card ≤ ∏ q : Quotient r,
      (misOn Γ (X.filter fun x => Quotient.mk r x = q)).card := by
  classical
  set cls : Quotient r → Finset V := fun q => X.filter fun x => Quotient.mk r x = q with hcls
  have hmem : ∀ x q, x ∈ cls q ↔ x ∈ X ∧ Quotient.mk r x = q := by simp [hcls]
  let F : Finset V → (∀ q : Quotient r, Finset V) := fun I q => I ∩ cls q
  have hF : ∀ I ∈ misOn Γ X, ∀ q, F I q ∈ misOn Γ (cls q) := by
    intro I hI q
    rw [mem_misOn] at hI ⊢
    obtain ⟨hIX, hind, hdom⟩ := hI
    refine ⟨inter_subset_right, fun u hu v hv => hind u (mem_inter.mp hu).1 v (mem_inter.mp hv).1,
      fun v hv hvI => ?_⟩
    have hvI' : v ∉ I := fun h => hvI (mem_inter.mpr ⟨h, hv⟩)
    obtain ⟨hvX, hvq⟩ := (hmem v q).mp hv
    obtain ⟨u, hu, huv⟩ := hdom v hvX hvI'
    refine ⟨u, mem_inter.mpr ⟨hu, (hmem u q).mpr ⟨hIX hu, ?_⟩⟩, huv⟩
    rw [← hvq]
    exact Quotient.sound (hadj u (hIX hu) v hvX huv)
  have hinj : Set.InjOn F (misOn Γ X : Set (Finset V)) := by
    intro I hI J hJ h
    rw [Finset.mem_coe, mem_misOn] at hI hJ
    ext x
    have := congrFun h (Quotient.mk r x)
    constructor
    · intro hxI
      have hx : x ∈ cls (Quotient.mk r x) := (hmem x _).mpr ⟨hI.1 hxI, rfl⟩
      have : x ∈ F J (Quotient.mk r x) := this ▸ mem_inter.mpr ⟨hxI, hx⟩
      exact (mem_inter.mp this).1
    · intro hxJ
      have hx : x ∈ cls (Quotient.mk r x) := (hmem x _).mpr ⟨hJ.1 hxJ, rfl⟩
      have : x ∈ F I (Quotient.mk r x) := this.symm ▸ mem_inter.mpr ⟨hxJ, hx⟩
      exact (mem_inter.mp this).1
  calc (misOn Γ X).card
      = ((misOn Γ X).image F).card := (card_image_of_injOn hinj).symm
    _ ≤ (Fintype.piFinset fun q => misOn Γ (cls q)).card := by
        apply card_le_card
        intro f hf
        obtain ⟨I, hI, rfl⟩ := mem_image.mp hf
        exact Fintype.mem_piFinset.mpr (hF I hI)
    _ = ∏ q, (misOn Γ (cls q)).card := Fintype.card_piFinset _

private theorem misOn_empty : misOn Γ ∅ = {∅} := by
  ext I
  simp only [mem_misOn, subset_empty, notMem_empty, IsEmpty.forall_iff, implies_true,
    and_true, mem_singleton]
  constructor
  · exact And.left
  · rintro rfl; exact ⟨rfl, by simp⟩

/-- Moon–Moser with integrality, for sets of size `0, 1, 2, 4`. -/
private theorem sq_card_misOn_le (X : Finset V)
    (hX : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 ∨ X.card = 4) :
    (misOn Γ X).card ^ 2 ≤ 2 ^ X.card := by
  have hmm := MaximalIndependentSets.moon_moser Γ X
  set c := (misOn Γ X).card
  have hcube : (c : ℝ) ^ 3 ≤ (3 : ℝ) ^ X.card := by
    have h3 : ((3 : ℝ) ^ ((X.card : ℝ) / 3)) ^ 3 = (3 : ℝ) ^ X.card := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ ((X.card : ℝ) / 3)), ← Real.rpow_mul (by norm_num)]
      rw [show (X.card : ℝ) / 3 * ((3 : ℕ) : ℝ) = X.card by push_cast; ring, Real.rpow_natCast]
    rw [← h3]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmm 3
  have hcubeN : c ^ 3 ≤ 3 ^ X.card := by exact_mod_cast hcube
  rcases hX with h | h | h | h <;> rw [h] at hcubeN ⊢
  · have : c ≤ 1 := by
      by_contra hc; push Not at hc
      have : 2 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
      norm_num at hcubeN; omega
    nlinarith
  · have : c ≤ 1 := by
      by_contra hc; push Not at hc
      have : 2 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
      norm_num at hcubeN; omega
    nlinarith
  · have : c ≤ 2 := by
      by_contra hc; push Not at hc
      have : 3 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
      norm_num at hcubeN; omega
    nlinarith
  · have : c ≤ 4 := by
      by_contra hc; push Not at hc
      have : 5 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
      norm_num at hcubeN; omega
    nlinarith

end BlockX

section PairTranslations

variable {G : Type*} [AddCommGroup G] [Fintype G] {ψ : G →+ ZMod 2}

/-- The block setoid on `G`. -/
private def blockSetoidG {s : G} (hs : s + s = 0) : Setoid G :=
  ⟨blockRel s, blockRel_equivalence hs⟩

/-- **Translations of order two**: if `T ⊆ {0, s}` with `2s = 0`, then `mis² ≤ 2^m`. -/
private theorem sq_card_misOn_of_subset_pair {T : Finset G} {s : G} (hs : s + s = 0) (hψs : ψ s = 0)
    (hTs : ∀ t ∈ T, t = 0 ∨ t = s) :
    (misOn (linkG T) (oddF ψ)).card ^ 2 ≤ 2 ^ (oddF ψ).card := by
  classical
  have hT : ∀ t ∈ T, ψ t = 0 := fun t ht => by
    rcases hTs t ht with rfl | rfl
    · exact map_zero ψ
    · exact hψs
  set r := blockSetoidG hs
  have hs' : -s = s := neg_eq_of_add_eq_zero_left hs
  have hadj : ∀ x ∈ oddF ψ, ∀ y ∈ oddF ψ, (linkG T).Adj x y → r x y := by
    intro x hx y hy hxy
    have hx1 : ψ x = 1 := (mem_filter.mp hx).2
    have hy1 : ψ y = 1 := (mem_filter.mp hy).2
    obtain ⟨-, t, ht, h⟩ := (linkG_adj_odd hT hx1 hy1).mp hxy
    change blockRel s x y
    rcases hTs t ht with h0 | hts
    · rw [h0] at h
      rcases h with h | h | h
      · exact Or.inr (Or.inl (by rw [add_comm]; exact h))
      · exact Or.inl (Or.inl (by rw [← h]; abel))
      · exact Or.inl (Or.inl (by rw [← h]; abel))
    · rw [hts] at h
      rcases h with h | h | h
      · exact Or.inr (Or.inr (by rw [add_comm]; exact h))
      · exact Or.inl (Or.inr (by rw [← h]; abel))
      · refine Or.inl (Or.inr ?_)
        have : y - x = -s := by rw [← h]; abel
        rw [this, hs']
  have hprod := card_misOn_le_prod (linkG T) (oddF ψ) r hadj
  -- each class has size 0, 1, 2 or 4
  have hcls : ∀ q : Quotient r, ((oddF ψ).filter fun x => Quotient.mk r x = q).card = 0 ∨
      ((oddF ψ).filter fun x => Quotient.mk r x = q).card = 1 ∨
      ((oddF ψ).filter fun x => Quotient.mk r x = q).card = 2 ∨
      ((oddF ψ).filter fun x => Quotient.mk r x = q).card = 4 := by
    intro q
    by_cases hne : ((oddF ψ).filter fun x => Quotient.mk r x = q).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxo, hxq⟩ := mem_filter.mp hx
      have hx1 : ψ x = 1 := (mem_filter.mp hxo).2
      have heq : ((oddF ψ).filter fun x => Quotient.mk r x = q) = blockFinset s x := by
        ext y
        simp only [mem_filter, oddF, mem_univ, true_and]
        rw [← hxq, Quotient.eq]
        constructor
        · rintro ⟨-, h⟩
          exact (blockRel_iff_mem x y).mp ((blockRel_equivalence hs).symm h)
        · intro h
          exact ⟨mem_blockFinset_psi ψ hψs hx1 h,
            (blockRel_equivalence hs).symm ((blockRel_iff_mem x y).mpr h)⟩
      rw [heq]
      rcases card_blockFinset hs x with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · left; rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
  have hsum : (oddF ψ).card = ∑ q : Quotient r,
      ((oddF ψ).filter fun x => Quotient.mk r x = q).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ _)
  calc (misOn (linkG T) (oddF ψ)).card ^ 2
      ≤ (∏ q : Quotient r,
          (misOn (linkG T) ((oddF ψ).filter fun x => Quotient.mk r x = q)).card) ^ 2 :=
        Nat.pow_le_pow_left hprod 2
    _ = ∏ q : Quotient r,
          (misOn (linkG T) ((oddF ψ).filter fun x => Quotient.mk r x = q)).card ^ 2 :=
        (prod_pow _ _ _).symm
    _ ≤ ∏ q : Quotient r, 2 ^ ((oddF ψ).filter fun x => Quotient.mk r x = q).card :=
        prod_le_prod fun q _ => sq_card_misOn_le _ _ (hcls q)
    _ = 2 ^ (oddF ψ).card := by rw [prod_pow_eq_pow_sum, ← hsum]

end PairTranslations

section OrderThree

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {ψ : G →+ ZMod 2}

/-- `{0, s, -s}`. -/
private def triZ (s : G) : Finset G := {0, s, -s}

variable {s : G}

omit [Fintype G] in
private theorem mem_triZ {z : G} : z ∈ triZ s ↔ z = 0 ∨ z = s ∨ z = -s := by simp [triZ]

omit [Fintype G] in
private theorem triZ_neg (h3 : s + s + s = 0) {z : G} (hz : z ∈ triZ s) : -z ∈ triZ s := by
  rw [mem_triZ] at hz ⊢
  rcases hz with rfl | rfl | rfl
  · left; simp
  · right; right; rfl
  · right; left; simp

omit [Fintype G] in
private theorem triZ_add (h3 : s + s + s = 0) {a b : G} (ha : a ∈ triZ s) (hb : b ∈ triZ s) :
    a + b ∈ triZ s := by
  have h2 : s + s = -s := by rw [eq_neg_iff_add_eq_zero]; exact h3
  have h2' : -s + -s = s := by rw [← neg_add, h2, neg_neg]
  rw [mem_triZ] at ha hb ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [h2, h2']

omit [Fintype G] in
private theorem triZ_sub (h3 : s + s + s = 0) {a b : G} (ha : a ∈ triZ s) (hb : b ∈ triZ s) :
    a - b ∈ triZ s := by
  rw [sub_eq_add_neg]; exact triZ_add h3 ha (triZ_neg h3 hb)

/-- `y ∈ (x + Z) ∪ (-x + Z)`. -/
private def triRel (s : G) (x y : G) : Prop := y - x ∈ triZ s ∨ y + x ∈ triZ s

omit [Fintype G] in
private theorem triRel_equivalence (h3 : s + s + s = 0) : Equivalence (triRel s) where
  refl x := Or.inl (by rw [sub_self]; exact mem_triZ.mpr (Or.inl rfl))
  symm {x y} h := by
    rcases h with h | h
    · left; rw [← neg_sub]; exact triZ_neg h3 h
    · right; rw [add_comm]; exact h
  trans {x y w} h₁ h₂ := by
    have e1 : w - x = (w - y) + (y - x) := by abel
    have e2 : w + x = (w + y) - (y - x) := by abel
    have e3 : w + x = (w - y) + (y + x) := by abel
    have e4 : w - x = (w + y) - (y + x) := by abel
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · left; rw [e1]; exact triZ_add h3 h₂ h₁
    · right; rw [e2]; exact triZ_sub h3 h₂ h₁
    · right; rw [e3]; exact triZ_add h3 h₂ h₁
    · left; rw [e4]; exact triZ_sub h3 h₂ h₁

/-- The class setoid. -/
private def triSetoid (h3 : s + s + s = 0) : Setoid G := ⟨triRel s, triRel_equivalence h3⟩

omit [Fintype G] in
private theorem card_triZ (hs0 : s ≠ 0) (h3 : s + s + s = 0) : (triZ s).card = 3 := by
  have h2 : s ≠ -s := by
    intro h
    have : s + s = 0 := by nth_rewrite 2 [h]; exact add_neg_cancel s
    rw [this, zero_add] at h3; exact hs0 h3
  have h0 : (0 : G) ≠ -s := by intro h; exact hs0 (by rw [← neg_eq_zero, ← h])
  rw [triZ, card_insert_of_notMem, card_pair h2]
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨fun h => hs0 h.symm, h0⟩

/-- In a generic class (`2x ∉ Z`) there are at most `6` maximal independent subsets. -/
private theorem card_misOn_prism (hs0 : s ≠ 0) (h3 : s + s + s = 0) (hψs : ψ s = 0) {x : G}
    (hx : ψ x = 1) (hgen : x + x ∉ triZ s) :
    (misOn (linkG {s}) ((triZ s).image (x + ·) ∪ (triZ s).image (-x + ·))).card ≤ 6 := by
  classical
  set A := (triZ s).image (x + ·) with hA
  set B := (triZ s).image (-x + ·) with hB
  have hT : ∀ t ∈ ({s} : Finset G), ψ t = 0 := fun t ht => by rw [mem_singleton.mp ht]; exact hψs
  have hAψ : ∀ u ∈ A, ψ u = 1 := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    rcases mem_triZ.mp hz with rfl | rfl | rfl
    · simpa using hx
    · rw [map_add, hx, hψs, add_zero]
    · rw [map_add, hx, map_neg, hψs, neg_zero, add_zero]
  have hBψ : ∀ u ∈ B, ψ u = 1 := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    have hnx : ψ (-x) = 1 := psi_neg_one ψ x hx
    rcases mem_triZ.mp hz with rfl | rfl | rfl
    · simpa using hnx
    · rw [map_add, hnx, hψs, add_zero]
    · rw [map_add, hnx, map_neg, hψs, neg_zero, add_zero]
  have hadj : ∀ u w, ψ u = 1 → ψ w = 1 →
      ((linkG {s}).Adj u w ↔ u ≠ w ∧ (u + w = s ∨ u + s = w ∨ w + s = u)) := by
    intro u w hu hw
    rw [linkG_adj_odd hT hu hw]
    simp
  have h2 : s + s = -s := by rw [eq_neg_iff_add_eq_zero]; exact h3
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, hab⟩ := mem_image.mp hu'
    apply hgen
    have : x + x = b - a := by rw [show b - a = (-x + b) - (x + a) + (x + x) by abel, hab]; abel
    rw [this]; exact triZ_sub h3 hb ha
  -- any two distinct elements of a translate of Z are adjacent
  have hclique : ∀ c : G, ψ c = 1 → ∀ a ∈ triZ s, ∀ b ∈ triZ s, a ≠ b →
      (linkG {s}).Adj (c + a) (c + b) := by
    intro c hc a ha b hb hab
    have hca : ψ (c + a) = 1 := by
      rcases mem_triZ.mp ha with rfl | rfl | rfl
      · simpa using hc
      · rw [map_add, hc, hψs, add_zero]
      · rw [map_add, hc, map_neg, hψs, neg_zero, add_zero]
    have hcb : ψ (c + b) = 1 := by
      rcases mem_triZ.mp hb with rfl | rfl | rfl
      · simpa using hc
      · rw [map_add, hc, hψs, add_zero]
      · rw [map_add, hc, map_neg, hψs, neg_zero, add_zero]
    rw [hadj _ _ hca hcb]
    refine ⟨fun h => hab (add_left_cancel h), ?_⟩
    rcases mem_triZ.mp ha with ha' | ha' | ha' <;> rcases mem_triZ.mp hb with hb' | hb' | hb' <;>
      rw [ha', hb'] at hab ⊢
    · exact absurd rfl hab
    · right; left; abel
    · right; right; abel
    · right; right; abel
    · exact absurd rfl hab
    · right; left; linear_combination (norm := module) h2
    · right; left; abel
    · right; right; linear_combination (norm := module) h2
    · exact absurd rfl hab
  have hnx : ψ (-x) = 1 := psi_neg_one ψ x hx
  have hZtrans : ∀ c : G, ∀ y ∈ (triZ s).image (c + ·), ∀ z ∈ triZ s,
      y + z ∈ (triZ s).image (c + ·) := by
    intro c y hy z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a + z, triZ_add h3 ha hz, by abel⟩
  have hsZ : s ∈ triZ s := mem_triZ.mpr (Or.inr (Or.inl rfl))
  have hnsZ : -s ∈ triZ s := mem_triZ.mpr (Or.inr (Or.inr rfl))
  -- at most one vertex in each triangle
  have hle1 : ∀ c : G, ψ c = 1 → ∀ J ∈ misOn (linkG {s}) (A ∪ B),
      (J ∩ (triZ s).image (c + ·)).card ≤ 1 := by
    intro c hc J hJ
    rw [card_le_one]
    intro u hu w hw
    by_contra huw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_inter.mp hw).2
    have hab : a ≠ b := fun h => huw (by rw [h])
    exact ((mem_misOn _).mp hJ).2.1 _ (mem_inter.mp hu).1 _ (mem_inter.mp hw).1
      (hclique c hc a ha b hb hab)
  -- each triangle meets every maximal independent set
  have hne : ∀ (P Q : Finset G) (cP cQ : G), ψ cP = 1 → ψ cQ = 1 →
      P = (triZ s).image (cP + ·) → Q = (triZ s).image (cQ + ·) → Disjoint P Q →
      (∀ z ∈ triZ s, s - (cP + z) ∈ Q) → P ∪ Q = A ∪ B →
      ∀ J ∈ misOn (linkG {s}) (A ∪ B), (J ∩ P).Nonempty := by
    intro P Q cP cQ hcP hcQ hP hQ hPQ hrefl hPQAB J hJ
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨hJsub, hind, hdom⟩ := (mem_misOn _).mp hJ
    have hdomP : ∀ z ∈ triZ s, s - (cP + z) ∈ J := by
      intro z hz
      have hyP : cP + z ∈ P := hP ▸ mem_image.mpr ⟨z, hz, rfl⟩
      have hyJ : cP + z ∉ J := fun h => by
        have : cP + z ∈ J ∩ P := mem_inter.mpr ⟨h, hyP⟩
        rw [hemp] at this; exact notMem_empty _ this
      obtain ⟨u, hu, huy⟩ := hdom (cP + z) (hPQAB ▸ mem_union_left _ hyP) hyJ
      have huQ : u ∈ Q := by
        have := hJsub hu
        rw [← hPQAB] at this
        rcases mem_union.mp this with h | h
        · exfalso
          have : u ∈ J ∩ P := mem_inter.mpr ⟨hu, h⟩
          rw [hemp] at this; exact notMem_empty _ this
        · exact h
      have huψ : ψ u = 1 := by
        rw [hQ] at huQ
        obtain ⟨a, ha, rfl⟩ := mem_image.mp huQ
        rcases mem_triZ.mp ha with h | h | h <;> rw [h]
        · simpa using hcQ
        · rw [map_add, hcQ, hψs, add_zero]
        · rw [map_add, hcQ, map_neg, hψs, neg_zero, add_zero]
      have hyψ : ψ (cP + z) = 1 := by
        rcases mem_triZ.mp hz with h | h | h <;> rw [h]
        · simpa using hcP
        · rw [map_add, hcP, hψs, add_zero]
        · rw [map_add, hcP, map_neg, hψs, neg_zero, add_zero]
      obtain ⟨-, h⟩ := (hadj _ _ huψ hyψ).mp huy
      rcases h with h | h | h
      · rw [show s - (cP + z) = u by rw [← h]; abel]; exact hu
      · exfalso
        have : u ∈ P := by
          rw [show u = (cP + z) + -s by rw [← h]; abel]
          exact hP ▸ hZtrans cP _ (hP ▸ hyP) _ hnsZ
        exact disjoint_left.mp hPQ this huQ
      · exfalso
        have : u ∈ P := by
          rw [← h]; exact hP ▸ hZtrans cP _ (hP ▸ hyP) _ hsZ
        exact disjoint_left.mp hPQ this huQ
    have hsub : ((triZ s).image fun z => s - (cP + z)) ⊆ J ∩ Q := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      exact mem_inter.mpr ⟨hdomP z hz, hrefl z hz⟩
    have hcard3 : ((triZ s).image fun z => s - (cP + z)).card = 3 := by
      rw [card_image_of_injective _ (fun a b h => by simpa using h), card_triZ hs0 h3]
    have hQ1 := hle1 cQ hcQ J hJ
    rw [← hQ] at hQ1
    have := card_le_card hsub
    omega
  have hreflA : ∀ z ∈ triZ s, s - (x + z) ∈ B := by
    intro z hz
    exact mem_image.mpr ⟨s - z, triZ_sub h3 hsZ hz, by abel⟩
  have hreflB : ∀ z ∈ triZ s, s - (-x + z) ∈ A := by
    intro z hz
    exact mem_image.mpr ⟨s - z, triZ_sub h3 hsZ hz, by abel⟩
  have hneA := hne A B x (-x) hx hnx rfl rfl hdisj hreflA rfl
  have hneB := hne B A (-x) x hnx hx rfl rfl hdisj.symm hreflB (union_comm _ _)
  -- the injection
  have hsub : misOn (linkG {s}) (A ∪ B) ⊆
      ((A ×ˢ B).filter fun p => p.1 + p.2 ≠ s).image fun p => ({p.1, p.2} : Finset G) := by
    intro J hJ
    obtain ⟨u, hu⟩ := hneA J hJ
    obtain ⟨v, hv⟩ := hneB J hJ
    have hJA : J ∩ A = {u} := by
      have := hle1 x hx J hJ
      exact eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw => card_le_one.mp this w hw u hu⟩
    have hJB : J ∩ B = {v} := by
      have := hle1 (-x) hnx J hJ
      exact eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw => card_le_one.mp this w hw v hv⟩
    obtain ⟨hJsub, hind, -⟩ := (mem_misOn _).mp hJ
    have hJeq : J = {u, v} := by
      have : J = (J ∩ A) ∪ (J ∩ B) := by
        rw [← inter_union_distrib_left]; exact (inter_eq_left.mpr hJsub).symm
      rw [this, hJA, hJB]; rfl
    have huA : u ∈ A := (mem_inter.mp hu).2
    have hvB : v ∈ B := (mem_inter.mp hv).2
    have huv : u + v ≠ s := by
      intro h
      have huv' : u ≠ v := fun e => disjoint_left.mp hdisj huA (e ▸ hvB)
      exact hind u (mem_inter.mp hu).1 v (mem_inter.mp hv).1
        ((hadj u v (hAψ u huA) (hBψ v hvB)).mpr ⟨huv', Or.inl h⟩)
    exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨huA, hvB⟩, huv⟩, hJeq.symm⟩
  have hcardA : A.card = 3 := by
    rw [hA, card_image_of_injective _ (add_right_injective x), card_triZ hs0 h3]
  have hcardB : B.card = 3 := by
    rw [hB, card_image_of_injective _ (add_right_injective (-x)), card_triZ hs0 h3]
  have hfeq : ((A ×ˢ B).filter fun p => p.1 + p.2 = s) = A.image fun u => (u, s - u) := by
    ext p
    simp only [mem_filter, mem_product, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3'⟩
      exact ⟨p.1, h1, Prod.ext rfl (by simp only; rw [← h3']; abel)⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨hu, ?_⟩, by simp only; abel⟩
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
      exact hreflA z hz
  have hcard6 : ((A ×ˢ B).filter fun p => p.1 + p.2 ≠ s).card = 6 := by
    have h := card_filter_add_card_filter_not (s := A ×ˢ B) (fun p : G × G => p.1 + p.2 = s)
    rw [hfeq, card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1), card_product,
      hcardA, hcardB] at h
    simp only [ne_eq]
    omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = 6 := hcard6

/-- The class of `x`. -/
private def triClass (s x : G) : Finset G := (triZ s).image (x + ·) ∪ (triZ s).image (-x + ·)

omit [Fintype G] in
private theorem mem_triClass {x y : G} : y ∈ triClass s x ↔ triRel s x y := by
  simp only [triClass, mem_union, mem_image, triRel]
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · left; rw [show x + z - x = z by abel]; exact hz
    · right; rw [show -x + z + x = z by abel]; exact hz
  · rintro (h | h)
    · left; exact ⟨y - x, h, by abel⟩
    · right; exact ⟨y + x, h, by abel⟩

omit [Fintype G] in
private theorem triClass_psi (hψs : ψ s = 0) {x y : G} (hx : ψ x = 1) (hy : y ∈ triClass s x) :
    ψ y = 1 := by
  have hz : ∀ z ∈ triZ s, ψ z = 0 := by
    intro z hz
    rcases mem_triZ.mp hz with rfl | rfl | rfl
    · exact map_zero ψ
    · exact hψs
    · rw [map_neg, hψs, neg_zero]
  simp only [triClass, mem_union, mem_image] at hy
  rcases hy with ⟨z, hz', rfl⟩ | ⟨z, hz', rfl⟩
  · rw [map_add, hx, hz z hz', add_zero]
  · rw [map_add, psi_neg_one ψ x hx, hz z hz', add_zero]

omit [Fintype G] in
private theorem triClass_exc (h3 : s + s + s = 0) {x : G} (hexc : x + x ∈ triZ s) :
    triClass s x = (triZ s).image (x + ·) := by
  refine union_eq_left.mpr fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨z - (x + x), triZ_sub h3 hz hexc, by abel⟩

omit [Fintype G] in
private theorem card_triClass (hs0 : s ≠ 0) (h3 : s + s + s = 0) (x : G) :
    (x + x ∉ triZ s → (triClass s x).card = 6) ∧ (x + x ∈ triZ s → (triClass s x).card = 3) := by
  constructor
  · intro hgen
    rw [triClass, card_union_of_disjoint, card_image_of_injective _ (add_right_injective x),
      card_image_of_injective _ (add_right_injective (-x)), card_triZ hs0 h3]
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, hab⟩ := mem_image.mp hu'
    apply hgen
    have : x + x = b - a := by rw [show b - a = (-x + b) - (x + a) + (x + x) by abel, hab]; abel
    rw [this]; exact triZ_sub h3 hb ha
  · intro hexc
    rw [triClass_exc h3 hexc, card_image_of_injective _ (add_right_injective x), card_triZ hs0 h3]

/-- **A translation of order three**: `T = {s}` with `3s = 0` and `s ≠ 0`. -/
private theorem sq_card_misOn_of_order_three (hs0 : s ≠ 0) (h3 : s + s + s = 0) (hψs : ψ s = 0)
    {R : ℕ} (hR : (univ.filter fun x : G => x + x = 0).card ≤ R) (hm : 9 * R ≤ (oddF ψ).card) :
    ((misOn (linkG {s}) (oddF ψ)).card : ℝ) ≤ 2 ^ (((oddF ψ).card : ℝ) * (1 / 2 - 1 / 100000)) := by
  classical
  have hT : ∀ t ∈ ({s} : Finset G), ψ t = 0 := fun t ht => by rw [mem_singleton.mp ht]; exact hψs
  set r := triSetoid h3
  set X := oddF ψ
  have hadj : ∀ x ∈ X, ∀ y ∈ X, (linkG {s}).Adj x y → r x y := by
    intro x hx y hy hxy
    have hx1 : ψ x = 1 := (mem_filter.mp hx).2
    have hy1 : ψ y = 1 := (mem_filter.mp hy).2
    obtain ⟨-, t, ht, h⟩ := (linkG_adj_odd hT hx1 hy1).mp hxy
    rw [mem_singleton.mp ht] at h
    change triRel s x y
    rcases h with h | h | h
    · right; rw [add_comm, h]; exact mem_triZ.mpr (Or.inr (Or.inl rfl))
    · left; rw [← h, show x + s - x = s by abel]; exact mem_triZ.mpr (Or.inr (Or.inl rfl))
    · left; rw [← h, show y - (y + s) = -s by abel]; exact mem_triZ.mpr (Or.inr (Or.inr rfl))
  have hprod := card_misOn_le_prod (linkG {s}) X r hadj
  set cls : Quotient r → Finset G := fun q => X.filter fun x => Quotient.mk r x = q with hcls
  -- describe the classes
  have hclsx : ∀ x ∈ X, cls (Quotient.mk r x) = triClass s x := by
    intro x hx
    have hx1 : ψ x = 1 := (mem_filter.mp hx).2
    ext y
    simp only [hcls, mem_filter, X, oddF, mem_univ, true_and]
    rw [Quotient.eq, mem_triClass]
    constructor
    · rintro ⟨-, h⟩; exact (triRel_equivalence h3).symm h
    · intro h
      exact ⟨triClass_psi hψs hx1 (mem_triClass.mpr h), (triRel_equivalence h3).symm h⟩
  have hcases : ∀ q : Quotient r, cls q = ∅ ∨ ∃ x ∈ X, cls q = triClass s x := by
    intro q
    by_cases hne : (cls q).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxX, hxq⟩ := mem_filter.mp hx
      right; exact ⟨x, hxX, by rw [← hxq]; exact hclsx x hxX⟩
    · left; exact not_nonempty_iff_eq_empty.mp hne
  -- per-class bounds
  set w : Quotient r → ℕ := fun q =>
    if (cls q).card = 6 then 36 else if (cls q).card = 3 then 9 else 1 with hw
  have hper : ∀ q, (misOn (linkG {s}) (cls q)).card ^ 2 ≤ w q := by
    intro q
    rcases hcases q with h | ⟨x, hxX, h⟩
    · rw [h, misOn_empty]; simp [hw, h]
    · have hx1 : ψ x = 1 := (mem_filter.mp hxX).2
      by_cases hg : x + x ∈ triZ s
      · have hc3 := (card_triClass hs0 h3 x).2 hg
        have hmm := MaximalIndependentSets.moon_moser (linkG {s}) (cls q)
        rw [h, hc3] at hmm
        have : (misOn (linkG {s}) (triClass s x)).card ≤ 3 := by
          have : ((misOn (linkG {s}) (triClass s x)).card : ℝ) ≤ 3 := by simpa using hmm
          exact_mod_cast this
        simp only [hw, h, hc3]
        norm_num
        nlinarith
      · have hc6 := (card_triClass hs0 h3 x).1 hg
        have := card_misOn_prism hs0 h3 hψs hx1 hg
        simp only [hw, h, hc6, ite_true]
        rw [triClass] at *
        nlinarith
  have hcard : ∀ q, (cls q).card = 0 ∨ (cls q).card = 3 ∨ (cls q).card = 6 := by
    intro q
    rcases hcases q with h | ⟨x, -, h⟩
    · left; rw [h, card_empty]
    · by_cases hg : x + x ∈ triZ s
      · right; left; rw [h]; exact (card_triClass hs0 h3 x).2 hg
      · right; right; rw [h]; exact (card_triClass hs0 h3 x).1 hg
  set g := (univ.filter fun q : Quotient r => (cls q).card = 6).card
  set e := (univ.filter fun q : Quotient r => (cls q).card = 3).card
  have hprodw : ∏ q, w q = 36 ^ g * 9 ^ e := by
    rw [show (∏ q, w q) = ∏ q, ((if (cls q).card = 6 then 36 else 1) *
        (if (cls q).card = 3 then 9 else 1)) from prod_congr rfl fun q _ => by
          simp only [hw]; split_ifs with h1 h2 <;> simp_all]
    rw [prod_mul_distrib, prod_ite, prod_ite, prod_const_one, prod_const_one, mul_one, mul_one,
      prod_const, prod_const]
  have hsum : X.card = ∑ q, (cls q).card := card_eq_sum_card_fiberwise (fun x _ => mem_univ _)
  -- counting classes
  have hsplit : X.card = 6 * g + 3 * e := by
    rw [hsum]
    rw [show (∑ q, (cls q).card) = ∑ q, ((if (cls q).card = 6 then 6 else 0) +
        (if (cls q).card = 3 then 3 else 0)) from sum_congr rfl fun q _ => by
          rcases hcard q with h | h | h <;> simp [h]]
    rw [sum_add_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    ring
  have hexc : 3 * e ≤ 3 * R := by
    -- exceptional classes lie in `{x | 2x ∈ Z}`
    have hsub : ((univ.filter fun q : Quotient r => (cls q).card = 3)).biUnion cls ⊆
        univ.filter fun x : G => x + x ∈ triZ s := by
      intro y hy
      obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp hy
      have hq3 : (cls q).card = 3 := (mem_filter.mp hq).2
      rcases hcases q with h | ⟨x, hxX, h⟩
      · rw [h] at hq3; simp at hq3
      · have hg : x + x ∈ triZ s := by
          by_contra hg
          have := (card_triClass hs0 h3 x).1 hg
          rw [h] at hq3; omega
        rw [h, triClass_exc h3 hg] at hyq
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hyq
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [show x + z + (x + z) = (x + x) + (z + z) by abel]
        exact triZ_add h3 hg (triZ_add h3 hz hz)
    have hdisj : (↑(univ.filter fun q : Quotient r => (cls q).card = 3) :
        Set (Quotient r)).PairwiseDisjoint cls := by
      intro a _ b _ hab
      rw [Function.onFun, disjoint_left]
      intro y hya hyb
      exact hab ((mem_filter.mp hya).2.symm.trans (mem_filter.mp hyb).2)
    have h1 : (((univ.filter fun q : Quotient r => (cls q).card = 3)).biUnion cls).card =
        e * 3 := by
      rw [card_biUnion hdisj, sum_congr rfl (fun q hq => (mem_filter.mp hq).2), sum_const,
        smul_eq_mul]
    have h2 := (card_le_card hsub).trans (card_double_mem_le (triZ s))
    have h3' : (triZ s).card * (univ.filter fun x : G => x + x = 0).card ≤ 3 * R :=
      Nat.mul_le_mul card_le_three hR
    omega
  have heg : e ≤ g := by omega
  have hc : (misOn (linkG {s}) X).card ^ 2 ≤ 36 ^ g * 9 ^ e := by
    calc (misOn (linkG {s}) X).card ^ 2 ≤ (∏ q, (misOn (linkG {s}) (cls q)).card) ^ 2 :=
          Nat.pow_le_pow_left hprod 2
      _ = ∏ q, (misOn (linkG {s}) (cls q)).card ^ 2 := (prod_pow _ _ _).symm
      _ ≤ ∏ q, w q := prod_le_prod fun q _ => hper q
      _ = 36 ^ g * 9 ^ e := hprodw
  obtain ⟨k, hk⟩ : ∃ k, g = e + k := ⟨g - e, by omega⟩
  have hn : (misOn (linkG {s}) X).card ^ 4 ≤ 2 ^ (17 * e + 11 * k) := by
    calc _ = ((misOn (linkG {s}) X).card ^ 2) ^ 2 := by ring
      _ ≤ (36 ^ g * 9 ^ e) ^ 2 := Nat.pow_le_pow_left hc 2
      _ = (36 ^ 2 * 9 ^ 2) ^ e * (36 ^ 2) ^ k := by
        rw [hk, pow_add]
        simp only [mul_pow, ← pow_mul, Nat.mul_comm e 2, Nat.mul_comm k 2]
        ring
      _ ≤ (2 ^ 17) ^ e * (2 ^ 11) ^ k := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
      _ = _ := by rw [pow_add, pow_mul, pow_mul]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  calc (((misOn (linkG {s}) X).card : ℝ) ^ 4) ≤ (2 : ℝ) ^ (17 * e + 11 * k) := by exact_mod_cast hn
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      rw [hsplit, hk]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) k]

end OrderThree

section Numerics

private theorem log_three_bound : 49 * Real.log 3 + Real.log 5 ≤ 78 * Real.log 2 + Real.log 4 := by
  have h : (5 : ℝ) * 3 ^ 49 ≤ 4 * 2 ^ 78 := by norm_num
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

private theorem log_five_four : Real.log 5 - Real.log 4 ≥ 1 / 5 := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at this
  norm_num at this ⊢
  linarith

private theorem log_three_le : Real.log 3 ≤ 1.1 := by
  have h1 := log_three_bound
  have h2 := log_five_four
  have h3 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  nlinarith

private theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

end Numerics

section DegreeFour

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {ψ : G →+ ZMod 2}

private theorem sum_deg_ge {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) :
    ((transSet T).card + T.card) * ((oddF ψ).card -
      (univ.filter fun x : G => x + x ∈ badSet T).card) ≤
      ∑ x ∈ oddF ψ, ((oddF ψ).filter ((linkG T).Adj x)).card := by
  classical
  set X := oddF ψ
  set Bd := univ.filter fun x : G => x + x ∈ badSet T
  have hgen : X.card - Bd.card ≤ (X.filter fun x => x + x ∉ badSet T).card := by
    have h := card_filter_add_card_filter_not (s := X) (fun x : G => x + x ∈ badSet T)
    have h2 : (X.filter fun x => x + x ∈ badSet T).card ≤ Bd.card :=
      card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    omega
  calc ((transSet T).card + T.card) * (X.card - Bd.card)
      ≤ ((transSet T).card + T.card) * (X.filter fun x => x + x ∉ badSet T).card :=
        Nat.mul_le_mul_left _ hgen
    _ = ∑ x ∈ X.filter (fun x => x + x ∉ badSet T), ((transSet T).card + T.card) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ = ∑ x ∈ X.filter (fun x => x + x ∉ badSet T), (X.filter ((linkG T).Adj x)).card :=
        sum_congr rfl fun x hx => (deg_eq hT (mem_filter.mp (mem_filter.mp hx).1).2
          (mem_filter.mp hx).2).symm
    _ ≤ ∑ x ∈ X, (X.filter ((linkG T).Adj x)).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem two_mul_card_edges_induce (Γ : SimpleGraph G) [DecidableRel Γ.Adj]
    (X : Finset G) [DecidableRel (Γ.induce (X : Set G)).Adj] :
    2 * (Γ.induce (X : Set G)).edgeFinset.card = ∑ x ∈ X, (X.filter (Γ.Adj x)).card := by
  classical
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [degree_induce]
  exact Finset.sum_coe_sort X (fun x => (X.filter (Γ.Adj x)).card)

/-- **Degree at least four**: the edge-count bound (Hassler–Treglown, Lemma 7). -/
private theorem card_misOn_le_of_four_le_degree {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0)
    (hd₀ : 4 ≤ (transSet T).card + T.card)
    (hm : 84 * ((transSet T).card + T.card) +
      42 * (univ.filter fun x : G => x + x ∈ badSet T).card ≤ (oddF ψ).card) :
    ((misOn (linkG T) (oddF ψ)).card : ℝ) ≤ 2 ^ (((oddF ψ).card : ℝ) * (1 / 2 - 1 / 100000)) := by
  classical
  set X := oddF ψ
  set H := (linkG T).induce (X : Set G)
  set d₀ := (transSet T).card + T.card
  set ng := (univ.filter fun x : G => x + x ∈ badSet T).card
  set m := X.card
  have hcardV : Fintype.card (X : Set G) = m := by simp [m]
  have hdeg : ∀ v : (X : Set G), H.degree v = (X.filter ((linkG T).Adj v.1)).card :=
    degree_induce (linkG T) X
  have hΔle : H.maxDegree ≤ d₀ := SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => by
    rw [hdeg]; exact deg_le hT (mem_filter.mp v.2).2
  -- a generic vertex exists
  have hng : ng < m := by omega
  obtain ⟨x, hx⟩ : (X.filter fun x => x + x ∉ badSet T).Nonempty := by
    rw [← card_pos]
    have h := card_filter_add_card_filter_not (s := X) (fun x : G => x + x ∈ badSet T)
    have h2 : (X.filter fun x => x + x ∈ badSet T).card ≤ ng :=
      card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    omega
  have hxX : x ∈ X := (mem_filter.mp hx).1
  have hΔ : H.maxDegree = d₀ := by
    refine le_antisymm hΔle ?_
    have := SimpleGraph.degree_le_maxDegree H ⟨x, hxX⟩
    rw [hdeg] at this
    rwa [deg_eq hT (mem_filter.mp hxX).2 (mem_filter.mp hx).2] at this
  -- edges
  have hE : d₀ * (m - ng) ≤ 2 * H.edgeFinset.card := by
    rw [two_mul_card_edges_induce]; exact sum_deg_ge hT
  set k : ℤ := (H.edgeFinset.card : ℤ) - m
  have hk : (H.edgeFinset.card : ℤ) = Fintype.card (X : Set G) + k := by
    rw [hcardV]; ring
  have hmis := maxIndepSetCount_le_of_edge_count H k (by omega) hΔ hk
  have hle := card_misOn_le_induce (linkG T) X
  -- real bounds
  have hmR : (84 : ℝ) * d₀ + 42 * ng ≤ m := by exact_mod_cast hm
  have hd₀R : (4 : ℝ) ≤ d₀ := by exact_mod_cast hd₀
  have hER : (d₀ : ℝ) * (m - ng) ≤ 2 * H.edgeFinset.card := by
    have : ((d₀ * (m - ng) : ℕ) : ℝ) ≤ ((2 * H.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hE
    rw [Nat.cast_mul, Nat.cast_sub hng.le, Nat.cast_mul] at this
    push_cast at this; exact this
  have hkR : (k : ℝ) = H.edgeFinset.card - m := by
    simp only [k, Int.cast_sub, Int.cast_natCast]
  have hk0 : (0 : ℝ) ≤ k := by rw [hkR]; nlinarith
  have hexp : ((Fintype.card (X : Set G) : ℝ)) / 3 - (k : ℝ) / (13 * d₀) ≤
      49 * m / 156 + ng / 26 := by
    rw [hcardV, hkR]
    have hd₀pos : (0 : ℝ) < d₀ := by linarith
    have hnum : (d₀ : ℝ) * (m - ng) / 2 - m ≤ H.edgeFinset.card - m := by linarith
    have h1 : ((d₀ : ℝ) * (m - ng) / 2 - m) / (13 * d₀) ≤ (H.edgeFinset.card - m) / (13 * d₀) :=
      div_le_div_of_nonneg_right hnum (by linarith)
    have h2 : ((d₀ : ℝ) * (m - ng) / 2 - m) / (13 * d₀) = (m - ng) / 26 - m / (13 * d₀) := by
      field_simp; ring
    have h3 : (m : ℝ) / (13 * d₀) ≤ m / 52 := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num); linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hmisR : (maxIndepSetCount H : ℝ) ≤ (3 : ℝ) ^ ((d₀ : ℝ) / 13 + (49 * m / 156 + ng / 26)) := by
    refine hmis.trans ?_
    rw [Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
      (by positivity)
  have hfinal : (3 : ℝ) ^ ((d₀ : ℝ) / 13 + (49 * m / 156 + ng / 26)) ≤
      2 ^ ((m : ℝ) * (1 / 2 - 1 / 100000)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have h1 := log_three_bound
    have h2 := log_five_four
    have h3 := log_three_le
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have h₂ := Real.log_two_lt_d9
    have h5 := log_three_pos
    have hng0 : (0 : ℝ) ≤ ng := Nat.cast_nonneg _
    nlinarith
  calc ((misOn (linkG T) X).card : ℝ) ≤ maxIndepSetCount H := by exact_mod_cast hle
    _ ≤ _ := hmisR
    _ ≤ _ := hfinal

end DegreeFour

section ManyTranslations

private theorem sum_range_choose_le (m K : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hK : (K : ℝ) ≤ x * m) :
    (∑ i ∈ range (K + 1), ((m.choose i : ℕ) : ℝ)) ≤
      Real.exp ((x + 2 * Real.sqrt x) * m) := by
  have hpow : (x + 1) ^ m = ∑ i ∈ range (m + 1), ((m.choose i : ℕ) : ℝ) * x ^ i := by
    rw [add_pow]; refine sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]
  have hsum : (∑ i ∈ range (K + 1), ((m.choose i : ℕ) : ℝ) * x ^ i) ≤ (x + 1) ^ m := by
    rw [hpow]
    by_cases hKm : K ≤ m
    · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        fun i _ _ => by positivity
    · push Not at hKm
      rw [range_eq_Ico, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (m + 1))
        (by omega : m + 1 ≤ K + 1)]
      have : ∑ i ∈ Ico (m + 1) (K + 1), ((m.choose i : ℕ) : ℝ) * x ^ i = 0 :=
        sum_eq_zero fun i hi => by
          rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hi).1; omega)]; simp
      rw [this, add_zero]
  have hw : ∀ i ∈ range (K + 1), ((m.choose i : ℕ) : ℝ) ≤
      ((m.choose i : ℕ) : ℝ) * x ^ i * (1 / x) ^ K := by
    intro i hi
    have hiK : i ≤ K := by have := mem_range.mp hi; omega
    have h1 : (1 : ℝ) ≤ x ^ i * (1 / x) ^ K := by
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one hx0.le hx1 hiK
    calc ((m.choose i : ℕ) : ℝ) = ((m.choose i : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((m.choose i : ℕ) : ℝ) * (x ^ i * (1 / x) ^ K) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = _ := by ring
  have h1 : (∑ i ∈ range (K + 1), ((m.choose i : ℕ) : ℝ)) ≤ (x + 1) ^ m * (1 / x) ^ K := by
    calc _ ≤ ∑ i ∈ range (K + 1), ((m.choose i : ℕ) : ℝ) * x ^ i * (1 / x) ^ K := sum_le_sum hw
      _ = (∑ i ∈ range (K + 1), ((m.choose i : ℕ) : ℝ) * x ^ i) * (1 / x) ^ K := by
          rw [sum_mul]
      _ ≤ (x + 1) ^ m * (1 / x) ^ K := mul_le_mul_of_nonneg_right hsum (by positivity)
  have h2 : (x + 1) ^ m ≤ Real.exp (x * m) := by
    calc (x + 1) ^ m ≤ (Real.exp x) ^ m := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) m
      _ = Real.exp (x * m) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hlog : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rw [le_div_iff₀ hx0]; linarith)
  have h3 : (1 / x) ^ K ≤ Real.exp (2 * Real.sqrt x * m) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 / x) ^ K), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hb := log_le_two_sqrt (y := 1 / x) (by positivity)
    have hsq : Real.sqrt (1 / x) * x = Real.sqrt x := by
      rw [Real.sqrt_div' 1 hx0.le, Real.sqrt_one]
      field_simp
      rw [Real.sq_sqrt hx0.le]
    calc (K : ℝ) * Real.log (1 / x) ≤ (x * m) * Real.log (1 / x) :=
          mul_le_mul_of_nonneg_right hK hlog
      _ ≤ (x * m) * (2 * Real.sqrt (1 / x)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * (Real.sqrt (1 / x) * x) * m := by ring
      _ = 2 * Real.sqrt x * m := by rw [hsq]
  calc _ ≤ (x + 1) ^ m * (1 / x) ^ K := h1
    _ ≤ Real.exp (x * m) * Real.exp (2 * Real.sqrt x * m) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; ring_nf

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {ψ : G →+ ZMod 2}

omit [Fintype G] in
private theorem card_le_transSet_succ (T : Finset G) : T.card ≤ (transSet T).card + 1 := by
  have : T ⊆ insert 0 (transSet T) := by
    intro t ht
    by_cases h0 : t = 0
    · rw [h0]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_transSet.mpr ⟨h0, Or.inl ht⟩)
  exact (card_le_card this).trans (card_insert_le _ _)

/-- **Many translations**: the bound for nearly regular graphs (Hassler–Treglown, Lemma 5). -/
private theorem card_misOn_le_of_many_translations {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0)
    (hD : 10 ^ 8 ≤ (transSet T).card) (hX : (oddF ψ).Nonempty) :
    ((misOn (linkG T) (oddF ψ)).card : ℝ) ≤ 2 ^ (((oddF ψ).card : ℝ) * (1 / 2 - 1 / 100000)) := by
  classical
  set X := oddF ψ
  set H := (linkG T).induce (X : Set G)
  set m := X.card
  have hcardV : Fintype.card (X : Set G) = m := by simp [m]
  have : Nonempty (X : Set G) := by obtain ⟨x, hx⟩ := hX; exact ⟨⟨x, hx⟩⟩
  have hdeg : ∀ v : (X : Set G), H.degree v = (X.filter ((linkG T).Adj v.1)).card :=
    degree_induce (linkG T) X
  have hmin : (transSet T).card ≤ H.minDegree :=
    SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => by
      rw [hdeg]; exact deg_ge hT (mem_filter.mp v.2).2
  have hmax : H.maxDegree ≤ (transSet T).card + T.card :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => by
      rw [hdeg]; exact deg_le hT (mem_filter.mp v.2).2
  have hTD := card_le_transSet_succ T
  have hΔ : (H.maxDegree : ℝ) ≤ 3 * H.minDegree := by
    have : H.maxDegree ≤ 3 * H.minDegree := by omega
    exact_mod_cast this
  have hblst := maxIndepSetCount_le_of_maxDegree_le H (by norm_num : (1 : ℝ) ≤ 3) hΔ
  rw [hcardV] at hblst
  set δ := H.minDegree
  have hδ : (10 : ℝ) ^ 8 ≤ δ := by
    have : 10 ^ 8 ≤ δ := hD.trans hmin
    exact_mod_cast this
  have hsqδ : (10 : ℝ) ^ 4 ≤ Real.sqrt δ := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]; norm_num at hδ ⊢; linarith
  set x : ℝ := 1 / Real.sqrt δ
  have hxpos : 0 < x := by positivity
  have hx4 : x ≤ 1 / 10 ^ 4 := by
    simp only [x]; exact one_div_le_one_div_of_le (by positivity) hsqδ
  have hx1 : x ≤ 1 := hx4.trans (by norm_num)
  have hsqx : Real.sqrt x ≤ 1 / 10 ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; norm_num at hx4 ⊢; linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hfl : ((⌊(m : ℝ) / Real.sqrt δ⌋₊ : ℕ) : ℝ) ≤ x * m := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    simp only [x]; ring
  have hS := sum_range_choose_le m ⌊(m : ℝ) / Real.sqrt δ⌋₊ hxpos hx1 hfl
  have hle := card_misOn_le_induce (linkG T) X
  calc ((misOn (linkG T) X).card : ℝ) ≤ maxIndepSetCount H := by exact_mod_cast hle
    _ ≤ _ := hblst
    _ ≤ Real.exp ((x + 2 * Real.sqrt x) * m) *
        (3 : ℝ) ^ (3 / (3 + 1) * ((m : ℝ) / 3) + 2 * m / (3 * Real.sqrt δ)) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
    _ ≤ 2 ^ ((m : ℝ) * (1 / 2 - 1 / 100000)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h3 := log_three_le
        have h2 := Real.log_two_gt_d9
        have h3p := log_three_pos
        have hxm : 2 * (m : ℝ) / (3 * Real.sqrt δ) = (2 / 3) * x * m := by simp only [x]; ring
        rw [hxm]
        nlinarith [mul_le_mul_of_nonneg_right hx4 hm0, mul_le_mul_of_nonneg_right hsqx hm0]

end ManyTranslations

section SingleTranslation

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {ψ : G →+ ZMod 2} {s : G}

omit [Fintype G] [DecidableEq G] in
private theorem tri_mem (h3s : s + s + s ≠ 0) {x y z : G} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (e1 : x + y = s ∨ x + s = y ∨ y + s = x) (e2 : y + z = s ∨ y + s = z ∨ z + s = y)
    (e3 : x + z = s ∨ x + s = z ∨ z + s = x) :
    (x + x = s ∨ x + x = -s) ∨ (y + y = s ∨ y + y = -s) ∨ (z + z = s ∨ z + z = -s) := by
  rcases e1 with h1 | h1 | h1 <;> rcases e2 with h2 | h2 | h2 <;> rcases e3 with h3 | h3 | h3
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • h2 + h3) hxy
  · exact absurd (by linear_combination (norm := module) h1 - h2) hxz
  · exact absurd (by linear_combination (norm := module) h1 - h2) hxz
  · exact absurd (by linear_combination (norm := module) h1 - h3) hyz
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • h2 + h3) hxy
  · exact Or.inr (Or.inl (Or.inr (by linear_combination (norm := module) h1 + h2 + h3)))
  · exact absurd (by linear_combination (norm := module) h1 - h3) hyz
  · exact Or.inl (Or.inr (by linear_combination (norm := module) h1 + h2 + h3))
  · exact absurd (by linear_combination (norm := module) h2 - h3) hxy
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • h2 + h3) hxy
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • h1 + h3) hyz
  · exact Or.inl (Or.inl (by linear_combination (norm := module) h1 + h2 - h3))
  · exact Or.inl (Or.inr (by linear_combination (norm := module) h1 + h2 + h3))
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • h2 + h3) hxy
  · exact absurd (by linear_combination (norm := module) h1 + h2 + h3) h3s
  · exact absurd (by linear_combination (norm := module) h1 - h2) hxz
  · exact absurd (by linear_combination (norm := module) (2 : ℤ) • h1 - h2 - h3) hxy
  · exact absurd (by linear_combination (norm := module) h2 - h3) hxy
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • h2 + h3) hxy
  · exact Or.inl (Or.inl (by linear_combination (norm := module) (-1 : ℤ) • h1 + h2 + h3))
  · exact absurd (by linear_combination (norm := module) h1 - h3) hyz
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • h1 + h2) hxz
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • h2 + h3) hxy
  · exact absurd (by linear_combination (norm := module) (-1 : ℤ) • (2 : ℤ) • h1 + h2 + h3) hxy
  · exact Or.inr (Or.inl (Or.inl (by linear_combination (norm := module) h1 - h2 + h3)))
  · exact absurd (by linear_combination (norm := module) h1 + h2 + h3) h3s
  · exact absurd (by linear_combination (norm := module) h2 - h3) hxy

variable (ψ s) in
/-- Vertices that may lie in triangles. -/
private def t0 : Finset G := (oddF ψ).filter fun x => x + x = s ∨ x + x = -s

variable (ψ s) in
/-- What remains after fixing the part `J` of a maximal independent set inside `t0`. -/
private noncomputable def yJ (J : Finset G) : Finset G :=
  ((oddF ψ) \ t0 ψ s).filter fun y => ∀ j ∈ J, ¬ (linkG {s}).Adj j y

private theorem card_misOn_le_sum_yJ :
    (misOn (linkG {s}) (oddF ψ)).card ≤
      ∑ J ∈ (t0 ψ s).powerset, (misOn (linkG {s}) (yJ ψ s J)).card := by
  classical
  have hsub : misOn (linkG {s}) (oddF ψ) ⊆ (t0 ψ s).powerset.biUnion fun J =>
      (misOn (linkG {s}) (yJ ψ s J)).image (· ∪ J) := by
    intro I hI
    obtain ⟨hIX, hind, hdom⟩ := (mem_misOn _).mp hI
    refine mem_biUnion.mpr ⟨I ∩ t0 ψ s, mem_powerset.mpr inter_subset_right,
      mem_image.mpr ⟨I \ t0 ψ s, ?_, ?_⟩⟩
    · rw [mem_misOn]
      refine ⟨fun v hv => ?_, fun u hu w hw => hind u (mem_sdiff.mp hu).1 w (mem_sdiff.mp hw).1,
        fun v hv hvI => ?_⟩
      · obtain ⟨hvI, hvt⟩ := mem_sdiff.mp hv
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hIX hvI, hvt⟩, fun j hj hadj => ?_⟩
        exact hind j (mem_inter.mp hj).1 v hvI hadj
      · obtain ⟨hvX', hvJ⟩ := mem_filter.mp hv
        obtain ⟨hvX, hvt⟩ := mem_sdiff.mp hvX'
        have hvI' : v ∉ I := fun h => hvI (mem_sdiff.mpr ⟨h, hvt⟩)
        obtain ⟨u, hu, huv⟩ := hdom v hvX hvI'
        refine ⟨u, mem_sdiff.mpr ⟨hu, fun hut => hvJ u (mem_inter.mpr ⟨hu, hut⟩) huv⟩, huv⟩
    · ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le.trans (sum_le_sum fun J _ => card_image_le)

omit [Fintype G] in
private theorem card_transSet_single (hs0 : s ≠ 0) :
    1 ≤ (transSet ({s} : Finset G)).card ∧ (transSet ({s} : Finset G)).card ≤ 2 := by
  have heq : transSet ({s} : Finset G) = {s, -s} := by
    ext e
    rw [mem_transSet]
    simp only [mem_singleton, mem_insert]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr (by rw [← h, neg_neg])
    · rintro (rfl | rfl)
      · exact ⟨hs0, Or.inl rfl⟩
      · exact ⟨neg_ne_zero.mpr hs0, Or.inr (neg_neg s)⟩
  rw [heq]
  exact ⟨Finset.card_pos.mpr ⟨s, mem_insert_self _ _⟩, card_le_two⟩

/-- Degree sum on a subset `Y` of the odd coset. -/
private theorem sum_deg_sub_ge {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {Y : Finset G}
    (hY : Y ⊆ oddF ψ) :
    ((transSet T).card + T.card) * (Y.card -
      (univ.filter fun x : G => x + x ∈ badSet T).card) ≤
      ∑ y ∈ Y, ((oddF ψ).filter ((linkG T).Adj y)).card := by
  classical
  set Bd := univ.filter fun x : G => x + x ∈ badSet T
  have hgen : Y.card - Bd.card ≤ (Y.filter fun x => x + x ∉ badSet T).card := by
    have h := card_filter_add_card_filter_not (s := Y) (fun x : G => x + x ∈ badSet T)
    have h2 : (Y.filter fun x => x + x ∈ badSet T).card ≤ Bd.card :=
      card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    omega
  calc ((transSet T).card + T.card) * (Y.card - Bd.card)
      ≤ ((transSet T).card + T.card) * (Y.filter fun x => x + x ∉ badSet T).card :=
        Nat.mul_le_mul_left _ hgen
    _ = ∑ x ∈ Y.filter (fun x => x + x ∉ badSet T), ((transSet T).card + T.card) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ = ∑ x ∈ Y.filter (fun x => x + x ∉ badSet T), ((oddF ψ).filter ((linkG T).Adj x)).card :=
        sum_congr rfl fun x hx => (deg_eq hT (mem_filter.mp (hY (mem_filter.mp hx).1)).2
          (mem_filter.mp hx).2).symm
    _ ≤ ∑ x ∈ Y, ((oddF ψ).filter ((linkG T).Adj x)).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

/-- Edges leaving `Y` within the odd coset. -/
private theorem sum_out_le {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {Y : Finset G} (hY : Y ⊆ oddF ψ) :
    ∑ y ∈ Y, (((oddF ψ) \ Y).filter ((linkG T).Adj y)).card ≤
      ((transSet T).card + T.card) * ((oddF ψ) \ Y).card := by
  classical
  have h : ∑ y ∈ Y, (((oddF ψ) \ Y).filter ((linkG T).Adj y)).card =
      ∑ z ∈ (oddF ψ) \ Y, (Y.filter ((linkG T).Adj z)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    by_cases h : (linkG T).Adj y z
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  rw [h, mul_comm]
  calc _ ≤ ∑ _z ∈ (oddF ψ) \ Y, ((transSet T).card + T.card) := sum_le_sum fun z hz =>
        (card_le_card (monotone_filter_left _ (hY.trans subset_rfl) |>.trans (by
          intro w hw; exact hw))).trans (deg_le hT (mem_filter.mp (mem_sdiff.mp hz).1).2)
    _ = _ := by rw [sum_const, smul_eq_mul]

private theorem card_X_sdiff_yJ {J : Finset G} (hT : ∀ t ∈ ({s} : Finset G), ψ t = 0) (hs0 : s ≠ 0)
    (hJ : J ⊆ t0 ψ s) :
    ((oddF ψ) \ yJ ψ s J).card ≤ 4 * (t0 ψ s).card := by
  classical
  have hsub : (oddF ψ) \ yJ ψ s J ⊆
      t0 ψ s ∪ J.biUnion fun j => (oddF ψ).filter ((linkG {s}).Adj j) := by
    intro v hv
    obtain ⟨hvX, hvY⟩ := mem_sdiff.mp hv
    by_cases hvt : v ∈ t0 ψ s
    · exact mem_union_left _ hvt
    · have : ¬ ∀ j ∈ J, ¬ (linkG {s}).Adj j v := fun h =>
        hvY (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvX, hvt⟩, h⟩)
      push Not at this
      obtain ⟨j, hj, hadj⟩ := this
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hvX, hadj⟩⟩)
  have hJdeg : ∀ j ∈ J, ((oddF ψ).filter ((linkG {s}).Adj j)).card ≤ 3 := by
    intro j hj
    have hj1 : ψ j = 1 := (mem_filter.mp (mem_filter.mp (hJ hj)).1).2
    have := deg_le hT hj1
    rw [card_singleton] at this
    have := (card_transSet_single hs0).2
    omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (t0 ψ s).card + ∑ j ∈ J, ((oddF ψ).filter ((linkG {s}).Adj j)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    _ ≤ (t0 ψ s).card + ∑ _j ∈ J, 3 := Nat.add_le_add_left (sum_le_sum hJdeg) _
    _ ≤ 4 * (t0 ψ s).card := by
        rw [sum_const, smul_eq_mul]
        have := card_le_card hJ
        omega

/-- The bound for each part `J`. -/
private theorem card_misOn_yJ_le (hs0 : s ≠ 0) (h3s : s + s + s ≠ 0)
    (hψs : ψ s = 0) {J : Finset G} (hJ : J ⊆ t0 ψ s) :
    ((misOn (linkG {s}) (yJ ψ s J)).card : ℝ) ≤
      2 ^ (((oddF ψ).card : ℝ) * (1 / 2 - 1 / 1800) +
        (3 / 2 * (univ.filter fun x : G => x + x ∈ badSet {s}).card +
          6 * (t0 ψ s).card) / 900) := by
  classical
  obtain ⟨htlo, hthi⟩ := card_transSet_single hs0
  have hT : ∀ t ∈ ({s} : Finset G), ψ t = 0 := fun t ht => by rw [mem_singleton.mp ht]; exact hψs
  set X := oddF ψ
  set Y := yJ ψ s J
  set m := X.card
  set ng := (univ.filter fun x : G => x + x ∈ badSet {s}).card
  set τ₀ := (t0 ψ s).card
  have hYX : Y ⊆ X := fun y hy => (mem_sdiff.mp (mem_filter.mp hy).1).1
  have hYt : ∀ y ∈ Y, y ∉ t0 ψ s := fun y hy => (mem_sdiff.mp (mem_filter.mp hy).1).2
  have hexp0 : (0 : ℝ) ≤ (m : ℝ) * (1 / 2 - 1 / 1800) + (3 / 2 * ng + 6 * τ₀) / 900 := by
    positivity
  rcases Y.eq_empty_or_nonempty with hY0 | hYne
  · rw [hY0, misOn_empty, card_singleton, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) hexp0
  set n := Y.card
  have hn1 : 1 ≤ n := card_pos.mpr hYne
  set H := (linkG {s}).induce (Y : Set G)
  have hcardV : Fintype.card (Y : Set G) = n := by simp [n]
  have hdeg3 : ∀ y ∈ X, (X.filter ((linkG {s}).Adj y)).card ≤ 3 := by
    intro y hy
    have := deg_le hT (mem_filter.mp hy).2
    rw [card_singleton] at this
    exact this.trans (by omega)
  have hΔ : H.maxDegree ≤ 3 := SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => by
    rw [degree_induce]
    exact (card_le_card (monotone_filter_left _ hYX)).trans (hdeg3 v.1 (hYX v.2))
  have htri : ∀ a b c : (Y : Set G), a ∉ (∅ : Finset (Y : Set G)) → b ∉ (∅ : Finset (Y : Set G)) →
      c ∉ (∅ : Finset (Y : Set G)) → ¬(H.Adj a b ∧ H.Adj b c ∧ H.Adj a c) := by
    rintro a b c - - - ⟨hab, hbc, hac⟩
    have ha1 : ψ a.1 = 1 := (mem_filter.mp (hYX a.2)).2
    have hb1 : ψ b.1 = 1 := (mem_filter.mp (hYX b.2)).2
    have hc1 : ψ c.1 = 1 := (mem_filter.mp (hYX c.2)).2
    obtain ⟨hab', t, ht, e1⟩ := (linkG_adj_odd hT ha1 hb1).mp hab
    obtain ⟨hbc', t', ht', e2⟩ := (linkG_adj_odd hT hb1 hc1).mp hbc
    obtain ⟨hac', t'', ht'', e3⟩ := (linkG_adj_odd hT ha1 hc1).mp hac
    rw [mem_singleton.mp ht] at e1; rw [mem_singleton.mp ht'] at e2
    rw [mem_singleton.mp ht''] at e3
    rcases tri_mem h3s hab' hbc' hac' e1 e2 e3 with h | h | h
    · exact hYt a.1 a.2 (mem_filter.mpr ⟨hYX a.2, h⟩)
    · exact hYt b.1 b.2 (mem_filter.mpr ⟨hYX b.2, h⟩)
    · exact hYt c.1 c.2 (mem_filter.mpr ⟨hYX c.2, h⟩)
  set E := H.edgeFinset.card
  have he : (n : ℝ) / 2 + ((E : ℝ) - n / 2) ≤
      {e ∈ H.edgeSet | ∀ v ∈ e, v ∉ (∅ : Finset (Y : Set G))}.ncard := by
    have : {e ∈ H.edgeSet | ∀ v ∈ e, v ∉ (∅ : Finset (Y : Set G))} = H.edgeSet := by
      ext e; simp
    rw [this, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    linarith
  have hlem := maxIndepSetCount_le_of_almost_triangleFree H ∅ hn1 (by norm_num : 1 ≤ 3)
    ((E : ℝ) - n / 2) htri hΔ (by rw [hcardV, card_empty, Nat.sub_zero]) he
  -- lower bound on edges
  have h2E : 2 * (n - ng) ≤ 2 * E + 3 * (X \ Y).card := by
    have h1 : 2 * (n - ng) ≤ ∑ y ∈ Y, (X.filter ((linkG {s}).Adj y)).card := by
      have := sum_deg_sub_ge hT hYX
      rw [card_singleton] at this
      exact (Nat.mul_le_mul_right _ (show 2 ≤ (transSet {s}).card + 1 by omega)).trans this
    have h2 : ∑ y ∈ Y, ((X \ Y).filter ((linkG {s}).Adj y)).card ≤ 3 * (X \ Y).card := by
      have := sum_out_le hT hYX
      rw [card_singleton] at this
      exact this.trans (Nat.mul_le_mul_right _ (show (transSet {s}).card + 1 ≤ 3 by omega))
    have h3 : 2 * E = ∑ y ∈ Y, (Y.filter ((linkG {s}).Adj y)).card :=
      two_mul_card_edges_induce (linkG {s}) Y
    have h4 : ∀ y ∈ Y, (X.filter ((linkG {s}).Adj y)).card =
        (Y.filter ((linkG {s}).Adj y)).card + ((X \ Y).filter ((linkG {s}).Adj y)).card := by
      intro y _
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff)]
      congr 1
      ext z; simp only [mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hz, ha⟩; by_cases hzY : z ∈ Y
        · exact Or.inl ⟨hzY, ha⟩
        · exact Or.inr ⟨⟨hz, hzY⟩, ha⟩
      · rintro (⟨hz, ha⟩ | ⟨⟨hz, -⟩, ha⟩)
        · exact ⟨hYX hz, ha⟩
        · exact ⟨hz, ha⟩
    rw [sum_congr rfl h4, sum_add_distrib] at h1
    omega
  have hXY := card_X_sdiff_yJ hT hs0 hJ
  have hnm : n ≤ m := card_le_card hYX
  have hle := card_misOn_le_induce (linkG {s}) Y
  calc ((misOn (linkG {s}) Y).card : ℝ) ≤ maxIndepSetCount H := by exact_mod_cast hle
    _ ≤ _ := hlem
    _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h2ER : (2 : ℝ) * n - 2 * ng ≤ 2 * E + 3 * (X \ Y).card := by
          have : ((2 * (n - ng) : ℕ) : ℝ) ≤ ((2 * E + 3 * (X \ Y).card : ℕ) : ℝ) := by
            exact_mod_cast h2E
          push_cast at this
          rcases le_or_gt ng n with hng | hng
          · rw [Nat.cast_sub hng] at this; linarith
          · have : (n : ℝ) < ng := by exact_mod_cast hng
            have h0 : (0 : ℝ) ≤ 2 * E + 3 * (X \ Y).card := by positivity
            linarith
        have hXYR : ((X \ Y).card : ℝ) ≤ 4 * τ₀ := by exact_mod_cast hXY
        have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
        simp only [card_empty, Nat.cast_zero, mul_zero, add_zero]
        nlinarith

/-- A singleton seed with `3s ≠ 0` has either order at least four or order two;
for a nonzero involution, `3s = s ≠ 0`. -/
private theorem card_misOn_le_of_single (hs0 : s ≠ 0) (h3s : s + s + s ≠ 0)
    (hψs : ψ s = 0)
    (hm : 4000 * (t0 ψ s).card + 10 * (univ.filter fun x : G => x + x ∈ badSet {s}).card ≤
      (oddF ψ).card) :
    ((misOn (linkG {s}) (oddF ψ)).card : ℝ) ≤ 2 ^ (((oddF ψ).card : ℝ) * (1 / 2 - 1 / 100000)) := by
  classical
  set m := (oddF ψ).card
  set ng := (univ.filter fun x : G => x + x ∈ badSet {s}).card
  set τ₀ := (t0 ψ s).card
  set e := ((m : ℝ) * (1 / 2 - 1 / 1800) + (3 / 2 * ng + 6 * τ₀) / 900)
  have hsum := card_misOn_le_sum_yJ (ψ := ψ) (s := s)
  calc ((misOn (linkG {s}) (oddF ψ)).card : ℝ)
      ≤ ∑ J ∈ (t0 ψ s).powerset, ((misOn (linkG {s}) (yJ ψ s J)).card : ℝ) := by
        exact_mod_cast hsum
    _ ≤ ∑ _J ∈ (t0 ψ s).powerset, (2 : ℝ) ^ e :=
        sum_le_sum fun J hJ => card_misOn_yJ_le hs0 h3s hψs (mem_powerset.mp hJ)
    _ = 2 ^ τ₀ * (2 : ℝ) ^ e := by
        simp only [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; rfl
    _ = (2 : ℝ) ^ ((τ₀ : ℝ) + e) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) (τ₀ : ℝ) e, Real.rpow_natCast]
    _ ≤ 2 ^ ((m : ℝ) * (1 / 2 - 1 / 100000)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (4000 : ℝ) * τ₀ + 10 * ng ≤ m := by exact_mod_cast hm
        simp only [e]
        nlinarith [Nat.cast_nonneg (α := ℝ) ng]

end SingleTranslation

section Combine

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {ψ : G →+ ZMod 2}

private theorem real_le_of_sq_le {c m : ℕ} (h : c ^ 2 ≤ 2 ^ m) : (c : ℝ) ≤ 2 ^ ((m : ℝ) / 2) := by
  have h' : (c : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast h
  have h2 : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
    rw [show (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = m by push_cast; ring, Real.rpow_natCast]
  rw [← h2] at h'
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp h'

omit [Fintype G] in
private theorem card_badSet_le (T : Finset G) :
    (badSet T).card ≤ T.card * (1 + (transSet T).card) := by
  unfold badSet
  calc _ ≤ T.card + ((T ×ˢ transSet T).image fun p => p.1 - p.2).card := card_union_le _ _
    _ ≤ T.card + T.card * (transSet T).card :=
        Nat.add_le_add_left (card_image_le.trans (card_product _ _).le) _
    _ = _ := by ring

private theorem card_t0_le {s : G} {R : ℕ} (hR : (univ.filter fun x : G => x + x = 0).card ≤ R) :
    (t0 ψ s).card ≤ 2 * R := by
  have hsub : t0 ψ s ⊆ univ.filter fun x : G => x + x ∈ ({s, -s} : Finset G) := by
    intro x hx
    obtain ⟨-, h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases h with h | h <;> simp [h]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ({s, -s} : Finset G).card * (univ.filter fun x : G => x + x = 0).card :=
        card_double_mem_le _
    _ ≤ 2 * R := Nat.mul_le_mul (card_le_two) hR

omit [Fintype G] in
/-- Classification of the small cases. -/
private theorem small_cases {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0)
    (hd : (transSet T).card + T.card ≤ 3) :
    (∃ s : G, s + s = 0 ∧ ψ s = 0 ∧ ∀ t ∈ T, t = 0 ∨ t = s) ∨
      (∃ s : G, T = {s} ∧ s + s ≠ 0 ∧ ψ s = 0) := by
  classical
  by_cases hex : ∃ t ∈ T, t + t ≠ 0
  · obtain ⟨t, ht, ht2⟩ := hex
    right
    have ht0 : t ≠ 0 := fun h => ht2 (by rw [h, add_zero])
    have htnt : t ≠ -t := fun h => ht2 (by nth_rewrite 2 [h]; exact add_neg_cancel t)
    have hD2 : 2 ≤ (transSet T).card := by
      have : ({t, -t} : Finset G) ⊆ transSet T := by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_transSet.mpr ⟨ht0, Or.inl ht⟩
        · exact mem_transSet.mpr ⟨neg_ne_zero.mpr ht0, Or.inr (by rwa [neg_neg])⟩
      have := card_le_card this
      rwa [card_pair htnt] at this
    have hT1 : T.card ≤ 1 := by omega
    have : T = {t} := by
      rw [eq_singleton_iff_unique_mem]
      exact ⟨ht, fun x hx => card_le_one.mp hT1 x hx t ht⟩
    exact ⟨t, this, ht2, hT t ht⟩
  · push Not at hex
    left
    by_cases hne : ∃ a ∈ T, a ≠ 0
    · obtain ⟨a, ha, ha0⟩ := hne
      refine ⟨a, hex a ha, hT a ha, fun t ht => ?_⟩
      by_contra h
      push Not at h
      obtain ⟨ht0, hta⟩ := h
      have hsub : ({a, t} : Finset G) ⊆ transSet T := by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_transSet.mpr ⟨ha0, Or.inl ha⟩
        · exact mem_transSet.mpr ⟨ht0, Or.inl ht⟩
      have h1 := card_le_card hsub
      rw [card_pair (Ne.symm hta)] at h1
      have h2 : 2 ≤ T.card := by
        have := card_le_card (show ({a, t} : Finset G) ⊆ T by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact ha
          · exact ht)
        rwa [card_pair (Ne.symm hta)] at this
      omega
    · push Not at hne
      exact ⟨0, add_zero 0, map_zero ψ, fun t ht => Or.inl (hne t ht)⟩

/-- **Link-graph bound**: for every finite `T` in the even subgroup, the distinct link graph of
`T` on the odd coset has at most `2 ^ (m / 2)` maximal independent sets, once
`m ≥ 10¹⁸ (R + 1)` with `R` the number of `2`-torsion elements. -/
private theorem card_misOn_link_le {T : Finset G} (hT : ∀ t ∈ T, ψ t = 0) {R : ℕ}
    (hR : (univ.filter fun x : G => x + x = 0).card ≤ R)
    (hm : 10 ^ 18 * (R + 1) ≤ (oddF ψ).card) :
    ((misOn (linkG T) (oddF ψ)).card : ℝ) ≤ 2 ^ (((oddF ψ).card : ℝ) / 2) ∧
    ((¬ ∃ s : G, s + s = 0 ∧ T = {0, s}) →
      ((misOn (linkG T) (oddF ψ)).card : ℝ) ≤
        2 ^ (((oddF ψ).card : ℝ) * (1 / 2 - 1 / 100000))) := by
  classical
  set m := (oddF ψ).card
  have easy (h : ((misOn (linkG T) (oddF ψ)).card : ℝ) ≤
      2 ^ ((m : ℝ) * (1 / 2 - 1 / 100000))) :
      ((misOn (linkG T) (oddF ψ)).card : ℝ) ≤ 2 ^ ((m : ℝ) / 2) ∧
        ((¬ ∃ s : G, s + s = 0 ∧ T = {0, s}) →
        ((misOn (linkG T) (oddF ψ)).card : ℝ) ≤ 2 ^ ((m : ℝ) * (1 / 2 - 1 / 100000))) := by
    refine ⟨h.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_), fun _ => h⟩
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have singleton (s : G) (hs : s ≠ 0) (hψ : ψ s = 0) :
      ((misOn (linkG {s}) (oddF ψ)).card : ℝ) ≤ 2 ^ ((m : ℝ) * (1 / 2 - 1 / 100000)) := by
    by_cases h3 : s + s + s = 0
    · exact sq_card_misOn_of_order_three hs h3 hψ hR (by omega)
    · refine card_misOn_le_of_single hs h3 hψ ?_
      have ht := card_t0_le (ψ := ψ) (s := s) hR
      have hng := card_double_mem_le (badSet ({s} : Finset G))
      have hbad := card_badSet_le ({s} : Finset G)
      rw [card_singleton, one_mul] at hbad
      have hb := (card_transSet_single hs).2
      have : (univ.filter fun x : G => x + x ∈ badSet ({s} : Finset G)).card ≤ 3 * R :=
        hng.trans (Nat.mul_le_mul (by omega) hR)
      omega
  have hX : (oddF ψ).Nonempty := by
    rw [← card_pos]; omega
  by_cases hA : 10 ^ 8 ≤ (transSet T).card
  · exact easy (card_misOn_le_of_many_translations hT hA hX)
  push Not at hA
  have hTD := card_le_transSet_succ T
  by_cases hB : 4 ≤ (transSet T).card + T.card
  · apply easy
    refine card_misOn_le_of_four_le_degree hT hB ?_
    have hng := card_double_mem_le (badSet T)
    have hbad := card_badSet_le T
    have h1 : (badSet T).card ≤ 10 ^ 16 := by
      calc _ ≤ T.card * (1 + (transSet T).card) := hbad
        _ ≤ 10 ^ 8 * 10 ^ 8 := Nat.mul_le_mul (by omega) (by omega)
        _ = 10 ^ 16 := by norm_num
    have h2 : (univ.filter fun x : G => x + x ∈ badSet T).card ≤ 10 ^ 16 * R :=
      hng.trans (Nat.mul_le_mul h1 hR)
    have h3 : (transSet T).card + T.card ≤ 2 * 10 ^ 8 := by omega
    nlinarith
  push Not at hB
  rcases small_cases hT (by omega) with ⟨s, hs, hψs, hTs⟩ | ⟨s, rfl, h2s, hψs⟩
  · refine ⟨real_le_of_sq_le (sq_card_misOn_of_subset_pair hs hψs hTs), fun hnot => ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have honly : misOn (linkG (∅ : Finset G)) (oddF ψ) ⊆ {oddF ψ} := by
        intro I hI
        obtain ⟨hsub, -, hdom⟩ := (mem_misOn _).1 hI
        apply mem_singleton.mpr (Finset.Subset.antisymm hsub _)
        intro v hv
        by_contra hn
        obtain ⟨u, -, _, s, hs, -⟩ := hdom v hv hn
        exact Finset.notMem_empty s hs
      have hc := card_le_card honly
      rw [card_singleton] at hc
      exact (Nat.cast_le_one.mpr hc).trans (Real.one_le_rpow one_le_two (by positivity))
    · have h0 : (0 : G) ∉ T := by
        intro h0
        apply hnot
        by_cases hsT : s ∈ T
        · exact ⟨s, hs, Finset.Subset.antisymm (fun x hx => by simpa using hTs x hx)
            (insert_subset h0 (singleton_subset_iff.mpr hsT))⟩
        · refine ⟨0, add_zero _, ?_⟩
          simp only [insert_eq_of_mem (mem_singleton_self _)]
          exact eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx => (hTs x hx).resolve_right
            (fun he => hsT (he ▸ hx))⟩
      have heq : T = {s} := by
        obtain ⟨x, hx⟩ := hne
        have mem_eq (t) (ht : t ∈ T) : t = s := (hTs t ht).resolve_left (fun he => h0 (he ▸ ht))
        exact eq_singleton_iff_unique_mem.mpr ⟨mem_eq x hx ▸ hx, mem_eq⟩
      have hs0 : s ≠ 0 := by rintro rfl; rw [heq] at h0; simp at h0
      rw [heq]
      exact singleton s hs0 hψs
  · apply easy
    exact singleton s (fun he => h2s (by rw [he, add_zero])) hψs

end Combine

section Assembly

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
open Classical in
private theorem maxDSF_eq_card : maxDistinctSumFreeCount G =
    ((univ : Finset G).powerset.filter fun S : Finset G =>
      Maximal IsDistinctSumFreeSet (↑S : Set G)).card := by
  have : {S : Set G | Maximal IsDistinctSumFreeSet S} = (fun S : Finset G => (S : Set G)) ''
      ↑((univ : Finset G).powerset.filter fun S : Finset G =>
        Maximal IsDistinctSumFreeSet (↑S : Set G)) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_powerset, subset_univ, true_and]
    constructor
    · intro h; exact ⟨S.toFinset, by simpa using h, by simp⟩
    · rintro ⟨T, hT, rfl⟩; exact hT
  rw [maxDistinctSumFreeCount, this, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

omit [DecidableEq G] in
open Classical in
private theorem mem_misOn_of_maximal {T B I : Finset G}
    (h : Maximal (IsDistinctLinkIndep (T : Set G) (B : Set G)) (I : Set G)) :
    I ∈ misOn (linkG T) (B.filter fun x => ¬ DistinctLinkLoop (T : Set G) x) := by
  classical
  obtain ⟨⟨hIB, hloop, hadj⟩, hmax⟩ := h
  rw [mem_misOn]
  refine ⟨fun x hx => mem_filter.mpr ⟨hIB hx, hloop x hx⟩, fun u hu w hw => hadj u hu w hw,
    fun v hv hvI => ?_⟩
  obtain ⟨hvB, hvl⟩ := mem_filter.mp hv
  by_contra hcon
  push Not at hcon
  have hJ : IsDistinctLinkIndep (T : Set G) (B : Set G) (insert v (I : Set G)) := by
    refine ⟨Set.insert_subset hvB hIB, ?_, ?_⟩
    · rintro x (rfl | hx)
      · exact hvl
      · exact hloop x hx
    · rintro x (rfl | hx) y (rfl | hy)
      · exact fun h => h.1 rfl
      · exact fun h => hcon y hy ((linkG T).adj_symm (h : (linkG T).Adj _ y))
      · exact fun h => hcon x hx h
      · exact hadj x hx y hy
  exact hvI (hmax hJ (Set.subset_insert _ _) (Set.mem_insert v _))

private theorem schurPairs_le (F : Finset G) :
    (schurPairs F).card ≤ (dTriples F).card + 3 * Fintype.card G := by
  have hsub : schurPairs F ⊆ dTriples F ∪ (univ.image fun a : G => (a, a)) ∪
      (univ.image fun b : G => ((0 : G), b)) ∪ (univ.image fun a : G => (a, (0 : G))) := by
    intro p hp
    simp only [schurPairs, mem_filter, mem_product] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    simp only [mem_union, mem_image, mem_univ, true_and]
    by_cases hab : p.1 = p.2
    · left; left; right; exact ⟨p.1, Prod.ext rfl hab⟩
    by_cases hb : p.1 + p.2 = p.1
    · right; exact ⟨p.1, Prod.ext rfl (by simpa using hb : p.2 = 0).symm⟩
    by_cases ha : p.1 + p.2 = p.2
    · left; right; exact ⟨p.2, Prod.ext (by simpa using ha : p.1 = 0).symm rfl⟩
    left; left; left
    exact mem_dTriples.mpr ⟨h1, h2, hab, hb, ha, h3⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (dTriples F).card + Fintype.card G + Fintype.card G + Fintype.card G := by
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_)) ?_)) ?_) <;>
        exact card_image_le.trans card_univ.le
    _ = _ := by ring

omit [AddCommGroup G] [DecidableEq G] in
private theorem isTypeOneGroup_two (h2 : 2 ∣ Fintype.card G) : IsTypeOneGroup G 2 :=
  ⟨Nat.prime_two, by norm_num, h2, fun q hq _ _ => hq.two_le⟩

omit [DecidableEq G] in
private theorem oddF_sumFree (ψ : G →+ ZMod 2) : IsSumFreeSet ((oddF ψ : Finset G) : Set G) := by
  intro x hx y hy hxy
  simp only [coe_filter, oddF, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy hxy
  rw [map_add, hx, hy] at hxy
  exact absurd hxy (by decide)

omit [DecidableEq G] in
private theorem card_oddF_mul_two {ψ : G →+ ZMod 2} (hψ : Function.Surjective ψ) :
    (oddF ψ).card * 2 = Fintype.card G := by
  rw [← card_odd_mul_two ψ hψ, oddF, Fintype.card_subtype]

private theorem zmod2_eq_zero_of_ne_one {z : ZMod 2} (h : z ≠ 1) : z = 0 := by
  revert z; decide

open Classical in
/-- **Upper bound** for groups of even order with few elements of order two. -/
private theorem count_filtered {ε : ℝ} (hε : 0 < ε) (strict : Bool) :
    ∃ n₀ : ℕ, ∀ (G : Type*) [AddCommGroup G]
    [Fintype G] [DecidableEq G], n₀ ≤ Fintype.card G → 2 ∣ Fintype.card G →
    4 * 10 ^ 18 * (univ.filter fun x : G => x + x = 0).card ≤ Fintype.card G →
    (((univ : Finset G).powerset.filter fun S : Finset G =>
      Maximal IsDistinctSumFreeSet (S : Set G) ∧
      (strict = true → ∀ ψ : G →+ ZMod 2, Function.Surjective ψ →
        ∀ s : G, s + s = 0 → S \ oddF ψ ≠ {0, s})).card : ℝ) ≤
      2 ^ ((1 / 4 + ε - (if strict then 1 / 200000 else 0)) * Fintype.card G) := by
  obtain ⟨δr, hδr, hrem⟩ := exists_removal (ε / 2) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n₀c, hcont⟩ := exists_containers (δ := δr / 2) (η := ε / 4 * Real.log 2)
    (by positivity) (by positivity)
  refine ⟨n₀c + ⌈6 / δr⌉₊ + 4 * 10 ^ 18, ?_⟩
  intro G _ _ _ hn h2 hR
  set n := Fintype.card G with hn_def
  set R := (univ.filter fun x : G => x + x = 0).card with hR_def
  have hR1 : 1 ≤ R := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, add_zero 0⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hn6 : 6 / δr ≤ n := by
    have := Nat.le_ceil (6 / δr)
    have : ((n₀c + ⌈6 / δr⌉₊ + 4 * 10 ^ 18 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) n₀c]
  obtain ⟨𝓕, hcard, htri, hcov⟩ := hcont G (by omega)
  have hschur : ∀ F ∈ 𝓕, ((schurPairs F).card : ℝ) ≤ δr * (n : ℝ) ^ 2 := by
    intro F hF
    have h1 : ((schurPairs F).card : ℝ) ≤ (dTriples F).card + 3 * n := by
      exact_mod_cast schurPairs_le F
    have h2 := htri F hF
    have h3 : (3 : ℝ) * n ≤ δr / 2 * n ^ 2 := by
      rw [div_le_iff₀ hδr] at hn6
      nlinarith
    linarith
  choose! Rf hRsub hRcard hRfree using fun F hF => hrem G F (hschur F hF)
  set A : Finset G → Finset G := fun F => F \ Rf F with hA
  have hlargeψ : ∀ F ∈ 𝓕, (4 / 9 : ℝ) * n < (A F).card →
      ∃ ψ : G →+ ZMod 2, ∀ a ∈ A F, ψ a = 1 := by
    intro F hF hlarge
    obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_zmod_of_large_sumFree (isTypeOneGroup_two h2)
      (show 2 = 3 * 0 + 2 by norm_num) (hRfree F hF) (by
        rw [Set.ncard_coe_finset]; norm_num; exact hlarge)
    refine ⟨ψ, fun a ha => ?_⟩
    have := hψ a ha
    simp only [mul_zero, zero_add, Finset.mem_Icc] at this
    have hv : (ψ a).val = 1 := by omega
    have : ψ a = ((ψ a).val : ZMod 2) := (ZMod.natCast_zmod_val (ψ a)).symm
    rw [this, hv, Nat.cast_one]
  choose! Ψ hΨ using hlargeψ
  set large : Finset G → Prop := fun F => (4 / 9 : ℝ) * n < (A F).card with hlarge
  set Bset : Finset G → Finset G := fun F => if large F then F \ oddF (Ψ F) else Rf F with hB
  set Dom : Finset G → Finset G → Finset G := fun F T =>
    (if large F then oddF (Ψ F) else A F).filter fun x => ¬ DistinctLinkLoop (T : Set G) x
    with hDom
  have hsurj (F : Finset G) (hF : F ∈ 𝓕) (hl : large F) : Function.Surjective (Ψ F) := by
    have hAne : (A F).Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < (A F).card := lt_of_le_of_lt (by positivity) hl
      exact_mod_cast this
    obtain ⟨a, ha⟩ := hAne
    intro z
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) z with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨a, hΨ F hF hl a ha⟩
  let admissible (F T : Finset G) := large F → strict = true → ¬∃ s : G, s + s = 0 ∧ T = {0, s}
  let fibers (F T : Finset G) := if admissible F T then misOn (linkG T) (Dom F T) else ∅
  -- the cover
  set 𝓜 := (univ : Finset G).powerset.filter fun S : Finset G =>
    Maximal IsDistinctSumFreeSet (↑S : Set G) ∧ (strict = true → ∀ ψ : G →+ ZMod 2,
      Function.Surjective ψ → ∀ s : G, s + s = 0 → S \ oddF ψ ≠ {0, s})
  have hcover : 𝓜 ⊆ 𝓕.biUnion fun F => (Bset F).powerset.biUnion fun T =>
      (fibers F T).image (T ∪ ·) := by
    intro S hS
    have hSmax : Maximal IsDistinctSumFreeSet (↑S : Set G) := (mem_filter.mp hS).2.1
    obtain ⟨F, hF, hSF⟩ := hcov S hSmax.prop
    refine mem_biUnion.mpr ⟨F, hF, mem_biUnion.mpr ⟨S ∩ Bset F, mem_powerset.mpr
      inter_subset_right, mem_image.mpr ⟨S \ Bset F, ?_, by
        rw [union_comm]; exact sdiff_union_inter S (Bset F)⟩⟩⟩
    set Bm := if large F then oddF (Ψ F) else A F with hBm
    have hBdsf : IsDistinctSumFreeSet (↑Bm : Set G) := by
      simp only [Bm]; split_ifs
      · exact (oddF_sumFree _).isDistinctSumFreeSet
      · exact (hRfree F hF).isDistinctSumFreeSet
    have hTdsf : IsDistinctSumFreeSet (↑(S ∩ Bset F) : Set G) :=
      dsf_mono hSmax.prop (by simp [coe_inter])
    have hdisj : Disjoint (↑Bm : Set G) ↑(S ∩ Bset F) := by
      rw [Finset.disjoint_coe, disjoint_left]
      intro x hxB hxT
      have hxT' := (mem_inter.mp hxT).2
      simp only [Bm, Bset] at hxB hxT'
      split_ifs at hxB hxT' with hl
      · exact (mem_sdiff.mp hxT').2 hxB
      · exact (mem_sdiff.mp hxB).2 hxT'
    have hIB : (↑(S \ Bset F) : Set G) ⊆ ↑Bm := by
      intro x hx
      rw [Finset.mem_coe, mem_sdiff] at hx
      simp only [Finset.mem_coe, Bm, Bset] at hx ⊢
      split_ifs at hx ⊢ with hl
      · by_contra hxo
        exact hx.2 (mem_sdiff.mpr ⟨hSF hx.1, hxo⟩)
      · exact mem_sdiff.mpr ⟨hSF hx.1, hx.2⟩
    have hmax' : Maximal IsDistinctSumFreeSet ((↑(S ∩ Bset F) : Set G) ∪ ↑(S \ Bset F)) := by
      rw [← coe_union, union_comm, sdiff_union_inter]; exact hSmax
    have h411 := maximal_isDistinctLinkIndep_of_maximal hBdsf hTdsf hdisj hIB hmax'
    have hadd : admissible F (S ∩ Bset F) := by
      rintro hl hstrict ⟨s, hs, heq⟩
      apply (mem_filter.mp hS).2.2 hstrict (Ψ F) (hsurj F hF hl) s hs
      rw [← heq, show Bset F = F \ oddF (Ψ F) by simp [Bset, hl]]
      ext x
      simp only [mem_sdiff, mem_inter]
      exact ⟨fun h => ⟨h.1, hSF h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    simpa only [fibers, ite_eq_left hadd] using mem_misOn_of_maximal h411
  let exponent : ℝ := (n : ℝ) / 4 - (if strict then 1 / 200000 else 0) * n
  -- per-term bound
  have hterm : ∀ F ∈ 𝓕, ∀ T ⊆ Bset F, ((fibers F T).card : ℝ) ≤
      2 ^ (((n : ℝ) / 4 - (if strict then 1 / 200000 else 0) * n)) := by
    intro F hF T hT
    by_cases ha : admissible F T
    swap
    · simp [fibers, ha, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [fibers, ite_eq_left ha]
    by_cases hl : large F
    · -- link graph bound
      have hBF : Bset F = F \ oddF (Ψ F) := by simp only [Bset]; rw [ite_eq_left hl]
      have hTker : ∀ t ∈ T, Ψ F t = 0 := by
        intro t ht
        have := (mem_sdiff.mp (hBF ▸ hT ht)).2
        exact zmod2_eq_zero_of_ne_one fun h => this (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hDomF : Dom F T = oddF (Ψ F) := by
        simp only [Dom]; rw [ite_eq_left hl]
        refine filter_true_of_mem fun x hx => ?_
        rintro ⟨u, hu, v, hv, -, -, -, h⟩
        have hx1 : Ψ F x = 1 := (mem_filter.mp hx).2
        rcases h with h | h | h
        · rw [← h, map_add, hTker u hu, hTker v hv] at hx1; exact absurd hx1 (by decide)
        · have := congrArg (Ψ F) h
          rw [map_add, hx1, hTker u hu, hTker v hv] at this; exact absurd this (by decide)
        · have := congrArg (Ψ F) h
          rw [map_add, hx1, hTker u hu, hTker v hv] at this; exact absurd this (by decide)
      have hodd := card_oddF_mul_two (hsurj F hF hl)
      have hm : 10 ^ 18 * (R + 1) ≤ (oddF (Ψ F)).card := by omega
      have hlink := card_misOn_link_le hTker (le_refl R) hm
      have hoddR : ((oddF (Ψ F)).card : ℝ) = n / 2 := by
        have : ((oddF (Ψ F)).card : ℝ) * 2 = n := by exact_mod_cast hodd
        linarith
      rw [hDomF]
      cases hs : strict with
      | false =>
        have h := hlink.1
        rw [hoddR] at h
        apply h.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        norm_num
        linarith
      | true =>
        have h := hlink.2 (ha hl hs)
        rw [hoddR] at h
        apply h.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        norm_num
        linarith
    · -- Moon–Moser
      have hDomle : (Dom F T).card ≤ (A F).card := by
        simp only [Dom]; rw [ite_eq_right hl]; exact card_filter_le _ _
      have hAle : ((A F).card : ℝ) ≤ 4 / 9 * n := not_lt.mp hl
      have hmm := MaximalIndependentSets.moon_moser (linkG T) (Dom F T)
      calc _ ≤ _ := hmm
        _ ≤ (3 : ℝ) ^ ((4 / 9 * (n : ℝ)) / 3) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : ((Dom F T).card : ℝ) ≤ (A F).card := by exact_mod_cast hDomle
            linarith
        _ ≤ 2 ^ (((n : ℝ) / 4 - (if strict then 1 / 200000 else 0) * n)) := by
            rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
            apply Real.exp_le_exp.mpr
            have hl3 := log_three_le
            have hl2 := Real.log_two_gt_d9
            have hu2 := Real.log_two_lt_d9
            cases strict <;> norm_num <;> nlinarith
  have hBcard : ∀ F ∈ 𝓕, ((Bset F).card : ℝ) ≤ ε / 2 * n := by
    intro F hF
    by_cases hl : large F
    · have : Bset F ⊆ Rf F := by
        simp only [Bset]; rw [ite_eq_left hl]
        intro x hx
        obtain ⟨hxF, hxo⟩ := mem_sdiff.mp hx
        by_contra hxR
        exact hxo (mem_filter.mpr ⟨mem_univ _, hΨ F hF hl x (mem_sdiff.mpr ⟨hxF, hxR⟩)⟩)
      exact (Nat.cast_le.mpr (card_le_card this)).trans (hRcard F hF)
    · simp only [Bset]; rw [ite_eq_right hl]; exact hRcard F hF
  -- total
  change (𝓜.card : ℝ) ≤ _
  calc (𝓜.card : ℝ)
      ≤ ((𝓕.biUnion fun F => (Bset F).powerset.biUnion fun T =>
          (fibers F T).image (T ∪ ·)).card : ℝ) := by
        exact_mod_cast card_le_card hcover
    _ ≤ ∑ F ∈ 𝓕, ∑ T ∈ (Bset F).powerset, ((fibers F T).card : ℝ) := by
        exact_mod_cast card_biUnion_le.trans (sum_le_sum fun F _ =>
          card_biUnion_le.trans (sum_le_sum fun T _ => card_image_le))
    _ ≤ ∑ F ∈ 𝓕, ∑ _T ∈ (Bset F).powerset, (2 : ℝ) ^ exponent :=
        sum_le_sum fun F hF => sum_le_sum fun T hT => hterm F hF T (mem_powerset.mp hT)
    _ = ∑ F ∈ 𝓕, (2 : ℝ) ^ (Bset F).card * 2 ^ exponent := by
        refine sum_congr rfl fun F _ => ?_
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ _F ∈ 𝓕, (2 : ℝ) ^ (ε / 2 * n) * 2 ^ exponent := by
        refine sum_le_sum fun F hF => mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hBcard F hF)
    _ = 𝓕.card * ((2 : ℝ) ^ (ε / 2 * n) * 2 ^ exponent) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (ε / 4 * n) * ((2 : ℝ) ^ (ε / 2 * n) * 2 ^ exponent) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine hcard.trans (le_of_eq ?_)
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf; rfl
    _ = (2 : ℝ) ^ (ε / 4 * n + ε / 2 * n + exponent) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    _ ≤ 2 ^ ((1 / 4 + ε - (if strict then 1 / 200000 else 0)) * n) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        dsimp only [exponent]
        nlinarith

end Assembly

private lemma zeroLink_no_both {G : Type*} [AddCommGroup G] {A I : Set G}
    (hI : IsDistinctLinkIndep ({0} : Set G) A I) {x : G} (hx : x ∈ I) (hne : x ≠ -x) :
    -x ∉ I := by
  intro hn
  have hx0 : x ≠ 0 := fun h => hne (by rw [h, neg_zero])
  exact hI.2.2 x hx (-x) hn ⟨hne, 0, rfl, hx0, neg_ne_zero.mpr hx0, Or.inl (add_neg_cancel x)⟩

private lemma mem_zeroLink_of_neg_notMem {G : Type*} [AddCommGroup G] {A I : Set G}
    (hI : Maximal (IsDistinctLinkIndep ({0} : Set G) A) I) {x : G} (hx : x ∈ A)
    (hn : -x ∉ I) : x ∈ I := by
  have noEdge {a b : G} (hb : b ∈ I) (ha : a = x) : ¬ DistinctLinkAdj ({0} : Set G) a b := by
    subst a
    rintro ⟨hne, s, rfl, -, -, h | h | h⟩
    · exact hn ((eq_neg_of_add_eq_zero_right h) ▸ hb)
    · exact hne (by simpa using h)
    · exact hne (by simpa using h.symm)
  apply hI.le_of_ge (y := insert x I) _ (Set.subset_insert x I) (Set.mem_insert x I)
  refine ⟨Set.insert_subset hx hI.prop.1, ?_, ?_⟩
  · rintro a ha ⟨s, rfl, t, rfl, hst, -⟩
    exact hst rfl
  · rintro a (rfl | ha) b (rfl | hb)
    · exact fun e => e.1 rfl
    · exact noEdge hb rfl
    · rintro ⟨hne, s, rfl, ha0, hx0, hab | hab | hab⟩
      · exact hn ((eq_neg_of_add_eq_zero_left hab) ▸ ha)
      · exact hne (by simpa using hab)
      · exact hne (by simpa using hab.symm)
    · exact hI.prop.2.2 a ha b hb

open Classical in
private lemma zeroLink_count_le {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (A : Finset G)
    (hsym : ∀ x ∈ A, -x ∈ A) :
    ({I : Set G | Maximal (IsDistinctLinkIndep ({0} : Set G) (A : Set G)) I}.ncard : ℝ) ≤
      (2 : ℝ) ^ (((A.card : ℝ) - (A.filter fun x => x = -x).card) / 2) := by
  classical
  let enumG := Fintype.ofFinite G
  let e := Fintype.equivFin G
  let R := A.filter fun x => e x < e (-x)
  let N := R.map (Equiv.neg G).toEmbedding
  let F := A.filter fun x => x = -x
  have hr {x : G} : x ∈ R ↔ x ∈ A ∧ e x < e (-x) := Finset.mem_filter
  have hn {x : G} : x ∈ N ↔ -x ∈ R := by simp [N]
  have hpart : (R ∪ N) ∪ F = A := by
    ext x
    simp only [Finset.mem_union, hn, hr, neg_neg, F, Finset.mem_filter]
    by_cases hx : x ∈ A
    · rcases lt_trichotomy (e x) (e (-x)) with h | h | h
      · exact ⟨fun _ => hx, fun _ => Or.inl (Or.inl ⟨hx, h⟩)⟩
      · exact ⟨fun _ => hx, fun _ => Or.inr ⟨hx, e.injective h⟩⟩
      · exact ⟨fun _ => hx, fun _ => Or.inl (Or.inr ⟨hsym x hx, h⟩)⟩
    · have hnx : -x ∉ A := fun h => hx (by simpa using hsym (-x) h)
      simp [hx, hnx]
  have hRN : Disjoint R N := Finset.disjoint_left.mpr fun x hx hnx =>
    (hr.mp hx).2.asymm (by simpa using (hr.mp (hn.mp hnx)).2)
  have hF : Disjoint (R ∪ N) F := by
    refine Finset.disjoint_left.mpr fun x hx hfx => ?_
    have he := (Finset.mem_filter.mp hfx).2
    rcases Finset.mem_union.mp hx with hrx | hnx
    · exact (hr.mp hrx).2.ne (congrArg e he)
    · exact (hr.mp (hn.mp hnx)).2.ne (congrArg e (by simpa using he.symm))
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hF, Finset.card_union_of_disjoint hRN,
    show N.card = R.card from Finset.card_map _] at hcard
  let M := {I : Set G | Maximal (IsDistinctLinkIndep ({0} : Set G) (A : Set G)) I}
  let code (I : M) : Set R := Subtype.val ⁻¹' I.1
  have inj : Function.Injective code := by
    intro I J h
    have rep {x : G} (hx : x ∈ R) : x ∈ I.val ↔ x ∈ J.val :=
      Set.ext_iff.mp h ⟨x, hx⟩
    have incl (I J : M) (eqrep : ∀ x ∈ R, x ∈ I.val ↔ x ∈ J.val) : I.val ⊆ J.val := by
      intro x hx
      have hxA := I.property.prop.1 hx
      by_cases hlt : e x < e (-x)
      · exact (eqrep x (hr.mpr ⟨hxA, hlt⟩)).mp hx
      by_contra hnot
      have hxneg : -x ∈ J.val := by
        by_contra H
        exact hnot (mem_zeroLink_of_neg_notMem J.property hxA H)
      have hne : x ≠ -x := fun he => hnot (he ▸ hxneg)
      have hgt := lt_of_le_of_ne (le_of_not_gt hlt) (fun H => hne (e.injective H.symm))
      have hnegR : -x ∈ R := hr.mpr ⟨hsym x hxA, by simpa using hgt⟩
      exact zeroLink_no_both I.property.prop hx hne ((eqrep _ hnegR).mpr hxneg)
    exact Subtype.ext (Set.Subset.antisymm (incl I J fun _ hx => rep hx)
      (incl J I fun _ hx => (rep hx).symm))
  have hc := Fintype.card_le_of_injective code inj
  have hM : M.ncard ≤ 2 ^ R.card := by
    rw [← Set.fintypeCard_eq_ncard]
    simpa using hc
  have harith : ((A.card : ℝ) - F.card) / 2 = R.card := by
    have he : (R.card : ℝ) + R.card + F.card = A.card := by exact_mod_cast hcard
    linarith
  change (M.ncard : ℝ) ≤ 2 ^ (((A.card : ℝ) - F.card) / 2)
  rw [harith, Real.rpow_natCast]
  exact_mod_cast hM

open Classical in
private lemma zeroSeed_count_le {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (A : Finset G)
    (hA : IsDistinctSumFreeSet (A : Set G)) (h0 : (0 : G) ∉ A) (hsym : ∀ x ∈ A, -x ∈ A) :
    ({S : Set G | Maximal IsDistinctSumFreeSet S ∧ S \ (A : Set G) = {0}}.ncard : ℝ) ≤
      (2 : ℝ) ^ (((A.card : ℝ) - (A.filter fun x => x = -x).card) / 2) := by
  classical
  let M := {S : Set G | Maximal IsDistinctSumFreeSet S ∧ S \ (A : Set G) = {0}}
  have recover {S : Set G} (h : S ∈ M) : {0} ∪ (S ∩ A) = S := by
    rw [← h.2]
    exact Set.sdiff_union_inter _ _
  have single : IsDistinctSumFreeSet ({0} : Set G) := by
    rintro x rfl y rfl hne
    exact (hne rfl).elim
  have hj : Set.MapsTo (· ∩ (A : Set G)) M
      {I : Set G | Maximal (IsDistinctLinkIndep ({0} : Set G) (A : Set G)) I} := by
    intro S hS
    apply maximal_isDistinctLinkIndep_of_maximal hA single (by simpa using h0)
      Set.inter_subset_right
    rw [recover hS]
    exact hS.1
  have hinj : Set.InjOn (· ∩ (A : Set G)) M := by
    intro S hS T hT heq
    exact (recover hS).symm.trans ((congrArg (({0} : Set G) ∪ ·) heq).trans (recover hT))
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ hj hinj)).trans (zeroLink_count_le A hsym)

section MainTerms

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
private noncomputable def seedFamily (ψ : G →+ ZMod 2) (s : G) : Finset (Finset G) :=
  univ.powerset.filter fun D : Finset G => Maximal IsDistinctSumFreeSet (D : Set G) ∧
    D \ oddF ψ = {0,s}

private theorem zero_family (ψ : G →+ ZMod 2) :
    ((seedFamily ψ 0).card : ℝ) ≤
      (2 : ℝ) ^ ((((oddF ψ).card : ℝ) - ((oddF ψ).filter fun x => x = -x).card) / 2) := by
  classical
  have h : ((seedFamily ψ 0).card : ℕ) ≤
      {S : Set G | Maximal IsDistinctSumFreeSet S ∧ S \ (oddF ψ : Set G) = {0}}.ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun S : Finset G => (S : Set G)) _ Finset.coe_injective.injOn
    intro D hD
    obtain ⟨hm, he⟩ := (mem_filter.mp hD).2
    exact ⟨hm, by rw [← coe_sdiff, he]; simp⟩
  apply (Nat.cast_le.mpr h).trans
  apply zeroSeed_count_le _ (oddF_sumFree ψ).isDistinctSumFreeSet
  · simp [oddF]
  · intro x hx
    simp only [oddF, mem_filter, mem_univ, true_and] at hx ⊢
    rw [map_neg, hx]; decide

private theorem pair_family (ψ : G →+ ZMod 2) (s : G) (hs : s + s = 0) (hψs : ψ s = 0) :
    ((seedFamily ψ s).card : ℝ) ≤ (2 : ℝ) ^ (((oddF ψ).card : ℝ) / 2) := by
  classical
  let T : Finset G := {0,s}
  let X := oddF ψ
  have hker (t) (ht : t ∈ T) : ψ t = 0 := by
    rcases mem_insert.mp ht with rfl | h
    · exact map_zero _
    · rw [mem_singleton.mp h]; exact hψs
  have hdisj : Disjoint (X : Set G) (T : Set G) := by
    intro U hX hT x hx
    have h1 := (mem_filter.mp (hX hx)).2
    rw [hker x (hT hx)] at h1
    exact (zero_ne_one h1).elim
  have recover {D : Finset G} (h : D ∈ seedFamily ψ s) : T ∪ (D ∩ X) = D := by
    rw [← show D \ X = T from (mem_filter.mp h).2.2]
    exact sdiff_union_inter D X
  have inj : Set.InjOn (· ∩ X) (seedFamily ψ s : Set (Finset G)) := by
    intro D hD E hE heq
    exact (recover hD).symm.trans ((congrArg (T ∪ ·) heq).trans (recover hE))
  have noLoop : (X.filter fun x => ¬ DistinctLinkLoop (T : Set G) x) = X := by
    refine filter_true_of_mem fun x hx h => ?_
    obtain ⟨u, hu, v, hv, -, -, -, h | h | h⟩ := h
    all_goals have h1 : ψ x = 1 := (mem_filter.mp hx).2
    · rw [← h, map_add, hker u hu, hker v hv] at h1; exact absurd h1 (by decide)
    · have he := congrArg ψ h
      rw [map_add, h1, hker u hu, hker v hv] at he; exact absurd he (by decide)
    · have he := congrArg ψ h
      rw [map_add, h1, hker u hu, hker v hv] at he; exact absurd he (by decide)
  have hcount : (seedFamily ψ s).card ≤ (misOn (linkG T) X).card := by
    apply card_le_card_of_injOn (· ∩ X) _ inj
    intro D hD
    have hm := (mem_filter.mp hD).2.1
    have hpair : IsDistinctSumFreeSet (T : Set G) := dsf_mono hm.prop (by
      rw [← show D \ X = T from (mem_filter.mp hD).2.2]
      exact_mod_cast (sdiff_subset : D \ X ⊆ D))
    have hmax : Maximal IsDistinctSumFreeSet ((T : Set G) ∪ ↑(D ∩ X)) := by
      rw [← coe_union, recover hD]; exact hm
    have hInd := maximal_isDistinctLinkIndep_of_maximal (oddF_sumFree ψ).isDistinctSumFreeSet
      hpair hdisj (by exact_mod_cast (inter_subset_right : D ∩ X ⊆ X)) hmax
    have hm' : D ∩ X ∈ misOn (linkG T) (X.filter fun x => ¬ DistinctLinkLoop (T : Set G) x) :=
      mem_misOn_of_maximal hInd
    rwa [noLoop] at hm'
  exact (Nat.cast_le.mpr hcount).trans (real_le_of_sq_le (sq_card_misOn_of_subset_pair hs hψs
    (fun t ht => by simpa [T] using ht)))

end MainTerms
section Total

open Classical in
private theorem count_from_parities {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype ι] (χ : ι → G →+ ZMod 2) (onto : ∀ i, Function.Surjective (χ i))
    (cover : ∀ ψ : G →+ ZMod 2, Function.Surjective ψ → ∃ i, χ i = ψ) (E : ℝ)
    (bad : (((univ : Finset G).powerset.filter fun S : Finset G =>
      Maximal IsDistinctSumFreeSet (S : Set G) ∧ (true = true → ∀ ψ : G →+ ZMod 2,
        Function.Surjective ψ → ∀ s : G, s + s = 0 → S \ oddF ψ ≠ {0, s})).card : ℝ) ≤ E) :
    (maxDistinctSumFreeCount G : ℝ) ≤ E + ∑ i,
      ((((univ.filter fun s : G => s + s = 0 ∧ χ i s = 0).card : ℝ) - 1) *
        2 ^ ((Fintype.card G : ℝ) / 4) +
        2 ^ ((Fintype.card G : ℝ) / 4 -
          ((univ.filter fun x : G => x + x = 0 ∧ χ i x = 1).card : ℝ) / 2)) := by
  classical
  let M := (univ : Finset G).powerset.filter fun S : Finset G =>
    Maximal IsDistinctSumFreeSet (S : Set G)
  let B := M.filter fun S => ∀ ψ : G →+ ZMod 2, Function.Surjective ψ →
    ∀ s : G, s + s = 0 → S \ oddF ψ ≠ {0, s}
  have hb : (B.card : ℝ) ≤ E := by simpa [B, M, filter_filter] using bad
  let Z (i : ι) := univ.filter fun s : G => s + s = 0 ∧ χ i s = 0
  let fam i := (Z i).biUnion (seedFamily (χ i))
  have hcov : M ⊆ B ∪ univ.biUnion fam := by
    intro S hS
    by_cases h : S ∈ B
    · exact mem_union_left _ h
    · have hh : ¬∀ ψ : G →+ ZMod 2, Function.Surjective ψ →
          ∀ s : G, s + s = 0 → S \ oddF ψ ≠ {0, s} := fun k => h (mem_filter.mpr ⟨hS, k⟩)
      push Not at hh
      obtain ⟨ψ, hψ, s, hs, he⟩ := hh
      obtain ⟨i, rfl⟩ := cover ψ hψ
      have hsT : s ∈ S \ oddF (χ i) := he ▸ mem_insert_of_mem (mem_singleton_self s)
      have hev : χ i s = 0 := zmod2_eq_zero_of_ne_one fun h =>
        (mem_sdiff.mp hsT).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr
        ⟨s, mem_filter.mpr ⟨mem_univ _, hs, hev⟩, ?_⟩⟩)
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (mem_filter.mp hS).2, he⟩
  rw [maxDSF_eq_card]
  calc (M.card : ℝ) ≤ B.card + ∑ i, ((fam i).card : ℝ) := by
         exact_mod_cast (card_le_card hcov).trans ((card_union_le _ _).trans
           (Nat.add_le_add_left card_biUnion_le _))
    _ ≤ _ := by
      refine add_le_add hb (sum_le_sum fun i _ => ?_)
      let X := oddF (χ i)
      have h0 : (0 : G) ∈ Z i := mem_filter.mpr ⟨mem_univ _, add_zero _, map_zero _⟩
      have hcard : (X.card : ℝ) / 2 = (Fintype.card G : ℝ) / 4 := by
        have eq : (X.card : ℝ) * 2 = Fintype.card G := by exact_mod_cast card_oddF_mul_two (onto i)
        linarith
      have hfix : (X.filter fun x => x = -x) = univ.filter fun x : G => x + x = 0 ∧ χ i x = 1 := by
        ext x
        simp [X, oddF, eq_neg_iff_add_eq_zero, and_comm]
      calc ((fam i).card : ℝ) ≤ ∑ s ∈ Z i, ((seedFamily (χ i) s).card : ℝ) := by
             exact_mod_cast (card_biUnion_le (s := Z i) (t := seedFamily (χ i)))
        _ = (∑ s ∈ (Z i).erase 0, ((seedFamily (χ i) s).card : ℝ)) +
              ((seedFamily (χ i) 0).card : ℝ) := (sum_erase_add _ _ h0).symm
        _ ≤ (∑ _s ∈ (Z i).erase 0, (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4)) + _ := by
          apply add_le_add _ (zero_family (χ i))
          apply sum_le_sum
          intro s hs
          obtain ⟨hs2, hsψ⟩ := (mem_filter.mp (mem_erase.mp hs).2).2
          rw [← hcard]
          exact pair_family (χ i) s hs2 hsψ
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem h0, Nat.cast_sub (card_pos.mpr ⟨_, h0⟩),
            Nat.cast_one, ← hfix, ← hcard]
          congr 2
          ring

end Total
open Classical in
/-- In a sufficiently large even-order abelian group with at most one solution of `2x = 0`
per `4 · 10¹⁸` elements, the exponential upper bound can be refined by summing the
contributions of the surjective parities. -/
private theorem upper_bound_with_parities :
    ∃ n₀ : ℕ, ∀ (G : Type) [AddCommGroup G]
    [Fintype G] [DecidableEq G], n₀ ≤ Fintype.card G → 2 ∣ Fintype.card G →
    4 * 10 ^ 18 * (univ.filter fun x : G => x + x = 0).card ≤ Fintype.card G →
    ∀ (ι : Type) [Fintype ι] (χ : ι → G →+ ZMod 2), (∀ i, Function.Surjective (χ i)) →
      (∀ ψ : G →+ ZMod 2, Function.Surjective ψ → ∃ i, χ i = ψ) →
      (maxDistinctSumFreeCount G : ℝ) ≤ 2 ^ ((1 / 4 - 1 / 400000 : ℝ) * Fintype.card G) +
        ∑ i, ((((univ.filter fun s : G => s + s = 0 ∧ χ i s = 0).card : ℝ) - 1) *
          2 ^ ((Fintype.card G : ℝ) / 4) + 2 ^ ((Fintype.card G : ℝ) / 4 -
            ((univ.filter fun x : G => x + x = 0 ∧ χ i x = 1).card : ℝ) / 2)) := by
  obtain ⟨N, hN⟩ := count_filtered (show (0 : ℝ) < 1 / 400000 by norm_num) true
  refine ⟨N, fun G _ _ _ hn he ht ι _ χ hsurj hcov => ?_⟩
  apply count_from_parities χ hsurj hcov
  convert hN G hn he ht using 1; norm_num

open Classical in
/-- **Upper bound** for groups of even order with few elements of order two. -/
public theorem upper_bound {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ (G : Type*) [AddCommGroup G]
    [Fintype G] [DecidableEq G], n₀ ≤ Fintype.card G → 2 ∣ Fintype.card G →
    4 * 10 ^ 18 * (univ.filter fun x : G => x + x = 0).card ≤ Fintype.card G →
    (maxDistinctSumFreeCount G : ℝ) ≤ 2 ^ ((1 / 4 + ε) * Fintype.card G) := by
  obtain ⟨N, hN⟩ := count_filtered hε false
  refine ⟨N, fun G _ _ _ hn he ht => ?_⟩
  rw [maxDSF_eq_card]
  simpa using hN G hn he ht

end MetaMathlibExt.MaximalDistinctSumFreeEvenOrder

namespace MetaMathlibExt

open Finset
open scoped AddSubgroup

private lemma sharp_weight_algebra {r a : ℕ} (hr : 1 ≤ r) (ha : a ≤ r) (U V : ℝ) :
    ((2 ^ a - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * U) +
      ((2 ^ r - 2 ^ a : ℕ) : ℝ) * (((2 : ℝ) ^ (r-1) - 1) * U + V) =
      ((2 : ℝ) ^ (2 * r - 1) + 2 ^ (r + a - 1) - 2 ^ (r + 1) + 2 ^ a) * U +
        ((2 : ℝ) ^ r - 2 ^ a) * V := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
    Nat.cast_sub (Nat.pow_le_pow_right (by decide) ha)]
  simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.succ_sub_one,
    show 2 * (k + 1) - 1 = k + k + 1 by omega, show k + 1 + a - 1 = k + a by omega,
    pow_succ, pow_add]
  push_cast
  ring

open Classical in
private lemma sum_index_two_weights (r₁ r₂ : ℕ) (hr : 1 ≤ r₁ + r₂) (α : Fin r₁ → ℕ)
    (hα : ∀ i, 2 ≤ α i) (U : ℝ) (f : ℕ → ℝ) (hf : f (2 ^ (r₁ + r₂)) = U) :
    let P := ((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2)
    let r := r₁ + r₂
    ∑ᶠ H : {H : AddSubgroup P | H.index = 2},
      (((Nat.card (H.1[2]) : ℝ) - 1) * U +
        f (Nat.card (H.1[2]))) =
      ((2 : ℝ) ^ (2 * r - 1) + 2 ^ (r + r₁ - 1) - 2 ^ (r + 1) + 2 ^ r₁) * U +
        ((2 : ℝ) ^ r - 2 ^ r₁) * f (2 ^ (r - 1)) := by
  classical
  intro P r
  let I := {H : AddSubgroup P | H.index = 2}
  let hi := {H : AddSubgroup P | H.index = 2 ∧ AddGroup.rank H = r}
  let lo := {H : AddSubgroup P | H.index = 2 ∧ AddGroup.rank H = r - 1}
  have hpr (i : Fin r₁) : 2 ∣ 2 ^ α i := dvd_pow_self 2 (by have := hα i; omega)
  have hc : Nat.card (P[2]) = 2 ^ r := by
    dsimp only [P, r]
    rw [card_twoTorsion_prod, card_twoTorsion_pi, card_twoTorsion_pi]
    simp only [card_twoTorsion_zmod _ (hpr _), card_twoTorsion_zmod 2 dvd_rfl, prod_const,
      card_univ, Fintype.card_fin, pow_add]
  let k := (∑ i, α i) + r₂
  have hPcard : Nat.card P = 2 ^ k := by
    dsimp only [P, k]
    rw [Nat.card_prod, Nat.card_pi, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
    simp only [Nat.card_zmod, prod_pow_eq_pow_sum]
  have hP : ∃ m : ℕ, ∀ x : P, (2 ^ m : ℕ) • x = 0 :=
    ⟨k, fun x => hPcard ▸ card_nsmul_eq_zero' (x := x)⟩
  have ht (H : AddSubgroup P) : 2 ^ AddGroup.rank H = Nat.card (H[2]) :=
    pow_rank_eq_card_twoTorsion H
      ⟨k, fun x => Subtype.ext (hPcard ▸ card_nsmul_eq_zero' (x := x.val))⟩
  have split_rank (H : I) : AddGroup.rank H.1 = r ∨ AddGroup.rank H.1 = r-1 := by
    obtain ⟨hy, hn⟩ := index_two_rank_of_twoTorsion hP hr hc H.val H.property
    exact (Classical.em (P[2] ≤ H.val)).imp hy hn
  let weight (H : AddSubgroup P) : ℝ := ((Nat.card (H[2]) : ℝ) - 1) * U +
    f (Nat.card (H[2]))
  let finSub : Finite (AddSubgroup P) := Finite.of_injective _ SetLike.coe_injective
  let enumSub := Fintype.ofFinite (AddSubgroup P)
  let finI := Fintype.ofFinite I
  have decomp : I = hi ∪ lo := by
    ext H
    exact ⟨fun h => (split_rank ⟨H, h⟩).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  have disj : Disjoint hi lo := by
    apply Set.disjoint_left.mpr
    rintro H ⟨_, hh⟩ ⟨_, hl⟩
    dsimp only [r] at hh hl
    omega
  have hhi (H : AddSubgroup P) (h : H ∈ hi) : weight H = (2 : ℝ)^r * U := by
    simp only [weight, ← ht H, show AddGroup.rank H = r from h.2, Nat.cast_pow, Nat.cast_ofNat]
    rw [show f (2^r) = U from hf]
    ring
  have hlo (H : AddSubgroup P) (h : H ∈ lo) :
      weight H = ((2 : ℝ)^(r-1) - 1) * U + f (2 ^ (r-1)) := by
    simp only [weight, ← ht H, show AddGroup.rank H = r-1 from h.2, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨countHi, countLo⟩ := ncard_index_two_addSubgroup_rank r₁ r₂ hr α hα
  change hi.ncard = 2^r₁ - 1 at countHi
  change lo.ncard = 2^r - 2^r₁ at countLo
  change ∑ᶠ H : I, weight H.val = _
  rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_subtype I.toFinset (fun x => Set.mem_toFinset) weight]
  have split : I.toFinset = hi.toFinset ∪ lo.toFinset := by
    ext H
    simp only [Set.mem_toFinset, Finset.mem_union]
    exact Set.ext_iff.mp decomp H
  rw [split, sum_union (by simpa using disj)]
  rw [sum_congr rfl (fun H h => hhi H (Set.mem_toFinset.mp h)),
    sum_congr rfl (fun H h => hlo H (Set.mem_toFinset.mp h))]
  simp only [sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', countHi, countLo]
  exact sharp_weight_algebra (a := r₁) hr (Nat.le_add_right r₁ r₂) U _

private lemma parity_family {P K : Type*} [AddCommGroup P] [Finite P] [AddCommGroup K]
    [Fintype K] (hK : Odd (Fintype.card K)) :
    ∃ χ : {H : AddSubgroup P | H.index = 2} → (P × K →+ ZMod 2),
      (∀ i, Function.Surjective (χ i)) ∧
      (∀ i x, χ i x = 0 ↔ x.1 ∈ i.val) ∧
      ∀ ψ : P × K →+ ZMod 2, Function.Surjective ψ → ∃ i, χ i = ψ := by
  classical
  let enumP := Fintype.ofFinite P
  let I := {H : AddSubgroup P | H.index = 2}
  have q (H : I) : ∃ ψ : P →+ ZMod 2, Function.Surjective ψ ∧ ∀ x, ψ x = 0 ↔ x ∈ H.val := by
    have hc : Nat.card (P ⧸ H.val) = 2 := H.property
    let factTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let cyclic := isAddCyclic_of_prime_card hc
    let e : (P ⧸ H.val) ≃+ ZMod 2 := addEquivOfAddCyclicCardEq (hc.trans (Nat.card_zmod 2).symm)
    refine ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' H.val),
      e.surjective.comp (QuotientAddGroup.mk'_surjective _), fun x => ?_⟩
    change e (QuotientAddGroup.mk x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    exact QuotientAddGroup.eq_zero_iff _
  choose f hf hmem using q
  let χ (H : I) := (f H).comp (AddMonoidHom.fst P K)
  have hχ (H : I) (x : P × K) : χ H x = 0 ↔ x.1 ∈ H.val := hmem H x.1
  refine ⟨χ, fun H => (hf H).comp (fun p => ⟨(p,0), rfl⟩), hχ, fun ψ hψ => ?_⟩
  let φ := ψ.comp (AddMonoidHom.inl P K)
  have killK (k : K) : ψ (0,k) = 0 := by
    have h : Fintype.card K • ψ (0,k) = 0 := by
      rw [← map_nsmul]
      simp only [Prod.smul_mk, smul_zero, card_nsmul_eq_zero]
      exact map_zero ψ
    obtain ⟨m, hm⟩ := hK
    rw [hm, add_nsmul, mul_comm 2 m, mul_nsmul, ZModModule.char_nsmul_eq_zero 2] at h
    simpa using h
  have proj (x : P × K) : ψ x = φ x.1 := by
    calc ψ x = ψ ((x.1, 0) + (0, x.2)) := congrArg ψ (by simp)
      _ = φ x.1 := by rw [map_add, killK, add_zero]; rfl
  have hφ : Function.Surjective φ := fun z => by
    obtain ⟨x, hx⟩ := hψ z
    exact ⟨x.1, (proj x).symm.trans hx⟩
  let H : I := ⟨φ.ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
    |>.trans (Nat.card_zmod 2)⟩
  refine ⟨H, AddMonoidHom.ext fun x => ?_⟩
  have he : χ H x = 0 ↔ ψ x = 0 := (hχ H x).trans (by rw [proj x]; rfl)
  have uniq : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact uniq _ _ he

open Classical in
private lemma parity_kernel_card {P K : Type*} [AddCommGroup P] [Fintype P] [AddCommGroup K]
    [Fintype K] [DecidableEq P] [DecidableEq K] (hK : Odd (Fintype.card K))
    (H : AddSubgroup P) (χ : P × K →+ ZMod 2)
    (hχ : ∀ x, χ x = 0 ↔ x.1 ∈ H) :
    (univ.filter fun s : P × K => s + s = 0 ∧ χ s = 0).card = Nat.card (H[2]) := by
  classical
  let Z := univ.filter fun s : P × K => s + s = 0 ∧ χ s = 0
  have memZ (x : P × K) : x ∈ Z ↔ x + x = 0 ∧ x.1 ∈ H := by simp [Z, hχ]
  have oddZero {k : K} (h : k + k = 0) : k = 0 := by
    have h1 : addOrderOf k ∣ 2 :=
      addOrderOf_dvd_of_nsmul_eq_zero (by simpa only [two_nsmul] using h)
    have hd := Nat.dvd_gcd h1 (addOrderOf_dvd_card (x := k))
    have hg : Nat.gcd 2 (Fintype.card K) = 1 := Nat.coprime_two_left.mpr hK
    rwa [hg, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hd
  let e : Z ≃ H[2] := {
    toFun := fun x => ⟨⟨x.1.1, ((memZ _).mp x.2).2⟩, (AddSubgroup.torsionBy.nsmul_iff
      (n := 2)).2 (Subtype.ext (by
        change 2 • x.1.1 = 0
        rw [two_nsmul]; exact congrArg Prod.fst ((memZ _).mp x.2).1))⟩
    invFun := fun z => ⟨(z.1.1, 0), (memZ _).mpr ⟨Prod.ext (by
      change z.1.1 + z.1.1 = 0
      rw [← two_nsmul]
      exact congrArg Subtype.val ((AddSubgroup.torsionBy.nsmul_iff (n := 2)).1 z.2))
      (add_zero _), z.1.2⟩⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl
      (oddZero (congrArg Prod.snd ((memZ _).mp x.2).1)).symm)
    right_inv := fun _ => rfl }
  change Z.card = _
  exact (show Z.card = Nat.card Z by simp [Nat.card_eq_fintype_card]).trans (Nat.card_congr e)

private lemma maxDistinct_count_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : maxDistinctSumFreeCount A = maxDistinctSumFreeCount B := by
  let f := e.toEquiv.toOrderIsoSet
  have hp (S : Set A) : IsDistinctSumFreeSet (f S) ↔ IsDistinctSumFreeSet S := by
    change IsDistinctSumFreeSet (e '' S) ↔ _
    constructor
    · intro h x hx y hy hxy hz1 hz2 hsum
      apply h (e x) ⟨x, hx, rfl⟩ (e y) ⟨y, hy, rfl⟩ (e.injective.ne hxy)
      · rw [← map_add]; exact e.injective.ne hz1
      · rw [← map_add]; exact e.injective.ne hz2
      · exact ⟨x + y, hsum, map_add _ _ _⟩
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy hz1 hz2 ⟨z, hz, hsum⟩
      rw [← map_add] at hz1 hz2 hsum
      exact h x hx y hy (fun he => hxy (congrArg _ he)) (fun he => hz1 (congrArg _ he))
        (fun he => hz2 (congrArg _ he)) (e.injective hsum ▸ hz)
  apply Set.ncard_congr'
  refine f.toEquiv.subtypeEquiv (fun S => ?_)
  change Maximal IsDistinctSumFreeSet S ↔ Maximal IsDistinctSumFreeSet (f S)
  constructor
  · intro h
    refine ⟨(hp _).mpr h.prop, fun T ht hST => ?_⟩
    obtain ⟨U, rfl⟩ := f.surjective T
    exact f.monotone (h.le_of_ge ((hp U).mp ht) (f.le_iff_le.mp hST))
  · intro h
    exact ⟨(hp _).mp h.prop, fun T ht hST => f.le_iff_le.mp (h.le_of_ge ((hp T).mpr ht)
      (f.monotone hST))⟩

private lemma rpow_error {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (n : ℕ) (R : ℝ), N ≤ n →
    (4000000 : ℝ) * R ≤ n → (2 : ℝ)^((1 / 4 - 1 / 400000 : ℝ) * n) ≤
      η * 2^((n : ℝ) / 4 - R / 4) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-1000000 * Real.logb 2 η)
  refine ⟨N, fun n R hn hR => ?_⟩
  conv_rhs => lhs; rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hη]
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have h := Nat.cast_le (α := ℝ).mpr hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

set_option maxHeartbeats 1200000 in
-- The dependent cyclic product and its two parenthesizations require additional elaboration.
/-- **Sharp upper bound on maximal distinct sum-free sets.** Write $f^*_{\max}(G)$ for the number
of maximal distinct sum-free subsets of an abelian group $G$. There is a natural number $C$ such
that for every real $\eta > 0$ there is $n_0$ with the following property. Let $r_1, r_2 \ge 0$
with $r = r_1 + r_2 \ge 1$, let $\alpha_1, \dots, \alpha_{r_1} \ge 2$, let $K$ be a finite
abelian group of odd order, and let
$G = \mathbb{Z}_{2^{\alpha_1}} \oplus \dots \oplus \mathbb{Z}_{2^{\alpha_{r_1}}} \oplus
\mathbb{Z}_2^{r_2} \oplus K$ have order $n$. If $n \ge n_0$ and $n / 2^r \ge C$, then
$$f^*_{\max}(G) \le (2^{2r-1} + 2^{r+r_1-1} - 2^{r+1} + 2^{r_1})\, 2^{n/4} +
(2^r - 2^{r_1} + \eta)\, 2^{n/4 - 2^{r-2}}.$$

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Theorem 5 (`integers-2026-A97-thm-5`). -/
public theorem maxDistinctSumFreeCount_le_sharp :
    ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ (r₁ r₂ : ℕ) (α : Fin r₁ → ℕ) (K : Type)
      [AddCommGroup K] [Fintype K], 1 ≤ r₁ + r₂ → (∀ i, 2 ≤ α i) → Odd (Fintype.card K) →
      n₀ ≤ Fintype.card (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) →
      (C : ℝ) ≤ (Fintype.card (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) /
        2 ^ (r₁ + r₂) →
      (maxDistinctSumFreeCount
          (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) ≤
        ((2 : ℝ) ^ (2 * (r₁ + r₂) - 1) + 2 ^ (r₁ + r₂ + r₁ - 1) - 2 ^ (r₁ + r₂ + 1) + 2 ^ r₁) *
            (2 : ℝ) ^ ((Fintype.card
              (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) / 4) +
          ((2 : ℝ) ^ (r₁ + r₂) - 2 ^ r₁ + η) *
            (2 : ℝ) ^ ((Fintype.card
              (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) / 4 -
                (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2)) := by
  refine ⟨4 * 10^18, fun η hη => ?_⟩
  obtain ⟨N₁, hh⟩ := MaximalDistinctSumFreeEvenOrder.upper_bound_with_parities
  obtain ⟨N₂, hNerr⟩ := rpow_error hη
  let N := max N₁ N₂
  refine ⟨N, fun r₁ r₂ α K _ _ hr hα hK hn hC => ?_⟩
  classical
  let r := r₁ + r₂
  let A := (i : Fin r₁) → ZMod (2 ^ α i)
  let B := Fin r₂ → ZMod 2
  let P := A × B
  let G := P × K
  let n := Fintype.card G
  let R := (2 : ℕ) ^ r
  let I := {H : AddSubgroup P | H.index = 2}
  let finiteSub : Finite (AddSubgroup P) := Finite.of_injective _ SetLike.coe_injective
  let enumI := Fintype.ofFinite I
  have hc : Nat.card (P[2]) = R := by
    change Nat.card ((A × B)[2]) = 2 ^ (r₁ + r₂)
    have hpr (i : Fin r₁) : 2 ∣ 2 ^ α i := dvd_pow_self 2 (by have := hα i; omega)
    rw [card_twoTorsion_prod, card_twoTorsion_pi, card_twoTorsion_pi]
    simp only [card_twoTorsion_zmod _ (hpr _), card_twoTorsion_zmod 2 dvd_rfl, prod_const,
      card_univ, Fintype.card_fin, pow_add]
  obtain ⟨χ, onto, mem, cover⟩ := parity_family (P := P) hK
  let e : G ≃+ A × B × K := AddEquiv.prodAssoc
  have hncard : Fintype.card (A × B × K) = n := (Fintype.card_congr e.toEquiv).symm
  have hcnt : maxDistinctSumFreeCount (A × B × K) = maxDistinctSumFreeCount G :=
    (maxDistinct_count_congr e).symm
  change N ≤ Fintype.card (A × B × K) at hn
  change (_ : ℝ) ≤ (Fintype.card (A × B × K) : ℝ) / 2 ^ r at hC
  rw [hncard] at hn hC
  have hRpos : 0 < R := pow_pos (by decide) _
  have hCe : (4 * 10^18 : ℝ) * R ≤ n := by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 ^ r by positivity)).mp hC
    norm_num [R] at this ⊢
    exact this
  have hCeN : 4 * 10^18 * R ≤ n := by exact_mod_cast hCe
  have hzero : (univ.filter fun x : G => x + x = 0).card = R := by
    have h := parity_kernel_card hK (⊤ : AddSubgroup P) (0 : G →+ ZMod 2) (fun x => by simp)
    have et : (⊤ : AddSubgroup P)[2] ≃ P[2] := {
      toFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
      invFun := fun z => ⟨⟨z.1, trivial⟩, Subtype.ext z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    simpa only [AddMonoidHom.zero_apply, and_true] using h.trans ((Nat.card_congr et).trans hc)
  have heven : 2 ∣ n := by
    let k := (∑ i, α i) + r₂
    have hk : 0 < k := by
      by_cases h : 0 < r₂
      · dsimp [k]; omega
      · have h₁ : 0 < r₁ := by omega
        let i : Fin r₁ := ⟨0,h₁⟩
        have hi := Finset.single_le_sum (s := univ) (fun j _ => Nat.zero_le (α j)) (mem_univ i)
        have := hα i
        dsimp [k]; omega
    have hcardP : Nat.card P = 2 ^ k := by
      change Nat.card (A × B) = _
      rw [Nat.card_prod, Nat.card_pi, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      simp only [Nat.card_zmod, prod_pow_eq_pow_sum, k, pow_add]
    change 2 ∣ Fintype.card (P × K)
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hcardP]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _
  have estimate := hh G (le_trans (le_max_left _ _) hn) heven (hzero ▸ hCeN) I χ onto cover
  let U := (2 : ℝ) ^ ((n : ℝ) / 4)
  let V := (2 : ℝ) ^ ((n : ℝ) / 4 - (R : ℝ) / 4)
  have exp_eq : (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2) = (R : ℝ) / 4 := by
    rw [Real.rpow_sub (by norm_num), ← Nat.cast_add, Real.rpow_natCast]
    norm_num [R,r]
  have oddCount (H : I) :
      (univ.filter fun x : G => x + x = 0 ∧ χ H x = 1).card + Nat.card (H.val[2]) = R := by
    rw [← (parity_kernel_card hK H.val (χ H) (mem H)), ← hzero, ← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and]
      have h01 : χ H x = 0 ∨ χ H x = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
      tauto
    · refine disjoint_left.mpr fun x h₁ h₀ => ?_
      exact one_ne_zero (((mem_filter.mp h₁).2.2).symm.trans (mem_filter.mp h₀).2.2)
  let f (t : ℕ) : ℝ := 2 ^ ((n : ℝ) / 4 - ((R : ℝ) - t) / 2)
  have hf : f (2^r) = U := by simp [f, R, U]
  have hlow : f (2^(r-1)) = V := by
    have hd : (2 : ℝ)^r = 2^(r-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hr]
    simp only [f, V, R, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    linarith
  have hsum := sum_index_two_weights r₁ r₂ hr α hα U f hf
  change (∑ᶠ H : I, (((Nat.card (H.val[2]) : ℝ) - 1) * U + f (Nat.card (H.val[2]))))
      = _ at hsum
  rw [finsum_eq_sum_of_fintype, hlow] at hsum
  let evenCount (H : I) := (univ.filter fun x : G => x + x = 0 ∧ χ H x = 0).card
  let otherCount (H : I) := (univ.filter fun x : G => x + x = 0 ∧ χ H x = 1).card
  let weight (H : I) : ℝ := ((evenCount H : ℝ) - 1) * U +
    2 ^ ((n : ℝ) / 4 - (otherCount H : ℝ) / 2)
  change (maxDistinctSumFreeCount G : ℝ) ≤ _ + ∑ H : I, weight H at estimate
  have eqsum : ∑ H : I, weight H = ∑ H : I, (((Nat.card (H.val[2]) : ℝ) - 1) * U +
      f (Nat.card (H.val[2]))) := by
    apply Finset.sum_congr rfl
    intro H _
    have he : evenCount H = Nat.card (H.val[2]) := parity_kernel_card hK H.val (χ H) (mem H)
    have ho : (otherCount H : ℝ) + Nat.card (H.val[2]) = R := by exact_mod_cast oddCount H
    simp only [weight, he]
    congr 1
    dsimp only [f]
    congr 1
    linarith
  rw [eqsum, hsum] at estimate
  have hErr := hNerr n (R : ℝ) (le_trans (le_max_right _ _) hn) (by linarith)
  change (maxDistinctSumFreeCount (A × B × K) : ℝ) ≤ _
  rw [hcnt]
  change _ ≤ _ * 2 ^ ((Fintype.card (A × B × K) : ℝ) / 4) + _ *
    (2 : ℝ) ^ ((Fintype.card (A × B × K) : ℝ) / 4 - _)
  rw [hncard, exp_eq]
  change _ ≤ _ * U + ((2 : ℝ)^r - 2^r₁ + η) * V
  change _ ≤ η * V at hErr
  linarith

end MetaMathlibExt

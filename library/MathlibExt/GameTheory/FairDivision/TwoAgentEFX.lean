/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
import MathlibExt.GameTheory.FairDivision.PositiveGoods
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Complete EFX allocations for two additive agents by sorted greedy cut and choose

Two agents `0` and `1` have additive nonnegative valuations `v : Fin 2 → γ → ℝ` on an
arbitrary finite type of goods `γ` (possibly empty, values possibly zero). The result is a
complete allocation `γ → Fin 2` that is `IsEFX`, the convention that tests removal of every
good, zero-valued goods included.

The technique has two stages.

* **Sorted greedy cut.** List the goods in nonincreasing order of `v 0`. Give each good to a
  bundle whose `v 0` value over the goods already placed is smallest; ties may go either way.
  `IsSortedGreedyCut` describes exactly the legal runs. `IsSortedGreedyCut.isEFX_cutter` shows
  that every legal run yields a partition that is EFX for two copies of agent `0`, and
  `exists_isSortedGreedyCut_of_antitone` shows that every sorted order admits a legal run.
* **Choose.** Agent `1` takes a bundle it values most (ties either way), and agent `0` receives
  the other (`cutChooseAlloc`). `IsSortedGreedyCut.isEFX_cutChooseAlloc` shows that the outcome
  of every legal run is EFX, and `exists_sortedGreedyCut_isEFX` builds a sorted order, a run
  and a choice explicitly.

## Source and scope

Plaut and Roughgarden, *Almost Envy-Freeness with General Valuations* (arXiv:1707.04769v3),
Appendix B, give this construction. Algorithm 4 allocates goods in descending order to an
unenvied player; Theorem B.1 proves EFX for additive valuations with identical rankings. The
closing paragraph applies Algorithm 4 to two copies of the cutter, then lets the other player
choose. For those two copies, an unenvied bundle is one of minimum value to the cutter, and no
strict envy cycle can occur. The two actual agents need not rank goods alike.

This file proves correctness and existence for that two-agent additive construction. It does
not formalize the running-time bound in Theorem B.1, the appendix's extension to a fixed order
of marginal values, or the general monotone-valuation result in §4, Theorem 4.3.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {m : ℕ}

/-- A legal run of the sorted greedy cut performed by agent `0`. The bijection `order` lists
all goods with nonincreasing `v 0`, and `side` records the bundle that received each good.
When good `order k` arrives, the `v 0` value of the goods placed earlier in its bundle is at
most that of the goods placed earlier in every bundle, so a tie may be broken either way. -/
def IsSortedGreedyCut (v : Fin 2 → γ → ℝ) (order : Fin m ≃ γ) (side : γ → Fin 2) : Prop :=
  Antitone (fun k => v 0 (order k)) ∧
    ∀ k : Fin m, ∀ b : Fin 2,
      bundleValue v 0 (Finset.univ.filter fun g => side g = side (order k) ∧ order.symm g < k) ≤
        bundleValue v 0 (Finset.univ.filter fun g => side g = b ∧ order.symm g < k)

/-- Cut and choose: agent `1` receives bundle `c` of the partition `side`, and agent `0`
receives the other bundle. -/
def cutChooseAlloc (side : γ → Fin 2) (c : Fin 2) : γ → Fin 2 :=
  fun g => if side g = c then 1 else 0

/-- If agent `0`'s item values are nonnegative, every legal sorted greedy cut is EFX for two
copies of agent `0`. -/
theorem IsSortedGreedyCut.isEFX_cutter {v : Fin 2 → γ → ℝ} {order : Fin m ≃ γ}
    {side : γ → Fin 2} (h : IsSortedGreedyCut v order side) (hv : ∀ g, 0 ≤ v 0 g) :
    IsEFX (fun _ : Fin 2 => v 0) side := by
  -- The last good placed in the compared bundle is one of its least valuable goods. Just
  -- before it was placed, that bundle had minimum value among the two prefix bundles.
  intro a b g hg
  change bundleValue v 0 ((bundle side b).erase g) ≤ bundleValue v 0 (bundle side a)
  have hne : ((bundle side b).image order.symm).Nonempty := ⟨_, Finset.mem_image_of_mem _ hg⟩
  obtain ⟨l, hl, hlk⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  set k := ((bundle side b).image order.symm).max' hne with hk
  have hlk' : order k = l := by rw [← hlk]; simp
  have hle : ∀ x ∈ bundle side b, order.symm x ≤ k :=
    fun x hx => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  have hvl : v 0 l ≤ v 0 g := by
    have := h.1 (hle g hg)
    simpa [hlk'] using this
  have hsl : side l = b := (Finset.mem_filter.mp hl).2
  have herase : (bundle side b).erase l =
      Finset.univ.filter (fun x => side x = side (order k) ∧ order.symm x < k) := by
    ext x
    rw [hlk', hsl, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hxl, hxb⟩
      refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxb).2,
        lt_of_le_of_ne (hle x hxb) fun hx => hxl ?_⟩
      rw [← hlk', ← hx]
      simp
    · rintro ⟨-, hxb, hxk⟩
      refine ⟨fun hxl => ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩⟩
      rw [hxl, hlk] at hxk
      exact lt_irrefl _ hxk
  have hsub : Finset.univ.filter (fun x => side x = a ∧ order.symm x < k) ⊆ bundle side a :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  have h1 := Finset.add_sum_erase (bundle side b) (v 0) hg
  have h2 := Finset.add_sum_erase (bundle side b) (v 0) hl
  have h3 := h.2 k a
  have h4 : bundleValue v 0 (Finset.univ.filter fun x => side x = a ∧ order.symm x < k) ≤
      bundleValue v 0 (bundle side a) :=
    monotone_bundleValue 0 hv hsub
  rw [← herase] at h3
  unfold bundleValue at *
  linarith

omit [DecidableEq γ] in
/-- Every order of the goods with nonincreasing `v 0` admits a legal sorted greedy cut. -/
theorem exists_isSortedGreedyCut_of_antitone (v : Fin 2 → γ → ℝ) (order : Fin m ≃ γ)
    (ho : Antitone fun k => v 0 (order k)) : ∃ side, IsSortedGreedyCut v order side := by
  classical
  -- Extend a legal prefix by placing the next good in a minimum-value bundle. Updating its
  -- owner preserves all earlier prefix bundles because the order lists each good only once.
  have key : ∀ t ≤ m, ∃ side : γ → Fin 2, ∀ k : Fin m, k.val < t → ∀ b : Fin 2,
      bundleValue v 0 (Finset.univ.filter fun g => side g = side (order k) ∧ order.symm g < k) ≤
        bundleValue v 0 (Finset.univ.filter fun g => side g = b ∧ order.symm g < k) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨fun _ => 0, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨s, hs⟩ := ih (Nat.le_of_succ_le ht)
      set kt : Fin m := ⟨t, ht⟩ with hkt
      set c : Fin 2 :=
        if bundleValue v 0 (Finset.univ.filter fun g => s g = 0 ∧ order.symm g < kt) ≤
            bundleValue v 0 (Finset.univ.filter fun g => s g = 1 ∧ order.symm g < kt)
        then 0 else 1 with hc
      refine ⟨Function.update s (order kt) c, fun k hk b => ?_⟩
      have hkle : k ≤ kt := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hk)
      have hpre : ∀ b : Fin 2,
          (Finset.univ.filter fun g => Function.update s (order kt) c g = b ∧ order.symm g < k) =
            Finset.univ.filter fun g => s g = b ∧ order.symm g < k := by
        intro b
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hg : g = order kt
        · subst hg
          simp only [Equiv.symm_apply_apply]
          exact ⟨fun h => absurd h.2 (not_lt.mpr hkle), fun h => absurd h.2 (not_lt.mpr hkle)⟩
        · rw [Function.update_of_ne hg]
      rw [hpre, hpre]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have hk' : order k ≠ order kt := fun e => by
          have := congrArg Fin.val (order.injective e)
          simp only [hkt] at this
          omega
        rw [Function.update_of_ne hk']
        exact hs k hlt b
      · have hkk : k = kt := Fin.ext heq
        rw [hkk, Function.update_self]
        by_cases h0 : bundleValue v 0 (Finset.univ.filter fun g => s g = 0 ∧ order.symm g < kt) ≤
            bundleValue v 0 (Finset.univ.filter fun g => s g = 1 ∧ order.symm g < kt)
        · simp only [hc, h0, ↓reduceIte]
          fin_cases b
          · exact le_rfl
          · exact h0
        · simp only [hc, h0, ↓reduceIte]
          fin_cases b
          · exact (lt_of_not_ge h0).le
          · exact le_rfl
  obtain ⟨s, hs⟩ := key m le_rfl
  exact ⟨s, ho, fun k b => hs k k.isLt b⟩

/-- Correctness of every legal run: for nonnegative additive valuations, any legal sorted
greedy cut by agent `0`, followed by agent `1` taking a bundle it values most (ties either
way) and agent `0` taking the other bundle, is a complete EFX allocation. -/
theorem IsSortedGreedyCut.isEFX_cutChooseAlloc {v : Fin 2 → γ → ℝ} {order : Fin m ≃ γ}
    {side : γ → Fin 2} {c : Fin 2} (h : IsSortedGreedyCut v order side)
    (hv : ∀ i g, 0 ≤ v i g)
    (hc : ∀ b, bundleValue v 1 (bundle side b) ≤ bundleValue v 1 (bundle side c)) :
    IsEFX v (cutChooseAlloc side c) := by
  have hb : ∀ j : Fin 2,
      bundle (cutChooseAlloc side c) j = bundle side (if j = 1 then c else 1 - c) := by
    intro j
    ext g
    rcases Fin.exists_fin_two.mp ⟨side g, rfl⟩ with hx | hx <;>
      fin_cases j <;> fin_cases c <;> simp [bundle, cutChooseAlloc, hx]
  intro i j g hg
  unfold value
  rw [hb j] at hg ⊢
  rw [hb i]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · change _ ≤ bundleValue v 0 (bundle side (1 - c))
    exact h.isEFX_cutter (fun g => hv 0 g) (1 - c) _ g hg
  · change _ ≤ bundleValue v 1 (bundle side c)
    refine le_trans ?_ (hc (if j = 1 then c else 1 - c))
    exact monotone_bundleValue 1 (hv 1) (Finset.erase_subset _ _)

/-- For two agents with nonnegative additive valuations on a finite set of goods, there exist a
nonincreasing order for the cutter, a legal sorted greedy cut, and a maximizing chooser decision
whose resulting complete allocation is EFX. -/
theorem exists_sortedGreedyCut_isEFX (v : Fin 2 → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ (order : Fin (Fintype.card γ) ≃ γ) (side : γ → Fin 2) (c : Fin 2),
      IsSortedGreedyCut v order side ∧
        (∀ b, bundleValue v 1 (bundle side b) ≤ bundleValue v 1 (bundle side c)) ∧
          IsEFX v (cutChooseAlloc side c) := by
  let e := (Fintype.equivFin γ).symm
  let order := (Tuple.sortDesc fun k => v 0 (e k)).trans e
  have ho : Antitone fun k => v 0 (order k) := Tuple.antitone_sortDesc (fun k => v 0 (e k))
  obtain ⟨side, hs⟩ := exists_isSortedGreedyCut_of_antitone v order ho
  let c : Fin 2 :=
    if bundleValue v 1 (bundle side 1) ≤ bundleValue v 1 (bundle side 0) then 0 else 1
  have hc : ∀ b, bundleValue v 1 (bundle side b) ≤ bundleValue v 1 (bundle side c) := by
    by_cases h0 : bundleValue v 1 (bundle side 1) ≤ bundleValue v 1 (bundle side 0)
    · simp only [c, h0, ↓reduceIte]
      intro b
      fin_cases b
      · exact le_rfl
      · exact h0
    · simp only [c, h0, ↓reduceIte]
      intro b
      fin_cases b
      · exact (lt_of_not_ge h0).le
      · exact le_rfl
  exact ⟨order, side, c, hs, hc, hs.isEFX_cutChooseAlloc hv hc⟩

/-- For two agents with nonnegative additive valuations on any finite type of goods, a
complete EFX allocation exists. -/
theorem exists_isEFX_fin_two (v : Fin 2 → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : γ → Fin 2, IsEFX v A := by
  obtain ⟨_, side, c, -, -, h⟩ := exists_sortedGreedyCut_isEFX v hv
  exact ⟨cutChooseAlloc side c, h⟩

end MathlibExt.GameTheory.FairDivision.Indivisible

end

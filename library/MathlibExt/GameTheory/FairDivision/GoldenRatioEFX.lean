/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.EnvyCycleElimination
public import MathlibExt.GameTheory.FairDivision.GroupwiseMaximinShare
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# EF1, (φ − 1)-EFX and 2/(φ + 2)-GMMS allocations for additive valuations

For agents with nonnegative additive valuations, there is an allocation of all the goods that is
EF1, $(\varphi - 1)$-EFX and $\tfrac{2}{\varphi + 2}$-GMMS, where $\varphi$ is the golden ratio.
With at least as many goods as agents, the proof follows the Draft-and-Eliminate algorithm of
Amanatidis, Markakis and Ntokos; with fewer, it gives the goods to distinct agents, as in their
Theorem 5.1.

## Main results

* `exists_isEF1_approxEFX_gmms`: such an allocation exists.

## Implementation notes

* **Existence only.** The source gives a polynomial-time algorithm; the running time is not
  stated here.
* **Acceptable bundles.** The proof keeps one invariant: an agent `i` whose own bundle is worth `a`
  to it accepts a bundle `B` when `B` has at most one good, or is worth at most `φ * a` to `i`, or
  has two goods, each worth at most `a` to `i` (`Good`). Acceptance gives $(\varphi - 1)$-EFX
  (`Good.efx`) and $\tfrac{2}{\varphi + 2}$-GMMS (`isAlphaGMMS_of_good`); it replaces the case
  analyses of the source's Theorems 4.4 and 4.6 by the last good added to a bundle.
* **Envy-cycle elimination** is `EnvyCycleElimination.Run`, which keeps EF1. It keeps
  acceptance (`inv_run`): a rotation permutes the bundles and raises every agent's value, and a
  good given to an unenvied agent is worth at most `φ - 1` times every agent's value.
* **The draft.** The source's preprocessing (Algorithm 4) is a state machine (`PState`) with the
  list `L` of agents who took a good worth more than `φ` times every free good to them and the list
  `S` of settled agents, in settling order in place of timestamps; its invariant (`PState.Inv`)
  gives the properties of the source's Lemmas 4.1 and 4.2. The second round lets the settled agents
  pick in the reverse order (`exists_greedy`). The resulting allocation (`exists_draft`) is EF1,
  every agent accepts every bundle, and every remaining good is worth at most `φ - 1` times every
  agent's value.
* **The groupwise maximin share.** A direct count (`exists_part_le`) replaces the source's removals
  of goods and agents through its Lemma 4.5.
* **Fewer goods than agents.** The source's preprocessing needs a free good for each agent; with
  fewer goods than agents, giving the goods to distinct agents, as in the source's Theorem 5.1, has
  the three properties.
* **The approximate EFX property** is stated by its inequality on the bundles of an allocation of
  all the goods; `PartialEFXAllocation.IsApproxEFX` is its form for partial allocations and
  valuation profiles.

## References

* G. Amanatidis, E. Markakis and A. Ntokos, *Multiple birds with one stone: beating 1/2 for EFX and
  GMMS via envy cycle elimination*, Proceedings of the AAAI Conference on Artificial Intelligence
  34(2) (2020), 1790–1797, and Theoretical Computer Science 841 (2020), 94–109; numbering of
  arXiv:1909.07650v2 (the version read): Main Theorem (p. 2), Algorithms 1–4 (pp. 6–7),
  Lemmas 4.1 and 4.2 (pp. 8–9), Proposition 4.3, Theorem 4.4 (pp. 10–11), Lemma 4.5 and
  Theorem 4.6 (pp. 11–12), and Section 5 and Theorem 5.1 (pp. 15–16).
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.GoldenRatioEFX

open Finset Indivisible EnvyCycleElimination
open scoped goldenRatio

variable {ι γ : Type*}

/-! ### The golden ratio -/

-- The golden ratio's defining identity, in the form `(φ - 1) φ = 1`.
theorem goldenRatio_sub_one_mul : (φ - 1) * φ = 1 := by
  have h := Real.goldenRatio_sq
  nlinarith

-- The factor `φ - 1` is nonnegative.
theorem goldenRatio_sub_one_nonneg : 0 ≤ φ - 1 := by
  linarith [Real.one_lt_goldenRatio]

-- The factor `φ - 1` is at most `1`.
theorem goldenRatio_sub_one_le_one : φ - 1 ≤ 1 := by
  linarith [Real.goldenRatio_lt_two]

/-! ### Acceptable bundles -/

section Good

-- An agent `i` whose own bundle is worth `a` to it accepts a bundle `B` when `B` has at most one
-- good, or is worth at most `φ * a` to `i`, or has two goods, each worth at most `a` to `i`.
def Good (v : ι → γ → ℝ) (i : ι) (a : ℝ) (B : Finset γ) : Prop :=
  B.card ≤ 1 ∨ bundleValue v i B ≤ φ * a ∨ (B.card = 2 ∧ ∀ g ∈ B, v i g ≤ a)

-- Acceptance survives a larger value of the agent's own bundle.
theorem Good.mono {v : ι → γ → ℝ} {i : ι} {a b : ℝ} {B : Finset γ} (h : Good v i a B)
    (hab : a ≤ b) : Good v i b B := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.trans (mul_le_mul_of_nonneg_left hab Real.goldenRatio_pos.le)))
  · exact Or.inr (Or.inr ⟨h1, fun g hg => (h2 g hg).trans hab⟩)

-- With nonnegative values, every bundle is worth at least `0`.
theorem bundleValue_nonneg {v : ι → γ → ℝ} {i : ι} (hv : ∀ g, 0 ≤ v i g) (B : Finset γ) :
    0 ≤ bundleValue v i B :=
  sum_nonneg fun g _ => hv g

-- With nonnegative values, a larger bundle is worth at least as much.
theorem bundleValue_mono {v : ι → γ → ℝ} {i : ι} (hv : ∀ g, 0 ≤ v i g) {B C : Finset γ}
    (h : B ⊆ C) : bundleValue v i B ≤ bundleValue v i C :=
  sum_le_sum_of_subset_of_nonneg h fun g _ _ => hv g

-- An agent accepts a bundle worth at most its own value.
theorem good_of_le {v : ι → γ → ℝ} {i : ι} {a : ℝ} {B : Finset γ} (ha : 0 ≤ a)
    (h : bundleValue v i B ≤ a) : Good v i a B :=
  Or.inr (Or.inl (h.trans (le_mul_of_one_le_left ha Real.one_lt_goldenRatio.le)))

-- An accepted bundle is envied by at most a factor `φ` once any one good is removed.
theorem Good.efx [DecidableEq γ] {v : ι → γ → ℝ} {i : ι} {a : ℝ} {B : Finset γ}
    (h : Good v i a B) (hv : ∀ g, 0 ≤ v i g) (ha : 0 ≤ a) {g : γ} (hg : g ∈ B) :
    (φ - 1) * bundleValue v i (B.erase g) ≤ a := by
  rcases h with h | h | ⟨h1, h2⟩
  · have : B.erase g = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hg]
      omega
    rw [this, bundleValue_empty, mul_zero]
    exact ha
  · calc (φ - 1) * bundleValue v i (B.erase g)
        ≤ (φ - 1) * bundleValue v i B :=
          mul_le_mul_of_nonneg_left (bundleValue_mono hv (erase_subset g B))
            goldenRatio_sub_one_nonneg
      _ ≤ (φ - 1) * (φ * a) := mul_le_mul_of_nonneg_left h goldenRatio_sub_one_nonneg
      _ = a := by rw [← mul_assoc, goldenRatio_sub_one_mul, one_mul]
  · obtain ⟨g', hg'⟩ : ∃ g', B.erase g = {g'} := by
      rw [← Finset.card_eq_one, Finset.card_erase_of_mem hg, h1]
    have hg'B : g' ∈ B := mem_of_mem_erase (hg' ▸ mem_singleton_self g')
    rw [hg', bundleValue_singleton]
    calc (φ - 1) * v i g' ≤ 1 * v i g' :=
          mul_le_mul_of_nonneg_right goldenRatio_sub_one_le_one (hv g')
      _ = v i g' := one_mul _
      _ ≤ a := h2 g' hg'B

end Good

/-! ### Envy-cycle elimination keeps every bundle acceptable -/

section Elimination

variable [Fintype γ] [DecidableEq ι]

-- The additive valuations as valuations of bundles, the form `EnvyCycleElimination` uses.
noncomputable def setValue (v : ι → γ → ℝ) : ι → Finset γ → ℝ :=
  fun i B => bundleValue v i B

-- The invariant of envy-cycle elimination started at an allocation where agent `i` has value
-- `c i`: every agent's value is at least `c i`, and every agent accepts every bundle.
def Inv (v : ι → γ → ℝ) (c : ι → ℝ) (A : γ → Option ι) : Prop :=
  (∀ i, c i ≤ bundleValue v i (bundle A (some i))) ∧
    ∀ i j, Good v i (bundleValue v i (bundle A (some i))) (bundle A (some j))

-- Rotating the bundles along an envy cycle keeps the invariant: values only rise.
theorem inv_reassign {v : ι → γ → ℝ} {c : ι → ℝ} {A : γ → Option ι}
    (cyc : Cycle (setValue v) A) (h : Inv v c A) : Inv v c (reassign A cyc.donor) := by
  have hle : ∀ i, bundleValue v i (bundle A (some i)) ≤
      bundleValue v i (bundle (reassign A cyc.donor) (some i)) := cyc.value_le
  refine ⟨fun i => (h.1 i).trans (hle i), fun i j => ?_⟩
  rw [bundle_reassign A cyc.donor j]
  exact (h.2 i (cyc.donor j)).mono (hle i)

-- Clearing the envy cycles keeps the invariant.
theorem inv_clears {v : ι → γ → ℝ} {c : ι → ℝ} {A B : γ → Option ι} {n : ℕ}
    (hc : Clears (setValue v) A B n) (h : Inv v c A) : Inv v c B := by
  induction hc with
  | stopped A _ => exact h
  | rotate _ cyc _ ih => exact ih (inv_reassign cyc h)

-- Giving a free good to a source keeps the invariant, if each agent `i` values the good at
-- most `(φ - 1) * c i`.
theorem inv_give [DecidableEq γ] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {c : ι → ℝ}
    {A : γ → Option ι} {g : γ} {s : ι} (h : Inv v c A) (hg : A g = none)
    (hs : IsSource (setValue v) A s) (hgc : ∀ i, v i g ≤ (φ - 1) * c i) :
    Inv v c (give A g s) := by
  have hown : ∀ i, bundleValue v i (bundle A (some i)) ≤
      bundleValue v i (bundle (give A g s) (some i)) := fun i => by
    by_cases e : s = i
    · subst e
      rw [bundle_give_self A g s hg]
      exact bundleValue_mono (hv s) (subset_insert _ _)
    · rw [bundle_give_of_ne A g hg e]
  refine ⟨fun i => (h.1 i).trans (hown i), fun i j => ?_⟩
  by_cases ej : s = j
  · subst ej
    by_cases ei : s = i
    · subst ei
      exact good_of_le (bundleValue_nonneg (hv s) _) le_rfl
    · -- The new bundle of the source: worth at most `i`'s value plus `(φ - 1)` times it.
      rw [bundle_give_of_ne A g hg ei, bundle_give_self A g s hg]
      have hgs : g ∉ bundle A (some s) := by simp [bundle, hg]
      have hsrc : bundleValue v i (bundle A (some s)) ≤ bundleValue v i (bundle A (some i)) :=
        (isSource_iff.1 hs) i
      have hgi : v i g ≤ (φ - 1) * bundleValue v i (bundle A (some i)) :=
        (hgc i).trans (mul_le_mul_of_nonneg_left (h.1 i) goldenRatio_sub_one_nonneg)
      refine Or.inr (Or.inl ?_)
      rw [bundleValue, sum_insert hgs, ← bundleValue]
      linarith
  · rw [bundle_give_of_ne A g hg ej]
    exact (h.2 i j).mono (hown i)

-- A whole run of envy-cycle elimination on such goods keeps the invariant.
theorem inv_run [DecidableEq γ] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {c : ι → ℝ}
    {goods : List γ} {A B : γ → Option ι} {r : ℕ} (hr : Run (setValue v) goods A B r)
    (hgc : ∀ g ∈ goods, ∀ i, v i g ≤ (φ - 1) * c i) (h : Inv v c A) : Inv v c B := by
  induction hr with
  | nil A => exact h
  | @cons g gs A C B i r s hc hi hg _ ih =>
    exact ih (fun x hx => hgc x (List.mem_cons_of_mem g hx))
      (inv_give hv (inv_clears hc h) hg hi (hgc g List.mem_cons_self))

end Elimination

/-! ### Counting for the groupwise maximin share -/

section Counting

variable {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K]

-- The counting behind the groupwise maximin share bound. Goods `R` have owners and lie in parts,
-- both indexed by `K`; the owners are of three kinds: `C` (the goods of all owners of kind `C`
-- are worth at most `a + (nC - 1) φ a` in total, with at least one such owner), `S` (at most one
-- good each) and `I` (at most two goods each, each worth at most `a`). Then some part is worth at
-- most `(φ + 2) / 2 * a`.
theorem exists_part_le {own part : R → K} {w : R → ℝ} (hw : ∀ g, 0 ≤ w g) {a : ℝ} (ha : 0 ≤ a)
    (isC isS : K → Prop) [DecidablePred isC]
    (hS : ∀ k, ¬ isC k → isS k → (univ.filter fun g => own g = k).card ≤ 1)
    (hI : ∀ k, ¬ isC k → ¬ isS k → (univ.filter fun g => own g = k).card ≤ 2 ∧
      ∀ g, own g = k → w g ≤ a)
    (hC1 : 1 ≤ (univ.filter isC).card)
    (hC : ∑ g ∈ univ.filter (fun g => isC (own g)), w g ≤
      a + ((univ.filter isC).card - 1 : ℝ) * (φ * a)) :
    ∃ j, ∑ g ∈ univ.filter (fun g => part g = j), w g ≤ (φ + 2) / 2 * a := by
  classical
  by_contra hcon
  push Not at hcon
  -- The kinds of goods, by their owners.
  set CG := univ.filter fun g => isC (own g) with hCG
  set SG := univ.filter fun g => ¬ isC (own g) ∧ isS (own g) with hSG
  set IG := univ.filter fun g => ¬ isC (own g) ∧ ¬ isS (own g) with hIG
  set nC := (univ.filter isC).card
  set nS := (univ.filter fun k => ¬ isC k ∧ isS k).card
  set nI := (univ.filter fun k => ¬ isC k ∧ ¬ isS k).card
  have hK : nC + nS + nI = Fintype.card K := by
    rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) isC,
      ← card_filter_add_card_filter_not (s := univ.filter fun k => ¬ isC k) isS,
      filter_filter, filter_filter]
    simp only [nC, nS, nI]
    omega
  -- Each owner of kind `S` has at most one good, of kind `I` at most two.
  have hSG_card : SG.card ≤ nS := by
    rw [card_eq_sum_card_fiberwise (f := own) (t := univ.filter fun k => ¬ isC k ∧ isS k)
      (fun g hg => by simpa using (mem_filter.1 hg).2)]
    calc ∑ k ∈ univ.filter (fun k => ¬ isC k ∧ isS k), (SG.filter fun g => own g = k).card
        ≤ ∑ k ∈ univ.filter (fun k => ¬ isC k ∧ isS k), 1 := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk2⟩ := (mem_filter.1 hk).2
          refine (card_le_card fun g hg => ?_).trans (hS k hk1 hk2)
          simp only [mem_filter, mem_univ, true_and] at hg ⊢
          exact hg.2
      _ = nS := by simp [nS]
  have hIG_card : IG.card ≤ 2 * nI := by
    rw [card_eq_sum_card_fiberwise (f := own) (t := univ.filter fun k => ¬ isC k ∧ ¬ isS k)
      (fun g hg => by simpa using (mem_filter.1 hg).2)]
    calc ∑ k ∈ univ.filter (fun k => ¬ isC k ∧ ¬ isS k), (IG.filter fun g => own g = k).card
        ≤ ∑ k ∈ univ.filter (fun k => ¬ isC k ∧ ¬ isS k), 2 := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk2⟩ := (mem_filter.1 hk).2
          refine (card_le_card fun g hg => ?_).trans (hI k hk1 hk2).1
          simp only [mem_filter, mem_univ, true_and] at hg ⊢
          exact hg.2
      _ = 2 * nI := by simp [nI, mul_comm]
  -- The parts: clean ones hold no good of kind `S` and at most one of kind `I`.
  let sp : K → ℕ := fun j => (SG.filter fun g => part g = j).card
  let ip : K → ℕ := fun j => (IG.filter fun g => part g = j).card
  set CP := univ.filter fun j => sp j = 0 ∧ ip j ≤ 1 with hCP
  set NP := univ.filter fun j => ¬ (sp j = 0 ∧ ip j ≤ 1) with hNP
  set x := ∑ j ∈ CP, ip j with hx
  have hsum_sp : ∑ j, sp j = SG.card :=
    (card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _).symm
  have hsum_ip : ∑ j, ip j = IG.card :=
    (card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _).symm
  have hparts : CP.card + NP.card = Fintype.card K := by
    rw [hCP, hNP, card_filter_add_card_filter_not, card_univ]
  have hNP2 : 2 * NP.card + x ≤ 2 * SG.card + IG.card := by
    have h1 : ∑ j ∈ NP, 2 ≤ ∑ j ∈ NP, (2 * sp j + ip j) := sum_le_sum fun j hj => by
      have := (mem_filter.1 hj).2
      by_cases h : sp j = 0
      · have : ¬ ip j ≤ 1 := fun h' => this ⟨h, h'⟩
        omega
      · omega
    have h2 : ∑ j ∈ CP, (2 * sp j + ip j) = x := by
      rw [hx]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2.1]; ring
    have h3 : ∑ j ∈ CP, (2 * sp j + ip j) + ∑ j ∈ NP, (2 * sp j + ip j) =
        2 * SG.card + IG.card := by
      rw [hCP, hNP, sum_filter_add_sum_filter_not, sum_add_distrib, ← mul_sum, hsum_sp,
        hsum_ip]
    simp only [sum_const, smul_eq_mul] at h1
    omega
  have hxCP : x ≤ CP.card := by
    rw [hx, card_eq_sum_ones]
    exact sum_le_sum fun j hj => (mem_filter.1 hj).2.2
  have hnC : 2 * nC + x ≤ 2 * CP.card := by omega
  -- The value of the clean parts.
  have hclean : ∑ j ∈ CP, ∑ g ∈ univ.filter (fun g => part g = j), w g ≤
      ∑ g ∈ CG, w g + x * a := by
    have hsplit : ∀ j ∈ CP, ∑ g ∈ univ.filter (fun g => part g = j), w g ≤
        ∑ g ∈ CG.filter (fun g => part g = j), w g + ip j * a := by
      intro j hj
      have hsp0 : sp j = 0 := (mem_filter.1 hj).2.1
      rw [← sum_filter_add_sum_filter_not (univ.filter fun g => part g = j)
        (fun g => isC (own g))]
      refine add_le_add (le_of_eq (sum_congr ?_ fun _ _ => rfl)) ?_
      · ext g
        simp only [hCG, mem_filter, mem_univ, true_and]
        tauto
      · have hsub : (univ.filter fun g => part g = j).filter (fun g => ¬ isC (own g)) ⊆
            IG.filter fun g => part g = j := by
          intro g hg
          rw [mem_filter, mem_filter] at hg
          rw [mem_filter, hIG, mem_filter]
          refine ⟨⟨mem_univ _, hg.2, fun hs => ?_⟩, hg.1.2⟩
          have hmem : g ∈ SG.filter fun g => part g = j := by
            rw [mem_filter, hSG, mem_filter]
            exact ⟨⟨mem_univ _, hg.2, hs⟩, hg.1.2⟩
          have hsp0' : SG.filter (fun g => part g = j) = ∅ := card_eq_zero.1 hsp0
          rw [hsp0'] at hmem
          exact notMem_empty g hmem
        calc ∑ g ∈ (univ.filter fun g => part g = j).filter (fun g => ¬ isC (own g)), w g
            ≤ ∑ g ∈ IG.filter (fun g => part g = j), w g :=
              sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => hw g
          _ ≤ ∑ g ∈ IG.filter (fun g => part g = j), a := sum_le_sum fun g hg => by
              rw [mem_filter, hIG, mem_filter] at hg
              exact (hI (own g) hg.1.2.1 hg.1.2.2).2 g rfl
          _ = ip j * a := by simp [ip]
    calc ∑ j ∈ CP, ∑ g ∈ univ.filter (fun g => part g = j), w g
        ≤ ∑ j ∈ CP, (∑ g ∈ CG.filter (fun g => part g = j), w g + ip j * a) :=
          sum_le_sum hsplit
      _ = ∑ g ∈ CG.filter (fun g => part g ∈ CP), w g + x * a := by
          rw [sum_add_distrib, ← sum_mul, hx, Nat.cast_sum]
          congr 1
          rw [← sum_fiberwise_of_maps_to (s := CG.filter fun g => part g ∈ CP) (t := CP)
            (g := part) (fun g hg => (mem_filter.1 hg).2)]
          refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
          ext g
          simp only [mem_filter]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, h2 ▸ hj⟩, h2⟩
          · rintro ⟨⟨h1, _⟩, h2⟩
            exact ⟨h1, h2⟩
      _ ≤ ∑ g ∈ CG, w g + x * a :=
          add_le_add_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun g _ _ => hw g) _
  -- Conclusion.
  have hCPne : CP.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, card_empty] at hnC
    omega
  have hlt : ∑ j ∈ CP, (φ + 2) / 2 * a <
      ∑ j ∈ CP, ∑ g ∈ univ.filter (fun g => part g = j), w g :=
    sum_lt_sum_of_nonempty hCPne fun j _ => hcon j
  rw [sum_const, nsmul_eq_mul] at hlt
  have hnC' : 2 * (nC : ℝ) + x ≤ 2 * CP.card := by exact_mod_cast hnC
  have hxCP' : (x : ℝ) ≤ CP.card := by exact_mod_cast hxCP
  have hnC1 : (1 : ℝ) ≤ nC := by exact_mod_cast hC1
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have key : (CP.card : ℝ) * ((φ + 2) / 2 * a) < a + (nC - 1) * (φ * a) + x * a :=
    hlt.trans_le (hclean.trans (by linarith))
  nlinarith [mul_nonneg ha (sub_nonneg.2 hxCP'), mul_nonneg ha (sub_nonneg.2 hnC'),
    mul_nonneg (mul_nonneg ha (sub_nonneg.2 hxCP')) (by linarith : (0 : ℝ) ≤ 2 - φ),
    mul_nonneg ha (by linarith : (0 : ℝ) ≤ φ - 1)]

end Counting

/-! ### The groupwise maximin share from acceptable bundles -/

section GMMS

variable [Fintype γ] [DecidableEq γ] [DecidableEq ι]

omit [DecidableEq γ] in
-- The goods of `⋃_{k ∈ S} X_k` owned by `k` are the bundle of `k`.
theorem map_filter_own (X : γ → ι) (S : Finset ι) (k : S) :
    (univ.filter fun g : {g // X g ∈ S} => (⟨X g.1, g.2⟩ : S) = k).map
      (Function.Embedding.subtype _) = bundle X k.1 := by
  ext g
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, bundle]
  constructor
  · rintro ⟨g', hg', rfl⟩
    exact congrArg Subtype.val hg'
  · intro hg
    exact ⟨⟨g, hg ▸ k.2⟩, Subtype.ext hg, rfl⟩

-- If every agent accepts every bundle, the allocation is `2 / (φ + 2)`-GMMS.
theorem isAlphaGMMS_of_good {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {X : γ → ι}
    (hX : ∀ i j, Good v i (value v X i) (bundle X j)) : IsAlphaGMMS v X (2 / (φ + 2)) := by
  classical
  intro S i
  set a := value v X i with ha_def
  have ha : 0 ≤ a := bundleValue_nonneg (hv i) _
  let own : {g // X g ∈ S} → S := fun g => ⟨X g.1, g.2⟩
  have hsum : ∀ k : S, ∑ g ∈ univ.filter (fun g => own g = k), v i g.1 =
      bundleValue v i (bundle X k.1) := fun k => by
    rw [← map_filter_own X S k, bundleValue, sum_map]
    rfl
  have hcard : ∀ k : S, (univ.filter fun g => own g = k).card = (bundle X k.1).card :=
    fun k => by rw [← map_filter_own X S k, card_map]
  have hμ : restrictedMaximinShare v X S i ≤ (φ + 2) / 2 * a := by
    refine restrictedMaximinShare_le_of_forall_exists v X S i fun P => ?_
    obtain ⟨j, hj⟩ := exists_part_le (own := own) (part := P) (w := fun g => v i g.1)
      (fun g => hv i g.1) ha (fun k => bundleValue v i (bundle X k.1) ≤ φ * a)
      (fun k => (bundle X k.1).card ≤ 1)
      (fun k _ h => (hcard k).trans_le h)
      (fun k h1 h2 => by
        rcases hX i k.1 with h | h | ⟨h3, h4⟩
        · exact absurd h h2
        · exact absurd h h1
        · exact ⟨(hcard k).trans_le h3.le, fun g hg => h4 g.1 (by
            rw [← map_filter_own X S k]
            exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hg⟩))⟩)
      (one_le_card.2 ⟨i, mem_filter.2 ⟨mem_univ _,
        le_mul_of_one_le_left ha Real.one_lt_goldenRatio.le⟩⟩)
      (by
        rw [← sum_fiberwise_of_maps_to (t := univ.filter fun k =>
            bundleValue v i (bundle X k.1) ≤ φ * a) (g := own)
          (fun g hg => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2⟩)]
        have hi : i ∈ univ.filter fun k : S => bundleValue v i (bundle X k.1) ≤ φ * a :=
          mem_filter.2 ⟨mem_univ _, le_mul_of_one_le_left ha Real.one_lt_goldenRatio.le⟩
        rw [← add_sum_erase _ _ hi]
        have hfib : ∀ k ∈ univ.filter (fun k : S => bundleValue v i (bundle X k.1) ≤ φ * a),
            ∑ g ∈ (univ.filter fun g => bundleValue v i (bundle X (own g).1) ≤ φ * a).filter
              (fun g => own g = k), v i g.1 = bundleValue v i (bundle X k.1) := fun k hk => by
          rw [← hsum k]
          refine sum_congr ?_ fun _ _ => rfl
          ext g
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨h ▸ (mem_filter.1 hk).2, h⟩
        rw [hfib i hi, sum_congr rfl fun k hk => hfib k (mem_of_mem_erase hk)]
        have hle : ∑ k ∈ (univ.filter fun k : S =>
            bundleValue v i (bundle X k.1) ≤ φ * a).erase i, bundleValue v i (bundle X k.1) ≤
            ((univ.filter fun k : S =>
              bundleValue v i (bundle X k.1) ≤ φ * a).erase i).card * (φ * a) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun k hk => (mem_filter.1 (mem_of_mem_erase hk)).2
        rw [card_erase_of_mem hi, Nat.cast_sub (one_le_card.2 ⟨i, hi⟩), Nat.cast_one] at hle
        have : bundleValue v i (bundle X i.1) = a := rfl
        linarith)
    exact ⟨j, by simpa [bundleValue, bundle] using hj⟩
  have h2 : 0 < φ + 2 := by linarith [Real.goldenRatio_pos]
  calc 2 / (φ + 2) * restrictedMaximinShare v X S i
      ≤ 2 / (φ + 2) * ((φ + 2) / 2 * a) := mul_le_mul_of_nonneg_left hμ (by positivity)
    _ = a := by field_simp

end GMMS

/-! ### The preprocessing -/

section Preprocessing

variable [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

-- A state of the source's preprocessing: the agents `L` who took, in this order, a good worth
-- more than `φ` times every free good to them, the agents `S` settled, in this order, with a good,
-- and the goods `h x` that they hold.
structure PState (ι γ : Type*) where
  L : List ι
  S : List ι
  h : ι → γ

namespace PState

-- The goods that no agent of `L` or `S` holds.
def free (st : PState ι γ) : Finset γ :=
  univ.filter fun g => ∀ x ∈ st.L ++ st.S, st.h x ≠ g

-- The free goods are those that no agent of `L` or `S` holds.
theorem mem_free {st : PState ι γ} {g : γ} : g ∈ st.free ↔ ∀ x ∈ st.L ++ st.S, st.h x ≠ g := by
  simp [free]

-- The invariant of the preprocessing (the state-based form of the source's Lemmas 4.1 and 4.2).
structure Inv (v : ι → γ → ℝ) (st : PState ι γ) : Prop where
  nodup : (st.L ++ st.S).Nodup
  inj : ∀ x ∈ st.L ++ st.S, ∀ y ∈ st.L ++ st.S, st.h x = st.h y → x = y
  big : ∀ l ∈ st.L, ∀ g ∈ st.free, φ * v l g < v l (st.h l)
  L_S : ∀ l ∈ st.L, ∀ s ∈ st.S, v l (st.h s) ≤ v l (st.h l)
  L_L : st.L.Pairwise fun l l' => v l (st.h l') ≤ v l (st.h l)
  S_free : ∀ s ∈ st.S, ∀ g ∈ st.free, v s g ≤ v s (st.h s)
  S_S : st.S.Pairwise fun s s' => v s (st.h s') ≤ v s (st.h s) ∧ v s' (st.h s) ≤ φ * v s' (st.h s')

-- The initial state, with no agent in `L` or `S`, satisfies the invariant.
theorem inv_init (v : ι → γ → ℝ) (g₀ : γ) : (⟨[], [], fun _ => g₀⟩ : PState ι γ).Inv v where
  nodup := List.nodup_nil
  inj := by simp
  big := by simp
  L_S := by simp
  L_L := List.Pairwise.nil
  S_free := by simp
  S_S := List.Pairwise.nil

-- The measure that every step decreases.
def measure (st : PState ι γ) : ℕ :=
  (Fintype.card ι + 1) * (Fintype.card ι - st.L.length) +
    (Fintype.card ι - (st.L.length + st.S.length))

-- While some agent is in neither list, the two lists hold fewer agents than there are.
omit [Fintype γ] [DecidableEq γ] [DecidableEq ι] in
theorem length_lt {st : PState ι γ} (hnd : (st.L ++ st.S).Nodup) {i : ι}
    (hi : i ∉ st.L ++ st.S) : st.L.length + st.S.length < Fintype.card ι := by
  classical
  have h1 : (st.L ++ st.S).toFinset ⊂ univ :=
    Finset.ssubset_iff_subset_ne.2
      ⟨subset_univ _, fun h => hi (List.mem_toFinset.1 (h ▸ mem_univ i))⟩
  have h2 := card_lt_card h1
  rw [List.toFinset_card_of_nodup hnd, List.length_append, card_univ] at h2
  exact h2

-- With at least as many goods as agents, a free good remains while some agent has none.
theorem free_nonempty {st : PState ι γ} (hnd : (st.L ++ st.S).Nodup) {i : ι}
    (hi : i ∉ st.L ++ st.S) (hm : Fintype.card ι ≤ Fintype.card γ) : st.free.Nonempty := by
  have hlt := length_lt hnd hi
  have hcard : ((st.L ++ st.S).map st.h).toFinset.card < (univ : Finset γ).card := by
    refine (List.toFinset_card_le _).trans_lt ?_
    rw [List.length_map, List.length_append, card_univ]
    omega
  obtain ⟨g, -, hg⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨g, mem_free.2 fun x hx hxg => hg ?_⟩
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, hxg⟩)

-- Settling `i` with a favorite free good `f`, worth at least `1 / φ` times every settled good.
theorem inv_settle {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {st : PState ι γ} (h : st.Inv v)
    {i : ι} (hi : i ∉ st.L ++ st.S) {f : γ} (hf : f ∈ st.free)
    (hfmax : ∀ g ∈ st.free, v i g ≤ v i f) (hS : ∀ t ∈ st.S, v i (st.h t) ≤ φ * v i f) :
    (⟨st.L, st.S ++ [i], Function.update st.h i f⟩ : PState ι γ).Inv v := by
  have hne : ∀ x ∈ st.L ++ st.S, x ≠ i := fun x hx hxi => hi (hxi ▸ hx)
  have hh : ∀ x ∈ st.L ++ st.S, Function.update st.h i f x = st.h x := fun x hx =>
    Function.update_of_ne (hne x hx) _ _
  have hfree : ∀ g, g ∈ (⟨st.L, st.S ++ [i], Function.update st.h i f⟩ : PState ι γ).free ↔
      g ∈ st.free ∧ f ≠ g := fun g => by
    simp only [mem_free, ← List.append_assoc, List.mem_append, List.mem_singleton]
    constructor
    · intro hg
      refine ⟨fun x hx => ?_, by simpa using hg i (Or.inr rfl)⟩
      rw [← hh x (List.mem_append.2 hx)]
      exact hg x (Or.inl hx)
    · rintro ⟨hg, hfg⟩ x (hx | rfl)
      · rw [hh x (List.mem_append.2 hx)]
        exact hg x hx
      · simpa using hfg
  have hfi : ∀ x ∈ st.L ++ st.S, st.h x ≠ f := mem_free.1 hf
  have hφ : (1 : ℝ) ≤ φ := Real.one_lt_goldenRatio.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · simp only [← List.append_assoc]
    exact List.nodup_append.2 ⟨h.nodup, List.nodup_singleton i, by simpa using hne⟩
  · simp only [← List.append_assoc, List.mem_append, List.mem_singleton]
    rintro x (hx | rfl) y (hy | rfl) hxy
    · rw [hh x (List.mem_append.2 hx), hh y (List.mem_append.2 hy)] at hxy
      exact h.inj x (List.mem_append.2 hx) y (List.mem_append.2 hy) hxy
    · rw [hh x (List.mem_append.2 hx), Function.update_self] at hxy
      exact absurd hxy (hfi x (List.mem_append.2 hx))
    · rw [hh y (List.mem_append.2 hy), Function.update_self] at hxy
      exact absurd hxy.symm (hfi y (List.mem_append.2 hy))
    · rfl
  · intro l hl g hg
    rw [hh l (List.mem_append_left _ hl)]
    exact h.big l hl g ((hfree g).1 hg).1
  · intro l hl s hs
    rw [hh l (List.mem_append_left _ hl)]
    rcases List.mem_append.1 hs with hs | hs
    · rw [hh s (List.mem_append_right _ hs)]
      exact h.L_S l hl s hs
    · rw [List.mem_singleton.1 hs, Function.update_self]
      have := h.big l hl f hf
      nlinarith [hv l f]
  · refine h.L_L.imp_of_mem fun {l l'} hl hl' hll' => ?_
    rw [hh l (List.mem_append_left _ hl), hh l' (List.mem_append_left _ hl')]
    exact hll'
  · intro x hx g hg
    obtain ⟨hg, -⟩ := (hfree g).1 hg
    rcases List.mem_append.1 hx with hx | hx
    · rw [hh x (List.mem_append_right _ hx)]
      exact h.S_free x hx g hg
    · rw [List.mem_singleton.1 hx, Function.update_self]
      exact hfmax g hg
  · refine List.pairwise_append.2 ⟨h.S_S.imp_of_mem fun {x y} hx hy hxy => ?_,
      List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · rw [hh x (List.mem_append_right _ hx), hh y (List.mem_append_right _ hy)]
      exact hxy
    · rw [List.mem_singleton.1 hy, hh x (List.mem_append_right _ hx), Function.update_self]
      exact ⟨h.S_free x hx f hf, hS x hx⟩

-- `i` takes the good of the settled agent `t`, worth more than `φ` times its favorite free good
-- `f` and at least as much as every settled good; `t` leaves the settled agents.
theorem inv_steal {v : ι → γ → ℝ} {st : PState ι γ} (h : st.Inv v)
    {i : ι} (hi : i ∉ st.L ++ st.S) {t : ι} (ht : t ∈ st.S) {f : γ}
    (hfmax : ∀ g ∈ st.free, v i g ≤ v i f) (hbig : φ * v i f < v i (st.h t))
    (hSmax : ∀ s ∈ st.S, v i (st.h s) ≤ v i (st.h t)) :
    (⟨st.L ++ [i], st.S.erase t, Function.update st.h i (st.h t)⟩ : PState ι γ).Inv v := by
  have hne : ∀ x ∈ st.L ++ st.S, x ≠ i := fun x hx hxi => hi (hxi ▸ hx)
  have hh : ∀ x ∈ st.L ++ st.S, Function.update st.h i (st.h t) x = st.h x := fun x hx =>
    Function.update_of_ne (hne x hx) _ _
  have hSnd : st.S.Nodup := (List.nodup_append.1 h.nodup).2.1
  have hmemS : ∀ x, x ∈ st.S.erase t ↔ x ∈ st.S ∧ x ≠ t := fun x => by
    rw [hSnd.mem_erase_iff]
    exact and_comm
  have hmem : ∀ x, x ∈ st.L ++ [i] ++ st.S.erase t ↔ x ∈ st.L ∨ x = i ∨ (x ∈ st.S ∧ x ≠ t) :=
    fun x => by simp only [List.mem_append, List.mem_singleton, hmemS]; tauto
  have hfree : ∀ g, g ∈ (⟨st.L ++ [i], st.S.erase t, Function.update st.h i (st.h t)⟩ :
      PState ι γ).free ↔ g ∈ st.free := fun g => by
    simp only [mem_free]
    constructor
    · intro hg x hx
      rcases List.mem_append.1 hx with hx | hx
      · rw [← hh x (List.mem_append_left _ hx)]
        exact hg x ((hmem x).2 (Or.inl hx))
      · by_cases hxt : x = t
        · subst hxt
          have := hg i ((hmem i).2 (Or.inr (Or.inl rfl)))
          rwa [Function.update_self] at this
        · rw [← hh x (List.mem_append_right _ hx)]
          exact hg x ((hmem x).2 (Or.inr (Or.inr ⟨hx, hxt⟩)))
    · intro hg x hx
      rcases (hmem x).1 hx with hx | rfl | ⟨hx, -⟩
      · rw [hh x (List.mem_append_left _ hx)]
        exact hg x (List.mem_append_left _ hx)
      · rw [Function.update_self]
        exact hg t (List.mem_append_right _ ht)
      · rw [hh x (List.mem_append_right _ hx)]
        exact hg x (List.mem_append_right _ hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · have h1 : (st.L ++ [i] ++ st.S.erase t).Sublist (st.L ++ [i] ++ st.S) :=
      (List.erase_sublist).append_left _
    have h2 : (st.L ++ [i] ++ st.S).Perm (i :: (st.L ++ st.S)) := by
      rw [List.append_assoc, List.singleton_append]
      exact List.perm_middle
    exact h1.nodup (h2.nodup_iff.2 (List.nodup_cons.2 ⟨hi, h.nodup⟩))
  · intro x hx y hy hxy
    have key : ∀ z ∈ st.L ++ [i] ++ st.S.erase t, z ≠ i →
        Function.update st.h i (st.h t) z = st.h z ∧ z ∈ st.L ++ st.S ∧ z ≠ t := by
      intro z hz hzi
      rcases (hmem z).1 hz with hz | hz | ⟨hz, hzt⟩
      · exact ⟨hh z (List.mem_append_left _ hz), List.mem_append_left _ hz,
          (List.nodup_append.1 h.nodup).2.2 z hz t ht⟩
      · exact absurd hz hzi
      · exact ⟨hh z (List.mem_append_right _ hz), List.mem_append_right _ hz, hzt⟩
    by_cases hxi : x = i <;> by_cases hyi : y = i
    · rw [hxi, hyi]
    · subst hxi
      obtain ⟨e, hy', hyt⟩ := key y hy hyi
      rw [Function.update_self, e] at hxy
      exact absurd (h.inj y hy' t (List.mem_append_right _ ht) hxy.symm) hyt
    · subst hyi
      obtain ⟨e, hx', hxt⟩ := key x hx hxi
      rw [Function.update_self, e] at hxy
      exact absurd (h.inj x hx' t (List.mem_append_right _ ht) hxy) hxt
    · obtain ⟨e1, hx', -⟩ := key x hx hxi
      obtain ⟨e2, hy', -⟩ := key y hy hyi
      rw [e1, e2] at hxy
      exact h.inj x hx' y hy' hxy
  · intro l hl g hg
    rw [hfree] at hg
    rcases List.mem_append.1 hl with hl | hl
    · rw [hh l (List.mem_append_left _ hl)]
      exact h.big l hl g hg
    · rw [List.mem_singleton.1 hl, Function.update_self]
      exact (mul_le_mul_of_nonneg_left (hfmax g hg) Real.goldenRatio_pos.le).trans_lt hbig
  · intro l hl s hs
    obtain ⟨hs, hst⟩ := (hmemS s).1 hs
    rw [hh s (List.mem_append_right _ hs)]
    rcases List.mem_append.1 hl with hl | hl
    · rw [hh l (List.mem_append_left _ hl)]
      exact h.L_S l hl s hs
    · rw [List.mem_singleton.1 hl, Function.update_self]
      exact hSmax s hs
  · refine List.pairwise_append.2 ⟨h.L_L.imp_of_mem fun {x y} hx hy hxy => ?_,
      List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · rw [hh x (List.mem_append_left _ hx), hh y (List.mem_append_left _ hy)]
      exact hxy
    · rw [List.mem_singleton.1 hy, hh x (List.mem_append_left _ hx), Function.update_self]
      exact h.L_S x hx t ht
  · intro s hs g hg
    obtain ⟨hs, -⟩ := (hmemS s).1 hs
    rw [hh s (List.mem_append_right _ hs)]
    exact h.S_free s hs g ((hfree g).1 hg)
  · refine (h.S_S.sublist List.erase_sublist).imp_of_mem fun {x y} hx hy hxy => ?_
    rw [hh x (List.mem_append_right _ ((hmemS x).1 hx).1),
      hh y (List.mem_append_right _ ((hmemS y).1 hy).1)]
    exact hxy

-- The preprocessing ends: some state has every agent in `L` or `S`.
theorem exists_final {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g)
    (hm : Fintype.card ι ≤ Fintype.card γ) (g₀ : γ) :
    ∃ st : PState ι γ, st.Inv v ∧ ∀ x, x ∈ st.L ++ st.S := by
  suffices H : ∀ n, ∀ st : PState ι γ, st.measure = n → st.Inv v →
      ∃ st' : PState ι γ, st'.Inv v ∧ ∀ x, x ∈ st'.L ++ st'.S from
    H _ _ rfl (inv_init v g₀)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st hn hst
  by_cases hall : ∀ x, x ∈ st.L ++ st.S
  · exact ⟨st, hst, hall⟩
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  obtain ⟨f, hf, hfmax⟩ := st.free.exists_max_image (v i) (free_nonempty hst.nodup hi hm)
  have hlt := length_lt hst.nodup hi
  by_cases hsteal : ∃ t ∈ st.S, φ * v i f < v i (st.h t)
  · obtain ⟨t0, ht0, hbig0⟩ := hsteal
    obtain ⟨t, ht, htmax⟩ := st.S.toFinset.exists_max_image (fun t => v i (st.h t))
      ⟨t0, List.mem_toFinset.2 ht0⟩
    rw [List.mem_toFinset] at ht
    have hbig : φ * v i f < v i (st.h t) :=
      hbig0.trans_le (htmax t0 (List.mem_toFinset.2 ht0))
    refine ih _ ?_ _ rfl
      (inv_steal hst hi ht hfmax hbig fun s hs => htmax s (List.mem_toFinset.2 hs))
    rw [← hn]
    have hS : 1 ≤ st.S.length := List.length_pos_of_mem ht
    simp only [measure, List.length_append, List.length_singleton, List.length_erase_of_mem ht]
    have e : Fintype.card ι - st.L.length = (Fintype.card ι - (st.L.length + 1)) + 1 := by omega
    rw [e, Nat.mul_succ]
    omega
  · push Not at hsteal
    refine ih _ ?_ _ rfl (inv_settle hv hst hi hf hfmax hsteal)
    rw [← hn]
    simp only [measure, List.length_append, List.length_singleton]
    omega

end PState

end Preprocessing

/-! ### The second round of picks -/

section Greedy

-- Agents of `order`, in turn, pick a favorite good among those of `F` that remain, as long as
-- some remain; `F'` is what is left.
theorem exists_greedy (v : ι → γ → ℝ) : ∀ (order : List ι) (F : Finset γ), order.Nodup →
    ∃ (pick : ι → Option γ) (F' : Finset γ),
      (∀ x, x ∉ order → pick x = none) ∧
      (∀ x p, pick x = some p → p ∈ F ∧ p ∉ F') ∧
      (∀ x y p, pick x = some p → pick y = some p → x = y) ∧
      (∀ g ∈ F, g ∈ F' ∨ ∃ x, pick x = some g) ∧ F' ⊆ F ∧
      (∀ x p, pick x = some p → ∀ g ∈ F', v x g ≤ v x p) ∧
      (F'.Nonempty → ∀ x ∈ order, pick x ≠ none) ∧
      order.Pairwise (fun x y => ∀ q, pick y = some q → ∃ p, pick x = some p ∧ v x q ≤ v x p)
  | [], F, _ => ⟨fun _ => none, F, fun _ _ => rfl, by simp, by simp, fun g hg => Or.inl hg,
      subset_rfl, by simp, by simp, List.Pairwise.nil⟩
  | x :: rest, F, hnd => by
    classical
    obtain ⟨hx, hrest⟩ := List.nodup_cons.1 hnd
    by_cases hF : F.Nonempty
    · obtain ⟨p, hp, hpmax⟩ := F.exists_max_image (v x) hF
      obtain ⟨pick, F', h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_greedy v rest (F.erase p) hrest
      have hpx : pick x = none := h1 x hx
      refine ⟨Function.update pick x (some p), F', ?_, ?_, ?_, ?_,
        h5.trans (erase_subset p F), ?_, ?_, ?_⟩
      · intro z hz
        rw [List.mem_cons, not_or] at hz
        rw [Function.update_of_ne hz.1]
        exact h1 z hz.2
      · intro z q hzq
        by_cases hzx : z = x
        · subst hzx
          rw [Function.update_self, Option.some_inj] at hzq
          subst hzq
          exact ⟨hp, fun h => (mem_erase.1 (h5 h)).1 rfl⟩
        · rw [Function.update_of_ne hzx] at hzq
          exact ⟨mem_of_mem_erase (h2 z q hzq).1, (h2 z q hzq).2⟩
      · intro z w q hz hw
        by_cases hzx : z = x <;> by_cases hwx : w = x
        · rw [hzx, hwx]
        · subst hzx
          rw [Function.update_self, Option.some_inj] at hz
          rw [Function.update_of_ne hwx] at hw
          exact absurd (hz ▸ (h2 w q hw).1) (fun h => (mem_erase.1 h).1 rfl)
        · subst hwx
          rw [Function.update_self, Option.some_inj] at hw
          rw [Function.update_of_ne hzx] at hz
          exact absurd (hw ▸ (h2 z q hz).1) (fun h => (mem_erase.1 h).1 rfl)
        · rw [Function.update_of_ne hzx] at hz
          rw [Function.update_of_ne hwx] at hw
          exact h3 z w q hz hw
      · intro g hg
        by_cases hgp : g = p
        · exact Or.inr ⟨x, by rw [Function.update_self, hgp]⟩
        · rcases h4 g (mem_erase.2 ⟨hgp, hg⟩) with h | ⟨y, hy⟩
          · exact Or.inl h
          · have hyx : y ≠ x := fun e => by rw [e, hpx] at hy; exact absurd hy (by simp)
            exact Or.inr ⟨y, by rw [Function.update_of_ne hyx]; exact hy⟩
      · intro z q hzq g hg
        by_cases hzx : z = x
        · subst hzx
          rw [Function.update_self, Option.some_inj] at hzq
          subst hzq
          exact hpmax g (mem_of_mem_erase (h5 hg))
        · rw [Function.update_of_ne hzx] at hzq
          exact h6 z q hzq g hg
      · intro hne z hz
        by_cases hzx : z = x
        · subst hzx
          rw [Function.update_self]
          exact Option.some_ne_none p
        · rw [Function.update_of_ne hzx]
          exact h7 hne z ((List.mem_cons.1 hz).resolve_left hzx)
      · refine List.pairwise_cons.2 ⟨fun y hy q hq => ?_, h8.imp_of_mem fun {a b} ha hb hab => ?_⟩
        · have hyx : y ≠ x := fun e => hx (e ▸ hy)
          rw [Function.update_of_ne hyx] at hq
          exact ⟨p, Function.update_self _ _ _, hpmax q (mem_of_mem_erase (h2 y q hq).1)⟩
        · have hax : a ≠ x := fun e => hx (e ▸ ha)
          have hbx : b ≠ x := fun e => hx (e ▸ hb)
          intro q hq
          rw [Function.update_of_ne hbx] at hq
          obtain ⟨p', hp', hle⟩ := hab q hq
          exact ⟨p', by rw [Function.update_of_ne hax]; exact hp', hle⟩
    · rw [not_nonempty_iff_eq_empty] at hF
      subst hF
      exact ⟨fun _ => none, ∅, fun _ _ => rfl, by simp, by simp, by simp, subset_rfl, by simp,
        by simp, List.pairwise_of_forall fun _ _ q hq => absurd hq (by simp)⟩

end Greedy

/-! ### The allocation after the two rounds -/

section Draft

variable [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

-- The allocation that gives each agent `x` the bundle `B x` of a family of bundles.
noncomputable def ofBundles (B : ι → Finset γ) : γ → Option ι := by
  classical
  exact fun g => if hg : ∃ x, g ∈ B x then some hg.choose else none

-- The partial allocation of pairwise disjoint bundles gives each agent its bundle.
theorem bundle_ofBundles {B : ι → Finset γ} (hB : Pairwise fun x y => Disjoint (B x) (B y))
    (x : ι) : bundle (ofBundles B) (some x) = B x := by
  ext g
  have key : g ∈ bundle (ofBundles B) (some x) ↔ ofBundles B g = some x := by simp [bundle]
  rw [key, ofBundles]
  split_ifs with hg
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact hg.choose_spec
    · intro hx
      by_contra hne
      exact disjoint_left.1 (hB hne) hg.choose_spec hx
  · exact ⟨fun h => absurd h (by simp), fun hx => absurd ⟨x, hx⟩ hg⟩

-- A good is unallocated exactly when it lies in no bundle.
omit [Fintype γ] [DecidableEq ι] in
theorem ofBundles_eq_none {B : ι → Finset γ} {g : γ} :
    ofBundles B g = none ↔ ∀ x, g ∉ B x := by
  simp only [ofBundles]
  split_ifs with hg
  · exact ⟨fun h => absurd h (by simp), fun h => absurd hg (by push Not; exact h)⟩
  · push Not at hg
    exact ⟨fun _ => hg, fun _ => rfl⟩

-- Two distinct members of a list that is pairwise related are related one way or the other.
omit [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] in
theorem pairwise_or {R : ι → ι → Prop} {l : List ι} (h : l.Pairwise R) {a b : ι} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with hax | ha'
    · rcases List.mem_cons.1 hb with hbx | hb'
      · exact absurd (hax.trans hbx.symm) hab
      · subst hax
        exact Or.inl (h.1 b hb')
    · rcases List.mem_cons.1 hb with hbx | hb'
      · subst hbx
        exact Or.inr (h.1 a ha')
      · exact ih h.2 ha' hb'

-- The golden ratio is at least `3 / 2`.
theorem three_halves_le_goldenRatio : 3 / 2 ≤ φ := by
  have h := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_pos
  nlinarith [sq_nonneg (φ - 3 / 2)]

-- If `φ x < y`, then `x ≤ (φ - 1) y`.
theorem le_goldenRatio_sub_one_mul {x y : ℝ} (h : φ * x < y) : x ≤ (φ - 1) * y := by
  have := mul_le_mul_of_nonneg_left h.le goldenRatio_sub_one_nonneg
  rwa [← mul_assoc, goldenRatio_sub_one_mul, one_mul] at this

-- The allocation after the source's first two rounds: it is EF1, every agent accepts every
-- bundle, and every unallocated good is worth at most `φ - 1` times its own bundle to every agent.
theorem exists_draft {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g)
    (hm : Fintype.card ι ≤ Fintype.card γ) (g₀ : γ) :
    ∃ P : γ → Option ι, IsEF1 (setValue v) P ∧
      (∀ i j, Good v i (bundleValue v i (bundle P (some i))) (bundle P (some j))) ∧
      ∀ g, P g = none → ∀ i, v i g ≤ (φ - 1) * bundleValue v i (bundle P (some i)) := by
  classical
  obtain ⟨st, hst, hall⟩ := PState.exists_final hv hm g₀
  have hSnd : st.S.Nodup := (List.nodup_append.1 hst.nodup).2.1
  obtain ⟨pick, F', g1, g2, g3, g4, -, g6, g7, g8⟩ :=
    exists_greedy v st.S.reverse st.free (List.nodup_reverse.2 hSnd)
  let B : ι → Finset γ := fun x => insert (st.h x) (pick x).toFinset
  have hpick_free : ∀ x q, pick x = some q → ∀ y, st.h y ≠ q := fun x q hq y =>
    PState.mem_free.1 (g2 x q hq).1 y (hall y)
  have hdisj : Pairwise fun x y => Disjoint (B x) (B y) := by
    intro x y hxy
    rw [disjoint_left]
    intro g hgx hgy
    simp only [B, mem_insert, Option.mem_toFinset, Option.mem_def] at hgx hgy
    rcases hgx with rfl | hgx <;> rcases hgy with hgy | hgy
    · exact hxy (hst.inj x (hall x) y (hall y) hgy)
    · exact hpick_free y _ hgy x rfl
    · exact hpick_free x _ hgx y hgy.symm
    · exact hxy (g3 x y g hgx hgy)
  have hbP : ∀ x, bundle (ofBundles B) (some x) = B x := bundle_ofBundles hdisj
  have hLS : ∀ x, x ∈ st.L ∨ x ∈ st.S := fun x => List.mem_append.1 (hall x)
  have hpickS : ∀ x q, pick x = some q → x ∈ st.S := fun x q hq => by
    by_contra hx
    rw [g1 x (fun h => hx (List.mem_reverse.1 h))] at hq
    exact absurd hq (by simp)
  have hBnone : ∀ x, pick x = none → B x = {st.h x} := fun x hx => by simp [B, hx]
  have hBsome : ∀ x q, pick x = some q → B x = insert (st.h x) {q} := fun x q hx => by
    simp [B, hx]
  have hval : ∀ i x q, pick x = some q → bundleValue v i (B x) = v i (st.h x) + v i q :=
    fun i x q hx => by
      rw [hBsome x q hx, bundleValue, sum_insert (by simpa using hpick_free x q hx x),
        sum_singleton]
  have hown : ∀ i, v i (st.h i) ≤ bundleValue v i (B i) := fun i => by
    rw [← bundleValue_singleton v i]
    exact bundleValue_mono (hv i) (singleton_subset_iff.2 (mem_insert_self _ _))
  have hfree_le : ∀ i, ∀ g ∈ st.free, v i g ≤ v i (st.h i) := fun i g hg => by
    rcases hLS i with hi | hi
    · have := hst.big i hi g hg
      nlinarith [hv i g, Real.one_lt_goldenRatio]
    · exact hst.S_free i hi g hg
  have hS2 : st.S.Pairwise fun a b =>
      (v a (st.h b) ≤ v a (st.h a) ∧ v b (st.h a) ≤ φ * v b (st.h b)) ∧
        (∀ q, pick a = some q → ∃ p, pick b = some p ∧ v b q ≤ v b p) :=
    hst.S_S.and (List.pairwise_reverse.1 g8)
  refine ⟨ofBundles B, ?_, ?_, ?_⟩
  · -- EF1: remove the good of the first round.
    refine isEF1_iff.2 fun i j _ => ?_
    change ∃ g ∈ bundle (ofBundles B) (some j),
      bundleValue v i ((bundle (ofBundles B) (some j)).erase g) ≤
        bundleValue v i (bundle (ofBundles B) (some i))
    rw [hbP, hbP]
    refine ⟨st.h j, mem_insert_self _ _, ?_⟩
    cases hpj : pick j with
    | none =>
      rw [hBnone j hpj, erase_singleton, bundleValue_empty]
      exact bundleValue_nonneg (hv i) _
    | some q =>
      rw [hBsome j q hpj, erase_insert (by simpa using hpick_free j q hpj j),
        bundleValue_singleton]
      exact (hfree_le i q (g2 j q hpj).1).trans (hown i)
  · intro i j
    rw [hbP, hbP]
    cases hpj : pick j with
    | none => exact Or.inl (by rw [hBnone j hpj, card_singleton])
    | some q =>
      have hjS := hpickS j q hpj
      have hcard : (B j).card = 2 := by
        rw [hBsome j q hpj, card_insert_of_notMem (by simpa using hpick_free j q hpj j),
          card_singleton]
      by_cases hij : i = j
      · subst hij
        exact good_of_le (bundleValue_nonneg (hv i) _) le_rfl
      rcases hLS i with hiL | hiS
      · -- An agent of `L`: its good beats `h j` and is worth more than `φ` times `q`.
        have h1 := hst.L_S i hiL j hjS
        have h2 := le_goldenRatio_sub_one_mul (hst.big i hiL q (g2 j q hpj).1)
        refine Or.inr (Or.inl ?_)
        rw [hval i j q hpj]
        have h3 := hown i
        have h4 := hv i (st.h i)
        nlinarith [Real.goldenRatio_pos]
      · rcases pairwise_or hS2 hiS hjS hij with ⟨⟨h1, -⟩, -⟩ | ⟨⟨-, h1⟩, h2⟩
        · -- `i` settled before `j`: both goods of `j` are worth at most `h i` to `i`.
          refine Or.inr (Or.inr ⟨hcard, fun g hg => ?_⟩)
          rw [hBsome j q hpj, mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact h1.trans (hown i)
          · exact (hst.S_free i hiS g (g2 j g hpj).1).trans (hown i)
        · -- `j` settled before `i`, so `i` picked before `j` in the second round.
          obtain ⟨p, hpi, hqp⟩ := h2 q hpj
          refine Or.inr (Or.inl ?_)
          rw [hval i j q hpj, hval i i p hpi]
          nlinarith [hv i p, hv i (st.h i), Real.one_lt_goldenRatio]
  · intro g hg i
    rw [ofBundles_eq_none] at hg
    have hgfree : g ∈ st.free :=
      PState.mem_free.2 fun x _ hx => hg x (hx ▸ mem_insert_self _ _)
    have hgF' : g ∈ F' :=
      (g4 g hgfree).resolve_right fun ⟨x, hx⟩ => hg x (by simp [B, hx])
    rw [hbP]
    rcases hLS i with hiL | hiS
    · exact (le_goldenRatio_sub_one_mul (hst.big i hiL g hgfree)).trans
        (mul_le_mul_of_nonneg_left (hown i) goldenRatio_sub_one_nonneg)
    · obtain ⟨p, hpi⟩ := Option.ne_none_iff_exists'.1
        (g7 ⟨g, hgF'⟩ i (List.mem_reverse.2 hiS))
      have h1 := g6 i p hpi g hgF'
      have h2 := hst.S_free i hiS g hgfree
      rw [hval i i p hpi]
      nlinarith [three_halves_le_goldenRatio, hv i g]

end Draft

/-! ### Envy-cycle elimination from the draft -/

section Existence

variable [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

-- An EF1 allocation of all the goods in which every agent accepts every bundle.
omit [Fintype ι] in
theorem exists_isEF1_good [Finite ι] [Nonempty ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X : γ → ι, IsEF1 v X ∧ ∀ i j, Good v i (value v X i) (bundle X j) := by
  classical
  have := Fintype.ofFinite ι
  by_cases hm : Fintype.card ι ≤ Fintype.card γ
  · -- The source's algorithm: the draft, then envy-cycle elimination on the remaining goods.
    have : Nonempty γ := Fintype.card_pos_iff.1 (Fintype.card_pos.trans_le hm)
    obtain ⟨P, hP1, hP2, hP3⟩ := exists_draft hv hm (Classical.arbitrary γ)
    set goods := (univ.filter fun g => P g = none).toList with hgoods
    have hmem : ∀ g, g ∈ goods ↔ P g = none := fun g => by simp [hgoods]
    obtain ⟨B, r, hr⟩ := exists_run (setValue v) goods P (nodup_toList _)
      (fun g hg => (hmem g).1 hg)
    obtain ⟨hB1, hB2, -⟩ := hr.spec (fun i _ _ h => bundleValue_mono (hv i) h) hP1
    have hinv := inv_run hv hr (c := fun i => bundleValue v i (bundle P (some i)))
      (fun g hg i => hP3 g ((hmem g).1 hg) i) ⟨fun i => le_rfl, hP2⟩
    have htot : ∀ g, (B g).isSome := fun g => by
      rcases h : B g with _ | x
      · obtain ⟨h1, h2⟩ := (hB2 g).1 h
        exact absurd ((hmem g).2 h1) h2
      · rfl
    let X : γ → ι := fun g => (B g).get (htot g)
    have hXb : ∀ i, bundle X i = bundle B (some i) := fun i => by
      ext g
      simp only [bundle, mem_filter, mem_univ, true_and, X]
      exact ⟨fun h => by rw [← h]; simp, fun h => by simp [h]⟩
    refine ⟨X, fun i j hj => ?_, fun i j => ?_⟩
    · rw [hXb] at hj ⊢
      obtain ⟨g, hg, hle⟩ := (isEF1_iff.1 hB1) i j hj
      exact ⟨g, hg, by rw [value, hXb]; exact hle⟩
    · rw [value, hXb, hXb]
      exact hinv.2 i j
  · -- Fewer goods than agents: give the goods to distinct agents.
    push Not at hm
    obtain ⟨e⟩ : Nonempty (γ ↪ ι) := Function.Embedding.nonempty_of_card_le hm.le
    have hcard : ∀ j, (bundle e j).card ≤ 1 := fun j => by
      rw [card_le_one]
      intro a ha b hb
      simp only [bundle, mem_filter, mem_univ, true_and] at ha hb
      exact e.injective (ha.trans hb.symm)
    refine ⟨e, fun i j hj => ?_, fun i j => Or.inl (hcard j)⟩
    obtain ⟨g, hg⟩ := hj
    refine ⟨g, hg, ?_⟩
    have : (bundle e j).erase g = ∅ := by
      rw [← card_eq_zero, card_erase_of_mem hg]
      have := hcard j
      omega
    rw [this, bundleValue_empty]
    exact bundleValue_nonneg (hv i) _

end Existence

end MathlibExt.GameTheory.FairDivision.GoldenRatioEFX

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.GoldenRatioEFX

open Finset Indivisible
open scoped goldenRatio

variable {ι γ : Type*}

/-- **EF1, (φ − 1)-EFX and 2/(φ + 2)-GMMS allocations for additive valuations.** Let the agents form
a finite nonempty type and the goods a finite type, let each agent $i$ value each set $B$ of goods
additively, as $v_i(B) = \sum_{g \in B} v_i(g)$ with $v_i(g) \ge 0$, and let
$\varphi = (1 + \sqrt 5) / 2$ be the golden ratio. There is an allocation $X$ of all the goods,
giving each good $g$ to the agent $X(g)$, so that agent $i$ receives $X_i = \{g : X(g) = i\}$,
such that

1. $X$ is EF1: for all agents $i$, $j$ with $X_j$ nonempty,
   $v_i(X_j \setminus \{g\}) \le v_i(X_i)$ for some $g \in X_j$;
2. $X$ is $(\varphi - 1)$-EFX: $(\varphi - 1)\, v_i(X_j \setminus \{g\}) \le v_i(X_i)$ for all
   agents $i$, $j$ and every $g \in X_j$;
3. $X$ is $\tfrac{2}{\varphi + 2}$-GMMS: $\tfrac{2}{\varphi + 2}\, \mu_i^S(X) \le v_i(X_i)$ for
   every finite set $S$ of agents and every $i \in S$, where $\mu_i^S(X)$, the maximin share of
   $i$ restricted to $S$, is the maximum over the partitions $(P_k)_{k \in S}$ of
   $\bigcup_{k \in S} X_k$ into $\lvert S\rvert$ bundles indexed by $S$, some of which may be
   empty, of $\min_{k \in S} v_i(P_k)$.

Source's version: Amanatidis, Markakis and Ntokos give a polynomial-time algorithm,
Draft-and-Eliminate, and prove that its output has these three properties; the running time is
not stated here. The algorithm needs a good for each agent; for fewer goods than agents, their
Theorem 5.1 gives each good to a distinct agent and proves the allocation groupwise maximin share
fair, which they note implies EFX.

Source: G. Amanatidis, E. Markakis and A. Ntokos, *Multiple birds with one stone: beating 1/2 for
EFX and GMMS via envy cycle elimination*, Proceedings of the AAAI Conference on Artificial
Intelligence 34(2) (2020), 1790–1797, and Theoretical Computer Science 841 (2020), 94–109;
numbering of arXiv:1909.07650v2 (the version read): Main Theorem (p. 2), Algorithm 3 and
Proposition 4.3 (pp. 7 and 10), Theorem 4.4 (pp. 10–11), Theorem 4.6 (pp. 11–12), and Section 5
and Theorem 5.1 (pp. 15–16). -/
theorem exists_isEF1_approxEFX_gmms [Finite ι] [Nonempty ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X : γ → ι, IsEF1 v X ∧
      (∀ i j, ∀ g ∈ bundle X j, (φ - 1) * bundleValue v i ((bundle X j).erase g) ≤
        value v X i) ∧
      IsAlphaGMMS v X (2 / (φ + 2)) := by
  obtain ⟨X, h1, h2⟩ := exists_isEF1_good hv
  exact ⟨X, h1, fun i j g hg => (h2 i j).efx (hv i) (bundleValue_nonneg (hv i) _) hg,
    isAlphaGMMS_of_good hv h2⟩

end MathlibExt.GameTheory.FairDivision.GoldenRatioEFX

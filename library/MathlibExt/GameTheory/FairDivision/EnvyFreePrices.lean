/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney
import MathlibExt.GameTheory.MechanismDesign.CyclicImplementability
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# Envy-free prices for a utilitarian assignment

In a fair-division problem with money (`Problem`), every utilitarian assignment has contributions
that split the cost and are envy-free, and under the qualification condition they can be chosen
so that no player pays more than her bid for her own bundle.

The contributions come from potentials: weight the edge from player `j` to player `i` by
`b i (B i) - b i (B j)`, how much more `i` bids for her own bundle than for `j`'s. Along a cycle of
distinct players, rotating the bundles is a permutation of the players, so the rotated assignment
is admissible and utilitarianism makes the cycle's weight nonnegative; every closed path then has
nonnegative weight, and the path potentials (`pathPotential`) give envy-free prices, shifted to sum
to the cost. Under the qualification condition, the discounts `b i (B i) - c i`, shifted so that the
smallest is `0`, sum to at most the surplus over the cost, and the rest of the surplus is shared
equally.

## Main results

* `Problem.exists_envyFree_of_isUtilitarian`: envy-free contributions for a utilitarian assignment,
  and, under the qualification condition, envy-free contributions not exceeding the bids.

The permuted assignment `Assignment.permute`, the edge weight `Problem.envyWeight`, the bound
`Problem.sum_bid_permute_le` (a utilitarian assignment does not lose bids under any permutation of
its bundles) and private lemmas are helpers, with `--` comments.

## References

* C.-J. Haake, M. G. Raith and F. E. Su, "Bidding for envy-freeness: A procedural approach to
  n-player fair-division problems", *Social Choice and Welfare* 19 (2002), 723–749,
  https://doi.org/10.1007/s003550100149: Sections 3–5; read in the published version hosted by
  Harvey Mudd College.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney

open Finset MechanismDesign.SocialChoiceMonotonicity

namespace Assignment

variable {n : ℕ} {K : Type*}

-- The assignment that gives player `i` the bundle of player `σ i`.
@[nolint docBlame]
def permute (B : Assignment n K) (σ : Equiv.Perm (Fin n)) : Assignment n K where
  bundle i := B.bundle (σ i)
  pairwise_disjoint _ _ hij := B.pairwise_disjoint (σ.injective.ne hij)
  iUnion_bundle := by
    rw [← B.iUnion_bundle]
    exact σ.surjective.iUnion_comp B.bundle

end Assignment

namespace Problem

variable {n : ℕ} {K : Type*} (P : Problem n K)

-- The weight `b i (B i) - b i (B j)` of the edge from player `j` to player `i`.
@[nolint docBlame]
def envyWeight (B : Assignment n K) (j i : Fin n) : ℝ :=
  P.bid i (B.bundle i) - P.bid i (B.bundle j)

-- A utilitarian assignment does not lose bids under any permutation of its bundles.
theorem sum_bid_permute_le {B : Assignment n K} (hB : P.IsUtilitarian B)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, P.bid i (B.bundle (σ i)) ≤ ∑ i, P.bid i (B.bundle i) :=
  hB.2 _ (P.perm_mem B hB.1 σ (B.permute σ) fun _ => rfl)

-- A cycle of distinct players has nonnegative weight.
private theorem cycle_nonneg {B : Assignment n K} (hB : P.IsUtilitarian B) (m : ℕ)
    (g : ℕ → Fin n) (hg : g m = g 0) (hinj : Function.Injective (fun a : Fin m => g a.val)) :
    0 ≤ ∑ r ∈ Finset.range m, P.envyWeight B (g r) (g (r + 1)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set e : Fin (k + 1) → Fin n := fun a => g a.val with he
  let f : Fin (k + 1) ≃ Set.range e := Equiv.ofInjective e hinj
  let σ : Equiv.Perm (Fin n) := Equiv.Perm.extendDomain (finRotate (k + 1)).symm f
  have hσ_out : ∀ x, x ∉ Set.range e → σ x = x := fun x hx =>
    Equiv.Perm.extendDomain_apply_not_subtype _ _ hx
  have hσ_in : ∀ a, σ (e a) = e ((finRotate (k + 1)).symm a) := by
    intro a
    have h := Equiv.Perm.extendDomain_apply_image (finRotate (k + 1)).symm f a
    simpa [f, Equiv.ofInjective_apply] using h
  have h0 : 0 ≤ ∑ i, (P.bid i (B.bundle i) - P.bid i (B.bundle (σ i))) := by
    rw [Finset.sum_sub_distrib]
    linarith [P.sum_bid_permute_le hB σ]
  have hsupp : ∑ i, (P.bid i (B.bundle i) - P.bid i (B.bundle (σ i))) =
      ∑ a : Fin (k + 1), (P.bid (e a) (B.bundle (e a)) - P.bid (e a) (B.bundle (σ (e a)))) := by
    have h1 : ∑ i ∈ Finset.univ.map ⟨e, hinj⟩,
        (P.bid i (B.bundle i) - P.bid i (B.bundle (σ i))) =
        ∑ i, (P.bid i (B.bundle i) - P.bid i (B.bundle (σ i))) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hx' : x ∉ Set.range e := by
        rintro ⟨a, rfl⟩
        exact hx (Finset.mem_map_of_mem _ (Finset.mem_univ a))
      simp [hσ_out x hx']
    rw [← h1, Finset.sum_map]
    rfl
  rw [hsupp] at h0
  simp only [hσ_in] at h0
  rw [← Equiv.sum_comp (finRotate (k + 1))] at h0
  simp only [Equiv.symm_apply_apply] at h0
  have hrot : ∀ a : Fin (k + 1), e (finRotate (k + 1) a) = g (a.val + 1) := by
    intro a
    simp only [he]
    rw [coe_finRotate]
    split_ifs with h
    · subst h
      simp [hg]
    · rfl
  simp only [hrot] at h0
  rw [Finset.sum_range]
  simpa [envyWeight, he] using h0

-- Every closed path of players has nonnegative weight.
private theorem closedPath_nonneg {B : Assignment n K} (hB : P.IsUtilitarian B) (m : ℕ)
    (c : Fin (m + 1) → Fin n) (hc : c (Fin.last m) = c 0) :
    0 ≤ ∑ j : Fin m, P.envyWeight B (c j.castSucc) (c j.succ) := by
  let g (r : ℕ) : Fin n := if hr : r < m + 1 then c ⟨r, hr⟩ else c 0
  have hval (j : Fin (m + 1)) : g j.val = c j := dite_eq_left j.isLt
  have hg : g m = g 0 := (hval (Fin.last m)).trans (hc.trans (hval 0).symm)
  have h := nonneg_of_injective_cycles (P.envyWeight B) (P.cycle_nonneg hB) m g hg
  rw [Finset.sum_range] at h
  change 0 ≤ ∑ j : Fin m, P.envyWeight B (g j.castSucc.val) (g j.succ.val) at h
  simpa only [hval] using h

-- Envy-free contributions for a utilitarian assignment.
private theorem exists_envyFree {B : Assignment n K} (hB : P.IsUtilitarian B) :
    ∃ c : P.Contributions, P.IsEnvyFree B c := by
  have hn : (0 : ℝ) < n := by
    have := P.one_le
    exact_mod_cast this
  obtain ⟨p, hp⟩ := pathPotential (P.envyWeight B) ⟨0, P.one_le⟩ (P.closedPath_nonneg hB)
  let s := (P.cost - ∑ i, p i) / n
  refine ⟨⟨fun i => p i + s, ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [s]
    field_simp
    ring
  · intro i j
    have h := hp j i
    simp only [envyWeight] at h
    simp only [utility]
    linarith

/-- **Envy-free prices for a utilitarian assignment.** Consider a fair-division problem with money:
players $1, \dots, n$ with $n \ge 1$, a finite set $K$ of objects, a nonempty set of admissible
assignments $(B_1, \dots, B_n)$ of pairwise disjoint bundles covering $K$, closed under permuting
the bundles among the players, bids $b_i(S)$ of each player $i$ for each bundle $S$, and a total
cost $C$. Let $(B_1, \dots, B_n)$ be a utilitarian assignment: it is admissible and maximizes
$\sum_i b_i(B_i)$ over the admissible assignments. Then:

1. there are contributions $c_1, \dots, c_n$ with $\sum_i c_i = C$ that are envy-free for
   $(B_1, \dots, B_n)$, that is, $b_i(B_j) - c_j \le b_i(B_i) - c_i$ for all players $i$ and $j$;
2. if moreover $(B_1, \dots, B_n)$ satisfies the qualification condition,
   $C \le \sum_j b_i(B_j)$ for every player $i$, there are contributions $c_1, \dots, c_n$ with
   $\sum_i c_i = C$ that are envy-free for $(B_1, \dots, B_n)$ and satisfy $c_i \le b_i(B_i)$
   for every player $i$.

Source: derived here, for the outcome of the compensation procedure of C.-J. Haake, M. G. Raith
and F. E. Su, "Bidding for envy-freeness: A procedural approach to n-player fair-division
problems", *Social Choice and Welfare* 19 (2002), 723–749 (read in the published version hosted by
Harvey Mudd College), Section 3 (pp. 728–729), Section 4, Lemmas 1 and 2 and Theorems 1, 2 and 4
(pp. 731–737), and Section 5 (p. 737), which is stated there for the contributions the procedure
produces from the bids for a utilitarian assignment, with the second part under the qualification
condition (its Assumption 3). -/
theorem exists_envyFree_of_isUtilitarian {B : Assignment n K} (hB : P.IsUtilitarian B) :
    (∃ c : P.Contributions, P.IsEnvyFree B c) ∧
      (P.SatisfiesQualification B →
        ∃ c : P.Contributions, P.IsEnvyFree B c ∧ ∀ i, c.amount i ≤ P.bid i (B.bundle i)) := by
  refine ⟨P.exists_envyFree hB, fun hq => ?_⟩
  obtain ⟨c, hc⟩ := P.exists_envyFree hB
  have hn : (0 : ℝ) < n := by
    have := P.one_le
    exact_mod_cast this
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, P.one_le⟩, Finset.mem_univ _⟩
  let d : Fin n → ℝ := fun i => P.bid i (B.bundle i) - c.amount i
  obtain ⟨r, -, hr⟩ := Finset.exists_min_image Finset.univ d hne
  let d' : Fin n → ℝ := fun i => d i - d r
  have hd' : ∀ i, 0 ≤ d' i := fun i => sub_nonneg.mpr (hr i (Finset.mem_univ i))
  have henvy : ∀ j, d' j ≤ P.bid j (B.bundle j) - P.bid r (B.bundle j) := by
    intro j
    have h := hc r j
    simp only [utility] at h
    simp only [d', d]
    linarith
  have hbound : ∑ j, d' j ≤ ∑ j, P.bid j (B.bundle j) - P.cost := by
    have hq' : P.cost ≤ ∑ j, P.bid r (B.bundle j) := hq r
    calc ∑ j, d' j ≤ ∑ j, (P.bid j (B.bundle j) - P.bid r (B.bundle j)) :=
          Finset.sum_le_sum fun j _ => henvy j
      _ = ∑ j, P.bid j (B.bundle j) - ∑ j, P.bid r (B.bundle j) := Finset.sum_sub_distrib _ _
      _ ≤ ∑ j, P.bid j (B.bundle j) - P.cost := by linarith
  let t := (∑ j, P.bid j (B.bundle j) - P.cost - ∑ j, d' j) / n
  have ht : 0 ≤ t := div_nonneg (by linarith) hn.le
  refine ⟨⟨fun i => P.bid i (B.bundle i) - d' i - t, ?_⟩, ?_, fun i => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [t]
    field_simp
    ring
  · intro i j
    have h := hc i j
    simp only [utility] at h ⊢
    simp only [d', d]
    linarith
  · linarith [hd' i]

end Problem

end MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney

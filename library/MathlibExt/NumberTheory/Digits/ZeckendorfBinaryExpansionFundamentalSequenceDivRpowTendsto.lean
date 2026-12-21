/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.Digits.BinaryFundamentalSequence
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryRank
public import MathlibExt.NumberTheory.Digits.ZeckendorfBlockCountRecurrence
public import MathlibExt.NumberTheory.Digits.ZeckendorfFundamentalSequence
public import MathlibExt.NumberTheory.Digits.ZeckendorfMaxBlockScaling
public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockCount
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockLex
public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
public import MathlibExt.NumberTheory.Digits.ZeckendorfClosureUnitReduction
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionZeckendorfCollectionSubsetIff
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLimsupZeckendorfBinaryCountDivRpow
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Growth of fundamental sequences of periodic Zeckendorf collections

This module proves `MetaMathlibExt.fundamentalSequence_div_rpow_tendsto` (Chang, *Distribution of
Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25, Theorem 7).

Write `L = (e_1, …, e_N)` and `a_t = e_{(t mod N) + 1}`. The proof has three steps.

* The elements of the periodic collection supported below `n` are `θ^{n+1}` and the functions that
  agree with `θ^{n+1}` above some index `k`, are smaller at `k`, and lie in the collection below
  `k`. Their values are exactly `0, …, eval_H(θ^{n+1})`, and `Finsupp.single n 1` is in the
  collection. So every bijective `H` satisfies `H_n = 1 + ∑_{t<n} a_t H_{n-1-t}`.
* So `H_{m+N} = ∑_{t<N} e_{t+1} H_{m+N-1-t} + H_m`. If `y ∈ (0, 1)` satisfies
  `∑_{t<N} e_{t+1} y^{t+1} + y^N = 1`, then `H_n y^n` is a convex combination of the previous `N`
  values with positive weight on the last one. The oscillation over windows of length `N` then
  shrinks geometrically, so `H_n y^n` converges geometrically to some `α > 0`.
* Let `t_0` be the first index where the digit sequences of `L` and `L'` differ. Comparing
  `θ_L^{n+1}` with `θ_{L'}^{n+1}` in the larger collection and letting `n → ∞` shows that `y'`,
  the root for `L'`, satisfies `∑_{t<N} e_{t+1} y'^{t+1} + y'^N < 1`, hence `y' < y`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem theta_apply (L : List ℕ) (m j : ℕ) :
    periodicTheta L m j = if j < m then L.getD ((m - 1 - j) % L.length) 0 else 0 := by
  classical
  simp [periodicTheta, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

private theorem theta_top (L : List ℕ) {m : ℕ} (hm : 1 ≤ m) :
    periodicTheta L m (m - 1) = L.getD 0 0 := by
  rw [theta_apply, ite_eq_left (by omega), show m - 1 - (m - 1) = 0 by omega, Nat.zero_mod]

private theorem theta_ge (L : List ℕ) {m j : ℕ} (hj : m ≤ j) : periodicTheta L m j = 0 := by
  rw [theta_apply, ite_eq_right (by omega)]

private theorem block_eq {L : List ℕ} {ζ : ℕ →₀ ℕ} {lo m j : ℕ}
    (h : IsLBlock L ζ lo m) (hj : lo < j) : ζ j = periodicTheta L m j := by
  rcases h.2.2 with ⟨_, rfl⟩ | ⟨hfilter, _, _⟩
  · rfl
  · simpa only [Finsupp.filter_apply, ite_eq_left hj] using DFunLike.congr_fun hfilter j

private theorem block_zero {L : List ℕ} {ζ : ℕ →₀ ℕ} {lo m j : ℕ}
    (h : IsLBlock L ζ lo m) (hj : j < lo ∨ m ≤ j) : ζ j = 0 := by
  rcases hj with hjlo | hju
  · rcases h.2.2 with ⟨rfl, _⟩ | ⟨_, _, hfilter⟩
    · omega
    · simpa only [Finsupp.filter_apply, ite_eq_left hjlo, Finsupp.zero_apply] using
        DFunLike.congr_fun hfilter j
  · rw [block_eq h (h.2.1.trans_le hju), theta_ge L hju]

private theorem listSum_apply (l : List ((ℕ →₀ ℕ) × ℕ × ℕ)) (i : ℕ) :
    (l.map Prod.fst).sum i = (l.map fun b => b.1 i).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

private theorem le_listSum {l : List ((ℕ →₀ ℕ) × ℕ × ℕ)} {b : (ℕ →₀ ℕ) × ℕ × ℕ} (hb : b ∈ l)
    (i : ℕ) : b.1 i ≤ (l.map Prod.fst).sum i := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · have := ih hb
      omega

private theorem block_mem {L : List ℕ} {ζ : ℕ →₀ ℕ} {lo m : ℕ} (h : IsLBlock L ζ lo m) :
    ζ ∈ periodicZeckendorfCollection L :=
  ⟨[(ζ, lo, m)], by simpa using h, by simp, by simp⟩

private theorem decomp {L : List ℕ} (he : L.getD 0 0 ≠ 0) {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ periodicZeckendorfCollection L) {n : ℕ} (hn : 1 ≤ n)
    (hsupp : ∀ i, n ≤ i → μ i = 0) :
    μ = periodicTheta L n ∨ ∃ k < n, (∀ i, k < i → μ i = periodicTheta L n i) ∧
      μ k < periodicTheta L n k ∧ μ.filter (· < k) ∈ periodicZeckendorfCollection L := by
  obtain ⟨bl, hval, hpw, rfl⟩ := hμ
  by_cases hex : ∃ b ∈ bl, b.2.1 ≤ n - 1 ∧ n - 1 < b.2.2
  · obtain ⟨⟨ζ, lo, m⟩, hb, hlo, hm⟩ := hex
    have hB := hval _ hb
    simp only at hlo hm hB
    have hle := le_listSum hb
    simp only at hle
    have hmn : m = n := by
      by_contra hne
      have h1 : ζ (m - 1) = L.getD 0 0 := by
        rw [block_eq hB (by omega), theta_top L (by omega)]
      have h2 := hle (m - 1)
      rw [hsupp (m - 1) (by omega), h1] at h2
      omega
    rw [hmn] at hB
    have hperm := List.perm_cons_erase hb
    have hsum : (bl.map Prod.fst).sum = ζ + ((bl.erase (ζ, lo, m)).map Prod.fst).sum := by
      rw [(hperm.map Prod.fst).sum_eq]
      simp
    have hpw' := (hperm.pairwise_iff (fun h => Or.symm h)).1 hpw
    have hrestE : ((bl.erase (ζ, lo, m)).map Prod.fst).sum ∈ periodicZeckendorfCollection L :=
      ⟨bl.erase (ζ, lo, m), fun b hb' => hval b (List.mem_of_mem_erase hb'),
        hpw.sublist List.erase_sublist, rfl⟩
    have hrest0 : ∀ i, lo ≤ i → ((bl.erase (ζ, lo, m)).map Prod.fst).sum i = 0 := by
      intro i hi
      rw [listSum_apply]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hx
      have hdisj := (List.pairwise_cons.1 hpw').1 b hb'
      have hbB := hval b (List.mem_of_mem_erase hb')
      simp only at hdisj
      rcases hdisj with h | h
      · by_cases hib : i < b.2.1
        · exact block_zero hbB (Or.inl hib)
        · have := le_listSum (List.mem_of_mem_erase hb') i
          rw [hsupp i (by omega)] at this
          omega
      · exact block_zero hbB (Or.inr (by omega))
    have hμi : ∀ i, (bl.map Prod.fst).sum i =
        ζ i + ((bl.erase (ζ, lo, m)).map Prod.fst).sum i := fun i => by
      rw [hsum]
      rfl
    rcases hB.2.2 with ⟨rfl, hζ⟩ | ⟨_, hlt, _⟩
    · left
      ext i
      rw [hμi, hrest0 i (Nat.zero_le _), add_zero, hζ]
    · right
      refine ⟨lo, hB.2.1, fun i hi => ?_, ?_, ?_⟩
      · rw [hμi, hrest0 i hi.le, add_zero, block_eq hB hi]
      · rw [hμi, hrest0 lo le_rfl, add_zero]
        exact hlt
      · convert hrestE using 1
        ext i
        rw [Finsupp.filter_apply]
        split_ifs with h
        · rw [hμi, block_zero hB (Or.inl h), zero_add]
        · rw [hrest0 i (by omega)]
  · have hn1 : (bl.map Prod.fst).sum (n - 1) = 0 := by
      rw [listSum_apply]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      apply block_zero (hval b hb)
      by_contra hc
      exact hex ⟨b, hb, by omega, by omega⟩
    right
    refine ⟨n - 1, by omega, fun i hi => ?_, ?_, ?_⟩
    · rw [hsupp i (by omega), theta_ge L (by omega)]
    · rw [hn1, theta_top L hn]
      exact Nat.pos_of_ne_zero he
    · have hfeq : (bl.map Prod.fst).sum.filter (· < n - 1) = (bl.map Prod.fst).sum := by
        ext i
        rw [Finsupp.filter_apply]
        split_ifs with h
        · rfl
        · rcases (show i = n - 1 ∨ n ≤ i by omega) with rfl | h'
          · exact hn1.symm
          · exact (hsupp i h').symm
      rw [hfeq]
      exact ⟨bl, hval, hpw, rfl⟩

private theorem eval_add (H : ℕ → ℕ) (a b : ℕ →₀ ℕ) :
    zeckendorfEval H (a + b) = zeckendorfEval H a + zeckendorfEval H b := by
  unfold zeckendorfEval
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem eval_single (H : ℕ → ℕ) (i c : ℕ) :
    zeckendorfEval H (Finsupp.single i c) = c * H i := by
  simp [zeckendorfEval]

private theorem eval_zero (H : ℕ → ℕ) : zeckendorfEval H 0 = 0 := by
  simp [zeckendorfEval]

private theorem eval_sum (H : ℕ → ℕ) (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) :
    zeckendorfEval H (∑ i ∈ s, f i) = ∑ i ∈ s, zeckendorfEval H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

private theorem term_le_eval (H : ℕ → ℕ) (μ : ℕ →₀ ℕ) (i : ℕ) :
    μ i * H i ≤ zeckendorfEval H μ := by
  unfold zeckendorfEval
  by_cases h : μ i = 0
  · simp [h]
  · rw [Finsupp.sum]
    exact Finset.single_le_sum (f := fun k => μ k * H k) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 h)

private theorem split3 (μ : ℕ →₀ ℕ) (k : ℕ) :
    μ = μ.filter (k < ·) + Finsupp.single k (μ k) + μ.filter (· < k) := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
  rcases lt_trichotomy k i with h | rfl | h
  · rw [ite_eq_left h, ite_eq_right h.ne, ite_eq_right (by omega)]
    simp
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right h.ne', ite_eq_left h]
    simp

private theorem eval_theta (L : List ℕ) (H : ℕ → ℕ) (n : ℕ) :
    zeckendorfEval H (periodicTheta L n) =
      ∑ t ∈ Finset.range n, L.getD (t % L.length) 0 * H (n - 1 - t) := by
  rw [periodicTheta, eval_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [eval_single, show n - 1 - (n - 1 - t) = t by omega]

private theorem bound {L : List ℕ} (he : L.getD 0 0 ≠ 0) (H : ℕ → ℕ) (n : ℕ) :
    (∀ k < n, H k = zeckendorfEval H (periodicTheta L k) + 1) →
    ∀ μ ∈ periodicZeckendorfCollection L, (∀ i, n ≤ i → μ i = 0) →
      zeckendorfEval H μ ≤ zeckendorfEval H (periodicTheta L n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hH μ hμ hsupp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : μ = 0 := by
      ext i
      exact hsupp i (Nat.zero_le _)
    subst this
    rw [eval_zero]
    exact Nat.zero_le _
  rcases decomp he hμ hn hsupp with h | ⟨k, hk, hagree, hlt, hmem⟩
  · rw [h]
  · have hν := ih k hk (fun j hj => hH j (hj.trans hk)) _ hmem (fun i hi => by
      rw [Finsupp.filter_apply, ite_eq_right (by omega)])
    have hHk := hH k hk
    have hf : μ.filter (k < ·) = (periodicTheta L n).filter (k < ·) := by
      ext i
      simp only [Finsupp.filter_apply]
      split_ifs with h
      · exact hagree i h
      · rfl
    have e1 := congrArg (zeckendorfEval H) (split3 μ k)
    have e2 := congrArg (zeckendorfEval H) (split3 (periodicTheta L n) k)
    rw [eval_add, eval_add, eval_single, hf] at e1
    rw [eval_add, eval_add, eval_single] at e2
    have hmul : μ k * H k + H k ≤ periodicTheta L n k * H k := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hlt
    omega

private theorem small_mem {L : List ℕ} {H : ℕ → ℕ} (hmono : StrictMono H)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ) {k x : ℕ}
    (hx : x < H k) : ∃ ν ∈ periodicZeckendorfCollection L, (∀ i, k ≤ i → ν i = 0) ∧
      zeckendorfEval H ν = x := by
  obtain ⟨ν, hν, rfl⟩ := hbij.surjOn (Set.mem_univ x)
  refine ⟨ν, hν, fun i hi => ?_, rfl⟩
  by_contra h
  have h1 := term_le_eval H ν i
  have h2 : H k ≤ H i := hmono.monotone hi
  have h3 : H i ≤ ν i * H i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
  omega

private theorem sum_filter_eq {l : List ((ℕ →₀ ℕ) × ℕ × ℕ)}
    (p : (ℕ →₀ ℕ) × ℕ × ℕ → Bool) (h : ∀ b ∈ l, p b = false → b.1 = 0) :
    ((l.filter p).map Prod.fst).sum = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have ih' := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    by_cases hb : p b = true
    · simp [List.filter_cons_of_pos hb, ih']
    · rw [List.filter_cons_of_neg hb]
      simp [ih', h b List.mem_cons_self (by simpa using hb)]

private theorem add_block {L : List ℕ} (he : L.getD 0 0 ≠ 0) {ζ : ℕ →₀ ℕ} {j n : ℕ}
    (hζ : IsLBlock L ζ j n) {ν : ℕ →₀ ℕ} (hν : ν ∈ periodicZeckendorfCollection L)
    (hsupp : ∀ i, j ≤ i → ν i = 0) : ζ + ν ∈ periodicZeckendorfCollection L := by
  obtain ⟨bl, hval, hpw, rfl⟩ := hν
  have hz : ∀ b ∈ bl, ¬ (b.2.2 ≤ j) → b.1 = 0 := by
    intro b hb hbj
    have hB := hval b hb
    have hle := le_listSum hb
    have hlo : j ≤ b.2.1 := by
      by_contra hlo
      have h1 : b.1 (b.2.2 - 1) = L.getD 0 0 := by
        rw [block_eq hB (by omega), theta_top L (by omega)]
      have h2 := hle (b.2.2 - 1)
      rw [hsupp _ (by omega), h1] at h2
      omega
    ext i
    by_cases hi : b.2.1 ≤ i
    · have := hle i
      rw [hsupp i (by omega)] at this
      simpa using this
    · exact block_zero hB (Or.inl (by omega))
  refine ⟨(ζ, j, n) :: bl.filter (fun b => b.2.2 ≤ j), ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hζ
    · exact hval b (List.mem_filter.1 hb).1
  · refine List.Pairwise.cons ?_ (hpw.filter _)
    intro b hb
    right
    simpa using (List.mem_filter.1 hb).2
  · simp only [List.map_cons, List.sum_cons]
    rw [sum_filter_eq]
    intro b hb hpb
    exact hz b hb (by simpa using hpb)

private theorem single_mem {L : List ℕ} (he : L.getD 0 0 ≠ 0) (n : ℕ) :
    Finsupp.single n 1 ∈ periodicZeckendorfCollection L := by
  classical
  have htop : periodicTheta L (n + 1) n = L.getD 0 0 := theta_top L (m := n + 1) (by omega)
  set S := (Finset.range (n + 1)).filter
      (fun i => Finsupp.single n 1 i < periodicTheta L (n + 1) i) with hSdef
  by_cases hS : S.Nonempty
  · set lo := S.max' hS with hlo
    have hloS := S.max'_mem hS
    rw [← hlo, hSdef, Finset.mem_filter, Finset.mem_range] at hloS
    have hmax : ∀ i, lo < i → i ≤ n →
        periodicTheta L (n + 1) i ≤ Finsupp.single n 1 i := fun i hi hin => by
      by_contra h
      have hiS : i ∈ S := by
        rw [hSdef, Finset.mem_filter, Finset.mem_range]
        omega
      have : i ≤ lo := S.le_max' i hiS
      omega
    refine block_mem (lo := lo) (m := n + 1) ⟨by omega, by omega, Or.inr ⟨?_, hloS.2, ?_⟩⟩
    · ext i
      simp only [Finsupp.filter_apply]
      split_ifs with h
      · by_cases hin : i ≤ n
        · have h1 := hmax i h hin
          rcases eq_or_lt_of_le hin with rfl | hlt
          · rw [htop] at h1 ⊢
            simp only [Finsupp.single_eq_same] at h1 ⊢
            omega
          · rw [Finsupp.single_apply, ite_eq_right hlt.ne'] at h1 ⊢
            omega
        · rw [Finsupp.single_apply, ite_eq_right (by omega), theta_ge L (by omega)]
      · rfl
    · ext i
      simp only [Finsupp.filter_apply, Finsupp.zero_apply]
      split_ifs with h
      · rw [Finsupp.single_apply, ite_eq_right (by omega)]
      · rfl
  · have hall : ∀ i ≤ n, periodicTheta L (n + 1) i ≤ Finsupp.single n 1 i := fun i hi => by
      by_contra h
      exact hS ⟨i, by rw [hSdef, Finset.mem_filter, Finset.mem_range]; omega⟩
    have heq : periodicTheta L (n + 1) = Finsupp.single n 1 := by
      ext i
      by_cases hin : i ≤ n
      · have h1 := hall i hin
        rcases eq_or_lt_of_le hin with rfl | hlt
        · rw [htop] at h1 ⊢
          simp only [Finsupp.single_eq_same] at h1 ⊢
          omega
        · rw [Finsupp.single_apply, ite_eq_right hlt.ne'] at h1 ⊢
          omega
      · rw [Finsupp.single_apply, ite_eq_right (by omega), theta_ge L (by omega)]
    rw [← heq]
    exact block_mem ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩

private theorem tiling {L : List ℕ} (he : L.getD 0 0 ≠ 0) {H : ℕ → ℕ} (hmono : StrictMono H)
    (hpos : ∀ k, 0 < H k)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ) (n : ℕ) :
    ∀ x ≤ zeckendorfEval H (periodicTheta L n), ∃ μ ∈ periodicZeckendorfCollection L,
      (∀ i, n ≤ i → μ i = 0) ∧ zeckendorfEval H μ = x := by
  have key : ∀ d, d ≤ n → ∀ x < zeckendorfEval H ((periodicTheta L n).filter (n - d ≤ ·)),
      ∃ μ ∈ periodicZeckendorfCollection L, (∀ i, n ≤ i → μ i = 0) ∧
        zeckendorfEval H μ = x := by
    intro d
    induction d with
    | zero =>
      intro _ x hx
      have h0 : (periodicTheta L n).filter (n - 0 ≤ ·) = 0 := by
        ext i
        rw [Finsupp.filter_apply]
        split_ifs with h
        · exact theta_ge L (by omega)
        · rfl
      rw [h0, eval_zero] at hx
      omega
    | succ d ih =>
      intro hd x hx
      have hjn : n - (d + 1) < n := by omega
      have hsplit : (periodicTheta L n).filter (n - (d + 1) ≤ ·) =
          (periodicTheta L n).filter (n - (d + 1) < ·) +
            Finsupp.single (n - (d + 1)) (periodicTheta L n (n - (d + 1))) := by
        ext i
        simp only [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
        rcases lt_trichotomy (n - (d + 1)) i with h | h | h
        · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_right h.ne, add_zero]
        · subst h
          simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.ne']
          simp
      have hfil : (periodicTheta L n).filter (n - d ≤ ·) =
          (periodicTheta L n).filter (n - (d + 1) < ·) := by
        ext i
        simp only [Finsupp.filter_apply]
        by_cases h : n - d ≤ i
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [hsplit, eval_add, eval_single] at hx
      by_cases hx1 : x < zeckendorfEval H ((periodicTheta L n).filter (n - (d + 1) < ·))
      · exact ih (by omega) x (hfil ▸ hx1)
      · have hHj := hpos (n - (d + 1))
        obtain ⟨U, hU⟩ : ∃ U, U = zeckendorfEval H
            ((periodicTheta L n).filter (n - (d + 1) < ·)) := ⟨_, rfl⟩
        rw [← hU] at hx hx1
        obtain ⟨c, hc⟩ : ∃ c, c = periodicTheta L n (n - (d + 1)) := ⟨_, rfl⟩
        obtain ⟨h0, hh0⟩ : ∃ h0, h0 = H (n - (d + 1)) := ⟨_, rfl⟩
        rw [← hc, ← hh0] at hx
        rw [← hh0] at hHj
        have hq : (x - U) / h0 < c := Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]
          omega)
        have hr : (x - U) % h0 < H (n - (d + 1)) := hh0 ▸ Nat.mod_lt _ hHj
        obtain ⟨ν, hν, hνs, hνe⟩ := small_mem hmono hbij hr
        have hblock : IsLBlock L ((periodicTheta L n).filter (n - (d + 1) < ·) +
            Finsupp.single (n - (d + 1)) ((x - U) / h0)) (n - (d + 1)) n := by
          refine ⟨by omega, hjn, Or.inr ⟨?_, ?_, ?_⟩⟩
          · ext i
            simp only [Finsupp.filter_apply, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs <;> omega
          · simp only [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_eq_same]
            rw [ite_eq_right (lt_irrefl _), zero_add, ← hc]
            exact hq
          · ext i
            simp only [Finsupp.filter_apply, Finsupp.add_apply, Finsupp.single_apply,
              Finsupp.zero_apply]
            split_ifs <;> omega
        refine ⟨_, add_block he hblock hν hνs, fun i hi => ?_, ?_⟩
        · rw [Finsupp.add_apply, Finsupp.add_apply, hνs i (by omega), Finsupp.single_apply,
            ite_eq_right (show ¬ (n - (d + 1) = i) by omega), Finsupp.filter_apply,
            theta_ge L hi]
          simp
        · rw [eval_add, eval_add, eval_single, ← hU, hνe, ← hh0]
          have := Nat.div_add_mod (x - U) h0
          rw [Nat.mul_comm] at this
          omega
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · refine ⟨periodicTheta L n, ?_, fun i hi => theta_ge L hi, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : periodicTheta L 0 = 0 := by
        ext i
        exact theta_ge L (Nat.zero_le _)
      rw [h0]
      exact ⟨[], by simp, by simp, by simp⟩
    · exact block_mem ⟨hn, hn, Or.inl ⟨rfl, rfl⟩⟩
  · have hfull : (periodicTheta L n).filter (n - n ≤ ·) = periodicTheta L n := by
      ext i
      rw [Finsupp.filter_apply, ite_eq_left (by omega)]
    exact key n le_rfl x (by rwa [hfull])

private theorem recurrence {L : List ℕ} (he : L.getD 0 0 ≠ 0) {H : ℕ → ℕ}
    (hmono : StrictMono H) (hpos : ∀ k, 0 < H k)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ) (n : ℕ) :
    H n = zeckendorfEval H (periodicTheta L n) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  apply le_antisymm
  · obtain ⟨μ, hμ, hμe⟩ := hbij.surjOn (Set.mem_univ (H n - 1))
    have hn := hpos n
    by_cases hs : ∀ i, n ≤ i → μ i = 0
    · have := bound he H n ih μ hμ hs
      omega
    · simp only [not_forall] at hs
      obtain ⟨i, hi, hne⟩ := hs
      have h1 := term_le_eval H μ i
      have h2 : H n ≤ H i := hmono.monotone hi
      have h3 : H i ≤ μ i * H i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      omega
  · by_contra hlt
    obtain ⟨ν, hν, hνs, hνe⟩ := tiling he hmono hpos hbij n (H n) (by omega)
    have heq := hbij.injOn hν (single_mem he n) (hνe.trans (by rw [eval_single, one_mul]))
    have := hνs n le_rfl
    rw [heq, Finsupp.single_eq_same] at this
    omega

private theorem avg_up {K : ℕ} {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t) {c : ℝ} (hc : 0 < c)
    (hc0 : c ≤ w 0) (hc1 : c ≤ 1) (hsum : ∑ t ∈ Finset.range (K + 1), w t = 1) {f : ℕ → ℝ}
    (hrec : ∀ m, f (m + (K + 1)) = ∑ t ∈ Finset.range (K + 1), w t * f (m + (K - t)))
    (m : ℕ) (B : ℝ) (hB : ∀ k, m ≤ k → f k ≤ B) :
    ∀ s ≤ K, f (m + (K + 1) + s) ≤ B - c ^ (K + 1) * (B - f (m + K)) := by
  have hX : f (m + K) ≤ B := hB _ (by omega)
  have key : ∀ j, j ≤ K + 1 → f (m + K + j) ≤ B - c ^ j * (B - f (m + K)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hr := hrec (m + j)
      rw [Finset.sum_range_succ'] at hr
      have hsum' := hsum
      rw [Finset.sum_range_succ'] at hsum'
      have hle : ∑ t ∈ Finset.range K, w (t + 1) * f (m + j + (K - (t + 1))) ≤
          ∑ t ∈ Finset.range K, w (t + 1) * B :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hB _ (by omega)) (hw _)
      rw [← Finset.sum_mul] at hle
      rw [show m + j + (K + 1) = m + K + (j + 1) by omega,
        show m + j + (K - 0) = m + K + j by omega] at hr
      have hA : f (m + K + j) ≤ B := hB _ (by omega)
      have hprod : c * (c ^ j * (B - f (m + K))) ≤ w 0 * (B - f (m + K + j)) :=
        mul_le_mul hc0 (by linarith) (mul_nonneg (pow_nonneg hc.le j) (by linarith)) (hw 0)
      have hS : (∑ i ∈ Finset.range K, w (i + 1)) * B = B - w 0 * B := by
        rw [show ∑ i ∈ Finset.range K, w (i + 1) = 1 - w 0 by linarith]
        ring
      rw [pow_succ]
      nlinarith
  intro s hs
  have h1 := key (s + 1) (by omega)
  rw [show m + K + (s + 1) = m + (K + 1) + s by omega] at h1
  have h2 : c ^ (K + 1) ≤ c ^ (s + 1) := pow_le_pow_of_le_one hc.le hc1 (by omega)
  nlinarith

private theorem avg {K : ℕ} {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hsum : ∑ t ∈ Finset.range (K + 1), w t = 1) {c : ℝ} (hc : 0 < c) (hc0 : c ≤ w 0)
    {f : ℕ → ℝ}
    (hrec : ∀ m, f (m + (K + 1)) = ∑ t ∈ Finset.range (K + 1), w t * f (m + (K - t))) :
    ∃ ℓ C κ : ℝ, 0 < κ ∧ κ < 1 ∧ (∀ n, K + 1 ≤ n → |f n - ℓ| ≤ C * κ ^ n) ∧
      ∀ b, (∀ s ≤ K, b ≤ f s) → b ≤ ℓ := by
  have hc1 : c ≤ 1 := hc0.trans (hsum ▸ Finset.single_le_sum (fun t _ => hw t)
    (Finset.mem_range.2 (Nat.succ_pos K)))
  have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, M = fun m => (Finset.range (K + 1)).sup' hne
      (fun s => f (m + s)) := ⟨_, rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : ℕ → ℝ, mm = fun m => (Finset.range (K + 1)).inf' hne
      (fun s => f (m + s)) := ⟨_, rfl⟩
  have hwinM : ∀ m s, s ≤ K → f (m + s) ≤ M m := fun m s hs => by
    rw [hM]
    exact Finset.le_sup' (fun s => f (m + s)) (Finset.mem_range.2 (by omega))
  have hwinm : ∀ m s, s ≤ K → mm m ≤ f (m + s) := fun m s hs => by
    rw [hmm]
    exact Finset.inf'_le (fun s => f (m + s)) (Finset.mem_range.2 (by omega))
  have hconvM : ∀ m, f (m + (K + 1)) ≤ M m := by
    intro m
    rw [hrec m]
    calc ∑ t ∈ Finset.range (K + 1), w t * f (m + (K - t))
        ≤ ∑ t ∈ Finset.range (K + 1), w t * M m :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hwinM m _ (by omega)) (hw t)
      _ = M m := by rw [← Finset.sum_mul, hsum, one_mul]
  have hconvm : ∀ m, mm m ≤ f (m + (K + 1)) := by
    intro m
    rw [hrec m]
    calc mm m = ∑ t ∈ Finset.range (K + 1), w t * mm m := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ t ∈ Finset.range (K + 1), w t * f (m + (K - t)) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hwinm m _ (by omega)) (hw t)
  have hMs : ∀ m, M (m + 1) ≤ M m := by
    intro m
    have h : (Finset.range (K + 1)).sup' hne (fun s => f (m + 1 + s)) ≤ M m := by
      refine Finset.sup'_le _ _ fun s hs => ?_
      rw [Finset.mem_range] at hs
      rcases Nat.lt_or_ge s K with h | h
      · rw [show m + 1 + s = m + (s + 1) by omega]
        exact hwinM m _ (by omega)
      · rw [show m + 1 + s = m + (K + 1) by omega]
        exact hconvM m
    rw [hM] at h ⊢
    exact h
  have hms : ∀ m, mm m ≤ mm (m + 1) := by
    intro m
    have h : mm m ≤ (Finset.range (K + 1)).inf' hne (fun s => f (m + 1 + s)) := by
      refine Finset.le_inf' _ _ fun s hs => ?_
      rw [Finset.mem_range] at hs
      rcases Nat.lt_or_ge s K with h | h
      · rw [show m + 1 + s = m + (s + 1) by omega]
        exact hwinm m _ (by omega)
      · rw [show m + 1 + s = m + (K + 1) by omega]
        exact hconvm m
    rw [hmm] at h ⊢
    exact h
  have hMa : Antitone M := antitone_nat_of_succ_le hMs
  have hma : Monotone mm := monotone_nat_of_le_succ hms
  have hall : ∀ m k, m ≤ k → mm m ≤ f k ∧ f k ≤ M m := by
    intro m k hk
    have h1 := hwinm k 0 (Nat.zero_le _)
    have h2 := hwinM k 0 (Nat.zero_le _)
    rw [Nat.add_zero] at h1 h2
    exact ⟨(hma hk).trans h1, h2.trans (hMa hk)⟩
  have hup := avg_up hw hc hc0 hc1 hsum hrec
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k => -f k := ⟨_, rfl⟩
  have hrecneg : ∀ m, g (m + (K + 1)) =
      ∑ t ∈ Finset.range (K + 1), w t * g (m + (K - t)) := by
    intro m
    rw [hg]
    simp only [hrec m, mul_neg, Finset.sum_neg_distrib]
  have hdn := avg_up hw hc hc0 hc1 hsum hrecneg
  have hcontract : ∀ m, M (m + (K + 1)) - mm (m + (K + 1)) ≤
      (1 - c ^ (K + 1)) * (M m - mm m) := by
    intro m
    have h1 := hup m (M m) (fun k hk => (hall m k hk).2)
    have h2 := hdn m (-mm m) (fun k hk => by
      rw [hg]
      exact neg_le_neg (hall m k hk).1)
    have hM' : M (m + (K + 1)) ≤ M m - c ^ (K + 1) * (M m - f (m + K)) := by
      have : (Finset.range (K + 1)).sup' hne (fun s => f (m + (K + 1) + s)) ≤
          M m - c ^ (K + 1) * (M m - f (m + K)) :=
        Finset.sup'_le _ _ fun s hs => h1 s (by rw [Finset.mem_range] at hs; omega)
      rw [hM] at this ⊢
      exact this
    have hm' : mm m + c ^ (K + 1) * (f (m + K) - mm m) ≤ mm (m + (K + 1)) := by
      have : mm m + c ^ (K + 1) * (f (m + K) - mm m) ≤
          (Finset.range (K + 1)).inf' hne (fun s => f (m + (K + 1) + s)) :=
        Finset.le_inf' _ _ fun s hs => by
          have := h2 s (by rw [Finset.mem_range] at hs; omega)
          rw [hg] at this
          simp only at this
          linarith
      rw [hmm] at this ⊢
      exact this
    linarith
  have hpowc : c ^ (K + 1) ≤ 1 := pow_le_one₀ hc.le hc1
  have hρ0 : 0 ≤ 1 - c ^ (K + 1) := by linarith
  have hD0 : ∀ m, 0 ≤ M m - mm m := fun m => by
    have := hall m m le_rfl
    linarith
  have hiter : ∀ j, M ((K + 1) * j) - mm ((K + 1) * j) ≤
      (1 - c ^ (K + 1)) ^ j * (M 0 - mm 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (K + 1) * (j + 1) = (K + 1) * j + (K + 1) by ring, pow_succ]
      calc _ ≤ (1 - c ^ (K + 1)) * (M ((K + 1) * j) - mm ((K + 1) * j)) := hcontract _
        _ ≤ (1 - c ^ (K + 1)) * ((1 - c ^ (K + 1)) ^ j * (M 0 - mm 0)) :=
          mul_le_mul_of_nonneg_left ih hρ0
        _ = _ := by ring
  have hbdd : BddBelow (Set.range M) := ⟨mm 0, by
    rintro _ ⟨k, rfl⟩
    exact (hall 0 k (Nat.zero_le _)).1.trans (hall k k le_rfl).2⟩
  have hℓM : ∀ m, (⨅ j, M j) ≤ M m := fun m => ciInf_le hbdd m
  have hℓm : ∀ m, mm m ≤ ⨅ j, M j := fun m => le_ciInf fun j =>
    (hall m (max m j) (le_max_left _ _)).1.trans (hall j (max m j) (le_max_right _ _)).2
  have hKpos : (0 : ℝ) < K + 1 := by positivity
  have hcK : c ^ (K + 1) / (K + 1) ≤ 1 := by
    rw [div_le_one hKpos]
    have : (0 : ℝ) ≤ K := K.cast_nonneg
    linarith
  have hcKpos : 0 < c ^ (K + 1) / (K + 1) := by positivity
  have hκ0 : 0 < max (1 - c ^ (K + 1) / (K + 1)) (1 / 2) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hκ1 : max (1 - c ^ (K + 1) / (K + 1)) (1 / 2) < 1 := max_lt (by linarith) (by norm_num)
  have hbern := one_add_mul_le_pow (a := -(c ^ (K + 1) / (K + 1))) (by linarith) (K + 1)
  have hρκ : 1 - c ^ (K + 1) ≤ (max (1 - c ^ (K + 1) / (K + 1)) (1 / 2)) ^ (K + 1) := by
    have e : 1 + ((K + 1 : ℕ) : ℝ) * -(c ^ (K + 1) / (K + 1)) = 1 - c ^ (K + 1) := by
      push_cast
      field_simp
      ring
    rw [← e]
    refine hbern.trans (pow_le_pow_left₀ (by linarith) ?_ _)
    rw [← sub_eq_add_neg]
    exact le_max_left _ _
  refine ⟨⨅ j, M j, (M 0 - mm 0) / (max (1 - c ^ (K + 1) / (K + 1)) (1 / 2)) ^ K,
    max (1 - c ^ (K + 1) / (K + 1)) (1 / 2), hκ0, hκ1, fun n hn => ?_, fun b hb => ?_⟩
  · obtain ⟨κ, hκ⟩ : ∃ κ, κ = max (1 - c ^ (K + 1) / (K + 1)) (1 / 2) := ⟨_, rfl⟩
    rw [← hκ] at hκ0 hκ1 hρκ ⊢
    obtain ⟨q, hqdef⟩ : ∃ q, q = n / (K + 1) := ⟨_, rfl⟩
    have hq : (K + 1) * q ≤ n := hqdef ▸ Nat.mul_div_le n (K + 1)
    have hq2 : n - K ≤ (K + 1) * q := by
      have h1 := Nat.div_add_mod n (K + 1)
      have h2 := Nat.mod_lt n (show 0 < K + 1 by omega)
      rw [← hqdef] at h1
      omega
    have h1 := hall ((K + 1) * q) n hq
    have h2 := hℓM ((K + 1) * q)
    have h3 := hℓm ((K + 1) * q)
    have habs : |f n - ⨅ j, M j| ≤ M ((K + 1) * q) - mm ((K + 1) * q) :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have h4 : (1 - c ^ (K + 1)) ^ q ≤ κ ^ ((K + 1) * q) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hρ0 hρκ q
    have h5 : κ ^ ((K + 1) * q) ≤ κ ^ (n - K) := pow_le_pow_of_le_one hκ0.le hκ1.le hq2
    have h6 : κ ^ (n - K) = κ ^ n / κ ^ K := by
      rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
    calc |f n - ⨅ j, M j| ≤ (1 - c ^ (K + 1)) ^ q * (M 0 - mm 0) := habs.trans (hiter q)
      _ ≤ κ ^ (n - K) * (M 0 - mm 0) := mul_le_mul_of_nonneg_right (h4.trans h5) (hD0 0)
      _ = (M 0 - mm 0) / κ ^ K * κ ^ n := by
        rw [h6]
        ring
  · have : b ≤ mm 0 := by
      rw [hmm]
      exact Finset.le_inf' _ _ fun s hs => by
        simpa using hb s (by rw [Finset.mem_range] at hs; omega)
    exact this.trans (hℓm 0)

private theorem root_exists (L : List ℕ) (hlen : 1 ≤ L.length) (he : L.getD 0 0 ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧
      ∑ t ∈ Finset.range L.length, (L.getD t 0 : ℝ) * y ^ (t + 1) + y ^ L.length = 1 := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun y =>
      ∑ t ∈ Finset.range L.length, (L.getD t 0 : ℝ) * y ^ (t + 1) + y ^ L.length := ⟨_, rfl⟩
  have hcont : ContinuousOn P (Set.Icc 0 1) := by
    rw [hP]
    exact Continuous.continuousOn (by fun_prop)
  have hP0 : P 0 = 0 := by
    rw [hP]
    simp [zero_pow (show L.length ≠ 0 by omega)]
  have hP1 : 2 ≤ P 1 := by
    rw [hP]
    simp only [one_pow, mul_one]
    have h1 : (L.getD 0 0 : ℝ) ≤ ∑ t ∈ Finset.range L.length, (L.getD t 0 : ℝ) :=
      Finset.single_le_sum (f := fun t => (L.getD t 0 : ℝ)) (fun t _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 hlen)
    have h2 : (1 : ℝ) ≤ L.getD 0 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 he
    linarith
  obtain ⟨y, ⟨hy0, hy1⟩, hy⟩ := intermediate_value_Icc zero_le_one hcont
    (show (1 : ℝ) ∈ Set.Icc (P 0) (P 1) from ⟨by rw [hP0]; norm_num, by linarith⟩)
  refine ⟨y, lt_of_le_of_ne hy0 ?_, lt_of_le_of_ne hy1 ?_, ?_⟩
  · rintro rfl
    rw [hP0] at hy
    norm_num at hy
  · rintro rfl
    linarith
  · rw [hP] at hy
    exact hy

private theorem growth (L : List ℕ) (hlen : 1 ≤ L.length) (he : L.getD 0 0 ≠ 0) {H : ℕ → ℕ}
    (hpos : ∀ k, 0 < H k)
    (hrec : ∀ n, H n = ∑ t ∈ Finset.range n, L.getD (t % L.length) 0 * H (n - 1 - t) + 1) :
    ∃ y α C κ : ℝ, 0 < y ∧ y < 1 ∧
      ∑ t ∈ Finset.range L.length, (L.getD t 0 : ℝ) * y ^ (t + 1) + y ^ L.length = 1 ∧
      0 < α ∧ 0 < κ ∧ κ < 1 ∧ ∀ n, L.length ≤ n → |(H n : ℝ) * y ^ n - α| ≤ C * κ ^ n := by
  obtain ⟨y, hy0, hy1, hy⟩ := root_exists L hlen he
  obtain ⟨K, hK⟩ : ∃ K, L.length = K + 1 := ⟨L.length - 1, by omega⟩
  rw [hK] at hrec hy ⊢
  have hrecN : ∀ m, H (m + (K + 1)) =
      ∑ t ∈ Finset.range (K + 1), L.getD t 0 * H (m + (K - t)) + H m := by
    intro m
    have h := hrec ((K + 1) + m)
    rw [Finset.sum_range_add] at h
    have h2 : ∑ s ∈ Finset.range m, L.getD ((K + 1 + s) % (K + 1)) 0 *
        H (K + 1 + m - 1 - (K + 1 + s)) + 1 = H m := by
      rw [hrec m]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Nat.add_mod_left, show K + 1 + m - 1 - (K + 1 + s) = m - 1 - s by omega]
    have h3 : ∑ t ∈ Finset.range (K + 1), L.getD (t % (K + 1)) 0 * H (K + 1 + m - 1 - t) =
        ∑ t ∈ Finset.range (K + 1), L.getD t 0 * H (m + (K - t)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [Nat.mod_eq_of_lt ht, show K + 1 + m - 1 - t = m + (K - t) by omega]
    have h' : H (m + (K + 1)) = H (K + 1 + m) := by rw [Nat.add_comm]
    omega
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n => (H n : ℝ) * y ^ n := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun t =>
      (L.getD t 0 : ℝ) * y ^ (t + 1) + if t = K then y ^ (K + 1) else 0 := ⟨_, rfl⟩
  have hw0 : ∀ t, 0 ≤ w t := fun t => by
    rw [hw]
    have : 0 ≤ (if t = K then y ^ (K + 1) else 0) := by split_ifs <;> positivity
    positivity
  have hsum : ∑ t ∈ Finset.range (K + 1), w t = 1 := by
    rw [hw, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simpa using hy
  have hc0 : y ≤ w 0 := by
    rw [hw]
    have h2 : (1 : ℝ) ≤ L.getD 0 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 he
    have : 0 ≤ (if (0 : ℕ) = K then y ^ (K + 1) else 0) := by split_ifs <;> positivity
    simp only [zero_add, pow_one]
    nlinarith
  have hfrec : ∀ m, f (m + (K + 1)) = ∑ t ∈ Finset.range (K + 1), w t * f (m + (K - t)) := by
    intro m
    rw [hf, hw]
    simp only
    rw [hrecN m]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, lt_add_iff_pos_right, Finset.sum_mul]
    simp only [zero_lt_one, ↓reduceIte, Nat.sub_self, Nat.add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      have : y ^ (m + (K + 1)) = y ^ (t + 1) * y ^ (m + (K - t)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [this]
      ring
    · rw [pow_add]
      ring
  obtain ⟨ℓ, C, κ, hκ0, hκ1, hbound, hlow⟩ := avg hw0 hsum hy0 hc0 hfrec
  have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩
  have hmin : 0 < (Finset.range (K + 1)).inf' hne f := by
    rw [Finset.lt_inf'_iff]
    intro s _
    rw [hf]
    have := hpos s
    positivity
  have hℓ := hlow ((Finset.range (K + 1)).inf' hne f) fun s hs =>
    Finset.inf'_le (s := Finset.range (K + 1)) f (Finset.mem_range.2 (by omega))
  refine ⟨y, ℓ, C, κ, hy0, hy1, hy, hmin.trans_le hℓ, hκ0, hκ1, fun n hn => ?_⟩
  have := hbound n hn
  rw [hf] at this
  exact this

private theorem collection_eq_of_digits {L L' : List ℕ}
    (h : ∀ t, L.getD (t % L.length) 0 = L'.getD (t % L'.length) 0) :
    periodicZeckendorfCollection L = periodicZeckendorfCollection L' := by
  have hθ : periodicTheta L = periodicTheta L' := by
    funext m
    simp only [periodicTheta, h]
  have hB : IsLBlock L = IsLBlock L' := by
    funext ζ lo m
    simp only [IsLBlock, hθ]
  simp only [periodicZeckendorfCollection, hB]

private theorem tendsto_of_bound {f : ℕ → ℝ} {α C κ : ℝ} {N : ℕ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hbd : ∀ n, N ≤ n → |f n - α| ≤ C * κ ^ n) : Filter.Tendsto f Filter.atTop (nhds α) := by
  have h0 : Filter.Tendsto (fun n => C * κ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0.le hκ1).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _)
    (Filter.eventually_atTop.2 ⟨N, fun n hn => (Real.norm_eq_abs _).trans_le (hbd n hn)⟩) h0

private theorem compare {L L' : List ℕ} (he : L.getD 0 0 ≠ 0) (hlen' : 1 ≤ L'.length)
    (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H' : ℕ → ℕ}
    (hH' : ∀ n, H' n = zeckendorfEval H' (periodicTheta L' n) + 1) {y' α' : ℝ} (hy0 : 0 < y')
    (hy1 : y' < 1) (hα : 0 < α')
    (hlim : Filter.Tendsto (fun n => (H' n : ℝ) * y' ^ n) Filter.atTop (nhds α')) :
    ∑ t ∈ Finset.range L.length, (L.getD t 0 : ℝ) * y' ^ (t + 1) + y' ^ L.length < 1 := by
  classical
  have hex : ∃ t, L.getD (t % L.length) 0 ≠ L'.getD (t % L'.length) 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hsub.ne (collection_eq_of_digits h)
  obtain ⟨t0, ht0def⟩ : ∃ t0, t0 = Nat.find hex := ⟨_, rfl⟩
  have ht0 : L.getD (t0 % L.length) 0 ≠ L'.getD (t0 % L'.length) 0 := ht0def ▸ Nat.find_spec hex
  have hmin : ∀ t < t0, L.getD (t % L.length) 0 = L'.getD (t % L'.length) 0 := fun t ht => by
    have := Nat.find_min hex (ht0def ▸ ht)
    simpa using this
  obtain ⟨t1, ht1def⟩ : ∃ t1, t1 = L'.length * (t0 + 1) := ⟨_, rfl⟩
  have ht01 : t0 < t1 := by
    have : t0 + 1 ≤ L'.length * (t0 + 1) := Nat.le_mul_of_pos_left _ hlen'
    omega
  have hat1 : L'.getD (t1 % L'.length) 0 = L'.getD 0 0 := by
    rw [ht1def, Nat.mul_mod_right]
  have key : ∀ n, t1 < n → ∑ t ∈ Finset.range n, L.getD (t % L.length) 0 * H' (n - 1 - t) +
      H' (n - 1 - t1) ≤ H' n := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hμ : periodicTheta L n ∈ periodicZeckendorfCollection L' :=
      hsub.subset (block_mem ⟨hn1, hn1, Or.inl ⟨rfl, rfl⟩⟩)
    have hsupp : ∀ i, n ≤ i → periodicTheta L n i = 0 := fun i hi => theta_ge L hi
    have hθp : periodicTheta L n (n - 1 - t0) = L.getD (t0 % L.length) 0 := by
      rw [theta_apply, ite_eq_left (by omega), show n - 1 - (n - 1 - t0) = t0 by omega]
    have hθ'p : periodicTheta L' n (n - 1 - t0) = L'.getD (t0 % L'.length) 0 := by
      rw [theta_apply, ite_eq_left (by omega), show n - 1 - (n - 1 - t0) = t0 by omega]
    rcases decomp he' hμ hn1 hsupp with h | ⟨k, hk, hagree, hlt, hmem⟩
    · exact absurd (hθp.symm.trans ((DFunLike.congr_fun h _).trans hθ'p)) ht0
    · have hkp : k = n - 1 - t0 := by
        rcases lt_trichotomy k (n - 1 - t0) with h | h | h
        · exact absurd (hθp.symm.trans ((hagree _ h).trans hθ'p)) ht0
        · exact h
        · exfalso
          have e1 : periodicTheta L n k = L.getD ((n - 1 - k) % L.length) 0 := by
            rw [theta_apply, ite_eq_left hk]
          have e2 : periodicTheta L' n k = L'.getD ((n - 1 - k) % L'.length) 0 := by
            rw [theta_apply, ite_eq_left hk]
          rw [e1, e2, hmin _ (by omega)] at hlt
          exact lt_irrefl _ hlt
      have hν := bound he' H' k (fun j _ => hH' j) _ hmem (fun i hi => by
        rw [Finsupp.filter_apply, ite_eq_right (by omega)])
      have hHp := hH' k
      have hHn := hH' n
      have hf : (periodicTheta L n).filter (k < ·) = (periodicTheta L' n).filter (k < ·) := by
        ext i
        simp only [Finsupp.filter_apply]
        split_ifs with h
        · exact hagree i h
        · rfl
      have e1 := congrArg (zeckendorfEval H') (split3 (periodicTheta L n) k)
      have e2 := congrArg (zeckendorfEval H') (split3 (periodicTheta L' n) k)
      rw [eval_add, eval_add, eval_single, hf] at e1
      rw [eval_add, eval_add, eval_single] at e2
      have hmul : periodicTheta L n k * H' k + H' k ≤ periodicTheta L' n k * H' k := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hlt
      have hq := term_le_eval H' ((periodicTheta L' n).filter (· < k)) (n - 1 - t1)
      have hq2 : ((periodicTheta L' n).filter (· < k)) (n - 1 - t1) = L'.getD 0 0 := by
        rw [Finsupp.filter_apply, ite_eq_left (by omega), theta_apply, ite_eq_left (by omega),
          show n - 1 - (n - 1 - t1) = t1 by omega, hat1]
      rw [hq2] at hq
      have hq3 : H' (n - 1 - t1) ≤ L'.getD 0 0 * H' (n - 1 - t1) :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he')
      rw [← eval_theta]
      omega
  have hlimc : ∀ c : ℕ, Filter.Tendsto (fun n : ℕ => (H' (n - 1 - c) : ℝ) * y' ^ (n - 1 - c))
      Filter.atTop (nhds α') := by
    intro c
    refine (hlim.comp (Filter.tendsto_sub_atTop_nat (c + 1))).congr fun n => ?_
    simp only [Function.comp, show n - (c + 1) = n - 1 - c by omega]
  have hstep : ∀ T : ℕ, ∑ t ∈ Finset.range T, (L.getD (t % L.length) 0 : ℝ) * y' ^ (t + 1) +
      y' ^ (t1 + 1) ≤ 1 := by
    intro T
    have hlhs : Filter.Tendsto (fun n : ℕ => ∑ t ∈ Finset.range T,
        (L.getD (t % L.length) 0 : ℝ) * y' ^ (t + 1) * ((H' (n - 1 - t) : ℝ) * y' ^ (n - 1 - t)) +
        y' ^ (t1 + 1) * ((H' (n - 1 - t1) : ℝ) * y' ^ (n - 1 - t1))) Filter.atTop
        (nhds (∑ t ∈ Finset.range T, (L.getD (t % L.length) 0 : ℝ) * y' ^ (t + 1) * α' +
          y' ^ (t1 + 1) * α')) :=
      (tendsto_finsetSum _ fun t _ => (hlimc t).const_mul _).add ((hlimc t1).const_mul _)
    have hle : ∀ᶠ n in Filter.atTop, (∑ t ∈ Finset.range T,
        (L.getD (t % L.length) 0 : ℝ) * y' ^ (t + 1) * ((H' (n - 1 - t) : ℝ) * y' ^ (n - 1 - t)) +
        y' ^ (t1 + 1) * ((H' (n - 1 - t1) : ℝ) * y' ^ (n - 1 - t1))) ≤ (H' n : ℝ) * y' ^ n := by
      filter_upwards [Filter.eventually_ge_atTop (T + t1 + 1)] with n hn
      have hk := key n (by omega)
      have hsub' : ∑ t ∈ Finset.range T, L.getD (t % L.length) 0 * H' (n - 1 - t) ≤
          ∑ t ∈ Finset.range n, L.getD (t % L.length) 0 * H' (n - 1 - t) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      have hk' : ((∑ t ∈ Finset.range T, L.getD (t % L.length) 0 * H' (n - 1 - t) +
          H' (n - 1 - t1) : ℕ) : ℝ) ≤ (H' n : ℝ) := by
        exact_mod_cast (Nat.add_le_add_right hsub' _).trans hk
      push_cast at hk'
      have expand : ∑ t ∈ Finset.range T, (L.getD (t % L.length) 0 : ℝ) * y' ^ (t + 1) *
          ((H' (n - 1 - t) : ℝ) * y' ^ (n - 1 - t)) +
          y' ^ (t1 + 1) * ((H' (n - 1 - t1) : ℝ) * y' ^ (n - 1 - t1)) =
          (∑ t ∈ Finset.range T, (L.getD (t % L.length) 0 : ℝ) * (H' (n - 1 - t) : ℝ) +
            (H' (n - 1 - t1) : ℝ)) * y' ^ n := by
        rw [add_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht
          have : y' ^ n = y' ^ (t + 1) * y' ^ (n - 1 - t) := by
            rw [← pow_add]
            congr 1
            omega
          rw [this]
          ring
        · have : y' ^ n = y' ^ (t1 + 1) * y' ^ (n - 1 - t1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [this]
          ring
      rw [expand]
      exact mul_le_mul_of_nonneg_right hk' (by positivity)
    have := le_of_tendsto_of_tendsto hlhs hlim hle
    rw [← Finset.sum_mul, ← add_mul] at this
    exact (mul_le_iff_le_one_left hα).1 this
  by_contra hcon
  have hcon' : 1 ≤ ∑ t ∈ Finset.range L.length, (L.getD t 0 : ℝ) * y' ^ (t + 1) +
      y' ^ L.length := le_of_not_gt hcon
  have hind : ∀ K : ℕ, 1 - y' ^ (L.length * K) ≤
      ∑ t ∈ Finset.range (L.length * K), (L.getD (t % L.length) 0 : ℝ) * y' ^ (t + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [mul_add_one, Finset.sum_range_add]
      have hblock : ∑ s ∈ Finset.range L.length, (L.getD ((L.length * K + s) % L.length) 0 : ℝ) *
          y' ^ (L.length * K + s + 1) = y' ^ (L.length * K) *
            ∑ s ∈ Finset.range L.length, (L.getD s 0 : ℝ) * y' ^ (s + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_range] at hs
        rw [Nat.add_comm (L.length * K) s, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs,
          show s + L.length * K + 1 = L.length * K + (s + 1) by ring, pow_add]
        ring
      rw [hblock, pow_add]
      have hyK : 0 ≤ y' ^ (L.length * K) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show 1 - y' ^ L.length ≤
        ∑ s ∈ Finset.range L.length, (L.getD s 0 : ℝ) * y' ^ (s + 1) by linarith) hyK]
  have h1 := hind (t1 + 2)
  have h2 := hstep (L.length * (t1 + 2))
  have hlen : 1 ≤ L.length := by
    rcases Nat.eq_zero_or_pos L.length with h0 | h0
    · exact absurd (by simp [List.length_eq_zero_iff.1 h0]) he
    · exact h0
  have h3 : y' ^ (L.length * (t1 + 2)) < y' ^ (t1 + 1) :=
    pow_lt_pow_right_of_lt_one₀ hy0 hy1 (by nlinarith)
  linarith

private theorem bigO_of_bound {H : ℕ → ℕ} {y α C κ r : ℝ} {N : ℕ} (hy0 : 0 < y) (hy1 : y < 1)
    (hκ0 : 0 < κ) (hr : 1 + Real.logb y⁻¹ κ ≤ r)
    (hbd : ∀ n, N ≤ n → |(H n : ℝ) * y ^ n - α| ≤ C * κ ^ n) :
    (fun n : ℕ => (H n : ℝ) - α * y⁻¹ ^ n) =O[Filter.atTop]
      (fun n : ℕ => y⁻¹ ^ ((n : ℝ) * r)) := by
  have hφ : 1 < y⁻¹ := (one_lt_inv₀ hy0).2 hy1
  have hφ0 : 0 < y⁻¹ := by positivity
  have hκle : κ ≤ y⁻¹ ^ (r - 1) := by
    calc κ = y⁻¹ ^ Real.logb y⁻¹ κ := (Real.rpow_logb hφ0 hφ.ne' hκ0).symm
      _ ≤ y⁻¹ ^ (r - 1) := Real.rpow_le_rpow_of_exponent_le hφ.le (by linarith)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have h1 := hbd n hn
  have hpos : 0 < y⁻¹ ^ ((n : ℝ) * r) := Real.rpow_pos_of_pos hφ0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
  have e1 : (H n : ℝ) - α * y⁻¹ ^ n = y⁻¹ ^ n * ((H n : ℝ) * y ^ n - α) := by
    rw [inv_pow]
    field_simp
  have e2 : y⁻¹ ^ ((n : ℝ) * r) = y⁻¹ ^ n * (y⁻¹ ^ (r - 1)) ^ n := by
    rw [mul_comm, Real.rpow_mul_natCast hφ0.le, Real.rpow_sub hφ0, Real.rpow_one, ← mul_pow]
    congr 1
    field_simp
  have hC : 0 ≤ C := by
    by_contra hC
    have := pow_pos hκ0 n
    nlinarith [abs_nonneg ((H n : ℝ) * y ^ n - α)]
  rw [e1, e2, abs_mul, abs_of_pos (pow_pos hφ0 n)]
  calc y⁻¹ ^ n * |(H n : ℝ) * y ^ n - α| ≤ y⁻¹ ^ n * (C * κ ^ n) :=
        mul_le_mul_of_nonneg_left h1 (pow_pos hφ0 n).le
    _ ≤ y⁻¹ ^ n * (C * (y⁻¹ ^ (r - 1)) ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hκ0.le hκle n) hC) (pow_pos hφ0 n).le
    _ = C * (y⁻¹ ^ n * (y⁻¹ ^ (r - 1)) ^ n) := by ring

end Helpers

/-- **Growth of fundamental sequences.** Let $L$ and $\tilde L$ be lists of natural numbers of
length at least $2$ with nonzero first entries, and let $E$ and $\tilde E$ be the periodic
Zeckendorf collections they determine, with $E$ a proper subset of $\tilde E$. Let $H$ and
$\tilde H$ be strictly increasing sequences of positive integers, indexed from $0$, such that
$\mu \mapsto \sum_k \mu_k H_k$ is a bijection from $E$ onto $\mathbb N$ and
$\mu \mapsto \sum_k \mu_k \tilde H_k$ is a bijection from $\tilde E$ onto $\mathbb N$. Then there
are reals $\alpha > 0$, $\tilde\alpha > 0$, $\varphi$, $\tilde\varphi$ and $r$ with
$1 < \varphi < \tilde\varphi$ and $0 < r < 1$ such that, as $n \to \infty$,
$H_n - \alpha \varphi^n = O(\varphi^{nr})$, $\tilde H_n - \tilde\alpha \tilde\varphi^n =
O(\tilde\varphi^{nr})$ and, with $\gamma = \log_{\tilde\varphi} \varphi$,
$H_n / \tilde H_n^{\gamma} \to \alpha / \tilde\alpha^{\gamma}$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 7 (`integers-2025-A25-thm-7`; arXiv:2308.12872v1, Section 3.1). -/
public theorem fundamentalSequence_div_rpow_tendsto (L L' : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H H' : ℕ → ℕ}
    (hmono : StrictMono H) (hpos : ∀ k, 0 < H k)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    (hmono' : StrictMono H') (hpos' : ∀ k, 0 < H' k)
    (hbij' : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    ∃ α α' φ φ' r : ℝ, 0 < α ∧ 0 < α' ∧ 1 < φ ∧ φ < φ' ∧ 0 < r ∧ r < 1 ∧
      (fun n : ℕ => (H n : ℝ) - α * φ ^ n) =O[Filter.atTop] (fun n : ℕ => φ ^ ((n : ℝ) * r)) ∧
      (fun n : ℕ => (H' n : ℝ) - α' * φ' ^ n) =O[Filter.atTop]
        (fun n : ℕ => φ' ^ ((n : ℝ) * r)) ∧
      Filter.Tendsto (fun n : ℕ => (H n : ℝ) / (H' n : ℝ) ^ Real.logb φ' φ) Filter.atTop
        (nhds (α / α' ^ Real.logb φ' φ)) := by
  have hlen : 1 ≤ L.length := by omega
  have hlen' : 1 ≤ L'.length := by omega
  have hH := recurrence he hmono hpos hbij
  have hH' := recurrence he' hmono' hpos' hbij'
  have hrec : ∀ n, H n = ∑ t ∈ Finset.range n, L.getD (t % L.length) 0 * H (n - 1 - t) + 1 :=
    fun n => (hH n).trans (by rw [eval_theta])
  have hrec' : ∀ n, H' n = ∑ t ∈ Finset.range n, L'.getD (t % L'.length) 0 * H' (n - 1 - t) + 1 :=
    fun n => (hH' n).trans (by rw [eval_theta])
  obtain ⟨y, α, C, κ, hy0, hy1, hy, hα, hκ0, hκ1, hbd⟩ := growth L hlen he hpos hrec
  obtain ⟨y', α', C', κ', hy0', hy1', -, hα', hκ0', hκ1', hbd'⟩ := growth L' hlen' he' hpos' hrec'
  have hlim := tendsto_of_bound hκ0 hκ1 hbd
  have hlim' := tendsto_of_bound hκ0' hκ1' hbd'
  have hcmp := compare he hlen' he' hsub hH' hy0' hy1' hα' hlim'
  have hyy : y' < y := by
    by_contra h
    have h' : y ≤ y' := le_of_not_gt h
    have hmono_P : ∑ t ∈ Finset.range L.length, (L.getD t 0 : ℝ) * y ^ (t + 1) + y ^ L.length ≤
        ∑ t ∈ Finset.range L.length, (L.getD t 0 : ℝ) * y' ^ (t + 1) + y' ^ L.length := by
      gcongr
    linarith
  have hφ : 1 < y⁻¹ := (one_lt_inv₀ hy0).2 hy1
  have hφ' : 1 < y'⁻¹ := (one_lt_inv₀ hy0').2 hy1'
  have hφφ' : y⁻¹ < y'⁻¹ := (inv_lt_inv₀ hy0 hy0').2 hyy
  have hl1 : Real.logb y⁻¹ κ < 0 := Real.logb_neg hφ hκ0 hκ1
  have hl2 : Real.logb y'⁻¹ κ' < 0 := Real.logb_neg hφ' hκ0' hκ1'
  refine ⟨α, α', y⁻¹, y'⁻¹, max (1 / 2) (max (1 + Real.logb y⁻¹ κ) (1 + Real.logb y'⁻¹ κ')),
    hα, hα', hφ, hφφ', lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (max_lt (by linarith) (by linarith)),
    bigO_of_bound hy0 hy1 hκ0 ((le_max_left _ _).trans (le_max_right _ _)) hbd,
    bigO_of_bound hy0' hy1' hκ0' ((le_max_right _ _).trans (le_max_right _ _)) hbd', ?_⟩
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = Real.logb y'⁻¹ y⁻¹ := ⟨_, rfl⟩
  rw [← hγdef]
  have hγ : y'⁻¹ ^ γ = y⁻¹ := hγdef ▸ Real.rpow_logb (by positivity) hφ'.ne' (by positivity)
  have hyγ : y' ^ γ = y := by
    rw [← inv_inv y', Real.inv_rpow (by positivity), hγ, inv_inv]
  have hfun : ∀ n : ℕ, (H n : ℝ) / (H' n : ℝ) ^ γ =
      ((H n : ℝ) * y ^ n) / ((H' n : ℝ) * y' ^ n) ^ γ := by
    intro n
    have e1 : ((H' n : ℝ) * y' ^ n) ^ γ = (H' n : ℝ) ^ γ * (y' ^ n) ^ γ :=
      Real.mul_rpow (by positivity) (by positivity)
    have e2 : (y' ^ n) ^ γ = y ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0'.le, mul_comm, Real.rpow_mul_natCast hy0'.le,
        hyγ]
    rw [e1, e2, mul_div_mul_right _ _ (pow_ne_zero n hy0.ne')]
  refine (Filter.Tendsto.div hlim (Filter.Tendsto.rpow_const hlim' (Or.inl hα'.ne'))
    (Real.rpow_pos_of_pos hα' γ).ne').congr fun n => (hfun n).symm

end

end MetaMathlibExt

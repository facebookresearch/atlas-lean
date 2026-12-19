/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Sets whose subset sums of different sizes are disjoint (Erdős Problem 874)

Erdős Problem 874 (Erdős and Straus): let `k(N)` be the size of the largest `A ⊆ {1, …, N}` such
that the sets `S_r = {a_1 + ⋯ + a_r : a_1 < ⋯ < a_r ∈ A}` are disjoint for distinct `r ≥ 1`.
Estimate `k(N)`; in particular, is `k(N) ∼ 2 N^{1/2}`?

For the lower bound, take the last `2 * ⌊√N⌋ - 1` integers. The positive offsets from the
center sum to a triangular number, as do the absolute values of the negative offsets. The center
exceeds the sum of those two bounds, so one additional element strictly increases the sum level.

For the upper bound, order `2m` elements and start with the lowest `m`, of sum `L`. Move their
indices to the highest `m`, one unit at a time, starting with the rightmost index. The `m²` moves
give strictly increasing sums. At every move, removing all the already parked high elements leaves
at most `L + N`: only the moving element can lie outside the lowest `m`. Restore parked elements
from the bottom until the sum is at least `L`. Each restored element is at most `N`, so the sum
is in `[L, L + N]`. Equal resulting sums would have equal cardinalities by admissibility,
hence the same number of deleted elements. Those elements are always the largest ones; restoring
them would give equal original sums. Thus `m² ≤ N + 1`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DisjointSubsetSumLevelsErdosProblem874Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #874, https://www.erdosproblems.com/874 (status
PROVED). UnsolvedMath record UM-30007068 (`EP-874`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`S_r` uses `r` distinct elements, so the condition is that nonempty subsets of `A` of different
sizes have different sums. `k(N) ∼ 2 √N` is stated as: for every `ε > 0` and all large `N`, some
admissible `A ⊆ {1, …, N}` has at least `(2 - ε) √N` elements and none has more than `(2 + ε) √N`.
formal-conjectures has no statement of this problem.
-/

/-- The sets `S_r` of sums of `r` distinct elements of `A` are pairwise disjoint for distinct
`r ≥ 1`. -/
def HasDisjointSubsetSumLevels (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → S.card ≠ T.card → ∑ a ∈ S, a ≠ ∑ a ∈ T, a

/-- Erdős Problem 874 (Erdős and Straus): `k(N) ∼ 2 √N`, where `k(N)` is the largest size of such a
set in `{1, …, N}`. -/
def disjointSubsetSumLevelsAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
    (∃ A ⊆ Finset.Icc 1 N, HasDisjointSubsetSumLevels A ∧ (2 - ε) * Real.sqrt N ≤ A.card) ∧
    ∀ A ⊆ Finset.Icc 1 N, HasDisjointSubsetSumLevels A → (A.card : ℝ) ≤ (2 + ε) * Real.sqrt N

open Finset Filter

private lemma sum_offsets_le (S : Finset ℕ) (f : ℕ → ℕ) (r : ℕ)
    (h : ∀ a ∈ S, f a ≤ r) (hinj : ∀ a b, 0 < f a → f a = f b → a = b) :
    ∑ a ∈ S, f a ≤ ∑ i ∈ range (r + 1), i := by
  let T := S.filter fun a => 0 < f a
  have ht : ∑ a ∈ T, f a = ∑ a ∈ S, f a := by
    apply sum_subset (filter_subset _ _)
    intro a ha hn
    have hn' : ¬ 0 < f a := fun hp => hn (mem_filter.mpr ⟨ha, hp⟩)
    omega
  rw [← ht]
  exact sum_le_sum_of_injOn f (fun a ha b _ he => hinj a b (mem_filter.mp ha).2 he)
    (by rintro _ hy; obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        exact mem_range.mpr (Nat.lt_succ_of_le (h a (mem_filter.mp ha).1)))
    (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)

private lemma interval_admissible (c r : ℕ) (hc : r * (r + 1) < c) :
    HasDisjointSubsetSumLevels (Icc (c - r) (c + r)) := by
  let t := ∑ i ∈ range (r + 1), i
  have ht : t * 2 = (r + 1) * r := by simpa [t] using sum_range_id_mul_two (r + 1)
  have sep (S T : Finset ℕ) (hS : S ⊆ Icc (c - r) (c + r))
      (hT : T ⊆ Icc (c - r) (c + r)) (hst : S.card < T.card) :
      ∑ a ∈ S, a < ∑ b ∈ T, b := by
    have hs := sum_offsets_le S (fun a => a - c) r (fun a ha => by
      have := (mem_Icc.mp (hS ha)).2
      omega) (by intro a b ha he; omega)
    have ht' := sum_offsets_le T (fun b => c - b) r (fun b hb => by
      have := (mem_Icc.mp (hT hb)).1
      omega) (by intro a b ha he; omega)
    have h₁ : ∑ a ∈ S, a ≤ S.card * c + t := calc
      _ ≤ ∑ a ∈ S, (c + (a - c)) := sum_le_sum fun a _ => by omega
      _ ≤ _ := by simpa [sum_add_distrib, t] using Nat.add_le_add_left hs (S.card * c)
    have h₂ : T.card * c ≤ (∑ b ∈ T, b) + t := calc
      _ = ∑ _b ∈ T, c := by simp
      _ ≤ ∑ b ∈ T, (b + (c - b)) := sum_le_sum fun b _ => by omega
      _ ≤ _ := by simpa [sum_add_distrib, t] using Nat.add_le_add_left ht' (∑ b ∈ T, b)
    have hmul := Nat.mul_le_mul_right c (show S.card + 1 ≤ T.card from hst)
    nlinarith only [h₁, h₂, hmul, hc, ht]
  intro S hS T hT _ _ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (sep S T hS hT h).ne
  · exact (sep T S hT hS h).ne'

private theorem eventual_lower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∃ A ⊆ Finset.Icc 1 N, HasDisjointSubsetSumLevels A ∧ (2 - ε) * Real.sqrt N ≤ A.card := by
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
  filter_upwards [eventually_ge_atTop ((M + 1) ^ 2)] with N hN
  have hmn : M + 1 ≤ N.sqrt := Nat.le_sqrt'.mpr hN
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show N.sqrt ≠ 0 by omega)
  have hlo : (r + 1) ^ 2 ≤ N := by simpa only [hr] using Nat.sqrt_le' N
  have hhi : N < (r + 1 + 1) ^ 2 := by simpa only [hr] using Nat.lt_succ_sqrt' N
  let c := N - r
  have hnr : r ≤ N := by nlinarith only [hlo]
  have hcN : c + r = N := Nat.sub_add_cancel hnr
  have hc : r * (r + 1) < c := by nlinarith only [hlo, hcN]
  have hrc : r < c := by nlinarith only [hc]
  refine ⟨Icc (c - r) (c + r), fun a ha => ?_, interval_admissible c r hc, ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · have hcard : (Icc (c - r) (c + r)).card = 2 * r + 1 := by rw [Nat.card_Icc]; omega
    rw [hcard]
    push_cast
    have hN₁ : ((M : ℝ) + 1) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have hN₂ : (N : ℝ) < ((r : ℝ) + 1 + 1) ^ 2 := by exact_mod_cast hhi
    have hs := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hs₀ := Real.sqrt_nonneg (N : ℝ)
    have hMs : (M : ℝ) ≤ Real.sqrt N := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have hsr : Real.sqrt N < (r : ℝ) + 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have he := (div_lt_iff₀ hε).mp hM
    nlinarith only [he, mul_le_mul_of_nonneg_right hMs hε.le, hsr]

-- A partial sum whose increments are at most `n` cannot skip a closed interval of width `n`.
private lemma hit_interval {P : ℕ → ℤ} {b K : ℕ} {w L n : ℤ} (hbk : b ≤ K)
    (hstep : ∀ i < K, P (i + 1) ≤ P i + n) (hb : w + P b ≤ L + n)
    (hk : L ≤ w + P K) : ∃ u, b ≤ u ∧ u ≤ K ∧ L ≤ w + P u ∧ w + P u ≤ L + n := by
  obtain ⟨u, hbu, huk, hlu, hmin⟩ : ∃ u, b ≤ u ∧ u ≤ K ∧ L ≤ w + P u ∧
      ∀ v < u, ¬ (b ≤ v ∧ v ≤ K ∧ L ≤ w + P v) :=
    let h : ∃ v, b ≤ v ∧ v ≤ K ∧ L ≤ w + P v := ⟨K, hbk, le_rfl, hk⟩
    ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2,
      fun _ hv => Nat.find_min h hv⟩
  refine ⟨u, hbu, huk, hlu, ?_⟩
  by_cases he : u = b
  · simpa [he] using hb
  · have hprev := hmin (u - 1) (by omega)
    have hlt : w + P (u - 1) < L := by
      by_contra! hn
      exact hprev ⟨by omega, by omega, hn⟩
    have hs := hstep (u - 1) (by omega)
    rw [show u - 1 + 1 = u by omega] at hs
    omega

-- Each row fixes a prefix and a high interval and moves one distinguished point between them.
private def indices (i x b u : ℕ) : Finset ℕ := insert x (range i ∪ Ico b u)

private lemma indices_spec (f : ℕ → ℕ) {i x b u K : ℕ} (hix : i ≤ x) (hxb : x < b)
    (hbu : b ≤ u) (huK : u ≤ K) :
    (indices i x b u).Nonempty ∧ indices i x b u ⊆ range K ∧
    (indices i x b u).card + b = i + 1 + u ∧
    (∑ t ∈ indices i x b u, (f t : ℤ)) + (∑ t ∈ range b, (f t : ℤ)) =
      (∑ t ∈ range i, (f t : ℤ)) + f x + (∑ t ∈ range u, (f t : ℤ)) := by
  have hd : Disjoint (range i) (Ico b u) := disjoint_left.mpr (by
    intro t ht ht'
    have := mem_range.mp ht
    have := (mem_Ico.mp ht').1
    omega)
  have hx : x ∉ range i ∪ Ico b u := by simp [mem_range, mem_Ico]; omega
  refine ⟨insert_nonempty _ _, ?_, ?_, ?_⟩
  · intro y hy
    simp only [indices, mem_insert, mem_union, mem_range, mem_Ico] at hy ⊢
    rcases hy with rfl | h | h <;> omega
  · rw [indices, card_insert_of_notMem hx, card_union_of_disjoint hd, card_range, Nat.card_Ico]
    omega
  · rw [indices, sum_insert hx, sum_union hd]
    have h := sum_range_add_sum_Ico (fun t => (f t : ℤ)) hbu
    omega

-- With `2m` sorted elements, the middle level has a chain with `m` rows of `m` moves.
-- Truncate its high tail to keep each sum in a common interval. The cardinality determines
-- the truncation endpoint, so the chain can be recovered from a sum by admissibility.
private lemma middle_chain (m N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ {i j}, i < j → j < 2 * m → f i < f j) (hN : ∀ i < 2 * m, f i ≤ N)
    (hadm : ∀ S ⊆ range (2 * m), ∀ T ⊆ range (2 * m), S.Nonempty → T.Nonempty →
      (∑ t ∈ S, (f t : ℤ)) = ∑ t ∈ T, (f t : ℤ) → S.card = T.card) : m * m ≤ N + 1 := by
  classical
  let P (i : ℕ) : ℤ := ∑ t ∈ range i, (f t : ℤ)
  have step (i : ℕ) : P (i + 1) = P i + f i := sum_range_succ _ _
  have mono : Monotone P := monotone_nat_of_le_succ fun i => by
    rw [step]; exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  let row (i : ℕ) := P i - P (m + i)
  have down (i : ℕ) (hi : i < m) : row (i + 1) ≤ row i := by
    have h := hf (i := i) (j := m + i) (by omega) (by omega)
    simp only [row, ← Nat.add_assoc, step]
    omega
  have anti {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) : row j ≤ row i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact (down j (by omega)).trans (ih (by omega))
  let X (p : Fin m × Fin m) : ℕ := p.1.val + p.2.val + 1
  let B (p : Fin m × Fin m) : ℕ := m + p.1.val + 1
  let W (p : Fin m × Fin m) : ℤ := P p.1 + f (X p) - P (B p)
  have row_bounds (p : Fin m × Fin m) : row (p.1.val + 1) < W p ∧ W p ≤ row p.1 := by
    have hi := p.1.isLt
    have hj := p.2.isLt
    have h₁ := hf (i := p.1.val) (j := X p) (by dsimp [X]; omega) (by dsimp [X]; omega)
    have h₂ : f (X p) ≤ f (m + p.1.val) := by
      rcases (show X p ≤ m + p.1.val by dsimp [X]; omega).eq_or_lt with he | hl
      · rw [he]
      · exact (hf hl (by omega)).le
    simp only [row, W, B, ← Nat.add_assoc, step]
    omega
  have winj : Function.Injective W := by
    intro p q he
    have hp := row_bounds p
    have hq := row_bounds q
    have hi : p.1.val = q.1.val := by
      rcases lt_trichotomy p.1.val q.1.val with h | h | h
      · have := anti (show p.1.val + 1 ≤ q.1.val from h) q.1.isLt.le
        omega
      · exact h
      · have := anti (show q.1.val + 1 ≤ p.1.val from h) p.1.isLt.le
        omega
    have hfx : f (X p) = f (X q) := by
      simp only [W, B, hi] at he
      omega
    have bound (a : Fin m × Fin m) : X a < 2 * m := by dsimp [X]; omega
    have hx : X p = X q := by
      rcases lt_trichotomy (X p) (X q) with h | h | h
      · exact False.elim ((hf h (bound q)).ne hfx)
      · exact h
      · exact False.elim ((hf h (bound p)).ne' hfx)
    exact Prod.ext (Fin.ext hi) (Fin.ext (by dsimp [X] at hx; omega))
  have cut (p : Fin m × Fin m) : ∃ u, B p ≤ u ∧ u ≤ 2 * m ∧
      P m ≤ W p + P u ∧ W p + P u ≤ P m + N := by
    have hp := p.1.isLt
    have hq := p.2.isLt
    apply hit_interval (by dsimp [B]; omega)
    · intro i hi
      have := hN i hi
      rw [step]; omega
    · have := mono (show p.1.val ≤ m from hp.le)
      have := hN (X p) (by dsimp [X]; omega)
      dsimp only [W]; omega
    · have := anti (show p.1.val + 1 ≤ m from hp) le_rfl
      have := (row_bounds p).1
      simp only [row, ← two_mul] at *
      omega
  choose u hbu hum hlo hhi using cut
  let S (p : Fin m × Fin m) := indices p.1 (X p) (B p) (u p)
  have hS (p : Fin m × Fin m) : (S p).Nonempty ∧ S p ⊆ range (2 * m) ∧
      (S p).card + B p = p.1.val + 1 + u p ∧
      (∑ t ∈ S p, (f t : ℤ)) = W p + P (u p) := by
    have hx := p.2.isLt
    obtain ⟨hn, hs, hc, he⟩ := indices_spec f (i := p.1.val) (x := X p) (b := B p)
      (by dsimp [X]; omega) (by dsimp [X, B]; omega) (hbu p) (hum p)
    refine ⟨hn, hs, hc, ?_⟩
    change _ + P (B p) = P p.1 + f (X p) + P (u p) at he
    dsimp only [S, W]; omega
  let g (p : Fin m × Fin m) : Fin (N + 1) :=
    ⟨(W p + P (u p) - P m).toNat, by have := hhi p; omega⟩
  have hg : Function.Injective g := by
    intro p q he
    have hv := congrArg Fin.val he
    change (W p + P (u p) - P m).toNat = (W q + P (u q) - P m).toNat at hv
    obtain ⟨hp, sp, cp, ep⟩ := hS p
    obtain ⟨hq, sq, cq, eq⟩ := hS q
    have heq : W p + P (u p) = W q + P (u q) := by have := hlo p; have := hlo q; omega
    have hc := hadm _ sp _ sq hp hq (ep.trans (heq.trans eq.symm))
    have hu : u p = u q := by dsimp [B] at cp cq; omega
    exact winj (by rw [hu] at heq; omega)
  simpa using Fintype.card_le_of_injective g hg

private lemma finite_upper (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hadm : HasDisjointSubsetSumLevels A) : (A.card / 2) ^ 2 ≤ N + 1 := by
  classical
  let m := A.card / 2
  have hm : 2 * m ≤ A.card := by dsimp [m]; omega
  let f (i : ℕ) := if hi : i < A.card then A.orderEmbOfFin rfl ⟨i, hi⟩ else 0
  have enum (i : ℕ) (hi : i < A.card) : f i = A.orderEmbOfFin rfl ⟨i, hi⟩ := by simp [f, hi]
  have hmem (i : ℕ) (hi : i < 2 * m) : f i ∈ A := by
    rw [enum i (hi.trans_le hm)]
    exact orderEmbOfFin_mem ..
  have mono : StrictMonoOn f (range (2 * m) : Set ℕ) := by
    intro i hi j hj hij
    rw [enum i ((mem_range.mp hi).trans_le hm), enum j ((mem_range.mp hj).trans_le hm)]
    exact (A.orderEmbOfFin rfl).strictMono hij
  have inj {S : Finset ℕ} (hs : S ⊆ range (2 * m)) : Set.InjOn f S := mono.injOn.mono hs
  have sub {S : Finset ℕ} (hs : S ⊆ range (2 * m)) : S.image f ⊆ A := by
    rintro _ hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hmem _ (mem_range.mp (hs hi))
  rw [pow_two]
  apply middle_chain m N f (fun h hj => mono (mem_range.mpr (h.trans hj)) (mem_range.mpr hj) h)
    (fun i hi => (mem_Icc.mp (hA (hmem i hi))).2)
  intro S hs T ht hn hn' he
  by_contra hne
  have hc : (S.image f).card ≠ (T.image f).card := by
    rwa [card_image_of_injOn (inj hs), card_image_of_injOn (inj ht)]
  have h := hadm _ (sub hs) _ (sub ht) (hn.image f) (hn'.image f) hc
  rw [sum_image (inj hs), sum_image (inj ht)] at h
  apply h
  exact_mod_cast he

private lemma eventual_upper (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ A ⊆ Finset.Icc 1 N, HasDisjointSubsetSumLevels A → (A.card : ℝ) ≤ (2 + ε) * Real.sqrt N := by
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
  filter_upwards [eventually_ge_atTop (M ^ 2)] with N hN
  intro A hA ha
  have h := finite_upper N A hA ha
  have h' : ((A.card / 2 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) + 1 := by exact_mod_cast h
  have h₁ : (A.card : ℝ) ≤ 2 * ((A.card / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show A.card ≤ 2 * (A.card / 2) + 1 by omega)
  have hN' : (M : ℝ) ^ 2 ≤ N := by exact_mod_cast hN
  have hs := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hs₀ := Real.sqrt_nonneg (N : ℝ)
  have hMs : (M : ℝ) ≤ Real.sqrt N := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hh : ((A.card / 2 : ℕ) : ℝ) ≤ Real.sqrt N + 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (A.card / 2)]
  have he := (div_lt_iff₀ hε).mp hM
  nlinarith only [he, mul_le_mul_of_nonneg_right hMs hε.le, h₁, hh]

/--
Resolved true: Deshouillers and Freiman proved `k(N) ∼ 2 N^{1/2}` for all large `N` (Straus had
shown `lim inf k(N) / N^{1/2} ≥ 2`); erdosproblems.com/874 lists the problem as proved. Source: T.
F. Bloom, Erdős Problems, Problem #874, https://www.erdosproblems.com/874 (status PROVED);
resolution: J.-M. Deshouillers and G. A. Freiman, On an additive problem of Erdős and Straus, 2,
Astérisque 258 (1999), 141-148, abstract: an admissible set in [1, N] (sums of s and of t pairwise
distinct elements disjoint for s ≠ t) has maximal cardinality when it consists of consecutive
integers at the upper end of [1, N], as Erdős conjectured, proved for N sufficiently large;
erdosproblems.com/874: Straus showed (N - k, N] admissible for k = 2m - 1 when N ∈ [m², m² + m) and
k = 2m when N ∈ [m² + m, (m + 1)²), and the conjecture k(N) ∼ 2N^{1/2} was proved (for all large N)
by Deshouillers and Freiman, https://doi.org/10.24033/ast.442.
-/
public theorem disjointSubsetSumLevelsAsymptotic_holds : disjointSubsetSumLevelsAsymptotic := by
  intro ε hε
  exact (eventual_lower ε hε).and (eventual_upper ε hε)

end MathlibExt.NumberTheory.DisjointSubsetSumLevelsErdosProblem874Wanted

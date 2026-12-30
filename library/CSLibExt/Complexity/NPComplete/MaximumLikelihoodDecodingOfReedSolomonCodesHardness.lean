/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.Coding.BinaryTrinomialAlphabet
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.LinearCombination

/-!
# SAT reduces to MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES

This module proves `satDec_polyManyOneRed_maximumLikelihoodDecodingOfReedSolomonCodes`: SAT
reduces to MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES. The reduction passes through EXACT
COVER BY 3-SETS.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

open Polynomial Finset Cslib.CodingTheory
open ExactCoverBy3Sets (ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)

/-! ### Decoding and sums of evaluation points -/

-- The target at a point `x` is `x ^ k * (x + s)`. The polynomials `X ^ k * (X + s) - p` with `p` of
-- degree less than `k` are the monic polynomials of degree `k + 1` with coefficient `s` at `X ^ k`,
-- so `k + 1` of the points are the zeros of one of them exactly when these points sum to `-s`.
private theorem exists_codeword_iff {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} {x : ℕ → F}
    (hx : Set.InjOn x (range n)) (s : F) :
    (∃ c ∈ ReedSolomon.code (fun j : Fin n => x j) k,
      hammingDist c (fun j : Fin n => x j ^ k * (x j + s)) + (k + 1) ≤ n) ↔
      ∃ T ⊆ range n, #T = k + 1 ∧ ∑ j ∈ T, x j + s = 0 := by
  let g : F[X] := X ^ k * (X + C s)
  have mon : g.Monic := (monic_X_pow k).mul (monic_X_add_C s)
  have deg : g.natDegree = k + 1 := by
    rw [(monic_X_pow k).natDegree_mul (monic_X_add_C s), natDegree_X_pow, natDegree_X_add_C]
  have hk : g.coeff k = s := by simp [g, coeff_X_pow_mul']
  have dist (p : F[X]) : hammingDist (ReedSolomon.encode (fun j : Fin n => x j) p)
      (fun j : Fin n => x j ^ k * (x j + s)) + #{j : Fin n | p.eval (x j) = g.eval (x j)} = n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun j => p.eval (x j) = g.eval (x j))
    rw [card_univ, Fintype.card_fin, add_comm] at h
    refine Eq.trans (congrArg (· + _) (congrArg card (filter_congr fun j _ => ?_))) h
    simp [ReedSolomon.encode, g]
  constructor
  · rintro ⟨c, hc, hd⟩
    obtain ⟨p, hp, rfl⟩ := ReedSolomon.mem_code.mp hc
    have hn := dist p
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (n := k + 1)
      (s := {j : Fin n | p.eval (x j) = g.eval (x j)}) (by omega)
    have hT : ∀ j ∈ S.map Fin.valEmbedding, j ∈ range n ∧ p.eval (x j) = g.eval (x j) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact ⟨mem_range.mpr i.isLt, (mem_filter.mp (hS hi)).2⟩
    rw [← card_map Fin.valEmbedding] at hc
    generalize S.map Fin.valEmbedding = T at hT hc
    refine ⟨T, fun j hj => (hT j hj).1, hc, ?_⟩
    have he : g - p = ∏ j ∈ T, (X - C (x j)) := by
      refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun j _ =>
        monic_X_sub_C _) (mon.sub_of_left ?_) (prod_dvd_of_coprime ?_ ?_) ?_
      · rw [degree_eq_natDegree mon.ne_zero, deg]
        exact hp.trans (by exact_mod_cast Nat.lt_succ_self k)
      · intro i hi j hj hij
        exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun h =>
          hij (hx (hT i hi).1 (hT j hj).1 h)))
      · intro j hj
        rw [dvd_iff_isRoot, IsRoot.def, eval_sub, (hT j hj).2, sub_self]
      · rw [natDegree_finsetProd_X_sub_C_eq_card, hc, ← deg]
        exact natDegree_sub_le_of_le le_rfl
          ((natDegree_le_of_degree_le hp.le).trans (by omega)) |>.trans (max_self _).le
    have h1 := congrArg (fun r : F[X] => r.coeff k) he
    have h2 := prod_X_sub_C_coeff_card_pred T x (by omega)
    rw [hc, Nat.add_sub_cancel] at h2
    simp only [coeff_sub, hk, h2, coeff_eq_zero_of_degree_lt hp, sub_zero] at h1
    rw [h1, add_neg_cancel]
  · rintro ⟨T, hT, hc, hs⟩
    let r : F[X] := ∏ j ∈ T, (X - C (x j))
    have mon' : r.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have deg' : r.natDegree = k + 1 := (natDegree_finsetProd_X_sub_C_eq_card T x).trans hc
    have hk' : r.coeff k = -∑ j ∈ T, x j := by
      have h := prod_X_sub_C_coeff_card_pred T x (by omega)
      rwa [hc] at h
    have hp : (g - r).degree < k := by
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      rw [coeff_sub]
      rcases hi.eq_or_lt with rfl | hi
      · rw [hk, hk', sub_neg_eq_add, add_comm, hs]
      rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | hi
      · rw [Nat.succ_eq_add_one, show g.coeff (k + 1) = 1 from deg ▸ mon.coeff_natDegree,
          show r.coeff (k + 1) = 1 from deg' ▸ mon'.coeff_natDegree, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hi),
          coeff_eq_zero_of_natDegree_lt (deg'.trans_lt hi), sub_zero]
    refine ⟨_, ReedSolomon.mem_code.mpr ⟨g - r, hp, rfl⟩, ?_⟩
    have hn := dist (g - r)
    have h : k + 1 ≤ #{j : Fin n | (g - r).eval (x j) = g.eval (x j)} := by
      rw [← hc, ← card_attachFin T fun j hj => mem_range.mp (hT hj)]
      refine card_le_card fun j hj => ?_
      rw [mem_filter, eval_sub, sub_eq_self, eval_prod]
      exact ⟨mem_univ _, prod_eq_zero (mem_attachFin _ |>.mp hj) (by simp)⟩
    omega

/-! ### Exact covers and sums over the field of two elements -/

private theorem bit_eq (b : Bool) : bit b = if b = true then 1 else 0 := by
  cases b <;> rfl

private theorem cover_iff_index {q : ℕ} {C : List (List ℕ)} : ExactCoverBy3SetsFeasible (q, C) ↔
    ∃ A ⊆ range C.length, ∀ u < 3 * q, ∃! i, i ∈ A ∧ u ∈ C.getD i [] := by
  constructor
  · rintro ⟨sub, hsub, h⟩
    refine ⟨{i ∈ range C.length | C.getD i [] ∈ sub ∧ C.idxOf (C.getD i []) = i},
      filter_subset _ _, fun u hu => ?_⟩
    obtain ⟨s, ⟨hs, hus⟩, huniq⟩ := h u hu
    have hi := List.idxOf_lt_length_iff.mpr (hsub.subset hs)
    have hg : C.getD (C.idxOf s) [] = s := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
    refine ⟨C.idxOf s, ⟨mem_filter.mpr ⟨mem_range.mpr hi, hg.symm ▸ ⟨hs, rfl⟩⟩, hg.symm ▸ hus⟩, ?_⟩
    rintro i ⟨hi, hui⟩
    obtain ⟨_, hm, he⟩ := mem_filter.mp hi
    rw [← he, huniq _ ⟨hm, hui⟩]
  · rintro ⟨A, hA, h⟩
    refine ⟨((List.range C.length).filter (· ∈ A)).map (C.getD · []), ?_, fun u hu => ?_⟩
    · have he : (List.range C.length).map (C.getD · []) = C := by
        apply List.ext_getElem (by simp)
        intro i _ hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      conv_rhs => rw [← he]
      exact List.filter_sublist.map _
    · obtain ⟨i, ⟨hi, hui⟩, huniq⟩ := h u hu
      refine ⟨C.getD i [], ⟨List.mem_map.mpr ⟨i, by simpa [hi] using hA hi, rfl⟩, hui⟩, ?_⟩
      rintro s ⟨hs, hus⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
      rw [huniq k ⟨by simpa using (List.mem_filter.mp hk).2, hus⟩]

private theorem cover_iff_sum {q : ℕ} {C : List (List ℕ)}
    (hC : ExactCoverBy3Sets.WellFormed (q, C)) : ExactCoverBy3SetsFeasible (q, C) ↔
      ∃ A ⊆ range C.length, #A = q ∧
        ∀ u < 3 * q, ∑ i ∈ A, bit (decide (u ∈ C.getD i [])) = 1 := by
  rw [cover_iff_index]
  refine exists_congr fun A => and_congr_right fun hA => ?_
  let count (u : ℕ) := #{i ∈ A | u ∈ C.getD i []}
  have hsum (u : ℕ) : ∑ i ∈ A, bit (decide (u ∈ C.getD i [])) = (count u : ZMod 2) := by
    simp [bit_eq, count]
  have hone (u : ℕ) : (∃! i, i ∈ A ∧ u ∈ C.getD i []) ↔ count u = 1 := by
    simp only [count, card_eq_one, eq_singleton_iff_unique_mem, ExistsUnique, mem_filter]
  have hdouble : ∑ u ∈ range (3 * q), count u = 3 * #A := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (t := A) fun u i =>
      u ∈ C.getD i []).trans ((sum_congr rfl fun i hi => ?_).trans (sum_const 3))
      |>.trans (mul_comm _ _)
    have hi := mem_range.mp (hA hi)
    obtain ⟨hl, hn, hb⟩ := hC _ (List.getElem_mem hi)
    refine Eq.trans (congrArg card ?_) ((List.toFinset_card_of_nodup hn).trans hl)
    ext u
    rw [mem_bipartiteBelow, mem_range, List.mem_toFinset, List.getD_eq_getElem _ _ hi]
    exact ⟨And.right, fun h => ⟨hb u h, h⟩⟩
  simp only [hsum, hone]
  constructor
  · intro h
    have h1 := hdouble.symm.trans (sum_congr rfl fun u hu => h u (mem_range.mp hu))
    rw [sum_const, card_range, smul_eq_mul] at h1
    exact ⟨by omega, fun u hu => by rw [h u hu, Nat.cast_one]⟩
  · rintro ⟨hc, h⟩
    have hle : ∀ u ∈ range (3 * q), 1 ≤ count u := by
      intro u hu
      refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
      have := h u (mem_range.mp hu)
      simp [h0] at this
    have heq := (sum_eq_sum_iff_of_le hle).mp (by rw [hdouble, hc]; simp [mul_comm])
    exact fun u hu => (heq u (mem_range.mpr hu)).symm

/-! ### The points of an exact cover instance -/

-- With `N` listed sets there are `2N + 1` points. Point `j < N` stands for the `j`-th set and
-- carries the tag `j`; point `N + i` stands for no set and carries the tag `i`. So a listed set
-- can occur twice, and the tag `N` of the last point belongs to no other point.
private def tag (N j : ℕ) : ℕ := if j < N then j else j - N

-- Bit `p` of point `j`: the set occupies the bits below `a`, and the tag `i` the bit `a + i`.
private def mark (a : ℕ) (C : List (List ℕ)) (j p : ℕ) : Bool :=
  decide (p ∈ C.getD j [] ∨ p = a + tag C.length j)

private theorem tag_low {N i : ℕ} (h : i < N) : tag N i = i := ite_eq_left h

private theorem tag_high (N i : ℕ) : tag N (N + i) = i := by simp [tag]

private theorem mark_low {a u : ℕ} (C : List (List ℕ)) (j : ℕ) (hu : u < a) :
    mark a C j u = decide (u ∈ C.getD j []) :=
  decide_eq_decide.mpr (or_iff_left (by omega))

private theorem mark_high {a : ℕ} {C : List (List ℕ)} (hC : ∀ s ∈ C, ∀ u ∈ s, u < a) (j i : ℕ) :
    mark a C j (a + i) = decide (i = tag C.length j) := by
  refine decide_eq_decide.mpr ((or_iff_right fun h => ?_).trans Nat.add_left_cancel_iff)
  rcases lt_or_ge j C.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj] at h
    exact absurd (hC _ (List.getElem_mem hj) _ h) (by omega)
  · rw [List.getD_eq_default _ _ hj] at h
    exact List.not_mem_nil h

private theorem mark_injOn {a m : ℕ} {C : List (List ℕ)} (hC : ∀ s ∈ C, ∀ u ∈ s, u < a)
    (h0 : ∀ s ∈ C, s ≠ []) (hm : a + C.length + 1 ≤ m) {j k : ℕ}
    (hj : j < C.length + (C.length + 1)) (h : ∀ p < m, mark a C j p = mark a C k p) : j = k := by
  have ht : tag C.length j = tag C.length k := by
    have := h (a + tag C.length j) (by unfold tag; split <;> omega)
    rw [mark_high hC, mark_high hC, decide_eq_true rfl] at this
    exact of_decide_eq_true this.symm
  have key {j k : ℕ} (hj : j < C.length) (hk : ¬k < C.length) :
      ¬∀ p < m, mark a C j p = mark a C k p := by
    intro h
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (h0 _ (List.getElem_mem hj))
    have hua := hC _ (List.getElem_mem hj) u hu
    have := h u (by omega)
    rw [mark_low C j hua, mark_low C k hua, List.getD_eq_getElem _ _ hj,
      List.getD_eq_default _ _ (not_lt.mp hk)] at this
    simp [hu] at this
  unfold tag at ht
  split at ht <;> split at ht
  · exact ht
  · exact (key ‹_› ‹_› h).elim
  · exact (key ‹_› ‹_› fun p hp => (h p hp).symm).elim
  · omega

private theorem sum_split {M : Type*} [AddCommMonoid M] {N : ℕ} {T : Finset ℕ}
    (hT : T ⊆ range (N + (N + 1))) (f : ℕ → M) :
    ∑ j ∈ T, f j = ∑ i ∈ range N, (if i ∈ T then f i else 0) +
      ∑ i ∈ range (N + 1), if N + i ∈ T then f (N + i) else 0 := by
  rw [← sum_range_add (fun j => if j ∈ T then f j else 0), sum_ite_mem, inter_eq_right.mpr hT]

private theorem sum_pairs {M : Type*} [AddCommMonoid M] {N : ℕ} {T A : Finset ℕ}
    (hT : T ⊆ range (N + (N + 1))) (hA : A ⊆ range N) (h1 : ∀ i < N, i ∈ T ↔ i ∈ A)
    (h2 : ∀ i < N + 1, N + i ∈ T ↔ i ∈ A) (f : ℕ → M) :
    ∑ j ∈ T, f j = ∑ i ∈ A, (f i + f (N + i)) := by
  have hN : N + N ∉ T := fun h => by simpa using hA ((h2 N (by omega)).mp h)
  rw [sum_split hT, sum_range_succ, ite_eq_right hN, add_zero, ← sum_add_distrib,
    ← inter_eq_right.mpr hA, ← sum_ite_mem]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  simp only [h1 i hi, h2 i (by omega)]
  split <;> simp

private theorem sum_tag {N i : ℕ} {T : Finset ℕ} (hT : T ⊆ range (N + (N + 1))) :
    ∑ j ∈ T, bit (decide (i = tag N j)) = (if i ∈ range N then if i ∈ T then 1 else 0 else 0) +
      if i ∈ range (N + 1) then if N + i ∈ T then 1 else 0 else 0 := by
  rw [sum_split hT, ← sum_ite_eq (range N) i fun k => if k ∈ T then (1 : ZMod 2) else 0,
    ← sum_ite_eq (range (N + 1)) i fun k => if N + k ∈ T then (1 : ZMod 2) else 0]
  congr 1 <;> refine sum_congr rfl fun k hk => ?_
  · rw [tag_low (mem_range.mp hk)]
    by_cases hik : i = k <;> simp [hik, bit_eq]
  · rw [tag_high N k]
    by_cases hik : i = k <;> simp [hik, bit_eq]

-- The points of `T` sum to the vector with the `a` lowest bits set exactly when `T` consists of
-- the pairs `i`, `N + i` for the indices `i` of sets whose sum has all its `a` bits set.
private theorem sum_mark_iff {a m : ℕ} {C : List (List ℕ)} (hC : ∀ s ∈ C, ∀ u ∈ s, u < a)
    (hm : a + C.length + 1 ≤ m) (q : ℕ) :
    (∃ T ⊆ range (C.length + (C.length + 1)), #T = 2 * q ∧
      ∀ p < m, ∑ j ∈ T, bit (mark a C j p) + bit (decide (p < a)) = 0) ↔
    ∃ A ⊆ range C.length, #A = q ∧
      ∀ u < a, ∑ i ∈ A, bit (decide (u ∈ C.getD i [])) = 1 := by
  have key {T A : Finset ℕ} (hT : T ⊆ range (C.length + (C.length + 1))) (hA : A ⊆ range C.length)
      (h1 : ∀ i < C.length, i ∈ T ↔ i ∈ A) (h2 : ∀ i < C.length + 1, C.length + i ∈ T ↔ i ∈ A) :
      #T = 2 * #A ∧ ∀ u < a, ∑ j ∈ T, bit (mark a C j u) =
        ∑ i ∈ A, bit (decide (u ∈ C.getD i [])) := by
    refine ⟨?_, fun u hu => ?_⟩
    · rw [card_eq_sum_ones, sum_pairs hT hA h1 h2]
      simp [mul_comm]
    · rw [sum_pairs hT hA h1 h2]
      refine sum_congr rfl fun i _ => ?_
      rw [mark_low C _ hu, mark_low C _ hu, List.getD_eq_default (n := C.length + i) _ _ (by omega)]
      simp [bit_eq]
  have hone : ∀ z : ZMod 2, z + 1 = 0 ↔ z = 1 := by decide
  constructor
  · rintro ⟨T, hT, hc, h⟩
    have hiff (i : ℕ) (hi : i < C.length + 1) :
        C.length + i ∈ T ↔ i ∈ (range C.length).filter (· ∈ T) := by
      have h0 := h (a + i) (by omega)
      simp only [mark_high hC, sum_tag hT, mem_range, hi, show ¬a + i < a by omega,
        decide_false, show bit false = 0 from rfl] at h0
      rw [mem_filter, mem_range]
      by_cases hiN : i < C.length <;> by_cases h1 : i ∈ T <;> by_cases h2 : C.length + i ∈ T <;>
        simp [hiN, h1, h2] at h0 ⊢
    obtain ⟨k1, k2⟩ := key hT (filter_subset _ _) (by simp +contextual) hiff
    refine ⟨(range C.length).filter (· ∈ T), filter_subset _ _, by omega, fun u hu => ?_⟩
    have h0 := h u (by omega)
    rw [k2 u hu, decide_eq_true hu] at h0
    exact (hone _).mp h0
  · rintro ⟨A, hA, hc, h⟩
    have hT : (range (C.length + (C.length + 1))).filter (tag C.length · ∈ A) ⊆
      range (C.length + (C.length + 1)) := filter_subset _ _
    have h1 (i : ℕ) (hi : i < C.length) :
        i ∈ (range (C.length + (C.length + 1))).filter (tag C.length · ∈ A) ↔ i ∈ A := by
      rw [mem_filter, mem_range, tag_low hi, and_iff_right (by omega)]
    have h2 (i : ℕ) (hi : i < C.length + 1) :
        C.length + i ∈ (range (C.length + (C.length + 1))).filter (tag C.length · ∈ A) ↔ i ∈ A := by
      rw [mem_filter, mem_range, tag_high, and_iff_right (by omega)]
    obtain ⟨k1, k2⟩ := key hT hA h1 h2
    refine ⟨_, hT, by omega, fun p hp => ?_⟩
    rcases lt_or_ge p a with hpa | hpa
    · rw [k2 p hpa, h p hpa, decide_eq_true hpa]
      exact (hone 1).mpr rfl
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hpa
      rw [sum_pairs hT hA h1 h2, sum_eq_zero fun k hk => ?_, decide_eq_false (by omega), zero_add]
      · rfl
      · rw [mark_high hC, mark_high hC, tag_low (mem_range.mp (hA hk)), tag_high]
        exact CharTwo.add_self_eq_zero _

/-! ### Arithmetic modulo the trinomial `X ^ (2t) + X ^ t + 1` -/

private def xorSum (l : List ℕ) (f : ℕ → Bool) : Bool := l.foldl (fun b j => b ^^ f j) false

-- Bit `p < 2t` of `α ^ r` for `r < 3t`, where `α` is a root of the trinomial.
private def powBit (t r p : ℕ) : Bool :=
  decide (p = r) || (decide (2 * t < r + 1) && (decide (p + 2 * t = r) || decide (p + t = r)))

-- The product of two elements given by their bits; `l` lists the positions `0, …, 2t - 1`. The
-- exponents are reduced modulo `3t`, since `α ^ (3t) = 1`.
private def mul (t : ℕ) (l : List ℕ) (u v : List Bool) : List Bool :=
  l.map fun p => xorSum l fun j => xorSum l fun k =>
    u.getD j false && (v.getD k false && powBit t ((j + k) % (3 * t)) p)

private theorem bit_xor (x y : Bool) : bit (x ^^ y) = bit x + bit y := by
  revert x y
  decide

private theorem bit_and (x y : Bool) : bit (x && y) = bit x * bit y := by
  revert x y
  decide

private theorem bit_xorSum (m : ℕ) (f : ℕ → Bool) :
    bit (xorSum (List.range m) f) = ∑ j ∈ range m, bit (f j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [xorSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, bit_xor,
      sum_range_succ, ← ih, xorSum]

section field

variable {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance} {t : ℕ}

private theorem toField_map_range (m : ℕ) (b : ℕ → Bool) : toField i ((List.range m).map b) =
    ∑ p ∈ range m, AdjoinRoot.of (modulus i) (bit (b p)) * AdjoinRoot.root (modulus i) ^ p := by
  rw [toField, List.length_map, List.length_range]
  refine sum_congr rfl fun p hp => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getElem_range]

private theorem root_pow (hi : modulus i = X ^ (2 * t) + X ^ t + 1) :
    AdjoinRoot.root (modulus i) ^ (2 * t) = AdjoinRoot.root (modulus i) ^ t + 1 ∧
      AdjoinRoot.root (modulus i) ^ (3 * t) = 1 := by
  have h2 : (2 : AdjoinRoot (modulus i)) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of (modulus i)) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have h : AdjoinRoot.mk (modulus i) (X ^ (2 * t) + X ^ t + 1) = 0 := by
    rw [← hi]
    exact AdjoinRoot.mk_self
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  constructor
  · linear_combination h - (AdjoinRoot.root (modulus i) ^ t + 1) * h2
  · linear_combination (AdjoinRoot.root (modulus i) ^ t - 1) * h

private theorem sum_powBit (hi : modulus i = X ^ (2 * t) + X ^ t + 1) {r : ℕ} (hr : r < 3 * t) :
    ∑ p ∈ range (2 * t), AdjoinRoot.of (modulus i) (bit (powBit t r p)) *
      AdjoinRoot.root (modulus i) ^ p = AdjoinRoot.root (modulus i) ^ r := by
  rcases lt_or_ge r (2 * t) with h | h
  · have hb (p : ℕ) : powBit t r p = decide (p = r) := by
      simp [powBit, show ¬2 * t < r + 1 by omega]
    rw [sum_eq_single_of_mem r (mem_range.mpr h) fun p _ hp => by simp [hb, hp, bit_eq]]
    simp [hb, bit_eq]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hb (p : ℕ) (hp : p < 2 * t) : powBit t (2 * t + d) p = decide (p = d ∨ p = t + d) := by
      rw [powBit, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [sum_eq_add_of_mem d (t + d) (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
      (by omega) fun p hp h => by simp [hb p (mem_range.mp hp), h.1, h.2, bit_eq],
      hb d (by omega), hb (t + d) (by omega), pow_add _ (2 * t), (root_pow hi).1, add_mul,
      ← pow_add, add_comm]
    simp [bit_eq]

private theorem toField_mul (hi : modulus i = X ^ (2 * t) + X ^ t + 1) (ht : 0 < t)
    {u v : List Bool} (hu : u.length = 2 * t) (hv : v.length = 2 * t) :
    toField i (mul t (List.range (2 * t)) u v) = toField i u * toField i v := by
  rw [mul, toField_map_range, toField, toField, hu, hv, sum_mul_sum]
  simp only [bit_xorSum, bit_and, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h := sum_powBit hi (Nat.mod_lt (j + k) (show 0 < 3 * t by omega))
  have hr : AdjoinRoot.root (modulus i) ^ ((j + k) % (3 * t)) =
      AdjoinRoot.root (modulus i) ^ (j + k) := by
    conv_rhs => rw [← Nat.mod_add_div (j + k) (3 * t), pow_add, pow_mul, (root_pow hi).2,
      one_pow, mul_one]
  rw [hr, pow_add] at h
  simp only [mul_assoc, ← mul_sum, h]
  ring

-- The powers `α ^ p` for `p < 2t` are linearly independent over the field of two elements.
private theorem coeff_eq_zero (hi : modulus i = X ^ (2 * t) + X ^ t + 1) (ht : 0 < t)
    {c : ℕ → ZMod 2} (h : ∑ p ∈ range (2 * t), AdjoinRoot.of (modulus i) (c p) *
      AdjoinRoot.root (modulus i) ^ p = 0) {p : ℕ} (hp : p < 2 * t) : c p = 0 := by
  let g : (ZMod 2)[X] := ∑ p ∈ range (2 * t), C (c p) * X ^ p
  have hg (p : ℕ) : g.coeff p = if p < 2 * t then c p else 0 := by
    simp [g, coeff_C_mul, coeff_X_pow]
  have h0 : AdjoinRoot.mk (modulus i) g = 0 := by
    simpa [g, map_sum, map_mul, map_pow] using h
  have hd : (modulus i).coeff (2 * t) = 1 := by
    simp [hi, coeff_X_pow, coeff_one, ht.ne', show 2 * t ≠ t by omega]
  have hz : g = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.mp h0) (lt_of_lt_of_le ?_
      (le_degree_of_ne_zero (n := 2 * t) (hd ▸ one_ne_zero)))
    rw [degree_lt_iff_coeff_zero]
    exact fun p hp => (hg p).trans (ite_eq_right (by omega))
  have := hg p
  rwa [hz, coeff_zero, ite_eq_left hp, eq_comm] at this

end field

/-! ### The decoding instance of an exact cover instance -/

-- The bits of the trinomial.
private def modulusBits (t : ℕ) : List Bool :=
  (List.range (2 * t + 1)).map fun j => decide (j = 0) || (decide (j = t) || decide (j = 2 * t))

-- The bits of point `j`.
private def pointBits (a t : ℕ) (C : List (List ℕ)) (j : ℕ) : List Bool :=
  (List.range (2 * t)).map (mark a C j)

-- The bits of `x ^ k * (x + s)`, where `x` is point `j` and `s` has the `a` lowest bits set.
private def targetBits (a t k : ℕ) (C : List (List ℕ)) (j : ℕ) : List Bool :=
  (List.range k).foldl (fun z _ => mul t (List.range (2 * t)) (pointBits a t C j) z)
    ((List.range (2 * t)).map fun p => mark a C j p ^^ decide (p < a))

-- For `N` listed sets the bound on the distance is `2N + 1 - 2q`, so a codeword within it agrees
-- with the target at `2q` of the `2N + 1` points.
private def decodingInstance (q t : ℕ) (C : List (List ℕ)) :
    MaximumLikelihoodDecodingOfReedSolomonCodesInstance :=
  (modulusBits t, (List.range (C.length + (C.length + 1))).map (pointBits (3 * q) t C),
    2 * q - 1, (List.range (C.length + (C.length + 1))).map (targetBits (3 * q) t (2 * q - 1) C),
    2 * C.length - 2 * q + 1)

private theorem modulus_decodingInstance (q : ℕ) {t : ℕ} (ht : 0 < t) (C : List (List ℕ)) :
    modulus (decodingInstance q t C) = X ^ (2 * t) + X ^ t + 1 := by
  have hb (j : ℕ) (hj : j < 2 * t + 1) : bit ((modulusBits t).getD j false) =
      if j = 0 ∨ j = t ∨ j = 2 * t then 1 else 0 := by
    simp [modulusBits, hj, bit_eq]
  have hs : ({2 * t, t, 0} : Finset ℕ) ⊆ range (2 * t + 1) := by
    intro j
    simp only [mem_insert, mem_singleton, mem_range]
    omega
  change ∑ j ∈ range (modulusBits t).length, monomial j (bit ((modulusBits t).getD j false)) = _
  rw [show (modulusBits t).length = 2 * t + 1 by simp [modulusBits],
    ← sum_subset hs fun j hj h => ?_, sum_insert (by simp [ht.ne']), sum_insert (by simp [ht.ne']),
    sum_singleton, hb _ (by omega), hb _ (by omega), hb _ (by omega)]
  · simp [monomial_one_right_eq_X_pow, add_assoc]
  · simp only [mem_insert, mem_singleton] at h
    rw [hb j (mem_range.mp hj), ite_eq_right (by omega), map_zero]

private theorem length_targetBits (a t k : ℕ) (C : List (List ℕ)) (j : ℕ) :
    (targetBits a t k C j).length = 2 * t := by
  cases k with
  | zero => simp [targetBits]
  | succ k => simp [targetBits, List.range_succ, mul]

private theorem toField_targetBits {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    {t : ℕ} (hi : modulus i = X ^ (2 * t) + X ^ t + 1) (ht : 0 < t) (a k : ℕ)
    (C : List (List ℕ)) (j : ℕ) :
    toField i (targetBits a t k C j) = toField i (pointBits a t C j) ^ k *
      (toField i (pointBits a t C j) +
        toField i ((List.range (2 * t)).map fun p => decide (p < a))) := by
  induction k with
  | zero =>
    rw [targetBits, List.range_zero, List.foldl_nil, pow_zero, one_mul, pointBits,
      toField_map_range, toField_map_range, toField_map_range, ← sum_add_distrib]
    simp only [bit_xor, map_add, add_mul]
  | succ k ih =>
    rw [targetBits, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← targetBits, toField_mul hi ht (by simp [pointBits]) (length_targetBits a t k C j), ih]
    ring

private theorem decodingInstance_iff {q t : ℕ} {C : List (List ℕ)}
    (hC : ExactCoverBy3Sets.WellFormed (q, C)) (hq : 1 ≤ q) (hqC : q ≤ C.length)
    (hi : Irreducible (X ^ (2 * t) + X ^ t + 1 : (ZMod 2)[X]))
    (hm : 3 * q + C.length + 1 ≤ 2 * t) :
    WellFormed (decodingInstance q t C) ∧
      MaximumLikelihoodDecodingOfReedSolomonCodesFeasible (decodingInstance q t C) ↔
        ExactCoverBy3SetsFeasible (q, C) := by
  have hf := modulus_decodingInstance q (show 0 < t by omega) C
  have hb : ∀ s ∈ C, ∀ u ∈ s, u < 3 * q := fun s hs => (hC s hs).2.2
  have h0 : ∀ s ∈ C, s ≠ [] := fun s hs h => by simpa [h] using (hC s hs).1
  have hirr : Irreducible (modulus (decodingInstance q t C)) := hf ▸ hi
  have hn : (decodingInstance q t C).2.1.length = C.length + (C.length + 1) := by
    simp [decodingInstance]
  have hw : WellFormed (decodingInstance q t C) := by
    refine ⟨?_, ?_, hirr, ?_, ?_, ?_, ?_, show 0 < 2 * q - 1 by omega, ?_, Nat.succ_pos _⟩
    · simp [decodingInstance, modulusBits]
      omega
    · simp [decodingInstance, modulusBits, List.range_succ]
    · simp [decodingInstance, modulusBits, pointBits]
    · refine List.Nodup.map_on (fun j hj k hk h => ?_) List.nodup_range
      refine mark_injOn hb h0 hm (List.mem_range.mp hj) fun p hp => ?_
      exact List.map_inj_left.mp h p (List.mem_range.mpr hp)
    · simp [decodingInstance]
    · simp [decodingInstance, modulusBits, length_targetBits]
    · rw [hn]
      change 2 * q - 1 ≤ _
      omega
  rw [and_iff_right hw, cover_iff_sum hC, ← sum_mark_iff hb hm]
  let : Fact (Irreducible (modulus (decodingInstance q t C))) := ⟨hirr⟩
  let x (j : ℕ) := toField (decodingInstance q t C) (pointBits (3 * q) t C j)
  let s := toField (decodingInstance q t C) ((List.range (2 * t)).map fun p => decide (p < 3 * q))
  have hx : Set.InjOn x (range (decodingInstance q t C).2.1.length) := by
    rw [hn]
    intro j hj k _ h
    refine mark_injOn hb h0 hm (by simpa using hj) fun p hp => ?_
    have h1 := coeff_eq_zero hf (by omega) (c := fun p =>
      bit (mark (3 * q) C j p) - bit (mark (3 * q) C k p)) (by
        simp only [map_sub, sub_mul, sum_sub_distrib, ← toField_map_range]
        exact sub_eq_zero.mpr h) hp
    revert h1
    generalize mark (3 * q) C j p = b
    generalize mark (3 * q) C k p = c
    revert b c
    decide
  have hsum (T : Finset ℕ) : ∑ j ∈ T, x j + s = 0 ↔
      ∀ p < 2 * t, ∑ j ∈ T, bit (mark (3 * q) C j p) + bit (decide (p < 3 * q)) = 0 := by
    have he : ∑ j ∈ T, x j + s = ∑ p ∈ range (2 * t), AdjoinRoot.of _
        (∑ j ∈ T, bit (mark (3 * q) C j p) + bit (decide (p < 3 * q))) * AdjoinRoot.root _ ^ p := by
      simp only [x, s, pointBits, toField_map_range, map_add, map_sum, add_mul, sum_mul,
        sum_add_distrib]
      rw [sum_comm]
    rw [he]
    refine ⟨fun h p => coeff_eq_zero hf (by omega) h, fun h => sum_eq_zero fun p hp => ?_⟩
    rw [h p (mem_range.mp hp), map_zero, zero_mul]
  have hget {n k : ℕ} (f : ℕ → List Bool) (h : k < n) : ((List.range n).map f).getD k [] = f k := by
    simp [h]
  have hp : points (decodingInstance q t C) = fun j : Fin _ => x j := by
    funext j
    refine congrArg (toField _) ?_
    rw [Fin.getElem_fin, ← List.getD_eq_getElem _ []]
    exact hget _ (hn ▸ j.isLt)
  have hy : target (decodingInstance q t C) = fun j : Fin _ => x j ^ (2 * q - 1) * (x j + s) := by
    funext j
    rw [← toField_targetBits hf (by omega)]
    exact congrArg (toField _) (hget _ (hn ▸ j.isLt))
  refine Iff.trans ?_ ((exists_codeword_iff (k := 2 * q - 1) hx s).trans ?_)
  · rw [← hp, ← hy]
    have hw : (decodingInstance q t C).2.2.2.2 + (2 * q - 1 + 1) =
        (decodingInstance q t C).2.1.length := by
      rw [hn]
      change 2 * C.length - 2 * q + 1 + _ = _
      omega
    constructor
    · rintro ⟨_, c, hc, hd⟩
      exact ⟨c, hc, (Nat.add_le_add_right hd _).trans hw.le⟩
    · rintro ⟨c, hc, hd⟩
      exact ⟨hirr, c, hc, Nat.le_of_add_le_add_right (hd.trans hw.ge)⟩
  · simp only [hsum]
    rw [hn, show 2 * q - 1 + 1 = 2 * q by omega]

/-! ### The decoding instance is computed in polynomial time -/

section polyTime

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Inside a map or a fold over a list the input is the first component of a pair.
private theorem rawUp {f : α → γ} (hf : PolyRaw f) : PolyRaw fun p : α × β => f p.1 :=
  PolyRaw.fst.comp hf

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decide (f x = g x) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decide (f x < g x) := (hf.pair hg).comp PolyRaw.natLt

-- A left fold whose step also reads the input.
private theorem rawFold {l : α → List β} {g : α → γ} {f : α → γ → β → γ} (hl : PolyRaw l)
    (hg : PolyRaw g) (hf : PolyRaw fun p : (α × γ) × β => f p.1.1 p.1.2 p.2) (B : Polynomial ℕ)
    (hB : ∀ a c (l : List β), (bitEncode (l.foldl (f a) c)).length ≤
      B.eval (bitEncode ((a, c), l)).length) : PolyRaw fun a => (l a).foldl (f a) (g a) := by
  have hpair (a : α) (l : List β) (c : γ) :
      l.foldl (fun s d => (s.1, f s.1 s.2 d)) (a, c) = (a, l.foldl (f a) c) := by
    induction l generalizing c with
    | nil => rfl
    | cons d l ih => exact ih _
  have h := PolyRaw.foldl ((rawUp PolyRaw.fst).pair hf) (C 2 * X + 1 + B) fun ⟨a, c⟩ l => by
    have h := hB a c l
    have ha : (bitEncode a).length ≤ (bitEncode ((a, c), l)).length := by
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
      omega
    rw [hpair, PolyRaw.encode_pair, List.length_append, length_delimit]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
    omega
  exact ((((PolyRaw.id.pair hg).pair hl).comp h).comp PolyRaw.snd).congr fun a =>
    congrArg Prod.snd (hpair a _ _)

private theorem rawFilter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw fun a => (l a).filter (f a) := by
  refine (PolyRaw.listFlatMap (f := fun a d => if f a d then [d] else []) hl
    (hf.ite (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons d l ih => cases h : f a d <;> simp [h, ih]

private theorem rawCount {l : α → List ℕ} {u : α → ℕ} (hl : PolyRaw l) (hu : PolyRaw u) :
    PolyRaw fun a => (l a).count (u a) :=
  ((rawFilter (f := fun a d => decide (d = u a)) hl (rawEq PolyRaw.snd (rawUp hu))).comp
    PolyRaw.length).congr fun a => by simp [List.count_eq_length_filter, beq_eq_decide]

private theorem rawAll {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw fun a => (l a).all (f a) := by
  refine (rawEq ((rawFilter (f := fun a d => !f a d) hl (hf.boolOp (fun b _ => !b) hf)).comp
    PolyRaw.length) (PolyRaw.const 0)).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp

private theorem rawXorSum {l : α → List ℕ} {f : α → ℕ → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × ℕ => f p.1 p.2) : PolyRaw fun a => xorSum (l a) (f a) :=
  rawFold (f := fun a b j => b ^^ f a j) hl (PolyRaw.const false)
    ((rawUp PolyRaw.snd).boolOp xor (((rawUp PolyRaw.fst).pair PolyRaw.snd).comp hf)) 1
    fun _ _ _ => by simp [PolyRaw.encode_bool]

private theorem rawBit {l : α → List Bool} {j : α → ℕ} (hl : PolyRaw l) (hj : PolyRaw j) :
    PolyRaw fun a => (l a).getD (j a) false := by
  refine (((hl.pair hj).comp PolyRaw.dropTakeOne).comp
    (PolyRaw.of_bits (polyHead polyId))).congr fun a => ?_
  rw [List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases (l a)[j a]? <;> rfl

private theorem rawSet {l : α → List (List β)} {j : α → ℕ} (hl : PolyRaw l) (hj : PolyRaw j) :
    PolyRaw fun a => (l a).getD (j a) [] := by
  refine (((hl.pair hj).comp PolyRaw.dropTakeOne).comp PolyRaw.flatten).congr fun a => ?_
  rw [List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases (l a)[j a]? <;> simp

private theorem rawMark {a j p : α → ℕ} {C : α → List (List ℕ)} (ha : PolyRaw a) (hC : PolyRaw C)
    (hj : PolyRaw j) (hp : PolyRaw p) : PolyRaw fun x => mark (a x) (C x) (j x) (p x) := by
  have hn := hC.comp PolyRaw.length
  have ht : PolyRaw fun x => tag (C x).length (j x) :=
    ((rawLt hj hn).ite hj (hj.natSub hn)).congr fun x => by simp [tag]
  refine ((rawLt (PolyRaw.const 0) (rawCount (rawSet hC hj) hp)).boolOp or
    (rawEq hp (ha.natAdd ht))).congr fun x => ?_
  simp [mark, List.count_pos_iff]

private theorem rawMul {t : α → ℕ} {l : α → List ℕ} {u v : α → List Bool} (ht : PolyRaw t)
    (hl : PolyRaw l) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun x => mul (t x) (l x) (u x) (v x) := by
  have hbit {t r p : ((α × ℕ) × ℕ) × ℕ → ℕ} (ht : PolyRaw t) (hr : PolyRaw r) (hp : PolyRaw p) :
      PolyRaw fun x => powBit (t x) (r x) (p x) := by
    have h2 := (PolyRaw.const (α := ((α × ℕ) × ℕ) × ℕ) 2).natMul ht
    exact (rawEq hp hr).boolOp or ((rawLt h2 (hr.natAdd (PolyRaw.const 1))).boolOp and
      ((rawEq (hp.natAdd h2) hr).boolOp or (rawEq (hp.natAdd ht) hr)))
  refine PolyRaw.listMap (f := fun x p => xorSum (l x) fun j => xorSum (l x) fun k =>
    (u x).getD j false && ((v x).getD k false && powBit (t x) ((j + k) % (3 * t x)) p)) hl ?_
  refine rawXorSum (f := fun (y : α × ℕ) j => xorSum (l y.1) fun k => (u y.1).getD j false &&
    ((v y.1).getD k false && powBit (t y.1) ((j + k) % (3 * t y.1)) y.2)) (rawUp hl) ?_
  refine rawXorSum (f := fun (y : (α × ℕ) × ℕ) k => (u y.1.1).getD y.2 false &&
    ((v y.1.1).getD k false && powBit (t y.1.1) ((y.2 + k) % (3 * t y.1.1)) y.1.2))
      (rawUp (rawUp hl)) ?_
  have hj := rawUp (β := ℕ) (PolyRaw.snd (α := α × ℕ) (β := ℕ))
  have ht := rawUp (β := ℕ) (rawUp (β := ℕ) (rawUp (β := ℕ) ht))
  exact (rawBit (rawUp (rawUp (rawUp hu))) hj).boolOp and
    ((rawBit (rawUp (rawUp (rawUp hv))) PolyRaw.snd).boolOp and
      (hbit ht (((hj.natAdd PolyRaw.snd).pair ((PolyRaw.const 3).natMul ht)).comp
        BinaryNatArith.natMod_raw) (rawUp (rawUp PolyRaw.snd))))

-- Repeated multiplication; every product has one bit for each position in `l`.
private theorem rawPower {t : α → ℕ} {l e : α → List ℕ} {u z : α → List Bool} (ht : PolyRaw t)
    (hl : PolyRaw l) (hu : PolyRaw u) (he : PolyRaw e) (hz : PolyRaw z) :
    PolyRaw fun x => (e x).foldl (fun z _ => mul (t x) (l x) (u x) z) (z x) := by
  have h := rawFold (α := ℕ × List ℕ × List Bool × List Bool × List ℕ) (l := fun y => y.2.2.2.2)
    (g := fun y => y.2.2.2.1) (f := fun y z _ => mul y.1 y.2.1 y.2.2.1 z)
    (((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd)
    (((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst)
    (rawMul (rawUp (rawUp PolyRaw.fst)) (rawUp (rawUp PolyRaw.snd_fst))
      (rawUp (rawUp ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst))) (rawUp PolyRaw.snd))
    (C 3 * X) fun ⟨t, l, u, z, e⟩ c r => by
      have hc : (bitEncode (r.foldl (fun z _ => mul t l u z) c)).length ≤
          3 * l.length + (bitEncode c).length := by
        rcases r.eq_nil_or_concat with rfl | ⟨r, k, rfl⟩
        · simp
        · rw [List.concat_eq_append, List.foldl_append, length_bitEncode_bits]
          simp [mul]
      have h := PolyRaw.length_le_encode_list l
      simp only [eval_mul, eval_C, eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
      omega
  exact (ht.pair (hl.pair (hu.pair (hz.pair he)))).comp h

private theorem rawInstance {q t : α → ℕ} {C : α → List (List ℕ)} (hq : PolyRaw q) (ht : PolyRaw t)
    (hC : PolyRaw C) (hl : PolyRaw fun x => List.range (2 * t x))
    (hl' : PolyRaw fun x => List.range (2 * t x + 1))
    (hj : PolyRaw fun x => List.range ((C x).length + ((C x).length + 1)))
    (hk : PolyRaw fun x => List.range (2 * q x - 1)) :
    PolyRaw fun x => decodingInstance (q x) (t x) (C x) := by
  have h2t := (PolyRaw.const (α := α) 2).natMul ht
  have h2q := (PolyRaw.const (α := α) 2).natMul hq
  have h3q := (PolyRaw.const (α := α) 3).natMul hq
  have hf : PolyRaw fun x => modulusBits (t x) :=
    PolyRaw.listMap (f := fun x j => decide (j = 0) || (decide (j = t x) || decide (j = 2 * t x)))
      hl' ((rawEq PolyRaw.snd (PolyRaw.const 0)).boolOp or
        ((rawEq PolyRaw.snd (rawUp ht)).boolOp or (rawEq PolyRaw.snd (rawUp h2t))))
  have hm : PolyRaw fun y : (α × ℕ) × ℕ => mark (3 * q y.1.1) (C y.1.1) y.1.2 y.2 :=
    rawMark (rawUp (rawUp h3q)) (rawUp (rawUp hC)) (rawUp PolyRaw.snd) PolyRaw.snd
  have hp : PolyRaw fun y : α × ℕ => pointBits (3 * q y.1) (t y.1) (C y.1) y.2 :=
    PolyRaw.listMap (f := fun (y : α × ℕ) p => mark (3 * q y.1) (C y.1) y.2 p) (rawUp hl) hm
  have hy : PolyRaw fun y : α × ℕ =>
      targetBits (3 * q y.1) (t y.1) (2 * q y.1 - 1) (C y.1) y.2 :=
    rawPower (rawUp ht) (rawUp hl) hp (rawUp hk) (PolyRaw.listMap (f := fun (y : α × ℕ) p =>
      mark (3 * q y.1) (C y.1) y.2 p ^^ decide (p < 3 * q y.1)) (rawUp hl)
        (hm.boolOp xor (rawLt PolyRaw.snd (rawUp (rawUp h3q)))))
  exact hf.pair ((PolyRaw.listMap (f := fun x => pointBits (3 * q x) (t x) (C x)) hj hp).pair
    ((h2q.natSub (PolyRaw.const 1)).pair ((PolyRaw.listMap (f := fun x =>
      targetBits (3 * q x) (t x) (2 * q x - 1) (C x)) hj hy).pair
        ((((PolyRaw.const 2).natMul (hC.comp PolyRaw.length)).natSub h2q).natAdd
          (PolyRaw.const 1)))))

-- The parameter `t` for `n` listed sets: a power of three above `4n + 1`.
private def scale (n : ℕ) : ℕ := 3 ^ (4 * n + 1).size

private theorem lt_scale (n : ℕ) : 4 * n + 1 < scale n :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_left (by decide) _)

private theorem scale_le (n : ℕ) : scale n ≤ (8 * n + 2) ^ 2 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr (Nat.succ_pos (4 * n))).ne'
  have h : 2 ^ k ≤ 4 * n + 1 := Nat.lt_size.mp (hk ▸ Nat.lt_succ_self k)
  calc 3 ^ (4 * n + 1).size ≤ 4 ^ (4 * n + 1).size := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ k * 2) ^ 2 := by rw [hk, ← pow_succ, ← pow_mul, mul_comm, pow_mul]; rfl
    _ ≤ (8 * n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2

private theorem rawScale {n : α → ℕ} (hn : PolyRaw n) : PolyRaw fun x => scale (n x) := by
  have hbits : PolyRaw fun m : ℕ => bitEncode m := ⟨bitEncode, polyEncode, fun _ => rfl⟩
  have hfold (l : List Bool) (c : ℕ) : l.foldl (fun t _ => 3 * t) c = 3 ^ l.length * c := by
    induction l generalizing c with
    | nil => simp
    | cons b l ih => rw [List.foldl_cons, ih, List.length_cons]; ring
  have h := PolyRaw.foldl (f := fun p : ℕ × Bool => 3 * p.1)
    ((PolyRaw.const 3).natMul PolyRaw.fst) X fun c l => by
      have h : 3 ^ l.length * c < 2 ^ (c.size + 2 * l.length) := by
        rw [add_comm, pow_add, pow_mul]
        exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) _)
          (Nat.lt_size_self c) (by positivity)
      rw [hfold, BinaryNatEncoding.length_bitEncode, PolyRaw.encode_pair, List.length_append,
        length_delimit, BinaryNatEncoding.length_bitEncode, length_bitEncode_bits, eval_X]
      exact (Nat.size_le.mpr h).trans (by omega)
  refine (((PolyRaw.const 1).pair ((((PolyRaw.const 4).natMul hn).natAdd
    (PolyRaw.const 1)).comp hbits)).comp h).congr fun x => ?_
  rw [hfold, BinaryNatEncoding.length_bitEncode, mul_one, scale]

/-! ### The reduction -/

-- Every listed set has three distinct elements below `3q`, and there are at least `q` sets.
private def valid (x : ℕ × List (List ℕ)) : Bool :=
  decide (x.1 < x.2.length + 1) && x.2.all fun s => decide (s.length = 3) &&
    s.all fun u => decide (u < 3 * x.1) && decide (s.count u = 1)

-- An equivalent well-formed instance with `1 ≤ q` and at least `q` listed sets.
private def normalize (x : ℕ × List (List ℕ)) : ℕ × List (List ℕ) :=
  if valid x then if decide (x.1 = 0) then (1, [[0, 1, 2]]) else x
  else (2, [[0, 1, 2], [0, 1, 2]])

private def convert (x : ℕ × List (List ℕ)) : MaximumLikelihoodDecodingOfReedSolomonCodesInstance :=
  decodingInstance (normalize x).1 (scale (normalize x).2.length) (normalize x).2

private theorem valid_iff (x : ℕ × List (List ℕ)) :
    valid x = true ↔ x.1 ≤ x.2.length ∧ ExactCoverBy3Sets.WellFormed x := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.lt_succ_iff,
    ExactCoverBy3Sets.WellFormed, List.nodup_iff_count_eq_one]
  refine and_congr_right fun _ => forall₂_congr fun s _ => and_congr_right fun _ => ?_
  exact ⟨fun h => ⟨fun u hu => (h u hu).2, fun u hu => (h u hu).1⟩,
    fun h u hu => ⟨h.2 u hu, h.1 u hu⟩⟩

private theorem normalize_spec (x : ℕ × List (List ℕ)) :
    ExactCoverBy3Sets.WellFormed (normalize x) ∧ 1 ≤ (normalize x).1 ∧
      (normalize x).1 ≤ (normalize x).2.length ∧ (normalize x).2.length ≤ x.2.length + 2 ∧
      (ExactCoverBy3SetsFeasible (normalize x) ↔
        ExactCoverBy3Sets.WellFormed x ∧ ExactCoverBy3SetsFeasible x) := by
  unfold normalize
  by_cases hv : valid x = true
  · obtain ⟨hq, hx⟩ := (valid_iff x).mp hv
    rw [ite_eq_left hv, and_iff_right hx]
    by_cases h0 : x.1 = 0
    · rw [ite_eq_left (decide_eq_true h0)]
      refine ⟨by simp [ExactCoverBy3Sets.WellFormed], le_rfl, le_rfl, by simp, iff_of_true
        ⟨[[0, 1, 2]], List.Sublist.refl _, fun u hu => ⟨[0, 1, 2], ?_, by simp⟩⟩
        ⟨[], List.nil_sublist _, fun u hu => absurd hu (by simp [h0])⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, true_and]
      omega
    · rw [ite_eq_right (by simpa using h0)]
      exact ⟨hx, Nat.pos_of_ne_zero h0, hq, by omega, Iff.rfl⟩
  · rw [ite_eq_right hv]
    refine ⟨by simp [ExactCoverBy3Sets.WellFormed], by decide, by decide, by simp,
      iff_of_false ?_ ?_⟩
    · rintro ⟨sub, hsub, h⟩
      obtain ⟨s, ⟨hs, h3⟩, -⟩ := h 3 (by decide)
      have := hsub.subset hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
      simp [this] at h3
    · rintro ⟨hx, h⟩
      obtain ⟨A, hA, hc, -⟩ := (cover_iff_sum hx).mp h
      exact hv ((valid_iff x).mpr ⟨by simpa [hc] using card_le_card hA, hx⟩)

private theorem rawConvert : PolyRaw convert := by
  have hv : PolyRaw valid := by
    refine (rawLt PolyRaw.fst ((PolyRaw.snd.comp PolyRaw.length).natAdd (PolyRaw.const 1))).boolOp
      and (rawAll PolyRaw.snd ((rawEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)).boolOp
        and (rawAll (f := fun (y : (ℕ × List (List ℕ)) × List ℕ) u =>
          decide (u < 3 * y.1.1) && decide (y.2.count u = 1)) PolyRaw.snd ?_)))
    exact (rawLt PolyRaw.snd ((PolyRaw.const 3).natMul (rawUp (rawUp PolyRaw.fst)))).boolOp and
      (rawEq (rawCount (rawUp PolyRaw.snd) PolyRaw.snd) (PolyRaw.const 1))
  have h : PolyRaw normalize := hv.ite ((rawEq PolyRaw.fst (PolyRaw.const 0)).ite
    (PolyRaw.const _) PolyRaw.id) (PolyRaw.const _)
  have hq := h.comp PolyRaw.fst
  have hC := h.comp PolyRaw.snd
  have hn := hC.comp PolyRaw.length
  have ht := rawScale hn
  have h2 := (PolyRaw.const (α := ℕ × List (List ℕ)) 2).natMul ht
  have hrange {f : ℕ × List (List ℕ) → ℕ} (hf : PolyRaw f) (B : Polynomial ℕ)
      (hB : ∀ x, f x ≤ B.eval x.2.length) : PolyRaw fun x => List.range (f x) := by
    refine PolyRaw.range hf B fun x => (hB x).trans (TM2Composition.eval_mono B ?_)
    rw [PolyRaw.encode_prod, List.length_append]
    exact (PolyRaw.length_le_encode_list x.2).trans (Nat.le_add_left _ _)
  have hle (x : ℕ × List (List ℕ)) : 2 * scale (normalize x).2.length ≤
      (C 2 * (C 8 * X + C 18) ^ 2 : Polynomial ℕ).eval x.2.length := by
    have h := (normalize_spec x).2.2.2.1
    simpa using Nat.mul_le_mul_left 2 ((scale_le _).trans (Nat.pow_le_pow_left (by omega) 2))
  refine rawInstance hq ht hC (hrange h2 _ hle)
    (hrange (h2.natAdd (PolyRaw.const 1)) (C 2 * (C 8 * X + C 18) ^ 2 + 1) fun x => ?_)
    (hrange (hn.natAdd (hn.natAdd (PolyRaw.const 1))) (C 2 * X + C 5) fun x => ?_)
    (hrange (((PolyRaw.const 2).natMul hq).natSub (PolyRaw.const 1)) (C 2 * X + C 5) fun x => ?_)
  · rw [eval_add, eval_one]
    exact Nat.add_le_add_right (hle x) 1
  all_goals
    obtain ⟨-, -, h1, h2, -⟩ := normalize_spec x
    simp only [eval_add, eval_mul, eval_C, eval_X]
    omega

-- A string that encodes no instance goes to a malformed instance.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim ([], [], 0, [], 0) convert)

private theorem isPolyTime_reduce : IsPolyTime reduce := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  exact (rawConvert.decodeElim (polyCanonical_prod polyCanonical_nat hc)
    (polyDecodable_prod polyDecodable_nat hd) _).comp polyEncode

private theorem dec_reduce (x : List Bool) :
    exactCoverBy3SetsDec x = maximumLikelihoodDecodingOfReedSolomonCodesDec (reduce x) := by
  rw [Bool.eq_iff_iff, reduce]
  simp only [maximumLikelihoodDecodingOfReedSolomonCodesDec, exactCoverBy3SetsDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  cases bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
  | none => simp [WellFormed]
  | some i =>
    obtain ⟨hC, hq, hqC, -, h⟩ := normalize_spec i
    have ht := lt_scale (normalize i).2.length
    simp only [Option.elim_some, decide_eq_true_eq]
    exact h.symm.trans (decodingInstance_iff (q := (normalize i).1) (C := (normalize i).2)
      (t := scale (normalize i).2.length) hC hq hqC
      (MathlibExt.Combinatorics.Coding.irreducible_binary_trinomial _) (by omega)).symm

end polyTime

/-- **SAT reduces to MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Guruswami and Vardy (2005). -/
public theorem satDec_polyManyOneRed_maximumLikelihoodDecodingOfReedSolomonCodes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumLikelihoodDecodingOfReedSolomonCodesDec :=
  Cslib.Complexity.PolyManyOneRed.trans ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
    ⟨reduce, isPolyTime_reduce, dec_reduce⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

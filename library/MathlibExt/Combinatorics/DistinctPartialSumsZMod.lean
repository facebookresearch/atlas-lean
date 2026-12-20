/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Combinatorics.DistinctPartialSumsOrdering
import MathlibExt.Combinatorics.LevRectification

/-!
# Distinct partial sums in groups of prime order

For prime `p`, a finite set `A` of nonzero residues with `|A| ≤ log p / log log p` can be ordered
so that its nonempty partial sums are pairwise distinct. Sets of at most three elements can be
ordered directly. For larger sets, rectify `A ∪ {0}` to the integers, translate the image of zero
to zero, and transfer the integer ordering back. Padding a block with zeros allows a single
Freiman relation of order `|A| - 1` to detect any collision between nonempty partial sums.

## References

* Noah Kravitz, “Rearranging Small Sets for Distinct Partial Sums”, INTEGERS 24 (2024),
  Article A113, pp. 1–5, Theorems 1–3. <https://math.colgate.edu/~integers/y113/y113.pdf>
* Vsevolod F. Lev, “The rectifiability threshold in abelian groups”, Combinatorica 28 (2008),
  pp. 491–497, the rectification result cited in Kravitz's Theorem 3.
  <https://doi.org/10.1007/s00493-008-2299-8>
-/

namespace MathlibExt.Combinatorics.ValidOrderingWanted

open List
open scoped Nat

-- Two nonempty prefix sums collide exactly when the block between them sums to zero.
private theorem nodup_scanl_tail_iff {G : Type*} [AddGroup G] (l : List G) :
    (l.scanl (· + ·) 0).tail.Nodup ↔
      ∀ i j : ℕ, 0 < i → i < j → j ≤ l.length → ((l.take j).drop i).sum ≠ 0 := by
  have hlen : (l.scanl (· + ·) 0).tail.length = l.length := by simp
  have hget (i : ℕ) (hi : i < (l.scanl (· + ·) 0).tail.length) :
      (l.scanl (· + ·) 0).tail[i] = (l.take (i + 1)).sum := by
    rw [List.getElem_tail, List.getElem_scanl, List.sum_eq_foldl]
  have hsplit (i j : ℕ) (hij : i ≤ j) :
      (l.take j).sum = (l.take i).sum + ((l.take j).drop i).sum := by
    conv_lhs => rw [← List.take_append_drop i (l.take j), List.sum_append, List.take_take,
      min_eq_left hij]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hij hj hz
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hi' : i < (l.scanl (· + ·) 0).tail.length := by omega
    have hj' : j < (l.scanl (· + ·) 0).tail.length := by omega
    apply h i j hi' hj' (by omega)
    rw [hget i hi', hget j hj', hsplit (i + 1) (j + 1) (by omega), hz, add_zero]
  · intro h i j hi hj hij he
    apply h (i + 1) (j + 1) (by omega) (by omega) (by omega)
    rw [hget i hi, hget j hj, hsplit (i + 1) (j + 1) (by omega)] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)

-- For three distinct elements at most one of the pairs with a given element can sum to zero.
private theorem exists_ordering_of_length_le_three {G : Type*} [AddGroup G] {l : List G}
    (hlen : l.length ≤ 3) (hnd : l.Nodup) (h0 : 0 ∉ l) :
    ∃ L : List G, L.Perm l ∧ (L.scanl (· + ·) 0).tail.Nodup := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · exact ⟨[], List.Perm.refl _, by simp⟩
  · exact ⟨[a], List.Perm.refl _, by simp⟩
  · have hb : b ≠ 0 := fun hb => h0 (by simp [hb])
    exact ⟨[a, b], List.Perm.refl _, by simpa [eq_comm] using hb⟩
  · have hl : l = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst l
    have hab : a ≠ b := fun h => by simp [h] at hnd
    by_cases hbc : b + c = 0
    · have hac : a + c ≠ 0 := fun h => hab (add_right_cancel (h.trans hbc.symm))
      refine ⟨[b, a, c], List.Perm.swap _ _ _, ?_⟩
      simp_all [add_assoc, eq_comm]
    · refine ⟨[a, b, c], List.Perm.refl _, ?_⟩
      simp_all [add_assoc, eq_comm]

-- Compare log x to log (3/2) using log y ≤ y - 1 at y = (3/2) / x.
private theorem lt_four_mul_log {x : ℝ} (hx : 3 / 2 ≤ x) (hx' : x ≤ 3) :
    x < 4 * Real.log x := by
  have h₁ : (3 : ℝ) < 8 * Real.log (3 / 2) := by
    have he : Real.exp 1 < 11 / 4 := Real.exp_one_lt_d9.trans (by norm_num)
    calc
      (3 : ℝ) = Real.log ((Real.exp 1) ^ 3) := by rw [Real.log_pow, Real.log_exp]; norm_num
      _ < Real.log ((3 / 2 : ℝ) ^ 8) := by
        apply Real.log_lt_log (by positivity)
        exact (pow_lt_pow_left₀ he (Real.exp_pos _).le (by decide)).trans (by norm_num)
      _ = 8 * Real.log (3 / 2) := by rw [Real.log_pow]; norm_num
  have hxpos : 0 < x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (3 / 2 : ℝ) / x by positivity)
  rw [Real.log_div (by norm_num) hxpos.ne'] at hlog
  have hdiv : (3 / 2 : ℝ) / x ≤ 1 - (x - 3 / 2) / 4 := by
    rw [div_le_iff₀ hxpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 4 - x by linarith)]
  linarith

private theorem rectification_card_bound {p m : ℕ} (hm : 4 ≤ m) (hmp : m < p)
    (h : (m : ℝ) ≤ Real.log p / Real.log (Real.log p)) :
    m + 1 ≤ ⌈Real.log p / Real.log ((m - 1 : ℕ) : ℝ)⌉₊ := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
  have hlog : (3 / 2 : ℝ) < Real.log p := by
    have he : Real.exp 1 < 11 / 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    apply (Real.lt_log_iff_exp_lt (by linarith)).mpr
    by_contra! hn
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p) hn 2
    rw [hpow] at this
    have := pow_lt_pow_left₀ he (Real.exp_pos _).le (by decide : 3 ≠ 0)
    nlinarith
  have hloglog : 0 < Real.log (Real.log p) := Real.log_pos (by linarith)
  have hlarge : (3 : ℝ) < Real.log p := by
    by_contra! hsmall
    have hb := lt_four_mul_log hlog.le hsmall
    have hc := (le_div_iff₀ hloglog).mp h
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hloglog' : 1 < Real.log (Real.log p) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (Real.exp_one_lt_three.trans hlarge)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmlog : (m : ℝ) < Real.log p := by
    calc
      (m : ℝ) = m * 1 := (mul_one _).symm
      _ < m * Real.log (Real.log p) := mul_lt_mul_of_pos_left hloglog' hm'
      _ ≤ Real.log p := (le_div_iff₀ hloglog).mp h
  have hn : (1 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < m - 1 by omega)
  have hnm : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  apply Nat.succ_le_of_lt
  rw [Nat.lt_ceil, lt_div_iff₀ (Real.log_pos hn)]
  exact (mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) (hnm.trans_lt hmlog)) hm').trans_le
    ((le_div_iff₀ hloglog).mp h)

-- Work at the full Freiman order by padding both sides with zeros.
private theorem sum_map_sub_eq_zero_of_sum_eq_zero {G : Type*} [AddCommGroup G]
    {n : ℕ} {S : Set G} {T : Set ℤ} {f : G → ℤ} (hf : IsAddFreimanIso n S T f)
    (h0 : 0 ∈ S) (l : List G) (hl : ∀ x ∈ l, x ∈ S) (hn : l.length ≤ n) (hs : l.sum = 0) :
    (l.map (fun x => f x - f 0)).sum = 0 := by
  let s := l ++ List.replicate (n - l.length) 0
  have hlen : s.length = n := by simp [s, Nat.add_sub_of_le hn]
  have hsS ⦃x : G⦄ (hx : x ∈ s) : x ∈ S := by
    rcases List.mem_append.mp hx with hx | hx
    · exact hl x hx
    · simpa [(List.mem_replicate.mp hx).2] using h0
  have heq := (hf.map_sum_eq_map_sum (s := (s : Multiset G))
    (t := (List.replicate n 0 : List G)) (fun _ hx => hsS (Multiset.mem_coe.mp hx))
    (fun _ hx => by simpa [(List.mem_replicate.mp (Multiset.mem_coe.mp hx)).2] using h0)
    (by simpa using hlen) (by simp)).mpr (by simp [s, hs])
  have hsum : (s.map f).sum = n • f 0 := by simpa using heq
  have hz : (s.map (fun x => f x - f 0)).sum = 0 := by
    simp [sub_eq_add_neg, List.sum_map_add, hlen, hsum]
  simpa [s] using hz

/-- **Theorem 1**: for a prime `p`, every `A ⊆ 𝔽_p \ {0}` with
`|A| ≤ log p / log log p` has a valid ordering (pairwise distinct
partial sums `a₁, a₁ + a₂, …`).

Source: Noah Kravitz, "Rearranging Small Sets for
Distinct Partial Sums", INTEGERS 24 (2024), Article A113,
Theorem 1. -/
public theorem exists_distinct_partial_sums_ordering_zmod (p : ℕ) [Fact p.Prime]
    (A : Finset (ZMod p)) (h0 : 0 ∉ A)
    (hA : (A.card : ℝ) ≤ Real.log p / Real.log (Real.log p)) :
    ∃ l : List (ZMod p), List.Perm l A.toList ∧
      ((l.scanl (· + ·) 0).tail).Nodup := by
  classical
  by_cases hsmall : A.card ≤ 3
  · exact exists_ordering_of_length_le_three (by simpa using hsmall) A.nodup_toList
      (by simpa using h0)
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : A.card < p := by
    have h : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun e => h0 (e ▸ Finset.mem_univ 0)⟩
    simpa [ZMod.card] using Finset.card_lt_card h
  let n := A.card - 1
  obtain ⟨B, f, hf⟩ := exists_freimanIso_to_int n p (by dsimp [n]; omega) hp (insert 0 A)
    (by rw [Finset.card_insert_of_notMem h0]; exact rectification_card_bound (by omega) hcard hA)
  let g (x : ZMod p) := f x - f 0
  have hg : Set.InjOn g (A : Set (ZMod p)) := by
    intro x hx y hy he
    exact hf.bijOn.injOn (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
      (sub_left_inj.mp he)
  have hB : (0 : ℤ) ∉ A.image g := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have hx0 := hf.bijOn.injOn (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _)
      (sub_eq_zero.mp he)
    exact h0 (hx0 ▸ hx)
  obtain ⟨L, hL, hs⟩ := exists_distinct_partial_sums_ordering (A.image g) hB
  have hperm : L.Perm (A.toList.map g) := by
    apply hL.trans
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
      (A.nodup_toList.map_on fun x hx y hy =>
        hg (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy))
    ext z
    simp
  let inv := Function.invFunOn g (A : Set (ZMod p))
  let l := L.map inv
  have hleft : (A.toList.map g).map inv = A.toList := by
    rw [List.map_map]
    calc
      _ = A.toList.map id :=
        List.map_congr_left (fun x hx => hg.leftInvOn_invFunOn (Finset.mem_toList.mp hx))
      _ = _ := List.map_id _
  have hl : l.Perm A.toList := hleft ▸ hperm.map inv
  have hright : l.map g = L := by
    rw [List.map_map]
    calc
      _ = L.map id := by
        apply List.map_congr_left
        intro z hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hz)
        exact congrArg g (hg.leftInvOn_invFunOn (Finset.mem_toList.mp hx))
      _ = _ := List.map_id _
  refine ⟨l, hl, (nodup_scanl_tail_iff l).mpr ?_⟩
  intro i j hi hij hj hz
  have hllen : l.length = A.card := by simpa using hl.length_eq
  have hblock : ((l.take j).drop i).length ≤ n := by
    simp only [List.length_drop, List.length_take, n]
    omega
  have hzero := sum_map_sub_eq_zero_of_sum_eq_zero hf (Finset.mem_insert_self _ _)
    ((l.take j).drop i) (fun x hx => Finset.mem_insert_of_mem (Finset.mem_toList.mp
      (hl.subset (List.mem_of_mem_take (List.mem_of_mem_drop hx))))) hblock hz
  apply (nodup_scanl_tail_iff L).mp hs i j hi hij (by simpa [← hright] using hj)
  simpa only [← hright, ← List.map_take, ← List.map_drop, g] using hzero

end MathlibExt.Combinatorics.ValidOrderingWanted

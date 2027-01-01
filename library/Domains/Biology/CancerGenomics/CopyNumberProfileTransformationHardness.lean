/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.CancerGenomics.CopyNumberProfileTransformation

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Strong NP-hardness of copy-number profile transformation

Cordonnier and Lafond's Theorem 1 for the model of
`Domains.Biology.CancerGenomics.CopyNumberProfileTransformation`: for every deletion-permissive
unit-cost function `f`, deciding `d_f(u, v) ≤ k` is strongly NP-hard, even when the profiles `u`
and `v` have no null positions (`boundedTransformationDec_stronglyNPHard`).

"Strongly" is taken in the source's sense: hardness holds even when the largest copy number of `u`
and `v` is polynomial in their dimension `n`. The statement fixes a polynomial `p` and restricts
the problem to instances without null positions whose copy numbers lie in `[1, p(n)]`
(`boundedTransformationDec`). Taking `f = onlyDeletions`, which is unit-cost and
deletion-permissive (`isUnitCost_onlyDeletions`, `isDeletionPermissive_onlyDeletions`), gives
hardness when only deletions are allowed.

The source reduces from 3-PARTITION. The proof below reduces from EXACT COVER BY 3-SETS instead, by
the construction below. Given `M` three-element subsets of `{0, …, 3q - 1}`, let the element
`x` weigh `R³ + x³R² + x²R + x`, where `R = 81q³ + 1`, and let a subset weigh as much as its three
elements together; this weight determines the subset. The target profile `v` is constantly `1`, the
profile `u` has `3q + M` positions, and the difference `u - v` is the weight of the elements
`0, …, i` at the position `i < 3q` and the weight of the subsets `t, …, M - 1` at the position
`3q + t`. The bound is `k = 2q + M`.

* An exact cover gives `k` deletions that turn `u` into `v`: one for each element, from its position
  to that of its subset, and one for each subset outside the cover.
* Conversely, let an event join the position where it starts to the position after its end, with
  one extra position after the last. At most `k` events leave at least `q + 1` classes of positions,
  and the jumps of `u - v` over each class add up to `0`. The jump is the weight of `x` at the
  position `x < 3q` and minus the weight of the subset `t` at the position `3q + t + 1`. Comparing
  weights and counting elements, each class other than that of `3q` consists of the positions of
  one subset and of its three elements, so these subsets form an exact cover.

## References

* G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications
  and deletions", *BMC Genomics* 21 (Suppl 2) (2020), 198,
  <https://doi.org/10.1186/s12864-020-6611-3> (open access: PMC7160889), section "Background",
  paragraph "Our results" (the meaning of "strongly"), and section "Strong NP-hardness",
  Theorem 1; the reduction, from 3-PARTITION, is in the article's supplementary material.
-/

namespace WantedExt.Biology.CancerGenomics.CopyNumberProfileTransformationWanted

open Domains.Biology.CancerGenomics.CopyNumberProfileTransformation
open Finset

variable {N : ℕ}

/-! ### Events as edges between positions -/

/-- The sum of `(h s - h (t + 1)) * δ` over the events `(s, t, δ)` of `E`. For the indicator `h` of
the positions up to `i` it is the net change at `i` (`netChange_eq_edgeSum`). -/
private def edgeSum (h : ℕ → ℤ) (E : List (Event N)) : ℤ :=
  (E.map fun e => (h e.s - h (e.t + 1)) * e.δ).sum

private theorem edgeSum_append (h : ℕ → ℤ) (E F : List (Event N)) :
    edgeSum h (E ++ F) = edgeSum h E + edgeSum h F := by
  simp [edgeSum]

private theorem netChange_eq_edgeSum (E : List (Event N)) (i : Fin N) :
    netChange E i = edgeSum (fun j => if j ≤ i then 1 else 0) E := by
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  have h : (e.s : ℕ) ≤ e.t := e.s_le_t
  have ha : e.Affects i ↔ (e.s : ℕ) ≤ i ∧ (i : ℕ) ≤ e.t := Iff.rfl
  simp only [ha]
  split_ifs <;> omega

/-- Summation by parts: `edgeSum h E` depends only on the net changes of `E`. -/
private theorem edgeSum_eq_sum_netChange (h : ℕ → ℤ) (E : List (Event N)) :
    edgeSum h E = ∑ i : Fin N, (h i - h (i + 1)) * netChange E i := by
  induction E with
  | nil => simp [edgeSum]
  | cons e E ih =>
    have hs : (e.s : ℕ) ≤ e.t := e.s_le_t
    have ha (i : Fin N) : e.Affects i ↔ (i : ℕ) ∈ Icc (e.s : ℕ) e.t := by rw [mem_Icc]; rfl
    have hsub : Icc (e.s : ℕ) e.t ⊆ range N := fun i hi =>
      mem_range.2 ((mem_Icc.1 hi).2.trans_lt e.t.isLt)
    have htel : h e.s - h (e.t + 1) = ∑ i ∈ Icc (e.s : ℕ) e.t, (h i - h (i + 1)) := by
      rw [← neg_sub, ← sum_Icc_sub hs h, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => neg_sub (h (i + 1)) (h i)
    simp only [netChange_cons, mul_add, sum_add_distrib, ← ih, ha]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (h i - h (i + 1)) * if i ∈ Icc (e.s : ℕ) e.t then e.δ else 0) N]
    simp only [mul_ite, mul_zero]
    rw [sum_ite_mem, inter_eq_right.2 hsub, ← sum_mul, ← htel]
    rfl

/-- Joining `s` to `t + 1` for each event `(s, t, δ)` of `E` divides the positions `0, …, N` into at
least `N + 1 - |E|` classes, the fibres of `c`. If `h` is constant on the classes, then
`edgeSum h E = 0`. -/
private theorem exists_classes (E : List (Event N)) :
    ∃ c : ℕ → ℕ, N + 1 ≤ #((range (N + 1)).image c) + E.length ∧
      ∀ g : ℕ → ℤ, edgeSum (g ∘ c) E = 0 := by
  induction E with
  | nil => exact ⟨id, by simp, by simp [edgeSum]⟩
  | cons e E ih =>
    obtain ⟨c, hcard, hc⟩ := ih
    -- Merge the class of the position after the end of `e` into that of its start.
    let φ : ℕ → ℕ := fun l => if l = c (e.t + 1) then c e.s else l
    refine ⟨φ ∘ c, ?_, fun g => ?_⟩
    · have hsub : (range (N + 1)).image c ⊆
          insert (c (e.t + 1)) ((range (N + 1)).image (φ ∘ c)) := by
        intro l hl
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
        by_cases h : c j = c (e.t + 1)
        · simp [h]
        · exact mem_insert_of_mem (mem_image.2 ⟨j, hj, by simp [φ, h]⟩)
      have := (card_le_card hsub).trans (card_insert_le _ _)
      simp only [List.length_cons]
      omega
    · have h1 : φ (c e.s) = c e.s := by simp only [φ]; split_ifs <;> rfl
      have h2 : φ (c (e.t + 1)) = c e.s := by simp [φ]
      simpa [edgeSum, h1, h2, Function.comp_assoc] using hc (g ∘ φ)

/-- The event `(p, r - 1, d)` as a one-element list, empty unless `p < r ≤ N` and `d ≠ 0`. -/
private def edge (p r : ℕ) (d : ℤ) : List (Event N) :=
  if h : p < r ∧ r ≤ N ∧ d ≠ 0 then
    [⟨⟨p, by omega⟩, ⟨r - 1, by omega⟩, d, by rw [Fin.mk_le_mk]; omega, h.2.2⟩]
  else []

/-- The events `edge (p x) (r x) (d x)` for `x` in a finite set. -/
private noncomputable def edges (s : Finset ℕ) (p r : ℕ → ℕ) (d : ℕ → ℤ) : List (Event N) :=
  s.toList.flatMap fun x => edge (p x) (r x) (d x)

private theorem edgeSum_edges (h : ℕ → ℤ) {s : Finset ℕ} {p r : ℕ → ℕ}
    (hs : ∀ x ∈ s, p x < r x ∧ r x ≤ N) (d : ℕ → ℤ) :
    edgeSum h (edges (N := N) s p r d) = ∑ x ∈ s, (h (p x) - h (r x)) * d x := by
  have hsum (l : List ℕ) : edgeSum h (l.flatMap fun x => edge (N := N) (p x) (r x) (d x)) =
      (l.map fun x => edgeSum h (edge (N := N) (p x) (r x) (d x))).sum := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, edgeSum_append, List.map_cons, List.sum_cons, ih]
  rw [edges, hsum, sum_map_toList]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := hs x hx
  by_cases hd : d x = 0
  · simp [edge, edgeSum, hd]
  · have hr : r x - 1 + 1 = r x := by omega
    simp [edge, edgeSum, h1, h2, hd, hr]

private theorem length_edges (s : Finset ℕ) (p r : ℕ → ℕ) (d : ℕ → ℤ) :
    (edges (N := N) s p r d).length ≤ #s := by
  rw [← length_toList, edges, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ 1 fun n hn => ?_).trans (by simp)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hn
  unfold edge
  split_ifs <;> simp

private theorem neg_of_mem_edges {s : Finset ℕ} {p r : ℕ → ℕ} {d : ℕ → ℤ}
    (hd : ∀ x, d x ≤ 0) {e : Event N} (he : e ∈ edges s p r d) : e.δ < 0 := by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 he
  unfold edge at hx
  split_ifs at hx with h
  · rw [List.mem_singleton.1 hx]
    exact lt_of_le_of_ne (hd x) h.2.2
  · simp at hx

/-! ### Sequences of deletions -/

/-- Deletions act additively when the resulting copy numbers are positive. -/
private theorem applySeq_of_deletions {E : List (Event N)} (hE : ∀ e ∈ E, e.δ < 0)
    {u : Profile N} (h : ∀ i, 0 < (u i : ℤ) + netChange E i) (i : Fin N) :
    (applySeq u E i : ℤ) = u i + netChange E i := by
  induction E generalizing u with
  | nil => simp
  | cons e E ih =>
    have hE' : ∀ e' ∈ E, e'.δ < 0 := fun e' h' => hE e' (by simp [h'])
    have hneg (j : Fin N) : netChange E j ≤ 0 :=
      (List.sum_le_length_nsmul _ 0 fun x hx => by
        obtain ⟨e', h', rfl⟩ := List.mem_map.1 hx
        split_ifs
        exacts [(hE' e' h').le, le_rfl]).trans (by simp)
    have step (j : Fin N) : (e.apply u j : ℤ) = u j + if e.Affects j then e.δ else 0 := by
      have h1 := h j
      have h2 := hneg j
      have h3 := hE e (by simp)
      rw [netChange_cons] at h1
      by_cases ha : e.Affects j
      · simp only [ha, ↓reduceIte] at h1
        have hu : 0 < u j := by omega
        simp only [Event.apply, ha, hu, and_self, ↓reduceIte]
        omega
      · simp [Event.apply, ha]
    rw [applySeq_cons, ih hE' fun j => ?_, step, netChange_cons, add_assoc]
    rw [step, add_assoc, ← netChange_cons]
    exact h j

private theorem seqCost_le_length {f : CostFunction} (hf : IsDeletionPermissive f)
    {E : List (Event N)} (hE : ∀ e ∈ E, e.δ < 0) (u : Profile N) :
    seqCost f u E ≤ E.length := by
  induction E generalizing u with
  | nil => simp
  | cons e E ih =>
    rw [seqCost_cons, List.length_cons, Nat.cast_succ, add_comm]
    exact add_le_add (ih (fun e' h' => hE e' (by simp [h'])) _)
      (Finset.sup_le fun i _ => (hf _ _ (hE e (by simp))).le)

/-! ### Profiles given by two families of weights -/

/-- The difference `u - v` for `n` items of weights `a` and `M` boxes of weights `b`: the weight of
the items `0, …, i` at a position `i < n`, that of the boxes `t, …, M - 1` at the position
`n + t`. -/
private def excess (n M : ℕ) (a b : ℕ → ℕ) (i : ℕ) : ℕ :=
  (∑ x ∈ range n, if x ≤ i ∧ i < n then a x else 0) +
    ∑ t ∈ range M, if n ≤ i ∧ i ≤ n + t then b t else 0

/-- Amplifications with net change `excess n M a b`. -/
private noncomputable def excessEvents (n M : ℕ) (a b : ℕ → ℕ) : List (Event N) :=
  edges (range n) id (fun _ => n) (fun x => a x) ++
    edges (range M) (fun _ => n) (fun t => n + t + 1) fun t => b t

private theorem edgeSum_excessEvents {n M : ℕ} (hN : N = n + M) (a b : ℕ → ℕ) (h : ℕ → ℤ) :
    edgeSum h (excessEvents (N := N) n M a b) =
      ∑ x ∈ range n, (h x - h n) * a x + ∑ t ∈ range M, (h n - h (n + t + 1)) * b t := by
  rw [excessEvents, edgeSum_append, edgeSum_edges, edgeSum_edges]
  · rfl
  · intro t ht
    rw [mem_range] at ht
    omega
  · intro x hx
    rw [mem_range] at hx
    exact ⟨hx, by omega⟩

private theorem netChange_excessEvents {n M : ℕ} (hN : N = n + M) (a b : ℕ → ℕ) (i : Fin N) :
    netChange (excessEvents n M a b) i = excess n M a b i := by
  rw [netChange_eq_edgeSum, edgeSum_excessEvents hN, excess]
  push_cast
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    split_ifs <;> omega
  · refine sum_congr rfl fun t _ => ?_
    split_ifs <;> omega

/-- If `v + excess` can be turned into `v` at cost at most `k`, then the `n + M + 1` positions fall
into at least `n + M + 1 - k` classes such that the items and the boxes of every class other than
that of the position `n` have the same total weight. -/
private theorem exists_classes_of_distance_le {f : CostFunction} (hf : IsUnitCost f)
    {n M : ℕ} {a b : ℕ → ℕ} (hN : N = n + M) {u v : Profile N} (hv : NoNullPosition v)
    (huv : ∀ i, u i = v i + excess n M a b i) {k : ℕ} (hk : distance f u v ≤ k) :
    ∃ c : ℕ → ℕ, n + M + 1 ≤ #((range (n + M + 1)).image c) + k ∧
      ∀ l ≠ c n, ∑ x ∈ range n with c x = l, a x =
        ∑ t ∈ range M with c (n + t + 1) = l, b t := by
  have hex : ∃ E, applySeq u E = v := by
    by_contra h
    have htop : distance f u v = ⊤ := iInf₂_eq_top.2 fun E hE => (h ⟨E, hE⟩).elim
    simp [htop] at hk
  obtain ⟨E, hE, hcost⟩ := exists_seqCost_eq_distance f hex
  have hlen : E.length ≤ k := by
    exact_mod_cast (length_le_seqCost hf u E).trans (hcost.trans_le hk)
  obtain ⟨c, hc, hzero⟩ := exists_classes E
  refine ⟨c, by rw [← hN]; omega, fun l hl => ?_⟩
  have hnet (i : Fin N) : netChange (E ++ excessEvents n M a b) i = 0 := by
    have h1 := applySeq_eq_add_netChange (u := u) (E := E) (hE.symm ▸ hv) i
    rw [hE, huv i] at h1
    rw [netChange_append, netChange_excessEvents hN]
    omega
  have h1 : edgeSum ((fun j => if j = l then 1 else 0) ∘ c) (E ++ excessEvents n M a b) = 0 := by
    simp [edgeSum_eq_sum_netChange, hnet]
  rw [edgeSum_append, hzero, zero_add, edgeSum_excessEvents hN] at h1
  simp only [Function.comp_apply, hl.symm, ↓reduceIte, sub_zero, zero_sub, neg_mul, ite_mul,
    one_mul, zero_mul, sum_neg_distrib, ← sum_filter] at h1
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, Nat.cast_sum]
  linarith

/-- If the items are put into boxes so that each box used is filled exactly, then `v + excess` can
be turned into `v` with one deletion for each item and one for each unused box. -/
private theorem distance_le_of_filling {f : CostFunction} (hf : IsDeletionPermissive f)
    {n M : ℕ} {a b : ℕ → ℕ} (hN : N = n + M) {u v : Profile N} (hv : NoNullPosition v)
    (huv : ∀ i, u i = v i + excess n M a b i) {τ : ℕ → ℕ} (hτ : ∀ x < n, τ x < M)
    (hb : ∀ t ∈ (range n).image τ, ∑ x ∈ range n with τ x = t, a x = b t) :
    distance f u v ≤ (n + (M - #((range n).image τ)) : ℕ) := by
  set S := (range n).image τ
  have hSM : S ⊆ range M := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    exact mem_range.2 (hτ x (mem_range.1 hx))
  let E : List (Event N) := edges (range n) id (fun x => n + τ x + 1) (fun x => -(a x : ℤ)) ++
    edges (range M \ S) (fun _ => n) (fun t => n + t + 1) fun t => -(b t : ℤ)
  have hneg : ∀ e ∈ E, e.δ < 0 := by
    intro e he
    rcases List.mem_append.1 he with he | he <;>
      exact neg_of_mem_edges (fun x => by omega) he
  have hzero (h : ℕ → ℤ) : edgeSum h (E ++ excessEvents n M a b) = 0 := by
    have hfib : ∑ x ∈ range n, (h n - h (n + τ x + 1)) * a x =
        ∑ t ∈ S, (h n - h (n + t + 1)) * b t := by
      rw [← sum_fiberwise_of_maps_to (g := τ) (t := S) fun x hx => mem_image_of_mem τ hx]
      refine sum_congr rfl fun t ht => ?_
      rw [← hb t ht, Nat.cast_sum, mul_sum]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
    have hsplit := sum_sdiff (f := fun t => (h n - h (n + t + 1)) * (b t : ℤ)) hSM
    rw [edgeSum_append, edgeSum_append, edgeSum_edges, edgeSum_edges, edgeSum_excessEvents hN]
    · simp only [id, mul_neg, sum_neg_distrib, sub_mul, sum_sub_distrib] at hfib hsplit ⊢
      linarith
    · intro t ht
      have := mem_range.1 (mem_sdiff.1 ht).1
      omega
    · intro x hx
      have := hτ x (mem_range.1 hx)
      rw [mem_range] at hx
      exact ⟨by rw [id]; omega, by omega⟩
  have hnet (i : Fin N) : (u i : ℤ) + netChange E i = v i := by
    have h1 := hzero fun j => if j ≤ i then 1 else 0
    rw [← netChange_eq_edgeSum, netChange_append, netChange_excessEvents hN] at h1
    have h2 := huv i
    omega
  have happ : applySeq u E = v := funext fun i => by
    have h1 := applySeq_of_deletions hneg (u := u)
      (fun j => by rw [hnet j]; exact_mod_cast hv j) i
    rw [hnet i] at h1
    exact_mod_cast h1
  have h1 := length_edges (N := N) (range n) id (fun x => n + τ x + 1) fun x => -(a x : ℤ)
  have h2 := length_edges (N := N) (range M \ S) (fun _ => n) (fun t => n + t + 1)
    fun t => -(b t : ℤ)
  rw [card_range] at h1
  rw [card_sdiff_of_subset hSM, card_range] at h2
  have h3 : E.length ≤ n + (M - #S) := by
    rw [List.length_append]
    omega
  exact (iInf₂_le E happ).trans ((seqCost_le_length hf hneg u).trans (by exact_mod_cast h3))

/-! ### Weights that determine a three-element set -/

/-- A base in which sums of three digits `x³`, `x²` or `x` with `x < 3q` do not carry. -/
private def radix (q : ℕ) : ℕ := 81 * q ^ 3 + 1

/-- The weight of the element `x < 3q`, with digits `1, x³, x², x` in base `radix q`. -/
private def elementWeight (q x : ℕ) : ℕ :=
  ((radix q + x ^ 3) * radix q + x ^ 2) * radix q + x

private theorem digits_lt {q x : ℕ} (hx : x < 3 * q) :
    3 * x ^ 3 < radix q ∧ 3 * x ^ 2 < radix q ∧ 3 * x < radix q := by
  have h3 : x ^ 3 ≤ 27 * q ^ 3 := (Nat.pow_le_pow_left hx.le 3).trans (by rw [mul_pow]; norm_num)
  have h2 : x ^ 2 ≤ x ^ 3 ∧ x ≤ x ^ 3 := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · simp
    · exact ⟨Nat.pow_le_pow_right h (by norm_num), Nat.le_self_pow (by norm_num) x⟩
  unfold radix
  omega

private theorem elementWeight_bounds {q x : ℕ} (hx : x < 3 * q) :
    radix q ^ 3 ≤ elementWeight q x ∧ 3 * elementWeight q x < 4 * radix q ^ 3 := by
  obtain ⟨h3, h2, h1⟩ := digits_lt hx
  have step {A B d : ℕ} (hA : 3 * A < B) (hd : 3 * d < radix q) :
      3 * (A * radix q + d) < B * radix q := by nlinarith
  have h := step (step (A := radix q + x ^ 3) (B := 4 * radix q) (by omega) h2) h1
  unfold elementWeight
  constructor
  · nlinarith [Nat.zero_le (x ^ 3 * radix q ^ 2), Nat.zero_le (x ^ 2 * radix q)]
  · linarith

/-- Three integers are determined by their first three power sums: Newton's identities give the
cubic polynomial with roots `y₁, y₂, y₃`, and `x` is a root of it. -/
private theorem eq_or_eq_or_eq_of_power_sums {x a b y₁ y₂ y₃ : ℤ}
    (h1 : x + a + b = y₁ + y₂ + y₃) (h2 : x ^ 2 + a ^ 2 + b ^ 2 = y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2)
    (h3 : x ^ 3 + a ^ 3 + b ^ 3 = y₁ ^ 3 + y₂ ^ 3 + y₃ ^ 3) : x = y₁ ∨ x = y₂ ∨ x = y₃ := by
  have h : 6 * ((x - y₁) * ((x - y₂) * (x - y₃))) = 0 := by
    linear_combination (6 * x ^ 2 - 3 * x * (x + a + b + (y₁ + y₂ + y₃)) + (x + a + b) ^ 2 +
      (x + a + b) * (y₁ + y₂ + y₃) + (y₁ + y₂ + y₃) ^ 2 - 3 * (x ^ 2 + a ^ 2 + b ^ 2)) * h1 +
      (3 * x - 3 * (y₁ + y₂ + y₃)) * h2 + 2 * h3
  simpa [sub_eq_zero] using h

private theorem eq_of_sum_elementWeight_eq {q : ℕ} {X Y : Finset ℕ} (hX : #X = 3) (hY : #Y = 3)
    (hXq : ∀ x ∈ X, x < 3 * q) (hYq : ∀ y ∈ Y, y < 3 * q)
    (h : ∑ x ∈ X, elementWeight q x = ∑ y ∈ Y, elementWeight q y) : X = Y := by
  have expand {Z : Finset ℕ} (hZ : #Z = 3) : ∑ x ∈ Z, elementWeight q x =
      ((3 * radix q + ∑ x ∈ Z, x ^ 3) * radix q + ∑ x ∈ Z, x ^ 2) * radix q + ∑ x ∈ Z, x := by
    simp [elementWeight, sum_add_distrib, ← sum_mul, hZ]
  have small {Z : Finset ℕ} (hZ : #Z = 3) (d : ℕ → ℕ) (hd : ∀ x ∈ Z, 3 * d x < radix q) :
      ∑ x ∈ Z, d x < radix q := by
    have h1 : ∑ x ∈ Z, (3 * d x + 1) ≤ ∑ _x ∈ Z, radix q := sum_le_sum hd
    simp only [sum_add_distrib, ← mul_sum, sum_const, hZ, smul_eq_mul] at h1
    omega
  have digit {A B p r : ℕ} (hp : p < radix q) (hr : r < radix q)
      (h : A * radix q + p = B * radix q + r) : A = B ∧ p = r := by
    have h0 : 0 < radix q := by omega
    have h1 := (Nat.div_mod_unique h0).2 ⟨show p + radix q * A = A * radix q + p by ring, hp⟩
    have h2 := (Nat.div_mod_unique h0).2 ⟨show r + radix q * B = A * radix q + p by
      rw [h]; ring, hr⟩
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  rw [expand hX, expand hY] at h
  obtain ⟨h, e1⟩ := digit (small hX _ fun x hx => (digits_lt (hXq x hx)).2.2)
    (small hY _ fun x hx => (digits_lt (hYq x hx)).2.2) h
  obtain ⟨h, e2⟩ := digit (small hX _ fun x hx => (digits_lt (hXq x hx)).2.1)
    (small hY _ fun x hx => (digits_lt (hYq x hx)).2.1) h
  have e3 := Nat.add_left_cancel h
  refine eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (by rw [card_erase_of_mem hx, hX] : #(X.erase x) = 2)
  obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := card_eq_three.1 hY
  have hsX (d : ℕ → ℕ) : ∑ x ∈ X, d x = d x + d a + d b := by
    rw [← add_sum_erase X d hx, he, sum_pair hab, add_assoc]
  have hsY (d : ℕ → ℕ) : ∑ y ∈ {y₁, y₂, y₃}, d y = d y₁ + d y₂ + d y₃ := by
    rw [sum_insert (by simp [h12, h13]), sum_pair h23, add_assoc]
  rw [hsX, hsY] at e1 e2 e3
  have := eq_or_eq_or_eq_of_power_sums (x := x) (a := a) (b := b) (y₁ := y₁) (y₂ := y₂)
    (y₃ := y₃) (by exact_mod_cast e1) (by exact_mod_cast e2) (by exact_mod_cast e3)
  simpa using this

/-! ### Exact covers by three-element sets -/

open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- The weight of a subset: the sum of the weights of its elements. -/
private def setWeight (q : ℕ) (s : List ℕ) : ℕ := (s.map (elementWeight q)).sum

private theorem setWeight_eq {q : ℕ} {s : List ℕ} (hs : s.Nodup) :
    setWeight q s = ∑ x ∈ s.toFinset, elementWeight q x :=
  (List.sum_toFinset _ hs).symm

private theorem getD_mem {C : List (List ℕ)} {t : ℕ} (ht : t < C.length) : C.getD t [] ∈ C := by
  rw [List.getD_eq_getElem _ _ ht]
  exact List.getElem_mem ht

private theorem setWeight_bounds {q : ℕ} {C : List (List ℕ)} (hwf : WellFormed (q, C)) {t : ℕ}
    (ht : t < C.length) : 3 * radix q ^ 3 ≤ setWeight q (C.getD t []) ∧
      setWeight q (C.getD t []) < 4 * radix q ^ 3 := by
  have hs : (C.getD t []).length = 3 ∧ (C.getD t []).Nodup ∧ ∀ x ∈ C.getD t [], x < 3 * q :=
    hwf _ (getD_mem ht)
  have hcard : #(C.getD t []).toFinset = 3 := by rw [List.toFinset_card_of_nodup hs.2.1, hs.1]
  have hb : ∀ x ∈ (C.getD t []).toFinset, radix q ^ 3 ≤ elementWeight q x ∧
      3 * elementWeight q x < 4 * radix q ^ 3 :=
    fun x hx => elementWeight_bounds (hs.2.2 x (List.mem_toFinset.1 hx))
  have h1 := card_nsmul_le_sum _ (fun x => elementWeight q x) _ fun x hx => (hb x hx).1
  have h2 := sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun x hx => (hb x hx).2
  rw [setWeight_eq hs.2.1]
  simp only [← mul_sum, sum_const, hcard, smul_eq_mul] at h1 h2
  omega

/-- Classes of positions as in `exists_classes_of_distance_le`, at least `q + 1` of them, give an
exact cover: each class other than that of the position `3q` has one set, and its elements. -/
private theorem feasible_of_classes {q : ℕ} {C : List (List ℕ)} (hwf : WellFormed (q, C))
    {c : ℕ → ℕ} (hcard : q + 1 ≤ #((range (3 * q + C.length + 1)).image c))
    (hc : ∀ l ≠ c (3 * q), ∑ x ∈ range (3 * q) with c x = l, elementWeight q x =
      ∑ t ∈ range C.length with c (3 * q + t + 1) = l, setWeight q (C.getD t [])) :
    ExactCoverBy3SetsFeasible (q, C) := by
  classical
  let X (l : ℕ) : Finset ℕ := {x ∈ range (3 * q) | c x = l}
  let T (l : ℕ) : Finset ℕ := {t ∈ range C.length | c (3 * q + t + 1) = l}
  set L := ((range (3 * q + C.length + 1)).image c).erase (c (3 * q)) with hL
  have hLcard : q ≤ #L := by
    have h := pred_card_le_card_erase (s := (range (3 * q + C.length + 1)).image c)
      (a := c (3 * q))
    rw [← hL] at h
    omega
  have hXT : ∀ l ∈ L, ∑ x ∈ X l, elementWeight q x = ∑ t ∈ T l, setWeight q (C.getD t []) :=
    fun l hl => hc l (mem_erase.1 hl).1
  -- Compare the weights of the elements and of the sets of a class.
  have hweight : ∀ l ∈ L, 9 * #(T l) ≤ 4 * #(X l) := by
    intro l hl
    have h1 := card_nsmul_le_sum (T l) (fun t => setWeight q (C.getD t [])) _ fun t ht =>
      (setWeight_bounds hwf (mem_range.1 (mem_filter.1 ht).1)).1
    have h2 := sum_le_card_nsmul (X l) (fun x => 3 * elementWeight q x) _ fun x hx =>
      (elementWeight_bounds (mem_range.1 (mem_filter.1 hx).1)).2.le
    rw [← mul_sum, hXT l hl, smul_eq_mul] at h2
    rw [smul_eq_mul] at h1
    refine Nat.le_of_mul_le_mul_right (c := radix q ^ 3) ?_ (by simp [radix])
    linarith
  have hT : ∀ l ∈ L, 0 < #(T l) := by
    intro l hl
    have hne := (mem_erase.1 hl).1
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_erase.1 hl).2
    rw [mem_range] at hj
    rcases lt_trichotomy j (3 * q) with h | rfl | h
    · by_contra h0
      have h1 := hXT _ hl
      rw [card_eq_zero.1 (Nat.eq_zero_of_not_pos h0), sum_empty, sum_eq_zero_iff] at h1
      have h2 := h1 j (mem_filter.2 ⟨mem_range.2 h, rfl⟩)
      have h3 := (elementWeight_bounds h).1
      have h4 : 0 < radix q ^ 3 := by simp [radix]
      omega
    · exact absurd rfl hne
    · exact card_pos.2 ⟨j - (3 * q + 1), mem_filter.2 ⟨mem_range.2 (by omega), by congr 1; omega⟩⟩
  -- Count the elements.
  have hsub : L.biUnion X ⊆ range (3 * q) := biUnion_subset.2 fun l _ => filter_subset _ _
  have hdisj : (L : Set ℕ).PairwiseDisjoint X := fun l _ l' _ hll => disjoint_left.2 fun x h h' =>
    hll ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)
  have hthree : ∀ l ∈ L, 3 ≤ #(X l) := fun l hl => by have := hweight l hl; have := hT l hl; omega
  have hge := card_nsmul_le_sum L (fun l => #(X l)) 3 hthree
  have hle := card_le_card hsub
  rw [card_biUnion hdisj, card_range] at hle
  rw [smul_eq_mul] at hge
  have hexact : ∀ l ∈ L, 3 = #(X l) :=
    (sum_eq_sum_iff_of_le hthree).1 (by rw [sum_const, smul_eq_mul]; omega)
  have hall : L.biUnion X = range (3 * q) :=
    eq_of_subset_of_card_le hsub (by rw [card_biUnion hdisj, card_range]; omega)
  -- So the elements of such a class are those of its only set.
  have hset : ∀ l ∈ L, ∃ s ∈ C, X l = s.toFinset := by
    intro l hl
    obtain ⟨t, ht⟩ := card_eq_one.1 (show #(T l) = 1 by
      have := hweight l hl; have := hT l hl; have := hexact l hl; omega)
    have hs := getD_mem (mem_range.1 (mem_filter.1 (ht ▸ mem_singleton_self t : t ∈ T l)).1)
    obtain ⟨hlen, hnodup, hlt⟩ := hwf _ hs
    refine ⟨_, hs, eq_of_sum_elementWeight_eq (hexact l hl).symm
      (by rw [List.toFinset_card_of_nodup hnodup, hlen])
      (fun x hx => mem_range.1 (mem_filter.1 hx).1)
      (fun x hx => hlt x (List.mem_toFinset.1 hx)) ?_⟩
    rw [hXT l hl, ht, sum_singleton, setWeight_eq hnodup]
  choose! σ hσ hσX using hset
  refine ⟨C.filter fun s => ∃ l ∈ L, σ l = s, List.filter_sublist, fun x hx => ?_⟩
  obtain ⟨l, hl, hxl⟩ := mem_biUnion.1 (hall.symm ▸ mem_range.2 hx : x ∈ L.biUnion X)
  refine ⟨σ l, ⟨List.mem_filter.2 ⟨hσ l hl, decide_eq_true ⟨l, hl, rfl⟩⟩,
    List.mem_toFinset.1 (hσX l hl ▸ hxl)⟩, ?_⟩
  rintro s ⟨hs, hxs⟩
  obtain ⟨l', hl', rfl⟩ := of_decide_eq_true (List.mem_filter.1 hs).2
  have hxl' : x ∈ X l' := by rw [hσX l' hl']; exact List.mem_toFinset.2 hxs
  rw [← (mem_filter.1 hxl).2, ← (mem_filter.1 hxl').2]

/-- An exact cover puts each element into a set of the cover, listed once, and fills `q` sets. -/
private theorem exists_filling {q : ℕ} {C : List (List ℕ)} (hwf : WellFormed (q, C))
    (hC : ExactCoverBy3SetsFeasible (q, C)) :
    ∃ τ : ℕ → ℕ, (∀ x < 3 * q, τ x < C.length) ∧ #((range (3 * q)).image τ) = q ∧
      ∀ t ∈ (range (3 * q)).image τ,
        ∑ x ∈ range (3 * q) with τ x = t, elementWeight q x = setWeight q (C.getD t []) := by
  obtain ⟨S, hS, hex⟩ := hC
  choose! σ hσ hσu using hex
  dsimp only at hσ hσu hS
  have hσC : ∀ x < 3 * q, σ x ∈ C := fun x hx => hS.subset (hσ x hx).1
  have hτ : ∀ x < 3 * q, C.idxOf (σ x) < C.length := fun x hx =>
    List.idxOf_lt_length_iff.2 (hσC x hx)
  have hget : ∀ x < 3 * q, C.getD (C.idxOf (σ x)) [] = σ x := fun x hx => by
    rw [List.getD_eq_getElem _ _ (hτ x hx)]
    exact List.getElem_idxOf _
  have hfib : ∀ x < 3 * q,
      {y ∈ range (3 * q) | C.idxOf (σ y) = C.idxOf (σ x)} = (σ x).toFinset := by
    intro x hx
    ext y
    rw [mem_filter, mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hy, h⟩
      have : σ y = σ x := by rw [← hget y hy, h, hget x hx]
      exact this ▸ (hσ y hy).2
    · intro hy
      have hyq := (hwf _ (hσC x hx)).2.2 y hy
      exact ⟨hyq, by rw [hσu y hyq _ ⟨(hσ x hx).1, hy⟩]⟩
  refine ⟨fun x => C.idxOf (σ x), hτ, ?_, ?_⟩
  · have h := card_eq_sum_card_image (fun x => C.idxOf (σ x)) (range (3 * q))
    rw [card_range, sum_const_nat (m := 3)] at h
    · omega
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      rw [mem_range] at hx
      have hw := hwf _ (hσC x hx)
      rw [hfib x hx, List.toFinset_card_of_nodup hw.2.1, hw.1]
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    rw [mem_range] at hx
    rw [hfib x hx, hget x hx, setWeight_eq (hwf _ (hσC x hx)).2.1]

private theorem le_length_of_feasible {q : ℕ} {C : List (List ℕ)} (hwf : WellFormed (q, C))
    (hC : ExactCoverBy3SetsFeasible (q, C)) : q ≤ C.length := by
  obtain ⟨τ, hτ, hcard, -⟩ := exists_filling hwf hC
  rw [← hcard, ← card_range C.length]
  refine card_le_card fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
  exact mem_range.2 (hτ x (mem_range.1 hx))

/-- The reduction is correct on well-formed instances, for the profiles as functions. -/
private theorem distance_le_iff_feasible {f : CostFunction} (hunit : IsUnitCost f)
    (hdel : IsDeletionPermissive f) {q : ℕ} {C : List (List ℕ)} (hwf : WellFormed (q, C))
    (hN : N = 3 * q + C.length) {u v : Profile N} (hv : NoNullPosition v)
    (huv : ∀ i, u i = v i +
      excess (3 * q) C.length (elementWeight q) (fun t => setWeight q (C.getD t [])) i) :
    distance f u v ≤ (2 * q + C.length : ℕ) ↔ ExactCoverBy3SetsFeasible (q, C) := by
  constructor
  · intro h
    obtain ⟨c, hcard, hc⟩ := exists_classes_of_distance_le hunit hN hv huv h
    exact feasible_of_classes hwf (by omega) hc
  · intro h
    obtain ⟨τ, hτ, hcard, hsum⟩ := exists_filling hwf h
    have hle := le_length_of_feasible hwf h
    refine (distance_le_of_filling hdel hN hv huv hτ hsum).trans ?_
    rw [hcard]
    exact_mod_cast (by omega : 3 * q + (C.length - q) ≤ 2 * q + C.length)

/-! ### The reduction on instances -/

/-- The copy number `u i = 1 + excess i` of the constructed instance, computed from lists. -/
private def copyNumber (q : ℕ) (C : List (List ℕ)) (i : ℕ) : ℕ :=
  ((List.range (3 * q)).map fun x =>
      if x < i + 1 && i < 3 * q then elementWeight q x else 0).sum +
    (C.zipIdx.map fun p =>
      if 3 * q < i + 1 && i < 3 * q + p.2 + 1 then setWeight q p.1 else 0).sum + 1

/-- The instance `(u, v, k)` constructed from the sets `C` over `{0, …, 3q - 1}`. -/
private def profiles (q : ℕ) (C : List (List ℕ)) : List ℕ × List ℕ × ℕ :=
  ((List.range (3 * q + C.length)).map (copyNumber q C),
    (List.range (3 * q + C.length)).map fun _ => 1, 2 * q + C.length)

/-- A polynomial bound on the copy numbers of `profiles` in terms of the number of positions. -/
private noncomputable def bound : Polynomial ℕ :=
  4 * Polynomial.X * (81 * Polynomial.X ^ 3 + 1) ^ 3 + 1

private theorem copyNumber_eq (q : ℕ) (C : List (List ℕ)) (i : ℕ) : copyNumber q C i =
    1 + excess (3 * q) C.length (elementWeight q) (fun t => setWeight q (C.getD t [])) i := by
  have hz : C.zipIdx = (List.range C.length).map fun t => (C.getD t [], t) :=
    List.ext_getElem (by simp) fun t h _ => by
      simp [List.getElem?_eq_getElem (by simpa using h : t < C.length)]
  have hsum (n : ℕ) (g : ℕ → ℕ) : ((List.range n).map g).sum = ∑ x ∈ range n, g x := rfl
  rw [copyNumber, hz, List.map_map, hsum, hsum, excess, add_comm]
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]

private theorem excess_le {q : ℕ} {C : List (List ℕ)} (hwf : WellFormed (q, C)) (i : ℕ) :
    excess (3 * q) C.length (elementWeight q) (fun t => setWeight q (C.getD t [])) i ≤
      4 * (3 * q + C.length) * radix q ^ 3 := by
  have h1 := sum_le_card_nsmul (range (3 * q))
    (fun x => if x ≤ i ∧ i < 3 * q then elementWeight q x else 0) (4 * radix q ^ 3)
    fun x hx => by
      have := (elementWeight_bounds (mem_range.1 hx)).2
      split_ifs <;> omega
  have h2 := sum_le_card_nsmul (range C.length)
    (fun t => if 3 * q ≤ i ∧ i ≤ 3 * q + t then setWeight q (C.getD t []) else 0)
    (4 * radix q ^ 3) fun t ht => by
      have := (setWeight_bounds hwf (mem_range.1 ht)).2
      split_ifs <;> omega
  refine (add_le_add h1 h2).trans_eq ?_
  simp only [card_range, smul_eq_mul]
  ring

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

open Classical in
private theorem dec_profiles {f : CostFunction} (hunit : IsUnitCost f)
    (hdel : IsDeletionPermissive f) {q : ℕ} {C : List (List ℕ)} (hwf : WellFormed (q, C)) :
    boundedTransformationDec f bound (bitEncode (profiles q C)) =
      decide (ExactCoverBy3SetsFeasible (q, C)) := by
  have hN : (profiles q C).1.length = 3 * q + C.length := by simp [profiles]
  have hu (i : Fin (profiles q C).1.length) : (profiles q C).1.getD i 0 = copyNumber q C i := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    simp [profiles]
  have hv (i : Fin (profiles q C).1.length) : (profiles q C).2.1.getD i 0 = 1 := by
    rw [List.getD_eq_getElem _ _ (by simpa [profiles] using i.isLt)]
    simp [profiles]
  have hbound : IsBoundedInstance bound (profiles q C) := by
    refine ⟨by simp [profiles], fun c hc => ?_⟩
    have hradix : radix q ≤ 81 * (3 * q + C.length) ^ 3 + 1 :=
      Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
    have heval : bound.eval (profiles q C).1.length =
        4 * (3 * q + C.length) * (81 * (3 * q + C.length) ^ 3 + 1) ^ 3 + 1 := by
      simp [hN, bound]
    rw [heval]
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      have h1 := excess_le hwf i
      have h2 := Nat.mul_le_mul_left (4 * (3 * q + C.length)) (Nat.pow_le_pow_left hradix 3)
      rw [copyNumber_eq]
      omega
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      omega
  have h := distance_le_iff_feasible hunit hdel hwf hN
    (u := fun i => (profiles q C).1.getD i 0) (v := fun i => (profiles q C).2.1.getD i 0)
    (fun i => Nat.lt_of_lt_of_eq Nat.one_pos (hv i).symm)
    (fun i => by rw [hu, hv, copyNumber_eq])
  unfold boundedTransformationDec
  rw [bitDecode_bitEncode, decide_eq_decide]
  exact (and_iff_right hbound).trans h

/-- The number of defects of the list `s` as a three-element subset of `{0, …, 3q - 1}`. -/
private def defects (q : ℕ) (s : List ℕ) : ℕ :=
  (if s.length = 3 then 0 else 1) + (if s.Nodup then 0 else 1) +
    (s.map fun x => if x < 3 * q then 0 else 1).sum

private theorem defects_eq_zero {q : ℕ} {s : List ℕ} :
    defects q s = 0 ↔ s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < 3 * q := by
  simp [defects, List.sum_eq_zero_iff, and_assoc]

/-- The parameter `q`, replaced by `0` when there are fewer than `q` sets. It is at most the length
of the input, although `q` is written in binary. -/
private def clamp (i : ExactCoverBy3SetsInstance) : ℕ := if i.1 < i.2.length + 1 then i.1 else 0

/-- The reduction: `profiles` on well-formed instances with at least `q` sets, and an instance with
profiles of different dimensions on all others. -/
private def reduce (i : ExactCoverBy3SetsInstance) : List ℕ × List ℕ × ℕ :=
  if i.1 < i.2.length + 1 && (i.2.map (defects i.1)).sum = 0 then profiles (clamp i) i.2
  else ([], [1], 0)

private theorem dec_malformed {f : CostFunction} {p : Polynomial ℕ} :
    boundedTransformationDec f p (bitEncode (([], [1], 0) : List ℕ × List ℕ × ℕ)) = false := by
  simp [boundedTransformationDec, IsBoundedInstance]

open Classical in
private theorem dec_reduce {f : CostFunction} (hunit : IsUnitCost f)
    (hdel : IsDeletionPermissive f) (i : ExactCoverBy3SetsInstance) :
    boundedTransformationDec f bound (bitEncode (reduce i)) =
      decide (WellFormed i ∧ ExactCoverBy3SetsFeasible i) := by
  obtain ⟨q, C⟩ := i
  have hwf : (C.map (defects q)).sum = 0 ↔ WellFormed (q, C) := by
    simp [List.sum_eq_zero_iff, defects_eq_zero, WellFormed]
  by_cases h : q < C.length + 1 ∧ WellFormed (q, C)
  · have hr : reduce (q, C) = profiles q C := by simp [reduce, clamp, hwf, h.1, h.2]
    rw [hr, dec_profiles hunit hdel h.2]
    simp [h.2]
  · have hr : reduce (q, C) = ([], [1], 0) := by
      simp only [reduce, Bool.and_eq_true, decide_eq_true_eq, hwf, h, ↓reduceIte]
    rw [hr, dec_malformed, eq_comm, decide_eq_false_iff_not]
    exact fun hc => h ⟨Nat.lt_succ_of_le (le_length_of_feasible hc.1 hc.2), hc.1⟩

/-! ### Running time -/

open MetaMathlibExt Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete (Partition.reduceToSubsetSum)
open MetaMathlibExt.Complexity.NPComplete.Partition.MembershipMachine
  (isPolyTime_reduceToSubsetSum)

private theorem polySum {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {w : α → β → ℕ} (hl : PolyRaw l)
    (hw : PolyRaw fun p : α × β => w p.1 p.2) : PolyRaw fun a => ((l a).map (w a)).sum := by
  obtain ⟨F, hF, hFe⟩ := PolyRaw.listMap (f := w) hl hw
  -- The SUBSET-SUM instance built from a list for PARTITION starts with the sum of the list.
  refine ⟨fun x => FrameLoop.firstFrame (Partition.reduceToSubsetSum (F x)),
    (hF.comp isPolyTime_reduceToSubsetSum).comp FrameLoop.polyFirstFrame, fun a => ?_⟩
  simp [hFe, Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]

private theorem polyWindow {α : Type} [BitstringEncoding α] {a b c d w : α → ℕ} (ha : PolyRaw a)
    (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d) (hw : PolyRaw w) :
    PolyRaw fun r => if a r < b r && c r < d r then w r else 0 :=
  PolyRaw.ite (PolyRaw.boolOp (· && ·) ((ha.pair hb).comp PolyRaw.natLt)
    ((hc.pair hd).comp PolyRaw.natLt)) hw (PolyRaw.const 0)

private theorem polyElementWeight {α : Type} [BitstringEncoding α] {q x : α → ℕ}
    (hq : PolyRaw q) (hx : PolyRaw x) : PolyRaw fun a => elementWeight (q a) (x a) := by
  have hr : PolyRaw fun a => radix (q a) :=
    (PolyRaw.polyEval (81 * Polynomial.X ^ 3 + 1) hq).congr fun a => by simp [radix]
  have hp (k : ℕ) : PolyRaw fun a => x a ^ k :=
    (PolyRaw.polyEval (Polynomial.X ^ k) hx).congr fun a => by simp
  exact ((((hr.natAdd (hp 3)).natMul hr).natAdd (hp 2)).natMul hr).natAdd hx

private theorem polySetWeight {α : Type} [BitstringEncoding α] {q : α → ℕ} {s : α → List ℕ}
    (hq : PolyRaw q) (hs : PolyRaw s) : PolyRaw fun a => setWeight (q a) (s a) :=
  polySum (w := fun a => elementWeight (q a)) hs
    (polyElementWeight (PolyRaw.fst.comp hq) PolyRaw.snd)

private theorem polyDefects : PolyRaw fun p : ℕ × List ℕ => defects p.1 p.2 := by
  have hs : PolyRaw fun p : ℕ × List ℕ => p.2 := PolyRaw.snd
  have h1 := ((hs.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq
  have h2 : PolyRaw fun s : List ℕ => decide s.Nodup :=
    ⟨_, FrameLoop.polyBit (MetaMathlibExt.Complexity.NPComplete.BanksWinner.polyNodupNat polyId),
      fun s => by simp [PolyRaw.encode_bool]⟩
  have h3 : PolyRaw fun r : (ℕ × List ℕ) × ℕ => decide (r.2 < 3 * r.1.1) :=
    (PolyRaw.snd.pair ((PolyRaw.const 3).natMul (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt
  have h4 := polySum (w := fun (p : ℕ × List ℕ) x => if decide (x < 3 * p.1) then 0 else 1) hs
    (PolyRaw.ite h3 (PolyRaw.const 0) (PolyRaw.const 1))
  exact (((PolyRaw.ite h1 (PolyRaw.const 0) (PolyRaw.const 1)).natAdd
    (PolyRaw.ite (hs.comp h2) (PolyRaw.const 0) (PolyRaw.const 1))).natAdd h4).congr
    fun p => by simp [defects]

private theorem polyLe : PolyRaw fun i : ExactCoverBy3SetsInstance =>
    decide (i.1 < i.2.length + 1) :=
  (PolyRaw.fst.pair ((PolyRaw.snd.comp PolyRaw.length).comp PolyRaw.succ)).comp PolyRaw.natLt

private theorem polyClamp : PolyRaw clamp :=
  (PolyRaw.ite polyLe PolyRaw.fst (PolyRaw.const 0)).congr fun i => by simp [clamp]

private theorem clamp_le (i : ExactCoverBy3SetsInstance) : clamp i ≤ i.2.length := by
  unfold clamp
  split_ifs <;> omega

private theorem polyProfiles :
    PolyRaw fun i : ExactCoverBy3SetsInstance => profiles (clamp i) i.2 := by
  have hC : PolyRaw fun i : ExactCoverBy3SetsInstance => i.2 := PolyRaw.snd
  have hq : PolyRaw fun i => 3 * clamp i := (PolyRaw.const 3).natMul polyClamp
  have hlen : PolyRaw fun i : ExactCoverBy3SetsInstance => i.2.length := hC.comp PolyRaw.length
  have hsize (i : ExactCoverBy3SetsInstance) : 3 * clamp i + i.2.length ≤
      (4 * Polynomial.X : Polynomial ℕ).eval (bitEncode i).length := by
    have h1 := PolyRaw.length_le_encode_list i.2
    have h2 := clamp_le i
    rw [PolyRaw.encode_prod, List.length_append, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega
  have hrow : PolyRaw fun i => List.range (3 * clamp i) :=
    PolyRaw.range hq _ fun i => (Nat.le_add_right _ _).trans (hsize i)
  have hpos : PolyRaw fun i : ExactCoverBy3SetsInstance => List.range (3 * clamp i + i.2.length) :=
    PolyRaw.range (hq.natAdd hlen) _ hsize
  have helements : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ =>
      ((List.range (3 * clamp p.1)).map fun x =>
        if x < p.2 + 1 && p.2 < 3 * clamp p.1 then elementWeight (clamp p.1) x else 0).sum := by
    have hi : PolyRaw fun r : (ExactCoverBy3SetsInstance × ℕ) × ℕ => r.1.2 :=
      PolyRaw.fst.comp PolyRaw.snd
    have hj : PolyRaw fun r : (ExactCoverBy3SetsInstance × ℕ) × ℕ => r.1.1 :=
      PolyRaw.fst.comp PolyRaw.fst
    exact polySum (PolyRaw.fst.comp hrow) (polyWindow PolyRaw.snd (hi.comp PolyRaw.succ) hi
      (hj.comp hq) (polyElementWeight (hj.comp polyClamp) PolyRaw.snd))
  have hsets : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => (p.1.2.zipIdx.map fun r =>
      if 3 * clamp p.1 < p.2 + 1 && p.2 < 3 * clamp p.1 + r.2 + 1 then setWeight (clamp p.1) r.1
      else 0).sum := by
    have hi : PolyRaw fun r : (ExactCoverBy3SetsInstance × ℕ) × (List ℕ × ℕ) => r.1.2 :=
      PolyRaw.fst.comp PolyRaw.snd
    have hj : PolyRaw fun r : (ExactCoverBy3SetsInstance × ℕ) × (List ℕ × ℕ) => r.1.1 :=
      PolyRaw.fst.comp PolyRaw.fst
    exact polySum ((PolyRaw.fst.comp hC).comp PolyRaw.zipIdx)
      (polyWindow (hj.comp hq) (hi.comp PolyRaw.succ) hi
        (((hj.comp hq).natAdd PolyRaw.snd_snd).comp PolyRaw.succ)
        (polySetWeight (hj.comp polyClamp) PolyRaw.snd_fst))
  exact (PolyRaw.listMap hpos ((helements.natAdd hsets).comp PolyRaw.succ)).pair
    ((PolyRaw.listMap hpos (PolyRaw.const 1)).pair
      (((PolyRaw.const 2).natMul polyClamp).natAdd hlen))

private theorem polyReduce : PolyRaw reduce := by
  have h1 : PolyRaw fun r : ExactCoverBy3SetsInstance × List ℕ => defects r.1.1 r.2 :=
    ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp polyDefects
  have h2 := ((polySum (w := fun i : ExactCoverBy3SetsInstance => defects i.1) PolyRaw.snd h1).pair
    (PolyRaw.const 0)).comp PolyRaw.natEq
  exact PolyRaw.ite (PolyRaw.boolOp (· && ·) polyLe h2) polyProfiles (PolyRaw.const ([], [1], 0))

/-! ### The theorem -/

/-- EXACT COVER BY 3-SETS reduces to the bounded transformation problem. -/
private theorem exactCoverBy3SetsDec_polyManyOneRed {f : CostFunction} (hunit : IsUnitCost f)
    (hdel : IsDeletionPermissive f) : Cslib.Complexity.PolyManyOneRed exactCoverBy3SetsDec
      (boundedTransformationDec f bound) := by
  have hnat := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hnat' := FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list
    FrameLoop.polyDecodable_nat)
  refine ⟨_, (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat hnat)
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat hnat') polyReduce ([], [1], 0)).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  unfold exactCoverBy3SetsDec
  rw [Function.comp_apply]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => exact dec_malformed.symm
  | some i => exact (dec_reduce hunit hdel i).symm

/-- **Strong NP-hardness of copy-number profile transformation** (Cordonnier and Lafond,
Theorem 1). Let $f : \mathbb{N} \times \mathbb{Z} \to \mathbb{N} \cup \{\infty\}$ be a unit-cost
($f(c, \delta) \in \{1, \infty\}$ for all $c, \delta$) and deletion-permissive ($f(c, \delta) = 1$
for all $c$ and all $\delta < 0$) cost function. Then the CNP-transformation problem for $f$
(given copy-number profiles $u, v \in \mathbb{N}^n$ and $k \in \mathbb{N}$, is
$d_f(u, v) \le k$?) is strongly NP-hard, even when $u$ and $v$ have no null positions: there is a
polynomial $p$ with natural-number coefficients such that $B_{f,p}$ is NP-hard
(`Cslib.Complexity.NPHard`: for every decision problem $L$ in NP, some polynomial-time computable
map $g$ on bitstrings satisfies $L(x) = B_{f,p}(g(x))$ for every bitstring $x$), where
$B_{f,p}$ (`boundedTransformationDec`) accepts exactly the encodings of the
triples $(u, v, k)$ with $u$ and $v$ of the same dimension $n$, every copy number of $u$ and $v$
in $[1, p(n)]$, and $d_f(u, v) \le k$. Here $d_f(u, v)$ is the least cost of a sequence of events
$(s, t, \delta)$ transforming $u$ into $v$ ($\infty$ when there is none), an event setting
$u_i \mapsto \max(u_i + \delta, 0)$ on the positions $s \le i \le t$ with $u_i > 0$ and costing
$\max_{s \le i \le t} f(u_i, \delta)$. For $f$ the deletions-only cost function this is hardness
when only deletions are allowed.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Theorem 1 and section
"Background", paragraph "Our results", https://doi.org/10.1186/s12864-020-6611-3 (open access:
PMC7160889). -/
public theorem boundedTransformationDec_stronglyNPHard (f : CostFunction)
    (hunit : IsUnitCost f) (hdel : IsDeletionPermissive f) :
    ∃ p : Polynomial ℕ, Cslib.Complexity.NPHard (boundedTransformationDec f p) := by
  have h : Cslib.Complexity.NPHard exactCoverBy3SetsDec :=
    .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_exactCoverBy3Sets
  exact ⟨bound, h.of_polyManyOneRed (exactCoverBy3SetsDec_polyManyOneRed hunit hdel)⟩

end WantedExt.Biology.CancerGenomics.CopyNumberProfileTransformationWanted

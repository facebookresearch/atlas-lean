/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) is NP-complete

Source:
I. Elias, "Settling the intractability of multiple alignment", Journal of Computational
Biology 13 (2006), 1323-1339, doi:10.1089/cmb.2006.13.1323 (NP-hard for every metric over a
binary or larger alphabet, in particular the unit metric);
earlier: L. Wang and T. Jiang, "On the complexity of multiple sequence alignment", Journal of
Computational Biology 1 (1994), 337-348, doi:10.1089/cmb.1994.1.337 (a non-metric score).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE

The decision problem is for a binary alphabet, the unit metric and a variable number
of input words. The reduction preserves the decision on every bit string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

open Cslib.Algorithms.Lean Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
open List (replicate)

private abbrev Word := List Bool

/-! ### Masks of a template -/

/-- The letters of `T` at the positions where the mask `m` is true. -/
def readMask (T m : List Bool) : List Bool :=
  (T.zip m).filterMap fun p => if p.2 then some p.1 else none

/-- `m` is a mask of `T` reading `x`. -/
def IsMask (T x m : List Bool) : Prop :=
  m.length = T.length ∧ readMask T m = x

/-- The number of positions where two masks differ. -/
def hamming (m m' : List Bool) : ℕ :=
  ((m.zip m').filter fun p => p.1 != p.2).length

/-- The sum of `hamming` over all pairs of masks of a list. -/
def pairCost : List (List Bool) → ℕ
  | [] => 0
  | m :: ms => (ms.map (hamming m)).sum + pairCost ms

/-- The total number of letters the strings `xs` miss from `T`. -/
def deficit (T : List Bool) (xs : List (List Bool)) : ℕ :=
  (xs.map fun x => T.length - x.length).sum

/-! ### Rows of an alignment -/

/-- The number of positions where two rows of an alignment differ. -/
def diffCount (r r' : List (Option Bool)) : ℕ :=
  ((r.zip r').filter fun p => p.1 != p.2).length

/-- The SP-score of a list of rows under the unit metric. -/
def spCost : List (List (Option Bool)) → ℕ
  | [] => 0
  | r :: rs => (rs.map (diffCount r)).sum + spCost rs

theorem columnScore_unit (a b : Option Bool) :
    columnScore unitScore 1 (a, b) = if a = b then 0 else 1 := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rfl

theorem sum_columnScore {k : ℕ} (A : MSAlignment k Bool) (i j : Fin k) :
    (A.map fun c => columnScore unitScore 1 (c i, c j)).sum =
      (diffCount (A.map (· i)) (A.map (· j)) : ℤ) := by
  simp only [columnScore_unit]
  induction A with
  | nil => simp [diffCount]
  | cons c A ih =>
    simp only [diffCount] at ih
    simp only [List.map_cons, List.sum_cons, ih, diffCount, List.zip_cons_cons,
      List.filter_cons]
    by_cases h : c i = c j <;> simp [h]
    omega

theorem pairFinset_sum_succ {k : ℕ} (g : Fin (k + 1) × Fin (k + 1) → ℤ) :
    ∑ p ∈ pairFinset (k + 1), g p =
      ∑ j : Fin k, g (0, j.succ) + ∑ p ∈ pairFinset k, g (p.1.succ, p.2.succ) := by
  have he (n : ℕ) (h : Fin n × Fin n → ℤ) :
      ∑ p ∈ pairFinset n, h p = ∑ i, ∑ j, if i < j then h (i, j) else 0 := by
    rw [pairFinset, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [he, he, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Fin.succ_pos, Fin.succ_lt_succ_iff]

theorem spCost_ofFn {k : ℕ} (r : Fin k → List (Option Bool)) :
    (spCost (List.ofFn r) : ℤ) = ∑ p ∈ pairFinset k, (diffCount (r p.1) (r p.2) : ℤ) := by
  induction k with
  | zero => simp [spCost, pairFinset]
  | succ k ih =>
    rw [List.ofFn_succ, spCost, Nat.cast_add, ih,
      pairFinset_sum_succ (fun p => (diffCount (r p.1) (r p.2) : ℤ))]
    simp [List.sum_ofFn]

theorem msaScore_eq_spCost {k : ℕ} (A : MSAlignment k Bool) :
    msaScore unitScore 1 A = spCost (List.ofFn fun j => A.map (· j)) := by
  rw [msaScore_eq_sum_induced, spCost_ofFn]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [alignmentScore_inducedPair, sum_columnScore]

theorem spCost_append (a b : List (List (Option Bool))) :
    spCost (a ++ b) = spCost a + (a.map fun r => (b.map (diffCount r)).sum).sum + spCost b := by
  induction a with
  | nil => simp [spCost]
  | cons r a ih =>
    simp only [List.cons_append, spCost, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]
    omega

/-! ### Rows against a template row -/

/-- Positions where `r` has a letter that `t` does not have. -/
def bad (t r : List (Option Bool)) : ℕ :=
  ((t.zip r).filter fun p => p.2.isSome && p.1 != p.2).length

theorem template_le : ∀ (t r : List (Option Bool)), t.length = r.length →
    (t.filterMap id).length + bad t r ≤ diffCount t r + (r.filterMap id).length
  | [], [], _ => by simp [bad, diffCount]
  | a :: t, b :: r, h => by
    have ih := template_le t r (by simpa using h)
    simp only [bad, diffCount] at ih ⊢
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
      simp at ih ⊢ <;> omega

theorem bad_le_diffCount : ∀ (t r : List (Option Bool)), bad t r ≤ diffCount t r
  | [], _ => by simp [bad, diffCount]
  | _ :: _, [] => by simp [bad, diffCount]
  | a :: t, b :: r => by
    have ih := bad_le_diffCount t r
    simp only [bad, diffCount] at ih ⊢
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
      simp at ih ⊢ <;> omega

/-- The mask of `r` on the letters of `t`. -/
def maskOf (t r : List (Option Bool)) : List Bool :=
  (t.zip r).filterMap fun p => if p.1.isSome then some p.2.isSome else none

theorem maskOf_spec : ∀ (t r : List (Option Bool)), t.length = r.length → bad t r = 0 →
    IsMask (t.filterMap id) (r.filterMap id) (maskOf t r)
  | [], [], _, _ => by simp [IsMask, maskOf, readMask]
  | a :: t, b :: r, h, hb => by
    have hb' : bad t r = 0 := by
      revert hb
      rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [bad]
    obtain ⟨h1, h2⟩ := maskOf_spec t r (by simpa using h) hb'
    simp only [IsMask, maskOf, readMask] at h1 h2 ⊢
    revert hb
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
      simp_all [bad]

theorem hamming_le : ∀ (t r r' : List (Option Bool)), t.length = r.length →
    t.length = r'.length → bad t r = 0 → bad t r' = 0 →
    hamming (maskOf t r) (maskOf t r') ≤ diffCount r r'
  | [], [], [], _, _, _, _ => by simp [hamming, maskOf, diffCount]
  | a :: t, b :: r, c :: r', h, h', hb, hb' => by
    have hb1 : bad t r = 0 := by
      revert hb
      rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [bad]
    have hb2 : bad t r' = 0 := by
      revert hb'
      rcases a with _ | _ | _ <;> rcases c with _ | _ | _ <;> simp [bad]
    have ih := hamming_le t r r' (by simpa using h) (by simpa using h') hb1 hb2
    simp only [hamming, maskOf, diffCount] at ih ⊢
    revert hb hb'
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases c with _ | _ | _ <;>
      simp [bad] <;> omega

theorem pairCost_le (t : List (Option Bool)) : ∀ rs : List (List (Option Bool)),
    (∀ r ∈ rs, t.length = r.length ∧ bad t r = 0) → pairCost (rs.map (maskOf t)) ≤ spCost rs
  | [], _ => by simp [pairCost, spCost]
  | r :: rs, h => by
    have ih := pairCost_le t rs fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, pairCost, spCost, List.map_map]
    refine Nat.add_le_add (List.sum_le_sum fun q hq => ?_) ih
    obtain ⟨h1, h2⟩ := h r List.mem_cons_self
    obtain ⟨h3, h4⟩ := h q (List.mem_cons_of_mem _ hq)
    exact hamming_le t r q h1 h3 h2 h4

/-- The row of an alignment column-indexed by `T` that shows the letters of the mask `m`. -/
def rowOf (T m : List Bool) : List (Option Bool) :=
  (T.zip m).map fun p => if p.2 then some p.1 else none

theorem rowOf_filterMap (T m : List Bool) : (rowOf T m).filterMap id = readMask T m := by
  simp only [rowOf, readMask, List.filterMap_map]
  rfl

theorem diffCount_rowOf_some : ∀ (T m : List Bool), m.length = T.length →
    diffCount (T.map some) (rowOf T m) + (readMask T m).length = T.length
  | [], [], _ => by simp [diffCount, rowOf, readMask]
  | a :: T, b :: m, h => by
    have ih := diffCount_rowOf_some T m (by simpa using h)
    simp only [diffCount, rowOf, readMask] at ih ⊢
    cases b <;> simp at ih ⊢ <;> omega

theorem diffCount_rowOf : ∀ (T m m' : List Bool), m.length = T.length → m'.length = T.length →
    diffCount (rowOf T m) (rowOf T m') = hamming m m'
  | [], [], [], _, _ => by simp [diffCount, rowOf, hamming]
  | a :: T, b :: m, c :: m', h, h' => by
    have ih := diffCount_rowOf T m m' (by simpa using h) (by simpa using h')
    simp only [diffCount, rowOf, hamming] at ih ⊢
    cases b <;> cases c <;> simp at ih ⊢ <;> omega

theorem diffCount_self (r : List (Option Bool)) : diffCount r r = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih => simpa [diffCount, List.filter_cons] using ih

theorem spCost_replicate (N : ℕ) (u : List (Option Bool)) : spCost (List.replicate N u) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [List.replicate_succ, spCost, ih, diffCount_self]

theorem spCost_rowOf (T : List Bool) : ∀ ms : List (List Bool), (∀ m ∈ ms, m.length = T.length) →
    spCost (ms.map (rowOf T)) = pairCost ms
  | [], _ => rfl
  | m :: ms, h => by
    simp only [List.map_cons, spCost, pairCost, List.map_map]
    rw [spCost_rowOf T ms fun q hq => h q (List.mem_cons_of_mem _ hq)]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    exact diffCount_rowOf T m q (h m List.mem_cons_self) (h q (List.mem_cons_of_mem _ hq))

theorem cross_rowOf (T : List Bool) : ∀ (xs ms : List (List Bool)),
    List.Forall₂ (fun x m => IsMask T x m) xs ms →
    ((ms.map (rowOf T)).map (diffCount (T.map some))).sum = deficit T xs
  | _, _, .nil => rfl
  | x :: xs, m :: ms, .cons hx h => by
    have := diffCount_rowOf_some T m hx.1
    rw [hx.2] at this
    simp only [List.map_cons, List.sum_cons, deficit] at *
    rw [cross_rowOf T xs ms h]
    simp only [deficit]
    omega

theorem mask_length {T : List Bool} : ∀ {xs ms : List (List Bool)},
    List.Forall₂ (fun x m => IsMask T x m) xs ms → ∀ m ∈ ms, m.length = T.length
  | _, _, .nil => by simp
  | _, _, .cons hx h => by
    intro m hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    exacts [hx.1, mask_length h m hm]

/-- **Completeness of the template.** Masks of total pair cost at most `B` give an alignment of
`N` copies of `T` and the strings `xs` of SP-score at most `N * deficit T xs + B`. -/
theorem feasible_of_masks (T : List Bool) (N : ℕ) (hN : 0 < N) (xs ms : List (List Bool))
    (hm : List.Forall₂ (fun x m => IsMask T x m) xs ms) (B : ℕ) (hB : pairCost ms ≤ B) :
    MultipleSequenceAlignmentSPScoreFeasible
      (List.replicate N T ++ xs, N * deficit T xs + B) := by
  set L := List.replicate N T ++ xs with hL
  set R : List (List (Option Bool)) := List.replicate N (T.map some) ++ ms.map (rowOf T)
    with hR
  have hmlen : ∀ m ∈ ms, m.length = T.length := mask_length hm
  have hRL : R.length = L.length := by simp [R, L, hm.length_eq]
  have hRrow : ∀ r ∈ R, r.length = T.length := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · rw [List.eq_of_mem_replicate h, List.length_map]
    · obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp h
      simp [rowOf, hmlen m hmem]
  let row (j : Fin L.length) : List (Option Bool) := R[j.val]'(by rw [hRL]; exact j.isLt)
  have hrowlen (j : Fin L.length) : (row j).length = T.length :=
    hRrow _ (List.getElem_mem _)
  let A : MSAlignment L.length Bool :=
    List.ofFn fun p : Fin T.length => fun j => (row j)[p.val]'(by rw [hrowlen j]; exact p.isLt)
  have hArow (j : Fin L.length) : A.map (· j) = row j := by
    apply List.ext_getElem (by simp [A, hrowlen])
    intro q h1 h2
    simp [A]
  have hofFn : List.ofFn (fun j => A.map (· j)) = R := by
    apply List.ext_getElem (by simp [hRL])
    intro q h1 h2
    simp [hArow, row]
  have hNL : 0 < L.length := by simp [L]; omega
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
    refine ⟨⟨0, hNL⟩, ?_⟩
    have h0 : row ⟨0, hNL⟩ = T.map some := by
      simp [row, R, List.getElem_append_left (show 0 < (List.replicate N (T.map some)).length
        by simpa using hN)]
    simp [h0]
  · intro j
    rw [hArow]
    simp only [row, R, L]
    by_cases hj : j.val < N
    · rw [List.getElem_append_left (by simpa using hj)]
      simp [List.getElem_append_left (show j.val < (List.replicate N T).length by simpa using hj),
        List.filterMap_map]
    · have hj' : N ≤ j.val := Nat.le_of_not_lt hj
      rw [List.getElem_append_right (by simpa using hj')]
      simp only [List.length_replicate, List.getElem_map, rowOf_filterMap]
      simp only [List.get_eq_getElem, List.getElem_append_right
        (show (List.replicate N T).length ≤ j.val by simpa using hj'), List.length_replicate]
      exact (hm.get _ _).2
  · have hsc : msaScore unitScore 1 A = spCost R := by rw [msaScore_eq_spCost, hofFn]
    have hcr : ((ms.map (rowOf T)).map (diffCount (T.map some))).sum = deficit T xs :=
      cross_rowOf T xs ms hm
    have hR' : spCost R = N * deficit T xs + pairCost ms := by
      rw [hR, spCost_append, spCost_replicate, spCost_rowOf T ms hmlen, List.map_replicate,
        List.sum_replicate, hcr, smul_eq_mul]
      omega
    rw [hsc, hR']
    push_cast
    omega

/-- **Soundness of the template.** If `N` copies of `T` and the strings `xs` have an alignment
of SP-score at most `N * deficit T xs + B` with `B < N`, then the strings have masks of `T` of
total pair cost at most `B`. -/
theorem masks_of_feasible (T : List Bool) (N : ℕ) (xs : List (List Bool)) (B : ℕ) (hB : B < N)
    (h : MultipleSequenceAlignmentSPScoreFeasible
      (List.replicate N T ++ xs, N * deficit T xs + B)) :
    ∃ ms, List.Forall₂ (fun x m => IsMask T x m) xs ms ∧ pairCost ms ≤ B := by
  obtain ⟨A, hA, hs⟩ := h
  have hrows : (List.ofFn fun j => A.map (· j)).map (·.filterMap id) =
      List.replicate N T ++ xs := by
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get (List.replicate N T ++ xs)]
    congr 1
    funext j
    exact hA.2 j
  have hlen : ∀ r ∈ List.ofFn (fun j => A.map (· j)), r.length = A.length := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    simp
  have hscore : spCost (List.ofFn fun j => A.map (· j)) ≤ N * deficit T xs + B := by
    have h1 := msaScore_eq_spCost A
    have h2 : msaScore unitScore 1 A ≤ ((N * deficit T xs + B : ℕ) : ℤ) := hs
    rw [h1] at h2
    exact_mod_cast h2
  generalize List.ofFn (fun j => A.map (· j)) = rows at hrows hlen hscore
  have hNlen : N ≤ rows.length := by
    have := congrArg List.length hrows
    simp only [List.length_map, List.length_append, List.length_replicate] at this
    omega
  set ts := rows.take N with hts
  set rs := rows.drop N with hrs
  have htsT : ∀ t ∈ ts, t.filterMap id = T := by
    intro t ht
    have : t.filterMap id ∈ ts.map (·.filterMap id) := List.mem_map_of_mem ht
    rw [hts, List.map_take, hrows, List.take_append_of_le_length (by simp),
      List.take_replicate] at this
    exact List.eq_of_mem_replicate this
  have hrsx : rs.map (·.filterMap id) = xs := by
    rw [hrs, List.map_drop, hrows, List.drop_append_of_le_length (by simp)]
    simp
  have hsplit := spCost_append ts rs
  rw [List.take_append_drop] at hsplit
  have hdef : deficit T xs = (rs.map fun r => T.length - (r.filterMap id).length).sum := by
    rw [deficit, ← hrsx, List.map_map]
    rfl
  have hcross (t : List (Option Bool)) (ht : t ∈ ts) :
      deficit T xs + (rs.map (bad t)).sum ≤ (rs.map (diffCount t)).sum := by
    rw [hdef, ← List.sum_map_add]
    refine List.sum_le_sum fun r hr => ?_
    have h1 := template_le t r (by
      rw [hlen t (List.mem_of_mem_take ht), hlen r (List.mem_of_mem_drop hr)])
    rw [htsT t ht] at h1
    have h2 := bad_le_diffCount t r
    change T.length - (r.filterMap id).length + bad t r ≤ diffCount t r
    omega
  have hcross' : N * deficit T xs + (ts.map fun t => (rs.map (bad t)).sum).sum ≤
      (ts.map fun r => (rs.map (diffCount r)).sum).sum := by
    have hl : ts.length = N := by simp [ts, hNlen]
    have := List.sum_le_sum (l := ts) fun t ht => hcross t ht
    rw [List.sum_map_add] at this
    simpa [hl] using this
  rw [hsplit] at hscore
  have hsum : (ts.map fun t => (rs.map (bad t)).sum).sum + spCost rs ≤ B := by omega
  have hbad : ∃ t ∈ ts, (rs.map (bad t)).sum = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ts.length ≤ (ts.map fun t => (rs.map (bad t)).sum).sum := by
      simpa using List.length_le_sum_of_one_le (ts.map fun t => (rs.map (bad t)).sum)
        (by simpa [Nat.one_le_iff_ne_zero] using hcon)
    have hl : ts.length = N := by simp [ts, hNlen]
    omega
  obtain ⟨t, ht, ht0⟩ := hbad
  have hrs0 : ∀ r ∈ rs, t.length = r.length ∧ bad t r = 0 := by
    intro r hr
    refine ⟨by rw [hlen t (List.mem_of_mem_take ht), hlen r (List.mem_of_mem_drop hr)], ?_⟩
    exact List.sum_eq_zero_iff.mp ht0 _ (List.mem_map_of_mem hr)
  refine ⟨rs.map (maskOf t), ?_, ?_⟩
  · rw [← hrsx, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun r hr => ?_
    have := maskOf_spec t r (hrs0 r hr).1 (hrs0 r hr).2
    rwa [htsT t ht] at this
  · have := pairCost_le t rs hrs0
    omega

/-! ### Balanced common supersequences -/

private def marked (k : ℕ) (x : Word) : Word :=
  x ++ (replicate (k + 1) false ++ (replicate (k + 1) true ++ x.map not))

private def Balanced (xs : List Word) (p : ℕ) : Prop :=
  ∃ w : Word, w.count false = p ∧ w.count true = p ∧ ∀ x ∈ xs, x.Sublist w

private theorem count_both (x : Word) : x.count false + x.count true = x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp <;> omega

private theorem marked_count (k : ℕ) (x : Word) (b : Bool) :
    (marked k x).count b = k + 1 + x.length := by
  have hn := x.count_map_of_injective not (by decide) (!b)
  simp only [Bool.not_not] at hn
  have := count_both x
  cases b <;> simp [marked, hn, List.count_replicate] <;> omega

private theorem enclosed (k : ℕ) (a b c : Word) (ha : k ≤ a.length) (hc : k ≤ c.length) :
    b.Sublist (((a ++ b ++ c).take ((a ++ b ++ c).length - k)).drop k) := by
  rw [List.take_append, List.take_of_length_le (by simp only [List.length_append]; omega),
    List.append_assoc, List.drop_append_of_le_length ha]
  exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)

private theorem split_marked {k : ℕ} {w x : Word} (h : (marked k x).Sublist w) :
    ∃ a b c d : Word, w = a ++ (b ++ (c ++ d)) ∧ x.Sublist a ∧ k + 1 ≤ b.count false ∧
      k + 1 ≤ c.count true ∧ (x.map not).Sublist d := by
  obtain ⟨a, r, rfl, ha, hr⟩ := List.append_sublist_iff.mp h
  obtain ⟨b, r, rfl, hb, hr⟩ := List.append_sublist_iff.mp hr
  obtain ⟨c, d, rfl, hc, hd⟩ := List.append_sublist_iff.mp hr
  exact ⟨a, b, c, d, rfl, ha, List.replicate_sublist_iff.mp hb,
    List.replicate_sublist_iff.mp hc, hd⟩

private theorem balanced_iff (xs : List Word) (k : ℕ) :
    ShortestCommonSupersequenceFeasible (xs, k) ↔
      Balanced (xs.map (marked k)) (k + 1 + k) := by
  constructor
  · rintro ⟨w, hw, hs⟩
    change w.length ≤ k at hw
    let v := w ++ replicate (k - w.length) false
    have hv : v.length = k := by simp [v, Nat.add_sub_of_le hw]
    refine ⟨marked k v, by rw [marked_count, hv], by rw [marked_count, hv], ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have h : x.Sublist v := List.sublist_append_of_sublist_left (hs x hx)
    exact h.append ((List.Sublist.refl _).append ((List.Sublist.refl _).append (h.map not)))
  · rintro ⟨w, hz, ho, hs⟩
    have hw := count_both w
    have h (x) (hx : x ∈ xs) := split_marked (hs _ (List.mem_map_of_mem hx))
    by_cases hp : ∀ x ∈ xs, x.Sublist (w.take k)
    · exact ⟨w.take k, List.length_take_le _ _, hp⟩
    push Not at hp
    obtain ⟨x, hx, hx'⟩ := hp
    let mid := (w.take (w.length - (k + 1))).drop (k + 1)
    have hzero : k + 1 ≤ mid.count false := by
      obtain ⟨a, b, c, d, he, ha, hb, hc, -⟩ := h x hx
      have hal : k + 1 ≤ a.length := by
        by_contra! hlt
        apply hx'
        rw [he, List.take_append, List.take_of_length_le (by omega)]
        exact List.sublist_append_of_sublist_left ha
      have hcl : k + 1 ≤ (c ++ d).length := by
        have := hc.trans List.count_le_length
        rw [List.length_append]; omega
      unfold mid
      rw [he, ← List.append_assoc a b]
      exact hb.trans ((enclosed _ _ _ _ hal hcl).count_le _)
    refine ⟨(w.drop (w.length - k)).map not, by simp; omega, ?_⟩
    intro y hy
    obtain ⟨a, b, c, d, he, -, hb, hc, hd⟩ := h y hy
    by_cases hdl : d.length ≤ k
    · have hh : (y.map not).Sublist (w.drop (w.length - k)) := by
        rw [he, ← List.append_assoc b c, ← List.append_assoc a (b ++ c),
          List.drop_append_of_le_length (by simp only [List.length_append]; omega)]
        exact List.sublist_append_of_sublist_right hd
      simpa [Function.comp_def] using hh.map not
    · have hone : k + 1 ≤ mid.count true := by
        have hal : k + 1 ≤ (a ++ b).length := by
          have := hb.trans List.count_le_length
          rw [List.length_append]; omega
        unfold mid
        rw [he, ← List.append_assoc a b, ← List.append_assoc (a ++ b) c]
        exact hc.trans ((enclosed _ _ _ _ hal (by omega)).count_le _)
      have hlen : mid.length = 2 * k := by
        simp only [mid, List.length_drop, List.length_take]
        omega
      have := count_both mid
      omega

/-! ### Selecting the ones of a common supersequence -/

private def template (p : ℕ) : Word :=
  replicate p true ++ (replicate p (false :: replicate p true)).flatten

private def selected (T u : Word) : Word :=
  (T.zip u).filterMap fun b => if b.2 || !b.1 then some b.1 else none

private theorem template_zeros (p : ℕ) : (template p).count false = p := by
  simp [template, List.count_replicate, List.count_flatten]

private theorem template_fits (p : ℕ) (w : Word) (l : ℕ) (hl : l ≤ p) (ho : w.count true ≤ l) :
    w.Sublist (replicate l true ++
      (replicate (w.count false) (false :: replicate p true)).flatten) := by
  induction w generalizing l with
  | nil => simp
  | cons b w ih =>
    cases b with
    | false =>
      rw [List.count_cons_self, List.replicate_succ, List.flatten_cons, List.cons_append]
      apply List.sublist_append_of_sublist_right
      exact .cons_cons _ (ih p le_rfl (by simpa using ho.trans hl))
    | true =>
      rw [List.count_cons_self] at ho
      cases l with
      | zero => omega
      | succ l =>
        simp only [List.replicate_succ, List.cons_append, List.count_cons_of_ne (by decide :
          true ≠ false)]
        exact .cons_cons _ (ih l (by omega) (by omega))

private theorem selector_of_sublist {w T : Word} (h : w.Sublist T)
    (hz : w.count false = T.count false) :
    ∃ u, IsMask T (replicate (w.count true) true) u ∧ selected T u = w := by
  induction h with
  | slnil => exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
  | @cons w T b h ih =>
    have hle := h.count_le false
    cases b with
    | false => rw [List.count_cons_self] at hz; omega
    | true =>
      obtain ⟨u, ⟨hl, hu⟩, he⟩ := ih (by simpa using hz)
      refine ⟨false :: u, ⟨by simp [hl], ?_⟩, ?_⟩
      · simpa [readMask] using hu
      · simpa [selected] using he
  | @cons_cons w T b h ih =>
    have hz' : w.count false = T.count false := by cases b <;> simpa using hz
    obtain ⟨u, ⟨hl, hu⟩, he⟩ := ih hz'
    refine ⟨b :: u, ⟨by simp [hl], ?_⟩, ?_⟩
    · cases b <;> simpa [readMask, List.replicate_succ] using hu
    · cases b <;> simpa [selected] using he

private theorem select_word {w : Word} {p : ℕ} (hz : w.count false = p) (ho : w.count true = p) :
    ∃ u, IsMask (template p) (replicate p true) u ∧ selected (template p) u = w := by
  have h := template_fits p w p le_rfl ho.le
  rw [hz] at h
  have := selector_of_sublist (T := template p) h (hz.trans (template_zeros p).symm)
  rwa [ho] at this

private theorem selected_count (T u : Word) (hl : u.length = T.length) :
    (selected T u).count false = T.count false ∧
      (selected T u).count true = (readMask T u).count true := by
  induction T generalizing u with
  | nil => simp [selected, readMask]
  | cons b T ih =>
    cases u with
    | nil => simp at hl
    | cons c u =>
      have := ih u (by simpa using hl)
      cases b <;> cases c <;> simpa [selected, readMask] using this

private theorem selected_counts {p : ℕ} {u : Word}
    (hu : IsMask (template p) (replicate p true) u) :
    (selected (template p) u).count false = p ∧ (selected (template p) u).count true = p := by
  simpa only [template_zeros, hu.2, List.count_replicate_self] using selected_count _ _ hu.1

private theorem cost_bound (T u m : Word) (hu : u.length = T.length) (hm : m.length = T.length)
    (hz : (readMask T u).count false = 0) :
    (readMask T u).count true + (readMask T m).count false ≤
        hamming u m + (readMask T m).count true ∧
      ((readMask T u).count true + (readMask T m).count false =
        hamming u m + (readMask T m).count true → (readMask T m).Sublist (selected T u)) := by
  induction T generalizing u m with
  | nil => simp [readMask]
  | cons b T ih =>
    cases u with
    | nil => simp at hu
    | cons c u =>
      cases m with
      | nil => simp at hm
      | cons d m =>
        have hz' : (readMask T u).count false = 0 := by
          revert hz; cases b <;> cases c <;> simp [readMask]
        obtain ⟨hle, he⟩ := ih u m (by simpa using hu) (by simpa using hm) hz'
        simp only [readMask, hamming, selected] at hle he
        cases b <;> cases c <;> cases d <;>
          simp only [readMask, hamming, selected, List.zip_cons_cons, List.filterMap_cons,
            List.filter_cons, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.or_true,
            Bool.or_false, bne_self_eq_false, show (false != true) = true from rfl,
            show (true != false) = true from rfl,
            ↓reduceIte, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
            List.count_cons_of_ne (by decide : true ≠ false), List.length_cons,
            List.cons_sublist_cons] at hz ⊢
        all_goals constructor
        all_goals
          first
          | omega
          | intro h; exact he (by omega)
          | intro h; exact .cons _ (he (by omega))

private theorem selection_cost {p : ℕ} {T u x m : Word} (hu : IsMask T (replicate p true) u)
    (hx : x.count false = x.count true) (hm : IsMask T x m) :
    p ≤ hamming u m ∧ (hamming u m = p → x.Sublist (selected T u)) := by
  have h := cost_bound T u m hu.1 hm.1 (by rw [hu.2]; simp [List.count_replicate])
  rw [hu.2, hm.2, hx, List.count_replicate_self] at h
  exact ⟨by omega, fun he => h.2 (by omega)⟩

private theorem lift_mask (T u x : Word) (hu : u.length = T.length)
    (hz : (readMask T u).count false = 0) (h : x.Sublist (selected T u)) :
    ∃ m, IsMask T x m ∧ (readMask T u).count true + x.count false = hamming u m + x.count true := by
  induction T generalizing u x with
  | nil =>
    have hx : x = [] := by simpa [selected] using h
    subst x
    exact ⟨[], ⟨rfl, rfl⟩, by simp [readMask, hamming]⟩
  | cons b T ih =>
    cases u with
    | nil => simp at hu
    | cons c u =>
      have hz' : (readMask T u).count false = 0 := by
        revert hz; cases b <;> cases c <;> simp [readMask]
      have ih' := ih u (hu := by simpa using hu) (hz := hz')
      have skip (hs : x.Sublist (selected T u)) :
          ∃ m, IsMask (b :: T) x m ∧ (readMask (b :: T) (c :: u)).count true + x.count false =
            hamming (c :: u) m + x.count true := by
        obtain ⟨m, ⟨hl, hm⟩, he⟩ := ih' x hs
        refine ⟨false :: m, ⟨by simp [hl], by simpa [readMask] using hm⟩, ?_⟩
        cases b <;> cases c <;> simp [readMask, hamming] at hz he ⊢ <;> omega
      have hsel : selected (b :: T) (c :: u) =
          if (c || !b) then b :: selected T u else selected T u := by
        cases b <;> cases c <;> rfl
      rw [hsel] at h
      split at h
      · rcases List.sublist_cons_iff.mp h with hs | ⟨y, rfl, hy⟩
        · exact skip hs
        obtain ⟨m, ⟨hl, hm⟩, he⟩ := ih' y hy
        refine ⟨true :: m, ⟨by simp [hl], by simpa [readMask] using hm⟩, ?_⟩
        rename_i hbc
        cases b <;> cases c <;> simp [readMask, hamming] at hz he hbc ⊢ <;> omega
      · exact skip h

private theorem mask_of_selected {p : ℕ} {T u x : Word} (hu : IsMask T (replicate p true) u)
    (hx : x.count false = x.count true) (h : x.Sublist (selected T u)) :
    ∃ m, IsMask T x m ∧ hamming u m = p := by
  obtain ⟨m, hm, he⟩ := lift_mask T u x hu.1 (by rw [hu.2]; simp [List.count_replicate]) h
  rw [hu.2, List.count_replicate_self, hx] at he
  exact ⟨m, hm, by omega⟩

/-! ### A repeated selector -/

private def slack (p : ℕ) (xs : List Word) := xs.length * xs.length * (template p).length

private def pickRows (p : ℕ) (xs : List Word) :=
  replicate (slack p xs + 1) (replicate p true) ++ xs

private def budget (p : ℕ) (xs : List Word) :=
  (slack p xs + 1) * (xs.length * p) + slack p xs

private theorem pairCost_bound (T : Word) (ms : List Word) (h : ∀ m ∈ ms, m.length = T.length) :
    pairCost ms ≤ ms.length * ms.length * T.length := by
  induction ms with
  | nil => simp [pairCost]
  | cons m ms ih =>
    have hi := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hs := List.sum_le_length_nsmul (ms.map (hamming m)) T.length (by
      intro n hn
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hn
      unfold hamming
      apply le_trans (List.length_filter_le _ _)
      rw [List.length_zip, h m List.mem_cons_self]
      exact min_le_left _ _)
    rw [List.length_map, smul_eq_mul] at hs
    rw [pairCost, List.length_cons, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.add_mul]
    omega

private theorem embed_rows {p : ℕ} {T u : Word} (hu : IsMask T (replicate p true) u)
    (xs : List Word) (hx : ∀ x ∈ xs, x.count false = x.count true)
    (hs : ∀ x ∈ xs, x.Sublist (selected T u)) :
    ∃ ms, List.Forall₂ (IsMask T) xs ms ∧ (ms.map (hamming u)).sum = xs.length * p := by
  induction xs with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hx hs
    obtain ⟨m, hm, hc⟩ := mask_of_selected hu hx.1 hs.1
    obtain ⟨ms, hms, he⟩ := ih hx.2 hs.2
    exact ⟨m :: ms, .cons hm hms, by simp [hc, he, Nat.succ_mul, Nat.add_comm]⟩

private theorem prepend_selector {p : ℕ} {T u : Word} (hu : IsMask T (replicate p true) u)
    {xs ms : List Word} (hm : List.Forall₂ (IsMask T) xs ms) (n : ℕ) :
    List.Forall₂ (IsMask T) (replicate n (replicate p true) ++ xs) (replicate n u ++ ms) ∧
      pairCost (replicate n u ++ ms) = n * (ms.map (hamming u)).sum + pairCost ms := by
  have hself : hamming u u = 0 := by
    rw [← diffCount_rowOf _ _ _ hu.1 hu.1, diffCount_self]
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    refine ⟨.cons hu ih.1, ?_⟩
    rw [pairCost, ih.2, List.map_append, List.map_replicate, List.sum_append, hself,
      List.sum_replicate, smul_eq_mul, Nat.succ_mul]
    omega

private theorem selector_bound {p : ℕ} {T u : Word} (hu : IsMask T (replicate p true) u)
    {xs ms : List Word} (hx : ∀ x ∈ xs, x.count false = x.count true)
    (hm : List.Forall₂ (IsMask T) xs ms) :
    xs.length * p ≤ (ms.map (hamming u)).sum ∧
      ((ms.map (hamming u)).sum = xs.length * p → ∀ x ∈ xs, x.Sublist (selected T u)) := by
  induction hm with
  | nil => simp
  | cons h hms ih =>
    simp only [List.forall_mem_cons] at hx ⊢
    obtain ⟨hb, he⟩ := selection_cost hu hx.1 h
    obtain ⟨hl, hs⟩ := ih hx.2
    rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    exact ⟨by omega, fun h => ⟨he (by omega), hs (by omega)⟩⟩

private theorem selector_penalty {p : ℕ} {xs : List Word}
    (hx : ∀ x ∈ xs, x.count false = x.count true) (hno : ¬ Balanced xs p)
    (n : ℕ) {ms : List Word}
    (hm : List.Forall₂ (IsMask (template p)) (replicate n (replicate p true) ++ xs) ms) :
    n * (xs.length * p + 1) ≤ pairCost ms := by
  have cross {u : Word} (hu : IsMask (template p) (replicate p true) u) (r : ℕ)
      {qs : List Word} (hq : List.Forall₂ (IsMask (template p))
        (replicate r (replicate p true) ++ xs) qs) :
      xs.length * p + 1 ≤ (qs.map (hamming u)).sum := by
    induction r generalizing qs with
    | zero =>
      rw [List.replicate_zero, List.nil_append] at hq
      obtain ⟨hl, he⟩ := selector_bound hu hx hq
      obtain ⟨hz, ho⟩ := selected_counts hu
      by_contra! hlt
      exact hno ⟨_, hz, ho, he (by omega)⟩
    | succ r ih =>
      rw [List.replicate_succ, List.cons_append] at hq
      cases hq with
      | cons _ ht => exact (ih ht).trans (Nat.le_add_left _ _)
  induction n generalizing ms with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append] at hm
    cases hm with
    | cons hu ht =>
      rw [pairCost, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (cross hu n ht) (ih ht)

private theorem inner_iff (p : ℕ) (xs : List Word)
    (hx : ∀ x ∈ xs, x.count false = x.count true) :
    Balanced xs p ↔ ∃ ms, List.Forall₂ (IsMask (template p)) (pickRows p xs) ms ∧
      pairCost ms ≤ budget p xs := by
  constructor
  · rintro ⟨w, hz, ho, hs⟩
    obtain ⟨u, hu, rfl⟩ := select_word hz ho
    obtain ⟨ms, hm, he⟩ := embed_rows hu xs hx hs
    obtain ⟨h, hc⟩ := prepend_selector hu hm (slack p xs + 1)
    refine ⟨_, h, ?_⟩
    rw [hc, he, budget]
    have hle := pairCost_bound _ _ (mask_length hm)
    rw [← hm.length_eq] at hle
    exact Nat.add_le_add_left hle _
  · rintro ⟨ms, hm, hc⟩
    by_contra hno
    have hle := selector_penalty hx hno _ hm
    rw [Nat.mul_add, Nat.mul_one] at hle
    unfold budget at hc
    omega

/-! ### The alignment instance -/

private def frame (p : ℕ) (xs : List Word) : MultipleSequenceAlignmentSPScoreInstance :=
  (replicate (budget p xs + 1) (template p) ++ pickRows p xs,
    (budget p xs + 1) * deficit (template p) (pickRows p xs) + budget p xs)

private theorem frame_iff (p : ℕ) (xs : List Word)
    (hx : ∀ x ∈ xs, x.count false = x.count true) :
    Balanced xs p ↔ MultipleSequenceAlignmentSPScoreFeasible (frame p xs) := by
  rw [inner_iff p xs hx]
  constructor
  · rintro ⟨ms, hm, hc⟩
    exact feasible_of_masks _ _ (Nat.succ_pos _) _ ms hm _ hc
  · exact masks_of_feasible _ _ _ _ (Nat.lt_succ_self _)

private abbrev Input := ShortestCommonSupersequenceInstance

private def cap (i : Input) := min i.2 i.1.flatten.length

private def instanceOf (i : Input) : MultipleSequenceAlignmentSPScoreInstance :=
  frame (cap i + 1 + cap i) (i.1.map (marked (cap i)))

private theorem instanceOf_correct (i : Input) :
    ShortestCommonSupersequenceFeasible i ↔
      MultipleSequenceAlignmentSPScoreFeasible (instanceOf i) := by
  have hc : ShortestCommonSupersequenceFeasible i ↔
      ShortestCommonSupersequenceFeasible (i.1, cap i) := by
    constructor
    · rintro ⟨w, hw, hs⟩
      by_cases h : i.2 ≤ i.1.flatten.length
      · exact ⟨w, le_min hw (hw.trans h), hs⟩
      · exact ⟨i.1.flatten, le_min (le_of_not_ge h) le_rfl,
          fun _ h => List.sublist_flatten_of_mem h⟩
    · rintro ⟨w, hw, hs⟩
      exact ⟨w, le_trans hw (min_le_left _ _), hs⟩
  rw [hc, balanced_iff]
  apply frame_iff
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  rw [marked_count, marked_count]

private def reduction (x : Word) :=
  (bitDecode (α := Input) x).elim [] (fun i => bitEncode (instanceOf i))

private theorem reduction_correct (x : Word) :
    shortestCommonSupersequenceDec x = multipleSequenceAlignmentSPScoreDec (reduction x) := by
  unfold reduction shortestCommonSupersequenceDec multipleSequenceAlignmentSPScoreDec
  cases bitDecode (α := Input) x with
  | none => rfl
  | some i =>
    rw [Bool.eq_iff_iff]
    simp only [Option.elim_some, bitDecode_bitEncode, decide_eq_true_eq]
    exact (instanceOf_correct i).trans ⟨fun h => ⟨trivial, h⟩, And.right⟩

/-! ### Polynomial time -/

open MetaMathlibExt

private def Unary {α : Type} [BitstringEncoding α] (n : α → ℕ) : Prop :=
  PolyRaw (fun a => replicate (n a) true)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem Unary.length {f : α → List β} (hf : PolyRaw f) :
    Unary (fun a => (f a).length) :=
  (hf.listMap (f := fun _ _ => true) (PolyRaw.const true)).congr fun _ => List.map_const'

private theorem Unary.binary {f : α → ℕ} (hf : Unary f) : PolyRaw f := by
  unfold Unary at hf
  exact (hf.comp PolyRaw.length).congr fun _ => List.length_replicate

private theorem Unary.copies {n : α → ℕ} {f : α → β} (hn : Unary n) (hf : PolyRaw f) :
    PolyRaw (fun a => replicate (n a) (f a)) := by
  unfold Unary at hn
  refine (hn.listMap (f := fun a _ => f a) (PolyRaw.fst.comp hf)).congr fun a => ?_
  rw [List.map_const', List.length_replicate]

private theorem Unary.add {n m : α → ℕ} (hn : Unary n) (hm : Unary m) :
    Unary (fun a => n a + m a) := by
  unfold Unary at *
  exact (hn.append hm).congr fun a => (List.replicate_add _ _ _).symm

private theorem Unary.mul {n m : α → ℕ} (hn : Unary n) (hm : Unary m) :
    Unary (fun a => n a * m a) := by
  unfold Unary at hm
  have h := Unary.length ((hn.copies hm).comp PolyRaw.flatten)
  simpa only [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_replicate,
    smul_eq_mul] using h

private theorem unaryCap : Unary cap := by
  let f := fun p : Word × ℕ => min p.2 p.1.length
  have hl : PolyRaw (fun p : Word × ℕ => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hn : PolyRaw (fun p : Word × ℕ => p.2) := PolyRaw.snd
  have hf : PolyRaw f := by
    refine (((hn.pair hl).comp PolyRaw.natLt).ite hn hl).congr fun p => ?_
    simp only [decide_eq_true_eq, f]
    split <;> omega
  have hr := hf.range Polynomial.X (fun p => by
    rw [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list p.1
    unfold f
    omega)
  have hs : PolyRaw (fun i : Input => (i.1.flatten, i.2)) :=
    (PolyRaw.fst.comp PolyRaw.flatten).pair PolyRaw.snd
  change Unary (fun a : Input => f (a.1.flatten, a.2))
  simpa only [List.length_range] using Unary.length (hs.comp hr)

private theorem polyMarked : PolyRaw (fun i : Input => i.1.map (marked (cap i))) := by
  have hk : Unary (fun i : Input => cap i + 1) := unaryCap.add (PolyRaw.const _)
  have hnot : PolyRaw (fun x : Word => x.map not) :=
    PolyRaw.id.listMap (f := fun _ b => !b)
      ((PolyRaw.snd.ite (PolyRaw.const false) (PolyRaw.const true)).congr
        fun p => by cases p.2 <;> rfl)
  apply PolyRaw.listMap (f := fun i => marked (cap i)) (PolyRaw.fst (α := List Word) (β := ℕ))
  exact PolyRaw.snd.append ((PolyRaw.fst.comp (hk.copies (PolyRaw.const false))).append
    ((PolyRaw.fst.comp (hk.copies (PolyRaw.const true))).append (PolyRaw.snd.comp hnot)))

private theorem deficit_eq (T : Word) (xs : List Word) :
    deficit T xs = xs.length * T.length - (xs.map (T.zip ·)).flatten.length := by
  suffices h : deficit T xs + (xs.map (T.zip ·)).flatten.length = xs.length * T.length by omega
  induction xs with
  | nil => simp [deficit]
  | cons x xs ih =>
    simp only [deficit, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      List.length_zip, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

private theorem polyDeficit {t : α → Word} {xs : α → List Word} (ht : PolyRaw t)
    (hx : PolyRaw xs) : PolyRaw (fun a => deficit (t a) (xs a)) := by
  have htotal : PolyRaw (fun a => (xs a).length * (t a).length) :=
    ((hx.comp PolyRaw.length).pair (ht.comp PolyRaw.length)).comp BinaryNatArith.natMul_raw
  have hzip := hx.listMap (f := fun a x => (t a).zip x)
    (((PolyRaw.fst.comp ht).pair PolyRaw.snd).comp PolyRaw.zip)
  simp_rw [deficit_eq]
  exact (htotal.pair ((hzip.comp PolyRaw.flatten).comp PolyRaw.length)).comp
    BinaryNatArith.natSub_raw

private theorem polyFrame {p : α → ℕ} {xs : α → List Word} (hp : Unary p) (hx : PolyRaw xs) :
    PolyRaw (fun a => frame (p a) (xs a)) := by
  have hu := hp.copies (PolyRaw.const true)
  have ht : PolyRaw (fun a => template (p a)) :=
    hu.append ((hp.copies ((PolyRaw.const false).cons hu)).comp PolyRaw.flatten)
  have hl := Unary.length hx
  have one : Unary (fun _ : α => 1) := PolyRaw.const _
  have hs : Unary (fun a => slack (p a) (xs a)) := (hl.mul hl).mul (Unary.length ht)
  have hr : PolyRaw (fun a => pickRows (p a) (xs a)) :=
    ((hs.add one).copies hu).append hx
  have hb : Unary (fun a => budget (p a) (xs a)) := ((hs.add one).mul (hl.mul hp)).add hs
  have hn := hb.add one
  have hm : PolyRaw (fun a => (budget (p a) (xs a) + 1) * deficit (template (p a))
      (pickRows (p a) (xs a))) :=
    (hn.binary.pair (polyDeficit ht hr)).comp BinaryNatArith.natMul_raw
  exact ((hn.copies ht).append hr).pair ((hm.pair hb.binary).comp BinaryNatArith.natAdd_raw)

private theorem polyInstance : PolyRaw instanceOf := by
  have one : Unary (fun _ : Input => 1) := PolyRaw.const _
  exact polyFrame ((unaryCap.add one).add unaryCap) polyMarked

open FrameLoop in
private theorem polyReduction : IsPolyTime reduction := by
  have enc : PolyRaw (bitEncode (α := MultipleSequenceAlignmentSPScoreInstance)) :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  exact PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat)
    (polyInstance.comp enc) []

/-- **SAT reduces to MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet).**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Elias (2006). -/
public theorem satDec_polyManyOneRed_multipleSequenceAlignmentSPScore :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipleSequenceAlignmentSPScoreDec := by
  exact Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_shortestCommonSupersequence
    ⟨reduction, polyReduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

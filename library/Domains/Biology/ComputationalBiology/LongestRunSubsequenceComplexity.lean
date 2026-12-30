/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.LongestRunSubsequence
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Computability.Partrec
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseSATInNP
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Complexity of the longest run subsequence problem

`lrsDec_npHard_and_fpt`: the decision problem `lrsDec` is NP-hard, and LRS is decided in
fixed-parameter time with the number of distinct symbols of the input string as parameter.

Source: S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The
longest run subsequence problem", 20th International Workshop on Algorithms in Bioinformatics
(WABI 2020), LIPIcs 172, 6:1–6:13, doi:10.4230/LIPIcs.WABI.2020.6, Theorem 1 and Section 4.3;
R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results",
32nd Annual Symposium on Combinatorial Pattern Matching (CPM 2021), LIPIcs 191, 14:1–14:15,
doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 1 and Section 2 (Parameterized
Complexity, and Observation 6 with its proof).
-/

namespace WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted

open Cslib.Bioinformatics.LongestRunSubsequence
open MetaMathlibExt
open MetaMathlibExt.BitstringEncoding (bitEncode delimit length_delimit)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open scoped List

/-! ### Fixed-parameter time -/

/-! ### Run strings built from blocks -/

-- The string with `c_i` copies of `o_i`, block after block, for as many blocks as both lists give.
private def word : List ℕ → List ℕ → List ℕ
  | a :: o, n :: c => List.replicate n a ++ word o c
  | _, _ => []

private theorem mem_of_mem_word {o c : List ℕ} {x : ℕ} (h : x ∈ word o c) : x ∈ o := by
  induction o generalizing c with
  | nil => cases c <;> simp [word] at h
  | cons a o ih =>
    cases c with
    | nil => simp [word] at h
    | cons n c =>
      simp only [word, List.mem_append, List.mem_replicate] at h
      rcases h with ⟨-, rfl⟩ | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem word_append_of_length_le {o e c : List ℕ} (h : c.length ≤ o.length) :
    word (o ++ e) c = word o c := by
  induction o generalizing c with
  | nil =>
    obtain rfl : c = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    cases e <;> rfl
  | cons a o ih =>
    cases c with
    | nil => rfl
    | cons n c => simp only [List.cons_append, word, ih (by simpa using h)]

private theorem isRunString_nil' : IsRunString ([] : List ℕ) :=
  (isRunString_iff_occurrencesContiguous []).mpr fun _ hl => absurd hl (Nat.not_lt_zero _)

private theorem isRunString_replicate_append {W : List ℕ} {a : ℕ} (n : ℕ) (hW : IsRunString W)
    (ha : a ∉ W) : IsRunString (List.replicate n a ++ W) := by
  rw [isRunString_iff_occurrencesContiguous] at hW ⊢
  intro l hl j hjl i hij hil
  simp only [List.length_append, List.length_replicate] at hl
  by_cases hi : i < n
  · have hia : (List.replicate n a ++ W)[i]? = some a := by
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    have hln : l < n := by
      by_contra hc
      rw [hia, List.getElem?_append_right (show (List.replicate n a).length ≤ l by simp; omega)]
        at hil
      exact ha (List.mem_of_getElem? hil.symm)
    rw [hia, List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_replicate]
    simp [show j < n by omega]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      at hil ⊢
    simp only [List.length_replicate] at hil ⊢
    exact hW (l - n) (by omega) (j - n) (by omega) (i - n) (by omega) hil

private theorem isRunString_word {o : List ℕ} (ho : o.Nodup) (c : List ℕ) :
    IsRunString (word o c) := by
  induction o generalizing c with
  | nil => cases c <;> exact isRunString_nil'
  | cons a o ih =>
    cases c with
    | nil => exact isRunString_nil'
    | cons n c =>
      rw [List.nodup_cons] at ho
      exact isRunString_replicate_append n (ih ho.2 c) fun h => ho.1 (mem_of_mem_word h)

private theorem isRunString_of_append {X V : List ℕ} (h : IsRunString (X ++ V)) :
    IsRunString V := by
  rw [isRunString_iff_occurrencesContiguous] at h ⊢
  intro l hl j hjl i hij hil
  have e (t : ℕ) : (X ++ V)[X.length + t]? = V[t]? := by
    rw [List.getElem?_append_right (by omega)]
    simp
  have := h (X.length + l) (by simp; omega) (X.length + j) (by omega) (X.length + i) (by omega)
    (by rw [e, e]; exact hil)
  rwa [e, e] at this

private theorem isRunString_reverse {W : List ℕ} (h : IsRunString W) : IsRunString W.reverse := by
  rw [isRunString_iff_occurrencesContiguous] at h ⊢
  intro l hl j hjl i hij hil
  simp only [List.length_reverse] at hl
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)] at hil ⊢
  have := h (W.length - 1 - i) (by omega) (W.length - 1 - j) (by omega) (W.length - 1 - l)
    (by omega) hil.symm
  rw [this]
  exact hil.symm

-- A run string starting with `a` is a block of `a` followed by a string without `a`.
private theorem exists_replicate_append {a : ℕ} : ∀ {W : List ℕ}, IsRunString (a :: W) →
    ∃ n V, 1 ≤ n ∧ a :: W = List.replicate n a ++ V ∧ a ∉ V
  | [], _ => ⟨1, [], le_rfl, rfl, List.not_mem_nil⟩
  | b :: W, h => by
    by_cases hb : b = a
    · subst hb
      obtain ⟨n, V, hn, he, hV⟩ := exists_replicate_append (isRunString_of_append (X := [b]) h)
      exact ⟨n + 1, V, by omega, by rw [he]; rfl, hV⟩
    · refine ⟨1, b :: W, le_rfl, rfl, ?_⟩
      intro ha
      rcases List.mem_cons.mp ha with h' | h'
      · exact hb h'.symm
      · obtain ⟨p, hp, hpa⟩ := List.getElem_of_mem h'
        rw [isRunString_iff_occurrencesContiguous] at h
        have := h (p + 2) (by simp; omega) 1 (by omega) 0 (by omega)
          (by simp [List.getElem?_eq_getElem hp, hpa])
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        exact hb this

private theorem dedup_replicate_append {a : ℕ} {V : List ℕ} (ha : a ∉ V) :
    ∀ n, 1 ≤ n → (List.replicate n a ++ V).dedup = a :: V.dedup
  | 1, _ => List.dedup_cons_of_notMem ha
  | n + 2, _ => by
    rw [List.replicate_succ, List.cons_append, List.dedup_cons_of_mem (by simp),
      dedup_replicate_append ha (n + 1) (by omega)]

-- Every run string is the word of its runs.
private theorem exists_word_of_isRunString : ∀ (W : List ℕ), IsRunString W →
    ∃ c : List ℕ, c.length = W.dedup.length ∧ W = word W.dedup c := by
  intro W
  induction hW : W.length using Nat.strong_induction_on generalizing W with
  | _ L ih =>
    intro h
    cases W with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons a W =>
      obtain ⟨n, V, hn, he, ha⟩ := exists_replicate_append h
      have hVr : IsRunString V := isRunString_of_append (he ▸ h)
      have hVl : V.length < L := by
        rw [← hW, he]
        simp
        omega
      obtain ⟨c, hc, hV⟩ := ih V.length hVl V rfl hVr
      refine ⟨n :: c, ?_, ?_⟩
      · rw [he, dedup_replicate_append ha n hn]
        simp [hc]
      · rw [he, dedup_replicate_append ha n hn, word, ← hV]

/-! ### The dynamic program for a fixed order of runs -/

-- One step on the symbol `s`: entry `i` is the best length of a word on the runs `π_i, π_{i+1}, …`.
private def stepR (s : ℕ) : List ℕ → List ℕ → List ℕ
  | a :: π, x :: u => max ((stepR s π u).headD 0) (x + if a = s then 1 else 0) :: stepR s π u
  | _, u => u

private def dpVec (π T : List ℕ) : List ℕ :=
  T.foldr (fun s u => stepR s π u) (List.replicate (π.length + 1) 0)

private def bestR (T π : List ℕ) : ℕ := (dpVec π T).headD 0

private theorem dpVec_cons_order (a : ℕ) (π : List ℕ) :
    ∀ T, dpVec (a :: π) T = bestR T (a :: π) :: dpVec π T
  | [] => rfl
  | s :: T => by
    have ih := dpVec_cons_order a π T
    change stepR s (a :: π) (dpVec (a :: π) T) = (stepR s (a :: π) (dpVec (a :: π) T)).headD 0 ::
      stepR s π (dpVec π T)
    rw [ih]
    rfl

private theorem bestR_nil_order (T : List ℕ) : bestR T [] = 0 := by
  have : ∀ T, dpVec [] T = [0] := by
    intro T
    induction T with
    | nil => rfl
    | cons s T ih =>
      change stepR s [] (dpVec [] T) = [0]
      rw [ih]
      rfl
  simp [bestR, this]

private theorem bestR_nil (π : List ℕ) : bestR [] π = 0 := by
  cases π <;> rfl

private theorem bestR_cons (s a : ℕ) (T π : List ℕ) :
    bestR (s :: T) (a :: π) =
      max (bestR (s :: T) π) (bestR T (a :: π) + if a = s then 1 else 0) := by
  change (stepR s (a :: π) (dpVec (a :: π) T)).headD 0 = _
  rw [dpVec_cons_order]
  rfl

private theorem word_succ (a : ℕ) (π c : List ℕ) :
    word (a :: π) ((c.headD 0 + 1) :: c.tail) = a :: word (a :: π) c := by
  cases c with
  | nil => simp [word]
  | cons n c => simp [word, List.replicate_succ]

-- Completeness: every word on the order `π` that is a subsequence of `T` is at most `bestR T π`.
private theorem length_word_le_bestR : ∀ (T π c : List ℕ), word π c <+ T →
    (word π c).length ≤ bestR T π := by
  intro T
  induction T with
  | nil =>
    intro π c h
    rw [List.sublist_nil.mp h]
    simp
  | cons s T ihT =>
    intro π
    induction π with
    | nil => intro c _; cases c <;> simp [word]
    | cons a π ihπ =>
      intro c h
      rw [bestR_cons]
      match c, h with
      | [], _ => simp [word]
      | 0 :: c, h =>
        have := ihπ c (by simpa [word] using h)
        simp only [word, List.replicate_zero, List.nil_append] at this ⊢
        omega
      | (n + 1) :: c, h =>
        have he : word (a :: π) ((n + 1) :: c) = a :: word (a :: π) (n :: c) := by
          simp [word, List.replicate_succ]
        rcases List.sublist_cons_iff.mp h with h' | ⟨r, hr, h'⟩
        · exact ((ihT (a :: π) _ h').trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
        · rw [he] at hr
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hr
          rw [he, List.length_cons]
          simp only [↓reduceIte]
          exact le_max_of_le_right (Nat.succ_le_succ (ihT (a :: π) _ h'))

-- Soundness: some word on the order `π` that is a subsequence of `T` has length `bestR T π`.
private theorem exists_word_bestR : ∀ (T π : List ℕ),
    ∃ c, word π c <+ T ∧ (word π c).length = bestR T π := by
  intro T
  induction T with
  | nil => intro π; exact ⟨[], by cases π <;> simp [word], by rw [bestR_nil]; cases π <;> rfl⟩
  | cons s T ihT =>
    intro π
    induction π with
    | nil => exact ⟨[], by simp [word], by rw [bestR_nil_order]; rfl⟩
    | cons a π ihπ =>
      rw [bestR_cons]
      obtain ⟨c₁, h₁, l₁⟩ := ihπ
      obtain ⟨c₂, h₂, l₂⟩ := ihT (a :: π)
      by_cases hle : bestR T (a :: π) + (if a = s then 1 else 0) ≤ bestR (s :: T) π
      · refine ⟨0 :: c₁, by simpa [word] using h₁, ?_⟩
        rw [max_eq_left hle, ← l₁]
        simp [word]
      · rw [max_eq_right (by omega)]
        by_cases has : a = s
        · subst has
          refine ⟨(c₂.headD 0 + 1) :: c₂.tail, ?_, ?_⟩
          · rw [word_succ]
            exact h₂.cons_cons a
          · rw [word_succ, List.length_cons, l₂]
            simp
        · exact ⟨c₂, h₂.cons s, by simp [l₂, has]⟩

/-! ### The padded decider -/

-- The `n` lowest base-`b` digits of `t`, least significant first.
private def digitsOf (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, t => t % b :: digitsOf b n (t / b)

private theorem digitsOf_ofDigits {b : ℕ} : ∀ d : List ℕ, (∀ x ∈ d, x < b) →
    digitsOf b d.length (Nat.ofDigits b d) = d
  | [], _ => rfl
  | x :: d, h => by
    have hx : x < b := h x List.mem_cons_self
    have hb : 0 < b := by omega
    rw [List.length_cons, digitsOf, Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, Nat.zero_add,
      digitsOf_ofDigits d fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem ofDigits_lt_pow {b : ℕ} : ∀ d : List ℕ, (∀ x ∈ d, x < b) →
    Nat.ofDigits b d < b ^ d.length
  | [], _ => by simp
  | x :: d, h => by
    have hx : x < b := h x List.mem_cons_self
    have ih := ofDigits_lt_pow d fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    have : b * Nat.ofDigits b d + b ≤ b * b ^ d.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    nlinarith

-- The candidate order of runs numbered `t`, over the symbols `D`.
private def cand (D : List ℕ) (t : ℕ) : List ℕ :=
  ((digitsOf D.length D.length t).map fun d => D.getD d 0).dedup

-- The best length of a run subsequence of `S` whose runs follow `π` read backwards.
private def best (S π : List ℕ) : ℕ :=
  (S.foldl (fun u s => stepR s π u) (List.replicate (π.length + 1) 0)).headD 0

private theorem best_eq (S π : List ℕ) : best S π = bestR S.reverse π := by
  rw [best, bestR, dpVec, List.foldl_eq_foldr_reverse]

private def padded (x : (List ℕ × ℕ) × List Bool) : Bool :=
  ((List.range x.2.length).map (cand x.1.1.dedup)).any fun π => decide (x.1.2 ≤ best x.1.1 π)

private theorem padded_spec (S : List ℕ) (k : ℕ) :
    padded ((S, k), List.replicate (S.toFinset.card ^ S.toFinset.card) true) =
      decide (HasRunSubseqOfLength S k) := by
  set D := S.dedup with hD
  have hσ : S.toFinset.card = D.length := List.card_toFinset S
  have hDnd : D.Nodup := List.nodup_dedup S
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [padded, List.length_replicate, List.any_map, List.any_eq_true, List.mem_range,
    Function.comp_apply, decide_eq_true_eq]
  rw [hσ]
  constructor
  · rintro ⟨t, -, ht⟩
    obtain ⟨c, hsub, hlen⟩ := exists_word_bestR S.reverse (cand D t)
    rw [hasRunSubseqOfLength_iff_exists_le]
    refine ⟨(word (cand D t) c).reverse,
      ⟨?_, isRunString_reverse (isRunString_word (List.nodup_dedup _) c)⟩, ?_⟩
    · simpa using List.reverse_sublist.mpr hsub
    · rw [List.length_reverse, hlen, ← best_eq]
      exact ht
  · rintro ⟨R, ⟨hsub, hrun⟩, rfl⟩
    have hWrun : IsRunString R.reverse := isRunString_reverse hrun
    have hWsub : R.reverse <+ S.reverse := List.reverse_sublist.mpr hsub
    obtain ⟨c, hc, hW⟩ := exists_word_of_isRunString R.reverse hWrun
    set o := R.reverse.dedup with ho
    set π := o ++ D.filter (fun x => x ∉ o) with hπ
    have hoD : ∀ x ∈ o, x ∈ D := fun x hx => by
      rw [ho, List.mem_dedup, List.mem_reverse] at hx
      exact List.mem_dedup.mpr (hsub.subset hx)
    have hπnd : π.Nodup := List.nodup_append.mpr ⟨List.nodup_dedup _, hDnd.filter _,
      fun a ha b hb hab => by
        subst hab
        have := (List.mem_filter.mp hb).2
        simp only [decide_eq_true_eq] at this
        exact this ha⟩
    have hπmem : ∀ x, x ∈ π ↔ x ∈ D := fun x => by
      constructor
      · intro hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hoD x hx
        · exact (List.mem_filter.mp hx).1
      · intro hx
        by_cases hxo : x ∈ o
        · exact List.mem_append_left _ hxo
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simpa using hxo⟩)
    have hπlen : π.length = D.length :=
      ((List.perm_ext_iff_of_nodup hπnd hDnd).mpr hπmem).length_eq
    set d := π.map (fun x => D.idxOf x) with hd
    have hdlt : ∀ x ∈ d, x < D.length := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.idxOf_lt_length_of_mem ((hπmem y).mp hy)
    refine ⟨Nat.ofDigits D.length d, ?_, ?_⟩
    · have := ofDigits_lt_pow d hdlt
      rwa [hd, List.length_map, hπlen] at this
    · have hcand : cand D (Nat.ofDigits D.length d) = π := by
        have key := digitsOf_ofDigits (b := D.length) d hdlt
        rw [show d.length = D.length by rw [hd, List.length_map, hπlen]] at key
        rw [cand, key, hd, List.map_map]
        have hid : (π.map ((fun e => D.getD e 0) ∘ fun x => D.idxOf x)) = π := by
          conv_rhs => rw [← List.map_id π]
          refine List.map_congr_left fun x hx => ?_
          have hx' := List.idxOf_lt_length_of_mem ((hπmem x).mp hx)
          simp only [Function.comp_apply, id_eq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hx', Option.getD_some]
          exact List.getElem_idxOf hx'
        rw [hid, List.dedup_eq_self.mpr hπnd]
      rw [hcand, best_eq]
      have h1 : word π c = R.reverse := by
        rw [hπ, word_append_of_length_le hc.le]
        exact hW.symm
      have := length_word_le_bestR S.reverse π c (h1 ▸ hWsub)
      rwa [h1, List.length_reverse] at this

/-! ### Raw polynomial time of the padded decider -/

private theorem encode_isEmpty {β : Type} [BitstringEncoding β] (l : List β) :
    (bitEncode l).isEmpty = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [PolyRaw.encode_cons]
    cases h : bitEncode a <;> simp [delimit]

private theorem polyRaw_isEmpty {β : Type} [BitstringEncoding β] :
    PolyRaw (fun l : List β => l.isEmpty) :=
  ⟨fun x => [x.isEmpty], polyBit polyIsEmpty, fun l => by
    change [(bitEncode l).isEmpty] = bitEncode l.isEmpty
    rw [encode_isEmpty, PolyRaw.encode_bool]⟩

private theorem polyBlocks_unframe : IsPolyTime unframeBits := polyBlocks _ _ _

private theorem polyRaw_not {α : Type} [BitstringEncoding α] {p : α → Bool} (hp : PolyRaw p) :
    PolyRaw (fun a => !p a) :=
  (PolyRaw.ite hp (PolyRaw.const false) (PolyRaw.const true)).congr fun a => by
    cases p a <;> rfl

private theorem flatMap_isEmpty_eq {δ : Type} (l : List δ) (q : δ → Bool) :
    (l.flatMap fun d => if q d then [true] else []).isEmpty = !l.any q := by
  induction l with
  | nil => rfl
  | cons d l ih => cases h : q d <;> simp [h, ih]

private theorem polyRaw_any {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw (fun q : α × δ => p q.1 q.2)) : PolyRaw (fun a => (h a).any (p a)) := by
  have hf : PolyRaw (fun q : α × δ => if p q.1 q.2 then [true] else []) :=
    PolyRaw.ite hp (PolyRaw.const [true]) PolyRaw.nil
  refine (polyRaw_not (PolyRaw.comp (PolyRaw.listFlatMap (h := h)
    (f := fun a d => if p a d then [true] else []) hh hf) polyRaw_isEmpty)).congr fun a => ?_
  simp only [flatMap_isEmpty_eq, Bool.not_not]

private theorem polyRaw_mem : PolyRaw (fun q : List ℕ × ℕ => decide (q.2 ∈ q.1)) := by
  have h := polyRaw_any (h := fun q : List ℕ × ℕ => q.1) (p := fun q y => decide (y = q.2))
    PolyRaw.fst (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd))
      PolyRaw.natEq)
  refine h.congr fun q => ?_
  show (q.1.any fun y => decide (y = q.2)) = decide (q.2 ∈ q.1)
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp

private theorem flatMap_zipIdx_drop {β : Type} (n : ℕ) : ∀ (l : List β) (k : ℕ),
    (l.zipIdx k).flatMap (fun p => if n ≤ p.2 then [p.1] else []) = l.drop (n - k)
  | [], _ => by simp
  | a :: l, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, flatMap_zipIdx_drop n l (k + 1)]
    by_cases h : n ≤ k
    · simp [h, show n - (k + 1) = 0 by omega, show n - k = 0 by omega]
    · rw [show n - k = (n - (k + 1)) + 1 by omega, List.drop_succ_cons]
      simp [h]

private theorem polyRaw_drop {β : Type} [BitstringEncoding β] :
    PolyRaw (fun q : List β × ℕ => q.1.drop q.2) := by
  have hle : PolyRaw (fun r : (List β × ℕ) × (β × ℕ) => !decide (r.2.2 < r.1.2)) :=
    polyRaw_not (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
      (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natLt)
  have hf : PolyRaw (fun r : (List β × ℕ) × (β × ℕ) =>
      if !decide (r.2.2 < r.1.2) then [r.2.1] else []) :=
    PolyRaw.ite hle (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) PolyRaw.nil
  refine (PolyRaw.listFlatMapIdx (h := fun q : List β × ℕ => q.1)
    (f := fun q di => if !decide (di.2 < q.2) then [di.1] else []) PolyRaw.fst hf).congr
    fun q => ?_
  have e := flatMap_zipIdx_drop q.2 q.1 0
  rw [Nat.sub_zero] at e
  rw [← e]
  congr 1
  funext di
  by_cases h : q.2 ≤ di.2 <;> simp [h]

private theorem dedup_eq_flatMap : ∀ (l L : List ℕ) (k : ℕ), L.drop k = l →
    (l.zipIdx k).flatMap (fun p => if decide (p.1 ∈ L.drop (p.2 + 1)) then [] else [p.1]) =
      l.dedup
  | [], _, _, _ => by simp
  | a :: l, L, k, h => by
    have h1 : L.drop (k + 1) = l := by rw [← List.tail_drop, h]; rfl
    rw [List.zipIdx_cons, List.flatMap_cons, dedup_eq_flatMap l L (k + 1) h1, h1]
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha]
      simp [ha]
    · rw [List.dedup_cons_of_notMem ha]
      simp [ha]

private theorem polyRaw_dedup : PolyRaw (fun l : List ℕ => l.dedup) := by
  have ht : PolyRaw (fun r : List ℕ × (ℕ × ℕ) => decide (r.2.1 ∈ r.1.drop (r.2.2 + 1))) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.pair PolyRaw.fst
      (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.succ)) polyRaw_drop)
      (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) polyRaw_mem
  have hf : PolyRaw (fun r : List ℕ × (ℕ × ℕ) =>
      if decide (r.2.1 ∈ r.1.drop (r.2.2 + 1)) then [] else [r.2.1]) :=
    PolyRaw.ite ht PolyRaw.nil (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
  exact (PolyRaw.listFlatMapIdx (h := fun l : List ℕ => l)
    (f := fun l p => if decide (p.1 ∈ l.drop (p.2 + 1)) then [] else [p.1]) PolyRaw.id hf).congr
    fun l => dedup_eq_flatMap l l 0 rfl

private theorem polyRaw_headD : PolyRaw (fun l : List ℕ => l.headD 0) :=
  ⟨firstFrame, polyFirstFrame, fun l => by
    cases l with
    | nil => rfl
    | cons a l => rw [PolyRaw.encode_cons, firstFrame_delimit]; rfl⟩

private theorem getD_eq_headD (D : List ℕ) (d : ℕ) : D.getD d 0 = ((D.drop d).take 1).headD 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : D.drop d with
  | nil =>
    rw [List.drop_eq_nil_iff] at h
    simp [List.getElem?_eq_none h]
  | cons x r =>
    have : D[d]? = some x := by rw [← List.head?_drop, h]; rfl
    simp [this]

private theorem polyRaw_getD : PolyRaw (fun q : List ℕ × ℕ => q.1.getD q.2 0) :=
  (PolyRaw.comp PolyRaw.dropTakeOne polyRaw_headD).congr fun q => (getD_eq_headD q.1 q.2).symm

private theorem polyRaw_max : PolyRaw (fun q : ℕ × ℕ => max q.1 q.2) :=
  (PolyRaw.ite PolyRaw.natLt PolyRaw.snd PolyRaw.fst).congr fun q => by
    by_cases h : q.1 < q.2 <;> simp [h] <;> omega

private theorem length_encode_le_of_mem {β : Type} [BitstringEncoding β] {x : β} :
    ∀ {l : List β}, x ∈ l → (bitEncode x).length ≤ (bitEncode l).length
  | a :: l, h => by
    rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_encode_le_of_mem h
      omega

private theorem foldl_max_mem : ∀ (l : List ℕ) (c : ℕ), l.foldl max c = c ∨ l.foldl max c ∈ l
  | [], _ => Or.inl rfl
  | a :: l, c => by
    rw [List.foldl_cons]
    rcases foldl_max_mem l (max c a) with h | h
    · rw [h]
      rcases max_choice c a with h' | h' <;> simp [h']
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem le_foldl_max : ∀ (l : List ℕ) (c : ℕ),
    c ≤ l.foldl max c ∧ ∀ y ∈ l, y ≤ l.foldl max c
  | [], _ => ⟨le_rfl, by simp⟩
  | a :: l, c => by
    obtain ⟨h₁, h₂⟩ := le_foldl_max l (max c a)
    rw [List.foldl_cons]
    refine ⟨(le_max_left _ _).trans h₁, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (le_max_right _ _).trans h₁
    · exact h₂ y hy

private theorem polyRaw_foldlMax : PolyRaw (fun p : ℕ × List ℕ => p.2.foldl max p.1) := by
  refine (PolyRaw.foldl polyRaw_max Polynomial.X fun c l => ?_).congr fun p => rfl
  change (bitEncode (l.foldl max c)).length ≤
    Polynomial.eval (bitEncode (c, l)).length Polynomial.X
  rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
  rcases foldl_max_mem l c with h | h
  · rw [h]
    omega
  · have := length_encode_le_of_mem h
    omega

private theorem polyRaw_natMod {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun a => f a % g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg) BinaryNatArith.natMod_raw

private theorem length_encode_le_of_le {M : ℕ} : ∀ {u : List ℕ}, (∀ y ∈ u, y ≤ M) →
    (bitEncode u).length ≤ u.length * (2 * M.size + 1)
  | [], _ => by simp [PolyRaw.encode_nil]
  | y :: u, h => by
    have ih := length_encode_le_of_le (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hy := Nat.size_le_size (h y List.mem_cons_self)
    rw [PolyRaw.encode_cons, List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode, List.length_cons]
    nlinarith

-- One step of writing the base-`b` digits of `t`.
private def digitStep (x : (ℕ × ℕ × List ℕ) × ℕ) : ℕ × ℕ × List ℕ :=
  (x.1.1, x.1.2.1 / x.1.1, x.1.2.2 ++ [x.1.2.1 % x.1.1])

private theorem digitsOf_le (b : ℕ) : ∀ (n t : ℕ), ∀ y ∈ digitsOf b n t, y ≤ t
  | 0, _ => by simp [digitsOf]
  | n + 1, t => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.mod_le _ _
    · exact (digitsOf_le b n (t / b) y hy).trans (Nat.div_le_self _ _)

private theorem length_digitsOf (b : ℕ) : ∀ (n t : ℕ), (digitsOf b n t).length = n
  | 0, _ => rfl
  | n + 1, t => by rw [digitsOf, List.length_cons, length_digitsOf b n]

private theorem foldl_digitStep : ∀ (l : List ℕ) (b t : ℕ) (acc : List ℕ),
    (l.foldl (fun c a => digitStep (c, a)) (b, t, acc)).1 = b ∧
    (l.foldl (fun c a => digitStep (c, a)) (b, t, acc)).2.1 ≤ t ∧
    (l.foldl (fun c a => digitStep (c, a)) (b, t, acc)).2.2 = acc ++ digitsOf b l.length t
  | [], b, t, acc => by simp [digitsOf]
  | a :: l, b, t, acc => by
    have e : (a :: l).foldl (fun c a => digitStep (c, a)) (b, t, acc) =
        l.foldl (fun c a => digitStep (c, a)) (b, t / b, acc ++ [t % b]) := rfl
    obtain ⟨h₁, h₂, h₃⟩ := foldl_digitStep l b (t / b) (acc ++ [t % b])
    rw [e]
    exact ⟨h₁, h₂.trans (Nat.div_le_self _ _), by
      rw [h₃, List.length_cons, digitsOf, List.append_assoc, List.singleton_append]⟩

private theorem polyRaw_digitFold : PolyRaw (fun p : (ℕ × ℕ × List ℕ) × List ℕ =>
    p.2.foldl (fun c a => digitStep (c, a)) p.1) := by
  have h0 : PolyRaw (fun x : (ℕ × ℕ × List ℕ) × ℕ => x.1) := PolyRaw.fst
  have h1 : PolyRaw (fun y : ℕ × ℕ × List ℕ => y.2) := PolyRaw.snd
  have hb : PolyRaw (fun x : (ℕ × ℕ × List ℕ) × ℕ => x.1.1) := PolyRaw.comp h0 PolyRaw.fst
  have ht : PolyRaw (fun x : (ℕ × ℕ × List ℕ) × ℕ => x.1.2.1) :=
    PolyRaw.comp (g := fun y : ℕ × ℕ × List ℕ => y.2.1) h0 (PolyRaw.comp h1 PolyRaw.fst)
  have hacc : PolyRaw (fun x : (ℕ × ℕ × List ℕ) × ℕ => x.1.2.2) :=
    PolyRaw.comp (g := fun y : ℕ × ℕ × List ℕ => y.2.2) h0 (PolyRaw.comp h1 PolyRaw.snd)
  have hstep : PolyRaw digitStep := PolyRaw.pair hb (PolyRaw.pair (PolyRaw.natDiv ht hb)
    (PolyRaw.append hacc (PolyRaw.singleton (polyRaw_natMod ht hb))))
  refine PolyRaw.foldl hstep (2 * Polynomial.X ^ 2 + 2 * Polynomial.X) fun c l => ?_
  obtain ⟨b, t, acc⟩ := c
  obtain ⟨h₁, h₂, h₃⟩ := foldl_digitStep l b t acc
  set r := l.foldl (fun c a => digitStep (c, a)) (b, t, acc)
  have hd := length_encode_le_of_le (digitsOf_le b l.length t)
  rw [length_digitsOf] at hd
  have hr2 := Nat.size_le_size h₂
  have hl := PolyRaw.length_le_encode_list l
  have er : (bitEncode r).length =
      2 * r.1.size + 1 + (2 * r.2.1.size + 1 + (bitEncode r.2.2).length) := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_prod,
      List.length_append, length_delimit, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  have ex : (bitEncode ((b, t, acc), l)).length =
      2 * (2 * b.size + 1 + (2 * t.size + 1 + (bitEncode acc).length)) + 1 +
        (bitEncode l).length := by
    rw [PolyRaw.encode_pair, List.length_append, length_delimit, PolyRaw.encode_pair,
      List.length_append, length_delimit, PolyRaw.encode_pair, List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  rw [er, h₁, h₃, PolyRaw.encode_append, List.length_append]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  rw [ex]
  set X := 2 * (2 * b.size + 1 + (2 * t.size + 1 + (bitEncode acc).length)) + 1 +
    (bitEncode l).length
  have hXd : 2 * b.size + 1 + (2 * t.size + 1 + (bitEncode acc).length) ≤ X := by
    simp only [X]
    omega
  have hlX : l.length ≤ X := by
    simp only [X]
    omega
  have htX : 2 * t.size + 1 ≤ 2 * X + 1 := by omega
  have := Nat.mul_le_mul hlX htX
  nlinarith

-- The gain of entry `(π_i, u_i)` on the symbol `s`.
private def gainF (s : ℕ) (q : ℕ × ℕ) : ℕ := q.2 + if q.1 = s then 1 else 0

private theorem foldr_max_init (y c : ℕ) : ∀ l : List ℕ,
    l.foldr max (max c y) = max y (l.foldr max c)
  | [] => max_comm _ _
  | a :: l => by rw [List.foldr_cons, List.foldr_cons, foldr_max_init y c l, max_left_comm]

private theorem foldl_max_eq_foldr : ∀ (l : List ℕ) (c : ℕ), l.foldl max c = l.foldr max c
  | [], _ => rfl
  | a :: l, c => by rw [List.foldl_cons, foldl_max_eq_foldr l, List.foldr_cons, foldr_max_init]

private theorem stepR_eq (s : ℕ) : ∀ (π u : List ℕ), stepR s π u =
    (List.range (π.zip u).length).map (fun i => (((π.zip u).drop i).map (gainF s)).foldr max
      ((u.drop π.length).headD 0)) ++ u.drop π.length
  | [], u => by simp [stepR]
  | _ :: _, [] => by simp [stepR]
  | a :: π, x :: u => by
    have hhead : ((List.range (π.zip u).length).map (fun i => (((π.zip u).drop i).map
        (gainF s)).foldr max ((u.drop π.length).headD 0)) ++ u.drop π.length).headD 0 =
        ((π.zip u).map (gainF s)).foldr max ((u.drop π.length).headD 0) := by
      cases h : (π.zip u).length with
      | zero => rw [List.eq_nil_of_length_eq_zero h]; simp
      | succ n => simp [List.range_succ_eq_map]
    change max ((stepR s π u).headD 0) (x + if a = s then 1 else 0) :: stepR s π u = _
    rw [stepR_eq s π u, hhead]
    simp only [List.zip_cons_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.drop_succ_cons, List.drop_zero, List.foldr_cons, List.cons_append,
      Function.comp_def]
    rw [max_comm]
    rfl

private theorem polyRaw_stepR :
    PolyRaw (fun c : ℕ × List ℕ × List ℕ => stepR c.1 c.2.1 c.2.2) := by
  have h1 : PolyRaw (fun c : ℕ × List ℕ × List ℕ => c.2) := PolyRaw.snd
  have hπ : PolyRaw (fun c : ℕ × List ℕ × List ℕ => c.2.1) :=
    PolyRaw.comp (g := fun y : List ℕ × List ℕ => y.1) h1 PolyRaw.fst
  have hu : PolyRaw (fun c : ℕ × List ℕ × List ℕ => c.2.2) :=
    PolyRaw.comp (g := fun y : List ℕ × List ℕ => y.2) h1 PolyRaw.snd
  have hz : PolyRaw (fun c : ℕ × List ℕ × List ℕ => c.2.1.zip c.2.2) :=
    PolyRaw.comp (PolyRaw.pair hπ hu) PolyRaw.zip
  have hrest : PolyRaw (fun c : ℕ × List ℕ × List ℕ => c.2.2.drop c.2.1.length) :=
    PolyRaw.comp (PolyRaw.pair hu (PolyRaw.comp hπ PolyRaw.length)) polyRaw_drop
  have hbase : PolyRaw (fun c : ℕ × List ℕ × List ℕ => (c.2.2.drop c.2.1.length).headD 0) :=
    PolyRaw.comp hrest polyRaw_headD
  have hgain : PolyRaw (fun r : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => gainF r.1.1.1 r.2) := by
    have hx : PolyRaw (fun r : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => r.2.2) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have ha : PolyRaw (fun r : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => r.2.1) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have hs : PolyRaw (fun r : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.1) :=
      PolyRaw.comp (g := fun y : (ℕ × List ℕ × List ℕ) × ℕ => y.1.1) PolyRaw.fst
        (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
    refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair ha hs) PolyRaw.natEq)
      (PolyRaw.comp hx PolyRaw.succ) hx).congr fun r => ?_
    by_cases h : r.2.1 = r.1.1.1 <;> simp [gainF, h]
  have hlist : PolyRaw (fun r : (ℕ × List ℕ × List ℕ) × ℕ =>
      ((r.1.2.1.zip r.1.2.2).drop r.2).map (gainF r.1.1)) :=
    PolyRaw.listMap (h := fun r : (ℕ × List ℕ × List ℕ) × ℕ => (r.1.2.1.zip r.1.2.2).drop r.2)
      (f := fun r q => gainF r.1.1 q)
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hz) PolyRaw.snd) polyRaw_drop) hgain
  have hentry : PolyRaw (fun r : (ℕ × List ℕ × List ℕ) × ℕ =>
      (((r.1.2.1.zip r.1.2.2).drop r.2).map (gainF r.1.1)).foldl max
        ((r.1.2.2.drop r.1.2.1.length).headD 0)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hbase) hlist) polyRaw_foldlMax
  have hmain := PolyRaw.append (PolyRaw.listMap
    (h := fun c : ℕ × List ℕ × List ℕ => List.range (c.2.1.zip c.2.2).length)
    (f := fun c i => (((c.2.1.zip c.2.2).drop i).map (gainF c.1)).foldl max
      ((c.2.2.drop c.2.1.length).headD 0))
    (PolyRaw.comp (g := fun l : List (ℕ × ℕ) => List.range l.length) hz PolyRaw.rangeLength)
      hentry) hrest
  refine hmain.congr fun c => ?_
  rw [stepR_eq]
  simp only [foldl_max_eq_foldr]

private theorem length_stepR (s : ℕ) : ∀ π u, (stepR s π u).length = u.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: π, x :: u => by
    change (_ :: stepR s π u).length = _
    rw [List.length_cons, length_stepR s π u, List.length_cons]

private theorem le_stepR (s M : ℕ) : ∀ π u, (∀ y ∈ u, y ≤ M) → ∀ y ∈ stepR s π u, y ≤ M + 1
  | [], _, h => fun y hy => (h y hy).trans (Nat.le_succ _)
  | _ :: _, [], _ => fun y hy => by simp [stepR] at hy
  | a :: π, x :: u, h => by
    intro y hy
    have ih := le_stepR s M π u (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hx := h x List.mem_cons_self
    change y ∈ max ((stepR s π u).headD 0) (x + if a = s then 1 else 0) :: stepR s π u at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · apply max_le
      · cases h' : stepR s π u with
        | nil => simp
        | cons z r => exact ih z (by rw [h']; exact List.mem_cons_self)
      · split <;> omega
    · exact ih y hy

-- One step of the dynamic program, carrying the order of runs.
private def dpStepP (x : (List ℕ × List ℕ) × ℕ) : List ℕ × List ℕ :=
  (x.1.1, stepR x.2 x.1.1 x.1.2)

private theorem foldl_dpStepP : ∀ (S π u : List ℕ) (M : ℕ), (∀ y ∈ u, y ≤ M) →
    (S.foldl (fun c a => dpStepP (c, a)) (π, u)).1 = π ∧
    (S.foldl (fun c a => dpStepP (c, a)) (π, u)).2 = S.foldl (fun u s => stepR s π u) u ∧
    (S.foldl (fun c a => dpStepP (c, a)) (π, u)).2.length = u.length ∧
    ∀ y ∈ (S.foldl (fun c a => dpStepP (c, a)) (π, u)).2, y ≤ M + S.length
  | [], _, _, _, h => ⟨rfl, rfl, rfl, by simpa using h⟩
  | s :: S, π, u, M, h => by
    have e : (s :: S).foldl (fun c a => dpStepP (c, a)) (π, u) =
        S.foldl (fun c a => dpStepP (c, a)) (π, stepR s π u) := rfl
    obtain ⟨h₁, h₂, h₃, h₄⟩ := foldl_dpStepP S π (stepR s π u) (M + 1) (le_stepR s M π u h)
    rw [e]
    refine ⟨h₁, by rw [h₂]; rfl, by rw [h₃, length_stepR], fun y hy => ?_⟩
    have := h₄ y hy
    simp only [List.length_cons]
    omega

private theorem size_add_le' (a : ℕ) : ∀ t : ℕ, (a + t).size ≤ a.size + t
  | 0 => le_rfl
  | t + 1 => by
    have ih := size_add_le' a t
    rw [← Nat.add_assoc, Nat.size_le, show a.size + (t + 1) = a.size + t + 1 by omega, pow_succ]
    have h1 := Nat.lt_size_self (a + t)
    have h2 : 2 ^ (a + t).size ≤ 2 ^ (a.size + t) := Nat.pow_le_pow_right (by norm_num) ih
    omega

private theorem polyRaw_dpFold : PolyRaw (fun p : (List ℕ × List ℕ) × List ℕ =>
    p.2.foldl (fun c a => dpStepP (c, a)) p.1) := by
  have hstep : PolyRaw dpStepP := by
    have h0 : PolyRaw (fun x : (List ℕ × List ℕ) × ℕ => x.1) := PolyRaw.fst
    have hπ : PolyRaw (fun x : (List ℕ × List ℕ) × ℕ => x.1.1) := PolyRaw.comp h0 PolyRaw.fst
    have hu : PolyRaw (fun x : (List ℕ × List ℕ) × ℕ => x.1.2) := PolyRaw.comp h0 PolyRaw.snd
    exact PolyRaw.pair hπ
      (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.pair hπ hu)) polyRaw_stepR)
  refine PolyRaw.foldl hstep (4 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1) fun c S => ?_
  obtain ⟨π, u⟩ := c
  have hM := (le_foldl_max u 0).2
  obtain ⟨h₁, -, h₃, h₄⟩ := foldl_dpStepP S π u (u.foldl max 0) hM
  set r := S.foldl (fun c a => dpStepP (c, a)) (π, u)
  have hr := length_encode_le_of_le h₄
  rw [h₃] at hr
  have hsz := Nat.size_le_size (le_refl (u.foldl max 0 + S.length))
  have hsz' := size_add_le' (u.foldl max 0) S.length
  have hMsz : (u.foldl max 0).size ≤ (bitEncode u).length := by
    rcases foldl_max_mem u 0 with h | h
    · rw [h]
      simp
    · have := length_encode_le_of_mem h
      rwa [MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at this
  have hul := PolyRaw.length_le_encode_list u
  have hSl := PolyRaw.length_le_encode_list S
  have er : (bitEncode r).length = 2 * (bitEncode r.1).length + 1 + (bitEncode r.2).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  have ex : (bitEncode ((π, u), S)).length =
      2 * (2 * (bitEncode π).length + 1 + (bitEncode u).length) + 1 + (bitEncode S).length := by
    rw [PolyRaw.encode_pair, List.length_append, length_delimit, PolyRaw.encode_pair,
      List.length_append, length_delimit]
  rw [er, h₁]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  rw [ex]
  set X := 2 * (2 * (bitEncode π).length + 1 + (bitEncode u).length) + 1 + (bitEncode S).length
  have hX1 : 2 * (bitEncode π).length + 1 ≤ X := by simp only [X]; omega
  have hX2 : u.length ≤ X := by simp only [X]; omega
  have hX3 : 2 * (u.foldl max 0 + S.length).size + 1 ≤ 4 * X + 1 := by simp only [X]; omega
  have := Nat.mul_le_mul hX2 hX3
  nlinarith

private theorem polyRaw_replicateZero :
    PolyRaw (fun π : List ℕ => List.replicate (π.length + 1) 0) :=
  (PolyRaw.listMap (h := fun π : List ℕ => 0 :: π) (f := fun _ _ => (0 : ℕ))
    (PolyRaw.cons (PolyRaw.const 0) PolyRaw.id) (PolyRaw.const 0)).congr fun π => by
      simp [List.map_const', List.replicate_succ]

private theorem polyRaw_best : PolyRaw (fun q : List ℕ × List ℕ => best q.1 q.2) := by
  have hinit : PolyRaw (fun q : List ℕ × List ℕ => (q.2, List.replicate (q.2.length + 1) 0)) :=
    PolyRaw.pair PolyRaw.snd (PolyRaw.comp (g := fun π : List ℕ => List.replicate (π.length + 1) 0)
      PolyRaw.snd polyRaw_replicateZero)
  have h := PolyRaw.comp (PolyRaw.pair hinit PolyRaw.fst) polyRaw_dpFold
  refine (PolyRaw.comp (g := fun l : List ℕ => l.headD 0) (PolyRaw.comp h PolyRaw.snd)
    polyRaw_headD).congr fun q => ?_
  obtain ⟨-, h₂, -, -⟩ := foldl_dpStepP q.1 q.2 (List.replicate (q.2.length + 1) 0) 0
    (by simp)
  simp only [best]
  rw [h₂]

private theorem polyRaw_cand : PolyRaw (fun q : List ℕ × ℕ => cand q.1 q.2) := by
  have hinit : PolyRaw (fun q : List ℕ × ℕ => ((q.1.length, q.2, ([] : List ℕ)), q.1)) :=
    PolyRaw.pair (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.length)
      (PolyRaw.pair PolyRaw.snd PolyRaw.nil)) PolyRaw.fst
  have hdig : PolyRaw (fun q : List ℕ × ℕ => digitsOf q.1.length q.1.length q.2) := by
    refine (PolyRaw.comp (PolyRaw.comp hinit polyRaw_digitFold)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd)).congr fun q => ?_
    obtain ⟨-, -, h₃⟩ := foldl_digitStep q.1 q.1.length q.2 []
    simpa using h₃
  have hmap : PolyRaw (fun q : List ℕ × ℕ =>
      (digitsOf q.1.length q.1.length q.2).map fun d => q.1.getD d 0) :=
    PolyRaw.listMap (h := fun q : List ℕ × ℕ => digitsOf q.1.length q.1.length q.2)
      (f := fun q d => q.1.getD d 0) hdig
      (PolyRaw.comp (g := fun q : List ℕ × ℕ => q.1.getD q.2 0)
        (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd) polyRaw_getD)
  exact PolyRaw.comp hmap polyRaw_dedup

private theorem polyRaw_padded : PolyRaw padded := by
  have hS : PolyRaw (fun x : (List ℕ × ℕ) × List Bool => x.1.1) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hk : PolyRaw (fun x : (List ℕ × ℕ) × List Bool => x.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hcands : PolyRaw (fun x : (List ℕ × ℕ) × List Bool =>
      (List.range x.2.length).map (cand x.1.1.dedup)) :=
    PolyRaw.listMap (h := fun x : (List ℕ × ℕ) × List Bool => List.range x.2.length)
      (f := fun x t => cand x.1.1.dedup t)
      (PolyRaw.comp (g := fun l : List Bool => List.range l.length) PolyRaw.snd
        PolyRaw.rangeLength)
      (PolyRaw.comp (g := fun q : List ℕ × ℕ => cand q.1 q.2)
        (PolyRaw.pair (PolyRaw.comp (g := fun l : List ℕ => l.dedup) (PolyRaw.comp PolyRaw.fst hS)
          polyRaw_dedup) PolyRaw.snd) polyRaw_cand)
  have htest : PolyRaw (fun r : ((List ℕ × ℕ) × List Bool) × List ℕ =>
      decide (r.1.1.2 ≤ best r.1.1.1 r.2)) := by
    have hb : PolyRaw (fun r : ((List ℕ × ℕ) × List Bool) × List ℕ => best r.1.1.1 r.2) :=
      PolyRaw.comp (g := fun q : List ℕ × List ℕ => best q.1 q.2)
        (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hS) PolyRaw.snd) polyRaw_best
    refine (polyRaw_not (PolyRaw.comp (PolyRaw.pair hb (PolyRaw.comp PolyRaw.fst hk))
      PolyRaw.natLt)).congr fun r => ?_
    by_cases h : best r.1.1.1 r.2 < r.1.1.2
    · simp [h]
    · simp [h, Nat.not_lt.mp h]
  exact polyRaw_any (h := fun x : (List ℕ × ℕ) × List Bool =>
    (List.range x.2.length).map (cand x.1.1.dedup))
    (p := fun x π => decide (x.1.2 ≤ best x.1.1 π)) hcands htest

-- A raw polynomial-time decider on instances padded with `σ ^ σ` entries.
private theorem exists_polyRaw_padded :
    ∃ A' : (List ℕ × ℕ) × List Bool → Bool, PolyRaw A' ∧ ∀ (S : List ℕ) (k : ℕ),
      A' ((S, k), List.replicate (S.toFinset.card ^ S.toFinset.card) true) =
        decide (HasRunSubseqOfLength S k) :=
  ⟨padded, polyRaw_padded, padded_spec⟩

/-! ### NP-hardness: the gadget -/

-- Literal occurrences `(clause, variable, sign)` of a dense CNF encoding, read from clause `c`,
-- slot `j`.
private def lits : List Bool → ℕ → ℕ → List (ℕ × ℕ × Bool)
  | false :: false :: r, c, _ => lits r (c + 1) 0
  | false :: true :: r, c, j => lits r c (j + 1)
  | true :: s :: r, c, j => (c, j, !s) :: lits r c (j + 1)
  | _, _, _ => []

-- The number of complete clauses of a dense CNF encoding.
private def nclauses : List Bool → ℕ
  | false :: false :: r => nclauses r + 1
  | _ :: _ :: r => nclauses r
  | _ => 0

-- Symbols: variables `3 j`, clauses `3 c + 1`, separators `3 r + 2`.
private def vS (j : ℕ) : ℕ := 3 * j
private def cS (c : ℕ) : ℕ := 3 * c + 1
private def zS (r : ℕ) : ℕ := 3 * r + 2

-- The region of variable `j` for the sign `b`: `v_j`, then for each clause a slot and `v_j`; the
-- slot of clause `c` holds `c` exactly when the literal `x_j = ¬b` occurs in clause `c`.
private def region (L : List (ℕ × ℕ × Bool)) (m j : ℕ) (b : Bool) : List ℕ :=
  vS j :: (List.range m).flatMap fun c => (if (c, j, !b) ∈ L then [cS c] else []) ++ [vS j]

private def sepW (N m : ℕ) : ℕ := N * (4 * m + 2) + 1

private def block (L : List (ℕ × ℕ × Bool)) (N m j : ℕ) : List ℕ :=
  region L m j true ++ List.replicate (sepW N m) (zS (2 * j)) ++
    (region L m j false ++ List.replicate (sepW N m) (zS (2 * j + 1)))

private def gadgetS (L : List (ℕ × ℕ × Bool)) (N m : ℕ) : List ℕ :=
  (List.range N).flatMap (block L N m)

private def gadgetK (N m : ℕ) : ℕ := 2 * N * sepW N m + N * (m + 1) + m

private theorem lits_bound : ∀ (r : List Bool) (c j : ℕ), ∀ q ∈ lits r c j,
    c ≤ q.1 ∧ q.2.1 < j + r.length
  | false :: false :: r, c, j => fun q hq => by
    have := lits_bound r (c + 1) 0 q (by simpa [lits] using hq)
    simp only [List.length_cons]
    omega
  | false :: true :: r, c, j => fun q hq => by
    have := lits_bound r c (j + 1) q (by simpa [lits] using hq)
    simp only [List.length_cons]
    omega
  | true :: s :: r, c, j => fun q hq => by
    rcases List.mem_cons.mp (by simpa [lits] using hq) with rfl | hq
    · simp
    · have := lits_bound r c (j + 1) q hq
      simp only [List.length_cons]
      omega
  | [], _, _ => fun q hq => by simp [lits] at hq
  | [_], _, _ => fun q hq => by simp [lits] at hq

private theorem lt_length_of_mem_lits (w : List Bool) :
    ∀ q ∈ lits w 0 0, q.2.1 < w.length := fun q hq => by
  have := (lits_bound w 0 0 q hq).2
  omega

private theorem evalIdx_iff_lits (a : List Bool) : ∀ (r : List Bool) (c j : ℕ) (fl : Bool),
    Cslib.Complexity.DenseSAT.evalIdx r a j fl = true ↔
      (nclauses r = 0 ∨ fl = true ∨ ∃ j' b, (c, j', b) ∈ lits r c j ∧ a[j']? = some b) ∧
      ∀ i, 1 ≤ i → i < nclauses r → ∃ j' b, (c + i, j', b) ∈ lits r c j ∧ a[j']? = some b
  | false :: false :: r, c, j, fl => by
    have ih := evalIdx_iff_lits a r (c + 1) 0 false
    have hno : ¬ ∃ j' b, (c, j', b) ∈ lits r (c + 1) 0 ∧ a[j']? = some b := by
      rintro ⟨j', b, h, -⟩
      have := (lits_bound r (c + 1) 0 _ h).1
      simp at this
    simp only [Cslib.Complexity.DenseSAT.evalIdx, Bool.and_eq_true, lits, nclauses, ih]
    constructor
    · rintro ⟨hfl, h0, hall⟩
      refine ⟨Or.inr (Or.inl hfl), fun i hi1 hin => ?_⟩
      rcases Nat.lt_or_ge i 2 with hi | hi
      · obtain rfl : i = 1 := by omega
        rcases h0 with h0 | h0 | h0
        · omega
        · simp at h0
        · exact h0
      · obtain ⟨j', b, h1, h2⟩ := hall (i - 1) (by omega) (by omega)
        exact ⟨j', b, by rwa [show c + 1 + (i - 1) = c + i by omega] at h1, h2⟩
    · rintro ⟨h0, hall⟩
      refine ⟨?_, ?_, fun i hi1 hin => ?_⟩
      · rcases h0 with h0 | h0 | h0
        · omega
        · exact h0
        · exact absurd h0 hno
      · by_cases hn : nclauses r = 0
        · exact Or.inl hn
        · exact Or.inr (Or.inr (hall 1 le_rfl (by omega)))
      · obtain ⟨j', b, h1, h2⟩ := hall (i + 1) (by omega) (by omega)
        exact ⟨j', b, by rwa [show c + (i + 1) = c + 1 + i by omega] at h1, h2⟩
  | false :: true :: r, c, j, fl => by
    simpa [Cslib.Complexity.DenseSAT.evalIdx, lits, nclauses] using
      evalIdx_iff_lits a r c (j + 1) fl
  | true :: s :: r, c, j, fl => by
    have ih := evalIdx_iff_lits a r c (j + 1) (fl || a[j]? == some (!s))
    simp only [Cslib.Complexity.DenseSAT.evalIdx, lits, nclauses, ih]
    constructor
    · rintro ⟨h0, hall⟩
      refine ⟨?_, fun i hi1 hin => ?_⟩
      · rcases h0 with h0 | h0 | ⟨j', b, h1, h2⟩
        · exact Or.inl h0
        · rcases Bool.or_eq_true_iff.mp h0 with h0 | h0
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨j, !s, List.mem_cons_self, by simpa using h0⟩)
        · exact Or.inr (Or.inr ⟨j', b, List.mem_cons_of_mem _ h1, h2⟩)
      · obtain ⟨j', b, h1, h2⟩ := hall i hi1 hin
        exact ⟨j', b, List.mem_cons_of_mem _ h1, h2⟩
    · rintro ⟨h0, hall⟩
      refine ⟨?_, fun i hi1 hin => ?_⟩
      · rcases h0 with h0 | h0 | ⟨j', b, h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by simp [h0]))
        · rcases List.mem_cons.mp h1 with h1 | h1
          · simp only [Prod.mk.injEq, true_and] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact Or.inr (Or.inl (by simp [h2]))
          · exact Or.inr (Or.inr ⟨j', b, h1, h2⟩)
      · obtain ⟨j', b, h1, h2⟩ := hall i hi1 hin
        rcases List.mem_cons.mp h1 with h1 | h1
        · simp only [Prod.mk.injEq] at h1
          omega
        · exact ⟨j', b, h1, h2⟩
  | [], c, j, fl => by simp [Cslib.Complexity.DenseSAT.evalIdx, nclauses]
  | [_], c, j, fl => by simp [Cslib.Complexity.DenseSAT.evalIdx, nclauses]

-- Dense CNF-SAT through the literal occurrences.
private theorem sat_iff_lits (w : List Bool) : Cslib.Complexity.DenseSAT.SAT w ↔
    ∃ a : List Bool, ∀ c < nclauses w, ∃ j b, (c, j, b) ∈ lits w 0 0 ∧ a[j]? = some b := by
  have key (a : List Bool) : Cslib.Complexity.DenseSAT.cnfSat
      (Cslib.Complexity.DenseSAT.decodeCNF w) a ↔
      ∀ c < nclauses w, ∃ j b, (c, j, b) ∈ lits w 0 0 ∧ a[j]? = some b := by
    rw [Cslib.Complexity.DenseSAT.decodeCNF, ← Cslib.Complexity.DenseSAT.evalIdx_iff w [] a false
      (by simp [Cslib.Complexity.DenseSAT.clauseSat_nil]), List.length_nil,
      evalIdx_iff_lits a w 0 0 false]
    constructor
    · rintro ⟨h0, hall⟩ c hc
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · rcases h0 with h0 | h0 | h0
        · omega
        · simp at h0
        · exact h0
      · simpa using hall c hc0 hc
    · intro h
      refine ⟨?_, fun i hi1 hin => by simpa using h i hin⟩
      by_cases hn : nclauses w = 0
      · exact Or.inl hn
      · exact Or.inr (Or.inr (h 0 (by omega)))
  exact exists_congr key

private theorem flatMap_sublist_flatMap {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x <+ g x) → l.flatMap f <+ l.flatMap g
  | [], _ => List.Sublist.slnil
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h x List.mem_cons_self).append
      (flatMap_sublist_flatMap fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem isRunString_append {X Y : List ℕ} (hX : IsRunString X) (hY : IsRunString Y)
    (h : ∀ x ∈ X, x ∉ Y) : IsRunString (X ++ Y) := by
  rw [isRunString_iff_occurrencesContiguous] at hX hY ⊢
  intro l hl j hjl i hij hil
  simp only [List.length_append] at hl
  by_cases hlX : l < X.length
  · rw [List.getElem?_append_left hlX, List.getElem?_append_left (by omega)] at hil
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact hX l hlX j hjl i hij hil
  · by_cases hiX : i < X.length
    · exfalso
      rw [List.getElem?_append_left hiX, List.getElem?_append_right (by omega)] at hil
      obtain ⟨x, hx⟩ : ∃ x, X[i]? = some x := ⟨X[i], List.getElem?_eq_getElem hiX⟩
      rw [hx] at hil
      exact h x (List.mem_of_getElem? hx) (List.mem_of_getElem? hil.symm)
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at hil
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      exact hY (l - X.length) (by omega) (j - X.length) (by omega) (i - X.length) (by omega) hil

private theorem isRunString_replicate (n a : ℕ) : IsRunString (List.replicate n a) := by
  simpa using isRunString_replicate_append (W := []) (a := a) n isRunString_nil' List.not_mem_nil

private theorem word_replicate_one : ∀ X : List ℕ, word X (List.replicate X.length 1) = X
  | [] => rfl
  | a :: X => by
    rw [List.length_cons, List.replicate_succ, word, word_replicate_one X]
    rfl

private theorem isRunString_of_nodup {X : List ℕ} (h : X.Nodup) : IsRunString X := by
  rw [← word_replicate_one X]
  exact isRunString_word h _

private theorem isRunString_flatMap {f : ℕ → List ℕ} : ∀ {l : List ℕ},
    (∀ j ∈ l, IsRunString (f j)) → l.Pairwise (fun j j' => ∀ x ∈ f j, x ∉ f j') →
      IsRunString (l.flatMap f)
  | [], _, _ => isRunString_nil'
  | j :: l, h, hp => by
    rw [List.flatMap_cons]
    rw [List.pairwise_cons] at hp
    refine isRunString_append (h j List.mem_cons_self)
      (isRunString_flatMap (fun j' hj' => h j' (List.mem_cons_of_mem _ hj')) hp.2)
      fun x hx hx' => ?_
    obtain ⟨j', hj', hx''⟩ := List.mem_flatMap.mp hx'
    exact hp.1 j' hj' x hx hx''

private theorem sum_ite_eq_range (x : ℕ) : ∀ N,
    ((List.range N).map fun j => if x = j then 1 else 0).sum = if x < N then 1 else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_ite_eq_range x N]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

private theorem sum_length_filter (J : ℕ → ℕ) (N : ℕ) : ∀ m, (∀ c < m, J c < N) →
    ((List.range N).map fun j => ((List.range m).filter fun c => J c = j).length).sum = m
  | 0, _ => by simp
  | m + 1, h => by
    have ih := sum_length_filter J N m fun c hc => h c (by omega)
    have e : ∀ j, ((List.range (m + 1)).filter fun c => J c = j).length =
        ((List.range m).filter fun c => J c = j).length + if J m = j then 1 else 0 := by
      intro j
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases hj : J m = j <;> simp [hj]
    simp only [e, List.sum_map_add, ih, sum_ite_eq_range, h m (by omega), ↓reduceIte]

private theorem filter_map_eq_flatMap (P : ℕ → Bool) (f : ℕ → ℕ) : ∀ l : List ℕ,
    (l.filter P).map f = l.flatMap fun c => if P c then [f c] else []
  | [] => rfl
  | c :: l => by
    rw [List.filter_cons, List.flatMap_cons, ← filter_map_eq_flatMap P f l]
    cases P c <;> simp

private theorem flatMap_const_singleton (v : ℕ) : ∀ l : List ℕ,
    (l.flatMap fun _ => [v]) = List.replicate l.length v
  | [] => rfl
  | c :: l => by
    rw [List.flatMap_cons, flatMap_const_singleton v l, List.length_cons, List.replicate_succ]
    rfl

-- The gadget has a long enough run subsequence when the clauses can be satisfied.
private theorem gadget_of_sat (L : List (ℕ × ℕ × Bool)) (N m : ℕ) (hL : ∀ q ∈ L, q.2.1 < N)
    (h : ∃ a : List Bool, ∀ c < m, ∃ j b, (c, j, b) ∈ L ∧ a[j]? = some b) :
    HasRunSubseqOfLength (gadgetS L N m) (gadgetK N m) := by
  obtain ⟨a, ha⟩ := h
  choose! J B hJ using ha
  set W := sepW N m with hW
  set a' : ℕ → Bool := fun j => (a[j]?).getD false with ha'
  have hB : ∀ c < m, B c = a' (J c) := fun c hc => by simp [a', (hJ c hc).2]
  have hJN : ∀ c < m, J c < N := fun c hc => hL _ (hJ c hc).1
  set cls : ℕ → List ℕ := fun j => ((List.range m).filter fun c => J c = j).map cS with hcls
  set piece : ℕ → Bool → List ℕ :=
    fun j b => if a' j = b then List.replicate (m + 1) (vS j) else cls j with hpiece
  set blk : ℕ → List ℕ := fun j => piece j true ++ List.replicate W (zS (2 * j)) ++
    (piece j false ++ List.replicate W (zS (2 * j + 1))) with hblk
  have hsub : ∀ j b, piece j b <+ region L m j b := by
    intro j b
    simp only [hpiece, region]
    split_ifs with hjb
    · have e : List.replicate m (vS j) = (List.range m).flatMap (fun _ => [vS j]) := by
        rw [flatMap_const_singleton, List.length_range]
      rw [List.replicate_succ, e]
      exact (flatMap_sublist_flatMap fun c _ => List.sublist_append_right _ _).cons_cons _
    · simp only [hcls]
      rw [filter_map_eq_flatMap]
      refine List.Sublist.cons _ (flatMap_sublist_flatMap fun c hc => ?_)
      by_cases hP : J c = j
      · have hc' : c < m := List.mem_range.mp hc
        have hmem : (c, j, !b) ∈ L := by
          have := (hJ c hc').1
          rw [hB c hc', hP] at this
          have hb : a' j = !b := by
            revert hjb
            cases a' j <;> cases b <;> simp
          rwa [hb] at this
        simp [hP, hmem]
      · simp [hP]
  rw [hasRunSubseqOfLength_iff_exists_le]
  refine ⟨(List.range N).flatMap blk, ⟨?_, ?_⟩, ?_⟩
  · exact flatMap_sublist_flatMap fun j _ => ((hsub j true).append (List.Sublist.refl _)).append
      ((hsub j false).append (List.Sublist.refl _))
  · have hclsnd : ∀ j, (cls j).Nodup := fun j =>
      ((List.nodup_range).filter _).map (fun x y hxy => by simp only [cS] at hxy; omega)
    have hpiecerun : ∀ j b, IsRunString (piece j b) := by
      intro j b
      simp only [hpiece]
      split_ifs
      · exact isRunString_replicate _ _
      · exact isRunString_of_nodup (hclsnd j)
    have hmemp : ∀ j b x, x ∈ piece j b → x = vS j ∨ ∃ c, J c = j ∧ x = cS c := by
      intro j b x hx
      simp only [hpiece] at hx
      split_ifs at hx
      · exact Or.inl (List.eq_of_mem_replicate hx)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact Or.inr ⟨c, by simpa using (List.mem_filter.mp hc).2, rfl⟩
    have hdisj : ∀ j, ∀ x ∈ piece j true, x ∉ piece j false := by
      intro j x h1 h2
      simp only [hpiece] at h1 h2
      cases hj : a' j
      · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h1 h2
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp h1
        have := List.eq_of_mem_replicate h2
        simp only [cS, vS] at this
        omega
      · simp only [hj, ↓reduceIte, Bool.true_eq_false] at h1 h2
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp h2
        have := List.eq_of_mem_replicate h1
        simp only [cS, vS] at this
        omega
    have hmemb : ∀ j x, x ∈ blk j → x = vS j ∨ x = zS (2 * j) ∨ x = zS (2 * j + 1) ∨
        ∃ c, J c = j ∧ x = cS c := by
      intro j x hx
      simp only [hblk, List.mem_append] at hx
      rcases hx with (hx | hx) | (hx | hx)
      · rcases hmemp j true x hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl (List.eq_of_mem_replicate hx))
      · rcases hmemp j false x hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl (List.eq_of_mem_replicate hx)))
    refine isRunString_flatMap (fun j _ => ?_) ?_
    · simp only [hblk]
      refine isRunString_append (isRunString_append (hpiecerun j true) (isRunString_replicate _ _)
        fun x hx hx' => ?_) (isRunString_append (hpiecerun j false) (isRunString_replicate _ _)
        fun x hx hx' => ?_) fun x hx hx' => ?_
      · have := List.eq_of_mem_replicate hx'
        rcases hmemp j true x hx with rfl | ⟨c, -, rfl⟩ <;> simp only [vS, cS, zS] at this <;> omega
      · have := List.eq_of_mem_replicate hx'
        rcases hmemp j false x hx with rfl | ⟨c, -, rfl⟩ <;> simp only [vS, cS, zS] at this <;>
          omega
      · rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
        · exact hdisj j x hx hx'
        · have := List.eq_of_mem_replicate hx'
          rcases hmemp j true x hx with rfl | ⟨c, -, rfl⟩ <;> simp only [vS, cS, zS] at this <;>
            omega
        · have := List.eq_of_mem_replicate hx
          rcases hmemp j false x hx' with rfl | ⟨c, -, rfl⟩ <;> simp only [vS, cS, zS] at this <;>
            omega
        · have h1 := List.eq_of_mem_replicate hx
          have h2 := List.eq_of_mem_replicate hx'
          rw [h1] at h2
          simp only [zS] at h2
          omega
    · refine (List.pairwise_lt_range).imp fun {j j'} hjj x hx hx' => ?_
      rcases hmemb j x hx with rfl | rfl | rfl | ⟨c, hc, rfl⟩ <;>
        rcases hmemb j' _ hx' with h | h | h | ⟨c', hc', h⟩ <;>
        simp only [vS, cS, zS] at h <;> (try omega)
      · have : c = c' := by omega
        subst this
        omega
  · have hlen : ∀ j, (blk j).length =
        2 * W + (m + 1) + ((List.range m).filter fun c => J c = j).length := by
      intro j
      simp only [hblk, hpiece, hcls, List.length_append, List.length_replicate]
      cases a' j <;> simp <;> omega
    rw [List.length_flatMap]
    simp only [hlen, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range, sum_length_filter J N m hJN]
    simp only [gadgetK, ← hW]
    nlinarith

-- In a run string, a symbol occurring on both sides of a middle part is the only symbol there.
private theorem eq_of_mem_middle {X Y Z : List ℕ} {x y : ℕ} (h : IsRunString (X ++ Y ++ Z))
    (hx : x ∈ X) (hy : y ∈ Y) (hz : x ∈ Z) : y = x := by
  rw [isRunString_iff_occurrencesContiguous] at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨q, hq, hqx⟩ := List.getElem_of_mem hz
  have e₁ : (X ++ Y ++ Z)[i]? = some X[i] := by
    rw [List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have e₂ : (X ++ Y ++ Z)[X.length + p]? = some Y[p] := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left
      (by omega)]
    simp [List.getElem?_eq_getElem hp]
  have e₃ : (X ++ Y ++ Z)[X.length + Y.length + q]? = some Z[q] := by
    rw [List.getElem?_append_right (by simp), List.getElem?_eq_getElem (by simpa using hq)]
    simp
  have := h (X.length + Y.length + q) (by simp; omega) (X.length + p) (by omega) i (by omega)
    (by rw [e₁, e₃, hqx])
  rw [e₂, e₁] at this
  exact Option.some.inj this

private theorem isRunString_of_append_left {X Y : List ℕ} (h : IsRunString (X ++ Y)) :
    IsRunString X := by
  have := isRunString_reverse (isRunString_of_append (X := Y.reverse)
    (by simpa using isRunString_reverse h))
  simpa using this

private theorem sum_le_sum_map {f g : ℕ → ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (sum_le_sum_map fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sum_lt_sum_map {f g : ℕ → ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, f x ≤ g x) →
    (∃ x ∈ l, f x < g x) → (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: l, h, ⟨y, hy, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    have hle := sum_le_sum_map fun z hz => h z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := sum_lt_sum_map (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨y, hy, hlt⟩
      have := h x List.mem_cons_self
      omega

-- A subsequence of a concatenation over a list without repetitions splits along it.
private theorem exists_pieces {f : ℕ → List ℕ} : ∀ {l : List ℕ}, l.Nodup →
    ∀ {R : List ℕ}, R <+ l.flatMap f → ∃ P : ℕ → List ℕ, R = l.flatMap P ∧ ∀ j ∈ l, P j <+ f j
  | [], _, R, h => ⟨fun _ => [], List.sublist_nil.mp h, by simp⟩
  | j :: l, hl, R, h => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons] at h
    obtain ⟨A, B, rfl, hA, hB⟩ := List.sublist_append_iff.mp h
    obtain ⟨P, rfl, hP⟩ := exists_pieces hl.2 hB
    refine ⟨fun x => if x = j then A else P x, ?_, fun x hx => ?_⟩
    · simp only [List.flatMap_cons, ↓reduceIte]
      congr 1
      refine List.flatMap_congr fun x hx => ?_
      have hxj : x ≠ j := fun h => hl.1 (by rw [← h]; exact hx)
      simp [hxj]
    · rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hA
      · have hxj : x ≠ j := fun h => hl.1 (by rw [← h]; exact hx)
        simpa [hxj] using hP x hx

private theorem range_flatMap_split (P : ℕ → List ℕ) {j N : ℕ} (hj : j < N) :
    (List.range N).flatMap P = (List.range j).flatMap P ++
      (P j ++ (List.range' (j + 1) (N - (j + 1))).flatMap P) := by
  have e : List.range N = List.range j ++ j :: List.range' (j + 1) (N - (j + 1)) := by
    have h := @List.range'_append 0 j (N - (j + 1) + 1) 1
    simp only [Nat.zero_add, Nat.one_mul] at h
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ, h]
    congr 1
    omega
  rw [e, List.flatMap_append, List.flatMap_cons]

private theorem range_split {c m : ℕ} (hc : c < m) :
    List.range m = List.range c ++ c :: List.range' (c + 1) (m - (c + 1)) := by
  have h := @List.range'_append 0 c (m - (c + 1) + 1) 1
  simp only [Nat.zero_add, Nat.one_mul] at h
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ, h]
  congr 1
  omega

private theorem mem_region {L : List (ℕ × ℕ × Bool)} {m j : ℕ} {b : Bool} {x : ℕ}
    (h : x ∈ region L m j b) : x = vS j ∨ ∃ c < m, x = cS c ∧ (c, j, !b) ∈ L := by
  simp only [region, List.mem_cons, List.mem_flatMap, List.mem_append, List.mem_range] at h
  rcases h with h | ⟨c, hc, h | h⟩
  · exact Or.inl h
  · by_cases hm : (c, j, !b) ∈ L
    · simp only [hm, ↓reduceIte, List.mem_singleton] at h
      exact Or.inr ⟨c, hc, h, hm⟩
    · simp [hm] at h
  · exact Or.inl (by simpa using h)

private theorem count_flatMap_slots (v : ℕ) (g : ℕ → List ℕ) (hg : ∀ c, v ∉ g c) :
    ∀ l : List ℕ, (l.flatMap fun c => g c ++ [v]).count v = l.length
  | [] => rfl
  | c :: l => by
    rw [List.flatMap_cons, List.count_append, count_flatMap_slots v g hg l, List.count_append,
      List.count_eq_zero_of_not_mem (hg c), List.length_cons]
    simp only [List.count_singleton_self]
    omega

private theorem count_region_v (L : List (ℕ × ℕ × Bool)) (m j : ℕ) (b : Bool) :
    (region L m j b).count (vS j) = m + 1 := by
  rw [region, List.count_cons_self, count_flatMap_slots, List.length_range]
  intro c
  split_ifs
  · simp only [List.mem_singleton, vS, cS]
    omega
  · simp

private theorem length_region_le (L : List (ℕ × ℕ × Bool)) (m j : ℕ) (b : Bool) :
    (region L m j b).length ≤ 2 * m + 1 := by
  have : ∀ l : List ℕ, (l.flatMap fun c =>
      (if (c, j, !b) ∈ L then [cS c] else []) ++ [vS j]).length ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_append, List.length_cons]
      have : (if (c, j, !b) ∈ L then [cS c] else []).length ≤ 1 := by split_ifs <;> simp
      simp only [List.length_nil, List.length_cons] at this ⊢
      omega
  have := this (List.range m)
  rw [List.length_range] at this
  simp only [region, List.length_cons]
  omega

-- The slots of the clauses before and after `c` hold neither `c` nor anything else but `v_j`.
private theorem region_split {L : List (ℕ × ℕ × Bool)} {m j c : ℕ} {b : Bool} (hc : c < m)
    (hL : (c, j, !b) ∈ L) : ∃ P Q, region L m j b = P ++ [cS c] ++ Q ∧ vS j ∈ P ∧ vS j ∈ Q ∧
      cS c ∉ P ∧ cS c ∉ Q := by
  set g : ℕ → List ℕ := fun c' => (if (c', j, !b) ∈ L then [cS c'] else []) ++ [vS j] with hg
  have hmem : ∀ l : List ℕ, c ∉ l → cS c ∉ l.flatMap g := by
    intro l hl h
    obtain ⟨c', hc', h⟩ := List.mem_flatMap.mp h
    simp only [hg, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · split_ifs at h
      · simp only [List.mem_singleton, cS] at h
        exact hl (by rw [show c = c' by omega]; exact hc')
      · simp at h
    · simp only [cS, vS] at h
      omega
  refine ⟨vS j :: (List.range c).flatMap g, vS j :: (List.range' (c + 1) (m - (c + 1))).flatMap g,
    ?_, List.mem_cons_self, List.mem_cons_self, ?_, ?_⟩
  · simp only [region]
    rw [range_split hc, List.flatMap_append, List.flatMap_cons]
    simp [hg, hL]
  · intro h
    rcases List.mem_cons.mp h with h | h
    · simp only [cS, vS] at h
      omega
    · exact hmem _ (by simp) h
  · intro h
    rcases List.mem_cons.mp h with h | h
    · simp only [cS, vS] at h
      omega
    · exact hmem _ (by simp) h

-- A run subsequence of a region that keeps every `v_j` keeps no clause symbol.
private theorem not_mem_of_count_eq {L : List (ℕ × ℕ × Bool)} {m j : ℕ} {b : Bool} {X : List ℕ}
    (hX : X <+ region L m j b) (hrun : IsRunString X) (hv : X.count (vS j) = m + 1) (c : ℕ) :
    cS c ∉ X := by
  intro hc
  rcases mem_region (hX.subset hc) with h | ⟨c', hc', h, hL⟩
  · simp only [cS, vS] at h
    omega
  · obtain rfl : c = c' := by simp only [cS] at h; omega
    obtain ⟨P, Q, he, hvP, hvQ, hcP, hcQ⟩ := region_split hc' hL
    rw [he] at hX
    obtain ⟨A, XQ, rfl, hA, hXQ⟩ := List.sublist_append_iff.mp hX
    obtain ⟨XP, XY, rfl, hXP, hXY⟩ := List.sublist_append_iff.mp hA
    have hcount := count_region_v L m j b
    rw [he, List.count_append, List.count_append, List.count_singleton] at hcount
    have hne : (cS c == vS j) = false := by simp only [cS, vS, beq_eq_false_iff_ne]; omega
    rw [hne] at hcount
    have hXYv : XY.count (vS j) = 0 := List.count_eq_zero_of_not_mem fun h' => by
      have := List.mem_singleton.mp (hXY.subset h')
      simp only [cS, vS] at this
      omega
    rw [List.count_append, List.count_append, hXYv] at hv
    have h₁ := hXP.count_le (vS j)
    have h₂ := hXQ.count_le (vS j)
    have hP1 : 0 < P.count (vS j) := List.count_pos_iff.mpr hvP
    have hQ1 : 0 < Q.count (vS j) := List.count_pos_iff.mpr hvQ
    have hy : cS c ∈ XY := by
      rcases List.mem_append.mp hc with h' | h'
      · rcases List.mem_append.mp h' with h' | h'
        · exact absurd (hXP.subset h') hcP
        · exact h'
      · exact absurd (hXQ.subset h') hcQ
    have := eq_of_mem_middle hrun (List.count_pos_iff.mp (by omega : 0 < XP.count (vS j))) hy
      (List.count_pos_iff.mp (by omega : 0 < XQ.count (vS j)))
    simp only [cS, vS] at this
    omega

private theorem count_region_c_le (L : List (ℕ × ℕ × Bool)) (m j : ℕ) (b : Bool) (c : ℕ) :
    (region L m j b).count (cS c) ≤ 1 := by
  by_cases hc : cS c ∈ region L m j b
  · rcases mem_region hc with h | ⟨c', hc', h, hL⟩
    · simp only [cS, vS] at h
      omega
    · obtain rfl : c = c' := by simp only [cS] at h; omega
      obtain ⟨P, Q, he, -, -, hcP, hcQ⟩ := region_split hc' hL
      rw [he, List.count_append, List.count_append, List.count_eq_zero_of_not_mem hcP,
        List.count_eq_zero_of_not_mem hcQ]
      simp
  · rw [List.count_eq_zero_of_not_mem hc]
    omega

private theorem sublist_flatMap_of_mem {f : ℕ → List ℕ} {j : ℕ} :
    ∀ {l : List ℕ}, j ∈ l → f j <+ l.flatMap f
  | j' :: l, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap_of_mem h).trans (List.sublist_append_right _ _)

private theorem countP_ne_add_count (z : ℕ) :
    ∀ S : List ℕ, S.countP (fun a => !(a == z)) + S.count z = S.length
  | [] => rfl
  | x :: S => by
    have := countP_ne_add_count z S
    rw [List.countP_cons, List.count_cons, List.length_cons]
    by_cases h : x = z <;> simp [h] <;> omega

private theorem length_add_count_le {R S : List ℕ} {z : ℕ} (hsub : R <+ S) (hz : z ∉ R) :
    R.length + S.count z ≤ S.length := by
  have h1 : R.countP (fun a => !(a == z)) = R.length := List.countP_eq_length.mpr fun a ha => by
    have : a ≠ z := fun h => hz (h ▸ ha)
    simpa using this
  have h2 := hsub.countP_le (p := fun a => !(a == z))
  have h3 := countP_ne_add_count z S
  omega

private theorem mem_block {L : List (ℕ × ℕ × Bool)} {N m j x : ℕ} (h : x ∈ block L N m j) :
    x = vS j ∨ x = zS (2 * j) ∨ x = zS (2 * j + 1) ∨ ∃ c < m, x = cS c := by
  simp only [block, List.mem_append, List.mem_replicate] at h
  rcases h with (h | ⟨-, h⟩) | (h | ⟨-, h⟩)
  · rcases mem_region h with h | ⟨c, hc, h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc, h⟩))
  · exact Or.inr (Or.inl h)
  · rcases mem_region h with h | ⟨c, hc, h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc, h⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem sum_le_one_of_unique {f : ℕ → ℕ} : ∀ {l : List ℕ}, l.Nodup →
    (∀ x ∈ l, f x ≤ 1) → (∀ x ∈ l, ∀ y ∈ l, f x ≠ 0 → f y ≠ 0 → x = y) → (l.map f).sum ≤ 1
  | [], _, _, _ => by simp
  | x :: l, hl, h1, hu => by
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : f x = 0
    · rw [hx, Nat.zero_add]
      exact sum_le_one_of_unique hl.2 (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
        fun y hy z hz => hu y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)
    · have h0 : (l.map f).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro n hn
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
        by_contra hy0
        exact hl.1 ((hu x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hx hy0) ▸ hy)
      rw [h0]
      exact h1 x List.mem_cons_self

-- A long enough run subsequence of the gadget gives a satisfying assignment.
private theorem sat_of_gadget (L : List (ℕ × ℕ × Bool)) (N m : ℕ)
    (h : HasRunSubseqOfLength (gadgetS L N m) (gadgetK N m)) :
    ∃ a : List Bool, ∀ c < m, ∃ j b, (c, j, b) ∈ L ∧ a[j]? = some b := by
  obtain ⟨R, ⟨hsub, hrun⟩, hlen⟩ := h
  set W := sepW N m with hW
  have hWdef : W = N * (4 * m + 2) + 1 := rfl
  have hSlen : (gadgetS L N m).length ≤ N * (2 * W + 2 * (2 * m + 1)) := by
    rw [gadgetS, List.length_flatMap]
    have := sum_le_sum_map (l := List.range N) (f := fun j => (block L N m j).length)
      (g := fun _ => 2 * W + 2 * (2 * m + 1)) fun j _ => by
        simp only [block, List.length_append, List.length_replicate]
        have h1 := length_region_le L m j true
        have h2 := length_region_le L m j false
        omega
    simpa [List.map_const', List.sum_replicate, smul_eq_mul] using this
  -- every separator occurs in R
  have hsep : ∀ j < N, zS (2 * j) ∈ R ∧ zS (2 * j + 1) ∈ R := by
    have key : ∀ j < N, ∀ z, z = zS (2 * j) ∨ z = zS (2 * j + 1) → z ∈ R := by
      intro j hj z hz
      by_contra hzR
      have h1 := length_add_count_le hsub hzR
      have h2 : W ≤ (gadgetS L N m).count z := by
        have hrep : List.replicate W z <+ gadgetS L N m := by
          refine List.Sublist.trans ?_ (sublist_flatMap_of_mem (List.mem_range.mpr hj))
          rcases hz with rfl | rfl
          · exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
          · exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
        simpa using hrep.count_le z
      rw [hlen] at h1
      simp only [gadgetK, ← hW] at h1
      nlinarith
    exact fun j hj => ⟨key j hj _ (Or.inl rfl), key j hj _ (Or.inr rfl)⟩
  obtain ⟨P, hRP, hP⟩ := exists_pieces List.nodup_range hsub
  have hPrun : ∀ j < N, IsRunString (P j) := by
    intro j hj
    have hr := hrun
    rw [hRP, range_flatMap_split P hj] at hr
    exact isRunString_of_append_left (isRunString_of_append hr)
  have hmemR : ∀ x, x ∈ R ↔ ∃ j < N, x ∈ P j := by
    intro x
    rw [hRP, List.mem_flatMap]
    simp
  have hsplit : ∀ j < N, ∃ X1 Y1 X2 Y2 : List ℕ, P j = X1 ++ Y1 ++ (X2 ++ Y2) ∧
      X1 <+ region L m j true ∧ Y1 <+ List.replicate W (zS (2 * j)) ∧
      X2 <+ region L m j false ∧ Y2 <+ List.replicate W (zS (2 * j + 1)) := by
    intro j hj
    have h := hP j (List.mem_range.mpr hj)
    simp only [block] at h
    obtain ⟨A, B, hAB, hA, hB⟩ := List.sublist_append_iff.mp h
    obtain ⟨X1, Y1, rfl, h1, h2⟩ := List.sublist_append_iff.mp hA
    obtain ⟨X2, Y2, rfl, h3, h4⟩ := List.sublist_append_iff.mp hB
    exact ⟨X1, Y1, X2, Y2, hAB, h1, h2, h3, h4⟩
  choose! X1 Y1 X2 Y2 hPe hX1 hY1 hX2 hY2 using hsplit
  have hY1z : ∀ j < N, ∀ x ∈ Y1 j, x = zS (2 * j) := fun j hj x hx =>
    List.eq_of_mem_replicate ((hY1 j hj).subset hx)
  have hY2z : ∀ j < N, ∀ x ∈ Y2 j, x = zS (2 * j + 1) := fun j hj x hx =>
    List.eq_of_mem_replicate ((hY2 j hj).subset hx)
  have hsepY : ∀ j < N, zS (2 * j) ∈ Y1 j ∧ zS (2 * j + 1) ∈ Y2 j := by
    intro j hj
    have hblk : ∀ x, x = zS (2 * j) ∨ x = zS (2 * j + 1) → x ∈ R → x ∈ P j := by
      intro x hx hxR
      obtain ⟨j', hj', h1⟩ := (hmemR x).mp hxR
      have e : j' = j := by
        rcases mem_block ((hP j' (List.mem_range.mpr hj')).subset h1) with h | h | h | ⟨c, -, h⟩ <;>
          rcases hx with rfl | rfl <;> simp only [vS, zS, cS] at h <;> omega
      exact e ▸ h1
    have h1 := hblk _ (Or.inl rfl) (hsep j hj).1
    have h2 := hblk _ (Or.inr rfl) (hsep j hj).2
    rw [hPe j hj] at h1 h2
    simp only [List.mem_append] at h1 h2
    constructor
    · rcases h1 with (h | h) | (h | h)
      · rcases mem_region ((hX1 j hj).subset h) with h' | ⟨c, -, h', -⟩ <;>
          simp only [vS, zS, cS] at h' <;> omega
      · exact h
      · rcases mem_region ((hX2 j hj).subset h) with h' | ⟨c, -, h', -⟩ <;>
          simp only [vS, zS, cS] at h' <;> omega
      · have := hY2z j hj _ h
        simp only [zS] at this
        omega
    · rcases h2 with (h | h) | (h | h)
      · rcases mem_region ((hX1 j hj).subset h) with h' | ⟨c, -, h', -⟩ <;>
          simp only [vS, zS, cS] at h' <;> omega
      · have := hY1z j hj _ h
        simp only [zS] at this
        omega
      · rcases mem_region ((hX2 j hj).subset h) with h' | ⟨c, -, h', -⟩ <;>
          simp only [vS, zS, cS] at h' <;> omega
      · exact h
  -- counts of `v_j`
  have hY1v : ∀ j < N, ∀ x, x ∈ Y1 j → x % 3 = 2 := fun j hj x hx => by
    rw [hY1z j hj x hx]; simp only [zS]; omega
  have hY2v : ∀ j < N, ∀ x, x ∈ Y2 j → x % 3 = 2 := fun j hj x hx => by
    rw [hY2z j hj x hx]; simp only [zS]; omega
  have hvsplit : ∀ j < N, (P j).count (vS j) = (X1 j).count (vS j) + (X2 j).count (vS j) := by
    intro j hj
    have hy1 : (Y1 j).count (vS j) = 0 := List.count_eq_zero_of_not_mem fun h => by
      have := hY1v j hj _ h
      simp only [vS] at this
      omega
    have hy2 : (Y2 j).count (vS j) = 0 := List.count_eq_zero_of_not_mem fun h => by
      have := hY2v j hj _ h
      simp only [vS] at this
      omega
    rw [hPe j hj, List.count_append, List.count_append, List.count_append, hy1, hy2]
    omega
  have hvone : ∀ j < N, (X1 j).count (vS j) = 0 ∨ (X2 j).count (vS j) = 0 := by
    intro j hj
    by_contra hc
    push Not at hc
    have hr := hPrun j hj
    rw [hPe j hj] at hr
    have := eq_of_mem_middle hr (List.count_pos_iff.mp (Nat.pos_of_ne_zero hc.1)) (hsepY j hj).1
      (List.mem_append_left _ (List.count_pos_iff.mp (Nat.pos_of_ne_zero hc.2)))
    simp only [vS, zS] at this
    omega
  have hvle : ∀ j < N, (P j).count (vS j) ≤ m + 1 := by
    intro j hj
    rw [hvsplit j hj]
    have h1 := (hX1 j hj).count_le (vS j)
    have h2 := (hX2 j hj).count_le (vS j)
    rw [count_region_v] at h1 h2
    rcases hvone j hj with h | h <;> omega
  -- lengths of the pieces
  have hlenX : ∀ (b : Bool) (j : ℕ) (X : List ℕ), X <+ region L m j b →
      X.length = X.count (vS j) + X.countP (fun x => x % 3 == 1) := by
    intro b j X hX
    rw [List.length_eq_countP_add_countP (fun x => x % 3 == 1), Nat.add_comm]
    congr 1
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro x hx
    rcases mem_region (hX.subset hx) with rfl | ⟨c, -, rfl, -⟩
    · have h1 : ¬ (vS j % 3 = 1) := by simp only [vS]; omega
      simp [h1]
    · have h1 : cS c % 3 = 1 := by simp only [cS]; omega
      have h2 : cS c ≠ vS j := by simp only [cS, vS]; omega
      simp [h1, h2]
  have hclY : ∀ (Y : List ℕ), (∀ x ∈ Y, x % 3 = 2) → Y.countP (fun x => x % 3 == 1) = 0 :=
    fun Y hY => List.countP_eq_zero.mpr fun x hx => by have := hY x hx; simp; omega
  have hpiece : ∀ j < N, (P j).length ≤
      2 * W + (P j).count (vS j) + (P j).countP (fun x => x % 3 == 1) := by
    intro j hj
    have e1 := hlenX true j (X1 j) (hX1 j hj)
    have e2 := hlenX false j (X2 j) (hX2 j hj)
    have l1 := (hY1 j hj).length_le
    have l2 := (hY2 j hj).length_le
    simp only [List.length_replicate] at l1 l2
    have c1 := hclY (Y1 j) (hY1v j hj)
    have c2 := hclY (Y2 j) (hY2v j hj)
    rw [hvsplit j hj, hPe j hj]
    simp only [List.length_append, List.countP_append]
    omega
  -- clause symbols
  have hcPle : ∀ j < N, ∀ c, (P j).count (cS c) ≤ 1 := by
    intro j hj c
    have r1 := ((hX1 j hj).count_le (cS c)).trans (count_region_c_le L m j true c)
    have r2 := ((hX2 j hj).count_le (cS c)).trans (count_region_c_le L m j false c)
    have y1 : (Y1 j).count (cS c) = 0 := List.count_eq_zero_of_not_mem fun h => by
      have := hY1v j hj _ h
      simp only [cS] at this
      omega
    have y2 : (Y2 j).count (cS c) = 0 := List.count_eq_zero_of_not_mem fun h => by
      have := hY2v j hj _ h
      simp only [cS] at this
      omega
    rw [hPe j hj, List.count_append, List.count_append, List.count_append, y1, y2]
    by_contra hc
    have hpos1 : 0 < (X1 j).count (cS c) := by omega
    have hpos2 : 0 < (X2 j).count (cS c) := by omega
    have hr := hPrun j hj
    rw [hPe j hj] at hr
    have := eq_of_mem_middle hr (List.count_pos_iff.mp hpos1) (hsepY j hj).1
      (List.mem_append_left _ (List.count_pos_iff.mp hpos2))
    simp only [cS, zS] at this
    omega
  have hcross : ∀ c j j', j < N → j' < N → j < j' → cS c ∈ P j → cS c ∉ P j' := by
    intro c j j' hj hj' hjj h1 h2
    have hr := hrun
    rw [hRP, range_flatMap_split P hj, hPe j hj] at hr
    have hc' : cS c ∈ X1 j ++ Y1 j ++ X2 j := by
      rw [hPe j hj] at h1
      simp only [List.mem_append] at h1 ⊢
      rcases h1 with (h | h) | (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · have := hY2v j hj _ h
        simp only [cS] at this
        omega
    have hsuf : cS c ∈ (List.range' (j + 1) (N - (j + 1))).flatMap P :=
      List.mem_flatMap.mpr ⟨j', by simp; omega, h2⟩
    have := eq_of_mem_middle (X := (List.range j).flatMap P ++ (X1 j ++ Y1 j ++ X2 j))
      (Y := Y2 j) (Z := (List.range' (j + 1) (N - (j + 1))).flatMap P)
      (by simpa only [List.append_assoc] using hr) (List.mem_append_right _ hc') (hsepY j hj).2 hsuf
    simp only [cS, zS] at this
    omega
  have hcRle : ∀ c, R.count (cS c) ≤ 1 := by
    intro c
    rw [hRP, List.count_flatMap]
    refine sum_le_one_of_unique List.nodup_range (fun j hj => hcPle j (List.mem_range.mp hj) c)
      fun x hx y hy h1 h2 => ?_
    simp only [Function.comp_apply] at h1 h2
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact absurd (List.count_pos_iff.mp (Nat.pos_of_ne_zero h2))
        (hcross c x y hx' hy' hxy (List.count_pos_iff.mp (Nat.pos_of_ne_zero h1)))
    · rfl
    · exact absurd (List.count_pos_iff.mp (Nat.pos_of_ne_zero h1))
        (hcross c y x hy' hx' hxy (List.count_pos_iff.mp (Nat.pos_of_ne_zero h2)))
  -- the clause symbols of `R` are distinct clauses `c < m`
  have hfilt : ∀ x ∈ R.filter (fun x => x % 3 == 1), x ∈ (List.range m).map cS := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases mem_block (show x ∈ block L N m _ from (hP _ (List.mem_range.mpr
      ((hmemR x).mp hx.1).choose_spec.1)).subset ((hmemR x).mp hx.1).choose_spec.2) with
      h | h | h | ⟨c, hc, h⟩
    · have := hx.2
      rw [h] at this
      simp only [vS, beq_iff_eq] at this
      omega
    · have := hx.2
      rw [h] at this
      simp only [zS, beq_iff_eq] at this
      omega
    · have := hx.2
      rw [h] at this
      simp only [zS, beq_iff_eq] at this
      omega
    · exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, h.symm⟩
  have hnd : (R.filter (fun x => x % 3 == 1)).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x
    by_cases hx : x ∈ R.filter (fun x => x % 3 == 1)
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp (hfilt x hx)
      exact ((List.filter_sublist (l := R)).count_le _).trans (hcRle c)
    · rw [List.count_eq_zero_of_not_mem hx]
      omega
  have hsubp := hnd.subperm hfilt
  have hclR : R.countP (fun x => x % 3 == 1) ≤ m := by
    rw [List.countP_eq_length_filter]
    simpa using hsubp.length_le
  -- tightness
  have hsumlen : R.length = ((List.range N).map fun j => (P j).length).sum := by
    rw [hRP, List.length_flatMap]
  have hsumcl : R.countP (fun x => x % 3 == 1) =
      ((List.range N).map fun j => (P j).countP (fun x => x % 3 == 1)).sum := by
    rw [hRP, List.countP_flatMap]
    rfl
  have hbound : R.length ≤ ((List.range N).map fun j =>
      2 * W + (m + 1) + (P j).countP (fun x => x % 3 == 1)).sum := by
    rw [hsumlen]
    exact sum_le_sum_map fun j hj => (hpiece j (List.mem_range.mp hj)).trans
      (by have := hvle j (List.mem_range.mp hj); omega)
  rw [List.sum_map_add, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
    ← hsumcl, hlen] at hbound
  simp only [gadgetK, ← hW] at hbound
  have hvfull : ∀ j < N, (P j).count (vS j) = m + 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨j₀, hj₀, hne⟩ := hc
    have hlt : R.length < ((List.range N).map fun j =>
        2 * W + (m + 1) + (P j).countP (fun x => x % 3 == 1)).sum := by
      rw [hsumlen]
      refine sum_lt_sum_map (fun j hj => (hpiece j (List.mem_range.mp hj)).trans
        (by have := hvle j (List.mem_range.mp hj); omega)) ⟨j₀, List.mem_range.mpr hj₀, ?_⟩
      have := hpiece j₀ hj₀
      have := hvle j₀ hj₀
      omega
    rw [List.sum_map_add, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
      ← hsumcl, hlen] at hlt
    simp only [gadgetK, ← hW] at hlt
    nlinarith
  have hclm : R.countP (fun x => x % 3 == 1) = m := by
    nlinarith
  have hcall : ∀ c < m, cS c ∈ R := by
    intro c hc
    have hperm := hsubp.perm_of_length_le (by
      rw [List.length_map, List.length_range, ← List.countP_eq_length_filter, hclm])
    have := hperm.symm.subset (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
    exact (List.mem_filter.mp this).1
  -- the assignment: `x_j` is true when the first region of `j` keeps every `v_j`
  refine ⟨(List.range N).map fun j => decide ((X1 j).count (vS j) = m + 1), fun c hc => ?_⟩
  obtain ⟨j, hj, hcj⟩ := (hmemR _).mp (hcall c hc)
  have hrj := hPrun j hj
  rw [hPe j hj] at hrj
  have hX1run : IsRunString (X1 j) := isRunString_of_append_left (isRunString_of_append_left hrj)
  have hX2run : IsRunString (X2 j) := isRunString_of_append_left (isRunString_of_append hrj)
  have hget : ((List.range N).map fun j => decide ((X1 j).count (vS j) = m + 1))[j]? =
      some (decide ((X1 j).count (vS j) = m + 1)) := by
    simp [hj]
  rw [hPe j hj] at hcj
  simp only [List.mem_append] at hcj
  rcases hcj with (h | h) | (h | h)
  · rcases mem_region ((hX1 j hj).subset h) with h' | ⟨c', -, h', hL'⟩
    · simp only [vS, cS] at h'
      omega
    · obtain rfl : c = c' := by simp only [cS] at h'; omega
      refine ⟨j, false, by simpa using hL', ?_⟩
      rw [hget]
      have : (X1 j).count (vS j) ≠ m + 1 := fun he => not_mem_of_count_eq (hX1 j hj) hX1run he c h
      simp [this]
  · have := hY1v j hj _ h
    simp only [cS] at this
    omega
  · rcases mem_region ((hX2 j hj).subset h) with h' | ⟨c', -, h', hL'⟩
    · simp only [vS, cS] at h'
      omega
    · obtain rfl : c = c' := by simp only [cS] at h'; omega
      refine ⟨j, true, by simpa using hL', ?_⟩
      rw [hget]
      have h2 : (X2 j).count (vS j) ≠ m + 1 := fun he =>
        not_mem_of_count_eq (hX2 j hj) hX2run he c h
      have hsum := hvfull j hj
      rw [hvsplit j hj] at hsum
      have h1 : (X1 j).count (vS j) = m + 1 := by rcases hvone j hj with h0 | h0 <;> omega
      simp [h1]
  · have := hY2v j hj _ h
    simp only [cS] at this
    omega

/-! ### Raw polynomial time of the gadget -/

private abbrev LitState := ℕ × ℕ × List Bool × List (ℕ × ℕ × Bool)

-- One bit of the scan `(c, j, pend, acc)`: `pend` holds the first bit of a pair, if any.
private def litStep (x : LitState × Bool) : LitState :=
  if x.1.2.2.1.isEmpty then (x.1.1, x.1.2.1, [x.2], x.1.2.2.2)
  else if x.1.2.2.1.headD false then
    (x.1.1, x.1.2.1 + 1, [], x.1.2.2.2 ++ [(x.1.1, x.1.2.1, !x.2)])
  else if x.2 then (x.1.1, x.1.2.1 + 1, [], x.1.2.2.2) else (x.1.1 + 1, 0, [], x.1.2.2.2)

private theorem foldl_litStep : ∀ (r : List Bool) (c j : ℕ) (acc : List (ℕ × ℕ × Bool)),
    (r.foldl (fun s b => litStep (s, b)) (c, j, [], acc)).1 = c + nclauses r ∧
    (r.foldl (fun s b => litStep (s, b)) (c, j, [], acc)).2.2.2 = acc ++ lits r c j
  | false :: false :: r, c, j, acc => by
    have e : (false :: false :: r).foldl (fun s b => litStep (s, b)) (c, j, [], acc) =
        r.foldl (fun s b => litStep (s, b)) (c + 1, 0, [], acc) := rfl
    obtain ⟨h₁, h₂⟩ := foldl_litStep r (c + 1) 0 acc
    rw [e, h₁, h₂]
    exact ⟨by simp only [nclauses]; omega, by simp only [lits]⟩
  | false :: true :: r, c, j, acc => by
    have e : (false :: true :: r).foldl (fun s b => litStep (s, b)) (c, j, [], acc) =
        r.foldl (fun s b => litStep (s, b)) (c, j + 1, [], acc) := rfl
    obtain ⟨h₁, h₂⟩ := foldl_litStep r c (j + 1) acc
    rw [e, h₁, h₂]
    exact ⟨by simp [nclauses], by simp [lits]⟩
  | true :: s :: r, c, j, acc => by
    have e : (true :: s :: r).foldl (fun s b => litStep (s, b)) (c, j, [], acc) =
        r.foldl (fun s b => litStep (s, b)) (c, j + 1, [], acc ++ [(c, j, !s)]) := rfl
    obtain ⟨h₁, h₂⟩ := foldl_litStep r c (j + 1) (acc ++ [(c, j, !s)])
    rw [e, h₁, h₂]
    exact ⟨by simp [nclauses], by simp [lits]⟩
  | [], c, j, acc => by simp [nclauses, lits]
  | [x], c, j, acc => by
    have e : [x].foldl (fun s b => litStep (s, b)) (c, j, [], acc) = (c, j, [x], acc) := rfl
    rw [e]
    simp [nclauses, lits]

private theorem nclauses_le : ∀ r : List Bool, nclauses r ≤ r.length
  | false :: false :: r => by have := nclauses_le r; simp only [nclauses, List.length_cons]; omega
  | false :: true :: r => by have := nclauses_le r; simp only [nclauses, List.length_cons]; omega
  | true :: _ :: r => by have := nclauses_le r; simp only [nclauses, List.length_cons]; omega
  | [] => le_rfl
  | [_] => by simp [nclauses]

private theorem size_add_le_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

private theorem length_encode_litState (t : LitState) : (bitEncode t).length =
    2 * t.1.size + 1 + (2 * t.2.1.size + 1 + (2 * (bitEncode t.2.2.1).length + 1 +
      (bitEncode t.2.2.2).length)) := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_prod,
    List.length_append, length_delimit, PolyRaw.encode_prod, List.length_append, length_delimit,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode]

private theorem litStep_bound (t : LitState) (x : Bool) (M : ℕ) (hc : t.1 ≤ M) (hj : t.2.1 ≤ M) :
    (litStep (t, x)).1 ≤ t.1 + 1 ∧ (litStep (t, x)).2.1 ≤ t.2.1 + 1 ∧
      (bitEncode (litStep (t, x)).2.2.1).length ≤ 3 ∧
      (bitEncode (litStep (t, x)).2.2.2).length ≤
        (bitEncode t.2.2.2).length + (8 * M.size + 7) := by
  obtain ⟨c, j, pend, acc⟩ := t
  simp only at hc hj
  have hsc := Nat.size_le_size hc
  have hsj := Nat.size_le_size hj
  unfold litStep
  simp only
  split_ifs
  · simp [PolyRaw.encode_cons, PolyRaw.encode_bool, PolyRaw.encode_nil, length_delimit]
  · refine ⟨by dsimp only; omega, by dsimp only; omega, by simp [PolyRaw.encode_nil], ?_⟩
    rw [PolyRaw.encode_append, List.length_append, PolyRaw.encode_cons, PolyRaw.encode_nil,
      List.length_append, length_delimit, PolyRaw.encode_prod, List.length_append, length_delimit,
      PolyRaw.encode_prod, List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode, PolyRaw.encode_bool]
    simp only [List.length_nil, List.length_singleton]
    omega
  · simp [PolyRaw.encode_nil]
  · simp [PolyRaw.encode_nil]

private theorem foldl_litStep_bound : ∀ (r : List Bool) (t : LitState) (M : ℕ),
    t.1 + r.length ≤ M → t.2.1 + r.length ≤ M →
    (r.foldl (fun s b => litStep (s, b)) t).1 ≤ t.1 + r.length ∧
    (r.foldl (fun s b => litStep (s, b)) t).2.1 ≤ t.2.1 + r.length ∧
    (bitEncode (r.foldl (fun s b => litStep (s, b)) t).2.2.1).length ≤
      max (bitEncode t.2.2.1).length 3 ∧
    (bitEncode (r.foldl (fun s b => litStep (s, b)) t).2.2.2).length ≤
      (bitEncode t.2.2.2).length + r.length * (8 * M.size + 7)
  | [], t, M, _, _ => by simp
  | x :: r, t, M, hc, hj => by
    simp only [List.length_cons] at hc hj
    obtain ⟨s₁, s₂, s₃, s₄⟩ := litStep_bound t x M (by omega) (by omega)
    obtain ⟨i₁, i₂, i₃, i₄⟩ := foldl_litStep_bound r (litStep (t, x)) M (by omega) (by omega)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [Nat.succ_mul]
    omega

private theorem polyRaw_litFold : PolyRaw (fun p : LitState × List Bool =>
    p.2.foldl (fun s b => litStep (s, b)) p.1) := by
  have h0 : PolyRaw (fun x : LitState × Bool => x.1) := PolyRaw.fst
  have hc : PolyRaw (fun x : LitState × Bool => x.1.1) := PolyRaw.comp h0 PolyRaw.fst
  have h1 : PolyRaw (fun x : LitState × Bool => x.1.2) := PolyRaw.comp h0 PolyRaw.snd
  have hj : PolyRaw (fun x : LitState × Bool => x.1.2.1) :=
    PolyRaw.comp (g := fun y : ℕ × List Bool × List (ℕ × ℕ × Bool) => y.1) h1 PolyRaw.fst
  have h2 : PolyRaw (fun x : LitState × Bool => x.1.2.2) :=
    PolyRaw.comp (g := fun y : ℕ × List Bool × List (ℕ × ℕ × Bool) => y.2) h1 PolyRaw.snd
  have hpend : PolyRaw (fun x : LitState × Bool => x.1.2.2.1) :=
    PolyRaw.comp (g := fun y : List Bool × List (ℕ × ℕ × Bool) => y.1) h2 PolyRaw.fst
  have hacc : PolyRaw (fun x : LitState × Bool => x.1.2.2.2) :=
    PolyRaw.comp (g := fun y : List Bool × List (ℕ × ℕ × Bool) => y.2) h2 PolyRaw.snd
  have hx : PolyRaw (fun x : LitState × Bool => x.2) := PolyRaw.snd
  have hhead : PolyRaw (fun x : LitState × Bool => x.1.2.2.1.headD false) :=
    PolyRaw.comp (g := fun l : List Bool => l.headD false) hpend
      ⟨fun y => [(unframeBits y).headD false], polyBit (polyHead polyBlocks_unframe), fun l => by
        change [(unframeBits (bitEncode l)).headD false] = bitEncode (l.headD false)
        rw [unframeBits_encode, PolyRaw.encode_bool]⟩
  have hstep : PolyRaw litStep := by
    refine PolyRaw.ite (PolyRaw.comp hpend polyRaw_isEmpty)
      (PolyRaw.pair hc (PolyRaw.pair hj (PolyRaw.pair (PolyRaw.singleton hx) hacc)))
      (PolyRaw.ite hhead
        (PolyRaw.pair hc (PolyRaw.pair (PolyRaw.comp hj PolyRaw.succ) (PolyRaw.pair PolyRaw.nil
          (PolyRaw.append hacc (PolyRaw.singleton (PolyRaw.pair hc (PolyRaw.pair hj
            (polyRaw_not hx))))))))
        (PolyRaw.ite hx
          (PolyRaw.pair hc (PolyRaw.pair (PolyRaw.comp hj PolyRaw.succ)
            (PolyRaw.pair PolyRaw.nil hacc)))
          (PolyRaw.pair (PolyRaw.comp hc PolyRaw.succ) (PolyRaw.pair (PolyRaw.const 0)
            (PolyRaw.pair PolyRaw.nil hacc)))))
  refine PolyRaw.foldl hstep (60 * Polynomial.X ^ 2 + 60 * Polynomial.X + 60) fun t r => ?_
  obtain ⟨M, hMdef⟩ : ∃ M, M = t.1 + t.2.1 + r.length := ⟨_, rfl⟩
  obtain ⟨i₁, i₂, i₃, i₄⟩ := foldl_litStep_bound r t M (by omega) (by omega)
  have hM : M.size ≤ t.1.size + t.2.1.size + 1 + r.length := by
    have h1 := size_add_le' (t.1 + t.2.1) r.length
    have h2 := size_add_le_add t.1 t.2.1
    rw [← hMdef] at h1
    omega
  have hs1 := Nat.size_le_size i₁
  have hs2 := Nat.size_le_size i₂
  have hs1' : (t.1 + r.length).size ≤ M.size := Nat.size_le_size (by omega)
  have hs2' : (t.2.1 + r.length).size ≤ M.size := Nat.size_le_size (by omega)
  rw [length_encode_litState]
  have ex : (bitEncode (t, r)).length = 2 * (bitEncode t).length + 1 + (bitEncode r).length := by
    rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  have et := length_encode_litState t
  have hrl : r.length ≤ (bitEncode r).length := PolyRaw.length_le_encode_list r
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  rw [ex]
  set X := 2 * (bitEncode t).length + 1 + (bitEncode r).length
  have hX1 : M.size ≤ X := by omega
  have hX2 : r.length ≤ X := by omega
  have hX3 : (bitEncode t.2.2.2).length + (bitEncode t.2.2.1).length ≤ X := by omega
  have := Nat.mul_le_mul hX2 (show 8 * M.size + 7 ≤ 8 * X + 7 by omega)
  have hmax : max (bitEncode t.2.2.1).length 3 ≤ X + 3 := by omega
  nlinarith

private theorem polyRaw_lits : PolyRaw (fun w : List Bool => lits w 0 0) := by
  refine (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair (PolyRaw.const ((0, 0, [], []) : LitState))
    PolyRaw.id) polyRaw_litFold) (PolyRaw.comp PolyRaw.snd (PolyRaw.comp PolyRaw.snd
      PolyRaw.snd))).congr fun w => ?_
  simpa using (foldl_litStep w 0 0 []).2

private theorem polyRaw_nclauses : PolyRaw (fun w : List Bool => nclauses w) := by
  refine (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair (PolyRaw.const ((0, 0, [], []) : LitState))
    PolyRaw.id) polyRaw_litFold) PolyRaw.fst).congr fun w => ?_
  simpa using (foldl_litStep w 0 0 []).1

private theorem length_le_encode_ctx (q : List Bool × ℕ) : q.1.length ≤ (bitEncode q).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  have := PolyRaw.length_le_encode_list q.1
  omega

private theorem polyRaw_gadget : PolyRaw (fun w : List Bool =>
    (gadgetS (lits w 0 0) w.length (nclauses w), gadgetK w.length (nclauses w))) := by
  have hN : PolyRaw (fun w : List Bool => w.length) := PolyRaw.length
  have hm := polyRaw_nclauses
  have hWw : PolyRaw (fun w : List Bool => sepW w.length (nclauses w)) :=
    (PolyRaw.natAdd (PolyRaw.natMul hN (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hm)
      (PolyRaw.const 2))) (PolyRaw.const 1)).congr fun w => rfl
  have hK : PolyRaw (fun w : List Bool => gadgetK w.length (nclauses w)) :=
    (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) hN) hWw)
      (PolyRaw.natMul hN (PolyRaw.natAdd hm (PolyRaw.const 1)))) hm).congr fun w => rfl
  have hq2 : PolyRaw (fun q : List Bool × ℕ => q.2) := PolyRaw.snd
  have hvq : PolyRaw (fun q : List Bool × ℕ => vS q.2) :=
    (PolyRaw.natMul (PolyRaw.const 3) hq2).congr fun q => rfl
  have hrange : PolyRaw (fun q : List Bool × ℕ => List.range (nclauses q.1)) :=
    PolyRaw.range (PolyRaw.comp (g := fun w : List Bool => nclauses w) PolyRaw.fst hm)
      Polynomial.X fun q => by
      have h1 := nclauses_le q.1
      have h2 := length_le_encode_ctx q
      simp only [Polynomial.eval_X]
      omega
  have hmemtest (b : Bool) : PolyRaw (fun r : (List Bool × ℕ) × ℕ =>
      decide ((r.2, r.1.2, !b) ∈ lits r.1.1 0 0)) := by
    have hlits : PolyRaw (fun r : (List Bool × ℕ) × ℕ => lits r.1.1 0 0) :=
      PolyRaw.comp (g := fun w : List Bool => lits w 0 0) (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
        polyRaw_lits
    have heq : PolyRaw (fun z : ((List Bool × ℕ) × ℕ) × (ℕ × ℕ × Bool) =>
        decide (z.2 = (z.1.2, z.1.1.2, !b))) := by
      have e1 : PolyRaw (fun z : ((List Bool × ℕ) × ℕ) × (ℕ × ℕ × Bool) =>
          decide (z.2.1 = z.1.2)) :=
        PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
          (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natEq
      have e2 : PolyRaw (fun z : ((List Bool × ℕ) × ℕ) × (ℕ × ℕ × Bool) =>
          decide (z.2.2.1 = z.1.1.2)) :=
        PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (g := fun t : ℕ × ℕ × Bool => t.2.1) PolyRaw.snd
          (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) (PolyRaw.comp
            (g := fun r : (List Bool × ℕ) × ℕ => r.1.2) PolyRaw.fst
            (PolyRaw.comp PolyRaw.fst PolyRaw.snd))) PolyRaw.natEq
      have e3 : PolyRaw (fun z : ((List Bool × ℕ) × ℕ) × (ℕ × ℕ × Bool) => z.2.2.2 == !b) :=
        PolyRaw.boolOp (fun u v => u == v)
          (PolyRaw.comp (g := fun t : ℕ × ℕ × Bool => t.2.2) PolyRaw.snd
            (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) (PolyRaw.const (!b))
      refine (PolyRaw.boolOp (fun u v => u && v) e1
        (PolyRaw.boolOp (fun u v => u && v) e2 e3)).congr fun z => ?_
      obtain ⟨r, c, j, b'⟩ := z
      by_cases h1 : c = r.2 <;> by_cases h2 : j = r.1.2 <;> cases b' <;> cases b <;> simp [h1, h2]
    refine (polyRaw_any (h := fun r : (List Bool × ℕ) × ℕ => lits r.1.1 0 0)
      (p := fun r t => decide (t = (r.2, r.1.2, !b))) hlits heq).congr fun r => ?_
    show ((lits r.1.1 0 0).any fun t => decide (t = (r.2, r.1.2, !b))) =
      decide ((r.2, r.1.2, !b) ∈ lits r.1.1 0 0)
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    simp
  have hslot (b : Bool) : PolyRaw (fun r : (List Bool × ℕ) × ℕ =>
      (if (r.2, r.1.2, !b) ∈ lits r.1.1 0 0 then [cS r.2] else []) ++ [vS r.1.2]) := by
    have hc : PolyRaw (fun r : (List Bool × ℕ) × ℕ => cS r.2) :=
      (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) PolyRaw.snd) (PolyRaw.const 1)).congr
        fun r => rfl
    have hv : PolyRaw (fun r : (List Bool × ℕ) × ℕ => vS r.1.2) :=
      PolyRaw.comp (g := fun q : List Bool × ℕ => vS q.2) PolyRaw.fst hvq
    refine (PolyRaw.append (PolyRaw.ite (hmemtest b) (PolyRaw.singleton hc) PolyRaw.nil)
      (PolyRaw.singleton hv)).congr fun r => ?_
    simp
  have hregion (b : Bool) : PolyRaw (fun q : List Bool × ℕ =>
      region (lits q.1 0 0) (nclauses q.1) q.2 b) :=
    (PolyRaw.cons hvq (PolyRaw.listFlatMap (h := fun q : List Bool × ℕ => List.range (nclauses q.1))
      (f := fun q c => (if (c, q.2, !b) ∈ lits q.1 0 0 then [cS c] else []) ++ [vS q.2]) hrange
      (hslot b))).congr fun q => rfl
  have hrep (k : ℕ) : PolyRaw (fun q : List Bool × ℕ =>
      List.replicate (sepW q.1.length (nclauses q.1)) (zS (2 * q.2 + k))) := by
    have hz : PolyRaw (fun r : (List Bool × ℕ) × ℕ => zS (2 * r.1.2 + k)) :=
      (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 6) (PolyRaw.comp PolyRaw.fst PolyRaw.snd))
        (PolyRaw.const (3 * k + 2))).congr fun r => by simp only [zS]; ring
    have hr : PolyRaw (fun q : List Bool × ℕ => List.range (sepW q.1.length (nclauses q.1))) :=
      PolyRaw.range (PolyRaw.comp (g := fun w : List Bool => sepW w.length (nclauses w))
        PolyRaw.fst hWw)
        (4 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) fun q => by
          have h1 := nclauses_le q.1
          have h2 := length_le_encode_ctx q
          simp only [sepW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
          have := Nat.mul_le_mul h2 (show 4 * nclauses q.1 + 2 ≤ 4 * (bitEncode q).length + 2 by
            omega)
          nlinarith
    refine (PolyRaw.listMap (h := fun q : List Bool × ℕ =>
      List.range (sepW q.1.length (nclauses q.1))) (f := fun q _ => zS (2 * q.2 + k)) hr hz).congr
      fun q => ?_
    simp [List.map_const']
  have hblock : PolyRaw (fun q : List Bool × ℕ =>
      block (lits q.1 0 0) q.1.length (nclauses q.1) q.2) :=
    (PolyRaw.append (PolyRaw.append (hregion true) (hrep 0))
      (PolyRaw.append (hregion false) (hrep 1))).congr fun q => rfl
  have hS : PolyRaw (fun w : List Bool => gadgetS (lits w 0 0) w.length (nclauses w)) :=
    (PolyRaw.listFlatMap (h := fun w : List Bool => List.range w.length)
      (f := fun w j => block (lits w 0 0) w.length (nclauses w) j) PolyRaw.rangeLength
      hblock).congr fun w => rfl
  exact PolyRaw.pair hS hK

/-! ### NP-hardness -/

-- Dense CNF-SAT reduces to `lrsDec`.
private theorem denseSat_polyManyOneRed_lrsDec :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.DenseSAT.denseSatDec lrsDec := by
  refine ⟨fun w => bitEncode (gadgetS (lits w 0 0) w.length (nclauses w),
    gadgetK w.length (nclauses w)), (PolyRaw.isPolyTime polyRaw_gadget).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun w => ?_⟩
  simp only [lrsDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    Cslib.Complexity.DenseSAT.denseSatDec]
  refine decide_eq_decide.mpr ((sat_iff_lits w).trans ⟨fun h => ?_, fun h => ?_⟩)
  · exact gadget_of_sat _ _ _ (lt_length_of_mem_lits w) h
  · exact sat_of_gadget _ _ _ h

private theorem lrsDec_npHard : Cslib.Complexity.NPHard lrsDec := fun L hL =>
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard L hL).trans
    denseSat_polyManyOneRed_lrsDec

private theorem computable_selfPow : Computable (fun n : ℕ => n ^ n) :=
  ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp Primrec.id Primrec.id).to_comp

-- A raw decider on `(p, y)` gives a polynomial-time map on `(bitEncode p, y)`.
private theorem exists_isPolyTime_of_polyRaw {A' : (List ℕ × ℕ) × List Bool → Bool}
    (h : PolyRaw A') : ∃ A : List Bool × List Bool → Bool, IsPolyTime A ∧
      ∀ p y, A (bitEncode p, y) = A' (p, y) := by
  obtain ⟨F, hF, hFe⟩ := h
  refine ⟨fun q => (F (delimit q.1 ++ bitEncode q.2)).headD false, ?_, fun p y => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    refine polyEncoded (f := fun s =>
      [(F (delimit (unframeBits (firstFrame s)) ++ afterFrame s)).headD false])
      (polyBit (polyHead ((polyPack (polyFirstFrame.comp hu) polyAfterFrame).comp hF))) ?_
    rintro ⟨x, y⟩
    simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
      PolyRaw.encode_bool]
  · change (F (bitEncode (p, y))).headD false = _
    rw [hFe]
    rfl

/-- **NP-hardness and alphabet-size tractability of longest run subsequence.** The decision
problem `lrsDec`, which accepts the bitstrings that decode to a pair `(S, k)` of a string
`S : List ℕ` and a number `k : ℕ` such that `S` has a run subsequence of length `k`, is NP-hard
(`Cslib.Complexity.NPHard`: every decision problem in NP has a polynomial-time many-one
reduction to `lrsDec`). Moreover LRS is fixed-parameter tractable with the number
`S.toFinset.card` of distinct symbols of the input string `S` as parameter: there are a
computable function `f : ℕ → ℕ` and a polynomial-time computable function `A` (`IsPolyTime`)
from pairs of bitstrings to booleans such that, for every string `S : List ℕ` and every
`k : ℕ`, `A (bitEncode (S, k), List.replicate (f S.toFinset.card) true)` equals
`decide (HasRunSubseqOfLength S k)`. This is the padded form of fixed-parameter time of
`FPTTime`, with the bitstring `bitEncode (S, k)` and the parameter `S.toFinset.card`.

The decision version dLRS of Schrinner et al. asks for a run subsequence of length at least
`k`; by `hasRunSubseqOfLength_iff_exists_le` this is the same question.

Source: S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The
longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13,
doi:10.4230/LIPIcs.WABI.2020.6, Theorem 1 (dLRS is NP-complete) and Section 4.3 (dynamic
program, fixed-parameter tractable in the alphabet size); R. Dondi and F. Sikora, "The longest
run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15,
doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 1. -/
public theorem lrsDec_npHard_and_fpt :
    Cslib.Complexity.NPHard lrsDec ∧
      ∃ f : ℕ → ℕ, Computable f ∧ ∃ A : List Bool × List Bool → Bool, IsPolyTime A ∧
        ∀ (S : List ℕ) (k : ℕ),
          A (bitEncode (S, k), List.replicate (f S.toFinset.card) true) =
            decide (HasRunSubseqOfLength S k) := by
  refine ⟨lrsDec_npHard, fun n => n ^ n, computable_selfPow, ?_⟩
  obtain ⟨A', hA', hcorr⟩ := exists_polyRaw_padded
  obtain ⟨A, hA, he⟩ := exists_isPolyTime_of_polyRaw hA'
  exact ⟨A, hA, fun S k => by rw [he, hcorr]⟩

end WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted

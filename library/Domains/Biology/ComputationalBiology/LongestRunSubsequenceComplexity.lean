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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Fold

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
  rw [isRunString_iff_occurrencesContiguous]
  intro l hl j hjl i hij _
  rw [List.length_replicate] at hl
  simp [show i < n by omega, show j < n by omega]

private theorem isRunString_word {o : List ℕ} (ho : o.Nodup) (c : List ℕ) :
    IsRunString (word o c) := by
  induction o generalizing c with
  | nil => cases c <;> exact isRunString_nil'
  | cons a o ih =>
    cases c with
    | nil => exact isRunString_nil'
    | cons n c =>
      rw [List.nodup_cons] at ho
      exact isRunString_append (isRunString_replicate n a) (ih ho.2 c) fun x hx h =>
        ho.1 (List.eq_of_mem_replicate hx ▸ mem_of_mem_word h)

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

attribute [local fun_prop] PolyRaw.le

private theorem polyRaw_max : PolyRaw (fun q : ℕ × ℕ => max q.1 q.2) :=
  (PolyRaw.ite PolyRaw.natLt PolyRaw.snd PolyRaw.fst).congr fun q => by
    by_cases h : q.1 < q.2 <;> simp [h] <;> omega

private theorem polyRaw_foldlMax : PolyRaw (fun p : ℕ × List ℕ => p.2.foldl max p.1) := by
  refine (PolyRaw.foldl polyRaw_max Polynomial.X fun c l => ?_).congr fun p => rfl
  rw [Polynomial.eval_X]
  refine List.foldlRecOn (motive := fun r => (bitEncode r).length ≤ (bitEncode (c, l)).length) l _
    (PolyRaw.length_encode_fst_le (c, l)) fun b hb a ha => ?_
  rcases max_choice b a with h | h <;> simp only [h]
  · exact hb
  · exact (PolyRaw.length_encode_mem_le ha).trans (PolyRaw.length_encode_snd_le (c, l))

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

/-- For all natural numbers $b$ and $t$ and lists `l` and `acc` of natural numbers, the loop that
runs once per entry of `l`, starting from the pair `(t, acc)`, and at each step appends the
remainder of the first component modulo $b$ to the second and then divides the first by $b$, ends
with a first component at most $t$ and with `acc` followed by the lowest base-$b$ digits of $t$, as
many as `l` has entries. -/
private theorem foldl_digits (b : ℕ) : ∀ (l : List ℕ) (t : ℕ) (acc : List ℕ),
    (l.foldl (fun s _ => (s.1 / b, s.2 ++ [s.1 % b])) (t, acc)).1 ≤ t ∧
    (l.foldl (fun s _ => (s.1 / b, s.2 ++ [s.1 % b])) (t, acc)).2 = acc ++ digitsOf b l.length t
  | [], t, acc => by simp [digitsOf]
  | a :: l, t, acc => by
    obtain ⟨h₁, h₂⟩ := foldl_digits b l (t / b) (acc ++ [t % b])
    exact ⟨h₁.trans (Nat.div_le_self _ _), h₂.trans (by simp [digitsOf])⟩

/-- The map sending a list `D` of natural numbers and a natural number $t$ to the lowest base-$b$
digits of $t$, as many as the length $b$ of `D`, is raw polynomial-time. -/
private theorem polyRaw_digits :
    PolyRaw (fun q : List ℕ × ℕ => digitsOf q.1.length q.1.length q.2) := by
  have hmod : PolyRaw (fun x : (List ℕ × ℕ) × (ℕ × List ℕ) × ℕ => x.2.1.1 % x.1.1.length) :=
    PolyRaw.comp (PolyRaw.pair (by fun_prop) (by fun_prop)) BinaryNatArith.natMod_raw
  refine (PolyRaw.snd_comp (PolyRaw.foldl_ctx (c := fun q : List ℕ × ℕ => (q.2, ([] : List ℕ)))
    (l := fun q => q.1) (f := fun x => (x.2.1.1 / x.1.1.length, x.2.1.2 ++
      [x.2.1.1 % x.1.1.length])) (by fun_prop) (by fun_prop) (by fun_prop)
    (2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1) fun q j => ?_)).congr fun q => by
      simpa using (foldl_digits q.1.length q.1 q.2 []).2
  obtain ⟨h₁, h₂⟩ := foldl_digits q.1.length (q.1.take j) q.2 []
  have h₃ := PolyRaw.length_encode_list_le _ _ fun y hy =>
    PolyRaw.length_encode_nat_mono (digitsOf_le q.1.length (q.1.take j).length q.2 y hy)
  rw [length_digitsOf] at h₃
  rw [PolyRaw.length_encode_prod, h₂, List.nil_append]
  have h₄ := PolyRaw.length_encode_nat_mono h₁
  have h₅ : (q.1.take j).length ≤ (bitEncode q).length := (List.length_take_le' _ _).trans
    ((PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le q))
  have h₆ := Nat.mul_le_mul h₅ (show 2 * (bitEncode q.2).length + 1 ≤
    2 * (bitEncode q).length + 1 by have := PolyRaw.length_encode_snd_le q; omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  have := PolyRaw.length_encode_snd_le q
  nlinarith

-- The gain of entry `(π_i, u_i)` on the symbol `s`.
private def gainF (s : ℕ) (q : ℕ × ℕ) : ℕ := q.2 + if q.1 = s then 1 else 0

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
  have hz : PolyRaw (fun c : ℕ × List ℕ × List ℕ => c.2.1.zip c.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.zip
  have hgain : PolyRaw (fun r : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => gainF r.1.1.1 r.2) := by
    unfold gainF
    fun_prop
  have hrest : PolyRaw (fun c : ℕ × List ℕ × List ℕ => c.2.2.drop c.2.1.length) := by fun_prop
  refine (PolyRaw.append (PolyRaw.listMap (f := fun c i =>
    (((c.2.1.zip c.2.2).drop i).map (gainF c.1)).foldl max ((c.2.2.drop c.2.1.length).headD 0))
    (PolyRaw.range_length_comp hz) (PolyRaw.comp (PolyRaw.pair
      (PolyRaw.headD_comp (PolyRaw.comp PolyRaw.fst hrest) 0)
      (PolyRaw.listMap (f := fun r q => gainF r.1.1 q)
        (PolyRaw.drop_comp (PolyRaw.comp PolyRaw.fst hz) PolyRaw.snd) hgain))
      polyRaw_foldlMax)) hrest).congr fun c => ?_
  simp only [stepR_eq, List.foldl_eq_foldr]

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

/-- For lists `S`, `π` and `u` of natural numbers and a natural number $M$ such that every entry of
`u` is at most $M$, running the step of the dynamic program for the order `π` over the symbols of
`S`, from `u`, gives a list as long as `u` whose entries are at most $M$ plus the length of `S`. -/
private theorem foldl_stepR : ∀ (S π u : List ℕ) (M : ℕ), (∀ y ∈ u, y ≤ M) →
    (S.foldl (fun u s => stepR s π u) u).length = u.length ∧
    ∀ y ∈ S.foldl (fun u s => stepR s π u) u, y ≤ M + S.length
  | [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | s :: S, π, u, M, h => by
    obtain ⟨h₁, h₂⟩ := foldl_stepR S π (stepR s π u) (M + 1) (le_stepR s M π u h)
    exact ⟨h₁.trans (length_stepR s π u), fun y hy => (h₂ y hy).trans (by simp; omega)⟩

private theorem polyRaw_best : PolyRaw (fun q : List ℕ × List ℕ => best q.1 q.2) := by
  have hinit : PolyRaw (fun q : List ℕ × List ℕ => List.replicate (q.2.length + 1) 0) :=
    (PolyRaw.listMap (h := fun q => 0 :: q.2) (f := fun _ _ => 0) (by fun_prop)
      (PolyRaw.const 0)).congr fun q => by simp [List.replicate_succ]
  have hstep : PolyRaw (fun x : (List ℕ × List ℕ) × List ℕ × ℕ => stepR x.2.2 x.1.2 x.2.1) :=
    PolyRaw.comp (f := fun x : (List ℕ × List ℕ) × List ℕ × ℕ => (x.2.2, x.1.2, x.2.1))
      (by fun_prop) polyRaw_stepR
  refine PolyRaw.headD_comp (PolyRaw.foldl_ctx hinit PolyRaw.fst hstep
    (2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1) fun q j => ?_) 0
  obtain ⟨h₁, h₂⟩ := foldl_stepR (q.1.take j) q.2 (List.replicate (q.2.length + 1) 0) 0 (by simp)
  have h₃ := PolyRaw.length_encode_list_le _ (bitEncode q).length fun y hy => by
    have h := h₂ y hy
    rw [List.length_take] at h
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have h' := (PolyRaw.length_le_encode_list q.1).trans (PolyRaw.length_encode_fst_le q)
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega : y ≤ _)
  have h₄ := (PolyRaw.length_le_encode_list q.2).trans (PolyRaw.length_encode_snd_le q)
  rw [h₁, List.length_replicate] at h₃
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  nlinarith

private theorem polyRaw_cand : PolyRaw (fun q : List ℕ × ℕ => cand q.1 q.2) :=
  PolyRaw.dedup_comp (PolyRaw.listMap (f := fun q d => q.1.getD d 0) polyRaw_digits (by fun_prop))

private theorem polyRaw_padded : PolyRaw padded := by
  have hcand : PolyRaw (fun r : ((List ℕ × ℕ) × List Bool) × ℕ => cand r.1.1.1.dedup r.2) :=
    PolyRaw.comp (f := fun r : ((List ℕ × ℕ) × List Bool) × ℕ => (r.1.1.1.dedup, r.2))
      (by fun_prop) polyRaw_cand
  have hbest : PolyRaw (fun r : ((List ℕ × ℕ) × List Bool) × List ℕ => best r.1.1.1 r.2) :=
    PolyRaw.comp (f := fun r : ((List ℕ × ℕ) × List Bool) × List ℕ => (r.1.1.1, r.2))
      (by fun_prop) polyRaw_best
  exact PolyRaw.any_comp (PolyRaw.listMap (by fun_prop) hcand) (PolyRaw.le (by fun_prop) hbest)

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

private theorem lits_bound (r : List Bool) (c j : ℕ) :
    ∀ q ∈ lits r c j, c ≤ q.1 ∧ q.2.1 < j + r.length := by
  fun_induction lits r c j <;> grind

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

private theorem isRunString_of_nodup {X : List ℕ} (h : X.Nodup) : IsRunString X := by
  simpa using isRunString_flatMap (f := fun x => [x]) (fun x _ => isRunString_replicate 1 x)
    (h.imp fun hxy => by simpa using hxy)

private theorem sum_length_filter (J : ℕ → ℕ) (N m : ℕ) (h : ∀ c < m, J c < N) :
    ((List.range N).map fun j => ((List.range m).filter fun c => J c = j).length).sum = m :=
  (Finset.card_eq_sum_card_fiberwise (s := Finset.range m) (t := Finset.range N) (f := J)
    fun c hc => by simpa using h c (by simpa using hc)).symm.trans (Finset.card_range m)

private theorem filter_map_eq_flatMap (P : ℕ → Bool) (f : ℕ → ℕ) (l : List ℕ) :
    (l.filter P).map f = l.flatMap fun c => if P c then [f c] else [] := by
  induction l with grind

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
        rw [← List.map_eq_flatMap, List.map_const', List.length_range]
      rw [List.replicate_succ, e]
      exact (List.Sublist.flatMap_right _ fun c _ => List.sublist_append_right _ _).cons_cons _
    · simp only [hcls]
      rw [filter_map_eq_flatMap]
      refine List.Sublist.cons _ (List.Sublist.flatMap_right _ fun c hc => ?_)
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
  · exact List.Sublist.flatMap_right _ fun j _ =>
      ((hsub j true).append (List.Sublist.refl _)).append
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
      have key : x ∈ List.replicate (m + 1) (vS j) → x ∉ cls j := fun h h' => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp h'
        have := List.eq_of_mem_replicate h
        simp only [cS, vS] at this
        omega
      simp only [hpiece] at h1 h2
      cases hj : a' j <;>
        simp only [hj, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h1 h2
      · exact key h2 h1
      · exact key h1 h2
    have hpz : ∀ j b k, ∀ x ∈ piece j b, x ∉ List.replicate W (zS k) := by
      intro j b k x hx hx'
      have := List.eq_of_mem_replicate hx'
      rcases hmemp j b x hx with rfl | ⟨c, -, rfl⟩ <;> simp only [vS, cS, zS] at this <;> omega
    have hmemb : ∀ j x, x ∈ blk j → x = vS j ∨ x = zS (2 * j) ∨ x = zS (2 * j + 1) ∨
        ∃ c, J c = j ∧ x = cS c := by
      intro j x hx
      simp only [hblk, List.mem_append] at hx
      rcases hx with (hx | hx) | (hx | hx)
      · exact (hmemp j true x hx).imp_right fun h => Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (List.eq_of_mem_replicate hx))
      · exact (hmemp j false x hx).imp_right fun h => Or.inr (Or.inr h)
      · exact Or.inr (Or.inr (Or.inl (List.eq_of_mem_replicate hx)))
    refine isRunString_flatMap (fun j _ => ?_) ?_
    · refine isRunString_append
        (isRunString_append (hpiecerun j true) (isRunString_replicate _ _) (hpz j true _))
        (isRunString_append (hpiecerun j false) (isRunString_replicate _ _) (hpz j false _))
        fun x hx hx' => ?_
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
      · exact hdisj j x hx hx'
      · exact hpz j true _ x hx hx'
      · exact hpz j false _ x hx' hx
      · have := (List.eq_of_mem_replicate hx).symm.trans (List.eq_of_mem_replicate hx')
        simp only [zS] at this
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

private theorem range_split {c m : ℕ} (hc : c < m) :
    List.range m = List.range c ++ c :: List.range' (c + 1) (m - (c + 1)) := by
  have h := @List.range'_append 0 c (m - (c + 1) + 1) 1
  simp only [Nat.zero_add, Nat.one_mul] at h
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ, h]
  congr 1
  omega

private theorem range_flatMap_split (P : ℕ → List ℕ) {j N : ℕ} (hj : j < N) :
    (List.range N).flatMap P = (List.range j).flatMap P ++
      (P j ++ (List.range' (j + 1) (N - (j + 1))).flatMap P) := by
  rw [range_split hj, List.flatMap_append, List.flatMap_cons]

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

/-- If the symbol of the clause $c$ occurs in the region of the variable $j$ for the sign `b`,
built from the literal occurrences `L` and $m$ clauses, then $c < m$ and `L` contains the literal of
variable $j$ with the sign opposite to `b` in clause $c$. -/
private theorem of_cS_mem_region {L : List (ℕ × ℕ × Bool)} {m j c : ℕ} {b : Bool}
    (h : cS c ∈ region L m j b) : c < m ∧ (c, j, !b) ∈ L := by
  rcases mem_region h with h | ⟨c', hc', h, hL⟩
  · simp only [cS, vS] at h
    omega
  · obtain rfl : c = c' := by simp only [cS] at h; omega
    exact ⟨hc', hL⟩

/-- A symbol of the region of the variable $j$ for the sign `b`, built from the literal occurrences
`L` and $m$ clauses, does not leave the remainder $2$ on division by $3$. -/
private theorem mod_ne_of_mem_region {L : List (ℕ × ℕ × Bool)} {m j x : ℕ} {b : Bool}
    (h : x ∈ region L m j b) : x % 3 ≠ 2 := by
  rcases mem_region h with rfl | ⟨c, -, rfl, -⟩ <;> simp only [vS, cS] <;> omega

private theorem count_region_v (L : List (ℕ × ℕ × Bool)) (m j : ℕ) (b : Bool) :
    (region L m j b).count (vS j) = m + 1 := by
  rw [region, List.count_cons_self, List.count_flatMap, List.map_congr_left (g := fun _ => 1)]
  · simp
  · intro c _
    have : cS c ≠ vS j := by simp only [vS, cS]; omega
    simp only [Function.comp_apply]
    split_ifs <;> simp [this]

private theorem length_region_le (L : List (ℕ × ℕ × Bool)) (m j : ℕ) (b : Bool) :
    (region L m j b).length ≤ 2 * m + 1 := by
  have := List.sum_le_length_nsmul ((List.range m).map fun c =>
    ((if (c, j, !b) ∈ L then [cS c] else []) ++ [vS j]).length) 2 fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> simp
  rw [List.length_map, List.length_range, smul_eq_mul] at this
  rw [region, List.length_cons, List.length_flatMap]
  omega

-- The slots of the clauses before and after `c` hold neither `c` nor anything else but `v_j`.
private theorem region_split {L : List (ℕ × ℕ × Bool)} {m j c : ℕ} {b : Bool} (hc : c < m)
    (hL : (c, j, !b) ∈ L) : ∃ P Q, region L m j b = P ++ [cS c] ++ Q ∧ vS j ∈ P ∧ vS j ∈ Q ∧
      cS c ∉ P ∧ cS c ∉ Q := by
  set g : ℕ → List ℕ := fun c' => (if (c', j, !b) ∈ L then [cS c'] else []) ++ [vS j] with hg
  have hmem : ∀ l : List ℕ, c ∉ l → cS c ∉ vS j :: l.flatMap g := by
    intro l hl h
    rcases List.mem_cons.mp h with h | h
    · simp only [cS, vS] at h
      omega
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
    ?_, List.mem_cons_self, List.mem_cons_self, hmem _ (by simp), hmem _ (by simp)⟩
  simp only [region]
  rw [range_split hc, List.flatMap_append, List.flatMap_cons]
  simp [hg, hL]

-- A run subsequence of a region that keeps every `v_j` keeps no clause symbol.
private theorem not_mem_of_count_eq {L : List (ℕ × ℕ × Bool)} {m j : ℕ} {b : Bool} {X : List ℕ}
    (hX : X <+ region L m j b) (hrun : IsRunString X) (hv : X.count (vS j) = m + 1) (c : ℕ) :
    cS c ∉ X := by
  intro hc
  obtain ⟨hc', hL⟩ := of_cS_mem_region (hX.subset hc)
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
  · obtain ⟨hc', hL⟩ := of_cS_mem_region hc
    obtain ⟨P, Q, he, -, -, hcP, hcQ⟩ := region_split hc' hL
    rw [he, List.count_append, List.count_append, List.count_eq_zero_of_not_mem hcP,
      List.count_eq_zero_of_not_mem hcQ]
    simp
  · rw [List.count_eq_zero_of_not_mem hc]
    omega

private theorem length_add_count_le {R S : List ℕ} {z : ℕ} (hsub : R <+ S) (hz : z ∉ R) :
    R.length + S.count z ≤ S.length := by
  have h := (hsub.filter (· != z)).length_le
  have e := S.length_eq_countP_add_countP (· == z)
  rw [List.filter_eq_self.mpr fun a ha => by simpa using ne_of_mem_of_not_mem ha hz] at h
  simp only [← List.countP_eq_length_filter, List.count, bne, Bool.not_eq_true,
    Bool.decide_eq_false] at h e ⊢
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

-- A long enough run subsequence of the gadget gives a satisfying assignment.
private theorem sat_of_gadget (L : List (ℕ × ℕ × Bool)) (N m : ℕ)
    (h : HasRunSubseqOfLength (gadgetS L N m) (gadgetK N m)) :
    ∃ a : List Bool, ∀ c < m, ∃ j b, (c, j, b) ∈ L ∧ a[j]? = some b := by
  obtain ⟨R, ⟨hsub, hrun⟩, hlen⟩ := h
  set W := sepW N m with hW
  have hWdef : W = N * (4 * m + 2) + 1 := rfl
  have hSlen : (gadgetS L N m).length ≤ N * (2 * W + 2 * (2 * m + 1)) := by
    rw [gadgetS, List.length_flatMap]
    have := List.sum_le_sum (l := List.range N) (f := fun j => (block L N m j).length)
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
          refine List.Sublist.trans ?_
            (List.infix_flatMap_of_mem (List.mem_range.mpr hj) (block L N m)).sublist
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
    have hX : ∀ k, zS k ∉ X1 j ∧ zS k ∉ X2 j := fun k =>
      ⟨fun h => mod_ne_of_mem_region ((hX1 j hj).subset h) (by simp only [zS]; omega),
        fun h => mod_ne_of_mem_region ((hX2 j hj).subset h) (by simp only [zS]; omega)⟩
    rw [hPe j hj] at h1 h2
    simp only [List.mem_append, hX, false_or] at h1 h2
    refine ⟨h1.resolve_right fun h => ?_, h2.resolve_left fun h => ?_⟩
    · have := hY2z j hj _ h
      simp only [zS] at this
      omega
    · have := hY1z j hj _ h
      simp only [zS] at this
      omega
  -- counts of the symbols other than separators
  have hY1v : ∀ j < N, ∀ x, x ∈ Y1 j → x % 3 = 2 := fun j hj x hx => by
    rw [hY1z j hj x hx]; simp only [zS]; omega
  have hY2v : ∀ j < N, ∀ x, x ∈ Y2 j → x % 3 = 2 := fun j hj x hx => by
    rw [hY2z j hj x hx]; simp only [zS]; omega
  have hv3 : ∀ j, vS j % 3 ≠ 2 := fun j => by simp only [vS]; omega
  have hc3 : ∀ c, cS c % 3 ≠ 2 := fun c => by simp only [cS]; omega
  have hsplitc : ∀ j < N, ∀ z, z % 3 ≠ 2 →
      (P j).count z = (X1 j).count z + (X2 j).count z := by
    intro j hj z hz
    rw [hPe j hj, List.count_append, List.count_append, List.count_append,
      List.count_eq_zero_of_not_mem fun h => hz (hY1v j hj z h),
      List.count_eq_zero_of_not_mem fun h => hz (hY2v j hj z h)]
    omega
  have hmemX : ∀ j < N, ∀ z, z % 3 ≠ 2 → z ∈ P j → z ∈ X1 j ∨ z ∈ X2 j := by
    intro j hj z hz h
    rw [← List.count_pos_iff, hsplitc j hj z hz] at h
    simp only [← List.count_pos_iff]
    omega
  have hone : ∀ j < N, ∀ z, z % 3 ≠ 2 → (X1 j).count z = 0 ∨ (X2 j).count z = 0 := by
    intro j hj z hz
    by_contra hc
    push Not at hc
    have hr := hPrun j hj
    rw [hPe j hj] at hr
    have := eq_of_mem_middle hr (List.count_pos_iff.mp (Nat.pos_of_ne_zero hc.1)) (hsepY j hj).1
      (List.mem_append_left _ (List.count_pos_iff.mp (Nat.pos_of_ne_zero hc.2)))
    simp only [zS] at this
    omega
  have hvle : ∀ j < N, (P j).count (vS j) ≤ m + 1 := by
    intro j hj
    rw [hsplitc j hj _ (hv3 j)]
    have h1 := (hX1 j hj).count_le (vS j)
    have h2 := (hX2 j hj).count_le (vS j)
    rw [count_region_v] at h1 h2
    rcases hone j hj _ (hv3 j) with h | h <;> omega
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
    rw [hsplitc j hj _ (hv3 j), hPe j hj]
    simp only [List.length_append, List.countP_append]
    omega
  -- clause symbols
  have hcPle : ∀ j < N, ∀ c, (P j).count (cS c) ≤ 1 := by
    intro j hj c
    rw [hsplitc j hj _ (hc3 c)]
    have r1 := ((hX1 j hj).count_le (cS c)).trans (count_region_c_le L m j true c)
    have r2 := ((hX2 j hj).count_le (cS c)).trans (count_region_c_le L m j false c)
    rcases hone j hj _ (hc3 c) with h | h <;> omega
  have hcross : ∀ c j j', j < N → j' < N → j < j' → cS c ∈ P j → cS c ∉ P j' := by
    intro c j j' hj hj' hjj h1 h2
    have hr := hrun
    rw [hRP, range_flatMap_split P hj, hPe j hj] at hr
    have hc' : cS c ∈ X1 j ++ Y1 j ++ X2 j := by
      rcases hmemX j hj _ (hc3 c) h1 with h | h <;> simp [h]
    have hsuf : cS c ∈ (List.range' (j + 1) (N - (j + 1))).flatMap P :=
      List.mem_flatMap.mpr ⟨j', by simp; omega, h2⟩
    have := eq_of_mem_middle (X := (List.range j).flatMap P ++ (X1 j ++ Y1 j ++ X2 j))
      (Y := Y2 j) (Z := (List.range' (j + 1) (N - (j + 1))).flatMap P)
      (by simpa only [List.append_assoc] using hr) (List.mem_append_right _ hc') (hsepY j hj).2 hsuf
    simp only [cS, zS] at this
    omega
  have hcRle : ∀ c, R.count (cS c) ≤ 1 := by
    intro c
    by_cases h : cS c ∈ R
    · obtain ⟨j, hj, h⟩ := (hmemR _).mp h
      have hpre : cS c ∉ (List.range j).flatMap P := fun h' => by
        obtain ⟨j', hj', h'⟩ := List.mem_flatMap.mp h'
        have hj' := List.mem_range.mp hj'
        exact hcross c j' j (hj'.trans hj) hj hj' h' h
      have hsuf : cS c ∉ (List.range' (j + 1) (N - (j + 1))).flatMap P := fun h' => by
        obtain ⟨j', hj', h'⟩ := List.mem_flatMap.mp h'
        rw [List.mem_range'_1] at hj'
        exact hcross c j j' hj (by omega) (by omega) h h'
      rw [hRP, range_flatMap_split P hj, List.count_append, List.count_append,
        List.count_eq_zero_of_not_mem hpre, List.count_eq_zero_of_not_mem hsuf]
      simpa using hcPle j hj c
    · rw [List.count_eq_zero_of_not_mem h]
      omega
  -- the clause symbols of `R` are distinct clauses `c < m`
  have hfilt : ∀ x ∈ R.filter (fun x => x % 3 == 1), x ∈ (List.range m).map cS := by
    intro x hx
    obtain ⟨hxR, hx1⟩ := List.mem_filter.mp hx
    rw [beq_iff_eq] at hx1
    obtain ⟨j, hj, hxj⟩ := (hmemR x).mp hxR
    rcases mem_block ((hP j (List.mem_range.mpr hj)).subset hxj) with h | h | h | ⟨c, hc, h⟩
    · simp only [vS] at h
      omega
    iterate 2
      · simp only [zS] at h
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
  have hsum : ((List.range N).map fun j =>
      2 * W + (m + 1) + (P j).countP (fun x => x % 3 == 1)).sum =
        N * (2 * W + (m + 1)) + R.countP (fun x => x % 3 == 1) := by
    rw [List.sum_map_add, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
      ← hsumcl]
  have hle : ∀ j ∈ List.range N, (P j).length ≤
      2 * W + (m + 1) + (P j).countP (fun x => x % 3 == 1) := fun j hj =>
    (hpiece j (List.mem_range.mp hj)).trans (by have := hvle j (List.mem_range.mp hj); omega)
  have hbound := List.sum_le_sum hle
  rw [← hsumlen, hsum, hlen] at hbound
  simp only [gadgetK, ← hW] at hbound
  have hvfull : ∀ j < N, (P j).count (vS j) = m + 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨j₀, hj₀, hne⟩ := hc
    have hlt := List.sum_lt_sum _ _ hle ⟨j₀, List.mem_range.mpr hj₀, by
      have := hpiece j₀ hj₀
      have := hvle j₀ hj₀
      omega⟩
    rw [← hsumlen, hsum, hlen] at hlt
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
  have hfin : ∀ b X, X <+ region L m j b → IsRunString X → cS c ∈ X →
      (c, j, !b) ∈ L ∧ X.count (vS j) ≠ m + 1 := fun b X hX hr h =>
    ⟨(of_cS_mem_region (hX.subset h)).2, fun he => not_mem_of_count_eq hX hr he c h⟩
  rcases hmemX j hj _ (hc3 c) hcj with h | h
  · obtain ⟨hL, h1⟩ := hfin _ _ (hX1 j hj) hX1run h
    exact ⟨j, false, hL, by simp [hget, h1]⟩
  · obtain ⟨hL, h2⟩ := hfin _ _ (hX2 j hj) hX2run h
    have hsum := hvfull j hj
    rw [hsplitc j hj _ (hv3 j)] at hsum
    have h1 : (X1 j).count (vS j) = m + 1 := by
      rcases hone j hj _ (hv3 j) with h0 | h0 <;> omega
    exact ⟨j, true, hL, by simp [hget, h1]⟩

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
    simpa [nclauses, lits, litStep, Nat.add_assoc, Nat.add_comm 1] using
      foldl_litStep r (c + 1) 0 acc
  | false :: true :: r, c, j, acc => by
    simpa [nclauses, lits, litStep] using foldl_litStep r c (j + 1) acc
  | true :: s :: r, c, j, acc => by
    simpa [nclauses, lits, litStep] using foldl_litStep r c (j + 1) (acc ++ [(c, j, !s)])
  | [], c, j, acc => by simp [nclauses, lits]
  | [x], c, j, acc => by simp [nclauses, lits, litStep]

private theorem nclauses_le (r : List Bool) : nclauses r ≤ r.length := by
  fun_induction nclauses r <;> grind

/-- For a natural number $M$ and a list `r` of at most $M$ bits, the scan of `r` that starts with
all counters zero and both lists empty ends with a clause index and a slot index at most the length
of `r`, with an encoding of the pending bits of length at most $3$, and with an encoding of the
collected literals of length at most $8\,\mathrm{size}(M) + 7$ times the length of `r`. -/
private theorem foldl_litStep_bound (M : ℕ) (r : List Bool) (hr : r.length ≤ M) :
    (r.foldl (fun s b => litStep (s, b)) (0, 0, [], [])).1 ≤ r.length ∧
    (r.foldl (fun s b => litStep (s, b)) (0, 0, [], [])).2.1 ≤ r.length ∧
    (bitEncode (r.foldl (fun s b => litStep (s, b)) (0, 0, [], [])).2.2.1).length ≤ 3 ∧
    (bitEncode (r.foldl (fun s b => litStep (s, b)) (0, 0, [], [])).2.2.2).length ≤
      r.length * (8 * M.size + 7) := by
  induction r using List.reverseRecOn with
  | nil => simp [PolyRaw.encode_nil]
  | append_singleton r x ih =>
    simp only [List.length_append, List.length_singleton] at hr
    have ih := ih (by omega)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    generalize r.foldl (fun s b => litStep (s, b)) (0, 0, [], []) = t at ih ⊢
    obtain ⟨c, j, pend, acc⟩ := t
    obtain ⟨hc, hj, hp, ha⟩ := ih
    simp only at hc hj hp ha
    have hsc := Nat.size_le_size (hc.trans (by omega : _ ≤ M))
    have hsj := Nat.size_le_size (hj.trans (by omega : _ ≤ M))
    rw [Nat.succ_mul]
    unfold litStep
    split_ifs <;> dsimp only
    · refine ⟨by omega, by omega, ?_, by omega⟩
      simp [PolyRaw.encode_cons, PolyRaw.encode_bool, PolyRaw.encode_nil, length_delimit]
    · refine ⟨by omega, by omega, by simp [PolyRaw.encode_nil], ?_⟩
      simp only [PolyRaw.encode_append, PolyRaw.encode_cons, PolyRaw.encode_nil,
        List.length_append, length_delimit, PolyRaw.length_encode_prod,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode, PolyRaw.encode_bool, List.length_nil,
        List.length_singleton]
      omega
    all_goals exact ⟨by omega, by omega, by simp [PolyRaw.encode_nil], by omega⟩

private theorem polyRaw_litFold : PolyRaw (fun w : List Bool =>
    w.foldl (fun s b => litStep (s, b)) ((0, 0, [], []) : LitState)) := by
  have hhead : PolyRaw (fun x : LitState × Bool => x.1.2.2.1.headD false) :=
    PolyRaw.headD_comp (by fun_prop) false
  have hstep : PolyRaw litStep :=
    PolyRaw.ite (by fun_prop) (by fun_prop) (PolyRaw.ite hhead (by fun_prop) (by fun_prop))
  refine PolyRaw.foldl_of_le (PolyRaw.const _) PolyRaw.id hstep
    (8 * Polynomial.X ^ 2 + 11 * Polynomial.X + 9) fun w i => ?_
  have hl : (w.take i).length ≤ w.length := List.length_take_le' _ _
  obtain ⟨i₁, i₂, i₃, i₄⟩ := foldl_litStep_bound w.length (w.take i) hl
  have hX := PolyRaw.length_le_encode_list w
  have hM : w.length.size ≤ w.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs₁ := Nat.size_le_size (i₁.trans hl)
  have hs₂ := Nat.size_le_size (i₂.trans hl)
  simp only [PolyRaw.length_encode_prod (β := ℕ), PolyRaw.length_encode_prod (β := List Bool),
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have := Nat.mul_le_mul (hl.trans hX) (show 8 * w.length.size + 7 ≤ 8 * (bitEncode w).length + 7 by
    omega)
  nlinarith

private theorem polyRaw_lits : PolyRaw (fun w : List Bool => lits w 0 0) :=
  (PolyRaw.snd_comp (PolyRaw.snd_comp (PolyRaw.snd_comp polyRaw_litFold))).congr fun w => by
    simpa using (foldl_litStep w 0 0 []).2

private theorem polyRaw_nclauses : PolyRaw nclauses :=
  (PolyRaw.fst_comp polyRaw_litFold).congr fun w => by simpa using (foldl_litStep w 0 0 []).1

private theorem polyRaw_gadget : PolyRaw (fun w : List Bool =>
    (gadgetS (lits w 0 0) w.length (nclauses w), gadgetK w.length (nclauses w))) := by
  have hm := polyRaw_nclauses
  have hWw : PolyRaw (fun w : List Bool => sepW w.length (nclauses w)) := by
    unfold sepW
    fun_prop
  have hK : PolyRaw (fun w : List Bool => gadgetK w.length (nclauses w)) := by
    unfold gadgetK
    fun_prop
  have hn (q : List Bool × ℕ) : nclauses q.1 ≤ (bitEncode q).length ∧
      q.1.length ≤ (bitEncode q).length := by
    have h := (PolyRaw.length_le_encode_list q.1).trans (PolyRaw.length_encode_fst_le q)
    exact ⟨(nclauses_le q.1).trans h, h⟩
  have hrange : PolyRaw (fun q : List Bool × ℕ => List.range (nclauses q.1)) :=
    PolyRaw.range (by fun_prop) Polynomial.X fun q => by simpa using (hn q).1
  have hslot (b : Bool) : PolyRaw (fun r : (List Bool × ℕ) × ℕ =>
      (if (r.2, r.1.2, !b) ∈ lits r.1.1 0 0 then [cS r.2] else []) ++ [vS r.1.2]) := by
    have hlits : PolyRaw (fun r : (List Bool × ℕ) × ℕ => lits r.1.1 0 0) :=
      PolyRaw.comp (by fun_prop) polyRaw_lits
    unfold cS vS
    fun_prop
  have hregion (b : Bool) : PolyRaw (fun q : List Bool × ℕ =>
      region (lits q.1 0 0) (nclauses q.1) q.2 b) :=
    PolyRaw.cons (by unfold vS; fun_prop) (PolyRaw.listFlatMap hrange (hslot b))
  have hrep (k : ℕ) : PolyRaw (fun q : List Bool × ℕ =>
      List.replicate (sepW q.1.length (nclauses q.1)) (zS (2 * q.2 + k))) := by
    have hr : PolyRaw (fun q : List Bool × ℕ => List.range (sepW q.1.length (nclauses q.1))) :=
      PolyRaw.range (PolyRaw.comp (g := fun w => sepW w.length (nclauses w)) PolyRaw.fst hWw)
        (4 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) fun q => by
          simp only [sepW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
          have := Nat.mul_le_mul (hn q).2 (show 4 * nclauses q.1 + 2 ≤
            4 * (bitEncode q).length + 2 by have := (hn q).1; omega)
          nlinarith
    refine (PolyRaw.listMap (f := fun q _ => zS (2 * q.2 + k)) hr
      (by unfold zS; fun_prop)).congr fun q => ?_
    simp [List.map_const']
  have hblock : PolyRaw (fun q : List Bool × ℕ =>
      block (lits q.1 0 0) q.1.length (nclauses q.1) q.2) :=
    PolyRaw.append (PolyRaw.append (hregion true) (hrep 0))
      (PolyRaw.append (hregion false) (hrep 1))
  exact PolyRaw.pair (PolyRaw.listFlatMap PolyRaw.rangeLength hblock) hK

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
  obtain ⟨A, hA, he⟩ := exists_isPolyTime_of_polyRaw polyRaw_padded
  exact ⟨A, hA, fun S k => by rw [he, padded_spec]⟩

end WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted

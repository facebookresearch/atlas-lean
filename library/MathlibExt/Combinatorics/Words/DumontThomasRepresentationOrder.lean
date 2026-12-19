/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasNumeration
import Mathlib.Order.Filter.AtTopBot.Tendsto
import MathlibExt.Combinatorics.Words.DumontThomasRepresentationRange

/-!
# Increasing order of Dumont–Thomas complement representations

At a fixed depth, lexicographic comparison of the digit tails agrees with comparison of the
weighted lengths. For different depths, the first or last seed letter bounds the interval of
integers represented at each depth. Together these give the complement radix order. For a
length-two substitution and a period-one point, the image and the binary values identify the
representations with canonical two's complement words. The characterization allows arbitrary
alphabets: the proof checks only individual letter images, while the paper assumes a finite
alphabet.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, pp. 1–27, Proposition 8.2 and Proposition 9.1 (pp. 24–25).
  <https://math.colgate.edu/~integers/y112/y112.pdf>
* The proof of Proposition 9.1 uses `range_dumontThomasRep` from
  `DumontThomasRepresentationRange` (Lemma 8.3), and computes the signed value directly from
  the expanded prefixes of Definition 4.3.
* Jean-Marie Dumont and Alain Thomas, *Systèmes de numération et fonctions fractales relatifs
  aux substitutions*, Theoretical Computer Science 65 (2) (1989), pp. 153–169, Theorem 1.5
  (the original right-infinite numeration).
-/

namespace MetaMathlibExt
namespace dumontThomasRepresentationOrderProof

private def expansion {A : Type*} (η : A → List A) (k : ℕ) (s : ℕ → List A × A) : List A :=
  ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten

private def digits {A : Type*} (k : ℕ) (s : ℕ → List A × A) : List ℕ :=
  (List.range k).reverse.map fun j => (s j).1.length

private theorem expansion_length {A : Type*} (η : A → List A) (k : ℕ)
    (s : ℕ → List A × A) :
    (expansion η k s).length = ∑ j ∈ Finset.range k, (morphIterate η j (s j).1).length := by
  rw [expansion, List.length_flatten, List.map_map, List.map_reverse, List.sum_reverse_nat,
    ← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext j
  simp

private theorem map_reverse_range {B : Type*} (k : ℕ) (f : ℕ → B) :
    (List.range k).reverse.map f = (List.range k).map (fun i => f (k - 1 - i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]

private theorem map_top_block {B C : Type*} {k p : ℕ} (hpk : p ≤ k) (s : ℕ → B)
    (f : ℕ → B → C) :
    (List.range p).reverse.map (fun j => f j (s (j + (k - p)))) =
      (List.range p).map (fun i => f (p - 1 - i) (s (k - 1 - i))) := by
  rw [map_reverse_range]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [show p - 1 - i + (k - p) = k - 1 - i by omega]

private theorem morphIterate_flatten {A : Type*} (η : A → List A) (n : ℕ)
    (xs : List (List A)) : morphIterate η n xs.flatten = (xs.map (morphIterate η n)).flatten := by
  induction xs with
  | nil =>
      induction n with
      | zero => rfl
      | succ n ih =>
          change morphIterate η n [] = [] at ih
          change morphIterate η (n + 1) [] = []
          rw [morphIterate_succ, ih, morphExtend_nil]
  | cons x xs ih => simp only [List.flatten_cons, List.map_cons, morphIterate_append, ih]

-- The most significant p digits supply a prefix at scale η^(k-p).
private theorem expansion_add {A : Type*} (η : A → List A) (n p : ℕ)
    (s : ℕ → List A × A) :
    expansion η (n + p) s =
      morphIterate η n (expansion η p (fun j => s (j + n))) ++ expansion η n s := by
  have he : ((fun j => morphIterate η j (s j).1) ∘ (fun j => n + j)) =
      morphIterate η n ∘ (fun j => morphIterate η j (s (j + n)).1) := by
    funext j
    change morphIterate η (n + j) (s (n + j)).1 =
      morphIterate η n (morphIterate η j (s (j + n)).1)
    rw [Nat.add_comm n j, morphIterate_add]
  simp only [expansion, List.range_add, List.reverse_append, List.map_append, List.flatten_append,
    List.map_reverse, morphIterate_flatten, List.map_map, he]

private theorem expansion_prefix {A : Type*} (η : A → List A) {k : ℕ} (hk : 0 < k)
    {a : A} {s : ℕ → List A × A} (hs : IsLetterAdmissibleSequence η a s (k - 1)) :
    expansion η k s ++ [(s 0).2] <+: morphIterate η k [a] := by
  simpa only [expansion, Nat.sub_add_cancel hk] using hs.expansion_prefix η s (k - 1) a

private theorem expansion_lt {A : Type*} (η : A → List A) {k : ℕ} (hk : 0 < k)
    {a : A} {s : ℕ → List A × A} (hs : IsLetterAdmissibleSequence η a s (k - 1)) :
    (expansion η k s).length < (morphIterate η k [a]).length := by
  have h := (expansion_prefix η hk hs).length_le
  simpa only [List.length_append, List.length_singleton, Nat.succ_le_iff] using h

private theorem top_admissible {A : Type*} {η : A → List A} {k p : ℕ}
    (hp : 0 < p) (hpk : p ≤ k) {a : A} {s : ℕ → List A × A}
    (hs : IsLetterAdmissibleSequence η a s (k - 1)) :
    IsLetterAdmissibleSequence η a (fun j => s (j + (k - p))) (p - 1) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simpa only [Nat.add_right_comm i 1 (k - p)] using hs.1 (i + (k - p)) (by omega)
  · simpa only [show p - 1 + (k - p) = k - 1 by omega] using hs.2

private theorem bottom_lt {A : Type*} (η : A → List A) {k p : ℕ}
    (hp : 0 < p) {a : A} {s : ℕ → List A × A}
    (hs : IsLetterAdmissibleSequence η a s (k - 1)) :
    (expansion η (k - p) s).length < (morphIterate η (k - p) [(s (k - p)).2]).length := by
  by_cases hq : k - p = 0
  · simp [hq, expansion, morphIterate_zero]
  have hqpos : 0 < k - p := by omega
  have h : IsLetterAdmissibleSequence η (s (k - p)).2 s (k - p - 1) := by
    refine ⟨fun i hi => hs.1 i (by omega), ?_⟩
    have h := hs.1 (k - p - 1) (by omega)
    rwa [Nat.sub_add_cancel hqpos] at h
  exact expansion_lt η hqpos h

private def seedSpan {A : Type*} (η : A → List A) (a : A) (k : ℕ) : ℕ :=
  (morphIterate η k [a]).length

private theorem span_mono {A : Type*} (η : A → List A) (hη : IsNonErasing η) (a : A) :
    Monotone (seedSpan η a) := by
  have hl (j : ℕ) (l : List A) : l.length ≤ (morphIterate η j l).length := by
    induction l with
    | nil => simp
    | cons c t ih =>
        change ([c] ++ t).length ≤ (morphIterate η j ([c] ++ t)).length
        rw [morphIterate_append, List.length_append, List.length_append, List.length_singleton]
        exact Nat.add_le_add (List.length_pos_iff.mpr (morphIterate_singleton_ne_nil hη j c)) ih
  intro k k' hkk'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  simpa only [seedSpan, morphIterate_add] using hl j (morphIterate η k [a])

private theorem right_seed_prefix {A : Type*} {η : A → List A} {u : ℤ → A} {p : ℕ}
    (h : IsTwoSidedPeriodicPoint η u p) (hη : IsNonErasing η) :
    [u 0] <+: morphIterate η p [u 0] := by
  have hpos := List.length_pos_iff.mpr (morphIterate_singleton_ne_nil hη p (u 0))
  rw [List.singleton_prefix_iff_head?_eq_some, List.head?_eq_getElem?,
    h.iterate_right_seed p (dvd_refl p), List.getElem?_map, List.getElem?_range hpos]
  rfl

private theorem left_seed_last {A : Type*} {η : A → List A} {u : ℤ → A} {p : ℕ}
    (h : IsTwoSidedPeriodicPoint η u p) (hη : IsNonErasing η) :
    (morphIterate η p [u (-1)]).getLast? = some (u (-1)) := by
  have hpos := List.length_pos_iff.mpr (morphIterate_singleton_ne_nil hη p (u (-1)))
  have hpos' : 0 < (morphIterate η p ((List.range 1).reverse.map
      fun j : ℕ => u (-1 - (j : ℤ)))).length := by
    simpa only [List.range_one, List.reverse_singleton, List.map_singleton, Int.natCast_zero,
      sub_zero] using hpos
  have he := h.2.2 1 0 hpos'
  rw [List.getLast?_eq_getElem?]
  refine List.getElem?_eq_some_iff.mpr ⟨by omega, ?_⟩
  simpa only [List.range_one, List.reverse_singleton, List.map_singleton, Int.natCast_zero,
    sub_zero, Nat.sub_zero] using he

private theorem expansion_top_nonempty {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    {k p : ℕ} (hpk : p ≤ k) (s : ℕ → List A × A)
    (htop : ((List.range p).map fun i => (s (k - 1 - i)).1).flatten ≠ []) :
    expansion η p (fun j => s (j + (k - p))) ≠ [] := by
  have htop' : ((List.range p).reverse.map (fun i => (s (i + (k - p))).1)).flatten ≠ [] := by
    rw [map_top_block hpk s (fun _ x => x.1)]
    exact htop
  obtain ⟨l, hl, hne⟩ := List.flatten_ne_nil_iff.mp htop'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  obtain ⟨c, t, ht⟩ := List.exists_cons_of_ne_nil hne
  apply List.flatten_ne_nil_iff.mpr
  refine ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
  rw [ht, show c :: t = [c] ++ t by rfl, morphIterate_append]
  simp [morphIterate_singleton_ne_nil hη i c]

-- A nonzero leading block already contains the first seed letter at the smaller scale.
private theorem pos_interval_lower {A : Type*} {η : A → List A} {u : ℤ → A} {p k : ℕ}
    (h : IsTwoSidedPeriodicPoint η u p) (hη : IsNonErasing η) (hpk : p ≤ k)
    (s : ℕ → List A × A) (hs : IsLetterAdmissibleSequence η (u 0) s (k - 1))
    (htop : ((List.range p).map fun i => (s (k - 1 - i)).1).flatten ≠ []) :
    seedSpan η (u 0) (k - p) ≤ (expansion η k s).length := by
  let top := expansion η p (fun j => s (j + (k - p)))
  have hp : 0 < p := h.one_le
  have ht : top ++ [(s (k - p)).2] <+: morphIterate η p [u 0] := by
    simpa only [top, Nat.zero_add] using expansion_prefix η hp (top_admissible hp hpk hs)
  have hpre : [u 0] <+: top := by
    apply List.prefix_of_prefix_length_le (right_seed_prefix h hη)
      ((List.prefix_append top _).trans ht)
    simpa only [top, List.length_singleton, Nat.succ_le_iff] using
      (List.length_pos_iff.mpr (expansion_top_nonempty η hη hpk s htop))
  have he : expansion η k s = morphIterate η (k - p) top ++ expansion η (k - p) s := by
    simpa only [top, Nat.sub_add_cancel hpk] using expansion_add η (k - p) p s
  rw [he, seedSpan, List.length_append]
  exact (morphIterate_prefix hpre η (k - p)).length_le.trans (Nat.le_add_right _ _)

-- A non-final leading block leaves a final copy of the left seed to its right.
private theorem neg_interval_upper {A : Type*} {η : A → List A} {u : ℤ → A} {p k : ℕ}
    (h : IsTwoSidedPeriodicPoint η u p) (hη : IsNonErasing η) (hpk : p ≤ k)
    (s : ℕ → List A × A) (hs : IsLetterAdmissibleSequence η (u (-1)) s (k - 1))
    (htop : ((List.range p).map fun t => morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++
      [(s (k - p)).2] ≠ morphIterate η p [u (-1)]) :
    (expansion η k s).length + seedSpan η (u (-1)) (k - p) < seedSpan η (u (-1)) k := by
  let top := expansion η p (fun j => s (j + (k - p)))
  let b := u (-1)
  have hp : 0 < p := h.one_le
  have ht : top ++ [(s (k - p)).2] <+: morphIterate η p [b] := by
    simpa only [top, b, Nat.zero_add] using expansion_prefix η hp (top_admissible hp hpk hs)
  obtain ⟨t, ht⟩ := ht
  have htne : t ≠ [] := by
    intro he
    apply htop
    rw [he, List.append_nil] at ht
    simpa only [top, expansion, b, map_top_block hpk s (fun j x => morphIterate η j x.1)] using ht
  have hlast := left_seed_last h hη
  change (morphIterate η p [b]).getLast? = some b at hlast
  rw [← ht, List.getLast?_append] at hlast
  cases he : t.getLast? with
  | none => exact (htne (List.getLast?_eq_none_iff.mp he)).elim
  | some c =>
      rw [he] at hlast
      have hc : c = b := Option.some.inj hlast
      subst c
      obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.mp he
      have he1 : expansion η k s = morphIterate η (k - p) top ++ expansion η (k - p) s := by
        simpa only [top, Nat.sub_add_cancel hpk] using expansion_add η (k - p) p s
      have he2 : morphIterate η k [b] = morphIterate η (k - p) (top ++ [(s (k - p)).2] ++
          (r ++ [b])) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpk, Nat.add_comm (k - p) p, morphIterate_add]
        rw [← ht, hr]
      have hbelow := bottom_lt η hp hs
      simp only [seedSpan, b, he1, List.length_append, he2, morphIterate_append] at *
      omega

private theorem depth_gap {p k l : ℕ} (hp : 0 < p) (hk : p ∣ k) (hl : p ∣ l)
    (h : l < k) : l ≤ k - p := by
  obtain ⟨i, rfl⟩ := hk
  obtain ⟨j, rfl⟩ := hl
  have hji : j < i := (Nat.mul_lt_mul_left hp).mp h
  have hstep := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hji)
  rw [Nat.mul_succ] at hstep
  omega

private theorem digits_lex_of_expansion_lt {A : Type*} (η : A → List A)
    (hη : IsSubstitution η) {k : ℕ} (hk : 0 < k) {a : A} {s t : ℕ → List A × A}
    (hs : IsLetterAdmissibleSequence η a s (k - 1))
    (ht : IsLetterAdmissibleSequence η a t (k - 1))
    (h : (expansion η k s).length < (expansion η k t).length) : digits k s < digits k t := by
  rw [expansion_length, expansion_length] at h
  exact (tail_injective_and_strictMono η hη k hk a s t hs ht).2.mp h

private theorem cmp_zero {a b : List ℕ}
    (h : a.length < b.length ∨ a.length = b.length ∧ a < b) :
    ComplementRadixLT (0 :: a) (0 :: b) := by
  refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
  rcases h with h | ⟨he, hl⟩
  · exact Or.inl (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using h)
  · exact Or.inr ⟨by simp only [List.length_cons, he], List.Lex.cons hl⟩

private theorem cmp_one {a b : List ℕ}
    (h : b.length < a.length ∨ a.length = b.length ∧ a < b) :
    ComplementRadixLT (1 :: a) (1 :: b) := by
  refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
  rcases h with h | ⟨he, hl⟩
  · exact Or.inl (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using h)
  · exact Or.inr ⟨by simp only [List.length_cons, he], List.Lex.cons hl⟩

private theorem positive_order {A : Type*} {η : A → List A} {u : ℤ → A} {p k l : ℕ}
    (h : IsTwoSidedPeriodicPoint η u p) (hη : IsSubstitution η)
    (hk : 0 < k) (hl : 0 < l) (hkp : p ∣ k) (hlp : p ∣ l)
    (s t : ℕ → List A × A)
    (hs : IsLetterAdmissibleSequence η (u 0) s (k - 1))
    (ht : IsLetterAdmissibleSequence η (u 0) t (l - 1))
    (htop : ((List.range p).map fun i => (s (k - 1 - i)).1).flatten ≠ [])
    (hnum : (expansion η k s).length < (expansion η l t).length) :
    ComplementRadixLT (0 :: digits k s) (0 :: digits l t) := by
  have hp : 0 < p := h.one_le
  have hle : k ≤ l := by
    by_contra! hbad
    have hslo := pos_interval_lower h hη.isNonErasing (Nat.le_of_dvd hk hkp) s hs htop
    have hthi := expansion_lt η hl ht
    change (expansion η l t).length < seedSpan η (u 0) l at hthi
    have hgap := span_mono η hη.isNonErasing (u 0) (depth_gap hp hkp hlp hbad)
    omega
  apply cmp_zero
  rcases hle.lt_or_eq with hlt | rfl
  · exact Or.inl (by simpa only [digits, List.length_map, List.length_reverse,
        List.length_range] using hlt)
  · exact Or.inr ⟨by simp [digits], digits_lex_of_expansion_lt η hη hk hs ht hnum⟩

private theorem negative_order {A : Type*} {η : A → List A} {u : ℤ → A} {p k l N L : ℕ}
    (h : IsTwoSidedPeriodicPoint η u p) (hη : IsSubstitution η)
    (hk : 0 < k) (hl : 0 < l) (hkp : p ∣ k) (hlp : p ∣ l)
    (s t : ℕ → List A × A)
    (hs : IsLetterAdmissibleSequence η (u (-1)) s (k - 1))
    (ht : IsLetterAdmissibleSequence η (u (-1)) t (l - 1))
    (htop : ((List.range p).map fun i => morphIterate η (p - 1 - i) (t (l - 1 - i)).1).flatten ++
      [(t (l - p)).2] ≠ morphIterate η p [u (-1)])
    (hN : N ≤ seedSpan η (u (-1)) k) (hL : L ≤ seedSpan η (u (-1)) l)
    (hsk : (expansion η k s).length = seedSpan η (u (-1)) k - N)
    (htl : (expansion η l t).length = seedSpan η (u (-1)) l - L) (hnum : L < N) :
    ComplementRadixLT (1 :: digits k s) (1 :: digits l t) := by
  have hp : 0 < p := h.one_le
  have hle : l ≤ k := by
    by_contra! hbad
    have hlo := neg_interval_upper h hη.isNonErasing (Nat.le_of_dvd hl hlp) t ht htop
    have hgap := span_mono η hη.isNonErasing (u (-1)) (depth_gap hp hlp hkp hbad)
    omega
  apply cmp_one
  rcases hle.lt_or_eq with hlt | rfl
  · exact Or.inl (by simpa only [digits, List.length_map, List.length_reverse,
        List.length_range] using hlt)
  · exact Or.inr ⟨by simp [digits], digits_lex_of_expansion_lt η hη hk hs ht (by omega)⟩

private theorem positive_data {A : Type*} {η : A → List A} {u : ℤ → A}
    {k N : ℕ} {s : ℕ → List A × A} (hN : 1 ≤ N)
    (hpre : (List.range N).map (fun j : ℕ => u j) = expansion η k s) :
    0 < k ∧ (expansion η k s).length = N := by
  have h := congrArg List.length hpre
  rw [List.length_map, List.length_range] at h
  refine ⟨?_, h.symm⟩
  by_contra! hk
  simp [Nat.eq_zero_of_le_zero hk, expansion] at h
  omega

private theorem negative_data {A : Type*} {η : A → List A} {u : ℤ → A}
    {k N : ℕ} {s : ℕ → List A × A} (hN : 2 ≤ N) (hbound : N ≤ seedSpan η (u (-1)) k)
    (hpre : (List.range (seedSpan η (u (-1)) k - N)).map
      (fun t : ℕ => u ((t : ℤ) - seedSpan η (u (-1)) k)) = expansion η k s) :
    0 < k ∧ (expansion η k s).length = seedSpan η (u (-1)) k - N := by
  have h := congrArg List.length hpre
  rw [List.length_map, List.length_range] at h
  refine ⟨?_, h.symm⟩
  by_contra! hk
  simp [Nat.eq_zero_of_le_zero hk, seedSpan, morphIterate_zero] at hbound
  omega

private theorem order_all {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (n n' : ℤ) (w w' : List ℕ)
    (hw : IsDumontThomasRep η u p n w) (hw' : IsDumontThomasRep η u p n' w') (h : n < n') :
    ComplementRadixLT w w' := by
  have hp := hu.isTwoSidedPeriodicPoint
  have hη : IsSubstitution η := hu.1
  rcases hw with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ |
    ⟨N, k, s, hN, hn, hkp, hs, htop, hpre, rfl⟩ |
    ⟨N, k, s, hN, hn, hkp, hbound, hs, htop, hpre, rfl⟩
  all_goals
    rcases hw' with ⟨hn', rfl⟩ | ⟨hn', rfl⟩ |
      ⟨L, l, t, hL, hn', hlp, ht, htop', hpre', rfl⟩ |
      ⟨L, l, t, hL, hn', hlp, hbound', ht, htop', hpre', rfl⟩
    all_goals try omega
  · obtain ⟨hl, _⟩ := positive_data hL hpre'
    apply cmp_zero
    left
    simpa only [digits, List.length_nil, List.length_map, List.length_reverse, List.length_range]
      using hl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨hk, hkN⟩ := positive_data hN hpre
    obtain ⟨hl, hlL⟩ := positive_data hL hpre'
    have hlt : (expansion η k s).length < (expansion η l t).length := by omega
    exact positive_order hp hη hk hl hkp hlp s t hs ht htop hlt
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨hk, _⟩ := negative_data hN hbound hpre
    apply cmp_one
    left
    simpa only [digits, List.length_nil, List.length_map, List.length_reverse, List.length_range]
      using hk
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨hk, hkN⟩ := negative_data hN hbound hpre
    obtain ⟨hl, hlL⟩ := negative_data hL hbound' hpre'
    exact negative_order hp hη hk hl hkp hlp s t hs ht htop' hbound hbound' hkN hlL (by omega)

end dumontThomasRepresentationOrderProof

open dumontThomasRepresentationOrderProof in
/-- **The Dumont–Thomas representation is increasing.** Let $\eta$ be a substitution and let $u$
be a two-sided periodic point of $\eta$ with least period $p$ whose seed letters $u_{-1}$ and
$u_0$ are growing, that is, $|\eta^j(u_{-1})|$ and $|\eta^j(u_0)|$ tend to infinity with $j$.
Let $n < n'$ be integers, and let $w$ and $w'$ be the Dumont–Thomas complement representations
$\operatorname{rep}_u(n)$ and $\operatorname{rep}_u(n')$ of $n$ and $n'$ for $\eta$, $u$ and $p$.
Then $w \prec w'$ in the complement radix order $\prec$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Proposition 8.2. -/
public theorem dumontThomasRep_strictMono {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (n n' : ℤ) (w w' : List ℕ)
    (hw : IsDumontThomasRep η u p n w) (hw' : IsDumontThomasRep η u p n' w') (h : n < n') :
    ComplementRadixLT w w' :=
  order_all η u p hu n n' w w' hw hw' h

/-- **Two's complement as a Dumont–Thomas numeration system.** Let $\psi$ send each letter of an
alphabet $A$ to a word of length $2$ over $A$, and let $\beta$ be a two-sided infinite word over
$A$ that is a periodic point of $\psi$ with period $1$, that is, $\psi(\beta) = \beta$. For a
finite word $w = w_{k-1} \cdots w_1 w_0$ of natural numbers (most significant digit first), let
$\operatorname{val}_{2c}(w) = \sum_{i=0}^{k-1} w_i 2^i - w_{k-1} 2^k$ be its two's complement
value. Then for every integer $n$ and every such word $w$, $w$ is the Dumont–Thomas complement
representation $\operatorname{rep}_\beta(n)$ of $n$ for $\psi$, $\beta$ and period $1$ if and
only if $w$ is the two's complement representation of $n$: $w$ is nonempty, every digit of $w$
is $0$ or $1$, $w$ does not begin with $00$ or with $11$, and $\operatorname{val}_{2c}(w) = n$.

The hypotheses that $\psi$ is a substitution with a growing seed are implied by this
$2$-uniformity, and period $1$ is automatically the least period.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Proposition 9.1. -/
public theorem dumontThomasRep_uniform_two_iff_twosComplement {A : Type*}
    (ψ : A → List A) (hψ : ∀ c, (ψ c).length = 2) (β : ℤ → A)
    (hβ : IsTwoSidedPeriodicPoint ψ β 1) (n : ℤ) (w : List ℕ) :
    IsDumontThomasRep ψ β 1 n w ↔
      (w ≠ [] ∧ (∀ d ∈ w, d < 2) ∧ ¬ [0, 0] <+: w ∧ ¬ [1, 1] <+: w ∧
        twosComplementValue w = n) := by
  have hgrow (a : A) : Filter.Tendsto (fun k => (morphIterate ψ k [a]).length)
      Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono _ Filter.tendsto_id
    intro k
    rw [morphIterate_length_of_uniform hψ, List.length_singleton, mul_one]
    exact (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hsub : IsSubstitution ψ := IsSubstitution.of_nonempty_images (a := β 0)
    (fun b e => by simpa [e] using hψ b) (hgrow (β 0))
  have hu := IsPeriodicPointWithGrowingSeed.of_least_period hsub hβ
    (fun _ h => h.one_le) (hgrow (β 0)) (hgrow (β (-1)))
  have hlang := (range_dumontThomasRep ψ β 1 hu w).trans
    (mem_dumontThomasLanguage_iff_of_uniform_two ψ hψ β w)
  constructor
  · intro hw
    obtain ⟨hne, hd, hzero, hone⟩ := hlang.mp ⟨n, hw⟩
    exact ⟨hne, hd, hzero, hone, hw.twosComplementValue_eq_of_uniform_two hψ⟩
  · rintro ⟨hne, hd, hzero, hone, hn⟩
    obtain ⟨m, hm⟩ := hlang.mpr ⟨hne, hd, hzero, hone⟩
    rwa [← (hm.twosComplementValue_eq_of_uniform_two hψ).symm.trans hn]
end MetaMathlibExt

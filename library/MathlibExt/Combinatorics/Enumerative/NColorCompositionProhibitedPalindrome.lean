/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.NColorCompositionProhibitedModFour
import all MathlibExt.Combinatorics.Enumerative.NColorCompositionProhibitedModFour
import Mathlib.Data.List.Palindrome

/-!
# Palindromic compositions without parts equal to two

We formalize Hopkins and Wang, *Journal of Integer Sequences* 27 (2024), Article 24.7.8,
Theorem 13, pp. 13–14. We reuse the run codec from `NColorCompositionProhibitedModFour`:
encode a colored part `(k, c)` as `c` followed by `k - c` ones. If the resulting word is
`c :: r`, its image is `r.reverse ++ (2 * c - 5) :: r`. The inverse takes the middle
and right half, replacing the odd middle part `m` by `(m + 5) / 2` before decoding.
At `n = 1, 2`, both sides are empty with the stated truncated weight.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

private abbrev OddPalindromeComposition (s : ℕ) :=
  { c : Composition s //
    (∀ k ∈ c.blocks, k ≠ 2) ∧ c.blocks = c.blocks.reverse ∧ Odd c.blocks.length }

private def mirror (m : ℕ) (r : List ℕ) : List ℕ := r.reverse ++ m :: r

private theorem forall_mem_mirror {P : ℕ → Prop} (m : ℕ) (r : List ℕ) :
    (∀ k ∈ mirror m r, P k) ↔ P m ∧ ∀ k ∈ r, P k := by
  constructor
  · intro h
    exact ⟨h _ (by simp [mirror]), fun k hk => h _ (by simp [mirror, hk])⟩
  · rintro ⟨hm, hr⟩ k hk
    simp only [mirror, List.mem_append, List.mem_reverse, List.mem_cons] at hk
    rcases hk with hk | rfl | hk
    · exact hr k hk
    · exact hm
    · exact hr k hk

private theorem drop_mirror (m : ℕ) (r : List ℕ) :
    (mirror m r).drop ((mirror m r).length / 2) = m :: r := by
  have hlen : (mirror m r).length / 2 = r.reverse.length := by
    simp [mirror]
    omega
  rw [hlen, mirror, List.drop_append_length]

private theorem exists_mirror {w : List ℕ} (h : w.Palindrome) (ho : Odd w.length) :
    ∃ m r, w = mirror m r := by
  induction h with
  | nil => simp at ho
  | singleton m => exact ⟨m, [], rfl⟩
  | @cons_concat x w _ ih =>
    have ho' : Odd w.length := by
      simp only [Nat.odd_iff, List.length_cons, List.length_append, List.length_nil] at ho ⊢
      omega
    obtain ⟨m, r, hr⟩ := ih ho'
    exact ⟨m, r ++ [x], by simp [hr, mirror, List.reverse_append, List.append_assoc]⟩

private def expandCenter : List ℕ → List ℕ
  | [] => []
  | c :: r => mirror (2 * c - 5) r

private def shrinkCenter (w : List ℕ) : List ℕ :=
  (w.drop (w.length / 2)).modifyHead (fun m => (m + 5) / 2)

private theorem shrinkCenter_mirror (m : ℕ) (r : List ℕ) :
    shrinkCenter (mirror m r) = (m + 5) / 2 :: r := by
  rw [shrinkCenter, drop_mirror, List.modifyHead_cons]

private theorem expandCenter_spec (n : ℕ) (w : ColorWord n) :
    (∀ k ∈ expandCenter w.val, ColorToken k) ∧
      (expandCenter w.val).sum = 2 * n - 5 ∧
      expandCenter w.val = (expandCenter w.val).reverse ∧ Odd (expandCenter w.val).length := by
  obtain ⟨w, hw, hh, hs⟩ := w
  cases w with
  | nil => simp at hh
  | cons c r =>
    change 3 ≤ c at hh
    change c + r.sum = n at hs
    simp only [expandCenter]
    refine ⟨(forall_mem_mirror _ _).mpr ⟨?_, (List.forall_mem_cons.mp hw).2⟩, ?_, ?_, ?_⟩
    · change 2 * c - 5 = 1 ∨ 3 ≤ 2 * c - 5
      omega
    · simp only [mirror, List.sum_append, List.sum_reverse, List.sum_cons]
      omega
    · simp [mirror, List.reverse_append, List.append_assoc]
    · simp only [mirror, List.length_append, List.length_reverse, List.length_cons, Nat.odd_iff]
      omega

private theorem shrinkCenter_spec (n : ℕ) (hn : 3 ≤ n)
    (p : OddPalindromeComposition (2 * n - 5)) :
    (∀ k ∈ shrinkCenter p.val.blocks, ColorToken k) ∧
      3 ≤ (shrinkCenter p.val.blocks).head?.getD 0 ∧ (shrinkCenter p.val.blocks).sum = n := by
  obtain ⟨p, htwo, hreverse, hodd⟩ := p
  obtain ⟨m, r, hr⟩ := exists_mirror (List.Palindrome.of_reverse_eq hreverse.symm) hodd
  have hm : 0 < m := p.blocks_pos (by simp [hr, mirror])
  have hs : r.sum + (m + r.sum) = 2 * n - 5 := by
    simpa only [hr, mirror, List.sum_append, List.sum_reverse, List.sum_cons] using p.blocks_sum
  have ht (k : ℕ) (hk : k ∈ r) : ColorToken k := by
    have hmem : k ∈ p.blocks := by simp [hr, mirror, hk]
    have := p.blocks_pos hmem
    have := htwo k hmem
    change k = 1 ∨ 3 ≤ k
    omega
  rw [hr, shrinkCenter_mirror]
  simp only [List.forall_mem_cons, List.head?_cons, Option.getD_some, List.sum_cons]
  exact ⟨⟨Or.inr (by omega), ht⟩, by omega, by omega⟩

private def palindromeWordEquiv (n : ℕ) (hn : 3 ≤ n) :
    ColorWord n ≃ OddPalindromeComposition (2 * n - 5) where
  toFun w :=
    let h := expandCenter_spec n w
    ⟨⟨expandCenter w.val, fun hk => by have := h.1 _ hk; omega, h.2.1⟩,
      fun k hk => by have := h.1 k hk; omega, h.2.2⟩
  invFun p := ⟨shrinkCenter p.val.blocks, shrinkCenter_spec n hn p⟩
  left_inv w := by
    apply Subtype.ext
    change shrinkCenter (expandCenter w.val) = w.val
    obtain ⟨w, _, hh, _⟩ := w
    cases w with
    | nil => simp at hh
    | cons c r =>
      change 3 ≤ c at hh
      rw [expandCenter, shrinkCenter_mirror]
      congr 1
      omega
  right_inv p := by
    apply Subtype.ext
    apply Composition.ext
    change expandCenter (shrinkCenter p.val.blocks) = p.val.blocks
    obtain ⟨m, r, hr⟩ := exists_mirror (List.Palindrome.of_reverse_eq p.property.2.1.symm)
      p.property.2.2
    have hs : r.sum + (m + r.sum) = 2 * n - 5 := by
      simpa only [hr, mirror, List.sum_append, List.sum_reverse, List.sum_cons]
        using p.val.blocks_sum
    rw [hr, shrinkCenter_mirror, expandCenter]
    congr 1
    omega

private theorem smallColorEmpty (n : ℕ) (hn : 1 ≤ n) (hsmall : n < 3) :
    IsEmpty (ColorCompProhibited 1 n) := by
  refine ⟨fun ⟨ps, hp, hs⟩ => ?_⟩
  cases ps with
  | nil => simp at hs; omega
  | cons p ps =>
    have hp := (List.forall_mem_cons.mp hp).1
    change p.1 + (ps.map Prod.fst).sum = n at hs
    omega

private theorem smallPalindromeEmpty (n : ℕ) (hsmall : n < 3) :
    IsEmpty (OddPalindromeComposition (2 * n - 5)) := by
  refine ⟨fun ⟨p, _, _, ho⟩ => ?_⟩
  have hnil := p.blocks_eq_nil.mpr (by omega)
  simp [hnil] at ho

private def prohibitedPalindromeEquiv (n : ℕ) (hn : 1 ≤ n) :
    ColorCompProhibited 1 n ≃ OddPalindromeComposition (2 * n - 5) :=
  if h : 3 ≤ n then
    have he : n - 2 + 2 = n := by omega
    let e : ColorCompProhibited 1 n ≃ ColorWord n := he ▸ colorWordEquiv (n - 2)
    e.trans (palindromeWordEquiv n h)
  else
    @Equiv.equivOfIsEmpty _ _ (smallColorEmpty n hn (by omega)) (smallPalindromeEmpty n (by omega))

/-- **n-color compositions without colors 1, 2 and palindromic compositions.** For every natural
number $n \ge 1$, there is a bijection between $\mathrm{CCo}_{\widehat{1,2}}(n)$, the $n$-color
compositions of $n$ in which no part has color $1$ or $2$, and the palindromic compositions of
$\max(2n-5, 0)$ that have no part equal to $2$ and an odd number of parts.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 13. -/
public theorem nonempty_equiv_colorCompProhibited_one_palindromic
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (ColorCompProhibited 1 n ≃
      { c : Composition (2 * n - 5) //
        (∀ k ∈ c.blocks, k ≠ 2) ∧ c.blocks = c.blocks.reverse ∧
          Odd c.blocks.length }) :=
  ⟨prohibitedPalindromeEquiv n hn⟩

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Compositions without colors 1 and 2 and parts 1 or 2 modulo 4

We formalize Hopkins and Wang's Theorem 12. Encode a colored part `(k, c)` by `c`
followed by `k - c` ones, then subtract two from the first token. Split a token
`k` of residue `3` or `0` into `(k - 2, 2)`. To undo the splitting, read the parts
from right to left, joining the current part with a surviving `2` immediately to
its right. This leaves at most one `2`, at the start of the word. Adding two to the
first token then restores the encoding of the colored composition.

The run codec for ones adapts the run parser in `NColorCompositionAllowedModThree`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-- **n-color compositions with two prohibited consecutive colors.** For natural numbers $b$ and
$n$, $\mathrm{CCo}_{\widehat{b,b+1}}(n)$ is the set of $n$-color compositions of $n$ in which no
part has color $b$ or $b+1$: finite sequences of pairs $(k_1, c_1), \dots, (k_m, c_m)$ of natural
numbers (part $k_i$ with color $c_i$) such that $1 \le c_i \le k_i$, $c_i \ne b$ and
$c_i \ne b+1$ for every $i$, and $k_1 + \dots + k_m = n$. -/
def ColorCompProhibited (b n : ℕ) : Type :=
  { l : List (ℕ × ℕ) //
    (∀ pc ∈ l, 1 ≤ pc.2 ∧ pc.2 ≤ pc.1 ∧ pc.2 ≠ b ∧ pc.2 ≠ b + 1) ∧
      (l.map Prod.fst).sum = n }

private abbrev ValidColor (p : ℕ × ℕ) : Prop :=
  1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≠ 1 ∧ p.2 ≠ 1 + 1

private abbrev ColorToken (k : ℕ) : Prop := k = 1 ∨ 3 ≤ k

private def encodeColors : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => p.2 :: (List.replicate (p.1 - p.2) 1 ++ encodeColors ps)

-- The first component counts leading ones not belonging to any colored part.
private def readColors : List ℕ → ℕ × List (ℕ × ℕ)
  | [] => (0, [])
  | k :: ks =>
    let r := readColors ks
    if k = 1 then (r.1 + 1, r.2) else (0, (k + r.1, k) :: r.2)

private theorem readColors_replicate_append (j : ℕ) (w : List ℕ) :
    readColors (List.replicate j 1 ++ w) = ((readColors w).1 + j, (readColors w).2) := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, readColors, ih, Nat.add_assoc]

private theorem readColors_encodeColors (ps : List (ℕ × ℕ)) (h : ∀ p ∈ ps, ValidColor p) :
    readColors (encodeColors ps) = (0, ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp h
    have hsize : p.2 + (p.1 - p.2) = p.1 := by omega
    simp [encodeColors, readColors, hp.2.2.1, readColors_replicate_append, ih hps, hsize]

private theorem replicate_append_encodeColors_readColors (w : List ℕ) :
    List.replicate (readColors w).1 1 ++ encodeColors (readColors w).2 = w := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    by_cases hk : k = 1
    · subst k
      simp [readColors, List.replicate_succ, ih]
    · simp [readColors, hk, encodeColors, ih]

private theorem encodeColors_readColors (w : List ℕ) (h : 3 ≤ w.head?.getD 0) :
    encodeColors (readColors w).2 = w := by
  have hzero : (readColors w).1 = 0 := by
    cases w with
    | nil => rfl
    | cons k ks =>
      change 3 ≤ k at h
      have hk : k ≠ 1 := by omega
      simp [readColors, hk]
  simpa [hzero] using replicate_append_encodeColors_readColors w

private theorem readColors_valid (w : List ℕ) (h : ∀ k ∈ w, ColorToken k) :
    ∀ p ∈ (readColors w).2, ValidColor p := by
  induction w with
  | nil => simp [readColors]
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.forall_mem_cons.mp h
    by_cases he : k = 1
    · simpa [readColors, he] using ih hks
    · simp only [readColors, ite_eq_right he, List.forall_mem_cons]
      refine ⟨?_, ih hks⟩
      change 1 ≤ k ∧ k ≤ k + (readColors ks).1 ∧ k ≠ 1 ∧ k ≠ 1 + 1
      omega

private theorem encodeColors_valid (ps : List (ℕ × ℕ)) (h : ∀ p ∈ ps, ValidColor p) :
    ∀ k ∈ encodeColors ps, ColorToken k := by
  induction ps with
  | nil => simp [encodeColors]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp h
    simp only [encodeColors, List.forall_mem_cons]
    refine ⟨by change p.2 = 1 ∨ 3 ≤ p.2; omega, fun k hk => ?_⟩
    rcases List.mem_append.mp hk with hk | hk
    · exact Or.inl (List.eq_of_mem_replicate hk)
    · exact ih hps k hk

private theorem sum_encodeColors (ps : List (ℕ × ℕ)) (h : ∀ p ∈ ps, ValidColor p) :
    (encodeColors ps).sum = (ps.map Prod.fst).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp h
    simp [encodeColors, ih hps]
    omega

private abbrev ColorWord (n : ℕ) :=
  {w : List ℕ // (∀ k ∈ w, ColorToken k) ∧ 3 ≤ w.head?.getD 0 ∧ w.sum = n}

private def colorWordEquiv (n : ℕ) : ColorCompProhibited 1 (n + 2) ≃ ColorWord (n + 2) where
  toFun p := ⟨encodeColors p.val, encodeColors_valid _ p.property.1, by
    obtain ⟨ps, hp, hs⟩ := p
    cases ps with
    | nil => simp at hs
    | cons q qs =>
      have hq := (List.forall_mem_cons.mp hp).1
      change 3 ≤ q.2
      omega,
    (sum_encodeColors _ p.property.1).trans p.property.2⟩
  invFun w := ⟨(readColors w.val).2, readColors_valid _ w.property.1, by
    rw [← sum_encodeColors _ (readColors_valid _ w.property.1),
      encodeColors_readColors _ w.property.2.1]
    exact w.property.2.2⟩
  left_inv p := Subtype.ext (congrArg Prod.snd (readColors_encodeColors _ p.property.1))
  right_inv w := Subtype.ext (encodeColors_readColors _ w.property.2.1)

-- Only the first token may be a literal two before splitting.
private abbrev Shifted (w : List ℕ) : Prop :=
  (∀ k ∈ w, 0 < k) ∧ ∀ k ∈ w.tail, k ≠ 2

private abbrev ShiftedWord (n : ℕ) := {w : List ℕ // Shifted w ∧ w.sum = n}

private def shiftWordEquiv (n : ℕ) (hn : 1 ≤ n) : ColorWord (n + 2) ≃ ShiftedWord n where
  toFun w := ⟨w.val.modifyHead (· - 2), by
    obtain ⟨w, hw, hh, hs⟩ := w
    cases w with
    | nil => simp at hh
    | cons k ks =>
      obtain ⟨_, hks⟩ := List.forall_mem_cons.mp hw
      change 3 ≤ k at hh
      change k + ks.sum = n + 2 at hs
      simp only [List.modifyHead_cons, Shifted, List.forall_mem_cons, List.tail_cons,
        List.sum_cons]
      exact ⟨⟨⟨by omega, fun a ha => by have := hks a ha; omega⟩,
        fun a ha => by have := hks a ha; omega⟩, by omega⟩⟩
  invFun w := ⟨w.val.modifyHead (· + 2), by
    obtain ⟨w, ⟨hw, ht⟩, hs⟩ := w
    cases w with
    | nil => change 0 = n at hs; omega
    | cons k ks =>
      obtain ⟨hk, hks⟩ := List.forall_mem_cons.mp hw
      change k + ks.sum = n at hs
      simp only [List.modifyHead_cons, List.forall_mem_cons, List.head?_cons, Option.getD_some,
        List.sum_cons]
      exact ⟨⟨Or.inr (by omega), fun a ha => by have := hks a ha; have := ht a ha; omega⟩,
        by omega, by omega⟩⟩
  left_inv w := by
    apply Subtype.ext
    obtain ⟨w, _, hh, _⟩ := w
    cases w with
    | nil => rfl
    | cons k ks =>
      change 3 ≤ k at hh
      change (k - 2 + 2) :: ks = k :: ks
      rw [Nat.sub_add_cancel (by omega : 2 ≤ k)]
  right_inv w := by
    apply Subtype.ext
    obtain ⟨w, _⟩ := w
    cases w with
    | nil => rfl
    | cons k ks =>
      change (k + 2 - 2) :: ks = k :: ks
      simp

private abbrev ValidResidue (k : ℕ) : Prop := k % 4 = 1 ∨ k % 4 = 2

private def splitPart (k : ℕ) : List ℕ :=
  if ValidResidue k then [k] else [k - 2, 2]

private def splitWord : List ℕ → List ℕ
  | [] => []
  | k :: ks => splitPart k ++ splitWord ks

private def joinPart (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | x :: xs => if x = 2 then (k + 2) :: xs else k :: x :: xs

private def joinWord : List ℕ → List ℕ
  | [] => []
  | k :: ks => joinPart k (joinWord ks)

private theorem splitWord_valid (w : List ℕ) (h : ∀ k ∈ w, 0 < k) :
    ∀ k ∈ splitWord w, ValidResidue k := by
  induction w with
  | nil => simp [splitWord]
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.forall_mem_cons.mp h
    by_cases hr : ValidResidue k
    · simpa only [splitWord, splitPart, ite_eq_left hr, List.singleton_append, List.forall_mem_cons]
        using And.intro hr (ih hks)
    · have hd : ValidResidue (k - 2) := by
        simp only [ValidResidue] at hr ⊢
        omega
      have htwo : ValidResidue 2 := Or.inr rfl
      simpa only [splitWord, splitPart, ite_eq_right hr, List.cons_append, List.nil_append,
        List.forall_mem_cons] using And.intro hd (And.intro htwo (ih hks))

private theorem sum_splitWord (w : List ℕ) (h : ∀ k ∈ w, 0 < k) :
    (splitWord w).sum = w.sum := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.forall_mem_cons.mp h
    by_cases hr : ValidResidue k
    · simp [splitWord, splitPart, hr, ih hks]
    · have hge : 2 ≤ k := by
        simp only [ValidResidue] at hr
        omega
      simp [splitWord, splitPart, hr, ih hks, ← Nat.add_assoc, Nat.sub_add_cancel hge]

private theorem joinWord_shifted (w : List ℕ) (h : ∀ k ∈ w, ValidResidue k) :
    Shifted (joinWord w) := by
  induction w with
  | nil => simp [joinWord, Shifted]
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.forall_mem_cons.mp h
    change k % 4 = 1 ∨ k % 4 = 2 at hk
    have hp : 0 < k := by omega
    have ht := ih hks
    cases he : joinWord ks with
    | nil => simp [joinWord, he, joinPart, Shifted, hp]
    | cons x xs =>
      rw [he] at ht
      obtain ⟨hpos, htail⟩ := ht
      change ∀ a ∈ xs, a ≠ 2 at htail
      by_cases h2 : x = 2
      · rw [joinWord, he, joinPart, ite_eq_left h2]
        exact ⟨List.forall_mem_cons.mpr ⟨by omega, (List.forall_mem_cons.mp hpos).2⟩, htail⟩
      · rw [joinWord, he, joinPart, ite_eq_right h2]
        exact ⟨List.forall_mem_cons.mpr ⟨hp, hpos⟩, List.forall_mem_cons.mpr ⟨h2, htail⟩⟩

private theorem joinPart_of_no_two (k : ℕ) (w : List ℕ) (h : 2 ∉ w) :
    joinPart k w = k :: w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    have hx : x ≠ 2 := fun he => h (by simp [he])
    simp [joinPart, hx]

private theorem joinWord_splitWord (w : List ℕ) (h : Shifted w) :
    joinWord (splitWord w) = w := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.forall_mem_cons.mp h.1
    have hn : 2 ∉ ks := fun he => (h.2 2 he) rfl
    have hi := ih ⟨hks, fun x hx he => hn (he ▸ List.mem_of_mem_tail hx)⟩
    by_cases hr : ValidResidue k
    · simp [splitWord, splitPart, hr, joinWord, hi, joinPart_of_no_two _ _ hn]
    · have hge : 2 ≤ k := by
        simp only [ValidResidue] at hr
        omega
      simp only [splitWord, splitPart, ite_eq_right hr, List.cons_append, List.nil_append,
        joinWord, hi]
      rw [joinPart_of_no_two _ _ hn]
      simp [joinPart, Nat.sub_add_cancel hge]

private theorem splitWord_joinPart (k : ℕ) (hk : ValidResidue k) (w : List ℕ) :
    splitWord (joinPart k w) = k :: splitWord w := by
  cases w with
  | nil => simp [joinPart, splitWord, splitPart, hk]
  | cons x xs =>
    by_cases h2 : x = 2
    · subst x
      have hn : ¬ ValidResidue (k + 2) := by
        simp only [ValidResidue] at hk ⊢
        omega
      have htwo : ValidResidue 2 := Or.inr rfl
      simp [joinPart, splitWord, splitPart, hn, htwo]
    · simp [joinPart, h2, splitWord, splitPart, hk]

private theorem splitWord_joinWord (w : List ℕ) (h : ∀ k ∈ w, ValidResidue k) :
    splitWord (joinWord w) = w := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.forall_mem_cons.mp h
    rw [joinWord, splitWord_joinPart k hk, ih hks]

private def splitWordEquiv (n : ℕ) :
    ShiftedWord n ≃ {c : Composition n // ∀ k ∈ c.blocks, ValidResidue k} where
  toFun w := ⟨⟨splitWord w.val, fun {k} hk => by
    have h := splitWord_valid _ w.property.1.1 k hk
    omega,
    (sum_splitWord _ w.property.1.1).trans w.property.2⟩, splitWord_valid _ w.property.1.1⟩
  invFun c := ⟨joinWord c.val.blocks, joinWord_shifted _ c.property, by
    rw [← sum_splitWord _ (joinWord_shifted _ c.property).1, splitWord_joinWord _ c.property]
    exact c.val.blocks_sum⟩
  left_inv w := Subtype.ext (joinWord_splitWord _ w.property.1)
  right_inv c := Subtype.ext (Composition.ext (splitWord_joinWord _ c.property))

private def modFourEquiv (n : ℕ) (hn : 1 ≤ n) :
    ColorCompProhibited 1 (n + 2) ≃ {c : Composition n // ∀ k ∈ c.blocks, ValidResidue k} :=
  (colorWordEquiv n).trans ((shiftWordEquiv n hn).trans (splitWordEquiv n))

/-- **n-color compositions without colors 1, 2 and compositions with parts 1, 2 mod 4.** For
every natural number $n \ge 1$, there is a bijection between $\mathrm{CCo}_{\widehat{1,2}}(n+2)$,
the $n$-color compositions of $n+2$ in which no part has color $1$ or $2$, and the compositions of
$n$ all of whose parts are congruent to $1$ or $2$ modulo $4$.

The hypothesis $n \ge 1$ is needed: at $n = 0$ the two sets have $0$ and $1$ elements.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 12. -/
theorem nonempty_equiv_colorCompProhibited_one_composition_mod_four
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (ColorCompProhibited 1 (n + 2) ≃
      { c : Composition n // ∀ k ∈ c.blocks, k % 4 = 1 ∨ k % 4 = 2 }) :=
  ⟨modFourEquiv n hn⟩

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

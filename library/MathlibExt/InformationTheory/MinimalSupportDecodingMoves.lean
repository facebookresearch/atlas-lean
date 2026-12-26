/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Minimal moves for binary decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. Vadhan defines Hamming distance
and asks about minimum weight for linear codes. The disjoint decomposition and the weight
equivalences for minimal members are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.MinimalSupportDecodingMoves
open Finset
open scoped symmDiff
variable {I : Type*} [DecidableEq I]

/-- **Elementary decoding move.** In a family of finite supports, an elementary support is
a nonempty member containing no strictly smaller nonempty member. Minimality is by inclusion,
not by cardinality among unrelated words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. Problem 5.4(2) asks about
minimum distance and weight. M. Scotti, *Recent advances on minimal codes*, arXiv:2411.11882,
Definition 2.2 (not read; unverified): minimal codewords, of which this is the support version;
the extension to arbitrary families of finite sets is defined here. -/
def Atom (C : Set (Finset I)) (S : Finset I) :=
  S ∈ C ∧ S.Nonempty ∧ ∀ T ∈ C, T ⊂ S → ¬T.Nonempty

/-- **Disjoint elementary decomposition.** Suppose finite binary supports are closed under
symmetric difference, as for a binary linear code. Each member is the disjoint union of a
list of elementary members. The union of the empty list represents the zero word. No finite
dimension of the ambient coordinate space is needed because each word has finite support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. The source's linear-code
exercise does not give this decomposition; the support induction is proved here. -/
theorem decompose (C : Set (Finset I)) (hc : ∀ S ∈ C, ∀ T ∈ C, S ∆ T ∈ C)
    (S : Finset I) (hS : S ∈ C) : ∃ L : List (Finset I), (∀ A ∈ L, Atom C A) ∧
      L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ = S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · by_cases el : Atom C S
      · exact ⟨[S],by simpa using el,by simp,by simp⟩
      · have ex : ∃ T ∈ C, T ⊂ S ∧ T.Nonempty := by
          by_contra hnone
          apply el
          refine ⟨hS, ne, ?_⟩
          intro T hT hlt ht
          exact hnone ⟨T, hT, hlt, ht⟩
        obtain ⟨T,hT,lt,nt⟩ := ex
        have sub := lt.subset
        have rest : S \ T ∈ C := by
          have e : S ∆ T = S \ T := by ext x; simp [mem_symmDiff]; grind
          rw [← e]; exact hc _ hS _ hT
        have small : S \ T ⊂ S := ssubset_iff_of_subset sdiff_subset |>.mpr (by
          obtain ⟨i,hi⟩ := nt; exact ⟨i,sub hi,by simp [hi]⟩)
        obtain ⟨L,hL,dL,eL⟩ := ih T lt hT; obtain ⟨R,hR,dR,eR⟩ := ih _ small rest
        have inc (M : List (Finset I)) : ∀ A ∈ M, A ⊆ M.foldr (· ∪ ·) ∅ := by
          induction M with
          | nil => simp
          | cons a M h => intro A ha; rcases List.mem_cons.mp ha with rfl|hm
                          · exact subset_union_left
                          · exact (h _ hm).trans subset_union_right
        refine ⟨L++R,?_,?_,?_⟩
        · intro A ha; exact (List.mem_append.mp ha).elim (hL A) (hR A)
        · rw [List.pairwise_append]; refine ⟨dL,dR,?_⟩; intro A hA B hB
          have al := inc L A hA; have br := inc R B hB; rw [eL] at al; rw [eR] at br
          exact disjoint_left.mpr fun i ai bi ↦ (mem_sdiff.mp (br bi)).2 (al ai)
        · have accum (M : List (Finset I)) (U : Finset I) :
              M.foldr (· ∪ ·) U = M.foldr (· ∪ ·) ∅ ∪ U := by
            induction M with
            | nil => simp
            | cons a M h => simp [h,union_assoc]
          rw [List.foldr_append,eR,accum,eL]; ext x; simp; grind
    · exact ⟨[],by simp,by simp,by simpa using (not_nonempty_iff_eq_empty.mp ne).symm⟩

/-- **Nonnegative and positive weight on minimal members.** Let `C` be a family of finite sets
closed under symmetric difference and let `w` be arbitrary real weights on the coordinates. Then
(a) every member of `C` has nonnegative total weight if and only if every inclusion-minimal
nonempty member does, and (b) every nonempty member of `C` has positive total weight if and only
if every inclusion-minimal nonempty member does.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. The book defines Hamming
distance; both weight equivalences are derived here. -/
theorem optimal (C : Set (Finset I)) (hc : ∀ S ∈ C, ∀ T ∈ C, S ∆ T ∈ C) (w : I → ℝ) :
    ((∀ S ∈ C, 0 ≤ ∑ i ∈ S, w i) ↔ ∀ S, Atom C S → 0 ≤ ∑ i ∈ S, w i) ∧
    ((∀ S ∈ C, S.Nonempty → 0 < ∑ i ∈ S, w i) ↔ ∀ S, Atom C S → 0 < ∑ i ∈ S, w i) := by
  have split (S : Finset I) (hs : S ∈ C) (hn : S.Nonempty) (ha : ¬Atom C S) :
      ∃ T ∈ C, T ⊂ S ∧ T.Nonempty ∧ S \ T ∈ C ∧ S \ T ⊂ S ∧ (S \ T).Nonempty := by
    obtain ⟨T,ht,sub,nt⟩ : ∃ T ∈ C, T ⊂ S ∧ T.Nonempty := by
      by_contra hnone
      apply ha
      refine ⟨hs, hn, ?_⟩
      intro T hT hlt ht
      exact hnone ⟨T, hT, hlt, ht⟩
    have eq : S ∆ T = S \ T := by ext x; simp [mem_symmDiff]; grind [sub.subset]
    have sm : S \ T ⊂ S := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨i,hi⟩ := nt; exact ⟨i,sub.subset hi,by simp [hi]⟩)
    exact ⟨T,ht,sub,nt,eq ▸ hc _ hs _ ht,sm,sdiff_nonempty.mpr sub.not_ge⟩
  have inductionMove (P : ℝ → Prop) (add : ∀ a b, P a → P b → P (a+b))
      (localH : ∀ S, Atom C S → P (∑ i ∈ S, w i)) (S : Finset I) (hs : S ∈ C) (hn : S.Nonempty) :
      P (∑ i ∈ S, w i) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases a : Atom C S
      · exact localH _ a
      · obtain ⟨T,ht,lt,nt,hr,sm,nr⟩ := split S hs hn a
        rw [← sum_sdiff (f := w) lt.subset]; exact add _ _ (ih _ sm hr nr) (ih _ lt ht nt)
  constructor
  · refine ⟨fun h S a ↦ h S a.1,?_⟩; intro h S hs; by_cases e : S.Nonempty
    · exact inductionMove _ (fun _ _ ↦ add_nonneg) h S hs e
    · simp [not_nonempty_iff_eq_empty.mp e]
  · exact ⟨fun h S a ↦ h S a.1 a.2.1,inductionMove _ (fun _ _ ↦ add_pos)⟩

/-- **Binary linear codes satisfy support closure.** Over the two-element field on a finite
coordinate set, the family of supports of words of a linear code is closed under symmetric
difference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. The source defines linear
codes over finite fields. This support-level bridge uses specifically the binary field. -/
theorem binary [Fintype I] (C : Submodule (ZMod 2) (I → ZMod 2)) :
    let family : Set (Finset I) := {S | ∃ x ∈ C, S = univ.filter (fun i ↦ x i ≠ 0)}
    ∀ S ∈ family, ∀ T ∈ family, S ∆ T ∈ family := by
  intro family S hS T hT
  obtain ⟨x,hx,ex⟩ := hS; obtain ⟨y,hy,ey⟩ := hT; subst S; subst T
  refine ⟨x+y,C.add_mem hx hy,?_⟩
  have iff : ∀ a b : ZMod 2, ((a ≠ 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = 0)) ↔ a+b ≠ 0 := by decide +kernel
  ext i; simp [mem_symmDiff,iff]

end MathlibExt.InformationTheory.MinimalSupportDecodingMoves

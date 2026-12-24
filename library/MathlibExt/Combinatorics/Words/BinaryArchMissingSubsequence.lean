/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Shortest absent subsequences in binary words -/

@[expose] public section
namespace ArchWitness

/-- **Expand a complete block whose last bit is the first occurrence of its kind.**
The positive initial run and the closing, opposite bit make this a shortest prefix
containing both letters. The stored natural number is the initial run length minus one.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, subsequences and the binary alphabet, pp. 77–79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, for the
definition of subsequence. This block is an arch over $\{0,1\}$ in the sense of
L. Barker, P. Fleischmann, K. Harwardt, F. Manea and D. Nowotka,
*Scattered factor-universality of words*, DLT 2020 (arXiv:2003.04629), Definition 6, which
credits the arch factorisation to J.-J. Hébrard, *An algorithm for distinguishing efficiently
bit-strings by their subsequences*, Theoret. Comput. Sci. 82 (1991) (not read; unverified). -/
def block (p : Bool × Nat) := List.replicate (p.2+1) (!p.1) ++ [p.1]

/-- **Every finite binary word has a complete-block decomposition and a monochromatic tail.**
A new last letter either extends the current tail or, when it introduces its other bit,
finishes a complete block and leaves an empty tail. The empty tail has no preferred bit.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, subsequences and the binary alphabet, pp. 77–79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, for the
definition of subsequence. The decomposition is the arch factorisation of
L. Barker, P. Fleischmann, K. Harwardt, F. Manea and D. Nowotka,
*Scattered factor-universality of words*, DLT 2020 (arXiv:2003.04629), Definition 6, credited
there to J.-J. Hébrard, *An algorithm for distinguishing efficiently bit-strings by their
subsequences*, Theoret. Comput. Sci. 82 (1991) (not read; unverified). -/
theorem decompose (w : List Bool) :
    ∃ (ps : List (Bool × Nat)) (k : Nat) (b : Bool),
      w=ps.flatMap block ++ List.replicate k b := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],0,false,rfl⟩
  | append_singleton w a ih =>
    obtain ⟨ps,k,b,rfl⟩ := ih; cases k with
    | zero => exact ⟨ps,1,a,by simp⟩
    | succ k =>
      by_cases e : b=a
      · exact ⟨ps,k+2,a,by simp [e,List.append_assoc,List.replicate_succ']⟩
      · have opp : b=!a := (show ∀ b a : Bool,b≠a → b=!a by decide) b a e
        exact ⟨ps++[(a,k)],0,false,by simp [block,opp,List.append_assoc]⟩

/-- **The closing bits followed by a missing tail bit give a shortest absent subsequence.**
With $k$ complete blocks, any word of length at most $k$ can take one requested letter
from each successive block. To embed the sequence of closing bits one cannot get past
its $i$th letter before the $i$th block closes. The opposite of the tail bit therefore
prevents embedding the final letter. This includes a word consisting solely of its tail.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, subsequences and the binary alphabet, pp. 77–79,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, for the
definition of subsequence. That a word with $k$ arches contains every word of length $k$, and
that the arches' last letters followed by a letter missing from the rest give an absent
subsequence, are in L. Barker, P. Fleischmann, K. Harwardt, F. Manea and D. Nowotka,
*Scattered factor-universality of words*, DLT 2020 (arXiv:2003.04629), Remark 7 and the proof
of Proposition 12. -/
theorem missing (ps : List (Bool × Nat)) (r : Nat) (b : Bool) :
    let w := ps.flatMap block ++ List.replicate r b
    (∀ v : List Bool, v.length≤ps.length → v.Sublist w) ∧ ¬(ps.map Prod.fst++[!b]).Sublist w := by
  have drop (a : Bool) (v z : List Bool) (n : Nat) :
      (a::v).Sublist (List.replicate n (!a)++a::z) ↔ v.Sublist z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,List.cons_sublist_cons']; simp [ih]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,k⟩ := p; dsimp only at ih ⊢; obtain ⟨all,no⟩ := ih
    constructor
    · intro v le; cases v with
      | nil => simp
      | cons c v =>
        have hc : c ∈ block (a,k) := by cases a <;> cases c <;> simp [block]
        have hv := all v (by simpa using le)
        simpa only [List.flatMap_cons,List.singleton_append,List.append_assoc] using
          (List.singleton_sublist.mpr hc).append hv
    · simpa [block,List.append_assoc,drop] using no

end ArchWitness

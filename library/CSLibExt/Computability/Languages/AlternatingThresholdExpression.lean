/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.FunnelBound
public import Cslib.Computability.Languages.RegularLanguage

/-! # Regular expressions for thresholds on adjacent bit changes -/

@[expose] public section

namespace AlternatingThreshold

open Cslib.Algorithms.Lean.BinarySearchTree.AccessModel (alternationCount)

/-- **Counting changes from the preceding bit.**
Given the last bit of a nonempty prefix, count only new changes as the remaining list is read.
The first bit of the remaining list is compared to the supplied predecessor.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.10.2, p. 79, defines changes using adjacent pairs. The accumulator separates
the preceding bit from the unread suffix. -/
private def scan (b : Bool) : List Bool → ℕ
  | [] => 0
  | c :: v => (if c = b then 0 else 1) + scan c v

private theorem alternationCount_cons (b : Bool) (w : List Bool) :
    alternationCount (b :: w) = scan b w := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih =>
    rw [alternationCount, ih, scan]
    cases b <;> cases c <;> rfl

/-- **Expression witnessing at least a given number of bit changes.**
With initial bit $b$ and required count $k$, the expression for zero begins with $b$ and then
permits any suffix. For $k+1$ it first consumes a positive run of $b$, then calls the expression
for $k$ starting with the opposite bit. As a result earlier runs cannot borrow a change from
an arbitrary part of the final suffix.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.10.2, Lemma 2.10.6 and its proof, p. 79, displays the two starting-bit
branches for four changes and extends the construction to arbitrary bounds. -/
def branch (b : Bool) : ℕ → RegularExpression Bool
  | 0 => RegularExpression.char b *
      (RegularExpression.char false + RegularExpression.char true).star
  | k+1 => RegularExpression.char b * ((RegularExpression.char b).star * branch (!b) k)

private theorem anySuffix (w : List Bool) :
    w ∈ (RegularExpression.char false + RegularExpression.char true).star.matches' := by
  apply Language.mem_kstar.mpr
  refine ⟨w.map (fun c => [c]),?_,?_⟩
  · induction w with
    | nil => rfl
    | cons c w ih => exact congrArg (c :: ·) ih
  intro u hu
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem unary (b : Bool) (w : List Bool) : w ∈ (RegularExpression.char b).star.matches' ↔
    ∃ j, w = List.replicate j b := by
  rw [RegularExpression.matches'_star,Language.mem_kstar]
  constructor
  · rintro ⟨ss,rfl,hss⟩
    induction ss with
    | nil => exact ⟨0,rfl⟩
    | cons u ss ih =>
      obtain rfl : u = [b] := hss u List.mem_cons_self
      obtain ⟨j,hj⟩ := ih (fun v hv => hss v (List.mem_cons_of_mem _ hv))
      exact ⟨j+1,by simp [hj,List.replicate_succ]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨List.replicate j [b],by simp,fun _ hu => (List.eq_of_mem_replicate hu) ▸ rfl⟩

private theorem splitRun (b : Bool) (w : List Bool) :
    (∃ j, w = List.replicate j b) ∨ ∃ j v, w = List.replicate j b ++ (!b)::v := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons c w ih =>
    by_cases he : c = b
    · subst c
      rcases ih with ⟨j,rfl⟩ | ⟨j,v,rfl⟩
      · exact Or.inl ⟨j+1,List.replicate_succ.symm⟩
      · exact Or.inr ⟨j+1,v,by rw [List.replicate_succ,List.cons_append]⟩
    · exact Or.inr ⟨0,w,by simp [Bool.eq_not_of_ne he]⟩

private theorem skipRun (b : Bool) (j : ℕ) (w : List Bool) :
    scan b (List.replicate j b ++ w) = scan b w := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ,scan,ih]

private theorem branch_spec (b : Bool) (k : ℕ) (w : List Bool) : w ∈ (branch b k).matches' ↔
    ∃ v, w = b::v ∧ k ≤ scan b v := by
  induction k generalizing b w with
  | zero =>
    change w ∈ (RegularExpression.char b).matches' * _ ↔ _
    rw [Language.mem_mul]
    constructor
    · rintro ⟨x,hx,v,_,rfl⟩
      obtain rfl : x = [b] := hx
      exact ⟨v,rfl,Nat.zero_le _⟩
    · rintro ⟨v,rfl,_⟩; exact ⟨[b],rfl,v,anySuffix v,rfl⟩
  | succ k ih =>
    change w ∈ (RegularExpression.char b).matches' *
      ((RegularExpression.char b).star.matches' * (branch (!b) k).matches') ↔ _
    rw [Language.mem_mul]
    constructor
    · rintro ⟨x,hx,s,hs,rfl⟩
      obtain rfl : x = [b] := hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hs
      obtain ⟨j,rfl⟩ := (unary b u).mp hu
      obtain ⟨t,rfl,ht⟩ := (ih _ _).mp hv
      exact ⟨List.replicate j b ++ (!b)::t,rfl,by rw [skipRun]; simp [scan]; omega⟩
    · rintro ⟨v,rfl,hv⟩
      refine ⟨[b],rfl,v,?_,rfl⟩
      rcases splitRun b v with ⟨j,rfl⟩ | ⟨j,t,rfl⟩
      · have hs := skipRun b j []; simp [scan] at hs
        omega
      · refine Language.mem_mul.mpr ⟨_,(unary _ _).mpr ⟨j,rfl⟩,_,(ih _ _).mpr ⟨t,rfl,?_⟩,rfl⟩
        rw [skipRun] at hv
        simp [scan] at hv
        omega

/-- **The two threshold branches describe exactly the complement of bounded alternation.**
For a natural budget $n$, the union of the two expressions asking for $n+1$ changes matches
exactly the words exceeding $n$. Consequently the language staying within budget is regular.
At budget zero this includes the empty word and every constant word; the forbidden expression
still needs a genuine change, not merely one letter. The changes of a word are counted by
`alternationCount`: each position whose bit differs from the next bit counts once, regardless of
direction, so a run of identical letters contributes nothing inside the run.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.10.2, Lemma 2.10.6 and the displayed expression on p. 79, constructs the
complement and deduces regularity. The statement here includes the zero-budget boundary. -/
theorem threshold (n : ℕ) :
    (∀ w, w ∈ (branch false (n+1) + branch true (n+1)).matches' ↔
      n < alternationCount w) ∧
    Language.IsRegular ({w | alternationCount w ≤ n} : Language Bool) := by
  have h (w : List Bool) : w ∈ (branch false (n+1) + branch true (n+1)).matches' ↔
      n < alternationCount w := by
    rw [RegularExpression.matches'_add,Language.mem_add]
    simp only [branch_spec]
    cases w with
    | nil => simp [alternationCount]
    | cons b w => cases b <;> simp [alternationCount_cons]
  refine ⟨h,?_⟩
  let R := branch false (n+1) + branch true (n+1)
  have he : ({w | alternationCount w ≤ n} : Language Bool) = R.matches'ᶜ := by
    ext w
    change alternationCount w ≤ n ↔ ¬ w ∈ R.matches'
    rw [h]
    omega
  rw [he]
  exact (Cslib.Language.IsRegular.regex R).compl

end AlternatingThreshold

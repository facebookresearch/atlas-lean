/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# Common centers of three binary words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses the two-word overlap
test for ordinary open Hamming balls. The simultaneous three-parent construction for closed
integer budgets and the failure for four parents are local.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CommonCenterThreeBinaryWords
open Finset
variable {I : Type*} [Fintype I]

private lemma trim (x m : I → Bool) (k : ℕ) (le : k ≤ hammingDist x m) :
    ∃ u, hammingDist x u = hammingDist x m-k ∧ hammingDist m u=k := by
  classical
  let S := univ.filter fun i ↦ x i ≠ m i
  obtain ⟨T,sub,sz⟩ := S.exists_subset_card_eq le
  let u := fun i ↦ if i ∈ T then x i else m i
  have a : univ.filter (fun i ↦ x i ≠ u i) = S \ T := by
    ext i; by_cases h : i ∈ T <;> simp [u,S,h]
  have b : univ.filter (fun i ↦ m i ≠ u i) = T := by
    ext i; by_cases h : i ∈ T
    · simp [u,h,Ne.symm (mem_filter.mp (sub h)).2]
    · simp [u,h]
  refine ⟨u,?_,?_⟩ <;> unfold hammingDist; · rw [a,card_sdiff_of_subset sub,sz]
  · rw [b,sz]

/-- **Pairwise feasibility suffices for three binary Hamming balls.** On a finite coordinate
set, three binary parents with separate closed integer radii have a common received word
exactly when each pair's distance is at most the sum of its radii. The majority word lies
on a shortest path for each pair: at most one parent is over budget there. Move the majority
towards that parent on just enough sites. No such assertion for four parents is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 uses a two-parent
argument for ordinary open Hamming balls. This three-parent, unequal-budget result is derived
here. -/
theorem three (x y z : I → Bool) (a b c : ℕ) :
    (∃ u, hammingDist x u ≤ a ∧ hammingDist y u ≤ b ∧ hammingDist z u ≤ c) ↔
      hammingDist x y ≤ a+b ∧ hammingDist x z ≤ a+c ∧ hammingDist y z ≤ b+c := by
  classical
  constructor
  · rintro ⟨u,X,Y,Z⟩; exact ⟨(hammingDist_triangle_right x y u).trans (Nat.add_le_add X Y),
      (hammingDist_triangle_right x z u).trans (Nat.add_le_add X Z),
      (hammingDist_triangle_right y z u).trans (Nat.add_le_add Y Z)⟩
  · rintro ⟨xy,xz,yz⟩
    let m := fun i ↦ if x i=y i then x i else z i
    have add (v w : I → Bool) (between : ∀ i, m i=v i ∨ m i=w i) :
        hammingDist v w = hammingDist v m+hammingDist w m := by
      unfold hammingDist; simp only [card_filter,← sum_add_distrib]; apply sum_congr rfl; intro i _
      rcases between i with e|e <;> by_cases eq : v i=w i <;> simp_all [eq_comm]
    have e1 := add x y (fun i ↦ by dsimp [m]; cases x i <;> cases y i <;> cases z i <;> decide)
    have e2 := add x z (fun i ↦ by dsimp [m]; split_ifs <;> simp)
    have e3 := add y z (fun i ↦ by dsimp [m]; by_cases e : x i=y i <;> simp [e])
    have go (v w t : I → Bool) (r s h : ℕ) (vbad : r < hammingDist v m)
        (vw : hammingDist v m+hammingDist w m ≤ r+s)
        (vt : hammingDist v m+hammingDist t m ≤ r+h) :
        ∃ u, hammingDist v u ≤ r ∧ hammingDist w u ≤ s ∧ hammingDist t u ≤ h := by
      obtain ⟨u,one,two⟩ := trim v m (hammingDist v m-r) (Nat.sub_le ..)
      have sw : hammingDist u m=hammingDist m u := hammingDist_comm u m
      have p := hammingDist_triangle_right w u m
      have q := hammingDist_triangle_right t u m
      exact ⟨u,by omega,by omega,by omega⟩
    by_cases h : a < hammingDist x m
    · exact go x y z a b c h (e1 ▸ xy) (e2 ▸ xz)
    by_cases k : b < hammingDist y m
    · obtain ⟨u,Y,X,Z⟩ := go y x z b a c k (by omega) (by omega); exact ⟨u,X,Y,Z⟩
    by_cases l : c < hammingDist z m
    · obtain ⟨u,Z,X,Y⟩ := go z x y c a b l (by omega) (by omega); exact ⟨u,X,Y,Z⟩
    exact ⟨m,by omega,by omega,by omega⟩

end MathlibExt.InformationTheory.CommonCenterThreeBinaryWords

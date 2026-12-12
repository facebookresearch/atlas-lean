/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.FiniteUnionNoTransitiveChain

/-!
# Tests for finite unions of well-founded relations

These examples apply
`MathlibExt.ComputerScience.FiniteUnionNoTransitiveChain.
no_infinite_transitive_chain_of_finite_union_wellFounded`
to strict decrease on naturals and to decrease in either coordinate of a pair of naturals.
The latter family admits an infinite adjacent chain, illustrating why the theorem requires
all earlier-later pairs. The empty family is checked separately.

## Main results

The examples cover one relation, two coordinate relations, an adjacent-chain counterexample,
and the zero-relation boundary. The private definitions
`MathlibExtTest.ComputerScience.FiniteUnionNoTransitiveChain.coordinateDecrease` and
`MathlibExtTest.ComputerScience.FiniteUnionNoTransitiveChain.alternating` describe the
coordinate relations and the alternating sequence.

## References

S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having
transition invariants of height ω", _Proceedings of the 15th Italian Conference on
Theoretical Computer Science (ICTCS 2014)_, CEUR Workshop Proceedings 1231, 2014,
pp. 237–240, https://ceur-ws.org/Vol-1231/short1.pdf, §3; R. Diestel, _Graph Theory_,
5th edition, Graduate Texts in Mathematics 173, Springer, 2017, §9.1, Theorem 9.1.2.
-/

namespace MathlibExtTest.ComputerScience.FiniteUnionNoTransitiveChain

open MathlibExt.ComputerScience.FiniteUnionNoTransitiveChain

example : ¬ ∃ s : ℕ → ℕ, ∀ i j : ℕ, i < j → s j < s i := by
  intro ⟨s, hs⟩
  exact no_infinite_transitive_chain_of_finite_union_wellFounded
    1 (fun _ a b => b < a) (fun _ => Nat.lt_wfRel.wf) ⟨s, fun i j hij => ⟨0, hs i j hij⟩⟩

private def coordinateDecrease (l : Fin 2) (a b : ℕ × ℕ) : Prop :=
  if l = 0 then b.1 < a.1 else b.2 < a.2

example : ¬ ∃ s : ℕ → ℕ × ℕ, ∀ i j : ℕ, i < j →
    (s j).1 < (s i).1 ∨ (s j).2 < (s i).2 := by
  have hT : ∀ l, WellFounded (Function.swap (coordinateDecrease l)) := by
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · exact InvImage.wf Prod.fst Nat.lt_wfRel.wf
    · have hl : l = 0 := Subsingleton.elim l 0
      subst l
      exact InvImage.wf Prod.snd Nat.lt_wfRel.wf
  intro ⟨s, hs⟩
  apply no_infinite_transitive_chain_of_finite_union_wellFounded 2 coordinateDecrease hT
  refine ⟨s, fun i j hij => ?_⟩
  rcases hs i j hij with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

private def alternating (n : ℕ) : ℕ × ℕ :=
  if n % 2 = 0 then (1, 0) else (0, 1)

example : ∀ n, ∃ l, coordinateDecrease l (alternating n) (alternating (n + 1)) := by
  intro n
  have hn := Nat.mod_lt n (by decide : 0 < 2)
  have hnext := Nat.add_mod n 1 2
  by_cases h : n % 2 = 0
  · refine ⟨0, ?_⟩
    simp [coordinateDecrease, alternating, hnext, h]
  · have hodd : n % 2 = 1 := by omega
    refine ⟨1, ?_⟩
    simp [coordinateDecrease, alternating, hnext, hodd]

example : ¬ (∀ i j : ℕ, i < j →
    ∃ l, coordinateDecrease l (alternating i) (alternating j)) := by
  intro h
  obtain ⟨l, hl⟩ := h 0 2 (by decide)
  simp [coordinateDecrease, alternating] at hl

example : ¬ ∃ s : ℕ → ℕ, ∀ i j : ℕ, i < j → ∃ _ : Fin 0, s j < s i := by
  exact no_infinite_transitive_chain_of_finite_union_wellFounded 0
    (fun _ a b => b < a) (fun l => Fin.elim0 l)

end MathlibExtTest.ComputerScience.FiniteUnionNoTransitiveChain

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.GameTheory.SlowANim

/-!
# Parity in Slow A-Nim

If all stacks are even, the position is a P-position. If the number of odd stacks is an
allowed move size, the position is not a P-position. When the allowed move sizes are one and
an odd number, the P-positions are exactly the positions with an even total number of tokens.

## References

* Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow A-Nim*, INTEGERS 26 (2026), Article G3, pp. 1–25, Proposition 1 and Theorem 2(1).
-/

namespace MetaMathlibExt

/-- **Parity after a Slow A-Nim move.** If every stack of $S$ holds at least one token, then
stack $i$ is odd after playing on $S$ if and only if $p_i$ is odd exactly when $i \notin S$. -/
private theorem odd_slowANimAfter_iff {n : ℕ} (p : Fin n → ℕ) (S : Finset (Fin n))
    (hpos : ∀ i ∈ S, 1 ≤ p i) (i : Fin n) :
    Odd (slowANimAfter p S i) ↔ (Odd (p i) ↔ i ∉ S) := by
  by_cases hi : i ∈ S
  · simp [slowANimAfter, hi, Nat.odd_sub (hpos i hi)]
  · simp [slowANimAfter, hi]

/-- **Partial structure of the P-positions of Slow $A$-Nim.** Let $A \subseteq \{1, \dots, n\}$
and let $p$ be a position of Slow $A$-Nim on $n$ stacks. If every stack height of $p$ is even,
then $p$ is a P-position. If the number of stacks of $p$ with odd height lies in $A$, then $p$
is not a P-position.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Proposition 1. -/
public theorem slowANim_partialStructure (n : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) (p : Fin n → ℕ) :
    ((∀ i, Even (p i)) → SpragueGrundy.IsP (slowANimGame n A) p) ∧
      ((Finset.univ.filter fun i => Odd (p i)).card ∈ A →
        ¬ SpragueGrundy.IsP (slowANimGame n A) p) := by
  induction p using (measure (fun p : Fin n → ℕ => ∑ i, p i)).wf.induction with
  | h p ih =>
    constructor
    · intro hp
      refine (SpragueGrundy.isP_iff _ _).2 ?_
      change ∀ q : Fin n → ℕ, q ∈ slowANimMoves A p → ¬ SpragueGrundy.IsP (slowANimGame n A) q
      intro q hq
      apply (ih q (sum_lt_of_mem_slowANimMoves A p q hq)).2
      rw [slowANimMoves, Finset.mem_image] at hq
      obtain ⟨S, hS, hqEq⟩ := hq
      obtain ⟨-, -, hSA, hpos⟩ := Finset.mem_filter.mp hS
      rw [← hqEq]
      -- Exactly the played stacks become odd.
      suffices (Finset.univ.filter fun i => Odd (slowANimAfter p S i)) = S by
        rwa [this]
      ext i
      simp [odd_slowANimAfter_iff p S hpos i, Nat.not_odd_iff_even.mpr (hp i)]
    · intro hodd hp
      let S := Finset.univ.filter fun i : Fin n => Odd (p i)
      have hSA : S.card ∈ A := hodd
      have hS : S.Nonempty := Finset.card_pos.mp (Finset.mem_Icc.mp (hA hSA)).1
      have hmem (i : Fin n) : i ∈ S ↔ Odd (p i) := by simp [S]
      have hpos (i : Fin n) (hi : i ∈ S) : 1 ≤ p i := by
        obtain ⟨k, hk⟩ := (hmem i).mp hi
        omega
      -- Playing on all odd stacks leaves only even heights.
      have hq : slowANimAfter p S ∈ slowANimMoves A p := by
        simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter]
        exact ⟨S, ⟨Finset.mem_univ S, hS, hSA, hpos⟩, rfl⟩
      refine (SpragueGrundy.isP_iff _ _).1 hp _ hq
        ((ih _ (sum_lt_of_mem_slowANimMoves A p _ hq)).1 ?_)
      intro i
      simp [← Nat.not_odd_iff_even, odd_slowANimAfter_iff p S hpos i, hmem i]

namespace slowANim_one_odd_isP_iff

private theorem even_sum_iff {n k : ℕ} (hk : Odd k) {p q : Fin n → ℕ}
    (hq : q ∈ slowANimMoves {1, k} p) : Even (∑ i, p i) ↔ ¬ Even (∑ i, q i) := by
  simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter] at hq
  obtain ⟨S, ⟨-, -, hcard, hpos⟩, rfl⟩ := hq
  have hsum := sum_slowANimAfter_add_card p S hpos
  have hodd : Odd S.card := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcard
    rcases hcard with h | h
    · simp [h]
    · exact h ▸ hk
  rw [← hsum, Nat.even_add]
  simp [Nat.not_even_iff_odd.mpr hodd]

end slowANim_one_odd_isP_iff

set_option linter.unusedVariables false in
/-- **P-positions of Slow A-Nim with A = {1, k}, k odd.** Let $k$ be odd with $1 \le k \le n$
and let $A = \{1, k\}$. A position $p = (p_1, \dots, p_n)$ of Slow$A$-Nim on $n$ stacks is a
P-position if and only if its total number of tokens $p_1 + \dots + p_n$ is even.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 2. -/
public theorem slowANim_one_odd_isP_iff (n k : ℕ) (hA : ({1, k} : Finset ℕ) ⊆ Finset.Icc 1 n)
    (hk : Odd k) (p : Fin n → ℕ) :
    SpragueGrundy.IsP (slowANimGame n {1, k}) p ↔ Even (∑ i, p i) := by
  let G := slowANimGame n {1, k}
  change SpragueGrundy.IsP G p ↔ _
  induction p using (SpragueGrundy.wfRel G).induction with
  | h p ih =>
    rw [SpragueGrundy.isP_iff]
    constructor
    · intro hp
      by_cases hex : ∃ i, 1 ≤ p i
      · obtain ⟨i, hi⟩ := hex
        let q := slowANimAfter p {i}
        have hq : q ∈ G.moves p := by
          change q ∈ slowANimMoves {1, k} p
          simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter]
          refine ⟨{i}, ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simpa using hi
        exact (slowANim_one_odd_isP_iff.even_sum_iff hk hq).2
          (fun h => hp q hq ((ih q hq).2 h))
      · have hzero (i : Fin n) : p i = 0 := by
          have hi := not_exists.mp hex i
          omega
        simp [hzero]
    · intro hp q hq hPq
      exact (slowANim_one_odd_isP_iff.even_sum_iff hk hq).1 hp ((ih q hq).1 hPq)

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Recompression runs in polynomial time
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Recompression.PolyTimeRound
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolyTime.Fold
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Recompression runs in polynomial time

The decision procedure `recompEq` runs in polynomial time when its number of rounds is a polynomial
in the length of the encoding of its input (`polyRaw_recompEq`).
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.PolyRaw

/-! ### The size of a grammar after a round -/

/-- **The symbols of a grammar after a round are small**: the first component is at most the number
of rules plus the number of symbols, and the second is at most `1`. -/
private theorem symbols_round_le {R : ℕ} {G : Grammar} (hG : RefsBelow R G) :
    ∀ b ∈ round R G, ∀ s ∈ b, s.1 ≤ G.length + symCount (round R G) ∧ s.2 ≤ 1 := by
  intro b hb s hs
  refine ⟨?_, singleLetters_rename (singleLetters_phase _ _ _) b hb s hs⟩
  by_cases h0 : s.2 = 0
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have h₁ := (phase_refs (sound_pairScheme _) (refsBelow_blockHalf hG)
      (refs_rename (List.getD_eq_getElem _ [] hk ▸ hs) h0) h0).1
    rw [length_round] at hk
    omega
  · have h₁ := length_letterList_le (round R G)
    rw [round, pairHalf, length_letterList_rename] at h₁
    rw [round, pairHalf]
    obtain ⟨b', -, rfl⟩ := List.mem_map.mp hb
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
    have h2 : t.2 ≠ 0 := fun h => h0 (by simp [renameSym, h])
    simp only [renameSym, h2, ↓reduceIte]
    exact (List.idxOf_le_length.trans h₁).trans (Nat.le_add_left _ _)

private theorem length_encode_grammar_le {G : Grammar} {W : ℕ}
    (h : ∀ b ∈ G, ∀ s ∈ b, (bitEncode s).length ≤ W) :
    (bitEncode G).length ≤ G.length * (2 * (symCount G * (2 * W + 1)) + 1) := by
  refine length_encode_list_le G _ fun b hb => ?_
  exact (length_encode_list_le b W (h b hb)).trans
    (Nat.mul_le_mul_right _ (length_le_symCount hb))

/-- The bound on the encodings of the grammars in `T` rounds from a grammar of encoding length
`m`. -/
private def loopBound (T m : ℕ) : ℕ :=
  m * (2 * ((m + 4 * T * m) * (2 * (2 * (m + (m + 4 * T * m)) + 2) + 1)) + 1)

/-- **Grammars stay polynomially small over the rounds.** -/
private theorem length_encode_iterate_round {R : ℕ} {G : Grammar} (hG : RefsBelow R G) {t T : ℕ}
    (ht : t ≤ T) :
    (bitEncode ((round R)^[t] G)).length ≤ loopBound T (bitEncode G).length := by
  set m := (bitEncode G).length with hm
  have hS : symCount G ≤ m := symCount_le_encode G
  have hN : ntCount G ≤ m := (ntCount_le_symCount G).trans hS
  have hL : G.length ≤ m := length_le_encode_list G
  rcases t with _ | t
  · change m ≤ _
    unfold loopBound
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have hlen : ∀ s, ((round R)^[s] G).length = G.length := fun s => by
      induction s with
      | zero => rfl
      | succ s ih => rw [Function.iterate_succ_apply', length_round, ih]
    have hcount : symCount ((round R)^[t + 1] G) ≤ m + 4 * T * m := by
      have h₁ := (counts_iterate_round R G (t + 1)).1
      have h₂ : 4 * (t + 1) * ntCount G ≤ 4 * T * m := by gcongr
      omega
    have hsym : ∀ b ∈ (round R)^[t + 1] G, ∀ s ∈ b,
        s.1 ≤ G.length + symCount ((round R)^[t + 1] G) ∧ s.2 ≤ 1 := by
      have := symbols_round_le (refsBelow_iterate_round hG t)
      rwa [← Function.iterate_succ_apply' (round R), hlen t] at this
    have h := length_encode_grammar_le (G := (round R)^[t + 1] G)
      (W := 2 * (m + (m + 4 * T * m)) + 2) fun b hb s hs => by
        obtain ⟨h₁, h₂⟩ := hsym b hb s hs
        rw [length_encode_prod]
        simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
        have h₃ : s.1.size ≤ s.1 := Nat.size_le.mpr Nat.lt_two_pow_self
        have h₄ : s.2.size ≤ s.2 := Nat.size_le.mpr Nat.lt_two_pow_self
        omega
    rw [hlen (t + 1)] at h
    refine h.trans ?_
    unfold loopBound
    gcongr

/-! ### The decision procedure -/

private theorem polyRaw_rootBody : PolyRaw (fun q : Grammar × ℕ => rootBody q.1 q.2) :=
  (ite (lt snd (comp fst length)) (singleton (pair snd (const 0))) nil).congr
    fun q => by simp [rootBody]

private theorem polyRaw_rootGrammar :
    PolyRaw (fun q : Grammar × ℕ × ℕ => rootGrammar q.1 q.2.1 q.2.2) := by
  have hi : PolyRaw (fun q : Grammar × ℕ × ℕ => rootBody q.1 q.2.1) :=
    comp (f := fun q : Grammar × ℕ × ℕ => (q.1, q.2.1))
      (g := fun q : Grammar × ℕ => rootBody q.1 q.2) (pair fst (comp snd fst)) polyRaw_rootBody
  have hj : PolyRaw (fun q : Grammar × ℕ × ℕ => rootBody q.1 q.2.2) :=
    comp (f := fun q : Grammar × ℕ × ℕ => (q.1, q.2.2))
      (g := fun q : Grammar × ℕ => rootBody q.1 q.2) (pair fst (comp snd snd)) polyRaw_rootBody
  exact append fst (cons hi (singleton hj))

private theorem polyRaw_roundStep :
    PolyRaw (fun a : (Grammar × ℕ × ℕ) × Grammar => round a.1.1.length a.2) := by
  have h₀ : PolyRaw (fun a : (Grammar × ℕ × ℕ) × Grammar => a.1.1.length) :=
    comp (comp fst fst) length
  have hlen : PolyRaw (fun a : (Grammar × ℕ × ℕ) × Grammar => (a.1.1.length, a.2)) := pair h₀ snd
  exact comp (f := fun a : (Grammar × ℕ × ℕ) × Grammar => (a.1.1.length, a.2))
    (g := fun q : ℕ × Grammar => round q.1 q.2) hlen polyRaw_round

/-- The bound on the encodings of the grammars over the rounds, as a polynomial. -/
private theorem loopBound_le (p r : Polynomial ℕ) : ∃ B : Polynomial ℕ, ∀ n m : ℕ, m ≤ r.eval n →
    loopBound (p.eval n) m ≤ B.eval n := by
  refine ⟨r * (Polynomial.C 2 * ((r + Polynomial.C 4 * p * r) * (Polynomial.C 2 * (Polynomial.C 2 *
      (r + (r + Polynomial.C 4 * p * r)) + Polynomial.C 2) + Polynomial.C 1)) + Polynomial.C 1),
    fun n m h => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  unfold loopBound
  gcongr

/-- **Polynomially many rounds are raw polynomial-time**: for a polynomial `p`, the grammar left
from `rootGrammar G i j` by `p (|e(G, i, j)|)` rounds is computable in raw polynomial time. -/
private theorem polyRaw_iterate_round (p : Polynomial ℕ) :
    PolyRaw (fun q : Grammar × ℕ × ℕ =>
      (round q.1.length)^[p.eval (bitEncode q).length] (rootGrammar q.1 q.2.1 q.2.2)) := by
  obtain ⟨r, hr⟩ := PolyRaw.length_bound polyRaw_rootGrammar
  obtain ⟨B, hB⟩ := loopBound_le p r
  exact (iterate_ctx (c := fun q : Grammar × ℕ × ℕ => rootGrammar q.1 q.2.1 q.2.2)
    (l := fun q => List.replicate (p.eval (bitEncode q).length) true)
    (g := fun q : Grammar × ℕ × ℕ => round q.1.length) polyRaw_rootGrammar (replicateLength p)
    polyRaw_roundStep B fun q t ht => (length_encode_iterate_round
      (refsBelow_rootGrammar q.1 q.2.1 q.2.2) (by simpa using ht)).trans (hB _ _ (hr q))).congr
        fun q => by rw [List.length_replicate]

/-- **Recompression runs in polynomial time** on polynomially many rounds. -/
theorem polyRaw_recompEq (p : Polynomial ℕ) :
    PolyRaw (fun q : Grammar × ℕ × ℕ =>
      recompEq (p.eval (bitEncode q).length) q.1 q.2.1 q.2.2) := by
  have hs : PolyRaw (fun q : Grammar × ℕ × ℕ => letterSums
      ((round q.1.length)^[p.eval (bitEncode q).length] (rootGrammar q.1 q.2.1 q.2.2))) :=
    comp (polyRaw_iterate_round p) polyRaw_letterSums
  have hR : PolyRaw (fun q : Grammar × ℕ × ℕ => q.1.length) := comp fst length
  have h₁ : PolyRaw (fun q : Grammar × ℕ × ℕ => (letterSums
      ((round q.1.length)^[p.eval (bitEncode q).length] (rootGrammar q.1 q.2.1 q.2.2))).getD
        q.1.length 0) :=
    comp (g := fun x : List ℕ × ℕ => x.1.getD x.2 0) (pair hs hR) (getD 0)
  have h₂ : PolyRaw (fun q : Grammar × ℕ × ℕ => (letterSums
      ((round q.1.length)^[p.eval (bitEncode q).length] (rootGrammar q.1 q.2.1 q.2.2))).getD
        (q.1.length + 1) 0) :=
    comp (g := fun x : List ℕ × ℕ => x.1.getD x.2 0) (pair hs (comp hR succ)) (getD 0)
  exact eqNat h₁ h₂

end Cslib.Complexity.StraightLine.Recompression

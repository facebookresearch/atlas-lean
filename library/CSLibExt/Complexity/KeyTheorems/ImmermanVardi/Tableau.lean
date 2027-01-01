/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau.Accept

/-!
# Immerman-Vardi: polynomial-time machines are simulated in FO + LFP

A polynomial-time multi-stack Turing machine `M` deciding `f` runs, on the machine input of an
ordered graph with `n` vertices, for fewer than `n ^ d` steps once `n` is large. Its run is one
positive least fixed point over tuples of vertices: time and stack heights are `d`-tuples
(`tupleVal`), and the relation collects, for each time, the label and state, the length of each
stack and the symbol in each stack cell. The step is read off the finite situation tables of the
Cook-Levin development. So `f` applied to the canonical encoding of large ordered graphs is
FO + LFP definable.

The helper files build the run relation (`Tableau/Body.lean`), prove that its least fixed point
is the set of true facts of the run (`Tableau/Complete.lean`), that its body is a positive
FO + LFP body (`Tableau/Define.lean`), and read the answer of the machine off it
(`Tableau/Accept.lean`). Here the polynomial time bound gives `d`, and the graph size bound makes
the run relation complete.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.CookLevin.Situation Turing Tableau

theorem exists_isDef_of_isPolyTime (f : List Bool → Bool) (hf : IsPolyTime f) :
    ∃ N : ℕ, IsDef 0 fun G _ => N ≤ G.1 → f (encodedGraph G) = true := by
  obtain ⟨⟨⟨M, inA, outA⟩, p, hout⟩⟩ := hf
  -- The run of `M` on the machine input of `G` halts with output `[outA.symm (f x)]`.
  have hrun : ∀ G : OrderedGraph, TM2OutputsInTime M ((inputWord G).map inA.invFun)
      (some [outA.invFun (f (encodedGraph G))]) (p.eval (inputWord G).length) :=
    fun G => hout (encodedGraph G)
  refine ⟨Fintype.card (Lab M) + p.eval 1 + depth M + 19,
    ((isDef_card_ge (Fintype.card (Lab M) + p.eval 1 + depth M + 19)).not.or
      (isDef_accept inA.invFun (outA.invFun true) (3 * p.natDegree + 5))).congr
      fun G _ _ => ?_⟩
  by_cases hN : Fintype.card (Lab M) + p.eval 1 + depth M + 19 ≤ G.1
  swap
  · simp only [hN, not_false_eq_true, true_or, false_imp_iff]
  simp only [hN, not_true_eq_false, false_or, true_imp_iff]
  -- Size bounds: the input has length below `n ^ 3`, the time bound is at most `n ^ (3 e + 1)`.
  have hsize : G.1.size ≤ G.1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : (inputWord G).length + 1 ≤ G.1 ^ 3 := by
    rw [length_inputWord]
    nlinarith
  have hP : p.eval (inputWord G).length ≤ G.1 ^ (3 * p.natDegree + 1) :=
    calc p.eval (inputWord G).length
        ≤ p.eval 1 * ((inputWord G).length + 1) ^ p.natDegree := eval_le p _
      _ ≤ G.1 * (G.1 ^ 3) ^ p.natDegree := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hs _)
      _ = G.1 ^ (3 * p.natDegree + 1) := by ring
  have hpow : 0 < G.1 ^ (3 * p.natDegree + 1) := pow_pos (by omega) _
  have hbig : G.1 ^ 3 + G.1 ^ (3 * p.natDegree + 1) * depth M < G.1 ^ (3 * p.natDegree + 5) := by
    have h1 : 1 ≤ G.1 ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : G.1 ^ 3 + depth M < G.1 ^ 4 := by
      have h4 : G.1 ^ 4 = G.1 * G.1 ^ 3 := by ring
      rw [h4]
      nlinarith
    calc G.1 ^ 3 + G.1 ^ (3 * p.natDegree + 1) * depth M
        ≤ G.1 ^ (3 * p.natDegree + 1) * G.1 ^ 3 + G.1 ^ (3 * p.natDegree + 1) * depth M := by
          nlinarith
      _ = G.1 ^ (3 * p.natDegree + 1) * (G.1 ^ 3 + depth M) := by ring
      _ < G.1 ^ (3 * p.natDegree + 1) * G.1 ^ 4 := Nat.mul_lt_mul_of_pos_left h2 hpow
      _ = G.1 ^ (3 * p.natDegree + 5) := by rw [← pow_add]
  have hPd : p.eval (inputWord G).length < G.1 ^ (3 * p.natDegree + 5) :=
    lt_of_le_of_lt hP (Nat.pow_lt_pow_right (by omega) (by omega))
  -- After the time bound, the run stays at the halting configuration.
  have hhalt : ∀ τ, p.eval (inputWord G).length ≤ τ →
      run inA.invFun G τ = haltList M [outA.invFun (f (encodedGraph G))] :=
    fun τ hτ => runI_haltList M _ _ (hrun G) hτ
  -- Stack heights stay below `n ^ d`.
  have hle : ∀ τ, τ ≤ p.eval (inputWord G).length → ∀ k, ((run inA.invFun G τ).stk k).length ≤
      (inputWord G).length + p.eval (inputWord G).length * depth M := by
    intro τ hτ k
    have h1 := runI_height (initList M ((inputWord G).map inA.invFun)) k τ
    have h2 := initList_height ((inputWord G).map inA.invFun) k
    rw [List.length_map] at h2
    have h3 : τ * depth M ≤ p.eval (inputWord G).length * depth M := Nat.mul_le_mul_right _ hτ
    exact h1.trans (by omega)
  have hH : ∀ τ k, ((run inA.invFun G τ).stk k).length < G.1 ^ (3 * p.natDegree + 5) := by
    intro τ k
    have h1 : ((run inA.invFun G τ).stk k).length ≤
        (inputWord G).length + p.eval (inputWord G).length * depth M := by
      by_cases hτ : τ ≤ p.eval (inputWord G).length
      · exact hle τ hτ k
      · rw [hhalt τ (by omega), ← hhalt _ le_rfl]
        exact hle _ le_rfl k
    have h2 : p.eval (inputWord G).length * depth M ≤ G.1 ^ (3 * p.natDegree + 1) * depth M :=
      Nat.mul_le_mul_right _ hP
    omega
  rw [accept_iff (by omega) hH (hhalt _ (by omega)) (outA.invFun true)]
  exact ⟨fun h => outA.symm.injective h, fun h => by rw [h]⟩

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

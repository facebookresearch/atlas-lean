/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau.Define

/-!
# Immerman-Vardi: reading the answer of a machine off the run relation

`isDef_accept`: whether the bottom cell of the output stack holds a given symbol at the largest
time below `n ^ d` is FO + LFP definable, through the least fixed point of `bodyW` (`isDef_lfp`).
`accept_iff`: when the graph is large enough for the run relation to be complete and the machine
has halted with a one-symbol output by that time, the cell holds the given symbol exactly when
the output is that symbol. `eval_le`: polynomials with natural coefficients are bounded by a
power.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau

open Cslib.Complexity.CookLevin.Situation Turing

variable {M : FinTM2}

theorem isDef_accept (inp : Bool → M.Γ M.k₀) (acc : M.Γ M.k₁) (d : ℕ) :
    IsDef 0 fun G _ => ∃ a : symSet M M.k₁, a.1 = acc ∧ ∃ t x : Fin d → Fin G.1, ∃ e : Fin G.1,
      tupleVal t + 1 = G.1 ^ d ∧ tupleVal x = 0 ∧
        (e : ℕ) = code M (.inr (.inr (.inl ⟨M.k₁, a⟩))) ∧
          ∀ X : (Fin (d + d + 1) → Fin G.1) → Prop, (∀ w, bodyW inp d G X w → X w) →
            X (pack t x e) := by
  have hlfp := isDef_lfp (isDefR_bodyW inp d)
  have := M.σFin
  refine (isDef_fintype_or (P := fun (a : symSet M M.k₁) G _ => a.1 = acc ∧
      ∃ t x : Fin d → Fin G.1, ∃ e : Fin G.1, tupleVal t + 1 = G.1 ^ d ∧ tupleVal x = 0 ∧
        (e : ℕ) = code M (.inr (.inr (.inl ⟨M.k₁, a⟩))) ∧
          ∀ X : (Fin (d + d + 1) → Fin G.1) → Prop, (∀ w, bodyW inp d G X w → X w) →
            X (pack t x e))
    fun a => (isDef_const 0 _).and ((isDef_exists_block (d := d)
      (isDef_exists_block (d := d) (IsDef.exists
      ((isDef_tupleVal_eq_max (Fin.succ ∘ (oldPos ∘ newPos))).and
        ((isDef_tupleVal_eq_const (Fin.succ ∘ newPos) 0).and
          ((isDef_val_eq_const 0 (code M (.inr (.inr (.inl ⟨M.k₁, a⟩))))).and
            (hlfp.comp (pack (Fin.succ ∘ (oldPos ∘ newPos)) (Fin.succ ∘ newPos) 0)))))))).congr
      fun G _ v => ?_)).congr fun _ _ _ => Iff.rfl
  simp only [comp_pack, ← Function.comp_assoc, Fin.cons_comp_succ, Fin.cons_zero]
  simp only [Function.comp_assoc, extend_comp_oldPos, extend_comp_newPos]

theorem accept_iff {inp : Bool → M.Γ M.k₀} {G : OrderedGraph} {d : ℕ}
    (hL : Fintype.card (Lab M) ≤ G.1) (hH : ∀ τ k, ((run inp G τ).stk k).length < G.1 ^ d)
    {o : M.Γ M.k₁} (hT : run inp G (G.1 ^ d - 1) = haltList M [o]) (acc : M.Γ M.k₁) :
    (∃ a : symSet M M.k₁, a.1 = acc ∧ ∃ t x : Fin d → Fin G.1, ∃ e : Fin G.1,
      tupleVal t + 1 = G.1 ^ d ∧ tupleVal x = 0 ∧
        (e : ℕ) = code M (.inr (.inr (.inl ⟨M.k₁, a⟩))) ∧
          ∀ X : (Fin (d + d + 1) → Fin G.1) → Prop, (∀ w, bodyW inp d G X w → X w) →
            X (pack t x e)) ↔ o = acc := by
  have hstk : ((run inp G (G.1 ^ d - 1)).stk M.k₁) = [o] := by
    rw [hT]
    simp [haltList]
  have hpos : 0 < G.1 ^ d := lt_of_le_of_lt (Nat.zero_le _) (hH 0 M.k₀)
  constructor
  · rintro ⟨a, rfl, t, x, e, ht, hx, he, hX⟩
    have h := (lfp_iff_truth hL hH (pack t x e)).mp hX
    simp only [pack_comp_posT, pack_comp_posX, pack_posE] at h
    obtain ⟨l, he', hf⟩ := h
    rw [← code_inj M (he.symm.trans he')] at hf
    have ht' : tupleVal t = G.1 ^ d - 1 := by omega
    simp only [Fact, ht', hx, hstk, List.reverse_singleton, List.getElem?_singleton,
      ↓reduceIte, Option.some_inj] at hf
    exact hf
  · rintro rfl
    have hmem : o ∈ symSet M M.k₁ :=
      run_mem_symSet _ (G.1 ^ d - 1) M.k₁ o (by rw [← run, hstk]; simp)
    obtain ⟨t, ht⟩ := exists_tupleVal (n := G.1) (d := d) (m := G.1 ^ d - 1) (by omega)
    obtain ⟨x, hx⟩ := exists_tupleVal (n := G.1) (d := d) (m := 0) hpos
    refine ⟨⟨o, hmem⟩, rfl, t, x, labVertex hL _, by omega, hx, rfl, ?_⟩
    refine (lfp_iff_truth hL hH (pack t x _)).mpr ?_
    simp only [pack_comp_posT, pack_comp_posX, pack_posE]
    refine ⟨_, rfl, ?_⟩
    simp only [Fact, ht, hx, hstk, List.reverse_singleton, List.getElem?_singleton, ↓reduceIte]

theorem eval_le (p : Polynomial ℕ) (j : ℕ) : p.eval j ≤ p.eval 1 * (j + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ j) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos j) hi'))

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau

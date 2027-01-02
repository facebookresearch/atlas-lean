/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau.Body

/-!
# Immerman-Vardi: completeness of the run relation

If the graph has at least as many vertices as there are labels of facts and every stack of the
run stays shorter than `n ^ d`, then every relation closed under `Body` contains all true facts
(`truth_le_of_closed`), by induction on the time: first the facts about the label and state, the
stack lengths and the cells, then the windows at the same time. With `truth_closed`, the least
relation closed under `Body` is exactly `Truth` (`lfp_iff_truth`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau

open Cslib.Complexity.CookLevin.Situation Turing

variable {M : FinTM2} {d : ℕ} {inp : Bool → M.Γ M.k₀} {G : OrderedGraph}

section Complete

variable (hL : Fintype.card (Lab M) ≤ G.1)
  (hH : ∀ τ k, ((run inp G τ).stk k).length < G.1 ^ d)
  (X : Rel G.1 d) (hX : ∀ t x e, Body inp G X t x e → X t x e)

include hL in
/-- **Vertex of a label.** When the graph has at least as many vertices as there are labels, the
vertex whose value is the code of a label $l$. -/
noncomputable def labVertex (l : Lab M) : Fin G.1 := ⟨code M l, lt_of_lt_of_le (code_lt M l) hL⟩

include hL hX in
private theorem closed_of_body {t x : Fin d → Fin G.1} {l : Lab M} (h : bodyLab inp G X t x l) :
    X t x (labVertex hL l) :=
  hX t x _ ⟨l, rfl, h⟩

private theorem holdsAt_of {t y : Fin d → Fin G.1} {l : Lab M} (h : X t y (labVertex hL l)) :
    HoldsAt X t y l :=
  ⟨_, rfl, h⟩

include hL hH hX in
private theorem complete_win (τ : ℕ)
    (hLen : ∀ (t x : Fin d → Fin G.1) (k : M.K), tupleVal t = τ →
      tupleVal x = ((run inp G τ).stk k).length → X t x (labVertex hL (.inr (.inl k))))
    (hCell : ∀ (t x : Fin d → Fin G.1) (k : M.K) (a : symSet M k), tupleVal t = τ →
      ((run inp G τ).stk k).reverse[tupleVal x]? = some a.1 →
        X t x (labVertex hL (.inr (.inr (.inl ⟨k, a⟩)))))
    (t x : Fin d → Fin G.1) (k : M.K) (w : Fin (depth M) → Option (symSet M k))
    (ht : tupleVal t = τ) (hw : Fact M (run inp G τ) (.inr (.inr (.inr ⟨k, w⟩))) (tupleVal x)) :
    X t x (labVertex hL (.inr (.inr (.inr ⟨k, w⟩)))) := by
  obtain ⟨h, hh⟩ := exists_tupleVal (hH τ k)
  refine closed_of_body hL X hX ⟨h, holdsAt_of hL X (hLen t h k ht hh), fun j => ?_⟩
  have hj := hw j
  revert hj
  rcases w j with _ | a
  · intro hj
    simp only [Option.map_none] at hj
    have := List.getElem?_eq_none_iff.mp hj
    change tupleVal h ≤ j
    omega
  · intro hj
    simp only [Option.map_some] at hj
    have hjS : (j : ℕ) < ((run inp G τ).stk k).length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨y, hy⟩ := exists_tupleVal (n := G.1) (d := d)
      (m := ((run inp G τ).stk k).length - 1 - j) (lt_of_le_of_lt (by omega) (hH τ k))
    refine ⟨y, by omega, holdsAt_of hL X (hCell t y k a ht ?_)⟩
    rw [hy, getElem?_reverse_eq _ _ j (by omega)]
    exact hj

include hL hH hX in
private theorem complete_of (τ : ℕ)
    (hState : ∀ (t x : Fin d → Fin G.1) (q : Option M.Λ × M.σ), tupleVal t = τ →
      ((run inp G τ).l, (run inp G τ).var) = q → X t x (labVertex hL (.inl q)))
    (hLen : ∀ (t x : Fin d → Fin G.1) (k : M.K), tupleVal t = τ →
      tupleVal x = ((run inp G τ).stk k).length → X t x (labVertex hL (.inr (.inl k))))
    (hCell : ∀ (t x : Fin d → Fin G.1) (k : M.K) (a : symSet M k), tupleVal t = τ →
      ((run inp G τ).stk k).reverse[tupleVal x]? = some a.1 →
        X t x (labVertex hL (.inr (.inr (.inl ⟨k, a⟩)))))
    (t x : Fin d → Fin G.1) (l : Lab M) (ht : tupleVal t = τ)
    (hf : Fact M (run inp G τ) l (tupleVal x)) : X t x (labVertex hL l) := by
  rcases l with q | k | ⟨k, a⟩ | ⟨k, w⟩
  · exact hState t x q ht hf
  · exact hLen t x k ht hf
  · exact hCell t x k a ht hf
  · exact complete_win hL hH X hX τ hLen hCell t x k w ht hf

include hL hX in
private theorem complete_zero_state (t x : Fin d → Fin G.1) (q : Option M.Λ × M.σ)
    (ht : tupleVal t = 0) (hq : ((run inp G 0).l, (run inp G 0).var) = q) :
    X t x (labVertex hL (.inl q)) :=
  closed_of_body hL X hX (Or.inl ⟨ht, hq.symm⟩)

include hL hX in
private theorem complete_zero_len (t x : Fin d → Fin G.1) (k : M.K) (ht : tupleVal t = 0)
    (hx : tupleVal x = ((run inp G 0).stk k).length) :
    X t x (labVertex hL (.inr (.inl k))) := by
  refine closed_of_body hL X hX (Or.inl ⟨ht, ?_⟩)
  by_cases hk : k = M.k₀
  · subst hk
    rw [run_zero, Enc.initList_k₀, List.length_map] at hx
    exact Or.inl ⟨rfl, hx⟩
  · rw [run_zero, Enc.initList_ne _ _ hk, List.length_nil] at hx
    exact Or.inr ⟨hk, hx⟩

include hL hX in
private theorem complete_zero_cell (t x : Fin d → Fin G.1) (k : M.K) (a : symSet M k)
    (ht : tupleVal t = 0) (hx : ((run inp G 0).stk k).reverse[tupleVal x]? = some a.1) :
    X t x (labVertex hL (.inr (.inr (.inl ⟨k, a⟩)))) := by
  refine closed_of_body hL X hX (Or.inl ⟨ht, ?_⟩)
  by_cases hk : k = M.k₀
  · subst hk
    rw [run_zero, Enc.initList_k₀, ← List.map_reverse, List.getElem?_map] at hx
    rcases hb : (inputWord G).reverse[tupleVal x]? with _ | b
    · rw [hb] at hx
      exact absurd hx (by simp)
    · rw [hb, Option.map_some, Option.some_inj] at hx
      refine ⟨b, rfl, ?_⟩
      rw [Enc.initList_k₀, hx]
  · rw [run_zero, Enc.initList_ne _ _ hk] at hx
    exact absurd hx (by simp)

include hL hH in
private theorem complete_succ (τ : ℕ)
    (hprev : ∀ (t x : Fin d → Fin G.1) (l : Lab M), tupleVal t = τ →
      Fact M (run inp G τ) l (tupleVal x) → X t x (labVertex hL l))
    (t : Fin d → Fin G.1) (ht : tupleVal t = τ + 1) :
    ∃ t' : Fin d → Fin G.1, tupleVal t' + 1 = tupleVal t ∧
      NamesSit X t' (sitOf M (run inp G τ)) ∧
      ((run inp G (τ + 1)).l, (run inp G (τ + 1)).var) =
        ((effS M (sitOf M (run inp G τ))).1, (effS M (sitOf M (run inp G τ))).2.1) ∧
      (∀ k, (run inp G (τ + 1)).stk k = (effS M (sitOf M (run inp G τ))).2.2.1 k ++
        ((run inp G τ).stk k).drop ((effS M (sitOf M (run inp G τ))).2.2.2 k)) ∧
      ∀ k, ∃ h : Fin d → Fin G.1, HoldsAt X t' h (.inr (.inl k)) ∧
        tupleVal h = ((run inp G τ).stk k).length ∧
        ∀ (x : Fin d → Fin G.1) (a : symSet M k),
          ((run inp G τ).stk k).reverse[tupleVal x]? = some a.1 →
            HoldsAt X t' x (.inr (.inr (.inl ⟨k, a⟩))) := by
  obtain ⟨t', ht'⟩ := exists_tupleVal (n := G.1) (d := d) (m := τ)
    (lt_trans (by omega) (ht ▸ tupleVal_lt t))
  have hgood : ∀ k, ∀ a ∈ (run inp G τ).stk k, a ∈ symSet M k :=
    fun k a ha => run_mem_symSet _ τ k a ha
  have hsit := facts_sitOf (run inp G τ) hgood (tupleVal t')
  have hrun := stepI_eq_of_facts _ _ hsit.1 hsit.2
  refine ⟨t', by omega, ⟨holdsAt_of hL X (hprev t' t' _ ht' hsit.1),
    fun k => holdsAt_of hL X (hprev t' t' _ ht' (hsit.2 k))⟩,
    by rw [run_succ, hrun]; rfl, fun k => by rw [run_succ, hrun]; rfl, fun k => ?_⟩
  obtain ⟨h, hh⟩ := exists_tupleVal (hH τ k)
  exact ⟨h, holdsAt_of hL X (hprev t' h _ ht' hh), hh,
    fun x a hx => holdsAt_of hL X (hprev t' x _ ht' hx)⟩

include hL hH hX in
private theorem complete_all : ∀ (τ : ℕ) (t x : Fin d → Fin G.1) (l : Lab M), tupleVal t = τ →
    Fact M (run inp G τ) l (tupleVal x) → X t x (labVertex hL l)
  | 0 => complete_of hL hH X hX 0 (complete_zero_state hL X hX) (complete_zero_len hL X hX)
      (complete_zero_cell hL X hX)
  | τ + 1 => by
    have hprev := complete_all τ
    refine complete_of hL hH X hX (τ + 1) ?_ ?_ ?_
    · intro t x q ht hq
      obtain ⟨t', ht', hS, hrun, -, -⟩ := complete_succ hL hH X τ hprev t ht
      exact closed_of_body hL X hX (Or.inr ⟨t', ht', _, hrun.symm.trans hq, hS⟩)
    · intro t x k ht hx
      obtain ⟨t', ht', hS, -, hstk, hk⟩ := complete_succ hL hH X τ hprev t ht
      obtain ⟨h, hh, hhv, -⟩ := hk k
      refine closed_of_body hL X hX (Or.inr ⟨t', ht', _, hS, h, hh, ?_⟩)
      rw [hstk k, List.length_append, List.length_drop] at hx
      omega
    · intro t x k a ht hx
      obtain ⟨t', ht', hS, -, hstk, hk⟩ := complete_succ hL hH X τ hprev t ht
      obtain ⟨h, hh, hhv, hc⟩ := hk k
      refine closed_of_body hL X hX (Or.inr ⟨t', ht', _, hS, h, hh, ?_⟩)
      rw [hstk k, getElem?_reverse_append_drop] at hx
      split_ifs at hx with hlt
      · exact Or.inl ⟨by omega, hc x a hx⟩
      · refine Or.inr ⟨_, List.mem_range.mpr ?_, hx, by omega⟩
        have := (List.getElem?_eq_some_iff.mp hx).1
        rwa [List.length_reverse] at this

include hL hH hX in
private theorem truth_le_of_closed (t x : Fin d → Fin G.1) (e : Fin G.1) (h : Truth inp G t x e) :
    X t x e := by
  obtain ⟨l, he, hf⟩ := h
  have : e = labVertex hL l := Fin.ext he
  rw [this]
  exact complete_all hL hH X hX _ t x l rfl hf

end Complete

/-! ### The least fixed point is the set of true facts -/

/-- **The body on packed tuples.** The derivation step read on tuples of length $2d + 1$: a
relation $X$ on such tuples is read as the relation on facts $(t, x, e) \mapsto X(t, x, e)$, and
a tuple $w$ is read as its two $d$-tuples and its last vertex. -/
def bodyW (inp : Bool → M.Γ M.k₀) (d : ℕ) (G : OrderedGraph)
    (X : (Fin (d + d + 1) → Fin G.1) → Prop) (w : Fin (d + d + 1) → Fin G.1) : Prop :=
  Body inp G (fun t x e => X (pack t x e)) (w ∘ posT) (w ∘ posX) (w posE)

theorem lfp_iff_truth (hL : Fintype.card (Lab M) ≤ G.1)
    (hH : ∀ τ k, ((run inp G τ).stk k).length < G.1 ^ d) (w : Fin (d + d + 1) → Fin G.1) :
    (∀ X : (Fin (d + d + 1) → Fin G.1) → Prop, (∀ w', bodyW inp d G X w' → X w') → X w) ↔
      Truth inp G (w ∘ posT) (w ∘ posX) (w posE) := by
  constructor
  · intro h
    refine h (fun w => Truth inp G (w ∘ posT) (w ∘ posX) (w posE)) fun w' hw' => truth_closed ?_
    simpa only [bodyW, pack_comp_posT, pack_comp_posX, pack_posE] using hw'
  · intro h X hX
    have hc : ∀ t x e, Body inp G (fun t x e => X (pack t x e)) t x e → X (pack t x e) := by
      intro t x e hb
      apply hX
      simpa only [bodyW, pack_comp_posT, pack_comp_posX, pack_posE] using hb
    have := truth_le_of_closed hL hH (fun t x e => X (pack t x e)) hc _ _ _ h
    rwa [pack_eta] at this

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau

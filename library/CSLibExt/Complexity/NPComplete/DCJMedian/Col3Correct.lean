/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedian.Col3Digraph
public import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod

/-!
# Correctness of the 3-COLOR to DCJ median tripartite digraph reduction

Proves completeness (`triPartition_of_colorable`) and soundness (`colorable_of_triPartition`)
for the tripartite Eulerian digraph `colWire n es` constructed in
`CSLibExt.Complexity.NPComplete.DCJMedian.Col3Digraph`, yielding `colInstance_spec`: for every
edge list `es` whose endpoints are below `n` and distinct, `WellFormed (colInstance n es)` and
`DCJMedianFeasible (colInstance n es) ↔ (edgeGraph n es).Colorable 3`.

Both the completeness construction (exact 12-triangle cover of `G_3 ∪ D_c` and 3-triangle cover of
`G_2 ∪ U`) and the soundness proof (torus-ID rigidity at hole-free vertices, highway propagation
along `a = 2`, `b = 3*e + 2`, `a = 5`, and the `G_3` and `G_2` contradictions) are derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal

open Cslib.Complexity.Karp

-- ### Completeness: a proper 3-coloring induces a directed triangle partition

private def g3PermFn : Fin 3 → Fin 3 → Fin 4 → Fin 6 → Fin 6
  | 0, 0, 0 => ![2, 0, 4, 3, 1, 5]
  | 0, 0, 1 => ![1, 2, 0, 3, 4, 5]
  | 0, 0, 2 => ![1, 2, 0, 4, 3, 5]
  | 0, 0, 3 => ![0, 3, 1, 2, 4, 5]
  | 0, 1, 0 => ![2, 4, 1, 3, 0, 5]
  | 0, 1, 1 => ![1, 2, 0, 3, 4, 5]
  | 0, 1, 2 => ![1, 2, 0, 4, 3, 5]
  | 0, 1, 3 => ![0, 2, 3, 1, 4, 5]
  | 0, 2, 0 => ![5, 0, 1, 4, 3, 2]
  | 0, 2, 1 => ![1, 2, 0, 4, 3, 5]
  | 0, 2, 2 => ![1, 2, 0, 3, 5, 4]
  | 0, 2, 3 => ![1, 0, 2, 3, 4, 5]
  | 1, 0, 0 => ![1, 2, 0, 3, 4, 5]
  | 1, 0, 1 => ![2, 0, 4, 3, 1, 5]
  | 1, 0, 2 => ![1, 2, 0, 4, 3, 5]
  | 1, 0, 3 => ![3, 1, 0, 2, 4, 5]
  | 1, 1, 0 => ![1, 2, 0, 3, 4, 5]
  | 1, 1, 1 => ![2, 4, 1, 3, 0, 5]
  | 1, 1, 2 => ![1, 2, 0, 4, 3, 5]
  | 1, 1, 3 => ![2, 1, 3, 0, 4, 5]
  | 1, 2, 0 => ![1, 2, 0, 4, 3, 5]
  | 1, 2, 1 => ![5, 0, 1, 4, 3, 2]
  | 1, 2, 2 => ![1, 2, 0, 5, 4, 3]
  | 1, 2, 3 => ![1, 0, 2, 3, 4, 5]
  | 2, 0, 0 => ![1, 2, 0, 4, 3, 5]
  | 2, 0, 1 => ![1, 2, 0, 3, 4, 5]
  | 2, 0, 2 => ![2, 0, 4, 5, 3, 1]
  | 2, 0, 3 => ![1, 2, 0, 3, 4, 5]
  | 2, 1, 0 => ![1, 2, 0, 3, 4, 5]
  | 2, 1, 1 => ![1, 2, 0, 4, 3, 5]
  | 2, 1, 2 => ![2, 5, 1, 0, 3, 4]
  | 2, 1, 3 => ![1, 2, 0, 3, 4, 5]
  | 2, 2, 0 => ![1, 2, 0, 5, 3, 4]
  | 2, 2, 1 => ![1, 2, 0, 4, 5, 3]
  | 2, 2, 2 => ![3, 0, 1, 5, 2, 4]
  | 2, 2, 3 => ![0, 1, 2, 3, 4, 5]

private def g3PermInvFn (col l : Fin 3) (idx : Fin 4) (y : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun x => g3PermFn col l idx x == y).getD y

private theorem g3PermFn_left_inv :
    ∀ col l idx x, g3PermInvFn col l idx (g3PermFn col l idx x) = x := by decide

private theorem g3PermFn_right_inv :
    ∀ col l idx y, g3PermFn col l idx (g3PermInvFn col l idx y) = y := by decide

private def g3Perm (col l : Fin 3) (idx : Fin 4) : Equiv.Perm (Fin 6) where
  toFun := g3PermFn col l idx
  invFun := g3PermInvFn col l idx
  left_inv := g3PermFn_left_inv col l idx
  right_inv := g3PermFn_right_inv col l idx

private def g3WithD (col : Fin 3) (p : Fin 3 × Fin 4 × Fin 6) : Fin 3 × Fin 4 × Fin 6 :=
  if p = (0, ⟨col.val, by omega⟩, 1) then (1, ⟨col.val, by omega⟩, 1)
  else if p = (1, ⟨col.val, by omega⟩, 0) then (2, ⟨col.val, by omega⟩, 0)
  else if p = (2, ⟨col.val, by omega⟩, 2) then (0, ⟨col.val, by omega⟩, 2)
  else g3Fwd p

private def g3Step (col : Fin 3) (p : Fin 3 × Fin 4 × Fin 6) : Fin 3 × Fin 4 × Fin 6 :=
  g3WithD col (p.1, p.2.1, g3PermFn col p.1 p.2.1 p.2.2)

private theorem g3Perm_fixes_loops :
    ∀ (col : Fin 3) (p : Fin 3 × Fin 4 × Fin 6),
      (p.2.1.val = 3 ∨ 3 ≤ p.2.2.val) → g3IsArc p = false →
      g3PermFn col p.1 p.2.1 p.2.2 = p.2.2 := by decide

private theorem g3Perm_noncol_torus :
    ∀ (col l : Fin 3) (c : Fin 3), c ≠ col →
      g3PermFn col l ⟨c.val, by omega⟩ 0 = 1 ∧
      g3PermFn col l ⟨c.val, by omega⟩ 1 = 2 ∧
      g3PermFn col l ⟨c.val, by omega⟩ 2 = 0 := by decide

private theorem g3Perm_col_torus :
    ∀ (col : Fin 3),
      g3PermFn col 0 ⟨col.val, by omega⟩ 0 = 2 ∧ g3PermFn col 0 ⟨col.val, by omega⟩ 1 = 0 ∧
      g3PermFn col 1 ⟨col.val, by omega⟩ 0 = 2 ∧ g3PermFn col 1 ⟨col.val, by omega⟩ 2 = 1 ∧
      g3PermFn col 2 ⟨col.val, by omega⟩ 1 = 0 ∧ g3PermFn col 2 ⟨col.val, by omega⟩ 2 = 1 := by
  decide

private theorem g3Step_cube_g3 :
    ∀ (col : Fin 3) (p : Fin 3 × Fin 4 × Fin 6), g3IsArc p = true →
      g3Step col (g3Step col (g3Step col (g3Fwd p))) = g3Fwd p := by decide

private theorem g3Step_cube_D :
    ∀ (col : Fin 3),
      g3Step col (g3Step col (g3Step col (1, ⟨col.val, by omega⟩, 1))) =
        (1, ⟨col.val, by omega⟩, 1) ∧
      g3Step col (g3Step col (g3Step col (2, ⟨col.val, by omega⟩, 0))) =
        (2, ⟨col.val, by omega⟩, 0) ∧
      g3Step col (g3Step col (g3Step col (0, ⟨col.val, by omega⟩, 2))) =
        (0, ⟨col.val, by omega⟩, 2) := by
  decide

private theorem g3Step_in_g3WithD :
    ∀ (col : Fin 3) (p : Fin 3 × Fin 4 × Fin 6),
      (g3IsArc (g3Bwd p) = true ∨ p = (1, ⟨col.val, by omega⟩, 1) ∨
        p = (2, ⟨col.val, by omega⟩, 0) ∨ p = (0, ⟨col.val, by omega⟩, 2)) →
      let s' := g3PermFn col p.1 p.2.1 p.2.2
      (p.2.1.val = 3 ∨ 3 ≤ s'.val) ∨
        (p.1, p.2.1, s') = (0, ⟨col.val, by omega⟩, 1) ∨
        (p.1, p.2.1, s') = (1, ⟨col.val, by omega⟩, 0) ∨
        (p.1, p.2.1, s') = (2, ⟨col.val, by omega⟩, 2) := by decide

private theorem g3Step_closed :
    ∀ (col : Fin 3) (p : Fin 3 × Fin 4 × Fin 6),
      (g3IsArc (g3Bwd p) = true ∨ p = (1, ⟨col.val, by omega⟩, 1) ∨
        p = (2, ⟨col.val, by omega⟩, 0) ∨ p = (0, ⟨col.val, by omega⟩, 2)) →
      let q := g3Step col p
      (g3IsArc (g3Bwd q) = true ∨ q = (1, ⟨col.val, by omega⟩, 1) ∨
        q = (2, ⟨col.val, by omega⟩, 0) ∨ q = (0, ⟨col.val, by omega⟩, 2)) := by decide

private def upPerm : Equiv.Perm (Fin 6) where
  toFun := ![1, 2, 0, 3, 4, 5]
  invFun := ![2, 0, 1, 3, 4, 5]
  left_inv := by decide
  right_inv := by decide

private def downPerm : Equiv.Perm (Fin 6) where
  toFun := ![2, 0, 1, 3, 4, 5]
  invFun := ![1, 2, 0, 3, 4, 5]
  left_inv := by decide
  right_inv := by decide

private def g2PermX : Equiv.Perm (Fin 6) where
  toFun := ![1, 2, 3, 0, 4, 5]
  invFun := ![3, 0, 1, 2, 4, 5]
  left_inv := by decide
  right_inv := by decide

private def g2PermY : Equiv.Perm (Fin 6) where
  toFun := ![3, 2, 0, 1, 4, 5]
  invFun := ![2, 3, 1, 0, 4, 5]
  left_inv := by decide
  right_inv := by decide

private def g2PermZ : Equiv.Perm (Fin 6) where
  toFun := ![1, 3, 0, 2, 4, 5]
  invFun := ![2, 0, 3, 1, 4, 5]
  left_inv := by decide
  right_inv := by decide

private def colSigma (n : ℕ) (es : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (u : Fin (colV n es.length)) : Equiv.Perm (Fin 6) :=
  match colDecode n es.length u with
  | Sum.inr (v, l) => g3Perm (col v.val) l 3
  | Sum.inl (v, c, a, b) =>
    if isG3Hole es.length a.val b.val then
      g3Perm (col v.val) (g3HoleLayer es.length a.val b.val) ⟨c.val, by omega⟩
    else if isG2Hole es.length a.val b.val then
      if hbj : b.val / 3 < es.length then
        let edge := es[b.val / 3]'hbj
        if (v.val = edge.1 ∧ col edge.1 ≠ c) ∨ (v.val = edge.2 ∧ col edge.1 = c) then
          if a.val = 3 then g2PermX
          else if b.val % 3 = 0 then g2PermY
          else g2PermZ
        else if col v.val = c then downPerm else upPerm
      else if col v.val = c then downPerm else upPerm
    else if col v.val = c then downPerm else upPerm

private theorem colSigma_g3V (n : ℕ) (es : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (v : Fin n) (l : Fin 3) (idx : Fin 4) :
    colSigma n es col (g3V n es.length v l idx) = g3Perm (col v.val) l idx := by
  by_cases h : idx.val < 3
  · fin_cases l <;>
    · simp only [g3V, h, ↓reduceDIte, colSigma, colDecode_torusV, isG3Hole, g3HoleLayer]
      simp
  · have h3 : idx = 3 := Fin.ext (by omega)
    subst h3
    simp [g3V, colSigma, colDecode_clauseV]

private theorem colSigma_fixes_loops {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2} (col : ℕ → Fin 3)
    (p : Fin (colV n es.length) × Fin 6) (hl : colIsLoop n es hb p = true) :
    colSigma n es col p.1 p.2 = p.2 := by
  rcases p with ⟨u, s⟩
  have hnot : ¬ colIsLoop n es hb (u, s) = false := by rw [hl]; decide
  rw [colIsLoop_iff] at hnot
  push Not at hnot
  rw [← colEncode_colDecode u] at hnot ⊢
  generalize colDecode n es.length u = d at hnot ⊢
  rcases d with ⟨v, c, a, b⟩ | ⟨v, l⟩
  · dsimp only [colEncode] at hnot ⊢
    have hs3 : 3 ≤ s.val := by
      have := hnot.1 v c a b rfl; omega
    by_cases hg3 : isG3Hole es.length a.val b.val = true
    · obtain ⟨l, heq⟩ := torusV_eq_g3V_of_isG3Hole v c a b hg3
      rw [heq] at hnot ⊢
      rw [colSigma_g3V]
      have hna : g3IsArc (l, ⟨c.val, by omega⟩, s) = false := by
        cases h' : g3IsArc (l, ⟨c.val, by omega⟩, s)
        · rfl
        · exact absurd rfl (hnot.2.1 v (l, ⟨c.val, by omega⟩, s) h')
      exact g3Perm_fixes_loops (col v.val) _ (Or.inr hs3) hna
    · by_cases hs45 : s = 4 ∨ s = 5
      · rcases hs45 with rfl | rfl <;>
          (unfold colSigma; rw [colDecode_torusV]; simp only [hg3, Bool.false_eq_true, ↓reduceIte];
            split_ifs <;> rfl)
      · have hs3eq : s = 3 := by
          have h4 : s.val ≠ 4 := fun h => hs45 (Or.inl (Fin.ext h))
          have h5 : s.val ≠ 5 := fun h => hs45 (Or.inr (Fin.ext h))
          exact Fin.ext (by omega)
        subst hs3eq
        unfold colSigma; rw [colDecode_torusV]; simp only [hg3, Bool.false_eq_true, ↓reduceIte]
        by_cases hg2 : isG2Hole es.length a.val b.val = true
        · simp only [hg2, ↓reduceIte]
          have hblt : b.val < 3 * es.length := by
            simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2; exact hg2.1
          have hbj : b.val / 3 < es.length := by omega
          simp only [hbj, ↓reduceDIte]
          set j : Fin es.length := ⟨b.val / 3, hbj⟩
          have hcase : (a.val = 3 ∧ b.val = 3 * j.val) ∨ (a.val = 4 ∧ b.val = 3 * j.val) ∨
              (a.val = 4 ∧ b.val = 3 * j.val + 1) := by
            simp only [isG2Hole, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
              decide_eq_true_eq] at hg2
            rcases hg2.2 with ⟨ha3, hm0⟩ | ⟨ha4, hm0 | hm1⟩
            · exact Or.inl ⟨ha3, by simp [j]; omega⟩
            · exact Or.inr (Or.inl ⟨ha4, by simp [j]; omega⟩)
            · exact Or.inr (Or.inr ⟨ha4, by simp [j]; omega⟩)
          have hvu : v.val ≠ (es[j.val]'j.isLt).1 := by
            intro heq
            rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
            · exact hnot.2.2 j c ⟨rfl, Or.inl (by congr 1 <;> exact Fin.ext (by assumption))⟩
            · exact hnot.2.2 j c ⟨rfl, Or.inr (Or.inl (by
                congr 1 <;> exact Fin.ext (by assumption)))⟩
            · exact hnot.2.2 j c ⟨rfl, Or.inr (Or.inr (Or.inl (by
                congr 1 <;> exact Fin.ext (by assumption))))⟩
          have hvv : v.val ≠ (es[j.val]'j.isLt).2 := by
            intro heq
            rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
            · exact hnot.2.2 j c ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl (by
                congr 1 <;> exact Fin.ext (by assumption)))))⟩
            · exact hnot.2.2 j c ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
                congr 1 <;> exact Fin.ext (by assumption))))))⟩
            · exact hnot.2.2 j c ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
                congr 1 <;> exact Fin.ext (by assumption))))))⟩
          have hcond_false : ¬ ((v.val = (es[b.val / 3]'hbj).1 ∧
              col (es[b.val / 3]'hbj).1 ≠ c) ∨
              (v.val = (es[b.val / 3]'hbj).2 ∧ col (es[b.val / 3]'hbj).1 = c)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hvu h1
            · exact hvv h1
          simp only [hcond_false, ↓reduceIte]
          split_ifs <;> rfl
        · simp only [hg2, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> rfl
  · dsimp only [colEncode] at hnot ⊢
    have hcl : clauseV n es.length v l = g3V n es.length v l 3 := by simp [g3V]
    rw [hcl] at hnot ⊢
    rw [colSigma_g3V]
    have hna : g3IsArc (l, 3, s) = false := by
      cases h' : g3IsArc (l, 3, s)
      · rfl
      · exact absurd rfl (hnot.2.1 v (l, 3, s) h')
    exact g3Perm_fixes_loops (col v.val) _ (Or.inl rfl) hna

private theorem g3WithD_D1 :
    ∀ col : Fin 3, g3WithD col (0, ⟨col.val, by omega⟩, 1) = (1, ⟨col.val, by omega⟩, 1) := by
  decide

private theorem g3WithD_D2 :
    ∀ col : Fin 3, g3WithD col (1, ⟨col.val, by omega⟩, 0) = (2, ⟨col.val, by omega⟩, 0) := by
  decide

private theorem g3WithD_D3 :
    ∀ col : Fin 3, g3WithD col (2, ⟨col.val, by omega⟩, 2) = (0, ⟨col.val, by omega⟩, 2) := by
  decide

private theorem netStep_g3_eq {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2} (col : ℕ → Fin 3)
    (v : Fin n) (p : Fin 3 × Fin 4 × Fin 6)
    (hp : g3IsArc (g3Bwd p) = true ∨ p = (1, ⟨(col v.val).val, by omega⟩, 1) ∨
      p = (2, ⟨(col v.val).val, by omega⟩, 0) ∨ p = (0, ⟨(col v.val).val, by omega⟩, 2)) :
    netStep (colWire n es hb) (colSigma n es col) (g3V n es.length v p.1 p.2.1, p.2.2) =
      let q := g3Step (col v.val) p
      (g3V n es.length v q.1 q.2.1, q.2.2) := by
  simp only [netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colSigma_g3V, colWire]
  change colWireFwd n es hb (g3V n es.length v p.1 p.2.1, g3PermFn (col v.val) p.1 p.2.1 p.2.2) = _
  rcases g3Step_in_g3WithD (col v.val) p hp with hval | hD1 | hD2 | hD3
  · have hne1 : (p.1, p.2.1, g3PermFn (col v.val) p.1 p.2.1 p.2.2) ≠
        (0, ⟨(col v.val).val, by omega⟩, 1) := by
      intro h; simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
    have hne2 : (p.1, p.2.1, g3PermFn (col v.val) p.1 p.2.1 p.2.2) ≠
        (1, ⟨(col v.val).val, by omega⟩, 0) := by
      intro h; simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
    have hne3 : (p.1, p.2.1, g3PermFn (col v.val) p.1 p.2.1 p.2.2) ≠
        (2, ⟨(col v.val).val, by omega⟩, 2) := by
      intro h; simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
    rw [colWireFwd_g3V _ _ _ _ hval]
    simp [g3Step, g3WithD, hne1, hne2, hne3]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hD1
    obtain ⟨h2', h3'⟩ := Prod.mk.inj h2
    simp only [g3Step, hD1, g3WithD_D1]
    rw [h3', h1, h2']
    have hlt : (col v.val).val < 3 := (col v.val).isLt
    have hg0 : g3V n es.length v 0 ⟨(col v.val).val, by omega⟩ =
        torusV n es.length v (col v.val) 0 ⟨3 * es.length, by unfold colQ; omega⟩ := by
      simp [g3V, hlt]
    have hg1 : g3V n es.length v 1 ⟨(col v.val).val, by omega⟩ =
        torusV n es.length v (col v.val) 0 ⟨3 * es.length + 1, by unfold colQ; omega⟩ := by
      simp [g3V, hlt]
    rw [hg0, hg1, colWireFwd_torus_1]
    congr 1; congr 1
    apply Fin.ext
    change (3 * es.length + 1) % colQ es.length = 3 * es.length + 1
    exact Nat.mod_eq_of_lt (by unfold colQ; omega)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hD2
    obtain ⟨h2', h3'⟩ := Prod.mk.inj h2
    simp only [g3Step, hD2, g3WithD_D2]
    rw [h3', h1, h2']
    have hlt : (col v.val).val < 3 := (col v.val).isLt
    have hg1 : g3V n es.length v 1 ⟨(col v.val).val, by omega⟩ =
        torusV n es.length v (col v.val) 0 ⟨3 * es.length + 1, by unfold colQ; omega⟩ := by
      simp [g3V, hlt]
    have hg2 : g3V n es.length v 2 ⟨(col v.val).val, by omega⟩ =
        torusV n es.length v (col v.val) 1 ⟨3 * es.length + 1, by unfold colQ; omega⟩ := by
      simp [g3V, hlt]
    rw [hg1, hg2, colWireFwd_torus_0]
    rfl
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hD3
    obtain ⟨h2', h3'⟩ := Prod.mk.inj h2
    simp only [g3Step, hD3, g3WithD_D3]
    rw [h3', h1, h2']
    have hlt : (col v.val).val < 3 := (col v.val).isLt
    have hg2 : g3V n es.length v 2 ⟨(col v.val).val, by omega⟩ =
        torusV n es.length v (col v.val) 1 ⟨3 * es.length + 1, by unfold colQ; omega⟩ := by
      simp [g3V, hlt]
    have hg0 : g3V n es.length v 0 ⟨(col v.val).val, by omega⟩ =
        torusV n es.length v (col v.val) 0 ⟨3 * es.length, by unfold colQ; omega⟩ := by
      simp [g3V, hlt]
    rw [hg2, hg0, colWireFwd_torus_2]
    congr 1; congr 1
    apply Fin.ext
    change (3 * es.length + 1 + colQ es.length - 1) % colQ es.length = 3 * es.length
    have hQ : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
    rw [show 3 * es.length + 1 + colQ es.length - 1 = 3 * es.length + colQ es.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem colSigma_torus_down {n : ℕ} {es : List (ℕ × ℕ)}
    {col : ℕ → Fin 3} (hproper : ColProper col es)
    (v : Fin n) (c : Fin 3) (hvc : col v.val = c) (a : Fin 6) (b : Fin (colQ es.length))
    (s : Fin 6) (hs : s.val < 3)
    (hnotD : ¬ (a.val = 0 ∧ b.val = 3 * es.length ∧ s = 2) ∧
             ¬ (a.val = 0 ∧ b.val = 3 * es.length + 1 ∧ s = 1) ∧
             ¬ (a.val = 1 ∧ b.val = 3 * es.length + 1 ∧ s = 0)) :
    colSigma n es col (torusV n es.length v c a b) s = downPerm s := by
  by_cases hg3 : isG3Hole es.length a.val b.val = true
  · have hcase : (a.val = 0 ∧ b.val = 3 * es.length) ∨
        (a.val = 0 ∧ b.val = 3 * es.length + 1) ∨
        (a.val = 1 ∧ b.val = 3 * es.length + 1) := by
      simp only [isG3Hole, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg3; tauto
    have hgt := g3Perm_col_torus (col v.val)
    rcases hcase with ⟨ha, hb0⟩ | ⟨ha, hb0⟩ | ⟨ha, hb0⟩
    · have heq : torusV n es.length v c a b =
          g3V n es.length v 0 ⟨(col v.val).val, by omega⟩ := by
        simp only [g3V, (col v.val).isLt, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by simp [hvc, ha, hb0])
      rw [heq, colSigma_g3V]
      fin_cases s <;> simp_all [g3Perm, downPerm]
    · have heq : torusV n es.length v c a b =
          g3V n es.length v 1 ⟨(col v.val).val, by omega⟩ := by
        simp only [g3V, (col v.val).isLt, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by simp [hvc, ha, hb0])
      rw [heq, colSigma_g3V]
      fin_cases s <;> simp_all [g3Perm, downPerm]
    · have heq : torusV n es.length v c a b =
          g3V n es.length v 2 ⟨(col v.val).val, by omega⟩ := by
        simp only [g3V, (col v.val).isLt, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by simp [hvc, ha, hb0])
      rw [heq, colSigma_g3V]
      fin_cases s <;> simp_all [g3Perm, downPerm]
  · unfold colSigma; rw [colDecode_torusV]; simp only [hg3, Bool.false_eq_true, ↓reduceIte]
    by_cases hg2 : isG2Hole es.length a.val b.val = true
    · simp only [hg2, ↓reduceIte]
      by_cases hbj : b.val / 3 < es.length
      · simp only [hbj, ↓reduceDIte]
        have hcond : ¬ ((v.val = (es[b.val / 3]'hbj).1 ∧ col (es[b.val / 3]'hbj).1 ≠ c) ∨
            (v.val = (es[b.val / 3]'hbj).2 ∧ col (es[b.val / 3]'hbj).1 = c)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [← h1] at h2; exact absurd hvc h2
          · have hp := hproper (es[b.val / 3]'hbj) (List.getElem_mem hbj)
            rw [h2, ← h1, hvc] at hp; exact absurd rfl hp
        simp [hcond, hvc]
      · simp [hbj, hvc]
    · simp [hg2, hvc]

private theorem colSigma_torus_up {n : ℕ} {es : List (ℕ × ℕ)}
    (col : ℕ → Fin 3) (v : Fin n) (c : Fin 3) (hvc : col v.val ≠ c)
    (a : Fin 6) (b : Fin (colQ es.length)) (s : Fin 6) (hs : s.val < 3)
    (hnotU : ∀ hbj : b.val / 3 < es.length,
      ((v.val = (es[b.val / 3]'hbj).1 ∧ col (es[b.val / 3]'hbj).1 ≠ c) ∨
       (v.val = (es[b.val / 3]'hbj).2 ∧ col (es[b.val / 3]'hbj).1 = c)) →
      ¬ (a.val = 3 ∧ b.val % 3 = 0 ∧ s = 2) ∧
      ¬ (a.val = 4 ∧ b.val % 3 = 0 ∧ s = 0) ∧
      ¬ (a.val = 4 ∧ b.val % 3 = 1 ∧ s = 1)) :
    colSigma n es col (torusV n es.length v c a b) s = upPerm s := by
  by_cases hg3 : isG3Hole es.length a.val b.val = true
  · obtain ⟨l, heq⟩ := torusV_eq_g3V_of_isG3Hole v c a b hg3
    rw [heq, colSigma_g3V]
    have hgt := g3Perm_noncol_torus (col v.val) l c hvc.symm
    fin_cases s <;> simp_all [g3Perm, upPerm]
  · unfold colSigma; rw [colDecode_torusV]; simp only [hg3, Bool.false_eq_true, ↓reduceIte]
    by_cases hg2 : isG2Hole es.length a.val b.val = true
    · simp only [hg2, ↓reduceIte]
      have hblt : b.val < 3 * es.length := by
        simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2; exact hg2.1
      have hbj : b.val / 3 < es.length := by omega
      simp only [hbj, ↓reduceDIte]
      by_cases hcond : (v.val = (es[b.val / 3]'hbj).1 ∧ col (es[b.val / 3]'hbj).1 ≠ c) ∨
          (v.val = (es[b.val / 3]'hbj).2 ∧ col (es[b.val / 3]'hbj).1 = c)
      · simp only [hcond, ↓reduceIte]
        have hnu := hnotU hbj hcond
        have hcase : (a.val = 3 ∧ b.val % 3 = 0) ∨ (a.val = 4 ∧ b.val % 3 = 0) ∨
            (a.val = 4 ∧ b.val % 3 = 1) := by
          simp only [isG2Hole, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            decide_eq_true_eq] at hg2
          rcases hg2.2 with ⟨ha3, hm0⟩ | ⟨ha4, hm0 | hm1⟩
          · exact Or.inl ⟨ha3, hm0⟩
          · exact Or.inr (Or.inl ⟨ha4, hm0⟩)
          · exact Or.inr (Or.inr ⟨ha4, hm1⟩)
        rcases hcase with ⟨ha, hm⟩ | ⟨ha, hm⟩ | ⟨ha, hm⟩
        · simp only [ha, ↓reduceIte]
          fin_cases s <;> simp_all [g2PermX, upPerm]
        · simp only [ha, show ¬ (4 = 3) by decide, ↓reduceIte, hm]
          fin_cases s <;> simp_all [g2PermY, upPerm]
        · simp only [ha, show ¬ (4 = 3) by decide, ↓reduceIte, hm, show ¬ (1 = 0) by decide]
          fin_cases s <;> simp_all [g2PermZ, upPerm]
      · simp [hcond, hvc]
    · simp [hg2, hvc]

theorem triPartition_of_colorable {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2)
    (hcol : (edgeGraph n es).Colorable 3) :
    ∃ σ : Fin (colV n es.length) → Equiv.Perm (Fin 6),
      (∀ p, colIsLoop n es hb p = true → σ p.1 p.2 = p.2) ∧
      (∀ p, colIsLoop n es hb p = false →
        netStep (colWire n es hb) σ
          (netStep (colWire n es hb) σ (netStep (colWire n es hb) σ p)) = p) := by
  obtain ⟨col, hproper⟩ := (colorable_iff_exists_colProper hb).1 hcol
  refine ⟨colSigma n es col, colSigma_fixes_loops col, ?_⟩
  let f := netStep (colWire n es hb) (colSigma n es col)
  have hQ : 0 < colQ es.length := by unfold colQ; omega
  have hg3_tri : ∀ (v : Fin n) (p : Fin 3 × Fin 4 × Fin 6),
      (g3IsArc (g3Bwd p) = true ∨ p = (1, ⟨(col v.val).val, by omega⟩, 1) ∨
        p = (2, ⟨(col v.val).val, by omega⟩, 0) ∨ p = (0, ⟨(col v.val).val, by omega⟩, 2)) →
      (g3Step (col v.val) (g3Step (col v.val) (g3Step (col v.val) p)) = p) →
      f (f (f (g3V n es.length v p.1 p.2.1, p.2.2))) = (g3V n es.length v p.1 p.2.1, p.2.2) := by
    intro v p hp h3
    have h1 := netStep_g3_eq (hb := hb) col v p hp
    have hp1 := g3Step_closed (col v.val) p hp
    have h2 := netStep_g3_eq (hb := hb) col v _ hp1
    have hp2 := g3Step_closed (col v.val) _ hp1
    have h3' := netStep_g3_eq (hb := hb) col v _ hp2
    dsimp only [f]
    rw [h1, h2, h3']
    simp [h3]
  have hg2_tri : ∀ (j : Fin es.length) (c : Fin 3),
      let edge := es[j.val]'j.isLt
      have hedge := hb edge (List.getElem_mem j.isLt)
      let u : Fin n := ⟨edge.1, hedge.1⟩
      let v : Fin n := ⟨edge.2, hedge.2.1⟩
      let b0 : Fin (colQ es.length) := ⟨3 * j.val, by unfold colQ; omega⟩
      let b1 : Fin (colQ es.length) := ⟨3 * j.val + 1, by unfold colQ; omega⟩
      f (f (f (torusV n es.length u c 3 b0, 3))) = (torusV n es.length u c 3 b0, 3) ∧
      f (f (f (torusV n es.length v c 4 b0, 3))) = (torusV n es.length v c 4 b0, 3) ∧
      f (f (f (torusV n es.length u c 4 b1, 3))) = (torusV n es.length u c 4 b1, 3) ∧
      f (f (f (torusV n es.length v c 3 b0, 3))) = (torusV n es.length v c 3 b0, 3) ∧
      f (f (f (torusV n es.length u c 4 b0, 3))) = (torusV n es.length u c 4 b0, 3) ∧
      f (f (f (torusV n es.length v c 4 b1, 3))) = (torusV n es.length v c 4 b1, 3) ∧
      (col edge.1 ≠ c →
        f (f (f (torusV n es.length u c 3 b0, 2))) = (torusV n es.length u c 3 b0, 2) ∧
        f (f (f (torusV n es.length u c 4 b0, 0))) = (torusV n es.length u c 4 b0, 0) ∧
        f (f (f (torusV n es.length u c 4 b1, 1))) = (torusV n es.length u c 4 b1, 1)) ∧
      (col edge.1 = c →
        f (f (f (torusV n es.length v c 3 b0, 2))) = (torusV n es.length v c 3 b0, 2) ∧
        f (f (f (torusV n es.length v c 4 b0, 0))) = (torusV n es.length v c 4 b0, 0) ∧
        f (f (f (torusV n es.length v c 4 b1, 1))) = (torusV n es.length v c 4 b1, 1)) := by
    intro j c edge hedge u v b0 b1
    have hne : edge.1 ≠ edge.2 := hedge.2.2
    have hne' : edge.2 ≠ edge.1 := hne.symm
    have hj0 : (3 * j.val) / 3 = j.val := by omega
    have hj1 : (3 * j.val + 1) / 3 = j.val := by omega
    have hm0 : (3 * j.val) % 3 = 0 := by omega
    have hm1 : (3 * j.val + 1) % 3 = 1 := by omega
    have hlt0 : 3 * j.val < 3 * es.length := by omega
    have hlt1 : 3 * j.val + 1 < 3 * es.length := by omega
    have hmod1 : (3 * j.val + 1) % colQ es.length = 3 * j.val + 1 :=
      Nat.mod_eq_of_lt (by unfold colQ; omega)
    have hmodsub : (3 * j.val + 1 + colQ es.length - 1) % colQ es.length = 3 * j.val := by
      have hQ' : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
      rw [show 3 * j.val + 1 + colQ es.length - 1 = 3 * j.val + colQ es.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
    have hcycle3 : ∀ (a b d : Fin (colV n es.length) × Fin 6),
        f a = b → f b = d → f d = a →
        f (f (f a)) = a ∧ f (f (f b)) = b ∧ f (f (f d)) = d := by
      intro a b d h1 h2 h3; exact ⟨by rw [h1, h2, h3], by rw [h2, h3, h1], by rw [h3, h1, h2]⟩
    by_cases huc : col edge.1 = c
    · have hsig_u : ∀ (a' : Fin 6) (b' : Fin (colQ es.length)),
          isG2Hole es.length a'.val b'.val = true → b'.val / 3 = j.val →
          colSigma n es col (torusV n es.length u c a' b') 3 = 3 := by
        intro a' b' hg2' hdiv
        have hg3' : isG3Hole es.length a'.val b'.val = false := by
          simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2'
          simp [isG3Hole, show b'.val ≠ 3 * es.length by omega,
            show b'.val ≠ 3 * es.length + 1 by omega]
        unfold colSigma; rw [colDecode_torusV]
        simp [hg3', hg2', hdiv, j.isLt, u, edge, huc, hne, downPerm]
      have hsig_vx : colSigma n es col (torusV n es.length v c 3 b0) = g2PermX := by
        unfold colSigma; rw [colDecode_torusV]
        simp [isG3Hole, isG2Hole, b0, hj0, hm0, hlt0, j.isLt, v, edge, huc]
      have hsig_vy : colSigma n es col (torusV n es.length v c 4 b0) = g2PermY := by
        unfold colSigma; rw [colDecode_torusV]
        simp [isG3Hole, isG2Hole, b0, hj0, hm0, hlt0, j.isLt, v, edge, huc]
      have hsig_vz : colSigma n es col (torusV n es.length v c 4 b1) = g2PermZ := by
        unfold colSigma; rw [colDecode_torusV]
        simp [isG3Hole, isG2Hole, b1, hj1, hm1, hlt1, j.isLt, v, edge, huc]
      have hu1 : f (torusV n es.length u c 4 b0, 3) = (torusV n es.length v c 4 b1, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [hsig_u 4 b0 (by simp [isG2Hole, b0, hm0, hlt0]) hj0]; exact hf5
      have hu2 : f (torusV n es.length u c 4 b1, 3) = (torusV n es.length v c 3 b0, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [hsig_u 4 b1 (by simp [isG2Hole, b1, hm1, hlt1]) hj1]; exact hf3
      have hu3 : f (torusV n es.length u c 3 b0, 3) = (torusV n es.length v c 4 b0, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [hsig_u 3 b0 (by simp [isG2Hole, b0, hm0, hlt0]) hj0]; exact hf1
      have hvx2 : f (torusV n es.length v c 3 b0, 2) = (torusV n es.length u c 4 b0, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_vx]
        exact hf4
      have hvx3 : f (torusV n es.length v c 3 b0, 3) = (torusV n es.length v c 4 b0, 0) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_vx]
        change colWireFwd n es hb (torusV n es.length v c 3 b0, 0) = _
        rw [colWireFwd_torus_0]; rfl
      have hvy0 : f (torusV n es.length v c 4 b0, 0) = (torusV n es.length u c 4 b1, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_vy]
        exact hf2
      have hvy3 : f (torusV n es.length v c 4 b0, 3) = (torusV n es.length v c 4 b1, 1) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_vy]
        change colWireFwd n es hb (torusV n es.length v c 4 b0, 1) = _
        rw [colWireFwd_torus_1]; congr 1; congr 1; exact Fin.ext hmod1
      have hvz1 : f (torusV n es.length v c 4 b1, 1) = (torusV n es.length u c 3 b0, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_vz]
        exact hf6
      have hvz3 : f (torusV n es.length v c 4 b1, 3) = (torusV n es.length v c 3 b0, 2) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_vz]
        change colWireFwd n es hb (torusV n es.length v c 4 b1, 2) = _
        rw [colWireFwd_torus_2]; congr 1; congr 1; exact Fin.ext hmodsub
      obtain ⟨c1a, c1b, c1c⟩ := hcycle3 _ _ _ hvx2 hu1 hvz3
      obtain ⟨c2a, c2b, c2c⟩ := hcycle3 _ _ _ hvy0 hu2 hvx3
      obtain ⟨c3a, c3b, c3c⟩ := hcycle3 _ _ _ hvz1 hu3 hvy3
      exact ⟨c3b, c3c, c2b, c2c, c1b, c1c, fun h => absurd huc h, fun _ => ⟨c1a, c2a, c3a⟩⟩
    · have hsig_v : ∀ (a' : Fin 6) (b' : Fin (colQ es.length)),
          isG2Hole es.length a'.val b'.val = true → b'.val / 3 = j.val →
          colSigma n es col (torusV n es.length v c a' b') 3 = 3 := by
        intro a' b' hg2' hdiv
        have hg3' : isG3Hole es.length a'.val b'.val = false := by
          simp only [isG2Hole, Bool.and_eq_true, decide_eq_true_eq] at hg2'
          simp [isG3Hole, show b'.val ≠ 3 * es.length by omega,
            show b'.val ≠ 3 * es.length + 1 by omega]
        unfold colSigma; rw [colDecode_torusV]
        simp only [hg3', Bool.false_eq_true, ↓reduceIte, hg2', hdiv, j.isLt, ↓reduceDIte, v, edge,
          hne', huc, false_and, and_false, or_self]
        split_ifs <;> rfl
      have hsig_ux : colSigma n es col (torusV n es.length u c 3 b0) = g2PermX := by
        unfold colSigma; rw [colDecode_torusV]
        simp [isG3Hole, isG2Hole, b0, hj0, hm0, hlt0, j.isLt, u, edge, huc]
      have hsig_uy : colSigma n es col (torusV n es.length u c 4 b0) = g2PermY := by
        unfold colSigma; rw [colDecode_torusV]
        simp [isG3Hole, isG2Hole, b0, hj0, hm0, hlt0, j.isLt, u, edge, huc]
      have hsig_uz : colSigma n es col (torusV n es.length u c 4 b1) = g2PermZ := by
        unfold colSigma; rw [colDecode_torusV]
        simp [isG3Hole, isG2Hole, b1, hj1, hm1, hlt1, j.isLt, u, edge, huc]
      have hv1 : f (torusV n es.length v c 4 b0, 3) = (torusV n es.length u c 4 b1, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [hsig_v 4 b0 (by simp [isG2Hole, b0, hm0, hlt0]) hj0]; exact hf2
      have hv2 : f (torusV n es.length v c 4 b1, 3) = (torusV n es.length u c 3 b0, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [hsig_v 4 b1 (by simp [isG2Hole, b1, hm1, hlt1]) hj1]; exact hf6
      have hv3 : f (torusV n es.length v c 3 b0, 3) = (torusV n es.length u c 4 b0, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [hsig_v 3 b0 (by simp [isG2Hole, b0, hm0, hlt0]) hj0]; exact hf4
      have hux2 : f (torusV n es.length u c 3 b0, 2) = (torusV n es.length v c 4 b0, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_ux]
        exact hf1
      have hux3 : f (torusV n es.length u c 3 b0, 3) = (torusV n es.length u c 4 b0, 0) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_ux]
        change colWireFwd n es hb (torusV n es.length u c 3 b0, 0) = _
        rw [colWireFwd_torus_0]; rfl
      have huy0 : f (torusV n es.length u c 4 b0, 0) = (torusV n es.length v c 4 b1, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_uy]
        exact hf5
      have huy3 : f (torusV n es.length u c 4 b0, 3) = (torusV n es.length u c 4 b1, 1) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_uy]
        change colWireFwd n es hb (torusV n es.length u c 4 b0, 1) = _
        rw [colWireFwd_torus_1]; congr 1; congr 1; exact Fin.ext hmod1
      have huz1 : f (torusV n es.length u c 4 b1, 1) = (torusV n es.length v c 3 b0, 3) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_uz]
        exact hf3
      have huz3 : f (torusV n es.length u c 4 b1, 3) = (torusV n es.length u c 3 b0, 2) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire, hsig_uz]
        change colWireFwd n es hb (torusV n es.length u c 4 b1, 2) = _
        rw [colWireFwd_torus_2]; congr 1; congr 1; exact Fin.ext hmodsub
      obtain ⟨c1a, c1b, c1c⟩ := hcycle3 _ _ _ hux2 hv1 huz3
      obtain ⟨c2a, c2b, c2c⟩ := hcycle3 _ _ _ huy0 hv2 hux3
      obtain ⟨c3a, c3b, c3c⟩ := hcycle3 _ _ _ huz1 hv3 huy3
      exact ⟨c2c, c1b, c1c, c3b, c3c, c2b, fun _ => ⟨c1a, c2a, c3a⟩, fun h => absurd h huc⟩
  intro p hp
  rcases (colIsLoop_iff p).1 hp with
    ⟨v, c, a, b, hpu, hs⟩ | ⟨v, q, harc, hpeq⟩ | ⟨j, c, hs3, hcases⟩
  · rcases p with ⟨u, s⟩
    dsimp only at hpu hs
    subst hpu
    have hdown_tri : col v.val = c →
        ∀ a₀ : Fin 6, ∀ b₀ : Fin (colQ es.length),
        ¬ (a₀.val = 0 ∧ b₀.val = 3 * es.length) →
        let a1 : Fin 6 := ⟨(a₀.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
        let b1 : Fin (colQ es.length) := ⟨(b₀.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩
        f (f (f (torusV n es.length v c a₀ b₀, 2))) = (torusV n es.length v c a₀ b₀, 2) ∧
        f (f (f (torusV n es.length v c a₀ b1, 1))) = (torusV n es.length v c a₀ b1, 1) ∧
        f (f (f (torusV n es.length v c a1 b1, 0))) = (torusV n es.length v c a1 b1, 0) := by
      intro hvc a₀ b₀ hneD a1 b1
      have hne0 : ¬ (a₀.val = 0 ∧ b₀.val = 3 * es.length ∧ (2 : Fin 6) = 2) ∧
                  ¬ (a₀.val = 0 ∧ b₀.val = 3 * es.length + 1 ∧ (2 : Fin 6) = 1) ∧
                  ¬ (a₀.val = 1 ∧ b₀.val = 3 * es.length + 1 ∧ (2 : Fin 6) = 0) :=
        ⟨fun h => hneD ⟨h.1, h.2.1⟩, fun h => absurd h.2.2 (by decide),
          fun h => absurd h.2.2 (by decide)⟩
      have hne1 : ¬ (a₀.val = 0 ∧ b1.val = 3 * es.length ∧ (1 : Fin 6) = 2) ∧
                  ¬ (a₀.val = 0 ∧ b1.val = 3 * es.length + 1 ∧ (1 : Fin 6) = 1) ∧
                  ¬ (a₀.val = 1 ∧ b1.val = 3 * es.length + 1 ∧ (1 : Fin 6) = 0) := by
        refine ⟨fun h => absurd h.2.2 (by decide), fun ⟨ha, hb1, _⟩ => hneD ⟨ha, ?_⟩,
          fun h => absurd h.2.2 (by decide)⟩
        have hb1' : (b₀.val + 1) % colQ es.length = 3 * es.length + 1 := hb1
        by_cases htop : b₀.val + 1 = colQ es.length
        · rw [htop, Nat.mod_self] at hb1'; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hb1'; omega
      have hne2 : ¬ (a1.val = 0 ∧ b1.val = 3 * es.length ∧ (0 : Fin 6) = 2) ∧
                  ¬ (a1.val = 0 ∧ b1.val = 3 * es.length + 1 ∧ (0 : Fin 6) = 1) ∧
                  ¬ (a1.val = 1 ∧ b1.val = 3 * es.length + 1 ∧ (0 : Fin 6) = 0) := by
        refine ⟨fun h => absurd h.2.2 (by decide), fun h => absurd h.2.2 (by decide),
          fun ⟨ha1, hb1, _⟩ => hneD ⟨?_, ?_⟩⟩
        · have : (a₀.val + 1) % 6 = 1 := ha1; omega
        · have hb1' : (b₀.val + 1) % colQ es.length = 3 * es.length + 1 := hb1
          by_cases htop : b₀.val + 1 = colQ es.length
          · rw [htop, Nat.mod_self] at hb1'; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hb1'; omega
      have s1 : f (torusV n es.length v c a₀ b₀, 2) = (torusV n es.length v c a₀ b1, 1) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [colSigma_torus_down hproper v c hvc a₀ b₀ 2 (by decide) hne0]
        exact colWireFwd_torus_1 v c a₀ b₀
      have s2 : f (torusV n es.length v c a₀ b1, 1) = (torusV n es.length v c a1 b1, 0) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [colSigma_torus_down hproper v c hvc a₀ b1 1 (by decide) hne1]
        exact colWireFwd_torus_0 v c a₀ b1
      have s3 : f (torusV n es.length v c a1 b1, 0) = (torusV n es.length v c a₀ b₀, 2) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [colSigma_torus_down hproper v c hvc a1 b1 0 (by decide) hne2]
        change colWireFwd n es hb (torusV n es.length v c a1 b1, 2) = _
        rw [colWireFwd_torus_2]
        congr 1; congr 1
        · exact Fin.ext (by dsimp only [a1]; omega)
        · exact Fin.ext (colQ_sub_add_one b₀.isLt)
      exact ⟨by rw [s1, s2, s3], by rw [s2, s3, s1], by rw [s3, s1, s2]⟩
    have hup_tri : col v.val ≠ c →
        ∀ a₀ : Fin 6, ∀ b₀ : Fin (colQ es.length),
        (∀ hbj : b₀.val / 3 < es.length,
          ((v.val = (es[b₀.val / 3]'hbj).1 ∧ col (es[b₀.val / 3]'hbj).1 ≠ c) ∨
           (v.val = (es[b₀.val / 3]'hbj).2 ∧ col (es[b₀.val / 3]'hbj).1 = c)) →
          ¬ (a₀.val = 3 ∧ b₀.val % 3 = 0)) →
        let a1 : Fin 6 := ⟨(a₀.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
        let b1 : Fin (colQ es.length) := ⟨(b₀.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩
        f (f (f (torusV n es.length v c a₀ b₀, 2))) = (torusV n es.length v c a₀ b₀, 2) ∧
        f (f (f (torusV n es.length v c a1 b₀, 0))) = (torusV n es.length v c a1 b₀, 0) ∧
        f (f (f (torusV n es.length v c a1 b1, 1))) = (torusV n es.length v c a1 b1, 1) := by
      intro hvc a₀ b₀ hneU a1 b1
      have hnu0 : ∀ hbj : b₀.val / 3 < es.length,
          ((v.val = (es[b₀.val / 3]'hbj).1 ∧ col (es[b₀.val / 3]'hbj).1 ≠ c) ∨
           (v.val = (es[b₀.val / 3]'hbj).2 ∧ col (es[b₀.val / 3]'hbj).1 = c)) →
          ¬ (a₀.val = 3 ∧ b₀.val % 3 = 0 ∧ (2 : Fin 6) = 2) ∧
          ¬ (a₀.val = 4 ∧ b₀.val % 3 = 0 ∧ (2 : Fin 6) = 0) ∧
          ¬ (a₀.val = 4 ∧ b₀.val % 3 = 1 ∧ (2 : Fin 6) = 1) := fun hbj hc =>
        ⟨fun h => hneU hbj hc ⟨h.1, h.2.1⟩, fun h => absurd h.2.2 (by decide),
          fun h => absurd h.2.2 (by decide)⟩
      have hnu1 : ∀ hbj : b₀.val / 3 < es.length,
          ((v.val = (es[b₀.val / 3]'hbj).1 ∧ col (es[b₀.val / 3]'hbj).1 ≠ c) ∨
           (v.val = (es[b₀.val / 3]'hbj).2 ∧ col (es[b₀.val / 3]'hbj).1 = c)) →
          ¬ (a1.val = 3 ∧ b₀.val % 3 = 0 ∧ (0 : Fin 6) = 2) ∧
          ¬ (a1.val = 4 ∧ b₀.val % 3 = 0 ∧ (0 : Fin 6) = 0) ∧
          ¬ (a1.val = 4 ∧ b₀.val % 3 = 1 ∧ (0 : Fin 6) = 1) := fun hbj hc =>
        ⟨fun h => absurd h.2.2 (by decide),
          fun ⟨ha1, hm, _⟩ => hneU hbj hc ⟨by dsimp only [a1] at ha1; omega, hm⟩,
          fun h => absurd h.2.2 (by decide)⟩
      have hnu2 : ∀ hbj : b1.val / 3 < es.length,
          ((v.val = (es[b1.val / 3]'hbj).1 ∧ col (es[b1.val / 3]'hbj).1 ≠ c) ∨
           (v.val = (es[b1.val / 3]'hbj).2 ∧ col (es[b1.val / 3]'hbj).1 = c)) →
          ¬ (a1.val = 3 ∧ b1.val % 3 = 0 ∧ (1 : Fin 6) = 2) ∧
          ¬ (a1.val = 4 ∧ b1.val % 3 = 0 ∧ (1 : Fin 6) = 0) ∧
          ¬ (a1.val = 4 ∧ b1.val % 3 = 1 ∧ (1 : Fin 6) = 1) := by
        intro hbj hc
        refine ⟨fun h => absurd h.2.2 (by decide), fun h => absurd h.2.2 (by decide),
          fun ⟨ha1, hm1, _⟩ => ?_⟩
        have htop : b₀.val + 1 ≠ colQ es.length := by
          intro h; have : b1.val = 0 := by simp [b1, h]
          omega
        have hb1eq : b1.val = b₀.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hdiv : b₀.val / 3 = b1.val / 3 := by omega
        have hbj0 : b₀.val / 3 < es.length := by omega
        have hc0 : (v.val = (es[b₀.val / 3]'hbj0).1 ∧ col (es[b₀.val / 3]'hbj0).1 ≠ c) ∨
            (v.val = (es[b₀.val / 3]'hbj0).2 ∧ col (es[b₀.val / 3]'hbj0).1 = c) := by
          simpa [hdiv] using hc
        exact hneU hbj0 hc0 ⟨by dsimp only [a1] at ha1; omega, by omega⟩
      have s1 : f (torusV n es.length v c a₀ b₀, 2) = (torusV n es.length v c a1 b₀, 0) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [colSigma_torus_up col v c hvc a₀ b₀ 2 (by decide) hnu0]
        exact colWireFwd_torus_0 v c a₀ b₀
      have s2 : f (torusV n es.length v c a1 b₀, 0) = (torusV n es.length v c a1 b1, 1) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [colSigma_torus_up col v c hvc a1 b₀ 0 (by decide) hnu1]
        exact colWireFwd_torus_1 v c a1 b₀
      have s3 : f (torusV n es.length v c a1 b1, 1) = (torusV n es.length v c a₀ b₀, 2) := by
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, colWire]
        rw [colSigma_torus_up col v c hvc a1 b1 1 (by decide) hnu2]
        change colWireFwd n es hb (torusV n es.length v c a1 b1, 2) = _
        rw [colWireFwd_torus_2]
        congr 1; congr 1
        · exact Fin.ext (by dsimp only [a1]; omega)
        · exact Fin.ext (colQ_sub_add_one b₀.isLt)
      exact ⟨by rw [s1, s2, s3], by rw [s2, s3, s1], by rw [s3, s1, s2]⟩
    have hlt3e1 : 3 * es.length + 1 < colQ es.length := by unfold colQ; omega
    by_cases hvc : col v.val = c
    · by_cases hs0 : s = 0
      · subst hs0
        let a₀ : Fin 6 := ⟨(a.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
        let b₀ : Fin (colQ es.length) :=
          ⟨(b.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩
        have ha1 : (⟨(a₀.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a :=
          Fin.ext (by dsimp [a₀]; omega)
        have hb1 : (⟨(b₀.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ : Fin (colQ es.length)) = b :=
          Fin.ext (colQ_add_sub_one b.isLt)
        by_cases hD : a₀.val = 0 ∧ b₀.val = 3 * es.length
        · have hae : a = 1 := by rw [← ha1]; exact Fin.ext (by simp [hD.1])
          have hbe : b = ⟨3 * es.length + 1, hlt3e1⟩ := by
            rw [← hb1]; exact Fin.ext (by simp [hD.2, Nat.mod_eq_of_lt hlt3e1])
          have heq : torusV n es.length v c a b =
              g3V n es.length v 2 ⟨(col v.val).val, by omega⟩ := by
            simp only [g3V, (col v.val).isLt, ↓reduceDIte]
            rw [hae, hbe]; congr 1; exact Fin.ext (by simp [hvc])
          rw [heq]
          exact hg3_tri v (2, ⟨(col v.val).val, by omega⟩, 0) (Or.inr (Or.inr (Or.inl rfl)))
            (g3Step_cube_D (col v.val)).2.1
        · have h := (hdown_tri hvc a₀ b₀ hD).2.2
          rwa [ha1, hb1] at h
      by_cases hs1 : s = 1
      · subst hs1
        let b₀ : Fin (colQ es.length) :=
          ⟨(b.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩
        have hb1 : (⟨(b₀.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ : Fin (colQ es.length)) = b :=
          Fin.ext (colQ_add_sub_one b.isLt)
        by_cases hD : a.val = 0 ∧ b₀.val = 3 * es.length
        · have hae : a = 0 := Fin.ext hD.1
          have hbe : b = ⟨3 * es.length + 1, hlt3e1⟩ := by
            rw [← hb1]; exact Fin.ext (by simp [hD.2, Nat.mod_eq_of_lt hlt3e1])
          have heq : torusV n es.length v c a b =
              g3V n es.length v 1 ⟨(col v.val).val, by omega⟩ := by
            simp only [g3V, (col v.val).isLt, ↓reduceDIte]
            rw [hae, hbe]; congr 1; exact Fin.ext (by simp [hvc])
          rw [heq]
          exact hg3_tri v (1, ⟨(col v.val).val, by omega⟩, 1) (Or.inr (Or.inl rfl))
            (g3Step_cube_D (col v.val)).1
        · have h := (hdown_tri hvc a b₀ hD).2.1
          rwa [hb1] at h
      have hs2 : s = 2 := Fin.ext (by
        have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
        have h1 : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
        omega)
      subst hs2
      by_cases hD : a.val = 0 ∧ b.val = 3 * es.length
      · have heq : torusV n es.length v c a b =
            g3V n es.length v 0 ⟨(col v.val).val, by omega⟩ := by
          simp only [g3V, (col v.val).isLt, ↓reduceDIte]
          congr 1 <;> exact Fin.ext (by simp [hvc, hD.1, hD.2])
        rw [heq]
        exact hg3_tri v (0, ⟨(col v.val).val, by omega⟩, 2) (Or.inr (Or.inr (Or.inr rfl)))
          (g3Step_cube_D (col v.val)).2.2
      · exact (hdown_tri hvc a b hD).1
    · by_cases hs0 : s = 0
      · subst hs0
        let a₀ : Fin 6 := ⟨(a.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
        have ha1 : (⟨(a₀.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a :=
          Fin.ext (by dsimp [a₀]; omega)
        by_cases hU : ∃ hbj : b.val / 3 < es.length,
            ((v.val = (es[b.val / 3]'hbj).1 ∧ col (es[b.val / 3]'hbj).1 ≠ c) ∨
             (v.val = (es[b.val / 3]'hbj).2 ∧ col (es[b.val / 3]'hbj).1 = c)) ∧
            (a₀.val = 3 ∧ b.val % 3 = 0)
        · obtain ⟨hbj, hcond, ha0, hm0⟩ := hU
          let j : Fin es.length := ⟨b.val / 3, hbj⟩
          have htri := hg2_tri j c
          have hae : a = 4 := by rw [← ha1]; exact Fin.ext (by simp [ha0])
          have hbe : b = ⟨3 * j.val, by unfold colQ; omega⟩ := Fin.ext (by simp [j]; omega)
          rcases hcond with ⟨hv1, hc1⟩ | ⟨hv2, hc2⟩
          · have hve : v = ⟨(es[j.val]'j.isLt).1, (hb _ (List.getElem_mem j.isLt)).1⟩ :=
              Fin.ext hv1
            rw [hve, hae, hbe]; exact (htri.2.2.2.2.2.2.1 hc1).2.1
          · have hve : v = ⟨(es[j.val]'j.isLt).2, (hb _ (List.getElem_mem j.isLt)).2.1⟩ :=
              Fin.ext hv2
            rw [hve, hae, hbe]; exact (htri.2.2.2.2.2.2.2 hc2).2.1
        · have h := (hup_tri hvc a₀ b (fun hbj hc hpair => hU ⟨hbj, hc, hpair⟩)).2.1
          rwa [ha1] at h
      by_cases hs1 : s = 1
      · subst hs1
        let a₀ : Fin 6 := ⟨(a.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
        let b₀ : Fin (colQ es.length) :=
          ⟨(b.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩
        have ha1 : (⟨(a₀.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a :=
          Fin.ext (by dsimp [a₀]; omega)
        have hb1 : (⟨(b₀.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ : Fin (colQ es.length)) = b :=
          Fin.ext (colQ_add_sub_one b.isLt)
        by_cases hU : ∃ hbj : b₀.val / 3 < es.length,
            ((v.val = (es[b₀.val / 3]'hbj).1 ∧ col (es[b₀.val / 3]'hbj).1 ≠ c) ∨
             (v.val = (es[b₀.val / 3]'hbj).2 ∧ col (es[b₀.val / 3]'hbj).1 = c)) ∧
            (a₀.val = 3 ∧ b₀.val % 3 = 0)
        · obtain ⟨hbj, hcond, ha0, hm0⟩ := hU
          let j : Fin es.length := ⟨b₀.val / 3, hbj⟩
          have htri := hg2_tri j c
          have hae : a = 4 := by rw [← ha1]; exact Fin.ext (by simp [ha0])
          have hb0eq : b₀.val = 3 * j.val := by simp [j]; omega
          have hltj1 : 3 * j.val + 1 < colQ es.length := by unfold colQ; omega
          have hbe : b = ⟨3 * j.val + 1, hltj1⟩ := by
            rw [← hb1]; exact Fin.ext (by simp [hb0eq, Nat.mod_eq_of_lt hltj1])
          rcases hcond with ⟨hv1, hc1⟩ | ⟨hv2, hc2⟩
          · have hve : v = ⟨(es[j.val]'j.isLt).1, (hb _ (List.getElem_mem j.isLt)).1⟩ :=
              Fin.ext hv1
            rw [hve, hae, hbe]; exact (htri.2.2.2.2.2.2.1 hc1).2.2
          · have hve : v = ⟨(es[j.val]'j.isLt).2, (hb _ (List.getElem_mem j.isLt)).2.1⟩ :=
              Fin.ext hv2
            rw [hve, hae, hbe]; exact (htri.2.2.2.2.2.2.2 hc2).2.2
        · have h := (hup_tri hvc a₀ b₀ (fun hbj hc hpair => hU ⟨hbj, hc, hpair⟩)).2.2
          rwa [ha1, hb1] at h
      have hs2 : s = 2 := Fin.ext (by
        have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
        have h1 : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
        omega)
      subst hs2
      by_cases hU : ∃ hbj : b.val / 3 < es.length,
          ((v.val = (es[b.val / 3]'hbj).1 ∧ col (es[b.val / 3]'hbj).1 ≠ c) ∨
           (v.val = (es[b.val / 3]'hbj).2 ∧ col (es[b.val / 3]'hbj).1 = c)) ∧
          (a.val = 3 ∧ b.val % 3 = 0)
      · obtain ⟨hbj, hcond, ha0, hm0⟩ := hU
        let j : Fin es.length := ⟨b.val / 3, hbj⟩
        have htri := hg2_tri j c
        have hae : a = 3 := Fin.ext ha0
        have hbe : b = ⟨3 * j.val, by unfold colQ; omega⟩ := Fin.ext (by simp [j]; omega)
        rcases hcond with ⟨hv1, hc1⟩ | ⟨hv2, hc2⟩
        · have hve : v = ⟨(es[j.val]'j.isLt).1, (hb _ (List.getElem_mem j.isLt)).1⟩ :=
            Fin.ext hv1
          rw [hve, hae, hbe]; exact (htri.2.2.2.2.2.2.1 hc1).1
        · have hve : v = ⟨(es[j.val]'j.isLt).2, (hb _ (List.getElem_mem j.isLt)).2.1⟩ :=
            Fin.ext hv2
          rw [hve, hae, hbe]; exact (htri.2.2.2.2.2.2.2 hc2).1
      · exact (hup_tri hvc a b (fun hbj hc hpair => hU ⟨hbj, hc, hpair⟩)).1
  · have hsrc : g3IsArc (g3Bwd q) = true := by
      cases h : g3IsArc (g3Bwd q)
      · have hf := (g3Fwd_eq_self_iff _).2 h
        rw [g3Fwd_g3Bwd] at hf
        rw [← hf] at h; rw [harc] at h; exact absurd h (by decide)
      · rfl
    rw [hpeq]
    have hcube := g3Step_cube_g3 (col v.val) (g3Bwd q) hsrc
    rw [g3Fwd_g3Bwd] at hcube
    exact hg3_tri v q (Or.inl hsrc) hcube
  · rcases p with ⟨u, s⟩
    dsimp only at hs3 hcases
    subst hs3
    have htri := hg2_tri j c
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact htri.1
    · exact htri.2.2.2.2.1
    · exact htri.2.2.1
    · exact htri.2.2.2.1
    · exact htri.2.1
    · exact htri.2.2.2.2.2.1

-- ### Soundness: a directed triangle partition induces a proper 3-coloring

private def torusId (n e : ℕ) (u : Fin (colV n e)) : Option (Fin n × Fin 3) :=
  match colDecode n e u with
  | Sum.inl (v, c, _, _) => some (v, c)
  | Sum.inr _ => none

private theorem torusId_torusV (n e : ℕ) (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ e)) :
    torusId n e (torusV n e v c a b) = some (v, c) := by
  simp [torusId, colDecode_torusV]

private theorem torusId_g3V (n e : ℕ) (v : Fin n) (l : Fin 3) (idx : Fin 4) :
    torusId n e (g3V n e v l idx) = if h : idx.val < 3 then some (v, ⟨idx.val, h⟩) else none := by
  by_cases h : idx.val < 3
  · fin_cases l <;> simp [g3V, h, torusId_torusV]
  · simp [g3V, h, torusId, colDecode_clauseV]

private theorem g3Fwd_changes_idx :
    ∀ q : Fin 3 × Fin 4 × Fin 6, q.2.1.val < 3 → g3IsArc q = true →
      (g3Fwd q).2.1 ≠ q.2.1 := by decide

private theorem torusId_wire_nonTorus {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (p : Fin (colV n es.length) × Fin 6) (hact : colIsLoop n es hb p = false)
    (hnt : 3 ≤ p.2.val) (htor : (torusId n es.length p.1).isSome) :
    torusId n es.length (colWire n es hb p).1 ≠ torusId n es.length p.1 := by
  rcases (colIsLoop_iff p).1 hact with
    ⟨_, _, _, _, _, hlt⟩ | ⟨v, q, harc, rfl⟩ | ⟨j, c, hs3, hcases⟩
  · omega
  · have hval : q.2.1.val = 3 ∨ 3 ≤ q.2.2.val :=
      (g3Src_iff q).1 (Or.inl ((g3Arcs_fst_mem_iff q).2 harc))
    have hqlt : q.2.1.val < 3 := by
      rw [torusId_g3V] at htor
      by_contra hge
      simp [hge] at htor
    change torusId n es.length (colWireFwd n es hb (g3V n es.length v q.1 q.2.1, q.2.2)).1 ≠ _
    rw [colWireFwd_g3V _ _ _ _ hval, torusId_g3V, torusId_g3V]
    have hne := g3Fwd_changes_idx q hqlt harc
    simp only [hqlt, ↓reduceDIte]
    split_ifs with h1
    · intro h; simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h
      exact hne (Fin.ext h.2)
    · simp
  · rcases p with ⟨u, s⟩; dsimp only at hs3 hcases; subst hs3
    obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
    have hne := (hb _ (List.getElem_mem j.isLt)).2.2
    change torusId n es.length (colWireFwd n es hb (u, 3)).1 ≠ torusId n es.length u
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf1, torusId_torusV, torusId_torusV]; simp [Fin.ext_iff, hne.symm]
    · rw [hf5, torusId_torusV, torusId_torusV]; simp [Fin.ext_iff, hne.symm]
    · rw [hf3, torusId_torusV, torusId_torusV]; simp [Fin.ext_iff, hne.symm]
    · rw [hf4, torusId_torusV, torusId_torusV]; simp [Fin.ext_iff, hne]
    · rw [hf2, torusId_torusV, torusId_torusV]; simp [Fin.ext_iff, hne]
    · rw [hf6, torusId_torusV, torusId_torusV]; simp [Fin.ext_iff, hne]

private def isHoleFree (e a b : ℕ) : Prop :=
  isG3Hole e a b = false ∧ isG2Hole e a b = false

private theorem isHoleFree_col2 (e b : ℕ) : isHoleFree e 2 b := by
  simp [isHoleFree, isG3Hole, isG2Hole]

private theorem isHoleFree_col5 (e b : ℕ) : isHoleFree e 5 b := by
  simp [isHoleFree, isG3Hole, isG2Hole]

private theorem isHoleFree_row3e2 (e a : ℕ) : isHoleFree e a (3 * e + 2) := by
  simp [isHoleFree, isG3Hole, isG2Hole]

private theorem isHoleFree_col3_mod1 (e j : ℕ) : isHoleFree e 3 (3 * j + 1) := by
  simp only [isHoleFree, isG3Hole, isG2Hole]
  constructor
  · simp
  · have hm : (3 * j + 1) % 3 = 1 := by omega
    simp [hm]

private theorem sigma_actual_of_actual {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    {σ : Fin (colV n es.length) → Equiv.Perm (Fin 6)}
    (hfix : ∀ p, colIsLoop n es hb p = true → σ p.1 p.2 = p.2)
    (u : Fin (colV n es.length)) (s : Fin 6) (hact : colIsLoop n es hb (u, s) = false) :
    colIsLoop n es hb (u, σ u s) = false := by
  cases h : colIsLoop n es hb (u, σ u s)
  · rfl
  · have hfix' : σ u (σ u s) = σ u s := hfix (u, σ u s) h
    have heq : σ u s = s := (σ u).injective hfix'
    rw [heq] at h; rw [hact] at h; exact absurd h (by decide)

private theorem sigma_lt3_of_holeFree {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    {σ : Fin (colV n es.length) → Equiv.Perm (Fin 6)}
    (hfix : ∀ p, colIsLoop n es hb p = true → σ p.1 p.2 = p.2)
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length))
    (hhf : isHoleFree es.length a.val b.val) (s : Fin 6) (hs : s.val < 3) :
    (σ (torusV n es.length v c a b) s).val < 3 := by
  by_contra hge
  have hs3 : 3 ≤ (σ (torusV n es.length v c a b) s).val := by omega
  have hloop : colIsLoop n es hb
      (torusV n es.length v c a b, σ (torusV n es.length v c a b) s) = true := by
    rw [colIsLoop, decide_eq_true_eq]
    generalize σ (torusV n es.length v c a b) s = t at hs3 ⊢
    fin_cases t <;> dsimp only at hs3 ⊢ <;> try omega
    all_goals simp [colWireFwd, colDecode_torusV, hhf.1, hhf.2]
  have hact : colIsLoop n es hb (torusV n es.length v c a b, s) = false :=
    (colIsLoop_iff _).2 (Or.inl ⟨v, c, a, b, rfl, hs⟩)
  have hact' := sigma_actual_of_actual hfix _ _ hact
  rw [hloop] at hact'; exact absurd hact' (by decide)

private theorem torus_step_coord {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length)) (s : Fin 6) (hs : s.val < 3) :
    let da : ℕ := if s = 0 then 1 else if s = 1 then 0 else 5
    let db : ℕ := if s = 0 then 0 else if s = 1 then 1 else colQ es.length - 1
    colWire n es hb (torusV n es.length v c a b, s) =
      (torusV n es.length v c ⟨(a.val + da) % 6, Nat.mod_lt _ (by decide)⟩
        ⟨(b.val + db) % colQ es.length, Nat.mod_lt _ (by unfold colQ; omega)⟩, s) := by
  intro da db
  by_cases hs0 : s = 0
  · subst hs0; change colWireFwd n es hb _ = _; rw [colWireFwd_torus_0]
    congr 1; congr 1; exact Fin.ext (by simp [db, Nat.mod_eq_of_lt b.isLt])
  by_cases hs1 : s = 1
  · subst hs1; change colWireFwd n es hb _ = _; rw [colWireFwd_torus_1]
    congr 1; congr 1; exact Fin.ext (by simp [da, Nat.mod_eq_of_lt a.isLt])
  have hs2 : s = 2 := Fin.ext (by
    have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
    have h1 : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
    omega)
  subst hs2; change colWireFwd n es hb _ = _; rw [colWireFwd_torus_2]
  rfl

private def isDown (n e : ℕ) (σ : Fin (colV n e) → Equiv.Perm (Fin 6))
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ e)) : Prop :=
  let a1 : Fin 6 := ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
  let b1 : Fin (colQ e) := ⟨(b.val + 1) % colQ e, Nat.mod_lt _ (by unfold colQ; omega)⟩
  σ (torusV n e v c a b) 2 = 1 ∧
  σ (torusV n e v c a b1) 1 = 0 ∧
  σ (torusV n e v c a1 b1) 0 = 2

private def isUp (n e : ℕ) (σ : Fin (colV n e) → Equiv.Perm (Fin 6))
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ e)) : Prop :=
  let a1 : Fin 6 := ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
  let b1 : Fin (colQ e) := ⟨(b.val + 1) % colQ e, Nat.mod_lt _ (by unfold colQ; omega)⟩
  σ (torusV n e v c a b) 2 = 0 ∧
  σ (torusV n e v c a1 b) 0 = 1 ∧
  σ (torusV n e v c a1 b1) 1 = 2

private theorem fin6_third :
    ∀ (t x y z : Fin 6), t.val < 3 → x.val < 3 → y.val < 3 → z.val < 3 →
      x ≠ y → x ≠ z → y ≠ z → t ≠ x → t ≠ y → t = z := by decide

private theorem holeFree_step_ne {a : Fin 6} {b Q : ℕ} (hQ6 : 6 ≤ Q) (hb : b < Q)
    (t0 t1 t2 : Fin 6) (h0 : t0.val < 3) (h1 : t1.val < 3) (h2 : t2.val < 3)
    (hda : (a.val + (if t1 = 0 then 1 else if t1 = 1 then 0 else 5) +
      (if t2 = 0 then 1 else if t2 = 1 then 0 else 5) +
      (if t0 = 0 then 1 else if t0 = 1 then 0 else 5)) % 6 = a.val)
    (hdb : (b + (if t1 = 0 then 0 else if t1 = 1 then 1 else Q - 1) +
      (if t2 = 0 then 0 else if t2 = 1 then 1 else Q - 1) +
      (if t0 = 0 then 0 else if t0 = 1 then 1 else Q - 1)) % Q = b) :
    t1 ≠ t0 ∧ t2 ≠ t0 ∧ t1 ≠ t2 := by
  fin_cases t0 <;> (try exact absurd h0 (by decide))
  all_goals
    fin_cases t1 <;> (try exact absurd h1 (by decide))
    all_goals
      fin_cases t2 <;> (try exact absurd h2 (by decide))
      all_goals
        simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, add_zero, ne_eq,
          not_false_eq_true, and_self] at hda hdb ⊢
      all_goals
        first
        | omega
        | (exfalso
           by_cases htop : b + 3 < Q
           · rw [Nat.mod_eq_of_lt htop] at hdb; omega
           · rw [show b + 3 = (b + 3 - Q) + Q by omega,
               Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdb
             omega)

private theorem holeFree_cycle {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    {σ : Fin (colV n es.length) → Equiv.Perm (Fin 6)}
    (hfix : ∀ p, colIsLoop n es hb p = true → σ p.1 p.2 = p.2)
    (htri : ∀ p, colIsLoop n es hb p = false →
      netStep (colWire n es hb) σ
        (netStep (colWire n es hb) σ (netStep (colWire n es hb) σ p)) = p)
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length))
    (hhf : isHoleFree es.length a.val b.val) :
    let am : Fin 6 := ⟨(a.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
    let bm : Fin (colQ es.length) :=
      ⟨(b.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ (by unfold colQ; omega)⟩
    (σ (torusV n es.length v c a b) 2 = 1 ∧
     σ (torusV n es.length v c a b) 0 = 2 ∧
     σ (torusV n es.length v c a b) 1 = 0 ∧
     isDown n es.length σ v c a b ∧
     isDown n es.length σ v c am bm ∧
     isDown n es.length σ v c a bm) ∨
    (σ (torusV n es.length v c a b) 2 = 0 ∧
     σ (torusV n es.length v c a b) 0 = 1 ∧
     σ (torusV n es.length v c a b) 1 = 2 ∧
     isUp n es.length σ v c a b ∧
     isUp n es.length σ v c am b ∧
     isUp n es.length σ v c am bm) := by
  intro am bm
  have hQ : 0 < colQ es.length := by unfold colQ; omega
  have hQ6 : 6 ≤ colQ es.length := by unfold colQ; omega
  have hstep3 : ∀ s : Fin 6, s.val < 3 →
      let s1 := σ (torusV n es.length v c a b) s
      let p1 := colWire n es hb (torusV n es.length v c a b, s1)
      let s2 := σ p1.1 s1
      let p2 := colWire n es hb (p1.1, s2)
      s1.val < 3 ∧ s2.val < 3 ∧ s1 ≠ s ∧ s2 ≠ s ∧ s1 ≠ s2 ∧ σ p2.1 s2 = s := by
    intro s hs
    let u0 := torusV n es.length v c a b
    let s1 := σ u0 s
    have hs1 : s1.val < 3 := sigma_lt3_of_holeFree hfix v c a b hhf s hs
    let p1 := colWire n es hb (u0, s1)
    have hp1_f : netStep (colWire n es hb) σ (u0, s) = p1 := rfl
    have hp1_id : torusId n es.length p1.1 = some (v, c) := by
      have ht := torus_step_coord (hb := hb) v c a b s1 hs1
      change torusId n es.length (colWire n es hb (u0, s1)).1 = some (v, c)
      rw [ht, torusId_torusV]
    have hp1_snd : p1.2 = s1 := congrArg Prod.snd (torus_step_coord (hb := hb) v c a b s1 hs1)
    let s2 := σ p1.1 s1
    let p2 := colWire n es hb (p1.1, s2)
    have hp2_f : netStep (colWire n es hb) σ p1 = p2 := by
      simp [netStep, vertexPerm, hp1_snd, p2, s2]
    have hp_act : colIsLoop n es hb (u0, s) = false :=
      (colIsLoop_iff _).2 (Or.inl ⟨v, c, a, b, rfl, hs⟩)
    have hcube : netStep (colWire n es hb) σ p2 = (u0, s) := by
      rw [← hp2_f, ← hp1_f]; exact htri (u0, s) hp_act
    have hp2_inv : (p2.1, σ p2.1 p2.2) = (colWire n es hb).symm (u0, s) :=
      (Equiv.eq_symm_apply _).2 hcube
    have hp2_id : torusId n es.length p2.1 = some (v, c) := by
      have hfst := congrArg Prod.fst hp2_inv
      dsimp only at hfst
      rw [hfst]
      change torusId n es.length (colWireBwd n es hb (torusV n es.length v c a b, s)).1 =
        some (v, c)
      by_cases hs0 : s = 0
      · subst hs0; rw [colWireBwd_torus_0, torusId_torusV]
      by_cases hs1' : s = 1
      · subst hs1'; rw [colWireBwd_torus_1, torusId_torusV]
      have hs2' : s = 2 := Fin.ext (by
        have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
        have h1 : s.val ≠ 1 := fun h => hs1' (Fin.ext h)
        omega)
      subst hs2'; rw [colWireBwd_torus_2, torusId_torusV]
    have hp2_s3 : σ p2.1 p2.2 = s := by
      have hsnd := congrArg Prod.snd hp2_inv
      dsimp only at hsnd
      rw [hsnd]
      change (colWireBwd n es hb (torusV n es.length v c a b, s)).2 = s
      by_cases hs0 : s = 0
      · subst hs0; rw [colWireBwd_torus_0]
      by_cases hs1' : s = 1
      · subst hs1'; rw [colWireBwd_torus_1]
      have hs2' : s = 2 := Fin.ext (by
        have h0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
        have h1 : s.val ≠ 1 := fun h => hs1' (Fin.ext h)
        omega)
      subst hs2'; rw [colWireBwd_torus_2]
    have hs2 : s2.val < 3 := by
      by_contra hge
      have h3 : 3 ≤ s2.val := by omega
      have hp1_act : colIsLoop n es hb (p1.1, s1) = false := by
        have ht := torus_step_coord (hb := hb) v c a b s1 hs1
        have hp1_eq : p1 = colWire n es hb (torusV n es.length v c a b, s1) := rfl
        rw [hp1_eq, ht]; exact (colIsLoop_iff _).2 (Or.inl ⟨v, c, _, _, rfl, hs1⟩)
      have hact2 := sigma_actual_of_actual hfix p1.1 s1 hp1_act
      have htor1 : (torusId n es.length p1.1).isSome := by rw [hp1_id]; rfl
      have hdiff := torusId_wire_nonTorus (hb := hb) (p1.1, s2) hact2 h3 htor1
      exact hdiff (hp2_id.trans hp1_id.symm)
    have hp2_snd : p2.2 = s2 := by
      have ht1 := torus_step_coord (hb := hb) v c a b s1 hs1
      have ht2 : p2 = colWire n es hb ((colWire n es hb (torusV n es.length v c a b, s1)).1, s2) :=
        rfl
      rw [ht1] at ht2; dsimp only at ht2
      rw [torus_step_coord (hb := hb) _ _ _ _ s2 hs2] at ht2
      exact congrArg Prod.snd ht2
    rw [hp2_snd] at hp2_s3
    have hdisp :
        let da (t : Fin 6) : ℕ := if t = 0 then 1 else if t = 1 then 0 else 5
        let db (t : Fin 6) : ℕ := if t = 0 then 0 else if t = 1 then 1 else colQ es.length - 1
        (a.val + da s1 + da s2 + da s) % 6 = a.val ∧
        (b.val + db s1 + db s2 + db s) % colQ es.length = b.val := by
      intro da db
      have ht1 := torus_step_coord (hb := hb) v c a b s1 hs1
      have ht2 : p2 = colWire n es hb ((colWire n es hb (torusV n es.length v c a b, s1)).1, s2) :=
        rfl
      rw [ht1] at ht2; dsimp only at ht2
      rw [torus_step_coord (hb := hb) _ _ _ _ s2 hs2] at ht2
      have ht3 : colWire n es hb (p2.1, s) = (torusV n es.length v c a b, s) := by
        calc colWire n es hb (p2.1, s)
            = colWire n es hb (p2.1, σ p2.1 s2) := by rw [hp2_s3]
          _ = netStep (colWire n es hb) σ p2 := by simp [netStep, vertexPerm, hp2_snd]
          _ = (torusV n es.length v c a b, s) := hcube
      rw [ht2] at ht3; dsimp only at ht3
      rw [torus_step_coord (hb := hb) _ _ _ _ s hs] at ht3
      obtain ⟨-, -, haeq, hbeq⟩ := torusV_inj (congrArg Prod.fst ht3)
      replace haeq := congrArg Fin.val haeq
      replace hbeq := congrArg Fin.val hbeq
      dsimp only at haeq hbeq
      refine ⟨?_, ?_⟩
      · simpa [da, Nat.add_mod, Nat.mod_mod] using haeq
      · simpa [db, Nat.add_mod, Nat.mod_mod] using hbeq
    have hneq : s1 ≠ s ∧ s2 ≠ s ∧ s1 ≠ s2 :=
      holeFree_step_ne hQ6 b.isLt s s1 s2 hs hs1 hs2 hdisp.1 hdisp.2
    exact ⟨hs1, hs2, hneq.1, hneq.2.1, hneq.2.2, hp2_s3⟩
  obtain ⟨hs1_2, hs2_2, hne_2a, hne_2b, hne_2c, hs3_2⟩ := hstep3 2 (by decide)
  obtain ⟨hs1_0, hs2_0, hne_0a, hne_0b, hne_0c, hs3_0⟩ := hstep3 0 (by decide)
  obtain ⟨hs1_1, hs2_1, hne_1a, hne_1b, hne_1c, hs3_1⟩ := hstep3 1 (by decide)
  have h2_01 : σ (torusV n es.length v c a b) 2 = 1 ∨ σ (torusV n es.length v c a b) 2 = 0 := by
    by_cases h : σ (torusV n es.length v c a b) 2 = 1
    · exact Or.inl h
    · exact Or.inr (fin6_third _ 2 1 0 hs1_2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hne_2a h)
  rcases h2_01 with h21 | h20
  · left
    have h02 : σ (torusV n es.length v c a b) 0 = 2 := by
      have hne1 : σ (torusV n es.length v c a b) 0 ≠ 1 := fun h =>
        absurd ((σ _).injective (h.trans h21.symm)) (by decide)
      exact fin6_third _ 0 1 2 hs1_0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hne_0a hne1
    have h10 : σ (torusV n es.length v c a b) 1 = 0 := by
      have hne2 : σ (torusV n es.length v c a b) 1 ≠ 2 := fun h =>
        absurd ((σ _).injective (h.trans h02.symm)) (by decide)
      exact fin6_third _ 1 2 0 hs1_1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hne_1a hne2
    have hd_ab : isDown n es.length σ v c a b := by
      dsimp only [isDown]
      have h_s2 : σ (colWire n es hb (torusV n es.length v c a b, 1)).1 1 = 0 := by
        rw [h21] at hs2_2 hne_2b hne_2c
        exact fin6_third _ 2 1 0 hs2_2 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hne_2b hne_2c.symm
      have hp1 : colWire n es hb (torusV n es.length v c a b, 1) =
          (torusV n es.length v c a ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩, 1) :=
        colWireFwd_torus_1 (hb := hb) v c a b
      rw [hp1] at h_s2
      have h_s3 : σ (colWire n es hb (torusV n es.length v c a
          ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩, 0)).1 0 = 2 := by
        rw [h21, hp1] at hs3_2; dsimp only at hs3_2; rwa [h_s2] at hs3_2
      rw [show (colWire n es hb (torusV n es.length v c a
          ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩, 0)).1 =
          torusV n es.length v c ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
            ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ from
            congrArg Prod.fst (colWireFwd_torus_0 (hb := hb) ..)] at h_s3
      exact ⟨h21, h_s2, h_s3⟩
    have hd_ambm : isDown n es.length σ v c am bm := by
      dsimp only [isDown]
      have ha1 : (⟨(am.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a :=
        Fin.ext (by dsimp [am]; omega)
      have hb1 : (⟨(bm.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ : Fin (colQ es.length)) = b :=
        Fin.ext (colQ_add_sub_one b.isLt)
      rw [ha1, hb1]
      have h_s2 : σ (colWire n es hb (torusV n es.length v c a b, 2)).1 2 = 1 := by
        rw [h02] at hs2_0 hne_0b hne_0c
        exact fin6_third _ 0 2 1 hs2_0 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hne_0b hne_0c.symm
      have hp1 : colWire n es hb (torusV n es.length v c a b, 2) =
          (torusV n es.length v c am bm, 2) := colWireFwd_torus_2 (hb := hb) v c a b
      rw [hp1] at h_s2
      have h_s3 : σ (colWire n es hb (torusV n es.length v c am bm, 1)).1 1 = 0 := by
        rw [h02, hp1] at hs3_0; dsimp only at hs3_0; rwa [h_s2] at hs3_0
      have hp2 : (colWire n es hb (torusV n es.length v c am bm, 1)).1 =
          torusV n es.length v c am b := by
        rw [show (colWire n es hb (torusV n es.length v c am bm, 1)).1 =
            torusV n es.length v c am ⟨(bm.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ from
            congrArg Prod.fst (colWireFwd_torus_1 (hb := hb) ..), hb1]
      rw [hp2] at h_s3
      exact ⟨h_s2, h_s3, h02⟩
    have hd_abm : isDown n es.length σ v c a bm := by
      dsimp only [isDown]
      have hb1 : (⟨(bm.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ : Fin (colQ es.length)) = b :=
        Fin.ext (colQ_add_sub_one b.isLt)
      rw [hb1]
      have h_s2 : σ (colWire n es hb (torusV n es.length v c a b, 0)).1 0 = 2 := by
        rw [h10] at hs2_1 hne_1b hne_1c
        exact fin6_third _ 1 0 2 hs2_1 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hne_1b hne_1c.symm
      have hp1 : colWire n es hb (torusV n es.length v c a b, 0) =
          (torusV n es.length v c ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ b, 0) :=
        colWireFwd_torus_0 (hb := hb) v c a b
      rw [hp1] at h_s2
      have h_s3 : σ (colWire n es hb (torusV n es.length v c
          ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ b, 2)).1 2 = 1 := by
        rw [h10, hp1] at hs3_1; dsimp only at hs3_1; rwa [h_s2] at hs3_1
      have hp2 : (colWire n es hb (torusV n es.length v c
          ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ b, 2)).1 =
          torusV n es.length v c a bm := by
        change (colWireFwd n es hb _).1 = _
        rw [colWireFwd_torus_2]; dsimp only; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hp2] at h_s3
      exact ⟨h_s3, h10, h_s2⟩
    exact ⟨h21, h02, h10, hd_ab, hd_ambm, hd_abm⟩
  · right
    have h01 : σ (torusV n es.length v c a b) 0 = 1 := by
      by_contra h
      have h02 : σ (torusV n es.length v c a b) 0 = 2 :=
        fin6_third _ 0 1 2 hs1_0 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hne_0a h
      have h1ne0 : σ (torusV n es.length v c a b) 1 ≠ 0 := fun h' =>
        absurd ((σ _).injective (h'.trans h20.symm)) (by decide)
      have h1ne2 : σ (torusV n es.length v c a b) 1 ≠ 2 := fun h' =>
        absurd ((σ _).injective (h'.trans h02.symm)) (by decide)
      exact hne_1a (fin6_third _ 0 2 1 hs1_1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h1ne0 h1ne2)
    have h12 : σ (torusV n es.length v c a b) 1 = 2 := by
      have hne0 : σ (torusV n es.length v c a b) 1 ≠ 0 := fun h' =>
        absurd ((σ _).injective (h'.trans h20.symm)) (by decide)
      exact fin6_third _ 1 0 2 hs1_1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hne_1a hne0
    have hu_ab : isUp n es.length σ v c a b := by
      dsimp only [isUp]
      have h_s2 : σ (colWire n es hb (torusV n es.length v c a b, 0)).1 0 = 1 := by
        rw [h20] at hs2_2 hne_2b hne_2c
        exact fin6_third _ 2 0 1 hs2_2 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hne_2b hne_2c.symm
      have hp1 : colWire n es hb (torusV n es.length v c a b, 0) =
          (torusV n es.length v c ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ b, 0) :=
        colWireFwd_torus_0 (hb := hb) v c a b
      rw [hp1] at h_s2
      have h_s3 : σ (colWire n es hb (torusV n es.length v c
          ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ b, 1)).1 1 = 2 := by
        rw [h20, hp1] at hs3_2; dsimp only at hs3_2; rwa [h_s2] at hs3_2
      rw [show (colWire n es hb (torusV n es.length v c
          ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ b, 1)).1 =
          torusV n es.length v c ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
            ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ from
            congrArg Prod.fst (colWireFwd_torus_1 (hb := hb) ..)] at h_s3
      exact ⟨h20, h_s2, h_s3⟩
    have hu_amb : isUp n es.length σ v c am b := by
      dsimp only [isUp]
      have ha1 : (⟨(am.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a :=
        Fin.ext (by dsimp [am]; omega)
      rw [ha1]
      have h_s2 : σ (colWire n es hb (torusV n es.length v c a b, 1)).1 1 = 2 := by
        rw [h01] at hs2_0 hne_0b hne_0c
        exact fin6_third _ 0 1 2 hs2_0 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hne_0b hne_0c.symm
      have hp1 : colWire n es hb (torusV n es.length v c a b, 1) =
          (torusV n es.length v c a ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩, 1) :=
        colWireFwd_torus_1 (hb := hb) v c a b
      rw [hp1] at h_s2
      have h_s3 : σ (colWire n es hb (torusV n es.length v c a
          ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩, 2)).1 2 = 0 := by
        rw [h01, hp1] at hs3_0; dsimp only at hs3_0; rwa [h_s2] at hs3_0
      have hp2 : (colWire n es hb (torusV n es.length v c a
          ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩, 2)).1 =
          torusV n es.length v c am b := by
        change (colWireFwd n es hb _).1 = _
        rw [colWireFwd_torus_2]; dsimp only; congr 1; exact Fin.ext (colQ_sub_add_one b.isLt)
      rw [hp2] at h_s3
      exact ⟨h_s3, h01, h_s2⟩
    have hu_ambm : isUp n es.length σ v c am bm := by
      dsimp only [isUp]
      have ha1 : (⟨(am.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a :=
        Fin.ext (by dsimp [am]; omega)
      have hb1 : (⟨(bm.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ : Fin (colQ es.length)) = b :=
        Fin.ext (colQ_add_sub_one b.isLt)
      rw [ha1, hb1]
      have h_s2 : σ (colWire n es hb (torusV n es.length v c a b, 2)).1 2 = 0 := by
        rw [h12] at hs2_1 hne_1b hne_1c
        exact fin6_third _ 1 2 0 hs2_1 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hne_1b hne_1c.symm
      have hp1 : colWire n es hb (torusV n es.length v c a b, 2) =
          (torusV n es.length v c am bm, 2) := colWireFwd_torus_2 (hb := hb) v c a b
      rw [hp1] at h_s2
      have h_s3 : σ (colWire n es hb (torusV n es.length v c am bm, 0)).1 0 = 1 := by
        rw [h12, hp1] at hs3_1; dsimp only at hs3_1; rwa [h_s2] at hs3_1
      have hp2 : (colWire n es hb (torusV n es.length v c am bm, 0)).1 =
          torusV n es.length v c a bm := by
        change (colWireFwd n es hb _).1 = _
        rw [colWireFwd_torus_0, ha1]
      rw [hp2] at h_s3
      exact ⟨h_s2, h_s3, h12⟩
    exact ⟨h20, h01, h12, hu_ab, hu_amb, hu_ambm⟩

private theorem isDownV_step_b {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    {σ : Fin (colV n es.length) → Equiv.Perm (Fin 6)}
    (hfix : ∀ p, colIsLoop n es hb p = true → σ p.1 p.2 = p.2)
    (htri : ∀ p, colIsLoop n es hb p = false →
      netStep (colWire n es hb) σ
        (netStep (colWire n es hb) σ (netStep (colWire n es hb) σ p)) = p)
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length))
    (hhf1 : isHoleFree es.length a.val b.val)
    (hhf2 : isHoleFree es.length a.val ((b.val + 1) % colQ es.length)) :
    let b1 : Fin (colQ es.length) :=
      ⟨(b.val + 1) % colQ es.length, Nat.mod_lt _ (by unfold colQ; omega)⟩
    σ (torusV n es.length v c a b) 2 = 1 ↔ σ (torusV n es.length v c a b1) 2 = 1 := by
  intro b1
  have hQ : 0 < colQ es.length := by unfold colQ; omega
  have h1 := holeFree_cycle hfix htri v c a b hhf1
  have h2 := holeFree_cycle hfix htri v c a b1 hhf2
  constructor
  · intro hd
    rcases h1 with ⟨_, _, _, hd_ab, _, _⟩ | ⟨h20, _⟩
    · have h10 : σ (torusV n es.length v c a b1) 1 = 0 := hd_ab.2.1
      rcases h2 with ⟨hd2, _⟩ | ⟨_, _, h12, _⟩
      · exact hd2
      · rw [h10] at h12; exact absurd h12 (by decide)
    · rw [hd] at h20; exact absurd h20 (by decide)
  · intro hd2
    rcases h2 with ⟨_, _, _, _, _, hd_abm⟩ | ⟨h20, _⟩
    · have hbm : (⟨(b1.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩ :
          Fin (colQ es.length)) = b := Fin.ext (colQ_sub_add_one b.isLt)
      have h := hd_abm.1; rwa [hbm] at h
    · rw [hd2] at h20; exact absurd h20 (by decide)

private theorem isDownV_step_a {n : ℕ} {es : List (ℕ × ℕ)}
    {hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2}
    {σ : Fin (colV n es.length) → Equiv.Perm (Fin 6)}
    (hfix : ∀ p, colIsLoop n es hb p = true → σ p.1 p.2 = p.2)
    (htri : ∀ p, colIsLoop n es hb p = false →
      netStep (colWire n es hb) σ
        (netStep (colWire n es hb) σ (netStep (colWire n es hb) σ p)) = p)
    (v : Fin n) (c : Fin 3) (a : Fin 6) (b : Fin (colQ es.length))
    (hhf1 : isHoleFree es.length a.val b.val)
    (hhf2 : isHoleFree es.length ((a.val + 1) % 6) b.val) :
    let a1 : Fin 6 := ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
    σ (torusV n es.length v c a b) 2 = 1 ↔ σ (torusV n es.length v c a1 b) 2 = 1 := by
  intro a1
  have hQ : 0 < colQ es.length := by unfold colQ; omega
  have h1 := holeFree_cycle hfix htri v c a b hhf1
  have h2 := holeFree_cycle hfix htri v c a1 b hhf2
  constructor
  · intro hd
    rcases h1 with ⟨_, _, _, _, _, hd_abm⟩ | ⟨h20, _⟩
    · have hbm1 : (⟨((b.val + colQ es.length - 1) % colQ es.length + 1) % colQ es.length,
          Nat.mod_lt _ hQ⟩ : Fin (colQ es.length)) = b := Fin.ext (colQ_add_sub_one b.isLt)
      have h02 : σ (torusV n es.length v c a1 b) 0 = 2 := by
        have h := hd_abm.2.2; rwa [hbm1] at h
      rcases h2 with ⟨hd2, _⟩ | ⟨_, h01, _⟩
      · exact hd2
      · rw [h02] at h01; exact absurd h01 (by decide)
    · rw [hd] at h20; exact absurd h20 (by decide)
  · intro hd2
    rcases h1 with ⟨hd, _⟩ | ⟨_, _, _, hu_ab, _, _⟩
    · exact hd
    · have h01 : σ (torusV n es.length v c a1 b) 0 = 1 := hu_ab.2.1
      rcases h2 with ⟨_, h02, _⟩ | ⟨h20, _⟩
      · rw [h01] at h02; exact absurd h02 (by decide)
      · rw [hd2] at h20; exact absurd h20 (by decide)

theorem colorable_of_triPartition {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2)
    (σ : Fin (colV n es.length) → Equiv.Perm (Fin 6))
    (hfix : ∀ p, colIsLoop n es hb p = true → σ p.1 p.2 = p.2)
    (htri : ∀ p, colIsLoop n es hb p = false →
      netStep (colWire n es hb) σ
        (netStep (colWire n es hb) σ (netStep (colWire n es hb) σ p)) = p) :
    (edgeGraph n es).Colorable 3 := by
  let f := netStep (colWire n es hb) σ
  let b0 : Fin (colQ es.length) := ⟨0, by unfold colQ; omega⟩
  let b3e2 : Fin (colQ es.length) := ⟨3 * es.length + 2, by unfold colQ; omega⟩
  let flag (v : Fin n) (c : Fin 3) : Prop := σ (torusV n es.length v c 2 b0) 2 = 1
  have hcol2 : ∀ (v : Fin n) (c : Fin 3) (b : Fin (colQ es.length)),
      σ (torusV n es.length v c 2 b) 2 = 1 ↔ flag v c := by
    intro v c b
    rcases b with ⟨k, hk⟩
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      have hstep := isDownV_step_b hfix htri v c 2 ⟨k, by omega⟩
        (isHoleFree_col2 es.length k) (isHoleFree_col2 es.length _)
      have hmk : (⟨(k + 1) % colQ es.length, Nat.mod_lt _ (by unfold colQ; omega)⟩ :
          Fin (colQ es.length)) = ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hmk] at hstep
      exact hstep.symm.trans (ih (by omega))
  have hrow : ∀ (v : Fin n) (c : Fin 3) (a : Fin 6),
      σ (torusV n es.length v c a b3e2) 2 = 1 ↔ flag v c := by
    intro v c a
    have h2 : σ (torusV n es.length v c 2 b3e2) 2 = 1 ↔ flag v c := hcol2 v c b3e2
    have h23 := isDownV_step_a hfix htri v c 2 b3e2
      (isHoleFree_row3e2 es.length 2) (isHoleFree_row3e2 es.length 3)
    have h34 := isDownV_step_a hfix htri v c 3 b3e2
      (isHoleFree_row3e2 es.length 3) (isHoleFree_row3e2 es.length 4)
    have h45 := isDownV_step_a hfix htri v c 4 b3e2
      (isHoleFree_row3e2 es.length 4) (isHoleFree_row3e2 es.length 5)
    have h50 := isDownV_step_a hfix htri v c 5 b3e2
      (isHoleFree_row3e2 es.length 5) (isHoleFree_row3e2 es.length 0)
    have h01 := isDownV_step_a hfix htri v c 0 b3e2
      (isHoleFree_row3e2 es.length 0) (isHoleFree_row3e2 es.length 1)
    fin_cases a
    · exact h50.symm.trans (h45.symm.trans (h34.symm.trans (h23.symm.trans h2)))
    · exact h01.symm.trans (h50.symm.trans (h45.symm.trans (h34.symm.trans (h23.symm.trans h2))))
    · exact h2
    · exact h23.symm.trans h2
    · exact h34.symm.trans (h23.symm.trans h2)
    · exact h45.symm.trans (h34.symm.trans (h23.symm.trans h2))
  have hcol5 : ∀ (v : Fin n) (c : Fin 3) (b : Fin (colQ es.length)),
      σ (torusV n es.length v c 5 b) 2 = 1 ↔ flag v c := by
    intro v c b
    have hsame : ∀ k (hk : k < colQ es.length),
        σ (torusV n es.length v c 5 ⟨k, hk⟩) 2 = 1 ↔ σ (torusV n es.length v c 5 b0) 2 = 1 := by
      intro k hk
      induction k with
      | zero => exact Iff.rfl
      | succ k ih =>
        have hstep := isDownV_step_b hfix htri v c 5 ⟨k, by omega⟩
          (isHoleFree_col5 es.length k) (isHoleFree_col5 es.length _)
        have hmk : (⟨(k + 1) % colQ es.length, Nat.mod_lt _ (by unfold colQ; omega)⟩ :
            Fin (colQ es.length)) = ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
        rw [hmk] at hstep
        exact hstep.symm.trans (ih (by omega))
    exact (hsame b.val b.isLt).trans ((hsame b3e2.val b3e2.isLt).symm.trans (hrow v c 5))
  have hg3_ok : ∀ v : Fin n, flag v 0 ∨ flag v 1 ∨ flag v 2 := by
    intro v
    by_contra hnone
    push Not at hnone
    obtain ⟨hf0, hf1, hf2⟩ := hnone
    have hQ : 0 < colQ es.length := by unfold colQ; omega
    have hup0 : σ (g3V n es.length v 1 0) 1 = 2 := by
      have h5 := holeFree_cycle hfix htri v 0 5 ⟨3 * es.length, by unfold colQ; omega⟩
        (isHoleFree_col5 es.length _)
      have hnf : ¬ σ (torusV n es.length v 0 5 ⟨3 * es.length, by unfold colQ; omega⟩) 2 = 1 := by
        rw [hcol5]; exact hf0
      rcases h5 with ⟨h, _⟩ | ⟨_, _, _, hu, _, _⟩
      · exact absurd h hnf
      · have h := hu.2.2
        have hb1 : (⟨(3 * es.length + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ :
            Fin (colQ es.length)) = ⟨3 * es.length + 1, by unfold colQ; omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by unfold colQ; omega))
        rw [hb1] at h; exact h
    have hup1 : σ (g3V n es.length v 1 1) 1 = 2 := by
      have h5 := holeFree_cycle hfix htri v 1 5 ⟨3 * es.length, by unfold colQ; omega⟩
        (isHoleFree_col5 es.length _)
      have hnf : ¬ σ (torusV n es.length v 1 5 ⟨3 * es.length, by unfold colQ; omega⟩) 2 = 1 := by
        rw [hcol5]; exact hf1
      rcases h5 with ⟨h, _⟩ | ⟨_, _, _, hu, _, _⟩
      · exact absurd h hnf
      · have h := hu.2.2
        have hb1 : (⟨(3 * es.length + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ :
            Fin (colQ es.length)) = ⟨3 * es.length + 1, by unfold colQ; omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by unfold colQ; omega))
        rw [hb1] at h; exact h
    have hup2 : σ (g3V n es.length v 2 2) 0 = 1 := by
      have hr := holeFree_cycle hfix htri v 2 1 b3e2 (isHoleFree_row3e2 es.length 1)
      have hnf : ¬ σ (torusV n es.length v 2 1 b3e2) 2 = 1 := by rw [hrow]; exact hf2
      rcases hr with ⟨h, _⟩ | ⟨_, _, _, _, _, hu⟩
      · exact absurd h hnf
      · have h := hu.2.1
        have hbm : (⟨(b3e2.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩ :
            Fin (colQ es.length)) = ⟨3 * es.length + 1, by unfold colQ; omega⟩ := by
          apply Fin.ext
          change (3 * es.length + 2 + colQ es.length - 1) % colQ es.length = 3 * es.length + 1
          have hQ' : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
          rw [show 3 * es.length + 2 + colQ es.length - 1 =
              (3 * es.length + 1) + colQ es.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have ham1 : (⟨((1 : Fin 6).val + 5) % 6 + 1, by decide⟩ : Fin 6) =
            (⟨((1 : Fin 6).val + 5) % 6 + 1, by decide⟩ : Fin 6) := rfl
        have hveq : torusV n es.length v 2
            ⟨((⟨((1 : Fin 6).val + 5) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6).val + 1) % 6,
              Nat.mod_lt _ (by decide)⟩
            ⟨(b3e2.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩ =
            g3V n es.length v 2 2 := by
          rw [hbm]; rfl
        rwa [hveq] at h
    have hforce : ∀ (idx : Fin 4), (idx = 0 ∨ idx = 1) →
        f (f (g3V n es.length v 0 idx, 4)) = (g3V n es.length v 2 2, 5) := by
      intro idx hidx01
      have hact0 : colIsLoop n es hb (g3V n es.length v 0 idx, 4) = false := by
        apply (colIsLoop_iff _).2; right; left
        refine ⟨v, (0, idx, 4), ?_, rfl⟩
        rcases hidx01 with rfl | rfl <;> decide
      have hcube : f (f (f (g3V n es.length v 0 idx, 4))) = (g3V n es.length v 0 idx, 4) :=
        htri _ hact0
      have hp2_vert : (f (f (g3V n es.length v 0 idx, 4))).1 = g3V n es.length v 2 2 := by
        have hinv : ((f (f (g3V n es.length v 0 idx, 4))).1,
            σ (f (f (g3V n es.length v 0 idx, 4))).1
              (f (f (g3V n es.length v 0 idx, 4))).2) =
            (colWire n es hb).symm (g3V n es.length v 0 idx, 4) :=
          (Equiv.eq_symm_apply _).2 hcube
        have hfst := congrArg Prod.fst hinv
        rw [hfst]
        change (colWireBwd n es hb (g3V n es.length v 0 idx, 4)).1 = g3V n es.length v 2 2
        rw [colWireBwd_g3V _ _ _ _ (Or.inr (by decide))]
        rcases hidx01 with rfl | rfl <;> rfl
      generalize hs1_eq : σ (g3V n es.length v 0 idx) 4 = s1
      have hf1 : f (g3V n es.length v 0 idx, 4) =
          colWire n es hb (g3V n es.length v 0 idx, s1) := by
        simp [f, netStep, vertexPerm, hs1_eq]
      fin_cases s1 <;> dsimp only at hs1_eq hf1
      · exfalso
        have hlt : idx.val < 3 := by rcases hidx01 with rfl | rfl <;> decide
        have hne2 : idx.val ≠ 2 := by rcases hidx01 with rfl | rfl <;> decide
        have hg0 : g3V n es.length v 0 idx =
            torusV n es.length v ⟨idx.val, hlt⟩ 0 ⟨3 * es.length, by unfold colQ; omega⟩ := by
          simp [g3V, hlt]
        have hp1 : f (g3V n es.length v 0 idx, 4) =
            (torusV n es.length v ⟨idx.val, hlt⟩ 1
              ⟨3 * es.length, by unfold colQ; omega⟩, 0) := by
          rw [hf1, hg0]; exact colWireFwd_torus_0 (hb := hb) ..
        have hhf : isHoleFree es.length 1 (3 * es.length) := by
          simp [isHoleFree, isG3Hole, isG2Hole]
        have hs2lt := sigma_lt3_of_holeFree hfix v ⟨idx.val, hlt⟩ 1
          ⟨3 * es.length, by unfold colQ; omega⟩ hhf 0 (by decide)
        have hid2 : torusId n es.length (f (f (g3V n es.length v 0 idx, 4))).1 =
            some (v, ⟨idx.val, hlt⟩) := by
          rw [hp1]
          change torusId n es.length (colWire n es hb
            (torusV n es.length v ⟨idx.val, hlt⟩ 1 ⟨3 * es.length, _⟩, _)).1 = _
          rw [torus_step_coord (hb := hb) _ _ _ _ _ hs2lt, torusId_torusV]
        rw [hp2_vert, torusId_g3V] at hid2
        simp only [show (2 : Fin 4).val < 3 by decide, ↓reduceDIte, Option.some.injEq,
          Prod.mk.injEq, Fin.ext_iff] at hid2
        exact hne2 hid2.2.symm
      · exfalso
        have hlt : idx.val < 3 := by rcases hidx01 with rfl | rfl <;> decide
        have hg0 : g3V n es.length v 0 idx =
            torusV n es.length v ⟨idx.val, hlt⟩ 0 ⟨3 * es.length, by unfold colQ; omega⟩ := by
          simp [g3V, hlt]
        have hg1 : g3V n es.length v 1 idx =
            torusV n es.length v ⟨idx.val, hlt⟩ 0
              ⟨3 * es.length + 1, by unfold colQ; omega⟩ := by
          simp [g3V, hlt]
        have hp1 : f (g3V n es.length v 0 idx, 4) = (g3V n es.length v 1 idx, 1) := by
          rw [hf1, hg0, hg1]
          change colWireFwd n es hb (torusV n es.length v ⟨idx.val, hlt⟩ 0
            ⟨3 * es.length, by unfold colQ; omega⟩, 1) = _
          rw [colWireFwd_torus_1]; congr 1; congr 1
          apply Fin.ext
          change (3 * es.length + 1) % colQ es.length = 3 * es.length + 1
          exact Nat.mod_eq_of_lt (by unfold colQ; omega)
        have hsig1 : σ (g3V n es.length v 1 idx) 1 = 2 := by
          rcases hidx01 with rfl | rfl
          · exact hup0
          · exact hup1
        have hp2 : f (f (g3V n es.length v 0 idx, 4)) =
            (torusV n es.length v ⟨idx.val, hlt⟩ 5 ⟨3 * es.length, by unfold colQ; omega⟩, 2) := by
          rw [hp1]
          simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hsig1, colWire]
          rw [hg1]
          rw [colWireFwd_torus_2]; congr 1; congr 1
          apply Fin.ext
          change (3 * es.length + 1 + colQ es.length - 1) % colQ es.length = 3 * es.length
          have hQ' : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
          rw [show 3 * es.length + 1 + colQ es.length - 1 = 3 * es.length + colQ es.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hp2] at hp2_vert
        have hveq : g3V n es.length v 2 2 =
            torusV n es.length v 2 1 ⟨3 * es.length + 1, by unfold colQ; omega⟩ := rfl
        rw [hveq] at hp2_vert
        have ha : (5 : Fin 6) = 1 := (torusV_inj hp2_vert).2.2.1
        exact absurd ha (by decide)
      · exfalso
        have hlt : idx.val < 3 := by rcases hidx01 with rfl | rfl <;> decide
        have hne2 : idx.val ≠ 2 := by rcases hidx01 with rfl | rfl <;> decide
        have hg0 : g3V n es.length v 0 idx =
            torusV n es.length v ⟨idx.val, hlt⟩ 0 ⟨3 * es.length, by unfold colQ; omega⟩ := by
          simp [g3V, hlt]
        let bm : Fin (colQ es.length) :=
          ⟨(3 * es.length + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩
        have hp1 : f (g3V n es.length v 0 idx, 4) =
            (torusV n es.length v ⟨idx.val, hlt⟩ 5 bm, 2) := by
          rw [hf1, hg0]; exact colWireFwd_torus_2 (hb := hb) ..
        have hs2lt := sigma_lt3_of_holeFree hfix v ⟨idx.val, hlt⟩ 5 bm
          (isHoleFree_col5 es.length _) 2 (by decide)
        have hid2 : torusId n es.length (f (f (g3V n es.length v 0 idx, 4))).1 =
            some (v, ⟨idx.val, hlt⟩) := by
          rw [hp1]
          change torusId n es.length (colWire n es hb
            (torusV n es.length v ⟨idx.val, hlt⟩ 5 bm, _)).1 = _
          rw [torus_step_coord (hb := hb) _ _ _ _ _ hs2lt, torusId_torusV]
        rw [hp2_vert, torusId_g3V] at hid2
        simp only [show (2 : Fin 4).val < 3 by decide, ↓reduceDIte, Option.some.injEq,
          Prod.mk.injEq, Fin.ext_iff] at hid2
        exact hne2 hid2.2.symm
      · exfalso
        have hp1 : f (g3V n es.length v 0 idx, 4) =
            (g3V n es.length v 1 2, if idx = 0 then 3 else 4) := by
          rw [hf1]; change colWireFwd n es hb (g3V n es.length v 0 idx, 3) = _
          rw [colWireFwd_g3V _ _ _ _ (Or.inr (by decide))]
          rcases hidx01 with rfl | rfl <;> rfl
        generalize hs2_eq : σ (g3V n es.length v 1 2) (if idx = 0 then 3 else 4) = s2
        have hf2 : f (f (g3V n es.length v 0 idx, 4)) =
            colWire n es hb (g3V n es.length v 1 2, s2) := by
          rw [hp1]; simp [f, netStep, vertexPerm, hs2_eq]
        fin_cases s2 <;> dsimp only at hs2_eq hf2
        · have hp2 : f (f (g3V n es.length v 0 idx, 4)) = (g3V n es.length v 2 2, 0) := by
            rw [hf2]
            change colWireFwd n es hb (torusV n es.length v 2 0
              ⟨3 * es.length + 1, by unfold colQ; omega⟩, 0) = _
            exact colWireFwd_torus_0 ..
          rw [hp2] at hcube
          simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hup2,
            colWire] at hcube
          have hsnd := congrArg Prod.snd hcube
          change (colWireFwd n es hb (torusV n es.length v 2 1
            ⟨3 * es.length + 1, by unfold colQ; omega⟩, 1)).2 = 4 at hsnd
          rw [colWireFwd_torus_1] at hsnd; simp at hsnd
        · rw [hf2] at hp2_vert
          change (colWireFwd n es hb (torusV n es.length v 2 0
            ⟨3 * es.length + 1, by unfold colQ; omega⟩, 1)).1 =
            torusV n es.length v 2 1 ⟨3 * es.length + 1, by unfold colQ; omega⟩ at hp2_vert
          rw [colWireFwd_torus_1] at hp2_vert
          have ha : (0 : Fin 6) = 1 := (torusV_inj hp2_vert).2.2.1
          exact absurd ha (by decide)
        · rw [hf2] at hp2_vert
          change (colWireFwd n es hb (torusV n es.length v 2 0
            ⟨3 * es.length + 1, by unfold colQ; omega⟩, 2)).1 =
            torusV n es.length v 2 1 ⟨3 * es.length + 1, by unfold colQ; omega⟩ at hp2_vert
          rw [colWireFwd_torus_2] at hp2_vert
          have ha : (⟨(0 + 5) % 6, by decide⟩ : Fin 6) = 1 := (torusV_inj hp2_vert).2.2.1
          exact absurd ha (by decide)
        · rw [hf2] at hp2_vert
          change (colWireFwd n es hb (g3V n es.length v 1 2, 3)).1 = _ at hp2_vert
          rw [colWireFwd_g3V _ _ _ _ (Or.inr (by decide))] at hp2_vert
          dsimp only at hp2_vert
          exact absurd (g3V_inj hp2_vert).2.2 (by decide)
        · rw [hf2] at hp2_vert
          change (colWireFwd n es hb (g3V n es.length v 1 2, 4)).1 = _ at hp2_vert
          rw [colWireFwd_g3V _ _ _ _ (Or.inr (by decide))] at hp2_vert
          dsimp only at hp2_vert
          exact absurd (g3V_inj hp2_vert).2.2 (by decide)
        · rw [hf2] at hp2_vert
          change (colWireFwd n es hb (g3V n es.length v 1 2, 5)).1 = _ at hp2_vert
          rw [colWireFwd_g3V _ _ _ _ (Or.inr (by decide))] at hp2_vert
          dsimp only at hp2_vert
          exact absurd (g3V_inj hp2_vert).2.2 (by decide)
      · have hp1 : f (g3V n es.length v 0 idx, 4) =
            (g3V n es.length v 1 3, if idx = 0 then 0 else 1) := by
          rw [hf1]; change colWireFwd n es hb (g3V n es.length v 0 idx, 4) = _
          rw [colWireFwd_g3V _ _ _ _ (Or.inr (by decide))]
          rcases hidx01 with rfl | rfl <;> rfl
        generalize hs2_eq : σ (g3V n es.length v 1 3) (if idx = 0 then 0 else 1) = s2
        have hf2 : f (f (g3V n es.length v 0 idx, 4)) =
            colWire n es hb (g3V n es.length v 1 3, s2) := by
          rw [hp1]; simp [f, netStep, vertexPerm, hs2_eq]
        rw [hf2] at hp2_vert ⊢
        change colWireFwd n es hb (g3V n es.length v 1 3, s2) = (g3V n es.length v 2 2, 5)
        change (colWireFwd n es hb (g3V n es.length v 1 3, s2)).1 =
          g3V n es.length v 2 2 at hp2_vert
        rw [colWireFwd_g3V _ _ _ _ (Or.inl rfl)] at hp2_vert ⊢
        dsimp only at hp2_vert ⊢
        fin_cases s2 <;> dsimp only at hp2_vert ⊢
        · exfalso; exact absurd (g3V_inj hp2_vert).2.2 (by decide)
        · exfalso; exact absurd (g3V_inj hp2_vert).2.2 (by decide)
        · rfl
        · exfalso; exact absurd (g3V_inj hp2_vert).2.2 (by decide)
        · exfalso; exact absurd (g3V_inj hp2_vert).2.2 (by decide)
        · exfalso; exact absurd (g3V_inj hp2_vert).2.2 (by decide)
      · exfalso
        have hact' := sigma_actual_of_actual hfix _ _ hact0
        rw [hs1_eq] at hact'
        have hloop : colIsLoop n es hb (g3V n es.length v 0 idx, 5) = true := by
          rw [colIsLoop, decide_eq_true_eq]
          rw [colWireFwd_g3V _ _ _ _ (Or.inr (by decide))]
          rcases hidx01 with rfl | rfl <;> rfl
        change colIsLoop n es hb (g3V n es.length v 0 idx, 5) = false at hact'
        rw [hloop] at hact'; exact absurd hact' (by decide)
    have heq := (hforce 0 (Or.inl rfl)).trans (hforce 1 (Or.inr rfl)).symm
    have h01 := f.injective (f.injective heq)
    have h01' : g3V n es.length v 0 0 = g3V n es.length v 0 1 := congrArg Prod.fst h01
    exact absurd (g3V_inj h01').2.2 (by decide)
  have hg2_ok : ∀ (j : Fin es.length) (c : Fin 3),
      let edge := es[j.val]'j.isLt
      have hedge := hb edge (List.getElem_mem j.isLt)
      ¬ (flag ⟨edge.1, hedge.1⟩ c ∧ flag ⟨edge.2, hedge.2.1⟩ c) := by
    intro j c edge hedge ⟨hfu, hfv⟩
    let u : Fin n := ⟨edge.1, hedge.1⟩
    let v : Fin n := ⟨edge.2, hedge.2.1⟩
    let b0j : Fin (colQ es.length) := ⟨3 * j.val, by unfold colQ; omega⟩
    let b1j : Fin (colQ es.length) := ⟨3 * j.val + 1, by unfold colQ; omega⟩
    have hQ : 0 < colQ es.length := by unfold colQ; omega
    have hne : u ≠ v := fun h => hedge.2.2 (congrArg Fin.val h)
    have hd_u : σ (torusV n es.length u c 3 b0j) 2 = 1 := by
      have h23 := isDownV_step_a hfix htri u c 2 b1j (isHoleFree_col2 es.length _)
        (isHoleFree_col3_mod1 es.length j.val)
      have h3 : σ (torusV n es.length u c 3 b1j) 2 = 1 := h23.1 ((hcol2 u c b1j).2 hfu)
      have hc3 := holeFree_cycle hfix htri u c 3 b1j (isHoleFree_col3_mod1 es.length j.val)
      rcases hc3 with ⟨_, _, _, _, _, hd_abm⟩ | ⟨h20, _⟩
      · have hbm : (⟨(b1j.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩ :
            Fin (colQ es.length)) = b0j := by
          apply Fin.ext
          change (3 * j.val + 1 + colQ es.length - 1) % colQ es.length = 3 * j.val
          have hQ' : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
          rw [show 3 * j.val + 1 + colQ es.length - 1 = 3 * j.val + colQ es.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h := hd_abm.1; rwa [hbm] at h
      · rw [h3] at h20; exact absurd h20 (by decide)
    have hd_v : σ (torusV n es.length v c 4 b1j) 1 = 0 := by
      have h5 := holeFree_cycle hfix htri v c 5 b1j (isHoleFree_col5 es.length _)
      have h5d : σ (torusV n es.length v c 5 b1j) 2 = 1 := (hcol5 v c b1j).2 hfv
      rcases h5 with ⟨_, _, _, _, hd_ambm, _⟩ | ⟨h20, _⟩
      · have h := hd_ambm.2.1
        have hbm : (⟨(b1j.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩ :
            Fin (colQ es.length)) = b0j := by
          apply Fin.ext
          change (3 * j.val + 1 + colQ es.length - 1) % colQ es.length = 3 * j.val
          have hQ' : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
          rw [show 3 * j.val + 1 + colQ es.length - 1 = 3 * j.val + colQ es.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hbm1 : (⟨(b0j.val + 1) % colQ es.length, Nat.mod_lt _ hQ⟩ :
            Fin (colQ es.length)) = b1j := Fin.ext (by
              have hQ' : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
              exact Nat.mod_eq_of_lt (by dsimp only [b0j]; omega))
        rw [hbm, hbm1] at h; exact h
      · rw [h5d] at h20; exact absurd h20 (by decide)
    obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := colWireFwd_g2 (hb := hb) j c
    obtain ⟨hb1, _, _, _, _, _⟩ := colWireBwd_g2 (hb := hb) j c
    have hact0 : colIsLoop n es hb (torusV n es.length v c 4 b0j, 3) = false :=
      (colIsLoop_iff _).2 (Or.inr (Or.inr ⟨j, c, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩))
    have hcube : f (f (f (torusV n es.length v c 4 b0j, 3))) =
        (torusV n es.length v c 4 b0j, 3) := htri _ hact0
    have hp2_vert : (f (f (torusV n es.length v c 4 b0j, 3))).1 =
        torusV n es.length u c 3 b0j := by
      have hinv := (Equiv.eq_symm_apply (colWire n es hb)).2 hcube
      have hfst : (f (f (torusV n es.length v c 4 b0j, 3))).1 =
          ((colWire n es hb).symm (torusV n es.length v c 4 b0j, 3)).1 := by
        simpa [vertexPerm] using congrArg Prod.fst hinv
      rw [hfst]; exact congrArg Prod.fst hb1
    generalize hs1_eq : σ (torusV n es.length v c 4 b0j) 3 = s1
    have hf1_eq : f (torusV n es.length v c 4 b0j, 3) =
        colWire n es hb (torusV n es.length v c 4 b0j, s1) := by
      simp [f, netStep, vertexPerm, hs1_eq]
    fin_cases s1 <;> dsimp only at hs1_eq hf1_eq
    · have hp1 : f (torusV n es.length v c 4 b0j, 3) = (torusV n es.length v c 5 b0j, 0) := by
        rw [hf1_eq]; exact colWireFwd_torus_0 (hb := hb) ..
      have hs2lt := sigma_lt3_of_holeFree hfix v c 5 b0j
        (isHoleFree_col5 es.length _) 0 (by decide)
      have hid2 : torusId n es.length (f (f (torusV n es.length v c 4 b0j, 3))).1 =
          some (v, c) := by
        rw [hp1]
        change torusId n es.length (colWire n es hb (torusV n es.length v c 5 b0j, _)).1 = _
        rw [torus_step_coord (hb := hb) _ _ _ _ _ hs2lt, torusId_torusV]
      rw [hp2_vert, torusId_torusV] at hid2
      exact hne (Prod.mk.inj (Option.some.inj hid2)).1
    · have hp1 : f (torusV n es.length v c 4 b0j, 3) = (torusV n es.length v c 4 b1j, 1) := by
        rw [hf1_eq]; change colWireFwd n es hb (torusV n es.length v c 4 b0j, 1) = _
        rw [colWireFwd_torus_1]; congr 1; congr 1
        exact Fin.ext (by
          have hQ' : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
          exact Nat.mod_eq_of_lt (by dsimp only [b0j]; omega))
      rw [hp1] at hp2_vert
      simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hd_v,
        colWire] at hp2_vert
      rw [colWireFwd_torus_0] at hp2_vert
      exact hne (torusV_inj hp2_vert).1.symm
    · let bmj : Fin (colQ es.length) :=
        ⟨(b0j.val + colQ es.length - 1) % colQ es.length, Nat.mod_lt _ hQ⟩
      have hp1 : f (torusV n es.length v c 4 b0j, 3) = (torusV n es.length v c 3 bmj, 2) := by
        rw [hf1_eq]; exact colWireFwd_torus_2 (hb := hb) ..
      have hhf_bm : isHoleFree es.length 3 bmj.val := by
        simp only [isHoleFree, isG3Hole, isG2Hole]
        refine ⟨by simp, ?_⟩
        by_cases hj0 : j.val = 0
        · have : bmj.val = colQ es.length - 1 := by
            dsimp only [bmj, b0j]; rw [hj0, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
          have : ¬ bmj.val < 3 * es.length := by unfold colQ at *; omega
          simp [this]
        · have : bmj.val = 3 * j.val - 1 := by
            dsimp only [bmj, b0j]
            rw [show 3 * j.val + colQ es.length - 1 = (3 * j.val - 1) + colQ es.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold colQ; omega)]
          have hm : bmj.val % 3 = 2 := by omega
          simp [hm]
      have hs2lt := sigma_lt3_of_holeFree hfix v c 3 bmj hhf_bm 2 (by decide)
      have hid2 : torusId n es.length (f (f (torusV n es.length v c 4 b0j, 3))).1 =
          some (v, c) := by
        rw [hp1]
        change torusId n es.length (colWire n es hb (torusV n es.length v c 3 bmj, _)).1 = _
        rw [torus_step_coord (hb := hb) _ _ _ _ _ hs2lt, torusId_torusV]
      rw [hp2_vert, torusId_torusV] at hid2
      exact hne (Prod.mk.inj (Option.some.inj hid2)).1
    · have hp1 : f (torusV n es.length v c 4 b0j, 3) = (torusV n es.length u c 4 b1j, 3) := by
        rw [hf1_eq]; exact hf2
      generalize hs2_eq : σ (torusV n es.length u c 4 b1j) 3 = s2
      have hf2_eq : f (f (torusV n es.length v c 4 b0j, 3)) =
          colWire n es hb (torusV n es.length u c 4 b1j, s2) := by
        rw [hp1]; simp [f, netStep, vertexPerm, hs2_eq]
      fin_cases s2 <;> dsimp only at hs2_eq hf2_eq
      · rw [hf2_eq] at hp2_vert
        change (colWireFwd n es hb (torusV n es.length u c 4 b1j, 0)).1 = _ at hp2_vert
        rw [colWireFwd_torus_0] at hp2_vert
        have ha : (5 : Fin 6) = 3 := (torusV_inj hp2_vert).2.2.1
        exact absurd ha (by decide)
      · rw [hf2_eq] at hp2_vert
        change (colWireFwd n es hb (torusV n es.length u c 4 b1j, 1)).1 = _ at hp2_vert
        rw [colWireFwd_torus_1] at hp2_vert
        have ha : (4 : Fin 6) = 3 := (torusV_inj hp2_vert).2.2.1
        exact absurd ha (by decide)
      · have hp2 : f (f (torusV n es.length v c 4 b0j, 3)) =
            (torusV n es.length u c 3 b0j, 2) := by
          rw [hf2_eq]; change colWireFwd n es hb (torusV n es.length u c 4 b1j, 2) = _
          rw [colWireFwd_torus_2]; congr 1; congr 1
          apply Fin.ext
          change (3 * j.val + 1 + colQ es.length - 1) % colQ es.length = 3 * j.val
          have hQ' : 3 * es.length + 6 = colQ es.length := by unfold colQ; omega
          rw [show 3 * j.val + 1 + colQ es.length - 1 = 3 * j.val + colQ es.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hp2] at hcube
        simp only [f, netStep, vertexPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hd_u,
          colWire] at hcube
        have hsnd := congrArg Prod.snd hcube
        change (colWireFwd n es hb (torusV n es.length u c 3 b0j, 1)).2 = 3 at hsnd
        rw [colWireFwd_torus_1] at hsnd; simp at hsnd
      · rw [hf2_eq] at hp2_vert
        change (colWireFwd n es hb (torusV n es.length u c 4 b1j, 3)).1 = _ at hp2_vert
        rw [hf3] at hp2_vert
        exact hne (torusV_inj hp2_vert).1.symm
      · have hact1 : colIsLoop n es hb (torusV n es.length u c 4 b1j, 3) = false :=
          (colIsLoop_iff _).2 (Or.inr (Or.inr ⟨j, c, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))
        have hact2 := sigma_actual_of_actual hfix _ _ hact1
        rw [hs2_eq] at hact2
        change colIsLoop n es hb (torusV n es.length u c 4 b1j, 4) = false at hact2
        have hl : colIsLoop n es hb (torusV n es.length u c 4 b1j, 4) = true := by
          rw [colIsLoop, decide_eq_true_eq]
          simp [colWireFwd, colDecode_torusV, isG3Hole]
        rw [hl] at hact2; exact absurd hact2 (by decide)
      · have hact1 : colIsLoop n es hb (torusV n es.length u c 4 b1j, 3) = false :=
          (colIsLoop_iff _).2 (Or.inr (Or.inr ⟨j, c, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))
        have hact2 := sigma_actual_of_actual hfix _ _ hact1
        rw [hs2_eq] at hact2
        change colIsLoop n es hb (torusV n es.length u c 4 b1j, 5) = false at hact2
        have hl : colIsLoop n es hb (torusV n es.length u c 4 b1j, 5) = true := by
          rw [colIsLoop, decide_eq_true_eq]
          simp [colWireFwd, colDecode_torusV, isG3Hole]
        rw [hl] at hact2; exact absurd hact2 (by decide)
    · have hact' := sigma_actual_of_actual hfix _ _ hact0
      rw [hs1_eq] at hact'
      change colIsLoop n es hb (torusV n es.length v c 4 b0j, 4) = false at hact'
      have hl : colIsLoop n es hb (torusV n es.length v c 4 b0j, 4) = true := by
        rw [colIsLoop, decide_eq_true_eq]; simp [colWireFwd, colDecode_torusV, isG3Hole]
      rw [hl] at hact'; exact absurd hact' (by decide)
    · have hact' := sigma_actual_of_actual hfix _ _ hact0
      rw [hs1_eq] at hact'
      change colIsLoop n es hb (torusV n es.length v c 4 b0j, 5) = false at hact'
      have hl : colIsLoop n es hb (torusV n es.length v c 4 b0j, 5) = true := by
        rw [colIsLoop, decide_eq_true_eq]; simp [colWireFwd, colDecode_torusV, isG3Hole]
      rw [hl] at hact'; exact absurd hact' (by decide)
  refine (colorable_iff_exists_colProper hb).2 ?_
  classical
  let col : ℕ → Fin 3 := fun k =>
    if h : k < n then
      if flag ⟨k, h⟩ 0 then 0 else if flag ⟨k, h⟩ 1 then 1 else 2
    else 0
  have hcol_flag : ∀ v : Fin n, flag v (col v.val) := by
    intro v
    dsimp only [col]
    simp only [v.isLt, ↓reduceDIte]
    by_cases h0 : flag v 0
    · simp [h0]
    · by_cases h1 : flag v 1
      · simp [h0, h1]
      · simp only [h0, h1, ↓reduceIte]
        rcases hg3_ok v with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
  refine ⟨col, fun edge he => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 he
  have hedge := hb _ (List.getElem_mem hidx)
  intro hceq
  have hfu := hcol_flag ⟨(es[idx]'hidx).1, hedge.1⟩
  have hfv := hcol_flag ⟨(es[idx]'hidx).2, hedge.2.1⟩
  rw [← hceq] at hfv
  exact hg2_ok ⟨idx, hidx⟩ (col (es[idx]'hidx).1) ⟨hfu, hfv⟩

-- ### Master reduction theorem

theorem colInstance_spec (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    WellFormed (colInstance n es) ∧
      (DCJMedianFeasible (colInstance n es) ↔ (edgeGraph n es).Colorable 3) := by
  have hnet := colInstance_feasible_iff_triPartition n es hb
  refine ⟨hnet.1, hnet.2.trans ⟨?_, triPartition_of_colorable hb⟩⟩
  rintro ⟨σ, hfix, htri⟩
  exact colorable_of_triPartition hb σ hfix htri

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MagnitudeProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

open SimpleGraph SimpleGraph.Magnitude Finset
private abbrev Q := RatFunc ℚ
private noncomputable abbrev q : Q := RatFunc.X
private abbrev Sq := Bool × Bool
private abbrev U := Option Sq
private abbrev square := (⊤ : SimpleGraph Bool).boxProd (⊤ : SimpleGraph Bool)
private instance : DecidableRel square.Adj := fun x y =>
  inferInstanceAs (Decidable ((x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)))
private def adj : U → U → Prop
  | none, none => False
  | none, some b | some b, none => b.1 = false
  | some a, some b => square.Adj a b
private def house : SimpleGraph U where
  Adj := adj
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (_ | a) <;> first | exact id | exact fun h => (show square.Adj a a from h).ne rfl⟩
private instance : DecidableRel house.Adj := by
  rintro (_ | a) (_ | b) <;> unfold house adj <;> dsimp <;> infer_instance
private def tri : Finset U := {none, some (false, false), some (false, true)}
private def box : Finset U := univ.filter (fun x => x.isSome = true)
private def squareIso : house.induce (box : Set U) ≃g square where
  toFun x := x.val.get (by simpa [box] using x.prop)
  invFun x := ⟨some x, by simp [box]⟩
  left_inv := by rintro ⟨_ | x, h⟩; simp [box] at h; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ <;> solve | simp [box] at ha | simp [box] at hb | rfl

-- An edge is shared by a triangle and a square. Only the square is bipartite.
-- Leinster, *The magnitude of a graph*, Example 4.16, p. 14 (https://arxiv.org/pdf/1401.4623v2#page=14).
example : magnitude house = 3 / (1 + 2 * q) + (2 / (1 + q))^2 - 2 / (1 + q) := by
  let u : U := some (false, false); let v : U := some (false, true)
  have cover : Decomposes house tri box := ⟨by decide +kernel, by decide +kernel⟩
  have edge : house.Adj u v := by decide +kernel
  have pair : tri ∩ box = {u, v} := by decide +kernel
  let col : square.Coloring Bool := Coloring.mk (fun x : Sq => xor x.1 x.2)
    (by exact (by decide +kernel : ∀ i j : Sq, square.Adj i j → xor i.1 i.2 ≠ xor j.1 j.2) _ _)
  have bip : (house.induce (box : Set U)).IsBipartite :=
    ⟨(SimpleGraph.recolorOfEquiv _ finTwoEquiv.symm col).comp squareIso.toHom⟩
  have top : house.induce (tri : Set U) = ⊤ := by ext i j; exact (by decide +kernel :
    ∀ i j : ↥(tri : Set U), house.Adj i.val j.val ↔ i ≠ j) i j
  rw [edge_gluing house tri box cover edge pair bip, top, complete, iso_eq _ square squareIso,
    box_product, complete]
  have size : Fintype.card ↥(tri : Set U) = 3 := by decide +kernel
  rw [size]; norm_num [q, pow_two]

-- Willerton's counterexample (Leinster, Example 4.5): two triangles sharing an edge.
-- Vertices 0 and 1 lie on the common edge and 2 and 3 are the two tips.
private def diamond : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i.val < 2 ∨ j.val < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel diamond.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val < 2 ∨ j.val < 2)))
private def len (i j : Fin 4) : ℕ := if i = j then 0 else if diamond.Adj i j then 1 else 2
private lemma len_ok (i j : Fin 4) : diamond.edist i j = len i j := by
  unfold len; split_ifs with eq edge
  · simp [eq]
  · exact edist_eq_one_iff_adj.mpr edge
  · apply edist_eq_two_iff.mpr; refine ⟨eq, edge, ?_⟩
    have common : ∀ a b : Fin 4, a ≠ b → ¬diamond.Adj a b →
        ∃ c, diamond.Adj a c ∧ diamond.Adj b c :=
      by decide +kernel
    obtain ⟨c, ac, bc⟩ := common i j eq edge; exact ⟨c, ⟨ac, bc⟩⟩

private noncomputable def den : Q := 1 + 2 * q - q ^ 2
private lemma den_ne : den ≠ 0 := by
  let p : Polynomial ℚ := 1 + 2 * Polynomial.X - Polynomial.X^2
  have good : p ≠ 0 := fun h => by have eq := congrArg (Polynomial.eval (0:ℚ)) h; norm_num [p] at eq
  have two : algebraMap (Polynomial ℚ) Q (2 : Polynomial ℚ) = 2 := map_ofNat _ _
  simpa only [p, map_add, map_sub, map_one, map_mul, map_pow, two, RatFunc.algebraMap_X,
    den, q] using
    (RatFunc.algebraMap_ne_zero (K := ℚ) good)

private lemma diamond_formula : magnitude diamond = (4 - 2 * q) / den := by
  let wt (i : Fin 4) : Q := if i.val < 2 then (1 - q) / den else 1 / den
  have weights : wt = weighting diamond := by
    apply (weighting_iff _ _).mpr; intro i
    simp only [similarity_of_edist diamond (RatFunc.X : Q) (len_ok _ _)]
    fin_cases i <;> norm_num [wt, Fin.sum_univ_succ, len, diamond, q] <;>
      field_simp [den_ne] <;> ring_nf <;> simp [den, q] <;> ring
  change (∑ i, weighting diamond i) = _; rw [← weights]; norm_num [wt, Fin.sum_univ_succ]
  field_simp [den_ne]; ring

-- The empty graph on no vertices has magnitude zero.
example : magnitude (⊤ : SimpleGraph (Fin 0)) = 0 := by rw [complete]; norm_num

-- Willerton's example, as recorded by Leinster, Example 4.5, p. 11 (https://arxiv.org/pdf/1401.4623v2#page=11).
-- The diamond's actual magnitude is not the sum of the two triangle magnitudes less
-- the common edge magnitude. Compare the formal rational functions, not decimal values.
example : magnitude diamond ≠ 2 * magnitude (⊤ : SimpleGraph (Fin 3)) -
    magnitude (⊤ : SimpleGraph (Fin 2)) := by
  rw [diamond_formula, complete, complete]; norm_num
  let f := algebraMap (Polynomial ℚ) Q
  have two : f 2 = 2 := map_ofNat _ _
  have fixed (p : Polynomial ℚ) (h : p.eval 0 ≠ 0) : f p ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero; intro e; exact h (by rw [e, Polynomial.eval_zero])
  have fx : f Polynomial.X = q := rfl
  have h₁ : 1 + q ≠ 0 := by
    rw [← fx, ← map_one f, ← map_add]; exact fixed _ (by simp)
  have h₂ : 1 + 2 * q ≠ 0 := by
    rw [← fx, ← two, ← map_one f, ← map_mul, ← map_add]; exact fixed _ (by simp)
  have h₃ : 1 - q ≠ 0 := by
    rw [← fx, ← map_one f, ← map_sub]; exact fixed _ (by simp)
  have obstruction : 2 * q ^ 2 * (1 - q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ RatFunc.X_ne_zero)) h₃
  intro eq; apply obstruction
  change (4 - 2 * q) / den = 2 * (3 / (1 + 2 * q)) - 2 / (1 + q) at eq
  field_simp [den_ne, h₁, h₂] at eq; unfold den at eq; linear_combination eq

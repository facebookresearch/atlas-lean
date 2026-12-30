/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFqDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.ZMod.Basic
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q]

The polynomial-time many-one reduction constructed here is derived here from 3-COLORING over
`GF[3]`. Composing the SAT-to-3-COLOR reduction `Cslib.Complexity.Karp.reduceCol` with the
edge-gadget transducer `GraphColoring.Transducer.convF` yields a loop-free graph `(N, E)` with no
repeated or reversed edges whose 3-colorability matches the SAT decision on every bit string.

Over `GF[3]`, each vertex `v < N` receives two variables `x_{2v}` and `x_{2v+1}` linked by the
linear equation `x_{2v} + 2 x_{2v+1} = 0` (forcing `x_{2v} = x_{2v+1}`). Each edge `(u, v) ∈ E`
receives the square-free quadratic equation
`x_{2u} x_{2u+1} + 2 x_{2u} x_{2v+1} + 2 x_{2v} x_{2u+1} + x_{2v} x_{2v+1} + 2 = 0`,
which, once `x_{2u} = x_{2u+1}` and `x_{2v} = x_{2v+1}`, simplifies to `(x_{2u} - x_{2v})² = 1`
and holds in `GF[3]` exactly when `x_{2u} ≠ x_{2v}`. Prepending the empty polynomial `0 = 0` and
setting `K = 1 + N + |E|` requires every equation to hold and ensures `0 < K` even for empty
graphs. Pairwise distinctness of the polynomials follows from the unique linear monomial `x_{2v}`
of each vertex equation and the unique cross monomial `x_{2u} x_{2v+1}` of each edge equation.

Source: for the underlying NP-hardness result, P. Crescenzi and V. Kann (eds.),
*A compendium of NP optimization problems*, problem MAXIMUM SATISFIABILITY OF QUADRATIC EQUATIONS
OVER GF[Q] (decision version) (not read; unverified); J. Håstad, S. Phillips and S. Safra,
"A well-characterized approximation problem", Information Processing Letters 47 (1993), 301-305,
doi:10.1016/0020-0190(93)90076-L, Theorem 4.2 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyLengthLe polySize)

/-! ### Algebraic reduction from simple 3-coloring to quadratic equations over GF[3] -/

private def vertexPoly (v : ℕ) : List (ℕ × List ℕ) :=
  [(1, [2 * v]), (2, [2 * v + 1])]

private def edgePoly (e : ℕ × ℕ) : List (ℕ × List ℕ) :=
  [(1, [2 * e.1, 2 * e.1 + 1]),
   (2, [2 * e.1, 2 * e.2 + 1]),
   (2, [2 * e.2, 2 * e.1 + 1]),
   (1, [2 * e.2, 2 * e.2 + 1]),
   (2, [])]

private def polys (N : ℕ) (E : List (ℕ × ℕ)) : List (List (ℕ × List ℕ)) :=
  [] :: ((List.range N).map vertexPoly ++ E.map edgePoly)

private def fromGraph (N : ℕ) (E : List (ℕ × ℕ)) : QuadraticEquationsInstance :=
  (3, 2 * N, polys N E, 1 + N + E.length)

private noncomputable def crossMon (N a b : ℕ) (ha : a < N) (hb : b < N) : Fin (2 * N) →₀ ℕ :=
  Finsupp.single ⟨2 * a, by omega⟩ 1 + Finsupp.single ⟨2 * b + 1, by omega⟩ 1

private theorem crossMon_inj {N a b c d : ℕ} {ha : a < N} {hb : b < N} {hc : c < N} {hd : d < N}
    (h : crossMon N a b ha hb = crossMon N c d hc hd) : a = c ∧ b = d := by
  have h1 := DFunLike.congr_fun h ⟨2 * a, by omega⟩
  have h2 := DFunLike.congr_fun h ⟨2 * b + 1, by omega⟩
  simp only [crossMon, Finsupp.add_apply, Finsupp.single_apply, Fin.mk.injEq] at h1 h2
  constructor <;> split_ifs at h1 h2 <;> omega

private theorem coeff_term2 {N c i j : ℕ} (hi : i < 2 * N) (hj : j < 2 * N)
    (d : Fin (2 * N) →₀ ℕ) :
    (term 3 (2 * N) (c, [i, j])).coeff d =
      if d = Finsupp.single ⟨i, hi⟩ 1 + Finsupp.single ⟨j, hj⟩ 1 then (c : ZMod 3) else 0 := by
  have hmul :
      term 3 (2 * N) (c, [i, j]) =
        MvPolynomial.monomial (Finsupp.single ⟨i, hi⟩ 1 + Finsupp.single ⟨j, hj⟩ 1)
          (c : ZMod 3) := by
    simp only [term, var, hi, hj, dite_true, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, MvPolynomial.X, MvPolynomial.C_apply,
      MvPolynomial.monomial_mul_monomial, zero_add]
  rw [hmul, MvPolynomial.coeff_monomial]
  by_cases hd : d = Finsupp.single ⟨i, hi⟩ 1 + Finsupp.single ⟨j, hj⟩ 1
  · subst hd; simp
  · simp [hd, Ne.symm hd]

private theorem coeff_term1 {N c i : ℕ} (hi : i < 2 * N) (d : Fin (2 * N) →₀ ℕ) :
    (term 3 (2 * N) (c, [i])).coeff d =
      if d = Finsupp.single ⟨i, hi⟩ 1 then (c : ZMod 3) else 0 := by
  have hmul :
      term 3 (2 * N) (c, [i]) =
        MvPolynomial.monomial (Finsupp.single ⟨i, hi⟩ 1) (c : ZMod 3) := by
    simp only [term, var, hi, dite_true, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, MvPolynomial.X, MvPolynomial.C_apply,
      MvPolynomial.monomial_mul_monomial, zero_add]
  rw [hmul, MvPolynomial.coeff_monomial]
  by_cases hd : d = Finsupp.single ⟨i, hi⟩ 1
  · subst hd; simp
  · simp [hd, Ne.symm hd]

private theorem coeff_linear_vertexPoly {N v w : ℕ} (hv : v < N) (hw : w < N) :
    (poly 3 (2 * N) (vertexPoly w)).coeff (Finsupp.single ⟨2 * v, by omega⟩ 1) =
      if v = w then 1 else 0 := by
  have h1 := coeff_term1 (N := N) (c := 1) (show 2 * w < 2 * N by omega)
    (Finsupp.single ⟨2 * v, by omega⟩ 1)
  have h2 := coeff_term1 (N := N) (c := 2) (show 2 * w + 1 < 2 * N by omega)
    (Finsupp.single ⟨2 * v, by omega⟩ 1)
  simp only [poly, vertexPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, Nat.cast_one, Nat.cast_ofNat]
  have hne : Finsupp.single (⟨2 * v, by omega⟩ : Fin (2 * N)) 1 ≠
      Finsupp.single ⟨2 * w + 1, by omega⟩ 1 := by
    intro h
    have := DFunLike.congr_fun h ⟨2 * v, by omega⟩
    simp only [Finsupp.single_apply, Fin.mk.injEq] at this
    split_ifs at this <;> omega
  have heq : (Finsupp.single (⟨2 * v, by omega⟩ : Fin (2 * N)) 1 =
      Finsupp.single ⟨2 * w, by omega⟩ 1) ↔ v = w := by
    constructor
    · intro h
      have := DFunLike.congr_fun h ⟨2 * v, by omega⟩
      simp only [Finsupp.single_apply, Fin.mk.injEq] at this
      split_ifs at this <;> omega
    · rintro rfl; rfl
  simp [hne, heq]

private theorem coeff_linear_edgePoly {N v : ℕ} {e : ℕ × ℕ}
    (hv : v < N) (hu : e.1 < N) (hw : e.2 < N) :
    (poly 3 (2 * N) (edgePoly e)).coeff (Finsupp.single ⟨2 * v, by omega⟩ 1) = 0 := by
  have ne_cross (a b : ℕ) (ha : a < N) (hb : b < N) :
      Finsupp.single (⟨2 * v, by omega⟩ : Fin (2 * N)) 1 ≠ crossMon N a b ha hb := by
    intro h
    have h1 := DFunLike.congr_fun h ⟨2 * b + 1, by omega⟩
    simp only [crossMon, Finsupp.add_apply, Finsupp.single_apply, Fin.mk.injEq] at h1
    split_ifs at h1 <;> omega
  have ne_zero : Finsupp.single (⟨2 * v, by omega⟩ : Fin (2 * N)) 1 ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h ⟨2 * v, by omega⟩
    simp at this
  have hc : (term 3 (2 * N) (2, [])).coeff (Finsupp.single ⟨2 * v, by omega⟩ 1) = 0 := by
    simp only [term, List.map_nil, List.prod_nil, mul_one]
    exact MvPolynomial.coeff_C_of_ne_zero ne_zero _
  have ht1 := coeff_term2 (N := N) (c := 1) (show 2 * e.1 < 2 * N by omega)
    (show 2 * e.1 + 1 < 2 * N by omega) (Finsupp.single ⟨2 * v, by omega⟩ 1)
  have ht2 := coeff_term2 (N := N) (c := 2) (show 2 * e.1 < 2 * N by omega)
    (show 2 * e.2 + 1 < 2 * N by omega) (Finsupp.single ⟨2 * v, by omega⟩ 1)
  have ht3 := coeff_term2 (N := N) (c := 2) (show 2 * e.2 < 2 * N by omega)
    (show 2 * e.1 + 1 < 2 * N by omega) (Finsupp.single ⟨2 * v, by omega⟩ 1)
  have ht4 := coeff_term2 (N := N) (c := 1) (show 2 * e.2 < 2 * N by omega)
    (show 2 * e.2 + 1 < 2 * N by omega) (Finsupp.single ⟨2 * v, by omega⟩ 1)
  simp only [poly, edgePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc, ht1, ht2, ht3, ht4]
  change (if _ = crossMon N e.1 e.1 hu hu then _ else _) +
    ((if _ = crossMon N e.1 e.2 hu hw then _ else _) +
    ((if _ = crossMon N e.2 e.1 hw hu then _ else _) +
     (if _ = crossMon N e.2 e.2 hw hw then _ else _))) = 0
  simp [ne_cross]

private theorem coeff_cross_edgePoly {N : ℕ} {e₁ e₂ : ℕ × ℕ}
    (h1 : e₁.1 < N ∧ e₁.2 < N ∧ e₁.1 ≠ e₁.2) (h2 : e₂.1 < N ∧ e₂.2 < N) :
    (poly 3 (2 * N) (edgePoly e₂)).coeff (crossMon N e₁.1 e₁.2 h1.1 h1.2.1) =
      if e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1) then 2 else 0 := by
  have ne_zero : crossMon N e₁.1 e₁.2 h1.1 h1.2.1 ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h ⟨2 * e₁.1, by omega⟩
    simp only [crossMon, Finsupp.add_apply, Finsupp.single_apply, Fin.mk.injEq,
      Finsupp.zero_apply] at this
    split_ifs at this
  have hc : (term 3 (2 * N) (2, [])).coeff (crossMon N e₁.1 e₁.2 h1.1 h1.2.1) = 0 := by
    simp only [term, List.map_nil, List.prod_nil, mul_one]
    exact MvPolynomial.coeff_C_of_ne_zero ne_zero _
  have ht1 := coeff_term2 (N := N) (c := 1) (show 2 * e₂.1 < 2 * N by omega)
    (show 2 * e₂.1 + 1 < 2 * N by omega) (crossMon N e₁.1 e₁.2 h1.1 h1.2.1)
  have ht2 := coeff_term2 (N := N) (c := 2) (show 2 * e₂.1 < 2 * N by omega)
    (show 2 * e₂.2 + 1 < 2 * N by omega) (crossMon N e₁.1 e₁.2 h1.1 h1.2.1)
  have ht3 := coeff_term2 (N := N) (c := 2) (show 2 * e₂.2 < 2 * N by omega)
    (show 2 * e₂.1 + 1 < 2 * N by omega) (crossMon N e₁.1 e₁.2 h1.1 h1.2.1)
  have ht4 := coeff_term2 (N := N) (c := 1) (show 2 * e₂.2 < 2 * N by omega)
    (show 2 * e₂.2 + 1 < 2 * N by omega) (crossMon N e₁.1 e₁.2 h1.1 h1.2.1)
  simp only [poly, edgePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc, ht1, ht2, ht3, ht4]
  have hdiag (a : ℕ) (ha : a < N) :
      crossMon N e₁.1 e₁.2 h1.1 h1.2.1 ≠ crossMon N a a ha ha := fun h => by
    obtain ⟨ha', hb'⟩ := crossMon_inj h
    exact h1.2.2 (ha'.trans hb'.symm)
  have h12 : crossMon N e₁.1 e₁.2 h1.1 h1.2.1 = crossMon N e₂.1 e₂.2 h2.1 h2.2 ↔ e₁ = e₂ :=
    ⟨fun h => by obtain ⟨ha, hb⟩ := crossMon_inj h; exact Prod.ext ha hb,
     fun h => by cases h; rfl⟩
  have h21 : crossMon N e₁.1 e₁.2 h1.1 h1.2.1 = crossMon N e₂.2 e₂.1 h2.2 h2.1 ↔
      e₁ = (e₂.2, e₂.1) :=
    ⟨fun h => by obtain ⟨ha, hb⟩ := crossMon_inj h; exact Prod.ext ha hb,
     fun h => by cases h; rfl⟩
  have hdisj : ¬ (e₁ = e₂ ∧ e₁ = (e₂.2, e₂.1)) := fun ⟨ha, hb⟩ => by
    rw [ha] at hb
    exact h1.2.2 (by rw [ha]; exact congrArg Prod.fst hb)
  change (if crossMon N e₁.1 e₁.2 h1.1 h1.2.1 = crossMon N e₂.1 e₂.1 h2.1 h2.1 then _ else _) +
    ((if crossMon N e₁.1 e₁.2 h1.1 h1.2.1 = crossMon N e₂.1 e₂.2 h2.1 h2.2 then _ else _) +
    ((if crossMon N e₁.1 e₁.2 h1.1 h1.2.1 = crossMon N e₂.2 e₂.1 h2.2 h2.1 then _ else _) +
     (if crossMon N e₁.1 e₁.2 h1.1 h1.2.1 = crossMon N e₂.2 e₂.2 h2.2 h2.2 then _ else _))) = _
  simp only [hdiag, h12, h21, ↓reduceIte, zero_add, add_zero, Nat.cast_ofNat]
  by_cases ha : e₁ = e₂ <;> by_cases hb : e₁ = (e₂.2, e₂.1)
  · exact (hdisj ⟨ha, hb⟩).elim
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_right_of_eq_false _ _ (eq_false hb),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ha)), add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_left_of_eq_true _ _ (eq_true hb),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hb)), zero_add]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false hb),
      ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨ha, hb⟩)), add_zero]

private theorem wellFormed_fromGraph {N : ℕ} {E : List (ℕ × ℕ)} (hnd : E.Nodup)
    (hb : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    WellFormed (fromGraph N E) := by
  unfold WellFormed fromGraph
  dsimp only
  refine ⟨Nat.prime_three, ?_, ?_, by omega⟩
  · intro p hp t ht
    simp only [polys, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
    · simp at ht
    · simp only [vertexPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        refine ⟨by omega, by simp, by simp, fun j hj => by
          simp only [List.mem_singleton] at hj; omega⟩
    · obtain ⟨h1, h2, -, -⟩ := hb e he
      simp only [edgePoly, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · refine ⟨by omega, by simp, by simp, fun j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega⟩
      · refine ⟨by omega, by simp; omega, by simp, fun j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega⟩
      · refine ⟨by omega, by simp; omega, by simp, fun j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega⟩
      · refine ⟨by omega, by simp, by simp, fun j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega⟩
      · refine ⟨by omega, by simp, by simp, by simp⟩
  · rw [polys, List.map_cons, List.map_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩ h0
        rw [List.mem_range] at hv
        have hc := congrArg (fun p => AddMonoidAlgebra.coeff p (Finsupp.single ⟨2 * v, by omega⟩ 1))
          h0
        rw [coeff_linear_vertexPoly hv hv] at hc
        simp [poly] at hc
      · rintro _ ⟨e, he, rfl⟩ h0
        obtain ⟨h1, h2, hne, -⟩ := hb e he
        have hc := congrArg (fun p => AddMonoidAlgebra.coeff p (crossMon N e.1 e.2 h1 h2)) h0
        rw [coeff_cross_edgePoly ⟨h1, h2, hne⟩ ⟨h1, h2⟩] at hc
        simp only [true_or, ↓reduceIte, poly, List.map_nil, List.sum_nil,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
        exact absurd hc (by decide)
    · rw [List.map_map]
      refine List.Nodup.map_on (fun v hv w hw heq => ?_) List.nodup_range
      rw [List.mem_range] at hv hw
      have hc := congrArg (fun p => AddMonoidAlgebra.coeff p (Finsupp.single ⟨2 * v, by omega⟩ 1))
        heq
      simp only [Function.comp_apply, coeff_linear_vertexPoly hv hv,
        coeff_linear_vertexPoly hv hw, ↓reduceIte] at hc
      by_contra hne
      simp [hne] at hc
    · rw [List.map_map]
      refine List.Nodup.map_on (fun e₁ h1 e₂ h2 heq => ?_) hnd
      obtain ⟨ha1, hb1, hne1, hrev1⟩ := hb e₁ h1
      obtain ⟨ha2, hb2, -, -⟩ := hb e₂ h2
      have hc := congrArg (fun p => AddMonoidAlgebra.coeff p (crossMon N e₁.1 e₁.2 ha1 hb1)) heq
      simp only [Function.comp_apply, coeff_cross_edgePoly ⟨ha1, hb1, hne1⟩ ⟨ha1, hb1⟩,
        coeff_cross_edgePoly ⟨ha1, hb1, hne1⟩ ⟨ha2, hb2⟩, true_or, ↓reduceIte] at hc
      split_ifs at hc with h
      · rcases h with rfl | hrev
        · rfl
        · exfalso
          exact hrev1 (by rwa [show (e₁.2, e₁.1) = e₂ by rw [hrev]])
      · exact absurd hc (by decide)
    · intro p hp q hq heq
      rw [List.map_map] at hp hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
      rw [List.mem_range] at hv
      obtain ⟨h1, h2, -, -⟩ := hb e he
      have hc := congrArg (fun p => AddMonoidAlgebra.coeff p (Finsupp.single ⟨2 * v, by omega⟩ 1))
        heq
      simp only [Function.comp_apply, coeff_linear_vertexPoly hv hv,
        coeff_linear_edgePoly hv h1 h2, ↓reduceIte] at hc
      exact absurd hc (by decide)

private theorem eval_vertexPoly {N v : ℕ} (hv : v < N) (x : Fin (2 * N) → ZMod 3) :
    MvPolynomial.eval x (poly 3 (2 * N) (vertexPoly v)) = 0 ↔
      x ⟨2 * v, by omega⟩ = x ⟨2 * v + 1, by omega⟩ := by
  have h3 : ∀ a b : ZMod 3, a + 2 * b = 0 ↔ a = b := by decide
  simp only [poly, vertexPoly, term, var, show 2 * v < 2 * N by omega,
    show 2 * v + 1 < 2 * N by omega, dite_true, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero,
    map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Nat.cast_one,
    Nat.cast_ofNat, one_mul, h3]

private theorem eval_edgePoly {N : ℕ} {e : ℕ × ℕ} (h1 : e.1 < N) (h2 : e.2 < N)
    (x : Fin (2 * N) → ZMod 3)
    (heq1 : x ⟨2 * e.1, by omega⟩ = x ⟨2 * e.1 + 1, by omega⟩)
    (heq2 : x ⟨2 * e.2, by omega⟩ = x ⟨2 * e.2 + 1, by omega⟩) :
    MvPolynomial.eval x (poly 3 (2 * N) (edgePoly e)) = 0 ↔
      x ⟨2 * e.1, by omega⟩ ≠ x ⟨2 * e.2, by omega⟩ := by
  have h3 : ∀ a b : ZMod 3,
      a * a + (2 * (a * b) + (2 * (b * a) + (b * b + 2))) = 0 ↔ a ≠ b := by decide
  simp only [poly, edgePoly, term, var,
    show 2 * e.1 < 2 * N by omega, show 2 * e.1 + 1 < 2 * N by omega,
    show 2 * e.2 < 2 * N by omega, show 2 * e.2 + 1 < 2 * N by omega,
    dite_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil, mul_one, add_zero, map_add, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Nat.cast_one, Nat.cast_ofNat, one_mul,
    ← heq1, ← heq2, h3]

private theorem feasible_fromGraph_iff {N : ℕ} {E : List (ℕ × ℕ)}
    (hb : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) :
    QuadraticEquationsFeasible (fromGraph N E) ↔ (edgeGraph N E).Colorable 3 := by
  unfold QuadraticEquationsFeasible fromGraph
  dsimp only
  rw [colorable_iff_exists_colProper hb]
  have hlen : (polys N E).length = 1 + N + E.length := by
    simp [polys]; omega
  constructor
  · rintro ⟨P', hcard, x, hx⟩
    have huniv : P' = Finset.univ := Finset.eq_univ_of_card P' (by
      have hle := Finset.card_le_univ P'
      simp only [Fintype.card_fin] at hle ⊢
      omega)
    have hall : ∀ p ∈ polys N E, MvPolynomial.eval x (poly 3 (2 * N) p) = 0 := by
      intro p hp
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
      exact hx k (huniv ▸ Finset.mem_univ k)
    have hpair (v : ℕ) (hv : v < N) :
        x ⟨2 * v, by omega⟩ = x ⟨2 * v + 1, by omega⟩ :=
      (eval_vertexPoly hv x).mp (hall _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hv)))))
    refine ⟨fun v => if hv : v < N then ⟨(x ⟨2 * v, by omega⟩).val, ZMod.val_lt _⟩ else 0,
      fun e he => ?_⟩
    obtain ⟨h1, h2, -⟩ := hb e he
    dsimp only
    simp only [h1, h2, dite_true]
    intro hfin
    have hne := (eval_edgePoly h1 h2 x (hpair e.1 h1) (hpair e.2 h2)).mp (hall _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))))
    exact hne (ZMod.val_injective 3 (congrArg Fin.val hfin))
  · rintro ⟨c, hc⟩
    refine ⟨Finset.univ, by simp [hlen], fun i => ((c (i.val / 2)).val : ZMod 3), fun k _ => ?_⟩
    have hmem : (polys N E).get k ∈ polys N E := List.get_mem _ _
    generalize (polys N E).get k = p at hmem ⊢
    simp only [polys, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with rfl | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
    · simp [poly]
    · rw [eval_vertexPoly hv]
      have hdiv0 : 2 * v / 2 = v := by omega
      have hdiv1 : (2 * v + 1) / 2 = v := by omega
      simp only [hdiv0, hdiv1]
    · obtain ⟨h1, h2, -⟩ := hb e he
      have hd10 : 2 * e.1 / 2 = e.1 := by omega
      have hd11 : (2 * e.1 + 1) / 2 = e.1 := by omega
      have hd20 : 2 * e.2 / 2 = e.2 := by omega
      have hd21 : (2 * e.2 + 1) / 2 = e.2 := by omega
      rw [eval_edgePoly h1 h2 _ (by simp only [hd10, hd11]) (by simp only [hd20, hd21])]
      simp only [hd10, hd20]
      intro hzm
      have hval := congrArg ZMod.val hzm
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (c e.1).isLt,
        Nat.mod_eq_of_lt (c e.2).isLt] at hval
      exact hc e he (Fin.ext hval)

/-! ### Polynomial-time bitstring construction -/

-- Extract a unary word of length `n + 3 * es.length` from `encodeE n es`.
private def unaryStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [true])
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, true => (2, [])
  | 2, false => (1, [true, true, true])

private def unaryN : Bits → Bits :=
  scan unaryStep (fun _ => []) 0

private theorem unaryN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    (unaryN (encodeE n es)).length = n + 3 * es.length := by
  have h1 (u : ℕ) (r : Bits) :
      scan unaryStep (fun _ => []) 1 (List.replicate u true ++ false :: r) =
        scan unaryStep (fun _ => []) 2 r := by
    induction u with
    | zero => rfl
    | succ u ih => simpa [List.replicate_succ, scan, unaryStep] using ih
  have h2 (v : ℕ) (r : Bits) :
      scan unaryStep (fun _ => []) 2 (List.replicate v true ++ false :: r) =
        [true, true, true] ++ scan unaryStep (fun _ => []) 1 r := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [List.replicate_succ, scan, unaryStep] using ih
  have he (l : List (ℕ × ℕ)) :
      (scan unaryStep (fun _ => []) 1 (edgeBits l)).length = 3 * l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have hx : edgeBits (e :: l) =
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits l) := by
        simp [edgeBits, List.append_assoc]
      rw [hx, h1, h2, List.length_append, ih]
      simp [Nat.mul_succ]; omega
  have h0 (k : ℕ) (r : Bits) :
      scan unaryStep (fun _ => []) 0 (List.replicate k true ++ false :: r) =
        List.replicate k true ++ scan unaryStep (fun _ => []) 1 r := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, scan, unaryStep] using ih
  rw [unaryN, encodeE_eq, h0, List.length_append, List.length_replicate, he]

private def doubleBits (b : Bits) : Bits :=
  encodeNat (decodeNat b + decodeNat b)

private def succBits (b : Bits) : Bits :=
  encodeNat (decodeNat b + 1)

private theorem polyDouble {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => doubleBits (f s) :=
  polyEncodeAdd hf hf

private theorem polySucc {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => succBits (f s) := by
  have h := polyEncodeAdd hf (polyConst (encodeNat 1))
  convert h using 2 with s
  simp [succBits]

private def vPolyBits (bk : Bits) : Bits :=
  let d := doubleBits bk
  delimit (delimit (encodeNat 1) ++ delimit d) ++
    delimit (delimit (encodeNat 2) ++ delimit (succBits d))

private theorem vPolyBits_encode (v : ℕ) :
    vPolyBits (encodeNat v) = bitEncode (vertexPoly v) := by
  have h2 : doubleBits (encodeNat v) = encodeNat (2 * v) := by
    simp [doubleBits, two_mul]
  have h21 : succBits (encodeNat (2 * v)) = encodeNat (2 * v + 1) := by
    simp [succBits]
  have hpair (a : ℕ) (l : List ℕ) : bitEncode (a, l) = delimit (encodeNat a) ++ bitEncode l := rfl
  dsimp only [vPolyBits]
  rw [h2, h21]
  simp only [vertexPoly, bitEncode_cons, hpair,
    show bitEncode ([] : List (ℕ × List ℕ)) = [] from rfl,
    show bitEncode ([] : List ℕ) = [] from rfl, BinaryNatEncoding.bitEncode_nat, List.append_nil]

private def ePolyBits (p : Bits) : Bits :=
  let u0 := doubleBits (firstFrame p)
  let u1 := succBits u0
  let v0 := doubleBits (afterFrame p)
  let v1 := succBits v0
  delimit (delimit (encodeNat 1) ++ (delimit u0 ++ delimit u1)) ++
  (delimit (delimit (encodeNat 2) ++ (delimit u0 ++ delimit v1)) ++
  (delimit (delimit (encodeNat 2) ++ (delimit v0 ++ delimit u1)) ++
  (delimit (delimit (encodeNat 1) ++ (delimit v0 ++ delimit v1)) ++
   delimit (delimit (encodeNat 2)))))

private theorem ePolyBits_encode (e : ℕ × ℕ) :
    ePolyBits (bitEncode e) = bitEncode (edgePoly e) := by
  have hp : bitEncode e = delimit (encodeNat e.1) ++ encodeNat e.2 := rfl
  have hu0 : doubleBits (firstFrame (bitEncode e)) = encodeNat (2 * e.1) := by
    simp [hp, doubleBits, two_mul]
  have hu1 : succBits (encodeNat (2 * e.1)) = encodeNat (2 * e.1 + 1) := by
    simp [succBits]
  have hv0 : doubleBits (afterFrame (bitEncode e)) = encodeNat (2 * e.2) := by
    simp [hp, doubleBits, two_mul]
  have hv1 : succBits (encodeNat (2 * e.2)) = encodeNat (2 * e.2 + 1) := by
    simp [succBits]
  have hpair (a : ℕ) (l : List ℕ) : bitEncode (a, l) = delimit (encodeNat a) ++ bitEncode l := rfl
  dsimp only [ePolyBits]
  rw [hu0, hu1, hv0, hv1]
  simp only [edgePoly, bitEncode_cons, hpair,
    show bitEncode ([] : List (ℕ × List ℕ)) = [] from rfl,
    show bitEncode ([] : List ℕ) = [] from rfl, BinaryNatEncoding.bitEncode_nat, List.append_nil]

private theorem polyVPolyBits {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => vPolyBits (f s) := by
  have hd := polyDouble hf
  exact polyAppend
    ((polyPack (polyConst (encodeNat 1)) (hd.comp polyDelimit)).comp polyDelimit)
    ((polyPack (polyConst (encodeNat 2)) ((polySucc hd).comp polyDelimit)).comp polyDelimit)

private theorem polyEPolyBits {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => ePolyBits (f s) := by
  have hu0 := polyDouble (hf.comp polyFirstFrame)
  have hu1 := polySucc hu0
  have hv0 := polyDouble (hf.comp polyAfterFrame)
  have hv1 := polySucc hv0
  have t (c : ℕ) {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s =>
        delimit (delimit (encodeNat c) ++ (delimit (a s) ++ delimit (b s))) :=
    (polyPack (polyConst (encodeNat c)) (polyPack ha (hb.comp polyDelimit))).comp polyDelimit
  exact polyAppend (t 1 hu0 hu1)
    (polyAppend (t 2 hu0 hv1)
      (polyAppend (t 2 hv0 hu1)
        (polyAppend (t 1 hv0 hv1) (polyConst (delimit (delimit (encodeNat 2)))))))

-- Padded shrinking-word iteration: `padState p w out` packs the loop word `w`, a padding block of
-- length `|w| * p(|w|)`, and the accumulator `out`. Shrinking `|w|` by 1 pays for appending up to
-- `p(|w|)` bits to `out`.
private noncomputable def padState (p : Polynomial ℕ) (w out : Bits) : Bits :=
  delimit w ++ (delimit (List.replicate (w.length * p.eval w.length) false) ++ out)

private noncomputable def padStep (p : Polynomial ℕ) (done : Bits → Bool)
    (stepW emit : Bits → Bits) (s : Bits) : Bits :=
  let w := firstFrame s
  if done w then s else
    let s' := padState p (stepW w) (afterFrame (afterFrame s) ++ emit w)
    if decide (s'.length ≤ s.length) then s' else s

private theorem padState_length_le {p : Polynomial ℕ} {w w' out chunk : Bits}
    (hshrink : w'.length + 1 ≤ w.length) (hchunk : chunk.length ≤ p.eval w.length) :
    (padState p w' (out ++ chunk)).length ≤ (padState p w out).length := by
  have h1 := Nat.mul_le_mul_left w'.length
    (TM2Composition.eval_mono p (by omega : w'.length ≤ w.length))
  have h2 := Nat.mul_le_mul_right (p.eval w.length) hshrink
  rw [Nat.succ_mul] at h2
  simp only [padState, List.length_append, length_delimit, List.length_replicate]
  omega

private theorem polyPadIter {done : Bits → Bool} {stepW emit initW initOut : Bits → Bits}
    (hdone : IsPolyTime done) (hstep : IsPolyTime stepW) (hemit : IsPolyTime emit)
    (hinitW : IsPolyTime initW) (hinitOut : IsPolyTime initOut) :
    ∃ p : Polynomial ℕ, (∀ w, (emit w).length ≤ p.eval w.length) ∧
      IsPolyTime fun s =>
        let s₀ := padState p (initW s) (initOut s)
        (padStep p done stepW emit)^[(bitEncode s₀).length + 1] s₀ := by
  obtain ⟨p, hp⟩ := hemit.length_bound
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hpad : IsPolyTime fun w : Bits => List.replicate (w.length * p.eval w.length) false := by
    have h := polySize (Polynomial.X * p)
    simpa only [Polynomial.eval_mul, Polynomial.eval_X] using h
  have hmk {w o : Bits → Bits} (hw : IsPolyTime w) (ho : IsPolyTime o) :
      IsPolyTime fun s => padState p (w s) (o s) := polyPack hw (polyPack (hw.comp hpad) ho)
  have hnext := hmk (polyFirstFrame.comp hstep)
    (polyAppend (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp hemit))
  have hps : IsPolyTime (padStep p done stepW emit) :=
    polyIte (polyFirstFrame.comp hdone) hid
      (polyIte ((polyPair hid hnext).comp polyLengthLe) hnext hid)
  have hiter := hps.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold padStep; dsimp only
    split_ifs with h1 h2 <;> [omega; (rw [decide_eq_true_eq] at h2; omega); omega])
  exact ⟨p, hp, (hmk hinitW hinitOut).comp hiter⟩

-- Loop 1: generate `[] :: (List.range N).map vertexPoly` from the unary word `t` of length `N`.
private def vDone (w : Bits) : Bool := (firstFrame w).isEmpty
private def vStepW (w : Bits) : Bits := delimit (firstFrame w).tail ++ succBits (afterFrame w)
private def vEmit (w : Bits) : Bits := delimit (vPolyBits (afterFrame w))

private theorem run_vertices (p : Polynomial ℕ)
    (hp : ∀ w, (vEmit w).length ≤ p.eval w.length)
    (t : Bits) (k : ℕ) (out : Bits) (m : ℕ) (hm : t.length ≤ m) :
    (padStep p vDone vStepW vEmit)^[m] (padState p (delimit t ++ encodeNat k) out) =
      padState p (delimit [] ++ encodeNat (k + t.length))
        (out ++ bitEncode ((List.range t.length).map fun i => vertexPoly (k + i))) := by
  induction t generalizing k out m with
  | nil =>
    have hfix : padStep p vDone vStepW vEmit (padState p (delimit [] ++ encodeNat k) out) =
        padState p (delimit [] ++ encodeNat k) out := by
      simp [padStep, padState, vDone]
    rw [Function.iterate_fixed hfix m]
    simp [show bitEncode ([] : List (List (ℕ × List ℕ))) = [] from rfl]
  | cons b t ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      have hsz : (k + 1).size ≤ k.size + 1 := by
        rw [Nat.size_le]
        have hk : k < 2 ^ k.size := Nat.lt_size_self k
        have hpos : 0 < 2 ^ k.size := Nat.pos_of_ne_zero (by positivity)
        rw [pow_succ]
        omega
      have hshrink : (delimit t ++ encodeNat (k + 1)).length + 1 ≤
          (delimit (b :: t) ++ encodeNat k).length := by
        simp only [List.length_append, length_delimit, List.length_cons,
          BinaryNatEncoding.length_encodeNat]
        omega
      have hle := padState_length_le (p := p) (out := out) hshrink (hp _)
      have hstep :
          padStep p vDone vStepW vEmit (padState p (delimit (b :: t) ++ encodeNat k) out) =
            padState p (delimit t ++ encodeNat (k + 1))
              (out ++ delimit (bitEncode (vertexPoly k))) := by
        have hv : vStepW (delimit (b :: t) ++ encodeNat k) = delimit t ++ encodeNat (k + 1) := by
          simp [vStepW, succBits]
        have he : vEmit (delimit (b :: t) ++ encodeNat k) =
            delimit (bitEncode (vertexPoly k)) := by
          simp [vEmit, vPolyBits_encode]
        have hfw : firstFrame (padState p (delimit (b :: t) ++ encodeNat k) out) =
            delimit (b :: t) ++ encodeNat k := firstFrame_delimit _ _
        have haw : afterFrame (afterFrame (padState p (delimit (b :: t) ++ encodeNat k) out)) =
            out := by
          simp [padState]
        unfold padStep
        dsimp only
        rw [hfw, haw, hv, he]
        have hd : vDone (delimit (b :: t) ++ encodeNat k) = false := by simp [vDone]
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ite_eq_left (decide_eq_true (by simpa [he] using hle))
      rw [Function.iterate_succ_apply, hstep, ih (k + 1) _ m (by simpa using hm)]
      congr 1
      · congr 2; simp only [List.length_cons]; omega
      · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, bitEncode_cons,
          List.append_assoc]
        congr 2
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply]
        congr 1; omega

-- Loop 2: generate `E.map edgePoly` and increment the counter from `c` to `c + E.length`.
private def eDone (w : Bits) : Bool := (firstFrame w).isEmpty
private def eStepW (w : Bits) : Bits :=
  delimit (afterFrame (firstFrame w)) ++ succBits (afterFrame w)
private def eEmit (w : Bits) : Bits := delimit (ePolyBits (firstFrame (firstFrame w)))

private theorem run_edges (p : Polynomial ℕ)
    (hp : ∀ w, (eEmit w).length ≤ p.eval w.length)
    (E : List (ℕ × ℕ)) (c : ℕ) (out : Bits) (m : ℕ) (hm : E.length ≤ m) :
    (padStep p eDone eStepW eEmit)^[m] (padState p (delimit (bitEncode E) ++ encodeNat c) out) =
      padState p (delimit [] ++ encodeNat (c + E.length))
        (out ++ bitEncode (E.map edgePoly)) := by
  induction E generalizing c out m with
  | nil =>
    have hnil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
    have hfix : padStep p eDone eStepW eEmit (padState p (delimit [] ++ encodeNat c) out) =
        padState p (delimit [] ++ encodeNat c) out := by
      simp [padStep, padState, eDone]
    rw [hnil, Function.iterate_fixed hfix m]
    simp [show bitEncode ([] : List (List (ℕ × List ℕ))) = [] from rfl]
  | cons e E ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      have hne : (bitEncode (e :: E)).isEmpty = false := by
        rw [bitEncode_cons]
        cases bitEncode e <;> rfl
      have hsz : (c + 1).size ≤ c.size + 1 := by
        rw [Nat.size_le]
        have hc : c < 2 ^ c.size := Nat.lt_size_self c
        have hpos : 0 < 2 ^ c.size := Nat.pos_of_ne_zero (by positivity)
        rw [pow_succ]
        omega
      have hshrink : (delimit (bitEncode E) ++ encodeNat (c + 1)).length + 1 ≤
          (delimit (bitEncode (e :: E)) ++ encodeNat c).length := by
        rw [bitEncode_cons]
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
        omega
      have hle := padState_length_le (p := p) (out := out) hshrink (hp _)
      have hstep :
          padStep p eDone eStepW eEmit
              (padState p (delimit (bitEncode (e :: E)) ++ encodeNat c) out) =
            padState p (delimit (bitEncode E) ++ encodeNat (c + 1))
              (out ++ delimit (bitEncode (edgePoly e))) := by
        have hw : eStepW (delimit (bitEncode (e :: E)) ++ encodeNat c) =
            delimit (bitEncode E) ++ encodeNat (c + 1) := by
          simp [eStepW, bitEncode_cons, succBits]
        have he : eEmit (delimit (bitEncode (e :: E)) ++ encodeNat c) =
            delimit (bitEncode (edgePoly e)) := by
          simp [eEmit, bitEncode_cons, ePolyBits_encode]
        have hfw : firstFrame (padState p (delimit (bitEncode (e :: E)) ++ encodeNat c) out) =
            delimit (bitEncode (e :: E)) ++ encodeNat c := firstFrame_delimit _ _
        have haw : afterFrame (afterFrame
            (padState p (delimit (bitEncode (e :: E)) ++ encodeNat c) out)) = out := by
          simp [padState]
        unfold padStep
        dsimp only
        rw [hfw, haw, hw, he]
        have hd : eDone (delimit (bitEncode (e :: E)) ++ encodeNat c) = false := by
          simp [eDone, hne]
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ite_eq_left (decide_eq_true (by simpa [he] using hle))
      rw [Function.iterate_succ_apply, hstep, ih (c + 1) _ m (by simpa using hm)]
      congr 1
      · congr 2; simp only [List.length_cons]; omega
      · rw [List.map_cons, bitEncode_cons, List.append_assoc]

private theorem poly_fromGraph_on_encodeE :
    ∃ f : Bits → Bits, IsPolyTime f ∧
      ∀ n es, f (encodeE n es) = bitEncode (fromGraph (n + 3 * es.length) (gad n es)) := by
  have hun : IsPolyTime unaryN := polyScan unaryStep (fun _ => []) 0
  have hbN : IsPolyTime fun y => firstFrame (convF y) := isPolyTime_convF.comp polyFirstFrame
  have hbE : IsPolyTime fun y => firstFrame (afterFrame (convF y)) :=
    (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  obtain ⟨pv, hpv, hfv⟩ := polyPadIter (done := vDone) (stepW := vStepW) (emit := vEmit)
    (initW := fun y => delimit (unaryN y) ++ encodeNat 0)
    (initOut := fun _ => delimit [])
    (polyFirstFrame.comp polyIsEmpty)
    (polyPack (polyFirstFrame.comp polyTail) (polySucc polyAfterFrame))
    ((polyVPolyBits polyAfterFrame).comp polyDelimit)
    (polyPack hun (polyConst (encodeNat 0)))
    (polyConst (delimit []))
  obtain ⟨pe, hpe, hfe⟩ := polyPadIter (done := eDone) (stepW := eStepW) (emit := eEmit)
    (initW := fun y => delimit (firstFrame (afterFrame (convF y))) ++
      succBits (firstFrame (convF y)))
    (initOut := fun _ => [])
    (polyFirstFrame.comp polyIsEmpty)
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polySucc polyAfterFrame))
    ((polyEPolyBits (polyFirstFrame.comp polyFirstFrame)).comp polyDelimit)
    (polyPack hbE (polySucc hbN))
    (polyConst [])
  let f : Bits → Bits := fun y =>
    let sv₀ := padState pv (delimit (unaryN y) ++ encodeNat 0) (delimit [])
    let sv := (padStep pv vDone vStepW vEmit)^[(bitEncode sv₀).length + 1] sv₀
    let se₀ := padState pe (delimit (firstFrame (afterFrame (convF y))) ++
      succBits (firstFrame (convF y))) []
    let se := (padStep pe eDone eStepW eEmit)^[(bitEncode se₀).length + 1] se₀
    delimit (encodeNat 3) ++
      (delimit (doubleBits (firstFrame (convF y))) ++
        (delimit (afterFrame (afterFrame sv) ++ afterFrame (afterFrame se)) ++
          afterFrame (firstFrame se)))
  refine ⟨f, ?_, fun n es => ?_⟩
  · exact polyAppend (polyConst (delimit (encodeNat 3)))
      (polyAppend ((polyDouble hbN).comp polyDelimit)
        (polyAppend
          ((polyAppend (hfv.comp (polyAfterFrame.comp polyAfterFrame))
            (hfe.comp (polyAfterFrame.comp polyAfterFrame))).comp polyDelimit)
          (hfe.comp (polyFirstFrame.comp polyAfterFrame))))
  · set N := n + 3 * es.length
    set E := gad n es
    have hconv : convF (encodeE n es) =
        delimit (encodeNat N) ++ (delimit (bitEncode E) ++ encodeNat 3) := by
      rw [convF_encodeE]
      unfold target
      change delimit (bitEncode N) ++ (delimit (bitEncode E) ++ bitEncode (3 : ℕ)) = _
      simp only [BinaryNatEncoding.bitEncode_nat]
    have h1 : firstFrame (convF (encodeE n es)) = encodeNat N := by simp [hconv]
    have h2 : firstFrame (afterFrame (convF (encodeE n es))) = bitEncode E := by simp [hconv]
    have h2N : doubleBits (firstFrame (convF (encodeE n es))) = encodeNat (2 * N) := by
      rw [h1]; simp [doubleBits, two_mul]
    have hN1 : succBits (firstFrame (convF (encodeE n es))) = encodeNat (N + 1) := by
      rw [h1]; simp [succBits]
    let sv₀ := padState pv (delimit (unaryN (encodeE n es)) ++ encodeNat 0) (delimit [])
    let se₀ := padState pe (delimit (bitEncode E) ++ encodeNat (N + 1)) []
    have hmv : (unaryN (encodeE n es)).length ≤ (bitEncode sv₀).length + 1 := by
      rw [length_bitEncode_bits]
      simp only [sv₀, padState, List.length_append, length_delimit]
      omega
    have hsv := run_vertices pv hpv (unaryN (encodeE n es)) 0 (delimit [])
      ((bitEncode sv₀).length + 1) hmv
    have hme : E.length ≤ (bitEncode se₀).length + 1 := by
      have hle : E.length ≤ (bitEncode E).length := by
        have h := length_le_length_flatten_delimit (E.map bitEncode)
        rw [List.length_map] at h
        exact h
      rw [length_bitEncode_bits]
      simp only [se₀, padState, List.length_append, length_delimit]
      omega
    have hse := run_edges pe hpe E (N + 1) [] ((bitEncode se₀).length + 1) hme
    have hvOut :
        afterFrame (afterFrame ((padStep pv vDone vStepW vEmit)^[(bitEncode sv₀).length + 1] sv₀)) =
          delimit [] ++ bitEncode ((List.range N).map vertexPoly) := by
      change afterFrame (afterFrame ((padStep pv vDone vStepW vEmit)^[(bitEncode sv₀).length + 1]
        (padState pv (delimit (unaryN (encodeE n es)) ++ encodeNat 0) (delimit [])))) = _
      rw [hsv]
      simp [padState, unaryN_encodeE, N]
    have heOut :
        afterFrame (afterFrame ((padStep pe eDone eStepW eEmit)^[(bitEncode se₀).length + 1] se₀)) =
          bitEncode (E.map edgePoly) := by
      change afterFrame (afterFrame ((padStep pe eDone eStepW eEmit)^[(bitEncode se₀).length + 1]
        (padState pe (delimit (bitEncode E) ++ encodeNat (N + 1)) []))) = _
      rw [hse]
      simp [padState]
    have heCnt :
        afterFrame (firstFrame ((padStep pe eDone eStepW eEmit)^[(bitEncode se₀).length + 1] se₀)) =
          encodeNat (1 + N + E.length) := by
      change afterFrame (firstFrame ((padStep pe eDone eStepW eEmit)^[(bitEncode se₀).length + 1]
        (padState pe (delimit (bitEncode E) ++ encodeNat (N + 1)) []))) = _
      rw [hse]
      simp only [padState, firstFrame_delimit, afterFrame_delimit, Nat.add_comm N 1]
    have hP : delimit [] ++ bitEncode ((List.range N).map vertexPoly) ++
        bitEncode (E.map edgePoly) = bitEncode (polys N E) := by
      rw [polys, bitEncode_cons,
        show bitEncode ([] : List (ℕ × List ℕ)) = [] from rfl,
        List.append_assoc, bitEncode_eq_flatMap, bitEncode_eq_flatMap, bitEncode_eq_flatMap,
        List.flatMap_append]
    have hrhs : bitEncode (fromGraph N E) =
        delimit (encodeNat 3) ++ (delimit (encodeNat (2 * N)) ++
          (delimit (bitEncode (polys N E)) ++ encodeNat (1 + N + E.length))) := by
      unfold fromGraph
      change delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode (2 * N)) ++
        (delimit (bitEncode (polys N E)) ++ bitEncode (1 + N + E.length))) = _
      simp only [BinaryNatEncoding.bitEncode_nat]
    dsimp only [f]
    rw [h2, hN1, h2N]
    change delimit (encodeNat 3) ++ (delimit (encodeNat (2 * N)) ++
      (delimit (afterFrame (afterFrame
          ((padStep pv vDone vStepW vEmit)^[(bitEncode sv₀).length + 1] sv₀)) ++
        afterFrame (afterFrame
          ((padStep pe eDone eStepW eEmit)^[(bitEncode se₀).length + 1] se₀))) ++
        afterFrame (firstFrame
          ((padStep pe eDone eStepW eEmit)^[(bitEncode se₀).length + 1] se₀)))) = _
    rw [hvOut, heOut, heCnt, hP, hrhs]

/-- **SAT reduces to SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q].** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM SATISFIABILITY OF QUADRATIC
EQUATIONS OVER GF[Q]; Håstad, Phillips and Safra (1993), Theorem 4.2. -/
public theorem satDec_polyManyOneRed_quadraticEquations :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticEquationsDec := by
  obtain ⟨f, hf, hfeq⟩ := poly_fromGraph_on_encodeE
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hwfT := wellFormed_target hr
  unfold GraphColoring.WellFormed target at hwfT
  dsimp only at hwfT
  have hwfQ : WellFormed (fromGraph (n + 3 * es.length) (gad n es)) :=
    wellFormed_fromGraph hwfT.1 hwfT.2
  have hfeas :
      QuadraticEquationsFeasible (fromGraph (n + 3 * es.length) (gad n es)) ↔
        (edgeGraph n es).Colorable 3 := by
    rw [feasible_fromGraph_iff (fun e he =>
      ⟨(hwfT.2 e he).1, (hwfT.2 e he).2.1, (hwfT.2 e he).2.2.1⟩)]
    exact colorable_target_iff hb
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, hfeq]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hr]
  simp only [quadraticEquationsDec, bitDecode_bitEncode, decide_eq_true_eq, hwfQ, true_and, hfeas]

end MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq

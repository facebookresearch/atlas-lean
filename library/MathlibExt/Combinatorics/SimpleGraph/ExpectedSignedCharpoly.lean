/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Algebra.BigOperators.Expect
import all MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial

/-!
# The Godsil–Gutman identity

Expand the characteristic polynomial by permutations. If a cycle is longer than two,
changing just one of its edge signs negates its product, so those terms cancel in pairs.
In a transposition each edge sign is used twice. The remaining permutations encode matchings.
-/

open Finset Polynomial
open scoped BigOperators

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Adjacency matrix of an edge signing.** Assign either sign to each edge of a simple graph.
The matrix over a ring has that sign in the two entries for the edge and zero at nonedges,
including the diagonal. The negative edges are those labelled true.

Source: A. Marcus, D. Spielman and N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
Graphs of All Degrees*, [§3, preceding Theorem 3.6, p. 6](https://arxiv.org/pdf/1304.4132v2#page=6).
The paper uses real entries; the same zero and unit signs define the matrix over any ring. -/
@[expose] public def EdgeLabeling.signAdjMatrix (s : G.EdgeLabeling Bool) (R : Type*) [Ring R]
    [DecidableRel G.Adj] : Matrix V V R := fun i j =>
  if h : G.Adj i j then (if s.get i j h then -1 else 1) else 0

namespace GodsilGutman

noncomputable section

variable [DecidableRel G.Adj]

-- Nonedges get factor one since their unsigned entry already vanishes off the diagonal.
private def factor (s : G.EdgeLabeling Bool) (i j : V) : ℚ[X] :=
  if h : G.Adj i j then (if s.get i j h then -1 else 1) else 1

private lemma factor_comm (s : G.EdgeLabeling Bool) (i j : V) : factor s i j = factor s j i := by
  by_cases h : G.Adj i j
  · simp only [factor, dite_eq_left h, dite_eq_left h.symm, EdgeLabeling.get_comm i j h.symm]
  · have h' : ¬G.Adj j i := fun e => h e.symm
    simp only [factor, dite_eq_right h, dite_eq_right h']

private lemma factor_sq (s : G.EdgeLabeling Bool) (i j : V) : factor s i j * factor s i j = 1 := by
  by_cases h : G.Adj i j
  · cases he : s.get i j h <;> simp [factor, h, he]
  · simp [factor, h]

variable [Fintype V] [DecidableEq V]

private abbrev liftPoly := Polynomial.mapRingHom (Int.castRingHom ℚ)

private lemma signed_entry (s : G.EdgeLabeling Bool) (i j : V) :
    (s.signAdjMatrix ℚ).charmatrix i j =
      factor s i j * liftPoly ((G.adjMatrix ℤ).charmatrix i j) := by
  by_cases hij : i = j
  · subst j; simp [Matrix.charmatrix_apply_eq, EdgeLabeling.signAdjMatrix, factor, liftPoly]
  rw [Matrix.charmatrix_apply_ne _ _ _ hij, charmatrix_adjMatrix_apply, ite_eq_right hij]
  by_cases h : G.Adj i j
  · cases he : s.get i j h <;> simp [EdgeLabeling.signAdjMatrix, factor, liftPoly, h, he]
  · simp [EdgeLabeling.signAdjMatrix, factor, liftPoly, h]

private def weight (s : G.EdgeLabeling Bool) (σ : Equiv.Perm V) := ∏ v, factor s (σ v) v

omit [DecidableEq V] in
private lemma weight_involution (s : G.EdgeLabeling Bool) (σ : Equiv.Perm V)
    (hi : ∀ v, σ (σ v) = v) : weight s σ = 1 := by
  apply prod_ninvolution σ
  · intro v
    rw [hi, factor_comm s v (σ v), factor_sq]
  · intro v hv he
    exact hv (by simp [he, factor])
  · simp
  · exact hi

private def toggle (e : G.edgeSet) (s : G.EdgeLabeling Bool) : G.EdgeLabeling Bool :=
  fun d => if d = e then !(s d) else s d

omit [Fintype V] [DecidableRel G.Adj] in
private lemma toggle_twice (e : G.edgeSet) (s : G.EdgeLabeling Bool) :
    toggle e (toggle e s) = s := by
  funext d
  by_cases h : d = e <;> simp [toggle, h]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma toggle_ne (e : G.edgeSet) (s : G.EdgeLabeling Bool) : toggle e s ≠ s := by
  intro h
  have := congrFun h e
  cases he : s e <;> simp [toggle, he] at this

private lemma weight_toggle (s : G.EdgeLabeling Bool) (σ : Equiv.Perm V) {v : V}
    (he : G.Adj (σ v) v) (hvv : σ (σ v) ≠ v) :
    weight (toggle ⟨s(σ v, v), he⟩ s) σ = -weight s σ := by
  let e : G.edgeSet := ⟨s(σ v, v), he⟩
  have hsame (w : V) (hw : w ≠ v) : factor (toggle e s) (σ w) w = factor s (σ w) w := by
    by_cases h : G.Adj (σ w) w
    · have hn : (⟨s(σ w, w), h⟩ : G.edgeSet) ≠ e := by
        intro eq
        rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with h' | ⟨h1, h2⟩
        · exact hw h'.2
        · exact hvv (h2 ▸ h1)
      simp only [factor, dite_eq_left h, EdgeLabeling.get, toggle, ite_eq_right hn]
      rfl
    · simp [factor, h]
  have hop : factor (toggle e s) (σ v) v = -factor s (σ v) v := by
    simp only [factor, dite_eq_left he, EdgeLabeling.get]
    change (if toggle e s e then (-1 : ℚ[X]) else 1) = -(if s e then -1 else 1)
    cases h : s e <;> simp [toggle, h]
  change (∏ w, factor (toggle e s) (σ w) w) = -(∏ w, factor s (σ w) w)
  rw [← mul_prod_erase univ _ (mem_univ v), ← mul_prod_erase univ (fun w => factor s (σ w) w)
    (mem_univ v), hop, neg_mul]
  congr 2
  exact prod_congr rfl fun w hw => hsame w (mem_erase.mp hw).1

private lemma mean_zero [Fintype G.edgeSet] (σ : Equiv.Perm V) (hs : ∀ v, σ v ≠ v → G.Adj v (σ v))
    (hi : ¬∀ v, σ (σ v) = v) : (𝔼 s : G.EdgeLabeling Bool, weight s σ) = 0 := by
  obtain ⟨v, hv⟩ := not_forall.mp hi
  have hadj := (hs v (fun e => hv (by rw [e, e]))).symm
  let e : G.edgeSet := ⟨s(σ v, v), hadj⟩
  rw [Finset.expect]
  suffices h : ∑ s : G.EdgeLabeling Bool, weight s σ = 0 by rw [h, smul_zero]
  exact sum_ninvolution (toggle e) (fun s => by rw [weight_toggle s σ hadj hv, add_neg_cancel])
    (fun s _ => toggle_ne e s) (fun _ => mem_univ _) (toggle_twice e)

private def unsignedTerm (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Equiv.Perm V) : ℤ[X] :=
  ((Equiv.Perm.sign σ : ℤ) : ℤ[X]) * ∏ v, (G.adjMatrix ℤ).charmatrix (σ v) v

private lemma signed_expansion (s : G.EdgeLabeling Bool) :
    (s.signAdjMatrix ℚ).charpoly =
      ∑ σ : Equiv.Perm V, weight s σ * liftPoly (unsignedTerm G σ) := by
  rw [Matrix.charpoly, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [signed_entry]
  rw [prod_mul_distrib, unsignedTerm, map_mul, map_prod]
  simp only [liftPoly, map_intCast]
  change ((Equiv.Perm.sign σ : ℤ) : ℚ[X]) * (_ * _) = _ * (_ * _)
  unfold weight
  ring

private lemma mean_term [Fintype G.edgeSet] (σ : Equiv.Perm V) :
    (𝔼 s : G.EdgeLabeling Bool, weight s σ * liftPoly (unsignedTerm G σ)) =
      if (∀ v, σ v ≠ v → G.Adj v (σ v)) ∧ (∀ v, σ (σ v) = v)
      then liftPoly (unsignedTerm G σ) else 0 := by
  rw [← Finset.expect_mul]
  by_cases hs : ∀ v, σ v ≠ v → G.Adj v (σ v)
  · by_cases hi : ∀ v, σ (σ v) = v
    · rw [ite_eq_left ⟨hs, hi⟩]
      simp_rw [weight_involution _ σ hi]
      simp
    · rw [mean_zero σ hs hi]; simp [hi]
  · simp [hs, unsignedTerm, prod_charmatrix_eq_zero hs]

end

end GodsilGutman

open GodsilGutman in
/-- **Expected characteristic polynomial of a signed adjacency matrix.** For a finite simple
graph $G$, give each edge one of the signs $+1$ and $-1$ independently with equal probability.
Over $\mathbb{Q}$ the mean of $\det(xI-A_s)$ over these signings equals the matching polynomial
of $G$.

Source: A. Marcus, D. Spielman and N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
Graphs of All Degrees*, [Theorem 3.6, p. 6](https://arxiv.org/pdf/1304.4132v2#page=6),
restating Corollary 2.2 of Godsil and Gutman. -/
public theorem expected_signAdjMatrix_charpoly_eq_matchingPolynomial [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] :
    (𝔼 s : G.EdgeLabeling Bool, (s.signAdjMatrix ℚ).charpoly) =
      G.matchingPolynomial.map (Int.castRingHom ℚ) := by
  classical
  simp_rw [signed_expansion]
  rw [expect_sum_comm]
  simp_rw [mean_term]
  rw [← sum_filter]
  change (∑ σ ∈ _, liftPoly (unsignedTerm G σ)) = liftPoly G.matchingPolynomial
  rw [← map_sum, ← involution_sum_eq_matchingPolynomial (G := G)]
  rfl

end SimpleGraph

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MatchingPathIdentity
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SimpleGraph Finset Polynomial Matrix

-- Two opposite vertices of the square are connected by two simple paths, but
-- their deletion difference vanishes at zero. The equality criterion forces
-- the residual polynomial to vanish separately for every such path.
private abbrev squareG := fromRel (fun i j : Fin 4 => i.val % 2 ≠ j.val % 2)
private noncomputable abbrev m0 (s : Finset (Fin 4)) :=
  ((squareG.induce (s : Set (Fin 4))).matchingPolynomial).eval 0
private def tab (s : Finset (Fin 4)) : ℤ :=
  if s.card = 0 then 1 else if s.card = 4 then 2 else
    if s.card = 2 ∧ ∃ i ∈ s, ∃ j ∈ s, squareG.Adj i j then -1 else 0

private lemma atZero (s : Finset (Fin 4)) : m0 s = tab s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have c : Fintype.card ↥((∅ : Finset (Fin 4)) : Set (Fin 4)) = 0 := by simp
      simp only [m0, matchingPolynomial, c, show 0/2+1 = 1 by decide, sum_range_one,
        card_isMatching_ncard_edgeSet_zero]; norm_num [tab]
    have test : ∀ (s : Finset (Fin 4)) (v : Fin 4), v ∈ s →
        -(∑ w ∈ s.filter (squareG.Adj v), tab ((s.erase v).erase w)) = tab s := by decide +kernel
    have recu := congrArg (Polynomial.eval 0) (squareG.matchingPolynomial_induce_erase hv)
    simp only [eval_sub, eval_mul, eval_X, zero_mul, zero_sub, eval_finsetSum] at recu
    change m0 s = -(∑ w ∈ s.filter (squareG.Adj v), m0 ((s.erase v).erase w)) at recu
    rw [recu]; refine (congrArg Neg.neg (sum_congr rfl (fun w _ => ih _ ?_))).trans (test _ _ hv)
    exact Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hv)

private lemma realZero (s : Finset (Fin 4)) :
    ((squareG.induce (s : Set (Fin 4))).matchingPolynomial).eval₂ (Int.castRingHom ℝ) 0 =
      (tab s : ℝ) := by
  rw [← atZero]
  change _ = Int.castRingHom ℝ
    (Polynomial.eval 0 (squareG.induce (s : Set (Fin 4))).matchingPolynomial)
  simpa only [map_zero] using
    Polynomial.eval₂_at_apply (p := (squareG.induce (s : Set (Fin 4))).matchingPolynomial)
      (Int.castRingHom ℝ) (0 : ℤ)

open Classical in
example : (∃ p q : squareG.Path 0 2, p.val.support ≠ q.val.support) ∧
    (∀ p : squareG.Path 0 2, m0 (univ \ p.val.support.toFinset) = 0) ∧
    m0 (univ.erase 0) * m0 (univ.erase 1) - m0 univ * m0 ((univ.erase 0).erase 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · let p : squareG.Path 0 2 := ⟨.cons (v := 1) (by decide) (.cons (by decide) .nil),
        by apply Walk.IsPath.mk'; simp only [Walk.support_cons, Walk.support_nil]; decide⟩
    let q : squareG.Path 0 2 := ⟨.cons (v := 3) (by decide) (.cons (by decide) .nil),
        by apply Walk.IsPath.mk'; simp only [Walk.support_cons, Walk.support_nil]; decide⟩
    exact ⟨p, q, by decide⟩
  · have h :=
      squareG.matchingPolynomial_path_inequality univ (mem_univ 0) (mem_univ 2) (by decide) 0
    have eq := h.2.mp (by
      simp only [realZero]
      norm_num [show tab (univ.erase 0) = 0 by decide, show tab (univ.erase 2) = 0 by decide,
        show tab ((univ.erase 0).erase 2) = 0 by decide])
    intro p; have val := eq p (fun _ _ => mem_univ _); simp only [realZero] at val
    rw [atZero]; exact_mod_cast val
  · simp only [atZero]; decide +kernel

-- Summing the actual squared path-deletion values for adjacent endpoints at 0
-- gives 2, in contrast to the vanishing sum for opposite endpoints.
open Classical in
example : (∑ p : {p : squareG.Path 0 1 // ∀ x ∈ p.val.support, x ∈ (univ : Finset (Fin 4))},
    m0 (univ \ p.val.val.support.toFinset)^2) = 2 := by
  classical
  have h := congrArg (Polynomial.eval (0 : ℤ)) (squareG.matchingPolynomial_path_identity
    univ (mem_univ 0) (mem_univ 1) (by decide))
  dsimp only at h; simp only [eval_sub, eval_mul, eval_finsetSum, eval_pow] at h
  change m0 (univ.erase 0) * m0 (univ.erase 1) - m0 univ * m0 ((univ.erase 0).erase 1) = _ at h
  have two : m0 (univ.erase 0) * m0 (univ.erase 1) - m0 univ * m0 ((univ.erase 0).erase 1) = 2 := by
    simp only [atZero]; decide +kernel
  refine Eq.trans ?_ (h.symm.trans two)
  apply Finset.sum_congr _ (fun _ _ => rfl); ext; simp

-- The star K₁, ₃ has a zero root of multiplicity two, attaining the bound from
-- its three-vertex path 1-0-2 and singleton 3. Thus a one-path improvement
-- would be false even for a connected tree.
private abbrev star₄ := starGraph (0 : Fin 4)
private def endpoints : Bool → Fin 4 × Fin 4 | false => (1, 2) | true => (3, 3)
private def cover : ∀ b : Bool, star₄.Path (endpoints b).1 (endpoints b).2
  | false => ⟨.cons (by decide) (.cons (by decide : star₄.Adj 0 2) .nil),
      by apply Walk.IsPath.mk'; simp only [endpoints]; decide⟩
  | true => Path.nil

private lemma starPoly : star₄.matchingPolynomial = X^4 - 3*X^2 := by
  rw [(isAcyclic_starGraph _).matchingPolynomial_eq_charpoly, Matrix.charpoly, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, charmatrix_apply, adjMatrix_apply, Matrix.submatrix_apply,
    Fin.succAbove]; norm_num; ring

example : (star₄.matchingPolynomial.map (Int.castRingHom ℝ)).rootMultiplicity 0 = 2 ∧
    (∀ a : ℝ, (star₄.matchingPolynomial.map (Int.castRingHom ℝ)).rootMultiplicity a ≤ 2) := by
  constructor
  · rw [starPoly]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat]
    rw [show (X^4 - 3*X^2 : ℝ[X]) = X^2 * (X^2 - 3) by ring, rootMultiplicity_mul]
    · have q : rootMultiplicity 0 (X^2-3 : ℝ[X]) = 0 :=
        rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot])
      rw [q, add_zero,← sub_zero (X : ℝ[X]),← C_0, rootMultiplicity_X_sub_C_pow]
    · exact mul_ne_zero (by simp) (fun h => by
        have := congrArg (Polynomial.eval 0) h; norm_num at this)
  · intro a; exact (star₄.matchingMultiplicity_le_path_cover _ _ cover (by
      intro i j h; cases i <;> cases j <;> first | exact (h rfl).elim | decide +kernel)
      (by intro x; fin_cases x <;> first | exact ⟨false, by decide⟩ | exact ⟨true, by decide⟩)
      a).trans_eq
        (by decide)

-- The triangle has a chord of this spanning path; being an induced path is
-- not required by the no-repeated-complex-roots theorem.
example : (((⊤ : SimpleGraph (Fin 3)).matchingPolynomial.map (Int.castRingHom ℂ)).roots).Nodup := by
  let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 2 := .cons (v := 1) (by decide) (.cons (by decide) .nil)
  apply matchingPolynomial_nodup_of_hamiltonian _ (p := p)
  change ∀ i : Fin 3, [0, 1, 2].count i = 1; decide +kernel

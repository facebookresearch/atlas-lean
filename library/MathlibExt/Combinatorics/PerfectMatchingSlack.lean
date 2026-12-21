/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MatchingPolytope
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Nat.Find

/-!
# The unshifted perfect-matching slack matrix

The columns are perfect matchings of a complete graph. The rows record edge
incidence and odd-cut slack. Every odd cut meets a perfect matching: otherwise
the matching restricts to a perfect matching on the odd side, which would have
even cardinality. Diagonal factors give a finite-order factorization, so the
least strictly positive order is attained.

## References

* OpenAI, *Exponential PSD rank of positively shifted matching matrices*,
  October 5, 2026, equation (1.1) and §1.1 (the unshifted matrix with edge rows).
-/

public section

namespace MathlibExt.Combinatorics.PerfectMatchingSlack

open SimpleGraph

/-- A perfect matching of the complete graph on `Fin n`. -/
abbrev PerfectMatching (n : ℕ) :=
  {M : (completeGraph (Fin n)).Subgraph // M.IsPerfectMatching}

/-- The rows consist of all edges and all odd vertex subsets, including singleton cuts. -/
abbrev SlackRow (n : ℕ) :=
  (completeGraph (Fin n)).edgeSet ⊕ {U : Finset (Fin n) // Odd U.card}

/-- An unordered edge has one endpoint in the cut and the other outside it. -/
def Crosses {V : Type*} (U : Set V) (e : Sym2 V) : Prop :=
  (∃ v ∈ e, v ∈ U) ∧ ∃ w ∈ e, w ∉ U

/-- An unordered pair crosses precisely when its endpoints are on opposite sides. -/
theorem crosses_mk {V : Type*} (U : Set V) (v w : V) :
    Crosses U s(v, w) ↔ (v ∈ U ∧ w ∉ U) ∨ (w ∈ U ∧ v ∉ U) := by
  classical
  by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;>
    simp [Crosses, Sym2.mem_iff, or_and_right, exists_or, hv, hw]

/-- Number of matching edges crossing the cut of `U`; an edge is counted once. -/
noncomputable def crossingCount {n : ℕ} (U : Finset (Fin n)) (M : PerfectMatching n) : ℕ := by
  classical
  exact (M.val.edgeSet.toFinset.filter (Crosses (U : Set (Fin n)))).card

open Classical in
/-- Crossing counts are cardinalities of the filtered matching edge set. -/
theorem crossingCount_eq_card {n : ℕ} (U : Finset (Fin n)) (M : PerfectMatching n) :
    crossingCount U M = (M.val.edgeSet.toFinset.filter (Crosses (U : Set (Fin n)))).card := by
  rw [crossingCount]

/-- An odd vertex subset cannot be closed under a perfect matching. -/
theorem one_le_crossingCount {n : ℕ} {U : Finset (Fin n)} (hU : Odd U.card)
    (M : PerfectMatching n) : 1 ≤ crossingCount U M := by
  classical
  by_contra! hz
  have hzero : crossingCount U M = 0 := by omega
  let H := M.val.spanningCoe.induce (U : Set (Fin n))
  have hm : (⊤ : H.Subgraph).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨w, hvw, huniq⟩ := Subgraph.isPerfectMatching_iff.mp M.property v.val
    have hw : w ∈ U := by
      by_contra hout
      have he : s(v.val, w) ∈ M.val.edgeSet.toFinset.filter (Crosses (U : Set (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Subgraph.mem_edgeSet.mpr hvw), ?_⟩
        exact ⟨⟨v.val, Sym2.mem_iff.mpr (Or.inl rfl), v.property⟩,
          ⟨w, Sym2.mem_iff.mpr (Or.inr rfl), hout⟩⟩
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨_, he⟩)) hzero
    refine ⟨⟨w, hw⟩, ?_, ?_⟩
    · exact hvw
    · intro u hu
      exact Subtype.ext (huniq u.val hu)
  exact (Nat.not_even_iff_odd.mpr hU) (by simpa [H] using hm.even_card)

/-- Edge rows record incidence; odd-cut rows subtract one from the crossing count. -/
noncomputable def slack {n : ℕ} (row : SlackRow n) (M : PerfectMatching n) : ℝ :=
  match row with
  | .inl e => MatchingPolytopeWanted.edgeIncidence (completeGraph (Fin n)) M.val e
  | .inr U => (crossingCount U.val M : ℝ) - 1

/-- An edge row evaluates to the indicator of that edge in the matching. -/
theorem slack_inl {n : ℕ} (e : (completeGraph (Fin n)).edgeSet) (M : PerfectMatching n) :
    slack (.inl e) M = MatchingPolytopeWanted.edgeIncidence (completeGraph (Fin n)) M.val e := by
  rw [slack]

/-- An odd-cut row uses the real difference, not truncated subtraction. -/
theorem slack_inr {n : ℕ} (U : {U : Finset (Fin n) // Odd U.card}) (M : PerfectMatching n) :
    slack (.inr U) M = (crossingCount U.val M : ℝ) - 1 := by
  rw [slack]

/-- Every unshifted slack entry is nonnegative. -/
theorem slack_nonneg {n : ℕ} (row : SlackRow n) (M : PerfectMatching n) : 0 ≤ slack row M := by
  classical
  cases row with
  | inl e =>
    change 0 ≤ MatchingPolytopeWanted.edgeIncidence (completeGraph (Fin n)) M.val e
    unfold MatchingPolytopeWanted.edgeIncidence
    split <;> norm_num
  | inr U =>
    exact sub_nonneg.mpr (by exact_mod_cast one_le_crossingCount U.property M)

/-- A real PSD factorization of the unshifted slack matrix of order `r`. The factors
have no symmetry constraints beyond being positive semidefinite. -/
@[expose] def HasFactorization (n r : ℕ) : Prop :=
  ∃ (rowFactor : SlackRow n → Matrix (Fin r) (Fin r) ℝ)
    (columnFactor : PerfectMatching n → Matrix (Fin r) (Fin r) ℝ),
    (∀ i, (rowFactor i).PosSemidef) ∧ (∀ M, (columnFactor M).PosSemidef) ∧
      ∀ i M, Matrix.trace (rowFactor i * columnFactor M) = slack i M

/-- The unshifted slack matrix has a real PSD factorization of some positive order, even when it
has no rows. -/
theorem exists_positive_factorization (n : ℕ) : ∃ r : ℕ, 0 < r ∧ HasFactorization n r := by
  classical
  let code := Fintype.equivFin (Option (SlackRow n))
  let row (i : SlackRow n) (j : Fin (Fintype.card (Option (SlackRow n)))) : ℝ :=
    if j = code (some i) then 1 else 0
  let col (M : PerfectMatching n) (j : Fin (Fintype.card (Option (SlackRow n)))) : ℝ :=
    (code.symm j).elim 0 (fun i => slack i M)
  refine ⟨_, Fintype.card_pos, fun i => Matrix.diagonal (row i),
    fun M => Matrix.diagonal (col M), ?_, ?_, ?_⟩
  · intro i
    apply Matrix.PosSemidef.diagonal
    intro j
    simp [row, apply_ite]
  · intro M
    apply Matrix.PosSemidef.diagonal
    intro j
    unfold col
    cases code.symm j with
    | none => exact le_rfl
    | some i => exact slack_nonneg i M
  · intro i M
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Finset.sum_eq_single (code (some i))]
    · simp [row, col]
    · intro j _ hj
      simp [row, hj]
    · simp

/-- The least strictly positive order of a real PSD factorization of the slack matrix. -/
noncomputable def psdRank (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_positive_factorization n)

/-- The least positive order is attained. -/
theorem psdRank_spec (n : ℕ) : 0 < psdRank n ∧ HasFactorization n (psdRank n) := by
  classical
  unfold psdRank
  exact Nat.find_spec (exists_positive_factorization n)

/-- Every positive order of a factorization bounds the PSD rank from above. -/
theorem psdRank_le {n r : ℕ} (hr : 0 < r) (h : HasFactorization n r) : psdRank n ≤ r := by
  classical
  unfold psdRank
  exact Nat.find_min' (exists_positive_factorization n) ⟨hr, h⟩

end MathlibExt.Combinatorics.PerfectMatchingSlack

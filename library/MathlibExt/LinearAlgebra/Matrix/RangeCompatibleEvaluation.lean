/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fin.Basic

/-!
# Range-compatible additive maps on a full matrix space

Additivity reduces evaluation to matrices supported on a single entry. For each column, a test
matrix supported on two different rows forces the same right coefficient at every entry in
that column. The vector of these coefficients works for every input matrix.
-/

open Matrix Finset Function

namespace CompatibleEvaluation

variable {D : Type*} [Semiring D] {n p : ℕ}
variable (F : Matrix (Fin n) (Fin p) D →+ (Fin n → D))
variable (hF : ∀ M, F M ∈ Set.range M.mulVec)
include hF

private lemma supported_image (i : Fin n) (j : Fin p) (a : D) :
    F (single i j a) = Pi.single i (F (single i j a) i) := by
  obtain ⟨w, hw⟩ := hF (single i j a)
  rw [← hw, single_mulVec]
  ext u
  by_cases h : u = i
  · subst u; simp
  · simp [h]

/- In one column, comparing two distinct rows forces the coefficient read at the unit entry
to determine the output at the arbitrary entry. -/
private lemma two_rows {i l : Fin n} (hil : i ≠ l) (j : Fin p) (a : D) :
    F (single i j a) i = a * F (single l j 1) l := by
  obtain ⟨w, hw⟩ := hF (single i j a + single l j 1)
  rw [add_mulVec, map_add] at hw
  have from_i := congrFun hw i
  have from_l := congrFun hw l
  rw [supported_image F hF l j 1] at from_i
  rw [supported_image F hF i j a] at from_l
  have hi : a * w j = F (single i j a) i := by
    simpa [single_mulVec, hil, Ne.symm hil] using from_i
  have hl : w j = F (single l j 1) l := by
    simpa [single_mulVec, hil, Ne.symm hil] using from_l
  rw [← hl, hi]

end CompatibleEvaluation

open CompatibleEvaluation in
/-- **Range-compatible additive maps are evaluations at a fixed vector.** Let $D$ be a division
ring, $n\ge 2$, and let $F$ be an additive map from $n$-by-$p$ matrices to $D^n$. If $F(M)$ lies
in the image of $M$ for every matrix $M$, then there is a single $x\in D^p$ such that $F(M)=Mx$
for every $M$. In particular, the coefficients multiply the columns on the right.

Source: C. de Seguins Pazzis, *The Flanders theorem over division rings*, Linear Algebra Appl.
493 (2016), 313–322 ([DOI](https://doi.org/10.1016/j.laa.2015.11.022)),
[§2.2, Proposition 5, pp. 5–6 of arXiv:1504.01986v1](https://arxiv.org/pdf/1504.01986v1#page=5).
The paper's proof of Proposition 5 does not use its standing assumption that $D$ is
finite-dimensional over a central subfield, and the statement here omits that assumption. -/
public theorem Matrix.exists_mulVec_of_addHom_mem_range {D : Type*} [DivisionRing D] {n p : ℕ}
    (hn : 2 ≤ n) (F : Matrix (Fin n) (Fin p) D →+ (Fin n → D))
    (hF : ∀ M, F M ∈ Set.range M.mulVec) : ∃ x : Fin p → D, ∀ M, F M = M *ᵥ x := by
  classical
  let o : Fin n := ⟨0, by omega⟩
  let x (j : Fin p) := F (single o j 1) o
  have hu (i : Fin n) (j : Fin p) : F (single i j 1) i = x j := by
    obtain rfl | hi := eq_or_ne i o
    · rfl
    · simpa [x] using two_rows F hF hi j 1
  have hall (i : Fin n) (j : Fin p) (a : D) : F (single i j a) = single i j a *ᵥ x := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨l, hl⟩ := exists_ne i
    have hv : F (single i j a) i = a * x j := (two_rows F hF (Ne.symm hl) j a).trans (by rw [hu])
    rw [supported_image F hF i j a, hv, single_mulVec]
    rfl
  refine ⟨x, fun M ↦ ?_⟩
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, hall]
  conv_rhs => rw [matrix_eq_sum_single M]
  simp only [Matrix.sum_mulVec]

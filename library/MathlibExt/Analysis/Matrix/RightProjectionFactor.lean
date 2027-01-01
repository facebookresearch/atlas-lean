/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Right orthogonal projection factors

A fixed matrix $B$ agrees with $A$ on the projection range and $A$ vanishes on its
orthogonal complement. These conditions put a lower and an upper bound on that range.
-/

open LinearMap

namespace Matrix.RightProjectionFactor

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private noncomputable abbrev ran {a b : Type*} [Fintype b] [DecidableEq b] (A : Matrix a b ℂ) :=
  A.toEuclideanLin.range

private noncomputable def proj (S : Submodule ℂ (EuclideanSpace ℂ n)) : Matrix n n ℂ :=
  (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm S.starProjection

private lemma proj_star (S : Submodule ℂ (EuclideanSpace ℂ n)) : IsStarProjection (proj S) :=
  (isStarProjection_starProjection (U := S)).map (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm

private lemma proj_range (S : Submodule ℂ (EuclideanSpace ℂ n)) : ran (proj S) = S := by
  change ((toEuclideanCLM (n := n) (𝕜 := ℂ)) (proj S)).range = S
  rw [proj, StarAlgEquiv.apply_symm_apply, Submodule.range_starProjection]

private lemma proj_of_range (P : Matrix n n ℂ) (hp : IsStarProjection P) : proj (ran P) = P := by
  have hc := hp.map (toEuclideanCLM (n := n) (𝕜 := ℂ))
  obtain ⟨_, e⟩ := isStarProjection_iff_eq_starProjection_range.mp hc
  exact (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm_apply_eq.mpr e.symm

omit [Fintype m] [DecidableEq m] in
private lemma range_le_ker {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix m n ℂ)
    (C : Matrix n k ℂ) : ran C ≤ A.toEuclideanLin.ker ↔ A * C = 0 := by
  rw [range_le_ker_iff, ← toLpLin_mul_same]; exact map_eq_zero_iff _ toEuclideanLin.injective

private lemma fixed {k : Type*} [Fintype k] [DecidableEq k] (P : Matrix n n ℂ)
    (hp : IsStarProjection P) (C : Matrix n k ℂ) : ran C ≤ ran P ↔ P * C = C := by
  constructor
  · intro h; apply toEuclideanLin.injective; rw [toLpLin_mul_same]; ext1 z
    obtain ⟨w, hw⟩ := h (LinearMap.mem_range_self C.toEuclideanLin z)
    have e := congrArg (fun Q : Matrix n n ℂ ↦ Q.toEuclideanLin w) hp.isIdempotentElem.eq
    rw [toLpLin_mul_same] at e
    change P.toEuclideanLin (C.toEuclideanLin z) = C.toEuclideanLin z
    rw [← hw]; exact e
  · intro e
    calc ran C = ran (P * C) := congrArg ran e.symm
         _ ≤ ran P := by rw [ran, toLpLin_mul_same]; exact range_comp_le_range ..

private lemma classify (A B : Matrix m n ℂ) (P : Matrix n n ℂ) (hp : IsStarProjection P) :
    A = B * P ↔ ran Aᴴ ≤ ran P ∧ ran P ≤ (B - A).toEuclideanLin.ker := by
  rw [fixed P hp, range_le_ker, Matrix.sub_mul, sub_eq_zero]
  have herm : Pᴴ = P := hp.isSelfAdjoint
  have adj : P * Aᴴ = Aᴴ ↔ A * P = A := by
    constructor <;> intro e <;> have h := congrArg conjTranspose e <;> simpa [herm] using h
  rw [adj]; constructor
  · intro h
    have e : A * P = A := by rw [h, Matrix.mul_assoc, hp.isIdempotentElem.eq]
    exact ⟨e, h.symm.trans e.symm⟩
  · rintro ⟨e, h⟩; exact e.symm.trans h.symm

private lemma allowed (A B : Matrix m n ℂ) :
    ran Aᴴ ≤ (B - A).toEuclideanLin.ker ↔ A * Aᴴ = B * Aᴴ := by
  rw [range_le_ker, Matrix.sub_mul, sub_eq_zero, eq_comm]

/-- **A right orthogonal projection factor exists exactly when a Gram identity holds.**

For complex matrices $A,B$ of the same rectangular shape, there is an orthogonal projection
$P$ on their common domain with $A=BP$ if and only if $AA^*=BA^*$. Moreover, a given
orthogonal projection solves the equation exactly when its range satisfies

$$\operatorname{ran} A^*\ \subseteq\ \operatorname{ran} P\ \subseteq\ \ker(B-A).$$

Every subspace in this interval occurs: the orthogonal projection onto that subspace is
a solution. In particular, the two endpoints give solutions whenever the interval is nonempty.

Source: J. Bhattacharjee and J. Sarkar, *Products of two orthogonal projections*, to appear in
the Journal of Operator Theory, read in
[arXiv:2411.01831v4](https://arxiv.org/pdf/2411.01831v4#page=5), Proposition 2.4, p. 5.
Bhattacharjee and Sarkar attribute the existence criterion in Proposition 2.4, p. 5, to
Z. Sebestyén, *Characterization of subprojection suboperators*, [21, Corollary 2]
(as attributed, not read).
The proposition treats operators on one Hilbert space and its proof uses the projection
onto the closure of the adjoint range. The rectangular matrix formulation and the full
classification of solution ranges are derived here. -/
public theorem criterion_and_ranges (A B : Matrix m n ℂ) :
    let L := Aᴴ.toEuclideanLin.range
    let H := (B - A).toEuclideanLin.ker
    ((∃ P : Matrix n n ℂ, IsStarProjection P ∧ A = B * P) ↔ A * Aᴴ = B * Aᴴ) ∧
      (∀ P : Matrix n n ℂ, IsStarProjection P →
        (A = B * P ↔ L ≤ P.toEuclideanLin.range ∧ P.toEuclideanLin.range ≤ H)) ∧
      (∀ S : Submodule ℂ (EuclideanSpace ℂ n),
        (∃ P : Matrix n n ℂ, IsStarProjection P ∧ A = B * P ∧ P.toEuclideanLin.range = S) ↔
          L ≤ S ∧ S ≤ H) := by
  refine ⟨?_, classify A B, ?_⟩
  · rw [← allowed]; constructor
    · rintro ⟨P, hp, e⟩; obtain ⟨l, h⟩ := (classify A B P hp).mp e; exact l.trans h
    · intro h
      refine ⟨proj (ran Aᴴ), proj_star _, (classify _ _ _ (proj_star _)).mpr ?_⟩
      rw [proj_range]; exact ⟨le_rfl, h⟩
  · intro S; constructor
    · rintro ⟨P, hp, e, rfl⟩; exact (classify A B P hp).mp e
    · intro h; refine ⟨proj S, proj_star _, (classify _ _ _ (proj_star _)).mpr ?_, proj_range _⟩
      rwa [proj_range]

/-- **A right orthogonal projection factor is unique exactly when the range bounds coincide.**

For complex matrices $A,B$ of the same shape, there is exactly one self-adjoint idempotent
$P$ with $A=BP$ if and only if the range of $A^*$ equals the kernel of $B-A$. No separate
existence hypothesis is needed: equality makes the common subspace a solution range.

Source: derived here from the solution-range classification extending J. Bhattacharjee
and J. Sarkar, *Products of two orthogonal projections*, to appear in
the Journal of Operator Theory, read in
[arXiv:2411.01831v4](https://arxiv.org/pdf/2411.01831v4#page=5), Proposition 2.4, p. 5.
Bhattacharjee and Sarkar attribute the existence criterion in Proposition 2.4, p. 5, to
Z. Sebestyén, *Characterization of subprojection suboperators*, [21, Corollary 2]
(as attributed, not read).
The proposition states the existence criterion, not the uniqueness criterion. -/
public theorem existsUnique_iff (A B : Matrix m n ℂ) :
    (∃! P : Matrix n n ℂ, IsStarProjection P ∧ A = B * P) ↔
      Aᴴ.toEuclideanLin.range = (B - A).toEuclideanLin.ker := by
  let L := ran Aᴴ; let H := (B - A).toEuclideanLin.ker
  obtain ⟨_, _, interval⟩ := criterion_and_ranges A B
  constructor
  · rintro ⟨P, ⟨hp, e⟩, uniq⟩; obtain ⟨l, h⟩ := (classify A B P hp).mp e
    obtain ⟨Q, hq, q, lo⟩ := (interval L).mpr ⟨le_rfl, l.trans h⟩
    obtain ⟨R, hr, r, hi⟩ := (interval H).mpr ⟨l.trans h, le_rfl⟩
    exact lo.symm.trans ((congrArg ran ((uniq Q ⟨hq, q⟩).trans (uniq R ⟨hr, r⟩).symm)).trans hi)
  · intro eq; obtain ⟨P, hp, e, r⟩ := (interval L).mpr ⟨le_rfl, eq.le⟩
    refine ⟨P, ⟨hp, e⟩, ?_⟩; rintro Q ⟨hq, q⟩
    obtain ⟨l, h⟩ := (classify A B Q hq).mp q
    have same : ran Q = ran P := (le_antisymm (h.trans eq.ge) l).trans r.symm
    rw [← proj_of_range Q hq, ← proj_of_range P hp, same]

end Matrix.RightProjectionFactor

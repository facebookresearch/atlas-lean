/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.WellQuasiOrder
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import MathlibExt.RingTheory.Frobenius.Abelian
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Finiteness of abelian spoke graphs with at least four arms (for each fixed number of arms N ≥ 4)

For each `N ≥ 4`, `abelianSpokeTuplesFiniteManyArms_holds` proves that only finitely many
positive arm-length tuples give a spoke graph whose squared norm generates an abelian extension
of `ℚ`.

The adjacency matrix has at most one eigenvalue above two, so every conjugate of the squared norm
other than the squared norm itself lies in `[0, 4]`. Frobenius congruences and a discriminant
estimate bound the degree of the squared norm in terms of `N`. Its minimal polynomial then has
bounded integer coefficients. Each possible norm occurs for finitely many tuples by strict
monotonicity under arm extension and Dickson’s lemma.

Source: AimPL, Classifying fusion categories, Problem 4.2 (N. Snyder).
F. Calegari and Z. Guo, Abelian spiders and real cyclotomic integers,
Trans. Amer. Math. Soc. 370 (2018), no. 9, 6515–6533, Theorem 1.1, arXiv:1502.00035.


## Attribution
Source: AimPL: Classifying fusion categories, Problem 4.2 (N. Snyder),
http://aimpl.org/fusioncat/4/. UnsolvedMath record UM-20003243 (`AIM-OTHER-0050`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.AbelianSpokeGraphFinitenessAIMOtherProblem50Wanted

/-- The vertices of the spoke graph with arms of lengths `ℓ₀, …, ℓ_{N-1}`: the centre `none` and,
for `j < ℓᵢ`, the vertex `some ⟨i, j⟩` at distance `j + 1` from the centre on arm `i`. -/
abbrev SpokeVertex {N : ℕ} (ℓ : Fin N → ℕ) := Option (Σ i : Fin N, Fin (ℓ i))

/-- The adjacency matrix of the spoke graph: the centre is adjacent to the first vertex of every
arm, and consecutive vertices of an arm are adjacent. -/
def spokeAdjMatrix {N : ℕ} (ℓ : Fin N → ℕ) : Matrix (SpokeVertex ℓ) (SpokeVertex ℓ) ℝ :=
  Matrix.of fun u v =>
    match u, v with
    | none, none => 0
    | none, some w => if w.2.val = 0 then 1 else 0
    | some w, none => if w.2.val = 0 then 1 else 0
    | some w, some w' =>
      if w.1 = w'.1 ∧ (w.2.val + 1 = w'.2.val ∨ w'.2.val + 1 = w.2.val) then 1 else 0

/-- The norm `λ` of the spoke graph: the largest real eigenvalue of its adjacency matrix (its
Perron-Frobenius eigenvalue). -/
noncomputable def spokeNorm {N : ℕ} (ℓ : Fin N → ℕ) : ℝ :=
  sSup {μ : ℝ | ∃ v : SpokeVertex ℓ → ℝ, v ≠ 0 ∧ (spokeAdjMatrix ℓ).mulVec v = μ • v}

/-- The `N`-tuples of positive arm lengths whose spoke graph has abelian norm squared: `ℚ(λ²)` is an
abelian Galois extension of `ℚ` (equivalently, by Kronecker-Weber, `λ²` is cyclotomic). -/
def abelianSpokeTuples (N : ℕ) : Set (Fin N → ℕ) :=
  {ℓ | (∀ i, 1 ≤ ℓ i) ∧
    IsAbelianGalois ℚ (IntermediateField.adjoin ℚ ({spokeNorm ℓ ^ 2} : Set ℝ))}

/-- AimPL Classifying fusion categories, Problem 4.2, for `N ≥ 4` arms, as a claim: only finitely
many `N`-tuples of arm lengths give a spoke graph with cyclotomic (abelian) norm squared. -/
def abelianSpokeTuplesFiniteManyArms : Prop :=
  ∀ N : ℕ, 4 ≤ N → (abelianSpokeTuples N).Finite

open Matrix

private lemma spoke_nonneg {N : ℕ} (ℓ : Fin N → ℕ) (u v : SpokeVertex ℓ) :
    0 ≤ spokeAdjMatrix ℓ u v := by
  cases u <;> cases v <;> simp only [spokeAdjMatrix, Matrix.of_apply] <;>
    first | exact le_rfl | (split <;> norm_num)

private lemma spoke_symm {N : ℕ} (ℓ : Fin N → ℕ) : (spokeAdjMatrix ℓ).IsSymm := by
  ext u v
  cases u <;> cases v <;>
    simp [spokeAdjMatrix, eq_comm, or_comm]

private lemma spoke_irreducible {N : ℕ} (ℓ : Fin N → ℕ) (hN : 0 < N)
    (hℓ : ∀ i, 1 ≤ ℓ i) : (spokeAdjMatrix ℓ).IsIrreducible := by
  let instSpokeQuiver : Quiver (SpokeVertex ℓ) := (spokeAdjMatrix ℓ).toQuiver
  have edge {u v : SpokeVertex ℓ} (h : 0 < spokeAdjMatrix ℓ u v) : u ⟶ v := ⟨h⟩
  have reverseEdge {u v : SpokeVertex ℓ} (h : u ⟶ v) : v ⟶ u := by
    have hs : spokeAdjMatrix ℓ v u = spokeAdjMatrix ℓ u v :=
      congr_fun (congr_fun (spoke_symm ℓ) u) v
    exact edge (hs.symm ▸ h.down)
  have routes (i : Fin N) (n : ℕ) (hn : n < ℓ i) :
      ∃ (p : Quiver.Path (none : SpokeVertex ℓ) (some ⟨i, ⟨n, hn⟩⟩))
        (q : Quiver.Path (some ⟨i, ⟨n, hn⟩⟩ : SpokeVertex ℓ) none),
        0 < p.length ∧ 0 < q.length := by
    induction n with
    | zero =>
      have e : (none : SpokeVertex ℓ) ⟶ some ⟨i, ⟨0, hn⟩⟩ := edge (by
        simp [spokeAdjMatrix])
      exact ⟨.cons .nil e, .cons .nil (reverseEdge e), by simp, by simp⟩
    | succ n ih =>
      have hn' : n < ℓ i := Nat.lt_of_succ_lt hn
      obtain ⟨p, q, _, _⟩ := ih hn'
      have e : (some ⟨i, ⟨n, hn'⟩⟩ : SpokeVertex ℓ) ⟶ some ⟨i, ⟨n + 1, hn⟩⟩ :=
        edge (by simp [spokeAdjMatrix])
      exact ⟨p.cons e, (Quiver.Path.cons .nil (reverseEdge e)).comp q, by simp,
        by simp [Quiver.Path.length_comp]⟩
  have toCentre (u : SpokeVertex ℓ) : ∃ p : Quiver.Path u none, 0 < p.length := by
    cases u with
    | none =>
      let i : Fin N := ⟨0, hN⟩
      obtain ⟨p, q, hp, _⟩ := routes i 0 (hℓ i)
      exact ⟨p.comp q, by simp [Quiver.Path.length_comp, hp]⟩
    | some w =>
      obtain ⟨i, j⟩ := w
      obtain ⟨_, q, _, hq⟩ := routes i j.val j.isLt
      exact ⟨q, hq⟩
  have fromCentre (v : SpokeVertex ℓ) : Nonempty (Quiver.Path none v) := by
    cases v with
    | none => exact ⟨.nil⟩
    | some w =>
      obtain ⟨i, j⟩ := w
      obtain ⟨p, _, _, _⟩ := routes i j.val j.isLt
      exact ⟨p⟩
  refine ⟨spoke_nonneg ℓ, fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := toCentre u
  obtain ⟨q⟩ := fromCentre v
  exact ⟨p.comp q, by simp [Quiver.Path.length_comp, hp]⟩

private lemma matrix_isRoot_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (r : ℝ) : A.charpoly.IsRoot r ↔ ∃ v : ι → ℝ, v ≠ 0 ∧ A.mulVec v = r • v := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

private lemma spoke_norm_eigenvector {N : ℕ} (ℓ : Fin N → ℕ) (hN : 0 < N)
    (hℓ : ∀ i, 1 ≤ ℓ i) :
    ∃ v : SpokeVertex ℓ → ℝ, (∀ j, 0 < v j) ∧
      (spokeAdjMatrix ℓ).mulVec v = spokeNorm ℓ • v ∧
      ∀ r, (spokeAdjMatrix ℓ).charpoly.IsRoot r → r ≤ spokeNorm ℓ := by
  obtain ⟨r, v, _, hv, he, hbound⟩ := (spoke_irreducible ℓ hN hℓ).perron_frobenius
  let S := {μ : ℝ | ∃ w : SpokeVertex ℓ → ℝ, w ≠ 0 ∧ (spokeAdjMatrix ℓ).mulVec w = μ • w}
  have hm : r ∈ S := ⟨v, fun h ↦ (hv none).ne' (congr_fun h none), he⟩
  have hu : ∀ μ ∈ S, μ ≤ r := by
    intro μ hμ
    have hroot := ((matrix_isRoot_iff _ μ).mpr hμ).map (f := Complex.ofRealHom)
    rw [← Matrix.charpoly_map] at hroot
    have hd := hroot.eq_zero
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hd
    have hb := hbound _ hd
    change ‖(μ : ℂ)‖ ≤ r at hb
    rw [Complex.norm_real, Real.norm_eq_abs] at hb
    exact (le_abs_self μ).trans hb
  have hnorm : spokeNorm ℓ = r := csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨r, hm⟩
    hu (fun _ h ↦ ⟨r, hm, h⟩)
  refine ⟨v, hv, ?_, fun μ hμ ↦ ?_⟩
  · rwa [hnorm]
  · rw [hnorm]
    exact hu μ ((matrix_isRoot_iff _ μ).mp hμ)

private def firstVertex {N : ℕ} {ℓ : Fin N → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (i : Fin N) :
    SpokeVertex ℓ :=
  some ⟨i, ⟨0, hℓ i⟩⟩

private lemma centre_mulVec {N : ℕ} {ℓ : Fin N → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (v : SpokeVertex ℓ → ℝ) :
    (spokeAdjMatrix ℓ).mulVec v none = ∑ i, v (firstVertex hℓ i) := by
  classical
  have hinj : Function.Injective (firstVertex hℓ) := by
    intro i j h
    exact congrArg Sigma.fst (Option.some.inj h)
  change (∑ j, spokeAdjMatrix ℓ none j * v j) = _
  calc
    _ = ∑ j ∈ Finset.univ.image (firstVertex hℓ), spokeAdjMatrix ℓ none j * v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      cases j with
      | none => simp [spokeAdjMatrix]
      | some w =>
        obtain ⟨i, k⟩ := w
        have hk : k.val ≠ 0 := by
          intro h
          apply hj
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
            have hk' : k = ⟨0, hℓ i⟩ := Fin.ext h
            subst k
            rfl⟩
        simp [spokeAdjMatrix, hk]
    _ = ∑ i, spokeAdjMatrix ℓ none (firstVertex hℓ i) * v (firstVertex hℓ i) :=
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)
    _ = _ := by simp [firstVertex, spokeAdjMatrix]

private def prevVertex {N : ℕ} {ℓ : Fin N → ℕ} (i : Fin N) (j : Fin (ℓ i)) : SpokeVertex ℓ :=
  if h : 0 < j.val then some ⟨i, ⟨j.val - 1, by omega⟩⟩ else none

private def nextVertex {N : ℕ} {ℓ : Fin N → ℕ} (i : Fin N) (j : Fin (ℓ i)) :
    Option (SpokeVertex ℓ) :=
  if h : j.val + 1 < ℓ i then some (some ⟨i, ⟨j.val + 1, h⟩⟩) else none

private lemma arm_entry {N : ℕ} {ℓ : Fin N → ℕ} (i : Fin N) (j : Fin (ℓ i)) (v : SpokeVertex ℓ) :
    spokeAdjMatrix ℓ (some ⟨i, j⟩) v =
      (if v = prevVertex i j then 1 else 0) + (if some v = nextVertex i j then 1 else 0) := by
  cases v with
  | none =>
    simp only [spokeAdjMatrix, Matrix.of_apply, prevVertex, nextVertex]
    split_ifs <;> simp_all
  | some w =>
    obtain ⟨k, m⟩ := w
    by_cases h : i = k
    · subst k
      simp only [spokeAdjMatrix, Matrix.of_apply, true_and, prevVertex, nextVertex]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    · simp only [spokeAdjMatrix, Matrix.of_apply, h, false_and, ite_false, prevVertex, nextVertex]
      split_ifs <;> simp_all [Ne.symm h]

private lemma arm_mulVec {N : ℕ} {ℓ : Fin N → ℕ} (i : Fin N) (j : Fin (ℓ i))
    (v : SpokeVertex ℓ → ℝ) :
    (spokeAdjMatrix ℓ).mulVec v (some ⟨i, j⟩) =
      v (prevVertex i j) + ((nextVertex i j).map v).getD 0 := by
  classical
  change (∑ k, spokeAdjMatrix ℓ (some ⟨i, j⟩) k * v k) = _
  simp_rw [arm_entry, add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp
  · cases h : nextVertex i j with
    | none => simp
    | some k => simp [eq_comm]

private lemma spoke_norm_bounds {N : ℕ} (ℓ : Fin N → ℕ) (hN : 4 ≤ N)
    (hℓ : ∀ i, 1 ≤ ℓ i) : 2 ≤ spokeNorm ℓ ∧ spokeNorm ℓ ≤ (N : ℝ) := by
  obtain ⟨v, hv, he, _⟩ := spoke_norm_eigenvector ℓ (by omega) hℓ
  have he' (j : SpokeVertex ℓ) : (spokeAdjMatrix ℓ).mulVec v j = spokeNorm ℓ * v j :=
    congr_fun he j
  have hc : ∑ i, v (firstVertex hℓ i) = spokeNorm ℓ * v none :=
    (centre_mulVec hℓ v).symm.trans (he' none)
  have hr : 0 < spokeNorm ℓ := by
    apply pos_of_mul_pos_left _ (hv none).le
    rw [← hc]
    exact Finset.sum_pos (fun i _ ↦ hv (firstVertex hℓ i))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  constructor
  · have hfirst (i : Fin N) : v none ≤ spokeNorm ℓ * v (firstVertex hℓ i) := by
      rw [← he' (firstVertex hℓ i)]
      change v none ≤ (spokeAdjMatrix ℓ).mulVec v (some ⟨i, ⟨0, hℓ i⟩⟩)
      rw [arm_mulVec]
      have hn : 0 ≤ ((nextVertex i ⟨0, hℓ i⟩).map v).getD 0 := by
        cases nextVertex i (⟨0, hℓ i⟩ : Fin (ℓ i)) <;> simp [le_of_lt (hv _)]
      simpa [prevVertex] using hn
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hfirst i)
    rw [← Finset.mul_sum, hc] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hsq : (N : ℝ) ≤ spokeNorm ℓ ^ 2 := by
      apply (mul_le_mul_iff_of_pos_right (hv none)).mp
      simpa only [pow_two, mul_assoc] using hs
    have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  · obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ v ⟨none, Finset.mem_univ _⟩
    have hmax (k : SpokeVertex ℓ) : v k ≤ v j := hj k (Finset.mem_univ _)
    apply (mul_le_mul_iff_of_pos_right (hv j)).mp
    rw [← he' j]
    cases j with
    | none =>
      rw [centre_mulVec hℓ v]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hmax (firstVertex hℓ i))
    | some w =>
      obtain ⟨i, j⟩ := w
      rw [arm_mulVec]
      have hn : ((nextVertex i j).map v).getD 0 ≤ v (some ⟨i, j⟩) := by
        cases nextVertex i j <;> simp [le_of_lt (hv _), hmax]
      have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      calc
        _ ≤ 2 * v (some ⟨i, j⟩) := by linarith [hmax (prevVertex i j)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hNr (hv _).le

private lemma spoke_centre_nonzero {N : ℕ} {ℓ : Fin N → ℕ} {r : ℝ} (hr : 2 < |r|)
    {v : SpokeVertex ℓ → ℝ} (hv : v ≠ 0) (he : (spokeAdjMatrix ℓ).mulVec v = r • v) :
    v none ≠ 0 := by
  intro hzero
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |v j|)
    ⟨none, Finset.mem_univ _⟩
  have hmax (k : SpokeVertex ℓ) : |v k| ≤ |v j| := hj k (Finset.mem_univ _)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hpos : 0 < |v j| := (abs_pos.mpr hk).trans_le (hmax k)
  cases j with
  | none => simp [hzero] at hpos
  | some w =>
    obtain ⟨i, j⟩ := w
    have he' : (spokeAdjMatrix ℓ).mulVec v (some ⟨i, j⟩) = r * v (some ⟨i, j⟩) :=
      congr_fun he _
    rw [arm_mulVec] at he'
    have hn : |((nextVertex i j).map v).getD 0| ≤ |v (some ⟨i, j⟩)| := by
      cases nextVertex i j <;> simp [hmax]
    have hab := abs_add_le (v (prevVertex i j)) (((nextVertex i j).map v).getD 0)
    rw [he', abs_mul] at hab
    nlinarith [hmax (prevVertex i j), mul_pos (sub_pos.mpr hr) hpos]

private lemma spoke_large_eigenvalue_unique {N : ℕ} {ℓ : Fin N → ℕ} {r s : ℝ}
    (hr : 2 < r) (hs : 2 < s) {v w : SpokeVertex ℓ → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (he : (spokeAdjMatrix ℓ).mulVec v = r • v)
    (he' : (spokeAdjMatrix ℓ).mulVec w = s • w) : r = s := by
  by_contra hne
  have hv₀ := spoke_centre_nonzero (lt_abs.mpr (Or.inl hr)) hv he
  have hw₀ := spoke_centre_nonzero (lt_abs.mpr (Or.inl hs)) hw he'
  have hpos {t : ℝ} (ht : 2 < t) {u : SpokeVertex ℓ → ℝ} (h₀ : 0 < u none)
      (hu : (spokeAdjMatrix ℓ).mulVec u = t • u) : ∀ j, 0 ≤ u j := by
    intro k
    by_contra! hk
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ u ⟨none, Finset.mem_univ _⟩
    have hmin (l : SpokeVertex ℓ) : u j ≤ u l := hj l (Finset.mem_univ _)
    have hneg := (hmin k).trans_lt hk
    cases j with
    | none => exact (not_lt_of_gt h₀) hneg
    | some w =>
      obtain ⟨i, j⟩ := w
      have hu' : (spokeAdjMatrix ℓ).mulVec u (some ⟨i, j⟩) = t * u (some ⟨i, j⟩) :=
        congr_fun hu _
      rw [arm_mulVec] at hu'
      have hn : u (some ⟨i, j⟩) ≤ ((nextVertex i j).map u).getD 0 := by
        cases nextVertex i j <;> simp [hneg.le, hmin]
      nlinarith [hmin (prevVertex i j), mul_neg_of_pos_of_neg (sub_pos.mpr ht) hneg]
  let a : SpokeVertex ℓ → ℝ := v none • v
  let b : SpokeVertex ℓ → ℝ := w none • w
  have ha₀ : 0 < a none := mul_self_pos.mpr hv₀
  have hb₀ : 0 < b none := mul_self_pos.mpr hw₀
  have ha : (spokeAdjMatrix ℓ).mulVec a = r • a := by
    simp only [a, Matrix.mulVec_smul, he, smul_comm (v none) r]
  have hb : (spokeAdjMatrix ℓ).mulVec b = s • b := by
    simp only [b, Matrix.mulVec_smul, he', smul_comm (w none) s]
  have hab : 0 < a ⬝ᵥ b := by
    apply (mul_pos ha₀ hb₀).trans_le
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hpos hr ha₀ ha j) (hpos hs hb₀ hb j))
      (Finset.mem_univ none)
  have h : s * (a ⬝ᵥ b) = r * (a ⬝ᵥ b) := calc
    s * (a ⬝ᵥ b) = a ⬝ᵥ (spokeAdjMatrix ℓ).mulVec b := by
      rw [hb]
      exact (dotProduct_smul s a b).symm
    _ = b ⬝ᵥ (spokeAdjMatrix ℓ).mulVec a := (spoke_symm ℓ).dotProduct_mulVec_comm
    _ = r * (a ⬝ᵥ b) := by
      rw [ha, dotProduct_smul r b a, dotProduct_comm b a]
      rfl
  exact hne ((mul_right_cancel₀ hab.ne' h).symm)

private def includeSpoke {N : ℕ} {ℓ m : Fin N → ℕ} (h : ℓ ≤ m) :
    SpokeVertex ℓ ↪ SpokeVertex m where
  toFun u := u.map fun w ↦ ⟨w.1, Fin.castLE (h w.1) w.2⟩
  inj' := by
    intro u v huv
    cases u with
    | none => cases v <;> simp_all
    | some u =>
      cases v with
      | none => simp_all
      | some v =>
        obtain ⟨i, j⟩ := u
        obtain ⟨k, l⟩ := v
        have hij := congrArg Sigma.fst (Option.some.inj huv)
        change i = k at hij
        subst k
        have hjl := (Sigma.mk.inj_iff.mp (Option.some.inj huv)).2
        have hvals := congrArg Fin.val (eq_of_heq hjl)
        exact congrArg (fun t : Fin (ℓ i) ↦ (some ⟨i, t⟩ : SpokeVertex ℓ)) (Fin.ext hvals)

private lemma includeSpoke_entry {N : ℕ} {ℓ m : Fin N → ℕ} (h : ℓ ≤ m)
    (u v : SpokeVertex ℓ) :
    spokeAdjMatrix m (includeSpoke h u) (includeSpoke h v) = spokeAdjMatrix ℓ u v := by
  cases u <;> cases v <;> rfl

private lemma spoke_norm_lt {N : ℕ} {ℓ m : Fin N → ℕ} (hN : 0 < N)
    (hℓ : ∀ i, 1 ≤ ℓ i) (h : ℓ ≤ m) (hne : ℓ ≠ m) : spokeNorm ℓ < spokeNorm m := by
  classical
  obtain ⟨v, hv, he, _⟩ := spoke_norm_eigenvector ℓ hN hℓ
  obtain ⟨w, hw, he', _⟩ := spoke_norm_eigenvector m hN (fun i ↦ (hℓ i).trans (h i))
  let f := includeSpoke h
  let u : SpokeVertex ℓ → ℝ := w ∘ f
  have hsum (a : SpokeVertex ℓ) :
      ∑ b ∈ Finset.univ.map f, spokeAdjMatrix m (f a) b * w b =
        (spokeAdjMatrix ℓ).mulVec u a := by
    simp [Matrix.mulVec, dotProduct, u, f, includeSpoke_entry]
  have hle (a : SpokeVertex ℓ) : (spokeAdjMatrix ℓ).mulVec u a ≤ spokeNorm m * u a := by
    rw [← hsum]
    calc
      _ ≤ ∑ b, spokeAdjMatrix m (f a) b * w b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun b _ _ ↦ mul_nonneg (spoke_nonneg m _ b) (hw b).le)
      _ = _ := congr_fun he' (f a)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hi' : ℓ i < m i := lt_of_le_of_ne (h i) hi
  let a : SpokeVertex ℓ := some ⟨i, ⟨ℓ i - 1, by have := hℓ i; omega⟩⟩
  let b : SpokeVertex m := some ⟨i, ⟨ℓ i, hi'⟩⟩
  have hb : b ∉ Finset.univ.map f := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨c, hc⟩
    cases c with
    | none =>
      change none = some _ at hc
      contradiction
    | some c =>
      let hc' (z : SpokeVertex m) := z.map fun x ↦ (x.1, x.2.val)
      have hh := congrArg hc' hc
      dsimp [hc', f, includeSpoke, b] at hh
      obtain ⟨hc₁, hc₂⟩ := Option.some.inj hh |> Prod.mk.inj
      have hz := c.2.isLt
      exact (lt_irrefl (ℓ i)) (by
        calc ℓ i = c.2.val := hc₂.symm
             _ < ℓ c.1 := hz
             _ = ℓ i := congrArg ℓ hc₁)
  have hab : spokeAdjMatrix m (f a) b = 1 := by
    have ha : ℓ i - 1 + 1 = ℓ i := by have := hℓ i; omega
    change (if i = i ∧ (ℓ i - 1 + 1 = ℓ i ∨ ℓ i + 1 = ℓ i - 1) then (1 : ℝ) else 0) = 1
    simp [ha]
  have hlt : (spokeAdjMatrix ℓ).mulVec u a < spokeNorm m * u a := by
    rw [← hsum]
    calc
      _ < ∑ j ∈ insert b (Finset.univ.map f), spokeAdjMatrix m (f a) j * w j := by
        rw [Finset.sum_insert hb, hab, one_mul]
        linarith [hw b]
      _ ≤ ∑ j, spokeAdjMatrix m (f a) j * w j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ ↦ mul_nonneg (spoke_nonneg m _ j) (hw j).le)
      _ = _ := congr_fun he' (f a)
  have hdot : v ⬝ᵥ (spokeAdjMatrix ℓ).mulVec u < v ⬝ᵥ (spokeNorm m • u) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (hle j) (hv j).le
    · exact ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt (hv a)⟩
  have hp : 0 < v ⬝ᵥ u := Finset.sum_pos (fun j _ ↦ mul_pos (hv j) (hw (f j)))
    ⟨none, Finset.mem_univ _⟩
  have hleft : v ⬝ᵥ (spokeAdjMatrix ℓ).mulVec u = spokeNorm ℓ * (v ⬝ᵥ u) := calc
    _ = u ⬝ᵥ (spokeAdjMatrix ℓ).mulVec v := (spoke_symm ℓ).dotProduct_mulVec_comm
    _ = _ := by rw [he, dotProduct_smul, dotProduct_comm u v]; rfl
  rw [hleft, dotProduct_smul] at hdot
  exact (mul_lt_mul_iff_of_pos_right hp).mp hdot

private def spokeLevel {N : ℕ} {ℓ : Fin N → ℕ} : SpokeVertex ℓ → ℕ
  | none => 0
  | some w => w.2.val + 1

private lemma spoke_level_adjacent {N : ℕ} {ℓ : Fin N → ℕ} {a b : SpokeVertex ℓ}
    (h : spokeAdjMatrix ℓ a b ≠ 0) :
    spokeLevel a + 1 = spokeLevel b ∨ spokeLevel b + 1 = spokeLevel a := by
  cases a <;> cases b <;> simp_all [spokeAdjMatrix, spokeLevel]
  omega

private lemma spoke_reflect_eigenvalue {N : ℕ} {ℓ : Fin N → ℕ} {r : ℝ}
    {v : SpokeVertex ℓ → ℝ} (hv : v ≠ 0) (he : (spokeAdjMatrix ℓ).mulVec v = r • v) :
    ∃ w : SpokeVertex ℓ → ℝ, w ≠ 0 ∧ (spokeAdjMatrix ℓ).mulVec w = (-r) • w := by
  let c (j : SpokeVertex ℓ) : ℝ := (-1) ^ spokeLevel j
  let w (j : SpokeVertex ℓ) := c j * v j
  refine ⟨w, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨j, mul_ne_zero (pow_ne_zero _ (by norm_num)) hj⟩
  · funext j
    have hterm (k : SpokeVertex ℓ) :
        spokeAdjMatrix ℓ j k * w k = (-c j) * (spokeAdjMatrix ℓ j k * v k) := by
      by_cases hz : spokeAdjMatrix ℓ j k = 0
      · simp [hz]
      obtain h | h := spoke_level_adjacent hz
      · have hc : c k = -c j := by simp [c, ← h, pow_succ]
        simp [w, hc]
        ring
      · have hc : c j = -c k := by simp [c, ← h, pow_succ]
        simp [w, hc]
        ring
    change (∑ k, spokeAdjMatrix ℓ j k * w k) = (-r) * w j
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum]
    change (-c j) * (spokeAdjMatrix ℓ).mulVec v j = _
    rw [he]
    change (-c j) * (r * v j) = _
    dsimp [w]
    ring

private lemma spoke_integral_and_conjugates {N : ℕ} (ℓ : Fin N → ℕ) (hN : 4 ≤ N)
    (hℓ : ∀ i, 1 ≤ ℓ i) :
    IsIntegral ℤ (spokeNorm ℓ ^ 2) ∧
      ∀ x : ℝ, ((minpoly ℚ (spokeNorm ℓ ^ 2)).map (algebraMap ℚ ℝ)).IsRoot x →
        0 ≤ x ∧ (x ≤ 4 ∨ x = spokeNorm ℓ ^ 2) := by
  classical
  let A := spokeAdjMatrix ℓ
  let B : Matrix (SpokeVertex ℓ) (SpokeVertex ℓ) ℤ := Matrix.of fun j k ↦ if A j k = 0 then 0 else 1
  have hB : B.map (Int.castRingHom ℝ) = A := by
    ext j k
    have h : A j k = 0 ∨ A j k = 1 := by
      cases j <;> cases k <;> simp [A, spokeAdjMatrix] <;> tauto
    change (Int.castRingHom ℝ) (if A j k = 0 then (0 : ℤ) else 1) = A j k
    rcases h with h | h <;> simp [h]
  let P : Polynomial ℤ := (B ^ 2).charpoly
  have hP : P.map (Int.castRingHom ℝ) = (A ^ 2).charpoly := by
    rw [← Matrix.charpoly_map, Matrix.map_pow, hB]
  obtain ⟨v, hv, he, hbound⟩ := spoke_norm_eigenvector ℓ (by omega) hℓ
  have hroot : (A ^ 2).charpoly.IsRoot (spokeNorm ℓ ^ 2) := by
    apply (matrix_isRoot_iff _ _).mpr
    refine ⟨v, fun hz ↦ (hv none).ne' (congr_fun hz none), ?_⟩
    change A.mulVec v = _ at he
    rw [pow_two, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul, pow_two]
  have hI : IsIntegral ℤ (spokeNorm ℓ ^ 2) := by
    refine ⟨P, Matrix.charpoly_monic _, ?_⟩
    change P.eval₂ (Int.castRingHom ℝ) _ = 0
    rw [← Polynomial.eval_map, hP]
    exact hroot.eq_zero
  refine ⟨hI, fun x hx ↦ ?_⟩
  let Q : Polynomial ℚ := P.map (Int.castRingHom ℚ)
  have hQR : Q.map (algebraMap ℚ ℝ) = (A ^ 2).charpoly := by
    rw [Polynomial.map_map]
    exact hP
  have hdvd : minpoly ℚ (spokeNorm ℓ ^ 2) ∣ Q := by
    apply minpoly.dvd
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQR]
    exact hroot.eq_zero
  have hx' : (A ^ 2).charpoly.IsRoot x := by
    rw [← hQR]
    obtain ⟨T, hT⟩ := Polynomial.map_dvd (algebraMap ℚ ℝ) hdvd
    rw [hT, Polynomial.IsRoot, Polynomial.eval_mul, hx.eq_zero, zero_mul]
  obtain ⟨w, hw, hwe⟩ := (matrix_isRoot_iff _ _).mp hx'
  have hwp : 0 < w ⬝ᵥ w := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    exact (mul_self_pos.mpr hj).trans_le
      (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (w k)) (Finset.mem_univ j))
  have hn : 0 ≤ x := by
    have heq : x * (w ⬝ᵥ w) = A.mulVec w ⬝ᵥ A.mulVec w := by
      change x • (w ⬝ᵥ w) = _
      rw [← dotProduct_smul, ← hwe, pow_two, ← Matrix.mulVec_mulVec]
      exact (spoke_symm ℓ).dotProduct_mulVec_comm
    apply nonneg_of_mul_nonneg_left _ hwp
    rw [heq]
    exact Finset.sum_nonneg (fun j _ ↦ mul_self_nonneg _)
  refine ⟨hn, or_iff_not_imp_left.mpr fun hx4 ↦ ?_⟩
  let r := Real.sqrt x
  have hr₂ : r ^ 2 = x := Real.sq_sqrt hn
  have hr : 2 < r := by nlinarith [Real.sqrt_nonneg x]
  have hs : ∃ u : SpokeVertex ℓ → ℝ, u ≠ 0 ∧ A.mulVec u = r • u := by
    let u := A.mulVec w + r • w
    by_cases hu : u = 0
    · have hwneg : A.mulVec w = (-r) • w := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hu
      simpa using spoke_reflect_eigenvalue hw hwneg
    · refine ⟨u, hu, ?_⟩
      change (A ^ 2).mulVec w = x • w at hwe
      rw [pow_two, ← Matrix.mulVec_mulVec, ← hr₂] at hwe
      rw [show u = A.mulVec w + r • w from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, hwe,
        smul_add, smul_smul, pow_two, add_comm]
  obtain ⟨u, hu, hue⟩ := hs
  rcases le_or_gt (spokeNorm ℓ) 2 with hlow | hhigh
  · have hup := hbound r ((matrix_isRoot_iff A r).mpr ⟨u, hu, hue⟩)
    linarith
  · have h := spoke_large_eigenvalue_unique hr hhigh hu
      (fun hz ↦ (hv none).ne' (congr_fun hz none)) hue he
    rw [← hr₂, h]

open Polynomial

private lemma cheb_succ_succ {R : Type*} [CommRing R] (n : ℕ) :
    Chebyshev.C R ((n + 2 : ℕ) : ℤ) =
      X * Chebyshev.C R ((n + 1 : ℕ) : ℤ) - Chebyshev.C R (n : ℤ) := by
  push_cast
  exact Chebyshev.C_add_two R n

private lemma cheb_abs_le_two {x : ℝ} (hx : |x| ≤ 2) (n : ℕ) :
    |(Chebyshev.C ℝ (n : ℤ)).eval x| ≤ 2 := by
  have h := abs_le.mp hx
  let t := Real.arccos (x / 2)
  have hcos : x = 2 * Real.cos t := by
    dsimp [t]
    rw [Real.cos_arccos (by linarith) (by linarith)]
    ring
  rw [hcos]
  have hc : ((2 * X : Polynomial ℝ)).eval (Real.cos t) = 2 * Real.cos t := by simp
  rw [← hc, ← eval_comp, Chebyshev.C_comp_two_mul_X, eval_mul]
  simp only [eval_ofNat, Chebyshev.T_real_cos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [abs_le.mpr ⟨Real.neg_one_le_cos ((n : ℤ) * t), Real.cos_le_one ((n : ℤ) * t)⟩]

private lemma cheb_abs_le_pow {B x : ℝ} (hB : 2 ≤ B) (hx : |x| ≤ B) (n : ℕ) :
    |(Chebyshev.C ℝ (n : ℤ)).eval x| ≤ 2 * (B + 1) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    simpa using hx.trans (by linarith : B ≤ 2 * (B + 1))
  | more n ih₀ ih₁ =>
    rw [cheb_succ_succ, eval_sub, eval_mul, eval_X]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine add_le_add (mul_le_mul hx ih₁ (abs_nonneg _) (by linarith)) ih₀ |>.trans ?_
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (B + 1) (n + 1), pow_succ (B + 1) n]
    nlinarith [mul_nonneg (by linarith : 0 ≤ B) (pow_nonneg (by linarith : 0 ≤ B + 1) n)]

private lemma cheb_gt_self {x : ℝ} (hx : 2 < x) {n : ℕ} (hn : 2 ≤ n) :
    x < (Chebyshev.C ℝ (n : ℤ)).eval x := by
  have hstep (k : ℕ) :
      (Chebyshev.C ℝ (k : ℤ)).eval x < (Chebyshev.C ℝ ((k + 1 : ℕ) : ℤ)).eval x ∧
      2 ≤ (Chebyshev.C ℝ (k : ℤ)).eval x := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [show k.succ + 1 = k + 2 by omega, cheb_succ_succ, eval_sub, eval_mul, eval_X]
      refine ⟨?_, ih.2.trans ih.1.le⟩
      have hp : 0 < (Chebyshev.C ℝ ((k + 1 : ℕ) : ℤ)).eval x :=
        (by norm_num : (0 : ℝ) < 2).trans_le (ih.2.trans ih.1.le)
      nlinarith [mul_pos (sub_pos.mpr hx) hp]
  have hmono : StrictMono (fun k : ℕ ↦ (Chebyshev.C ℝ (k : ℤ)).eval x) :=
    strictMono_nat_of_lt_succ (fun k ↦ (hstep k).1)
  simpa using hmono (show 1 < n by omega)

private lemma cheb_eval_unit {R : Type*} [CommRing R] (t : Rˣ) (n : ℕ) :
    (Chebyshev.C R (n : ℤ)).eval ((t : R) + (↑(t⁻¹) : R)) =
      (t : R) ^ n + (↑(t⁻¹) : R) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp
  | more n ih₀ ih₁ =>
    rw [cheb_succ_succ, eval_sub, eval_mul, eval_X, ih₁, ih₀]
    simp only [pow_succ, mul_add, add_mul]
    calc
      _ = _ := by
        have h : (t : R) * (↑(t⁻¹) : R) = 1 := Units.mul_inv t
        linear_combination ((t : R) ^ n + (↑(t⁻¹) : R) ^ n) * h

private lemma cheb_prime_eval {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] (x : F) :
    (Chebyshev.C F (p : ℤ)).eval x = x ^ p := by
  let E := AlgebraicClosure F
  let f : F →+* E := algebraMap F E
  let instCharPClosure : CharP E p := charP_of_injective_ringHom f.injective p
  let P : Polynomial E := X ^ 2 - C (f x) * X + 1
  have hdeg : P.natDegree = 2 := by
    dsimp [P]
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (p := P) (by
    intro h
    have hh := Polynomial.natDegree_eq_of_degree_eq_some (n := 0) h
    rw [hdeg] at hh
    exact (by decide : 2 ≠ 0) hh)
  have hy' : y ^ 2 - f x * y + 1 = 0 := by simpa [P, IsRoot] using hy
  have hy₀ : y ≠ 0 := by
    intro hz
    simp [hz] at hy'
  let t : Eˣ := Units.mk0 y hy₀
  have heq : f x = (t : E) + (↑(t⁻¹) : E) := by
    change f x = y + y⁻¹
    apply (mul_right_cancel₀ hy₀)
    rw [add_mul, inv_mul_cancel₀ hy₀, ← pow_two]
    linear_combination -hy'
  apply f.injective
  rw [← eval_map_apply, Chebyshev.map_C, map_pow, heq, cheb_eval_unit, add_pow_char]

open NumberField

local notation "GalQ" K => K ≃ₐ[ℚ] K

private lemma mem_prime_map {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (x : 𝓞 K)
    (hx : ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})],
      x ∈ Q ^ (Q.ramificationIdx ℤ)) :
    x ∈ Ideal.span {(p : 𝓞 K)} := by
  classical
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  let instPrimeP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  have hP : P ≠ ⊥ := by simp [P, (Fact.out : p.Prime).ne_zero]
  let instMaximalP : P.IsMaximal := Ideal.IsPrime.isMaximal ‹P.IsPrime› hP
  let I := P.map (algebraMap ℤ (𝓞 K))
  have hI : I ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP
  have hmem : x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply (IsDedekindDomain.quotientEquivPiFactors hI).injective
    rw [map_zero, IsDedekindDomain.quotientEquivPiFactors_mk]
    funext q
    let Q : Ideal (𝓞 K) := q
    have hq : Q ∈ P.primesOver (𝓞 K) := by
      apply (Ideal.mem_primesOver_iff_mem_normalizedFactors _ hP).mpr
      rw [← UniqueFactorizationMonoid.factors_eq_normalizedFactors, ← Multiset.mem_toFinset]
      exact q.property
    let instPrimeQ : Q.IsPrime := hq.1
    let instLiesOverQ : Q.LiesOver P := hq.2
    rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ Q ^ _
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count P Q hI]
    exact hx Q
  simpa [I, P, Ideal.map_span] using hmem

private lemma map_prime_frobenius {K : Type*} [Field K] [NumberField K]
    [IsAbelianGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (x : 𝓞 K)
    (hu : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})) :
    ∃ σ : GalQ K, (p : 𝓞 K) ∣ (Chebyshev.C (𝓞 K) (p : ℤ)).eval x - σ • x := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  let instPrimeP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  have hP : P ≠ ⊥ := by simp [P, (Fact.out : p.Prime).ne_zero]
  let instMaximalP : P.IsMaximal := Ideal.IsPrime.isMaximal ‹P.IsPrime› hP
  let instGaloisIntegers : IsGaloisGroup (GalQ K) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (GalQ K) ℤ (𝓞 K) ℚ K
  obtain ⟨Q⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 K)))
  let instFiniteResidue : Finite (𝓞 K ⧸ Q.val) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (Ideal.ne_bot_of_liesOver_of_ne_bot hP _)
  let σ := arithFrobAt ℤ (GalQ K) Q.val
  refine ⟨σ, Ideal.mem_span_singleton.mp (mem_prime_map p _ (fun Q' _ _ ↦ ?_))⟩
  let instLiesOverQ : Q'.LiesOver P := ‹Q'.LiesOver (Ideal.span {(p : ℤ)})›
  let instMaximalQ : Q'.IsMaximal := Ideal.IsPrime.isMaximal ‹Q'.IsPrime›
    (Ideal.ne_bot_of_liesOver_of_ne_bot hP _)
  let instFiniteResidueQ : Finite (𝓞 K ⧸ Q') :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (Ideal.ne_bot_of_liesOver_of_ne_bot hP _)
  have hσ : σ = arithFrobAt ℤ (GalQ K) Q' :=
    arithFrobAt_eq_of_under_eq (R := ℤ) (G := GalQ K) Q.val Q'
      ((Q.val.over_def P).symm.trans (Q'.over_def P))
  have hc : Nat.card (ℤ ⧸ P) = p := by
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  let instResidueField : Field (𝓞 K ⧸ Q') := Ideal.Quotient.field Q'
  let instResidueChar : CharP (𝓞 K ⧸ Q') p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    have hpQ : (p : 𝓞 K) ∈ Q' := by
      have hm : (p : ℤ) ∈ Q'.under ℤ :=
        Q'.over_def P ▸ Ideal.mem_span_singleton_self _
      simpa only [Ideal.under_def, Ideal.mem_comap, map_natCast] using hm
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hpQ)
  have hF : Ideal.Quotient.mk Q' (arithFrobAt ℤ (GalQ K) Q' • x) =
      Ideal.Quotient.mk Q' (x ^ Nat.card (ℤ ⧸ Q'.under ℤ)) :=
    (IsArithFrobAt.arithFrobAt ℤ (GalQ K) Q').mk_apply x
  rw [hu.ramificationIdx_eq_one ‹Q'.LiesOver P›, pow_one, ← Ideal.Quotient.eq_zero_iff_mem,
    map_sub, sub_eq_zero, hσ, hF, ← Q'.over_def P, hc, map_pow, ← eval_map_apply,
    Chebyshev.map_C, cheb_prime_eval]

private lemma abs_norm_prod {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (f : K →ₐ[ℚ] ℝ) (x : 𝓞 K) :
    |(Algebra.norm ℤ x : ℝ)| = ∏ σ : GalQ K, |f (σ (x : K))| := by
  classical
  have h' := congrArg f (Algebra.norm_eq_prod_automorphisms ℚ (x : K))
  rw [← Algebra.coe_norm_int] at h'
  simpa only [map_prod, AlgHom.commutes, map_intCast, eq_intCast, Finset.abs_prod] using
    congrArg abs h'

private lemma norm_lower_of_dvd {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {x : 𝓞 K} (hx : x ≠ 0) (h : (n : 𝓞 K) ∣ x) :
    (n : ℝ) ^ Module.finrank ℚ K ≤ |(Algebra.norm ℤ x : ℝ)| := by
  have hd := map_dvd (Algebra.norm ℤ : 𝓞 K →* ℤ) h
  rw [← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap, RingOfIntegers.rank] at hd
  have hle := Int.natAbs_le_of_dvd_ne_zero hd (Algebra.norm_ne_zero_iff.mpr hx)
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast (by simpa [Int.natAbs_pow] using hle :
    n ^ Module.finrank ℚ K ≤ (Algebra.norm ℤ x).natAbs)

private lemma real_galois_card {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] :
    Fintype.card (GalQ K) = Module.finrank ℚ K := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

private lemma unramified_degree_estimate {K : Type*} [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (f : K →ₐ[ℚ] ℝ) (a : 𝓞 K) {B : ℝ}
    (ha : 2 < f a) (hb : f a ≤ B)
    (hsmall : ∀ σ : GalQ K, σ ≠ 1 → |f (σ (a : K))| ≤ 2)
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hu : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})) :
    ((5 : ℝ) / 4) ^ Module.finrank ℚ K ≤ (B + 1) ^ (2 * (p + 1)) := by
  classical
  obtain ⟨τ, hτ⟩ := map_prime_frobenius p a hu
  let z := (Chebyshev.C (𝓞 K) (p : ℤ)).eval a - τ • a
  let t (σ : GalQ K) := f (σ (a : K))
  have hta : t 1 = f a := rfl
  have hB : 2 ≤ B := ha.le.trans hb
  have htt (σ : GalQ K) : |t σ| ≤ B := by
    by_cases h : σ = 1
    · simpa [h, hta, abs_of_pos ((by norm_num : (0 : ℝ) < 2).trans ha)] using hb
    · exact (hsmall σ h).trans hB
  have hz (σ : GalQ K) :
      f (σ (z : K)) = (Chebyshev.C ℝ (p : ℤ)).eval (t σ) - t (σ * τ) := by
    let g : 𝓞 K →+* ℝ := f.toRingHom.comp (σ.toRingHom.comp (algebraMap (𝓞 K) K))
    change g z = _
    rw [show g z = g ((Chebyshev.C (𝓞 K) (p : ℤ)).eval a) - g (τ • a) by
      exact map_sub g _ _, ← Polynomial.eval_map_apply, Chebyshev.map_C]
    rfl
  have hz₀ : z ≠ 0 := by
    intro h
    have he : (Chebyshev.C ℝ (p : ℤ)).eval (f a) = t τ := by
      have hh := hz 1
      simpa [h, hta, sub_eq_zero] using hh.symm
    have hta' : t τ ≤ f a := by
      by_cases h : τ = 1
      · rw [h, hta]
      · exact (le_abs_self _).trans ((hsmall τ h).trans ha.le)
    exact (not_le_of_gt (cheb_gt_self ha (by omega : 2 ≤ p))) (he ▸ hta')
  -- Only these two embeddings can send either argument of the difference outside [-2, 2].
  let E : Finset (GalQ K) := {1, τ⁻¹}
  have hgood (σ : GalQ K) (hσ : σ ∉ E) : |f (σ (z : K))| ≤ 4 := by
    have h₁ : σ ≠ 1 := fun h ↦ hσ (by simp [E, h])
    have h₂ : σ * τ ≠ 1 := fun h ↦ hσ (by simp [E, eq_inv_of_mul_eq_one_left h])
    rw [hz]
    exact (abs_sub _ _).trans (by linarith [cheb_abs_le_two (hsmall σ h₁) p, hsmall _ h₂])
  have hany (σ : GalQ K) : |f (σ (z : K))| ≤ 4 * (B + 1) ^ (p + 1) := by
    rw [hz]
    have hu : 1 ≤ (B + 1) ^ p := one_le_pow₀ (by linarith)
    have h₁ := cheb_abs_le_pow hB (htt σ) p
    refine (abs_sub _ _).trans (add_le_add h₁ (htt (σ * τ)) |>.trans ?_)
    rw [pow_succ]
    nlinarith
  have hE : E.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hprod : |(Algebra.norm ℤ z : ℝ)| ≤
      4 ^ Module.finrank ℚ K * (B + 1) ^ (2 * (p + 1)) := by
    rw [abs_norm_prod f]
    let g (σ : GalQ K) := if σ ∈ E then (B + 1) ^ (p + 1) else 1
    calc
      _ ≤ ∏ σ : GalQ K, 4 * g σ := by
        apply Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        intro σ _
        by_cases hσ : σ ∈ E
        · simpa [g, hσ] using hany σ
        · simpa [g, hσ] using hgood σ hσ
      _ = 4 ^ Module.finrank ℚ K * ((B + 1) ^ (p + 1)) ^ E.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, real_galois_card]
        simp [g]
      _ ≤ _ := by
        rw [← pow_mul, mul_comm 2 (p + 1)]
        gcongr
        linarith
  have hl := (norm_lower_of_dvd hz₀ hτ).trans hprod
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) _).trans
    (hl.trans_eq (mul_comm _ _))

open scoped Classical in
private noncomputable def conjugateDifferenceProduct {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) : 𝓞 K :=
  ∏ σ ∈ Finset.univ.erase (1 : GalQ K), (a - σ • a)

private lemma difference_product_ne_zero {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (ha : Function.Injective (fun σ : GalQ K ↦ σ (a : K))) :
    conjugateDifferenceProduct a ≠ 0 := by
  classical
  unfold conjugateDifferenceProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro σ hσ
  apply sub_ne_zero.mpr
  intro he
  have hh : (1 : GalQ K) (a : K) = σ (a : K) :=
    congrArg (algebraMap (𝓞 K) K) he
  exact (Finset.ne_of_mem_erase hσ) (ha hh).symm

private lemma ramified_dvd_difference_sq {K : Type*} [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (a : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hr : ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})) :
    (p : 𝓞 K) ∣ conjugateDifferenceProduct a ^ 2 := by
  classical
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let instPrimeP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime
    (Nat.prime_iff_prime_int.mp Fact.out)
  have hP : P ≠ ⊥ := by simp [P, (Fact.out : p.Prime).ne_zero]
  let instMaximalP : P.IsMaximal := Ideal.IsPrime.isMaximal ‹P.IsPrime› hP
  let instGaloisIntegers : IsGaloisGroup (GalQ K) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (GalQ K) ℤ (𝓞 K) ℚ K
  have he : 2 ≤ P.ramificationIdxIn (𝓞 K) := by
    change ¬ Algebra.IsUnramifiedIn (𝓞 K) P at hr
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hr
    push Not at hr
    obtain ⟨Q, hprime, hQ, hne⟩ := hr
    let instPrimeQ : Q.IsPrime := hprime
    let instLiesOverQ : Q.LiesOver P := hQ
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx P Q (GalQ K)]
    have hpos := Q.ramificationIdx_pos ℤ
    omega
  refine Ideal.mem_span_singleton.mp (mem_prime_map p _ (fun Q _ _ ↦ ?_))
  let instLiesOverQ : Q.LiesOver P := ‹Q.LiesOver (Ideal.span {(p : ℤ)})›
  let I : Subgroup (GalQ K) := Q.inertia (GalQ K)
  let S : Finset (GalQ K) := I.carrier.toFinset.erase 1
  -- Each nonidentity inertia element supplies one factor in Q.
  have hScard : S.card + 1 = Q.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx P Q (GalQ K),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := GalQ K) P Q]
    have h1 : (1 : GalQ K) ∈ I.carrier.toFinset := by simp [I]
    have hc : I.carrier.toFinset.card = Nat.card I := by
      change I.carrier.toFinset.card = Nat.card ↥I.carrier
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]
    change (I.carrier.toFinset.erase 1).card + 1 = Nat.card I
    rw [Finset.card_erase_of_mem h1, Nat.sub_add_cancel
      (Finset.card_pos.mpr ⟨1, h1⟩), hc]
  have hQe : 2 ≤ Q.ramificationIdx ℤ := by
    rwa [← Ideal.ramificationIdxIn_eq_ramificationIdx P Q (GalQ K)]
  let δ (σ : GalQ K) := a - σ • a
  have hS : S ⊆ Finset.univ.erase 1 := by
    intro σ hσ
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hσ).1, Finset.mem_univ _⟩
  have hδ : (∏ σ ∈ S, δ σ) ∈ Q ^ S.card := by
    rw [← Finset.prod_const]
    apply Ideal.prod_mem_prod
    intro σ hσ
    have hi : σ ∈ I := by simpa [S] using (Finset.mem_erase.mp hσ).2
    simpa only [δ, neg_sub] using (Q.neg_mem (hi a))
  have hmem : conjugateDifferenceProduct a ∈ Q ^ S.card := by
    change (∏ σ ∈ Finset.univ.erase 1, δ σ) ∈ Q ^ S.card
    rw [← Finset.prod_sdiff hS]
    exact (Q ^ S.card).mul_mem_left _ hδ
  have hsq := Ideal.mul_mem_mul hmem hmem
  rw [← pow_add, ← pow_two] at hsq
  exact Ideal.pow_le_pow_right (by omega) hsq

private lemma cheb_monic_degree (n : ℕ) (hn : 0 < n) :
    (Chebyshev.C ℝ (n : ℤ)).Monic ∧ (Chebyshev.C ℝ (n : ℤ)).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more n ih₀ ih₁ =>
    have h₁ := ih₁ (by omega)
    have h₀ : (Chebyshev.C ℝ (n : ℤ)).natDegree ≤ n := by
      by_cases h : n = 0
      · simp [h]
      · rw [(ih₀ (by omega)).2]
    rw [cheb_succ_succ]
    have hXm : (X * Chebyshev.C ℝ ((n + 1 : ℕ) : ℤ)).Monic := monic_X.mul h₁.1
    have hXdeg : (X * Chebyshev.C ℝ ((n + 1 : ℕ) : ℤ)).natDegree = n + 2 := by
      rw [natDegree_mul monic_X.ne_zero h₁.1.ne_zero, natDegree_X, h₁.2]
      omega
    have hlt : (Chebyshev.C ℝ (n : ℤ)).degree <
        (X * Chebyshev.C ℝ ((n + 1 : ℕ) : ℤ)).degree := by
      rw [degree_eq_natDegree hXm.ne_zero, hXdeg]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (show
        (Chebyshev.C ℝ (n : ℤ)).natDegree < n + 2 by omega))
    exact ⟨hXm.sub_of_left hlt,
      (natDegree_sub_eq_left_of_natDegree_lt (hXdeg ▸ (by omega))).trans hXdeg⟩

private lemma abs_det_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (h : ∀ i j, |M i j| ≤ b i) :
    |M.det| ≤ d.factorial * ∏ i, b i := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), ∏ i, b i := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
      rw [abs_mul, hs, one_mul, Finset.abs_prod, ← Equiv.prod_comp σ b]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ h (σ i) i)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private lemma difference_norm_eq_vandermonde {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (f : K →ₐ[ℚ] ℝ) (a : 𝓞 K) {d : ℕ} (e : Fin d ≃ GalQ K) :
    |(Algebra.norm ℤ (conjugateDifferenceProduct a) : ℝ)| =
      (Matrix.vandermonde fun i ↦ f (e i (a : K))).det ^ 2 := by
  classical
  let t (i : Fin d) := f (e i (a : K))
  rw [abs_norm_prod f, ← Equiv.prod_comp e, Matrix.det_vandermonde]
  change (∏ i : Fin d, |f (e i (conjugateDifferenceProduct a : 𝓞 K))|) =
    (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (t j - t i)) ^ 2
  have h (i : Fin d) : |f (e i (conjugateDifferenceProduct a : 𝓞 K))| =
      ∏ j ∈ ({i}ᶜ : Finset (Fin d)), |t j - t i| := by
    let g : 𝓞 K →+* ℝ := f.toRingHom.comp ((e i).toRingHom.comp (algebraMap (𝓞 K) K))
    change |g (conjugateDifferenceProduct a)| = _
    rw [conjugateDifferenceProduct, map_prod, Finset.abs_prod]
    refine Finset.prod_nbij' (fun σ ↦ e.symm (e i * σ)) (fun j ↦ (e i)⁻¹ * e j) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hσ
      simp [Equiv.symm_apply_eq, hσ]
    · intro j hj
      have hji : j ≠ i := by simpa using hj
      simpa [inv_mul_eq_one] using hji.symm
    · intro σ _
      simp
    · intro j _
      simp
    · intro σ _
      simp only [map_sub, t, Equiv.apply_symm_apply]
      change |f (e i (a : K)) - f (e i (σ (a : K)))| =
        |f (e i (σ (a : K))) - f (e i (a : K))|
      exact abs_sub_comm _ _
  rw [Finset.prod_congr rfl (fun i _ ↦ h i), ← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [abs_sub_comm (t i) (t j), ← pow_two, sq_abs]

private lemma difference_norm_upper {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (f : K →ₐ[ℚ] ℝ) (a : 𝓞 K) {B : ℝ}
    (hB : 2 ≤ B) (ha : |f a| ≤ B)
    (hsmall : ∀ σ : GalQ K, σ ≠ 1 → |f (σ (a : K))| ≤ 2) :
    |(Algebra.norm ℤ (conjugateDifferenceProduct a ^ 2) : ℝ)| ≤
      (2 * (B + 1) * Module.finrank ℚ K) ^ (4 * Module.finrank ℚ K) := by
  classical
  let d := Module.finrank ℚ K
  let e : Fin d ≃ GalQ K := Fintype.equivOfCardEq (by rw [Fintype.card_fin, real_galois_card])
  let j₀ := e.symm 1
  let t (i : Fin d) := f (e i (a : K))
  let P (j : Fin d) : Polynomial ℝ := if j.val = 0 then 1 else Chebyshev.C ℝ (j.val : ℤ)
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (P j).eval (t i)
  have hdet : M.det = (Matrix.vandermonde t).det := by
    symm
    apply Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    · intro i
      by_cases h : i.val = 0
      · simp [P, h]
      · simp [P, h, (cheb_monic_degree i.val (by omega)).2]
    · intro i
      by_cases h : i.val = 0
      · simp [P, h]
      · simp [P, h, (cheb_monic_degree i.val (by omega)).1]
  let b (i : Fin d) := 2 * (if i = j₀ then (B + 1) ^ d else 1)
  have hM (i j : Fin d) : |M i j| ≤ b i := by
    have hpow : 1 ≤ (B + 1) ^ d := one_le_pow₀ (by linarith)
    have hbi : 2 ≤ b i := by
      dsimp [b]
      split <;> linarith
    change |(P j).eval (t i)| ≤ b i
    by_cases hj : j.val = 0
    · simp [P, hj]
      linarith
    · rw [show P j = Chebyshev.C ℝ (j.val : ℤ) from ite_eq_right hj]
      by_cases hi : i = j₀
      · have ht : |t i| ≤ B := by simpa [hi, t, j₀] using ha
        refine (cheb_abs_le_pow hB ht j.val).trans ?_
        rw [show b i = 2 * (B + 1) ^ d by simp [b, hi]]
        gcongr
        · linarith
        · exact j.isLt.le
      · exact (cheb_abs_le_two (hsmall (e i) (fun h ↦ hi (e.injective (by simpa [j₀] using h))))
          j.val).trans hbi
  have hprod : ∏ i : Fin d, b i = (2 * (B + 1)) ^ d := by
    rw [mul_pow]
    rw [show (fun i ↦ b i) = (fun i ↦ 2 * if i = j₀ then (B + 1) ^ d else 1) from rfl,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.prod_eq_single j₀]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hbnd : |(Matrix.vandermonde t).det| ≤ (2 * (B + 1) * d) ^ d := by
    rw [← hdet, mul_pow]
    refine (abs_det_bound M b hM).trans ?_
    rw [hprod, mul_comm]
    gcongr
    exact_mod_cast Nat.factorial_le_pow d
  change |(Algebra.norm ℤ (conjugateDifferenceProduct a ^ 2) : ℝ)| ≤
    (2 * (B + 1) * d) ^ (4 * d)
  rw [map_pow, Int.cast_pow, abs_pow, difference_norm_eq_vandermonde f a e]
  change ((Matrix.vandermonde t).det ^ 2) ^ 2 ≤ _
  rw [← sq_abs (Matrix.vandermonde t).det, ← pow_mul, show 4 * d = d * 4 by omega,
    pow_mul (2 * (B + 1) * d)]
  exact pow_le_pow_left₀ (abs_nonneg _) hbnd 4

private lemma five_primes (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset ℕ, S.card = 5 ∧ ∀ p ∈ S, m < p ∧ p ≤ 32 * m ∧ p.Prime := by
  obtain ⟨p₁, hp₁, h₁, H₁⟩ := Nat.exists_prime_lt_and_le_two_mul m hm.ne'
  obtain ⟨p₂, hp₂, h₂, H₂⟩ := Nat.exists_prime_lt_and_le_two_mul p₁ hp₁.ne_zero
  obtain ⟨p₃, hp₃, h₃, H₃⟩ := Nat.exists_prime_lt_and_le_two_mul p₂ hp₂.ne_zero
  obtain ⟨p₄, hp₄, h₄, H₄⟩ := Nat.exists_prime_lt_and_le_two_mul p₃ hp₃.ne_zero
  obtain ⟨p₅, hp₅, h₅, H₅⟩ := Nat.exists_prime_lt_and_le_two_mul p₄ hp₄.ne_zero
  refine ⟨{p₁, p₂, p₃, p₄, p₅}, ?_, ?_⟩
  · have hne (a b : ℕ) (h : a < b) : a ≠ b := h.ne
    have hlt13 : p₁ < p₃ := by omega
    have hlt14 : p₁ < p₄ := by omega
    have hlt15 : p₁ < p₅ := by omega
    have hlt24 : p₂ < p₄ := by omega
    have hlt25 : p₂ < p₅ := by omega
    have hlt35 : p₃ < p₅ := by omega
    simp [Finset.card_insert_of_notMem, hne _ _ h₂, hne _ _ h₃, hne _ _ h₄, hne _ _ h₅,
      hlt13.ne, hlt14.ne, hlt15.ne, hlt24.ne, hlt25.ne, hlt35.ne]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by omega, by omega, by assumption⟩

private lemma bounded_exceptional_degree (B : ℝ) (hB : 2 ≤ B) :
    ∃ D : ℕ, ∀ {K : Type} [Field K] [NumberField K] [IsAbelianGalois ℚ K]
      (f : K →ₐ[ℚ] ℝ) (a : 𝓞 K), 2 < f a → f a ≤ B →
      Function.Injective (fun σ : GalQ K ↦ σ (a : K)) →
      (∀ σ : GalQ K, σ ≠ 1 → |f (σ (a : K))| ≤ 2) → Module.finrank ℚ K ≤ D := by
  classical
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ((B + 1) ^ 2) (by norm_num : 1 < (5 : ℝ) / 4)
  let T : ℕ := 64 * (c + 1)
  let D₀ := Nat.ceil ((2 * (B + 1) * (2 * T)) ^ 4) + 5
  have hT : 0 < T := by dsimp [T]; omega
  refine ⟨T * D₀, fun {K} _ _ _ f a ha hb hinj hsmall ↦ ?_⟩
  by_contra! hd
  let d := Module.finrank ℚ K
  let m := d / T
  have hdm : T * m ≤ d := by
    simpa [m, mul_comm] using Nat.div_mul_le_self d T
  have hm₀ : D₀ ≤ m := (Nat.le_div_iff_mul_le hT).mpr (by
    simpa [d, mul_comm] using hd.le)
  have hm : 5 ≤ m := by dsimp [D₀] at hm₀; omega
  have hdm' : d ≤ 2 * T * m := calc
    d ≤ T * (m + 1) := (Nat.lt_mul_div_succ d hT).le
    _ ≤ T * (2 * m) := Nat.mul_le_mul_left T (by omega)
    _ = 2 * T * m := by ring
  -- A large degree forces five primes of size comparable to d to ramify.
  obtain ⟨S, hScard, hS⟩ := five_primes m (by omega)
  have hram (p : ℕ) (hpS : p ∈ S) : (p : 𝓞 K) ∣ conjugateDifferenceProduct a ^ 2 := by
    obtain ⟨h₁, h₂, hp⟩ := hS p hpS
    let instPrime : Fact p.Prime := ⟨hp⟩
    apply ramified_dvd_difference_sq a p
    intro hu
    have hr := unramified_degree_estimate f a ha hb hsmall p (by omega) hu
    have hbound : d ≤ c * (p + 1) := by
      apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 5 / 4)).mp
      refine hr.trans ?_
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hc.le _
    have hb' : c * (p + 1) < T * m := by
      dsimp [T]
      nlinarith [Nat.mul_le_mul_left c (show p + 1 ≤ 33 * m by omega)]
    omega
  have hdvd : ((∏ p ∈ S, p : ℕ) : 𝓞 K) ∣ conjugateDifferenceProduct a ^ 2 := by
    rw [Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      change IsCoprime (p : 𝓞 K) (q : 𝓞 K)
      simpa only [map_natCast] using
        ((Nat.coprime_primes (hS p hp).2.2 (hS q hq).2.2).mpr hne).isCoprime.map
          (Int.castRingHom (𝓞 K))
    · exact hram
  have hl := norm_lower_of_dvd (pow_ne_zero 2 (difference_product_ne_zero a hinj)) hdvd
  have hu := difference_norm_upper f a hB
    (by rwa [abs_of_pos ((by norm_num : (0 : ℝ) < 2).trans ha)]) hsmall
  have hprod : (m : ℝ) ^ 5 ≤ (∏ p ∈ S, p : ℕ) := by
    rw [Nat.cast_prod, ← hScard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun p hp ↦ by exact_mod_cast (hS p hp).1.le)
  have hM : (2 * (B + 1) * (2 * T)) ^ 4 < (m : ℝ) := by
    have hh := Nat.le_ceil ((2 * (B + 1) * (2 * T)) ^ 4)
    refine hh.trans_lt ?_
    exact_mod_cast (show Nat.ceil ((2 * (B + 1) * (2 * T)) ^ 4) < m by
      dsimp [D₀] at hm₀
      omega)
  have hpow : (2 * (B + 1) * d) ^ 4 < (m : ℝ) ^ 5 := calc
    _ ≤ (2 * (B + 1) * (2 * T * m)) ^ 4 := by
      gcongr
      exact_mod_cast hdm'
    _ = (2 * (B + 1) * (2 * T)) ^ 4 * (m : ℝ) ^ 4 := by ring
    _ < _ := by
      rw [show (5 : ℕ) = 1 + 4 by decide, pow_add, pow_one]
      exact mul_lt_mul_of_pos_right hM (by positivity)
  have hh := pow_lt_pow_left₀ (hpow.trans_le hprod) (by positivity)
    (show d ≠ 0 by omega)
  rw [← pow_mul] at hh
  exact (not_lt_of_ge (hl.trans hu)) hh

private lemma real_embeddings_bound {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (f : K →ₐ[ℚ] ℝ) (a : K) (B : ℝ)
    (h : ∀ σ : GalQ K, |f (σ a)| ≤ B) :
    ∀ g : K →+* ℂ, ‖g a‖ ≤ B := by
  classical
  let F (σ : GalQ K) : K →ₐ[ℚ] ℂ :=
    (Complex.ofRealHom.comp (f.toRingHom.comp σ.toRingHom)).toRatAlgHom
  have hF : Function.Injective F := by
    intro u v huv
    ext x : 1
    exact f.injective (Complex.ofReal_injective (congr_fun (congrArg DFunLike.coe huv) x))
  have hs : Function.Surjective F :=
    ((Fintype.bijective_iff_injective_and_card F).mpr
      ⟨hF, by rw [real_galois_card, AlgHom.card]⟩).2
  intro φ
  obtain ⟨σ, hσ⟩ := hs φ.toRatAlgHom
  have hv : (f (σ a) : ℂ) = φ a := congrArg (fun ψ : K →ₐ[ℚ] ℂ ↦ ψ a) hσ
  rw [← hv, Complex.norm_real, Real.norm_eq_abs]
  exact h σ

/--
Resolved true for `N ≥ 4`: Calegari and Guo proved that for a fixed graph and number of attachment
points only finitely many abelian spiders are not Dynkin diagrams; a spoke graph with `N ≥ 4` arms
of positive length has a vertex of degree `N ≥ 4`, so none of them is a Dynkin diagram (`A_m`,
`D_m`, `E₆`, `E₇`, `E₈` have maximum degree at most `3`). Source: AimPL: Classifying fusion
categories, Problem 4.2 (N. Snyder), http://aimpl.org/fusioncat/4/; resolution: F. Calegari and Z.
Guo, Abelian spiders and real cyclotomic integers, Trans. Amer. Math. Soc. 370 (2018), no. 9,
6515-6533, arXiv:1502.00035, Theorem 1.1: for a fixed graph Γ and k there are only finitely many
abelian k-spiders Γ_k (paths of lengths r_i ≥ 0 attached at k not necessarily distinct vertices of
Γ; abelian: ℚ(λ²) abelian, λ the Perron-Frobenius eigenvalue) which are not Dynkin diagrams; here Γ
is a single vertex and k = N, https://doi.org/10.1090/tran/7237.
-/
public theorem abelianSpokeTuplesFiniteManyArms_holds : abelianSpokeTuplesFiniteManyArms := by
  classical
  intro N hN
  let B : ℝ := (N : ℝ) ^ 2
  have hB : 2 ≤ B := by
    have h : (4 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [B]
    nlinarith
  obtain ⟨D, hD⟩ := bounded_exceptional_degree B hB
  let M : ℕ := Nat.ceil (B ^ D * (2 : ℝ) ^ D)
  let U := Set.Icc (-(M : ℤ)) (M : ℤ)
  let X : (Fin N → ℕ) → ℝ := fun ℓ ↦ spokeNorm ℓ ^ 2
  apply Set.Finite.of_finite_fibers X
  · apply ((Polynomial.bUnion_roots_finite (algebraMap ℤ ℝ) D
      (U := U) (Set.finite_Icc _ _)).insert 4).subset
    rintro y ⟨ℓ, hℓ, rfl⟩
    obtain ⟨hℓ, hA⟩ := hℓ
    obtain ⟨hlo, hhi⟩ := spoke_norm_bounds ℓ hN hℓ
    have hr : X ℓ ≤ B := by dsimp [X, B]; gcongr
    have h4 : 4 ≤ X ℓ := by dsimp [X]; nlinarith
    by_cases h : X ℓ = 4
    · exact Set.mem_insert_iff.mpr (Or.inl h)
    apply Set.mem_insert_iff.mpr ∘ Or.inr
    obtain ⟨hI, hrroot⟩ := spoke_integral_and_conjugates ℓ hN hℓ
    let y := X ℓ
    have hy : 4 < y := lt_of_le_of_ne h4 (Ne.symm h)
    let K := IntermediateField.adjoin ℚ ({y} : Set ℝ)
    let instAbelian : IsAbelianGalois ℚ K := hA
    have hQ : IsIntegral ℚ y := hI.tower_top
    let pb := IntermediateField.adjoin.powerBasis hQ
    let instNumberField : NumberField K := { to_finiteDimensional := pb.finite }
    let f : K →ₐ[ℚ] ℝ := K.val
    let g : K := pb.gen
    have hg : f g = y := by simp [f, g, pb, IntermediateField.adjoin.powerBasis_gen]
    have hIg : IsIntegral ℤ g := by
      apply isIntegral_algebraMap_iff (B := ℝ) |>.mp
      exact hg ▸ hI
    let a : 𝓞 K := ⟨g - 2, hIg.sub (isIntegral_natCast (R := ℤ) 2)⟩
    have ha : f (a : K) = y - 2 := by
      change f (g - 2) = _
      rw [map_sub, map_ofNat, hg]
    have heval (σ : GalQ K) : ((minpoly ℚ y).map (algebraMap ℚ ℝ)).IsRoot (f (σ g)) := by
      rw [Polynomial.IsRoot, eval_map_algebraMap]
      have hmin : minpoly ℚ g = minpoly ℚ y := by
        rw [← hg]
        exact (minpoly.algHom_eq f f.injective g).symm
      rw [← hmin, aeval_algHom_apply f, aeval_algHom_apply σ, minpoly.aeval, map_zero, map_zero]
    have hinj : Function.Injective (fun σ : GalQ K ↦ σ (a : K)) := by
      intro u v huv
      have he : u.toAlgHom = v.toAlgHom := by
        apply pb.algHom_ext
        change u (g - 2) = v (g - 2) at huv
        change u g = v g
        simpa only [map_sub, map_ofNat, sub_left_inj] using huv
      ext x : 1
      exact DFunLike.congr_fun he x
    have hgood (σ : GalQ K) (hs : σ ≠ 1) : |f (σ (a : K))| ≤ 2 := by
      obtain ⟨h0, hh⟩ := hrroot _ (heval σ)
      have hn : f (σ g) ≠ y := by
        intro he
        apply hs
        apply hinj
        change σ (g - 2) = g - 2
        rw [map_sub, map_ofNat]
        congr 1
        exact f.injective (he.trans hg.symm)
      have hle := hh.resolve_right hn
      change |f (σ (g - 2))| ≤ 2
      rw [map_sub, map_ofNat, map_sub, map_ofNat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd := hD f a (by rw [ha]; linarith) (by rw [ha]; linarith) hinj hgood
    have hbeddings : ∀ σ : K →+* ℂ, ‖σ g‖ ≤ B := by
      apply real_embeddings_bound f g B
      intro σ
      obtain ⟨hzero, hh⟩ := hrroot _ (heval σ)
      rw [abs_of_nonneg hzero]
      rcases hh with hs | hs
      · have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
        exact hs.trans (by dsimp [B]; nlinarith)
      · exact hs.trans_le hr
    have hpol : (minpoly ℤ g).natDegree ≤ D := by
      have hh := (minpoly.monic hIg).natDegree_map (algebraMap ℤ ℚ)
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hIg] at hh
      rw [← hh]
      change (minpoly ℚ pb.gen).natDegree ≤ D
      rwa [pb.natDegree_minpoly, ← pb.finrank]
    have hcoeff (i : ℕ) : (minpoly ℤ g).coeff i ∈ U := by
      change -(M : ℤ) ≤ _ ∧ _ ≤ (M : ℤ)
      rw [← abs_le, ← Int.cast_le (R := ℝ), Int.cast_abs]
      have hh := NumberField.Embeddings.coeff_bdd_of_norm_le hbeddings i
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hIg, coeff_map, eq_intCast,
        Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by linarith : 1 ≤ B)] at hh
      refine (hh.trans (?_ : _ ≤ B ^ D * (2 : ℝ) ^ D)).trans
        (Nat.le_ceil (B ^ D * (2 : ℝ) ^ D))
      apply mul_le_mul
      · exact pow_le_pow_right₀ (by linarith) hd
      · refine le_trans (?_ : _ ≤ (2 : ℝ) ^ Module.finrank ℚ K)
          (pow_le_pow_right₀ (by norm_num) hd)
        exact_mod_cast Nat.choose_le_two_pow (Module.finrank ℚ K) (Module.finrank ℚ K / 2)
      · positivity
      · positivity
    apply Set.mem_iUnion.mpr
    refine ⟨minpoly ℤ g, Set.mem_iUnion.mpr ⟨⟨hpol, hcoeff⟩, ?_⟩⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
    · rw [Polynomial.IsRoot, eval_map_algebraMap]
      change aeval y (minpoly ℤ g) = 0
      rw [← hg]
      change aeval ((f.restrictScalars ℤ) g) (minpoly ℤ g) = 0
      rw [aeval_algHom_apply (f.restrictScalars ℤ), minpoly.aeval, map_zero]
    · exact ((minpoly.monic hIg).map (algebraMap ℤ ℝ)).ne_zero
  · intro y _
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro ℓ hℓ m hm hne hle
    have hh := spoke_norm_lt (by omega) hℓ.1.1 hle hne
    have h₁ := (spoke_norm_bounds ℓ hN hℓ.1.1).1
    have h₂ := (spoke_norm_bounds m hN hm.1.1).1
    have he₁ : spokeNorm ℓ ^ 2 = y := hℓ.2
    have he₂ : spokeNorm m ^ 2 = y := hm.2
    nlinarith

end MathlibExt.GraphTheory.AbelianSpokeGraphFinitenessAIMOtherProblem50Wanted

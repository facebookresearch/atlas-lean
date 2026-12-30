/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReducedCoordinates
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Reduced Jacobian of a conserved-pool network

`conservedPoolReducedJacobian` is the matrix of the linearisation in reduced coordinates.
`conservedPoolReducedJacobian_spec` identifies the derivative, describes its behaviour under
changes of basis and gives two criteria for its invertibility and a necessary rank condition
on the full Jacobian.
-/

namespace MathlibExt.Biology.Dynamics.SystemsBiology

open Matrix WantedExt.Biology.ReducedCoordinatesWanted

variable {M R : Type*} [Fintype M] [Fintype R] {q p : ℕ}

/-- **Reduced Jacobian of a conserved-pool network (Lean definition).**
For finite sets of metabolites $M$ and reactions $R$ and a natural number $q$,
let $B$ be a real matrix of size $|M| \times q$ and $N_R$ one of size $q \times |R|$.
Given real enzyme levels $e_i$, rate laws $f_i : \mathbb{R}^M \to \mathbb{R}$ and a
state $s \in \mathbb{R}^M$, let $E$ be the matrix of the derivative at $s$ of the flux
map $x \mapsto (e_i f_i(x))_{i \in R}$. The reduced Jacobian is $N_R E B$.
The Lean definition takes the derivative to be zero if the flux map is not differentiable at $s$.
It allows empty index sets and $q = 0$.

Source: [K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes, *Towards a genome-scale
kinetic model of cellular metabolism* (Methods, Control analysis,
equations (6) and (7)) (not read; unverified)][smallbone2010kinetic] (not read; unverified). -/
public noncomputable def conservedPoolReducedJacobian [DecidableEq M]
    (NR : Matrix (Fin q) R ℝ) (B : Matrix M (Fin q) ℝ)
    (f : R → (M → ℝ) → ℝ) (e : R → ℝ) (s : M → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  NR * LinearMap.toMatrix' (fderiv ℝ (flux f e) s).toLinearMap * B

private theorem poolJacobian_regular (N : Matrix M R ℝ) (B : Matrix M (Fin q) ℝ)
    (L : Matrix (Fin p) M ℝ) (NR : Matrix (Fin q) R ℝ) (E : Matrix R M ℝ)
    (hq : N.rank = q) (hp : p = Fintype.card M - q)
    (hBL : IsConservedPoolPresentation N B L) (hN : N = B * NR) :
    let J := NR * E * B
    let A := N * E
    (IsUnit J ↔ Set.BijOn A.mulVec (LinearMap.range N.mulVecLin) (LinearMap.range N.mulVecLin)) ∧
    (IsUnit J ↔ (fromRows A L).rank = Fintype.card M) ∧
    (IsUnit J → A.rank = N.rank) := by
  classical
  intro J A
  obtain ⟨_, _, _, _, hLB, hker, hrange, _⟩ :=
    exists_reduced_stoichiometric_matrix N q p hq hp B L hBL
  have hinj := Matrix.mulVec_injective_iff.mpr hBL.1
  have hAB (w : Fin q → ℝ) : A *ᵥ (B *ᵥ w) = B *ᵥ (J *ᵥ w) := by
    simp only [A, J, hN, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hbij : IsUnit J ↔
      Set.BijOn A.mulVec (LinearMap.range N.mulVecLin) (LinearMap.range N.mulVecLin) := by
    rw [hrange]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨J *ᵥ x, (hAB x).symm⟩
      · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
        change A *ᵥ (B *ᵥ x) = A *ᵥ (B *ᵥ y) at hxy
        rw [hAB, hAB] at hxy
        rw [Matrix.mulVec_injective_iff_isUnit.mpr h (hinj hxy)]
      · rintro _ ⟨y, rfl⟩
        obtain ⟨x, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h y
        exact ⟨B *ᵥ x, ⟨x, rfl⟩, hAB x⟩
    · intro h
      apply Matrix.mulVec_injective_iff_isUnit.mp
      intro x y hxy
      apply hinj
      apply h.2.1 ⟨x, rfl⟩ ⟨y, rfl⟩
      simp only [Matrix.mulVecLin_apply, hAB, hxy]
  refine ⟨hbij, ?_, ?_⟩
  · have hstack : Function.Injective (fromRows A L).mulVec ↔
        (fromRows A L).rank = Fintype.card M := by
      rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
        Matrix.rank_eq_finrank_span_cols, Set.finrank, eq_comm]
    rw [← hstack]
    constructor
    · intro h x y hxy
      have hL : L *ᵥ x = L *ᵥ y := funext fun i => congrFun hxy (.inr i)
      have hA : A *ᵥ x = A *ᵥ y := funext fun i => congrFun hxy (.inl i)
      -- Equal pool totals put the difference in the stoichiometric subspace.
      have hmem : x - y ∈ LinearMap.range N.mulVecLin := by
        rw [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hL, sub_self]
      apply sub_eq_zero.mp
      apply (hbij.mp h).2.1 hmem (Submodule.zero_mem _)
      rw [Matrix.mulVec_sub, hA, sub_self, Matrix.mulVec_zero]
    · intro h
      apply Matrix.mulVec_injective_iff_isUnit.mp
      intro x y hxy
      apply hinj
      apply h
      rw [fromRows_mulVec, fromRows_mulVec, hAB, hAB, hxy]
      simp only [Matrix.mulVec_mulVec, hLB, zero_mulVec]
  · intro h
    refine le_antisymm (Matrix.rank_mul_le_left N E) (Submodule.finrank_mono ?_)
    intro y hy
    obtain ⟨x, _, hx⟩ := (hbij.mp h).2.2 hy
    exact ⟨x, hx⟩

/-- **Reduced Jacobian of a conserved-pool network.** Let `N` be a finite real
stoichiometric matrix of rank `q`, with `p = |M| - q` conserved pools, presentation
`(B, L)` and factorisation `N = B * NR`. At arbitrary enzyme levels `e` and a state
`s` where all rate laws `f i` are differentiable, the unscaled elasticity `E` is the
matrix of the concentration derivative of `flux f e`. Its entry `(i, m)` is `e i`
times the partial derivative of `f i` in coordinate `m`. The reduced steady-state
map in coordinates centred at `s` has derivative `J = NR * E * B` at zero.

For each invertible change `B ↦ B * P`, `NR ↦ P⁻¹ * NR`, the new matrix is
`P⁻¹ * J * P` with unchanged determinant, invertibility, characteristic polynomial
and complex spectrum. Invertibility is equivalent both to bijectivity of `N * E`
on the image of `N` and to full column rank of `N * E` stacked above `L`. It implies
that `N * E` and `N` have equal rank. These conclusions are derived here, including
when `q` or `p` is zero; no steady-state or positivity assumption is required.

Source: [K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes, *Towards a genome-scale
kinetic model of cellular metabolism* (Methods, Control analysis, equations (6) and (7);
Results, Control analysis) (not read; unverified)][smallbone2010kinetic]. -/
public theorem conservedPoolReducedJacobian_spec [DecidableEq M]
    (N : Matrix M R ℝ) (B : Matrix M (Fin q) ℝ) (L : Matrix (Fin p) M ℝ)
    (NR : Matrix (Fin q) R ℝ) (hq : N.rank = q) (hp : p = Fintype.card M - q)
    (hBL : IsConservedPoolPresentation N B L) (hN : N = B * NR)
    (f : R → (M → ℝ) → ℝ) (e : R → ℝ) (s : M → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) s) :
    let E := LinearMap.toMatrix' (fderiv ℝ (flux f e) s).toLinearMap
    let J := conservedPoolReducedJacobian NR B f e s
    let A := N * E
    (∀ i m, E i m = e i * fderiv ℝ (f i) s (Pi.single m 1)) ∧
    J = NR * E * B ∧
    HasFDerivAt (fun z => NR *ᵥ flux f e (s + B *ᵥ z)) J.mulVecLin.toContinuousLinearMap 0 ∧
    (∀ P : Matrix (Fin q) (Fin q) ℝ, IsUnit P →
      let J' := conservedPoolReducedJacobian (P⁻¹ * NR) (B * P) f e s
      J' = P⁻¹ * J * P ∧ J'.det = J.det ∧ (IsUnit J' ↔ IsUnit J) ∧
        J'.charpoly = J.charpoly ∧
        spectrum ℂ (J'.map (algebraMap ℝ ℂ)) = spectrum ℂ (J.map (algebraMap ℝ ℂ))) ∧
    (IsUnit J ↔ Set.BijOn A.mulVec (LinearMap.range N.mulVecLin) (LinearMap.range N.mulVecLin)) ∧
    (IsUnit J ↔ (fromRows A L).rank = Fintype.card M) ∧
    (IsUnit J → A.rank = N.rank) := by
  intro E J A
  have hv : DifferentiableAt ℝ (flux f e) s :=
    differentiableAt_pi.mpr fun i => (hf i).const_mul (e i)
  refine ⟨?_, rfl, ?_, ?_, poolJacobian_regular N B L NR E hq hp hBL hN⟩
  · intro i m
    have hi := fderiv_apply hv i
    change fderiv ℝ (fun x => e i * f i x) s = _ at hi
    rw [fderiv_const_mul (hf i)] at hi
    exact DFunLike.congr_fun hi.symm (Pi.single m 1)
  · let b := B.mulVecLin.toContinuousLinearMap
    let r := NR.mulVecLin.toContinuousLinearMap
    have hb : HasFDerivAt (fun z => s + B *ᵥ z) b 0 := b.hasFDerivAt.const_add s
    have hd : HasFDerivAt (flux f e) (fderiv ℝ (flux f e) s) (s + B *ᵥ 0) := by
      rw [Matrix.mulVec_zero, add_zero]
      exact hv.hasFDerivAt
    have hJ : J.mulVecLin.toContinuousLinearMap = r.comp ((fderiv ℝ (flux f e) s).comp b) := by
      ext w i
      change ((NR * E * B) *ᵥ w) i = (NR *ᵥ fderiv ℝ (flux f e) s (B *ᵥ w)) i
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      rfl
    rw [hJ]
    have hcomp := hd.comp (f := fun z => s + B *ᵥ z) 0 hb
    exact r.hasFDerivAt.comp 0 hcomp
  · intro P hP J'
    have hconj : J' = P⁻¹ * J * P := by
      simp only [J', J, conservedPoolReducedJacobian, Matrix.mul_assoc]
    have hdet : J'.det = J.det := hconj ▸ Matrix.det_conj' hP J
    have hchar : J'.charpoly = J.charpoly := by
      rw [hconj]
      exact Matrix.charpoly_units_conj' hP.unit J
    refine ⟨hconj, hdet, ?_, hchar, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet]
    · ext μ
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
        Matrix.charpoly_map, Matrix.charpoly_map, hchar]

end MathlibExt.Biology.Dynamics.SystemsBiology

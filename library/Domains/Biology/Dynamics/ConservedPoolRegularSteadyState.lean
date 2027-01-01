/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ConservedPoolReducedJacobian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Regular steady states with fixed conserved pools

Regularity is tested on the stoichiometric subspace. Changing either basis preserves the
condition when the pool totals are transformed with the rows of the conservation matrix.
-/

namespace MathlibExt.Biology.Dynamics.SystemsBiology

open Matrix Filter Topology WantedExt.Biology.ReducedCoordinatesWanted

variable {M R : Type*} [Fintype M] [Fintype R] [DecidableEq M] {q p : ℕ}

/-- **Regular steady state with fixed conserved pools.** For finite metabolite and reaction
sets, `B` and `L` present the stoichiometric matrix `N`, with `N = B * NR`. The state map `σ`
is differentiable at `e₀`, and every rate law `f i` is differentiable at `σ e₀`. On one
neighbourhood of `e₀` the fluxes `e i * f i (σ e)` balance and the totals `L σ(e)` equal `T`.
The reduced Jacobian at `(e₀, σ e₀)` is invertible. No positivity or nonemptiness is required.

Source: [K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes, *Towards a genome-scale
kinetic model of cellular metabolism* (Methods, Control analysis, equations (7)–(9), for
the reduced dynamics and perturbed steady state)][smallbone2010kinetic]. -/
public structure IsConservedPoolRegularSteadyState (N : Matrix M R ℝ) (B : Matrix M (Fin q) ℝ)
    (L : Matrix (Fin p) M ℝ) (NR : Matrix (Fin q) R ℝ) (f : R → (M → ℝ) → ℝ)
    (σ : (R → ℝ) → M → ℝ) (e₀ : R → ℝ) (T : Fin p → ℝ) : Prop where
  /-- The columns of `B` span the image and the rows of `L` span the left kernel, as bases. -/
  presentation : IsConservedPoolPresentation N B L
  /-- Factorization through the reduced stoichiometric matrix. -/
  factor : N = B * NR
  /-- Differentiability of the state map at the base enzyme levels. -/
  differentiableAt_steady : DifferentiableAt ℝ σ e₀
  /-- Differentiability of each rate law at the base state. -/
  differentiableAt_rate : ∀ i, DifferentiableAt ℝ (f i) (σ e₀)
  /-- Balance and fixed totals hold throughout a neighbourhood of `e₀`. -/
  steady : ∀ᶠ e in 𝓝 e₀, N *ᵥ flux f e (σ e) = 0 ∧ L *ᵥ σ e = T
  /-- Invertibility in reduced coordinates. -/
  regular : IsUnit (conservedPoolReducedJacobian NR B f e₀ (σ e₀))

/-- **Change of coordinates and the case of no pools.** For a finite real matrix `N` of rank
`q`, let `p = |M| - q` and fix a conserved-pool presentation `B, L` with `N = B * NR`.
Every other such factorization and presentation is related by invertible matrices `P, Q`:
`B' = B P`, `NR' = P⁻¹ NR`, `L' = Q L`. For any rate laws, state map and base enzyme levels,
regularity at totals `T` is then equivalent to regularity at `Q T` in the new coordinates.
When `p = 0` it is equivalent to full-state regularity. -/
public theorem conservedPoolRegularSteadyState_spec
    (N : Matrix M R ℝ) (B : Matrix M (Fin q) ℝ) (L : Matrix (Fin p) M ℝ)
    (NR : Matrix (Fin q) R ℝ) (hq : N.rank = q) (hp : p = Fintype.card M - q)
    (hBL : IsConservedPoolPresentation N B L) (hN : N = B * NR)
    (f : R → (M → ℝ) → ℝ) (σ : (R → ℝ) → M → ℝ) (e₀ : R → ℝ) :
    (∀ (B' : Matrix M (Fin q) ℝ) (L' : Matrix (Fin p) M ℝ) (NR' : Matrix (Fin q) R ℝ),
      IsConservedPoolPresentation N B' L' → N = B' * NR' →
      ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ),
        IsUnit P ∧ IsUnit Q ∧ B' = B * P ∧ NR' = P⁻¹ * NR ∧ L' = Q * L ∧
        ∀ T, IsConservedPoolRegularSteadyState N B L NR f σ e₀ T ↔
          IsConservedPoolRegularSteadyState N B' L' NR' f σ e₀ (Q *ᵥ T)) ∧
    (p = 0 → ∀ T, IsConservedPoolRegularSteadyState N B L NR f σ e₀ T ↔
      IsRegularSteadyState N f σ e₀) := by
  obtain ⟨NR₀, -, uniq, -, -, -, -, -, -, -, -, changeBasis, -, noPools⟩ :=
    exists_reduced_stoichiometric_matrix N q p hq hp B L hBL
  obtain rfl := uniq NR hN
  constructor
  · intro B' L' NR' hBL' hN'
    obtain ⟨P, Q, hP, hQ, hB, hNR, hL, htot⟩ := changeBasis B' L' hBL'
    have hR := hNR NR' hN'
    refine ⟨P, Q, hP, hQ, hB, hR, hL, fun T ↦ ?_⟩
    have reg (hf : ∀ i, DifferentiableAt ℝ (f i) (σ e₀)) :
        IsUnit (conservedPoolReducedJacobian NR' B' f e₀ (σ e₀)) ↔
          IsUnit (conservedPoolReducedJacobian NR B f e₀ (σ e₀)) := by
      rw [hB, hR]
      have hs := conservedPoolReducedJacobian_spec N B L NR hq hp hBL hN f e₀ (σ e₀) hf
      exact (hs.2.2.2.1 P hP).2.2.1
    constructor
    · intro h
      refine ⟨hBL', hN', h.differentiableAt_steady, h.differentiableAt_rate, ?_,
        (reg h.differentiableAt_rate).mpr h.regular⟩
      exact h.steady.mono fun e he ↦ ⟨he.1, by rw [(htot _).1, he.2]⟩
    · intro h
      refine ⟨hBL, hN, h.differentiableAt_steady, h.differentiableAt_rate, ?_,
        (reg h.differentiableAt_rate).mp h.regular⟩
      exact h.steady.mono fun e he ↦ ⟨he.1, Matrix.mulVec_injective_iff_isUnit.mpr hQ
        ((htot _).1.symm.trans he.2)⟩
  · intro h0 T
    obtain ⟨hempty, hbij⟩ := noPools h0
    let J := conservedPoolReducedJacobian NR B f e₀ (σ e₀)
    let F := fun δ : M → ℝ ↦ N *ᵥ fun i ↦ e₀ i * fderiv ℝ (f i) (σ e₀) δ
    have reg (hf : ∀ i, DifferentiableAt ℝ (f i) (σ e₀)) : IsUnit J ↔ Function.Injective F := by
      have hv : DifferentiableAt ℝ (flux f e₀) (σ e₀) :=
        differentiableAt_pi.mpr fun i ↦ (hf i).const_mul (e₀ i)
      have comm (z : Fin q → ℝ) : F (B *ᵥ z) = B *ᵥ (J *ᵥ z) := by
        have hJ := (conservedPoolReducedJacobian_spec N B L NR hq hp hBL hN f e₀ (σ e₀) hf).2.1
        unfold F J
        rw [hJ, hN, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          LinearMap.toMatrix'_mulVec]
        congr 2
        funext i
        have hi := fderiv_apply hv i
        change fderiv ℝ (fun x ↦ e₀ i * f i x) (σ e₀) = _ at hi
        rw [fderiv_const_mul (hf i)] at hi
        exact DFunLike.congr_fun hi (B *ᵥ z)
      rw [← Matrix.mulVec_injective_iff_isUnit]
      have hBi : Function.Injective B.mulVec := hbij.1
      constructor
      · intro hinj x y hxy
        obtain ⟨u, rfl⟩ := hbij.2 x
        obtain ⟨v, rfl⟩ := hbij.2 y
        simp only [Matrix.mulVecLin_apply, comm] at hxy ⊢
        rw [hinj (hBi hxy)]
      · intro hinj u v huv
        exact hBi (hinj (by rw [comm, comm, huv]))
    constructor
    · intro h
      exact ⟨h.differentiableAt_steady, h.differentiableAt_rate, h.steady.mono fun _ he ↦ he.1,
        (reg h.differentiableAt_rate).mp h.regular⟩
    · intro h
      exact ⟨hBL, hN, h.differentiableAt_steady, h.differentiableAt_rate,
        h.steady.mono fun _ he ↦ ⟨he, Subsingleton.elim _ _⟩,
        (reg h.differentiableAt_rate).mpr h.regular⟩

end MathlibExt.Biology.Dynamics.SystemsBiology

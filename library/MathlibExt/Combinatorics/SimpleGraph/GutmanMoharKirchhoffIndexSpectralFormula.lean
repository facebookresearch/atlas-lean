/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.EffectiveResistance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import MathlibExt.Combinatorics.EndpointMapMultigraph.DartLaplacian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gutman–Mohar Kirchhoff index spectral theorem

For a connected simple graph on $n$ vertices, the Kirchhoff index, the sum of the effective
resistances over all pairs of vertices with a unit resistor on every edge, equals $n$ times the
sum of the reciprocals of the nonzero Laplacian eigenvalues.
-/

@[expose] public section

namespace SimpleGraph

open Matrix

/-- **Edges as unit resistors.** The edges of a simple graph $G$ on the vertex set
$\{0, \dots, n - 1\}$, each listed once as a pair $(u, v)$ of adjacent vertices with $u < v$.
With the two ends of each pair as its end points and weight $1$ on every edge, this is the
electrical network with a unit resistor on every edge of $G$.

Source: derived here. -/
abbrev UnitResistorEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- **Kirchhoff index.** For a simple graph $G$ on the vertex set $\{0, \dots, n - 1\}$ with a
unit resistor on every edge,

$$Kf(G) = \sum_{x < y} r(x, y),$$

the sum over unordered pairs of distinct vertices of the effective resistance $r(x, y)$ between
$x$ and $y$. Here $r(x, y)$ is the reciprocal of the effective conductance between $x$ and $y$,
the infimum of the Laplacian energy $p^{\mathsf T} L p$ over all potentials $p$ with $p(x) = 0$
and $p(y) = 1$, where $L$ is the Laplacian of $G$, with the convention that the reciprocal of
$0$ is $0$. In particular $r(x, y) = 0$ when $x$ and $y$ lie in different connected components
of $G$, where the effective conductance is $0$; for a disconnected graph, $Kf(G)$ is therefore
the sum of $r(x, y)$ over the pairs of distinct vertices in the same component.

Source: P. Milošević, E. Milovanović, M. Matejić and I. Milovanović,
*On relations between Kirchhoff index, Laplacian energy, Laplacian-energy-like invariant and degree
deviation of graphs*, Filomat 34(3) (2020) 1025–1033, https://doi.org/10.2298/FIL2003025M
(Section 1, p. 1026), which defines $Kf(G)$ as the sum over $i < j$ of the resistance distances
$r_{ij}$, the resistance between $i$ and $j$ when every edge is a unit resistor, crediting the
resistance distance to D. J. Klein and M. Randić (1993). The description of $r(x, y)$ through the
Laplacian energy and the convention for vertices in different components are derived here. -/
noncomputable def resistanceKirchhoffIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n,
    if x < y then
      EndpointMapMultigraph.effectiveResistance (fun e : UnitResistorEdge G ↦ e.1.1)
        (fun e : UnitResistorEdge G ↦ e.1.2) (fun _ ↦ 1) x y
    else 0

private theorem laplacian_unitResistorEdge_eq_lapMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    EndpointMapMultigraph.laplacian
        (fun e : UnitResistorEdge G ↦ e.1.1) (fun e : UnitResistorEdge G ↦ e.1.2)
        (fun _ ↦ (1 : ℝ)) =
      G.lapMatrix ℝ := by
  let e : G.Dart ≃ UnitResistorEdge G ⊕ UnitResistorEdge G :=
    { toFun := fun d ↦
        if h : d.fst < d.snd then
          Sum.inl ⟨(d.fst, d.snd), h, d.adj⟩
        else
          Sum.inr ⟨(d.snd, d.fst), lt_of_le_of_ne (le_of_not_gt h) d.adj.ne.symm, d.adj.symm⟩
      invFun := Sum.elim
        (fun u ↦ ⟨(u.1.1, u.1.2), u.2.2⟩)
        (fun u ↦ ⟨(u.1.2, u.1.1), u.2.2.symm⟩)
      left_inv := fun d ↦ by
        dsimp only
        split_ifs <;> ext <;> rfl
      right_inv := by
        rintro (u | u)
        · simp [u.2.1]
        · have h : ¬ u.1.2 < u.1.1 := not_lt_of_gt u.2.1
          simp [h] }
  rw [← EndpointMapMultigraph.laplacian_dart_eq_lapMatrix G]
  ext u v
  simp only [EndpointMapMultigraph.laplacian_apply]
  have hdart :
      (∑ d : G.Dart, (1 / 2 : ℝ) *
        EndpointMapMultigraph.orientedIncidence (fun d : G.Dart ↦ d.fst) (fun d ↦ d.snd) u d *
        EndpointMapMultigraph.orientedIncidence (fun d : G.Dart ↦ d.fst) (fun d ↦ d.snd) v d) =
      ∑ s : UnitResistorEdge G ⊕ UnitResistorEdge G, (1 / 2 : ℝ) *
        EndpointMapMultigraph.orientedIncidence (fun d : G.Dart ↦ d.fst) (fun d ↦ d.snd) u
          (e.symm s) *
        EndpointMapMultigraph.orientedIncidence (fun d : G.Dart ↦ d.fst) (fun d ↦ d.snd) v
          (e.symm s) :=
    Fintype.sum_equiv e _ _ fun d ↦ by simp
  rw [hdart, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : EndpointMapMultigraph.orientedIncidence (fun d : G.Dart ↦ d.fst) (fun d ↦ d.snd) u
      (e.symm (Sum.inl r)) =
      EndpointMapMultigraph.orientedIncidence (fun r : UnitResistorEdge G ↦ r.1.1)
        (fun r ↦ r.1.2) u r := rfl
  have h2 : EndpointMapMultigraph.orientedIncidence (fun d : G.Dart ↦ d.fst) (fun d ↦ d.snd) v
      (e.symm (Sum.inl r)) =
      EndpointMapMultigraph.orientedIncidence (fun r : UnitResistorEdge G ↦ r.1.1)
        (fun r ↦ r.1.2) v r := rfl
  have h3 : EndpointMapMultigraph.orientedIncidence (fun d : G.Dart ↦ d.fst) (fun d ↦ d.snd) u
      (e.symm (Sum.inr r)) =
      -EndpointMapMultigraph.orientedIncidence (fun r : UnitResistorEdge G ↦ r.1.1)
        (fun r ↦ r.1.2) u r := by
    simp [e, EndpointMapMultigraph.orientedIncidence_apply]
  have h4 : EndpointMapMultigraph.orientedIncidence (fun d : G.Dart ↦ d.fst) (fun d ↦ d.snd) v
      (e.symm (Sum.inr r)) =
      -EndpointMapMultigraph.orientedIncidence (fun r : UnitResistorEdge G ↦ r.1.1)
        (fun r ↦ r.1.2) v r := by
    simp [e, EndpointMapMultigraph.orientedIncidence_apply]
  rw [h1, h2, h3, h4]
  ring

private theorem effectiveResistance_self_unit {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : Fin n) :
    EndpointMapMultigraph.effectiveResistance
        (fun e : UnitResistorEdge G ↦ e.1.1) (fun e : UnitResistorEdge G ↦ e.1.2)
        (fun _ ↦ (1 : ℝ)) x x = 0 := by
  rw [EndpointMapMultigraph.effectiveResistance, EndpointMapMultigraph.effectiveConductance]
  have hempty : {q : ℝ | ∃ p : Fin n → ℝ, p x = 0 ∧ p x = 1 ∧
      q = p ⬝ᵥ (EndpointMapMultigraph.laplacian (fun e : UnitResistorEdge G ↦ e.1.1)
        (fun e : UnitResistorEdge G ↦ e.1.2) (fun _ ↦ (1 : ℝ)) *ᵥ p)} = ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hp0 hp1
    rw [hp0] at hp1
    exact absurd hp1 zero_ne_one
  rw [hempty, Real.sInf_empty, _root_.inv_zero]

private theorem card_filter_eigenvalues_eq_zero_lapMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    (Finset.univ.filter fun i : Fin n ↦
      (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0).card = 1 := by
  classical
  have hcard : Fintype.card G.ConnectedComponent = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk hG.nonempty.some,
      fun c ↦ hG.preconnected.subsingleton_connectedComponent.elim _ _⟩
  have hker : Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).toLin') = 1 := by
    rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix, hcard]
  have hnull := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).toLin'
  have hrange : Module.finrank ℝ (LinearMap.range (G.lapMatrix ℝ).toLin') =
      (G.lapMatrix ℝ).rank := rfl
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hne : (G.lapMatrix ℝ).rank =
      (Finset.univ.filter fun i : Fin n ↦
        (G.isHermitian_lapMatrix ℝ).eigenvalues i ≠ 0).card := by
    rw [(G.isHermitian_lapMatrix ℝ).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun i : Fin n ↦
      (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0).card +
      (Finset.univ.filter fun i : Fin n ↦
        (G.isHermitian_lapMatrix ℝ).eigenvalues i ≠ 0).card = n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h2 h1)]
    have hun : (Finset.univ.filter fun i : Fin n ↦
        (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0) ∪
        (Finset.univ.filter fun i : Fin n ↦
          (G.isHermitian_lapMatrix ℝ).eigenvalues i ≠ 0) = Finset.univ := by
      ext i
      simp [em]
    rw [hun, Finset.card_univ, Fintype.card_fin]
  omega

private theorem resistanceKirchhoffIndex_eq_spectral_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    resistanceKirchhoffIndex G = (n : ℝ) *
      ∑ i : Fin n, if (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0 then 0
        else 1 / (G.isHermitian_lapMatrix ℝ).eigenvalues i := by
  classical
  let hH := G.isHermitian_lapMatrix ℝ
  let μ : Fin n → ℝ := hH.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := fun i ↦ if μ i = 0 then 0 else (μ i)⁻¹
  let Lp : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d * Uᵀ
  have hstarU : (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
    change Uᴴ = Uᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUTU : Uᵀ * U = 1 := by
    rw [← hstarU]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := by
    rw [← hstarU]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : G.lapMatrix ℝ = U * Matrix.diagonal μ * Uᵀ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, hstarU, Function.comp_def, RCLike.ofReal_real_eq_id] using h
  have hLp_symm : Lpᵀ = Lp := by
    simp only [Lp, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hLp_one : Lp *ᵥ (1 : Fin n → ℝ) = 0 := by
    have hL1 : G.lapMatrix ℝ *ᵥ (1 : Fin n → ℝ) = 0 := G.lapMatrix_mulVec_one_eq_zero ℝ
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hL1
    have hdiag1 : Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ (1 : Fin n → ℝ)) = 0 := by
      have h' := congrArg (Uᵀ *ᵥ ·) hL1
      rw [Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_zero] at h'
      exact h'
    have hdz : Matrix.diagonal d *ᵥ (Uᵀ *ᵥ (1 : Fin n → ℝ)) = 0 := by
      funext i
      have hi := congrFun hdiag1 i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
      by_cases hμ : μ i = 0
      · simp [d, hμ]
      · have hu : (Uᵀ *ᵥ (1 : Fin n → ℝ)) i = 0 := (mul_eq_zero.mp hi).resolve_left hμ
        simp [hu]
    dsimp only [Lp]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hdz, Matrix.mulVec_zero]
  have hL_Lp_mulVec : ∀ {b : Fin n → ℝ}, (1 : Fin n → ℝ) ⬝ᵥ b = 0 →
      G.lapMatrix ℝ *ᵥ (Lp *ᵥ b) = b := by
    intro b hb
    have hker_coeff : ∀ i : Fin n, μ i = 0 → (Uᵀ *ᵥ b) i = 0 := by
      intro i hμ
      let v : Fin n → ℝ := ⇑(hH.eigenvectorBasis i)
      have hLv : G.lapMatrix ℝ *ᵥ v = 0 := by
        simpa [μ, hμ] using hH.mulVec_eigenvectorBasis i
      have hconst : ∀ x y : Fin n, v x = v y :=
        fun x y ↦ (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp
          hLv x y (hG.preconnected x y)
      let x₀ : Fin n := hG.nonempty.some
      have hv_const : v = fun _ ↦ v x₀ := funext fun x ↦ hconst x x₀
      change (Uᵀ *ᵥ b) i = 0
      rw [Matrix.mulVec, dotProduct]
      calc ∑ x : Fin n, Uᵀ i x * b x = ∑ x : Fin n, v x * b x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [U, v, Matrix.transpose_apply]
        _ = v x₀ * ((1 : Fin n → ℝ) ⬝ᵥ b) := by
            rw [hv_const, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by simp
        _ = 0 := by rw [hb, mul_zero]
    have hprod : Matrix.diagonal μ *ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ b)) = Uᵀ *ᵥ b := by
      funext i
      simp only [Matrix.mulVec_diagonal]
      by_cases hμ : μ i = 0
      · simp [d, hμ, hker_coeff i hμ]
      · simp [d, hμ]
    calc G.lapMatrix ℝ *ᵥ (Lp *ᵥ b)
        = (G.lapMatrix ℝ * Lp) *ᵥ b := Matrix.mulVec_mulVec _ _ _
      _ = (U * (Matrix.diagonal μ * Matrix.diagonal d) * Uᵀ) *ᵥ b := by
            dsimp only [Lp]
            rw [hspec]
            have hassoc : (U * Matrix.diagonal μ * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) =
                U * (Matrix.diagonal μ * Matrix.diagonal d) * Uᵀ := by
              calc (U * Matrix.diagonal μ * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
                  = U * (Matrix.diagonal μ * ((Uᵀ * U) * (Matrix.diagonal d * Uᵀ))) := by
                      simp only [Matrix.mul_assoc]
                _ = U * (Matrix.diagonal μ * Matrix.diagonal d) * Uᵀ := by
                      rw [hUTU, Matrix.one_mul]
                      simp only [Matrix.mul_assoc]
            rw [hassoc]
      _ = U *ᵥ (Matrix.diagonal μ *ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ b))) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = U *ᵥ (Uᵀ *ᵥ b) := by rw [hprod]
      _ = b := by rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
  let end₁ : UnitResistorEdge G → Fin n := fun e ↦ e.1.1
  let end₂ : UnitResistorEdge G → Fin n := fun e ↦ e.1.2
  have hReff : ∀ x y : Fin n,
      EndpointMapMultigraph.effectiveResistance end₁ end₂ (fun _ ↦ (1 : ℝ)) x y =
        Lp x x + Lp y y - 2 * Lp x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [effectiveResistance_self_unit G x]
      ring
    · let b : Fin n → ℝ := Pi.single x 1 - Pi.single y 1
      have hb : (1 : Fin n → ℝ) ⬝ᵥ b = 0 := by
        simp [b, dotProduct_sub]
      have hsol := hL_Lp_mulVec hb
      rw [← laplacian_unitResistorEdge_eq_lapMatrix G] at hsol
      have hr := (EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec end₁ end₂
        (fun _ ↦ zero_le_one) hxy hsol).1
      rw [hr]
      have hdiff : ∀ z : Fin n, (Lp *ᵥ b) z = Lp z x - Lp z y := fun z ↦ by
        simp [b, Matrix.mulVec_sub]
      have hsym : Lp y x = Lp x y := by
        rw [← Matrix.transpose_apply Lp x y, hLp_symm]
      rw [hdiff x, hdiff y, hsym]
      ring
  have hdouble :
      2 * resistanceKirchhoffIndex G =
        ∑ x : Fin n, ∑ y : Fin n,
          EndpointMapMultigraph.effectiveResistance end₁ end₂ (fun _ ↦ (1 : ℝ)) x y := by
    have hsym_r : ∀ x y : Fin n,
        EndpointMapMultigraph.effectiveResistance end₁ end₂ (fun _ ↦ (1 : ℝ)) x y =
          EndpointMapMultigraph.effectiveResistance end₁ end₂ (fun _ ↦ (1 : ℝ)) y x := by
      intro x y
      rw [hReff x y, hReff y x]
      have hsym : Lp y x = Lp x y := by
        rw [← Matrix.transpose_apply Lp x y, hLp_symm]
      rw [hsym]
      ring
    calc 2 * resistanceKirchhoffIndex G
        = resistanceKirchhoffIndex G + resistanceKirchhoffIndex G := by ring
      _ = (∑ x : Fin n, ∑ y : Fin n, if x < y then
            EndpointMapMultigraph.effectiveResistance end₁ end₂
              (fun _ ↦ (1 : ℝ)) x y else 0) +
          (∑ x : Fin n, ∑ y : Fin n, if y < x then
            EndpointMapMultigraph.effectiveResistance end₁ end₂
              (fun _ ↦ (1 : ℝ)) x y else 0) := by
            congr 1
            rw [resistanceKirchhoffIndex, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            split_ifs with hyx
            · exact hsym_r y x
            · rfl
      _ = ∑ x : Fin n, ∑ y : Fin n,
            EndpointMapMultigraph.effectiveResistance end₁ end₂ (fun _ ↦ (1 : ℝ)) x y := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rcases lt_trichotomy x y with hlt | rfl | hgt
            · simp [hlt, not_lt_of_gt hlt]
            · simp only [lt_irrefl, ↓reduceIte, add_zero]
              exact (effectiveResistance_self_unit G x).symm
            · simp [hgt, not_lt_of_gt hgt]
  have hsum_all :
      (∑ x : Fin n, ∑ y : Fin n,
        EndpointMapMultigraph.effectiveResistance end₁ end₂ (fun _ ↦ (1 : ℝ)) x y) =
      2 * ((n : ℝ) * Lp.trace) := by
    simp_rw [hReff, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_lp : ∑ x : Fin n, ∑ y : Fin n, Lp x y = 0 := by
      have h1 : (1 : Fin n → ℝ) ⬝ᵥ (Lp *ᵥ 1) = 0 := by rw [hLp_one, dotProduct_zero]
      simpa [dotProduct, Matrix.mulVec] using h1
    change (n : ℝ) * Lp.trace + (n : ℝ) * Lp.trace -
        2 * ∑ x : Fin n, ∑ y : Fin n, Lp x y = 2 * ((n : ℝ) * Lp.trace)
    rw [hsum_lp]
    ring
  have htrace : Lp.trace = ∑ i : Fin n, if μ i = 0 then 0 else 1 / μ i := by
    calc Lp.trace = ((U * Matrix.diagonal d) * Uᵀ).trace := rfl
      _ = (Uᵀ * (U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * U) * Matrix.diagonal d).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal d).trace := by rw [hUTU, Matrix.one_mul]
      _ = ∑ i : Fin n, d i := Matrix.trace_diagonal d
      _ = ∑ i : Fin n, if μ i = 0 then 0 else 1 / μ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [d, one_div]
  have hfin : 2 * resistanceKirchhoffIndex G =
      2 * ((n : ℝ) * ∑ i : Fin n, if μ i = 0 then 0 else 1 / μ i) := by
    rw [hdouble, hsum_all, htrace]
  exact mul_left_cancel₀ two_ne_zero hfin

/-- **Gutman–Mohar Kirchhoff index spectral theorem.** Let $G$ be a finite connected simple
graph on the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with Laplacian $L = D - A$
(degree matrix minus adjacency matrix) and Laplacian eigenvalues $\mu_1, \dots, \mu_n$, listed
with multiplicity in no particular order. Then every $\mu_i$ is nonnegative, exactly one of them
is $0$, and, with a unit resistor on every edge, the Kirchhoff index
$Kf(G) = \sum_{x < y} r(x, y)$ satisfies

$$Kf(G) = n \sum_{\mu_i \ne 0} \frac{1}{\mu_i},$$

the sum running over the nonzero Laplacian eigenvalues. For $n = 1$ both sides are $0$.

Source: P. Milošević, E. Milovanović, M. Matejić and I. Milovanović,
*On relations between Kirchhoff index, Laplacian energy, Laplacian-energy-like invariant and degree
deviation of graphs*, Filomat 34(3) (2020) 1025–1033, https://doi.org/10.2298/FIL2003025M
(Section 1, pp. 1025–1026), which states $Kf(G) = n \sum_{i=1}^{n-1} 1/\mu_i$ for a connected
graph with Laplacian eigenvalues $\mu_1 \ge \dots \ge \mu_{n-1} > \mu_n = 0$, crediting
I. Gutman and B. Mohar (1996), for the formula; A. E. Brouwer and W. H. Haemers, *Spectra of
Graphs*, Springer, 2012; read in the authors' version of 1 February 2011 (Section 1.3, p. 3, for
the Laplacian being positive semidefinite; Proposition 1.3.7, p. 7, for the multiplicity of the
eigenvalue $0$ being the number of connected components). -/
public theorem resistanceKirchhoffIndex_eq_mul_sum_inv_laplacian_eigenvalues (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) :
    let μ : Fin n → ℝ := (G.isHermitian_lapMatrix ℝ).eigenvalues
    (∀ i : Fin n, 0 ≤ μ i) ∧
      (Finset.univ.filter fun i : Fin n ↦ μ i = 0).card = 1 ∧
      resistanceKirchhoffIndex G = (n : ℝ) * ∑ i : Fin n, if μ i = 0 then 0 else 1 / μ i :=
  ⟨fun i ↦ (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i,
    card_filter_eigenvalues_eq_zero_lapMatrix G hG,
    resistanceKirchhoffIndex_eq_spectral_sum G hG⟩

end SimpleGraph

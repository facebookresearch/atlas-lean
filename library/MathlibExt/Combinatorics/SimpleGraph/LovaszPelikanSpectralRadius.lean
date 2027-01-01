/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.Matrix.PositiveVectorSpectralBound

/-!
# Lovász–Pelikán spectral radius extremal theorem for trees

Every tree on $n$ vertices has largest adjacency eigenvalue between $2 \cos(\pi/(n + 1))$,
attained by the path, and $\sqrt{n - 1}$, attained by the star; for $n \ge 4$ only these trees
attain the bounds.

## Main results

* `SimpleGraph.largestAdjacencyEigenvalue`: largest eigenvalue $\lambda_1(G)$ of the real symmetric
  adjacency matrix of a finite simple graph $G$.
* `SimpleGraph.largestAdjacencyEigenvalue_pathGraph`:
  $\lambda_1(P_n) = 2 \cos(\pi/(n + 1))$ for $n \ge 1$.
* `SimpleGraph.largestAdjacencyEigenvalue_starGraph`:
  $\lambda_1(K_{1,n-1}) = \sqrt{n - 1}$ for $n \ge 1$.
* `SimpleGraph.lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree`:
  $2 \cos(\pi/(n + 1)) \le \lambda_1(T) \le \sqrt{n - 1}$ for every $n$-vertex tree $T$, with
  equality for $n \ge 4$ iff $T \cong P_n$ (left) or $T \cong K_{1,n-1}$ (right), and equality on
  both sides for $n \le 3$.
-/

@[expose] public section

namespace SimpleGraph

/-- **Largest adjacency eigenvalue.** For a finite simple graph $G$, the largest eigenvalue
$\lambda_1(G)$ of its real symmetric adjacency matrix, taken as the supremum of its eigenvalues
(equal to the maximum eigenvalue when the vertex type is nonempty, and $0$ when empty).

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the
authors' version of 1 February 2011 (Section 3.1, p. 33). -/
public noncomputable def largestAdjacencyEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ⨆ i : V, (G.isHermitian_adjMatrix ℝ).eigenvalues i

end SimpleGraph

open SimpleGraph (largestAdjacencyEigenvalue)

open Matrix

section SpectralRadius

open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

private theorem le_largestAdjacencyEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues i ≤ largestAdjacencyEigenvalue G :=
  le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i

private theorem largestAdjacencyEigenvalue_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℝ}
    (hb : ∀ i : V, (G.isHermitian_adjMatrix ℝ).eigenvalues i ≤ b) :
    largestAdjacencyEigenvalue G ≤ b :=
  ciSup_le hb

private theorem exists_index_eq_largestAdjacencyEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ i : V, (G.isHermitian_adjMatrix ℝ).eigenvalues i = largestAdjacencyEigenvalue G := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (G.isHermitian_adjMatrix ℝ).eigenvalues
  refine ⟨i, le_antisymm (le_largestAdjacencyEigenvalue G i) ?_⟩
  refine largestAdjacencyEigenvalue_le G fun j => ?_
  rw [← hi]
  exact Finset.le_sup' (G.isHermitian_adjMatrix ℝ).eigenvalues (Finset.mem_univ j)

private theorem range_eigenvalues_eq_roots {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] :
    Set.range (K.isHermitian_adjMatrix ℝ).eigenvalues =
      { r : ℝ | r ∈ (K.adjMatrix ℝ).charpoly.roots } := by
  ext r
  rw [(K.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues]
  simp

private theorem largestAdjacencyEigenvalue_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    largestAdjacencyEigenvalue G = largestAdjacencyEigenvalue H := by
  have hre : Matrix.reindex e.toEquiv e.toEquiv (G.adjMatrix ℝ) = H.adjMatrix ℝ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    have hiff : G.Adj (e.symm i) (e.symm j) ↔ H.Adj i j := e.symm.map_rel_iff
    by_cases hij : H.Adj i j
    · have hij' : G.Adj (e.toEquiv.symm i) (e.toEquiv.symm j) := hiff.mpr hij
      simp [hij, hij']
    · have hij' : ¬ G.Adj (e.toEquiv.symm i) (e.toEquiv.symm j) := fun h => hij (hiff.mp h)
      simp [hij, hij']
  have hcp : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [← hre, Matrix.charpoly_reindex]
  have hset : Set.range (G.isHermitian_adjMatrix ℝ).eigenvalues =
      Set.range (H.isHermitian_adjMatrix ℝ).eigenvalues := by
    rw [range_eigenvalues_eq_roots G, range_eigenvalues_eq_roots H, hcp]
  change sSup (Set.range (G.isHermitian_adjMatrix ℝ).eigenvalues) =
    sSup (Set.range (H.isHermitian_adjMatrix ℝ).eigenvalues)
  rw [hset]

private theorem inner_toLp_eq_dotProduct {V : Type*} [Fintype V]
    (x y : V → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem toEuclideanLin_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    Matrix.toEuclideanLin (G.adjMatrix ℝ) ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis i) =
      (G.isHermitian_adjMatrix ℝ).eigenvalues i •
        (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i := by
  ext k
  simpa [Matrix.toLpLin_apply] using
    congrFun ((G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis i) k

private theorem rayleigh_expand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    let hG := G.isHermitian_adjMatrix ℝ
    let b := hG.eigenvectorBasis
    let u : EuclideanSpace ℝ V := WithLp.toLp 2 x
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ i : V, hG.eigenvalues i * (⟪b i, u⟫_ℝ) ^ 2 ∧
      x ⬝ᵥ x = ∑ i : V, (⟪b i, u⟫_ℝ) ^ 2 := by
  intro hG b u
  have hexp : u = ∑ i : V, ⟪b i, u⟫_ℝ • b i := (b.sum_repr' u).symm
  have hAu : Matrix.toEuclideanLin (G.adjMatrix ℝ) u =
      ∑ i : V, (hG.eigenvalues i * ⟪b i, u⟫_ℝ) • b i := by
    conv_lhs => rw [hexp, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis, smul_smul, mul_comm]
  have hdot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ⟪u, Matrix.toEuclideanLin (G.adjMatrix ℝ) u⟫_ℝ := by
    rw [← inner_toLp_eq_dotProduct x (G.adjMatrix ℝ *ᵥ x)]
    rfl
  have hnorm : x ⬝ᵥ x = ∑ i : V, (⟪b i, u⟫_ℝ) ^ 2 := by
    have hs := b.sum_sq_norm_inner_right u
    have hnorm2 : ‖u‖ ^ 2 = x ⬝ᵥ x := by
      rw [← inner_toLp_eq_dotProduct x x, real_inner_self_eq_norm_sq]
    rw [← hnorm2, ← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  refine ⟨?_, hnorm⟩
  rw [hdot, hAu, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_smul_right]
  rw [real_inner_comm u (b i)]
  ring

private theorem rayleigh_le_largestAdjacencyEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ largestAdjacencyEigenvalue G * (x ⬝ᵥ x) := by
  obtain ⟨h1, h2⟩ := rayleigh_expand G x
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (le_largestAdjacencyEigenvalue G i) (sq_nonneg _)

private theorem le_largestAdjacencyEigenvalue_of_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : 0 < x ⬝ᵥ x) {r : ℝ}
    (hr : r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) :
    r ≤ largestAdjacencyEigenvalue G := by
  have h := hr.trans (rayleigh_le_largestAdjacencyEigenvalue G x)
  exact le_of_mul_le_mul_right h hx

private theorem mulVec_eq_of_rayleigh_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = largestAdjacencyEigenvalue G * (x ⬝ᵥ x)) :
    G.adjMatrix ℝ *ᵥ x = largestAdjacencyEigenvalue G • x := by
  set hG := G.isHermitian_adjMatrix ℝ
  set b := hG.eigenvectorBasis
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  obtain ⟨h1, h2⟩ := rayleigh_expand G x
  rw [h1, h2, Finset.mul_sum] at hx
  have hzero :
      ∑ i : V, (largestAdjacencyEigenvalue G - hG.eigenvalues i) *
        (⟪b i, u⟫_ℝ) ^ 2 = 0 := by
    have hsub : ∑ i : V, (largestAdjacencyEigenvalue G * (⟪b i, u⟫_ℝ) ^ 2 -
        hG.eigenvalues i * (⟪b i, u⟫_ℝ) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← hx, sub_self]
    convert hsub using 2 with i
    ring
  have hterm :
      ∀ i : V, (largestAdjacencyEigenvalue G - hG.eigenvalues i) *
        (⟪b i, u⟫_ℝ) ^ 2 = 0 := by
    intro i
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (le_largestAdjacencyEigenvalue G j)) (sq_nonneg _)).mp hzero
    exact hall i (Finset.mem_univ i)
  have heig : ∀ i : V, hG.eigenvalues i * ⟪b i, u⟫_ℝ =
      largestAdjacencyEigenvalue G * ⟪b i, u⟫_ℝ := by
    intro i
    rcases eq_or_ne (⟪b i, u⟫_ℝ) 0 with h0 | hne
    · simp [h0]
    · have h0 := (mul_eq_zero.mp (hterm i)).resolve_right (pow_ne_zero 2 hne)
      rw [sub_eq_zero.mp h0]
  have hlin : Matrix.toEuclideanLin (G.adjMatrix ℝ) u = largestAdjacencyEigenvalue G • u := by
    conv_lhs => rw [(b.sum_repr' u).symm, map_sum]
    conv_rhs => rw [(b.sum_repr' u).symm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis, smul_smul, smul_smul, mul_comm, heig i,
      mul_comm]
  ext k
  simpa [Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp hlin) k

private theorem exists_pos_eigenvector_largestAdjacencyEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    ∃ y : V → ℝ, y ⬝ᵥ y = 1 ∧ (∀ v, 0 < y v) ∧
      G.adjMatrix ℝ *ᵥ y = largestAdjacencyEigenvalue G • y ∧
      0 < largestAdjacencyEigenvalue G := by
  have : Nonempty V := hconn.nonempty
  have hmax_pos : 0 < largestAdjacencyEigenvalue G := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn a b
    have hfirst : ∃ w : V, G.Adj a w := by
      cases p with
      | nil => exact absurd rfl hab
      | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
    obtain ⟨w, haw⟩ := hfirst
    have hne : a ≠ w := G.ne_of_adj haw
    let z : V → ℝ := fun v => if v = a ∨ v = w then 1 else 0
    have hzdot : z ⬝ᵥ z = 2 := by
      have hsq : ∀ v : V, z v * z v =
          (if v = a then 1 else 0) + (if v = w then 1 else 0) := by
        intro v
        by_cases hva : v = a
        · subst hva; simp [z, hne]
        · by_cases hvw : v = w
          · subst hvw; simp [z, hne.symm]
          · simp [z, hva, hvw]
      simp_rw [dotProduct, hsq, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      norm_num
    have hzAz : 2 ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
      rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
      have hne_pair : (a, w) ≠ (w, a) := by simp [hne]
      -- Compute directly via the matrix entries on `Finset.univ ×ˢ Finset.univ`
      have hle : (∑ p ∈ ({(a, w), (w, a)} : Finset (V × V)),
          if G.Adj p.1 p.2 then z p.1 * z p.2 else 0) ≤
          ∑ i : V, ∑ j : V, if G.Adj i j then z i * z j else 0 := by
        rw [← Finset.sum_product']
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => by
          split_ifs
          · have hza : 0 ≤ z p.1 := by dsimp [z]; split_ifs <;> norm_num
            have hzb : 0 ≤ z p.2 := by dsimp [z]; split_ifs <;> norm_num
            exact mul_nonneg hza hzb
          · exact le_rfl
      have hpval : (∑ p ∈ ({(a, w), (w, a)} : Finset (V × V)),
          if G.Adj p.1 p.2 then z p.1 * z p.2 else 0) = 2 := by
        rw [Finset.sum_pair hne_pair]
        dsimp only [z]
        simp [haw, haw.symm]
        norm_num
      linarith
    have h1 : 1 ≤ largestAdjacencyEigenvalue G :=
      le_largestAdjacencyEigenvalue_of_rayleigh G (by rw [hzdot]; norm_num)
        (by rw [hzdot]; linarith)
    linarith
  obtain ⟨i₀, hi₀⟩ := exists_index_eq_largestAdjacencyEigenvalue G
  let x : V → ℝ := ⇑((G.isHermitian_adjMatrix ℝ).eigenvectorBasis i₀)
  have hxx : x ⬝ᵥ x = 1 := by
    have hn : ‖(G.isHermitian_adjMatrix ℝ).eigenvectorBasis i₀‖ = 1 :=
      (G.isHermitian_adjMatrix ℝ).eigenvectorBasis.orthonormal.1 i₀
    have hu : WithLp.toLp 2 x = (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i₀ := rfl
    rw [← inner_toLp_eq_dotProduct x x, real_inner_self_eq_norm_sq, hu, hn, one_pow]
  have hx_eig : G.adjMatrix ℝ *ᵥ x = largestAdjacencyEigenvalue G • x := by
    rw [← hi₀]
    exact (G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis i₀
  let y : V → ℝ := fun v => |x v|
  have hyy : y ⬝ᵥ y = 1 := by
    rw [← hxx]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [y, ← sq, sq_abs]
  have hyAy_ge : largestAdjacencyEigenvalue G ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
    have hxAx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = largestAdjacencyEigenvalue G := by
      rw [hx_eig, dotProduct_smul, hxx, smul_eq_mul, mul_one]
    rw [← hxAx, SimpleGraph.dotProduct_mulVec_adjMatrix, SimpleGraph.dotProduct_mulVec_adjMatrix]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact (le_abs_self _).trans_eq (abs_mul _ _)
    · exact le_rfl
  have hyAy_eq :
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = largestAdjacencyEigenvalue G * (y ⬝ᵥ y) := by
    have hle := rayleigh_le_largestAdjacencyEigenvalue G y
    rw [hyy, mul_one] at hle ⊢
    exact le_antisymm hle hyAy_ge
  have hy_eig : G.adjMatrix ℝ *ᵥ y = largestAdjacencyEigenvalue G • y :=
    mulVec_eq_of_rayleigh_eq G hyAy_eq
  have hy_pos : ∀ v : V, 0 < y v := by
    have hex : ∃ u : V, 0 < y u := by
      by_contra h
      push Not at h
      have hy0 : ∀ u, y u = 0 := fun u => le_antisymm (h u) (abs_nonneg _)
      have : y ⬝ᵥ y = 0 := by simp [dotProduct, hy0]
      linarith
    obtain ⟨u, hu⟩ := hex
    intro v
    obtain ⟨p⟩ := hconn v u
    have hwalk : ∀ {a b : V}, G.Walk a b → 0 < y b → 0 < y a := by
      intro a b q hqb
      induction q with
      | nil => exact hqb
      | @cons a b _ hab _ ih =>
        have hyb : 0 < y b := ih hqb
        have hrow : largestAdjacencyEigenvalue G * y a = ∑ z ∈ G.neighborFinset a, y z := by
          have := congrFun hy_eig a
          rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at this
          exact this.symm
        have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
        have hle_sum : y b ≤ ∑ z ∈ G.neighborFinset a, y z :=
          Finset.single_le_sum (fun z _ => abs_nonneg (x z)) hb_mem
        have hprod : 0 < largestAdjacencyEigenvalue G * y a := by linarith
        exact pos_of_mul_pos_right hprod hmax_pos.le
    exact hwalk p hu
  exact ⟨y, hyy, hy_pos, hy_eig, hmax_pos⟩

private theorem largestAdjacencyEigenvalue_le_of_mulVec_le {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → ℝ} (hv : ∀ i, 0 < v i) {β : ℝ}
    (hβ : 0 ≤ β) (hmul : G.adjMatrix ℝ *ᵥ v ≤ β • v) :
    largestAdjacencyEigenvalue G ≤ β := by
  have hK : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j => by
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  let βnn : ℝ≥0 := ⟨β, hβ⟩
  have hρ := Matrix.spectralRadius_le_of_mulVec_le_smul hK hv (β := βnn) hmul
  refine largestAdjacencyEigenvalue_le G fun i => ?_
  set μ := (G.isHermitian_adjMatrix ℝ).eigenvalues i
  set x : V → ℂ := fun j => ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis i j : ℝ)
  have hx0 : x ≠ 0 := by
    have hnorm : ‖(G.isHermitian_adjMatrix ℝ).eigenvectorBasis i‖ = 1 :=
      (G.isHermitian_adjMatrix ℝ).eigenvectorBasis.orthonormal.1 i
    intro h
    have : (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i = 0 := by
      ext j
      have := congrFun h j
      simpa [x] using this
    rw [this, norm_zero] at hnorm
    norm_num at hnorm
  have hAx : ((G.adjMatrix ℝ).map (algebraMap ℝ ℂ)) *ᵥ x = (μ : ℂ) • x := by
    ext j
    have hj := congrFun ((G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis i) j
    have hjc := congrArg (algebraMap ℝ ℂ) hj
    simp only [x, Complex.coe_algebraMap, Matrix.mulVec, dotProduct, map_sum, map_mul,
      Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hjc ⊢
    exact hjc
  have hspec : (μ : ℂ) ∈ spectrum ℂ ((G.adjMatrix ℝ).map (algebraMap ℝ ℂ)) := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simpa [Module.End.mem_eigenspace_iff] using hAx, hx0⟩
  have hle_spec : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ ((G.adjMatrix ℝ).map (algebraMap ℝ ℂ)) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le (μ : ℂ) (le_iSup_of_le hspec le_rfl)
  have hle_coe : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤ (βnn : ℝ≥0∞) := hle_spec.trans hρ
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hle_coe
  have hμ : μ ≤ ‖(μ : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using le_abs_self μ
  exact hμ.trans hle_coe

end SpectralRadius

section StarAndPath

/-- **Largest eigenvalue of the path.** For $n \ge 1$, the path $P_n$ on the vertices
$0, \dots, n - 1$, in which $i$ is adjacent to $i + 1$, has largest adjacency eigenvalue
$\lambda_1(P_n) = 2 \cos(\pi/(n + 1))$.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the
authors' version of 1 February 2011 (Section 1.4.4, p. 9), which gives the adjacency
eigenvalues $2 \cos(\pi j/(n + 1))$, $j = 1, \dots, n$, of $P_n$; the largest is the one with
$j = 1$. -/
public theorem SimpleGraph.largestAdjacencyEigenvalue_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    largestAdjacencyEigenvalue (SimpleGraph.pathGraph n) =
      2 * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have : NeZero n := ⟨by omega⟩
  let v : Fin n → ℝ := fun i => Real.sin (Real.pi * ((i : ℝ) + 1) / ((n : ℝ) + 1))
  let β : ℝ := 2 * Real.cos (Real.pi / ((n : ℝ) + 1))
  have hv_pos : ∀ i : Fin n, 0 < v i := by
    intro i
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hi : ((i : ℝ) + 1) < (n : ℝ) + 1 := by exact_mod_cast (by omega : i.val + 1 < n + 1)
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  have hβ_nonneg : 0 ≤ β := by
    have hcos : 0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
      apply Real.cos_nonneg_of_mem_Icc
      refine ⟨?_, ?_⟩
      · have hnonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        linarith [div_nonneg Real.pi_pos.le hnonneg, Real.pi_pos]
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 1)
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn2
    linarith
  have hv_eig : (SimpleGraph.pathGraph n).adjMatrix ℝ *ᵥ v = β • v := by
    ext i
    rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_split : ∑ j ∈ (SimpleGraph.pathGraph n).neighborFinset i, v j =
        (if hi : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) +
        (if hi' : i.val + 1 < n then v ⟨i.val + 1, hi'⟩ else 0) := by
      by_cases h1 : 0 < i.val <;> by_cases h2 : i.val + 1 < n
      · have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, h2⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hs : (SimpleGraph.pathGraph n).neighborFinset i =
            {⟨i.val - 1, by omega⟩, ⟨i.val + 1, h2⟩} := by
          ext j
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have hj := j.isLt
          omega
        rw [hs, Finset.sum_pair hne]; simp [h1, h2]
      · have hs : (SimpleGraph.pathGraph n).neighborFinset i = {⟨i.val - 1, by omega⟩} := by
          ext j
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
            Finset.mem_singleton, Fin.ext_iff]
          have hj := j.isLt
          omega
        rw [hs, Finset.sum_singleton]; simp [h1, h2]
      · have hs : (SimpleGraph.pathGraph n).neighborFinset i = {⟨i.val + 1, h2⟩} := by
          ext j
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
            Finset.mem_singleton, Fin.ext_iff]
          have hj := j.isLt
          omega
        rw [hs, Finset.sum_singleton]; simp [h1, h2]
      · have hs : (SimpleGraph.pathGraph n).neighborFinset i = ∅ := by
          ext j
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
            Finset.notMem_empty, iff_false]
          have hj := j.isLt
          omega
        rw [hs, Finset.sum_empty]; simp [h1, h2]
    rw [hsum_split]
    have hL : (if hi : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) =
        Real.sin (Real.pi * (i : ℝ) / ((n : ℝ) + 1)) := by
      split_ifs with h1
      · have hc : ((⟨i.val - 1, by omega⟩ : Fin n) : ℝ) + 1 = (i : ℝ) := by
          dsimp; rw [Nat.cast_sub (by omega)]; push_cast; ring
        simp [v, hc]
      · have hi0 : i.val = 0 := by omega
        simp [hi0]
    have hR : (if hi' : i.val + 1 < n then v ⟨i.val + 1, hi'⟩ else 0) =
        Real.sin (Real.pi * ((i : ℝ) + 2) / ((n : ℝ) + 1)) := by
      split_ifs with h2
      · have hc : ((⟨i.val + 1, h2⟩ : Fin n) : ℝ) + 1 = (i : ℝ) + 2 := by
          simp; ring
        dsimp [v]
        rw [hc]
      · have hin : i.val + 1 = n := by have := i.isLt; omega
        have hc : (i : ℝ) + 2 = (n : ℝ) + 1 := by exact_mod_cast (by omega : i.val + 2 = n + 1)
        rw [hc, mul_div_cancel_right₀ _ (by positivity : (n : ℝ) + 1 ≠ 0), Real.sin_pi]
    rw [hL, hR]
    set a := Real.pi * ((i : ℝ) + 1) / ((n : ℝ) + 1)
    set b := Real.pi / ((n : ℝ) + 1)
    have ha1 : Real.pi * (i : ℝ) / ((n : ℝ) + 1) = a - b := by dsimp [a, b]; ring
    have ha2 : Real.pi * ((i : ℝ) + 2) / ((n : ℝ) + 1) = a + b := by dsimp [a, b]; ring
    rw [ha1, ha2, Real.sin_sub, Real.sin_add]
    dsimp [v, β, a, b]
    ring
  apply le_antisymm
  · exact largestAdjacencyEigenvalue_le_of_mulVec_le (SimpleGraph.pathGraph n)
      hv_pos hβ_nonneg (le_of_eq hv_eig)
  · have hvdot : 0 < v ⬝ᵥ v := by
      refine Finset.sum_pos (fun i _ => mul_pos (hv_pos i) (hv_pos i))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine le_largestAdjacencyEigenvalue_of_rayleigh (SimpleGraph.pathGraph n) hvdot ?_
    rw [hv_eig, dotProduct_smul, smul_eq_mul]

private theorem largestAdjacencyEigenvalue_starGraph_fin (n : ℕ) (r : Fin n) :
    largestAdjacencyEigenvalue (SimpleGraph.starGraph r) = Real.sqrt ((n : ℝ) - 1) := by
  have hn : 1 ≤ n := r.pos
  have : Nonempty (Fin n) := ⟨r⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have ebot : SimpleGraph.starGraph r ≃g (⊥ : SimpleGraph (Fin 1)) :=
      { toEquiv := Equiv.refl (Fin 1)
        map_rel_iff' := fun {a b} => by
          have := Subsingleton.elim a b
          subst this
          simp }
    rw [largestAdjacencyEigenvalue_congr ebot]
    have h0 :=
      ((⊥ : SimpleGraph (Fin 1)).isHermitian_adjMatrix ℝ).eigenvalues_eq_zero_iff.mpr
        SimpleGraph.adjMatrix_bot
    unfold largestAdjacencyEigenvalue
    rw [h0]
    simp
  · apply le_antisymm
    · refine largestAdjacencyEigenvalue_le (SimpleGraph.starGraph r) fun i => ?_
      set G := SimpleGraph.starGraph r
      set μ := (G.isHermitian_adjMatrix ℝ).eigenvalues i
      set v : Fin n → ℝ := ⇑((G.isHermitian_adjMatrix ℝ).eigenvectorBasis i)
      have hv_ne : v ≠ 0 := by
        have hnorm : ‖(G.isHermitian_adjMatrix ℝ).eigenvectorBasis i‖ = 1 :=
          (G.isHermitian_adjMatrix ℝ).eigenvectorBasis.orthonormal.1 i
        intro h0
        have : (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i = 0 := by
          ext j; exact congrFun h0 j
        rw [this, norm_zero] at hnorm
        norm_num at hnorm
      have hv_eig : G.adjMatrix ℝ *ᵥ v = μ • v :=
        (G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis i
      have hv_ne_r : ∀ j : Fin n, j ≠ r → μ * v j = v r := by
        intro j hj
        have hjrow := congrFun hv_eig j
        rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hjrow
        have hnbr : G.neighborFinset j = {r} := by
          ext k
          simp only [G, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
            Finset.mem_singleton]
          exact ⟨fun ⟨_, hk⟩ => hk.resolve_left hj,
            fun hk => by rw [hk]; exact ⟨hj, Or.inr rfl⟩⟩
        rw [hnbr, Finset.sum_singleton] at hjrow
        exact hjrow.symm
      have hv_r : μ * v r = ∑ j ∈ Finset.univ.erase r, v j := by
        have hrow := congrFun hv_eig r
        rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
        have hnbr : G.neighborFinset r = Finset.univ.erase r := by
          ext k
          simp only [G, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
            Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun ⟨hne, _⟩ => hne.symm, fun hne => by simp [hne.symm]⟩
        rw [hnbr] at hrow
        exact hrow.symm
      rcases eq_or_ne (v r) 0 with hvr0 | hvr_ne
      · have hex : ∃ j : Fin n, j ≠ r ∧ v j ≠ 0 := by
          by_contra h
          push Not at h
          apply hv_ne
          ext j
          rcases eq_or_ne j r with rfl | hj
          · exact hvr0
          · exact h j hj
        obtain ⟨j, hj, hvj⟩ := hex
        have hmj := hv_ne_r j hj
        rw [hvr0, mul_eq_zero] at hmj
        rw [hmj.resolve_right hvj]
        exact Real.sqrt_nonneg _
      · have hsq : μ ^ 2 * v r = ((n : ℝ) - 1) * v r := by
          calc μ ^ 2 * v r = μ * (μ * v r) := by ring
            _ = μ * ∑ j ∈ Finset.univ.erase r, v j := by rw [hv_r]
            _ = ∑ j ∈ Finset.univ.erase r, μ * v j := Finset.mul_sum _ _ _
            _ = ∑ j ∈ Finset.univ.erase r, v r :=
                Finset.sum_congr rfl fun j hj => hv_ne_r j (Finset.mem_erase.mp hj).1
            _ = ((n : ℝ) - 1) * v r := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                  Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        have hμ2 : μ ^ 2 = (n : ℝ) - 1 := mul_right_cancel₀ hvr_ne hsq
        exact Real.le_sqrt_of_sq_le hμ2.le
    · let z : Fin n → ℝ := fun i => if i = r then Real.sqrt ((n : ℝ) - 1) else 1
      have hz_eig : (SimpleGraph.starGraph r).adjMatrix ℝ *ᵥ z =
          Real.sqrt ((n : ℝ) - 1) • z := by
        ext j
        rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = r
        · subst hj
          have hnbr : (SimpleGraph.starGraph j).neighborFinset j = Finset.univ.erase j := by
            ext k
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
              Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun ⟨hne, _⟩ => hne.symm, fun hne => by simp [hne.symm]⟩
          rw [hnbr]
          have hsum : ∑ k ∈ Finset.univ.erase j, z k = (n : ℝ) - 1 := by
            have hcon : ∑ k ∈ Finset.univ.erase j, z k =
                ∑ _k ∈ Finset.univ.erase j, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hk => by simp [z, (Finset.mem_erase.mp hk).1]
            rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsum]
          simp only [z, ↓reduceIte]
          rw [← Real.sqrt_mul (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]),
            Real.sqrt_mul_self (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2])]
        · have hnbr : (SimpleGraph.starGraph r).neighborFinset j = {r} := by
            ext k
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
              Finset.mem_singleton]
            exact ⟨fun ⟨_, hk⟩ => hk.resolve_left hj,
            fun hk => by rw [hk]; exact ⟨hj, Or.inr rfl⟩⟩
          rw [hnbr, Finset.sum_singleton]
          simp [z, hj]
      have hzdot : 0 < z ⬝ᵥ z := by
        have hsum : z ⬝ᵥ z = ∑ i : Fin n, z i * z i := rfl
        have hmem : r ∈ Finset.univ := Finset.mem_univ r
        have hr_pos : 0 < z r * z r := by
          simp only [z, ↓reduceIte]
          have hs : 0 < Real.sqrt ((n : ℝ) - 1) :=
            Real.sqrt_pos.mpr (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2])
          exact mul_pos hs hs
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg (z i)) ⟨r, hmem, hr_pos⟩
      refine le_largestAdjacencyEigenvalue_of_rayleigh (SimpleGraph.starGraph r) hzdot ?_
      rw [hz_eig, dotProduct_smul, smul_eq_mul]

/-- **Largest eigenvalue of the star.** For every vertex $r$ of a finite vertex type $V$ of
cardinality $n \ge 1$, the star $K_{1,n-1}$ with centre $r$ has largest adjacency eigenvalue
$\lambda_1(K_{1,n-1}) = \sqrt{n - 1}$.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the
authors' version of 1 February 2011 (Section 1.4.2, p. 8), which gives the adjacency
eigenvalues $\pm\sqrt{mn}$ and $0$ of $K_{m,n}$, here with $m = 1$. The source does not treat
$n = 1$, where both sides are $0$. -/
public theorem SimpleGraph.largestAdjacencyEigenvalue_starGraph {V : Type*} [Fintype V]
    [DecidableEq V] (r : V) :
    (SimpleGraph.starGraph r).largestAdjacencyEigenvalue =
      Real.sqrt ((Fintype.card V : ℝ) - 1) := by
  let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : SimpleGraph.starGraph r ≃g SimpleGraph.starGraph (e0 r) :=
    { toEquiv := e0
      map_rel_iff' := by
        intro a b
        simp [SimpleGraph.starGraph_adj] }
  rw [largestAdjacencyEigenvalue_congr iso]
  exact largestAdjacencyEigenvalue_starGraph_fin (Fintype.card V) (e0 r)

end StarAndPath

section StarExtremality

private theorem isTree_upper_bound_and_star_iff {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) (hn2 : 2 ≤ n) :
    largestAdjacencyEigenvalue T ≤ Real.sqrt ((n : ℝ) - 1) ∧
      (largestAdjacencyEigenvalue T = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn2
  obtain ⟨v, hvv, hv_pos, hv_eig, hlam_pos⟩ :=
    exists_pos_eigenvector_largestAdjacencyEigenvalue T hT.connected hcard
  set lam := largestAdjacencyEigenvalue T
  obtain ⟨s, t, hst⟩ := hT.isBipartite.exists_isBipartiteWith
  classical
  let S : Finset (Fin n) := Finset.univ.filter (· ∈ s)
  let U : Finset (Fin n) := Finset.univ.filter (· ∈ t)
  have hSU_disj : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro a haS haU
    exact Set.disjoint_left.mp hst.disjoint (Finset.mem_filter.mp haS).2
      (Finset.mem_filter.mp haU).2
  have hSU_cover : ∀ w : Fin n, w ∈ S ∨ w ∈ U := by
    intro w
    have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨u, hu⟩ := exists_ne w
    obtain ⟨p⟩ := hT.connected w u
    have hex : ∃ z : Fin n, T.Adj w z := by
      cases p with
      | nil => exact absurd rfl hu
      | @cons _ z _ hadj _ => exact ⟨z, hadj⟩
    obtain ⟨z, hadj⟩ := hex
    rcases hst.mem_of_adj hadj with ⟨hw, _⟩ | ⟨hw, _⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
  have hSU_card : S.card + U.card = n := by
    have hunion : S ∪ U = Finset.univ := by
      ext w
      simp [Finset.mem_union, hSU_cover w]
    have h := Finset.card_union_of_disjoint hSU_disj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  let α : ℝ := ∑ a ∈ S, v a ^ 2
  let β : ℝ := ∑ b ∈ U, v b ^ 2
  have hαβ_sum : α + β = 1 := by
    have hunion : S ∪ U = Finset.univ := by ext w; simp [hSU_cover w]
    calc α + β = ∑ w ∈ S ∪ U, v w ^ 2 := (Finset.sum_union hSU_disj).symm
      _ = ∑ w : Fin n, v w * v w := by
          rw [hunion]; refine Finset.sum_congr rfl fun w _ => sq (v w)
      _ = 1 := hvv
  have hαβ_le : α * β ≤ 1 / 4 := by nlinarith [sq_nonneg (α - β), hαβ_sum]
  let Edir : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 ∈ S ∧ p.2 ∈ U ∧ T.Adj p.1 p.2
  have hEdir_sub : Edir ⊆ S ×ˢ U := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_product.mpr ⟨h.1, h.2.1⟩
  have hEdir_card : Edir.card = n - 1 := by
    have hSU_bip : T.IsBipartiteWith (S : Set (Fin n)) (U : Set (Fin n)) := by
      convert hst <;> ext x <;> simp [S, U]
    have hdeg_sum := T.isBipartiteWith_sum_degrees_eq_card_edges hSU_bip
    have ht_card : T.edgeFinset.card = n - 1 := by
      have := hT.card_edgeFinset
      simp only [Fintype.card_fin] at this
      omega
    have hE_deg : Edir.card = ∑ a ∈ S, T.degree a := by
      have hpart : Edir = S.biUnion fun a =>
          (T.neighborFinset a).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨a, b⟩
        simp only [Edir, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨ha, hb, hadj⟩
          exact ⟨a, ha, b, hadj, rfl⟩
        · rintro ⟨a', ha', b', hadj, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hb : b' ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hst.mem_of_mem_adj (Finset.mem_filter.mp ha').2 hadj⟩
          exact ⟨ha', hb, hadj⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_map, T.card_neighborFinset_eq_degree]
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, h2⟩ := hp2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hE_deg, hdeg_sum, ht_card]
  have hlam_sum : lam = 2 * ∑ p ∈ Edir, v p.1 * v p.2 := by
    have hdot : lam = v ⬝ᵥ (T.adjMatrix ℝ *ᵥ v) := by
      rw [hv_eig, dotProduct_smul, hvv, smul_eq_mul, mul_one]
    rw [hdot, SimpleGraph.dotProduct_mulVec_adjMatrix]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, if T.Adj i j then v i * v j else 0) =
        (∑ p ∈ Edir, v p.1 * v p.2) + ∑ p ∈ Edir, v p.1 * v p.2 := by
      rw [← Finset.sum_product']
      let Erev : Finset (Fin n × Fin n) := Edir.map ⟨Prod.swap, Prod.swap_injective⟩
      have hdisj_rev : Disjoint Edir Erev := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Erev, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists,
          Prod.swap_prod_mk] at hp2
        obtain ⟨b, a, hba, rfl⟩ := hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hba).2
        exact Finset.disjoint_left.mp hSU_disj h1.1 h2.2.1
      have hrev_sum : ∑ p ∈ Erev, v p.1 * v p.2 = ∑ p ∈ Edir, v p.1 * v p.2 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [mul_comm]
      have hfilt : (Finset.univ.filter fun p : Fin n × Fin n => T.Adj p.1 p.2) =
          Edir ∪ Erev := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Edir, Erev,
          Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
          Prod.mk.injEq]
        constructor
        · intro hadj
          rcases hst.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hadj⟩
          · exact Or.inr ⟨b, a, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hadj.symm⟩, rfl, rfl⟩
        · rintro (⟨_, _, hadj⟩ | ⟨b', a', ⟨_, _, hadj⟩, rfl, rfl⟩)
          · exact hadj
          · exact hadj.symm
      rw [← Finset.sum_filter (p := fun p : Fin n × Fin n => T.Adj p.1 p.2),
        ← Finset.univ_product_univ] at *
      rw [hfilt, Finset.sum_union hdisj_rev, hrev_sum]
    rw [hsplit]
    ring
  have hcs : (∑ p ∈ Edir, v p.1 * v p.2) ^ 2 ≤ ((n : ℝ) - 1) * (α * β) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq
      Edir (fun _ => (1 : ℝ)) (fun p => v p.1 * v p.2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at h1
    have hsub_le : ∑ p ∈ Edir, v p.1 ^ 2 * v p.2 ^ 2 ≤
        ∑ p ∈ S ×ˢ U, v p.1 ^ 2 * v p.2 ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hEdir_sub fun p _ _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hprod_sum : ∑ p ∈ S ×ˢ U, v p.1 ^ 2 * v p.2 ^ 2 = α * β := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      exact (Finset.mul_sum _ _ _).symm
    have hEc : (Edir.card : ℝ) = (n : ℝ) - 1 := by
      rw [hEdir_card, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hEc] at h1
    rw [hprod_sum] at hsub_le
    exact h1.trans (mul_le_mul_of_nonneg_left hsub_le (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith))
  have hlam_sq_le : lam ^ 2 ≤ (n : ℝ) - 1 := by
    have hpos_n : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    calc lam ^ 2 = 4 * (∑ p ∈ Edir, v p.1 * v p.2) ^ 2 := by rw [hlam_sum]; ring
      _ ≤ 4 * (((n : ℝ) - 1) * (α * β)) := by linarith [hcs]
      _ ≤ 4 * (((n : ℝ) - 1) * (1 / 4)) := by
          gcongr
      _ = (n : ℝ) - 1 := by ring
  refine ⟨Real.le_sqrt_of_sq_le hlam_sq_le, ⟨fun heq => ?_, fun ⟨c, ⟨e⟩⟩ => ?_⟩⟩
  · have hlam_sq_eq : lam ^ 2 = (n : ℝ) - 1 := by
      rw [show lam = Real.sqrt ((n : ℝ) - 1) from heq, Real.sq_sqrt (by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith)]
    have hαβ_eq : α * β = 1 / 4 := by
      have hpos_n : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      nlinarith [hcs, hαβ_le, hlam_sq_eq]
    have hsum_eq : ∑ p ∈ Edir, v p.1 ^ 2 * v p.2 ^ 2 =
        ∑ p ∈ S ×ˢ U, v p.1 ^ 2 * v p.2 ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq
        Edir (fun _ => (1 : ℝ)) (fun p => v p.1 * v p.2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at h1
      have hsub_le : ∑ p ∈ Edir, v p.1 ^ 2 * v p.2 ^ 2 ≤
          ∑ p ∈ S ×ˢ U, v p.1 ^ 2 * v p.2 ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hEdir_sub fun p _ _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hprod_sum : ∑ p ∈ S ×ˢ U, v p.1 ^ 2 * v p.2 ^ 2 = α * β := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        exact (Finset.mul_sum _ _ _).symm
      have hEc : (Edir.card : ℝ) = (n : ℝ) - 1 := by
        rw [hEdir_card, Nat.cast_sub (by omega), Nat.cast_one]
      have hpos_n : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      rw [hEc] at h1
      rw [hprod_sum] at hsub_le
      nlinarith [hlam_sum, hlam_sq_eq, hαβ_eq]
    have hEdir_eq : Edir = S ×ˢ U := by
      by_contra hne
      have hss : Edir ⊂ S ×ˢ U := Finset.ssubset_iff_subset_ne.mpr ⟨hEdir_sub, hne⟩
      obtain ⟨q, hq_mem, hq_not⟩ := Finset.exists_of_ssubset hss
      have hlt :
          ∑ p ∈ Edir, v p.1 ^ 2 * v p.2 ^ 2 <
            ∑ p ∈ S ×ˢ U, v p.1 ^ 2 * v p.2 ^ 2 := by
        have hsum_sdiff :=
          Finset.sum_sdiff hEdir_sub
            (f := fun p : Fin n × Fin n => v p.1 ^ 2 * v p.2 ^ 2)
        have hq_sdiff : q ∈ (S ×ˢ U) \ Edir := Finset.mem_sdiff.mpr ⟨hq_mem, hq_not⟩
        have hpos_sdiff : 0 < ∑ p ∈ (S ×ˢ U) \ Edir, v p.1 ^ 2 * v p.2 ^ 2 :=
          Finset.sum_pos' (fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            ⟨q, hq_sdiff, mul_pos (sq_pos_of_pos (hv_pos q.1)) (sq_pos_of_pos (hv_pos q.2))⟩
        linarith
      exact hlt.ne hsum_eq
    have hcard_mul : S.card * U.card = S.card + U.card - 1 := by
      rw [← Finset.card_product, ← hEdir_eq, hEdir_card, hSU_card]
    have hS_pos : 1 ≤ S.card := by
      rw [Finset.one_le_card]
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      simp [α, hE] at hαβ_eq
    have hU_pos : 1 ≤ U.card := by
      rw [Finset.one_le_card]
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      simp [β, hE] at hαβ_eq
    have hone : S.card = 1 ∨ U.card = 1 := by
      rcases Nat.eq_or_lt_of_le hS_pos with hS1 | hS2
      · exact Or.inl hS1.symm
      · rcases Nat.eq_or_lt_of_le hU_pos with hU1 | hU2
        · exact Or.inr hU1.symm
        · exfalso
          have hcm : S.card * U.card + 1 = S.card + U.card := by omega
          nlinarith
    rcases hone with hS1 | hU1
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hS1
      refine ⟨c, ⟨{
        toEquiv := Equiv.refl (Fin n)
        map_rel_iff' := fun {a b} => by
          simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj]
          constructor
          · rintro ⟨hne, ha | hb⟩
            · have haS : a ∈ S := by rw [hc, Finset.mem_singleton]; exact ha
              have hbU : b ∈ U := (hSU_cover b).resolve_left fun hbS => by
                rw [hc, Finset.mem_singleton] at hbS
                exact hne (ha.trans hbS.symm)
              have hp : (a, b) ∈ Edir := hEdir_eq ▸ Finset.mem_product.mpr ⟨haS, hbU⟩
              exact (Finset.mem_filter.mp hp).2.2.2
            · have hbS : b ∈ S := by rw [hc, Finset.mem_singleton]; exact hb
              have haU : a ∈ U := (hSU_cover a).resolve_left fun haS => by
                rw [hc, Finset.mem_singleton] at haS
                exact hne (haS.trans hb.symm)
              have hp : (b, a) ∈ Edir := hEdir_eq ▸ Finset.mem_product.mpr ⟨hbS, haU⟩
              exact ((Finset.mem_filter.mp hp).2.2.2).symm
          · intro hab
            refine ⟨T.ne_of_adj hab, ?_⟩
            rcases hst.mem_of_adj hab with ⟨ha, _⟩ | ⟨_, hb⟩
            · have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              rw [hc, Finset.mem_singleton] at haS
              exact Or.inl haS
            · have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
              rw [hc, Finset.mem_singleton] at hbS
              exact Or.inr hbS }⟩⟩
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hU1
      refine ⟨c, ⟨{
        toEquiv := Equiv.refl (Fin n)
        map_rel_iff' := fun {a b} => by
          simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj]
          constructor
          · rintro ⟨hne, ha | hb⟩
            · have haU : a ∈ U := by rw [hc, Finset.mem_singleton]; exact ha
              have hbS : b ∈ S := (hSU_cover b).resolve_right fun hbU => by
                rw [hc, Finset.mem_singleton] at hbU
                exact hne (ha.trans hbU.symm)
              have hp : (b, a) ∈ Edir := hEdir_eq ▸ Finset.mem_product.mpr ⟨hbS, haU⟩
              exact ((Finset.mem_filter.mp hp).2.2.2).symm
            · have hbU : b ∈ U := by rw [hc, Finset.mem_singleton]; exact hb
              have haS : a ∈ S := (hSU_cover a).resolve_right fun haU => by
                rw [hc, Finset.mem_singleton] at haU
                exact hne (haU.trans hb.symm)
              have hp : (a, b) ∈ Edir := hEdir_eq ▸ Finset.mem_product.mpr ⟨haS, hbU⟩
              exact (Finset.mem_filter.mp hp).2.2.2
          · intro hab
            refine ⟨T.ne_of_adj hab, ?_⟩
            rcases hst.mem_of_adj hab with ⟨_, hb⟩ | ⟨ha, _⟩
            · have hbU : b ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
              rw [hc, Finset.mem_singleton] at hbU
              exact Or.inr hbU
            · have haU : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              rw [hc, Finset.mem_singleton] at haU
              exact Or.inl haU }⟩⟩
  · exact (largestAdjacencyEigenvalue_congr e).trans (largestAdjacencyEigenvalue_starGraph_fin n c)

end StarExtremality

section GlueGraph

private theorem pathGraph_degree_zero {N : ℕ} (hN : 2 ≤ N) :
    (SimpleGraph.pathGraph N).degree ⟨0, by omega⟩ = 1 := by
  rw [← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph N).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_singleton, Fin.ext_iff]
    have hv := v.isLt
    omega
  rw [hset, Finset.card_singleton]

private theorem pathGraph_degree_mid {N : ℕ} (u : Fin N) (hu0 : 0 < u.val)
    (huN : u.val + 1 < N) : (SimpleGraph.pathGraph N).degree u = 2 := by
  rw [← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree]
  have hne : (⟨u.val - 1, by omega⟩ : Fin N) ≠ ⟨u.val + 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  have hset : (SimpleGraph.pathGraph N).neighborFinset u =
      {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hv := v.isLt
    omega
  rw [hset, Finset.card_pair hne]

private abbrev GlueVert {V : Type*} (x : V) (N : ℕ) := { v : V // v ≠ x } ⊕ Fin N

private def glueAdj {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N) :
    GlueVert x N → GlueVert x N → Prop
  | .inl a, .inl b => H.Adj a.1 b.1
  | .inr i, .inr j => (SimpleGraph.pathGraph N).Adj i j
  | .inl a, .inr i => H.Adj a.1 x ∧ i = u
  | .inr i, .inl b => i = u ∧ H.Adj x b.1

private def glueGraph {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N) :
    SimpleGraph (GlueVert x N) where
  Adj := glueAdj H x N u
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact ⟨h.2, h.1.symm⟩
    · exact ⟨h.2.symm, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact H.ne_of_adj h rfl
    · exact (SimpleGraph.pathGraph N).ne_of_adj h rfl⟩

private instance instDecidableRelGlueGraphAdj {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] (x : V) (N : ℕ) (u : Fin N) :
    DecidableRel (glueGraph H x N u).Adj := by
  rintro (a | i) (b | j) <;> dsimp [glueGraph, glueAdj] <;> infer_instance

open Classical in
private theorem glueGraph_walkToRoot {V : Type*} (H : SimpleGraph V) (x : V)
    (N : ℕ) (u : Fin N) : ∀ {z : V}, H.Walk z x → (hz : z ≠ x) →
    (glueGraph H x N u).Reachable (.inr u) (.inl ⟨z, hz⟩)
  | _, .nil, hz => absurd rfl hz
  | z, @SimpleGraph.Walk.cons _ _ _ y _ hadj q, hz =>
    if hy : y = x then
      have hstep : (glueGraph H x N u).Adj (.inr u) (.inl ⟨z, hz⟩) :=
        ⟨rfl, (hy ▸ hadj).symm⟩
      hstep.reachable
    else
      have hstep : (glueGraph H x N u).Adj (.inl ⟨z, hz⟩) (.inl ⟨y, hy⟩) := hadj
      (glueGraph_walkToRoot H x N u q hy).trans hstep.reachable.symm

private theorem glueGraph_reachable_root {V : Type*} (H : SimpleGraph V) (hH : H.Connected)
    (x : V) (N : ℕ) (u : Fin N) (v : GlueVert x N) :
    (glueGraph H x N u).Reachable (.inr u) v := by
  cases v with
  | inl a =>
    obtain ⟨w⟩ := hH a.1 x
    exact glueGraph_walkToRoot H x N u w a.2
  | inr j =>
    have hN : N ≠ 0 := by intro h0; subst h0; exact Fin.elim0 u
    have hP : (SimpleGraph.pathGraph N).Connected :=
      (SimpleGraph.isTree_pathGraph.mpr hN).connected
    obtain ⟨w⟩ := hP u j
    exact ⟨w.map ⟨Sum.inr, fun h => h⟩⟩

private theorem glueGraph_connected {V : Type*} (H : SimpleGraph V) (hH : H.Connected)
    (x : V) (N : ℕ) (u : Fin N) : (glueGraph H x N u).Connected :=
  { preconnected := fun v₁ v₂ =>
      (glueGraph_reachable_root H hH x N u v₁).symm.trans
        (glueGraph_reachable_root H hH x N u v₂)
    nonempty := ⟨.inr u⟩ }

private theorem glueGraph_degree_inl {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) (u : Fin N)
    (a : { v : V // v ≠ x }) :
    (glueGraph H x N u).degree (.inl a) = H.degree a.1 := by
  classical
  rw [← (glueGraph H x N u).card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
    ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨v, hv⟩ =>
        ⟨Sum.elim (fun b : { v : V // v ≠ x } => b.1) (fun _ : Fin N => x) v, by
          cases v with
          | inl b =>
            exact (H.mem_neighborFinset _ _).mpr
              (((glueGraph H x N u).mem_neighborFinset _ _).mp hv)
          | inr i =>
            exact (H.mem_neighborFinset _ _).mpr
              ((((glueGraph H x N u).mem_neighborFinset _ _).mp hv).1)⟩
      invFun := fun ⟨y, hy⟩ =>
        ⟨if h : y = x then .inr u else .inl ⟨y, h⟩, by
          split_ifs with h
          · exact ((glueGraph H x N u).mem_neighborFinset _ _).mpr
              ⟨(H.mem_neighborFinset _ _).mp (h ▸ hy), rfl⟩
          · exact ((glueGraph H x N u).mem_neighborFinset _ _).mpr
              ((H.mem_neighborFinset _ _).mp hy)⟩
      left_inv := fun ⟨v, hv⟩ => by
        cases v with
        | inl b => apply Subtype.ext; simp [b.2]
        | inr i =>
          apply Subtype.ext
          have hadj := ((glueGraph H x N u).mem_neighborFinset _ _).mp hv
          simp [hadj.2.symm]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        dsimp only
        split_ifs with h
        · exact h.symm
        · rfl }

private theorem glueGraph_degree_inr_ne {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) (u i : Fin N) (hi : i ≠ u) :
    (glueGraph H x N u).degree (.inr i) = (SimpleGraph.pathGraph N).degree i := by
  classical
  rw [← (glueGraph H x N u).card_neighborFinset_eq_degree,
    ← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree,
    ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨v, hv⟩ =>
        match v, hv with
        | .inl b, hb =>
          False.elim (hi (((glueGraph H x N u).mem_neighborFinset _ _).mp hb).1)
        | .inr j, hb =>
          ⟨j, ((SimpleGraph.pathGraph N).mem_neighborFinset _ _).mpr
            (((glueGraph H x N u).mem_neighborFinset _ _).mp hb)⟩
      invFun := fun ⟨j, hj⟩ =>
        ⟨.inr j, ((glueGraph H x N u).mem_neighborFinset _ _).mpr
          (((SimpleGraph.pathGraph N).mem_neighborFinset _ _).mp hj)⟩
      left_inv := fun ⟨v, hv⟩ => by
        cases v with
        | inl b => exact False.elim (hi (((glueGraph H x N u).mem_neighborFinset _ _).mp hv).1)
        | inr j => rfl
      right_inv := fun ⟨j, hj⟩ => rfl }

private theorem glueGraph_degree_inr_root {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) (u : Fin N) :
    (glueGraph H x N u).degree (.inr u) = H.degree x + (SimpleGraph.pathGraph N).degree u := by
  classical
  rw [← (glueGraph H x N u).card_neighborFinset_eq_degree,
    ← H.card_neighborFinset_eq_degree,
    ← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree,
    ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_sum]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨v, hv⟩ =>
        match v, hv with
        | .inl b, hb =>
          .inl ⟨b.1, (H.mem_neighborFinset _ _).mpr
            ((((glueGraph H x N u).mem_neighborFinset _ _).mp hb).2)⟩
        | .inr j, hb =>
          .inr ⟨j, ((SimpleGraph.pathGraph N).mem_neighborFinset _ _).mpr
            (((glueGraph H x N u).mem_neighborFinset _ _).mp hb)⟩
      invFun := fun
        | .inl ⟨y, hy⟩ =>
          have hadj := (H.mem_neighborFinset _ _).mp hy
          ⟨.inl ⟨y, (H.ne_of_adj hadj).symm⟩,
            ((glueGraph H x N u).mem_neighborFinset _ _).mpr ⟨rfl, hadj⟩⟩
        | .inr ⟨j, hj⟩ =>
          ⟨.inr j, ((glueGraph H x N u).mem_neighborFinset _ _).mpr
            (((SimpleGraph.pathGraph N).mem_neighborFinset _ _).mp hj)⟩
      left_inv := fun ⟨v, hv⟩ => by cases v <;> rfl
      right_inv := fun
        | .inl ⟨y, hy⟩ => rfl
        | .inr ⟨j, hj⟩ => rfl }

private theorem glueGraph_isTree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hH : H.IsTree) (x : V)
    (N : ℕ) [NeZero N] (u : Fin N) : (glueGraph H x N u).IsTree := by
  classical
  have := Fintype.ofFinite V
  have hconn := glueGraph_connected H hH.connected x N u
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hsplit :
      ∀ f : V → ℕ, (∑ a : { v : V // v ≠ x }, f a.1) + f x = ∑ v : V, f v := by
    intro f
    have heq := Fintype.sum_equiv (Equiv.sumCompl fun v : V => v = x)
      (fun s => match s with | .inl a => f a.1 | .inr b => f b.1) f
      (fun s => by cases s <;> rfl)
    rw [Fintype.sum_sum_type, Fintype.sum_unique, add_comm] at heq
    convert heq using 2
  have hdeg_sum :
      ∑ v : GlueVert x N, (glueGraph H x N u).degree v =
        (∑ v : V, H.degree v) + ∑ i : Fin N, (SimpleGraph.pathGraph N).degree i := by
    rw [Fintype.sum_sum_type]
    have hL : ∑ a : { v : V // v ≠ x }, (glueGraph H x N u).degree (.inl a) =
        ∑ a : { v : V // v ≠ x }, H.degree a.1 :=
      Finset.sum_congr rfl fun a _ => glueGraph_degree_inl H x N u a
    have hR : ∑ i : Fin N, (glueGraph H x N u).degree (.inr i) =
        H.degree x + ∑ i : Fin N, (SimpleGraph.pathGraph N).degree i := by
      have hi : ∀ i : Fin N, (glueGraph H x N u).degree (.inr i) =
          (if i = u then H.degree x else 0) + (SimpleGraph.pathGraph N).degree i := by
        intro i
        by_cases hiu : i = u
        · subst hiu; simp [glueGraph_degree_inr_root]
        · simp [hiu, glueGraph_degree_inr_ne H x N u i hiu]
      simp_rw [hi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hL, hR, ← add_assoc, hsplit (fun v => H.degree v)]
  have hedge : Finset.card (glueGraph H x N u).edgeFinset =
      Finset.card H.edgeFinset + Finset.card (SimpleGraph.pathGraph N).edgeFinset := by
    have h2 : 2 * Finset.card (glueGraph H x N u).edgeFinset =
        2 * (Finset.card H.edgeFinset + Finset.card (SimpleGraph.pathGraph N).edgeFinset) := by
      rw [mul_add, ← SimpleGraph.sum_degrees_eq_twice_card_edges,
        ← SimpleGraph.sum_degrees_eq_twice_card_edges,
        ← SimpleGraph.sum_degrees_eq_twice_card_edges, hdeg_sum]
    omega
  have hP_tree : (SimpleGraph.pathGraph N).IsTree :=
    SimpleGraph.isTree_pathGraph.mpr (NeZero.ne N)
  have hH_card := hH.card_edgeFinset
  have hP_card := hP_tree.card_edgeFinset
  have hV_glue : Fintype.card (GlueVert x N) + 1 = Fintype.card V + N := by
    have hcompl := Fintype.card_congr (Equiv.sumCompl fun v : V => v = x)
    have hne_card : Fintype.card { v : V // v ≠ x } = Fintype.card { v : V // ¬ v = x } := rfl
    rw [Fintype.card_sum, Fintype.card_unique, add_comm] at hcompl
    rw [Fintype.card_sum, Fintype.card_fin, hne_card]
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet, hedge]
  simp only [Fintype.card_fin] at hP_card
  omega

private theorem glueGraph_sum_degree_sq_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (hdeg : 1 ≤ H.degree x)
    (N : ℕ) [NeZero N] (u : Fin N) (hu0 : 0 < u.val) (huN : u.val + 1 < N) :
    ∑ v : GlueVert x N, (glueGraph H x N 0).degree v ^ 2 <
      ∑ v : GlueVert x N, (glueGraph H x N u).degree v ^ 2 := by
  classical
  have hN3 : 3 ≤ N := by omega
  have hu_ne0 : u ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero] at hv
    omega
  have h0_eq : (0 : Fin N) = ⟨0, NeZero.pos N⟩ := rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hL : ∑ a : { v : V // v ≠ x }, (glueGraph H x N 0).degree (.inl a) ^ 2 =
      ∑ a : { v : V // v ≠ x }, (glueGraph H x N u).degree (.inl a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [glueGraph_degree_inl, glueGraph_degree_inl]
  rw [hL]
  refine Nat.add_lt_add_left ?_ _
  have hsplit : ∀ f : Fin N → ℕ,
      ∑ i : Fin N, f i = f 0 + f u + ∑ i ∈ (Finset.univ.erase 0).erase u, f i := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
      ← Finset.add_sum_erase (Finset.univ.erase 0) f
        (Finset.mem_erase.mpr ⟨hu_ne0, Finset.mem_univ u⟩)]
    omega
  rw [hsplit, hsplit]
  have hrest :
      ∑ i ∈ (Finset.univ.erase 0).erase u, (glueGraph H x N 0).degree (.inr i) ^ 2 =
        ∑ i ∈ (Finset.univ.erase 0).erase u, (glueGraph H x N u).degree (.inr i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [glueGraph_degree_inr_ne H x N 0 i hi.2.1, glueGraph_degree_inr_ne H x N u i hi.1]
  rw [hrest]
  refine Nat.add_lt_add_right ?_ _
  rw [glueGraph_degree_inr_root H x N 0, glueGraph_degree_inr_ne H x N 0 u hu_ne0,
    glueGraph_degree_inr_ne H x N u 0 hu_ne0.symm, glueGraph_degree_inr_root H x N u,
    h0_eq, pathGraph_degree_zero (by omega : 2 ≤ N), pathGraph_degree_mid u hu0 huN]
  nlinarith

private theorem glueGraph_largestAdjacencyEigenvalue_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.IsTree) (x : V) (hdeg : 1 ≤ H.degree x)
    (N : ℕ) [NeZero N] (u : Fin N) (hu0 : 0 < u.val) (huN : u.val + 1 < N) :
    largestAdjacencyEigenvalue (glueGraph H x N 0) <
      largestAdjacencyEigenvalue (glueGraph H x N u) := by
  have hex_H : ∃ y : V, H.Adj x y := by
    by_contra h
    push Not at h
    have hns : H.neighborFinset x = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun y hy => h y ((H.mem_neighborFinset x y).mp hy)
    have hdeg0 : H.degree x = 0 := by rw [SimpleGraph.degree, hns, Finset.card_empty]
    omega
  classical
  have hN3 : 3 ≤ N := by omega
  have h0_eq : (0 : Fin N) = ⟨0, NeZero.pos N⟩ := rfl
  let T0 := glueGraph H x N 0
  let Tu := glueGraph H x N u
  have hcard : 2 ≤ Fintype.card (GlueVert x N) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨v, hvv, hv_pos, hv_eig, _⟩ :=
    exists_pos_eigenvector_largestAdjacencyEigenvalue T0
      (glueGraph_connected H hH.connected x N 0) hcard
  set lam := largestAdjacencyEigenvalue T0
  have hu_ne0 : u ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero] at hv
    omega
  by_cases hcmp : v (.inr 0) < v (.inr u)
  · have hdiff : v ⬝ᵥ (Tu.adjMatrix ℝ *ᵥ v) - v ⬝ᵥ (T0.adjMatrix ℝ *ᵥ v) =
        2 * (∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) else 0) *
          (v (.inr u) - v (.inr 0)) := by
      rw [SimpleGraph.dotProduct_mulVec_adjMatrix, SimpleGraph.dotProduct_mulVec_adjMatrix,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ z₁ : GlueVert x N,
          ((∑ z₂ : GlueVert x N, if Tu.Adj z₁ z₂ then v z₁ * v z₂ else 0) -
            ∑ z₂ : GlueVert x N, if T0.Adj z₁ z₂ then v z₁ * v z₂ else 0) =
          match z₁ with
          | .inl a => if H.Adj a.1 x then v (.inl a) * (v (.inr u) - v (.inr 0)) else 0
          | .inr i =>
            if i = u then
              ∑ a : { w : V // w ≠ x },
                if H.Adj a.1 x then v (.inl a) * v (.inr u) else 0
            else if i = 0 then
              -(∑ a : { w : V // w ≠ x },
                if H.Adj a.1 x then v (.inl a) * v (.inr 0) else 0)
            else 0 := by
        intro z₁
        rw [← Finset.sum_sub_distrib, Fintype.sum_sum_type]
        cases z₁ with
        | inl a =>
          have hL : (∑ b : { w : V // w ≠ x },
              ((if Tu.Adj (.inl a) (.inl b) then v (.inl a) * v (.inl b) else 0) -
                if T0.Adj (.inl a) (.inl b) then v (.inl a) * v (.inl b) else 0)) = 0 :=
            Finset.sum_eq_zero fun b _ => by simp [Tu, T0, glueGraph, glueAdj]
          have hR : (∑ j : Fin N,
              ((if Tu.Adj (.inl a) (.inr j) then v (.inl a) * v (.inr j) else 0) -
                if T0.Adj (.inl a) (.inr j) then v (.inl a) * v (.inr j) else 0)) =
              if H.Adj a.1 x then v (.inl a) * (v (.inr u) - v (.inr 0)) else 0 := by
            by_cases ha : H.Adj a.1 x
            · have hite : ∀ j : Fin N,
                  ((if Tu.Adj (.inl a) (.inr j) then v (.inl a) * v (.inr j) else 0) -
                    if T0.Adj (.inl a) (.inr j) then v (.inl a) * v (.inr j) else 0) =
                  (if j = u then v (.inl a) * v (.inr u) else 0) -
                    (if j = 0 then v (.inl a) * v (.inr 0) else 0) := by
                intro j
                simp only [Tu, T0, glueGraph, glueAdj, ha, true_and]
                split_ifs <;> subst_vars <;> simp
              simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq',
                Finset.mem_univ, ite_true]
              simp only [ha, ↓reduceIte]
              ring
            · simp only [ha, ↓reduceIte]
              exact Finset.sum_eq_zero fun j _ => by simp [Tu, T0, glueGraph, glueAdj, ha]
          rw [hL, hR, zero_add]
        | inr i =>
          have hR : (∑ j : Fin N,
              ((if Tu.Adj (.inr i) (.inr j) then v (.inr i) * v (.inr j) else 0) -
                if T0.Adj (.inr i) (.inr j) then v (.inr i) * v (.inr j) else 0)) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [Tu, T0, glueGraph, glueAdj]
          have hL : (∑ a : { w : V // w ≠ x },
              ((if Tu.Adj (.inr i) (.inl a) then v (.inr i) * v (.inl a) else 0) -
                if T0.Adj (.inr i) (.inl a) then v (.inr i) * v (.inl a) else 0)) =
              if i = u then
                ∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr u) else 0
              else if i = 0 then
                -(∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr 0) else 0)
              else 0 := by
            by_cases hiu : i = u
            · subst hiu
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp [Tu, T0, glueGraph, glueAdj, hu_ne0, H.adj_comm, mul_comm]
            · simp only [hiu, ↓reduceIte]
              by_cases hi0 : i = 0
              · subst hi0
                simp only [↓reduceIte, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun a _ => ?_
                simp [Tu, T0, glueGraph, glueAdj, hu_ne0.symm, H.adj_comm, mul_comm]
              · simp only [hi0, ↓reduceIte]
                exact Finset.sum_eq_zero fun a _ => by simp [Tu, T0, glueGraph, glueAdj, hiu, hi0]
          rw [hL, hR, add_zero]
      simp_rw [hterm, Fintype.sum_sum_type]
      have hR_sum : (∑ i : Fin N,
          if i = u then
            ∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr u) else 0
          else if i = 0 then
            -(∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr 0) else 0)
          else 0) =
          (∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr u) else 0) -
          (∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr 0) else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) _
            (Finset.mem_erase.mpr ⟨hu_ne0.symm, Finset.mem_univ 0⟩)]
        have hzero : ∑ i ∈ (Finset.univ.erase u).erase 0,
            (if i = u then
              ∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr u) else 0
            else if i = 0 then
              -(∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr 0) else 0)
            else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [Finset.mem_erase, Finset.mem_erase] at hi
            simp [hi.1, hi.2.1]
        simp [hu_ne0.symm, hzero, sub_eq_add_neg]
      have hL_sum : (∑ a : { w : V // w ≠ x },
          if H.Adj a.1 x then v (.inl a) * (v (.inr u) - v (.inr 0)) else 0) =
          (∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) else 0) *
            (v (.inr u) - v (.inr 0)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      have hR_factor :
          (∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr u) else 0) -
          (∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) * v (.inr 0) else 0) =
          (∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) else 0) *
            (v (.inr u) - v (.inr 0)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      rw [hR_sum, hL_sum, hR_factor]
      ring
    have hHsum_pos : 0 < ∑ a : { w : V // w ≠ x }, if H.Adj a.1 x then v (.inl a) else 0 := by
      obtain ⟨y, hadj⟩ := hex_H
      let a₀ : { w : V // w ≠ x } := ⟨y, (H.ne_of_adj hadj).symm⟩
      refine Finset.sum_pos'
        (fun a _ => by split_ifs <;> [exact (hv_pos _).le; exact le_rfl])
        ⟨a₀, Finset.mem_univ _, by simp [a₀, hadj.symm, hv_pos]⟩
    have hdiff_pos :
        0 < v ⬝ᵥ (Tu.adjMatrix ℝ *ᵥ v) - v ⬝ᵥ (T0.adjMatrix ℝ *ᵥ v) := by
      rw [hdiff]
      exact mul_pos (mul_pos two_pos hHsum_pos) (sub_pos.mpr hcmp)
    have hT0v : v ⬝ᵥ (T0.adjMatrix ℝ *ᵥ v) = lam := by
      rw [hv_eig, dotProduct_smul, hvv, smul_eq_mul, mul_one]
    have hTu_le := rayleigh_le_largestAdjacencyEigenvalue Tu v
    rw [hvv, mul_one] at hTu_le
    linarith
  · have hv_le : v (.inr u) ≤ v (.inr 0) := le_of_not_gt hcmp
    let revFn : Fin N → Fin N := fun i =>
      if h : i.val ≤ u.val then ⟨u.val - i.val, by omega⟩ else i
    have hrev_inv : Function.Involutive revFn := by
      intro i
      dsimp only [revFn]
      split_ifs with h1 h2
      · ext; dsimp; omega
      · exfalso; dsimp at h2; omega
      · rfl
    let σ : Equiv.Perm (GlueVert x N) :=
      { toFun := Sum.map id revFn
        invFun := Sum.map id revFn
        left_inv := fun z => by cases z with | inl a => rfl | inr i => simp [hrev_inv i]
        right_inv := fun z => by cases z with | inl a => rfl | inr i => simp [hrev_inv i] }
    let T1 : SimpleGraph (GlueVert x N) :=
      { Adj := fun z₁ z₂ => Tu.Adj (σ z₁) (σ z₂)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun z h => Tu.loopless.irrefl (σ z) h⟩ }
    let _ : DecidableRel T1.Adj := fun z₁ z₂ =>
      inferInstanceAs (Decidable (Tu.Adj (σ z₁) (σ z₂)))
    let iso1 : T1 ≃g Tu :=
      { toEquiv := σ
        map_rel_iff' := Iff.rfl }
    have hT1_eq : largestAdjacencyEigenvalue T1 = largestAdjacencyEigenvalue Tu :=
      largestAdjacencyEigenvalue_congr iso1
    let u1 : Fin N := ⟨u.val + 1, huN⟩
    have hu1_ne0 : u1 ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp [u1] at this; omega
    have hu1_neu : u1 ≠ u := by
      intro h; have := congrArg Fin.val h; dsimp [u1] at this; omega
    have hrev0 : revFn 0 = u := by
      ext; simp [revFn]
    have hrev_u : revFn u = 0 := by rw [← hrev0, hrev_inv 0]
    have hrev_u1 : revFn u1 = u1 := by
      dsimp only [revFn, u1]
      simp [show ¬ u.val + 1 ≤ u.val by omega]
    have hT0_uu1 : T0.Adj (.inr u) (.inr u1) := by
      simp [T0, glueGraph, glueAdj, SimpleGraph.pathGraph_adj, u1]
    have hT0_0u1 : ¬ T0.Adj (.inr 0) (.inr u1) := by
      simp [T0, glueGraph, glueAdj, SimpleGraph.pathGraph_adj, u1]
      omega
    have hrev_inj : Function.Injective revFn := hrev_inv.injective
    have hadj_iff : ∀ z₁ z₂ : GlueVert x N,
        T1.Adj z₁ z₂ ↔
          if (z₁ = .inr u ∧ z₂ = .inr u1) ∨ (z₁ = .inr u1 ∧ z₂ = .inr u) then False
          else if (z₁ = .inr 0 ∧ z₂ = .inr u1) ∨
              (z₁ = .inr u1 ∧ z₂ = .inr 0) then True
          else T0.Adj z₁ z₂ := by
      intro z₁ z₂
      cases z₁ with
      | inl a₁ =>
        cases z₂ with
        | inl a₂ => simp [T1, Tu, T0, σ, glueGraph, glueAdj]
        | inr j₂ =>
          have hne_u : (Sum.inl a₁ : GlueVert x N) ≠ .inr u := Sum.inl_ne_inr
          have hne_u1 : (Sum.inl a₁ : GlueVert x N) ≠ .inr u1 := Sum.inl_ne_inr
          have hne_0 : (Sum.inl a₁ : GlueVert x N) ≠ .inr 0 := Sum.inl_ne_inr
          simp only [hne_u, hne_u1, hne_0, false_and, or_self, ↓reduceIte]
          change (H.Adj a₁.1 x ∧ revFn j₂ = u) ↔ (H.Adj a₁.1 x ∧ j₂ = 0)
          rw [← hrev0, hrev_inj.eq_iff]
      | inr i₁ =>
        cases z₂ with
        | inl a₂ =>
          have hne_u : (Sum.inl a₂ : GlueVert x N) ≠ .inr u := Sum.inl_ne_inr
          have hne_u1 : (Sum.inl a₂ : GlueVert x N) ≠ .inr u1 := Sum.inl_ne_inr
          have hne_0 : (Sum.inl a₂ : GlueVert x N) ≠ .inr 0 := Sum.inl_ne_inr
          simp only [hne_u, hne_u1, hne_0, and_false, or_self, ↓reduceIte]
          change (revFn i₁ = u ∧ H.Adj x a₂.1) ↔ (i₁ = 0 ∧ H.Adj x a₂.1)
          rw [← hrev0, hrev_inj.eq_iff]
        | inr i₂ =>
          change (SimpleGraph.pathGraph N).Adj (revFn i₁) (revFn i₂) ↔ _
          split_ifs with hbad hgood
          · simp only [iff_false]
            rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain rfl := Sum.inr.inj h1
              obtain rfl := Sum.inr.inj h2
              rw [hrev_u, hrev_u1]
              simp only [SimpleGraph.pathGraph_adj, Fin.val_zero]
              dsimp only [u1]
              omega
            · obtain rfl := Sum.inr.inj h1
              obtain rfl := Sum.inr.inj h2
              rw [hrev_u, hrev_u1]
              simp only [SimpleGraph.pathGraph_adj, Fin.val_zero]
              dsimp only [u1]
              omega
          · simp only [iff_true]
            rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain rfl := Sum.inr.inj h1
              obtain rfl := Sum.inr.inj h2
              rw [hrev0, hrev_u1]
              simp [SimpleGraph.pathGraph_adj, u1]
            · obtain rfl := Sum.inr.inj h1
              obtain rfl := Sum.inr.inj h2
              rw [hrev0, hrev_u1]
              simp [SimpleGraph.pathGraph_adj, u1]
          · simp only [T0, glueGraph, glueAdj, SimpleGraph.pathGraph_adj]
            have hrev_val : ∀ k : Fin N,
                (revFn k).val = if k.val ≤ u.val then u.val - k.val else k.val := by
              intro k; dsimp only [revFn]; split_ifs <;> rfl
            have hb1 : ¬ (i₁ = u ∧ i₂ = u1) := fun ⟨h1, h2⟩ =>
              hbad (Or.inl ⟨congrArg Sum.inr h1, congrArg Sum.inr h2⟩)
            have hb2 : ¬ (i₁ = u1 ∧ i₂ = u) := fun ⟨h1, h2⟩ =>
              hbad (Or.inr ⟨congrArg Sum.inr h1, congrArg Sum.inr h2⟩)
            have hg1 : ¬ (i₁ = 0 ∧ i₂ = u1) := fun ⟨h1, h2⟩ =>
              hgood (Or.inl ⟨congrArg Sum.inr h1, congrArg Sum.inr h2⟩)
            have hg2 : ¬ (i₁ = u1 ∧ i₂ = 0) := fun ⟨h1, h2⟩ =>
              hgood (Or.inr ⟨congrArg Sum.inr h1, congrArg Sum.inr h2⟩)
            simp only [Fin.ext_iff, Fin.val_zero, u1] at hb1 hb2 hg1 hg2
            rw [hrev_val i₁, hrev_val i₂]
            split_ifs <;> omega
    have hdiff_coord : ∀ z : GlueVert x N,
        (T1.adjMatrix ℝ *ᵥ v) z - (T0.adjMatrix ℝ *ᵥ v) z =
          if z = .inr u then -v (.inr u1)
          else if z = .inr 0 then v (.inr u1)
          else if z = .inr u1 then v (.inr 0) - v (.inr u)
          else 0 := by
      intro z
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      have hent : ∀ w : GlueVert x N,
          T1.adjMatrix ℝ z w * v w - T0.adjMatrix ℝ z w * v w =
            (if (z = .inr u ∧ w = .inr u1) ∨ (z = .inr u1 ∧ w = .inr u) then -v w else 0) +
            (if (z = .inr 0 ∧ w = .inr u1) ∨ (z = .inr u1 ∧ w = .inr 0) then v w else 0) := by
        intro w
        by_cases hbad : (z = .inr u ∧ w = .inr u1) ∨ (z = .inr u1 ∧ w = .inr u)
        · have hng : ¬ ((z = .inr 0 ∧ w = .inr u1) ∨ (z = .inr u1 ∧ w = .inr 0)) := by
            rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> rcases hbad with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
            · exact hu_ne0 (Sum.inr.inj (hb1.symm.trans h1))
            · exact hu1_ne0 (Sum.inr.inj (hb1.symm.trans h1))
            · exact hu1_ne0 (Sum.inr.inj (hb2.symm.trans h2))
            · exact hu_ne0 (Sum.inr.inj (hb2.symm.trans h2))
          have hT1n : ¬ T1.Adj z w := by simp [hadj_iff z w, hbad]
          have hT0y : T0.Adj z w := by
            rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hT0_uu1
            · exact hT0_uu1.symm
          simp [SimpleGraph.adjMatrix_apply, hT1n, hT0y, hbad, hng]
        · by_cases hgood : (z = .inr 0 ∧ w = .inr u1) ∨ (z = .inr u1 ∧ w = .inr 0)
          · have hT1y : T1.Adj z w := by simp [hadj_iff z w, hbad, hgood]
            have hT0n : ¬ T0.Adj z w := by
              rcases hgood with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hT0_0u1
              · exact fun h => hT0_0u1 h.symm
            simp [SimpleGraph.adjMatrix_apply, hT1y, hT0n, hbad, hgood]
          · have heq : T1.Adj z w ↔ T0.Adj z w := by simp [hadj_iff z w, hbad, hgood]
            simp [SimpleGraph.adjMatrix_apply, heq, hbad, hgood]
      simp_rw [hent]
      split_ifs with hzu hz0 hzu1
      · subst hzu
        simp [hu_ne0, hu1_neu.symm]
      · subst hz0
        simp [hu_ne0.symm, hu1_ne0.symm]
      · subst hzu1
        simp [hu1_neu, hu1_ne0, Finset.sum_add_distrib]
        ring
      · simp [hzu, hz0, hzu1]
    have hdiff_rayleigh :
        v ⬝ᵥ (T1.adjMatrix ℝ *ᵥ v) - v ⬝ᵥ (T0.adjMatrix ℝ *ᵥ v) =
          2 * v (.inr u1) * (v (.inr 0) - v (.inr u)) := by
      have hd : v ⬝ᵥ (T1.adjMatrix ℝ *ᵥ v) - v ⬝ᵥ (T0.adjMatrix ℝ *ᵥ v) =
          ∑ z : GlueVert x N,
            v z * ((T1.adjMatrix ℝ *ᵥ v) z - (T0.adjMatrix ℝ *ᵥ v) z) := by
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hd]
      simp_rw [hdiff_coord, Fintype.sum_sum_type]
      have hL0 : ∑ a : { w : V // w ≠ x },
          v (.inl a) * (if (.inl a : GlueVert x N) = .inr u then -v (.inr u1)
            else if (.inl a : GlueVert x N) = .inr 0 then v (.inr u1)
            else if (.inl a : GlueVert x N) = .inr u1 then v (.inr 0) - v (.inr u) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have h1 : (Sum.inl a : GlueVert x N) ≠ .inr u := Sum.inl_ne_inr
        have h2 : (Sum.inl a : GlueVert x N) ≠ .inr 0 := Sum.inl_ne_inr
        have h3 : (Sum.inl a : GlueVert x N) ≠ .inr u1 := Sum.inl_ne_inr
        simp [h1, h2, h3]
      have hR : ∑ i : Fin N,
          v (.inr i) * (if (.inr i : GlueVert x N) = .inr u then -v (.inr u1)
            else if (.inr i : GlueVert x N) = .inr 0 then v (.inr u1)
            else if (.inr i : GlueVert x N) = .inr u1 then v (.inr 0) - v (.inr u) else 0) =
          2 * v (.inr u1) * (v (.inr 0) - v (.inr u)) := by
        have hsplit : ∀ i : Fin N,
            v (.inr i) * (if (.inr i : GlueVert x N) = .inr u then -v (.inr u1)
              else if (.inr i : GlueVert x N) = .inr 0 then v (.inr u1)
              else if (.inr i : GlueVert x N) = .inr u1 then
                v (.inr 0) - v (.inr u) else 0) =
            (if i = u then -(v (.inr u) * v (.inr u1)) else 0) +
            (if i = 0 then v (.inr 0) * v (.inr u1) else 0) +
            (if i = u1 then v (.inr u1) * (v (.inr 0) - v (.inr u)) else 0) := by
          intro i
          simp only [Sum.inr.injEq]
          by_cases hiu : i = u
          · subst hiu; simp [hu_ne0, hu1_neu.symm]
          · by_cases hi0 : i = 0
            · subst hi0; simp [hiu, hu1_ne0.symm]
            · by_cases hiu1 : i = u1
              · subst hiu1; simp [hiu, hi0]
              · simp [hiu, hi0, hiu1]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [hL0, zero_add, hR]
    have hdiff_nn :
        0 ≤ v ⬝ᵥ (T1.adjMatrix ℝ *ᵥ v) - v ⬝ᵥ (T0.adjMatrix ℝ *ᵥ v) := by
      rw [hdiff_rayleigh]
      exact mul_nonneg (mul_nonneg two_pos.le (hv_pos _).le) (sub_nonneg.mpr hv_le)
    have hT0v : v ⬝ᵥ (T0.adjMatrix ℝ *ᵥ v) = lam := by
      rw [hv_eig, dotProduct_smul, hvv, smul_eq_mul, mul_one]
    have hT1_le := rayleigh_le_largestAdjacencyEigenvalue T1 v
    rw [hvv, mul_one] at hT1_le
    have hle : lam ≤ largestAdjacencyEigenvalue T1 := by linarith
    refine lt_of_le_of_ne (hle.trans_eq hT1_eq) fun heq => ?_
    have hT1_eq_lam : largestAdjacencyEigenvalue T1 = lam := hT1_eq.trans heq.symm
    have hray_eq :
        v ⬝ᵥ (T1.adjMatrix ℝ *ᵥ v) = largestAdjacencyEigenvalue T1 * (v ⬝ᵥ v) := by
      rw [hvv, mul_one, hT1_eq_lam]
      linarith
    have hv_eig1 := mulVec_eq_of_rayleigh_eq T1 hray_eq
    rw [hT1_eq_lam, ← hv_eig] at hv_eig1
    have hu_coord := congrFun hv_eig1 (.inr u)
    have hd := hdiff_coord (.inr u)
    simp only [hu_coord, sub_self, ↓reduceIte] at hd
    have hpos_u1 := hv_pos (.inr u1)
    linarith

end GlueGraph

section TreeSurgery

open Classical in
private theorem exists_adj_mem_support_notMem_support {V : Type*} {G : SimpleGraph V}
    (S : Set V) : ∀ {a b : V}, (w : G.Walk a b) → a ∈ S → b ∉ S →
    ∃ y ∈ S, ∃ z ∉ S, G.Adj y z ∧ y ∈ w.support ∧ z ∈ w.support
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, @SimpleGraph.Walk.cons _ _ _ c _ hadj q, ha, hb =>
    if hc : c ∈ S then
      let ⟨y, hyS, z, hzS, hyz, hyw, hzw⟩ :=
        exists_adj_mem_support_notMem_support S q hc hb
      ⟨y, hyS, z, hzS, hyz, q.support_subset_support_cons hadj hyw,
        q.support_subset_support_cons hadj hzw⟩
    else
      ⟨a, ha, c, hc, hadj, SimpleGraph.Walk.start_mem_support _, by simp⟩

private theorem isTree_iso_pathGraph_of_degree_le_two_at_root {W : Type*}
    [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ v : W, T.degree v ≤ 2)
    (r : W) (hr : T.degree r ≤ 1) :
    ∃ e : SimpleGraph.pathGraph (Fintype.card W) ≃g T,
      e ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r := by
  classical
  have : Nonempty W := ⟨r⟩
  let s : Set ℕ := { k | ∃ v : W, ∃ p : T.Walk r v, p.IsPath ∧ p.length = k }
  have hs_fin : s.Finite :=
    Set.finite_le_nat (Fintype.card W) |>.subset fun k ⟨_, _, hp, hk⟩ =>
      hk ▸ hp.length_lt.le
  have hs_ne : s.Nonempty := ⟨0, r, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  let sFin := hs_fin.toFinset
  have hsFin_ne : sFin.Nonempty := hs_fin.toFinset_nonempty.mpr hs_ne
  obtain ⟨v, p, hp, hlen_m⟩ := hs_fin.mem_toFinset.mp (Finset.max'_mem sFin hsFin_ne)
  have hlen_max : ∀ w : W, ∀ q : T.Walk r w, q.IsPath → q.length ≤ p.length := by
    intro w q hq
    rw [hlen_m]
    exact Finset.le_max' sFin q.length (hs_fin.mem_toFinset.mpr ⟨w, q, hq, rfl⟩)
  have hcover : ∀ z : W, z ∈ p.support := by
    intro z
    by_contra hz
    obtain ⟨w_conn⟩ := hT.connected r z
    obtain ⟨y, hy_sup, x, hx_sup, hyx, _, _⟩ :=
      exists_adj_mem_support_notMem_support { u | u ∈ p.support } w_conn
        (SimpleGraph.Walk.start_mem_support p) hz
    obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy_sup
    rcases lt_or_eq_of_le hi_le with hi_lt | hi_end
    · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have hyr : y = r := by simpa using hi_eq.symm
        subst hyr
        let y₁ := p.getVert 1
        have hadj1 : T.Adj y y₁ := by
          simpa [SimpleGraph.Walk.getVert_zero] using p.adj_getVert_succ hi_lt
        have hy1_sup : y₁ ∈ p.support :=
          SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨1, rfl, hi_lt⟩
        have hne : x ≠ y₁ := fun h => hx_sup (h ▸ hy1_sup)
        have hpair : {x, y₁} ⊆ T.neighborFinset y := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [SimpleGraph.mem_neighborFinset]
          rcases ha with rfl | rfl <;> assumption
        have h2 : 2 ≤ T.degree y := by
          rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
          exact Finset.card_le_card hpair
        omega
      · let y₀ := p.getVert (i - 1)
        let y₂ := p.getVert (i + 1)
        have hadj0 : T.Adj y y₀ := by
          have h := (p.adj_getVert_succ (by omega : i - 1 < p.length)).symm
          rw [show i - 1 + 1 = i by omega, hi_eq] at h
          exact h
        have hadj2 : T.Adj y y₂ := by
          have h := p.adj_getVert_succ hi_lt
          rwa [hi_eq] at h
        have hy0_sup : y₀ ∈ p.support :=
          SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨i - 1, rfl, by omega⟩
        have hy2_sup : y₂ ∈ p.support :=
          SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨i + 1, rfl, hi_lt⟩
        have hne0x : y₀ ≠ x := fun h => hx_sup (h ▸ hy0_sup)
        have hne2x : y₂ ≠ x := fun h => hx_sup (h ▸ hy2_sup)
        have hne02 : y₀ ≠ y₂ := by
          intro h
          have hinj := hp.getVert_injOn (by simp; omega : i - 1 ∈ {k | k ≤ p.length})
            (by simp; omega : i + 1 ∈ {k | k ≤ p.length}) h
          omega
        have htri : {y₀, y₂, x} ⊆ T.neighborFinset y := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [SimpleGraph.mem_neighborFinset]
          rcases ha with rfl | rfl | rfl <;> assumption
        have h3 : 3 ≤ T.degree y := by
          have hcard : Finset.card ({y₀, y₂, x} : Finset W) = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hne2x]
            simp [hne02, hne0x]
          rw [← T.card_neighborFinset_eq_degree, ← hcard]
          exact Finset.card_le_card htri
        have hdy := hdeg y
        omega
    · subst hi_end
      have hyv : y = v := by simpa [SimpleGraph.Walk.getVert_length] using hi_eq.symm
      subst hyv
      have hlen := hlen_max x (p.concat hyx) (hp.concat hx_sup hyx)
      rw [SimpleGraph.Walk.length_concat] at hlen
      omega
  have hlen_card : p.length + 1 = Fintype.card W := by
    have huniv : p.support.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun z => List.mem_toFinset.mpr (hcover z)
    have hcard := congrArg Finset.card huniv
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support,
      Finset.card_univ] at hcard
    exact hcard
  let φ : SimpleGraph.pathGraph (Fintype.card W) →g T :=
    { toFun := fun i => p.getVert i.val
      map_rel' := by
        intro i j hij
        rw [SimpleGraph.pathGraph_adj] at hij
        rcases hij with hij | hij
        · have hi_lt : i.val < p.length := by omega
          have h := p.adj_getVert_succ hi_lt
          rwa [hij] at h
        · have hj_lt : j.val < p.length := by omega
          have h := (p.adj_getVert_succ hj_lt).symm
          rwa [hij] at h }
  have hinj : Function.Injective φ := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (hp.getVert_injOn (by simp; omega) (by simp; omega) hij)
  let eEquiv := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, by simp⟩)
  let G' : SimpleGraph W :=
    { Adj := fun a b =>
        (SimpleGraph.pathGraph (Fintype.card W)).Adj (eEquiv.symm a) (eEquiv.symm b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => (SimpleGraph.pathGraph _).loopless.irrefl _ h⟩ }
  let isoG' : SimpleGraph.pathGraph (Fintype.card W) ≃g G' :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {i j} => by simp [G'] }
  have hG'_conn : G'.Connected := by
    have hP_conn : (SimpleGraph.pathGraph (Fintype.card W)).Connected :=
      (SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt Fintype.card_pos)).connected
    exact hP_conn.map isoG'.toHom eEquiv.surjective
  have hG'_le : G' ≤ T := by
    intro a b hab
    have h1 := φ.map_rel hab
    have he1 : φ (eEquiv.symm a) = a := eEquiv.apply_symm_apply a
    have he2 : φ (eEquiv.symm b) = b := eEquiv.apply_symm_apply b
    rwa [he1, he2] at h1
  have hT_le : T ≤ G' := (SimpleGraph.isTree_iff_minimal_connected.mp hT).2 hG'_conn hG'_le
  have hG'_eq : G' = T := le_antisymm hG'_le hT_le
  let isoT : SimpleGraph.pathGraph (Fintype.card W) ≃g T :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {i j} => by
        rw [← hG'_eq]
        exact isoG'.map_rel_iff }
  refine ⟨isoT, ?_⟩
  change φ ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r
  exact p.getVert_zero

private theorem isTree_iso_pathGraph_of_degree_le_two {n : ℕ}
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ v : Fin n, T.degree v ≤ 2) :
    Nonempty (T ≃g SimpleGraph.pathGraph n) := by
  have hnpos : 0 < n := by
    obtain ⟨v⟩ := hT.nonempty
    exact v.pos
  rcases Nat.eq_or_lt_of_le hnpos with hn1 | hn2
  · subst hn1
    exact ⟨{ toEquiv := Equiv.refl (Fin 1)
             map_rel_iff' := fun {a b} => by
               have hab : a = b := Subsingleton.elim a b
               subst hab
               simp }⟩
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨e, _⟩ := isTree_iso_pathGraph_of_degree_le_two_at_root T hT hdeg r (by omega)
    have he_eq : Fintype.card (Fin n) = n := Fintype.card_fin n
    exact ⟨{ toEquiv := e.symm.toEquiv.trans (Fin.castOrderIso he_eq).toEquiv
             map_rel_iff' := fun {a b} => by
               change (SimpleGraph.pathGraph n).Adj (Fin.cast he_eq (e.symm a))
                   (Fin.cast he_eq (e.symm b)) ↔ T.Adj a b
               have hc : ∀ x y : Fin (Fintype.card (Fin n)),
                   (SimpleGraph.pathGraph n).Adj (Fin.cast he_eq x) (Fin.cast he_eq y) ↔
                     (SimpleGraph.pathGraph (Fintype.card (Fin n))).Adj x y := by
                 intro x y
                 simp [SimpleGraph.pathGraph_adj]
               rw [hc, e.symm.map_rel_iff] }⟩

private def branchSet {V : Type*} (T : SimpleGraph V) (x u : V) : Set V :=
  { w | T.dist u w < T.dist x w }

private theorem mem_branchSet_self {V : Type*} {T : SimpleGraph V} {x u : V} (hadj : T.Adj x u) :
    u ∈ branchSet T x u := by
  change T.dist u u < T.dist x u
  rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  omega

private theorem notMem_branchSet_center {V : Type*} {T : SimpleGraph V} {x u : V}
    (hadj : T.Adj x u) : x ∉ branchSet T x u := by
  change ¬ (T.dist u x < T.dist x x)
  rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm]
  omega

private theorem dist_eq_of_mem_branchSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x u w : V} (hadj : T.Adj x u) (hw : w ∈ branchSet T x u) :
    T.dist x w = T.dist u w + 1 := by
  rcases hT.dist_eq_dist_add_one_of_adj w hadj with h | h
  · rwa [T.dist_comm (u := w) (v := x), T.dist_comm (u := w) (v := u)] at h
  · rw [T.dist_comm (u := w) (v := u), T.dist_comm (u := w) (v := x)] at h
    change T.dist u w < T.dist x w at hw
    omega

private theorem dist_eq_of_notMem_branchSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x u w : V} (hadj : T.Adj x u) (hw : w ∉ branchSet T x u) :
    T.dist u w = T.dist x w + 1 := by
  rcases hT.dist_eq_dist_add_one_of_adj w hadj with h | h
  · rw [T.dist_comm (u := w) (v := x), T.dist_comm (u := w) (v := u)] at h
    change ¬ (T.dist u w < T.dist x w) at hw
    omega
  · rwa [T.dist_comm (u := w) (v := u), T.dist_comm (u := w) (v := x)] at h

private theorem walk_mem_branchSet_of_length_eq_dist {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x u w : V} (hadj : T.Adj x u) (hw : w ∈ branchSet T x u)
    (q : T.Walk u w) (hq_path : q.IsPath) (hq_len : q.length = T.dist u w) :
    ∀ z ∈ q.support, z ∈ branchSet T x u := by
  intro z hz
  obtain ⟨q₁, q₂, _, _, hsplit⟩ := hq_path.mem_support_iff_exists_append.mp hz
  have hlen : q.length = q₁.length + q₂.length := by rw [hsplit, SimpleGraph.Walk.length_append]
  have h1 : T.dist u z ≤ q₁.length := T.dist_le q₁
  have h2 : T.dist z w ≤ q₂.length := T.dist_le q₂
  have htri : T.dist u w ≤ T.dist u z + T.dist z w := hT.connected.dist_triangle
  have hz1 : T.dist u z = q₁.length := by omega
  have hz2 : T.dist z w = q₂.length := by omega
  have hxz : T.dist x w ≤ T.dist x z + T.dist z w := hT.connected.dist_triangle
  have hxw := dist_eq_of_mem_branchSet hT hadj hw
  change T.dist u z < T.dist x z
  by_contra hnot
  have hz_out := dist_eq_of_notMem_branchSet hT hadj hnot
  have htri_xz : T.dist u z ≤ T.dist u x + T.dist x z := hT.connected.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at htri_xz
  omega

private theorem walk_notMem_branchSet_of_length_eq_dist {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x u b : V} (hadj : T.Adj x u) (hb : b ∉ branchSet T x u)
    (p : T.Walk x b) (hp_path : p.IsPath) (hp_len : p.length = T.dist x b) :
    ∀ z ∈ p.support, z ∉ branchSet T x u := by
  intro z hz hz_mem
  obtain ⟨p₁, p₂, _, _, hsplit⟩ := hp_path.mem_support_iff_exists_append.mp hz
  have hlen : p.length = p₁.length + p₂.length := by rw [hsplit, SimpleGraph.Walk.length_append]
  have h1 : T.dist x z ≤ p₁.length := T.dist_le p₁
  have h2 : T.dist z b ≤ p₂.length := T.dist_le p₂
  have htri : T.dist x b ≤ T.dist x z + T.dist z b := hT.connected.dist_triangle
  have hz1 : T.dist x z = p₁.length := by omega
  have hz2 : T.dist z b = p₂.length := by omega
  have hxz := dist_eq_of_mem_branchSet hT hadj hz_mem
  have huzb : T.dist u b ≤ T.dist u z + T.dist z b := hT.connected.dist_triangle
  have hub := dist_eq_of_notMem_branchSet hT hadj hb
  omega

private theorem branchSet_adj_outside {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x u a b : V} (hadj : T.Adj x u) (ha : a ∈ branchSet T x u)
    (hb : b ∉ branchSet T x u) (hab : T.Adj a b) : a = u ∧ b = x := by
  have hxa := dist_eq_of_mem_branchSet hT hadj ha
  have hub := dist_eq_of_notMem_branchSet hT hadj hb
  have hxb : T.dist x a = T.dist x b + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj x hab with h | h
    · exact h
    · exfalso
      have htri : T.dist u b ≤ T.dist u a + T.dist a b := hT.connected.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at htri
      omega
  obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist u a
  obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist x b
  have hq_in := walk_mem_branchSet_of_length_eq_dist hT hadj ha q hq_path hq_len
  have hp_out := walk_notMem_branchSet_of_length_eq_dist hT hadj hb p hp_path hp_len
  have hx_not : x ∉ q.support := fun hx => notMem_branchSet_center hadj (hq_in x hx)
  have ha_not : a ∉ p.support := fun ha' => hp_out a ha' ha
  have hp1 : (.cons hadj q : T.Walk x a).IsPath := SimpleGraph.Walk.IsPath.cons hq_path hx_not
  have hp2 : (p.concat hab.symm : T.Walk x a).IsPath := hp_path.concat ha_not hab.symm
  have heq : (SimpleGraph.Walk.cons hadj q : T.Walk x a) = p.concat hab.symm :=
    (hT.existsUnique_path x a).unique hp1 hp2
  cases p with
  | nil =>
    have hlen_eq : (SimpleGraph.Walk.cons hadj q).length =
        ((SimpleGraph.Walk.nil : T.Walk x x).concat hab.symm).length :=
      congrArg SimpleGraph.Walk.length heq
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_nil] at hlen_eq
    cases q with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen_eq
  | @cons _ w _ hxw p' =>
    have h1 : (SimpleGraph.Walk.cons hadj q).getVert 1 =
        ((SimpleGraph.Walk.cons hxw p').concat hab.symm).getVert 1 :=
      congrArg (fun g : T.Walk x a => g.getVert 1) heq
    have h1L : (SimpleGraph.Walk.cons hadj q).getVert 1 = u := by
      simp [SimpleGraph.Walk.getVert_zero]
    have h1R : ((SimpleGraph.Walk.cons hxw p').concat hab.symm).getVert 1 = w := by
      change (SimpleGraph.Walk.cons hxw (p'.concat hab.symm)).getVert 1 = w
      simp [SimpleGraph.Walk.getVert_zero]
    have huw : u = w := h1L.symm.trans (h1.trans h1R)
    have hw_mem : w ∈ (SimpleGraph.Walk.cons hxw p').support := by simp
    exact False.elim (hp_out w hw_mem (huw ▸ mem_branchSet_self hadj))

private theorem induce_branchSet_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x u : V} (hadj : T.Adj x u) : (T.induce (branchSet T x u)).IsTree := by
  have hconn : (T.induce (branchSet T x u)).Connected := by
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨u, mem_branchSet_self hadj⟩⟩ }
    suffices hroot : ∀ c : branchSet T x u,
        (T.induce (branchSet T x u)).Reachable ⟨u, mem_branchSet_self hadj⟩ c from
      (hroot a).symm.trans (hroot b)
    intro ⟨c, hc⟩
    obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist u c
    have hsub := walk_mem_branchSet_of_length_eq_dist hT hadj hc q hq_path hq_len
    exact ⟨q.induce (branchSet T x u) hsub⟩
  exact ⟨hconn, hT.isAcyclic.induce _⟩

private theorem induce_degree_le {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (S : Set V) [Fintype S]
    [DecidableRel (T.induce S).Adj] (w : S) :
    (T.induce S).degree w ≤ T.degree w.1 := by
  classical
  rw [← (T.induce S).card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun z => z.1) (fun z hz => by
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hz ⊢
    exact hz) (fun z₁ _ z₂ _ h => Subtype.ext h)

private theorem induce_branchSet_degree_root {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {x u : V} (hadj : T.Adj x u)
    [Fintype (branchSet T x u)]
    [DecidableRel (T.induce (branchSet T x u)).Adj] :
    (T.induce (branchSet T x u)).degree ⟨u, mem_branchSet_self hadj⟩ + 1 ≤ T.degree u := by
  classical
  rw [← (T.induce (branchSet T x u)).card_neighborFinset_eq_degree,
    ← T.card_neighborFinset_eq_degree]
  have hx_mem : x ∈ T.neighborFinset u := (T.mem_neighborFinset u x).mpr hadj.symm
  rw [← Finset.card_erase_add_one hx_mem]
  refine Nat.add_le_add_right ?_ 1
  refine Finset.card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_)
    (fun z₁ _ z₂ _ h => Subtype.ext h)
  rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hz
  refine ⟨fun hzx => notMem_branchSet_center hadj (by simpa [hzx] using z.2), hz⟩

open Classical in
private theorem tree_branch_surgery {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (hx₀ : ∃ v₀ : Fin n, 3 ≤ T.degree v₀) :
    ∃ T' : SimpleGraph (Fin n), ∃ _ : DecidableRel T'.Adj,
      T'.IsTree ∧
      (∑ v : Fin n, T'.degree v ^ 2) < (∑ v : Fin n, T.degree v ^ 2) ∧
      largestAdjacencyEigenvalue T' < largestAdjacencyEigenvalue T := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨v₀, _⟩ := hx₀
    exact v₀.pos
  let root : Fin n := ⟨0, hnpos⟩
  let bigSet := Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v
  have hbig_ne : bigSet.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hx₀
    exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image bigSet (fun v => T.dist root v) hbig_ne
  have hx3 : 3 ≤ T.degree x := (Finset.mem_filter.mp hx_mem).2
  have hdeg_gt : ∀ w : Fin n, T.dist root x < T.dist root w → T.degree w ≤ 2 := by
    intro w hw
    by_contra h3
    have hw_mem : w ∈ bigSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hle := hx_max w hw_mem
    omega
  have hparent_uniq : ∀ w₁ w₂ : Fin n,
      T.Adj x w₁ → T.dist root x = T.dist root w₁ + 1 →
      T.Adj x w₂ → T.dist root x = T.dist root w₂ + 1 → w₁ = w₂ := by
    intro w₁ w₂ h1 hd1 h2 hd2
    obtain ⟨p₁, hp1, hl1⟩ := hT.connected.exists_path_of_dist root w₁
    obtain ⟨p₂, hp2, hl2⟩ := hT.connected.exists_path_of_dist root w₂
    have hx_not1 : x ∉ p₁.support := by
      intro hx1
      obtain ⟨q₁, r₁, _, _, hsp⟩ := hp1.mem_support_iff_exists_append.mp hx1
      have hlen : p₁.length = q₁.length + r₁.length := by
        rw [hsp, SimpleGraph.Walk.length_append]
      have hd : T.dist root x ≤ q₁.length := T.dist_le q₁
      omega
    have hx_not2 : x ∉ p₂.support := by
      intro hx2
      obtain ⟨q₂, r₂, _, _, hsp⟩ := hp2.mem_support_iff_exists_append.mp hx2
      have hlen : p₂.length = q₂.length + r₂.length := by
        rw [hsp, SimpleGraph.Walk.length_append]
      have hd : T.dist root x ≤ q₂.length := T.dist_le q₂
      omega
    have heq : p₁.concat h1.symm = p₂.concat h2.symm :=
      (hT.existsUnique_path root x).unique (hp1.concat hx_not1 h1.symm)
        (hp2.concat hx_not2 h2.symm)
    have hr := congrArg (fun g : T.Walk root x => g.reverse.getVert 1) heq
    have hs1 : (p₁.concat h1.symm).reverse.getVert 1 = w₁ := by
      rw [SimpleGraph.Walk.reverse_concat]
      simp [SimpleGraph.Walk.getVert_zero]
    have hs2 : (p₂.concat h2.symm).reverse.getVert 1 = w₂ := by
      rw [SimpleGraph.Walk.reverse_concat]
      simp [SimpleGraph.Walk.getVert_zero]
    exact hs1.symm.trans (hr.trans hs2)
  let F := (T.neighborFinset x).filter fun w => T.dist root x = T.dist root w + 1
  let C := (T.neighborFinset x).filter fun w => T.dist root w = T.dist root x + 1
  have hF_le : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    exact hparent_uniq w₁ w₂ hw₁.1 hw₁.2 hw₂.1 hw₂.2
  have hCF_sub : T.neighborFinset x ⊆ C ∪ F := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    rcases hT.dist_eq_dist_add_one_of_adj root hw with h | h
    · exact Or.inr ⟨hw, h⟩
    · exact Or.inl ⟨hw, h⟩
  have hC_ge : 2 ≤ C.card := by
    have h1 := Finset.card_le_card hCF_sub
    have h2 := Finset.card_union_le C F
    rw [T.card_neighborFinset_eq_degree] at h1
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
  have hadj1 : T.Adj x u₁ := hu₁.1
  have hdist1 : T.dist root u₁ = T.dist root x + 1 := hu₁.2
  have hadj2 : T.Adj x u₂ := hu₂.1
  have hdist2 : T.dist root u₂ = T.dist root x + 1 := hu₂.2
  let B₁ := branchSet T x u₁
  let B₂ := branchSet T x u₂
  let Scompl : Set (Fin n) := (B₁ ∪ B₂)ᶜ
  have hu1_not_B2 : u₁ ∉ B₂ := by
    intro h
    change T.dist u₂ u₁ < T.dist x u₁ at h
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj1] at h
    have h0 : T.dist u₂ u₁ = 0 := by omega
    exact hu_ne ((hT.connected.dist_eq_zero_iff).mp h0).symm
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist u₁ w
    have hq_in := walk_mem_branchSet_of_length_eq_dist hT hadj1 hw1 q hq_path hq_len
    obtain ⟨b, hb_out, a, ha_in, hba, hb_sup, _⟩ :=
      exists_adj_mem_support_notMem_support B₂ᶜ q hu1_not_B2 (fun h => h hw2)
    have hax := branchSet_adj_outside hT hadj2 (by simpa using ha_in) hb_out hba.symm
    exact notMem_branchSet_center hadj1 (hax.2 ▸ hq_in b hb_sup)
  have hbranch_deg_of : ∀ {u : Fin n}, T.Adj x u → T.dist root u = T.dist root x + 1 →
      ∀ w ∈ branchSet T x u, T.degree w ≤ 2 := by
    intro u hadj hdist_u w hw
    apply hdeg_gt w
    have hroot_not : root ∉ branchSet T x u := by
      change ¬ (T.dist u root < T.dist x root)
      rw [T.dist_comm (u := u) (v := root), T.dist_comm (u := x) (v := root)]
      omega
    obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist root w
    obtain ⟨b, hb_out, a, ha_in, hba, hb_sup, _⟩ :=
      exists_adj_mem_support_notMem_support (branchSet T x u)ᶜ p hroot_not (fun h => h hw)
    have hbx := (branchSet_adj_outside hT hadj (by simpa using ha_in) hb_out hba.symm).2
    subst hbx
    obtain ⟨p₁, p₂, _, _, hsplit⟩ := hp_path.mem_support_iff_exists_append.mp hb_sup
    have hlen : p.length = p₁.length + p₂.length := by
      rw [hsplit, SimpleGraph.Walk.length_append]
    have hd1 : T.dist root b ≤ p₁.length := T.dist_le p₁
    have hne_bw : b ≠ w := fun h => hb_out (h ▸ hw)
    have hp2_pos : 1 ≤ p₂.length := by
      cases p₂ with
      | nil => exact absurd rfl hne_bw
      | cons _ _ => simp
    omega
  have hbranch_deg : ∀ i : Bool, ∀ w ∈ (if i then B₁ else B₂), T.degree w ≤ 2 := by
    intro i w hw
    cases i with
    | false => exact hbranch_deg_of hadj2 hdist2 w hw
    | true => exact hbranch_deg_of hadj1 hdist1 w hw
  have hx_S : x ∈ Scompl := fun h =>
    h.elim (notMem_branchSet_center hadj1) (notMem_branchSet_center hadj2)
  let H := T.induce Scompl
  let x₀ : Scompl := ⟨x, hx_S⟩
  have hH_tree : H.IsTree := by
    have hH_conn : H.Connected := by
      refine { preconnected := fun a b => ?_, nonempty := ⟨x₀⟩ }
      suffices hroot : ∀ v : Scompl, H.Reachable x₀ v from (hroot a).symm.trans (hroot b)
      intro ⟨v, hv⟩
      obtain ⟨p, hp_path, _⟩ := hT.connected.exists_path_of_dist x v
      have hp_in : ∀ z ∈ p.support, z ∈ Scompl := by
        intro z hz hz_not
        have hz_ne_x : z ≠ x := fun h => hx_S (h ▸ hz_not)
        obtain ⟨p₁, p₂, _, _, hsplit⟩ := hp_path.mem_support_iff_exists_append.mp hz
        have hx_in_drop : x ∈ p₁.support.dropLast := by
          cases p₁ with
          | nil => exact absurd rfl hz_ne_x
          | cons _ q =>
            simp [SimpleGraph.Walk.support_cons,
              List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)]
        have hx_in_p2 : x ∈ p₂.support := by
          rcases hz_not with hz1 | hz2
          · obtain ⟨a', ha', b', hb', hab', _, hb_sup⟩ :=
              exists_adj_mem_support_notMem_support B₁ p₂ hz1 (fun h => hv (Or.inl h))
            have hbx := (branchSet_adj_outside hT hadj1 ha' hb' hab').2
            exact hbx ▸ hb_sup
          · obtain ⟨a', ha', b', hb', hab', _, hb_sup⟩ :=
              exists_adj_mem_support_notMem_support B₂ p₂ hz2 (fun h => hv (Or.inr h))
            have hbx := (branchSet_adj_outside hT hadj2 ha' hb' hab').2
            exact hbx ▸ hb_sup
        have hsup : p.support = p₁.support.dropLast ++ p₂.support := by
          rw [hsplit, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
        have hnodup := hp_path.support_nodup
        rw [hsup, List.nodup_append] at hnodup
        exact hnodup.2.2 x hx_in_drop x hx_in_p2 rfl
      exact ⟨p.induce Scompl hp_in⟩
    exact ⟨hH_conn, hT.isAcyclic.induce _⟩
  have hH_deg : 1 ≤ H.degree x₀ := by
    rw [← H.card_neighborFinset_eq_degree]
    have hsub : ((T.neighborFinset x).erase u₁).erase u₂ ⊆
        Finset.image (fun z : Scompl => z.1) (H.neighborFinset x₀) := by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      have hw_not1 : w ∉ B₁ := fun h =>
        hw.2.1 (branchSet_adj_outside hT hadj1 h (notMem_branchSet_center hadj1) hw.2.2.symm).1
      have hw_not2 : w ∉ B₂ := fun h =>
        hw.1 (branchSet_adj_outside hT hadj2 h (notMem_branchSet_center hadj2) hw.2.2.symm).1
      have hw_S : w ∈ Scompl := fun h => h.elim hw_not1 hw_not2
      refine Finset.mem_image.mpr ⟨⟨w, hw_S⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw.2.2
    have hcard : 1 ≤ (((T.neighborFinset x).erase u₁).erase u₂).card := by
      have hu₁_mem : u₁ ∈ T.neighborFinset x := (T.mem_neighborFinset _ _).mpr hadj1
      have hu₂_mem : u₂ ∈ (T.neighborFinset x).erase u₁ :=
        Finset.mem_erase.mpr ⟨hu_ne.symm, (T.mem_neighborFinset _ _).mpr hadj2⟩
      rw [Finset.card_erase_of_mem hu₂_mem, Finset.card_erase_of_mem hu₁_mem,
        T.card_neighborFinset_eq_degree]
      omega
    exact hcard.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hT1 := induce_branchSet_isTree hT hadj1
  have hT2 := induce_branchSet_isTree hT hadj2
  obtain ⟨e₁, he₁0⟩ := isTree_iso_pathGraph_of_degree_le_two_at_root (T.induce B₁) hT1
    (fun w => (induce_degree_le T B₁ w).trans (hbranch_deg true w.1 w.2))
    ⟨u₁, mem_branchSet_self hadj1⟩
    (by have h1 :
          (T.induce B₁).degree ⟨u₁, mem_branchSet_self hadj1⟩ + 1 ≤ T.degree u₁ := by
          convert induce_branchSet_degree_root T hadj1
        have h2 : T.degree u₁ ≤ 2 := hbranch_deg true u₁ (mem_branchSet_self hadj1)
        omega)
  obtain ⟨e₂, he₂0⟩ := isTree_iso_pathGraph_of_degree_le_two_at_root (T.induce B₂) hT2
    (fun w => (induce_degree_le T B₂ w).trans (hbranch_deg false w.1 w.2))
    ⟨u₂, mem_branchSet_self hadj2⟩
    (by have h1 :
          (T.induce B₂).degree ⟨u₂, mem_branchSet_self hadj2⟩ + 1 ≤ T.degree u₂ := by
          convert induce_branchSet_degree_root T hadj2
        have h2 : T.degree u₂ ≤ 2 := hbranch_deg false u₂ (mem_branchSet_self hadj2)
        omega)
  let p₁ := Fintype.card B₁
  let p₂ := Fintype.card B₂
  have hp1_pos : 0 < p₁ := Fintype.card_pos_iff.mpr ⟨⟨u₁, mem_branchSet_self hadj1⟩⟩
  have hp2_pos : 0 < p₂ := Fintype.card_pos_iff.mpr ⟨⟨u₂, mem_branchSet_self hadj2⟩⟩
  let N := p₁ + 1 + p₂
  let uMid : Fin N := ⟨p₁, by omega⟩
  let toVert : GlueVert x₀ N → Fin n
    | .inl a => a.1.1
    | .inr i =>
      if hi : i.val < p₁ then (e₁ ⟨p₁ - 1 - i.val, by omega⟩).1
      else if hi2 : i.val = p₁ then x
      else (e₂ ⟨i.val - (p₁ + 1), by omega⟩).1
  have htoVert_lt : ∀ (i : Fin N) (hi : i.val < p₁),
      toVert (.inr i) = (e₁ ⟨p₁ - 1 - i.val, by omega⟩).1 := fun i hi => by
    dsimp only [toVert]; split_ifs; rfl
  have htoVert_mid : ∀ (i : Fin N), i.val = p₁ → toVert (.inr i) = x := fun i hi => by
    have hnot : ¬ i.val < p₁ := by omega
    dsimp only [toVert]; split_ifs; rfl
  have htoVert_gt : ∀ (i : Fin N) (hi1 : ¬ i.val < p₁) (hi2 : i.val ≠ p₁),
      toVert (.inr i) = (e₂ ⟨i.val - (p₁ + 1), by omega⟩).1 := fun i hi1 hi2 => by
    dsimp only [toVert]; split_ifs; rfl
  have htoVert_S : ∀ a : { v : Scompl // v ≠ x₀ },
      toVert (.inl a) ∈ Scompl ∧ toVert (.inl a) ≠ x :=
    fun a => ⟨a.1.2, fun h => a.2 (Subtype.ext h)⟩
  have htoVert_B1 : ∀ i : Fin N, (hi : i.val < p₁) → toVert (.inr i) ∈ B₁ := by
    intro i hi
    rw [htoVert_lt i hi]
    exact (e₁ ⟨p₁ - 1 - i.val, by omega⟩).2
  have htoVert_B2 :
      ∀ i : Fin N, ¬ i.val < p₁ → i.val ≠ p₁ → toVert (.inr i) ∈ B₂ := by
    intro i hi hi2
    rw [htoVert_gt i hi hi2]
    exact (e₂ ⟨i.val - (p₁ + 1), by omega⟩).2
  have hinj : Function.Injective toVert := by
    intro v₁ v₂ heq
    cases v₁ with
    | inl a₁ =>
      cases v₂ with
      | inl a₂ => exact congrArg Sum.inl (Subtype.ext (Subtype.ext heq))
      | inr i₂ =>
        exfalso
        have ⟨ha1_S, ha1_ne⟩ := htoVert_S a₁
        by_cases h1 : i₂.val < p₁
        · exact ha1_S (Or.inl (heq ▸ htoVert_B1 i₂ h1))
        · by_cases h2 : i₂.val = p₁
          · rw [htoVert_mid i₂ h2] at heq; exact ha1_ne heq
          · exact ha1_S (Or.inr (heq ▸ htoVert_B2 i₂ h1 h2))
    | inr i₁ =>
      cases v₂ with
      | inl a₂ =>
        exfalso
        have ⟨ha2_S, ha2_ne⟩ := htoVert_S a₂
        by_cases h1 : i₁.val < p₁
        · exact ha2_S (Or.inl (heq.symm ▸ htoVert_B1 i₁ h1))
        · by_cases h2 : i₁.val = p₁
          · rw [htoVert_mid i₁ h2] at heq; exact ha2_ne heq.symm
          · exact ha2_S (Or.inr (heq.symm ▸ htoVert_B2 i₁ h1 h2))
      | inr i₂ =>
        congr 1
        by_cases h1a : i₁.val < p₁ <;> by_cases h1b : i₂.val < p₁
        · rw [htoVert_lt i₁ h1a, htoVert_lt i₂ h1b] at heq
          have he := e₁.injective (Subtype.ext heq)
          have hv := congrArg Fin.val he
          dsimp only at hv
          exact Fin.ext (by omega)
        · exfalso
          by_cases h2b : i₂.val = p₁
          · rw [htoVert_mid i₂ h2b] at heq
            have hmem := htoVert_B1 i₁ h1a
            rw [heq] at hmem
            exact notMem_branchSet_center hadj1 hmem
          · exact Set.disjoint_left.mp hdisj
              (htoVert_B1 i₁ h1a) (heq ▸ htoVert_B2 i₂ h1b h2b)
        · exfalso
          by_cases h2a : i₁.val = p₁
          · rw [htoVert_mid i₁ h2a] at heq
            have hmem := htoVert_B1 i₂ h1b
            rw [← heq] at hmem
            exact notMem_branchSet_center hadj1 hmem
          · exact Set.disjoint_left.mp hdisj
              (heq ▸ htoVert_B1 i₂ h1b) (htoVert_B2 i₁ h1a h2a)
        · by_cases h2a : i₁.val = p₁ <;> by_cases h2b : i₂.val = p₁
          · exact Fin.ext (by omega)
          · exfalso
            rw [htoVert_mid i₁ h2a] at heq
            have hmem := htoVert_B2 i₂ h1b h2b
            rw [← heq] at hmem
            exact notMem_branchSet_center hadj2 hmem
          · exfalso
            rw [htoVert_mid i₂ h2b] at heq
            have hmem := htoVert_B2 i₁ h1a h2a
            rw [heq] at hmem
            exact notMem_branchSet_center hadj2 hmem
          · rw [htoVert_gt i₁ h1a h2a, htoVert_gt i₂ h1b h2b] at heq
            have he := e₂.injective (Subtype.ext heq)
            have hv := congrArg Fin.val he
            dsimp only at hv
            exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (GlueVert x₀ N) = Fintype.card (Fin n) := by
    have hsum_compl : Fintype.card { v : Scompl // v ≠ x₀ } + 1 = Fintype.card Scompl := by
      have h := Fintype.card_congr (Equiv.sumCompl fun v : Scompl => v = x₀)
      have hne : Fintype.card { v : Scompl // v ≠ x₀ } =
          Fintype.card { v : Scompl // ¬ v = x₀ } := rfl
      rw [Fintype.card_sum, Fintype.card_unique, add_comm, ← hne] at h
      omega
    have hunion : Fintype.card ↑(B₁ ∪ B₂ : Set (Fin n)) = p₁ + p₂ := by
      rw [← Fintype.card_sum]
      refine (Fintype.card_congr ?_).symm
      exact
        { toFun := fun
            | .inl ⟨w, hw⟩ => ⟨w, Or.inl hw⟩
            | .inr ⟨w, hw⟩ => ⟨w, Or.inr hw⟩
          invFun := fun ⟨w, hw⟩ =>
            if h : w ∈ B₁ then .inl ⟨w, h⟩ else .inr ⟨w, hw.resolve_left h⟩
          left_inv := fun
            | .inl ⟨w, hw⟩ => by simp [hw]
            | .inr ⟨w, hw⟩ => by simp [Set.disjoint_right.mp hdisj hw]
          right_inv := fun ⟨w, hw⟩ => by
            dsimp only
            split_ifs <;> rfl }
    have hfin := Fintype.card_congr (Equiv.sumCompl fun v : Fin n => v ∈ B₁ ∪ B₂)
    have hbu : Fintype.card ↑(B₁ ∪ B₂ : Set (Fin n)) =
        Fintype.card { v : Fin n // v ∈ B₁ ∪ B₂ } := rfl
    have hsc : Fintype.card Scompl = Fintype.card { v : Fin n // ¬ v ∈ B₁ ∪ B₂ } := rfl
    rw [Fintype.card_sum, ← hbu, ← hsc] at hfin
    rw [Fintype.card_sum, Fintype.card_fin]
    dsimp only [N]
    omega
  let ψ : GlueVert x₀ N ≃ Fin n :=
    Equiv.ofBijective toVert ((Fintype.bijective_iff_injective_and_card toVert).mpr
      ⟨hinj, hcard_eq⟩)
  have hψ_mid : ψ (.inr uMid) = x := htoVert_mid uMid rfl
  have hiso_inr_inl : ∀ (i : Fin N) (a : { v : Scompl // v ≠ x₀ }),
      (glueGraph H x₀ N uMid).Adj (.inl a) (.inr i) ↔ T.Adj (ψ (.inl a)) (ψ (.inr i)) := by
    intro i a
    change (T.Adj a.1.1 x ∧ i = uMid) ↔ T.Adj a.1.1 (toVert (.inr i))
    have ⟨ha_S, ha_ne⟩ := htoVert_S a
    by_cases h1 : i.val < p₁
    · have hi_ne : i ≠ uMid := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [uMid] at hv
        omega
      have hB1 : toVert (.inr i) ∈ B₁ := htoVert_B1 i h1
      constructor
      · intro h; exact absurd h.2 hi_ne
      · intro hadj
        have hax := branchSet_adj_outside hT hadj1 hB1 (fun h => ha_S (Or.inl h)) hadj.symm
        exact absurd hax.2 ha_ne
    · by_cases h2 : i.val = p₁
      · have hi_eq : i = uMid := Fin.ext h2
        subst hi_eq
        rw [show toVert (.inr uMid) = x from hψ_mid]
        simp
      · have hi_ne : i ≠ uMid := fun h => h2 (congrArg Fin.val h)
        have hB2 : toVert (.inr i) ∈ B₂ := htoVert_B2 i h1 h2
        constructor
        · intro h; exact absurd h.2 hi_ne
        · intro hadj
          have hax := branchSet_adj_outside hT hadj2 hB2 (fun h => ha_S (Or.inr h)) hadj.symm
          exact absurd hax.2 ha_ne
  have hiso_u : ∀ v₁ v₂ : GlueVert x₀ N,
      (glueGraph H x₀ N uMid).Adj v₁ v₂ ↔ T.Adj (ψ v₁) (ψ v₂) := by
    intro v₁ v₂
    cases v₁ with
    | inl a₁ =>
      cases v₂ with
      | inl a₂ => rfl
      | inr i₂ => exact hiso_inr_inl i₂ a₁
    | inr i₁ =>
      cases v₂ with
      | inl a₂ =>
        rw [(glueGraph H x₀ N uMid).adj_comm, T.adj_comm]
        exact hiso_inr_inl i₁ a₂
      | inr i₂ =>
        wlog hij : i₁.val ≤ i₂.val generalizing i₁ i₂
        · rw [(glueGraph H x₀ N uMid).adj_comm, T.adj_comm]
          exact this i₂ i₁ (by omega)
        change (SimpleGraph.pathGraph N).Adj i₁ i₂ ↔
          T.Adj (toVert (.inr i₁)) (toVert (.inr i₂))
        rw [SimpleGraph.pathGraph_adj]
        by_cases h1a : i₁.val < p₁ <;> by_cases h1b : i₂.val < p₁
        · rw [htoVert_lt i₁ h1a, htoVert_lt i₂ h1b]
          have hT1_adj : T.Adj (e₁ ⟨p₁ - 1 - i₁.val, by omega⟩).1
              (e₁ ⟨p₁ - 1 - i₂.val, by omega⟩).1 ↔
              (SimpleGraph.pathGraph p₁).Adj ⟨p₁ - 1 - i₁.val, by omega⟩
                ⟨p₁ - 1 - i₂.val, by omega⟩ := by
            change (T.induce B₁).Adj (e₁ _) (e₁ _) ↔ _
            exact e₁.map_rel_iff
          rw [hT1_adj, SimpleGraph.pathGraph_adj]
          dsimp only
          omega
        · by_cases h2b : i₂.val = p₁
          · rw [htoVert_mid i₂ h2b]
            constructor
            · intro h
              rw [htoVert_lt i₁ h1a]
              have hi1_eq : i₁.val = p₁ - 1 := by omega
              have hidx : (⟨p₁ - 1 - i₁.val, by omega⟩ : Fin p₁) = ⟨0, hp1_pos⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx, he₁0]
              exact hadj1.symm
            · intro hadj
              have hax := branchSet_adj_outside hT hadj1 (htoVert_B1 i₁ h1a)
                (notMem_branchSet_center hadj1) hadj
              rw [htoVert_lt i₁ h1a] at hax
              have hu1_eq : e₁ ⟨p₁ - 1 - i₁.val, by omega⟩ = e₁ ⟨0, hp1_pos⟩ :=
                Subtype.ext (hax.1.trans (congrArg Subtype.val he₁0).symm)
              have hv := congrArg Fin.val (e₁.injective hu1_eq)
              dsimp only at hv
              omega
          · constructor
            · intro h; omega
            · intro hadj
              have hax := branchSet_adj_outside hT hadj1 (htoVert_B1 i₁ h1a)
                (Set.disjoint_right.mp hdisj (htoVert_B2 i₂ h1b h2b)) hadj
              have hmem := htoVert_B2 i₂ h1b h2b
              rw [hax.2] at hmem
              exact absurd hmem (notMem_branchSet_center hadj2)
        · omega
        · by_cases h2a : i₁.val = p₁ <;> by_cases h2b : i₂.val = p₁
          · rw [htoVert_mid i₁ h2a, htoVert_mid i₂ h2b]
            simp only [SimpleGraph.irrefl]
            exact ⟨fun h => by omega, False.elim⟩
          · rw [htoVert_mid i₁ h2a]
            constructor
            · intro h
              rw [htoVert_gt i₂ h1b h2b]
              have hi2_eq : i₂.val = p₁ + 1 := by omega
              have hidx : (⟨i₂.val - (p₁ + 1), by omega⟩ : Fin p₂) = ⟨0, hp2_pos⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx, he₂0]
              exact hadj2
            · intro hadj
              have hax := branchSet_adj_outside hT hadj2 (htoVert_B2 i₂ h1b h2b)
                (notMem_branchSet_center hadj2) hadj.symm
              rw [htoVert_gt i₂ h1b h2b] at hax
              have hu2_eq : e₂ ⟨i₂.val - (p₁ + 1), by omega⟩ = e₂ ⟨0, hp2_pos⟩ :=
                Subtype.ext (hax.1.trans (congrArg Subtype.val he₂0).symm)
              have hv := congrArg Fin.val (e₂.injective hu2_eq)
              dsimp only at hv
              omega
          · omega
          · rw [htoVert_gt i₁ h1a h2a, htoVert_gt i₂ h1b h2b]
            have hT2_adj : T.Adj (e₂ ⟨i₁.val - (p₁ + 1), by omega⟩).1
                (e₂ ⟨i₂.val - (p₁ + 1), by omega⟩).1 ↔
                (SimpleGraph.pathGraph p₂).Adj ⟨i₁.val - (p₁ + 1), by omega⟩
                  ⟨i₂.val - (p₁ + 1), by omega⟩ := by
              change (T.induce B₂).Adj (e₂ _) (e₂ _) ↔ _
              exact e₂.map_rel_iff
            rw [hT2_adj, SimpleGraph.pathGraph_adj]
            dsimp only
            omega
  have : NeZero N := ⟨by omega⟩
  let isoU : glueGraph H x₀ N uMid ≃g T :=
    { toEquiv := ψ
      map_rel_iff' := fun {v₁ v₂} => (hiso_u v₁ v₂).symm }
  let T' := (glueGraph H x₀ N 0).map ψ
  let iso0 : glueGraph H x₀ N 0 ≃g T' := SimpleGraph.Iso.map ψ (glueGraph H x₀ N 0)
  have hT'_tree : T'.IsTree := iso0.isTree_iff.mp (glueGraph_isTree H hH_tree x₀ N 0)
  have hdeg_sq : ∑ v : Fin n, T'.degree v ^ 2 < ∑ v : Fin n, T.degree v ^ 2 := by
    have h1 : ∑ v : GlueVert x₀ N, (glueGraph H x₀ N 0).degree v ^ 2 =
        ∑ v : Fin n, T'.degree v ^ 2 := by
      refine Fintype.sum_equiv ψ _ _ fun v => ?_
      have hv : T'.degree (ψ v) = (glueGraph H x₀ N 0).degree v := iso0.degree_eq v
      rw [hv]
    have h2 : ∑ v : GlueVert x₀ N, (glueGraph H x₀ N uMid).degree v ^ 2 =
        ∑ v : Fin n, T.degree v ^ 2 := by
      refine Fintype.sum_equiv ψ _ _ fun v => ?_
      have hv : T.degree (ψ v) = (glueGraph H x₀ N uMid).degree v := isoU.degree_eq v
      rw [hv]
    rw [← h1, ← h2]
    exact glueGraph_sum_degree_sq_lt H x₀ hH_deg N uMid hp1_pos (by dsimp only [uMid, N]; omega)
  have hlam_lt : largestAdjacencyEigenvalue T' < largestAdjacencyEigenvalue T := by
    rw [← largestAdjacencyEigenvalue_congr iso0, ← largestAdjacencyEigenvalue_congr isoU]
    exact glueGraph_largestAdjacencyEigenvalue_lt H hH_tree x₀ hH_deg N uMid hp1_pos
      (by dsimp only [uMid, N]; omega)
  exact ⟨T', inferInstance, hT'_tree, hdeg_sq, hlam_lt⟩

end TreeSurgery

section MainTheorem

private theorem largestAdjacencyEigenvalue_pathGraph_le_and_lt {n : ℕ} (hn : 1 ≤ n) :
    ∀ (M : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      (∑ v : Fin n, T.degree v ^ 2) ≤ M → T.IsTree →
        2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ largestAdjacencyEigenvalue T ∧
        (4 ≤ n → ¬ Nonempty (T ≃g SimpleGraph.pathGraph n) →
          2 * Real.cos (Real.pi / ((n : ℝ) + 1)) < largestAdjacencyEigenvalue T) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro T _ hM hT
    by_cases hdeg : ∀ v : Fin n, T.degree v ≤ 2
    · obtain ⟨e⟩ := isTree_iso_pathGraph_of_degree_le_two T hT hdeg
      have heq : largestAdjacencyEigenvalue T =
          2 * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
        rw [largestAdjacencyEigenvalue_congr e]
        exact SimpleGraph.largestAdjacencyEigenvalue_pathGraph n hn
      exact ⟨le_of_eq heq.symm, fun _ hnot => False.elim (hnot ⟨e⟩)⟩
    · push Not at hdeg
      obtain ⟨T', _, hT'_tree, hdeg_sq, hlam_lt⟩ := tree_branch_surgery T hT hdeg
      obtain ⟨hle, _⟩ := ih (∑ v : Fin n, T'.degree v ^ 2) (by omega) T' (le_refl _) hT'_tree
      have hlt : 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) < largestAdjacencyEigenvalue T :=
        lt_of_le_of_lt hle hlam_lt
      exact ⟨le_of_lt hlt, fun _ _ => hlt⟩

private theorem isTree_le_three_iso {n : ℕ} (T : SimpleGraph (Fin n))
    (hT : T.IsTree) (hn : n ≤ 3) :
    Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
      ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c) := by
  have hnpos : 0 < n := by
    obtain ⟨v⟩ := hT.nonempty
    exact v.pos
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · refine ⟨⟨{ toEquiv := Equiv.refl (Fin 1)
               map_rel_iff' := fun {a b} => by
                 have hab : a = b := Subsingleton.elim a b
                 subst hab; simp }⟩,
      0, ⟨{ toEquiv := Equiv.refl (Fin 1)
            map_rel_iff' := fun {a b} => by
              have hab : a = b := Subsingleton.elim a b
              subst hab; simp }⟩⟩
  · have hadj_ne : ∀ a b : Fin 2, T.Adj a b ↔ a ≠ b := by
      intro a b
      refine ⟨fun h => T.ne_of_adj h, fun hne => ?_⟩
      obtain ⟨p, hp_path, _⟩ := hT.connected.exists_path_of_dist a b
      have hlt : p.length < 2 := by simpa using hp_path.length_lt
      have hne0 : p.length ≠ 0 := by
        intro h0
        cases p with
        | nil => exact hne rfl
        | cons _ _ => simp at h0
      have hlen1 : p.length = 1 := by omega
      cases p with
      | nil => simp at hlen1
      | @cons _ w _ hadj q =>
        cases q with
        | nil => exact hadj
        | cons _ _ => simp at hlen1
    have hP : ∀ a b : Fin 2, (SimpleGraph.pathGraph 2).Adj a b ↔ a ≠ b := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    have hS : ∀ a b : Fin 2, (SimpleGraph.starGraph (0 : Fin 2)).Adj a b ↔ a ≠ b := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    refine ⟨⟨{
        toEquiv := Equiv.refl (Fin 2)
        map_rel_iff' := fun {a b} => by rw [hadj_ne, hP]; exact Iff.rfl }⟩,
      0, ⟨{
        toEquiv := Equiv.refl (Fin 2)
        map_rel_iff' := fun {a b} => by rw [hadj_ne, hS]; exact Iff.rfl }⟩⟩
  · classical
    have hdeg2 : ∀ v : Fin 3, T.degree v ≤ 2 := fun v =>
      Nat.lt_succ_iff.mp (by simpa using T.degree_lt_card_verts v)
    refine ⟨isTree_iso_pathGraph_of_degree_le_two T hT hdeg2, ?_⟩
    have hsum : T.degree 0 + T.degree 1 + T.degree 2 = 4 := by
      have hs := T.sum_degrees_eq_twice_card_edges
      have he := hT.card_edgeFinset
      simp only [Fintype.card_fin] at he
      rw [Fin.sum_univ_three] at hs
      omega
    have h0 := hdeg2 0; have h1 := hdeg2 1; have h2 := hdeg2 2
    have hc_exists : ∃ c : Fin 3, T.degree c = 2 := by
      by_cases c0 : T.degree 0 = 2
      · exact ⟨0, c0⟩
      · by_cases c1 : T.degree 1 = 2
        · exact ⟨1, c1⟩
        · exact ⟨2, by omega⟩
    obtain ⟨c, hc⟩ := hc_exists
    have hnbr : T.neighborFinset c = Finset.univ.erase c := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨(T.ne_of_adj hw).symm, Finset.mem_univ w⟩
      · rw [T.card_neighborFinset_eq_degree, hc, Finset.card_erase_of_mem (Finset.mem_univ c),
          Finset.card_fin]
    have hc_adj : ∀ x : Fin 3, x ≠ c → T.Adj c x := fun x hx =>
      (T.mem_neighborFinset c x).mp (hnbr ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
    have hno_edge : ∀ x y : Fin 3, x ≠ c → y ≠ c → ¬ T.Adj x y := by
      intro x y hx hy hxy
      have hne_xy : x ≠ y := T.ne_of_adj hxy
      have hx2 : 2 ≤ T.degree x := by
        rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair (fun h : c = y => hy h.symm)]
        exact Finset.card_le_card fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact (hc_adj x hx).symm
          · exact hxy
      have hy2 : 2 ≤ T.degree y := by
        rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair (fun h : c = x => hx h.symm)]
        exact Finset.card_le_card fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact (hc_adj y hy).symm
          · exact hxy.symm
      have hsum6 : 6 ≤ T.degree 0 + T.degree 1 + T.degree 2 := by
        fin_cases c <;> fin_cases x <;> fin_cases y <;> simp_all <;> omega
      omega
    refine ⟨c, ⟨{
      toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := fun {a b} => by
        simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · exact hc_adj b hne.symm
          · exact (hc_adj a hne).symm
        · intro hab
          refine ⟨T.ne_of_adj hab, ?_⟩
          by_cases ha : a = c
          · exact Or.inl ha
          · by_cases hb : b = c
            · exact Or.inr hb
            · exact False.elim (hno_edge a b ha hb hab) }⟩⟩

private theorem lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree_fin (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ largestAdjacencyEigenvalue T ∧
      largestAdjacencyEigenvalue T ≤ Real.sqrt ((n : ℝ) - 1) ∧
      (4 ≤ n → (largestAdjacencyEigenvalue T = 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (4 ≤ n → (largestAdjacencyEigenvalue T = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (n ≤ 3 → Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        largestAdjacencyEigenvalue T = 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ∧
        largestAdjacencyEigenvalue T = Real.sqrt ((n : ℝ) - 1)) := by
  have hnpos : 1 ≤ n := by
    obtain ⟨v⟩ := hT.nonempty
    exact v.pos
  have ⟨hP_le, hP_lt⟩ := largestAdjacencyEigenvalue_pathGraph_le_and_lt hnpos
    (∑ v : Fin n, T.degree v ^ 2) T (le_refl _) hT
  have hupper : largestAdjacencyEigenvalue T ≤ Real.sqrt ((n : ℝ) - 1) ∧
      (4 ≤ n → (largestAdjacencyEigenvalue T = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) := by
    rcases Nat.eq_or_lt_of_le hnpos with rfl | hn2
    · have ebot : T ≃g (⊥ : SimpleGraph (Fin 1)) :=
        { toEquiv := Equiv.refl (Fin 1)
          map_rel_iff' := fun {a b} => by
            have := Subsingleton.elim a b
            subst this
            simp }
      have hlam0 : largestAdjacencyEigenvalue T = 0 := by
        rw [largestAdjacencyEigenvalue_congr ebot]
        have h0 :=
          ((⊥ : SimpleGraph (Fin 1)).isHermitian_adjMatrix ℝ).eigenvalues_eq_zero_iff.mpr
            SimpleGraph.adjMatrix_bot
        unfold largestAdjacencyEigenvalue
        rw [h0]
        simp
      rw [hlam0]
      refine ⟨by norm_num, fun h4 => by omega⟩
    · obtain ⟨hle, hiff⟩ := isTree_upper_bound_and_star_iff T hT hn2
      exact ⟨hle, fun _ => hiff⟩
  refine ⟨hP_le, hupper.1, ?_, hupper.2, ?_⟩
  · intro hn4
    refine ⟨fun heq => ?_, fun ⟨e⟩ => ?_⟩
    · by_contra hnot
      exact absurd heq (ne_of_gt (hP_lt hn4 hnot))
    · rw [largestAdjacencyEigenvalue_congr e]
      exact SimpleGraph.largestAdjacencyEigenvalue_pathGraph n hnpos
  · intro hn3
    obtain ⟨⟨eP⟩, c, ⟨eS⟩⟩ := isTree_le_three_iso T hT hn3
    refine ⟨⟨eP⟩, ⟨c, ⟨eS⟩⟩, ?_, ?_⟩
    · rw [largestAdjacencyEigenvalue_congr eP]
      exact SimpleGraph.largestAdjacencyEigenvalue_pathGraph n hnpos
    · rw [largestAdjacencyEigenvalue_congr eS]
      exact largestAdjacencyEigenvalue_starGraph_fin n c

/-- **Lovász–Pelikán spectral radius extremal theorem for trees.** Let $T$ be a tree on a
finite vertex type $V$ of cardinality $n = |V|$ ($n \ge 1$), and $\lambda_1(T)$ the largest
eigenvalue of its adjacency matrix. Then

$$2 \cos\frac{\pi}{n + 1} \le \lambda_1(T) \le \sqrt{n - 1}.$$

For $n \ge 4$, equality on the left holds if and only if $T$ is isomorphic to the path $P_n$,
and equality on the right if and only if $T$ is isomorphic to a star $K_{1,n-1}$. For $n \le 3$,
$T$ is isomorphic both to $P_n$ and to a star $K_{1,n-1}$, and both bounds are equalities.

Source: S. K. Simić and D. V. Tošić, *The index of trees with specified maximum degree*, MATCH
Communications in Mathematical and in Computer Chemistry 54 (2005) 351–362 (Section 1, p. 352),
which states that among the trees of a fixed order those with the largest and the smallest
largest adjacency eigenvalue are the stars and the paths, crediting L. Lovász and J. Pelikán
(1973); A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the
authors' version of 1 February 2011 (Section 1.4.4, p. 9, and Section 1.4.2, p. 8), for the
values $2 \cos(\pi/(n + 1))$ at the path and $\sqrt{n - 1}$ at the star. The sources do not
state the case $n \le 3$. -/
public theorem SimpleGraph.lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ≤ T.largestAdjacencyEigenvalue ∧
      T.largestAdjacencyEigenvalue ≤ Real.sqrt ((Fintype.card V : ℝ) - 1) ∧
      (4 ≤ Fintype.card V →
        (T.largestAdjacencyEigenvalue = 2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ↔
          Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)))) ∧
      (4 ≤ Fintype.card V →
        (T.largestAdjacencyEigenvalue = Real.sqrt ((Fintype.card V : ℝ) - 1) ↔
          ∃ c : V, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (Fintype.card V ≤ 3 → Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) ∧
        (∃ c : V, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        T.largestAdjacencyEigenvalue = 2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ∧
        T.largestAdjacencyEigenvalue = Real.sqrt ((Fintype.card V : ℝ) - 1)) := by
  let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e0.symm
  let iso : T ≃g T' :=
    { toEquiv := e0
      map_rel_iff' := by
        intro a b
        simp [T'] }
  have hT' : T'.IsTree := iso.isTree_iff.mp hT
  have hlam : T.largestAdjacencyEigenvalue = T'.largestAdjacencyEigenvalue :=
    largestAdjacencyEigenvalue_congr iso
  have hfin := lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree_fin (Fintype.card V) T' hT'
  have starIso : ∀ c' : Fin (Fintype.card V),
      SimpleGraph.starGraph c' ≃g SimpleGraph.starGraph (e0.symm c') := fun c' =>
    { toEquiv := e0.symm
      map_rel_iff' := by
        intro a b
        simp [SimpleGraph.starGraph_adj] }
  have pathIso : Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) ↔
      Nonempty (T' ≃g SimpleGraph.pathGraph (Fintype.card V)) :=
    ⟨fun ⟨e⟩ => ⟨iso.symm.trans e⟩, fun ⟨e⟩ => ⟨iso.trans e⟩⟩
  have starExists : (∃ c : V, Nonempty (T ≃g SimpleGraph.starGraph c)) ↔
      (∃ c' : Fin (Fintype.card V), Nonempty (T' ≃g SimpleGraph.starGraph c')) := by
    constructor
    · rintro ⟨c, ⟨e⟩⟩
      refine ⟨e0 c, ⟨iso.symm.trans (e.trans ?_)⟩⟩
      exact
        { toEquiv := e0
          map_rel_iff' := by
            intro a b
            simp [SimpleGraph.starGraph_adj] }
    · rintro ⟨c', ⟨e⟩⟩
      exact ⟨e0.symm c', ⟨iso.trans (e.trans (starIso c'))⟩⟩
  rw [hlam]
  refine ⟨hfin.1, hfin.2.1, ?_, ?_, ?_⟩
  · intro h4
    rw [pathIso]
    exact hfin.2.2.1 h4
  · intro h4
    rw [starExists]
    exact hfin.2.2.2.1 h4
  · intro h3
    obtain ⟨hp, hs, hl, hr⟩ := hfin.2.2.2.2 h3
    exact ⟨pathIso.mpr hp, starExists.mpr hs, hl, hr⟩

end MainTheorem

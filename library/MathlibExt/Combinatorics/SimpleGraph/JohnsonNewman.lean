/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Johnson–Newman generalized cospectrality

The complement contributes a rank-one perturbation in the direction of the all-ones vector.
Its characteristic polynomial recovers the squared mass of that vector in each distinct
eigenspace, not the components in individual eigenvectors of a repeated eigenvalue.
-/
namespace SimpleGraph.JohnsonNewman
open Matrix Finset Polynomial
open scoped Matrix BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Mat (V : Type*) := Matrix V V ℝ

private def outer (x : V → ℝ) := vecMulVec x x

private def comp (A : Mat V) (x : V → ℝ) := outer x - 1 - A

private def conj (Q A : Mat V) := Q * A * Qᵀ

private def ortho (Q : Mat V) := Qᵀ * Q = 1

private lemma right_inv {Q : Mat V} (h : ortho Q) : Q * Qᵀ = 1 := mul_eq_one_comm.mp h

private lemma ortho_trans {Q : Mat V} (h : ortho Q) : ortho Qᵀ := by simpa [ortho] using right_inv h

private lemma ortho_mul {Q R : Mat V} (h : ortho Q) (g : ortho R) : ortho (Q * R) := by
  change (Q * R)ᵀ * (Q * R) = 1
  rw [transpose_mul, ← Matrix.mul_assoc _ Q R, Matrix.mul_assoc Rᵀ Qᵀ Q, (show Qᵀ * Q = 1 from
    h), Matrix.mul_one]
  exact g

omit [DecidableEq V] in
private lemma conj_mul (Q R A : Mat V) : conj (Q * R) A = conj Q (conj R A) := by
  simp [conj, transpose_mul, Matrix.mul_assoc]

private lemma cp_conj {Q : Mat V} (h : ortho Q) (A : Mat V) : (conj Q A).charpoly = A.charpoly := by
  rw [conj, charpoly_mul_comm, ← Matrix.mul_assoc, (show Qᵀ * Q = 1 from h), Matrix.one_mul]

omit [DecidableEq V] in
private lemma outer_conj (Q : Mat V) (x : V → ℝ) : conj Q (outer x) = outer (Q *ᵥ x) := by
  rw [conj, outer, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]; rfl

private lemma comp_conj {Q : Mat V} (h : ortho Q) (A : Mat V) (x : V → ℝ) : conj Q
    (comp A x) = comp (conj Q A) (Q *ᵥ x) := by
  simp only [conj, comp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, right_inv h]
  rw [← outer_conj]; rfl

private lemma mu_inv {Q : Mat V} (h : ortho Q) (x : V → ℝ) : Q *ᵥ (Qᵀ *ᵥ x) = x := by
  rw [mulVec_mulVec, right_inv h, one_mulVec]

private lemma charpoly_aux (d u : V → ℝ) (t : ℝ) (ok : ∀ i, t ≠ d i) :
    (comp (diagonal d) u).charpoly.eval (-t - 1) = (-1 : ℝ) ^ Fintype.card V * (∏ i, (t - d i)) *
      (1 + ∑ i, u i ^ 2/(t - d i)) := by
  let f (i : V) := t - d i; let v (i : V) := u i/f i; let L := diagonal f
  have mul : L *ᵥ v = u := by
    ext i; simp [L, mulVec, dotProduct, diagonal, v, f]; field_simp [sub_ne_zero.mpr (ok i)]
  have fact : L + outer u = L * (1 + vecMulVec v u) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mul]; rfl
  have det : (1 + vecMulVec v u).det = 1 + ∑ i, u i ^ 2/(t - d i) := by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
    unfold dotProduct; congr 1; apply sum_congr rfl; intro i _; dsimp [v, f]; ring
  have shape : Matrix.scalar V (-t - 1) - comp (diagonal d) u= -(L + outer u) := by
    ext i j; by_cases e : i = j
    · subst j; simp [comp, L, f, scalar_apply, outer]; ring
    · simp [comp, L, f, scalar_apply, outer, diagonal_apply_ne _ e, one_apply_ne e]
  rw [eval_charpoly, shape, det_neg, fact, det_mul, det, det_diagonal]; ring

omit [DecidableEq V] in
private lemma clear_poles (d w : V → ℝ) (zero : ∀ t : ℝ, (∀ i, t ≠ d i) →
    (∑ i, w i/(t - d i)) = 0) (a : ℝ) : (∑ i ∈ univ.filter (fun i => d i = a), w i) = 0 := by
  classical
  let S := univ.image d
  let M (i : V) := ∏ b ∈ S.erase (d i), (X - C b : ℝ[X]); let P := ∑ i, C (w i) * M i
  have di (i : V) : d i ∈ S := mem_image_of_mem _ (mem_univ _)
  have value (x : ℝ) : P.eval x = ∑ i, w i * ∏ b ∈ S.erase (d i), (x - b) := by
    simp [P, M, eval_finsetSum, eval_prod]
  -- Clear only the distinct denominators, not one copy per eigenvector.
  have poly : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq; apply S.finite_toSet.infinite_compl.mono; intro t out
    have ok (i : V) : t ≠ d i := fun e => out (e ▸ di i)
    have factor (i : V) : w i * (∏ b ∈ S.erase (d i), (t - b)) =
      (w i/(t - d i)) * (∏ b ∈ S, (t - b)) := by
      rw [← mul_prod_erase S (fun b => t - b) (di i)]; field_simp [sub_ne_zero.mpr (ok i)]
    change P.eval t = (0 : ℝ[X]).eval t
    rw [value]; simp_rw [factor]; rw [← sum_mul, zero t ok, zero_mul, eval_zero]
  have atA := value a; rw [poly, eval_zero] at atA
  by_cases mem : a ∈ S
  · let K := ∏ b ∈ S.erase a, (a - b)
    have kn : K ≠ 0 := prod_ne_zero_iff.mpr (fun b m => sub_ne_zero.mpr (Ne.symm
      (mem_erase.mp m).1))
    have fct (i : V) : w i * (∏ b ∈ S.erase (d i), (a - b)) = if d i = a then w i * K else 0 := by
      by_cases e : d i = a; · simp [e, K]
      have z : a ∈ S.erase (d i) := mem_erase.mpr ⟨Ne.symm e, mem⟩
      rw [prod_eq_zero z (by simp), mul_zero, ite_eq_right e]
    simp_rw [fct] at atA
    rw [← sum_filter, ← sum_mul] at atA; exact (mul_eq_zero.mp atA.symm).resolve_right kn
  · have no (i : V) : d i ≠ a := fun e => mem (e ▸ di i); simp [no]

private noncomputable def mass (d u : V → ℝ) (a : ℝ) := ∑ i ∈ univ.filter (fun i => d i = a),
    (u i) ^ 2

private lemma mass_from_comp {d u v : V → ℝ} (eq : (comp (diagonal d) u).charpoly = (comp
    (diagonal d) v).charpoly) (a : ℝ) : mass d u a = mass d v a := by
  have h := clear_poles d (fun i => u i ^ 2 - v i ^ 2) (fun t ok => by
    have ev := congrArg (fun p : ℝ[X] => p.eval (-t - 1)) eq
    simp only [charpoly_aux d _ t ok] at ev
    have nz : (-1 : ℝ) ^ Fintype.card V * (∏ i, (t - d i)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr
        (ok i)))
    have e := mul_left_cancel₀ nz ev; simp_rw [sub_div]; rw [sum_sub_distrib]; linarith) a
  simpa [mass, sum_sub_distrib, sub_eq_zero] using h

-- Reflect in the hyperplane perpendicular to the difference of the two marked vectors
-- separately on each eigenspace. A zero difference gives the identity on that space.

private lemma align (d u v : V → ℝ) (same : ∀ a, mass d u a = mass d v a) :
    ∃ H : Mat V, ortho H ∧ H * diagonal d = diagonal d * H ∧ H *ᵥ u = v := by
  classical
  let F (a : ℝ) := univ.filter (fun i => d i = a); let w (i : V) := u i - v i
  let E (a : ℝ) := ∑ i ∈ F a, w i ^ 2; let c (a : ℝ) := 2/E a
  let N : Mat V := Matrix.of (fun i j => if d j = d i then c (d i) * w i * w j else 0)
  have Nsym : Nᵀ = N := by
    ext i j; by_cases e : d j = d i <;> simp [N, e, Ne.symm, mul_comm, mul_left_comm]
  have cE (a : ℝ) : c a ^ 2 * E a = 2 * c a := by by_cases e : E a = 0 <;> simp [c, e]; field_simp
  -- N is twice the orthogonal projection onto the differences, block by block.
  have Nsquare : N * N = (2 : ℝ) • N := by
    ext i j; change (∑ k, N i k * N k j) = 2 * N i j; by_cases linked : d j = d i
    · let L := c (d i) ^ 2 * w i * w j
      have term (k : V) : N i k * N k j = if d k = d i then L * w k ^ 2 else 0 := by
        by_cases e : d k = d i <;> simp [N, L, linked, e]; ring
      simp_rw [term]
      rw [← sum_filter, ← mul_sum]
      change L * E (d i) = _
      simp only [N, of_apply, linked, ite_true, L]; linear_combination w i * w j * cE (d i)
    · have term (k : V) : N i k * N k j = 0 := by by_cases e : d k = d i <;> simp [N, e, linked]
      simp_rw [term]; simp [N, linked]
  have dot (a : ℝ) : 2 * (∑ i ∈ F a, w i * u i) = E a := by
    have diff := same a; change (∑ i ∈ F a, u i ^ 2) = (∑ i ∈ F a, v i ^ 2) at diff
    have term (i : V) : 2 * (w i * u i) = w i ^ 2 + (u i ^ 2 - v i ^ 2) := by dsimp [w]; ring
    rw [mul_sum]; simp_rw [term]; rw [sum_add_distrib, sum_sub_distrib, diff, sub_self, add_zero]
  have zero (i : V) (e : E (d i) = 0) : w i = 0 := by
    have all := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ F (d i)) => sq_nonneg (w j))).mp e
    have sq := all i (by simp [F]); nlinarith
  have image : N *ᵥ u = w := by
    funext i; change (∑ j, N i j * u j) = w i
    have term (j : V) : N i j * u j = if d j = d i then (c (d i) * w i) * (w j * u j) else 0 := by
      by_cases e : d j = d i <;> simp [N, e]; ring
    simp_rw [term]
    rw [← sum_filter, ← mul_sum]; change (c (d i) * w i) * (∑ j ∈ F (d i), w j * u j) = _
    by_cases e : E (d i) = 0
    · simp [zero i e]
    · dsimp [c]; field_simp [e]; linear_combination w i * dot (d i)
  let H : Mat V := 1 - N
  have ort : ortho H := by
    change (1 - N)ᵀ * (1 - N) = 1
    rw [transpose_sub, transpose_one, Nsym, Matrix.sub_mul, Matrix.mul_sub N, Matrix.one_mul,
      Matrix.mul_one, Nsquare]
    module
  refine ⟨H, ort, ?_, ?_⟩
  · ext i j; rw [mul_diagonal, diagonal_mul]; by_cases e : d j = d i
    · rw [e, mul_comm]
    · have ne : i ≠ j := fun h => e (congrArg d h.symm); simp [H, N, one_apply_ne ne, e]
  · change (1 - N) *ᵥ u = v; rw [sub_mulVec, one_mulVec, image]; funext i; simp [w]

/-- **Squared projection on an eigenspace.** In an orthonormal eigenbasis of a real
symmetric matrix, sum the squares of the marked vector's coordinates over all basis
vectors belonging to the specified eigenvalue. For the all-ones vector, dividing by
the number of vertices gives the squared main angle on a nonempty graph.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [§2, Lemma 1, p.
3](https://arxiv.org/pdf/2408.02488v1#page=3). -/
public noncomputable def spectralMass {A : Matrix V V ℝ} (h : A.IsHermitian) (u : V → ℝ) (a :
    ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => h.eigenvalues i =
      a), ((h.eigenvectorUnitary.valᵀ *ᵥ u) i) ^ 2

private lemma natural_frame {A : Mat V} (h : A.IsHermitian) :
    ortho h.eigenvectorUnitary.val ∧ A = conj h.eigenvectorUnitary.val (diagonal h.eigenvalues) :=
      by
  have inv := Matrix.UnitaryGroup.star_mul_self h.eigenvectorUnitary
  have tr : star h.eigenvectorUnitary.val = h.eigenvectorUnitary.valᵀ := by
    ext i j; rfl
  refine ⟨by change h.eigenvectorUnitary.valᵀ * h.eigenvectorUnitary.val = 1; rwa [← tr], ?_⟩
  have eq := h.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at eq; exact eq

private lemma frame_comp {A : Mat V} (h : A.IsHermitian) (u : V → ℝ) :
    (comp A u).charpoly = (comp (diagonal h.eigenvalues)
      (h.eigenvectorUnitary.valᵀ *ᵥ u)).charpoly := by
  obtain ⟨o, e⟩ := natural_frame h; let Q := h.eigenvectorUnitary.val
  have cut := comp_conj o (diagonal h.eigenvalues) (Qᵀ *ᵥ u)
  rw [← e, mu_inv o u] at cut; rw [← cut, cp_conj o]

private lemma frame_align {A B : Mat V} (h : A.IsHermitian) (g : B.IsHermitian) (u v : V → ℝ)
    (eq : A.charpoly = B.charpoly) (m : ∀ a, spectralMass h u a = spectralMass g v a) :
    ∃ Q : Mat V, ortho Q ∧ conj Q A = B ∧ Q *ᵥ u = v := by
  let P := h.eigenvectorUnitary.val; let R := g.eigenvectorUnitary.val
  obtain ⟨p, hp⟩ := natural_frame h
  obtain ⟨r, hr⟩ := natural_frame g; have d := (h.eigenvalues_eq_eigenvalues_iff g).mpr eq
  obtain ⟨H, o, comm, send⟩ := align h.eigenvalues (Pᵀ *ᵥ u) (Rᵀ *ᵥ v) (fun a =>
    by simpa only [mass, spectralMass, d, P, R] using m a)
  refine ⟨R * H * Pᵀ, ortho_mul (ortho_mul r o) (ortho_trans p), ?_, ?_⟩
  · have kill : conj Pᵀ A = diagonal h.eigenvalues := by
      apply (congrArg (conj Pᵀ) hp).trans
      change (Pᵀ * (P * diagonal h.eigenvalues * Pᵀ)) * (Pᵀ)ᵀ = _
      rw [transpose_transpose, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, (show Pᵀ * P = 1 from
        p), Matrix.one_mul, Matrix.mul_assoc, (show Pᵀ * P = 1 from p), Matrix.mul_one]
    have keep : conj H (diagonal h.eigenvalues) = diagonal h.eigenvalues := by
      rw [conj, comm, Matrix.mul_assoc, right_inv o, Matrix.mul_one]
    rw [conj_mul, kill, conj_mul, keep, d]; exact hr.symm
  · rw [← mulVec_mulVec, ← mulVec_mulVec, send, mu_inv r]

private lemma recover {A B : Mat V} (h : A.IsHermitian) (g : B.IsHermitian) {u v : V → ℝ} (eq :
    A.charpoly = B.charpoly) (ce : (comp A u).charpoly =
      (comp B v).charpoly) (a : ℝ) : spectralMass h u a = spectralMass g v a := by
  rw [frame_comp h u, frame_comp g v] at ce
  have d := (h.eigenvalues_eq_eigenvalues_iff g).mpr eq; rw [d] at ce
  change mass h.eigenvalues _ a = mass g.eigenvalues _ a; rw [d]; exact mass_from_comp ce a

/-- **Pointed symmetric matrix criterion.** Two real symmetric matrices with marked real
vectors are simultaneously related by an orthogonal change of coordinates if and only if
the original matrices and their marked complements have the same respective characteristic
polynomials. The marked complement is `uuᵀ−I−A`, allowing an arbitrary vector `u`.

Source: C. R. Johnson and M. Newman, *A note on cospectral graphs*, J. Combin. Theory Ser. B 28
(1980), 96–103 (not read; unverified); Wang, Wen and Guo, *A characterization of generalized
cospectrality of rooted graphs with applications in graph reconstruction*, arXiv:2408.02488v1
(2024), [Thm. 2, p. 2 and §2, Lemma 1, p. 3](https://arxiv.org/pdf/2408.02488v1#page=3); one-vector
matrix extension proved here. -/
public theorem pointed_iff {A B : Matrix V V ℝ} (h : A.IsHermitian) (g : B.IsHermitian) (u v :
    V → ℝ) :
    (A.charpoly = B.charpoly ∧ (vecMulVec u u - 1 - A).charpoly =
      (vecMulVec v v - 1 - B).charpoly) ↔ ∃ Q : Matrix V V ℝ, Qᵀ * Q = 1 ∧ Q *ᵥ v = u ∧
        Qᵀ * A * Q = B := by
  constructor
  · rintro ⟨eq, ce⟩; obtain ⟨R, o, con, vec⟩ := frame_align h g u v eq (recover h g eq ce)
    refine ⟨Rᵀ, ortho_trans o, ?_, by rw [transpose_transpose]; exact con⟩
    rw [← vec, mulVec_mulVec, (show Rᵀ * R = 1 from o), one_mulVec]
  · rintro ⟨Q, o, vec, con⟩; have r : ortho Qᵀ := ortho_trans o; have c : conj Qᵀ A = B := by
      simpa [conj] using con
    have send : Qᵀ *ᵥ u = v := by rw [← vec, mulVec_mulVec, o, one_mulVec]
    have cr := comp_conj r A u
    rw [c, send] at cr
    exact ⟨(cp_conj r A).symm.trans (congrArg charpoly c), (cp_conj r (comp A u)).symm.trans
      (congrArg charpoly cr)⟩

/-- **Generalized cospectral graphs.** Both the adjacency matrices and the adjacency
matrices of the graph complements must have equal real characteristic polynomials, so
all eigenvalue multiplicities are included. Ordinary cospectrality alone is insufficient.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [Thm. 2 and preceding definition,
p. 2](https://arxiv.org/pdf/2408.02488v1#page=2). -/
@[expose] public def GeneralizedCospectral {W : Type*} [Fintype W] [DecidableEq W] (G :
    SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
      (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly ∧ (Gᶜ.adjMatrix ℝ).charpoly =
        (Hᶜ.adjMatrix ℝ).charpoly

omit [Fintype V] in
private lemma complement_form (G : SimpleGraph V) [DecidableRel G.Adj] : Gᶜ.adjMatrix ℝ = comp
    (G.adjMatrix ℝ) (fun _ => 1) := by
  ext i j; by_cases e : i = j
  · subst j; simp [comp, outer, vecMulVec_apply, adjMatrix_apply]
  · by_cases edge : G.Adj i j <;> simp [comp, outer, vecMulVec_apply, adjMatrix_apply, compl_adj,
      e, one_apply_ne e, edge]

omit [Fintype V] [DecidableEq V] in
private lemma adjHerm (G : SimpleGraph V) [DecidableRel G.Adj] : (G.adjMatrix ℝ).IsHermitian :=
    G.isSymm_adjMatrix

/-- **Johnson–Newman theorem.** Two finite simple graphs are generalized cospectral if and
only if a real orthogonal matrix with every row sum one conjugates the adjacency matrices.
The vertex labels may be identified arbitrarily; `Q` need not be a permutation, and this
does not assert that the graphs are isomorphic or that `Q` is rational.

Source: C. R. Johnson and M. Newman, *A note on cospectral graphs*, J. Combin. Theory Ser. B 28
(1980), 96–103 (not read; unverified); Wang, Wen and Guo, *A characterization of generalized
cospectrality of rooted graphs with applications in graph reconstruction*, arXiv:2408.02488v1
(2024), [Theorem 2, p. 2](https://arxiv.org/pdf/2408.02488v1#page=2). -/
public theorem generalized_iff_regular (G H :
    SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    GeneralizedCospectral G H ↔ ∃ Q : Matrix V V ℝ, Qᵀ * Q = 1 ∧ Q *ᵥ (fun _ => 1) =
      (fun _ => 1) ∧ Qᵀ * G.adjMatrix ℝ * Q = H.adjMatrix ℝ := by
  unfold GeneralizedCospectral
  rw [complement_form G, complement_form H]; exact pointed_iff (adjHerm G) (adjHerm H) _ _

/-- **Main-angle characterization.** For ordinarily cospectral graphs, generalized
cospectrality is equivalent to equality, eigenvalue by eigenvalue, of the squared masses
of the all-ones vector. A repeated eigenvalue contributes one whole eigenspace, and a
non-main eigenspace has mass zero.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [§2, Lemma 1(ii), p. 3; spectral
decomposition, pp. 3–4](https://arxiv.org/pdf/2408.02488v1#page=3). -/
public theorem generalized_iff_masses (G H :
    SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (same : (G.adjMatrix ℝ).charpoly =
      (H.adjMatrix ℝ).charpoly) :
    GeneralizedCospectral G H ↔ ∀ a : ℝ, spectralMass (G.isSymm_adjMatrix :
      (G.adjMatrix ℝ).IsHermitian) (fun _ => 1) a = spectralMass (H.isSymm_adjMatrix :
        (H.adjMatrix ℝ).IsHermitian) (fun _ => 1) a := by
  constructor
  · rintro ⟨eq, ce⟩
    rw [complement_form G, complement_form H] at ce; exact recover (adjHerm G) (adjHerm H) eq ce
  · intro m
    obtain ⟨Q, o, con, vec⟩ := frame_align (adjHerm G) (adjHerm H) _ _ same m
    apply (generalized_iff_regular G H).mpr
    refine ⟨Qᵀ, ortho_trans o, ?_, by rw [transpose_transpose]; exact con⟩
    have z := congrArg (fun x => Qᵀ *ᵥ x) vec
    simpa only [mulVec_mulVec, (show Qᵀ * Q = 1 from o), one_mulVec] using z.symm

private lemma shift_iff (A B : Mat V) : (-1 - A).charpoly =
    (-1 - B).charpoly ↔ A.charpoly = B.charpoly := by
  have imp (M N : Mat V) (eq : M.charpoly = N.charpoly) : (-1 - M).charpoly = (-1 - N).charpoly :=
    by
    apply Polynomial.funext
    intro x
    have e := congrArg (fun p : ℝ[X] => p.eval (-x - 1)) eq; simp only [eval_charpoly] at e ⊢
    have flip (D : Mat V) : scalar V x - (-1 - D)= -(scalar V (-x - 1) - D) := by
      ext i j; by_cases a : i = j <;> simp [scalar_apply, a]; ring
    rw [flip, flip, det_neg, det_neg, e]
  exact ⟨fun e => by simpa only [sub_sub_cancel] using imp (-1 - A) (-1 - B) e, imp A B⟩

/-- **Equivalence with the all-ones rank-one pencil.** Generalized cospectrality is
equivalent to cospectrality after adding `tJ` for every real scalar `t`, where `J` is
the all-ones matrix. The reverse implication uses only the two parameters `0` and `−1`.

Source: C. R. Johnson and M. Newman, *A note on cospectral graphs*, J. Combin. Theory Ser. B 28
(1980), 96–103 (not read; unverified); Wang, Wen and Guo, *A characterization of generalized
cospectrality of rooted graphs with applications in graph reconstruction*, arXiv:2408.02488v1
(2024), [Thm. 2, p. 2 and Lemma 1(ii), p. 3](https://arxiv.org/pdf/2408.02488v1#page=2); pencil form
deduced from the regular conjugacy. -/
public theorem generalized_iff_pencil (G H :
    SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    GeneralizedCospectral G H ↔ ∀ t : ℝ, (G.adjMatrix ℝ + t • vecMulVec (fun _ : V => (1:ℝ))
      (fun _ : V => 1)).charpoly = (H.adjMatrix ℝ + t • vecMulVec (fun _ : V => (1:ℝ))
        (fun _ : V => 1)).charpoly := by
  let e : V → ℝ := fun _ => 1; let J := outer e; constructor
  · intro m t
    obtain ⟨Q, o, fix, con⟩ := (generalized_iff_regular G H).mp m; have r := ortho_trans (Q := Q) o
    have tr : Qᵀ *ᵥ e = e := by
      calc
        Qᵀ *ᵥ e = Qᵀ *ᵥ (Q *ᵥ e) := congrArg _ fix.symm
        _ = e := by rw [mulVec_mulVec, o, one_mulVec]
    have c : conj Qᵀ (G.adjMatrix ℝ) = H.adjMatrix ℝ := by simpa [conj] using con
    have j : conj Qᵀ J = J := by rw [outer_conj, tr]
    have z : conj Qᵀ (G.adjMatrix ℝ + t • J) = H.adjMatrix ℝ + t • J := by
      rw [conj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg₂ (·+·) c (congrArg (t • ·) j)
    exact (cp_conj r _).symm.trans (congrArg charpoly z)
  · intro all
    refine ⟨by simpa using all 0, ?_⟩
    rw [complement_form, complement_form]
    have e := (shift_iff _ _).mpr (all (-1)); convert e using 2 <;> unfold comp outer <;> module

private lemma pow_conj {Q : Mat V} (o : ortho Q) (A : Mat V) (k : ℕ) : (conj Q A) ^ k = conj Q
    (A ^ k) := by
  induction k with
  | zero =>
    simp [conj, right_inv o]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    change Q * A ^ k * Qᵀ * (Q * A * Qᵀ) = _
    simp only [conj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, (show Qᵀ * Q = 1 from o), Matrix.one_mul]

omit [DecidableEq V] in
private lemma dot_conj (Q A : Mat V) (x : V → ℝ) : x ⬝ᵥ (conj Q A *ᵥ x) = (Qᵀ *ᵥ x) ⬝ᵥ (A *ᵥ
    (Qᵀ *ᵥ x)) := by
  simp only [conj, ← mulVec_mulVec]; rw [dotProduct_mulVec x Q, ← mulVec_transpose]

private lemma power_sum {A : Mat V} (h : A.IsHermitian) (x : V → ℝ) (k : ℕ) :
    x ⬝ᵥ ((A ^ k) *ᵥ x) = ∑ i, ((h.eigenvectorUnitary.valᵀ *ᵥ x) i) ^ 2 *
      (h.eigenvalues i) ^ k := by
  obtain ⟨o, frame⟩ := natural_frame h
  apply (congrArg (fun M : Mat V => x ⬝ᵥ ((M ^ k) *ᵥ x)) frame).trans
  rw [pow_conj o, dot_conj, diagonal_pow]
  unfold dotProduct; apply sum_congr rfl; intro i _; rw [mulVec_diagonal, Pi.pow_apply]; ring

omit [DecidableEq V] in
private lemma finite_moments (d w : V → ℝ) (h : ∀ k : ℕ, k < (univ.image d).card → (∑ i, w i *
    (d i) ^ k) = 0) (a : ℝ) : (∑ i ∈ univ.filter (fun i => d i = a), w i) = 0 := by
  classical
  let S := univ.image d; have di (i : V) : d i ∈ S := mem_image_of_mem _ (mem_univ _)
  -- Each additional factor consumes one power moment.
  have van (L : Finset ℝ) (k : ℕ) (bound : k + L.card < S.card) : (∑ i, w i * (d i) ^ k * ∏ b ∈ L,
    (d i - b)) = 0 := by
    induction L using Finset.induction_on generalizing k with
    | empty => simpa using h k (by simpa using bound)
    | @insert x L fresh ih =>
      rw [card_insert_of_notMem fresh] at bound
      have term (i : V) : w i * (d i) ^ k * (∏ b ∈ insert x L, (d i - b)) =
        w i * (d i) ^ (k + 1) * (∏ b ∈ L, (d i - b)) - x * (w i * (d i) ^ k * (∏ b ∈ L,
          (d i - b))) := by
        rw [prod_insert fresh, pow_succ]; ring
      simp_rw [term]; rw [sum_sub_distrib, ← mul_sum, ih (k + 1) (by omega), ih k (by omega)]; ring
  by_cases mem : a ∈ S
  · have z := van (S.erase a) 0 (by simpa using card_erase_lt_of_mem mem)
    simp only [pow_zero, mul_one] at z; let K := ∏ b ∈ S.erase a, (a - b)
    have kn : K ≠ 0 := prod_ne_zero_iff.mpr (fun b m => sub_ne_zero.mpr (Ne.symm
      (mem_erase.mp m).1))
    have term (i : V) : w i * (∏ b ∈ S.erase a, (d i - b)) = if d i = a then w i * K else 0 := by
      by_cases e : d i = a; · simp [K, e]
      have hit := mem_erase.mpr ⟨e, di i⟩
      rw [prod_eq_zero hit (sub_self (d i)), mul_zero, ite_eq_right e]
    simp_rw [term] at z
    rw [← sum_filter, ← sum_mul] at z; exact (mul_eq_zero.mp z).resolve_right kn
  · have no (i : V) : d i ≠ a := fun e => mem (e ▸ di i); simp [no]

/-- **Total number of directed walks of length `k` in a simple graph.** Add the entries of
the `k`th natural adjacency power, counting walks separately by their initial and terminal
vertices. Vertices and edges may repeat. At length zero there is one walk per vertex.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [§3, p. 7, adjacency powers
applied to the all-ones vector](https://arxiv.org/pdf/2408.02488v1#page=7); the total sums over the
starting vertex. -/
@[expose] public def walkTotal (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
    ∑ i, ∑ j, (G.adjMatrix ℕ ^ k) i j

/-- **Walk-total specification.** The matrix calculation counts actual Mathlib walks,
including the choice of both endpoints, not just closed walks as in the adjacency trace.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [§3, p.
7](https://arxiv.org/pdf/2408.02488v1#page=7), adjacency powers; exact walk interpretation via
Mathlib. -/
public theorem walkTotal_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    walkTotal G k = ∑ i, ∑ j, Fintype.card {p : G.Walk i j // p.length = k} := by
  simp only [walkTotal, adjMatrix_pow_apply_eq_card_walk]; rfl

private lemma as_moment (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : (walkTotal G k :
    ℝ) = (fun _ => (1:ℝ)) ⬝ᵥ ((G.adjMatrix ℝ ^ k) *ᵥ (fun _ => 1)) := by
  simp [walkTotal, dotProduct, mulVec, adjMatrix_pow_apply_eq_card_walk]

/-- **Generalized cospectrality preserves all walk totals.** A regular orthogonal
conjugacy carries every adjacency power to its counterpart and fixes the marking vector on
both sides. This counts all walks, not just the closed walks fixed by ordinary cospectrality.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [Thm. 2, p. 2 and the walk matrix,
§3, p. 7](https://arxiv.org/pdf/2408.02488v1#page=2); consequence for total counts. -/
public theorem walks_equal {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (m :
    GeneralizedCospectral G H) (k : ℕ) : walkTotal G k = walkTotal H k := by
  obtain ⟨Q, o, fix, con⟩ := (generalized_iff_regular G H).mp m
  have c : conj Qᵀ (G.adjMatrix ℝ) = H.adjMatrix ℝ := by simpa [conj] using con
  apply Nat.cast_injective (R := ℝ)
  rw [as_moment, as_moment, ← c, pow_conj (ortho_trans o), dot_conj, transpose_transpose, fix]

/-- **Finite walk-total test.** For ordinarily cospectral graphs with `r` distinct
adjacency eigenvalues it suffices to compare total walk counts of lengths `0` through
`r−1`. Multiplying by the factors for all other eigenvalues isolates one eigenspace's mass.
This does not assume a simple spectrum or full rank of a walk matrix.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [§2, Lemma 1 and spectral
decomposition, pp. 3–4](https://arxiv.org/pdf/2408.02488v1#page=3); finite moment criterion derived
here. -/
public theorem generalized_iff_finite_walks (G H :
    SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (same : (G.adjMatrix ℝ).charpoly =
      (H.adjMatrix ℝ).charpoly) :
    GeneralizedCospectral G H ↔ ∀ k : ℕ, k < (univ.image (Matrix.IsHermitian.eigenvalues (A :=
      G.adjMatrix ℝ) G.isSymm_adjMatrix)).card → walkTotal G k = walkTotal H k := by
  constructor
  · exact fun h k _ => walks_equal h k
  · intro w; apply (generalized_iff_masses G H same).mpr; intro a
    let h := adjHerm G; let g := adjHerm H; let d := h.eigenvalues; let e : V → ℝ := fun _ => 1
    let u := h.eigenvectorUnitary.valᵀ *ᵥ e
    let v := g.eigenvectorUnitary.valᵀ *ᵥ e
    have eq := (g.eigenvalues_eq_eigenvalues_iff h).mpr same.symm
    have z := finite_moments d (fun i => u i ^ 2 - v i ^ 2) (fun k hk => by
      have equal := congrArg (Nat.cast (R := ℝ)) (w k hk)
      rw [as_moment, as_moment, power_sum h, power_sum g, eq] at equal
      simp_rw [sub_mul]; rw [sum_sub_distrib]; exact sub_eq_zero.mpr equal) a
    change mass d u a = mass g.eigenvalues v a
    rw [eq]; simpa [mass, sum_sub_distrib, sub_eq_zero] using z

private def Witness {W : Type*} [Fintype W] [DecidableEq W] (A : Mat V) (B : Mat W) := ∃ Q :
    Matrix V W ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q *ᵥ (fun _ => 1) = (fun _ => 1) ∧ Qᵀ * A * Q = B

private lemma pull {W Z : Type*} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] {A :
    Mat V} {B : Mat W} (e : Z ≃ W) (w : Witness A B) : Witness A (B.submatrix e e) := by
  obtain ⟨Q, left, right, fix, con⟩ := w; let R := Q.submatrix id e
  have gram : Rᵀ * R = (Qᵀ * Q).submatrix e e := rfl
  have dual : R * Rᵀ = Q * Qᵀ := by
    change Q.submatrix id e * Qᵀ.submatrix e id = Q * Qᵀ
    exact (submatrix_mul_equiv Q Qᵀ id e id).trans (submatrix_id_id _)
  have mark : R *ᵥ (fun _ => 1) = Q *ᵥ (fun _ => 1) := submatrix_mulVec_equiv Q _ id e
  have cong : Rᵀ * A * R = (Qᵀ * A * Q).submatrix e e := rfl
  exact ⟨R, by rw [gram, left, submatrix_one_equiv], dual.trans right, mark.trans fix, cong.trans
    (congrArg (fun D => D.submatrix e e) con)⟩

private lemma rectangular_of_card {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (size : Fintype.card V =
      Fintype.card W) : GeneralizedCospectral G H ↔ Witness (G.adjMatrix ℝ) (H.adjMatrix ℝ) := by
  classical
  let e := Fintype.equivOfCardEq size; let K := H.comap e
  have base : (H.adjMatrix ℝ).submatrix e e = K.adjMatrix ℝ := by ext i j; simp [K, adjMatrix_apply]
  have cm : (Hᶜ.adjMatrix ℝ).submatrix e e = Kᶜ.adjMatrix ℝ := by
    ext i j; simp [K, adjMatrix_apply, compl_adj]
  have cp (B : Mat W) : (B.submatrix e e).charpoly = B.charpoly := charpoly_reindex e.symm B
  have gc : GeneralizedCospectral G H ↔ GeneralizedCospectral G K := by
    unfold GeneralizedCospectral; rw [← base, ← cm, cp, cp]
  rw [gc, generalized_iff_regular]; constructor
  · rintro ⟨Q, left, fix, con⟩
    have w : Witness (G.adjMatrix ℝ) (K.adjMatrix ℝ) := ⟨Q, left, mul_eq_one_comm.mp left, fix, con⟩
    have w' := pull e.symm w; rw [← base] at w'; simpa [submatrix_submatrix] using w'
  · intro w
    have w' := pull e w; rw [base] at w'; obtain ⟨Q, l, _, fix, con⟩ := w'; exact ⟨Q, l, fix, con⟩

/-- **Johnson–Newman without identifying the vertex types.** For graphs on two finite
label sets, generalized cospectrality is equivalent to a two-sided real orthogonal change
of coordinates carrying ones to ones and intertwining adjacency. Equal orders follow from
either side and are not a separate hypothesis.

Source: C. R. Johnson and M. Newman, *A note on cospectral graphs*, J. Combin. Theory Ser. B 28
(1980), 96–103 (not read; unverified); Wang, Wen and Guo, *A characterization of generalized
cospectrality of rooted graphs with applications in graph reconstruction*, arXiv:2408.02488v1
(2024), [Theorem 2, p. 2](https://arxiv.org/pdf/2408.02488v1#page=2), label-independent formulation.
-/
public theorem generalized_iff_two_sided {W : Type*} [Fintype W] [DecidableEq W] (G :
    SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    GeneralizedCospectral G H ↔ ∃ Q : Matrix V W ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q *ᵥ (fun _ => 1) =
      (fun _ => 1) ∧ Qᵀ * G.adjMatrix ℝ * Q = H.adjMatrix ℝ := by
  by_cases size : Fintype.card V = Fintype.card W
  · exact rectangular_of_card G H size
  · constructor
    · intro h
      exact (size (by simpa only [charpoly_natDegree_eq_dim] using congrArg natDegree h.1)).elim
    · rintro ⟨Q, l, r, _, _⟩
      have t := trace_mul_comm Q Qᵀ
      rw [l, r, trace_one, trace_one] at t; exact (size (by exact_mod_cast t)).elim

/-- **Complementary characteristic polynomial off the poles.** In an orthonormal
eigenbasis, evaluating at `−t−1` gives the spectral product times the rank-one correction.
The restriction on `t` matters: at an eigenvalue the divided expression itself must not be
used to evaluate the polynomial.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [Lemma 1(ii), p.
3](https://arxiv.org/pdf/2408.02488v1#page=3), with the spectral parameter changed to `−t−1`. -/
public theorem complement_charpoly_eval (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (h :
    (G.adjMatrix ℝ).IsHermitian) (off : ∀ i, t ≠ h.eigenvalues i) :
    (Gᶜ.adjMatrix ℝ).charpoly.eval (-t - 1) = (-1:ℝ) ^ Fintype.card V * (∏ i,
      (t - h.eigenvalues i)) * (1 + ∑ i, ((h.eigenvectorUnitary.valᵀ *ᵥ
        (fun _ => 1)) i) ^ 2/(t - h.eigenvalues i)) := by
  rw [complement_form, frame_comp h]; exact charpoly_aux _ _ t off

omit [Fintype V] [DecidableEq V] in
private lemma cast_adj (G : SimpleGraph V) [DecidableRel G.Adj] : (G.adjMatrix ℚ).map
    (Rat.castHom ℝ) = G.adjMatrix ℝ := by
  ext i j; by_cases e : G.Adj i j <;> simp [adjMatrix_apply, e]

/-- **Rational characteristic polynomials are enough to compare graphs.** The real
polynomials in generalized cospectrality are the images of the rational adjacency
characteristic polynomials, via an injective coefficient map. This does not say that an
orthogonal conjugating matrix has rational entries.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [definition of generalized
cospectrality, p. 2](https://arxiv.org/pdf/2408.02488v1#page=2); change of coefficient field for
adjacency matrices. -/
public theorem generalized_iff_rational_charpoly {W : Type*} [Fintype W] [DecidableEq W] (G :
    SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
      GeneralizedCospectral G H ↔
    (G.adjMatrix ℚ).charpoly = (H.adjMatrix ℚ).charpoly ∧ (Gᶜ.adjMatrix ℚ).charpoly =
      (Hᶜ.adjMatrix ℚ).charpoly := by
  unfold GeneralizedCospectral
  rw [← cast_adj G, ← cast_adj H, ← cast_adj Gᶜ, ← cast_adj Hᶜ]
  simp only [charpoly_map, Polynomial.map_injective (Rat.castHom ℝ)
    (Rat.castHom ℝ).injective |>.eq_iff]

/-- **A rational regular orthogonal witness suffices.** Exact matrix identities over the
rationals can be used to certify generalized cospectrality. Only this sufficient direction
is claimed over the rationals; Johnson–Newman's equivalence is over the reals.

Source: Wang, Wen and Guo, *A characterization of generalized cospectrality of rooted graphs with
applications in graph reconstruction*, arXiv:2408.02488v1 (2024), [Thm. 2, p.
2](https://arxiv.org/pdf/2408.02488v1#page=2); exact witness verification. -/
public theorem of_rational_regular (G H :
    SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (Q : Matrix V V ℚ) (o : Qᵀ * Q =
      1) (fix : Q *ᵥ (fun _ => 1) = (fun _ => 1)) (c : Qᵀ * G.adjMatrix ℚ * Q =
        H.adjMatrix ℚ) : GeneralizedCospectral G H := by
  apply (generalized_iff_rational_charpoly G H).mpr
  have right := mul_eq_one_comm.mp o
  have descent (A B : Matrix V V ℚ) (eq : Qᵀ * A * Q = B) : A.charpoly = B.charpoly := by
    rw [← eq, charpoly_mul_comm, ← Matrix.mul_assoc, right, Matrix.one_mul]
  refine ⟨descent _ _ c, descent _ _ ?_⟩
  have form (K : SimpleGraph V) [DecidableRel K.Adj] : Kᶜ.adjMatrix ℚ =
    vecMulVec (fun _ => 1) (fun _ => 1) - 1 - K.adjMatrix ℚ := by
    ext i j; by_cases e : i = j
    · subst j; simp [adjMatrix_apply, vecMulVec_apply]
    · by_cases ed : K.Adj i j <;> simp [adjMatrix_apply, compl_adj, vecMulVec_apply,
        one_apply_ne e, e, ed]
  let u : V → ℚ := fun _ => 1
  have fixed : Qᵀ *ᵥ u = u := by
    calc
      Qᵀ *ᵥ u = Qᵀ *ᵥ (Q *ᵥ u) := congrArg _ fix.symm
      _ = u := by rw [mulVec_mulVec, o, one_mulVec]
  have keep : Qᵀ * vecMulVec u u * Q = vecMulVec u u := by
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, fixed]
  rw [form, form, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
    o, c, keep]

end SimpleGraph.JohnsonNewman

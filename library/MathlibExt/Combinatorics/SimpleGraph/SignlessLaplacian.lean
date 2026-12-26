/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.FinCases

/-!
# Detecting bipartite components with the signless Laplacian

A vector killed by the unsigned incidence transpose changes sign across each edge. Its
absolute value is therefore constant on each component. A nonzero value gives a two-coloring;
conversely each bipartite component supplies one independent sign pattern.
-/

namespace SimpleGraph

open Matrix Finset Module

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Signless Laplacian of a finite simple graph.** The matrix $Q=D+A$ adds the adjacency matrix
to the diagonal matrix of vertex degrees, with entries in an additive monoid with one.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§1.1, p. 11](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=11), for $Q=D+A$.
The arbitrary-coefficient formulation is defined here. -/
@[expose] public def signlessLapMatrix (R : Type*) [AddMonoidWithOne R] : Matrix V V R :=
  G.degMatrix R + G.adjMatrix R

private lemma gram (R : Type*) [Semiring R] :
    G.incMatrix R * (G.incMatrix R)ᵀ = G.signlessLapMatrix R := by
  rw [incMatrix_mul_transpose]; ext i j
  by_cases h : i = j
  · subst j; simp [signlessLapMatrix, degMatrix]
  · simp [signlessLapMatrix, degMatrix, h]

private lemma incidence_action (x : V → ℝ) (a b : V) :
    ((G.incMatrix ℝ)ᵀ *ᵥ x) s(a,b) = if G.Adj a b then x a + x b else 0 := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, incMatrix_apply', mk'_mem_incidenceSet_iff,
    ite_mul, one_mul, zero_mul]
  by_cases h : G.Adj a b
  · simp only [h, true_and, ite_true]
    rw [← sum_filter]; have eq : univ.filter (fun i => i = a ∨ i = b) = {a,b} := by ext; simp
    rw [eq]; simp [h.ne]
  · simp [h]

/-- **Kernel of the signless Laplacian.** A real vector $x$ lies in the kernel of $Q(G)$
exactly when $x_u=-x_v$ for every edge $uv$.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[proof of Proposition 1.3.9, p. 17](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=17),
for the forward implication. The reverse follows from $Q=MM^{\mathsf T}$ for the unsigned
incidence matrix $M$ in [§1.1, p. 11](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=11). -/
public theorem signlessLapMatrix_mulVec_eq_zero_iff (x : V → ℝ) :
    (G.signlessLapMatrix ℝ) *ᵥ x = 0 ↔ ∀ ⦃a b⦄, G.Adj a b → x a = -x b := by
  change x ∈ (G.signlessLapMatrix ℝ).mulVecLin.ker ↔ _
  have eq := ker_mulVecLin_transpose_mul_self (G.incMatrix ℝ)ᵀ
  rw [transpose_transpose, gram] at eq
  rw [eq, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro zero a b h; have hv := congrFun zero s(a,b)
    simpa [incidence_action, h, add_eq_zero_iff_eq_neg] using hv
  · intro neg; funext e; induction e with | mk a b =>
      rw [incidence_action]; by_cases h : G.Adj a b
      · simp only [h, ite_true, Pi.zero_apply]; exact add_eq_zero_iff_eq_neg.mpr (neg h)
      · simp [h]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma abs_on_component (x : V → ℝ) (neg : ∀ ⦃a b⦄, G.Adj a b → x a = -x b)
    {a b : V} (conn : G.Reachable a b) : |x a| = |x b| := by
  obtain ⟨p⟩ := conn
  induction p with
  | nil => rfl
  | cons h _ ih => rw [neg h, abs_neg]; exact ih

private abbrev BC := {c : G.ConnectedComponent // c.toSimpleGraph.IsBipartite}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma bip_of_nonzero (x : V → ℝ) (neg : ∀ ⦃a b⦄, G.Adj a b → x a = -x b)
    {v : V} (nz : x v ≠ 0) : (G.connectedComponentMk v).toSimpleGraph.IsBipartite := by
  let C := G.connectedComponentMk v
  refine ⟨Coloring.mk (fun u : C => if 0 < x u then (1 : Fin 2) else 0) ?_⟩
  intro a b hab
  have edge : G.Adj a.val b.val := hab
  have pos := abs_pos.mpr nz
  have same := G.abs_on_component x neg (C.reachable_of_mem_supp (u := v) rfl a.2)
  have aval : x a ≠ 0 := abs_pos.mp (same ▸ pos)
  have ab := neg edge
  split_ifs <;> first | decide | exfalso; grind

private noncomputable def evalB : (G.signlessLapMatrix ℝ).mulVecLin.ker →ₗ[ℝ] (BC G → ℝ) where
  toFun x c := x.val c.val.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma eval_inj : Function.Injective (evalB G) := by
  apply (LinearMap.ker_eq_bot).mp; apply le_antisymm _ bot_le
  intro x hx; rw [Submodule.mem_bot]; apply Subtype.ext; funext v
  change x.val v = 0
  by_contra nz
  have neg := (G.signlessLapMatrix_mulVec_eq_zero_iff x.val).mp x.2
  let c := G.connectedComponentMk v
  have bip := G.bip_of_nonzero x.val neg nz
  have zero := congrFun (LinearMap.mem_ker.mp hx) (⟨c, bip⟩ : BC G)
  change x.val c.out = 0 at zero
  have eq := G.abs_on_component x.val neg (c.reachable_of_mem_supp (u := v) rfl c.out_eq)
  exact nz (abs_eq_zero.mp (eq.trans (by simp [zero])))

private def sign (z : Fin 2) : ℝ := if z = 0 then 1 else -1

private lemma opposite {i j : Fin 2} (hne : i ≠ j) : sign i = -sign j := by
  fin_cases i <;> fin_cases j <;> simp_all [sign]

private lemma sign_sq (i : Fin 2) : sign i * sign i = 1 := by unfold sign; split <;> norm_num

private def glue (f : (c : G.ConnectedComponent) → c → ℝ) (v : V) :=
  f (G.connectedComponentMk v) ⟨v, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma glue_apply (f : (c : G.ConnectedComponent) → c → ℝ) {c : G.ConnectedComponent}
    (v : c) : glue G f v = f c v := by
  obtain ⟨v, hv⟩ := v; change G.connectedComponentMk v = c at hv; subst c; rfl

private lemma eval_surj : Function.Surjective (evalB G) := by
  classical
  intro t
  let piece (c : G.ConnectedComponent) (v : c) := if h : c.toSimpleGraph.IsBipartite then
    t ⟨c, h⟩ * (sign (h.some v) * sign (h.some ⟨c.out, c.out_eq⟩)) else 0
  have neg {a b} (adj : G.Adj a b) : glue G piece a = - glue G piece b := by
    let c := G.connectedComponentMk a
    let u : c := ⟨a, rfl⟩
    let v : c := ⟨b, c.mem_supp_of_adj_mem_supp (u := a) rfl adj⟩
    rw [← show u.val = a from rfl, ← show v.val = b from rfl, glue_apply G piece u,
      glue_apply G piece v]
    dsimp only [piece]; split
    · rename_i h
      rw [opposite (h.some.valid (show c.toSimpleGraph.Adj u v from adj))]; ring
    · simp
  refine ⟨⟨glue G piece, (G.signlessLapMatrix_mulVec_eq_zero_iff _).mpr (fun {_ _} h => neg h)⟩, ?_⟩
  funext c; change glue G piece c.val.out = t c
  rw [glue_apply G piece (⟨_, c.val.out_eq⟩ : c.val)]
  simp [piece, c.property, sign_sq]

-- Evaluation at one root per bipartite component gives coordinates on the signless kernel.
-- To pass from nullity to root multiplicity, use real symmetric diagonalization.
private lemma hermitianQ : (G.signlessLapMatrix ℝ).IsHermitian :=
  (G.isHermitian_degMatrix ℝ).add (G.isHermitian_adjMatrix ℝ)

private lemma hermitian_mult (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    M.charpoly.rootMultiplicity 0 = finrank ℝ M.mulVecLin.ker := by
  let e := WithLp.linearEquiv 2 ℝ (V → ℝ)
  have hs := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).isFinitelySemisimple
  have ss : Module.End.IsSemisimple M.mulVecLin :=
    (e.isSemisimple_iff M.toEuclideanLin M.mulVecLin rfl).mp
      (Module.End.isFinitelySemisimple_iff_isSemisimple.mp hs)
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.finrank_maxGenEigenspace_eq,
    ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.eigenspace_zero]

/-- **Zero multiplicity of the signless Laplacian.** For a finite simple graph, the
multiplicity of zero in the real characteristic polynomial of $D+A$ equals the number of
bipartite connected components. In particular, each isolated vertex contributes one.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§1.3, Proposition 1.3.9, p. 17](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=17).
The isolated-vertex case follows because a one-vertex component is bipartite. -/
public theorem signlessLapMatrix_rootMultiplicity_zero :
    (G.signlessLapMatrix ℝ).charpoly.rootMultiplicity 0 =
      Nat.card {c : G.ConnectedComponent // c.toSimpleGraph.IsBipartite} := by
  classical
  let e := LinearEquiv.ofBijective (evalB G) ⟨eval_inj G, eval_surj G⟩
  rw [hermitian_mult _ (hermitianQ G), e.finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

private lemma flip_similarity (c : G.Coloring (Fin 2)) :
    (G.lapMatrix ℝ).charpoly = (G.signlessLapMatrix ℝ).charpoly := by
  let S : Matrix V V ℝ := diagonal (fun v => sign (c v))
  have inv : S * S = 1 := by
    simp [S, diagonal_mul_diagonal, sign_sq, ← diagonal_one]
  have inter : S * G.lapMatrix ℝ = (G.signlessLapMatrix ℝ) * S := by
    ext i j
    simp only [S, diagonal_mul, mul_diagonal, lapMatrix, signlessLapMatrix, degMatrix]
    by_cases ij : i = j
    · subst j; simp [mul_comm]
    · by_cases h : G.Adj i j
      · simp [ij, h, opposite (c.valid h)]
      · simp [ij, h]
  exact (Matrix.charpoly_eq_of_mul_eq_mul (Matrix.isUnit_det_of_left_inverse inv).ne_zero
    inter.symm).symm

/-- **Bipartiteness from the two Laplace spectra.** A finite simple graph is bipartite if and
only if its ordinary Laplacian $D-A$ and its signless Laplacian $D+A$ have the same real
characteristic polynomial, so eigenvalues are compared with their multiplicities.
The criterion is stated over $\mathbb{R}$: over a field of characteristic two, $D-A=D+A$
for every graph.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§1.3, Proposition 1.3.10, p. 17](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=17). -/
public theorem isBipartite_iff_lapMatrix_charpoly_eq_signless :
    G.IsBipartite ↔ (G.lapMatrix ℝ).charpoly = (G.signlessLapMatrix ℝ).charpoly := by
  classical
  refine ⟨fun ⟨c⟩ => flip_similarity G c, fun eq => ?_⟩
  -- Equality of spectra forces equality of the bipartite-component and component counts.
  have same := congrArg (Polynomial.rootMultiplicity 0) eq
  rw [G.signlessLapMatrix_rootMultiplicity_zero, hermitian_mult _ (G.isHermitian_lapMatrix ℝ),
    Nat.card_eq_fintype_card] at same
  change finrank ℝ (G.lapMatrix ℝ).toLin'.ker = _ at same
  rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix, Fintype.card_subtype] at same
  apply colorable_iff_forall_connectedComponent.mpr
  exact fun c => card_filter_eq_iff.mp same.symm c (mem_univ c)

end SimpleGraph

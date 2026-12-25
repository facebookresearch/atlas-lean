/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants
public import Domains.Chemistry.SpectralMolecularGraphTheory.HuckelModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coulson–Rushbrooke pairing theorem for alternant hydrocarbons

The adjacency spectrum of a bipartite graph is symmetric about $0$, with paired eigenvectors that
differ only in the signs of their entries on one part; in the Hückel model every atom of a neutral
alternant hydrocarbon carries charge density $1$; and a graph with symmetric spectrum is
bipartite.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix Polynomial

section SignConjugation

private theorem partSign_sq {V : Type*} (S : Set V) (v : V) :
    partSign S v * partSign S v = 1 := by
  unfold partSign
  split_ifs <;> norm_num

private theorem abs_partSign {V : Type*} (S : Set V) (v : V) : |partSign S v| = 1 := by
  unfold partSign
  split_ifs <;> norm_num

private theorem diagonal_partSign_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) :
    Matrix.diagonal (partSign S) * Matrix.diagonal (partSign S) = (1 : Matrix V V ℝ) := by
  rw [Matrix.diagonal_mul_diagonal]
  simp only [partSign_sq]
  exact Matrix.diagonal_one

private theorem partSign_adj_eq_neg_one {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsBipartiteWith S Sᶜ) {u v : V} (hadj : G.Adj u v) :
    partSign S u * partSign S v = -1 := by
  rcases hS.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hv' : v ∉ S := hv
    simp only [partSign, hu, hv', ↓reduceIte]
    norm_num
  · have hu' : u ∉ S := hu
    simp only [partSign, hu', hv, ↓reduceIte]
    norm_num

private theorem diagonal_partSign_mul_adjMatrix_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hS : G.IsBipartiteWith S Sᶜ) :
    Matrix.diagonal (partSign S) * G.adjMatrix ℝ * Matrix.diagonal (partSign S) =
      -G.adjMatrix ℝ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    SimpleGraph.adjMatrix_apply]
  split_ifs with h
  · rw [one_mul, partSign_adj_eq_neg_one hS h]
  · simp

private theorem adjMatrix_mul_diagonal_partSign {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hS : G.IsBipartiteWith S Sᶜ) :
    G.adjMatrix ℝ * Matrix.diagonal (partSign S) =
      -(Matrix.diagonal (partSign S) * G.adjMatrix ℝ) := by
  calc
    G.adjMatrix ℝ * Matrix.diagonal (partSign S)
      = (Matrix.diagonal (partSign S) * Matrix.diagonal (partSign S)) *
          (G.adjMatrix ℝ * Matrix.diagonal (partSign S)) := by
        rw [diagonal_partSign_mul_self, Matrix.one_mul]
    _ = Matrix.diagonal (partSign S) *
          (Matrix.diagonal (partSign S) * G.adjMatrix ℝ * Matrix.diagonal (partSign S)) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (partSign S) * (-G.adjMatrix ℝ) := by
        rw [diagonal_partSign_mul_adjMatrix_mul G hS]
    _ = -(Matrix.diagonal (partSign S) * G.adjMatrix ℝ) := by rw [Matrix.mul_neg]

end SignConjugation

section SpectralHelpers

private theorem realSign_neg (t : ℝ) : realSign (-t) = -realSign t := by
  unfold realSign
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hpos : 0 < -t := by linarith
    have hnot : ¬0 < t := not_lt_of_gt h
    simp [hpos, hnot, h]
  · simp
  · have hneg : ¬0 < -t := by linarith
    have hlt : -t < 0 := by linarith
    simp [h, hneg, hlt]

private theorem huckelOccupation_eq_one_add_realSign (t : ℝ) :
    huckelOccupation t = 1 + realSign t := by
  unfold huckelOccupation realSign
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hne : t ≠ 0 := h.ne
    have hnot : ¬0 < t := not_lt_of_gt h
    simp [h, hne, hnot]
  · simp
  · simp [h]
    norm_num

private theorem unitary_coe_transpose_real {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ =
      (star hA.eigenvectorUnitary : Matrix V V ℝ) := by
  ext i j
  simp

private theorem adjMatrix_eigendecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ U : Matrix V V ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      G.adjMatrix ℝ = U * Matrix.diagonal (adjEigenvalues G) * Uᵀ := by
  let hA := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUT : Uᵀ = (star hA.eigenvectorUnitary : Matrix V V ℝ) :=
    unitary_coe_transpose_real hA
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hUT]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · rw [hUT]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  · simpa [U, hUT, adjEigenvalues, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hA.spectral_theorem

private theorem multiset_count_map_eq_card_filter {V : Type*} [Fintype V]
    (f : V → ℝ) (x : ℝ) :
    Multiset.count x (Multiset.map f Finset.univ.val) =
      (Finset.univ.filter fun v ↦ f v = x).card := by
  classical
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private theorem multiset_map_neg_eq_of_card_filter {V : Type*} [Fintype V] (μ : V → ℝ)
    (hsym : ∀ lam : ℝ, (Finset.univ.filter fun v ↦ μ v = lam).card =
      (Finset.univ.filter fun v ↦ μ v = -lam).card) :
    Multiset.map (fun v ↦ -μ v) Finset.univ.val = Multiset.map μ Finset.univ.val := by
  ext lam
  rw [multiset_count_map_eq_card_filter, multiset_count_map_eq_card_filter, hsym lam]
  congr 1
  ext v
  simp [neg_eq_iff_eq_neg]

end SpectralHelpers

/-- **Coulson–Rushbrooke pairing theorem, eigenvectors.** Let $G$ be a finite simple graph that is
bipartite with parts $S$ and its complement (either part may be empty, and $G$ need not be
connected), with adjacency matrix $A$, and let $D = \operatorname{diag}(\varepsilon)$ with
$\varepsilon_r = 1$ for $r \in S$ and $\varepsilon_r = -1$ otherwise. Then:

* for every real vector $x$ and real $\lambda$ with $Ax = \lambda x$, also
  $A(Dx) = -\lambda\,(Dx)$;
* for every real $\lambda$, the adjacency eigenvalues equal to $\lambda$ and those equal to
  $-\lambda$ are equally many, counted with multiplicity;
* for all real $\alpha$, $\beta$, $E$ and every real vector $c$ with
  $(\alpha I + \beta A)c = Ec$, also $(\alpha I + \beta A)(Dc) = (2\alpha - E)(Dc)$, and
  $|(Dc)_r| = |c_r|$ for every vertex $r$.

In the Hückel model this pairs the level $\alpha + \lambda\beta$ with $\alpha - \lambda\beta$, the
paired orbital having the same coefficients up to sign. The graph with no vertices is included.

Sources: [I. Gutman and B. Borovićanin, *Nullity of graphs: an updated survey*, in *Selected Topics on Applications of Graph Spectra*, Zb. Rad. (Beogr.) 14(22), Mathematical Institute SANU, Belgrade, 2011, 137–154 (§1, p. 139, Eq. (1))](https://turing.mi.sanu.ac.rs/projects/ZbR14-22.pdf#page=139),
crediting C. A. Coulson and G. S. Rushbrooke (Proc. Cambridge Philos. Soc. 36, 1940),
for the pairing $\lambda_j = -\lambda_{n-j+1}$ of the eigenvalues of a bipartite graph;
[E. H. Lieb, M. Loss and R. J. McCann, *Uniform density theorem for the Hubbard model*, arXiv:cond-mat/9304015v1, 1993 (p. 3)](https://arxiv.org/pdf/cond-mat/9304015v1#page=3),
for the eigenvector $(f, -g)$ of eigenvalue $-\lambda$ paired with an eigenvector $(f, g)$ of
eigenvalue $\lambda$ split along the two parts; and
[A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.4, Proposition 3.4.1(i), p. 38)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=48),
for the equal multiplicities of $\lambda$ and $-\lambda$. -/
public theorem coulsonRushbrooke_pairing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.IsBipartiteWith S Sᶜ →
      (∀ (x : V → ℝ) (lam : ℝ), G.adjMatrix ℝ *ᵥ x = lam • x →
        G.adjMatrix ℝ *ᵥ (Matrix.diagonal (partSign S) *ᵥ x) =
          (-lam) • (Matrix.diagonal (partSign S) *ᵥ x)) ∧
      (∀ lam : ℝ, (Finset.univ.filter fun v => adjEigenvalues G v = lam).card =
        (Finset.univ.filter fun v => adjEigenvalues G v = -lam).card) ∧
      (∀ (α β E : ℝ) (c : V → ℝ),
        (α • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ) *ᵥ c = E • c →
          (α • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ) *ᵥ
              (Matrix.diagonal (partSign S) *ᵥ c) =
            (2 * α - E) • (Matrix.diagonal (partSign S) *ᵥ c) ∧
          ∀ r : V, |(Matrix.diagonal (partSign S) *ᵥ c) r| = |c r|) := by
  intro hS
  refine ⟨?_, ?_, ?_⟩
  · intro x lam hx
    rw [Matrix.mulVec_mulVec, adjMatrix_mul_diagonal_partSign G hS, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul, neg_smul]
  · intro lam
    let A := G.adjMatrix ℝ
    have hchar_neg : (-A).charpoly = A.charpoly := by
      rw [← diagonal_partSign_mul_adjMatrix_mul G hS, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
        Matrix.mul_assoc, diagonal_partSign_mul_self, Matrix.mul_one]
    obtain ⟨U, -, hUTU, hspec⟩ := adjMatrix_eigendecomp G
    have hneg_spec : -A = U * Matrix.diagonal (fun v ↦ -adjEigenvalues G v) * Uᵀ := by
      have h1 : -A = -(U * Matrix.diagonal (adjEigenvalues G) * Uᵀ) := congrArg Neg.neg hspec
      rw [h1, ← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]
    have hchar_neg_prod :
        (-A).charpoly = ∏ v : V, (X - C (-adjEigenvalues G v)) := by
      rw [hneg_spec, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUTU,
        Matrix.mul_one, Matrix.charpoly_diagonal]
    have hchar_prod :
        A.charpoly = ∏ v : V, (X - C (adjEigenvalues G v)) :=
      (G.isHermitian_adjMatrix ℝ).charpoly_eq
    have hprods :
        (∏ v : V, (X - C (-adjEigenvalues G v))) = ∏ v : V, (X - C (adjEigenvalues G v)) := by
      rw [← hchar_neg_prod, hchar_neg, hchar_prod]
    have hroots := congrArg Polynomial.roots hprods
    have hroots_fn : ∀ f : V → ℝ,
        (∏ v : V, (X - C (f v))).roots = Multiset.map f Finset.univ.val := by
      intro f
      rw [Polynomial.roots_prod]
      · simp
      · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [hroots_fn (fun v ↦ -adjEigenvalues G v), hroots_fn (adjEigenvalues G)] at hroots
    have hcount := congrArg (Multiset.count lam) hroots
    rw [multiset_count_map_eq_card_filter, multiset_count_map_eq_card_filter] at hcount
    rw [← hcount]
    congr 1
    ext v
    simp [neg_eq_iff_eq_neg]
  · intro α β E c hc
    refine ⟨?_, fun r ↦ by simp [Matrix.mulVec_diagonal, abs_mul, abs_partSign]⟩
    ext r
    have hr := congrFun hc r
    have hmul : (G.adjMatrix ℝ *ᵥ (Matrix.diagonal (partSign S) *ᵥ c)) r =
        -(Matrix.diagonal (partSign S) *ᵥ (G.adjMatrix ℝ *ᵥ c)) r := by
      rw [Matrix.mulVec_mulVec, adjMatrix_mul_diagonal_partSign G hS,
        Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
    rw [hmul]
    simp only [Matrix.mulVec_diagonal]
    calc
      α * (partSign S r * c r) + β * -(partSign S r * (G.adjMatrix ℝ *ᵥ c) r)
        = partSign S r * (2 * α * c r - (α * c r + β * (G.adjMatrix ℝ *ᵥ c) r)) := by ring
      _ = partSign S r * (2 * α * c r - E * c r) := by rw [hr]
      _ = (2 * α - E) * (partSign S r * c r) := by ring

/-- **Coulson–Rushbrooke pairing theorem, uniform charge density.** Let $G$ be a finite simple
graph with $n$ vertices that is bipartite with parts $S$ and its complement, with adjacency matrix
$A$, and let $U$ be real orthogonal and $\mu$ real with $A = U \operatorname{diag}(\mu) U^{\top}$
(an orthonormal basis of eigenvectors, arbitrary within each eigenspace). Give orbital $i$ the
occupation number $n_i = 2$ if $\mu_i > 0$, $n_i = 1$ if $\mu_i = 0$ and $n_i = 0$ if
$\mu_i < 0$: the neutral molecule with $\beta < 0$, with its bonding orbitals doubly occupied, one
electron in each orbital of the chosen basis of the nonbonding space, and its antibonding orbitals
empty. Then $\sum_i n_i = n$, and the charge density $q_r = \sum_i n_i U_{ri}^2$ equals $1$ at
every vertex $r$.

Source: [E. H. Lieb, M. Loss and R. J. McCann, *Uniform density theorem for the Hubbard model*, arXiv:cond-mat/9304015v1, 1993 (pp. 2 and 4–5, Eq. (1))](https://arxiv.org/pdf/cond-mat/9304015v1#page=2),
crediting C. A. Coulson and G. S. Rushbrooke (Proc. Cambridge Philos. Soc. 36, 1940), where,
for a bipartite hopping matrix with half-filled band and weight $\tfrac12$ on the zero modes,
the density of each spin equals $\tfrac12$ at every site. -/
public theorem coulsonRushbrooke_uniformCharge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (U : Matrix V V ℝ) (μ : V → ℝ) :
    G.IsBipartiteWith S Sᶜ → IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ →
      (∑ i, huckelOccupation (μ i) = (Fintype.card V : ℝ)) ∧
      ∀ r : V, chargeBondOrderMatrix U μ r r = 1 := by
  rintro hS ⟨hU_orth, hA⟩
  have hUUT : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff V ℝ).mp hU_orth
  have hUTU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hU_orth
  let D : Matrix V V ℝ := Matrix.diagonal (partSign S)
  let Q : Matrix V V ℝ := Uᵀ * D * U
  have hQQ : Q * Q = 1 := by
    calc
      Q * Q = Uᵀ * D * (U * Uᵀ) * D * U := by simp only [Q, Matrix.mul_assoc]
      _ = Uᵀ * (D * D) * U := by rw [hUUT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [diagonal_partSign_mul_self, Matrix.mul_one]
      _ = 1 := hUTU
  have hQ_conj_mu : Q * Matrix.diagonal μ * Q = -Matrix.diagonal μ := by
    calc
      Q * Matrix.diagonal μ * Q
        = Uᵀ * D * (U * Matrix.diagonal μ * Uᵀ) * D * U := by
          simp only [Q, Matrix.mul_assoc]
      _ = Uᵀ * (D * G.adjMatrix ℝ * D) * U := by rw [← hA]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * (-G.adjMatrix ℝ) * U := by rw [diagonal_partSign_mul_adjMatrix_mul G hS]
      _ = -(Uᵀ * (U * Matrix.diagonal μ * Uᵀ) * U) := by
          rw [hA, Matrix.mul_neg, Matrix.neg_mul]
      _ = -((Uᵀ * U) * Matrix.diagonal μ * (Uᵀ * U)) := by simp only [Matrix.mul_assoc]
      _ = -Matrix.diagonal μ := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
  have hQ_comm_mu : Q * Matrix.diagonal μ = -(Matrix.diagonal μ * Q) := by
    calc
      Q * Matrix.diagonal μ = (Q * Matrix.diagonal μ) * (Q * Q) := by rw [hQQ, Matrix.mul_one]
      _ = (Q * Matrix.diagonal μ * Q) * Q := by simp only [Matrix.mul_assoc]
      _ = -(Matrix.diagonal μ * Q) := by rw [hQ_conj_mu, Matrix.neg_mul]
  have hQ_comm_sgn :
      Q * Matrix.diagonal (fun i ↦ realSign (μ i)) =
        -(Matrix.diagonal (fun i ↦ realSign (μ i)) * Q) := by
    ext i j
    have hij : Q i j * μ j = -(μ i * Q i j) := by
      have h := congrFun (congrFun hQ_comm_mu i) j
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using h
    by_cases hq : Q i j = 0
    · simp [hq]
    · have hmu : μ j = -μ i := by
        have hsum : (μ i + μ j) * Q i j = 0 := by linarith
        rcases mul_eq_zero.mp hsum with h0 | h0
        · linarith
        · exact absurd h0 hq
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, hmu, realSign_neg]
      ring
  let B : Matrix V V ℝ := spectralCalculus U μ realSign
  have hB_conj : D * B * D = -B := by
    have hDU : D * U = U * Q := by
      simp only [Q, ← Matrix.mul_assoc, hUUT, Matrix.one_mul]
    have hUTD : Uᵀ * D = Q * Uᵀ := by
      simp only [Q, Matrix.mul_assoc, hUUT, Matrix.mul_one]
    calc
      D * B * D = (D * U) * Matrix.diagonal (fun i ↦ realSign (μ i)) * (Uᵀ * D) := by
          simp only [B, spectralCalculus, Matrix.mul_assoc]
      _ = U * (Q * Matrix.diagonal (fun i ↦ realSign (μ i))) * Q * Uᵀ := by
          rw [hDU, hUTD]; simp only [Matrix.mul_assoc]
      _ = U * (-(Matrix.diagonal (fun i ↦ realSign (μ i)) * Q)) * Q * Uᵀ := by
          rw [hQ_comm_sgn]
      _ = -(U * Matrix.diagonal (fun i ↦ realSign (μ i)) * (Q * Q) * Uᵀ) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -B := by rw [hQQ, Matrix.mul_one]; rfl
  have hB_diag : ∀ r : V, B r r = 0 := by
    intro r
    have hr := congrFun (congrFun hB_conj r) r
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply] at hr
    have hmul : partSign S r * B r r * partSign S r =
        (partSign S r * partSign S r) * B r r := by ring
    rw [hmul, partSign_sq, one_mul] at hr
    linarith
  have hP_eq : chargeBondOrderMatrix U μ = (1 : Matrix V V ℝ) + B := by
    have hdiag :
        Matrix.diagonal (fun i ↦ huckelOccupation (μ i)) =
          (1 : Matrix V V ℝ) + Matrix.diagonal (fun i ↦ realSign (μ i)) := by
      ext i j
      by_cases h : i = j <;> simp [h, huckelOccupation_eq_one_add_realSign]
    calc
      chargeBondOrderMatrix U μ
        = U * ((1 : Matrix V V ℝ) + Matrix.diagonal (fun i ↦ realSign (μ i))) * Uᵀ := by
          simp only [chargeBondOrderMatrix, spectralCalculus, hdiag]
      _ = U * Uᵀ + U * Matrix.diagonal (fun i ↦ realSign (μ i)) * Uᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = 1 + B := by rw [hUUT]; rfl
  have hcharge : ∀ r : V, chargeBondOrderMatrix U μ r r = 1 := fun r ↦ by
    rw [hP_eq, Matrix.add_apply, Matrix.one_apply_eq, hB_diag r, add_zero]
  refine ⟨?_, hcharge⟩
  calc
    ∑ i : V, huckelOccupation (μ i)
      = (Matrix.diagonal (fun i ↦ huckelOccupation (μ i))).trace := by
        simp [Matrix.trace]
    _ = ((Uᵀ * U) * Matrix.diagonal (fun i ↦ huckelOccupation (μ i))).trace := by
        rw [hUTU, Matrix.one_mul]
    _ = (Uᵀ * (U * Matrix.diagonal (fun i ↦ huckelOccupation (μ i)))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (fun i ↦ huckelOccupation (μ i)) * Uᵀ).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (chargeBondOrderMatrix U μ).trace := rfl
    _ = ∑ r : V, chargeBondOrderMatrix U μ r r := rfl
    _ = ∑ _ : V, (1 : ℝ) := Finset.sum_congr rfl fun r _ ↦ hcharge r
    _ = (Fintype.card V : ℝ) := by simp

section ConverseHelpers

private theorem adjMatrix_pow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Matrix V V ℝ)
    (hUUT : U * Uᵀ = 1) (hUTU : Uᵀ * U = 1)
    (hspec : G.adjMatrix ℝ = U * Matrix.diagonal (adjEigenvalues G) * Uᵀ) :
    ∀ k : ℕ, G.adjMatrix ℝ ^ k = U * Matrix.diagonal (fun v ↦ adjEigenvalues G v ^ k) * Uᵀ
  | 0 => by
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUUT]
  | k + 1 => by
    rw [pow_succ, adjMatrix_pow_eq G U hUUT hUTU hspec k, hspec]
    calc
      (U * Matrix.diagonal (fun v ↦ adjEigenvalues G v ^ k) * Uᵀ) *
          (U * Matrix.diagonal (adjEigenvalues G) * Uᵀ)
        = U * (Matrix.diagonal (fun v ↦ adjEigenvalues G v ^ k) *
            ((Uᵀ * U) * Matrix.diagonal (adjEigenvalues G))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun v ↦ adjEigenvalues G v ^ k) *
            Matrix.diagonal (adjEigenvalues G)) * Uᵀ := by
          rw [hUTU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun v ↦ adjEigenvalues G v ^ (k + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp [pow_succ]

private theorem walk_even_of_no_odd_closed_walk {V : Type*} {G : SimpleGraph V}
    (hno : ∀ (v : V) (p : G.Walk v v), Even p.length)
    {x y : V} (p₁ p₂ : G.Walk x y) :
    Even p₁.length ↔ Even p₂.length := by
  have hclosed : Even (p₁.append p₂.reverse).length := hno x (p₁.append p₂.reverse)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hclosed
  rw [Nat.even_add] at hclosed
  exact hclosed

end ConverseHelpers

/-- **Coulson–Rushbrooke pairing theorem, converse.** A finite simple graph whose adjacency
spectrum is symmetric about $0$ with multiplicities (for every real $\lambda$, the eigenvalues
equal to $\lambda$ and those equal to $-\lambda$ are equally many) is bipartite: some set $S$ of
vertices and its complement form a bipartition.

Sources: [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.4, Proposition 3.4.1(i), p. 38)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=48):
a graph is bipartite if and only if, for each eigenvalue $\theta$, also $-\theta$ is an eigenvalue
with the same multiplicity; and [H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134 (§II.4, pp. 123–124)](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=5):
a graph has no cycle of odd length if and only if every coefficient $a_k$ of $x^{n-k}$ in its
characteristic polynomial with $k$ odd vanishes. -/
public theorem coulsonRushbrooke_converse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ lam : ℝ, (Finset.univ.filter fun v => adjEigenvalues G v = lam).card =
      (Finset.univ.filter fun v => adjEigenvalues G v = -lam).card) →
      ∃ S : Set V, G.IsBipartiteWith S Sᶜ := by
  intro hsym
  obtain ⟨U, hUUT, hUTU, hspec⟩ := adjMatrix_eigendecomp G
  have hM_eq := multiset_map_neg_eq_of_card_filter (adjEigenvalues G) hsym
  have htr_odd : ∀ m : ℕ, (G.adjMatrix ℝ ^ (2 * m + 1)).trace = 0 := by
    intro m
    have hpow := adjMatrix_pow_eq G U hUUT hUTU hspec (2 * m + 1)
    have htr : (G.adjMatrix ℝ ^ (2 * m + 1)).trace =
        ∑ v : V, adjEigenvalues G v ^ (2 * m + 1) := by
      calc
        (G.adjMatrix ℝ ^ (2 * m + 1)).trace
          = ((U * Matrix.diagonal (fun v ↦ adjEigenvalues G v ^ (2 * m + 1))) * Uᵀ).trace := by
            rw [hpow]
        _ = (Uᵀ * (U * Matrix.diagonal (fun v ↦ adjEigenvalues G v ^ (2 * m + 1)))).trace := by
            rw [Matrix.trace_mul_comm]
        _ = ((Uᵀ * U) * Matrix.diagonal (fun v ↦ adjEigenvalues G v ^ (2 * m + 1))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ∑ v : V, adjEigenvalues G v ^ (2 * m + 1) := by
            rw [hUTU, Matrix.one_mul]
            simp [Matrix.trace]
    have hsum_eq :
        (Multiset.map (fun t : ℝ ↦ t ^ (2 * m + 1))
            (Multiset.map (fun v ↦ -adjEigenvalues G v) Finset.univ.val)).sum =
          (Multiset.map (fun t : ℝ ↦ t ^ (2 * m + 1))
            (Multiset.map (adjEigenvalues G) Finset.univ.val)).sum :=
      congrArg (fun ms ↦ (Multiset.map (fun t : ℝ ↦ t ^ (2 * m + 1)) ms).sum) hM_eq
    have hneg_sum :
        -(∑ v : V, adjEigenvalues G v ^ (2 * m + 1)) =
          ∑ v : V, adjEigenvalues G v ^ (2 * m + 1) := by
      simpa [Multiset.map_map, Function.comp_def, Odd.neg_pow (⟨m, rfl⟩ : Odd (2 * m + 1)),
        Finset.sum_neg_distrib] using hsum_eq
    rw [htr]
    linarith
  have hno_odd : ∀ (v : V) (p : G.Walk v v), Even p.length := by
    intro v p
    by_contra hne
    obtain ⟨m, hm⟩ : Odd p.length := Nat.not_even_iff_odd.mp hne
    have hsum0 : ∑ w : V, (G.adjMatrix ℝ ^ (2 * m + 1)) w w = 0 := htr_odd m
    have hnonneg : ∀ w ∈ (Finset.univ : Finset V),
        0 ≤ (G.adjMatrix ℝ ^ (2 * m + 1)) w w := by
      intro w _
      rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
      exact Nat.cast_nonneg _
    have hv0 : (G.adjMatrix ℝ ^ (2 * m + 1)) v v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 v (Finset.mem_univ v)
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_eq_zero] at hv0
    have hpos : 0 < Fintype.card { q : G.Walk v v | q.length = 2 * m + 1 } :=
      Fintype.card_pos_iff.mpr ⟨⟨p, hm⟩⟩
    omega
  have hc : ∀ c : G.ConnectedComponent, ∃ w : V, G.connectedComponentMk w = c :=
    fun c ↦ c.ind fun w ↦ ⟨w, rfl⟩
  let rep : V → V := fun v ↦ (hc (G.connectedComponentMk v)).choose
  have hreach : ∀ v : V, G.Reachable (rep v) v := fun v ↦ by
    apply SimpleGraph.ConnectedComponent.exact
    exact (hc (G.connectedComponentMk v)).choose_spec
  let S : Set V := { v : V | ∃ p : G.Walk (rep v) v, Even p.length }
  refine ⟨S, disjoint_compl_right, fun {u v} huv ↦ ?_⟩
  have hrep : rep u = rep v := by
    dsimp only [rep]
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
  by_cases hu : u ∈ S
  · left
    refine ⟨hu, ?_⟩
    intro hv
    obtain ⟨pu, hpu⟩ := hu
    obtain ⟨pv, hpv⟩ := hv
    let hpv0 : G.Walk (rep u) v := pv.copy hrep.symm rfl
    have hpar : Even (pu.append (.cons huv .nil)).length := by
      have hpv0_even : Even hpv0.length := by
        simpa [hpv0, SimpleGraph.Walk.length_copy] using hpv
      exact (walk_even_of_no_odd_closed_walk hno_odd
        (pu.append (.cons huv .nil)) hpv0).mpr hpv0_even
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil] at hpar
    exact absurd hpar (by simp [hpu])
  · right
    refine ⟨hu, ?_⟩
    obtain ⟨pu⟩ := hreach u
    have hodd : ¬Even pu.length := fun he ↦ hu ⟨pu, he⟩
    let hpv : G.Walk (rep v) v := (pu.append (.cons huv .nil)).copy hrep rfl
    refine ⟨hpv, ?_⟩
    rw [show hpv.length = pu.length + 1 by simp [hpv]]
    exact (Nat.even_add_one).mpr hodd

end WantedExt.Chemistry.SpectralMolecularGraphTheory

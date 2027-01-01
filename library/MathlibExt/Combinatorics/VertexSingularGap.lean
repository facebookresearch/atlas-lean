/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainCheeger
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic

/-!
# Singular contraction from directed vertex expansion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.9, pp. 85–86. Vadhan states the converse expansion bound up to a universal
constant. The reduction to the symmetric matrix $MM^{\mathsf T}$ is Problem 2.10(2) of the same
book (not read; unverified). The exact two-step cut identity and the explicit finite constants
are derived here and are not credited to either statement.

Orientation: `neighbors` is the outgoing support (destinations reached from $S$), whereas
Definition 4.1 there takes $N(S)$ to be the vertices $u$ with an edge $(u,v)$, $v \in S$, the
incoming support under the row-walk convention. The two expansions differ in general. The
results here transfer to incoming expansion by applying them to the transposed counts
$A^{\mathsf T}$: transposition keeps both degrees equal to $D$, and the walk of $A^{\mathsf T}$
is $M^{\mathsf T}$, whose norm on centred vectors equals that of $M$.
-/

public section

namespace MathlibExt.Combinatorics.VertexSingularGap

open Finset Matrix ProbabilityTheory
open MathlibExt.Probability.MulticommodityFlowWanted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Outgoing support of a set of vertices.**
For a directed multigraph on a finite vertex set with decidable equality and natural dart
counts $A_{ij}$, `neighbors A S` is the set of destinations $j$ with $\sum_{i\in S}A_{ij}>0$,
that is, the vertices reached from $S$ by one dart (a source is included if reached, even by a
loop). This is outgoing support; the cited definition uses incoming support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.1, p. 81, with the edge orientation reversed (outgoing rather than incoming
support). Here the neighborhood is computed by summing counts rather than counting repeated
labels as different neighbors. -/
@[expose] def neighbors (A : V → V → ℕ) (S : Finset V) := univ.filter fun j ↦ 0 < ∑ i ∈ S, A i j

/-- **Row transition matrix.**
For natural counts $A$ and a natural $D$, `walk A D` has entry $A_{ij}/D$ from $i$ to $j$. It
is defined for every $D$: at $D = 0$ every entry is zero. On a nonempty vertex type it is
row-stochastic if and only if $D > 0$ and every row of $A$ sums to $D$. On the empty type it is
row-stochastic for every $D$. Equal row and column sums are hypotheses of the spectral results.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 35–37, uses a row-distribution convention. Here the directed matrix is built from the
counted darts, with a separate positive degree hypothesis. -/
@[expose] noncomputable def walk (A : V → V → ℕ) (D : ℕ) : Matrix V V ℝ := fun i j ↦ A i j / (D : ℝ)

/-- **Exact crossing mass of a common-successor walk.**
For directed dart counts on a finite
vertex set with decidable equality and every indegree $D$, let $r_j$ count darts from $S$ to
$j$. The unweighted cut sum of $K=MM^{\mathsf T}$ times $D^2$ is $\sum_j r_j(D-r_j)$ when
$D>0$. Each summand counts ordered pairs with first source inside and second source outside.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.9, p. 86, states the expansion implication. This exact cut identity for the
reversibilization is derived here. -/
theorem cut_identity (A : V → V → ℕ) {D : ℕ} (hd : 0 < D) (col : ∀ j, ∑ i, A i j = D)
    (S : Finset V) : let M := walk A D; let r j := ∑ i ∈ S, A i j
    (D : ℝ) ^ 2 * (∑ u ∈ S, ∑ v ∈ Sᶜ, (M * Mᵀ) u v) = ∑ j, (r j : ℝ) * (D - (r j : ℝ)) := by
  intro M r
  have hd' : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have localSum u v : (D : ℝ) ^ 2 * (M * Mᵀ) u v = ∑ j, (A u j : ℝ) * A v j := by
    simp only [M, Matrix.mul_apply, transpose_apply, walk, mul_sum]; apply sum_congr rfl
    intro j _; field_simp
  rw [mul_sum]; simp_rw [mul_sum, localSum]; simp_rw [sum_comm (s := Sᶜ) (t := univ)]
  simp_rw [← mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
  have hc := (sum_add_sum_compl S (fun i ↦ A i j)).trans (col j)
  have ce : (∑ v ∈ Sᶜ, (A v j : ℝ)) = D - (r j : ℝ) := by
    dsimp [r]; push_cast; exact eq_sub_of_add_eq' (by exact_mod_cast hc)
  rw [← sum_mul, ce, ← Nat.cast_sum]

/-- **Vertex expansion gives a conductance lower bound.**
For a directed multigraph on a finite
vertex set with decidable equality, indegree and outdegree both $D>0$, any set reaching at
least $(1+δ)|S|$ distinct vertices satisfies $\sum_{u\in S,v\notin S}K_{uv}\ge (δ/D)|S|$.
The uniform vertex mass cancels in this expression. No expansion hypothesis on incoming
neighborhoods, nor a bound on multiplicities below $D$, is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.9, p. 86. This intermediate cut estimate and its coefficient follow here by
charging each occupied target's unused incoming slots. -/
theorem conductance (A : V → V → ℕ) {D : ℕ} (hd : 0 < D) (row : ∀ i, ∑ j, A i j = D)
    (col : ∀ j, ∑ i, A i j = D) (S : Finset V) {δ : ℝ}
    (h : (1 + δ) * S.card ≤ (neighbors A S).card) : let M := walk A D
    δ / D * S.card ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (M * Mᵀ) u v := by
  intro M; let r j := ∑ i ∈ S, A i j
  have hr (j : V) : r j ≤ D := (sum_le_sum_of_subset (subset_univ S)).trans (col j).le
  have tot : (∑ j, (r j : ℝ)) = S.card * (D : ℝ) := by
    simp only [r, ← Nat.cast_sum]; rw [sum_comm]; simp [row]
  have le := sum_le_sum (s := univ) fun j _ ↦ show
      (if 0 < r j then (D : ℝ) else 0) - r j ≤ (r j : ℝ) * (D - (r j : ℝ)) by
    split_ifs with hj
    · have hn : 1 ≤ (r j : ℝ) := by exact_mod_cast hj
      exact le_mul_of_one_le_left (sub_nonneg.mpr (Nat.cast_le.mpr (hr j))) hn
    · have hz : r j = 0 := by omega
      simp [hz]
  simp only [sum_sub_distrib, tot] at le
  have cnt : (∑ j, if 0 < r j then (D : ℝ) else 0) = (neighbors A S).card * (D : ℝ) := by
    rw [← sum_filter]; simp [neighbors, r]
  rw [cnt, ← cut_identity A hd col S] at le
  have hd0 : (0 : ℝ) < D := by exact_mod_cast hd
  field_simp; apply (mul_le_mul_iff_right₀ hd0).mp
  dsimp only [M]; nlinarith only [le, mul_le_mul_of_nonneg_right h hd0.le]

private abbrev Cut {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ) (φ : ℝ) :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → φ * S.card ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, K i j

private lemma cheeger [Nonempty V] {K : Matrix V V ℝ} (hk : K ∈ doublyStochastic ℝ V)
    (hs : K.IsSymm) {φ μ : ℝ} (hφ : 0 ≤ φ) (hcut : Cut K φ) {f : V → ℝ} (hf : f ≠ 0)
    (he : K *ᵥ f = μ • f) (hne : μ ≠ 1) : μ ≤ 1 - φ ^ 2 / 2 := by
  let c : ℝ := (Fintype.card V : ℝ)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  apply le_one_sub_sq_div_two_of_eigenvector (π := fun _ ↦ c) (fun _ ↦ hc)
    (by simp [c, Fintype.card_ne_zero])
    ((mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hk).1)
    (fun i j ↦ by change c * K i j = c * K j i; rw [hs.apply j i]) hφ _ hf he hne
  intro S _ hmass
  simp only [sum_const, nsmul_eq_mul] at hmass ⊢
  change (S.card : ℝ) * (Fintype.card V : ℝ)⁻¹ ≤ 1 / 2 at hmass
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hn] at hmass
  have hcard : 2 * S.card ≤ Fintype.card V := by
    exact_mod_cast (by linarith : 2 * (S.card : ℝ) ≤ Fintype.card V)
  simp only [← mul_sum]; linarith only [mul_le_mul_of_nonneg_left (hcut S hcard) hc.le]

-- If a centered eigenfunction is fixed, its maximum set is a nontrivial closed cut.
private lemma no_fixed [Nonempty V] {K : Matrix V V ℝ} (hk : K ∈ doublyStochastic ℝ V)
    (hs : K.IsSymm) {φ : ℝ} (hφ : 0 < φ) (cut : Cut K φ) {f : V → ℝ}
    (hf : f ≠ 0) (hm : ∑ i, f i = 0) (he : K *ᵥ f = f) : False := by
  classical
  obtain ⟨z, high⟩ := Finite.exists_max f
  let S := univ.filter fun i ↦ f i = f z
  have nz : S.Nonempty := ⟨z, by simp [S]⟩
  have nc : Sᶜ.Nonempty := by
    by_contra h
    have full (i : V) : i ∈ S := by by_contra hi; exact h ⟨i, mem_compl.mpr hi⟩
    have eq (i : V) : f i = f z := (mem_filter.mp (full i)).2
    have const : f = fun _ ↦ f z := funext eq
    have sum := congrArg (fun g : V → ℝ ↦ ∑ i, g i) const
    simp only [hm, sum_const, card_univ, nsmul_eq_mul] at sum
    have fz := (mul_eq_zero.mp sum.symm).resolve_left (by positivity : (Fintype.card V : ℝ) ≠ 0)
    exact hf (by rw [const, fz]; rfl)
  have edge (i : V) (hi : i ∈ S) (j : V) (hj : j ∉ S) : K i j = 0 := by
    have hi' := (mem_filter.mp hi).2
    have hj' : f j < f z := lt_of_le_of_ne (high j) (by simpa [S] using hj)
    have sum0 : ∑ v, K i v * (f z - f v) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_row_of_mem_doublyStochastic hk, one_mul]
      change f z - (K *ᵥ f) i = 0; rw [he, hi', sub_self]
    have nn v := mul_nonneg (hk.1 i v) (sub_nonneg.mpr (high v))
    have e := (sum_eq_zero_iff_of_nonneg (fun v _ ↦ nn v)).mp sum0 j (mem_univ j)
    exact (mul_eq_zero.mp e).resolve_right (sub_pos.mpr hj').ne'
  have out : (∑ i ∈ S, ∑ j ∈ Sᶜ, K i j) = 0 := sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦
    edge i hi j (mem_compl.mp hj)
  have back : (∑ i ∈ Sᶜ, ∑ j ∈ (Sᶜ)ᶜ, K i j) = 0 := by
    rw [compl_compl]; apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj
    rw [hs.apply j i]; exact edge j hj i (mem_compl.mp hi)
  by_cases h : 2 * S.card ≤ Fintype.card V
  · have := cut S h; rw [out] at this
    exact (not_le_of_gt (mul_pos hφ (Nat.cast_pos.mpr nz.card_pos))) this
  · have ht := cut Sᶜ (by rw [card_compl]; omega); rw [back] at ht
    exact (not_le_of_gt (mul_pos hφ (Nat.cast_pos.mpr nc.card_pos))) ht

-- Diagonalize only the invariant centered subspace: no assumption that +1 is simple is hidden.
private lemma rayleigh {K : Matrix V V ℝ} (hk : K ∈ doublyStochastic ℝ V) (hs : K.IsSymm)
    {b : ℝ} (bound : ∀ μ (f : V → ℝ), f ≠ 0 → (∑ i, f i) = 0 → K *ᵥ f = μ • f → μ ≤ b)
    (x : V → ℝ) (hx : ∑ i, x i = 0) : x ⬝ᵥ (K *ᵥ x) ≤ b * (x ⬝ᵥ x) := by
  let C : Submodule ℝ (EuclideanSpace ℝ V) := {
    carrier := {y | ∑ i, y i = 0}
    zero_mem' := by simp
    add_mem' := by
      intro a c ha hc; change ∑ i, (a i + c i) = 0; rw [sum_add_distrib, ha, hc, add_zero]
    smul_mem' := by intro s y hy; change ∑ i, s * y i = 0; rw [← mul_sum, hy, mul_zero] }
  have inv (v : EuclideanSpace ℝ V) (hv : v ∈ C) : K.toEuclideanLin v ∈ C :=
    (sum_mulVec_of_mem_doublyStochastic hk).trans hv
  let T := K.toEuclideanLin.restrict inv
  have herm : K.IsHermitian := by
    ext i j; simpa only [conjTranspose_apply, star_trivial] using hs.apply i j
  have self : T.IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr herm).restrict_invariant inv
  let B := self.eigenvectorBasis rfl
  let val := self.eigenvalues rfl
  have ub i : val i ≤ b := by
    let f := (B i).val.ofLp
    have ne : f ≠ 0 := by
      intro hz; apply (self.hasEigenvector_eigenvectorBasis rfl i).2
      apply Subtype.ext; exact WithLp.ofLp_injective 2 hz
    apply bound _ f ne (B i).property
    exact congrArg (fun v : C ↦ v.val.ofLp) (self.apply_eigenvectorBasis rfl i)
  let v : C := ⟨WithLp.toLp 2 x, hx⟩
  have eq : inner ℝ v (T v) ≤ b * inner ℝ v v := by
    rw [← B.repr.inner_map_map v (T v), ← B.repr.inner_map_map v v]
    simp only [PiLp.inner_apply, Real.inner_apply, mul_sum]
    apply sum_le_sum; intro i _
    have he : (B.repr (T v)).ofLp i = val i * (B.repr v).ofLp i :=
      self.eigenvectorBasis_apply_self_apply rfl v i
    rw [he]; nlinarith only [mul_le_mul_of_nonneg_right (ub i) (sq_nonneg ((B.repr v).ofLp i))]
  simp only [Submodule.coe_inner, PiLp.inner_apply, Real.inner_apply] at eq
  exact eq

omit [DecidableEq V] in
/-- **Squared singular estimate for a directed half-set vertex expander.**
Let an $N$-vertex directed multigraph have $N\ge1$ and positive common indegree and outdegree
$D$, with arbitrary integral multiplicities, including loops.
Assume $δ>0$ and $|Γ(S)|\ge(1+δ)|S|$ whenever $2|S|\le N$. For each real zero-sum row $x$, the
squared Euclidean norm of $xM$ is at most $(1-(δ/D)^2/2)\|x\|_2^2$. This is a singular-value
statement, not a bound inferred from the eigenvalues of a nonsymmetric matrix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.9, p. 86, states order $Ω((δ/D)^2)$ for the spectral gap. Here the finite
coefficient in the squared estimate follows by applying reversible Cheeger to the
common-successor cut identity, excluding a nonconstant fixed mode separately. -/
theorem squared [Nonempty V] (A : V → V → ℕ) {D : ℕ} (hd : 0 < D)
    (row : ∀ i, ∑ j, A i j = D) (col : ∀ j, ∑ i, A i j = D) {δ : ℝ} (hδ : 0 < δ)
    (expands : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (1 + δ) * S.card ≤ (neighbors A S).card)
    (x : V → ℝ) (hx : ∑ i, x i = 0) : let M := walk A D
    (x ᵥ* M) ⬝ᵥ (x ᵥ* M) ≤ (1 - (δ / D) ^ 2 / 2) * (x ⬝ᵥ x) := by
  classical
  intro M; let K := M * Mᵀ
  have hD : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have ds : M ∈ doublyStochastic ℝ V := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by dsimp [M, walk]; positivity, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [M, walk, ← sum_div, ← Nat.cast_sum, row, div_self hD]
    · simp only [M, walk, ← sum_div, ← Nat.cast_sum, col, div_self hD]
  have hk := (doublyStochastic ℝ V).mul_mem ds (transpose_mem_doublyStochastic_iff.mpr ds)
  have hs : K.IsSymm := by change (M * Mᵀ)ᵀ = M * Mᵀ; simp
  have cut : Cut K (δ / D) := fun S h ↦ conductance A hd row col S (expands S h)
  have hφ : 0 < δ / (D:ℝ) := div_pos hδ (Nat.cast_pos.mpr hd)
  have eig μ (f : V → ℝ) (hf : f ≠ 0) (hm : ∑ i, f i = 0) (he : K *ᵥ f = μ • f) :
      μ ≤ 1 - (δ / D) ^ 2 / 2 := by
    by_cases unit : μ = 1
    · subst μ; exact (no_fixed hk hs hφ cut hf hm (by simpa using he)).elim
    · exact cheeger hk hs hφ.le cut hf he unit
  have e := rayleigh hk hs eig x hx
  change x ⬝ᵥ ((M * Mᵀ) *ᵥ x) ≤ _ at e
  rwa [← mulVec_mulVec, dotProduct_mulVec x M, mulVec_transpose] at e

omit [DecidableEq V] in
/-- **Explicit absolute singular gap.**
For a finite directed multigraph of common positive in- and outdegree $D$, on $N\ge2$ vertices,
suppose every set of size at most $N/2$ expands by a factor at least
$1+δ$ in distinct outgoing neighbors, with $δ>0$. The row walk contracts every real
centered signal in Euclidean norm by at most $1-(δ/D)^2/4$. A singleton's support size cannot
exceed $D$, ensuring this coefficient is nonnegative. Vertex counts and edge degrees here are
not assumed independent of one another.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.9, p. 86, gives an asymptotic lower bound on the gap. The specific $1/4$ and the
row-action inequality below are proved here. -/
theorem singular_gap [Nontrivial V] (A : V → V → ℕ) {D : ℕ} (hd : 0 < D)
    (row : ∀ i, ∑ j, A i j = D) (col : ∀ j, ∑ i, A i j = D) {δ : ℝ} (hδ : 0 < δ)
    (expands : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (1 + δ) * S.card ≤ (neighbors A S).card) :
    let c := 1 - (δ / D) ^ 2 / 4
    0 ≤ c ∧ c < 1 ∧ ∀ x : V → ℝ, ∑ i, x i = 0 →
      Real.sqrt ((x ᵥ* walk A D) ⬝ᵥ (x ᵥ* walk A D)) ≤ c * Real.sqrt (x ⬝ᵥ x) := by
  classical
  intro c
  let i : V := Classical.arbitrary V
  have hn : 1 < Fintype.card V := Fintype.one_lt_card
  have es := expands {i} (by simp only [card_singleton, mul_one]; omega)
  have hsize : (neighbors A {i}).card ≤ D := by
    rw [neighbors, card_filter]; apply le_trans _ (row i).le
    apply sum_le_sum; intro j _; simp only [sum_singleton]; split <;> omega
  simp only [card_singleton, Nat.cast_one, mul_one] at es
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr hd
  have cap : ((neighbors A {i}).card : ℝ) ≤ D := Nat.cast_le.mpr hsize
  have ratio : δ / D ≤ 1 := (div_le_one hD).mpr (by linarith)
  have hp := div_pos hδ hD; have hsq := pow_le_pow_left₀ hp.le ratio 2
  have hc : 0 ≤ c := by dsimp [c]; rw [one_pow] at hsq; linarith
  refine ⟨hc, by dsimp [c]; linarith [sq_pos_of_pos hp], fun x hx ↦ ?_⟩
  have nn (y : V → ℝ) : 0 ≤ y ⬝ᵥ y := sum_nonneg fun j _ ↦ mul_self_nonneg _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (nn _), mul_pow, Real.sq_sqrt (nn x)]
  apply (squared A hd row col hδ expands x hx).trans
  apply mul_le_mul_of_nonneg_right _ (nn x); dsimp [c]; nlinarith only [sq_nonneg ((δ / D) ^ 2)]

/-- **Alternating half-sets obstruct positive vertex gain.**
Let a finite vertex set with decidable equality have a class $S$ of exactly half its vertices,
and suppose every dart switches classes. Then the support reached from $S$ has at most $|S|$
vertices. If moreover each indegree is $D>0$, the signed row $x$ equal to $+1$ on $S$ and $-1$
elsewhere is centred and $xM = -x$. When the vertex set is empty, $x$ is the zero vector and
the statement is trivial; only for a nonempty vertex set is $x$ a nonzero periodic mode.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.9, p. 86, assumes expansion through half the vertices. This explicit parity
obstruction checks the role of the absolute norm. -/
theorem parity (A : V → V → ℕ) {D : ℕ} (hd : 0 < D) (col : ∀ j, ∑ i, A i j = D)
    (S : Finset V) (half : 2 * S.card = Fintype.card V)
    (alt : ∀ i j, 0 < A i j → (i ∈ S ↔ j ∉ S)) :
    let x (i : V) : ℝ := if i ∈ S then 1 else -1
    (neighbors A S).card ≤ S.card ∧ (∑ i, x i) = 0 ∧ x ᵥ* walk A D = -x := by
  intro x
  have size : Sᶜ.card = S.card := by rw [card_compl, ← half]; omega
  have sub : neighbors A S ⊆ Sᶜ := by
    intro j hj; have he := (mem_filter.mp hj).2
    obtain ⟨i, hi, ha⟩ := (sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp he
    exact mem_compl.mpr ((alt i j ha).mp hi)
  refine ⟨(card_le_card sub).trans_eq size, ?_, ?_⟩
  · rw [← sum_add_sum_compl S x, sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (fun i hi ↦ ite_eq_left hi),
      sum_congr rfl (g := fun _ ↦ (-1 : ℝ)) (fun i hi ↦ ite_eq_right (mem_compl.mp hi))]
    simp [size]
  · funext j; change (∑ i, x i * walk A D i j) = -x j
    have term i : x i * walk A D i j = (-x j) * walk A D i j := by
      by_cases e : A i j = 0
      · simp [walk, e]
      · have a := alt i j (Nat.pos_of_ne_zero e)
        by_cases h : j ∈ S <;> simp_all [x]
    simp_rw [term]; rw [← mul_sum]; simp only [walk, ← sum_div, ← Nat.cast_sum, col]
    rw [div_self (by exact_mod_cast hd.ne'), mul_one]

end MathlibExt.Combinatorics.VertexSingularGap

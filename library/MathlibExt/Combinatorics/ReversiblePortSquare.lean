/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multiplicative reversibilization by a common-successor port walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(2), p. 44. The exercise asks for the relation between the directed parameter
and the walk given by a matrix times its transpose. The labeled square, row-action convention and
exact finite norm conclusions are proved here.
-/

public section

namespace MathlibExt.Combinatorics.ReversiblePort

open Matrix Finset RotationMap ContinuousLinearMap
open scoped BigOperators

variable {V K : Type*} (P : Equiv.Perm (V × K))

/-- **Common-successor rotation.**
A directed regular graph is specified by a bijection $P$ from outgoing to incoming ports on
$V×K$. Follow the outgoing label $a$ at $v$ to $(y,i)$, then take the preimage of the incoming
label $b$ at $y$, say $(w,j)$. Return $w$ and the ordered pair $(j,i)$. This is an undirected
rotation with $|K|^2$ choices, preserving loops and parallel edges, not two forward steps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(2), p. 44, specifies the undirected graph by its walk matrix. The paired-label
evaluator and its reverse port are constructed here. -/
@[expose] def square : RotationMap V (K × K) where
  rot q := let r := P (q.1, q.2.1); let s := P.symm (r.1, q.2.2); (s.1, s.2, r.2)
  rot_rot := by rintro ⟨v, a, b⟩; simp

/-- **Directed adjacency with multiplicity.**
For finite labels and decidable vertex equality, count the outgoing labels at $u$ arriving at
$v$. Rows index starts and columns index destinations. The incoming label need not agree with
the outgoing label and the matrix need not be symmetric.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 35–36, defines regularity by both indegree and outdegree and uses row distributions.
This matrix counts the directed port incidences. -/
@[expose] def counts [Fintype K] [DecidableEq V] : Matrix V V ℝ :=
  fun u v ↦ (univ.filter fun a ↦ (P (u, a)).1 = v).card

variable [Fintype K] [DecidableEq V]

private lemma transpose_counts : counts P.symm = (counts P)ᵀ := by
  ext u v; change ((univ.filter fun a ↦ (P.symm (u, a)).1 = v).card : ℝ) = _
  apply congrArg Nat.cast
  apply card_bij (fun a _ ↦ (P.symm (u, a)).2)
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [← ha]; simp
  · intro a ha b hb he
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact (Prod.ext_iff.mp (P.symm.injective (Prod.ext (ha.trans hb.symm) he))).2
  · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
    refine ⟨(P (v, b)).2, ?_, ?_⟩ <;> rw [← hb] <;> simp

variable [Fintype V]

private lemma act (f : V → ℝ) (u : V) : (counts P *ᵥ f) u = ∑ k, f (P (u, k)).1 := by
  change (∑ v, _ * f v) = _
  rw [← sum_fiberwise' univ (fun k ↦ (P (u, k)).1) f]; simp [counts, nsmul_eq_mul]

/-- **Walk matrix in row convention.**
For a port bijection with a finite label type of size $D$, the transition from $u$ to $v$ is
the counted multiplicity times $D^{-1}$. A row vector evolves as $xM$; its column of
coordinates thus evolves by $M^{\mathsf T}$. Empty labels are allowed: then $D^{-1} = 0^{-1} = 0$
and $M$ is the zero matrix, which is not stochastic if the vertex set is nonempty. With no
vertices the row conditions hold vacuously. Sampling a random label requires $D>0$.
The spectral conclusions assume positive degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 36–37, uses outgoing probabilities and row vectors. Here the matrix is evaluated on
the given finite port table. -/
@[expose] noncomputable def transition := (Fintype.card K : ℝ)⁻¹ • counts P

/-- **Exact common-successor multiplicities and normalized product.**
For a directed port bijection on finite vertex and label types, with decidable vertex equality,
the paired undirected graph has degree $D^2$ and adjacency $AA^{\mathsf T}$, where $A$ is the
directed count matrix, and $(D^2)^{-1}AA^{\mathsf T} = MM^{\mathsf T}$. This holds for every
label count, including $D = 0$, where both sides are zero by $0^{-1} = 0$; it is the product of
walk matrices only in positive degree.
The summand $A_{uy}A_{vy}$ counts ordered pairs of ports arriving at the same $y$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(2), p. 44, prescribes $MM^{\mathsf T}$. Here both the unnormalized integer
multiplicities viewed over the reals and the normalization are verified for the explicitly
labeled rotation. -/
theorem square_matrix : Fintype.card (K × K) = Fintype.card K ^ 2 ∧
    (square P).adjMatrix = counts P * (counts P)ᵀ ∧
    (Fintype.card (K × K) : ℝ)⁻¹ • (square P).adjMatrix = transition P * (transition P)ᵀ := by
  have h : (square P).adjMatrix = counts P * (counts P)ᵀ := by
    rw [← transpose_counts, Matrix.ext_iff_mulVec]; intro f; funext u
    rw [adjMatrix_mulVec_apply, ← mulVec_mulVec, act, Fintype.sum_prod_type]
    simp only [square, act]
  refine ⟨by simp [sq], h, ?_⟩
  rw [h]; simp [transition, Fintype.card_prod, smul_smul]

/-- **The centered Euclidean subspace.**
On a finite vertex type take the real Euclidean vectors whose coordinates sum to zero. Its
inherited norm is the ordinary sum-of-squares norm, not the supremum norm on functions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50, p. 37, restricts to vectors orthogonal to uniform. This subspace
realizes that restriction with the Euclidean norm. -/
@[expose] def centered (V : Type*) [Fintype V] : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | ∑ i, x i = 0}
  add_mem' := by
    intro x y hx hy; change ∑ i, (x i + y i) = 0; rw [sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' := by intro r x hx; change ∑ i, r * x i = 0; rw [← mul_sum, hx, mul_zero]

variable [Nonempty K]

private lemma row : transition P *ᵥ (1 : V → ℝ) = 1 := by
  ext i; simp only [transition, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, act, Pi.one_apply,
    sum_const, card_univ, nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (by positivity)

/-- **Centered directed walk on row distributions.**
For a finite directed regular port bijection of positive degree and decidable vertex equality,
restrict $x\mapsto xM$ to the real zero-sum subspace. Its operator norm is the least
Euclidean contraction factor on that space, also when the space is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50, p. 37. Here this is a continuous linear operator on an actual subspace;
its adjoint will act by the reverse ports. -/
noncomputable def move : centered V →L[ℝ] centered V :=
  LinearMap.toContinuousLinearMap ((transition P)ᵀ.toEuclideanLin.restrict (p := centered V)
    (q := centered V) (by
      intro x hx
      change ∑ i, ((transition P)ᵀ *ᵥ x.ofLp) i = 0
      rw [← one_dotProduct, dotProduct_mulVec, vecMul_transpose, row, one_dotProduct]; exact hx))

/-- **Coordinates of the centered row action.**
For positive finite degree and finite vertices with decidable equality, the coordinates of
every centered vector advance by the transpose
of the directed transition matrix acting on its column of coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 36–37, uses $xM$. This identity makes explicit how the real Euclidean operator
implements that convention. -/
theorem move_val (x : centered V) : (move P x).val.ofLp = (transition P)ᵀ *ᵥ x.val.ofLp := by
  unfold move; rfl

private lemma back : move P.symm = adjoint (move P) := by
  apply (eq_adjoint_iff ..).mpr; intro x y
  simp only [Submodule.coe_inner, PiLp.inner_apply, Real.inner_apply]
  change ((move P.symm x).val.ofLp ⬝ᵥ y.val.ofLp) = x.val.ofLp ⬝ᵥ (move P y).val.ofLp
  rw [move_val, move_val, dotProduct_mulVec, vecMul_transpose]
  congr 1
  have ht : transition P.symm = (transition P)ᵀ := by simp [transition, transpose_counts]
  rw [ht, transpose_transpose]

/-- **View the undirected return-port involution as a directed port bijection.**
Follow the same paired rotation for its forward and inverse evaluations. Its row walk is the
walk of the common-successor graph, with no extra reverse copies in the degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(2), p. 44. This port presentation lets both operators use exactly the same
normalization and row convention. -/
@[expose] def squarePorts (P : Equiv.Perm (V × K)) : Equiv.Perm (V × (K × K)) :=
  ⟨(square P).rot, (square P).rot, (square P).rot_rot, (square P).rot_rot⟩

private lemma composite : move (squarePorts P) = (adjoint (move P)).comp (move P) := by
  rw [← back]; apply ContinuousLinearMap.ext; intro x
  apply Subtype.ext; apply WithLp.ofLp_injective
  rw [move_val, ContinuousLinearMap.comp_apply, move_val, move_val]
  have e : transition (squarePorts P) = transition P * (transition P)ᵀ := (square_matrix P).2.2
  rw [e, transpose_mul, transpose_transpose, mulVec_mulVec]
  congr 2; simp [transition, transpose_counts]

/-- **Exact centered singular contraction after reversibilization.**
For a directed regular port bijection on finite vertices with decidable equality and positive
degree, write $T$ for its normalized centered row walk and $R$ for the paired undirected walk.
Then $R=T^*T$, $\|R\|=\|T\|^2$, and for any nonnegative $c$, the sharp operator inequalities
$\|R\|\le c ^ 2$ and $\|T\|\le c$ are equivalent. This concerns singular contraction, not the
magnitudes of eigenvalues of a possibly nonnormal directed walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(2), p. 44, asks for the square-root relation between the two expansion
parameters. Here it is proved for the paired port graph, with the centered subspace preserved
before taking the adjoint. -/
theorem centered_square (c : ℝ) (hc : 0 ≤ c) :
    move (squarePorts P) = (adjoint (move P)).comp (move P) ∧
    ‖move (squarePorts P)‖ = ‖move P‖ ^ 2 ∧ (‖move (squarePorts P)‖ ≤ c ^ 2 ↔ ‖move P‖ ≤ c) := by
  have h : ‖move (squarePorts P)‖ = ‖move P‖ ^ 2 := by
    rw [composite, norm_adjoint_comp_self, sq]
  exact ⟨composite P, h, by rw [h]; exact sq_le_sq₀ (norm_nonneg (move P)) hc⟩

/-- **The paired graph's absolute spectral expansion is the squared directed norm.**
For a directed regular port bijection on finite vertices with decidable equality and positive
finite degree, the absolute spectral expansion `walkLambda` of the common-successor rotation
`square P` equals $\|T\|^2$, where $T$ is the normalized centered row walk `move P`. On an
empty vertex set both sides are zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(2), p. 44, asks for the square-root relation between the two expansion
parameters. Here it is stated for the expansion parameter of the rotation-map API. -/
theorem walkLambda_square : (square P).walkLambda = ‖move P‖ ^ 2 := by
  rw [← (centered_square P 0 le_rfl).2.1]
  set R := move (squarePorts P)
  have hw (x : centered V) : (square P).normalizedWalk x.val.ofLp = (R x).val.ofLp := by
    funext v
    rw [normalizedWalk_eq_mulVec, move_val]
    have e : transition (squarePorts P) = (Fintype.card (K × K) : ℝ)⁻¹ • (square P).adjMatrix :=
      rfl
    rw [e, transpose_smul, (square P).adjMatrix_transpose, smul_mulVec, Pi.smul_apply,
      smul_eq_mul]
  have hsq (y : centered V) : ∑ i, (y.val.ofLp i) ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner, PiLp.inner_apply]
    simp only [Real.inner_apply, sq]
  have key c : (square P).IsWalkBound c ↔ 0 ≤ c ∧ ‖R‖ ≤ c := by
    rcases isEmpty_or_nonempty V with hV | hV
    · have hz (x : centered V) : x = 0 := by ext i; exact (IsEmpty.false i).elim
      have hR : ‖R‖ = 0 :=
        le_antisymm (R.opNorm_le_bound le_rfl fun x ↦ by simp [hz x]) R.opNorm_nonneg
      simp [IsWalkBound, hR]
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    constructor
    · rintro ⟨hc, h⟩
      refine ⟨hc, R.opNorm_le_bound hc fun x ↦ ?_⟩
      have hm : (𝔼 v, x.val.ofLp v) = 0 := by
        rw [Fintype.expect_eq_sum_div_card]; change (∑ i, x.val i) / _ = 0
        rw [x.property, zero_div]
      have h1 := h _ hm
      simp only [hw, Fintype.expect_eq_sum_div_card, hsq] at h1
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hn] at h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
        (by rw [mul_pow]; exact h1)
    · rintro ⟨hc, h⟩
      refine ⟨hc, fun f hf ↦ ?_⟩
      have hs : ∑ i, f i = 0 := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hf
        exact hf.resolve_right hn.ne'
      let x : centered V := ⟨WithLp.toLp 2 f, hs⟩
      have hb : ‖R x‖ ≤ c * ‖x‖ := (R.le_opNorm x).trans (by gcongr)
      have h2 : ‖R x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      have hwx := hw x
      have hsx := hsq x
      have hsr := hsq (R x)
      change (square P).normalizedWalk f = _ at hwx
      change ∑ i, f i ^ 2 = _ at hsx
      simp only [Fintype.expect_eq_sum_div_card, hwx, hsx, hsr]
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hn]; exact h2
  have hset : {c : ℝ | (square P).IsWalkBound c} = Set.Ici ‖R‖ := by
    ext c; rw [Set.mem_ofPred_eq, key, Set.mem_Ici]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨R.opNorm_nonneg.trans h, h⟩⟩
  rw [walkLambda, hset, csInf_Ici]

/-- **Rayleigh numerator of the paired walk.**
On finite vertices with decidable equality and positive finite port degree, the centered
quadratic form of the undirected walk at $x$ equals the squared norm of the directed row
update on $x$. In particular its centered spectrum is nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.10(2), p. 44, asks for the norm relation. Here the identity is recorded for each
real centered vector before maximizing. -/
theorem quadratic (x : centered V) : inner ℝ (move (squarePorts P) x) x = ‖move P x‖ ^ 2 := by
  rw [composite, ContinuousLinearMap.comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- **The centered directed walk never increases Euclidean norm.**
For any regular directed port bijection of positive finite degree on a finite vertex set with
decidable equality, the centered operator norm is at most one. This uses equality of incoming
and outgoing degrees, not reversibility of the directed transition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 37, remarks that the parameter lies in $[0,1]$. Here the upper bound follows from the
port permutation and Cauchy–Schwarz on incoming labels. -/
theorem contraction_one : ‖move P‖ ≤ 1 := by
  apply (move P).opNorm_le_bound zero_le_one; intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let d : ℝ := Fintype.card K
  have hd : 0 < d := by dsimp [d]; positivity
  let f := x.val.ofLp
  have hsq (y : centered V) : ‖y‖ ^ 2 = ∑ i, (y.val.ofLp i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner, PiLp.inner_apply]
    simp only [Real.inner_apply, sq]
  have he u : (move P x).val.ofLp u = d⁻¹ * ∑ k, f (P.symm (u, k)).1 := by
    rw [move_val]; simp only [transition, transpose_smul, ← transpose_counts, smul_mulVec,
      Pi.smul_apply, act, smul_eq_mul]; rfl
  have hperm := Equiv.sum_comp P.symm (fun p : V × K ↦ (f p.1) ^ 2)
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul] at hperm
  have hcs (u : V) : (∑ k, f (P.symm (u, k)).1) ^ 2 ≤ d * ∑ k, (f (P.symm (u, k)).1) ^ 2 := by
    simpa [d] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k ↦ f (P.symm (u, k)).1)
  have hh := sum_le_sum (s := univ) fun u _ ↦ hcs u
  rw [← mul_sum, hperm, ← mul_sum] at hh
  simp only [hsq, he, mul_pow, ← mul_sum]
  change d⁻¹ ^ 2 * _ ≤ ∑ i, (f i) ^ 2
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]; convert hh using 1; dsimp [d]; ring

omit [DecidableEq V] in
private lemma nontrivial_center [Nontrivial V] : Nontrivial (centered V) := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let f : V → ℝ := Pi.single u 1 - Pi.single v 1
  let x : centered V := ⟨WithLp.toLp 2 f, by
    change ∑ i, ((Pi.single u 1 : V → ℝ) i - (Pi.single v 1 : V → ℝ) i) = 0
    simp [sum_sub_distrib]⟩
  refine ⟨⟨x, 0, fun h ↦ ?_⟩⟩
  have he := congrArg (fun y : centered V ↦ y.val u) h
  change f u = 0 at he; simp [f, huv] at he

private lemma attains {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (A : E →L[ℝ] E) :
    ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖ := by
  obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ A.continuous.norm.continuousOn
  have hn := mem_sphere_zero_iff_norm.mp hx
  refine ⟨x, hn, le_antisymm (by simpa [hn] using A.le_opNorm x) ?_⟩
  apply A.opNorm_le_bound (norm_nonneg _); intro y
  by_cases hy : y = 0
  · simp [hy]
  have b := hmax (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hy))
  change ‖A ((‖y‖)⁻¹ • y)‖ ≤ ‖A x‖ at b
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at b
  simpa [mul_comm] using (inv_mul_le_iff₀ (norm_pos_iff.mpr hy)).mp b

/-- **A centered singular maximizer is a top eigenvector of the paired graph.**
For at least two finite vertices with decidable equality and a positive finite label count,
a unit real centered row $x$ attains the operator norm of the directed walk $T$ and is an
eigenvector of the common-successor walk with eigenvalue $\|T\|^2$. Thus the squared bound is
attained, including the zero-operator case, not merely an upper estimate. There is no
assertion that $x$ is an eigenvector of the directed walk itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50, p. 37, maximizes over centered rows; §2.5, Problem 2.10(2), p. 44, asks
for the norm relation. Here an attaining vector is linked to the actual paired graph on the same
labeled system. -/
theorem extremal [Nontrivial V] : ∃ x : centered V, ‖x‖ = 1 ∧ ‖move P x‖ = ‖move P‖ ∧
    move (squarePorts P) x = ‖move P‖ ^ 2 • x := by
  have := nontrivial_center (V := V)
  let T := move P
  let R := move (squarePorts P)
  obtain ⟨x, hx, hmax⟩ := attains T
  let q := ‖T‖ ^ 2
  have hR : ‖R‖ = q := (centered_square P 0 le_rfl).2.1
  have hnorm : ‖R x‖ ≤ q := by simpa only [hR, hx, mul_one] using R.le_opNorm x
  have hin : inner ℝ (R x) x = q := by
    change inner ℝ (move (squarePorts P) x) x = _
    exact (quadratic P x).trans (congrArg (· ^ 2) hmax)
  refine ⟨x, hx, hmax, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  change ‖R x - q • x‖ = 0
  have iden := norm_sub_sq_real (R x) (q • x)
  have hi : inner ℝ (R x) (q • x) = q * q := (real_inner_smul_right (R x) x q).trans (by rw [hin])
  have hy : ‖q • x‖ = q := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hx, mul_one]
  rw [hi, hy] at iden
  nlinarith only [iden, sq_nonneg ‖R x - q • x‖, pow_le_pow_left₀ (norm_nonneg _) hnorm 2]

end MathlibExt.Combinatorics.ReversiblePort

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Control.DiscreteKalmanRank

/-!
# Observability of discrete-time linear systems over a finite horizon

For the discrete-time system `x (t + 1) = A *ᵥ x t + B *ᵥ u t` with output `y t = C *ᵥ x t`,
over `ℝ` or `ℂ` (modeled by `RCLike`), the observability matrix `observabilityMatrix A C N`
stacks the blocks `C * A ^ j` for `j < N`. The outputs `y 0, …, y (N - 1)` determine the initial
state exactly when this matrix has rank `n`; its conjugate transpose is main's reachability
matrix `MathlibExt.Analysis.Control.reachabilityMatrix` of the pair `(Aᴴ, Cᴴ)`, so observability
is dual to reachability, and its kernel stops changing at the horizon `n`.

Trajectories are main's `ControlTheory.tvTraj` for the constant matrices `A` and `B`. The
duality and the stabilization of the kernel come from main's
`MathlibExt.Analysis.Control.discrete_reachability_and_null_controllability`, applied to
`(Aᴴ, Cᴴ)`: its characterization of reachability in exactly `N` steps by the rank of the
reachability matrix, and the stabilization of the column span of that matrix, which rests on the
Cayley–Hamilton theorem. Ranks and kernels are related by Mathlib's rank–nullity theorem
`LinearMap.finrank_range_add_finrank_ker`, and `Matrix.rank_conjTranspose` and
`Matrix.rank_transpose` compare ranks.
-/

open Matrix
open scoped ComplexOrder

@[expose] public section

namespace MathlibExt.Analysis.Control

section Semiring

variable {K : Type*} [Semiring K] {n p : ℕ}

/-- **Observability matrix.** For a square matrix $A$ of size $n$, a matrix $C$ with $p$ rows and
$n$ columns, and a horizon $N$, the observability matrix $O_N(A, C)$ stacks the blocks
$C, CA, \dots, CA^{N-1}$: its rows are indexed by the pairs $(j, a)$ with $j < N$ and $a < p$,
and its entry in row $(j, a)$ and column $i$ is the entry of $CA^j$ in row $a$ and column $i$.
Here $K$ is any semiring, and $n$, $p$ and $N$ are any natural numbers, including $n = 0$. For
$N = 0$ it is the empty matrix with no rows and $n$ columns: it sends every vector of $K^n$ to the
empty vector, so its kernel is all of $K^n$, and over a nonzero commutative semiring (such as
$\mathbb R$ or $\mathbb C$) its rank is $0$.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(Section 6.2, (6.6))][sontag1998mathematical] (not read; unverified). -/
def observabilityMatrix (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) (N : ℕ) :
    Matrix (Fin N × Fin p) (Fin n) K :=
  Matrix.of fun ja i => (C * A ^ (ja.1 : ℕ)) ja.2 i

/-- **Action of the observability matrix.** For every vector $x$, the entry of $O_N(A, C)\,x$ in
row $(j, a)$ is the entry $a$ of $C A^j x$.

Source: derived here. -/
theorem observabilityMatrix_mulVec (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (N : ℕ) (x : Fin n → K) :
    observabilityMatrix A C N *ᵥ x = fun ja => (C *ᵥ (A ^ (ja.1 : ℕ) *ᵥ x)) ja.2 := by
  ext ja
  rw [Matrix.mulVec_mulVec]
  rfl

/-- **Conjugate transpose of the observability matrix.** Over a semiring with an additive,
involutive star operation that reverses products, the conjugate transpose of $O_N(A, C)$ is the
reachability matrix $R_N(A^*, C^*)$, whose blocks are $(A^*)^j C^*$ for $j < N$.

Source: derived here. -/
theorem observabilityMatrix_conjTranspose [StarRing K] (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (N : ℕ) :
    (observabilityMatrix A C N)ᴴ = reachabilityMatrix Aᴴ Cᴴ N := by
  ext i ja
  simp [observabilityMatrix, reachabilityMatrix, ← conjTranspose_pow, ← conjTranspose_mul]

end Semiring

/-- **Transpose of the observability matrix.** Over a commutative semiring, the transpose of
$O_N(A, C)$ is the reachability matrix $R_N(A^\top, C^\top)$, whose blocks are
$(A^\top)^j C^\top$ for $j < N$.

Source: derived here. -/
theorem observabilityMatrix_transpose {K : Type*} [CommSemiring K] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) (N : ℕ) :
    (observabilityMatrix A C N)ᵀ = reachabilityMatrix Aᵀ Cᵀ N := by
  ext i ja
  simp [observabilityMatrix, reachabilityMatrix, ← transpose_pow, ← transpose_mul]

variable {K : Type*} [RCLike K] {n m p : ℕ}
variable (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
  (C : Matrix (Fin p) (Fin n) K)

local notation "traj" => ControlTheory.tvTraj (fun _ => A) (fun _ => B)
local notation "Ob" => observabilityMatrix A C

/-- **Observability of discrete-time linear systems over a finite horizon.** Let $K$ be the real
or the complex numbers, let $n \ge 0$, $m \ge 0$ and $p \ge 1$, and consider
$x(t+1) = A\,x(t) + B\,u(t)$ and $y(t) = C\,x(t)$ for $t = 0, 1, 2, \dots$, with $A$ of size $n$,
$B$ of size $n \times m$ and $C$ of size $p \times n$. Write $O_N = O_N(A, C)$ for the
observability matrix, whose blocks are $CA^j$ for $j < N$, write $R_N(F, G)$ for the reachability
matrix whose blocks are $F^j G$ for $j < N$, and write $M^*$ for the conjugate transpose (the
transpose when $K$ is the real numbers).

1. For every horizon $N$ and every input sequence, the map from the initial state $x(0)$ to the
   outputs $y(0), \dots, y(N-1)$ is injective if and only if $O_N$ has rank $n$. The initial
   states that produce the same outputs $y(0), \dots, y(N-1)$ as $x(0) = 0$ under zero input form
   the kernel of $O_N$.
2. For every $N$, $O_N^* = R_N(A^*, C^*)$, so $O_N$ has rank $n$ if and only if every state can be
   steered to every state in exactly $N$ steps by the system $x(t+1) = A^* x(t) + C^* v(t)$.
3. For $N \ge n$ the kernel of $O_N$ equals that of $O_n$. Hence the system is observable (two
   initial states giving the same outputs at all times under the same input are equal) if and
   only if $O_n$ has rank $n$, and then the outputs $y(0), \dots, y(n-1)$ already determine the
   initial state under every input.
4. $O_n$ has rank $n$ if and only if $R_n(A^\top, C^\top)$ has rank $n$.

The page assumes $m \ge 1$ throughout and states part 1 for $N \ge 1$; neither is needed here,
and for $N = 0$ both sides of part 1 say $n = 0$.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(Section 6.2, the matrices (6.6), Corollary 6.2.4(a) and Theorem 23, p. 271, and the dualization
remarks at the top of p. 272)][sontag1998mathematical] (not read; unverified). -/
theorem discrete_observability (hp : 1 ≤ p) :
    (∀ (N : ℕ) (u : ℕ → Fin m → K),
        Function.Injective (fun x : Fin n → K => fun k : Fin N => C *ᵥ traj u x k) ↔
          (Ob N).rank = n) ∧
      (∀ N : ℕ, {x : Fin n → K | ∀ k : Fin N, C *ᵥ traj 0 x k = C *ᵥ traj 0 0 k} =
        LinearMap.ker (Ob N).mulVecLin) ∧
      (∀ N : ℕ, (Ob N)ᴴ = reachabilityMatrix Aᴴ Cᴴ N) ∧
      (∀ N : ℕ, (Ob N).rank = n ↔ ∀ x z : Fin n → K, ∃ v : ℕ → Fin p → K,
        ControlTheory.tvTraj (fun _ => Aᴴ) (fun _ => Cᴴ) v x N = z) ∧
      (∀ N : ℕ, n ≤ N → LinearMap.ker (Ob N).mulVecLin = LinearMap.ker (Ob n).mulVecLin) ∧
      ((∀ (u : ℕ → Fin m → K) (x x' : Fin n → K),
          (∀ k : ℕ, C *ᵥ traj u x k = C *ᵥ traj u x' k) → x = x') ↔ (Ob n).rank = n) ∧
      ((Ob n).rank = n → ∀ u : ℕ → Fin m → K,
        Function.Injective (fun x : Fin n → K => fun k : Fin n => C *ᵥ traj u x k)) ∧
      ((Ob n).rank = n ↔ (reachabilityMatrix Aᵀ Cᵀ n).rank = n) := by
  -- Trajectories from two initial states under one input differ by the free response.
  have hdiff : ∀ (u : ℕ → Fin m → K) (x x' : Fin n → K) (k : ℕ),
      traj u x k - traj u x' k = A ^ k *ᵥ (x - x') := by
    intro u x x' k
    induction k with
    | zero => simp [ControlTheory.tvTraj]
    | succ k ih =>
      simp only [ControlTheory.tvTraj]
      rw [show A *ᵥ traj u x k + B *ᵥ u k - (A *ᵥ traj u x' k + B *ᵥ u k) =
          A *ᵥ (traj u x k - traj u x' k) by rw [Matrix.mulVec_sub]; abel,
        ih, Matrix.mulVec_mulVec, pow_succ']
  have hout : ∀ (u : ℕ → Fin m → K) (x x' : Fin n → K) (k : ℕ),
      C *ᵥ traj u x k = C *ᵥ traj u x' k ↔ C *ᵥ (A ^ k *ᵥ (x - x')) = 0 := by
    intro u x x' k
    rw [← hdiff, Matrix.mulVec_sub, sub_eq_zero]
  -- The kernel of the observability matrix.
  have hker : ∀ (N : ℕ) (d : Fin n → K),
      d ∈ LinearMap.ker (Ob N).mulVecLin ↔ ∀ k : Fin N, C *ᵥ (A ^ (k : ℕ) *ᵥ d) = 0 := by
    intro N d
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, observabilityMatrix_mulVec]
    constructor
    · intro h k
      ext a
      exact congrFun h (k, a)
    · intro h
      ext ja
      exact congrFun (h ja.1) ja.2
  -- Full column rank is a trivial kernel.
  have hrank : ∀ N : ℕ, (Ob N).rank = n ↔ LinearMap.ker (Ob N).mulVecLin = ⊥ := by
    intro N
    have h := LinearMap.finrank_range_add_finrank_ker (Ob N).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at h
    rw [← Submodule.finrank_eq_zero]
    omega
  -- Duality with reachability.
  have hdual : ∀ N : ℕ, (Ob N)ᴴ = reachabilityMatrix Aᴴ Cᴴ N := fun N =>
    observabilityMatrix_conjTranspose A C N
  have hR := discrete_reachability_and_null_controllability Aᴴ Cᴴ hp
  -- The kernel of the observability matrix is the annihilator of the column span of the dual
  -- reachability matrix.
  have hkerspan : ∀ (N : ℕ) (x : Fin n → K), x ∈ LinearMap.ker (Ob N).mulVecLin ↔
      Submodule.span K (Set.range (reachabilityMatrix Aᴴ Cᴴ N).col) ≤
        LinearMap.ker ((LinearMap.lsum K (fun _ : Fin n => K) K) fun i =>
          star (x i) • LinearMap.id) := by
    intro N x
    rw [Submodule.span_le, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hO : Ob N = (reachabilityMatrix Aᴴ Cᴴ N)ᴴ := by
      rw [← hdual, conjTranspose_conjTranspose]
    rw [hO, ← star_eq_zero, Matrix.star_mulVec, conjTranspose_conjTranspose]
    constructor
    · rintro h _ ⟨j, rfl⟩
      have hj := congrFun h j
      simpa [Matrix.vecMul, dotProduct, Matrix.col, mul_comm] using hj
    · intro h
      ext j
      have hj := h ⟨j, rfl⟩
      simpa [Matrix.vecMul, dotProduct, Matrix.col, mul_comm] using hj
  have hsat : ∀ N : ℕ, n ≤ N →
      LinearMap.ker (Ob N).mulVecLin = LinearMap.ker (Ob n).mulVecLin := by
    intro N hN
    ext x
    rw [hkerspan N x, hkerspan n x, hR.2.2.2.2.2.2.1 N hN]
  -- Outputs at all times vanish exactly on the kernel at the horizon `n`.
  have hall : ∀ d : Fin n → K,
      (∀ k : ℕ, C *ᵥ (A ^ k *ᵥ d) = 0) ↔ d ∈ LinearMap.ker (Ob n).mulVecLin := by
    intro d
    constructor
    · intro h
      rw [hker]
      exact fun k => h k
    · intro h k
      have h' : d ∈ LinearMap.ker (Ob (max n (k + 1))).mulVecLin := by
        rw [hsat _ (le_max_left _ _)]
        exact h
      rw [hker] at h'
      exact h' ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)⟩
  -- Part 1.
  have hinj : ∀ (N : ℕ) (u : ℕ → Fin m → K),
      Function.Injective (fun x : Fin n → K => fun k : Fin N => C *ᵥ traj u x k) ↔
        (Ob N).rank = n := by
    intro N u
    have key : ∀ x x' : Fin n → K,
        (fun k : Fin N => C *ᵥ traj u x k) = (fun k : Fin N => C *ᵥ traj u x' k) ↔
          x - x' ∈ LinearMap.ker (Ob N).mulVecLin := by
      intro x x'
      rw [hker, funext_iff]
      exact forall_congr' fun k => hout u x x' k
    rw [hrank, LinearMap.ker_eq_bot']
    constructor
    · intro h d hd
      have hd' : d - 0 ∈ LinearMap.ker (Ob N).mulVecLin := by
        rw [sub_zero]
        exact hd
      exact h ((key d 0).2 hd')
    · intro h x x' hxx'
      exact sub_eq_zero.mp (h _ ((key x x').1 hxx'))
  refine ⟨hinj, fun N => ?_, hdual, fun N => ?_, hsat, ?_, fun hr u => (hinj n u).2 hr, ?_⟩
  · ext x
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, hker]
    exact forall_congr' fun k => by rw [hout 0 x 0 k, sub_zero]
  · rw [hR.2.2.2.2.1 N, ← hdual, rank_conjTranspose]
  · constructor
    · intro hobs
      rw [hrank, LinearMap.ker_eq_bot']
      intro d hd
      exact hobs 0 d 0 fun k => (hout 0 d 0 k).2 (by rw [sub_zero]; exact (hall d).2 hd k)
    · intro hr u x x' hxx'
      have hd : x - x' ∈ LinearMap.ker (Ob n).mulVecLin :=
        (hall _).1 fun k => (hout u x x' k).1 (hxx' k)
      rw [(hrank n).1 hr, Submodule.mem_bot, sub_eq_zero] at hd
      exact hd
  · rw [← observabilityMatrix_transpose, rank_transpose]

end MathlibExt.Analysis.Control

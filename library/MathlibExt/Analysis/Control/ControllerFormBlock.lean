/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.ControlTheory.Realization.TransferMatrixFractions
public import MathlibExt.ControlTheory.TimeVarying.Discrete
public import MathlibExt.LinearAlgebra.LinearRecurrence.CompanionDynamics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AdjoinRoot
import MathlibExt.LinearAlgebra.Matrix.KroneckerRank

/-!
# The block controller form: characteristic polynomial, invertibility and controllability

For a monic polynomial `d` of degree `r`, the block controller form with `m` inputs has state
matrix `companionMatrix ⟨r, fun i => -d.coeff i⟩ ⊗ₖ 1` on the states `Fin r × Fin m`
(`MetaMathlibExt.LinearRecurrence.companionMatrix`) and input matrix with the identity as its last
block. This module proves:

* `charpoly_companionMatrix`: the companion matrix has characteristic polynomial `d`;
* `charpoly_eq_pow`: the block state matrix has characteristic polynomial `d ^ m`;
* `isUnit_scalar_sub_iff`: over `ℝ` or `ℂ`, with at least one input, `sI - A` is invertible at a
  complex point `s` exactly when `d` does not vanish there (and the clauses for no input);
* `exists_tvTraj_eq`: the pair is controllable, for every coefficient vector, in the steering sense
  of `ControlTheory.tvTraj` used by
  `MathlibExt.Analysis.Control.discrete_reachability_and_null_controllability`;
* `realization_of_natDegree_eq_zero`, `degree_sub_C_coeff_mul_lt` and
  `siso_realization_of_natDegree_eq_zero`: the degree-zero cases and the degree of the remainder in
  the scalar case;
* `not_observable_not_minimal_of_numerator_zero`: the construction need not be observable or
  minimal. With one input, one state and numerator `N = 0`, the output matrix is zero, two
  distinct initial states give the same outputs for every input, and the realization without
  states has the same transfer matrix.

The characteristic polynomial comes from Mathlib's `charpoly_leftMulMatrix` for the power basis of
`AdjoinRoot d`, whose multiplication matrix is the transpose of the companion matrix, and
`Matrix.det_kronecker`. Controllability is shown by steering each input coordinate through the
recurrence of `d` in `r` steps.

## References

* [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
  (author's PDF of the 2nd edition: Definition 5.1.5, p. 184; Lemma/Exercise 5.1.6,
  p. 185)][sontag1998mathematical], which states controllability and the characteristic
  polynomial for one input.
-/

public section

open Matrix
open scoped Polynomial Kronecker

namespace ControlTheory.ControllerForm

private theorem charpoly_kronecker_one {R : Type*} [CommRing R] {n k : Type*} [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] (M : Matrix n n R) :
    (M ⊗ₖ (1 : Matrix k k R)).charpoly = M.charpoly ^ Fintype.card k := by
  have h : (M ⊗ₖ (1 : Matrix k k R)).charmatrix = M.charmatrix ⊗ₖ (1 : Matrix k k R[X]) := by
    ext ⟨i, a⟩ ⟨j, b⟩ : 2
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [Matrix.kroneckerMap_apply, hij, hab]
  rw [Matrix.charpoly, h, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
  rfl

/-- **Characteristic polynomial of a companion matrix.** Let $K$ be a field, let $r$ be a natural
number, and let $d$ be a monic polynomial over $K$ of degree $r$, written
$d(s) = s^r + d_{r-1} s^{r-1} + \dots + d_1 s + d_0$. Let $A$ be the $r \times r$ matrix over $K$,
with rows and columns numbered from $0$ to $r - 1$, whose $(j, j + 1)$ entry is $1$ for
$j < r - 1$, whose last row is $(-d_0, \dots, -d_{r-1})$, and whose other entries are $0$. Then
$\det(sI - A) = d(s)$ as polynomials in $s$, where $I$ is the $r \times r$ identity matrix.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(author's PDF of the 2nd edition: §5.1, p. 183; Definition 5.1.5, p. 184; Lemma/Exercise 5.1.6,
p. 185)][sontag1998mathematical], for $r \ge 1$: over an arbitrary field, $A$ is the controller
form of Definition 5.1.5 built from the coefficients of $d$, and Lemma/Exercise 5.1.6 gives its
characteristic polynomial. The case $r = 0$ is derived here. -/
theorem charpoly_companionMatrix {K : Type*} [Field K] {r : ℕ} (d : K[X]) (hd : d.Monic)
    (hdr : d.natDegree = r) :
    (MetaMathlibExt.LinearRecurrence.companionMatrix
      (⟨r, fun i => -d.coeff i⟩ : LinearRecurrence K)).charpoly = d := by
  subst hdr
  have hd0 : d ≠ 0 := hd.ne_zero
  have key : MetaMathlibExt.LinearRecurrence.companionMatrix
      (⟨d.natDegree, fun i => -d.coeff i⟩ : LinearRecurrence K) =
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hd) (AdjoinRoot.root d))ᵀ := by
    ext i j
    have hbasis : AdjoinRoot.powerBasisAux' hd i = AdjoinRoot.root d ^ (i : ℕ) :=
      (AdjoinRoot.powerBasis' hd).basis_eq_pow i
    rw [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul,
      MetaMathlibExt.LinearRecurrence.companionMatrix_apply, hbasis, ← pow_succ',
      ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
      AdjoinRoot.modByMonicHom_mk]
    have hi_lt : (i : ℕ) < d.natDegree := i.isLt
    have hj_lt : (j : ℕ) < d.natDegree := j.isLt
    by_cases h : (i : ℕ) + 1 < d.natDegree
    · simp only [h, ↓reduceIte]
      rw [(Polynomial.modByMonic_eq_self_iff hd).mpr, Polynomial.coeff_X_pow]
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hd0]
      exact_mod_cast h
    · have hi : (i : ℕ) + 1 = d.natDegree := by omega
      have hlt : (Polynomial.X ^ d.natDegree - d).degree < d.degree :=
        Polynomial.degree_sub_lt_right
          (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hd0]) hd0
          (by rw [Polynomial.leadingCoeff_X_pow, hd.leadingCoeff])
      simp only [h, ↓reduceIte]
      rw [hi, (Polynomial.div_modByMonic_unique 1 (Polynomial.X ^ d.natDegree - d) hd
          ⟨by ring, hlt⟩).2]
      simp [Polynomial.coeff_X_pow, hj_lt.ne]
  have h1 := charpoly_leftMulMatrix (AdjoinRoot.powerBasis' hd)
  rw [AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hd0, hd.leadingCoeff, inv_one, map_one,
    mul_one] at h1
  rw [key, Matrix.charpoly_transpose]
  exact h1

/-- **Characteristic polynomial of the block controller form.** Let $K$ be a field, let $m$ and
$r$ be natural numbers, and let $d$ be a monic polynomial over $K$ of degree $r$, written
$d(s) = s^r + d_{r-1} s^{r-1} + \dots + d_1 s + d_0$. Index $rm$ coordinates by the pairs
$(j, a)$ with $0 \le j < r$ and $0 \le a < m$, in $r$ consecutive blocks of $m$ coordinates, and
write $I_m$ for the $m \times m$ identity matrix. Let $A$ be the $rm \times rm$ matrix over $K$
whose $(j, j')$ block is $I_m$ if $j < r - 1$ and $j' = j + 1$, is $-d_{j'} I_m$ if $j = r - 1$,
and is zero otherwise. Then $\det(sI - A) = d(s)^m$ as polynomials in $s$, where $I$ is the
$rm \times rm$ identity matrix.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(author's PDF of the 2nd edition: §5.1, p. 183; Definition 5.1.5, p. 184; Lemma/Exercise 5.1.6,
p. 185)][sontag1998mathematical]. Sontag states the case $m = 1$ with $r \ge 1$, over an arbitrary
field (Lemma/Exercise 5.1.6, p. 185, for the controller form of Definition 5.1.5); the case of
general $m$, and the case $r = 0$, are derived here. -/
theorem charpoly_eq_pow {K : Type*} [Field K] {m r : ℕ} (d : K[X]) (hd : d.Monic)
    (hdr : d.natDegree = r) :
    (MetaMathlibExt.LinearRecurrence.companionMatrix
      (⟨r, fun i => -d.coeff i⟩ : LinearRecurrence K) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) K)).charpoly = d ^ m := by
  rw [charpoly_kronecker_one, charpoly_companionMatrix d hd hdr, Fintype.card_fin]

/-- **Invertibility of $sI - A$ for the block controller form.** Let $\mathbb{K}$ be $\mathbb{R}$
or $\mathbb{C}$, let $m$ and $r$ be natural numbers, and let $d$ be a monic polynomial over
$\mathbb{K}$ of degree $r$, written $d(s) = s^r + d_{r-1} s^{r-1} + \dots + d_1 s + d_0$. Index
$rm$ coordinates by the pairs $(j, a)$ with $0 \le j < r$ and $0 \le a < m$, in $r$ consecutive
blocks of $m$ coordinates, write $I_m$ for the $m \times m$ identity matrix and $I$ for the
$rm \times rm$ one. Let $A$ be the $rm \times rm$ matrix over $\mathbb{K}$ whose $(j, j')$ block
is $I_m$ if $j < r - 1$ and $j' = j + 1$, is $-d_{j'} I_m$ if $j = r - 1$, and is zero otherwise.
Let $\varphi$ be the embedding of $\mathbb{K}$ into $\mathbb{C}$ given by
$\varphi(\xi) = \operatorname{Re} \xi + \operatorname{Im} \xi \cdot \mathrm{i}$, where
$\operatorname{Re}$ and $\operatorname{Im}$ are the real and imaginary parts and $\mathrm{i}$ is
the imaginary unit (the inclusion if $\mathbb{K} = \mathbb{R}$, the identity if
$\mathbb{K} = \mathbb{C}$). Write $A^\varphi$ for the complex matrix with entries
$\varphi(A_{kl})$, and $d^\varphi(s) = \sum_k \varphi(d_k) s^k$ for $s \in \mathbb{C}$, where
$d_k$ is the coefficient of $s^k$ in $d$.

If $m \ge 1$, then for every $s \in \mathbb{C}$ the complex matrix $sI - A^\varphi$ is invertible
if and only if $d^\varphi(s) \ne 0$. If $m = 0$, then there are no coordinates and, for every
$s \in \mathbb{C}$, the matrix $sI - A^\varphi$ is invertible, its determinant is $1$, and
$d^\varphi(s)^m = 1$.

Source: derived here. -/
theorem isUnit_scalar_sub_iff {K : Type*} [RCLike K] {m r : ℕ} (d : K[X]) (hd : d.Monic)
    (hdr : d.natDegree = r) :
    let A : Matrix (Fin r × Fin m) (Fin r × Fin m) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨r, fun i => -d.coeff i⟩ ⊗ₖ 1
    let φ : K → ℂ := RCLike.map K ℂ
    let ev : K[X] → ℂ → ℂ := fun f s => f.sum fun i x => φ x * s ^ i
    (1 ≤ m → ∀ s : ℂ, IsUnit (scalar (Fin r × Fin m) s - A.map φ) ↔ ev d s ≠ 0) ∧
    (m = 0 → Fintype.card (Fin r × Fin m) = 0 ∧ ∀ s : ℂ,
      IsUnit (scalar (Fin r × Fin m) s - A.map φ) ∧
        (scalar (Fin r × Fin m) s - A.map φ).det = 1 ∧ ev d s ^ m = 1) := by
  intro A φ ev
  let ψ : K →+* ℂ :=
    { toFun := φ
      map_one' := by simp [φ, RCLike.map_apply]
      map_mul' := fun x y => by
        apply Complex.ext <;> simp [φ, RCLike.map_apply, RCLike.mul_re, RCLike.mul_im]
      map_zero' := map_zero (RCLike.map K ℂ)
      map_add' := map_add (RCLike.map K ℂ) }
  have hdet (s : ℂ) : (scalar (Fin r × Fin m) s - A.map φ).det = ev d s ^ m := by
    have hA : A.map φ = A.map ψ := rfl
    rw [hA, ← Matrix.eval_charpoly, Matrix.charpoly_map, charpoly_eq_pow d hd hdr,
      Polynomial.map_pow, Polynomial.eval_pow, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    rfl
  refine ⟨fun hm s => ?_, fun hm => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, pow_ne_zero_iff (by omega)]
  · subst hm
    refine ⟨by simp, fun s => ⟨?_, Matrix.det_isEmpty, pow_zero _⟩⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]
    exact isUnit_one

/-- **The block controller form is controllable.** Let $K$ be a commutative ring, let $m$ and $r$
be natural numbers, and let $c_0, \dots, c_{r-1} \in K$. Index $rm$ coordinates by the pairs
$(j, a)$ with $0 \le j < r$ and $0 \le a < m$, in $r$ consecutive blocks of $m$ coordinates, and
write $I_m$ for the $m \times m$ identity matrix. Let $A$ be the $rm \times rm$ matrix over $K$
whose $(j, j')$ block is $I_m$ if $j < r - 1$ and $j' = j + 1$, is $c_{j'} I_m$ if $j = r - 1$,
and is zero otherwise, and let $B$ be the $rm \times m$ matrix whose last block is $I_m$ and whose
other blocks are zero. Then for all $v, w \in K^{rm}$ there are a number of steps $T \ge 0$ and
inputs $u_0, u_1, \ldots \in K^m$ such that the solution of $x_{t+1} = A x_t + B u_t$ with
$x_0 = v$ satisfies $x_T = w$.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(author's PDF of the 2nd edition: Theorem 2, p. 88; Definition 3.3.1, p. 92; §5.1, p. 183;
Definition 5.1.5, p. 184; Lemma/Exercise 5.1.6, p. 185)][sontag1998mathematical]. Sontag states
the case $m = 1$ with $r \ge 1$ over a field (Lemma/Exercise 5.1.6, p. 185, for the controller
form of Definition 5.1.5). There controllability is the rank condition of Definition 3.3.1, which
Theorem 2 shows to be the property above. The case of general $m$ over any commutative ring, and
the case $r = 0$, are derived here. -/
theorem exists_tvTraj_eq {K : Type*} [CommRing K] {m r : ℕ} (c : Fin r → K) :
    let A : Matrix (Fin r × Fin m) (Fin r × Fin m) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨r, c⟩ ⊗ₖ 1
    let B : Matrix (Fin r × Fin m) (Fin m) K :=
      Matrix.of fun i b => if (i.1 : ℕ) + 1 = r ∧ i.2 = b then 1 else 0
    ∀ v w : Fin r × Fin m → K, ∃ (T : ℕ) (u : ℕ → Fin m → K),
      ControlTheory.tvTraj (fun _ => A) (fun _ => B) u v T = w := by
  intro A B v w
  let y : Fin m → ℕ → K := fun a k =>
    if h : k < r then v (⟨k, h⟩, a) else if h' : k - r < r then w (⟨k - r, h'⟩, a) else 0
  let u : ℕ → Fin m → K := fun t a => y a (t + r) - ∑ j : Fin r, c j * y a (t + j)
  have key : ∀ t ≤ r, ControlTheory.tvTraj (fun _ => A) (fun _ => B) u v t =
      fun x => y x.2 (t + x.1) := by
    intro t
    induction t with
    | zero =>
      intro _
      funext ⟨i, a⟩
      simp [ControlTheory.tvTraj, y]
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      funext ⟨i, a⟩
      simp only [ControlTheory.tvTraj, ih', Pi.add_apply]
      have hA : (A *ᵥ fun x : Fin r × Fin m => y x.2 (t + x.1)) (i, a) =
          (MetaMathlibExt.LinearRecurrence.companionMatrix ⟨r, c⟩ *ᵥ
            fun k : Fin r => y a (t + k)) i :=
        congrFun (Matrix.kronecker_one_project _ _ a) i
      have hB : (B *ᵥ u t) (i, a) = if (i : ℕ) + 1 = r then u t a else 0 := by
        by_cases hi : (i : ℕ) + 1 = r <;> simp [B, Matrix.mulVec, dotProduct, hi]
      rw [hA, MetaMathlibExt.LinearRecurrence.companionMatrix_mulVec, hB]
      change (if h : (i : ℕ) + 1 < r then y a (t + (i + 1)) else
          ∑ j : Fin r, c j * y a (t + j)) + _ = _
      by_cases h1 : (i : ℕ) + 1 < r
      · have h2 : ¬((i : ℕ) + 1 = r) := by omega
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceIte, add_zero]
        congr 1
        omega
      · have h2 : (i : ℕ) + 1 = r := by omega
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceIte, u]
        rw [show t + 1 + (i : ℕ) = t + r by omega]
        ring
  refine ⟨r, u, ?_⟩
  rw [key r le_rfl]
  funext ⟨i, a⟩
  simp [y]

/-- **The block controller form for a denominator of degree zero.** Let $K$ be a field, let $p$
and $m$ be natural numbers, let $D$ be a $p \times m$ matrix over $K$, let $d$ be a monic
polynomial over $K$ of degree $0$, let $N$ be a $p \times m$ matrix of polynomials over $K$ whose
entries have degree less than $0$ (the zero polynomial has degree $-\infty$), and let $G$ be the
$p \times m$ matrix of rational functions over $K$ with entries $G_{kl} = D_{kl} + N_{kl} / d$.
Let $A$, $B$ and $C$ be the $0 \times 0$, $0 \times m$ and $p \times 0$ matrices, write $I$ for the
$0 \times 0$ identity matrix and $\operatorname{adj}$ for the adjugate matrix, and let
$C(sI - A)^{-1}B + D$ be the $p \times m$ matrix of rational functions in the indeterminate $s$
whose $(k, l)$ entry is
$\bigl((C \operatorname{adj}(sI - A) B)_{kl} + D_{kl} \det(sI - A)\bigr) / \det(sI - A)$. Then
$d = 1$, $N = 0$, $G = D$ (the entries of $G$ are the constants $D_{kl}$), there are no state
coordinates, $C(sI - A)^{-1}B + D = G$, and $Cx + Du = Du$ for every state $x$ and every input
$u \in K^m$.

Source: derived here. -/
theorem realization_of_natDegree_eq_zero {K : Type*} [Field K] {p m : ℕ}
    (D : Matrix (Fin p) (Fin m) K) (d : K[X]) (hd : d.Monic) (hdr : d.natDegree = 0)
    (N : Matrix (Fin p) (Fin m) K[X]) (hN : ∀ a b, (N a b).degree < 0)
    (G : Matrix (Fin p) (Fin m) (RatFunc K))
    (hG : ∀ a b, G a b = algebraMap K (RatFunc K) (D a b) +
      algebraMap K[X] (RatFunc K) (N a b) / algebraMap K[X] (RatFunc K) d) :
    let A : Matrix (Fin 0 × Fin m) (Fin 0 × Fin m) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨0, fun i => -d.coeff i⟩ ⊗ₖ 1
    let B : Matrix (Fin 0 × Fin m) (Fin m) K :=
      Matrix.of fun i b => if (i.1 : ℕ) + 1 = 0 ∧ i.2 = b then 1 else 0
    let C : Matrix (Fin p) (Fin 0 × Fin m) K := Matrix.of fun c j => (N c j.2).coeff j.1
    d = 1 ∧ N = 0 ∧ G = D.map (algebraMap K (RatFunc K)) ∧
      Fintype.card (Fin 0 × Fin m) = 0 ∧
      ControlTheory.RatMatrix.rationalTransferMatrix A B C D = G ∧
      ∀ (x : Fin 0 × Fin m → K) (u : Fin m → K), C *ᵥ x + D *ᵥ u = D *ᵥ u := by
  intro A B C
  have hd1 : d = 1 := Polynomial.eq_one_of_monic_natDegree_zero hd hdr
  have hN0 : N = 0 := Matrix.ext fun a b => by
    have h : (N a b).degree < 0 := by exact_mod_cast hN a b
    exact Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp h)
  have hG' : G = D.map (algebraMap K (RatFunc K)) := by
    ext a b
    simp [hG, hd1, hN0]
  refine ⟨hd1, hN0, hG', by simp, ?_, ?_⟩
  · rw [hG']
    ext a b
    have h := ControlTheory.RatMatrix.rationalTransferMatrix_apply_mul_charpoly A B C D a b
    simpa [Matrix.charpoly, Matrix.det_isEmpty, Matrix.mul_apply] using h
  · intro x u
    have hC : C = 0 := by
      ext c j
      exact j.1.elim0
    simp [hC]

/-- **Zero numerator: indistinguishable initial states and a realization without states.** Let
$K$ be a field, let $p$ be a natural number, let $D$ be a $p \times 1$ matrix over $K$, let
$d_0 \in K$, and let $d(s) = s + d_0$, a monic polynomial of degree $1$. Take the block controller
form of $G = D + N / d$ with one input, one state and the numerator $N = 0$, the $p \times 1$ zero
matrix of polynomials: the state matrix is the $1 \times 1$ matrix $A = (-d_0)$, the input matrix
is the $1 \times 1$ matrix $B = (1)$, and the output matrix $C$ is the $p \times 1$ matrix whose
entries are the constant coefficients of the entries of $N$. Write $x_t$ for the state at time
$t \in \mathbb{N}$ of the system $x_{t+1} = A x_t + B u_t$, for inputs $u_0, u_1, \ldots \in K$
and an initial state $x_0 \in K$, and $y_t = C x_t + D u_t$ for its output. For a realization with
a $k \times k$ state matrix $A'$, input matrix $B'$, output matrix $C'$ and the matrix $D$, write
$I$ for the $k \times k$ identity matrix, $\operatorname{adj}$ for the adjugate matrix, and
$C'(sI - A')^{-1}B' + D$ for its transfer matrix: the $p \times 1$ matrix of rational functions in
the indeterminate $s$ whose $(i, 1)$ entry is
$\bigl((C' \operatorname{adj}(sI - A') B')_{i1} + D_{i1} \det(sI - A')\bigr) / \det(sI - A')$.

Then $C = 0$; there are two distinct initial states from which, for every input sequence, the
outputs $y_t$ agree at every time $t$; and the transfer matrix of this one-state realization and
that of the realization of $D$ with no state (the $0 \times 0$ state matrix, the $0 \times 1$
input matrix, the $p \times 0$ output matrix and $D$) are both the constant matrix $D$.

Source: derived here. -/
theorem not_observable_not_minimal_of_numerator_zero {K : Type*} [Field K] {p : ℕ}
    (D : Matrix (Fin p) (Fin 1) K) (d₀ : K) :
    let A : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨1, fun _ => -d₀⟩ ⊗ₖ 1
    let B : Matrix (Fin 1 × Fin 1) (Fin 1) K :=
      Matrix.of fun i b => if (i.1 : ℕ) + 1 = 1 ∧ i.2 = b then 1 else 0
    let C : Matrix (Fin p) (Fin 1 × Fin 1) K :=
      Matrix.of fun c j => ((0 : Matrix (Fin p) (Fin 1) K[X]) c j.2).coeff j.1
    C = 0 ∧
      (∃ v w : Fin 1 × Fin 1 → K, v ≠ w ∧ ∀ (u : ℕ → Fin 1 → K) (t : ℕ),
        C *ᵥ ControlTheory.tvTraj (fun _ => A) (fun _ => B) u v t + D *ᵥ u t =
          C *ᵥ ControlTheory.tvTraj (fun _ => A) (fun _ => B) u w t + D *ᵥ u t) ∧
      ControlTheory.RatMatrix.rationalTransferMatrix A B C D = D.map (algebraMap K (RatFunc K)) ∧
      ControlTheory.RatMatrix.rationalTransferMatrix (0 : Matrix (Fin 0) (Fin 0) K) 0 0 D =
        D.map (algebraMap K (RatFunc K)) := by
  intro A B C
  have hC : C = 0 := by
    ext c j
    simp [C]
  refine ⟨hC, ⟨0, fun _ => 1, fun h => by simpa using congrFun h (0, 0), fun u t => by simp [hC]⟩,
    ?_, ?_⟩
  · ext a b
    have h := ControlTheory.RatMatrix.rationalTransferMatrix_apply_mul_charpoly A B C D a b
    rw [hC] at h ⊢
    have hne := RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero
    rw [← mul_left_inj' hne, h]
    simp
  · ext a b
    have h := ControlTheory.RatMatrix.rationalTransferMatrix_apply_mul_charpoly
      (0 : Matrix (Fin 0) (Fin 0) K) (0 : Matrix (Fin 0) (Fin 1) K) (0 : Matrix (Fin p) (Fin 0) K)
      D a b
    simpa [Matrix.charpoly, Matrix.det_isEmpty, Matrix.mul_apply] using h

/-- **Degree of the remainder in the scalar controller form.** Let $R$ be a ring and let $n$ be a
natural number. Here the natural degree of a polynomial is the largest exponent with a nonzero
coefficient, and $0$ for the zero polynomial. Let $q$ be a monic polynomial over $R$ of natural
degree $n$ (over the zero ring the zero polynomial is monic, of natural degree $0$), let $\pi$ be
a polynomial over $R$ of natural degree at most $n$, and let $\delta$ be the coefficient of $s^n$
in $\pi$. Then $\pi - \delta q$ has degree strictly less than $n$, where the degree of the zero
polynomial is $-\infty$, so that the zero polynomial satisfies this bound for every $n$.

Source: derived here. -/
theorem degree_sub_C_coeff_mul_lt {R : Type*} [Ring R] {n : ℕ} (q : R[X]) (hq : q.Monic)
    (hqn : q.natDegree = n) (π : R[X]) (hπ : π.natDegree ≤ n) :
    (π - Polynomial.C (π.coeff n) * q).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  obtain hk | rfl := hk.lt_or_eq
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k), mul_zero, sub_zero]
  · rw [← hqn, hq.coeff_natDegree, mul_one, sub_self]

/-- **The scalar controller form for a denominator of degree zero.** Let $K$ be a field, let $q$
be a monic polynomial over $K$ of degree $0$, let $\pi$ be a polynomial over $K$ of degree at most
$0$, and let $\delta$ be the coefficient of $s^0$ in $\pi$. Let $A$, $b$ and $c$ be the
$0 \times 0$, $0 \times 1$ and $1 \times 0$ matrices, write $I$ for the $0 \times 0$ identity
matrix and $\operatorname{adj}$ for the adjugate matrix, and let $c(sI - A)^{-1}b + \delta$ be the
$1 \times 1$ matrix whose entry is the rational function
$\bigl(c \operatorname{adj}(sI - A) b + \delta \det(sI - A)\bigr) / \det(sI - A)$ in the
indeterminate $s$. Then $q = 1$, $\pi$ is the constant polynomial $\delta$, and
$c(sI - A)^{-1}b + \delta$ is the $1 \times 1$ matrix with entry $\pi / q$.

Source: derived here. -/
theorem siso_realization_of_natDegree_eq_zero {K : Type*} [Field K] (q : K[X]) (hq : q.Monic)
    (hq0 : q.natDegree = 0) (π : K[X]) (hπ : π.natDegree ≤ 0) :
    let δ := π.coeff 0
    let ρ := π - Polynomial.C δ * q
    let A : Matrix (Fin 0) (Fin 0) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨0, fun i => -q.coeff i⟩
    let b : Matrix (Fin 0) (Fin 1) K := Matrix.of fun i _ => if (i : ℕ) + 1 = 0 then 1 else 0
    let c : Matrix (Fin 1) (Fin 0) K := Matrix.of fun _ j => ρ.coeff j
    q = 1 ∧ π = Polynomial.C δ ∧
      ControlTheory.RatMatrix.rationalTransferMatrix A b c (Matrix.of fun _ _ => δ) =
        Matrix.of (fun _ _ => algebraMap K[X] (RatFunc K) π / algebraMap K[X] (RatFunc K) q) := by
  intro δ ρ A b c
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq hq0
  have hπC : π = Polynomial.C δ := Polynomial.eq_C_of_natDegree_le_zero hπ
  refine ⟨hq1, hπC, ?_⟩
  ext i j
  have h := ControlTheory.RatMatrix.rationalTransferMatrix_apply_mul_charpoly A b c
    (Matrix.of fun _ _ => δ) i j
  rw [hq1, hπC]
  simpa [Matrix.charpoly, Matrix.det_isEmpty, Matrix.mul_apply] using h

end ControlTheory.ControllerForm

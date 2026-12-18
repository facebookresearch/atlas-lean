/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.Analysis.ExponentialStability
import MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations

/-!
# Observer-based stabilization: the separation principle

The plant `ẋ = A x + B u`, `y = C x`, with `A ∈ ℝ^{n×n}`, `B ∈ ℝ^{n×m}` and `C ∈ ℝ^{p×n}`, is
closed with the observer-based controller `ż = (A + L C + B F) z - L y`, `u = F z`, for given gains
`F ∈ ℝ^{m×n}` and `L ∈ ℝ^{n×p}`. The closed loop is the linear system on `(x, z)` with matrix
`M = [[A, B F], [-L C, A + L C + B F]]`, and the coordinates `(x, z - x)` make it block upper
triangular, with diagonal blocks `A + B F` and `A + L C`. So the characteristic polynomial of `M`
is the product of theirs, and `M` is Hurwitz (or convergent) exactly when `A + B F` and `A + L C`
both are: a condition on `F` alone and a condition on `L` alone.

## Main results

* `MathlibExt.Analysis.Control.separation_principle`: the closed-loop matrix, its block
  triangular form, its characteristic polynomial and eigenvalues, and the stability of the closed
  loop in continuous and in discrete time.

## References

* [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
  Texts in Applied Mathematics 6, Springer, 1998 (Section 7.2, proof that Property 3 implies
  Property 2 in Theorem 32, pp. 324–325)][sontag1998mathematical]
-/

public section

open Filter Matrix
open scoped Topology

namespace MathlibExt.Analysis.Control

/-- The right-hand side of the observer-based closed loop is multiplication by its matrix. -/
private theorem closedLoop_mulVec {n m p R : Type*} [Fintype n] [Fintype m] [Fintype p]
    [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (F : Matrix m n R)
    (L : Matrix n p R) (x z : n → R) :
    fromBlocks A (B * F) (-(L * C)) (A + L * C + B * F) *ᵥ Sum.elim x z =
      Sum.elim (A *ᵥ x + B *ᵥ (F *ᵥ z)) ((A + L * C + B * F) *ᵥ z - L *ᵥ (C *ᵥ x)) := by
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, mulVec_mulVec,
    neg_add_eq_sub]

/-- The change of coordinates `[[I, 0], [-I, I]]` sends `(x, z)` to `(x, z - x)`. -/
private theorem coordChange_mulVec {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (x z : n → R) :
    (fromBlocks 1 0 (-1) 1 : Matrix (n ⊕ n) (n ⊕ n) R) *ᵥ Sum.elim x z = Sum.elim x (z - x) := by
  simp [fromBlocks_mulVec, neg_mulVec, neg_add_eq_sub]

private theorem coordChange_mul_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    (fromBlocks 1 0 (-1) 1 : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 1 0 1 1 = 1 := by
  simp [fromBlocks_multiply]

private theorem coordChange_inv_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    (fromBlocks 1 0 1 1 : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 1 0 (-1) 1 = 1 := by
  simp [fromBlocks_multiply]

/-- In the coordinates `(x, z - x)` the closed-loop matrix is block upper triangular. -/
private theorem coordChange_conj {n m p R : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (F : Matrix m n R) (L : Matrix n p R) :
    (fromBlocks 1 0 (-1) 1 : Matrix (n ⊕ n) (n ⊕ n) R) *
        fromBlocks A (B * F) (-(L * C)) (A + L * C + B * F) * fromBlocks 1 0 1 1 =
      fromBlocks (A + B * F) (B * F) 0 (A + L * C) := by
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
  congr 1 <;> abel

/-- The characteristic polynomial of the closed loop is the product of those of its diagonal
blocks in the coordinates `(x, z - x)`. -/
private theorem closedLoop_charpoly {n m p R : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (F : Matrix m n R) (L : Matrix n p R) :
    (fromBlocks A (B * F) (-(L * C)) (A + L * C + B * F)).charpoly =
      (A + B * F).charpoly * (A + L * C).charpoly := by
  let T : (Matrix (n ⊕ n) (n ⊕ n) R)ˣ :=
    ⟨fromBlocks 1 0 (-1) 1, fromBlocks 1 0 1 1, coordChange_mul_inv, coordChange_inv_mul⟩
  have hinv : (T : Matrix (n ⊕ n) (n ⊕ n) R)⁻¹ = fromBlocks 1 0 1 1 :=
    inv_eq_right_inv coordChange_mul_inv
  rw [← charpoly_units_conj T (fromBlocks A (B * F) (-(L * C)) (A + L * C + B * F)), hinv]
  exact (congrArg charpoly (coordChange_conj A B C F L)).trans (charpoly_fromBlocks_zero₂₁ _ _ _)

/-- The complex eigenvalues of the closed loop are those of `A + B F` and those of `A + L C`. -/
private theorem closedLoop_spectrum {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (F : Matrix m n ℝ)
    (L : Matrix n p ℝ) :
    spectrum ℂ ((fromBlocks A (B * F) (-(L * C)) (A + L * C + B * F)).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((A + B * F).map (algebraMap ℝ ℂ)) ∪
        spectrum ℂ ((A + L * C).map (algebraMap ℝ ℂ)) := by
  ext s
  simp only [Set.mem_union, mem_spectrum_iff_isRoot_charpoly, charpoly_map, closedLoop_charpoly,
    Polynomial.map_mul, Polynomial.root_mul]

/-- For a Hurwitz matrix `M`: the bound `‖e^{t M} w‖ ≤ κ e^{-α t} ‖w‖`, and every solution on
`t > 0` of `ẇ = M w` tends to `0`. -/
private theorem isHurwitz_decay {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHurwitz) :
    (∃ κ α : ℝ, 0 < κ ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ w : ι → ℝ,
      ‖NormedSpace.exp (t • M) *ᵥ w‖ ≤ κ * Real.exp (-(α * t)) * ‖w‖) ∧
    ∀ w : ℝ → ι → ℝ, (∀ t : ℝ, 0 < t → HasDerivAt w (M *ᵥ w t) t) → Tendsto w atTop (𝓝 0) := by
  obtain ⟨h₁, h₂, -⟩ := ExponentialStabilityWanted.isHurwitz_iff_exponential_stability M
    (normSeminorm ℝ (ι → ℝ)) fun v hv => norm_eq_zero.1 hv
  have hdecay := h₁.1 hM
  refine ⟨by simpa using hdecay, fun w hw => ?_⟩
  have hshift : Tendsto (fun s : ℝ => w (s + 1)) atTop (𝓝 0) :=
    h₂.1 hdecay (fun s => w (s + 1)) fun s hs =>
      ((hw (s + 1) (by linarith)).comp_add_const s 1).hasDerivWithinAt
  simpa [Function.comp_def] using
    hshift.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)

open scoped Matrix.Norms.Operator in
/-- For a convergent matrix `M`: the bound `‖M^k w‖ ≤ κ r^k ‖w‖` with `r < 1`, and every solution
of `w(k + 1) = M w(k)` tends to `0`. -/
private theorem convergent_decay {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ s ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖s‖ < 1) :
    (∃ κ r : ℝ, 0 < κ ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ∀ w : ι → ℝ,
      ‖(M ^ k) *ᵥ w‖ ≤ κ * r ^ k * ‖w‖) ∧
    ∀ w : ℕ → ι → ℝ, (∀ k : ℕ, w (k + 1) = M *ᵥ w k) → Tendsto w atTop (𝓝 0) := by
  obtain ⟨h₁, h₂, h₃, -⟩ :=
    ExponentialStabilityLinearDifferenceEquations.exponential_stability_linear_difference_equations
      M (normSeminorm ℝ (Matrix ι ι ℝ)) fun B hB => norm_eq_zero.1 hB
  have hmap : M.map (RCLike.map ℝ ℂ) = M.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  have hexp := h₁.1 fun μ hμ => hM μ (by rw [← hmap, ← spectrum_toLin']; exact hμ.mem_spectrum)
  obtain ⟨κ, r, hκ, hr0, hr1, hpow⟩ := hexp
  refine ⟨⟨κ, r, hκ, hr0, hr1, fun k w => (linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg w))⟩, h₃.1 (h₂.1 ⟨κ, r, hκ, hr0, hr1, hpow⟩)⟩

/-- **Observer-based stabilization: the separation principle.** Let $n$, $m$ and $p$ be finite
sets indexing the coordinates of the state, the input and the output (any of them may be empty),
so that states lie in $\mathbb{R}^n$, inputs in $\mathbb{R}^m$ and outputs in $\mathbb{R}^p$.
Let $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$ and
$C \in \mathbb{R}^{p \times n}$, and let $F \in \mathbb{R}^{m \times n}$ and
$L \in \mathbb{R}^{n \times p}$ be arbitrary gains: no reachability, observability or pole
placement is assumed. Close the loop of the plant $\dot x = A x + B u$, $y = C x$ with the
observer-based controller $\dot z = (A + L C + B F) z - L y$, $u = F z$ (in discrete time, the
next value replaces each derivative). Write $(x, z) \in \mathbb{R}^{n \sqcup n}$ for the vector
whose first block of coordinates is $x$ and whose second is $z$, and let

$$M = \begin{pmatrix} A & B F \\ -L C & A + L C + B F \end{pmatrix}, \qquad
T = \begin{pmatrix} I & 0 \\ -I & I \end{pmatrix}$$

be the block matrices on $\mathbb{R}^{n \sqcup n}$. Then:
1. For all $x, z \in \mathbb{R}^n$, $M (x, z) = (A x + B F z,\ (A + L C + B F) z - L C x)$,
   which is the right-hand side of the closed loop with $u = F z$ and $y = C x$: the closed loop
   is the linear system on $(x, z)$ with matrix $M$. Moreover $T (x, z) = (x, e)$ with
   $e = z - x$, $T$ is invertible, and
   $T M T^{-1} = \begin{pmatrix} A + B F & B F \\ 0 & A + L C \end{pmatrix}$.
2. The characteristic polynomial of $M$ is
   $\det(sI - M) = \det(sI - A - B F) \cdot \det(sI - A - L C)$. The complex eigenvalues of $M$
   (the spectrum of $M$ viewed as a complex matrix) are those of $A + B F$ together with those
   of $A + L C$: as sets, the spectrum of $M$ is the union of theirs, and with algebraic
   multiplicities, the multiset of complex roots of the characteristic polynomial of $M$ is the
   sum of theirs.
3. $M$ is Hurwitz (every complex eigenvalue has negative real part) if and only if $A + B F$ and
   $A + L C$ both are; and $M$ is convergent (every complex eigenvalue has modulus less than $1$)
   if and only if $A + B F$ and $A + L C$ both are.
   If $A + B F$ and $A + L C$ are both Hurwitz, the origin is exponentially stable: there are
   $\kappa > 0$ and $\alpha > 0$ with $\|e^{t M} w\| \le \kappa e^{-\alpha t} \|w\|$ for every
   $t \ge 0$ and every $w \in \mathbb{R}^{n \sqcup n}$, where $e^{t M}$ is the matrix
   exponential; and every closed-loop solution tends to $0$: if $x, z : \mathbb{R} \to \mathbb{R}^n$
   satisfy $\dot x(t) = A x(t) + B F z(t)$ and $\dot z(t) = (A + L C + B F) z(t) - L C x(t)$ at
   every $t > 0$ (nothing is assumed at $t \le 0$), then $x(t) \to 0$ and $z(t) \to 0$ as
   $t \to \infty$.
   If $A + B F$ and $A + L C$ are both convergent, the origin is exponentially stable: there are
   $\kappa > 0$ and $0 \le r < 1$ with $\|M^k w\| \le \kappa r^k \|w\|$ for every $k \in \mathbb{N}$
   and every $w$; and if $x, z : \mathbb{N} \to \mathbb{R}^n$ satisfy
   $x(k + 1) = A x(k) + B F z(k)$ and $z(k + 1) = (A + L C + B F) z(k) - L C x(k)$ for every
   $k$, then $x(k) \to 0$ and $z(k) \to 0$ as $k \to \infty$.

Vectors carry the sup norm. For the controller $u = -K z$ with an observer gain written $-L$,
apply this with $F = -K$ and with $-L$ in place of $L$: the diagonal blocks $A + B F$ and
$A + L C$ then read $A - B K$ and $A - L C$.

The source writes $M$ and $M = T^{-1} \begin{pmatrix} A + B F & B F \\ 0 & A + L C \end{pmatrix} T$,
in continuous and in discrete time, and concludes that the closed loop is asymptotically stable
when $A + B F$ and $A + L C$ are both Hurwitz (resp. both convergent). The rest is derived here:
the action of $T$ on $(x, z)$, the characteristic polynomial and the eigenvalues, the two
equivalences and the exponential bounds.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998 (Section 7.2, proof that Property 3
implies Property 2 in Theorem 32, pp. 324–325)][sontag1998mathematical]. -/
theorem separation_principle {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (F : Matrix m n ℝ)
    (L : Matrix n p ℝ) :
    let M := fromBlocks A (B * F) (-(L * C)) (A + L * C + B * F)
    let T : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 (-1) 1
    (∀ x z : n → ℝ, M *ᵥ Sum.elim x z =
      Sum.elim (A *ᵥ x + B *ᵥ (F *ᵥ z)) ((A + L * C + B * F) *ᵥ z - L *ᵥ (C *ᵥ x))) ∧
    (∀ x z : n → ℝ, T *ᵥ Sum.elim x z = Sum.elim x (z - x)) ∧
    IsUnit T ∧ T * M * T⁻¹ = fromBlocks (A + B * F) (B * F) 0 (A + L * C) ∧
    M.charpoly = (A + B * F).charpoly * (A + L * C).charpoly ∧
    spectrum ℂ (M.map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((A + B * F).map (algebraMap ℝ ℂ)) ∪
        spectrum ℂ ((A + L * C).map (algebraMap ℝ ℂ)) ∧
    M.charpoly.aroots ℂ = (A + B * F).charpoly.aroots ℂ + (A + L * C).charpoly.aroots ℂ ∧
    (M.IsHurwitz ↔ (A + B * F).IsHurwitz ∧ (A + L * C).IsHurwitz) ∧
    ((∀ s ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖s‖ < 1) ↔
      (∀ s ∈ spectrum ℂ ((A + B * F).map (algebraMap ℝ ℂ)), ‖s‖ < 1) ∧
        ∀ s ∈ spectrum ℂ ((A + L * C).map (algebraMap ℝ ℂ)), ‖s‖ < 1) ∧
    ((A + B * F).IsHurwitz → (A + L * C).IsHurwitz →
      (∃ κ α : ℝ, 0 < κ ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ w : n ⊕ n → ℝ,
        ‖NormedSpace.exp (t • M) *ᵥ w‖ ≤ κ * Real.exp (-(α * t)) * ‖w‖) ∧
      ∀ x z : ℝ → n → ℝ,
        (∀ t : ℝ, 0 < t → HasDerivAt x (A *ᵥ x t + B *ᵥ (F *ᵥ z t)) t) →
        (∀ t : ℝ, 0 < t → HasDerivAt z ((A + L * C + B * F) *ᵥ z t - L *ᵥ (C *ᵥ x t)) t) →
        Tendsto x atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0)) ∧
    ((∀ s ∈ spectrum ℂ ((A + B * F).map (algebraMap ℝ ℂ)), ‖s‖ < 1) →
      (∀ s ∈ spectrum ℂ ((A + L * C).map (algebraMap ℝ ℂ)), ‖s‖ < 1) →
      (∃ κ r : ℝ, 0 < κ ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ∀ w : n ⊕ n → ℝ,
        ‖(M ^ k) *ᵥ w‖ ≤ κ * r ^ k * ‖w‖) ∧
      ∀ x z : ℕ → n → ℝ,
        (∀ k : ℕ, x (k + 1) = A *ᵥ x k + B *ᵥ (F *ᵥ z k)) →
        (∀ k : ℕ, z (k + 1) = (A + L * C + B * F) *ᵥ z k - L *ᵥ (C *ᵥ x k)) →
        Tendsto x atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0)) := by
  intro M T
  have hfield : ∀ x z : n → ℝ, M *ᵥ Sum.elim x z =
      Sum.elim (A *ᵥ x + B *ᵥ (F *ᵥ z)) ((A + L * C + B * F) *ᵥ z - L *ᵥ (C *ᵥ x)) :=
    closedLoop_mulVec A B C F L
  have hchar : M.charpoly = (A + B * F).charpoly * (A + L * C).charpoly :=
    closedLoop_charpoly A B C F L
  have hspec : spectrum ℂ (M.map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((A + B * F).map (algebraMap ℝ ℂ)) ∪
        spectrum ℂ ((A + L * C).map (algebraMap ℝ ℂ)) :=
    closedLoop_spectrum A B C F L
  have hHurwitz : M.IsHurwitz ↔ (A + B * F).IsHurwitz ∧ (A + L * C).IsHurwitz := by
    simp only [IsHurwitz, hspec, Set.forall_mem_union]
  have hconv : (∀ s ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖s‖ < 1) ↔
      (∀ s ∈ spectrum ℂ ((A + B * F).map (algebraMap ℝ ℂ)), ‖s‖ < 1) ∧
        ∀ s ∈ spectrum ℂ ((A + L * C).map (algebraMap ℝ ℂ)), ‖s‖ < 1 := by
    rw [hspec, Set.forall_mem_union]
  have hTinv : T⁻¹ = fromBlocks 1 0 1 1 := inv_eq_right_inv coordChange_mul_inv
  refine ⟨hfield, coordChange_mulVec, ⟨⟨T, fromBlocks 1 0 1 1, coordChange_mul_inv,
    coordChange_inv_mul⟩, rfl⟩, hTinv ▸ coordChange_conj A B C F L, hchar, hspec, ?_, hHurwitz,
    hconv, ?_, ?_⟩
  · rw [hchar, Polynomial.aroots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero]
  · intro hF hL
    obtain ⟨hbound, hsol⟩ := isHurwitz_decay (hHurwitz.2 ⟨hF, hL⟩)
    refine ⟨hbound, fun x z hx hz => ?_⟩
    let w : ℝ → n ⊕ n → ℝ := fun t => Sum.elim (x t) (z t)
    have hw : ∀ t : ℝ, 0 < t → HasDerivAt w (M *ᵥ w t) t := by
      intro t ht
      rw [show M *ᵥ w t = _ from hfield (x t) (z t)]
      refine hasDerivAt_pi.2 ?_
      rintro (i | i)
      · exact hasDerivAt_pi.1 (hx t ht) i
      · exact hasDerivAt_pi.1 (hz t ht) i
    have hlim := hsol w hw
    exact ⟨tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 hlim (Sum.inl i),
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 hlim (Sum.inr i)⟩
  · intro hF hL
    obtain ⟨hbound, hsol⟩ := convergent_decay (hconv.2 ⟨hF, hL⟩)
    refine ⟨hbound, fun x z hx hz => ?_⟩
    let w : ℕ → n ⊕ n → ℝ := fun k => Sum.elim (x k) (z k)
    have hw : ∀ k : ℕ, w (k + 1) = M *ᵥ w k := fun k => by
      change Sum.elim (x (k + 1)) (z (k + 1)) = M *ᵥ Sum.elim (x k) (z k)
      rw [hx, hz, hfield]
    have hlim := hsol w hw
    exact ⟨tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 hlim (Sum.inl i),
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 hlim (Sum.inr i)⟩

end MathlibExt.Analysis.Control

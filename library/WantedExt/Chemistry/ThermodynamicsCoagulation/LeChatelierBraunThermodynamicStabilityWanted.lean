/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Hessian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The Le Chatelier–Braun convex-analytic thermodynamic stability theorem -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open Matrix Filter Topology

/-- **The Le Chatelier–Braun theorem (constrained and relaxed responses).** Let $k, m \ge 1$, let
$U \subseteq \mathbb{R}^{k+m}$ be open, and let $\Phi : \mathbb{R}^{k+m} \to \mathbb{R}$ be $C^2$ on
$U$ with positive definite Hessian matrix $\nabla^2 \Phi(x)$ at every $x \in U$; the Hessian
matrix has $(i, j)$ entry
$\frac{d}{ds}\big|_{s=0} \frac{d}{dt}\big|_{t=0} \Phi(x + s e_i + t e_j)$ for the standard basis
$e_1, \dots, e_{k+m}$. Write $x = (x_1, x_2)$ with $x_1 \in \mathbb{R}^k$ the first $k$
coordinates and $x_2 \in \mathbb{R}^m$ the last $m$, $y = \nabla \Phi(x) = (y_1, y_2)$ for the
conjugate intensities, and

$$\nabla^2 \Phi(x) = H = \begin{pmatrix} A & B \\ B^{\mathsf T} & C \end{pmatrix}$$

with $A$ the upper-left $k \times k$ block, $B$ the upper-right $k \times m$ block and $C$ the
lower-right $m \times m$ block. Let $S = A - B C^{-1} B^{\mathsf T}$. Then at every $x \in U$:

1. *constrained response:* the map $u \mapsto \partial_{x_1} \Phi(u, x_2)$ on $\mathbb{R}^k$, at
   the fixed value $x_2$, has a left inverse near $x_1$ that is differentiable at
   $\partial_{x_1} \Phi(x)$ with derivative the matrix $A^{-1}$; that is,
   $(\partial x_1 / \partial y_1)_{x_2} = A^{-1}$;
2. *relaxed response:* the gradient map $z \mapsto \nabla \Phi(z)$ has a left inverse near $x$
   that is differentiable at $\nabla \Phi(x)$ with derivative the matrix $H^{-1}$, and the
   upper-left $k \times k$ block of $H^{-1}$ is $S^{-1}$, so that
   $(\partial x_1 / \partial y_1)_{y_2} = S^{-1}$;
3. $A^{-1}$ and $S$ are positive definite, and $S^{-1} - A^{-1}$ and $A - S$ are positive
   semidefinite;
4. $A^{-1} = S^{-1}$ if and only if $B = 0$, and $S = A$ if and only if $B = 0$.

Here a left inverse near a point $p$ of a map $F$ is a map $g$ with $g(F(u)) = u$ for all $u$
near $p$.

Sources: T. Fujimoto, H. Hisamatsu and R. R. Ranade, *The Schur complements and the Le
Chatelier–Braun principle*, Kagawa University Economic Review 77 (2004), no. 3, 389–397,
https://kagawa-u.repo.nii.ac.jp/records/8119, Sec. 3, Theorem 1 (the Duncan identity, p. 391) and
Theorem 2 (the Banachiewicz formula for the inverse of a block matrix through a Schur complement,
p. 392), and Sec. 4, p. 393. For an invertible matrix with an invertible diagonal block, Theorem 2
there gives the corresponding diagonal block of the inverse as the inverse of the Schur complement
of the other diagonal block, and Theorem 1 writes the inverse of a principal submatrix as the
matching block of the full inverse minus a correction term, which Sec. 4 there reads as the exact Le
Chatelier–Braun shift between the two equilibria; Sec. 4 also notes that the Le Chatelier principle
is usually proved from the positive definiteness of the Hessian at equilibrium. The theorem for
positive definite Hessians is not stated in the sources read here; it is a target to prove. The
cited sources read here do not state the positive definite setting, the left inverses and their
derivatives in items 1 and 2, the definiteness claims of item 3 or the equivalences of item 4; they
are part of the statement to prove. -/
public theorem_wanted leChatelierBraun_schur_complement {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (U : Set (Fin (k + m) → ℝ)) (hU : IsOpen U) (Φ : (Fin (k + m) → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (MetaMathlibExt.hessianMatrix Φ x).PosDef)
    (x : Fin (k + m) → ℝ) (hx : x ∈ U) :
    let H₀ := MetaMathlibExt.hessianMatrix Φ x
    let H : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
      H₀.reindex finSumFinEquiv.symm finSumFinEquiv.symm
    let A := H.toBlocks₁₁
    let B := H.toBlocks₁₂
    let C := H.toBlocks₂₂
    let S := A - B * C⁻¹ * Bᵀ
    let grad : (Fin (k + m) → ℝ) → Fin (k + m) → ℝ := fun z i => fderiv ℝ Φ z (Pi.single i 1)
    let x₁ : Fin k → ℝ := fun i => x (Fin.castAdd m i)
    let x₂ : Fin m → ℝ := fun j => x (Fin.natAdd k j)
    let F₁ : (Fin k → ℝ) → Fin k → ℝ := fun u i => grad (Fin.append u x₂) (Fin.castAdd m i)
    (∃ g : (Fin k → ℝ) → Fin k → ℝ, (∀ᶠ u in 𝓝 x₁, g (F₁ u) = u) ∧
      ∃ L : (Fin k → ℝ) →L[ℝ] Fin k → ℝ, HasFDerivAt g L (F₁ x₁) ∧ ∀ v, L v = A⁻¹ *ᵥ v) ∧
    (∃ G : (Fin (k + m) → ℝ) → Fin (k + m) → ℝ, (∀ᶠ z in 𝓝 x, G (grad z) = z) ∧
      ∃ L : (Fin (k + m) → ℝ) →L[ℝ] Fin (k + m) → ℝ,
        HasFDerivAt G L (grad x) ∧ ∀ v, L v = H₀⁻¹ *ᵥ v) ∧
    (H⁻¹).toBlocks₁₁ = S⁻¹ ∧
    (A⁻¹).PosDef ∧ (S⁻¹ - A⁻¹).PosSemidef ∧ S.PosDef ∧ (A - S).PosSemidef ∧
    (A⁻¹ = S⁻¹ ↔ B = 0) ∧ (S = A ↔ B = 0)

/-- **The Le Chatelier–Braun theorem, scalar gap.** Let $m \ge 1$, let
$U \subseteq \mathbb{R}^{1+m}$ be open, and let $\Phi : \mathbb{R}^{1+m} \to \mathbb{R}$ be $C^2$ on
$U$ with positive definite Hessian matrix at every point of $U$ (the Hessian matrix has $(i, j)$
entry $\frac{d}{ds}\big|_{s=0} \frac{d}{dt}\big|_{t=0} \Phi(x + s e_i + t e_j)$). At $x \in U$
write the Hessian matrix as
$H = \begin{pmatrix} \alpha & B \\ B^{\mathsf T} & C \end{pmatrix}$ with $\alpha = H_{11}$, $B$ a
row of length $m$ and $C$ the lower-right $m \times m$ block, and let $s = B C^{-1} B^{\mathsf T}$.
Then $\alpha > 0$, $0 \le s < \alpha$, and

$$(H^{-1})_{11} - \alpha^{-1} = \frac{s}{\alpha(\alpha - s)} \ge 0 ,$$

the gap between the relaxed response $(\partial x_1 / \partial y_1)_{y_2} = (H^{-1})_{11}$ and the
constrained response $(\partial x_1 / \partial y_1)_{x_2} = \alpha^{-1}$.

Sources: T. Fujimoto, H. Hisamatsu and R. R. Ranade, *The Schur complements and the Le
Chatelier–Braun principle*, Kagawa University Economic Review 77 (2004), no. 3, 389–397,
https://kagawa-u.repo.nii.ac.jp/records/8119, Sec. 3, Theorem 1 (the Duncan identity, p. 391) and
Theorem 2 (the Banachiewicz block inverse, p. 392), for invertible matrices in general. The theorem
for positive definite Hessians is not stated in the sources read here; it is a target to prove. The
cited sources read here do not state the case of a one-dimensional first block, the bounds
$0 \le s < \alpha$ or the explicit formula for the gap; they are part of the statement to prove. -/
public theorem_wanted leChatelierBraun_scalar_gap {m : ℕ} (hm : 1 ≤ m)
    (U : Set (Fin (1 + m) → ℝ)) (hU : IsOpen U) (Φ : (Fin (1 + m) → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (MetaMathlibExt.hessianMatrix Φ x).PosDef)
    (x : Fin (1 + m) → ℝ) (hx : x ∈ U) :
    let H : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      (MetaMathlibExt.hessianMatrix Φ x).reindex finSumFinEquiv.symm finSumFinEquiv.symm
    let α := H (Sum.inl 0) (Sum.inl 0)
    let B := H.toBlocks₁₂
    let C := H.toBlocks₂₂
    let s := (B * C⁻¹ * Bᵀ) 0 0
    0 < α ∧ 0 ≤ s ∧ s < α ∧ H⁻¹ (Sum.inl 0) (Sum.inl 0) - α⁻¹ = s / (α * (α - s)) ∧
      0 ≤ s / (α * (α - s))

/-- **The Le Chatelier–Samuelson principle (nested constraints).** Let $m \ge 1$, let
$U \subseteq \mathbb{R}^{1+m}$ be open, and let $\Phi : \mathbb{R}^{1+m} \to \mathbb{R}$ be $C^2$ on
$U$ with positive definite Hessian matrix $H$ at every point of $U$ (with $(i, j)$ entry
$\frac{d}{ds}\big|_{s=0} \frac{d}{dt}\big|_{t=0} \Phi(x + s e_i + t e_j)$). Index the coordinates by
$1$ (the distinguished variable) and $2, \dots, m + 1$. For a set $J \subseteq \{2, \dots, m + 1\}$
let $F_J = \{1\} \cup (\{2, \dots, m + 1\} \setminus J)$ be the variables left free when $x_j$ is
held fixed for $j \in J$, and let the response

$$\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_J = \bigl((H_J)^{-1}\bigr)_{11}$$

be the $(1, 1)$ entry of the inverse of the matrix $H_J$ that agrees with $H$ on the entries with
both indices in $F_J$ and with the identity matrix elsewhere. Then at every $x \in U$,
$(\partial x_1 / \partial y_1)_{\varnothing}$ is the $(1, 1)$ entry of $H^{-1}$,
$(\partial x_1 / \partial y_1)_{\{2, \dots, m + 1\}} = H_{11}^{-1}$, and for $J \subseteq J'$,

$$\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_{J'} \le
\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_J
\quad\text{and}\quad \Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_{J'} > 0 .$$

Sources: T. Fujimoto, H. Hisamatsu and R. R. Ranade, *The Schur complements and the Le
Chatelier–Braun principle*, Kagawa University Economic Review 77 (2004), no. 3, 389–397,
https://kagawa-u.repo.nii.ac.jp/records/8119, Sec. 3, Corollary 4 (p. 393), which states the nested
monotonicity of inverses of principal submatrices for M-matrices, and Remark 2 (p. 396), which
observes that for other matrices the effect of fixing several variables at once need not be the sum
of the effects predicted one at a time. The nested principle for positive definite Hessians is not
stated in the sources read here; it is a target to prove. The cited sources read here do not state
the positive definite case, the matrices $H_J$ or the inequalities between the responses; they are
part of the statement to prove. -/
public theorem_wanted leChatelierSamuelson_nested_constraints {m : ℕ} (hm : 1 ≤ m)
    (U : Set (Fin (1 + m) → ℝ)) (hU : IsOpen U) (Φ : (Fin (1 + m) → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (MetaMathlibExt.hessianMatrix Φ x).PosDef)
    (x : Fin (1 + m) → ℝ) (hx : x ∈ U) :
    let H : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      (MetaMathlibExt.hessianMatrix Φ x).reindex finSumFinEquiv.symm finSumFinEquiv.symm
    let free : Finset (Fin m) → Fin 1 ⊕ Fin m → Bool := fun J =>
      Sum.elim (fun _ => true) (fun j => !decide (j ∈ J))
    let HJ : Finset (Fin m) → Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fun J =>
      Matrix.of fun i j => if (free J i && free J j) = true then H i j else if i = j then 1 else 0
    let resp : Finset (Fin m) → ℝ := fun J => (HJ J)⁻¹ (Sum.inl 0) (Sum.inl 0)
    resp ∅ = H⁻¹ (Sum.inl 0) (Sum.inl 0) ∧
    resp Finset.univ = (H (Sum.inl 0) (Sum.inl 0))⁻¹ ∧
    ∀ J J' : Finset (Fin m), J ⊆ J' → resp J' ≤ resp J ∧ 0 < resp J'

end WantedExt.Chemistry.ThermodynamicsCoagulation

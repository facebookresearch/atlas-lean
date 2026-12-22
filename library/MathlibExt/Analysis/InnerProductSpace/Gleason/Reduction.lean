/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Zayn Blore

Adapted from `CsdLean4/Mathlib/Analysis/InnerProductSpace/Gleason/Reduction.lean` of
https://github.com/zblore/csd-lean4 at revision 1cd5cbe8aa660f1611cf5705a19b37bd3596df2c.
Changes: module paths and the namespace moved under `MathlibExt`; documentation edited.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.Gleason.FrameFunction

/-!
# Gleason's theorem, finite-dimensional: the reduction to the core lemma on `S²`

The frame function and its real restrictions (`Gleason/ProjectionPackage.lean`), the complex
reduction (`Gleason/FrameFunction.lean`) and the descent (`Gleason/Descent.lean`) reduce
Gleason's theorem for `ℂᴺ`, `N ≥ 3`, to one statement about the real sphere `S² ⊂ ℝ³`. That
statement is proved in `Gleason/General.lean`; `Gleason/Core.lean` joins the two into the
theorem.

* `CoreLemma` — **Gleason's core lemma, as a proposition:** every nonnegative frame function on `S²`
  is the restriction of a symmetric quadratic form. Gleason proved it with spherical harmonics
  (1957, §2); Cooke–Keane–Moran (1985) and Richman–Bridges (1999) proved it with elementary geometry
  of great circles (not read; unverified). It is not proved in this file: the elementary proof is
  `Gleason/Sphere.lean` through `Gleason/General.lean` (`frameFunction_regular_sphere`), and
  `Gleason/Core.lean` supplies it here as `coreLemma`.
* `ProjectionPackage.gleason_representation_of_core` — **Gleason's theorem from the core
  lemma:** for `N ≥ 3`, every projection package on `ℂᴺ` is `P ↦ Re Tr(ρ P)` for a unique density
  matrix `ρ`. The chain: A2 restricts the frame function to every completely real `3`-space
  (`isFrameFunction_realRestrict`); the core lemma makes each restriction a quadratic form;
  `isRealPlaneRegular_of_triples` transports that to every completely real plane;
  `exists_isHermitian_of_isRealPlaneRegular` produces the Hermitian matrix; the descent
  (`existsUnique_density_of_frame_quadratic`) makes it the unique density matrix.

This file on its own claims nothing: the theorem's only hypothesis beyond `N ≥ 3` is `CoreLemma`,
stated as a proposition so that the dependency is visible in the statement itself. The
unconditional theorem is `ProjectionPackage.gleason_representation` in `Gleason/Core.lean`.

## Source

Gleason 1957, *J. Math. Mech.* **6**, 885; Cooke, Keane, Moran 1985, *Math. Proc. Cambridge Philos.
Soc.* **98**, 117 (not read; unverified); Richman, Bridges 1999, *J. Funct. Anal.* **162**, 287
(not read; unverified).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace MathlibExt.Analysis.Gleason

/-- **Statement of Gleason's core lemma.** The proposition that for every real number $W$ and every
function $f : \mathbb{R}^3 \to \mathbb{R}$ with $f(b_1) + f(b_2) + f(b_3) = W$ for every orthonormal
basis $(b_1, b_2, b_3)$ of $\mathbb{R}^3$ and $f(x) \ge 0$ for every unit vector $x$, there is a
real symmetric $3 \times 3$ matrix $A$ with $f(x) = x^{\mathsf T} A x$ for every unit vector
$x \in \mathbb{R}^3$.

This definition only states the lemma; its proof is a separate result of the development.

Source: A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6
(1957), 885-893, Theorem 2.8. -/
def CoreLemma : Prop :=
  ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (W : ℝ), IsFrameFunction ℝ f W →
    (∀ x, ‖x‖ = 1 → 0 ≤ f x) →
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ ∀ x, ‖x‖ = 1 → f x = ⇑x ⬝ᵥ (A *ᵥ ⇑x)

variable {N : ℕ}

/-- **Gleason's theorem for $\mathbb{C}^N$ from the core lemma.** Assume Gleason's core lemma: for
every real number $W$ and every function $f : \mathbb{R}^3 \to \mathbb{R}$ with
$f(b_1) + f(b_2) + f(b_3) = W$ for every orthonormal basis $(b_1, b_2, b_3)$ of $\mathbb{R}^3$ and
$f(x) \ge 0$ for every unit vector $x$, there is a real symmetric $3 \times 3$ matrix $A$ with
$f(x) = x^{\mathsf T} A x$ for every unit vector $x \in \mathbb{R}^3$. Let $N \ge 3$ be a natural
number and $p$ a projection package on $\mathbb{C}^N$: a function $p$ from $N \times N$ complex
matrices to $\mathbb{R}$ with $p(P) \ge 0$ for every orthogonal projection $P$ (a matrix with
$P^2 = P$ and $P^* = P$, where $P^*$ is the conjugate transpose), $p(I) = 1$ for the identity matrix
$I$, and $p(P + Q) = p(P) + p(Q)$ for all orthogonal projections $P$, $Q$ with $PQ = 0$. Then there
is exactly one $N \times N$ complex matrix $\rho$ that is positive semidefinite (Hermitian, with
$v^* \rho v \ge 0$ for every $v \in \mathbb{C}^N$), has $\operatorname{tr} \rho = 1$, and satisfies
$p(P) = \operatorname{Re} \operatorname{tr}(\rho P)$ for every orthogonal projection $P$.

Source: A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6
(1957), 885-893, Theorems 3.5 and 4.1, in the finite-dimensional complex case, from Theorem 2.8;
the uniqueness is derived here. -/
theorem ProjectionPackage.gleason_representation_of_core (hcore : CoreLemma) (hN : 3 ≤ N)
    (OP : ProjectionPackage N) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ P, IsStarProjection P → OP.p P = ((ρ * P).trace).re := by
  have hreg : IsRealPlaneRegular OP.frame :=
    OP.isRealPlaneRegular_of_triples hN fun e he =>
      hcore (OP.realRestrict e) _ (OP.isFrameFunction_realRestrict he)
        fun x hx => OP.realRestrict_nonneg he hx
  obtain ⟨A, hA, hf⟩ := OP.exists_isHermitian_of_isRealPlaneRegular hreg
  exact OP.existsUnique_density_of_frame_quadratic hA hf

end MathlibExt.Analysis.Gleason

end

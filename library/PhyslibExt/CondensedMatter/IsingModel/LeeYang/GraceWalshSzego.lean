/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangAsano
import MathlibExt.Combinatorics.GraceWalshSzego.Coincidence

/-!
# The Grace–Walsh–Szegő coincidence theorem on a centred disc

A symmetric multi-affine polynomial with a zero in an open polydisc has a diagonal zero there.

## i. Overview

We use the multi-affine condition of the Lee–Yang development on the evaluation
map of a multivariate polynomial. Symmetry under renaming makes this map invariant
under permuting coordinates. Applying the finite-block lemma to the entire index
set gives the desired diagonal zero.

## ii. Key results

- `MathlibExt.Combinatorics.grace_walsh_szego_disc` gives the coincidence theorem
  on an open disc centred at zero.

## iii. Table of contents

- A. The coincidence theorem

## iv. References

- [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§6.4, Lemma 6.43, p. 175)][pemantle2024acsv]
-/

namespace MathlibExt.Combinatorics

/-! ## A. The coincidence theorem -/

/-- **Grace–Walsh–Szegő coincidence theorem on a centred disc.** Let $d \ge 1$ be an integer,
$R > 0$ a real number and $Q \in \mathbb{C}[z_1, \dots, z_d]$ a complex polynomial in $d$
variables. Suppose that $Q$ is symmetric, meaning that permuting its variables does not change
it, and multi-affine, meaning that for each $j$, once the variables other than $z_j$ are fixed,
what remains is a function $a + b z_j$ of $z_j$ with $a, b \in \mathbb{C}$; for a polynomial,
this says that no variable occurs in a monomial with an exponent above $1$. If $Q$ vanishes at
a point $(w_1, \dots, w_d) \in \mathbb{C}^d$ with $|w_j| < R$ for all $j$, then its diagonal
restriction $t \mapsto Q(t, t, \dots, t)$ vanishes at some $t \in \mathbb{C}$ with $|t| < R$.

This is the open-disc case of the coincidence theorem; other circular regions are not covered.

The dimension premise `_hd` is retained from the task. The proof works also for an
empty index set since all assignments then agree and the disc contains zero.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§6.4, Lemma 6.43, p. 175)][pemantle2024acsv], stated there for symmetric multi-affine polynomials,
with no condition on $d$ or $R$. -/
public theorem grace_walsh_szego_disc (d : ℕ) (_hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (Q : MvPolynomial (Fin d) ℂ) (hQ : Q.IsSymmetric)
    (hQaff : StatMech.LeeYang.IsMultiAffine fun z : Fin d → ℂ => MvPolynomial.eval z Q)
    (hzero : ∃ w : Fin d → ℂ, (∀ j, ‖w j‖ < R) ∧ MvPolynomial.eval w Q = 0) :
    ∃ x : ℂ, ‖x‖ < R ∧ MvPolynomial.eval (fun _ => x) Q = 0 := by
  obtain ⟨w, hw, hz⟩ := hzero
  let f := fun z : Fin d → ℂ => MvPolynomial.eval z Q
  have hsym (e : Equiv.Perm (Fin d)) (z : Fin d → ℂ) : f (z ∘ e) = f z := by
    dsimp only [f]
    rw [← MvPolynomial.eval_rename, hQ e]
  obtain ⟨x, hx, h⟩ := GraceWalshSzego.block_zero f hsym hQaff hR hw hz Finset.univ
  have hfill : GraceWalshSzego.fill Finset.univ w x = fun _ => x := by
    funext j
    simp [GraceWalshSzego.fill]
  rw [hfill] at h
  exact ⟨x, hx, h⟩

end MathlibExt.Combinatorics

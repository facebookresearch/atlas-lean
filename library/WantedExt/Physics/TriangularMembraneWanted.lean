/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace WantedExt.Physics

open Real

/-- On the triangle $0 < y < x < \pi$, write $S_{pq}(x,y)=\sin(px)\sin(qy)$ for positive
integers $p,q$. Both types of mode vanish along $y=0$ and $x=\pi$. The choice of boundary
condition on the diagonal determines the sign.

* For Dirichlet data ($\mathrm{neumann}=\mathrm{false}$), take $S_{pq}-S_{qp}$ with $p\ne q$.
  This difference vanishes on the diagonal.
* For Neumann data ($\mathrm{neumann}=\mathrm{true}$), take $S_{pq}+S_{qp}$, allowing $p=q$.
  Its derivative in the outward unit normal direction $(-1,1)/\sqrt{2}$ vanishes there.

Each such mode takes a nonzero value at some interior point and satisfies
$-\Delta u=(p^2+q^2)u$. Any finite real linear combination with the same boundary
condition and a common eigenvalue satisfies that equation and the same boundary conditions.
Unless it vanishes identically on the triangle, it is again an eigenfunction.

Source: [V. Ivrii, *Partial Differential Equations* (§13.3.2, Example 13.3.1, (13.3.1),
p. 373, and Example 13.3.2(a)–(b), p. 379)][ivrii2021pde]. -/
theorem_wanted triangularMembrane_modes (neumann : Bool) :
    let admissible (p q : ℕ) := 0 < p ∧ 0 < q ∧ (neumann = false → p ≠ q)
    let product (p q : ℕ) (x y : ℝ) := sin (p * x) * sin (q * y)
    let mode (p q : ℕ) (x y : ℝ) :=
      if neumann then product p q x y + product q p x y
      else product p q x y - product q p x y
    let eigenvalue (p q : ℕ) := (p : ℝ) ^ 2 + (q : ℝ) ^ 2
    let solves (μ : ℝ) (u : ℝ → ℝ → ℝ) :=
      (∀ x y : ℝ, 0 < y → y < x → x < π →
        ∃ a b : ℝ, HasDerivAt (deriv fun s => u s y) a x ∧
          HasDerivAt (deriv (u x)) b y ∧ -(a + b) = μ * u x y) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) π, u r 0 = 0 ∧ u π r = 0) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) π,
        if neumann then HasDerivAt (fun t => u (r - t / √2) (r + t / √2)) 0 0
        else u r r = 0)
    (∀ p q : ℕ, admissible p q →
      solves (eigenvalue p q) (mode p q) ∧
        ∃ x y : ℝ, 0 < y ∧ y < x ∧ x < π ∧ mode p q x y ≠ 0) ∧
    (∀ (μ : ℝ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
      (∀ i ∈ s, admissible i.1 i.2 ∧ eigenvalue i.1 i.2 = μ) →
      solves μ (fun x y => ∑ i ∈ s, c i * mode i.1 i.2 x y))

end WantedExt.Physics

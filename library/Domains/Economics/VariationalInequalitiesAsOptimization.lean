/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Convex.FenchelMoreau
import Domains.Economics.FenchelYoung

/-!
# Variational inequalities as optimization

For a proper lower semicontinuous convex extended-real function on Euclidean space,
the Fenchel–Young gap is nonnegative on the effective domain and vanishes exactly at
solutions of the variational inequality. A solution exists exactly when a zero minimum
is attained; when a solution exists, the solutions are precisely the minimizers.
The proof applies the Fenchel–Young inequality and its equality case, then uses order
properties of a nonnegative function.

## Main results

`WantedExt.Economics.VariationalInequalitiesAsOptimizationWanted.variationalInequality_optimization`
  takes an extended-real function `f` on `EuclideanSpace ℝ (Fin n)` that is never `⊥`, is
  finite somewhere, has convex epigraph and is lower semicontinuous, and any map `F` from the
  effective domain of `f` to `EuclideanSpace ℝ (Fin n)`. It gives nonnegativity of the gap
  `φ`, `φ v = 0` exactly at solutions of the variational inequality, existence of a solution
  exactly when a zero minimum of `φ` is attained, and, when a solution exists, the solutions
  are precisely the minimizers of `φ`.

## References

A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium*, Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 3, Proposition 2, (3.12)–(3.13), page 39.
-/

@[expose] public section

namespace WantedExt.Economics.VariationalInequalitiesAsOptimizationWanted

open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.FenchelMoreau

/-- **Variational inequalities as optimization.** Let $f : \mathbb{R}^n \to [-\infty,\infty]$
be proper, lower semicontinuous and convex: $f$ is nowhere $-\infty$ (`hf_not_bot`), finite
somewhere (`hf_not_top`), and its real-threshold epigraph is convex (`hf_convex`). Let $F$
map the effective domain $\operatorname{dom} f = \{v : f(v) \ne +\infty\}$ into $\mathbb{R}^n$,
represented by the domain subtype. Put
$\varphi(v) = f(v) + f^*(-F(v)) + v \cdot F(v)$, with all arithmetic in `EReal` and
$f^*(w)$ represented by `fenchelConj f (innerSL ℝ w)`.

Then $\varphi(v) \ge 0$ on the effective domain, and $-F(v) \in \partial f(v)$ if and only if
$\varphi(v) = 0$. Subgradient membership means
$f(v) + (-F(v)) \cdot (u-v) \le f(u)$ for every $u \in \mathbb{R}^n$ (`solves`). A solution
exists exactly when the minimum of $\varphi$ is attained with value zero. When a solution
exists, the solutions are precisely the minimizers of $\varphi$ over the effective domain;
`IsMinOn φ Set.univ v` means $\varphi(v) \le \varphi(u)$ for every domain point $u$.

Source: A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium*, Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 3, Proposition 2, (3.12)–(3.13), page 39. -/
public theorem variationalInequality_optimization {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EReal)
    (hf_not_bot : ∀ x, f x ≠ ⊥)
    (hf_not_top : ∃ x, f x ≠ ⊤)
    (hf_convex : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f)
    (F : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤} → EuclideanSpace ℝ (Fin n)) :
    let φ : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤} → EReal := fun v =>
      f v + fenchelConj f (innerSL ℝ (-F v)) +
        ((⟪(v : EuclideanSpace ℝ (Fin n)), F v⟫_ℝ : ℝ) : EReal)
    let solves : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤} → Prop := fun v =>
      ∀ u : EuclideanSpace ℝ (Fin n),
        f v + ((⟪-F v, u - (v : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : EReal) ≤ f u
    (∀ v, (0 : EReal) ≤ φ v) ∧
      (∀ v, solves v ↔ φ v = 0) ∧
      ((∃ v, solves v) ↔ ∃ v, φ v = 0 ∧ IsMinOn φ Set.univ v) ∧
      ((∃ v, solves v) → ∀ v, solves v ↔ IsMinOn φ Set.univ v)
    := by
  let φ : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤} → EReal := fun v =>
    f v + fenchelConj f (innerSL ℝ (-F v)) +
      ((⟪(v : EuclideanSpace ℝ (Fin n)), F v⟫_ℝ : ℝ) : EReal)
  let solves : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤} → Prop := fun v =>
    ∀ u : EuclideanSpace ℝ (Fin n),
      f v + ((⟪-F v, u - (v : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : EReal) ≤ f u
  change (∀ v, (0 : EReal) ≤ φ v) ∧ (∀ v, solves v ↔ φ v = 0) ∧
    ((∃ v, solves v) ↔ ∃ v, φ v = 0 ∧ IsMinOn φ Set.univ v) ∧
    ((∃ v, solves v) → ∀ v, solves v ↔ IsMinOn φ Set.univ v)
  have hpoint (v : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤}) :
      (0 : EReal) ≤ φ v ∧ (solves v ↔ φ v = 0) := by
    have h := Domains.Economics.FenchelYoung.fenchelYoung_inequality_eq_iff
      f hf_not_bot hf_not_top hf_convex hf_lsc v (-F v) v.property
    simpa only [φ, solves, inner_neg_right, EReal.coe_neg, sub_eq_add_neg, neg_neg] using
      And.intro h.1 h.2.symm
  have hmin (v : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤}) (hv : φ v = 0) :
      IsMinOn φ Set.univ v := by
    rw [isMinOn_univ_iff]
    intro u
    rw [hv]
    exact (hpoint u).1
  refine ⟨fun v => (hpoint v).1, fun v => (hpoint v).2, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨v, hv⟩
    have hz := (hpoint v).2.mp hv
    exact ⟨v, hz, hmin v hz⟩
  · rintro ⟨v, hv, _⟩
    exact ⟨v, (hpoint v).2.mpr hv⟩
  · rintro ⟨u, hu⟩ v
    refine ⟨fun hv => hmin v ((hpoint v).2.mp hv), fun hv => ?_⟩
    apply (hpoint v).2.mpr
    apply le_antisymm _ (hpoint v).1
    simpa only [(hpoint u).2.mp hu] using (isMinOn_univ_iff.mp hv) u

end WantedExt.Economics.VariationalInequalitiesAsOptimizationWanted

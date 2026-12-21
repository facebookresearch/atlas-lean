/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.RateDistance.SquareAPI
public import MathlibExt.Combinatorics.SimpleGraph.SpectralBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A mixing inequality for left and right Cayley operators

`SpectralExpander.abs_indicator_dotProduct_mulVec_sub_le` is the expander mixing lemma for two
indicator vectors. The local testability proof needs the bilinear form of the Cayley operator on
arbitrary nonnegative functions with values up to `2 r` (numbers of disputed edges at a vertex);
splitting such functions into indicators of level sets would lose a factor `r` in the error term.
This file applies the vector form `SpectralExpander.dotProduct_mulVec_le_of_isSpectralBound` to
Cayley operators.

* `SymmGen.IsExpander.sum_mul_sum_gen_mul_le_add`: the same bound for the Cayley operator
  $(M v)(g) = \sum_i v(g_i g)$ of a `λ`-expander, with `d = r` and `c = λ r`, through
  `SymmGen.isExpander_iff_isSpectralBound`.
* `SymmGen.IsExpander.sum_mul_sum_mul_gen_le_add`: the same bound for right multiplication
  $\sum_j v(g g_j)$, by the substitution `g ↦ g⁻¹` and the inverse-label involution.

## References

* N. Alon and F. R. K. Chung, *Explicit construction of linear sized tolerant networks*,
  Discrete Mathematics 72 (1988), 15-19 (the expander mixing lemma).
* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929; the inequality replaces the use of Proposition 2.16 in the proof of
  Proposition 4.9.
-/

open Finset Matrix

namespace MathlibExt.Combinatorics.GoodLTC.SymmGen

open SpectralExpander

variable {G : Type*} [Group G] [Fintype G] {r : ℕ} {S : SymmGen G r}

/-- **Mixing inequality for left multiplication.** Let $G$ be a finite group and $(g_i)_{i < r}$,
with $r > 0$, a labelled symmetric generating family of $G$ that is a $\lambda$-expander, with
$\lambda > 0$. Then for all $u, v : G \to \mathbb{R}$,

$$\sum_{g \in G} u(g) \sum_{i < r} v(g_i g)
\le \frac{r}{|G|} \Bigl(\sum_{g \in G} u(g)\Bigr) \Bigl(\sum_{g \in G} v(g)\Bigr)
+ \frac{\lambda r}{2} \sum_{g \in G} \bigl(u(g)^2 + v(g)^2\bigr).$$ -/
theorem IsExpander.sum_mul_sum_gen_mul_le_add {lam : ℝ} (hS : S.IsExpander lam) (hlam : 0 < lam)
    (hr : 0 < r) (u v : G → ℝ) :
    ∑ g, u g * ∑ i, v (S.gen i * g) ≤
      r * (∑ g, u g) * (∑ g, v g) / Fintype.card G +
        lam * r * (∑ g, u g ^ 2 + ∑ g, v g ^ 2) / 2 := by
  classical
  have h := dotProduct_mulVec_le_of_isSpectralBound (mul_pos hlam (by exact_mod_cast hr))
    S.cayleyMatrix_mulVec_one ((S.isExpander_iff_isSpectralBound lam).1 hS) u v
  simpa only [dotProduct, cayleyMatrix_mulVec, sq] using h

/-- **Mixing inequality for right multiplication.** Let $G$ be a finite group and $(g_i)_{i < r}$,
with $r > 0$, a labelled symmetric generating family of $G$ that is a $\lambda$-expander, with
$\lambda > 0$. Then for all $u, v : G \to \mathbb{R}$,

$$\sum_{g \in G} u(g) \sum_{j < r} v(g g_j)
\le \frac{r}{|G|} \Bigl(\sum_{g \in G} u(g)\Bigr) \Bigl(\sum_{g \in G} v(g)\Bigr)
+ \frac{\lambda r}{2} \sum_{g \in G} \bigl(u(g)^2 + v(g)^2\bigr).$$ -/
theorem IsExpander.sum_mul_sum_mul_gen_le_add {lam : ℝ} (hS : S.IsExpander lam) (hlam : 0 < lam)
    (hr : 0 < r) (u v : G → ℝ) :
    ∑ g, u g * ∑ j, v (g * S.gen j) ≤
      r * (∑ g, u g) * (∑ g, v g) / Fintype.card G +
        lam * r * (∑ g, u g ^ 2 + ∑ g, v g ^ 2) / 2 := by
  have h := hS.sum_mul_sum_gen_mul_le_add hlam hr (fun g => u g⁻¹) (fun g => v g⁻¹)
  have e1 : ∀ f : G → ℝ, ∑ g, f g⁻¹ = ∑ g, f g := fun f => Equiv.sum_comp (Equiv.inv G) f
  simp only [e1 u, e1 v, e1 (fun g => u g ^ 2), e1 (fun g => v g ^ 2)] at h
  convert h using 1
  rw [← e1]
  refine sum_congr rfl fun g _ => ?_
  congr 1
  rw [← Equiv.sum_comp (Function.Involutive.toPerm S.invLabel S.invLabel_invLabel)]
  refine sum_congr rfl fun j _ => ?_
  simp only [_root_.mul_inv_rev]
  exact congrArg (fun x => v (g⁻¹ * x)) (S.gen_invLabel j)

end MathlibExt.Combinatorics.GoodLTC.SymmGen

end

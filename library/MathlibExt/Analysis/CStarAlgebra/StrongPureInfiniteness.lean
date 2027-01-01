/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.Corner
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Strong pure infiniteness via two-corner diagonalization

The diagonal and off-diagonal errors use the same two witnesses in a possibly
nonunital complex C⋆-algebra.
-/

@[expose] public section

namespace CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- For five elements of a possibly nonunital complex C⋆-algebra and real tolerances
$\varepsilon,\tau$, the pair $s,t$ gives the three estimates
$\lVert s^*as-a\rVert < \varepsilon$, $\lVert t^*bt-b\rVert < \varepsilon$ and
$\lVert s^*ct\rVert < \tau$ simultaneously.

Source: E. Kirchberg and A. Sierakowski, *Filling families and strong pure infiniteness*,
Münster J. Math., [accepted manuscript](https://www.uni-muenster.de/FB10/mjm/acc/mjm-Sierakowski.pdf),
Section 1, equation (1), and Remark 3.2 (not read; unverified). -/
def TwoCornerApproximation (a b c s t : A) (ε τ : ℝ) : Prop :=
  ‖star s * a * s - a‖ < ε ∧ ‖star t * b * t - b‖ < ε ∧ ‖star s * c * t‖ < τ

/-- Exchanging both the diagonal entries and the witnesses preserves the two-corner
estimates in a possibly nonunital complex C⋆-algebra if the off-diagonal entry is replaced
by its adjoint. The real tolerances are unchanged. -/
theorem TwoCornerApproximation.swap {a b c s t : A} {ε τ : ℝ}
    (h : TwoCornerApproximation a b c s t ε τ) :
    TwoCornerApproximation b a (star c) t s ε τ := by
  refine ⟨h.2.1, h.1, ?_⟩
  have bound := (norm_star (star s * c * t)).trans_lt h.2.2
  simpa only [star_mul, star_star, mul_assoc] using bound

variable [PartialOrder A] [StarOrderedRing A]

/-- In a possibly nonunital complex C⋆-algebra with its positive order, the three
two-corner estimates for any given entries, witnesses and real tolerances hold exactly
when they hold after placing all five elements in the same diagonal corner of a finite
matrix algebra. The norm comparison uses `NonUnitalStarAlgHom.norm_map`. -/
theorem twoCornerApproximation_cornerEmbedding_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a b c s t : A) (ε τ : ℝ) :
    let f := CStarMatrix.cornerEmbedding (A := A) i
    TwoCornerApproximation (f a) (f b) (f c) (f s) (f t) ε τ ↔
      TwoCornerApproximation a b c s t ε τ := by
  intro f
  have hf : Function.Injective f := by
    intro x y h
    simpa [f] using congrArg (fun M : CStarMatrix ι ι A => M i i) h
  simp only [TwoCornerApproximation, ← map_star f, ← map_mul f, ← map_sub f,
    NonUnitalStarAlgHom.norm_map f hf]

/-- A possibly nonunital complex $C^*$-algebra $A$ with its positive order is strongly
purely infinite if for all $a,b\ge 0$ in $A$, arbitrary $c\in A$ and real tolerances
$0 < \tau \le \varepsilon$, there exist $s,t\in A$ satisfying
$\lVert s^*as-a\rVert < \varepsilon$, $\lVert t^*bt-b\rVert < \varepsilon$ and
$\lVert s^*ct\rVert < \tau$.

The star order hypothesis ensures that $0 \le a$ and $0 \le b$ express positivity in
the C⋆-algebra, although the inequalities alone can be written for any partial order.

Source: E. Kirchberg and A. Sierakowski, *Filling families and strong pure infiniteness*,
Münster J. Math., [accepted manuscript](https://www.uni-muenster.de/FB10/mjm/acc/mjm-Sierakowski.pdf),
Section 1, equation (1), and Remark 3.2 (not read; unverified). -/
def IsStronglyPurelyInfinite (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [_starOrder : StarOrderedRing A] : Prop :=
  ∀ a b c : A, 0 ≤ a → 0 ≤ b → ∀ ε τ : ℝ, 0 < τ → τ ≤ ε →
    ∃ s t : A, TwoCornerApproximation a b c s t ε τ

/-- A possibly nonunital complex $C^*$-algebra with its positive order is strongly purely
infinite exactly when for every positive pair $a,b$, arbitrary $c$ and real $\delta>0$,
some $s,t$ make all three two-corner errors strictly smaller than $\delta$. -/
theorem isStronglyPurelyInfinite_iff_single_tolerance :
    IsStronglyPurelyInfinite A ↔
      ∀ a b c : A, 0 ≤ a → 0 ≤ b → ∀ δ : ℝ, 0 < δ →
        ∃ s t : A, TwoCornerApproximation a b c s t δ δ := by
  constructor
  · intro h a b c ha hb δ hδ
    exact h a b c ha hb δ δ hδ le_rfl
  · intro h a b c ha hb ε τ hτ hτε
    obtain ⟨s, t, hs, ht, hst⟩ := h a b c ha hb τ hτ
    exact ⟨s, t, hs.trans_le hτε, ht.trans_le hτε, hst⟩

/-- Strong pure infiniteness of a possibly nonunital complex $C^*$-algebra with its
positive order is equivalent to the two-corner condition for independent positive real
tolerances. For each $a,b\ge 0$, arbitrary $c$ and $\varepsilon,\tau>0$, there must be
one pair $s,t$ making both diagonal errors less than $\varepsilon$ and the off-diagonal
norm less than $\tau$. -/
theorem isStronglyPurelyInfinite_iff_independent_tolerances :
    IsStronglyPurelyInfinite A ↔
      ∀ a b c : A, 0 ≤ a → 0 ≤ b → ∀ ε τ : ℝ, 0 < ε → 0 < τ →
        ∃ s t : A, TwoCornerApproximation a b c s t ε τ := by
  constructor
  · intro h a b c ha hb ε τ hε hτ
    obtain ⟨s, t, hs, ht, hst⟩ :=
      h a b c ha hb ε (min ε τ) (lt_min hε hτ) (min_le_left _ _)
    exact ⟨s, t, hs, ht, hst.trans_le (min_le_right _ _)⟩
  · intro h a b c ha hb ε τ hτ hτε
    exact h a b c ha hb ε τ (hτ.trans_le hτε) hτ

end CStarAlgebra

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Constructions.Polish.Semianalytic

/-! # Projection of lower semianalytic functions -/

@[expose] public section

open Set MeasureTheory

namespace LowerFiber

variable {X Y : Type*}

/-- **Infimum over a fiber.** Given $D\subseteq X\times Y$ and an extended-real function
$f$ on $D$, the value at $x$ in the first projection of $D$ is the infimum of $f$ over
all points of $D$ with first coordinate $x$. No minimum is required.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, Proposition 7.47, first part, and
its proof (book pp. 179–180) (not read; unverified). -/
noncomputable def value {D : Set (X × Y)} (f : D → EReal) (x : Prod.fst '' D) : EReal :=
  sInf (f '' {z : D | z.val.1 = x.val})

/-- **Projection theorem for lower semianalytic functions.** Let $X,Y$ be Polish spaces,
$D\subseteq X\times Y$ analytic, and $f : D\to[-\infty,\infty]$ lower semianalytic.
Each $x$ in the first projection of $D$ has a nonempty fiber $D_x=\{y:(x,y)\in D\}$.
The function $f^*(x)=\inf_{y\in D_x} f(x,y)$ is lower semianalytic on that analytic
projection. For every real $c$, its strict sublevel set in $X$ is the projection of the
strict sublevel set of $f$ in $X\times Y$, with no assumption of attainment.

The strict inequality test for the infimum is `iInf_lt_iff`. The analytic images here are
the continuous case `MeasureTheory.AnalyticSet.image_of_continuous` of the image assertion
in `MeasureTheory.analyticSet_image_preimage_of_measurable`.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, Proposition 7.47, first part, and
its proof (book pp. 179–180) (not read; unverified). -/
theorem projection [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
    (D : Set (X × Y)) (hD : AnalyticSet D) (f : D → EReal) (hf : LowerSemianalytic hD f) :
    (∀ x : Prod.fst '' D, Nonempty {y : Y // (x.val, y) ∈ D}) ∧
    (∀ x : Prod.fst '' D, value f x = ⨅ y : {v : Y // (x.val, v) ∈ D},
      f ⟨(x.val, y.val), y.property⟩) ∧
    (∀ c : ℝ, Subtype.val '' {x : Prod.fst '' D | value f x < (c : EReal)} =
      Prod.fst '' (Subtype.val '' {z : D | f z < (c : EReal)})) ∧
    ∃ h : AnalyticSet (Prod.fst '' D), LowerSemianalytic h (value f) := by
  have fiber (x : Prod.fst '' D) : value f x = ⨅ y : {v : Y // (x.val, v) ∈ D},
      f ⟨(x.val, y.val), y.property⟩ := by
    apply le_antisymm
    · exact le_iInf fun y ↦ sInf_le ⟨⟨(x.val, y.val), y.property⟩, rfl, rfl⟩
    · apply le_sInf
      rintro _ ⟨⟨⟨u, y⟩, hy⟩, hu, rfl⟩
      change u = x.val at hu
      subst u
      exact iInf_le (fun v : {t : Y // (x.val, t) ∈ D} ↦ f ⟨(x.val, v.val), v.property⟩) ⟨y, hy⟩
  have sublevel (c : ℝ) : Subtype.val '' {x : Prod.fst '' D | value f x < (c : EReal)} =
      Prod.fst '' (Subtype.val '' {z : D | f z < (c : EReal)}) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      change value f u < (c : EReal) at hu
      rw [fiber, iInf_lt_iff] at hu
      obtain ⟨y, hy⟩ := hu
      exact ⟨_, ⟨⟨(u.val, y.val), y.property⟩, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨u, y⟩, hy⟩, hz, rfl⟩, rfl⟩
      let p : Prod.fst '' D := ⟨u, ⟨(u, y), hy, rfl⟩⟩
      refine ⟨p, ?_, rfl⟩
      change value f p < (c : EReal)
      rw [fiber, iInf_lt_iff]
      exact ⟨⟨y, hy⟩, hz⟩
  refine ⟨?_, fiber, sublevel, hD.image_of_continuous continuous_fst, ?_⟩
  · rintro ⟨_, ⟨⟨x, y⟩, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩⟩
  · intro c
    rw [sublevel]
    exact (hf c).image_of_continuous continuous_fst

end LowerFiber

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Batteries.Util.ProofWanted
import MathlibExt.Geometry.SymmetricMahlerVolume.SymmetricMahlerVolumeBound

/-!
# Superlevel sets after a real shift

The comparison uses the completed Lebesgue σ-algebra on the domain and the Borel σ-algebra
on the extended nonnegative reals. Subtraction takes place in the extended reals, so negative
shifts are allowed and an infinite value stays infinite.
-/

open OpenProblem30000631 (euclideanVolume)
open scoped ENNReal

namespace MeasureTheory

/-- **Superlevel comparison for a function with a large zero set.** Let $E$ be a Lebesgue
measurable subset of $\mathbb R^n$ and $f : E \to [0,\infty]$ a measurable function. Write
$|\cdot|$ for Lebesgue volume. If $|\{x \in E : f(x) = 0\}| \ge |E|/2$, then for every
$a \in \mathbb R$ and every real $t > 0$,

$$
|\{x \in E : f(x) > t\}| \le |\{x \in E : |f(x) - a| > t/2\}|.
$$

Here $|+\infty - a| = +\infty$. When $|E|$ is infinite, the zero set must have infinite
volume as well.

Source: The ATLAS roadmap credits Juha Kinnunen,
[*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=140),
Aalto University, 2026, §5.3, Lemma 5.26, p. 137 (not read; unverified). -/
theorem_wanted volume_superlevel_le_volume_shifted_superlevel {n : ℕ}
    {E : Set (NullMeasurableSpace (Fin n → ℝ) volume)} (hE : MeasurableSet E)
    {f : E → ℝ≥0∞} (hf : Measurable f)
    (hzero : euclideanVolume E / 2 ≤ euclideanVolume (Subtype.val '' {x : E | f x = 0}))
    (a t : ℝ) (ht : 0 < t) :
    euclideanVolume (Subtype.val '' {x : E | ENNReal.ofReal t < f x}) ≤
      euclideanVolume (Subtype.val '' {x : E | ENNReal.ofReal (t / 2) < ((f x : EReal) - a).abs})

end MeasureTheory

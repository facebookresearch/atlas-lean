/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Pannwitz–Kuperberg quadrisecant theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.KnotTheory.Quadrisecant` —
smooth_knot_has_quadrisecant (manifest `manifests/problems/smooth_knot_has_quadrisecant.toml`, rev
1, submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Topology.QuadrisecantWanted` namespace. The theorem
is restated over the shared knot type `MathlibExt.Topology.ConwayKnotShared.KnotTheory.Knot` (the
upstream curve predicate repeats that type's fields), with only the quadrisecant/unknot predicates
defined here. Mathematical statements are unchanged otherwise. Source: E. Pannwitz (1933); G.
Kuperberg, *Quadrisecants of knots and links*, J. Knot Theory Ramif. 3 (1994). Knill, §161.
-/
module

public import MathlibExt.Topology.ConwayKnotShared
public import Mathlib
import MathlibExt.Topology.ConwayKnotEuclideanBridge
import MathlibExt.Topology.Knot.CappedArc.Comparison
import MathlibExt.Topology.Knot.CappedArc.Frames

@[expose] public section

namespace MathlibExt.Topology.QuadrisecantWanted
namespace KnotTheory.Quadrisecant

open MathlibExt.Topology.ConwayKnotShared.KnotTheory

/-!
# The Pannwitz–Kuperberg quadrisecant theorem

`smooth_knot_has_quadrisecant`: every smooth knot that is not the unknot has a
quadrisecant (a line meeting it in four points). Trusted helpers (`IsSmoothKnot`,
`IsUnknotted`, `HasQuadrisecant`, …) are non-holes. Mathlib has no knot theory.
(The Fáry–Milnor total-curvature theorem of §161 is a separate lean-eval problem.)
Category-(b) candidate from §161 of the Knill survey.
-/

/-- **Period.** The period is the real number $2\pi$. -/
noncomputable def period : ℝ := 2 * Real.pi

/-- **Standard circle.** The standard circle is the curve $\mathbb{R} \to \mathbb{R}^3$ given by
$t \mapsto (\cos t, \sin t, 0)$, the unit circle in the $xy$-plane. -/
noncomputable def standardCircle (t : ℝ) : R3 :=
  !₂[Real.cos t, Real.sin t, 0]

/-- **Unknotted knot.** A knot $K$ is unknotted when there is a knot $J$ whose parametrization is
the standard circle $t \mapsto (\cos t, \sin t, 0)$ such that $K$ is ambient-isotopic to $J$ as
an oriented knot. -/
def IsUnknotted (K : Knot) : Prop :=
  ∃ J : Knot, J.curve = standardCircle ∧ K.Isotopic J

/-- **Quadrisecant of a knot.** A knot $K$ with parametrization
$\gamma \colon \mathbb{R} \to \mathbb{R}^3$ has a quadrisecant when there are pairwise distinct
reals $t_0, t_1, t_2, t_3 \in [0, 2\pi)$, a point $p \in \mathbb{R}^3$, a nonzero vector
$v \in \mathbb{R}^3$ and reals $a_0, a_1, a_2, a_3$ such that $\gamma(t_i) = p + a_i v$ for each
$i$, that is, the four points $\gamma(t_i)$ lie on one line. -/
def HasQuadrisecant (K : Knot) : Prop :=
  ∃ t0 t1 t2 t3 : ℝ, ∃ p v : R3, ∃ a0 a1 a2 a3 : ℝ,
    t0 ∈ Set.Ico (0 : ℝ) period ∧ t1 ∈ Set.Ico (0 : ℝ) period ∧
      t2 ∈ Set.Ico (0 : ℝ) period ∧ t3 ∈ Set.Ico (0 : ℝ) period ∧
      [t0, t1, t2, t3].Nodup ∧ v ≠ 0 ∧
      K.curve t0 = p + a0 • v ∧ K.curve t1 = p + a1 • v ∧
      K.curve t2 = p + a2 • v ∧ K.curve t3 = p + a3 • v

/- **Quadrisecant theorem** (Pannwitz–Kuperberg). Every smooth nontrivial knot
has a quadrisecant. -/
/-- **Quadrisecant theorem (Pannwitz–Kuperberg).** Every smooth knot $K$ in $\mathbb{R}^3$ that is
not unknotted has a quadrisecant.

Source: E. Pannwitz (1933); G. Kuperberg, *Quadrisecants of knots and links*, J. Knot Theory
Ramif. 3 (1994). Knill, §161. Via leanprover/lean-eval@38361be, problem
`smooth_knot_has_quadrisecant`. -/
public theorem smooth_knot_has_quadrisecant
    (K : Knot) (_hnontrivial : ¬ IsUnknotted K) :
    HasQuadrisecant K := by
  let f := fun t => K.curve (period * t)
  let g := fun t => standardCircle (period * t)
  have hp : 0 < period := Real.two_pi_pos
  have hK : Function.Periodic K.curve period := K.periodic
  have hf : MathlibExt.Topology.Knot.CappedArc.SmoothLoop f :=
    (MathlibExt.Topology.Knot.CappedArc.rescale_iff hp).mpr
      ⟨K.smooth, hK, K.injOn, K.immersion⟩
  by_contra hq
  have hu : MathlibExt.Topology.Knot.CappedArc.UniqueMiddle f := by
    intro a b hab x hx y hy px py
    by_contra hxy
    have ne : f x ≠ f y := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact hf.simple _ _ h (by linarith [hy.2, hx.1])
      · exact (hf.simple _ _ h (by linarith [hx.2, hy.1])).symm
    have ab := hf.simple _ _ (hx.1.trans hx.2) hab
    have ax := hf.simple _ _ hx.1 (hx.2.trans hab)
    have ay := hf.simple _ _ hy.1 (hy.2.trans hab)
    have xb := hf.simple _ _ hx.2 (by linarith [hx.1])
    have yb := hf.simple _ _ hy.2 (by linarith [hy.1])
    rw [segment_eq_image'] at px py
    obtain ⟨s, _, es⟩ := px
    obtain ⟨t, _, et⟩ := py
    obtain ⟨A, ha, ea⟩ := hK.exists_mem_Ico₀ hp (period * a)
    obtain ⟨B, hb, eb⟩ := hK.exists_mem_Ico₀ hp (period * b)
    obtain ⟨X, hx', ex⟩ := hK.exists_mem_Ico₀ hp (period * x)
    obtain ⟨Y, hy', ey⟩ := hK.exists_mem_Ico₀ hp (period * y)
    change f a = _ at ea
    change f b = _ at eb
    change f x = _ at ex
    change f y = _ at ey
    apply hq
    refine ⟨A, X, Y, B, f a, f b - f a, 0, s, t, 1, ha, hx', hy', hb, ?_,
      sub_ne_zero.mpr ab.symm, by simpa using ea.symm, ex.symm.trans es.symm,
      ey.symm.trans et.symm, by simpa using eb.symm⟩
    apply List.Nodup.of_map K.curve
    simp [← ea, ← eb, ← ex, ← ey, ax, ay, ab, ne, xb, yb]
  obtain ⟨Φ, hΦ⟩ := hf.compare_ellipses hu g MathlibExt.Topology.Knot.CappedArc.ellipse_rounded
  have hc : MathlibExt.Topology.Knot.CappedArc.SmoothLoop g :=
    MathlibExt.Topology.Knot.CappedArc.circle_smooth
  obtain ⟨hs, hp', hi, hd⟩ :=
    (MathlibExt.Topology.Knot.CappedArc.rescale_iff (f := standardCircle) hp).mp hc
  apply _hnontrivial
  refine ⟨⟨standardCircle, hs, hp', hi, hd⟩, rfl,
    MathlibExt.Topology.ConwayKnotEuclideanBridge.knot_isotopic_iff.mpr
      ⟨Φ, MathlibExt.Topology.Knot.Euclidean.CircleReparam.id, fun t => ?_⟩⟩
  have e := hΦ (t / period)
  simp only [f, g, mul_div_cancel₀ _ hp.ne'] at e
  exact e

end KnotTheory.Quadrisecant

end MathlibExt.Topology.QuadrisecantWanted

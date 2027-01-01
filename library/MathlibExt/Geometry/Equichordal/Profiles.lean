/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Equichordal point theorem (at most one equichordal point)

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.Equichordal` —
`equichordal_point_unique` (manifest `manifests/problems/equichordal_point_unique.toml`,
rev 1, submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Geometry.EquichordalWanted` namespace. Mathematical
statements are unchanged. The definitions are retained here and the theorem is proved
in the uniqueness module. Source: M. R. Rychlik, A complete solution to the equichordal point problem of Fujiwara, Blaschke, Rothe and Weizenböck, Invent. Math. 129 (1997). Listed as §205 in O. Knill, Some Fundamental Theorems in Mathematics (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Knill, §205.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic

/-!
# Chord heights at a pair of equichordal points

Use the center displacement as horizontal vector and its quarter turn as vertical vector.
Along the ray with vector `p • u + v`, the reciprocal gauge about the center gives the
height in this frame. Changing centers preserves height and adds its reciprocal to `p`.
-/

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace MathlibExt.Geometry.EquichordalWanted.Geometry.Equichordal

@[expose] public section

-- Retain the original names, including the repeated `Geometry` namespace.
set_option linter.dupNamespace false in
/-- **Euclidean plane for the equichordal point problem.** The Euclidean plane is the space
$\mathbb{R}^2$ of pairs of real numbers with the Euclidean inner product and norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

set_option linter.dupNamespace false in
/-- **Equichordal point.** Let $K$ be a subset of the Euclidean plane. A point $P$ is an
equichordal point of $K$ if $P$ lies in the interior of $K$ and there is a real $L > 0$ such
that for every unit vector $u$ there are reals $a > 0$ and $b > 0$ for which $P + a u$ and
$P - b u$ lie in the boundary (frontier) of $K$, the open segment between $P - b u$ and
$P + a u$ lies in the interior of $K$, and the distance between $P + a u$ and $P - b u$
equals $L$.

The open segment condition makes $P + a u$ and $P - b u$ the endpoints of the chord through $P$
in direction $u$, ruling out other boundary crossings for nonconvex star-shaped domains. -/
def IsEquichordalPoint (K : Set Plane) (P : Plane) : Prop :=
  P ∈ interior K ∧
    ∃ L : ℝ, 0 < L ∧
      ∀ u : Plane, u ∈ sphere (0 : Plane) 1 →
        ∃ a b : ℝ,
          0 < a ∧ 0 < b ∧
            P + a • u ∈ frontier K ∧
              P - b • u ∈ frontier K ∧
                openSegment ℝ (P - b • u) (P + a • u) ⊆ interior K ∧
                  dist (P + a • u) (P - b • u) = L

end

end MathlibExt.Geometry.EquichordalWanted.Geometry.Equichordal

namespace MathlibExt.Geometry.Equichordal

open MathlibExt.Geometry.EquichordalWanted.Geometry.Equichordal

@[expose] public section

/-- Signed profiles indexed by center `j` and side `s`. The positive masses satisfy
`A = 1 + β j + β (!j)`. For each `j,s` the height `R j s` is positive and continuous on
`ℝ`, with `p R(j,s,p) → β j` at positive infinity. At every real slope `p`, the height and
its opposite `R(j,!s,-p)` sum to `A / √(1+p²)`. With `q = p + 1/R(j,s,p)`, the same height
and `R(!j,s,q)` sum to `A / √(1+q²)`. -/
structure Profiles where
  A : ℝ
  β : Bool → ℝ
  R : Bool → Bool → ℝ → ℝ
  mass_pos (j : Bool) : 0 < β j
  total (j : Bool) : A = 1 + β j + β (!j)
  pos (j s : Bool) (p : ℝ) : 0 < R j s p
  cont (j s : Bool) : Continuous (R j s)
  limit (j s : Bool) : Tendsto (fun p => p * R j s p) atTop (𝓝 (β j))
  opposite (j s : Bool) (p : ℝ) : R j s p + R j (!s) (-p) = A / √(1 + p ^ 2)
  step (j s : Bool) (p : ℝ) :
    let q := p + (R j s p)⁻¹
    R j s p + R (!j) s q = A / √(1 + q ^ 2)

end

private structure Rays (K : Set Plane) (x : Plane) where
  r : Plane → ℝ
  pos {u : Plane} : u ≠ 0 → 0 < r u
  cont {u : Plane} : u ≠ 0 → ContinuousAt r u
  front {u : Plane} {t : ℝ} : u ≠ 0 → 0 < t → (x + t • u ∈ frontier K ↔ r u = t)
  length {u v : Plane} : u ≠ 0 → v ≠ 0 →
    (r u + r (-u)) * ‖u‖ = (r v + r (-v)) * ‖v‖

variable {K : Set Plane} {x y : Plane}

private lemma rays (hK : IsCompact K) (hc : Convex ℝ K) (hx : IsEquichordalPoint K x) :
    Nonempty (Rays K x) := by
  let s := (Homeomorph.addLeft x) ⁻¹' K
  have hs : Convex ℝ s := hc.translate_preimage_right x
  have h0 : s ∈ 𝓝 0 := by
    unfold s
    rw [← mem_interior_iff_mem_nhds, ← (Homeomorph.addLeft x).preimage_interior]
    change x + 0 ∈ interior K
    simpa using hx.1
  have hb : IsCompact s := (Homeomorph.addLeft x).isCompact_preimage.mpr hK
  have hp {u : Plane} (hu : u ≠ 0) : 0 < gauge s u :=
    (gauge_pos (absorbent_nhds_zero h0) (hb.isVonNBounded ℝ)).mpr hu
  let r (u : Plane) := (gauge s u)⁻¹
  have hf {u : Plane} {t : ℝ} (hu : u ≠ 0) (ht : 0 < t) :
      x + t • u ∈ frontier K ↔ r u = t := by
    change t • u ∈ (Homeomorph.addLeft x) ⁻¹' frontier K ↔ _
    rw [Homeomorph.preimage_frontier, ← gauge_eq_one_iff_mem_frontier hs h0,
      gauge_smul_of_nonneg ht.le, smul_eq_mul]
    exact ⟨inv_eq_of_mul_eq_one_left, fun h => h ▸ inv_mul_cancel₀ (hp hu).ne'⟩
  obtain ⟨_, L, _, hL⟩ := hx
  have hlen (u : Plane) (hu : u ≠ 0) : (r u + r (-u)) * ‖u‖ = L := by
    have hn := norm_pos_iff.mpr hu
    obtain ⟨a, b, ha, hb', haK, hbK, _, hd⟩ := hL (‖u‖⁻¹ • u)
      (mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']))
    rw [smul_smul] at haK
    rw [smul_smul, sub_eq_add_neg, ← smul_neg] at hbK
    rw [(hf hu (mul_pos ha (inv_pos.mpr hn))).mp haK,
      (hf (neg_ne_zero.mpr hu) (mul_pos hb' (inv_pos.mpr hn))).mp hbK]
    rw [dist_eq_norm, smul_smul, smul_smul, show x + (a * ‖u‖⁻¹) • u -
        (x - (b * ‖u‖⁻¹) • u) = (a * ‖u‖⁻¹ + b * ‖u‖⁻¹) • u by rw [add_smul]; abel,
      norm_smul_of_nonneg (by positivity)] at hd
    exact hd
  exact ⟨⟨r, fun hu => inv_pos.mpr (hp hu),
    fun hu => (continuous_gauge hs h0).continuousAt.inv₀ (hp hu).ne', hf,
    fun hu hv => (hlen _ hu).trans (hlen _ hv).symm⟩⟩

private lemma Rays.limit (f : Rays K x) {u : Plane} (hu : u ≠ 0) (v : Plane) :
    Tendsto (fun p : ℝ => p * f.r (p • u + v)) atTop (𝓝 (f.r u)) := by
  have h : Tendsto (fun p : ℝ => u + p⁻¹ • v) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := v)))
  refine ((f.cont hu).tendsto.comp h).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (isOpen_ne.mem_nhds hu)]
    with p hp hv
  have e : p • u + v = p • (u + p⁻¹ • v) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hne : p • u + v ≠ 0 := by rw [e]; exact smul_ne_zero hp.ne' hv
  have hr := f.pos hne
  apply (f.front hv (mul_pos hp hr)).mp
  rw [mul_comm p, ← smul_smul, ← e]
  exact (f.front hne hr).mpr rfl

private lemma transverse (u : Plane) :
    ∃ v : Plane, ∀ p : ℝ, ‖p • u + v‖ = √(1 + p ^ 2) * ‖u‖ := by
  refine ⟨!₂[-u 1, u 0], fun p => ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

private lemma ofRays (c : Bool → Plane) (hne : ∀ j : Bool, c j ≠ c (!j))
    (f : ∀ j, Rays K (c j)) : Nonempty Profiles := by
  let u (j : Bool) := c j - c (!j)
  have hu (j) : u j ≠ 0 := sub_ne_zero.mpr (hne j)
  have flip (j) : u (!j) = -u j := by simp [u]
  let β j := (f j).r (u j)
  have hb (j) : 0 < β j := (f j).pos (hu j)
  let A := 1 + β false + β true
  have ha (j : Bool) : A = 1 + β j + β (!j) := by
    cases j <;> simp [A]
    ring
  -- The far endpoint, measured from the near center, includes one center separation.
  have axis (j) : (f j).r (u j) + (f j).r (-u j) = A := by
    have h : (f j).r (-u j) = 1 + β (!j) := by
      apply ((f j).front (neg_ne_zero.mpr (hu j)) (add_pos one_pos (hb (!j)))).mp
      have e : c j + (1 + β (!j)) • -u j = c (!j) + β (!j) • u (!j) := by
        rw [flip, add_smul, one_smul, ← add_assoc]
        simp [u]
      rw [e]
      exact ((f (!j)).front (hu (!j)) (hb (!j))).mpr rfl
    rw [h, ha j]
    change β j + _ = _
    ring
  obtain ⟨v, hv⟩ := transverse (u false)
  let w (j s : Bool) := if j == s then v else -v
  let d (j s : Bool) (p : ℝ) := p • u j + w j s
  have dn (j s p) : ‖d j s p‖ = √(1 + p ^ 2) * ‖u j‖ := by
    have hn (p : ℝ) : ‖p • u false + -v‖ = √(1 + p ^ 2) * ‖u false‖ := by
      simpa [neg_smul, add_comm] using (norm_neg ((-p) • u false + v)).trans (hv (-p))
    have h1 : u true = -u false := flip false
    cases j <;> cases s <;> simp [d, w, h1, ← neg_smul, hv, hn]
  have nd (j s p) : d j s p ≠ 0 := by
    rw [← norm_pos_iff, dn]
    exact mul_pos (by positivity) (norm_pos_iff.mpr (hu j))
  have chord (j s p) : (f j).r (d j s p) + (f j).r (-d j s p) = A / √(1 + p ^ 2) := by
    have h := (f j).length (nd j s p) (hu j)
    rw [axis, dn, ← mul_assoc] at h
    exact (eq_div_iff (by positivity)).mpr (mul_right_cancel₀ (norm_ne_zero_iff.mpr (hu j)) h)
  let R j s p := (f j).r (d j s p)
  have hr (j s p) : 0 < R j s p := (f j).pos (nd j s p)
  refine ⟨⟨A, β, R, hb, ha, hr, ?_, fun j s => (f j).limit (hu j) (w j s), ?_, ?_⟩⟩
  · intro j s
    exact continuous_iff_continuousAt.mpr fun p => ((f j).cont (nd j s p)).comp
      ((continuous_id.smul continuous_const).add continuous_const).continuousAt
  · intro j s p
    have e : d j (!s) (-p) = -d j s p := by
      cases j <;> cases s <;> simp [d, w, add_comm]
    unfold R
    rw [e, chord]
  · intro j s p q
    have e : c (!j) + R j s p • -d (!j) s q = c j + R j s p • d j s p := by
      have hw : w (!j) s = -w j s := by cases j <;> cases s <;> simp [w]
      simp only [d, flip, hw, smul_neg, neg_add, neg_neg, q, add_smul]
      rw [add_right_comm (p • u j), smul_add (R j s p) _ ((R j s p)⁻¹ • u j),
        smul_smul (R j s p) (R j s p)⁻¹, mul_inv_cancel₀ (hr j s p).ne', one_smul]
      unfold u
      abel
    have h : (f (!j)).r (-d (!j) s q) = R j s p := by
      apply ((f (!j)).front (neg_ne_zero.mpr (nd (!j) s q)) (hr j s p)).mp
      rw [e]
      exact ((f j).front (nd j s p) (hr j s p)).mpr rfl
    rw [← chord (!j) s q, h, add_comm]

/-- Two distinct equichordal points of a compact convex planar set yield signed profiles
with both chord identities and the two (not necessarily equal) horizontal limits. -/
public theorem exists_profiles (hK : IsCompact K) (hc : Convex ℝ K) (hxy : x ≠ y)
    (hx : IsEquichordalPoint K x) (hy : IsEquichordalPoint K y) : Nonempty Profiles := by
  let c (j : Bool) := if j then x else y
  have h (j : Bool) : IsEquichordalPoint K (c j) := by
    cases j
    · exact hy
    · exact hx
  have hne (j : Bool) : c j ≠ c (!j) := by
    cases j
    · exact hxy.symm
    · exact hxy
  exact ofRays c hne fun j => (rays hK hc (h j)).some

end MathlibExt.Geometry.Equichordal

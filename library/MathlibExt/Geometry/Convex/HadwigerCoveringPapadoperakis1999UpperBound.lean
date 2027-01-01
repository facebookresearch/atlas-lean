/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions are adapted from Ali Uyar's verified-math-bounds repository,
revision 446dcfe64dc98fa6cf2015844a116bbc12b0162e, in
141-hadwiger-covering-4d/lean/Hadwiger/ (Assembly.lean, Chords.lean, Contacts.lean, Frame.lean,
Illumination.lean, Normalization.lean, Opposite.lean, Rays.lean).
Copyright (c) 2026 Ali Uyar
SPDX-License-Identifier: MIT

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import MathlibExt.Geometry.Convex.IlluminationFiniteMinimum
public import MathlibExt.Geometry.Convex.IlluminationInteriorCovering
public import MathlibExt.Geometry.Convex.IlluminationInteriorEquivalence
public import MathlibExt.Geometry.Convex.IlluminationUniformInteriorCovering
public import MathlibExt.Geometry.Convex.UniformSymmetricExternalIllumination
public import MathlibExt.Geometry.Convex.IlluminationHomothetEquivalence
public import MathlibExt.Geometry.Convex.CoveringHomothetInteriorEquivalence
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Papadoperakis's upper bound for three-dimensional convex bodies

`ConvexCovering.papadoperakis1999UpperBound` covers a three-dimensional convex body by
sixteen translates of its interior. In an extreme width frame, thirteen boxes cover the
cube's edges, and each pair of opposite facets needs at most one additional direction.

Papadoperakis (1999), reported in Arman, Bondarenko and Prymak, arXiv:2404.00547v1,
introduction. The extreme width frame and facet argument follow Ali Uyar,
*Improved Hadwiger Covering and Illumination Bounds in Dimensions Four through Eight,
with a Lean 4 Proof of H₄ ≤ 92*, §2.
-/

namespace ConvexCovering

open Set Matrix Metric
open scoped BigOperators Matrix Pointwise Topology

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points which can enter the interior in a positive step in direction u. -/
private def light (K : Set E) (u : E) : Set E :=
  {x | ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K}

private theorem isOpen_light (K : Set E) (u : E) : IsOpen (light K u) := by
  rw [show light K u = ⋃ t : Set.Ioi (0 : ℝ), (fun x : E ↦ x + t.val • u) ⁻¹' interior K by
    ext x; simp [light]]
  exact isOpen_iUnion fun t ↦ isOpen_interior.preimage (continuous_id.add continuous_const)

private theorem interior_subset_light (K : Set E) (u : E) : interior K ⊆ light K u := by
  intro x hx
  have hc : Continuous (fun t : ℝ ↦ x + t • u) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ interior K :=
    hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by simpa using hx))
  obtain ⟨t, ht, hxt⟩ := h.exists_gt
  exact ⟨t, ht, hxt⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem convex_light {K : Set E} (hc : Convex ℝ K) (u : E) : Convex ℝ (light K u) := by
  rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ a b ha hb hab
  refine ⟨a*s+b*t, ?_, ?_⟩
  · by_cases h : a = 0
    · have : b = 1 := by linarith
      simpa [h, this] using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hs)
        (mul_nonneg hb ht.le)
  · convert hc.interior hx hy ha hb hab using 1
    simp only [smul_add, smul_smul, add_smul]
    abel

private theorem light_mix {K : Set E} (hc : Convex ℝ K) {c y u : E} (hcK : c ∈ K)
    (hy : y ∈ light K u) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (1-r) • c + r • y ∈ light K u := by
  obtain ⟨s, hs, hy⟩ := hy
  refine ⟨r*s, mul_pos hr hs, ?_⟩
  simpa [smul_add, smul_smul, add_assoc] using
    hc.combo_self_interior_mem_interior hcK hy (sub_nonneg.mpr hr') hr (sub_add_cancel 1 r)

private theorem body_subset_closure_light {K : Set E} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (u : E) : K ⊆ closure (light K u) := by
  exact subset_closure.trans ((hc.closure_interior_eq_closure_of_nonempty_interior hi) ▸
    closure_mono (interior_subset_light K u))

/-- If a light misses c, one supporting functional at c is strictly smaller
on the entire open shadow. -/
private theorem separate_missed_light {K : Set E} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {c u : E} (hm : c ∉ light K u) :
    ∃ f : E →L[ℝ] ℝ, (∀ x ∈ K, f x ≤ f c) ∧ ∀ y ∈ light K u, f y < f c := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_light hc u) (isOpen_light K u) hm
  refine ⟨f, ?_, hf⟩
  exact (body_subset_closure_light hc hi u).trans
    (closure_minimal (fun y hy ↦ (hf y hy).le) (isClosed_le f.continuous continuous_const))

end

private def Cube {n : ℕ} (d : ℝ) : Set (Fin n → ℝ) := {x | ∀ k, 0 ≤ x k ∧ x k ≤ d}

private def OnSide (d t : ℝ) : Prop := t = 0 ∨ t = d

/-- Exit a cube in a coordinate which actually moves. This includes rays
along facets and along their boundaries. -/
private theorem ray_to_side {n : ℕ} {d s : ℝ} {x v : Fin n → ℝ} (hx : x ∈ Cube d)
    (hs : 0 ≤ s) (hxs : x + s • v ∈ Cube d) (hv : v ≠ 0) :
    ∃ t : ℝ, s ≤ t ∧ x + t • v ∈ Cube d ∧
      ∃ j, v j ≠ 0 ∧ OnSide d (x j + t * v j) := by
  classical
  let moving : Set (Fin n) := {j | v j ≠ 0}
  have hm : moving.Nonempty := by
    by_contra h
    apply hv
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  let limit (j : Fin n) := if 0 < v j then (d-x j)/v j else x j/(-v j)
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image moving limit (Set.toFinite _) hm
  have hjv : v j ≠ 0 := hj
  have hcrit (k) (hk : k ∈ moving) (r : ℝ) (hr : 0 ≤ r) :
      (0 ≤ x k + r * v k ∧ x k + r * v k ≤ d) ↔ r ≤ limit k := by
    have hkv : v k ≠ 0 := hk
    have hxk := hx k
    by_cases hpos : 0 < v k
    · simp only [limit, ite_eq_left hpos, le_div_iff₀ hpos]
      constructor
      · intro h
        linarith
      · intro h
        constructor
        · exact add_nonneg hxk.1 (mul_nonneg hr hpos.le)
        · linarith
    · have hneg : 0 < -v k := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hkv)
      simp only [limit, ite_eq_right hpos, le_div_iff₀ hneg]
      constructor
      · intro h
        linarith
      · intro h
        constructor
        · linarith
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hpos)]
  have hsle := (hcrit j hj s hs).mp (hxs j)
  refine ⟨limit j, hsle, ?_, j, hjv, ?_⟩
  · intro k
    by_cases hk : v k = 0
    · simpa [hk] using hx k
    · exact (hcrit k hk _ (hs.trans hsle)).mpr (hmin k hk)
  · by_cases hp : 0 < v j
    · right
      simp [limit, hp, div_mul_cancel₀ _ hjv]
    · left
      simp [limit, hp, div_neg, hjv]

/-- Every point of a contacted facet apart from the chosen contact is
covered by the lights covering its lower-dimensional boundary. -/
private theorem facet_except_contact {n : ℕ} {K : Set (Fin n → ℝ)} (hc : Convex ℝ K)
    {ι : Type*} (u : ι → Fin n → ℝ) {d : ℝ} {i : Fin n} {b : ℝ}
    (cover : ∀ y ∈ Cube d, y i = b → (∃ j, j ≠ i ∧ OnSide d (y j)) →
      ∃ a, y ∈ light K (u a))
    {c : Fin n → ℝ} (hcK : c ∈ K) (hcf : c ∈ Cube d) (hci : c i = b)
    {x : Fin n → ℝ} (hxf : x ∈ Cube d) (hxi : x i = b) (hne : x ≠ c) :
    ∃ a, x ∈ light K (u a) := by
  have hv : x - c ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨t, ht, hq, j, hj, hside⟩ := ray_to_side hcf (s := 1) zero_le_one
    (v := x - c) (by simpa using hxf) hv
  have hzero : (x - c) i = 0 := by simp [hxi, hci]
  have hji : j ≠ i := fun e ↦ hj (e ▸ hzero)
  obtain ⟨a, ha⟩ := cover _ hq (by simp [hzero, hci]) ⟨j, hji, hside⟩
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hm := light_mix hc hcK ha (inv_pos.mpr htpos) ((inv_le_one₀ htpos).mpr ht)
  refine ⟨a, ?_⟩
  convert hm using 1
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, sub_smul]
  abel

/-- An interior point with positive residual weight keeps a weighted sum interior. -/
private theorem weighted_interior {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {K : Set E} (hc : Convex ℝ K) {o : E} (ho : o ∈ interior K)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i < 1)
    (p : ι → E) (hp : ∀ i, p i ∈ K) :
    (1 - ∑ i, w i) • o + ∑ i, w i • p i ∈ interior K := by
  classical
  by_cases hz : ∑ i, w i = 0
  · have hwi := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦ hw i)).mp hz
    simpa [hz, hwi] using ho
  · have hs' := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hw i) (Ne.symm hz)
    have hbar := hc.centerMass_mem (fun i (_ : i ∈ Finset.univ) ↦ hw i) hs' (fun i _ ↦ hp i)
    have hm := hc.combo_interior_self_mem_interior ho hbar (sub_pos.mpr hs) hs'.le
      (sub_add_cancel 1 _)
    simpa [Finset.centerMass, smul_smul, hz] using hm

/-- A translate of each unit coordinate segment lies in the body. -/
private def AxisChords {n : ℕ} (K : Set (Fin n → ℝ)) : Prop :=
  ∃ a : Fin n → Fin n → ℝ, ∀ i, a i ∈ K ∧ a i + Pi.single i 1 ∈ K

/-- The translation is shared by every point in the box, including its boundary. -/
private theorem axis_box_translate {n : ℕ} {K : Set (Fin n → ℝ)} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (chords : AxisChords K) (l h : Fin n → ℝ)
    (hwidth : l ≤ h) (hsum : ∑ i, (h i - l i) < 1) :
    ∃ v : Fin n → ℝ, ∀ x ∈ Icc l h, x + v ∈ interior K := by
  classical
  obtain ⟨o, ho⟩ := hi
  obtain ⟨a, ha⟩ := chords
  let w (i : Fin n) := h i - l i
  refine ⟨(1 - ∑ i, w i) • o + (∑ i, w i • a i) - l, ?_⟩
  intro x hx
  let r (i : Fin n) := if w i = 0 then 0 else (x i - l i) / w i
  have wr (i) : w i * r i = x i - l i := by
    have hl := hx.1 i
    have hu := hx.2 i
    dsimp [r, w]
    split_ifs with hz
    · linarith
    · field_simp
  have hr (i) : 0 ≤ r i ∧ r i ≤ 1 := by
    by_cases hz : w i = 0
    · simp [r, hz]
    · have hp : 0 < w i := lt_of_le_of_ne (sub_nonneg.mpr (hwidth i)) (Ne.symm hz)
      simp only [r, ite_eq_right hz]
      exact ⟨div_nonneg (sub_nonneg.mpr (hx.1 i)) hp.le,
        (div_le_one hp).mpr (sub_le_sub_right (hx.2 i) _)⟩
  let p (i : Fin n) := a i + r i • Pi.single i (1 : ℝ)
  have hp (i) : p i ∈ K := by
    have hm := hc (ha i).1 (ha i).2 (sub_nonneg.mpr (hr i).2) (hr i).1
      (sub_add_cancel 1 _)
    simpa [p, smul_add, ← add_assoc, ← add_smul] using hm
  have inside := weighted_interior hc ho w (fun i ↦ sub_nonneg.mpr (hwidth i)) hsum p hp
  convert inside using 1
  ext j
  simp [p, smul_add, smul_smul, wr, Finset.sum_add_distrib, Finset.sum_apply,
    Pi.single_apply, smul_eq_mul]
  ring

/-- A single direction illuminates the entire translated-back box. -/
private theorem axis_box_light {n : ℕ} {K : Set (Fin n → ℝ)} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (chords : AxisChords K) (l h : Fin n → ℝ)
    (hwidth : l ≤ h) (hsum : ∑ i, (h i - l i) < 1) :
    ∃ u : Fin n → ℝ, Icc l h ⊆ light K u := by
  obtain ⟨v, hv⟩ := axis_box_translate hc hi chords l h hwidth hsum
  exact ⟨v, fun x hx ↦ ⟨1, zero_lt_one, by simpa using hv x hx⟩⟩

private abbrev Row := Fin 3 → ℝ
private abbrev Frame := Matrix (Fin 3) (Fin 3) ℝ

/-- The polar of the difference body, in covector coordinates. -/
private def widthPolar (K : Set Row) : Set Row :=
  {w | ∀ x ∈ K, ∀ y ∈ K, w ⬝ᵥ (x-y) ≤ 1}

private theorem isCompact_widthPolar {K : Set Row} (hi : (interior K).Nonempty) :
    IsCompact (widthPolar K) := by
  obtain ⟨o, ho⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
  let t := r/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hpt (i : Fin 3) : o + Pi.single i t ∈ K := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos ht]
    dsimp [t]
    linarith
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · have eq : widthPolar K = ⋂ (x : K) (y : K), {w : Row | w ⬝ᵥ (x.val-y.val) ≤ 1} := by
      ext w
      simp [widthPolar]
    rw [eq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1/t, fun w hw ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
    have hu := hw _ (hpt i) _ (interior_subset ho)
    have hl := hw _ (interior_subset ho) _ (hpt i)
    simp only [add_sub_cancel_left, dotProduct_single] at hu
    rw [show o - (o + Pi.single i t) = -Pi.single i t by abel,
      dotProduct_neg, dotProduct_single] at hl
    rw [Real.norm_eq_abs, le_div_iff₀ ht, ← abs_of_pos ht, ← abs_mul, abs_le]
    exact ⟨by linarith, hu⟩

private theorem exists_positive_det {K : Set Row} (hk : IsCompact K) : ∃ A : Frame,
    (∀ i, A i ∈ widthPolar K) ∧ 0 < A.det := by
  obtain ⟨B, hB⟩ := hk.isBounded.exists_norm_le
  let L := 2 * (|B| + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  let A : Frame := Matrix.diagonal (fun _ ↦ 1 / L)
  refine ⟨A, fun i x hx y hy ↦ ?_, ?_⟩
  · have hd : A i = Pi.single i (1/L) := by
      ext j
      by_cases h : i = j <;> simp [A, Matrix.diagonal, Ne.symm, *]
    rw [hd, single_dotProduct, Pi.sub_apply, one_div, inv_mul_eq_div, div_le_one hL]
    have hbound (z : Row) (hz : z ∈ K) : |z i| ≤ |B| :=
      (norm_le_pi_norm z i).trans ((hB z hz).trans (le_abs_self B))
    dsimp [L]
    linarith [(abs_le.mp (hbound x hx)).2, (abs_le.mp (hbound y hy)).1]
  · simp only [A, det_diagonal]
    positivity

/-- Among all maximizing matrices, take an extreme point of their compact
level set. Affinity in each row makes every row extreme in the width polar. -/
private theorem exists_extreme_width_frame {K : Set Row} (hk : IsCompact K)
    (hi : (interior K).Nonempty) : ∃ M : Frame, 0 < M.det ∧
      (∀ i, M i ∈ (widthPolar K).extremePoints ℝ) ∧
      ∀ A : Frame, (∀ i, A i ∈ widthPolar K) → A.det ≤ M.det := by
  classical
  let S : Set Frame := Set.univ.pi (fun _ ↦ widthPolar K)
  have compact : IsCompact S := isCompact_univ_pi (fun _ ↦ isCompact_widthPolar hi)
  obtain ⟨P, hP, hpos⟩ := exists_positive_det hk
  have hPS : P ∈ S := mem_univ_pi.mpr hP
  have cont : Continuous (Matrix.det : Frame → ℝ) := continuous_id.matrix_det
  obtain ⟨D, hD, hmax⟩ := compact.exists_isMaxOn ⟨P, hPS⟩ cont.continuousOn
  let F := S ∩ {A : Frame | A.det = D.det}
  have compactF : IsCompact F := compact.inter_right (isClosed_eq cont continuous_const)
  let frameLocallyConvex : LocallyConvexSpace ℝ Frame :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin 3 → Row))
  obtain ⟨M, hM⟩ := compactF.extremePoints_nonempty ⟨D, hD, rfl⟩
  have hm : M.det = D.det := hM.1.2
  refine ⟨M, hm ▸ hpos.trans_le (hmax hPS), ?_, fun A hA ↦ hm ▸ hmax (mem_univ_pi.mpr hA)⟩
  intro i
  refine ⟨mem_univ_pi.mp hM.1.1 i, ?_⟩
  intro v hv w hw hseg
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  let V := M.updateRow i v
  let W := M.updateRow i w
  have upd {z : Row} (hz : z ∈ widthPolar K) : M.updateRow i z ∈ S := by
    apply mem_univ_pi.mpr
    intro k
    by_cases h : k = i
    · simpa [h] using hz
    · simpa [Matrix.updateRow_ne h] using mem_univ_pi.mp hM.1.1 k
  have hV := upd hv
  have hW := upd hw
  have detEq : a * V.det + b * W.det = D.det := by
    dsimp [V, W]
    rw [← hm, ← det_updateRow_smul, ← det_updateRow_smul, ← det_updateRow_add, he,
      updateRow_eq_self]
  have equalMax {p q : ℝ} (hp : p ≤ D.det) (hq : q ≤ D.det) {r s : ℝ}
      (hr : 0 < r) (hs : 0 < s) (hrs : r+s=1) (heq : r*p+s*q=D.det) : p = D.det := by
    by_contra h
    have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hp h) hr
    nlinarith [mul_le_mul_of_nonneg_left hq hs.le, congrArg (· * D.det) hrs]
  have eqV : V.det = D.det := equalMax (hmax hV) (hmax hW) ha hb hab detEq
  have eqW : W.det = D.det := equalMax (hmax hW) (hmax hV) hb ha (by linarith) (by linarith)
  have eqMW : a • V + b • W = M := by
    ext k j
    by_cases hk' : k = i
    · subst k
      exact (by simpa [V, W] using congrFun he j)
    · change a * (M.updateRow i v k j) + b * (M.updateRow i w k j) = M k j
      rw [updateRow_ne hk', updateRow_ne hk',← add_mul, hab, one_mul]
  have eq := hM.2 (show V ∈ F from ⟨hV, eqV⟩) (show W ∈ F from ⟨hW, eqW⟩)
    ⟨a, b, ha, hb, hab, eqMW⟩
  simpa [V] using congrFun eq i

private theorem dot_rep (f : Row →L[ℝ] ℝ) (x : Row) :
    (fun j ↦ f (Pi.single j 1)) ⬝ᵥ x = f x := by
  have he : x = ∑ j, x j • (Pi.single j (1 : ℝ) : Row) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  conv_rhs => rw [he, map_sum]
  simp [dotProduct, mul_comm, smul_eq_mul]

/-- Bipolarity specialized to the coordinate vectors, derived by strict
separation from the compact difference body. -/
private theorem chords_of_polar_bound {K : Set Row} (hk : IsCompact K) (hc : Convex ℝ K)
    (hn : K.Nonempty) (bound : ∀ w ∈ widthPolar K, ∀ i, w i ≤ 1) : AxisChords K := by
  classical
  have hcompact : IsCompact (K-K) := by
    have eq : K-K = (fun z : Row × Row ↦ z.1-z.2) '' (K ×ˢ K) := by
      ext z
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨(x, y),⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩,⟨hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
    rw [eq]
    exact (hk.prod hk).image (continuous_fst.sub continuous_snd)
  have hD (i : Fin 3) : Pi.single i 1 ∈ K-K := by
    by_contra hm
    obtain ⟨f, s, hf, hsep⟩ := geometric_hahn_banach_closed_point (hc.sub hc) hcompact.isClosed hm
    obtain ⟨o, ho⟩ := hn
    have hz : (0 : Row) ∈ K-K := ⟨o, ho, o, ho, sub_self o⟩
    have hs : 0 < s := by simpa using hf 0 hz
    let w : Row := fun j ↦ f (Pi.single j 1)
    have hw : s⁻¹ • w ∈ widthPolar K := by
      intro x hx y hy
      rw [smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul, div_le_one hs]
      exact (dot_rep f _).le.trans (hf _ ⟨x, hx, y, hy, rfl⟩).le
    have h := bound _ hw i
    change s⁻¹ * f (Pi.single i 1) ≤ 1 at h
    rw [← div_eq_inv_mul, div_le_one hs] at h
    exact hsep.not_ge h
  have ex (i : Fin 3) : ∃ a : Row, a ∈ K ∧ a + Pi.single i 1 ∈ K := by
    obtain ⟨b, hb, a, ha, e⟩ := hD i
    exact ⟨a, ha, by simpa [← e] using hb⟩
  choose a ha using ex
  exact ⟨a, ha⟩

private theorem affine_width_position {K : Set Row} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ T : Row ≃ᴬ[ℝ] Row, T '' K ⊆ Cube 1 ∧ AxisChords (T '' K) ∧
      ∀ i : Fin 3, Pi.single i 1 ∈ (widthPolar (T '' K)).extremePoints ℝ := by
  classical
  obtain ⟨M, hpos, hrow, hmax⟩ := exists_extreme_width_frame hk hi
  have hMU : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hpos.ne')
  let L : Row ≃L[ℝ] Row := (M.toLinearEquiv' hMU.nonempty_invertible.some).toContinuousLinearEquiv
  let K' : Set Row := L '' K
  have hk' : IsCompact K' := hk.image L.continuous
  have hc' : Convex ℝ K' := hc.linear_image L.toLinearMap
  have hn' : K'.Nonempty := (hi.mono interior_subset).image L
  have pull (w : Row) : w ∈ widthPolar K' ↔ w ᵥ* M ∈ widthPolar K := by
    constructor
    · intro hw x hx y hy
      have h := hw _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change w ⬝ᵥ (M *ᵥ x - M *ᵥ y) ≤ 1 at h
      rwa [← mulVec_sub, dotProduct_mulVec] at h
    · rintro hw _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change w ⬝ᵥ (M *ᵥ x - M *ᵥ y) ≤ 1
      rw [← mulVec_sub, dotProduct_mulVec]
      exact hw x hx y hy
  have bounds (w) (hw : w ∈ widthPolar K') (i : Fin 3) : w i ≤ 1 := by
    have h := hmax (M.updateRow i (w ᵥ* M)) (fun k ↦ by
      by_cases h : k = i
      · simpa [h] using (pull w).mp hw
      · simpa [updateRow_ne h] using (hrow k).1)
    rw [vecMul_eq_sum, det_updateRow_sum, smul_eq_mul] at h
    exact (mul_le_mul_iff_left₀ hpos).mp (by simpa using h)
  have ex (i : Fin 3) : Pi.single i 1 ∈ (widthPolar K').extremePoints ℝ := by
    have eid : Pi.single i 1 ᵥ* M = M i := single_one_vecMul i M
    refine ⟨(pull _).mpr (eid ▸ (hrow i).1), ?_⟩
    rintro v hv w hw ⟨a, b, ha, hb, hab, he⟩
    apply (vecMul_injective_of_isUnit hMU)
    change v ᵥ* M = Pi.single i 1 ᵥ* M
    rw [eid]
    apply (hrow i).2 ((pull v).mp hv) ((pull w).mp hw)
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← smul_vecMul,← smul_vecMul,← add_vecMul, he, eid]
  obtain ⟨a, ha⟩ := chords_of_polar_bound hk' hc' hn' bounds
  let p : Row := fun i ↦ a i i
  let T := L.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.constVAdd ℝ Row (-p))
  have image : T '' K = (fun x : Row ↦ x-p) '' K' := by
    ext x
    simp only [T, K', Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨L y, ⟨y, hy, rfl⟩, by change L y-p = -p + L y; abel⟩
    · rintro ⟨_,⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by change -p + L y = L y-p; abel⟩
  refine ⟨T, ?_⟩
  rw [image]
  have wd (i) (x y : Row) (hx : x ∈ K') (hy : y ∈ K') : x i-y i ≤ 1 := by
    simpa [single_dotProduct] using (ex i).1 x hx y hy
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    have lb : a i i + 1 - x i ≤ 1 := by
      simpa using wd i _ x (ha i).2 hx
    exact ⟨by change 0 ≤ x i-a i i; linarith, wd i x (a i) hx (ha i).1⟩
  · refine ⟨fun i ↦ a i-p, fun i ↦ ⟨⟨_,(ha i).1, rfl⟩,⟨_,(ha i).2, ?_⟩⟩⟩
    change (a i + Pi.single i 1) - p = (a i - p) + Pi.single i 1
    abel
  · have eq : widthPolar ((fun x : Row ↦ x-p) '' K') = widthPolar K' := by
      ext w
      constructor
      · intro hw x hx y hy
        simpa using hw _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      · rintro hw _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        simpa using hw x hx y hy
    rwa [eq]

section

variable {n : ℕ}
private abbrev Space (n : ℕ) := Fin n → ℝ

/-- Unit tangent directions described by all supporting linear functionals. -/
private def unitTangents (K : Set (Space n)) (c : Space n) : Set (Space n) :=
  {v | ‖v‖ = 1 ∧ ∀ f : Space n →L[ℝ] ℝ, (∀ x ∈ K, f x ≤ f c) → f v ≤ 0}

private theorem compact_unitTangents (K : Set (Space n)) (c : Space n) :
    IsCompact (unitTangents K c) := by
  let S := sphere (0 : Space n) 1
  have heq : unitTangents K c = S ∩ ⋂ (f : Space n →L[ℝ] ℝ) (_ : ∀ x ∈ K, f x ≤ f c),
      {v | f v ≤ 0} := by
    ext v
    simp [unitTangents, S]
  rw [heq]
  exact (isCompact_sphere _ _).inter_right (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_le f.continuous continuous_const)

/-- Quantitative sharpness at a facet contact. -/
private def Sharp (K : Set (Space n)) (c : Space n) (i : Fin n) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ y ∈ K, e * ‖y-c‖ ≤ |y i - c i|

private theorem sharp_of_no_tangent {K : Set (Space n)} {c : Space n} {i : Fin n}
    (none : ∀ v ∈ unitTangents K c, v i ≠ 0) : Sharp K c i := by
  let S := unitTangents K c
  obtain ⟨e, he, hl⟩ : ∃ e : ℝ, 0 < e ∧ ∀ v ∈ S, e ≤ |v i| := by
    by_cases h : S.Nonempty
    · obtain ⟨v, hv, hm⟩ := (compact_unitTangents K c).exists_isMinOn h
        ((continuous_apply i).abs.continuousOn)
      exact ⟨|v i|, abs_pos.mpr (none v hv), fun z hz ↦ hm hz⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ (h ⟨z, hz⟩).elim⟩
  refine ⟨e, he, fun y hy ↦ ?_⟩
  by_cases eq : y = c
  · simp [eq]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  let v := ‖y-c‖⁻¹ • (y-c)
  have hv : v ∈ S := by
    constructor
    · simp [v, norm_smul, hp.ne']
    · intro f hf
      simpa [v] using (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le
        (sub_nonpos.mpr (hf y hy)))
  have hb := hl v hv
  apply (le_div_iff₀ hp).mp
  simpa [v, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hp] using hb

/-- A missed facet contact must be sharp. The body may extend beyond the
cube, as happens after the four upper cuts. -/
private theorem sharp_of_missed_contact {K : Set (Space n)} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty)
    {ι : Type*} (u : ι → Space n) {d : ℝ} {i : Fin n} {c : Space n} (hcf : c ∈ Cube d)
    (cover : ∀ y ∈ Cube d, y i = c i → (∃ j, j ≠ i ∧ OnSide d (y j)) →
      ∃ a, y ∈ light K (u a))
    (miss : ∀ a, c ∉ light K (u a)) : Sharp K c i := by
  apply sharp_of_no_tangent
  intro v hv hzero
  have hn : v ≠ 0 := by intro h; simpa [h] using hv.1
  obtain ⟨t, ht, hy, j, hj, hside⟩ := ray_to_side hcf (s := 0) le_rfl (v := -v)
    (by simpa using hcf) (neg_ne_zero.mpr hn)
  have hji : j ≠ i := by intro eq; subst j; exact hj (by simp [hzero])
  obtain ⟨a, ha⟩ := cover _ hy (by simp [hzero]) ⟨j, hji, hside⟩
  obtain ⟨f, hf, hs⟩ := separate_missed_light hc hi (miss a)
  have h := hs _ ha
  have htang := hv.2 f hf
  simp at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht htang]

end

/-- Two sharp contacts at the ends of a full chord give a nontrivial
segment in the width polar through its coordinate functional. -/
private theorem opposite_not_both_sharp {K : Set Row} (hcube : K ⊆ Cube 1) {i : Fin 3} {a : Row}
    (ha : a ∈ K) (hb : a + Pi.single i 1 ∈ K)
    (hext : Pi.single i 1 ∈ (widthPolar K).extremePoints ℝ) :
    ¬ (Sharp K a i ∧ Sharp K (a + Pi.single i 1) i) := by
  rintro ⟨⟨s, hs, hsK⟩, ⟨t, ht, htK⟩⟩
  let b := a + Pi.single i 1
  have ha0 : a i = 0 := by
    have hu : a i + 1 ≤ 1 := by simpa using (hcube hb i).2
    exact le_antisymm (by linarith) (hcube ha i).1
  have hb1 : b i = 1 := by simp [b, ha0]
  obtain ⟨j, hji⟩ := exists_ne i
  have hbj : b j = a j := by simp [b, hji]
  let e := min s t
  have he : 0 < e := lt_min hs ht
  have bound (x : Row) (hx : x ∈ K) (y : Row) (hy : y ∈ K) :
      e * |x j - y j| ≤ 1 - x i + y i := by
    have hx' := htK x hx
    change t * ‖x - b‖ ≤ |x i - b i| at hx'
    rw [hb1, abs_of_nonpos (sub_nonpos.mpr (hcube hx i).2)] at hx'
    have hy' := hsK y hy
    rw [ha0, sub_zero, abs_of_nonneg (hcube hy i).1] at hy'
    have hu : e * |x j-b j| ≤ 1-x i :=
      (mul_le_mul (min_le_right s t) (norm_le_pi_norm (x - b) j) (abs_nonneg _) ht.le).trans
        (by linarith)
    have hl : e * |y j-a j| ≤ y i :=
      (mul_le_mul (min_le_left s t) (norm_le_pi_norm (y-a) j) (abs_nonneg _) hs.le).trans hy'
    have hab := abs_sub_le (x j) (b j) (y j)
    rw [hbj, abs_sub_comm (a j) (y j)] at hab
    rw [hbj] at hu
    calc
      _ ≤ e * (|x j-a j|+|y j-a j|) := mul_le_mul_of_nonneg_left hab he.le
      _ ≤ _ := by linarith
  let p : Row := Pi.single i 1 + Pi.single j e
  let q : Row := Pi.single i 1 - Pi.single j e
  have hp : p ∈ widthPolar K := by
    intro x hx y hy
    have h := (mul_le_mul_of_nonneg_left (le_abs_self (x j-y j)) he.le).trans (bound x hx y hy)
    simp [p, add_dotProduct, single_dotProduct]
    linarith
  have hq : q ∈ widthPolar K := by
    intro x hx y hy
    have h := (mul_le_mul_of_nonneg_left (neg_le_abs (x j-y j)) he.le).trans (bound x hx y hy)
    simp [q, sub_dotProduct, single_dotProduct]
    linarith
  have eq := hext.2 hp hq (show Pi.single i 1 ∈ openSegment ℝ p q from by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k
    change (1/2 : ℝ) * ((Pi.single i 1 : Row) k + (Pi.single j e : Row) k) +
      (1/2 : ℝ) * ((Pi.single i 1 : Row) k - (Pi.single j e : Row) k) = (Pi.single i 1 : Row) k
    ring)
  exact he.ne' (by simpa [p, hji] using congrFun eq j)

private theorem cube_fill {K : Set Row} (hc : Convex ℝ K) {ι : Type*} (u : ι → Row)
    {d : ℝ} {c : Row} (ck : c ∈ K) (cf : c ∈ Cube d) (lit : ∃ a, c ∈ light K (u a))
    (boundary : ∀ y ∈ Cube d, ∀ j, OnSide d (y j) → ∃ a, y ∈ light K (u a)) :
    ∀ x ∈ Cube d, ∃ a, x ∈ light K (u a) := by
  intro x hx
  by_cases eq : x = c
  · simpa [eq] using lit
  obtain ⟨t, ht, hy, j, _, hj⟩ := ray_to_side cf (s := 1) zero_le_one
    (v := x-c) (by simpa using hx) (sub_ne_zero.mpr eq)
  obtain ⟨a, ha⟩ := boundary _ hy j hj
  have hp := zero_lt_one.trans_le ht
  have hm := light_mix hc ck ha (inv_pos.mpr hp) ((inv_le_one₀ hp).mpr ht)
  refine ⟨a, ?_⟩
  convert hm using 1
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, sub_smul]
  abel


private abbrev CubeEdge := Fin 3 × Bool × Bool

private def edgeVertex (e : CubeEdge) (j : Fin 3) : ℕ :=
  if j = e.1 then 0 else if j = e.1 + 1 then e.2.1.toNat else e.2.2.toNat

private def edgeLevel (e : CubeEdge) : ℕ := e.2.1.toNat + e.2.2.toNat

private theorem edgeVertex_self (e : CubeEdge) : edgeVertex e e.1 = 0 := by
  simp [edgeVertex]

private theorem edgeVertex_le_one (e : CubeEdge) (j : Fin 3) : edgeVertex e j ≤ 1 := by
  rcases e with ⟨i, a, b⟩
  cases a <;> cases b <;> simp [edgeVertex, apply_ite (· ≤ 1)]

private theorem edge_of_fixed_bits :
    ∀ (i : Fin 3) (b : Fin 3 → Bool), ∃ e : CubeEdge,
      e.1 = i ∧ ∀ j, j ≠ i → edgeVertex e j = (b j).toNat := by
  decide

private theorem edgeLevel_parent :
    ∀ e f : CubeEdge, edgeVertex e f.1 = 1 →
      (∀ k, k ≠ f.1 → edgeVertex f k = edgeVertex e k) → edgeLevel e = edgeLevel f + 1 := by
  decide

private theorem remaining_coordinate :
    ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, ∀ l, l ≠ k → l = i ∨ l = j := by
  decide

private def edgeGap (e : CubeEdge) : ℝ := (1 / 4 : ℝ) ^ (edgeLevel e + 1)

private theorem edgeGap_pos (e : CubeEdge) : 0 < edgeGap e :=
  pow_pos (by norm_num) _

private theorem edgeGap_le (e : CubeEdge) : edgeGap e ≤ 1 / 4 := by
  rw [edgeGap, pow_succ]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

private def skeletonLo (e : Option CubeEdge) : Row :=
  e.elim 0 fun e j ↦ (edgeVertex e j : ℝ) + if j = e.1 then edgeGap e else 0

private def skeletonHi (e : Option CubeEdge) : Row :=
  e.elim (fun _ ↦ 1 / 4) fun e j ↦ (edgeVertex e j : ℝ) +
    if j = e.1 then 1 else edgeGap e / 4

private theorem skeletonLo_le_hi (e : Option CubeEdge) : skeletonLo e ≤ skeletonHi e := by
  cases e with
  | none =>
    intro j
    norm_num [skeletonLo, skeletonHi]
  | some e =>
    intro j
    dsimp [skeletonLo, skeletonHi]
    by_cases hj : j = e.1
    · simp only [ite_eq_left hj, add_le_add_iff_left]
      linarith [edgeGap_le e]
    · simp only [ite_eq_right hj, add_le_add_iff_left]
      linarith [edgeGap_pos e]

private theorem skeleton_width (e : Option CubeEdge) :
    ∑ j, (skeletonHi e j - skeletonLo e j) < 1 := by
  cases e with
  | none => norm_num [skeletonLo, skeletonHi, Fin.sum_univ_three]
  | some e =>
    have width (j : Fin 3) :
        skeletonHi (some e) j - skeletonLo (some e) j =
          (if j = e.1 then (1 - edgeGap e) - edgeGap e / 4 else 0) + edgeGap e / 4 := by
      by_cases hj : j = e.1
      · simp only [skeletonHi, skeletonLo, Option.elim_some, ite_eq_left hj]
        ring
      · simp [skeletonHi, skeletonLo, hj]
    simp only [width, Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [edgeGap_pos e]

/-- Each edge box reaches its far vertex and extends along the outgoing edges there. -/
private theorem skeleton_boxes_cover {x : Row} (hx : x ∈ Cube 1)
    {i j : Fin 3} (hij : i ≠ j) (hi : OnSide 1 (x i)) (hj : OnSide 1 (x j)) :
    ∃ e : Option CubeEdge, x ∈ Icc (skeletonLo e) (skeletonHi e) := by
  classical
  obtain ⟨k, hk⟩ := remaining_coordinate i j hij
  let b (l : Fin 3) : Bool := decide (x l = 1)
  obtain ⟨e, rfl, he⟩ := edge_of_fixed_bits k b
  have hxbase (l : Fin 3) (hl : l ≠ e.1) : x l = edgeVertex e l := by
    rw [he l hl]
    have hs : OnSide 1 (x l) := by
      rcases hk l hl with rfl | rfl
      · exact hi
      · exact hj
    rcases hs with h | h <;> simp [b, h]
  by_cases hstart : edgeGap e ≤ x e.1
  · refine ⟨some e, ⟨fun l ↦ ?_, fun l ↦ ?_⟩⟩
    · by_cases hl : l = e.1
      · simpa [skeletonLo, hl, edgeVertex_self] using hstart
      · simp [skeletonLo, hl, hxbase l hl]
    · by_cases hl : l = e.1
      · simpa [skeletonHi, hl, edgeVertex_self] using (hx e.1).2
      · have hg : 0 ≤ edgeGap e / 4 := div_nonneg (edgeGap_pos e).le (by norm_num)
        simp [skeletonHi, hl, hxbase l hl, hg]
  by_cases hparent : ∃ l, edgeVertex e l = 1
  · obtain ⟨l, hl⟩ := hparent
    let c (j : Fin 3) : Bool := decide (edgeVertex e j = 1)
    obtain ⟨f, rfl, hf⟩ := edge_of_fixed_bits l c
    have hfix (j : Fin 3) (hj : j ≠ f.1) : edgeVertex f j = edgeVertex e j := by
      rw [hf j hj]
      by_cases h : edgeVertex e j = 1
      · simp [c, h]
      · have h0 : edgeVertex e j = 0 := by have := edgeVertex_le_one e j; omega
        simp [c, h0]
    have hne : f.1 ≠ e.1 := by
      intro h
      simp [h, edgeVertex_self] at hl
    have hgap : edgeGap f / 4 = edgeGap e := by
      rw [edgeGap, edgeGap, edgeLevel_parent e f hl hfix, pow_succ]
      ring
    have htop : x f.1 = 1 := by simpa [hl] using hxbase f.1 hne
    refine ⟨some f, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · by_cases hj : j = f.1
      · simpa [skeletonLo, hj, edgeVertex_self, htop] using
          (edgeGap_le f).trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
      · by_cases hje : j = e.1
        · subst j
          simpa [skeletonLo, hne.symm, hfix e.1 hne.symm, edgeVertex_self] using (hx e.1).1
        · simp [skeletonLo, hj, hfix j hj, hxbase j hje]
    · by_cases hj : j = f.1
      · simp [skeletonHi, hj, htop, edgeVertex_self]
      · by_cases hje : j = e.1
        · subst j
          simpa [skeletonHi, hne.symm, hfix e.1 hne.symm, edgeVertex_self, hgap] using
            le_of_not_ge hstart
        · have hn : 0 ≤ edgeGap f / 4 := div_nonneg (edgeGap_pos f).le (by norm_num)
          simp [skeletonHi, hj, hfix j hj, hxbase j hje, hn]
  · refine ⟨none, ⟨fun l ↦ (hx l).1, fun l ↦ ?_⟩⟩
    by_cases hl : l = e.1
    · exact hl ▸ (le_of_not_ge hstart).trans (edgeGap_le e)
    · have h0 : edgeVertex e l = 0 := by
        have := edgeVertex_le_one e l
        have hn : edgeVertex e l ≠ 1 := fun h ↦ hparent ⟨l, h⟩
        omega
      norm_num [skeletonHi, hxbase l hl, h0]


/-- A full chord supplies a contact on each facet. The skeleton directions cover a
contact unless it is sharp, and the opposite contacts cannot both be sharp. -/
private theorem cube_illumination {K : Set Row} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (box : K ⊆ Cube 1) (chords : AxisChords K)
    (extreme : ∀ i : Fin 3, Pi.single i 1 ∈ (widthPolar K).extremePoints ℝ) :
    ∃ u : Fin 16 → Row, ∀ x ∈ K, ∃ a, x ∈ light K (u a) := by
  classical
  choose u hu using fun e : Option CubeEdge ↦
    axis_box_light hc hi chords (skeletonLo e) (skeletonHi e)
      (skeletonLo_le_hi e) (skeleton_width e)
  have sk {x : Row} (hx : x ∈ Cube 1) {i j : Fin 3}
      (hij : i ≠ j) (hxi : OnSide 1 (x i)) (hxj : OnSide 1 (x j)) :
      ∃ e, x ∈ light K (u e) := by
    obtain ⟨e, he⟩ := skeleton_boxes_cover hx hij hxi hxj
    exact ⟨e, hu e he⟩
  obtain ⟨a, ha⟩ := chords
  obtain ⟨o, ho⟩ := hi
  let b (i : Fin 3) := a i + Pi.single i 1
  have ha0 (i : Fin 3) : a i i = 0 := by
    have hu : a i i + 1 ≤ 1 := by simpa [b] using (box (ha i).2 i).2
    exact le_antisymm (by linarith) (box (ha i).1 i).1
  have hb1 (i : Fin 3) : b i i = 1 := by simp [b, ha0 i]
  let c (i : Fin 3) := if Sharp K (a i) i then a i else b i
  let lights : Option CubeEdge ⊕ Fin 3 → Row := Sum.elim u (fun i ↦ o - c i)
  have contact (i : Fin 3) (p : Row) (hp : p ∈ K) (hs : OnSide 1 (p i))
      (hchoice : Sharp K p i → c i = p) : ∃ j, p ∈ light K (lights j) := by
    by_cases h : Sharp K p i
    · refine ⟨Sum.inr i, 1, zero_lt_one, ?_⟩
      change p + (1 : ℝ) • (o - c i) ∈ interior K
      simpa only [one_smul, hchoice h, add_comm p, sub_add_cancel] using ho
    · have covered : ∃ e, p ∈ light K (u e) := by
        by_contra! miss
        apply h
        apply sharp_of_missed_contact hc ⟨o, ho⟩ u (box hp) _ miss
        rintro y hy hyi ⟨j, hji, hj⟩
        exact sk hy (Ne.symm hji) (hyi ▸ hs) hj
      obtain ⟨e, he⟩ := covered
      exact ⟨Sum.inl e, he⟩
  have fillFacet (i : Fin 3) (p : Row) (hp : p ∈ K) (hs : OnSide 1 (p i))
      (hchoice : Sharp K p i → c i = p) {x : Row} (hx : x ∈ Cube 1) (heq : x i = p i) :
      ∃ e, x ∈ light K (lights e) := by
    by_cases h : x = p
    · simpa only [h] using contact i p hp hs hchoice
    · apply facet_except_contact hc lights (i := i) _ hp (box hp) rfl hx heq h
      rintro y hy hyi ⟨j, hji, hj⟩
      obtain ⟨e, he⟩ := sk hy (Ne.symm hji) (hyi ▸ hs) hj
      exact ⟨Sum.inl e, he⟩
  have boundary (x : Row) (hx : x ∈ Cube 1) (i : Fin 3) (hs : OnSide 1 (x i)) :
      ∃ e, x ∈ light K (lights e) := by
    rcases hs with hlo | hhi
    · apply fillFacet i (a i) (ha i).1 (Or.inl (ha0 i)) _ hx (hlo.trans (ha0 i).symm)
      intro h
      simp [c, h]
    · apply fillFacet i (b i) (ha i).2 (Or.inr (hb1 i)) _ hx (hhi.trans (hb1 i).symm)
      intro h
      have hlow : ¬ Sharp K (a i) i := fun hl ↦
        opposite_not_both_sharp box (ha i).1 (ha i).2 (extreme i) ⟨hl, h⟩
      simp [c, hlow]
  have hoLit : o ∈ light K (lights (Sum.inl none)) := interior_subset_light _ _ ho
  let index : (Option CubeEdge ⊕ Fin 3) ≃ Fin 16 :=
    (Fintype.equivFin _).trans (finCongr (by norm_num [CubeEdge, Fintype.card_prod]))
  refine ⟨lights ∘ index.symm, fun x hx ↦ ?_⟩
  obtain ⟨e, he⟩ := cube_fill hc lights (interior_subset ho) (box (interior_subset ho))
    ⟨Sum.inl none, hoLit⟩ boundary x (box hx)
  exact ⟨index e, by simpa using he⟩

end

@[expose] public section

/-- **Papadoperakis's bound for Hadwiger's covering problem in dimension 3.** Every convex body
$K \subseteq \mathbb{R}^3$ is covered by $16$ translates of its interior $\operatorname{int} K$,
repetitions allowed.

Source: Papadoperakis (1999), reported in Arman, Bondarenko and Prymak,
arXiv:2404.00547v1, introduction. -/
public theorem papadoperakis1999UpperBound : UniformInteriorTranslateBound 3 16 := by
  classical
  intro K hK
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let K' : Set Row := E '' K
  have hi' : (interior K').Nonempty := by
    change (interior (E.toHomeomorph '' K)).Nonempty
    rw [← E.toHomeomorph.image_interior K]
    exact hK.2.2.image E
  obtain ⟨T, hbox, hchords, hextreme⟩ :=
    affine_width_position (hK.1.image E.continuous) (hK.2.1.linear_image E.toLinearMap) hi'
  let A := E.toContinuousAffineEquiv.trans T
  have hinterior : A '' interior K = interior (T '' K') := by
    calc
      _ = interior (A '' K) := A.toHomeomorph.image_interior K
      _ = _ := congrArg interior (Set.image_image (⇑T) (⇑E) K).symm
  have hconvex : Convex ℝ (T '' K') :=
    (hK.2.1.linear_image E.toLinearMap).affine_image T.toAffineEquiv.toAffineMap
  obtain ⟨u, hu⟩ := cube_illumination hconvex (hinterior ▸ hK.2.2.image A) hbox hchords hextreme
  let w (i : Fin 16) := A.toAffineEquiv.linear.symm (u i)
  obtain ⟨d, hd⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  let v (i : Fin 16) := if w i = 0 then ‖d‖⁻¹ • d else ‖w i‖⁻¹ • w i
  have norm_unit (p : EuclideanSpace ℝ (Fin 3)) (hp : p ≠ 0) : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  have hv (i : Fin 16) : ‖v i‖ = 1 := by
    by_cases h : w i = 0
    · simpa only [v, ite_eq_left h] using norm_unit d hd
    · simpa only [v, ite_eq_right h] using norm_unit (w i) h
  apply (directionalInteriorFormulationsEquivalent 3 (by decide) K hK 16).mp
  apply illuminatedByDirections_of_nonnegativeSteps v hv
  intro x hx
  have hxK : x ∈ K := hK.1.isClosed.closure_eq ▸ frontier_subset_closure hx
  obtain ⟨i, t, ht, hi⟩ := hu (A x) ⟨E x, ⟨x, hxK, rfl⟩, rfl⟩
  have hmap : A (x + t • w i) = A x + t • u i := by
    simpa [w, add_comm] using A.toAffineEquiv.map_vadd x (t • w i)
  have hstep : x + t • w i ∈ interior K := by
    rw [← hmap, ← hinterior] at hi
    obtain ⟨y, hy, hyx⟩ := hi
    exact A.injective hyx ▸ hy
  have hw : w i ≠ 0 := by
    intro h
    exact hx.2 (by simpa [h] using hstep)
  refine ⟨i, t * ‖w i‖, mul_nonneg ht.le (norm_nonneg _), ?_⟩
  simpa [v, hw, smul_smul, mul_assoc, (norm_ne_zero_iff.mpr hw)] using hstep

end

end ConvexCovering

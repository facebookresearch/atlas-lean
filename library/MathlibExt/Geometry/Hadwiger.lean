/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hadwiger's theorem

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.ConvexGeometry.Hadwiger` —
hadwiger (manifest `manifests/problems/hadwiger.toml`, rev 1, submitter Kim Morrison,
status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Geometry.HadwigerWanted` namespace. Mathematical
statements are unchanged. The wanted theorem is now proved below.
Source: H. Hadwiger (1937). Listed as §31 in O. Knill, Some Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Closeds

namespace MathlibExt.Geometry.HadwigerWanted
namespace ConvexGeometry

@[expose] public section

/-!
# Hadwiger's theorem

§31 of Oliver Knill's *Some Fundamental Theorems in Mathematics*. The real
vector space of continuous, rigid-motion-invariant valuations on convex
bodies in `ℝⁿ` has dimension `n + 1` (a basis being the intrinsic volumes,
the coefficients of the Steiner polynomial `Vol(K + tB)`).

We use volumes of parallel bodies for the lower bound, without constructing the
intrinsic volumes. For the upper bound we restrict to a hyperplane, then determine
a valuation vanishing on lower-dimensional bodies by its value on one simplex.

The additivity clause is stated over four convex bodies `A B C D` with
`↑A = ↑C ∪ ↑D`, `↑B = ↑C ∩ ↑D`; when `C ∩ D` is empty no body `B` exists
and that case is dropped (mathlib's `ConvexBody` is nonempty).
-/

/-- **Model space for convex bodies.** For a natural number $n$, $E_n$ is the real Euclidean
space $\mathbb{R}^n$ with its standard inner product and Euclidean norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Continuous invariant valuation.** For a natural number $n$, a real-valued function $f$ on
the convex bodies (nonempty compact convex subsets) of the Euclidean space $\mathbb{R}^n$ is a
continuous invariant valuation if: $f$ is continuous for the Hausdorff metric;
$f(A) + f(B) = f(C) + f(D)$ for all convex bodies $A, B, C, D$ with $A = C \cup D$ and
$B = C \cap D$; $f(e(A)) = f(A)$ for every convex body $A$ and every linear isometry $e$ of
$\mathbb{R}^n$; and $f(A + t) = f(A)$ for every convex body $A$ and every $t \in \mathbb{R}^n$. -/
def IsValuation {n : ℕ} (f : ConvexBody (E n) → ℝ) : Prop :=
  Continuous f ∧
  (∀ A B C D : ConvexBody (E n),
      (A : Set (E n)) = (C : Set (E n)) ∪ (D : Set (E n)) →
      (B : Set (E n)) = (C : Set (E n)) ∩ (D : Set (E n)) →
      f A + f B = f C + f D) ∧
  (∀ A B : ConvexBody (E n), ∀ e : E n ≃ₗᵢ[ℝ] E n,
      (B : Set (E n)) = e '' (A : Set (E n)) → f B = f A) ∧
  (∀ A B : ConvexBody (E n), ∀ t : E n,
      (B : Set (E n)) = (· + t) '' (A : Set (E n)) → f A = f B)

/-- **The space of continuous invariant valuations.** For a natural number $n$, the continuous
invariant valuations on the convex bodies of $\mathbb{R}^n$ form a real linear subspace of the
vector space of all functions from the convex bodies of $\mathbb{R}^n$ to $\mathbb{R}$. -/
noncomputable def valuations (n : ℕ) : Submodule ℝ (ConvexBody (E n) → ℝ) where
  carrier := {f | IsValuation f}
  add_mem' := by
    rintro f g ⟨hfc, hfa, hfi, hft⟩ ⟨hgc, hga, hgi, hgt⟩
    refine ⟨hfc.add hgc, fun A B C D hU hI => ?_, fun A B e hB => ?_, fun A B t hB => ?_⟩
    · have h₁ := hfa A B C D hU hI
      have h₂ := hga A B C D hU hI
      simp only [Pi.add_apply]
      linarith
    · simp only [Pi.add_apply, hfi A B e hB, hgi A B e hB]
    · simp only [Pi.add_apply, hft A B t hB, hgt A B t hB]
  zero_mem' :=
    ⟨continuous_zero, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hfc, hfa, hfi, hft⟩
    refine ⟨hfc.const_smul c, fun A B C D hU hI => ?_, fun A B e hB => ?_, fun A B t hB => ?_⟩
    · have h := hfa A B C D hU hI
      simp only [Pi.smul_apply]
      rw [← smul_add, ← smul_add, h]
    · simp only [Pi.smul_apply, hfi A B e hB]
    · simp only [Pi.smul_apply, hft A B t hB]

end

noncomputable section

open scoped Pointwise Topology
open Metric MeasureTheory Set Filter

variable {n : ℕ}

/-! ### Parallel volumes -/

private def parallel (r : ℝ) (A : ConvexBody (E n)) : ℝ :=
  volume.real ((A : Set (E n)) + closedBall 0 r)

private lemma vol_translate {s : Set (E n)} (hs : IsCompact s) (x : E n) :
    volume.real (s + {x}) = volume.real s := by
  rw [add_singleton, image_add_right]
  exact (measurePreserving_add_right _ _).measureReal_preimage hs.measurableSet.nullMeasurableSet

/-- With a point of `B` as center, the enlarged parallel body fits inside a homothet. -/
private lemma parallel_le {r : ℝ} (hr : 0 < r) (A B : ConvexBody (E n)) :
    parallel r A ≤ (1 + 2 * dist A B / r) ^ n * parallel r B := by
  by_cases he : A = B
  · simp [he]
  let d := 2 * dist A B
  have hd : dist A B < d := by simpa [d, two_mul] using dist_pos.mpr he
  have hd' := dist_nonneg.trans hd.le
  let t := d / r
  have ht : 0 ≤ t := div_nonneg hd' hr.le
  obtain ⟨b, hb⟩ := B.nonempty
  let s := (B : Set (E n)) + closedBall 0 r
  have hs := B.isCompact.add (isCompact_closedBall 0 r)
  have hsub : (A : Set (E n)) ⊆ (B : Set (E n)) + closedBall 0 d := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx
      (show hausdorffDist (A : Set (E n)) B < d from hd) ConvexBody.hausdorffEDist_ne_top
    exact ⟨y, hy, x - y, by simpa [mem_closedBall, dist_eq_norm] using hxy.le, by simp⟩
  have h : ((A : Set (E n)) + closedBall 0 r) + {t • b} ⊆ (1 + t) • s := by
    rw [(B.convex.add (convex_closedBall 0 r)).add_smul zero_le_one ht, one_smul]
    refine (Set.add_subset_add_right (Set.add_subset_add_right hsub)).trans ?_
    rw [add_right_comm (B : Set (E n)), add_assoc]
    apply Set.add_subset_add_left
    rw [show closedBall (0 : E n) d = t • closedBall (0 : E n) r by
      rw [_root_.smul_closedBall t _ hr.le, smul_zero, Real.norm_eq_abs, abs_of_nonneg ht,
        div_mul_cancel₀ _ hr.ne']]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, _, rfl, rfl⟩
    exact ⟨b + z, ⟨b, hb, z, hz, rfl⟩, by simp only [smul_add, add_comm]⟩
  unfold parallel
  rw [← vol_translate (A.isCompact.add (isCompact_closedBall 0 r)) (t • b)]
  apply (measureReal_mono (μ := volume) h (hs.smul (1 + t)).measure_lt_top.ne).trans_eq
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg _ (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin]
  rfl

private lemma parallel_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (parallel (n := n) r) := by
  refine continuous_iff_continuousAt.mpr fun A => ?_
  let c (B : ConvexBody (E n)) := (1 + 2 * dist A B / r) ^ n
  have hc : Tendsto c (𝓝 A) (𝓝 1) := by
    have h : Continuous c := by unfold c; fun_prop
    simpa [c] using h.tendsto A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun B => parallel r A / c B) (𝓝 A) (𝓝 (parallel r A)) by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := parallel r A)).div hc one_ne_zero)
    (show Tendsto (fun B => c B * parallel r A) (𝓝 A) (𝓝 (parallel r A)) by
      simpa using hc.mul_const (parallel r A)) (fun B => ?_) (fun B => ?_)
  · exact (div_le_iff₀' (show 0 < c B by unfold c; positivity)).mpr (parallel_le hr A B)
  · simpa [c, dist_comm B A] using parallel_le hr B A

private lemma parallel_valuation {r : ℝ} (hr : 0 < r) : IsValuation (parallel (n := n) r) := by
  have hc (K : ConvexBody (E n)) := K.isCompact.add (isCompact_closedBall 0 r)
  refine ⟨parallel_continuous hr, ?_, ?_, ?_⟩
  · intro A B C D hu hi
    have he : (B : Set (E n)) + closedBall 0 r =
        ((C : Set (E n)) + closedBall 0 r) ∩ ((D : Set (E n)) + closedBall 0 r) := by
      rw [hi]
      refine Subset.antisymm (subset_inter (Set.add_subset_add_right inter_subset_left)
        (Set.add_subset_add_right inter_subset_right)) ?_
      rintro x ⟨⟨c, hC, u, hu', hcu⟩, ⟨d, hD, v, hv', hdv⟩⟩
      have hs : segment ℝ c d ⊆ (C : Set (E n)) ∪ D := by
        rw [← hu]; apply A.convex.segment_subset <;> rw [hu]
        · exact Or.inl hC
        · exact Or.inr hD
      have ht : segment ℝ c d ⊆ closedBall x r := by
        apply (convex_closedBall x r).segment_subset
        · simpa [← hcu, mem_closedBall, dist_eq_norm] using hu'
        · simpa [← hdv, mem_closedBall, dist_eq_norm] using hv'
      obtain ⟨y, hy, hy'⟩ := isPreconnected_closed_iff.mp (convex_segment c d).isPreconnected
        _ _ C.isClosed D.isClosed hs ⟨c, left_mem_segment .., hC⟩ ⟨d, right_mem_segment .., hD⟩
      exact ⟨y, hy', x - y, by simpa [mem_closedBall, dist_comm y x, dist_eq_norm] using ht hy,
        by simp⟩
    unfold parallel
    rw [hu, Set.union_add, he]
    exact measureReal_union_add_inter (hc D).measurableSet (hc C).measure_lt_top.ne
      (hc D).measure_lt_top.ne
  · intro A B e h
    unfold parallel
    have he : (B : Set (E n)) + closedBall 0 r = e '' ((A : Set (E n)) + closedBall 0 r) := by
      rw [h, Set.image_add, e.image_closedBall, map_zero]
    rw [← e.measurePreserving.measureReal_preimage (hc B).measurableSet.nullMeasurableSet,
      he, Set.preimage_image_eq _ e.injective]
  · intro A B t h
    unfold parallel
    rw [h, ← add_singleton, add_right_comm, vol_translate (hc A)]

private lemma unitVol_pos (n : ℕ) : 0 < volume.real (ball (0 : E n) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top

/-- Evaluate parallel volumes at reciprocal radii, scaling column `j` by its radius to
power `-n`. The resulting matrix is a Vandermonde congruence of a positive diagonal. -/
private lemma parallel_lower (n : ℕ) [Module.Finite ℝ (valuations n)] :
    n + 1 ≤ Module.finrank ℝ (valuations n) := by
  let r (i : Fin (n + 1)) := (i.val : ℝ) + 1
  have hr (i) : 0 < r i := by unfold r; positivity
  let K (j) : ConvexBody (E n) := ⟨closedBall 0 (r j)⁻¹, convex_closedBall _ _,
    isCompact_closedBall _ _, ⟨0, mem_closedBall_self (inv_nonneg.mpr (hr j).le)⟩⟩
  let V (i) : valuations n := ⟨parallel (r i), parallel_valuation (hr i)⟩
  let L : valuations n →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun f j => f.val (K j) * r j ^ n
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp [mul_assoc] }
  let c := volume.real (ball (0 : E n) 1)
  let w (i : Fin (n + 1)) := (n.choose i.val : ℝ) * c
  let M := Matrix.vandermonde r
  have hM : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (by
    intro i j h; simpa [r, Fin.ext_iff] using h)
  have hD : (Matrix.diagonal w).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero
      (by exact_mod_cast (Nat.choose_pos (show i.val ≤ n by omega)).ne') (unitVol_pos n).ne'
  have h : LinearIndependent ℝ V := by
    apply LinearIndependent.of_comp L
    have he : L ∘ V = (M * Matrix.diagonal w * M.transpose).row := by
      funext i j
      change volume.real (closedBall (0 : E n) (r j)⁻¹ + closedBall 0 (r i)) * r j ^ n =
        (M * Matrix.diagonal w * M.transpose) i j
      rw [closedBall_add_closedBall (inv_nonneg.mpr (hr j).le) (hr i).le, zero_add,
        Measure.addHaar_real_closedBall _ _ (by have := hr i; have := hr j; positivity),
        finrank_euclideanSpace, Fintype.card_fin, mul_right_comm, ← mul_pow, add_mul,
        inv_mul_cancel₀ (hr j).ne', add_comm, add_pow, Finset.sum_range, Finset.sum_mul,
        Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, one_pow, mul_one, mul_pow]
      simp only [M, Matrix.vandermonde_apply, w, c]
      ring
    rw [he]
    apply Matrix.linearIndependent_rows_of_det_ne_zero
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hM hD) hM
  simpa using h.fintype_card_le_finrank

/-! ### Additivity on a common refinement by affine hyperplanes -/

private abbrev Frame (n : ℕ) := AffineBasis (Fin (n + 1)) ℝ (E n)
private abbrev Form (n : ℕ) := E n →ᵃ[ℝ] ℝ
private abbrev simplex (b : Frame n) := convexHull ℝ (range b)

private structure Piece (s : Set (E n)) : Prop where
  cv : Convex ℝ s
  cp : IsCompact s

private lemma hull_piece {s : Set (E n)} (hs : s.Finite) : Piece (convexHull ℝ s) :=
  ⟨convex_convexHull .., hs.isCompact_convexHull _⟩

private lemma Piece.inter {s t : Set (E n)} (hs : Piece s) (ht : Piece t) : Piece (s ∩ t) :=
  ⟨hs.cv.inter ht.cv, hs.cp.inter_right ht.cp.isClosed⟩

private def side (a : Form n) := {x | 0 ≤ a x}

private lemma Piece.cut {s : Set (E n)} (hs : Piece s) (a : Form n) : Piece (s ∩ side a) :=
  ⟨hs.cv.inter ((convex_Ici _).affine_preimage a),
    hs.cp.inter_right (isClosed_le continuous_const a.continuous_of_finiteDimensional)⟩

private lemma no_interior {s : Set (E n)} {a : Form n} (ha : a ≠ 0)
    (h : ∀ x ∈ s, a x = 0) : interior s = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  exact fun hs => ha (AffineMap.ext_on (isOpen_interior.affineSpan_eq_top hs)
    fun x hx => h x (interior_subset hx))

private lemma frame_ext {a d : Form n} (b : Frame n) (h : ∀ i, a (b i) = d (b i)) : a = d :=
  AffineMap.ext_on b.tot (by rintro _ ⟨i, rfl⟩; exact h i)

private lemma coord_ne (b : Frame n) (i) : b.coord i ≠ 0 := by
  intro h
  have e := b.coord_apply_eq i
  simp [h] at e

private lemma mem_simplex {b : Frame n} {x} : x ∈ simplex b ↔ ∀ i, 0 ≤ b.coord i x := by
  rw [simplex, b.convexHull_eq_nonneg_coord]; rfl

variable {f : ConvexBody (E n) → ℝ}

private structure Simple (f : ConvexBody (E n) → ℝ) : Prop where
  val : IsValuation f
  flat : ∀ A : ConvexBody (E n), interior (A : Set (E n)) = ∅ → f A = 0

open Classical in
/-- Extend to the empty piece. Only compact convex sets occur in cuts. -/
private def value (f : ConvexBody (E n) → ℝ) (s : Set (E n)) : ℝ :=
  if h : ∃ A : ConvexBody (E n), (A : Set (E n)) = s then f h.choose else 0

private lemma value_body (A : ConvexBody (E n)) : value f A = f A := by
  have h : ∃ B : ConvexBody (E n), (B : Set (E n)) = A := ⟨A, rfl⟩
  rw [value, dite_eq_left h, ConvexBody.ext h.choose_spec]

private lemma Simple.zero (hf : Simple f) {s : Set (E n)} (h : interior s = ∅) : value f s = 0 := by
  unfold value
  split
  · rename_i he; exact hf.flat _ (he.choose_spec.symm ▸ h)
  · rfl

private lemma Simple.split (hf : Simple f) {s t u : Set (E n)} (hs : Piece s) (ht : Piece t)
    (hu : Piece u) (he : s = t ∪ u) (hflat : interior (t ∩ u) = ∅) :
    value f s = value f t + value f u := by
  have hz : value f ∅ = 0 := hf.zero interior_empty
  rcases t.eq_empty_or_nonempty with h|h
  · simp [he, h, hz]
  rcases u.eq_empty_or_nonempty with k|k
  · simp [he, k, hz]
  have hi : (t ∩ u).Nonempty := by
    obtain ⟨x, _, hx⟩ := isPreconnected_closed_iff.mp hs.cv.isPreconnected t u ht.cp.isClosed
      hu.cp.isClosed he.subset (by rw [he, union_inter_cancel_left]; exact h)
      (by rw [he, union_inter_cancel_right]; exact k)
    exact ⟨x, hx⟩
  have lift (p : Set (E n)) (hp : Piece p) (hn : p.Nonempty) :
      f ⟨p, hp.cv, hp.cp, hn⟩ = value f p := (value_body _).symm
  have q := hf.val.2.1 ⟨s, hs.cv, hs.cp, he.symm ▸ h.inl⟩
    ⟨t ∩ u, (ht.inter hu).cv, (ht.inter hu).cp, hi⟩ ⟨t, ht.cv, ht.cp, h⟩ ⟨u, hu.cv, hu.cp, k⟩ he rfl
  rw [lift s hs, lift _ (ht.inter hu), lift t ht, lift u hu, hf.zero hflat, add_zero] at q
  exact q

private lemma Simple.cut (hf : Simple f) {s : Set (E n)} (hs : Piece s) {a : Form n} (ha : a ≠ 0) :
    value f s = value f (s ∩ side a) + value f (s ∩ side (-a)) := by
  refine hf.split hs (hs.cut a) (hs.cut (-a)) ?_ (no_interior ha ?_)
  · ext x; simp [side, ← and_or_left, le_total (0 : ℝ) (a x)]
  · rintro x ⟨⟨_, hx⟩, _, hx'⟩
    exact le_antisymm (neg_nonneg.mp hx') hx

/-- A nonzero additive expression is nonzero in at least one chamber. -/
private lemma chamber {P : Set (E n)} {F : Set (E n) → ℝ}
    (add : ∀ s, Piece s → ∀ a : Form n, a ≠ 0 → F s = F (s ∩ side a) + F (s ∩ side (-a)))
    (hp : Piece P) (h : F P ≠ 0) (H : Finset (Form n)) :
    ∃ s ⊆ P, Piece s ∧ F s ≠ 0 ∧ ∀ a ∈ H, s ⊆ side a ∨ s ⊆ side (-a) := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨P, Subset.rfl, hp, h, by simp⟩
  | @insert a H _ ih =>
    obtain ⟨s, hs, hsp, hn, hH⟩ := ih
    have step (t) (ht : t ⊆ s) (htp : Piece t) (htn : F t ≠ 0) (ha : t ⊆ side a ∨ t ⊆ side (-a)) :
        ∃ u ⊆ P, Piece u ∧ F u ≠ 0 ∧ ∀ b ∈ insert a H, u ⊆ side b ∨ u ⊆ side (-b) := by
      refine ⟨t, ht.trans hs, htp, htn, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact ha
      · exact (hH b hb).imp (ht.trans ·) (ht.trans ·)
    by_cases ha : a = 0
    · exact step s Subset.rfl hsp hn (.inl (by simp [side, ha]))
    by_cases hc : F (s ∩ side a) = 0
    · rw [add s hsp a ha, hc, zero_add] at hn
      exact step _ inter_subset_left (hsp.cut _) hn (.inr inter_subset_right)
    exact step _ inter_subset_left (hsp.cut _) hc (.inl inter_subset_right)

private lemma generic_point {ι : Type} [Finite ι] (b : ι → Frame n) {s : Set (E n)}
    (hs : IsOpen s) (hne : s.Nonempty) : ∃ x ∈ s, ∀ j i, (b j).coord i x ≠ 0 := by
  let U (p : ι × Fin (n + 1)) := {x | (b p.1).coord p.2 x ≠ 0}
  have hd : Dense (⋂ p, U p) := by
    refine dense_iInter_of_isOpen (f := U) (fun p => ?_) (fun p => ?_)
    · exact isOpen_ne_fun ((b p.1).coord p.2).continuous_of_finiteDimensional
        (continuous_const (y := (0 : ℝ)))
    rw [← interior_compl_eq_empty_iff_dense]
    exact no_interior (coord_ne (b p.1) p.2) fun x hx => not_not.mp hx
  obtain ⟨x, hx, h⟩ := dense_iff_inter_open.mp hd _ hs hne
  exact ⟨x, hx, fun j i => mem_iInter.mp h (j, i)⟩

open Classical in
/-- Transfer a pointwise identity of simplex indicators to a simple valuation. -/
private lemma Simple.dissect {ι : Type} [Fintype ι] (hf : Simple f) {P : Set (E n)} (hp : Piece P)
    (b : ι → Frame n) (sub : ∀ j, simplex (b j) ⊆ P) (c : ι → ℝ) (d : ℝ)
    {U : Set (E n)} (ho : IsOpen U) (hd : Dense U)
    (cover : ∀ x ∈ P, x ∈ U → (∀ j i, (b j).coord i x ≠ 0) →
      (∑ j, if x ∈ simplex (b j) then c j else 0) = d) :
    ∑ j, c j * value f (simplex (b j)) = d * value f P := by
  let F (s : Set (E n)) := (∑ j, c j * value f (s ∩ simplex (b j))) - d * value f s
  suffices F P = 0 by
    simpa [F, fun j => inter_eq_self_of_subset_right (sub j), sub_eq_zero] using this
  have add (s) (hs : Piece s) (a) (ha : a ≠ (0 : Form n)) :
      F s = F (s ∩ side a) + F (s ∩ side (-a)) := by
    dsimp [F]
    rw [hf.cut hs ha, mul_add, sub_add_sub_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf.cut (hs.inter (hull_piece (finite_range (b j)))) ha, mul_add,
      inter_right_comm s (simplex (b j)), inter_right_comm s (simplex (b j))]
  by_contra hn
  obtain ⟨s, hs, hsp, hne, hH⟩ := chamber add hp hn
    (Finset.univ.image fun p : ι × Fin (n + 1) => (b p.1).coord p.2)
  apply hne
  by_cases hz : interior s = ∅
  · have h (j) : value f (s ∩ simplex (b j)) = 0 :=
      hf.zero (subset_empty_iff.mp ((interior_mono inter_subset_left).trans hz.subset))
    simp [F, h, hf.zero hz]
  obtain ⟨x, ⟨hx, hu⟩, hgen⟩ := generic_point b (isOpen_interior.inter ho)
    (dense_iff_inter_open.mp hd _ isOpen_interior (nonempty_iff_ne_empty.mpr hz))
  have hx' := interior_subset hx
  have hc (j i) : s ⊆ side ((b j).coord i) ∨ s ⊆ side (-((b j).coord i)) :=
    hH _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
  dsimp [F]
  rw [sub_eq_zero, ← cover x (hs hx') hu hgen, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    have ht : s ⊆ simplex (b j) := by
      refine fun y hy => mem_simplex.mpr fun i => ?_
      rcases hc j i with h'|h'
      · exact h' hy
      · exact ((hgen j i) (le_antisymm (neg_nonneg.mp (h' hx')) (mem_simplex.mp h i))).elim
    rw [inter_eq_self_of_subset_left ht]
  · rename_i h
    rw [mem_simplex] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have h' := (hc j i).resolve_left fun e => hi.not_ge (e hx')
    rw [hf.zero (no_interior (s := s ∩ simplex (b j)) (coord_ne (b j) i) fun y hy =>
      le_antisymm (neg_nonneg.mp (h' hy.1)) (mem_simplex.mp hy.2 i)), mul_zero, zero_mul]

/-! ### Replacing one vertex -/

private lemma update_ind (b : Frame n) (i) {y} (hy : b.coord i y ≠ 0) :
    AffineIndependent ℝ (Function.update b i y) := by
  apply b.ind.affineIndependent_update_of_notMem_affineSpan
  intro h
  apply hy
  exact AffineMap.eqOn_affineSpan (f := b.coord i) (g := 0)
    (by rintro _ ⟨j, hj, rfl⟩; exact b.coord_apply_ne (Ne.symm hj)) h

/-- For a zero pivot this frame will always have coefficient zero. -/
private def pivot (b : Frame n) (i : Fin (n + 1)) (y : E n) : Frame n :=
  if hy : b.coord i y ≠ 0 then
    ⟨Function.update b i y, update_ind b i hy,
      (update_ind b i hy).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        b.card_eq_finrank_add_one⟩
  else b

private lemma pivot_eq {b : Frame n} {i y} (hy : b.coord i y ≠ 0) :
    ⇑(pivot b i y) = Function.update b i y := by rw [pivot, dite_eq_left hy]; rfl

private lemma pivot_subset (b : Frame n) (i y) : range (pivot b i y) ⊆ insert y (range b) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : b.coord i y = 0
  · simp [pivot, h]
  rw [pivot_eq h]
  by_cases hi : j = i <;> simp [hi]

private lemma pivot_coord {b : Frame n} {i y} (hy : b.coord i y ≠ 0) (x) (j) :
    b.coord j x = (pivot b i y).coord i x * b.coord j y +
      if j = i then 0 else (pivot b i y).coord j x := by
  let q := pivot b i y
  have h : b.coord j = b.coord j y • q.coord i + (if j = i then 0 else q.coord j) := by
    apply frame_ext q
    intro k
    conv_lhs => rw [show ⇑q = Function.update b i y from pivot_eq hy]
    by_cases hk : k = i
    · by_cases hj : j = i <;> simp [hj, hk]
    · by_cases hj : j = i <;> simp [hj, hk, Ne.symm hk, AffineBasis.coord_apply]
  conv_lhs => rw [h]
  by_cases hj : j = i <;> simp [hj, q, mul_comm]

private lemma some_pos (b : Frame n) (y) : ∃ i, 0 < b.coord i y := by
  by_contra! h
  have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
  rw [b.sum_coord_apply_eq_one] at this
  exact one_pos.not_ge this

/-- For the inequalities `t * r j ≤ a j`, the upper endpoint is attained at a positive
coefficient. The strict inequalities at every other index give uniqueness. -/
private lemma upper_endpoint {ι : Type} [Finite ι] (r a : ι → ℝ) (p : ι → Prop)
    (pos : ∃ i, 0 < r i) {u : ℝ} (hu : ∀ j, u * r j ≤ a j)
    (hit : ∀ i, 0 < r i → ∀ t : ℝ, (∀ j, t * r j ≤ a j) → t * r i = a i → p i)
    (strict : ∀ i, 0 < r i → p i → ∃ t : ℝ, t * r i = a i ∧ ∀ j, j ≠ i → t * r j < a j) :
    ∃ i, 0 < r i ∧ p i ∧ ∀ j, 0 < r j → p j → j = i := by
  let := Fintype.ofFinite ι
  let s := Finset.univ.filter (fun j => 0 < r j)
  have mem (i) : i ∈ s ↔ 0 < r i := by simp [s]
  obtain ⟨i, hi, hm⟩ := s.exists_min_image (fun k => a k / r k)
    (pos.imp fun k hk => (mem k).mpr hk)
  have h := (mem i).mp hi
  have e := div_mul_cancel₀ (a i) h.ne'
  have feas (j) : a i / r i * r j ≤ a j := by
    rcases le_or_gt (r j) 0 with hj|hj
    · exact (mul_le_mul_of_nonpos_right ((le_div_iff₀ h).mpr (hu i)) hj).trans (hu j)
    · exact (le_div_iff₀ hj).mp (hm j ((mem j).mpr hj))
  refine ⟨i, h, hit i h _ feas e, fun j hj hp => ?_⟩
  obtain ⟨t, he, ht⟩ := strict j hj hp
  by_contra hji
  have hl := (mul_lt_mul_iff_left₀ h).mp ((ht i (Ne.symm hji)).trans_eq e.symm)
  exact (mul_lt_mul_of_pos_right hl hj).not_ge ((feas j).trans_eq he.symm)

open Classical in
private lemma signed_count {ι : Type} [Fintype ι] (r a : ι → ℝ) (p : ι → Prop)
    (pos : ∃ i, 0 < r i) (neg : ∃ i, r i < 0)
    (hit : ∀ i, r i ≠ 0 → ∀ t : ℝ, (∀ j, t * r j ≤ a j) → t * r i = a i → p i)
    (strict : ∀ i, r i ≠ 0 → p i → ∃ t : ℝ, t * r i = a i ∧ ∀ j, j ≠ i → t * r j < a j) :
    (∑ i, if p i then Real.sign (r i) else 0) = 0 := by
  by_cases hex : ∃ u : ℝ, ∀ j, u * r j ≤ a j
  · obtain ⟨u, hu⟩ := hex
    obtain ⟨i, hi, pi, ui⟩ := upper_endpoint r a p pos hu
      (fun i hi => hit i hi.ne') (fun i hi => strict i hi.ne')
    obtain ⟨k, hk, pk, uk⟩ := upper_endpoint (fun j => -r j) a p (by simpa using neg)
      (u := -u) (by simpa using hu)
      (fun i hi t ht he => hit i (neg_pos.mp hi).ne (-t) (by simpa using ht) (by simpa using he))
      (by
        intro j hj h
        obtain ⟨t, ht, ht'⟩ := strict j (neg_pos.mp hj).ne h
        exact ⟨-t, by simpa using ht, by simpa using ht'⟩)
    have hn := neg_pos.mp hk
    have hki : k ≠ i := fun e => hn.not_ge (e.symm ▸ hi.le)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)]
    · simp [pi, pk, Real.sign_of_pos hi, Real.sign_of_neg hn]
    intro j hj hjk
    split
    · rename_i hj'
      rcases lt_trichotomy (r j) 0 with h|h|h
      · exact (hjk (uk j (neg_pos.mpr h) hj')).elim
      · simp [h]
      · exact ((Finset.mem_erase.mp hj).1 (ui j h hj')).elim
    · rfl
  apply Finset.sum_eq_zero
  intro i _
  split
  · rename_i hp
    by_cases h : r i = 0
    · simp [h]
    obtain ⟨t, ht, ht'⟩ := strict i h hp
    exact (hex ⟨t, fun j => if e : j = i then e.symm ▸ ht.le else (ht' j e).le⟩).elim
  · rfl

/-- If the point has weights `a`, the new vertex can receive weight `t` precisely when
all the old weights `a j - t * r j` stay nonnegative. At an endpoint a weight vanishes. -/
private lemma pivot_hit {b : Frame n} {i y} (hy : b.coord i y ≠ 0) (x) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j, t * b.coord j y ≤ b.coord j x) (he : t * b.coord i y = b.coord i x) :
    x ∈ simplex (pivot b i y) := by
  have eq : t = (pivot b i y).coord i x := by
    apply mul_right_cancel₀ hy
    simpa using he.trans (pivot_coord hy x i)
  refine mem_simplex.mpr fun j => ?_
  by_cases hj : j = i
  · rwa [hj, ← eq]
  specialize h j
  rw [pivot_coord hy x j, ite_eq_right hj, eq] at h
  exact (le_add_iff_nonneg_right _).mp h

private lemma Simple.signed (hf : Simple f) (b : Frame n) (y : E n) :
    ∑ i, Real.sign (b.coord i y) * value f (convexHull ℝ (range (Function.update b i y))) =
      value f (simplex b) := by
  classical
  let B : Option (Fin (n + 1)) → Frame n := fun o => o.elim b (fun i => pivot b i y)
  let r : Option (Fin (n + 1)) → ℝ := fun o => o.elim (-1) (fun i => b.coord i y)
  have sub (o) : simplex (B o) ⊆ convexHull ℝ (insert y (range b)) := by
    apply convexHull_mono
    cases o with
    | none => exact subset_insert ..
    | some i => exact pivot_subset b i y
  have cover (x : E n) (hg : ∀ o i, (B o).coord i x ≠ 0) :
      (∑ o, if x ∈ simplex (B o) then Real.sign (r o) else 0) = 0 := by
    let a : Option (Fin (n + 1)) → ℝ := fun o => o.elim 0 (fun i => b.coord i x)
    obtain ⟨k, hk⟩ := some_pos b y
    apply signed_count r a (fun o => x ∈ simplex (B o)) ⟨some k, hk⟩ ⟨none, neg_one_lt_zero⟩
    · rintro (_|i) hi t h he
      · change t * (-1) = 0 at he
        have : t = 0 := by simpa using he
        subst t
        exact mem_simplex.mpr fun j => by simpa [a, B] using h (some j)
      · exact pivot_hit (b := b) (i := i) (y := y) hi x (t := t)
          (by simpa [a, r] using h none) (fun j => h (some j)) he
    · rintro (_|i) hi h
      · refine ⟨0, by simp [a], ?_⟩
        rintro (_|j) hj
        · exact (hj rfl).elim
        rw [zero_mul]
        exact lt_of_le_of_ne (mem_simplex.mp h j) (hg none j).symm
      · change b.coord i y ≠ 0 at hi
        have pos (j) : 0 < (pivot b i y).coord j x :=
          lt_of_le_of_ne (mem_simplex.mp h j) (hg (some i) j).symm
        refine ⟨(pivot b i y).coord i x, by simpa [a, r] using (pivot_coord hi x i).symm, ?_⟩
        rintro (_|j) hj
        · simpa [a, r] using pos i
        change _ * b.coord j y < b.coord j x
        rw [pivot_coord hi x j, ite_eq_right (show j ≠ i from fun e => hj (congrArg some e))]
        exact lt_add_of_pos_right _ (pos j)
  have eq := hf.dissect (hull_piece ((finite_range b).insert y)) B sub (Real.sign ∘ r) 0
    isOpen_univ dense_univ (fun x _ _ => cover x)
  rw [Fintype.sum_option] at eq
  change Real.sign (-1) * value f (simplex b) +
    ∑ i, Real.sign (b.coord i y) * value f (simplex (pivot b i y)) = 0 * _ at eq
  rw [Real.sign_of_neg neg_one_lt_zero, neg_one_mul, zero_mul, neg_add_eq_zero] at eq
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq.symm
  by_cases h : b.coord i y = 0
  · simp [h]
  · rw [simplex, pivot_eq h]

/-! ### Finite hulls by lifting the vertices to generic heights -/

private def plane (h : E n → ℝ) (b : Frame n) : Form n :=
  ∑ i, h (b i) • b.coord i

private lemma plane_apply (h : E n → ℝ) (b : Frame n) (x) :
    plane h b x = ∑ i, h (b i) * b.coord i x := by
  simp [plane]

private lemma plane_at (h : E n → ℝ) (b : Frame n) {y} (hy : y ∈ range b) : plane h b y = h y := by
  obtain ⟨i, rfl⟩ := hy
  simp [plane_apply, AffineBasis.coord_apply]

private lemma bary (l : Form n) (b : Frame n) (x) : l x = ∑ i, l (b i) * b.coord i x := by
  rw [← plane_apply]
  exact DFunLike.congr_fun (frame_ext b fun i => (plane_at l b (mem_range_self i)).symm) x

private lemma generic_height {ι : Type} [Finite ι] (b : ι → Frame n) {s : Set (E n)}
    (hs : s.Finite) :
    ∃ h : E n → ℝ, ∀ j, ∀ y ∈ s, plane h (b j) y = h y → y ∈ range (b j) := by
  classical
  let := hs.fintype
  let I := {p : ι × s // p.2.val ∉ range (b p.1)}
  let L (p : I) : Module.Dual ℝ (E n → ℝ) :=
    (∑ i, (b p.val.1).coord i p.val.2 • LinearMap.proj (b p.val.1 i)) - LinearMap.proj p.val.2.val
  have e (p : I) (h) : L p h = plane h (b p.val.1) p.val.2 - h p.val.2 := by
    simp [L, LinearMap.sum_apply, plane_apply, mul_comm]
  have hn (p : I) : ∃ h, L p h ≠ 0 := by
    have hh (i) : b p.val.1 i ≠ p.val.2.val := fun he => p.property ⟨i, he⟩
    refine ⟨fun y => if y = p.val.2.val then 1 else 0, ?_⟩
    simp [e, plane_apply, hh]
  obtain ⟨h, hh⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists L hn
  refine ⟨h, fun j y hy he => ?_⟩
  by_contra hn'
  exact hh ⟨(j, ⟨y, hy⟩), hn'⟩ ((e _ h).trans (sub_eq_zero.mpr he))

/-- Pivot from a simplex containing `x` towards `y`, keeping `x` in the simplex. -/
private lemma pivot_towards (b : Frame n) {x} (hx : x ∈ simplex b) (y) :
    ∃ i, b.coord i y ≠ 0 ∧ x ∈ simplex (pivot b i y) := by
  let s := Finset.univ.filter (fun j => 0 < b.coord j y)
  have mem (j) : j ∈ s ↔ 0 < b.coord j y := by simp [s]
  obtain ⟨i, hi, hm⟩ := s.exists_min_image (fun j => b.coord j x / b.coord j y)
    ((some_pos b y).imp fun j hj => (mem j).mpr hj)
  have h := (mem i).mp hi
  have ht := div_nonneg (mem_simplex.mp hx i) h.le
  refine ⟨i, h.ne', pivot_hit h.ne' x ht (fun j => ?_) (div_mul_cancel₀ _ h.ne')⟩
  rcases le_or_gt (b.coord j y) 0 with hj|hj
  · exact (mul_nonpos_of_nonneg_of_nonpos ht hj).trans (mem_simplex.mp hx j)
  exact (le_div_iff₀ hj).mp (hm j ((mem j).mpr hj))

private lemma plane_compare (h : E n → ℝ) (b : Frame n) (l : Form n) (x)
    (hx : ∀ i, 0 < b.coord i x) (hle : ∀ y ∈ range b, l y ≤ h y) :
    l x ≤ plane h b x ∧ (plane h b x ≤ l x → ∀ y ∈ range b, l y = h y) := by
  have le (i) (_ : i ∈ Finset.univ) : l (b i) * b.coord i x ≤ h (b i) * b.coord i x :=
    mul_le_mul_of_nonneg_right (hle _ (mem_range_self i)) (hx i).le
  rw [bary l b x, plane_apply]
  refine ⟨Finset.sum_le_sum le, ?_⟩
  rintro he _ ⟨i, rfl⟩
  apply (hle _ (mem_range_self i)).eq_of_not_lt
  exact fun ht => he.not_gt (Finset.sum_lt_sum le ⟨i, Finset.mem_univ _,
    mul_lt_mul_of_pos_right ht (hx i)⟩)

/-- The least interpolated height among simplices containing a generic `x` gives a
supporting plane: otherwise a single pivot strictly decreases the height at `x`. -/
private lemma supporting_plane {ι : Type} [Finite ι] {s : Set (E n)} (b : ι → Frame n)
    (sub : ∀ j, range (b j) ⊆ s)
    (all : ∀ q : Frame n, range q ⊆ s → ∃ j, range (b j) = range q)
    (h : E n → ℝ) (x) (gen : ∀ j i, (b j).coord i x ≠ 0) (mem : ∃ j, x ∈ simplex (b j)) :
    ∃ j, x ∈ simplex (b j) ∧ ∀ y ∈ s, plane h (b j) y ≤ h y := by
  classical
  let := Fintype.ofFinite ι
  let t := Finset.univ.filter (fun j => x ∈ simplex (b j))
  have mt (j) : j ∈ t ↔ x ∈ simplex (b j) := by simp [t]
  obtain ⟨j, hj, least⟩ := t.exists_min_image (fun j => plane h (b j) x)
    (mem.imp fun j hj => (mt j).mpr hj)
  have hm := (mt j).mp hj
  refine ⟨j, hm, fun y hy => ?_⟩
  by_contra! hbad
  obtain ⟨i, hi, hx⟩ := pivot_towards (b j) hm y
  obtain ⟨k, hk⟩ := all (pivot (b j) i y) ((pivot_subset _ _ _).trans (insert_subset hy (sub j)))
  have hkm : x ∈ simplex (b k) := by rwa [simplex, hk]
  have hyk : y ∈ range (b k) := by rw [hk, pivot_eq hi]; exact ⟨i, Function.update_self ..⟩
  have hle : ∀ z ∈ range (b k), h z ≤ plane h (b j) z := by
    rw [hk]
    intro z hz
    rcases pivot_subset _ _ _ hz with rfl|hz
    · exact hbad.le
    · exact (plane_at h _ hz).ge
  have hlt : plane h (b k) x < plane h (b j) x := by
    rw [plane_apply, bary (plane h (b j)) (b k)]
    obtain ⟨m, hm'⟩ := hyk
    exact Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_right
      (hle _ (mem_range_self l)) (mem_simplex.mp hkm l)) ⟨m, Finset.mem_univ _,
        mul_lt_mul_of_pos_right (by rwa [hm']) ((mem_simplex.mp hkm m).lt_of_ne (gen k m).symm)⟩
  exact hlt.not_ge (least k ((mt k).mpr hkm))

private lemma full_simplex {s : Set (E n)} {x} (hx : x ∈ convexHull ℝ s)
    (hg : ∀ t ⊆ s, x ∈ convexHull ℝ t → interior (convexHull ℝ t) ≠ ∅) :
    ∃ q : Frame n, range q ⊆ s ∧ x ∈ simplex q := by
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hi, hx⟩ := hx
  have htop := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp
    (nonempty_iff_ne_empty.mpr (hg _ ht hx))
  have hr : range ((↑) : t → E n) = t := by ext; simp
  let q : AffineBasis t ℝ (E n) := ⟨Subtype.val, hi, by rwa [hr]⟩
  let e : t ≃ Fin (n + 1) := Fintype.equivFinOfCardEq
    (by simpa [finrank_euclideanSpace] using q.card_eq_finrank_add_one)
  have hq : range (q.reindex e) = t := by
    rw [AffineBasis.coe_reindex, e.symm.surjective.range_comp]; exact hr
  exact ⟨q.reindex e, by rwa [hq], by rwa [simplex, hq]⟩

private lemma Simple.finite_hull (hf : Simple f) (zero : ∀ q : Frame n, value f (simplex q) = 0)
    {s : Set (E n)} (hs : s.Finite) : value f (convexHull ℝ s) = 0 := by
  classical
  let I := {t | t ⊆ s ∧ ∃ q : Frame n, range q = t}
  let := (hs.finite_subsets.subset (show I ⊆ _ from fun _ h => h.1)).fintype
  let b (j : I) : Frame n := j.property.2.choose
  have ran (j) : range (b j) = j.val := j.property.2.choose_spec
  have sub (j) : range (b j) ⊆ s := (ran j).subset.trans j.property.1
  have all (q : Frame n) (hq : range q ⊆ s) : ∃ j, range (b j) = range q :=
    ⟨⟨_, hq, q, rfl⟩, ran _⟩
  obtain ⟨h, sep⟩ := generic_height b hs
  let c (j) : ℝ := if ∀ y ∈ s, plane h (b j) y ≤ h y then 1 else 0
  let D := {t | t ⊆ s ∧ interior (convexHull ℝ t) = ∅}
  let := (hs.finite_subsets.subset (show D ⊆ _ from fun _ h => h.1)).fintype
  let U (t : D) := (convexHull ℝ t.val)ᶜ
  have ho (t) : IsOpen (U t) :=
    ((hs.subset t.property.1).isCompact_convexHull _).isClosed.isOpen_compl
  have hd (t) : Dense (U t) := interior_eq_empty_iff_dense_compl.mp t.property.2
  suffices (∑ j, c j * value f (simplex (b j))) = 1 * value f (convexHull ℝ s) by
    simpa [zero] using this.symm
  refine hf.dissect (hull_piece hs) b (fun j => convexHull_mono (sub j)) c 1
    (isOpen_iInter_of_finite ho) (dense_iInter_of_isOpen ho hd) ?_
  intro x hx hu hg
  obtain ⟨q, hq, hqx⟩ := full_simplex hx (fun t ht hxt he => mem_iInter.mp hu ⟨t, ht, he⟩ hxt)
  obtain ⟨p, hp⟩ := all q hq
  obtain ⟨j, hj, low⟩ := supporting_plane b sub all h x hg ⟨p, by rwa [simplex, hp]⟩
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [ite_eq_left hj]; exact ite_eq_left low
  intro k _ hkj
  split
  · rename_i hk
    unfold c
    refine ite_eq_right fun low' => hkj ?_
    have cmp (u v : I) (hm : x ∈ simplex (b u)) (hl : ∀ y ∈ s, plane h (b v) y ≤ h y) :=
      plane_compare h (b u) (plane h (b v)) x
        (fun i => (mem_simplex.mp hm i).lt_of_ne (hg u i).symm) (fun y hy => hl y (sub u hy))
    have hk' := cmp k j hk low
    have hj' := cmp j k hj low'
    apply Subtype.ext
    rw [← ran k, ← ran j]
    exact Subset.antisymm (fun y hy => sep j y (sub k hy) (hk'.2 hj'.1 y hy))
      (fun y hy => sep k y (sub j hy) (hj'.2 hk'.1 y hy))
  · rfl

/-! ### Approximation, continuity, and a bound for long simplices -/

private lemma Simple.of_simplices (hf : Simple f) (zero : ∀ b : Frame n, value f (simplex b) = 0)
    (A : ConvexBody (E n)) : f A = 0 := by
  apply (isClosed_eq hf.val.1 (continuous_const (y := (0 : ℝ)))).closure_subset_iff.mpr
    Subset.rfl
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, hs, ht, he⟩ := A.isCompact.finite_cover_balls (half_pos hε)
  have near (x) (hx : x ∈ A) : ∃ y ∈ s, dist x y < ε / 2 := by
    simpa [mem_ball] using he hx
  obtain ⟨x, hx⟩ := A.nonempty
  obtain ⟨y, hy, _⟩ := near x hx
  let B : ConvexBody (E n) := ⟨convexHull ℝ s, convex_convexHull .., ht.isCompact_convexHull _,
    (show s.Nonempty from ⟨y, hy⟩).convexHull⟩
  refine ⟨B, (value_body B).symm.trans (hf.finite_hull zero ht),
    lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [← ConvexBody.hausdorffDist_coe]
  apply hausdorffDist_le_of_mem_dist (half_pos hε).le
  · intro z hz
    obtain ⟨w, hw, hd⟩ := near z hz
    exact ⟨w, subset_convexHull ℝ s hw, hd.le⟩
  · exact fun z hz => ⟨z, convexHull_min hs A.convex hz, by simpa using (half_pos hε).le⟩

open TopologicalSpace

private def compactHull (s : NonemptyCompacts (E n)) : ConvexBody (E n) :=
  ⟨closure (convexHull ℝ (s : Set (E n))), (convex_convexHull ..).closure,
    (isBounded_convexHull.mpr s.isCompact.isBounded).isCompact_closure,
    s.nonempty.convexHull.closure⟩

private lemma continuous_compactHull : Continuous (compactHull (n := n)) := by
  apply Metric.continuous_iff.mpr
  intro s ε hε
  refine ⟨ε / 2, half_pos hε, fun t ht => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have near (a b : NonemptyCompacts (E n)) (hd : dist a b < ε / 2) :
      ∀ x ∈ convexHull ℝ (a : Set (E n)), ∃ y ∈ convexHull ℝ (b : Set (E n)), dist x y ≤ ε / 2 := by
    have hsub : (a : Set (E n)) ⊆ convexHull ℝ (b : Set (E n)) + closedBall 0 (ε / 2) := by
      intro x hx
      obtain ⟨y, hy, hd'⟩ := exists_dist_lt_of_hausdorffDist_lt hx
        (show hausdorffDist (a : Set (E n)) b < ε / 2 from hd) (edist_ne_top a b)
      exact ⟨y, subset_convexHull _ _ hy, x - y,
        by simpa [mem_closedBall, dist_eq_norm] using hd'.le, by simp⟩
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := convexHull_min hsub
      ((convex_convexHull ..).add (convex_closedBall _ _)) hx
    exact ⟨y, hy, by simpa [mem_closedBall] using hz⟩
  rw [← ConvexBody.hausdorffDist_coe, compactHull, compactHull, ConvexBody.coe_mk,
    ConvexBody.coe_mk, hausdorffDist_closure]
  exact hausdorffDist_le_of_mem_dist (half_pos hε).le (near t s ht)
    (near s t (by rwa [dist_comm]))

private lemma Simple.bounded (hf : Simple f) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Piece s → ∀ w, s ⊆ closedBall w R → ‖value f s‖ ≤ C := by
  obtain ⟨C, hc⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : E n) R)).exists_bound_of_continuousOn
      (hf.val.1.comp continuous_compactHull).continuousOn
  refine ⟨max 0 C, le_max_left .., fun s hs w hw => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl|hn
  · rw [hf.zero interior_empty, norm_zero]; exact le_max_left ..
  let A : ConvexBody (E n) := ⟨s, hs.cv, hs.cp, hn⟩
  let B : ConvexBody (E n) := A + ⟨{-w}, convex_singleton _, isCompact_singleton,
    singleton_nonempty _⟩
  have e : (B : Set (E n)) = (· + -w) '' (A : Set (E n)) := add_singleton
  let K : NonemptyCompacts (E n) := ⟨⟨B, B.isCompact⟩, B.nonempty⟩
  have hK : (K : Set (E n)) ⊆ closedBall 0 R := by
    change (B : Set (E n)) ⊆ _
    rw [e]
    rintro _ ⟨x, hx, rfl⟩
    simpa [mem_closedBall, dist_eq_norm, sub_eq_add_neg] using hw hx
  have he : compactHull K = B := by
    apply ConvexBody.ext
    change closure (convexHull ℝ (B : Set (E n))) = _
    rw [B.convex.convexHull_eq, B.isClosed.closure_eq]
  change ‖value f A‖ ≤ _
  rw [value_body, hf.val.2.2.2 _ _ _ e, ← he]
  exact (hc K hK).trans (le_max_right ..)

/-- Cut a tube perpendicular to its affine parameter into slabs of parameter length one. -/
private lemma Simple.tube (hf : Simple f) (a : Form n) (v : E n) (hv : ‖v‖ ≤ 1)
    {C R : ℝ} (hc : 0 ≤ C) (bound : ∀ s, Piece s → ∀ w, s ⊆ closedBall w (R + 1) → ‖value f s‖ ≤ C)
    (k : ℕ) {s : Set (E n)} (hs : Piece s)
    (near : ∀ z ∈ s, dist z (a z • v) ≤ R) (range : ∀ z ∈ s, a z ∈ Icc 0 (k : ℝ)) :
    ‖value f s‖ ≤ (k + 1 : ℝ) * C := by
  have slab (t : Set (E n)) (ht : Piece t) (sub : t ⊆ s) (l : ℝ)
      (h : ∀ z ∈ t, a z ∈ Icc l (l + 1)) : ‖value f t‖ ≤ C := by
    apply bound t ht (l • v)
    intro z hz
    apply (dist_triangle z (a z • v) (l • v)).trans
    refine add_le_add (near z (sub hz)) ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (h z hz).1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_iff_le_add'.mpr (h z hz).2)).trans hv
  induction k generalizing s with
  | zero =>
    simpa using slab s hs Subset.rfl 0 (fun z hz =>
      ⟨(range z hz).1, by simpa using le_trans (range z hz).2 (by norm_num : (↑(0 : ℕ) : ℝ) ≤ 1)⟩)
  | succ k ih =>
    let p := a - AffineMap.const ℝ (E n) (k : ℝ)
    have hi (z) : p z = a z - k := rfl
    have top (z) (hz : z ∈ s) : a z ≤ (k : ℝ) + 1 := by simpa using (range z hz).2
    by_cases h : p = 0
    · have h' (z) : a z = k := sub_eq_zero.mp (by rw [← hi, h]; rfl)
      exact (slab s hs Subset.rfl k (fun z hz => ⟨(h' z).ge, top z hz⟩)).trans
        (le_mul_of_one_le_left hc (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    rw [hf.cut hs h]
    refine (norm_add_le ..).trans ?_
    have h₁ := slab _ (hs.cut p) inter_subset_left k (fun z hz =>
      ⟨sub_nonneg.mp (show 0 ≤ a z - k from hz.2), top z hz.1⟩)
    have h₂ := ih (hs.cut (-p)) (fun z hz => near z hz.1) (fun z hz =>
      ⟨(range z hz.1).1, sub_nonpos.mp (neg_nonneg.mp hz.2)⟩)
      (fun t ht sub => slab t ht (sub.trans inter_subset_left))
    push_cast
    linarith

private def apex (f : ConvexBody (E n) → ℝ) (b : Frame n) (i : Fin (n + 1)) (x : E n) :=
  Real.sign (b.coord i x) * value f (convexHull ℝ (range (Function.update b i x)))

private lemma apex_self (b : Frame n) (i) : apex f b i (b i) = value f (simplex b) := by
  simp [apex, simplex, AffineBasis.coord_apply_eq]

private lemma apex_zero {b : Frame n} {i x} (h : b.coord i x = 0) : apex f b i x = 0 := by
  simp [apex, h]

private lemma sign_bound (x y : ℝ) : ‖Real.sign x * y‖ ≤ ‖y‖ := by
  rcases Real.sign_apply_eq x with e|e|e <;> simp [e]

private lemma Simple.continuous_apex (hf : Simple f) (b : Frame n) (i) :
    Continuous (apex f b i) := by
  let V (x : E n) := Function.update b i x
  let K (x) : NonemptyCompacts (E n) :=
    ⟨⟨range (V x), (finite_range _).isCompact⟩, range_nonempty _⟩
  have ck : LipschitzWith 1 K := by
    have near (x y : E n) : ∀ z ∈ range (V x), ∃ w ∈ range (V y), dist z w ≤ dist x y := by
      rintro _ ⟨j, rfl⟩
      exact ⟨_, mem_range_self j, by by_cases h : j = i <;> simp [V, h]⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq]
    exact hausdorffDist_le_of_mem_dist dist_nonneg (near x y) (by rw [dist_comm]; exact near y x)
  let g (x) := value f (convexHull ℝ (range (V x)))
  have cg : Continuous g := by
    have eq : g = f ∘ compactHull ∘ K := by
      funext x
      have h : (compactHull (K x) : Set (E n)) = convexHull ℝ (range (V x)) :=
        ((finite_range (V x)).isCompact_convexHull ℝ).isClosed.closure_eq
      exact (congrArg (value f) h.symm).trans (value_body _)
    rw [eq]; exact hf.val.1.comp (continuous_compactHull.comp ck.continuous)
  have ca := (b.coord i).continuous_of_finiteDimensional
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy (b.coord i x) 0 with h|h|h
  · apply (continuous_const.mul cg).continuousAt.congr_of_eventuallyEq
      (f := fun z => (-1 : ℝ) * g z)
    filter_upwards [ca.continuousAt.eventually (gt_mem_nhds h)] with z hz
    simp [apex, Real.sign_of_neg hz, g, V]
  · have he : g x = 0 := by
      refine hf.zero (no_interior (coord_ne b i) ?_)
      have hs : EqOn (b.coord i) (⇑(0 : Form n)) (range (V x)) := by
        rintro _ ⟨j, rfl⟩
        by_cases hj : j = i
        · simpa [V, hj] using h
        · simp [V, hj, b.coord_apply_ne (Ne.symm hj)]
      exact fun z hz => AffineMap.eqOn_affineSpan hs (convexHull_subset_affineSpan _ hz)
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hd, hw⟩ := Metric.continuousAt_iff.mp (cg.continuousAt (x := x)) ε hε
    refine ⟨δ, hd, fun z hz => ?_⟩
    rw [apex_zero h, dist_zero_right]
    exact (sign_bound _ _).trans_lt (by simpa [he] using hw hz)
  · apply cg.continuousAt.congr_of_eventuallyEq
    filter_upwards [ca.continuousAt.eventually (lt_mem_nhds h)] with z hz
    simp [apex, Real.sign_of_pos hz, g, V]

open NormedSpace in
private lemma Simple.growth (hf : Simple f) (b : Frame n) (i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖apex f b i x‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨R, hR, h⟩ := (finite_range b).isBounded.exists_pos_norm_le
  obtain ⟨C, hc, bound⟩ := hf.bounded (R + 1)
  refine ⟨2 * C, by positivity, fun x => ?_⟩
  by_cases hx : b.coord i x = 0
  · rw [apex_zero hx, norm_zero]; positivity
  apply (sign_bound _ _).trans
  let q := pivot b i x
  let a := ‖x‖ • q.coord i
  let v := normalize x
  have hv : ‖v‖ ≤ 1 := by
    by_cases e : x = 0
    · simp [v, e]
    · exact (norm_normalize e).le
  let L := AffineMap.id ℝ (E n) - ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).toAffineMap.comp a
  have hsub : simplex q ⊆ L ⁻¹' closedBall 0 R := by
    apply convexHull_min _ ((convex_closedBall _ _).affine_preimage L)
    rintro _ ⟨j, rfl⟩
    change q j - (‖x‖ * q.coord i (q j)) • v ∈ closedBall (0 : E n) R
    by_cases hj : j = i
    · subst j
      rw [q.coord_apply_eq, show q i = x by simp [q, pivot_eq hx]]
      simpa [v, mem_closedBall] using hR.le
    · rw [q.coord_apply_ne (Ne.symm hj)]
      simpa [mem_closedBall, q, pivot_eq hx, hj] using h (b j) (mem_range_self j)
  have hlen : simplex q ⊆ a ⁻¹' Icc 0 (↑⌈‖x‖⌉₊ : ℝ) := by
    apply convexHull_min _ ((convex_Icc ..).affine_preimage a)
    rintro _ ⟨j, rfl⟩
    change ‖x‖ * q.coord i (q j) ∈ Icc 0 (↑⌈‖x‖⌉₊ : ℝ)
    by_cases hij : i = j
    · simpa [hij, AffineBasis.coord_apply_eq] using And.intro (norm_nonneg x) (Nat.le_ceil ‖x‖)
    · simp [q.coord_apply_ne hij]
  rw [← pivot_eq hx]
  refine (hf.tube a v hv hc bound ⌈‖x‖⌉₊ (hull_piece (finite_range q)) ?_
    (fun _ hz => hlen hz)).trans ?_
  · intro z hz
    rw [dist_eq_norm]
    exact (dist_zero_right _).symm.trans_le (mem_closedBall.mp (hsub hz))
  · nlinarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (norm_nonneg x)).le hc,
      mul_nonneg hc (norm_nonneg x)]

/-! ### Reflection and the mean value identity -/

private lemma rigid_integral (e : E n ≃ₗᵢ[ℝ] E n) (t x : E n) (r : ℝ) (g : E n → ℝ) :
    (∫ z in closedBall x r, g (e z + t)) = ∫ z in closedBall (e x + t) r, g z := by
  have hm := (measurePreserving_add_right volume t).comp e.measurePreserving
  have he : MeasurableEmbedding (⇑e) := e.toHomeomorph.measurableEmbedding
  rw [← hm.setIntegral_preimage_emb ((measurableEmbedding_addRight t).comp he) g]
  have h : ((· + t) ∘ e) ⁻¹' closedBall (e x + t) r = closedBall x r := by
    ext; simp [mem_closedBall]
  rw [h]; rfl

private lemma rigid_hull (hf : IsValuation f) (e : E n ≃ₗᵢ[ℝ] E n) (t : E n)
    (u : Fin (n + 1) → E n) :
    value f (convexHull ℝ (range (fun j => e (u j) + t))) = value f (convexHull ℝ (range u)) := by
  let A : ConvexBody (E n) := ⟨convexHull ℝ (range u), convex_convexHull ..,
    (finite_range _).isCompact_convexHull _, (range_nonempty _).convexHull⟩
  let B : ConvexBody (E n) := ⟨e '' (A : Set (E n)),
    A.convex.linear_image e.toLinearEquiv.toLinearMap, A.isCompact.image e.continuous,
    A.nonempty.image _⟩
  let D : ConvexBody (E n) :=
    B + ⟨{t}, convex_singleton _, isCompact_singleton, singleton_nonempty _⟩
  have hD : (D : Set (E n)) = (· + t) '' (B : Set (E n)) := add_singleton
  let L := e.toLinearEquiv.toLinearMap.toAffineMap + AffineMap.const ℝ (E n) t
  have h : (D : Set (E n)) = convexHull ℝ (range (fun j => e (u j) + t)) := by
    rw [hD, show (B : Set (E n)) = e '' (A : Set (E n)) from rfl, Set.image_image]
    change L '' convexHull ℝ (range u) = _
    rw [L.image_convexHull, ← Set.range_comp]; rfl
  rw [← h, value_body, ← hf.2.2.2 B D t hD, hf.2.2.1 A B e rfl]
  exact (value_body A).symm

/-- Reflection in the opposite hyperplane changes the sign but not the unsigned value. -/
private lemma apex_integral_zero (hf : IsValuation f) (b : Frame n) (i) {x} (h : b.coord i x = 0)
    (r : ℝ) : (∫ y in closedBall x r, apex f b i y) = 0 := by
  let a := b.coord i
  let K := a.linear.ker
  let e := K.reflection
  let t := x - e x
  have ht : e x + t = x := by unfold t; abel
  have lin (y) : a.linear (y - x) = a y := by
    simpa [a, h] using (b.coord i).linear_apply_vsub y x
  have eq (y) : e y + t - x = e (y - x) := by rw [map_sub]; unfold t; abel
  have fix (y) (hy : a y = 0) : e y + t = y := by
    suffices e y + t - x = y - x by exact sub_left_inj.mp this
    rw [eq]
    exact (Submodule.reflection_eq_self_iff _).mpr (show a.linear (y - x) = 0 by rw [lin, hy])
  have flip (y) : a (e y + t) = -a y := by
    rw [← lin (e y + t), eq, ← lin y]
    change a.linear (K.reflection (y - x)) = _
    rw [Submodule.reflection_apply, map_sub, map_nsmul, Submodule.starProjection_apply,
      show a.linear (K.orthogonalProjectionOnto (y - x)) = 0 from
        (K.orthogonalProjectionOnto (y - x)).property, smul_zero, zero_sub]
  have odd (y) : apex f b i (e y + t) = -apex f b i y := by
    have hu : Function.update b i (e y + t) = fun j => e (Function.update b i y j) + t := by
      ext1 j
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using (fix (b j) (b.coord_apply_ne (Ne.symm hj))).symm
    unfold apex
    rw [show b.coord i (e y + t) = -b.coord i y from flip y, hu, rigid_hull hf,
      Real.sign_neg, neg_mul]
  have hi := rigid_integral e t x r (apex f b i)
  simp_rw [ht, odd, integral_neg] at hi
  linarith

private def Mean (g : E n → ℝ) : Prop :=
  ∀ x r, 0 < r → (∫ y in closedBall x r, g y) = volume.real (closedBall x r) * g x

private lemma sign_product (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  unfold Real.sign
  split_ifs <;> norm_num <;> nlinarith

private lemma Simple.apex_mean (hf : Simple f) (b : Frame n) (i) : Mean (apex f b i) := by
  intro x r _
  by_cases h : b.coord i x = 0
  · rw [apex_integral_zero hf.val b i h, apex_zero h, mul_zero]
  let q := pivot b i x
  have hx : q i = x := by simp [q, pivot_eq h]
  have hi : (∫ y in closedBall x r, apex f q i y) =
      volume.real (closedBall x r) * value f (simplex q) := by
    have e (y) : ∑ j, apex f q j y = value f (simplex q) := hf.signed q y
    calc
      _ = ∑ j, ∫ y in closedBall x r, apex f q j y := by
        symm
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        intro j _ hj
        exact apex_integral_zero hf.val q j (hx ▸ q.coord_apply_ne hj) r
      _ = ∫ y in closedBall x r, ∑ j, apex f q j y :=
        (integral_finsetSum _ (fun j _ => (hf.continuous_apex q j).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _))).symm
      _ = _ := by simp_rw [e, setIntegral_const, smul_eq_mul]
  have hg : apex f b i = fun y => Real.sign (b.coord i x) * apex f q i y := by
    funext y
    have hc : b.coord i y = b.coord i x * q.coord i y := by
      simpa [q, mul_comm] using pivot_coord h y i
    unfold apex
    rw [hc, sign_product, show ⇑q = Function.update b i x from pivot_eq h,
      Function.update_idem, mul_assoc]
  rw [hg, integral_const_mul, hi, ← hx]
  simp only [apex_self, mul_left_comm]

/-! ### Two comparisons of averages -/

variable {g : E n → ℝ}

/-- Compare the ball about `x` with a concentricity error `d` to a smaller ball about `y`.
The lost fraction of volume is at most `n * d / R` by Bernoulli's inequality. -/
private lemma Mean.compare (hg : Mean g) (cg : Continuous g) (x y : E n) {R B : ℝ}
    (hR : dist x y < R) (hb : 0 ≤ B) (bound : ∀ z ∈ closedBall x R, ‖g z‖ ≤ B) :
    ‖g x - g y‖ ≤ 2 * B * n * dist x y / R := by
  let d := dist x y
  let S := closedBall x R
  let T := closedBall y (R - d)
  have hT : 0 < R - d := sub_pos.mpr hR
  have hr := dist_nonneg.trans_lt hR
  have sub : T ⊆ S := by
    intro z hz
    apply (dist_triangle z y x).trans
    rw [dist_comm y]
    exact (le_sub_iff_add_le.mp (mem_closedBall.mp hz))
  let V := volume.real S
  let W := volume.real T
  have hv : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne'
    measure_closedBall_lt_top.ne
  have hw : W ≤ V := measureReal_mono sub measure_closedBall_lt_top.ne
  have ratio : V - W ≤ V * (n * (d / R)) := by
    have h := one_add_mul_le_pow (a := -(d / R)) (by
      have : d / R ≤ 1 := (div_le_one hr).mpr hR.le
      linarith) n
    have he : (1 + -(d / R)) ^ n * V = W := by
      dsimp [V, W, S, T]
      rw [Measure.addHaar_real_closedBall _ _ hr.le, Measure.addHaar_real_closedBall _ _ hT.le,
        finrank_euclideanSpace, Fintype.card_fin, ← mul_assoc, ← mul_pow]
      rw [add_mul, one_mul, neg_mul, div_mul_cancel₀ _ hr.ne', sub_eq_add_neg]
    linarith [mul_le_mul_of_nonneg_right h hv.le]
  have hint : ‖V * g x - W * g y‖ ≤ B * (V - W) := by
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g) (s := S \ T)
      ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top)
      (fun z hz => bound z hz.1)
    rw [setIntegral_sdiff measurableSet_closedBall
      (cg.continuousOn.integrableOn_compact (isCompact_closedBall x R)) sub,
      measureReal_sdiff sub measurableSet_closedBall measure_closedBall_lt_top.ne,
      hg _ _ hr, hg _ _ hT] at hi
    exact hi
  have hgy := bound y (sub (mem_closedBall_self hT.le))
  apply (mul_le_mul_iff_right₀ hv).mp
  calc
    _ = ‖V * (g x - g y)‖ := by rw [norm_mul, Real.norm_eq_abs V, abs_of_pos hv]
    _ = ‖(V * g x - W * g y) - (V - W) * g y‖ := by ring_nf
    _ ≤ B * (V - W) + (V - W) * B := by
      apply (norm_sub_le ..).trans
      rw [norm_mul, Real.norm_eq_abs (V - W), abs_of_nonneg (sub_nonneg.mpr hw)]
      exact add_le_add hint (mul_le_mul_of_nonneg_left hgy (sub_nonneg.mpr hw))
    _ = 2 * B * (V - W) := by ring
    _ ≤ 2 * B * (V * (n * (d / R))) := mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = _ := by unfold d; ring

private lemma Mean.diff (hg : Mean g) (cg : Continuous g) (w : E n) :
    Mean (fun x => g (x + w) - g x) := by
  intro x r hr
  have hw : Continuous (fun z => g (z + w)) := cg.comp (continuous_id.add continuous_const)
  have hi : (∫ z in closedBall x r, g (z + w)) = ∫ z in closedBall (x + w) r, g z :=
    rigid_integral (LinearIsometryEquiv.refl ℝ (E n)) w x r g
  rw [integral_sub (hw.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (cg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)), hi, hg _ _ hr, hg _ _ hr,
    Measure.addHaar_real_closedBall_center volume (x + w),
    Measure.addHaar_real_closedBall_center volume x, mul_sub]

private lemma Mean.constant (hg : Mean g) (cg : Continuous g) {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ z, ‖g z‖ ≤ B) (x y) : g x = g y := by
  suffices ‖g x - g y‖ ≤ 0 from sub_eq_zero.mp (norm_le_zero_iff.mp this)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x := 2 * B * n * dist x y)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (dist x y)] with R hR
  exact hg.compare cg x y hR hb (fun z _ => bound z)

/-- Each first difference is bounded by comparison on a large ball. A second comparison
makes it constant, so that the original continuous function is affine. -/
private lemma Mean.affine (hg : Mean g) (cg : Continuous g) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖)) : ∃ a : Form n, ⇑a = g := by
  have add (x w : E n) : g (x + w) - g x = g w - g 0 := by
    have hb (z) : ‖g (z + w) - g z‖ ≤ 8 * C * n * ‖w‖ := by
      let R := 1 + ‖z‖ + ‖w‖
      have hr : 0 < R := by unfold R; positivity
      have hR : dist z (z + w) < R := by
        rw [dist_self_add_right]; exact lt_add_of_pos_left _ (by positivity : 0 < 1 + ‖z‖)
      have h := hg.compare cg z (z + w) hR (B := 4 * C * R) (by positivity) (by
        intro y hy
        have hy' := dist_triangle y z 0
        rw [dist_zero_right, dist_zero_right] at hy'
        refine (bound y).trans ?_
        rw [mul_comm 4 C, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hc
        linarith [mem_closedBall.mp hy, norm_nonneg z, norm_nonneg w,
          show R = 1 + ‖z‖ + ‖w‖ from rfl])
      rw [norm_sub_rev]
      refine h.trans_eq ?_
      rw [dist_self_add_right, div_eq_iff hr.ne']
      ring
    have e := (hg.diff cg w).constant (by fun_prop) (by positivity) hb x 0
    simpa using e
  let F : E n →+ ℝ :=
    { toFun := fun x => g x - g 0
      map_zero' := sub_self _
      map_add' := by intro x y; linarith [add x y] }
  let L := F.toRealLinearMap (cg.sub continuous_const)
  refine ⟨⟨g, L.toLinearMap, ?_⟩, rfl⟩
  intro x y
  change g (y + x) = (g y - g 0) + g x
  rw [add_comm y x]; linarith [add x y]

private lemma Simple.replace (hf : Simple f) (b : Frame n) (h : value f (simplex b) = 0)
    (i y) : value f (simplex (pivot b i y)) = 0 := by
  obtain ⟨C, hc, bound⟩ := hf.growth b i
  obtain ⟨a, ha⟩ := (hf.apex_mean b i).affine (hf.continuous_apex b i) hc bound
  have hz : a = 0 := by
    apply frame_ext b
    intro j
    rw [ha]
    by_cases e : j = i
    · rw [e, apex_self, h]; rfl
    · exact apex_zero (b.coord_apply_ne (Ne.symm e))
  by_cases he : b.coord i y = 0
  · simpa [pivot, he] using h
  have hv : apex f b i y = 0 := by rw [← ha, hz]; rfl
  rw [simplex, pivot_eq he]
  exact (mul_eq_zero.mp hv).resolve_left (mt Real.sign_eq_zero_iff.mp he)

/-- Among zero simplices, maximize the set of vertices shared with the target. Any
remaining vertex can be replaced by one of the target vertices not yet present. -/
private lemma Simple.determined (hf : Simple f) (b : Frame n) (h : value f (simplex b) = 0)
    (A : ConvexBody (E n)) : f A = 0 := by
  apply hf.of_simplices _ A
  intro q
  let T := {s | s ⊆ range q ∧ ∃ p : Frame n, s ⊆ range p ∧ value f (simplex p) = 0}
  have ht : T.Finite := (finite_range q).finite_subsets.subset (fun _ e => e.1)
  obtain ⟨s, ⟨hs, p, hp, hz⟩, hmax⟩ := ht.exists_maximalFor id T
    ⟨∅, empty_subset _, b, empty_subset _, h⟩
  suffices range p ⊆ range q by
    have he := eq_of_subset_of_ncard_le this (by
      rw [ncard_range_of_injective p.ind.injective, ncard_range_of_injective q.ind.injective])
      (finite_range q)
    rwa [simplex, ← he]
  rintro _ ⟨i, rfl⟩
  by_contra hi
  obtain ⟨j, hj⟩ : ∃ j, p.coord i (q j) ≠ 0 := by
    by_contra! he
    exact coord_ne p i (frame_ext q he)
  have sub : insert (q j) s ⊆ range (pivot p i (q j)) := by
    rw [pivot_eq hj]
    refine insert_subset ⟨i, Function.update_self ..⟩ ?_
    intro z hzs
    obtain ⟨k, rfl⟩ := hp hzs
    have hk : k ≠ i := by rintro rfl; exact hi (hs hzs)
    exact ⟨k, Function.update_of_ne hk ..⟩
  have more : insert (q j) s ∈ T := ⟨insert_subset (mem_range_self _) hs,
    pivot p i (q j), sub, hf.replace p hz i _⟩
  have hm : q j ∈ s := hmax more (subset_insert _ s) (mem_insert ..)
  obtain ⟨k, he⟩ := hp hm
  have hk : i ≠ k := by rintro rfl; exact hi ⟨j, he.symm⟩
  exact hj (he ▸ p.coord_apply_ne hk)

/-! ### Restriction to hyperplanes -/

private def embedBody (e : E n →ₗᵢ[ℝ] E (n + 1)) (A : ConvexBody (E n)) : ConvexBody (E (n + 1)) :=
  ⟨e '' (A : Set (E n)), A.convex.linear_image e.toLinearMap, A.isCompact.image e.continuous,
    A.nonempty.image _⟩

private lemma embed_eq {F : ConvexBody (E (n + 1)) → ℝ} (hf : IsValuation F)
    (e e' : E n →ₗᵢ[ℝ] E (n + 1)) (A : ConvexBody (E n)) :
    F (embedBody e A) = F (embedBody e' A) := by
  let L := e.comp e'.equivRange.symm.toLinearIsometry
  let U := L.extend.toLinearIsometryEquiv rfl
  have eq (x) : U (e' x) = e x := by
    change L.extend (e'.equivRange x) = _
    rw [LinearIsometry.extend_apply]
    change e (e'.equivRange.symm (e'.equivRange x)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  apply hf.2.2.1 _ _ U
  change e '' (A : Set (E n)) = U '' (e' '' (A : Set (E n)))
  simp_rw [Set.image_image, eq]

private lemma restrict_val {F : ConvexBody (E (n + 1)) → ℝ} (hf : IsValuation F)
    (e : E n →ₗᵢ[ℝ] E (n + 1)) : IsValuation (F ∘ embedBody e) := by
  have he : Isometry (embedBody e) :=
    Isometry.of_dist_eq fun A B => hausdorffDist_image (s := (A : Set (E n)))
      (t := (B : Set (E n))) e.isometry
  refine ⟨hf.1.comp he.continuous, ?_, ?_, ?_⟩
  · intro A B C D hu hi
    apply hf.2.1 (embedBody e A) (embedBody e B) (embedBody e C) (embedBody e D)
    · simp only [embedBody, ConvexBody.coe_mk, hu, image_union]
    · simp only [embedBody, ConvexBody.coe_mk, hi, image_inter e.injective]
  · intro A B U h
    have eq : embedBody e B = embedBody (e.comp U.toLinearIsometry) A := by
      apply ConvexBody.ext
      change e '' (B : Set (E n)) = _
      rw [h, image_image]; rfl
    exact (congrArg F eq).trans (embed_eq hf _ _ _)
  · intro A B t h
    apply hf.2.2.2 (embedBody e A) (embedBody e B) (e t)
    simp only [embedBody, ConvexBody.coe_mk, h, image_image, map_add]

open scoped InnerProductSpace in
private def hyperplane {v : E (n + 1)} (hv : v ≠ 0) : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] E n := by
  have : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp [E]⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hv).repr

open scoped InnerProductSpace in
private lemma simple_of_restrict {F : ConvexBody (E (n + 1)) → ℝ} (hf : IsValuation F)
    (e : E n →ₗᵢ[ℝ] E (n + 1)) (h : ∀ A, F (embedBody e A) = 0) : Simple F := by
  refine ⟨hf, fun A hA => ?_⟩
  obtain ⟨x, hx⟩ := A.nonempty
  let S := affineSpan ℝ (A : Set (E (n + 1)))
  have hS : S.direction ≠ ⊤ := by
    intro he
    have htop := (AffineSubspace.direction_eq_top_iff_of_nonempty
      (show (S : Set (E (n + 1))).Nonempty from ⟨x, subset_affineSpan ℝ _ hx⟩)).mp he
    exact (nonempty_iff_ne_empty.mp (A.convex.interior_nonempty_iff_affineSpan_eq_top.mpr htop)) hA
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hS)
  let K := (ℝ ∙ v)ᗮ
  let U := hyperplane hv'
  let J := K.subtypeₗᵢ.comp U.symm.toLinearIsometry
  let P := U.toLinearIsometry.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  let B : ConvexBody (E (n + 1)) := A + ⟨{-x}, convex_singleton _, isCompact_singleton,
    singleton_nonempty _⟩
  have hB : (B : Set (E (n + 1))) = (· + -x) '' (A : Set (E (n + 1))) := add_singleton
  let C : ConvexBody (E n) := ⟨P '' (B : Set (E (n + 1))), B.convex.linear_image P.toLinearMap,
    B.isCompact.image P.continuous, B.nonempty.image _⟩
  have fix (z : E (n + 1)) (hz : z ∈ B) : J (P z) = z := by
    have hm : z ∈ K := by
      rw [← SetLike.mem_coe, hB] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (Submodule.inner_left_of_mem_orthogonal (K := S.direction)
          (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy)
            (subset_affineSpan ℝ _ hx)) hv)
    let w : K := ⟨z, hm⟩
    change (U.symm (U (K.orthogonalProjectionOnto w)) : E (n + 1)) = _
    rw [U.symm_apply_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have eq : embedBody J C = B := by
    apply ConvexBody.ext
    change J '' (P '' (B : Set (E (n + 1)))) = _
    rw [image_image, Set.image_congr (show EqOn (fun z => J (P z)) id B from fun z hz => fix z hz),
      image_id]
  rw [hf.2.2.2 _ _ _ hB, ← eq, embed_eq hf J e, h]

private lemma separating_samples (n : ℕ) :
    ∃ K : Fin (n + 1) → ConvexBody (E n),
      ∀ f, IsValuation f → (∀ i, f (K i) = 0) → ∀ A, f A = 0 := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun f _ h A => ?_⟩
    have eq : A = 0 := by
      apply ConvexBody.ext
      ext x
      obtain ⟨y, hy⟩ := A.nonempty
      have h0 : (0 : E 0) ∈ A := Subsingleton.elim y (0 : E 0) ▸ hy
      simp [Subsingleton.elim x (0 : E 0), h0]
    rw [eq]; exact h 0
  | succ n ih =>
    obtain ⟨K, hk⟩ := ih
    obtain ⟨v, hv⟩ := exists_ne (0 : E (n + 1))
    let e := (hyperplane hv).symm.toLinearIsometry
    let J := (Submodule.subtypeₗᵢ _).comp e
    obtain ⟨b⟩ : Nonempty (Frame (n + 1)) :=
      AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [E])
    let B : ConvexBody (E (n + 1)) := ⟨simplex b, convex_convexHull ..,
      (finite_range b).isCompact_convexHull _, (range_nonempty b).convexHull⟩
    refine ⟨Fin.cons B (fun i => embedBody J (K i)), fun f hf h => ?_⟩
    have res : ∀ A, f (embedBody J A) = 0 := hk _ (restrict_val hf J) fun i => by
      simpa only [Function.comp_apply, Fin.cons_succ] using h i.succ
    apply (simple_of_restrict hf J res).determined b
    exact (value_body B).trans (by simpa using h 0)

/-- **Hadwiger's theorem.** For every natural number $n$, the real vector space of continuous
invariant valuations on the convex bodies of $\mathbb{R}^n$ (continuous, additive, and invariant
under linear isometries and translations) is finite-dimensional of dimension $n + 1$.

Source: H. Hadwiger (1937). Listed as §31 in O. Knill, Some Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `hadwiger`. -/
public theorem hadwiger (n : ℕ) : Module.finrank ℝ (valuations n) = n + 1 := by
  obtain ⟨K, hk⟩ := separating_samples n
  let L : valuations n →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun f i => f.val (K i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (funext (hk f.val f.property (fun i => congrFun hf i)))
  have := Module.Finite.of_injective L hi
  exact le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective hi) (parallel_lower n)

end

end ConvexGeometry

end MathlibExt.Geometry.HadwigerWanted

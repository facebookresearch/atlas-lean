/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Convex.HannerPolytope
public import MathlibExt.Analysis.Convex.OriginSymmetric
public import MathlibExt.Analysis.InnerProductSpace.PolarSet
public import MathlibExt.Geometry.SymmetricMahlerVolume.AmbientSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import MathlibExt.Analysis.InnerProductSpace.PolarSetAdjoint

/-!
# Equality cases of the symmetric Mahler inequality

This module defines the symmetric Mahler inequality
`MathlibExt.Geometry.SymmetricMahlerVolumeWanted.conjecture` and its equality statement
`MathlibExt.Geometry.SymmetricMahlerVolumeWanted.hannerEqualityConjecture`, and proves the latter:
for `n > 0`, a compact convex origin-symmetric `K ⊆ ℝⁿ` with `0` in its interior satisfies
`n! * volume K * volume (polarSet K) = 4 ^ n` exactly when `K` is a Hanner polytope.

## Main results

* `MathlibExt.Geometry.SymmetricMahlerVolumeWanted.hannerEqualityConjecture_holds`: the equality
  cases are exactly the Hanner polytopes.

## Outline of the proof

* Hanner polytopes give equality: the normalized volume product is multiplicative under `ℓ∞` and
  `ℓ1` sums and invariant under invertible linear maps.
* Conversely, for `λ(t) = (8/π²) ∑ (-1)^j cos((2j+1)πt/2)/(2j+1)²` and `y` in the polar body, let
  `L(y) = {x | ∀ v ∈ K, ⟪v, x⟫ ≤ λ⟪v, y⟫}`, and let `S(y)` be the set of the sums `∑ i, a i • u i`
  of `n` points `u i ∈ K` with `a i ≥ 0` and `∑ i, a i ≤ 1` such that, for one `x ∈ L(y)`,
  `⟪u i, x⟫ = λ⟪u i, y⟫` for every `i`. The set of pairs `(p, y)` with `p ∈ S(y)`
  has volume at least `4 ^ n / n!`. This is first proved for spanning finite families of vectors
  with distinct representatives up to sign via a Monge–Ampère mass inequality for the conformal
  map with boundary values `λ(t) + it`, and then passes to the limit.
* If equality holds, `S(y) = K` for every `y` in the polar body. Hence `K` is a polytope whose
  vertices and facet normals pair to `±1`, and disjoint faces of `K` lie in opposite facets.
* For dimension `n ≥ 2` such polytopes split as `ℓ1` or `ℓ∞` sums (and the 1-dimensional case is
  a segment), so induction on the dimension finishes the proof.

## References

The equality statement is from M. Fradelizi, M. Meyer and A. Zvavitch, Volume product, in Harmonic
Analysis and Convexity, De Gruyter (2023), 163–222, doi:10.1515/9783110775389-005 (quoted from
arXiv:2301.06131v1).

The first proof of the equality case of the symmetric Mahler conjecture appeared in OpenAI,
manuscript of 22 September 2026 (not read; unverified). A more general theorem with all equality
cases is due to M. Fradelizi and C. Lin, arXiv:2612.35348 (2026). This proof follows Fradelizi and
Lin, Theorem 1.1 at τ = 0, and A. B. Hansen and Å. Lima, Acta Math. 146 (1981), 1–23, §§7.1, 7.6,
7.8–7.10. This proof makes no claim of independence or priority.

This row proves only the equality case; the inequality itself is still a statement to prove on main
(`conjecture_holds`).

Further references of the statement:
S. Reisner, Random polytopes and the volume-product of symmetric convex bodies, Math. Scand. 57
(1985), 386–392, doi:10.7146/math.scand.a-12124; H. Iriyeh and M. Shibata, Symmetric Mahler's
conjecture for the volume product in the 3-dimensional case, Duke Math. J. 169 (2020), no. 6,
1077–1134, doi:10.1215/00127094-2019-0072, abstract.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-! The polar body of `K` with respect to the origin is the shared
`MetaMathlibExt.polarSet K = {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}`, and central symmetry about the
origin is the shared `MetaMathlibExt.IsOriginSymmetric K`. -/

/-- The symmetric Mahler conjecture: an origin-symmetric convex body in
`ℝⁿ` has volume product at least `4ⁿ / n!`.

The displayed inequality has been multiplied by `n!` to avoid division in
`ENNReal`. -/
def conjecture : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ K : Set (AmbientSpace n),
      Convex ℝ K → IsCompact K → (0 : AmbientSpace n) ∈ interior K →
      MetaMathlibExt.IsOriginSymmetric K →
        (4 : ℝ≥0∞) ^ n ≤
          (Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K)

/-- The conjectured equality cases in the symmetric Mahler inequality are
exactly the Hanner polytopes. The volume product is factorial-normalized as in
`conjecture`; this declaration neither assumes nor proves the inequality. -/
def hannerEqualityConjecture : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ K : Set (AmbientSpace n),
      Convex ℝ K → IsCompact K → (0 : AmbientSpace n) ∈ interior K →
      MetaMathlibExt.IsOriginSymmetric K →
        ((Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K) =
            (4 : ℝ≥0∞) ^ n ↔
          MetaMathlibExt.IsHannerPolytope K)

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted

end

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

section

/-! ### Definitions -/

section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- `λ(t) = (8/π²) ∑ (-1)^j cos((2j+1)πt/2)/(2j+1)²`. -/
private noncomputable def lam (t : ℝ) : ℝ :=
  8 / Real.pi ^ 2 *
    ∑' j : ℕ, (-1 : ℝ) ^ j * Real.cos ((2 * j + 1) * (Real.pi * t / 2)) / (2 * j + 1) ^ 2

/-- `Φ(z) = (8/π²) ∑ (-1)^j z^(2j+1)/(2j+1)²`. -/
private noncomputable def Phi (z : ℂ) : ℂ :=
  8 / (Real.pi : ℂ) ^ 2 * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j + 1) / (2 * j + 1) ^ 2

/-- The complex-linear extension of the real pairing. -/
private noncomputable def cpair {n : ℕ} (v : Fin n → ℝ) (z : Fin n → ℂ) : ℂ := ∑ a, (v a : ℂ) * z a

/-- The set of pairs `(p, y)` reached by the simplices attached to a finite family `v`. -/
private def Cfin {n : ℕ} {ι : Type*} (v : ι → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {q | ∃ (f : Fin n → ι) (s : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
    (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1 ∧ q.1 = ∑ i, a i • s i • v (f i) ∧
    (∀ i, ⟪s i • v (f i), x⟫ = lam ⟪v (f i), q.2⟫) ∧
    ∀ j, |⟪v j, q.2⟫| ≤ 1 ∧ |⟪v j, x⟫| ≤ lam ⟪v j, q.2⟫}

/-- The set of pairs `(p, y)` reached in the limit for a body `K`. -/
private def CK {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {q | q.2 ∈ MetaMathlibExt.polarSet K ∧
    ∃ (x : EuclideanSpace ℝ (Fin n)) (u : Fin n → EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
    (∀ i, u i ∈ K) ∧ (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1 ∧ q.1 = ∑ i, a i • u i ∧
    (∀ i, ⟪u i, x⟫ = lam ⟪u i, q.2⟫) ∧ ∀ v ∈ K, ⟪v, x⟫ ≤ lam ⟪v, q.2⟫}

/-- A self-dual system of `±1` functions (`α` = vertices, `β` = facet normals; finiteness is
supplied separately where needed). -/
private structure HSys {α β : Type*} (M : α → β → ℝ) : Prop where
  sq : ∀ a w, M a w = 1 ∨ M a w = -1
  negl : ∀ a, ∃ a', ∀ w, M a' w = -M a w
  negr : ∀ w, ∃ w', ∀ a, M a w' = -M a w
  injl : ∀ a b, (∀ w, M a w = M b w) → a = b
  injr : ∀ w u, (∀ a, M a w = M a u) → w = u
  compl : ∀ a b c, (∀ w, M a w + M b w - M c w = 1 ∨ M a w + M b w - M c w = -1) →
    ∃ d, ∀ w, M d w = M a w + M b w - M c w
  compr : ∀ w u t, (∀ a, M a w + M a u - M a t = 1 ∨ M a w + M a u - M a t = -1) →
    ∃ d, ∀ a, M a d = M a w + M a u - M a t
  sep : ∀ A B : Set α, (∃ w, ∀ a ∈ A, M a w = 1) → (∃ w, ∀ b ∈ B, M b w = 1) →
    (∃ w, (∀ a ∈ A, M a w = 1) ∧ ∀ b ∈ B, M b w = -1) ∨
      ∃ v, (∀ w, (∀ a ∈ A, M a w = 1) → M v w = 1) ∧ ∀ w, (∀ b ∈ B, M b w = 1) → M v w = 1

/-- Closure of a set of rows. -/
private def cl {α β : Type*} (M : α → β → ℝ) (A : Set α) : Set α :=
  {v | ∀ w, (∀ a ∈ A, M a w = 1) → M v w = 1}

/-- Closed subsets of a facet (the empty face is allowed). -/
private def Face {α β : Type*} (M : α → β → ℝ) (A : Set α) : Prop :=
  (∃ w, ∀ a ∈ A, M a w = 1) ∧ cl M A ⊆ A

/-- `G` is a maximal proper face of the face `F`. -/
private structure FacetOf {α β : Type*} (M : α → β → ℝ) (G F : Set α) : Prop where
  left : Face M G
  right : Face M F
  ssub : G ⊂ F
  gen : ∀ x ∈ F, x ∉ G → F ⊆ cl M (insert x G)

/-- `F` is the disjoint union of two maximal proper faces `G` and `H`. -/
private structure MFace {α β : Type*} (M : α → β → ℝ) (F G H : Set α) : Prop where
  fst : FacetOf M G F
  snd : FacetOf M H F
  disj : Disjoint G H
  union : G ∪ H = F

/-- `S` splits the rows: every pair of columns can be glued along `S`. -/
private def Splits {α β : Type*} (M : α → β → ℝ) (S : Set α) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ w u, ∃ t, (∀ a ∈ S, M a t = M a w) ∧ ∀ a ∈ Sᶜ, M a t = M a u

/-- The geometric system: vertices `V` and sign functionals `W`. -/
private structure Sys {X : Type*} [AddCommGroup X] [Module ℝ X] (V : Set X)
    (W : Set (Module.Dual ℝ X)) : Prop where
  finV : V.Finite
  finW : W.Finite
  memV : ∀ x, x ∈ V ↔ ∀ w ∈ W, w x = 1 ∨ w x = -1
  memW : ∀ w, w ∈ W ↔ ∀ x ∈ V, w x = 1 ∨ w x = -1
  spanV : Submodule.span ℝ V = ⊤
  sepW : ∀ x, (∀ w ∈ W, w x = 0) → x = 0
  sep : ∀ A ⊆ V, ∀ B ⊆ V, (∃ w ∈ W, ∀ a ∈ A, w a = 1) → (∃ w ∈ W, ∀ b ∈ B, w b = 1) →
    (∃ w ∈ W, (∀ a ∈ A, w a = 1) ∧ ∀ b ∈ B, w b = -1) ∨
      ∃ v ∈ V, (∀ w ∈ W, (∀ a ∈ A, w a = 1) → w v = 1) ∧ ∀ w ∈ W, (∀ b ∈ B, w b = 1) → w v = 1

end

end

section

/-! ### The function `λ` and the conformal map `Φ` -/

section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

private noncomputable def a_F (z : ℂ) : ℂ := ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j + 1) / (2 * j + 1)
    ^ 2
private noncomputable def a_g (z : ℂ) : ℂ := ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j + 1) / (2 * j + 1)

private theorem a_Phi (z : ℂ) : Phi z = 8 / (Real.pi : ℂ) ^ 2 * a_F z := rfl

private theorem a_sum2 : Summable fun j : ℕ => 1 / (2 * (j : ℝ) + 1) ^ 2 := by
  have h : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  have := h.comp_injective (i := fun j : ℕ => 2 * j + 1) (fun a b h => by simpa using h)
  refine this.congr fun j => ?_
  simp

private theorem a_cast (j : ℕ) : (2 * (j : ℂ) + 1) = ((2 * (j : ℝ) + 1 : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem a_normF {z : ℂ} (hz : ‖z‖ ≤ 1) (j : ℕ) :
    ‖(-1 : ℂ) ^ j * z ^ (2 * j + 1) / (2 * j + 1) ^ 2‖ ≤ 1 / (2 * (j : ℝ) + 1) ^ 2 := by
  have h1 : ‖(2 * (j : ℂ) + 1)‖ = 2 * (j : ℝ) + 1 := by
    rw [a_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, h1, norm_neg, norm_one, one_pow, one_mul]
  gcongr
  exact pow_le_one₀ (norm_nonneg _) hz

private theorem a_summF {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun j : ℕ => (-1 : ℂ) ^ j * z ^ (2 * j + 1) / (2 * j + 1) ^ 2 :=
  Summable.of_norm_bounded a_sum2 (a_normF hz)

private theorem a_contF : ContinuousOn a_F (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (fun j => by fun_prop) a_sum2 fun j z hz => a_normF ?_ j
  simpa using hz

private theorem a_diffF : DifferentiableOn ℂ a_F (Metric.ball 0 1) := by
  refine Complex.differentiableOn_tsum_of_summable_norm a_sum2 (fun j => by fun_prop)
    Metric.isOpen_ball fun j z hz => a_normF ?_ j
  exact (by simpa using hz : ‖z‖ < 1).le

private theorem a_derivF_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => (-1 : ℂ) ^ j * z ^ (2 * j) / (2 * j + 1)) (deriv a_F z) := by
  have := Complex.hasSum_deriv_of_summable_norm (z := z) a_sum2
    (F := fun (j : ℕ) (z : ℂ) => (-1 : ℂ) ^ j * z ^ (2 * j + 1) / (2 * j + 1) ^ 2)
    (fun j => by fun_prop) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
    (fun j z hz => a_normF (by simpa using (mem_ball_zero_iff.1 hz).le) j) (by simpa using hz)
  refine this.congr_fun fun j => ?_
  have hj : (2 * (j : ℂ) + 1) ≠ 0 := by
    rw [a_cast]; exact_mod_cast (by positivity : (2 * (j : ℝ) + 1) ≠ 0)
  have h := (((hasDerivAt_pow (2 * j + 1) z).const_mul ((-1 : ℂ) ^ j)).div_const
    ((2 * (j : ℂ) + 1) ^ 2)).deriv
  rw [h]
  push_cast
  field_simp

private theorem a_z_derivF {z : ℂ} (hz : ‖z‖ < 1) : z * deriv a_F z = a_g z := by
  rw [← (a_derivF_hasSum hz).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  ring

private theorem a_g_hasDerivAt {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt a_g (1 / (1 + z ^ 2)) z := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hr1
  have hs : Summable fun j : ℕ => r * (r ^ 2) ^ j :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left r
  have hb : ∀ (j : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      ‖(-1 : ℂ) ^ j * w ^ (2 * j + 1) / (2 * j + 1)‖ ≤ r * (r ^ 2) ^ j := by
    intro j w hw
    have hw' : ‖w‖ ≤ r := by simpa using (mem_ball_zero_iff.1 hw).le
    have h1 : ‖(2 * (j : ℂ) + 1)‖ = 2 * (j : ℝ) + 1 := by
      rw [a_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_div, norm_mul, norm_pow, norm_pow, h1, norm_neg, norm_one, one_pow, one_mul]
    calc ‖w‖ ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤ ‖w‖ ^ (2 * j + 1) :=
          div_le_self (by positivity) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      _ ≤ r ^ (2 * j + 1) := by gcongr
      _ = _ := by ring
  have hzb : z ∈ Metric.ball (0 : ℂ) r := by simpa using hr1
  have hd := Complex.hasSum_deriv_of_summable_norm (z := z) hs
    (F := fun (j : ℕ) (z : ℂ) => (-1 : ℂ) ^ j * z ^ (2 * j + 1) / (2 * j + 1))
    (fun j => by fun_prop) Metric.isOpen_ball hb hzb
  have hD := Complex.differentiableOn_tsum_of_summable_norm hs
    (F := fun (j : ℕ) (z : ℂ) => (-1 : ℂ) ^ j * z ^ (2 * j + 1) / (2 * j + 1))
    (fun j => by fun_prop) Metric.isOpen_ball hb
  have hda : HasDerivAt a_g (deriv a_g z) z :=
    (hD.differentiableAt (Metric.isOpen_ball.mem_nhds hzb)).hasDerivAt
  have hgeo : HasSum (fun j : ℕ => (-(z ^ 2)) ^ j) (1 - -(z ^ 2))⁻¹ := by
    refine hasSum_geometric_of_norm_lt_one ?_
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by norm_num)
  have he : deriv a_g z = 1 / (1 + z ^ 2) := by
    rw [one_div, ← sub_neg_eq_add]
    refine (hd.congr_fun fun j => ?_).unique hgeo
    have hj : (2 * (j : ℂ) + 1) ≠ 0 := by
      rw [a_cast]; exact_mod_cast (by positivity : (2 * (j : ℝ) + 1) ≠ 0)
    have h := (((hasDerivAt_pow (2 * j + 1) z).const_mul ((-1 : ℂ) ^ j)).div_const
      (2 * (j : ℂ) + 1)).deriv
    rw [h]
    push_cast
    rw [neg_pow, ← pow_mul]
    field_simp
  rwa [he] at hda

private theorem a_re_inv {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 / (1 + w)).re := by
  have h1 : 0 < (1 + w).re := by
    have := (abs_le.1 (Complex.abs_re_le_norm w)).1
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h2 : (1 + w) ≠ 0 := fun h => by simp [h] at h1
  rw [one_div, Complex.inv_re]
  exact div_pos h1 (Complex.normSq_pos.2 h2)

private theorem a_g_zero : a_g 0 = 0 := by simp [a_g]

private theorem a_re_derivF {z : ℂ} (hz : ‖z‖ < 1) : 0 < (deriv a_F z).re := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have h := a_derivF_hasSum (z := 0) (by simp)
    have h2 : HasSum (fun j : ℕ => (-1 : ℂ) ^ j * 0 ^ (2 * j) / (2 * j + 1)) 1 := by
      convert hasSum_single (0 : ℕ) ?_ using 1
      · simp
      · intro j hj; simp [hj]
    rw [h.unique h2]; simp
  · have key : StrictMonoOn (fun t : ℝ => (a_g (t * z) / z).re) (Icc 0 1) := by
      have hd : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (a_g (t * z) / z).re) (1 / (1 + (t * z) ^ 2)).re t := by
        intro t ht
        have hn : ‖(t : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
          nlinarith [ht.2, norm_nonneg z]
        have h1 : HasDerivAt (fun s : ℂ => a_g (s * z) / z) (1 / (1 + (t * z) ^ 2)) (t : ℂ) := by
          have := ((a_g_hasDerivAt hn).comp (t : ℂ)
            ((hasDerivAt_id (t : ℂ)).mul_const z)).div_const z
          exact this.congr_deriv (by field_simp)
        exact h1.real_of_complex
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      refine a_re_inv ?_
      rw [norm_pow]
      refine pow_lt_one₀ (norm_nonneg _) ?_ (by norm_num)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]
      nlinarith [ht'.2, norm_nonneg z]
    have := key (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    simp only [Complex.ofReal_zero, zero_mul, a_g_zero, zero_div, Complex.zero_re,
      Complex.ofReal_one, one_mul] at this
    rwa [← a_z_derivF hz, mul_div_cancel_left₀ _ hz0] at this

private theorem a_injF : InjOn a_F (Metric.closedBall 0 1) := by
  intro a ha b hb hab
  by_contra hne
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, ‖a + t * (b - a)‖ < 1 := by
    intro t ht
    have := (strictConvex_closedBall ℝ (0 : ℂ) 1) ha hb hne (a := 1 - t) (b := t)
      (by linarith [ht.2]) ht.1 (by ring)
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    convert this using 2
    simp only [Complex.real_smul]; push_cast; ring
  have hsegc : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro t ht
    have := (convex_closedBall (0 : ℂ) 1) ha hb (a := 1 - t) (b := t)
      (by linarith [ht.2]) ht.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  have key : StrictMonoOn (fun t : ℝ => (a_F (a + t * (b - a)) / (b - a)).re) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun t ht => ?_
    · refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div_const ?_ _)
      exact a_contF.comp (by fun_prop) hsegc
    · rw [interior_Icc] at ht
      have hn := hseg t ht
      have h0 : HasDerivAt a_F (deriv a_F (a + t * (b - a))) (a + t * (b - a)) :=
        (a_diffF.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hn))).hasDerivAt
      have h1 : HasDerivAt (fun s : ℂ => a_F (a + s * (b - a)) / (b - a))
          (deriv a_F (a + t * (b - a))) (t : ℂ) := by
        have := (h0.comp (t : ℂ)
          (((hasDerivAt_id (t : ℂ)).mul_const (b - a)).const_add a)).div_const (b - a)
        exact this.congr_deriv (by field_simp)
      rw [h1.real_of_complex.deriv]
      exact a_re_derivF hn
  have := key (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp [hab] at this

private theorem a_const_ne : (8 / (Real.pi : ℂ) ^ 2) ≠ 0 := by
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact div_ne_zero (by norm_num) (pow_ne_zero _ this)

private theorem continuousOn_Phi : ContinuousOn Phi (Metric.closedBall 0 1) :=
  (continuousOn_const (c := 8 / (Real.pi : ℂ) ^ 2)).mul a_contF

private theorem differentiableOn_Phi : DifferentiableOn ℂ Phi (Metric.ball 0 1) :=
  a_diffF.const_mul (8 / (Real.pi : ℂ) ^ 2)

private theorem injOn_Phi : InjOn Phi (Metric.closedBall 0 1) := fun _ ha _ hb h =>
  a_injF ha hb (mul_left_cancel₀ a_const_ne h)

private theorem deriv_Phi_ne {z : ℂ} (hz : ‖z‖ < 1) : deriv Phi z ≠ 0 := by
  have h : deriv Phi z = 8 / (Real.pi : ℂ) ^ 2 * deriv a_F z :=
    ((a_diffF.differentiableAt (Metric.isOpen_ball.mem_nhds
      (by simpa using hz))).hasDerivAt.const_mul _).deriv
  rw [h]
  refine mul_ne_zero a_const_ne fun h0 => ?_
  have := a_re_derivF hz
  simp [h0] at this

private theorem Phi_zero : Phi 0 = 0 := by simp [Phi]

private theorem Phi_neg (z : ℂ) : Phi (-z) = -Phi z := by
  unfold Phi
  rw [← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun j => ?_
  rw [Odd.neg_pow ⟨j, rfl⟩]
  ring

private theorem a_hB {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 *
    Real.cos (2 * Real.pi * n * x)) (Real.pi ^ 2 * (x ^ 2 - x + 6⁻¹)) := by
  have := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have h2 := bernoulliFun_two x
  simp only [bernoulliFun] at h2
  rw [show 2 * 1 = 2 from rfl, h2] at this
  convert this using 1
  rw [Nat.factorial_two]
  push_cast
  ring

private theorem a_even {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ Real.pi) :
    HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2 *
      Real.cos (2 * Real.pi * (2 * k : ℕ) * (y / (2 * Real.pi))))
      (Real.pi ^ 2 * ((y / Real.pi) ^ 2 - y / Real.pi + 6⁻¹) / 4) := by
  have hpi := Real.pi_pos
  have h2 := a_hB (x := y / Real.pi) ⟨div_nonneg h0 hpi.le, by rwa [div_le_one hpi]⟩
  refine (h2.div_const 4).congr_fun fun k => ?_
  rw [show 2 * Real.pi * (2 * k : ℕ) * (y / (2 * Real.pi)) = 2 * Real.pi * k * (y / Real.pi) by
    push_cast; field_simp]
  push_cast
  rw [mul_pow, one_div, one_div, mul_inv]
  ring

private theorem a_odd {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ Real.pi) :
    HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 *
      Real.cos (2 * Real.pi * (2 * k + 1 : ℕ) * (y / (2 * Real.pi))))
      (Real.pi * (Real.pi / 2 - y) / 4) := by
  have hpi := Real.pi_pos
  have h2 := a_hB (x := y / (2 * Real.pi)) ⟨div_nonneg h0 (by positivity), by
    rw [div_le_one (by positivity)]; linarith⟩
  have hs : Summable fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 *
      Real.cos (2 * Real.pi * (2 * k + 1 : ℕ) * (y / (2 * Real.pi))) :=
    h2.summable.comp_injective (i := fun k : ℕ => 2 * k + 1) fun a b h => by simpa using h
  have hu := ((a_even h0 h1).even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2 *
    Real.cos (2 * Real.pi * n * (y / (2 * Real.pi)))) hs.hasSum).unique h2
  have hv : Real.pi * (Real.pi / 2 - y) / 4 =
      Real.pi ^ 2 * ((y / (2 * Real.pi)) ^ 2 - y / (2 * Real.pi) + 6⁻¹) -
      Real.pi ^ 2 * ((y / Real.pi) ^ 2 - y / Real.pi + 6⁻¹) / 4 := by
    field_simp; ring
  rw [hv, ← hu, add_sub_cancel_left]
  exact hs.hasSum

private theorem a_sin_hasSum {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    HasSum (fun j : ℕ => (-1 : ℝ) ^ j * Real.sin ((2 * j + 1) * u) / (2 * j + 1) ^ 2)
      (Real.pi * u / 4) := by
  have hpi := Real.pi_pos
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have ho := a_odd (y := Real.pi / 2 - u) (by linarith) (by linarith)
  rw [sub_sub_cancel] at ho
  refine ho.congr_fun fun j => ?_
  rw [show 2 * Real.pi * (2 * j + 1 : ℕ) * ((Real.pi / 2 - u) / (2 * Real.pi)) =
    (Real.pi / 2 - (2 * j + 1) * u) + j * Real.pi by push_cast; field_simp; ring,
    Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub]
  push_cast; ring

private noncomputable def a_L (u : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j * Real.cos ((2 * j + 1) * u) / (2 * j + 1) ^ 2

private theorem a_lam (t : ℝ) : lam t = 8 / Real.pi ^ 2 * a_L (Real.pi * t / 2) := rfl

private theorem a_normL (u : ℝ) (j : ℕ) :
    ‖(-1 : ℝ) ^ j * Real.cos ((2 * j + 1) * u) / (2 * j + 1) ^ 2‖ ≤ 1 / (2 * (j : ℝ) + 1) ^ 2 := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (j : ℝ) + 1) ^ 2)]
  gcongr
  exact Real.abs_cos_le_one _

private theorem a_contL : Continuous a_L :=
  continuous_tsum (fun j => by fun_prop) a_sum2 fun j u => a_normL u j

private theorem continuous_lam : Continuous lam :=
  continuous_const.mul (a_contL.comp (by fun_prop : Continuous fun t : ℝ => Real.pi * t / 2))

private theorem lam_neg (t : ℝ) : lam (-t) = lam t := by
  rw [a_lam, a_lam]
  refine congrArg _ ?_
  refine tsum_congr fun j => ?_
  rw [show (2 * (j : ℝ) + 1) * (Real.pi * -t / 2) = -((2 * j + 1) * (Real.pi * t / 2)) by ring,
    Real.cos_neg]

private theorem lam_one : lam 1 = 0 := by
  rw [a_lam, a_L]
  have : ∀ j : ℕ,
      (-1 : ℝ) ^ j * Real.cos ((2 * j + 1) * (Real.pi * 1 / 2)) / (2 * j + 1) ^ 2 = 0 := by
    intro j
    rw [show (2 * (j : ℝ) + 1) * (Real.pi * 1 / 2) = Real.pi / 2 + j * Real.pi by ring,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
    simp
  rw [tsum_congr this, tsum_zero, mul_zero]

private theorem a_F_exp (u : ℝ) : (a_F (Complex.exp (u * Complex.I))).re = a_L u ∧
    (|u| ≤ Real.pi / 2 → (a_F (Complex.exp (u * Complex.I))).im = Real.pi * u / 4) := by
  have hs := (a_summF (z := Complex.exp (u * Complex.I))
    (Complex.norm_exp_ofReal_mul_I u).le).hasSum
  have ht : ∀ j : ℕ, (-1 : ℂ) ^ j * Complex.exp (u * Complex.I) ^ (2 * j + 1) / (2 * j + 1) ^ 2 =
      (((-1 : ℝ) ^ j * Real.cos ((2 * j + 1) * u) / (2 * j + 1) ^ 2 : ℝ) : ℂ) +
      (((-1 : ℝ) ^ j * Real.sin ((2 * j + 1) * u) / (2 * j + 1) ^ 2 : ℝ) : ℂ) * Complex.I := by
    intro j
    rw [← Complex.exp_nat_mul, show ((2 * j + 1 : ℕ) : ℂ) * (u * Complex.I) =
      (((2 * j + 1) * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast; ring
  constructor
  · have := (Complex.hasSum_re hs).tsum_eq
    rw [a_F, ← this, a_L]
    refine tsum_congr fun j => ?_
    rw [ht, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero,
      add_zero]
  · intro hu
    have := (Complex.hasSum_im hs).tsum_eq
    rw [a_F, ← this, ← (a_sin_hasSum hu).tsum_eq]
    refine tsum_congr fun j => ?_
    rw [ht, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one,
      zero_add]

private theorem Phi_exp {t : ℝ} (ht : |t| ≤ 1) :
    Phi (Complex.exp ((Real.pi * t / 2 : ℝ) * Complex.I)) = (lam t : ℂ) + t * Complex.I := by
  have hpi := Real.pi_pos
  have h := a_F_exp (Real.pi * t / 2)
  have h2 := h.2 (by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr; nlinarith)
  have hc : (8 / (Real.pi : ℂ) ^ 2) = ((8 / Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [a_Phi, hc]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, h.1, a_lam, Complex.add_re, Complex.re_ofReal_mul,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
  · rw [Complex.im_ofReal_mul, h2, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im,
      Complex.I_im, mul_one, zero_add]
    field_simp; ring

private theorem a_re_quot {c : ℂ} (hc : ‖c‖ < 1) (h : 0 ≤ c.re) :
    c.re / 4 ≤ (1 / (1 + c ^ 2) * c).re := by
  have hn : ‖c ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hc (by norm_num)
  have h1 : (1 + c ^ 2) ≠ 0 := fun h0 => by
    have := a_re_inv hn; rw [h0] at this; simp at this
  have h2 : 0 < Complex.normSq (1 + c ^ 2) := Complex.normSq_pos.2 h1
  have h3 : Complex.normSq (1 + c ^ 2) ≤ 4 := by
    rw [Complex.normSq_eq_norm_sq]
    have : ‖1 + c ^ 2‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    nlinarith [norm_nonneg (1 + c ^ 2)]
  have h4 : (1 / (1 + c ^ 2) * c).re =
      c.re * (1 + Complex.normSq c) / Complex.normSq (1 + c ^ 2) := by
    rw [one_div, ← div_eq_inv_mul, Complex.div_re]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, sq,
      Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  rw [h4]
  calc c.re / 4 ≤ c.re / Complex.normSq (1 + c ^ 2) := by gcongr
    _ ≤ _ := by
      gcongr
      nlinarith [Complex.normSq_nonneg c]

private theorem a_conc_r {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ConcaveOn ℝ (Icc (-(Real.pi / 2)) (Real.pi / 2)) fun u : ℝ =>
      (a_F (r * Complex.exp (u * Complex.I))).re - r / 4 * Real.cos u := by
  have hn : ∀ u : ℝ, ‖(r : ℂ) * Complex.exp (u * Complex.I)‖ < 1 := fun u => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h0]; exact h1
  have hc : ∀ u : ℝ, HasDerivAt (fun s : ℂ => (r : ℂ) * Complex.exp (s * Complex.I))
      (r * Complex.exp (u * Complex.I) * Complex.I) (u : ℂ) := fun u => by
    have := (((hasDerivAt_id (u : ℂ)).mul_const Complex.I).cexp).const_mul (r : ℂ)
    exact this.congr_deriv (by simp; ring)
  have hd1 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (a_F (r * Complex.exp (u * Complex.I))).re)
      (a_g (r * Complex.exp (u * Complex.I)) * Complex.I).re u := fun u => by
    have h : HasDerivAt a_F (deriv a_F (r * Complex.exp (u * Complex.I)))
        (r * Complex.exp (u * Complex.I)) :=
      (a_diffF.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hn u))).hasDerivAt
    have h2 := h.comp (u : ℂ) (hc u)
    refine (h2.congr_deriv ?_).real_of_complex
    rw [← a_z_derivF (hn u)]; ring
  have hd2 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (a_g (r * Complex.exp (u * Complex.I)) *
      Complex.I).re) (-(1 / (1 + (r * Complex.exp (u * Complex.I)) ^ 2) *
        (r * Complex.exp (u * Complex.I))).re) u := fun u => by
    have h2 := ((a_g_hasDerivAt (hn u)).comp (u : ℂ) (hc u)).mul_const Complex.I
    have h3 := h2.real_of_complex
    refine h3.congr_deriv ?_
    rw [← Complex.neg_re]
    congr 1
    linear_combination (1 / (1 + (r * Complex.exp (u * Complex.I)) ^ 2) *
        (r * Complex.exp (u * Complex.I))) * Complex.I_mul_I
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun u => (a_g (r * Complex.exp (u * Complex.I)) * Complex.I).re + r / 4 * Real.sin u)
    (f'' := fun u => -(1 / (1 + (r * Complex.exp (u * Complex.I)) ^ 2) *
        (r * Complex.exp (u * Complex.I))).re + r / 4 * Real.cos u)
    (fun u _ => ?_) (fun u _ => ?_) (fun u _ => ?_) fun u hu => ?_
  · exact ((hd1 u).sub ((Real.hasDerivAt_cos u).const_mul _)).continuousAt.continuousWithinAt
  · exact (((hd1 u).sub ((Real.hasDerivAt_cos u).const_mul (r / 4))).congr_deriv
      (by ring)).hasDerivWithinAt
  · exact ((hd2 u).add ((Real.hasDerivAt_sin u).const_mul (r / 4))).hasDerivWithinAt
  · have hre : ((r : ℂ) * Complex.exp (u * Complex.I)).re = r * Real.cos u := by
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc (interior_subset hu)
    have := a_re_quot (hn u) (by rw [hre]; positivity)
    rw [hre] at this
    linarith

private theorem a_concL : ConcaveOn ℝ (Icc (-(Real.pi / 2)) (Real.pi / 2)) fun u : ℝ =>
    a_L u - 1 / 4 * Real.cos u := by
  have ht : ∀ u : ℝ, Filter.Tendsto (fun r : ℝ =>
      (a_F (r * Complex.exp (u * Complex.I))).re - r / 4 * Real.cos u) (nhdsWithin 1 (Ioo 0 1))
      (nhds (a_L u - 1 / 4 * Real.cos u)) := by
    intro u
    have h1 : ContinuousWithinAt a_F (Metric.closedBall 0 1) (Complex.exp (u * Complex.I)) :=
      a_contF _ (by simp [Complex.norm_exp_ofReal_mul_I])
    have h2 : Filter.Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (u * Complex.I))
        (nhdsWithin 1 (Ioo 0 1)) (nhdsWithin (Complex.exp (u * Complex.I))
          (Metric.closedBall 0 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => (r : ℂ) * Complex.exp (u * Complex.I) := by fun_prop
        have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo 0 1))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with r hr
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
        exact hr.2.le
    have h3 := (Complex.continuous_re.tendsto _).comp (h1.tendsto.comp h2)
    rw [(a_F_exp u).1] at h3
    refine h3.sub ?_
    have : Continuous fun r : ℝ => r / 4 * Real.cos u := by fun_prop
    exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
    simp
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  refine le_of_tendsto_of_tendsto (((ht x).const_smul a).add ((ht y).const_smul b))
    (ht (a • x + b • y)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (a_conc_r hr.1 hr.2).2 hx hy ha hb hab

private theorem strictConcaveOn_lam : StrictConcaveOn ℝ (Icc (-1) 1) lam := by
  have hpi := Real.pi_pos
  have h1 : StrictConcaveOn ℝ (Icc (-(Real.pi / 2)) (Real.pi / 2)) a_L := by
    refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have e1 := a_concL.2 hx hy ha.le hb.le hab
    have e2 := strictConcaveOn_cos_Icc.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at e1 e2 ⊢
    linarith
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hm : ∀ t ∈ Icc (-1 : ℝ) 1, Real.pi * t / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hne : Real.pi * x / 2 ≠ Real.pi * y / 2 := fun h => hxy (by
    field_simp at h; exact h)
  have h2 := h1.2 (hm x hx) (hm y hy) hne ha hb hab
  simp only [smul_eq_mul, a_lam] at h2 ⊢
  have h3 : Real.pi * (a * x + b * y) / 2 = a * (Real.pi * x / 2) + b * (Real.pi * y / 2) := by
    ring
  rw [h3]
  have h4 : 0 < 8 / Real.pi ^ 2 := by positivity
  calc _ = 8 / Real.pi ^ 2 * (a * a_L (Real.pi * x / 2) + b * a_L (Real.pi * y / 2)) := by ring
    _ < _ := by gcongr

private theorem lam_pos {t : ℝ} (h : |t| < 1) : 0 < lam t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have := strictConcaveOn_lam.2 (show (-1 : ℝ) ∈ Icc (-1) 1 by simp)
    (show (1 : ℝ) ∈ Icc (-1) 1 by simp) (by norm_num)
    (show 0 < (1 - t) / 2 by linarith) (show 0 < (1 + t) / 2 by linarith) (by ring)
  rw [lam_neg, lam_one] at this
  simp only [smul_eq_mul, mul_zero, add_zero] at this
  convert this using 2
  ring

private theorem a_abs_sin {x : ℝ} (hx : 0 ≤ x) : |Real.sin x| ≤ x ^ (3 / 4 : ℝ) := by
  rcases le_total x 1 with h | h
  · rcases hx.eq_or_lt with rfl | h0
    · simp
    · calc |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
        _ = x ^ (1 : ℝ) := by rw [abs_of_nonneg hx, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h (by norm_num)
  · exact (Real.abs_sin_le_one x).trans (Real.one_le_rpow h (by norm_num))

private theorem a_sum54 : Summable fun j : ℕ => (2 * (j : ℝ) + 1) ^ (-(5 / 4) : ℝ) := by
  have h : Summable fun n : ℕ => (n : ℝ) ^ (-(5 / 4) : ℝ) :=
    Real.summable_nat_rpow.2 (by norm_num)
  have := h.comp_injective (i := fun j : ℕ => 2 * j + 1) (fun a b h => by simpa using h)
  refine this.congr fun j => ?_
  simp

private theorem a_lam_sub (s : ℝ) : lam (1 - s) = 8 / Real.pi ^ 2 *
    ∑' j : ℕ, Real.sin ((2 * j + 1) * (Real.pi * s / 2)) / (2 * j + 1) ^ 2 := by
  rw [a_lam]
  refine congrArg _ (tsum_congr fun j => ?_)
  rw [show (2 * (j : ℝ) + 1) * (Real.pi * (1 - s) / 2) =
    (Real.pi / 2 - (2 * j + 1) * (Real.pi * s / 2)) + j * Real.pi by ring,
    Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub, ← mul_assoc, ← mul_pow]
  norm_num

private theorem a_lam_le {s : ℝ} (hs : 0 ≤ s) : lam (1 - s) ≤ 8 / Real.pi ^ 2 *
    ((Real.pi / 2) ^ (3 / 4 : ℝ) * ∑' j : ℕ, (2 * (j : ℝ) + 1) ^ (-(5 / 4) : ℝ)) *
      s ^ (3 / 4 : ℝ) := by
  have hpi := Real.pi_pos
  rw [a_lam_sub, mul_assoc]
  gcongr
  have hb : ∀ j : ℕ, ‖Real.sin ((2 * j + 1) * (Real.pi * s / 2)) / (2 * j + 1) ^ 2‖ ≤
      ((Real.pi / 2) ^ (3 / 4 : ℝ) * s ^ (3 / 4 : ℝ)) * (2 * (j : ℝ) + 1) ^ (-(5 / 4) : ℝ) := by
    intro j
    have hj : (0 : ℝ) < 2 * j + 1 := by positivity
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * j + 1) ^ 2),
      div_le_iff₀ (by positivity)]
    refine (a_abs_sin (by positivity)).trans (le_of_eq ?_)
    rw [show (2 * (j : ℝ) + 1) * (Real.pi * s / 2) = (2 * j + 1) * (Real.pi / 2 * s) by ring,
      Real.mul_rpow hj.le (by positivity), Real.mul_rpow (by positivity) hs, mul_assoc,
      ← Real.rpow_natCast (2 * (j : ℝ) + 1) 2, ← Real.rpow_add hj]
    norm_num; ring
  have h1 := tsum_of_norm_bounded (a_sum54.mul_left
    ((Real.pi / 2) ^ (3 / 4 : ℝ) * s ^ (3 / 4 : ℝ))).hasSum hb
  rw [tsum_mul_left] at h1
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  ring

private theorem lam_small (c : ℝ) (hc : 0 < c) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ → lam (1 - s) < c * √s := by
  set C : ℝ := 8 / Real.pi ^ 2 *
    ((Real.pi / 2) ^ (3 / 4 : ℝ) * ∑' j : ℕ, (2 * (j : ℝ) + 1) ^ (-(5 / 4) : ℝ)) with hC
  have hC0 : 0 ≤ C := by
    have := Real.pi_pos
    have : 0 ≤ ∑' j : ℕ, (2 * (j : ℝ) + 1) ^ (-(5 / 4) : ℝ) := tsum_nonneg fun j => by positivity
    positivity
  refine ⟨(c / (C + 1)) ^ (4 : ℝ), by positivity, fun s h0 h1 => ?_⟩
  have h2 : s ^ (1 / 4 : ℝ) < c / (C + 1) := by
    have := Real.rpow_lt_rpow h0.le h1 (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at this
  have h3 : s ^ (3 / 4 : ℝ) = s ^ (1 / 4 : ℝ) * √s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]; norm_num
  rw [lt_div_iff₀ (by positivity)] at h2
  have h4 : 0 < s ^ (1 / 4 : ℝ) := by positivity
  have h5 : 0 < √s := Real.sqrt_pos.2 h0
  calc lam (1 - s) ≤ C * s ^ (3 / 4 : ℝ) := a_lam_le h0.le
    _ = (C * s ^ (1 / 4 : ℝ)) * √s := by rw [h3]; ring
    _ < c * √s := by gcongr; nlinarith

private theorem a_Phi_circle {z : ℂ} (hz : ‖z‖ = 1) :
    |(Phi z).im| ≤ 1 ∧ |(Phi z).re| ≤ lam (Phi z).im := by
  have hpi := Real.pi_pos
  have key : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
      |(Phi z).im| ≤ 1 ∧ |(Phi z).re| ≤ lam (Phi z).im := by
    intro z hz h0
    have ha : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 h0
    have ht : |2 * z.arg / Real.pi| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hpi, abs_two, div_le_one hpi]; linarith
    have h := Phi_exp ht
    rw [show Real.pi * (2 * z.arg / Real.pi) / 2 = z.arg by field_simp] at h
    have he : Complex.exp (z.arg * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at this
    rw [he] at h
    have hre : (Phi z).re = lam (2 * z.arg / Real.pi) := by rw [h]; simp
    have him : (Phi z).im = 2 * z.arg / Real.pi := by rw [h]; simp
    rw [hre, him]
    refine ⟨ht, le_of_eq (abs_of_nonneg ?_)⟩
    rcases ht.lt_or_eq with h1 | h1
    · exact (lam_pos h1).le
    · rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2 <;> simp [h2, lam_neg, lam_one]
  rcases le_total 0 z.re with h | h
  · exact key z hz h
  · have := key (-z) (by rw [norm_neg, hz]) (by simpa using h)
    simpa [Phi_neg, lam_neg] using this

private theorem a_region_convex : Convex ℝ {w : ℂ | |w.im| ≤ 1 ∧ |w.re| ≤ lam w.im} := by
  intro w hw v hv a b ha hb hab
  have hw1 := abs_le.1 hw.1
  have hv1 := abs_le.1 hv.1
  have hc := strictConcaveOn_lam.concaveOn.2 (show w.im ∈ Icc (-1 : ℝ) 1 from hw1)
    (show v.im ∈ Icc (-1 : ℝ) 1 from hv1) ha hb hab
  have hi := (convex_Icc (-1 : ℝ) 1) hw1 hv1 ha hb hab
  simp only [smul_eq_mul] at hc hi
  have h1 : (a • w + b • v).im = a * w.im + b * v.im := by simp
  have h2 : (a • w + b • v).re = a * w.re + b * v.re := by simp
  refine ⟨by rw [h1]; exact abs_le.2 hi, ?_⟩
  rw [h1, h2]
  refine le_trans ?_ hc
  calc |a * w.re + b * v.re| ≤ |a * w.re| + |b * v.re| := abs_add_le _ _
    _ = a * |w.re| + b * |v.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ _ := by gcongr; exacts [hw.2, hv.2]

private theorem a_region_closed : IsClosed {w : ℂ | |w.im| ≤ 1 ∧ |w.re| ≤ lam w.im} := by
  have h1 : Continuous fun w : ℂ => |w.im| := Complex.continuous_im.abs
  have h2 : Continuous fun w : ℂ => |w.re| := Complex.continuous_re.abs
  exact (isClosed_le h1 continuous_const).inter
    (isClosed_le h2 (continuous_lam.comp Complex.continuous_im))

private theorem Phi_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(Phi z).im| ≤ 1 ∧ |(Phi z).re| ≤ lam (Phi z).im := by
  by_contra hn
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point a_region_convex a_region_closed hn
  set c : ℂ := (f 1 : ℂ) - (f Complex.I : ℂ) * Complex.I with hc
  have hf : ∀ w : ℂ, f w = (c * w).re := by
    intro w
    have : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im w).symm
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, hc]
    simp; ring
  have hd : DiffContOnCl ℂ (fun w => Complex.exp (c * Phi w)) (Metric.ball 0 1) := by
    refine ⟨(differentiableOn_Phi.const_mul c).cexp, ?_⟩
    rw [closure_ball _ one_ne_zero]
    exact (continuousOn_const.mul continuousOn_Phi).cexp
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd
    (C := Real.exp u) (fun w hw => ?_) (z := z)
    (by rw [closure_ball _ one_ne_zero]; simpa using hz)
  · rw [Complex.norm_exp, ← hf, Real.exp_le_exp] at hb
    linarith
  · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
    rw [Complex.norm_exp, ← hf, Real.exp_le_exp]
    exact (h1 _ (a_Phi_circle hw)).le

end

end

section

/-! ### A determinant inequality -/

section

open Finset

private theorem b1a_sum_split {n : ℕ} {J : Type*} [Fintype J] (i : Fin (n + 1))
    (F : (Fin (n + 1) → J) → ℝ) :
    ∑ f, F f = ∑ f' : Fin n → J, ∑ j, F (i.insertNth j f') := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← (Fin.insertNthEquiv (fun _ => J) i).sum_comp]
  rfl

private theorem b1a_antisymm {J : Type*} [Fintype J] (s : J → ℝ) (A : J → J → ℝ)
    (hA : ∀ j l, A j l = -A l j) : ∑ j, s j * ∑ l, s l * A j l = 0 := by
  have h : ∑ j, s j * ∑ l, s l * A j l = -∑ j, s j * ∑ l, s l * A j l := by
    calc ∑ j, s j * ∑ l, s l * A j l = ∑ j, ∑ l, s j * (s l * A j l) := by simp [mul_sum]
      _ = ∑ l, ∑ j, s j * (s l * A j l) := sum_comm
      _ = ∑ l, ∑ j, -(s l * (s j * A l j)) := by
        refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
        rw [hA j l]; ring
      _ = _ := by simp [mul_sum]
  linarith

private theorem b1a_swap {n : ℕ} {J : Type*} (i : Fin (n + 1)) (k : Fin n) (f' : Fin n → J)
    (j l : J) :
    Function.update (i.insertNth (α := fun _ => J) l f') (i.succAbove k) j =
      Function.update (i.insertNth (α := fun _ => J) j f') (i.succAbove k) l ∘
        Equiv.swap i (i.succAbove k) := by
  funext m
  rcases eq_or_ne m i with rfl | hm
  · simp
  · rcases eq_or_ne m (i.succAbove k) with rfl | hm'
    · simp
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hm hm', Function.update_of_ne hm',
        Function.update_of_ne hm']
      obtain ⟨m', rfl⟩ := Fin.exists_succAbove_eq hm
      simp

private theorem b1a_cross {n : ℕ} {J : Type*} [Fintype J] (s : J → ℝ) (D : (Fin (n + 1) → J) → ℝ)
    (hD : ∀ f i k, i ≠ k → D (f ∘ Equiv.swap i k) = -D f) (i k : Fin (n + 1)) (hik : i ≠ k) :
    ∑ f : Fin (n + 1) → J, (s (f i) * ∑ j, s j * D (i.insertNth j (i.removeNth f))) *
      (s (f k) * ∑ j, s j * D (k.insertNth j (k.removeNth f))) = 0 := by
  rw [b1a_sum_split i]
  refine sum_eq_zero fun f' _ => ?_
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hik.symm
  have key := b1a_antisymm s
    (fun j l => D (Function.update (i.insertNth (α := fun _ => J) j f') (i.succAbove k) l))
    (fun j l => by rw [b1a_swap i k f' l j, hD _ _ _ hik])
  calc _ = ((∑ j, s j * D (i.insertNth j f')) * s (f' k)) * ∑ j, s j * ∑ l, s l *
      D (Function.update (i.insertNth (α := fun _ => J) j f') (i.succAbove k) l) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth, Fin.insertNth_apply_succAbove,
          Fin.insertNth_removeNth]
        ring
    _ = 0 := by rw [key, mul_zero]

/-- `|ι_s ω| ≤ |s| |ω|` for antisymmetric tensors. -/
private theorem b1a_main {n : ℕ} {J : Type*} [Fintype J] (s : J → ℝ) (D : (Fin (n + 1) → J) → ℝ)
    (hD : ∀ f i k, i ≠ k → D (f ∘ Equiv.swap i k) = -D f)
    (hc : ∀ i : Fin (n + 1), ∃ e : ℝ, e ^ 2 = 1 ∧
      ∀ j (f' : Fin n → J), D (i.insertNth j f') = e * D (Fin.cons j f')) :
    (n + 1 : ℝ) * ∑ f' : Fin n → J, (∑ j, s j * D (Fin.cons j f')) ^ 2 ≤
      (∑ j, s j ^ 2) * ∑ f, D f ^ 2 := by
  classical
  set X := ∑ f' : Fin n → J, (∑ j, s j * D (Fin.cons j f')) ^ 2 with hX
  let W : Fin (n + 1) → (Fin (n + 1) → J) → ℝ := fun i f =>
    s (f i) * ∑ j, s j * D (i.insertNth j (i.removeNth f))
  have hXi : ∀ i : Fin (n + 1), ∑ f' : Fin n → J, (∑ j, s j * D (i.insertNth j f')) ^ 2 = X := by
    intro i
    obtain ⟨e, he, h⟩ := hc i
    refine sum_congr rfl fun f' _ => ?_
    have : ∑ j, s j * D (i.insertNth j f') = e * ∑ j, s j * D (Fin.cons j f') := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [h]; ring
    rw [this, mul_pow, he, one_mul]
  have hWD : ∀ i, ∑ f, W i f * D f = X := by
    intro i
    rw [b1a_sum_split i, ← hXi i]
    refine sum_congr rfl fun f' _ => ?_
    simp only [W, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    rw [sq, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hWW : ∀ i, ∑ f, W i f * W i f = (∑ j, s j ^ 2) * X := by
    intro i
    rw [b1a_sum_split i, ← hXi i, mul_sum]
    refine sum_congr rfl fun f' _ => ?_
    simp only [W, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have h1 : ∑ f, (∑ i, W i f) * D f = (n + 1) * X := by
    simp_rw [sum_mul]
    rw [sum_comm]
    simp [hWD]
  have h2 : ∑ f, (∑ i, W i f) ^ 2 = (n + 1) * ((∑ j, s j ^ 2) * X) := by
    simp_rw [sq (∑ i, W i _), sum_mul_sum]
    rw [sum_comm]
    have : ∀ i, ∑ f, ∑ k, W i f * W k f = (∑ j, s j ^ 2) * X := by
      intro i
      rw [sum_comm, sum_eq_single i, hWW i]
      · intro k _ hk
        exact b1a_cross s D hD i k hk.symm
      · simp
    simp [this]
  have h3 := sum_mul_sq_le_sq_mul_sq univ (fun f => ∑ i, W i f) D
  rw [h1, h2] at h3
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ (∑ j, s j ^ 2) * ∑ f, D f ^ 2 :=
    mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rcases hX0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hS
  · have hn : (0 : ℝ) < n + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ (mul_pos hn h0)
    calc _ = ((n + 1) * X) ^ 2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring

/-- The weighted determinant tensor. -/
private noncomputable def b1a_D {n : ℕ} {J : Type*} (v : J → Fin (n + 1) → ℝ) (G : J → ℝ)
    (f : Fin (n + 1) → J) : ℝ := (∏ i, √(G (f i))) * (Matrix.of fun i a => v (f i) a).det

private theorem b1a_D_eq {n : ℕ} {J : Type*} (v : J → Fin (n + 1) → ℝ) (G : J → ℝ)
    (f : Fin (n + 1) → J) :
    b1a_D v G f = Matrix.detRowAlternating (fun i => fun a => √(G (f i)) * v (f i) a) := by
  rw [b1a_D, ← Matrix.det_mul_column]
  rfl

private theorem b1a_D_swap {n : ℕ} {J : Type*} (v : J → Fin (n + 1) → ℝ) (G : J → ℝ)
    (f : Fin (n + 1) → J) (i k : Fin (n + 1)) (h : i ≠ k) :
    b1a_D v G (f ∘ Equiv.swap i k) = -b1a_D v G f := by
  rw [b1a_D_eq, b1a_D_eq, ← AlternatingMap.map_swap _ _ h]
  rfl

private theorem b1a_D_cons {n : ℕ} {J : Type*} (v : J → Fin (n + 1) → ℝ) (G : J → ℝ)
    (i : Fin (n + 1)) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ ∀ j (f' : Fin n → J),
      b1a_D v G (i.insertNth j f') = e * b1a_D v G (Fin.cons j f') := by
  refine ⟨(-1) ^ (i : ℕ), by rw [← pow_mul, mul_comm, pow_mul]; simp, fun j f' => ?_⟩
  have h := (Matrix.detRowAlternating (n := Fin (n + 1)) (R := ℝ)).map_insertNth i
    (fun a => √(G j) * v j a) (fun m => fun a => √(G (f' m)) * v (f' m) a)
  have e1 : (fun m => fun a => √(G (i.insertNth (α := fun _ => J) j f' m)) *
      v (i.insertNth (α := fun _ => J) j f' m) a) =
      i.insertNth (fun a => √(G j) * v j a) (fun m => fun a => √(G (f' m)) * v (f' m) a) := by
    rw [Fin.eq_insertNth_iff]
    constructor
    · simp
    · funext m; simp [Fin.removeNth]
  have e2 : (fun m => fun a => √(G (Fin.cons (α := fun _ => J) j f' m)) *
      v (Fin.cons (α := fun _ => J) j f' m) a) =
      Matrix.vecCons (fun a => √(G j) * v j a) (fun m => fun a => √(G (f' m)) * v (f' m) a) := by
    funext m
    refine Fin.cases ?_ (fun m => ?_) m <;> simp
  rw [b1a_D_eq, b1a_D_eq, e1, e2, h]
  simp

private theorem b1a_real {n : ℕ} {J : Type*} [Fintype J] (v : J → Fin (n + 1) → ℝ) (G : J → ℝ)
    (s : J → ℝ) (hG : ∀ j, 0 ≤ G j) :
    (n + 1 : ℝ) * ∑ f : Fin n → J, (∏ i, G (f i)) *
        (∑ j, s j * √(G j) * (Matrix.of (Fin.cons (v j) fun i => v (f i))).det) ^ 2 ≤
      (∑ j, s j ^ 2) * ∑ f : Fin (n + 1) → J, (∏ i, G (f i)) *
        (Matrix.of fun i a => v (f i) a).det ^ 2 := by
  have h := b1a_main s (b1a_D v G) (b1a_D_swap v G) (b1a_D_cons v G)
  convert h using 2
  · refine sum_congr rfl fun f _ => ?_
    have : ∑ j, s j * b1a_D v G (Fin.cons j f) = (∏ i, √(G (f i))) *
        ∑ j, s j * √(G j) * (Matrix.of (Fin.cons (v j) fun i => v (f i))).det := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hm : (Matrix.of fun i a => v (Fin.cons (α := fun _ => J) j f i) a) =
          Matrix.of (Fin.cons (v j) fun i => v (f i)) := by
        ext i a
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      rw [b1a_D, hm, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [this, mul_pow, ← prod_pow]
    simp only [Real.sq_sqrt (hG _)]
  · refine sum_congr rfl fun f _ => ?_
    rw [b1a_D, mul_pow, ← prod_pow]
    simp only [Real.sq_sqrt (hG _)]

private theorem det_ineq {n : ℕ} {J : Type*} [Fintype J] (v : J → Fin (n + 1) → ℝ) (G g : J → ℝ)
    (p : J → ℂ) (hG : ∀ j, 0 ≤ G j) (hg : ∀ j, 0 ≤ g j) (hp : ∀ j, ‖p j‖ ^ 2 ≤ g j * G j) :
    (n + 1 : ℝ) * ∑ f : Fin n → J, (∏ i, G (f i)) *
        ‖∑ j, p j * ((Matrix.of (Fin.cons (v j) fun i => v (f i))).det : ℂ)‖ ^ 2 ≤
      (∑ j, g j) * ∑ f : Fin (n + 1) → J, (∏ i, G (f i)) *
        (Matrix.of fun i a => v (f i) a).det ^ 2 := by
  have h0 : ∀ j, G j = 0 → p j = 0 := by
    intro j hj
    have := hp j
    rw [hj, mul_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  have hs : ∀ x : ℂ → ℝ, x 0 = 0 → ∀ j, x (p j) / √(G j) * √(G j) = x (p j) := by
    intro x hx j
    rcases eq_or_ne (G j) 0 with h | h
    · rw [h0 j h, hx]; simp
    · exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hG j) h.symm))
  have h1 := b1a_real v G (fun j => (p j).re / √(G j)) hG
  have h2 := b1a_real v G (fun j => (p j).im / √(G j)) hG
  simp only [hs Complex.re Complex.zero_re] at h1
  simp only [hs Complex.im Complex.zero_im] at h2
  have hT : 0 ≤ ∑ f : Fin (n + 1) → J, (∏ i, G (f i)) *
      (Matrix.of fun i a => v (f i) a).det ^ 2 :=
    sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun i _ => hG _) (sq_nonneg _)
  have h3 : ∑ j, ((p j).re / √(G j)) ^ 2 + ∑ j, ((p j).im / √(G j)) ^ 2 ≤ ∑ j, g j := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rcases eq_or_ne (G j) 0 with h | h
    · simpa [h] using hg j
    · have hpos : 0 < G j := lt_of_le_of_ne (hG j) h.symm
      rw [div_pow, div_pow, Real.sq_sqrt (hG j), ← add_div, div_le_iff₀ hpos]
      have := hp j
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
      nlinarith
  refine le_trans (le_of_eq ?_) ((add_le_add h1 h2).trans ?_)
  · rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun f _ => ?_
    rw [← mul_add]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.re_sum, Complex.im_sum, sq]
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h3 hT

end

end

section

/-! ### The mass inequality -/

section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology ComplexConjugate

private theorem b1b_hasDerivAt_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ => max 0 x ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const _ _
    rw [max_eq_left h.le, mul_zero]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    simp [max_eq_left hy.le]
  · have h1 : HasDerivWithinAt (fun x : ℝ => max 0 x ^ 2) (2 * max 0 (0 : ℝ)) (Iic 0) 0 := by
      have : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Iic 0) 0 := hasDerivWithinAt_const _ _ _
      simp only [max_self, mul_zero]
      refine this.congr (fun y hy => ?_) (by simp)
      simp [max_eq_left (show y ≤ 0 from hy)]
    have h2 : HasDerivWithinAt (fun x : ℝ => max 0 x ^ 2) (2 * max 0 (0 : ℝ)) (Ici 0) 0 := by
      have : HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * max 0 (0 : ℝ)) (Ici 0) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      refine this.congr (fun y hy => ?_) (by simp)
      simp [max_eq_right (show 0 ≤ y from hy)]
    have h3 := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3
  · rw [max_eq_right h.le]
    have : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    simp [max_eq_right hy.le]

/-- The abstract differential inequality. -/
private theorem b1b_mono {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ) (ψ M : α → ℝ)
    (hψm : AEStronglyMeasurable ψ μ) (hψ : ∀ a, 0 ≤ ψ a) (hM : ∀ a, 0 ≤ M a)
    (hMm : AEStronglyMeasurable M μ) (s₁ : ℝ)
    (hint : ∀ s < s₁, Integrable (indicator {a | ψ a ≤ s} M) μ)
    (hkey : ∀ s, 0 < s → s < s₁ →
      (n + 2) * ∫ a, max 0 (s - ψ a) ^ 2 * M a ∂μ ≤ s * ∫ a, 2 * max 0 (s - ψ a) * M a ∂μ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < s₁) :
    (t / s) ^ (n + 2) * ∫ a, max 0 (s - ψ a) ^ 2 * M a ∂μ ≤
      ∫ a, max 0 (t - ψ a) ^ 2 * M a ∂μ := by
  have hm1 : ∀ x : ℝ, AEStronglyMeasurable (fun a => max 0 (x - ψ a) ^ 2 * M a) μ := fun x =>
    ((continuous_const.max (continuous_const.sub continuous_id)).pow 2
      |>.comp_aestronglyMeasurable hψm).mul hMm
  have hm2 : ∀ x : ℝ, AEStronglyMeasurable (fun a => 2 * max 0 (x - ψ a) * M a) μ := fun x =>
    ((continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id)))
      |>.comp_aestronglyMeasurable hψm).mul hMm
  have hind : ∀ x r a, x ≤ r → 0 ≤ r →
      max 0 (x - ψ a) * M a ≤ r * indicator {a | ψ a ≤ r} M a := by
    intro x r a hxr hr
    by_cases h : ψ a ≤ r
    · rw [indicator_of_mem (show a ∈ {a | ψ a ≤ r} from h)]
      exact mul_le_mul_of_nonneg_right (max_le hr (by linarith [hψ a])) (hM a)
    · rw [indicator_of_notMem (show a ∉ {a | ψ a ≤ r} from h), max_eq_left (by linarith)]
      simp
  have hder : ∀ x, 0 < x → x < s₁ → HasDerivAt (fun x => ∫ a, max 0 (x - ψ a) ^ 2 * M a ∂μ)
      (∫ a, 2 * max 0 (x - ψ a) * M a ∂μ) x := by
    intro x hx hx1
    obtain ⟨r, hxr, hr1⟩ := exists_between hx1
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Iio r) (F := fun x a => max 0 (x - ψ a) ^ 2 * M a)
      (F' := fun x a => 2 * max 0 (x - ψ a) * M a)
      (bound := fun a => 2 * (r * indicator {a | ψ a ≤ r} M a))
      (Iio_mem_nhds hxr) (Filter.Eventually.of_forall hm1) ?_ (hm2 x) ?_ ?_ ?_).2
    · refine (((hint r hr1).const_mul r).const_mul r).mono' (hm1 x) (ae_of_all _ fun a => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM a)), sq, mul_assoc]
      exact mul_le_mul (max_le (by linarith) (by linarith [hψ a]))
        (hind x r a hxr.le (by linarith)) (mul_nonneg (le_max_left _ _) (hM a))
        (by linarith)
    · refine ae_of_all _ fun a y hy => ?_
      have hy : y < r := hy
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg two_pos.le (le_max_left _ _)) (hM a)),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hind y r a hy.le (by linarith)) two_pos.le
    · exact ((hint r hr1).const_mul r).const_mul 2
    · refine ae_of_all _ fun a y _ => ?_
      have h1 := (b1b_hasDerivAt_sq (y - ψ a)).comp y ((hasDerivAt_id y).sub_const (ψ a))
      simpa using h1.mul_const (M a)
  set F : ℝ → ℝ := fun x => ∫ a, max 0 (x - ψ a) ^ 2 * M a ∂μ with hF
  have hquot : ∀ x, 0 < x → x < s₁ → HasDerivAt (fun x => F x / x ^ (n + 2))
      (((∫ a, 2 * max 0 (x - ψ a) * M a ∂μ) * x ^ (n + 2) -
        F x * ((n + 2 : ℕ) * x ^ (n + 1))) / (x ^ (n + 2)) ^ 2) x := by
    intro x hx hx1
    exact (hder x hx hx1).div (by simpa using hasDerivAt_pow (n + 2) x) (by positivity)
  have hmon : MonotoneOn (fun x => F x / x ^ (n + 2)) (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) (fun x hx => ?_) (fun x hx => ?_) ?_
    · exact (hquot x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hx
      exact (hquot x (by linarith [hx.1])
        (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1 : x < s₁ := by linarith [hx.2]
      rw [(hquot x hx0 hx1).deriv]
      refine div_nonneg ?_ (by positivity)
      have := mul_le_mul_of_nonneg_right (hkey x hx0 hx1) (pow_nonneg hx0.le (n + 1))
      push_cast
      rw [pow_succ x (n + 1)]
      simp only [hF]
      nlinarith [this]
  have h1 := hmon (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  have ht0 : 0 < t := by linarith
  simp only at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

private theorem b1b_pair_det {m : ℕ} (w : Fin m → Fin (m + 1) → ℝ) :
    ∃ N : Fin (m + 1) → ℝ, ∀ u : Fin (m + 1) → ℝ,
      ∑ a, u a * N a = (Matrix.of (Fin.cons u w)).det := by
  refine ⟨fun a => (-1) ^ (a : ℕ) * (Matrix.of fun i b => w i (a.succAbove b)).det, fun u => ?_⟩
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (Matrix.of (Fin.cons u w)).submatrix Fin.succ a.succAbove =
      Matrix.of fun i b => w i (a.succAbove b) := by
    ext i b
    simp
  rw [this]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

private theorem b1b_cont {X : Type*} [TopologicalSpace X] [T2Space X] {O K : Set X}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) {e : X → ℝ} (he : ContinuousOn e O)
    (h0 : ∀ z ∈ O, z ∉ K → e z = 0) :
    Continuous (O.indicator e) ∧ HasCompactSupport (O.indicator e) := by
  have hz : ∀ z ∉ K, O.indicator e z = 0 := by
    intro z hz
    by_cases h : z ∈ O
    · rw [indicator_of_mem h, h0 z h hz]
    · rw [indicator_of_notMem h]
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, HasCompactSupport.intro hK hz⟩
  by_cases h : z ∈ K
  · have h1 : ContinuousAt e z := he.continuousAt (hO.mem_nhds (hKO h))
    refine h1.congr ?_
    filter_upwards [hO.mem_nhds (hKO h)] with y hy
    rw [indicator_of_mem hy]
  · have h1 : ContinuousAt (fun _ : X => (0 : ℝ)) z := continuousAt_const
    refine h1.congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h] with y hy
    rw [hz y hy]

private theorem b1b_int_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [μ.IsAddHaarMeasure] {X X' : Z → ℝ} {N : Z}
    (hX : Integrable X μ) (hX' : Integrable X' μ) (h : ∀ z, HasLineDerivAt ℝ X (X' z) z N) :
    ∫ z, X' z ∂μ = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ)
    (f := X) (f' := X') (g := fun _ => (1 : ℝ)) (g' := fun _ => (0 : ℝ)) (v := N)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simpa using hX') (by simp) (by simpa using hX)
    (fun x _ => h x) (fun x _ => by
      simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simpa using this.symm

private theorem b1b_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} (e : ℂ) (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t : ℝ => conj (f t) * g t * e) ((conj f' * g 0 + conj (f 0) * g') * e) 0 := by
  have h3 : HasDerivAt (fun t : ℝ => conj (f t)) (conj f') 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  exact (h3.fun_mul hg).mul_const e

private theorem b1b_chi {u : ℝ → ℝ} {u' : ℝ} (s : ℝ) (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun t : ℝ => max 0 (s - u t) ^ 2) (2 * max 0 (s - u 0) * (-u')) 0 :=
  HasDerivAt.comp (0 : ℝ) (h := fun t => s - u t) (b1b_hasDerivAt_sq (s - u 0)) (hu.const_sub s)

private theorem b1b_re {q : ℝ → ℂ} {q' : ℂ} (c : ℂ) (hq : HasDerivAt q q' 0) :
    HasDerivAt (fun t : ℝ => 2 * (c * q t).re) (2 * (c * q').re) 0 :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hq.const_mul c)).const_mul 2

private theorem b1b_sum {J : Type*} [Fintype J] (f g : J → ℝ → ℂ) (f' g' : J → ℂ) (e : J → ℂ)
    (hf : ∀ j, HasDerivAt (f j) (f' j) 0) (hg : ∀ j, HasDerivAt (g j) (g' j) 0) :
    HasDerivAt (fun t : ℝ => ∑ j, conj (f j t) * g j t * e j)
      (∑ j, (conj (f' j) * g j 0 + conj (f j 0) * g' j) * e j) 0 :=
  HasDerivAt.fun_sum fun j _ => b1b_conj_mul (e j) (hf j) (hg j)
private theorem b1b_x {J : Type*} [Fintype J] {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (A B C : J → Z → ℂ) (d : J → ℝ) (z N : Z) (c : ℂ)
    (hA : ∀ j, HasDerivAt (fun t : ℝ => A j (z + t • N)) (B j z * (c * d j)) 0)
    (hB : ∀ j, HasDerivAt (fun t : ℝ => B j (z + t • N)) (C j z * (c * d j)) 0) :
    HasDerivAt (fun t : ℝ => ∑ j, conj (A j (z + t • N)) * B j (z + t • N) * d j)
      (∑ j, (conj (B j z * (c * d j)) * B j z + conj (A j z) * (C j z * (c * d j))) * d j) 0 := by
  have h := b1b_sum (fun j (t : ℝ) => A j (z + t • N)) (fun j (t : ℝ) => B j (z + t • N))
    (fun j => B j z * (c * d j)) (fun j => C j z * (c * d j)) (fun j => (d j : ℂ)) hA hB
  have h0 : z + (0 : ℝ) • N = z := by rw [zero_smul, add_zero]
  rw [h0] at h
  exact h

private theorem b1b_mul2 {f g : ℝ → ℝ} {f' g' : ℝ} (e : ℝ) (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t : ℝ => f t * (e * g t)) (f' * (e * g 0) + f 0 * (e * g')) 0 :=
  hf.fun_mul (hg.const_mul e)

private theorem b1b_line {J : Type*} [Fintype J] {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (A B C : J → Z → ℂ) (d : J → ℝ) (P : Z → ℝ) (s : ℝ) (z N : Z) (c : ℂ)
    (hA : ∀ j, HasDerivAt (fun t : ℝ => A j (z + t • N)) (B j z * (c * d j)) 0)
    (hB : ∀ j, HasDerivAt (fun t : ℝ => B j (z + t • N)) (C j z * (c * d j)) 0)
    (hP : ∀ t : ℝ, P (z + t • N) = P z) :
    HasDerivAt (fun t : ℝ => max 0 (s - ∑ j, ‖A j (z + t • N)‖ ^ 2) ^ 2 * (P (z + t • N) *
        (2 * (c * ∑ j, conj (A j (z + t • N)) * B j (z + t • N) * d j).re)))
      (2 * max 0 (s - ∑ j, ‖A j z‖ ^ 2) *
          (-(2 * (c * ∑ j, conj (A j z) * B j z * d j).re)) *
          (P z * (2 * (c * ∑ j, conj (A j z) * B j z * d j).re)) +
        max 0 (s - ∑ j, ‖A j z‖ ^ 2) ^ 2 * (P z * (2 * (c * ∑ j, (conj (B j z * (c * d j)) * B j z +
          conj (A j z) * (C j z * (c * d j))) * d j).re))) 0 := by
  simp only [hP]
  have h1 : HasDerivAt (fun t : ℝ => ∑ j, ‖A j (z + t • N)‖ ^ 2)
      (2 * (c * ∑ j, conj (A j z) * B j z * d j).re) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hA j).norm_sq
    refine this.congr_deriv ?_
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zero_smul, add_zero, Complex.inner]
    congr 2
    ring
  have h2 := b1b_x A B C d z N c hA hB
  have h8 := b1b_mul2 (P z) (b1b_chi s h1) (b1b_re c h2)
  simpa only [zero_smul, add_zero] using h8

private theorem b1b_alg {J : Type*} [Fintype J] (A B C : J → ℂ) (d : J → ℝ) (x p : ℝ) :
    (2 * x * (-(2 * ((1 : ℂ) * ∑ j, conj (A j) * B j * d j).re)) *
          (p * (2 * ((1 : ℂ) * ∑ j, conj (A j) * B j * d j).re)) +
        x ^ 2 * (p * (2 * ((1 : ℂ) * ∑ j, (conj (B j * (1 * d j)) * B j +
          conj (A j) * (C j * (1 * d j))) * d j).re))) +
      (2 * x * (-(2 * (Complex.I * ∑ j, conj (A j) * B j * d j).re)) *
          (p * (2 * (Complex.I * ∑ j, conj (A j) * B j * d j).re)) +
        x ^ 2 * (p * (2 * (Complex.I * ∑ j, (conj (B j * (Complex.I * d j)) * B j +
          conj (A j) * (C j * (Complex.I * d j))) * d j).re))) =
      4 * (x ^ 2 * (p * ∑ j, d j ^ 2 * ‖B j‖ ^ 2) -
        2 * x * (p * ‖∑ j, conj (A j) * B j * d j‖ ^ 2)) := by
  have h1 : ((1 : ℂ) * ∑ j, (conj (B j * (1 * d j)) * B j +
          conj (A j) * (C j * (1 * d j))) * d j).re +
      (Complex.I * ∑ j, (conj (B j * (Complex.I * d j)) * B j +
          conj (A j) * (C j * (Complex.I * d j))) * d j).re = 2 * ∑ j, d j ^ 2 * ‖B j‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  generalize hq : ∑ j, conj (A j) * B j * d j = q
  have h2 : ((1 : ℂ) * q).re ^ 2 + (Complex.I * q).re ^ 2 = ‖q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  linear_combination (2 * x ^ 2 * p) * h1 - (8 * x * p) * h2

private theorem b1b_intOn {Z : Type*} [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] {O K : Set Z} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {e : Z → ℝ} (he : ContinuousOn e O) (h0 : ∀ z ∈ O, z ∉ K → e z = 0) :
    Integrable (O.indicator e) μ := by
  obtain ⟨h1, h2⟩ := b1b_cont hO hK hKO he h0
  exact h1.integrable_of_hasCompactSupport h2

private theorem b1b_tuple_abs {J : Type*} [Fintype J] {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z)
    [μ.IsAddHaarMeasure] (O : Set Z) (hO : IsOpen O)
    (A B C : J → Z → ℂ) (d : J → ℝ) (P : Z → ℝ) (s : ℝ) (N : ℂ → Z)
    (hcA : ∀ j, ContinuousOn (A j) O) (hcB : ∀ j, ContinuousOn (B j) O)
    (hcC : ∀ j, ContinuousOn (C j) O) (hcP : ContinuousOn P O)
    (hA : ∀ c, ∀ z ∈ O, ∀ j, HasDerivAt (fun t : ℝ => A j (z + t • N c)) (B j z * (c * d j)) 0)
    (hB : ∀ c, ∀ z ∈ O, ∀ j, HasDerivAt (fun t : ℝ => B j (z + t • N c)) (C j z * (c * d j)) 0)
    (hP : ∀ c, ∀ z, ∀ t : ℝ, P (z + t • N c) = P z)
    (hK : IsCompact {z | z ∈ O ∧ ∑ j, ‖A j z‖ ^ 2 ≤ s}) :
    ∫ z in O, max 0 (s - ∑ j, ‖A j z‖ ^ 2) ^ 2 * (P z * ∑ j, d j ^ 2 * ‖B j z‖ ^ 2) ∂μ =
      ∫ z in O, 2 * max 0 (s - ∑ j, ‖A j z‖ ^ 2) *
        (P z * ‖∑ j, conj (A j z) * B j z * d j‖ ^ 2) ∂μ := by
  have hKO : {z | z ∈ O ∧ ∑ j, ‖A j z‖ ^ 2 ≤ s} ⊆ O := fun z hz => hz.1
  have hm : ∀ z ∈ O, z ∉ {z | z ∈ O ∧ ∑ j, ‖A j z‖ ^ 2 ≤ s} →
      max 0 (s - ∑ j, ‖A j z‖ ^ 2) = 0 := by
    intro z hz hz'
    refine max_eq_left ?_
    by_contra hcon
    exact hz' ⟨hz, by linarith⟩
  have hcψ : ContinuousOn (fun z => max 0 (s - ∑ j, ‖A j z‖ ^ 2)) O :=
    (continuous_const.max continuous_id).comp_continuousOn (continuousOn_const.sub
      (continuousOn_finsetSum _ fun j _ => (hcA j).norm.pow 2))
  have hcQ : ContinuousOn (fun z => ∑ j, conj (A j z) * B j z * d j) O :=
    continuousOn_finsetSum _ fun j _ =>
      ((Complex.continuous_conj.comp_continuousOn (hcA j)).mul (hcB j)).mul continuousOn_const
  have hcR : ∀ c : ℂ, ContinuousOn (fun z => ∑ j, (conj (B j z * (c * d j)) * B j z +
      conj (A j z) * (C j z * (c * d j))) * d j) O := fun c =>
    continuousOn_finsetSum _ fun j _ =>
      (((Complex.continuous_conj.comp_continuousOn ((hcB j).mul continuousOn_const)).mul
        (hcB j)).add ((Complex.continuous_conj.comp_continuousOn (hcA j)).mul
          ((hcC j).mul continuousOn_const))).mul continuousOn_const
  have hre : ∀ (c : ℂ) {q : Z → ℂ}, ContinuousOn q O →
      ContinuousOn (fun z => 2 * (c * q z).re) O := fun c q hq =>
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hq))
  set X : ℂ → Z → ℝ := fun c z => max 0 (s - ∑ j, ‖A j z‖ ^ 2) ^ 2 * (P z *
        (2 * (c * ∑ j, conj (A j z) * B j z * d j).re)) with hX
  set X' : ℂ → Z → ℝ := fun c z => 2 * max 0 (s - ∑ j, ‖A j z‖ ^ 2) *
          (-(2 * (c * ∑ j, conj (A j z) * B j z * d j).re)) *
          (P z * (2 * (c * ∑ j, conj (A j z) * B j z * d j).re)) +
        max 0 (s - ∑ j, ‖A j z‖ ^ 2) ^ 2 * (P z * (2 * (c * ∑ j, (conj (B j z * (c * d j)) * B j z +
          conj (A j z) * (C j z * (c * d j))) * d j).re)) with hX'
  have hiX : ∀ c, Integrable (O.indicator (X c)) μ := fun c =>
    b1b_intOn μ hO hK hKO ((hcψ.pow 2).mul (hcP.mul (hre c hcQ))) fun z hz hz' => by
      simp [hX, hm z hz hz']
  have hiX' : ∀ c, Integrable (O.indicator (X' c)) μ := fun c =>
    b1b_intOn μ hO hK hKO (((continuousOn_const.mul hcψ).mul (hre c hcQ).neg).mul
      (hcP.mul (hre c hcQ)) |>.add ((hcψ.pow 2).mul (hcP.mul (hre c (hcR c))))) fun z hz hz' => by
      simp [hX', hm z hz hz']
  have hz : ∀ c, ∫ z in O, X' c z ∂μ = 0 := by
    intro c
    rw [← integral_indicator hO.measurableSet]
    refine b1b_int_zero μ (N := N c) (hiX c) (hiX' c) fun z => ?_
    by_cases h : z ∈ O
    · rw [indicator_of_mem h]
      have h1 : HasDerivAt (fun t : ℝ => X c (z + t • N c)) (X' c z) 0 :=
        b1b_line A B C d P s z (N c) c (hA c z h) (hB c z h) (hP c z)
      refine HasDerivAt.congr_of_eventuallyEq h1 ?_
      have hcl : Continuous fun t : ℝ => z + t • N c := by fun_prop
      have : (fun t : ℝ => z + t • N c) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
        hcl.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds h)
      filter_upwards [this] with t ht
      exact indicator_of_mem (s := O) ht _
    · rw [indicator_of_notMem h]
      have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (0 : ℝ) := hasDerivAt_const _ _
      refine HasDerivAt.congr_of_eventuallyEq h1 ?_
      have hcl : Continuous fun t : ℝ => z + t • N c := by fun_prop
      have : (fun t : ℝ => z + t • N c) ⁻¹' {z | z ∈ O ∧ ∑ j, ‖A j z‖ ^ 2 ≤ s}ᶜ ∈ 𝓝 (0 : ℝ) :=
        hcl.continuousAt.preimage_mem_nhds
          (by simpa using hK.isClosed.isOpen_compl.mem_nhds fun h' => h h'.1)
      filter_upwards [this] with t ht
      by_cases h2 : z + t • N c ∈ O
      · rw [indicator_of_mem h2]
        simp [hX, hm _ h2 ht]
      · rw [indicator_of_notMem h2]
  have hiO : ∀ c, IntegrableOn (X' c) O μ := fun c =>
    (integrable_indicator_iff hO.measurableSet).1 (hiX' c)
  have h2 : ∫ z in O, (X' 1 z + X' Complex.I z) ∂μ = 0 := by
    rw [integral_add (hiO 1) (hiO Complex.I), hz, hz, add_zero]
  have h3 : ∀ z, X' 1 z + X' Complex.I z =
      4 * (max 0 (s - ∑ j, ‖A j z‖ ^ 2) ^ 2 * (P z * ∑ j, d j ^ 2 * ‖B j z‖ ^ 2) -
        2 * max 0 (s - ∑ j, ‖A j z‖ ^ 2) * (P z * ‖∑ j, conj (A j z) * B j z * d j‖ ^ 2)) :=
    fun z => b1b_alg (fun j => A j z) (fun j => B j z) (fun j => C j z) d _ (P z)
  simp only [h3] at h2
  rw [integral_const_mul] at h2
  have h4 := (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have hi1 : Integrable (O.indicator fun z => max 0 (s - ∑ j, ‖A j z‖ ^ 2) ^ 2 *
      (P z * ∑ j, d j ^ 2 * ‖B j z‖ ^ 2)) μ :=
    b1b_intOn μ hO hK hKO ((hcψ.pow 2).mul (hcP.mul (continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((hcB j).norm.pow 2)))) fun z hz hz' => by simp [hm z hz hz']
  have hi2 : Integrable (O.indicator fun z => 2 * max 0 (s - ∑ j, ‖A j z‖ ^ 2) *
      (P z * ‖∑ j, conj (A j z) * B j z * d j‖ ^ 2)) μ :=
    b1b_intOn μ hO hK hKO ((continuousOn_const.mul hcψ).mul (hcP.mul (hcQ.norm.pow 2)))
      fun z hz hz' => by simp [hm z hz hz']
  rw [integral_sub ((integrable_indicator_iff hO.measurableSet).1 hi1)
    ((integrable_indicator_iff hO.measurableSet).1 hi2)] at h4
  exact sub_eq_zero.1 h4

private theorem b1b_cpair_cont {n : ℕ} (v : Fin n → ℝ) : Continuous (cpair v) := by
  unfold cpair
  fun_prop

private theorem b1b_cpair_line {n : ℕ} (v N : Fin n → ℝ) (c : ℂ) (z : Fin n → ℂ) (t : ℝ) :
    cpair v (z + t • fun a => c * (N a : ℂ)) = cpair v z + t * (c * (∑ a, v a * N a : ℝ)) := by
  unfold cpair
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  ring

private theorem b1b_line_deriv {f : ℂ → ℂ} {f' w e : ℂ} (hf : HasDerivAt f f' w) :
    HasDerivAt (fun t : ℝ => f (w + t * e)) (f' * e) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => w + (t : ℂ) * e) e 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e).const_add w
  have h2 : HasDerivAt f f' ((fun t : ℝ => w + (t : ℂ) * e) 0) := by simpa using hf
  exact h2.comp (0 : ℝ) h1

/-- The mass density. -/
private noncomputable def b1bM {n : ℕ} {J : Type*} [Fintype J] (v : J → Fin n → ℝ) (H : J → ℂ → ℂ)
    (z : Fin n → ℂ) : ℝ :=
  ∑ f : Fin n → J, (∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) *
    (Matrix.of fun i a => v (f i) a).det ^ 2

/-- The potential. -/
private noncomputable def b1bψ {n : ℕ} {J : Type*} [Fintype J] (v : J → Fin n → ℝ) (H : J → ℂ → ℂ)
    (z : Fin n → ℂ) : ℝ := ∑ j, ‖H j (cpair (v j) z)‖ ^ 2

private theorem b1b_contOn {n : ℕ} {J : Type*} (v : J → Fin n → ℝ) (U : J → Set ℂ)
    {O : Set (Fin n → ℂ)} (hO : O = {z | ∀ j, cpair (v j) z ∈ U j}) {g : J → ℂ → ℂ}
    (hg : ∀ j, ContinuousOn (g j) (U j)) (j : J) :
    ContinuousOn (fun z => g j (cpair (v j) z)) O := by
  subst hO
  exact (hg j).comp (b1b_cpair_cont (v j)).continuousOn fun z hz => hz j

private theorem b1b_isOpen {n : ℕ} {J : Type*} [Finite J] (v : J → Fin n → ℝ) (U : J → Set ℂ)
    (hU : ∀ j, IsOpen (U j)) : IsOpen {z : Fin n → ℂ | ∀ j, cpair (v j) z ∈ U j} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun j => (hU j).preimage (b1b_cpair_cont (v j))

private theorem b1b_tuple {m : ℕ} {J : Type*} [Fintype J] (v : J → Fin (m + 1) → ℝ) (U : J → Set ℂ)
    (H : J → ℂ → ℂ) (hU : ∀ j, IsOpen (U j)) (hH : ∀ j, DifferentiableOn ℂ (H j) (U j))
    (O : Set (Fin (m + 1) → ℂ)) (hO : O = {z | ∀ j, cpair (v j) z ∈ U j}) (s : ℝ)
    (hK : IsCompact {z | z ∈ O ∧ b1bψ v H z ≤ s}) (f : Fin m → J) :
    ∫ z in O, max 0 (s - b1bψ v H z) ^ 2 *
        ((∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) *
          ∑ j, (Matrix.of (Fin.cons (v j) fun i => v (f i))).det ^ 2 *
            ‖deriv (H j) (cpair (v j) z)‖ ^ 2) =
      ∫ z in O, 2 * max 0 (s - b1bψ v H z) *
        ((∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) *
          ‖∑ j, conj (H j (cpair (v j) z)) * deriv (H j) (cpair (v j) z) *
            ((Matrix.of (Fin.cons (v j) fun i => v (f i))).det : ℂ)‖ ^ 2) := by
  obtain ⟨N, hN⟩ := b1b_pair_det (fun i => v (f i))
  have hH1 : ∀ j, DifferentiableOn ℂ (deriv (H j)) (U j) := fun j => (hH j).deriv (hU j)
  have hH2 : ∀ j, DifferentiableOn ℂ (deriv (deriv (H j))) (U j) := fun j => (hH1 j).deriv (hU j)
  have hOo : IsOpen O := hO ▸ b1b_isOpen v U hU
  have hzero : ∀ i, ∑ a, v (f i) a * N a = 0 := fun i => by
    rw [hN]
    refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
    ext b
    simp
  refine b1b_tuple_abs volume O hOo (fun j z => H j (cpair (v j) z))
    (fun j z => deriv (H j) (cpair (v j) z)) (fun j z => deriv (deriv (H j)) (cpair (v j) z))
    (fun j => (Matrix.of (Fin.cons (v j) fun i => v (f i))).det)
    (fun z => ∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) s (fun c a => c * (N a : ℂ))
    (b1b_contOn v U hO fun j => (hH j).continuousOn)
    (b1b_contOn v U hO fun j => (hH1 j).continuousOn)
    (b1b_contOn v U hO fun j => (hH2 j).continuousOn) ?_ ?_ ?_ ?_ hK
  · exact continuousOn_finsetProd _ fun i _ =>
      (b1b_contOn v U hO (fun j => (hH1 j).continuousOn) (f i)).norm.pow 2
  · intro c z hz j
    have hz' : cpair (v j) z ∈ U j := by rw [hO] at hz; exact hz j
    have h1 := b1b_line_deriv (e := c * (∑ a, v j a * N a : ℝ))
      ((hH j).differentiableAt ((hU j).mem_nhds hz')).hasDerivAt
    simp only [b1b_cpair_line, ← hN]
    exact h1
  · intro c z hz j
    have hz' : cpair (v j) z ∈ U j := by rw [hO] at hz; exact hz j
    have h1 := b1b_line_deriv (e := c * (∑ a, v j a * N a : ℝ))
      ((hH1 j).differentiableAt ((hU j).mem_nhds hz')).hasDerivAt
    simp only [b1b_cpair_line, ← hN]
    exact h1
  · intro c z t
    simp only [b1b_cpair_line, hzero]
    simp

private theorem b1b_M_succ {m : ℕ} {J : Type*} [Fintype J] (v : J → Fin (m + 1) → ℝ) (H : J → ℂ → ℂ)
    (z : Fin (m + 1) → ℂ) :
    ∑ f : Fin m → J, (∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) *
      ∑ j, (Matrix.of (Fin.cons (v j) fun i => v (f i))).det ^ 2 *
        ‖deriv (H j) (cpair (v j) z)‖ ^ 2 = b1bM v H z := by
  unfold b1bM
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => J)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (Matrix.of fun i a => v ((Fin.consEquiv (fun _ : Fin (m + 1) => J)) (j, f) i) a) =
      Matrix.of (Fin.cons (v j) fun i => v (f i)) := by
    ext i a
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.consEquiv]
  rw [h1, Fin.prod_univ_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
  ring

private theorem b1b_M_nonneg {n : ℕ} {J : Type*} [Fintype J] (v : J → Fin n → ℝ) (H : J → ℂ → ℂ)
    (z : Fin n → ℂ) : 0 ≤ b1bM v H z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private theorem b1b_M_contOn {n : ℕ} {J : Type*} [Fintype J] (v : J → Fin n → ℝ) (U : J → Set ℂ)
    (H : J → ℂ → ℂ) (hU : ∀ j, IsOpen (U j)) (hH : ∀ j, DifferentiableOn ℂ (H j) (U j))
    (O : Set (Fin n → ℂ)) (hO : O = {z | ∀ j, cpair (v j) z ∈ U j}) :
    ContinuousOn (b1bM v H) O := by
  unfold b1bM
  exact continuousOn_finsetSum _ fun f _ => (continuousOn_finsetProd _ fun i _ =>
    (b1b_contOn v U hO (fun j => ((hH j).deriv (hU j)).continuousOn) (f i)).norm.pow 2).mul
      continuousOn_const

private theorem b1b_ψ_contOn {n : ℕ} {J : Type*} [Fintype J] (v : J → Fin n → ℝ) (U : J → Set ℂ)
    (H : J → ℂ → ℂ) (hH : ∀ j, DifferentiableOn ℂ (H j) (U j))
    (O : Set (Fin n → ℂ)) (hO : O = {z | ∀ j, cpair (v j) z ∈ U j}) :
    ContinuousOn (b1bψ v H) O := by
  unfold b1bψ
  exact continuousOn_finsetSum _ fun j _ =>
    (b1b_contOn v U hO (fun j => (hH j).continuousOn) j).norm.pow 2

private theorem b1b_key {m : ℕ} {J : Type*} [Fintype J] (v : J → Fin (m + 1) → ℝ) (U : J → Set ℂ)
    (H : J → ℂ → ℂ) (hU : ∀ j, IsOpen (U j)) (hH : ∀ j, DifferentiableOn ℂ (H j) (U j))
    (O : Set (Fin (m + 1) → ℂ)) (hO : O = {z | ∀ j, cpair (v j) z ∈ U j}) (s : ℝ)
    (hK : IsCompact {z | z ∈ O ∧ b1bψ v H z ≤ s}) :
    (m + 1 : ℝ) * ∫ z in O, max 0 (s - b1bψ v H z) ^ 2 * b1bM v H z ≤
      ∫ z in O, 2 * max 0 (s - b1bψ v H z) * (b1bψ v H z * b1bM v H z) := by
  have hOo : IsOpen O := hO ▸ b1b_isOpen v U hU
  have hKO : {z | z ∈ O ∧ b1bψ v H z ≤ s} ⊆ O := fun z hz => hz.1
  have hm : ∀ z ∈ O, z ∉ {z | z ∈ O ∧ b1bψ v H z ≤ s} → max 0 (s - b1bψ v H z) = 0 := by
    intro z hz hz'
    refine max_eq_left ?_
    by_contra hcon
    exact hz' ⟨hz, by linarith⟩
  have hcψ := b1b_ψ_contOn v U H hH O hO
  have hcm : ContinuousOn (fun z => max 0 (s - b1bψ v H z)) O :=
    (continuous_const.max continuous_id).comp_continuousOn (continuousOn_const.sub hcψ)
  have hcB : ∀ j, ContinuousOn (fun z => deriv (H j) (cpair (v j) z)) O :=
    b1b_contOn v U hO fun j => ((hH j).deriv (hU j)).continuousOn
  have hcA : ∀ j, ContinuousOn (fun z => H j (cpair (v j) z)) O :=
    b1b_contOn v U hO fun j => (hH j).continuousOn
  have hcP : ∀ f : Fin m → J,
      ContinuousOn (fun z => ∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) O := fun f =>
    continuousOn_finsetProd _ fun i _ => (hcB (f i)).norm.pow 2
  have hio : ∀ {e : (Fin (m + 1) → ℂ) → ℝ}, ContinuousOn e O →
      (∀ z ∈ O, z ∉ {z | z ∈ O ∧ b1bψ v H z ≤ s} → e z = 0) → IntegrableOn e O := fun he h0 =>
    (integrable_indicator_iff hOo.measurableSet).1 (b1b_intOn volume hOo hK hKO he h0)
  have h1 : ∫ z in O, max 0 (s - b1bψ v H z) ^ 2 * b1bM v H z =
      ∫ z in O, ∑ f : Fin m → J, 2 * max 0 (s - b1bψ v H z) *
        ((∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) *
          ‖∑ j, conj (H j (cpair (v j) z)) * deriv (H j) (cpair (v j) z) *
            ((Matrix.of (Fin.cons (v j) fun i => v (f i))).det : ℂ)‖ ^ 2) := by
    rw [integral_finsetSum]
    · simp only [← b1b_tuple v U H hU hH O hO s hK]
      rw [← integral_finsetSum]
      · refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [← Finset.mul_sum, b1b_M_succ]
      · intro f _
        exact hio ((hcm.pow 2).mul ((hcP f).mul (continuousOn_finsetSum _ fun j _ =>
          continuousOn_const.mul ((hcB j).norm.pow 2)))) fun z hz hz' => by simp [hm z hz hz']
    · intro f _
      exact hio ((continuousOn_const.mul hcm).mul ((hcP f).mul ((continuousOn_finsetSum _ fun j _ =>
        ((Complex.continuous_conj.comp_continuousOn (hcA j)).mul (hcB j)).mul
          continuousOn_const).norm.pow 2))) fun z hz hz' => by simp [hm z hz hz']
  rw [h1, ← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ hOo.measurableSet fun z _ => ?_
  · refine hio (continuousOn_const.mul (continuousOn_finsetSum _ fun f _ =>
      (continuousOn_const.mul hcm).mul ((hcP f).mul ((continuousOn_finsetSum _ fun j _ =>
        ((Complex.continuous_conj.comp_continuousOn (hcA j)).mul (hcB j)).mul
          continuousOn_const).norm.pow 2)))) fun z hz hz' => by simp [hm z hz hz']
  · exact hio ((continuousOn_const.mul hcm).mul (hcψ.mul (b1b_M_contOn v U H hU hH O hO)))
      fun z hz hz' => by simp [hm z hz hz']
  · have h2 := det_ineq v (fun j => ‖deriv (H j) (cpair (v j) z)‖ ^ 2)
      (fun j => ‖H j (cpair (v j) z)‖ ^ 2)
      (fun j => conj (H j (cpair (v j) z)) * deriv (H j) (cpair (v j) z))
      (fun j => sq_nonneg _) (fun j => sq_nonneg _) (fun j => by
        rw [norm_mul, RCLike.norm_conj, mul_pow])
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem mass_mono {n : ℕ} {J : Type*} [Fintype J] (v : J → Fin n → ℝ) (U : J → Set ℂ)
    (H : J → ℂ → ℂ) (hU : ∀ j, IsOpen (U j)) (hH : ∀ j, DifferentiableOn ℂ (H j) (U j))
    (O : Set (Fin n → ℂ)) (hO : O = {z | ∀ j, cpair (v j) z ∈ U j}) (s₁ : ℝ)
    (hcpt : ∀ s < s₁, IsCompact {z | z ∈ O ∧ ∑ j, ‖H j (cpair (v j) z)‖ ^ 2 ≤ s})
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < s₁) :
    (t / s) ^ (n + 2) * ∫ z in O, max 0 (s - ∑ j, ‖H j (cpair (v j) z)‖ ^ 2) ^ 2 *
        ∑ f : Fin n → J, (∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) *
          (Matrix.of fun i a => v (f i) a).det ^ 2 ≤
      ∫ z in O, max 0 (t - ∑ j, ‖H j (cpair (v j) z)‖ ^ 2) ^ 2 *
        ∑ f : Fin n → J, (∏ i, ‖deriv (H (f i)) (cpair (v (f i)) z)‖ ^ 2) *
          (Matrix.of fun i a => v (f i) a).det ^ 2 := by
  change (t / s) ^ (n + 2) * ∫ z in O, max 0 (s - b1bψ v H z) ^ 2 * b1bM v H z ≤
    ∫ z in O, max 0 (t - b1bψ v H z) ^ 2 * b1bM v H z
  have hcpt : ∀ s < s₁, IsCompact {z | z ∈ O ∧ b1bψ v H z ≤ s} := hcpt
  have hOo : IsOpen O := hO ▸ b1b_isOpen v U hU
  have hcM := b1b_M_contOn v U H hU hH O hO
  have hcψ := b1b_ψ_contOn v U H hH O hO
  have hψ0 : ∀ z, 0 ≤ b1bψ v H z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine b1b_mono (volume.restrict O) n (b1bψ v H) (b1bM v H)
    (hcψ.aestronglyMeasurable hOo.measurableSet) hψ0 (b1b_M_nonneg v H)
    (hcM.aestronglyMeasurable hOo.measurableSet) s₁ (fun s hs => ?_) (fun s hs hs1 => ?_) hs hst ht
  · have hK := hcpt s hs
    have hKO : {z | z ∈ O ∧ b1bψ v H z ≤ s} ⊆ O := fun z hz => hz.1
    have h1 : IntegrableOn (b1bM v H) {z | z ∈ O ∧ b1bψ v H z ≤ s} :=
      (hcM.mono hKO).integrableOn_compact hK
    have h2 := ((integrable_indicator_iff hK.measurableSet).2 h1).integrableOn (s := O)
    refine h2.congr_fun (fun z hz => ?_) hOo.measurableSet
    by_cases h : b1bψ v H z ≤ s
    · rw [indicator_of_mem (show z ∈ {z | z ∈ O ∧ b1bψ v H z ≤ s} from ⟨hz, h⟩),
        indicator_of_mem (show z ∈ {a | b1bψ v H a ≤ s} from h)]
    · rw [indicator_of_notMem (show z ∉ {z | z ∈ O ∧ b1bψ v H z ≤ s} from fun h' => h h'.2),
        indicator_of_notMem (show z ∉ {a | b1bψ v H a ≤ s} from h)]
  · have hK := hcpt s hs1
    have hKO : {z | z ∈ O ∧ b1bψ v H z ≤ s} ⊆ O := fun z hz => hz.1
    have hcm : ContinuousOn (fun z => max 0 (s - b1bψ v H z)) O :=
      (continuous_const.max continuous_id).comp_continuousOn (continuousOn_const.sub hcψ)
    have hm : ∀ z ∈ O, z ∉ {z | z ∈ O ∧ b1bψ v H z ≤ s} → max 0 (s - b1bψ v H z) = 0 := by
      intro z hz hz'
      refine max_eq_left ?_
      by_contra hcon
      exact hz' ⟨hz, by linarith⟩
    have hi1 : IntegrableOn (fun z => max 0 (s - b1bψ v H z) ^ 2 * b1bM v H z) O :=
      (integrable_indicator_iff hOo.measurableSet).1 (b1b_intOn volume hOo hK hKO
        ((hcm.pow 2).mul hcM) fun z hz hz' => by simp [hm z hz hz'])
    have hi2 : IntegrableOn
        (fun z => 2 * max 0 (s - b1bψ v H z) * (b1bψ v H z * b1bM v H z)) O :=
      (integrable_indicator_iff hOo.measurableSet).1 (b1b_intOn volume hOo hK hKO
        ((continuousOn_const.mul hcm).mul (hcψ.mul hcM)) fun z hz hz' => by simp [hm z hz hz'])
    have h3 : s * ∫ z in O, 2 * max 0 (s - b1bψ v H z) * b1bM v H z =
        2 * (∫ z in O, max 0 (s - b1bψ v H z) ^ 2 * b1bM v H z) +
          ∫ z in O, 2 * max 0 (s - b1bψ v H z) * (b1bψ v H z * b1bM v H z) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul 2) hi2]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have h4 : max 0 (s - b1bψ v H z) ^ 2 = max 0 (s - b1bψ v H z) * (s - b1bψ v H z) := by
        rcases le_total (s - b1bψ v H z) 0 with h | h
        · simp [max_eq_left h]
        · rw [max_eq_right h, sq]
      simp only [h4]
      ring
    rw [h3, add_mul, add_comm]
    gcongr
    rcases n with _ | m
    · simp only [Nat.cast_zero, zero_mul]
      exact setIntegral_nonneg hOo.measurableSet fun z _ =>
        mul_nonneg (mul_nonneg two_pos.le (le_max_left _ _))
          (mul_nonneg (hψ0 z) (b1b_M_nonneg v H z))
    · push_cast
      exact b1b_key v U H hU hH O hO s hK

end

end

section

/-! ### Changes of variables -/

/-- The inverse of `Phi` on the closed unit disc. -/
private noncomputable def hinv : ℂ → ℂ := Function.invFunOn Phi (Metric.closedBall 0 1)

section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

private theorem b2a_hinv_left {z : ℂ} (hz : ‖z‖ ≤ 1) : hinv (Phi z) = z :=
  injOn_Phi.leftInvOn_invFunOn (by simpa using hz)

private theorem b2a_isOpen : IsOpen (Phi '' Metric.ball 0 1) := by
  have han : AnalyticOnNhd ℂ Phi (Metric.ball 0 1) :=
    differentiableOn_Phi.analyticOnNhd Metric.isOpen_ball
  rcases han.is_constant_or_isOpen (convex_ball 0 1).isPreconnected with ⟨w, hw⟩ | h
  · have h0 : Phi 0 = w := hw 0 (by simp)
    have h1 : Phi (1 / 2) = w := hw (1 / 2) (by norm_num)
    have := injOn_Phi (by simp) (by norm_num) (h0.trans h1.symm)
    norm_num at this
  · exact h _ subset_rfl Metric.isOpen_ball

private theorem b2a_cont : ContinuousOn hinv (Phi '' Metric.closedBall 0 1) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨Phi '' (Metric.closedBall 0 1 ∩ t), ?_, ?_⟩
  · exact (((isCompact_closedBall 0 1).inter_right ht).image_of_continuousOn
      (continuousOn_Phi.mono inter_subset_left)).isClosed
  · ext w
    constructor
    · rintro ⟨hw, z, hz, rfl⟩
      rw [mem_preimage, b2a_hinv_left (by simpa using hz)] at hw
      exact ⟨⟨z, ⟨hz, hw⟩, rfl⟩, ⟨z, hz, rfl⟩⟩
    · rintro ⟨⟨z, ⟨hz, hw⟩, rfl⟩, -⟩
      refine ⟨?_, ⟨z, hz, rfl⟩⟩
      rw [mem_preimage, b2a_hinv_left (by simpa using hz)]
      exact hw

private theorem b2a_hasDeriv {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt hinv (deriv Phi z)⁻¹ (Phi z) := by
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hnhds : Phi '' Metric.ball 0 1 ∈ nhds (Phi z) := b2a_isOpen.mem_nhds ⟨z, hzb, rfl⟩
  have hd : HasDerivAt Phi (deriv Phi z) (hinv (Phi z)) := by
    rw [b2a_hinv_left hz.le]
    exact (differentiableOn_Phi.differentiableAt (Metric.isOpen_ball.mem_nhds hzb)).hasDerivAt
  refine HasDerivAt.of_local_left_inverse ?_ hd (deriv_Phi_ne hz) ?_
  · exact b2a_cont.continuousAt
      (Filter.mem_of_superset hnhds (image_mono Metric.ball_subset_closedBall))
  · filter_upwards [hnhds]
    rintro _ ⟨y, hy, rfl⟩
    rw [b2a_hinv_left (by simpa using (le_of_lt (by simpa using hy : ‖y‖ < 1)))]

private theorem hinv_facts : IsOpen (Phi '' Metric.ball 0 1) ∧
    DifferentiableOn ℂ hinv (Phi '' Metric.ball 0 1) ∧
    ContinuousOn hinv (Phi '' Metric.closedBall 0 1) ∧
    ∀ z, ‖z‖ ≤ 1 → hinv (Phi z) = z := by
  refine ⟨b2a_isOpen, ?_, b2a_cont, fun z hz => b2a_hinv_left hz⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (b2a_hasDeriv (by simpa using hz)).differentiableAt.differentiableWithinAt

private theorem b2a_det (c : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det| = ‖c‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  rw [h, abs_of_nonneg (by positivity)]

private theorem b2a_sub (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) (A B : Set ℝ) (hA : A ⊆ Ioi 0)
    (hAm : MeasurableSet A) (himg : (fun s : ℝ => r * s ^ (2 * k)) '' A = B) (f : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in B, f ((ρ / r) ^ ((1 : ℝ) / (2 * k))) =
      ∫⁻ s in A, ENNReal.ofReal (2 * k * r * s ^ (2 * k - 1)) * f s := by
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul
    (f' := fun s => r * (2 * k * s ^ (2 * k - 1))) hAm]
  · refine setLIntegral_congr_fun hAm fun s hs => ?_
    have hs0 : 0 < s := hA hs
    have e1 : (r * s ^ (2 * k) / r) ^ ((1 : ℝ) / (2 * k)) = s := by
      rw [mul_div_cancel_left₀ _ hr.ne', one_div]
      have := Real.pow_rpow_inv_natCast hs0.le (n := 2 * k) (by omega)
      push_cast at this
      exact this
    simp only [e1]
    congr 2
    rw [abs_of_nonneg (by positivity)]
    ring
  · intro s _
    have := ((hasDerivAt_pow (2 * k) s).const_mul r).hasDerivWithinAt (s := A)
    push_cast at this
    exact this
  · intro s hs t ht h
    have h' : s ^ (2 * k) = t ^ (2 * k) := mul_left_cancel₀ hr.ne' h
    exact (pow_left_inj₀ (hA hs).le (hA ht).le (by omega)).1 h'

private theorem b2a_polar (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) (A B : Set ℝ) (hA : A ⊆ Ioi 0)
    (hAm : MeasurableSet A)
    (himg : (fun s : ℝ => r * s ^ (2 * k)) '' A = B) (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ENNReal.ofReal (k / 2) * ∫⁻ q in B ×ˢ Ioo (-Real.pi) Real.pi,
        F (((q.1 / r) ^ ((1 : ℝ) / (2 * k)) : ℝ) * Complex.exp (q.2 * Complex.I)) =
      ∫⁻ z in {z : ℂ | ‖z‖ ∈ A}, F z * ENNReal.ofReal (k ^ 2 * r * ‖z‖ ^ (2 * k - 2)) := by
  have hm : MeasurableSet {z : ℂ | ‖z‖ ∈ A} := measurable_norm hAm
  have hg : Measurable fun s : ℝ × ℝ => F ((s.1 : ℂ) * Complex.exp (s.2 * Complex.I)) := by
    fun_prop
  rw [← lintegral_indicator hm, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  rw [b2a_sub k hk r hr A B hA hAm himg
    (fun s => ∫⁻ y in Ioo (-Real.pi) Real.pi, F ((s : ℂ) * Complex.exp (y * Complex.I)))]
  have key : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 •
      ({z : ℂ | ‖z‖ ∈ A}.indicator
        (fun z => F z * ENNReal.ofReal (k ^ 2 * r * ‖z‖ ^ (2 * k - 2)))
        (Complex.polarCoord.symm p)) ∂(volume.prod volume) =
      ∫⁻ p in A ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal (k ^ 2 * r * p.1 ^ (2 * k - 1)) *
        F ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ∂(volume.prod volume) := by
    rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (hAm.prod measurableSet_Ioo)]
    refine lintegral_congr fun p => ?_
    have e1 : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
      push_cast
      rfl
    by_cases hp : p ∈ A ×ˢ Ioo (-Real.pi) Real.pi
    · have hp0 : 0 < p.1 := hA hp.1
      have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp0]
      rw [indicator_of_mem hp, indicator_of_mem (⟨hp0, hp.2⟩ : p ∈ Ioi (0 : ℝ) ×ˢ _),
        indicator_of_mem (by rw [mem_ofPred_eq, hn]; exact hp.1), hn, e1, smul_eq_mul,
        mul_left_comm, mul_comm, ← ENNReal.ofReal_mul hp0.le]
      congr 2
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (m + 1) - 1 = (2 * (m + 1) - 2) + 1 by omega, pow_succ]
      ring
    · rw [indicator_of_notMem hp]
      by_cases hp1 : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · rw [indicator_of_mem hp1, indicator_of_notMem, smul_zero]
        rw [mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hp1.1]
        exact fun h => hp ⟨h, hp1.2⟩
      · rw [indicator_of_notMem hp1]
  rw [key, setLIntegral_prod _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun s => ?_
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), lintegral_const_mul _ (by fun_prop)]
  congr 2
  ring

private theorem change_pow (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) (F : ℂ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ w, F w * ENNReal.ofReal (‖deriv (fun w => (√r : ℂ) * w ^ k) w‖ ^ 2) =
      ENNReal.ofReal (k / 2) * ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        F (((q.1 / r) ^ ((1 : ℝ) / (2 * k)) : ℝ) * Complex.exp (q.2 * Complex.I)) := by
  have himg : (fun s : ℝ => r * s ^ (2 * k)) '' Ioi 0 = Ioi 0 := by
    ext ρ
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : 0 < s := hs
      exact mem_Ioi.2 (by positivity)
    · intro hρ
      have : 0 < ρ := hρ
      refine ⟨(ρ / r) ^ ((((2 * k : ℕ) : ℝ))⁻¹), mem_Ioi.2 (by positivity), ?_⟩
      simp only
      rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)]
      field_simp
  rw [b2a_polar k hk r hr (Ioi 0) (Ioi 0) subset_rfl measurableSet_Ioi himg F hF]
  have hae : ({z : ℂ | ‖z‖ ∈ Ioi (0 : ℝ)} : Set ℂ) =ᵐ[volume] univ := by
    rw [ae_eq_univ]
    refine measure_mono_null (t := {0}) (fun z hz => ?_) (by simp)
    simpa using hz
  rw [setLIntegral_congr hae, setLIntegral_univ]
  refine lintegral_congr fun w => ?_
  congr 2
  rw [((hasDerivAt_pow k w).const_mul (√r : ℂ)).deriv]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, mul_pow, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr.le, ← pow_mul,
    show (k - 1) * 2 = 2 * k - 2 by omega]
  ring

private theorem change_Phi (k : ℕ) (hk : 1 ≤ k) (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w in Phi '' Metric.ball 0 1, F w * ENNReal.ofReal (‖deriv (fun w => hinv w ^ k) w‖ ^ 2) =
      ENNReal.ofReal (k / 2) * ∫⁻ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        F (Phi ((q.1 ^ ((1 : ℝ) / (2 * k)) : ℝ) * Complex.exp (q.2 * Complex.I))) := by
  classical
  set P : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).piecewise Phi (fun _ => 0) with hP
  have hPm : Measurable P :=
    (continuousOn_Phi.mono Metric.ball_subset_closedBall).measurable_piecewise
      continuousOn_const Metric.isOpen_ball.measurableSet
  have hPe : ∀ z : ℂ, ‖z‖ < 1 → P z = Phi z := fun z hz =>
    piecewise_eq_of_mem _ _ _ (by simpa using hz)
  have himg : (fun s : ℝ => 1 * s ^ (2 * k)) '' Ioo 0 1 = Ioo 0 1 := by
    ext ρ
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h0 : 0 < s := hs.1
      simp only [one_mul]
      exact ⟨by positivity, pow_lt_one₀ h0.le hs.2 (by omega)⟩
    · intro hρ
      have h0 : 0 < ρ := hρ.1
      refine ⟨ρ ^ ((((2 * k : ℕ) : ℝ))⁻¹),
        ⟨by positivity, Real.rpow_lt_one h0.le hρ.2 (by positivity)⟩, ?_⟩
      simp only [one_mul]
      rw [Real.rpow_inv_natCast_pow h0.le (by omega)]
  have hpol := b2a_polar k hk 1 one_pos (Ioo 0 1) (Ioo 0 1) (fun x hx => hx.1) measurableSet_Ioo
    himg (fun z => F (P z)) (hF.comp hPm)
  have e1 : ∫⁻ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        F (Phi ((q.1 ^ ((1 : ℝ) / (2 * k)) : ℝ) * Complex.exp (q.2 * Complex.I))) =
      ∫⁻ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        F (P (((q.1 / 1) ^ ((1 : ℝ) / (2 * k)) : ℝ) * Complex.exp (q.2 * Complex.I))) := by
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq => ?_
    have h0 : 0 < q.1 := hq.1.1
    have hn : ‖((q.1 ^ ((1 : ℝ) / (2 * k)) : ℝ) : ℂ) * Complex.exp (q.2 * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_lt_one h0.le hq.1.2 (by positivity)
    simp only [div_one]
    rw [hPe _ hn]
  rw [e1, hpol]
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasFDerivWithinAt Phi
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv Phi z)).restrictScalars ℝ)
      (Metric.ball 0 1) z := fun z hz =>
    ((differentiableOn_Phi.differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume Metric.isOpen_ball.measurableSet hd
    (injOn_Phi.mono Metric.ball_subset_closedBall)]
  have hsub : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 → ‖z‖ ∈ Ioo (0 : ℝ) 1 := fun z hz h0 =>
    ⟨norm_pos_iff.2 h0, by simpa using hz⟩
  have hae : (Metric.ball (0 : ℂ) 1) =ᵐ[volume] {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) 1} := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine (measure_mono_null (t := {0}) (fun z hz => ?_) (by simp))
      by_contra h0
      exact hz.2 (hsub z hz.1 h0)
    · refine measure_mono_null (t := ∅) (fun z hz => hz.2 ?_) (by simp)
      have : ‖z‖ < 1 := hz.1.2
      simpa using this
  rw [setLIntegral_congr hae]
  refine setLIntegral_congr_fun (measurable_norm measurableSet_Ioo) fun z hz => ?_
  have hz1 : ‖z‖ < 1 := hz.2
  have hne : ‖deriv Phi z‖ ≠ 0 := norm_ne_zero_iff.2 (deriv_Phi_ne hz1)
  rw [b2a_det, hPe z hz1, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [((b2a_hasDeriv hz1).fun_pow k).deriv, b2a_hinv_left hz1.le, norm_mul, norm_mul, norm_pow,
    Complex.norm_natCast, norm_inv, mul_pow, mul_pow, ← pow_mul,
    show (k - 1) * 2 = 2 * k - 2 by omega]
  field_simp

private theorem b2a_cons {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)] {n : ℕ}
    (S : Set α) (hS : MeasurableSet S) (F : (Fin (n + 1) → α) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w in {w : Fin (n + 1) → α | ∀ i, w i ∈ S}, F w =
      ∫⁻ a in S, ∫⁻ w in {w : Fin n → α | ∀ i, w i ∈ S}, F (Fin.cons a w) := by
  have hm : ∀ m : ℕ, MeasurableSet {w : Fin m → α | ∀ i, w i ∈ S} := fun m => by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hS
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm
  rw [← lintegral_indicator (hm (n + 1)),
    ← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have h2 : ∀ q : α × (Fin n → α), {w : Fin (n + 1) → α | ∀ i, w i ∈ S}.indicator F
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm q) =
      (S ×ˢ {w : Fin n → α | ∀ i, w i ∈ S}).indicator (fun q => F (Fin.cons q.1 q.2)) q := by
    rintro ⟨a, w⟩
    have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm (a, w) =
        Fin.cons a w := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rw [e]
    by_cases h : a ∈ S ∧ ∀ i, w i ∈ S
    · rw [indicator_of_mem, indicator_of_mem]
      · exact h
      · exact fun i => Fin.cases h.1 h.2 i
    · rw [indicator_of_notMem, indicator_of_notMem]
      · exact h
      · exact fun h' => h ⟨h' 0, fun i => h' i.succ⟩
  have hc : Measurable fun q : α × (Fin n → α) => F (Fin.cons q.1 q.2) := by
    refine hF.comp (measurable_pi_iff.2 fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using measurable_fst
    · simp only [Fin.cons_succ]
      fun_prop
  rw [lintegral_congr h2, lintegral_indicator (hS.prod (hm n)), Measure.volume_eq_prod,
    setLIntegral_prod _ hc.aemeasurable]

private theorem b2a_prod (n : ℕ) (U : Set ℂ) (hU : MeasurableSet U) (D : ℂ → ℝ≥0∞)
    (hD : Measurable D)
    (R : Set (ℝ × ℝ)) (hR : MeasurableSet R) (P : ℝ × ℝ → ℂ) (hP : Measurable P) (c : ℝ≥0∞)
    (h1 : ∀ F : ℂ → ℝ≥0∞, Measurable F → ∫⁻ w in U, F w * D w = c * ∫⁻ q in R, F (P q))
    (F : (Fin n → ℂ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w in {w : Fin n → ℂ | ∀ i, w i ∈ U}, F w * ∏ i, D (w i) =
      c ^ n * ∫⁻ q in {q : Fin n → ℝ × ℝ | ∀ i, q i ∈ R}, F (fun i => P (q i)) := by
  induction n with
  | zero =>
    simp only [IsEmpty.forall_iff, ofPred_true, setLIntegral_univ, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, pow_zero, one_mul]
    rw [volume_pi, Measure.pi_of_empty _ 0, volume_pi, Measure.pi_of_empty _ 0,
      lintegral_dirac, lintegral_dirac]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    have hc2 : Measurable fun q : ℂ × (Fin n → ℝ × ℝ) =>
        F (Fin.cons q.1 fun i => P (q.2 i)) := by
      refine hF.comp (measurable_pi_iff.2 fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]
        fun_prop
    have hcons : ∀ a : ℂ, Measurable fun w : Fin n → ℂ =>
        F (Fin.cons (α := fun _ => ℂ) a w) := by
      intro a
      refine hF.comp (measurable_pi_iff.2 fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using measurable_pi_apply j
    have hm : Measurable fun a : ℂ => ∫⁻ q in {q : Fin n → ℝ × ℝ | ∀ i, q i ∈ R},
        F (Fin.cons (α := fun _ => ℂ) a fun i => P (q i)) := hc2.lintegral_prod_right'
    rw [b2a_cons U hU _ (by fun_prop), b2a_cons R hR _ (by fun_prop)]
    have e1 : ∀ a : ℂ, ∫⁻ w in {w : Fin n → ℂ | ∀ i, w i ∈ U},
        F (Fin.cons (α := fun _ => ℂ) a w) *
          ∏ i : Fin (n + 1), D ((Fin.cons a w : Fin (n + 1) → ℂ) i) =
        c ^ n * ((∫⁻ q in {q : Fin n → ℝ × ℝ | ∀ i, q i ∈ R},
          F (Fin.cons (α := fun _ => ℂ) a fun i => P (q i))) * D a) := by
      intro a
      have := ih (fun w => F (Fin.cons (α := fun _ => ℂ) a w)) (hcons a)
      rw [← mul_assoc, ← this, ← lintegral_mul_const _ (by fun_prop)]
      refine lintegral_congr fun w => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [lintegral_congr e1, lintegral_const_mul _ (by fun_prop), h1 _ hm, ← mul_assoc, ← pow_succ]
    congr 1
    refine lintegral_congr fun q => ?_
    refine lintegral_congr fun w => ?_
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem change_tuple {n : ℕ} (v : Fin n → Fin n → ℝ) (hdet : (Matrix.of v).det ≠ 0)
    (U : Set ℂ) (hU : MeasurableSet U) (D : ℂ → ℝ≥0∞) (hD : Measurable D) (R : Set (ℝ × ℝ))
    (hR : MeasurableSet R) (P : ℝ × ℝ → ℂ) (hP : Measurable P) (c : ℝ≥0∞) (_hc : c ≠ ⊤)
    (h1 : ∀ F : ℂ → ℝ≥0∞, Measurable F → ∫⁻ w in U, F w * D w = c * ∫⁻ q in R, F (P q))
    (F : (Fin n → ℂ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in {z : Fin n → ℂ | ∀ i, cpair (v i) z ∈ U}, F (fun i => cpair (v i) z) *
        (∏ i, D (cpair (v i) z)) * ENNReal.ofReal ((Matrix.of v).det ^ 2) =
      c ^ n * ∫⁻ q in {q : Fin n → ℝ × ℝ | ∀ i, q i ∈ R}, F (fun i => P (q i)) := by
  rw [← b2a_prod n U hU D hD R hR P hP c h1 F hF]
  set T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.toLin' ((Matrix.of v).map Complex.ofReal) with hT
  have hTa : ∀ z i, T z i = cpair (v i) z := fun z i => by
    simp [hT, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cpair]
  have hTe : ∀ z, (fun i => cpair (v i) z) = T z := fun z => funext fun i => (hTa z i).symm
  have hTd : LinearMap.det (T.restrictScalars ℝ) = (Matrix.of v).det ^ 2 := by
    rw [LinearMap.det_restrictScalars, hT, LinearMap.det_toLin', Algebra.norm_complex_apply]
    have : ((Matrix.of v).map Complex.ofReal).det = (((Matrix.of v).det : ℝ) : ℂ) :=
      (RingHom.map_det Complex.ofRealHom (Matrix.of v)).symm
    rw [this, Complex.normSq_ofReal, sq]
  have hne : LinearMap.det (T.restrictScalars ℝ) ≠ 0 := by
    rw [hTd]
    exact pow_ne_zero 2 hdet
  have hTm : Measurable (T.restrictScalars ℝ) :=
    (LinearMap.continuous_of_finiteDimensional (T.restrictScalars ℝ)).measurable
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Fin n → ℂ)) hne
  have hSm : MeasurableSet {w : Fin n → ℂ | ∀ i, w i ∈ U} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hU
  have hset : {z : Fin n → ℂ | ∀ i, cpair (v i) z ∈ U} =
      (T.restrictScalars ℝ) ⁻¹' {w : Fin n → ℂ | ∀ i, w i ∈ U} := by
    ext z
    simp [hTa]
  have hGm : Measurable fun w : Fin n → ℂ => F w * ∏ i, D (w i) := by fun_prop
  have hpre : ∫⁻ z in {z : Fin n → ℂ | ∀ i, cpair (v i) z ∈ U}, F (fun i => cpair (v i) z) *
      (∏ i, D (cpair (v i) z)) = ENNReal.ofReal |((Matrix.of v).det ^ 2)⁻¹| *
      ∫⁻ w in {w : Fin n → ℂ | ∀ i, w i ∈ U}, F w * ∏ i, D (w i) := by
    rw [← hTd, ← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul, ← hmap,
      setLIntegral_map hSm hGm hTm, hset]
    refine lintegral_congr fun z => ?_
    simp only [hTe, LinearMap.coe_restrictScalars, hTa]
  rw [lintegral_mul_const', hpre]
  · rw [mul_right_comm, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (pow_ne_zero 2 hdet), ENNReal.ofReal_one, one_mul]
  · exact ENNReal.ofReal_ne_top

end

end

section

/-! ### The torus bound -/

section

open MeasureTheory Set Filter
open scoped ENNReal Topology

private noncomputable def b2b_vv {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) : ι ⊕ Fin n → Fin n → ℝ :=
  Sum.elim v fun a => Pi.single a 1

private noncomputable def b2b_H {n : ℕ} {ι : Type*} (k q : ℕ) (r : ℝ) : ι ⊕ Fin n → ℂ → ℂ :=
  Sum.elim (fun _ w => hinv w ^ k) fun _ w => (√r : ℂ) * w ^ q

private def b2b_O {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ j, cpair (v j) z ∈ Phi '' Metric.ball 0 1}

private noncomputable def b2b_psi {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k : ℕ)
    (z : Fin n → ℂ) : ℝ := ∑ j, ‖hinv (cpair (v j) z) ^ k‖ ^ 2

private noncomputable def b2b_phi {n : ℕ} (r : ℝ) (q : ℕ) (z : Fin n → ℂ) : ℝ := r * ∑ a, ‖z a ^ q‖
    ^ 2

private noncomputable def b2b_M {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k q : ℕ)
    (r : ℝ)
    (z : Fin n → ℂ) : ℝ :=
  ∑ f : Fin n → ι ⊕ Fin n,
    (∏ i, ‖deriv (b2b_H k q r (f i)) (cpair (b2b_vv v (f i)) z)‖ ^ 2) *
      (Matrix.of fun i a => b2b_vv v (f i) a).det ^ 2

private theorem b2b_cpair_single {n : ℕ} (a : Fin n) (z : Fin n → ℂ) :
    cpair (Pi.single a 1) z = z a := by
  classical
  rw [cpair, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

private theorem b2b_continuous_cpair {n : ℕ} (v : Fin n → ℝ) : Continuous (cpair v) := by
  unfold cpair
  fun_prop

private theorem b2b_isOpen_O {n : ℕ} {ι : Type*} [Finite ι] (v : ι → Fin n → ℝ) : IsOpen (b2b_O v)
    := by
  have : b2b_O v = ⋂ j, cpair (v j) ⁻¹' (Phi '' Metric.ball 0 1) := by
    ext z; simp [b2b_O]
  rw [this]
  exact isOpen_iInter_of_finite fun j => hinv_facts.1.preimage (b2b_continuous_cpair _)

private theorem b2b_sum_H {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k q : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (z : Fin n → ℂ) :
    ∑ j, ‖b2b_H k q r j (cpair (b2b_vv v j) z)‖ ^ 2 = b2b_psi v k z + b2b_phi r q z := by
  rw [Fintype.sum_sum_type, b2b_psi, b2b_phi, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [b2b_H, b2b_vv, Sum.elim_inr, b2b_cpair_single, norm_mul, mul_pow]
  congr 1
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]

private theorem b2b_O_eq {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) :
    b2b_O v = {z | ∀ j, cpair (b2b_vv v j) z ∈
      (Sum.elim (fun _ => Phi '' Metric.ball 0 1) fun _ => univ : ι ⊕ Fin n → Set ℂ) j} := by
  ext z
  simp [b2b_O, b2b_vv, Sum.forall]

private theorem b2b_isOpen_U {n : ℕ} {ι : Type*} (j : ι ⊕ Fin n) :
    IsOpen ((Sum.elim (fun _ => Phi '' Metric.ball 0 1) fun _ => univ : ι ⊕ Fin n → Set ℂ) j) := by
  rcases j with j | j
  · exact hinv_facts.1
  · exact isOpen_univ

private theorem b2b_diff_H {n : ℕ} {ι : Type*} (k q : ℕ) (r : ℝ) (j : ι ⊕ Fin n) :
    DifferentiableOn ℂ (b2b_H k q r j)
      ((Sum.elim (fun _ => Phi '' Metric.ball 0 1) fun _ => univ : ι ⊕ Fin n → Set ℂ) j) := by
  rcases j with j | j
  · exact hinv_facts.2.1.pow k
  · simp only [b2b_H, Sum.elim_inr]
    fun_prop

private theorem b2b_inj {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) (z : Fin n → ℂ) (hz : ∀ j, cpair (v j) z = 0) :
    z = 0 := by
  have key : ∀ x : Fin n → ℝ, cpair x z = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℝ (range v) := hv ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz j
    | zero => simp [cpair]
    | add x y _ _ h1 h2 =>
      have : cpair (x + y) z = cpair x z + cpair y z := by
        simp [cpair, add_mul, Finset.sum_add_distrib]
      rw [this, h1, h2, add_zero]
    | smul c x _ h1 =>
      have : cpair (c • x) z = c * cpair x z := by
        simp [cpair, Finset.mul_sum, mul_assoc]
      rw [this, h1, mul_zero]
  funext a
  simpa [b2b_cpair_single] using key (Pi.single a 1)

private noncomputable def b2b_L {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) :
    (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun z j := cpair (v j) z
  map_add' x y := by ext j; simp [cpair, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [cpair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

private theorem b2b_compact_pre {n : ℕ} {ι : Type*} [Finite ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {C : Set ℂ} (hC : IsCompact C) :
    IsCompact {z | ∀ j, cpair (v j) z ∈ C} := by
  have hinj : Function.Injective (b2b_L v) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact b2b_inj v hv z fun j => congrFun hz j
  have hemb : Topology.IsClosedEmbedding (b2b_L v) :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have := hemb.isCompact_preimage (isCompact_univ_pi fun _ : ι => hC)
  convert this using 1
  ext z
  simp [b2b_L]

private theorem b2b_compact_psi {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s < 1) :
    IsCompact {z | z ∈ b2b_O v ∧ b2b_psi v k z ≤ s} := by
  obtain ⟨ρ, hρ0, hρ1, hsρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ s ≤ (ρ ^ k) ^ 2 := by
    have hm0 : 0 ≤ max s 0 := le_max_right _ _
    have hm1 : max s 0 < 1 := max_lt hs one_pos
    have h2k : (0 : ℝ) < 2 * k := by positivity
    refine ⟨(max s 0) ^ ((1 : ℝ) / (2 * k)), Real.rpow_nonneg hm0 _,
      Real.rpow_lt_one hm0 hm1 (by positivity), ?_⟩
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hm0]
    have : (1 : ℝ) / (2 * k) * ((k * 2 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp
    rw [this, Real.rpow_one]
    exact le_max_left _ _
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball hρ1
  have hC : IsCompact (Phi '' Metric.closedBall 0 ρ) :=
    (isCompact_closedBall 0 ρ).image_of_continuousOn
      (continuousOn_Phi.mono (hsub.trans Metric.ball_subset_closedBall))
  have hQ := b2b_compact_pre v hv hC
  have hQO : {z | ∀ j, cpair (v j) z ∈ Phi '' Metric.closedBall 0 ρ} ⊆ b2b_O v :=
    fun z hz j => image_mono hsub (hz j)
  have hcont : ContinuousOn (b2b_psi v k)
      {z | ∀ j, cpair (v j) z ∈ Phi '' Metric.closedBall 0 ρ} := by
    unfold b2b_psi
    refine continuousOn_finsetSum _ fun j _ => ((ContinuousOn.pow ?_ k).norm).pow 2
    exact hinv_facts.2.1.continuousOn.comp (b2b_continuous_cpair _).continuousOn
      fun z hz => hQO hz j
  have := hcont.preimage_isClosed_of_isClosed hQ.isClosed (isClosed_Iic (a := s))
  have h2 := hQ.inter_right (t := {z | z ∈ b2b_O v ∧ b2b_psi v k z ≤ s})
  convert hQ.of_isClosed_subset this inter_subset_left using 1
  ext z
  refine ⟨fun hz => ⟨fun j => ?_, hz.2⟩, fun hz => ⟨hQO hz.1, hz.2⟩⟩
  obtain ⟨ζ, hζ, hζe⟩ := hz.1 j
  refine ⟨ζ, ?_, hζe⟩
  have h1 : ‖hinv (cpair (v j) z) ^ k‖ ^ 2 ≤ s :=
    (Finset.single_le_sum (f := fun j => ‖hinv (cpair (v j) z) ^ k‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans hz.2
  rw [← hζe, hinv_facts.2.2.2 ζ (by simpa using (Metric.ball_subset_closedBall hζ)),
    norm_pow] at h1
  have h3 : ‖ζ‖ ^ k ≤ ρ ^ k := by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact h1.trans hsρ
  have h4 := le_of_pow_le_pow_left₀ (by lia) hρ0 h3
  simpa using h4

private theorem b2b_cont_phi {n : ℕ} (r : ℝ) (q : ℕ) : Continuous (b2b_phi (n := n) r q) := by
  unfold b2b_phi; fun_prop

private theorem b2b_contOn_psi {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k : ℕ) :
    ContinuousOn (b2b_psi v k) (b2b_O v) := by
  unfold b2b_psi
  refine continuousOn_finsetSum _ fun j _ => ((ContinuousOn.pow ?_ k).norm).pow 2
  exact hinv_facts.2.1.continuousOn.comp (b2b_continuous_cpair _).continuousOn fun z hz => hz j

private theorem b2b_contOn_M {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k q : ℕ) (r : ℝ) :
    ContinuousOn (b2b_M v k q r) (b2b_O v) := by
  unfold b2b_M
  refine continuousOn_finsetSum _ fun f _ => ContinuousOn.mul ?_ continuousOn_const
  have key : ∀ i, ContinuousOn (fun z => deriv (b2b_H k q r (f i)) (cpair (b2b_vv v (f i)) z))
      (b2b_O v) := by
    intro i
    have h1 := ((b2b_diff_H (n := n) (ι := ι) k q r (f i)).deriv (b2b_isOpen_U (f i))).continuousOn
    refine ContinuousOn.comp (t := (Sum.elim (fun _ => Phi '' Metric.ball 0 1) fun _ => univ :
      ι ⊕ Fin n → Set ℂ) (f i)) h1 (b2b_continuous_cpair _).continuousOn fun z hz => ?_
    rw [b2b_O_eq] at hz
    exact hz _
  have key2 : ∀ i, ContinuousOn
      (fun z => ‖deriv (b2b_H k q r (f i)) (cpair (b2b_vv v (f i)) z)‖ ^ 2) (b2b_O v) :=
    fun i => ((key i).norm).pow 2
  exact continuousOn_finsetProd Finset.univ fun i _ => key2 i

private theorem b2b_compact_psir {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {k q : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    {s : ℝ} (hs : s < 1) :
    IsCompact {z | z ∈ b2b_O v ∧ b2b_psi v k z + b2b_phi r q z ≤ s} := by
  have h1 := b2b_compact_psi v hv hk hs
  have hsub : {z | z ∈ b2b_O v ∧ b2b_psi v k z ≤ s} ⊆ b2b_O v := fun z hz => hz.1
  have hcont : ContinuousOn (fun z => b2b_psi v k z + b2b_phi r q z)
      {z | z ∈ b2b_O v ∧ b2b_psi v k z ≤ s} :=
    ((b2b_contOn_psi v k).mono hsub).add
      (b2b_cont_phi r q).continuousOn
  have h2 := hcont.preimage_isClosed_of_isClosed h1.isClosed (isClosed_Iic (a := s))
  convert h1.of_isClosed_subset h2 inter_subset_left using 1
  ext z
  have h0 : 0 ≤ b2b_phi r q z := by unfold b2b_phi; positivity
  refine ⟨fun hz => ⟨⟨hz.1, by linarith [hz.2]⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩

private theorem b2b_integrable {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {k q q' : ℕ} (hk : 1 ≤ k) {r r' : ℝ} (hr : 0 ≤ r)
    {s : ℝ} (hs : s < 1) :
    IntegrableOn (fun z => max 0 (s - (b2b_psi v k z + b2b_phi r q z)) ^ 2 * b2b_M v k q' r' z)
      (b2b_O v) := by
  have hc := b2b_compact_psir (q := q) v hv hk hr hs
  have hcont : ContinuousOn
      (fun z => max 0 (s - (b2b_psi v k z + b2b_phi r q z)) ^ 2 * b2b_M v k q' r' z)
      (b2b_O v) := by
    have h1 : ContinuousOn (fun z => s - (b2b_psi v k z + b2b_phi r q z)) (b2b_O v) :=
      continuousOn_const.sub ((b2b_contOn_psi v k).add (b2b_cont_phi r q).continuousOn)
    have h2 : ContinuousOn (fun z => max 0 (s - (b2b_psi v k z + b2b_phi r q z))) (b2b_O v) :=
      (continuous_const.max continuous_id).comp_continuousOn h1
    exact (h2.pow 2).mul (b2b_contOn_M v k q' r')
  have hsub : {z | z ∈ b2b_O v ∧ b2b_psi v k z + b2b_phi r q z ≤ s} ⊆ b2b_O v :=
    fun z hz => hz.1
  have hi := (hcont.mono hsub).integrableOn_compact (μ := volume) hc
  refine hi.of_forall_sdiff_eq_zero (b2b_isOpen_O v).measurableSet fun z hz => ?_
  have : s < b2b_psi v k z + b2b_phi r q z := by
    by_contra h
    exact hz.2 ⟨hz.1, not_lt.mp h⟩
  rw [max_eq_left (by linarith)]
  simp

private theorem b2b_M_nonneg {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k q : ℕ) (r : ℝ)
    (z : Fin n → ℂ) : 0 ≤ b2b_M v k q r z := by unfold b2b_M; positivity

private noncomputable def b2b_I {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k q : ℕ)
    (r s : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ z in b2b_O v,
    ENNReal.ofReal (max 0 (s - (b2b_psi v k z + b2b_phi r q z)) ^ 2 * b2b_M v k q r z)

private theorem b2b_mono {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {k q : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    ENNReal.ofReal ((t / s) ^ (n + 2)) * b2b_I v k q r s ≤ b2b_I v k q r t := by
  have h := mass_mono (b2b_vv v) _ (b2b_H k q r) (b2b_isOpen_U (n := n) (ι := ι))
    (b2b_diff_H (n := n) (ι := ι) k q r) (b2b_O v) (b2b_O_eq v) 1
    (by
      intro s hs
      simp only [b2b_sum_H v k q hr]
      exact b2b_compact_psir v hv hk hr hs) hs hst ht
  simp only [b2b_sum_H v k q hr] at h
  unfold b2b_I
  have hts : 0 ≤ (t / s) ^ (n + 2) := by have := hs.trans_le hst; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (b2b_integrable v hv hk hr (hst.trans_lt ht))
      (ae_of_all _ fun z => mul_nonneg (by positivity) (b2b_M_nonneg _ _ _ _ _)),
    ← ofReal_integral_eq_lintegral_ofReal (b2b_integrable v hv hk hr ht)
      (ae_of_all _ fun z => mul_nonneg (by positivity) (b2b_M_nonneg _ _ _ _ _)),
    ← ENNReal.ofReal_mul hts]
  exact ENNReal.ofReal_le_ofReal h

/-- parameter region for one index -/
private def b2b_R (S : Set ℝ) (n : ℕ) : Set (Fin n → ℝ × ℝ) :=
  {q | ∀ i, q i ∈ S ×ˢ Ioo (-Real.pi) Real.pi}

private noncomputable def b2b_J (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ρ in {ρ : Fin n → ℝ | ∀ i, 0 < ρ i}, ENNReal.ofReal (max 0 (1 - ∑ i, ρ i) ^ 2)

private theorem b2b_meas_pi {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {ρ : Fin n → ℝ | ∀ i, ρ i ∈ S} := by
  have : {ρ : Fin n → ℝ | ∀ i, ρ i ∈ S} = univ.pi fun _ => S := by ext; simp
  rw [this]
  exact MeasurableSet.univ_pi fun _ => hS

private theorem b2b_fubini {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S) (g h : (Fin n → ℝ) → ℝ≥0∞)
    (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ q in b2b_R S n, g (fun i => (q i).1) * h (fun i => (q i).2) =
      (∫⁻ ρ in {ρ : Fin n → ℝ | ∀ i, ρ i ∈ S}, g ρ) *
        ∫⁻ θ in {θ : Fin n → ℝ | ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi}, h θ := by
  have hmp := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hA := b2b_meas_pi (n := n) hS
  have hB := b2b_meas_pi (n := n) (measurableSet_Ioo (a := -Real.pi) (b := Real.pi))
  have hR : b2b_R S n = MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n) ⁻¹'
      ({ρ : Fin n → ℝ | ∀ i, ρ i ∈ S} ×ˢ {θ | ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi}) := by
    ext q
    simp only [b2b_R, mem_ofPred_eq, mem_prod, mem_preimage]
    exact forall_and
  rw [hR]
  have := hmp.setLIntegral_comp_preimage (hA.prod hB)
    (f := fun x : (Fin n → ℝ) × (Fin n → ℝ) => g x.1 * h x.2) (by fun_prop)
  refine this.trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul]
  · exact hg.aemeasurable
  · exact hh.aemeasurable

private theorem b2b_vol_box (n : ℕ) :
    volume {θ : Fin n → ℝ | ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi} =
      ENNReal.ofReal (2 * Real.pi) ^ n := by
  have : {θ : Fin n → ℝ | ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi} =
      univ.pi fun _ => Ioo (-Real.pi) Real.pi := by ext; simp
  rw [this, volume_pi_pi]
  simp [two_mul]

private theorem b2b_scale {n : ℕ} {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ∫⁻ ρ in {ρ : Fin n → ℝ | ∀ i, 0 < ρ i}, ENNReal.ofReal (max 0 (s - c * ∑ i, ρ i) ^ 2) =
      ENNReal.ofReal ((s / c) ^ n * s ^ 2) * b2b_J n := by
  have hr : c / s ≠ 0 := by positivity
  have hcs : 0 < c / s := by positivity
  set A : Set (Fin n → ℝ) := {ρ | ∀ i, 0 < ρ i}
  have hA : MeasurableSet A := b2b_meas_pi (S := Ioi 0) measurableSet_Ioi
  have hmap := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hr
  have hpre : (fun ρ : Fin n → ℝ => (c / s) • ρ) ⁻¹' A = A := by
    ext ρ
    simp only [A, mem_preimage, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    exact forall_congr' fun i => mul_pos_iff_of_pos_left hcs
  have h1 : ∫⁻ ρ in A, ENNReal.ofReal (max 0 (1 - ∑ i, ρ i) ^ 2)
      ∂(Measure.map (fun ρ : Fin n → ℝ => (c / s) • ρ) volume) =
      ∫⁻ ρ in A, ENNReal.ofReal (max 0 (1 - ∑ i, ((c / s) • ρ) i) ^ 2) := by
    rw [setLIntegral_map hA (by fun_prop) (by fun_prop), hpre]
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure] at h1
  have h2 : ∀ ρ : Fin n → ℝ, ENNReal.ofReal (max 0 (s - c * ∑ i, ρ i) ^ 2) =
      ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (max 0 (1 - ∑ i, ((c / s) • ρ) i) ^ 2) := by
    intro ρ
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← mul_pow, mul_max_of_nonneg _ _ hs.le]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 2
    · simp
    · field_simp
  simp only [h2]
  rw [lintegral_const_mul _ (by fun_prop), ← h1, b2b_J, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Module.finrank_fin_fun, abs_of_pos (by positivity), ← inv_pow, inv_div]
  ring

private theorem b2b_J_ne_top (n : ℕ) : b2b_J n ≠ ⊤ := by
  have hbox : MeasurableSet {ρ : Fin n → ℝ | ∀ i, ρ i ∈ Ioo (0 : ℝ) 1} :=
    b2b_meas_pi measurableSet_Ioo
  have hA : MeasurableSet {ρ : Fin n → ℝ | ∀ i, 0 < ρ i} :=
    b2b_meas_pi (S := Ioi 0) measurableSet_Ioi
  have h : b2b_J n ≤ ∫⁻ ρ, indicator {ρ : Fin n → ℝ | ∀ i, ρ i ∈ Ioo (0 : ℝ) 1} 1 ρ := by
    rw [b2b_J, ← lintegral_indicator hA]
    refine lintegral_mono fun ρ => ?_
    by_cases h1 : ρ ∈ {ρ : Fin n → ℝ | ∀ i, 0 < ρ i}
    · rw [indicator_of_mem h1]
      have h1' : ∀ i, 0 < ρ i := h1
      have h0 : 0 ≤ ∑ i, ρ i := Finset.sum_nonneg fun i _ => (h1' i).le
      by_cases h2 : ρ ∈ {ρ : Fin n → ℝ | ∀ i, ρ i ∈ Ioo (0 : ℝ) 1}
      · rw [indicator_of_mem h2]
        refine ENNReal.ofReal_le_one.mpr (pow_le_one₀ (le_max_left _ _) (max_le zero_le_one ?_))
        linarith
      · rw [indicator_of_notMem h2]
        have h3 : ∃ i, 1 ≤ ρ i := by
          by_contra hcon
          push Not at hcon
          exact h2 fun i => ⟨h1' i, hcon i⟩
        obtain ⟨i, hi⟩ := h3
        have := Finset.single_le_sum (fun i _ => (h1' i).le) (Finset.mem_univ i)
        rw [max_eq_left (by linarith)]
        simp
    · rw [indicator_of_notMem h1]; exact zero_le
  refine ne_top_of_le_ne_top ?_ h
  rw [lintegral_indicator_one hbox]
  have : {ρ : Fin n → ℝ | ∀ i, ρ i ∈ Ioo (0 : ℝ) 1} = univ.pi fun _ => Ioo (0 : ℝ) 1 := by
    ext; simp
  rw [this, volume_pi_pi]
  simp

private theorem b2b_J_ne_zero (n : ℕ) : b2b_J n ≠ 0 := by
  have hA : MeasurableSet {ρ : Fin n → ℝ | ∀ i, 0 < ρ i} :=
    b2b_meas_pi (S := Ioi 0) measurableSet_Ioi
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  rw [b2b_J, ← pos_iff_ne_zero, setLIntegral_pos_iff (by fun_prop)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := univ.pi fun _ => Ioo (0 : ℝ) (1 / (n + 1))) ?_)
  · rw [volume_pi_pi]
    simp only [Real.volume_Ioo, sub_zero, Finset.prod_const]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hn) _
  · intro ρ hρ
    have h1 : ∀ i, ρ i ∈ Ioo (0 : ℝ) (1 / (n + 1)) := by simpa using hρ
    refine ⟨?_, fun i => (h1 i).1⟩
    have h2 : ∑ i, ρ i < 1 := by
      calc ∑ i, ρ i ≤ ∑ _i : Fin n, (1 / (n + 1) : ℝ) :=
            Finset.sum_le_sum fun i _ => (h1 i).2.le
        _ = n / (n + 1) := by simp [div_eq_mul_inv]
        _ < 1 := by rw [div_lt_one (by positivity)]; linarith
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have : 0 < max 0 (1 - ∑ i, ρ i) := lt_max_of_lt_right (by linarith)
    positivity

private theorem b2b_hinv_zero : hinv 0 = 0 := by
  have := hinv_facts.2.2.2 0 (by simp)
  rwa [Phi_zero] at this

private theorem b2b_hinv_lin : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ w : ℂ, ‖w‖ < δ →
    w ∈ Phi '' Metric.ball 0 1 ∧ ‖hinv w‖ ≤ C * ‖w‖ := by
  have h0 : (0 : ℂ) ∈ Phi '' Metric.ball 0 1 := ⟨0, by simp, Phi_zero⟩
  have hU := hinv_facts.1.mem_nhds h0
  have hd := (hinv_facts.2.1.differentiableAt hU).hasDerivAt.isBigO_sub
  obtain ⟨C, hC, hb⟩ := hd.exists_pos
  have := hb.bound.and hU
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp this
  refine ⟨C, δ, hC, hδ, fun w hw => ?_⟩
  have := hball (y := w) (by simpa using hw)
  refine ⟨this.2, ?_⟩
  simpa [b2b_hinv_zero] using this.1

private theorem b2b_cpair_bound {n : ℕ} {ι : Type*} [Finite ι] (v : ι → Fin n → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ j z, ‖cpair (v j) z‖ ≤ L * ‖z‖ := by
  have := Fintype.ofFinite ι
  refine ⟨1 + ∑ j, ∑ a, |v j a|, by positivity, fun j z => ?_⟩
  have h1 : ‖cpair (v j) z‖ ≤ (∑ a, |v j a|) * ‖z‖ := by
    rw [cpair, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z a) (abs_nonneg _)
  have h2 : ∑ a, |v j a| ≤ ∑ j, ∑ a, |v j a| :=
    Finset.single_le_sum (f := fun j => ∑ a, |v j a|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))

private theorem b2b_norm_pow_le {n q : ℕ} (hq : 1 ≤ q) (z : Fin n → ℂ) :
    ‖z‖ ^ (2 * q) ≤ ∑ a, ‖z a ^ q‖ ^ 2 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have : ‖z‖ = 0 := by simp [Subsingleton.elim z 0]
    rw [this, zero_pow (by lia)]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => ‖z a‖)
      Finset.univ_nonempty
    have h1 : ‖z‖ ≤ ‖z a‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun b => ha b (Finset.mem_univ b)
    calc ‖z‖ ^ (2 * q) ≤ ‖z a‖ ^ (2 * q) := pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = ‖z a ^ q‖ ^ 2 := by rw [norm_pow, ← pow_mul, mul_comm]
      _ ≤ _ := Finset.single_le_sum (f := fun a => ‖z a ^ q‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ a)

private theorem b2b_small {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) {q : ℕ} (hq : 1 ≤ q)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s < s₀, ∀ z : Fin n → ℂ, b2b_phi r q z ≤ s →
      z ∈ b2b_O v ∧ b2b_psi v (q + 1) z ≤ ε * b2b_phi r q z := by
  obtain ⟨C, δ, hC, hδ, h1⟩ := b2b_hinv_lin
  obtain ⟨L, hL, h2⟩ := b2b_cpair_bound v
  set A : ℝ := (Fintype.card ι : ℝ) * (C * L) ^ (2 * (q + 1)) / r with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ L * η < δ ∧ A * η ^ 2 < ε := by
    have c1 : Tendsto (fun η : ℝ => L * η) (𝓝[>] 0) (𝓝 (L * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have c2 : Tendsto (fun η : ℝ => A * η ^ 2) (𝓝[>] 0) (𝓝 (A * 0 ^ 2)) :=
      ((continuous_const.mul (continuous_id.pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    have e1 := c1.eventually (gt_mem_nhds (by simpa using hδ))
    have e2 := c2.eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨η, h⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    exact ⟨η, h.2, h.1.1, h.1.2⟩
  refine ⟨r * η ^ (2 * q), by positivity, fun s hs z hz => ?_⟩
  have h3 := b2b_norm_pow_le hq z
  have h4 : ‖z‖ < η := by
    refine lt_of_pow_lt_pow_left₀ (2 * q) hη.le ?_
    have : r * ‖z‖ ^ (2 * q) < r * η ^ (2 * q) :=
      ((mul_le_mul_of_nonneg_left h3 hr.le).trans hz).trans_lt hs
    exact lt_of_mul_lt_mul_left this hr.le
  have h5 : ∀ j, ‖cpair (v j) z‖ < δ := fun j =>
    ((h2 j z).trans (mul_le_mul_of_nonneg_left h4.le hL.le)).trans_lt hη1
  refine ⟨fun j => (h1 _ (h5 j)).1, ?_⟩
  have h6 : ∀ j, ‖hinv (cpair (v j) z) ^ (q + 1)‖ ^ 2 ≤ (C * L * ‖z‖) ^ (2 * (q + 1)) := by
    intro j
    rw [norm_pow, ← pow_mul, mul_comm (q + 1) 2]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    calc _ ≤ C * ‖cpair (v j) z‖ := (h1 _ (h5 j)).2
      _ ≤ C * (L * ‖z‖) := mul_le_mul_of_nonneg_left (h2 j z) hC.le
      _ = _ := by ring
  have h7 : b2b_psi v (q + 1) z ≤ (Fintype.card ι : ℝ) * (C * L * ‖z‖) ^ (2 * (q + 1)) := by
    refine (Finset.sum_le_sum fun j _ => h6 j).trans ?_
    simp
  refine h7.trans ?_
  have h8 : (Fintype.card ι : ℝ) * (C * L * ‖z‖) ^ (2 * (q + 1)) =
      A * ‖z‖ ^ 2 * (r * ‖z‖ ^ (2 * q)) := by
    rw [hA]; field_simp; ring
  rw [h8]
  have h9 : A * ‖z‖ ^ 2 ≤ ε :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4.le 2) hA0).trans hη2.le
  exact mul_le_mul h9 (mul_le_mul_of_nonneg_left h3 hr.le) (by positivity) hε.le

private theorem b2b_det_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Matrix.of fun i a => (Pi.single (σ i) 1 : Fin n → ℝ) a).det ^ 2 = 1 := by
  have : (Matrix.of fun i a => (Pi.single (σ i) 1 : Fin n → ℝ) a) =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ id := by
    ext i a
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem b2b_M_lower {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k q : ℕ) (r : ℝ)
    (z : Fin n → ℂ) :
    (n.factorial : ℝ) * ∏ a, ‖deriv (fun w : ℂ => (√r : ℂ) * w ^ q) (z a)‖ ^ 2 ≤
      b2b_M v k q r z := by
  classical
  let e : Equiv.Perm (Fin n) ↪ (Fin n → ι ⊕ Fin n) :=
    ⟨fun σ i => Sum.inr (σ i), fun σ τ h => Equiv.ext fun i => Sum.inr_injective (congrFun h i)⟩
  unfold b2b_M
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map e)) fun _ _ _ => by positivity)
  rw [Finset.sum_map]
  have : ∀ σ : Equiv.Perm (Fin n),
      (∏ i, ‖deriv (b2b_H (ι := ι) k q r (e σ i)) (cpair (b2b_vv v (e σ i)) z)‖ ^ 2) *
      (Matrix.of fun i a => b2b_vv v (e σ i) a).det ^ 2 =
      ∏ a, ‖deriv (fun w : ℂ => (√r : ℂ) * w ^ q) (z a)‖ ^ 2 := by
    intro σ
    have h1 : (Matrix.of fun i a => b2b_vv v (e σ i) a).det ^ 2 = 1 := b2b_det_perm σ
    rw [h1, mul_one]
    refine Eq.trans ?_
      (Equiv.prod_comp σ fun a => ‖deriv (fun w : ℂ => (√r : ℂ) * w ^ q) (z a)‖ ^ 2)
    refine Finset.prod_congr rfl fun i _ => ?_
    change ‖deriv (fun w : ℂ => (√r : ℂ) * w ^ q) (cpair (Pi.single (σ i) 1) z)‖ ^ 2 = _
    rw [b2b_cpair_single]
  rw [Finset.sum_congr rfl fun σ _ => this σ]
  simp [Fintype.card_perm]

/-- explicit integral of the model function -/
private theorem b2b_model {n q : ℕ} (hq : 1 ≤ q) {r c s : ℝ} (hr : 0 < r) (hc : 0 < c) (hs : 0 < s)
    :
    ∫⁻ z : Fin n → ℂ, ENNReal.ofReal (max 0 (s - c * b2b_phi r q z) ^ 2) *
        ∏ a, ENNReal.ofReal (‖deriv (fun w : ℂ => (√r : ℂ) * w ^ q) (z a)‖ ^ 2) =
      ENNReal.ofReal (q / 2) ^ n * ENNReal.ofReal (2 * Real.pi) ^ n *
        (ENNReal.ofReal ((s / c) ^ n * s ^ 2) * b2b_J n) := by
  have hdet : (Matrix.of fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)).det ≠ 0 := by
    have : (Matrix.of fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) = 1 := by
      ext i a; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    simp [this]
  have hdet1 : (Matrix.of fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)).det ^ 2 = 1 :=
    b2b_det_perm 1
  have h := change_tuple (fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) hdet univ
    MeasurableSet.univ
    (fun w => ENNReal.ofReal (‖deriv (fun w : ℂ => (√r : ℂ) * w ^ q) w‖ ^ 2))
    (by have := measurable_deriv (fun w : ℂ => (√r : ℂ) * w ^ q); fun_prop)
    (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (measurableSet_Ioi.prod measurableSet_Ioo)
    (fun p => (((p.1 / r) ^ ((1 : ℝ) / (2 * q)) : ℝ) * Complex.exp (p.2 * Complex.I)))
    (by fun_prop) (ENNReal.ofReal (q / 2)) ENNReal.ofReal_ne_top
    (fun F hF => by rw [Measure.restrict_univ]; exact change_pow q hq r hr F hF)
    (fun z => ENNReal.ofReal (max 0 (s - c * b2b_phi r q z) ^ 2))
    (by have := (b2b_cont_phi (n := n) r q).measurable; fun_prop)
  simp only [b2b_cpair_single, mem_univ, implies_true, ofPred_true, Measure.restrict_univ,
    hdet1, ENNReal.ofReal_one, mul_one] at h
  rw [h, mul_assoc]
  congr 1
  have hset : {p : Fin n → ℝ × ℝ | ∀ i, p i ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi} =
      b2b_R (Ioi 0) n := rfl
  have hmeas : MeasurableSet (b2b_R (Ioi 0) n) := by
    have : b2b_R (Ioi 0) n = univ.pi fun _ => Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by
      ext; simp [b2b_R]
    rw [this]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi.prod measurableSet_Ioo
  rw [hset]
  have h2 : ∀ p ∈ b2b_R (Ioi 0) n,
      ENNReal.ofReal (max 0 (s - c * b2b_phi r q fun i =>
        ((((p i).1 / r) ^ ((1 : ℝ) / (2 * q)) : ℝ) * Complex.exp ((p i).2 * Complex.I))) ^ 2) =
      (fun ρ : Fin n → ℝ => ENNReal.ofReal (max 0 (s - c * ∑ i, ρ i) ^ 2)) (fun i => (p i).1) *
        (fun _ : Fin n → ℝ => 1) (fun i => (p i).2) := by
    intro p hp
    suffices h3 : (b2b_phi r q fun i => (((p i).1 / r) ^ ((1 : ℝ) / (2 * q)) : ℝ) *
        Complex.exp ((p i).2 * Complex.I)) = ∑ i, (p i).1 by
      rw [h3]; simp
    rw [b2b_phi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp1 : 0 < (p i).1 := (hp i).1
    have hx : 0 < (p i).1 / r := by positivity
    rw [mul_pow, norm_mul, norm_pow, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _), ← pow_mul,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have : (1 : ℝ) / (2 * q) * ((q * 2 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
    field_simp
  rw [setLIntegral_congr_fun hmeas h2]
  have h4 := b2b_fubini (n := n) (measurableSet_Ioi (a := (0 : ℝ)))
    (fun ρ : Fin n → ℝ => ENNReal.ofReal (max 0 (s - c * ∑ i, ρ i) ^ 2)) (fun _ => 1)
    (by fun_prop) (by fun_prop)
  refine h4.trans ?_
  rw [setLIntegral_one, b2b_vol_box, mul_comm]
  congr 1
  exact b2b_scale hc hs

private noncomputable def b2b_B (n q : ℕ) : ℝ≥0∞ :=
  (n.factorial : ℝ≥0∞) * (ENNReal.ofReal (q / 2) ^ n * ENNReal.ofReal (2 * Real.pi) ^ n * b2b_J n)

private theorem b2b_B_ne_top (n q : ℕ) : b2b_B n q ≠ ⊤ := by
  unfold b2b_B
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (b2b_J_ne_top n))

private theorem b2b_I_small {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) {q : ℕ} (hq : 1 ≤ q)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ →
      ENNReal.ofReal ((s / (1 + ε)) ^ n * s ^ 2) * b2b_B n q ≤ b2b_I v (q + 1) q r s := by
  obtain ⟨s₀, hs₀, h⟩ := b2b_small v hq hr hε
  refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
  have hc : 0 < 1 + ε := by linarith
  have hm := b2b_model (n := n) hq hr hc hs
  have h1 : ENNReal.ofReal ((s / (1 + ε)) ^ n * s ^ 2) * b2b_B n q =
      ∫⁻ z : Fin n → ℂ, (n.factorial : ℝ≥0∞) *
        (ENNReal.ofReal (max 0 (s - (1 + ε) * b2b_phi r q z) ^ 2) *
        ∏ a, ENNReal.ofReal (‖deriv (fun w : ℂ => (√r : ℂ) * w ^ q) (z a)‖ ^ 2)) := by
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), hm, b2b_B]
    ring
  rw [h1, b2b_I, ← lintegral_indicator (b2b_isOpen_O v).measurableSet]
  refine lintegral_mono fun z => ?_
  have hφ : 0 ≤ b2b_phi r q z := by unfold b2b_phi; positivity
  by_cases hz : b2b_phi r q z ≤ s
  · obtain ⟨hzO, hψ⟩ := h s hss z hz
    rw [indicator_of_mem hzO, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : max 0 (s - (1 + ε) * b2b_phi r q z) ≤
        max 0 (s - (b2b_psi v (q + 1) z + b2b_phi r q z)) := by
      refine max_le_max le_rfl ?_
      linarith
    calc _ = max 0 (s - (1 + ε) * b2b_phi r q z) ^ 2 * ((n.factorial : ℝ) *
          ∏ a, ‖deriv (fun w : ℂ => (√r : ℂ) * w ^ q) (z a)‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (le_max_left _ _) h2 2)
        (b2b_M_lower v (q + 1) q r z) (by positivity) (by positivity)
  · have : s - (1 + ε) * b2b_phi r q z ≤ 0 := by nlinarith
    rw [max_eq_left this]
    simp

private theorem b2b_I_lower {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {q : ℕ} (hq : 1 ≤ q)
    {r t : ℝ} (hr : 0 < r) (ht0 : 0 < t) (ht : t < 1) :
    ENNReal.ofReal (t ^ (n + 2)) * b2b_B n q ≤ b2b_I v (q + 1) q r t := by
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (t ^ (n + 2) / (1 + ε) ^ n) * b2b_B n q ≤ b2b_I v (q + 1) q r t := by
    intro ε hε
    obtain ⟨s₀, hs₀, h⟩ := b2b_I_small v hq hr hε
    set s := min (s₀ / 2) t with hsdef
    have hs : 0 < s := lt_min (by linarith) ht0
    have hss : s < s₀ := (min_le_left _ _).trans_lt (by linarith)
    refine le_trans ?_ (b2b_mono v hv (by lia) hr.le hs (min_le_right _ _) ht)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (h s hs hss) _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [div_pow, div_pow, pow_add t]
    field_simp
    ring
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (t ^ (n + 2) / (1 + ε) ^ n) * b2b_B n q)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (t ^ (n + 2)) * b2b_B n q)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr (b2b_B_ne_top n q))
    refine ENNReal.tendsto_ofReal ?_
    have hc : Continuous fun ε : ℝ => (1 + ε) ^ n := (continuous_const.add continuous_id).pow n
    have h2 := (tendsto_const_nhds (x := t ^ (n + 2)) (f := 𝓝 (0 : ℝ))).div (hc.tendsto 0)
      (by simp)
    simp only [add_zero, one_pow, div_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto h1 (eventually_nhdsWithin_of_forall key)

private noncomputable def b2b_T {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (k : ℕ)
    (f : Fin n → ι) (z : Fin n → ℂ) : ℝ :=
  (∏ i, ‖deriv (fun w => hinv w ^ k) (cpair (v (f i)) z)‖ ^ 2) *
      (Matrix.of fun i a => v (f i) a).det ^ 2

private theorem b2b_deriv_sq {n : ℕ} {ι : Type*} (k q : ℕ) {r : ℝ} (hr : 0 ≤ r) (a : Fin n) (w : ℂ)
    :
    ‖deriv (b2b_H (ι := ι) k q r (Sum.inr a)) w‖ ^ 2 =
      r * ‖deriv (b2b_H (ι := ι) k q 1 (Sum.inr a)) w‖ ^ 2 := by
  have h : ∀ r' : ℝ, 0 ≤ r' → ‖deriv (b2b_H (ι := ι) k q r' (Sum.inr a)) w‖ ^ 2 =
      r' * ‖deriv (fun w : ℂ => w ^ q) w‖ ^ 2 := by
    intro r' hr'
    have : b2b_H (ι := ι) k q r' (Sum.inr a) = fun w : ℂ => (√r' : ℂ) * w ^ q := rfl
    rw [this, deriv_const_mul_field, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hr']
  rw [h r hr, h 1 zero_le_one, one_mul]

private theorem b2b_M_upper {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k q : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (z : Fin n → ℂ) :
    b2b_M v k q r z ≤ ∑ f : Fin n → ι, b2b_T v k f z + r * b2b_M v k q 1 z := by
  classical
  let e : (Fin n → ι) ↪ (Fin n → ι ⊕ Fin n) :=
    ⟨fun g i => Sum.inl (g i), fun g g' h => funext fun i => Sum.inl_injective (congrFun h i)⟩
  let T : ℝ → (Fin n → ι ⊕ Fin n) → ℝ := fun r f =>
    (∏ i, ‖deriv (b2b_H k q r (f i)) (cpair (b2b_vv v (f i)) z)‖ ^ 2) *
      (Matrix.of fun i a => b2b_vv v (f i) a).det ^ 2
  have hT0 : ∀ r f, 0 ≤ T r f := fun r f => by positivity
  have h1 : ∀ f, T r f ≤ (if f ∈ Finset.univ.map e then T 1 f else 0) + r * T 1 f := by
    intro f
    split_ifs with hf
    · obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp hf
      have : T r (e g) = T 1 (e g) := rfl
      rw [this]
      nlinarith [hT0 1 (e g), mul_nonneg hr (hT0 1 (e g))]
    · rw [zero_add]
      obtain ⟨i₀, a₀, hi₀⟩ : ∃ i a, f i = Sum.inr a := by
        by_contra hcon
        push Not at hcon
        have : ∀ i, ∃ g, f i = Sum.inl g := fun i => by
          rcases hfi : f i with g | a
          · exact ⟨g, rfl⟩
          · exact absurd hfi (hcon i a)
        choose g hg using this
        exact hf (Finset.mem_map.mpr ⟨g, Finset.mem_univ _, (funext hg).symm⟩)
      have h2 : ∏ i, ‖deriv (b2b_H k q r (f i)) (cpair (b2b_vv v (f i)) z)‖ ^ 2 ≤
          r * ∏ i, ‖deriv (b2b_H k q 1 (f i)) (cpair (b2b_vv v (f i)) z)‖ ^ 2 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ (fun i =>
            ‖deriv (b2b_H k q 1 (f i)) (cpair (b2b_vv v (f i)) z)‖ ^ 2) (Finset.mem_univ i₀),
          ← mul_assoc]
        refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_)
          (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
        · rw [hi₀, b2b_deriv_sq k q hr]
        · rcases f i with g | a
          · exact le_rfl
          · rw [b2b_deriv_sq k q hr]
            exact mul_le_of_le_one_left (by positivity) hr1
      calc T r f ≤ (r * ∏ i, ‖deriv (b2b_H k q 1 (f i)) (cpair (b2b_vv v (f i)) z)‖ ^ 2) *
            (Matrix.of fun i a => b2b_vv v (f i) a).det ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = r * T 1 f := by simp only [T]; ring
  calc b2b_M v k q r z = ∑ f, T r f := rfl
    _ ≤ ∑ f, ((if f ∈ Finset.univ.map e then T 1 f else 0) + r * T 1 f) :=
      Finset.sum_le_sum fun f _ => h1 f
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_map]
      rfl

private noncomputable def b2b_I0 {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) (k : ℕ) : ℝ≥0∞
    :=
  ∫⁻ z in b2b_O v, ENNReal.ofReal (max 0 (1 - b2b_psi v k z) ^ 2 * ∑ f : Fin n → ι, b2b_T v k f z)

private theorem b2b_I_upper {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {k q : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r, 0 ≤ r → r ≤ 1 →
      b2b_I v k q r t ≤ b2b_I0 v k + ENNReal.ofReal r * C := by
  have hO := (b2b_isOpen_O v).measurableSet
  have hi := b2b_integrable (q := q) (q' := q) (r' := 1) v hv hk le_rfl ht
  refine ⟨∫⁻ z in b2b_O v, ENNReal.ofReal
    (max 0 (t - (b2b_psi v k z + b2b_phi 0 q z)) ^ 2 * b2b_M v k q 1 z), ?_, fun r hr hr1 => ?_⟩
  · exact hi.lintegral_lt_top.ne
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, b2b_I, b2b_I0,
      ← lintegral_add_right']
    · refine setLIntegral_mono' hO fun z _ => ?_
      have hT0 : 0 ≤ ∑ f : Fin n → ι, b2b_T v k f z := by unfold b2b_T; positivity
      have hφ : 0 ≤ b2b_phi r q z := by unfold b2b_phi; positivity
      have hφ0 : b2b_phi 0 q z = 0 := by simp [b2b_phi]
      have hM := b2b_M_nonneg v k q 1 z
      rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hφ0, add_zero]
      have e1 : max 0 (t - (b2b_psi v k z + b2b_phi r q z)) ^ 2 ≤ max 0 (t - b2b_psi v k z) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2
      have e2 : max 0 (t - b2b_psi v k z) ^ 2 ≤ max 0 (1 - b2b_psi v k z) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2
      calc _ ≤ max 0 (t - b2b_psi v k z) ^ 2 *
            (∑ f : Fin n → ι, b2b_T v k f z + r * b2b_M v k q 1 z) :=
            mul_le_mul e1 (b2b_M_upper v k q hr hr1 z) (b2b_M_nonneg _ _ _ _ _) (by positivity)
        _ = max 0 (t - b2b_psi v k z) ^ 2 * ∑ f : Fin n → ι, b2b_T v k f z +
            r * (max 0 (t - b2b_psi v k z) ^ 2 * b2b_M v k q 1 z) := by ring
        _ ≤ _ := by gcongr
    · exact (hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal).const_mul _

private theorem b2b_B_le {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {q : ℕ} (hq : 1 ≤ q) :
    b2b_B n q ≤ b2b_I0 v (q + 1) := by
  have h1 : ∀ t : ℝ, 0 < t → t < 1 →
      ENNReal.ofReal (t ^ (n + 2)) * b2b_B n q ≤ b2b_I0 v (q + 1) := by
    intro t ht0 ht
    obtain ⟨C, hC, h⟩ := b2b_I_upper (q := q) v hv (k := q + 1) (by lia) ht
    have h2 : Tendsto (fun r : ℝ => b2b_I0 v (q + 1) + ENNReal.ofReal r * C) (𝓝[>] 0)
        (𝓝 (b2b_I0 v (q + 1) + ENNReal.ofReal 0 * C)) := by
      refine Tendsto.const_add _ (ENNReal.Tendsto.mul_const ?_ (Or.inr hC))
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [ENNReal.ofReal_zero, zero_mul, add_zero] at h2
    refine ge_of_tendsto h2 ?_
    have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    filter_upwards [h3, self_mem_nhdsWithin] with r hr1 hr0
    exact (b2b_I_lower v hv hq hr0 ht0 ht).trans (h r (le_of_lt hr0) hr1.le)
  have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ (n + 2)) * b2b_B n q) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (1 ^ (n + 2)) * b2b_B n q)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr (b2b_B_ne_top n q))
    exact ((continuous_pow (n + 2)).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, ENNReal.ofReal_one, one_mul] at h2
  refine le_of_tendsto h2 ?_
  have h3 : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  filter_upwards [h3, self_mem_nhdsWithin] with t h0 h1' using h1 t h0 h1'

open scoped Classical in
private noncomputable def b2b_Phi : ℂ → ℂ := (Metric.closedBall 0 1).piecewise Phi fun _ => 0

open scoped Classical in
private theorem b2b_Phi_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : b2b_Phi z = Phi z :=
  piecewise_eq_of_mem _ _ _ (by simpa using hz)

open scoped Classical in
private theorem b2b_meas_Phi : Measurable b2b_Phi :=
  continuousOn_Phi.measurable_piecewise continuousOn_const Metric.isClosed_closedBall.measurableSet

/-- Radial-angular parametrization `b2b_Phi (p.1^(1/(2*k)) * exp(i p.2))`, taking interior values
for `1 ≤ k` and `0 < p.1 < 1` and approaching the boundary as `p.1 → 1⁻`. -/
private noncomputable def b2b_P (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  b2b_Phi ((p.1 ^ ((1 : ℝ) / (2 * k)) : ℝ) * Complex.exp (p.2 * Complex.I))

private theorem b2b_meas_P (k : ℕ) : Measurable (b2b_P k) := by
  unfold b2b_P
  exact b2b_meas_Phi.comp (by fun_prop)

private theorem b2b_norm_arg {k : ℕ} {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hk : 1 ≤ k) :
    ‖((p.1 ^ ((1 : ℝ) / (2 * k)) : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I)‖ < 1 ∧
    ‖(((p.1 ^ ((1 : ℝ) / (2 * k)) : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I)) ^ k‖ ^ 2 = p.1 := by
  have h1 : ‖((p.1 ^ ((1 : ℝ) / (2 * k)) : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I)‖ =
      p.1 ^ ((1 : ℝ) / (2 * k)) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hp.1 _)]
  rw [norm_pow, h1]
  refine ⟨Real.rpow_lt_one hp.1.le hp.2 (by positivity), ?_⟩
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hp.1.le]
  have : (1 : ℝ) / (2 * k) * ((k * 2 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [this, Real.rpow_one]

open scoped Classical in
private noncomputable def b2b_g (k : ℕ) : ℂ → ℝ :=
  (Phi '' Metric.ball 0 1).piecewise (fun w => ‖hinv w ^ k‖ ^ 2) fun _ => 0

open scoped Classical in
private theorem b2b_meas_g (k : ℕ) : Measurable (b2b_g k) := by
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hinv_facts.1.measurableSet
  exact ((hinv_facts.2.1.continuousOn.pow k).norm).pow 2

open scoped Classical in
private theorem b2b_g_P {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    b2b_g k (b2b_P k p) = p.1 := by
  obtain ⟨h1, h2⟩ := b2b_norm_arg hp hk
  rw [b2b_P, b2b_Phi_eq h1.le, b2b_g,
    piecewise_eq_of_mem _ _ _ (mem_image_of_mem Phi (by simpa using h1)),
    hinv_facts.2.2.2 _ h1.le, h2]

private theorem b2b_L_inj {n : ℕ} (u : Fin n → Fin n → ℝ) (hu : (Matrix.of u).det ≠ 0) :
    Function.Injective (b2b_L u) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have hdet : ((Matrix.of u).map ((↑) : ℝ → ℂ)).det ≠ 0 := by
    have := RingHom.map_det Complex.ofRealHom (Matrix.of u)
    have h2 : (Complex.ofRealHom.mapMatrix (Matrix.of u)).det ≠ 0 := by
      rw [← this]
      simpa using hu
    exact h2
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  ext i
  have := congrFun hz i
  simpa [b2b_L, cpair, Matrix.mulVec, dotProduct] using this

private theorem b2b_L_open {n : ℕ} (u : Fin n → Fin n → ℝ) (hu : (Matrix.of u).det ≠ 0) :
    IsOpenMap (b2b_L u) :=
  LinearMap.isOpenMap_of_finiteDimensional _
    (LinearMap.injective_iff_surjective.mp (b2b_L_inj u hu))

/-- parameters whose solution lies in `b2b_O` -/
private def b2b_E {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (k : ℕ) (f : Fin n → ι) :
    Set (Fin n → ℝ × ℝ) :=
  {p | (fun i => b2b_P k (p i)) ∈ b2b_L (fun i => v (f i)) '' b2b_O v}

open scoped Classical in
private theorem b2b_term {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (f : Fin n → ι) (hdet : (Matrix.of fun i a => v (f i) a).det ≠ 0) :
    MeasurableSet (b2b_E v k f) ∧
    ∫⁻ z in b2b_O v, ENNReal.ofReal (max 0 (1 - b2b_psi v k z) ^ 2 * b2b_T v k f z) ≤
      ENNReal.ofReal (k / 2) ^ n * ∫⁻ p in b2b_R (Ioo 0 1) n, (b2b_E v k f).indicator
        (fun p => ENNReal.ofReal (max 0 (1 - ∑ i, (p i).1) ^ 2)) p := by
  set u : Fin n → Fin n → ℝ := fun i => v (f i) with hu
  have hdet' : (Matrix.of u).det ≠ 0 := hdet
  have hO := b2b_isOpen_O v
  have hO' : MeasurableSet (b2b_L u '' b2b_O v) := (b2b_L_open u hdet' _ hO).measurableSet
  have hPm : Measurable fun p : Fin n → ℝ × ℝ => fun i => b2b_P k (p i) := by
    have := b2b_meas_P k
    fun_prop
  have hE : MeasurableSet (b2b_E v k f) := hPm hO'
  refine ⟨hE, ?_⟩
  set F : (Fin n → ℂ) → ℝ≥0∞ := (b2b_L u '' b2b_O v).indicator
    fun w => ENNReal.ofReal (max 0 (1 - ∑ i, b2b_g k (w i)) ^ 2) with hF
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ hO'
    have := b2b_meas_g k
    fun_prop
  have hU := hinv_facts.1
  have h := change_tuple u hdet' (Phi '' Metric.ball 0 1) hU.measurableSet
    (fun w => ENNReal.ofReal (‖deriv (fun w => hinv w ^ k) w‖ ^ 2))
    (by have := measurable_deriv (fun w => hinv w ^ k); fun_prop)
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) (measurableSet_Ioo.prod measurableSet_Ioo)
    (b2b_P k) (b2b_meas_P k) (ENNReal.ofReal (k / 2)) ENNReal.ofReal_ne_top
    (fun F hF => by
      rw [change_Phi k hk F hF]
      congr 1
      refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
      simp only [b2b_P]
      rw [b2b_Phi_eq (b2b_norm_arg hp.1 hk).1.le]) F hFm
  have hsub : b2b_O v ⊆ {z | ∀ i, cpair (u i) z ∈ Phi '' Metric.ball 0 1} := fun z hz i => hz (f i)
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    refine hdet (Matrix.det_zero_of_row_eq hne ?_)
    ext a
    change v (f i) a = v (f j) a
    rw [hij]
  calc _ ≤ ∫⁻ z in b2b_O v, F (fun i => cpair (u i) z) *
        (∏ i, ENNReal.ofReal (‖deriv (fun w => hinv w ^ k) (cpair (u i) z)‖ ^ 2)) *
        ENNReal.ofReal ((Matrix.of u).det ^ 2) := by
        refine setLIntegral_mono' hO.measurableSet fun z hz => ?_
        have hzF : (fun i => cpair (u i) z) ∈ b2b_L u '' b2b_O v := ⟨z, hz, rfl⟩
        rw [hF, indicator_of_mem hzF, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [b2b_T, ← mul_assoc]
        have hg : ∑ i, b2b_g k (cpair (u i) z) ≤ b2b_psi v k z := by
          have h1 : ∀ i, b2b_g k (cpair (u i) z) = ‖hinv (cpair (v (f i)) z) ^ k‖ ^ 2 :=
            fun i => piecewise_eq_of_mem _ _ _ (hsub hz i)
          rw [Finset.sum_congr rfl fun i _ => h1 i, b2b_psi]
          refine (Finset.sum_map Finset.univ ⟨f, hfinj⟩
            (fun j => ‖hinv (cpair (v j) z) ^ k‖ ^ 2)).symm.trans_le ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by positivity
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2) ?_) ?_ <;>
          positivity
    _ ≤ ∫⁻ z in {z | ∀ i, cpair (u i) z ∈ Phi '' Metric.ball 0 1}, F (fun i => cpair (u i) z) *
        (∏ i, ENNReal.ofReal (‖deriv (fun w => hinv w ^ k) (cpair (u i) z)‖ ^ 2)) *
        ENNReal.ofReal ((Matrix.of u).det ^ 2) := lintegral_mono_set hsub
    _ = _ := h
    _ = _ := by
      congr 1
      have hR : MeasurableSet (b2b_R (Ioo 0 1) n) := by
        have : b2b_R (Ioo 0 1) n = univ.pi fun _ => Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
          ext; simp [b2b_R]
        rw [this]
        exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo.prod measurableSet_Ioo
      refine setLIntegral_congr_fun hR fun p hp => ?_
      by_cases hpE : p ∈ b2b_E v k f
      · have hpE' : (fun i => b2b_P k (p i)) ∈ b2b_L u '' b2b_O v := hpE
        rw [indicator_of_mem hpE, hF, indicator_of_mem hpE']
        rw [Finset.sum_congr rfl fun i _ => b2b_g_P hk (hp i).1]
      · have hpE' : (fun i => b2b_P k (p i)) ∉ b2b_L u '' b2b_O v := hpE
        rw [indicator_of_notMem hpE, hF, indicator_of_notMem hpE']

private theorem b2b_contOn_T {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (k : ℕ)
    (f : Fin n → ι) : ContinuousOn (b2b_T v k f) (b2b_O v) := by
  unfold b2b_T
  refine ContinuousOn.mul ?_ continuousOn_const
  have key : ∀ i, ContinuousOn
      (fun z => ‖deriv (fun w => hinv w ^ k) (cpair (v (f i)) z)‖ ^ 2) (b2b_O v) := by
    intro i
    have h1 := ((hinv_facts.2.1.pow k).deriv hinv_facts.1).continuousOn
    have h2 : ContinuousOn (fun z => deriv (fun w => hinv w ^ k) (cpair (v (f i)) z))
        (b2b_O v) := ContinuousOn.comp (t := Phi '' Metric.ball 0 1) h1
      (b2b_continuous_cpair _).continuousOn fun z hz => hz (f i)
    exact h2.norm.pow 2
  exact continuousOn_finsetProd Finset.univ fun i _ => key i

private noncomputable def b2b_w {n : ℕ} (p : Fin n → ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max 0 (1 - ∑ i, (p i).1) ^ 2)

private theorem b2b_meas_w {n : ℕ} : Measurable (b2b_w (n := n)) := by unfold b2b_w; fun_prop

open scoped Classical in
private noncomputable def b2b_S {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ) :
    Finset (Fin n → ι) := Finset.univ.filter fun f => (Matrix.of fun i a => v (f i) a).det ≠ 0

private theorem b2b_sum_bound {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) {q : ℕ} (hq : 1 ≤ q) :
    b2b_B n q ≤ ENNReal.ofReal ((q + 1 : ℕ) / 2) ^ n * ∫⁻ p in b2b_R (Ioo 0 1) n,
      ∑ f ∈ b2b_S v, (b2b_E v (q + 1) f).indicator b2b_w p := by
  classical
  refine (b2b_B_le v hv hq).trans ?_
  have hO := (b2b_isOpen_O v).measurableSet
  have hcm : ∀ f : Fin n → ι, AEMeasurable
      (fun z => ENNReal.ofReal (max 0 (1 - b2b_psi v (q + 1) z) ^ 2 * b2b_T v (q + 1) f z))
      (volume.restrict (b2b_O v)) := by
    intro f
    refine AEMeasurable.ennreal_ofReal (ContinuousOn.aemeasurable ?_ hO)
    have h1 : ContinuousOn (fun z => 1 - b2b_psi v (q + 1) z) (b2b_O v) :=
      continuousOn_const.sub (b2b_contOn_psi v (q + 1))
    have h2 : ContinuousOn (fun z => max 0 (1 - b2b_psi v (q + 1) z)) (b2b_O v) :=
      (continuous_const.max continuous_id).comp_continuousOn h1
    exact (h2.pow 2).mul (b2b_contOn_T v (q + 1) f)
  have hT0 : ∀ f z, 0 ≤ b2b_T v (q + 1) f z := fun f z => by unfold b2b_T; positivity
  have h1 : b2b_I0 v (q + 1) = ∑ f : Fin n → ι, ∫⁻ z in b2b_O v,
      ENNReal.ofReal (max 0 (1 - b2b_psi v (q + 1) z) ^ 2 * b2b_T v (q + 1) f z) := by
    rw [b2b_I0, ← lintegral_finsetSum' _ fun f _ => hcm f]
    refine lintegral_congr fun z => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun f _ =>
      mul_nonneg (by positivity) (hT0 f z)]
  rw [h1, lintegral_finsetSum', Finset.mul_sum]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      fun f => (Matrix.of fun i a => v (f i) a).det ≠ 0]
    have h2 : ∑ f with ¬(Matrix.of fun i a => v (f i) a).det ≠ 0, ∫⁻ z in b2b_O v,
        ENNReal.ofReal (max 0 (1 - b2b_psi v (q + 1) z) ^ 2 * b2b_T v (q + 1) f z) = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      have h3 : (Matrix.of fun i a => v (f i) a).det = 0 := by simpa using hf
      simp [b2b_T, h3]
    rw [h2, add_zero]
    refine Finset.sum_le_sum fun f hf => ?_
    exact (b2b_term v (by lia) f (Finset.mem_filter.mp hf).2).2
  · intro f hf
    exact (b2b_meas_w.indicator
      (b2b_term v (by lia) f (Finset.mem_filter.mp hf).2).1).aemeasurable

private def b2b_Q {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ j, cpair (v j) z ∈ Phi '' Metric.closedBall 0 1}

private def b2b_A {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) : Set (Fin n → ℝ) :=
  {θ | (fun i => b2b_Phi (Complex.exp (θ i * Complex.I))) ∈ b2b_L (fun i => v (f i)) '' b2b_Q v}

private theorem b2b_closed_Q {n : ℕ} {ι : Type*} [Finite ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) (f : Fin n → ι) :
    IsClosed (b2b_L (fun i => v (f i)) '' b2b_Q v) := by
  have h1 : IsCompact (b2b_Q v) :=
    b2b_compact_pre v hv ((isCompact_closedBall 0 1).image_of_continuousOn continuousOn_Phi)
  exact (h1.image (LinearMap.continuous_of_finiteDimensional _)).isClosed

private theorem b2b_meas_A {n : ℕ} {ι : Type*} [Finite ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) (f : Fin n → ι) : MeasurableSet (b2b_A v f) := by
  have hm : Measurable fun θ : Fin n → ℝ => fun i => b2b_Phi (Complex.exp (θ i * Complex.I)) := by
    have := b2b_meas_Phi
    fun_prop
  exact hm (b2b_closed_Q v hv f).measurableSet

private theorem b2b_tendsto_P {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℕ => b2b_P (m + 2) p) atTop
      (𝓝 (b2b_Phi (Complex.exp (p.2 * Complex.I)))) := by
  have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * ((m + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun m => ?_
    simp only [Function.comp]
    field_simp
  have h2 : Tendsto (fun m : ℕ => p.1 ^ ((1 : ℝ) / (2 * ((m + 2 : ℕ) : ℝ)))) atTop (𝓝 1) := by
    have := ((Real.continuous_const_rpow hp.1.ne').tendsto 0).comp h1
    rwa [Real.rpow_zero] at this
  have h3 : Tendsto (fun m : ℕ => ((p.1 ^ ((1 : ℝ) / (2 * ((m + 2 : ℕ) : ℝ))) : ℝ) : ℂ) *
      Complex.exp (p.2 * Complex.I)) atTop (𝓝 (Complex.exp (p.2 * Complex.I))) := by
    have := ((Complex.continuous_ofReal.tendsto 1).comp h2).mul_const
      (Complex.exp (p.2 * Complex.I))
    simpa using this
  have hmem : ∀ m : ℕ, ((p.1 ^ ((1 : ℝ) / (2 * ((m + 2 : ℕ) : ℝ))) : ℝ) : ℂ) *
      Complex.exp (p.2 * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := fun m => by
    simpa using (b2b_norm_arg hp (k := m + 2) (by lia)).1.le
  have hlim : Complex.exp (p.2 * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Complex.norm_exp_ofReal_mul_I]
  have h4 := (continuousOn_Phi _ hlim).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h3, Eventually.of_forall hmem⟩)
  rw [b2b_Phi_eq (by simp [Complex.norm_exp_ofReal_mul_I])]
  refine h4.congr fun m => ?_
  rw [b2b_P, b2b_Phi_eq (by simpa using hmem m)]
  rfl

private theorem b2b_eventually {n : ℕ} {ι : Type*} [Finite ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) (f : Fin n → ι) {p : Fin n → ℝ × ℝ}
    (hp : p ∈ b2b_R (Ioo 0 1) n) :
    ∀ᶠ m : ℕ in atTop, (b2b_E v (m + 2) f).indicator b2b_w p ≤
      b2b_w p * (b2b_A v f).indicator 1 (fun i => (p i).2) := by
  by_cases h : (fun i => (p i).2) ∈ b2b_A v f
  · refine Eventually.of_forall fun m => ?_
    rw [indicator_of_mem h, Pi.one_apply, mul_one]
    exact indicator_le_self _ _ _
  · have h1 : Tendsto (fun m : ℕ => fun i => b2b_P (m + 2) (p i)) atTop
        (𝓝 fun i => b2b_Phi (Complex.exp ((p i).2 * Complex.I))) :=
      tendsto_pi_nhds.mpr fun i => b2b_tendsto_P (hp i).1
    have h2 := h1.eventually ((b2b_closed_Q v hv f).isOpen_compl.mem_nhds h)
    filter_upwards [h2] with m hm
    have h3 : p ∉ b2b_E v (m + 2) f := by
      rintro ⟨z, hz, hze⟩
      refine hm ⟨z, fun j => ?_, hze⟩
      exact image_mono Metric.ball_subset_closedBall (hz j)
    rw [indicator_of_notMem h3]
    exact zero_le

private theorem b2b_int_w (n : ℕ) (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p in b2b_R (Ioo 0 1) n, b2b_w p * g (fun i => (p i).2) ≤
      b2b_J n * ∫⁻ θ in {θ : Fin n → ℝ | ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi}, g θ := by
  have h := b2b_fubini (n := n) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    (fun ρ : Fin n → ℝ => ENNReal.ofReal (max 0 (1 - ∑ i, ρ i) ^ 2)) g (by fun_prop) hg
  refine (le_of_eq h).trans (mul_le_mul_left ?_ _)
  exact lintegral_mono_set fun ρ hρ i => (hρ i).1

private theorem torus_bound {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) :
    (n.factorial : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) ^ n ≤
      ∑ f : Fin n → ι, volume {θ : Fin n → ℝ | (Matrix.of fun i a => v (f i) a).det ≠ 0 ∧
        (∀ i, θ i ∈ Ioo (-Real.pi) Real.pi) ∧
        ∃ z : Fin n → ℂ, (∀ i, cpair (v (f i)) z = Phi (Complex.exp (θ i * Complex.I))) ∧
          ∀ j, cpair (v j) z ∈ Phi '' Metric.closedBall 0 1} := by
  classical
  set D : ℝ≥0∞ := (n.factorial : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.pi) ^ n * b2b_J n) with hD
  have hbox : MeasurableSet {θ : Fin n → ℝ | ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi} :=
    b2b_meas_pi measurableSet_Ioo
  have hR : MeasurableSet (b2b_R (Ioo 0 1) n) := by
    have : b2b_R (Ioo 0 1) n = univ.pi fun _ => Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      ext; simp [b2b_R]
    rw [this]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo.prod measurableSet_Ioo
  let G : ℕ → (Fin n → ℝ × ℝ) → ℝ≥0∞ := fun m p =>
    ∑ f ∈ b2b_S v, (b2b_E v (m + 2) f).indicator b2b_w p
  have hGm : ∀ m, Measurable (G m) := fun m => by
    refine Finset.measurable_fun_sum _ fun f hf => b2b_meas_w.indicator ?_
    exact (b2b_term v (by lia) f (Finset.mem_filter.mp hf).2).1
  have ha : ∀ m : ℕ, ENNReal.ofReal ((m + 1 : ℝ) / (m + 2)) ^ n * D ≤
      ∫⁻ p in b2b_R (Ioo 0 1) n, G m p := by
    intro m
    have h := b2b_sum_bound v hv (q := m + 1) (by lia)
    have hc : ENNReal.ofReal (((m + 1 + 1 : ℕ) : ℝ) / 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hc0 := pow_ne_zero n hc
    have hct := ENNReal.pow_ne_top (n := n)
      (ENNReal.ofReal_ne_top (r := ((m + 1 + 1 : ℕ) : ℝ) / 2))
    refine (ENNReal.mul_le_mul_iff_right hc0 hct).mp (le_trans (le_of_eq ?_) h)
    rw [hD, b2b_B, ← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
    have : ((m + 1 + 1 : ℕ) : ℝ) / 2 * ((m + 1 : ℝ) / (m + 2)) = ((m + 1 : ℕ) : ℝ) / 2 := by
      push_cast; field_simp; ring
    rw [this]
    ring
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal ((m + 1 : ℝ) / (m + 2)) ^ n * D) atTop
      (𝓝 D) := by
    have h1 : Tendsto (fun m : ℕ => (m + 1 : ℝ) / (m + 2)) atTop (𝓝 1) := by
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2))
      rw [sub_zero] at h2
      refine h2.congr fun m => ?_
      simp only [Function.comp]
      push_cast
      field_simp
      ring
    have h3 := ((ENNReal.continuous_pow n).tendsto _).comp (ENNReal.tendsto_ofReal h1)
    have h4 := ENNReal.Tendsto.mul_const (b := D) h3 (Or.inl (by simp))
    simpa using h4
  have hfin : ∫⁻ p in b2b_R (Ioo 0 1) n, ((b2b_S v).card : ℝ≥0∞) * b2b_w p ≠ ⊤ := by
    rw [lintegral_const_mul _ b2b_meas_w]
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top ?_
      (le_trans (le_of_eq (by simp)) (b2b_int_w n (fun _ => 1) measurable_const)))
    rw [setLIntegral_one, b2b_vol_box]
    exact ENNReal.mul_ne_top (b2b_J_ne_top n) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have h1 : D ≤ ∫⁻ p in b2b_R (Ioo 0 1) n,
      ∑ f ∈ b2b_S v, b2b_w p * (b2b_A v f).indicator 1 (fun i => (p i).2) := by
    calc D = limsup (fun m : ℕ => ENNReal.ofReal ((m + 1 : ℝ) / (m + 2)) ^ n * D) atTop :=
          hlim.limsup_eq.symm
      _ ≤ limsup (fun m => ∫⁻ p in b2b_R (Ioo 0 1) n, G m p) atTop :=
          limsup_le_limsup (Eventually.of_forall ha)
      _ ≤ ∫⁻ p in b2b_R (Ioo 0 1) n, limsup (fun m => G m p) atTop := by
          refine limsup_lintegral_le _ hGm (fun m => ae_of_all _ fun p => ?_) hfin
          refine (Finset.sum_le_sum fun f _ => indicator_le_self _ _ _).trans (le_of_eq ?_)
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine setLIntegral_mono' hR fun p hp => ?_
          refine limsup_le_of_le (by isBoundedDefault) ?_
          have := (Finset.eventually_all (b2b_S v)).mpr fun f _ => b2b_eventually v hv f hp
          filter_upwards [this] with m hm
          exact Finset.sum_le_sum fun f hf => hm f hf
  have h2 : D ≤ ∑ f ∈ b2b_S v, b2b_J n * volume (b2b_A v f ∩
      {θ : Fin n → ℝ | ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi}) := by
    refine h1.trans ?_
    rw [lintegral_finsetSum]
    · refine Finset.sum_le_sum fun f _ => ?_
      refine (b2b_int_w n _ (measurable_one.indicator (b2b_meas_A v hv f))).trans (le_of_eq ?_)
      rw [lintegral_indicator_one (b2b_meas_A v hv f), Measure.restrict_apply (b2b_meas_A v hv f)]
    · intro f _
      refine b2b_meas_w.mul ((measurable_one.indicator (b2b_meas_A v hv f)).comp ?_)
      fun_prop
  rw [← Finset.mul_sum] at h2
  refine (ENNReal.mul_le_mul_iff_right (b2b_J_ne_zero n) (b2b_J_ne_top n)).mp ?_
  refine le_trans (le_of_eq (by rw [hD]; ring)) (h2.trans (mul_le_mul_right ?_ _))
  refine le_trans (Finset.sum_le_sum fun f hf => measure_mono ?_)
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  rintro θ ⟨⟨z, hz, hze⟩, hθ⟩
  refine ⟨(Finset.mem_filter.mp hf).2, hθ, z, fun i => ?_, hz⟩
  have := congrFun hze i
  rw [b2b_Phi_eq (by simp [Complex.norm_exp_ofReal_mul_I])] at this
  exact this

end

end

section

/-! ### Simplices -/

section

open MeasureTheory Set
open scoped ENNReal

/-- A measurable set meeting every line of one direction in at most two points is null. -/
private theorem c_null_lines {n : ℕ} (Z : Set (Fin n → ℝ)) (hZ : MeasurableSet Z) (d : Fin n → ℝ)
    (h : ∀ y (r₁ r₂ r₃ : ℝ), r₁ < r₂ → r₂ < r₃ → y + r₁ • d ∈ Z → y + r₂ • d ∈ Z →
      y + r₃ • d ∈ Z → False) : volume Z = 0 := by
  have key : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y ∈ Zᶜ := by
    refine ae_mem_of_ae_add_linearMap_mem (𝕜 := ℝ) (LinearMap.toSpanSingleton ℝ (Fin n → ℝ) d)
      (volume : Measure ℝ) volume hZ.compl fun y => ?_
    have hfin : {r : ℝ | y + r • d ∈ Z}.Finite := by
      by_cases hsub : {r : ℝ | y + r • d ∈ Z}.Subsingleton
      · exact hsub.finite
      · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hsub |>.exists_lt
        refine (Set.toFinite {a, b}).subset fun c hc => ?_
        rcases lt_trichotomy c a with hca | hca | hca
        · exact (h y c a b hca hab hc ha hb).elim
        · exact Or.inl hca
        rcases lt_trichotomy c b with hcb | hcb | hcb
        · exact (h y a c b hca hcb ha hc hb).elim
        · exact Or.inr hcb
        · exact (h y a b c hab hcb ha hb hc).elim
    rw [ae_iff]
    have : {r : ℝ | ¬ y + (LinearMap.toSpanSingleton ℝ (Fin n → ℝ) d) r ∈ Zᶜ} =
        {r : ℝ | y + r • d ∈ Z} := by
      ext r; simp
    rw [this]
    exact hfin.measure_zero _
  rw [ae_iff] at key
  simpa using key

private theorem c_lam_concave {a b s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : a * lam s + b * lam t ≤ lam (a * s + b * t) := by
  have := strictConcaveOn_lam.concaveOn.2 (abs_le.1 hs) (abs_le.1 ht) ha.le hb.le hab
  simpa using this

private theorem c_lam_strict {a b s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hst : s ≠ t) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) : a * lam s + b * lam t < lam (a * s + b * t) := by
  have := strictConcaveOn_lam.2 (abs_le.1 hs) (abs_le.1 ht) hst ha hb hab
  simpa using this

private theorem c_lam_scale {c t : ℝ} (hc : 0 < |c|) (hc1 : |c| < 1) (ht : |t| ≤ 1) :
    |c| * lam t < lam (c * t) := by
  have h0 : 0 < lam 0 := lam_pos (by simp)
  have h1 := c_lam_concave (a := |c|) (b := 1 - |c|) ht (by simp : |(0 : ℝ)| ≤ 1) hc
    (by linarith) (by ring)
  have h2 : lam (|c| * t) = lam (c * t) := by
    rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, neg_mul, lam_neg]
  rw [mul_zero, add_zero, h2] at h1
  nlinarith

/-- No coincidences `lam (c * t) = |c| * lam t` for `c ≠ 0`, `|c| ≠ 1`, `|t| ≤ 1`, and
`|c * t| ≤ 1`. -/
private theorem c_lam_ne {c t : ℝ} (hc : c ≠ 0) (hc1 : |c| ≠ 1) (ht : |t| ≤ 1) (hct : |c * t| ≤ 1) :
    lam (c * t) ≠ |c| * lam t := by
  rcases lt_or_gt_of_ne hc1 with h | h
  · exact (c_lam_scale (abs_pos.2 hc) h ht).ne'
  · have h0 : 0 < |c⁻¹| := abs_pos.2 (inv_ne_zero hc)
    have h1 : |c⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h
    have := c_lam_scale h0 h1 hct
    rw [inv_mul_cancel_left₀ hc, abs_inv] at this
    have h2 : 0 < |c| := abs_pos.2 hc
    intro heq
    rw [heq, inv_mul_cancel_left₀ h2.ne'] at this
    exact lt_irrefl _ this

end

section

open MeasureTheory Set
open scoped ENNReal

private theorem c_three_pt {n : ℕ} (E p q : Fin n → ℝ) {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂)
    (h23 : r₂ < r₃)
    (hE : ∀ l, 0 ≤ E l ∨ q l = 0) (hs : ∃ l, 0 < E l ∧ q l ≠ 0)
    (h1 : ∀ l, |p l + r₁ * q l| ≤ 1) (h3 : ∀ l, |p l + r₃ * q l| ≤ 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (hr : a * r₁ + b * r₃ = r₂) :
    a * ∑ l, E l * lam (p l + r₁ * q l) + b * ∑ l, E l * lam (p l + r₃ * q l) <
      ∑ l, E l * lam (p l + r₂ * q l) := by
  have hpt : ∀ l, a * (p l + r₁ * q l) + b * (p l + r₃ * q l) = p l + r₂ * q l := by
    intro l
    rw [← hr]
    linear_combination (p l) * hab
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun l _ => ?_) ?_
  · rcases hE l with h | h
    · have := c_lam_concave (h1 l) (h3 l) ha hb hab
      rw [hpt] at this
      nlinarith
    · simp only [h, mul_zero, add_zero]
      have : a * (E l * lam (p l)) + b * (E l * lam (p l)) = E l * lam (p l) := by
        linear_combination (E l * lam (p l)) * hab
      exact this.le
  · obtain ⟨l, hl, hq⟩ := hs
    refine ⟨l, Finset.mem_univ _, ?_⟩
    have hne : p l + r₁ * q l ≠ p l + r₃ * q l := by
      intro h
      have : (r₃ - r₁) * q l = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · exact hq h'
    have := c_lam_strict (h1 l) (h3 l) hne ha hb hab
    rw [hpt] at this
    nlinarith

private theorem c_weights {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a * r₁ + b * r₃ = r₂ := by
  have h : 0 < r₃ - r₁ := by linarith
  refine ⟨(r₃ - r₂) / (r₃ - r₁), (r₂ - r₁) / (r₃ - r₁), div_pos (by linarith) h,
    div_pos (by linarith) h, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

/-- The exceptional set of one linear coincidence is null. -/
private theorem c_null_eq {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ e : Fin n → ℝ, ∃ d, ∀ l, w l ⬝ᵥ d = e l)
    (u : Fin n → ℝ) (hu : ∀ k, u ≠ w k ∧ u ≠ -w k) (c : Fin n → ℝ) (hc : u = ∑ k, c k • w k)
    (E : Fin n → ℝ) (hE : ∀ k, |E k| = |c k|) :
    volume {y : Fin n → ℝ | |u ⬝ᵥ y| ≤ 1 ∧ (∀ k, |w k ⬝ᵥ y| ≤ 1) ∧
      lam (u ⬝ᵥ y) = ∑ k, E k * lam (w k ⬝ᵥ y)} = 0 := by
  have hcl := continuous_lam
  have hmeas : MeasurableSet {y : Fin n → ℝ | |u ⬝ᵥ y| ≤ 1 ∧ (∀ k, |w k ⬝ᵥ y| ≤ 1) ∧
      lam (u ⬝ᵥ y) = ∑ k, E k * lam (w k ⬝ᵥ y)} := by
    have h1 : IsClosed {y : Fin n → ℝ | |u ⬝ᵥ y| ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : ∀ k, IsClosed {y : Fin n → ℝ | |w k ⬝ᵥ y| ≤ 1} := fun k =>
      isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {y : Fin n → ℝ | lam (u ⬝ᵥ y) = ∑ k, E k * lam (w k ⬝ᵥ y)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h4 := (h1.inter ((isClosed_iInter h2).inter h3)).measurableSet
    convert h4 using 1
    ext y
    simp
  have huy : ∀ y, u ⬝ᵥ y = ∑ k, c k * (w k ⬝ᵥ y) := by
    intro y
    rw [hc, sum_dotProduct]
    simp [smul_dotProduct]
  have hline : ∀ (x y d : Fin n → ℝ) (r : ℝ), x ⬝ᵥ (y + r • d) = x ⬝ᵥ y + r * (x ⬝ᵥ d) := by
    intro x y d r
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  by_cases hneg : ∃ k, E k < 0
  · obtain ⟨k, hk⟩ := hneg
    obtain ⟨d, hd⟩ := hw (Pi.single k 1)
    refine c_null_lines _ hmeas d fun y r₁ r₂ r₃ h12 h23 hy1 hy2 hy3 => ?_
    obtain ⟨a, b, ha, hb, hab, hr⟩ := c_weights h12 h23
    simp only [mem_ofPred_eq, hline] at hy1 hy2 hy3
    have key := c_three_pt (fun l => -E l) (fun l => w l ⬝ᵥ y) (fun l => w l ⬝ᵥ d) h12 h23
      (fun l => by
        by_cases hl : l = k
        · subst hl; exact Or.inl (by linarith)
        · right; rw [hd, Pi.single_eq_of_ne hl])
      ⟨k, by simpa using hk, by simp [hd]⟩ hy1.2.1 hy3.2.1 ha hb hab hr
    have hU := c_lam_concave hy1.1 hy3.1 ha hb hab
    have hpt : a * (u ⬝ᵥ y + r₁ * u ⬝ᵥ d) + b * (u ⬝ᵥ y + r₃ * u ⬝ᵥ d) =
        u ⬝ᵥ y + r₂ * u ⬝ᵥ d := by
      rw [← hr]; linear_combination (u ⬝ᵥ y) * hab
    rw [hpt, hy1.2.2, hy2.2.2, hy3.2.2] at hU
    simp only [neg_mul, Finset.sum_neg_distrib] at key
    linarith
  · push Not at hneg
    by_cases htwo : ∃ k l, k ≠ l ∧ E k ≠ 0 ∧ E l ≠ 0
    · obtain ⟨k, l, hkl, hk, hl⟩ := htwo
      have hck : c k ≠ 0 := by
        intro h; have := hE k; rw [h, abs_zero, abs_eq_zero] at this; exact hk this
      have hcl' : c l ≠ 0 := by
        intro h; have := hE l; rw [h, abs_zero, abs_eq_zero] at this; exact hl this
      obtain ⟨d, hd⟩ := hw (Pi.single k (c l) - Pi.single l (c k))
      have hud : u ⬝ᵥ d = 0 := by
        rw [huy]
        simp only [hd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      refine c_null_lines _ hmeas d fun y r₁ r₂ r₃ h12 h23 hy1 hy2 hy3 => ?_
      obtain ⟨a, b, ha, hb, hab, hr⟩ := c_weights h12 h23
      simp only [mem_ofPred_eq, hline] at hy1 hy2 hy3
      have key := c_three_pt E (fun l => w l ⬝ᵥ y) (fun l => w l ⬝ᵥ d) h12 h23
        (fun l => Or.inl (hneg l))
        ⟨k, lt_of_le_of_ne (hneg k) (Ne.symm hk), by
          rw [hd]; simp [Pi.single_eq_of_ne hkl, hcl']⟩
        hy1.2.1 hy3.2.1 ha hb hab hr
      rw [← hy1.2.2, ← hy2.2.2, ← hy3.2.2] at key
      simp only [hud, mul_zero, add_zero] at key
      have : a * lam (u ⬝ᵥ y) + b * lam (u ⬝ᵥ y) = lam (u ⬝ᵥ y) := by
        linear_combination (lam (u ⬝ᵥ y)) * hab
      linarith
    · push Not at htwo
      have hempty : {y : Fin n → ℝ | |u ⬝ᵥ y| ≤ 1 ∧ (∀ k, |w k ⬝ᵥ y| ≤ 1) ∧
          lam (u ⬝ᵥ y) = ∑ k, E k * lam (w k ⬝ᵥ y)} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro y ⟨hy1, hy2, hy3⟩
        by_cases hz : ∃ k, E k ≠ 0
        · obtain ⟨k, hk⟩ := hz
          have hEl : ∀ l, l ≠ k → E l = 0 := fun l hl => htwo k l (Ne.symm hl) hk
          have hcl' : ∀ l, l ≠ k → c l = 0 := by
            intro l hl
            have := hE l
            rwa [hEl l hl, abs_zero, eq_comm, abs_eq_zero] at this
          have hck : c k ≠ 0 := by
            intro h; have := hE k; rw [h, abs_zero, abs_eq_zero] at this; exact hk this
          have huk : u = c k • w k := by
            rw [hc]
            exact Finset.sum_eq_single k (fun l _ hl => by rw [hcl' l hl, zero_smul]) (by simp)
          have hc1 : |c k| ≠ 1 := by
            intro h
            rcases (abs_eq zero_le_one).1 h with h | h
            · exact (hu k).1 (by rw [huk, h, one_smul])
            · exact (hu k).2 (by rw [huk, h, neg_one_smul])
          have huky : u ⬝ᵥ y = c k * (w k ⬝ᵥ y) := by
            rw [huk, smul_dotProduct, smul_eq_mul]
          rw [Finset.sum_eq_single k (fun l _ hl => by rw [hEl l hl, zero_mul]) (by simp),
            ← abs_of_nonneg (hneg k), hE k, huky] at hy3
          rw [huky] at hy1
          exact c_lam_ne hck hc1 (hy2 k) hy1 hy3
        · push Not at hz
          have hc0 : ∀ l, c l = 0 := by
            intro l
            have := hE l
            rwa [hz l, abs_zero, eq_comm, abs_eq_zero] at this
          have : u ⬝ᵥ y = 0 := by rw [huy]; simp [hc0]
          rw [this] at hy3
          simp only [hz, zero_mul, Finset.sum_const_zero] at hy3
          exact (lam_pos (by simp)).ne' hy3
      rw [hempty, measure_empty]

end

section

open MeasureTheory Set
open scoped ENNReal

/-- The sign attached to a Boolean. -/
private def c_sg (b : Bool) : ℝ := if b then 1 else -1

private theorem c_sg_cases (b : Bool) : c_sg b = 1 ∨ c_sg b = -1 := by cases b <;> simp [c_sg]

private theorem c_sg_sq (b : Bool) : c_sg b * c_sg b = 1 := by cases b <;> simp [c_sg]

private theorem c_abs_sg (b : Bool) : |c_sg b| = 1 := by cases b <;> simp [c_sg]

/-- Fold angles in `(-π, π)` onto the right half-circle `[-π / 2, π / 2]` (used on `c_arc`). -/
private noncomputable def c_fold (θ : ℝ) : ℝ :=
  if |θ| ≤ Real.pi / 2 then θ else if 0 < θ then θ - Real.pi else θ + Real.pi

/-- The angles with a given sign of the cosine. -/
private noncomputable def c_arc (b : Bool) : Set ℝ :=
  if b then Icc (-(Real.pi / 2)) (Real.pi / 2)
  else Ioo (-Real.pi) (-(Real.pi / 2)) ∪ Ioo (Real.pi / 2) Real.pi

private theorem c_measurable_fold : Measurable c_fold := by
  unfold c_fold
  refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_id ?_
  exact Measurable.ite measurableSet_Ioi (by fun_prop) (by fun_prop)

private theorem c_fold_false {s : Set ℝ} (hs : MeasurableSet s) :
    volume (c_fold ⁻¹' s ∩ (Ioo (-Real.pi) (-(Real.pi / 2)) ∪ Ioo (Real.pi / 2) Real.pi)) =
      volume (s ∩ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hpi := Real.pi_pos
  have h1 : c_fold ⁻¹' s ∩ (Ioo (-Real.pi) (-(Real.pi / 2)) ∪ Ioo (Real.pi / 2) Real.pi) =
      (fun θ => θ + Real.pi) ⁻¹' (s ∩ Ioo 0 (Real.pi / 2)) ∪
        (fun θ => θ + -Real.pi) ⁻¹' (s ∩ Ioo (-(Real.pi / 2)) 0) := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_Ioo, c_fold]
    constructor
    · rintro ⟨h, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · left
        have : ¬ |θ| ≤ Real.pi / 2 := by rw [abs_le]; intro h; linarith [h.1]
        rw [ite_eq_right this, ite_eq_right (by linarith)] at h
        exact ⟨h, by linarith, by linarith⟩
      · right
        have : ¬ |θ| ≤ Real.pi / 2 := by rw [abs_le]; intro h; linarith [h.2]
        rw [ite_eq_right this, ite_eq_left (by linarith)] at h
        exact ⟨h, by linarith, by linarith⟩
    · rintro (⟨h, h2, h3⟩ | ⟨h, h2, h3⟩)
      · have : ¬ |θ| ≤ Real.pi / 2 := by rw [abs_le]; intro h; linarith [h.1]
        rw [ite_eq_right this, ite_eq_right (by linarith)]
        exact ⟨h, Or.inl ⟨by linarith, by linarith⟩⟩
      · have : ¬ |θ| ≤ Real.pi / 2 := by rw [abs_le]; intro h; linarith [h.2]
        rw [ite_eq_right this, ite_eq_left (by linarith)]
        exact ⟨h, Or.inr ⟨by linarith, by linarith⟩⟩
  have hm1 : MeasurableSet (s ∩ Ioo 0 (Real.pi / 2)) := hs.inter measurableSet_Ioo
  have hm2 : MeasurableSet (s ∩ Ioo (-(Real.pi / 2)) 0) := hs.inter measurableSet_Ioo
  rw [h1, measure_union]
  · rw [measure_preimage_add_right, measure_preimage_add_right, ← measure_union _ hm2]
    · refine measure_congr ?_
      have hne : ∀ x : ℝ, ∀ᵐ t : ℝ, t ≠ x := fun x => Measure.ae_ne volume x
      filter_upwards [hne 0, hne (Real.pi / 2), hne (-(Real.pi / 2))] with t h0 h2 h3
      refine ⟨?_, ?_⟩
      · rintro (⟨h, h4, h5⟩ | ⟨h, h4, h5⟩)
        · exact ⟨h, by linarith, h5.le⟩
        · exact ⟨h, h4.le, by linarith⟩
      · rintro ⟨h, h4, h5⟩
        rcases lt_or_gt_of_ne h0 with h6 | h6
        · exact Or.inr ⟨h, lt_of_le_of_ne h4 (Ne.symm h3), h6⟩
        · exact Or.inl ⟨h, h6, lt_of_le_of_ne h5 h2⟩
    · rw [Set.disjoint_left]
      rintro t ⟨_, h, _⟩ ⟨_, _, h'⟩
      linarith
  · rw [Set.disjoint_left]
    rintro t ⟨_, h, h'⟩ ⟨_, h2, h3⟩
    simp only at h h' h2 h3
    linarith
  · exact hm2.preimage (measurable_add_const _)

private theorem c_fold_mp (b : Bool) : MeasurePreserving c_fold (volume.restrict (c_arc b))
    (volume.restrict (Icc (-(Real.pi / 2)) (Real.pi / 2))) := by
  refine ⟨c_measurable_fold, ?_⟩
  ext s hs
  rw [Measure.map_apply c_measurable_fold hs, Measure.restrict_apply (c_measurable_fold hs),
    Measure.restrict_apply hs]
  cases b
  · simpa [c_arc] using c_fold_false hs
  · simp only [c_arc, ite_true]
    congr 1
    ext θ
    simp only [mem_inter_iff, mem_preimage, and_congr_left_iff]
    intro h
    rw [c_fold, ite_eq_left (abs_le.2 h)]

private theorem c_fold_facts {θ : ℝ} {b : Bool} (h : θ ∈ c_arc b) : |c_fold θ| ≤ Real.pi / 2 ∧
    Phi (Complex.exp (θ * Complex.I)) = c_sg b * ((lam (2 * c_fold θ / Real.pi) : ℂ) +
      (2 * c_fold θ / Real.pi : ℝ) * Complex.I) := by
  have hpi := Real.pi_pos
  have key : ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → Phi (Complex.exp (φ * Complex.I)) =
      (lam (2 * φ / Real.pi) : ℂ) + (2 * φ / Real.pi : ℝ) * Complex.I := by
    intro φ hφ
    have h1 : |2 * φ / Real.pi| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hpi, div_le_one hpi, abs_two]
      linarith
    have := Phi_exp h1
    rwa [show Real.pi * (2 * φ / Real.pi) / 2 = φ by field_simp] at this
  have hE : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  cases b
  · simp only [c_arc, Bool.false_eq_true, ite_false] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hn : ¬ |θ| ≤ Real.pi / 2 := by rw [abs_le]; intro h; linarith [h.1]
      have hf : c_fold θ = θ + Real.pi := by
        rw [c_fold, ite_eq_right hn, ite_eq_right (by linarith)]
      have hb : |c_fold θ| ≤ Real.pi / 2 := by rw [hf, abs_le]; constructor <;> linarith
      refine ⟨hb, ?_⟩
      have := key _ hb
      rw [hf] at this ⊢
      push_cast at this ⊢
      rw [← this, add_mul, Complex.exp_add, hE, mul_neg, mul_one, Phi_neg]
      simp [c_sg]
    · have hn : ¬ |θ| ≤ Real.pi / 2 := by rw [abs_le]; intro h; linarith [h.2]
      have hf : c_fold θ = θ - Real.pi := by
        rw [c_fold, ite_eq_right hn, ite_eq_left (by linarith)]
      have hb : |c_fold θ| ≤ Real.pi / 2 := by rw [hf, abs_le]; constructor <;> linarith
      refine ⟨hb, ?_⟩
      have := key _ hb
      rw [hf] at this ⊢
      push_cast at this ⊢
      rw [← this, sub_mul, Complex.exp_sub, hE, div_neg, div_one, Phi_neg]
      simp [c_sg]
  · simp only [c_arc, ite_true] at h
    have hf : c_fold θ = θ := by rw [c_fold, ite_eq_left (abs_le.2 h)]
    rw [hf]
    refine ⟨abs_le.2 h, ?_⟩
    rw [key θ (abs_le.2 h)]
    simp [c_sg]

end

section

open MeasureTheory Set
open scoped ENNReal

/-- The rows selected by a tuple. -/
private def c_B {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ
    :=
  Matrix.of fun i a => v (f i) a

/-- The point `x` attached to a tuple, a sign pattern and `y`. -/
private noncomputable def c_x {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (s : Fin n → Bool)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  (c_B v f)⁻¹.mulVec fun i => c_sg (s i) * lam (v (f i) ⬝ᵥ y)

/-- The admissible `y` for a tuple and a sign pattern. -/
private def c_Y {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool) :
    Set (Fin n → ℝ) :=
  {y | ∀ j, |v j ⬝ᵥ y| ≤ 1 ∧ |v j ⬝ᵥ c_x v f s y| ≤ lam (v j ⬝ᵥ y)}

private theorem c_x_spec {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool)
    (hd : (c_B v f).det ≠ 0) (y : Fin n → ℝ) (i : Fin n) :
    v (f i) ⬝ᵥ c_x v f s y = c_sg (s i) * lam (v (f i) ⬝ᵥ y) := by
  have h : (c_B v f).mulVec (c_x v f s y) = fun i => c_sg (s i) * lam (v (f i) ⬝ᵥ y) := by
    rw [c_x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd),
      Matrix.one_mulVec]
  exact congrFun h i

private theorem c_x_unique {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (hd : (c_B v f).det ≠ 0) {x x' : Fin n → ℝ} (h : ∀ i, v (f i) ⬝ᵥ x = v (f i) ⬝ᵥ x') :
    x = x' := by
  have h1 : (c_B v f).mulVec x = (c_B v f).mulVec x' := funext h
  have h2 := congrArg (c_B v f)⁻¹.mulVec h1
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec, Matrix.one_mulVec] at h2

private theorem c_continuous_x {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (s : Fin n → Bool) : Continuous (c_x v f s) := by
  have := continuous_lam
  unfold c_x
  refine Continuous.matrix_mulVec continuous_const ?_
  fun_prop

private theorem c_measurableSet_Y {n : ℕ} {ι : Type*} [Countable ι] (v : ι → Fin n → ℝ)
    (f : Fin n → ι) (s : Fin n → Bool) : MeasurableSet (c_Y v f s) := by
  have h1 := continuous_lam
  have h2 := c_continuous_x v f s
  have h3 : ∀ j, IsClosed {y : Fin n → ℝ | |v j ⬝ᵥ y| ≤ 1} := fun j =>
    isClosed_le (by fun_prop) continuous_const
  have h4 : ∀ j, IsClosed {y : Fin n → ℝ | |v j ⬝ᵥ c_x v f s y| ≤ lam (v j ⬝ᵥ y)} := fun j =>
    isClosed_le (by fun_prop) (by fun_prop)
  have h5 := (isClosed_iInter fun j => (h3 j).inter (h4 j)).measurableSet
  convert h5 using 1
  ext y
  simp [c_Y]

private theorem c_cpair {n : ℕ} (u : Fin n → ℝ) (z : Fin n → ℂ) : cpair u z =
    ((u ⬝ᵥ fun a => (z a).re : ℝ) : ℂ) + (u ⬝ᵥ fun a => (z a).im : ℝ) * Complex.I := by
  apply Complex.ext
  · simp [cpair, dotProduct]
  · simp [cpair, dotProduct]

/-- The torus set of a tuple. -/
private def c_T {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) : Set (Fin n → ℝ) :=
  {θ : Fin n → ℝ | (Matrix.of fun i a => v (f i) a).det ≠ 0 ∧
        (∀ i, θ i ∈ Ioo (-Real.pi) Real.pi) ∧
        ∃ z : Fin n → ℂ, (∀ i, cpair (v (f i)) z = Phi (Complex.exp (θ i * Complex.I))) ∧
          ∀ j, cpair (v j) z ∈ Phi '' Metric.closedBall 0 1}

/-- The linear map from `y` to folded angles. -/
private noncomputable def c_L {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (s : Fin n → Bool) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (Matrix.diagonal (fun i => Real.pi / 2 * c_sg (s i)) * c_B v f)

private theorem c_L_apply {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (s : Fin n → Bool) (y : Fin n → ℝ) (i : Fin n) :
    c_L v f s y i = Real.pi / 2 * c_sg (s i) * (v (f i) ⬝ᵥ y) := by
  rw [c_L, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rfl

private theorem c_L_det {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool) :
    |LinearMap.det (c_L v f s)| = (Real.pi / 2) ^ n * |(c_B v f).det| := by
  rw [c_L, LinearMap.det_toLin', Matrix.det_mul, Matrix.det_diagonal, abs_mul, Finset.abs_prod]
  have : |Real.pi / 2| = Real.pi / 2 := abs_of_pos (by positivity)
  simp only [abs_mul, c_abs_sg, this, mul_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem c_T_sub {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool)
    {θ : Fin n → ℝ} (h : θ ∈ c_T v f) (hs : ∀ i, θ i ∈ c_arc (s i)) :
    (fun i => c_fold (θ i)) ∈ c_L v f s '' c_Y v f s := by
  obtain ⟨hd, -, z, hz, hz'⟩ := h
  have hpi := Real.pi_pos
  set x : Fin n → ℝ := fun a => (z a).re
  set y : Fin n → ℝ := fun a => (z a).im
  have hj : ∀ j, |v j ⬝ᵥ y| ≤ 1 ∧ |v j ⬝ᵥ x| ≤ lam (v j ⬝ᵥ y) := by
    intro j
    obtain ⟨ζ, hζ, he⟩ := hz' j
    have h1 := Phi_mem (mem_closedBall_zero_iff.1 hζ)
    rw [he, c_cpair] at h1
    simpa using h1
  have hi : ∀ i, v (f i) ⬝ᵥ y = c_sg (s i) * (2 * c_fold (θ i) / Real.pi) ∧
      v (f i) ⬝ᵥ x = c_sg (s i) * lam (2 * c_fold (θ i) / Real.pi) := by
    intro i
    have h1 := hz i
    rw [(c_fold_facts (hs i)).2, c_cpair] at h1
    have hr := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, zero_mul, sub_zero,
      add_zero, zero_add] at hr him
    exact ⟨him, hr⟩
  have hlam : ∀ i, v (f i) ⬝ᵥ x = c_sg (s i) * lam (v (f i) ⬝ᵥ y) := by
    intro i
    rw [(hi i).1, (hi i).2]
    rcases c_sg_cases (s i) with h | h
    · rw [h, one_mul, one_mul, one_mul]
    · rw [h, neg_one_mul, neg_one_mul, neg_one_mul, lam_neg]
  have hx : x = c_x v f s y := by
    refine c_x_unique v f hd fun i => ?_
    rw [hlam, c_x_spec v f s hd]
  refine ⟨y, fun j => ?_, ?_⟩
  · rw [← hx]; exact hj j
  · funext i
    rw [c_L_apply, (hi i).1]
    have := c_sg_sq (s i)
    field_simp
    linear_combination (c_fold (θ i)) * this

private theorem c_vol_piece {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (s : Fin n → Bool) :
    volume (c_T v f ∩ univ.pi fun i => c_arc (s i)) ≤
      ENNReal.ofReal ((Real.pi / 2) ^ n * |(c_B v f).det|) * volume (c_Y v f s) := by
  have hmp : MeasurePreserving (fun (θ : Fin n → ℝ) i => c_fold (θ i))
      ((volume : Measure (Fin n → ℝ)).restrict (univ.pi fun i => c_arc (s i)))
      ((volume : Measure (Fin n → ℝ)).restrict
        (univ.pi fun _ => Icc (-(Real.pi / 2)) (Real.pi / 2))) := by
    rw [volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun i => c_fold_mp (s i)
  set T := toMeasurable volume (c_L v f s '' c_Y v f s) with hT
  calc volume (c_T v f ∩ univ.pi fun i => c_arc (s i))
      ≤ volume ((fun (θ : Fin n → ℝ) i => c_fold (θ i)) ⁻¹' T ∩
          univ.pi fun i => c_arc (s i)) := by
        refine measure_mono fun θ hθ => ⟨?_, hθ.2⟩
        exact subset_toMeasurable _ _ (c_T_sub v f s hθ.1 fun i => hθ.2 i (mem_univ i))
    _ = (volume.restrict (univ.pi fun i => c_arc (s i)))
          ((fun (θ : Fin n → ℝ) i => c_fold (θ i)) ⁻¹' T) := by
        rw [Measure.restrict_apply (hmp.measurable (measurableSet_toMeasurable _ _))]
    _ = _ := hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ ≤ volume T := Measure.restrict_apply_le _ _
    _ = volume (c_L v f s '' c_Y v f s) := measure_toMeasurable _
    _ = _ := by rw [Measure.addHaar_image_linearMap, c_L_det]

private theorem c_vol_T {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) :
    volume (c_T v f) ≤ ∑ s : Fin n → Bool,
      ENNReal.ofReal ((Real.pi / 2) ^ n * |(c_B v f).det|) * volume (c_Y v f s) := by
  classical
  have hsub : c_T v f ⊆ ⋃ s : Fin n → Bool, c_T v f ∩ univ.pi fun i => c_arc (s i) := by
    intro θ hθ
    refine mem_iUnion.2 ⟨fun i => decide (|θ i| ≤ Real.pi / 2), hθ, fun i _ => ?_⟩
    have h := hθ.2.1 i
    by_cases h1 : |θ i| ≤ Real.pi / 2
    · simpa [c_arc, h1] using abs_le.1 h1
    · simp only [h1, decide_false, c_arc, Bool.false_eq_true, ite_false]
      rcases lt_abs.1 (not_le.1 h1) with h2 | h2
      · exact Or.inr ⟨h2, h.2⟩
      · exact Or.inl ⟨h.1, by linarith⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun s _ => c_vol_piece v f s

/-- Step 1: the bound in terms of `y`. -/
private theorem c_step1 {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤) :
    (n.factorial : ℝ≥0∞) * 4 ^ n ≤ ∑ f : Fin n → ι, ∑ s : Fin n → Bool,
      ENNReal.ofReal |(c_B v f).det| * volume (c_Y v f s) := by
  have hpi := Real.pi_pos
  have h1 := torus_bound v hv
  have h2 : ∑ f : Fin n → ι, volume (c_T v f) ≤ ENNReal.ofReal (Real.pi / 2) ^ n *
      ∑ f : Fin n → ι, ∑ s : Fin n → Bool,
        ENNReal.ofReal |(c_B v f).det| * volume (c_Y v f s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => (c_vol_T v f).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), mul_assoc]
  have h3 := h1.trans h2
  have h4 : ENNReal.ofReal (2 * Real.pi) = 4 * ENNReal.ofReal (Real.pi / 2) := by
    rw [show (2 * Real.pi) = 4 * (Real.pi / 2) by ring, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h4, mul_pow, ← mul_assoc, mul_comm _ (ENNReal.ofReal (Real.pi / 2) ^ n)] at h3
  refine (ENNReal.mul_le_mul_iff_right ?_ ?_).1 h3
  · exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

end

section

open MeasureTheory Set
open scoped ENNReal

/-- The open corner simplex. -/
private def c_D (n : ℕ) : Set (Fin n → ℝ) := {a | (∀ i, 0 < a i) ∧ ∑ i, a i < 1}

private theorem c_vol_D (n : ℕ) : 1 ≤ (n.factorial : ℝ≥0∞) * volume (c_D n) := by
  classical
  have h0 := MeasureTheory.volume_sum_rpow_lt_one (Fin n) (le_refl (1 : ℝ))
  have hcov : {x : Fin n → ℝ | ∑ i, |x i| ^ (1 : ℝ) < 1} ⊆
      (⋃ s : Fin n → Bool, Matrix.toLin' (Matrix.diagonal fun i => c_sg (s i)) '' c_D n) ∪
        ⋃ i : Fin n, {x : Fin n → ℝ | x i = 0} := by
    intro x hx
    simp only [Real.rpow_one, mem_ofPred_eq] at hx
    by_cases h : ∃ i, x i = 0
    · exact Or.inr (mem_iUnion.2 h)
    · push Not at h
      refine Or.inl (mem_iUnion.2 ⟨fun i => decide (0 < x i), fun i => |x i|,
        ⟨fun i => abs_pos.2 (h i), hx⟩, ?_⟩)
      funext i
      rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      rcases lt_or_gt_of_ne (h i) with h1 | h1
      · simp [c_sg, not_lt.2 h1.le, abs_of_neg h1]
      · simp [c_sg, h1, abs_of_pos h1]
  have h1 : volume {x : Fin n → ℝ | ∑ i, |x i| ^ (1 : ℝ) < 1} ≤ 2 ^ n * volume (c_D n) := by
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    have h2 : volume (⋃ i : Fin n, {x : Fin n → ℝ | x i = 0}) = 0 :=
      measure_iUnion_null fun i => Measure.pi_hyperplane _ i 0
    rw [h2, add_zero]
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    have h3 : ∀ s : Fin n → Bool, volume
        (Matrix.toLin' (Matrix.diagonal fun i => c_sg (s i)) '' c_D n) = volume (c_D n) := by
      intro s
      rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_diagonal,
        Finset.abs_prod]
      simp [c_abs_sg]
    simp [h3]
  rw [h0] at h1
  have h4 : (n.factorial : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.Gamma (1 / 1 + 1)) ^
      Fintype.card (Fin n) / Real.Gamma (Fintype.card (Fin n) / 1 + 1)) = 2 ^ n := by
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have hG : Real.Gamma (1 / 1 + 1) = 1 := by
      have := Real.Gamma_nat_eq_factorial 1
      simpa using this
    rw [hG, Fintype.card_fin, div_one,
      Real.Gamma_nat_eq_factorial, mul_one, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hf.le, mul_div_cancel₀ _ hf.ne', ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have h5 : (2 : ℝ≥0∞) ^ n * 1 ≤ 2 ^ n * ((n.factorial : ℝ≥0∞) * volume (c_D n)) := by
    calc (2 : ℝ≥0∞) ^ n * 1 = _ := by rw [mul_one, ← h4]
      _ ≤ (n.factorial : ℝ≥0∞) * (2 ^ n * volume (c_D n)) := mul_le_mul_right h1 _
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h5

/-- Image of the open standard simplex `c_D n` under the signed tuple matrix (open when the tuple
is nonsingular). -/
private def c_S {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool) :
    Set (Fin n → ℝ) :=
  Matrix.toLin' (Matrix.diagonal (fun i => c_sg (s i)) * c_B v f).transpose '' c_D n

private theorem c_S_apply {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool)
    (a : Fin n → ℝ) : Matrix.toLin' (Matrix.diagonal (fun i => c_sg (s i)) * c_B v f).transpose a =
      ∑ i, (a i * c_sg (s i)) • v (f i) := by
  funext j
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply, Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul, c_B,
    Matrix.of_apply]
  ring

private theorem c_S_det {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool) :
    |(Matrix.diagonal (fun i => c_sg (s i)) * c_B v f).transpose.det| = |(c_B v f).det| := by
  rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal, abs_mul, Finset.abs_prod]
  simp [c_abs_sg]

private theorem c_vol_S {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool) :
    ENNReal.ofReal |(c_B v f).det| ≤ (n.factorial : ℝ≥0∞) * volume (c_S v f s) := by
  rw [c_S, Measure.addHaar_image_linearMap, LinearMap.det_toLin', c_S_det]
  calc ENNReal.ofReal |(c_B v f).det| = ENNReal.ofReal |(c_B v f).det| * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal |(c_B v f).det| * ((n.factorial : ℝ≥0∞) * volume (c_D n)) := by
        gcongr; exact c_vol_D n
    _ = _ := by ring

private theorem c_measurableSet_S {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (s : Fin n → Bool) (hd : (c_B v f).det ≠ 0) : MeasurableSet (c_S v f s) := by
  have hdet : (Matrix.diagonal (fun i => c_sg (s i)) * c_B v f).transpose.det ≠ 0 := by
    rw [← abs_ne_zero, c_S_det, abs_ne_zero]; exact hd
  have hinj : Function.Injective
      (Matrix.toLin' (Matrix.diagonal (fun i => c_sg (s i)) * c_B v f).transpose) := by
    intro a b hab
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hab
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)) hab
  have hc := LinearMap.continuous_of_finiteDimensional
    (Matrix.toLin' (Matrix.diagonal (fun i => c_sg (s i)) * c_B v f).transpose)
  refine (hc.measurableEmbedding hinj).measurableSet_image' ?_
  have h1 : MeasurableSet {a : Fin n → ℝ | ∑ i, a i < 1} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h2 : ∀ i, MeasurableSet {a : Fin n → ℝ | 0 < a i} := fun i =>
    measurableSet_lt measurable_const (by fun_prop)
  convert (MeasurableSet.iInter h2).inter h1 using 1
  ext a
  simp [c_D]

end

section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- The coincidences excluded for generic `y`. -/
private def c_bad {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι) (s : Fin n → Bool) (j : ι)
    (b : Bool) : Set (Fin n → ℝ) :=
  {y | (c_B v f).det ≠ 0 ∧ j ∉ range f ∧ (∀ i, |v i ⬝ᵥ y| ≤ 1) ∧
    v j ⬝ᵥ c_x v f s y = c_sg b * lam (v j ⬝ᵥ y)}

private theorem c_bad_null {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ)
    (hne : ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) (f : Fin n → ι) (s : Fin n → Bool) (j : ι)
    (b : Bool) : volume (c_bad v f s j b) = 0 := by
  by_cases hd : (c_B v f).det ≠ 0
  swap
  · refine measure_mono_null (fun y hy => (hd hy.1).elim) (measure_empty (μ := volume))
  by_cases hj : j ∉ range f
  swap
  · refine measure_mono_null (fun y hy => (hj hy.2.1).elim) (measure_empty (μ := volume))
  have hu := isUnit_iff_ne_zero.2 hd
  set c : Fin n → ℝ := Matrix.vecMul (v j) (c_B v f)⁻¹ with hc
  have hcv : v j = ∑ k, c k • v (f k) := by
    have h1 : Matrix.vecMul c (c_B v f) = v j := by
      rw [hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    rw [← h1]
    funext a
    simp [Matrix.vecMul, dotProduct, c_B]
  have hw : ∀ e : Fin n → ℝ, ∃ d, ∀ l, v (f l) ⬝ᵥ d = e l := by
    intro e
    refine ⟨(c_B v f)⁻¹.mulVec e, fun l => ?_⟩
    have h1 : (c_B v f).mulVec ((c_B v f)⁻¹.mulVec e) = e := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    exact congrFun h1 l
  refine measure_mono_null ?_ (c_null_eq (fun k => v (f k)) hw (v j)
    (fun k => hne j (f k) fun h => hj ⟨k, h.symm⟩) c hcv
    (fun k => c_sg b * c_sg (s k) * c k) fun k => by rw [abs_mul, abs_mul, c_abs_sg, c_abs_sg,
      one_mul, one_mul])
  rintro y ⟨-, -, hy, he⟩
  refine ⟨hy j, fun k => hy _, ?_⟩
  have h1 : v j ⬝ᵥ c_x v f s y = ∑ k, c k * (c_sg (s k) * lam (v (f k) ⬝ᵥ y)) := by
    conv_lhs => rw [hcv]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_dotProduct, smul_eq_mul, c_x_spec v f s hd]
  have h2 := c_sg_sq b
  calc lam (v j ⬝ᵥ y) = c_sg b * (c_sg b * lam (v j ⬝ᵥ y)) := by
        linear_combination (-lam (v j ⬝ᵥ y)) * h2
    _ = _ := by
        rw [← he, h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

private theorem c_inj {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (hd : (c_B v f).det ≠ 0) : Function.Injective f := by
  intro i k h
  by_contra hik
  refine hd (Matrix.det_zero_of_row_eq hik ?_)
  funext a
  simp [c_B, h]

private theorem c_coef {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (f : Fin n → ι)
    (hd : (c_B v f).det ≠ 0) {a b : Fin n → ℝ}
    (h : ∑ i, a i • v (f i) = ∑ i, b i • v (f i)) : a = b := by
  have key : ∀ c : Fin n → ℝ, ∑ i, c i • v (f i) = Matrix.vecMul c (c_B v f) := by
    intro c
    funext x
    simp [Matrix.vecMul, dotProduct, c_B]
  rw [key, key] at h
  have h1 := congrArg (fun z => Matrix.vecMul z (c_B v f)⁻¹) h
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)] using h1

private theorem c_same_x {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) {f f' : Fin n → ι}
    {s s' : Fin n → Bool} (hd : (c_B v f).det ≠ 0) (hd' : (c_B v f').det ≠ 0)
    {y p : Fin n → ℝ} (hy : y ∈ c_Y v f s) (hy' : y ∈ c_Y v f' s') (hp : p ∈ c_S v f s)
    (hp' : p ∈ c_S v f' s') : c_x v f s y = c_x v f' s' y := by
  have half : ∀ (g g' : Fin n → ι) (t t' : Fin n → Bool), (c_B v g).det ≠ 0 →
      y ∈ c_Y v g' t' → p ∈ c_S v g t →
      p ⬝ᵥ c_x v g' t' y ≤ p ⬝ᵥ c_x v g t y ∧
      (p ⬝ᵥ c_x v g' t' y = p ⬝ᵥ c_x v g t y → c_x v g t y = c_x v g' t' y) := by
    rintro g g' t t' hg hY ⟨a, ⟨ha, -⟩, rfl⟩
    rw [c_S_apply]
    have e1 : ∀ x, (∑ i, (a i * c_sg (t i)) • v (g i)) ⬝ᵥ x =
        ∑ i, a i * (c_sg (t i) * (v (g i) ⬝ᵥ x)) := by
      intro x
      rw [sum_dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul, mul_assoc]
    rw [e1, e1]
    have e2 : ∀ i, c_sg (t i) * (v (g i) ⬝ᵥ c_x v g t y) = lam (v (g i) ⬝ᵥ y) := by
      intro i
      rw [c_x_spec v g t hg, ← mul_assoc, c_sg_sq, one_mul]
    have e3 : ∀ i, c_sg (t i) * (v (g i) ⬝ᵥ c_x v g' t' y) ≤ lam (v (g i) ⬝ᵥ y) := by
      intro i
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, c_abs_sg, one_mul]
      exact (hY (g i)).2
    have e4 : ∀ i ∈ Finset.univ, a i * (c_sg (t i) * (v (g i) ⬝ᵥ c_x v g' t' y)) ≤
        a i * (c_sg (t i) * (v (g i) ⬝ᵥ c_x v g t y)) := by
      intro i _
      rw [e2]
      exact mul_le_mul_of_nonneg_left (e3 i) (ha i).le
    refine ⟨Finset.sum_le_sum e4, fun h => ?_⟩
    have h1 := (Finset.sum_eq_sum_iff_of_le e4).1 h
    refine c_x_unique v g hg fun i => ?_
    have h2 := mul_left_cancel₀ (ha i).ne' (h1 i (Finset.mem_univ i))
    have h3 := congrArg (fun r => c_sg (t i) * r) h2
    simp only [← mul_assoc, c_sg_sq, one_mul] at h3
    exact h3.symm
  have h1 := half f f' s s' hd hy' hp
  have h2 := half f' f s' s hd' hy hp'
  exact h1.2 (le_antisymm h1.1 h2.1)

private theorem c_perm {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) {f f' : Fin n → ι}
    {s s' : Fin n → Bool} (hd : (c_B v f).det ≠ 0) (hd' : (c_B v f').det ≠ 0)
    {y p : Fin n → ℝ} (hgen : ∀ (g : Fin n → ι) t j b, y ∉ c_bad v g t j b)
    (hy : y ∈ c_Y v f s) (hy' : y ∈ c_Y v f' s') (hp : p ∈ c_S v f s)
    (hp' : p ∈ c_S v f' s') : ∃ π : Equiv.Perm (Fin n), f' = f ∘ π := by
  have hx := c_same_x v hd hd' hy hy' hp hp'
  have h1 : ∀ i, ∃ k, f k = f' i := by
    intro i
    by_contra hi
    refine hgen f s (f' i) (s' i) ⟨hd, hi, fun j => (hy j).1, ?_⟩
    rw [hx, c_x_spec v f' s' hd']
  choose π hπ using h1
  have hinj : Function.Injective π := by
    intro i k h
    exact c_inj v f' hd' (by rw [← hπ, ← hπ, h])
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), funext fun i => (hπ i).symm⟩

private theorem c_sign {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) {f : Fin n → ι}
    {s s' : Fin n → Bool} (hd : (c_B v f).det ≠ 0) {p : Fin n → ℝ} (hp : p ∈ c_S v f s)
    (hp' : p ∈ c_S v f s') : s = s' := by
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hp
  obtain ⟨b, ⟨hb, -⟩, h⟩ := hp'
  rw [c_S_apply, c_S_apply] at h
  have h1 := c_coef v f hd h
  funext i
  have h2 := congrFun h1 i
  have ha' := ha i
  have hb' := hb i
  cases hs : s i <;> cases hs' : s' i <;> simp only [hs, hs', c_sg] at h2 ⊢ <;> norm_num at h2 <;>
    linarith

/-- The product cell of a tuple and a sign pattern. -/
private def c_A {n : ℕ} {ι : Type*} (v : ι → Fin n → ℝ) (q : (Fin n → ι) × (Fin n → Bool)) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {r | (c_B v q.1).det ≠ 0 ∧ r.1 ∈ c_S v q.1 q.2 ∧ r.2 ∈ c_Y v q.1 q.2}

private theorem c_measurableSet_A {n : ℕ} {ι : Type*} [Countable ι] (v : ι → Fin n → ℝ)
    (q : (Fin n → ι) × (Fin n → Bool)) : MeasurableSet (c_A v q) := by
  by_cases hd : (c_B v q.1).det ≠ 0
  · have h := (c_measurableSet_S v q.1 q.2 hd).prod (c_measurableSet_Y v q.1 q.2)
    convert h using 1
    ext r
    simp [c_A, hd]
  · convert MeasurableSet.empty using 1
    ext r
    simp only [c_A, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hd h.1

private theorem c_count {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (r : (Fin n → ℝ) × (Fin n → ℝ)) (hgen : ∀ (g : Fin n → ι) t j b, r.2 ∉ c_bad v g t j b) :
    ∑ q, (c_A v q).indicator (fun _ => (1 : ℝ≥0∞)) r ≤
      (n.factorial : ℝ≥0∞) * (⋃ q, c_A v q).indicator (fun _ => (1 : ℝ≥0∞)) r := by
  classical
  by_cases h : ∃ q, r ∈ c_A v q
  swap
  · have h1 : ∀ q, (c_A v q).indicator (fun _ => (1 : ℝ≥0∞)) r = 0 := fun q =>
      indicator_of_notMem (fun hq => h ⟨q, hq⟩) _
    simp [h1]
  obtain ⟨q₀, hq₀⟩ := h
  rw [indicator_of_mem (mem_iUnion.2 ⟨q₀, hq₀⟩), mul_one]
  simp only [indicator_apply]
  rw [Finset.sum_boole]
  have hπ : ∀ q, r ∈ c_A v q → ∃ π : Equiv.Perm (Fin n), q.1 = q₀.1 ∘ π := fun q hq =>
    c_perm v hq₀.1 hq.1 hgen hq₀.2.2 hq.2.2 hq₀.2.1 hq.2.1
  let F : ((Fin n → ι) × (Fin n → Bool)) → Equiv.Perm (Fin n) := fun q =>
    if h : r ∈ c_A v q then (hπ q h).choose else 1
  have hF : ∀ q, r ∈ c_A v q → q.1 = q₀.1 ∘ F q := by
    intro q hq
    have := (hπ q hq).choose_spec
    simpa only [F, dite_eq_left hq] using this
  have hcard : (Finset.univ.filter fun q => r ∈ c_A v q).card ≤
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    refine Finset.card_le_card_of_injOn F (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro q hq q' hq' hqq
    have h1 : r ∈ c_A v q := by simpa using hq
    have h2 : r ∈ c_A v q' := by simpa using hq'
    have h3 : q.1 = q'.1 := by rw [hF q h1, hF q' h2, hqq]
    refine Prod.ext h3 ?_
    have h4 := h2.2.1
    rw [← h3] at h4
    exact c_sign v h1.1 h1.2.1 h4
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
  exact_mod_cast hcard

private theorem c_coord {n : ℕ} {ι : Type*} [Finite ι] (v : ι → Fin n → ℝ)
    (hv : Submodule.span ℝ (range v) = ⊤)
    (hne : ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) :
    (4 : ℝ≥0∞) ^ n ≤ (n.factorial : ℝ≥0∞) * volume (⋃ q, c_A v q) := by
  have := Fintype.ofFinite ι
  have hfac : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hm := c_measurableSet_A v
  have h1 : (n.factorial : ℝ≥0∞) * 4 ^ n ≤ ∑ q, (n.factorial : ℝ≥0∞) * volume (c_A v q) := by
    refine (c_step1 v hv).trans ?_
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hd : (c_B v q.1).det ≠ 0
    · have h2 : c_A v q = c_S v q.1 q.2 ×ˢ c_Y v q.1 q.2 := by
        ext r
        simp [c_A, hd]
      rw [h2, Measure.volume_eq_prod, Measure.prod_prod, ← mul_assoc]
      exact mul_le_mul_left (c_vol_S v q.1 q.2) _
    · push Not at hd
      simp [hd]
  have hae : ∀ᵐ r : (Fin n → ℝ) × (Fin n → ℝ), ∀ (g : Fin n → ι) t j b,
      r.2 ∉ c_bad v g t j b := by
    have h2 : ∀ᵐ y : Fin n → ℝ, ∀ (g : Fin n → ι) t j b, y ∉ c_bad v g t j b := by
      simp only [ae_all_iff]
      intro g t j b
      exact measure_eq_zero_iff_ae_notMem.1 (c_bad_null v hne g t j b)
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae h2
  have h3 : ∑ q, volume (c_A v q) ≤ (n.factorial : ℝ≥0∞) * volume (⋃ q, c_A v q) := by
    calc ∑ q, volume (c_A v q) = ∑ q, ∫⁻ r, (c_A v q).indicator (fun _ => (1 : ℝ≥0∞)) r := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [lintegral_indicator_const (hm q), one_mul]
      _ = ∫⁻ r, ∑ q, (c_A v q).indicator (fun _ => (1 : ℝ≥0∞)) r := by
          rw [lintegral_finsetSum]
          exact fun q _ => measurable_const.indicator (hm q)
      _ ≤ ∫⁻ r, (n.factorial : ℝ≥0∞) * (⋃ q, c_A v q).indicator (fun _ => (1 : ℝ≥0∞)) r :=
          lintegral_mono_ae (hae.mono fun r hr => c_count v r hr)
      _ = _ := by
          rw [lintegral_const_mul _ (measurable_const.indicator (MeasurableSet.iUnion hm)),
            lintegral_indicator_const (MeasurableSet.iUnion hm), one_mul]
  rw [← Finset.mul_sum] at h1
  exact (ENNReal.mul_le_mul_iff_right hfac (ENNReal.natCast_ne_top _)).1
    (h1.trans (mul_le_mul_right h3 _))

private theorem c_inner {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

private theorem finite_bound {n : ℕ} (_hn : 0 < n) {ι : Type*} [Finite ι]
    (v : ι → EuclideanSpace ℝ (Fin n)) (hv : Submodule.span ℝ (range v) = ⊤)
    (hne : ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)), MeasurableSet S ∧ S ⊆ Cfin v ∧
      (4 : ℝ≥0∞) ^ n ≤ n.factorial * volume S := by
  set w : ι → Fin n → ℝ := fun i => (v i).ofLp with hw
  have hw1 : Submodule.span ℝ (range w) = ⊤ := by
    have h1 : range w = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) '' range v := by
      rw [← range_comp]; rfl
    rw [h1, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, hv, Submodule.map_top,
      LinearEquiv.range]
  have hw2 : ∀ i j, i ≠ j → w i ≠ w j ∧ w i ≠ -w j := by
    intro i j hij
    refine ⟨fun h => (hne i j hij).1 (WithLp.ofLp_injective 2 h), fun h => (hne i j hij).2 ?_⟩
    exact WithLp.ofLp_injective 2 (by rw [WithLp.ofLp_neg]; exact h)
  have hmp : MeasurePreserving (Prod.map (WithLp.ofLp (p := 2) (V := Fin n → ℝ))
      (WithLp.ofLp (p := 2) (V := Fin n → ℝ))) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_ofLp (Fin n)).prod (PiLp.volume_preserving_ofLp (Fin n))
  have hmeas : MeasurableSet (⋃ q, c_A w q) := MeasurableSet.iUnion (c_measurableSet_A w)
  refine ⟨_ ⁻¹' (⋃ q, c_A w q), hmp.measurable hmeas, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hd, ⟨a, ⟨ha, ha1⟩, hp⟩, hy⟩ := mem_iUnion.1 hr
    rw [c_S_apply] at hp
    refine ⟨q.1, fun i => c_sg (q.2 i), WithLp.toLp 2 (c_x w q.1 q.2 r.2.ofLp), a,
      fun i => c_sg_cases _, fun i => (ha i).le, ha1.le, ?_, fun i => ?_, fun j => ?_⟩
    · apply WithLp.ofLp_injective 2
      have h1 : r.1.ofLp = ∑ i, (a i * c_sg (q.2 i)) • w (q.1 i) := hp.symm
      rw [h1, WithLp.ofLp_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [WithLp.ofLp_smul, WithLp.ofLp_smul, smul_smul]
    · rw [real_inner_smul_left, c_inner, c_inner]
      have h1 := c_x_spec w q.1 q.2 hd r.2.ofLp i
      change c_sg (q.2 i) * (w (q.1 i) ⬝ᵥ c_x w q.1 q.2 r.2.ofLp) = lam (w (q.1 i) ⬝ᵥ r.2.ofLp)
      rw [h1, ← mul_assoc, c_sg_sq, one_mul]
    · rw [c_inner, c_inner]
      exact hy j
  · rw [hmp.measure_preimage hmeas.nullMeasurableSet]
    exact c_coord w hw1 hw2

end

end

section

/-! ### Passage to the limit -/

section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Parameters `(y, x, u, a)` of the reached pairs, with constraints from `D`. -/
private def d_Q {n : ℕ} (K D : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      (Fin n → EuclideanSpace ℝ (Fin n)) × (Fin n → ℝ)) :=
  {q | (∀ i, q.2.2.1 i ∈ K) ∧ (∀ i, 0 ≤ q.2.2.2 i) ∧ ∑ i, q.2.2.2 i ≤ 1 ∧
    (∀ i, ⟪q.2.2.1 i, q.2.1⟫ = lam ⟪q.2.2.1 i, q.1⟫) ∧
    ∀ v ∈ D, |⟪v, q.1⟫| ≤ 1 ∧ |⟪v, q.2.1⟫| ≤ lam ⟪v, q.1⟫}

/-- The map sending parameters to the pair `(p, y)`. -/
private def d_pi {n : ℕ} (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      (Fin n → EuclideanSpace ℝ (Fin n)) × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (∑ i, q.2.2.2 i • q.2.2.1 i, q.1)

private theorem d_pi_cont {n : ℕ} : Continuous (d_pi (n := n)) := by
  unfold d_pi
  fun_prop

private theorem d_Q_closed {n : ℕ} (K D : Set (EuclideanSpace ℝ (Fin n))) (hc : IsClosed K) :
    IsClosed (d_Q K D) := by
  have hl := continuous_lam
  have e : d_Q K D = (⋂ i, {q | q.2.2.1 i ∈ K}) ∩ (⋂ i, {q | 0 ≤ q.2.2.2 i}) ∩
      {q | ∑ i, q.2.2.2 i ≤ 1} ∩ (⋂ i, {q | ⟪q.2.2.1 i, q.2.1⟫ = lam ⟪q.2.2.1 i, q.1⟫}) ∩
      (⋂ v ∈ D, {q | |⟪v, q.1⟫| ≤ 1} ∩ {q | |⟪v, q.2.1⟫| ≤ lam ⟪v, q.1⟫}) := by
    ext q
    simp only [d_Q, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    tauto
  rw [e]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun i => hc.preimage (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  · refine isClosed_biInter fun v _ => IsClosed.inter ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)

private theorem d_lam_bdd : ∃ L, 0 ≤ L ∧ ∀ t, |t| ≤ 1 → lam t ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
    continuous_lam.continuousOn
  exact ⟨max L 0, le_max_right _ _, fun t ht =>
    (hL ⟨t, abs_le.1 ht, rfl⟩).trans (le_max_left _ _)⟩

private theorem d_span_bound {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (hD : Submodule.span ℝ D = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 ≤ b → ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ v ∈ D, |⟪v, x⟫| ≤ b) → ‖x‖ ≤ C * b := by
  have hfg : (Submodule.span ℝ D).FG := by rw [hD]; exact Module.Finite.fg_top
  obtain ⟨s, hsD, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset D).1 hfg
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (s → ℝ) :=
    LinearMap.pi fun v => (innerSL ℝ (v : EuclideanSpace ℝ (Fin n))).toLinearMap
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∀ v ∈ s, ⟪v, x⟫ = 0 := fun v hv => congrFun hx ⟨v, hv⟩
    have h2 : x ∈ Submodule.span ℝ (s : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← hs, hD]; trivial
    have h3 : ∀ z ∈ Submodule.span ℝ (s : Set (EuclideanSpace ℝ (Fin n))), ⟪z, x⟫ = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem v hv => exact h1 v hv
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
    exact inner_self_eq_zero.1 (h3 x h2)
  obtain ⟨C, _, hC⟩ := T.exists_antilipschitzWith hT
  refine ⟨C, C.2, fun b hb x hx => ?_⟩
  have h1 := hC.le_mul_dist x 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.2)
  rw [pi_norm_le_iff_of_nonneg hb]
  exact fun v => hx v (hsD v.2)

private theorem d_Q_compact {n : ℕ} (K D : Set (EuclideanSpace ℝ (Fin n))) (hc : IsCompact K)
    (hD : Submodule.span ℝ D = ⊤) : IsCompact (d_Q K D) := by
  obtain ⟨C, hC0, hC⟩ := d_span_bound D hD
  obtain ⟨L, hL0, hL⟩ := d_lam_bdd
  have hB : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (C * 1) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (C * L) ×ˢ
      (Set.univ.pi fun _ : Fin n => K) ×ˢ (Set.univ.pi fun _ : Fin n => Icc (0 : ℝ) 1)) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => hc).prod (isCompact_univ_pi fun _ => isCompact_Icc)))
  refine hB.of_isClosed_subset (d_Q_closed K D hc.isClosed) ?_
  rintro ⟨y, x, u, a⟩ ⟨h1, h2, h3, h4, h5⟩
  simp only at h1 h2 h3 h4 h5
  refine ⟨?_, ?_, fun i _ => h1 i, fun i _ => ⟨h2 i, ?_⟩⟩
  · rw [mem_closedBall_zero_iff]
    exact hC 1 zero_le_one y fun v hv => (h5 v hv).1
  · rw [mem_closedBall_zero_iff]
    exact hC L hL0 x fun v hv => (h5 v hv).2.trans (hL _ (h5 v hv).1)
  · exact (Finset.single_le_sum (fun j _ => h2 j) (Finset.mem_univ i)).trans h3

private theorem d_CK_eq {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hs : MetaMathlibExt.IsOriginSymmetric K) : CK K = d_pi '' d_Q K K := by
  ext ⟨p, y⟩
  constructor
  · rintro ⟨hy, x, u, a, h1, h2, h3, h4, h5, h6⟩
    refine ⟨(y, x, u, a), ⟨h1, h2, h3, h5, fun v hv => ⟨?_, ?_⟩⟩, ?_⟩
    · have hv' := (hs v).1 hv
      have e1 := hy v hv
      have e2 := hy (-v) hv'
      rw [inner_neg_left] at e2
      exact abs_le.2 ⟨by linarith, e1⟩
    · have hv' := (hs v).1 hv
      have e1 := h6 v hv
      have e2 := h6 (-v) hv'
      simp only [inner_neg_left, lam_neg] at e1 e2
      exact abs_le.2 ⟨by simpa using by linarith, by simpa using e1⟩
    · exact Prod.ext h4.symm rfl
  · rintro ⟨⟨y', x, u, a⟩, ⟨h1, h2, h3, h5, h6⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨fun v hv => (abs_le.1 (h6 v hv).1).2, x, u, a, h1, h2, h3, rfl, h5,
      fun v hv => (abs_le.1 (h6 v hv).2).2⟩

private theorem d_span_of_int {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (h0 : 0 ∈ interior K)
    (D : Set (EuclideanSpace ℝ (Fin n))) (hD : K ⊆ closure D) : Submodule.span ℝ D = ⊤ := by
  have hcl : IsClosed (Submodule.span ℝ D : Set (EuclideanSpace ℝ (Fin n))) :=
    Submodule.isClosed_of_finiteDimensional _
  have h1 : K ⊆ Submodule.span ℝ D :=
    hD.trans (closure_minimal Submodule.subset_span hcl)
  exact Submodule.eq_top_of_nonempty_interior' _ ⟨0, interior_mono h1 h0⟩

private theorem d_exists_dense {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (h0 : 0 ∈ interior K) :
    ∃ d : ℕ → EuclideanSpace ℝ (Fin n), (∀ i, d i ∈ K) ∧ K ⊆ closure (range d) := by
  have : Nonempty K := ⟨⟨0, interior_subset h0⟩⟩
  refine ⟨fun i => (TopologicalSpace.denseSeq K i : EuclideanSpace ℝ (Fin n)),
    fun i => (TopologicalSpace.denseSeq K i).2, fun x hx => ?_⟩
  have h1 := TopologicalSpace.denseRange_denseSeq K ⟨x, hx⟩
  have h2 := image_closure_subset_closure_image continuous_subtype_val
    (mem_image_of_mem Subtype.val h1)
  rwa [← range_comp] at h2

/-- One index for each `±` class among the first `m + 1` terms. -/
private def d_idx {n : ℕ} (d : ℕ → EuclideanSpace ℝ (Fin n)) (m : ℕ) : Type :=
  {i : Fin (m + 1) // ∀ k : Fin (m + 1), k < i → d i ≠ d k ∧ d i ≠ -d k}

private theorem d_cover {n : ℕ} (d : ℕ → EuclideanSpace ℝ (Fin n)) (m : ℕ) (j : ℕ) (hj : j ≤ m) :
    ∃ i : d_idx d m, d j = d i.1 ∨ d j = -d i.1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : ∀ k : Fin (m + 1), k < (⟨j, by omega⟩ : Fin (m + 1)) → d j ≠ d k ∧ d j ≠ -d k
    · exact ⟨⟨⟨j, by omega⟩, h⟩, Or.inl rfl⟩
    · push Not at h
      obtain ⟨k, hk, hk'⟩ := h
      obtain ⟨i, hi⟩ := ih k hk (by omega)
      by_cases e : d j = d k
      · exact ⟨i, by rw [e]; exact hi⟩
      · refine ⟨i, ?_⟩
        rw [hk' e]
        rcases hi with hi | hi
        · exact Or.inr (by rw [hi])
        · exact Or.inl (by rw [hi, neg_neg])

private theorem d_step {n : ℕ} (hn : 0 < n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hs : MetaMathlibExt.IsOriginSymmetric K) (d : ℕ → EuclideanSpace ℝ (Fin n))
    (hd : ∀ i, d i ∈ K) (m : ℕ) (hsp : Submodule.span ℝ (d '' Iic m) = ⊤) :
    (4 : ℝ≥0∞) ^ n ≤ n.factorial * volume (d_pi '' d_Q K (d '' Iic m)) := by
  classical
  have : Fintype (d_idx d m) := by unfold d_idx; infer_instance
  have h1 : Submodule.span ℝ (range fun i : d_idx d m => d i.1) = ⊤ := by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨i, hi | hi⟩ := d_cover d m j hj
    · rw [hi]; exact Submodule.subset_span ⟨i, rfl⟩
    · rw [hi]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : ∀ i j : d_idx d m, i ≠ j → d i.1 ≠ d j.1 ∧ d i.1 ≠ -d j.1 := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · have := j.2 i.1 h
      exact ⟨fun e => this.1 e.symm, fun e => this.2 (by rw [e, neg_neg])⟩
    · exact absurd (Subtype.ext h) hij
    · exact i.2 j.1 h
  obtain ⟨S, _, hS, h4⟩ := finite_bound hn (fun i : d_idx d m => d i.1) h1 h2
  refine h4.trans (mul_le_mul_right (measure_mono (hS.trans ?_)) _)
  rintro ⟨p, y⟩ ⟨f, s, x, a, q1, q2, q3, q4, q5, q6⟩
  refine ⟨(y, x, fun i => s i • d (f i).1, a), ⟨?_, q2, q3, ?_, ?_⟩, Prod.ext q4.symm rfl⟩
  · intro i
    rcases q1 i with e | e
    · simpa [e] using hd _
    · simpa [e] using (hs _).1 (hd _)
  · intro i
    have := q5 i
    simp only at this ⊢
    rw [this]
    rcases q1 i with e | e
    · simp [e]
    · simp [e, inner_neg_left, lam_neg]
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨i, hi | hi⟩ := d_cover d m j hj
    · simp only [hi]; exact q6 i
    · simp only [hi, inner_neg_left, lam_neg, abs_neg]; exact q6 i

private theorem d_inter {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hc : IsCompact K)
    (d : ℕ → EuclideanSpace ℝ (Fin n)) (hK : K ⊆ closure (range d))
    (m : ℕ) (hsp : Submodule.span ℝ (d '' Iic m) = ⊤) :
    ⋂ k, d_pi '' d_Q K (d '' Iic (m + k)) ⊆ d_pi '' d_Q K K := by
  intro q hq
  rw [mem_iInter] at hq
  have hanti : ∀ k l, k ≤ l → d_Q K (d '' Iic (m + l)) ⊆ d_Q K (d '' Iic (m + k)) := by
    rintro k l hkl z ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun v hv => h5 v (image_mono ?_ hv)⟩
    exact Iic_subset_Iic.2 (by omega)
  have hspk : ∀ k, Submodule.span ℝ (d '' Iic (m + k)) = ⊤ := by
    intro k
    rw [eq_top_iff, ← hsp]
    exact Submodule.span_mono (image_mono (Iic_subset_Iic.2 (by omega)))
  have hcl : IsClosed (d_pi (n := n) ⁻¹' {q}) := isClosed_singleton.preimage d_pi_cont
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => d_Q K (d '' Iic (m + k)) ∩ d_pi ⁻¹' {q})
    (fun k => inter_subset_inter_left _ (hanti k (k + 1) (by omega)))
    (fun k => by obtain ⟨z, hz, hz'⟩ := hq k; exact ⟨z, hz, hz'⟩)
    ((d_Q_compact K _ hc (hspk 0)).inter_right hcl)
    (fun k => (d_Q_closed K _ hc.isClosed).inter hcl)
  obtain ⟨z, hz⟩ := hne
  rw [mem_iInter] at hz
  refine ⟨z, ?_, (hz 0).2⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := (hz 0).1
  refine ⟨h1, h2, h3, h4, fun v hv => ?_⟩
  have hl := continuous_lam
  have c1 : Continuous fun v : EuclideanSpace ℝ (Fin n) => |⟪v, z.1⟫| := by fun_prop
  have c2 : Continuous fun v : EuclideanSpace ℝ (Fin n) => |⟪v, z.2.1⟫| := by fun_prop
  have c3 : Continuous fun v : EuclideanSpace ℝ (Fin n) => lam ⟪v, z.1⟫ := by fun_prop
  have hcl2 : IsClosed {v : EuclideanSpace ℝ (Fin n) |
      |⟪v, z.1⟫| ≤ 1 ∧ |⟪v, z.2.1⟫| ≤ lam ⟪v, z.1⟫} :=
    (isClosed_le c1 continuous_const).inter (isClosed_le c2 c3)
  refine closure_minimal ?_ hcl2 (hK hv)
  rintro _ ⟨j, rfl⟩
  obtain ⟨-, -, -, -, h5⟩ := (hz j).1
  exact h5 _ ⟨j, by simp, rfl⟩

private theorem d_exists_m {n : ℕ} (d : ℕ → EuclideanSpace ℝ (Fin n))
    (h : Submodule.span ℝ (range d) = ⊤) : ∃ m, Submodule.span ℝ (d '' Iic m) = ⊤ := by
  have hfg : (Submodule.span ℝ (range d)).FG := by rw [h]; exact Module.Finite.fg_top
  obtain ⟨s, hsD, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  choose! g hg using fun v (hv : v ∈ s) => hsD hv
  refine ⟨s.sup g, ?_⟩
  rw [eq_top_iff, ← h, hs, Submodule.span_le]
  intro v hv
  exact Submodule.subset_span ⟨g v, Finset.le_sup (f := g) hv, hg v hv⟩

private theorem body_bound {n : ℕ} (hn : 0 < n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (_hK : Convex ℝ K)
    (hc : IsCompact K) (h0 : 0 ∈ interior K) (hs : MetaMathlibExt.IsOriginSymmetric K) :
    (4 : ℝ≥0∞) ^ n ≤ n.factorial * volume (CK K) := by
  obtain ⟨d, hd, hdK⟩ := d_exists_dense K h0
  obtain ⟨m, hm⟩ := d_exists_m d (d_span_of_int K h0 _ hdK)
  have hspk : ∀ k, Submodule.span ℝ (d '' Iic (m + k)) = ⊤ := by
    intro k
    rw [eq_top_iff, ← hm]
    exact Submodule.span_mono (image_mono (Iic_subset_Iic.2 (by omega)))
  have hcpt : ∀ k, IsCompact (d_pi '' d_Q K (d '' Iic (m + k))) := fun k =>
    (d_Q_compact K _ hc (hspk k)).image d_pi_cont
  have hanti : Antitone fun k => d_pi '' d_Q K (d '' Iic (m + k)) := by
    intro k l hkl
    refine image_mono ?_
    rintro z ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun v hv => h5 v (image_mono ?_ hv)⟩
    exact Iic_subset_Iic.2 (by omega)
  have hlim := tendsto_measure_iInter_atTop (μ := volume)
    (fun k => (hcpt k).measurableSet.nullMeasurableSet) hanti ⟨0, (hcpt 0).measure_lt_top.ne⟩
  have hlim2 := ENNReal.Tendsto.const_mul (a := (n.factorial : ℝ≥0∞)) hlim
    (Or.inr (ENNReal.natCast_ne_top _))
  refine (ge_of_tendsto' hlim2 fun k => d_step hn K hs d hd _ (hspk k)).trans ?_
  rw [d_CK_eq K hs]
  exact mul_le_mul_right (measure_mono (d_inter K hc d hdK m hm)) _

private theorem d_polar_props {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hc : IsCompact K) :
    IsClosed (MetaMathlibExt.polarSet K) ∧ Convex ℝ (MetaMathlibExt.polarSet K) ∧
      (interior (MetaMathlibExt.polarSet K)).Nonempty := by
  have e : MetaMathlibExt.polarSet K = ⋂ x ∈ K, {y | ⟪x, y⟫ ≤ 1} := by
    ext y; simp [MetaMathlibExt.polarSet]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) (by fun_prop)
  · intro y hy z hz a b ha hb hab x hx
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have := hy x hx
    have := hz x hx
    nlinarith
  · obtain ⟨R, hR0, hR⟩ := hc.isBounded.subset_closedBall_lt 0 0
    refine ⟨0, mem_interior.2 ⟨Metric.ball 0 R⁻¹, fun y hy x hx => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (inv_pos.2 hR0)⟩⟩
    have h1 := mem_closedBall_zero_iff.1 (hR hx)
    have h2 := mem_ball_zero_iff.1 hy
    calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ R * R⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hR0.ne'

private theorem d_CK_sub {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hK : Convex ℝ K)
    (h0 : 0 ∈ K) : CK K ⊆ K ×ˢ MetaMathlibExt.polarSet K := by
  rintro ⟨p, y⟩ ⟨hy, x, u, a, h1, h2, h3, h4, -, -⟩
  refine ⟨?_, hy⟩
  simp only at h4 ⊢
  rw [h4]
  have := hK.sum_mem (t := (Finset.univ : Finset (Option (Fin n))))
    (w := fun o => o.elim (1 - ∑ i, a i) a) (z := fun o => o.elim 0 u) ?_ ?_ ?_
  · simpa [Fintype.sum_option] using this
  · rintro (_ | i) _
    · simpa using h3
    · exact h2 i
  · simp [Fintype.sum_option]
  · rintro (_ | i) _
    · exact h0
    · exact h1 i

private theorem mem_CK_of_eq {n : ℕ} (hn : 0 < n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : Convex ℝ K)
    (hc : IsCompact K) (h0 : 0 ∈ interior K) (hs : MetaMathlibExt.IsOriginSymmetric K)
    (heq : (n.factorial : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K) =
      (4 : ℝ≥0∞) ^ n) :
    ∀ p ∈ K, ∀ y ∈ MetaMathlibExt.polarSet K, (p, y) ∈ CK K := by
  have hb := body_bound hn K hK hc h0 hs
  obtain ⟨hp1, hp2, hp3⟩ := d_polar_props K hc
  have hcpt : IsCompact (CK K) := by
    rw [d_CK_eq K hs]
    refine (d_Q_compact K K hc ?_).image d_pi_cont
    exact d_span_of_int K h0 K subset_closure
  have hsub := d_CK_sub K hK (interior_subset h0)
  have hvol : volume (K ×ˢ MetaMathlibExt.polarSet K) ≤ volume (CK K) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    rw [← heq, mul_assoc] at hb
    exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast n.factorial_ne_zero)
      (ENNReal.natCast_ne_top _)).1 hb
  have hnull : volume ((K ×ˢ MetaMathlibExt.polarSet K) \ CK K) = 0 := by
    rw [measure_sdiff hsub hcpt.measurableSet.nullMeasurableSet hcpt.measure_lt_top.ne]
    exact tsub_eq_zero_of_le hvol
  have hopen : IsOpen (interior (K ×ˢ MetaMathlibExt.polarSet K) \ CK K) :=
    isOpen_interior.sdiff hcpt.isClosed
  have hempty : interior (K ×ˢ MetaMathlibExt.polarSet K) \ CK K = ∅ :=
    (hopen.measure_eq_zero_iff volume).1
      (measure_mono_null (sdiff_subset_sdiff_left interior_subset) hnull)
  have hint : interior (K ×ˢ MetaMathlibExt.polarSet K) ⊆ CK K := sdiff_eq_empty.1 hempty
  have hne : (interior (K ×ˢ MetaMathlibExt.polarSet K)).Nonempty := by
    rw [interior_prod_eq]
    exact Set.Nonempty.prod ⟨0, h0⟩ hp3
  intro p hp y hy
  have h1 := (hK.prod hp2).closure_interior_eq_closure_of_nonempty_interior hne
  exact closure_minimal hint hcpt.isClosed (h1 ▸ subset_closure ⟨hp, hy⟩)

end

end

section

/-! ### Touching functionals -/

section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- `y` is touching when a ball in `K` touches the hyperplane `⟪·, y⟫ = 1` and `y ∈ K°`. -/
private def e1_touch {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  y ∈ MetaMathlibExt.polarSet K ∧ ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
    Metric.closedBall c r ⊆ K ∧ ⟪c, y⟫ + r * ‖y‖ = 1

private theorem e1_abs_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MetaMathlibExt.IsOriginSymmetric K) {y u : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ MetaMathlibExt.polarSet K) (hu : u ∈ K) : |⟪u, y⟫| ≤ 1 := by
  have h1 := hy u hu
  have h2 := hy (-u) ((hs u).1 hu)
  rw [inner_neg_left] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

private theorem e1_lam_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MetaMathlibExt.IsOriginSymmetric K) {y u : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ MetaMathlibExt.polarSet K) (hu : u ∈ K) (h : lam ⟪u, y⟫ = 0) :
    ⟪u, y⟫ = 1 ∨ ⟪u, y⟫ = -1 := by
  have h1 := e1_abs_le hs hy hu
  rcases h1.lt_or_eq with h2 | h2
  · exact absurd h (lam_pos h2).ne'
  · exact eq_or_eq_neg_of_abs_eq h2

private theorem e1_lam_nonneg {t : ℝ} (h : |t| ≤ 1) : 0 ≤ lam t := by
  rcases h.lt_or_eq with h2 | h2
  · exact (lam_pos h2).le
  · rcases eq_or_eq_neg_of_abs_eq h2 with h3 | h3
    · rw [h3, lam_one]
    · rw [h3, lam_neg, lam_one]

private theorem e1_orth {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MetaMathlibExt.IsOriginSymmetric K) {y x v : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ v ∈ K, ⟪v, x⟫ ≤ lam ⟪v, y⟫) (hv : v ∈ K) (h : ⟪v, y⟫ = 1) : ⟪v, x⟫ = 0 := by
  have h1 := hx v hv
  have h2 := hx (-v) ((hs v).1 hv)
  rw [h, lam_one] at h1
  rw [inner_neg_left, inner_neg_left, h, lam_neg, lam_one] at h2
  linarith

/-- The scalar estimate behind `e1_touch_zero`. -/
private theorem e1_small {R Y P T : ℝ} (hR : 0 < R) (hY : 0 < Y) (hP : 0 < P) :
    ∃ u, 0 < u ∧ u ≤ R ∧ lam (1 - u ^ 2 * Y ^ 2) + u ^ 2 * T < R * u * P := by
  obtain ⟨s₀, hs₀, h⟩ := lam_small (R * P / (2 * Y)) (by positivity)
  let u := min R (min (√s₀ / (2 * Y)) (R * P / (2 * (|T| + 1))))
  have hu : 0 < u := lt_min hR (lt_min (by positivity) (by positivity))
  have h1 : u ≤ √s₀ / (2 * Y) := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : u ≤ R * P / (2 * (|T| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u, hu, min_le_left _ _, ?_⟩
  have h3 : u * Y < √s₀ := by
    have : u * (2 * Y) ≤ √s₀ := (le_div_iff₀ (by positivity)).1 h1
    nlinarith [mul_pos hu hY]
  have h4 : u ^ 2 * Y ^ 2 < s₀ := by
    have := Real.sq_sqrt hs₀.le
    nlinarith [mul_pos hu hY, Real.sqrt_nonneg s₀]
  have h5 := h (u ^ 2 * Y ^ 2) (by positivity) h4
  rw [← mul_pow, Real.sqrt_sq (by positivity)] at h5
  have h6 : R * P / (2 * Y) * (u * Y) = R * u * P / 2 := by field_simp
  have h7 : u * (2 * (|T| + 1)) ≤ R * P := (le_div_iff₀ (by positivity)).1 h2
  have h8 : u ^ 2 * T ≤ R * u * P / 2 := by
    have h9 : u * (u * T) ≤ u * (R * P / 2) := by
      apply mul_le_mul_of_nonneg_left _ hu.le
      nlinarith [le_abs_self T, abs_nonneg T]
    nlinarith
  rw [h6, mul_pow] at h5
  linarith

private theorem e1_touch_point {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {y c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hb : Metric.closedBall c r ⊆ K)
    (he : ⟪c, y⟫ + r * ‖y‖ = 1) (hy : y ≠ 0) :
    c + (r / ‖y‖) • y ∈ K ∧ ⟪c + (r / ‖y‖) • y, y⟫ = 1 := by
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  constructor
  · apply hb
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy']
  · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← he]
    field_simp

private theorem e1_touch_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MetaMathlibExt.IsOriginSymmetric K) {y x : EuclideanSpace ℝ (Fin n)}
    (hy : e1_touch K y) (hx : ∀ v ∈ K, ⟪v, x⟫ ≤ lam ⟪v, y⟫) : x = 0 := by
  obtain ⟨-, c, r, hr, hb, he⟩ := hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at he
  have hN : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨hv0, hv1⟩ := e1_touch_point hr hb he hy0
  have hv2 := e1_orth hs hx hv0 hv1
  set v₀ := c + (r / ‖y‖) • y with hv₀
  set p := x - (⟪y, x⟫ / ‖y‖ ^ 2) • y with hp
  have hpy : ⟪p, y⟫ = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
    field_simp
    ring
  have hxp : x = p + (⟪y, x⟫ / ‖y‖ ^ 2) • y := by rw [hp]; abel
  have hpx : ⟪p, x⟫ = ‖p‖ ^ 2 := by
    conv_lhs => rw [hxp]
    rw [inner_add_right, real_inner_smul_right, hpy, real_inner_self_eq_norm_sq]
    ring
  have hp0 : p = 0 := by
    by_contra hne
    have hP : 0 < ‖p‖ := norm_pos_iff.2 hne
    obtain ⟨u, hu, hur, hlt⟩ := e1_small (R := √r) (Y := √‖y‖) (P := ‖p‖) (T := ⟪y, x⟫ / ‖y‖)
      (Real.sqrt_pos.2 hr) (Real.sqrt_pos.2 hN) hP
    rw [Real.sq_sqrt hN.le] at hlt
    have hR : √r ^ 2 = r := Real.sq_sqrt hr.le
    have hu2 : u ^ 2 ≤ r := by rw [← hR]; gcongr
    have hmem : v₀ + ((√r * u / ‖p‖) • p - (u ^ 2 / ‖y‖) • y) ∈ K := by
      apply hb
      rw [mem_closedBall_iff_norm]
      have h1 : v₀ + ((√r * u / ‖p‖) • p - (u ^ 2 / ‖y‖) • y) - c =
          (√r * u / ‖p‖) • p + ((r - u ^ 2) / ‖y‖) • y := by
        rw [hv₀, sub_div, sub_smul]
        abel
      rw [h1]
      refine abs_le_of_sq_le_sq' ?_ hr.le |>.2
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hpy, norm_smul, norm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have h2 : (√r * u / ‖p‖) ^ 2 * ‖p‖ ^ 2 = r * u ^ 2 := by
        field_simp
        rw [hR]
      have h3 : ((r - u ^ 2) / ‖y‖) ^ 2 * ‖y‖ ^ 2 = (r - u ^ 2) ^ 2 := by field_simp
      rw [h2, h3]
      nlinarith [sq_nonneg u]
    have h4 := hx _ hmem
    have h5 : ⟪v₀ + ((√r * u / ‖p‖) • p - (u ^ 2 / ‖y‖) • y), y⟫ = 1 - u ^ 2 * ‖y‖ := by
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv1, hpy,
        real_inner_self_eq_norm_sq]
      field_simp
      ring
    have h6 : ⟪v₀ + ((√r * u / ‖p‖) • p - (u ^ 2 / ‖y‖) • y), x⟫ =
        √r * u * ‖p‖ - u ^ 2 * (⟪y, x⟫ / ‖y‖) := by
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv2, hpx]
      field_simp
      ring
    rw [h5, h6] at h4
    linarith
  rw [hp0, zero_add] at hxp
  rw [hxp, real_inner_smul_right, hv1, mul_one] at hv2
  rw [hxp, hv2, zero_smul]

private theorem e1_sum_mem {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i ≤ 1) :
    ∑ i, a i • u i ∈ convexHull ℝ (insert 0 (range u)) := by
  have hc := convex_convexHull ℝ (insert 0 (range u))
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (insert 0 (range u)) :=
    subset_convexHull ℝ _ (mem_insert _ _)
  have h := hc.sum_mem (t := (Finset.univ : Finset (Option (Fin n))))
    (w := fun o => o.elim (1 - ∑ i, a i) a) (z := fun o => o.elim 0 u) (by
      rintro (_ | i) -
      · simpa using h1
      · exact ha i) (by simp [Fintype.sum_option]) (by
      rintro (_ | i) -
      · exact h0
      · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self i)))
  simpa [Fintype.sum_option] using h

private theorem e1_ext {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (h0 : 0 ∈ K) (hs : MetaMathlibExt.IsOriginSymmetric K)
    (hfull : ∀ p ∈ K, ∀ y ∈ MetaMathlibExt.polarSet K, (p, y) ∈ CK K)
    {y v : EuclideanSpace ℝ (Fin n)} (hy : e1_touch K y) (hv : v ∈ K.extremePoints ℝ) :
    ⟪v, y⟫ = 1 ∨ ⟪v, y⟫ = -1 := by
  obtain ⟨-, x, u, a, hu, ha, ha1, hp, hux, hx⟩ := hfull v hv.1 y hy.1
  have hx0 := e1_touch_zero hs hy hx
  have hsub : insert 0 (range u) ⊆ K := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact h0
    · exact hu i
  have hmem : v ∈ convexHull ℝ (insert 0 (range u)) := by
    have := e1_sum_mem u a ha ha1
    rwa [← hp] at this
  have h1 : v ∈ (convexHull ℝ (insert 0 (range u))).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset (convexHull_min hsub hK) ⟨hmem, hv⟩
  rcases extremePoints_convexHull_subset h1 with h2 | ⟨i, rfl⟩
  · exfalso
    obtain ⟨hyp, c, r, hr, hb, he⟩ := hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at he
    obtain ⟨hv0, hv1⟩ := e1_touch_point hr hb he hy0
    set v₀ := c + (r / ‖y‖) • y with hv₀
    have h3 : v ∈ openSegment ℝ v₀ (-v₀) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [h2, smul_neg, add_neg_cancel]
    have h4 : v₀ = v := hv.2 hv0 ((hs v₀).1 hv0) h3
    rw [h4, h2, inner_zero_left] at hv1
    exact zero_ne_one hv1
  · apply e1_lam_zero hs hy.1 (hu i)
    have := hux i
    simpa [hx0] using this.symm

private theorem e1_exists_touch {n : ℕ} (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hc : IsCompact K) (h0 : 0 ∈ interior K)
    {c : EuclideanSpace ℝ (Fin n)} (hcK : c ∈ interior K) :
    ∃ (y : EuclideanSpace ℝ (Fin n)) (r : ℝ), y ∈ MetaMathlibExt.polarSet K ∧ 0 < r ∧
      Metric.closedBall c r ⊆ K ∧ ⟪c, y⟫ + r * ‖y‖ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : (closure Kᶜ).Nonempty := by
    apply Set.Nonempty.closure
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n)) |>.noncompact_univ (h ▸ hc)
  obtain ⟨z, hz, hdist⟩ := isClosed_closure.exists_infDist_eq_dist hne c
  have hzi : z ∉ interior K := by
    rwa [closure_compl] at hz
  have hcl : closure (interior K) = K := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩, hc.isClosed.closure_eq]
  set r := Metric.infDist c (closure Kᶜ) with hr
  have hrpos : 0 < r := by
    rw [hdist, dist_pos]
    rintro rfl
    exact hzi hcK
  have hball : Metric.closedBall c r ⊆ K := by
    rw [← closure_ball c hrpos.ne']
    apply closure_minimal _ hc.isClosed
    intro w hw
    by_contra hwK
    have h1 := Metric.infDist_le_dist_of_mem (x := c) (subset_closure (show w ∈ Kᶜ from hwK))
    rw [Metric.mem_ball, dist_comm] at hw
    exact absurd h1 (not_le.2 hw)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hzi
  have hfz : 0 < f z := by simpa using hf 0 h0
  let y₀ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hy₀ : ∀ w, ⟪w, y₀⟫ = f w := fun w => by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  let y := (f z)⁻¹ • y₀
  have hy : ∀ w, ⟪w, y⟫ = (f z)⁻¹ * f w := fun w => by
    rw [real_inner_smul_right, hy₀]
  have hyz : ⟪z, y⟫ = 1 := by rw [hy, inv_mul_cancel₀ hfz.ne']
  have hpol : y ∈ MetaMathlibExt.polarSet K := by
    intro w hw
    rw [← hcl] at hw
    have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin n) | ⟪w, y⟫ ≤ 1} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    refine closure_minimal (fun w hw => ?_) hclosed hw
    change ⟪w, y⟫ ≤ 1
    rw [hy, inv_mul_le_iff₀ hfz, mul_one]
    exact (hf w hw).le
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hyz
    exact zero_ne_one hyz
  have hN : 0 < ‖y‖ := norm_pos_iff.2 hy0
  refine ⟨y, r, hpol, hrpos, hball, le_antisymm ?_ ?_⟩
  · have h1 : c + (r / ‖y‖) • y ∈ K := by
      apply hball
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hN.ne']
    have h2 := hpol _ h1
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
    have h3 : r / ‖y‖ * ‖y‖ ^ 2 = r * ‖y‖ := by field_simp
    rwa [h3] at h2
  · have h1 : ⟪z - c, y⟫ ≤ ‖z - c‖ * ‖y‖ := real_inner_le_norm _ _
    rw [inner_sub_left, hyz, ← dist_eq_norm, dist_comm, ← hdist] at h1
    linarith

private theorem e1_span {n : ℕ} (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hc : IsCompact K) (h0 : 0 ∈ interior K) :
    Submodule.span ℝ {y | e1_touch K y} = ⊤ := by
  by_contra hne
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff] at hne
  push Not at hne
  obtain ⟨a, ha, ha0⟩ := hne
  have hort : ∀ y, e1_touch K y → ⟪a, y⟫ = 0 := fun y hy => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 ha y (Submodule.subset_span hy)
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have hstep : ∀ t : ℝ, t • a ∈ interior K → Metric.closedBall (t • a) r₀ ⊆ K := by
    intro t ht
    obtain ⟨y, r, hy, hr, hb, he⟩ := e1_exists_touch hn hK hc h0 ht
    have h1 := hort y ⟨hy, _, r, hr, hb, he⟩
    rw [real_inner_smul_left, h1, mul_zero, zero_add] at he
    have hN : 0 < ‖y‖ := by
      by_contra h
      have : ‖y‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [this, mul_zero] at he
      exact zero_ne_one he
    have h2 : (r₀ / ‖y‖) • y ∈ K := by
      apply hb₀
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hN.ne']
    have h3 := hy _ h2
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h3
    have h4 : r₀ / ‖y‖ * ‖y‖ ^ 2 = r₀ * ‖y‖ := by field_simp
    rw [h4, ← he] at h3
    exact (Metric.closedBall_subset_closedBall (le_of_mul_le_mul_right h3 hN)).trans hb
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hind : ∀ k : ℕ, ((k : ℝ) * (r₀ / (2 * ‖a‖))) • a ∈ interior K := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h1 := hstep _ ih
      refine interior_mono h1 ?_
      rw [interior_closedBall _ hr₀.ne', mem_ball_iff_norm, ← sub_smul, norm_smul]
      have h2 : ((k + 1 : ℕ) : ℝ) * (r₀ / (2 * ‖a‖)) - k * (r₀ / (2 * ‖a‖)) = r₀ / (2 * ‖a‖) := by
        push_cast
        ring
      rw [h2, Real.norm_of_nonneg (by positivity)]
      have h3 : r₀ / (2 * ‖a‖) * ‖a‖ = r₀ / 2 := by field_simp
      rw [h3]
      linarith
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (r₀ / 2))
  have h1 := hR _ (interior_subset (hind k))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  have h2 : (k : ℝ) * (r₀ / (2 * ‖a‖)) * ‖a‖ = k * (r₀ / 2) := by field_simp
  rw [h2] at h1
  rw [div_lt_iff₀ (by positivity)] at hk
  linarith

private theorem e1_finite {n : ℕ} {S Y : Set (EuclideanSpace ℝ (Fin n))}
    (hY : Submodule.span ℝ Y = ⊤) (h : ∀ y ∈ Y, ∀ v ∈ S, ⟪v, y⟫ = 1 ∨ ⟪v, y⟫ = -1) :
    S.Finite := by
  have hfg : (Submodule.span ℝ Y).FG := by
    rw [hY]
    exact Module.Finite.fg_top
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Y).1 hfg
  let f : EuclideanSpace ℝ (Fin n) → (s → ℝ) := fun v y => ⟪v, (y : EuclideanSpace ℝ (Fin n))⟫
  have hf : Function.Injective f := by
    intro v v' hvv
    have h1 : ∀ w ∈ Submodule.span ℝ (s : Set (EuclideanSpace ℝ (Fin n))), ⟪v - v', w⟫ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        have := congrFun hvv ⟨w, hw⟩
        rw [inner_sub_left, sub_eq_zero]
        exact this
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]
    have h2 := h1 (v - v') (by rw [← hspan, hY]; trivial)
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
  have hfin : (Set.pi univ fun _ : s => ({1, -1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ => (Set.finite_singleton _).insert _
  refine (hfin.preimage hf.injOn).subset fun v hv => ?_
  intro y _
  exact h y (hs y.2) v hv

private theorem e1_span_orth {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {p x : EuclideanSpace ℝ (Fin n)} (hF : ∀ v ∈ F, ⟪v, x⟫ = 0) (hp : p ∈ Submodule.span ℝ F) :
    ⟪p, x⟫ = 0 := by
  induction hp using Submodule.span_induction with
  | mem w hw => exact hF w hw
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]

private theorem struct_of_CK {n : ℕ} (hn : 0 < n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : Convex ℝ K)
    (hc : IsCompact K) (h0 : 0 ∈ interior K) (hs : MetaMathlibExt.IsOriginSymmetric K)
    (hfull : ∀ p ∈ K, ∀ y ∈ MetaMathlibExt.polarSet K, (p, y) ∈ CK K) :
    (K.extremePoints ℝ).Finite ∧ K = convexHull ℝ (K.extremePoints ℝ) ∧
    (∃ Y : Set (EuclideanSpace ℝ (Fin n)), Submodule.span ℝ Y = ⊤ ∧
      ∀ y ∈ Y, ∀ v ∈ K.extremePoints ℝ, ⟪v, y⟫ = 1 ∨ ⟪v, y⟫ = -1) ∧
    ∀ y ∈ MetaMathlibExt.polarSet K, ∀ p ∈ K, p ∈ Submodule.span ℝ {v | v ∈ K ∧ ⟪v, y⟫ = 1} →
      ∃ (u : Fin n → EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ), (∀ i, u i ∈ K) ∧ (∀ i, 0 ≤ a i) ∧
        ∑ i, a i ≤ 1 ∧ p = ∑ i, a i • u i ∧
        ∀ i, a i ≠ 0 → ⟪u i, y⟫ = 1 ∨ ⟪u i, y⟫ = -1 := by
  have hY := e1_span hn hK hc h0
  have hYv : ∀ y ∈ {y | e1_touch K y}, ∀ v ∈ K.extremePoints ℝ, ⟪v, y⟫ = 1 ∨ ⟪v, y⟫ = -1 :=
    fun y hy v hv => e1_ext hK (interior_subset h0) hs hfull hy hv
  have hfin := e1_finite hY hYv
  refine ⟨hfin, ?_, ⟨_, hY, hYv⟩, ?_⟩
  · have h1 := closure_convexHull_extremePoints hc hK
    rw [(hfin.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at h1
    exact h1.symm
  · intro y hy p hp hpF
    obtain ⟨-, x, u, a, hu, ha, ha1, hpe, hux, hx⟩ := hfull p hp y hy
    refine ⟨u, a, hu, ha, ha1, hpe, fun i hi => ?_⟩
    have h1 : ⟪p, x⟫ = 0 :=
      e1_span_orth (F := {v | v ∈ K ∧ ⟪v, y⟫ = 1}) (fun w hw => e1_orth hs hx hw.1 hw.2) hpF
    have h2 : ∑ i, a i * lam ⟪u i, y⟫ = 0 := by
      rw [← h1]
      rw [show p = ∑ i, a i • u i from hpe, sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, hux i]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (ha i) (e1_lam_nonneg (e1_abs_le hs hy (hu i)))).1 h2 i (Finset.mem_univ i)
    exact e1_lam_zero hs hy (hu i) ((mul_eq_zero.1 h3).resolve_left hi)

end

end

section

/-! ### The finite sign system -/

section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

private def e2_P (V : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ v ∈ V, ⟪v, y⟫ ≤ 1}

private def e2_C (V : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := {v | v ∈ V ∧ ⟪v, y⟫ = 1}

private theorem e2_move {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V.Finite)
    {y u : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e2_P V) (hu : ∀ v ∈ e2_C V y, ⟪v, u⟫ = 0)
    (hpos : ∃ v ∈ V, 0 < ⟪v, u⟫) :
    ∃ t : ℝ, 0 ≤ t ∧ y + t • u ∈ e2_P V ∧ e2_C V y ⊂ e2_C V (y + t • u) := by
  obtain ⟨v₁, hv₁, hv₁p⟩ := hpos
  obtain ⟨v₀, ⟨hv₀, hv₀p⟩, hmin⟩ := (hV.subset (sep_subset V fun v => 0 < ⟪v, u⟫)).exists_minimalFor
    (fun v => (1 - ⟪v, y⟫) / ⟪v, u⟫) _ ⟨v₁, hv₁, hv₁p⟩
  have hmin' : ∀ v ∈ V, 0 < ⟪v, u⟫ → (1 - ⟪v₀, y⟫) / ⟪v₀, u⟫ ≤ (1 - ⟪v, y⟫) / ⟪v, u⟫ := by
    intro v hv hvp
    rcases le_total ((1 - ⟪v₀, y⟫) / ⟪v₀, u⟫) ((1 - ⟪v, y⟫) / ⟪v, u⟫) with h | h
    · exact h
    · exact hmin ⟨hv, hvp⟩ h
  set t := (1 - ⟪v₀, y⟫) / ⟪v₀, u⟫ with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hy v₀ hv₀]) hv₀p.le
  have key : ∀ v, ⟪v, y + t • u⟫ = ⟪v, y⟫ + t * ⟪v, u⟫ := by
    intro v; rw [inner_add_right, real_inner_smul_right]
  refine ⟨t, ht0, ?_, ?_⟩
  · intro v hv
    rw [key]
    rcases lt_or_ge 0 ⟪v, u⟫ with h | h
    · have := (le_div_iff₀ h).1 (hmin' v hv h)
      linarith
    · have := hy v hv
      nlinarith [mul_nonneg ht0 (neg_nonneg.2 h)]
  · refine ⟨fun v hv => ⟨hv.1, ?_⟩, fun h => ?_⟩
    · rw [key, hu v hv, hv.2]; ring
    · have h0 : v₀ ∈ e2_C V y := h ⟨hv₀, by rw [key, ht]; field_simp; ring⟩
      exact hv₀p.ne' (hu v₀ h0)

private theorem e2_enlarge {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V.Finite)
    (hsym : ∀ v ∈ V, -v ∈ V) (hsp : ∀ u, (∀ v ∈ V, ⟪v, u⟫ = 0) → u = 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) : ∀ y ∈ e2_P V, V.ncard - (e2_C V y).ncard = m →
    ∃ y' ∈ e2_P V, e2_C V y ⊆ e2_C V y' ∧ Submodule.span ℝ (e2_C V y') = ⊤ ∧
      ⟪x₀, y⟫ ≤ ⟪x₀, y'⟫ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hy hm
    by_cases hs : Submodule.span ℝ (e2_C V y) = ⊤
    · exact ⟨y, hy, subset_rfl, hs, le_rfl⟩
    have hne : (Submodule.span ℝ (e2_C V y))ᗮ ≠ ⊥ := by
      intro h; exact hs (Submodule.orthogonal_eq_bot_iff.1 h)
    obtain ⟨u₀, hu₀, hu₀n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨u, hu, hun, hux⟩ : ∃ u ∈ (Submodule.span ℝ (e2_C V y))ᗮ, u ≠ 0 ∧ 0 ≤ ⟪x₀, u⟫ := by
      rcases le_total 0 ⟪x₀, u₀⟫ with h | h
      · exact ⟨u₀, hu₀, hu₀n, h⟩
      · exact ⟨-u₀, neg_mem hu₀, neg_ne_zero.2 hu₀n, by rw [inner_neg_right]; linarith⟩
    have hperp : ∀ v ∈ e2_C V y, ⟪v, u⟫ = 0 := fun v hv =>
      (Submodule.mem_orthogonal _ _).1 hu v (Submodule.subset_span hv)
    have hpos : ∃ v ∈ V, 0 < ⟪v, u⟫ := by
      by_contra hcon
      push Not at hcon
      refine hun (hsp u fun v hv => le_antisymm (hcon v hv) ?_)
      have := hcon (-v) (hsym v hv)
      rw [inner_neg_left] at this
      linarith
    obtain ⟨t, ht, hP, hC⟩ := e2_move hV hy hperp hpos
    have hlt : (e2_C V y).ncard < (e2_C V (y + t • u)).ncard :=
      ncard_lt_ncard hC (hV.subset (sep_subset V _))
    have hle : (e2_C V (y + t • u)).ncard ≤ V.ncard := ncard_le_ncard (sep_subset V _) hV
    obtain ⟨y', h1, h2, h3, h4⟩ := ih _ (by omega) _ hP rfl
    refine ⟨y', h1, hC.subset.trans h2, h3, le_trans ?_ h4⟩
    rw [inner_add_right, real_inner_smul_right]
    nlinarith [mul_nonneg ht hux]

/-- Either `0` is a strictly positive combination modulo `L`, or a functional separates. -/
private theorem e2_stiemke {ι : Type*} [Fintype ι] (b : ι → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • b i ∈ L) ∨
      ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ (∀ l ∈ L, ⟪l, u⟫ = 0) ∧ ∀ i, ⟪b i, u⟫ ≤ 0 := by
  classical
  let T : (L × (ι → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.subtype.coprod (Fintype.linearCombination ℝ b)
  have hT : ∀ l c, T (l, c) = (l : EuclideanSpace ℝ (Fin n)) + ∑ i, c i • b i := by
    intro l c; simp [T, Fintype.linearCombination_apply]
  have conv : ∀ f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), ∃ u : EuclideanSpace ℝ (Fin n),
      ∀ x, f x = ⟪x, u⟫ := fun f => ⟨(InnerProductSpace.toDual ℝ _).symm f, fun x => by
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]⟩
  by_cases hsurj : LinearMap.range T = ⊤
  · by_cases h0 : ∃ q : L × (ι → ℝ), (∀ i, 0 < q.2 i) ∧ T q = 0
    · obtain ⟨⟨l, c⟩, hc, h⟩ := h0
      refine Or.inl ⟨c, hc, ?_⟩
      rw [hT] at h
      have : ∑ i, c i • b i = -(l : EuclideanSpace ℝ (Fin n)) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
      rw [this]; exact neg_mem l.2
    · right
      have hopen : IsOpenMap T := by
        have := (LinearMap.toContinuousLinearMap T).isOpenMap (LinearMap.range_eq_top.1 hsurj)
        simpa using this
      have hO : IsOpen {q : L × (ι → ℝ) | ∀ i, 0 < q.2 i} := by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
      have hCv : Convex ℝ {q : L × (ι → ℝ) | ∀ i, 0 < q.2 i} := by
        intro p hp q hq s t hs ht hst i
        have h1 := hp i
        have h2 := hq i
        change 0 < s * p.2 i + t * q.2 i
        rcases hs.eq_or_lt with h | h
        · have : t = 1 := by linarith
          subst h; subst this; simpa using h2
        · nlinarith [mul_pos h h1, mul_nonneg ht h2.le]
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (hCv.linear_image T) (hopen _ hO)
        (x := 0) (by rintro ⟨q, hq, h⟩; exact h0 ⟨q, hq, h⟩)
      obtain ⟨u, hu⟩ := conv f
      have hneg : ∀ (l : L) (c : ι → ℝ), (∀ i, 0 < c i) →
          ⟪(l : EuclideanSpace ℝ (Fin n)), u⟫ + ∑ i, c i * ⟪b i, u⟫ < 0 := by
        intro l c hc
        have := hf (T (l, c)) ⟨(l, c), hc, rfl⟩
        rw [map_zero, hu, hT, inner_add_left, sum_inner] at this
        simpa [real_inner_smul_left] using this
      set σ := ∑ i, ⟪b i, u⟫ with hσ
      have h1 := hneg 0 (fun _ => 1) (fun _ => one_pos)
      simp only [ZeroMemClass.coe_zero, inner_zero_left, one_mul, zero_add] at h1
      refine ⟨u, ?_, ?_, ?_⟩
      · rintro rfl
        simp at h1
      · intro l hl
        by_contra hne
        have := hneg ((-σ / ⟪l, u⟫) • ⟨l, hl⟩) (fun _ => 1) (fun _ => one_pos)
        simp only [Submodule.coe_smul, real_inner_smul_left, one_mul] at this
        rw [div_mul_cancel₀ _ hne] at this
        linarith
      · intro i
        by_contra hpos
        push Not at hpos
        have hs : (0 : ℝ) < 1 + (-σ) / ⟪b i, u⟫ := by
          have : 0 < (-σ) / ⟪b i, u⟫ := div_pos (by linarith) hpos
          linarith
        have := hneg 0 (fun j => if j = i then 1 + (-σ) / ⟪b i, u⟫ else 1)
          (fun j => by split_ifs <;> [exact hs; exact one_pos])
        have h2 : ∑ j, (if j = i then 1 + (-σ) / ⟪b i, u⟫ else 1) * ⟪b j, u⟫ = 0 := by
          have : ∀ j, (if j = i then 1 + (-σ) / ⟪b i, u⟫ else 1) * ⟪b j, u⟫ =
              ⟪b j, u⟫ + if j = i then -σ else 0 := by
            intro j
            split_ifs with h
            · subst h; field_simp
            · ring
          rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
          simp [hσ]
        rw [h2] at this
        simp at this
  · right
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hsurj)
    obtain ⟨u, hu⟩ := conv (LinearMap.toContinuousLinearMap f)
    have hu' : ∀ x, f x = ⟪x, u⟫ := hu
    refine ⟨u, ?_, ?_, ?_⟩
    · rintro rfl
      exact hf0 (LinearMap.ext fun x => by simpa using hu' x)
    · intro l hl
      rw [← hu']
      exact hf ⟨(⟨l, hl⟩, 0), by simp [hT]⟩
    · intro i
      rw [← hu']
      refine le_of_eq (hf ⟨(0, Pi.single i 1), ?_⟩)
      rw [hT]
      simp [Pi.single_apply, ite_smul]

private def e2_Q (V : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ v ∈ V, ⟪v, y⟫ = 1 ∨ ⟪v, y⟫ = -1}

private theorem e2_finQ {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V.Finite)
    (hsp : ∀ u, (∀ v ∈ V, ⟪v, u⟫ = 0) → u = 0) : (e2_Q V).Finite := by
  have : Finite V := hV
  have hfin : (Set.pi univ fun _ : V => ({1, -1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ => by simp
  refine Set.Finite.of_finite_image (f := fun y (v : V) => ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫)
    (hfin.subset ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩ v _
    exact hy v v.2
  · intro y _ z _ h
    refine sub_eq_zero.1 (hsp _ fun v hv => ?_)
    rw [inner_sub_right, sub_eq_zero]
    exact congrFun h ⟨v, hv⟩

private theorem e2_avg {V : Set (EuclideanSpace ℝ (Fin n))} (hQ : (e2_Q V).Finite)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : ∃ q ∈ e2_Q V, ∀ a ∈ A, ⟪a, q⟫ = 1) :
    ∃ y ∈ e2_P V, ∀ v ∈ V, ⟪v, y⟫ = 1 ↔ ∀ q ∈ e2_Q V, (∀ a ∈ A, ⟪a, q⟫ = 1) → ⟪v, q⟫ = 1 := by
  classical
  have hS : {q | q ∈ e2_Q V ∧ ∀ a ∈ A, ⟪a, q⟫ = 1}.Finite := hQ.subset (sep_subset _ _)
  set S := hS.toFinset with hSd
  have hmem : ∀ q, q ∈ S ↔ q ∈ e2_Q V ∧ ∀ a ∈ A, ⟪a, q⟫ = 1 := by
    intro q; rw [hSd, Set.Finite.mem_toFinset]; rfl
  obtain ⟨q₀, hq₀, hq₀A⟩ := hA
  have hne : S.Nonempty := ⟨q₀, (hmem _).2 ⟨hq₀, hq₀A⟩⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have key : ∀ v, ⟪v, (S.card : ℝ)⁻¹ • ∑ q ∈ S, q⟫ = (S.card : ℝ)⁻¹ * ∑ q ∈ S, ⟪v, q⟫ := by
    intro v; rw [real_inner_smul_right, inner_sum]
  have hle : ∀ v ∈ V, ∀ q ∈ S, ⟪v, q⟫ ≤ 1 := by
    intro v hv q hq
    rcases ((hmem q).1 hq).1 v hv with h | h <;> linarith
  have hone : ∑ _q ∈ S, (1 : ℝ) = S.card := by simp
  refine ⟨(S.card : ℝ)⁻¹ • ∑ q ∈ S, q, ?_, ?_⟩
  · intro v hv
    rw [key, inv_mul_le_iff₀ hcard, mul_one, ← hone]
    exact Finset.sum_le_sum (hle v hv)
  · intro v hv
    rw [key, inv_mul_eq_iff_eq_mul₀ hcard.ne', mul_one, ← hone,
      Finset.sum_eq_sum_iff_of_le (hle v hv)]
    constructor
    · intro h q hq hqA
      exact h q ((hmem q).2 ⟨hq, hqA⟩)
    · intro h q hq
      exact h q ((hmem q).1 hq).1 ((hmem q).1 hq).2

private theorem e2_conv_le {V : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e2_P V) : ∀ x ∈ convexHull ℝ V, ⟪x, y⟫ ≤ 1 := by
  intro x hx
  have hc : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ⟪x, y⟫ ≤ 1} := by
    intro a ha b hb s t hs ht hst
    simp only [mem_ofPred_eq] at ha hb ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  exact convexHull_min (fun v hv => hy v hv) hc hx

private theorem e2_conv_lt {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V.Finite)
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e2_P V) (hz : z ∈ e2_P V)
    (h : ∀ v ∈ V, ⟪v, z⟫ = 1 → ⟪v, y⟫ < 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ V) (hxz : ⟪x, z⟫ = 1) : ⟪x, y⟫ < 1 := by
  classical
  rw [← hV.coe_toFinset, Finset.mem_convexHull'] at hx
  obtain ⟨w, hw0, hw1, rfl⟩ := hx
  have hmem : ∀ v ∈ hV.toFinset, v ∈ V := fun v hv => hV.mem_toFinset.1 hv
  have e1 : ∀ q : EuclideanSpace ℝ (Fin n), ⟪∑ v ∈ hV.toFinset, w v • v, q⟫ =
      ∑ v ∈ hV.toFinset, w v * ⟪v, q⟫ := by
    intro q; rw [sum_inner]; exact Finset.sum_congr rfl fun v _ => real_inner_smul_left _ _ _
  rw [e1] at hxz ⊢
  have h2 : ∀ v ∈ hV.toFinset, w v * ⟪v, z⟫ = w v := by
    refine (Finset.sum_eq_sum_iff_of_le fun v hv => ?_).1 (hxz.trans hw1.symm)
    nlinarith [hw0 v hv, hz v (hmem v hv)]
  obtain ⟨v₀, hv₀, hv₀p⟩ : ∃ v ∈ hV.toFinset, 0 < w v := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    linarith
  rw [← hw1]
  refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v₀, hv₀, ?_⟩
  · nlinarith [hw0 v hv, hy v (hmem v hv)]
  · have h3 : ⟪v₀, z⟫ = 1 := by
      have := h2 v₀ hv₀
      nlinarith [mul_left_cancel₀ hv₀p.ne' (this.trans (mul_one _).symm)]
    nlinarith [h v₀ (hmem v₀ hv₀) h3]

private theorem e2_sep {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V.Finite)
    (hsym : ∀ v ∈ V, -v ∈ V) (hsp : ∀ u, (∀ v ∈ V, ⟪v, u⟫ = 0) → u = 0)
    (hfull : ∀ y ∈ e2_P V, Submodule.span ℝ (e2_C V y) = ⊤ → y ∈ e2_Q V)
    (h4 : ∀ y ∈ e2_P V, ∀ p ∈ convexHull ℝ V, p ∈ Submodule.span ℝ (e2_C V y) →
      ∃ (u : Fin n → EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ), (∀ i, u i ∈ convexHull ℝ V) ∧
        (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1 ∧ p = ∑ i, a i • u i ∧
        ∀ i, a i ≠ 0 → ⟪u i, y⟫ = 1 ∨ ⟪u i, y⟫ = -1)
    (A B : Set (EuclideanSpace ℝ (Fin n))) (hAV : A ⊆ V) (hBV : B ⊆ V)
    (hA : ∃ q ∈ e2_Q V, ∀ a ∈ A, ⟪a, q⟫ = 1) (hB : ∃ q ∈ e2_Q V, ∀ b ∈ B, ⟪b, q⟫ = 1)
    (hno : ∀ v ∈ V, (∀ q ∈ e2_Q V, (∀ a ∈ A, ⟪a, q⟫ = 1) → ⟪v, q⟫ = 1) →
      ¬ ∀ q ∈ e2_Q V, (∀ b ∈ B, ⟪b, q⟫ = 1) → ⟪v, q⟫ = 1) :
    ∃ q ∈ e2_Q V, (∀ a ∈ A, ⟪a, q⟫ = 1) ∧ ∀ b ∈ B, ⟪b, q⟫ = -1 := by
  classical
  have hQ := e2_finQ hV hsp
  obtain ⟨yA, hyA, hyA1⟩ := e2_avg hQ A hA
  obtain ⟨z, hz, hz1⟩ := e2_avg hQ B hB
  have hD0 : yA ∈ {y | y ∈ e2_P V ∧ (∀ a ∈ A, ⟪a, y⟫ = 1) ∧ ∀ v ∈ V, ⟪v, z⟫ = 1 → ⟪v, y⟫ < 1} := by
    refine ⟨hyA, fun a ha => (hyA1 a (hAV ha)).2 fun q _ hq => hq a ha, fun v hv hvz => ?_⟩
    refine lt_of_le_of_ne (hyA v hv) fun h => hno v hv ((hyA1 v hv).1 h) ((hz1 v hv).1 hvz)
  obtain ⟨y, ⟨hy, hyA', hyB⟩, hmax⟩ : ∃ y, y ∈ {y | y ∈ e2_P V ∧ (∀ a ∈ A, ⟪a, y⟫ = 1) ∧
      ∀ v ∈ V, ⟪v, z⟫ = 1 → ⟪v, y⟫ < 1} ∧ ∀ y' ∈ {y | y ∈ e2_P V ∧ (∀ a ∈ A, ⟪a, y⟫ = 1) ∧
      ∀ v ∈ V, ⟪v, z⟫ = 1 → ⟪v, y⟫ < 1}, ¬ e2_C V y ⊂ e2_C V y' := by
    have hf : (e2_C V '' {y | y ∈ e2_P V ∧ (∀ a ∈ A, ⟪a, y⟫ = 1) ∧
        ∀ v ∈ V, ⟪v, z⟫ = 1 → ⟪v, y⟫ < 1}).Finite :=
      hV.finite_subsets.subset (by rintro _ ⟨y, _, rfl⟩; exact sep_subset V _)
    obtain ⟨_, ⟨y, hy, rfl⟩, hm⟩ := hf.exists_maximal ⟨_, yA, hD0, rfl⟩
    exact ⟨y, hy, fun y' hy' h => h.2 (hm ⟨y', hy', rfl⟩ h.1)⟩
  have hBf : Finite {v | v ∈ V ∧ ⟪v, z⟫ = 1} := hV.subset (sep_subset V _)
  have := Fintype.ofFinite {v | v ∈ V ∧ ⟪v, z⟫ = 1}
  have hneg : ∀ b ∈ V, ⟪b, z⟫ = 1 → ⟪b, y⟫ = -1 := by
    rcases e2_stiemke (fun b : {v | v ∈ V ∧ ⟪v, z⟫ = 1} => (b : EuclideanSpace ℝ (Fin n)))
      (Submodule.span ℝ (e2_C V y)) with ⟨c, hc, hcL⟩ | ⟨u, hu0, huL, huB⟩
    · intro b hb hbz
      have hsum : 0 < ∑ i, c i := Finset.sum_pos (fun i _ => hc i) ⟨⟨b, hb, hbz⟩, Finset.mem_univ _⟩
      set p : EuclideanSpace ℝ (Fin n) := (∑ i, c i)⁻¹ • ∑ i, c i • (i : EuclideanSpace ℝ (Fin n))
        with hp
      have hpK : p ∈ convexHull ℝ V := by
        rw [hp, Finset.smul_sum]
        simp_rw [smul_smul]
        refine (convex_convexHull ℝ V).sum_mem (fun i _ => ?_) ?_
          (fun i _ => subset_convexHull ℝ V i.2.1)
        · exact mul_nonneg (inv_nonneg.2 hsum.le) (hc i).le
        · rw [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
      have hpi : ∀ q, ⟪p, q⟫ = (∑ i, c i)⁻¹ * ∑ i, c i * ⟪(i : EuclideanSpace ℝ (Fin n)), q⟫ := by
        intro q
        rw [hp, real_inner_smul_left, sum_inner]
        simp_rw [real_inner_smul_left]
      have hpz : ⟪p, z⟫ = 1 := by
        have h : ∑ i, c i * ⟪(i : EuclideanSpace ℝ (Fin n)), z⟫ = ∑ i, c i :=
          Finset.sum_congr rfl fun i _ => by rw [i.2.2, mul_one]
        rw [hpi, h]
        exact inv_mul_cancel₀ hsum.ne'
      obtain ⟨u, a, huK, ha0, ha1, hpu, hua⟩ := h4 y hy p hpK (Submodule.smul_mem _ _ hcL)
      have hpi2 : ∀ q, ⟪p, q⟫ = ∑ i, a i * ⟪u i, q⟫ := by
        intro q
        rw [hpu, sum_inner]
        simp_rw [real_inner_smul_left]
      have h5 : ∀ i, a i * ⟪u i, z⟫ ≤ a i := fun i => by
        nlinarith [ha0 i, e2_conv_le hz (u i) (huK i)]
      have h6 : ∑ i, a i = 1 := by
        refine le_antisymm ha1 ?_
        rw [← hpz, hpi2]
        exact Finset.sum_le_sum fun i _ => h5 i
      have h7 : ∀ i ∈ Finset.univ, a i * ⟪u i, z⟫ = a i :=
        (Finset.sum_eq_sum_iff_of_le fun i _ => h5 i).1 (by rw [← hpi2, hpz, h6])
      have h8 : ∀ i, a i * ⟪u i, y⟫ = -a i := by
        intro i
        by_cases hi : a i = 0
        · simp [hi]
        have h9 : ⟪u i, z⟫ = 1 :=
          mul_left_cancel₀ hi ((h7 i (Finset.mem_univ i)).trans (mul_one _).symm)
        rcases hua i hi with h | h
        · exact absurd h (e2_conv_lt hV hy hz hyB (huK i) h9).ne
        · rw [h]; ring
      have hpy : ⟪p, y⟫ = -1 := by
        rw [hpi2, Finset.sum_congr rfl fun i _ => h8 i, Finset.sum_neg_distrib, h6]
      have hge : ∀ i : {v | v ∈ V ∧ ⟪v, z⟫ = 1}, -1 ≤ ⟪(i : EuclideanSpace ℝ (Fin n)), y⟫ := by
        intro i
        have := hy (-i) (hsym i i.2.1)
        rw [inner_neg_left] at this
        linarith
      rw [hpi, inv_mul_eq_iff_eq_mul₀ hsum.ne', mul_neg, mul_one, ← Finset.sum_neg_distrib] at hpy
      have h10 := (Finset.sum_eq_sum_iff_of_le fun i _ => by
        nlinarith [hge i, hc i]).1 hpy.symm ⟨b, hb, hbz⟩ (Finset.mem_univ _)
      have h11 := hc ⟨b, hb, hbz⟩
      simp only at h10
      nlinarith [mul_left_cancel₀ h11.ne' (show c ⟨b, hb, hbz⟩ * ⟪b, y⟫ = c ⟨b, hb, hbz⟩ * (-1) by
        linarith)]
    · exfalso
      have hpos : ∃ v ∈ V, 0 < ⟪v, u⟫ := by
        by_contra hcon
        push Not at hcon
        refine hu0 (hsp u fun v hv => le_antisymm (hcon v hv) ?_)
        have := hcon (-v) (hsym v hv)
        rw [inner_neg_left] at this
        linarith
      obtain ⟨t, ht, hP, hC⟩ := e2_move hV hy (fun v hv => huL v (Submodule.subset_span hv)) hpos
      refine hmax _ ⟨hP, fun a ha => (hC.subset ⟨hAV ha, hyA' a ha⟩).2, fun v hv hvz => ?_⟩ hC
      rw [inner_add_right, real_inner_smul_right]
      have h1 := hyB v hv hvz
      have h2 := huB ⟨v, hv, hvz⟩
      simp only at h2
      nlinarith [mul_nonneg ht (neg_nonneg.2 h2)]
  obtain ⟨y', hy', hsub, htop, -⟩ := e2_enlarge hV hsym hsp 0 _ y hy rfl
  refine ⟨y', hfull y' hy' htop, fun a ha => (hsub ⟨hAV ha, hyA' a ha⟩).2, fun b hb => ?_⟩
  have h1 := hneg b (hBV hb) ((hz1 b (hBV hb)).2 fun q _ hq => hq b hb)
  have h2 := (hsub ⟨hsym b (hBV hb), by rw [inner_neg_left, h1, neg_neg]⟩).2
  rw [inner_neg_left] at h2
  linarith

private theorem e2_neg_extreme {K : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MetaMathlibExt.IsOriginSymmetric K) :
    ∀ v ∈ K.extremePoints ℝ, -v ∈ K.extremePoints ℝ := by
  intro v hv
  rw [mem_extremePoints] at hv ⊢
  refine ⟨(hs v).1 hv.1, fun x₁ h₁ x₂ h₂ hx => ?_⟩
  have hx' : v ∈ openSegment ℝ (-x₁) (-x₂) := by
    obtain ⟨s, t, h1, h2, h3, h4⟩ := hx
    exact ⟨s, t, h1, h2, h3, by rw [smul_neg, smul_neg, ← neg_add, h4, neg_neg]⟩
  obtain ⟨h1, h2⟩ := hv.2 _ ((hs x₁).1 h₁) _ ((hs x₂).1 h₂) hx'
  exact ⟨by rw [← h1, neg_neg], by rw [← h2, neg_neg]⟩

private theorem sys_of_struct {n : ℕ} (hn : 0 < n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : Convex ℝ K)
    (hc : IsCompact K) (h0 : 0 ∈ interior K) (hs : MetaMathlibExt.IsOriginSymmetric K)
    (h1 : (K.extremePoints ℝ).Finite) (h2 : K = convexHull ℝ (K.extremePoints ℝ))
    (h3 : ∃ Y : Set (EuclideanSpace ℝ (Fin n)), Submodule.span ℝ Y = ⊤ ∧
      ∀ y ∈ Y, ∀ v ∈ K.extremePoints ℝ, ⟪v, y⟫ = 1 ∨ ⟪v, y⟫ = -1)
    (h4 : ∀ y ∈ MetaMathlibExt.polarSet K, ∀ p ∈ K,
      p ∈ Submodule.span ℝ {v | v ∈ K ∧ ⟪v, y⟫ = 1} →
      ∃ (u : Fin n → EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ), (∀ i, u i ∈ K) ∧ (∀ i, 0 ≤ a i) ∧
        ∑ i, a i ≤ 1 ∧ p = ∑ i, a i • u i ∧ ∀ i, a i ≠ 0 → ⟪u i, y⟫ = 1 ∨ ⟪u i, y⟫ = -1) :
    Sys (K.extremePoints ℝ) {w : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) |
      ∀ v ∈ K.extremePoints ℝ, w v = 1 ∨ w v = -1} := by
  classical
  set V := K.extremePoints ℝ with hVdef
  have hVK : V ⊆ K := extremePoints_subset
  have hsym : ∀ v ∈ V, -v ∈ V := e2_neg_extreme hs
  have hKconv : ∀ x, x ∈ K ↔ x ∈ convexHull ℝ V := fun x => by rw [← h2]
  have hPpol : ∀ y ∈ e2_P V, y ∈ MetaMathlibExt.polarSet K := fun y hy x hx =>
    e2_conv_le hy x ((hKconv x).1 hx)
  have hsp : ∀ u, (∀ v ∈ V, ⟪v, u⟫ = 0) → u = 0 := by
    intro u hu
    have hall : ∀ x ∈ K, ⟪x, u⟫ = 0 := by
      intro x hx
      have hx' := (hKconv x).1 hx
      have hcv : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ⟪x, u⟫ = 0} := by
        intro a ha b hb s t _ _ _
        simp only [mem_ofPred_eq] at ha hb ⊢
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha, hb]; ring
      exact convexHull_min (fun v hv => hu v hv) hcv hx'
    have hcont : Filter.Tendsto (fun t : ℝ => t • u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have : Continuous fun t : ℝ => t • u := by fun_prop
      have h := this.tendsto 0
      rw [zero_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, htp⟩ := ((hcont.eventually (mem_interior_iff_mem_nhds.1 h0)).and
      self_mem_nhdsWithin).exists
    have := hall _ ht
    rw [real_inner_smul_left] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (ne_of_gt htp)
    · exact inner_self_eq_zero.1 h
  obtain ⟨Y, hYtop, hY⟩ := h3
  have hv0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ V := by
    intro h
    have hYe : Y = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      rcases hY y hy 0 h with h | h <;> simp at h
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    rw [hYe, Submodule.span_empty] at hYtop
    exact bot_ne_top hYtop
  have hspan_le : ∀ y, Submodule.span ℝ (e2_C V y) ≤
      Submodule.span ℝ {v | v ∈ K ∧ ⟪v, y⟫ = 1} := fun y =>
    Submodule.span_mono fun v hv => ⟨hVK hv.1, hv.2⟩
  have hfull : ∀ y ∈ e2_P V, Submodule.span ℝ (e2_C V y) = ⊤ → y ∈ e2_Q V := by
    intro y hy htop v hv
    obtain ⟨u, a, huK, ha0, ha1, hvu, hua⟩ := h4 y (hPpol y hy) v (hVK hv)
      (hspan_le y (by rw [htop]; trivial))
    set T : Set (EuclideanSpace ℝ (Fin n)) := insert 0 {x | ∃ i, a i ≠ 0 ∧ u i = x} with hT
    have hTK : T ⊆ K := by
      rintro x (rfl | ⟨i, _, rfl⟩)
      · exact interior_subset h0
      · exact huK i
    have hvT : v ∈ convexHull ℝ T := by
      have hcvx := convex_convexHull ℝ T
      have h5 : v = (1 - ∑ i, a i) • (0 : EuclideanSpace ℝ (Fin n)) +
          ∑ i, a i • (if a i = 0 then 0 else u i) := by
        rw [smul_zero, zero_add, hvu]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [h, zero_smul, zero_smul]
        · rfl
      have h6 : v = ∑ o : Option (Fin n), (o.elim (1 - ∑ i, a i) a) •
          (o.elim (0 : EuclideanSpace ℝ (Fin n)) fun i => if a i = 0 then 0 else u i) := by
        rw [Fintype.sum_option]; exact h5
      rw [h6]
      refine hcvx.sum_mem (fun o _ => ?_) ?_ fun o _ => ?_
      · cases o with
        | none => simp only [Option.elim]; linarith
        | some i => exact ha0 i
      · rw [Fintype.sum_option]; simp
      · refine subset_convexHull ℝ T ?_
        cases o with
        | none => exact Or.inl rfl
        | some i =>
          simp only [Option.elim]
          split_ifs with h
          · exact Or.inl rfl
          · exact Or.inr ⟨i, h, rfl⟩
    have hsubK : convexHull ℝ T ⊆ K := convexHull_min hTK hK
    have hvT' : v ∈ T := extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset hsubK ⟨hvT, hv⟩)
    rcases hvT' with h | ⟨i, hi, h⟩
    · exact absurd (h ▸ hv) hv0
    · rw [← h]; exact hua i hi
  have hQP : ∀ q ∈ e2_Q V, q ∈ e2_P V := by
    intro q hq v hv
    rcases hq v hv with h | h <;> linarith
  let φ : EuclideanSpace ℝ (Fin n) → Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) := fun y =>
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) y).toLinearMap
  have hφ : ∀ y x, φ y x = ⟪x, y⟫ := by
    intro y x
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) y x = _
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hφs : ∀ w : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)), ∃ y, ∀ x, w x = ⟪x, y⟫ := by
    intro w
    refine ⟨(InnerProductSpace.toDual ℝ _).symm (LinearMap.toContinuousLinearMap w), fun x => ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
  have hφQ : ∀ q ∈ e2_Q V, φ q ∈ {w : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) |
      ∀ v ∈ V, w v = 1 ∨ w v = -1} := by
    intro q hq v hv; rw [hφ]; exact hq v hv
  have hrep : ∀ w ∈ {w : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) |
      ∀ v ∈ V, w v = 1 ∨ w v = -1}, ∃ q ∈ e2_Q V, ∀ x, w x = ⟪x, q⟫ := by
    intro w hw
    obtain ⟨q, hq⟩ := hφs w
    exact ⟨q, fun v hv => by rw [← hq]; exact hw v hv, hq⟩
  have hsepW : ∀ x, (∀ q ∈ e2_Q V, ⟪x, q⟫ = 0) → x = 0 := by
    intro x hx
    have hle : Submodule.span ℝ Y ≤ (Submodule.span ℝ {x})ᗮ := by
      rw [Submodule.span_le]
      intro y hy
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hx y (hY y hy)
    rw [hYtop] at hle
    have := hle (Submodule.mem_top (x := x))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact inner_self_eq_zero.1 this
  have hmemV : ∀ x, (∀ q ∈ e2_Q V, ⟪x, q⟫ = 1 ∨ ⟪x, q⟫ = -1) → x ∈ V := by
    intro x hx
    have hxK : x ∈ K := by
      by_contra hxK
      obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point hK hc.isClosed hxK
      obtain ⟨y, hy⟩ := hφs f.toLinearMap
      have hy' : ∀ x, f x = ⟪x, y⟫ := hy
      have hr0 : 0 < r := by simpa using hf 0 (interior_subset h0)
      have hyP : r⁻¹ • y ∈ e2_P V := by
        intro v hv
        have := hf v (hVK hv)
        rw [hy'] at this
        rw [real_inner_smul_right, inv_mul_le_iff₀ hr0]; linarith
      obtain ⟨y', hy'P, -, htop, hle⟩ := e2_enlarge h1 hsym hsp x _ _ hyP rfl
      have h5 : 1 < ⟪x, r⁻¹ • y⟫ := by
        rw [real_inner_smul_right, lt_inv_mul_iff₀ hr0, ← hy']; linarith
      rcases hx y' (hfull y' hy'P htop) with h | h <;> linarith
    rw [hVdef, mem_extremePoints]
    refine ⟨hxK, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
    have hb : ∀ q ∈ e2_Q V, ∀ z ∈ K, -1 ≤ ⟪z, q⟫ ∧ ⟪z, q⟫ ≤ 1 := by
      intro q hq z hz
      have h5 := e2_conv_le (hQP q hq) z ((hKconv z).1 hz)
      have h6 := e2_conv_le (hQP q hq) (-z) ((hKconv _).1 ((hs z).1 hz))
      rw [inner_neg_left] at h6
      exact ⟨by linarith, h5⟩
    obtain ⟨s, t, hs0, ht0, hst, hx12⟩ := hseg
    have hboth : ∀ q ∈ e2_Q V, ⟪x₁, q⟫ = ⟪x, q⟫ ∧ ⟪x₂, q⟫ = ⟪x, q⟫ := by
      intro q hq
      have e : ⟪x, q⟫ = s * ⟪x₁, q⟫ + t * ⟪x₂, q⟫ := by
        rw [← hx12, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      obtain ⟨a1, a2⟩ := hb q hq x₁ hx₁
      obtain ⟨b1, b2⟩ := hb q hq x₂ hx₂
      have hs' : s = 1 - t := by linarith
      subst hs'
      rcases hx q hq with h | h
      · rw [h] at e ⊢
        constructor <;> nlinarith [mul_nonneg hs0.le (sub_nonneg.2 a2),
          mul_nonneg ht0.le (sub_nonneg.2 b2)]
      · rw [h] at e ⊢
        constructor <;> nlinarith [mul_nonneg hs0.le (sub_nonneg.2 a1),
          mul_nonneg ht0.le (sub_nonneg.2 b1)]
    constructor
    · refine sub_eq_zero.1 (hsepW _ fun q hq => ?_)
      rw [inner_sub_left, (hboth q hq).1, sub_self]
    · refine sub_eq_zero.1 (hsepW _ fun q hq => ?_)
      rw [inner_sub_left, (hboth q hq).2, sub_self]
  refine ⟨h1, ?_, fun x => ⟨fun hx w hw => hw x hx, fun hx => hmemV x fun q hq => ?_⟩,
    fun w => Iff.rfl, ?_, ?_, ?_⟩
  · refine ((e2_finQ h1 hsp).image φ).subset fun w hw => ?_
    obtain ⟨q, hq, hwq⟩ := hrep w hw
    exact ⟨q, hq, LinearMap.ext fun x => by rw [hφ, hwq]⟩
  · have := hx _ (hφQ q hq)
    rwa [hφ] at this
  · by_contra hne
    have hne' : (Submodule.span ℝ V)ᗮ ≠ ⊥ := fun h => hne (Submodule.orthogonal_eq_bot_iff.1 h)
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
    exact hu0 (hsp u fun v hv => (Submodule.mem_orthogonal _ _).1 hu v (Submodule.subset_span hv))
  · intro x hx
    refine hsepW x fun q hq => ?_
    rw [← hφ]; exact hx _ (hφQ q hq)
  · intro A hA B hB hfA hfB
    by_cases hcom : ∃ v ∈ V, (∀ q ∈ e2_Q V, (∀ a ∈ A, ⟪a, q⟫ = 1) → ⟪v, q⟫ = 1) ∧
        ∀ q ∈ e2_Q V, (∀ b ∈ B, ⟪b, q⟫ = 1) → ⟪v, q⟫ = 1
    · right
      obtain ⟨v, hv, h5, h6⟩ := hcom
      refine ⟨v, hv, fun w hw hwA => ?_, fun w hw hwB => ?_⟩
      · obtain ⟨q, hq, hwq⟩ := hrep w hw
        rw [hwq]; exact h5 q hq fun a ha => by rw [← hwq]; exact hwA a ha
      · obtain ⟨q, hq, hwq⟩ := hrep w hw
        rw [hwq]; exact h6 q hq fun a ha => by rw [← hwq]; exact hwB a ha
    · left
      have tr : ∀ C : Set (EuclideanSpace ℝ (Fin n)), (∃ w ∈ {w : Module.Dual ℝ
          (EuclideanSpace ℝ (Fin n)) | ∀ v ∈ V, w v = 1 ∨ w v = -1}, ∀ a ∈ C, w a = 1) →
          ∃ q ∈ e2_Q V, ∀ a ∈ C, ⟪a, q⟫ = 1 := by
        rintro C ⟨w, hw, hwC⟩
        obtain ⟨q, hq, hwq⟩ := hrep w hw
        exact ⟨q, hq, fun a ha => by rw [← hwq]; exact hwC a ha⟩
      obtain ⟨q, hq, hqA, hqB⟩ := e2_sep h1 hsym hsp hfull
        (fun y hy p hp hpL => by
          obtain ⟨u, a, h5, h6⟩ := h4 y (hPpol y hy) p ((hKconv p).2 hp) (hspan_le y hpL)
          exact ⟨u, a, fun i => (hKconv _).1 (h5 i), h6⟩)
        A B hA hB (tr A hfA) (tr B hfB) (fun v hv h5 h6 => hcom ⟨v, hv, h5, h6⟩)
      exact ⟨φ q, hφQ q hq, fun a ha => by rw [hφ]; exact hqA a ha,
        fun b hb => by rw [hφ]; exact hqB b hb⟩

end

end

section

/-! ### M-faces -/

section

open Set

variable {α β : Type*} {M : α → β → ℝ}

local macro "f1s" h:ident w:term:max a:term:max b:term:max : tactic =>
  `(tactic| (rcases (HSys.sq $h $a $w) with f1h | f1h <;>
    rcases (HSys.sq $h $b $w) with f1h' | f1h' <;> linarith))

/-- `a + b = c + d` as rows. -/
private def f1Sq (M : α → β → ℝ) (a b c d : α) : Prop := ∀ w, M a w + M b w = M c w + M d w

private theorem f1_ne {h : HSys M} {a : α} {w : β} (h1 : M a w ≠ 1) : M a w = -1 :=
  (h.sq a w).resolve_left h1

private theorem f1_not {a : α} {w : β} (h1 : M a w = -1) : M a w ≠ 1 := by
  rw [h1]; norm_num

private theorem f1_mem {A : Set α} (hA : Face M A) {v : α}
    (hv : ∀ w, (∀ a ∈ A, M a w = 1) → M v w = 1) :
    v ∈ A := hA.2 hv

private theorem f1_out (h : HSys M) {A : Set α} (hA : Face M A) {v : α} (hv : v ∉ A) :
    ∃ w, (∀ a ∈ A, M a w = 1) ∧ M v w = -1 := by
  by_contra hc
  push Not at hc
  exact hv (f1_mem hA fun w hw => by
    by_contra h1
    exact hc w hw (f1_ne (h := h) h1))

private theorem f1_face_facet (w : β) : Face M {a | M a w = 1} :=
  ⟨⟨w, fun _ ha => ha⟩, fun _ hv => hv w fun _ ha => ha⟩

private theorem f1_face_pos {F : Set α} (hF : Face M F) (w : β) : Face M {a | a ∈ F ∧ M a w = 1} :=
    by
  obtain ⟨u, hu⟩ := hF.1
  refine ⟨⟨u, fun a ha => hu a ha.1⟩, fun v hv => ⟨f1_mem hF fun t ht => ?_, ?_⟩⟩
  · exact hv t fun a ha => ht a ha.1
  · exact hv w fun a ha => ha.2

private theorem f1_face_neg (h : HSys M) {F : Set α} (hF : Face M F) (w : β) :
    Face M {a | a ∈ F ∧ M a w = -1} := by
  obtain ⟨u, hu⟩ := h.negr w
  have e : {a | a ∈ F ∧ M a w = -1} = {a | a ∈ F ∧ M a u = 1} := by
    ext a
    simp only [mem_ofPred_eq, hu, neg_eq_iff_eq_neg]
  rw [e]
  exact f1_face_pos hF u

private theorem f1_face_cl {A F : Set α} (hF : Face M F) (hA : A ⊆ F) : Face M (cl M A) := by
  obtain ⟨u, hu⟩ := hF.1
  refine ⟨⟨u, fun a ha => ha u fun b hb => hu b (hA hb)⟩, fun v hv w hw => hv w fun a ha => ?_⟩
  exact ha w hw

private theorem f1_sub_cl (A : Set α) : A ⊆ cl M A := fun a ha _ hw => hw a ha

private theorem f1_cl_sub {A F : Set α} (hF : Face M F) (hA : A ⊆ F) : cl M A ⊆ F :=
  fun _ hv => f1_mem hF fun w hw => hv w fun a ha => hw a (hA ha)

private theorem f1_face_empty [Nonempty β] (h : HSys M) : Face M (∅ : Set α) := by
  refine ⟨⟨Classical.arbitrary β, fun a ha => ha.elim⟩, fun v hv => ?_⟩
  have h1 := hv (Classical.arbitrary β) fun a ha => ha.elim
  obtain ⟨u, hu⟩ := h.negr (Classical.arbitrary β)
  have h2 := hv u fun a ha => ha.elim
  rw [hu] at h2
  linarith

private theorem f1_face_single [Nonempty β] (h : HSys M) (x : α) : Face M ({x} : Set α) := by
  obtain ⟨u, hu⟩ := h.negr (Classical.arbitrary β)
  refine ⟨?_, fun v hv => ?_⟩
  · rcases h.sq x (Classical.arbitrary β) with h1 | h1
    · exact ⟨_, fun a ha => by rw [mem_singleton_iff.1 ha]; exact h1⟩
    · exact ⟨u, fun a ha => by rw [mem_singleton_iff.1 ha, hu, h1]; norm_num⟩
  · refine mem_singleton_iff.2 (h.injl _ _ fun w => ?_)
    have key : ∀ t, M x t = 1 → M v t = 1 := fun t ht =>
      hv t fun a ha => by rw [mem_singleton_iff.1 ha]; exact ht
    rcases h.sq x w with h1 | h1
    · rw [h1, key w h1]
    · obtain ⟨t, ht⟩ := h.negr w
      have h2 := key t (by rw [ht, h1]; norm_num)
      rw [ht] at h2
      linarith

private theorem f1_sep (h : HSys M) {A B : Set α} (hA : Face M A) (hB : Face M B)
    (hd : Disjoint A B) :
    ∃ w, (∀ a ∈ A, M a w = 1) ∧ ∀ b ∈ B, M b w = -1 := by
  rcases h.sep A B hA.1 hB.1 with h1 | ⟨v, h1, h2⟩
  · exact h1
  · exact (disjoint_left.1 hd (hA.2 h1) (hB.2 h2)).elim

private theorem f1_join (h : HSys M) {A B : Set α} (hA : Face M A) (hB : Face M B) {z : α}
    (hz : z ∈ cl M (A ∪ B)) (hzA : z ∉ A) (hzB : z ∉ B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ z', f1Sq M a b z z' := by
  obtain ⟨wB, hwB, hwBz⟩ := f1_out h hB hzB
  obtain ⟨wA, hwA, hwAz⟩ := f1_out h hA hzA
  obtain ⟨wB', hwB'⟩ := h.negr wB
  obtain ⟨wA', hwA'⟩ := h.negr wA
  have step1 : ∃ a ∈ A, ∀ w, (∀ b ∈ B, M b w = 1) → M z w = -1 → M a w = -1 := by
    rcases h.sep A {c | (∃ b ∈ B, ∀ w, M c w = -M b w) ∨ c = z} hA.1
      ⟨wB', by
        rintro c (⟨b, hb, hc⟩ | rfl)
        · rw [hc, hwB', hwB b hb]; norm_num
        · rw [hwB', hwBz]; norm_num⟩ with ⟨w, h1, h2⟩ | ⟨v, h1, h2⟩
    · exfalso
      have h3 := hz w fun a ha => by
        rcases ha with ha | ha
        · exact h1 a ha
        · obtain ⟨c, hc⟩ := h.negl a
          have := h2 c (Or.inl ⟨a, ha, hc⟩)
          rw [hc] at this
          linarith
      have h4 := h2 z (Or.inr rfl)
      linarith
    · refine ⟨v, hA.2 h1, fun w hw hwz => ?_⟩
      obtain ⟨t, ht⟩ := h.negr w
      have := h2 t (by
        rintro c (⟨b, hb, hc⟩ | rfl)
        · rw [hc, ht, hw b hb]; norm_num
        · rw [ht, hwz]; norm_num)
      rw [ht] at this
      linarith
  obtain ⟨a, ha, hab⟩ := step1
  obtain ⟨a', ha'⟩ := h.negl a
  have step2 : ∃ b ∈ B, ∀ w, M a w = -1 → M z w = 1 → M b w = 1 := by
    rcases h.sep B {a', z} hB.1
      ⟨wA', by
        rintro c (rfl | rfl)
        · rw [ha', hwA', hwA a ha]; norm_num
        · rw [hwA', hwAz]; norm_num⟩ with ⟨w, h1, h2⟩ | ⟨v, h1, h2⟩
    · exfalso
      have h3 := h2 a' (Or.inl rfl)
      have h4 := h2 z (Or.inr rfl)
      have h5 := hab w h1 h4
      rw [ha'] at h3
      linarith
    · refine ⟨v, hB.2 h1, fun w hw hwz => h2 w ?_⟩
      rintro c (rfl | rfl)
      · rw [ha', hw]; norm_num
      · exact hwz
  obtain ⟨b, hb, hb2⟩ := step2
  obtain ⟨z', hz'⟩ := h.compl a b z fun w => by
    obtain ⟨t, ht⟩ := h.negr w
    have h1 := hb2 w
    have h2 := hb2 t
    rw [ht, ht, ht] at h2
    rcases h.sq a w with e1 | e1 <;> rcases h.sq z w with e3 | e3
    · rcases h.sq b w with e2 | e2
      · left; linarith
      · right; linarith
    · have := h2 (by linarith) (by linarith)
      left; linarith
    · have := h1 e1 e3
      right; linarith
    · rcases h.sq b w with e2 | e2
      · left; linarith
      · right; linarith
  exact ⟨a, ha, b, hb, z', fun w => by have := hz' w; linarith⟩

private theorem f1_join1 [Nonempty β] (h : HSys M) {A : Set α} (hA : Face M A) {x z : α}
    (hz : z ∈ cl M (insert x A)) (hzA : z ∉ A) (hzx : z ≠ x) :
    ∃ a ∈ A, ∃ z', f1Sq M x a z z' := by
  obtain ⟨b, hb, a, ha, z', h1⟩ := f1_join h (f1_face_single h x) hA
    (by rwa [singleton_union]) (by simpa using hzx) hzA
  rw [mem_singleton_iff.1 hb] at h1
  exact ⟨a, ha, z', h1⟩

/-- In a square, if both elements on one side lie in a face, so does the other side. -/
private theorem f1_sq_mem {F : Set α} (h : HSys M) (hF : Face M F) {a b c d : α}
    (e : f1Sq M a b c d)
    (ha : a ∈ F) (hb : b ∈ F) : c ∈ F ∧ d ∈ F := by
  constructor <;> refine f1_mem hF fun w hw => ?_
  · have := e w; have := hw a ha; have := hw b hb; f1s h w c d
  · have := e w; have := hw a ha; have := hw b hb; f1s h w d c

private theorem f1_facet_of_one [Nonempty β] (h : HSys M) {m : Set α} (hm : Face M m) (w : β)
    {x : α}
    (hx : x ∈ m) (hxw : M x w = -1) (hg : m ⊆ cl M (insert x {a | a ∈ m ∧ M a w = 1})) :
    FacetOf M {a | a ∈ m ∧ M a w = 1} m := by
  refine ⟨f1_face_pos hm w, hm, ⟨fun a ha => ha.1, fun hc => f1_not hxw (hc hx).2⟩, ?_⟩
  intro t ht htG
  have htw : M t w = -1 := f1_ne (h := h) fun h1 => htG ⟨ht, h1⟩
  intro v hv u hu
  refine hg hv u fun a ha => ?_
  rcases ha with rfl | ha
  · by_cases hta : t = a
    · exact hta ▸ hu t (mem_insert _ _)
    · obtain ⟨g, hgm, t', e⟩ := f1_join1 h (f1_face_pos hm w) (hg ht) htG hta
      have h1 : M t' w = 1 := by have := e w; have := hgm.2; f1s h w t' t'
      have h2 := (f1_sq_mem h hm e hx hgm.1).2
      have h3 := hu t (mem_insert _ _)
      have h4 := hu t' (mem_insert_of_mem _ ⟨h2, h1⟩)
      have := e u
      f1s h u a g
  · exact hu a (mem_insert_of_mem _ ha)

private theorem f1_facet_fun (h : HSys M) {G F : Set α} (hG : FacetOf M G F) :
    ∃ w, ∀ a ∈ F, (a ∈ G → M a w = 1) ∧ (a ∉ G → M a w = -1) := by
  obtain ⟨x, hx, hxG⟩ := exists_of_ssubset hG.ssub
  obtain ⟨w, hw, hxw⟩ := f1_out h hG.left hxG
  refine ⟨w, fun a ha => ⟨hw a, fun haG => f1_ne (h := h) fun h1 => ?_⟩⟩
  have := hG.gen a ha haG hx w (by
    rintro c (rfl | hc)
    · exact h1
    · exact hw c hc)
  linarith

private theorem f1_facet_exch [Nonempty β] (h : HSys M) {G F : Set α} (hG : FacetOf M G F) {x y : α}
    (hx : x ∈ F) (hxG : x ∉ G) (hy : y ∈ F) (hyG : y ∉ G) (hxy : x ≠ y) :
    ∃ u ∈ G, ∃ v ∈ G, f1Sq M x u y v := by
  obtain ⟨w, hw⟩ := f1_facet_fun h hG
  obtain ⟨u, hu, v, e⟩ := f1_join1 h hG.left (hG.gen x hx hxG hy) hyG hxy.symm
  refine ⟨u, hu, v, ?_, e⟩
  have hv := (f1_sq_mem h hG.right e hx (hG.ssub.1 hu)).2
  by_contra hc
  have h1 := (hw v hv).2 hc
  have h2 := (hw x hx).2 hxG
  have h3 := (hw y hy).2 hyG
  have h4 := (hw u (hG.ssub.1 hu)).1 hu
  have := e w
  linarith

/-- The rank of a set of rows. -/
private noncomputable def f1Rk (M : α → β → ℝ) (A : Set α) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (M '' A))

private theorem f1_rk_lt [Finite β] (h : HSys M) {A B : Set α} (hA : Face M A) (hB : Face M B)
    (hAB : A ⊂ B) : f1Rk M A < f1Rk M B := by
  obtain ⟨x, hx, hxA⟩ := exists_of_ssubset hAB
  obtain ⟨w, hw, hxw⟩ := f1_out h hA hxA
  obtain ⟨u, hu⟩ := hB.1
  refine Submodule.finrank_lt_finrank_of_lt ((Submodule.span_mono (image_mono hAB.1)).lt_of_ne ?_)
  intro he
  have hmem : M x ∈ Submodule.span ℝ (M '' A) := by
    rw [he]; exact Submodule.subset_span (mem_image_of_mem _ hx)
  have hle : Submodule.span ℝ (M '' A) ≤
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) w - LinearMap.proj u) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    simp [hw a ha, hu a (hAB.1 ha)]
  have := hle hmem
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, hxw, hu x hx] at this
  norm_num at this

private theorem f1_rk_facet [Finite β] [Nonempty β] (h : HSys M) {G F : Set α} (hG : FacetOf M G F)
    :
    f1Rk M F ≤ f1Rk M G + 1 := by
  obtain ⟨x, hx, hxG⟩ := exists_of_ssubset hG.ssub
  have hle : Submodule.span ℝ (M '' F) ≤
      Submodule.span ℝ (M '' G) ⊔ Submodule.span ℝ {M x} := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyG : y ∈ G
    · exact Submodule.mem_sup_left (Submodule.subset_span (mem_image_of_mem _ hyG))
    by_cases hxy : x = y
    · subst hxy
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨u, hu, v, hv, e⟩ := f1_facet_exch h hG hx hxG hy hyG hxy
    have e' : M y = (M u - M v) + M x := by
      funext w; have := e w; simp only [Pi.add_apply, Pi.sub_apply]; linarith
    rw [SetLike.mem_coe, e']
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _
      (Submodule.subset_span (mem_image_of_mem _ hu))
      (Submodule.subset_span (mem_image_of_mem _ hv))))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (Submodule.span ℝ (M '' G)) (Submodule.span ℝ {M x})
  have h3 : Module.finrank ℝ (Submodule.span ℝ {M x}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({M x} : Set (β → ℝ))
  unfold f1Rk
  omega

private theorem f1_exists_facet [Finite α] [Nonempty β] (h : HSys M) {A m : Set α} (hA : Face M A)
    (hm : Face M m) (hAm : A ⊆ m) {x : α} (hx : x ∈ m) (hxA : x ∉ A) :
    ∃ N, FacetOf M N m ∧ A ⊆ N ∧ x ∉ N := by
  obtain ⟨N, hN⟩ := (Set.toFinite {N : Set α | Face M N ∧ A ⊆ N ∧ N ⊆ m ∧ x ∉ N}).exists_maximal
    ⟨A, hA, subset_rfl, hAm, hxA⟩
  obtain ⟨⟨hNf, hAN, hNm, hxN⟩, hmax⟩ := hN
  refine ⟨N, ⟨hNf, hm, ⟨hNm, fun hc => hxN (hc hx)⟩, ?_⟩, hAN, hxN⟩
  have key : ∀ p ∈ m, p ∉ N → x ∈ cl M (insert p N) := by
    intro p hp hpN
    by_contra hc
    have h1 := hmax (y := cl M (insert p N)) ⟨f1_face_cl hm (insert_subset hp hNm),
      hAN.trans ((subset_insert _ _).trans (f1_sub_cl _)),
      f1_cl_sub hm (insert_subset hp hNm), hc⟩
      ((subset_insert _ _).trans (f1_sub_cl _))
    exact hpN (h1 (f1_sub_cl _ (mem_insert _ _)))
  intro p hp hpN q hq
  by_contra hqc
  have hSf : Face M (cl M (insert p N)) := f1_face_cl hm (insert_subset hp hNm)
  obtain ⟨w', hw', hqw'⟩ := f1_out h hSf hqc
  have hqN : q ∉ N := fun hc => hqc (f1_sub_cl _ (mem_insert_of_mem _ hc))
  have hxq : x ≠ q := fun hc => hqc (hc ▸ key p hp hpN)
  obtain ⟨s, hs, x', e⟩ := f1_join1 h hNf (key q hq hqN) hxN hxq
  obtain ⟨w, hw, hxw⟩ := f1_out h hNf hxN
  have hx'm : x' ∈ m := (f1_sq_mem h hm e hq (hNm hs)).2
  have h1 : M x' w = 1 := by have := e w; have := hw s hs; f1s h w x' q
  have h2 : x' ∈ N := by
    have := hmax (y := {a | a ∈ m ∧ M a w = 1}) ⟨f1_face_pos hm w,
      fun a ha => ⟨hAm ha, hw a (hAN ha)⟩, fun a ha => ha.1, fun hc => f1_not hxw hc.2⟩
      fun a ha => ⟨hNm ha, hw a ha⟩
    exact this ⟨hx'm, h1⟩
  have h3 := hw' x' (f1_sub_cl _ (mem_insert_of_mem _ h2))
  have h4 := hw' x (key p hp hpN)
  have h5 := hw' s (f1_sub_cl _ (mem_insert_of_mem _ hs))
  have := e w'
  linarith

private theorem f1_mface_symm {F G H : Set α} (hF : MFace M F G H) : MFace M F H G :=
  ⟨hF.snd, hF.fst, hF.disj.symm, by rw [union_comm]; exact hF.union⟩

private theorem f1_mface_of [Nonempty β] (h : HSys M) {m : Set α} (hm : Face M m) (w : β) {x y : α}
    (hx : x ∈ m) (hxw : M x w = -1) (hgx : m ⊆ cl M (insert x {a | a ∈ m ∧ M a w = 1}))
    (hy : y ∈ m) (hyw : M y w = 1) (hgy : m ⊆ cl M (insert y {a | a ∈ m ∧ M a w = -1})) :
    MFace M m {a | a ∈ m ∧ M a w = 1} {a | a ∈ m ∧ M a w = -1} := by
  obtain ⟨u, hu⟩ := h.negr w
  have e : {a | a ∈ m ∧ M a w = -1} = {a | a ∈ m ∧ M a u = 1} := by
    ext a
    simp only [mem_ofPred_eq, hu, neg_eq_iff_eq_neg]
  refine ⟨f1_facet_of_one h hm w hx hxw hgx, ?_, ?_, ?_⟩
  · rw [e] at hgy ⊢
    exact f1_facet_of_one h hm u hy (by rw [hu, hyw]) hgy
  · exact disjoint_left.2 fun a ha hb => f1_not hb.2 ha.2
  · ext a
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (h1 | h1) <;> exact h1.1
    · intro ha
      rcases h.sq a w with h1 | h1
      · exact Or.inl ⟨ha, h1⟩
      · exact Or.inr ⟨ha, h1⟩

private theorem f1_exists_mface [Finite α] [Nonempty β] (h : HSys M)
    (hne : ∃ a b, a ≠ b ∧ ∃ w, M a w ≠ -M b w) : ∃ F G H, MFace M F G H := by
  obtain ⟨a, b, hab, w, hw⟩ := hne
  have hfac : ∃ u, M a u = 1 ∧ M b u = 1 := by
    rcases h.sq a w with h1 | h1 <;> rcases h.sq b w with h2 | h2
    · exact ⟨w, h1, h2⟩
    · exact absurd (by rw [h1, h2]; norm_num) hw
    · exact absurd (by rw [h1, h2]) hw
    · obtain ⟨t, ht⟩ := h.negr w
      exact ⟨t, by rw [ht, h1]; norm_num, by rw [ht, h2]; norm_num⟩
  obtain ⟨u, hau, hbu⟩ := hfac
  have hsub : ({a, b} : Set α) ⊆ {c | M c u = 1} := by
    rintro c (rfl | rfl) <;> assumption
  have hF : Face M (cl M {a, b}) := f1_face_cl (f1_face_facet u) hsub
  have ha : a ∈ cl M {a, b} := f1_sub_cl _ (by simp)
  have hb : b ∈ cl M {a, b} := f1_sub_cl _ (by simp)
  obtain ⟨v, hv, hbv⟩ := f1_out h (f1_face_single h a) (v := b) (by simpa using hab.symm)
  have hav : M a v = 1 := hv a rfl
  refine ⟨_, _, _, f1_mface_of h hF v hb hbv ?_ ha hav ?_⟩
  · refine fun z hz t ht => hz t ?_
    rintro c (rfl | rfl)
    · exact ht _ (mem_insert_of_mem _ ⟨ha, hav⟩)
    · exact ht _ (mem_insert _ _)
  · refine fun z hz t ht => hz t ?_
    rintro c (rfl | rfl)
    · exact ht _ (mem_insert _ _)
    · exact ht _ (mem_insert_of_mem _ ⟨hb, hbv⟩)

/-- Hansen–Lima 7.8. -/
private theorem f1_parallel [Finite α] [Finite β] [Nonempty β] (h : HSys M) {F G H : Set α}
    (hF : MFace M F G H) (hmax : ∀ F' G' H', MFace M F' G' H' → f1Rk M F' ≤ f1Rk M F)
    {m : Set α} (hm : Face M m) (hFm : F ⊆ m) (hpar : Face M {a | a ∈ m ∧ a ∉ F}) :
    Face M {a | a ∈ m ∧ a ∉ H} := by
  have hGF := hF.fst.ssub.1
  have hHF := hF.snd.ssub.1
  have hFf := hF.fst.right
  obtain ⟨x, hxF, hxG⟩ := exists_of_ssubset hF.fst.ssub
  have hxH : x ∈ H := by
    have := hF.union ▸ hxF
    exact this.resolve_left hxG
  obtain ⟨S, hS, hGS, hxS⟩ := f1_exists_facet h hF.fst.left hm (hGF.trans hFm) (hFm hxF) hxG
  have hSH : ∀ a ∈ H, a ∉ S := fun a ha haS =>
    hxS (f1_cl_sub hS.left (insert_subset haS hGS)
      (hF.fst.gen a (hHF ha) (disjoint_right.1 hF.disj ha) hxF))
  obtain ⟨s, hs⟩ := f1_facet_fun h hS
  obtain ⟨p, hp1, hp2⟩ := f1_sep h hFf hpar (disjoint_left.2 fun a ha hb => hb.2 ha)
  have hclaim : ∀ z ∈ m, z ∉ F → z ∈ S := by
    intro z hz hzF
    by_contra hzS
    have hxz : x ≠ z := fun hc => hzF (hc ▸ hxF)
    obtain ⟨a, ha, b, hb, e⟩ := f1_facet_exch h hS (hFm hxF) hxS hz hzS hxz
    have hzp := hp2 z ⟨hz, hzF⟩
    have hxp := hp1 x hxF
    have hap : M a p = -1 := by have := e p; f1s h p a b
    have hbp : M b p = 1 := by have := e p; f1s h p b a
    have haF : a ∉ F := fun hc => f1_not hap (hp1 a hc)
    have hbF : b ∈ F := by
      by_contra hc
      exact f1_not (hp2 b ⟨hS.ssub.1 hb, hc⟩) hbp
    have hbG : b ∈ G := by
      have := hF.union ▸ hbF
      exact this.resolve_right fun hc => hSH b hc hb
    have hins : insert z F ⊆ m := insert_subset hz hFm
    have hFz : Face M (cl M (insert z F)) := f1_face_cl hm hins
    have hFzm : cl M (insert z F) ⊆ m := f1_cl_sub hm hins
    have hFFz : F ⊆ cl M (insert z F) := (subset_insert _ _).trans (f1_sub_cl _)
    have hzFz : z ∈ cl M (insert z F) := f1_sub_cl _ (mem_insert _ _)
    have haFz : a ∈ cl M (insert z F) :=
      (f1_sq_mem h hFz (a := z) (b := b) (c := x) (d := a) (fun w => (e w).symm) hzFz
        (hFFz hbF)).2
    have hsx := (hs x (hFm hxF)).2 hxS
    have hsb := (hs b (hS.ssub.1 hb)).1 hb
    have hsa := (hs a (hS.ssub.1 ha)).1 ha
    have hsz := (hs z hz).2 hzS
    have hM := f1_mface_of h hFz s (hFFz hxF) hsx ?_ (hFFz hbF) hsb ?_
    · have h1 := hmax _ _ _ hM
      have h2 := f1_rk_lt h hFf hFz ⟨hFFz, fun hc => hzF (hc hzFz)⟩
      omega
    · intro t ht w hw
      have h1 : ∀ c ∈ F, M c w = 1 := fun c hc => hF.fst.gen x hxF hxG hc w (by
        rintro d (rfl | hd)
        · exact hw _ (mem_insert _ _)
        · exact hw _ (mem_insert_of_mem _
            ⟨hFFz (hGF hd), (hs d (hFm (hGF hd))).1 (hGS hd)⟩))
      refine ht w ?_
      rintro c (rfl | hc)
      · have h2 := h1 x hxF
        have h3 := hw a (mem_insert_of_mem _ ⟨haFz, hsa⟩)
        have := e w
        f1s h w c b
      · exact h1 c hc
    · intro t ht w hw
      have h1 : ∀ c ∈ F, M c w = 1 := fun c hc =>
        hF.snd.gen b hbF (disjoint_left.1 hF.disj hbG) hc w (by
          rintro d (rfl | hd)
          · exact hw _ (mem_insert _ _)
          · exact hw _ (mem_insert_of_mem _
              ⟨hFFz (hHF hd), (hs d (hFm (hHF hd))).2 (hSH d hd)⟩))
      refine ht w ?_
      rintro c (rfl | hc)
      · exact hw _ (mem_insert_of_mem _ ⟨hzFz, hsz⟩)
      · exact h1 c hc
  have he : {a | a ∈ m ∧ a ∉ H} = S := by
    ext a
    constructor
    · rintro ⟨ha, haH⟩
      by_cases haF : a ∈ F
      · have := hF.union ▸ haF
        exact hGS (this.resolve_right haH)
      · exact hclaim a ha haF
    · exact fun ha => ⟨hS.ssub.1 ha, fun hc => hSH a hc ha⟩
  rw [he]
  exact hS.left

/-- The core of Hansen–Lima 7.9. -/
private theorem f1_core [Finite α] [Finite β] [Nonempty β] (h : HSys M) {F G H : Set α}
    (hF : MFace M F G H) (hmax : ∀ F' G' H', MFace M F' G' H' → f1Rk M F' ≤ f1Rk M F)
    {m : Set α} (hm : Face M m) (hFm : F ⊆ m)
    (hmin : ∀ N, Face M N → F ⊆ N → N ⊂ m → Face M {a | a ∈ N ∧ a ∉ F})
    {x y y1 y2 : α} (hxH : x ∈ H) (hy : y ∈ m) (hyF : y ∉ F) (hy1 : y1 ∈ m) (hy1F : y1 ∉ F)
    (hy2 : y2 ∈ m) (hy2F : y2 ∉ F) (e : f1Sq M y1 y2 x y)
    {N1 : Set α} (hN1 : FacetOf M N1 m) (hFN1 : F ⊆ N1) (hyN1 : y ∉ N1) (hy1N1 : y1 ∈ N1) :
    False := by
  have hGF := hF.fst.ssub.1
  have hHF := hF.snd.ssub.1
  have hFf := hF.fst.right
  have hxF := hHF hxH
  have hxG : x ∉ G := disjoint_right.1 hF.disj hxH
  have hGH : ∀ a ∈ F, a ∉ H → a ∈ G := fun a ha haH => by
    have := hF.union ▸ ha
    exact this.resolve_right haH
  obtain ⟨N2, hN2, hFN2, hy1N2⟩ := f1_exists_facet h hFf hm hFm hy1 hy1F
  obtain ⟨n1, hn1⟩ := f1_facet_fun h hN1
  obtain ⟨n2, hn2⟩ := f1_facet_fun h hN2
  have n1x := (hn1 x (hFm hxF)).1 (hFN1 hxF)
  have n1y := (hn1 y hy).2 hyN1
  have n1y1 := (hn1 y1 hy1).1 hy1N1
  have n1y2 : M y2 n1 = -1 := by have := e n1; linarith
  have n2x := (hn2 x (hFm hxF)).1 (hFN2 hxF)
  have n2y1 := (hn2 y1 hy1).2 hy1N2
  have n2y2 : M y2 n2 = 1 := by have := e n2; f1s h n2 y2 y
  have n2y : M y n2 = -1 := by have := e n2; linarith
  have hyN2 : y ∉ N2 := fun hc => f1_not n2y ((hn2 y hy).1 hc)
  have hy2N2 : y2 ∈ N2 := by
    by_contra hc
    exact f1_not ((hn2 y2 hy2).2 hc) n2y2
  have hy2N1 : y2 ∉ N1 := fun hc => f1_not n1y2 ((hn1 y2 hy2).1 hc)
  have par1 := hmin N1 hN1.left hFN1 hN1.ssub
  have par2 := hmin N2 hN2.left hFN2 hN2.ssub
  have hS1 := f1_parallel h hF hmax hN1.left hFN1 par1
  have hS2 := f1_parallel h hF hmax hN2.left hFN2 par2
  have hS1m : {a | a ∈ N1 ∧ a ∉ H} ⊆ m := fun a ha => hN1.ssub.1 ha.1
  obtain ⟨F1, hF1, hSF1, hxF1⟩ := f1_exists_facet h hS1 hm hS1m (hFm hxF) fun hc => hc.2 hxH
  have hGF1 : G ⊆ F1 := fun a ha =>
    hSF1 ⟨hFN1 (hGF ha), disjoint_left.1 hF.disj ha⟩
  have hHF1 : ∀ a ∈ H, a ∉ F1 := fun a ha haS =>
    hxF1 (f1_cl_sub hF1.left (insert_subset haS hGF1)
      (hF.fst.gen a (hHF ha) (disjoint_right.1 hF.disj ha) hxF))
  obtain ⟨f1, hf1⟩ := f1_facet_fun h hF1
  have f1x := (hf1 x (hFm hxF)).2 hxF1
  have f1y1 := (hf1 y1 hy1).1 (hSF1 ⟨hy1N1, fun hc => hy1F (hHF hc)⟩)
  have f1y : M y f1 = 1 := by have := e f1; f1s h f1 y y2
  have f1y2 : M y2 f1 = -1 := by have := e f1; linarith
  have hy2F1 : y2 ∉ F1 := fun hc => f1_not f1y2 ((hf1 y2 hy2).1 hc)
  have hHm : H ⊆ m := hHF.trans hFm
  have hins : insert y H ⊆ m := insert_subset hy hHm
  -- the separating functional `n3`
  obtain ⟨n3, hn3a, hn3b⟩ : ∃ w, (∀ a ∈ N2, a ∈ F ∨ a ∈ F1 → M a w = 1) ∧
      ∀ a ∈ N2, a ∉ F → a ∉ F1 → M a w = -1 := by
    have hR : Face M {a | a ∈ {a | a ∈ N2 ∧ a ∉ F} ∧ M a f1 = 1} := f1_face_pos par2 f1
    have hP : Face M {a | a ∈ {a | a ∈ N2 ∧ a ∉ F} ∧ M a f1 = -1} := f1_face_neg h par2 f1
    obtain ⟨p, hp1, hp2⟩ := f1_sep h hFf par2 (disjoint_left.2 fun a ha hb => hb.2 ha)
    obtain ⟨q, hq1, hq2⟩ := f1_sep h hF.snd.left hS2 (disjoint_left.2 fun a ha hb => hb.2 ha)
    rcases h.sep (F ∪ {a | a ∈ {a | a ∈ N2 ∧ a ∉ F} ∧ M a f1 = 1}) _
      (by
        obtain ⟨w, hw⟩ := hN2.left.1
        exact ⟨w, fun a ha => hw a (ha.elim (fun h1 => hFN2 h1) fun h1 => h1.1.1)⟩) hP.1 with
      ⟨w, h1, h2⟩ | ⟨v, h1, h2⟩
    · refine ⟨w, fun a ha hor => ?_, fun a ha haF haF1 =>
        h2 a ⟨⟨ha, haF⟩, (hf1 a (hN2.ssub.1 ha)).2 haF1⟩⟩
      by_cases haF : a ∈ F
      · exact h1 a (Or.inl haF)
      · exact h1 a (Or.inr ⟨⟨ha, haF⟩,
          (hf1 a (hN2.ssub.1 ha)).1 (hor.resolve_left haF)⟩)
    · exfalso
      have hv : v ∈ {a | a ∈ {a | a ∈ N2 ∧ a ∉ F} ∧ M a f1 = -1} := hP.2 h2
      obtain ⟨z1, hz1, z2, hz2, u, e2⟩ := f1_join h hFf hR h1 hv.1.2
        fun hc => f1_not hv.2 hc.2
      have hu : u ∈ N2 := (f1_sq_mem h hN2.left e2 (hFN2 hz1) hz2.1.1).2
      have huF : u ∈ F := by
        by_contra hc
        have := e2 p
        have := hp1 z1 hz1
        have := hp2 z2 hz2.1
        have := hp2 v hv.1
        have := hp2 u ⟨hu, hc⟩
        linarith
      have e3 := e2 f1
      have hz2f := hz2.2
      have hvf := hv.2
      have huf : M u f1 = 1 := by f1s h f1 u z1
      have hz1f : M z1 f1 = -1 := by linarith
      have hz1H : z1 ∈ H := by
        by_contra hc
        exact f1_not hz1f ((hf1 z1 (hFm hz1)).1 (hGF1 (hGH z1 hz1 hc)))
      have huH : u ∉ H := fun hc => f1_not ((hf1 u (hFm huF)).2 (hHF1 u hc)) huf
      have := e2 q
      have := hq1 z1 hz1H
      have := hq2 z2 ⟨hz2.1.1, fun hc => hz2.1.2 (hHF hc)⟩
      have := hq2 v ⟨hv.1.1, fun hc => hv.1.2 (hHF hc)⟩
      have := hq2 u ⟨hu, huH⟩
      linarith
  have n3y2 := hn3b y2 hy2N2 hy2F hy2F1
  have n3x := hn3a x (hFN2 hxF) (Or.inl hxF)
  have n3y1 : M y1 n3 = 1 := by have := e n3; f1s h n3 y1 y
  have n3y : M y n3 = -1 := by have := e n3; linarith
  -- membership helpers
  have mk1 : ∀ {t}, t ∈ m → M t n1 = 1 → t ∈ N1 := fun {t} ht h1 => by
    by_contra hc; exact f1_not ((hn1 t ht).2 hc) h1
  have mk2 : ∀ {t}, t ∈ m → M t n2 = 1 → t ∈ N2 := fun {t} ht h1 => by
    by_contra hc; exact f1_not ((hn2 t ht).2 hc) h1
  have mkF : ∀ {t}, t ∈ m → M t f1 = 1 → t ∈ F1 := fun {t} ht h1 => by
    by_contra hc; exact f1_not ((hf1 t ht).2 hc) h1
  have hS2F1 : ∀ s ∈ m, M s n1 = -1 → M s n2 = 1 → M s n3 = -1 → M s f1 = -1 := by
    intro s hs h1 h2 h3
    refine f1_ne (h := h) fun hc => ?_
    have := hn3a s (mk2 hs h2) (Or.inr (mkF hs hc))
    linarith
  have hstar : ∀ v ∈ m, M v f1 = 1 → M v n1 = -1 → M v n3 = -1 → M v n2 = -1 := by
    intro v hv h1 h2 h3
    refine f1_ne (h := h) fun hc => ?_
    have := hn3a v (mk2 hv hc) (Or.inr (mkF hv h1))
    linarith
  have hHin : ∀ b ∈ m, M b n1 = 1 → M b f1 = -1 → b ∈ H := by
    intro b hb h1 h2
    by_contra hc
    exact f1_not h2 ((hf1 b hb).1 (hSF1 ⟨mk1 hb h1, hc⟩))
  -- the new M-face
  have hT : Face M (cl M (insert y H)) := f1_face_cl hm hins
  have hTm : cl M (insert y H) ⊆ m := f1_cl_sub hm hins
  have hHT : H ⊆ cl M (insert y H) := (subset_insert _ _).trans (f1_sub_cl _)
  have hyT : y ∈ cl M (insert y H) := f1_sub_cl _ (mem_insert _ _)
  have hyyT := f1_sq_mem h hT (a := x) (b := y) (c := y1) (d := y2) (fun w => (e w).symm)
    (hHT hxH) hyT
  have hS1T : ∀ t ∈ m, M t n1 = 1 → M t n2 = -1 → M t n3 = 1 →
      t ∈ cl M (insert y H) ∧ M t f1 = 1 := by
    intro t ht t1 t2 t3
    have htN2 : t ∉ N2 := fun hc => f1_not t2 ((hn2 t ht).1 hc)
    have hty : t ≠ y := by rintro rfl; linarith
    obtain ⟨a, ha, b, hb, e2⟩ := f1_facet_exch h hN2 ht htN2 hy hyN2 hty
    have ham := hN2.ssub.1 ha
    have hbm := hN2.ssub.1 hb
    have a1 : M a n1 = -1 := by have := e2 n1; f1s h n1 a b
    have b1 : M b n1 = 1 := by have := e2 n1; linarith
    have a3 : M a n3 = -1 := by have := e2 n3; f1s h n3 a b
    have af := hS2F1 a ham a1 ((hn2 a ham).1 ha) a3
    have tf : M t f1 = 1 := (hf1 t ht).1 (hSF1 ⟨mk1 ht t1, fun hc => htN2 (hFN2 (hHF hc))⟩)
    have bf : M b f1 = -1 := by have := e2 f1; linarith
    have hbH := hHin b hbm b1 bf
    exact ⟨(f1_sq_mem h hT (a := y) (b := b) (c := t) (d := a) (fun w => (e2 w).symm)
      hyT (hHT hbH)).1, tf⟩
  have hgx : cl M (insert y H) ⊆
      cl M (insert x {a | a ∈ cl M (insert y H) ∧ M a f1 = 1}) := by
    intro z hz w hw
    have hwS1 : ∀ t ∈ m, M t n1 = 1 → M t n2 = -1 → M t n3 = 1 → M t w = 1 :=
      fun t ht h1 h2 h3 => hw t (mem_insert_of_mem _ (hS1T t ht h1 h2 h3))
    have hwx := hw x (mem_insert _ _)
    have hwS2 : ∀ u ∈ m, M u n1 = -1 → M u n2 = 1 → M u n3 = -1 → M u w = 1 := by
      intro u hu u1 u2 u3
      have uf := hS2F1 u hu u1 u2 u3
      have huN1 : u ∉ N1 := fun hc => f1_not u1 ((hn1 u hu).1 hc)
      have huF1 : u ∉ F1 := fun hc => f1_not uf ((hf1 u hu).1 hc)
      have huy : u ≠ y := by rintro rfl; linarith
      have hux : u ≠ x := by rintro rfl; linarith
      obtain ⟨a, ha, b, hb, e2⟩ := f1_facet_exch h hN1 hu huN1 hy hyN1 huy
      have hbm := hN1.ssub.1 hb
      have bf : M b f1 = -1 := by have := e2 f1; f1s h f1 b a
      have hbH := hHin b hbm ((hn1 b hbm).1 hb) bf
      have huT := (f1_sq_mem h hT (a := y) (b := b) (c := u) (d := a)
        (fun w => (e2 w).symm) hyT (hHT hbH)).1
      obtain ⟨c, hc, d, hd, e3⟩ := f1_facet_exch h hF1 hu huF1 (hFm hxF) hxF1 hux
      have hcm := hF1.ssub.1 hc
      have hdm := hF1.ssub.1 hd
      have cf := (hf1 c hcm).1 hc
      have df := (hf1 d hdm).1 hd
      have c1 : M c n1 = 1 := by have := e3 n1; f1s h n1 c d
      have d1 : M d n1 = -1 := by have := e3 n1; linarith
      have c3 : M c n3 = 1 := by have := e3 n3; f1s h n3 c d
      have d3 : M d n3 = -1 := by have := e3 n3; linarith
      have d2 := hstar d hdm df d1 d3
      have c2 : M c n2 = -1 := by have := e3 n2; linarith
      have hcT := (hS1T c hcm c1 c2 c3).1
      have hdT := (f1_sq_mem h hT e3 huT hcT).2
      have := hw d (mem_insert_of_mem _ ⟨hdT, df⟩)
      have := hwS1 c hcm c1 c2 c3
      have := e3 w
      linarith
    have wy1 := hwS1 y1 hy1 n1y1 n2y1 n3y1
    have wy2 := hwS2 y2 hy2 n1y2 n2y2 n3y2
    refine hz w ?_
    rintro u (rfl | hu)
    · have := e w; linarith
    · have hum := hHm hu
      have huy : u ≠ y2 := by rintro rfl; exact hy2F (hHF hu)
      obtain ⟨s, hs, t, ht, e2⟩ := f1_facet_exch h hF1 hum (hHF1 u hu) hy2 hy2F1 huy
      have hsm := hF1.ssub.1 hs
      have htm := hF1.ssub.1 ht
      have u1 := (hn1 u hum).1 (hFN1 (hHF hu))
      have u2 := (hn2 u hum).1 (hFN2 (hHF hu))
      have u3 := hn3a u (hFN2 (hHF hu)) (Or.inl (hHF hu))
      have s1 : M s n1 = -1 := by have := e2 n1; f1s h n1 s t
      have t1 : M t n1 = 1 := by have := e2 n1; linarith
      have s3 : M s n3 = -1 := by have := e2 n3; f1s h n3 s t
      have t3 : M t n3 = 1 := by have := e2 n3; linarith
      have s2 := hstar s hsm ((hf1 s hsm).1 hs) s1 s3
      have t2 : M t n2 = -1 := by have := e2 n2; linarith
      have := hwS1 t htm t1 t2 t3
      have := e2 w
      f1s h w u s
  have hgy : cl M (insert y H) ⊆
      cl M (insert y {a | a ∈ cl M (insert y H) ∧ M a f1 = -1}) := by
    intro z hz w hw
    refine hz w ?_
    rintro u (rfl | hu)
    · exact hw _ (mem_insert _ _)
    · exact hw _ (mem_insert_of_mem _ ⟨hHT hu, (hf1 u (hHm hu)).2 (hHF1 u hu)⟩)
  have hMT := f1_mface_of h hT f1 (hHT hxH) f1x hgx hyT f1y hgy
  have r1 := hmax _ _ _ hMT
  have r2 := f1_rk_facet h hF.snd
  have hTN : Face M {a | a ∈ cl M (insert y H) ∧ M a n1 = 1} := f1_face_pos hT n1
  have r3 := f1_rk_lt h hF.snd.left hTN
    ⟨fun a ha => ⟨hHT ha, (hn1 a (hHm ha)).1 (hFN1 (hHF ha))⟩,
      fun hc => hy1F (hHF (hc ⟨hyyT.1, n1y1⟩))⟩
  have r4 := f1_rk_lt h hTN hT ⟨fun a ha => ha.1, fun hc => f1_not n1y (hc hyT).2⟩
  omega

/-- Hansen–Lima 7.9. -/
private theorem f1_max_parallel [Finite α] [Finite β] [Nonempty β] (h : HSys M) {F G H : Set α}
    (hF : MFace M F G H) (hmax : ∀ F' G' H', MFace M F' G' H' → f1Rk M F' ≤ f1Rk M F)
    {m : Set α} (hm : Face M m) (hFm : F ⊆ m) : Face M {a | a ∈ m ∧ a ∉ F} := by
  by_contra hbad
  obtain ⟨m0, hm0⟩ := (Set.toFinite {N : Set α | Face M N ∧ F ⊆ N ∧
    ¬ Face M {a | a ∈ N ∧ a ∉ F}}).exists_minimal ⟨m, hm, hFm, hbad⟩
  obtain ⟨⟨hmf, hFm0, hbad0⟩, hmin0⟩ := hm0
  have hFf := hF.fst.right
  have hmin : ∀ N, Face M N → F ⊆ N → N ⊂ m0 → Face M {a | a ∈ N ∧ a ∉ F} := by
    intro N h1 h2 h3
    by_contra hc
    exact h3.2 (hmin0 (y := N) ⟨h1, h2, hc⟩ h3.1)
  have hsq : ∃ y1 ∈ m0, ∃ y2 ∈ m0, ∃ x ∈ F, ∃ y, y1 ∉ F ∧ y2 ∉ F ∧ f1Sq M y1 y2 x y := by
    by_contra hc
    push Not at hc
    obtain ⟨C, hC⟩ := (Set.toFinite {N : Set α | Face M N ∧
      N ⊆ {a | a ∈ m0 ∧ a ∉ F}}).exists_maximal ⟨∅, f1_face_empty h, empty_subset _⟩
    obtain ⟨⟨hCf, hCsub⟩, hCmax⟩ := hC
    refine hbad0 ?_
    have : {a | a ∈ m0 ∧ a ∉ F} = C := by
      refine Subset.antisymm (fun t ht => ?_) hCsub
      by_contra htC
      have hsub : insert t C ⊆ m0 := insert_subset ht.1 fun a ha => (hCsub ha).1
      have h1 := hCmax (y := cl M (insert t C)) ⟨f1_face_cl hmf hsub, fun z hz => ?_⟩
        ((subset_insert _ _).trans (f1_sub_cl _))
      · exact htC (h1 (f1_sub_cl _ (mem_insert _ _)))
      · refine ⟨f1_cl_sub hmf hsub hz, fun hzF => ?_⟩
        have hzC : z ∉ C := fun h2 => (hCsub h2).2 hzF
        have hzt : z ≠ t := by rintro rfl; exact ht.2 hzF
        obtain ⟨a, ha, z', e⟩ := f1_join1 h hCf hz hzC hzt
        exact hc t ht.1 a (hCsub ha).1 z hzF z' ht.2 (hCsub ha).2 e
    rw [this]
    exact hCf
  obtain ⟨y1, hy1, y2, hy2, x, hxF, y, hy1F, hy2F, e⟩ := hsq
  have hy : y ∈ m0 := (f1_sq_mem h hmf e hy1 hy2).2
  have hyF : y ∉ F := fun hc =>
    hy1F (f1_sq_mem h hFf (a := x) (b := y) (c := y1) (d := y2) (fun w => (e w).symm) hxF hc).1
  obtain ⟨N1, hN1, hFN1, hyN1⟩ := f1_exists_facet h hFf hmf hFm0 hy hyF
  obtain ⟨n1, hn1⟩ := f1_facet_fun h hN1
  have key : ∀ {G' H' : Set α}, MFace M F G' H' → x ∈ H' → False := by
    intro G' H' hF' hxH
    by_cases hy1N1 : y1 ∈ N1
    · exact f1_core h hF' hmax hmf hFm0 hmin hxH hy hyF hy1 hy1F hy2 hy2F e hN1 hFN1 hyN1 hy1N1
    · have h1 := (hn1 y1 hy1).2 hy1N1
      have h2 := (hn1 x (hFm0 hxF)).1 (hFN1 hxF)
      have h3 := (hn1 y hy).2 hyN1
      have hy2N1 : y2 ∈ N1 := by
        by_contra hc
        have := (hn1 y2 hy2).2 hc
        have := e n1
        linarith
      exact f1_core h hF' hmax hmf hFm0 hmin hxH hy hyF hy2 hy2F hy1 hy1F
        (fun w => by have := e w; linarith) hN1 hFN1 hyN1 hy2N1
  have hx := hF.union ▸ hxF
  rcases hx with hx | hx
  · exact key (f1_mface_symm hF) hx
  · exact key hF hx

private theorem exists_good_mface_all [Finite α] [Finite β] (M : α → β → ℝ) (h : HSys M)
    (hne : ∃ a b, a ≠ b ∧ ∃ w, M a w ≠ -M b w) :
    ∃ F, (∃ G H, MFace M F G H) ∧ ∀ G H, MFace M F G H → ∀ w, (∀ a ∈ F, M a w = 1) →
      Face M {a | M a w = 1 ∧ a ∉ F} ∧ Face M {a | M a w = 1 ∧ a ∉ G} ∧
      Face M {a | M a w = 1 ∧ a ∉ H} := by
  have : Nonempty β := by obtain ⟨_, _, _, w, _⟩ := hne; exact ⟨w⟩
  obtain ⟨F0, G0, H0, h0⟩ := f1_exists_mface h hne
  obtain ⟨F, ⟨G, H, hF⟩, hFmax⟩ := Set.exists_max_image {F : Set α | ∃ G H, MFace M F G H}
    (f1Rk M) (Set.toFinite _) ⟨F0, G0, H0, h0⟩
  have hmax : ∀ F' G' H', MFace M F' G' H' → f1Rk M F' ≤ f1Rk M F :=
    fun F' G' H' h1 => hFmax F' ⟨G', H', h1⟩
  refine ⟨F, ⟨G, H, hF⟩, fun G' H' hF' w hw => ?_⟩
  have hp := f1_max_parallel h hF' hmax (f1_face_facet w) hw
  exact ⟨hp, f1_parallel h (f1_mface_symm hF') hmax (f1_face_facet w) hw hp,
    f1_parallel h hF' hmax (f1_face_facet w) hw hp⟩

end

end

section

/-! ### The splitting theorem -/

section

open Set

section
variable {α β : Type*} {M : α → β → ℝ}

private theorem f2_dual (h : HSys M) : HSys (fun w a => M a w) where
  sq w a := h.sq a w
  negl := h.negr
  negr := h.negl
  injl := h.injr
  injr := h.injl
  compl := h.compr
  compr := h.compl
  sep := by
    rintro A B ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨a₁, ha₁⟩
    · obtain ⟨b, hb⟩ := h.negl b₀
      exact Or.inl ⟨b, by simp, fun w hw => by rw [hb, hb₀ w hw]⟩
    rcases B.eq_empty_or_nonempty with rfl | ⟨b₁, hb₁⟩
    · exact Or.inl ⟨a₀, ha₀, by simp⟩
    obtain ⟨b₂, hb₂⟩ := h.negr b₁
    rcases h.sep {v | ∀ w ∈ A, M v w = 1} {v | ∀ w ∈ B, M v w = -1} ⟨a₁, fun v hv => hv _ ha₁⟩
      ⟨b₂, fun v hv => by rw [hb₂, hv _ hb₁, neg_neg]⟩ with ⟨w, h1, h2⟩ | ⟨v, h1, h2⟩
    · refine Or.inr ⟨w, fun v hv => h1 v hv, fun v hv => ?_⟩
      obtain ⟨v', hv'⟩ := h.negl v
      have := h2 v' fun u hu => by rw [hv', hv u hu]
      rw [hv'] at this
      linarith
    · refine Or.inl ⟨v, fun w hw => h1 w fun a ha => ha w hw, fun w hw => ?_⟩
      obtain ⟨w', hw'⟩ := h.negr w
      have := h2 w' fun u hu => by rw [hw', hu w hw, neg_neg]
      rw [hw'] at this
      linarith

private theorem f2_subset_cl (A : Set α) : A ⊆ cl M A := fun a ha _ hw => hw a ha

/-- Two disjoint faces are separated by a column. -/
private theorem f2_sepF (h : HSys M) {A B : Set α} (hA : Face M A) (hB : Face M B)
    (hd : ∀ x ∈ A, x ∉ B) : ∃ w, (∀ a ∈ A, M a w = 1) ∧ ∀ b ∈ B, M b w = -1 := by
  rcases h.sep A B hA.1 hB.1 with h1 | ⟨v, h1, h2⟩
  · exact h1
  · exact absurd (hB.2 h2) (hd v (hA.2 h1))

private theorem f2_ne_pm (h : HSys M) {a b : α} (hab : a ≠ b) : ∃ w, M a w = -1 ∧ M b w = 1 := by
  by_contra hc
  push Not at hc
  apply hab
  apply h.injl
  intro w
  obtain ⟨w', hw'⟩ := h.negr w
  have h1 := hc w
  have h2 := hc w'
  rw [hw', hw'] at h2
  rcases h.sq a w with e | e <;> rcases h.sq b w with e' | e'
  · rw [e, e']
  · exact absurd (by rw [e', neg_neg]) (h2 (by rw [e]))
  · exact absurd e' (h1 e)
  · rw [e, e']

private theorem f2_face_single (h : HSys M) [Nonempty β] (a : α) : Face M {a} := by
  constructor
  · obtain ⟨w⟩ := ‹Nonempty β›
    rcases h.sq a w with e | e
    · exact ⟨w, by simpa using e⟩
    · obtain ⟨w', hw'⟩ := h.negr w
      exact ⟨w', by simp [hw', e]⟩
  · intro b hb
    by_contra hc
    have hba : b ≠ a := by simpa using hc
    obtain ⟨w, h1, h2⟩ := f2_ne_pm h hba
    have := hb w (by simpa using h2)
    linarith

private theorem f2_face_cl {A : Set α} (hA : ∃ w, ∀ a ∈ A, M a w = 1) : Face M (cl M A) := by
  obtain ⟨w, hw⟩ := hA
  exact ⟨⟨w, fun a ha => ha w hw⟩, fun v hv u hu => hv u fun a ha => ha u hu⟩

/-- A facet section by a column with a given sign. -/
private theorem f2_face_inter (h : HSys M) {F : Set α} (hF : Face M F) (w : β) :
    Face M {a | a ∈ F ∧ M a w = 1} ∧ Face M {a | a ∈ F ∧ M a w = -1} := by
  obtain ⟨u, hu⟩ := hF.1
  obtain ⟨w', hw'⟩ := h.negr w
  refine ⟨⟨⟨u, fun a ha => hu a ha.1⟩, fun v hv => ⟨hF.2 fun t ht => hv t fun a ha => ht a ha.1,
    hv w fun a ha => ha.2⟩⟩, ⟨⟨u, fun a ha => hu a ha.1⟩, fun v hv =>
    ⟨hF.2 fun t ht => hv t fun a ha => ht a ha.1, ?_⟩⟩⟩
  have := hv w' fun a ha => by rw [hw', ha.2, neg_neg]
  rw [hw'] at this
  linarith

private theorem f2_mem_face {F : Set α} (hF : Face M F) {a b z z' : α} (ha : a ∈ F) (hb : b ∈ F)
    (h : HSys M) (e : ∀ u, M z u + M z' u = M a u + M b u) : z ∈ F ∧ z' ∈ F := by
  constructor <;> apply hF.2 <;> intro w hw <;> have := e w <;>
    rw [hw a ha, hw b hb] at this <;>
    rcases h.sq z w with e1 | e1 <;> rcases h.sq z' w with e2 | e2 <;> linarith

private theorem f2_square (h : HSys M) {a b z : α} (hz : z ∈ cl M {a, b}) :
    ∃ z', ∀ u, M z u + M z' u = M a u + M b u := by
  obtain ⟨d, hd⟩ := h.compl a b z fun w => by
    rcases h.sq a w with e1 | e1 <;> rcases h.sq b w with e2 | e2 <;>
      rcases h.sq z w with e3 | e3 <;> simp only [e1, e2, e3] <;> norm_num
    · have := hz w (by simp [e1, e2])
      linarith
    · obtain ⟨w', hw'⟩ := h.negr w
      have := hz w' (by simp [e1, e2, hw'])
      rw [hw'] at this
      linarith
  exact ⟨d, fun u => by rw [hd]; ring⟩

private theorem f2_join1 (h : HSys M) {A : Set α} {g z : α} (hA : Face M A)
    (hz : z ∈ cl M (insert g A))
    (hzg : z ≠ g) : ∃ u ∈ A, z ∈ cl M {u, g} := by
  obtain ⟨g', hg'⟩ := h.negl g
  obtain ⟨w₀, h1, h2⟩ := f2_ne_pm h hzg.symm
  rcases h.sep A {g', z} hA.1 ⟨w₀, by simp [hg', h1, h2]⟩ with ⟨w, h3, h4⟩ | ⟨v, h3, h4⟩
  · have h5 : M z w = -1 := h4 z (by simp)
    have h6 : M g' w = -1 := h4 g' (by simp)
    rw [hg'] at h6
    have := hz w (by
      rintro a (rfl | ha)
      · linarith
      · exact h3 a ha)
    linarith
  · refine ⟨v, hA.2 h3, fun w hw => ?_⟩
    have hv : M v w = 1 := hw v (by simp)
    have hg : M g w = 1 := hw g (by simp)
    rcases h.sq z w with e | e
    · exact e
    · obtain ⟨w', hw'⟩ := h.negr w
      have := h4 w' (by simp [hg', hw', hg, e])
      rw [hw'] at this
      linarith

private theorem f2_join (h : HSys M) {A B : Set α} {z : α} (hA : Face M A) (hB : Face M B)
    (hAB : ∃ w, ∀ a ∈ A ∪ B, M a w = 1) (hz : z ∈ cl M (A ∪ B)) (hzA : z ∉ A) (hzB : z ∉ B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ z', ∀ u, M z u + M z' u = M a u + M b u := by
  obtain ⟨w₁, hw₁⟩ := hAB
  have : Nonempty β := ⟨w₁⟩
  obtain ⟨w₀, h1, h2⟩ := f2_sepF h (f2_face_single h z) hB (by simpa using hzB)
  have key : ∃ v ∈ A, z ∈ cl M (insert v B) := by
    rcases h.sep A {x | x = z ∨ ∃ b ∈ B, ∀ w, M x w = -M b w} hA.1 ⟨w₀, by
        rintro x (rfl | ⟨b, hb, hx⟩)
        · exact h1 _ rfl
        · rw [hx, h2 b hb, neg_neg]⟩ with ⟨w, h3, h4⟩ | ⟨v, h3, h4⟩
    · have h5 : M z w = -1 := h4 z (Or.inl rfl)
      have := hz w (by
        rintro a (ha | ha)
        · exact h3 a ha
        · obtain ⟨a', ha'⟩ := h.negl a
          have := h4 a' (Or.inr ⟨a, ha, ha'⟩)
          rw [ha'] at this
          linarith)
      linarith
    · refine ⟨v, hA.2 h3, fun w hw => ?_⟩
      rcases h.sq z w with e | e
      · exact e
      · obtain ⟨w', hw'⟩ := h.negr w
        have h5 := h4 w' (by
          rintro x (rfl | ⟨b, hb, hx⟩)
          · rw [hw', e, neg_neg]
          · rw [hx, hw', hw b (by simp [hb]), neg_neg])
        have h6 : M v w = 1 := hw v (by simp)
        rw [hw'] at h5
        linarith
  obtain ⟨v, hv, hzv⟩ := key
  obtain ⟨u, hu, hzu⟩ := f2_join1 h hB hzv (fun e => hzA (e ▸ hv))
  obtain ⟨z', hz'⟩ := f2_square h hzu
  exact ⟨v, hv, u, hu, z', fun w => by rw [hz' w]; ring⟩

private theorem f2_par (h : HSys M) {G F : Set α} (hf : FacetOf M G F) :
    ∃ s, (∀ a ∈ G, M a s = 1) ∧ ∀ a ∈ F, a ∉ G → M a s = -1 := by
  obtain ⟨x, hx, hxG⟩ := exists_of_ssubset hf.ssub
  obtain ⟨w₀, _⟩ := hf.left.1
  have : Nonempty β := ⟨w₀⟩
  obtain ⟨s, h1, h2⟩ := f2_sepF h hf.left (f2_face_single h x) (by rintro y hy rfl; exact hxG hy)
  refine ⟨s, h1, fun a ha haG => ?_⟩
  rcases h.sq a s with e | e
  · have := hf.gen a ha haG hx s (by
      rintro b (rfl | hb)
      · exact e
      · exact h1 b hb)
    have := h2 x rfl
    linarith
  · exact e

/-- Hansen–Lima 7.1: two points off a maximal face differ by two points of the face. -/
private theorem f2_exch (h : HSys M) {G F : Set α} (hf : FacetOf M G F) {x y : α} (hx : x ∈ F)
    (hxG : x ∉ G) (hy : y ∈ F) (hyG : y ∉ G) (hG : G.Nonempty) :
    ∃ a ∈ G, ∃ b ∈ G, ∀ u, M x u + M a u = M y u + M b u := by
  by_cases hxy : y = x
  · obtain ⟨a, ha⟩ := hG
    exact ⟨a, ha, a, ha, fun u => by rw [hxy]⟩
  obtain ⟨w₀, hw₀⟩ := hf.right.1
  have : Nonempty β := ⟨w₀⟩
  obtain ⟨a, ha, b, hb, y', hy'⟩ := f2_join h hf.left (f2_face_single h x)
    ⟨w₀, by
      rintro c (hc | rfl)
      · exact hw₀ c (hf.ssub.1 hc)
      · exact hw₀ _ hx⟩
    (by rw [union_singleton]; exact hf.gen x hx hxG hy) hyG (by simpa using hxy)
  obtain rfl : b = x := hb
  obtain ⟨s, h1, h2⟩ := f2_par h hf
  have hyF := (f2_mem_face hf.right (hf.ssub.1 ha) hx h hy').2
  refine ⟨a, ha, y', ?_, fun u => by rw [hy' u]; ring⟩
  by_contra hc
  have := hy' s
  rw [h1 a ha, h2 _ hx hxG, h2 y hy hyG, h2 y' hyF hc] at this
  linarith

/-- Every face avoiding a point extends to a maximal proper face avoiding it. -/
private theorem f2_exists_facet [Finite α] (h : HSys M) {A F : Set α} (hF : Face M F)
    (hA : Face M A)
    (hAF : A ⊆ F) {x : α} (hx : x ∈ F) (hxA : x ∉ A) : ∃ G, FacetOf M G F ∧ A ⊆ G ∧ x ∉ G := by
  obtain ⟨C, hC⟩ := (Set.toFinite {C : Set α | Face M C ∧ A ⊆ C ∧ C ⊆ F ∧ x ∉ C}).exists_maximal
    ⟨A, hA, subset_rfl, hAF, hxA⟩
  obtain ⟨⟨hC1, hC2, hC3, hC4⟩, hmax⟩ := hC
  obtain ⟨w₀, hw₀⟩ := hF.1
  have : Nonempty β := ⟨w₀⟩
  have key : ∀ t ∈ F, t ∉ C → x ∈ cl M (insert t C) := by
    intro t ht htC w hw
    by_contra hc
    have hf := (f2_face_inter h hF w).1
    have := hmax (y := {a | a ∈ F ∧ M a w = 1}) ⟨hf, fun a ha =>
      ⟨hAF ha, hw a (Or.inr (hC2 ha))⟩, fun a ha => ha.1, fun hh => hc hh.2⟩
      (fun a ha => ⟨hC3 ha, hw a (Or.inr ha)⟩)
    exact htC (this ⟨ht, hw t (Or.inl rfl)⟩)
  obtain ⟨c, hc1, hc2⟩ := f2_sepF h hC1 (f2_face_single h x) (by rintro y hy rfl; exact hC4 hy)
  have hcx : M x c = -1 := hc2 x rfl
  have hcC : ∀ a ∈ F, M a c = 1 → a ∈ C := by
    intro a ha hac
    exact hmax (y := {a | a ∈ F ∧ M a c = 1}) ⟨(f2_face_inter h hF c).1, fun a ha =>
      ⟨hAF ha, hc1 a (hC2 ha)⟩, fun a ha => ha.1, fun hh => by have := hh.2; linarith⟩
      (fun a ha => ⟨hC3 ha, hc1 a ha⟩) ⟨ha, hac⟩
  refine ⟨C, ⟨hC1, hF, ⟨hC3, fun hh => hC4 (hh hx)⟩, fun p hp hpC t ht w hw => ?_⟩, hC2, hC4⟩
  have hxw := key p hp hpC w hw
  rcases h.sq t w with e | e
  · exact e
  exfalso
  have htC : t ∉ C := fun hh => by have := hw t (Or.inr hh); linarith
  have hxt : x ≠ t := by rintro rfl; linarith
  obtain ⟨a, ha, b, hb, x', hx'⟩ := f2_join h hC1 (f2_face_single h t)
    ⟨w₀, by
      rintro c (hc | rfl)
      · exact hw₀ c (hC3 hc)
      · exact hw₀ _ ht⟩
    (by rw [union_singleton]; exact key t ht htC) hC4 (by simpa using hxt)
  obtain rfl : b = t := hb
  have hx'F := (f2_mem_face hF (hC3 ha) ht h hx').2
  have hbc : M b c = -1 := by
    rcases h.sq b c with e1 | e1
    · exact absurd (hcC b ht e1) htC
    · exact e1
  have e1 := hx' c
  rw [hcx, hc1 a ha, hbc] at e1
  have e2 := hx' w
  rw [hxw, hw a (Or.inr ha), e] at e2
  have := hw x' (Or.inr (hcC x' hx'F (by linarith)))
  linarith

private theorem f2_mface_symm {F G H : Set α} (hf : MFace M F G H) : MFace M F H G :=
  ⟨hf.snd, hf.fst, hf.disj.symm, by rw [union_comm]; exact hf.union⟩

/-- The heart of Hansen–Lima 7.10. -/
private theorem f2_core (h : HSys M) {F G H : Set α} (hf : MFace M F G H) {w s₁ s₂ f₃ f₄ : β}
    (hF : ∀ a ∈ F, M a w = 1) (h3 : ∀ a ∈ G, M a f₃ = 1)
    (h3' : ∀ a, M a w = 1 → a ∉ G → M a f₃ = -1) (h4 : ∀ a ∈ H, M a f₄ = 1)
    (h4' : ∀ a, M a w = 1 → a ∉ H → M a f₄ = -1)
    (hd : ∀ a, M a w = 1 → M a s₁ = -1 → M a s₂ = -1 → False) {p x₁ x₂ y₁ y₂ : α} (hp : p ∈ F)
    (hp1 : M p s₁ = 1) (hp2 : M p s₂ = 1) (hx₁ : x₁ ∈ H) (hx₂ : x₂ ∈ H) (hy₁ : M y₁ w = 1)
    (hy₁F : y₁ ∉ F) (hy₂ : M y₂ w = 1) (hy₂F : y₂ ∉ F)
    (e : ∀ u, M x₁ u + M y₁ u = M x₂ u + M y₂ u) (e11 : M x₁ s₁ = -1) (e21 : M x₂ s₁ = 1)
    (e12 : M x₁ s₂ = 1) (e22 : M x₂ s₂ = -1) : False := by
  have hGF : ∀ a ∈ G, a ∈ F := fun a ha => hf.fst.ssub.1 ha
  have hHF : ∀ a ∈ H, a ∈ F := fun a ha => hf.snd.ssub.1 ha
  have hGH : ∀ a ∈ G, a ∉ H := fun a ha hb => Set.disjoint_left.1 hf.disj ha hb
  have hHG : ∀ a ∈ H, a ∉ G := fun a ha hb => Set.disjoint_left.1 hf.disj hb ha
  have x13 : M x₁ f₃ = -1 := h3' x₁ (hF _ (hHF _ hx₁)) (hHG _ hx₁)
  have x14 : M x₁ f₄ = 1 := h4 x₁ hx₁
  -- a point of `H` with both signs positive
  obtain ⟨v, hvG, hv1⟩ : ∃ v ∈ G, M v s₁ = -1 := by
    by_contra hc
    push Not at hc
    have := hf.fst.gen x₂ (hHF _ hx₂) (hHG _ hx₂) (hHF _ hx₁) s₁ (by
      rintro a (rfl | ha)
      · exact e21
      · exact (h.sq a s₁).resolve_right (hc a ha))
    linarith
  have hv2 : M v s₂ = 1 := (h.sq v s₂).resolve_right (hd v (hF _ (hGF _ hvG)) hv1)
  obtain ⟨y, hyH, hy1, hy2⟩ : ∃ y ∈ H, M y s₁ = 1 ∧ M y s₂ = 1 := by
    have hpGH : p ∈ G ∪ H := by rw [hf.union]; exact hp
    rcases hpGH with hpG | hpH
    · obtain ⟨a, ha, b, hb, hab⟩ := f2_exch h hf.snd (hGF _ hvG) (hGH _ hvG) hp (hGH _ hpG)
        ⟨x₁, hx₁⟩
      have q1 := hab s₁
      have q2 := hab s₂
      rw [hv1, hp1] at q1
      rw [hv2, hp2] at q2
      have b1 : M b s₁ = -1 := by
        rcases h.sq a s₁ with t | t <;> rcases h.sq b s₁ with t' | t' <;> linarith
      have b2 : M b s₂ = 1 := (h.sq b s₂).resolve_right (hd b (hF _ (hHF _ hb)) b1)
      exact ⟨a, ha, by linarith, by linarith⟩
    · exact ⟨p, hpH, hp1, hp2⟩
  -- the auxiliary column
  obtain ⟨k, hk1, hk2⟩ : ∃ k, (∀ a, M a s₁ = -1 → M a f₃ = -1 → M a k = 1) ∧
      ∀ a, M a s₂ = 1 → M a f₄ = 1 → M a k = 1 := by
    obtain ⟨s₁', hs₁'⟩ := h.negr s₁
    obtain ⟨f₃', hf₃'⟩ := h.negr f₃
    rcases (f2_dual h).sep {s₁', f₃'} {s₂, f₄} ⟨x₁, by simp [hs₁', hf₃', e11, x13]⟩
      ⟨x₁, by simp [e12, x14]⟩ with ⟨a, h1, h2⟩ | ⟨k, h1, h2⟩
    · exfalso
      have q1 : M a s₁' = 1 := h1 _ (by simp)
      have q2 : M a f₃' = 1 := h1 _ (by simp)
      have q3 : M a s₂ = -1 := h2 _ (by simp)
      have q4 : M a f₄ = -1 := h2 _ (by simp)
      rw [hs₁'] at q1
      rw [hf₃'] at q2
      rcases h.sq a w with q | q
      · exact hd a q (by linarith) q3
      · obtain ⟨a', ha'⟩ := h.negl a
        have r3 : M a' f₃ = 1 := by rw [ha']; exact q2
        have r4 : M a' f₄ = 1 := by rw [ha', q4, neg_neg]
        have r : M a' w = 1 := by rw [ha', q, neg_neg]
        have i3 : a' ∈ G := by
          by_contra hc
          have := h3' a' r hc
          linarith
        have := h4' a' r (hGH _ i3)
        linarith
    · refine ⟨k, fun a q1 q2 => h1 a ?_, fun a q1 q2 => h2 a ?_⟩
      · simp [hs₁', hf₃', q1, q2]
      · simp [q1, q2]
  have hk1' : ∀ a, M a s₁ = 1 → M a f₃ = 1 → M a k = -1 := by
    intro a q1 q2
    obtain ⟨a', ha'⟩ := h.negl a
    have := hk1 a' (by rw [ha', q1]) (by rw [ha', q2])
    rw [ha'] at this
    linarith
  have hk2' : ∀ a, M a s₂ = -1 → M a f₄ = -1 → M a k = -1 := by
    intro a q1 q2
    obtain ⟨a', ha'⟩ := h.negl a
    have := hk2 a' (by rw [ha', q1, neg_neg]) (by rw [ha', q2, neg_neg])
    rw [ha'] at this
    linarith
  have kx1 : M x₁ k = 1 := hk2 _ e12 x14
  have y11 : M y₂ s₁ = -1 := by
    have := e s₁
    rcases h.sq y₁ s₁ with t | t <;> rcases h.sq y₂ s₁ with t' | t' <;> linarith
  have y12 : M y₁ s₂ = -1 := by
    have := e s₂
    rcases h.sq y₁ s₂ with t | t <;> rcases h.sq y₂ s₂ with t' | t' <;> linarith
  have ky2 : M y₂ k = 1 := hk1 _ y11 (h3' _ hy₂ fun hh => hy₂F (hGF _ hh))
  have ky1 : M y₁ k = -1 := hk2' _ y12 (h4' _ hy₁ fun hh => hy₁F (hHF _ hh))
  have kx2 : M x₂ k = -1 := by have := e k; linarith
  have ky : M y k = 1 := hk2 _ hy2 (h4 _ hyH)
  obtain ⟨c, hc, d, hdG, hcd⟩ := f2_exch h hf.fst (hHF _ hyH) (hHG _ hyH) (hHF _ hx₂) (hHG _ hx₂)
    ⟨v, hvG⟩
  have c2 : M c s₂ = -1 := by
    have := hcd s₂
    rcases h.sq c s₂ with t | t <;> rcases h.sq d s₂ with t' | t' <;> linarith
  have c1 : M c s₁ = 1 := (h.sq c s₁).resolve_right fun t => hd c (hF _ (hGF _ hc)) t c2
  have d1 : M d s₁ = 1 := by have := hcd s₁; linarith
  have kc := hk1' _ c1 (h3 _ hc)
  have kd := hk1' _ d1 (h3 _ hdG)
  have := hcd k
  linarith

/-- The property delivered by Part F1. -/
private def F2Good (M : α → β → ℝ) (F : Set α) : Prop :=
  ∀ G H, MFace M F G H → ∀ w, (∀ a ∈ F, M a w = 1) →
    Face M {a | M a w = 1 ∧ a ∉ F} ∧ Face M {a | M a w = 1 ∧ a ∉ G} ∧
    Face M {a | M a w = 1 ∧ a ∉ H}

private theorem f2_nosq_H [Finite α] (h : HSys M) {F G H : Set α} (hf : MFace M F G H)
    (hg : F2Good M F)
    {w : β} (hF : ∀ a ∈ F, M a w = 1) {x₁ x₂ y₁ y₂ : α} (hx₁ : x₁ ∈ H) (hx₂ : x₂ ∈ H)
    (hy₁ : M y₁ w = 1) (hy₁F : y₁ ∉ F) (hy₂ : M y₂ w = 1) (hy₂F : y₂ ∉ F)
    (e : ∀ u, M x₁ u + M y₁ u = M x₂ u + M y₂ u) : x₁ = x₂ := by
  by_contra hne
  have hHF : ∀ a ∈ H, a ∈ F := fun a ha => hf.snd.ssub.1 ha
  have hFF : Face M F := hf.fst.right
  have : Nonempty β := ⟨w⟩
  obtain ⟨F₁, hF₁, hx₂F₁, hx₁F₁⟩ := f2_exists_facet h hFF (f2_face_single h x₂)
    (by simpa using hHF _ hx₂) (hHF _ hx₁) (by simpa using hne)
  replace hx₂F₁ : x₂ ∈ F₁ := hx₂F₁ rfl
  obtain ⟨s₁, a1, b1⟩ := f2_par h hF₁
  have hA := (f2_face_inter h hFF s₁).2
  obtain ⟨F₂, hF₂, hAF₂, hx₂F₂⟩ := f2_exists_facet h hFF hA (fun a ha => ha.1) (hHF _ hx₂)
    (fun hh => by have := hh.2; have := a1 _ hx₂F₁; linarith)
  obtain ⟨s₂, a2, b2⟩ := f2_par h hF₂
  have e11 : M x₁ s₁ = -1 := b1 _ (hHF _ hx₁) hx₁F₁
  have e21 : M x₂ s₁ = 1 := a1 _ hx₂F₁
  have e12 : M x₁ s₂ = 1 := a2 _ (hAF₂ ⟨hHF _ hx₁, e11⟩)
  have e22 : M x₂ s₂ = -1 := b2 _ (hHF _ hx₂) hx₂F₂
  -- the two faces meet
  obtain ⟨p, hp1, hp2⟩ : ∃ p, p ∈ F₁ ∧ p ∈ F₂ := by
    by_contra hc
    push Not at hc
    have hsp : MFace M F F₁ F₂ := ⟨hF₁, hF₂, Set.disjoint_left.2 hc, by
      ext a
      constructor
      · rintro (ha | ha)
        · exact hF₁.ssub.1 ha
        · exact hF₂.ssub.1 ha
      · intro ha
        by_cases hh : a ∈ F₁
        · exact Or.inl hh
        · exact Or.inr (hAF₂ ⟨ha, b1 a ha hh⟩)⟩
    obtain ⟨-, hh, -⟩ := hg _ _ hsp w hF
    obtain ⟨t, t1, t2⟩ := f2_sepF h hF₁.left hh (fun a ha hb => hb.2 ha)
    have q := e t
    rw [t1 _ hx₂F₁, t2 _ ⟨hF _ (hHF _ hx₁), hx₁F₁⟩,
      t2 _ ⟨hy₁, fun hh => hy₁F (hF₁.ssub.1 hh)⟩, t2 _ ⟨hy₂, fun hh => hy₂F (hF₁.ssub.1 hh)⟩] at q
    linarith
  have hpF : p ∈ F := hF₁.ssub.1 hp1
  have hFn : ∀ a ∈ F, M a s₁ = -1 → M a s₂ = -1 → False := by
    intro a ha h1 h2
    have := a2 _ (hAF₂ ⟨ha, h1⟩)
    linarith
  -- change the facet
  have hW : Face M {a | M a w = 1} := ⟨⟨w, fun a ha => ha⟩, fun v hv => hv w fun a ha => ha⟩
  have hB₂ := (f2_face_inter h (f2_face_inter h hW s₁).1 s₂).1
  have hA' := (f2_face_inter h (f2_face_inter h hW s₁).2 s₂).2
  set B₂ : Set α := {a | a ∈ {a | a ∈ {a | M a w = 1} ∧ M a s₁ = 1} ∧ M a s₂ = 1} with hB₂d
  have hun : ∃ u, ∀ a ∈ F ∪ B₂, M a u = 1 := ⟨w, by
    rintro a (ha | ha)
    · exact hF a ha
    · exact ha.1.1⟩
  obtain ⟨ξ, hξ1, hξ2⟩ := f2_sepF h (f2_face_cl hun) hA' (by
    rintro y hy ⟨⟨hy0, hy1⟩, hy2⟩
    have hyF : y ∉ F := fun hh => hFn y hh hy1 hy2
    have hyB : y ∉ B₂ := fun hh => by have := hh.2; linarith
    obtain ⟨b, hb, c, hc, y', hy'⟩ := f2_join h hFF hB₂ hun hy hyF hyB
    have q1 := hy' s₁
    have q2 := hy' s₂
    rw [hy1, hc.1.2] at q1
    rw [hy2, hc.2] at q2
    refine hFn b hb ?_ ?_
    · rcases h.sq b s₁ with t | t <;> rcases h.sq y' s₁ with t' | t' <;> linarith
    · rcases h.sq b s₂ with t | t <;> rcases h.sq y' s₂ with t' | t' <;> linarith)
  have hξF : ∀ a ∈ F, M a ξ = 1 := fun a ha => hξ1 a (f2_subset_cl _ (Or.inl ha))
  have hξB : ∀ a, M a w = 1 → M a s₁ = 1 → M a s₂ = 1 → M a ξ = 1 := fun a q q1 q2 =>
    hξ1 a (f2_subset_cl _ (Or.inr ⟨⟨q, q1⟩, q2⟩))
  have hd : ∀ a, M a ξ = 1 → M a s₁ = -1 → M a s₂ = -1 → False := by
    intro a q q1 q2
    rcases h.sq a w with t | t
    · have := hξ2 a ⟨⟨t, q1⟩, q2⟩
      linarith
    · obtain ⟨a', ha'⟩ := h.negl a
      have := hξB a' (by rw [ha', t, neg_neg]) (by rw [ha', q1, neg_neg])
        (by rw [ha', q2, neg_neg])
      rw [ha'] at this
      linarith
  obtain ⟨-, hZG, hZH⟩ := hg _ _ hf ξ hξF
  obtain ⟨f₃, c3, d3⟩ := f2_sepF h hf.fst.left hZG (fun a ha hb => hb.2 ha)
  obtain ⟨f₄, c4, d4⟩ := f2_sepF h hf.snd.left hZH (fun a ha hb => hb.2 ha)
  have hcore : ∀ y₁ y₂, M y₁ ξ = 1 → y₁ ∉ F → M y₂ ξ = 1 → y₂ ∉ F →
      (∀ u, M x₁ u + M y₁ u = M x₂ u + M y₂ u) → False := fun y₁ y₂ q1 q2 q3 q4 q5 =>
    f2_core h hf hξF c3 (fun a t t' => d3 a ⟨t, t'⟩) c4 (fun a t t' => d4 a ⟨t, t'⟩) hd hpF
      (a1 _ hp1) (a2 _ hp2) hx₁ hx₂ q1 q2 q3 q4 q5 e11 e21 e12 e22
  have eξ := e ξ
  rw [hξF _ (hHF _ hx₁), hξF _ (hHF _ hx₂)] at eξ
  rcases h.sq y₁ ξ with t | t
  · exact hcore y₁ y₂ t hy₁F (by linarith) hy₂F e
  · obtain ⟨z₁, hz₁⟩ := h.negl y₁
    obtain ⟨z₂, hz₂⟩ := h.negl y₂
    refine hcore z₂ z₁ (by rw [hz₂]; linarith) (fun hh => ?_) (by rw [hz₁]; linarith)
      (fun hh => ?_) (fun u => by rw [hz₁, hz₂]; linarith [e u])
    · have := hF _ hh
      rw [hz₂] at this
      linarith
    · have := hF _ hh
      rw [hz₁] at this
      linarith

private theorem f2_nosq [Finite α] (h : HSys M) {F G H : Set α} (hf : MFace M F G H)
    (hg : F2Good M F)
    {w : β} (hF : ∀ a ∈ F, M a w = 1) {x₁ x₂ y₁ y₂ : α} (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F)
    (hy₁ : M y₁ w = 1) (hy₁F : y₁ ∉ F) (hy₂ : M y₂ w = 1) (hy₂F : y₂ ∉ F)
    (e : ∀ u, M x₁ u + M y₁ u = M x₂ u + M y₂ u) : x₁ = x₂ := by
  have hGF : ∀ a ∈ G, a ∈ F := fun a ha => hf.fst.ssub.1 ha
  have hHF : ∀ a ∈ H, a ∈ F := fun a ha => hf.snd.ssub.1 ha
  have hGH : ∀ a ∈ G, a ∉ H := fun a ha hb => Set.disjoint_left.1 hf.disj ha hb
  obtain ⟨-, -, hZH⟩ := hg _ _ hf w hF
  obtain ⟨f₄, c4, d4⟩ := f2_sepF h hf.snd.left hZH (fun a ha hb => hb.2 ha)
  have q := e f₄
  rw [d4 y₁ ⟨hy₁, fun hh => hy₁F (hHF _ hh)⟩, d4 y₂ ⟨hy₂, fun hh => hy₂F (hHF _ hh)⟩] at q
  have h1 : x₁ ∈ G ∪ H := by rw [hf.union]; exact hx₁
  have h2 : x₂ ∈ G ∪ H := by rw [hf.union]; exact hx₂
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact f2_nosq_H h (f2_mface_symm hf) hg hF h1 h2 hy₁ hy₁F hy₂ hy₂F e
  · have := d4 x₁ ⟨hF _ hx₁, hGH _ h1⟩
    have := c4 x₂ h2
    linarith
  · have := d4 x₂ ⟨hF _ hx₂, hGH _ h2⟩
    have := c4 x₁ h1
    linarith
  · exact f2_nosq_H h hf hg hF h1 h2 hy₁ hy₁F hy₂ hy₂F e

/-- For negation-closed `S` satisfying pairwise separation (`cl M {a, b} ⊆ {a, b}` for `a ∈ S`,
`b ∉ S`), rows outside `S` never enter `cl M A` when `A ⊆ S` has a column equal to `1` on `A`. -/
private theorem f2_cl_sub [Finite α] (h : HSys M) {S : Set α}
    (hS : ∀ a ∈ S, ∀ b, (∀ w, M b w = -M a w) → b ∈ S)
    (hp : ∀ a ∈ S, ∀ b ∉ S, cl M {a, b} ⊆ {a, b}) {A : Set α} (hA : A ⊆ S)
    (hf : ∃ w, ∀ a ∈ A, M a w = 1) {v : α} (hv : v ∈ cl M A) : v ∈ S := by
  by_contra hvS
  obtain ⟨w₀, hw₀⟩ := hf
  obtain ⟨B, hB⟩ := (Set.toFinite {B : Set α | B ⊆ A ∧ v ∈ cl M B}).exists_minimal
    ⟨A, subset_rfl, hv⟩
  obtain ⟨⟨hBA, hvB⟩, hmin⟩ := hB
  rcases B.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · obtain ⟨w', hw'⟩ := h.negr w₀
    have h1 := hvB w₀ (by simp)
    have h2 := hvB w' (by simp)
    rw [hw'] at h2
    linarith
  have hvC : v ∉ cl M (B \ {u}) := fun hh =>
    (hmin (y := B \ {u}) ⟨fun a ha => hBA ha.1, hh⟩ (fun a ha => ha.1) hu).2 rfl
  obtain ⟨u', hu'⟩ := h.negl u
  have huS : u ∈ S := hA (hBA hu)
  have hu'S : u' ∈ S := hS u huS u' hu'
  obtain ⟨w₁, hw₁, hw₁'⟩ := f2_ne_pm h (a := u) (b := v) (by rintro rfl; exact hvS huS)
  rcases h.sep (B \ {u}) {u', v} ⟨w₀, fun a ha => hw₀ a (hBA ha.1)⟩
    ⟨w₁, by simp [hu', hw₁, hw₁']⟩ with ⟨w, h1, h2⟩ | ⟨z, h1, h2⟩
  · have q1 := h2 u' (by simp)
    have q2 := h2 v (by simp)
    rw [hu'] at q1
    have := hvB w (by
      intro a ha
      by_cases hau : a = u
      · rw [hau]
        linarith
      · exact h1 a ⟨ha, hau⟩)
    linarith
  · rcases hp u' hu'S v hvS h2 with rfl | hz
    · have := h1 w₀ fun a ha => hw₀ a (hBA ha.1)
      rw [hu', hw₀ u (hBA hu)] at this
      linarith
    · obtain rfl : z = v := hz
      exact hvC h1

private theorem f2_splits [Finite α] (h : HSys M) {S : Set α}
    (hS : ∀ a ∈ S, ∀ b, (∀ w, M b w = -M a w) → b ∈ S)
    (hp : ∀ a ∈ S, ∀ b ∉ S, cl M {a, b} ⊆ {a, b}) (h1 : S.Nonempty) (h2 : Sᶜ.Nonempty) :
    Splits M S := by
  have hS' : ∀ a ∈ Sᶜ, ∀ b, (∀ w, M b w = -M a w) → b ∈ Sᶜ := fun a ha b hb hh =>
    ha (hS b hh a fun w => by rw [hb, neg_neg])
  have hp' : ∀ a ∈ Sᶜ, ∀ b ∉ Sᶜ, cl M {a, b} ⊆ {a, b} := fun a ha b hb => by
    rw [Set.pair_comm]
    exact hp b (not_not.1 hb) a ha
  refine ⟨h1, h2, fun w u => ?_⟩
  obtain ⟨u', hu'⟩ := h.negr u
  rcases h.sep {a | a ∈ S ∧ M a w = 1} {a | a ∈ Sᶜ ∧ M a u = -1} ⟨w, fun a ha => ha.2⟩
    ⟨u', fun a ha => by rw [hu', ha.2, neg_neg]⟩ with ⟨t, t1, t2⟩ | ⟨v, v1, v2⟩
  · refine ⟨t, fun a ha => ?_, fun a ha => ?_⟩
    · rcases h.sq a w with q | q
      · rw [q, t1 a ⟨ha, q⟩]
      · obtain ⟨a', ha'⟩ := h.negl a
        have := t1 a' ⟨hS a ha a' ha', by rw [ha', q, neg_neg]⟩
        rw [ha'] at this
        linarith
    · rcases h.sq a u with q | q
      · obtain ⟨a', ha'⟩ := h.negl a
        have := t2 a' ⟨hS' a ha a' ha', by rw [ha', q]⟩
        rw [ha'] at this
        linarith
      · rw [q, t2 a ⟨ha, q⟩]
  · have i1 : {a | a ∈ S ∧ M a w = 1} ⊆ S := fun a ha => ha.1
    have i2 : {a | a ∈ Sᶜ ∧ M a u = -1} ⊆ Sᶜ := fun a ha => ha.1
    exact absurd (f2_cl_sub h hS hp i1 ⟨w, fun a ha => ha.2⟩ v1)
      (f2_cl_sub h hS' hp' i2 ⟨u', fun a ha => by rw [hu', ha.2, neg_neg]⟩ v2)

/-- A good face that is not a whole facet splits off. -/
private theorem f2_split_of_ne [Finite α] (h : HSys M) {F G H : Set α} (hf : MFace M F G H)
    (hg : F2Good M F) {w : β} (hF : ∀ a ∈ F, M a w = 1) (hne : ∃ a, M a w = 1 ∧ a ∉ F) :
    ∃ S, Splits M S := by
  obtain ⟨hZ, -, -⟩ := hg _ _ hf w hF
  obtain ⟨f, f1, f2⟩ := f2_sepF h hf.fst.right hZ (fun a ha hb => hb.2 ha)
  have hS : ∀ a, (a ∈ F ∨ ∃ b ∈ F, ∀ u, M a u = -M b u) → ∀ b, (∀ w, M b w = -M a w) →
      (b ∈ F ∨ ∃ c ∈ F, ∀ u, M b u = -M c u) := by
    rintro a (ha | ⟨c, hc, hac⟩) b hb
    · exact Or.inr ⟨a, ha, hb⟩
    · left
      rwa [h.injl b c fun u => by rw [hb, hac, neg_neg]]
  have key : ∀ a ∈ F, ∀ b, ¬(b ∈ F ∨ ∃ c ∈ F, ∀ u, M b u = -M c u) → ∀ z ∈ cl M {a, b},
      z = a ∨ z = b := by
    intro a ha b hb z hz
    push Not at hb
    obtain ⟨z', hz'⟩ := f2_square h hz
    have ew := hz' w
    have ef := hz' f
    rw [hF a ha] at ew
    rw [f1 a ha] at ef
    have hneg : ∀ c d, (∀ u, M c u = -M d u) → M d w = 1 → c = b → d ∉ F := by
      rintro c d hcd hd rfl hdF
      obtain ⟨u, hu⟩ := hb.2 d hdF
      exact hu (hcd u)
    rcases h.sq b w with t | t
    · have fb := f2 b ⟨t, hb.1⟩
      have zw : M z w = 1 := by
        rcases h.sq z w with q | q <;> rcases h.sq z' w with q' | q' <;> linarith
      have zw' : M z' w = 1 := by linarith
      by_cases hzF : z ∈ F
      · have hz'F : z' ∉ F := fun hh => by have := f1 z hzF; have := f1 z' hh; linarith
        exact Or.inl (f2_nosq h hf hg hF ha hzF t hb.1 zw' hz'F fun u => by rw [hz' u]).symm
      · have hz'F : z' ∈ F := by
          by_contra hh
          have := f2 z ⟨zw, hzF⟩
          have := f2 z' ⟨zw', hh⟩
          linarith
        have := f2_nosq h hf hg hF ha hz'F t hb.1 zw hzF fun u => by linarith [hz' u]
        subst this
        exact Or.inr (h.injl z b fun u => by linarith [hz' u])
    · obtain ⟨c, hc⟩ := h.negl b
      have hcw : M c w = 1 := by rw [hc, t, neg_neg]
      have hcF : c ∉ F := hneg b c (fun u => by rw [hc, neg_neg]) hcw rfl
      have fc := f2 c ⟨hcw, hcF⟩
      rw [hc] at fc
      rcases h.sq z w with q | q
      · have zw' : M z' w = -1 := by linarith
        obtain ⟨q', hq'⟩ := h.negl z'
        have hqw : M q' w = 1 := by rw [hq', zw', neg_neg]
        have hzF : z ∈ F := by
          by_contra hh
          have t1 := f2 z ⟨q, hh⟩
          rcases h.sq z' f with t2 | t2 <;> linarith
        have hqF : q' ∉ F := fun hh => by
          have t1 := f1 z hzF
          have t2 := f1 q' hh
          rw [hq'] at t2
          linarith
        exact Or.inl (f2_nosq h hf hg hF ha hzF hqw hqF hcw hcF fun u => by
          rw [hq', hc]; linarith [hz' u]).symm
      · have zw' : M z' w = 1 := by linarith
        obtain ⟨q', hq'⟩ := h.negl z
        have hqw : M q' w = 1 := by rw [hq', q, neg_neg]
        have hzF : z' ∈ F := by
          by_contra hh
          have t1 := f2 z' ⟨zw', hh⟩
          rcases h.sq z f with t2 | t2 <;> linarith
        have hqF : q' ∉ F := fun hh => by
          have t1 := f1 z' hzF
          have t2 := f1 q' hh
          rw [hq'] at t2
          linarith
        have haz := f2_nosq h hf hg hF ha hzF hqw hqF hcw hcF fun u => by
          rw [hq', hc]; linarith [hz' u]
        subst haz
        exact Or.inr (h.injl z b fun u => by linarith [hz' u])
  refine ⟨{a | a ∈ F ∨ ∃ b ∈ F, ∀ u, M a u = -M b u}, f2_splits h hS ?_ ?_ ?_⟩
  · rintro a (ha | ⟨c, hc, hac⟩) b hb z hz
    · exact key a ha b hb z hz
    · obtain ⟨b', hb'⟩ := h.negl b
      obtain ⟨z', hz'⟩ := h.negl z
      have hb'S : ¬(b' ∈ F ∨ ∃ c ∈ F, ∀ u, M b' u = -M c u) := fun hh =>
        hb (hS b' hh b fun u => by rw [hb', neg_neg])
      have := key c hc b' hb'S z' (by
        intro u hu
        obtain ⟨u', hu'⟩ := h.negr u
        have q1 := hu c (by simp)
        have q2 := hu b' (by simp)
        have := hz u' (by
          rintro x (rfl | rfl)
          · rw [hu', hac, q1, neg_neg]
          · rw [hb'] at q2
            rw [hu', q2])
        rw [hu'] at this
        rw [hz', this])
      rcases this with e | e
      · exact Or.inl (h.injl z a fun u => by rw [hac, ← e, hz', neg_neg])
      · exact Or.inr (h.injl z b fun u => by
          have := hb' u
          rw [← e, hz'] at this
          linarith)
  · obtain ⟨x, hx, -⟩ := exists_of_ssubset hf.fst.ssub
    exact ⟨x, Or.inl hx⟩
  · obtain ⟨z, hz1, hz2⟩ := hne
    refine ⟨z, ?_⟩
    rintro (hh | ⟨c, hc, hzc⟩)
    · exact hz2 hh
    · have := hzc w
      rw [hF c hc] at this
      linarith

/-- Two rows whose sign combinations span closed pairs. -/
private structure F2Perp (M : α → β → ℝ) (a b : α) : Prop where
  c1 : cl M {a, b} ⊆ {a, b}
  c2 : ∀ b', (∀ w, M b' w = -M b w) → cl M {a, b'} ⊆ {a, b'}
  n1 : ∃ w, M a w = 1 ∧ M b w = -1
  n2 : ∃ w, M a w = 1 ∧ M b w = 1

private theorem F2Perp.negr (h : HSys M) {a b b' : α} (hp : F2Perp M a b)
    (hb : ∀ w, M b' w = -M b w) :
    F2Perp M a b' where
  c1 := hp.c2 b' hb
  c2 c hc := by
    rw [h.injl c b fun w => by rw [hc, hb, neg_neg]]
    exact hp.c1
  n1 := by
    obtain ⟨w, h1, h2⟩ := hp.n2
    exact ⟨w, h1, by rw [hb, h2]⟩
  n2 := by
    obtain ⟨w, h1, h2⟩ := hp.n1
    exact ⟨w, h1, by rw [hb, h2, neg_neg]⟩

private theorem F2Perp.symm (h : HSys M) {a b : α} (hp : F2Perp M a b) : F2Perp M b a where
  c1 := by
    rw [Set.pair_comm]
    exact hp.c1
  c2 a' ha' := by
    intro z hz
    obtain ⟨b', hb'⟩ := h.negl b
    obtain ⟨z', hz'⟩ := h.negl z
    have := hp.c2 b' hb' (show z' ∈ cl M {a, b'} by
      intro u hu
      obtain ⟨u', hu'⟩ := h.negr u
      have q1 := hu a (by simp)
      have q2 := hu b' (by simp)
      have := hz u' (by
        rintro x (rfl | rfl)
        · rw [hb'] at q2
          rw [hu', q2]
        · rw [hu', ha', q1, neg_neg])
      rw [hu'] at this
      rw [hz', this])
    rcases this with e | e
    · exact Or.inr (h.injl z a' fun u => by rw [ha', ← e, hz', neg_neg])
    · exact Or.inl (h.injl z b fun u => by
        have := hb' u
        rw [← e, hz'] at this
        linarith)
  n1 := by
    obtain ⟨w, h1, h2⟩ := hp.n1
    obtain ⟨w', hw'⟩ := h.negr w
    exact ⟨w', by rw [hw', h2, neg_neg], by rw [hw', h1]⟩
  n2 := by
    obtain ⟨w, h1, h2⟩ := hp.n2
    exact ⟨w, h2, h1⟩

/-- A closed pair of rows gives a maximal proper face in the dual system. -/
private theorem f2_dual_facet {x y : α} (hc : cl M {x, y} ⊆ {x, y})
    (hn : ∃ f, M x f = 1 ∧ M y f = -1) :
    FacetOf (fun w a => M a w) {f | M x f = 1 ∧ M y f = 1} {f | M x f = 1} where
  left := ⟨⟨x, fun f hf => hf.1⟩, fun v hv => ⟨hv x fun f hf => hf.1, hv y fun f hf => hf.2⟩⟩
  right := ⟨⟨x, fun f hf => hf⟩, fun v hv => hv x fun f hf => hf⟩
  ssub := by
    refine ⟨fun f hf => hf.1, fun hh => ?_⟩
    obtain ⟨f, h1, h2⟩ := hn
    have := (hh h1).2
    linarith
  gen f hf hfS g hg a ha := by
    have hf1 : M x f = 1 := hf
    have hg1 : M x g = 1 := hg
    have h1 : a ∈ cl M {x, y} := fun w hw =>
      ha w (Or.inr ⟨hw x (by simp), hw y (by simp)⟩)
    rcases hc h1 with rfl | hay
    · exact hg1
    · obtain rfl : a = y := hay
      exact absurd ⟨hf1, ha f (Or.inl rfl)⟩ hfS

private theorem f2_key (h : HSys M) {w b g : β} (hp : F2Perp (fun w a => M a w) w b)
    (h1 : ∃ a, M a w = 1 ∧ M a g = 1) (h2 : ∃ a, M a g ≠ M a b) :
    ∃ v, M v w = 1 ∧ M v b = -1 ∧ M v g = 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨b', hb'⟩ := h.negr b
  obtain ⟨g', hg'⟩ := h.negr g
  have := hp.c2 b' hb' (show g' ∈ cl (fun w a => M a w) {w, b'} by
    intro a ha
    have q1 : M a w = 1 := ha w (by simp)
    have q2 : M a b' = 1 := ha b' (by simp)
    rw [hb'] at q2
    have := (h.sq a g).resolve_left (hc a q1 (by linarith))
    change M a g' = 1
    rw [hg', this, neg_neg])
  rcases this with e | e
  · obtain ⟨a, q1, q2⟩ := h1
    rw [← e, hg'] at q1
    linarith
  · obtain ⟨a, ha⟩ := h2
    apply ha
    have := hb' a
    rw [← show g' = b' from e, hg'] at this
    linarith

private theorem f2_caseA (h : HSys M) {x₀ x₁ : α} {w b : β} (hx : F2Perp M x₀ x₁)
    (hw : F2Perp (fun w a => M a w) w b) (w0 : M x₀ w = 1) (b0 : M x₀ b = 1)
    (w1 : M x₁ w = 1) (b1 : M x₁ b = 1) : False := by
  obtain ⟨x₁', hx₁'⟩ := h.negl x₁
  have hx' := hx.negr h hx₁'
  have hfac := f2_dual_facet hx'.c1 hx'.n1
  obtain ⟨f, hf1, hf2⟩ := hx'.n2
  obtain ⟨g, hg, k, hk, e⟩ := f2_exch (f2_dual h) hfac (x := w) (y := b) w0
    (fun hh => by have := hh.2; rw [hx₁', w1] at this; linarith) b0
    (fun hh => by have := hh.2; rw [hx₁', b1] at this; linarith) ⟨f, hf1, hf2⟩
  obtain ⟨v, v1, v2, v3⟩ := f2_key h hw ⟨x₀, w0, hg.1⟩ ⟨x₁', by
    rw [hg.2, hx₁', b1]
    norm_num⟩
  have := e v
  simp only [v1, v2, v3] at this
  rcases h.sq v k with t | t <;> linarith

private theorem f2_caseB [Finite β] (h : HSys M) {x₀ x₁ : α} {w b g₀ : β} (hx : F2Perp M x₀ x₁)
    (hw : F2Perp (fun w a => M a w) w b) (w0 : M x₀ w = 1) (b0 : M x₀ b = 1)
    (w1 : M x₁ w = 1) (b1 : M x₁ b = -1) (g0 : M x₀ g₀ = 1) (g1 : M x₁ g₀ = 1) (hne : g₀ ≠ w) :
    False := by
  have hd := f2_dual h
  have : Nonempty α := ⟨x₀⟩
  obtain ⟨x₁', hx₁'⟩ := h.negl x₁
  have hx' := hx.negr h hx₁'
  have hH := f2_dual_facet hx.c1 hx.n1
  have hH' := f2_dual_facet hx'.c1 hx'.n1
  obtain ⟨N₀, hN, hgN, hwN⟩ := f2_exists_facet hd hH.left (f2_face_single hd g₀)
    (by rintro f rfl; exact ⟨g0, g1⟩) (x := w) ⟨w0, w1⟩ (fun hh => hne (Eq.symm hh))
  replace hgN : g₀ ∈ N₀ := hgN rfl
  have hNH : ∀ f ∈ N₀, M x₀ f = 1 ∧ M x₁ f = 1 := fun f hf => hN.ssub.1 hf
  obtain ⟨m, m1, m2⟩ := f2_sepF hd hN.left (B := {w, b}) ⟨⟨x₀, by
      rintro f (rfl | rfl)
      · exact w0
      · exact b0⟩, hw.c1⟩ (by
    rintro f hf (rfl | rfl)
    · exact hwN hf
    · have := (hNH _ hf).2
      linarith)
  replace m1 : ∀ f ∈ N₀, M m f = 1 := m1
  have mw : M m w = -1 := m2 w (by simp)
  have mb : M m b = -1 := m2 b (by simp)
  obtain ⟨h', h'0, h'1, h'm⟩ : ∃ h', M x₀ h' = 1 ∧ M x₁ h' = -1 ∧ M m h' = 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨m', hm'⟩ := h.negl m
    have := hH'.gen w w0 (fun hh => by have := hh.2; rw [hx₁', w1] at this; linarith) g0 m' (by
      rintro f (rfl | hf)
      · change M m' f = 1
        rw [hm', mw, neg_neg]
      · change M m' f = 1
        have q := hf.2
        rw [hx₁'] at q
        rw [hm', (h.sq m f).resolve_left (hc f hf.1 (by linarith)), neg_neg])
    change M m' g₀ = 1 at this
    rw [hm', m1 _ hgN] at this
    linarith
  have mH : ∀ f, M x₀ f = 1 → M x₁ f = 1 → f ∉ N₀ → M m f = -1 := by
    intro f q0 q1 qN
    by_contra hc
    have := hN.gen f ⟨q0, q1⟩ qN (show w ∈ _ from ⟨w0, w1⟩) m (by
      rintro c (rfl | hc')
      · exact (h.sq m c).resolve_right hc
      · exact m1 c hc')
    change M m w = 1 at this
    linarith
  have hfac : FacetOf (fun w a => M a w) {f | f ∈ {f | M x₀ f = 1} ∧ M m f = 1}
      {f | M x₀ f = 1} := by
    refine ⟨(f2_face_inter hd hH.right m).1, hH.right, ⟨fun f hf => hf.1, fun hh => ?_⟩, ?_⟩
    · have := (hh w0).2
      linarith
    · intro f hf hfM t ht v hv
      have hfm : M m f = -1 := (h.sq m f).resolve_left fun q => hfM ⟨hf, q⟩
      have vM : ∀ c, M x₀ c = 1 → M m c = 1 → M v c = 1 := fun c q q' => hv c (Or.inr ⟨q, q'⟩)
      have vf : M v f = 1 := hv f (Or.inl rfl)
      by_cases hex : ∃ p, M x₀ p = 1 ∧ M x₁ p = 1 ∧ p ∉ N₀ ∧ M v p = 1
      · obtain ⟨p, p0, p1, pN, pv⟩ := hex
        have vH : ∀ c, M x₀ c = 1 → M x₁ c = 1 → M v c = 1 := fun c q q' =>
          hN.gen p ⟨p0, p1⟩ pN (show c ∈ _ from ⟨q, q'⟩) v (by
            rintro c' (rfl | hc')
            · exact pv
            · exact vM c' (hNH _ hc').1 (m1 _ hc'))
        exact hH.gen h' h'0 (fun hh => by have := hh.2; linarith) ht v (by
          rintro c' (rfl | hc')
          · exact vM _ h'0 h'm
          · exact vH c' hc'.1 hc'.2)
      · push Not at hex
        exfalso
        have vm : ∀ c, M x₀ c = 1 → M x₁ c = 1 → M v c = M m c := by
          intro c q q'
          by_cases hcN : c ∈ N₀
          · rw [m1 c hcN, vM c q (m1 c hcN)]
          · rw [mH c q q' hcN, (h.sq v c).resolve_left (hex c q q' hcN)]
        have hf1 : M x₁ f ≠ 1 := fun q => by have := vm f hf q; linarith
        obtain ⟨p, hp, q, hq, e⟩ := f2_exch hd hH (x := h') (y := f) h'0
          (fun hh => by have := hh.2; linarith) hf (fun hh => hf1 hh.2) ⟨w, w0, w1⟩
        have em := e m
        have ev := e v
        simp only [h'm, hfm] at em
        simp only [vM _ h'0 h'm, vf, vm p hp.1 hp.2, vm q hq.1 hq.2] at ev
        linarith
  obtain ⟨g, hg, k, hk, e⟩ := f2_exch hd hfac (x := w) (y := b) w0
    (fun hh => by have := hh.2; linarith) b0 (fun hh => by have := hh.2; linarith)
    ⟨h', h'0, h'm⟩
  obtain ⟨v, v1, v2, v3⟩ := f2_key h hw ⟨x₀, w0, hg.1⟩ ⟨m, by
    rw [show M m g = 1 from hg.2, mb]
    norm_num⟩
  have := e v
  simp only [v1, v2, v3] at this
  rcases h.sq v k with t | t <;> linarith

/-- Mixed signs: only the rank two system survives, and it splits. -/
private theorem f2_caseC [Finite β] (h : HSys M) {x₀ x₁ : α} {w b : β} (hx : F2Perp M x₀ x₁)
    (hw : F2Perp (fun w a => M a w) w b) (w0 : M x₀ w = 1) (b0 : M x₀ b = 1)
    (w1 : M x₁ w = 1) (b1 : M x₁ b = -1) : ∃ S, Splits M S := by
  obtain ⟨x₁', hx₁'⟩ := h.negl x₁
  obtain ⟨x₀', hx₀'⟩ := h.negl x₀
  obtain ⟨w', hw'⟩ := h.negr w
  obtain ⟨b', hb'⟩ := h.negr b
  have H1 : ∀ g, M x₀ g = 1 → M x₁ g = 1 → g = w := fun g g0 g1 => by
    by_contra hne
    exact f2_caseB h hx hw w0 b0 w1 b1 g0 g1 hne
  have H2 : ∀ g, M x₀ g = 1 → M x₁ g = -1 → g = b := fun g g0 g1 => by
    by_contra hne
    exact f2_caseB h (hx.negr h hx₁') (hw.symm (f2_dual h)) b0 w0 (by rw [hx₁', b1, neg_neg])
      (by rw [hx₁', w1]) g0 (by rw [hx₁', g1, neg_neg]) hne
  have hcol : ∀ g, g = w ∨ g = b ∨ g = w' ∨ g = b' := by
    intro g
    obtain ⟨g', hg'⟩ := h.negr g
    rcases h.sq x₀ g with q | q <;> rcases h.sq x₁ g with q' | q'
    · exact Or.inl (H1 g q q')
    · exact Or.inr (Or.inl (H2 g q q'))
    · refine Or.inr (Or.inr (Or.inr (h.injr _ _ fun a => ?_)))
      rw [hb', ← H2 g' (by rw [hg', q, neg_neg]) (by rw [hg', q']), hg', neg_neg]
    · refine Or.inr (Or.inr (Or.inl (h.injr _ _ fun a => ?_)))
      rw [hw', ← H1 g' (by rw [hg', q, neg_neg]) (by rw [hg', q', neg_neg]), hg', neg_neg]
  have hext : ∀ a c, M a w = M c w → M a b = M c b → a = c := fun a c q q' =>
    h.injl a c fun g => by
      rcases hcol g with rfl | rfl | rfl | rfl
      · exact q
      · exact q'
      · rw [hw', hw', q]
      · rw [hb', hb', q']
  have hrow : ∀ a, a ∉ ({x₀, x₀'} : Set α) → a = x₁ ∨ a = x₁' := by
    intro a ha
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at ha
    rcases h.sq a w with q | q <;> rcases h.sq a b with q' | q'
    · exact absurd (hext a x₀ (by rw [q, w0]) (by rw [q', b0])) ha.1
    · exact Or.inl (hext a x₁ (by rw [q, w1]) (by rw [q', b1]))
    · exact Or.inr (hext a x₁' (by rw [q, hx₁', w1]) (by rw [q', hx₁', b1, neg_neg]))
    · exact absurd (hext a x₀' (by rw [q, hx₀', w0]) (by rw [q', hx₀', b0])) ha.2
  refine ⟨{x₀, x₀'}, ⟨x₀, by simp⟩, ⟨x₁, ?_⟩, fun f g => ?_⟩
  · rintro (rfl | hh)
    · linarith
    · obtain rfl : x₁ = x₀' := hh
      rw [hx₀', w0] at w1
      linarith
  · obtain ⟨t, t0, t1⟩ : ∃ t, M x₀ t = M x₀ f ∧ M x₁ t = M x₁ g := by
      rcases h.sq x₀ f with q | q <;> rcases h.sq x₁ g with q' | q' <;> rw [q, q']
      · exact ⟨w, w0, w1⟩
      · exact ⟨b, b0, b1⟩
      · exact ⟨b', by rw [hb', b0], by rw [hb', b1, neg_neg]⟩
      · exact ⟨w', by rw [hw', w0], by rw [hw', w1]⟩
    refine ⟨t, ?_, fun a ha => ?_⟩
    · rintro a (rfl | rfl)
      · exact t0
      · rw [hx₀', hx₀', t0]
    · rcases hrow a ha with rfl | rfl
      · exact t1
      · rw [hx₁', hx₁', t1]

/-- Hansen–Lima 7.6, together with the planar case. -/
private theorem f2_both [Finite β] (h : HSys M) {x₀ x₁ : α} {w b : β} (hx : F2Perp M x₀ x₁)
    (hw : F2Perp (fun w a => M a w) w b) : ∃ S, Splits M S := by
  have hd := f2_dual h
  obtain ⟨w₂, hw₂, w0⟩ : ∃ w₂, F2Perp (fun w a => M a w) w₂ b ∧ M x₀ w₂ = 1 := by
    rcases h.sq x₀ w with q | q
    · exact ⟨w, hw, q⟩
    · obtain ⟨w', hw'⟩ := h.negr w
      exact ⟨w', ((hw.symm hd).negr hd hw').symm hd, by rw [hw', q, neg_neg]⟩
  obtain ⟨b₂, hb₂, b0⟩ : ∃ b₂, F2Perp (fun w a => M a w) w₂ b₂ ∧ M x₀ b₂ = 1 := by
    rcases h.sq x₀ b with q | q
    · exact ⟨b, hw₂, q⟩
    · obtain ⟨b', hb'⟩ := h.negr b
      exact ⟨b', hw₂.negr hd hb', by rw [hb', q, neg_neg]⟩
  obtain ⟨x₁', hx₁'⟩ := h.negl x₁
  have hx' := hx.negr h hx₁'
  rcases h.sq x₁ w₂ with q | q <;> rcases h.sq x₁ b₂ with q' | q'
  · exact (f2_caseA h hx hb₂ w0 b0 q q').elim
  · exact f2_caseC h hx hb₂ w0 b0 q q'
  · exact f2_caseC h hx' hb₂ w0 b0 (by rw [hx₁', q, neg_neg]) (by rw [hx₁', q'])
  · exact (f2_caseA h hx' hb₂ w0 b0 (by rw [hx₁', q, neg_neg]) (by rw [hx₁', q', neg_neg])).elim

private theorem f2_col_ext (h : HSys M) {w u c : β} (hh : ∀ a, M a w = 1 → M a u = M a c) : u = c :=
  h.injr _ _ fun a => by
    rcases h.sq a w with q | q
    · exact hh a q
    · obtain ⟨a', ha'⟩ := h.negl a
      have := hh a' (by rw [ha', q, neg_neg])
      rw [ha', ha'] at this
      linarith

private theorem f2_perp_half (h : HSys M) {F G : Set α} (hf : FacetOf M G F) {w b : β}
    (hF : ∀ a, M a w = 1 ↔ a ∈ F) (b1 : ∀ a ∈ G, M a b = 1) (b2 : ∀ a ∈ F, a ∉ G → M a b = -1) :
    cl (fun w a => M a w) {w, b} ⊆ {w, b} := by
  intro u hu
  have uG : ∀ a ∈ G, M a u = 1 := fun a ha => hu a (by
    rintro c (rfl | rfl)
    · exact (hF a).2 (hf.ssub.1 ha)
    · exact b1 a ha)
  by_cases hex : ∃ a ∈ F, a ∉ G ∧ M a u = 1
  · obtain ⟨p, hp, hpG, hpu⟩ := hex
    refine Or.inl (f2_col_ext h (w := w) fun a ha => ?_)
    rw [ha]
    exact hf.gen p hp hpG ((hF a).1 ha) u (by
      rintro c (rfl | hc)
      · exact hpu
      · exact uG c hc)
  · push Not at hex
    refine Or.inr (f2_col_ext h (w := w) fun a ha => ?_)
    have haF := (hF a).1 ha
    by_cases haG : a ∈ G
    · rw [uG a haG, b1 a haG]
    · rw [b2 a haF haG, (h.sq a u).resolve_left (hex a haF haG)]

/-- One half of the dichotomy: a splitting set of rows, or two independent adjacent columns. -/
private theorem f2_half [Finite α] [Finite β] (h : HSys M)
    (hne : ∃ a b, a ≠ b ∧ ∃ w, M a w ≠ -M b w) :
    (∃ S, Splits M S) ∨ ∃ w b, F2Perp (fun w a => M a w) w b := by
  obtain ⟨F, ⟨G, H, hf⟩, hg⟩ := exists_good_mface_all M h hne
  obtain ⟨w, hw⟩ := hf.fst.right.1
  by_cases hex : ∃ a, M a w = 1 ∧ a ∉ F
  · exact Or.inl (f2_split_of_ne h hf hg hw hex)
  push Not at hex
  have hF : ∀ a, M a w = 1 ↔ a ∈ F := fun a => ⟨hex a, hw a⟩
  obtain ⟨b, b1, b2⟩ := f2_par h hf.fst
  have hGH : ∀ a ∈ G, a ∉ H := fun a ha hb => Set.disjoint_left.1 hf.disj ha hb
  have hHG : ∀ a ∈ H, a ∉ G := fun a ha hb => Set.disjoint_left.1 hf.disj hb ha
  obtain ⟨p, hpF, hpG⟩ := exists_of_ssubset hf.fst.ssub
  obtain ⟨q, hqF, hqH⟩ := exists_of_ssubset hf.snd.ssub
  have hor : ∀ a ∈ F, a ∈ G ∨ a ∈ H := fun a ha => by rwa [← hf.union] at ha
  have hqG : q ∈ G := (hor q hqF).resolve_right hqH
  refine Or.inr ⟨w, b, ⟨f2_perp_half h hf.fst hF b1 b2, fun b' hb' => ?_, ?_, ?_⟩⟩
  · refine f2_perp_half h hf.snd hF (fun a ha => ?_) fun a ha haH => ?_
    · have : M a b' = -M a b := hb' a
      rw [this, b2 a (hf.snd.ssub.1 ha) (hHG a ha), neg_neg]
    · have : M a b' = -M a b := hb' a
      rw [this, b1 a ((hor a ha).resolve_right haH)]
  · exact ⟨p, hw p hpF, b2 p hpF hpG⟩
  · exact ⟨q, hw q hqF, b1 q hqG⟩

end

private theorem split_or_split {α β : Type*} [Finite α] [Finite β] (M : α → β → ℝ) (h : HSys M)
    (hne : ∃ a b, a ≠ b ∧ ∃ w, M a w ≠ -M b w) :
    (∃ S, Splits M S) ∨ ∃ T, Splits (fun w a => M a w) T := by
  have hne' : ∃ w u : β, w ≠ u ∧ ∃ a, (fun w a => M a w) w a ≠ -(fun w a => M a w) u a := by
    obtain ⟨a, b, hab, w, hw⟩ := hne
    obtain ⟨u, u1, u2⟩ := f2_ne_pm h hab
    have hw' : M a w = M b w := by
      rcases h.sq a w with q | q <;> rcases h.sq b w with q' | q' <;> rw [q, q'] at hw ⊢ <;>
        simp at hw
    refine ⟨w, u, ?_, ?_⟩
    · rintro rfl
      linarith
    · by_contra hc
      push Not at hc
      have h1 : M a w = -M a u := hc a
      have h2 : M b w = -M b u := hc b
      linarith
  rcases f2_half h hne with hs | ⟨w, b, hw⟩
  · exact Or.inl hs
  rcases f2_half (f2_dual h) hne' with hs | ⟨x₀, x₁, hx⟩
  · exact Or.inr hs
  · exact Or.inl (f2_both h hx hw)

end

end

section

/-! ### Induction on the dimension -/

section

open Set Module

/-- Hanner after every linear coordinate choice. -/
private def G_Han {X : Type} [AddCommGroup X] [Module ℝ X] (S : Set X) : Prop :=
  ∀ (n : ℕ) (e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)), MetaMathlibExt.IsHannerPolytope (e '' S)

private theorem G_han_of_one {X : Type} [AddCommGroup X] [Module ℝ X] {S : Set X} {m : ℕ}
    (e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (h : MetaMathlibExt.IsHannerPolytope (e '' S)) :
    G_Han S := by
  intro n f
  have hnm : m = n := by
    have := (e.symm.trans f).finrank_eq
    simpa using this
  subst hnm
  have := h.linearImage (e.symm.trans f)
  rw [image_image] at this
  simpa using this

private theorem G_hsys {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X} {W : Set (Dual ℝ X)}
    (h : Sys V W) : HSys (fun (a : V) (w : W) => (w : Dual ℝ X) a) where
  sq a w := (h.memV a).1 a.2 w w.2
  negl a := ⟨⟨-a, (h.memV _).2 fun w hw => by
    rcases (h.memV a).1 a.2 w hw with h1 | h1 <;> simp [h1]⟩, fun w => by simp⟩
  negr w := ⟨⟨-w, (h.memW _).2 fun x hx => by
    rcases (h.memW w).1 w.2 x hx with h1 | h1 <;> simp [h1]⟩, fun a => by simp⟩
  injl a b hab := Subtype.ext <| sub_eq_zero.1 <| h.sepW _ fun w hw => by
    rw [map_sub, sub_eq_zero]; exact hab ⟨w, hw⟩
  injr w u hwu := Subtype.ext <| LinearMap.ext_on h.spanV fun x hx => hwu ⟨x, hx⟩
  compl a b c habc := ⟨⟨a + b - c, (h.memV _).2 fun w hw => by simpa using habc ⟨w, hw⟩⟩,
    fun w => by simp⟩
  compr w u t hwut := ⟨⟨w + u - t, (h.memW _).2 fun x hx => by simpa using hwut ⟨x, hx⟩⟩,
    fun w => by simp⟩
  sep A B hA hB := by
    obtain ⟨w, hw⟩ := hA
    obtain ⟨u, hu⟩ := hB
    have key := h.sep (Subtype.val '' A) (by rintro _ ⟨a, -, rfl⟩; exact a.2)
      (Subtype.val '' B) (by rintro _ ⟨a, -, rfl⟩; exact a.2)
      ⟨w, w.2, by rintro _ ⟨a, ha, rfl⟩; exact hw a ha⟩
      ⟨u, u.2, by rintro _ ⟨a, ha, rfl⟩; exact hu a ha⟩
    rcases key with ⟨t, ht, h1, h2⟩ | ⟨v, hv, h1, h2⟩
    · exact Or.inl ⟨⟨t, ht⟩, fun a ha => h1 _ ⟨a, ha, rfl⟩, fun b hb => h2 _ ⟨b, hb, rfl⟩⟩
    · refine Or.inr ⟨⟨v, hv⟩, fun t ht => h1 t t.2 ?_, fun t ht => h2 t t.2 ?_⟩
      · rintro _ ⟨a, ha, rfl⟩; exact ht a ha
      · rintro _ ⟨a, ha, rfl⟩; exact ht a ha

private theorem G_coord {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] :
    ∃ m : ℕ, m = finrank ℝ X ∧ Nonempty (X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :=
  ⟨_, rfl, ⟨LinearEquiv.ofFinrankEq _ _ (by simp)⟩⟩

/-- The coordinate map attached to a direct sum. -/
private theorem G_sum {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {X₁ X₂ : Submodule ℝ X} (hc : IsCompl X₁ X₂) (p₁ : 0 < finrank ℝ X₁) (p₂ : 0 < finrank ℝ X₂)
    {S₁ : Set X₁} {S₂ : Set X₂} (h₁ : G_Han S₁) (h₂ : G_Han S₂) :
    G_Han (X₁.prodEquivOfIsCompl X₂ hc '' (S₁ ×ˢ S₂)) ∧
    G_Han (X₁.prodEquivOfIsCompl X₂ hc '' convexHull ℝ
      ((S₁ ×ˢ ({0} : Set X₂)) ∪ (({0} : Set X₁) ×ˢ S₂))) := by
  obtain ⟨m, hm, ⟨e₁⟩⟩ := G_coord (X := X₁)
  obtain ⟨k, hk, ⟨e₂⟩⟩ := G_coord (X := X₂)
  let e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + k)) :=
    (X₁.prodEquivOfIsCompl X₂ hc).symm.trans
      ((e₁.prodCongr e₂).trans EuclideanSpace.finAddEquivProd.symm.toLinearEquiv)
  have he : ∀ R : Set (X₁ × X₂), e '' (X₁.prodEquivOfIsCompl X₂ hc '' R) =
      EuclideanSpace.finAddEquivProd.symm.toLinearEquiv '' ((e₁.prodCongr e₂) '' R) := by
    intro R
    rw [image_image, image_image]
    refine image_congr fun x _ => ?_
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hp : ∀ (A : Set X₁) (B : Set X₂),
      (e₁.prodCongr e₂) '' (A ×ˢ B) = (e₁ '' A) ×ˢ (e₂ '' B) := by
    intro A B
    exact prodMap_image_prod (f := e₁) (g := e₂) A B
  constructor
  · refine G_han_of_one e ?_
    rw [he, hp]
    exact .infinitySum (by omega) (by omega) (h₁ m e₁) (h₂ k e₂)
  · refine G_han_of_one e ?_
    have : (e₁.prodCongr e₂) '' convexHull ℝ
        ((S₁ ×ˢ ({0} : Set X₂)) ∪ (({0} : Set X₁) ×ˢ S₂)) =
        convexHull ℝ (((e₁ '' S₁) ×ˢ {0}) ∪ ({0} ×ˢ (e₂ '' S₂))) := by
      have := (e₁.prodCongr e₂).toLinearMap.image_convexHull
        ((S₁ ×ˢ ({0} : Set X₂)) ∪ (({0} : Set X₁) ×ˢ S₂))
      refine this.trans ?_
      congr 1
      change (e₁.prodCongr e₂) '' _ = _
      rw [image_union, hp, hp]
      simp
    rw [he, this]
    exact .oneSum (by omega) (by omega) (h₁ m e₁) (h₂ k e₂)

/-! ### Row splitting -/

/-- Row splitting data. -/
private structure G_Row {X : Type} [AddCommGroup X] [Module ℝ X] (V : Set X) (W : Set (Dual ℝ X))
    (A B : Set X) : Prop where
  un : A ∪ B = V
  dj : Disjoint A B
  neA : A.Nonempty
  neB : B.Nonempty
  glue : ∀ w ∈ W, ∀ u ∈ W, ∃ t ∈ W, (∀ a ∈ A, t a = w a) ∧ ∀ b ∈ B, t b = u b

private theorem G_Row.symm {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X} {W : Set (Dual ℝ X)}
    {A B : Set X} (r : G_Row V W A B) : G_Row V W B A where
  un := by rw [union_comm]; exact r.un
  dj := r.dj.symm
  neA := r.neB
  neB := r.neA
  glue w hw u hu := by
    obtain ⟨t, ht, h1, h2⟩ := r.glue u hu w hw
    exact ⟨t, ht, h2, h1⟩

private theorem G_neg_mem {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X} {W : Set (Dual ℝ X)}
    (h : Sys V W) {w : Dual ℝ X} (hw : w ∈ W) : -w ∈ W :=
  (h.memW _).2 fun x hx => by
    rcases (h.memW w).1 hw x hx with h1 | h1 <;> simp [h1]

private theorem G_neg_memV {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X} {W : Set (Dual ℝ X)}
    (h : Sys V W) {v : X} (hv : v ∈ V) : -v ∈ V :=
  (h.memV _).2 fun w hw => by
    rcases (h.memV v).1 hv w hw with h1 | h1 <;> simp [h1]

private theorem G_neW {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X] {V : Set X}
    {W : Set (Dual ℝ X)} (h : Sys V W) : W.Nonempty := by
  by_contra hW
  rw [not_nonempty_iff_eq_empty] at hW
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (h.sepW x (by simp [hW]))

private theorem G_ne_zero {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X] {V : Set X}
    {W : Set (Dual ℝ X)} (h : Sys V W) {v : X} (hv : v ∈ V) : v ≠ 0 := by
  rintro rfl
  obtain ⟨w, hw⟩ := G_neW h
  have := (h.memV 0).1 hv w hw
  simp at this

private theorem G_row_compl {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X}
    {W : Set (Dual ℝ X)}
    {A B : Set X} (h : Sys V W) (r : G_Row V W A B) :
    IsCompl (Submodule.span ℝ A) (Submodule.span ℝ B) := by
  refine IsCompl.of_eq ?_ (by rw [← Submodule.span_union, r.un, h.spanV])
  rw [eq_bot_iff]
  rintro x ⟨hxA, hxB⟩
  refine h.sepW x fun w hw => ?_
  obtain ⟨t, -, h1, h2⟩ := r.glue w hw (-w) (G_neg_mem h hw)
  have e1 : t x = w x := LinearMap.eqOn_span h1 hxA
  have e2 : t x = (-w) x := LinearMap.eqOn_span h2 hxB
  rw [LinearMap.neg_apply] at e2
  linarith

private theorem G_row_ext {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X} {W : Set (Dual ℝ X)}
    {A B : Set X} (h : Sys V W) (r : G_Row V W A B) {u : Dual ℝ X} (hu : u ∈ W)
    (f : Dual ℝ (Submodule.span ℝ A))
    (hf : ∀ x : Submodule.span ℝ A, (x : X) ∈ A → f x = 1 ∨ f x = -1) :
    ∃ g ∈ W, (∀ x : Submodule.span ℝ A, g x = f x) ∧ ∀ b ∈ B, g b = u b := by
  have hc := G_row_compl h r
  let g : Dual ℝ X :=
    f ∘ₗ (Submodule.projectionOnto _ _ hc) + u ∘ₗ (Submodule.projection _ _ hc.symm)
  have g1 : ∀ x : Submodule.span ℝ A, g x = f x := fun x => by simp [g]
  have g2 : ∀ b ∈ B, g b = u b := fun b hb => by
    have hb' : b ∈ Submodule.span ℝ B := Submodule.subset_span hb
    have e1 := (Submodule.projectionOnto_apply_eq_zero_iff hc (x := b)).2 hb'
    have e2 := Submodule.projection_apply_of_mem_left hc.symm hb'
    simp [g, e1, e2]
  refine ⟨g, (h.memW _).2 fun x hx => ?_, g1, g2⟩
  rw [← r.un] at hx
  rcases hx with hx | hx
  · have := g1 ⟨x, Submodule.subset_span hx⟩
    simp only at this
    rw [this]
    exact hf _ hx
  · rw [g2 x hx]
    exact (h.memW u).1 hu x (r.un ▸ Or.inr hx)

private theorem G_row_sub {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X] {V : Set X}
    {W : Set (Dual ℝ X)} {A B : Set X} (h : Sys V W) (r : G_Row V W A B) :
    Sys (X := Submodule.span ℝ A) (Subtype.val ⁻¹' A)
      {f | ∀ x ∈ (Subtype.val ⁻¹' A : Set (Submodule.span ℝ A)), f x = 1 ∨ f x = -1} := by
  obtain ⟨u, hu⟩ := G_neW h
  have hAV : A ⊆ V := r.un ▸ subset_union_left
  have hres : ∀ g ∈ W, g ∘ₗ (Submodule.span ℝ A).subtype ∈
      {f : Dual ℝ (Submodule.span ℝ A) |
        ∀ x ∈ (Subtype.val ⁻¹' A : Set (Submodule.span ℝ A)), f x = 1 ∨ f x = -1} :=
    fun g hg x hx => (h.memW g).1 hg x (hAV hx)
  refine ⟨?_, ?_, ?_, fun w => Iff.rfl, Submodule.span_span_coe_preimage, ?_, ?_⟩
  · exact (h.finV.subset hAV).preimage Subtype.val_injective.injOn
  · refine (h.finW.image fun g => g ∘ₗ (Submodule.span ℝ A).subtype).subset fun f hf => ?_
    obtain ⟨g, hg, h1, -⟩ := G_row_ext h r hu f hf
    exact ⟨g, hg, LinearMap.ext h1⟩
  · refine fun x => ⟨fun hx w hw => hw x hx, fun hx => ?_⟩
    have hxV : (x : X) ∈ V := (h.memV x).2 fun g hg => hx _ (hres g hg)
    rw [← r.un] at hxV
    refine hxV.resolve_right fun hB => ?_
    have : (x : X) = 0 := by
      have := (G_row_compl h r).disjoint.le_bot ⟨x.2, Submodule.subset_span hB⟩
      simpa using this
    exact G_ne_zero h (r.un ▸ Or.inr hB) this
  · intro x hx
    exact Subtype.ext (h.sepW x fun g hg => hx _ (hres g hg))
  · intro P hP Q hQ ⟨fP, hfP, hP1⟩ ⟨fQ, hfQ, hQ1⟩
    obtain ⟨gP, hgP, hgP1, hgP2⟩ := G_row_ext h r hu fP hfP
    obtain ⟨gQ, hgQ, hgQ1, -⟩ := G_row_ext h r hu fQ hfQ
    have key := h.sep (Subtype.val '' P) (by rintro _ ⟨a, ha, rfl⟩; exact hAV (hP ha))
      (Subtype.val '' Q) (by rintro _ ⟨a, ha, rfl⟩; exact hAV (hQ ha))
      ⟨gP, hgP, by rintro _ ⟨a, ha, rfl⟩; rw [hgP1, hP1 a ha]⟩
      ⟨gQ, hgQ, by rintro _ ⟨a, ha, rfl⟩; rw [hgQ1, hQ1 a ha]⟩
    rcases key with ⟨t, ht, h1, h2⟩ | ⟨v, hv, h1, h2⟩
    · exact Or.inl ⟨_, hres t ht, fun a ha => h1 _ ⟨a, ha, rfl⟩, fun b hb => h2 _ ⟨b, hb, rfl⟩⟩
    · have hvA : v ∈ A := by
        rw [← r.un] at hv
        refine hv.resolve_right fun hB => ?_
        have e1 := h1 gP hgP (by rintro _ ⟨a, ha, rfl⟩; rw [hgP1, hP1 a ha])
        obtain ⟨t, ht, t1, t2⟩ := r.glue gP hgP (-gP) (G_neg_mem h hgP)
        have e2 := h1 t ht (by
          rintro _ ⟨a, ha, rfl⟩
          rw [t1 _ (hP ha), hgP1, hP1 a ha])
        rw [t2 v hB, LinearMap.neg_apply, e1] at e2
        norm_num at e2
      refine Or.inr ⟨⟨v, Submodule.subset_span hvA⟩, hvA, fun f hf hf1 => ?_, fun f hf hf1 => ?_⟩
      · obtain ⟨g, hg, g1, -⟩ := G_row_ext h r hu f hf
        rw [← g1]
        exact h1 g hg (by rintro _ ⟨a, ha, rfl⟩; rw [g1, hf1 a ha])
      · obtain ⟨g, hg, g1, -⟩ := G_row_ext h r hu f hf
        rw [← g1]
        exact h2 g hg (by rintro _ ⟨a, ha, rfl⟩; rw [g1, hf1 a ha])

private theorem G_finrank_pos {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {P : Submodule ℝ X} {x : X} (hx : x ∈ P) (h0 : x ≠ 0) : 0 < finrank ℝ P := by
  have : Nontrivial P := ⟨⟨x, hx⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩
  exact finrank_pos

private theorem G_val_image {X : Type} [AddCommGroup X] [Module ℝ X] (A : Set X) :
    Subtype.val '' (Subtype.val ⁻¹' A : Set (Submodule.span ℝ A)) = A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩

private theorem G_row_han {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X]
    [FiniteDimensional ℝ X]
    {V : Set X} {W : Set (Dual ℝ X)} {A B : Set X} (h : Sys V W) (r : G_Row V W A B)
    (ih : ∀ (Y : Submodule ℝ X) (V' : Set Y) (W' : Set (Dual ℝ Y)), Sys V' W' →
      0 < finrank ℝ Y → finrank ℝ Y < finrank ℝ X → G_Han (convexHull ℝ V')) :
    G_Han (convexHull ℝ V) := by
  have hc := G_row_compl h r
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  obtain ⟨a, ha⟩ := r.neA
  obtain ⟨b, hb⟩ := r.neB
  have pA : 0 < finrank ℝ (Submodule.span ℝ A) :=
    G_finrank_pos (Submodule.subset_span ha) (G_ne_zero h (r.un ▸ Or.inl ha))
  have pB : 0 < finrank ℝ (Submodule.span ℝ B) :=
    G_finrank_pos (Submodule.subset_span hb) (G_ne_zero h (r.un ▸ Or.inr hb))
  have h1 := ih _ _ _ (G_row_sub h r) pA (by omega)
  have h2 := ih _ _ _ (G_row_sub h r.symm) pB (by omega)
  have key := (G_sum hc pA pB h1 h2).2
  convert key using 1
  have him := (Submodule.prodEquivOfIsCompl _ _ hc).toLinearMap.image_convexHull
    ((convexHull ℝ (Subtype.val ⁻¹' A : Set (Submodule.span ℝ A)) ×ˢ
      ({0} : Set (Submodule.span ℝ B))) ∪ (({0} : Set (Submodule.span ℝ A)) ×ˢ
        convexHull ℝ (Subtype.val ⁻¹' B : Set (Submodule.span ℝ B))))
  refine Eq.trans ?_ him.symm
  have e1 : (Submodule.prodEquivOfIsCompl _ _ hc).toLinearMap ''
      (convexHull ℝ (Subtype.val ⁻¹' A : Set (Submodule.span ℝ A)) ×ˢ
        ({0} : Set (Submodule.span ℝ B))) = convexHull ℝ A := by
    have := (Submodule.span ℝ A).subtype.image_convexHull (Subtype.val ⁻¹' A)
    rw [Submodule.coe_subtype, G_val_image] at this
    rw [← this]
    ext x
    constructor
    · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      have hq : q = 0 := hq
      simp [hq]
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p, 0), ⟨hp, rfl⟩, by simp⟩
  have e2 : (Submodule.prodEquivOfIsCompl _ _ hc).toLinearMap ''
      (({0} : Set (Submodule.span ℝ A)) ×ˢ
        convexHull ℝ (Subtype.val ⁻¹' B : Set (Submodule.span ℝ B))) = convexHull ℝ B := by
    have := (Submodule.span ℝ B).subtype.image_convexHull (Subtype.val ⁻¹' B)
    rw [Submodule.coe_subtype, G_val_image] at this
    rw [← this]
    ext x
    constructor
    · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      refine ⟨q, hq, ?_⟩
      have hp : p = 0 := hp
      simp [hp]
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(0, p), ⟨rfl, hp⟩, by simp⟩
  rw [image_union, e1, e2, convexHull_convexHull_union_left, convexHull_convexHull_union_right,
    r.un]

/-! ### Column splitting -/

/-- Column splitting data. -/
private structure G_Col {X : Type} [AddCommGroup X] [Module ℝ X] (V : Set X) (W : Set (Dual ℝ X))
    (A B : Set (Dual ℝ X)) : Prop where
  un : A ∪ B = W
  neA : A.Nonempty
  neB : B.Nonempty
  glue : ∀ v ∈ V, ∀ u ∈ V, ∃ t ∈ V, (∀ w ∈ A, w t = w v) ∧ ∀ w ∈ B, w t = w u

private theorem G_Col.symm {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X} {W : Set (Dual ℝ X)}
    {A B : Set (Dual ℝ X)} (r : G_Col V W A B) : G_Col V W B A where
  un := by rw [union_comm]; exact r.un
  neA := r.neB
  neB := r.neA
  glue w hw u hu := by
    obtain ⟨t, ht, h1, h2⟩ := r.glue u hu w hw
    exact ⟨t, ht, h2, h1⟩

/-- Common kernel. -/
private def G_ker {X : Type} [AddCommGroup X] [Module ℝ X] (B : Set (Dual ℝ X)) : Submodule ℝ X :=
  ⨅ w ∈ B, LinearMap.ker w

private theorem G_mem_ker {X : Type} [AddCommGroup X] [Module ℝ X] {B : Set (Dual ℝ X)} {x : X} :
    x ∈ G_ker B ↔ ∀ w ∈ B, w x = 0 := by
  simp [G_ker]

private theorem G_neV {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X] {V : Set X}
    {W : Set (Dual ℝ X)} (h : Sys V W) : V.Nonempty := by
  by_contra hV
  rw [not_nonempty_iff_eq_empty] at hV
  have := h.spanV
  rw [hV, Submodule.span_empty] at this
  exact bot_ne_top this

private theorem G_col_compl {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X}
    {W : Set (Dual ℝ X)}
    {A B : Set (Dual ℝ X)} (h : Sys V W) (r : G_Col V W A B) :
    IsCompl (G_ker B) (G_ker A) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro x ⟨hxB, hxA⟩
    refine h.sepW x fun w hw => ?_
    rw [← r.un] at hw
    rcases hw with hw | hw
    · exact G_mem_ker.1 hxA w hw
    · exact G_mem_ker.1 hxB w hw
  · rw [eq_top_iff, ← h.spanV, Submodule.span_le]
    intro v hv
    obtain ⟨t, -, h1, h2⟩ := r.glue v hv (-v) (G_neg_memV h hv)
    have e : v = (2 : ℝ)⁻¹ • (v + t) + (2 : ℝ)⁻¹ • (v - t) := by module
    rw [e]
    refine Submodule.add_mem_sup ?_ ?_
    · refine G_mem_ker.2 fun w hw => ?_
      simp [h2 w hw]
    · refine G_mem_ker.2 fun w hw => ?_
      simp [h1 w hw]

/-- The vertices of the first factor. -/
private def G_colV {X : Type} [AddCommGroup X] [Module ℝ X] (A B : Set (Dual ℝ X)) : Set (G_ker B)
    :=
  {x | ∀ w ∈ A, w x = 1 ∨ w x = -1}

private theorem G_col_add {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X} {W : Set (Dual ℝ X)}
    {A B : Set (Dual ℝ X)} (h : Sys V W) (r : G_Col V W A B) (x : G_ker B) (y : G_ker A) :
    (x : X) + y ∈ V ↔ x ∈ G_colV A B ∧ y ∈ G_colV B A := by
  rw [h.memV, ← r.un]
  have hx := G_mem_ker.1 x.2
  have hy := G_mem_ker.1 y.2
  constructor
  · intro H
    constructor
    · intro w hw
      have := H w (Or.inl hw)
      rwa [map_add, hy w hw, add_zero] at this
    · intro w hw
      have := H w (Or.inr hw)
      rwa [map_add, hx w hw, zero_add] at this
  · rintro ⟨H1, H2⟩ w (hw | hw)
    · rw [map_add, hy w hw, add_zero]
      exact H1 w hw
    · rw [map_add, hx w hw, zero_add]
      exact H2 w hw

private theorem G_col_image {X : Type} [AddCommGroup X] [Module ℝ X] {V : Set X}
    {W : Set (Dual ℝ X)}
    {A B : Set (Dual ℝ X)} (h : Sys V W) (r : G_Col V W A B) :
    Submodule.prodEquivOfIsCompl _ _ (G_col_compl h r) '' (G_colV A B ×ˢ G_colV B A) = V := by
  ext v
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact (G_col_add h r x y).2 ⟨hx, hy⟩
  · intro hv
    obtain ⟨⟨x, y⟩, hxy⟩ := (Submodule.prodEquivOfIsCompl _ _ (G_col_compl h r)).surjective v
    refine ⟨(x, y), ?_, hxy⟩
    rw [← hxy] at hv
    exact (G_col_add h r x y).1 hv

private theorem G_col_nonempty {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X] {V : Set X}
    {W : Set (Dual ℝ X)} {A B : Set (Dual ℝ X)} (h : Sys V W) (r : G_Col V W A B) :
    (G_colV A B).Nonempty := by
  obtain ⟨v, hv⟩ := G_neV h
  rw [← G_col_image h r] at hv
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, -⟩ := hv
  exact ⟨x, hx⟩

private theorem G_col_ext {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X] {V : Set X}
    {W : Set (Dual ℝ X)} {A B : Set (Dual ℝ X)} (h : Sys V W) (r : G_Col V W A B)
    (f : Dual ℝ (G_ker B)) (hf : ∀ x ∈ G_colV A B, f x = 1 ∨ f x = -1) :
    ∃ g ∈ A, ∀ (x : G_ker B) (y : G_ker A), g ((x : X) + y) = f x := by
  have hc := G_col_compl h r
  let g : Dual ℝ X := f ∘ₗ (Submodule.projectionOnto _ _ hc)
  have g1 : ∀ (x : G_ker B) (y : G_ker A), g ((x : X) + y) = f x := fun x y => by simp [g]
  have hg : g ∈ W := (h.memW _).2 fun v hv => by
    rw [← G_col_image h r] at hv
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hv
    have := g1 x y
    simp only [Submodule.coe_prodEquivOfIsCompl']
    rw [this]
    exact hf x hx
  refine ⟨g, ?_, g1⟩
  rw [← r.un] at hg
  refine hg.resolve_right fun hB => ?_
  obtain ⟨x, hx⟩ := G_col_nonempty h r
  have e1 := G_mem_ker.1 x.2 g hB
  have e2 := g1 x 0
  rw [Submodule.coe_zero, add_zero, e1] at e2
  have := hf x hx
  rw [← e2] at this
  norm_num at this

private theorem G_col_sub {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X] {V : Set X}
    {W : Set (Dual ℝ X)} {A B : Set (Dual ℝ X)} (h : Sys V W) (r : G_Col V W A B) :
    Sys (G_colV A B) {f : Dual ℝ (G_ker B) | ∀ x ∈ G_colV A B, f x = 1 ∨ f x = -1} := by
  obtain ⟨y0, hy0⟩ := G_col_nonempty h r.symm
  have hres : ∀ g ∈ A, g ∘ₗ (G_ker B).subtype ∈
      {f : Dual ℝ (G_ker B) | ∀ x ∈ G_colV A B, f x = 1 ∨ f x = -1} := fun g hg x hx => hx g hg
  refine ⟨?_, ?_, ?_, fun w => Iff.rfl, ?_, ?_, ?_⟩
  · refine (h.finV.preimage (f := fun x : G_ker B => (x : X) + y0) ?_).subset fun x hx => ?_
    · exact ((add_left_injective _).comp Subtype.val_injective).injOn
    · exact (G_col_add h r x y0).2 ⟨hx, hy0⟩
  · refine (h.finW.image fun g => g ∘ₗ (G_ker B).subtype).subset fun f hf => ?_
    obtain ⟨g, hg, h1⟩ := G_col_ext h r f hf
    refine ⟨g, r.un ▸ Or.inl hg, LinearMap.ext fun x => ?_⟩
    simpa using h1 x 0
  · exact fun x => ⟨fun hx w hw => hw x hx, fun hx w hw => hx _ (hres w hw)⟩
  · rw [eq_top_iff]
    intro x _
    have hc := G_col_compl h r
    have hx : (x : X) ∈ Submodule.span ℝ V := h.spanV ▸ Submodule.mem_top
    have h1 := Submodule.mem_map_of_mem (f := Submodule.projectionOnto _ _ hc) hx
    rw [Submodule.projectionOnto_apply_left, Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨v, hv, rfl⟩
    rw [← G_col_image h r] at hv
    obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := hv
    simpa using hp
  · intro x hx
    refine Subtype.ext (h.sepW x fun g hg => ?_)
    rw [← r.un] at hg
    rcases hg with hg | hg
    · exact hx _ (hres g hg)
    · exact G_mem_ker.1 x.2 g hg
  · intro P hP Q hQ ⟨fP, hfP, hP1⟩ ⟨fQ, hfQ, hQ1⟩
    let L : Set (G_ker B) → Set X := fun P => {v | ∃ x ∈ P, ∃ y ∈ G_colV B A, v = (x : X) + y}
    have hL : ∀ P ⊆ G_colV A B, L P ⊆ V := by
      rintro P hP _ ⟨x, hx, y, hy, rfl⟩
      exact (G_col_add h r x y).2 ⟨hP hx, hy⟩
    have hL1 : ∀ (P : Set (G_ker B)) (f : Dual ℝ (G_ker B)), (∀ a ∈ P, f a = 1) →
        ∀ g : Dual ℝ X, (∀ (x : G_ker B) (y : G_ker A), g ((x : X) + y) = f x) →
        ∀ a ∈ L P, g a = 1 := by
      rintro P f hf g hg _ ⟨x, hx, y, -, rfl⟩
      rw [hg, hf x hx]
    obtain ⟨gP, hgP, hgP1⟩ := G_col_ext h r fP hfP
    obtain ⟨gQ, hgQ, hgQ1⟩ := G_col_ext h r fQ hfQ
    have hAW : A ⊆ W := r.un ▸ subset_union_left
    have key := h.sep (L P) (hL P hP) (L Q) (hL Q hQ) ⟨gP, hAW hgP, hL1 P fP hP1 gP hgP1⟩
      ⟨gQ, hAW hgQ, hL1 Q fQ hQ1 gQ hgQ1⟩
    have hneg : -y0 ∈ G_colV B A := fun w hw => by
      rcases hy0 w hw with h1 | h1 <;> simp [h1]
    rcases key with ⟨t, ht, h1, h2⟩ | ⟨v, hv, h1, h2⟩
    · left
      by_cases htA : t ∈ A
      · refine ⟨_, hres t htA, fun a ha => ?_, fun b hb => ?_⟩
        · have := h1 _ ⟨a, ha, y0, hy0, rfl⟩
          rwa [map_add, G_mem_ker.1 y0.2 t htA, add_zero] at this
        · have := h2 _ ⟨b, hb, y0, hy0, rfl⟩
          rwa [map_add, G_mem_ker.1 y0.2 t htA, add_zero] at this
      · have htB : t ∈ B := (r.un ▸ ht : t ∈ A ∪ B).resolve_left htA
        refine ⟨fP, hfP, hP1, fun b hb => ?_⟩
        have e1 := h2 _ ⟨b, hb, y0, hy0, rfl⟩
        have e2 := h2 _ ⟨b, hb, -y0, hneg, rfl⟩
        rw [map_add, G_mem_ker.1 b.2 t htB, zero_add] at e1 e2
        rw [Submodule.coe_neg, map_neg, e1] at e2
        norm_num at e2
    · right
      rw [← G_col_image h r] at hv
      obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := hv
      refine ⟨p, hp, fun f hf hf1 => ?_, fun f hf hf1 => ?_⟩
      · obtain ⟨g, hg, g1⟩ := G_col_ext h r f hf
        rw [← g1 p q]
        exact h1 g (hAW hg) (hL1 P f hf1 g g1)
      · obtain ⟨g, hg, g1⟩ := G_col_ext h r f hf
        rw [← g1 p q]
        exact h2 g (hAW hg) (hL1 Q f hf1 g g1)

private theorem G_col_han {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X]
    [FiniteDimensional ℝ X]
    {V : Set X} {W : Set (Dual ℝ X)} {A B : Set (Dual ℝ X)} (h : Sys V W) (r : G_Col V W A B)
    (ih : ∀ (Y : Submodule ℝ X) (V' : Set Y) (W' : Set (Dual ℝ Y)), Sys V' W' →
      0 < finrank ℝ Y → finrank ℝ Y < finrank ℝ X → G_Han (convexHull ℝ V')) :
    G_Han (convexHull ℝ V) := by
  have pos : ∀ {A B : Set (Dual ℝ X)}, G_Col V W A B → 0 < finrank ℝ (G_ker B) := by
    intro A B r
    obtain ⟨x, hx⟩ := G_col_nonempty h r
    refine G_finrank_pos x.2 fun h0 => ?_
    obtain ⟨w, hw⟩ := r.neA
    have := hx w hw
    rw [h0, map_zero] at this
    norm_num at this
  have hc := G_col_compl h r
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  have pA := pos r
  have pB := pos r.symm
  have h1 := ih _ _ _ (G_col_sub h r) pA (by omega)
  have h2 := ih _ _ _ (G_col_sub h r.symm) pB (by omega)
  have key := (G_sum hc pA pB h1 h2).1
  convert key using 1
  rw [← convexHull_prod]
  have him := (Submodule.prodEquivOfIsCompl _ _ hc).toLinearMap.image_convexHull
    (G_colV A B ×ˢ G_colV B A)
  refine Eq.trans ?_ him.symm
  exact congrArg _ (G_col_image h r).symm

/-! ### The one-dimensional case and the induction -/

private theorem G_segment : MetaMathlibExt.hannerUnitSegment =
    convexHull ℝ {EuclideanSpace.single (0 : Fin 1) (1 : ℝ), -EuclideanSpace.single 0 1} := by
  apply Subset.antisymm
  · intro x hx
    rw [MetaMathlibExt.mem_hannerUnitSegment_iff] at hx
    have h0 := abs_le.1 (hx 0)
    rw [convexHull_pair]
    refine ⟨(1 + x 0) / 2, (1 - x 0) / 2, by linarith, by linarith, by ring, ?_⟩
    ext i
    fin_cases i
    simp
    ring
  · refine convexHull_min ?_ MetaMathlibExt.IsHannerPolytope.unitSegment.convex
    rintro x (rfl | rfl)
    · rw [MetaMathlibExt.mem_hannerUnitSegment_iff]
      intro i
      fin_cases i
      simp
    · rw [MetaMathlibExt.mem_hannerUnitSegment_iff]
      intro i
      fin_cases i
      simp

private theorem G_base {X : Type} [AddCommGroup X] [Module ℝ X] [Nontrivial X]
    [FiniteDimensional ℝ X]
    {V : Set X} {W : Set (Dual ℝ X)} (h : Sys V W) (h1 : ∀ a ∈ V, ∀ b ∈ V, a = b ∨ a = -b) :
    G_Han (convexHull ℝ V) := by
  obtain ⟨v, hv⟩ := G_neV h
  have hV : V = {v, -v} := by
    ext x
    constructor
    · intro hx
      exact h1 x hx v hv
    · rintro (rfl | rfl)
      · exact hv
      · exact G_neg_memV h hv
  have hv0 := G_ne_zero h hv
  have hfr : finrank ℝ X = 1 := by
    refine finrank_eq_one v hv0 fun x => ?_
    have hx : x ∈ Submodule.span ℝ V := h.spanV ▸ Submodule.mem_top
    have hle : Submodule.span ℝ V ≤ Submodule.span ℝ {v} := by
      rw [Submodule.span_le, hV]
      rintro y (rfl | rfl)
      · exact Submodule.mem_span_singleton_self _
      · exact neg_mem (Submodule.mem_span_singleton_self _)
    exact Submodule.mem_span_singleton.1 (hle hx)
  obtain ⟨m, hm, ⟨e⟩⟩ := G_coord (X := X)
  obtain rfl : m = 1 := by omega
  refine G_han_of_one e ?_
  let c := (e v) 0
  have hev : e v = c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    fin_cases i
    simp [c]
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at hev
    exact hv0 ((LinearEquiv.map_eq_zero_iff e).1 hev)
  have key := MetaMathlibExt.IsHannerPolytope.unitSegment.linearImage
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) c hc)
  convert key using 1
  rw [G_segment, hV]
  have e1 := e.toLinearMap.image_convexHull {v, -v}
  have e2 :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) c hc).toLinearMap.image_convexHull
    {EuclideanSpace.single (0 : Fin 1) (1 : ℝ), -EuclideanSpace.single 0 1}
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [image_pair, image_pair]
  simp only [LinearEquiv.coe_coe, map_neg, hev, LinearEquiv.smulOfNeZero_apply]

private theorem G_main (N : ℕ) : ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (V : Set X) (W : Set (Dual ℝ X)), Sys V W → 0 < finrank ℝ X → finrank ℝ X = N →
    G_Han (convexHull ℝ V) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X _ _ _ V W h hpos hN
    have : Nontrivial X := finrank_pos_iff.1 hpos
    have ih' : ∀ (Y : Submodule ℝ X) (V' : Set Y) (W' : Set (Dual ℝ Y)), Sys V' W' →
        0 < finrank ℝ Y → finrank ℝ Y < finrank ℝ X → G_Han (convexHull ℝ V') :=
      fun Y V' W' hS h0 hlt => ih _ (hN ▸ hlt) Y V' W' hS h0 rfl
    by_cases hne : ∃ a b : V, a ≠ b ∧ ∃ w : W, (w : Dual ℝ X) a ≠ -(w : Dual ℝ X) b
    · have := h.finV.to_subtype
      have := h.finW.to_subtype
      rcases split_or_split _ (G_hsys h) hne with ⟨S, hS, hS', hg⟩ | ⟨T, hT, hT', hg⟩
      · refine G_row_han (A := Subtype.val '' S) (B := Subtype.val '' Sᶜ) h
          ⟨?_, ?_, hS.image _, hS'.image _, fun w hw u hu => ?_⟩ ih'
        · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
        · exact (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right
        · obtain ⟨t, h1, h2⟩ := hg ⟨w, hw⟩ ⟨u, hu⟩
          refine ⟨t, t.2, ?_, ?_⟩
          · rintro _ ⟨a, ha, rfl⟩
            exact h1 a ha
          · rintro _ ⟨a, ha, rfl⟩
            exact h2 a ha
      · refine G_col_han (A := Subtype.val '' T) (B := Subtype.val '' Tᶜ) h
          ⟨?_, hT.image _, hT'.image _, fun w hw u hu => ?_⟩ ih'
        · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
        · obtain ⟨t, h1, h2⟩ := hg ⟨w, hw⟩ ⟨u, hu⟩
          refine ⟨t, t.2, ?_, ?_⟩
          · rintro _ ⟨a, ha, rfl⟩
            exact h1 a ha
          · rintro _ ⟨a, ha, rfl⟩
            exact h2 a ha
    · push Not at hne
      refine G_base h fun a ha b hb => ?_
      by_cases hab : a = b
      · exact Or.inl hab
      · refine Or.inr (eq_neg_of_add_eq_zero_left (h.sepW _ fun w hw => ?_))
        have := hne ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h)) ⟨w, hw⟩
        simp only at this
        rw [map_add, this, neg_add_cancel]

private theorem hanner_of_sys {n : ℕ} (hn : 0 < n) (V : Set (EuclideanSpace ℝ (Fin n)))
    (W : Set (Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))) (h : Sys V W) :
    MetaMathlibExt.IsHannerPolytope (convexHull ℝ V) := by
  have : MetaMathlibExt.IsHannerPolytope (id '' convexHull ℝ V) :=
    G_main n _ V W h (by simpa using hn) (by simp) n (LinearEquiv.refl ℝ _)
  rwa [image_id] at this

end

end

section

/-! ### The volume product of Hanner polytopes -/

section

open MeasureTheory Set MetaMathlibExt
open scoped ENNReal RealInnerProductSpace Topology Pointwise

/-- Symmetric convex bodies. -/
private structure HBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop
    where
  conv : Convex ℝ K
  comp : IsCompact K
  int : (0 : E) ∈ interior K
  symm : ∀ x ∈ K, -x ∈ K

section gauge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

private theorem h_nhds (h : HBody K) : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 h.int

private theorem h_abs (h : HBody K) : Absorbent ℝ K := absorbent_nhds_zero (h_nhds h)

private theorem h_zero (h : HBody K) : (0 : E) ∈ K := interior_subset h.int

private theorem h_le_one (h : HBody K) (x : E) : gauge K x ≤ 1 ↔ x ∈ K := by
  rw [gauge_le_one_iff_mem_closure h.conv (h_nhds h), h.comp.isClosed.closure_eq]

private theorem h_gz (h : HBody K) {x : E} (hx : gauge K x = 0) : x = 0 :=
  (gauge_eq_zero (h_abs h) (NormedSpace.isVonNBounded_of_isBounded ℝ h.comp.isBounded)).1 hx

private theorem h_gadd (h : HBody K) (x y : E) : gauge K (x + y) ≤ gauge K x + gauge K y :=
  gauge_add_le h.conv (h_abs h) x y

private theorem h_gsmul (h : HBody K) (r : ℝ) (x : E) : gauge K (r • x) ≤ |r| * gauge K x := by
  rcases le_total 0 r with hr | hr
  · rw [gauge_smul_of_nonneg hr, abs_of_nonneg hr, smul_eq_mul]
  · rw [← gauge_neg h.symm, ← neg_smul, gauge_smul_of_nonneg (neg_nonneg.2 hr),
      abs_of_nonpos hr, smul_eq_mul]

private theorem h_unit (h : HBody K) (x : E) : ∃ a ∈ K, x = gauge K x • a := by
  rcases (gauge_nonneg x (s := K)).eq_or_lt with h0 | h0
  · exact ⟨0, h_zero h, by rw [h_gz h h0.symm]; simp⟩
  · refine ⟨(gauge K x)⁻¹ • x, (h_le_one h _).1 ?_, by rw [smul_inv_smul₀ h0.ne']⟩
    rw [gauge_smul_of_nonneg (inv_nonneg.2 h0.le), smul_eq_mul, inv_mul_cancel₀ h0.ne']
end gauge

section volume
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private theorem h_vol (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ} (h1 : g 0 = 0)
    (h2 : ∀ x, g (-x) = g x) (h3 : ∀ x y, g (x + y) ≤ g x + g y) (h4 : ∀ {x}, g x = 0 → x = 0)
    (h5 : ∀ r x, g (r • x) ≤ |r| * (g x)) :
    ((Module.finrank ℝ E).factorial : ℝ≥0∞) * μ {x | g x ≤ 1} =
      ENNReal.ofReal (∫ x, Real.exp (-g x) ∂μ) := by
  have hG : Real.Gamma ((Module.finrank ℝ E : ℝ) / 1 + 1) = (Module.finrank ℝ E).factorial := by
    rw [div_one, Real.Gamma_nat_eq_factorial]
  rw [measure_le_eq_lt μ h1 h2 h3 h4 h5 1,
    measure_lt_one_eq_integral_div_gamma μ h1 h2 h3 h4 h5 one_pos, hG]
  simp only [Real.rpow_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]

private theorem h_volK (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (h : HBody K) :
    ((Module.finrank ℝ E).factorial : ℝ≥0∞) * μ K =
      ENNReal.ofReal (∫ x, Real.exp (-gauge K x) ∂μ) := by
  rw [← h_vol μ gauge_zero (gauge_neg h.symm) (h_gadd h) (h_gz h) (h_gsmul h)]
  simp only [h_le_one h, ofPred_mem_eq]
end volume

private theorem h_vol_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    {K : Set E} {L : Set F} (hK : HBody K) (hL : HBody L) :
    ((Module.finrank ℝ E + Module.finrank ℝ F).factorial : ℝ≥0∞) *
        (μ.prod ν) {p : E × F | gauge K p.1 + gauge L p.2 ≤ 1} =
      ((Module.finrank ℝ E).factorial * μ K) * ((Module.finrank ℝ F).factorial * ν L) := by
  rw [h_volK μ hK, h_volK ν hL, ← ENNReal.ofReal_mul (integral_nonneg fun _ => (Real.exp_pos _).le),
    ← integral_prod_mul, ← Module.finrank_prod]
  rw [h_vol (μ.prod ν) (g := fun p : E × F => gauge K p.1 + gauge L p.2)]
  · simp only [neg_add, Real.exp_add]
  · simp
  · intro x
    simp [gauge_neg hK.symm, gauge_neg hL.symm]
  · intro x y
    have := h_gadd hK x.1 y.1
    have := h_gadd hL x.2 y.2
    simp only [Prod.fst_add, Prod.snd_add]
    linarith
  · intro x hx
    have a := gauge_nonneg x.1 (s := K)
    have b := gauge_nonneg x.2 (s := L)
    exact Prod.ext (h_gz hK (by linarith)) (h_gz hL (by linarith))
  · intro r x
    have := h_gsmul hK r x.1
    have := h_gsmul hL r x.2
    simp only [Prod.smul_fst, Prod.smul_snd]
    linarith

section polar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem h_polar_convex (K : Set E) : Convex ℝ (polarSet K) := by
  intro x hx y hy a b ha hb hab z hz
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith [hx z hz, hy z hz]

private theorem h_polar_closed (K : Set E) : IsClosed (polarSet K) := by
  have : polarSet K = ⋂ x ∈ K, {y | ⟪x, y⟫ ≤ 1} := by
    ext y
    simp [polarSet]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) continuous_const

private theorem h_polar_body [FiniteDimensional ℝ E] {K : Set E} (h : HBody K) : HBody (polarSet K)
    := by
  refine ⟨h_polar_convex K, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h_nhds h)
    refine (isCompact_closedBall (0 : E) r⁻¹).of_isClosed_subset (h_polar_closed K) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne y 0 with rfl | h0
    · simpa using hr.le
    have hn : 0 < ‖y‖ := norm_pos_iff.2 h0
    have h1 := hy ((r / ‖y‖) • y) (hb (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn.ne']))
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    rw [le_inv_comm₀ hn hr]
    have : r / ‖y‖ * ‖y‖ ^ 2 = r * ‖y‖ := by field_simp
    rw [this] at h1
    rwa [← one_div, le_div_iff₀ hn]
  · obtain ⟨R, hR0, hR⟩ := h.comp.isBounded.exists_pos_norm_le
    refine mem_interior.2 ⟨Metric.ball 0 R⁻¹, fun y hy x hx => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
    rw [mem_ball_zero_iff] at hy
    calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ R * R⁻¹ := mul_le_mul (hR x hx) hy.le (norm_nonneg _) hR0.le
      _ = 1 := mul_inv_cancel₀ hR0.ne'
  · intro y hy x hx
    rw [inner_neg_right, ← inner_neg_left]
    exact hy _ (h.symm x hx)

private theorem h_gauge_polar_le {K : Set E} {y : E} {s : ℝ} (hs : 0 ≤ s) (h : ∀ a ∈ K, ⟪a, y⟫ ≤ s)
    :
    gauge (polarSet K) y ≤ s := by
  refine le_of_forall_pos_le_add fun ε hε => gauge_le_of_mem (by linarith) ?_
  have hp : 0 < s + ε := by linarith
  rw [mem_smul_set_iff_inv_smul_mem₀ hp.ne']
  intro a ha
  rw [real_inner_smul_right, inv_mul_le_iff₀ hp]
  linarith [h a ha]

private theorem h_inner_le_gauge [FiniteDimensional ℝ E] {K : Set E} (h : HBody K) {a : E}
    (ha : a ∈ K)
    (y : E) : ⟪a, y⟫ ≤ gauge (polarSet K) y := by
  obtain ⟨b, hb, hy⟩ := h_unit (h_polar_body h) y
  conv_lhs => rw [hy]
  rw [real_inner_smul_right]
  have := mul_le_mul_of_nonneg_left (hb a ha) (gauge_nonneg y (s := polarSet K))
  linarith
end polar

/-- The `ℓ¹` sum as a sublevel set. -/
private theorem h_hull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set E} {L : Set F} (hK : HBody K) (hL : HBody L) :
    convexHull ℝ (K ×ˢ ({0} : Set F) ∪ ({0} : Set E) ×ˢ L) =
      {p : E × F | gauge K p.1 + gauge L p.2 ≤ 1} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · obtain rfl : y = 0 := hy
        simpa [gauge_zero] using (h_le_one hK x).2 hx
      · obtain rfl : x = 0 := hx
        simpa [gauge_zero] using (h_le_one hL y).2 hy
    · intro p hp q hq a b ha hb hab
      have h1 := h_gadd hK (a • p.1) (b • q.1)
      have h2 := h_gadd hL (a • p.2) (b • q.2)
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul] at h1 h2
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at *
      nlinarith
  · rintro ⟨x, y⟩ hp
    obtain ⟨a, ha, hx⟩ := h_unit hK x
    obtain ⟨b, hb, hy⟩ := h_unit hL y
    have hs := gauge_nonneg x (s := K)
    have ht := gauge_nonneg y (s := L)
    simp only [mem_ofPred_eq] at hp
    have hc := convex_convexHull ℝ (K ×ˢ ({0} : Set F) ∪ ({0} : Set E) ×ˢ L)
    have m1 : (a, (0 : F)) ∈ convexHull ℝ (K ×ˢ ({0} : Set F) ∪ ({0} : Set E) ×ˢ L) :=
      subset_convexHull ℝ _ (Or.inl ⟨ha, rfl⟩)
    have m2 : ((0 : E), b) ∈ convexHull ℝ (K ×ˢ ({0} : Set F) ∪ ({0} : Set E) ×ˢ L) :=
      subset_convexHull ℝ _ (Or.inr ⟨rfl, hb⟩)
    have m0 : ((0 : E), (0 : F)) ∈ convexHull ℝ (K ×ˢ ({0} : Set F) ∪ ({0} : Set E) ×ˢ L) :=
      subset_convexHull ℝ _ (Or.inl ⟨h_zero hK, rfl⟩)
    have hz := hc.sum_mem (t := Finset.univ) (w := ![gauge K x, gauge L y,
      1 - gauge K x - gauge L y]) (z := ![(a, 0), (0, b), (0, 0)])
      (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
      (by intro i _; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;> assumption)
    simp only [Fin.sum_univ_three, Matrix.cons_val, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
      add_zero, zero_add] at hz
    rwa [← hx, ← hy] at hz

private theorem h_inner_split {m k : ℕ} (x y : EuclideanSpace ℝ (Fin (m + k))) :
    ⟪x, y⟫ = ⟪(EuclideanSpace.finAddEquivProd (𝕜 := ℝ) x).1,
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) y).1⟫ +
      ⟪(EuclideanSpace.finAddEquivProd (𝕜 := ℝ) x).2,
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) y).2⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add]
  simp

private theorem h_mp {m k : ℕ} : MeasurePreserving
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := k)) := by
  have h1 := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m := m) (n := k)).symm).measurePreserving
  have h2 := (PiLp.sumPiLpEquivProdLpPiLp 2 (𝕜 := ℝ)
    (fun _ : Fin m ⊕ Fin k => ℝ)).measurePreserving
  have h3 := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin k))
  exact h3.comp (h2.comp h1)

private theorem h_preimage {m k : ℕ} (A : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))
    :
    volume (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := k) ⁻¹' A) =
      (volume.prod volume) A :=
  h_mp.measure_preimage_emb
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).toHomeomorph.measurableEmbedding A

private theorem h_image {m k : ℕ} (A : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace.finAddEquivProd.symm.toLinearEquiv '' A =
      EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := k) ⁻¹' A := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hx
    exact ⟨EuclideanSpace.finAddEquivProd x, hx,
      EuclideanSpace.finAddEquivProd.symm_apply_apply x⟩

private theorem h_polar_preimage {m k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) :
    polarSet (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := k) ⁻¹' A) =
      EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := k) ⁻¹'
        {q | ∀ p ∈ A, ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ ≤ 1} := by
  ext y
  constructor
  · intro hy p hp
    have := hy (EuclideanSpace.finAddEquivProd.symm p) (by simpa using hp)
    rw [h_inner_split, ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  · intro hy x hx
    rw [h_inner_split]
    exact hy _ hx

private theorem h_polar_prod {m k : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {L : Set (EuclideanSpace ℝ (Fin k))} (hK : HBody K) (hL : HBody L) :
    {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) |
        ∀ p ∈ K ×ˢ L, ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ ≤ 1} =
      {q | gauge (polarSet K) q.1 + gauge (polarSet L) q.2 ≤ 1} := by
  ext ⟨y, z⟩
  constructor
  · intro h
    obtain ⟨a, ha, hm⟩ := hK.comp.exists_isMaxOn ⟨0, h_zero hK⟩
      (f := fun a => ⟪a, y⟫) (by fun_prop)
    have h0 : 0 ≤ ⟪a, y⟫ := by simpa using hm (h_zero hK)
    have h1 : ⟪a, y⟫ ≤ 1 := by simpa using h (a, 0) ⟨ha, h_zero hL⟩
    have h2 := h_gauge_polar_le h0 fun b hb => hm hb
    have h3 := h_gauge_polar_le (K := L) (y := z) (sub_nonneg.2 h1) fun b hb => by
      have := h (a, b) ⟨ha, hb⟩
      simp only at this
      linarith
    simp only [mem_ofPred_eq]
    linarith
  · rintro h ⟨a, b⟩ ⟨ha, hb⟩
    have h1 := h_inner_le_gauge hK ha y
    have h2 := h_inner_le_gauge hL hb z
    simp only [mem_ofPred_eq] at h ⊢
    linarith

private theorem h_polar_one {m k : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {L : Set (EuclideanSpace ℝ (Fin k))} (hK : HBody K) (hL : HBody L) :
    {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) |
        ∀ p ∈ {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) |
          gauge K p.1 + gauge L p.2 ≤ 1}, ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ ≤ 1} =
      polarSet K ×ˢ polarSet L := by
  ext ⟨y, z⟩
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · simpa using h (a, 0) (by simpa [gauge_zero] using (h_le_one hK a).2 ha)
    · simpa using h (0, b) (by simpa [gauge_zero] using (h_le_one hL b).2 hb)
  · rintro ⟨hy, hz⟩ ⟨p, q⟩ hp
    obtain ⟨a, ha, hx⟩ := h_unit hK p
    obtain ⟨b, hb, hw⟩ := h_unit hL q
    have h1 := mul_le_mul_of_nonneg_left (hy a ha) (gauge_nonneg p (s := K))
    have h2 := mul_le_mul_of_nonneg_left (hz b hb) (gauge_nonneg q (s := L))
    rw [← real_inner_smul_left, ← hx] at h1
    rw [← real_inner_smul_left, ← hw] at h2
    simp only [mem_ofPred_eq] at hp ⊢
    linarith

private theorem h_sum_vol {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {K : Set (EuclideanSpace ℝ (Fin m))}
    {L : Set (EuclideanSpace ℝ (Fin k))} (hK : HBody K) (hL : HBody L) :
    ((m + k).factorial : ℝ≥0∞) * (volume.prod volume)
        {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) |
          gauge K p.1 + gauge L p.2 ≤ 1} =
      (m.factorial * volume K) * (k.factorial * volume L) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero k := ⟨hk.ne'⟩
  simpa using h_vol_sum volume volume hK hL

private theorem h_body_of_hanner {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsHannerPolytope K) :
    HBody K :=
  ⟨h.convex, h.isCompact, h.zero_mem_interior, fun _ hx => h.neg_mem_iff.2 hx⟩

private theorem h_linear {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    volume (e '' K) * volume (polarSet (e '' K)) = volume K * volume (polarSet K) := by
  have hd : LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ≠ 0 :=
    (LinearEquiv.isUnit_det' e).ne_zero
  have ha : LinearMap.det (LinearMap.adjoint (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) =
      LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose,
      LinearMap.det_toMatrix, star_trivial]
  have h1 := Measure.addHaar_image_linearMap volume
    (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) K
  have h2 := Measure.addHaar_preimage_linearMap volume
    (f := LinearMap.adjoint (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) (by rwa [ha]) (polarSet K)
  have h3 := polarSet_image_eq_preimage_adjoint
    (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) K
  simp only [LinearEquiv.coe_coe] at h1 h3
  rw [h1, h3, h2, ha, abs_inv, mul_mul_mul_comm, ← ENNReal.ofReal_mul (abs_nonneg _),
    mul_inv_cancel₀ (abs_ne_zero.2 hd), ENNReal.ofReal_one, one_mul]

private theorem h_segment : volume hannerUnitSegment = 2 := by
  rw [hannerUnitSegment, InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simp)]
  simp

private theorem volume_product_of_hanner {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsHannerPolytope K) :
    (n.factorial : ℝ≥0∞) * volume K * volume (polarSet K) = (4 : ℝ≥0∞) ^ n := by
  induction h with
  | unitSegment =>
    rw [show polarSet hannerUnitSegment = hannerUnitSegment from polarSet_closedUnitBall,
      h_segment]
    norm_num
  | linearImage hK e ih => rw [mul_assoc, h_linear, ← mul_assoc, ih]
  | @infinitySum m k K L hm hk hK hL ihK ihL =>
    have bK := h_body_of_hanner hK
    have bL := h_body_of_hanner hL
    have hs := h_sum_vol hm hk (h_polar_body bK) (h_polar_body bL)
    rw [hannerInfinitySum, h_image, h_polar_preimage, h_preimage, h_preimage, h_polar_prod bK bL,
      Measure.prod_prod, pow_add, ← ihK, ← ihL, mul_right_comm, hs]
    ring
  | @oneSum m k K L hm hk hK hL ihK ihL =>
    have bK := h_body_of_hanner hK
    have bL := h_body_of_hanner hL
    have hs := h_sum_vol hm hk bK bL
    rw [hannerOneSum, h_hull bK bL, h_image, h_polar_preimage, h_preimage, h_preimage,
      h_polar_one bK bL, Measure.prod_prod, pow_add, ← ihK, ← ihL, hs]
    ring

end

end

/--
The statement that for every `n > 0` and every compact convex `K ⊆ ℝⁿ` (`EuclideanSpace ℝ (Fin n)`)
with `0` in its interior and `x ∈ K ↔ -x ∈ K` for every `x`,
`n! * volume K * volume (polarSet K) = 4 ^ n` in `ℝ≥0∞` if and only if `IsHannerPolytope K`. Here
`polarSet K = {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}`, `volume` is Lebesgue measure, and the Hanner polytopes
are the smallest family containing `[-1, 1] ⊆ ℝ¹` and closed under invertible linear images and
under `ℓ∞` sums (products) and `ℓ1` sums (convex hulls of `K × {0} ∪ {0} × L`) of two Hanner
polytopes of positive dimensions.

Fradelizi, Meyer and Zvavitch (2023; arXiv v1) include this characterisation in their Conjecture 2
("with equality if and only if K is a Hanner polytope") and write (§1) that "to find the exact lower
bounds is still an open conjecture".

They write (§3) that the case of equality in dimension 2 "was obtained [...] by Reisner [...] for
centrally symmetric bodies", citing Reisner (1985). Iriyeh and Shibata (2020, abstract) show that
for every 3-dimensional centrally symmetric convex body K "the volume product |K||K∘| is greater
than or equal to 32/3 with equality if and only if K or K∘ is a parallelepiped".

OpenAI, The symmetric Mahler conjecture and its equality cases, OpenAI Math Release preprint
(22 September 2026, github.com/openai/math), claims a proof in every dimension; it is unrefereed.

Source: M. Fradelizi, M. Meyer and A. Zvavitch, Volume product, in Harmonic Analysis and Convexity,
De Gruyter (2023), 163–222, doi:10.1515/9783110775389-005 (quoted from arXiv:2301.06131v1); S.
Reisner, Random polytopes and the volume-product of symmetric convex bodies, Math. Scand. 57 (1985),
386–392, doi:10.7146/math.scand.a-12124; H. Iriyeh and M. Shibata, Symmetric Mahler's conjecture for
the volume product in the 3-dimensional case, Duke Math. J. 169 (2020), no. 6, 1077–1134,
doi:10.1215/00127094-2019-0072, abstract.
-/
public theorem hannerEqualityConjecture_holds : hannerEqualityConjecture := by
  intro n hn K hK hc h0 hs
  refine ⟨fun h => ?_, volume_product_of_hanner⟩
  obtain ⟨h1, h2, h3, h4⟩ := struct_of_CK hn K hK hc h0 hs (mem_CK_of_eq hn K hK hc h0 hs h)
  rw [h2]
  exact hanner_of_sys hn _ _ (sys_of_struct hn K hK hc h0 hs h1 h2 h3 h4)

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted

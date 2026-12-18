/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.TietzeExtension

/-!
# The homotopy groups of a sphere below its dimension

Hatcher deduces the vanishing from cellular approximation. Here a relative avoidance argument
in real vector spaces fills the cubical nullhomotopy without changing any boundary values.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1,
  Corollary 4.9 and its proof, p. 349. Page numbers here are those of that edition.
-/

public noncomputable section

open Set Metric Module NormedSpace Topology ContinuousMap
open scoped Topology.Homotopy unitInterval

namespace SphereLowerHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

-- Replace an ambient filling by a sphere-valued one, preserving every value already of
-- norm one. Near the origin use a small translate of a smooth approximation; away from
-- the origin switch the perturbation off. No regularity of the prescribed values is needed.
omit [FiniteDimensional ℝ F] in
private theorem sphereReplacement (hd : finrank ℝ E < finrank ℝ F) (f : C(E, F)) :
    ∃ G : C(E, sphere (0 : F) 1), ∀ x, ‖f x‖ = 1 → (G x : F) = f x := by
  obtain ⟨g, hg, hnear, -⟩ := f.continuous.exists_contDiff_approx 1 (ε := fun _ ↦ 1 / 4)
    continuous_const (fun _ ↦ by norm_num)
  obtain ⟨a, hmiss, ha⟩ := (hg.differentiable (by norm_num)).dense_compl_range_of_finrank_lt_finrank
    hd |>.exists_dist_lt (0 : F) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hsmall : ‖a‖ < 1 / 4 := by simpa [dist_comm] using ha
  let d x := (g x - f x) - a
  have hdist x : ‖d x‖ < 1 / 2 := by
    have := norm_sub_le (g x - f x) a
    have h := hnear x; rw [dist_eq_norm] at h; dsimp [d]; linarith
  let w x := min 1 (max 0 (2 - 2 * ‖f x‖))
  let v x := f x + w x • d x
  have hv : Continuous v := by dsimp [v, w, d]; fun_prop (disch := assumption)
  have hn (x) : v x ≠ 0 := by
    intro hz
    by_cases h : ‖f x‖ ≤ 1 / 2
    · have hw : w x = 1 := min_eq_left (le_max_of_le_right (by linarith))
      change f x + w x • ((g x - f x) - a) = 0 at hz
      rw [hw, one_smul] at hz
      exact hmiss ⟨x, by linear_combination (norm := abel) hz⟩
    · have hw : |w x| ≤ 1 := abs_le.mpr ⟨by dsimp [w]; simp, min_le_left ..⟩
      have hb : ‖w x • d x‖ < 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt (hdist x)
      have he : w x • d x = -(f x) := eq_neg_of_add_eq_zero_right hz
      rw [he, norm_neg] at hb; exact h hb.le
  refine ⟨⟨fun x ↦ ⟨normalize (v x), mem_sphere_zero_iff_norm.mpr (norm_normalize (hn x))⟩,
    Continuous.subtype_mk ((hv.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hn x)).smul hv) _⟩, ?_⟩
  intro x hx
  change normalize (f x + w x • d x) = f x
  have hw : w x = 0 := by simp [w, hx]
  simpa [hw] using normalize_eq_self_of_norm_eq_one hx

-- This relative version allows an arbitrary closed set of prescribed sphere-valued data.
theorem exists_sphere_extension (hd : finrank ℝ E < finrank ℝ F) {s : Set E} (hs : IsClosed s)
    (f : C(s, sphere (0 : F) 1)) : ∃ G : C(E, sphere (0 : F) 1), G.restrict s = f := by
  let e : F ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let : TietzeExtension F := TietzeExtension.of_homeo e.toHomeomorph
  obtain ⟨g, hg⟩ := ((subtypeVal _).comp f).exists_restrict_eq hs
  obtain ⟨G, hG⟩ := sphereReplacement hd g
  refine ⟨G, ContinuousMap.ext fun x ↦ Subtype.ext ?_⟩
  have he : g x = (f x : F) := DFunLike.congr_fun hg x
  exact (hG x (he ▸ norm_eq_of_mem_sphere (f x))).trans he

-- On the Euclidean cylinder, interpolate linearly to the basepoint before avoiding zero.
-- Its two ends and its lateral boundary are already sphere-valued, so are fixed exactly.
omit [FiniteDimensional ℝ F] in
theorem genLoop_null_of_lt_finrank {n : ℕ} (hd : n + 1 < finrank ℝ F)
    {b : sphere (0 : F) 1} (p : Ω^ (Fin n) (sphere (0 : F) 1) b) :
    GenLoop.Homotopic p GenLoop.const := by
  let D := ℝ × (Fin n → ℝ)
  let clip (y : Fin n → ℝ) : I^(Fin n) := fun i ↦ projIcc 0 1 zero_le_one (y i)
  have hc : Continuous clip := continuous_pi fun i ↦ continuous_projIcc.comp (continuous_apply i)
  let f : C(D, F) := ⟨fun z ↦ (1 - z.1) • (p (clip z.2) : F) + z.1 • (b : F),
    ((continuous_const.sub continuous_fst).smul (continuous_subtype_val.comp
      (p.1.continuous.comp (hc.comp continuous_snd)))).add (continuous_fst.smul continuous_const)⟩
  have hd' : finrank ℝ D < finrank ℝ F := by simpa [D, finrank_prod, Nat.add_comm] using hd
  obtain ⟨G, hG⟩ := sphereReplacement hd' f
  let j : C(I × (I^(Fin n)), D) := ⟨fun z ↦ ((z.1 : ℝ), fun i ↦ (z.2 i : ℝ)),
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_pi fun i ↦
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))⟩
  have readback (t : I) (x : I^(Fin n)) : f (j (t, x)) =
      (1 - (t : ℝ)) • (p x : F) + (t : ℝ) • (b : F) := by
    change (1 - (t : ℝ)) • (p (fun i ↦ projIcc 0 1 zero_le_one (x i : ℝ)) : F) + _ = _
    simp only [projIcc_val]; rfl
  have fixed (z : I × (I^(Fin n))) (y : sphere (0 : F) 1) (h : f (j z) = y.val) : G (j z) = y :=
    Subtype.ext ((hG _ (h ▸ norm_eq_of_mem_sphere y)).trans h)
  refine ⟨{ toContinuousMap := G.comp j
            map_zero_left := fun x ↦ fixed (0, x) (p x) ?_
            map_one_left := fun x ↦ fixed (1, x) b ?_
            prop' := ?_ }⟩
  · simp [readback]
  · simp [readback]
  · intro t x hx; change G (j (t, x)) = p x
    rw [GenLoop.boundary p x hx]; apply fixed
    rw [readback, GenLoop.boundary p x hx, ← add_smul]; simp

/-- **Homotopy groups of spheres vanish below the dimension.** If $n<k$, the $n$th homotopy
group of the unit $k$-sphere is trivial at every basepoint. In degree zero this means that
the set of path components is a singleton. The sphere has the ordinary topology inherited
from Euclidean space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, Corollary 4.9, p. 349. -/
theorem subsingleton_homotopyGroup_sphere {n k : ℕ} (hnk : n < k)
    (b : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Subsingleton (HomotopyGroup (Fin n) _ b) := by
  have hd : n + 1 < finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by simpa using hnk
  constructor; intro x y
  induction x using Quotient.inductionOn with | h p => ?_
  induction y using Quotient.inductionOn with | h q => ?_
  exact Quotient.sound <|
    (genLoop_null_of_lt_finrank hd p).trans (genLoop_null_of_lt_finrank hd q).symm

/-- **Maps from a lower-dimensional sphere contract fixing a chosen point.** If $n<k$, any
continuous map $f:S^n\to S^k$ is homotopic to the constant map at $f(a)$ by a homotopy
whose value at $a$ stays equal to $f(a)$ throughout. The basepoint $a$ is arbitrary.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, proof of Corollary 4.9, p. 349. -/
theorem homotopicRel_const_of_sphere_dim_lt {n k : ℕ} (hnk : n < k)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) (a) :
    f.HomotopicRel (.const _ (f a)) {a} := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) <
      finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by simpa using hnk
  obtain ⟨G, hG⟩ := exists_sphere_extension hd isClosed_sphere f
  have h (x) := DFunLike.congr_fun hG x
  let H : C(I × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, _) :=
    ⟨fun z ↦ G ((1 - (z.1 : ℝ)) • z.2.val + (z.1 : ℝ) • a.val), by fun_prop⟩
  refine ⟨{ toContinuousMap := H
            map_zero_left := fun x ↦ ?_
            map_one_left := fun x ↦ ?_
            prop' := ?_ }⟩
  · simpa [H] using h x
  · simpa [H] using h a
  · intro t x hx; obtain rfl : x = a := hx
    simpa [H, ← add_smul] using h x

end SphereLowerHomotopy

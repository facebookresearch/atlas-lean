/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Sheaf.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A complex surface exhausted by balls

We prove `unionOfBallsTrichotomy_refuted` using the basin of a sequence of polynomial
automorphisms of ℂ². The inverse images of the unit ball under the successive compositions
form an increasing open cover, so each compact subset lies in a single ball chart.

Schwarz's lemma forces every holomorphic map from the basin to the unit disc to be constant,
ruling out the ball and Δ × ℂ. The maximum modulus principle on an annulus prevents an entire
curve in the basin from joining the origin to (1/2, 0), ruling out ℂ².


## Attribution
Source: G. Buzzard, J. E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables
Problem List, arXiv:math/9509202 (1995), Problem 4.3.2. UnsolvedMath record UM-00800217
(`AMR-119-0013`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.UnionOfBallsShortCTwoAMR119Problem0013Wanted

open scoped Manifold ContDiff

/-- The unit ball `{z : ‖z‖ < 1}` of `ℂ² = EuclideanSpace ℂ (Fin 2)` (Euclidean norm), as an open
subset, with its induced complex manifold structure. -/
noncomputable def unitBall : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The product `Δ × ℂ` of the unit disc and the plane, realized as the open subset
`{z : ‖z 0‖ < 1}` of `ℂ²`. -/
def discTimesPlane : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin 2)) :=
  ⟨{z | ‖z 0‖ < 1}, isOpen_lt (by fun_prop) continuous_const⟩

/-- The hypothesis of SCV Problem 4.3.2 on a two-dimensional complex manifold `M`: every compact
subset `K ⊆ M` lies in an open subset `U ⊆ M` biholomorphic to the unit ball of `ℂ²`. -/
def CompactsInBalls (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℂ (Fin 2)) M] :
    Prop :=
  ∀ K : Set M, IsCompact K → ∃ U : TopologicalSpace.Opens M, K ⊆ U ∧
    Nonempty (U ≃ₘ^∞⟮𝓘(ℂ, EuclideanSpace ℂ (Fin 2)), 𝓘(ℂ, EuclideanSpace ℂ (Fin 2))⟯ unitBall)

/-- SCV Problem List, Problem 4.3.2: every two-dimensional complex manifold in which every compact
set lies in an open subset biholomorphic to the unit ball is biholomorphic to the ball, to `Δ × ℂ`
or to `ℂ²`. -/
def unionOfBallsTrichotomy : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℂ (Fin 2)) M] [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ∞ M],
    CompactsInBalls M →
      Nonempty (M ≃ₘ^∞⟮𝓘(ℂ, EuclideanSpace ℂ (Fin 2)), 𝓘(ℂ, EuclideanSpace ℂ (Fin 2))⟯ unitBall) ∨
      Nonempty (M ≃ₘ^∞⟮𝓘(ℂ, EuclideanSpace ℂ (Fin 2)), 𝓘(ℂ, EuclideanSpace ℂ (Fin 2))⟯
        discTimesPlane) ∨
      Nonempty (M ≃ₘ^∞⟮𝓘(ℂ, EuclideanSpace ℂ (Fin 2)), 𝓘(ℂ, EuclideanSpace ℂ (Fin 2))⟯
        EuclideanSpace ℂ (Fin 2))

noncomputable section

open Metric Set TopologicalSpace

local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "J" => 𝓘(ℂ, V)

private def pair (x y : ℂ) : V :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

@[simp] private lemma pair_fst (x y : ℂ) : pair x y 0 = x := by
  simp [pair, EuclideanSpace.single]

@[simp] private lemma pair_snd (x y : ℂ) : pair x y 1 = y := by
  simp [pair, EuclideanSpace.single]

private lemma norm_pair (x y : ℂ) : ‖pair x y‖ ≤ ‖x‖ + ‖y‖ := by
  unfold pair EuclideanSpace.single
  exact (norm_add_le _ _).trans (by simp)

private def scale (n : ℕ) : ℝ := (1 / 32 : ℝ) ^ (2 ^ n : ℕ)

private lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private lemma scale_succ (n : ℕ) : scale (n + 1) = scale n ^ 2 := by
  simp only [scale, pow_succ (2 : ℕ) n, pow_mul]

private def step (n : ℕ) : V ≃ₘ[ℂ] V :=
  let a : ℂ := ↑(scale n / 8)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (scale_pos n) (by norm_num)).ne'
  { toFun := fun z ↦ pair ((z 0) ^ 2 / 4 + a * z 1) (a * z 0)
    invFun := fun z ↦ pair (z 1 / a) ((z 0 - (z 1 / a) ^ 2 / 4) / a)
    left_inv := by
      intro z
      ext i
      fin_cases i <;> simp [ha]
    right_inv := by
      intro z
      ext i
      fin_cases i <;> simp [mul_div_cancel₀ _ ha]
    contMDiff_toFun := by
      apply ContDiff.contMDiff
      apply (contDiff_piLp 2).mpr
      intro i
      fin_cases i <;>
        simp only [Equiv.coe_fn_mk, Fin.zero_eta, Fin.mk_one, pair_fst, pair_snd] <;>
        fun_prop
    contMDiff_invFun := by
      apply ContDiff.contMDiff
      apply (contDiff_piLp 2).mpr
      intro i
      fin_cases i <;>
        simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Fin.zero_eta, Fin.mk_one, pair_fst, pair_snd] <;>
        fun_prop }

private def orbit : ℕ → V ≃ₘ[ℂ] V
  | 0 => Diffeomorph.refl J V ∞
  | n + 1 => (orbit n).trans (step n)

private lemma norm_step (n : ℕ) (z : V) :
    ‖step n z‖ ≤ ‖z‖ ^ 2 / 4 + scale n / 4 * ‖z‖ := by
  let a : ℂ := ↑(scale n / 8)
  have ha : ‖a‖ = scale n / 8 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (scale_pos n) (by norm_num))]
  change ‖pair ((z 0) ^ 2 / 4 + a * z 1) (a * z 0)‖ ≤ _
  refine (norm_pair _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_div, norm_pow, norm_mul, ha]
  have h₀ := PiLp.norm_apply_le z 0
  have h₁ := PiLp.norm_apply_le z 1
  have hs := scale_pos n
  norm_num
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₀ 2]

private lemma contract (n : ℕ) {z : V} (hz : ‖z‖ < 1) :
    ‖step n z‖ ≤ 1 / 2 * ‖z‖ := by
  have hs : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (norm_step n z).trans ?_
  nlinarith [norm_nonneg z]

private lemma small_orbit (n : ℕ) {z : V} (hz : ‖z‖ ≤ 1 / 32) :
    ‖orbit n z‖ ≤ scale n := by
  induction n with
  | zero => simpa [scale, orbit] using hz
  | succ n ih =>
    rw [scale_succ]
    refine (norm_step n (orbit n z)).trans ?_
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ih 2, scale_pos n]

private lemma orbit_zero (n : ℕ) : orbit n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step n (orbit n 0) = _
    rw [ih]
    apply norm_le_zero_iff.mp
    simpa using norm_step n 0

private def stage (n : ℕ) : Set V := {z | ‖orbit n z‖ < 1}

private lemma stage_open (n : ℕ) : IsOpen (stage n) :=
  isOpen_lt (orbit n).continuous.norm continuous_const

private lemma increasing : Monotone stage := by
  apply monotone_nat_of_le_succ
  intro n z hz
  change ‖orbit n z‖ < 1 at hz
  exact lt_of_le_of_lt (contract n hz) (by linarith)

private def basin : Opens V :=
  ⟨⋃ n, stage n, isOpen_iUnion stage_open⟩

private lemma inside {n : ℕ} {z : V} (hz : z ∈ stage n) : z ∈ basin :=
  mem_iUnion.mpr ⟨n, hz⟩

private lemma exhaust {K : Set V} (hc : IsCompact K) (hk : K ⊆ basin) :
    ∃ n, K ⊆ stage n :=
  hc.elim_directed_cover stage stage_open hk increasing.directed_le

private def piece (n : ℕ) : Opens basin :=
  ⟨Subtype.val ⁻¹' stage n, (stage_open n).preimage continuous_subtype_val⟩

private lemma mem_unit {z : V} : z ∈ unitBall ↔ ‖z‖ < 1 := mem_ball_zero_iff

private def liftBall (n : ℕ) (w : unitBall) : basin :=
  ⟨(orbit n).symm w.val, inside (n := n) (by
    change ‖orbit n ((orbit n).symm w.val)‖ < 1
    rw [Diffeomorph.apply_symm_apply]
    exact mem_unit.mp w.property)⟩

private lemma smooth_lift (n : ℕ) : ContMDiff J J ∞ (liftBall n) :=
  (ContMDiff.subtypeVal_comp_iff basin _).mp
    ((orbit n).symm.contMDiff.comp contMDiff_subtype_val)

private def ballChart (n : ℕ) : piece n ≃ₘ⟮J, J⟯ unitBall where
  toFun z := ⟨orbit n z.val.val, mem_unit.mpr z.property⟩
  invFun w := ⟨liftBall n w, by
    change ‖orbit n ((orbit n).symm w.val)‖ < 1
    rw [Diffeomorph.apply_symm_apply]
    exact mem_unit.mp w.property⟩
  left_inv z := Subtype.ext (Subtype.ext ((orbit n).symm_apply_apply z.val.val))
  right_inv w := Subtype.ext ((orbit n).apply_symm_apply w.val)
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff unitBall _).mp
      ((orbit n).contMDiff.comp
        (contMDiff_subtype_val.comp contMDiff_subtype_val))
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff (piece n) _).mp (smooth_lift n)

private lemma covered : CompactsInBalls basin := by
  intro K hK
  obtain ⟨n, hn⟩ := exhaust (hK.image continuous_subtype_val)
    (image_subset_iff.mpr fun z _ ↦ z.property)
  exact ⟨piece n, fun z hz ↦ hn (mem_image_of_mem _ hz), ⟨ballChart n⟩⟩

private def marked : V := pair (1 / 2) 0

private lemma marked_norm : ‖marked‖ < 1 := by
  refine (norm_pair _ _).trans_lt ?_
  norm_num

private lemma marked_lower (n : ℕ) :
    (1 / 8 : ℝ) ^ (2 ^ n : ℕ) ≤ ‖orbit n marked 0‖ := by
  suffices ∃ x y : ℝ, orbit n marked = pair x y ∧
      4 * (1 / 8 : ℝ) ^ (2 ^ n : ℕ) ≤ x ∧ 0 ≤ y by
    obtain ⟨x, y, h, hx, _⟩ := this
    rw [h, pair_fst, Complex.norm_real, Real.norm_eq_abs]
    linarith [le_abs_self x, show 0 < (1 / 8 : ℝ) ^ (2 ^ n : ℕ) by positivity]
  induction n with
  | zero =>
    refine ⟨1 / 2, 0, ?_, by norm_num, le_rfl⟩
    norm_num [orbit, marked]
  | succ n ih =>
    obtain ⟨x, y, h, hx, hy⟩ := ih
    have hs := scale_pos n
    have hx' : 0 ≤ x := le_trans (by positivity) hx
    refine ⟨x ^ 2 / 4 + scale n / 8 * y, scale n / 8 * x, ?_, ?_, by positivity⟩
    · change step n (orbit n marked) = _
      rw [h]
      change pair (((pair x y) 0) ^ 2 / 4 + (↑(scale n / 8) : ℂ) * (pair x y) 1)
        ((↑(scale n / 8) : ℂ) * (pair x y) 0) = _
      simp
    · rw [pow_succ (2 : ℕ) n, pow_mul]
      nlinarith [pow_le_pow_left₀ (by positivity) hx 2, mul_nonneg hs.le hy]

private def origin : basin := ⟨0, inside (n := 0) (by
  change ‖(0 : V)‖ < 1
  simp)⟩

private def point : basin := ⟨marked, inside (n := 0) marked_norm⟩

private lemma schwarz (g : unitBall → ℂ) (hg : ContMDiff J 𝓘(ℂ, ℂ) ∞ g)
    (hb : ∀ z, ‖g z‖ < 1) (x y : unitBall) (hy : y.val = 0) :
    dist (g x) (g y) ≤ 2 * ‖x.val‖ := by
  let f : V → ℂ := Function.extend Subtype.val g 0
  have he : f ∘ (Subtype.val : unitBall → V) = g :=
    Function.extend_comp Subtype.val_injective g 0
  have hg' : ContMDiff J 𝓘(ℂ, ℂ) ∞ (f ∘ (Subtype.val : unitBall → V)) := he.symm ▸ hg
  have hd : DifferentiableOn ℂ f (ball 0 1) := by
    intro z hz
    have h : ContMDiffAt J 𝓘(ℂ, ℂ) ∞ f z :=
      (contMDiffAt_subtype_iff (f := f) (x := (⟨z, hz⟩ : unitBall))).mp (hg' _)
    exact (h.contDiffAt.differentiableAt (by simp)).differentiableWithinAt
  have hf (w : unitBall) : f w.val = g w := congrFun he w
  have h0 : f 0 = g y := hy ▸ hf y
  have hm : MapsTo f (ball 0 1) (closedBall (f 0) 2) := by
    intro z hz
    rw [mem_closedBall, h0, hf (⟨z, hz⟩ : unitBall)]
    exact (dist_le_norm_add_norm _ _).trans (by linarith [hb ⟨z, hz⟩, hb y])
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm (z := x.val) x.property
  rwa [hf, h0, div_one, dist_zero_right] at h

private lemma shrink {n : ℕ} {z : V} (hz : z ∈ stage n) (k : ℕ) :
    ‖orbit (n + k) z‖ < (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact hz
  | succ k ih =>
    have hk : ‖orbit (n + k) z‖ < 1 := increasing (Nat.le_add_right n k) hz
    rw [pow_succ']
    exact (contract (n + k) hk).trans_lt (mul_lt_mul_of_pos_left ih (by norm_num))

private lemma bounded_constant (f : basin → ℂ) (hf : ContMDiff J 𝓘(ℂ, ℂ) ∞ f)
    (hb : ∀ z, ‖f z‖ < 1) (z : basin) : f z = f origin := by
  by_contra h
  obtain ⟨n, hn⟩ := mem_iUnion.mp (show z.val ∈ ⋃ n, stage n from z.property)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (half_pos (dist_pos.mpr h)) (show (1 / 2 : ℝ) < 1 by norm_num)
  let m := n + k
  let x : unitBall := ⟨orbit m z.val, mem_unit.mpr (increasing (Nat.le_add_right n k) hn)⟩
  let y : unitBall := ⟨0, mem_unit.mpr (by simp)⟩
  have hx : liftBall m x = z := Subtype.ext ((orbit m).symm_apply_apply z.val)
  have hy : liftBall m y = origin := by
    apply Subtype.ext
    change (orbit m).symm 0 = 0
    exact (orbit m).injective (((orbit m).apply_symm_apply 0).trans (orbit_zero m).symm)
  have hd := schwarz (f ∘ liftBall m) (hf.comp (smooth_lift m)) (fun w ↦ hb _) x y rfl
  rw [Function.comp_apply, Function.comp_apply, hx, hy] at hd
  have hx' : ‖x.val‖ < (1 / 2 : ℝ) ^ k := shrink hn k
  linarith

private lemma no_bounded_coordinate (U : Opens V) (hu : ∀ w : U, ‖w.val 0‖ < 1)
    (h₀ : (0 : V) ∈ U) (hp : marked ∈ U) (e : basin ≃ₘ⟮J, J⟯ U) : False := by
  let f : basin → ℂ := fun z ↦ (e z).val 0
  have hf : ContMDiff J 𝓘(ℂ, ℂ) ∞ f :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0).contDiff.contMDiff.comp
      (contMDiff_subtype_val.comp e.contMDiff)
  have h (w : U) : w.val 0 = f origin := by
    have he := bounded_constant f hf (fun z ↦ hu (e z)) (e.symm w)
    unfold f at *
    rwa [Diffeomorph.apply_symm_apply] at he
  have he := (h ⟨marked, hp⟩).trans (h ⟨0, h₀⟩).symm
  change marked 0 = (0 : V) 0 at he
  norm_num [marked] at he

-- Dividing by z^d gives the same bound on both boundary circles.
private lemma annulus_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f) (d : ℕ)
    (hi : ∀ z : ℂ, ‖z‖ = 1 / 2 → ‖f z‖ ≤ (1 / 32 : ℝ) ^ d)
    (ho : ∀ z : ℂ, ‖z‖ = 16 → ‖f z‖ ≤ 1) :
    ‖f 1‖ ≤ (1 / 16 : ℝ) ^ d := by
  let A := (fun z : ℂ ↦ ‖z‖) ⁻¹' Icc (1 / 2) 16
  have hA : IsClosed A := isClosed_Icc.preimage continuous_norm
  have hb : Bornology.IsBounded A :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := 16)).subset
      (fun z hz ↦ mem_closedBall_zero_iff.mpr hz.2)
  let g : ℂ → ℂ := fun z ↦ f z / z ^ d
  have hd : DiffContOnCl ℂ g A := by
    apply hA.diffContOnCl_iff.mpr
    refine hf.differentiableOn.div (differentiable_id.pow d).differentiableOn ?_
    intro z hz
    have hz' : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz.1
    exact pow_ne_zero d (norm_pos_iff.mp hz')
  have hfront (z : ℂ) (hz : z ∈ frontier A) : ‖g z‖ ≤ (1 / 16 : ℝ) ^ d := by
    have h : ‖z‖ ∈ frontier (Icc (1 / 2 : ℝ) 16) :=
      continuous_norm.frontier_preimage_subset _ hz
    rw [frontier_Icc (by norm_num), mem_insert_iff, mem_singleton_iff] at h
    simp only [g, norm_div, norm_pow]
    rcases h with h | h
    · rw [h]
      refine (div_le_div_of_nonneg_right (hi z h) (by positivity)).trans_eq ?_
      rw [← div_pow]
      norm_num
    · rw [h]
      refine (div_le_div_of_nonneg_right (ho z h) (by positivity)).trans_eq ?_
      rw [div_pow, one_pow]
  have h1 : (1 : ℂ) ∈ A := by norm_num [A]
  simpa [g] using Complex.norm_le_of_forall_mem_frontier_norm_le hb hd hfront
    (subset_closure h1)

-- Precomposing by z ↦ z^m sends the inner circle close to zero and fixes 1.
private lemma no_curve (γ : ℂ → V) (hγ : Differentiable ℂ γ)
    (hin : ∀ z, γ z ∈ basin) (h0 : γ 0 = 0) (h1 : γ 1 = marked) : False := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp (hγ.continuous.continuousAt (x := 0))
    (1 / 32) (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  let c : ℂ → V := fun z ↦ γ (z ^ m)
  have hc : Differentiable ℂ c := hγ.comp (differentiable_id.pow m)
  obtain ⟨n, hn⟩ := exhaust ((isCompact_closedBall (0 : ℂ) 16).image hc.continuous)
    (image_subset_iff.mpr fun z _ ↦ hin _)
  let f : ℂ → ℂ := fun z ↦ orbit n (c z) 0
  have hf : Differentiable ℂ f :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0).differentiable.comp
      (((orbit n).contMDiff.contDiff.differentiable (by simp)).comp hc)
  have hi (z : ℂ) (hz : ‖z‖ = 1 / 2) : ‖f z‖ ≤ scale n := by
    have hs := hsmall (show dist (z ^ m) 0 < δ by rwa [dist_zero_right, norm_pow, hz])
    rw [h0, dist_zero_right] at hs
    exact (PiLp.norm_apply_le _ _).trans (small_orbit n hs.le)
  have ho (z : ℂ) (hz : ‖z‖ = 16) : ‖f z‖ ≤ 1 := by
    have hz' : z ∈ closedBall (0 : ℂ) 16 := mem_closedBall_zero_iff.mpr hz.le
    have hs : ‖orbit n (c z)‖ < 1 := hn (mem_image_of_mem c hz')
    exact (PiLp.norm_apply_le _ _).trans hs.le
  have hu := annulus_bound f hf (2 ^ n) hi ho
  have hl : (1 / 8 : ℝ) ^ (2 ^ n : ℕ) ≤ ‖f 1‖ := by
    simpa only [f, c, one_pow, h1] using marked_lower n
  exact (not_lt_of_ge (hl.trans hu)) (pow_lt_pow_left₀ (by norm_num) (by norm_num)
    (by positivity))

private lemma no_plane (e : basin ≃ₘ⟮J, J⟯ V) : False := by
  let line : ℂ → V := fun z ↦ e origin + z • (e point - e origin)
  have hl : Differentiable ℂ line := by
    unfold line
    fun_prop
  have he : ContMDiff J J ∞ (fun w : V ↦ (e.symm w).val) :=
    contMDiff_subtype_val.comp e.symm.contMDiff
  apply no_curve (fun z ↦ (e.symm (line z)).val)
    ((he.contDiff.differentiable (by simp)).comp hl) (fun z ↦ (e.symm (line z)).property)
  · simp [line, origin]
  · simp [line, point]

/--
Resolved false: Fornæss's short ℂ² (Adv. Stud. Pure Math. 42, Theorem 1.4 with k = 2) is a domain of
ℂ² that is an increasing union of open subsets biholomorphic to the unit ball, so every compact
subset lies in one of them; its Kobayashi metric vanishes identically, unlike the Fornæss-Sibony
models ball and Δ × ℂ, and it carries a nonconstant bounded-above plurisubharmonic function, so it
is not ℂ². Fornæss presents it as the answer to the remaining question whether there was any other
possibility. Source: G. Buzzard, J. E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several
Complex Variables Problem List, arXiv:math/9509202 (1995), Problem 4.3.2; resolution: J. E. Fornæss,
Short ℂ^k, in Complex Analysis in Several Variables, Memorial Conference of Kiyoshi Oka's Centennial
Birthday, Adv. Stud. Pure Math. 42 (2004), 95-108, §1: after Fornæss-Sibony's theorem (an increasing
union of balls in ℂ² whose Kobayashi metric does not vanish identically is biholomorphic to the ball
or to Δ × ℂ) and ℂ² as the obvious example with vanishing Kobayashi metric, 'the question remaining
was whether there was any other possibility (Diederich-Sibony). In this paper we show that indeed
there are other such Ω'; Theorem 1.4 (k = 2): Ω ⊂ ℂ² is open and connected, Ω = ⋃ Ω_j increasing
with each Ω_j biholomorphic to the unit ball, the Kobayashi metric of Ω vanishes identically, and Ω
= {ψ < 0} for a plurisubharmonic ψ nonconstant on Ω, the reason Ω is not biholomorphic to ℂ²; J. E.
Fornæss and R. Pal, J. Geom. Anal. 32 (2022), Paper No. 133, §1, list short ℂ^k as a model domain
besides the ball, Δ × ℂ and ℂ^k, https://doi.org/10.2969/aspm/04210095.
-/
public theorem unionOfBallsTrichotomy_refuted : ¬ unionOfBallsTrichotomy := by
  intro h
  rcases h basin covered with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact no_bounded_coordinate unitBall
      (fun w ↦ (PiLp.norm_apply_le w.val 0).trans_lt (mem_unit.mp w.property))
      (mem_unit.mpr (by simp)) (mem_unit.mpr marked_norm) e
  · exact no_bounded_coordinate discTimesPlane (fun w ↦ w.property)
      (by change ‖(0 : V) 0‖ < 1; simp) ((PiLp.norm_apply_le marked 0).trans_lt marked_norm) e
  · exact no_plane e

end

end MathlibExt.Analysis.UnionOfBallsShortCTwoAMR119Problem0013Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticTumourControl
public import MathlibExt.Analysis.PDE.NeumannCylinder.Heat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Triangular principal part of the phase-field system

First solve the phase equation, then use its time derivative and Laplacian as inputs for
the other two equations. An exponential factor gives a small solution operator in `L²`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
open MathlibExt.Analysis.PDE.NeumannCylinder

namespace Domains.Biology.CancerGenomics.ChemotacticTumourControl
noncomputable section

/-- A scalar field on the tissue cylinder with the specified weak time derivative, zero initial
value, and homogeneous Neumann Laplacian. -/
@[expose] public def Model.ZeroField (M : Model) (y v L : SpaceTime → ℝ) : Prop :=
  HasWeakTimeDerivInitial M.Ω M.T y v 0 ∧ ∃ D, HasNeumannLaplacian M.Ω M.T y D L

/-- The triangular system for three zero-initial Neumann fields with shifted time derivatives
`∂ₜ + a` and right hand sides `f`, `g`, and `h`. The coefficients of the time derivatives and
the cross diffusion are those of `M`. -/
@[expose] public def Model.Principal (M : Model) (a : ℝ) (f g h x y z : SpaceTime → ℝ) : Prop :=
  ∃ xt yt zt Lx Ly Lz : SpaceTime → ℝ, M.ZeroField x xt Lx ∧ M.ZeroField y yt Ly ∧
    M.ZeroField z zt Lz ∧ ∀ᵐ w ∂volume.restrict M.Q,
      M.α * (xt w + a * x w) + (yt w + a * y w) - Lx w = f w ∧
      M.β * (yt w + a * y w) - Ly w = g w ∧
      zt w + a * z w - Lz w + M.χ * Ly w = h w

namespace Model

variable {M : Model} {a s : ℝ} {x y z v u f g h L K : SpaceTime → ℝ}

local notation "Q[" M "]" => volume.restrict (cylinder (Model.Ω M) (Model.T M))
local notation "Q[" M "," s "]" => volume.restrict (cylinder (Model.Ω M) s)

private theorem test_pair {φ : SpaceTime → ℝ} {U : Set SpaceTime}
    (hφ : IsSpaceTimeTestFunction U φ) (w : SpaceTime) (hy : MemLp y 2 Q[M]) :
    Integrable (fun p => y p * fderiv ℝ φ p w) Q[M] ∧
    Integrable (fun p => y p * φ p) Q[M] := by
  have hd : MemLp (fun p => fderiv ℝ φ p w) 2 Q[M] :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  have hp : MemLp φ 2 Q[M] := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  exact ⟨hy.integrable_mul hd, hy.integrable_mul hp⟩

/-- Subtracting two Neumann fields on the tissue cylinder with the same initial trace yields
a zero-initial field with the differences of their time derivatives and Laplacians. -/
public theorem zeroField_sub {r : Space → ℝ} {D E : Fin 3 → SpaceTime → ℝ}
    (ht : HasWeakTimeDerivInitial M.Ω M.T x v r) (hL : HasNeumannLaplacian M.Ω M.T x D L)
    (ht' : HasWeakTimeDerivInitial M.Ω M.T y u r) (hK : HasNeumannLaplacian M.Ω M.T y E K) :
    M.ZeroField (x - y) (v - u) (L - K) := by
  refine ⟨⟨ht.1.sub ht'.1, ht.2.1.sub ht'.2.1, MemLp.zero, ?_⟩,
    D - E, ⟨ht.1.sub ht'.1, fun i => (hL.1.2.1 i).sub (hK.1.2.1 i), ?_⟩,
    hL.2.1.sub hK.2.1, ?_⟩
  · intro φ hφ
    have h := ht.2.2.2 φ hφ
    have h' := ht'.2.2.2 φ hφ
    simp only [Pi.sub_apply, sub_mul, Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    rw [integral_sub (test_pair (M := M) hφ (0, 1) ht.1).1 (test_pair hφ (0, 1) ht'.1).1,
      integral_sub (test_pair (M := M) hφ (0, 1) ht.2.1).2 (test_pair hφ (0, 1) ht'.2.1).2]
    linarith
  · intro φ hφ i
    let e : SpaceTime := (EuclideanSpace.single i 1, 0)
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (test_pair (M := M) hφ e ht.1).1 (test_pair hφ e ht'.1).1,
      integral_sub (test_pair (M := M) hφ e (hL.1.2.1 i)).2
        (test_pair hφ e (hK.1.2.1 i)).2]
    linarith [hL.1.2.2 φ hφ i, hK.1.2.2 φ hφ i]
  · intro φ hφ
    have hi {d : Fin 3 → SpaceTime → ℝ} (hd : ∀ i, MemLp (d i) 2 Q[M]) :
        Integrable (fun p => ∑ i, d i p * fderiv ℝ φ p (EuclideanSpace.single i 1, 0)) Q[M] :=
      integrable_finsetSum _ fun i _ => (test_pair hφ _ (hd i)).1
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [integral_sub (test_pair (M := M) hφ (0, 1) hL.2.1).2 (test_pair hφ (0, 1) hK.2.1).2,
      integral_sub (hi hL.1.2.1) (hi hK.1.2.1)]
    linarith [hL.2.2 φ hφ, hK.2.2 φ hφ]

/-- Differences of zero-initial fields preserve the weak derivative and Laplacian relations. -/
public theorem ZeroField.sub (hx : M.ZeroField x v L) (hy : M.ZeroField y u K) :
    M.ZeroField (x - y) (v - u) (L - K) := by
  obtain ⟨ht, D, hd⟩ := hx
  obtain ⟨ht', E, he⟩ := hy
  exact zeroField_sub ht hd ht' he

/-- Multiplication of a scalar field by `exp(a t)` at time `t`. -/
private def weighted (a : ℝ) (x : SpaceTime → ℝ) (w : SpaceTime) :=
  Real.exp (a * w.2) * x w

private theorem weight_bound (hM : M.Assumptions) (a : ℝ) :
    MemLp (fun w : SpaceTime => Real.exp (a * w.2)) ⊤ Q[M] := by
  obtain ⟨ρ, hρ, he, _⟩ := hM.domain.exists_definingFunction
  have ho : IsOpen M.Ω := he.symm ▸ isOpen_lt hρ.continuous continuous_const
  have hm : MeasurableSet M.Q := (ho.prod isOpen_Ioo).measurableSet
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  apply MemLp.of_bound (by fun_prop) (Real.exp (|a| * M.T))
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul (le_abs_self a) hz.2.2.le hz.2.1.le (abs_nonneg _)

private theorem ZeroField.weight (hM : M.Assumptions) (hx : M.ZeroField x v L) (a : ℝ) :
    M.ZeroField (weighted a x) (fun w => weighted a v w + a * weighted a x w)
      (weighted a L) := by
  obtain ⟨ht, D, hL⟩ := hx
  let E := fun z : SpaceTime => Real.exp (a * z.2)
  have hE : ContDiff ℝ ∞ E := by unfold E; fun_prop
  have hw {f : SpaceTime → ℝ} (h : MemLp f 2 Q[M]) : MemLp (weighted a f) 2 Q[M] :=
    (weight_bound hM a).mul h
  have htest {φ : SpaceTime → ℝ} {U : Set SpaceTime} (hφ : IsSpaceTimeTestFunction U φ) :
      IsSpaceTimeTestFunction U (E * φ) :=
    ⟨hE.mul hφ.1, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩
  have hd {φ : SpaceTime → ℝ} {U : Set SpaceTime} (hφ : IsSpaceTimeTestFunction U φ)
      (z w : SpaceTime) : fderiv ℝ (E * φ) z w = E z * fderiv ℝ φ z w +
        φ z * (E z * (a * w.2)) := by
    have h := (Real.hasDerivAt_exp _).comp_hasFDerivAt z
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul a)
    change HasFDerivAt E _ z at h
    rw [(h.mul (hφ.1.differentiable (by simp) z).hasFDerivAt).fderiv]
    rfl
  have hx := hw ht.1
  have hv := hw ht.2.1
  refine ⟨⟨hx, hv.add (hx.const_mul a), MemLp.zero, ?_⟩, fun i => weighted a (D i),
    ⟨hx, fun i => hw (hL.1.2.1 i), ?_⟩, hw hL.2.1, ?_⟩
  · intro φ hφ
    have h := ht.2.2.2 _ (htest hφ)
    let d := fun z => fderiv ℝ φ z (0, 1)
    have hi : Integrable (fun z => weighted a x z * d z) Q[M] := (test_pair hφ _ hx).1
    have hj : Integrable (fun z => weighted a v z * φ z) Q[M] := (test_pair hφ (0, 1) hv).2
    have hk : Integrable (fun z => a * weighted a x z * φ z) Q[M] :=
      (test_pair hφ (0, 1) (hx.const_mul a)).2
    have he (z : SpaceTime) : x z * fderiv ℝ (E * φ) z (0, 1) =
        weighted a x z * d z + a * weighted a x z * φ z := by
      rw [hd hφ]; simp only [weighted, E, d]; ring
    have he' (z : SpaceTime) : v z * (E * φ) z = weighted a v z * φ z := by
      simp only [Pi.mul_apply, weighted, E]; ring
    simp only [he, he', Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h
    simp only [add_mul, Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    rw [integral_add hi hk] at h
    rw [integral_add hj hk, add_comm (∫ z in cylinder M.Ω M.T, weighted a v z * φ z),
      ← add_assoc]
    exact h
  · intro φ hφ i
    have h := hL.1.2.2 _ (htest hφ) i
    simp only [hd hφ, Pi.mul_apply, mul_zero, add_zero] at h
    simpa only [weighted, E, mul_assoc, mul_left_comm, mul_comm] using h
  · intro φ hφ
    have h := hL.2.2 _ (htest hφ)
    simp only [hd hφ, Pi.mul_apply, mul_zero, add_zero] at h
    simpa only [weighted, E, mul_assoc, mul_left_comm, mul_comm] using h

/-- A principal system shifts its time coefficient by `-b` upon multiplying each state and
source by `exp(b t)`. -/
private theorem Principal.weight (hM : M.Assumptions) (hx : M.Principal a f g h x y z) (b : ℝ) :
    M.Principal (a - b) (weighted b f) (weighted b g) (weighted b h)
      (weighted b x) (weighted b y) (weighted b z) := by
  obtain ⟨xt, yt, zt, Lx, Ly, Lz, h1, h2, h3, he⟩ := hx
  refine ⟨_, _, _, _, _, _, h1.weight hM b, h2.weight hM b, h3.weight hM b, ?_⟩
  filter_upwards [he] with p hp
  simp only [weighted, ← hp.1, ← hp.2.1, ← hp.2.2]
  constructor
  · ring
  constructor <;> ring

/-- Subtracting solutions of the same shifted principal system subtracts their three sources. -/
public theorem Principal.sub {f' g' h' x' y' z' : SpaceTime → ℝ}
    (A : M.Principal a f g h x y z) (B : M.Principal a f' g' h' x' y' z') :
    M.Principal a (f - f') (g - g') (h - h') (x - x') (y - y') (z - z') := by
  obtain ⟨xt, yt, zt, Lx, Ly, Lz, h1, h2, h3, he⟩ := A
  obtain ⟨xt', yt', zt', Lx', Ly', Lz', h1', h2', h3', he'⟩ := B
  refine ⟨_, _, _, _, _, _, h1.sub h1', h2.sub h2', h3.sub h3', ?_⟩
  filter_upwards [he, he'] with p hp hp'
  simp only [Pi.sub_apply, ← hp.1, ← hp'.1, ← hp.2.1, ← hp'.2.1, ← hp.2.2, ← hp'.2.2]
  constructor
  · ring
  constructor <;> ring

private theorem scalar_shift (hM : M.Assumptions) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 1 ≤ c * a → ∀ f : SpaceTime → ℝ, MemLp f 2 Q[M] →
      ∃ y v L : SpaceTime → ℝ, M.ZeroField y v L ∧
        (∀ w, c * (v w + a * y w) - L w = f w) ∧
        a * lpNorm y 2 Q[M] ≤ C * lpNorm f 2 Q[M] ∧
        lpNorm (fun w => v w + a * y w) 2 Q[M] ≤ C * lpNorm f 2 Q[M] ∧
        lpNorm L 2 Q[M] ≤ C * lpNorm f 2 Q[M] ∧ MemLp y 4 Q[M] ∧
        lpNorm y 4 Q[M] ≤ C * lpNorm f 2 Q[M] := by
  obtain ⟨C, hC, hc'⟩ := heat_exists hM.domain hM.T_pos hc
  let B := 3 + 2 / c + C
  have hB : 1 ≤ B := by unfold B; linarith [div_pos zero_lt_two hc]
  refine ⟨B, hB, ?_⟩
  intro a ha f hf
  have ha₀ : 0 < a := pos_of_mul_pos_right (zero_lt_one.trans_le ha) hc.le
  obtain ⟨y, v, d, ht, hl, hv, hy, h₄, hn⟩ := hc' (c * a) ha f hf
  let L := fun z => c * v z + c * a * y z - f z
  have hmul (a : ℝ) (ha : 0 ≤ a) (y : SpaceTime → ℝ) :
      lpNorm (fun z => a * y z) 2 Q[M] = a * lpNorm y 2 Q[M] := by
    change lpNorm (a • y) 2 Q[M] = _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ha]
  have hm : 0 ≤ lpNorm f 2 Q[M] := lpNorm_nonneg
  have h1 : lpNorm v 2 Q[M] ≤ 1 / c * lpNorm f 2 Q[M] := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hc]; exact hv
  have h2 : a * lpNorm y 2 Q[M] ≤ 1 / c * lpNorm f 2 Q[M] := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hc, ← mul_assoc]; exact hy
  have hsmall : 2 / c ≤ B := by unfold B; linarith
  have h₀ : 1 / c ≤ B := (div_le_div_of_nonneg_right one_le_two hc.le).trans hsmall
  refine ⟨y, v, L, ⟨ht, d, hl⟩, fun z => by unfold L; ring, h2.trans
    (mul_le_mul_of_nonneg_right h₀ hm), ?_, ?_, h₄, hn.trans
      (mul_le_mul_of_nonneg_right (by unfold B; linarith [div_pos zero_lt_two hc]) hm)⟩
  · refine (lpNorm_add_le (g := fun z => a * y z) ht.2.1 (by norm_num)).trans ?_
    rw [hmul a ha₀.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall hm)
    exact (add_le_add h1 h2).trans_eq (by ring)
  · have hh := lpNorm_sub_le (g := f)
      ((ht.2.1.const_mul c).add (ht.1.const_mul (c * a))) (by norm_num)
    have hadd := lpNorm_add_le (g := fun z => c * a * y z) (ht.2.1.const_mul c) (by norm_num)
    rw [hmul c hc.le, hmul (c * a) (zero_le_one.trans ha)] at hadd
    have he : 3 ≤ B := by unfold B; linarith [div_pos zero_lt_two hc]
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right he hm))
    linarith only [hv, hy, hadd]

private theorem principal_exists (hM : M.Assumptions) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 1 ≤ a → 1 ≤ M.α * a → 1 ≤ M.β * a →
      ∀ f g h : SpaceTime → ℝ, MemLp f 2 Q[M] → MemLp g 2 Q[M] → MemLp h 2 Q[M] →
      ∃ x y z : SpaceTime → ℝ, M.Principal a f g h x y z ∧
        a * (lpNorm x 2 Q[M] + lpNorm y 2 Q[M] + lpNorm z 2 Q[M]) ≤
          C * (lpNorm f 2 Q[M] + lpNorm g 2 Q[M] + lpNorm h 2 Q[M]) ∧
        MemLp x 4 Q[M] ∧ MemLp y 4 Q[M] ∧ MemLp z 4 Q[M] ∧
        lpNorm x 4 Q[M] + lpNorm y 4 Q[M] + lpNorm z 4 Q[M] ≤
          C * (lpNorm f 2 Q[M] + lpNorm g 2 Q[M] + lpNorm h 2 Q[M]) := by
  obtain ⟨A, hA, hx⟩ := scalar_shift hM hM.α_pos
  obtain ⟨B, hB, hy⟩ := scalar_shift hM hM.β_pos
  obtain ⟨C, hC, hz⟩ := scalar_shift hM zero_lt_one
  have hχ := hM.χ_pos
  let D := A * (1 + B) + B + C * (1 + M.χ * B)
  refine ⟨D, ?_, ?_⟩
  · exact (hB.trans (le_add_of_nonneg_left (by positivity : 0 ≤ A * (1 + B)))).trans
      (le_add_of_nonneg_right (by positivity))
  intro a ha hα hβ f g h hf hg hh
  obtain ⟨y, yt, Ly, hY, eY, y₂, yt₂, ly₂, my, y₄⟩ := hy a hβ g hg
  let F := f - (fun w => yt w + a * y w)
  let H := h - (fun w => M.χ * Ly w)
  have hF : MemLp F 2 Q[M] := hf.sub (hY.1.2.1.add (hY.1.1.const_mul a))
  have hH : MemLp H 2 Q[M] := hh.sub (hY.2.choose_spec.2.1.const_mul M.χ)
  obtain ⟨x, xt, Lx, hX, eX, x₂, -, -, mx, x₄⟩ := hx a hα F hF
  obtain ⟨z, zt, Lz, hZ, eZ, z₂, -, -, mz, z₄⟩ := hz a (by simpa) H hH
  let N := lpNorm f 2 Q[M] + lpNorm g 2 Q[M] + lpNorm h 2 Q[M]
  have hfn : lpNorm f 2 Q[M] ≤ N := le_add_of_le_of_nonneg
    (le_add_of_nonneg_right lpNorm_nonneg) lpNorm_nonneg
  have hgn : lpNorm g 2 Q[M] ≤ N := le_add_of_le_of_nonneg
    (le_add_of_nonneg_left lpNorm_nonneg) lpNorm_nonneg
  have hhn : lpNorm h 2 Q[M] ≤ N := le_add_of_nonneg_left (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  have hfn' : lpNorm F 2 Q[M] ≤ (1 + B) * N := by
    refine (lpNorm_sub_le hf (by norm_num)).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add hfn (yt₂.trans (mul_le_mul_of_nonneg_left hgn (by positivity)))
  have hhn' : lpNorm H 2 Q[M] ≤ (1 + M.χ * B) * N := by
    refine (lpNorm_sub_le hh (by norm_num)).trans ?_
    rw [add_mul, one_mul, mul_assoc]
    refine add_le_add hhn ?_
    change lpNorm (M.χ • Ly) 2 Q[M] ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hχ.le]
    exact mul_le_mul_of_nonneg_left
      (ly₂.trans (mul_le_mul_of_nonneg_left hgn (by positivity))) hχ.le
  have hbound : A * lpNorm F 2 Q[M] + B * lpNorm g 2 Q[M] + C * lpNorm H 2 Q[M] ≤ D * N := by
    unfold D
    rw [add_mul, add_mul, mul_assoc A, mul_assoc C]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfn' (by positivity))
      (mul_le_mul_of_nonneg_left hgn (by positivity))) (mul_le_mul_of_nonneg_left hhn'
        (by positivity))
  refine ⟨x, y, z, ⟨xt, yt, zt, Lx, Ly, Lz, hX, hY, hZ, ?_⟩, ?_, mx, my, mz,
    (add_le_add (add_le_add x₄ y₄) z₄).trans hbound⟩
  · filter_upwards with w
    have ex := eX w
    have ez := eZ w
    simp only [F, H, Pi.sub_apply] at ex ez
    exact ⟨by linarith only [ex], eY w, by linarith only [ez]⟩
  · rw [mul_add, mul_add]
    exact (add_le_add (add_le_add x₂ y₂) z₂).trans hbound

private theorem principal_unique (hM : M.Assumptions) (ha : 1 ≤ a) (hs : 0 < s) (hsT : s ≤ M.T)
    (A : M.Principal a f g h x y z) (hf : f =ᵐ[Q[M,s]] 0) (hg : g =ᵐ[Q[M,s]] 0)
    (hh : h =ᵐ[Q[M,s]] 0) : x =ᵐ[Q[M,s]] 0 ∧ y =ᵐ[Q[M,s]] 0 ∧ z =ᵐ[Q[M,s]] 0 := by
  obtain ⟨xt, yt, zt, Lx, Ly, Lz, h1, h2, h3, he⟩ := A
  have hr : Q[M,s] ≤ Q[M] := Measure.restrict_mono (prod_mono Subset.rfl
    (Ioo_subset_Ioo_right hsT)) le_rfl
  have he' : ∀ᵐ w ∂Q[M,s], M.α * (xt w + a * x w) + (yt w + a * y w) - Lx w = f w ∧
      M.β * (yt w + a * y w) - Ly w = g w ∧ zt w + a * z w - Lz w + M.χ * Ly w = h w :=
    ae_mono hr he
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨hy, hyt, hLy⟩ := heat_zero hM.domain hs hsT hM.β_pos (mul_pos hM.β_pos ha') h2.1
    h2.2.choose_spec (by
      filter_upwards [he', hg] with w hw hw'
      rw [Pi.zero_apply] at hw'
      linarith only [hw.2.1, hw'])
  refine ⟨(heat_zero hM.domain hs hsT hM.α_pos (mul_pos hM.α_pos ha') h1.1
      h1.2.choose_spec ?_).1, hy,
    (heat_zero hM.domain hs hsT zero_lt_one ha' h3.1 h3.2.choose_spec ?_).1⟩
  · filter_upwards [he', hf, hy, hyt] with w hw hw' hw₁ hw₂
    have hx := hw.1
    simp only [hw₁, hw₂, hw', Pi.zero_apply, mul_zero, add_zero] at hx
    linarith only [hx]
  · filter_upwards [he', hh, hLy] with w hw hw' hw₁
    simpa only [hw₁, hw', Pi.zero_apply, mul_zero, add_zero, one_mul] using hw.2.2

private theorem principal_bound (hM : M.Assumptions) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 1 ≤ a → 1 ≤ M.α * a → 1 ≤ M.β * a →
      ∀ s : ℝ, 0 < s → s ≤ M.T → ∀ f g h x y z : SpaceTime → ℝ,
        MemLp f 2 Q[M,s] → MemLp g 2 Q[M,s] → MemLp h 2 Q[M,s] → M.Principal a f g h x y z →
        a * (lpNorm x 2 Q[M,s] + lpNorm y 2 Q[M,s] + lpNorm z 2 Q[M,s]) ≤
          C * (lpNorm f 2 Q[M,s] + lpNorm g 2 Q[M,s] + lpNorm h 2 Q[M,s]) ∧
        MemLp x 4 Q[M,s] ∧ MemLp y 4 Q[M,s] ∧ MemLp z 4 Q[M,s] ∧
        lpNorm x 4 Q[M,s] + lpNorm y 4 Q[M,s] + lpNorm z 4 Q[M,s] ≤
          C * (lpNorm f 2 Q[M,s] + lpNorm g 2 Q[M,s] + lpNorm h 2 Q[M,s]) := by
  obtain ⟨C, hC, solve⟩ := principal_exists hM
  refine ⟨C, hC, ?_⟩
  intro a ha hα hβ s hs hsT f g h x y z hf hg hh hsys
  let U := cylinder M.Ω s
  have ho : IsOpen M.Ω := by
    obtain ⟨ρ, hρ, eq, _⟩ := hM.domain.exists_definingFunction
    rw [eq]; exact isOpen_lt hρ.continuous continuous_const
  have hm : MeasurableSet U := (ho.prod isOpen_Ioo).measurableSet
  have hu : U ⊆ M.Q := prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT)
  have hrest : Q[M].restrict U = Q[M,s] := Measure.restrict_restrict_of_subset hu
  have extend {w : SpaceTime → ℝ} (hw : MemLp w 2 Q[M,s]) : MemLp (U.indicator w) 2 Q[M] := by
    rw [memLp_indicator_iff_restrict hm.nullMeasurableSet, hrest]; exact hw
  have hn (w : SpaceTime → ℝ) : lpNorm (U.indicator w) 2 Q[M] = lpNorm w 2 Q[M,s] := by
    rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet, hrest,
      toReal_eLpNorm]
  have he (w : SpaceTime → ℝ) : w - U.indicator w =ᵐ[Q[M,s]] 0 := by
    filter_upwards [ae_restrict_mem hm] with p hp
    exact sub_eq_zero.mpr (indicator_of_mem (show p ∈ U from hp) w).symm
  obtain ⟨X, Y, Z, hsol, h₂, hX, hY, hZ, h₄⟩ := solve a ha hα hβ _ _ _
    (extend hf) (extend hg) (extend hh)
  obtain ⟨hx, hy, hz⟩ := principal_unique hM ha hs hsT (hsys.sub hsol) (he f) (he g) (he h)
  have hr : Q[M,s] ≤ Q[M] := Measure.restrict_mono hu le_rfl
  have eq {w W : SpaceTime → ℝ} (hw : w - W =ᵐ[Q[M,s]] 0) : w =ᵐ[Q[M,s]] W :=
    hw.mono fun _ h => sub_eq_zero.mp h
  have bound {w W : SpaceTime → ℝ} {p : ℝ≥0∞} (hw : w - W =ᵐ[Q[M,s]] 0)
      (hW : MemLp W p Q[M]) : lpNorm w p Q[M,s] ≤ lpNorm W p Q[M] := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae (eq hw)]
    exact ENNReal.toReal_mono hW.eLpNorm_ne_top (eLpNorm_mono_measure _ hr)
  simp_rw [hn] at h₂ h₄
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, -⟩ := hsol
  exact ⟨(mul_le_mul_of_nonneg_left (add_le_add (add_le_add (bound hx h1.1.1)
    (bound hy h2.1.1)) (bound hz h3.1.1)) (zero_le_one.trans ha)).trans h₂,
    (hX.mono_measure hr).ae_eq (eq hx).symm, (hY.mono_measure hr).ae_eq (eq hy).symm,
    (hZ.mono_measure hr).ae_eq (eq hz).symm,
    (add_le_add (add_le_add (bound hx hX) (bound hy hY)) (bound hz hZ)).trans h₄⟩

private abbrev Field := SpaceTime → ℝ
private abbrev Load := Field → Field → Field → Field
private abbrev H (M : Model) := Lp ℝ 2 Q[M]
private abbrev Triple (M : Model) := H M × H M × H M

/-- A source maps three `L²` fields on the model cylinder to `L²` and satisfies a pointwise
Lipschitz bound with coefficient `R` almost everywhere for every pair of `L²` input triples. -/
@[expose] public def IsLoad (M : Model) (R : ℝ)
    (F : (SpaceTime → ℝ) → (SpaceTime → ℝ) → (SpaceTime → ℝ) → SpaceTime → ℝ) : Prop :=
  (∀ x y z, MemLp x 2 Q[M] → MemLp y 2 Q[M] → MemLp z 2 Q[M] → MemLp (F x y z) 2 Q[M]) ∧
    ∀ x y z x' y' z', MemLp x 2 Q[M] → MemLp y 2 Q[M] → MemLp z 2 Q[M] →
      MemLp x' 2 Q[M] → MemLp y' 2 Q[M] → MemLp z' 2 Q[M] →
      ∀ᵐ w ∂Q[M], |F x y z w - F x' y' z' w| ≤
        R * (|x w - x' w| + |y w - y' w| + |z w - z' w|)

private theorem Principal.change {f' g' h' : Field} (A : M.Principal a f g h x y z)
    (hf : f =ᵐ[Q[M]] f') (hg : g =ᵐ[Q[M]] g') (hh : h =ᵐ[Q[M]] h') :
    M.Principal a f' g' h' x y z := by
  obtain ⟨xt, yt, zt, Lx, Ly, Lz, h1, h2, h3, he⟩ := A
  refine ⟨_, _, _, _, _, _, h1, h2, h3, ?_⟩
  filter_upwards [he, hf, hg, hh] with w hw h₁ h₂ h₃
  exact ⟨hw.1.trans h₁, hw.2.1.trans h₂, hw.2.2.trans h₃⟩

private theorem Principal.mem (A : M.Principal a f g h x y z) :
    MemLp x 2 Q[M] ∧ MemLp y 2 Q[M] ∧ MemLp z 2 Q[M] := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, _⟩ := A
  exact ⟨h1.1.1, h2.1.1, h3.1.1⟩

private theorem sum_bound {μ : Measure SpaceTime} {R : ℝ} (hR : 0 ≤ R)
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hz : MemLp z 2 μ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ)
    (h : ∀ᵐ w ∂μ, |f w| ≤ R * (|x w| + |y w| + |z w|) + |g w|) :
    lpNorm f 2 μ ≤ R * (lpNorm x 2 μ + lpNorm y 2 μ + lpNorm z 2 μ) + lpNorm g 2 μ := by
  let U := |x| + |y| + |z|
  have hu : MemLp U 2 μ := (hx.abs.add hy.abs).add hz.abs
  have hV : MemLp (R • U) 2 μ := hu.const_mul R
  refine le_trans (b := lpNorm (R • U + |g|) 2 μ) ?_ ?_
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    apply ENNReal.toReal_mono (hV.add hg.abs).eLpNorm_ne_top
    apply eLpNorm_mono_ae hf.aestronglyMeasurable
    filter_upwards [h] with w hw
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hw.trans (le_abs_self _)
  · refine (lpNorm_add_le hV (by norm_num)).trans ?_
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hR, lpNorm_abs hg.aestronglyMeasurable]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hR) _
    refine (lpNorm_add_le (hx.abs.add hy.abs) (by norm_num)).trans ?_
    refine (add_le_add_left (lpNorm_add_le hx.abs (g := |y|) (by norm_num)) _).trans_eq ?_
    rw [lpNorm_abs hx.aestronglyMeasurable, lpNorm_abs hy.aestronglyMeasurable,
      lpNorm_abs hz.aestronglyMeasurable]

private theorem weighted_mem (hM : M.Assumptions) (a : ℝ) (hx : MemLp x 2 Q[M]) :
    MemLp (weighted a x) 2 Q[M] := by
  exact (weight_bound hM a).mul hx

private theorem weighted_distance (hM : M.Assumptions) {R : ℝ} (hR : 0 ≤ R)
    {F : Load} (hf : M.IsLoad R F) (a : ℝ) (X Y : Triple M) :
    let f := fun W : Triple M => weighted (-a) (F (weighted a W.1) (weighted a W.2.1)
      (weighted a W.2.2))
    lpNorm (f X - f Y) 2 Q[M] ≤ 3 * R * dist X Y := by
  intro f
  have hmem (u : H M) := weighted_mem hM a (Lp.memLp u)
  have hm (W : Triple M) : MemLp (f W) 2 Q[M] := weighted_mem hM _
    (hf.1 _ _ _ (hmem W.1) (hmem W.2.1) (hmem W.2.2))
  have hd (u v : H M) : lpNorm (⇑u - ⇑v) 2 Q[M] = dist u v := by
    rw [Lp.dist_def, toReal_eLpNorm]
  have hb := sum_bound hR ((Lp.memLp X.1).sub (Lp.memLp Y.1))
    ((Lp.memLp X.2.1).sub (Lp.memLp Y.2.1)) ((Lp.memLp X.2.2).sub (Lp.memLp Y.2.2))
    ((hm X).sub (hm Y)) (g := 0) MemLp.zero (by
      filter_upwards [hf.2 _ _ _ _ _ _ (hmem X.1) (hmem X.2.1) (hmem X.2.2)
        (hmem Y.1) (hmem Y.2.1) (hmem Y.2.2)] with w hw
      have hh := mul_le_mul_of_nonneg_left hw (Real.exp_pos (-a * w.2)).le
      have hcancel (x y : Field) : Real.exp (-a * w.2) * |weighted a x w - weighted a y w| =
          |x w - y w| := by
        unfold weighted
        rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add,
          neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      rw [mul_left_comm _ R] at hh
      simp only [mul_add, hcancel] at hh
      simp only [f, Pi.sub_apply, Pi.zero_apply, abs_zero, add_zero]
      change |Real.exp (-a * w.2) * _ - Real.exp (-a * w.2) * _| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      simpa only [mul_add] using hh)
  rw [lpNorm_zero, add_zero, hd, hd, hd] at hb
  refine hb.trans ?_
  rw [show 3 * R * dist X Y = R * (dist X Y + dist X Y + dist X Y) by ring,
    Prod.dist_eq, Prod.dist_eq (x := X.2)]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans (le_max_right _ _))) hR

private theorem choose_shift (hM : M.Assumptions) (B : ℝ) :
    ∃ a : ℝ, 1 ≤ a ∧ 1 ≤ M.α * a ∧ 1 ≤ M.β * a ∧ B ≤ a := by
  refine ⟨max (max 1 (1 / M.α)) (max (1 / M.β) B), (le_max_left _ _).trans (le_max_left _ _),
    (div_le_iff₀' hM.α_pos).mp ((le_max_right _ _).trans (le_max_left _ _)),
    (div_le_iff₀' hM.β_pos).mp ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- On the full cylinder of a model satisfying its standing assumptions, the unshifted principal
system has a zero-initial solution for any three `L²` sources depending on the fields with a
common nonnegative pointwise Lipschitz bound as in `IsLoad`. -/
public theorem principal_solution (hM : M.Assumptions) {R : ℝ} (hR : 0 ≤ R)
    {F G H : (SpaceTime → ℝ) → (SpaceTime → ℝ) → (SpaceTime → ℝ) → SpaceTime → ℝ}
    (hF : M.IsLoad R F) (hG : M.IsLoad R G) (hH : M.IsLoad R H) :
    ∃ x y z, M.Principal 0 (F x y z) (G x y z) (H x y z) x y z := by
  obtain ⟨C, hC, solve⟩ := principal_exists hM
  obtain ⟨B, hB, bound⟩ := principal_bound hM
  obtain ⟨a, ha, hα, hβ, hlarge⟩ := choose_shift hM (18 * B * R)
  let W (F : Load) (X : Triple M) := weighted (-a) (F (weighted a X.1)
    (weighted a X.2.1) (weighted a X.2.2))
  have hm {F : Load} (h : M.IsLoad R F) (X : Triple M) : MemLp (W F X) 2 Q[M] :=
    weighted_mem hM _ (h.1 _ _ _ (weighted_mem hM _ (Lp.memLp X.1))
      (weighted_mem hM _ (Lp.memLp X.2.1)) (weighted_mem hM _ (Lp.memLp X.2.2)))
  choose x y z hx using fun X => solve a ha hα hβ _ _ _ (hm hF X) (hm hG X) (hm hH X)
  have hsol (X) := (hx X).1
  have hmem (X) := (hsol X).mem
  let S : Triple M → Triple M := fun X => ((hmem X).1.toLp _,
    (hmem X).2.1.toLp _, (hmem X).2.2.toLp _)
  have hdist {u v : Field} (hu : MemLp u 2 Q[M]) (hv : MemLp v 2 Q[M]) :
      dist (hu.toLp _) (hv.toLp _) = lpNorm (u - v) 2 Q[M] := by
    rw [dist_eq_norm_sub, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm]
  have hcontract : ContractingWith (1 / 2) S := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro X Y
    have hA := (bound a ha hα hβ M.T hM.T_pos le_rfl _ _ _ _ _ _
      ((hm hF X).sub (hm hF Y)) ((hm hG X).sub (hm hG Y)) ((hm hH X).sub (hm hH Y))
      ((hsol X).sub (hsol Y))).1
    have h' := hA.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (weighted_distance hM hR hF a X Y) (weighted_distance hM hR hG a X Y))
      (weighted_distance hM hR hH a X Y)) (zero_le_one.trans hB))
    have he : dist (S X) (S Y) ≤ lpNorm (x X - x Y) 2 Q[M] +
        lpNorm (y X - y Y) 2 Q[M] + lpNorm (z X - z Y) 2 Q[M] := by
      simp only [S, Prod.dist_eq, hdist]
      have h1 := lpNorm_nonneg (f := x X - x Y) (p := 2) (μ := Q[M])
      have h2 := lpNorm_nonneg (f := y X - y Y) (p := 2) (μ := Q[M])
      have h3 := lpNorm_nonneg (f := z X - z Y) (p := 2) (μ := Q[M])
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    norm_num
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ha)
    exact (mul_le_mul_of_nonneg_left he (zero_le_one.trans ha)).trans (h'.trans (by
      linarith only [mul_le_mul_of_nonneg_right hlarge (dist_nonneg (x := X) (y := Y))]))
  let X := hcontract.fixedPoint
  have he : S X = X := hcontract.fixedPoint_isFixedPt
  have heq : ∀ᵐ w ∂Q[M], X.1 w = x X w ∧ X.2.1 w = y X w ∧ X.2.2 w = z X w := by
    have h : ∀ᵐ w ∂Q[M], (S X).1 w = x X w ∧ (S X).2.1 w = y X w ∧ (S X).2.2 w = z X w :=
      (hmem X).1.coeFn_toLp.and ((hmem X).2.1.coeFn_toLp.and (hmem X).2.2.coeFn_toLp)
    rwa [he] at h
  have hsource {F : Load} (hf : M.IsLoad R F) : weighted a (W F X) =ᵐ[Q[M]]
      F (weighted a (x X)) (weighted a (y X)) (weighted a (z X)) := by
    have hl := hf.2 _ _ _ _ _ _ (weighted_mem hM a (Lp.memLp X.1))
      (weighted_mem hM a (Lp.memLp X.2.1)) (weighted_mem hM a (Lp.memLp X.2.2))
      (weighted_mem hM a (hmem X).1) (weighted_mem hM a (hmem X).2.1)
      (weighted_mem hM a (hmem X).2.2)
    filter_upwards [heq, hl] with w hew hw
    have he₁ : weighted a X.1 w = weighted a (x X) w := by simp [weighted, hew.1]
    have he₂ : weighted a X.2.1 w = weighted a (y X) w := by simp [weighted, hew.2.1]
    have he₃ : weighted a X.2.2 w = weighted a (z X) w := by simp [weighted, hew.2.2]
    simp only [he₁, he₂, he₃, sub_self, abs_zero, add_zero, mul_zero, abs_nonpos_iff,
      sub_eq_zero] at hw
    change Real.exp (a * w.2) * (Real.exp (-a * w.2) * _) = _
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    exact hw
  have h := (hsol X).weight hM a
  rw [sub_self] at h
  exact ⟨_, _, _, h.change (hsource hF) (hsource hG) (hsource hH)⟩

private theorem weight_range (hM : M.Assumptions) (ha : 1 ≤ a) (hsT : s ≤ M.T) :
    ∀ᵐ w ∂Q[M,s], Real.exp (-a * w.2) ≤ 1 ∧ Real.exp (a * w.2) ≤ Real.exp (a * M.T) := by
  have ho : IsOpen M.Ω := by
    obtain ⟨ρ, hρ, eq, _⟩ := hM.domain.exists_definingFunction
    rw [eq]; exact isOpen_lt hρ.continuous continuous_const
  have hm : MeasurableSet (cylinder M.Ω s) := (ho.prod isOpen_Ioo).measurableSet
  filter_upwards [ae_restrict_mem hm] with w hw
  exact ⟨Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (zero_le_one.trans ha)) hw.2.1.le),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw.2.2.le.trans hsT) (zero_le_one.trans ha))⟩

private theorem unweight {p : ℝ≥0∞} (hM : M.Assumptions) (ha : 1 ≤ a) (hsT : s ≤ M.T)
    (hx : MemLp x 2 Q[M]) (hw : MemLp (weighted (-a) x) p Q[M,s]) :
    MemLp x p Q[M,s] ∧ lpNorm x p Q[M,s] ≤
      Real.exp (a * M.T) * lpNorm (weighted (-a) x) p Q[M,s] := by
  have hm := hx.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT)) le_rfl)
  have hle : ∀ᵐ w ∂Q[M,s], ‖x w‖ ≤ Real.exp (a * M.T) * ‖weighted (-a) x w‖ := by
    filter_upwards [weight_range hM ha hsT] with w h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _))
    rw [weighted, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨hw.of_le_mul hm hle, ?_⟩
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hle p)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, toReal_eLpNorm,
    toReal_eLpNorm] at hh

/-- For a model satisfying its standing assumptions and fixed `R ≥ 0`, consider an unshifted
principal solution. On any initial cylinder of positive duration at most `T`, suppose the three
sources and `k` are in `L²` and the sum of the absolute sources is at most `R` times the sum of
the absolute field values plus `|k|`, almost everywhere. All three fields belong to `L⁴` there.
Their six `L²` and `L⁴` norms sum to at most `C` times the `L²` norm of `k` on that cylinder,
with a common `C ≥ 1`. -/
public theorem principal_stability (hM : M.Assumptions) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ M.T → ∀ f g h x y z k : SpaceTime → ℝ,
      M.Principal 0 f g h x y z → MemLp f 2 Q[M,s] → MemLp g 2 Q[M,s] → MemLp h 2 Q[M,s] →
      MemLp k 2 Q[M,s] →
      (∀ᵐ w ∂Q[M,s], |f w| + |g w| + |h w| ≤ R * (|x w| + |y w| + |z w|) + |k w|) →
      MemLp x 4 Q[M,s] ∧ MemLp y 4 Q[M,s] ∧ MemLp z 4 Q[M,s] ∧
      lpNorm x 2 Q[M,s] + lpNorm y 2 Q[M,s] + lpNorm z 2 Q[M,s] +
        (lpNorm x 4 Q[M,s] + lpNorm y 4 Q[M,s] + lpNorm z 4 Q[M,s]) ≤ C * lpNorm k 2 Q[M,s] := by
  obtain ⟨B, hB, bound⟩ := principal_bound hM
  obtain ⟨a, ha, hα, hβ, hlarge⟩ := choose_shift hM (6 * B * R)
  let E := Real.exp (a * M.T)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨1 + 12 * E * B, le_add_of_nonneg_right (by positivity), ?_⟩
  intro s hs hsT f g h x y z k A hf hg hh hk hbound
  have hr : Q[M,s] ≤ Q[M] := Measure.restrict_mono (prod_mono Subset.rfl
    (Ioo_subset_Ioo_right hsT)) le_rfl
  have hm {f : Field} (hf : MemLp f 2 Q[M,s]) : MemLp (weighted (-a) f) 2 Q[M,s] :=
    ((weight_bound hM (-a)).mono_measure hr).mul hf
  have hsys := A.weight hM (-a)
  rw [zero_sub, neg_neg] at hsys
  obtain ⟨h2, hX, hY, hZ, h4⟩ := bound a ha hα hβ s hs hsT _ _ _ _ _ _
    (hm hf) (hm hg) (hm hh) hsys
  obtain ⟨hx, hy, hz⟩ := A.mem
  let N (p : ℝ≥0∞) := lpNorm (weighted (-a) x) p Q[M,s] + lpNorm (weighted (-a) y) p Q[M,s] +
    lpNorm (weighted (-a) z) p Q[M,s]
  let r := lpNorm k 2 Q[M,s]
  have hr₀ : 0 ≤ r := lpNorm_nonneg
  have hN : 0 ≤ N 2 := add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  have hload {u : Field} (hu : MemLp u 2 Q[M,s])
      (hle : ∀ w, |u w| ≤ |f w| + |g w| + |h w|) : lpNorm (weighted (-a) u) 2 Q[M,s] ≤
        R * N 2 + r := by
    refine sum_bound hR (hm (hx.mono_measure hr)) (hm (hy.mono_measure hr))
      (hm (hz.mono_measure hr)) (hm hu) hk ?_
    filter_upwards [weight_range hM ha hsT, hbound] with w hw hw'
    simp only [weighted, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb := mul_le_mul_of_nonneg_left ((hle w).trans hw') (Real.exp_pos (-a * w.2)).le
    refine hb.trans ?_
    have hle' := mul_le_of_le_one_left (abs_nonneg (k w)) hw.1
    linarith only [hle']
  have h₁ := hload hf (fun w => by linarith [abs_nonneg (g w), abs_nonneg (h w)])
  have h₂ := hload hg (fun w => by linarith [abs_nonneg (f w), abs_nonneg (h w)])
  have h₃ := hload hh (fun w => by linarith [abs_nonneg (f w), abs_nonneg (g w)])
  have hub := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (zero_le_one.trans hB)
  have hA : a * N 2 ≤ B * (R * N 2 + r + (R * N 2 + r) + (R * N 2 + r)) := h2.trans hub
  have hB' : N 4 ≤ B * (R * N 2 + r + (R * N 2 + r) + (R * N 2 + r)) := h4.trans hub
  have ht : N 2 + N 4 ≤ 12 * B * r := by
    linarith only [hA, hB', mul_le_mul_of_nonneg_right hlarge hN,
      mul_le_mul_of_nonneg_right ha hN]
  obtain ⟨mx, ex⟩ := unweight hM ha hsT hx hX
  obtain ⟨my, ey⟩ := unweight hM ha hsT hy hY
  obtain ⟨mz, ez⟩ := unweight hM ha hsT hz hZ
  refine ⟨mx, my, mz, ?_⟩
  have el₂ := (unweight hM ha hsT hx (hm (hx.mono_measure hr))).2
  have em₂ := (unweight hM ha hsT hy (hm (hy.mono_measure hr))).2
  have en₂ := (unweight hM ha hsT hz (hm (hz.mono_measure hr))).2
  refine (add_le_add (add_le_add (add_le_add el₂ em₂) en₂)
    (add_le_add (add_le_add ex ey) ez)).trans ?_
  calc
    _ = E * (N 2 + N 4) := by unfold E N; ring
    _ ≤ E * (12 * B * r) := mul_le_mul_of_nonneg_left ht hE.le
    _ ≤ _ := by unfold r at *; linarith

end Model
end
end Domains.Biology.CancerGenomics.ChemotacticTumourControl

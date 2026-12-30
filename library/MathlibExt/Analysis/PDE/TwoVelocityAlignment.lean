/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-velocity kinetic alignment

The collision operator exchanges mass between two unit velocities. For `γ > 1` and fixed
positive total mass `ρ`, the derivative of `w ↦ Q(w,ρ-w)` at the aligned state `w = 0` is `-1`.
At an isotropic state `(m,m)` with `m > 0`, the derivative of the first collision component
in direction `(1,-1)` is `γ - 1`. These give the two different first-order Chapman–Enskog
balances. Spatial profiles below live on the unit torus.
-/

@[expose] public section

namespace TwoVelocityAlignment

open Set MeasureTheory

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The collision term for the component of density `a`, with opposite density `b` and
sensitivity `γ`, is `(b a^γ - a b^γ)/(a^γ + b^γ)` if `a+b > 0`, and zero otherwise.
The kinetic model uses nonnegative densities and `γ > 0`; the formula is total on reals.

Sources: J. Banasiak and M. Lachowicz, *On a macroscopic limit of a kinetic model of alignment*,
arXiv:1207.2643, equation (3). -/
noncomputable def collision (γ a b : ℝ) : ℝ :=
  if 0 < a + b then (b * a ^ γ - a * b ^ γ) / (a ^ γ + b ^ γ) else 0

/-- Exchanging the two components negates the collision term for every real `γ`, `a`, `b`.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equations (3) and (7). -/
theorem collision_swap (γ a b : ℝ) : collision γ b a = -collision γ a b := by
  unfold collision
  rw [add_comm b a, add_comm (b ^ γ) (a ^ γ)]
  split_ifs <;> ring

/-- At sensitivity one, the collision term vanishes for all real component values.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, §2 after equation (3). -/
@[simp] theorem collision_one (a b : ℝ) : collision 1 a b = 0 := by
  simp [collision, mul_comm]

/-- The collision term factors as `ab (a^(γ-1) - b^(γ-1))/(a^γ + b^γ)`.
* `a > 0` is the density in the selected direction.
* `b > 0` is the opposite density.
The algebraic identity for arbitrary real `γ` is derived here.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equation (57). -/
theorem collision_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (γ : ℝ) :
    collision γ a b = a * b * (a ^ (γ - 1) - b ^ (γ - 1)) / (a ^ γ + b ^ γ) := by
  simp only [collision, add_pos ha hb, ↓reduceIte, Real.rpow_sub_one ha.ne',
    Real.rpow_sub_one hb.ne']
  congr 1
  field_simp

/-- The collision term vanishes exactly at equal densities or on either axis, including vacuum.
* `γ > 0` is the sensitivity.
* `γ ≠ 1` excludes the free-streaming case.
* `a ≥ 0` is the density in the selected direction.
* `b ≥ 0` is the opposite density.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equations (4)–(6), including vacuum by (3). -/
theorem collision_eq_zero_iff {γ a b : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≠ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : collision γ a b = 0 ↔ a = b ∨ a = 0 ∨ b = 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [collision, Real.zero_rpow hγ.ne']
  rcases hb.eq_or_lt with rfl | hb
  · simp [collision, Real.zero_rpow hγ.ne']
  have hd := add_pos (Real.rpow_pos_of_pos ha γ) (Real.rpow_pos_of_pos hb γ)
  rw [collision_factor ha hb]
  simp [div_eq_zero_iff, hd.ne', ha.ne', hb.ne', sub_eq_zero,
    Real.rpow_left_inj ha.le hb.le (sub_ne_zero.mpr hγ₁)]

/-- The `a`-component gains mass exactly when it is the majority, `b < a`.
* `γ > 1` is the sensitivity.
* `a > 0` is the density in the selected direction.
* `b > 0` is the opposite density.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equations (3), (8), (9) and (57). -/
theorem collision_pos_iff_of_one_lt {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 < a) (hb : 0 < b) :
    0 < collision γ a b ↔ b < a := by
  rw [collision_factor ha hb, div_pos_iff_of_pos_right
    (add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)),
    mul_pos_iff_of_pos_left (mul_pos ha hb), sub_pos,
    Real.rpow_lt_rpow_iff hb.le ha.le (sub_pos.mpr hγ)]

/-- The `a`-component gains mass exactly when it is the minority, `a < b`.
* `γ < 1` is the exponent; the extension from the physical range `0 < γ < 1` is derived here.
* `a > 0` is the density in the selected direction.
* `b > 0` is the opposite density.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equations (3), (10) and (57). -/
theorem collision_pos_iff_of_lt_one {γ a b : ℝ} (hγ : γ < 1) (ha : 0 < a) (hb : 0 < b) :
    0 < collision γ a b ↔ a < b := by
  rw [collision_factor ha hb, div_pos_iff_of_pos_right
    (add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)),
    mul_pos_iff_of_pos_left (mul_pos ha hb), sub_pos,
    Real.rpow_lt_rpow_iff_of_neg hb ha (sub_neg.mpr hγ)]

/-- The total density of a spatially homogeneous trajectory equals its initial value.
* `t ∈ [0,T]` is the observation time.
* `a` has derivative `Q(a,b)` within `[0,T]` at every point of that interval.
* `b` has derivative `Q(b,a)` within `[0,T]` at every point of that interval.
The extension without sign restrictions on the densities or on `γ` is derived here.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equation (7). -/
theorem homogeneous_mass {γ T t : ℝ} {a b : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (ha : ∀ s ∈ Icc 0 T, HasDerivWithinAt a (collision γ (a s) (b s)) (Icc 0 T) s)
    (hb : ∀ s ∈ Icc 0 T, HasDerivWithinAt b (collision γ (b s) (a s)) (Icc 0 T) s) :
    a t + b t = a 0 + b 0 := by
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (a + b) 0 (Icc 0 T) s := by
    simpa only [collision_swap γ (a s) (b s), add_neg_cancel] using (ha s hs).add (hb s hs)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hz (C := 0) (by simp) t ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, Pi.add_apply] using h

/-- On the fixed-mass line `(w,ρ-w)`, the minority collision term has derivative `-1`
at the aligned state `w = 0`.
* `γ > 1` is the sensitivity.
* `ρ > 0` is the total density.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, (24) and the expansion following (40). -/
theorem hasDerivAt_collision_aligned {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) :
    HasDerivAt (fun w : ℝ => collision γ w (ρ - w)) (-1) 0 := by
  have hi := hasDerivAt_id' (0 : ℝ)
  have hm := hi.const_sub ρ
  have hp : HasDerivAt (fun w : ℝ => w ^ γ) 0 0 := by
    simpa [Real.zero_rpow (sub_pos.mpr hγ).ne'] using
      (Real.hasDerivAt_rpow_const (x := 0) (p := γ) (Or.inr hγ.le))
  have hq := hm.rpow_const (p := γ) (Or.inr hγ.le)
  have hd : (0 : ℝ) ^ γ + (ρ - 0) ^ γ ≠ 0 := by
    simpa [Real.zero_rpow (zero_lt_one.trans hγ).ne'] using (Real.rpow_pos_of_pos hρ γ).ne'
  have hsum (w : ℝ) : w + (ρ - w) = ρ := by ring
  simp only [collision, hsum, hρ, ↓reduceIte]
  convert ((hm.mul hp).sub (hi.mul hq)).fun_div (hp.add hq) hd using 1
  simp [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Real.zero_rpow (zero_lt_one.trans hγ).ne']
  field_simp [(Real.rpow_pos_of_pos hρ γ).ne']

/-- The first-order aligned Chapman–Enskog balance has no minority correction:
the derivative of `ε ↦ Q(ε w₁,ρ-ε w₁)` vanishes at zero iff `w₁ = 0`.
* `γ > 1` is the sensitivity.
* `ρ > 0` is the total density.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, §4 following equation (40). -/
theorem aligned_first_order_iff {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (w₁ : ℝ) :
    deriv (fun ε : ℝ => collision γ (ε * w₁) (ρ - ε * w₁)) 0 = 0 ↔ w₁ = 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).mul_const w₁
  have hd := (hasDerivAt_collision_aligned hγ hρ).comp_of_eq 0 h (zero_mul w₁).symm
  have he := hd.deriv
  simp only [Function.comp_def, one_mul, neg_one_mul] at he
  rw [he, neg_eq_zero]

/-- At the isotropic state `(m,m)`, the derivative of the first collision component in the
kinetic direction `(1,-1)` is `γ-1`.
* `m > 0` is the density of each component.
The formula for arbitrary real `γ` is derived here.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equation (23). -/
theorem hasDerivAt_collision_isotropic {m : ℝ} (hm : 0 < m) (γ : ℝ) :
    HasDerivAt (fun w : ℝ => collision γ (m + w) (m - w)) (γ - 1) 0 := by
  have hi := hasDerivAt_id' (0 : ℝ)
  have ha := hi.const_add m
  have hb := hi.const_sub m
  have hp := ha.rpow_const (p := γ) (Or.inl (by simpa using hm.ne'))
  have hq := hb.rpow_const (p := γ) (Or.inl (by simpa using hm.ne'))
  have hd : (m + 0) ^ γ + (m - 0) ^ γ ≠ 0 := by
    simpa only [add_zero, sub_zero] using (add_pos (Real.rpow_pos_of_pos hm γ)
      (Real.rpow_pos_of_pos hm γ)).ne'
  have hsum (w : ℝ) : 0 < m + w + (m - w) := by linarith
  simp only [collision, hsum, ↓reduceIte]
  convert ((hb.mul hp).sub (ha.mul hq)).fun_div (hp.add hq) hd using 1
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, add_zero, sub_zero, one_mul, neg_one_mul,
    Real.rpow_sub_one hm.ne']
  field_simp [hm.ne', (Real.rpow_pos_of_pos hm γ).ne', hd]
  ring

/-- The isotropic first-order kinetic balance `L(z,-z)₊ = p/2` for a total-density gradient
`p` is equivalent to the flux law `2z = -p/(1-γ)`. Here `L(z,-z)₊` is the directional
derivative of the actual collision operator.
* `m > 0` is the density of each component at the isotropic state.
* `γ ≠ 1` makes the kinetic linearization invertible; the full algebraic range is derived here.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equations (23), (32), (34)–(35). -/
theorem isotropic_flux_iff {m γ : ℝ} (hm : 0 < m) (hγ : γ ≠ 1) (p z : ℝ) :
    deriv (fun ε : ℝ => collision γ (m + ε * z) (m - ε * z)) 0 = p / 2 ↔
      2 * z = -p / (1 - γ) := by
  have h := (hasDerivAt_id' (0 : ℝ)).mul_const z
  have hd := (hasDerivAt_collision_isotropic hm γ).comp_of_eq 0 h (zero_mul z).symm
  have he := hd.deriv
  simp only [Function.comp_def, one_mul] at he
  rw [he, eq_div_iff (sub_ne_zero.mpr hγ.symm)]
  constructor <;> intro hbal <;> linarith

/-- The velocity of the `true` orientation is `+1`; that of `false` is `-1`.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, §2 and equation (3). -/
def velocity (j : Bool) : ℝ := if j then 1 else -1

/-- The aligned bulk density in direction `k` at time `t` is the sum of both initial
profiles translated by `k t` on the unit torus, with `velocity k` the signed unit speed.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, (27)–(30), (36), (38) and (46).
The initial mass is the hydrodynamic projection (38), not the single component printed in (41). -/
noncomputable def transportedMass (F : Bool → C(𝕋, ℝ)) (k : Bool) (t : ℝ) : C(𝕋, ℝ) :=
  ⟨fun x => (F k + F (!k)) (x - ((velocity k * t : ℝ) : 𝕋)), by fun_prop⟩

/-- At time zero the transported total mass minus the initial minority layer is exactly
the initial majority profile, for either orientation and all continuous initial profiles.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, (38), (44), (46); derived here. -/
theorem transportedMass_zero_sub (F : Bool → C(𝕋, ℝ)) (k : Bool) :
    transportedMass F k 0 - F (!k) = F k := by
  ext x
  simp [transportedMass]

/-- A nonnegative mild solution with initial profiles `F` at positive Knudsen number `ε`
has each component continuous in time in `C(𝕋,ℝ)` on `[0,T]`. Along every characteristic
`z(s) = x + j s`, the collision rate `Q(f_j,f_{-j})/ε` is interval integrable and its
integral from `0` to `t ∈ [0,T]` equals `f_j(t,z(t)) - F_j(x)`.
The predicate itself requires `ε > 0`; `γ` and `T` are real parameters.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equations (3), (14), (16), (45), (57). -/
def IsMildSolution (γ ε T : ℝ) (F : Bool → C(𝕋, ℝ)) (f : Bool → ℝ → C(𝕋, ℝ)) : Prop :=
  0 < ε ∧ ∀ j, ContinuousOn (f j) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ x : 𝕋,
    0 ≤ f j t x ∧
      let z := fun s : ℝ => x + ((velocity j * s : ℝ) : 𝕋)
      let rate := fun s => collision γ (f j s (z s)) (f (!j) s (z s)) / ε
      IntervalIntegrable rate volume 0 t ∧ f j t (z t) = F j x + ∫ s in (0 : ℝ)..t, rate s

/-- Purely aligned data give an exact traveling mild solution, with no initial layer:
translate the total density in direction `k` and keep the other component zero.
* `γ > 0` is the sensitivity.
* `ε > 0` is the Knudsen number.
* `F(-k) = 0` is the zero profile on the unit torus.
* `F(k) ≥ 0` pointwise.
The initial profiles are continuous. Either direction and any real horizon `T` are allowed.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, equations (12), (16) and (36). -/
theorem isMildSolution_traveling {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (T : ℝ)
    (F : Bool → C(𝕋, ℝ)) (k : Bool) (hF : F (!k) = 0) (hp : ∀ x, 0 ≤ F k x) :
    IsMildSolution γ ε T F (fun j t => if j = k then transportedMass F k t else 0) := by
  have hc : Continuous (transportedMass F k) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × 𝕋 => (F k + F (!k)) (p.2 - ((velocity k * p.1 : ℝ) : 𝕋)))
    fun_prop
  have hzero (a : ℝ) : collision γ a 0 = 0 := by simp [collision, Real.zero_rpow hγ.ne']
  have hzero' (a : ℝ) : collision γ 0 a = 0 := by simp [collision, Real.zero_rpow hγ.ne']
  refine ⟨hε, fun j => ?_⟩
  by_cases hj : j = k
  · subst j
    simp only [Bool.not_eq_self, ite_false]
    refine ⟨hc.continuousOn, fun t _ x => ?_⟩
    constructor
    · simpa [transportedMass, hF] using hp (x - ((velocity k * t : ℝ) : 𝕋))
    · simp [hzero, transportedMass, hF]
  · have hj' : j = !k := by cases j <;> cases k <;> simp_all
    subst j
    simp [hF, hzero', continuousOn_const]

/-- A continuous initial layer `h` on nonnegative fast time starts at the minority profile
`F(-k)` and solves `∂τ h = Q(h,ρ₀-h)` at each point of the unit torus, including a right
derivative at zero. Here `ρ₀ = F(k)+F(-k)` is the conserved total initial density.

Sources: Banasiak and Lachowicz, arXiv:1207.2643, (38), (43)–(44) and Lemma 5.1, using
(38) for the total mass rather than the single component printed in (41) and after (47). -/
def IsInitialLayer (γ : ℝ) (F : Bool → C(𝕋, ℝ)) (k : Bool) (h : ℝ → C(𝕋, ℝ)) : Prop :=
  ContinuousOn h (Ici 0) ∧ h 0 = F (!k) ∧ ∀ τ ∈ Ici 0, ∀ x : 𝕋,
    HasDerivWithinAt (fun s => h s x)
      (collision γ (h τ x) (F k x + F (!k) x - h τ x)) (Ici 0) τ

end TwoVelocityAlignment

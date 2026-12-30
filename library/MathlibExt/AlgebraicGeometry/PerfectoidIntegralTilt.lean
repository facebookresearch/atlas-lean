/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import MathlibExt.RingTheory.Perfectoid.FontaineThetaKernel
public import MathlibExt.RingTheory.Perfectoid.WittUntilt
public import MathlibExt.AlgebraicGeometry.HuberPairPointCriteria
public import MathlibExt.AlgebraicGeometry.IntegralTiltModels

/-!
# The integral tilt of a perfectoid pair

For a perfectoid pair `P` with its integral input, this file studies the sharp map from the
integral tilt to the power-bounded elements of `P`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidIntegralTilt.Internal

open TopologicalSpace Filter MathlibExt.RingTheory.CompleteHuberPairModels IntegralTiltModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime] {P : PerfectoidPair p} [D : IntegralInput p P]

/-- Every compatible system of `p`-power roots of power-bounded elements consists of the sharps of
the `p`-power roots of an element of the integral tilt. -/
private theorem exists_untiltRoot_eq (y : ℕ → P.powerbounded) (hy : ∀ n, y (n + 1) ^ p = y n) :
    ∃ c : IntegralRing p P, ∀ n, PreTilt.untiltRoot c n = y n := by
  have hy' : ∀ n m, y (n + m) ^ p ^ m = y n := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih => rw [← add_assoc, pow_succ', pow_mul, hy, ih]
  obtain ⟨c, hc⟩ : ∃ c : IntegralRing p P, ∀ n, PreTilt.coeff n c = Ideal.Quotient.mk _ (y n) :=
    ⟨⟨fun n ↦ Ideal.Quotient.mk _ (y n), fun n ↦ by rw [← map_pow, hy]⟩, fun n ↦ rfl⟩
  refine ⟨c, fun n ↦ ?_⟩
  change Perfection.teichmuller p (Ideal.span {(p : P.powerbounded)}) _ = _
  refine Perfection.teichmuller_spec fun m ↦ ⟨y (n + m), ?_, by rw [hy']; rfl⟩
  change _ = PreTilt.coeff m _
  rw [PreTilt.coeff_iterate_frobeniusEquiv_symm, hc, add_comm n m]

private theorem ext_untiltRoot {a b : IntegralRing p P}
    (h : ∀ n, PreTilt.untiltRoot a n = PreTilt.untiltRoot b n) : a = b := by
  refine Perfection.ext fun n ↦ ?_
  change PreTilt.coeff n a = PreTilt.coeff n b
  rw [← PreTilt.mk_untiltRoot, ← PreTilt.mk_untiltRoot, h]

/-- The map `a ↦ PreTilt.untiltRoot a n` is multiplicative. -/
theorem untiltRoot_mul (a b : IntegralRing p P) (n : ℕ) :
    PreTilt.untiltRoot (a * b) n = PreTilt.untiltRoot a n * PreTilt.untiltRoot b n := by
  rw [PreTilt.untiltRoot, PreTilt.untiltRoot, PreTilt.untiltRoot, ← map_mul]
  congr 1
  exact iterate_map_mul (frobeniusEquiv (IntegralRing p P) p).symm n a b

/-- If the sharp of `a` is a unit, `a ∣ b` exactly when the untilt of `a` divides that of `b`. -/
theorem dvd_iff_untilt_dvd {a b : IntegralRing p P} (ha : IsUnit (sharp p P a)) :
    a ∣ b ↔ PreTilt.untilt a ∣ PreTilt.untilt b := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul]
    exact dvd_mul_right _ _
  · rintro ⟨c, hc⟩
    have hun : ∀ n, IsUnit ((PreTilt.untiltRoot a n : P.powerbounded) : P.ring) := by
      intro n
      refine (isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp ?_
      have := congrArg (Subtype.val : P.powerbounded → P.ring)
        (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow a n)
      change ((PreTilt.untiltRoot a n : P.powerbounded) : P.ring) ^ p ^ n = _ at this
      rw [this]
      exact ha
    choose u hu using hun
    have hmem : ∀ n, ((u n)⁻¹ : P.ringˣ) * ((PreTilt.untiltRoot b n : P.powerbounded) : P.ring) ∈
        P.powerbounded := by
      intro n
      refine HuberPair.mem_powerbounded_of_pow_mem (n := p ^ n) (pow_pos hp.out.pos n) ?_
      have h1 := congrArg (Subtype.val : P.powerbounded → P.ring)
        (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow a n)
      have h2 := congrArg (Subtype.val : P.powerbounded → P.ring)
        (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow b n)
      change ((PreTilt.untiltRoot a n : P.powerbounded) : P.ring) ^ p ^ n = _ at h1
      change ((PreTilt.untiltRoot b n : P.powerbounded) : P.ring) ^ p ^ n = _ at h2
      rw [mul_pow, h2, hc]
      change _ * (((PreTilt.untilt a : P.powerbounded) : P.ring) * (c : P.ring)) ∈ _
      rw [← h1, ← hu n, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
      exact c.2
    obtain ⟨d, hd⟩ := exists_untiltRoot_eq (P := P) (fun n ↦ ⟨_, hmem n⟩) (fun n ↦ by
      apply Subtype.ext
      change (((u (n + 1))⁻¹ : P.ringˣ) *
        ((PreTilt.untiltRoot b (n + 1) : P.powerbounded) : P.ring)) ^ p =
        ((u n)⁻¹ : P.ringˣ) * ((PreTilt.untiltRoot b n : P.powerbounded) : P.ring)
      have h1 := congrArg (Subtype.val : P.powerbounded → P.ring) (PreTilt.untiltRoot_succ_pow a n)
      have h2 := congrArg (Subtype.val : P.powerbounded → P.ring) (PreTilt.untiltRoot_succ_pow b n)
      change ((PreTilt.untiltRoot a (n + 1) : P.powerbounded) : P.ring) ^ p = _ at h1
      change ((PreTilt.untiltRoot b (n + 1) : P.powerbounded) : P.ring) ^ p = _ at h2
      rw [← hu, ← hu, ← Units.val_pow_eq_pow_val] at h1
      rw [mul_pow, h2, ← Units.val_pow_eq_pow_val, inv_pow, Units.ext h1])
    refine ⟨d, ext_untiltRoot fun n ↦ ?_⟩
    rw [untiltRoot_mul, hd]
    apply Subtype.ext
    change _ = ((PreTilt.untiltRoot a n : P.powerbounded) : P.ring) * (((u n)⁻¹ : P.ringˣ) *
      ((PreTilt.untiltRoot b n : P.powerbounded) : P.ring))
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem dvd_untilt_iff_of_isUnit {a : IntegralRing p P} (u : P.ringˣ) (hu : u = sharp p P a)
    {x : P.powerbounded} :
    PreTilt.untilt a ∣ x ↔ ((u⁻¹ : P.ringˣ) : P.ring) * x ∈ P.powerbounded := by
  constructor
  · rintro ⟨c, rfl⟩
    have : ((PreTilt.untilt a * c : P.powerbounded) : P.ring) = u * c := by rw [hu]; rfl
    rw [this, Units.inv_mul_cancel_left]
    exact c.2
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    change (x : P.ring) = sharp p P a * _
    rw [← hu, Units.mul_inv_cancel_left]

/-- Every power-bounded element is a sharp up to a multiple of `p`. -/
theorem exists_eq_untilt_add (x : P.powerbounded) :
    ∃ (c : IntegralRing p P) (y : P.powerbounded), x = PreTilt.untilt c + p * y := by
  obtain ⟨c, hc⟩ := Perfection.coeff_surjective (R := ModP P.powerbounded p) (p := p)
    P.frobenius_surjective 0 (Ideal.Quotient.mk _ x)
  have h : Ideal.Quotient.mk (Ideal.span {(p : P.powerbounded)}) (PreTilt.untilt c) =
      Ideal.Quotient.mk _ x :=
    (PreTilt.mk_untilt_eq_coeff_zero (O := P.powerbounded) (p := p) c).trans hc
  rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  exact ⟨c, y, by rw [← hy]; ring⟩

/-- The sharp of `ϖ` is a topologically nilpotent unit whose square divides `p`. -/
structure IsUniformizer (P : PerfectoidPair p) [IntegralInput p P] (ϖ : IntegralRing p P) :
    Prop where
  /-- The sharp of `ϖ` is a unit. -/
  isUnit : IsUnit (sharp p P ϖ)
  /-- The sharp of `ϖ` is topologically nilpotent. -/
  nilpotent : IsTopologicallyNilpotent (sharp p P ϖ)
  /-- The square of the sharp of `ϖ` divides `p` among the power-bounded elements. -/
  sq_dvd : PreTilt.untilt ϖ ^ 2 ∣ (p : P.powerbounded)

variable (P) in
/-- The integral tilt has an element `ϖ` satisfying `IsUniformizer`. -/
theorem exists_isUniformizer : ∃ ϖ : IntegralRing p P, IsUniformizer P ϖ := by
  obtain ⟨u, hu⟩ := D.root_zero_unit
  obtain ⟨N, hN⟩ := HuberPair.exists_pow_mul_mem_powerbounded P.p_nilpotent
    ((u⁻¹ : P.ringˣ) : P.ring)
  obtain ⟨n, hn⟩ : ∃ n, 2 * (N + 1) ≤ p ^ n :=
    ⟨_, (Nat.lt_pow_self hp.out.one_lt).le⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
  let r : P.powerbounded := PreTilt.untiltRoot (rootElement p P) n
  have hr : (r : P.ring) ^ p ^ n = u := by
    have := congrArg (Subtype.val : P.powerbounded → P.ring)
      (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow (rootElement p P) n)
    change (r : P.ring) ^ p ^ n = sharp p P (rootElement p P) at this
    rw [this, sharp_root, hu]
  have hr1 : IsUnit (r : P.ring) :=
    (isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp (hr ▸ u.isUnit)
  obtain ⟨v, hv⟩ := hr1
  refine ⟨(frobeniusEquiv (IntegralRing p P) p).symm^[n] (rootElement p P), ⟨v, hv⟩, ?_, ?_⟩
  · refine HuberPair.isTopologicallyNilpotent_of_pow (pow_pos hp.out.pos n) ?_
    change IsTopologicallyNilpotent ((r : P.ring) ^ p ^ n)
    rw [hr, hu]
    exact D.root_zero_nilpotent
  · have hmem : ((v⁻¹ : P.ringˣ) : P.ring) ^ 2 * (p : P.ring) ∈ P.powerbounded := by
      refine HuberPair.mem_powerbounded_of_pow_mem N.succ_pos ?_
      have h1 : (((v⁻¹ : P.ringˣ) : P.ring) ^ 2 * (p : P.ring)) ^ (N + 1) =
          (r : P.ring) ^ j * (p * ((p : P.ring) ^ N * ((u⁻¹ : P.ringˣ) : P.ring))) := by
        have h2 : ((v⁻¹ : P.ringˣ) : P.ring) ^ (2 * (N + 1)) =
            (r : P.ring) ^ j * ((u⁻¹ : P.ringˣ) : P.ring) := by
          have h3 : v ^ (2 * (N + 1)) * v ^ j = u := by
            apply Units.ext
            rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hv, ← pow_add,
              ← hj, hr]
          rw [← hv, ← h3, mul_inv, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
            ← Units.val_mul, inv_pow]
          congr 1
          rw [mul_comm (v ^ (2 * (N + 1)))⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [mul_pow, ← pow_mul, h2]
        ring
      rw [h1]
      exact mul_mem (pow_mem r.2 j) (mul_mem (natCast_mem _ p) hN)
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (p : P.ring) = (r : P.ring) ^ 2 * (((v⁻¹ : P.ringˣ) : P.ring) ^ 2 * p)
    rw [← hv, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

section Tilt

variable (M : TiltModel p P)

/-- The sharp map is multiplicative. -/
theorem sharp_mul (a b : IntegralRing p P) : sharp p P (a * b) = sharp p P a * sharp p P b := by
  change ((PreTilt.untilt (a * b) : P.powerbounded) : P.ring) = _
  rw [map_mul]
  rfl

/-- The sharp map commutes with powers. -/
theorem sharp_pow (a : IntegralRing p P) (n : ℕ) : sharp p P (a ^ n) = sharp p P a ^ n := by
  change ((PreTilt.untilt (a ^ n) : P.powerbounded) : P.ring) = _
  rw [map_pow]
  rfl

/-- The sharps of elements of the integral tilt are power-bounded. -/
theorem sharp_mem (a : IntegralRing p P) : sharp p P a ∈ P.powerbounded := (PreTilt.untilt a).2

/-- The map `a ↦ PreTilt.untiltRoot a n` maps `0` to `0`. -/
theorem untiltRoot_zero (n : ℕ) : PreTilt.untiltRoot (0 : IntegralRing p P) n = 0 := by
  rw [PreTilt.untiltRoot, iterate_map_zero]
  exact Perfection.teichmuller_zero

private theorem isUnit_untiltRoot {a : IntegralRing p P} (ha : IsUnit (sharp p P a)) (n : ℕ) :
    IsUnit ((PreTilt.untiltRoot a n : P.powerbounded) : P.ring) := by
  rw [sharp, ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow a n, SubmonoidClass.coe_pow] at ha
  exact (isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp ha

/-- An element of the integral tilt whose sharp is a unit is a non-zero-divisor. -/
theorem eq_zero_of_mul_eq_zero {a b : IntegralRing p P} (ha : IsUnit (sharp p P a))
    (h : a * b = 0) : b = 0 := by
  refine ext_untiltRoot fun n ↦ ?_
  have h1 := untiltRoot_mul a b n
  rw [h, untiltRoot_zero] at h1
  have h2 := congrArg (Subtype.val : P.powerbounded → P.ring) h1
  rw [untiltRoot_zero]
  apply Subtype.ext
  exact (isUnit_untiltRoot ha n).mul_right_eq_zero.mp h2.symm

private theorem isUnit_sharp_rootElement : IsUnit (sharp p P (rootElement p P)) := by
  rw [sharp_root]
  exact D.root_zero_unit

/-- The map from the integral tilt to the ring of the tilt is injective. -/
theorem integralMap_injective : Function.Injective (TiltModel.integralMap p P M) := by
  refine M.ringEquiv.injective.comp (IsLocalization.injective (M := Submonoid.powers
    (rootElement p P)) _ ?_)
  rw [Submonoid.powers_le, mem_nonZeroDivisors_iff_left]
  exact fun b hb ↦ eq_zero_of_mul_eq_zero isUnit_sharp_rootElement hb

/-- The image of the root element in the ring of the tilt is a unit. -/
theorem isUnit_integralMap_rootElement :
    IsUnit (TiltModel.integralMap p P M (rootElement p P)) :=
  (IsLocalization.Away.algebraMap_isUnit (S := TateRing p P) (rootElement p P)).map M.ringEquiv

/-- Some power of the root element multiplies `x` into the image of the integral tilt. -/
theorem exists_integralMap_eq (x : M.pair.ring) : ∃ (n : ℕ) (a : IntegralRing p P),
    TiltModel.integralMap p P M (rootElement p P) ^ n * x = TiltModel.integralMap p P M a := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (rootElement p P) (M.ringEquiv.symm x)
  refine ⟨n, a, ?_⟩
  have := congrArg M.ringEquiv ha
  rw [map_mul, map_pow, RingEquiv.apply_symm_apply] at this
  rw [mul_comm]
  exact this

/-- The image of `a` lies in the plus subring of the tilt iff its sharp lies in `P.plus`. -/
theorem integralMap_mem_plus {a : IntegralRing p P} :
    TiltModel.integralMap p P M a ∈ M.pair.plus ↔ sharp p P a ∈ P.plus := by
  rw [M.plus]
  constructor
  · rintro ⟨b, hb, hb'⟩
    rwa [← integralMap_injective M hb]
  · exact fun h ↦ ⟨a, rfl, h⟩

/-- If the sharp of `a` is a unit, the image of `a` in the tilt is a unit. -/
theorem isUnit_integralMap {a : IntegralRing p P} (ha : IsUnit (sharp p P a)) :
    IsUnit (TiltModel.integralMap p P M a) := by
  -- `a` divides a power of the root element
  obtain ⟨u, hu⟩ := ha
  obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_mem_powerbounded D.root_zero_nilpotent
    ((u⁻¹ : P.ringˣ) : P.ring)
  have hdvd : a ∣ rootElement p P ^ n := by
    rw [dvd_iff_untilt_dvd (hu ▸ u.isUnit), dvd_untilt_iff_of_isUnit u hu, mul_comm]
    change sharp p P (rootElement p P ^ n) * _ ∈ _
    rw [sharp_pow, sharp_root]
    exact hn
  exact isUnit_of_dvd_unit (map_dvd (TiltModel.integralMap p P M) hdvd)
    (by rw [map_pow]; exact (isUnit_integralMap_rootElement M).pow n)

private theorem isTopologicallyNilpotent_integralMap_rootElement :
    IsTopologicallyNilpotent (TiltModel.integralMap p P M (rootElement p P)) := by
  obtain ⟨n, b, hb⟩ := exists_integralMap_eq M ((M.pair.parameter⁻¹ : M.pair.ringˣ) : M.pair.ring)
  refine HuberPair.isTopologicallyNilpotent_of_pow n.succ_pos ?_
  have h1 : TiltModel.integralMap p P M (rootElement p P) ^ (n + 1) =
      (M.pair.parameter : M.pair.ring) *
        TiltModel.integralMap p P M (rootElement p P * b) := by
    rw [map_mul, ← hb, pow_succ]
    rw [mul_left_comm, mul_left_comm (M.pair.parameter : M.pair.ring), Units.mul_inv, mul_one,
      mul_comm]
  rw [h1]
  refine HuberPair.isTopologicallyNilpotent_mul M.pair.parameter_nilpotent (M.pair.plus_bound ?_)
  rw [integralMap_mem_plus, sharp_mul]
  refine HuberPair.mem_plus_of_isTopologicallyNilpotent
    (HuberPair.isTopologicallyNilpotent_mul ?_ (sharp_mem b))
  rw [sharp_root]
  exact D.root_zero_nilpotent

private theorem isTopologicallyNilpotent_rootN (n : ℕ) : IsTopologicallyNilpotent
    (sharp p P ((frobeniusEquiv (IntegralRing p P) p).symm^[n] (rootElement p P))) := by
  have h := sharp_root p P
  rw [sharp, ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow _ n, SubmonoidClass.coe_pow] at h
  exact HuberPair.isTopologicallyNilpotent_of_pow (pow_pos hp.out.pos n)
    (h.symm ▸ D.root_zero_nilpotent :)

/-- The images of elements of the integral tilt in the tilt are power-bounded. -/
theorem integralMap_mem_powerbounded (a : IntegralRing p P) :
    TiltModel.integralMap p P M a ∈ M.pair.powerbounded := by
  have key : ∀ (n : ℕ) (b : IntegralRing p P), TiltModel.integralMap p P M
      ((frobeniusEquiv (IntegralRing p P) p).symm^[n] (rootElement p P) * b) ∈
        M.pair.powerbounded := by
    intro n b
    refine M.pair.plus_bound ?_
    rw [integralMap_mem_plus, sharp_mul]
    exact HuberPair.mem_plus_of_isTopologicallyNilpotent
      (HuberPair.isTopologicallyNilpotent_mul (isTopologicallyNilpotent_rootN n) (sharp_mem b))
  refine HuberPair.mem_powerbounded_of_forall_root (C := M.pair.toHuberPair) hp.out.one_lt
    (t := fun n ↦ TiltModel.integralMap p P M
      ((frobeniusEquiv (IntegralRing p P) p).symm^[n] (rootElement p P)))
    (isUnit_integralMap_rootElement M) (fun n ↦ ?_) (fun n ↦ by simpa using key n 1) fun n ↦ ?_
  · rw [← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow]
  · rw [← map_mul]
    exact key n a

/-- Every power-bounded element of the tilt comes from the integral tilt. -/
theorem exists_integralMap_eq_of_mem_powerbounded {x : M.pair.ring}
    (hx : x ∈ M.pair.powerbounded) : ∃ a, TiltModel.integralMap p P M a = x := by
  obtain ⟨N, a, ha⟩ := exists_integralMap_eq M x
  obtain ⟨u, hu⟩ := D.root_zero_unit
  have hdvd : rootElement p P ^ N ∣ a := by
    have hN : ((u ^ N : P.ringˣ) : P.ring) = sharp p P (rootElement p P ^ N) := by
      rw [sharp_pow, sharp_root, Units.val_pow_eq_pow_val, hu]
    rw [dvd_iff_untilt_dvd (hN ▸ (u ^ N).isUnit), dvd_untilt_iff_of_isUnit _ hN]
    refine HuberPair.mem_powerbounded_of_forall_root (C := P.toHuberPair) hp.out.one_lt
      (t := fun n ↦ sharp p P ((frobeniusEquiv (IntegralRing p P) p).symm^[n] (rootElement p P)))
      isUnit_sharp_rootElement (fun n ↦ congrArg (Subtype.val : P.powerbounded → P.ring)
        (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow _ n)) (fun n ↦ sharp_mem _) fun n ↦ ?_
    -- the product with a root lies in the plus subring of the tilt
    have h1 : TiltModel.integralMap p P M
        ((frobeniusEquiv (IntegralRing p P) p).symm^[n] (rootElement p P)) * x ∈ M.pair.plus := by
      refine HuberPair.mem_plus_of_isTopologicallyNilpotent
        (HuberPair.isTopologicallyNilpotent_mul ?_ hx)
      refine HuberPair.isTopologicallyNilpotent_of_pow (pow_pos hp.out.pos n) ?_
      rw [← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow]
      exact isTopologicallyNilpotent_integralMap_rootElement M
    obtain ⟨b, hb, -⟩ := (M.plus _).mp h1
    have h2 : rootElement p P ^ N * b =
        (frobeniusEquiv (IntegralRing p P) p).symm^[n] (rootElement p P) * a := by
      apply integralMap_injective M
      change TiltModel.integralMap p P M b = _ at hb
      rw [map_mul, map_mul, map_pow, hb, ← ha]
      ring
    have h3 := congrArg (sharp p P) h2
    rw [sharp_mul, sharp_mul, ← hN] at h3
    change sharp p P _ * (((u ^ N)⁻¹ : P.ringˣ) * sharp p P a) ∈ _
    rw [mul_left_comm, ← h3, Units.inv_mul_cancel_left]
    exact sharp_mem b
  obtain ⟨c, rfl⟩ := hdvd
  refine ⟨c, ((isUnit_integralMap_rootElement M).pow N).mul_left_cancel ?_⟩
  rw [ha, map_mul, map_pow]

/-- The isomorphism of the integral tilt with the power-bounded elements of the tilt. -/
def integralEquiv : IntegralRing p P ≃+* M.pair.powerbounded :=
  RingEquiv.ofBijective ((TiltModel.integralMap p P M).codRestrict M.pair.powerbounded
    (integralMap_mem_powerbounded M))
    ⟨fun _ _ h ↦ integralMap_injective M (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨a, ha⟩ := exists_integralMap_eq_of_mem_powerbounded M x.2
      exact ⟨a, Subtype.ext ha⟩⟩

@[simp] private theorem coe_integralEquiv (a : IntegralRing p P) :
    (integralEquiv M a : M.pair.ring) = TiltModel.integralMap p P M a := rfl

/-- If the sharp of `a` is topologically nilpotent, so is the image of `a` in the tilt. -/
theorem isTopologicallyNilpotent_integralMap {a : IntegralRing p P}
    (ha : IsTopologicallyNilpotent (sharp p P a)) :
    IsTopologicallyNilpotent (TiltModel.integralMap p P M a) := by
  obtain ⟨u, hu⟩ := D.root_zero_unit
  obtain ⟨N, hN⟩ := HuberPair.exists_pow_mul_mem_powerbounded ha ((u⁻¹ : P.ringˣ) : P.ring)
  have hdvd : rootElement p P ∣ a ^ (N + 1) := by
    rw [dvd_iff_untilt_dvd isUnit_sharp_rootElement,
      dvd_untilt_iff_of_isUnit u (by rw [sharp_root, hu])]
    change _ * sharp p P (a ^ (N + 1)) ∈ _
    rw [sharp_pow, pow_succ, ← mul_assoc, mul_comm _ (sharp p P a ^ N)]
    exact mul_mem hN (sharp_mem a)
  obtain ⟨b, hb⟩ := hdvd
  refine HuberPair.isTopologicallyNilpotent_of_pow N.succ_pos ?_
  rw [← map_pow, hb, map_mul]
  exact HuberPair.isTopologicallyNilpotent_mul
    (isTopologicallyNilpotent_integralMap_rootElement M) (integralMap_mem_powerbounded M b)

include M in
/-- Under these hypotheses, the integral tilt of `P` is `ϖ`-adically complete. -/
theorem isAdicComplete_integralRing {ϖ : IntegralRing p P} (h1 : IsUnit (sharp p P ϖ))
    (h2 : IsTopologicallyNilpotent (sharp p P ϖ)) :
    IsAdicComplete (Ideal.span {ϖ}) (IntegralRing p P) := by
  have h := HuberPair.isAdicComplete_powerbounded (C := M.pair.toHuberPair) (integralEquiv M ϖ)
    (isUnit_integralMap M h1) (isTopologicallyNilpotent_integralMap M h2)
  refine (IsAdicComplete.congr_ringEquiv (Ideal.span {ϖ}) (integralEquiv M)).mp ?_
  rwa [Ideal.map_span, Set.image_singleton]

end Tilt

section Theta

open WittVector MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal

/-- A uniformizer gives an element `p + [ϖ] ^ 2 z` of the kernel of Fontaine's map. -/
theorem exists_fontaineTheta_eq_zero {ϖ : IntegralRing p P} (hϖ : IsUniformizer P ϖ) :
    ∃ ξ z : WittVector p (IntegralRing p P),
      ξ = p + teichmuller p ϖ ^ 2 * z ∧ fontaineTheta P.powerbounded p ξ = 0 := by
  obtain ⟨c, hc⟩ := hϖ.sq_dvd
  obtain ⟨z, hz⟩ := surjective_fontaineTheta P.frobenius_surjective (-c)
  refine ⟨_, z, rfl, ?_⟩
  rw [map_add, map_mul, map_pow, hz, map_natCast, fontaineTheta_teichmuller, hc]
  ring

/-- Under these hypotheses, an element `p + [ϖ] z` of the kernel of Fontaine's map generates it. -/
theorem dvd_of_fontaineTheta_eq_zero (M : TiltModel p P) {ϖ : IntegralRing p P}
    (h1 : IsUnit (sharp p P ϖ)) (h2 : IsTopologicallyNilpotent (sharp p P ϖ))
    {ξ z : WittVector p (IntegralRing p P)} (hξ : ξ = p + teichmuller p ϖ * z)
    (hz : fontaineTheta P.powerbounded p ξ = 0)
    {x : WittVector p (IntegralRing p P)} (hx : fontaineTheta P.powerbounded p x = 0) :
    ξ ∣ x := by
  have hreg : ϖ ∈ nonZeroDivisors (IntegralRing p P) := by
    rw [mem_nonZeroDivisors_iff_left]
    exact fun b hb ↦ eq_zero_of_mul_eq_zero h1 hb
  have := isAdicComplete_integralRing M h1 h2
  have hcomplete := isAdicComplete_quotient hreg hξ
  rw [← Untilt.mk_eq_zero_iff]
  have hp : (p : P.powerbounded) = PreTilt.untilt ϖ * -fontaineTheta P.powerbounded p z := by
    have h := hz
    rw [hξ, map_add, map_mul, map_natCast, fontaineTheta_teichmuller] at h
    linear_combination h
  have key : ∀ (n : ℕ) (x : WittVector p (IntegralRing p P)),
      fontaineTheta P.powerbounded p x = 0 →
      ∃ y, fontaineTheta P.powerbounded p y = 0 ∧ Untilt.mk ξ x =
        Untilt.mk ξ (teichmuller p ϖ) ^ n * Untilt.mk ξ y := by
    intro n
    induction n with
    | zero => exact fun x hx ↦ ⟨x, hx, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := ih x hx
      have h0 : ϖ ∣ y.coeff 0 := by
        rw [dvd_iff_untilt_dvd h1]
        obtain ⟨y', hy'⟩ := exists_eq_teichmuller_add y
        have h3 := hy
        rw [hy', map_add, map_mul, map_natCast, fontaineTheta_teichmuller] at h3
        refine ⟨fontaineTheta P.powerbounded p z * fontaineTheta P.powerbounded p y', ?_⟩
        rw [hp] at h3
        linear_combination h3
      obtain ⟨b, hb⟩ := (mk_teichmuller_dvd_mk_iff hξ y).mpr h0
      obtain ⟨w, rfl⟩ := Untilt.mk_surjective _ b
      refine ⟨w, ?_, by rw [hxy, hb, pow_succ, mul_assoc]⟩
      rw [← map_mul, Untilt.mk_eq_mk_iff] at hb
      obtain ⟨v, hv⟩ := hb
      have h3 := congrArg (fontaineTheta P.powerbounded p) hv
      rw [map_sub, hy, map_mul, map_mul, hz, zero_mul, fontaineTheta_teichmuller, zero_sub,
        neg_eq_zero] at h3
      apply Subtype.ext
      exact h1.mul_right_eq_zero.mp (congrArg (Subtype.val : P.powerbounded → P.ring) h3)
  refine IsHausdorff.haus (I := Ideal.span {Untilt.mk ξ (teichmuller p ϖ)}) inferInstance _
    fun n ↦ ?_
  obtain ⟨y, -, hy⟩ := key n x hx
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, hy]
  exact dvd_mul_right _ _

end Theta

end MathlibExt.AlgebraicGeometry.PerfectoidIntegralTilt.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IntegralTiltModels
public import MathlibExt.RingTheory.CompleteHuberPairBoundedness
public import MathlibExt.RingTheory.Perfectoid.FontaineThetaKernel

/-!
# The integral tilt of a perfectoid pair

Let `P` be a perfectoid pair with ring `A`, powerbounded subring `A°` and a compatible system of
`p`-power roots of a pseudouniformizer, and let `A°♭` be the inverse limit of `A°/p` along Frobenius
(`IntegralRing p P`), with the multiplicative map `♯ : A°♭ → A°`. We prove:

* if `b♯` is a unit of `A` and `b♯` divides `a♯` in `A°`, then `b` divides `a` in `A°♭`
  (`dvd_of_untilt_dvd`);
* the coefficient topology of `A°♭` is the `ϖ`-adic one, and a subset of its localization `A♭` at
  the compatible system of roots `ϖ` is open if and only if it contains with each of its points a
  translate of some `ϖᵐA°♭` (`isOpen_tateTopology_iff`);
* for a tilt model, `A°♭` is the powerbounded subring of the tilt (`TiltModel.integralEquiv`); hence
  it is `π`-adically complete whenever `π♯` is a pseudouniformizer
  (`TiltModel.isAdicComplete_integralRing`).

Reference: P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, Lemma 3.10, p. 16.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.IntegralTiltModels

open Filter Ideal TopologicalSpace
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.HuberPair
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime] {P : PerfectoidPair p} [D : IntegralInput p P]

/-! ### Divisibility in the integral tilt -/

/-- For a perfectoid pair `P`, the map `♯` from the integral tilt to the ring of `P` is
multiplicative. This is `map_mul` for the monoid homomorphism `PreTilt.untilt`, read in the ring of
`P`. -/
theorem sharp_mul (a b : IntegralRing p P) : sharp p P (a * b) = sharp p P a * sharp p P b :=
  congrArg Subtype.val (map_mul PreTilt.untilt a b)

/-- For a perfectoid pair `P`, the map `♯` from the integral tilt to the ring of `P` commutes with
powers. This is `map_pow` for the monoid homomorphism `PreTilt.untilt`, read in the ring of `P`. -/
theorem sharp_pow (a : IntegralRing p P) (n : ℕ) : sharp p P (a ^ n) = sharp p P a ^ n :=
  congrArg Subtype.val (map_pow PreTilt.untilt a n)

/-- For every element `a` of the integral tilt of a perfectoid pair, `a♯` is powerbounded: by
definition it is the element `PreTilt.untilt a` of the powerbounded subring. -/
theorem sharp_mem_powerbounded (a : IntegralRing p P) : sharp p P a ∈ P.powerbounded :=
  (PreTilt.untilt a : P.powerbounded).2

private theorem isUnit_untiltRoot {b : IntegralRing p P} (hb : IsUnit (sharp p P b)) (n : ℕ) :
    IsUnit ((b.untiltRoot n : P.powerbounded) : P.ring) :=
  (isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp (by
    rwa [← Subring.coe_pow, PreTilt.untiltRoot, PreTilt.untilt_iterate_frobeniusEquiv_symm_pow])

/-- Let `a` and `b` be elements of the integral tilt of a perfectoid pair with ring `A`. If `b♯` is
a unit of `A` and `b♯` divides `a♯` in the powerbounded subring of `A`, then `b` divides `a` in the
integral tilt. -/
theorem dvd_of_untilt_dvd {a b : IntegralRing p P} (hb : IsUnit (sharp p P b))
    (h : (PreTilt.untilt b : P.powerbounded) ∣ PreTilt.untilt a) : b ∣ a := by
  obtain ⟨c, hc⟩ := h
  have hbn := isUnit_untiltRoot hb
  have hex : ∀ n, ∃ e : P.ring, ((a.untiltRoot n : P.powerbounded) : P.ring) =
      ((b.untiltRoot n : P.powerbounded) : P.ring) * e := fun n =>
    ⟨↑(hbn n).unit⁻¹ * ((a.untiltRoot n : P.powerbounded) : P.ring), by
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  choose e he using hex
  have hep : ∀ n, e (n + 1) ^ p = e n := fun n => by
    apply (hbn n).mul_left_cancel
    rw [← he, ← PreTilt.untiltRoot_succ_pow a n, ← PreTilt.untiltRoot_succ_pow b n,
      Subring.coe_pow, Subring.coe_pow, ← mul_pow, ← he]
  have he0 : ∀ n, e n ^ p ^ n = c := fun n => by
    apply hb.mul_left_cancel
    change ((PreTilt.untilt b : P.powerbounded) : P.ring) * _ =
      (PreTilt.untilt b * c : P.powerbounded)
    rw [← hc, ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow a n,
      ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow b n, Subring.coe_pow, Subring.coe_pow,
      ← mul_pow]
    exact congrArg (· ^ p ^ n) (he n).symm
  have hem : ∀ n, e n ∈ P.powerbounded := fun n =>
    mem_powerbounded_of_pow_mem (pow_ne_zero n hp.out.ne_zero) (by rw [he0]; exact c.2)
  refine ⟨⟨fun n => Ideal.Quotient.mk _ ⟨e n, hem n⟩, fun n => ?_⟩, ?_⟩
  · rw [← map_pow]
    exact congrArg _ (Subtype.ext (hep n))
  · refine Perfection.ext fun n => ?_
    change PreTilt.coeff n a = PreTilt.coeff n b * Ideal.Quotient.mk _ ⟨e n, hem n⟩
    rw [← PreTilt.mk_untiltRoot, ← PreTilt.mk_untiltRoot, ← map_mul]
    exact congrArg _ (Subtype.ext (he n))

/-- Let `b` be an element of the integral tilt of a perfectoid pair with ring `A` such that `b♯` is
a unit of `A`. Then `b` is a non-zero-divisor of the integral tilt. -/
theorem eq_zero_of_mul_eq_zero {b : IntegralRing p P} (hb : IsUnit (sharp p P b))
    (a : IntegralRing p P) (h : b * a = 0) : a = 0 := by
  refine Perfection.ext fun n => ?_
  change PreTilt.coeff n a = 0
  have h0 : ((b.untiltRoot n : P.powerbounded) : P.ring) * (a.untiltRoot n : P.powerbounded) =
      0 := by
    rw [← Subring.coe_mul, PreTilt.untiltRoot, PreTilt.untiltRoot, ← map_mul, ← iterate_map_mul,
      h, iterate_map_zero]
    exact sharp_zero p P
  have h1 : a.untiltRoot n = 0 := Subtype.ext ((isUnit_untiltRoot hb n).mul_left_cancel
    (by rw [h0]; exact (mul_zero _).symm))
  rw [← PreTilt.mk_untiltRoot, h1, map_zero]

/-! ### The compatible system of roots -/

private theorem roots_add_pow (n k : ℕ) : D.roots (n + k) ^ p ^ k = D.roots n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, D.compatible, ih]

/-- The components of the element `rootElement p P` of the integral tilt, which is given by the
chosen compatible system of `p`-power roots of a pseudouniformizer, are the members of this system.
-/
theorem untiltRoot_rootElement (n : ℕ) : (rootElement p P).untiltRoot n = D.roots n := by
  refine Perfection.teichmuller_spec (p := p) (I := Ideal.span {(p : P.powerbounded)})
    fun k => ⟨D.roots (n + k), ?_, by rw [roots_add_pow]; rfl⟩
  change _ = PreTilt.coeff k _
  rw [PreTilt.coeff_iterate_frobeniusEquiv_symm, add_comm k n]
  rfl

/-- The members of the chosen compatible system of `p`-power roots of a pseudouniformizer of a
perfectoid pair are pseudouniformizers. -/
theorem isPseudouniformizer_roots (n : ℕ) :
    IsPseudouniformizer ((D.roots n : P.powerbounded) : P.ring) := by
  have h : ((D.roots n : P.powerbounded) : P.ring) ^ p ^ n = (D.roots 0 : P.powerbounded) := by
    rw [← Subring.coe_pow, ← roots_add_pow (P := P) 0 n, zero_add]
  exact IsPseudouniformizer.of_pow (pow_ne_zero n hp.out.ne_zero)
    (by rw [h]; exact ⟨D.root_zero_unit, D.root_zero_nilpotent⟩)

/-- Let `ϖ = rootElement p P` be the element of the integral tilt of a perfectoid pair given by the
chosen compatible system of `p`-power roots of a pseudouniformizer. Then `ϖ♯` is a
pseudouniformizer. -/
theorem isPseudouniformizer_sharp_rootElement :
    IsPseudouniformizer (sharp p P (rootElement p P)) := by
  rw [sharp_root]
  exact isPseudouniformizer_roots 0

/-- Some member of the chosen compatible system of `p`-power roots of a pseudouniformizer of a
perfectoid pair divides `p` in the powerbounded subring. -/
theorem exists_natCast_eq_roots_mul :
    ∃ (j : ℕ) (c : P.powerbounded), (p : P.powerbounded) = D.roots j * c := by
  obtain ⟨d, hd⟩ := P.pseudoUniformizer_divides
  obtain ⟨u, hu⟩ := (isPseudouniformizer_roots (P := P) 0).isUnit
  -- a power of the pseudouniformizer is divisible by `roots 0`
  have hU : (fun x => (↑u⁻¹ : P.ring) * x) ⁻¹' P.powerbounded ∈ 𝓝 (0 : P.ring) :=
    (continuous_const_mul _).continuousAt.preimage_mem_nhds
      (P.toHuberPair.isOpen_powerbounded.mem_nhds (by rw [mul_zero]; exact zero_mem _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (P.pseudoUniformizer_nilpotent.eventually_mem hU)
  obtain ⟨w, hw⟩ := (isPseudouniformizer_roots (P := P) N).isUnit
  have hwu : w ^ p ^ N = u := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hw, hu, ← Subring.coe_pow, ← roots_add_pow (P := P) 0 N,
      zero_add])
  have hy : (↑w⁻¹ : P.ring) * P.pseudoUniformizer ∈ P.powerbounded := by
    refine mem_powerbounded_of_pow_mem (pow_ne_zero N hp.out.ne_zero) ?_
    have h := hN (p ^ N) (Nat.lt_pow_self hp.out.one_lt).le
    rwa [Set.mem_preimage, ← hwu, ← inv_pow, Units.val_pow_eq_pow_val, ← mul_pow] at h
  refine ⟨N, ⟨_, hy⟩ * ⟨P.pseudoUniformizer, P.pseudoUniformizer_bound⟩ ^ (p - 1) * d, ?_⟩
  have h : (⟨P.pseudoUniformizer, P.pseudoUniformizer_bound⟩ : P.powerbounded) =
      D.roots N * ⟨_, hy⟩ := Subtype.ext (by
    rw [Subring.coe_mul, ← hw, Units.mul_inv_cancel_left])
  rw [hd, ← mul_pow_sub_one hp.out.ne_zero]
  linear_combination
    (⟨P.pseudoUniformizer, P.pseudoUniformizer_bound⟩ : P.powerbounded) ^ (p - 1) * d * h

/-! ### The topologies -/

/-- The coefficient topology of the integral tilt is the `ϖ`-adic topology. -/
private theorem isOpen_integralTopology_iff {U : Set (IntegralRing p P)} :
    IsOpen[integralTopology p P] U ↔
      ∀ x ∈ U, ∃ m : ℕ, ∀ y, x + rootElement p P ^ m * y ∈ U := by
  have h0 := isPseudouniformizer_roots (P := P) 0
  constructor
  · intro hU x hx
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨I, u, hu, hut⟩ := isOpen_pi_iff.mp ht _ hx
    have hev : ∀ᶠ m in atTop, ∀ i ∈ I, ∀ y,
        PreTilt.coeff i (x + rootElement p P ^ m * y) ∈ u i := by
      rw [Filter.eventually_all_finset]
      intro i hi
      -- the preimage in the powerbounded subring of the open set `u i`
      obtain ⟨W, hW, hWu⟩ := isOpen_induced_iff.mp ((hu i hi).1.preimage
        (continuous_quotient_mk'
          (s := Submodule.quotientRel (Ideal.span {(p : P.powerbounded)}))))
      have hxW : ((x.untiltRoot i : P.powerbounded) : P.ring) ∈ W := by
        change x.untiltRoot i ∈ Subtype.val ⁻¹' W
        rw [hWu]
        change Ideal.Quotient.mk _ (x.untiltRoot i) ∈ u i
        rw [PreTilt.mk_untiltRoot]
        exact (hu i hi).2
      obtain ⟨m₀, hm₀⟩ := (P.toHuberPair.isOpen_iff h0).mp hW _ hxW
      filter_upwards [eventually_ge_atTop (p ^ i * m₀)] with m hm y
      have hz := hm₀ _ (((D.roots i) ^ (m - p ^ i * m₀) * y.untiltRoot i : P.powerbounded)).2
      have hroot : (D.roots i) ^ m = D.roots 0 ^ m₀ * (D.roots i) ^ (m - p ^ i * m₀) := by
        rw [← roots_add_pow (P := P) 0 i, zero_add, ← pow_mul, ← pow_add,
          Nat.add_sub_cancel' hm]
      have hcoeff : PreTilt.coeff i (x + rootElement p P ^ m * y) = Ideal.Quotient.mk _
          (x.untiltRoot i + D.roots 0 ^ m₀ *
            ((D.roots i) ^ (m - p ^ i * m₀) * y.untiltRoot i)) := by
        rw [map_add, map_mul, map_pow, ← PreTilt.mk_untiltRoot x, ← PreTilt.mk_untiltRoot y,
          ← PreTilt.mk_untiltRoot (rootElement p P), untiltRoot_rootElement, ← map_pow, hroot,
          ← map_mul, ← map_add, mul_assoc]
      have hz' : (x.untiltRoot i + D.roots 0 ^ m₀ *
          ((D.roots i) ^ (m - p ^ i * m₀) * y.untiltRoot i) : P.powerbounded) ∈
            Subtype.val ⁻¹' W := hz
      rw [hWu] at hz'
      rw [hcoeff]
      exact hz'
    obtain ⟨m, hm⟩ := hev.exists
    exact ⟨m, fun y => hut fun i hi => hm i hi y⟩
  · intro h
    let := integralTopology p P
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨m, hm⟩ := h x hx
    obtain ⟨j, c, hj⟩ := exists_natCast_eq_roots_mul (P := P)
    -- the elements whose component in degree `j + m` agrees with that of `x` modulo `roots j`
    obtain ⟨w, hw⟩ := (isPseudouniformizer_roots (P := P) j).isUnit
    let W : Set P.powerbounded := {a | (↑w⁻¹ : P.ring) * ((a : P.ring) -
      (x.untiltRoot (j + m) : P.powerbounded)) ∈ P.powerbounded}
    have hW : IsOpen W := P.toHuberPair.isOpen_powerbounded.preimage (by fun_prop)
    have hW' : IsOpen (Ideal.Quotient.mk (Ideal.span {(p : P.powerbounded)}) '' W) :=
      QuotientRing.isOpenMap_coe _ _ hW
    refine ⟨PreTilt.coeff (j + m) ⁻¹' (Ideal.Quotient.mk _ '' W), fun y hy => ?_, ?_, ?_⟩
    · obtain ⟨a, ha, hay⟩ := hy
      have hdvd : rootElement p P ^ m ∣ y - x := by
        refine dvd_of_untilt_dvd ?_ ?_
        · rw [sharp_pow]
          exact isPseudouniformizer_sharp_rootElement.isUnit.pow m
        · -- the component of `y - x` in degree `j + m` is divisible by `roots j`
          have h1 : ∃ b : P.powerbounded, a - x.untiltRoot (j + m) = D.roots j * b :=
            ⟨⟨_, ha⟩, Subtype.ext (by
              rw [Subring.coe_mul, ← hw, Units.mul_inv_cancel_left]
              rfl)⟩
          obtain ⟨b, hb⟩ := h1
          have h2 : (y - x).untiltRoot (j + m) - D.roots j * b ∈
              Ideal.span {(p : P.powerbounded)} := by
            rw [← Ideal.Quotient.eq, PreTilt.mk_untiltRoot, map_sub, ← hay, ← hb, map_sub,
              PreTilt.mk_untiltRoot]
          obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp h2
          have h3 : (y - x).untiltRoot (j + m) = D.roots j * (b + c * e) := by
            linear_combination he + e * hj
          have h4 : (PreTilt.untilt (rootElement p P) : P.powerbounded) = D.roots 0 :=
            untiltRoot_rootElement 0
          have h5 : D.roots j ^ p ^ j = D.roots 0 := by
            simpa using roots_add_pow (P := P) 0 j
          rw [map_pow, h4, ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow (y - x) (j + m),
            ← PreTilt.untiltRoot, h3, mul_pow, pow_add, pow_mul, h5]
          exact (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le).mul_right _
      obtain ⟨z, hz⟩ := hdvd
      have := hm z
      rwa [← hz, add_sub_cancel] at this
    · exact isOpen_induced_iff.mpr ⟨(fun f => f (j + m)) ⁻¹' (Ideal.Quotient.mk _ '' W),
        hW'.preimage (continuous_apply (j + m)), rfl⟩
    · refine ⟨x.untiltRoot (j + m), ?_, PreTilt.mk_untiltRoot _ _⟩
      change _ * _ ∈ P.powerbounded
      rw [sub_self, mul_zero]
      exact zero_mem _

/-- Let `ϖ = rootElement p P` be the element of the integral tilt of a perfectoid pair given by the
chosen compatible system of roots. A subset `V` of the localization of the integral tilt at `ϖ` is
open for the topology `tateTopology` if and only if for each `z ∈ V` there is an `m` such that
`z + ϖᵐ y` lies in `V` for all `y` in the integral tilt. -/
theorem isOpen_tateTopology_iff {V : Set (TateRing p P)} :
    IsOpen[tateTopology p P] V ↔ ∀ z ∈ V, ∃ m : ℕ, ∀ y : IntegralRing p P,
      z + algebraMap (IntegralRing p P) (TateRing p P) (rootElement p P ^ m * y) ∈ V := by
  let φ := algebraMap (IntegralRing p P) (TateRing p P)
  let ϖ := rootElement p P
  have hinv : φ ϖ * IsLocalization.Away.invSelf ϖ = 1 := IsLocalization.Away.mul_invSelf ϖ
  have hopen : IsOpen[tateTopology p P] V ↔ ∀ n x, φ x * IsLocalization.Away.invSelf ϖ ^ n ∈ V →
      ∃ m : ℕ, ∀ y, φ (x + ϖ ^ m * y) * IsLocalization.Away.invSelf ϖ ^ n ∈ V := by
    let := integralTopology p P
    rw [tateTopology, isOpen_coinduced, isOpen_sigma_iff]
    exact forall_congr' fun n => isOpen_integralTopology_iff
  rw [hopen]
  constructor
  · intro h z hz
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj ϖ z
    have hz' : z = φ x * IsLocalization.Away.invSelf ϖ ^ n := by
      rw [← hx, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
    rw [hz'] at hz
    obtain ⟨m, hm⟩ := h n x hz
    refine ⟨m, fun y => ?_⟩
    have := hm (ϖ ^ n * y)
    convert this using 1
    rw [hz', map_add, map_mul, map_mul, map_mul, map_pow, map_pow]
    linear_combination (-(φ ϖ) ^ m * φ y) * (congrArg (· ^ n) hinv)
  · intro h n x hx
    obtain ⟨m, hm⟩ := h _ hx
    refine ⟨m + n, fun y => ?_⟩
    have := hm y
    convert this using 1
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    linear_combination ((φ ϖ) ^ m * φ y) * (congrArg (· ^ n) hinv)

/-! ### The tilt model -/

/-- If the sharps of `π` and `ϖ` are pseudouniformizers, then `π` divides a power of `ϖ`. -/
private theorem exists_dvd_pow {π ϖ : IntegralRing p P} (hπ : IsPseudouniformizer (sharp p P π))
    (hϖ : IsPseudouniformizer (sharp p P ϖ)) : ∃ n, π ∣ ϖ ^ n := by
  obtain ⟨u, hu⟩ := hπ.isUnit
  have hU : (fun x => (↑u⁻¹ : P.ring) * x) ⁻¹' P.powerbounded ∈ 𝓝 (0 : P.ring) :=
    (continuous_const_mul _).continuousAt.preimage_mem_nhds
      (P.toHuberPair.isOpen_powerbounded.mem_nhds (by rw [mul_zero]; exact zero_mem _))
  obtain ⟨n, hn⟩ := (hϖ.isTopologicallyNilpotent.eventually_mem hU).exists
  refine ⟨n, dvd_of_untilt_dvd hπ.isUnit ⟨⟨_, hn⟩, Subtype.ext ?_⟩⟩
  rw [Subring.coe_mul]
  change sharp p P (ϖ ^ n) = sharp p P π * (↑u⁻¹ * sharp p P ϖ ^ n)
  rw [← hu, Units.mul_inv_cancel_left, sharp_pow]

namespace TiltModel

variable (M : TiltModel p P)

/-- The map from the integral tilt of a perfectoid pair to the ring of a tilt model is injective. -/
theorem integralMap_injective : Function.Injective (TiltModel.integralMap p P M) := by
  refine M.ringEquiv.injective.comp
    (IsLocalization.injective (M := Submonoid.powers (rootElement p P)) (TateRing p P) ?_)
  refine Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_right.mpr fun a ha => ?_)
  exact eq_zero_of_mul_eq_zero isPseudouniformizer_sharp_rootElement.isUnit a
    (by rw [mul_comm, ha])

/-- The element of the integral tilt of a perfectoid pair given by the chosen compatible system of
roots is a unit of the ring of every tilt model. -/
theorem isUnit_integralMap_rootElement :
    IsUnit (TiltModel.integralMap p P M (rootElement p P)) :=
  (IsLocalization.Away.algebraMap_isUnit (S := TateRing p P) (rootElement p P)).map
    M.ringEquiv.toRingHom

/-- Let `ϖ = rootElement p P` be the element of the integral tilt of a perfectoid pair given by the
chosen compatible system of roots. For every element `x` of the ring of a tilt model there is an `n`
such that `ϖⁿ x` lies in the image of the integral tilt. -/
theorem exists_integralMap_pow_mul_eq (x : M.pair.ring) : ∃ (n : ℕ) (a : IntegralRing p P),
    TiltModel.integralMap p P M (rootElement p P) ^ n * x = TiltModel.integralMap p P M a := by
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (rootElement p P) (M.ringEquiv.symm x)
  refine ⟨n, a, ?_⟩
  have := congrArg M.ringEquiv h
  rw [map_mul, M.ringEquiv.apply_symm_apply, map_pow, mul_comm] at this
  exact this

/-- Let `ϖ = rootElement p P` be the element of the integral tilt of a perfectoid pair given by the
chosen compatible system of roots. A subset `V` of the ring of a tilt model is open if and only if
for each `z ∈ V` there is an `m` such that `z + ϖᵐ y` lies in `V` for all `y` in the integral tilt.
-/
theorem isOpen_iff {V : Set M.pair.ring} : IsOpen V ↔ ∀ z ∈ V, ∃ m : ℕ, ∀ y : IntegralRing p P,
    z + TiltModel.integralMap p P M (rootElement p P ^ m * y) ∈ V := by
  have h : IsOpen V ↔ IsOpen[tateTopology p P] (M.ringEquiv ⁻¹' V) := by
    refine ⟨fun hV => ?_, fun hV => ?_⟩
    · let := tateTopology p P
      exact hV.preimage M.continuous
    · let := tateTopology p P
      have := hV.preimage M.continuous_inverse
      convert this using 1
      ext x
      simp
  rw [h, isOpen_tateTopology_iff]
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨m, hm⟩ := h (M.ringEquiv.symm z) (by simpa using hz)
    refine ⟨m, fun y => ?_⟩
    have := hm y
    rwa [Set.mem_preimage, map_add, M.ringEquiv.apply_symm_apply] at this
  · obtain ⟨m, hm⟩ := h (M.ringEquiv z) hz
    refine ⟨m, fun y => ?_⟩
    rw [Set.mem_preimage, map_add]
    exact hm y

private theorem isPseudouniformizer_integralMap_rootElement :
    IsPseudouniformizer (P := M.pair.toHuberPair)
      (TiltModel.integralMap p P M (rootElement p P)) := by
  refine ⟨M.isUnit_integralMap_rootElement, ?_⟩
  rw [IsTopologicallyNilpotent, tendsto_nhds]
  intro U hU h0
  obtain ⟨m, hm⟩ := M.isOpen_iff.mp hU 0 h0
  filter_upwards [eventually_ge_atTop m] with n hn
  have := hm (rootElement p P ^ (n - m))
  rwa [← pow_add, Nat.add_sub_cancel' hn, zero_add, map_pow] at this

/-- The elements of the integral tilt of a perfectoid pair are powerbounded in the ring of every
tilt model. -/
theorem integralMap_mem_powerbounded (a : IntegralRing p P) :
    TiltModel.integralMap p P M a ∈ M.pair.powerbounded := by
  rw [M.pair.powerbounded_mem]
  intro U hU
  obtain ⟨U', hU'U, hU', h0⟩ := mem_nhds_iff.mp hU
  obtain ⟨m, hm⟩ := M.isOpen_iff.mp hU' 0 h0
  refine ⟨Set.range fun y => TiltModel.integralMap p P M (rootElement p P ^ m * y), ?_, ?_⟩
  · refine IsOpen.mem_nhds (M.isOpen_iff.mpr ?_) ⟨0, by simp⟩
    rintro _ ⟨y, rfl⟩
    exact ⟨m, fun y' => ⟨y + y', by simp only [mul_add, map_add]⟩⟩
  · rintro _ ⟨y, rfl⟩ _ ⟨k, rfl⟩
    have := hm (y * a ^ k)
    rw [zero_add, ← mul_assoc, map_mul, map_pow] at this
    exact hU'U this

/-- An element of the ring of a tilt model of a perfectoid pair is powerbounded if and only if it
lies in the image of the integral tilt. -/
theorem mem_powerbounded_iff {x : M.pair.ring} :
    x ∈ M.pair.powerbounded ↔ ∃ a, TiltModel.integralMap p P M a = x := by
  refine ⟨fun hx => ?_, ?_⟩
  · have hB : Set.range (TiltModel.integralMap p P M) ∈ 𝓝 (0 : M.pair.ring) := by
      refine IsOpen.mem_nhds (M.isOpen_iff.mpr ?_) ⟨0, by simp⟩
      rintro _ ⟨y, rfl⟩
      exact ⟨0, fun y' => ⟨y + rootElement p P ^ 0 * y', by rw [map_add]⟩⟩
    obtain ⟨k, hk⟩ := (eventually_forall_pow_mul_mem
      M.isPseudouniformizer_integralMap_rootElement.isTopologicallyNilpotent hB).exists
    obtain ⟨n, a, ha⟩ := M.exists_integralMap_pow_mul_eq x
    choose b hb using fun m : ℕ => hk (x ^ m) (pow_mem hx m)
    -- `ϖᵏ aᵐ = ϖⁿᵐ bₘ`
    have hab : ∀ m, rootElement p P ^ k * a ^ m = rootElement p P ^ (n * m) * b m := fun m => by
      apply M.integralMap_injective
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← ha, hb]
      ring
    have hu := isPseudouniformizer_sharp_rootElement (P := P)
    obtain ⟨u, hu'⟩ := hu.isUnit
    have hy : (↑(u ^ n)⁻¹ : P.ring) * sharp p P a ∈ P.powerbounded := by
      refine mem_powerbounded_of_forall_mul_pow_mem (hu.isUnit.pow k) fun m => ?_
      have h := congrArg (sharp p P) (hab m)
      rw [sharp_mul, sharp_mul, sharp_pow, sharp_pow, sharp_pow, ← hu'] at h
      have h' : sharp p P (rootElement p P) ^ k * (↑(u ^ n)⁻¹ * sharp p P a) ^ m =
          sharp p P (b m) := by
        rw [mul_pow, ← hu']
        have h2 : (↑(u ^ n)⁻¹ : P.ring) ^ m * (u : P.ring) ^ (n * m) = 1 := by
          rw [pow_mul, ← mul_pow, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_pow]
        linear_combination (↑(u ^ n)⁻¹ : P.ring) ^ m * h + sharp p P (b m) * h2
      rw [h']
      exact sharp_mem_powerbounded _
    obtain ⟨a', rfl⟩ : rootElement p P ^ n ∣ a := by
      refine dvd_of_untilt_dvd (by rw [sharp_pow]; exact hu.isUnit.pow n) ⟨⟨_, hy⟩, Subtype.ext ?_⟩
      rw [Subring.coe_mul]
      change sharp p P a = sharp p P (rootElement p P ^ n) * (↑(u ^ n)⁻¹ * sharp p P a)
      rw [sharp_pow, ← hu', ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
    refine ⟨a', (M.isUnit_integralMap_rootElement.pow n).mul_left_cancel ?_⟩
    rw [ha, map_mul, map_pow]
  · rintro ⟨a, rfl⟩
    exact M.integralMap_mem_powerbounded a

/-- The isomorphism of the integral tilt of a perfectoid pair with the powerbounded subring of a
tilt model, given by the map from the integral tilt to the ring of the tilt model. -/
noncomputable def integralEquiv : IntegralRing p P ≃+* M.pair.powerbounded :=
  RingEquiv.ofBijective
    ((TiltModel.integralMap p P M).codRestrict _ M.integralMap_mem_powerbounded)
    ⟨fun _ _ h => M.integralMap_injective (congrArg Subtype.val h), fun x =>
      let ⟨a, ha⟩ := M.mem_powerbounded_iff.mp x.2
      ⟨a, Subtype.ext ha⟩⟩

/-- The isomorphism `TiltModel.integralEquiv` of the integral tilt with the powerbounded subring of
a tilt model has the values of the map `TiltModel.integralMap`. -/
@[simp]
theorem coe_integralEquiv (a : IntegralRing p P) :
    (M.integralEquiv a : M.pair.ring) = TiltModel.integralMap p P M a := rfl

/-- Let `π` be an element of the integral tilt of a perfectoid pair. If `π♯` is a pseudouniformizer,
then so is the image of `π` in the ring of every tilt model. -/
theorem isPseudouniformizer_integralMap {π : IntegralRing p P}
    (hπ : IsPseudouniformizer (sharp p P π)) :
    IsPseudouniformizer (P := M.pair.toHuberPair) (TiltModel.integralMap p P M π) := by
  have h0 := M.isPseudouniformizer_integralMap_rootElement
  constructor
  · obtain ⟨n, hn⟩ := exists_dvd_pow hπ isPseudouniformizer_sharp_rootElement
    refine isUnit_of_dvd_unit (map_dvd (TiltModel.integralMap p P M) hn) ?_
    rw [map_pow]
    exact h0.isUnit.pow n
  · obtain ⟨n, c, hc⟩ := exists_dvd_pow isPseudouniformizer_sharp_rootElement hπ
    refine isTopologicallyNilpotent_of_pow (P := M.pair.toHuberPair) (Nat.succ_ne_zero n) ?_
    rw [← map_pow, pow_succ, hc, mul_assoc, map_mul]
    exact isTopologicallyNilpotent_mul (P := M.pair.toHuberPair) h0.isTopologicallyNilpotent
      (M.integralMap_mem_powerbounded _)

/-- Let `π` be an element of the integral tilt of a perfectoid pair. If the image of `π` in the ring
of a tilt model is a pseudouniformizer, then so is `π♯`. -/
theorem isPseudouniformizer_sharp {π : IntegralRing p P}
    (hπ : IsPseudouniformizer (P := M.pair.toHuberPair) (TiltModel.integralMap p P M π)) :
    IsPseudouniformizer (sharp p P π) := by
  have h0 := isPseudouniformizer_sharp_rootElement (P := P)
  have h0' := M.isPseudouniformizer_integralMap_rootElement
  -- the pseudouniformizers `π` and `ϖ` of the tilt divide powers of each other
  have key : ∀ {a b : IntegralRing p P},
      IsPseudouniformizer (P := M.pair.toHuberPair) (TiltModel.integralMap p P M a) →
      IsPseudouniformizer (P := M.pair.toHuberPair) (TiltModel.integralMap p P M b) →
      ∃ n, a ∣ b ^ n := fun {a b} ha hb => by
    obtain ⟨u, hu⟩ := ha.isUnit
    have hU : (fun x => (↑u⁻¹ : M.pair.ring) * x) ⁻¹' M.pair.powerbounded ∈
        𝓝 (0 : M.pair.ring) :=
      (continuous_const_mul _).continuousAt.preimage_mem_nhds
        (M.pair.toHuberPair.isOpen_powerbounded.mem_nhds (by rw [mul_zero]; exact zero_mem _))
    obtain ⟨n, hn⟩ := (hb.isTopologicallyNilpotent.eventually_mem hU).exists
    obtain ⟨c, hc⟩ := M.mem_powerbounded_iff.mp hn
    refine ⟨n, c, M.integralMap_injective ?_⟩
    rw [map_mul, hc, ← hu, map_pow]
    exact (Units.mul_inv_cancel_left _ _).symm
  constructor
  · obtain ⟨n, c, hc⟩ := key hπ h0'
    refine isUnit_of_mul_isUnit_left (y := sharp p P c) ?_
    rw [← sharp_mul, ← hc, sharp_pow]
    exact h0.isUnit.pow n
  · obtain ⟨n, c, hc⟩ := key h0' hπ
    refine isTopologicallyNilpotent_of_pow (Nat.succ_ne_zero n) ?_
    rw [← sharp_pow, pow_succ, hc, mul_assoc, sharp_mul]
    exact isTopologicallyNilpotent_mul h0.isTopologicallyNilpotent (sharp_mem_powerbounded _)

include M in
/-- Let `π` be an element of the integral tilt of a perfectoid pair with a tilt model. If `π♯` is a
pseudouniformizer, then the integral tilt is `π`-adically complete. -/
theorem isAdicComplete_integralRing {π : IntegralRing p P}
    (hπ : IsPseudouniformizer (sharp p P π)) :
    IsAdicComplete (Ideal.span {π}) (IntegralRing p P) := by
  have h := isAdicComplete_powerbounded (P := M.pair.toHuberPair) (t := M.integralEquiv π)
    (M.isPseudouniformizer_integralMap hπ)
  have h2 : Ideal.span {M.integralEquiv π} = (Ideal.span {π}).map M.integralEquiv := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [h2] at h
  exact (IsAdicComplete.congr_ringEquiv _ _).mp h

end TiltModel

end MathlibExt.AlgebraicGeometry.IntegralTiltModels

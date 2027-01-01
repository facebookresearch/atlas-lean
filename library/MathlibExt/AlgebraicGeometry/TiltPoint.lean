/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.TiltingPointsApproximation
import MathlibExt.RingTheory.Valuation.PerfectResidue
import MathlibExt.RingTheory.WittVector.PrimitiveValuation

/-!
# The tilt of a point of an adic spectrum

Let `P` be a perfectoid pair with a tilt model. For a point `v` of the adic spectrum of `P` the
valuation `a ↦ v(a♯)` on the integral tilt extends to the tilt; this defines a map from the adic
spectrum of `P` to the one of its tilt (`TiltModel.tiltPoint`). We prove that the topology of the
adic spectrum of `P` is induced by this map (`TiltModel.isInducing_tiltPoint`) and that the map is
injective (`TiltModel.injective_tiltPoint`) and surjective (`TiltModel.surjective_tiltPoint`).

The first statement follows from the approximation lemma, and it implies the second one because the
adic spectrum is a T₀ space. For the surjectivity, let `w` be a point of the adic spectrum of the
tilt and let `V` be the valuation ring of its residue field. The ring `W(V)` has a quotient that is
a valuation ring in which the generator of the kernel of Fontaine's map vanishes; the plus ring of
`P` maps to this quotient, and its valuation gives the point of the adic spectrum of `P` over `w`.

Reference: P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, Theorem 3.12, p. 17.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.IntegralTiltModels

open Filter Ideal WittVector Topology
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.HuberPair
open AffineAdicSpectra

/-- The valuation spectrum of a ring is a T₀ space. -/
private instance instT0SpaceSpectrum {A : Type*} [CommRing A] : T0Space (Spectrum A) := by
  refine ⟨fun v w h => ?_⟩
  have hmem : ∀ a b, v ∈ basicOpen a b ↔ w ∈ basicOpen a b := fun a b =>
    h.mem_open_iff (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, b, rfl⟩)
  simp only [mem_basicOpen_iff] at hmem
  have h0 : ∀ b, v.valuation b = 0 ↔ w.valuation b = 0 := fun b => by
    simpa using not_congr (hmem b b)
  refine Spectrum.ext (ValuativeRel.ext (funext fun a => funext fun b => propext ?_))
  have hle : ∀ u : Spectrum A, u.relation.vle a b ↔ u.valuation a ≤ u.valuation b := fun u =>
    let := u.relation
    Valuation.vle_iff_le (ValuativeRel.valuation A)
  rw [hle, hle]
  by_cases hb : v.valuation b = 0
  · rw [hb, (h0 b).mp hb, le_zero_iff, le_zero_iff, h0]
  · have := hmem a b
    rwa [and_iff_left hb, and_iff_left (mt (h0 b).mpr hb)] at this

/-- Basic opens of the valuation spectrum are not changed by multiplying both elements by a unit. -/
private theorem mem_basicOpen_mul_iff {A : Type*} [CommRing A] {v : Spectrum A} {u : A}
    (hu : IsUnit u) (a b : A) : v ∈ basicOpen (u * a) (u * b) ↔ v ∈ basicOpen a b := by
  have h0 : v.valuation u ≠ 0 := (hu.map v.valuation).ne_zero
  rw [mem_basicOpen_iff, mem_basicOpen_iff, map_mul, map_mul,
    mul_le_mul_iff_right₀ (zero_lt_iff.mpr h0)]
  exact and_congr_right fun _ => (mul_ne_zero_iff_left h0)

variable {p : ℕ} [hp : Fact p.Prime] {P : PerfectoidPair p} [D : IntegralInput p P]

namespace TiltModel

variable (M : TiltModel p P)

/-! ### The map on points -/

/-- The extension of the valuation `a ↦ v(a♯)` to the tilt. -/
private noncomputable def tiltValuation (v : P.toHuberPair.Space) :
    letI := v.1.relation
    Valuation M.pair.ring (ValuativeRel.ValueGroupWithZero P.ring) :=
  letI := v.1.relation
  ((sharpValuation v).extendToLocalization (S := Submonoid.powers (rootElement p P)) (by
    rintro _ ⟨n, rfl⟩
    refine (IsUnit.map v.1.valuation ?_).ne_zero
    rw [sharp_pow]
    exact isPseudouniformizer_sharp_rootElement.isUnit.pow n) (TateRing p P)).comap
      M.ringEquiv.symm.toRingHom

private theorem tiltValuation_integralMap (v : P.toHuberPair.Space) (a : IntegralRing p P) :
    M.tiltValuation v (TiltModel.integralMap p P M a) = v.1.valuation (sharp p P a) := by
  let := v.1.relation
  rw [tiltValuation, Valuation.comap_apply]
  have h : M.ringEquiv.symm.toRingHom (TiltModel.integralMap p P M a) =
      algebraMap (IntegralRing p P) (TateRing p P) a := M.ringEquiv.symm_apply_apply _
  rw [h, Valuation.extendToLocalization_apply_map_apply]
  rfl

/-- Two elements of the tilt are brought into the integral tilt by a common power of `ϖ`. -/
private theorem exists_common_integralMap_pow_mul_eq (x y : M.pair.ring) :
    ∃ (n : ℕ) (a b : IntegralRing p P),
      TiltModel.integralMap p P M (rootElement p P) ^ n * x = TiltModel.integralMap p P M a ∧
      TiltModel.integralMap p P M (rootElement p P) ^ n * y = TiltModel.integralMap p P M b := by
  obtain ⟨m, a, ha⟩ := M.exists_integralMap_pow_mul_eq x
  obtain ⟨n, b, hb⟩ := M.exists_integralMap_pow_mul_eq y
  refine ⟨m + n, rootElement p P ^ n * a, rootElement p P ^ m * b, ?_, ?_⟩
  · rw [map_mul, map_pow, ← ha]
    ring
  · rw [map_mul, map_pow, ← hb]
    ring

private theorem tiltValuation_rootElement_ne_zero (v : P.toHuberPair.Space) (n : ℕ) :
    M.tiltValuation v (TiltModel.integralMap p P M (rootElement p P)) ^ n ≠ 0 := by
  refine pow_ne_zero n ?_
  rw [tiltValuation_integralMap]
  exact (isPseudouniformizer_sharp_rootElement.isUnit.map v.1.valuation).ne_zero

/-- The point of the adic spectrum of a tilt model of a perfectoid pair attached to a point `v` of
the adic spectrum of the pair. Its valuation takes the value `v(a♯)` at an element `a` of the
integral tilt (see `TiltModel.tiltPoint_vle_integralMap_iff`). -/
@[no_expose] noncomputable def tiltPoint (v : P.toHuberPair.Space) : M.pair.toHuberPair.Space :=
  ⟨⟨ValuativeRel.ofValuation (M.tiltValuation v)⟩, by
    constructor
    · intro b
      rw [M.isOpen_iff]
      intro z hz
      have hz' : M.tiltValuation v z < M.tiltValuation v b := not_le.mp hz
      obtain ⟨n, b', hb'⟩ := M.exists_integralMap_pow_mul_eq b
      have hval : M.tiltValuation v (TiltModel.integralMap p P M (rootElement p P)) ^ n *
          M.tiltValuation v b = v.1.valuation (sharp p P b') := by
        rw [← map_pow, ← map_mul, hb', tiltValuation_integralMap]
      have hb0 : v.1.valuation (sharp p P b') ≠ 0 := by
        rw [← hval]
        exact mul_ne_zero (M.tiltValuation_rootElement_ne_zero v n)
          (ne_of_gt (lt_of_le_of_lt zero_le hz'))
      have hnil := (isPseudouniformizer_sharp_rootElement (P := P)).isTopologicallyNilpotent
      obtain ⟨m, hm⟩ := (eventually_forall_valuation_pow_mul_lt v hnil hb0).exists
      refine ⟨m, fun y => not_le.mpr ((Valuation.map_add _ _ _).trans_lt (max_lt hz' ?_))⟩
      rw [tiltValuation_integralMap, sharp_mul, sharp_pow]
      refine (hm _ (sharp_mem_powerbounded y)).trans_le ?_
      rw [← hval, tiltValuation_integralMap]
      exact mul_le_of_le_one_left' (pow_le_one' (valuation_lt_one v hnil).le n)
    · intro a ha
      obtain ⟨b, rfl⟩ := M.mem_powerbounded_iff.mp (M.pair.plus_bound ha)
      change M.tiltValuation v _ ≤ M.tiltValuation v 1
      rw [tiltValuation_integralMap, map_one]
      exact valuation_le_one v (M.mem_integralPlus.mp ha)⟩

private theorem tiltPoint_vle_iff (v : P.toHuberPair.Space) (x y : M.pair.ring) :
    (M.tiltPoint v).1.relation.vle x y ↔ M.tiltValuation v x ≤ M.tiltValuation v y := Iff.rfl

/-- Let `v` be a point of the adic spectrum of a perfectoid pair with a tilt model and let `a` and
`b` be elements of the integral tilt. Then `|a| ≤ |b|` holds at the point `tiltPoint v` of the adic
spectrum of the tilt model if and only if `|a♯| ≤ |b♯|` holds at `v`. -/
theorem tiltPoint_vle_integralMap_iff (v : P.toHuberPair.Space) (a b : IntegralRing p P) :
    (M.tiltPoint v).1.relation.vle (TiltModel.integralMap p P M a)
      (TiltModel.integralMap p P M b) ↔ v.1.relation.vle (sharp p P a) (sharp p P b) := by
  let := v.1.relation
  rw [tiltPoint_vle_iff, tiltValuation_integralMap, tiltValuation_integralMap]
  exact (Valuation.vle_iff_le (ValuativeRel.valuation P.ring)).symm

private theorem tiltPoint_mem_basicOpen_integralMap (v : P.toHuberPair.Space)
    (a b : IntegralRing p P) : (M.tiltPoint v).1 ∈ basicOpen (TiltModel.integralMap p P M a)
      (TiltModel.integralMap p P M b) ↔ v.1 ∈ basicOpen (sharp p P a) (sharp p P b) := by
  change M.tiltValuation v _ ≤ M.tiltValuation v _ ∧ ¬M.tiltValuation v _ ≤ M.tiltValuation v 0 ↔ _
  rw [tiltValuation_integralMap, tiltValuation_integralMap, map_zero, le_zero_iff,
    mem_basicOpen_iff]

/-- Every basic open of the tilt is given by elements of the integral tilt. -/
private theorem exists_basicOpen_integralMap (x y : M.pair.ring) : ∃ a b : IntegralRing p P,
    basicOpen x y = basicOpen (TiltModel.integralMap p P M a) (TiltModel.integralMap p P M b) := by
  obtain ⟨n, a, b, ha, hb⟩ := M.exists_common_integralMap_pow_mul_eq x y
  refine ⟨a, b, Set.ext fun v => ?_⟩
  rw [← ha, ← hb]
  exact (mem_basicOpen_mul_iff (M.isUnit_integralMap_rootElement.pow n) x y).symm

private theorem continuous_tiltPoint : Continuous M.tiltPoint := by
  refine Continuous.subtype_mk (continuous_generateFrom_iff.mpr ?_) _
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨a, b, hab⟩ := M.exists_basicOpen_integralMap x y
  have : (fun v => (M.tiltPoint v).1) ⁻¹' basicOpen x y =
      Subtype.val ⁻¹' basicOpen (sharp p P a) (sharp p P b) := by
    ext v
    rw [hab]
    exact M.tiltPoint_mem_basicOpen_integralMap v a b
  have hopen : IsOpen (basicOpen (sharp p P a) (sharp p P b)) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, rfl⟩
  exact this ▸ hopen.preimage continuous_subtype_val

/-! ### The topology is induced -/

/-- The topology of the adic spectrum of a perfectoid pair with a tilt model is induced by the map
`TiltModel.tiltPoint` to the adic spectrum of the tilt model. -/
theorem isInducing_tiltPoint : IsInducing M.tiltPoint := by
  refine ⟨le_antisymm M.continuous_tiltPoint.le_induced ?_⟩
  change _ ≤ TopologicalSpace.induced Subtype.val
    (TopologicalSpace.generateFrom {U | ∃ a b : P.ring, U = basicOpen a b})
  rw [induced_generateFrom_eq]
  refine le_generateFrom ?_
  rintro _ ⟨_, ⟨f, g, rfl⟩, rfl⟩
  refine (@isOpen_iff_forall_mem_open _ (.induced M.tiltPoint inferInstance) _).mpr
    fun v₀ hv₀ => ?_
  obtain ⟨π, α, hπ, hξ⟩ := M.exists_theta_eq_zero
  have hnil := hπ.isTopologicallyNilpotent
  -- we may assume that `f` and `g` lie in the plus ring
  have hnhds := P.plus_open.mem_nhds (zero_mem P.plus)
  obtain ⟨k, hkf, hkg⟩ := ((hnil.eventually_pow_mul_mem hnhds f).and
    (hnil.eventually_pow_mul_mem hnhds g)).exists
  have hmem : ∀ v : P.toHuberPair.Space, v ∈ Subtype.val ⁻¹' basicOpen f g ↔
      v.1.valuation (sharp p P π.1 ^ k * f) ≤ v.1.valuation (sharp p P π.1 ^ k * g) ∧
        v.1.valuation (sharp p P π.1 ^ k * g) ≠ 0 := fun v => by
    rw [← mem_basicOpen_iff, mem_basicOpen_mul_iff (hπ.isUnit.pow k)]
    rfl
  generalize sharp p P π.1 ^ k * f = f' at hkf hmem
  generalize sharp p P π.1 ^ k * g = g' at hkg hmem
  obtain ⟨h₁, h₂⟩ := (hmem v₀).mp hv₀
  obtain ⟨N, hN⟩ := (eventually_forall_valuation_pow_mul_lt v₀ hnil h₂).exists
  have hN' : v₀.1.valuation (sharp p P π.1) ^ N < v₀.1.valuation g' := by
    simpa using hN 1 (one_mem _)
  obtain ⟨a, -, ha⟩ := M.exists_forall_valuation_eq_or_le hπ hξ hkf (N + 1)
  obtain ⟨b, -, hb⟩ := M.exists_forall_valuation_eq_or_le hπ hξ hkg (N + 1)
  have hlt : ∀ v : P.toHuberPair.Space, v.1.valuation (sharp p P π.1) ^ (N + 1) <
      v.1.valuation (sharp p P π.1) ^ N := fun v =>
    pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr (hπ.isUnit.map v.1.valuation).ne_zero)
      (valuation_lt_one v hnil) (Nat.lt_succ_self N)
  have hO : ∀ v : P.toHuberPair.Space, (M.tiltPoint v).1 ∈
      basicOpen (TiltModel.integralMap p P M a) (TiltModel.integralMap p P M b) ∩
        basicOpen (TiltModel.integralMap p P M (π.1 ^ N)) (TiltModel.integralMap p P M b) ↔
      v.1.valuation (sharp p P a) ≤ v.1.valuation (sharp p P b) ∧
        v.1.valuation (sharp p P π.1) ^ N ≤ v.1.valuation (sharp p P b) ∧
          v.1.valuation (sharp p P b) ≠ 0 := fun v => by
    rw [Set.mem_inter_iff, tiltPoint_mem_basicOpen_integralMap,
      tiltPoint_mem_basicOpen_integralMap, mem_basicOpen_iff, mem_basicOpen_iff, sharp_pow,
      map_pow]
    tauto
  refine ⟨M.tiltPoint ⁻¹' (Subtype.val ⁻¹' (basicOpen (TiltModel.integralMap p P M a)
    (TiltModel.integralMap p P M b) ∩ basicOpen (TiltModel.integralMap p P M (π.1 ^ N))
      (TiltModel.integralMap p P M b))), fun v hv => ?_, ⟨_, ?_, rfl⟩, ?_⟩
  · obtain ⟨h₃, h₄, h₅⟩ := (hO v).mp hv
    have hgb : v.1.valuation g' = v.1.valuation (sharp p P b) := by
      refine (hb v).resolve_right fun h => ?_
      exact (h₄.trans h.2).not_gt (hlt v)
    rw [hmem, hgb]
    refine ⟨?_, h₅⟩
    rcases ha v with h | h
    · rwa [h]
    · exact h.1.trans ((hlt v).le.trans h₄)
  · have hopen : ∀ x y : M.pair.ring, IsOpen (basicOpen x y) := fun x y =>
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, y, rfl⟩
    exact ((hopen _ _).inter (hopen _ _)).preimage continuous_subtype_val
  · refine (hO v₀).mpr ?_
    have hgb : v₀.1.valuation g' = v₀.1.valuation (sharp p P b) := by
      refine (hb v₀).resolve_right fun h => ?_
      exact (h.1.trans (hlt v₀).le).not_gt hN'
    rw [← hgb]
    refine ⟨?_, hN'.le, h₂⟩
    rcases ha v₀ with h | h
    · rwa [← h]
    · exact h.2.trans ((hlt v₀).le.trans hN'.le)

/-- The map `TiltModel.tiltPoint` from the adic spectrum of a perfectoid pair to the adic spectrum
of a tilt model is injective. -/
theorem injective_tiltPoint : Function.Injective M.tiltPoint :=
  M.isInducing_tiltPoint.injective

/-! ### Surjectivity -/

/-- For a point `w` of the adic spectrum of the tilt there is a ring homomorphism from the plus ring
to a valuation ring under which `b♯` divides `a♯` if and only if the value of `a` at `w` is at most
the value of `b`. -/
private theorem exists_plus_ringHom (w : M.pair.toHuberPair.Space) {π : M.integralPlus}
    {α : WittVector p M.integralPlus} (hπ : IsPseudouniformizer (sharp p P π.1))
    (h : theta P (p + teichmuller p π.1 * WittVector.map M.integralPlus.subtype α) = 0) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O) (ψ : P.plus →+* O),
      (∀ a b : M.integralPlus, ψ ⟨_, M.mem_integralPlus.mp b.2⟩ ∣ ψ ⟨_, M.mem_integralPlus.mp a.2⟩ ↔
        w.1.valuation (TiltModel.integralMap p P M a) ≤
          w.1.valuation (TiltModel.integralMap p P M b)) ∧
      ∀ r, ψ r = 0 ∨ ∃ n : ℕ, ψ r ∣ ψ ⟨_, M.mem_integralPlus.mp π.2⟩ ^ n := by
  have hnil := hπ.isTopologicallyNilpotent
  have hιπ := M.isPseudouniformizer_integralMap hπ
  let incl : WittVector p M.integralPlus →+* WittVector p (IntegralRing p P) :=
    WittVector.map M.integralPlus.subtype
  -- the valuation ring of the residue field
  let u := w.1.valuation.comap (TiltModel.integralMap p P M)
  have hu : ∀ a, u a = w.1.valuation (TiltModel.integralMap p P M a) := fun _ => rfl
  have hu0 : u π.1 ≠ 0 := (hιπ.isUnit.map w.1.valuation).ne_zero
  have hu1 : u π.1 < 1 := valuation_lt_one w hιπ.isTopologicallyNilpotent
  obtain ⟨V, _, _, _, _, _, ρ, hρ, hρV⟩ := u.exists_perfect_valuationRing (p := p)
    M.integralPlus (fun a ha => valuation_le_one w ha) hu0 (M.mul_mem_integralPlus hnil)
  have hρπ : ¬IsUnit (ρ π) := fun hu' => by
    have h1 := (hρ π 1).mp hu'.dvd
    rw [Subring.coe_one, map_one] at h1
    exact h1.not_gt hu1
  have hρπ0 : ρ π ≠ 0 := fun h0 => hu0 (by
    have h1 := (hρ 0 π).mp (by rw [h0]; exact dvd_zero _)
    rwa [Subring.coe_zero, map_zero, le_zero_iff] at h1)
  have hdvd : ∀ c : V, c ≠ 0 → ∃ n, c ∣ ρ π ^ n := fun c hc => by
    obtain ⟨b, hb, hcb⟩ := hρV c hc
    obtain ⟨n, hn⟩ := (eventually_forall_valuation_pow_mul_lt w hιπ.isTopologicallyNilpotent
      (b := TiltModel.integralMap p P M b) hb).exists
    refine ⟨n, hcb.trans ?_⟩
    rw [← map_pow, hρ, Subring.coe_pow, map_pow]
    have h1 := (hn 1 (one_mem _)).le
    rwa [mul_one, map_pow] at h1
  -- its untilt
  obtain ⟨I, _, _, hξI, hIdvd, hI⟩ := exists_valuationRing_quotient hρπ hρπ0 hdvd
    (WittVector.map ρ α)
  let Ψ : WittVector p M.integralPlus →+* (WittVector p V ⧸ I) :=
    (Ideal.Quotient.mk I).comp (WittVector.map ρ)
  have hΨ : ∀ a, Ψ (teichmuller p a) = Ideal.Quotient.mk I (teichmuller p (ρ a)) := fun a =>
    congrArg (Ideal.Quotient.mk I) (map_teichmuller _ _ _)
  let θ : WittVector p M.integralPlus →+* P.plus :=
    ((P.powerbounded.subtype.comp (theta P)).comp incl).codRestrict P.plus fun x =>
      M.mem_plus_iff.mpr ⟨x, rfl⟩
  have hθ : Function.Surjective θ := fun r => by
    obtain ⟨x, hx⟩ := (M.mem_plus_iff (r := ⟨r, P.plus_bound r.2⟩)).mp r.2
    exact ⟨x, Subtype.ext (congrArg (Subtype.val : P.powerbounded → P.ring) hx)⟩
  have hθt : ∀ a, θ (teichmuller p a) = ⟨_, M.mem_integralPlus.mp a.2⟩ := fun a => Subtype.ext (by
    change (theta P (incl (teichmuller p a)) : P.ring) = _
    rw [map_teichmuller, fontaineTheta_teichmuller]
    rfl)
  have hker : RingHom.ker θ ≤ RingHom.ker Ψ := fun x hx => by
    have hx0 : theta P (incl x) = 0 := Subtype.ext (congrArg (Subtype.val : P.plus → P.ring) hx)
    rw [← RingHom.mem_ker, M.ker_theta_eq_span hπ h, mem_span_singleton] at hx0
    obtain ⟨t, ht⟩ := hx0
    obtain ⟨y, hy⟩ := M.exists_map_eq_teichmuller_mul hnil t
    have h1 : teichmuller p π * x = (p + teichmuller p π * α) * y := by
      apply WittVector.map_injective M.integralPlus.subtype Subtype.val_injective
      rw [map_mul, map_mul, map_add, map_mul, map_natCast, map_teichmuller, hy]
      change teichmuller p π.1 * incl x = _
      rw [ht]
      change _ = (p + teichmuller p π.1 * _) * _
      ring
    have h2 := congrArg Ψ h1
    have h3 : Ψ (p + teichmuller p π * α) = 0 := by
      change Ideal.Quotient.mk I (WittVector.map ρ _) = 0
      rw [map_add, map_mul, map_natCast, map_teichmuller]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hξI
    rw [map_mul, map_mul, h3, zero_mul, hΨ] at h2
    refine (mul_eq_zero.mp h2).resolve_left fun h4 => hρπ0 ?_
    refine zero_dvd_iff.mp ((hIdvd 0 (ρ π)).mp ?_)
    rw [h4]
    exact dvd_zero _
  let ψ : P.plus →+* (WittVector p V ⧸ I) := θ.liftOfSurjective hθ ⟨Ψ, hker⟩
  have hψ : ∀ x, ψ (θ x) = Ψ x := fun x => RingHom.liftOfSurjective_comp_apply _ _ _ x
  refine ⟨_, _, inferInstance, inferInstance, ψ, fun a b => ?_, fun r => ?_⟩
  · rw [← hθt, ← hθt, hψ, hψ, hΨ, hΨ, hIdvd, hρ]
    exact Iff.rfl
  · obtain ⟨x, rfl⟩ := hθ r
    rw [← hθt, hψ, hψ, hΨ]
    refine (hI (WittVector.map ρ x)).imp id ?_
    rintro ⟨c, hc, hxc⟩
    obtain ⟨n, hn⟩ := hdvd c hc
    refine ⟨n, hxc.dvd.trans ?_⟩
    rw [← map_pow, ← map_pow]
    exact map_dvd _ (map_dvd _ hn)

/-- The map `TiltModel.tiltPoint` from the adic spectrum of a perfectoid pair to the adic spectrum
of a tilt model is surjective. -/
theorem surjective_tiltPoint : Function.Surjective M.tiltPoint := by
  intro w
  obtain ⟨π, α, hπ, hξ⟩ := M.exists_theta_eq_zero
  have hιπ := M.isPseudouniformizer_integralMap hπ
  obtain ⟨O, _, _, _, ψ, hψ, hψπ⟩ := M.exists_plus_ringHom w hπ hξ
  let t : P.plus := ⟨_, M.mem_integralPlus.mp π.2⟩
  have ht0 : ψ t ≠ 0 := fun h0 => by
    have h1 := (hψ π 0).mp (by rw [h0]; exact dvd_zero _)
    rw [Subring.coe_zero, map_zero, map_zero, le_zero_iff] at h1
    exact (hιπ.isUnit.map w.1.valuation).ne_zero h1
  have ht1 : ¬IsUnit (ψ t) := fun hu => by
    have hone : (⟨_, M.mem_integralPlus.mp (1 : M.integralPlus).2⟩ : P.plus) = 1 :=
      Subtype.ext (sharp_one p P)
    have h1 := (hψ 1 π).mp (by rw [hone, map_one]; exact hu.dvd)
    rw [Subring.coe_one, map_one, map_one] at h1
    exact h1.not_gt (valuation_lt_one w hιπ.isTopologicallyNilpotent)
  obtain ⟨v, hv⟩ := exists_point_of_valuationRing (P := P.toHuberPair) (t := t) hπ ψ ht0 ht1 hψπ
  -- the two valuations agree on the plus ring of the integral tilt
  have hvw : ∀ a b : M.integralPlus,
      M.tiltValuation v (TiltModel.integralMap p P M a) ≤
        M.tiltValuation v (TiltModel.integralMap p P M b) ↔
      w.1.valuation (TiltModel.integralMap p P M a) ≤
        w.1.valuation (TiltModel.integralMap p P M b) := fun a b => by
    let := v.1.relation
    rw [tiltValuation_integralMap, tiltValuation_integralMap, ← hψ]
    exact (Valuation.vle_iff_le (ValuativeRel.valuation P.ring)).symm.trans
      (hv ⟨_, M.mem_integralPlus.mp a.2⟩ ⟨_, M.mem_integralPlus.mp b.2⟩)
  refine ⟨v, Subtype.ext (Spectrum.ext (ValuativeRel.ext (funext fun x => funext fun y =>
    propext ?_)))⟩
  let := w.1.relation
  refine Iff.trans ?_ (Valuation.vle_iff_le (ValuativeRel.valuation M.pair.ring)).symm
  rw [tiltPoint_vle_iff]
  change _ ↔ w.1.valuation x ≤ w.1.valuation y
  -- a unit brings `x` and `y` into the plus ring of the integral tilt
  obtain ⟨n, a, b, ha, hb⟩ := M.exists_common_integralMap_pow_mul_eq x y
  let c := TiltModel.integralMap p P M π.1 * TiltModel.integralMap p P M (rootElement p P) ^ n
  have hc : IsUnit c := hιπ.isUnit.mul (M.isUnit_integralMap_rootElement.pow n)
  have hmem := M.mul_mem_integralPlus hπ.isTopologicallyNilpotent
  have h1 := hvw ⟨_, hmem a⟩ ⟨_, hmem b⟩
  have hx : TiltModel.integralMap p P M (π.1 * a) = c * x := by rw [map_mul, ← ha, mul_assoc]
  have hy : TiltModel.integralMap p P M (π.1 * b) = c * y := by rw [map_mul, ← hb, mul_assoc]
  simp only [hx, hy, map_mul _ c] at h1
  rwa [mul_le_mul_iff_right₀ (zero_lt_iff.mpr (hc.map (M.tiltValuation v)).ne_zero),
    mul_le_mul_iff_right₀ (zero_lt_iff.mpr (hc.map w.1.valuation).ne_zero)] at h1

end TiltModel

end MathlibExt.AlgebraicGeometry.IntegralTiltModels

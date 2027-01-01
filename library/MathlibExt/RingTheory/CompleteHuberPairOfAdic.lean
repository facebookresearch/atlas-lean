/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import MathlibExt.RingTheory.CompleteHuberPairBoundedness

/-!
# Complete uniform Tate Huber pairs from adically complete rings

Let `A` be a commutative ring that is `t`-adically complete for a non-zero-divisor `t`. We give the
localization `A[1/t]` the ring topology in which the images of the ideals `tⁿA` form a basis of
neighbourhoods of zero. This is a complete Hausdorff topological ring in which `A` is an open
subring.

Suppose moreover that `A` contains every `r ∈ A[1/t]` whose powers have a common denominator `tᵏ`,
and let `A₀ ⊆ A` be a subring that is integrally closed in `A` and contains `tA`. Then the ring
`A[1/t]` with the plus ring `A₀` is a complete uniform Tate Huber pair with powerbounded subring `A`
(`HuberPair.exists_of_isAdicComplete`).
-/

@[expose] public section

namespace MathlibExt.RingTheory.CompleteHuberPairModels

open Filter Ideal Topology

variable (A : Type) [CommRing A] (t : A)

/-- The localization `A[1/t]`, with the topology in which the images of the ideals `tⁿA` form a
basis of neighbourhoods of zero. -/
private def TateLocalization : Type := Localization.Away t

namespace TateLocalization

private noncomputable instance instCommRing : CommRing (TateLocalization A t) :=
  inferInstanceAs (CommRing (Localization.Away t))

private noncomputable instance instAlgebra : Algebra A (TateLocalization A t) :=
  inferInstanceAs (Algebra A (Localization.Away t))

private instance instIsLocalization : IsLocalization.Away t (TateLocalization A t) :=
  inferInstanceAs (IsLocalization.Away t (Localization.Away t))

/-- The image of the ideal `tⁿA` in `A[1/t]`. -/
private noncomputable def subgroup (n : ℕ) : AddSubgroup (TateLocalization A t) :=
  ((algebraMap A (TateLocalization A t)).toAddMonoidHom.comp (AddMonoidHom.mulLeft (t ^ n))).range

variable {A t}

private theorem mem_subgroup {n : ℕ} {x : TateLocalization A t} :
    x ∈ subgroup A t n ↔ ∃ a, algebraMap A (TateLocalization A t) (t ^ n * a) = x := Iff.rfl

private theorem isUnit_algebraMap : IsUnit (algebraMap A (TateLocalization A t) t) :=
  IsLocalization.Away.algebraMap_isUnit t

private theorem subgroup_anti {m n : ℕ} (h : m ≤ n) : subgroup A t n ≤ subgroup A t m := by
  rintro _ ⟨a, rfl⟩
  exact ⟨t ^ (n - m) * a, by
    change algebraMap A _ (t ^ m * (t ^ (n - m) * a)) = algebraMap A _ (t ^ n * a)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]⟩

variable (A t) in
private theorem ringSubgroupsBasis : RingSubgroupsBasis (subgroup A t) := by
  refine RingSubgroupsBasis.of_comm _ (fun i j => ⟨i + j, le_inf (subgroup_anti (by omega))
    (subgroup_anti (by omega))⟩) (fun i => ⟨i, ?_⟩) fun x i => ?_
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine ⟨a * (t ^ i * b), ?_⟩
    change algebraMap A _ (t ^ i * (a * (t ^ i * b))) =
      algebraMap A _ (t ^ i * a) * algebraMap A _ (t ^ i * b)
    rw [← map_mul]
    congr 1
    ring
  · obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj t x
    refine ⟨i + k, ?_⟩
    rintro _ ⟨b, rfl⟩
    refine ⟨a * b, ?_⟩
    change algebraMap A _ (t ^ i * (a * b)) = x * algebraMap A _ (t ^ (i + k) * b)
    rw [map_mul, map_mul, ← hk, map_mul, map_pow, map_pow, pow_add]
    ring

private noncomputable instance instTopologicalSpace : TopologicalSpace (TateLocalization A t) :=
  (ringSubgroupsBasis A t).topology

private instance instNonarchimedeanRing : NonarchimedeanRing (TateLocalization A t) :=
  (ringSubgroupsBasis A t).nonarchimedean

private noncomputable instance instUniformSpace : UniformSpace (TateLocalization A t) :=
  IsTopologicalAddGroup.rightUniformSpace _

private instance instIsUniformAddGroup : IsUniformAddGroup (TateLocalization A t) :=
  isUniformAddGroup_of_addCommGroup

variable (A t) in
private theorem hasBasis_nhds_zero : (𝓝 (0 : TateLocalization A t)).HasBasis (fun _ => True)
    fun n => (subgroup A t n : Set (TateLocalization A t)) :=
  (ringSubgroupsBasis A t).hasBasis_nhds_zero

private theorem isOpen_subgroup (n : ℕ) : IsOpen (subgroup A t n : Set (TateLocalization A t)) :=
  ((ringSubgroupsBasis A t).openAddSubgroup n).isOpen

private theorem injective_algebraMap (ht : ∀ a, t * a = 0 → a = 0) :
    Function.Injective (algebraMap A (TateLocalization A t)) :=
  IsLocalization.injective (M := Submonoid.powers t) _ (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_iff_right.mpr fun a ha => ht a (by rw [mul_comm, ha])))

private theorem isTopologicallyNilpotent_algebraMap :
    IsTopologicallyNilpotent (algebraMap A (TateLocalization A t) t) := by
  rw [IsTopologicallyNilpotent, (hasBasis_nhds_zero A t).tendsto_right_iff]
  intro n _
  filter_upwards [eventually_ge_atTop n] with m hm
  exact subgroup_anti hm ⟨1, by simp⟩

private theorem mem_range_iff {x : TateLocalization A t} :
    x ∈ (algebraMap A (TateLocalization A t)).range ↔ x ∈ subgroup A t 0 := by
  rw [mem_subgroup]
  simp only [pow_zero, one_mul]
  exact Iff.rfl

private theorem exists_pow_mul_mem_range (x : TateLocalization A t) : ∀ᶠ n in atTop,
    algebraMap A (TateLocalization A t) t ^ n * x ∈
      (algebraMap A (TateLocalization A t)).range := by
  have h : Tendsto (fun n : ℕ => algebraMap A (TateLocalization A t) t ^ n * x) atTop
      (𝓝 (0 * x)) := Tendsto.mul_const x isTopologicallyNilpotent_algebraMap
  rw [zero_mul] at h
  filter_upwards [h.eventually_mem ((hasBasis_nhds_zero A t).mem_of_mem (i := 0) trivial)]
    with n hn
  exact mem_range_iff.mpr hn

variable (ht : ∀ a, t * a = 0 → a = 0) [IsAdicComplete (span {t}) A]

include ht

private theorem t2Space : T2Space (TateLocalization A t) := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => ?_
  by_contra! h
  have hmem : ∀ n, x ∈ subgroup A t n := fun n =>
    h _ ((hasBasis_nhds_zero A t).mem_of_mem (i := n) trivial)
  obtain ⟨a, ha⟩ := hmem 0
  refine hx ?_
  rw [← ha]
  suffices a = 0 by rw [this, map_zero]
  refine IsHausdorff.haus' (I := span {t}) _ fun n => ?_
  obtain ⟨b, hb⟩ := hmem n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, span_singleton_pow, mem_span_singleton]
  refine ⟨b, injective_algebraMap ht ?_⟩
  refine Eq.trans ?_ (ha.trans hb.symm)
  change algebraMap A _ a = algebraMap A _ (t ^ 0 * a)
  rw [pow_zero, one_mul]

private theorem completeSpace : CompleteSpace (TateLocalization A t) := by
  let : WithIdeal A := ⟨span {t}⟩
  have hA := (IsAdic.isAdicComplete_iff (R := A) (I := span {t}) rfl).mp inferInstance
  have := hA.1
  let φ := algebraMap A (TateLocalization A t)
  -- the image of `A` is complete
  have hind : IsInducing φ := by
    rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
    refine (hasBasis_nhds_zero_adic (span {t})).eq_of_same_basis ?_
    refine ((hasBasis_nhds_zero A t).comap φ).congr (fun _ => Iff.rfl) fun n _ => ?_
    ext a
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_subgroup, span_singleton_pow,
      mem_span_singleton]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, (injective_algebraMap ht hb).symm⟩, fun ⟨b, hb⟩ => ⟨b, by rw [hb]⟩⟩
  have hrange : IsComplete (Set.range φ) :=
    (AddMonoidHom.isUniformInducing_of_isInducing hind).isComplete_range
  refine ⟨fun {f} hf => ?_⟩
  have hV : {x : TateLocalization A t × TateLocalization A t | x.2 - x.1 ∈ subgroup A t 0} ∈
      uniformity (TateLocalization A t) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact preimage_mem_comap ((hasBasis_nhds_zero A t).mem_of_mem (i := 0) trivial)
  obtain ⟨s, hs, hsV⟩ := mem_prod_self_iff.mp (hf.2 hV)
  have := hf.1
  obtain ⟨x₀, hx₀⟩ := f.nonempty_of_mem hs
  have hg : Cauchy (f.map fun x => x - x₀) :=
    hf.map (uniformContinuous_id.sub uniformContinuous_const)
  obtain ⟨y, -, hy⟩ := hrange _ hg (le_principal_iff.mpr (mem_map.mpr (by
    filter_upwards [hs] with x hx
    exact mem_range_iff.mpr (hsV (Set.mk_mem_prod hx₀ hx)))))
  refine ⟨y + x₀, ?_⟩
  have h1 : Tendsto (fun x => (x - x₀) + x₀) f (𝓝 (y + x₀)) := Tendsto.add_const x₀ hy
  simp only [sub_add_cancel] at h1
  exact h1

omit ht [IsAdicComplete (span {t}) A]

/-- The image of `A` in `A[1/t]` is a ring of definition with ideal of definition generated by
`t`. -/
private noncomputable def pairOfDefinition : PairOfDefinition (TateLocalization A t) where
  ring := (algebraMap A (TateLocalization A t)).range
  open_ring := by
    have h : ((algebraMap A (TateLocalization A t)).range : Set (TateLocalization A t)) =
        subgroup A t 0 := Set.ext fun x => mem_range_iff
    rw [h]
    exact isOpen_subgroup 0
  ideal := span {⟨algebraMap A (TateLocalization A t) t, t, rfl⟩}
  finite := ⟨{⟨algebraMap A (TateLocalization A t) t, t, rfl⟩}, by simp⟩
  adic := by
    let R₀ := (algebraMap A (TateLocalization A t)).range
    have hmem : ∀ n, ((span {(⟨algebraMap A (TateLocalization A t) t, t, rfl⟩ : R₀)} ^ n :
        Ideal R₀) : Set R₀) =
          Subtype.val ⁻¹' (subgroup A t n : Set (TateLocalization A t)) := fun n => by
      ext ⟨_, a, rfl⟩
      rw [span_singleton_pow, SetLike.mem_coe, mem_span_singleton, Set.mem_preimage,
        SetLike.mem_coe, mem_subgroup]
      constructor
      · rintro ⟨⟨_, b, rfl⟩, hb⟩
        have h1 := congrArg Subtype.val hb
        exact ⟨b, by rw [map_mul, map_pow]; exact h1.symm⟩
      · rintro ⟨b, hb⟩
        exact ⟨⟨_, b, rfl⟩, Subtype.ext (by rw [map_mul, map_pow] at hb; exact hb.symm)⟩
    rw [isAdic_iff]
    refine ⟨fun n => ?_, fun s hs => ?_⟩
    · rw [hmem]
      exact (isOpen_subgroup n).preimage continuous_subtype_val
    · obtain ⟨U, hU, hUs⟩ := mem_nhds_induced _ _ _ |>.mp hs
      obtain ⟨n, -, hn⟩ := (hasBasis_nhds_zero A t).mem_iff.mp hU
      exact ⟨n, by rw [hmem]; exact (Set.preimage_mono hn).trans hUs⟩

/-- The image of `A` in `A[1/t]` is bounded. -/
private theorem isBoundedSet_range : IsBoundedSet (TateLocalization A t)
    ((algebraMap A (TateLocalization A t)).range : Set (TateLocalization A t)) := by
  intro U hU
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_zero A t).mem_iff.mp hU
  refine ⟨_, (hasBasis_nhds_zero A t).mem_of_mem (i := n) trivial, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine hn ⟨a * b, ?_⟩
  change algebraMap A _ (t ^ n * (a * b)) = algebraMap A _ (t ^ n * a) * algebraMap A _ b
  rw [← map_mul, mul_assoc]

/-- An element of `A[1/t]` is powerbounded if and only if its powers have a common denominator
`tᵏ`. -/
private theorem isPowerBounded_iff {r : TateLocalization A t} :
    IsPowerBounded (TateLocalization A t) r ↔ ∃ k : ℕ, ∀ m : ℕ,
      algebraMap A (TateLocalization A t) t ^ k * r ^ m ∈
        (algebraMap A (TateLocalization A t)).range := by
  constructor
  · intro h
    obtain ⟨V, hV, hV'⟩ := h _ ((hasBasis_nhds_zero A t).mem_of_mem (i := 0) trivial)
    obtain ⟨k, hk⟩ := (isTopologicallyNilpotent_algebraMap.eventually_mem hV).exists
    exact ⟨k, fun m => mem_range_iff.mpr (hV' _ hk _ ⟨m, rfl⟩)⟩
  · rintro ⟨k, hk⟩ U hU
    obtain ⟨n, -, hn⟩ := (hasBasis_nhds_zero A t).mem_iff.mp hU
    refine ⟨_, (hasBasis_nhds_zero A t).mem_of_mem (i := n + k) trivial, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨m, rfl⟩
    obtain ⟨b, hb⟩ := hk m
    refine hn ⟨a * b, ?_⟩
    change algebraMap A _ (t ^ n * (a * b)) = algebraMap A _ (t ^ (n + k) * a) * r ^ m
    rw [map_mul, map_mul, hb, map_mul, map_pow, map_pow, pow_add]
    ring

/-- If `A` contains every element of `A[1/t]` whose powers have a common denominator `tᵏ`, then
`A` is integrally closed in `A[1/t]`. -/
private theorem mem_range_of_isIntegral
    (hA : ∀ r : TateLocalization A t, IsPowerBounded (TateLocalization A t) r →
      r ∈ (algebraMap A (TateLocalization A t)).range)
    {B : Subring (TateLocalization A t)} (hB : B ≤ (algebraMap A (TateLocalization A t)).range)
    {x : TateLocalization A t} (hx : IsIntegral B x) :
    x ∈ (algebraMap A (TateLocalization A t)).range := by
  refine hA x (isPowerBounded_iff.mpr ?_)
  obtain ⟨S, hS⟩ := hx.fg_adjoin_singleton
  have hev : ∀ᶠ n in atTop, ∀ y ∈ S, algebraMap A (TateLocalization A t) t ^ n * y ∈
      (algebraMap A (TateLocalization A t)).range := by
    rw [Filter.eventually_all_finset]
    exact fun y _ => exists_pow_mul_mem_range y
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨k, fun m => ?_⟩
  have hxm : x ^ m ∈ Submodule.span B (S : Set (TateLocalization A t)) := by
    rw [hS]
    exact pow_mem (Algebra.self_mem_adjoin_singleton B x) m
  generalize x ^ m = z at hxm ⊢
  induction hxm using Submodule.span_induction with
  | mem y hy => exact hk y hy
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    rw [Subring.smul_def, smul_eq_mul, mul_left_comm]
    exact mul_mem (hB c.2) hy

end TateLocalization

/-- Let `A` be a commutative ring that is `t`-adically complete for a non-zero-divisor `t`, and
suppose that `A` contains every element of `A[1/t]` whose powers have a common denominator `tᵏ`. Let
`A₀` be a subring of `A` that is integrally closed in `A` and contains `tA`. Then there are a
complete uniform Tate Huber pair and an injective ring homomorphism `φ` from `A` to its ring, such
that `φ t` is a pseudouniformizer, the powerbounded subring is the image of `A`, and `φ a` lies in
the plus ring if and only if `a` lies in `A₀`. -/
theorem HuberPair.exists_of_isAdicComplete {A : Type} [CommRing A] {t : A}
    (ht : ∀ a, t * a = 0 → a = 0) [IsAdicComplete (span {t}) A]
    (hA : ∀ r : Localization.Away t, (∃ k : ℕ, ∀ m : ℕ, algebraMap A (Localization.Away t) t ^ k *
      r ^ m ∈ (algebraMap A (Localization.Away t)).range) →
        r ∈ (algebraMap A (Localization.Away t)).range)
    (A₀ : Subring A) (htA₀ : ∀ a, t * a ∈ A₀) (hA₀ : IsIntegrallyClosedIn A₀ A) :
    ∃ (P : HuberPair) (φ : A →+* P.ring), Function.Injective φ ∧ IsPseudouniformizer (φ t) ∧
      (∀ r, r ∈ P.powerbounded ↔ ∃ a, φ a = r) ∧ ∀ a, φ a ∈ P.plus ↔ a ∈ A₀ := by
  let φ := algebraMap A (TateLocalization A t)
  have hφ : Function.Injective φ := TateLocalization.injective_algebraMap ht
  have hA' : ∀ r, IsPowerBounded (TateLocalization A t) r → r ∈ φ.range := fun r hr =>
    hA r (TateLocalization.isPowerBounded_iff.mp hr)
  have := TateLocalization.completeSpace ht
  have := TateLocalization.t2Space ht
  let P : HuberPair :=
    { ring := CommRingCat.of (TateLocalization A t)
      uniformSpace := inferInstanceAs (UniformSpace (TateLocalization A t))
      uniformAdd := inferInstanceAs (IsUniformAddGroup (TateLocalization A t))
      topologicalRing := inferInstanceAs (IsTopologicalRing (TateLocalization A t))
      complete := inferInstanceAs (CompleteSpace (TateLocalization A t))
      hausdorff := inferInstanceAs (T2Space (TateLocalization A t))
      definition := TateLocalization.pairOfDefinition
      powerbounded := φ.range
      powerbounded_mem := fun r => ⟨by
        rintro ⟨a, rfl⟩
        exact TateLocalization.isPowerBounded_iff.mpr ⟨0, fun m => ⟨a ^ m, by
          rw [pow_zero, one_mul]; exact map_pow φ a m⟩⟩, hA' r⟩
      uniform := TateLocalization.isBoundedSet_range
      plus := A₀.map φ
      plus_open := by
        refine AddSubgroup.isOpen_mono (H₁ := TateLocalization.subgroup A t 1)
          (H₂ := (A₀.map φ).toAddSubgroup) ?_ (TateLocalization.isOpen_subgroup 1)
        rintro _ ⟨a, rfl⟩
        exact ⟨t ^ 1 * a, by rw [pow_one]; exact htA₀ a, rfl⟩
      plus_integral := by
        rw [isIntegrallyClosedIn_iff]
        refine ⟨Subtype.val_injective, fun {x} hx => ?_⟩
        obtain ⟨a, rfl⟩ := TateLocalization.mem_range_of_isIntegral hA'
          (Subring.map_le_iff_le_comap.mpr fun a _ => ⟨a, rfl⟩) hx
        let e := A₀.equivMapOfInjective _ hφ
        have h1 : IsIntegral A₀ (φ a) :=
          hx.map_of_comp_eq e.symm.toRingHom (RingHom.id _) (RingHom.ext fun y => by
            obtain ⟨y, rfl⟩ := e.surjective y
            change φ (e.symm (e y)).1 = _
            rw [e.symm_apply_apply]
            rfl)
        have := (faithfulSMul_iff_algebraMap_injective A (TateLocalization A t)).mpr hφ
        have h2 : IsIntegral A₀ a := isIntegral_algebraMap_iff.mp h1
        obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral h2
        exact ⟨⟨_, a, by rw [← hy]; exact y.2, rfl⟩, rfl⟩
      plus_bound := Subring.map_le_iff_le_comap.mpr fun a _ => ⟨a, rfl⟩
      parameter := TateLocalization.isUnit_algebraMap.unit
      parameter_nilpotent := TateLocalization.isTopologicallyNilpotent_algebraMap }
  refine ⟨P, φ, hφ, ⟨TateLocalization.isUnit_algebraMap,
    TateLocalization.isTopologicallyNilpotent_algebraMap⟩, fun r => Iff.rfl, fun a => ?_⟩
  exact ⟨fun ⟨b, hb, hab⟩ => hφ hab ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

end MathlibExt.RingTheory.CompleteHuberPairModels

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.CompleteHuberPairModels

/-!
# Uniform Tate pairs from a bounded open subring

Elementary estimates in a uniform Tate pair, and the pair given by a bounded, open and integrally
closed subring of a complete topological ring with a topologically nilpotent unit. In characteristic
`p` the pair is perfectoid when every element of the ring is a `p`th power.
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.CompleteHuberPairModels

open Filter
open scoped Topology

/-- A ring map with `f S ⊆ T`, `T` integrally closed, sends elements integral over `S` into `T`. -/
theorem map_mem_of_isIntegral {D A : Type} [CommRing D] [CommRing A] (f : D →+* A) {S : Subring D}
    {T : Subring A} (hT : IsIntegrallyClosedIn T A) (h : ∀ a ∈ S, f a ∈ T) {x : D}
    (hx : IsIntegral S x) : f x ∈ T :=
  Subring.isIntegrallyClosedIn_iff.mp hT
    (hx.map_of_comp_eq ((f.comp S.subtype).codRestrict T fun a ↦ h a a.2) f rfl)

namespace HuberPair

variable (P : HuberPair)

/-- High powers of a topologically nilpotent `t` multiply `x` into the plus ring. -/
theorem eventually_pow_mul_mem {t : P.ring} (ht : IsTopologicallyNilpotent t) (x : P.ring) :
    ∀ᶠ n : ℕ in atTop, t ^ n * x ∈ P.plus :=
  ht.eventually_mem ((P.plus_open.preimage (continuous_mul_const x)).mem_nhds (by simp))

/-- Topologically nilpotent elements lie in the plus ring. -/
theorem mem_plus_of_isTopologicallyNilpotent {t : P.ring} (ht : IsTopologicallyNilpotent t) :
    t ∈ P.plus := by
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_mem (P.plus_open.mem_nhds P.plus.zero_mem))).exists
  exact Subring.isIntegrallyClosedIn_iff.mp P.plus_integral
    (.of_pow hn (isIntegral_algebraMap (x := (⟨_, h⟩ : P.plus))))

/-- Idempotents lie in the plus ring. -/
theorem mem_plus_of_mul_self {e : P.ring} (he : e * e = e) : e ∈ P.plus :=
  Subring.isIntegrallyClosedIn_iff.mp P.plus_integral
    ⟨.X ^ 2 - .X, by monicity!, by simp [pow_two, he]⟩

/-- An open ideal is the whole ring. -/
theorem eq_top_of_isOpen {I : Ideal P.ring} (hI : IsOpen (I : Set P.ring)) : I = ⊤ := by
  obtain ⟨n, hn⟩ := P.parameter_nilpotent.exists_pow_mem_of_mem_nhds (hI.mem_nhds I.zero_mem)
  exact Ideal.eq_top_of_isUnit_mem _ hn (P.parameter.isUnit.pow n)

/-- For a topologically nilpotent unit `t`, the `t ^ n * P.plus` form a basis of `𝓝 0`. -/
theorem hasBasis_nhds_zero {t : P.ringˣ} (ht : IsTopologicallyNilpotent (t : P.ring)) :
    (𝓝 (0 : P.ring)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ {x | (↑(t ^ n)⁻¹ : P.ring) * x ∈ P.plus} := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hn⟩ ↦ mem_of_superset
    ((P.plus_open.preimage (continuous_const_mul _)).mem_nhds (by simp)) hn⟩⟩
  obtain ⟨V, hV, h⟩ := P.uniform U hU
  obtain ⟨n, hn⟩ := ht.exists_pow_mem_of_mem_nhds hV
  refine ⟨n, trivial, fun x hx ↦ ?_⟩
  have := h _ hn _ (P.plus_bound hx)
  rwa [← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left] at this

/-- An element divisible in `plus` by all powers of a topologically nilpotent unit is zero. -/
theorem eq_zero_of_forall_pow {t : P.ringˣ} (ht : IsTopologicallyNilpotent (t : P.ring))
    {x : P.ring} (h : ∀ n : ℕ, (↑(t ^ n)⁻¹ : P.ring) * x ∈ P.plus) : x = 0 := by
  by_contra hx
  obtain ⟨n, -, hn⟩ := (P.hasBasis_nhds_zero ht).mem_iff.1
    (isOpen_compl_singleton.mem_nhds (Ne.symm hx))
  exact hn (h n) rfl

/-- A ring map that detects membership in the plus ring is injective. -/
theorem injective_of_mem_plus_iff {t : P.ringˣ} (ht : IsTopologicallyNilpotent (t : P.ring))
    {Q : HuberPair} {f : P.ring →+* Q.ring} (h : ∀ a, a ∈ P.plus ↔ f a ∈ Q.plus) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ P.eq_zero_of_forall_pow ht fun n ↦ ?_
  rw [h, map_mul, ha, mul_zero]
  exact Q.plus.zero_mem

/-- The inverse of a topologically nilpotent unit does not lie in the plus ring. -/
theorem inv_notMem_plus [Nontrivial P.ring] {t : P.ringˣ}
    (ht : IsTopologicallyNilpotent (t : P.ring)) : (↑t⁻¹ : P.ring) ∉ P.plus := fun h ↦
  one_ne_zero (P.eq_zero_of_forall_pow ht fun n ↦ by
    rw [mul_one, ← inv_pow, Units.val_pow_eq_pow_val]
    exact P.plus.pow_mem h n)

/-- A map respecting plus rings is continuous if it makes some unit topologically nilpotent. -/
theorem continuous_of_map_plus {P Q : HuberPair} (f : P.ring →+* Q.ring)
    (hf : ∀ a ∈ P.plus, f a ∈ Q.plus) (u : P.ringˣ) (hu : IsTopologicallyNilpotent (f u)) :
    Continuous f := by
  refine continuous_of_tendsto_nhds_zero f ((Q.hasBasis_nhds_zero
    (t := Units.map f.toMonoidHom u) hu).tendsto_right_iff.2 fun n _ ↦ ?_)
  filter_upwards [(P.plus_open.preimage (continuous_const_mul (↑(u ^ n)⁻¹ : P.ring))).mem_nhds
    (by simp)] with x hx
  rw [← map_pow, ← map_inv]
  exact map_mul f _ x ▸ hf _ hx

end HuberPair

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
  (S : Subring R) (u : Rˣ) (ho : IsOpen (S : Set R)) (hi : IsIntegrallyClosedIn S R)
  (hb : IsBoundedSet R S) (hu : IsTopologicallyNilpotent (u : R))

namespace UniformTatePair

omit [IsTopologicalRing R] in
include ho hi hu in
/-- A topologically nilpotent unit times a powerbounded element lies in every open
integrally closed subring. -/
private theorem mul_mem {x : R} (hx : IsPowerBounded R x) : (u : R) * x ∈ S := by
  obtain ⟨V, hV, h⟩ := hx S (ho.mem_nhds S.zero_mem)
  obtain ⟨n, hn, hv⟩ := ((eventually_gt_atTop 0).and (hu.eventually_mem hV)).exists
  apply Subring.isIntegrallyClosedIn_iff.mp hi
  apply IsIntegral.of_pow hn
  rw [mul_pow]
  exact isIntegral_algebraMap (x := (⟨_, h _ hv _ ⟨n, rfl⟩⟩ : S))

/-- The subring of elements whose powers have a common unit denominator in `S`. -/
def boundedPowers : Subring R where
  carrier := {x | ∃ a : Rˣ, ∀ n : ℕ, (a : R) * x ^ n ∈ S}
  zero_mem' := ⟨1, fun n ↦ by simpa using S.pow_mem S.zero_mem n⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨a, fun n ↦ ?_⟩
    rw [← neg_one_mul x, mul_pow, mul_left_comm]
    exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) n) (ha n)
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, fun n ↦ ?_⟩
    rw [Units.val_mul, mul_pow, mul_mul_mul_comm]
    exact S.mul_mem (ha n) (hb n)
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, fun n ↦ ?_⟩
    rw [Units.val_mul, add_pow, Finset.mul_sum]
    apply S.sum_mem
    intro i _
    rw [← mul_assoc, mul_mul_mul_comm (a : R) (b : R)]
    exact S.mul_mem (S.mul_mem (ha i) (hb (n - i))) (by simp)

omit [UniformSpace R] [IsTopologicalRing R] in
private lemma le_boundedPowers : S ≤ boundedPowers S :=
  fun x hx ↦ ⟨1, fun n ↦ by simpa using S.pow_mem hx n⟩

include ho hb hu in
private lemma boundedPowers_mem (x : R) : x ∈ boundedPowers S ↔ IsPowerBounded R x := by
  constructor
  · rintro ⟨a, ha⟩ U hU
    obtain ⟨V, hV, hv⟩ := hb U hU
    have ht : Tendsto (fun z : R ↦ z * (↑a⁻¹ : R)) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : R ↦ z * (↑a⁻¹ : R)) from
        continuous_id.mul continuous_const).tendsto 0
    refine ⟨_, ht.eventually_mem hV, ?_⟩
    rintro v hv' _ ⟨k, rfl⟩
    simpa only [mul_assoc, Units.inv_mul_cancel_left] using hv _ hv' _ (ha k)
  · intro h
    obtain ⟨V, hV, hv⟩ := h S (ho.mem_nhds S.zero_mem)
    obtain ⟨m, hm⟩ := hu.exists_pow_mem_of_mem_nhds hV
    exact ⟨u ^ m, fun n ↦ by rw [Units.val_pow_eq_pow_val]; exact hv _ hm _ ⟨n, rfl⟩⟩

include ho hi hb hu in
private lemma unit_mem : (u : R) ∈ S := by
  simpa using mul_mem S u ho hi hu ((boundedPowers_mem S u ho hb hu 1).mp
    (boundedPowers S).one_mem)

include ho hi hb hu in
private lemma uniform : IsBoundedSet R (boundedPowers S) := by
  intro U hU
  obtain ⟨V, hV, hv⟩ := hb U hU
  have ht : Tendsto (fun z : R ↦ z * (↑u⁻¹ : R)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : R ↦ z * (↑u⁻¹ : R)) from
      continuous_id.mul continuous_const).tendsto 0
  refine ⟨_, ht.eventually_mem hV, fun v hv' x hx ↦ ?_⟩
  simpa only [mul_assoc, Units.inv_mul_cancel_left] using hv _ hv' _
    (mul_mem S u ho hi hu ((boundedPowers_mem S u ho hb hu x).mp hx))

/-- The pair of definition with ring `S` and with the ideal generated by `u`. -/
def ringOfDefinition (ho : IsOpen (S : Set R)) (hi : IsIntegrallyClosedIn S R)
    (hb : IsBoundedSet R S) (hu : IsTopologicallyNilpotent (u : R)) : PairOfDefinition R := by
  let a : S := ⟨u, by exact unit_mem S u ho hi hb hu⟩
  refine ⟨S, ho, Ideal.span {a}, Submodule.fg_span_singleton a, isAdic_iff.mpr ⟨?_, ?_⟩⟩
  · intro n
    have h : (↑((Ideal.span {a}) ^ n) : Set S) =
        (fun x : S ↦ (↑((u ^ n)⁻¹) : R) * (x : R)) ⁻¹' (S : Set R) := by
      rw [Ideal.span_singleton_pow]
      ext x
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_preimage]
      constructor
      · rintro ⟨b, rfl⟩
        change (↑((u ^ n)⁻¹) : R) * ((u : R) ^ n * (b : R)) ∈ S
        rw [← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]
        exact b.property
      · intro hx
        refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
        change (x : R) = (u : R) ^ n * (↑((u ^ n)⁻¹) * (x : R))
        rw [← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
    rw [h]
    exact ho.preimage (continuous_const.mul continuous_subtype_val)
  · intro V hV
    rw [nhds_subtype] at hV
    obtain ⟨W, hW, hWV⟩ := mem_comap.mp hV
    obtain ⟨U, hU, hm⟩ := hb W hW
    obtain ⟨n, hn⟩ := hu.exists_pow_mem_of_mem_nhds hU
    refine ⟨n, ?_⟩
    rw [Ideal.span_singleton_pow]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact hWV (hm _ hn _ b.property)

end UniformTatePair

open UniformTatePair

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

/-- The uniform Tate pair given by a bounded, open and integrally closed subring of a complete
Hausdorff ring with a topologically nilpotent unit. -/
def HuberPair.ofBounded (ho : IsOpen (S : Set R)) (hi : IsIntegrallyClosedIn S R)
    (hb : IsBoundedSet R S) (hu : IsTopologicallyNilpotent (u : R)) : HuberPair where
  ring := CommRingCat.of R
  uniformSpace := ‹UniformSpace R›
  uniformAdd := ‹IsUniformAddGroup R›
  topologicalRing := ‹IsTopologicalRing R›
  complete := ‹CompleteSpace R›
  hausdorff := ‹T2Space R›
  definition := ringOfDefinition S u ho hi hb hu
  powerbounded := boundedPowers S
  powerbounded_mem := by exact boundedPowers_mem S u ho hb hu
  uniform := by exact UniformTatePair.uniform S u ho hi hb hu
  plus := S
  plus_open := ho
  plus_integral := hi
  plus_bound := by exact le_boundedPowers S
  parameter := u
  parameter_nilpotent := hu

omit [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R] [CompleteSpace R]
  [T2Space R] in
include hi in
private lemma UniformTatePair.pow_mem_iff {n : ℕ} (hn : 0 < n) (x : R) :
    x ^ n ∈ boundedPowers S ↔ x ∈ boundedPowers S := by
  refine ⟨?_, fun h ↦ (boundedPowers S).pow_mem h n⟩
  rintro ⟨a, ha⟩
  have ha' : (a : R) ∈ S := by simpa using ha 0
  refine ⟨a, fun k ↦ Subring.isIntegrallyClosedIn_iff.mp hi (IsIntegral.of_pow hn ?_)⟩
  have e : (a : R) ^ n = (a : R) ^ (n - 1) * (a : R) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [mul_pow, ← pow_mul, Nat.mul_comm k n, pow_mul, e, mul_assoc]
  exact isIntegral_algebraMap (x := (⟨_, S.mul_mem (S.pow_mem ha' _) (ha k)⟩ : S))

/-- A uniform Tate pair of characteristic `p` on whose ring the `p`th power map is surjective, as a
perfectoid pair. -/
def HuberPair.toCharPPerfectoidPair (P : HuberPair) (p : ℕ) [Fact p.Prime] [CharP P.ring p]
    (hs : Function.Surjective fun x : P.ring ↦ x ^ p) : CharPPerfectoidPair p where
  toHuberPair := P
  p_nilpotent := by
    rw [CharP.cast_eq_zero]
    exact IsTopologicallyNilpotent.zero
  pseudoUniformizer := P.parameter
  pseudoUniformizer_bound :=
    P.plus_bound (P.mem_plus_of_isTopologicallyNilpotent P.parameter_nilpotent)
  pseudoUniformizer_nilpotent := P.parameter_nilpotent
  pseudoUniformizer_divides := by
    have h : (p : P.powerbounded) = 0 := Subtype.ext (by
      rw [Subring.coe_natCast, Subring.coe_zero, CharP.cast_eq_zero])
    exact h.symm ▸ dvd_zero _
  frobenius_surjective := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, hy : y ^ p = x.val⟩ := hs x.val
    have h (z : P.ring) : z ∈ P.powerbounded ↔ z ∈ boundedPowers P.plus :=
      (P.powerbounded_mem z).trans (boundedPowers_mem P.plus P.parameter P.plus_open
        (fun U hU ↦ (P.uniform U hU).imp fun _ ⟨hV, hv⟩ ↦
          ⟨hV, fun v hv' s hs ↦ hv v hv' s (P.plus_bound hs)⟩) P.parameter_nilpotent z).symm
    have hy' : y ∈ P.powerbounded := by
      rw [h, ← UniformTatePair.pow_mem_iff P.plus P.plus_integral (Fact.out : p.Prime).pos, ← h,
        hy]
      exact x.2
    exact ⟨Ideal.Quotient.mk _ ⟨y, hy'⟩,
      (map_pow _ _ p).symm.trans (congrArg _ (Subtype.ext hy))⟩
  characteristic := ‹CharP P.ring p›

/-- The perfectoid pair of characteristic `p` given by a bounded, open and integrally closed subring
of a complete Hausdorff ring with a topologically nilpotent unit, when every element of the ring is
a `p`th power. -/
def CharPPerfectoidPair.ofBounded (ho : IsOpen (S : Set R)) (hi : IsIntegrallyClosedIn S R)
    (hb : IsBoundedSet R S) (hu : IsTopologicallyNilpotent (u : R))
    (p : ℕ) [Fact p.Prime] [CharP R p] (hs : Function.Surjective (fun x : R ↦ x ^ p)) :
    CharPPerfectoidPair p :=
  @HuberPair.toCharPPerfectoidPair (.ofBounded S u ho hi hb hu) p _ ‹CharP R p› hs

end MathlibExt.RingTheory.CompleteHuberPairModels

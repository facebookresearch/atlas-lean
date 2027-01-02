/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import MathlibExt.RingTheory.UniformTatePair

/-!
# Powerbounded and topologically nilpotent elements of complete uniform Tate Huber pairs

For a complete uniform Tate Huber pair `P` with ring `A`, powerbounded subring `A°` and plus ring
`A⁺` we record the elementary facts used in the theory of tilting:

* if a positive power of an element is powerbounded, then so is the element
  (`HuberPair.mem_powerbounded_of_pow_mem`);
* if `t` is a pseudouniformizer, that is, a topologically nilpotent unit, then the sets `tⁿA°` form
  a basis of neighbourhoods of zero (`HuberPair.isOpen_iff`), and `A°` is `t`-adically complete
  (`HuberPair.isAdicComplete_powerbounded`);
* morphisms of pairs preserve powerbounded elements (`RingMap.map_mem_powerbounded`).
-/

@[expose] public section

namespace MathlibExt.RingTheory.CompleteHuberPairModels

open Filter
open scoped Topology

/-- Let `R` be a monoid with zero with a topology for which the multiplication is continuous in each
argument, for example a topological ring. Let `t` be a topologically nilpotent element of `R`, let
`a` be an element of `R` and let `U` be a neighbourhood of zero. For all large `n`, the product
`tⁿ a` lies in `U`. This generalizes `HuberPair.eventually_pow_mul_mem`, which is the case where `R`
is the ring of a complete uniform Tate Huber pair and `U` is its plus ring. -/
theorem _root_.IsTopologicallyNilpotent.eventually_pow_mul_mem {R : Type*} [MonoidWithZero R]
    [TopologicalSpace R] [SeparatelyContinuousMul R] {t : R} (ht : IsTopologicallyNilpotent t)
    {U : Set R} (hU : U ∈ 𝓝 0) (a : R) : ∀ᶠ n in atTop, t ^ n * a ∈ U := by
  have h : Tendsto (fun n : ℕ => t ^ n * a) atTop (𝓝 (0 * a)) := Tendsto.mul_const a ht
  rw [zero_mul] at h
  exact h.eventually_mem hU

namespace HuberPair

variable {P : HuberPair}

/-- A pseudouniformizer of a complete uniform Tate Huber pair is a topologically nilpotent unit of
its ring. -/
structure IsPseudouniformizer (t : P.ring) : Prop where
  /-- A pseudouniformizer is a unit. -/
  isUnit : IsUnit t
  /-- A pseudouniformizer is topologically nilpotent. -/
  isTopologicallyNilpotent : IsTopologicallyNilpotent t

variable (P) in
/-- The powerbounded subring of a complete uniform Tate Huber pair is open. This is
`AddSubgroup.isOpen_mono` for the plus ring, which is open and lies in the powerbounded subring. -/
theorem isOpen_powerbounded : IsOpen (P.powerbounded : Set P.ring) :=
  AddSubgroup.isOpen_mono (H₁ := P.plus.toAddSubgroup) (H₂ := P.powerbounded.toAddSubgroup)
    P.plus_bound P.plus_open

variable (P) in
/-- The parameter of a complete uniform Tate Huber pair is a pseudouniformizer. -/
theorem isPseudouniformizer_parameter : IsPseudouniformizer (P.parameter : P.ring) :=
  ⟨P.parameter.isUnit, P.parameter_nilpotent⟩

/-- In a complete uniform Tate Huber pair, the product of a topologically nilpotent and a
powerbounded element is topologically nilpotent. -/
theorem isTopologicallyNilpotent_mul {t a : P.ring} (ht : IsTopologicallyNilpotent t)
    (ha : a ∈ P.powerbounded) : IsTopologicallyNilpotent (t * a) := by
  rw [IsTopologicallyNilpotent, tendsto_def]
  intro U hU
  obtain ⟨V, hV, h⟩ := (P.powerbounded_mem a).mp ha U hU
  filter_upwards [ht.eventually_mem hV] with n hn
  rw [Set.mem_preimage, mul_pow]
  exact h _ hn _ ⟨n, rfl⟩

/-- Let `t` be a topologically nilpotent element of a complete uniform Tate Huber pair and let `U`
be a neighbourhood of zero. For all large `n`, the products `tⁿ a` with `a` powerbounded lie in `U`.
-/
theorem eventually_forall_pow_mul_mem {t : P.ring} (ht : IsTopologicallyNilpotent t)
    {U : Set P.ring} (hU : U ∈ 𝓝 0) : ∀ᶠ n in atTop, ∀ a ∈ P.powerbounded, t ^ n * a ∈ U := by
  obtain ⟨V, hV, h⟩ := P.uniform U hU
  filter_upwards [ht.eventually_mem hV] with n hn a ha
  exact h _ hn a ha

/-- Let `s` be a unit of the ring of a complete uniform Tate Huber pair. If `s xⁿ` is powerbounded
for all `n`, then `x` is powerbounded. -/
theorem mem_powerbounded_of_forall_mul_pow_mem {s x : P.ring} (hs : IsUnit s)
    (h : ∀ n : ℕ, s * x ^ n ∈ P.powerbounded) : x ∈ P.powerbounded := by
  rw [P.powerbounded_mem]
  intro U hU
  obtain ⟨V, hV, hV'⟩ := P.uniform U hU
  obtain ⟨u, rfl⟩ := hs
  refine ⟨(fun y => y * (↑u⁻¹ : P.ring)) ⁻¹' V, ?_, ?_⟩
  · refine (continuous_mul_const _).continuousAt.preimage_mem_nhds ?_
    rwa [zero_mul]
  · rintro v hv _ ⟨n, rfl⟩
    have := hV' _ hv _ (h n)
    rwa [mul_assoc, Units.inv_mul_cancel_left] at this

/-- If a positive power of an element of a complete uniform Tate Huber pair is powerbounded, then so
is the element. -/
theorem mem_powerbounded_of_pow_mem {a : P.ring} {m : ℕ} (hm : m ≠ 0)
    (h : a ^ m ∈ P.powerbounded) : a ∈ P.powerbounded := by
  -- a power of the parameter brings `a ^ r` into the powerbounded subring for all `r < m`
  have hN : ∀ᶠ N in atTop, ∀ r ∈ Finset.range m,
      (P.parameter : P.ring) ^ N * a ^ r ∈ P.powerbounded := by
    rw [Filter.eventually_all_finset]
    intro r _
    exact P.parameter_nilpotent.eventually_pow_mul_mem
      (P.isOpen_powerbounded.mem_nhds (zero_mem _)) (a ^ r)
  obtain ⟨N, hN⟩ := hN.exists
  refine mem_powerbounded_of_forall_mul_pow_mem (P.parameter.isUnit.pow N) fun n => ?_
  rw [← Nat.mod_add_div n m, pow_add, pow_mul, ← mul_assoc]
  exact mul_mem (hN _ (Finset.mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hm))))
    (pow_mem h _)

/-- If a positive power of an element of a complete uniform Tate Huber pair is topologically
nilpotent, then so is the element. -/
theorem isTopologicallyNilpotent_of_pow {x : P.ring} {m : ℕ} (hm : m ≠ 0)
    (h : IsTopologicallyNilpotent (x ^ m)) : IsTopologicallyNilpotent x := by
  have hx : x ∈ P.powerbounded :=
    mem_powerbounded_of_pow_mem hm (P.plus_bound (P.mem_plus_of_isTopologicallyNilpotent h))
  rw [IsTopologicallyNilpotent, tendsto_def]
  intro U hU
  obtain ⟨N, hN⟩ := (eventually_forall_pow_mul_mem h hU).exists
  filter_upwards [eventually_ge_atTop (m * N)] with k hk
  have := hN _ (pow_mem hx (k - m * N))
  rwa [← pow_mul, ← pow_add, Nat.add_sub_cancel' hk] at this

/-- If a positive power of an element of a complete uniform Tate Huber pair is a pseudouniformizer,
then so is the element. -/
theorem IsPseudouniformizer.of_pow {x : P.ring} {m : ℕ} (hm : m ≠ 0)
    (h : IsPseudouniformizer (x ^ m)) : IsPseudouniformizer x :=
  ⟨(isUnit_pow_iff hm).mp h.isUnit, isTopologicallyNilpotent_of_pow hm h.isTopologicallyNilpotent⟩

/-- Let `t` be a pseudouniformizer of a complete uniform Tate Huber pair. A subset `V` of the ring
is open if and only if for each `z ∈ V` there is an `m` such that `z + tᵐ y` lies in `V` for all
powerbounded `y`. -/
theorem isOpen_iff {t : P.ring} (ht : IsPseudouniformizer t) {V : Set P.ring} :
    IsOpen V ↔ ∀ z ∈ V, ∃ m : ℕ, ∀ y ∈ P.powerbounded, z + t ^ m * y ∈ V := by
  constructor
  · intro hV z hz
    have h : (fun y => z + y) ⁻¹' V ∈ 𝓝 (0 : P.ring) :=
      (continuous_const_add z).continuousAt.preimage_mem_nhds
        (hV.mem_nhds (by rwa [add_zero]))
    exact (eventually_forall_pow_mul_mem ht.isTopologicallyNilpotent h).exists
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨m, hm⟩ := h z hz
    obtain ⟨u, rfl⟩ := ht.isUnit
    refine ⟨(fun x => (↑(u ^ m)⁻¹ : P.ring) * (x - z)) ⁻¹' P.powerbounded, fun x hx => ?_,
      P.isOpen_powerbounded.preimage (by fun_prop), ?_⟩
    · have := hm _ hx
      rwa [← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left, add_sub_cancel] at this
    · simp [zero_mem]

/-- The powerbounded subring of a complete uniform Tate Huber pair is `t`-adically complete for
every pseudouniformizer `t`. -/
theorem isAdicComplete_powerbounded {t : P.powerbounded}
    (ht : IsPseudouniformizer (t : P.ring)) :
    IsAdicComplete (Ideal.span {t}) P.powerbounded where
  haus' x hx := by
    by_contra hne
    have hne' : (x : P.ring) ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨n, hn⟩ := (eventually_forall_pow_mul_mem ht.isTopologicallyNilpotent
      (isOpen_compl_singleton.mem_nhds hne'.symm)).exists
    have h := hx n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    exact hn c c.2 (by rw [hc]; rfl)
  prec' f hf := by
    have hf' : ∀ {m n}, m ≤ n → ∃ c ∈ P.powerbounded,
        (f n : P.ring) - f m = (t : P.ring) ^ m * c := fun {m n} hmn => by
      have h := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      refine ⟨-c, neg_mem c.2, ?_⟩
      have := congrArg (Subtype.val : P.powerbounded → P.ring) hc
      push_cast at this
      linear_combination -this
    have hc : CauchySeq fun n => (f n : P.ring) := by
      rw [cauchySeq_iff]
      intro V hV
      rw [uniformity_eq_comap_nhds_zero, mem_comap] at hV
      obtain ⟨U, hU, hUV⟩ := hV
      obtain ⟨N, hN⟩ :=
        (eventually_forall_pow_mul_mem ht.isTopologicallyNilpotent hU).exists
      refine ⟨N, fun k hk l hl => hUV ?_⟩
      obtain ⟨c, hc, hc'⟩ := hf' hk
      obtain ⟨d, hd, hd'⟩ := hf' hl
      have := hN _ (sub_mem hd hc)
      rwa [mul_sub, ← hc', ← hd', sub_sub_sub_cancel_right] at this
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hclosed : IsClosed (P.powerbounded : Set P.ring) :=
      AddSubgroup.isClosed_of_isOpen P.powerbounded.toAddSubgroup P.isOpen_powerbounded
    obtain ⟨u, hu⟩ := ht.isUnit
    have hlim : ∀ m, ∃ c ∈ P.powerbounded, L - f m = (t : P.ring) ^ m * c := fun m => by
      refine ⟨(↑(u ^ m)⁻¹ : P.ring) * (L - f m), ?_, ?_⟩
      · refine hclosed.mem_of_tendsto ((hL.sub_const _).const_mul _) ?_
        filter_upwards [eventually_ge_atTop m] with n hn
        obtain ⟨c, hc, hc'⟩ := hf' hn
        rwa [hc', ← hu, ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]
      · rw [← hu, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
    have hL' : L ∈ P.powerbounded := by
      obtain ⟨c, hc, h⟩ := hlim 0
      rw [pow_zero, one_mul, sub_eq_iff_eq_add] at h
      rw [h]
      exact add_mem hc (f 0).2
    refine ⟨⟨L, hL'⟩, fun m => ?_⟩
    obtain ⟨c, hc, h⟩ := hlim m
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    refine ⟨-⟨c, hc⟩, Subtype.ext ?_⟩
    push_cast
    linear_combination -h

/-- The ring of a complete uniform Tate Huber pair is the localization of each of its open subrings
`A₀` at each pseudouniformizer that lies in `A₀`. -/
theorem isLocalization_away_of_isOpen {A₀ : Subring P.ring} (hA₀ : IsOpen (A₀ : Set P.ring))
    {t : A₀} (ht : IsPseudouniformizer (t : P.ring)) : IsLocalization.Away t P.ring where
  map_units := by
    rintro ⟨_, n, rfl⟩
    exact ht.isUnit.pow n
  surj z := by
    obtain ⟨n, hn⟩ := (ht.isTopologicallyNilpotent.eventually_pow_mul_mem
      (hA₀.mem_nhds (zero_mem _)) z).exists
    exact ⟨⟨⟨_, hn⟩, ⟨t ^ n, n, rfl⟩⟩, mul_comm _ _⟩
  exists_of_eq h := ⟨1, by rw [Subtype.ext h]⟩

end HuberPair

/-- Morphisms of complete uniform Tate Huber pairs preserve powerbounded elements. -/
theorem RingMap.map_mem_powerbounded {P Q : HuberPair} (f : RingMap P Q) {a : P.ring}
    (ha : a ∈ P.powerbounded) : f.hom a ∈ Q.powerbounded := by
  have h : f.hom ⁻¹' Q.powerbounded ∈ 𝓝 (0 : P.ring) :=
    f.continuous.continuousAt.preimage_mem_nhds
      (Q.isOpen_powerbounded.mem_nhds (by rw [map_zero]; exact zero_mem _))
  obtain ⟨k, hk⟩ := (HuberPair.eventually_forall_pow_mul_mem P.parameter_nilpotent h).exists
  refine HuberPair.mem_powerbounded_of_forall_mul_pow_mem
    ((P.parameter.isUnit.pow k).map f.hom) fun n => ?_
  rw [← map_pow, ← map_mul]
  exact hk _ (pow_mem ha n)

/-- The restriction of a morphism of complete uniform Tate Huber pairs to the powerbounded
subrings. -/
def RingMap.powerboundedMap {P Q : HuberPair} (f : RingMap P Q) :
    P.powerbounded →+* Q.powerbounded :=
  f.hom.restrict _ _ fun _ => f.map_mem_powerbounded

/-- The restriction of a morphism of complete uniform Tate Huber pairs to the powerbounded subrings
has the values of the morphism. This is `RingHom.coe_restrict_apply` for the underlying ring
homomorphism. -/
theorem RingMap.coe_powerboundedMap {P Q : HuberPair} (f : RingMap P Q) (a : P.powerbounded) :
    (f.powerboundedMap a : Q.ring) = f.hom a :=
  RingHom.coe_restrict_apply f.hom _ _ (fun _ => f.map_mem_powerbounded) a

/-- Morphisms of complete uniform Tate Huber pairs preserve pseudouniformizers. -/
theorem HuberPair.IsPseudouniformizer.map {P Q : HuberPair} {t : P.ring}
    (ht : IsPseudouniformizer t) (f : RingMap P Q) : IsPseudouniformizer (f.hom t) :=
  ⟨ht.isUnit.map f.hom, ht.isTopologicallyNilpotent.map f.continuous⟩

end MathlibExt.RingTheory.CompleteHuberPairModels

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import MathlibExt.RingTheory.CompleteHuberPairModels

/-!
# Pointwise criteria on the adic spectrum of a complete uniform Tate Huber pair

For a complete uniform Tate Huber pair `C`, an element is a unit exactly when it vanishes at no
point of `Spa C`, and it lies in the plus subring exactly when it is bounded by `1` at every point
of `Spa C`.
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.CompleteHuberPairModels

open TopologicalSpace Filter MathlibExt.AlgebraicGeometry.AffineAdicSpectra
open scoped Topology

namespace Internal.HuberPair

variable (C : HuberPair)

/-- The subring of power-bounded elements is open. -/
theorem isOpen_powerbounded : IsOpen (C.powerbounded : Set C.ring) :=
  AddSubgroup.isOpen_mono (H₁ := C.plus.toAddSubgroup) (H₂ := C.powerbounded.toAddSubgroup)
    C.plus_bound C.plus_open

variable {C}

/-- Some power of a topologically nilpotent `π` multiplies `x` into `U ∈ 𝓝 0`. -/
theorem exists_pow_mul_mem_nhds {π : C.ring} (hπ : IsTopologicallyNilpotent π) (x : C.ring)
    {U : Set C.ring} (hU : U ∈ 𝓝 0) : ∃ n, π ^ n * x ∈ U := by
  have h : Tendsto (fun n ↦ π ^ n * x) atTop (𝓝 (0 * x)) :=
    Tendsto.mul_const x hπ
  rw [zero_mul] at h
  exact (h.eventually hU).exists

/-- If `π` is topologically nilpotent, `π ^ n * x` is power-bounded for some `n`. -/
theorem exists_pow_mul_mem_powerbounded {π : C.ring} (hπ : IsTopologicallyNilpotent π)
    (x : C.ring) : ∃ n, π ^ n * x ∈ C.powerbounded :=
  exists_pow_mul_mem_nhds hπ x ((isOpen_powerbounded C).mem_nhds C.powerbounded.zero_mem)

/-- If `π` is topologically nilpotent, `π ^ n * x` lies in the plus subring for some `n`. -/
theorem exists_pow_mul_mem_plus {π : C.ring} (hπ : IsTopologicallyNilpotent π)
    (x : C.ring) : ∃ n, π ^ n * x ∈ C.plus :=
  exists_pow_mul_mem_nhds hπ x (C.plus_open.mem_nhds C.plus.zero_mem)

/-- Some power of a topologically nilpotent `π` multiplies `C.powerbounded` into `U ∈ 𝓝 0`. -/
theorem exists_pow_mul_subset {π : C.ring} (hπ : IsTopologicallyNilpotent π)
    {U : Set C.ring} (hU : U ∈ 𝓝 0) : ∃ n, ∀ y ∈ C.powerbounded, π ^ n * y ∈ U := by
  obtain ⟨V, hV, h⟩ := C.uniform U hU
  obtain ⟨n, hn⟩ := (Tendsto.eventually hπ hV).exists
  exact ⟨n, fun y hy ↦ h _ hn y hy⟩

/-- An element with a positive power in the plus subring lies in the plus subring. -/
private theorem mem_plus_of_pow_mem {x : C.ring} {n : ℕ} (hn : 0 < n) (hx : x ^ n ∈ C.plus) :
    x ∈ C.plus := by
  have hint : IsIntegral C.plus x := by
    refine ⟨Polynomial.X ^ n - Polynomial.C ⟨x ^ n, hx⟩, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_self _
  have := C.plus_integral
  obtain ⟨y, hy⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := C.plus) (A := C.ring)).mp hint
  rw [← hy]
  exact y.2

/-- Topologically nilpotent elements lie in the plus subring. -/
theorem mem_plus_of_isTopologicallyNilpotent {x : C.ring} (hx : IsTopologicallyNilpotent x) :
    x ∈ C.plus := by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_plus hx x
  exact mem_plus_of_pow_mem n.succ_pos (by rw [pow_succ]; exact hn)

/-- An element with a positive power in the power-bounded subring lies in it. -/
theorem mem_powerbounded_of_pow_mem {x : C.ring} {n : ℕ} (hn : 0 < n)
    (hx : x ^ n ∈ C.powerbounded) : x ∈ C.powerbounded := by
  rw [C.powerbounded_mem] at hx ⊢
  intro U hU
  have hr : ∀ r : ℕ, ∃ V ∈ 𝓝 (0 : C.ring), ∀ v ∈ V, ∀ k : ℕ, x ^ r * (v * (x ^ n) ^ k) ∈ U := by
    intro r
    have hc : Tendsto (fun y : C.ring ↦ x ^ r * y) (𝓝 0) (𝓝 (x ^ r * 0)) :=
      (continuous_const_mul (x ^ r)).tendsto 0
    rw [mul_zero] at hc
    obtain ⟨V, hV, h⟩ := hx _ (hc hU)
    exact ⟨V, hV, fun v hv k ↦ h v hv _ ⟨k, rfl⟩⟩
  choose V hV h using hr
  refine ⟨⋂ r ∈ Finset.range n, V r, (Filter.biInter_finset_mem _).mpr fun r _ ↦ hV r, ?_⟩
  rintro v hv _ ⟨k, rfl⟩
  have hk := h (k % n) v (by
    simp only [Set.mem_iInter, Finset.mem_range] at hv
    exact hv _ (Nat.mod_lt _ hn)) (k / n)
  convert hk using 1
  change v * x ^ k = _
  conv_lhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul]
  ring

/-- Topologically nilpotent elements are power-bounded. -/
theorem mem_powerbounded_of_isTopologicallyNilpotent {x : C.ring}
    (hx : IsTopologicallyNilpotent x) : x ∈ C.powerbounded :=
  C.plus_bound (mem_plus_of_isTopologicallyNilpotent hx)

/-- A topologically nilpotent element times a power-bounded one is topologically nilpotent. -/
theorem isTopologicallyNilpotent_mul {x y : C.ring} (hx : IsTopologicallyNilpotent x)
    (hy : y ∈ C.powerbounded) : IsTopologicallyNilpotent (x * y) := by
  rw [IsTopologicallyNilpotent, tendsto_def]
  intro U hU
  obtain ⟨V, hV, h⟩ := C.uniform U hU
  filter_upwards [Tendsto.eventually hx hV] with n hn
  change (x * y) ^ n ∈ U
  rw [mul_pow]
  exact h _ hn _ (pow_mem hy n)

/-- An element with a topologically nilpotent positive power is topologically nilpotent. -/
theorem isTopologicallyNilpotent_of_pow {x : C.ring} {k : ℕ} (hk : 0 < k)
    (hx : IsTopologicallyNilpotent (x ^ k)) : IsTopologicallyNilpotent x := by
  have hx' : x ∈ C.powerbounded :=
    mem_powerbounded_of_pow_mem hk (mem_powerbounded_of_isTopologicallyNilpotent hx)
  rw [IsTopologicallyNilpotent, tendsto_def]
  intro U hU
  obtain ⟨V, hV, h⟩ := C.uniform U hU
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (Tendsto.eventually hx hV)
  filter_upwards [eventually_ge_atTop (k * Q)] with n hn
  change x ^ n ∈ U
  rw [← Nat.div_add_mod n k, pow_add, pow_mul]
  exact h _ (hQ _ ((Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm]))) _ (pow_mem hx' _)

/-- If `u` is a unit and all `u * x ^ k` are power-bounded, then `x` is power-bounded. -/
theorem mem_powerbounded_of_forall_mul_pow {u : C.ring} (hu : IsUnit u) {x : C.ring}
    (hk : ∀ k, u * x ^ k ∈ C.powerbounded) : x ∈ C.powerbounded := by
  obtain ⟨u, rfl⟩ := hu
  rw [C.powerbounded_mem]
  intro U hU
  obtain ⟨V, hV, h⟩ := C.uniform U hU
  refine ⟨(fun y ↦ y * ((u⁻¹ : C.ringˣ) : C.ring)) ⁻¹' V, ?_, ?_⟩
  · refine (continuous_mul_const _).continuousAt.preimage_mem_nhds ?_
    rwa [zero_mul]
  · rintro v hv _ ⟨k, rfl⟩
    have := h _ hv _ (hk k)
    rwa [mul_assoc, Units.inv_mul_cancel_left] at this

/-- If `t n * x` is power-bounded for power-bounded `p ^ n`-th roots `t n` of a unit, so is `x`. -/
theorem mem_powerbounded_of_forall_root {p : ℕ} (hp : 1 < p) {t : ℕ → C.ring} {u : C.ring}
    (hu : IsUnit u) (ht : ∀ n, t n ^ p ^ n = u) (htb : ∀ n, t n ∈ C.powerbounded) {x : C.ring}
    (hx : ∀ n, t n * x ∈ C.powerbounded) : x ∈ C.powerbounded := by
  refine mem_powerbounded_of_forall_mul_pow hu fun k ↦ ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_pow_self hp : k < p ^ k).le
  have : u * x ^ k = t k ^ j * (t k * x) ^ k := by
    rw [← ht k, hj, pow_add, mul_pow]; ring
  rw [this]
  exact mul_mem (pow_mem (htb k) j) (pow_mem (hx k) k)

variable (C) in
/-- A complete uniform Tate Huber pair has a reduced ring. -/
theorem isReduced : IsReduced C.ring where
  eq_zero x := by
    rintro ⟨n, hn⟩
    by_contra hx
    have hU : ({x}ᶜ : Set C.ring) ∈ 𝓝 0 :=
      isOpen_compl_singleton.mem_nhds (by simpa using Ne.symm hx)
    obtain ⟨m, hm⟩ := exists_pow_mul_subset C.parameter_nilpotent hU
    refine hm (((C.parameter⁻¹ : C.ringˣ) : C.ring) ^ m * x) ?_ ?_
    · refine mem_powerbounded_of_pow_mem n.succ_pos ?_
      rw [mul_pow, pow_succ x, hn, zero_mul, mul_zero]
      exact C.powerbounded.zero_mem
    · rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      rfl

/-- In a complete uniform Tate Huber pair, a closed subring of the power-bounded elements which
contains a topologically nilpotent unit `π` and all power-bounded elements whose product with `π` it
contains is `π`-adically complete. -/
private theorem isAdicComplete_subring (S : Subring C.ring) (hS : IsClosed (S : Set C.ring))
    (hle : S ≤ C.powerbounded) (π : S) (hu : IsUnit (π : C.ring))
    (hn : IsTopologicallyNilpotent (π : C.ring))
    (hdiv : ∀ x ∈ C.powerbounded, (π : C.ring) * x ∈ S → x ∈ S) :
    IsAdicComplete (Ideal.span {π}) S := by
  obtain ⟨u, hu⟩ := hu
  have hdiv' : ∀ n : ℕ, ∀ x ∈ C.powerbounded, (π : C.ring) ^ n * x ∈ S → x ∈ S := by
    intro n
    induction n with
    | zero => intro x _ h; simpa using h
    | succ n ih =>
      intro x hx h
      refine ih x hx (hdiv _ (mul_mem (pow_mem (hle π.2) n) hx) ?_)
      rwa [← mul_assoc, ← pow_succ']
  have hmem : ∀ (n : ℕ) (x : S), x ∈ Ideal.span {π} ^ n ↔
      ((u⁻¹ : C.ringˣ) : C.ring) ^ n * x ∈ C.powerbounded := by
    intro n x
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      have : ((u⁻¹ : C.ringˣ) : C.ring) ^ n * ((π ^ n * y : S) : C.ring) = y := by
        push_cast
        rw [← hu, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
      rw [this]
      exact hle y.2
    · intro h
      have h2 : (π : C.ring) ^ n * (((u⁻¹ : C.ringˣ) : C.ring) ^ n * x) = x := by
        rw [← hu, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      refine ⟨⟨_, hdiv' n _ h (by rw [h2]; exact x.2)⟩, ?_⟩
      apply Subtype.ext
      push_cast
      exact h2.symm
  have hadic : IsAdic (Ideal.span {π}) := by
    rw [isAdic_iff]
    constructor
    · intro n
      have : ((Ideal.span {π} ^ n : Ideal S) : Set S) =
          (fun x : S ↦ ((u⁻¹ : C.ringˣ) : C.ring) ^ n * x) ⁻¹' (C.powerbounded : Set C.ring) := by
        ext x
        exact hmem n x
      rw [this]
      exact (isOpen_powerbounded C).preimage ((continuous_const_mul _).comp continuous_subtype_val)
    · intro s hs
      rw [nhds_subtype_eq_comap, mem_comap] at hs
      obtain ⟨U, hU, hUs⟩ := hs
      obtain ⟨n, h⟩ := exists_pow_mul_subset hn (by simpa using hU)
      refine ⟨n, fun x hx ↦ hUs ?_⟩
      rw [Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      exact h _ (hle y.2)
  have : IsUniformAddGroup S := inferInstanceAs (IsUniformAddGroup S.toAddSubgroup)
  exact hadic.isAdicComplete_iff.mpr ⟨hS.completeSpace_coe, inferInstance⟩

private theorem isClosed_powerbounded : IsClosed (C.powerbounded : Set C.ring) :=
  AddSubgroup.isClosed_of_isOpen C.powerbounded.toAddSubgroup (isOpen_powerbounded C)

/-- The power-bounded subring is complete for each topologically nilpotent unit `π` in it. -/
theorem isAdicComplete_powerbounded (π : C.powerbounded) (hu : IsUnit (π : C.ring))
    (hn : IsTopologicallyNilpotent (π : C.ring)) :
    IsAdicComplete (Ideal.span {π}) C.powerbounded :=
  isAdicComplete_subring C.powerbounded isClosed_powerbounded le_rfl π hu hn fun _ hx _ ↦ hx

variable (C) in
/-- There is a topologically nilpotent unit in the plus subring. -/
private theorem exists_unit_mem_plus :
    ∃ π : C.ringˣ, (π : C.ring) ∈ C.plus ∧ IsTopologicallyNilpotent (π : C.ring) :=
  ⟨C.parameter, mem_plus_of_isTopologicallyNilpotent C.parameter_nilpotent, C.parameter_nilpotent⟩

/-- In a complete uniform Tate Huber pair, `1 - x` is a unit for every topologically nilpotent
`x`. -/
private theorem isUnit_one_sub {x : C.ring} (hx : IsTopologicallyNilpotent x) : IsUnit (1 - x) := by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_powerbounded hx
    ((C.parameter⁻¹ : C.ringˣ) : C.ring)
  have : IsAdicComplete (Ideal.span {(⟨C.parameter, mem_powerbounded_of_isTopologicallyNilpotent
      C.parameter_nilpotent⟩ : C.powerbounded)}) C.powerbounded :=
    isAdicComplete_powerbounded _ C.parameter.isUnit C.parameter_nilpotent
  -- a power of `x` is divisible by the parameter
  have hxn : (⟨x, mem_powerbounded_of_isTopologicallyNilpotent hx⟩ : C.powerbounded) ^ n ∈
      Ideal.span {(⟨C.parameter, mem_powerbounded_of_isTopologicallyNilpotent
        C.parameter_nilpotent⟩ : C.powerbounded)} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨_, hn⟩, Subtype.ext ?_⟩
    push_cast
    rw [mul_left_comm, Units.mul_inv, mul_one]
  have h1 : IsUnit (1 - (⟨x, mem_powerbounded_of_isTopologicallyNilpotent hx⟩ :
      C.powerbounded) ^ n) := by
    have := IsAdicComplete.le_jacobson (Ideal.span {(⟨C.parameter,
      mem_powerbounded_of_isTopologicallyNilpotent C.parameter_nilpotent⟩ : C.powerbounded)}) hxn
    rw [Ring.mem_jacobson_iff] at this
    have h := this (-1)
    rwa [mul_neg, mul_one, neg_add_eq_sub] at h
  have h2 : (1 : C.powerbounded) - ⟨x, mem_powerbounded_of_isTopologicallyNilpotent hx⟩ ∣
      1 - (⟨x, mem_powerbounded_of_isTopologicallyNilpotent hx⟩ : C.powerbounded) ^ n := by
    simpa using sub_dvd_pow_sub_pow (1 : C.powerbounded)
      ⟨x, mem_powerbounded_of_isTopologicallyNilpotent hx⟩ n
  simpa using (isUnit_of_dvd_unit h2 h1).map C.powerbounded.subtype

section Point

variable {K : Type*} [Field K] (φ : C.ring →+* K) (V : ValuationSubring K) (π : C.ringˣ)

/-- The elements whose value is smaller than every power of the value of `π`. -/
private def IsInfinitesimal (a : C.ring) : Prop :=
  ∀ n : ℕ, V.valuation (φ a) < V.valuation (φ π) ^ n

variable {φ V π}

private theorem isInfinitesimal_of_le {a b : C.ring} (h : V.valuation (φ a) ≤ V.valuation (φ b))
    (hb : IsInfinitesimal φ V π b) : IsInfinitesimal φ V π a :=
  fun n ↦ h.trans_lt (hb n)

variable (hplus : ∀ a ∈ C.plus, φ a ∈ V) (hπ : V.valuation (φ π) < 1)
  (hn : IsTopologicallyNilpotent (π : C.ring))

private theorem valuation_unit_pos : 0 < V.valuation (φ π) := by
  rw [zero_lt_iff, Ne, map_eq_zero]
  exact (π.isUnit.map φ).ne_zero

include hplus hn in
private theorem exists_pow_mul_valuation_le (x : C.ring) :
    ∃ n : ℕ, V.valuation (φ π) ^ n * V.valuation (φ x) ≤ 1 := by
  obtain ⟨n, h⟩ := exists_pow_mul_mem_plus hn x
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, V.valuation_le_one_iff]
  exact hplus _ h

include hplus hn in
private theorem isInfinitesimal_mul {a : C.ring} (ha : IsInfinitesimal φ V π a) (b : C.ring) :
    IsInfinitesimal φ V π (a * b) := by
  intro n
  obtain ⟨m, hm⟩ := exists_pow_mul_valuation_le hplus hn b
  have h0 : 0 < V.valuation (φ π) ^ m := pow_pos valuation_unit_pos m
  rw [← mul_lt_mul_iff_right₀ h0, map_mul, map_mul]
  calc V.valuation (φ π) ^ m * (V.valuation (φ a) * V.valuation (φ b))
      = V.valuation (φ a) * (V.valuation (φ π) ^ m * V.valuation (φ b)) := by
        rw [mul_left_comm]
    _ ≤ V.valuation (φ a) * 1 := mul_le_mul_right hm _
    _ = V.valuation (φ a) := mul_one _
    _ < V.valuation (φ π) ^ (m + n) := ha _
    _ = _ := pow_add _ _ _

private theorem isInfinitesimal_or_of_mul {a b : C.ring} (h : IsInfinitesimal φ V π (a * b)) :
    IsInfinitesimal φ V π a ∨ IsInfinitesimal φ V π b := by
  by_contra hc
  rw [not_or, IsInfinitesimal, IsInfinitesimal] at hc
  push Not at hc
  obtain ⟨⟨m, hm⟩, ⟨n, hn'⟩⟩ := hc
  have := h (m + n)
  rw [map_mul, map_mul, pow_add] at this
  exact absurd (mul_le_mul' hm hn') (not_le.mpr this)

/-- The valuation relation on `C.ring` attached to a ring homomorphism to a field with a valuation
subring which contains the image of the plus subring, and to a topologically nilpotent unit: `a` is
at most `b` when the value of `a` is at most that of `b` or smaller than every power of the value of
the unit. -/
@[instance_reducible]
private def pointRelation : ValuativeRel C.ring where
  vle a b := V.valuation (φ a) ≤ V.valuation (φ b) ∨ IsInfinitesimal φ V π a
  vle_total a b := by
    rcases le_total (V.valuation (φ a)) (V.valuation (φ b)) with h | h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
  vle_trans := by
    rintro z y x (h1 | h1) (h2 | h2)
    · exact .inl (h1.trans h2)
    · exact .inr (isInfinitesimal_of_le h1 h2)
    · exact .inr h1
    · exact .inr h1
  vle_add := by
    intro x y z hx hy
    rcases le_total (V.valuation (φ x)) (V.valuation (φ y)) with h | h
    · have h' : V.valuation (φ (x + y)) ≤ V.valuation (φ y) := by
        rw [map_add]; exact V.valuation.map_add_le h le_rfl
      rcases hy with hy | hy
      · exact .inl (h'.trans hy)
      · exact .inr (isInfinitesimal_of_le h' hy)
    · have h' : V.valuation (φ (x + y)) ≤ V.valuation (φ x) := by
        rw [map_add]; exact V.valuation.map_add_le le_rfl h
      rcases hx with hx | hx
      · exact .inl (h'.trans hx)
      · exact .inr (isInfinitesimal_of_le h' hx)
  mul_vle_mul_left := by
    rintro x y (h | h) z
    · refine .inl ?_
      rw [map_mul, map_mul, map_mul, map_mul]
      exact mul_le_mul_left h _
    · exact .inr (isInfinitesimal_mul hplus hn h z)
  vle_mul_cancel := by
    intro x y z hz h
    rw [not_or] at hz
    rcases h with h | h
    · refine .inl ?_
      have h0 : 0 < V.valuation (φ z) := by
        rw [zero_lt_iff]
        intro h0
        exact hz.1 (by rw [h0]; exact zero_le)
      rw [map_mul, map_mul, map_mul, map_mul] at h
      exact (mul_le_mul_iff_left₀ h0).mp h
    · exact .inr ((isInfinitesimal_or_of_mul h).resolve_right hz.2)
  not_vle_one_zero := by
    rintro (h | h)
    · rw [map_one, map_one, map_zero, map_zero] at h
      exact absurd h (not_le.mpr zero_lt_one)
    · have := h 0
      rw [map_one, map_one, pow_zero] at this
      exact lt_irrefl _ this
  vle_mul_comm := by
    intro x y
    exact .inl (by rw [mul_comm])

/-- The point of the adic spectrum attached to such data when the maximal ideal of the valuation
subring contains the image of the unit. -/
private def point : C.Space where
  val := ⟨pointRelation hplus hn⟩
  property := by
    constructor
    · intro b
      by_cases hb : IsInfinitesimal φ V π b
      · have hset : {a : C.ring | ¬ (V.valuation (φ b) ≤ V.valuation (φ a) ∨
            IsInfinitesimal φ V π b)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun a h ↦ h (.inr hb)
        change IsOpen {a : C.ring | ¬ (V.valuation (φ b) ≤ V.valuation (φ a) ∨
            IsInfinitesimal φ V π b)}
        rw [hset]
        exact isOpen_empty
      · have hset : {a : C.ring | ¬ (V.valuation (φ b) ≤ V.valuation (φ a) ∨
            IsInfinitesimal φ V π b)} =
            ((V.valuation.comap φ).ltAddSubgroup (Units.mk0 (V.valuation (φ b)) (by
              intro h0
              refine hb fun n ↦ ?_
              rw [h0]
              exact pow_pos valuation_unit_pos n)) : Set C.ring) := by
          ext a
          simp only [Set.mem_ofPred_eq, or_iff_left hb, not_le, SetLike.mem_coe,
            Valuation.mem_ltAddSubgroup_iff, Units.val_mk0, Valuation.comap_apply]
        change IsOpen {a : C.ring | ¬ (V.valuation (φ b) ≤ V.valuation (φ a) ∨
            IsInfinitesimal φ V π b)}
        rw [hset]
        rw [IsInfinitesimal] at hb
        push Not at hb
        obtain ⟨n, hb⟩ := hb
        apply AddSubgroup.isOpen_of_mem_nhds _ (g := 0)
        have hopen : IsOpen ((fun x : C.ring ↦ ((π⁻¹ : C.ringˣ) : C.ring) ^ (n + 1) * x) ⁻¹'
            (C.plus : Set C.ring)) := C.plus_open.preimage (continuous_const_mul _)
        refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) ?_
        intro a ha
        have ha' : V.valuation (φ (((π⁻¹ : C.ringˣ) : C.ring) ^ (n + 1) * a)) ≤ 1 := by
          rw [V.valuation_le_one_iff]
          exact hplus _ ha
        have ha2 : a = (π : C.ring) ^ (n + 1) * (((π⁻¹ : C.ringˣ) : C.ring) ^ (n + 1) * a) := by
          rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
        rw [SetLike.mem_coe, Valuation.mem_ltAddSubgroup_iff, Units.val_mk0, Valuation.comap_apply,
          ha2, map_mul, map_mul, map_pow, map_pow]
        calc V.valuation (φ π) ^ (n + 1) *
              V.valuation (φ (((π⁻¹ : C.ringˣ) : C.ring) ^ (n + 1) * a))
            ≤ V.valuation (φ π) ^ (n + 1) * 1 := mul_le_mul_right ha' _
          _ = V.valuation (φ π) ^ (n + 1) := mul_one _
          _ < V.valuation (φ π) ^ n :=
            pow_lt_pow_right_of_lt_one₀ valuation_unit_pos hπ n.lt_succ_self
          _ ≤ V.valuation (φ b) := hb
    · intro a ha
      refine .inl ?_
      rw [map_one, map_one, V.valuation_le_one_iff]
      exact hplus a ha

private theorem point_vle_iff (a b : C.ring) : (point hplus hπ hn).1.relation.vle a b ↔
    V.valuation (φ a) ≤ V.valuation (φ b) ∨ IsInfinitesimal φ V π a := Iff.rfl

end Point

end Internal.HuberPair

namespace HuberPair

open Internal.HuberPair

variable {C : HuberPair}

/-- **Unit criterion.** An element of a complete uniform Tate Huber pair is a unit exactly when it
vanishes at no point of the adic spectrum. -/
theorem isUnit_iff_forall_not_vle_zero {s : C.ring} :
    IsUnit s ↔ ∀ v : C.Space, ¬ v.1.relation.vle s 0 := by
  constructor
  · rintro ⟨u, rfl⟩ v h
    have := v.1.relation.mul_vle_mul_left h ((u⁻¹ : C.ringˣ) : C.ring)
    rw [Units.mul_inv, zero_mul] at this
    exact v.1.relation.not_vle_one_zero this
  · intro h
    by_contra hs
    obtain ⟨m, hm, hsm⟩ := exists_max_ideal_of_mem_nonunits hs
    let φ := Ideal.Quotient.mk m
    let : Field (C.ring ⧸ m) := Ideal.Quotient.field m
    obtain ⟨π, hπ, hn⟩ := exists_unit_mem_plus C
    -- the image of `π` generates a proper ideal of the image of the plus subring
    let A : Subring (C.ring ⧸ m) := C.plus.map φ
    let πA : A := ⟨φ π, π, hπ, rfl⟩
    have hI : Ideal.span {πA} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]
      intro hu
      obtain ⟨⟨_, r, hr, rfl⟩, hr'⟩ := hu.exists_right_inv
      have h1 : φ ((π : C.ring) * r) = 1 := congrArg Subtype.val hr'
      have h2 : 1 - (π : C.ring) * r ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
        change 1 - φ _ = 0
        rw [h1, sub_self]
      exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ h2
        (isUnit_one_sub (isTopologicallyNilpotent_mul hn (C.plus_bound hr))))
    obtain ⟨V, hV, hV'⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hplus : ∀ a ∈ C.plus, φ a ∈ V := fun a ha ↦ hV ⟨a, ha, rfl⟩
    have hlt : V.valuation (φ π) < 1 :=
      (ValuationSubring.mem_nonunits_iff _).mp
        (hV' ⟨πA, Ideal.mem_span_singleton_self _, rfl⟩)
    refine h (point (φ := φ) hplus hlt hn) (.inl ?_)
    have : φ s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsm
    rw [this, map_zero φ]

/-- **Plus criterion.** An element of a complete uniform Tate Huber pair lies in the plus subring
exactly when its value is at most `1` at every point of the adic spectrum. -/
theorem mem_plus_iff_forall_vle_one {c : C.ring} :
    c ∈ C.plus ↔ ∀ v : C.Space, v.1.relation.vle c 1 := by
  constructor
  · exact fun hc v ↦ v.2.2 c hc
  · intro h
    by_contra hc
    let L := Localization.Away c
    let i : C.ring →+* L := algebraMap C.ring L
    let d : L := IsLocalization.Away.invSelf c
    have hd : i c * d = 1 := IsLocalization.Away.mul_invSelf c
    -- the subring generated by the plus subring and the inverse of `c`
    let S : Subalgebra C.plus L := Algebra.adjoin C.plus {d}
    let dS : S := ⟨d, Algebra.self_mem_adjoin_singleton _ _⟩
    have hdS : ¬ IsUnit dS := by
      intro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have hy1 : d * (y : L) = 1 := congrArg Subtype.val hy
      have hy2 : (y : L) = i c := by
        calc (y : L) = i c * d * y := by rw [hd, one_mul]
          _ = i c := by rw [mul_assoc, hy1, mul_one]
      -- so `c` is integral over the plus subring
      have hmem : i c ∈ Algebra.adjoin C.plus {d} := hy2 ▸ y.2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨q, hq⟩ := hmem
      let hinv : Invertible d := ⟨i c, hd, by rw [mul_comm]; exact hd⟩
      have hrev : Polynomial.aeval (i c) q.reverse = i c ^ (q.natDegree + 1) := by
        have h1 := Polynomial.eval₂_reverse_mul_pow (algebraMap C.plus L) d q
        change Polynomial.aeval (i c) q.reverse * d ^ q.natDegree = Polynomial.aeval d q at h1
        change Polynomial.aeval d q = i c at hq
        rw [hq] at h1
        calc Polynomial.aeval (i c) q.reverse
            = Polynomial.aeval (i c) q.reverse * d ^ q.natDegree * i c ^ q.natDegree := by
              rw [mul_assoc, ← mul_pow, mul_comm d, hd, one_pow, mul_one]
          _ = _ := by rw [h1, pow_succ']
      let P : Polynomial C.plus := Polynomial.X ^ (q.natDegree + 1) - q.reverse
      have hP : P.Monic := Polynomial.monic_X_pow_sub
        ((Polynomial.degree_le_of_natDegree_le (Polynomial.reverse_natDegree_le q)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self _))
      have hP0 : i (Polynomial.aeval c P) = 0 := by
        have : i (Polynomial.aeval c P) = Polynomial.aeval (i c) P :=
          (Polynomial.aeval_algebraMap_apply L c P).symm
        rw [this, map_sub, map_pow, Polynomial.aeval_X, hrev, sub_self]
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers c) L _).mp hP0
      have hint : IsIntegral C.plus c := by
        refine ⟨Polynomial.X ^ m * P, (Polynomial.monic_X_pow m).mul hP, ?_⟩
        change Polynomial.aeval c _ = 0
        rw [map_mul, map_pow, Polynomial.aeval_X]
        exact hm
      have := C.plus_integral
      obtain ⟨y, hy⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := C.plus) (A := C.ring)).mp hint
      exact hc (hy ▸ y.2)
    obtain ⟨q, hq, hdq⟩ := exists_max_ideal_of_mem_nonunits hdS
    -- a prime of the localization which lies over a smaller prime of `S`
    obtain ⟨P, hP, -, hPq⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal L)
      (q.primeCompl.map S.val) (by
        rw [Set.disjoint_left]
        rintro _ h0 ⟨z, hz, rfl⟩
        have : z = 0 := Subtype.ext h0
        exact hz (this ▸ q.zero_mem))
    let ψ : L →+* FractionRing (L ⧸ P) := (algebraMap (L ⧸ P) _).comp (Ideal.Quotient.mk P)
    have hψ : ∀ z : L, ψ z = 0 ↔ z ∈ P := by
      intro z
      change algebraMap (L ⧸ P) (FractionRing (L ⧸ P)) (Ideal.Quotient.mk P z) = 0 ↔ _
      rw [FaithfulSMul.algebraMap_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    let A : Subring (FractionRing (L ⧸ P)) := S.toSubring.map ψ
    let θ : S →+* A := (ψ.comp S.val.toRingHom).codRestrict A fun z ↦ ⟨z, z.2, rfl⟩
    have hθ : Function.Surjective θ := by
      rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    have hI : q.map θ ≠ ⊤ := by
      rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective θ hθ]
      rintro ⟨z, hz, hz1⟩
      have h1 : ψ ((z - 1 : S) : L) = 0 := by
        have h2 : ψ (z : L) = 1 := congrArg Subtype.val hz1
        change ψ ((z : L) - 1) = 0
        rw [map_sub, h2, map_one, sub_self]
      refine Set.disjoint_left.mp hPq ((hψ _).mp h1) ⟨z - 1, ?_, rfl⟩
      intro h3
      apply hq.ne_top
      rw [Ideal.eq_top_iff_one]
      have := q.sub_mem hz h3
      rwa [sub_sub_cancel] at this
    obtain ⟨V, hV, hV'⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    obtain ⟨π, hπ, hn⟩ := exists_unit_mem_plus C
    have hS : ∀ a ∈ C.plus, i a ∈ S := fun a ha ↦ S.algebraMap_mem ⟨a, ha⟩
    have hplus : ∀ a ∈ C.plus, (ψ.comp i) a ∈ V := fun a ha ↦ hV ⟨i a, hS a ha, rfl⟩
    have hq' : ∀ z ∈ q, V.valuation (ψ (z : L)) < 1 := fun z hz ↦
      (ValuationSubring.mem_nonunits_iff _).mp (hV' ⟨θ z, Ideal.mem_map_of_mem θ hz, rfl⟩)
    have hlt : V.valuation ((ψ.comp i) π) < 1 := by
      obtain ⟨M, hM⟩ := exists_pow_mul_mem_plus hn c
      have h1 : (⟨i ((π : C.ring) ^ M * c), hS _ hM⟩ : S) * dS ∈ q := q.mul_mem_left _ hdq
      have h2 := hq' _ h1
      have h3 : (((⟨i ((π : C.ring) ^ M * c), hS _ hM⟩ : S) * dS : S) : L) =
          i (π : C.ring) ^ M := by
        change i ((π : C.ring) ^ M * c) * d = _
        rw [map_mul, mul_assoc, hd, mul_one, map_pow]
      rw [h3, map_pow, map_pow] at h2
      by_contra hge
      exact absurd h2 (not_lt.mpr (one_le_pow₀ (not_lt.mp hge)))
    have hcv := h (point hplus hlt hn)
    rw [point_vle_iff, map_one, map_one] at hcv
    have hc1 : V.valuation ((ψ.comp i) c) ≤ 1 := by
      rcases hcv with h1 | h1
      · exact h1
      · have := h1 0
        rw [pow_zero] at this
        exact this.le
    have hd1 := hq' _ hdq
    have h1 : V.valuation ((ψ.comp i) c) * V.valuation (ψ d) = 1 := by
      rw [← map_mul]
      change V.valuation (ψ (i c) * ψ d) = 1
      rw [← map_mul, hd, map_one, map_one]
    have h2 : V.valuation ((ψ.comp i) c) * V.valuation (ψ d) < 1 :=
      (mul_le_of_le_one_left' hc1).trans_lt hd1
    exact absurd h1 h2.ne

end HuberPair

end MathlibExt.RingTheory.CompleteHuberPairModels

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.CharP.Subring
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Away.Basic
public import MathlibExt.AlgebraicGeometry.HuberPairPointCriteria

/-!
# Maps of Huber pairs and the perfect core in characteristic `p`

A map of complete uniform Tate Huber pairs preserves power-bounded elements, and a ring
homomorphism preserving them is continuous as soon as it sends some unit to a topologically
nilpotent element.
In characteristic `p`, the power-bounded elements with `p`-power roots of all orders form a
perfect ring, which is complete for every topologically nilpotent unit it contains.
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.CompleteHuberPairModels.Internal.HuberPair

open TopologicalSpace Filter

variable {C C' : HuberPair}

/-- A map of Huber pairs preserves power-bounded elements. -/
theorem map_mem_powerbounded (f : RingMap C C') {x : C.ring} (hx : x ∈ C.powerbounded) :
    f.hom x ∈ C'.powerbounded := by
  refine mem_powerbounded_of_forall_mul_pow (C.parameter.isUnit.map f.hom) fun k ↦ ?_
  rw [← map_pow, ← map_mul]
  exact C'.plus_bound (f.plus _ (mem_plus_of_isTopologicallyNilpotent
    (isTopologicallyNilpotent_mul C.parameter_nilpotent (pow_mem hx k))))

/-- For a unit `π`, `f` is continuous if it preserves power-boundedness and `f π ^ n → 0`. -/
theorem continuous_of_map_powerbounded (f : C.ring →+* C'.ring)
    (hf : ∀ x ∈ C.powerbounded, f x ∈ C'.powerbounded) (π : C.ringˣ)
    (h2 : IsTopologicallyNilpotent (f π)) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero, tendsto_def]
  intro U hU
  obtain ⟨n, hn⟩ := exists_pow_mul_subset h2 hU
  have hopen : IsOpen ((fun x : C.ring ↦ ((π⁻¹ : C.ringˣ) : C.ring) ^ n * x) ⁻¹'
      (C.powerbounded : Set C.ring)) := (isOpen_powerbounded C).preimage (continuous_const_mul _)
  refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun x hx ↦ ?_
  have : x = (π : C.ring) ^ n * (((π⁻¹ : C.ringˣ) : C.ring) ^ n * x) := by
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  rw [Set.mem_preimage, this, map_mul, map_pow]
  exact hn _ (hf _ hx)

/-- The ring of `C` is `C.powerbounded` localized at a topologically nilpotent unit `π`. -/
theorem isLocalization_powerbounded (π : C.powerbounded) (h1 : IsUnit (π : C.ring))
    (h2 : IsTopologicallyNilpotent (π : C.ring)) : IsLocalization.Away π C.ring := by
  refine IsLocalization.Away.mk π h1 (fun x ↦ ?_) fun a b h ↦ ⟨0, ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_mul_mem_powerbounded h2 x
    exact ⟨n, ⟨_, hn⟩, by rw [mul_comm]; rfl⟩
  · rw [pow_zero, one_mul, one_mul]
    exact Subtype.ext h

/-- Ring homomorphisms from `C.ring` which agree on power-bounded elements are equal. -/
theorem ringHom_ext_of_powerbounded {S : Type*} [CommRing S] {f g : C.ring →+* S}
    (h : ∀ x ∈ C.powerbounded, f x = g x) : f = g := by
  ext x
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_powerbounded C.parameter_nilpotent x
  have h1 := h _ hn
  have h2 := h _ (mem_powerbounded_of_isTopologicallyNilpotent C.parameter_nilpotent)
  rw [map_mul, map_mul, map_pow, map_pow, h2] at h1
  exact ((C.parameter.isUnit.map g).pow n).mul_left_cancel h1

section PerfectCore

variable (p : ℕ) [hp : Fact p.Prime]

variable (C) in
/-- The power-bounded elements with `p`-power roots of all orders. -/
def perfectCore [CharP C.ring p] : Subring C.ring where
  carrier := {x | x ∈ C.powerbounded ∧ ∀ k, ∃ y, y ^ p ^ k = x}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨mul_mem hx hy, fun k ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hx' k
    obtain ⟨v, rfl⟩ := hy' k
    exact ⟨u * v, mul_pow _ _ _⟩
  one_mem' := ⟨one_mem _, fun k ↦ ⟨1, one_pow _⟩⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_mem hx hy, fun k ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hx' k
    obtain ⟨v, rfl⟩ := hy' k
    exact ⟨u + v, add_pow_char_pow _ _ _ _⟩
  zero_mem' := ⟨zero_mem _, fun k ↦ ⟨0, zero_pow (pow_ne_zero _ hp.out.ne_zero)⟩⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨neg_mem hx, fun k ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hx' k
    refine ⟨-u, ?_⟩
    have := add_pow_char_pow (R := C.ring) (p := p) (n := k) u (-u)
    rw [add_neg_cancel, zero_pow (pow_ne_zero _ hp.out.ne_zero)] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm

variable [CharP C.ring p]

private theorem mem_perfectCore_iff {x : C.ring} :
    x ∈ perfectCore C p ↔ x ∈ C.powerbounded ∧ ∀ k, ∃ y, y ^ p ^ k = x := Iff.rfl

/-- An element with a `p ^ k`-th power in the perfect core lies in the perfect core. -/
private theorem mem_perfectCore_of_pow_mem {x : C.ring} (k : ℕ) (hx : x ^ p ^ k ∈ perfectCore C p) :
    x ∈ perfectCore C p := by
  have := isReduced C
  refine ⟨mem_powerbounded_of_pow_mem (pow_pos hp.out.pos k) hx.1, fun j ↦ ?_⟩
  obtain ⟨y, hy⟩ := hx.2 (j + k)
  refine ⟨y, iterateFrobenius_inj C.ring p k ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, hy]

/-- The perfect core is a perfect ring. -/
instance instPerfectRingPerfectCore : PerfectRing (perfectCore C p) p where
  bijective_frobenius := by
    constructor
    · intro x y h
      have := isReduced C
      exact Subtype.ext (frobenius_inj C.ring p (congrArg Subtype.val h))
    · intro x
      obtain ⟨y, hy⟩ := x.2.2 1
      exact ⟨⟨y, mem_perfectCore_of_pow_mem p 1 (hy ▸ x.2)⟩, Subtype.ext (by simpa using hy)⟩

/-- A power-bounded element whose product with a unit in the perfect core lies in the perfect core
is itself in the perfect core. -/
private theorem mem_perfectCore_of_mul_mem {π x : C.ring} (hπ : π ∈ perfectCore C p) (hu : IsUnit π)
    (hx : x ∈ C.powerbounded) (h : π * x ∈ perfectCore C p) : x ∈ perfectCore C p := by
  refine ⟨hx, fun k ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨y, hy⟩ := hπ.2 k
  obtain ⟨z, hz⟩ := h.2 k
  have hy' : IsUnit y := (isUnit_pow_iff (pow_ne_zero k hp.out.ne_zero)).mp (hy ▸ u.isUnit)
  obtain ⟨v, rfl⟩ := hy'
  refine ⟨((v⁻¹ : C.ringˣ) : C.ring) * z, u.isUnit.mul_left_cancel ?_⟩
  rw [mul_pow, hz, ← hy, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

/-- If `x = π * y` with `π` a unit and `y` power-bounded, then `π ∣ x` in the perfect core. -/
theorem dvd_of_powerbounded_dvd {π x : perfectCore C p} (hu : IsUnit (π : C.ring))
    {y : C.ring} (hy : y ∈ C.powerbounded) (h : (x : C.ring) = π * y) : π ∣ x :=
  ⟨⟨y, mem_perfectCore_of_mul_mem p π.2 hu hy (h ▸ x.2)⟩, Subtype.ext h⟩

/-- The perfect core is complete for each topologically nilpotent unit `π` in it. -/
theorem isAdicComplete_perfectCore (π : perfectCore C p) (hu : IsUnit (π : C.ring))
    (hn : IsTopologicallyNilpotent (π : C.ring)) :
    IsAdicComplete (Ideal.span {π}) (perfectCore C p) := by
  let ϖ : C.powerbounded := ⟨π, π.2.1⟩
  have hT : IsAdicComplete (Ideal.span {ϖ}) C.powerbounded := isAdicComplete_powerbounded ϖ hu hn
  have hsep : ∀ x : C.powerbounded, (∀ n, ϖ ^ n ∣ x) → x = 0 := fun x hx ↦
    IsHausdorff.haus (I := Ideal.span {ϖ}) (M := C.powerbounded) inferInstance x fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact hx n
  let i : perfectCore C p →+* C.powerbounded := Subring.inclusion fun x hx ↦ hx.1
  have hi : i π = ϖ := rfl
  have hdvd : ∀ (n : ℕ) (x : perfectCore C p), ϖ ^ n ∣ i x → π ^ n ∣ x := by
    rintro n x ⟨y, hy⟩
    refine dvd_of_powerbounded_dvd p ?_ y.2 ?_
    · rw [SubmonoidClass.coe_pow]
      exact hu.pow n
    · have := congrArg Subtype.val hy
      rw [SubmonoidClass.coe_pow]
      exact this
  refine { haus' := fun x hx ↦ ?_, prec' := fun f hf ↦ ?_ }
  · have h0 : i x = 0 := hsep _ fun n ↦ by
      have := hx n
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at this
      rw [← hi, ← map_pow]
      exact map_dvd i this
    exact Subtype.ext (congrArg (Subtype.val : C.powerbounded → C.ring) h0)
  · have hf' : ∀ {m n}, m ≤ n → π ^ m ∣ f m - f n := by
      intro m n hmn
      have := hf hmn
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at this
    -- the `p ^ k`-th roots of a subsequence
    have hroot : ∀ (k : ℕ) (x : perfectCore C p), ∃ y, y ^ p ^ k = x := fun k x ↦
      ⟨(frobeniusEquiv (perfectCore C p) p).symm^[k] x, by simp⟩
    choose r hr using hroot
    have hinj : ∀ (k : ℕ) (x y : perfectCore C p), x ^ p ^ k = y ^ p ^ k → x = y :=
      fun k _ _ h ↦ (iterateFrobeniusEquiv (perfectCore C p) p k).injective h
    have hg : ∀ k {m n}, m ≤ n → π ^ m ∣ r k (f (p ^ k * m)) - r k (f (p ^ k * n)) := by
      intro k m n hmn
      obtain ⟨a, ha⟩ := hf' (Nat.mul_le_mul_left (p ^ k) hmn)
      refine ⟨r k a, hinj k _ _ ?_⟩
      rw [sub_pow_char_pow, hr, hr, ha, mul_pow, hr, ← pow_mul, mul_comm m]
    have hL : ∀ k, ∃ L : C.powerbounded, ∀ n, ϖ ^ n ∣ i (r k (f (p ^ k * n))) - L := by
      intro k
      obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {ϖ}) (M := C.powerbounded)
        inferInstance (f := fun n ↦ i (r k (f (p ^ k * n)))) (by
          intro m n hmn
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
            Ideal.mem_span_singleton, ← map_sub, ← hi, ← map_pow]
          exact map_dvd i (hg k hmn))
      refine ⟨L, fun n ↦ ?_⟩
      have := hL n
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at this
    choose L hL using hL
    have h0 : ∀ n, ϖ ^ n ∣ i (f n) - L 0 := by
      intro n
      have := hL 0 n
      have h1 : r 0 (f (p ^ 0 * n)) = f n := by
        have := hr 0 (f (p ^ 0 * n))
        simpa using this
      rwa [h1] at this
    have hpow : ∀ k, L k ^ p ^ k = L 0 := by
      intro k
      refine sub_eq_zero.mp (hsep _ fun n ↦ ?_)
      have h1 : L k ^ p ^ k - L 0 = (i (f (p ^ k * n)) - L 0) -
          (i (r k (f (p ^ k * n))) - L k) ^ p ^ k := by
        rw [sub_pow_char_pow, ← map_pow, hr]; ring
      rw [h1]
      have hle : n ≤ p ^ k * n := Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos _)
      refine dvd_sub ((pow_dvd_pow _ hle).trans (h0 _)) ?_
      exact (hL k n).trans (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero))
    have hmem : ((L 0 : C.powerbounded) : C.ring) ∈ perfectCore C p :=
      ⟨(L 0).2, fun k ↦ ⟨L k, by rw [← hpow k]; rfl⟩⟩
    refine ⟨⟨L 0, hmem⟩, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hdvd n _ (h0 n)

end PerfectCore

end MathlibExt.RingTheory.CompleteHuberPairModels.Internal.HuberPair

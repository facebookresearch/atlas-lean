/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.PerfectCompletion

/-!
# Affinoid perfectoid pairs as perfect Tate rings

* `isPerfectTate_plus`: the ring of an affinoid perfectoid pair of characteristic `p`, with its plus
  ring and a topologically nilpotent unit lying in it, satisfies `IsPerfectTate`.
* `ringMapOfBounded`: a ring homomorphism which preserves the plus rings and maps one topologically
  nilpotent unit to a topologically nilpotent element is a morphism of Huber pairs.
-/

@[expose] public noncomputable section

open Topology

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

open MathlibExt.RingTheory.CompleteHuberPairModels

section Huber
variable (P : HuberPair)

/-- Every complete uniform Tate Huber pair has a topologically nilpotent unit lying in its plus
ring. -/
theorem exists_uniformizer : ∃ t ∈ P.plus, IsUnit t ∧ IsTopologicallyNilpotent t := by
  have h1 : (P.plus : Set P.ring) ∈ 𝓝 0 := P.plus_open.mem_nhds P.plus.zero_mem
  have h2 := (Filter.Tendsto.eventually P.parameter_nilpotent h1).and
    (Filter.eventually_ge_atTop 1)
  obtain ⟨n, hn, hn1⟩ := h2.exists
  refine ⟨(P.parameter : P.ring) ^ n, hn, P.parameter.isUnit.pow n, ?_⟩
  have h3 := Filter.Tendsto.pow P.parameter_nilpotent n
  rw [zero_pow (by omega)] at h3
  refine h3.congr fun k ↦ ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

variable {P} {t : P.ring}

/-- Let `t` be a topologically nilpotent unit of the ring of a complete uniform Tate Huber pair `P`.
Then the subgroups `t ^ n * P.plus`, for natural numbers `n`, form a basis of neighbourhoods of
zero. -/
theorem hasTateBasis_plus (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) :
    HasTateBasis P.plus t := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨V, hV, hVs⟩ := P.uniform s hs
    obtain ⟨n, hn⟩ := (Filter.Tendsto.eventually hn hV).exists
    refine ⟨n, trivial, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hVs _ hn d (P.plus_bound hd)
  · rintro ⟨n, -, hn⟩
    refine Filter.mem_of_superset ?_ hn
    obtain ⟨τ, hτ⟩ := hu.pow n
    have h1 : (scaled P.plus t n : Set P.ring) = Homeomorph.smul τ '' (P.plus : Set P.ring) := by
      ext x
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact ⟨d, hd, by simp [Units.smul_def, hτ]⟩
      · rintro ⟨d, hd, rfl⟩
        exact ⟨d, hd, by simp [Units.smul_def, hτ]⟩
    rw [h1]
    exact ((Homeomorph.smul τ).isOpenMap _ P.plus_open).mem_nhds
      ⟨0, P.plus.zero_mem, by simp⟩

/-- Let `t` be a topologically nilpotent element of the ring of a complete uniform Tate Huber pair.
Every element of the ring lies in the plus ring after multiplication by some power of `t`. -/
theorem exists_pow_mul_mem_plus (hn : IsTopologicallyNilpotent t) (a : P.ring) :
    ∃ m : ℕ, t ^ m * a ∈ P.plus := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ t ^ m * a) Filter.atTop (𝓝 0) := by
    have := Filter.Tendsto.mul_const a hn
    rwa [zero_mul] at this
  exact (h1.eventually (P.plus_open.mem_nhds P.plus.zero_mem)).exists

/-- An element of the ring of a complete uniform Tate Huber pair which is integral over the plus
ring lies in the plus ring. -/
theorem mem_plus_of_isIntegral {a : P.ring} (ha : IsIntegral P.plus a) : a ∈ P.plus := by
  obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.1 P.plus_integral).2 ha
  rw [← hy]
  exact y.2

/-- Let `n > 0` be a natural number. An element of the ring of a complete uniform Tate Huber pair
whose `n`-th power lies in the plus ring lies in the plus ring. -/
theorem mem_plus_of_pow_mem {n : ℕ} (hn : 0 < n) {a : P.ring} (ha : a ^ n ∈ P.plus) :
    a ∈ P.plus :=
  mem_plus_of_isIntegral (IsIntegral.of_pow hn
    (isIntegral_algebraMap (R := P.plus) (x := ⟨a ^ n, ha⟩)))

/-- Let `t` be a topologically nilpotent unit of the ring of a complete uniform Tate Huber pair. An
element which is, for every natural number `n`, the product of `t ^ n` and an element of the plus
ring is zero. -/
theorem eq_zero_of_forall_exists (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) {a : P.ring}
    (ha : ∀ n : ℕ, ∃ d ∈ P.plus, t ^ n * d = a) : a = 0 := by
  by_contra hne
  have h1 : ({a}ᶜ : Set P.ring) ∈ 𝓝 0 := isOpen_compl_singleton.mem_nhds (Ne.symm hne)
  obtain ⟨n, -, hn⟩ := (hasTateBasis_plus hu hn).mem_iff.1 h1
  exact hn (ha n) rfl

end Huber

section Perfectoid
variable {p : ℕ} [hp : Fact p.Prime] {P : CharPPerfectoidPair p} {t : P.ring}

private theorem natCast_eq_zero_ring (P : CharPPerfectoidPair p) : (p : P.ring) = 0 :=
  CharP.cast_eq_zero _ _

private theorem exists_root_powerbounded (a : P.ring) (ha : a ∈ P.powerbounded) :
    ∃ b ∈ P.powerbounded, b ^ p = a := by
  obtain ⟨x, hx⟩ := P.frobenius_surjective (Ideal.Quotient.mk _ ⟨a, ha⟩)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨b, b.2, ?_⟩
  have h1 : Ideal.Quotient.mk (Ideal.span {(p : P.powerbounded)}) (b ^ p) =
      Ideal.Quotient.mk _ ⟨a, ha⟩ := by
    rw [map_pow]; exact hx
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h1
  have h2 : (p : P.powerbounded) = 0 := Subtype.ext (by simp)
  rw [h2, Ideal.span_singleton_zero, Ideal.mem_bot, sub_eq_zero] at h1
  exact congrArg Subtype.val h1

/-- Let `P` be an affinoid perfectoid pair of characteristic `p`, and let `t` be a topologically
nilpotent unit of its ring lying in its plus ring. Then `IsPerfectTate p P.plus t` holds. -/
theorem isPerfectTate_plus (ht : t ∈ P.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) :
    IsPerfectTate p P.plus t where
  char := natCast_eq_zero_ring P
  perfect := by
    have hchar := natCast_eq_zero_ring P
    obtain ⟨τ, hτ⟩ := hu
    constructor
    · intro x y hxy
      have hxy' : x ^ p = y ^ p := hxy
      have h0 : (x - y) ^ p = 0 := by
        have h1 := add_pow_prime_pow hchar (x - y) y 1
        rw [pow_one, sub_add_cancel, hxy'] at h1
        exact left_eq_add.1 (by rw [add_comm]; exact h1)
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_exists (t := t) ⟨τ, hτ⟩ hn fun n ↦
        ⟨((τ ^ n)⁻¹ : P.ringˣ) * (x - y), mem_plus_of_pow_mem hp.out.pos ?_, ?_⟩
      · rw [mul_pow, h0, mul_zero]
        exact P.plus.zero_mem
      · rw [← hτ, ← mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_mul]
    · intro a
      obtain ⟨m, hm⟩ := exists_pow_mul_mem_plus hn a
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_prime hp.out).symm⟩
      have h1 : t ^ (m * p) * a ∈ P.plus := by
        have h2 : m * p = m * q + m := by rw [hq]; ring
        rw [h2, pow_add, mul_assoc]
        exact P.plus.mul_mem (P.plus.pow_mem ht _) hm
      obtain ⟨b, -, hb⟩ := exists_root_powerbounded _ (P.plus_bound h1)
      refine ⟨((τ ^ m)⁻¹ : P.ringˣ) * b, ?_⟩
      change (((τ ^ m)⁻¹ : P.ringˣ) * b) ^ p = a
      rw [mul_pow, hb, ← mul_assoc, pow_mul, ← mul_pow, ← hτ, ← Units.val_pow_eq_pow_val,
        Units.inv_mul, one_pow, one_mul]
  root a ha := mem_plus_of_pow_mem hp.out.pos ha
  t_mem := ht
  t_unit := hu
  bounded := exists_pow_mul_mem_plus hn

end Perfectoid

/-! ### Morphisms of Huber pairs from bounded ring homomorphisms -/

section Hom
variable {U Q : HuberPair} {t : U.ring}

/-- The morphism of Huber pairs with underlying ring homomorphism `g`, for complete uniform Tate
Huber pairs `U` and `Q`, a topologically nilpotent unit `t` of the ring of `U`, and a ring
homomorphism `g` from the ring of `U` to the ring of `Q` which maps the plus ring into the plus ring
and `t` to a topologically nilpotent element. -/
def ringMapOfBounded (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) (g : U.ring →+* Q.ring)
    (hplus : ∀ a ∈ U.plus, g a ∈ Q.plus) (hg : IsTopologicallyNilpotent (g t)) : RingMap U Q where
  hom := g
  continuous := continuous_of_scaled (fun n ↦ (hasTateBasis_plus hu hn).scaled_mem n) Q g hplus hg
  plus := hplus

/-- Let `t` be a topologically nilpotent unit of the ring of a complete uniform Tate Huber pair `U`,
lying in the plus ring. Two ring homomorphisms from the ring of `U` to a commutative ring which
agree on the plus ring are equal. -/
theorem ringHom_ext_of_plus {S : Type*} [CommRing S] (hu : IsUnit t)
    (hn : IsTopologicallyNilpotent t) (ht : t ∈ U.plus) {f g : U.ring →+* S}
    (h : ∀ a ∈ U.plus, f a = g a) : f = g := by
  ext a
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_plus hn a
  have h1 := h _ hm
  rw [map_mul, map_mul, map_pow, map_pow, h t ht] at h1
  exact ((hu.map g).pow m).mul_left_cancel h1

end Hom

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent

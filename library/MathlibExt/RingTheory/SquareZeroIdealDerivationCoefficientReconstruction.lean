/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroCongruentRingCoefficientDifference

/-!
# Original square-zero ideal derivations reconstruct actual congruent coefficient ring maps

The actual difference of congruent ring routes is an ideal-valued
derivation. Conversely, the original additive derivation reconstructs
the actual ring coefficient map by v+delta, with native inverse laws retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The original ideal-valued derivation coefficients form an actual additive subgroup.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), and original
coefficient map \(v:R\to S\). The displayed derivations are actual
additive maps into \(J\), with original noncommutative left/right coefficient actions.

For fixed original \(v:R\to S\), the native subgroup consists of
\(d:R\to_+J\) with \(d(1)=0\) and
\(d(rs)=v(r)d(s)+d(r)v(s)\), retaining the original noncommutative factor order.

Source: derived here.
-/
def idealDerivationCoefficients (J : Ideal S) (v : R →+* S) : AddSubgroup (R →+ J) where
  carrier := {d | d 1 = 0 ∧ ∀ r s : R, (d (r * s)).val = v r * (d s).val + (d r).val * v s}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he
    refine ⟨?_, ?_⟩
    · change d 1 + e 1 = 0
      rw [hd.1, he.1, zero_add]
    · intro r s
      change (d (r * s)).val + (e (r * s)).val =
        v r * ((d s).val + (e s).val) + ((d r).val + (e r).val) * v s
      rw [hd.2 r s, he.2 r s]
      noncomm_ring
  neg_mem' := by
    intro d hd
    refine ⟨?_, ?_⟩
    · change -(d 1) = 0
      rw [hd.1, neg_zero]
    · intro r s
      change -((d (r * s)).val) = v r * -((d s).val) + -((d r).val) * v s
      rw [hd.2 r s]
      noncomm_ring

/-- **The actual original derivation reconstructs a congruent ring coefficient.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), and original
coefficient map \(v:R\to S\). The displayed derivations are actual
additive maps into \(J\), with original noncommutative left/right coefficient actions.

For zero original products in \(J\), define \(u(r)=v(r)+d(r)\).
The actual product law for \(d\) and the original square-zero ideal product
prove that \(u\) is a native ring homomorphism, without an expected-map premise.

Source: derived here.
-/
def ringCoefficientOfIdealDerivation (J : Ideal S) (v : R →+* S)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (d : idealDerivationCoefficients J v) : R →+* S where
  toFun r := v r + (d.val r).val
  map_one' := by
    rw [v.map_one, d.property.1]
    exact add_zero _
  map_zero' := by
    rw [v.map_zero, d.val.map_zero]
    exact zero_add _
  map_add' r s := by
    rw [v.map_add, d.val.map_add]
    change v r + v s + ((d.val r).val + (d.val s).val) =
      (v r + (d.val r).val) + (v s + (d.val s).val)
    noncomm_ring
  map_mul' r s := by
    rw [v.map_mul, d.property.2 r s]
    have hz := hJ (d.val r).val (d.val r).property (d.val s).val (d.val s).property
    calc
      v r * v s + (v r * (d.val s).val + (d.val r).val * v s) =
          v r * v s + v r * (d.val s).val + (d.val r).val * v s +
            (d.val r).val * (d.val s).val := by rw [hz, add_zero]; noncomm_ring
      _ = (v r + (d.val r).val) * (v s + (d.val s).val) := by noncomm_ring

/-- **The reconstructed coefficient retains its original ideal discrepancy.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), and original
coefficient map \(v:R\to S\). The displayed derivations are actual
additive maps into \(J\), with original noncommutative left/right coefficient actions.

For original \(r\in R\), one has \(u(r)-v(r)=d(r)\in J\),
with the actual original derivation coefficient and target ideal membership retained.

Source: derived here.
-/
theorem ringCoefficientOfIdealDerivation_congruent (J : Ideal S) (v : R →+* S)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (d : idealDerivationCoefficients J v) (r : R) :
    ringCoefficientOfIdealDerivation J v hJ d r - v r ∈ J := by
  change v r + (d.val r).val - v r ∈ J
  have he : v r + (d.val r).val - v r = (d.val r).val := by noncomm_ring
  rw [he]
  exact (d.val r).property

/-- **Original congruent coefficient maps are classified by actual ideal derivations.**
Fix arbitrary rings \(R,S\), an actual target ideal \(J\), and original
coefficient map \(v:R\to S\). The displayed derivations are actual
additive maps into \(J\), with original noncommutative left/right coefficient actions.

The native equivalence sends original \(u\) congruent to \(v\) to
\(d=u-v\), and reconstructs \(u=v+d\). Both inverse laws retain original ring elements,
without a ring-map or derivation outcome assumption.

Source: derived here.
-/
def congruentRingCoefficientDerivationEquiv (J : Ideal S) (v : R →+* S)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0) :
    {u : R →+* S // ∀ r : R, u r - v r ∈ J} ≃ idealDerivationCoefficients J v where
  toFun u := ⟨congruentRingCoefficientDifference J u.val v u.property,
    congruentRingCoefficientDifference_one J u.val v u.property,
    congruentRingCoefficientDifference_mul J u.val v u.property hJ⟩
  invFun d := ⟨ringCoefficientOfIdealDerivation J v hJ d,
    ringCoefficientOfIdealDerivation_congruent J v hJ d⟩
  left_inv u := by
    apply Subtype.ext
    apply RingHom.ext
    intro r
    change v r + (u.val r - v r) = u.val r
    noncomm_ring
  right_inv d := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro r
    apply Subtype.ext
    change v r + (d.val r).val - v r = (d.val r).val
    noncomm_ring

end MathlibExt.UnitExtensionCoefficients

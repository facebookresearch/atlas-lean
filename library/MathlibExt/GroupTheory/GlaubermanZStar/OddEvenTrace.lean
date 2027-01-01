/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.GroupTheory.GlaubermanZStar.EvenCycleTrace

/-!
# Odd and even translations on the group basis

Left translation by an odd-order element and right translation by an even-order element
give a permutation with only even cycles. Project to a central summand of the group algebra
and compute the resulting zero trace in the group basis.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra IsLocalRing

variable {R G : Type*} [CommRing R] [Group G] [Fintype G]

private def translation (h g : G) : Equiv.Perm G := (Equiv.mulLeft h).trans (Equiv.mulRight g⁻¹)

omit [Fintype G] in
private theorem translation_even {h g : G}
    (hdiv : ∀ n, orderOf g ∣ n * orderOf h → Even n)
    (x : G) (n : ℕ) (hn : (translation h g ^ n) x = x) : Even n := by
  have hp (m : ℕ) : (translation h g ^ m) x = h ^ m * x * (g ^ m)⁻¹ := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ', Equiv.Perm.mul_apply, hm]
      change h * (h ^ m * x * (g ^ m)⁻¹) * g⁻¹ = _
      rw [pow_succ' h, pow_succ' g, mul_inv_rev]
      simp only [mul_assoc]
  rw [hp] at hn
  have hsemi : SemiconjBy x (g ^ n) (h ^ n) := (mul_inv_eq_iff_eq_mul.mp hn).symm
  have he := (hsemi.pow_right (orderOf h)).eq
  rw [pow_right_comm h, pow_orderOf_eq_one, one_pow, one_mul, ← pow_mul] at he
  have hd : orderOf g ∣ n * orderOf h := orderOf_dvd_of_pow_eq_one (mul_eq_left.mp he)
  exact hdiv n hd

private def leftMatrix (a : MonoidAlgebra R G) : Matrix G G R :=
  Matrix.of fun x y ↦ a.coeff (x * y⁻¹)

private theorem leftMatrix_mul (a b : MonoidAlgebra R G) :
    leftMatrix (a * b) = leftMatrix a * leftMatrix b := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  change (a * b).coeff (x * y⁻¹) = ∑ z : G, a.coeff (x * z⁻¹) * b.coeff (z * y⁻¹)
  rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
  symm
  apply Fintype.sum_equiv (Equiv.mulRight y⁻¹)
  intro z
  simp [mul_inv_rev, mul_assoc]

/-- **Trace on a central idempotent with unequal two-parts of orders.** Let $R$ be a local
domain of characteristic zero and residue characteristic two, $G$ finite and $e$ a central
idempotent of $R[G]$. If $|g|\mid n|h|$ implies $n$ is even, the sum of the coefficients
$e_{hxg^{-1}x^{-1}}$ over $x\in G$ is zero.

Source: Group-basis form of [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§12, Theorem 12.13, (12.14)–(12.15))][dade1971blocknotes]. -/
public theorem sum_coeff_even_period {h g : G} (hdiv : ∀ n, orderOf g ∣ n * orderOf h → Even n)
    [IsLocalRing R] [IsDomain R] [CharZero R] [CharP (ResidueField R) 2]
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (hc : e ∈ Subalgebra.center R (MonoidAlgebra R G)) :
    ∑ x : G, e.coeff (h * x * g⁻¹ * x⁻¹) = 0 := by
  classical
  let τ := translation h g
  have hE : leftMatrix e * leftMatrix e = leftMatrix e := by rw [← leftMatrix_mul, he.eq]
  have hcoeff (x : G) : e.coeff (h * x) = e.coeff (x * h) := by
    have heh := Subalgebra.mem_center_iff.mp hc (MonoidAlgebra.of R G h)
    have heq := congrArg (fun a : MonoidAlgebra R G ↦ a.coeff (h * x * h)) heh
    simpa [MonoidAlgebra.of_apply, mul_assoc] using heq.symm
  have hcomm : Commute (τ.permMatrix R) (leftMatrix e) := by
    change τ.toPEquiv.toMatrix * leftMatrix e = leftMatrix e * τ.toPEquiv.toMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext x y
    change e.coeff (h * x * g⁻¹ * y⁻¹) = e.coeff (x * (h⁻¹ * (y * (g⁻¹)⁻¹))⁻¹)
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hcoeff (x * g⁻¹ * y⁻¹)
  have hz := trace_even_permutation_summand τ (translation_even hdiv) (leftMatrix e) hE hcomm
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul] at hz
  exact hz

end MathlibExt.GroupTheory.GlaubermanZStar

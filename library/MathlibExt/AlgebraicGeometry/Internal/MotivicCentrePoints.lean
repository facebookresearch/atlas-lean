/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicRuled

/-!
# Independent parameters on the two centres

For `a ≠ 0` and `SimpleTwist s`, work over an algebraically closed extension. Choose a point over a
transcendental first coordinate and take a fifth root at a parameter that is itself transcendental.
The forward test uses `LeftSpecializes a s P`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Centre

open MvPolynomial

variable {k τ L : Type} [Field k] [Field L] [Algebra k L] {a : k} {s : Polynomial k}

private theorem above_x [IsAlgClosed L] (ha : a ≠ 0) {X : L} (hx : Transcendental k X) :
    let b := algebraMap k L a
    ∃ x y : L, -b * x = X ∧ x ≠ 0 ∧ y ≠ 0 ∧ cubic b x y = 0 := by
  intro b
  have hb : b ≠ 0 := (_root_.map_ne_zero _).mpr ha
  let x := X / -b
  have hxe : -b * x = X := mul_div_cancel₀ _ (neg_ne_zero.mpr hb)
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hxe
    exact hx (hxe ▸ isAlgebraic_zero)
  have hx₁ : x ≠ 1 := by
    intro h
    rw [h, mul_one] at hxe
    apply hx
    rw [← hxe, show -b = algebraMap k L (-a) from (map_neg _ _).symm]
    exact isAlgebraic_algebraMap _
  let p := Polynomial.X ^ 2 + Polynomial.C (b - (1 + b) * x) * Polynomial.X +
    Polynomial.C (b * x ^ 2 * (x - 1))
  have hp : p.degree ≠ 0 := by
    intro h
    have h' := congrArg (fun f : Polynomial L => f.coeff 2)
      (Polynomial.eq_C_of_degree_le_zero h.le)
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C] at h'
    norm_num at h'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hp
  have he : cubic b x y = 0 := by simpa [p, Polynomial.IsRoot, cubic] using hy
  refine ⟨x, y, hxe, hx₀, ?_, he⟩
  intro h
  rw [h, cubic, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, zero_add] at he
  exact (mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ hx₀)) (sub_ne_zero.mpr hx₁)) he

private theorem root_for [IsAlgClosed L] (hs : SimpleTwist s) {t : L} (ht : Transcendental k t)
    (H : L) : ∃ u : L, Polynomial.aeval t s * u ^ 5 = H := by
  have hn := (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hs.1.ne_zero
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (H / Polynomial.aeval t s) (by decide : 0 < 5)
  exact ⟨u, by rw [hu, mul_div_cancel₀ _ hn]⟩

private def point (x v u t : L) (z : τ → L) : RingOf k τ →ₐ[k] L :=
  aeval (Sum.elim ![x, v, u] (fun b => b.elim t z))

/-- The scaled first coordinate on the original chart. -/
def leftX (a : k) : RingOf k τ := -C a * X (.inl 0)

/-- The scaled first coordinate on the inverse chart. -/
def rightX (a : k) : RingOf k τ := -C a * (1 - X (.inl 0))

/-- The test for the inverse centre with no inversion of coordinates. -/
theorem right_test (τ : Type) (ha : a ≠ 0) (hs : SimpleTwist s) :
    Test (Ideal.span {form E a (s.toMvPolynomial (@none τ)),
      form N a (s.toMvPolynomial (@none τ))}) (rightX a) := by
  intro K _ _ _ X₀ t z hx ht
  let b := algebraMap k K a
  obtain ⟨x, y, he, _, _, hc⟩ := above_x ha hx
  let d := 1 - x
  let c := y + b * d
  obtain ⟨u, hu⟩ := root_for hs ht (c * (1 + b * d) - b * d ^ 2)
  let j : RingOf k τ →ₐ[k] K := point d c u t z
  have hd : j (X (.inl 0)) = d := aeval_X _ _
  have hjc : j (X (.inl 1)) = c := aeval_X _ _
  have hju : j (X (.inl 2)) = u := aeval_X _ _
  have hjt : j (X (.inr none)) = t := aeval_X _ _
  have hN : N b d c (Polynomial.aeval t s * u ^ 5) = 0 := by rw [N, hu]; ring
  have hE : E b d c (Polynomial.aeval t s * u ^ 5) = 0 := by
    have h := cubic_right b d c (Polynomial.aeval t s * u ^ 5)
    rw [show 1 - d = x by unfold d; ring, show c - b * d = y by unfold c; ring, hc,
      hN, mul_zero, zero_sub] at h
    exact neg_eq_zero.mp h.symm
  refine ⟨j, Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨?_, ?_⟩), ?_, hjt, fun l => aeval_X _ _⟩
  · change j (form E a (s.toMvPolynomial (@none τ))) = 0
    rw [(right_eqs a s j).1, hd, hjc, hjt, hju]
    exact hE
  · change j (form N a (s.toMvPolynomial (@none τ))) = 0
    rw [(right_eqs a s j).2, hd, hjc, hjt, hju]
    exact hN
  · rw [rightX, map_mul, map_neg, map_sub, map_one, hd, show j (C a) = b from j.commutes a,
      show 1 - d = x by unfold d; ring]
    exact he

/-- For `a ≠ 0` and a simple twist, `LeftSpecializes a s P` gives the parameter test on the forward
component. -/
theorem left_test (ha : a ≠ 0) (hs : SimpleTwist s) {P : Ideal (RingOf k τ)}
    (hP : LeftSpecializes a s P) : Test P (leftX a) := by
  intro K _ _ _ X₀ t z hx ht
  let b := algebraMap k K a
  obtain ⟨x, y, he, hx₀, hy, hc⟩ := above_x ha hx
  let v := y / x ^ 2
  have hv : v ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx₀)
  have hv' : x ^ 2 * v = y := mul_div_cancel₀ _ (pow_ne_zero _ hx₀)
  obtain ⟨u, hu⟩ := root_for hs ht ((b * (x - 1) - y) / v ^ 2)
  have hD : D b x v (Polynomial.aeval t s * u ^ 5) = 0 := by
    rw [D, hu, mul_div_cancel₀ _ (pow_ne_zero _ hv), mul_comm v, hv']; ring
  have hF : F b x v (Polynomial.aeval t s * u ^ 5) = 0 := by
    have h := cubic_left b x v (Polynomial.aeval t s * u ^ 5)
    rw [hv', hc, hD, mul_zero, zero_sub] at h
    exact neg_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hx₀))
  let j : RingOf k τ →ₐ[k] K := point x v u t z
  have hjx : j (X (.inl 0)) = x := aeval_X _ _
  have hjv : j (X (.inl 1)) = v := aeval_X _ _
  have hju : j (X (.inl 2)) = u := aeval_X _ _
  have hjt : j (X (.inr none)) = t := aeval_X _ _
  refine ⟨j, hP K j ?_ ?_ ?_, ?_, hjt, fun l => aeval_X _ _⟩
  · rw [(left_eqs a s j).1, hjx, hjv, hjt, hju]
    exact hD
  · rw [(left_eqs a s j).2, hjx, hjv, hjt, hju]
    exact hF
  · rw [map_mul, hjx, hjv]; exact mul_ne_zero hx₀ hv
  · rw [leftX, map_mul, map_neg, hjx, show j (C a) = b from j.commutes a]
    exact he

end Centre

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

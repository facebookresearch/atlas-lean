/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic

/-!
# The three components over the ramified cusp
-/

namespace WeierstrassCurve
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
private lemma noLift (p : ℕ) [Fact p.Prime] {x y : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x)
    (hy : (p : ℤ_[p]) ∣ y) : y ^ 2 ≠ x ^ 3 + p := by
  rintro eq; obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  have nz : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℤ_[p]) * (b ^ 2 - p * a ^ 3) = 1 := by
    apply mul_left_cancel₀ nz
    linear_combination eq
  have bad := congrArg (PadicInt.toZMod (p := p)) e; simp at bad

private abbrev CuspE {K : Type*} [Field K] (π : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, 0, π ^ 2⟩

private lemma secNS {K : Type*} [Field K] [CharZero K] {π : K} (nz : π ≠ 0) (u : K)
    (h : u = π ∨ u = -π) : (CuspE π).toAffine.Nonsingular 0 u := by
  rw [Affine.nonsingular_iff']; rcases h with rfl | rfl <;> constructor
  · simp [Affine.equation_iff, CuspE]
  · right; simp [nz]
  · simp [Affine.equation_iff, CuspE]
  · right; simp [nz]

private lemma secOrder {K : Type*} [Field K] [CharZero K] [DecidableEq K] {π : K}
    (nz : π ≠ 0) :
    let h := secNS nz π (Or.inl rfl)
    let h' := secNS nz (-π) (Or.inr rfl)
    let A : (CuspE π).toAffine.Point := .some 0 π h
    let B : (CuspE π).toAffine.Point := .some 0 (-π) h'
    A ≠ B ∧ -A = B ∧ 2 • A = B ∧ addOrderOf A = 3 ∧ addOrderOf B = 3 := by
  intro h h' A B; have diff : π ≠ -π := fun eq => nz (by linear_combination eq / 2)
  have neg : -A = B := by
    rw [show A = .some 0 π h from rfl, neg_some]
    change Point.some _ _ _ = Point.some _ _ _; rw [some.injEq]; simp [Affine.negY]
  have dbl : (2 : ℕ) • A = B := by
    rw [two_nsmul]
    change Point.some 0 π h + Point.some 0 π h = Point.some 0 (-π) h'
    rw [add_self_of_Y_ne (by simpa [Affine.negY, CuspE] using diff), some.injEq]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope, Affine.negY]
  have ord : addOrderOf A = 3 := by
    let _cuspThreePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
    apply addOrderOf_eq_prime _ (some_ne_zero _)
    rw [show 3 = 2 + 1 by decide, add_nsmul, dbl, ← neg, one_nsmul, neg_add_cancel]
  exact
    ⟨fun ab => diff (Point.some.inj ab).2, neg, dbl, ord, by
      rw [← neg, addOrderOf_neg, ord]⟩

private abbrev F {R : Type*} [CommRing R] (v w : R) :=
  w * (v - w) * (v + w)

private lemma xChart {R : Type*} [Field R] {π x y : R} (hx : x ≠ 0) :
    y ^ 2 = x ^ 3 + π ^ 2 ↔ (y / x) ^ 2 - (π / x) ^ 2 = x ∧ F (y / x) (π / x) = π := by
  constructor
  · intro eq
    have q : (y / x) ^ 2 - (π / x) ^ 2 = x := by field_simp; linear_combination eq
    refine ⟨q, ?_⟩; change π / x * (y / x - π / x) * (y / x + π / x) = π
    calc
      _ = π / x * ((y / x) ^ 2 - (π / x) ^ 2) := by ring
      _ = _ := by rw [q, div_mul_cancel₀ _ hx]
  · intro h; have eq := h.1; field_simp at eq; linear_combination eq

private lemma yChart {R : Type*} [Field R] {π x y : R} (hy : y ≠ 0) :
    y ^ 2 = x ^ 3 + π ^ 2 ↔ 1 = y * (x / y) ^ 3 + (π / y) ^ 2 := by
  constructor <;> intro eq <;> field_simp at * <;> linear_combination eq

private lemma piChart {R : Type*} [Field R] {π x y : R} (hp : π ≠ 0) :
    y ^ 2 = x ^ 3 + π ^ 2 ↔ (y / π) ^ 2 = 1 + π * (x / π) ^ 3 := by
  constructor <;> intro eq <;> field_simp at * <;> linear_combination eq

private lemma triple {k : Type*} [Field k] [NeZero (2 : k)] (v w : k) :
    (F v w = 0 ↔ w = 0 ∨ v = w ∨ v = -w) ∧
      (F v w = 0 ∧ 2 * v * w = 0 ∧ v ^ 2 - 3 * w ^ 2 = 0 ↔ v = 0 ∧ w = 0) := by
  have locus : F v w = 0 ↔ w = 0 ∨ v = w ∨ v = -w := by
    simp [F, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  refine ⟨locus, ?_⟩; constructor
  · rintro ⟨eq, a, b⟩; rcases locus.mp eq with h | h | h
    · subst w; simp_all
    · subst v; simp_all [mul_eq_zero, NeZero.ne (2 : k)]
    · subst v; simp_all [mul_eq_zero, NeZero.ne (2 : k)]
  · rintro ⟨rfl, rfl⟩; simp [F]

private lemma ySmooth {k : Type*} [Field k] [NeZero (2 : k)] {y u w : k}
    (base : y * w = 0) (surf : 1 = y * u ^ 3 + w ^ 2) : w * (2 * w) - y * u ^ 3 ≠ 0 := by
  rcases mul_eq_zero.mp base with h | h
  · subst y; simp only [zero_mul, zero_add] at surf; rw [zero_mul, sub_zero]
    have wn : w ≠ 0 := fun z => by rw [z] at surf; simp at surf
    exact mul_ne_zero wn (mul_ne_zero (NeZero.ne _) wn)
  · subst w; simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at surf; rw [← surf]; simp

private lemma pierce {R : Type*} [CommRing R] (m : Ideal R) {π v w : R} (prim : π ∉ m ^ 2)
    (hv : v ∈ m) (hw : w ∈ m) : π - F v w ∉ m ^ 2 := by
  intro h; apply prim
  have f : F v w ∈ m ^ 2 := by
    rw [sq]
    exact (m * m).mul_mem_right _ (Ideal.mul_mem_mul hw (m.sub_mem hv hw))
  exact (sub_add_cancel π (F v w)) ▸ (m ^ 2).add_mem h f

private lemma gradients {k : Type*} [Field k] [NeZero (2 : k)] (v w : k) :
    (w = 0 ∧ v - w = 0 ↔ v = 0 ∧ w = 0) ∧
      (w = 0 ∧ v + w = 0 ↔ v = 0 ∧ w = 0) ∧ (v - w = 0 ∧ v + w = 0 ↔ v = 0 ∧ w = 0) := by
  have nz : (2 : k) ≠ 0 := NeZero.ne _
  refine
    ⟨by constructor <;> rintro ⟨h, g⟩ <;> simp_all, by
      constructor <;> rintro ⟨h, g⟩ <;> simp_all, ?_⟩
  constructor
  · rintro ⟨a, b⟩; have eq : v = w := sub_eq_zero.mp a; subst v
    have z : (2 : k) * w = 0 := by linear_combination b
    simp [(mul_eq_zero.mp z).resolve_left nz]
  · rintro ⟨rfl, rfl⟩; simp

private lemma modularReduction {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

/-- **The three components above a cusp after quadratic ramification.**
For any prime $p$, the origin on the reduction of $y^2=x^3+p$ has no lift over the
$p$-adic integers. Over the ramified quadratic extension take a uniformizer $\pi$ with
$\pi^2=p$. Now $(0,\pi)$ and $(0,-\pi)$ lift the origin. They are opposite points of
order three. Blow up the origin of the plane model. In the $x$-chart, $v=y/x$ and
$w=\pi/x$ give $x=v^2-w^2$ and $\pi=w(v-w)(v+w)$. In the $y$-chart the equations are
$\pi=yw$, $1=yu^3+w^2$; in the uniformizer chart they are $x=\pi u$, $y=\pi v$,
$v^2=1+\pi u^3$. Over a residue field $k$ of characteristic different from $2$, the
special fiber in the $x$-chart consists of three simple branches with distinct tangent
lines through the origin, and the sections meet the distinct branches $v=1$ and $v=-1$
in the uniformizer chart, away from the triple point.

For the model interpretation use the usual affine charts of a blow-up and the local
regularity criterion for complete intersections in a regular ambient ring. Over a residue
field $k$ with $2 \ne 0$, on the $x$-chart away from the intersection a relative partial
derivative is nonzero, at the intersection the defining equation has a nonzero linear
uniformizer term modulo the square of the maximal ideal, and the other two charts have
full relative Jacobian rank. For $p\ge5$, the regular-model/smooth-locus comparison and
the split type-IV component rule give:
the strict transform is the identity component, and the two other smooth components give
the nonidentity classes. Thus the Tamagawa number is three; the two sections represent
opposite generators. The Néron-model comparison is an input, not an assertion that the
singular plane special fiber is itself the Néron fiber.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf),
second edition, I, Exercise 2.17, p. 24; II, §7, pp. 79–80. The charts after ramification
and the specialization of the two sections are deductions. -/
public theorem cuspidal_pencil_three_component_regular_fiber (p : ℕ) [Fact p.Prime] :
    (∀ x y : ℤ_[p], PadicInt.toZMod x = 0 → PadicInt.toZMod y = 0 → y ^ 2 ≠ x ^ 3 + p) ∧
      (∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (π : K),
          π ^ 2 = p →
            let W : WeierstrassCurve K := ⟨0, 0, 0, 0, π ^ 2⟩
            ∃ (h : W.toAffine.Nonsingular 0 π) (h' : W.toAffine.Nonsingular 0 (-π)),
              let A : W.toAffine.Point := .some 0 π h
              let B : W.toAffine.Point := .some 0 (-π) h'
              A ≠ B ∧
                -A = B ∧
                  2 • A = B ∧
                    addOrderOf A = 3 ∧
                      addOrderOf B = 3 ∧
                        (∀ x y : K,
                            x ≠ 0 →
                              (y ^ 2 = x ^ 3 + π ^ 2 ↔
                                (y / x) ^ 2 - (π / x) ^ 2 = x ∧
                                  π / x * (y / x - π / x) * (y / x + π / x) = π)) ∧
                          (∀ x y : K,
                              y ≠ 0 →
                                (y ^ 2 = x ^ 3 + π ^ 2 ↔
                                  1 = y * (x / y) ^ 3 + (π / y) ^ 2)) ∧
                            (∀ x y : K,
                                y ^ 2 = x ^ 3 + π ^ 2 ↔
                                  (y / π) ^ 2 = 1 + π * (x / π) ^ 3) ∧
                              π / π = 1 ∧ (-π) / π = -1) ∧
        (∀ (k : Type) [Field k] [NeZero (2 : k)] (v w : k),
            (w * (v - w) * (v + w) = 0 ↔ w = 0 ∨ v = w ∨ v = -w) ∧
              (w * (v - w) * (v + w) = 0 ∧ 2 * v * w = 0 ∧ v ^ 2 - 3 * w ^ 2 = 0 ↔
                  v = 0 ∧ w = 0) ∧
                (v - w = 0 ∧ v + w = 0 ↔ v = 0 ∧ w = 0) ∧
                  (v ^ 2 = 1 ↔ v = 1 ∨ v = -1) ∧
                    (v ^ 2 = 1 → 2 * v ≠ 0) ∧
                      (∀ y : k,
                        y * w = 0 →
                          1 = y * v ^ 3 + w ^ 2 → w * (2 * w) - y * v ^ 3 ≠ 0)) ∧
          (∀ (R : Type) [CommRing R] (m : Ideal R) (π v w : R),
              π ∉ m ^ 2 → v ∈ m → w ∈ m → π - w * (v - w) * (v + w) ∉ m ^ 2) ∧
            (∀ (G : Type) [AddCommGroup G] (σ : Fin 3 ≃ G),
              σ 0 = 0 → σ 2 = -σ 1 → Nat.card G = 3 ∧ addOrderOf (σ 1) = 3 ∧ σ 1 ≠ σ 2) := by
  refine
    ⟨fun _ _ a b => noLift p (modularReduction.mp a) (modularReduction.mp b), ?_, ?_,
      fun _ _ _ _ _ _ => pierce _, ?_⟩
  · intro K _ _ _ π hp W
    have nz : π ≠ 0 := by
      intro h; rw [h, zero_pow (by decide : 2 ≠ 0)] at hp
      exact (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : K) ≠ 0) hp.symm
    obtain ⟨dif, neg, dbl, o1, o2⟩ := secOrder nz
    exact
      ⟨secNS nz _ (Or.inl rfl), secNS nz _ (Or.inr rfl), dif, neg, dbl, o1, o2,
        fun _ _ h => xChart h, fun _ _ h => yChart h, fun _ _ => piChart nz, div_self nz,
        by rw [neg_div, div_self nz]⟩
  · intro k _ _ v w
    have roots : v ^ 2 = 1 ↔ v = 1 ∨ v = -1 := by
      simpa only [one_pow] using (sq_eq_sq_iff_eq_or_eq_neg (a := v) (b := 1))
    exact
      ⟨(triple v w).1, (triple v w).2, (gradients v w).2.2, roots, fun h =>
        mul_ne_zero (NeZero.ne _) (fun z => by rw [z] at h; norm_num at h), fun _ =>
        ySmooth⟩
  · intro G _ σ zero neg
    have card : Nat.card G = 3 := (Nat.card_congr σ).symm.trans (Nat.card_fin 3)
    have nz : σ 1 ≠ 0 := fun h =>
      (by decide : (1 : Fin 3) ≠ 0) (σ.injective (h.trans zero.symm))
    have dv := addOrderOf_dvd_natCard (σ 1); rw [card] at dv
    exact
      ⟨card,
        ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ dv).resolve_left
          (by simpa using nz),
        fun eq => (by decide : (1 : Fin 3) ≠ 2) (σ.injective eq)⟩


end WeierstrassCurve

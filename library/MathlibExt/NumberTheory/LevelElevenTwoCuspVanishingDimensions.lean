/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Prescribed vanishing at both cusps in level eleven
-/

namespace ModularForm
open CongruenceSubgroup UpperHalfPlane
open scoped ModularForm MatrixGroups
private noncomputable abbrev cls {G : Type*} [AddCommGroup G] : (G →₀ ℤ) →+ G :=
  Finsupp.liftAddHom (fun g => zmultiplesHom G g)

private lemma fiber {G : Type*} [AddCommGroup G] [DecidableEq G] (l : ℤ → G → ℕ)
    (rr : ∀ d x, (l d x : ℤ) - l (-d) (-x) = d)
    (section_ : ∀ d x, 0 < l d x → ∃ e : Multiset G, (e.card : ℤ) = d ∧ e.sum = x)
    (constants : l 0 0 = 1) (d : ℤ) (x : G) :
    l d x = if 0 < d then d.toNat else if d = 0 ∧ x = 0 then 1 else 0 := by
  have neg {k : ℤ} (hk : k < 0) (y : G) : l k y = 0 := by
    by_contra h
    obtain ⟨e, he, -⟩ := section_ k y (by omega); omega
  by_cases pos : 0 < d
  · rw [ite_eq_left pos]; have eq := rr d x; rw [neg (show -d < 0 by omega) (-x)] at eq
    omega
  · rw [ite_eq_right pos]; by_cases zero : d = 0
    · subst d; by_cases hx : x = 0
      · subst x; simpa using constants
      · rw [ite_eq_right (by simp [hx])]; by_contra h
        obtain ⟨e, he, sum⟩ := section_ 0 x (by omega)
        have empty : e = 0 := Multiset.card_eq_zero.mp (by omega); simp [empty] at sum
        exact hx sum.symm
    · rw [ite_eq_right (by simp [zero])]; apply neg; omega

private lemma orderFive {G : Type*} [AddCommGroup G] (p : G) (ne : p ≠ 0)
    (h : (5 : ℕ) • p = 0) : addOrderOf p = 5 := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h
  exact
    ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ hd).resolve_left
      (by simpa using ne)

private lemma zeroClass {G : Type*} [AddCommGroup G] {p : G} (h : addOrderOf p = 5)
    (a b k : ℕ) (deg : (2 : ℤ) * k - a - b = 0) : (k - (b : ℤ)) • p = 0 ↔ a % 5 = k % 5 :=
  by rw [← addOrderOf_dvd_iff_zsmul_eq_zero, h]; change (5 : ℤ) ∣ (k : ℤ) - b ↔ _; omega

private lemma unitDivisor {G : Type*} [AddCommGroup G] (p : G)
    (ne : p ≠ 0) (D : G →₀ ℤ) (oo : 24 * D 0 = 12 * (1 - 11))
    (zz : 24 * D p = 12 * (11 - 1)) (rest : ∀ x, x ≠ 0 → x ≠ p → D x = 0) :
    D = Finsupp.single p 5 - Finsupp.single 0 5 := by
  ext x; by_cases xp : x = p
  · subst x; simp [ne]; omega
  · by_cases xz : x = 0
    · subst x; simp [ne]; omega
    · simp [Finsupp.single_eq_of_ne xp, Finsupp.single_eq_of_ne xz, rest x xz xp]

/-- **Prescribing the orders of vanishing at both cusps of the level-eleven curve.**
In weight $2k$ with $k\ge1$, require a form to vanish to orders at least $a$ at infinity
and $b$ at zero, using the local parameters of widths one and eleven. Write
$d=2k-a-b$. For positive $d$ the dimension is $d$; for negative $d$ it is zero. When
$d=0$ the dimension is one if $a\equiv k\pmod5$ and zero otherwise. In particular,
in weight four with total prescribed order four, only the split $(2,2)$ occurs.

The geometric inputs are as follows. Take the level-eleven curve of genus one, with no
elliptic points, infinity as origin and its other cusp a distinct point. Use the genus-one
Riemann–Roch formula with trivial canonical class, the fact that a nonzero section gives
an effective divisor of its degree and point sum, and that global regular functions are
constant. Use the identification of forms with differentials: after imposing the two
orders, their space identifies with the space of sections of the line bundle associated to
the divisor $(k-a)[\infty]+(k-b)[0]$. Use Abel's theorem that a principal divisor has point
sum zero. Finally, assume the eta-quotient theorem makes the
twelfth power of the ratio of eta at $z$ and $11z$ a modular unit, with no other zeros or
poles and with the usual two cusp-order formulas. These give orders $-5$ and $5$; the order five of
the cusp difference in the group of the curve is deduced, not assumed.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
v1.31, §4, Theorem 4.9 and Lemma 4.11, pp. 51–53; §11, the genus-one levels and the
weight-two example around Lemma 11.10, pp. 113–114. The two-cusp formula is a deduction.
-/
public theorem level_eleven_two_cusp_vanishing_dimensions {G K : Type*} [AddCommGroup G]
    [Field K] (p : G) (distinct : p ≠ 0) (value : K → ℍ → ℂ)
    (divisor : Additive Kˣ →+ (G →₀ ℤ))
    (abel : ∀ f, (divisor f).sum (fun x n => n • x) = 0)
    (etaData :
      ∃ u : Kˣ,
        (∀ z : ℍ, value u z = (η (z : ℂ) / η (11 * (z : ℂ))) ^ 12) ∧
          let D := divisor (Additive.ofMul u)
          24 * D 0 = 12 * (1 - 11) ∧
            24 * D p = 12 * (11 - 1) ∧ ∀ x, x ≠ 0 → x ≠ p → D x = 0)
    (l : ℤ → G → ℕ) (rr : ∀ d x, (l d x : ℤ) - l (-d) (-x) = d)
    (effective : ∀ d x, 0 < l d x → ∃ e : Multiset G, (e.card : ℤ) = d ∧ e.sum = x)
    (constants : l 0 0 = 1)
    (V : ∀ k : ℕ, ℕ → ℕ → Submodule ℂ (ModularForm (Gamma0 11) (2 * (k : ℤ))))
    (orders :
      ∀ (k a b : ℕ) (f : ModularForm (Gamma0 11) (2 * (k : ℤ))),
        f ∈ V k a b ↔
          (∀ i < a, PowerSeries.coeff i (qExpansion 1 ⇑f) = 0) ∧
            (∀ i < b,
              PowerSeries.coeff i
                  (qExpansion 11
                    ((⇑f : ℍ → ℂ) ∣[(2 * (k : ℤ))] (ModularGroup.S : SL(2, ℤ)))) =
                0))
    (differentials :
      ∀ k a b : ℕ,
        0 < k →
          Module.finrank ℂ (V k a b) = l (2 * (k : ℤ) - a - b) (((k : ℤ) - b) • p)) :
    addOrderOf p = 5 ∧
      (∀ r : ℕ, (24 : ℤ) ∣ (r : ℤ) * (1 - 11) ↔ 12 ∣ r) ∧
        (∀ k a b : ℕ,
            0 < k →
              Module.finrank ℂ (V k a b) =
                if a + b < 2 * k then 2 * k - a - b
                else if a + b = 2 * k ∧ a % 5 = k % 5 then 1 else 0) ∧
          (∀ a b : ℕ, a + b = 4 → (Module.finrank ℂ (V 2 a b) = 1 ↔ a = 2 ∧ b = 2)) ∧
            (∀ k a b : ℕ,
              ∀ W : Submodule ℂ (ModularForm (Gamma0 11) (2 * (k : ℤ))),
                (∀ f,
                    f ∈ W ↔
                      (∀ i < a, PowerSeries.coeff i (qExpansion 1 ⇑f) = 0) ∧
                        (∀ i < b,
                          PowerSeries.coeff i
                              (qExpansion 11
                                ((⇑f : ℍ → ℂ) ∣[(2 * (k : ℤ))]
                                  (ModularGroup.S : SL(2, ℤ)))) =
                            0)) →
                  W = V k a b) := by
  classical
  obtain ⟨u, -, oo, zz, rest⟩ := etaData; let D := divisor (Additive.ofMul u)
  have divEq := unitDivisor p distinct D oo zz rest
  have sumZero : cls D = 0 := by change D.sum (fun x n => n • x) = 0; exact abel _
  rw [divEq, map_sub] at sumZero
  have tors : (5:ℤ) • p = 0 := by simpa [cls] using sumZero
  have ord := orderFive p distinct (by exact_mod_cast tors)
  have calcDim (k a b : ℕ) (hk : 0 < k) :
    Module.finrank ℂ (V k a b) =
      (if a + b < 2 * k then 2 * k - a - b
      else if a + b = 2 * k ∧ a % 5 = k % 5 then 1 else 0) := by
    rw [differentials k a b hk, fiber l rr effective constants]
    by_cases large : a + b < 2 * k
    · rw [ite_eq_left large, ite_eq_left (by omega : (0 : ℤ) < 2 * k - a - b)]; omega
    · rw [ite_eq_right large, ite_eq_right (by omega : ¬(0 : ℤ) < 2 * k - a - b)]
      by_cases eq : a + b = 2 * k
      · have d : (2 : ℤ) * k - a - b = 0 := by omega
        simp [d, eq, zeroClass ord a b k d]
      · have d : (2 : ℤ) * k - a - b ≠ 0 := by omega
        simp [eq, d]
  refine ⟨ord, fun r => by omega, calcDim, ?_, ?_⟩
  · intro a b eq; rw [calcDim 2 a b (by decide)]; norm_num [eq]; omega
  · intro k a b W h; ext f; exact (h f).trans (orders k a b f).symm


end ModularForm

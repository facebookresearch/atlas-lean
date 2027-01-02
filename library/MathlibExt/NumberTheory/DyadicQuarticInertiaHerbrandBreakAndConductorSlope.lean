/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# The Herbrand break of a dyadic quartic and its shifted conductor slope
-/

namespace RamificationGroup
open Polynomial Module
private noncomputable abbrev f (R : Type*) [CommRing R] : R[X] :=
  X ^ 4 + 2 * X + 2

private noncomputable abbrev res (R : Type*) [CommRing R] : R[X] :=
  X ^ 3 - 8 * X - 4

private lemma deg {R : Type*} [CommRing R] [Nontrivial R] : (f R).natDegree = 4 := by
  unfold f; compute_degree!

private lemma mon {R : Type*} [CommRing R] [Nontrivial R] : (f R).Monic := by
  unfold f
  monicity!

private lemma quarticIrred : Irreducible (f ℚ_[2]) := by
  have prime : Prime (2 : ℤ_[2]) := PadicInt.prime_p
  have eis : (f ℤ_[2]).IsEisensteinAt (Ideal.span {(2 : ℤ_[2])}) := by
    refine
      ⟨by
        rw [mon.leadingCoeff, Ideal.mem_span_singleton]
        exact prime.not_isUnit ∘ isUnit_of_dvd_one, ?_, ?_⟩
    · intro j hj; rw [deg] at hj
      interval_cases j <;>
        norm_num [f, coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X,
          show (2 : ℤ_[2][X]) = C 2 from (map_ofNat C 2).symm, Ideal.mem_span_singleton]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [f, coeff_add, coeff_X_pow,
        show (2 : ℤ_[2][X]) = C 2 from (map_ofNat C 2).symm, coeff_C]
      norm_num; intro h; apply prime.not_isUnit; apply isUnit_of_dvd_one
      obtain ⟨v, hv⟩ := h; refine ⟨v, ?_⟩
      apply mul_left_cancel₀ (by norm_num : (2 : ℤ_[2]) ≠ 0); linear_combination hv
  have ir :=
    eis.irreducible
      ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ_[2]) ≠ 0)).mpr prime)
      mon.isPrimitive (by rw [deg]; decide)
  simpa [f, map_ofNat] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[2])).mp ir

private lemma disc : (f ℚ).discr = 1616 := by
  let g : ℚ[X] := 4 * X ^ 3 + 2; let p : ℚ[X] := C (1 / 4) * X
  let h : ℚ[X] := C (3 / 2) * (X - C (-4 / 3))
  have der : (f ℚ).derivative = g := by
    simp [f, g, derivative_add, derivative_mul, map_ofNat]; ring
  have div : f ℚ = h + g * p := by
    have c4 : (4 : ℚ[X]) * C (1 / 4 : ℚ) = 1 := by rw [← C_ofNat, ← map_mul]; norm_num
    have c2 : C (3 / 2 : ℚ) + 2 * C (1 / 4 : ℚ) = (2 : ℚ[X]) := by
      rw [← C_ofNat, ← map_mul, ← map_add]; norm_num
    have c0 : C (3 / 2 : ℚ) * C (-4 / 3 : ℚ) = (-2 : ℚ[X]) := by
      rw [← map_mul]
      norm_num [map_ofNat]
    dsimp [f, h, g, p]; linear_combination -X ^ 4 * c4 - X * c2 + c0
  have hd : h.natDegree ≤ 1 := by dsimp [h]; compute_degree!
  have gd : g.natDegree ≤ 3 := by dsimp [g]; compute_degree!
  have pd : p.natDegree + 3 ≤ 4 := by
    have d : p.natDegree ≤ 1 := by dsimp [p]; compute_degree!
    omega
  have result : (f ℚ).resultant g 4 3 = 1616 := by
    rw [div, resultant_add_mul_left _ _ _ _ _ pd gd]; change h.resultant g (1 + 3) 3 = _
    rw [resultant_add_left_deg _ _ _ _ _ hd]; dsimp only [h]
    rw [resultant_C_mul_left, resultant_X_sub_C_left g 3 _ gd]
    norm_num [g, coeff_add, coeff_ofNat_mul, coeff_X_pow,
      show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm]
  have z :=
    resultant_deriv (f := f ℚ)
      (natDegree_pos_iff_degree_pos.mp (deg (R := ℚ) ▸ (by decide : 0 < 4)))
  rw [deg, mon.leadingCoeff, der] at z; norm_num at z; exact z.symm.trans result

private lemma slope (v e : ℤ) (hp : 0 < e) (left : min (3 * e + v) (2 * e) ≤ 3 * v)
    (right : min (3 * v) (3 * e + v) ≤ 2 * e) : 3 * v = 2 * e ∧ 3 ∣ e := by
  have z : 3 * v = 2 * e := by omega
  exact ⟨z, ⟨e - v, by omega⟩⟩

private lemma resolventIrred : Irreducible (res ℚ_[2]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (res ℚ_[2]).natDegree = 3 by dsimp [res]; compute_degree!]; decide
  intro x root
  have z : x ^ 3 - 8 * x - 4 = 0 := by simpa [res, Polynomial.IsRoot] using root
  have nx : x ≠ 0 := by rintro rfl; norm_num at z
  have p : (2 : ℚ_[2]).valuation = 1 := Padic.valuation_p
  have four : (4 : ℚ_[2]).valuation = 2 := by
    rw [show (4 : ℚ_[2]) = 2 ^ 2 by norm_num, Padic.valuation_pow, p]; decide
  have eight : (8 : ℚ_[2]).valuation = 3 := by
    rw [show (8 : ℚ_[2]) = 2 ^ 3 by norm_num, Padic.valuation_pow, p]; decide
  have neg8 : (-8 : ℚ_[2]).valuation = 3 := by
    rw [show (-8 : ℚ_[2]) = (-1) * 8 by norm_num,
      Padic.valuation_mul (by norm_num) (by norm_num), eight]
    have t := Padic.valuation_pow (-1 : ℚ_[2]) 2
    rw [show (-1 : ℚ_[2]) ^ 2 = 1 by
    norm_num, Padic.valuation_one] at t; norm_num at t ⊢
    omega
  have h : x ^ 3 = 8 * x + 4 := by linear_combination z
  have k : (4 : ℚ_[2]) = x ^ 3 + (-8) * x := by linear_combination -z
  have l :=
    Padic.le_valuation_add (show 8 * x + 4 ≠ 0 by rw [← h]; exact pow_ne_zero _ nx)
  rw [← h, Padic.valuation_mul (by norm_num) nx, Padic.valuation_pow, eight, four] at l
  have r := Padic.le_valuation_add (show x ^ 3 + (-8) * x ≠ 0 by rw [← k]; norm_num)
  rw [← k, Padic.valuation_mul (by norm_num) nx, Padic.valuation_pow, neg8, four] at r
  have result := slope x.valuation 1 (by decide) (by simpa using l) (by simpa using r)
  omega

private lemma resolventFactors {K : Type*} [Field K] (a b c d : K)
    (s₁ : a + b + c + d = 0) (s₂ : a * b + a * c + a * d + b * c + b * d + c * d = 0)
    (s₃ : a * b * c + a * b * d + a * c * d + b * c * d = -2) (s₄ : a * b * c * d = 2)
    (x : K) :
    x ^ 3 - 8 * x - 4 =
      (x - (a * b + c * d)) * (x - (a * c + b * d)) * (x - (a * d + b * c)) := by
  let u := a * b + c * d; let v := a * c + b * d; let w := a * d + b * c
  have A : u + v + w = 0 := by dsimp [u, v, w]; linear_combination s₂
  have B : u * v + v * w + w * u = -8 := by
    dsimp [u, v, w]
    linear_combination (a * b * c + a * b * d + a * c * d + b * c * d) * s₁ - 4 * s₄
  have C : u * v * w = 4 := by
    dsimp [u, v, w]
    linear_combination
      (a * b * c * d) * (a + b + c + d) * s₁ +
          (a * b * c + a * b * d + a * c * d + b * c * d - 2) * s₃ -
        4 * (a * b * c * d) * s₂
  change _ = (x - u) * (x - v) * (x - w); linear_combination x ^ 2 * A - x * B + C

private abbrev S :=
  Equiv.Perm (Fin 4)

private abbrev A :=
  alternatingGroup (Fin 4)

private def klein : Subgroup S
    where
  carrier := {g | Equiv.Perm.sign g = 1 ∧ g ^ 2 = 1}
  one_mem' := by simp
  mul_mem' :=
    (by decide +kernel :
      ∀ {a b : S},
        Equiv.Perm.sign a = 1 ∧ a ^ 2 = 1 →
          Equiv.Perm.sign b = 1 ∧ b ^ 2 = 1 →
            Equiv.Perm.sign (a * b) = 1 ∧ (a * b) ^ 2 = 1)
  inv_mem' :=
    (by decide +kernel :
      ∀ {a : S},
        Equiv.Perm.sign a = 1 ∧ a ^ 2 = 1 → Equiv.Perm.sign a⁻¹ = 1 ∧ (a⁻¹) ^ 2 = 1)

private def moved (g : S) : ℕ :=
  (Finset.univ.filter (fun i => g i ≠ i)).card

private noncomputable def mass (H : Subgroup S) : ℕ := by
  classical exact ∑ g ∈ (H : Set S).toFinset, moved g

private lemma stats :
    Nat.card A = 12 ∧ Nat.card klein = 4 ∧ mass A = 36 ∧ mass klein = 12 := by
  classical
  let a := Finset.univ.filter (fun g : S => Equiv.Perm.sign g = 1)
  let v := Finset.univ.filter (fun g : S => Equiv.Perm.sign g = 1 ∧ g ^ 2 = 1)
  have ea : (A : Set S).toFinset = a := by ext; simp [a, Equiv.Perm.mem_alternatingGroup]
  have ev : (klein : Set S).toFinset = v := by
    ext g
    simp only [Set.mem_toFinset, SetLike.mem_coe, v, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rfl
  have c : Nat.card klein = v.card := by
    rw [← ev, Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
  rw [nat_card_alternatingGroup, Nat.card_fin, c, mass, mass, ea, ev]; decide +kernel

private lemma massZero (H : Subgroup S) (z : mass H = 0) : H = ⊥ := by
  classical
  apply bot_unique; intro g hg; change g = 1
  have le :=
    Finset.single_le_sum
      (fun (k : S) (_h : k ∈ (H : Set S).toFinset) => Nat.zero_le (moved k))
      (show g ∈ (H : Set S).toFinset by simpa using hg)
  change moved g ≤ mass H at le; rw [z] at le; apply Equiv.ext; intro i; change g i = i
  by_contra ne
  have mem : i ∈ Finset.univ.filter (fun j => g j ≠ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, ne⟩
  have pos : 0 < moved g := Finset.card_pos.mpr ⟨i, mem⟩; omega

private lemma filtration (G : Subgroup S) (r : ℕ → Subgroup S) (down : Antitone r)
    (incl : r 0 ≤ G) (even : r 0 ≤ A) (odd : ¬G ≤ A) (four : 4 ∣ Nat.card (r 0))
    (three : 3 ∣ Nat.card (r 0)) (wild : ∃ j : ℕ, Nat.card (r 1) = 2 ^ j)
    (tame : ∃ k : ℕ, Odd k ∧ Nat.card (r 0) = Nat.card (r 1) * k)
    (artin : mass (r 0) + mass (r 1) + mass (r 2) ≤ 4 * Nat.card (r 0)) :
    G = ⊤ ∧ r 0 = A ∧ r 1 = klein ∧ ∀ j : ℕ, 2 ≤ j → r j = ⊥ := by
  have ⟨a, v, ma, mv⟩ := stats; have twelve : 12 ∣ Nat.card (r 0) := by omega
  have iz : r 0 = A :=
    Subgroup.eq_of_le_of_card_ge even (a ▸ Nat.le_of_dvd Nat.card_pos twelve)
  rw [iz] at incl artin tame
  have total : Nat.card S = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have Gsize := Subgroup.card_dvd_of_le incl; rw [a] at Gsize
  have divides := Subgroup.card_subgroup_dvd_card G; rw [total] at divides
  have gp : Nat.card G = 24 := by
    have check (n : ℕ) (dv : n ∣ 24) (t : 12 ∣ n) : n = 12 ∨ n = 24 := by
      have le := Nat.le_of_dvd (by decide : 0 < 24) dv; interval_cases n <;> norm_num at *
    rcases check _ divides Gsize with h | h
    · exact False.elim (odd (Subgroup.eq_of_le_of_card_ge incl (h.trans a.symm).le).ge)
    · exact h
  have sub : r 1 ≤ A := iz ▸ down (by decide : 0 ≤ 1)
  have dv := Subgroup.card_dvd_of_le sub; rw [a] at dv; obtain ⟨j, hj⟩ := wild
  obtain ⟨k, hk, e⟩ := tame; rw [a] at e
  have nd : ¬3 ∣ Nat.card (r 1) := by
    rw [hj]
    exact fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have w4 : Nat.card (r 1) = 4 := by
    have le := Nat.le_of_dvd (by decide : 0 < 12) dv
    obtain ⟨s, hs⟩ := hk; generalize ht : Nat.card (r 1) = n at *
    interval_cases n <;> norm_num at * <;> omega
  have wle : r 1 ≤ klein := by
    intro g hg
    have ord : g ^ 4 = 1 := by
      have o : (⟨g, hg⟩ : r 1) ^ Nat.card (r 1) = 1 := pow_card_eq_one'; rw [w4] at o
      exact congrArg Subtype.val o
    have sg := Equiv.Perm.mem_alternatingGroup.mp (sub hg)
    exact
      ⟨sg,
        (by decide +kernel : ∀ g : S, Equiv.Perm.sign g = 1 → g ^ 4 = 1 → g ^ 2 = 1) g sg
          ord⟩
  have wEq := Subgroup.eq_of_le_of_card_ge wle (by rw [w4, v])
  rw [wEq, ma, mv, a] at artin; have zero := massZero (r 2) (by omega)
  exact
    ⟨Subgroup.eq_top_of_card_eq G (gp.trans total.symm), iz, wEq, fun n hn =>
      bot_unique (zero ▸ down hn)⟩

private lemma quadraticResidue : Irreducible (X ^ 2 - X - 25 : (ZMod 2)[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (X ^ 2 - X - 25 : (ZMod 2)[X]).natDegree = 2 by compute_degree!]; decide
  · intro x; change ¬Polynomial.eval x _ = 0
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
    exact (by decide : ∀ x : ZMod 2, x ^ 2 - x - 25 ≠ 0) x

private lemma numbering {r : ℕ → Subgroup S} (i : r 0 = A) (w : r 1 = klein)
    (tail : ∀ j : ℕ, 2 ≤ j → r j = ⊥) :
    let phi (t : ℝ) :=
      (min t 1 * (Nat.card (r 1) : ℝ) + max (t - 1) 0 * (Nat.card (r 2) : ℝ)) /
        (Nat.card (r 0) : ℝ)
    let psi (u : ℝ) := if u ≤ 1 / 3 then 3 * u else 12 * u - 3
    phi 1 = 1 / 3 ∧
      1 + phi 1 = 4 / 3 ∧
        (∀ u : ℝ,
            0 ≤ u →
              phi (psi u) = u ∧
                r ⌈psi u⌉₊ = (if u = 0 then A else if u ≤ 1 / 3 then klein else ⊥)) ∧
          (Nat.card (r 0) - 1) + (Nat.card (r 1) - 1) = 14 ∧
            2 * ((Nat.card (r 0) - 1) + (Nat.card (r 1) - 1)) = 28 := by
  intro phi psi; have a := stats.1; have b := stats.2.1; have d := tail 2 le_rfl
  have value (t : ℝ) : phi t = (4 * min t 1 + max (t - 1) 0) / 12 := by
    dsimp only [phi]
    rw [i, w, d, a, b]; norm_num; ring
  have first : phi 1 = 1 / 3 := by rw [value]; norm_num
  refine ⟨first, by rw [first]; norm_num, ?_, by rw [i, w, a, b], by rw [i, w, a, b]⟩
  intro u pos; by_cases z : u = 0
  · subst u; norm_num [psi, value, i]
  by_cases low : u ≤ 1 / 3
  · have small : 3 * u ≤ 1 := by linarith
    have positive : 0 < 3 * u := by linarith [lt_of_le_of_ne pos (Ne.symm z)]
    have ceil : ⌈3 * u⌉₊ = 1 := by
      have x := Nat.ceil_pos.mpr positive
      have y : ⌈3 * u⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using small); omega
    simp only [psi, ite_eq_left low, ite_eq_right z, ceil, w, and_true, value,
      min_eq_left small, max_eq_right (by linarith : 3 * u - 1 ≤ 0)]
    ring
  · have hi : 1 < 12 * u - 3 := by linarith [lt_of_not_ge low]
    have ge : 2 ≤ ⌈12 * u - 3⌉₊ := by
      by_contra! h; have le : ⌈12 * u - 3⌉₊ ≤ 1 := by omega
      have x := Nat.ceil_le.mp le; norm_num at x; linarith
    simp only [psi, ite_eq_right low, ite_eq_right z, tail _ ge, and_true, value,
      min_eq_right hi.le, max_eq_left (by linarith : 0 ≤ 12 * u - 3 - 1)]
    ring

/-- **The upper break and the shifted slope of a dyadic quartic.** For the splitting
field of $X^4+2X+2$ over the dyadic rationals, inertia is the alternating group on
four letters and wild inertia is its Klein four subgroup. Use the faithful root
action, the Eisenstein total-ramification and permutation-conductor comparisons,
and the usual cubic resolvent action. The resolvent is $Y^3-8Y-4$; its roots have
valuation $2/3$ with $v(2)=1$, so three divides the inertia order. The quartic
discriminant is $16\cdot101$. Use the sign action on its square root and the
unramified lifting rule for the irreducible residual quadratic $Z^2-Z-25$.
Thus inertia acts evenly but the full decomposition group does not. Use also that
the first wild group has two-power order and odd index in inertia. The discriminant
exponent four bounds the sum of the permutation conductor terms; the first two
already contribute $3+1=4$, leaving no higher wild group.

For the **upper break**, extend lower groups to real indices by rounding up and
use the Herbrand integral starting at zero with integrand the reciprocal inertia
index. On the first unit interval it equals one third; afterwards it equals one
twelfth. The last nontrivial upper group is at $1/3$. The **shifted conductor
slope** is one plus that upper break, hence $4/3$. With the different formula
and residue degree two the closure different and discriminant exponents are
fourteen and twenty-eight, respectively.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_filtration.html#exer-no-Hasse-Arf-LMFDB),
§4.4, Exercise 2; Definitions 4.4.3, 4.4.6 and 4.4.10 for the indexing convention. -/
public theorem dyadic_quartic_inertia_herbrand_break_and_conductor_slope :
    (X ^ 4 + 2 * X + 2 : ℚ[X]).discr = 1616 ∧
      Irreducible (X ^ 4 + 2 * X + 2 : ℚ_[2][X]) ∧
        Irreducible (X ^ 3 - 8 * X - 4 : ℚ_[2][X]) ∧
          Irreducible (X ^ 2 - X - 25 : (ZMod 2)[X]) ∧
            (∀ (K : Type) [Field K] (y : K), y ^ 2 - y - 25 = 0 → (2 * y - 1) ^ 2 = 101) ∧
              (∀ (K : Type) [Field K] (a b c d : K),
                  a + b + c + d = 0 →
                    a * b + a * c + a * d + b * c + b * d + c * d = 0 →
                      a * b * c + a * b * d + a * c * d + b * c * d = -2 →
                        a * b * c * d = 2 →
                          ∀ x : K,
                            x ^ 3 - 8 * x - 4 =
                              (x - (a * b + c * d)) * (x - (a * c + b * d)) *
                                (x - (a * d + b * c))) ∧
                ∀ (G : Subgroup (Equiv.Perm (Fin 4)))
                  (r : ℕ → Subgroup (Equiv.Perm (Fin 4))),
                  Antitone r →
                    r 0 ≤ G →
                      r 0 ≤ alternatingGroup (Fin 4) →
                        ¬G ≤ alternatingGroup (Fin 4) →
                          4 ∣ Nat.card (r 0) →
                            ∀ v e : ℤ,
                              0 < e →
                                min (3 * e + v) (2 * e) ≤ 3 * v →
                                  min (3 * v) (3 * e + v) ≤ 2 * e →
                                    e.natAbs ∣ Nat.card (r 0) →
                                      (∃ j : ℕ, Nat.card (r 1) = 2 ^ j) →
                                        (∃ k : ℕ,
                                            Odd k ∧ Nat.card (r 0) = Nat.card (r 1) * k) →
                                          let m (H : Subgroup (Equiv.Perm (Fin 4))) : ℕ := by
                                            classical
                                              exact
                                              ∑
                                                g ∈
                                                  Finset.univ.filter
                                                    (fun g : Equiv.Perm (Fin 4) => g ∈ H),
                                                (Finset.univ.filter
                                                    (fun i => g i ≠ i)).card
                                          m (r 0) + m (r 1) + m (r 2) ≤
                                              4 * Nat.card (r 0) →
                                            let phi (t : ℝ) :=
                                              (min t 1 * (Nat.card (r 1) : ℝ) +
                                                  max (t - 1) 0 * (Nat.card (r 2) : ℝ)) /
                                                (Nat.card (r 0) : ℝ)
                                            let psi (u : ℝ) :=
                                              if u ≤ 1 / 3 then 3 * u else 12 * u - 3
                                            3 * v = 2 * e ∧
                                              G = ⊤ ∧
                                                r 0 = alternatingGroup (Fin 4) ∧
                                                  (∀ g,
                                                      g ∈ r 1 ↔
                                                        Equiv.Perm.sign g = 1 ∧
                                                          g ^ 2 = 1) ∧
                                                    (∀ j : ℕ, 2 ≤ j → r j = ⊥) ∧
                                                      phi 1 = 1 / 3 ∧
                                                        1 + phi 1 = 4 / 3 ∧
                                                          (∀ u : ℝ,
                                                              0 ≤ u →
                                                                phi (psi u) = u ∧
                                                                  r ⌈psi u⌉₊ =
                                                                    (if u = 0 then r 0
                                                                    else
                                                                      if u ≤ 1 / 3 then
                                                                        r 1
                                                                      else ⊥)) ∧
                                                            (Nat.card (r 0) - 1) +
                                                                  (Nat.card (r 1) - 1) =
                                                                14 ∧
                                                              2 *
                                                                  ((Nat.card (r 0) - 1) +
                                                                    (Nat.card (r 1) -
                                                                      1)) =
                                                                28 := by
  classical
  refine
    ⟨disc, quarticIrred, resolventIrred, quadraticResidue, fun _ _ y h => by
      linear_combination 4 * h, fun _ _ => resolventFactors, ?_⟩
  intro G r down incl even odd four v e hp l h div wild tame m bound
  obtain ⟨eq, d⟩ := slope v e hp l h
  have three : 3 ∣ Nat.card (r 0) :=
    dvd_trans (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr d) div
  have mEq (H) : m H = mass H := by dsimp [m, mass]; congr 1; ext g; simp
  simp only [mEq] at bound
  obtain ⟨g, iz, wi, t⟩ := filtration G r down incl even odd four three wild tame bound
  obtain ⟨breakVal, shifted, gr, diff, df⟩ := numbering iz wi t
  exact
    ⟨eq, g, iz, fun s => wi ▸ Iff.rfl, t, breakVal, shifted, fun u hu => by
      simpa only [iz, wi] using gr u hu, diff, df⟩


end RamificationGroup

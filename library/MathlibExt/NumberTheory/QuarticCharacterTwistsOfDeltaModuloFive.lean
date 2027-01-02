/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Tactic

/-!
# Quartic twists of the modular discriminant modulo five
-/

namespace DirichletCharacter
open Complex Finset
open scoped ModularForm ComplexConjugate
private instance quarticModFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev F :=
  ZMod 5

private abbrev Ch :=
  DirichletCharacter ℂ 5

private def parts (x : F) : ℤ × ℤ :=
  ![(0, 0), (1, 0), (0, 1), (0, -1), (-1, 0)] ⟨x.val, x.val_lt⟩

private noncomputable def val5 (x : F) : ℂ :=
  (parts x).1 + (parts x).2 * I

private noncomputable def quartic : Ch
    where
  toFun := val5
  map_one' := by simp [val5, show parts 1 = (1, 0) by decide]
  map_mul' := by
    intro x y
    have h :
      parts (x * y) =
        ((parts x).1 * (parts y).1 - (parts x).2 * (parts y).2,
          (parts x).1 * (parts y).2 + (parts x).2 * (parts y).1) :=
      (by decide +kernel :
          ∀ x y : F,
            parts (x * y) =
              ((parts x).1 * (parts y).1 - (parts x).2 * (parts y).2,
                (parts x).1 * (parts y).2 + (parts x).2 * (parts y).1))
        x y
    dsimp only [val5]; rw [h]; push_cast
    linear_combination -((parts x).2 : ℂ) * ((parts y).2 : ℂ) * I_sq
  map_nonunit' := by
    intro x hx; rw [isUnit_iff_ne_zero, not_not] at hx; subst x
    simp [val5, show parts 0 = (0, 0) by decide]

private lemma atTwo : quartic 2 = I := by
  change val5 2 = I
  simp [val5, show parts 2 = (0, 1) by decide]

private lemma atMinus : quartic (-1) = -1 := by
  change val5 (-1) = -1
  norm_num [val5, show parts (-1) = (-1, 0) by decide]

private noncomputable abbrev psi : AddChar F ℂ :=
  ZMod.stdAddChar

private noncomputable abbrev G (χ : Ch) :=
  gaussSum χ psi

private lemma characterData :
    quartic 2 = I ∧
      quartic (-1) = -1 ∧
        quartic⁻¹ (-1) = -1 ∧
          (∀ x : F, quartic⁻¹ x = conj (quartic x)) ∧
            quartic.IsPrimitive ∧ orderOf quartic = 4 := by
  have h (x : F) : quartic x = val5 x := rfl
  have iv (x : F) : quartic⁻¹ x = quartic (x⁻¹) := MulChar.inv_apply' _ _
  have uni : IsUnit (2 : F) := isUnit_iff_ne_zero.mpr (by decide)
  have ng : quartic ≠ 1 := by
    intro eq; have v := congrArg (fun χ : Ch => χ (2 : F)) eq
    rw [atTwo, MulChar.one_apply uni] at v; have z := congrArg Complex.im v; norm_num at z
  have inv : ∀ x : F, quartic⁻¹ x = conj (quartic x) := by
    intro x; rw [iv, h, h]
    have pair : parts x⁻¹ = ((parts x).1, -(parts x).2) :=
      (by decide +kernel : ∀ x : F, parts x⁻¹ = ((parts x).1, -(parts x).2)) x
    simp [val5, pair]
  have square : quartic * quartic ≠ 1 := by
    intro eq
    have v := congrArg (fun χ : Ch => χ (2 : F)) eq
    rw [MulChar.mul_apply, atTwo, MulChar.one_apply uni, I_mul_I] at v; norm_num at v
  have fourth : quartic ^ 4 = 1 := by
    apply DFunLike.ext; intro x; by_cases z : x = 0
    · subst x
      exact
        (MulChar.map_nonunit _ (not_isUnit_zero)).trans
          (MulChar.map_nonunit _ (not_isUnit_zero)).symm
    · have cases :
        parts x = (1, 0) ∨ parts x = (0, 1) ∨ parts x = (0, -1) ∨ parts x = (-1, 0) :=
        (by decide +kernel :
            ∀ x : F,
              x ≠ 0 →
                parts x = (1, 0) ∨
                  parts x = (0, 1) ∨ parts x = (0, -1) ∨ parts x = (-1, 0))
          x z
      rw [MulChar.pow_apply' quartic (by decide : (4 : ℕ) ≠ 0),
        MulChar.one_apply (isUnit_iff_ne_zero.mpr z), h]
      rcases cases with eq | eq | eq | eq <;> norm_num [val5, eq, I_sq, pow_succ]
  refine ⟨atTwo, atMinus, ?_, inv, ?_, ?_⟩
  · rw [inv, atMinus]; simp
  · exact
      ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _
            quartic.conductor_dvd_level).resolve_left
        (fun eq => ng (eq_one_iff_conductor_eq_one.mpr eq))
  · apply orderOf_eq_of_pow_and_pow_div_prime fourth; intro p hp div
    have eq : p = 2 :=
      (by decide +kernel : ∀ q : Fin 5, q.val.Prime → q.val ∣ 4 → q.val = 2)
        ⟨p, by have := Nat.le_of_dvd (by decide : 0 < 4) div; omega⟩ hp div
    rw [eq]; simpa [pow_two] using square

private lemma jac : jacobiSum quartic quartic = -1 - 2 * I := by
  have co (x : F) : quartic x = val5 x := rfl
  have tot :
    (∑ x : F, ((parts x).1 * (parts (1 - x)).1 - (parts x).2 * (parts (1 - x)).2)) = -1 ∧
      (∑ x : F, ((parts x).1 * (parts (1 - x)).2 + (parts x).2 * (parts (1 - x)).1)) =
        -2 :=
    by decide +kernel
  have prod (x y : F) :
    quartic x * quartic y =
      (((parts x).1 * (parts y).1 - (parts x).2 * (parts y).2 : ℤ) : ℂ) +
        (((parts x).1 * (parts y).2 + (parts x).2 * (parts y).1 : ℤ) : ℂ) * I := by
    rw [co, co]; dsimp [val5]; push_cast
    linear_combination ((parts x).2 : ℂ) * ((parts y).2 : ℂ) * I_sq
  rw [jacobiSum]; simp_rw [prod]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum, ← Int.cast_sum, tot.1,
    tot.2]
  norm_num; ring

private lemma gaussData (quadratic : G (quartic * quartic) = (Real.sqrt 5 : ℂ)) :
    G quartic * G quartic⁻¹ = -5 ∧ (G quartic) ^ 2 = (Real.sqrt 5 : ℂ) * (-1 - 2 * I) := by
  have ng : quartic ≠ 1 := by
    intro eq; have h := characterData.2.2.2.2.2
    rw [eq, orderOf_one] at h; omega
  have sq : quartic * quartic ≠ 1 := by
    intro eq
    have h := orderOf_dvd_of_pow_eq_one (show quartic ^ 2 = 1 by rw [pow_two, eq])
    rw [characterData.2.2.2.2.2] at h; omega
  have pr := gaussSum_mul_gaussSum_eq_card ng (ZMod.isPrimitive_stdAddChar 5)
  have sign := mul_gaussSum_inv_eq_gaussSum quartic⁻¹ psi
  rw [characterData.2.2.1] at sign; rw [ZMod.card] at pr
  have jj := jacobiSum_mul_nontrivial sq psi
  change G (quartic * quartic) * jacobiSum quartic quartic = G quartic * G quartic at jj
  rw [quadratic, jac] at jj; refine ⟨?_, by rw [pow_two, ← jj]⟩
  change gaussSum quartic psi * gaussSum quartic⁻¹ psi = -5; rw [← sign]
  linear_combination -pr

private noncomputable abbrev D : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 ModularForm.discriminant

private noncomputable abbrev twist (χ : Ch) : PowerSeries ℂ :=
  PowerSeries.mk fun n => PowerSeries.coeff n D * χ n

private noncomputable abbrev translated (χ : Ch) : PowerSeries ℂ :=
  ∑ b : F, χ⁻¹ b • (PowerSeries.rescale (psi b) D)

private lemma translate (χ : Ch) (prim : χ.IsPrimitive) :
    translated χ = G χ⁻¹ • twist χ := by
  ext n; have gs := gaussSum_mulShift_of_isPrimitive psi prim.inv (n : F)
  rw [inv_inv] at gs
  have phases (b : F) : psi b ^ n = (psi.mulShift (n : F)) b := by
    rw [AddChar.mulShift_apply, ← AddChar.map_nsmul_eq_pow]; congr 1
    simp [nsmul_eq_mul, mul_comm]
  change PowerSeries.coeff n (∑ b : F, _) = _; rw [map_sum, PowerSeries.coeff_smul]
  simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_rescale, twist,
    PowerSeries.coeff_mk, phases]
  calc
    _ = (∑ b : F, χ⁻¹ b * (psi.mulShift (n : F)) b) * PowerSeries.coeff n D := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; ring
    _ = _ := by
      change gaussSum χ⁻¹ (psi.mulShift (n : F)) * PowerSeries.coeff n D = _
      rw [gs]; ring

private noncomputable abbrev rt : ℂ :=
  (Real.sqrt 5 : ℝ)

private noncomputable abbrev ep : ℂ :=
  (-1 - 2 * I) / rt

private noncomputable abbrev em : ℂ :=
  (-1 + 2 * I) / rt

private lemma rootNumbers (quadratic : G (quartic * quartic) = rt) :
    quartic (-1) * G quartic / G quartic⁻¹ = ep ∧
      quartic⁻¹ (-1) * G quartic⁻¹ / G quartic = em ∧ ep * em = 1 ∧ conj ep = em := by
  obtain ⟨prod, sq⟩ := gaussData quadratic
  have ng : G quartic ≠ 0 := fun h => by rw [h, zero_mul] at prod; norm_num at prod
  have nb : G quartic⁻¹ ≠ 0 := fun h => by rw [h, mul_zero] at prod; norm_num at prod
  have sq5 : rt ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have rr : rt ≠ 0 := by intro h; rw [h] at sq5; norm_num at sq5
  have ee : ep * em = 1 := by
    dsimp only [ep, em]; field_simp
    linear_combination -4 * I_sq - sq5
  have e1 : quartic (-1) * G quartic / G quartic⁻¹ = ep := by
    rw [atMinus]
    dsimp only [ep]; field_simp; apply mul_left_cancel₀ ng
    linear_combination -rt * sq + (1 + 2 * I) * prod + (1 + 2 * I) * sq5
  have e2 : quartic⁻¹ (-1) * G quartic⁻¹ / G quartic = em := by
    apply
      mul_left_cancel₀ (a := ep) (left_ne_zero_of_mul (by rw [ee]; exact one_ne_zero))
    rw [ee, ← e1, atMinus, characterData.2.2.1]; field_simp
  exact ⟨e1, e2, ee, by simp [ep, em, rt, map_ofNat]⟩

private lemma symmetries (L M : ℂ → ℂ) (Lsym : ∀ s, L s = ep * M (12 - s))
    (Msym : ∀ s, M s = em * L (12 - s)) (unit : ep * em = 1) (s : ℂ) :
    (L s + ep * M s = L (12 - s) + ep * M (12 - s)) ∧
      (L s - ep * M s = -(L (12 - s) - ep * M (12 - s))) := by
  have e : ep * M s = L (12 - s) := by rw [Msym s, ← mul_assoc, unit, one_mul]
  constructor
  · linear_combination Lsym s + e
  · linear_combination Lsym s - e

/-- **The two quartic twists of the discriminant modulo five.**
Choose the character sending two to $i$, extended by zero on multiples of five, and the
additive character sending one to $\exp(2\pi i/5)$. The two primitive quartic twists
have coefficients $\tau(n)\chi(n)$ and $\tau(n)\overline{\chi(n)}$. Each twist is also
a weighted sum of the five translates of the discriminant by fifths, divided by the
Gauss sum of the conjugate character. The quartic Jacobi sum is $-1-2i$.

For the analytic conclusion, assume the positive quadratic Gauss sum is $\sqrt5$.
Take entire continuations of the two completed Dirichlet series, normalized on the right
half-plane by $(5/(2\pi))^s\Gamma(s)$. Assume Milne's primitive-twist functional equation
for each character: the completion at $s$ is the other completion at $12-s$ multiplied
by the character at minus one times the ratio of its Gauss sum to the other Gauss sum
(the untwisted sign is plus one). These functional equations are inputs, not conclusions
about analytic continuation. The multipliers are then $\varepsilon=(-1-2i)/\sqrt5$ and
its conjugate. Adding or subtracting $\varepsilon$ times the second completion from the
first gives signs plus and minus, respectively. The difference vanishes at six; no
vanishing of either individual twist is asserted.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
v1.31, §9, the Fourier and Gauss-sum twist on p. 103 and Theorem 9.5, p. 104, applied to
the discriminant in §4, pp. 57–58. The explicit phases and central relation are deductions.
-/
public theorem quartic_character_twists_of_delta_modulo_five :
    let series := UpperHalfPlane.qExpansion 1 ModularForm.discriminant
    let twist (χ : DirichletCharacter ℂ 5) : PowerSeries ℂ :=
      PowerSeries.mk fun n => PowerSeries.coeff n series * χ n
    let g (χ : DirichletCharacter ℂ 5) := gaussSum χ ZMod.stdAddChar
    let ε : ℂ := (-1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ)
    let completes (χ : DirichletCharacter ℂ 5) (L : ℂ → ℂ) :=
      Differentiable ℂ L ∧
        ∀ s : ℂ,
          8 < s.re →
            L s =
              (5 / (2 * Real.pi) : ℂ) ^ s * Complex.Gamma s *
                LSeries (fun n => PowerSeries.coeff n (twist χ)) s
    ∃ χ : DirichletCharacter ℂ 5,
      χ 2 = I ∧
        χ.IsPrimitive ∧
          orderOf χ = 4 ∧
            (∀ x : ZMod 5, χ⁻¹ x = conj (χ x)) ∧
              jacobiSum χ χ = -1 - 2 * I ∧
                (∀ θ : DirichletCharacter ℂ 5,
                    θ = χ ∨ θ = χ⁻¹ →
                      ∑ b : ZMod 5,
                          θ⁻¹ b • PowerSeries.rescale (ZMod.stdAddChar b) series =
                        g θ⁻¹ • twist θ) ∧
                  (g (χ * χ) = (Real.sqrt 5 : ℂ) →
                    χ (-1) * g χ / g χ⁻¹ = ε ∧
                      χ⁻¹ (-1) * g χ⁻¹ / g χ = conj ε ∧
                        ∀ L M : ℂ → ℂ,
                          completes χ L →
                            completes χ⁻¹ M →
                              (∀ s, L s = (χ (-1) * g χ / g χ⁻¹) * M (12 - s)) →
                                (∀ s, M s = (χ⁻¹ (-1) * g χ⁻¹ / g χ) * L (12 - s)) →
                                  (∀ s,
                                      L s = ε * M (12 - s) ∧
                                        M s = conj ε * L (12 - s) ∧
                                          L s + ε * M s = L (12 - s) + ε * M (12 - s) ∧
                                            L s - ε * M s =
                                              -(L (12 - s) - ε * M (12 - s))) ∧
                                    L 6 - ε * M 6 = 0) := by
  classical
  intro series tw g eps completes
  obtain ⟨two, neg, ineg, inv, prim, ord⟩ := characterData
  refine ⟨quartic, two, prim, ord, inv, jac, ?_, ?_⟩
  · intro θ mem; rcases mem with rfl | rfl
    · exact translate _ prim
    · exact translate _ prim.inv
  · intro quad; obtain ⟨p, m, unit, cj⟩ := rootNumbers quad
    refine ⟨p, m.trans cj.symm, ?_⟩
    intro L M _ _ f b
    change ∀ s, L s = (quartic (-1) * G quartic / G quartic⁻¹) * M (12 - s) at f
    change ∀ s, M s = (quartic⁻¹ (-1) * G quartic⁻¹ / G quartic) * L (12 - s) at b
    simp only [p] at f; simp only [m] at b; constructor
    · intro s
      exact
        ⟨f s, by simpa only [show conj eps = em from cj] using b s,
          symmetries L M f b unit s⟩
    · have h := f 6; norm_num at h; exact sub_eq_zero.mpr h


end DirichletCharacter

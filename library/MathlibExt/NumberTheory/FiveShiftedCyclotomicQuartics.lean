/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-!
# Five splitting groups in one shifted cyclotomic family

## References

* J. S. Milne, *Fields and Galois Theory*, Exercise 5-1 and its solution.
-/
namespace Polynomial
open Module IntermediateField
noncomputable section
private abbrev f {R : Type*} [CommRing R] (a : R) : R[X] :=
  X ^ 4 + X ^ 3 + X ^ 2 + X + C a

private abbrev cub {R : Type*} [CommRing R] : R[X] :=
  X ^ 3 + 2 * X ^ 2 + 3 * X + 4

private abbrev res {R : Type*} [CommRing R] : R[X] :=
  X ^ 3 - X ^ 2 + 5 * X - 4

private lemma cycl {R : Type*} [CommRing R] : f (1 : R) = cyclotomic 5 R := by
  let pf : Fact (Nat.Prime 5) := ⟨by decide⟩; rw [cyclotomic_prime]
  simp [f, Finset.sum_range_succ]; ring

private lemma fifth : Nonempty ((f (1 : ℚ)).Gal ≃* (ZMod 5)ˣ) := by
  rw [cycl]
  let cyc : IsCyclotomicExtension { 5 } ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  exact
    ⟨galCyclotomicEquivUnitsZMod (L := CyclotomicField 5 ℚ)
        (cyclotomic.irreducible_rat (by decide : 0 < 5))⟩

private lemma addFactors (g h : ℚ[X]) (hm : h ≠ 0) (hg : g ≠ 0) (sp : h.Splits) :
    Nonempty ((g * h).Gal ≃* g.Gal) := by
  let K := g.SplittingField
  let sf : (g * h).IsSplittingField ℚ K :=
    ⟨by rw [Polynomial.map_mul]; exact (SplittingField.splits g).mul (sp.map _), by
      rw [eq_top_iff, ← IsSplittingField.adjoin_rootSet K g]; apply Algebra.adjoin_mono
      intro x hx
      exact
        (mem_rootSet_of_ne (mul_ne_zero hg hm)).mpr
          (by rw [map_mul, aeval_eq_zero_of_mem_rootSet hx, zero_mul])⟩
  exact ⟨(IsSplittingField.algEquiv K (g * h)).symm.autCongr⟩

private lemma zeroCase : Nat.card (f (0 : ℚ)).Gal = 2 := by
  let g : ℚ[X] := X ^ 2 + 1; let h : ℚ[X] := X * (X + 1)
  have sp : h.Splits := Splits.X.mul (by simpa using (Splits.X_sub_C (-1 : ℚ)))
  have eg : f (0 : ℚ) = g * h := by simp [f, g, h]; ring
  let ir : Irreducible g := by
    apply
      irreducible_of_degree_le_three_of_not_isRoot
        (by rw [show g.natDegree = 2 by dsimp [g]; compute_degree!]; decide)
    intro x hx; have z : x ^ 2 + 1 = 0 := by simpa [g, IsRoot.def] using hx
    nlinarith [sq_nonneg x]
  rw [eg]
  obtain ⟨e⟩ :=
    addFactors g h (show h ≠ 0 from (show h.Monic by dsimp [h]; monicity!).ne_zero)
      ir.ne_zero sp
  rw [Nat.card_congr e.toEquiv]
  let fs : Fact ((g.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  let ac := Gal.galActionHom g ℂ
  have inj := Gal.galActionHom_injective g ℂ
  have rt :=
    (card_rootSet_eq_natDegree ir.separable
          (IsAlgClosed.splits _ : (g.map (algebraMap ℚ ℂ)).Splits)).trans
      (show g.natDegree = 2 by dsimp [g]; compute_degree!)
  have up := Nat.card_le_card_of_injective ac inj
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := g.rootSet ℂ), rt] at up
  have div := Polynomial.Irreducible.natDegree_dvd_finrank ir (SplittingField.splits g)
  rw [← Gal.card_of_separable ir.separable,
    show g.natDegree = 2 by dsimp [g]; compute_degree!] at div
  have pos := Nat.card_pos (α := g.Gal); change Nat.card g.Gal ≤ 2 at up; omega

private lemma irrCub : Irreducible (cub : ℚ[X]) := by
  have m : (cub : ℤ[X]).Monic := by dsimp [cub]; monicity!
  have i : Irreducible (cub : (ZMod 3)[X]) := by
    have deg3 : (cub : (ZMod 3)[X]).natDegree = 3 := by dsimp [cub]; compute_degree!
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg3]; decide)
    intro y h
    exact
      (by decide +kernel : ∀ y : ZMod 3, y ^ 3 + 2 * y ^ 2 + 3 * y + 4 ≠ 0) y
        (by simpa [cub, IsRoot.def] using h)
  have H :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ m
      (by simpa [cub, map_ofNat] using i)
  simpa [cub, map_ofNat] using
    (m.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp H

private lemma minusFour : Nonempty ((f (-4 : ℚ)).Gal ≃* Equiv.Perm (Fin 3)) := by
  let c : ℚ[X] := cub
  have fact : f (-4 : ℚ) = c * (X - 1) := by simp [f, c, cub, C_ofNat]; ring
  rw [fact]
  obtain ⟨e⟩ :=
    addFactors c (X - 1) (by simpa using (X_sub_C_ne_zero (1 : ℚ))) irrCub.ne_zero
      (by simpa using Splits.X_sub_C (1 : ℚ))
  have d : c.natDegree = 3 := by dsimp [c, cub]; compute_degree!
  have rt :=
    (card_rootSet_eq_natDegree irrCub.separable
          (IsAlgClosed.splits _ : (c.map (algebraMap ℚ ℂ)).Splits)).trans
      d
  have z : IsEmpty (c.derivative.rootSet ℝ) :=
    ⟨fun y => by
      have h := aeval_eq_zero_of_mem_rootSet y.prop
      norm_num [c, cub, derivative_add, derivative_mul, derivative_X_pow, map_ofNat] at h
      nlinarith [sq_nonneg (3 * (y : ℝ) + 2)]⟩
  have ub := card_rootSet_le_derivative c
  rw [Fintype.card_of_isEmpty (α := c.derivative.rootSet ℝ)] at ub
  change Fintype.card (c.rootSet ℂ) = 3 at rt
  have bij :=
    Gal.galActionHom_bijective_of_prime_degree' (p := c) irrCub (by rw [d]; decide)
      (by omega) (by omega)
  exact
    ⟨e.trans
        ((MulEquiv.ofBijective _ bij).trans (Fintype.equivFinOfCardEq rt).permCongrHom)⟩

private abbrev A :=
  QuadraticAlgebra ℚ (-2) 0

private abbrev K :=
  QuadraticAlgebra A (-7) 0

private instance shiftedQuarticMinusTwoFact : Fact (∀ x : ℚ, x ^ 2 ≠ -2 + 0 * x) :=
  ⟨by intro x h; nlinarith [sq_nonneg x]⟩

private instance shiftedQuarticMinusSevenFact : Fact (∀ x : A, x ^ 2 ≠ -7 + 0 * x) :=
  ⟨by
    rintro ⟨a, b⟩ h; rw [zero_mul, add_zero, pow_two] at h
    have hr := congrArg QuadraticAlgebra.re h; have hi := congrArg QuadraticAlgebra.im h
    change a * a + (-2) * b * b = -7 at hr; change a * b + b * a + 0 * b * b = 0 at hi
    have z : a * b = 0 := by linarith
    rcases mul_eq_zero.mp z with e | e
    · subst a; have h : IsSquare (7 / 2 : ℚ) := ⟨b, by linear_combination hr / 2⟩
      norm_num at h
    · subst b; nlinarith [sq_nonneg a]⟩

private abbrev s : K :=
  QuadraticAlgebra.C (QuadraticAlgebra.omega : A)

private abbrev t : K :=
  QuadraticAlgebra.omega

private lemma allgen (W : Subalgebra ℚ K) (hs : s ∈ W) (ht : t ∈ W) : W = ⊤ := by
  apply Algebra.eq_top_iff.mpr; intro v
  have mem (a : A) : QuadraticAlgebra.C a ∈ W := by
    have eq :
      (QuadraticAlgebra.C a : K) = algebraMap ℚ K a.re + algebraMap ℚ K a.im * s := by
      change (⟨a, 0⟩ : K) = ⟨⟨a.re, 0⟩, 0⟩ + ⟨⟨a.im, 0⟩, 0⟩ * ⟨⟨0, 1⟩, 0⟩
      ext <;>
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, mul_zero, zero_add,
          add_zero, mul_one]
    rw [eq]; exact W.add_mem (W.algebraMap_mem _) (W.mul_mem (W.algebraMap_mem _) hs)
  have eq : v = QuadraticAlgebra.C v.re + QuadraticAlgebra.C v.im * t := by
    ext <;>
      simp [t, QuadraticAlgebra.omega, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [eq]; exact W.add_mem (mem _) (W.mul_mem (mem _) ht)

private lemma twelve : IsKleinFour (f (12 : ℚ)).Gal := by
  let g := f (12 : ℚ)
  let roots : Fin 4 → K := ![1 + s, 1 - s, (-3 + t) / 2, (-3 - t) / 2]
  have qs : s ^ 2 = -2 := by decide +kernel
  have qt : t ^ 2 = -7 := by decide +kernel
  have fact : g.map (algebraMap ℚ K) = ∏ i : Fin 4, (X - C (roots i)) := by
    have H (w : K) :
      w ^ 4 + w ^ 3 + w ^ 2 + w + 12 =
        (w - (1 + s)) * (w - (1 - s)) * (w - ((-3 + t) / 2)) * (w - ((-3 - t) / 2)) :=
      by linear_combination (w ^ 2 + 3 * w + 4) * qs + ((w - 1) ^ 2 - s ^ 2) * qt / 4
    apply Polynomial.funext; intro w
    simpa [g, f, roots, Fin.prod_univ_succ, map_ofNat, mul_assoc] using H w
  have sf : g.IsSplittingField ℚ K :=
    ⟨by rw [fact]; exact Splits.prod (fun _ _ => Splits.X_sub_C _),
      by
      let W := Algebra.adjoin ℚ (g.rootSet K)
      have root (i : Fin 4) : roots i ∈ W := by
        apply Algebra.subset_adjoin
        apply mem_rootSet.mpr
        refine ⟨(show g.Monic by dsimp [g, f]; monicity!).ne_zero, ?_⟩
        rw [aeval_def, ← eval_map, fact, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      apply allgen
      · have H := W.sub_mem (root 0) W.one_mem
        exact (show roots 0 - 1 = s by simp [roots]) ▸ H
      · have H := W.add_mem (W.mul_mem (W.natCast_mem 2) (root 2)) (W.natCast_mem 3)
        exact (show 2 * roots 2 + 3 = t by dsimp [roots]; ring) ▸ H⟩
  let := sf; let e := (IsSplittingField.algEquiv K g).autCongr
  have d : finrank ℚ K = 4 := by
    rw [← Module.finrank_mul_finrank ℚ A K, QuadraticAlgebra.finrank_eq_two,
      QuadraticAlgebra.finrank_eq_two]
  let fin := FiniteDimensional.of_finrank_pos (K := ℚ) (V := K) (by rw [d]; decide)
  have ng : Normal ℚ K := Normal.of_isSplittingField g
  let gal : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, ng⟩
  have c : Nat.card g.Gal = 4 :=
    (Nat.card_congr e.symm.toEquiv).trans ((IsGalois.card_aut_eq_finrank _ _).trans d)
  have invol (a : K ≃ₐ[ℚ] K) (w : K) (n : ℚ) (h : w ^ 2 = algebraMap ℚ K n) :
    a (a w) = w := by
    have g : a w ^ 2 = w ^ 2 := by rw [← map_pow, h, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with e | e <;> simp [e]
  have expK (v : K ≃ₐ[ℚ] K) : v ^ 2 = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply
      AlgHom.ext_of_adjoin_eq_top (s := { s, t })
        (allgen _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)))
    rintro w (rfl | h)
    · exact invol v s (-2) qs
    · obtain rfl := Set.mem_singleton_iff.mp h; exact invol v t (-7) qt
  have exp (a : g.Gal) : a ^ 2 = 1 := by
    obtain ⟨v, rfl⟩ := e.surjective a
    exact (map_pow e v 2).symm.trans ((congrArg e (expK v)).trans (map_one e))
  refine ⟨c, ?_⟩; have dvd := Monoid.exponent_dvd_of_forall_pow_eq_one exp
  rcases (Nat.dvd_prime Nat.prime_two).mp dvd with h | h
  · have ss : Subsingleton g.Gal :=
      ⟨fun a b => by
        have ha := Monoid.pow_exponent_eq_one a
        have hb := Monoid.pow_exponent_eq_one b; rw [h, pow_one] at ha hb
        exact ha.trans hb.symm⟩
    have := Nat.card_of_subsingleton (1 : g.Gal); omega
  · exact h

private lemma irFour : Irreducible (f (-1 : ℚ)) := by
  let P := f (-1 : ℤ); have m : P.Monic := by dsimp [P, f]; monicity!
  have ir : Irreducible (cyclotomic 5 (ZMod 2)) := by
    apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (n := 5) (by decide) dvd_rfl
    rw [natDegree_cyclotomic]; symm
    change orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)) = 4
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel); intro p hp h
    obtain rfl :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
    decide +kernel
  have mp (k : ℤ) : (f k).map (Int.castRingHom (ZMod 2)) = f (k : ZMod 2) := by
    simp only [f, Polynomial.map_add, Polynomial.map_pow, map_X, map_C,
      Int.coe_castRingHom]
  have ex : P.map (Int.castRingHom (ZMod 2)) = cyclotomic 5 (ZMod 2) :=
    (mp (-1)).trans ((congrArg f (by decide : ((-1 : ℤ) : ZMod 2) = 1)).trans cycl)
  have h := Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ m (ex ▸ ir)
  simpa [P, f] using (m.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h

private lemma irRes : Irreducible (res : ℚ[X]) := by
  have mon : (res : ℤ[X]).Monic := by dsimp [res]; monicity!
  have ir : Irreducible (res : (ZMod 3)[X]) := by
    have deg3 : (res : (ZMod 3)[X]).natDegree = 3 := by dsimp [res]; compute_degree!
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg3]; decide)
    intro x h
    exact
      (by decide +kernel : ∀ x : ZMod 3, x ^ 3 - x ^ 2 + 5 * x - 4 ≠ 0) x
        (by simpa [res, IsRoot.def] using h)
  have h :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mon
      (by simpa [res, map_ofNat] using ir)
  simpa [res, map_ofNat] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h

private lemma splitRes :
    ((res : ℚ[X]).map (algebraMap ℚ (f (-1 : ℚ)).SplittingField)).Splits := by
  classical
  let L := (f (-1 : ℚ)).SplittingField; let g := f (-1 : L)
  have sp : g.Splits := by
    simpa [g, f, map_ofNat] using SplittingField.splits (f (-1 : ℚ))
  have mon : g.Monic := by dsimp [g, f]; monicity!
  have len : g.roots.card = 4 :=
    sp.natDegree_eq_card_roots.symm.trans (by dsimp [g, f]; compute_degree!)
  obtain ⟨a, b, c, d, h⟩ := Multiset.card_eq_four.mp len
  have pol := sp.eq_prod_roots_of_monic mon
  change g.roots = a ::ₘ b ::ₘ c ::ₘ { d } at h; rw [h] at pol
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton] at pol
  let A := a + b + c + d; let B := a * b + a * c + a * d + b * c + b * d + c * d
  let C₃ := a * b * c + a * b * d + a * c * d + b * c * d; let D := a * b * c * d
  have expanded : g = X ^ 4 - C A * X ^ 3 + C B * X ^ 2 - C C₃ * X + C D := by
    rw [pol]
    simp [A, B, C₃, D]; ring
  have eqs : A = -1 ∧ B = 1 ∧ C₃ = -1 ∧ D = -1 := by
    have eqn (j : ℕ) := congrArg (fun v : L[X] => v.coeff j) expanded
    refine ⟨?_, ?_, ?_, ?_⟩
    · have H := eqn 3
      norm_num [g, f, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at H
      linear_combination H
    · have H := eqn 2
      norm_num [g, f, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at H
      linear_combination -H
    · have H := eqn 1
      norm_num [g, f, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at H
      linear_combination H
    · have H := eqn 0
      norm_num [g, f, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at H
      linear_combination -H
  let u := a * b + c * d; let v := a * c + b * d; let w := a * d + b * c
  have e1 : u + v + w = 1 := by dsimp [u, v, w]; linear_combination eqs.2.1
  have e2 : u * v + u * w + v * w = 5 := by
    dsimp [u, v, w]
    linear_combination C₃ * eqs.1 - eqs.2.2.1 - 4 * eqs.2.2.2
  have e3 : u * v * w = 4 := by
    dsimp [u, v, w]
    linear_combination
      (A - 1) * D * eqs.1 + (1 - 4 * B) * eqs.2.2.2 + (C₃ - 1) * eqs.2.2.1 + 4 * eqs.2.1
  have fact : (res : ℚ[X]).map (algebraMap ℚ L) = (X - C u) * (X - C v) * (X - C w) := by
    have h1 := congrArg (C : L →+* L[X]) e1; have h2 := congrArg (C : L →+* L[X]) e2
    have h3 := congrArg (C : L →+* L[X]) e3
    simp only [map_add, map_mul, map_ofNat, map_one] at h1 h2 h3; simp [res]
    linear_combination X ^ 2 * h1 - X * h2 + h3
  rw [fact]; exact ((Splits.X_sub_C _).mul (.X_sub_C _)).mul (.X_sub_C _)

private lemma twoReal : Fintype.card ((f (-1 : ℚ)).rootSet ℝ) = 2 := by
  classical
  let g := f (-1 : ℚ); have ub := card_rootSet_le_derivative g
  have ub' := card_rootSet_le_derivative g.derivative
  have empty : IsEmpty (g.derivative.derivative.rootSet ℝ) :=
    ⟨by
      intro y; have e := aeval_eq_zero_of_mem_rootSet y.prop
      norm_num [g, f, derivative_add, derivative_mul, derivative_X_pow, map_ofNat] at e
      nlinarith [sq_nonneg (4 * (y : ℝ) + 1)]⟩
  rw [Fintype.card_of_isEmpty (α := g.derivative.derivative.rootSet ℝ)] at ub'
  let v (x : ℝ) := x ^ 4 + x ^ 3 + x ^ 2 + x - 1; have c : Continuous v := by fun_prop
  obtain ⟨a, ha, ea⟩ :=
    intermediate_value_Icc' (show (-2 : ℝ) ≤ 0 by norm_num) c.continuousOn
      (show (0 : ℝ) ∈ _ from by norm_num [Set.mem_Icc, v])
  obtain ⟨b, hb, eb⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num) c.continuousOn
      (show (0 : ℝ) ∈ _ from by norm_num [Set.mem_Icc, v])
  have ne : a ≠ b := by
    rintro rfl; have : a = 0 := le_antisymm ha.2 hb.1; subst a
    norm_num [v] at ea
  have ra : a ∈ g.rootSet ℝ :=
    (mem_rootSet_of_ne irFour.ne_zero).mpr
      (by simpa [g, f, v, map_ofNat, sub_eq_add_neg] using ea)
  have rb : b ∈ g.rootSet ℝ :=
    (mem_rootSet_of_ne irFour.ne_zero).mpr
      (by simpa [g, f, v, map_ofNat, sub_eq_add_neg] using eb)
  have low :=
    Fintype.card_le_of_embedding
      (Set.embeddingOfSubset ({ a, b } : Set ℝ) _
        (by simp [Set.insert_subset, ra, rb] : _ ⊆ g.rootSet ℝ))
  have two : 2 ≤ Fintype.card (g.rootSet ℝ) := by convert low using 1; simp [ne]
  change Fintype.card (g.rootSet ℝ) = 2; omega

private lemma minusOne : Nonempty ((f (-1 : ℚ)).Gal ≃* Equiv.Perm (Fin 4)) := by
  classical
  let f := f (-1 : ℚ); let fs : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  have d : f.natDegree = 4 := by dsimp [f, Polynomial.f]; compute_degree!
  have c :=
    (card_rootSet_eq_natDegree irFour.separable
          (IsAlgClosed.splits _ : (f.map (algebraMap ℚ ℂ)).Splits)).trans
      d
  change Fintype.card (f.rootSet ℂ) = 4 at c
  have sur : Function.Surjective (Gal.galActionHom f ℂ) := by
    let act := Gal.galActionHom f ℂ; let H := act.range
    have inj := Gal.galActionHom_injective f ℂ
    have card : Nat.card H = Module.finrank ℚ f.SplittingField :=
      (Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv).trans
        (Gal.card_of_separable irFour.separable)
    have d4 :=
      Polynomial.Irreducible.natDegree_dvd_finrank irFour (SplittingField.splits f)
    have d3 := Polynomial.Irreducible.natDegree_dvd_finrank irRes splitRes
    have deg : f.natDegree = 4 := by dsimp [f, Polynomial.f]; compute_degree!
    rw [deg, ← card] at d4
    rw [show (res : ℚ[X]).natDegree = 3 by dsimp [res]; compute_degree!, ← card] at d3
    have twelve : 12 ∣ Nat.card H :=
      (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd d3 d4
    have roots :=
      (card_rootSet_eq_natDegree irFour.separable
            (IsAlgClosed.splits _ : (f.map (algebraMap ℚ ℂ)).Splits)).trans
        deg
    have ord := H.index_mul_card
    rw [Nat.card_perm, @Nat.card_eq_fintype_card (f.rootSet ℂ) _, roots] at ord
    have idx : H.index = 1 ∨ H.index = 2 := by
      obtain ⟨n, hn⟩ := twelve
      rw [hn, show Nat.factorial 4 = 24 by decide] at ord
      have it : H.index ∣ 2 := ⟨n, by nlinarith only [ord]⟩
      have := Nat.mem_divisors.mpr ⟨it, (by decide : 2 ≠ 0)⟩
      simpa only [show Nat.divisors 2 = { 1, 2 } by decide, Finset.mem_insert,
        Finset.mem_singleton] using this
    apply MonoidHom.range_eq_top.mp
    rcases idx with h | h
    · exact H.index_eq_one.mp h
    have alt := Equiv.Perm.eq_alternatingGroup_of_index_eq_two h
    let σ := Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ)
    have sw : (act σ).IsSwap := by
      rw [← Equiv.Perm.card_supportFinset_eq_two]
      have num := Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv f
      rw [Set.toFinset_card, Set.toFinset_card, roots, twoReal] at num
      change 4 = 2 + (act σ).supportFinset.card at num
      omega
    have mem : act σ ∈ H := ⟨σ, rfl⟩; rw [alt, Equiv.Perm.mem_alternatingGroup] at mem
    obtain ⟨x, y, ne, hxy⟩ := sw
    rw [hxy, Equiv.Perm.sign_swap ne] at mem
    exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) mem)
  exact
    ⟨(MulEquiv.ofBijective _ ⟨Gal.galActionHom_injective f ℂ, sur⟩).trans
        (Fintype.equivFinOfCardEq c).permCongrHom⟩

/-- **Five different Galois groups occur for $X^4+X^3+X^2+X+a$.**
At $a=0,1,12,-4,-1$ the groups are respectively cyclic of orders two and four,
Klein four, symmetric on three letters, and symmetric on four letters. At 12 the two quadratic
factors have discriminants −8 and −7, so this Klein four preserves two pairs of roots.

Source: posed as an exercise in J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, Exercise 5-1, p. 86, with Milne's solution on pp. 135–136. The explicit quadratic-tower model and the reduction certificates are derived here. No exhaustiveness over other parameters is asserted.
-/
public theorem five_galois_groups_in_the_shifted_fifth_cyclotomic_family :
    let F (a : ℚ) := X ^ 4 + X ^ 3 + X ^ 2 + X + C a
    (Nat.card (F 0).Gal = 2 ∧ IsCyclic (F 0).Gal) ∧
      (Nat.card (F 1).Gal = 4 ∧ IsCyclic (F 1).Gal) ∧
        (IsKleinFour (F 12).Gal ∧ F 12 = (X ^ 2 - 2 * X + 3) * (X ^ 2 + 3 * X + 4)) ∧
          Nonempty ((F (-4)).Gal ≃* Equiv.Perm (Fin 3)) ∧
            Nonempty ((F (-1)).Gal ≃* Equiv.Perm (Fin 4)) := by
  intro F; obtain ⟨e⟩ := fifth; let fp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have c : Nat.card (F 1).Gal = 4 :=
    (Nat.card_congr e.toEquiv).trans
      (by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide)
  refine
    ⟨⟨zeroCase, isCyclic_of_prime_card (p := 2) zeroCase⟩,
      ⟨c, isCyclic_of_surjective e.symm e.symm.surjective⟩, ⟨twelve, ?_⟩, minusFour,
      minusOne⟩
  dsimp [F]; rw [C_ofNat]; ring


end
end Polynomial

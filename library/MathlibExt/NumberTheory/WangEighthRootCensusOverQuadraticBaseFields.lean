/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.Data.Rat.Squarefree
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# Eighth roots of sixteen in quadratic fields and their completions
-/

namespace QuadraticWang
private lemma factors {F : Type*} [Field F] (x : F) :
    x ^ 8 = 16 ↔ x ^ 2 = 2 ∨ x ^ 2 = -2 ∨ (x - 1) ^ 2 = -1 ∨ (x + 1) ^ 2 = -1 := by
  have e :
    x ^ 8 - 16 = (x ^ 2 - 2) * (x ^ 2 + 2) * ((x - 1) ^ 2 + 1) * ((x + 1) ^ 2 + 1) := by
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]
  tauto

private lemma existsRoot {F : Type*} [Field F] :
    (∃ x : F, x ^ 8 = 16) ↔ IsSquare (-1 : F) ∨ IsSquare (2 : F) ∨ IsSquare (-2 : F) := by
  constructor
  · rintro ⟨x, h⟩; rcases (factors x).mp h with h | h | h | h
    · exact Or.inr (Or.inl ⟨x, by rw [← sq, h]⟩)
    · exact Or.inr (Or.inr ⟨x, by rw [← sq, h]⟩)
    · exact Or.inl ⟨x - 1, by rw [← sq, h]⟩
    · exact Or.inl ⟨x + 1, by rw [← sq, h]⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩)
    · exact
        ⟨i + 1,
          (factors _).mpr
            (Or.inr (Or.inr (Or.inl (by rw [add_sub_cancel_right, pow_two, ← h]))))⟩
    · exact ⟨i, (factors _).mpr (Or.inl (by rw [pow_two, ← h]))⟩
    · exact ⟨i, (factors _).mpr (Or.inr (Or.inl (by rw [pow_two, ← h])))⟩

private lemma quad {F L : Type*} [Field F] [Field L] [CharZero F] [Algebra F L] (d c : F)
    (dn : d ≠ 0) (t : L) (rt : t ^ 2 = algebraMap F L d)
    (span : ∀ y : L, ∃ a b : F, y = algebraMap F L a + algebraMap F L b * t) :
    IsSquare (algebraMap F L c) ↔ IsSquare c ∨ IsSquare (d * c) := by
  let f := algebraMap F L; have inj := FaithfulSMul.algebraMap_injective F L
  constructor
  · rintro ⟨y, e⟩; obtain ⟨a, b, h⟩ := span y; change f c = y * y at e
    change t ^ 2 = f d at rt; change y = f a + f b * t at h
    by_cases base : ∃ z : F, t = f z
    · obtain ⟨z, rfl⟩ := base; left; refine ⟨a + b * z, inj ?_⟩
      rw [map_mul, e, h, map_add, map_mul]
    have lin : f (c - a ^ 2 - d * b ^ 2) = f (2 * a * b) * t := by
      rw [map_sub, map_sub, map_mul, map_pow, map_pow, e, h, ← rt, map_mul, map_mul,
        map_ofNat]
      ring
    have ab : 2 * a * b = 0 := by
      by_contra n; apply base
      refine ⟨(c - a ^ 2 - d * b ^ 2) / (2 * a * b), ?_⟩
      rw [map_div₀, lin,
        mul_div_cancel_left₀ _ (fun z => n (inj (z.trans (map_zero f).symm)))]
    rcases (mul_eq_zero.mp ab) with hA | hB
    · have ha : a = 0 := (mul_eq_zero.mp hA).resolve_left (by norm_num); right
      refine ⟨d * b, inj ?_⟩
      rw [map_mul, e, h, ha, map_zero, zero_add, map_mul, map_mul, ← rt]; ring
    · left; exact ⟨a, inj (by rw [map_mul, e, h, hB, map_zero, zero_mul, add_zero])⟩
  · rintro (h | ⟨a, h⟩)
    · exact h.map f
    · refine ⟨f a / t, ?_⟩
      rw [div_mul_div_comm, ← map_mul, ← h, ← sq, rt, map_mul,
        mul_div_cancel_left₀ _ (fun z => dn (inj (z.trans (map_zero f).symm)))]

private lemma ratclass (d m : ℤ) (sd : Squarefree d) (sm : Squarefree m) :
    IsSquare ((d : ℚ) * m) ↔ d = m := by
  constructor
  · intro h; apply Int.eq_of_squarefree_of_isSquare_mul sd sm
    apply Rat.isSquare_intCast_iff.mp; simpa only [Int.cast_mul] using h
  · rintro rfl; exact ⟨d, rfl⟩

private lemma threeRat (m : ℤ) (hm : m = -1 ∨ m = 2 ∨ m = -2) :
    Squarefree m ∧ m ≠ 0 ∧ ¬IsSquare (m : ℚ) := by
  have neg : Squarefree (-2 : ℤ) :=
    (Associated.neg_left (Associated.refl (2 : ℤ))).squarefree_iff.mpr
      Int.prime_two.squarefree
  rcases hm with rfl | rfl | rfl <;> norm_num [neg]

private abbrev D :=
  ℚ_[2]

private abbrev R :=
  ℤ_[2]

private lemma oddUnit (n : ℤ) (odd : Odd n) : IsUnit (n : R) := by
  rw [PadicInt.isUnit_iff]; apply le_antisymm (PadicInt.norm_le_one _)
  apply le_of_not_gt; intro h
  exact
    (Int.not_even_iff_odd.mpr odd)
      (even_iff_two_dvd.mpr ((PadicInt.norm_int_lt_one_iff_dvd n).mp h))

private lemma square2 (e : ℕ) (n : ℤ) (odd : Odd n) :
    IsSquare ((2 : D) ^ e * n) ↔ Even e ∧ (n : ZMod 8) = 1 := by
  let u : Rˣ := (oddUnit n odd).unit; have hu : (u : R) = n := IsUnit.unit_spec _
  have eq := Padic.isSquare_two_zpow_mul_iff (e : ℤ) u
  rw [hu, PadicInt.coe_intCast, map_intCast, zpow_natCast] at eq
  simpa only [Int.even_natCast] using eq

private lemma parameters (d : ℤ) (sf : Squarefree d) :
    ∃ e : ℕ, ∃ u : ℤ, e ≤ 1 ∧ Odd u ∧ d = 2 ^ e * u := by
  by_cases h : Even d
  · obtain ⟨u, de⟩ := even_iff_two_dvd.mp h
    refine ⟨1, u, by decide, ?_, by simpa using de⟩; rw [← Int.not_even_iff_odd]; intro v
    obtain ⟨w, uw⟩ := even_iff_two_dvd.mp v; apply (by decide : ¬IsUnit (2 : ℤ))
    apply sf 2; exact ⟨w, by rw [de, uw]; ring⟩
  · exact ⟨0, d, by decide, Int.not_even_iff_odd.mp h, by simp⟩

private lemma dyclasses (e : ℕ) (he : e ≤ 1) (u : ℤ) (hu : Odd u) (L : Type*) [Field L]
    [Algebra D L] (t : L) (rt : t ^ 2 = algebraMap D L ((2 : D) ^ e * u))
    (span : ∀ y : L, ∃ a b : D, y = algebraMap D L a + algebraMap D L b * t) :
    (IsSquare (-1 : L) ↔ e = 0 ∧ (u : ZMod 8) = 7) ∧
      (IsSquare (2 : L) ↔ e = 1 ∧ (u : ZMod 8) = 1) ∧
        (IsSquare (-2 : L) ↔ e = 1 ∧ (u : ZMod 8) = 7) := by
  have un : u ≠ 0 := by obtain ⟨w, hw⟩ := hu; omega
  have nz : (2 : D) ^ e * u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast un)
  have mi := square2 0 (-1) (by decide); have pl := square2 1 1 (by decide)
  have mn := square2 1 (-1) (by decide); norm_num at mi pl mn
  have I := quad _ (-1 : D) nz t rt span; have P := quad _ (2 : D) nz t rt span
  have M := quad _ (-2 : D) nz t rt span
  simp only [map_neg, map_one, map_ofNat] at I P M
  have ui := square2 e (-u) hu.neg; have up := square2 (e + 1) u hu
  have um := square2 (e + 1) (-u) hu.neg
  rw [Int.cast_neg] at ui um; rw [pow_succ] at up um
  have ng : (-(u : ZMod 8) = 1) ↔ (u : ZMod 8) = 7 :=
    (by decide : ∀ z : ZMod 8, -z = 1 ↔ z = 7) _
  have ni : ¬IsSquare (-1 : D) := fun h => (by decide : (-1 : ZMod 8) ≠ 1) (mi.mp h)
  rw [I, P, M, or_iff_right ni, or_iff_right pl, or_iff_right mn,
    show 2 ^ e * (u : D) * -1 = 2 ^ e * -u by ring, ui,
    show 2 ^ e * (u : D) * 2 = (2 ^ e * 2) * u by ring, up,
    show 2 ^ e * (u : D) * -2 = (2 ^ e * 2) * -u by
  ring, um]
  simp only [Int.cast_neg, ng]; interval_cases e <;> norm_num

private lemma cardTwo {F : Type*} [Field F] [CharZero F] (c : F) (sc : IsSquare c)
    (cn : c ≠ 0) (h : ∀ x : F, x ^ 8 = 16 ↔ x ^ 2 = c) :
    Nat.card { x : F // x ^ 8 = 16 } = 2 := by
  classical
  obtain ⟨t, ht⟩ := sc
  have nz : t ≠ 0 := by intro z; rw [ht, z, mul_zero] at cn; exact cn rfl
  let S : Finset F := {t, -t}
  have test (x : F) : x ^ 8 = 16 ↔ x ∈ S := by
    rw [h, ht, ← sq, sq_eq_sq_iff_eq_or_eq_neg]; simp [S]
  rw [Nat.card_congr (Equiv.subtypeEquivRight test), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton]; intro e; exact nz (by linear_combination e / 2)

private lemma cardFour {F : Type*} [Field F] [CharZero F] (i : F) (hi : i * i = -1)
    (h : ∀ x : F, x ^ 8 = 16 ↔ (x - 1) ^ 2 = -1 ∨ (x + 1) ^ 2 = -1) :
    Nat.card { x : F // x ^ 8 = 16 } = 4 := by
  classical
  let S : Finset F := {i + 1, -i + 1, i - 1, -i - 1}
  have eq (x : F) : x ^ 2 = -1 ↔ x = i ∨ x = -i := by
    rw [← hi, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
  have test (x : F) : x ^ 8 = 16 ↔ x ∈ S := by
    rw [h, eq, eq]; simp only [S, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ((h | h) | (h | h))
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; linear_combination h
    · rintro (h | h | h | h)
      · left; left; linear_combination h
      · left; right; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
  have nz : i ≠ 0 := by intro z; rw [z, mul_zero] at hi; norm_num at hi
  have ne1 : i ≠ 1 := by intro z; rw [z, one_mul] at hi; norm_num at hi
  have nen : i ≠ -1 := by intro z; rw [z] at hi; norm_num at hi
  rw [Nat.card_congr (Equiv.subtypeEquivRight test), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  have h1 : i + 1 ∉ ({-i + 1, i - 1, -i - 1} : Finset F) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact
      ⟨fun e => nz (by linear_combination e / 2), fun e =>
        one_ne_zero (by linear_combination e / 2 : (1 : F) = 0), fun e =>
        nen (by linear_combination e / 2)⟩
  have h2 : -i + 1 ∉ ({i - 1, -i - 1} : Finset F) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact
      ⟨fun e => ne1 (by linear_combination -e / 2), fun e =>
        one_ne_zero (by linear_combination e / 2 : (1 : F) = 0)⟩
  have h3 : i - 1 ∉ ({-i - 1} : Finset F) := by
    simp only [Finset.mem_singleton]; intro e
    exact nz (by linear_combination e / 2)
  exact
    (show S.card = 4 by
      simp only [S, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton])

private lemma dyCount (L : Type*) [Field L] [CharZero L] :
    (IsSquare (-1 : L) →
        ¬IsSquare (2 : L) → ¬IsSquare (-2 : L) → Nat.card { x : L // x ^ 8 = 16 } = 4) ∧
      (¬IsSquare (-1 : L) →
        (IsSquare (2 : L) ↔ ¬IsSquare (-2 : L)) → Nat.card { x : L // x ^ 8 = 16 } = 2) := by
  have no (x c : L) (h : ¬IsSquare c) : x ^ 2 ≠ c := fun e => h ⟨x, by rw [← sq, e]⟩
  constructor
  · rintro ⟨i, hi⟩ hp hm; apply cardFour i hi.symm; intro x
    rw [factors, or_iff_right (no x 2 hp), or_iff_right (no x (-2) hm)]
  · intro ni pp; by_cases p : IsSquare (2 : L)
    · apply cardTwo 2 p (by norm_num); intro x; rw [factors]
      simp [no x _ (pp.mp p), no _ _ ni]
    · have m : IsSquare (-2 : L) := not_not.mp (mt pp.mpr p)
      apply cardTwo (-2) m (by norm_num); intro x; rw [factors]
      simp [no x _ p, no _ _ ni]

private lemma finiteRoots (k : Type*) [Field k] [Finite k] (odd : (2 : k) ≠ 0) :
    Nat.card { x : k // x ^ 8 = 16 } = (Nat.card k - 1).gcd 8 := by
  classical
  let _wangResidueFintype := Fintype.ofFinite k
  have existsR : ∃ x : k, x ^ 8 = 16 := by
    apply existsRoot.mpr
    by_cases i : IsSquare (-1 : k)
    · exact Or.inl i
    by_cases p : IsSquare (2 : k)
    · exact Or.inr (Or.inl p)
    right; right
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr odd)).mp
    rw [show (-2 : k) = (-1) * 2 by ring, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr i,
      quadraticChar_neg_one_iff_not_isSquare.mpr p]
    decide
  obtain ⟨z, hz⟩ := existsR
  have nz16 : (16 : k) ≠ 0 := by
    rw [show (16 : k) = 2 ^ 4 by norm_num]
    exact pow_ne_zero _ odd
  have nz (x : k) (h : x ^ 8 = 16) : x ≠ 0 := fun q =>
    nz16 (h.symm.trans (by rw [q, zero_pow (by decide : 8 ≠ 0)]))
  let f : kˣ →* kˣ := powMonoidHom 8; let t := Units.mk0 z (nz z hz)
  let e : { x : k // x ^ 8 = 16 } ≃ f ⁻¹' {f t} :=
    {
      toFun := fun x =>
        ⟨Units.mk0 x.val (nz x.val x.prop), Units.ext (x.prop.trans hz.symm)⟩,
      invFun := fun x => ⟨x.val.val, (congrArg Units.val x.prop).trans hz⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  rw [Nat.card_congr (e.trans (f.fiberEquivKer t)), IsCyclic.card_powMonoidHom_ker,
    Nat.card_units]

private lemma globalCensus (d : ℤ) (sd : Squarefree d) (K : Type*) [Field K] [Algebra ℚ K]
    (t : K) (rt : t ^ 2 = algebraMap ℚ K (d : ℚ))
    (span : ∀ y : K, ∃ a b : ℚ, y = algebraMap ℚ K a + algebraMap ℚ K b * t) :
    (∃ x : K, x ^ 8 = 16) ↔ d = -1 ∨ d = 2 ∨ d = -2 := by
  have dn : (d : ℚ) ≠ 0 := by exact_mod_cast sd.ne_zero
  have q (m : ℤ) (hm : m = -1 ∨ m = 2 ∨ m = -2) :
    IsSquare (algebraMap ℚ K (m : ℚ)) ↔ d = m := by
    rw [quad _ _ dn t rt span, or_iff_right (threeRat m hm).2.2,
      ratclass d m sd (threeRat m hm).1]
  have i := q (-1) (by tauto); have p := q 2 (by tauto); have m := q (-2) (by tauto)
  norm_num only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, map_neg, map_one,
    map_ofNat] at i p m
  rw [existsRoot, i, p, m]

private def good (d : ℤ) : Prop :=
  (Odd d ∧ (d : ZMod 8) = 7) ∨
    (Even d ∧ ((d / 2 : ℤ) : ZMod 8) = 1) ∨ (Even d ∧ ((d / 2 : ℤ) : ZMod 8) = 7)

private lemma localCensus (d : ℤ) (sd : Squarefree d) (L : Type*) [Field L] [Algebra D L]
    (t : L) (rt : t ^ 2 = algebraMap D L (d : D))
    (span : ∀ y : L, ∃ a b : D, y = algebraMap D L a + algebraMap D L b * t) :
    ((∃ x : L, x ^ 8 = 16) ↔ good d) ∧
      (good d → Nat.card { x : L // x ^ 8 = 16 } = if Odd d then 4 else 2) := by
  let _wangLocalZero : CharZero L :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective D L)
  obtain ⟨e, u, le, ou, de⟩ := parameters d sd
  have cast : (d : D) = 2 ^ e * u := by exact_mod_cast de
  obtain ⟨mi, pl, mn⟩ := dyclasses e le u ou L t (cast ▸ rt) span
  have neq : (1 : ZMod 8) ≠ 7 := by decide
  interval_cases e
  · have eq : d = u := by simpa using de
    rw [eq]; have no := Int.not_even_iff_odd.mpr ou
    simp only [zero_ne_one, false_and, true_and, eq_self] at mi pl mn
    simp only [good, no, false_and, or_false, ou, true_and, ite_true]
    rw [existsRoot, or_iff_left (not_or.mpr ⟨pl.not.mpr id, mn.not.mpr id⟩)]
    exact ⟨mi, fun h => (dyCount L).1 (mi.mpr h) (pl.not.mpr id) (mn.not.mpr id)⟩
  · have eq : d = 2 * u := by simpa using de
    have ev : Even d := even_iff_two_dvd.mpr ⟨u, eq⟩; have half : d / 2 = u := by omega
    have no := Int.not_odd_iff_even.mpr ev
    simp only [one_ne_zero, false_and, true_and, eq_self] at mi pl mn
    simp only [good, no, ev, half, false_and, true_and, false_or, ite_false]
    rw [existsRoot, or_iff_right (mi.not.mpr id), pl, mn]; refine ⟨Iff.rfl, ?_⟩; intro h
    apply (dyCount L).2 (mi.not.mpr id); rw [pl, mn]
    rcases h with h | h <;> rw [h] <;> decide

/-- **Eighth roots of sixteen across the quadratic fields.** Let $d$ be a signed squarefree
integer (including $d = 1$, where the field is $\mathbb{Q}$ and no eighth root exists in
$\mathbb{Q}$ or $\mathbb{Q}_2$). An eighth root exists at every completion of the field
obtained by adjoining its square root exactly when $d$ is odd and $7$ modulo
eight, or when $d$ is even and its half is $1$ or $7$ modulo eight. A root exists
in the number field itself exactly for $d=-1,2,-2$. In the locally soluble
cases each dyadic completion has four roots for odd $d$ and two for even $d$.

Use the description of each dyadic completion as generated by a square root
of $d$, with every element linear in that root; this includes the split case,
where the completion is the base field. At an odd finite place use simple-root
lifting, which identifies the roots with those in the residue field of order
$q$. Their number is the greatest common divisor of eight and $q-1$. At every
archimedean place the positive real square root of two gives a root. Thus only
the dyadic places can obstruct local existence.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_ideles-cohom2.html#exer-Wang2),
§7.2, Exercises 4–5. The exercises give a field criterion and ask about seven; the classification by
the signed squarefree parameter and the root counts are further deductions. -/
public theorem wang_eighth_root_census_over_quadratic_base_fields (d : ℤ)
    (sd : Squarefree d) :
    let good : Prop :=
      (Odd d ∧ (d : ZMod 8) = 7) ∨
        (Even d ∧ ((d / 2 : ℤ) : ZMod 8) = 1) ∨ (Even d ∧ ((d / 2 : ℤ) : ZMod 8) = 7)
    (∀ (K : Type) [Field K] [Algebra ℚ K] (t : K),
        t ^ 2 = algebraMap ℚ K (d : ℚ) →
          (∀ y : K, ∃ a b : ℚ, y = algebraMap ℚ K a + algebraMap ℚ K b * t) →
            ((∃ x : K, x ^ 8 = 16) ↔ d = -1 ∨ d = 2 ∨ d = -2)) ∧
      (∀ (L : Type) [Field L] [Algebra ℚ_[2] L] (t : L),
          t ^ 2 = algebraMap ℚ_[2] L (d : ℚ_[2]) →
            (∀ y : L,
                ∃ a b : ℚ_[2], y = algebraMap ℚ_[2] L a + algebraMap ℚ_[2] L b * t) →
              ((∃ x : L, x ^ 8 = 16) ↔ good) ∧
                (good → Nat.card { x : L // x ^ 8 = 16 } = if Odd d then 4 else 2)) ∧
        (∀ (L k : Type) [Field L] [Field k] [Fintype k],
            (2 : k) ≠ 0 →
              ({ x : L // x ^ 8 = 16 } ≃ { x : k // x ^ 8 = 16 }) →
                (∃ x : L, x ^ 8 = 16) ∧
                  Nat.card { x : L // x ^ 8 = 16 } = Nat.gcd 8 (Nat.card k - 1)) ∧
          ∀ (L : Type) [Field L] [Algebra ℝ L], ∃ x : L, x ^ 8 = 16 := by
  intro good; refine ⟨globalCensus d sd, localCensus d sd, ?_, ?_⟩
  · intro L k _ _ _ odd eq
    have n : Nat.card { x : L // x ^ 8 = 16 } = (Nat.card k - 1).gcd 8 :=
      (Nat.card_congr eq).trans (finiteRoots k odd)
    have pos : 0 < Nat.card { x : L // x ^ 8 = 16 } :=
      n ▸ Nat.gcd_pos_of_pos_right _ (by decide)
    exact
      ⟨(Nat.card_pos_iff.mp pos).1.elim (fun x => ⟨x.val, x.prop⟩),
        n.trans (Nat.gcd_comm ..)⟩
  · intro L _ _; apply existsRoot.mpr; right; left
    simpa only [map_ofNat] using
      (Real.isSquare_iff.mpr (by norm_num : (0 : ℝ) ≤ 2)).map (algebraMap ℝ L)


end QuadraticWang

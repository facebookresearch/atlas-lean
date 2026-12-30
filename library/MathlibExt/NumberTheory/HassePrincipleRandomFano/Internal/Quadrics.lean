/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.MediumPrimes

/-!
# Random Fano hypersurfaces: quadrics and the reduction to one estimate

For `n ≥ 2`, the proportion of quadrics with a rational point tends to the local density. For
`3 ≤ d ≤ n`, the analogous conclusion follows if, for every `ε > 0`, some prime cutoff makes the
eventual primitive lattice proportion of forms soluble over `ℝ` and at all primes up to that
cutoff but without a nonzero rational zero at most `ε`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

set_option autoImplicit false

namespace HassePrincipleRandomFano

open MvPolynomial Filter NumberField Real

open scoped LinearAlgebra.Projectivization

variable (d n : ℕ)

open IsDedekindDomain

open scoped Pointwise

namespace QuadFour
open Escape PrimitiveLimit Medium

private abbrev V := Vec 2 3
private abbrev I := Fin 4

private noncomputable def pair (i j : I) : Mon 2 3 :=
  ⟨Finsupp.single i 1 + Finsupp.single j 1, by simp⟩

private lemma pair_eq_iff {i j k l : I} : pair i j = pair k l ↔ i = k ∧ j = l ∨ i = l ∧ j = k := by
  constructor
  · intro he
    have h := congrArg (fun m => Finsupp.toMultiset (m : Mon 2 3).val) he
    simp only [pair, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul] at h
    have hi : i = k ∨ i = l := by
      have hm : i ∈ ({i} + {j} : Multiset I) := by simp
      rw [h] at hm
      simpa using hm
    rcases hi with rfl | rfl
    · exact Or.inl ⟨rfl, by simpa using h⟩
    · rw [add_comm ({k} : Multiset I) {i}] at h
      exact Or.inr ⟨rfl, by simpa using h⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact Subtype.ext (add_comm _ _)

private lemma pairs (m : Mon 2 3) : ∃ i j, m = pair i j := by
  have hc : m.1.toMultiset.card = 2 := by rw [Finsupp.card_toMultiset]; exact m.2
  obtain ⟨i,j,h⟩ := Multiset.card_eq_two.mp hc
  refine ⟨i, j, Subtype.ext ?_⟩
  have he : m.1.toMultiset = (pair i j).1.toMultiset := by
    rw [h]; simp [pair, Finsupp.toMultiset_add]
  ext k
  simpa using congrArg (Multiset.count k) he

private lemma triple_value (a : V) (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {K : Type} [Field K] [CharZero K] (x y z : K) :
    aeval (fun l => if l = i then x else if l = j then y else if l = k then z else 0)
      (form 2 3 a) = (a (pair i i) : K)*x^2 + (a (pair j j) : K)*y^2 + (a (pair k k) : K)*z^2 +
        (a (pair i j) : K)*x*y + (a (pair i k) : K)*x*z + (a (pair j k) : K)*y*z := by
  classical
  let X := fun l => if l = i then x else if l = j then y else if l = k then z else 0
  let G := fun m : Mon 2 3 => aeval X (monomial m.1 (a m : ℚ))
  have hg (u v : I) : G (pair u v) = (a (pair u v) : K) * X u * X v := by
    unfold G
    change aeval X (monomial (Finsupp.single u 1 + Finsupp.single v 1) _) = _
    rw [monomial_add_single, ← zero_add (Finsupp.single u 1), monomial_add_single]
    simp [monomial_zero']
  let S : Finset (Mon 2 3) := {pair i i, pair j j, pair k k, pair i j, pair i k, pair j k}
  have hsum : ∑ m ∈ S, G m = ∑ m, G m := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    obtain ⟨u,v,rfl⟩ := pairs m
    rw [hg]
    by_cases hu : u = i ∨ u = j ∨ u = k
    · by_cases hv : v = i ∨ v = j ∨ v = k
      · exfalso
        apply hm
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          simp [S, pair_eq_iff]
      · push Not at hv
        simp [X, hv.1, hv.2.1, hv.2.2]
    · push Not at hu
      simp [X, hu.1, hu.2.1, hu.2.2]
  rw [form, map_sum]
  change ∑ m, G m = _
  rw [← hsum]
  simp [S, pair_eq_iff, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, hg, X]
  ring

private lemma unit_three (p : ℕ) [hp : Fact p.Prime] (ho : p ≠ 2) (a b c : ℤ)
    (ha : ¬(p : ℤ) ∣ a) (hb : ¬(p : ℤ) ∣ b) (hc : ¬(p : ℤ) ∣ c) :
    ∃ x y z : ℚ_[p], z ≠ 0 ∧ a*x^2 + b*y^2 + c*z^2 = 0 := by
  have ha' := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).not.mpr ha
  have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).not.mpr hb
  have hdeg : (Polynomial.C (b : ZMod p) * Polynomial.X^2 +
      Polynomial.C (c : ZMod p)).degree = 2 := by
    rw [Polynomial.degree_add_C (by rw [Polynomial.degree_C_mul_X_pow 2 hb']; norm_num),
      Polynomial.degree_C_mul_X_pow 2 hb']
    rfl
  have hdeg1 : (Polynomial.C (a : ZMod p) * Polynomial.X^2).degree = 2 := by
    rw [Polynomial.degree_C_mul_X_pow 2 ha']; rfl
  obtain ⟨x,y,he⟩ := FiniteField.exists_root_sum_quadratic hdeg1 hdeg
    (FiniteField.odd_card_of_char_ne_two (by rwa [ZMod.ringChar_zmod_n]))
  let u := a * (x.val : ℤ)^2 + b * (y.val : ℤ)^2
  have hu : (p : ℤ) ∣ u + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [u, add_assoc] using he
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    have hne : ¬ p ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
    exact_mod_cast hne
  have hder : ¬(p : ℤ) ∣ 2*c := fun h =>
    hc (((Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp h).resolve_left h2)
  let F : Polynomial ℤ := Polynomial.C u + Polynomial.C c * Polynomial.X ^ 2
  have hunit : ‖((2*c : ℤ) : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt fun h => hder ((PadicInt.norm_int_lt_one_iff_dvd _).mp h))
  have hval : Polynomial.aeval (1 : ℤ_[p]) F = ((u+c : ℤ) : ℤ_[p]) := by simp [F]
  have hd : Polynomial.aeval (1 : ℤ_[p]) F.derivative = ((2*c : ℤ) : ℤ_[p]) := by
    simp [F, Polynomial.derivative_mul, pow_two, two_mul]; ring
  have hn : ‖Polynomial.aeval (1 : ℤ_[p]) F‖ < ‖Polynomial.aeval (1 : ℤ_[p]) F.derivative‖ ^ 2 := by
    rw [hd, hval, hunit, one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hu
  obtain ⟨z, hz, hdist, _⟩ := hensels_lemma hn
  rw [hd, hunit] at hdist
  refine ⟨x.val, y.val, z, ?_, ?_⟩
  · intro hz0
    have hzz : z = 0 := PadicInt.ext hz0
    simp [hzz] at hdist
  · have hz1 : (u : ℤ_[p]) + c * z ^ 2 = 0 := by simpa [F] using hz
    have hv := congrArg (algebraMap ℤ_[p] ℚ_[p]) hz1
    rw [map_add, map_mul, map_pow, map_intCast, map_intCast, map_zero,
      PadicInt.algebraMap_apply] at hv
    unfold u at hv
    push_cast at hv
    exact hv

private noncomputable def D (i j : I) (a : V) := 4*a (pair i i)*a (pair j j) - a (pair i j)^2
private noncomputable def E (i j k : I) (a : V) :=
  2*a (pair i i)*a (pair j k) - a (pair i j)*a (pair i k)
private noncomputable def J (i j k : I) (a : V) := D i j a * D i k a - E i j k a ^ 2

private lemma det_dvd (a : V) (p : ℕ) [Fact p.Prime] (ho : p ≠ 2)
    (h : ¬ HasSolutionsIn (form 2 3 a) ℚ_[p]) (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ¬(p : ℤ) ∣ a (pair i i)) (hd : ¬(p : ℤ) ∣ D i j a) : (p : ℤ) ∣ J i j k a := by
  by_contra hJ
  obtain ⟨u,v,z,hz,he⟩ := unit_three p ho (D i j a) 1 (J i j k a) hd
    (fun hu => (Nat.prime_iff_prime_int.mp (Fact.out (p := p.Prime))).not_isUnit
      (isUnit_of_dvd_one hu)) hJ
  let A : ℚ_[p] := a (pair i i)
  let B : ℚ_[p] := a (pair j j)
  let C : ℚ_[p] := a (pair k k)
  let R : ℚ_[p] := a (pair i j)
  let S : ℚ_[p] := a (pair i k)
  let T : ℚ_[p] := a (pair j k)
  let L : ℚ_[p] := D i j a
  let W : ℚ_[p] := E i j k a
  have hA : A ≠ 0 := Int.cast_ne_zero.mpr fun e => hi (by rw [e]; exact dvd_zero _)
  have hL : L ≠ 0 := Int.cast_ne_zero.mpr fun e => hd (by rw [e]; exact dvd_zero _)
  let y := (v - W*z)/L
  let x := (u - R*y - S*z)/(2*A)
  have hy : L*y + W*z = v := by rw [show y = _ from rfl, mul_div_cancel₀ _ hL]; ring
  have hx : 2*A*x + R*y + S*z = u := by
    unfold x; rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hA)]; ring
  apply h
  apply solution_field.mpr
  refine ⟨fun l => if l = i then x else if l = j then y else if l = k then z else 0,
    Function.ne_iff.mpr ⟨k, by simp [hik.symm, hjk.symm, hz]⟩, ?_⟩
  rw [triple_value a i j k hij hik hjk]
  change A*x^2 + B*y^2 + C*z^2 + R*x*y + S*x*z + T*y*z = 0
  have heq : L * u^2 + v^2 + (L*(4*A*C-S^2)-W^2)*z^2 = 0 := by
    simpa [J, D, E, L, A, B, C, W, R, S, T] using he
  rw [← hx, ← hy] at heq
  have hl : L = 4*A*B-R^2 := by simp [L, D, A, B, R]
  have hw : W = 2*A*T-R*S := by simp [W, E, A, R, S, T]
  apply mul_left_cancel₀ (show 4*A*L ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) hA) hL)
  rw [mul_zero, hl]
  rw [hl,hw] at heq
  linear_combination heq

private lemma D_bound (i j : I) (a : V) (A : ℝ) (ha : lengthVec 2 3 a ≤ A) :
    |(D i j a : ℝ)| ≤ 5 * A ^ 2 := by
  have hu (r) := (coordinate_bound 2 3 a r).trans ha
  have hA := (abs_nonneg _).trans (hu (pair i j))
  unfold D
  push_cast
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ 4*A*A + A^2 := by gcongr <;> apply hu
    _ = _ := by ring

private lemma J_bound (i j k : I) (a : V) (A : ℝ) (ha : lengthVec 2 3 a ≤ A) :
    |(J i j k a : ℝ)| ≤ 34 * A ^ 4 := by
  have hu (r) := (coordinate_bound 2 3 a r).trans ha
  have hA := (abs_nonneg _).trans (hu (pair i j))
  have he : |(E i j k a : ℝ)| ≤ 3 * A ^ 2 := by
    unfold E
    push_cast
    apply (abs_sub _ _).trans
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2*A*A + A*A := by gcongr <;> apply hu
      _ = _ := by ring
  unfold J
  push_cast
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_pow]
  calc
    _ ≤ (5 * A ^ 2) * (5 * A ^ 2) + (3 * A ^ 2)^2 :=
      add_le_add (mul_le_mul (D_bound i j a A ha) (D_bound i k a A ha)
        (abs_nonneg _) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) he _)
    _ = _ := by ring

private def failsAt (i j _k _l : I) (A : ℝ) (a : V) := ∃ p : ℕ, ∃ hp : Fact p.Prime,
  A < p ∧ ¬ HasSolutionsIn (form 2 3 a) (@Padic p hp) ∧ ¬(p : ℤ) ∣ a (pair i i) ∧
    ¬(p : ℤ) ∣ D i j a

private lemma four_free {A : ℝ} (hA : 4 ≤ A) {p : ℕ} (hp : A < p) : ¬(p : ℤ) ∣ 4 := by
  intro h
  have hpp : (4 : ℝ) < p := hA.trans_lt hp
  have ht := Int.le_of_dvd (by decide : (0 : ℤ) < 4) h
  exact hpp.not_ge (by exact_mod_cast ht)

private lemma branch (i j k l : I) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : Thin (failsAt i j k l) := by
  let u : V → ℤ := fun a => D i j a * (4 * a (pair i i))
  have hJ (r : I) (hir : i ≠ r) (hjr : j ≠ r) (a b : V)
      (h : ∀ t, t ≠ pair r r → a t = b t) :
      J i j r a - J i j r b = u a * (a (pair r r) - b (pair r r)) := by
    simp only [J, D, E, u]
    rw [h (pair i i) (by simp [pair_eq_iff, hir]), h (pair j j) (by simp [pair_eq_iff, hjr]),
      h (pair i j) (by simp [pair_eq_iff, hir]), h (pair i r) (by simp [pair_eq_iff, hir]),
      h (pair j r) (by simp [pair_eq_iff, hjr])]
    ring
  have hs (a b : V) (h : ∀ t, t ≠ pair l l → a t = b t) : J i j k a = J i j k b := by
    simp only [J, D, E]
    rw [h (pair i i) (by simp [pair_eq_iff, hil]), h (pair j j) (by simp [pair_eq_iff, hjl]),
      h (pair k k) (by simp [pair_eq_iff, hkl]), h (pair i j) (by simp [pair_eq_iff, hil]),
      h (pair i k) (by simp [pair_eq_iff, hil]), h (pair j k) (by simp [pair_eq_iff, hjl])]
  have hb : ∀ᶠ A : ℝ in atTop, ∀ a, lengthVec 2 3 a ≤ A → |(J i j k a : ℝ)| ≤ A ^ 5 := by
    filter_upwards [eventually_ge_atTop (34 : ℝ)] with A hA a ha
    apply (J_bound i j k a A ha).trans
    rw [pow_succ, mul_comm 34]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  apply thin_sub (thin_two (pair k k) (pair l l) u (J i j k) (J i j l)
    (hJ k hik hjk) (fun a b h => ⟨hs a b h, hJ l hil hjl a b h⟩) 5 hb)
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with A hA a ha
  obtain ⟨p, hp, hpa, hn, hi, hd⟩ := ha
  have ho : p ≠ 2 := by rintro rfl; norm_num at hpa; linarith
  have hpr := Nat.prime_iff_prime_int.mp hp.out
  refine ⟨p, hp.out, hpa, ?_, det_dvd a p ho hn i j k hij hik hjk hi hd,
    det_dvd a p ho hn i j l hij hil hjl hi hd⟩
  intro he
  exact hi ((hpr.dvd_mul.mp ((hpr.dvd_mul.mp he).resolve_left hd)).resolve_left (four_free hA hpa))

private def startsAt (i : I) (A : ℝ) (a : V) := ∃ p : ℕ, ∃ hp : Fact p.Prime,
  A < p ∧ ¬ HasSolutionsIn (form 2 3 a) (@Padic p hp) ∧ ¬(p : ℤ) ∣ a (pair i i)

private lemma row (i j k l : I) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : Thin (startsAt i) := by
  let u : V → ℤ := fun a => 4 * a (pair i i)
  have hD (r : I) (hir : i ≠ r) (a b : V) (h : ∀ t, t ≠ pair r r → a t = b t) :
      D i r a - D i r b = u a * (a (pair r r) - b (pair r r)) := by
    simp only [D, u]
    rw [h (pair i i) (by simp [pair_eq_iff, hir]), h (pair i r) (by simp [pair_eq_iff, hir])]
    ring
  have hs (a b : V) (h : ∀ t, t ≠ pair k k → a t = b t) : D i j a = D i j b := by
    unfold D
    rw [h (pair i i) (by simp [pair_eq_iff, hik]), h (pair j j) (by simp [pair_eq_iff, hjk]),
      h (pair i j) (by simp [pair_eq_iff, hik])]
  have hb : ∀ᶠ A : ℝ in atTop, ∀ a, lengthVec 2 3 a ≤ A → |(D i j a : ℝ)| ≤ A ^ 3 := by
    filter_upwards [eventually_ge_atTop (5 : ℝ)] with A hA a ha
    apply (D_bound i j a A ha).trans
    rw [pow_succ, mul_comm 5]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have ht := thin_two (pair j j) (pair k k) u (D i j) (D i k) (hD j hij)
    (fun a b h => ⟨hs a b h, hD k hik a b h⟩) 3 hb
  apply thin_sub (thin_union (branch i j k l hij hik hil hjk hjl hkl)
    (thin_union (branch i k j l hik hij hil hjk.symm hkl hjl) ht))
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with A hA a ha
  obtain ⟨p, hp, hpa, hn, hi⟩ := ha
  by_cases hd : (p : ℤ) ∣ D i j a
  swap
  · exact Or.inl ⟨p,hp,hpa,hn,hi,hd⟩
  by_cases he : (p : ℤ) ∣ D i k a
  swap
  · exact Or.inr (Or.inl ⟨p,hp,hpa,hn,hi,he⟩)
  exact Or.inr (Or.inr ⟨p,hp.out,hpa,fun h => hi
    (((Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp h).resolve_left (four_free hA hpa)),hd,he⟩)

private lemma large_thin : Thin (large (d := 2) (n := 3)) := by
  have ht := thin_two (pair 0 0) (pair 1 1) (fun _ => 1) (fun a => a (pair 0 0))
    (fun a => a (pair 1 1)) (fun a b _ => by simp)
    (fun a b h => ⟨h _ (by simp [pair_eq_iff]), by simp⟩) 1
    (Eventually.of_forall fun A a ha => by simpa using (coordinate_bound 2 3 a (pair 0 0)).trans ha)
  apply thin_sub (thin_union (row 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (thin_union (row 1 0 2 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)) ht))
  filter_upwards with A a ha
  obtain ⟨p,hp,hq,hn⟩ := ha
  by_cases h0 : (p : ℤ) ∣ a (pair 0 0)
  swap
  · exact Or.inl ⟨p,hq,hp,hn,h0⟩
  by_cases h1 : (p : ℤ) ∣ a (pair 1 1)
  swap
  · exact Or.inr (Or.inl ⟨p,hq,hp,hn,h1⟩)
  exact Or.inr (Or.inr ⟨p,hq.out,hp,fun he => (Nat.prime_iff_prime_int.mp hq.out).not_isUnit
    (isUnit_of_dvd_one he),h0,h1⟩)

end QuadFour

private theorem density_from_lattice (hd : 2 ≤ d) (h₁ : d ≤ n)
    (hLoc : ∃ l, Tendsto (latticeRatio d n (AllLocal n)) atTop (nhds l))
    (hSparse : 3 ≤ d → Tendsto (fun A : ℝ =>
      ((lattice d n (fun f => AllLocal n f ∧ ¬ HasSolutionsIn f ℚ) A).ncard : ℝ) /
        A ^ Fintype.card (Mon d n)) atTop (nhds 0)) :
    Tendsto (ρ d n) atTop (nhds (ρLoc d n)) := by
  refine density_of_estimates d n (local_convergence_of_lattice d n hLoc) ?_
  rcases eq_or_lt_of_le hd with e | h
  · subst d
    rw [show exceptionalRatio 2 n = fun _ => 0 from funext (exceptional_quadratic n)]
    exact tendsto_const_nhds
  rw [exceptionalRatio_eq, latticeRatio_congr d n
    (P := fun f => HasSolutionsIn f 𝔸 ∧ ¬ HasSolutionsIn f ℚ)
    (Q := fun f => AllLocal n f ∧ ¬ HasSolutionsIn f ℚ)
    (fun _ hf => and_congr (local_iff hf) Iff.rfl)]
  exact density_zero_of_sparse d n hd h₁ _ (hSparse h)

/-- For `n ≥ 2`, the proportion of quadrics with a rational point tends to the local density. -/
theorem quadrics (hn : 2 ≤ n) : Tendsto (ρ 2 n) atTop (nhds (ρLoc 2 n)) := by
  rcases eq_or_lt_of_le hn with rfl | h
  · exact Conic.conic_case
  rcases eq_or_lt_of_le (show 3 ≤ n from h) with rfl | h
  · exact density_from_lattice 2 3 le_rfl (by decide)
      (local_limit_of_sieve 2 3 (LocalSieve.finite_limit le_rfl (by decide))
        (Medium.tail_of_large le_rfl (by decide) le_rfl QuadFour.large_thin))
      (fun h => False.elim (by omega))
  · exact PrimitiveLimit.quad_case n h


private lemma latticeRatio_mono {P Q : Form n → Prop} (h : ∀ f, P f → Q f) (A : ℝ) :
    latticeRatio d n P A ≤ latticeRatio d n Q A := by
  unfold latticeRatio
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (fun a (ha : a ∈ lattice d n P A) =>
    (⟨ha.1, ha.2.1, h _ ha.2.2⟩ : a ∈ lattice d n Q A)) (lattice_finite d n Q A)

private lemma latticeRatio_nonneg (P : Form n → Prop) (A : ℝ) : 0 ≤ latticeRatio d n P A := by
  unfold latticeRatio; positivity

private lemma tail_le (w : ℕ) (A : ℝ) : latticeRatio d n (Tail n w) A ≤
    latticeRatio d n (fun f => SmallLocal n w f ∧ ¬ HasSolutionsIn f ℚ) A :=
  latticeRatio_mono d n (fun _ ⟨hs, p, hp, _, hbad⟩ => ⟨hs, fun hq => hbad (solution_map
    (algebraMap ℚ (@Padic p hp)) hq)⟩) A

private lemma failures_le (w : ℕ) (A : ℝ) :
    latticeRatio d n (fun f => AllLocal n f ∧ ¬ HasSolutionsIn f ℚ) A ≤
    latticeRatio d n (fun f => SmallLocal n w f ∧ ¬ HasSolutionsIn f ℚ) A :=
  latticeRatio_mono d n (fun _ ⟨hl, hq⟩ => ⟨⟨hl.1, fun p _ _ => hl.2 p⟩, hq⟩) A

/-- For `3 ≤ d ≤ n`, the rational proportion tends to the local density if, for every `ε > 0`, some
cutoff `w` makes the primitive lattice proportion passing `SmallLocal n w` but lacking a nonzero
rational zero eventually at most `ε`. -/
theorem higher_of_core (hd : 3 ≤ d) (h₁ : d ≤ n)
    (hcore : ∀ ε : ℝ, 0 < ε → ∃ w : ℕ, ∀ᶠ A : ℝ in atTop,
      latticeRatio d n (fun f => SmallLocal n w f ∧ ¬ HasSolutionsIn f ℚ) A ≤ ε) :
    Tendsto (ρ d n) atTop (nhds (ρLoc d n)) := by
  have hd2 : 2 ≤ d := by omega
  have hLoc : ∃ l, Tendsto (latticeRatio d n (AllLocal n)) atTop (nhds l) := by
    refine local_limit_of_sieve d n (LocalSieve.finite_limit hd2 h₁) fun ε hε => ?_
    obtain ⟨w, hw⟩ := hcore ε hε
    exact ⟨w, hw.mono fun A hA => (tail_le d n w A).trans hA⟩
  refine density_of_estimates d n (local_convergence_of_lattice d n hLoc) ?_
  rw [exceptionalRatio_eq, latticeRatio_congr d n
    (P := fun f => HasSolutionsIn f 𝔸 ∧ ¬ HasSolutionsIn f ℚ)
    (Q := fun f => AllLocal n f ∧ ¬ HasSolutionsIn f ℚ)
    (fun _ hf => and_congr (local_iff hf) Iff.rfl)]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun A =>
    ha.trans_le (latticeRatio_nonneg d n _ A), fun a ha => ?_⟩
  obtain ⟨w, hw⟩ := hcore (a / 2) (by linarith)
  exact hw.mono fun A hA => ((failures_le d n w A).trans hA).trans_lt (by linarith)

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

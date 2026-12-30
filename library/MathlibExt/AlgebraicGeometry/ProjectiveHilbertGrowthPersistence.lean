/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.ProjectiveHilbertGrowth
import MathlibExt.Combinatorics.Enumerative.MacaulayMonomialShadow
import MathlibExt.RingTheory.MvPolynomial.MacaulayGrowth
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Gotzmann persistence

Let `I` be a homogeneous ideal of a standard graded polynomial ring over a field, generated in
degrees at most `d`, where `0 < d`. If its quotient attains Macaulay's growth bound from `d` to
`d + 1`, it attains the bound at every subsequent step.

## References

* [G. Gotzmann, *Eine Bedingung für die Flachheit und das Hilbertpolynom eines graduierten Ringes*
  (pp. 61–70)][gotzmann1978flachheit] (not read; unverified).
* [G. Caviglia, *A hyperplane restriction theorem and applications to reductions of ideals*
  (Theorem 1.14 and Corollary 1.18)][caviglia2022restriction].
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ProjectiveHilbertGrowthWanted

open MvPolynomial MathlibExt.RingTheory.ProjectiveHilbertGrowth

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type*} [Field k] {n : ℕ}

private abbrev HI (k : Type*) [Field k] (n : ℕ) :=
  HomogeneousIdeal (homogeneousSubmodule (Fin n) k)

private theorem component_mul {a b : MvPolynomial (Fin n) k} {j e : ℕ}
    (ha : a.IsHomogeneous j) (hj : j ≤ e) :
    homogeneousComponent e (a * b) = a * homogeneousComponent (e - j) b := by
  have hc (p : MvPolynomial (Fin n) k) (t : ℕ) :
      (DirectSum.decompose (homogeneousSubmodule (Fin n) k) p t : MvPolynomial (Fin n) k) =
        homogeneousComponent t p := decomposition.decompose'_apply p t
  simpa only [hc] using
    DirectSum.coe_decompose_mul_of_left_mem_of_le (𝒜 := homogeneousSubmodule (Fin n) k)
      (b := b) ha hj

private theorem mem_vars_of_homogeneous {a : MvPolynomial (Fin n) k} {j : ℕ}
    (ha : a.IsHomogeneous j) (hj : 0 < j) : a ∈ idealOfVars (Fin n) k := by
  rw [← pow_one (idealOfVars (Fin n) k), mem_pow_idealOfVars_iff']
  intro m hm
  exact ha.coeff_eq_zero (by omega)

private theorem gen_in_positive_degree {I : HI k n} {d e : ℕ} (hgen : GeneratedThrough I d)
    (hde : d < e) {p : MvPolynomial (Fin n) k} (hp : p ∈ I.toIdeal) (hpe : p.IsHomogeneous e) :
    p ∈ I.toIdeal * idealOfVars (Fin n) k := by
  rw [hgen] at hp
  obtain ⟨c, s, hs, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hp
  rw [← homogeneousComponent_eq_self hpe, ← hsum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  obtain ⟨hai, j, hj, haj⟩ := hs ha
  rw [smul_eq_mul, mul_comm (c a), component_mul haj (by omega)]
  exact Ideal.mul_mem_mul hai (mem_vars_of_homogeneous (homogeneousComponent_isHomogeneous _ _)
    (by omega))

-- In the specified degree, intersection with a flag ideal agrees with ideal multiplication.
private abbrev Clean (I P : Ideal (MvPolynomial (Fin n) k)) (e : ℕ) :=
  ∀ {a : MvPolynomial (Fin n) k}, a.IsHomogeneous e → a ∈ I → a ∈ P → a ∈ I * P

private abbrev Injects (I P : Ideal (MvPolynomial (Fin n) k))
    (x : MvPolynomial (Fin n) k) (e : ℕ) :=
  ∀ {a : MvPolynomial (Fin n) k}, a.IsHomogeneous e → x * a ∈ I ⊔ P → a ∈ I ⊔ P

private theorem split_hom_sup {A B : HI k n} {e : ℕ} {p : MvPolynomial (Fin n) k}
    (hp : p.IsHomogeneous e) (hab : p ∈ A.toIdeal ⊔ B.toIdeal) :
    ∃ a ∈ A.toIdeal, a.IsHomogeneous e ∧ ∃ b ∈ B.toIdeal, a + b = p := by
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hab
  refine ⟨_, homogeneousComponent_mem_of_mem A.isHomogeneous ha e,
    homogeneousComponent_isHomogeneous e a, _,
      homogeneousComponent_mem_of_mem B.isHomogeneous hb e, ?_⟩
  rw [← map_add, he, homogeneousComponent_eq_self hp]

private theorem split_hom_lin {A B : HI k n} {e : ℕ} {p x : MvPolynomial (Fin n) k}
    (hx : x.IsHomogeneous 1) (hp : p.IsHomogeneous (e + 1))
    (hab : p ∈ A.toIdeal ⊔ B.toIdeal * Ideal.span {x}) :
    ∃ a ∈ A.toIdeal, ∃ b ∈ B.toIdeal, b.IsHomogeneous e ∧ a + x * b = p := by
  obtain ⟨a, ha, z, hz, he⟩ := Submodule.mem_sup.mp hab
  obtain ⟨b, hb, hbz⟩ := Ideal.mem_mul_span_singleton.mp hz
  refine ⟨_, homogeneousComponent_mem_of_mem A.isHomogeneous ha (e + 1), _,
    homogeneousComponent_mem_of_mem B.isHomogeneous hb e,
      homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h := congrArg (homogeneousComponent (e + 1)) he
  simpa only [← hbz, mul_comm b x, map_add, component_mul hx (by omega : 1 ≤ e + 1),
    Nat.add_sub_cancel, homogeneousComponent_eq_self hp] using h

private theorem clean_extend {I P : HI k n} {x : MvPolynomial (Fin n) k} {e : ℕ}
    (hx : x.IsHomogeneous 1) (hc : Clean I.toIdeal P.toIdeal (e + 1))
    (hinj : Injects I.toIdeal P.toIdeal x e) :
    Clean I.toIdeal (P.toIdeal ⊔ Ideal.span {x}) (e + 1) := by
  intro p hp hpI hpP
  obtain ⟨a, ha, b, -, hb, he⟩ := split_hom_lin (A := P) (B := ⊤) hx hp (by simpa using hpP)
  have hxb : x * b ∈ I.toIdeal ⊔ P.toIdeal := by
    rw [← add_sub_cancel_left a (x * b), he]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hpI) (Submodule.mem_sup_right ha)
  obtain ⟨u, hu, hue, v, hv, huv⟩ := split_hom_sup hb (hinj hb hxb)
  have hrI := I.toIdeal.sub_mem hpI (I.toIdeal.mul_mem_left x hu)
  have hrP : p - x * u ∈ P.toIdeal := by
    rw [← he, ← huv, mul_add, add_comm (x * u) (x * v), ← add_assoc, add_sub_cancel_right]
    exact P.toIdeal.add_mem ha (P.toIdeal.mul_mem_left _ hv)
  have hdeg : (p - x * u).IsHomogeneous (e + 1) := by
    apply (homogeneousSubmodule (Fin n) k (e + 1)).sub_mem hp
    change (x * u).IsHomogeneous (e + 1)
    simpa only [add_comm 1 e] using hx.mul hue
  rw [Ideal.mul_sup]
  exact Submodule.mem_sup.mpr ⟨_, hc hdeg hrI hrP, _, Ideal.mul_mem_mul_rev hu
    (Ideal.mem_span_singleton_self x), sub_add_cancel _ _⟩

private theorem clean_descend {I P : HI k n} {x : MvPolynomial (Fin n) k} {e : ℕ}
    (hx : x.IsHomogeneous 1) (hreg : ∀ z, x * z ∈ P.toIdeal → z ∈ P.toIdeal)
    (hc : Clean I.toIdeal P.toIdeal e)
    (hnext : Clean I.toIdeal (P.toIdeal ⊔ Ideal.span {x}) (e + 1)) :
    Clean I.toIdeal P.toIdeal (e + 1) := by
  intro p hp hpI hpP
  have hm := hnext hp hpI (Submodule.mem_sup_left hpP)
  rw [Ideal.mul_sup] at hm
  obtain ⟨a, ha, b, hb, hbe, he⟩ := split_hom_lin (A := I * P) (B := I) hx hp hm
  have hxb : x * b ∈ P.toIdeal := by
    rw [← add_sub_cancel_left a (x * b), he]
    exact P.toIdeal.sub_mem hpP (Ideal.mul_le_right (show a ∈ I.toIdeal * P.toIdeal from ha))
  rw [← he]
  exact (I.toIdeal * P.toIdeal).add_mem ha ((I.toIdeal * P.toIdeal).mul_mem_left x
    (hc hbe hb (hreg b hxb)))

private theorem injects_of_clean {I P : HI k n} {x : MvPolynomial (Fin n) k} {e : ℕ}
    (hx : x.IsHomogeneous 1) (hreg : ∀ z, x * z ∈ P.toIdeal → z ∈ P.toIdeal)
    (hc : Clean I.toIdeal (P.toIdeal ⊔ Ideal.span {x}) (e + 1)) :
    Injects I.toIdeal P.toIdeal x e := by
  intro p hp hm
  have hxp : (x * p).IsHomogeneous (e + 1) := by simpa only [add_comm 1 e] using hx.mul hp
  obtain ⟨a, ha, hae, b, hb, he⟩ := split_hom_sup hxp hm
  have haP : a ∈ P.toIdeal ⊔ Ideal.span {x} := by
    rw [← add_sub_cancel_right a b, he]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr
      (dvd_mul_right x p))) (Submodule.mem_sup_left hb)
  have h := hc hae ha haP
  rw [Ideal.mul_sup] at h
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp h
  obtain ⟨u, hu, hut⟩ := Ideal.mem_mul_span_singleton.mp ht
  have hpu : x * (p - u) ∈ P.toIdeal := by
    rw [mul_sub, ← he, ← hst, ← hut, mul_comm u x, add_right_comm s, add_sub_cancel_right]
    exact P.toIdeal.add_mem (Ideal.mul_le_right hs) hb
  exact Submodule.mem_sup.mpr ⟨u, hu, p - u, hreg _ hpu, add_sub_cancel _ _⟩

-- Ascend the flag in degree d + 1, then descend in degree d + 2 from the generator bound.
private theorem flag_injects_succ {I : HI k n} {d : ℕ} (hgen : GeneratedThrough I d)
    (P : ℕ → HI k n) (x : ℕ → MvPolynomial (Fin n) k)
    (h0 : (P 0).toIdeal = ⊥) (hn : (P n).toIdeal = idealOfVars (Fin n) k)
    (hP : ∀ j < n, (P (j + 1)).toIdeal = (P j).toIdeal ⊔ Ideal.span {x j})
    (hlin : ∀ j < n, (x j).IsHomogeneous 1)
    (hreg : ∀ j < n, ∀ z, x j * z ∈ (P j).toIdeal → z ∈ (P j).toIdeal)
    (hinj : ∀ j < n, Injects I.toIdeal (P j).toIdeal (x j) d) :
    ∀ j < n, Injects I.toIdeal (P j).toIdeal (x j) (d + 1) := by
  have up (j : ℕ) (hj : j ≤ n) : Clean I.toIdeal (P j).toIdeal (d + 1) := by
    induction j with
    | zero => rw [h0]; exact fun _ _ hz => by simpa using hz
    | succ j ih =>
      rw [hP j hj]
      exact clean_extend (hlin j hj) (ih (by omega)) (hinj j hj)
  have down (j : ℕ) (hj : j ≤ n) : Clean I.toIdeal (P j).toIdeal (d + 2) := by
    induction hj using Nat.decreasingInduction with
    | self => rw [hn]; exact fun hp hi _ => gen_in_positive_degree hgen (by omega) hi hp
    | of_succ j hj ih =>
      rw [hP j hj] at ih
      exact clean_descend (hlin j hj) (hreg j hj) (up j (by omega)) ih
  intro j hj
  exact injects_of_clean (hlin j hj) (hreg j hj) (hP j hj ▸ down (j + 1) hj)

private noncomputable def timesForm (I : HI k n) {x : MvPolynomial (Fin n) k}
    (hx : x.IsHomogeneous 1) (e : ℕ) : quotientPiece I e →ₗ[k] quotientPiece I (e + 1) where
  toFun y := ⟨Ideal.Quotient.mk I.toIdeal x * y.val, by
    rcases y with ⟨_, p, hp, rfl⟩
    refine ⟨x * p, ?_, map_mul (Ideal.Quotient.mkₐ k I.toIdeal) x p⟩
    change (x * p).IsHomogeneous (e + 1)
    simpa only [add_comm 1 e] using hx.mul (show p.IsHomogeneous e from hp)⟩
  map_add' y z := Subtype.ext (mul_add _ _ _)
  map_smul' a y := Subtype.ext (mul_smul_comm _ _ _)

private noncomputable def restrictPiece {A B : HI k n} (hab : A.toIdeal ≤ B.toIdeal) (e : ℕ) :
    quotientPiece A e →ₗ[k] quotientPiece B e where
  toFun y := ⟨Ideal.Quotient.factorₐ k hab y.val, by
    rcases y with ⟨_, p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩⟩
  map_add' y z := Subtype.ext (map_add _ _ _)
  map_smul' a y := Subtype.ext (map_smul (Ideal.Quotient.factorₐ k hab).toLinearMap _ _)

private theorem restrict_surj {A B : HI k n} (hab : A.toIdeal ≤ B.toIdeal) (e : ℕ) :
    Function.Surjective (restrictPiece hab e) := by
  rintro ⟨_, p, hp, rfl⟩
  exact ⟨⟨Ideal.Quotient.mk A.toIdeal p, ⟨p, hp, rfl⟩⟩, rfl⟩

private theorem piece_exact {A B : HI k n} {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1)
    (hB : B.toIdeal = A.toIdeal ⊔ Ideal.span {x}) (e : ℕ) :
    LinearMap.ker (restrictPiece (hB ▸ le_sup_left : A.toIdeal ≤ B.toIdeal) (e + 1)) =
      LinearMap.range (timesForm A hx e) := by
  ext y
  rcases y with ⟨_, p, hp, rfl⟩
  constructor
  · intro hm
    have hpB : p ∈ B.toIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val
      (LinearMap.mem_ker.mp hm))
    rw [hB] at hpB
    obtain ⟨a, ha, b, -, hbe, he⟩ := split_hom_lin (A := A) (B := ⊤) hx hp (by simpa using hpB)
    refine ⟨⟨Ideal.Quotient.mk A.toIdeal b, ⟨b, hbe, rfl⟩⟩, Subtype.ext ?_⟩
    change Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ b = Ideal.Quotient.mk _ p
    rw [← he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul]
  · rintro ⟨⟨_, b, hbe, rfl⟩, he⟩
    have he' := congrArg (Ideal.Quotient.factorₐ k (hB ▸ le_sup_left : A.toIdeal ≤ B.toIdeal))
      (congrArg Subtype.val he)
    change Ideal.Quotient.mk _ (x * b) = Ideal.Quotient.mk B.toIdeal p at he'
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change Ideal.Quotient.mk _ p = 0
    rw [← he', Ideal.Quotient.eq_zero_iff_mem, hB]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right x b))

private theorem times_kernel {A : HI k n} {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1)
    (e : ℕ) : LinearMap.ker (timesForm A hx e) = ⊥ ↔
      ∀ {p : MvPolynomial (Fin n) k}, p.IsHomogeneous e → x * p ∈ A.toIdeal → p ∈ A.toIdeal := by
  constructor
  · intro hk p hp hxp
    let y : quotientPiece A e := ⟨Ideal.Quotient.mk A.toIdeal p, ⟨p, hp, rfl⟩⟩
    have hy : y ∈ LinearMap.ker (timesForm A hx e) := by
      apply LinearMap.mem_ker.mpr
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hxp)
    rw [hk, Submodule.mem_bot] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hy)
  · intro h
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨_, p, hp, rfl⟩ hy
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hp (Ideal.Quotient.eq_zero_iff_mem.mp
      (congrArg Subtype.val (LinearMap.mem_ker.mp hy))))

private theorem section_defect {A B : HI k n} {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1)
    (hB : B.toIdeal = A.toIdeal ⊔ Ideal.span {x}) (e : ℕ) :
    ∃ q : ℕ, hilbertFunction A (e + 1) + q = hilbertFunction A e + hilbertFunction B (e + 1) ∧
      (q = 0 ↔ ∀ {p : MvPolynomial (Fin n) k}, p.IsHomogeneous e → x * p ∈ A.toIdeal →
        p ∈ A.toIdeal) := by
  let g := restrictPiece (hB ▸ le_sup_left : A.toIdeal ≤ B.toIdeal) (e + 1)
  have hsurj : Function.Surjective g := restrict_surj _ _
  have hg := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hg
  have hker : LinearMap.ker g = LinearMap.range (timesForm A hx e) := piece_exact hx hB e
  rw [hker] at hg
  have hf := LinearMap.finrank_range_add_finrank_ker (timesForm A hx e)
  refine ⟨_, ?_, Submodule.finrank_eq_zero.trans (times_kernel hx e)⟩
  unfold hilbertFunction
  omega

-- After j hyperplanes and r degree increases, each binomial block has this shifted size.
private def profile {d h : ℕ} (E : MacaulayExpansion d h) (r j : ℕ) : ℕ :=
  ∑ i, (E.upper i + r - j).choose (i.val + 1 + r)

private theorem profile_pascal {d h : ℕ} (E : MacaulayExpansion d h) (r j : ℕ) :
    profile E (r + 1) j = profile E r j + profile E (r + 1) (j + 1) := by
  unfold profile
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hj : j ≤ E.upper i + r
  · rw [show E.upper i + (r + 1) - j = (E.upper i + r - j) + 1 by omega,
      show E.upper i + (r + 1) - (j + 1) = E.upper i + r - j by omega]
    exact Nat.choose_succ_succ _ _
  · simp [show E.upper i + (r + 1) - j = 0 by omega,
      show E.upper i + r - j = 0 by omega, show E.upper i + (r + 1) - (j + 1) = 0 by omega,
      Nat.choose_eq_zero_of_lt (show 0 < i.val + 1 + r by omega),
      Nat.choose_eq_zero_of_lt (show 0 < i.val + 1 + (r + 1) by omega)]

private theorem profile_two {d h : ℕ} (E : MacaulayExpansion d h) :
    Nat.macaulayPow (d + 1) E.successor = profile E 2 0 := by
  let a : Fin (d + 1) → ℕ := Fin.cons 0 fun i => E.upper i + 1
  have ha : StrictMono a := Fin.strictMono_cons.mpr
    ⟨fun _ => Nat.zero_lt_succ _, fun i j hij => Nat.succ_lt_succ (E.strictMono hij)⟩
  have hsum := Nat.macaulayPow_sum_choose (d + 1) a ha
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  simpa [a, MacaulayExpansion.successor, profile, Nat.add_assoc] using hsum

private theorem profile_vanish {d h : ℕ} (E : MacaulayExpansion d h) {r j : ℕ}
    (hz : profile E r j = 0) : profile E (r + 1) j = 0 := by
  unfold profile at hz ⊢
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.single_le_sum
    (fun i _ => Nat.zero_le ((E.upper i + r - j).choose (i.val + 1 + r))) hi
  rw [hz, Nat.le_zero, Nat.choose_eq_zero_iff] at h
  exact Nat.choose_eq_zero_of_lt (by omega)

private theorem last_section_zero {J : HI k n} (hJ : idealOfVars (Fin n) k ≤ J.toIdeal)
    {e : ℕ} (he : 0 < e) : hilbertFunction J e = 0 := by
  have hz : quotientPiece J e = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (mem_vars_of_homogeneous hp he))
  simp [hilbertFunction, hz]

private theorem squeeze_flag {n : ℕ} {a b p q : ℕ → ℕ}
    (ha : ∀ j < n, a j ≤ p j) (hb : ∀ j < n, b j ≤ a j + b (j + 1))
    (hq : ∀ j, q j = p j + q (j + 1)) (hn : b n = 0) (h0 : b 0 = q 0) :
    (∀ j ≤ n, b j = q j) ∧ (∀ j < n, b j = a j + b (j + 1)) := by
  have bound (j : ℕ) (hj : j ≤ n) : b j ≤ q j := by
    induction hj using Nat.decreasingInduction with
    | self => simp [hn]
    | of_succ j hj ih => exact (hb j hj).trans ((hq j) ▸ Nat.add_le_add (ha j hj) ih)
  have sharp (j : ℕ) (hj : j ≤ n) : b j = q j := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      have h := ih (Nat.le_of_succ_le hj)
      grind [bound (j + 1) hj, ha j hj, hb j hj, hq j]
  exact ⟨sharp, fun j hj => by grind [sharp j hj.le, sharp (j + 1) hj, ha j hj, hb j hj, hq j]⟩

private theorem step_from_section_bounds (I : HI k n) {d : ℕ} (hgen : GeneratedThrough I d)
    (E : MacaulayExpansion d (hilbertFunction I d)) (heq : hilbertFunction I (d + 1) = E.successor)
    (P : ℕ → HI k n) (x : ℕ → MvPolynomial (Fin n) k)
    (h0 : P 0 = ⊥) (hn : (P n).toIdeal = idealOfVars (Fin n) k)
    (hP : ∀ j < n, (P (j + 1)).toIdeal = (P j).toIdeal ⊔ Ideal.span {x j})
    (hlin : ∀ j < n, (x j).IsHomogeneous 1)
    (hreg : ∀ j < n, ∀ z, x j * z ∈ (P j).toIdeal → z ∈ (P j).toIdeal)
    (hgreen : ∀ j < n, hilbertFunction (I ⊔ P j) d ≤ profile E 0 j) :
    hilbertFunction I (d + 2) = Nat.macaulayPow (d + 1) (hilbertFunction I (d + 1)) := by
  let H (r j : ℕ) := hilbertFunction (I ⊔ P j) (d + r)
  have hlast (r : ℕ) (hr : 0 < r) : H r n = 0 :=
    last_section_zero (by rw [← hn]; exact le_sup_right) (by omega)
  have rel (r j : ℕ) (hj : j < n) : ∃ z : ℕ, H (r + 1) j + z = H r j + H (r + 1) (j + 1) ∧
      (z = 0 ↔ Injects I.toIdeal (P j).toIdeal (x j) (d + r)) := by
    exact section_defect (A := I ⊔ P j) (B := I ⊔ P (j + 1)) (hlin j hj)
      (by simp only [HomogeneousIdeal.toIdeal_sup, hP j hj, sup_assoc]) (d + r)
  obtain ⟨sharp, clean⟩ := squeeze_flag (a := H 0) (b := H 1) hgreen
    (fun j hj => by
      obtain ⟨z, hz, -⟩ := rel 0 j hj
      exact (Nat.le_add_right _ _).trans hz.le)
    (profile_pascal E 0) (hlast 1 (by decide))
    (by simpa [H, h0, profile, MacaulayExpansion.successor] using heq)
  have hinj (j : ℕ) (hj : j < n) : Injects I.toIdeal (P j).toIdeal (x j) d := by
    obtain ⟨z, hz, hinj⟩ := rel 0 j hj
    exact hinj.mp (Nat.add_left_cancel (show H 1 j + z = H 1 j + 0 from hz.trans (clean j hj).symm))
  have hi := flag_injects_succ hgen P x (by simp [h0]) hn hP hlin hreg hinj
  have sharp' (j : ℕ) (hj : j ≤ n) : H 2 j = profile E 2 j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [hlast 2 (by decide)]
      exact (profile_vanish E ((sharp n le_rfl).symm.trans (hlast 1 (by decide)))).symm
    | of_succ j hj ih =>
      obtain ⟨z, hz, hin⟩ := rel 1 j hj
      rw [hin.mpr (hi j hj), add_zero, sharp j hj.le, ih, ← profile_pascal] at hz
      exact hz
  rw [heq, profile_two]
  simpa [H, h0] using sharp' 0 (Nat.zero_le _)

private theorem generatedThrough_mono {I : HomogeneousIdeal (homogeneousSubmodule (Fin n) k)}
    {d t : ℕ} (hgen : GeneratedThrough I d) (hdt : d ≤ t) : GeneratedThrough I t := by
  unfold GeneratedThrough at hgen ⊢
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hf => hf.1)
  · conv_lhs => rw [hgen]
    apply Ideal.span_mono
    rintro f ⟨hf, j, hj, hfj⟩
    exact ⟨hf, j, hj.trans hdt, hfj⟩

variable {K : Type*} [Field K] [Algebra k K]

private theorem base_change {I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) k)}
    {d : ℕ} (hgen : GeneratedThrough I d) :
    ∃ J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K),
      J.toIdeal = I.toIdeal.map (MvPolynomial.map (algebraMap k K)) ∧ GeneratedThrough J d ∧
      ∀ e, hilbertFunction J e = hilbertFunction I e := by
  let φ := MvPolynomial.map (σ := Fin (n + 1)) (algebraMap k K)
  obtain ⟨hJ, he⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map
    n k K I.toIdeal (fun _ hp e => homogeneousComponent_mem_of_mem I.isHomogeneous hp e)
  let J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨I.toIdeal.map φ, fun e p hp => by
      rw [show (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) p e :
          MvPolynomial (Fin (n + 1)) K) = homogeneousComponent e p
            from decomposition.decompose'_apply p e]
      exact hJ p hp e⟩
  refine ⟨J, rfl, ?_, ?_⟩
  · unfold GeneratedThrough
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hf => hf.1)
    change I.toIdeal.map φ ≤ _
    conv_lhs => rw [hgen, Ideal.map_span]
    apply Ideal.span_mono
    rintro _ ⟨p, ⟨hp, j, hj, hpj⟩, rfl⟩
    exact ⟨Ideal.mem_map_of_mem φ hp, j, hj, hpj.map _⟩
  · intro e
    obtain ⟨f, -⟩ := he e
    rw [hilbertFunction_eq_finrank_piece, hilbertFunction_eq_finrank_piece]
    exact f.finrank_eq.symm.trans Module.finrank_baseChange

/-- The flag bound to be supplied by iterated generic hyperplane restriction. -/
private def HasSectionBounds {F : Type*} [Field F] {m e : ℕ} (J : HI F m)
    (E : MacaulayExpansion e (hilbertFunction J e)) : Prop :=
  ∃ (P : ℕ → HI F m) (x : ℕ → MvPolynomial (Fin m) F),
    P 0 = ⊥ ∧ (P m).toIdeal = idealOfVars (Fin m) F ∧
    (∀ j < m, (P (j + 1)).toIdeal = (P j).toIdeal ⊔ Ideal.span {x j}) ∧
    (∀ j < m, (x j).IsHomogeneous 1) ∧
    (∀ j < m, ∀ z, x j * z ∈ (P j).toIdeal → z ∈ (P j).toIdeal) ∧
    ∀ j < m, hilbertFunction (J ⊔ P j) e ≤ profile E 0 j

private def raise {d : ℕ} (a : Fin d → ℕ) : Fin (d + 1) → ℕ := Fin.cons 0 fun i => a i + 1

private theorem raise_strict {d : ℕ} {a : Fin d → ℕ} (h : StrictMono a) : StrictMono (raise a) :=
  Fin.strictMono_cons.mpr ⟨fun _ => Nat.zero_lt_succ _, fun _ _ hij => Nat.succ_lt_succ (h hij)⟩

private theorem raise_weight {d h : ℕ} (E : MacaulayExpansion d h) :
    (∑ i, (raise E.upper i).choose (i.val + 1)) = Nat.macaulayPow d h := by
  rw [← E.successor_eq_macaulayPow]
  simp [raise, Fin.sum_univ_succ, MacaulayExpansion.successor, Nat.add_assoc]

private theorem pow_strict {d : ℕ} (hd : 0 < d) : StrictMono (Nat.macaulayPow d) := by
  refine (Nat.macaulayPow_mono d).strictMono_of_injective ?_
  intro a b h
  obtain ⟨E⟩ := MacaulayExpansion.nonempty hd a
  obtain ⟨F⟩ := MacaulayExpansion.nonempty hd b
  have hh := MetaMathlibExt.mms_rep_unique (d + 1) _ _
    (raise_strict E.strictMono) (raise_strict F.strictMono)
    ((raise_weight E).trans (h.trans (raise_weight F).symm))
  have hEF : E.upper = F.upper := funext fun i =>
    Nat.succ.inj (by simpa [raise] using congrFun hh i.succ)
  exact E.value_eq.symm.trans (hEF ▸ F.value_eq)

private theorem pow_excess {d : ℕ} (hd : 0 < d) {a b : ℕ} (hab : a ≤ b) :
    Nat.macaulayPow d a + b ≤ Nat.macaulayPow d b + a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have hstep : Nat.macaulayPow d b < Nat.macaulayPow d (b + 1) :=
      pow_strict hd (Nat.lt_succ_self b)
    omega

private def restrictSize {d : ℕ} (a : Fin d → ℕ) (j : ℕ) := ∑ i, (a i - j).choose (i.val + 1)

private theorem pow_restrict {d : ℕ} {a : Fin d → ℕ} (ha : StrictMono a) (j : ℕ) :
    Nat.macaulayPow d (restrictSize a j) = ∑ i, (a i - j + 1).choose (i.val + 2) := by
  let b (i : Fin d) := max i.val (a i - j)
  have hb : StrictMono b := by
    intro i l h
    have hij : i.val < l.val := h
    have hlt := ha h
    dsimp [b]
    omega
  have v (i : Fin d) : (b i).choose (i.val + 1) = (a i - j).choose (i.val + 1) := by
    by_cases h : i.val ≤ a i - j
    · simp [b, h]
    · simp [b, max_eq_left (by omega : a i - j ≤ i.val),
        Nat.choose_eq_zero_of_lt (by omega : a i - j < i.val + 1)]
  have w (i : Fin d) : (b i + 1).choose (i.val + 2) = (a i - j + 1).choose (i.val + 2) := by
    by_cases h : i.val ≤ a i - j
    · simp [b, h]
    · simp [b, max_eq_left (by omega : a i - j ≤ i.val),
        Nat.choose_eq_zero_of_lt (by omega : a i - j + 1 < i.val + 2)]
  simpa only [v, w, restrictSize] using Nat.macaulayPow_sum_choose d b hb

private theorem restrict_pascal {d : ℕ} {a : Fin d → ℕ} (ha : StrictMono a) (j : ℕ) :
    Nat.macaulayPow d (restrictSize a (j + 1)) + restrictSize a j =
      Nat.macaulayPow d (restrictSize a j) := by
  rw [pow_restrict ha, pow_restrict ha, restrictSize, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j < a i
  · rw [show a i - (j + 1) + 1 = a i - j by omega,
      Nat.choose_succ_succ' (a i - j) (i.val + 1), add_comm]
  · simp [Nat.sub_eq_zero_of_le (by omega : a i ≤ j + 1),
      Nat.sub_eq_zero_of_le (by omega : a i ≤ j),
      Nat.choose_eq_zero_of_lt (by omega : 1 < i.val + 2)]

private theorem restrict_next {d : ℕ} {a : Fin d → ℕ} (hd : 0 < d) (ha : StrictMono a)
    {c q j : ℕ} (hc : c ≤ restrictSize a j) (hq : Nat.macaulayPow d q + c ≤ Nat.macaulayPow d c) :
    q ≤ restrictSize a (j + 1) := by
  apply (pow_strict hd).le_iff_le.mp
  have := pow_excess hd hc
  have := restrict_pascal ha j
  omega

private def linearSpan {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1) : HI k n :=
  ⟨Ideal.span {x}, Ideal.homogeneous_span _ _ (fun y (hy : y = x) => hy ▸ ⟨1, hx⟩)⟩

private abbrev cut (I : HI k n) {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1) :=
  I ⊔ linearSpan hx

private def col (I : HI k n) {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1) : HI k n := by
  refine ⟨I.toIdeal.colon {x}, ?_⟩
  intro e p hp
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hp ⊢
  have h := homogeneousComponent_mem_of_mem I.isHomogeneous hp (e + 1)
  rw [component_mul hx (by omega), Nat.add_sub_cancel] at h
  rw [show (DirectSum.decompose (homogeneousSubmodule (Fin n) k) p e :
    MvPolynomial (Fin n) k) = homogeneousComponent e p from decomposition.decompose'_apply p e]
  exact h

private theorem mem_col {I : HI k n} {x p : MvPolynomial (Fin n) k} {hx : x.IsHomogeneous 1} :
    p ∈ (col I hx).toIdeal ↔ x * p ∈ I.toIdeal := by
  change p ∈ I.toIdeal.colon {x} ↔ _
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

private theorem le_col (I : HI k n) {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1) :
    I.toIdeal ≤ (col I hx).toIdeal := fun _ hp => mem_col.mpr (I.toIdeal.mul_mem_left _ hp)

private theorem h_mono {A B : HI k n} (hab : A.toIdeal ≤ B.toIdeal) (e : ℕ) :
    hilbertFunction B e ≤ hilbertFunction A e := LinearMap.finrank_le_finrank_of_surjective
      (restrict_surj hab e)

private theorem cut_add_col (I : HI k n) {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1)
    (e : ℕ) : hilbertFunction (cut I hx) (e + 1) + hilbertFunction (col I hx) e =
      hilbertFunction I (e + 1) := by
  let f := timesForm I hx e
  let g := restrictPiece (le_col I hx) e
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext y
    rcases y with ⟨_, p, hp, rfl⟩
    simp only [LinearMap.mem_ker, Subtype.ext_iff]
    change Ideal.Quotient.mk _ (x * p) = 0 ↔ Ideal.Quotient.mk (col I hx).toIdeal p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, mem_col]
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hg := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr (restrict_surj _ _), finrank_top, ← hker] at hg
  let u := restrictPiece (B := cut I hx) (le_sup_left : I.toIdeal ≤ (cut I hx).toIdeal) (e + 1)
  have hu := LinearMap.finrank_range_add_finrank_ker u
  rw [LinearMap.range_eq_top.mpr (restrict_surj _ _), finrank_top,
    show LinearMap.ker u = LinearMap.range f from piece_exact hx rfl e] at hu
  unfold hilbertFunction
  omega

private theorem cut_strict_one (I : HI k n) {x : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1)
    (hn : x ∉ I.toIdeal) : hilbertFunction (cut I hx) 1 < hilbertFunction I 1 := by
  have hh := cut_add_col I hx 0
  have hz : hilbertFunction (col I hx) 0 ≠ 0 := by
    intro h
    let u : quotientPiece (col I hx) 0 :=
      ⟨Ideal.Quotient.mk _ 1, ⟨1, isHomogeneous_one (Fin n) k, rfl⟩⟩
    have hu := finrank_zero_iff_forall_zero.mp h u
    have hp : (1 : MvPolynomial (Fin n) k) ∈ (col I hx).toIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hu)
    exact hn (by simpa only [mul_one] using mem_col.mp hp)
  change hilbertFunction (cut I hx) 1 + _ = hilbertFunction I 1 at hh
  omega

private theorem swap_le (I : HI k n) {x y : MvPolynomial (Fin n) k}
    (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1) (e : ℕ)
    (hs : hilbertFunction (cut (col I hx) hy) e = hilbertFunction (cut (col I hy) hx) e) :
    hilbertFunction (col (cut I hx) hy) e ≤ hilbertFunction (cut (col I hx) hy) e := by
  rw [hs]
  apply h_mono
  change (col I hy).toIdeal ⊔ Ideal.span {x} ≤ _
  refine sup_le (fun p hp => mem_col.mpr (Submodule.mem_sup_left (mem_col.mp hp))) ?_
  apply Ideal.span_le.mpr
  rintro p (rfl : p = x)
  exact mem_col.mpr (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)))

private structure SectionSystem (x : ℕ → MvPolynomial (Fin n) k)
    (hx : ∀ j, (x j).IsHomogeneous 1) where
  good : ℕ → HI k n → Prop
  add : ∀ {s I}, good s I → good (s + 1) (cut I (hx s))
  colon : ∀ {s I}, good s I → good (s + 1) (col I (hx s))
  spans : ∀ {s I}, good s I → x s ∈ I.toIdeal → idealOfVars (Fin n) k ≤ I.toIdeal
  swap : ∀ {s I}, good s I → ∀ e, hilbertFunction (cut (col I (hx s)) (hx (s + 1))) e =
    hilbertFunction (cut (col I (hx (s + 1))) (hx s)) e

-- Adding a form lowers the dimension in degree one; taking its colon lowers the degree.
private theorem green_rank {x : ℕ → MvPolynomial (Fin n) k} {hx : ∀ j, (x j).IsHomogeneous 1}
    (G : SectionSystem x hx) {s I} (hg : G.good s I) (e : ℕ) :
    hilbertFunction I (e + 2) ≤
      Nat.macaulayPow (e + 1) (hilbertFunction (col I (hx s)) (e + 1)) := by
  suffices go : ∀ t e s (I : HI k n), G.good s I → e + hilbertFunction I 1 = t →
      hilbertFunction I (e + 2) ≤ Nat.macaulayPow (e + 1) (hilbertFunction (col I (hx s)) (e + 1))
      from go _ e s I hg rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro e s I hg ht
    by_cases hfull : x s ∈ I.toIdeal
    · rw [last_section_zero (G.spans hg hfull) (by omega)]
      exact Nat.zero_le _
    let A := cut I (hx s)
    let B := col I (hx s)
    let C := cut B (hx (s + 1))
    let D := col B (hx (s + 1))
    have hlt : hilbertFunction A 1 < hilbertFunction I 1 := cut_strict_one I (hx s) hfull
    have hA := ih _ (show e + hilbertFunction A 1 < t by omega) e (s + 1) A (G.add hg) rfl
    have hw := swap_le I (hx s) (hx (s + 1)) (e + 1) (G.swap hg _)
    have hq : hilbertFunction A (e + 2) ≤ Nat.macaulayPow (e + 1) (hilbertFunction C (e + 1)) :=
      hA.trans (Nat.macaulayPow_mono _ hw)
    rw [← cut_add_col I (hx s) (e + 1)]
    change hilbertFunction A (e + 2) + hilbertFunction B (e + 1) ≤ _
    cases e with
    | zero =>
      change hilbertFunction A 2 + hilbertFunction B 1 ≤ Nat.macaulayPow 1 (hilbertFunction B 1)
      by_cases hc : x (s + 1) ∈ B.toIdeal
      · have hB : hilbertFunction B 1 = 0 := last_section_zero (G.spans (G.colon hg) hc) (by decide)
        have hC := h_mono (B := C) (A := B) le_sup_left 1
        change hilbertFunction A 2 ≤ Nat.macaulayPow 1 (hilbertFunction C 1) at hq
        have hc0 : hilbertFunction C 1 = 0 := by omega
        simpa [hB, hc0] using hq
      · have hpos : hilbertFunction C 1 < hilbertFunction B 1 := cut_strict_one B _ hc
        have hle : (hilbertFunction C 1 + 1).choose 2 ≤ (hilbertFunction B 1).choose 2 :=
          Nat.choose_le_choose _ hpos
        change hilbertFunction A 2 ≤ Nat.macaulayPow 1 (hilbertFunction C 1) at hq
        rw [Nat.macaulayPow_one] at hq ⊢
        rw [Nat.choose_succ_succ' (hilbertFunction B 1) 1, Nat.choose_one_right]
        rw [Nat.add_comm (hilbertFunction B 1)]
        exact Nat.add_le_add_right (hq.trans hle) _
    | succ e =>
      have hm := h_mono (le_col I (hx s)) 1
      change hilbertFunction B 1 ≤ hilbertFunction I 1 at hm
      have hB := ih _ (show e + hilbertFunction B 1 < t by omega) e (s + 1) B (G.colon hg) rfl
      have heq := cut_add_col B (hx (s + 1)) (e + 1)
      change hilbertFunction C (e + 2) + hilbertFunction D (e + 1) = _ at heq
      rw [← heq] at hB ⊢
      exact (Nat.add_le_add_right hq _).trans (Nat.macaulayPow_succ_add_le _ _ _ hB)

private theorem green_weak {x : ℕ → MvPolynomial (Fin n) k} {hx : ∀ j, (x j).IsHomogeneous 1}
    (G : SectionSystem x hx) {s I} (hg : G.good s I) {d : ℕ} (hd : 0 < d) :
    Nat.macaulayPow d (hilbertFunction (cut I (hx s)) d) + hilbertFunction I d ≤
      Nat.macaulayPow d (hilbertFunction I d) := by
  cases d with
  | zero => omega
  | succ d =>
    cases d with
    | zero =>
      by_cases h : x s ∈ I.toIdeal
      · have hz : hilbertFunction I 1 = 0 := last_section_zero (G.spans hg h) (by decide)
        have hz' := (h_mono (A := I) (B := cut I (hx s)) le_sup_left 1).trans hz.le
        simp only [show 0 + 1 = 1 from rfl, hz, Nat.le_zero.mp hz',
          Nat.macaulayPow_zero_right, le_refl]
      · have h := cut_strict_one I (hx s) h
        rw [Nat.macaulayPow_one, Nat.macaulayPow_one, Nat.choose_succ_succ' (hilbertFunction I 1) 1,
          Nat.choose_one_right, Nat.add_comm (hilbertFunction I 1)]
        exact Nat.add_le_add_right (Nat.choose_le_choose _ h) _
    | succ e =>
      have hh := green_rank G hg e
      have he := cut_add_col I (hx s) (e + 1)
      exact he ▸ Nat.macaulayPow_succ_add_le (e + 1) _ _ (he ▸ hh)

private def partialFlag {x : ℕ → MvPolynomial (Fin n) k}
    (hx : ∀ j, (x j).IsHomogeneous 1) : ℕ → HI k n
  | 0 => ⊥
  | s + 1 => cut (partialFlag hx s) (hx s)

private theorem green_all {x : ℕ → MvPolynomial (Fin n) k} {hx : ∀ j, (x j).IsHomogeneous 1}
    (G : SectionSystem x hx) {I} (hg : G.good 0 I) {d : ℕ} (hd : 0 < d)
    (E : MacaulayExpansion d (hilbertFunction I d)) (j : ℕ) :
    hilbertFunction (I ⊔ partialFlag hx j) d ≤ profile E 0 j := by
  have hp (s : ℕ) : I ⊔ partialFlag hx (s + 1) = cut (I ⊔ partialFlag hx s) (hx s) :=
    (sup_assoc ..).symm
  have hgood (s : ℕ) : G.good s (I ⊔ partialFlag hx s) := by
    induction s with
    | zero => simpa only [partialFlag, sup_bot_eq] using hg
    | succ s ih => rw [hp]; exact G.add ih
  induction j with
  | zero => simpa [profile, partialFlag] using E.value_eq.ge
  | succ j ih =>
    rw [hp]
    apply restrict_next hd E.strictMono (show _ ≤ restrictSize E.upper j from ih)
    exact green_weak G (hgood j) hd

private abbrev transports (f : k ≃+* k) (I J : HI k n) :=
  J.toIdeal = I.toIdeal.map (mapEquiv (Fin n) f : _ →+* _)

private theorem transports_mem {f : k ≃+* k} {I J : HI k n} (h : transports f I J)
    (p : MvPolynomial (Fin n) k) : mapEquiv (Fin n) f p ∈ J.toIdeal ↔ p ∈ I.toIdeal := by
  rw [h, Ideal.map_comap_of_equiv]
  change (mapEquiv (Fin n) f).symm (mapEquiv (Fin n) f p) ∈ I.toIdeal ↔ _
  rw [RingEquiv.symm_apply_apply]

private theorem transports_of_mem (f : k ≃+* k) (I J : HI k n)
    (h : ∀ p, mapEquiv (Fin n) f p ∈ J.toIdeal ↔ p ∈ I.toIdeal) : transports f I J := by
  unfold transports
  rw [Ideal.map_comap_of_equiv]
  ext y
  obtain ⟨p, rfl⟩ := (mapEquiv (Fin n) f).surjective y
  change _ ↔ (mapEquiv (Fin n) f).symm (mapEquiv (Fin n) f p) ∈ I.toIdeal
  rw [RingEquiv.symm_apply_apply]
  exact h p

private theorem transports_col {f : k ≃+* k} {I J : HI k n} (h : transports f I J)
    {x y : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1)
    (he : mapEquiv (Fin n) f x = y) : transports f (col I hx) (col J hy) := by
  apply transports_of_mem
  intro p
  rw [mem_col, mem_col, ← he, ← map_mul, transports_mem h]

private theorem transports_cut {f : k ≃+* k} {I J : HI k n} (h : transports f I J)
    {x y : MvPolynomial (Fin n) k} (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1)
    (he : mapEquiv (Fin n) f x = y) : transports f (cut I hx) (cut J hy) := by
  change J.toIdeal ⊔ Ideal.span {y} = (I.toIdeal ⊔ Ideal.span {x}).map _
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, h, ← he]
  rfl

private theorem transport_dim_le {f : k ≃+* k} {I J : HI k n} (h : transports f I J) (d : ℕ) :
    hilbertFunction I d ≤ hilbertFunction J d := by
  let F := Ideal.quotientEquiv I.toIdeal J.toIdeal (mapEquiv (Fin n) f) h
  let g : quotientPiece I d →+ quotientPiece J d :=
    { toFun := fun p => ⟨F p.val, by
        rcases p with ⟨_, p, hp, rfl⟩
        exact ⟨map f.toRingHom p, (show p.IsHomogeneous d from hp).map _, rfl⟩⟩
      map_zero' := Subtype.ext F.map_zero
      map_add' := fun u v => Subtype.ext (F.map_add _ _) }
  have hg : Function.Injective g := fun _ _ hh =>
    Subtype.ext (F.injective (congrArg Subtype.val hh))
  have hsc (c : k) (p : quotientPiece I d) : g (c • p) = f c • g p := by
    rcases p with ⟨_, p, hp, rfl⟩
    apply Subtype.ext
    change F (c • (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap p) =
      f c • (Ideal.Quotient.mkₐ k J.toIdeal).toLinearMap (map f.toRingHom p)
    rw [← map_smul (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap,
      ← map_smul (Ideal.Quotient.mkₐ k J.toIdeal).toLinearMap]
    change Ideal.Quotient.mk _ (map f.toRingHom (c • p)) =
      Ideal.Quotient.mk _ (f c • map f.toRingHom p)
    simp only [smul_eq_C_mul, map_mul, map_C]
    rfl
  have hb := (Module.finBasis k (quotientPiece I d)).linearIndependent
    |>.map_of_surjective_injectiveₛ f g f.surjective hg hsc
  simpa only [Fintype.card_fin, hilbertFunction] using hb.fintype_card_le_finrank

open Matrix

private abbrev GK (k : Type*) [Field k] := FractionRing (MvPolynomial ℕ k)

private def param (k : Type*) [Field k] (s : ℕ) : GK k :=
  algebraMap (MvPolynomial ℕ k) (GK k) (X s)

private theorem param_injective : Function.Injective (param k) :=
  (IsFractionRing.injective (MvPolynomial ℕ k) (GK k)).comp X_injective

private def permK (a b : ℕ) : GK k ≃+* GK k := IsFractionRing.ringEquivOfRingEquiv
  (renameEquiv k (Equiv.swap a b)).toRingEquiv

private theorem perm_param (a b s : ℕ) :
    permK (k := k) a b (param k s) = param k (Equiv.swap a b s) := by
  rw [permK, param, IsFractionRing.ringEquivOfRingEquiv_algebraMap, param]
  congr 1
  exact rename_X _ _

private theorem perm_const (a b : ℕ) (v : k) :
    permK a b (algebraMap k (GK k) v) = algebraMap k (GK k) v := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial ℕ k) (GK k), permK,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  exact rename_C _ _

private def linearForm (v : Fin n → k) : MvPolynomial (Fin n) k := ∑ j, C (v j) * X j

private theorem homogeneous_linearForm (v : Fin n → k) : (linearForm v).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (v j) j

-- Independent parameters make the forms exchangeable; any block of n rows is invertible.
private def genForm (k : Type*) [Field k] (n s : ℕ) : MvPolynomial (Fin n) (GK k) :=
  linearForm fun j => (param k s) ^ j.val

private theorem perm_form (a b s : ℕ) : mapEquiv (Fin n) (permK (k := k) a b) (genForm k n s) =
    genForm k n (Equiv.swap a b s) := by
  simp [genForm, linearForm, map_C, map_X, perm_param]

private abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

private def substRows (M : Mat n k) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun i => linearForm (M i)

private theorem compose_rows (A B : Mat n k) (i : Fin n) :
    substRows B (linearForm (A i)) = linearForm ((A * B) i) := by
  simp only [substRows, linearForm, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [MvPolynomial.algebraMap_eq]

private theorem row_one (i : Fin n) : linearForm ((1 : Mat n k) i) = X i := by
  classical
  simp [linearForm, Matrix.one_apply, apply_ite C, ite_mul]

private def rowEquiv (A : Mat n k) (ha : IsUnit A.det) :
    MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k :=
  AlgEquiv.ofAlgHom (substRows A) (substRows A⁻¹) (by
    ext1 i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [show substRows A⁻¹ (X i) = linearForm (A⁻¹ i) from aeval_X _ _]
    rw [compose_rows, Matrix.nonsing_inv_mul A ha, row_one]) (by
    ext1 i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [show substRows A (X i) = linearForm (A i) from aeval_X _ _]
    rw [compose_rows, Matrix.mul_nonsing_inv A ha, row_one])

private def rowMatrix (k : Type*) [Field k] (n s : ℕ) : Mat n (GK k) :=
  Matrix.vandermonde fun i => param k (s + i.val)

private theorem rowMatrix_unit (k : Type*) [Field k] (n s : ℕ) : IsUnit (rowMatrix k n s).det :=
  isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ he =>
    Fin.ext (Nat.add_left_cancel (param_injective he)))

private theorem block_spans {L : Ideal (MvPolynomial (Fin n) (GK k))} (s : ℕ)
    (hL : ∀ i : Fin n, genForm k n (s + i.val) ∈ L) : idealOfVars (Fin n) (GK k) ≤ L := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  let M := rowMatrix k n s
  rw [← row_one, ← Matrix.nonsing_inv_mul M (rowMatrix_unit k n s), ← compose_rows]
  change aeval (fun j => linearForm (M j)) (∑ j, C (M⁻¹ i j) * X j) ∈ L
  simp only [map_sum, map_mul, aeval_C, aeval_X]
  exact L.sum_mem fun j _ => L.mul_mem_left _ (hL j)

private abbrev glin (k : Type*) [Field k] (n s : ℕ) : (genForm k n s).IsHomogeneous 1 :=
  homogeneous_linearForm _

private def symGood (k : Type*) [Field k] {n : ℕ} (s : ℕ) (I : HI (GK k) n) : Prop :=
  ∀ a b, s ≤ a → s ≤ b → transports (permK a b) I I

private def genSystem (k : Type*) [Field k] (n : ℕ) : SectionSystem (genForm k n) (glin k n) where
  good := symGood k
  add := by
    intro s I h a b ha hb
    apply transports_cut (h a b (by omega) (by omega))
    rw [perm_form, Equiv.swap_apply_of_ne_of_ne (by omega : s ≠ a) (by omega : s ≠ b)]
  colon := by
    intro s I h a b ha hb
    apply transports_col (h a b (by omega) (by omega))
    rw [perm_form, Equiv.swap_apply_of_ne_of_ne (by omega : s ≠ a) (by omega : s ≠ b)]
  spans := by
    intro s I h hm
    apply block_spans s
    intro i
    have hh := (transports_mem (h s (s + i.val) le_rfl (by omega)) _).mpr hm
    simpa only [perm_form, Equiv.swap_apply_left] using hh
  swap := by
    intro s I h e
    have inv := h s (s + 1) le_rfl (by omega)
    have h1 := perm_form (k := k) (n := n) s (s + 1) s
    have h2 := perm_form (k := k) (n := n) s (s + 1) (s + 1)
    rw [Equiv.swap_apply_left] at h1
    rw [Equiv.swap_apply_right] at h2
    exact le_antisymm
      (transport_dim_le (transports_cut (transports_col inv _ _ h1) _ _ h2) e)
      (transport_dim_le (transports_cut (transports_col inv _ _ h2) _ _ h1) e)

private theorem root_good (I : HI k n) (J : HI (GK k) n)
    (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map (algebraMap k (GK k)))) :
    (genSystem k n).good 0 J := by
  intro a b _ _
  unfold transports
  rw [hJ, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  change MvPolynomial.map (algebraMap k (GK k)) p =
    MvPolynomial.map (permK (k := k) a b).toRingHom (MvPolynomial.map (algebraMap k (GK k)) p)
  have he : (permK a b).toRingHom.comp (algebraMap k (GK k)) = algebraMap k (GK k) :=
    RingHom.ext fun c => perm_const a b c
  rw [MvPolynomial.map_map, he]

private def before (k : Type*) [Field k] (n j : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (X '' {i : Fin n | i.val < j})

private theorem before_succ {j : ℕ} (hj : j < n) : before k n (j + 1) =
    before k n j ⊔ Ideal.span {X (⟨j, hj⟩ : Fin n)} := by
  have hs : {i : Fin n | i.val < j + 1} = insert ⟨j, hj⟩ {i : Fin n | i.val < j} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  simp only [before, hs, Set.image_insert_eq, Ideal.span_insert, sup_comm]

private theorem notMem_before (i : Fin n) : X (R := k) i ∉ before k n i.val := by
  intro h
  have hh := mem_ideal_span_X_image.mp h (Finsupp.single i 1) (by simp [support_X])
  obtain ⟨j, hj, hji⟩ := hh
  have hn : i ≠ j := fun he => (show j.val < i.val from hj).ne (congrArg Fin.val he.symm)
  exact hji (Finsupp.single_eq_of_ne (Ne.symm hn))

private def basisChange (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) (GK k) ≃ₐ[GK k] MvPolynomial (Fin n) (GK k) :=
  rowEquiv (n := n) (k := GK k) (rowMatrix k n 0) (rowMatrix_unit k n 0)

private theorem basisChange_X (i : Fin n) : basisChange k n (X i) = genForm k n i.val := by
  change substRows _ (X i) = _
  rw [show substRows (rowMatrix k n 0) (X i) = linearForm ((rowMatrix k n 0) i) from aeval_X _ _]
  simp only [rowMatrix, genForm, Nat.zero_add]
  rfl

private theorem flag_image {j : ℕ} (hj : j ≤ n) : (partialFlag (glin k n) j).toIdeal =
    (before (GK k) n j).map (basisChange k n).toRingHom := by
  induction j with
  | zero => simp [partialFlag, before]
  | succ j ih =>
    change (partialFlag (glin k n) j).toIdeal ⊔ Ideal.span {genForm k n j} = _
    rw [before_succ hj, Ideal.map_sup, Ideal.map_span, Set.image_singleton, ih (by omega)]
    congr 2
    exact congrArg Set.singleton (basisChange_X (k := k) (⟨j, hj⟩ : Fin n)).symm

private theorem gen_regular (j : ℕ) (hj : j < n) (z : MvPolynomial (Fin n) (GK k))
    (hz : genForm k n j * z ∈ (partialFlag (glin k n) j).toIdeal) :
    z ∈ (partialFlag (glin k n) j).toIdeal := by
  let f := (basisChange k n).toRingEquiv
  have he : (partialFlag (glin k n) j).toIdeal = (before (GK k) n j).comap f.symm :=
    (flag_image hj.le).trans (Ideal.map_comap_of_equiv f)
  let i : Fin n := ⟨j, hj⟩
  have hx : f.symm (genForm k n j) = X i := f.symm_apply_eq.mpr (basisChange_X i).symm
  rw [he] at hz ⊢
  change f.symm (genForm k n j * z) ∈ before (GK k) n j at hz
  rw [map_mul, hx] at hz
  exact ((span_X_image_isPrime {a : Fin n | a.val < j}).mem_or_mem hz).resolve_left
    (notMem_before i)

private theorem flag_top : (partialFlag (glin k n) n).toIdeal = idealOfVars (Fin n) (GK k) := by
  rw [flag_image (Nat.le_refl n), before, Ideal.map_span, ← Set.image_comp]
  refine le_antisymm (Ideal.span_le.mpr ?_) (block_spans 0 ?_)
  · rintro _ ⟨i, -, rfl⟩
    change basisChange k n (X i) ∈ _
    rw [basisChange_X]
    exact mem_vars_of_homogeneous (glin k n i.val) (by decide)
  · intro i
    rw [Nat.zero_add, ← basisChange_X]
    exact Ideal.subset_span ⟨i, i.isLt, rfl⟩

private theorem generic_flag (I : HI k n) (J : HI (GK k) n)
    (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map (algebraMap k (GK k))))
    {d : ℕ} (hd : 0 < d) (E : MacaulayExpansion d (hilbertFunction J d)) : HasSectionBounds J E :=
  ⟨partialFlag (glin k n), genForm k n, rfl, flag_top, fun _ _ => rfl, fun j _ => glin k n j,
    gen_regular, fun j _ => green_all (genSystem k n) (root_good I J hJ) hd E j⟩

/-- Equality persists after the explicit generator degree bound. -/
theorem gotzmann_persistence (I : HomogeneousIdeal (homogeneousSubmodule (Fin n) k))
    (d : ℕ) (hd : 0 < d) (hgen : GeneratedThrough I d)
    (E : MacaulayExpansion d (hilbertFunction I d))
    (heq : hilbertFunction I (d + 1) = E.successor) :
    ∀ t ≥ d, ∀ F : MacaulayExpansion t (hilbertFunction I t),
      hilbertFunction I (t + 1) = F.successor := by
  intro t ht F
  rw [F.successor_eq_macaulayPow]
  clear F
  induction t, ht using Nat.le_induction with
  | base => exact heq.trans E.successor_eq_macaulayPow
  | succ t ht ih =>
    have hg := generatedThrough_mono hgen ht
    cases n with
    | zero =>
      have hz (e : ℕ) : hilbertFunction I (e + 1) = 0 := last_section_zero
        (by simp [idealOfVars, Set.range_eq_empty]) (by omega)
      simp [hz]
    | succ n =>
      obtain ⟨J, hJ, hgenJ, hval⟩ := base_change (K := GK k) hg
      obtain ⟨G⟩ := MacaulayExpansion.nonempty (hd.trans_le ht) (hilbertFunction J t)
      obtain ⟨P, x, h0, hn, hP, hx, hreg, hb⟩ := generic_flag I J hJ (hd.trans_le ht) G
      have hmax : hilbertFunction J (t + 1) = G.successor := by
        simpa only [G.successor_eq_macaulayPow, hval] using ih
      simpa only [hval] using step_from_section_bounds J hgenJ G hmax P x h0 hn hP hx hreg hb

end WantedExt.AlgebraicGeometry.ProjectiveHilbertGrowthWanted

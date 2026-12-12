/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic

/-! # The affine splitting cover of a cubic in characteristic three -/

namespace MetaMathlibExt
open Polynomial IntermediateField Module
variable {F : Type*} [Field F]
private noncomputable abbrev t :=
  (RatFunc.X : RatFunc F)

private noncomputable abbrev v :=
  (t (F := F)) ^ 3 - t

private noncomputable abbrev d :=
  (v (F := F))⁻¹

private noncomputable abbrev u :=
  -(d (F := F)) ^ 2

private noncomputable abbrev E (F : Type*) [Field F] :=
  F⟮u (F := F)⟯

private noncomputable abbrev pol :=
  (X ^ 3 - X : F[X])

private lemma vv : algebraMap F[X] (RatFunc F) pol = v := by simp [pol, v, t]

private lemma degree : (pol (F := F)).natDegree = 3 := by dsimp [pol]; compute_degree!

private lemma vn : v (F := F) ≠ 0 := by
  rw [← vv]; apply RatFunc.algebraMap_ne_zero; intro e;
  have h := degree (F := F); simp [e] at h

private lemma base : E F = F⟮(v (F := F)) ^ 2⟯ := by
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · change -(v⁻¹) ^ 2 ∈ _; rw [inv_pow]; apply neg_mem; apply inv_mem;
    exact mem_adjoin_simple_self F ((v (F := F)) ^ 2)
  · have H := neg_mem (mem_adjoin_simple_self F (u (F := F))); change -(-(v⁻¹) ^ 2) ∈ _ at H;
    rw [neg_neg, inv_pow] at H; simpa using inv_mem H

private lemma dim : finrank (E F) (RatFunc F) = 6 := by
  rw [base, ← vv, ← map_pow, RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap, natDegree_pow, degree, natDegree_one];
  decide

variable [CharP F 3]
private lemma aroot (ε b : RatFunc F) (a : ε = 1 ∨ ε = -1) (B : b = 0 ∨ b = 1 ∨ b = -1) :
    (ε * t + b) ^ 3 - (ε * t + b) = ε * v := by
  have c : (3 : RatFunc F) = 0 := CharP.cast_eq_zero _ 3
  rcases a with rfl | rfl <;> rcases B with rfl | rfl | rfl <;> dsimp only [v] <;>
    first
    | linear_combination (t ^ 2 + t) * c
    | linear_combination (-t ^ 2 + t) * c
    | linear_combination (t ^ 2 - t) * c
    | linear_combination (-t ^ 2 - t) * c
    | ring

private lemma actions :
    ∀ y : RatFunc F,
      (∃ σ : RatFunc F ≃ₐ[E F] RatFunc F, σ t = y) ↔
        ∃ ε b : RatFunc F, (ε = 1 ∨ ε = -1) ∧ (b = 0 ∨ b = 1 ∨ b = -1) ∧ y = ε * t + b := by
  let affFinite : FiniteDimensional (E F) (RatFunc F) :=
    Module.finite_of_finrank_pos (dim (F := F) ▸ (by decide : 0 < 6))
  let P :=
    (adjoin.powerBasis (IsIntegral.of_finite (E F) (t (F := F)))).map
      (RatFunc.IntermediateField.adjoinXEquiv (E F))
  have g : P.gen = t := rfl
  let m : E F := ⟨v ^ 2, base (F := F) ▸ mem_adjoin_simple_self F (v ^ 2)⟩
  let q : (E F)[X] := (X ^ 3 - X) ^ 2 - C m
  have D : q.natDegree = 6 := by dsimp only [q]; compute_degree!
  have mon : q.Monic := by dsimp only [q]; monicity!
  have eval (x : RatFunc F) : aeval x q = (x ^ 3 - x) ^ 2 - v ^ 2 := by simp [q, m]
  have mp : minpoly (E F) P.gen = q := by
    symm;
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ..)) mon
    · apply minpoly.dvd; rw [eval, g]; exact sub_self _
    · rw [P.natDegree_minpoly, ← P.finrank, D, dim]
  intro y; constructor
  · rintro ⟨σ, rfl⟩; have H := congrArg σ (show (t ^ 3 - t) ^ 2 = (m : RatFunc F) from rfl)
    change _ = σ (algebraMap (E F) _ m) at H; rw [σ.commutes] at H;
    simp only [map_pow, map_sub] at H
    have split (a b : RatFunc F) (A : a ^ 3 - a = b ^ 3 - b) :
      a = b ∨ a = b + 1 ∨ a = b - 1 := by
      have c : (3 : RatFunc F) = 0 := CharP.cast_eq_zero _ 3
      have h : (a - b) * ((a - b) - 1) * ((a - b) + 1) = 0 := by
        linear_combination A - a * b * (a - b) * c
      rcases mul_eq_zero.mp h with h | h;
      · rcases mul_eq_zero.mp h with h | h <;>
          first
          | exact Or.inl (sub_eq_zero.mp h)
          | exact Or.inr (Or.inl (by linear_combination h))
      exact Or.inr (Or.inr (by linear_combination h))
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ H with h | h
    · obtain j | j | j := split _ t h;
      exacts [⟨1, 0, by tauto, by tauto, by simpa using j⟩,
        ⟨1, 1, by tauto, by tauto, by simpa using j⟩,
        ⟨1, -1, by tauto, by tauto, by simpa [sub_eq_add_neg] using j⟩]
    · have A : (σ t) ^ 3 - σ t = (-t) ^ 3 - (-t) := by
        change _ = -(t ^ 3 - t) at h;
        linear_combination h
      obtain j | j | j := split _ (-t) A;
      exacts [⟨-1, 0, by tauto, by tauto, by simpa using j⟩,
        ⟨-1, 1, by tauto, by tauto, by simpa using j⟩,
        ⟨-1, -1, by tauto, by tauto, by simpa [sub_eq_add_neg] using j⟩]
  · rintro ⟨ε, b, A, B, rfl⟩;
    have E : aeval (ε * t + b) (minpoly (E F) P.gen) = 0 := by
      rw [mp, eval, aroot _ _ A B];
      rcases A with rfl | rfl <;> ring
    let h := P.lift (ε * t + b) E;
    exact
      ⟨AlgEquiv.ofBijective h h.bijective, by change h t = _; rw [← g]; exact P.lift_gen ..⟩

omit [CharP F 3] in
private lemma degshift (b : RatFunc F) (B : b = 0 ∨ b = 1 ∨ b = -1) :
    (t + b).intDegree = 1 ∧ t + b ≠ 0 := by
  obtain ⟨c, C⟩ : ∃ c : F, b = RatFunc.C c := by
    rcases B with rfl | rfl | rfl;
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩]
  have H : t + b = algebraMap F[X] _ (X + Polynomial.C c) := by
    rw [C, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [H]; have D := natDegree_X_add_C c;
  refine ⟨by rw [RatFunc.intDegree_polynomial, D]; rfl, RatFunc.algebraMap_ne_zero ?_⟩;
  intro Z; simp [Z] at D

open Classical in
private lemma poles :
    u.denom = (pol (F := F)) ^ 2 ∧
      ∀ a : F,
        rootMultiplicity a (u (F := F)).denom = if a = 0 ∨ a = 1 ∨ a = -1 then 2 else 0 := by
  have zero : (pol (F := F)) ≠ 0 := by intro Z; have h := degree (F := F); simp [Z] at h
  have eq :
    u (F := F) =
      (algebraMap F[X] (RatFunc F)) (-1) / (algebraMap F[X] (RatFunc F)) (pol ^ 2) :=
    by
    rw [map_neg, map_one, map_pow, vv]; dsimp only [u, d]; rw [inv_pow, div_eq_mul_inv];
    ring
  have M : (pol (F := F)).Monic := by dsimp [pol]; monicity!
  have den : (u (F := F)).denom = pol ^ 2 := by
    rw [eq, RatFunc.denom_div _ (pow_ne_zero 2 zero)]
    have G : gcd (-1 : F[X]) (pol ^ 2) = 1 := by rw [gcd_comm, gcd_neg, gcd_one_right]
    rw [G]; simp [(M.pow 2).leadingCoeff]
  refine ⟨den, ?_⟩; intro a; rw [den, pow_two, rootMultiplicity_mul (mul_ne_zero zero zero)]
  have zk : (2 : F) ≠ 0 := by
    intro h; have c : (3 : F) = 0 := CharP.cast_eq_zero _ 3;
    exact one_ne_zero (by linear_combination c - h : (1 : F) = 0)
  have lin (b : F) : (X - C b) ≠ 0 := X_sub_C_ne_zero _
  have E : pol (F := F) = (X - C 0) * (X - C 1) * (X - C (-1)) := by simp [pol]; ring
  have ne : (1 : F) ≠ -1 := by intro h; apply zk; linear_combination h
  rw [E, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (lin _) (lin _)) (lin _)),
    rootMultiplicity_mul (mul_ne_zero (lin _) (lin _))];
  simp only [rootMultiplicity_X_sub_C]; split_ifs <;> simp_all

open Classical in
private lemma displacement (σ : RatFunc F ≃ₐ[E F] RatFunc F) (ε b : RatFunc F)
    (A : ε = 1 ∨ ε = -1) (B : b = 0 ∨ b = 1 ∨ b = -1) (H : σ t = ε * t + b)
    (N : ε ≠ 1 ∨ b ≠ 0) : (σ (t⁻¹) - t⁻¹).intDegree = if ε = 1 then -2 else -1 := by
  have T : t (F := F) ≠ 0 := RatFunc.X_ne_zero
  have z := (map_ne_zero σ).mpr T
  have frac : σ (t⁻¹) - t⁻¹ = (t - σ t) / (σ t * t) := by rw [map_inv₀]; field_simp
  have D : (σ t).intDegree = 1 := by
    rw [H]; rcases A with rfl | rfl
    · rw [one_mul]; exact (degshift _ B).1
    · rw [show (-1 : RatFunc F) * t + b = -(t + -b) by ring, RatFunc.intDegree_neg];
      apply (degshift _ ?_).1
      rcases B with rfl | rfl | rfl <;> simp
  rw [frac]; rcases A with rfl | rfl
  · have bn : b ≠ 0 := N.resolve_left (not_not.mpr rfl);
    have eq : t - σ t = -b := by rw [H]; ring
    rw [RatFunc.intDegree_div (eq ▸ neg_ne_zero.mpr bn) (mul_ne_zero z T), eq,
      RatFunc.intDegree_neg, RatFunc.intDegree_mul z T, D, RatFunc.intDegree_X];
    simp only [↓reduceIte]
    rcases B with rfl | rfl | rfl <;> simp_all [RatFunc.intDegree_neg]
  · have one : (-1 : RatFunc F) ≠ 1 := by
      intro e;
      have c : (3 : RatFunc F) = 0 := CharP.cast_eq_zero _ 3;
      exact one_ne_zero (by linear_combination c + e : (1 : RatFunc F) = 0)
    have eq : t - σ t = -(t + b) := by
      rw [H];
      have c : (3 : RatFunc F) = 0 := CharP.cast_eq_zero _ 3; linear_combination t * c
    rw [RatFunc.intDegree_div (eq ▸ neg_ne_zero.mpr (degshift _ B).2) (mul_ne_zero z T), eq,
      RatFunc.intDegree_neg, (degshift _ B).1, RatFunc.intDegree_mul z T, D,
      RatFunc.intDegree_X];
    simp only [one, ↓reduceIte]; decide

open Classical in
/-- **The affine splitting cover of the generic cubic in characteristic three.**
Let $F$ be a field of characteristic three and $t$ transcendental over $F$; put $δ=1/(t³-t)$ and
$u=-δ²$. The roots of $X³+uX+u$ are $δt$ and $δ(t±1)$. The splitting field is $F(t)$ of degree six
over the parameter field of $u$. The six substitutions $t↦±t+b$, $b=0,±1$, give all automorphisms.
The translations fix exactly the parameter field of $δ$. The poles of $u$ are double at the three
finite points; its zero at infinity has order six. At infinity a nonidentity translation moves the
uniformizer $1/t$ by order two, a reflection by order one.

Source: K. Conrad, [*Galois groups of cubics and quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
Example 2.6, p. 3. The explicit splitting cover, fixed field and local orders are derived here. -/
public theorem the_affine_splitting_cover_of_the_generic_cubic_in_characteristic_three
    (F : Type*) [Field F] [CharP F 3] :
    let t := (RatFunc.X : RatFunc F);
    let δ := (t ^ 3 - t)⁻¹;
    let u := -δ ^ 2;
    let K := F⟮u⟯
    let U : K := ⟨u, mem_adjoin_simple_self F u⟩;
    let f : K[X] := X ^ 3 + C U * X + C U
    finrank K (RatFunc F) = 6 ∧
      Polynomial.IsSplittingField K (RatFunc F) f ∧
        f.rootSet (RatFunc F) = {δ * t, δ * (t + 1), δ * (t - 1)} ∧
          (∀ y : RatFunc F,
              (∃ σ : RatFunc F ≃ₐ[K] RatFunc F, σ t = y) ↔
                ∃ a b : RatFunc F,
                  (a = 1 ∨ a = -1) ∧ (b = 0 ∨ b = 1 ∨ b = -1) ∧ y = a * t + b) ∧
            (∀ z : RatFunc F,
                z ∈ F⟮δ⟯ ↔
                  ∀ σ : RatFunc F ≃ₐ[K] RatFunc F,
                    (σ t = t ∨ σ t = t + 1 ∨ σ t = t - 1) → σ z = z) ∧
              u.intDegree = -6 ∧
                (∀ a : F,
                    rootMultiplicity a u.denom = if a = 0 ∨ a = 1 ∨ a = -1 then 2 else 0) ∧
                  ∀ (σ : RatFunc F ≃ₐ[K] RatFunc F) (a b : RatFunc F),
                    (a = 1 ∨ a = -1) →
                      (b = 0 ∨ b = 1 ∨ b = -1) →
                        σ t = a * t + b →
                          (a ≠ 1 ∨ b ≠ 0) →
                            (σ (t⁻¹) - t⁻¹).intDegree = if a = 1 then -2 else -1 := by
  intro x δ U K c f; let L := RatFunc F
  let finiteAffine : FiniteDimensional K L :=
    Module.finite_of_finrank_pos (dim (F := F) ▸ (by decide : 0 < 6))
  have D : δ * (x ^ 3 - x) = 1 := inv_mul_cancel₀ vn
  have ev (z : L) : aeval z f = z ^ 3 - δ ^ 2 * z - δ ^ 2 := by
    rw [show f = X ^ 3 + C c * X + C c from rfl];
    simp only [map_add, map_pow, map_mul, aeval_X, aeval_C];
    change z ^ 3 + -δ ^ 2 * z + -δ ^ 2 = _; ring
  have c3 : (3 : L) = 0 := CharP.cast_eq_zero _ 3
  have fact (z : L) :
    z ^ 3 - δ ^ 2 * z - δ ^ 2 = (z - δ * x) * (z - δ * (x + 1)) * (z - δ * (x - 1)) := by
    linear_combination δ ^ 2 * D + (z ^ 2 * δ * x - z * δ ^ 2 * x ^ 2) * c3
  have mon : f.Monic := by dsimp only [f]; monicity!
  have roots : f.rootSet L = {δ * x, δ * (x + 1), δ * (x - 1)} := by
    ext z;
    rw [mem_rootSet_of_ne mon.ne_zero, ev, fact]; simp [mul_eq_zero, sub_eq_zero, or_assoc]
  have spl : IsSplittingField K L f := by
    constructor
    · have poly :
        f.map (algebraMap K L) =
          (X - C (δ * x)) * (X - C (δ * (x + 1))) * (X - C (δ * (x - 1))) := by
        dsimp only [f];
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X]
        have H := congrArg (C : L →+* L[X]) D;
        simp only [map_mul, map_sub, map_pow, map_one] at H
        change X ^ 3 + C (-δ ^ 2) * X + C (-δ ^ 2) = _
        simp only [map_neg, map_pow, map_mul, map_add, map_sub, map_one]
        have C3 : (3 : L[X]) = 0 := CharP.cast_eq_zero _ 3
        linear_combination
          (C δ) ^ 2 * H + (X ^ 2 * C δ * C x - X * (C δ) ^ 2 * (C x) ^ 2) * C3
      rw [poly]; exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
    · rw [←
        adjoin_toSubalgebra_of_isAlgebraic
          (fun z _ ↦ (IsIntegral.of_finite K z).isAlgebraic)];
      change (adjoin K (f.rootSet L)).toSubalgebra = ⊤
      suffices G : adjoin K (f.rootSet L) = ⊤ by rw [G]; rfl
      let H := adjoin K (f.rootSet L);
      have mem (z : L) (hz : z ∈ f.rootSet L) : z ∈ H := subset_adjoin K _ hz
      have m :=
        mem _ (roots ▸ (by simp : δ * x ∈ ({δ * x, δ * (x + 1), δ * (x - 1)} : Set L)))
      have n :=
        mem _ (roots ▸ (by simp : δ * (x + 1) ∈ ({δ * x, δ * (x + 1), δ * (x - 1)} : Set L)))
      have dl : δ ∈ H := (show δ * (x + 1) - δ * x = δ by ring) ▸ sub_mem n m
      have tH := div_mem m dl;
      rw [mul_comm δ x,
        mul_div_cancel_right₀ _ (show δ ≠ 0 from inv_ne_zero (vn (F := F)))] at tH
      exact top_unique (RatFunc.IntermediateField.adjoin_X K ▸ adjoin_simple_le_iff.mpr tH)
  have sep : f.Separable := by
    rw [separable_def]
    have c3K : (3 : K) = 0 := CharP.cast_eq_zero _ 3
    have der : derivative f = C c := by
      suffices C (2:K) + 1 = 0 by simpa [f] using this
      rw [show (1 : K[X]) = C 1 by simp, ← C_add, show (2 : K) + 1 = 3 by norm_num, c3K,
        map_zero]
    have nz : c ≠ 0 := by
      intro h; have e := congrArg Subtype.val h; change -δ ^ 2 = 0 at e;
      exact (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero (vn (F := F))))) e
    rw [der]; use 0, C c⁻¹; simp [← C_mul, nz]
  let affSplitting : IsSplittingField K L f := spl
  let affGalois : IsGalois K L := IsGalois.of_separable_splitting_field sep
  let J := K⟮δ⟯
  have fix (σ : L ≃ₐ[K] L) : σ ∈ J.fixingSubgroup ↔ σ δ = δ := by
    constructor
    · intro h;
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp h _ (mem_adjoin_simple_self K δ)
    · intro h; rw [IntermediateField.mem_fixingSubgroup_iff]; intro z hz
      have alg : J.toSubalgebra = Algebra.adjoin K { δ } :=
        adjoin_toSubalgebra_of_isAlgebraic (fun z _ ↦ (IsIntegral.of_finite K z).isAlgebraic)
      have inc : J.toSubalgebra ≤ σ.toAlgHom.equalizer (AlgHom.id K L) := by
        rw [alg];
        exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)
      exact inc hz
  have jf : J.restrictScalars F = F⟮δ⟯ := by
    change (F⟮U⟯⟮δ⟯).restrictScalars F = F⟮δ⟯; rw [adjoin_simple_adjoin_simple]
    apply
      le_antisymm (adjoin_le_iff.mpr ?_)
        (adjoin_simple_le_iff.mpr (subset_adjoin F _ (by simp)))
    rintro z (rfl | h)
    · exact neg_mem (pow_mem (mem_adjoin_simple_self F δ) 2)
    · obtain rfl := Set.mem_singleton_iff.mp h; exact mem_adjoin_simple_self F _
  have tr (σ : L ≃ₐ[K] L) : σ δ = δ ↔ σ x = x ∨ σ x = x + 1 ∨ σ x = x - 1 := by
    have mapV : σ δ = ((σ x) ^ 3 - σ x)⁻¹ := by
      dsimp only [δ];
      rw [map_inv₀, map_sub, map_pow]
    rw [mapV, show δ = (x ^ 3 - x)⁻¹ from rfl, inv_inj];
    have c3 : (3 : L) = 0 := CharP.cast_eq_zero _ 3
    constructor
    · intro h;
      have T : (σ x - x) * (σ x - x - 1) * (σ x - x + 1) = 0 := by
        linear_combination h - σ x * x * (σ x - x) * c3
      rcases mul_eq_zero.mp T with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (Or.inl (by linear_combination h))
      · exact Or.inr (Or.inr (by linear_combination h))
    · rintro (h | h | h) <;> rw [h] <;>
        first
        | linear_combination (x ^ 2 + x) * c3
        | linear_combination (-x ^ 2 + x) * c3
  refine ⟨dim, spl, roots, actions, ?_, ?_, (poles (F := F)).2, displacement⟩
  · intro z; rw [← jf]; change z ∈ J ↔ _;
    conv_lhs => rw [← IsGalois.fixedField_fixingSubgroup J]
    simp only [mem_fixedField_iff, fix, tr]
  · change (-(v⁻¹) ^ 2 : RatFunc F).intDegree = -6;
    rw [RatFunc.intDegree_neg, pow_two,
      RatFunc.intDegree_mul (inv_ne_zero vn) (inv_ne_zero vn), RatFunc.intDegree_inv, ← vv,
      RatFunc.intDegree_polynomial, degree];
    decide

end MetaMathlibExt

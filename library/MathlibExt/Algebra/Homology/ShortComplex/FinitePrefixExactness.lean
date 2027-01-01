/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Finite exactness step for an augmented prefix

The native long exact sequence of an added row and the exact row
resolution determine the next augmentation cokernel. This file
proves the finite categorical step: a lifted preceding kernel gives
a retraction, the last-row projection onto the new cokernel is epic,
and the next connecting map is monic on that cokernel.

These are finite exactness statements. No total-model Iso, inverse
limit, boundedness or spectral convergence is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A section of the kernel-edge retraction makes the last-row cokernel map epic. -/
theorem epi_comp_cokernel_of_exact_retraction
    {A B U : C} (a : A ⟶ B) (r : B ⟶ A) (j : U ⟶ B)
    (hj : j ≫ r = 0) (he : (ShortComplex.mk j r hj).Exact) (ha : a ≫ r = 𝟙 A) :
    Epi (j ≫ cokernel.π a) := by
  letI : IsSplitEpi r := { exists_splitEpi := ⟨⟨a, ha⟩⟩ }
  apply (Preadditive.epi_iff_cancel_zero _).2
  intro Z z hz
  have hjz : j ≫ (cokernel.π a ≫ z) = 0 := by
    simpa only [Category.assoc] using hz
  let t := he.desc (cokernel.π a ≫ z) hjz
  have ht : r ≫ t = cokernel.π a ≫ z := he.g_desc _ _
  have hzero : t = 0 := by
    calc
      t = (a ≫ r) ≫ t := by rw [ha, Category.id_comp]
      _ = a ≫ (cokernel.π a ≫ z) := by rw [Category.assoc, ht]
      _ = 0 := by rw [← Category.assoc, cokernel.condition, zero_comp]
  apply (cancel_epi (cokernel.π a)).1
  simpa only [hzero, comp_zero] using ht.symm

/-- An epic factor killing the exact first map leaves a monic second factor. -/
theorem mono_of_epi_factor_of_exact
    {W U V Z : C} (s : W ⟶ U) (q : U ⟶ V) [Epi q] (k : V ⟶ Z)
    (hsq : s ≫ q = 0)
    (he : (ShortComplex.mk s (q ≫ k)
      (by rw [← Category.assoc, hsq, zero_comp])).Exact) : Mono k := by
  apply (Preadditive.mono_iff_cancel_zero _).2
  intro X z hz
  obtain ⟨X₁, p₁, _, x, hx⟩ := surjective_up_to_refinements_of_epi q z
  have hxk : x ≫ (q ≫ k) = 0 := by
    rw [← Category.assoc, ← hx, Category.assoc, hz, comp_zero]
  obtain ⟨X₂, p₂, _, y, hy⟩ := he.exact_up_to_refinements x hxk
  apply (cancel_epi p₁).1
  apply (cancel_epi p₂).1
  simp only [comp_zero]
  calc
    p₂ ≫ (p₁ ≫ z) = (p₂ ≫ x) ≫ q := by rw [hx, ← Category.assoc]
    _ = (y ≫ s) ≫ q := by rw [hy]
    _ = 0 := by rw [Category.assoc, hsq, comp_zero]

/-- Exactness may be transferred between first maps through an actual epic factor. -/
theorem exact_of_epi_first_factor
    {P Q V U Z : C} (p : P ⟶ V) (q : Q ⟶ V) [Epi q]
    (k : V ⟶ U) (d : U ⟶ Z) (hkd : k ≫ d = 0)
    (he : (ShortComplex.mk (p ≫ k) d
      (by rw [Category.assoc, hkd, comp_zero])).Exact) :
    (ShortComplex.mk (q ≫ k) d (by rw [Category.assoc, hkd, comp_zero])).Exact := by
  rw [exact_iff_exact_up_to_refinements]
  intro X x hx
  obtain ⟨X₁, p₁, _, y, hy⟩ := he.exact_up_to_refinements x hx
  obtain ⟨X₂, p₂, _, z, hz⟩ := surjective_up_to_refinements_of_epi q (y ≫ p)
  refine ⟨X₂, p₂ ≫ p₁, inferInstance, z, ?_⟩
  calc
    (p₂ ≫ p₁) ≫ x = p₂ ≫ (y ≫ p ≫ k) := by rw [Category.assoc, hy]
    _ = (p₂ ≫ (y ≫ p)) ≫ k := by simp only [Category.assoc]
    _ = (z ≫ q) ≫ k := by rw [hz]
    _ = z ≫ (q ≫ k) := Category.assoc _ _ _

/-- The native added-row exact sequence propagates augmented-prefix exactness. -/
theorem finitePrefix_exactness_step
    {A B P U W D E : C}
    (a : A ⟶ P) [Mono a] (d : P ⟶ D) (had : a ≫ d = 0)
    (hold : (ShortComplex.mk a d had).Exact)
    (p : B ⟶ P) (hpd : p ≫ d = 0)
    (a' : A ⟶ B) (ha' : a' ≫ p = a)
    (j : U ⟶ B) (hjp : j ≫ p = 0) (hrow : (ShortComplex.mk j p hjp).Exact)
    (s : W ⟶ U) (hsj : s ≫ j = 0)
    (d' : B ⟶ E) (ha'd' : a' ≫ d' = 0)
    (hres : (ShortComplex.mk s (j ≫ d')
      (by rw [← Category.assoc, hsj, zero_comp])).Exact) :
    Epi (j ≫ cokernel.π a') ∧ (ShortComplex.mk a' d' ha'd').Exact := by
  let r : B ⟶ A := hold.lift p hpd
  have hr : r ≫ a = p := hold.lift_f _ _
  have har : a' ≫ r = 𝟙 A := by
    apply (cancel_mono a).1
    rw [Category.assoc, hr, ha', Category.id_comp]
  have hjr : j ≫ r = 0 := by
    apply (cancel_mono a).1
    rw [Category.assoc, hr, hjp, zero_comp]
  have he : (ShortComplex.mk j r hjr).Exact := by
    rw [exact_iff_exact_up_to_refinements]
    intro X x hx
    have hxp : x ≫ p = 0 := by
      rw [← hr, ← Category.assoc, hx, zero_comp]
    exact hrow.exact_up_to_refinements x hxp
  let q : U ⟶ cokernel a' := j ≫ cokernel.π a'
  letI : Epi q := epi_comp_cokernel_of_exact_retraction a' r j hjr he har
  let k : cokernel a' ⟶ E := cokernel.desc a' d' ha'd'
  have hqk : q ≫ k = j ≫ d' := by
    rw [Category.assoc, cokernel.π_desc]
  have hsq : s ≫ q = 0 := by
    rw [← Category.assoc, hsj, zero_comp]
  have hek : (ShortComplex.mk s (q ≫ k)
      (by rw [← Category.assoc, hsq, zero_comp])).Exact := by
    simpa only [hqk] using hres
  letI : Mono k := mono_of_epi_factor_of_exact s q k hsq hek
  refine ⟨inferInstance, ?_⟩
  apply (exact_iff_mono_cokernel_desc (ShortComplex.mk a' d' ha'd')).2
  change Mono k
  infer_instance

/-- Exactness of the augmented edge gives the needed finite cokernel-transition equation. -/
theorem comp_cokernel_eq_zero_of_exact
    {A B D X : C} (a : A ⟶ B) (d : B ⟶ D) (had : a ≫ d = 0)
    (he : (ShortComplex.mk a d had).Exact) (p : X ⟶ B) (hpd : p ≫ d = 0) :
    p ≫ cokernel.π a = 0 := by
  exact he.comp_eq_zero hpd (cokernel.condition a)

/-- Native finite-row sequences and an exact row resolution give every augmented edge
and force the next prefix transition to vanish in its augmentation cokernel. -/
theorem finitePrefix_exactness_of_row_resolution
    (A : ℤ → C) (P I : ℕ → ℤ → C)
    (a : ∀ N n, A n ⟶ P N n)
    (d : ∀ N n, P N n ⟶ I (N + 1) (n + 1))
    (j : ∀ N n, I N n ⟶ P N n)
    (p : ∀ N n, P (N + 1) n ⟶ P N n)
    (b : ∀ N n, I N n ⟶ I (N + 1) (n + 1))
    (hMono : ∀ n, Mono (a 0 n))
    (ha : ∀ N n, a N n ≫ d N n = 0)
    (hbase : ∀ n, (ShortComplex.mk (a 0 n) (d 0 n) (ha 0 n)).Exact)
    (hjbase : ∀ n, IsIso (j 0 n))
    (hcompat : ∀ N n, a (N + 1) n ≫ p N n = a N n)
    (hjp : ∀ N n, j (N + 1) n ≫ p N n = 0)
    (hpd : ∀ N n, p N n ≫ d N n = 0)
    (hdj : ∀ N n, d N n ≫ j (N + 1) (n + 1) = 0)
    (hwindow : ∀ N n, (ShortComplex.mk (j (N + 1) n) (p N n) (hjp N n)).Exact)
    (hreader : ∀ N n, j N n ≫ d N n = b N n)
    (hrowzero : ∀ N n, b N n ≫ b (N + 1) (n + 1) = 0)
    (hrow : ∀ N n, (ShortComplex.mk (b N n) (b (N + 1) (n + 1))
      (hrowzero N n)).Exact)
    (N : ℕ) (n : ℤ) :
    Mono (a N n) ∧ Epi (j N n ≫ cokernel.π (a N n)) ∧
      (ShortComplex.mk (a N n) (d N n) (ha N n)).Exact ∧
      p N n ≫ cokernel.π (a N n) = 0 := by
  induction N generalizing n with
  | zero =>
      letI : Mono (a 0 n) := hMono n
      letI : IsIso (j 0 n) := hjbase n
      exact ⟨inferInstance, inferInstance, hbase n,
        comp_cokernel_eq_zero_of_exact (a 0 n) (d 0 n) (ha 0 n)
          (hbase n) (p 0 n) (hpd 0 n)⟩
  | succ N ih =>
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, sub_add_cancel n 1⟩
      letI : Mono (a N (m + 1)) := (ih (m + 1)).1
      letI : Mono (a (N + 1) (m + 1)) := by
        apply (Preadditive.mono_iff_cancel_zero _).2
        intro X x hx
        have hxa : x ≫ a N (m + 1) = 0 := by
          rw [← hcompat N (m + 1), ← Category.assoc, hx, zero_comp]
        exact (Preadditive.mono_iff_cancel_zero _).1 inferInstance X x hxa
      let q : I N m ⟶ cokernel (a N m) :=
        j N m ≫ cokernel.π (a N m)
      letI : Epi q := (ih m).2.1
      let k : cokernel (a N m) ⟶ I (N + 1) (m + 1) :=
        cokernel.desc (a N m) (d N m) (ha N m)
      have hπ : cokernel.π (a N m) ≫ k = d N m :=
        cokernel.π_desc _ _ _
      have hqk : q ≫ k = b N m := by
        rw [Category.assoc, hπ, hreader]
      have hkb : k ≫ b (N + 1) (m + 1) = 0 := by
        apply (cancel_epi q).1
        rw [← Category.assoc, hqk, hrowzero, comp_zero]
      have he : (ShortComplex.mk (q ≫ k) (b (N + 1) (m + 1))
          (by rw [Category.assoc, hkb, comp_zero])).Exact := by
        simpa only [hqk] using hrow N m
      have he' := exact_of_epi_first_factor q (cokernel.π (a N m))
        k (b (N + 1) (m + 1)) hkb he
      have hres : (ShortComplex.mk (d N m)
          (j (N + 1) (m + 1) ≫ d (N + 1) (m + 1))
          (by rw [← Category.assoc, hdj, zero_comp])).Exact := by
        simpa only [hπ, hreader] using he'
      have hnext := finitePrefix_exactness_step
        (a N (m + 1)) (d N (m + 1)) (ha N (m + 1)) (ih (m + 1)).2.2.1
        (p N (m + 1)) (hpd N (m + 1)) (a (N + 1) (m + 1)) (hcompat N (m + 1))
        (j (N + 1) (m + 1)) (hjp N (m + 1)) (hwindow N (m + 1))
        (d N m) (hdj N m) (d (N + 1) (m + 1)) (ha (N + 1) (m + 1)) hres
      exact ⟨inferInstance, hnext.1, hnext.2,
        comp_cokernel_eq_zero_of_exact (a (N + 1) (m + 1)) (d (N + 1) (m + 1))
          (ha (N + 1) (m + 1)) hnext.2 (p (N + 1) (m + 1)) (hpd (N + 1) (m + 1))⟩

end CategoryTheory.ShortComplex

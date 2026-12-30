/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.VarietyIdentitiesSharedDefs

import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Finite tables for identities in a fixed number of variables

The polynomial functions of a given arity on a finite ring form a finite ring. Relations
for its two binary operation tables, together with relations for the generators, suffice
for testing identities in that arity. The arity is fixed before the relations are chosen.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

open MathlibExt.Algebra.VarietyIdentitiesShared

private abbrev Word (ι : Type) := MonoidAlgebra ℤ (FreeSemigroup ι)

private noncomputable def gen {ι : Type} (i : ι) : Word ι :=
  MonoidAlgebra.ofMagma ℤ _ (FreeSemigroup.of i)

private noncomputable abbrev eval {ι R : Type} [NonUnitalRing R] (x : ι → R) :=
  MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x)

private theorem eval_gen {ι R : Type} [NonUnitalRing R] (x : ι → R) (i : ι) :
    eval x (gen i) = x i :=
  DFunLike.congr_fun ((MonoidAlgebra.liftMagma ℤ).symm_apply_apply (FreeSemigroup.lift x))
    (FreeSemigroup.of i)

private theorem ext_gen {ι R : Type} [NonUnitalRing R] {f g : Word ι →ₙₐ[ℤ] R}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g :=
  MonoidAlgebra.nonUnitalAlgHom_ext' ℤ <| FreeSemigroup.hom_ext <| funext h

private noncomputable def equations {ι Q : Type} [NonUnitalRing Q]
    (q : Word ι →ₙₐ[ℤ] Q) (s : Q → Word ι) : ι ⊕ ((Q × Q) ⊕ (Q × Q)) → Word ι
  | .inl i => gen i - s (q (gen i))
  | .inr (.inl (u, v)) => s u + s v - s (u + v)
  | .inr (.inr (u, v)) => s u * s v - s (u * v)

private theorem equations_sound {ι Q : Type} [NonUnitalRing Q]
    (q : Word ι →ₙₐ[ℤ] Q) (s : Q → Word ι) (hs : Function.RightInverse s q)
    (i : ι ⊕ ((Q × Q) ⊕ (Q × Q))) : q (equations q s i) = 0 := by
  rcases i with i | (⟨u, v⟩ | ⟨u, v⟩) <;> simp [equations, hs _]

private theorem equations_complete {ι Q C : Type} [NonUnitalRing Q] [NonUnitalRing C]
    (q : Word ι →ₙₐ[ℤ] Q) (s : Q → Word ι) (v : Word ι →ₙₐ[ℤ] C)
    (ok : ∀ i, v (equations q s i) = 0) (w : Word ι) (hw : q w = 0) : v w = 0 := by
  let h (u : Q) := v (s u)
  have hadd (x y : Q) : h (x + y) = h x + h y := by
    symm
    simpa [h, equations, sub_eq_zero] using ok (.inr (.inl (x, y)))
  have hmul (x y : Q) : h (x * y) = h x * h y := by
    symm
    simpa [h, equations, sub_eq_zero] using ok (.inr (.inr (x, y)))
  let a : Q →+ C := AddMonoidHom.mk' h hadd
  let b : Q →ₙₐ[ℤ] C :=
    { a with map_mul' := hmul, map_smul' := fun r x => map_zsmul a r x }
  have hb : v = b.comp q := by
    apply ext_gen
    intro i
    change v (gen i) = v (s (q (gen i)))
    simpa [equations, sub_eq_zero] using ok (.inl i)
  rw [hb, NonUnitalAlgHom.comp_apply, hw, map_zero]

private noncomputable def rename (n : ℕ) : Word (Fin n) →ₙₐ[ℤ] RingWord :=
  eval fun i => gen (i : ℕ)

private theorem eval_rename {n : ℕ} {R : Type} [NonUnitalRing R] (x : ℕ → R)
    (w : Word (Fin n)) : eval x (rename n w) = eval (fun i : Fin n => x i) w := by
  have he : (eval x).comp (rename n) = eval (fun i : Fin n => x i) := by
    apply ext_gen
    intro i
    simp only [NonUnitalAlgHom.comp_apply, rename, eval_gen]
  exact DFunLike.congr_fun he w

private noncomputable def table (ι A : Type) [NonUnitalRing A] :
    Word ι →ₙₐ[ℤ] ((ι → A) → A) := eval fun i a => a i

private theorem table_apply {ι A : Type} [NonUnitalRing A] (w : Word ι) (x : ι → A) :
    table ι A w x = eval x w := by
  let point : ((ι → A) → A) →ₙₐ[ℤ] A :=
    { toFun := (· x), map_add' _ _ := rfl, map_zero' := rfl, map_mul' _ _ := rfl,
      map_smul' _ _ := rfl }
  have he : point.comp (table ι A) = eval x := by
    apply ext_gen
    intro i
    simp only [NonUnitalAlgHom.comp_apply, table, eval_gen]
    rfl
  exact DFunLike.congr_fun he w

/-- **Finite tests for identities of bounded arity.** For a finite associative ring $A$, not
necessarily unital, and each $n \ge 0$, there is a finite set of identities of $A$ such that
any associative ring satisfying them satisfies every identity of $A$ in $n$ variables. The
polynomials have integer coefficients and no constant term. The set of tests may depend on $n$.

Source: [T. Evans, *Some finitely based varieties of rings* (§2, pp. 246–247)][evans1974rings]. -/
public theorem exists_finite_tests_for_arity (A : Type) [NonUnitalRing A] [Finite A] (n : ℕ) :
    ∃ B : Finset RingWord, (∀ w ∈ B, IsRingIdentity A w) ∧
      ∀ (C : Type) [NonUnitalRing C], (∀ w ∈ B, IsRingIdentity C w) →
        ∀ f : MonoidAlgebra ℤ (FreeSemigroup (Fin n)),
          (∀ x : Fin n → A, MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x) f = 0) →
            ∀ y : Fin n → C, MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift y) f = 0 := by
  classical
  let t := table (Fin n) A
  let q := t.rangeRestrict
  have surj : Function.Surjective q := fun u => by
    obtain ⟨w, hw⟩ := (NonUnitalAlgHom.mem_range t).mp u.property
    exact ⟨w, Subtype.ext hw⟩
  let s := Function.surjInv surj
  let family := fun i => rename n (equations q s i)
  have hfin := Set.finite_range family
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro w hw x
    obtain ⟨i, rfl⟩ := hfin.mem_toFinset.mp hw
    have hz := congrArg Subtype.val (equations_sound q s (Function.rightInverse_surjInv surj) i)
    change t (equations q s i) = 0 at hz
    exact (eval_rename x _).trans ((table_apply _ _).symm.trans (congrFun hz (fun j => x j)))
  · intro C instC hC f hf y
    let x (i : ℕ) : C := if hi : i < n then y ⟨i, hi⟩ else 0
    have hxy : (fun i : Fin n => x i) = y := by funext i; simp [x]
    apply equations_complete q s (eval y) _ f
    · apply Subtype.ext
      exact funext fun a => (table_apply _ a).trans (hf a)
    · intro i
      have h := hC (family i) (hfin.mem_toFinset.mpr ⟨i, rfl⟩) x
      rw [← hxy]
      exact (eval_rename x _).symm.trans h

private theorem eval_substitute {ι κ R : Type} [NonUnitalRing R] (x : κ → R)
    (s : ι → Word κ) (f : Word ι) : eval x (eval s f) = eval (fun i => eval x (s i)) f := by
  have he : (eval x).comp (eval s) = eval (fun i => eval x (s i)) := by
    apply ext_gen
    intro i
    simp only [NonUnitalAlgHom.comp_apply, eval_gen]
  exact DFunLike.congr_fun he f

/-- **Finite tests on rings with boundedly many generators.** For a finite associative ring $A$
without a required identity element, and each natural number $n$, there is a finite set of
identities of $A$ with the following property. An associative ring $C$ satisfying these identities
and generated by $n$ elements as a non-unital ring is finite and satisfies every identity of $A$.
Generation means that every element of $C$ is the value of an integer polynomial without constant
term in the chosen generators.

Source: [T. Evans, *Some finitely based varieties of rings* (§2, pp. 246–247)][evans1974rings]. -/
public theorem exists_finite_tests_for_generated_rings (A : Type) [NonUnitalRing A] [Finite A]
    (n : ℕ) : ∃ B : Finset RingWord, (∀ f ∈ B, IsRingIdentity A f) ∧
      ∀ (C : Type) [NonUnitalRing C], (∀ f ∈ B, IsRingIdentity C f) →
        ∀ y : Fin n → C, Function.Surjective (MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift y)) →
          Finite C ∧ ∀ f, IsRingIdentity A f → IsRingIdentity C f := by
  obtain ⟨B, hA, hB⟩ := exists_finite_tests_for_arity A n
  refine ⟨B, hA, ?_⟩
  intro C instC ok y hy
  let s := Function.surjInv hy
  have hs (c : C) : eval y (s c) = c := Function.rightInverse_surjInv hy c
  constructor
  · apply Finite.of_injective (fun c => table (Fin n) A (s c))
    intro u v huv
    have hd (x : Fin n → A) : eval x (s u - s v) = 0 := by
      rw [map_sub, sub_eq_zero, ← table_apply, ← table_apply]
      exact congrFun huv x
    have hz := hB C ok (s u - s v) hd y
    change eval y (s u - s v) = 0 at hz
    simpa only [map_sub, hs, sub_eq_zero] using hz
  · intro f hf z
    let t (i : ℕ) := s (z i)
    have ht (x : Fin n → A) : eval x (eval t f) = 0 := (eval_substitute x t f).trans (hf _)
    have hz := hB C ok (eval t f) ht y
    change eval y (eval t f) = 0 at hz
    rw [eval_substitute] at hz
    simpa only [t, hs] using hz

end MathlibExt.Algebra.FiniteRingFiniteBasis

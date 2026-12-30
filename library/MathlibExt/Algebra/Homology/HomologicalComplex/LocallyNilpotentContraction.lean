/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Contracting a complex by a locally finite geometric sum

On a specified coproduct, an endomorphism that sends each injection into a
finite sum of injections and is nilpotent on each injection has invertible
identity minus that endomorphism. The inverse is defined on each injection
by a finite geometric sum. The two inverse identities use a common cutoff
for the finitely many injections occurring in each component.

When the difference is already null-homotopic as a chain map, its inverse
corrects that homotopy to a contraction. The construction uses the chosen
coproducts directly and applies in any preadditive category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe v u w w'

namespace CategoryTheory.Limits.Cofan

variable {C : Type u} [Category.{v} C] [Preadditive C]

private theorem comp_pow_eq_zero_of_le {X Y : C} (e : End X) (f : Y ⟶ X)
    {m n : ℕ} (hmn : m ≤ n) (hm : f ≫ (e ^ m).asHom = 0) :
    f ≫ (e ^ n).asHom = 0 := by
  have hp : e ^ n = e ^ (n - m) * e ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  rw [hp, End.mul_asHom, ← Category.assoc, hm, zero_comp]

private theorem comp_geomSum_eq_of_le {X Y : C} (e : End X) (f : Y ⟶ X)
    {m n : ℕ} (hmn : m ≤ n) (hm : f ≫ (e ^ m).asHom = 0) :
    f ≫ (∑ r ∈ Finset.range n, e ^ r).asHom =
      f ≫ (∑ r ∈ Finset.range m, e ^ r).asHom := by
  simp only [End.sum_asHom, Preadditive.comp_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono hmn)
  intro r _ hr
  have hmr : m ≤ r := le_of_not_gt (fun h => hr (Finset.mem_range.mpr h))
  exact comp_pow_eq_zero_of_le e f hmr hm

variable {J : Type w} {V : J → C}

/-- A map strictly lowering a natural weight on the injections is nilpotent on
each injection. Each component is allowed a different finite support. -/
theorem inj_comp_pow_eq_zero_of_strictly_lowering (c : Cofan V) (e : End c.pt)
    (weight : J → ℕ)
    (hLower : ∀ j, ∃ (m : ℕ) (idx : Fin m → J) (f : ∀ k : Fin m, V j ⟶ V (idx k)),
      (∀ k, weight (idx k) < weight j) ∧
        c.inj j ≫ e.asHom = ∑ k, f k ≫ c.inj (idx k))
    (j : J) : c.inj j ≫ (e ^ (weight j + 1)).asHom = 0 := by
  suffices h : ∀ (n : ℕ) (i : J), weight i < n → c.inj i ≫ (e ^ n).asHom = 0 by
    exact h _ j (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro i hi
    exact (Nat.not_lt_zero (weight i) hi).elim
  | succ n ih =>
    intro i hi
    obtain ⟨m, idx, f, hl, he⟩ := hLower i
    rw [pow_succ, End.mul_asHom, ← Category.assoc, he, Preadditive.sum_comp]
    apply Finset.sum_eq_zero
    intro k _
    have hk : weight (idx k) < n := (hl k).trans_le (Nat.lt_succ_iff.mp hi)
    rw [Category.assoc, ih (idx k) hk, comp_zero]

/-- Identity minus a finitely supported, summandwise nilpotent endomorphism
of a chosen coproduct is invertible. -/
theorem isIso_id_sub_of_locallyNilpotent {c : Cofan V} (hc : IsColimit c) (e : End c.pt)
    (hFinite : ∀ j, ∃ (m : ℕ) (idx : Fin m → J) (f : ∀ k : Fin m, V j ⟶ V (idx k)),
      c.inj j ≫ e.asHom = ∑ k, f k ≫ c.inj (idx k))
    (hNil : ∀ j, ∃ n : ℕ, c.inj j ≫ (e ^ n).asHom = 0) :
    IsIso (𝟙 c.pt - e.asHom) := by
  let cut (j : J) : ℕ := (hNil j).choose
  have hcut (j : J) : c.inj j ≫ (e ^ cut j).asHom = 0 := (hNil j).choose_spec
  let P (n : ℕ) : End c.pt := ∑ r ∈ Finset.range n, e ^ r
  let s : c.pt ⟶ c.pt := Cofan.IsColimit.desc hc (fun j => c.inj j ≫ (P (cut j)).asHom)
  have hread (j : J) {n : ℕ} (hj : cut j ≤ n) :
      c.inj j ≫ s = c.inj j ≫ (P n).asHom :=
    (Cofan.IsColimit.fac hc (fun i => c.inj i ≫ (P (cut i)).asHom) j).trans
      (comp_geomSum_eq_of_le e (c.inj j) hj (hcut j)).symm
  have hmul (n : ℕ) : P n * (1 - e) = 1 - e ^ n := geom_sum_mul_neg e n
  have hmul' (n : ℕ) : (1 - e) * P n = 1 - e ^ n := mul_neg_geom_sum e n
  refine ⟨⟨s, ?_, ?_⟩⟩
  · apply Cofan.IsColimit.hom_ext hc
    intro j
    rw [← Category.assoc, Category.comp_id]
    obtain ⟨m, idx, f, he⟩ := hFinite j
    let n : ℕ := max (cut j) (Finset.univ.sup fun k : Fin m => cut (idx k))
    have hj : cut j ≤ n := le_max_left _ _
    have hsmall (k : Fin m) : cut (idx k) ≤ n :=
      (Finset.le_sup (f := fun k : Fin m => cut (idx k)) (Finset.mem_univ k)).trans
        (le_max_right _ _)
    have hpost : (c.inj j ≫ e.asHom) ≫ s = (c.inj j ≫ e.asHom) ≫ (P n).asHom := by
      simp only [he, Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Category.assoc, hread (idx k) (hsmall k)]
    calc
      _ = (c.inj j ≫ (𝟙 c.pt - e.asHom)) ≫ (P n).asHom := by
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, hread j hj, hpost]
      _ = c.inj j ≫ (P n * (1 - e)).asHom := by
        rw [Category.assoc, End.mul_asHom, End.sub_asHom, End.one_asHom]
      _ = c.inj j := by
        rw [hmul, End.sub_asHom, End.one_asHom, Preadditive.comp_sub,
          Category.comp_id, comp_pow_eq_zero_of_le e (c.inj j) hj (hcut j), sub_zero]
  · apply Cofan.IsColimit.hom_ext hc
    intro j
    rw [← Category.assoc, Category.comp_id, hread j le_rfl]
    calc
      _ = c.inj j ≫ ((1 - e) * P (cut j)).asHom := by
        rw [Category.assoc, End.mul_asHom, End.sub_asHom, End.one_asHom]
      _ = c.inj j := by
        rw [hmul', End.sub_asHom, End.one_asHom, Preadditive.comp_sub,
          Category.comp_id, hcut j, sub_zero]

end CategoryTheory.Limits.Cofan

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}

/-- Correct a null-homotopy of the identity minus a chain endomorphism whose
components are finitely supported and nilpotent on the chosen injections. -/
def homotopyIdZeroOfLocallyNilpotentDefect (e : K ⟶ K) (h : Homotopy (𝟙 K - e) 0)
    {J : ι → Type w'} {V : ∀ n, J n → C}
    (inc : ∀ (n : ι) (j : J n), V n j ⟶ K.X n)
    (hc : ∀ n, IsColimit (Cofan.mk (K.X n) (inc n)))
    (hFinite : ∀ (n : ι) (j : J n),
      ∃ (m : ℕ) (idx : Fin m → J n) (f : ∀ k : Fin m, V n j ⟶ V n (idx k)),
        inc n j ≫ e.f n = ∑ k, f k ≫ inc n (idx k))
    (hNil : ∀ (n : ι) (j : J n),
      ∃ m : ℕ, inc n j ≫ (End.of (e.f n) ^ m).asHom = 0) :
    Homotopy (𝟙 K) 0 := by
  haveI (n : ι) : IsIso ((𝟙 K - e).f n) := by
    rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f]
    exact Cofan.isIso_id_sub_of_locallyNilpotent (hc n) (End.of (e.f n)) (hFinite n) (hNil n)
  letI : IsIso (𝟙 K - e) := HomologicalComplex.Hom.isIso_of_components _
  have hstart : 𝟙 K = inv (𝟙 K - e) ≫ (𝟙 K - e) := (IsIso.inv_hom_id _).symm
  have hfinish : inv (𝟙 K - e) ≫ (0 : K ⟶ K) = 0 := comp_zero
  exact ((Homotopy.ofEq hstart).trans (h.compLeft (inv (𝟙 K - e)))).trans (Homotopy.ofEq hfinish)

end HomologicalComplex

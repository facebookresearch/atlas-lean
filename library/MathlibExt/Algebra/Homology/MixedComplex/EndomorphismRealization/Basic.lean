/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.Functoriality

/-!
# A mixed complex realizing an endomorphism as a boundary

For an arbitrary endomorphism d of V, use V in every chain degree,
put d in b from degree2 to1 and in B from degree0 to1, and put zero
in every other operator. The mixed identities use the degree positions,
so d itself need not square to zero. Commuting squares of endomorphisms
and changes of basis induce actual maps and isomorphisms of these mixed
complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex.EndomorphismRealization

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The only nonzero chain differential is the selected endomorphism from2 to1. -/
def differential (V : C) (d : V ⟶ V) (n : ℕ) : V ⟶ V :=
  if n = 1 then d else 0

/-- Adjacent chain differentials compose to zero for every endomorphism. -/
lemma differential_sq (V : C) (d : V ⟶ V) (n : ℕ) :
    differential V d (n + 1) ≫ differential V d n = 0 := by
  by_cases hn : n = 1
  · subst n
    simp only [differential, show (1 + 1 : ℕ) ≠ 1 by decide,
      if_false, if_true, zero_comp]
  · simp only [differential, if_neg hn, comp_zero]

/-- The constant-object chain complex with the selected boundary. -/
def underlying (V : C) (d : V ⟶ V) : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => V) (differential V d) (differential_sq V d)

/-- The selected endomorphism is the mixed operator from0 to1. -/
def operator (V : C) (d : V ⟶ V) (n : ℕ) :
    (underlying V d).X n ⟶ (underlying V d).X (n + 1) :=
  if n = 0 then d else 0

/-- The actual mixed complex attached to an arbitrary endomorphism. -/
def mixed (V : C) (d : V ⟶ V) : MixedComplex C where
  underlying := underlying V d
  B := operator V d
  B_sq n := by
    by_cases hn : n = 0
    · subst n
      simp only [operator, if_true, show (0 + 1 : ℕ) ≠ 0 by decide,
        if_false, comp_zero]
    · simp only [operator, if_neg hn, zero_comp]
  B_b_zero := by
    simp only [operator, if_true, underlying, ChainComplex.of_d,
      differential, show (0 : ℕ) ≠ 1 by decide, if_false, comp_zero]
  anticomm n := by
    by_cases hn : n = 0
    · subst n
      simp only [operator, show (0 + 1 : ℕ) ≠ 0 by decide, if_false,
        if_true, underlying, ChainComplex.of_d, differential,
        show (0 : ℕ) ≠ 1 by decide, zero_comp, comp_zero, zero_add]
    · simp only [operator, if_neg hn,
        show n + 1 ≠ 0 from Nat.succ_ne_zero n,
        if_false, zero_comp, comp_zero, zero_add]

/-- Every underlying chain term is the original object. -/
@[simp]
lemma mixed_X (V : C) (d : V ⟶ V) (n : ℕ) : (mixed V d).underlying.X n = V :=
  rfl

/-- The adjacent chain differential has the prescribed single-boundary formula. -/
lemma mixed_d (V : C) (d : V ⟶ V) (n : ℕ) :
    (mixed V d).underlying.d (n + 1) n = if n = 1 then d else 0 := by
  simp only [mixed, underlying, ChainComplex.of_d, differential]

/-- There is no incoming chain boundary in degree zero. -/
@[simp]
lemma mixed_d_one_zero (V : C) (d : V ⟶ V) :
    (mixed V d).underlying.d 1 0 = 0 := by
  simp only [mixed, underlying, ChainComplex.of_d, differential,
    show (0 : ℕ) ≠ 1 by decide, if_false]

/-- The selected chain boundary is exactly the original endomorphism. -/
@[simp]
lemma mixed_d_two_one (V : C) (d : V ⟶ V) :
    (mixed V d).underlying.d 2 1 = d := by
  simp only [mixed, underlying, ChainComplex.of_d, differential, if_true]

/-- The degree-zero mixed operator is exactly the original endomorphism. -/
@[simp]
lemma mixed_B_zero (V : C) (d : V ⟶ V) : (mixed V d).B 0 = d := by
  simp only [mixed, operator, if_true]

/-- All later mixed operators vanish. -/
@[simp]
lemma mixed_B_succ (V : C) (d : V ⟶ V) (n : ℕ) : (mixed V d).B (n + 1) = 0 := by
  simp only [mixed, operator, show n + 1 ≠ 0 from Nat.succ_ne_zero n, if_false]

/-- Commuting endomorphism squares give actual mixed-complex maps. -/
def map {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) : mixed V d ⟶ mixed W e where
  underlying := ChainComplex.ofHom (fun _ => p) (by
    intro n
    change p ≫ (underlying W e).d (n + 1) n =
      (underlying V d).d (n + 1) n ≫ p
    simp only [underlying, ChainComplex.of_d, differential]
    by_cases hn : n = 1
    · simp only [if_pos hn]
      exact hp.symm
    · simp only [if_neg hn, comp_zero, zero_comp])
  comm_B' n := by
    change p ≫ (if n = 0 then e else 0) = (if n = 0 then d else 0) ≫ p
    by_cases hn : n = 0
    · simp only [if_pos hn]
      exact hp.symm
    · simp only [if_neg hn, comp_zero, zero_comp]

/-- Every component of the induced mixed map is the given commuting map. -/
@[simp]
lemma map_f {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ⟶ W) (hp : d ≫ p = p ≫ e) (n : ℕ) :
    (map p hp).underlying.f n = p :=
  rfl

/-- Identity squares induce identity mixed maps. -/
@[simp]
lemma map_id (V : C) (d : V ⟶ V) :
    map (𝟙 V) (by simp only [Category.comp_id, Category.id_comp]) = 𝟙 (mixed V d) := by
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  change 𝟙 V = 𝟙 V
  rfl

/-- Commuting endomorphism squares compose in their original objects. -/
lemma square_comp {U V W : C} {d : U ⟶ U} {e : V ⟶ V} {f : W ⟶ W}
    (p : U ⟶ V) (q : V ⟶ W) (hp : d ≫ p = p ≫ e) (hq : e ≫ q = q ≫ f) :
    d ≫ (p ≫ q) = (p ≫ q) ≫ f := by
  rw [← Category.assoc, hp, Category.assoc, hq, ← Category.assoc]

/-- The actual mixed maps preserve composition of the commuting squares. -/
lemma map_comp {U V W : C} {d : U ⟶ U} {e : V ⟶ V} {f : W ⟶ W}
    (p : U ⟶ V) (q : V ⟶ W) (hp : d ≫ p = p ≫ e) (hq : e ≫ q = q ≫ f) :
    map (p ≫ q) (square_comp p q hp hq) = map p hp ≫ map q hq := by
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  change p ≫ q = p ≫ q
  rfl

/-- The inverse of a commuting isomorphism gives the reverse square. -/
lemma square_inv {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ≅ W) (hp : d ≫ p.hom = p.hom ≫ e) :
    e ≫ p.inv = p.inv ≫ d := by
  apply (cancel_mono p.hom).1
  simp only [Category.assoc, p.inv_hom_id, Category.comp_id]
  rw [hp, ← Category.assoc, p.inv_hom_id, Category.id_comp]

/-- A change of basis compatible with the endomorphisms gives a mixed-complex isomorphism. -/
def iso {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p : V ≅ W) (hp : d ≫ p.hom = p.hom ≫ e) : mixed V d ≅ mixed W e where
  hom := map p.hom hp
  inv := map p.inv (square_inv p hp)
  hom_inv_id := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    change p.hom ≫ p.inv = 𝟙 V
    exact p.hom_inv_id
  inv_hom_id := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    change p.inv ≫ p.hom = 𝟙 W
    exact p.inv_hom_id

/-- Commuting squares are closed under addition. -/
lemma square_add {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p q : V ⟶ W) (hp : d ≫ p = p ≫ e) (hq : d ≫ q = q ≫ e) :
    d ≫ (p + q) = (p + q) ≫ e := by
  rw [Preadditive.comp_add, Preadditive.add_comp, hp, hq]

/-- Addition of commuting maps is retained by the induced mixed maps. -/
lemma map_add {V W : C} {d : V ⟶ V} {e : W ⟶ W}
    (p q : V ⟶ W) (hp : d ≫ p = p ≫ e) (hq : d ≫ q = q ≫ e) :
    map (p + q) (square_add p q hp hq) = map p hp + map q hq := by
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  change p + q = p + q
  rfl

end MixedComplex.EndomorphismRealization

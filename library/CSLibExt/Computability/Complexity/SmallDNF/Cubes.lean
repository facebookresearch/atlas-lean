/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.ResK
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Boolean subcubes and certificates

Use the same ambient coordinates throughout a sequence of restrictions. The values of
`x` at free coordinates of `cube S x` do not matter.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.SmallDNF

open Finset Cslib.Logic.LegacyPL.ResK

variable {n : ℕ}

/-- Words agreeing with `x` outside `S`. -/
def cube (S : Finset (Fin n)) (x : Fin n → Bool) : Finset (Fin n → Bool) :=
  univ.filter fun y => ∀ i, i ∉ S → y i = x i

variable {S U A : Finset (Fin n)} {x y z : Fin n → Bool}

/-- `y` belongs to `cube S x` exactly when `y` agrees with `x` at every coordinate outside `S`. -/
@[simp] lemma mem_cube : y ∈ cube S x ↔ ∀ i, i ∉ S → y i = x i := by
  simp [cube]

/-- The word `x` belongs to `cube S x` for every set of free coordinates `S`. -/
@[simp] lemma self_mem_cube : x ∈ cube S x := mem_cube.mpr fun _ _ => rfl

/-- If `y` belongs to `cube S x`, then `x` belongs to `cube S y`. -/
lemma cube_symm (hy : y ∈ cube S x) : x ∈ cube S y :=
  mem_cube.mpr fun i hi => (mem_cube.mp hy i hi).symm

/-- If `S ⊆ U` and `y ∈ cube U x`, then `cube S y` is contained in `cube U x`. -/
lemma cube_subset (h : S ⊆ U) (hy : y ∈ cube U x) : cube S y ⊆ cube U x := by
  intro z hz
  exact mem_cube.mpr fun i hi =>
    (mem_cube.mp hz i (mt (@h i) hi)).trans (mem_cube.mp hy i hi)

/-- A Boolean cube with free coordinate set `S` contains exactly `2 ^ #S` words. -/
lemma card_cube (S : Finset (Fin n)) (x : Fin n → Bool) : #(cube S x) = 2 ^ #S := by
  let fill (v : S → Bool) (i : Fin n) := if h : i ∈ S then v ⟨i, h⟩ else x i
  have inj : Function.Injective fill := by
    intro u v huv
    funext i
    simpa [fill, i.property] using congrFun huv i.val
  have he : cube S x = univ.image fill := by
    ext y
    constructor
    · intro hy
      refine mem_image.mpr ⟨fun i => y i, mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ S
      · simp [fill, hi]
      · simp [fill, hi, mem_cube.mp hy i hi]
    · intro hy
      obtain ⟨v, _, rfl⟩ := mem_image.mp hy
      exact mem_cube.mpr fun i hi => by simp [fill, hi]
  rw [he, card_image_of_injective _ inj, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

/-- For `A ⊆ S`, a word `y` belongs to `cube S x` exactly when some `z ∈ cube A x`
satisfies `y ∈ cube (S \ A) z`. -/
lemma cube_split (h : A ⊆ S) :
    y ∈ cube S x ↔ ∃ z ∈ cube A x, y ∈ cube (S \ A) z := by
  constructor
  · intro hy
    refine ⟨fun i => if i ∈ A then y i else x i,
      mem_cube.mpr fun i hi => ite_eq_right hi, mem_cube.mpr ?_⟩
    intro i hi
    by_cases ha : i ∈ A
    · exact (ite_eq_left ha).symm
    · rw [ite_eq_right ha]
      exact mem_cube.mp hy i fun hs => hi (mem_sdiff.mpr ⟨hs, ha⟩)
  · rintro ⟨z, hz, hy⟩
    exact cube_subset sdiff_subset (cube_subset h self_mem_cube hz) hy

/-- Each `x ∈ V` with `f x = b` has a set of at most `w` coordinates such that every
word in `V` agreeing with `x` there also has output `b`. -/
def Side (V : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) (w : ℕ) (b : Bool) : Prop :=
  ∀ x ∈ V, f x = b → ∃ T : Finset (Fin n), #T ≤ w ∧
    ∀ y ∈ V, (∀ i ∈ T, y i = x i) → f y = b

/-- Both output values of `f` have certificates of size at most `w` on `V`. -/
def Easy (V : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) (w : ℕ) : Prop :=
  ∀ b, Side V f w b

/-- If both sides of `f` have certificates of size at most `w` on `V`, they have certificates
of size at most `w` on every subset `W ⊆ V`. -/
lemma Easy.mono {V W : Finset (Fin n → Bool)} {f : (Fin n → Bool) → Bool} {w : ℕ}
    (h : Easy V f w) (hW : W ⊆ V) : Easy W f w := by
  intro b x hx he
  obtain ⟨T, ht, cert⟩ := h b x (hW hx) he
  exact ⟨T, ht, fun y hy => cert y (hW hy)⟩

/-- Some DNF with at most `L` terms uses only variable indices below `n` and accepts an
assignment exactly when its first `n` bits form a word in `V` on which `f` is true. -/
def Cover (f : (Fin n → Bool) → Bool) (V : Finset (Fin n → Bool)) (L : ℕ) : Prop :=
  ∃ F : DNF, #F ≤ L ∧ (∀ t ∈ F, ∀ l ∈ t, l.1 < n) ∧
    ∀ a : ℕ → Bool, F.Satisfies a ↔ (fun i : Fin n => a i) ∈ V ∧ f (fun i => a i) = true

/-- A DNF cover of the true points of `f` in `V` with at most `L` terms also meets any
term bound `M ≥ L`. -/
lemma Cover.mono {f : (Fin n → Bool) → Bool} {V : Finset (Fin n → Bool)} {L M : ℕ}
    (h : Cover f V L) (hl : L ≤ M) : Cover f V M := by
  obtain ⟨F, hF, hs⟩ := h
  exact ⟨F, hF.trans hl, hs⟩

/-- If `f` is constant on `cube S x`, its true points in this cube have a DNF cover
with at most one term. -/
lemma cover_constant {f : (Fin n → Bool) → Bool} (h : ∀ y ∈ cube S x, f y = f x) :
    Cover f (cube S x) 1 := by
  let t : Term := Sᶜ.image fun i => (i.val, x i)
  have ht (a : ℕ → Bool) : t.Satisfies a ↔ (fun i : Fin n => a i) ∈ cube S x := by
    simp [Term.Satisfies, t, Cslib.Logic.LegacyPL.CNFLiteral.Satisfies]
  by_cases hf : f x = true
  · refine ⟨{t}, by simp, ?_, ?_⟩
    · intro u hu l hl
      rw [mem_singleton.mp hu] at hl
      obtain ⟨i, _, rfl⟩ := mem_image.mp hl
      exact i.isLt
    · intro a
      simp only [DNF.Satisfies, mem_singleton, exists_eq_left, ht]
      exact ⟨fun ha => ⟨ha, (h _ ha).trans hf⟩, And.left⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro a
    simp only [DNF.Satisfies, notMem_empty, false_and, exists_false, false_iff]
    exact fun ha => hf ((h _ ha.1).symm.trans ha.2)

end Cslib.Complexity.Classes.SmallDNF

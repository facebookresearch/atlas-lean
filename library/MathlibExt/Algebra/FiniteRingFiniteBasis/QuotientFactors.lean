/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.FiniteRingFiniteBasis.IdealGenerators

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Bounding direct factors in a quotient of a critical ring

Choose lifts of the individual coordinate axes. A product meeting two different axes maps to
zero in the quotient. Counting disjoint such pieces bounds the support of a nonzero word when
the kernel is nilpotent. No idempotents need be lifted and the quotient factors need not be simple.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

private abbrev axes {ι : Type} (s : Option ι) : Finset ι := s.toFinset

private def used {α ι : Type} [DecidableEq ι] (L : α → Option ι) (m : FreeSemigroup α) :=
  (m.head :: m.tail).foldr (fun a s => axes (L a) ∪ s) ∅

private def On {ι : Type} {Q : ι → Type} [∀ i, Zero (Q i)] (f : ∀ i, Q i) (j : ι) :=
  ∀ i, i ≠ j → f i = 0

private def closedState {R ι : Type} [NonUnitalRing R] (Q : ι → Type) [∀ i, NonUnitalRing (Q i)]
    (φ : R →ₙ+* (∀ i, Q i)) (v : R) (s : Finset ι) :=
  ∃ (a : R) (l : List R), φ a = 0 ∧ (∀ u ∈ l, φ u = 0) ∧
    s.card ≤ 2 * (l.length + 1) ∧ v = l.foldl (· * ·) a

private def openState {R ι : Type} [NonUnitalRing R] (Q : ι → Type) [∀ i, NonUnitalRing (Q i)]
    (φ : R →ₙ+* (∀ i, Q i)) (v : R) (s : Finset ι) :=
  ∃ j ∈ s, ∃ (a : R) (l : List R), On (φ a) j ∧ (∀ u ∈ l, φ u = 0) ∧
    s.card ≤ 2 * l.length + 1 ∧ v = l.foldl (· * ·) a

private theorem mul_fold {R : Type} [Semigroup R] (u a : R) (l : List R) :
    u * l.foldl (· * ·) a = l.foldl (· * ·) (u * a) := by
  induction l generalizing a with
  | nil => rfl
  | cons t l ih => simp only [List.foldl_cons, mul_assoc, ih]

private theorem states {α R ι : Type} [DecidableEq ι] [NonUnitalRing R]
    (Q : ι → Type) [∀ i, NonUnitalRing (Q i)] (φ : R →ₙ+* (∀ i, Q i)) (x : α → R)
    (L : α → Option ι) (h₀ : ∀ i, L i = none → φ (x i) = 0)
    (h₁ : ∀ i j, L i = some j → On (φ (x i)) j) (m : FreeSemigroup α) :
    closedState Q φ (FreeSemigroup.lift x m) (used L m) ∨
      openState Q φ (FreeSemigroup.lift x m) (used L m) := by
  induction m using FreeSemigroup.recOnMul with
  | ih1 i =>
    cases hi : L i with
    | none => exact Or.inl ⟨x i, [], h₀ i hi, by simp, by simp [used, hi, axes], rfl⟩
    | some j => exact Or.inr ⟨j, by simp [used, hi, axes], x i, [], h₁ i j hi, by simp,
        by simp [used, hi, axes], rfl⟩
  | ih2 i m _ ih =>
    let s := used L m
    change closedState Q φ _ (axes (L i) ∪ s) ∨ openState Q φ _ (axes (L i) ∪ s)
    rw [map_mul, FreeSemigroup.lift_of]
    rcases ih with ⟨a, l, ha, hl, card, eq⟩ | ⟨j, hj, a, l, ha, hl, card, eq⟩
    · change s.card ≤ _ at card
      rw [eq, mul_fold]
      cases hi : L i with
      | none =>
        left
        exact ⟨x i * a, l, by rw [map_mul, ha, mul_zero], hl, by simpa [axes] using card, rfl⟩
      | some j =>
        right
        refine ⟨j, by simp [axes], x i, a :: l, h₁ i j hi, by simpa using And.intro ha hl, ?_, rfl⟩
        simpa [axes] using (Finset.card_insert_le j s).trans (Nat.succ_le_succ card)
    · change s.card ≤ _ at card
      change j ∈ s at hj
      rw [eq, mul_fold]
      cases hi : L i with
      | none =>
        left
        exact ⟨x i * a, l, by rw [map_mul, h₀ i hi, zero_mul], hl,
          by simp only [axes, Option.toFinset_none, Finset.empty_union]; omega, rfl⟩
      | some t =>
        by_cases h : t = j
        · subst t
          right
          exact ⟨j, by simp [axes], x i * a, l, fun v hv => by
            simp [map_mul, Pi.mul_apply, ha v hv], hl, by simpa [axes, hj] using card, rfl⟩
        · left
          have hz : φ (x i * a) = 0 := by
            ext v
            rw [map_mul, Pi.mul_apply]
            by_cases hv : v = j
            · rw [h₁ i t hi v (hv ▸ Ne.symm h), zero_mul]; rfl
            · rw [ha v hv, mul_zero]; rfl
          refine ⟨x i * a, l, hz, hl, ?_, rfl⟩
          simp only [axes, Option.toFinset_some, Finset.singleton_union]
          have hle := Finset.card_insert_le t s
          omega

private noncomputable abbrev ev {ι R : Type} [NonUnitalRing R] (x : ι → R) :=
  MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x)

private theorem gen_mem {ι R : Type} [NonUnitalRing R] (x : ι → R) (i : ι) :
    x i ∈ (ev x : MonoidAlgebra ℤ (FreeSemigroup ι) →ₙ+* R).range := by
  refine ⟨MonoidAlgebra.ofMagma ℤ _ (FreeSemigroup.of i), ?_⟩
  exact DFunLike.congr_fun ((MonoidAlgebra.liftMagma ℤ).symm_apply_apply (FreeSemigroup.lift x))
    (FreeSemigroup.of i)

/-- **A nilpotent kernel bounds the number of quotient factors of a critical ring.** Let a finite
critical associative ring $R$ map onto a finite product of nonzero associative rings. If every
product of $c>0$ or more elements of the kernel vanishes, the product has fewer than $2c$ factors.
Neither the rings nor the map are required to be unital. A word involving two distinct coordinate
axes maps to zero, and disjoint such subwords supply kernel factors.

Source: [S. Oates Macdonald and M. R. Vaughan-Lee, *Varieties that make one Cross*
(§1, p. 368)][oates1978cross] for criticality; the estimate follows by counting labels. -/
public theorem card_factors_lt_twice (R ι : Type) [NonUnitalRing R] [Fintype ι]
    (crit : IsIdentityCritical R) (Q : ι → Type) [∀ i, NonUnitalRing (Q i)] [∀ i, Nontrivial (Q i)]
    (φ : R →ₙ+* (∀ i, Q i)) (onto : Function.Surjective φ) (c : ℕ) (hc : 0 < c)
    (nil : ∀ a, φ a = 0 → ∀ l : List R, (∀ b ∈ l, φ b = 0) →
      c ≤ l.length + 1 → l.foldl (· * ·) a = 0) : Fintype.card ι < 2 * c := by
  classical
  by_contra! hcard
  let J := {a : R // φ a = 0}
  let V := J ⊕ ((i : ι) × Q i)
  let lift (i : ι) (v : Q i) := Function.surjInv onto (Pi.single i v)
  have eq (i : ι) (v : Q i) : φ (lift i v) = Pi.single i v := Function.rightInverse_surjInv onto _
  let x : V → R := Sum.elim Subtype.val (fun v => lift v.1 v.2)
  let L : V → Option ι := Sum.elim (fun _ => none) (fun v => some v.1)
  let H := (ev x : MonoidAlgebra ℤ (FreeSemigroup V) →ₙ+* R).range
  have gen (b : R) : b ∈ H := by
    let u := ∑ i, lift i (φ b i)
    have hu : φ u = φ b := by ext j; simp [u, map_sum, eq, Finset.sum_apply]
    have add : u ∈ H := H.sum_mem fun i _ => gen_mem x (.inr ⟨i, φ b i⟩)
    have diff := gen_mem x (.inl ⟨b - u, by rw [map_sub, hu, sub_self]⟩)
    change b - u ∈ H at diff
    simpa only [sub_add_cancel] using H.add_mem diff add
  have small (U : Finset ι) (hU : U ⊂ Finset.univ) :
      ∃ K : NonUnitalSubring R, K ≠ ⊤ ∧ ∀ v, axes (L v) ⊆ U → x v ∈ K := by
    obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hU
    let proj : R →ₙ+* Q j :=
      { toFun := fun b => φ b j, map_add' a b := congrFun (map_add φ a b) j,
        map_mul' a b := congrFun (map_mul φ a b) j, map_zero' := congrFun (map_zero φ) j }
    let K := NonUnitalSubring.comap proj ⊥
    refine ⟨K, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : Q j)
      intro hK
      have mem : lift j v ∈ K := hK ▸ trivial
      have no : φ (lift j v) j = 0 := NonUnitalSubring.mem_bot.mp mem
      exact hv (by simpa [eq] using no)
    · rintro (b | ⟨i, v⟩) inc
      · exact NonUnitalSubring.mem_bot.mpr (congrFun b.property j)
      · have hi : i ∈ U := inc (Finset.mem_singleton_self i)
        apply NonUnitalSubring.mem_bot.mpr
        change φ (lift i v) j = 0
        simp [eq, Pi.single_eq_of_ne (show j ≠ i from fun e => hj (e ▸ hi))]
  obtain ⟨m, ne, all⟩ := exists_covering_word_of_critical R V ι crit x gen (axes ∘ L) small
  change used L m = Finset.univ at all
  have h₀ (v : V) (hv : L v = none) : φ (x v) = 0 := by
    cases v with
    | inl b => exact b.property
    | inr b => contradiction
  have h₁ (v : V) (j : ι) (hv : L v = some j) : On (φ (x v)) j := by
    cases v with
    | inl b => contradiction
    | inr b =>
      cases b with
      | mk i v =>
        obtain rfl : i = j := Option.some.inj hv
        exact fun t ht => (congrFun (eq i v) t).trans (Pi.single_eq_of_ne ht _)
  rcases states Q φ x L h₀ h₁ m with ⟨a, l, ha, hl, h, he⟩ | ⟨j, _, a, l, _, hl, h, he⟩
  · rw [all, Finset.card_univ] at h
    exact ne (he.trans (nil a ha l hl (by omega)))
  · rw [all, Finset.card_univ] at h
    cases l with
    | nil => simp at h; omega
    | cons b l =>
      have hb := hl b List.mem_cons_self
      have hprod : φ (a * b) = 0 := by rw [map_mul, hb, mul_zero]
      exact ne (he.trans (nil (a * b) hprod l (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        (by simp only [List.length_cons] at h; omega)))

end MathlibExt.Algebra.FiniteRingFiniteBasis

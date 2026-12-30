/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.Additive.BhSet
import Mathlib.FieldTheory.Cardinality
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import MathlibExt.Combinatorics.Additive.ThickBhSets

/-!
# Extremal sizes of `B_h`-sets of integers

For natural numbers `h`, `n` and `k`, `bhMaxCard h n` is the largest size `R_h(n)` of a `B_h`-set
contained in `{1, …, n}`, and `bhMinLength h k` is the length `R_h⁻¹(k)` of the shortest interval
`{1, …, n}` containing a `B_h`-set with `k` elements, as in Kevin O'Bryant, *Constructing Thick
`B_h`-Sets*, Journal of Integer Sequences 27 (2024), Article 24.1.2.

For `h ≥ 2` and every prime power `q`, Bose's construction of `B_h`-sets gives `q ≤ R_h(n)` when
`q ^ h ≤ n + 1` (`le_bhMaxCard_of_isPrimePow`) and `R_h⁻¹(k) ≤ q ^ h - 1` when `k ≤ q`
(`bhMinLength_le_of_isPrimePow`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Maximum size of a $B_h$-set in $\{1, \dots, n\}$.** For natural numbers $h$ and $n$, $R_h(n)$
is the largest number of elements of a $B_h$-set of natural numbers contained in
$\{1, \dots, n\}$. If no $B_h$-set is contained in $\{1, \dots, n\}$ (for example when $n = 0$),
then $R_h(n) = 0$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, the paragraph before Theorem 5. -/
public noncomputable def bhMaxCard (h n : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    AdditiveCombinatorics.IsBhSet (A : Set ℕ) h ∧ A.card = k}

/-- **Shortest interval containing a $B_h$-set of given size.** For natural numbers $h$ and $k$,
$R_h^{-1}(k)$ is the smallest natural number $n$ such that some $B_h$-set of natural numbers with
exactly $k$ elements is contained in $\{1, \dots, n\}$; it is $0$ when no such $n$ exists, for
example when $k = 0$, since a $B_h$-set is nonempty.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, the paragraph before Theorem 5. -/
public noncomputable def bhMinLength (h k : ℕ) : ℕ :=
  sInf {n | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    AdditiveCombinatorics.IsBhSet (A : Set ℕ) h ∧ A.card = k}

/-- **$R_h(n)$ is at most $n$.** For all natural numbers $h$ and $n$, let $R_h(n)$ be the largest
size of a $B_h$-set contained in $\{1, \dots, n\}$, or $0$ if there is no such set (for example
when $h = 0$ or $n = 0$). Then $R_h(n) \le n$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, the definition of `R_h(n)` before Theorem 5. -/
public theorem bhMaxCard_le (h n : ℕ) : bhMaxCard h n ≤ n := by
  refine csSup_le' ?_
  rintro k ⟨A, hA, -, rfl⟩
  simpa using Finset.card_le_card hA

/-- **$R_h(1) = 1$.** For every natural number $h \ge 1$, the largest size $R_h(1)$ of a $B_h$-set
contained in $\{1\}$ equals $1$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, the definition of `R_h(n)` before Theorem 5. -/
public theorem bhMaxCard_one {h : ℕ} (hh : 0 < h) : bhMaxCard h 1 = 1 := by
  have hs : AdditiveCombinatorics.IsBhSet ({1} : Set ℕ) h := by
    refine ⟨Set.singleton_nonempty 1, hh, ?_⟩
    intro l₁ l₂ h₁ h₂ len₁ len₂ _ _ _
    rw [List.eq_replicate_iff.2 ⟨len₁, fun x hx => h₁ x hx⟩,
      List.eq_replicate_iff.2 ⟨len₂, fun x hx => h₂ x hx⟩]
  refine le_antisymm (bhMaxCard_le h 1) ?_
  refine le_csSup ⟨1, ?_⟩ ⟨{1}, by simp, by simpa using hs, rfl⟩
  rintro k ⟨A, hA, -, rfl⟩
  simpa using Finset.card_le_card hA

/-- **The shortest interval holding a one-element $B_h$-set.** For every natural number
$h \ge 1$, the smallest natural number $n$ such that $\{1, \dots, n\}$ contains a $B_h$-set with
exactly one element is $1$; that is, $R_h^{-1}(1) = 1$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, the paragraph before Theorem 7 ("Clearly, `R_h⁻¹(1) = 1`"). -/
public theorem bhMinLength_one {h : ℕ} (hh : 0 < h) : bhMinLength h 1 = 1 := by
  have hs : AdditiveCombinatorics.IsBhSet ({1} : Set ℕ) h := by
    refine ⟨Set.singleton_nonempty 1, hh, ?_⟩
    intro l₁ l₂ h₁ h₂ len₁ len₂ _ _ _
    rw [List.eq_replicate_iff.2 ⟨len₁, fun x hx => h₁ x hx⟩,
      List.eq_replicate_iff.2 ⟨len₂, fun x hx => h₂ x hx⟩]
  refine le_antisymm
    (Nat.sInf_le ⟨{1}, by simp, by simpa using hs, rfl⟩) ?_
  rw [Nat.one_le_iff_ne_zero, Ne, bhMinLength, Nat.sInf_eq_zero, not_or]
  refine ⟨?_, Set.nonempty_iff_ne_empty.1
    ⟨1, {1}, by simp, by simpa using hs, rfl⟩⟩
  rintro ⟨A, hA, -, hcard⟩
  have : A = ∅ := by simpa using hA
  simp [this] at hcard

/-- **$R_h^{-1}(0) = 0$.** For every natural number $h$, let $R_h^{-1}(0)$ be the smallest natural
number $n$ such that $\{1, \dots, n\}$ contains a $B_h$-set with no elements, or $0$ if there is
no such $n$. Then $R_h^{-1}(0) = 0$, since a $B_h$-set is nonempty. -/
@[simp]
public theorem bhMinLength_zero (h : ℕ) : bhMinLength h 0 = 0 := by
  refine Nat.sInf_eq_zero.mpr (.inr (Set.eq_empty_of_forall_notMem ?_))
  rintro n ⟨A, -, hB, hA⟩
  rw [Finset.card_eq_zero.mp hA] at hB
  simpa using hB.1

end

open AdditiveCombinatorics

/-- An additive map takes the sum of a nonempty list to the sum of its image. -/
private theorem map_sumNE {G H : Type*} [Add G] [Add H] (f : G →ₙ+ H) (l : List G) (e : l ≠ [])
    (e' : l.map f ≠ []) : f (sumNE l e) = sumNE (l.map f) e' := by
  cases l with
  | nil => exact absurd rfl e
  | cons a t =>
    change f (t.foldl (· + ·) a) = (t.map f).foldl (· + ·) (f a)
    rw [List.foldl_map]
    exact (List.foldl_hom f fun x y ↦ (map_add f x y).symm).symm

/-- The image of a `B_h`-set under a section of an additive map is a `B_h`-set. -/
private theorem isBhSet_image {G H : Type*} [AddCommSemigroup G] [AddCommSemigroup H]
    (f : G →ₙ+ H) {σ : H → G} (hσ : Function.LeftInverse f σ) {S : Set H} {h : ℕ}
    (hS : IsBhSet S h) : IsBhSet (σ '' S) h := by
  have hmem (l : List G) (hl : ∀ x ∈ l, x ∈ σ '' S) :
      (∀ y ∈ l.map f, y ∈ S) ∧ (l.map f).map σ = l := by
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨s, hs, rfl⟩ := hl x hx
      rwa [hσ s]
    · rw [List.map_map]
      refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id l)
      obtain ⟨s, -, rfl⟩ := hl x hx
      simp [hσ s]
  refine ⟨hS.1.image σ, hS.2.1, fun l₁ l₂ m₁ m₂ len₁ len₂ e₁ e₂ hsum ↦ ?_⟩
  rw [← (hmem l₁ m₁).2, ← (hmem l₂ m₂).2]
  exact (hS.2.2 (l₁.map f) (l₂.map f) (hmem l₁ m₁).1 (hmem l₂ m₂).1 (by simpa using len₁)
    (by simpa using len₂) (by simpa using e₁) (by simpa using e₂)
    (by rw [← map_sumNE f l₁ e₁, ← map_sumNE f l₂ e₂, hsum])).map σ

/-- A `B_h`-set of residues modulo `M` lifts to a `B_h`-set of the same size in `{1, …, M}`. -/
private theorem exists_nat_isBhSet {M : ℕ} [NeZero M] {S : Set (ZMod M)} {h : ℕ}
    (hS : IsBhSet S h) :
    ∃ A ⊆ Finset.Icc 1 M, IsBhSet (A : Set ℕ) h ∧ A.card = S.ncard := by
  classical
  let σ : ZMod M → ℕ := fun a ↦ (a - 1).val + 1
  have hσ : Function.LeftInverse (Nat.castAddMonoidHom (ZMod M) : ℕ →ₙ+ ZMod M) σ :=
    fun a ↦ by simp [σ]
  refine ⟨S.toFinite.toFinset.image σ, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, ZMod.val_lt (a - 1)⟩
  · rw [Finset.coe_image, Set.Finite.coe_toFinset]
    exact isBhSet_image _ hσ hS
  · rw [Finset.card_image_of_injective _ hσ.injective, Set.ncard_eq_toFinset_card S S.toFinite]

/-- Bose's construction: if a finite field with `q` elements has an extension of degree `h ≥ 2`,
then there is a `B_h`-set of `q` residues modulo `q ^ h - 1`. -/
private theorem exists_isBhSet_zmod {F K : Type*} [Field F] [Fintype F] [Field K] [Finite K]
    [Algebra F K] {h : ℕ} (hh : 2 ≤ h) (hK : Module.finrank F K = h) :
    ∃ S : Set (ZMod (Fintype.card F ^ h - 1)), IsBhSet S h ∧ S.ncard = Fintype.card F := by
  let _ := Fintype.ofFinite K
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have hord : orderOf (θ : K) = Fintype.card K - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_powers hθ, Nat.card_units,
      Nat.card_eq_fintype_card]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F K
  have hdeg : (minpoly F α).natDegree = h :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq F α).mp hα).trans hK
  have hα₀ : α ≠ 0 := by
    rintro rfl
    rw [minpoly.zero, Polynomial.natDegree_X] at hdeg
    omega
  obtain ⟨b, hb⟩ := hθ (Units.mk0 α hα₀)
  have hb' : (θ : K) ^ b = α := congrArg Units.val hb
  exact ⟨_, isBhSet_boseSet hh hK hord (by rw [hb', hdeg])⟩

/-- For `h ≥ 2`, a prime power `q` and `1 ≤ k ≤ q`, the interval `{1, …, q ^ h - 1}` contains a
`B_h`-set with `k` elements. -/
private theorem exists_isBhSet_card_eq {h q k : ℕ} (hh : 2 ≤ h) (hq : IsPrimePow q) (hk : 1 ≤ k)
    (hkq : k ≤ q) :
    ∃ A ⊆ Finset.Icc 1 (q ^ h - 1), IsBhSet (A : Set ℕ) h ∧ A.card = k := by
  obtain ⟨_⟩ : Nonempty (Field (Fin q)) :=
    Fintype.nonempty_field_iff.mpr (by rwa [Fintype.card_fin])
  obtain ⟨p, _⟩ := CharP.exists (Fin q)
  have : Fact p.Prime := ⟨CharP.char_is_prime (Fin q) p⟩
  have : NeZero h := ⟨by omega⟩
  have hz := exists_isBhSet_zmod hh (FiniteField.finrank_extension (Fin q) p h)
  rw [Fintype.card_fin] at hz
  obtain ⟨S, hS, hSq⟩ := hz
  have : NeZero (q ^ h - 1) :=
    ⟨(Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hq.one_lt)).ne'⟩
  obtain ⟨B, hBM, hB, hBq⟩ := exists_nat_isBhSet hS
  obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq (hkq.trans (hBq.trans hSq).ge)
  have hA₀ : A.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨A, hAB.trans hBM, ⟨hA₀, hB.2.1, fun l₁ l₂ m₁ m₂ ↦
    hB.2.2 l₁ l₂ (fun x hx ↦ hAB (m₁ x hx)) fun x hx ↦ hAB (m₂ x hx)⟩, hA⟩

public section

/-- **A prime power bounds $R_h(n)$ from below.** Let $h \ge 2$, let $q$ be a prime power and let
$n$ be a natural number with $q^h \le n + 1$. Then $R_h(n) \ge q$, where $R_h(n)$ is the largest
size of a $B_h$-set contained in $\{1, \dots, n\}$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, Theorem 3 (first sentence) (`jis-2024-24.1.2-thm-3`), Bose's construction
of a $B_h$-set with $q$ elements in $\mathbb{Z}/(q^h - 1)\mathbb{Z}$. -/
public theorem le_bhMaxCard_of_isPrimePow {h q n : ℕ} (hh : 2 ≤ h) (hq : IsPrimePow q)
    (hn : q ^ h ≤ n + 1) : q ≤ bhMaxCard h n := by
  obtain ⟨A, hA, hB, hAq⟩ := exists_isBhSet_card_eq hh hq hq.one_lt.le le_rfl
  refine le_csSup ⟨n, ?_⟩ ⟨A, hA.trans (Finset.Icc_subset_Icc_right (by omega)), hB, hAq⟩
  rintro k ⟨B, hB, -, rfl⟩
  simpa using Finset.card_le_card hB

/-- **A prime power bounds $R_h^{-1}(k)$ from above.** Let $h \ge 2$, let $q$ be a prime power and
let $k \le q$ be a natural number. Then $R_h^{-1}(k) \le q^h - 1$, where $R_h^{-1}(k)$ is the least
$n$ such that $\{1, \dots, n\}$ contains a $B_h$-set with $k$ elements, and $R_h^{-1}(0) = 0$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, Theorem 3 (first sentence) (`jis-2024-24.1.2-thm-3`), Bose's construction
of a $B_h$-set with $q$ elements in $\mathbb{Z}/(q^h - 1)\mathbb{Z}$. -/
public theorem bhMinLength_le_of_isPrimePow {h q k : ℕ} (hh : 2 ≤ h) (hq : IsPrimePow q)
    (hk : k ≤ q) : bhMinLength h k ≤ q ^ h - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp
  · exact Nat.sInf_le (exists_isBhSet_card_eq hh hq hk₀ hk)

end

end MetaMathlibExt

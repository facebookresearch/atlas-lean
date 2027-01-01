/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.Automorphisms
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite groups with an involutory automorphism with few fixed points

If an automorphism `τ` with `τ² = 1` of a finite group has at most `m` fixed points, the group has a
subgroup of index bounded in terms of `m` and of nilpotency class at most two (`exists_class_two`).

The theorem is due to B. Hartley and T. Meixner, Periodic groups in which the centralizer of an
involution has bounded order, J. Algebra 64 (1980). It is formalized here by counting commuting
pairs. The elements inverted by `τ` form a proportion of at least `1 / m` of the group, and this
forces many commuting pairs. Hence the elements with few conjugates generate a subgroup of bounded
index; in it all conjugacy classes are bounded, and a subgroup of bounded index has few commutators.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.AlmostRegularInvolution

open Subgroup Automorphisms
open scoped commutatorElement

section ClassSizes

variable {Y : Type*} [Group Y] [Finite Y]

/-- In a finite group, let `x` be an element of a subgroup `C`. The centralizer of `x` in `C` has
index in `C` at most the index of the centralizer of `x` in the group. -/
private theorem index_centralizer_subgroup_le (C : Subgroup Y) (x : C) :
    (centralizer ({x} : Set C)).index ≤ (centralizer ({(x : Y)} : Set Y)).index := by
  have h : centralizer ({x} : Set C) = (centralizer ({(x : Y)} : Set Y)).subgroupOf C := by
    ext y
    rw [mem_subgroupOf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [h]
  refine (relIndex_le_of_le_right le_top ?_).trans (relIndex_top_right _).le
  rw [relIndex_top_right]
  exact index_ne_zero_of_finite

omit [Finite Y] in
/-- The left cosets of `g` and `g'` modulo the centralizer of `x` are equal exactly when
`g x g⁻¹ = g' x g'⁻¹`. -/
private theorem mk_eq_mk_iff (x g g' : Y) :
    ((g : Y) : Y ⧸ centralizer ({x} : Set Y)) = ((g' : Y) : Y ⧸ centralizer ({x} : Set Y)) ↔
      g * x * g⁻¹ = g' * x * g'⁻¹ := by
  rw [QuotientGroup.eq, mem_centralizer_singleton_iff]
  constructor
  · intro h1
    calc g * x * g⁻¹ = g * (x * (g⁻¹ * g')) * g'⁻¹ := by group
      _ = g' * x * g'⁻¹ := by rw [← h1]; group
  · intro h1
    calc g⁻¹ * g' * x = g⁻¹ * (g' * x * g'⁻¹) * g' := by group
      _ = x * (g⁻¹ * g') := by rw [← h1]; group

/-- The index bound in `exists_class_two_of_index_centralizer_le`. -/
private def costClass (l : ℕ) : ℕ := l ^ (Finset.range (l * l + 1)).sup cardCommutatorBound * l ^ l

/-- **Bounded conjugacy classes.** Let `l > 0`. If the centralizers of all elements of a finite
group have index at most `l`, some subgroup of index at most `costClass l` has nilpotency class at
most two. -/
private theorem exists_class_two_of_index_centralizer_le {l : ℕ} (hl : 0 < l)
    (h : ∀ x : Y, (centralizer ({x} : Set Y)).index ≤ l) :
    ∃ A : Subgroup Y, A.index ≤ costClass l ∧ A.lowerCentralSeries 2 = ⊥ := by
  classical
  -- `a` has the largest class; `C` centralizes representatives conjugating `a` to its conjugates
  obtain ⟨a, ha⟩ := Finite.exists_max fun x : Y => (centralizer ({x} : Set Y)).index
  have := Fintype.ofFinite (Y ⧸ centralizer ({a} : Set Y))
  let b : Y ⧸ centralizer ({a} : Set Y) → Y := fun q => q.out
  have hb : ∀ q, ((b q : Y) : Y ⧸ centralizer ({a} : Set Y)) = q := fun q =>
    QuotientGroup.out_eq' q
  let C : Subgroup Y := ⨅ q, centralizer ({b q} : Set Y)
  have hC : ∀ c ∈ C, ∀ q, c * b q = b q * c := fun c hc q =>
    mem_centralizer_singleton_iff.mp (mem_iInf.mp hc q)
  have hCi : C.index ≤ l ^ l := by
    change (⨅ q, centralizer ({b q} : Set Y)).index ≤ l ^ l
    refine (index_iInf_le _).trans ((Finset.prod_le_pow_card _ _ l fun q _ => h _).trans ?_)
    refine Nat.pow_le_pow_right hl ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← index_eq_card]
    exact h a
  have key : ∀ c ∈ C, ∀ g : Y, ∃ q, g * (c * a) * g⁻¹ = c * (b q * a * (b q)⁻¹) := by
    intro c hc g
    have hbc : ∀ q, b q * (c * a) * (b q)⁻¹ = c * (b q * a * (b q)⁻¹) := fun q => by
      calc b q * (c * a) * (b q)⁻¹ = b q * c * a * (b q)⁻¹ := by group
        _ = c * (b q * a * (b q)⁻¹) := by rw [← hC c hc q]; group
    have hinj : Function.Injective fun q : Y ⧸ centralizer ({a} : Set Y) =>
        ((b q : Y) : Y ⧸ centralizer ({c * a} : Set Y)) := fun q q' hqq => by
      have h1 := (mk_eq_mk_iff (c * a) (b q) (b q')).mp hqq
      rw [hbc, hbc] at h1
      have h2 := (mk_eq_mk_iff a (b q) (b q')).mpr (mul_left_cancel h1)
      rwa [hb, hb] at h2
    have hcard : Nat.card (Y ⧸ centralizer ({c * a} : Set Y)) ≤
        Nat.card (Y ⧸ centralizer ({a} : Set Y)) := by
      rw [← index_eq_card, ← index_eq_card]
      exact ha (c * a)
    obtain ⟨q, hq⟩ := (hinj.bijective_of_nat_card_le hcard).2
      ((g : Y) : Y ⧸ centralizer ({c * a} : Set Y))
    refine ⟨q, ?_⟩
    rw [← hbc q]
    exact ((mk_eq_mk_iff (c * a) (b q) g).mp hq).symm
  -- the commutators with elements of `C` lie in a set of at most `l * l` elements
  let w : (Y ⧸ centralizer ({a} : Set Y)) × (Y ⧸ centralizer ({a} : Set Y)) → Y := fun p =>
    b p.1 * a * (b p.1)⁻¹ * (b p.2 * a * (b p.2)⁻¹)⁻¹
  have hS : ∀ c ∈ C, ∀ g : Y, ∃ p, w p = ⁅c, g⁆ := fun c hc g => by
    obtain ⟨q, hq⟩ := key c⁻¹ (inv_mem hc) g
    have h1 : g * a * g⁻¹ = b (g : Y ⧸ centralizer ({a} : Set Y)) * a *
        (b (g : Y ⧸ centralizer ({a} : Set Y)))⁻¹ := (mk_eq_mk_iff a g _).mp (hb _).symm
    have h2 : b q * a * (b q)⁻¹ = c * (g * (c⁻¹ * a) * g⁻¹) := by rw [hq, mul_inv_cancel_left]
    refine ⟨(q, (g : Y ⧸ centralizer ({a} : Set Y))), ?_⟩
    change b q * a * (b q)⁻¹ * (b (g : Y ⧸ centralizer ({a} : Set Y)) * a *
      (b (g : Y ⧸ centralizer ({a} : Set Y)))⁻¹)⁻¹ = ⁅c, g⁆
    rw [← h1, h2, commutatorElement_def]
    group
  have hcs : Nat.card (commutatorSet C) ≤ l * l := by
    have h1 : Nat.card (commutatorSet C) ≤ Nat.card (Set.range w) := by
      refine Nat.card_le_card_of_injective (fun t : commutatorSet C =>
        (⟨((t : C) : Y), ?_⟩ : Set.range w)) fun s t h => ?_
      · obtain ⟨_, x, y, rfl⟩ := t
        exact hS x x.2 y
      · exact Subtype.ext (Subtype.ext (congrArg (fun u : Set.range w => (u : Y)) h))
    have h2 : Nat.card (Set.range w) ≤
        Nat.card ((Y ⧸ centralizer ({a} : Set Y)) × (Y ⧸ centralizer ({a} : Set Y))) :=
      Nat.card_le_card_of_surjective (fun p => (⟨w p, p, rfl⟩ : Set.range w)) (by
        rintro ⟨_, p, rfl⟩
        exact ⟨p, rfl⟩)
    refine h1.trans (h2.trans ?_)
    rw [Nat.card_prod, ← index_eq_card]
    exact Nat.mul_le_mul (h a) (h a)
  have hE : Nat.card (commutator C) ≤ (Finset.range (l * l + 1)).sup cardCommutatorBound :=
    (card_commutator_le_of_finite_commutatorSet C).trans
      (Finset.le_sup (f := cardCommutatorBound) (Finset.mem_range.mpr (Nat.lt_succ_of_le hcs)))
  -- the centralizer in `C` of its commutator subgroup
  have := Fintype.ofFinite (commutator C)
  let A : Subgroup C := ⨅ x : commutator C, centralizer ({(x : C)} : Set C)
  have hA : ∀ y ∈ A, ∀ x ∈ commutator C, y * x = x * y := fun y hy x hx =>
    mem_centralizer_singleton_iff.mp (mem_iInf.mp hy ⟨x, hx⟩)
  have hAi : A.index ≤ l ^ (Finset.range (l * l + 1)).sup cardCommutatorBound := by
    change (⨅ x : commutator C, centralizer ({(x : C)} : Set C)).index ≤ _
    refine (index_iInf_le _).trans ((Finset.prod_le_pow_card _ _ l fun x _ => ?_).trans ?_)
    · exact (index_centralizer_subgroup_le C (x : C)).trans (h _)
    · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact Nat.pow_le_pow_right hl hE
  have hA2 : A.lowerCentralSeries 2 = ⊥ := by
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ, lowerCentralSeries_zero,
      commutator_eq_bot_iff_le_centralizer]
    intro x hx
    have h1 : ⁅A, A⁆ ≤ commutator C := by
      rw [_root_.commutator_def]
      exact commutator_mono le_top le_top
    exact mem_centralizer_iff.mpr fun y hy => hA y hy x (h1 hx)
  refine ⟨A.map C.subtype, ?_, ?_⟩
  · rw [index_map_subtype]
    exact Nat.mul_le_mul hAi hCi
  · rw [← map_lowerCentralSeries, hA2, Subgroup.map_bot]

end ClassSizes

section Products

variable {X : Type*} [Group X]

/-- The set of the products of `j` elements of `D`; for `j = 0` it is `{1}`. -/
private def prodSet (D : Set X) : ℕ → Set X
  | 0 => {1}
  | j + 1 => {x | ∃ y ∈ prodSet D j, ∃ z ∈ D, x = y * z}

/-- If `y` is a product of `j` elements of `D` and `z ∈ D`, then `y * z` is a product of `j + 1`
elements of `D`. -/
private theorem mul_mem_prodSet_succ {D : Set X} {j : ℕ} {y z : X} (hy : y ∈ prodSet D j)
    (hz : z ∈ D) :
    y * z ∈ prodSet D (j + 1) :=
  (⟨y, hy, z, hz, rfl⟩ : ∃ v ∈ prodSet D j, ∃ w ∈ D, y * z = v * w)

/-- If `x` is a product of `i` elements of `D` and `y` one of `j` elements of `D`, then `x * y` is a
product of `i + j` elements of `D`. -/
private theorem mul_mem_prodSet {D : Set X} {i j : ℕ} {x y : X} (hx : x ∈ prodSet D i)
    (hy : y ∈ prodSet D j) : x * y ∈ prodSet D (i + j) := by
  induction j generalizing y with
  | zero =>
    rw [show y = 1 from hy, mul_one]
    exact hx
  | succ j ih =>
    obtain ⟨u, hu, z, hz, rfl⟩ := hy
    rw [← mul_assoc]
    exact mul_mem_prodSet_succ (ih hu) hz

/-- If `D` is closed under inverses, every element of the subgroup generated by `D` is a product of
elements of `D`. -/
private theorem exists_mem_prodSet {D : Set X} (hinv : ∀ x ∈ D, x⁻¹ ∈ D) {x : X}
    (hx : x ∈ closure D) :
    ∃ j, x ∈ prodSet D j := by
  have hone : ∀ z ∈ D, z ∈ prodSet D 1 := fun z hz => by
    have h := mul_mem_prodSet_succ (D := D) (j := 0) (y := 1) rfl hz
    rwa [one_mul] at h
  let U : Subgroup X :=
    { carrier := {x | ∃ j, x ∈ prodSet D j}
      mul_mem' := by
        rintro x y ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨i + j, mul_mem_prodSet hi hj⟩
      one_mem' := ⟨0, rfl⟩
      inv_mem' := by
        rintro x ⟨j, hj⟩
        change ∃ i, x⁻¹ ∈ prodSet D i
        induction j generalizing x with
        | zero => exact ⟨0, by rw [show x = 1 from hj, inv_one]; rfl⟩
        | succ j ih =>
          obtain ⟨y, hy, z, hz, rfl⟩ := hj
          obtain ⟨i, hi⟩ := ih hy
          exact ⟨1 + i, by rw [mul_inv_rev]; exact mul_mem_prodSet (hone _ (hinv z hz)) hi⟩ }
  have hle : closure D ≤ U := (closure_le U).mpr fun z hz => ⟨1, hone z hz⟩
  exact hle hx

/-- Some element is a product of `i` elements of `D` and not a product of fewer elements of `D`. -/
private def Exact (D : Set X) (i : ℕ) : Prop := ∃ x, x ∈ prodSet D i ∧ ∀ i' < i, x ∉ prodSet D i'

/-- If `Exact D (i + 1)` holds, so does `Exact D i`. -/
private theorem Exact.pred {D : Set X} {i : ℕ} (h : Exact D (i + 1)) : Exact D i := by
  obtain ⟨_, ⟨y, hy, z, hz, rfl⟩, hmin⟩ := h
  exact ⟨y, hy, fun i' hi' hy' =>
    hmin (i' + 1) (Nat.succ_lt_succ hi') (mul_mem_prodSet_succ hy' hz)⟩

/-- If `Exact D k` holds, so does `Exact D i` for every `i ≤ k`. -/
private theorem Exact.of_le {D : Set X} {k : ℕ} (h : Exact D k) {i : ℕ} (hi : i ≤ k) :
    Exact D i := by
  induction k with
  | zero =>
    rw [Nat.le_zero.mp hi]
    exact h
  | succ k ih =>
    by_cases hik : i = k + 1
    · rw [hik]
      exact h
    · exact ih h.pred (by omega)

/-- **Few factors.** Let `D` be a subset of a finite group `X`, closed under inverses, with
`|X| ≤ n * |D|`. Then `Exact D (3 * n)` fails: the translates of `D` by the parts of lengths
`0, 3, …, 3 n` of a product would be disjoint. -/
private theorem not_exact [Finite X] {D : Set X} (hinv : ∀ x ∈ D, x⁻¹ ∈ D) {n : ℕ}
    (hn : Nat.card X ≤ n * Nat.card D) : ¬ Exact D (3 * n) := by
  intro h
  have hex : ∀ i : Fin (n + 1), ∃ x, x ∈ prodSet D (3 * (i : ℕ)) ∧
      ∀ i' < 3 * (i : ℕ), x ∉ prodSet D i' := fun i => h.of_le (by
    have := i.2
    omega)
  choose y hy hmin using hex
  have hlt : ∀ (i k : Fin (n + 1)) (d d' : D), (i : ℕ) < k → y i * (d : X) ≠ y k * (d' : X) := by
    intro i k d d' hik he
    refine hmin k (3 * (i : ℕ) + 1 + 1) (by omega) ?_
    have h1 : y k = y i * (d : X) * (d' : X)⁻¹ := by rw [he, mul_inv_cancel_right]
    rw [h1]
    exact mul_mem_prodSet_succ (mul_mem_prodSet_succ (hy i) d.2) (hinv _ d'.2)
  have hinj : Function.Injective fun p : Fin (n + 1) × D => y p.1 * (p.2 : X) := by
    rintro ⟨i, d⟩ ⟨k, d'⟩ he
    have he' : y i * (d : X) = y k * (d' : X) := he
    rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
    · exact absurd he' (hlt i k d d' hik)
    · have h1 : i = k := Fin.ext hik
      subst h1
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he'))
    · exact absurd he'.symm (hlt k i d' d hik)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin] at h1
  have h2 : 0 < Nat.card X := Nat.card_pos
  have h3 : 0 < Nat.card D := by
    rcases Nat.eq_zero_or_pos (Nat.card D) with h0 | h0
    · rw [h0, mul_zero] at hn
      omega
    · exact h0
  rw [add_mul, one_mul] at h1
  omega

/-- In a finite group, if the centralizers of the elements of `D` have index at most `n`, the
centralizer of a product of `j` elements of `D` has index at most `n ^ j`. -/
private theorem index_centralizer_prodSet_le [Finite X] {D : Set X} {n : ℕ}
    (hD : ∀ x ∈ D, (centralizer ({x} : Set X)).index ≤ n) (j : ℕ) :
    ∀ x ∈ prodSet D j, (centralizer ({x} : Set X)).index ≤ n ^ j := by
  induction j with
  | zero =>
    intro x hx
    have h1 : centralizer ({x} : Set X) = ⊤ := top_unique fun g _ =>
      mem_centralizer_singleton_iff.mpr (by rw [show x = 1 from hx]; exact Commute.one_right g)
    rw [h1, index_top, pow_zero]
  | succ j ih =>
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have h1 : centralizer ({y} : Set X) ⊓ centralizer ({z} : Set X) ≤
        centralizer ({y * z} : Set X) := fun g hg => by
      have h2 : Commute g y := mem_centralizer_singleton_iff.mp hg.1
      have h3 : Commute g z := mem_centralizer_singleton_iff.mp hg.2
      exact mem_centralizer_singleton_iff.mpr (h2.mul_right h3)
    calc (centralizer ({y * z} : Set X)).index
        ≤ (centralizer ({y} : Set X) ⊓ centralizer ({z} : Set X)).index :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le h1)
      _ ≤ (centralizer ({y} : Set X)).index * (centralizer ({z} : Set X)).index := index_inf_le
      _ ≤ n ^ (j + 1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul (ih y hy) (hD z hz)

end Products

section Involution

variable {X : Type*} [Group X] [Finite X]

/-- **Commuting pairs from inverted elements.** For an automorphism `τ` of a finite group, the
square of the number of elements inverted by `τ` is at most the sum of the orders of the
centralizers of all elements. Indeed, if `τ` inverts `z` and `a z`, then `τ(a) = z⁻¹ a⁻¹ z`; so for
each `a` these `z` lie in one coset of the centralizer of `a`. -/
private theorem sq_card_inverted_le [Fintype X] (τ : MulAut X) :
    Nat.card {x : X | τ x = x⁻¹} * Nat.card {x : X | τ x = x⁻¹} ≤
      ∑ a : X, Nat.card (centralizer ({a} : Set X)) := by
  classical
  let I : Set X := {x | τ x = x⁻¹}
  have hval : ∀ a u : X, u ∈ I → a * u ∈ I → τ a = u⁻¹ * a⁻¹ * u := fun a u hu hau => by
    have h1 : τ (a * u) = (a * u)⁻¹ := hau
    rw [map_mul, show τ u = u⁻¹ from hu, mul_inv_rev, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  have hcomm : ∀ a z z₀ : X, z ∈ I → a * z ∈ I → z₀ ∈ I → a * z₀ ∈ I →
      z * z₀⁻¹ ∈ centralizer ({a} : Set X) := by
    intro a z z₀ hz haz hz₀ haz₀
    have h1 : z⁻¹ * a⁻¹ * z = z₀⁻¹ * a⁻¹ * z₀ :=
      (hval a z hz haz).symm.trans (hval a z₀ hz₀ haz₀)
    have h2 : z⁻¹ * a * z = z₀⁻¹ * a * z₀ := by
      calc z⁻¹ * a * z = (z⁻¹ * a⁻¹ * z)⁻¹ := by group
        _ = z₀⁻¹ * a * z₀ := by rw [h1]; group
    rw [mem_centralizer_singleton_iff]
    calc z * z₀⁻¹ * a = z * (z₀⁻¹ * a * z₀) * z₀⁻¹ := by group
      _ = a * (z * z₀⁻¹) := by rw [← h2]; group
  -- a base point for each `a`
  have hex : ∀ a : X, ∃ z₀ : X, ∀ z, z ∈ I → a * z ∈ I → z₀ ∈ I ∧ a * z₀ ∈ I := fun a => by
    by_cases h : ∃ z, z ∈ I ∧ a * z ∈ I
    · obtain ⟨z₀, h0⟩ := h
      exact ⟨z₀, fun _ _ _ => h0⟩
    · exact ⟨1, fun z hz haz => absurd ⟨z, hz, haz⟩ h⟩
  choose r hr using hex
  let F : I × I → Σ a : X, centralizer ({a} : Set X) := fun p =>
    ⟨(p.2 : X) * (p.1 : X)⁻¹, (p.1 : X) * (r ((p.2 : X) * (p.1 : X)⁻¹))⁻¹, by
      have h1 : (p.2 : X) * (p.1 : X)⁻¹ * (p.1 : X) ∈ I := by
        rw [inv_mul_cancel_right]
        exact p.2.2
      have h2 := hr _ _ p.1.2 h1
      exact hcomm _ _ _ p.1.2 h1 h2.1 h2.2⟩
  have hF : Function.Injective F := fun p p' h => by
    have h1 : (p.2 : X) * (p.1 : X)⁻¹ = (p'.2 : X) * (p'.1 : X)⁻¹ := congrArg Sigma.fst h
    have h2 : (p.1 : X) * (r ((p.2 : X) * (p.1 : X)⁻¹))⁻¹ =
        (p'.1 : X) * (r ((p'.2 : X) * (p'.1 : X)⁻¹))⁻¹ :=
      congrArg (fun s : Σ a : X, centralizer ({a} : Set X) => (s.2 : X)) h
    rw [h1] at h2
    have h3 : (p.1 : X) = p'.1 := mul_right_cancel h2
    rw [h3] at h1
    exact Prod.ext (Subtype.ext h3) (Subtype.ext (mul_right_cancel h1))
  calc Nat.card I * Nat.card I = Nat.card (I × I) := (Nat.card_prod _ _).symm
    _ ≤ Nat.card (Σ a : X, centralizer ({a} : Set X)) := Nat.card_le_card_of_injective F hF
    _ = ∑ a : X, Nat.card (centralizer ({a} : Set X)) := Nat.card_sigma

/-- The index bound in `exists_class_two`, for an automorphism with at most `m` fixed points. -/
@[no_expose] def costInvolution (m : ℕ) : ℕ :=
  costClass ((2 * (m * m)) ^ (3 * (2 * (m * m)))) * (2 * (m * m))

/-- **Involutory automorphisms with few fixed points.** If an automorphism `τ` of a finite group
satisfies `τ² = 1` and has at most `m` fixed points, some subgroup of index at most
`costInvolution m` has nilpotency class at most two. -/
theorem exists_class_two (τ : MulAut X) (hτ : ∀ x, τ (τ x) = x) {m : ℕ}
    (hm : Nat.card {x : X // τ x = x} ≤ m) :
    ∃ A : Subgroup X, A.index ≤ costInvolution m ∧ A.lowerCentralSeries 2 = ⊥ := by
  classical
  have := Fintype.ofFinite X
  have hm0 : 0 < m :=
    lt_of_lt_of_le (Nat.card_pos_iff.mpr ⟨⟨⟨1, map_one τ⟩⟩, inferInstance⟩) hm
  have hX : 0 < Nat.card X := Nat.card_pos
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * (m * m) := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    exact Nat.mul_pos (by omega) (Nat.mul_pos hm0 hm0)
  -- the inverted elements
  let I : Set X := {x | τ x = x⁻¹}
  have h1 : Nat.card X ≤ Nat.card I * m := by
    have h := card_le_card_mul_fixed τ (Set.univ : Set X) I fun x _ => by
      change τ (x⁻¹ * τ x) = (x⁻¹ * τ x)⁻¹
      rw [map_mul, map_inv, hτ, mul_inv_rev, inv_inv]
    rw [Nat.card_univ] at h
    exact h.trans (Nat.mul_le_mul_left _ hm)
  have h2 : Nat.card I * Nat.card I ≤ ∑ a : X, Nat.card (centralizer ({a} : Set X)) :=
    sq_card_inverted_le τ
  -- the elements with at most `n` conjugates
  let D : Set X := {x | (centralizer ({x} : Set X)).index ≤ n}
  have h3 : n * ∑ a : X, Nat.card (centralizer ({a} : Set X)) ≤
      n * Nat.card D * Nat.card X + Nat.card X * Nat.card X := by
    have hterm : ∀ a : X, n * Nat.card (centralizer ({a} : Set X)) ≤
        (if a ∈ D then n * Nat.card X else 0) + Nat.card X := fun a => by
      split_ifs with ha
      · exact (Nat.mul_le_mul_left n (card_le_card_group _)).trans (Nat.le_add_right _ _)
      · rw [zero_add, ← Subgroup.card_mul_index (centralizer ({a} : Set X)), mul_comm]
        have ha' : ¬ (centralizer ({a} : Set X)).index ≤ n := ha
        exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.not_le.mp ha'))
    have hDc : (Finset.univ.filter fun a : X => a ∈ D).card = Nat.card D := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype _).symm
    calc n * ∑ a : X, Nat.card (centralizer ({a} : Set X))
        = ∑ a : X, n * Nat.card (centralizer ({a} : Set X)) := Finset.mul_sum _ _ _
      _ ≤ ∑ a : X, ((if a ∈ D then n * Nat.card X else 0) + Nat.card X) :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = n * Nat.card D * Nat.card X + Nat.card X * Nat.card X := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            ← Nat.card_eq_fintype_card, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
            smul_eq_mul, hDc]
          ring
  have h4 : Nat.card X ≤ n * Nat.card D := by
    have h5 : 2 * (Nat.card X * Nat.card X) ≤
        n * ∑ a : X, Nat.card (centralizer ({a} : Set X)) := by
      calc 2 * (Nat.card X * Nat.card X) ≤ 2 * (Nat.card I * m * (Nat.card I * m)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h1)
        _ = n * (Nat.card I * Nat.card I) := by
            rw [hn]
            ring
        _ ≤ n * ∑ a : X, Nat.card (centralizer ({a} : Set X)) := Nat.mul_le_mul_left n h2
    refine Nat.le_of_mul_le_mul_right ?_ hX
    linarith
  have hinv : ∀ x ∈ D, x⁻¹ ∈ D := fun x hx => by
    have h : centralizer ({x⁻¹} : Set X) = centralizer ({x} : Set X) := by
      ext g
      rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
      exact ⟨fun h => by simpa using (show Commute g x⁻¹ from h).inv_right,
        fun h => (show Commute g x from h).inv_right⟩
    change (centralizer ({x⁻¹} : Set X)).index ≤ n
    rw [h]
    exact hx
  -- the subgroup they generate
  let K : Subgroup X := closure D
  have hKi : K.index ≤ n := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := K))
    rw [Subgroup.card_mul_index, mul_comm]
    exact h4.trans (Nat.mul_le_mul_left n (Nat.card_le_card_of_injective
      (fun d : D => (⟨d, subset_closure d.2⟩ : K)) fun a b h =>
        Subtype.ext (congrArg (fun u : K => (u : X)) h)))
  have hKc : ∀ x ∈ K, (centralizer ({x} : Set X)).index ≤ n ^ (3 * n) := fun x hx => by
    have hex := exists_mem_prodSet hinv hx
    have h5 := Nat.find_spec hex
    have h6 : Exact D (Nat.find hex) := ⟨x, h5, fun i hi => Nat.find_min hex hi⟩
    have h7 : Nat.find hex ≤ 3 * n := by
      by_contra h
      exact not_exact hinv h4 (h6.of_le (Nat.le_of_lt (Nat.not_le.mp h)))
    exact (index_centralizer_prodSet_le (fun y hy => hy) _ x h5).trans
      (Nat.pow_le_pow_right hn0 h7)
  obtain ⟨A, hA, hA2⟩ := exists_class_two_of_index_centralizer_le (Y := K)
    (l := n ^ (3 * n)) (Nat.pow_pos hn0)
    fun x => (index_centralizer_subgroup_le K x).trans (hKc x x.2)
  refine ⟨A.map K.subtype, ?_, ?_⟩
  · rw [index_map_subtype, costInvolution, ← hn]
    exact Nat.mul_le_mul hA hKi
  · rw [← map_lowerCentralSeries, hA2, Subgroup.map_bot]

end Involution

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.AlmostRegularInvolution

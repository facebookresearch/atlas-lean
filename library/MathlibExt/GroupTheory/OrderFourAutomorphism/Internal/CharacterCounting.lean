/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bilinear maps that are small on a group of characters

Let `f : V × V → F` be an antisymmetric biadditive map of finite abelian groups and `Λ` a group of
complex characters of `F` such that, for each `φ ∈ Λ`, the radical of `φ ∘ f` has index at most `K`,
with `K > 0`. Then `f` takes values in the common kernel `Λ^⊥` of `Λ` on a subgroup of `V` of index
bounded in terms of `K` (`exists_sub_perp`). The proof counts the pairs `(x, y)` with `f x y ∈ Λ^⊥`
with characters, then uses the elements with large annihilators.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CharacterCounting

open AddChar

variable {V F : Type*} [AddCommGroup V] [AddCommGroup F]

/-- The radical of `φ ∘ f`: the subgroup of the `x` with `φ (f x y) = 1` for every `y`. -/
def rad (f : V →+ V →+ F) (φ : AddChar F ℂ) : AddSubgroup V where
  carrier := {x | ∀ y, φ (f x y) = 1}
  zero_mem' := fun y => by simp
  add_mem' {a b} ha hb := fun y => by
    rw [map_add, AddMonoidHom.add_apply, map_add_eq_mul, ha y, hb y, mul_one]
  neg_mem' {a} ha := fun y => by
    rw [map_neg, AddMonoidHom.neg_apply, map_neg_eq_inv, ha y, inv_one]

/-- An element `x` lies in `rad f φ` exactly when `φ (f x y) = 1` for every `y`. -/
theorem mem_rad {f : V →+ V →+ F} {φ : AddChar F ℂ} {x : V} : x ∈ rad f φ ↔ ∀ y, φ (f x y) = 1 :=
  Iff.rfl

/-- The common kernel of the characters in a group `Λ` of characters. -/
def perp (Λ : AddSubgroup (AddChar F ℂ)) : AddSubgroup F where
  carrier := {z | ∀ φ ∈ Λ, φ z = 1}
  zero_mem' := fun φ _ => map_zero_eq_one φ
  add_mem' {a b} ha hb := fun φ hφ => by rw [map_add_eq_mul, ha φ hφ, hb φ hφ, mul_one]
  neg_mem' {a} ha := fun φ hφ => by rw [map_neg_eq_inv, ha φ hφ, inv_one]

private theorem mem_perp {Λ : AddSubgroup (AddChar F ℂ)} {z : F} : z ∈ perp Λ ↔ ∀ φ ∈ Λ, φ z = 1 :=
  Iff.rfl

/-- The subgroup of the `y` with `f x y ∈ Λ^⊥`. -/
private def ann (f : V →+ V →+ F) (Λ : AddSubgroup (AddChar F ℂ)) (x : V) : AddSubgroup V :=
  (perp Λ).comap (f x)

private theorem mem_ann {f : V →+ V →+ F} {Λ : AddSubgroup (AddChar F ℂ)} {x y : V} :
    y ∈ ann f Λ x ↔ f x y ∈ perp Λ := Iff.rfl

variable [Finite V] [Finite F]

/-- **Counting with characters.** For a biadditive map `f : V × V → F` of finite abelian groups
and a subgroup `Λ` of characters of `F`, if `(rad f φ).index ≤ K` for every `φ ∈ Λ`, then `|V|²`
is at most `K` times the number of pairs `(x,y)` with `f x y ∈ Λ^⊥`. -/
private theorem card_mul_card_le (f : V →+ V →+ F) (Λ : AddSubgroup (AddChar F ℂ)) {K : ℕ}
    (hk : ∀ φ ∈ Λ, (rad f φ).index ≤ K) :
    Nat.card V * Nat.card V ≤ K * Nat.card {p : V × V // f p.1 p.2 ∈ perp Λ} := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite Λ
  -- the sum over `Λ` detects `Λ^⊥`
  have hsumΛ : ∀ z : F, ∑ φ : Λ, (φ : AddChar F ℂ) z =
      if z ∈ perp Λ then (Fintype.card Λ : ℂ) else 0 := by
    intro z
    have h1 := sum_eq_ite ((doubleDualEmb z : AddChar (AddChar F ℂ) ℂ).compAddMonoidHom Λ.subtype)
    simp only [compAddMonoidHom_apply, AddSubgroup.coe_subtype, doubleDualEmb_apply] at h1
    rw [h1]
    congr 1
    refine propext ⟨fun h φ hφ => ?_, fun h => ?_⟩
    · have h2 := congrArg (fun ψ : AddChar Λ ℂ => ψ ⟨φ, hφ⟩) h
      simpa using h2
    · ext φ
      simpa using h φ.1 φ.2
  -- the sum over `V` detects the radical
  have hsumV : ∀ (φ : AddChar F ℂ) (x : V), ∑ y : V, φ (f x y) =
      if x ∈ rad f φ then (Fintype.card V : ℂ) else 0 := by
    intro φ x
    have h1 := sum_eq_ite (φ.compAddMonoidHom (f x))
    simp only [compAddMonoidHom_apply] at h1
    rw [h1]
    congr 1
    refine propext ⟨fun h y => ?_, fun h => ?_⟩
    · have h2 := congrArg (fun ψ : AddChar V ℂ => ψ y) h
      simpa using h2
    · ext y
      simpa using h y
  set N := (Finset.univ.filter fun p : V × V => f p.1 p.2 ∈ perp Λ).card
  have key : (Fintype.card Λ : ℂ) * (N : ℂ) = ∑ φ : Λ, (Fintype.card V : ℂ) *
      ((Finset.univ.filter fun x : V => x ∈ rad f (φ : AddChar F ℂ)).card : ℂ) := by
    have e1 : ∑ x : V, ∑ y : V, ∑ φ : Λ, (φ : AddChar F ℂ) (f x y) =
        (Fintype.card Λ : ℂ) * (N : ℂ) := by
      simp only [hsumΛ]
      rw [← Fintype.sum_prod_type' (f := fun x y => if f x y ∈ perp Λ then
        (Fintype.card Λ : ℂ) else 0), Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have e2 : ∑ x : V, ∑ y : V, ∑ φ : Λ, (φ : AddChar F ℂ) (f x y) =
        ∑ φ : Λ, (Fintype.card V : ℂ) *
          ((Finset.univ.filter fun x : V => x ∈ rad f (φ : AddChar F ℂ)).card : ℂ) := by
      calc ∑ x : V, ∑ y : V, ∑ φ : Λ, (φ : AddChar F ℂ) (f x y)
          = ∑ x : V, ∑ φ : Λ, ∑ y : V, (φ : AddChar F ℂ) (f x y) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ φ : Λ, ∑ x : V, ∑ y : V, (φ : AddChar F ℂ) (f x y) := Finset.sum_comm
        _ = ∑ φ : Λ, ∑ x : V,
            (if x ∈ rad f (φ : AddChar F ℂ) then (Fintype.card V : ℂ) else 0) := by
            simp only [hsumV]
        _ = _ := by
            refine Finset.sum_congr rfl fun φ _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
    rw [← e1, e2]
  -- back to natural numbers
  have key' : Fintype.card Λ * N = ∑ φ : Λ, Fintype.card V *
      (Finset.univ.filter fun x : V => x ∈ rad f (φ : AddChar F ℂ)).card := by
    exact_mod_cast key
  have hr : ∀ φ : Λ, (Finset.univ.filter fun x : V => x ∈ rad f (φ : AddChar F ℂ)).card *
      (rad f (φ : AddChar F ℂ)).index = Fintype.card V := fun φ => by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      AddSubgroup.card_mul_index]
  have hΛ : 0 < Fintype.card Λ := Fintype.card_pos
  have h1 : Fintype.card Λ * (Fintype.card V * Fintype.card V) ≤ Fintype.card Λ * (K * N) := by
    calc Fintype.card Λ * (Fintype.card V * Fintype.card V)
        = ∑ _φ : Λ, Fintype.card V * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ φ : Λ, Fintype.card V *
          ((Finset.univ.filter fun x : V => x ∈ rad f (φ : AddChar F ℂ)).card * K) := by
          refine Finset.sum_le_sum fun φ _ => Nat.mul_le_mul_left _ ?_
          rw [← hr φ]
          exact Nat.mul_le_mul_left _ (hk φ.1 φ.2)
      _ = K * (Fintype.card Λ * N) := by
          rw [key', Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ => ?_
          ring
      _ = Fintype.card Λ * (K * N) := by ring
  have h2 := Nat.le_of_mul_le_mul_left h1 hΛ
  have hNc : Nat.card {p : V × V // f p.1 p.2 ∈ perp Λ} = N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hNc, Nat.card_eq_fintype_card]
  exact h2

section Sums

variable {X : Type*} [AddGroup X]

/-- The set of the sums of `j` elements of `S`; for `j = 0` it is `{0}`. -/
private def sumSet (S : Set X) : ℕ → Set X
  | 0 => {0}
  | j + 1 => {x | ∃ y ∈ sumSet S j, ∃ z ∈ S, x = y + z}

omit [Finite V] [Finite F] in
private theorem add_mem_sumSet_succ {S : Set X} {j : ℕ} {y z : X} (hy : y ∈ sumSet S j)
    (hz : z ∈ S) :
    y + z ∈ sumSet S (j + 1) :=
  (⟨y, hy, z, hz, rfl⟩ : ∃ v ∈ sumSet S j, ∃ w ∈ S, y + z = v + w)

omit [Finite V] [Finite F] in
private theorem add_mem_sumSet {S : Set X} {i j : ℕ} {x y : X} (hx : x ∈ sumSet S i)
    (hy : y ∈ sumSet S j) : x + y ∈ sumSet S (i + j) := by
  induction j generalizing y with
  | zero =>
    rw [show y = 0 from hy, add_zero x]
    exact hx
  | succ j ih =>
    obtain ⟨u, hu, z, hz, rfl⟩ := hy
    rw [← add_assoc x u z]
    exact add_mem_sumSet_succ (ih hu) hz

omit [Finite V] [Finite F] in
private theorem exists_mem_sumSet {S : Set X} (hneg : ∀ x ∈ S, -x ∈ S) {x : X}
    (hx : x ∈ AddSubgroup.closure S) : ∃ j, x ∈ sumSet S j := by
  have hone : ∀ z ∈ S, z ∈ sumSet S 1 := fun z hz => by
    have h := add_mem_sumSet_succ (S := S) (j := 0) (y := 0) rfl hz
    rwa [zero_add z] at h
  let U : AddSubgroup X :=
    { carrier := {x | ∃ j, x ∈ sumSet S j}
      add_mem' := by
        rintro x y ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨i + j, add_mem_sumSet hi hj⟩
      zero_mem' := ⟨0, rfl⟩
      neg_mem' := by
        rintro x ⟨j, hj⟩
        change ∃ i, -x ∈ sumSet S i
        induction j generalizing x with
        | zero => exact ⟨0, by rw [show x = 0 from hj, neg_zero]; rfl⟩
        | succ j ih =>
          obtain ⟨y, hy, z, hz, rfl⟩ := hj
          obtain ⟨i, hi⟩ := ih hy
          exact ⟨1 + i, by rw [neg_add_rev]; exact add_mem_sumSet (hone _ (hneg z hz)) hi⟩ }
  have hle : AddSubgroup.closure S ≤ U := (AddSubgroup.closure_le U).mpr fun z hz => ⟨1, hone z hz⟩
  exact hle hx

/-- Some element is a sum of `i` elements of `S` and not a sum of fewer elements of `S`. -/
private def AddExact (S : Set X) (i : ℕ) : Prop := ∃ x, x ∈ sumSet S i ∧ ∀ i' < i, x ∉ sumSet S i'

omit [Finite V] [Finite F] in
private theorem AddExact.pred {S : Set X} {i : ℕ} (h : AddExact S (i + 1)) : AddExact S i := by
  obtain ⟨_, ⟨y, hy, z, hz, rfl⟩, hmin⟩ := h
  exact ⟨y, hy, fun i' hi' hy' =>
    hmin (i' + 1) (Nat.succ_lt_succ hi') (add_mem_sumSet_succ hy' hz)⟩

omit [Finite V] [Finite F] in
private theorem AddExact.of_le {S : Set X} {k : ℕ} (h : AddExact S k) {i : ℕ} (hi : i ≤ k) :
    AddExact S i := by
  induction k with
  | zero =>
    rw [Nat.le_zero.mp hi]
    exact h
  | succ k ih =>
    by_cases hik : i = k + 1
    · rw [hik]
      exact h
    · exact ih h.pred (by omega)

omit [Finite V] [Finite F] in
/-- **Few summands.** Let `S` be a subset of a finite additive group `X`, closed under negation,
with `|X| ≤ n * |S|`. Then `AddExact S (3 * n)` fails. -/
private theorem not_addExact [Finite X] {S : Set X} (hneg : ∀ x ∈ S, -x ∈ S) {n : ℕ}
    (hn : Nat.card X ≤ n * Nat.card S) : ¬ AddExact S (3 * n) := by
  intro h
  have hex : ∀ i : Fin (n + 1), ∃ x, x ∈ sumSet S (3 * (i : ℕ)) ∧
      ∀ i' < 3 * (i : ℕ), x ∉ sumSet S i' := fun i => h.of_le (by
    have := i.2
    omega)
  choose y hy hmin using hex
  have hlt : ∀ (i k : Fin (n + 1)) (d d' : S), (i : ℕ) < k → y i + (d : X) ≠ y k + (d' : X) := by
    intro i k d d' hik he
    refine hmin k (3 * (i : ℕ) + 1 + 1) (by omega) ?_
    have h1 : y k = y i + (d : X) + -(d' : X) := by rw [he, add_neg_cancel_right]
    rw [h1]
    exact add_mem_sumSet_succ (add_mem_sumSet_succ (hy i) d.2) (hneg _ d'.2)
  have hinj : Function.Injective fun p : Fin (n + 1) × S => y p.1 + (p.2 : X) := by
    rintro ⟨i, d⟩ ⟨k, d'⟩ he
    have he' : y i + (d : X) = y k + (d' : X) := he
    rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
    · exact absurd he' (hlt i k d d' hik)
    · have h1 : i = k := Fin.ext hik
      subst h1
      exact Prod.ext rfl (Subtype.ext (add_left_cancel he'))
    · exact absurd he'.symm (hlt k i d' d hik)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin] at h1
  have h2 : 0 < Nat.card X := Nat.card_pos
  have h3 : 0 < Nat.card S := by
    rcases Nat.eq_zero_or_pos (Nat.card S) with h0 | h0
    · rw [h0, mul_zero] at hn
      omega
    · exact h0
  rw [add_mul, one_mul] at h1
  omega

end Sums

omit [Finite V] [Finite F] in
private theorem ann_neg (f : V →+ V →+ F) (Λ : AddSubgroup (AddChar F ℂ)) (x : V) :
    ann f Λ (-x) = ann f Λ x := by
  ext y
  rw [mem_ann, mem_ann, map_neg, AddMonoidHom.neg_apply]
  exact ⟨fun h => by simpa using neg_mem h, neg_mem⟩

omit [Finite V] [Finite F] in
private theorem ann_add_ge (f : V →+ V →+ F) (Λ : AddSubgroup (AddChar F ℂ)) (x x' : V) :
    ann f Λ x ⊓ ann f Λ x' ≤ ann f Λ (x + x') := fun y hy => by
  rw [mem_ann, map_add, AddMonoidHom.add_apply]
  exact add_mem hy.1 hy.2

/-- **Many elements with large annihilators.** Let `V` and `F` be finite. If `(rad f φ).index ≤ K`
for every `φ ∈ Λ`, then `|V|` is at most `2 * K` times the number of `x ∈ V` for which `ann f Λ x`
has index at most `2 * K`. -/
private theorem card_le_mul_card_good (f : V →+ V →+ F) (Λ : AddSubgroup (AddChar F ℂ)) {K : ℕ}
    (hk : ∀ φ ∈ Λ, (rad f φ).index ≤ K) :
    Nat.card V ≤ 2 * K * Nat.card {x : V // (ann f Λ x).index ≤ 2 * K} := by
  classical
  have := Fintype.ofFinite V
  have hN := card_mul_card_le f Λ hk
  have hsplit : Nat.card {p : V × V // f p.1 p.2 ∈ perp Λ} =
      ∑ x : V, Nat.card (ann f Λ x) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    rfl
  have hV : 0 < Nat.card V := Nat.card_pos
  have hterm : ∀ x : V, 2 * K * Nat.card (ann f Λ x) ≤
      if (ann f Λ x).index ≤ 2 * K then 2 * K * Nat.card V else Nat.card V := by
    intro x
    split_ifs with h
    · exact Nat.mul_le_mul_left _
        (Nat.card_le_card_of_injective (fun y : ann f Λ x => (y : V)) Subtype.val_injective)
    · have h1 := AddSubgroup.card_mul_index (ann f Λ x)
      calc 2 * K * Nat.card (ann f Λ x) ≤ (ann f Λ x).index * Nat.card (ann f Λ x) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = Nat.card V := by rw [mul_comm, h1]
  have hsum : ∑ x : V, (if (ann f Λ x).index ≤ 2 * K then 2 * K * Nat.card V else Nat.card V)
      ≤ 2 * K * Nat.card V * Nat.card {x : V // (ann f Λ x).index ≤ 2 * K} +
        Nat.card V * Nat.card V := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have e1 : (Finset.univ.filter fun x : V => (ann f Λ x).index ≤ 2 * K).card =
        Nat.card {x : V // (ann f Λ x).index ≤ 2 * K} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have e2 : (Finset.univ.filter fun x : V => ¬ (ann f Λ x).index ≤ 2 * K).card ≤
        Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_filter_le _ _
    rw [e1]
    nlinarith
  have h1 : 2 * (Nat.card V * Nat.card V) ≤
      2 * K * Nat.card V * Nat.card {x : V // (ann f Λ x).index ≤ 2 * K} +
        Nat.card V * Nat.card V := by
    calc 2 * (Nat.card V * Nat.card V) ≤ 2 * (K * ∑ x : V, Nat.card (ann f Λ x)) := by
          rw [← hsplit]
          exact Nat.mul_le_mul_left 2 hN
      _ = ∑ x : V, 2 * K * Nat.card (ann f Λ x) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ _ := (Finset.sum_le_sum fun x _ => hterm x).trans hsum
  have h2 : Nat.card V * Nat.card V ≤
      Nat.card V * (2 * K * Nat.card {x : V // (ann f Λ x).index ≤ 2 * K}) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hV

omit [Finite V] [Finite F] in
private theorem ann_zero (f : V →+ V →+ F) (Λ : AddSubgroup (AddChar F ℂ)) : ann f Λ 0 = ⊤ := by
  ext y
  simp only [mem_ann, map_zero, AddMonoidHom.zero_apply, zero_mem, AddSubgroup.mem_top]

omit [Finite F] in
private theorem index_ann_sumSet_le (f : V →+ V →+ F) (Λ : AddSubgroup (AddChar F ℂ)) {S : Set V}
    {n : ℕ} (hS : ∀ x ∈ S, (ann f Λ x).index ≤ n) (j : ℕ) :
    ∀ x ∈ sumSet S j, (ann f Λ x).index ≤ n ^ j := by
  induction j with
  | zero =>
    intro x hx
    rw [show x = 0 from hx, ann_zero, AddSubgroup.index_top, pow_zero]
  | succ j ih =>
    rintro _ ⟨y, hy, z, hz, rfl⟩
    calc (ann f Λ (y + z)).index ≤ (ann f Λ y ⊓ ann f Λ z).index :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
            (AddSubgroup.index_dvd_of_le (ann_add_ge f Λ y z))
      _ ≤ (ann f Λ y).index * (ann f Λ z).index := AddSubgroup.index_inf_le
      _ ≤ n ^ (j + 1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul (ih y hy) (hS z hz)

/-- The index bound in `exists_sub_perp`. -/
def countBound (K : ℕ) : ℕ :=
  2 * K * ((2 * K) ^ (3 * (2 * K))) ^ (2 * K) ^ (3 * (2 * K)) * K ^ (2 * K) ^ (3 * (2 * K))

/-- For an antisymmetric biadditive map `f : V × V → F` of finite abelian groups, a subgroup `Λ`
of characters of `F` and `K > 0`, if `(rad f φ).index ≤ K` for every `φ ∈ Λ`, then `f` takes
values in `Λ^⊥` on pairs from a subgroup of `V` of index at most `countBound K`. -/
theorem exists_sub_perp (f : V →+ V →+ F) (hf : ∀ x y, f x y = -f y x)
    (Λ : AddSubgroup (AddChar F ℂ)) {K : ℕ} (hK : 0 < K) (hk : ∀ φ ∈ Λ, (rad f φ).index ≤ K) :
    ∃ W : AddSubgroup V, W.index ≤ countBound K ∧ ∀ x ∈ W, ∀ y ∈ W, f x y ∈ perp Λ := by
  classical
  set n := 2 * K
  set l := n ^ (3 * n)
  have hn0 : 0 < n := by omega
  -- the elements with large annihilators and the subgroup they generate
  let S : Set V := {x | (ann f Λ x).index ≤ n}
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx => by
    change (ann f Λ (-x)).index ≤ n
    rw [ann_neg]
    exact hx
  have hS : Nat.card V ≤ n * Nat.card S := card_le_mul_card_good f Λ hk
  let V₀ := AddSubgroup.closure S
  have hV₀ : V₀.index ≤ n := by
    have h1 : Nat.card S ≤ Nat.card V₀ := Nat.card_le_card_of_injective
      (fun x : S => (⟨x, AddSubgroup.subset_closure x.2⟩ : V₀)) fun a b h =>
        Subtype.ext (congrArg (fun u : V₀ => (u : V)) h)
    have h2 := AddSubgroup.card_mul_index V₀
    have h3 : 0 < Nat.card V₀ := Nat.card_pos
    refine Nat.le_of_mul_le_mul_left ?_ h3
    rw [h2]
    exact hS.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ h1)
  have hl₀ : ∀ x ∈ V₀, (ann f Λ x).index ≤ l := by
    intro x hx
    have hex := exists_mem_sumSet hneg hx
    have h5 := Nat.find_spec hex
    have h6 : AddExact S (Nat.find hex) := ⟨x, h5, fun i hi => Nat.find_min hex hi⟩
    have h7 : Nat.find hex ≤ 3 * n := by
      by_contra h
      exact not_addExact hneg hS (h6.of_le (Nat.le_of_lt (Nat.not_le.mp h)))
    exact (index_ann_sumSet_le f Λ (fun y hy => hy) _ x h5).trans
      (Nat.pow_le_pow_right hn0 h7)
  -- the images of the maps `f x` on `V₀`, modulo `Λ^⊥`
  let img : V → AddSubgroup (F ⧸ perp Λ) := fun x =>
    ((QuotientAddGroup.mk' (perp Λ)).comp ((f x).comp V₀.subtype)).range
  have himg : ∀ x ∈ V₀, Nat.card (img x) ≤ l := by
    intro x hx
    have h1 : ((QuotientAddGroup.mk' (perp Λ)).comp ((f x).comp V₀.subtype)).ker =
        (ann f Λ x).addSubgroupOf V₀ := by
      ext y
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
      exact QuotientAddGroup.eq_zero_iff _
    change Nat.card (AddMonoidHom.range _) ≤ l
    rw [← AddSubgroup.index_ker, h1]
    refine le_trans ?_ (hl₀ x hx)
    refine (AddSubgroup.relIndex_le_of_le_right le_top ?_).trans
      (AddSubgroup.relIndex_top_right _).le
    rw [AddSubgroup.relIndex_top_right]
    exact AddSubgroup.index_ne_zero_of_finite
  -- an element with the largest image
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x : V₀ => Nat.card (img x)
  have : Fintype (img (x₀ : V)) := Fintype.ofFinite _
  have hrep : ∀ z : img x₀, ∃ y : V₀, (QuotientAddGroup.mk (f x₀ y) : F ⧸ perp Λ) = z :=
    fun z => by
      obtain ⟨y, hy⟩ := z.2
      exact ⟨y, hy⟩
  choose r hr using hrep
  let C : AddSubgroup V := V₀ ⊓ ⨅ z : img x₀, ann f Λ (r z)
  have hCi : C.index ≤ n * l ^ l := by
    refine AddSubgroup.index_inf_le.trans (Nat.mul_le_mul hV₀ ?_)
    refine (AddSubgroup.index_iInf_le _).trans ?_
    calc ∏ z : img x₀, (ann f Λ (r z)).index ≤ ∏ _z : img x₀, l :=
          Finset.prod_le_prod fun z _ => hl₀ _ (r z).2
      _ = l ^ Nat.card (img x₀) := by rw [Finset.prod_const, Finset.card_univ,
          Nat.card_eq_fintype_card]
      _ ≤ l ^ l := Nat.pow_le_pow_right (Nat.pow_pos hn0) (himg _ x₀.2)
  have hC : ∀ c ∈ C, ∀ y ∈ V₀, (QuotientAddGroup.mk (f c y) : F ⧸ perp Λ) ∈ img x₀ := by
    intro c hc y hy
    have hcV : c ∈ V₀ := hc.1
    have hcr : ∀ z : img x₀, f c (r z) ∈ perp Λ := fun z => by
      have h1 : c ∈ ann f Λ (r z) := AddSubgroup.mem_iInf.mp hc.2 z
      rw [mem_ann, hf] at h1
      simpa using neg_mem h1
    -- the image of `x₀ + c` contains that of `x₀`, so they are equal
    have hle : img x₀ ≤ img (x₀ + c) := by
      intro z hz
      refine ⟨r ⟨z, hz⟩, ?_⟩
      change (QuotientAddGroup.mk (f (x₀ + c) (r ⟨z, hz⟩)) : F ⧸ perp Λ) = z
      rw [map_add, AddMonoidHom.add_apply, QuotientAddGroup.mk_add,
        (QuotientAddGroup.eq_zero_iff _).mpr (hcr ⟨z, hz⟩), add_zero, hr]
    have heq : img x₀ = img (x₀ + c) := AddSubgroup.eq_of_le_of_card_ge hle
      (hx₀ ⟨x₀ + c, add_mem x₀.2 hcV⟩)
    have h1 : (QuotientAddGroup.mk (f (x₀ + c) y) : F ⧸ perp Λ) ∈ img x₀ := by
      rw [heq]
      exact ⟨⟨y, hy⟩, rfl⟩
    have h2 : (QuotientAddGroup.mk (f x₀ y) : F ⧸ perp Λ) ∈ img x₀ := ⟨⟨y, hy⟩, rfl⟩
    have h3 := sub_mem h1 h2
    rwa [map_add, AddMonoidHom.add_apply, QuotientAddGroup.mk_add, add_sub_cancel_left] at h3
  -- separating characters for the nonzero elements of the image
  have hsep : ∀ z : img x₀, ∃ φ ∈ Λ,
      (z : F ⧸ perp Λ) ≠ 0 → φ (Quotient.out (z : F ⧸ perp Λ)) ≠ 1 := by
    intro z
    by_cases hz : (z : F ⧸ perp Λ) = 0
    · exact ⟨0, zero_mem _, fun h => absurd hz h⟩
    · have h1 : Quotient.out (z : F ⧸ perp Λ) ∉ perp Λ := fun h => hz (by
        rw [← QuotientAddGroup.out_eq' (z : F ⧸ perp Λ)]
        exact (QuotientAddGroup.eq_zero_iff _).mpr h)
      rw [mem_perp] at h1
      push Not at h1
      obtain ⟨φ, hφ, h2⟩ := h1
      exact ⟨φ, hφ, fun _ => h2⟩
  choose φ hφΛ hφ using hsep
  refine ⟨C ⊓ ⨅ z : img x₀, rad f (φ z), ?_, ?_⟩
  · refine AddSubgroup.index_inf_le.trans ?_
    calc C.index * (⨅ z : img x₀, rad f (φ z)).index
        ≤ n * l ^ l * K ^ l := by
          refine Nat.mul_le_mul hCi ?_
          refine (AddSubgroup.index_iInf_le _).trans ?_
          calc ∏ z : img x₀, (rad f (φ z)).index ≤ ∏ _z : img x₀, K :=
                Finset.prod_le_prod fun z _ => hk _ (hφΛ z)
            _ = K ^ Nat.card (img x₀) := by rw [Finset.prod_const, Finset.card_univ,
                Nat.card_eq_fintype_card]
            _ ≤ K ^ l := Nat.pow_le_pow_right hK (himg _ x₀.2)
      _ = countBound K := rfl
  · intro x hx y hy
    have hxC : x ∈ C := hx.1
    have hyV : y ∈ V₀ := hy.1.1
    have hz := hC x hxC y hyV
    by_contra hne
    let z : img x₀ := ⟨QuotientAddGroup.mk (f x y), hz⟩
    have hz0 : (z : F ⧸ perp Λ) ≠ 0 := fun h => hne ((QuotientAddGroup.eq_zero_iff _).mp h)
    have h1 := hφ z hz0
    have h2 : (φ z) (f x y) = 1 := (AddSubgroup.mem_iInf.mp hx.2 z) y
    -- the representative and `f x y` differ by an element of `Λ^⊥`
    have h3 : -(f x y) + Quotient.out (z : F ⧸ perp Λ) ∈ perp Λ := by
      have h4 : (QuotientAddGroup.mk (Quotient.out (z : F ⧸ perp Λ)) : F ⧸ perp Λ) =
          QuotientAddGroup.mk (f x y) := QuotientAddGroup.out_eq' _
      exact (QuotientAddGroup.eq.mp h4.symm)
    have h5 := h3 (φ z) (hφΛ z)
    rw [map_add_eq_mul, map_neg_eq_inv, h2, inv_one, one_mul] at h5
    exact h1 h5

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CharacterCounting

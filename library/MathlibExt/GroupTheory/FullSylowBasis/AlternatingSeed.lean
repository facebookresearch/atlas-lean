/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FullSylowBasis.FiniteStage
public import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.FinCases

/-!
# A nonsolvable seed for the tower

In the wreath product of the symmetric group on five letters by a group of order two,
put a three-cycle and a five-cycle in different coordinates. The swap brings them into
one coordinate, where two commutator identities obstruct solvability.
-/

namespace FullSylowBasis

open Nat (Primes)
open Subgroup RegularWreathProduct
open scoped commutatorElement

private abbrev C := Multiplicative (ZMod 2)
private abbrev D := Equiv.Perm (Fin 5)
private abbrev W := D ≀ᵣ C

private def a : D := Equiv.swap 0 1 * Equiv.swap 1 2
private def b : D := a * Equiv.swap 2 3 * Equiv.swap 3 4

private lemma relations : a ^ 3 = 1 ∧ b ^ 5 = 1 ∧
    ⁅b * b, b * a * b * a⁆ = a ∧ ⁅a, a * b * a * b⁆ = b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> decide +kernel

private def axis (i : C) : Subgroup D := if i = 1 then zpowers a else zpowers b

private def envelope (r : Primes) : Subgroup W where
  carrier := {x | ((r : ℕ) = 2 → x.right = 1 ∧ ∀ i, x.left i ∈ axis i) ∧
    ((r : ℕ) = 3 → ∀ i, x.left i ∈ zpowers b) ∧
    ((r : ℕ) = 5 → ∀ i, x.left i ∈ zpowers a)}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hx', hx''⟩ ⟨hy, hy', hy''⟩
    refine ⟨fun h => ⟨by simp [(hx h).1, (hy h).1], fun i => ?_⟩,
      fun h i => mul_mem (hx' h i) (hy' h _), fun h i => mul_mem (hx'' h i) (hy'' h _)⟩
    simpa [(hx h).1] using (axis i).mul_mem ((hx h).2 i) ((hy h).2 i)
  inv_mem' := by
    rintro x ⟨hx, hx', hx''⟩
    refine ⟨fun h => ⟨by simp [(hx h).1], fun i => ?_⟩,
      fun h i => inv_mem (hx' h _), fun h i => inv_mem (hx'' h _)⟩
    simpa [(hx h).1] using (axis i).inv_mem ((hx h).2 i)

private lemma free (r : Primes) (x : W) (hx : x ∈ envelope r) (h : x ^ (r : ℕ) = 1) :
    x = 1 := by
  have hr : x.right = 1 := by
    by_cases he : (r : ℕ) = 2
    · exact (hx.1 he).1
    · apply cyclic_eq_one (p := ⟨2, by decide⟩) (q := r) (fun e => he (congrArg Subtype.val e.symm))
      exact (map_pow rightHom x (r : ℕ)).symm.trans (by rw [h, map_one])
  refine RegularWreathProduct.ext (funext fun i => ?_) hr
  change x.left i = 1
  by_contra hn
  have ho : orderOf (x.left i) = (r : ℕ) := by
    have hd := orderOf_dvd_of_pow_eq_one ((base_pow hr (r : ℕ) i).symm.trans
      (by rw [h]; rfl))
    exact ((Nat.dvd_prime r.property).mp hd).resolve_left (mt orderOf_eq_one_iff.mp hn)
  have hd : (r : ℕ) ∣ 120 := by
    have ht := orderOf_dvd_natCard (x.left i)
    rw [ho, Nat.card_perm, Nat.card_fin] at ht
    exact ht
  have hf : (r : ℕ) = 2 ∨ (r : ℕ) = 3 ∨ (r : ℕ) = 5 := by
    rw [show 120 = 2 ^ 3 * (3 * 5) by decide, r.property.dvd_mul, r.property.dvd_mul] at hd
    exact hd.imp ((Nat.prime_dvd_prime_iff_eq r.property (by decide : Nat.Prime 2)).mp ∘
      r.property.dvd_of_dvd_pow) (Or.imp
        (Nat.prime_dvd_prime_iff_eq r.property (by decide : Nat.Prime 3)).mp
        (Nat.prime_dvd_prime_iff_eq r.property (by decide : Nat.Prime 5)).mp)
  have ha (hi : x.left i ∈ zpowers a) : (r : ℕ) ∣ 3 :=
    ho ▸ (orderOf_dvd_of_mem_zpowers hi).trans (orderOf_dvd_of_pow_eq_one relations.1)
  have hb (hi : x.left i ∈ zpowers b) : (r : ℕ) ∣ 5 :=
    ho ▸ (orderOf_dvd_of_mem_zpowers hi).trans (orderOf_dvd_of_pow_eq_one relations.2.1)
  rcases hf with h2 | h3 | h5
  · have hi := (hx.1 h2).2 i
    unfold axis at hi
    split at hi
    · exact (by decide : ¬ (2 : ℕ) ∣ 3) (h2 ▸ ha hi)
    · exact (by decide : ¬ (2 : ℕ) ∣ 5) (h2 ▸ hb hi)
  · exact (by decide : ¬ (3 : ℕ) ∣ 5) (h3 ▸ hb (hx.2.1 h3 i))
  · exact (by decide : ¬ (5 : ℕ) ∣ 3) (h5 ▸ ha (hx.2.2 h5 i))

private def seed : Stage where
  G := W
  avoid := envelope
  free := free

private def entry (i : C) : D →* W where
  toFun d := ⟨fun j => if j = i then d else 1, 1⟩
  map_one' := by ext <;> simp
  map_mul' d e := by ext <;> simp; split <;> simp

private def generated : Subgroup W := ⨆ p, seed.mark p

private lemma first_mem : entry 1 a ∈ generated := by
  apply (le_iSup seed.mark (⟨3, by decide⟩ : Primes))
  refine Stage.mem_mark.mpr fun r hr => ⟨fun _ => ⟨rfl, fun i => ?_⟩,
    fun h => (hr (Subtype.ext h)).elim, fun _ i => ?_⟩
  · by_cases hi : i = 1 <;> simp [entry, axis, hi, mem_zpowers]
  · by_cases hi : i = 1 <;> simp [entry, hi, mem_zpowers]

private lemma second_mem : entry 1 b ∈ generated := by
  obtain ⟨s, hs⟩ := exists_ne (1 : C)
  have ht : (inl s : W) ∈ generated := by
    apply (le_iSup seed.mark (⟨2, by decide⟩ : Primes))
    refine Stage.mem_mark.mpr fun r hr => ⟨fun h => (hr (Subtype.ext h)).elim, ?_, ?_⟩ <;>
      simp
  have hb : entry s b ∈ generated := by
    apply (le_iSup seed.mark (⟨5, by decide⟩ : Primes))
    refine Stage.mem_mark.mpr fun r hr => ⟨fun _ => ⟨rfl, fun i => ?_⟩,
      fun _ i => ?_, fun h => (hr (Subtype.ext h)).elim⟩
    · by_cases hi : i = s <;> simp [entry, axis, hi, hs, mem_zpowers]
    · by_cases hi : i = s <;> simp [entry, hi, mem_zpowers]
  have he : (inl s : W) * entry 1 b = entry s b * inl s := by
    ext i <;> simp [entry, inv_mul_eq_iff_eq_mul]
  exact (generated.mul_mem_cancel_left ht).mp (he.symm ▸ generated.mul_mem hb ht)

/-- There is a finite stage whose marks generate a nonsolvable subgroup. -/
public theorem exists_nonsolvable_seed :
    ∃ A : Stage, ¬ Group.IsSolvable (⨆ p, A.mark p : Subgroup A.G) := by
  refine ⟨seed, ?_⟩
  change ¬ Group.IsSolvable generated
  intro h
  let x : generated := ⟨entry 1 a, first_mem⟩
  let y : generated := ⟨entry 1 b, second_mem⟩
  have hx : ⁅y * y, y * x * y * x⁆ = x := by
    apply Subtype.ext
    simpa [x, y, commutatorElement_def] using congrArg (entry 1) relations.2.2.1
  have hy : ⁅x, x * y * x * y⁆ = y := by
    apply Subtype.ext
    simpa [x, y, commutatorElement_def] using congrArg (entry 1) relations.2.2.2
  have hd (n : ℕ) : x ∈ Subgroup.derivedSeries generated n ∧
      y ∈ Subgroup.derivedSeries generated n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨u, v⟩ := ih
      constructor
      · rw [← hx]
        exact commutator_mem_commutator (mul_mem v v) (mul_mem (mul_mem (mul_mem v u) v) u)
      · rw [← hy]
        exact commutator_mem_commutator u (mul_mem (mul_mem (mul_mem u v) u) v)
  obtain ⟨n, hn⟩ := h.solvable
  have he : x = 1 := mem_bot.mp (hn ▸ (hd n).1)
  have he' := congrArg (fun z : generated => z.val.left 1 0) he
  have hne : a 0 ≠ 0 := by decide
  exact hne (by simpa [x, entry] using he')

end FullSylowBasis

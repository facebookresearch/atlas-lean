/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Distinguishing cyclotomic Frobenius actions by their cycles
-/

namespace CyclotomicCycleTypes

private abbrev move {m : ℕ} :=
  MulAction.toPermHom (ZMod m)ˣ (ZMod m)

private def moved {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) : ℕ :=
  (Finset.univ.filter (fun x : ZMod m => u.val * x ≠ x)).card

private lemma sum_eq {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) :
    (move u).cycleType.sum = moved u :=
  (move u).sum_cycleType

private abbrev detects (m : ℕ) [NeZero m] :=
  Function.Injective (fun u : (ZMod m)ˣ => (move u).cycleType)

private lemma sufficient {m : ℕ} [NeZero m]
    (h : ∀ u v : (ZMod m)ˣ, moved u = moved v → u = v) : detects m := by
  intro u v e
  apply h; simpa only [← sum_eq] using congrArg Multiset.sum e

private lemma square {m : ℕ} [NeZero m] (h : detects m) (u : (ZMod m)ˣ) : u ^ 2 = 1 := by
  have e : u⁻¹ = u :=
    h (by change (move u⁻¹).cycleType = _; rw [map_inv, Equiv.Perm.cycleType_inv])
  calc
    u ^ 2 = u⁻¹ * u := by rw [pow_two, e]
    _ = 1 := inv_mul_cancel _

private lemma desc {m d : ℕ} [NeZero m] (hd : d ∣ m) (h : detects m) (v : (ZMod d)ˣ) :
    v ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hd v
  rw [← map_pow, square h, map_one]

private lemma divides {m : ℕ} [NeZero m] (h : detects m) : m ∣ 24 := by
  obtain ⟨k, r, odd, eq⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne m)
  have d : r ∣ m := eq ▸ dvd_mul_left _ _
  have e := congrArg Units.val (desc d h (ZMod.unitOfCoprime 2 odd.coprime_two_left))
  have s : (4 : ZMod r) = 1 := by norm_num at e ⊢; exact e
  have t : r ∣ 3 :=
    (Nat.modEq_iff_dvd' (by decide : 1 ≤ 4)).mp
      ((ZMod.natCast_eq_natCast_iff 1 4 r).mp (by simpa using s.symm))
  have not16 : ¬16 ∣ m := by
    intro f
    have a := desc f h (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 16))
    exact (by decide : (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 16)) ^ 2 ≠ 1) a
  have bound : k ≤ 3 := by
    by_contra! f; apply not16; rw [eq]
    exact dvd_trans (Nat.pow_dvd_pow 2 (show 4 ≤ k by omega)) (dvd_mul_right ..)
  rw [eq]; exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 bound) t

private lemma same {m : ℕ} [NeZero m] (u v : (ZMod m)ˣ) (a : u ^ 2 = 1) (b : v ^ 2 = 1)
    (e : moved u = moved v) : (move u).cycleType = (move v).cycleType := by
  have rep (x : (ZMod m)ˣ) (h : x ^ 2 = 1) :=
    Equiv.Perm.cycleType_of_pow_prime_eq_one (σ := move x) (p := 2)
      (by rw [← map_pow, h, map_one])
  have z := (sum_eq u).trans (e.trans (sum_eq v).symm); rw [rep u a, rep v b] at z ⊢
  simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at z; congr 1; omega

private lemma fails {m : ℕ} [NeZero m] (a b : (ZMod m)ˣ)
    (h : a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ moved a = moved b ∧ a ≠ b) : ¬detects m := by
  intro d
  exact h.2.2.2 (d (same a b h.1 h.2.1 h.2.2.1))

private lemma bad8 : ¬detects 8 :=
  fails (ZMod.unitOfCoprime 3 (by decide)) (ZMod.unitOfCoprime 7 (by decide))
    (by decide +kernel)

private lemma bad24 : ¬detects 24 :=
  fails (ZMod.unitOfCoprime 19 (by decide)) (ZMod.unitOfCoprime 7 (by decide))
    (by decide +kernel)

private def movedVal {m : ℕ} [NeZero m] (a : ZMod m) :=
  (Finset.univ.filter (fun x : ZMod m => a * x ≠ x)).card

private lemma byResidue {m : ℕ} [NeZero m]
    (h :
      ∀ a b : ZMod m,
        a.val.Coprime m → b.val.Coprime m → movedVal a = movedVal b → a = b) :
    detects m := by
  apply sufficient; intro u v eq
  exact
    Units.ext
      (h u v (ZMod.unitsEquivCoprime u).property (ZMod.unitsEquivCoprime v).property eq)

private lemma ok1 : detects 1 := by apply byResidue (m := 1); decide +kernel

private lemma ok2 : detects 2 := by apply byResidue (m := 2); decide +kernel

private lemma ok3 : detects 3 := by apply byResidue (m := 3); decide +kernel

private lemma ok4 : detects 4 := by apply byResidue (m := 4); decide +kernel

private lemma ok6 : detects 6 := by apply byResidue (m := 6); decide +kernel

private lemma ok12 : detects 12 := by apply byResidue (m := 12); decide +kernel

private lemma good (m : ℕ) [NeZero m] : detects m ↔ m ∣ 12 := by
  constructor
  · intro h; have d := divides h; have z := Nat.le_of_dvd (by decide : 0 < 24) d
    interval_cases m <;>
      first
      | decide
      | contradiction
      | exact (bad8 h).elim
      | exact (bad24 h).elim
  · intro h; have z := Nat.le_of_dvd (by decide : 0 < 12) h
    interval_cases m <;>
      first
      | exact ok1
      | exact ok2
      | exact ok3
      | exact ok4
      | exact ok6
      | exact ok12
      | norm_num at h

/-- **When cyclotomic cycle lengths distinguish residues.**
For a positive modulus $m$, a unit $a$ acts on the exponents of the roots of
$X^m-1$ by $x\mapsto ax\pmod m$. Its cycle lengths distinguish all units if
and only if $m$ divides $12$. Fixed points can be omitted from the multiset:
their number is $m$ minus the sum of the other lengths. Modulo $12$ the
units $1,5,7,11$ fix $12,4,6,2$ exponents, respectively. Modulo $10$ the
units $3$ and $7$ are inverses and have identical cycle lengths.

Source: P. Stevenhagen and H. W. Lenstra, Jr., [Chebotarëv and his density theorem](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/art.pdf#page=7),
pp. 32–34. The article’s examples have moduli $12$ and $10$. The
classification of the moduli is derived here. -/
public theorem moduli_determined_by_cyclotomic_frobenius_cycle_types :
    (∀ (m : ℕ) [NeZero m],
        Function.Injective
            (fun u : (ZMod m)ˣ => (MulAction.toPermHom (ZMod m)ˣ (ZMod m) u).cycleType) ↔
          m ∣ 12) ∧
      ([1, 5, 7, 11].map
            (fun a : ZMod 12 =>
              (Finset.univ.filter (fun x : ZMod 12 => a * x = x)).card) =
          [12, 4, 6, 2]) ∧
        (MulAction.toPermHom (ZMod 10)ˣ (ZMod 10)
              (ZMod.unitOfCoprime 3 (by decide))).cycleType =
          (MulAction.toPermHom (ZMod 10)ˣ (ZMod 10)
              (ZMod.unitOfCoprime 7 (by decide))).cycleType := by
  refine ⟨fun m _ => good m, by decide +kernel, ?_⟩
  let a := ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 10)
  change (move a).cycleType = _
  rw [show ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 10) = a⁻¹ by
      apply eq_inv_of_mul_eq_one_left; decide +kernel,
    map_inv, Equiv.Perm.cycleType_inv]


end CyclotomicCycleTypes

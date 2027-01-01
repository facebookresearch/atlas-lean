/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.Stacking
import Mathlib.Data.Nat.Find

/-!
# Taking a root without changing syllable parity

Use the least positive period of the syllable sequence tagged with the factor parity. It divides
the word length. Its block product is a root of the full word, and no smaller positive even gap
is a period of this root.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Function Monoid.Coprod

private theorem least_period {X : Type*} {f : ℕ → X} {n : ℕ} (hg : Periodic f n) (hn : 0 < n) :
    ∃ r, 0 < r ∧ Periodic f r ∧ r ∣ n ∧ ∀ d, 0 < d → Periodic f d → r ≤ d := by
  classical
  have ex : ∃ p, 0 < p ∧ Periodic f p := ⟨n, hn, hg⟩
  let r := Nat.find ex
  have hr : 0 < r ∧ Periodic f r := Nat.find_spec ex
  have hmin (d : ℕ) (hd : 0 < d) (hfd : Periodic f d) : r ≤ d := Nat.find_min' ex ⟨hd, hfd⟩
  have hrem : Periodic f (n % r) := by
    intro i
    calc f (i + n % r) = f (i + n % r + (n / r) * r) := (hr.2.nat_mul _ _).symm
      _ = f (i + n) := by rw [add_assoc, Nat.mul_comm (n / r) r, Nat.mod_add_div]
      _ = f i := hg i
  have hz : n % r = 0 := by
    by_contra h
    exact (Nat.mod_lt _ hr.1).not_ge (hmin _ (Nat.pos_of_ne_zero h) hrem)
  exact ⟨r, hr.1, hr.2, Nat.dvd_of_mod_eq_zero hz, hmin⟩

private theorem block_append {G : Type*} [Monoid G] (f : ℕ → G) (k l : ℕ) :
    ((List.range (k + l)).map f).prod =
      ((List.range k).map f).prod * ((List.range l).map fun j ↦ f (k + j)).prod := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ, List.prod_range_succ, List.prod_range_succ (fun j ↦ f (k + j)), ih, mul_assoc]

private theorem block_power {G : Type*} [Monoid G] {f : ℕ → G} {r : ℕ} (h : Periodic f r) (k : ℕ) :
    ((List.range (k * r)).map f).prod = ((List.range r).map f).prod ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : (fun j ↦ f (k * r + j)) = f := funext fun j ↦ (Nat.add_comm _ _ ▸ h.nat_mul k j)
    rw [Nat.succ_mul, block_append, ih, eq, pow_succ]

/-- An even alternating word is a positive power of a block with least positive even period. -/
public theorem alternating_root {A : Type*} [Group A] {g : ℕ → A} {n : ℕ}
    (hg : Periodic g n) (hn : 0 < n) (he : n % 2 = 0) :
    ∃ r k, 0 < r ∧ 0 < k ∧ n = k * r ∧ r % 2 = 0 ∧ Periodic g r ∧
      (∀ d, 0 < d → d < r → d % 2 = 0 → ¬ Periodic g d) ∧
      alternatingPrefix g n = (alternatingPrefix g r) ^ k := by
  let f (i : ℕ) := (i % 2, g i)
  have tagged (d : ℕ) (hd : d % 2 = 0) (hgd : Periodic g d) : Periodic f d := by
    intro i
    exact Prod.ext (by change (i + d) % 2 = i % 2; omega) (hgd i)
  obtain ⟨r, hr, hfr, ⟨k, hk⟩, hmin⟩ := least_period (tagged n he hg) hn
  have hre : r % 2 = 0 := by simpa [f] using congrArg Prod.fst (hfr 0)
  have hgr : Periodic g r := fun i ↦ congrArg Prod.snd (hfr i)
  have hs : Periodic (fun i : ℕ ↦ atSlot i (g i)) r := by
    intro i
    simp only [atSlot, hgr i, show ((i + r : ℕ) : ℤ) % 2 = (i : ℤ) % 2 by omega]
  have heq : n = k * r := hk.trans (Nat.mul_comm _ _)
  have hkpos : 0 < k := by by_contra! h; simp_all
  exact ⟨r, k, hr, hkpos, heq, hre, hgr, fun d hd hlt he' hper ↦
    hlt.not_ge (hmin d hd (tagged d he' hper)), heq ▸ block_power hs k⟩

/-- A primitive cyclically alternating word in a group acting faithfully on the real line has
a relative stacking. Primitivity here is a property of the element of the actual free product,
not an extra assumption about its chosen sequence of syllables. -/
public theorem stacking_of_not_proper_power {A : Type*} [Group A] (ρ : A →* ℝ ≃o ℝ)
    (hρ : Injective ρ) {g : ℕ → A} {n : ℕ} (hg : Periodic g n) (hn : 0 < n) (he : n % 2 = 0)
    (ha : ∀ j, ρ (g j) ≠ 1) (hpow : ∀ (u : A ∗ A) (k : ℕ), 1 < k → alternatingPrefix g n ≠ u ^ k) :
    ∃ (σ : A ∗ A →* Lex (Fin (n * n) → ℝ) ≃o Lex (Fin (n * n) → ℝ)) (x : Lex (Fin (n * n) → ℝ)),
      σ (alternatingPrefix g n)⁻¹ x = x ∧
        Injective (fun i : Fin n ↦ σ (alternatingPrefix g i.val)⁻¹ x) := by
  obtain ⟨r, k, _, hk, hlen, _, _, hm, hroot⟩ := alternating_root hg hn he
  have hk₁ : k = 1 := by
    by_contra h
    exact hpow _ k (by omega) hroot
  have hnr : n = r := by simpa [hk₁] using hlen
  subst r
  exact relative_stacking ρ hρ hg he ha hm

end MathlibExt.GroupTheory.WiegoldNormalRank

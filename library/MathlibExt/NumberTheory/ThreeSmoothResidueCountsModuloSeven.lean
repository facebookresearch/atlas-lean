/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Nat.Log
import Mathlib

/-! # Three-smooth integers in the unit classes modulo seven -/

namespace MetaMathlibExt

open Finset Nat

private theorem exps {n : ℕ} : n ∈ Nat.smoothNumbers 4 ↔ ∃ a b : ℕ, 2 ^ a * 3 ^ b = n := by
  constructor
  · intro hn
    obtain ⟨⟨b, t⟩, he⟩ := (Nat.equivProdNatSmoothNumbers Nat.prime_three).surjective ⟨n, hn⟩
    obtain ⟨⟨a, u⟩, hf⟩ := (Nat.equivProdNatSmoothNumbers Nat.prime_two).surjective t
    have one (z : ℕ) (hz : z ∈ Nat.smoothNumbers 2) : z = 1 := by
      rw [show 2 = 1 + 1 by decide, Nat.smoothNumbers_succ (by decide : ¬Nat.Prime 1),
        Nat.smoothNumbers_one] at hz
      exact hz
    have UU := one _ u.prop
    have T : 2 ^ a * (u : ℕ) = (t : ℕ) := congrArg Subtype.val hf
    have N : 3 ^ b * (t : ℕ) = n := congrArg Subtype.val he
    exact ⟨a, b, by rw [← N, ← T, UU, mul_one, mul_comm]⟩
  · rintro ⟨a, b, rfl⟩
    apply Nat.mul_mem_smoothNumbers
    all_goals rw [Nat.mem_smoothNumbers']; intro p hp h
    · have := hp.dvd_of_dvd_pow h;
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this; omega
    · have := hp.dvd_of_dvd_pow h;
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this; omega

private theorem exp_unique {a b c d : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) :
    a = c ∧ b = d := by
  have f (i j p : ℕ) :
    (2 ^ i * 3 ^ j).factorization p =
      i * (2 : ℕ).factorization p + j * (3 : ℕ).factorization p := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow];
    rfl
  have A := congrArg (fun n : ℕ ↦ n.factorization 2) h
  have B := congrArg (fun n : ℕ ↦ n.factorization 3) h
  simp only [f, Nat.prime_two.factorization, Nat.prime_three.factorization,
    Finsupp.single_apply] at A B
  norm_num at A B; exact ⟨A, B⟩

private theorem residue (a b j : ℕ) (hj : j < 6) :
    (2 ^ a * 3 ^ b) % 7 = 3 ^ j % 7 ↔ b % 2 = j % 2 ∧ a % 3 = ((j + 6 - (b % 6)) % 6) / 2 := by
  have pw (m : ℕ) : (3 : ZMod 7) ^ m = 3 ^ (m % 6) := by
    conv_lhs =>
      rw [← Nat.mod_add_div m 6, pow_add, pow_mul, show (3 : ZMod 7) ^ 6 = 1 by decide,
        one_pow, mul_one]
  rw [← ZMod.natCast_eq_natCast_iff']; push_cast
  rw [show (2 : ZMod 7) = 3 ^ 2 by decide, ← pow_mul, ← pow_add, pw (2 * a + b), pw j]
  have inj : ∀ u v : Fin 6, (3 : ZMod 7) ^ u.val = 3 ^ v.val ↔ u = v := by decide +kernel
  rw [inj ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩, Fin.ext_iff]
  change (2 * a + b) % 6 = j % 6 ↔ _
  omega

private theorem number (A b j : ℕ) (hj : j < 6) :
    ((range (A + 1)).filter fun a ↦ (2 ^ a * 3 ^ b) % 7 = 3 ^ j % 7).card =
      if b % 2 = j % 2 then (A + 3 - ((j + 6 - b % 6) % 6) / 2) / 3 else 0 := by
  simp only [residue _ _ _ hj]; by_cases h : b % 2 = j % 2
  · simp only [h, true_and, ite_true]
    let k := ((j + 6 - b % 6) % 6) / 2
    have hk : k < 3 := by dsimp [k]; omega
    have e : (fun a : ℕ ↦ a % 3 = k) = (fun a ↦ a ≡ k [MOD 3]) := by
      funext a
      rw [Nat.ModEq, Nat.mod_eq_of_lt hk]
    change ((range (A + 1)).filter fun a ↦ a % 3 = k).card = (A + 3 - k) / 3
    have eq :
      ((range (A + 1)).filter fun a ↦ a % 3 = k) =
        ((range (A + 1)).filter fun a ↦ a ≡ k [MOD 3]) :=
      filter_congr (fun a _ ↦ Iff.of_eq (congrFun e a))
    rw [eq, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (by decide),
      Nat.mod_eq_of_lt hk]
    split_ifs <;> omega
  · simp [h]

private def box (X : ℕ) (P : ℕ → Prop) [DecidablePred P] : Finset (Σ _ : ℕ, ℕ) :=
  (range (Nat.log 3 X + 1)).sigma fun b ↦
    (range (Nat.log 2 (X / 3 ^ b) + 1)).filter fun a ↦ P (2 ^ a * 3 ^ b)

private theorem box_count (X : ℕ) (hX : 1 ≤ X) (P : ℕ → Prop) [DecidablePred P] :
    (box X P).card = ((Nat.smoothNumbersUpTo X 4).filter P).card := by
  apply Finset.card_bij (s := box X P) (fun (i : Σ _ : ℕ, ℕ) _ ↦ 2 ^ i.2 * 3 ^ i.1)
  · rintro ⟨b, a⟩ hi; obtain ⟨hb, ha⟩ := mem_sigma.mp hi; obtain ⟨ha, hp⟩ := mem_filter.mp ha
    have ble :=
      (Nat.le_log_iff_pow_le (by decide) (by omega : X ≠ 0)).mp
        (Nat.le_of_lt_succ (mem_range.mp hb))
    have hn := Nat.div_pos ble (by positivity)
    have ale :=
      (Nat.le_log_iff_pow_le (by decide) hn.ne').mp (Nat.le_of_lt_succ (mem_range.mp ha))
    exact
      mem_filter.mpr
        ⟨Nat.mem_smoothNumbersUpTo.mpr
            ⟨(Nat.le_div_iff_mul_le (by positivity)).mp ale, exps.mpr ⟨a, b, rfl⟩⟩,
          hp⟩
  · rintro ⟨b, a⟩ _ ⟨d, c⟩ _ h; obtain ⟨rfl, rfl⟩ := exp_unique h; rfl
  · intro n hn; obtain ⟨hh, hp⟩ := mem_filter.mp hn;
    obtain ⟨hle, sm⟩ := Nat.mem_smoothNumbersUpTo.mp hh
    obtain ⟨a, b, rfl⟩ := exps.mp sm
    have bl : 3 ^ b ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hle
    have bl' := Nat.le_log_of_pow_le (by decide : 1 < 3) bl
    have al :=
      Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.le_div_iff_mul_le (by positivity)).mpr hle)
    exact
      ⟨⟨b, a⟩,
        mem_sigma.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le bl'),
            mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le al), hp⟩⟩,
        rfl⟩

/-- **Three-smooth integers in the six unit classes modulo seven**

Write each positive three-smooth integer as $2^a3^b$. Since $2=3^2$ modulo seven and three
has order six, membership in class $3^j$ is equivalent to $2a+b=j$ modulo six. For integer
$X\ge 1$ and each $0\le b\le\lfloor\log_3 X\rfloor$ with the right parity, this selects
one of three classes of $a$. With
$A_b=\lfloor\log_2\lfloor X/3^b\rfloor\rfloor$ and $a_0=((j-b)\bmod6)/2$, that class
contributes $\lfloor(A_b+3-a_0)/3\rfloor$. At $X=10^6$ the six counts in ordinary residue
order are $26,25,22,25,22,22$, giving $\Psi(10^6,3)=142$.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=30),
§3.1, pp. 281–282, and §4.2, pp. 295–296. The finite residue formula and counts follow
from the exponent parametrization; no equidistribution estimate is used. -/
public theorem three_smooth_residue_counts_modulo_seven :
    let S (X : ℕ) := Nat.smoothNumbersUpTo X 4
    let c (X r : ℕ) := ((S X).filter fun n ↦ n % 7 = r).card
    (∀ X : ℕ,
        1 ≤ X →
          ∀ j : Fin 6,
            c X (3 ^ j.val % 7) =
              ∑ b ∈ range (Nat.log 3 X + 1),
                if b % 2 = j.val % 2 then
                  (Nat.log 2 (X / 3 ^ b) + 3 - ((j.val + 6 - b % 6) % 6) / 2) / 3
                else 0) ∧
      ((S 1000000).card, c 1000000 0, c 1000000 1, c 1000000 2, c 1000000 3, c 1000000 4,
          c 1000000 5, c 1000000 6) =
        (142, 0, 26, 25, 22, 25, 22, 22) := by
  intro S c
  have rule (X : ℕ) (h : 1 ≤ X) (j : Fin 6) :=
    (box_count X h (fun n ↦ n % 7 = 3 ^ j.val % 7)).symm
  constructor
  · intro X h j;
    rw [show c X (3 ^ j.val % 7) = (box X (fun n ↦ n % 7 = 3 ^ j.val % 7)).card from
        rule X h j]
    rw [box, Finset.card_sigma]; apply sum_congr rfl; intro b _; exact number _ _ _ j.isLt
  · have dh :
      ∀ r : Fin 7,
        (box 1000000 (fun n ↦ n % 7 = r.val)).card = ![0, 26, 25, 22, 25, 22, 22] r :=
      by decide +kernel
    have dg : (box 1000000 (fun _ ↦ True)).card = 142 := by decide +kernel
    have allc (r : Fin 7) : c 1000000 r.val = ![0, 26, 25, 22, 25, 22, 22] r :=
      ((box_count _ (by decide) _).symm.trans (dh r))
    have entire (n : ℕ) (hn : 1 ≤ n) : (S n).card = (box n (fun _ ↦ True)).card := by
      simpa only [Finset.filter_true, S] using (box_count n hn (fun _ ↦ True)).symm
    have tot := (entire 1000000 (by decide)).trans dg
    exact
      congrArg₂ Prod.mk tot
        (congrArg₂ Prod.mk (allc 0)
          (congrArg₂ Prod.mk (allc 1)
            (congrArg₂ Prod.mk (allc 2)
              (congrArg₂ Prod.mk (allc 3)
                (congrArg₂ Prod.mk (allc 4) (congrArg₂ Prod.mk (allc 5) (allc 6)))))))

end MetaMathlibExt

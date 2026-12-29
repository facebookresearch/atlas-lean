/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.CRTCount
public import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Measure
public import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Sieve
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Counting the pairs of close centres

Let $q \ne r$ be positive integers, $g = \gcd(q, r)$, $q = g q'$ and $r = g r'$. For numerators
$a$ of $\mathcal{A}_q$ and $b$ of $\mathcal{A}_r$ write $ar - bq = g c$ with
$c = a r' - b q'$. Following A. D. Pollington and R. C. Vaughan (Mathematika 37 (1990),
190–200, pp. 195–196):

* $c \ne 0$ and $\gcd(c, q'r') = 1$;
* for fixed $c$, the pairs with $ar' - bq' = c$ are parametrised by $s \in [0, g)$, and the
  Chinese remainder theorem bounds their number by $g \prod_{p \mid g} (1 - \nu_p(c)/p)$, where
  $\nu_p(c) = 2$ unless $p \mid c q' r'$;
* summing over $1 \le |c| \le 2M/g$ with the weighted sieve bound of `Overlap/Sieve.lean`
  gives `card_close_pairs_le`.

`card_close_pairs_eq_empty` treats $2M < g$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Finset

private theorem exists_root_lt (p : ℕ) (hp : p.Prime) (A B : ℤ) (hB : ¬ (p : ℤ) ∣ B) :
    ∃ x ∈ range p, (p : ℤ) ∣ A + B * x := by
  have := Fact.mk hp
  have hB' : (B : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨((-(A : ZMod p)) / (B : ZMod p)).val, mem_range.mpr (ZMod.val_lt _), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

private theorem card_local_le (p : ℕ) (hp : p.Prime) (A B C D : ℤ) (ν : ℕ)
    (hν : ν = 1 ∧ (¬ (p : ℤ) ∣ B ∨ ¬ (p : ℤ) ∣ D) ∨
      ν = 2 ∧ ¬ (p : ℤ) ∣ B ∧ ¬ (p : ℤ) ∣ D ∧ ¬ (p : ℤ) ∣ A * D - C * B) :
    ((range p).filter (fun x : ℕ ↦ ¬ (p : ℤ) ∣ A + B * x ∧ ¬ (p : ℤ) ∣ C + D * x)).card + ν ≤
      p := by
  have hp1 := hp.one_lt
  rcases hν with ⟨rfl, hBD⟩ | ⟨rfl, hB, hD, hAD⟩
  · obtain ⟨x, hx, hdvd⟩ : ∃ x ∈ range p, (p : ℤ) ∣ A + B * x ∨ (p : ℤ) ∣ C + D * x := by
      rcases hBD with hB | hD
      · obtain ⟨x, hx, h⟩ := exists_root_lt p hp A B hB
        exact ⟨x, hx, Or.inl h⟩
      · obtain ⟨x, hx, h⟩ := exists_root_lt p hp C D hD
        exact ⟨x, hx, Or.inr h⟩
    have hsub : (range p).filter (fun x : ℕ ↦ ¬ (p : ℤ) ∣ A + B * x ∧ ¬ (p : ℤ) ∣ C + D * x) ⊆
        (range p).erase x := by
      intro y hy
      rw [mem_filter] at hy
      refine mem_erase.mpr ⟨?_, hy.1⟩
      rintro rfl
      rcases hdvd with h | h
      · exact hy.2.1 h
      · exact hy.2.2 h
    have := card_le_card hsub
    rw [card_erase_of_mem hx, card_range] at this
    omega
  · obtain ⟨x₁, hx₁, h₁⟩ := exists_root_lt p hp A B hB
    obtain ⟨x₂, hx₂, h₂⟩ := exists_root_lt p hp C D hD
    have hne : x₁ ≠ x₂ := by
      rintro rfl
      apply hAD
      have : A * D - C * B = D * (A + B * x₁) - B * (C + D * x₁) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
    have hsub : (range p).filter (fun x : ℕ ↦ ¬ (p : ℤ) ∣ A + B * x ∧ ¬ (p : ℤ) ∣ C + D * x) ⊆
        ((range p).erase x₁).erase x₂ := by
      intro y hy
      rw [mem_filter] at hy
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hy.1⟩⟩
      · rintro rfl; exact hy.2.2 h₂
      · rintro rfl; exact hy.2.1 h₁
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hx₂⟩), card_erase_of_mem hx₁,
      card_range] at this
    have : 2 ≤ p := hp.two_le
    omega

private theorem not_dvd_of_coprime {a q p : ℕ} (h : Nat.Coprime a q) (hp : p.Prime)
    (hpq : p ∣ q) : ¬ (p : ℤ) ∣ (a : ℤ) := by
  rw [Int.natCast_dvd_natCast]
  intro hpa
  have := Nat.dvd_gcd hpa hpq
  rw [h.gcd_eq_one] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

private theorem lt_of_mem_approxNumerators {b r : ℕ} (hr : 2 ≤ r) (hb : b ∈ approxNumerators r) :
    b < r := by
  rw [approxNumerators, mem_filter, mem_range] at hb
  rcases Nat.lt_succ_iff_lt_or_eq.mp hb.1 with h | rfl
  · exact h
  · have := hb.2; rw [Nat.coprime_self] at this; omega

private theorem card_fiber_le {q r g q' r' : ℕ} (hqg : q = g * q') (hrg : r = g * r')
    (hcop : Nat.Coprime q' r') (hr' : 0 < r') (hr : 2 ≤ r) (c : ℤ) :
    (((approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
        (ab.1 : ℤ) * r' - ab.2 * q' = c)).card : ℝ) ≤
      g * ∏ p ∈ g.primeFactors,
        (1 - (((if (p : ℤ) ∣ c ∨ p ∣ q' * r' then 1 else 2) : ℕ) : ℝ) / p) := by
  set fib := (approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
    (ab.1 : ℤ) * r' - ab.2 * q' = c) with hfib
  set ν : ℕ → ℕ := fun p ↦ if (p : ℤ) ∣ c ∨ p ∣ q' * r' then 1 else 2 with hν
  have hRHS : 0 ≤ (g : ℝ) * ∏ p ∈ g.primeFactors, (1 - (ν p : ℝ) / p) := by
    refine mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun p hp ↦ ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (ν p : ℝ) ≤ 2 := by simp only [ν]; split_ifs <;> norm_num
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  rcases fib.eq_empty_or_nonempty with hemp | ⟨⟨a₁, b₁⟩, h₁⟩
  · rw [hemp, card_empty, Nat.cast_zero]
    exact hRHS
  have hcopZ : IsCoprime (r' : ℤ) (q' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hr'0 : (r' : ℤ) ≠ 0 := by exact_mod_cast hr'.ne'
  obtain ⟨hab₁, hrel₁⟩ := mem_filter.mp h₁
  simp only at hrel₁
  set s₁ := b₁ / r'
  set b₀ := b₁ % r'
  set a₀ : ℤ := a₁ - q' * s₁ with ha₀
  have hb₁ : (b₁ : ℤ) = b₀ + r' * s₁ := by exact_mod_cast (Nat.mod_add_div b₁ r').symm
  -- the shape of every pair in the fiber
  have key : ∀ ab ∈ fib, ab.2 % r' = b₀ ∧ (ab.1 : ℤ) = a₀ + q' * (ab.2 / r' : ℕ) ∧
      ab.2 / r' < g := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hmem, hrel⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hmem
    simp only at hrel ha hb ⊢
    have hdvd : (r' : ℤ) ∣ ((b : ℤ) - b₁) * q' := ⟨a - a₁, by linear_combination hrel₁ - hrel⟩
    have hdvd' : (r' : ℤ) ∣ (b : ℤ) - b₁ := hcopZ.dvd_of_dvd_mul_right hdvd
    have hmod : b % r' = b₀ := by
      have : ((b % r' : ℕ) : ℤ) = ((b₁ % r' : ℕ) : ℤ) := by
        push_cast
        exact (Int.modEq_iff_dvd.mpr hdvd').eq.symm
      exact_mod_cast this
    refine ⟨hmod, ?_, ?_⟩
    · have hb : (b : ℤ) = b₀ + r' * (b / r' : ℕ) := by
        rw [← hmod]; exact_mod_cast (Nat.mod_add_div b r').symm
      have h2 : ((a : ℤ) - (a₀ + q' * (b / r' : ℕ))) * r' = 0 := by
        rw [ha₀]; linear_combination hrel - hrel₁ + q' * hb - q' * hb₁
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · exact absurd h hr'0
    · rw [Nat.div_lt_iff_lt_mul hr', ← hrg]
      exact lt_of_mem_approxNumerators hr hb
  set Q : ℕ → ℕ → Prop := fun p s ↦ ¬ (p : ℤ) ∣ a₀ + q' * s ∧ ¬ (p : ℤ) ∣ b₀ + r' * s with hQ
  have hmaps : ∀ ab ∈ fib, ab.2 / r' ∈
      (range g).filter (fun s ↦ ∀ p ∈ g.primeFactors, Q p s) := by
    intro ab hab
    obtain ⟨hmod, ha, hlt⟩ := key ab hab
    obtain ⟨ha', hb'⟩ := mem_product.mp (mem_filter.mp hab).1
    rw [approxNumerators, mem_filter] at ha' hb'
    refine mem_filter.mpr ⟨mem_range.mpr hlt, fun p hp ↦ ⟨?_, ?_⟩⟩
    · have hpq : p ∣ q := hqg ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _
      rw [← ha]
      exact not_dvd_of_coprime ha'.2 (Nat.prime_of_mem_primeFactors hp) hpq
    · have hpr : p ∣ r := hrg ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _
      have hb : (b₀ : ℤ) + r' * (ab.2 / r' : ℕ) = (ab.2 : ℤ) := by
        rw [← hmod]; exact_mod_cast (Nat.mod_add_div ab.2 r')
      rw [hb]
      exact not_dvd_of_coprime hb'.2 (Nat.prime_of_mem_primeFactors hp) hpr
  have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦ ab.2 / r') fib := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only at heq
    obtain ⟨hmod, ha, -⟩ := key _ hab
    obtain ⟨hmod', ha', -⟩ := key _ hab'
    simp only at hmod ha hmod' ha'
    have hb : b = b' := by
      rw [← Nat.mod_add_div b r', ← Nat.mod_add_div b' r', hmod, hmod', heq]
    subst hb
    rw [heq] at ha
    have : (a : ℤ) = a' := ha.trans ha'.symm
    rw [Prod.mk.injEq]
    exact ⟨by exact_mod_cast this, rfl⟩
  have hcard := card_le_card_of_injOn _ hmaps hinj
  have hrel₀ : a₀ * r' - b₀ * q' = c := by
    rw [ha₀]; linear_combination hrel₁ + q' * hb₁
  calc (fib.card : ℝ)
      ≤ (((range g).filter (fun s ↦ ∀ p ∈ g.primeFactors, Q p s)).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ g * ∏ p ∈ g.primeFactors, (1 - (ν p : ℝ) / p) := by
      refine card_filter_range_forall_primeFactors_le g Q ?_ ν ?_
      · intro p _ s
        have hs : (s : ℤ) = ((s % p : ℕ) : ℤ) + p * ((s / p : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mod_add_div s p).symm
        have e1 : a₀ + q' * (s : ℤ) = (a₀ + q' * ((s % p : ℕ) : ℤ)) + p * (q' * (s / p : ℕ)) := by
          rw [hs]; ring
        have e2 : (b₀ : ℤ) + r' * (s : ℤ) =
            ((b₀ : ℤ) + r' * ((s % p : ℕ) : ℤ)) + p * (r' * (s / p : ℕ)) := by
          rw [hs]; ring
        simp only [Q, e1, e2, dvd_add_left (dvd_mul_right (p : ℤ) _)]
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        refine card_local_le p hpp a₀ q' b₀ r' (ν p) ?_
        rw [hrel₀]
        simp only [ν]
        split_ifs with h
        · left
          refine ⟨rfl, ?_⟩
          by_contra hcon
          push Not at hcon
          rw [Int.natCast_dvd_natCast, Int.natCast_dvd_natCast] at hcon
          have := Nat.dvd_gcd hcon.1 hcon.2
          rw [hcop.gcd_eq_one] at this
          exact hpp.one_lt.ne' (Nat.dvd_one.mp this)
        · right
          push Not at h
          refine ⟨rfl, ?_, ?_, h.1⟩
          · rw [Int.natCast_dvd_natCast]; exact fun h' ↦ h.2 (dvd_mul_of_dvd_left h' _)
          · rw [Int.natCast_dvd_natCast]; exact fun h' ↦ h.2 (dvd_mul_of_dvd_right h' _)


private theorem coprime_natAbs_sub {q r g q' r' a b : ℕ} (hqg : q = g * q') (hrg : r = g * r')
    (hcop : Nat.Coprime q' r') (ha : Nat.Coprime a q) (hb : Nat.Coprime b r) :
    Nat.Coprime ((a : ℤ) * r' - b * q').natAbs (q' * r') := by
  refine Nat.Coprime.mul_right (Nat.coprime_of_dvd fun p hp hpc hpq ↦ ?_)
    (Nat.coprime_of_dvd fun p hp hpc hpr ↦ ?_)
  · have hpZ := Nat.prime_iff_prime_int.mp hp
    have hc : (p : ℤ) ∣ (a : ℤ) * r' - b * q' := Int.ofNat_dvd_left.mpr hpc
    have hq'Z : (p : ℤ) ∣ (q' : ℤ) := Int.natCast_dvd_natCast.mpr hpq
    have : (p : ℤ) ∣ (a : ℤ) * r' := by
      have := dvd_add hc (dvd_mul_of_dvd_right hq'Z (b : ℤ)); simpa using this
    rcases hpZ.dvd_or_dvd this with h | h
    · exact not_dvd_of_coprime ha hp (hqg ▸ dvd_mul_of_dvd_right hpq g) h
    · rw [Int.natCast_dvd_natCast] at h
      have := Nat.dvd_gcd hpq h
      rw [hcop.gcd_eq_one] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · have hpZ := Nat.prime_iff_prime_int.mp hp
    have hc : (p : ℤ) ∣ (a : ℤ) * r' - b * q' := Int.ofNat_dvd_left.mpr hpc
    have hr'Z : (p : ℤ) ∣ (r' : ℤ) := Int.natCast_dvd_natCast.mpr hpr
    have : (p : ℤ) ∣ (b : ℤ) * q' := by
      have := dvd_sub (dvd_mul_of_dvd_right hr'Z (a : ℤ)) hc; simpa using this
    rcases hpZ.dvd_or_dvd this with h | h
    · exact not_dvd_of_coprime hb hp (hrg ▸ dvd_mul_of_dvd_right hpr g) h
    · rw [Int.natCast_dvd_natCast] at h
      have := Nat.dvd_gcd h hpr
      rw [hcop.gcd_eq_one] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)

private theorem sum_int_le_two_mul (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) (n K : ℕ) (hn : n ≠ 1) :
    ∑ c ∈ (Icc (-(K : ℤ)) K).filter (fun c ↦ Nat.Coprime c.natAbs n), F c.natAbs ≤
      2 * ∑ m ∈ (Icc 1 K).filter (fun m ↦ Nat.Coprime m n), F m := by
  set S := (Icc 1 K).filter (fun m ↦ Nat.Coprime m n)
  set A : Finset ℤ := S.image (fun m : ℕ ↦ (m : ℤ))
  set B : Finset ℤ := S.image (fun m : ℕ ↦ -(m : ℤ))
  have hsub : (Icc (-(K : ℤ)) K).filter (fun c ↦ Nat.Coprime c.natAbs n) ⊆ A ∪ B := by
    intro c hc
    rw [mem_filter, mem_Icc] at hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hn (Nat.coprime_zero_left n |>.mp (by simpa using hc.2))
    have hS : c.natAbs ∈ S := by
      rw [mem_filter, mem_Icc]
      exact ⟨⟨Int.natAbs_pos.mpr hc0, by omega⟩, hc.2⟩
    rcases Int.natAbs_eq c with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨_, hS, h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_, hS, h.symm⟩)
  have hA : ∑ c ∈ A, F c.natAbs = ∑ m ∈ S, F m := by
    rw [sum_image (fun x _ y _ h ↦ by exact_mod_cast h)]
    simp
  have hB : ∑ c ∈ B, F c.natAbs = ∑ m ∈ S, F m := by
    rw [sum_image (fun x _ y _ h ↦ by simpa using h)]
    simp
  calc ∑ c ∈ (Icc (-(K : ℤ)) K).filter (fun c ↦ Nat.Coprime c.natAbs n), F c.natAbs
      ≤ ∑ c ∈ A ∪ B, F c.natAbs :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hF _
    _ ≤ ∑ c ∈ A ∪ B, F c.natAbs + ∑ c ∈ A ∩ B, F c.natAbs :=
        le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ hF _)
    _ = 2 * ∑ m ∈ S, F m := by rw [sum_union_inter, hA, hB]; ring

private theorem one_sub_nu_le (p : ℕ) (hp : 2 ≤ p) (hn hc : Prop) [Decidable hn] [Decidable hc] :
    1 - (((if hc ∨ hn then 1 else 2) : ℕ) : ℝ) / p ≤
      (1 - 1 / (p : ℝ)) ^ 2 * (if hn then (1 - 1 / (p : ℝ))⁻¹ else 1) *
        (if ¬ hn ∧ hc then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : (1 - 1 / (p : ℝ)) ≠ 0 := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp'
    linarith
  by_cases h1 : hn
  · rw [ite_eq_left (Or.inr h1), ite_eq_left h1, ite_eq_right (fun h ↦ h.1 h1), Nat.cast_one,
      mul_one, sq, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  · by_cases h2 : hc
    · rw [ite_eq_left (Or.inl h2), ite_eq_right h1, ite_eq_left ⟨h1, h2⟩, Nat.cast_one, mul_one,
        sq, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right (fun h ↦ h2 h.2), Nat.cast_ofNat,
        mul_one, mul_one]
      have : (1 - 1 / (p : ℝ)) ^ 2 = 1 - 2 / p + (1 / (p : ℝ)) ^ 2 := by ring
      rw [this]
      linarith [sq_nonneg (1 / (p : ℝ))]

private theorem prod_one_sub_inv_sq_ge (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
  -- the full product over 2 ≤ k ≤ m telescopes to (m + 1) / (2 m)
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∏ k ∈ Icc 2 m, (1 - 1 / (k : ℝ) ^ 2) = ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 1 with h | h
      · obtain rfl : m = 0 := by omega
        norm_num
      · rw [prod_Icc_succ_top (by omega), ih h]
        push_cast
        have : (m : ℝ) ≠ 0 := by positivity
        field_simp
        ring
  set m := S.sup id + 1
  have hsub : S ⊆ Icc 2 m := by
    intro p hp
    rw [mem_Icc]
    exact ⟨hS p hp, Nat.le_succ_of_le (le_sup (f := id) hp)⟩
  have hfac : ∀ k ∈ Icc 2 m, 0 ≤ 1 - 1 / (k : ℝ) ^ 2 ∧ 1 - 1 / (k : ℝ) ^ 2 ≤ 1 := by
    intro k hk
    have : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    · have : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
      linarith
  calc (1 / 2 : ℝ) ≤ ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
        have : (0 : ℝ) < m := by positivity
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    _ = ∏ k ∈ Icc 2 m, (1 - 1 / (k : ℝ) ^ 2) := (htel m (by omega)).symm
    _ ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
        rw [← prod_sdiff hsub]
        refine mul_le_of_le_one_left (prod_nonneg fun k hk ↦ (hfac k (hsub hk)).1) ?_
        exact prod_le_one₀ (fun k hk ↦ (hfac k (mem_sdiff.mp hk).1).1)
          (fun k hk ↦ (hfac k (mem_sdiff.mp hk).1).2)

private theorem one_sub_inv_ne_zero {p : ℕ} (hp : 2 ≤ p) : (1 - 1 / (p : ℝ)) ≠ 0 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp'
  linarith

private theorem one_sub_inv_mem {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ (1 - 1 / (p : ℝ)) ∧ (1 - 1 / (p : ℝ)) ≤ 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp'
  have : 0 ≤ 1 / (p : ℝ) := by positivity
  constructor <;> linarith

private theorem prod_weight_mul_prod_eq {q r g q' r' : ℕ} (hqg : q = g * q') (hrg : r = g * r')
    (hq : q ≠ 0) (hr : r ≠ 0) (hgcd : g = Nat.gcd q r) :
    (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ)) ^ 2) *
        (∏ p ∈ g.primeFactors, if p ∣ q' * r' then (1 - 1 / (p : ℝ))⁻¹ else 1) *
        ∏ p ∈ (q' * r').primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) * ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ)) := by
  set f : ℕ → ℝ := fun p ↦ 1 - 1 / (p : ℝ) with hf
  set n := q' * r'
  have hq' : q' ≠ 0 := by rintro rfl; exact hq (by rw [hqg, mul_zero])
  have hr' : r' ≠ 0 := by rintro rfl; exact hr (by rw [hrg, mul_zero])
  have hg0 : g ≠ 0 := by rintro rfl; exact hq (by rw [hqg, zero_mul])
  have hn : n ≠ 0 := mul_ne_zero hq' hr'
  have hG : g.primeFactors = q.primeFactors ∩ r.primeFactors := by
    rw [hgcd, Nat.primeFactors_gcd hq hr]
  have hfilt : g.primeFactors.filter (fun p ↦ p ∣ n) =
      n.primeFactors.filter (fun p ↦ p ∈ g.primeFactors) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpg, hg0⟩, hpn⟩; exact ⟨⟨hp, hpn, hn⟩, hp, hpg, hg0⟩
    · rintro ⟨⟨hp, hpn, -⟩, hp', hpg, hg0⟩; exact ⟨⟨hp, hpg, hg0⟩, hpn⟩
  have hcancel : (∏ p ∈ g.primeFactors, if p ∣ n then (f p)⁻¹ else 1) *
      ∏ p ∈ n.primeFactors.filter (fun p ↦ p ∈ g.primeFactors), f p = 1 := by
    rw [← prod_filter, hfilt, ← prod_mul_distrib]
    refine prod_eq_one fun p hp ↦ inv_mul_cancel₀ ?_
    exact one_sub_inv_ne_zero
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have hunion : q.primeFactors ∪ r.primeFactors =
      g.primeFactors ∪ n.primeFactors.filter (fun p ↦ p ∉ g.primeFactors) := by
    ext p
    simp only [mem_union, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro (⟨hp, hpq, -⟩ | ⟨hp, hpr, -⟩)
      · by_cases hpg : p ∣ g
        · exact Or.inl ⟨hp, hpg, hg0⟩
        · right
          refine ⟨⟨hp, dvd_mul_of_dvd_left ?_ _, hn⟩, fun h ↦ hpg h.2.1⟩
          exact (hp.dvd_mul.mp (hqg ▸ hpq)).resolve_left hpg
      · by_cases hpg : p ∣ g
        · exact Or.inl ⟨hp, hpg, hg0⟩
        · right
          refine ⟨⟨hp, dvd_mul_of_dvd_right ?_ _, hn⟩, fun h ↦ hpg h.2.1⟩
          exact (hp.dvd_mul.mp (hrg ▸ hpr)).resolve_left hpg
    · rintro (⟨hp, hpg, -⟩ | ⟨⟨hp, hpn, -⟩, -⟩)
      · exact Or.inl ⟨hp, hqg ▸ dvd_mul_of_dvd_left hpg _, hq⟩
      · rcases hp.dvd_mul.mp hpn with h | h
        · exact Or.inl ⟨hp, hqg ▸ dvd_mul_of_dvd_right h _, hq⟩
        · exact Or.inr ⟨hp, hrg ▸ dvd_mul_of_dvd_right h _, hr⟩
  have hdisj : Disjoint g.primeFactors (n.primeFactors.filter (fun p ↦ p ∉ g.primeFactors)) :=
    Finset.disjoint_left.mpr fun _ hp hp' ↦ (mem_filter.mp hp').2 hp
  rw [← prod_union_inter, hunion, ← hG, prod_union hdisj,
    ← prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p ∈ g.primeFactors)]
  calc (∏ p ∈ g.primeFactors, f p ^ 2) * (∏ p ∈ g.primeFactors, if p ∣ n then (f p)⁻¹ else 1) *
        ((∏ p ∈ n.primeFactors.filter (fun p ↦ p ∈ g.primeFactors), f p) *
          ∏ p ∈ n.primeFactors.filter (fun p ↦ p ∉ g.primeFactors), f p)
      = (∏ p ∈ g.primeFactors, f p ^ 2) *
          ((∏ p ∈ g.primeFactors, if p ∣ n then (f p)⁻¹ else 1) *
            ∏ p ∈ n.primeFactors.filter (fun p ↦ p ∈ g.primeFactors), f p) *
          ∏ p ∈ n.primeFactors.filter (fun p ↦ p ∉ g.primeFactors), f p := by ring
    _ = _ := by rw [hcancel, prod_pow]; ring

private theorem one_sub_nu_nonneg {p : ℕ} (hp : 2 ≤ p) (P : Prop) [Decidable P] :
    0 ≤ 1 - (((if P then 1 else 2) : ℕ) : ℝ) / p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : (((if P then 1 else 2) : ℕ) : ℝ) ≤ 2 := by split_ifs <;> norm_num
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

private theorem card_close_pairs_le_of_lt :
    ∃ C : ℝ, 0 < C ∧ ∀ q r : ℕ, 0 < q → q < r → ∀ M : ℝ, (Nat.gcd q r : ℝ) ≤ 2 * M →
      (((approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
          |(ab.1 : ℝ) * r - ab.2 * q| ≤ 2 * M)).card : ℝ) ≤
        C * M * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ (q / Nat.gcd q r * (r / Nat.gcd q r)).primeFactors.filter
            (fun p : ℕ ↦ M / Nat.gcd q r < (p : ℝ)), (1 + 1 / (p : ℝ)) := by
  obtain ⟨Cs, hCs, hsieve⟩ := sum_coprime_prod_div_sub_one_le
  refine ⟨8 * Cs, by positivity, fun q r hq hqr M hM ↦ ?_⟩
  set g := Nat.gcd q r with hg
  set q' := q / g with hq'
  set r' := r / g with hr'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left r hq
  have hqg : q = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  have hrg : r = g * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
  have hcop : Nat.Coprime q' r' := Nat.coprime_div_gcd_div_gcd hgpos
  have hq'pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) hgpos
  have hr'pos : 0 < r' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right q r)) hgpos
  set n := q' * r' with hn
  have hn0 : n ≠ 0 := by positivity
  have hn1 : n ≠ 1 := by
    intro h
    rw [hn] at h
    have : q = r := by
      rw [hqg, hrg, Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h]
    omega
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hM0 : 0 < M := by linarith
  set K := ⌊2 * M / g⌋₊ with hK
  have hK1 : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hgR]; linarith)
  have hgK : (g : ℝ) * K ≤ 2 * M := by
    have := Nat.floor_le (a := 2 * M / g) (by positivity)
    calc (g : ℝ) * K ≤ g * (2 * M / g) := mul_le_mul_of_nonneg_left this hgR.le
      _ = 2 * M := by field_simp
  set T := (Icc (-(K : ℤ)) K).filter (fun c ↦ Nat.Coprime c.natAbs n) with hT
  set close := (approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
    |(ab.1 : ℝ) * r - ab.2 * q| ≤ 2 * M) with hclose
  set φc : ℕ × ℕ → ℤ := fun ab ↦ (ab.1 : ℤ) * r' - ab.2 * q' with hφc
  have hmaps : ∀ ab ∈ close, φc ab ∈ T := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hmem, hclose'⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hmem
    rw [approxNumerators, mem_filter] at ha hb
    simp only at hclose' ha hb
    refine mem_filter.mpr ⟨?_, coprime_natAbs_sub hqg hrg hcop ha.2 hb.2⟩
    have heq : (a : ℝ) * r - b * q = g * ((φc (a, b) : ℤ) : ℝ) := by
      simp only [φc]
      push_cast
      rw [hqg, hrg]
      push_cast
      ring
    have habs : ((φc (a, b)).natAbs : ℝ) ≤ 2 * M / g := by
      rw [le_div_iff₀ hgR, Nat.cast_natAbs, Int.cast_abs, mul_comm, ← abs_of_pos hgR,
        ← abs_mul, ← heq]
      exact hclose'
    have hle : (φc (a, b)).natAbs ≤ K := Nat.le_floor habs
    have : |φc (a, b)| ≤ (K : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
    rw [mem_Icc]
    exact abs_le.mp this
  have hcard := card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ c ∈ T, ((close.filter (fun ab ↦ φc ab = c)).card : ℝ) ≤
      g * ∏ p ∈ g.primeFactors, (1 - (((if (p : ℤ) ∣ c ∨ p ∣ n then 1 else 2) : ℕ) : ℝ) / p) := by
    intro c _
    refine le_trans ?_ (card_fiber_le hqg hrg hcop hr'pos (by omega) c)
    refine Nat.cast_le.mpr (card_le_card (fun ab hab ↦ ?_))
    obtain ⟨h1, h2⟩ := mem_filter.mp hab
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1, h2⟩
  set W := (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ)) ^ 2) *
    ∏ p ∈ g.primeFactors, (if p ∣ n then (1 - 1 / (p : ℝ))⁻¹ else 1) with hW
  set G' := g.primeFactors.filter (fun p ↦ ¬ p ∣ n) with hG'
  set h : ℕ → ℝ := fun m ↦ ∏ p ∈ G'.filter (fun p ↦ p ∣ m), ((p : ℝ) / ((p : ℝ) - 1)) with hh
  have hW0 : 0 ≤ W := by
    refine mul_nonneg (prod_nonneg fun p _ ↦ sq_nonneg _) (prod_nonneg fun p hp ↦ ?_)
    split_ifs
    · exact inv_nonneg.mpr (one_sub_inv_mem (Nat.prime_of_mem_primeFactors hp).two_le).1
    · exact zero_le_one
  have hh0 : ∀ m, 0 ≤ h m := by
    intro m
    refine prod_nonneg fun p hp ↦ ?_
    have : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hloc : ∀ c : ℤ, ∏ p ∈ g.primeFactors,
      (1 - (((if (p : ℤ) ∣ c ∨ p ∣ n then 1 else 2) : ℕ) : ℝ) / p) ≤ W * h c.natAbs := by
    intro c
    calc _ ≤ ∏ p ∈ g.primeFactors, ((1 - 1 / (p : ℝ)) ^ 2 *
            (if p ∣ n then (1 - 1 / (p : ℝ))⁻¹ else 1) *
            (if ¬ p ∣ n ∧ (p : ℤ) ∣ c then (1 - 1 / (p : ℝ))⁻¹ else 1)) :=
          prod_le_prod₀ (fun p hp ↦ one_sub_nu_nonneg (Nat.prime_of_mem_primeFactors hp).two_le _)
            (fun p hp ↦ one_sub_nu_le p (Nat.prime_of_mem_primeFactors hp).two_le _ _)
      _ = W * h c.natAbs := by
          rw [prod_mul_distrib, prod_mul_distrib, hW]
          congr 1
          rw [← prod_filter]
          simp only [hh, hG', filter_filter]
          refine prod_congr (filter_congr fun p _ ↦ by rw [Int.ofNat_dvd_left]) fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
          have : (p : ℝ) - 1 ≠ 0 := by linarith
          have : (p : ℝ) ≠ 0 := by linarith
          field_simp
  have hsum : ∑ c ∈ T, h c.natAbs ≤
      2 * (Cs * K * ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ K), (1 - 1 / (p : ℝ))) := by
    calc ∑ c ∈ T, h c.natAbs ≤ 2 * ∑ m ∈ (Icc 1 K).filter (fun m ↦ Nat.Coprime m n), h m :=
          sum_int_le_two_mul h hh0 n K hn1
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact hsieve n hn0 G'
            (fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) K hK1
  have hprod : ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ K), (1 - 1 / (p : ℝ)) ≤
      2 * (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))) *
        ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ M / g < (p : ℝ)), (1 + 1 / (p : ℝ)) := by
    have hmem : ∀ p ∈ n.primeFactors, 0 ≤ (1 - 1 / (p : ℝ)) ∧ (1 - 1 / (p : ℝ)) ≤ 1 :=
      fun p hp ↦ one_sub_inv_mem (Nat.prime_of_mem_primeFactors hp).two_le
    set Alo := ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ M / g < (p : ℝ)), (1 - 1 / (p : ℝ))
    have hAlo0 : 0 ≤ Alo := prod_nonneg fun p hp ↦ (hmem p (mem_filter.mp hp).1).1
    have hlo : ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ K), (1 - 1 / (p : ℝ)) ≤ Alo := by
      have hsub : n.primeFactors.filter (fun p : ℕ ↦ ¬ M / g < (p : ℝ)) ⊆
          n.primeFactors.filter (fun p ↦ p ≤ K) := by
        intro p hp
        rw [mem_filter] at hp ⊢
        refine ⟨hp.1, Nat.le_floor ?_⟩
        have h1 := not_lt.mp hp.2
        have h2 : M / g ≤ 2 * M / g := div_le_div_of_nonneg_right (by linarith) hgR.le
        linarith
      rw [← prod_sdiff hsub]
      refine mul_le_of_le_one_left hAlo0 ?_
      exact prod_le_one₀ (fun p hp ↦ (hmem p (mem_filter.mp (mem_sdiff.mp hp).1).1).1)
        (fun p hp ↦ (hmem p (mem_filter.mp (mem_sdiff.mp hp).1).1).2)
    have hhi : (1 / 2 : ℝ) ≤ (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ M / g < (p : ℝ)),
        (1 - 1 / (p : ℝ))) * ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ M / g < (p : ℝ)),
        (1 + 1 / (p : ℝ)) := by
      rw [← prod_mul_distrib]
      have := prod_one_sub_inv_sq_ge (n.primeFactors.filter (fun p : ℕ ↦ M / g < (p : ℝ)))
        (fun p hp ↦ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)
      convert this using 2 with p
      ring
    rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ ↦ M / g < (p : ℝ))]
    calc ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ K), (1 - 1 / (p : ℝ)) ≤ Alo := hlo
      _ = 2 * Alo * (1 / 2) := by ring
      _ ≤ 2 * Alo * ((∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ M / g < (p : ℝ)),
              (1 - 1 / (p : ℝ))) *
            ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ M / g < (p : ℝ)), (1 + 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = _ := by ring
  have hPK0 : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ K), (1 - 1 / (p : ℝ)) :=
    prod_nonneg fun p hp ↦
      (one_sub_inv_mem (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).1
  calc (close.card : ℝ) = ∑ c ∈ T, ((close.filter (fun ab ↦ φc ab = c)).card : ℝ) := by
        rw [hcard]; push_cast; rfl
    _ ≤ ∑ c ∈ T, (g : ℝ) * (W * h c.natAbs) :=
        sum_le_sum fun c hc ↦ (hfib c hc).trans (mul_le_mul_of_nonneg_left (hloc c) hgR.le)
    _ = g * W * ∑ c ∈ T, h c.natAbs := by rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
    _ ≤ g * W * (2 * (Cs * K * ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ K),
          (1 - 1 / (p : ℝ)))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Cs * ((g : ℝ) * K) *
          (W * ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ K), (1 - 1 / (p : ℝ))) := by ring
    _ ≤ 2 * Cs * (2 * M) * (W * (2 * (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ M / g < (p : ℝ)), (1 + 1 / (p : ℝ)))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hgK (by positivity))
          (mul_le_mul_of_nonneg_left hprod hW0) (mul_nonneg hW0 hPK0) (by positivity)
    _ = 8 * Cs * M * (W * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ M / g < (p : ℝ)), (1 + 1 / (p : ℝ)) := by ring
    _ = _ := by
        rw [hW, prod_weight_mul_prod_eq hqg hrg (by omega) (by omega) hg]
        ring

/-- **No close pairs below the gcd.** If $q \ne r$ are positive integers and $2M < \gcd(q, r)$, no
pair $(a, b)$ of numerators of $\mathcal{A}_q$ and $\mathcal{A}_r$ (`approxNumerators`) satisfies
$|ar - bq| \le 2M$: $ar - bq$ is a multiple of $\gcd(q, r)$, and it is nonzero because $a/q$ and
$b/r$ are distinct reduced fractions. -/
theorem card_close_pairs_eq_empty {q r : ℕ} (hq : 0 < q) (hqr : q ≠ r) {M : ℝ}
    (hM : 2 * M < Nat.gcd q r) :
    (approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
      |(ab.1 : ℝ) * r - ab.2 * q| ≤ 2 * M) = ∅ := by
  set g := Nat.gcd q r with hg
  set q' := q / g
  set r' := r / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left r hq
  have hqg : q = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  have hrg : r = g * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
  have hcop : Nat.Coprime q' r' := Nat.coprime_div_gcd_div_gcd hgpos
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hab
  obtain ⟨hmem, hclose⟩ := mem_filter.mp hab
  obtain ⟨ha, hb⟩ := mem_product.mp hmem
  rw [approxNumerators, mem_filter] at ha hb
  simp only at hclose ha hb
  have hc := coprime_natAbs_sub hqg hrg hcop ha.2 hb.2
  set c : ℤ := (a : ℤ) * r' - b * q'
  have heq : (a : ℝ) * r - b * q = g * (c : ℝ) := by
    simp only [c]; push_cast; rw [hqg, hrg]; push_cast; ring
  have hlt : |(c : ℝ)| < 1 := by
    rw [heq, abs_mul, abs_of_pos hgR] at hclose
    by_contra h
    push Not at h
    nlinarith
  have hc0 : c = 0 := by
    have : |c| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at this
    omega
  rw [hc0, Int.natAbs_zero, Nat.coprime_zero_left] at hc
  have : q = r := by
    rw [hqg, hrg, Nat.eq_one_of_mul_eq_one_right hc, Nat.eq_one_of_mul_eq_one_left hc]
  exact hqr this

/-- **Counting close pairs** (A. D. Pollington and R. C. Vaughan, Mathematika 37 (1990),
pp. 195–196). There is a constant $C > 0$ such that for all distinct positive integers $q, r$ and
every real $M$ with $\gcd(q, r) \le 2M$, the number of pairs $(a, b)$ of numerators of
$\mathcal{A}_q$ and $\mathcal{A}_r$ (`approxNumerators`) with $|ar - bq| \le 2M$ is at most
$$C M \prod_{p \mid q} \left(1 - \frac1p\right) \prod_{p \mid r} \left(1 - \frac1p\right)
\prod_{\substack{p \mid qr/\gcd(q,r)^2 \\ p > M/\gcd(q, r)}} \left(1 + \frac1p\right),$$
the products running over primes. -/
theorem card_close_pairs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ q r : ℕ, 0 < q → 0 < r → q ≠ r → ∀ M : ℝ,
      (Nat.gcd q r : ℝ) ≤ 2 * M →
      (((approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
          |(ab.1 : ℝ) * r - ab.2 * q| ≤ 2 * M)).card : ℝ) ≤
        C * M * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ (q / Nat.gcd q r * (r / Nat.gcd q r)).primeFactors.filter
            (fun p : ℕ ↦ M / Nat.gcd q r < (p : ℝ)), (1 + 1 / (p : ℝ)) := by
  obtain ⟨C, hC, h⟩ := card_close_pairs_le_of_lt
  refine ⟨C, hC, fun q r hq hr hqr M hM ↦ ?_⟩
  rcases lt_or_gt_of_ne hqr with hlt | hgt
  · exact h q r hq hlt M hM
  · have h' := h r q hr hgt M (by rwa [Nat.gcd_comm])
    have hcard : ((approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
          |(ab.1 : ℝ) * r - ab.2 * q| ≤ 2 * M)).card =
        ((approxNumerators r ×ˢ approxNumerators q).filter (fun ab : ℕ × ℕ ↦
          |(ab.1 : ℝ) * q - ab.2 * r| ≤ 2 * M)).card := by
      refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · rintro ⟨a, b⟩ hab
        simp only [coe_filter, Set.mem_ofPred_eq, mem_product, Prod.fst_swap,
          Prod.snd_swap] at hab ⊢
        exact ⟨hab.1.symm, by rw [abs_sub_comm]; exact hab.2⟩
      · rintro ⟨a, b⟩ hab
        simp only [coe_filter, Set.mem_ofPred_eq, mem_product, Prod.fst_swap,
          Prod.snd_swap] at hab ⊢
        exact ⟨hab.1.symm, by rw [abs_sub_comm]; exact hab.2⟩
    rw [hcard]
    rw [Nat.gcd_comm r q, mul_comm (r / Nat.gcd q r)] at h'
    calc _ ≤ _ := h'
      _ = _ := by ring

end MathlibExt.NumberTheory.DuffinSchaeffer

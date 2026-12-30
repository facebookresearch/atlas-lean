/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int

@[expose] public section

namespace MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferences

open Finset

private theorem approx_mul (b L H : ℕ) (hL : 0 < L) (hH : 0 < H) :
    ∃ l : ℕ, 0 < l ∧ l ≤ L ∧ ∃ r : ℤ, |r| ≤ H ∧
      (l : ℤ) * b ^ 2 ≡ r [ZMOD (L * H : ℕ)] := by
  let t := L * H
  let g (i : ℕ) := i * b ^ 2 % t
  have hmap : Set.MapsTo (fun i => g i / H) (↑(range (L + 1))) (↑(range L)) := by
    intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr (Nat.mod_lt _ (Nat.mul_pos hL hH)))
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmap
  have key (i j : ℕ) (hi : i ∈ range (L + 1)) (hij : j < i) (he : g i / H = g j / H) :
      ∃ l : ℕ, 0 < l ∧ l ≤ L ∧ ∃ r : ℤ, |r| ≤ H ∧
        (l : ℤ) * b ^ 2 ≡ r [ZMOD (L * H : ℕ)] := by
    simp only [mem_range] at hi
    refine ⟨i - j, by omega, by omega, (g i : ℤ) - g j, ?_, ?_⟩
    · have h₁ := Nat.lt_div_mul_add (a := g i) hH
      have h₂ := Nat.div_mul_le_self (g i) H
      rw [he] at h₁ h₂
      have h₃ := Nat.lt_div_mul_add (a := g j) hH
      have h₄ := Nat.div_mul_le_self (g j) H
      rw [abs_le]
      omega
    · have hg (x : ℕ) : (x : ℤ) * b ^ 2 ≡ g x [ZMOD (L * H : ℕ)] := by
        exact_mod_cast (Nat.mod_modEq (x * b ^ 2) t).symm
      rw [Nat.cast_sub hij.le, sub_mul]
      exact (hg i).sub (hg j)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key j i hj h he.symm
  exact key i j hi h he

private theorem slope_move {t L H b d : ℕ} (ht : t = L * H) (hL : 0 < L) (hH : 0 < H)
    (hd : 0 < d) (hdL : 64 * d ^ 2 ≤ L)
    (good : ∀ l : ℕ, 0 < l → l ≤ L → ∀ r : ℤ, |r| ≤ (L : ℤ) ^ 2 →
      ¬(l : ℤ) * b ^ 2 ≡ r [ZMOD t]) :
    ∃ u v : ℤ, 32 * d * |u| ≤ t ∧ 32 * d * |v| ≤ t ∧
      (d : ℤ) ∣ u ∧ v ≡ -(t : ℤ) [ZMOD d] ∧ u * b ^ 2 + v ≡ 0 [ZMOD t] := by
  obtain ⟨l, hl, hlL, r, hrH, hr⟩ := approx_mul b L H hL hH
  rw [← ht] at hr
  have hrL := lt_of_not_ge (fun h => good l hl hlL r h hr)
  obtain ⟨s, hs, hm⟩ : ∃ s : ℤ, |s| = l ∧ s * b ^ 2 ≡ -|r| [ZMOD t] := by
    rcases le_total 0 r with h | h
    · exact ⟨-l, by simp, by rw [neg_mul, abs_of_nonneg h]; exact hr.neg⟩
    exact ⟨l, by simp, by rw [abs_of_nonpos h, neg_neg]; exact hr⟩
  have ht' : (t : ℤ) = L * (H : ℤ) := by exact_mod_cast ht
  have ht0 : 0 < (t : ℤ) := by rw [ht']; positivity
  have hd' : 64 * (d : ℤ) ^ 2 ≤ L := by exact_mod_cast hdL
  have hr0 : 0 < |r| := lt_of_le_of_lt (sq_nonneg _) hrL
  have hd0 : 0 < (d : ℤ) := by positivity
  have hL0 : 0 < (L : ℤ) := by positivity
  let z := (d : ℤ) * |r|
  have hz : 0 < z := by unfold z; positivity
  let j := (t : ℤ) / z + 1
  have hj : 0 ≤ j := by unfold j; positivity
  have hv₀ : 0 ≤ j * z - t := by
    have := Int.ediv_mul_add_emod t z
    have := Int.emod_lt_of_pos (t : ℤ) hz
    unfold j
    linarith
  have hv₁ : j * z - t ≤ z := by
    unfold j
    linarith [Int.ediv_mul_le (t : ℤ) hz.ne']
  have hv : 32 * d * z ≤ t := by
    unfold z
    calc
      _ = (32 * (d : ℤ) ^ 2) * |r| := by ring
      _ ≤ L * (H : ℤ) := by gcongr; linarith [sq_nonneg (d : ℤ)]
      _ = t := ht'.symm
  refine ⟨j * d * s, j * z - t, ?_, ?_, dvd_mul_of_dvd_left (dvd_mul_left _ _) _, ?_, ?_⟩
  · rw [abs_mul, hs, abs_of_nonneg (show 0 ≤ j * d by positivity)]
    have hdl : 64 * (d : ℤ) * l ≤ |r| := by
      have hd₁ : 64 * (d : ℤ) ≤ L := by nlinarith
      have hl₁ : (l : ℤ) ≤ L := by exact_mod_cast hlL
      exact le_trans (mul_le_mul hd₁ hl₁ (by positivity) (by positivity)) (by nlinarith)
    have hz₁ : z ≤ t := by nlinarith
    have hu := mul_le_mul_of_nonneg_left hdl (show 0 ≤ j * d by positivity)
    unfold z at hv₁ hz₁
    linarith
  · rw [abs_of_nonneg hv₀]
    exact (mul_le_mul_of_nonneg_left hv₁ (by positivity)).trans hv
  · rw [Int.modEq_iff_dvd, show -(t : ℤ) - (j * z - t) = -(j * z) by ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  · rw [mul_assoc]
    refine ((hm.mul_left (j * d)).add_right (j * z - t)).trans ?_
    rw [Int.modEq_iff_dvd, show (0 : ℤ) - (j * d * -|r| + (j * z - t)) = t by unfold z; ring]

private theorem card_linear {s : Finset ℕ} {l t : ℕ} {r : ℤ} (hl : 0 < l) (ht : 0 < t)
    (h : ∀ b ∈ s, b < 2 * t ^ 2 ∧ (l : ℤ) * b ≡ r [ZMOD t]) :
    #s ≤ 2 * l * t := by
  rw [← card_range (2 * l * t)]
  apply card_le_card_of_injOn (fun b => l * b / t)
  · intro b hb
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul ht, show 2 * l * t * t = l * (2 * t ^ 2) by ring]
    exact Nat.mul_lt_mul_of_pos_left (h b hb).1 hl
  · intro a ha b hb he
    have he' : l * a ≡ l * b [MOD t] := by
      exact_mod_cast ((h a ha).2.trans (h b hb).2.symm)
    apply Nat.eq_of_mul_eq_mul_left hl
    change l * a / t = l * b / t at he
    change l * a % t = l * b % t at he'
    exact (Nat.mod_add_div _ _).symm.trans (by rw [he, he', Nat.mod_add_div])

private theorem roots_eq {p k l a b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬p ∣ a) (he : (l : ℤ) * a ^ 2 ≡ (l : ℤ) * b ^ 2 [ZMOD (p ^ k : ℕ)]) :
    (l : ℤ) * b ≡ (l : ℤ) * a [ZMOD (p ^ k : ℕ)] ∨
    (l : ℤ) * b ≡ -((l : ℤ) * a) [ZMOD (p ^ k : ℕ)] := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  simp only [Int.modEq_iff_dvd, Nat.cast_pow] at he ⊢
  by_cases h : (p : ℤ) ∣ (b : ℤ) + a
  · have h' : ¬(p : ℤ) ∣ (b : ℤ) - a := by
      intro hh
      have h2 := dvd_sub h hh
      rw [show (b : ℤ) + a - (b - a) = 2 * a by ring] at h2
      have h2' : p ∣ 2 * a := by exact_mod_cast h2
      exact (not_le.mpr hp2) (Nat.le_of_dvd two_pos ((hp.dvd_mul.mp h2').resolve_right ha))
    right
    apply hp'.pow_dvd_of_dvd_mul_left k h'
    convert dvd_neg.mpr he using 1
    ring
  left
  apply hp'.pow_dvd_of_dvd_mul_left k h
  convert dvd_neg.mpr he using 1
  ring

private theorem card_quadratic {s : Finset ℕ} {l t p k : ℕ} {r : ℤ}
    (hp : p.Prime) (hp2 : 2 < p) (ht : t = p ^ k) (hl : 0 < l)
    (h : ∀ b ∈ s, b < 2 * t ^ 2 ∧ ¬p ∣ b ∧ (l : ℤ) * b ^ 2 ≡ r [ZMOD t]) :
    #s ≤ 4 * l * t := by
  rcases s.eq_empty_or_nonempty with hs | ⟨a, ha⟩
  · simp [hs]
  have ht0 : 0 < t := ht.symm ▸ pow_pos hp.pos k
  let P (b : ℕ) := (l : ℤ) * b ≡ (l : ℤ) * a [ZMOD t]
  have h₁ : #(s.filter P) ≤ 2 * l * t := by
    apply card_linear (r := (l : ℤ) * a) hl ht0
    intro b hb
    obtain ⟨hb, he⟩ := mem_filter.mp hb
    exact ⟨(h b hb).1, he⟩
  have h₂ : #(s.filter (fun b => ¬P b)) ≤ 2 * l * t := by
    apply card_linear (r := -((l : ℤ) * a)) hl ht0
    intro b hb
    obtain ⟨hb, he⟩ := mem_filter.mp hb
    refine ⟨(h b hb).1, ?_⟩
    have h₀ := ((h a ha).2.2.trans (h b hb).2.2.symm)
    unfold P at he
    rw [ht] at h₀ he ⊢
    exact (roots_eq hp hp2 (h a ha).2.1 h₀).resolve_left he
  rw [← card_filter_add_card_filter_not P]
  linarith

private def bad (t p L : ℕ) : Finset ℕ :=
  (Icc 1 L).biUnion fun l => (Icc (-(L : ℤ) ^ 2) ((L : ℤ) ^ 2)).biUnion fun r =>
    (range (2 * t ^ 2)).filter fun b => ¬p ∣ b ∧ (l : ℤ) * b ^ 2 ≡ r [ZMOD t]

private theorem card_bad {p k t L : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ht : t = p ^ k)
    (hL : 1 ≤ L) : #(bad t p L) ≤ 12 * L ^ 4 * t := by
  unfold bad
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _l ∈ Icc 1 L, ∑ _r ∈ Icc (-(L : ℤ) ^ 2) ((L : ℤ) ^ 2), 4 * L * t := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hl₁, hl₂⟩ := mem_Icc.mp hl
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro r _
      refine (card_quadratic (r := r) hp hp2 ht hl₁ ?_).trans (by gcongr)
      intro b hb
      simpa [mem_filter] using hb
    _ ≤ 12 * L ^ 4 * t := by
      have hcard : #(Icc (-(L : ℤ) ^ 2) ((L : ℤ) ^ 2)) ≤ 3 * L ^ 2 := by
        rw [Int.card_Icc]
        have : 1 ≤ (L : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
        rw [← Nat.cast_pow] at this ⊢
        omega
      simp only [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      calc
        _ ≤ L * (3 * L ^ 2 * (4 * L * t)) := by gcongr
        _ = _ := by ring

private theorem shift_index {a b t d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : d.Prime)
    (hadt : Nat.Coprime (a * t) d) :
    ∃ h : ℕ, h < d ∧ (a : ℤ) * (b - (h : ℤ) * (t : ℤ) ^ 2) ≡ 1 [ZMOD d] := by
  have hco : Nat.Coprime (a * t ^ 2) d := by
    rw [show a * t ^ 2 = a * t * t by ring]
    exact hadt.mul_left (hadt.of_dvd_left (dvd_mul_left _ _))
  obtain ⟨z, hz, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hd.one_lt
  have he' : a * t ^ 2 * z ≡ 1 [MOD d] := he.trans (Nat.mod_eq_of_lt hd.one_lt).symm
  let h := z * (a * b - 1) % d
  refine ⟨h, Nat.mod_lt _ hd.pos, ?_⟩
  have h₁ : a * t ^ 2 * h ≡ a * b - 1 [MOD d] := by
    refine ((Nat.mod_modEq _ _).mul_left _).trans ?_
    rw [← mul_assoc]
    simpa only [one_mul] using he'.mul_right (a * b - 1)
  have h₂ : (a : ℤ) * t ^ 2 * h ≡ (a : ℤ) * b - 1 [ZMOD d] := by
    have h₃ := Int.natCast_modEq_iff.mpr h₁
    rw [Nat.cast_sub (Nat.mul_pos ha hb)] at h₃
    push_cast at h₃
    exact h₃
  rw [Int.modEq_iff_dvd] at h₂ ⊢
  convert dvd_neg.mpr h₂ using 1
  ring

private theorem shift_pair {a b t d h : ℕ} {u v : ℤ}
    (hpair : a * b ≡ 1 [MOD t ^ 2])
    (hstep : u * (b : ℤ) ^ 2 + v ≡ 0 [ZMOD t])
    (hdu : (d : ℤ) ∣ u) (hdv : v ≡ -(t : ℤ) [ZMOD d])
    (hh : (a : ℤ) * (b - (h : ℤ) * (t : ℤ) ^ 2) ≡ 1 [ZMOD d]) :
    ((a : ℤ) + h * t * u) * (b + h * t * v) ≡ 1 [ZMOD (t ^ 2 : ℕ)] ∧
    ((a : ℤ) + h * t * u) * (b + h * t * v) ≡ 1 [ZMOD d] := by
  have h₀ := Int.natCast_modEq_iff.mpr hpair
  push_cast at h₀ ⊢
  have h₁ : (a : ℤ) * b ≡ 1 [ZMOD t] := h₀.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  have h₂ : u * b + a * v ≡ 0 [ZMOD t] := by
    have he := ((h₁.symm.mul_left (u * b)).add_right (a * v))
    rw [mul_one, show u * b * (a * b) + a * v = a * (u * (b : ℤ) ^ 2 + v) by ring] at he
    exact he.trans (by simpa using hstep.mul_left a)
  constructor
  · have h₃ : (t : ℤ) * (u * b + a * v) ≡ 0 [ZMOD (t : ℤ) ^ 2] := by
      simpa [sq] using (h₂.mul_left' (c := (t : ℤ)))
    have h₄ : (t : ℤ) ^ 2 * (h ^ 2 * u * v) ≡ 0 [ZMOD (t : ℤ) ^ 2] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    convert (h₀.add (h₃.mul_left h)).add h₄ using 1 <;> ring
  · have h₃ := (Int.modEq_zero_iff_dvd.mpr hdu).mul_left ((h : ℤ) * t)
    have h₄ := hdv.mul_left ((h : ℤ) * t)
    refine ((h₃.add_left (a : ℤ)).mul (h₄.add_left (b : ℤ))).trans ?_
    convert hh using 1
    ring

private theorem move_inside {x h t d : ℕ} {u : ℤ}
    (hx : 33 * t ^ 2 ≤ 32 * x ∧ 32 * x < 63 * t ^ 2) (hh : h < d)
    (hu : 32 * d * |u| ≤ t) :
    ∃ y ∈ Ico (t ^ 2) (2 * t ^ 2), (y : ℤ) = x + h * t * u := by
  have hs : 32 * |(h : ℤ) * t * u| ≤ (t : ℤ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (h : ℤ) * t by positivity)]
    have hhd : (h : ℤ) ≤ d := by exact_mod_cast hh.le
    calc
      _ ≤ 32 * ((d : ℤ) * t * |u|) := by gcongr
      _ = t * (32 * d * |u|) := by ring
      _ ≤ _ := by rw [sq]; gcongr
  rw [← abs_of_pos (by decide : (0 : ℤ) < 32), ← abs_mul, abs_le] at hs
  have hx₁ : 33 * (t : ℤ) ^ 2 ≤ 32 * x := by exact_mod_cast hx.1
  have hx₂ : 32 * (x : ℤ) < 63 * t ^ 2 := by exact_mod_cast hx.2
  have hlow : (t : ℤ) ^ 2 ≤ (x : ℤ) + h * t * u := by linarith
  have hhi : (x : ℤ) + h * t * u < 2 * (t : ℤ) ^ 2 := by linarith
  refine ⟨((x : ℤ) + h * t * u).toNat, mem_Ico.mpr ?_, Int.toNat_of_nonneg (by nlinarith)⟩
  rw [← Nat.cast_pow] at hlow hhi
  omega

private def pairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico m (2 * m)) ×ˢ (Ico m (2 * m))).filter fun x => x.1 * x.2 ≡ 1 [MOD m]

private theorem mem_pairs {m : ℕ} {x : ℕ × ℕ} : x ∈ pairs m ↔
    (m ≤ x.1 ∧ x.1 < 2 * m) ∧ (m ≤ x.2 ∧ x.2 < 2 * m) ∧ x.1 * x.2 ≡ 1 [MOD m] := by
  simp [pairs, and_assoc]

private theorem pairs_fst (m : ℕ) : Set.InjOn Prod.fst (↑(pairs m) : Set (ℕ × ℕ)) := by
  rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy (he : a = a')
  subst a'
  obtain ⟨-, hb, hx'⟩ := mem_pairs.mp hx
  obtain ⟨-, hb', hy'⟩ := mem_pairs.mp hy
  have h := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_of_mul_modEq_one _ hx').symm
    (hx'.trans hy'.symm)
  exact Prod.ext rfl (h.eq_of_abs_lt (by rw [abs_lt]; dsimp at *; omega))

private theorem pairs_snd (m : ℕ) : Set.InjOn Prod.snd (↑(pairs m) : Set (ℕ × ℕ)) := by
  rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy (he : b = b')
  subst b'
  obtain ⟨ha, -, hx'⟩ := mem_pairs.mp hx
  obtain ⟨ha', -, hy'⟩ := mem_pairs.mp hy
  have hco : Nat.Coprime b m := Nat.coprime_of_mul_modEq_one a (by rw [mul_comm]; exact hx')
  have h := Nat.ModEq.cancel_right_of_coprime hco.symm (hx'.trans hy'.symm)
  exact Prod.ext (h.eq_of_abs_lt (by rw [abs_lt]; dsimp at *; omega)) rfl

private theorem card_pairs {m : ℕ} (hm : 1 < m) : m.totient ≤ #(pairs m) := by
  rw [Nat.totient_eq_card_coprime]
  apply card_le_card_of_surjOn (fun x : ℕ × ℕ => x.1 % m)
  intro a ha
  obtain ⟨ha, hc⟩ := mem_filter.mp ha
  have ha' := mem_range.mp ha
  obtain ⟨b, hb, hab⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hm
  have h (x : ℕ) : m + x ≡ x [MOD m] := by simp [Nat.ModEq]
  refine ⟨(m + a, m + b), mem_pairs.mpr ⟨by dsimp; omega, by dsimp; omega, ?_⟩, ?_⟩
  · exact ((h a).mul (h b)).trans (hab.trans (Nat.mod_eq_of_lt hm).symm)
  change (m + a) % m = a
  simp [Nat.mod_eq_of_lt ha']

private def omitted (m d : ℕ) :=
  (Ico m (m + m / 32 + 1) ∪ Ico (2 * m - m / 32 - 1) (2 * m)) ∪
    (range (2 * m)).filter (d ∣ ·)

private theorem card_omitted (m d : ℕ) (hm : 128 ≤ m) (hd : 64 ≤ d) :
    8 * #(omitted m d) ≤ m := by
  have h : #((range (2 * m)).filter (d ∣ ·)) ≤ m / 32 + 1 := by
    rw [← card_range (m / 32 + 1)]
    apply card_le_card_of_injOn (fun x => x / d)
    · intro x hx
      have h₀ := mem_range.mp (mem_filter.mp hx).1
      have h₁ := Nat.div_mul_le_self x d
      have h₂ := Nat.mul_le_mul_left (x / d) hd
      apply mem_range.mpr
      change x / d < m / 32 + 1
      omega
    · intro x hx y hy he
      dsimp at he
      have h₁ := Nat.div_mul_cancel (mem_filter.mp hx).2
      have h₂ := Nat.div_mul_cancel (mem_filter.mp hy).2
      rw [he, h₂] at h₁
      exact h₁.symm
  unfold omitted
  have h' := card_union_le (Ico m (m + m / 32 + 1)) (Ico (2 * m - m / 32 - 1) (2 * m))
  apply le_trans (Nat.mul_le_mul_left 8 (card_union_le _ _))
  rw [Nat.card_Ico, Nat.card_Ico] at h'
  omega

private theorem not_omitted {m d x : ℕ} (hx : m ≤ x ∧ x < 2 * m) (he : x ∉ omitted m d) :
    (33 * m ≤ 32 * x ∧ 32 * x < 63 * m) ∧ ¬d ∣ x := by
  simp only [omitted, mem_union, mem_Ico, mem_filter, mem_range] at he
  omega

private theorem many_pairs {p k t L d : ℕ} (hp : p.Prime) (hp' : 64 ≤ p)
    (hk : 0 < k) (ht : t = p ^ k) (hL : 0 < L) (hb : 192 * L ^ 4 ≤ t) (hd : 64 ≤ d) :
    t ^ 2 ≤ 2 * #((pairs (t ^ 2)).filter (fun x => x.1 ∉ omitted (t ^ 2) d ∧
      x.2 ∉ omitted (t ^ 2) d ∧ x.2 ∉ bad t p L)) := by
  let m := t ^ 2
  have hm : 128 ≤ m := by
    have h : 1 ≤ L ^ 4 := one_le_pow₀ hL
    unfold m
    nlinarith
  have hcard : 16 * #(bad t p L) ≤ m := by
    apply le_trans (Nat.mul_le_mul_left 16 (card_bad hp (by omega) ht hL))
    unfold m
    nlinarith [Nat.mul_le_mul_right t hb]
  have hmany : 8 * m ≤ 9 * #(pairs m) := by
    apply le_trans _ (Nat.mul_le_mul_left 9 (card_pairs (by omega)))
    have he : m = p ^ (k * 2 - 1 + 1) := by
      unfold m
      rw [ht, ← pow_mul, Nat.sub_add_cancel (by omega)]
    rw [he, Nat.totient_prime_pow_succ hp, pow_succ]
    linarith [Nat.mul_le_mul_left (p ^ (k * 2 - 1)) (show 8 * p ≤ 9 * (p - 1) by omega)]
  let A := omitted m d
  let B := bad t p L
  have hA : 8 * #A ≤ m := card_omitted _ _ hm hd
  have h₁ : #((pairs m).filter (fun x => x.1 ∈ A)) ≤ #A :=
    card_le_card_of_injOn Prod.fst (fun _ h => (mem_filter.mp h).2)
      ((pairs_fst m).mono (fun _ h => (mem_filter.mp h).1))
  have h₂ : #((pairs m).filter (fun x => x.2 ∈ A ∪ B)) ≤ #(A ∪ B) :=
    card_le_card_of_injOn Prod.snd (fun _ h => (mem_filter.mp h).2)
      ((pairs_snd m).mono (fun _ h => (mem_filter.mp h).1))
  let P (x : ℕ × ℕ) := x.1 ∉ A ∧ x.2 ∉ A ∧ x.2 ∉ B
  have h₃ : #((pairs m).filter (fun x => ¬P x)) ≤ #A + #(A ∪ B) := by
    refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂))
    intro x hx
    simp only [P, mem_filter, mem_union] at hx ⊢
    tauto
  have h₄ := card_filter_add_card_filter_not (s := pairs m) P
  change m ≤ 2 * #((pairs m).filter P)
  change 16 * #B ≤ m at hcard
  have := card_union_le A B
  omega

private theorem card_shift {S T : Finset (ℕ × ℕ)} {t d : ℕ} (u v : ℕ → ℤ)
    (h : ∀ x ∈ S, ∃ y ∈ T, ∃ h ∈ range d,
      (y.1 : ℤ) = x.1 + h * t * u (x.2 % t) ∧ (y.2 : ℤ) = x.2 + h * t * v (x.2 % t)) :
    #S ≤ #T * d := by
  choose! y hy j hj hex using h
  rw [← card_range d, ← card_product]
  apply card_le_card_of_injOn fun x => (y x, j x)
  · intro x hx
    exact mem_product.mpr ⟨hy x hx, hj x hx⟩
  · intro x hx z hz he
    obtain ⟨hey, hej⟩ := Prod.mk.inj he
    obtain ⟨h₁, h₂⟩ := hex x hx
    obtain ⟨h₃, h₄⟩ := hex z hz
    rw [hey, hej] at h₁ h₂
    have hmod (a b c : ℕ) (w : ℤ) (h : (a : ℤ) = b + c * t * w) : b ≡ a [MOD t] := by
      rw [Nat.modEq_iff_dvd, h, add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hh : x.2 % t = z.2 % t := (hmod _ _ _ _ h₂).trans (hmod _ _ _ _ h₄).symm
    rw [hh] at h₁ h₂
    exact Prod.ext (by omega) (by omega)

private theorem pairs_with_prime {p k t L H d : ℕ} (hp : p.Prime) (hp' : 64 ≤ p)
    (hk : 0 < k) (ht : t = p ^ k) (hLH : t = L * H) (hL : 0 < L) (hH : 0 < H)
    (hb : 192 * L ^ 4 ≤ t) (hd : d.Prime) (hd' : 64 ≤ d) (hne : p ≠ d)
    (hdL : 64 * d ^ 2 ≤ L) :
    t ^ 2 ≤ 2 * (#((pairs (t ^ 2)).filter fun x => x.1 * x.2 ≡ 1 [MOD d]) * d) := by
  let G (b : ℕ) := ∀ l : ℕ, 0 < l → l ≤ L → ∀ r : ℤ, |r| ≤ (L : ℤ) ^ 2 →
    ¬(l : ℤ) * b ^ 2 ≡ r [ZMOD t]
  have hmove (b : ℕ) (h : G b) := slope_move hLH hL hH hd.pos hdL h
  choose! u v huv using hmove
  refine (many_pairs hp hp' hk ht hL hb hd').trans
    (Nat.mul_le_mul_left _ (card_shift (t := t) u v ?_))
  intro x hx
  obtain ⟨hx, h₁, h₂, h₃⟩ := mem_filter.mp hx
  obtain ⟨ha, hb', hpair⟩ := mem_pairs.mp hx
  obtain ⟨ha', hda⟩ := not_omitted ha h₁
  have hbp : ¬p ∣ x.2 := by
    have hco := Nat.coprime_of_mul_modEq_one x.1 (show x.2 * x.1 ≡ 1 [MOD t ^ 2] by
      rw [mul_comm]; exact hpair)
    refine hp.coprime_iff_not_dvd.mp (hco.symm.of_dvd_left ?_)
    rw [ht, ← pow_mul]
    exact dvd_pow_self _ (by positivity)
  have hG : G (x.2 % t) := by
    intro l hl hlL r hr hr'
    apply h₃
    apply mem_biUnion.mpr
    refine ⟨l, mem_Icc.mpr ⟨hl, hlL⟩, mem_biUnion.mpr ⟨r, mem_Icc.mpr (abs_le.mp hr),
      mem_filter.mpr ⟨mem_range.mpr hb'.2, hbp, ?_⟩⟩⟩
    exact (((Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).pow 2).mul_left _).symm.trans hr'
  obtain ⟨hu, hv, hdu, hdv, hstep⟩ := huv _ hG
  have ht0 := Nat.mul_pos hL hH
  have ht' : 0 < t := by omega
  have hcop : Nat.Coprime (x.1 * t) d := by
    apply (hd.coprime_iff_not_dvd.mpr hda).symm.mul_left
    rw [ht]
    exact ((Nat.coprime_primes hp hd).mpr hne).pow_left k
  obtain ⟨j, hj, he⟩ := shift_index (lt_of_lt_of_le (by positivity) ha.1)
    (lt_of_lt_of_le (by positivity) hb'.1) hd hcop
  obtain ⟨a, ham, hā⟩ := move_inside ha' hj hu
  obtain ⟨b, hbm, hbb⟩ := move_inside (not_omitted hb' h₂).1 hj hv
  have hcong := ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq x.2 t)).pow 2).mul_left (u (x.2 % t))
  have hpair' := shift_pair hpair ((hcong.symm.add_right _).trans hstep) hdu hdv he
  rw [← hā, ← hbb] at hpair'
  refine ⟨(a, b), mem_filter.mpr ⟨mem_pairs.mpr ⟨mem_Ico.mp ham, mem_Ico.mp hbm, ?_⟩,
    ?_⟩, j, mem_range.mpr hj, hā, hbb⟩
  · exact_mod_cast hpair'.1
  exact_mod_cast hpair'.2

private theorem sum_primes_le {F : ℕ → ℝ}
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → F (a * b) = F a + F b)
    (hnn : ∀ a : ℕ, 0 < a → 0 ≤ F a) {y : ℕ} (hy : 0 < y)
    {S : Finset ℕ} (h : S ⊆ y.primeFactors) : ∑ d ∈ S, F d ≤ F y := by
  have hdiv : ∏ p ∈ S, p ∣ y := (prod_dvd_prod_of_subset _ _ _ h).trans y.prod_primeFactors_dvd
  have hp : 0 < ∏ p ∈ S, p := Nat.pos_of_dvd_of_pos hdiv hy
  have he (T : Finset ℕ) (ht : 0 < ∏ p ∈ T, p) : ∑ p ∈ T, F p = F (∏ p ∈ T, p) := by
    induction T using Finset.induction_on with
    | empty =>
      have := hf 1 1 one_pos one_pos
      simp at this
      simp [this]
    | @insert a T ha ih =>
      rw [prod_insert ha] at ht
      have ha0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul ht.ne')
      have ht0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul ht.ne')
      rw [sum_insert ha, prod_insert ha, ih ht0, hf _ _ ha0 ht0]
  obtain ⟨q, hq⟩ := hdiv
  have hq0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hq ▸ hy.ne' : (∏ p ∈ S, p) * q ≠ 0))
  rw [he S hp, hq, hf _ _ hp hq0]
  exact le_add_of_nonneg_right (hnn _ hq0)

private theorem pair_lower {F : ℕ → ℝ}
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → F (a * b) = F a + F b)
    (hnn : ∀ a : ℕ, 0 < a → 0 ≤ F a) {C : ℝ}
    (hc : ∀ n : ℕ, 0 < n → |F (n + 1) - F n| < C)
    {m : ℕ} (hm : 1 < m) {S : Finset ℕ} (h : ∀ d ∈ S, d.Prime ∧ Nat.Coprime d m)
    (x : ℕ × ℕ) (hx : x ∈ pairs m) :
    F m + (∑ d ∈ S, if x.1 * x.2 ≡ 1 [MOD d] then F d else 0) ≤ F x.1 + F x.2 + C := by
  obtain ⟨ha, hb, he⟩ := mem_pairs.mp hx
  have hprod := one_lt_mul_of_lt_of_le (hm.trans_le ha.1) ((hm.trans_le hb.1).le)
  have hdvd := (Nat.modEq_iff_dvd' hprod.le).mp he.symm
  obtain ⟨y, hy⟩ := hdvd
  have hy' : 0 < y := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hy; omega
  have hm' := zero_lt_one.trans hm
  have hxy : m * y + 1 = x.1 * x.2 := by omega
  have hs := hc _ (Nat.mul_pos hm' hy')
  rw [hxy, hf _ _ (by omega) (by omega), hf _ _ hm' hy', abs_lt] at hs
  rw [← sum_filter]
  have hsum : ∑ d ∈ S.filter (fun d => x.1 * x.2 ≡ 1 [MOD d]), F d ≤ F y := by
    apply sum_primes_le hf hnn hy'
    intro d hd
    obtain ⟨hd₁, hd₂⟩ := mem_filter.mp hd
    obtain ⟨hdp, hdco⟩ := h d hd₁
    refine Nat.mem_primeFactors.mpr ⟨hdp, hdco.dvd_of_dvd_mul_left ?_, hy'.ne'⟩
    rw [← hy]
    exact (Nat.modEq_iff_dvd' hprod.le).mp hd₂.symm
  linarith

private theorem pair_weight {F : ℕ → ℝ} (hnn : ∀ a : ℕ, 0 < a → 0 ≤ F a)
    {m : ℕ} {S : Finset ℕ}
    (hh : ∀ d ∈ S, 0 < d ∧ m ≤ 2 * (#((pairs m).filter fun x => x.1 * x.2 ≡ 1 [MOD d]) * d)) :
    m / (2 : ℝ) * (∑ d ∈ S, F d / d) ≤
      ∑ x ∈ pairs m, ∑ d ∈ S, if x.1 * x.2 ≡ 1 [MOD d] then F d else 0 := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd0, h⟩ := hh d hd
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h' : (m : ℝ) ≤ 2 * (#((pairs m).filter fun x => x.1 * x.2 ≡ 1 [MOD d]) * (d : ℝ)) := by
    exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right h' (hnn d hd0)]

private theorem weight_bound {F : ℕ → ℝ}
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → F (a * b) = F a + F b)
    (hnn : ∀ a : ℕ, 0 < a → 0 ≤ F a) {C : ℝ}
    (hc : ∀ n : ℕ, 0 < n → |F (n + 1) - F n| < C)
    {m : ℕ} (hm : 1 < m) {S : Finset ℕ} (h : ∀ d ∈ S, d.Prime ∧ Nat.Coprime d m)
    (hh : ∀ d ∈ S, m ≤ 2 * (#((pairs m).filter fun x => x.1 * x.2 ≡ 1 [MOD d]) * d)) :
    m.totient * F m + m / (2 : ℝ) * (∑ d ∈ S, F d / d) ≤
      2 * (∑ n ∈ Ico m (2 * m), F n) + m * C := by
  have hsum := sum_le_sum (pair_lower hf hnn hc hm h)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hweight := pair_weight hnn (fun d hd => ⟨(h d hd).1.pos, hh d hd⟩)
  have hm' : 0 < m := by omega
  have hb (g : ℕ × ℕ → ℕ) (hg : Set.InjOn g (↑(pairs m) : Set (ℕ × ℕ)))
      (hmem : ∀ x ∈ pairs m, g x ∈ Ico m (2 * m)) :
      ∑ x ∈ pairs m, F (g x) ≤ ∑ n ∈ Ico m (2 * m), F n := by
    rw [← sum_image hg]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem)
      (fun n hn _ => hnn _ (hm'.trans_le (mem_Ico.mp hn).1))
  have hfst (x : ℕ × ℕ) (hx : x ∈ pairs m) : x.1 ∈ Ico m (2 * m) :=
    mem_Ico.mpr (mem_pairs.mp hx).1
  have hfst' := hb _ (pairs_fst m) hfst
  have hsnd' := hb _ (pairs_snd m) fun x hx => mem_Ico.mpr (mem_pairs.mp hx).2.1
  have hcard : #(pairs m) ≤ m := by
    simpa [Nat.card_Ico, two_mul] using
      (card_le_card_of_injOn Prod.fst (s := pairs m) (t := Ico m (2 * m))
        (fun x hx => hfst x hx) (pairs_fst m))
  have hc0 := (abs_nonneg _).trans_lt (hc 1 one_pos)
  have h₁ : (m.totient : ℝ) ≤ #(pairs m) := by exact_mod_cast card_pairs hm
  have h₂ : (#(pairs m) : ℝ) ≤ m := by exact_mod_cast hcard
  linarith [mul_le_mul_of_nonneg_right h₁ (hnn m hm'), mul_le_mul_of_nonneg_right h₂ hc0.le]

/- For `m = p^(32k)` with `p ≥ 64` prime and `k > 0`, the mean of a nonnegative
completely additive function with steps bounded by `C` on `[m, 2m)` bounds its value at `m`
and a weighted sum of its values at primes in `[64,p^k]` other than `p`. -/
theorem inverse_pair_bound {F : ℕ → ℝ}
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → F (a * b) = F a + F b)
    (hnn : ∀ a : ℕ, 0 < a → 0 ≤ F a) {C : ℝ}
    (hc : ∀ n : ℕ, 0 < n → |F (n + 1) - F n| < C)
    {p k m : ℕ} (hp : p.Prime) (hp' : 64 ≤ p) (hk : 0 < k) (hm : m = (p ^ k) ^ 32)
    {S : Finset ℕ} (hS : ∀ d ∈ S, d.Prime ∧ 64 ≤ d ∧ p ≠ d ∧ d ≤ p ^ k) :
    m.totient * F m + m / (2 : ℝ) * (∑ d ∈ S, F d / d) ≤
      2 * (∑ n ∈ Ico m (2 * m), F n) + m * C := by
  let D := p ^ k
  have hD : 64 ≤ D := hp'.trans (Nat.le_self_pow hk.ne' _)
  have hD0 : 0 < D := by omega
  have hm0 : 1 < m := by rw [hm]; exact one_lt_pow₀ (one_lt_pow₀ hp.one_lt hk.ne') (by decide)
  apply weight_bound hf hnn hc hm0
  · intro d hd
    obtain ⟨hdp, -, hne, -⟩ := hS d hd
    rw [hm]
    exact ⟨hdp, (((Nat.coprime_primes hp hdp).mpr hne).symm.pow_right k).pow_right 32⟩
  intro d hd
  obtain ⟨hdp, hd', hne, hle⟩ := hS d hd
  have hb : 192 * (D ^ 3) ^ 4 ≤ D ^ 16 := by
    rw [← pow_mul, show D ^ 16 = D ^ 4 * D ^ 12 by ring]
    exact Nat.mul_le_mul_right _ (show 192 ≤ D ^ 4 from le_trans
      (show 192 ≤ 64 ^ 4 by decide) (by gcongr))
  have hdl : 64 * d ^ 2 ≤ D ^ 3 := by
    rw [pow_succ' D 2]
    exact Nat.mul_le_mul hD (Nat.pow_le_pow_left hle _)
  rw [show m = (D ^ 16) ^ 2 from hm.trans (pow_mul D 16 2)]
  exact pairs_with_prime hp hp' (by positivity : 0 < k * 16) (pow_mul _ _ _).symm
    (show D ^ 16 = D ^ 3 * D ^ 13 by ring) (by positivity) (by positivity) hb hdp hd' hne hdl

end MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferences

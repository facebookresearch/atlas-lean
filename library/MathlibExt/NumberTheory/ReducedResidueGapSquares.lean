/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Squared gaps between reduced residues (Erdős Problem 220)

Erdős Problem 220: let `n ≥ 1` and `a₁ < ⋯ < a_φ(n)` be the integers `1 ≤ m < n` coprime to `n`. Is
`∑_{1 ≤ k < φ(n)} (aₖ₊₁ - aₖ)² ≪ n² / φ(n)`?
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.PSeries
import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens

@[expose] public section

namespace MathlibExt.NumberTheory.ReducedResidueGapSquaresErdosProblem220Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #220, https://www.erdosproblems.com/220 (status PROVED
(LEAN)). UnsolvedMath record UM-30006773 (`EP-220`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The residues are listed in increasing order and the gaps are those of consecutive entries; the
implied constant is absolute. Compared with the formal-conjectures statement
`ErdosProblems/220.lean` (equivalent, there with `C > 0`; no code imported).
-/

/-- The integers `1 ≤ m < n` coprime to `n`, in increasing order: `a₁ < ⋯ < a_φ(n)`. -/
def sortedTotatives (n : ℕ) : List ℕ :=
  ((Finset.Ico 1 n).filter (fun m => Nat.Coprime m n)).sort (· ≤ ·)

/-- The sum of the squared gaps `∑ₖ (aₖ₊₁ - aₖ)²` of a list `a₁, a₂, …`, with truncated natural
subtraction: a gap with `aₖ₊₁ < aₖ` counts as `0`. -/
def sumSquaredGaps (l : List ℕ) : ℕ :=
  (List.zipWith (fun a b => (b - a) ^ 2) l l.tail).sum

/-- Erdős Problem 220: with `a₁ < ⋯ < a_φ(n)` the integers in `[1, n)` coprime to `n`,
`∑_{1 ≤ k < φ(n)} (aₖ₊₁ - aₖ)² ≪ n² / φ(n)` for all `n ≥ 1`. -/
def reducedResidueSquaredGapsBound : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (sumSquaredGaps (sortedTotatives n) : ℝ) ≤ C * (n : ℝ) ^ 2 / (Nat.totient n : ℝ)

open Finset

section Windows

/- The number of `j ∈ [1, h]` with `m + j` coprime to `n`. -/
private def windowCount (n h m : ℕ) : ℕ :=
  ((Icc 1 h).filter (fun j => Nat.Coprime (m + j) n)).card

/- The number of `m < n` such that none of `m + 1, …, m + h` is coprime to `n`. -/
private def coveredCount (n h : ℕ) : ℕ :=
  ((range n).filter (fun m => windowCount n h m = 0)).card

private noncomputable def density (n : ℕ) : ℝ := (Nat.totient n : ℝ) / n

private noncomputable def dev (n h m : ℕ) : ℝ := windowCount n h m - (h : ℝ) * density n

private def hits (n p h a m : ℕ) : ℕ :=
  (((Icc 1 h).filter fun j => Nat.Coprime (m + j) n).filter fun j => p ∣ a + j).card

private noncomputable def loss (n p h a m : ℕ) : ℝ :=
  (hits n p h a m : ℝ) - h / (p : ℝ) * density n

private lemma density_pos {n : ℕ} (hn : 0 < n) : 0 < density n := by
  have := Nat.totient_pos.mpr hn
  unfold density
  positivity

private lemma density_le_one {n : ℕ} (hn : 0 < n) : density n ≤ 1 := by
  rw [density, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.totient_le n

private lemma density_mul {p n : ℕ} (hp : p.Prime) (hc : p.Coprime n) :
    density (p * n) = (1 - 1 / (p : ℝ)) * density n := by
  have hp0 := hp.pos
  rw [density, density, Nat.totient_mul hc, Nat.totient_prime hp]
  push_cast [Nat.cast_sub hp.one_lt.le]
  rw [mul_div_mul_comm, sub_div, div_self (by positivity : (p : ℝ) ≠ 0)]

private lemma density_repeat {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    density (p * n) = density n := by
  have hp0 := hp.pos
  rw [density, density, Nat.totient_mul_of_dvd hd]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity : (p : ℝ) ≠ 0)]

private lemma windowCount_repeat {p n : ℕ} (hd : p ∣ n) (h m : ℕ) :
    windowCount (p * n) h m = windowCount n h m := by
  unfold windowCount
  congr 1
  apply filter_congr
  intro j _
  rw [Nat.coprime_mul_iff_right]
  exact and_iff_right_of_imp (fun H => H.of_dvd_right hd)

private lemma window_mod (n h m : ℕ) :
    (Icc 1 h).filter (fun j => Nat.Coprime (m % n + j) n) =
      (Icc 1 h).filter (fun j => Nat.Coprime (m + j) n) := by
  apply filter_congr
  intro j _
  have e : m + j = m % n + j + n * (m / n) := by have := Nat.div_add_mod m n; omega
  rw [e, Nat.coprime_add_mul_left_left]

private lemma windowCount_mod (n h m : ℕ) : windowCount n h (m % n) = windowCount n h m := by
  rw [windowCount, window_mod, windowCount]

private lemma sum_blocks (f : ℕ → ℝ) (p n : ℕ) :
    ∑ m ∈ range (p * n), f m = ∑ a ∈ range p, ∑ b ∈ range n, f (p * b + a) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private lemma sum_repeat (f : ℕ → ℝ) (p n : ℕ) (hf : ∀ m, f (m % n) = f m) :
    ∑ m ∈ range (p * n), f m = p * ∑ m ∈ range n, f m := by
  rw [Nat.mul_comm, sum_blocks]
  simp_rw [show ∀ a b, f (n * b + a) = f a from fun a b => by
    rw [← hf (n * b + a), Nat.mul_add_mod, hf]]
  simp [nsmul_eq_mul, ← mul_sum]

private lemma sum_affine (f : ℕ → ℝ) {p n : ℕ} (hn : 0 < n) (hc : p.Coprime n) (a : ℕ)
    (hf : ∀ m, f (m % n) = f m) :
    ∑ b ∈ range n, f (p * b + a) = ∑ m ∈ range n, f m := by
  let g := fun b => (p * b + a) % n
  have hi : Set.InjOn g (range n) := by
    intro b hb c hc' he
    have eq : p * b + a ≡ p * c + a [MOD n] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl a) eq)).eq_of_lt_of_lt
      (mem_range.mp hb) (mem_range.mp hc')
  have he : (range n).image g = range n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun b _ => mem_range.mpr (Nat.mod_lt _ hn)
    · rw [card_image_of_injOn hi]
  calc
    _ = ∑ b ∈ range n, f (g b) := sum_congr rfl fun b _ => (hf _).symm
    _ = _ := by rw [← sum_image hi, he]

private lemma sum_hits {p : ℕ} (hp : 0 < p) (n h m : ℕ) :
    ∑ a ∈ range p, hits n p h a m = windowCount n h m := by
  unfold hits windowCount
  conv_rhs => rw [card_eq_sum_ones]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let a := (p - j % p) % p
  have ha : a < p := Nat.mod_lt _ hp
  have hd : p ∣ a + j := by
    rw [← Nat.modEq_zero_iff_dvd]
    have he : (p - j % p) + j % p = p := Nat.sub_add_cancel (Nat.mod_lt j hp).le
    calc a + j ≡ (p - j % p) + j % p [MOD p] :=
          (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm
      _ ≡ 0 [MOD p] := by rw [he, Nat.modEq_zero_iff_dvd]
  rw [sum_eq_single_of_mem a (mem_range.mpr ha), ite_eq_left hd]
  intro b hb hba
  exact ite_eq_right fun hbj => hba <| (Nat.ModEq.add_right_cancel (Nat.ModEq.refl j)
    ((Nat.modEq_zero_iff_dvd.mpr hbj).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)).eq_of_lt_of_lt
      (mem_range.mp hb) ha

private lemma aligned_hits {p n : ℕ} (hp : 0 < p) (hc : p.Coprime n) (h a b : ℕ) (ha : a < p) :
    hits n p h a (p * b + a) = windowCount n ((h + a) / p) b := by
  unfold hits windowCount
  symm
  refine card_bij (fun j _ => j * p - a) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hp] at hj ⊢
    have hle : p ≤ j * p := by simpa using Nat.mul_le_mul_right p hj.1.1
    have he : a + (j * p - a) = j * p := by omega
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by rw [he]; exact dvd_mul_left _ _⟩
    rw [add_assoc, he, mul_comm j, ← mul_add, Nat.coprime_mul_iff_left]
    exact ⟨hc, hj.2⟩
  · intro j hj k hk he
    simp only [mem_filter, mem_Icc] at hj hk
    have hj' : p ≤ j * p := by simpa using Nat.mul_le_mul_right p hj.1.1
    have hk' : p ≤ k * p := by simpa using Nat.mul_le_mul_right p hk.1.1
    exact Nat.eq_of_mul_eq_mul_right hp (by omega)
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    obtain ⟨k, hk⟩ := hj.2
    rw [mul_comm] at hk
    refine ⟨k, ?_, by omega⟩
    simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hp]
    refine ⟨⟨Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hk; omega), by omega⟩, ?_⟩
    have H := hj.1.2
    rw [add_assoc, hk, mul_comm k, ← mul_add, Nat.coprime_mul_iff_left] at H
    exact H.2

private lemma windowCount_mul {p : ℕ} (hp : p.Prime) (n h a b : ℕ) :
    windowCount (p * n) h (p * b + a) + hits n p h a (p * b + a) =
      windowCount n h (p * b + a) := by
  unfold windowCount hits
  let s := (Icc 1 h).filter (fun j => (p * b + a + j).Coprime n)
  have he : ((Icc 1 h).filter (fun j => (p * b + a + j).Coprime (p * n))) =
      s.filter (fun j => ¬ p ∣ a + j) := by
    ext j
    simp only [s, mem_filter, Nat.coprime_mul_iff_right]
    rw [← Nat.coprime_comm (n := p), hp.coprime_iff_not_dvd, add_assoc,
      Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod, ← Nat.dvd_iff_mod_eq_zero]
    tauto
  rw [he, add_comm]
  exact card_filter_add_card_filter_not ..

private lemma sum_class {p n : ℕ} (hn : 0 < n) (hc : p.Coprime n) (a h : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ m ∈ range n, F (windowCount n h m) (hits n p h a m) =
    ∑ b ∈ range n, F (windowCount n h (p * b + a)) (hits n p h a (p * b + a)) := by
  symm
  exact sum_affine (fun m => F (windowCount n h m) (hits n p h a m)) hn hc a
    fun m => by rw [windowCount_mod, hits, window_mod, hits]

private lemma sum_loss {p : ℕ} (hp : 0 < p) (n h m : ℕ) :
    ∑ a ∈ range p, loss n p h a m = dev n h m := by
  rw [dev]
  simp only [loss, sum_sub_distrib, ← Nat.cast_sum, sum_hits hp, sum_const, card_range,
    nsmul_eq_mul]
  field_simp

private lemma sum_lengths {p : ℕ} (hp : 0 < p) (h : ℕ) :
    ∑ a ∈ range p, (h + a) / p = h := by
  have he (k m : ℕ) : windowCount 1 k m = k := by simp [windowCount]
  conv_rhs => rw [← he h 0, ← sum_hits hp]
  refine sum_congr rfl fun a ha => ?_
  have ha' := aligned_hits hp (Nat.coprime_one_right p) h a 0 (mem_range.mp ha)
  simpa [hits, he] using ha'.symm

private lemma sum_windows_mul {p n : ℕ} (hn : 0 < n) (hp : p.Prime) (hc : p.Coprime n)
    (h : ℕ) (F : ℕ → ℝ) :
    ∑ m ∈ range (p * n), F (windowCount (p * n) h m) =
      ∑ a ∈ range p, ∑ m ∈ range n, F (windowCount n h m - hits n p h a m) := by
  rw [sum_blocks]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_class hn hc a h (fun x y => F (x - y))]
  exact sum_congr rfl fun b _ => congrArg F (Nat.eq_sub_of_add_eq (windowCount_mul hp n h a b))

private lemma hits_le (n p h a m : ℕ) : hits n p h a m ≤ windowCount n h m :=
  card_filter_le _ _

end Windows

section FourthMoment

private lemma fourth_add (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := by gcongr; nlinarith [sq_nonneg (x - y)]
    _ ≤ _ := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

private lemma fourth_sub (x y : ℝ) : (x - y) ^ 4 ≤
    x ^ 4 - 4 * x ^ 3 * y + (8 * (x ^ 2 * y ^ 2) + 3 * y ^ 4) := by
  nlinarith [sq_nonneg (x * y + y ^ 2)]

private lemma rounding_fourth {p n : ℕ} (hn : 0 < n) (hp : 0 < p) (h a : ℕ) (ha : a < p) :
    let k : ℝ := ((h + a) / p : ℕ)
    ((k - h / (p : ℝ)) * density n) ^ 4 ≤ (k + h / (p : ℝ)) ^ 2 := by
  let k : ℝ := ((h + a) / p : ℕ)
  have hup : k * p ≤ (h : ℝ) + a := by
    unfold k
    exact_mod_cast Nat.div_mul_le_self (h + a) p
  have hlo : (h : ℝ) + a < k * p + p := by
    unfold k
    exact_mod_cast Nat.lt_div_mul_add (a := h + a) hp
  have ha' : (a : ℝ) < p := by exact_mod_cast ha
  have h1 : k - h / (p : ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith
  have h2 : -1 ≤ k - h / (p : ℝ) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith [show (0 : ℝ) ≤ a by positivity]
  have hu : (k - h / (p : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hd := density_pos hn
  have hd1 := density_le_one hn
  change ((k - h / (p : ℝ)) * density n) ^ 4 ≤ _
  calc
    _ ≤ ((k - h / (p : ℝ)) ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd1)
    _ ≤ (k - h / (p : ℝ)) ^ 2 := by nlinarith [sq_nonneg (k - h / (p : ℝ))]
    _ ≤ (k + h / (p : ℝ)) ^ 2 := by nlinarith [show 0 ≤ k * (h / (p : ℝ)) by positivity]

private lemma loss_fourth {p n : ℕ} (hn : 0 < n) (hp : 0 < p) (hc : p.Coprime n)
    (h a : ℕ) (ha : a < p) (M : ℝ) (hM : n ≤ M)
    (ih : ∀ k : ℕ, ∑ b ∈ range n, dev n k b ^ 4 ≤ M * k ^ 2) :
    ∑ m ∈ range n, loss n p h a m ^ 4 ≤
      16 * M * (((((h + a) / p : ℕ) : ℝ) + h / (p : ℝ)) ^ 2) := by
  let k := (h + a) / p
  let z := (k : ℝ) + h / (p : ℝ)
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hk : (k : ℝ) ≤ z := le_add_of_nonneg_right (by positivity)
  have hr := rounding_fourth hn hp h a ha
  unfold loss
  rw [sum_class hn hc a h (fun _ y => ((y : ℝ) - h / (p : ℝ) * density n) ^ 4)]
  calc
    _ ≤ ∑ b ∈ range n, 8 * (dev n k b ^ 4 + z ^ 2) := by
      refine sum_le_sum fun b _ => ?_
      rw [aligned_hits hp hc h a b ha]
      have he : (windowCount n k b : ℝ) - h / (p : ℝ) * density n =
          dev n k b + ((k : ℝ) - h / (p : ℝ)) * density n := by unfold dev; ring
      rw [he]
      exact (fourth_add _ _).trans (by gcongr)
    _ = 8 * ((∑ b ∈ range n, dev n k b ^ 4) + n * z ^ 2) := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ 8 * (M * z ^ 2 + M * z ^ 2) := by
      gcongr
      exact (ih k).trans (by gcongr)
    _ = 16 * M * z ^ 2 := by ring

private lemma mixed_fourth {n : ℕ} (x y : ℕ → ℝ) {M h z : ℝ}
    (hM : 0 ≤ M) (hh : 0 ≤ h) (hz : 0 ≤ z) (hzh : z ≤ 2 * h)
    (hx : ∑ m ∈ range n, x m ^ 4 ≤ M * h ^ 2)
    (hy : ∑ m ∈ range n, y m ^ 4 ≤ 16 * M * z ^ 2) :
    ∑ m ∈ range n, (8 * (x m ^ 2 * y m ^ 2) + 3 * y m ^ 4) ≤ 128 * M * h * z := by
  have hxy : ∑ m ∈ range n, x m ^ 2 * y m ^ 2 ≤ 4 * M * h * z := by
    apply le_of_sq_le_sq _ (by positivity)
    have hcs := sum_mul_sq_le_sq_mul_sq (range n) (fun m => x m ^ 2) (fun m => y m ^ 2)
    simp only [← pow_mul, Nat.reduceMul] at hcs
    have hy0 : 0 ≤ ∑ m ∈ range n, y m ^ 4 := sum_nonneg fun _ _ => by positivity
    exact hcs.trans ((mul_le_mul hx hy hy0 (by positivity)).trans_eq (by ring))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_right hzh (show 0 ≤ M * z by positivity)]

private lemma moment_step {p n : ℕ} (hn : 0 < n) (hp : p.Prime) (hc : p.Coprime n)
    (h : ℕ) (M : ℝ) (hM : n ≤ M)
    (ih : ∀ k : ℕ, ∑ b ∈ range n, dev n k b ^ 4 ≤ M * k ^ 2) :
    ∑ m ∈ range (p * n), dev (p * n) h m ^ 4 ≤ (p + 256 : ℝ) * M * h ^ 2 := by
  let x := dev n h
  let y := loss n p h
  let z := fun a : ℕ => (((h + a) / p : ℕ) : ℝ) + h / (p : ℝ)
  have hp0 := hp.pos
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hz : ∑ a ∈ range p, z a = 2 * (h : ℝ) := by
    simp only [z, sum_add_distrib, ← Nat.cast_sum, sum_lengths hp0, sum_const, card_range,
      nsmul_eq_mul]
    field_simp
    ring
  have hmix : ∑ a ∈ range p, ∑ m ∈ range n,
      (8 * (x m ^ 2 * y a m ^ 2) + 3 * y a m ^ 4) ≤ 256 * M * h ^ 2 := by
    calc
      _ ≤ ∑ a ∈ range p, 128 * M * h * z a := by
        refine sum_le_sum fun a ha => mixed_fourth x (y a) hM0 (by positivity)
          (by unfold z; positivity) ?_ (ih h) (loss_fourth hn hp0 hc h a (mem_range.mp ha) M hM ih)
        rw [← hz]
        exact single_le_sum (f := z) (fun i _ => by unfold z; positivity) ha
      _ = _ := by rw [← mul_sum, hz]; ring
  have hmain : ∑ a ∈ range p, ∑ m ∈ range n, (x m ^ 4 - 4 * x m ^ 3 * y a m) ≤
      p * (M * h ^ 2) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ m ∈ range n, (p : ℝ) * x m ^ 4 := by
        refine sum_le_sum fun m _ => ?_
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
        have he : ∑ a ∈ range p, y a m = x m := sum_loss hp0 n h m
        rw [he]
        nlinarith [show 0 ≤ x m ^ 4 by positivity]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ih h) (by positivity)
  have heq : ∑ m ∈ range (p * n), dev (p * n) h m ^ 4 =
      ∑ a ∈ range p, ∑ m ∈ range n, (x m - y a m) ^ 4 := by
    conv_lhs => unfold dev
    rw [sum_windows_mul hn hp hc h (fun c => ((c : ℝ) - h * density (p * n)) ^ 4)]
    refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => ?_
    rw [Nat.cast_sub (hits_le ..), density_mul hp hc]
    unfold x y dev loss
    congr 1
    ring
  rw [heq]
  refine (sum_le_sum fun a _ => sum_le_sum fun m _ => fourth_sub (x m) (y a m)).trans ?_
  simp only [sum_add_distrib]
  simp only [sum_add_distrib] at hmix
  linarith

private lemma factor_pow {p : ℕ} (hp : p.Prime) :
    (p : ℝ) + 256 ≤ p * ((1 - 1 / (p : ℝ))⁻¹) ^ 256 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have he : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
    have : 0 < (p : ℝ) - 1 := by linarith
    rw [show 1 - 1 / (p : ℝ) = (p - 1 : ℝ) / p by field_simp, inv_div]
    field_simp
    ring
  have h' : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [he]
  calc
    _ = (p : ℝ) * (1 + (↑(256 : ℕ) : ℝ) * (1 / p)) := by norm_num; field_simp
    _ ≤ (p : ℝ) * (1 + 1 / (p : ℝ)) ^ 256 :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith [one_div_pos.mpr hp0]) _) hp0.le
    _ ≤ _ := by gcongr

private lemma fourth_moment_bound (n h : ℕ) (hn : 0 < n) :
    ∑ m ∈ range n, dev n h m ^ 4 ≤ n * (density n)⁻¹ ^ 256 * h ^ 2 := by
  induction n using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      simp [dev, windowCount, density]
    obtain ⟨p, hp, n, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hn' : 0 < n := Nat.pos_of_mul_pos_left hn
    have hi := fun k => ih n (lt_mul_of_one_lt_left hn' hp.one_lt) k hn'
    by_cases hd : p ∣ n
    · have he (m : ℕ) : dev (p * n) h m = dev n h m := by
        rw [dev, dev, density_repeat hp hd, windowCount_repeat hd]
      simp_rw [he]
      rw [sum_repeat _ p n (fun m => by simp only [dev, windowCount_mod]), density_repeat hp hd,
        Nat.cast_mul, mul_assoc (p : ℝ) (n : ℝ), mul_assoc (p : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi h) (by positivity)
    have hc := hp.coprime_iff_not_dvd.mpr hd
    have hM : (n : ℝ) ≤ n * (density n)⁻¹ ^ 256 := by
      apply le_mul_of_one_le_right (by positivity)
      exact one_le_pow₀ ((one_le_inv₀ (density_pos hn')).mpr (density_le_one hn'))
    refine (moment_step hn' hp hc h _ hM hi).trans ?_
    rw [density_mul hp hc, Nat.cast_mul, mul_inv, mul_pow]
    calc
      _ ≤ (p * ((1 - 1 / (p : ℝ))⁻¹) ^ 256) * (n * (density n)⁻¹ ^ 256) * h ^ 2 := by
        gcongr; exact factor_pow hp
      _ = _ := by ring

end FourthMoment

section EmptyWindows

private lemma pow_decay (x : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (1 - t) ^ x * (x * t) ^ 2 ≤ 4 := by
  have h0 : 0 ≤ 1 - t := by linarith
  have h1 : (1 - t / 2) ^ x * (x * t) ≤ 2 := by
    have hx := one_add_mul_le_pow (show -2 ≤ t / 2 by linarith) x
    have he : (1 - t / 2) ^ x * (1 + (x : ℝ) * (t / 2)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hx (pow_nonneg (by linarith) x)).trans ?_
      rw [← mul_pow]
      apply pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
      nlinarith [sq_nonneg t]
    linarith [pow_nonneg (show 0 ≤ 1 - t / 2 by linarith) x]
  have hx : 0 ≤ (1 - t / 2) ^ x * (x * t) :=
    mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
  calc
    _ ≤ ((1 - t / 2) ^ 2) ^ x * (x * t) ^ 2 := by gcongr; nlinarith [sq_nonneg t]
    _ = ((1 - t / 2) ^ x * (x * t)) ^ 2 := by
      rw [mul_pow ((1 - t / 2) ^ x), ← pow_mul, ← pow_mul, Nat.mul_comm 2]
    _ ≤ 4 := by nlinarith

private lemma pow_le_deviation (x : ℕ) {t μ : ℝ} (hμ : 0 < μ) (ht : 0 < t) (ht' : t ≤ 1) :
    (1 - t) ^ x ≤ 16 / (μ * t) ^ 2 + 16 * ((x : ℝ) - μ) ^ 4 / μ ^ 4 := by
  have h0 : 0 ≤ 1 - t := by linarith
  rcases le_total μ (2 * x) with hx | hx
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (1 - t) ^ x * (2 * x * t) ^ 2 := by gcongr
      _ = 4 * ((1 - t) ^ x * (x * t) ^ 2) := by ring
      _ ≤ _ := by linarith [pow_decay x ht ht']
  · refine le_add_of_nonneg_of_le (by positivity) ((pow_le_one₀ h0 (by linarith)).trans ?_)
    rw [le_div_iff₀ (by positivity), one_mul]
    calc
      _ ≤ (2 * (μ - x)) ^ 4 := by gcongr; linarith
      _ = _ := by ring

private lemma generating_small {n h : ℕ} (hn : 0 < n) (hh : 2 ≤ h)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∑ m ∈ range n, (1 - t) ^ windowCount n h m ≤
      n * (16 / (h * density n * t) ^ 2 + 16 * (density n)⁻¹ ^ 260 / (h : ℝ) ^ 2) := by
  have hh0 : 0 < h := by omega
  have hd := density_pos hn
  calc
    _ ≤ ∑ m ∈ range n, (16 / (h * density n * t) ^ 2 +
        16 * dev n h m ^ 4 / (h * density n) ^ 4) := by
      exact sum_le_sum fun m _ => pow_le_deviation _ (by positivity) ht ht'
    _ = n * (16 / (h * density n * t) ^ 2) +
        16 * (∑ m ∈ range n, dev n h m ^ 4) / (h * density n) ^ 4 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range]
      simp only [div_eq_mul_inv, sum_mul, mul_sum]
    _ ≤ n * (16 / (h * density n * t) ^ 2) +
        16 * (n * (density n)⁻¹ ^ 256 * h ^ 2) / (h * density n) ^ 4 := by
      gcongr; exact fourth_moment_bound n h hn
    _ = _ := by
      rw [mul_add, show 260 = 256 + 4 by decide, pow_add]
      congr 1
      field_simp

private lemma hits_small {p h : ℕ} (hh : h < p) (n a m : ℕ) : hits n p h a m ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  simp only [mem_filter, mem_Icc, ← Nat.modEq_zero_iff_dvd] at hi hj
  exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) (hi.2.trans hj.2.symm)).eq_of_lt_of_lt
    (by omega) (by omega)

private lemma pow_tangent {w u : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) (k : ℕ) :
    w ^ (k + 1) + (k + 1 : ℝ) * u * w ^ k ≤ (w + u) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (w ^ (k + 1) + (k + 1 : ℝ) * u * w ^ k) * (w + u) := by
        push_cast
        rw [pow_succ w (k + 1), pow_succ w k]
        nlinarith [show 0 ≤ ((k : ℝ) + 1) * u ^ 2 * w ^ k by positivity]
      _ ≤ (w + u) ^ (k + 1) * (w + u) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := (pow_succ ..).symm

private lemma generating_step {p n h : ℕ} (hn : 0 < n) (hp : p.Prime) (hc : p.Coprime n)
    (hph : h < p) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∑ m ∈ range (p * n), (1 - t) ^ windowCount (p * n) h m ≤
      p * ∑ m ∈ range n, (1 - (1 - 1 / (p : ℝ)) * t) ^ windowCount n h m := by
  have hp0 := hp.pos
  rw [sum_windows_mul hn hp hc h (fun x => (1 - t) ^ x), sum_comm, mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hs := sum_hits hp0 n h m
  cases he : windowCount n h m with
  | zero =>
    have hz (a : ℕ) : hits n p h a m = 0 := Nat.eq_zero_of_le_zero (he ▸ hits_le n p h a m)
    simp [hz]
  | succ k =>
    have ha (a : ℕ) : (1 - t) ^ (k + 1 - hits n p h a m) =
        (1 - t) ^ (k + 1) + (hits n p h a m : ℝ) * (t * (1 - t) ^ k) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hits_small hph n a m) with e | e
      · simp [e]
      · rw [e, Nat.add_sub_cancel, Nat.cast_one, pow_succ]
        ring
    simp_rw [ha]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum,
      hs, he, Nat.cast_succ]
    have hmul := pow_tangent (show 0 ≤ 1 - t by linarith) (show 0 ≤ t / p by positivity) k
    rw [show 1 - (1 - 1 / (p : ℝ)) * t = (1 - t) + t / p by ring]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg p))
    field_simp

private lemma inv_density_le {n h : ℕ} (hn : 0 < n) (hs : ∀ p ∈ n.primeFactors, p ≤ h) :
    (density n)⁻¹ ≤ ∏ p ∈ Nat.primesLE h, ((p : ℝ) / (p - 1 : ℝ)) := by
  have hf := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  norm_num at hf
  have he : (density n)⁻¹ = ∏ p ∈ n.primeFactors, ((p : ℝ) / (p - 1 : ℝ)) := by
    rw [density, hf, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0),
      ← prod_inv_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [show 1 - (p : ℝ)⁻¹ = (p - 1 : ℝ) / p by field_simp, inv_div]
  rw [he]
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨hs p hp, Nat.prime_of_mem_primeFactors hp⟩
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact div_nonneg (by positivity) (by linarith)
  · intro p hp _
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    rw [le_div_iff₀ (by linarith)]
    linarith

private lemma density_error_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ n h : ℕ, 0 < n → 2 ≤ h →
    (∀ p ∈ n.primeFactors, p ≤ h) →
    16 * (density n)⁻¹ ^ 260 / (h : ℝ) ^ 2 ≤ A * (((h : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
  obtain ⟨C, hC, hlog⟩ := DuffinSchaeffer.prod_primesLE_div_sub_one_le_mul_log
  refine ⟨16 * (C * 520) ^ 260, by positivity, fun n h hn hh hs => ?_⟩
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hd := density_pos hn
  have he : (density n)⁻¹ ≤ C * 520 * (h : ℝ) ^ (1 / 520 : ℝ) := by
    refine ((inv_density_le hn hs).trans (hlog h hh)).trans ?_
    have hpow := Real.log_le_rpow_div hh0.le (show (0 : ℝ) < 1 / 520 by norm_num)
    linarith [mul_le_mul_of_nonneg_left hpow hC.le]
  calc
    _ ≤ 16 * (C * 520 * (h : ℝ) ^ (1 / 520 : ℝ)) ^ 260 / (h : ℝ) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hh0.le _ 260]
      field_simp
      rw [← Real.rpow_add hh0]
      norm_num

private lemma generating_bound {A : ℝ} {h : ℕ} (hh : 2 ≤ h)
    (hA : ∀ n : ℕ, 0 < n → (∀ p ∈ n.primeFactors, p ≤ h) →
      16 * (density n)⁻¹ ^ 260 / (h : ℝ) ^ 2 ≤ A) (n : ℕ) (hn : 0 < n)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∑ m ∈ range n, (1 - t) ^ windowCount n h m ≤
      n * (16 / (h * density n * t) ^ 2 + A) := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases hs : ∀ p ∈ n.primeFactors, p ≤ h
    · exact (generating_small hn hh t ht ht').trans (by gcongr; exact hA n hn hs)
    push Not at hs
    obtain ⟨p, hp', hph⟩ := hs
    obtain ⟨hp, ⟨n, rfl⟩, -⟩ := Nat.mem_primeFactors.mp hp'
    have hn' : 0 < n := Nat.pos_of_mul_pos_left hn
    have hi := ih n (lt_mul_of_one_lt_left hn' hp.one_lt) hn'
    by_cases hd : p ∣ n
    · simp_rw [windowCount_repeat hd]
      rw [sum_repeat _ p n (fun m => by simp only [windowCount_mod]), density_repeat hp hd,
        Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hi t ht ht') (by positivity)
    have hc := hp.coprime_iff_not_dvd.mpr hd
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h0 : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
    have h1 : (1 - 1 / (p : ℝ)) * t ≤ 1 := by
      exact (mul_le_of_le_one_left ht.le (by simp)).trans ht'
    refine (generating_step hn' hp hc hph t ht ht').trans ?_
    refine (mul_le_mul_of_nonneg_left (hi _ (by positivity) h1) (Nat.cast_nonneg p)).trans_eq ?_
    rw [density_mul hp hc, Nat.cast_mul, mul_assoc (p : ℝ) (n : ℝ)]
    rw [show (h : ℝ) * ((1 - 1 / (p : ℝ)) * density n) * t =
      h * density n * ((1 - 1 / (p : ℝ)) * t) by ring]

private lemma coverage_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ n h : ℕ, 0 < n → 2 ≤ h →
    (coveredCount n h : ℝ) ≤ 16 * n * (density n)⁻¹ ^ 2 * ((h : ℝ) ^ 2)⁻¹ +
      A * n * (((h : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
  obtain ⟨A, hA, herr⟩ := density_error_bound
  refine ⟨A, hA, fun n h hn hh => ?_⟩
  have hgen := generating_bound hh (fun k hk hs => herr k h hk hh hs) n hn 1 (by norm_num) le_rfl
  have he : (coveredCount n h : ℝ) = ∑ m ∈ range n, ((1 : ℝ) - 1) ^ windowCount n h m := by
    rw [coveredCount, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun m _ => ?_
    by_cases e : windowCount n h m = 0 <;> simp [e]
  rw [he]
  refine hgen.trans_eq ?_
  rw [mul_one, div_eq_mul_inv, mul_pow, mul_inv, ← inv_pow]
  ring

end EmptyWindows

section Gaps

/- The number of `h < n` such that none of `m + 1, …, m + h` is coprime to `n`. -/
private def waitTime (n m : ℕ) : ℕ :=
  ((range n).filter (fun h => windowCount n h m = 0)).card

private lemma sum_waitTime_eq (n : ℕ) :
    ∑ m ∈ range n, waitTime n m = ∑ h ∈ range n, coveredCount n h := by
  simp only [waitTime, coveredCount, card_filter]
  exact Finset.sum_comm

private lemma sumSquaredGaps_cons_cons (a b : ℕ) (l : List ℕ) :
    sumSquaredGaps (a :: b :: l) = (b - a) ^ 2 + sumSquaredGaps (b :: l) := by
  simp [sumSquaredGaps]

private lemma sq_le_two_sum_Ico (a b : ℕ) (hab : a ≤ b) :
    (b - a) ^ 2 ≤ 2 * ∑ m ∈ Ico a b, (b - m) := by
  induction h : b - a generalizing a with
  | zero => simp
  | succ d ih =>
    have hlt : a < b := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have := ih (a + 1) (by omega) (by omega)
    rw [h]
    nlinarith

private lemma sumSquaredGaps_le_of_chain (w : ℕ → ℕ) (N : ℕ) :
    ∀ (l : List ℕ), l.IsChain (· < ·) →
      l.IsChain (fun a b => ∀ m ∈ Ico a b, b - m ≤ w m) → (∀ x ∈ l, x ≤ N) →
      sumSquaredGaps l ≤ 2 * ∑ m ∈ Ico (l.headD 0) N, w m
  | [], _, _, _ => by simp [sumSquaredGaps]
  | [a], _, _, _ => by simp [sumSquaredGaps]
  | a :: b :: l, h1, h2, h3 => by
    rw [sumSquaredGaps_cons_cons]
    have hab : a < b := (List.isChain_cons_cons.mp h1).1
    have hw := (List.isChain_cons_cons.mp h2).1
    have ih := sumSquaredGaps_le_of_chain w N (b :: l) (List.isChain_cons_cons.mp h1).2
      (List.isChain_cons_cons.mp h2).2 (fun x hx => h3 x (List.mem_cons_of_mem _ hx))
    have hbN : b ≤ N := h3 b (by simp)
    simp only [List.headD_cons] at ih ⊢
    rw [← Finset.sum_Ico_consecutive _ hab.le hbN]
    have h4 : (b - a) ^ 2 ≤ 2 * ∑ m ∈ Ico a b, w m :=
      (sq_le_two_sum_Ico a b hab.le).trans (by gcongr with m hm; exact hw m hm)
    omega

private lemma isChain_gap (L : List ℕ) :
    ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, x ∈ L) →
      (∀ x ∈ L, x ∈ l ∨ ∀ y ∈ l, x < y) →
      l.IsChain (fun a b => a ∈ L ∧ b ∈ L ∧ ∀ x ∈ L, x ≤ a ∨ b ≤ x)
  | [], _, _, _ => by simp
  | [a], _, _, _ => by simp
  | a :: b :: l, hp, hsub, hL => by
    rw [List.isChain_cons_cons]
    have hpa := List.pairwise_cons.mp hp
    refine ⟨⟨hsub a (by simp), hsub b (by simp), fun x hx => ?_⟩, ?_⟩
    · rcases hL x hx with hx' | hx'
      · simp only [List.mem_cons] at hx'
        rcases hx' with rfl | rfl | hx'
        · left; exact le_rfl
        · right; exact le_rfl
        · right; exact ((List.pairwise_cons.mp hpa.2).1 x hx').le
      · left; exact (hx' a (by simp)).le
    · refine isChain_gap L (b :: l) hpa.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        (fun x hx => ?_)
      rcases hL x hx with hx' | hx'
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · right; intro y hy; exact hpa.1 y hy
        · left; exact hx''
      · right; intro y hy; exact hx' y (List.mem_cons_of_mem _ hy)

private lemma sumSquaredGaps_le (n : ℕ) :
    sumSquaredGaps (sortedTotatives n) ≤ 2 * ∑ m ∈ range n, waitTime n m := by
  set s := (Ico 1 n).filter (fun m => Nat.Coprime m n) with hs
  have hl : sortedTotatives n = s.sort (· ≤ ·) := rfl
  have hsorted : (s.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort s).pairwise
  have hgap := isChain_gap (s.sort (· ≤ ·)) _ hsorted (fun x hx => hx) (fun x hx => Or.inl hx)
  have hle : sumSquaredGaps (s.sort (· ≤ ·)) ≤
      2 * ∑ m ∈ Ico ((s.sort (· ≤ ·)).headD 0) n, waitTime n m := by
    apply sumSquaredGaps_le_of_chain
    · exact hsorted.isChain
    · refine hgap.imp ?_
      rintro a b ⟨ha, hb, hab⟩ m hm
      rw [Finset.mem_sort] at ha hb
      simp only [hs, mem_filter, mem_Ico] at ha hb
      simp only [mem_Ico] at hm
      have hsub : range (b - m) ⊆ (range n).filter (fun h => windowCount n h m = 0) := by
        intro h hh
        simp only [mem_range] at hh
        simp only [mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        simp only [windowCount, card_eq_zero, filter_eq_empty_iff, mem_Icc]
        intro j hj hcop
        have hmem : m + j ∈ s.sort (· ≤ ·) := by
          rw [Finset.mem_sort]
          simp only [hs, mem_filter, mem_Ico]
          exact ⟨⟨by omega, by omega⟩, hcop⟩
        rcases hab (m + j) hmem with h' | h' <;> omega
      have := card_le_card hsub
      simp only [card_range] at this
      exact this
    · intro x hx
      rw [Finset.mem_sort] at hx
      simp only [hs, mem_filter, mem_Ico] at hx
      omega
  rw [hl]
  refine hle.trans ?_
  gcongr
  · intro x hx
    simp only [mem_Ico, mem_range] at hx ⊢
    omega

private lemma coveredCount_le (n h : ℕ) : coveredCount n h ≤ n := by
  unfold coveredCount
  exact (card_filter_le _ _).trans (by simp)

private lemma sum_coveredCount_bound : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∑ h ∈ range n, (coveredCount n h : ℝ)) ≤ C * (n : ℝ) ^ 2 / Nat.totient n := by
  obtain ⟨A, hA, hC⟩ := coverage_bound
  let f := fun h : ℕ => ((h : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hf : Summable f := Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hf0 : ∀ h, 0 ≤ f h := fun h => by unfold f; positivity
  have hs : 0 ≤ ∑' h, f h := tsum_nonneg hf0
  refine ⟨35 + A * ∑' h, f h, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have htpos : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set T : ℝ := (n : ℝ) / Nat.totient n with hT
  have hT1 : 1 ≤ T := by
    rw [hT, le_div_iff₀ htpos, one_mul]; exact_mod_cast Nat.totient_le n
  set K : ℕ := ⌈T⌉₊ with hK
  have hKT : T ≤ K := Nat.le_ceil T
  have hKT' : (K : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [← sum_filter_add_sum_filter_not (range n) (fun h => h ≤ K)]
  have hshort : ∑ h ∈ (range n).filter (fun h => h ≤ K), (coveredCount n h : ℝ) ≤ (K + 1) * n := by
    have hsub : (range n).filter (fun h => h ≤ K) ⊆ range (K + 1) := by
      intro x hx; simp only [mem_filter, mem_range] at hx ⊢; omega
    calc ∑ h ∈ (range n).filter (fun h => h ≤ K), (coveredCount n h : ℝ)
        ≤ ∑ h ∈ (range n).filter (fun h => h ≤ K), (n : ℝ) :=
          sum_le_sum fun h _ => by exact_mod_cast coveredCount_le n h
      _ = ((range n).filter (fun h => h ≤ K)).card * (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (K + 1) * n := by
          gcongr
          have := card_le_card hsub
          simp only [card_range] at this
          exact_mod_cast this
  have hk1 : (1 : ℕ) ≤ K := by exact_mod_cast hT1.trans hKT
  have hB : ∑ h ∈ (range n).filter (fun h => ¬ h ≤ K), (coveredCount n h : ℝ) ≤
      16 * n * T ^ 2 * (2 / (K + 1)) + A * n * ∑' h, f h := by
    have hsub : (range n).filter (fun h => ¬ h ≤ K) ⊆ Ioo K n := by
      intro x hx; simp only [mem_filter, mem_range, mem_Ioo] at hx ⊢; omega
    calc ∑ h ∈ (range n).filter (fun h => ¬ h ≤ K), (coveredCount n h : ℝ)
        ≤ ∑ h ∈ (range n).filter (fun h => ¬ h ≤ K),
          (16 * n * T ^ 2 * ((h : ℝ) ^ 2)⁻¹ + A * n * f h) := by
          refine sum_le_sum fun h hh => ?_
          simp only [mem_filter, mem_range] at hh
          simpa only [density, inv_div, hT, f] using hC n h hn (by omega)
      _ = 16 * n * T ^ 2 * ∑ h ∈ (range n).filter (fun h => ¬ h ≤ K), ((h : ℝ) ^ 2)⁻¹ +
          A * n * ∑ h ∈ (range n).filter (fun h => ¬ h ≤ K), f h := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by
          gcongr
          · exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
              (sum_Ioo_inv_sq_le K n)
          · exact hf.sum_le_tsum _ (fun i _ => hf0 i)
  have hfin : (35 + A * ∑' h, f h) * (n : ℝ) ^ 2 / Nat.totient n =
      (35 + A * ∑' h, f h) * n * T := by rw [hT]; ring
  rw [hfin]
  have h2 : 16 * n * T ^ 2 * (2 / (K + 1)) ≤ 2 * 16 * n * T := by
    have hK1 : T ≤ (K : ℝ) + 1 := by linarith
    have : T ^ 2 * (2 / ((K : ℝ) + 1)) ≤ 2 * T := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc 16 * n * T ^ 2 * (2 / (K + 1)) = 16 * n * (T ^ 2 * (2 / ((K : ℝ) + 1))) := by ring
      _ ≤ 16 * n * (2 * T) := by gcongr
      _ = 2 * 16 * n * T := by ring
  have h3 : ((K : ℝ) + 1) * n ≤ 3 * n * T := by nlinarith
  have h4 : A * n * (∑' h, f h) ≤ A * n * (∑' h, f h) * T :=
    le_mul_of_one_le_right (by positivity) hT1
  linarith

end Gaps

/--
Resolved true: Montgomery and Vaughan proved `∑ (aₖ₊₁ - aₖ)^γ ≪_γ n^γ / φ(n)^{γ - 1}` for every `γ ≥
1`; `γ = 2` is the bound asked for. erdosproblems.com/220 lists the problem as proved. Source: T. F.
Bloom, Erdős Problems, Problem #220, https://www.erdosproblems.com/220 (status PROVED (LEAN));
resolution: H. L. Montgomery and R. C. Vaughan, On the distribution of reduced residues, Ann. of
Math. (2) 123 (1986), 311-333, erdosproblems.com/220: proved by Montgomery and Vaughan, ∑ (a_{k+1} -
a_k)^γ ≪_γ n^γ / φ(n)^{γ-1} for every γ ≥ 1, https://doi.org/10.2307/1971274.
-/
public theorem reducedResidueSquaredGapsBound_holds : reducedResidueSquaredGapsBound := by
  obtain ⟨C, hC⟩ := sum_coveredCount_bound
  refine ⟨2 * C, fun n hn => ?_⟩
  have h1 := sumSquaredGaps_le n
  rw [sum_waitTime_eq] at h1
  have h2 : (sumSquaredGaps (sortedTotatives n) : ℝ) ≤
      2 * ∑ h ∈ range n, (coveredCount n h : ℝ) := by
    exact_mod_cast h1
  calc (sumSquaredGaps (sortedTotatives n) : ℝ) ≤ 2 * ∑ h ∈ range n, (coveredCount n h : ℝ) := h2
    _ ≤ 2 * (C * (n : ℝ) ^ 2 / Nat.totient n) := by gcongr; exact hC n hn
    _ = 2 * C * (n : ℝ) ^ 2 / Nat.totient n := by ring

end MathlibExt.NumberTheory.ReducedResidueGapSquaresErdosProblem220Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds

/-!
# Divisors from a set versus its reciprocal sum

Source: T. F. Bloom, Erdős Problems, Problem #444, https://www.erdosproblems.com/444 (status
PROVED). UnsolvedMath record UM-30006875 (`EP-444`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`d_A(n)` counts positive divisors, the maximum runs over `1 ≤ n < x` (every element of `A` divides
`0`, but the definition gives `d_A(0) = 0`, as `Nat.divisors 0 = ∅`), and `x` runs over the
naturals. The limsup is `∞` iff for every `M` the quotient exceeds `M` infinitely often, stated
without division. `k` runs over the naturals, which covers real `k` since the reciprocal sum is
eventually at least `1` or stays bounded. Compared with the formal-conjectures statement
`ErdosProblems/444.lean` (equivalent to its `EReal`-valued limsup; no code imported).

## Proof idea

Suppose the asserted inequality eventually fails. Take a threshold `m` and split integers below
`2 ^ m` into two classes. An integer that factors into `h` pieces at least `m` divides many of
the products obtained by shifting `h` blocks of `m` consecutive integers independently. Counting
these incidences bounds the reciprocal mass of the first class. Every remaining integer is a
product of `h` pieces each of which is prime or at most `m ^ 2`. Their reciprocal mass is bounded
using a harmonic sum and a sum over primes. With `h = 2 * k + 1` this gives a polynomial bound in
`j` for the reciprocal mass below `2 ^ (2 ^ j)`. The product of the elements in each initial
segment now bounds their count; summing over dyadic intervals shows that the whole reciprocal sum
is bounded. This contradicts the arbitrarily many distinct divisors of finite products from `A`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DivisorCountReciprocalSumErdosProblem444Wanted

open scoped Classical in
/-- `d_A(n)`: for `n ≥ 1`, the number of elements of `A` that divide `n`. At `n = 0` it is `0`, as
`Nat.divisors 0 = ∅`, although every element of `A` divides `0`. -/
noncomputable def divisorCountIn (A : Set ℕ) (n : ℕ) : ℕ :=
  (n.divisors.filter (· ∈ A)).card

open scoped Classical in
/-- Erdős Problem 444: for every infinite `A ⊆ ℕ` and every `k`,
`limsup_x (max_{1 ≤ n < x} d_A(n)) / (∑_{n ∈ A ∩ [1, x)} 1/n)^k = ∞`. -/
def maxDivisorCountBeatsReciprocalSumPowers : Prop :=
  ∀ A : Set ℕ, A.Infinite → ∀ k : ℕ, ∀ M : ℝ, ∃ᶠ x : ℕ in Filter.atTop,
    M * (∑ n ∈ (Finset.Ico 1 x).filter (· ∈ A), (1 : ℝ) / n) ^ k <
      (((Finset.Ico 1 x).sup (divisorCountIn A) : ℕ) : ℝ)

open Finset Filter

private noncomputable def mass (s : Finset ℕ) : ℝ := ∑ n ∈ s, (n : ℝ)⁻¹

private lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ by positivity

private lemma mass_union (s t : Finset ℕ) : mass (s ∪ t) ≤ mass s + mass t := by
  have h : mass (s ∪ t) + mass (s ∩ t) = mass s + mass t := sum_union_inter
  have hn : 0 ≤ mass (s ∩ t) := sum_nonneg fun _ _ ↦ by positivity
  unfold mass at *
  linarith

private lemma mass_interval (n : ℕ) : mass (Icc 1 n) ≤ 1 + Real.log n := by
  simpa only [mass, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log n

private def scale (j : ℕ) : ℕ := 2 ^ (2 ^ j : ℕ)

private lemma scale_sq (j : ℕ) : scale (j + 1) = scale j ^ 2 := by
  simp [scale, pow_succ, pow_add, mul_two]

private lemma prime_mass (j : ℕ) : mass (Nat.primesLE (scale j)) ≤ 16 * j + 2 := by
  induction j with
  | zero =>
    have h : Nat.primesLE (scale 0) = {2} := by decide
    norm_num [h, mass]
  | succ j ih =>
    have hx : 1 < scale j := Nat.one_lt_pow (by positivity) (by decide)
    have hl : 0 < Real.log (scale j) := Real.log_pos (by exact_mod_cast hx)
    have hh := Nat.sum_primesLE_sdiff_inv_le_log_div (y := (scale j : ℝ))
      (z := ((scale j ^ 2 : ℕ) : ℝ)) (by exact_mod_cast hx)
      (by exact_mod_cast (show 1 ≤ scale j ^ 2 by nlinarith))
    rw [Nat.floor_natCast, Nat.floor_natCast] at hh
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hh
    have hb : mass (Nat.primesLE (scale j ^ 2) \ Nat.primesLE (scale j)) ≤ 16 := by
      unfold mass
      apply hh.trans
      rw [div_le_iff₀ hl]
      exact le_of_eq (by ring)
    have sub : Nat.primesLE (scale j) ⊆ Nat.primesLE (scale j ^ 2) :=
      Nat.primesLE_mono (by nlinarith)
    rw [scale_sq, ← sdiff_union_of_subset sub]
    apply (mass_union _ _).trans
    push_cast
    linarith

private def atoms (m X : ℕ) : Finset ℕ := Icc 1 (m * m) ∪ Nat.primesLE X

-- A smallest divisor above the threshold is prime or a product of two smaller factors.
private lemma atom_dvd {m n X : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hn : n ≤ X) :
    ∃ b ∈ atoms m X, m ≤ b ∧ b ∣ n := by
  let P := fun b : ℕ ↦ m ≤ b ∧ b ∣ n
  have ex : ∃ b, P b := ⟨n, hmn, dvd_rfl⟩
  let b := Nat.find ex
  have hb : m ≤ b ∧ b ∣ n := Nat.find_spec ex
  have hbpos : 0 < b := by omega
  have hbX := (Nat.le_of_dvd (by omega) hb.2).trans hn
  refine ⟨b, ?_, hb⟩
  by_cases hp : b.Prime
  · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨hbX, hp⟩)
  · have hb1 : b ≠ 1 := by omega
    let p := b.minFac
    have hpp : p.Prime := Nat.minFac_prime hb1
    have hpd : p ∣ b := Nat.minFac_dvd b
    obtain ⟨c, hc⟩ := hpd
    have hple : p ≤ b := Nat.le_of_dvd hbpos ⟨c, hc⟩
    have hplt : p < b := lt_of_le_of_ne hple (fun he ↦ hp (he ▸ hpp))
    have hclt : c < b := by nlinarith [hpp.two_le]
    have hpM : p < m := by
      by_contra! hh
      exact (Nat.find_min ex hplt) ⟨hh, dvd_trans ⟨c, hc⟩ hb.2⟩
    have hcM : c < m := by
      by_contra! hh
      exact (Nat.find_min ex hclt) ⟨hh, dvd_trans ⟨p, hc.trans (mul_comm _ _)⟩ hb.2⟩
    exact mem_union_left _ (mem_Icc.mpr ⟨hbpos, hc.le.trans (Nat.mul_le_mul hpM.le hcM.le)⟩)

private def represented (s : Finset ℕ) (h a : ℕ) : Prop :=
  ∃ f : Fin h → ℕ, (∀ i, f i ∈ s) ∧ ∏ i, f i = a

private def good (m h a : ℕ) : Prop :=
  ∃ f : Fin h → ℕ, (∀ i, m ≤ f i) ∧ ∏ i, f i = a

private lemma split_products (m X : ℕ) (hm : 2 ≤ m) (h : ℕ) {n : ℕ}
    (hn : 0 < n) (hx : n ≤ X) : good m (h + 1) n ∨ represented (atoms m X) (h + 1) n := by
  have h1 : 1 ∈ atoms m X := mem_union_left _ (mem_Icc.mpr ⟨le_rfl, by nlinarith⟩)
  induction h generalizing n with
  | zero =>
    by_cases hh : m ≤ n
    · exact Or.inl ⟨fun _ ↦ n, fun _ ↦ hh, by simp⟩
    · exact Or.inr ⟨fun _ ↦ n, fun _ ↦ mem_union_left _ (mem_Icc.mpr ⟨hn, by nlinarith⟩), by simp⟩
  | succ h ih =>
    by_cases hh : m ≤ n
    · obtain ⟨b, hb, hbm, c, rfl⟩ := atom_dvd hm hh hx
      have hc : 0 < c := by by_contra! he; simp [show c = 0 by omega] at hn
      have hcX : c ≤ X := (Nat.le_of_dvd hn (dvd_mul_left c b)).trans hx
      rcases ih hc hcX with ⟨f, hf, hprod⟩ | ⟨f, hf, hprod⟩
      · exact Or.inl ⟨Fin.cons b f, Fin.forall_fin_succ.mpr ⟨hbm, hf⟩,
          by simp [Fin.prod_univ_succ, hprod]⟩
      · exact Or.inr ⟨Fin.cons b f, Fin.forall_fin_succ.mpr ⟨hb, hf⟩,
          by simp [Fin.prod_univ_succ, hprod]⟩
    · have hmem : n ∈ atoms m X := mem_union_left _ (mem_Icc.mpr ⟨hn, by nlinarith⟩)
      refine Or.inr ⟨Fin.cons n (fun _ ↦ 1), Fin.forall_fin_succ.mpr ⟨hmem, fun _ ↦ h1⟩, ?_⟩
      simp [Fin.prod_univ_succ]

private lemma represented_mass (s U : Finset ℕ) (h : ℕ) (hu : ∀ a ∈ U, represented s h a) :
    mass U ≤ mass s ^ h := by
  let T := Fintype.piFinset (fun _ : Fin h ↦ s)
  let f := fun u : Fin h → ℕ ↦ ∏ i, u i
  have hsub : U ⊆ T.image f := by
    intro a ha
    obtain ⟨u, hm, hp⟩ := hu a ha
    exact mem_image.mpr ⟨u, Fintype.mem_piFinset.mpr hm, hp⟩
  apply (mass_mono hsub).trans
  calc
    mass (T.image f) ≤ ∑ u ∈ T, ((f u : ℕ) : ℝ)⁻¹ := by
      apply sum_image_le_of_nonneg
      intros; positivity
    _ = ∑ u ∈ T, ∏ i, (u i : ℝ)⁻¹ := by simp [f, Nat.cast_prod, prod_inv_distrib]
    _ = mass s ^ h := by
      rw [show (∑ u ∈ T, ∏ i, (u i : ℝ)⁻¹) = ∏ i : Fin h, ∑ n ∈ s, (n : ℝ)⁻¹ from
        (Finset.prod_univ_sum (fun _ : Fin h ↦ s) (fun _ n ↦ (n : ℝ)⁻¹)).symm]
      simp [mass]

private def block (m u : ℕ) : ℕ := ∏ i ∈ range m, max 1 (u - i)

private lemma block_pos (m u : ℕ) : 0 < block m u := prod_pos fun i _ ↦ by omega

private lemma block_le {u X : ℕ} (hu : u < 4 * X) (m : ℕ) : block m u ≤ (4 * X) ^ m := by
  calc
    _ ≤ ∏ _i ∈ range m, 4 * X := Finset.prod_le_prod fun i _ ↦ by omega
    _ = _ := by simp

private def hits (m X b : ℕ) : Finset ℕ := (range (4 * X)).filter (fun u ↦ b ∣ block m u)

private lemma count_hits {m X b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) (hbX : b ≤ X) :
    m * X ≤ (hits m X b).card * b := by
  let T := range (X / b + 1) ×ˢ range m
  let f := fun qi : ℕ × ℕ ↦ (qi.1 + 1) * b + qi.2
  have hpair {q i : ℕ} (ht : (q, i) ∈ T) : q ≤ X / b ∧ i < m := by simpa [T] using ht
  have hdiv : (X / b) * b ≤ X := Nat.div_mul_le_self X b
  have hinj : Set.InjOn f (T : Set (ℕ × ℕ)) := by
    rintro ⟨q, i⟩ hqi ⟨v, j⟩ hvj he
    have hi := (hpair hqi).2.trans_le hmb
    have hj := (hpair hvj).2.trans_le hmb
    change (q + 1) * b + i = (v + 1) * b + j at he
    have heq := congrArg (· % b) he
    simp [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
    have hq : q + 1 = v + 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < b) (by omega)
    congr 1; omega
  have hsub : T.image f ⊆ hits m X b := by
    intro u hu
    obtain ⟨⟨q, i⟩, ht, rfl⟩ := mem_image.mp hu
    obtain ⟨hq, hi⟩ := hpair ht
    have hqb := (Nat.mul_le_mul_right b hq).trans hdiv
    have hpos : 1 ≤ (q + 1) * b := Nat.mul_pos (by omega) (by omega)
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; rw [Nat.add_mul]; omega), ?_⟩
    have hi' : max 1 (f (q, i) - i) = (q + 1) * b := by dsimp [f]; omega
    apply dvd_trans (dvd_mul_left b (q + 1))
    rw [← hi']
    exact Finset.dvd_prod_of_mem (fun j ↦ max 1 (f (q, i) - j)) (mem_range.mpr hi)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  simp only [T, card_product, card_range] at hcard
  have hr := Nat.mod_lt X (by omega : 0 < b)
  have he := Nat.mod_add_div X b
  have hceil : X ≤ (X / b + 1) * b := by rw [Nat.add_mul, Nat.mul_comm (X / b) b]; omega
  calc
    m * X ≤ m * ((X / b + 1) * b) := Nat.mul_le_mul_left _ hceil
    _ ≤ _ := by rw [← Nat.mul_assoc, Nat.mul_comm m]; exact Nat.mul_le_mul_right b hcard

open scoped Classical in
private noncomputable def cut (A : Set ℕ) (x : ℕ) := (Ico 1 x).filter (· ∈ A)

private noncomputable def peak (A : Set ℕ) (x : ℕ) := (Ico 1 x).sup (divisorCountIn A)

private lemma peak_mono (A : Set ℕ) : Monotone (peak A) := by
  intro x y hxy
  exact sup_mono (fun n hn ↦ mem_Ico.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.trans_le hxy⟩)

private lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s := sum_nonneg fun _ _ ↦ by positivity

private lemma dyadic_mass (A : Set ℕ) (d : ℕ) : mass (cut A (2 ^ d)) ≤ 1 + d := by
  classical
  have hi : cut A (2 ^ d) ⊆ Icc 1 (2 ^ d) := fun n hn ↦
    let h := mem_Ico.mp (mem_filter.mp hn).1; mem_Icc.mpr ⟨h.1, h.2.le⟩
  apply (mass_mono hi).trans ((mass_interval _).trans ?_)
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private def trials (h X : ℕ) := Fintype.piFinset (fun _ : Fin h ↦ range (4 * X))

private def sample {h : ℕ} (m : ℕ) (u : Fin h → ℕ) := ∏ i, block m (u i)

private lemma sample_pos {h : ℕ} (m : ℕ) (u : Fin h → ℕ) : 0 < sample m u :=
  prod_pos fun i _ ↦ block_pos m (u i)

private lemma sample_le {h X : ℕ} (m : ℕ) {u : Fin h → ℕ} (hu : u ∈ trials h X) :
    sample m u ≤ (4 * X) ^ (m * h) := by
  calc
    _ ≤ ∏ _i : Fin h, (4 * X) ^ m := Finset.prod_le_prod fun i _ ↦
      block_le (mem_range.mp (Fintype.mem_piFinset.mp hu i)) m
    _ = _ := by simp [pow_mul]

private lemma sample_hits {m X h a : ℕ} (hm : 1 ≤ m) (ha : 0 < a) (haX : a ≤ X)
    (hg : good m h a) :
    (m * X) ^ h ≤ ((trials h X).filter (fun u ↦ a ∣ sample m u)).card * a := by
  obtain ⟨f, hf, he⟩ := hg
  let T := Fintype.piFinset fun i ↦ hits m X (f i)
  have hsub : T ⊆ (trials h X).filter (fun u ↦ a ∣ sample m u) := by
    intro u hu
    have hh := Fintype.mem_piFinset.mp hu
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ (mem_filter.mp (hh i)).1), ?_⟩
    rw [← he]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ ↦ (mem_filter.mp (hh i)).2)
  have hcard := card_le_card hsub
  calc
    (m * X) ^ h = ∏ _ : Fin h, m * X := by simp
    _ ≤ ∏ i : Fin h, (hits m X (f i)).card * f i := Finset.prod_le_prod fun i _ ↦
      count_hits hm (hf i) ((Nat.le_of_dvd ha (he ▸ dvd_prod_of_mem f (mem_univ i))).trans haX)
    _ = T.card * a := by rw [prod_mul_distrib, he, Fintype.card_piFinset]
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

-- Sum the incidence indicators in the two orders, keeping the sample space finite.
private lemma average_mass {A : Set ℕ} {U : Finset ℕ} {h m X Y : ℕ}
    (hm : 1 ≤ m) (hu : ∀ a ∈ U, 0 < a ∧ a ≤ X ∧ a ∈ A ∧ good m h a)
    (hy : (4 * X) ^ (m * h) < Y) :
    mass U * (m * X : ℝ) ^ h ≤ ((4 * X : ℝ) ^ h) * peak A Y := by
  classical
  let T := trials h X
  let H (a : ℕ) := T.filter (fun u ↦ a ∣ sample m u)
  let K (u : Fin h → ℕ) := U.filter (fun a ↦ a ∣ sample m u)
  have hsum : (∑ a ∈ U, (H a).card) = ∑ u ∈ T, (K u).card := by
    simp only [H, K, card_eq_sum_ones, sum_filter]; rw [sum_comm]
  have hL (a : ℕ) (ha : a ∈ U) : (a : ℝ)⁻¹ * (m * X : ℝ) ^ h ≤ (H a).card := by
    obtain ⟨hpos, hax, _, hg⟩ := hu a ha
    rw [← div_eq_inv_mul, div_le_iff₀ (Nat.cast_pos.mpr hpos)]
    exact_mod_cast sample_hits hm hpos hax hg
  have hR (u : Fin h → ℕ) (ht : u ∈ T) : (K u).card ≤ peak A Y := by
    have hpos := sample_pos m u
    have sub : K u ⊆ (sample m u).divisors.filter (· ∈ A) := by
      intro a ha
      obtain ⟨ha, hd⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hpos.ne'⟩, (hu a ha).2.2.1⟩
    exact (card_le_card sub).trans (Finset.le_sup (f := divisorCountIn A)
      (mem_Ico.mpr ⟨hpos, (sample_le m ht).trans_lt hy⟩))
  calc
    _ = ∑ a ∈ U, (a : ℝ)⁻¹ * (m * X : ℝ) ^ h := Finset.sum_mul ..
    _ ≤ ∑ a ∈ U, ((H a).card : ℝ) := sum_le_sum hL
    _ = ∑ u ∈ T, ((K u).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _u ∈ T, (peak A Y : ℝ) := sum_le_sum fun u ht ↦ by exact_mod_cast hR u ht
    _ = _ := by simp [T, trials, Fintype.card_piFinset]

private lemma global_bound (A : Set ℕ) (k : ℕ) (M : ℝ)
    (hf : ∀ᶠ x in atTop, (peak A x : ℝ) ≤ M * mass (cut A x) ^ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, (peak A x : ℝ) ≤ C * (1 + mass (cut A x)) ^ k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  let C : ℝ := |M| + peak A N + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg M, Nat.cast_nonneg (α := ℝ) (peak A N)]
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hm := mass_nonneg (cut A x)
  by_cases hx : N ≤ x
  · apply (hN x hx).trans
    calc
      _ ≤ |M| * mass (cut A x) ^ k := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hm _)
      _ ≤ _ := mul_le_mul (by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) (peak A N)])
        (pow_le_pow_left₀ hm (by linarith) _) (pow_nonneg hm _) (by linarith)
  · calc
      _ ≤ (peak A N : ℝ) := by exact_mod_cast peak_mono A (le_of_not_ge hx)
      _ ≤ C := by dsimp [C]; linarith [abs_nonneg M]
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))

private lemma sparse_bound (A : Set ℕ) (k : ℕ) (C : ℝ) (hC : 1 ≤ C)
    (hb : ∀ x, (peak A x : ℝ) ≤ C * (1 + mass (cut A x)) ^ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, mass (cut A (scale (j + 1))) ≤ B * (j + 2 : ℝ) ^ (2 * k + 1) := by
  classical
  let h := 2 * k + 1
  let D := C * (6 * (h + 1 : ℝ)) ^ k * 4 ^ h
  refine ⟨D + 20 ^ h, by dsimp [D]; positivity, fun j ↦ ?_⟩
  let m : ℕ := 2 ^ (j + 1)
  let X := scale (j + 1)
  have hX : X = 2 ^ m := rfl
  have hm : 2 ≤ m := Nat.le_self_pow (by omega) 2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  let L := (m + 2) * m * h + 1
  have hY : (4 * X) ^ (m * h) < 2 ^ L := by
    have he : 4 * X = 2 ^ (m + 2) := by rw [hX, pow_add]; omega
    rw [he, ← pow_mul, ← Nat.mul_assoc]
    exact Nat.pow_lt_pow_right (by decide) (by dsimp [L]; omega)
  have hL : 1 + (1 + (L : ℝ)) ≤ (6 * (h + 1 : ℝ)) * (m : ℝ) ^ 2 := by
    dsimp [L]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) h, mul_nonneg (sub_nonneg.mpr hmR)
      (Nat.cast_nonneg (α := ℝ) h), mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hmR (n := 2)))
        (Nat.cast_nonneg (α := ℝ) h), mul_nonneg (show (0 : ℝ) ≤ m ^ 2 - (m : ℝ) by nlinarith)
          (Nat.cast_nonneg (α := ℝ) h)]
  have hdy : (peak A (2 ^ L) : ℝ) ≤ C * (6 * (h + 1 : ℝ)) ^ k * (m : ℝ) ^ h := by
    apply (hb _).trans
    have base := (add_le_add_right (dyadic_mass A L) 1).trans hL
    calc
      _ ≤ C * ((6 * (h + 1 : ℝ)) * (m : ℝ) ^ 2) ^ k := by
        gcongr
        linarith [mass_nonneg (cut A (2 ^ L))]
      _ ≤ _ := by rw [mul_pow, ← pow_mul, ← mul_assoc]; gcongr; dsimp [h]; omega
  let s := cut A X
  let G := s.filter (good m h)
  let E := s.filter (fun a ↦ ¬good m h a)
  have hg := average_mass (A := A) (U := G) (h := h) (m := m) (X := X) (Y := 2 ^ L)
    (by omega) (by
      intro a ha
      obtain ⟨hs, hgood⟩ := mem_filter.mp ha
      obtain ⟨ha', hA⟩ := mem_filter.mp hs
      exact ⟨(mem_Ico.mp ha').1, (mem_Ico.mp ha').2.le, hA, hgood⟩) hY
  have hG : mass G ≤ D := by
    have hXpos : 0 < (X : ℝ) := by rw [hX]; positivity
    have hMpos : 0 < (m : ℝ) := by linarith
    apply le_of_mul_le_mul_right (a := ((m : ℝ) * X) ^ h) _ (by positivity)
    calc
      _ ≤ _ := hg
      _ ≤ (4 * X : ℝ) ^ h * (C * (6 * (h + 1 : ℝ)) ^ k * (m : ℝ) ^ h) := by gcongr
      _ = _ := by dsimp [D]; simp only [mul_pow]; ring
  have hatom : mass (atoms m X) ≤ 20 * (j + 2 : ℝ) := by
    apply (mass_union _ _).trans
    have hi := mass_interval (m * m)
    have hp := prime_mass (j + 1)
    have hl : Real.log (m * m : ℕ) = (2 * ((j : ℝ) + 1)) * Real.log 2 := by
      simp [m, Nat.cast_pow, Real.log_mul, Real.log_pow]
      ring
    rw [hl] at hi
    push_cast at hp
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    change _ + mass (Nat.primesLE (scale (j + 1))) ≤ _
    nlinarith [Nat.cast_nonneg (α := ℝ) j, mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
      (show 0 ≤ 1 - Real.log 2 by linarith)]
  have hE : mass E ≤ (20 * (j + 2 : ℝ)) ^ h := by
    apply (represented_mass (atoms m X) E h ?_).trans (pow_le_pow_left₀ (mass_nonneg _) hatom _)
    intro a ha
    obtain ⟨ha, hn⟩ := mem_filter.mp ha
    have hI := mem_Ico.mp (mem_filter.mp ha).1
    exact (split_products m X hm (2 * k) hI.1 hI.2.le).resolve_left hn
  have heq : s = G ∪ E := by ext a; simp [G, E]; tauto
  change mass s ≤ _
  rw [heq]
  apply (mass_union _ _).trans ((add_le_add hG hE).trans ?_)
  rw [mul_pow, add_mul]
  have hnon : 0 ≤ D := by dsimp [D]; positivity
  have hh1 : (1 : ℝ) ≤ (j + 2 : ℝ) ^ h := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  exact add_le_add_left (le_mul_of_one_le_right hnon hh1) _

private lemma card_le_peak_prod (A : Set ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a ∧ a ∈ A)
    {Y : ℕ} (hy : ∏ a ∈ s, a < Y) : s.card ≤ peak A Y := by
  classical
  let n := ∏ a ∈ s, a
  have hn : 0 < n := prod_pos fun a ha ↦ (hs a ha).1
  have sub : s ⊆ n.divisors.filter (· ∈ A) := fun a ha ↦ mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id ha, hn.ne'⟩, (hs a ha).2⟩
  exact (card_le_card sub).trans (le_sup (f := divisorCountIn A) (mem_Ico.mpr ⟨hn, hy⟩))

private lemma card_dyadic (A : Set ℕ) (k : ℕ) (C B : ℝ) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hb : ∀ x, (peak A x : ℝ) ≤ C * (1 + mass (cut A x)) ^ k)
    (hs : ∀ j : ℕ, mass (cut A (scale (j + 1))) ≤ B * (j + 2 : ℝ) ^ (2 * k + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, ((cut A (2 ^ (j + 1))).card : ℝ) ≤
      K * (j + 1 : ℝ) ^ ((2 * k + 1) * k) := by
  classical
  let h := 2 * k + 1
  let K := C * ((1 + B) * 4 ^ h) ^ k
  refine ⟨K, by dsimp [K]; positivity, fun j ↦ ?_⟩
  let y := 2 ^ (j + 1)
  let s := cut A y
  have hy : 1 ≤ y := show 0 < 2 ^ (j + 1) by positivity
  have hi (a : ℕ) (ha : a ∈ s) : 1 ≤ a ∧ a < y := mem_Ico.mp (mem_filter.mp ha).1
  have hc : s.card ≤ y := by
    apply (card_le_card (t := range y) (fun a ha ↦ mem_range.mpr (hi a ha).2)).trans
    simp
  have hprod : ∏ a ∈ s, a ≤ y ^ y := calc
    _ ≤ ∏ _a ∈ s, y := Finset.prod_le_prod fun a ha ↦ (hi a ha).2.le
    _ ≤ y ^ y := by simpa using Nat.pow_le_pow_right hy hc
  have hlt : y ^ y < scale (2 * (j + 1) + 1) := by
    have ht := Nat.lt_pow_self (n := j + 1) (by decide : 1 < 2)
    have hh : (j + 1) * y < y * y := Nat.mul_lt_mul_of_pos_right ht hy
    change (2 ^ (j + 1)) ^ y < 2 ^ (2 ^ (2 * (j + 1) + 1))
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    apply lt_of_lt_of_le hh
    dsimp [y]; rw [← pow_add, two_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcard := card_le_peak_prod A s (fun a ha ↦ ⟨(hi a ha).1, (mem_filter.mp ha).2⟩)
    (hprod.trans_lt hlt)
  have hmass := hs (2 * (j + 1))
  push_cast at hmass
  have hle : 1 + mass (cut A (scale (2 * (j + 1) + 1))) ≤ ((1 + B) * 4 ^ h) * (j + 1 : ℝ) ^ h := by
    have hj0 := Nat.cast_nonneg (α := ℝ) j
    have hpow : (2 * ((j : ℝ) + 1) + 2) ^ h ≤ (4 * (j + 1 : ℝ)) ^ h :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h1 := one_le_pow₀ (show 1 ≤ (4 * (j + 1 : ℝ)) by linarith) (n := h)
    have hp := mul_le_mul_of_nonneg_left hpow hB
    rw [mul_pow] at h1 hp
    dsimp [h] at *
    nlinarith only [hmass, h1, hp]
  calc
    _ ≤ (peak A (scale (2 * (j + 1) + 1)) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hb _
    _ ≤ C * (((1 + B) * 4 ^ h) * (j + 1 : ℝ) ^ h) ^ k := by
      gcongr
      linarith [mass_nonneg (cut A (scale (2 * (j + 1) + 1)))]
    _ = _ := by dsimp [K, h]; rw [mul_pow, ← pow_mul]; ring

private lemma mass_bounded (A : Set ℕ) (d : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hcard : ∀ j : ℕ, ((cut A (2 ^ (j + 1))).card : ℝ) ≤ K * (j + 1 : ℝ) ^ d) :
    ∃ B : ℝ, ∀ x, mass (cut A x) ≤ B := by
  classical
  let f (j : ℕ) : ℝ := K * (j + 1 : ℝ) ^ d * (1 / 2 : ℝ) ^ j
  have hf : Summable f := by
    have ht : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * (1 / 2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)
    have hshift := ((summable_nat_add_iff 1).mpr ht).mul_left (2 * K)
    apply hshift.congr
    intro j
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
  have step (j : ℕ) : mass (cut A (2 ^ (j + 1))) ≤ mass (cut A (2 ^ j)) + f j := by
    let T := (cut A (2 ^ (j + 1))).filter (fun a ↦ 2 ^ j ≤ a)
    have sub : cut A (2 ^ (j + 1)) ⊆ cut A (2 ^ j) ∪ T := by
      intro a ha
      obtain ⟨hia, haA⟩ := mem_filter.mp ha
      by_cases hh : 2 ^ j ≤ a
      · exact mem_union_right _ (mem_filter.mpr ⟨ha, hh⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hia).1, by omega⟩, haA⟩)
    have hT : mass T ≤ f j := calc
      _ ≤ ∑ _a ∈ T, ((2 : ℝ) ^ j)⁻¹ := sum_le_sum fun a ha ↦ by
        apply inv_anti₀ (by positivity)
        exact_mod_cast (mem_filter.mp ha).2
      _ = (T.card : ℝ) * (1 / 2 : ℝ) ^ j := by simp [one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (hcard j)) (by positivity)
    exact (mass_mono sub).trans ((mass_union _ _).trans (add_le_add_right hT _))
  have dy (n : ℕ) : mass (cut A (2 ^ n)) ≤ ∑ j ∈ range n, f j := by
    induction n with
    | zero => simp [cut, mass]
    | succ n ih => rw [sum_range_succ]; exact (step n).trans (add_le_add_left ih _)
  refine ⟨∑' j, f j, fun x ↦ ?_⟩
  apply le_trans (mass_mono (t := cut A (2 ^ x)) ?_) ((dy x).trans (hf.sum_le_tsum _ ?_))
  · intro a ha
    obtain ⟨hi, hA⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (Nat.lt_pow_self (by decide))⟩, hA⟩
  · intro j _; dsimp [f]; positivity

private lemma large_subset (A : Set ℕ) (hA : A.Infinite) (N : ℕ) :
    ∃ s : Finset ℕ, s.card = N ∧ ∀ a ∈ s, 0 < a ∧ a ∈ A := by
  induction N with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨s, hs, hsA⟩ := ih
    have hn : ¬ A ⊆ ((insert 0 s : Finset ℕ) : Set ℕ) := fun sub ↦
      hA (((insert 0 s : Finset ℕ).finite_toSet).subset sub)
    obtain ⟨a, haA, hnot⟩ := Set.not_subset.mp hn
    have hnot' : a ≠ 0 ∧ a ∉ s := by simpa using hnot
    refine ⟨insert a s, by simp [hnot'.2, hs], fun n hn ↦ ?_⟩
    rcases mem_insert.mp hn with rfl | hn
    · exact ⟨Nat.pos_of_ne_zero hnot'.1, haA⟩
    · exact hsA _ hn

/--
**Divisor counts from a set outgrow every power of its reciprocal sum.**
For every infinite set $A$ of natural numbers, every natural number $k$ and every real $M$, there
are infinitely many natural numbers $x$ with

$$\max_{1 \le n < x} d_A(n) > M \Bigl(\sum_{n \in A,\ 1 \le n < x} \frac1n\Bigr)^k,$$

where $d_A(n)$ is the number of elements of $A$ dividing $n$ (the maximum is $0$ when $x \le 1$).
That is, the quotient has limit superior $\infty$.

It asserts the proposition [Erdős Problem 444 (divisors from a set versus its reciprocal
sum)](max-divisor-count-beats-reciprocal-sum-p.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #444, https://www.erdosproblems.com/444 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "The answer is yes, proved by Erdős
  and Sárkőzy [ErSa80].").
- P. Erdős and A. Sárközy, Some asymptotic formulas on generalized divisor functions. IV, Studia
  Sci. Math. Hungar. (1980), 467–479.
-/
public theorem maxDivisorCountBeatsReciprocalSumPowers_holds :
    maxDivisorCountBeatsReciprocalSumPowers := by
  classical
  intro A hA k M
  by_contra hf
  have hfail : ∀ᶠ x in atTop, (peak A x : ℝ) ≤ M * mass (cut A x) ^ k := by
    simpa only [Filter.not_frequently, not_lt, peak, cut, mass, one_div] using hf
  obtain ⟨C, hC, hb⟩ := global_bound A k M hfail
  obtain ⟨B, hB, hs⟩ := sparse_bound A k C hC hb
  obtain ⟨K, hK, hc⟩ := card_dyadic A k C B hC hB hb hs
  obtain ⟨F, hF⟩ := mass_bounded A _ K hK hc
  obtain ⟨N, hN⟩ := exists_nat_gt (C * (1 + F) ^ k)
  obtain ⟨s, hcard, hmem⟩ := large_subset A hA N
  let x := (∏ a ∈ s, a) + 1
  have hpeak : (N : ℝ) ≤ peak A x := by
    rw [← hcard]; exact_mod_cast card_le_peak_prod A s hmem (Nat.lt_succ_self _)
  apply hN.not_ge (hpeak.trans ((hb x).trans ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [mass_nonneg (cut A x)])
    (add_le_add_right (hF x) 1) _) (by linarith)

end MathlibExt.NumberTheory.DivisorCountReciprocalSumErdosProblem444Wanted

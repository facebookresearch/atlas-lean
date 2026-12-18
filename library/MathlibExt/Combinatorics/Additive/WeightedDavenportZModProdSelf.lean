/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Combinatorics/Additive/ErdosGinzburgZiv.lean` (Mathlib):
Copyright (c) 2023 Yaël Dillies. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Yaël Dillies
-/

module

public import MathlibExt.Combinatorics.Additive.WeightedDavenportProd
import MathlibExt.Combinatorics.Additive.CombinatorialNullstellensatz
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Data.ZMod.Basic

/-!
# Weighted Davenport constant of $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$

The main result, `weightedDavenport_zmod_prod_self_of_dvd`, shows that for natural numbers $m$
and $n$ with $m \mid n$, every weight set $A$ with
$n/m \in A \subseteq \{1, \dots, \lceil n/(m-1) \rceil - 1\}$ has weighted Davenport constant
$D_A(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}) = 2m - 1$.

The lower bound is the coordinate-block construction `exists_weightedZeroSumFree_zmod_prod`.
For the upper bound, multiplying by the weight $n/m$ reduces the problem to Olson's bound
$D(\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}) \le 2m - 1$. It is proved here for
integer vectors by induction on the prime factors of $m$, starting from the Chevalley–Warning
theorem for primes. These two steps adapt Mathlib's proof of the Erdős–Ginzburg–Ziv theorem
(`ZMod.erdos_ginzburg_ziv`).

The theorem `weightedDavenport_one_zmod_prod_of_dvd` computes the ordinary Davenport constant
$D(\mathbb{Z}/h\mathbb{Z} \oplus \mathbb{Z}/k\mathbb{Z}) = h + k - 1$ for $h \mid k$. The lower
bound is the coordinate-block construction for $h \ge 2$ and a run of copies of $(0, 1)$ for
$h = 1$. For the upper bound, writing $h = p h'$ and $k = p k'$ with $p$ prime, the extraction of
disjoint sets with sums in $p\mathbb{Z}^2$ above leaves $h' + k' - 1$ sums to which the case
$(h', k')$ applies by induction; the base case $h = 1$ is a pigeonhole argument on prefix sums.
-/

namespace MetaMathlibExt
namespace weightedDavenport_zmod_prod_self_of_dvd

open Finset MvPolynomial

-- Chevalley–Warning for the polynomials `∑ i ∈ S, f j i • X i ^ (p - 1)`, one for each `j`: a
-- nonzero common zero `y` selects the positions `i` with `y i ≠ 0`, where `y i ^ (p - 1) = 1`.
private theorem exists_sum_eq_zero {p : ℕ} [Fact p.Prime] {ι κ : Type*} [Fintype κ]
    (S : Finset ι) (f : κ → ι → ZMod p) (hS : Fintype.card κ * (p - 1) < #S) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ j, ∑ i ∈ T, f j i = 0 := by
  classical
  let F (j : κ) : MvPolynomial S (ZMod p) := ∑ i : S, f j i • X i ^ (p - 1)
  have hdeg : ∑ j ∈ univ, (F j).totalDegree < Fintype.card S := calc
    ∑ j ∈ univ, (F j).totalDegree ≤ ∑ _j : κ, (p - 1) := by
      gcongr with j
      exact totalDegree_finsetSum_le fun i _ =>
        (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le
    _ < Fintype.card S := by simpa using hS
  have hp : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨y, hy0, hy⟩ :=
    MathlibExt.Combinatorics.Additive.CombinatorialNullstellensatz.exists_ne_common_zero hdeg
      (x := 0) (by simp [F, hp])
  refine ⟨(univ.filter fun i : S => y i ≠ 0).map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨i, -, rfl⟩ := mem_map.mp hi
    exact i.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact ⟨i, mem_map.mpr ⟨i, by simpa using hi, rfl⟩⟩
  · intro j
    simpa [F, ZMod.pow_card_sub_one, sum_filter] using hy j (mem_univ j)

-- Integer vectors whose two coordinate sums vanish modulo `p` add up to a multiple of `p`.
private theorem exists_sum_eq_smul_of_cast {p : ℕ} {ι : Type*} (T : Finset ι) (v : ι → ℤ × ℤ)
    (h₁ : ∑ i ∈ T, ((v i).1 : ZMod p) = 0) (h₂ : ∑ i ∈ T, ((v i).2 : ZMod p) = 0) :
    ∃ w : ℤ × ℤ, ∑ i ∈ T, v i = (p : ℤ) • w := by
  rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] at h₁ h₂
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨(a, b), Prod.ext (by simpa [Prod.fst_sum] using ha) (by simpa [Prod.snd_sum] using hb)⟩

-- The Davenport bound for `(ℤ/pℤ)²`: among `2p - 1` integer vectors, some non-empty set of
-- them has sum in `p • ℤ²`.
private theorem exists_of_two_mul_sub_one_le {p : ℕ} [Fact p.Prime] {ι : Type*}
    (S : Finset ι) (v : ι → ℤ × ℤ) (hS : 2 * p - 1 ≤ #S) :
    ∃ T ⊆ S, T.Nonempty ∧ ∃ w : ℤ × ℤ, ∑ i ∈ T, v i = (p : ℤ) • w := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨T, hTS, hT, h⟩ := exists_sum_eq_zero (p := p) S
    (fun (b : Bool) i => if b then ((v i).1 : ZMod p) else ((v i).2 : ZMod p))
    (by simp only [Fintype.card_bool]; omega)
  exact ⟨T, hTS, hT, exists_sum_eq_smul_of_cast T v (by simpa using h true)
    (by simpa using h false)⟩

-- Among `3p - 2` integer vectors, some non-empty set of at most `p` of them has sum in
-- `p • ℤ²`. Chevalley–Warning with the extra polynomial `∑ X i ^ (p - 1)` gives such a set `T`
-- with `#T = p` or `#T = 2p`. In the second case, the Davenport bound gives such a set `U` among
-- all but one of the terms of `T`; then `U` or `T \ U` has at most `p` terms.
private theorem exists_card_le_of_three_mul_sub_two_le {p : ℕ} [Fact p.Prime] {ι : Type*}
    (S : Finset ι) (v : ι → ℤ × ℤ) (hS : 3 * p - 2 ≤ #S) :
    ∃ T ⊆ S, T.Nonempty ∧ #T ≤ p ∧ ∃ w : ℤ × ℤ, ∑ i ∈ T, v i = (p : ℤ) • w := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨S', hS'S, hS'⟩ := exists_subset_card_eq hS
  obtain ⟨T, hTS', hT, h⟩ := exists_sum_eq_zero (p := p) S'
    (fun (b : Option Bool) i => b.elim 1 fun c =>
      if c then ((v i).1 : ZMod p) else ((v i).2 : ZMod p))
    (by simp only [Fintype.card_option, Fintype.card_bool, hS']; omega)
  obtain ⟨w, hw⟩ := exists_sum_eq_smul_of_cast T v (by simpa using h (some true))
    (by simpa using h (some false))
  have hTS : T ⊆ S := hTS'.trans hS'S
  have hcard : #T ≤ 3 * p - 2 := hS' ▸ card_le_card hTS'
  obtain ⟨c, hc⟩ : p ∣ #T := by
    have h₀ := h none
    simp only [Option.elim_none, sum_const, nsmul_eq_mul, mul_one] at h₀
    exact (ZMod.natCast_eq_zero_iff _ _).mp h₀
  have hc3 : c < 3 := by
    by_contra! h3
    have := Nat.mul_le_mul_left p h3
    omega
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  · simp [card_eq_zero.mp (by simpa using hc)] at hT
  · exact ⟨T, hTS, hT, by omega, w, hw⟩
  · obtain ⟨i₀, hi₀⟩ := hT
    obtain ⟨U, hUT, hU, u, hu⟩ := exists_of_two_mul_sub_one_le (p := p) (T.erase i₀) v
      (by rw [card_erase_of_mem hi₀]; omega)
    have hUT' : U ⊆ T := hUT.trans (erase_subset i₀ T)
    by_cases hUp : #U ≤ p
    · exact ⟨U, hUT'.trans hTS, hU, hUp, u, hu⟩
    · refine ⟨T \ U, sdiff_subset.trans hTS, ⟨i₀, mem_sdiff.mpr ⟨hi₀, fun hi => ?_⟩⟩, ?_,
        w - u, ?_⟩
      · simpa using hUT hi
      · rw [card_sdiff_of_subset hUT']
        omega
      · rw [smul_sub, ← hw, ← hu, eq_sub_iff_add_eq, sum_sdiff hUT']

-- Removing zero sums one at a time: from `j p + 2p - 1` integer vectors one can take `j + 1`
-- pairwise disjoint non-empty sets of them, each with sum in `p • ℤ²`.
private theorem exists_disjoint_family {p : ℕ} [Fact p.Prime] {ι : Type*} (v : ι → ℤ × ℤ)
    (j : ℕ) (S : Finset ι) (hS : j * p + (2 * p - 1) ≤ #S) :
    ∃ 𝒜 : Finset (Finset ι), #𝒜 = j + 1 ∧ (𝒜 : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ T ∈ 𝒜, T ⊆ S ∧ T.Nonempty ∧ ∃ w : ℤ × ℤ, ∑ i ∈ T, v i = (p : ℤ) • w := by
  classical
  induction j generalizing S with
  | zero =>
    obtain ⟨T, hTS, hT, hw⟩ := exists_of_two_mul_sub_one_le S v (by simpa using hS)
    refine ⟨{T}, card_singleton T, by simp, fun U hU => ?_⟩
    rw [mem_singleton.mp hU]
    exact ⟨hTS, hT, hw⟩
  | succ j ih =>
    have hp := (Fact.out : p.Prime).two_le
    rw [Nat.succ_mul] at hS
    obtain ⟨T, hTS, hT, hTp, hw⟩ :=
      exists_card_le_of_three_mul_sub_two_le (p := p) S v (by omega)
    obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := ih (S \ T) (by rw [card_sdiff_of_subset hTS]; omega)
    have hT𝒜 : T ∉ 𝒜 := fun hmem => by
      obtain ⟨i, hi⟩ := hT
      simpa [hi] using (h𝒜 T hmem).1 hi
    refine ⟨insert T 𝒜, by rw [card_insert_of_notMem hT𝒜, h𝒜card], ?_, ?_⟩
    · rw [coe_insert]
      exact h𝒜disj.insert fun U hU _ => disjoint_sdiff.mono_right (h𝒜 U hU).1
    · intro U hU
      rcases mem_insert.mp hU with rfl | hU
      · exact ⟨hTS, hT, hw⟩
      · obtain ⟨hUS, hU', hw'⟩ := h𝒜 U hU
        exact ⟨hUS.trans sdiff_subset, hU', hw'⟩

-- Olson's bound `D((ℤ/mℤ)²) ≤ 2m - 1` for integer vectors. For `m = p m'` with `p` prime, take
-- `2m' - 1` disjoint sets with sums `p • w T`, then apply the bound for `m'` to the `w T`.
private theorem exists_sum_eq_smul (m : ℕ) : 0 < m → ∀ {ι : Type*} (S : Finset ι)
    (v : ι → ℤ × ℤ), 2 * m - 1 ≤ #S →
      ∃ T ⊆ S, T.Nonempty ∧ ∃ w : ℤ × ℤ, ∑ i ∈ T, v i = (m : ℤ) • w := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm ι S v hS
  classical
  obtain rfl | hm1 := eq_or_ne m 1
  · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < #S)
    exact ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty i, v i, by simp⟩
  obtain ⟨p, hp, m', rfl⟩ := Nat.exists_prime_and_dvd hm1
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hm' : 0 < m' := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  have hlt : m' < p * m' := lt_mul_left hm' hp.one_lt
  have hsplit : (2 * m' - 2) * p + 2 * p = 2 * (p * m') := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_assoc, Nat.mul_comm m' p]
  obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ :=
    exists_disjoint_family (p := p) v (2 * m' - 2) S (by omega)
  choose! w hw using fun T hT => (h𝒜 T hT).2.2
  obtain ⟨ℬ, hℬ𝒜, hℬ, u, hu⟩ := ih m' hlt hm' 𝒜 w (by omega)
  refine ⟨ℬ.biUnion id, biUnion_subset.mpr fun T hT => (h𝒜 T (hℬ𝒜 hT)).1, ?_, u, ?_⟩
  · obtain ⟨T, hT⟩ := hℬ
    obtain ⟨i, hi⟩ := (h𝒜 T (hℬ𝒜 hT)).2.1
    exact ⟨i, mem_biUnion.mpr ⟨T, hT, hi⟩⟩
  · rw [sum_biUnion (h𝒜disj.subset (coe_subset.mpr hℬ𝒜))]
    calc ∑ T ∈ ℬ, ∑ i ∈ id T, v i = ∑ T ∈ ℬ, (p : ℤ) • w T :=
          sum_congr rfl fun T hT => hw T (hℬ𝒜 hT)
      _ = ((p * m' : ℕ) : ℤ) • u := by rw [← smul_sum, hu, smul_smul, Nat.cast_mul]

-- Pigeonhole on prefix sums: among `k` integers some non-empty subset has sum divisible by `k`.
private theorem exists_dvd_sum {ι : Type*} {k : ℕ} (hk : 0 < k) (f : ι → ℤ) (S : Finset ι)
    (hS : k ≤ #S) : ∃ T ⊆ S, T.Nonempty ∧ (k : ℤ) ∣ ∑ i ∈ T, f i := by
  classical
  obtain ⟨S', hS'S, hS'⟩ := exists_subset_card_eq hS
  have : NeZero k := ⟨hk.ne'⟩
  let e : Fin k ≃ S' := (S'.equivFinOfCardEq hS').symm
  let g : Fin k → ℤ := fun i => f (e i)
  let P (j : Fin (k + 1)) : Finset (Fin k) := univ.filter fun i => (i : ℕ) < j
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (k + 1) => ((∑ i ∈ P j, g i : ℤ) : ZMod k)) (by simp)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hPab : P a ⊆ P b := fun i hi => by
    simp only [P, mem_filter, mem_univ, true_and] at hi ⊢
    exact lt_trans hi (Fin.lt_def.mp hlt)
  have hne : ((P b) \ P a).Nonempty := ⟨⟨a, by omega⟩, by
    simp [P, Fin.lt_def.mp hlt]⟩
  refine ⟨((P b) \ P a).map ((e.toEmbedding).trans (Function.Embedding.subtype _)),
    ?_, hne.map, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact hS'S (e i).2
  · rw [sum_map]
    have : ((∑ i ∈ P b \ P a, g i : ℤ) : ZMod k) = 0 := by
      rw [sum_sdiff_eq_sub hPab, Int.cast_sub, h, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

-- The Davenport bound for `ℤ/hℤ × ℤ/kℤ` with `h ∣ k` for integer vectors: among `h + k - 1`
-- of them, some non-empty set has sum in `hℤ × kℤ`. For `h = p h'` and `k = p k'`, take
-- `h' + k' - 1` disjoint sets with sums `p • w T`, then apply the bound for `h'` and `k'`.
private theorem exists_sum_eq_mul_mul (h : ℕ) : 0 < h → ∀ {ι : Type*} {k : ℕ}, 0 < k → h ∣ k →
    ∀ (S : Finset ι) (v : ι → ℤ × ℤ), h + k - 1 ≤ #S →
      ∃ T ⊆ S, T.Nonempty ∧ ∃ a b : ℤ, ∑ i ∈ T, v i = ((h : ℤ) * a, (k : ℤ) * b) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro hh ι k hk hdvd S v hS
  classical
  obtain rfl | h1 := eq_or_ne h 1
  · obtain ⟨T, hTS, hT, hd⟩ := exists_dvd_sum hk (fun i => (v i).2) S (by omega)
    obtain ⟨b, hb⟩ := hd
    exact ⟨T, hTS, hT, ∑ i ∈ T, (v i).1, b, Prod.ext (by simp [Prod.fst_sum])
      (by simpa [Prod.snd_sum] using hb)⟩
  obtain ⟨p, hp, h', rfl⟩ := Nat.exists_prime_and_dvd h1
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  obtain ⟨k', rfl⟩ := (dvd_mul_right p h').trans hdvd
  have hh' : 0 < h' := Nat.pos_of_ne_zero fun h => by simp [h] at hh
  have hk' : 0 < k' := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have hdvd' : h' ∣ k' := Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd
  have hlt : h' < p * h' := lt_mul_left hh' hp.one_lt
  have hsplit : (h' + k' - 2) * p + 2 * p = (h' + k') * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hsplit2 : (h' + k') * p = p * h' + p * k' := by rw [Nat.add_mul]; ring
  obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ :=
    exists_disjoint_family (p := p) v (h' + k' - 2) S (by omega)
  choose! w hw using fun T hT => (h𝒜 T hT).2.2
  obtain ⟨ℬ, hℬ𝒜, hℬ, a, b, hab⟩ := ih h' hlt hh' hk' hdvd' 𝒜 w (by omega)
  refine ⟨ℬ.biUnion id, biUnion_subset.mpr fun T hT => (h𝒜 T (hℬ𝒜 hT)).1, ?_, a, b, ?_⟩
  · obtain ⟨T, hT⟩ := hℬ
    obtain ⟨i, hi⟩ := (h𝒜 T (hℬ𝒜 hT)).2.1
    exact ⟨i, mem_biUnion.mpr ⟨T, hT, hi⟩⟩
  · rw [sum_biUnion (h𝒜disj.subset (coe_subset.mpr hℬ𝒜))]
    calc ∑ T ∈ ℬ, ∑ i ∈ id T, v i = ∑ T ∈ ℬ, (p : ℤ) • w T :=
          sum_congr rfl fun T hT => hw T (hℬ𝒜 hT)
      _ = ((p * h' : ℕ) * a, (p * k' : ℕ) * b) := by
          rw [← smul_sum, hab]
          ext <;> simp [mul_assoc]

end weightedDavenport_zmod_prod_self_of_dvd

open weightedDavenport_zmod_prod_self_of_dvd in
/-- **Weight sets with weighted Davenport constant $2m - 1$ on
$\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$.** Let $m$ and $n$ be natural numbers with
$m \mid n$. Every finite set $A$ of natural numbers with
$n/m \in A \subseteq \{1, \dots, \lceil n/(m-1) \rceil - 1\}$ has $A$-weighted Davenport constant
$D_A(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}) = 2m - 1$. Here $n/m$ is natural-number
division, $m - 1$ and $\lceil n/(m-1) \rceil - 1$ are truncated at zero, and natural-number
ceiling division by zero is zero.

These hypotheses force $m \ge 2$ and $n \ge 2$, which the source assumes: for $m = 0$ the weight
$n/m = 0$ is not in $\{1, 2, \dots\}$, for $m = 1$ the interval
$\{1, \dots, \lceil n/0 \rceil - 1\}$ is empty, and $m \le n$ since $n/m \ge 1$. This is derived
here.

Source: Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
Constants*, INTEGERS 26 (2026), Article A89, Corollary 2 (`integers-2026-A89-cor-2`). -/
public theorem weightedDavenport_zmod_prod_self_of_dvd (m n : ℕ)
    (hdvd : m ∣ n) (A : Finset ℕ) (hmem : n / m ∈ A)
    (hsub : A ⊆ Finset.Icc 1 (n ⌈/⌉ (m - 1) - 1)) :
    weightedDavenport A (ZMod n × ZMod n) = ((2 * m - 1 : ℕ) : ℕ∞) := by
  have hw := Finset.mem_Icc.mp (hsub hmem)
  -- `n / m ≥ 1` rules out `m = 0`, and for `m = 1` the weight interval is empty.
  have hm : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · simp at hw
      · simp at hw
        omega
    · exact h
  have hn : 2 ≤ n := hm.trans (Nat.div_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hw.1)).2
  apply le_antisymm
  · -- Lift to integer vectors, find a sum in `m • ℤ²` and scale it by the weight `n / m`.
    apply weightedDavenport_le
    intro s hs hfree
    have : NeZero n := ⟨by omega⟩
    let φ : ℤ × ℤ →+ ZMod n × ZMod n :=
      (Int.castAddHom (ZMod n)).prodMap (Int.castAddHom (ZMod n))
    let v (i : Fin s.length) : ℤ × ℤ := ((s.get i).1.val, (s.get i).2.val)
    have hv (i : Fin s.length) : φ (v i) = s.get i := by
      simp [φ, v]
    obtain ⟨T, -, hT, w, hw⟩ := exists_sum_eq_smul m (by omega) Finset.univ v (by simp [hs])
    apply hfree T hT (fun _ => n / m) (fun _ _ => hmem)
    calc ∑ i ∈ T, (n / m) • s.get i = φ ((n / m) • ∑ i ∈ T, v i) := by
          simp only [map_nsmul, map_sum, hv, Finset.smul_sum]
      _ = φ (n • w) := by rw [hw, natCast_zsmul, smul_smul, Nat.div_mul_cancel hdvd]
      _ = 0 := by
          rw [map_nsmul]
          ext <;> simp [nsmul_eq_mul]
  · -- The coordinate blocks of Lemma 2 for `k = 1` have length `2m - 2` by Lemma 1.
    have h := exists_weightedZeroSumFree_zmod_prod m n 1 hm hn hdvd le_rfl
    rw [Nat.one_mul, ceilDiv_ceilDiv_sub_one_sub_one_of_dvd m n hm hn hdvd] at h
    obtain ⟨s, hlen, hfree⟩ := h
    have hA : IsWeightedZeroSumFree A s :=
      fun I hI a ha => hfree I hI a fun i hi => hsub (ha i hi)
    rw [show 2 * m - 1 = s.length + 1 by omega, Nat.cast_add_one]
    exact Order.add_one_le_of_lt (lt_weightedDavenport hA)


open weightedDavenport_zmod_prod_self_of_dvd in
/-- **Olson's theorem for groups of rank at most two.** For positive integers $h$ and $k$ with
$h \mid k$, the Davenport constant $D(G) = D_{\{1\}}(G)$ of
$G = \mathbb{Z}/h\mathbb{Z} \oplus \mathbb{Z}/k\mathbb{Z}$ is $D(G) = h + k - 1$.

Source: Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
Constants*, INTEGERS 26 (2026), Article A89, Theorem 3 (`integers-2026-A89-thm-3`). -/
public theorem weightedDavenport_one_zmod_prod_of_dvd (h k : ℕ) (hh : 1 ≤ h)
    (hdvd : h ∣ k) (hk : 1 ≤ k) :
    weightedDavenport {1} (ZMod h × ZMod k) = ((h + k - 1 : ℕ) : ℕ∞) := by
  have : NeZero h := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  apply le_antisymm
  · -- Lift to integer vectors and find a sum in `hℤ × kℤ`.
    apply weightedDavenport_le
    intro s hs hfree
    let φ : ℤ × ℤ →+ ZMod h × ZMod k :=
      (Int.castAddHom (ZMod h)).prodMap (Int.castAddHom (ZMod k))
    let v (i : Fin s.length) : ℤ × ℤ := ((s.get i).1.val, (s.get i).2.val)
    have hv (i : Fin s.length) : φ (v i) = s.get i := by
      simp [φ, v]
    obtain ⟨T, -, hT, a, b, hab⟩ :=
      exists_sum_eq_mul_mul h hh (by omega : 0 < k) hdvd Finset.univ v (by simp [hs])
    apply hfree T hT (fun _ => 1) (by simp)
    calc ∑ i ∈ T, 1 • s.get i = φ (∑ i ∈ T, v i) := by simp [hv]
      _ = 0 := by rw [hab]; simp [φ]
  · obtain rfl | hh2 := eq_or_lt_of_le hh
    · -- `h = 1`: `k - 1` copies of `(0, 1)` form a zero-sum free sequence.
      have hfree : IsWeightedZeroSumFree ({1} : Finset ℕ)
          (List.replicate (k - 1) ((0 : ZMod 1), (1 : ZMod k))) := by
        intro I hI a ha hsum
        have hcard : I.card < k := by
          have := Finset.card_le_univ I
          simp only [List.length_replicate, Fintype.card_fin] at this
          omega
        rw [Finset.sum_congr rfl fun i hi => by rw [Finset.mem_singleton.mp (ha i hi)]] at hsum
        simp only [List.get_eq_getElem, List.getElem_replicate, one_smul,
          Finset.sum_const] at hsum
        have h2 := congrArg Prod.snd hsum
        simp only [Prod.smul_snd, Prod.snd_zero] at h2
        simp only [nsmul_eq_mul, mul_one] at h2
        rw [ZMod.natCast_eq_zero_iff] at h2
        have := Nat.le_of_dvd (Finset.card_pos.mpr hI) h2
        omega
      have := lt_weightedDavenport hfree
      rw [List.length_replicate] at this
      rw [show 1 + k - 1 = (k - 1) + 1 by omega, Nat.cast_add_one]
      exact Order.add_one_le_of_lt this
    · -- `h ≥ 2`: the coordinate blocks of Lemma 2.
      obtain ⟨t, rfl⟩ := hdvd
      have ht : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
      -- For `h ≥ 2` the weight interval `{1, …, ⌈h / (h - 1)⌉ - 1}` is `{1}`.
      have hceil : h ⌈/⌉ (h - 1) = 2 := by
        rw [Nat.ceilDiv_eq_add_pred_div]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      obtain ⟨s, hlen, hfree⟩ := exists_weightedZeroSumFree_zmod_prod h h t hh2 hh2
        dvd_rfl ht
      rw [hceil, show 2 - 1 = 1 from rfl, ceilDiv_one] at hlen
      rw [hceil, show 2 - 1 = 1 from rfl, Finset.Icc_self] at hfree
      rw [Nat.mul_comm h t]
      rw [show h + t * h - 1 = s.length + 1 by omega, Nat.cast_add_one]
      exact Order.add_one_le_of_lt (lt_weightedDavenport hfree)

end MetaMathlibExt

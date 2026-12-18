/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.GCD.Basic
public import MathlibExt.NumberTheory.CoveringSystem
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Factorization.Defs
public import MathlibExt.NumberTheory.ErdosGrahamCovering
public import MathlibExt.NumberTheory.NotCoveringOfNonintersecting
public import MathlibExt.NumberTheory.ErdosGrahamPrimePowerCovering

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ExactlyOneDivisorDensity

/-!
# A question of Erdős and Graham on covering systems

This module proves the remaining two theorems of
`WantedExt.NumberTheory.ErdosGrahamCoveringWanted`:

* `tendsto_coveredCount_div_of_coprimeDisjoint` (Lemma 2.1): a coprime-disjoint congruence set
  `{a_i (mod d_i)}` covers the integers with density
  `∑_{S ≠ ∅ pairwise coprime} (-1)^(S.card + 1) / ∏_{i ∈ S} d_i`.
* `isNonIntersecting_prime_mul_prime_pow_iff_and_density` (Proposition 4.2): for distinct primes
  `p, q` and `k ≥ 1`, `q * p ^ k` is non-intersecting iff `k = 1` or `2 < p`, and every CD
  congruence set of `q * p ^ k` covers the integers with density
  `1 / q + (p ^ k - 1) / (p ^ k * (p - 1))`.

Source: Sarosh Adenwalla, "A Question of Erdős and Graham on Covering Systems",
*INTEGERS* 26 (2026), Article A52 (<https://math.colgate.edu/~integers/vol26.html>).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosGrahamCoveringWanted

open Filter Finset
open scoped Topology

private lemma incExc_indicator_real {ι : Type*} (F : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (∑ S ∈ F.powerset.filter Finset.Nonempty,
      ((-1 : ℝ) ^ (S.card + 1)) * (if ∀ i ∈ S, P i then (1 : ℝ) else 0)) =
      if ∃ i ∈ F, P i then 1 else 0 := by
  classical
  let G := F.filter P
  have h1 : (∑ S ∈ F.powerset.filter Finset.Nonempty,
      ((-1 : ℝ) ^ (S.card + 1)) * (if ∀ i ∈ S, P i then (1 : ℝ) else 0)) =
      ∑ S ∈ G.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card + 1) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [mem_filter, mem_powerset, Finset.subset_iff, G]
    constructor
    · rintro ⟨⟨hSF, hne⟩, hP⟩
      exact ⟨fun i hi => ⟨hSF hi, hP i hi⟩, hne⟩
    · rintro ⟨hSG, hne⟩
      exact ⟨⟨fun i hi => (hSG hi).1, hne⟩, fun i hi => (hSG hi).2⟩
  rw [h1]
  have hpow : ∑ S ∈ G.powerset, (-1 : ℝ) ^ S.card = if G = ∅ then 1 else 0 := by
    have h : ∑ S ∈ G.powerset, (-1 : ℝ) ^ S.card =
        ∑ m ∈ range (G.card + 1), G.card.choose m • (-1 : ℝ) ^ m :=
      Finset.sum_powerset_apply_card (fun k => (-1 : ℝ) ^ k)
    rw [h]
    have hbin : ∑ m ∈ range (G.card + 1), (G.card.choose m : ℝ) * (-1 : ℝ) ^ m =
        ((-1 : ℝ) + 1) ^ G.card := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp only [nsmul_eq_mul]
    rw [hbin]
    by_cases hG : G = ∅
    · rw [hG]; simp
    · have hpos : 0 < G.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hG)
      simp [hG, zero_pow hpos.ne']
  have hsplit : ∑ S ∈ G.powerset, (-1 : ℝ) ^ S.card =
      1 + ∑ S ∈ G.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ S.card := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset G)]
    simp only [card_empty, pow_zero]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [mem_erase, mem_powerset, mem_filter, Finset.nonempty_iff_ne_empty]
    tauto
  have hneg : ∑ S ∈ G.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (S.card + 1) =
      -(∑ S ∈ G.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ S.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => by rw [pow_succ]; ring
  rw [hneg]
  have hGne : (∃ i ∈ F, P i) ↔ G ≠ ∅ := by
    simp [G, Finset.nonempty_iff_ne_empty.symm, Finset.Nonempty]
  split_ifs with h
  · have hG : G ≠ ∅ := hGne.mp h
    have hpow0 : ∑ S ∈ G.powerset, (-1 : ℝ) ^ S.card = 0 := by simpa [hG] using hpow
    linarith
  · have hG : G = ∅ := by
      by_contra hne
      exact h (hGne.mpr hne)
    have hpow1 : ∑ S ∈ G.powerset, (-1 : ℝ) ^ S.card = 1 := by simp [hG]
    linarith

private lemma tendsto_card_Icc_modEq_div {d : ℕ} (hd : 0 < d) (z : ℤ) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun x : ℕ =>
      (x : ℤ) ≡ z [ZMOD (d : ℤ)]).card : ℝ) / N) atTop (𝓝 (1 / (d : ℝ))) := by
  let P : ℕ → Prop := fun x => (x : ℤ) ≡ z [ZMOD (d : ℤ)]
  have hP (x : ℕ) : P (x % d) ↔ P x := by
    have hm := Int.natCast_modEq_iff.mpr (Nat.mod_modEq x d)
    exact ⟨hm.symm.trans, hm.trans⟩
  have h := ExactlyOneDivisorDensity.tendsto_count_below_pos_div hd hP
  let r := (z % (d : ℤ)).toNat
  have hr : (r : ℤ) ≡ z [ZMOD (d : ℤ)] := by
    dsimp only [r]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hd.ne'))]
    exact Int.mod_modEq _ _
  have hcard : ((Finset.range d).filter P).card = 1 := by
    have hfilter : (Finset.range d).filter P = (Finset.range d).filter (· ≡ r [MOD d]) :=
      Finset.filter_congr fun x _ =>
        ⟨fun hx => Int.natCast_modEq_iff.mp (hx.trans hr.symm),
          fun hx => (Int.natCast_modEq_iff.mpr hx).trans hr⟩
    rw [hfilter, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card d hd]
    simp [Nat.div_self hd]
  rw [hcard, Nat.cast_one] at h
  have hscale : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h₂ := h₁.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [add_zero] at h₂
    apply h₂.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self (by exact_mod_cast hN.ne')]
  have hprod := (h.comp (tendsto_add_atTop_nat 1)).mul hscale
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hset : ((Finset.range (N + 1)).filter fun x => 0 < x ∧ P x) = (Finset.Icc 1 N).filter P := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, h₁, hP⟩; exact ⟨⟨h₁, by omega⟩, hP⟩
    · rintro ⟨⟨h₁, hx⟩, hP⟩; exact ⟨by omega, h₁, hP⟩
  dsimp only [Function.comp_apply]
  rw [hset]
  dsimp only [P]
  field_simp

private lemma exists_crt_finset {ι : Type*} (d : ι → ℕ) (a : ι → ℤ)
    (S : Finset ι) (hd : ∀ i ∈ S, 0 < d i)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j)) :
    ∃ z : ℤ, ∀ x : ℤ,
      (∀ i ∈ S, x ≡ a i [ZMOD (d i : ℤ)]) ↔ x ≡ z [ZMOD ((∏ i ∈ S, d i : ℕ) : ℤ)] := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun x => ?_⟩
    simp [Int.ModEq]
  | @insert i S hi ih =>
    have hdS : ∀ j ∈ S, 0 < d j := fun j hj => hd j (mem_insert_of_mem hj)
    have hcopS : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → Nat.Coprime (d j) (d k) :=
      fun j hj k hk hjk => hcop j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hjk
    obtain ⟨z0, hz0⟩ := ih hdS hcopS
    let M := ∏ j ∈ S, d j
    have hMpos : 0 < M := Finset.prod_pos fun j hj => hdS j hj
    have hdi : 0 < d i := hd i (mem_insert_self i S)
    have hcop_iM : Nat.Coprime (d i) M :=
      Nat.Coprime.prod_right fun j hj =>
        hcop i (mem_insert_self i S) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    let r1 : ℕ := (a i % (d i : ℤ)).toNat
    let r2 : ℕ := (z0 % (M : ℤ)).toNat
    have hr1 : (r1 : ℤ) ≡ a i [ZMOD (d i : ℤ)] := by
      dsimp only [r1]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hdi.ne'))]
      exact Int.mod_modEq _ _
    have hr2 : (r2 : ℤ) ≡ z0 [ZMOD (M : ℤ)] := by
      dsimp only [r2]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hMpos.ne'))]
      exact Int.mod_modEq _ _
    let crt := Nat.chineseRemainder hcop_iM r1 r2
    have hcrt1 : (crt.1 : ℤ) ≡ a i [ZMOD (d i : ℤ)] :=
      (Int.natCast_modEq_iff.mpr crt.2.1).trans hr1
    have hcrt2 : (crt.1 : ℤ) ≡ z0 [ZMOD (M : ℤ)] :=
      (Int.natCast_modEq_iff.mpr crt.2.2).trans hr2
    refine ⟨crt.1, fun x => ?_⟩
    rw [Finset.prod_insert hi, Nat.cast_mul]
    have hcopZ : IsCoprime (d i : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_iM
    constructor
    · intro hall
      have h1 : x ≡ (crt.1 : ℤ) [ZMOD (d i : ℤ)] :=
        (hall i (mem_insert_self i S)).trans hcrt1.symm
      have h2 : x ≡ (crt.1 : ℤ) [ZMOD (M : ℤ)] :=
        ((hz0 x).mp fun j hj => hall j (mem_insert_of_mem hj)).trans hcrt2.symm
      rw [Int.modEq_iff_dvd] at h1 h2 ⊢
      exact hcopZ.mul_dvd h1 h2
    · intro hmul j hj
      have h1 : x ≡ (crt.1 : ℤ) [ZMOD (d i : ℤ)] := hmul.of_dvd (dvd_mul_right _ _)
      have h2 : x ≡ (crt.1 : ℤ) [ZMOD (M : ℤ)] := hmul.of_dvd (dvd_mul_left _ _)
      rcases mem_insert.mp hj with rfl | hjS
      · exact h1.trans hcrt1
      · exact (hz0 x).mpr (h2.trans hcrt2) j hjS

/-- **Lemma 2.1**: a CD congruence set
`{a_i (mod d_i)}` covers the integers with density
`∑_{s ≥ 1} (-1)^(s+1) ∑_{S ∈ I_s} 1 / ∏_{i ∈ S} d_i`,
the inner sum over the `s`-element index sets with
pairwise coprime moduli.

Source: Sarosh Adenwalla, "A Question of Erdős and
Graham on Covering Systems", INTEGERS 26 (2026),
Article A52, Lemma 2.1 (`integers-2026-A52-lem-2-1`). The
sets `I_s` are taken as index sets (as in the
paper's proof), and the density is the paper's
`lim A(N) / N`. -/
public theorem tendsto_coveredCount_div_of_coprimeDisjoint {t : ℕ}
    (d : Fin t → ℕ) (a : Fin t → ℤ) (hd : ∀ i, 0 < d i)
    (hCD : ∀ i j, i ≠ j →
      (∃ x : ℤ, x ≡ a i [ZMOD (d i : ℤ)] ∧ x ≡ a j [ZMOD (d j : ℤ)]) →
        Nat.Coprime (d i) (d j)) :
    Filter.Tendsto
      (fun N : ℕ => ((((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ i, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]).card : ℕ) : ℝ) / N)
      Filter.atTop
      (nhds (∑ S ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun S =>
          S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j)),
        (-1 : ℝ) ^ (S.card + 1) / ∏ i ∈ S, (d i : ℝ))) := by
  classical
  let good : Finset (Finset (Fin t)) :=
    (Finset.univ : Finset (Fin t)).powerset.filter fun S =>
      S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j)
  have hcard_eq : ∀ N : ℕ,
      ((((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ i, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]).card : ℕ) : ℝ) =
      ∑ S ∈ good, (-1 : ℝ) ^ (S.card + 1) *
        ((((Finset.Icc 1 N).filter fun x : ℕ =>
          ∀ i ∈ S, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]).card : ℕ) : ℝ) := by
    intro N
    have hsum_ind : ((((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ i, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]).card : ℕ) : ℝ) =
        ∑ x ∈ Finset.Icc 1 N,
          if ∃ i ∈ (Finset.univ : Finset (Fin t)), (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]
            then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext x
      simp
    rw [hsum_ind]
    have hinc : ∀ x ∈ Finset.Icc 1 N,
        (if ∃ i ∈ (Finset.univ : Finset (Fin t)), (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]
          then (1 : ℝ) else 0) =
        ∑ S ∈ (Finset.univ : Finset (Fin t)).powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (S.card + 1) *
            (if ∀ i ∈ S, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)] then (1 : ℝ) else 0) := fun x _ => by
      convert (incExc_indicator_real (Finset.univ : Finset (Fin t))
        (fun i => (x : ℤ) ≡ a i [ZMOD (d i : ℤ)])).symm
    calc ∑ x ∈ Finset.Icc 1 N,
            (if ∃ i ∈ (Finset.univ : Finset (Fin t)), (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]
              then (1 : ℝ) else 0)
        = ∑ x ∈ Finset.Icc 1 N,
            ∑ S ∈ (Finset.univ : Finset (Fin t)).powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) *
                (if ∀ i ∈ S, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)] then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl hinc
      _ = ∑ S ∈ (Finset.univ : Finset (Fin t)).powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 1) *
              ∑ x ∈ Finset.Icc 1 N,
                (if ∀ i ∈ S, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)] then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ S ∈ good, (-1 : ℝ) ^ (S.card + 1) *
            ∑ x ∈ Finset.Icc 1 N,
              (if ∀ i ∈ S, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)] then (1 : ℝ) else 0) := by
          symm
          refine Finset.sum_subset (fun S hS => ?_) fun S hS hnot => ?_
          · obtain ⟨hSp, hSne, _⟩ := mem_filter.mp hS
            exact mem_filter.mpr ⟨hSp, hSne⟩
          · obtain ⟨hSp, hSne⟩ := mem_filter.mp hS
            have hbad : ¬ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j) :=
              fun hc => hnot (mem_filter.mpr ⟨hSp, hSne, hc⟩)
            push Not at hbad
            obtain ⟨i, hiS, j, hjS, hij, hncop⟩ := hbad
            have hzero : ∑ x ∈ Finset.Icc 1 N,
                (if ∀ k ∈ S, (x : ℤ) ≡ a k [ZMOD (d k : ℤ)] then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              rw [ite_eq_right_iff]
              intro hall
              exact absurd (hCD i j hij ⟨x, hall i hiS, hall j hjS⟩) hncop
            rw [hzero, mul_zero]
      _ = ∑ S ∈ good, (-1 : ℝ) ^ (S.card + 1) *
            ((((Finset.Icc 1 N).filter fun x : ℕ =>
              ∀ i ∈ S, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]).card : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hterm : ∀ S ∈ good,
      Tendsto (fun N : ℕ => (-1 : ℝ) ^ (S.card + 1) *
        (((((Finset.Icc 1 N).filter fun x : ℕ =>
          ∀ i ∈ S, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]).card : ℕ) : ℝ) / N))
        atTop (𝓝 ((-1 : ℝ) ^ (S.card + 1) / ∏ i ∈ S, (d i : ℝ))) := by
    intro S hS
    obtain ⟨_, _, hcop⟩ := mem_filter.mp hS
    obtain ⟨z, hz⟩ := exists_crt_finset d a S (fun i _ => hd i) hcop
    have hprod_pos : 0 < ∏ i ∈ S, d i := Finset.prod_pos fun i _ => hd i
    have hlim := (tendsto_card_Icc_modEq_div hprod_pos z).const_mul ((-1 : ℝ) ^ (S.card + 1))
    have hlim' : Tendsto (fun N : ℕ => (-1 : ℝ) ^ (S.card + 1) *
        ((((Finset.Icc 1 N).filter fun x : ℕ =>
          (x : ℤ) ≡ z [ZMOD ((∏ i ∈ S, d i : ℕ) : ℤ)]).card : ℝ) / N))
        atTop (𝓝 ((-1 : ℝ) ^ (S.card + 1) / ∏ i ∈ S, (d i : ℝ))) := by
      simpa only [mul_one_div, Nat.cast_prod] using hlim
    refine hlim'.congr fun N => ?_
    congr 4
    ext x
    simp only [mem_filter]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hz x).mpr h⟩, fun ⟨hx, h⟩ => ⟨hx, (hz x).mp h⟩⟩
  have hsum_lim := tendsto_finsetSum good hterm
  refine hsum_lim.congr fun N => ?_
  rw [hcard_eq N, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => (mul_div_assoc _ _ _).symm

private lemma sum_inv_prime_pow_real (p k : ℕ) (hp : p.Prime) :
    ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (p : ℝ) ^ j =
      ((p : ℝ) ^ k - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)) := by
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp₁ : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  have hinv : (p : ℝ)⁻¹ ≠ 1 := by
    intro h
    exact hp₁ (by simpa only [inv_inv, inv_one] using congrArg Inv.inv h)
  have hIco : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by ext j; simp
  rw [hIco]
  simp only [one_div, ← inv_pow]
  rw [geom_sum_Ico' hinv (by omega : 1 ≤ k + 1), pow_one, pow_succ, inv_pow]
  have hden : 1 - (p : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hinv.symm
  field_simp

private lemma divisors_prime_mul_prime_pow (p q k : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ∀ d, d ∈ (q * p ^ k).divisors ∧ 1 < d ↔
      d = q ∨ (∃ j ∈ Finset.Icc 1 k, d = p ^ j) ∨ (∃ j ∈ Finset.Icc 1 k, d = q * p ^ j) := by
  intro d
  have hcop : Nat.Coprime q (p ^ k) := (hq.coprime_iff_not_dvd.mpr fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).pow_right k
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hd1⟩
    obtain ⟨a, b, ha, hb, hd_eq⟩ := Nat.dvd_mul.mp hdvd
    subst hd_eq
    have ha_cases : a = 1 ∨ a = q := hq.eq_one_or_self_of_dvd a ha
    obtain ⟨j, hj, hb_eq⟩ := (Nat.dvd_prime_pow hp).mp hb
    subst hb_eq
    rcases ha_cases with rfl | haq
    · rw [one_mul] at hd1 ⊢
      have hj1 : 1 ≤ j := by
        by_contra h0
        have : j = 0 := by omega
        subst this; simp at hd1
      exact Or.inr (Or.inl ⟨j, mem_Icc.mpr ⟨hj1, hj⟩, rfl⟩)
    · rw [haq]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · exact Or.inr (Or.inr ⟨j, mem_Icc.mpr ⟨by omega, hj⟩, rfl⟩)
  · rintro (hd | ⟨j, hj, hd⟩ | ⟨j, hj, hd⟩)
    · rw [hd]
      exact ⟨⟨dvd_mul_right q (p ^ k), mul_ne_zero hq.ne_zero (pow_ne_zero k hp.ne_zero)⟩,
        hq.one_lt⟩
    · rw [hd]
      have ⟨hj1, hjk⟩ := mem_Icc.mp hj
      exact ⟨⟨dvd_mul_of_dvd_right (pow_dvd_pow p hjk) q,
        mul_ne_zero hq.ne_zero (pow_ne_zero k hp.ne_zero)⟩, one_lt_pow₀ hp.one_lt (by omega)⟩
    · rw [hd]
      have ⟨hj1, hjk⟩ := mem_Icc.mp hj
      refine ⟨⟨mul_dvd_mul_left q (pow_dvd_pow p hjk),
        mul_ne_zero hq.ne_zero (pow_ne_zero k hp.ne_zero)⟩, ?_⟩
      have h1 : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
      have h2 : 1 < q := hq.one_lt
      nlinarith

/-- **Proposition 4.2**: for distinct primes `p, q` and
`k ≥ 1`, `q p ^ k` is non-intersecting if and only if
`k = 1` or `p > 2`, and every CD congruence set of
`q p ^ k` covers the integers with density
`1 / q + (p ^ k - 1) / (p ^ k (p - 1))`.

Source: Sarosh Adenwalla, "A Question of Erdős and
Graham on Covering Systems", INTEGERS 26 (2026),
Article A52, Proposition 4.2 (`integers-2026-A52-prop-4-2`). -/
public theorem isNonIntersecting_prime_mul_prime_pow_iff_and_density (p q k : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hk : 1 ≤ k) :
    (IsNonIntersecting (q * p ^ k) ↔ k = 1 ∨ 2 < p) ∧
      ∀ a : ℕ → ℤ, IsCDCongruenceSetOf (q * p ^ k) a →
      Filter.Tendsto
        (fun N : ℕ => ((((Finset.Icc 1 N).filter fun x : ℕ =>
          ∃ d ∈ (q * p ^ k).divisors, 1 < d ∧ (x : ℤ) ≡ a d [ZMOD (d : ℤ)]).card : ℕ) : ℝ) / N)
        Filter.atTop
        (nhds (1 / (q : ℝ) + ((p : ℝ) ^ k - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)))) := by
  classical
  have hdiv_char := divisors_prime_mul_prime_pow p q k hp hq hpq
  have hcop_qp : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hne0 : q * p ^ k ≠ 0 := mul_ne_zero hq.ne_zero (pow_ne_zero k hp.ne_zero)
  constructor
  · constructor
    · -- Forward direction: if `k ≥ 2` and `p = 2`, then `q * 2^k` is not non-intersecting
      intro ⟨a, ha⟩
      by_contra hnot
      push Not at hnot
      have hk2 : 2 ≤ k := by omega
      have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      have h2_mem : 2 ∈ (q * 2 ^ k).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) q, hne0⟩
      have h4_mem : 4 ∈ (q * 2 ^ k).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right
          (show 4 ∣ 2 ^ k from (show 4 = 2 ^ 2 by rfl) ▸ pow_dvd_pow 2 hk2) q, hne0⟩
      have h2q_mem : 2 * q ∈ (q * 2 ^ k).divisors :=
        Nat.mem_divisors.mpr ⟨by
          rw [mul_comm 2 q]; exact mul_dvd_mul_left q (dvd_pow_self 2 (by omega)), hne0⟩
      have hgcd_2_4 : Nat.gcd 2 4 = 2 := by decide
      have hgcd_2_2q : Nat.gcd 2 (2 * q) = 2 := Nat.gcd_eq_left (dvd_mul_right 2 q)
      have hgcd_4_2q : Nat.gcd 4 (2 * q) = 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, Nat.gcd_mul_left,
          (hcop_qp.symm : Nat.Coprime 2 q).gcd_eq_one, mul_one]
      have hnot_2_4 : ¬ a 2 ≡ a 4 [ZMOD (2 : ℤ)] := by
        have h := isCDCongruenceSetOf_iff_not_modEq_gcd.mp ha h2_mem h4_mem (by omega) (by omega)
          (by omega) (by decide)
        rwa [hgcd_2_4] at h
      have hnot_2_2q : ¬ a 2 ≡ a (2 * q) [ZMOD (2 : ℤ)] := by
        have hq2 : 2 < q := by have := hq.two_le; omega
        have hncop : ¬ Nat.Coprime 2 (2 * q) := by
          rw [Nat.coprime_iff_gcd_eq_one, hgcd_2_2q]; omega
        have h := isCDCongruenceSetOf_iff_not_modEq_gcd.mp ha h2_mem h2q_mem (by omega) (by omega)
          (by omega) hncop
        rwa [hgcd_2_2q] at h
      have hnot_4_2q : ¬ a 4 ≡ a (2 * q) [ZMOD (2 : ℤ)] := by
        have hq2 : 2 < q := by have := hq.two_le; omega
        have hncop : ¬ Nat.Coprime 4 (2 * q) := by
          rw [Nat.coprime_iff_gcd_eq_one, hgcd_4_2q]; omega
        have h := isCDCongruenceSetOf_iff_not_modEq_gcd.mp ha h4_mem h2q_mem (by omega) (by omega)
          (by omega) hncop
        rwa [hgcd_4_2q] at h
      have hmod2 : ∀ x : ℤ, x % 2 = 0 ∨ x % 2 = 1 := fun x => by omega
      have h4_eq_2q : a 4 ≡ a (2 * q) [ZMOD (2 : ℤ)] := by
        change a 4 % 2 = a (2 * q) % 2
        change a 2 % 2 ≠ a 4 % 2 at hnot_2_4
        change a 2 % 2 ≠ a (2 * q) % 2 at hnot_2_2q
        omega
      exact hnot_4_2q h4_eq_2q
    · -- Backward direction: construct explicit CD congruence sets for `k = 1` and `2 < p`
      rintro (rfl | hp2)
      · -- Case `k = 1`: `a q = 0`, `a p = 0`, `a (q * p) = 1`
        let a : ℕ → ℤ := fun d => if d = q * p then 1 else 0
        refine ⟨a, fun d hd d' hd' hd1 hd1' hne ⟨x, hx, hx'⟩ => ?_⟩
        have h1 := (divisors_prime_mul_prime_pow p q 1 hp hq hpq d).mp ⟨hd, hd1⟩
        have h2 := (divisors_prime_mul_prime_pow p q 1 hp hq hpq d').mp ⟨hd', hd1'⟩
        have hsimp : ∀ y, (y = q ∨ (∃ j ∈ Finset.Icc 1 1, y = p ^ j) ∨
            (∃ j ∈ Finset.Icc 1 1, y = q * p ^ j)) ↔ y = q ∨ y = p ∨ y = q * p := fun y => by
          simp
        rw [hsimp] at h1 h2
        have hq_ne_qp : q ≠ q * p := by have := hp.one_lt; have := hq.pos; nlinarith
        have hp_ne_qp : p ≠ q * p := by have := hq.one_lt; have := hp.pos; nlinarith
        have hdisj_q : ¬ (x ≡ 0 [ZMOD (q : ℤ)] ∧ x ≡ 1 [ZMOD ((q * p : ℕ) : ℤ)]) := by
          rintro ⟨h0, h1'⟩
          have h := h0.symm.trans (h1'.of_dvd (by push_cast; exact dvd_mul_right (q : ℤ) (p : ℤ)))
          have hdvd : (q : ℤ) ∣ 1 := by
            have := Int.modEq_iff_dvd.mp h; simpa using this
          exact hq.not_dvd_one (by exact_mod_cast hdvd)
        have hdisj_p : ¬ (x ≡ 0 [ZMOD (p : ℤ)] ∧ x ≡ 1 [ZMOD ((q * p : ℕ) : ℤ)]) := by
          rintro ⟨h0, h1'⟩
          have h := h0.symm.trans (h1'.of_dvd (by push_cast; exact dvd_mul_left (p : ℤ) (q : ℤ)))
          have hdvd : (p : ℤ) ∣ 1 := by
            have := Int.modEq_iff_dvd.mp h; simpa using this
          exact hp.not_dvd_one (by exact_mod_cast hdvd)
        have haq : a q = 0 := by simp [a, hq_ne_qp]
        have hap : a p = 0 := by simp [a, hp_ne_qp]
        have haqp : a (q * p) = 1 := by simp [a]
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hcop_qp
        · exact absurd ⟨haq ▸ hx, haqp ▸ hx'⟩ hdisj_q
        · exact hcop_qp.symm
        · exact absurd rfl hne
        · exact absurd ⟨hap ▸ hx, haqp ▸ hx'⟩ hdisj_p
        · exact absurd ⟨haq ▸ hx', haqp ▸ hx⟩ hdisj_q
        · exact absurd ⟨hap ▸ hx', haqp ▸ hx⟩ hdisj_p
        · exact absurd rfl hne
      · -- Case `2 < p`: `a q = 0`, `a (p^j) = p^(j-1)`,
        -- `a (q * p^j) ≡ 1 [q]` and `≡ 2 * p^(j-1) [p^j]`
        let c : ℕ → ℤ := fun j =>
          ((Nat.chineseRemainder (hcop_qp.pow_right j) 1 (2 * p ^ (j - 1))).1 : ℤ)
        have hc_q : ∀ j, c j ≡ 1 [ZMOD (q : ℤ)] := fun j =>
          Int.natCast_modEq_iff.mpr (Nat.chineseRemainder (hcop_qp.pow_right j) 1
            (2 * p ^ (j - 1))).2.1
        have hc_p : ∀ j, c j ≡ 2 * (p : ℤ) ^ (j - 1) [ZMOD (p : ℤ) ^ j] := fun j => by
          have h := Int.natCast_modEq_iff.mpr (Nat.chineseRemainder (hcop_qp.pow_right j) 1
            (2 * p ^ (j - 1))).2.2
          simpa [c, Nat.cast_pow, Nat.cast_mul] using h
        let a : ℕ → ℤ := fun d =>
          if d = q then 0
          else if q ∣ d then c (d.factorization p)
          else (p : ℤ) ^ (d.factorization p - 1)
        have ha_q : a q = 0 := by simp [a]
        have ha_pj : ∀ j, 1 ≤ j → a (p ^ j) = (p : ℤ) ^ (j - 1) := fun j hj => by
          have hne_q : p ^ j ≠ q := fun h => by
            have hdvd : p ∣ q := h ▸ dvd_pow_self p (by omega)
            exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)
          have hndvd : ¬ q ∣ p ^ j := fun h =>
            hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm
          simp only [a, hne_q, hndvd, ↓reduceIte, hp.factorization_pow, Finsupp.single_eq_same]
        have ha_qpj : ∀ j, 1 ≤ j → a (q * p ^ j) = c j := fun j hj => by
          have hne_q : q * p ^ j ≠ q := by
            have h1 : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
            have h2 := hq.pos; nlinarith
          have hdvd : q ∣ q * p ^ j := dvd_mul_right q _
          have hfact : (q * p ^ j).factorization p = j := by
            rw [Nat.factorization_mul hq.ne_zero (pow_ne_zero j hp.ne_zero), Finsupp.add_apply,
              hq.factorization, Finsupp.single_eq_of_ne hpq, zero_add,
              hp.factorization_pow, Finsupp.single_eq_same]
          simp only [a, hne_q, hdvd, ↓reduceIte, hfact]
        have hnot_p_dvd_pow : ∀ i : ℕ, 1 ≤ i → ¬ (p : ℤ) ^ i ∣ (p : ℤ) ^ (i - 1) := fun i hi h => by
          have hnat : p ^ i ∣ p ^ (i - 1) := by exact_mod_cast h
          have hle := Nat.le_of_dvd (pow_pos hp.pos _) hnat
          exact (pow_lt_pow_right₀ hp.one_lt (by omega : i - 1 < i)).not_ge hle
        have hnot_p_dvd_two_pow : ∀ i : ℕ, 1 ≤ i →
            ¬ (p : ℤ) ^ i ∣ 2 * (p : ℤ) ^ (i - 1) := fun i hi h => by
          have hnat : p ^ i ∣ 2 * p ^ (i - 1) := by exact_mod_cast h
          have hpow : p ^ i = p * p ^ (i - 1) := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
          rw [hpow] at hnat
          have hp_dvd_2 : p ∣ 2 := (mul_dvd_mul_iff_right (pow_ne_zero (i - 1) hp.ne_zero)).mp hnat
          exact (Nat.le_of_dvd (by omega) hp_dvd_2).not_gt hp2
        refine ⟨a, fun d hd d' hd' hd1 hd1' hne ⟨x, hx, hx'⟩ => ?_⟩
        have h1 := (hdiv_char d).mp ⟨hd, hd1⟩
        have h2 := (hdiv_char d').mp ⟨hd', hd1'⟩
        have hq_disj : ∀ j, 1 ≤ j →
            ¬ ((x : ℤ) ≡ 0 [ZMOD (q : ℤ)] ∧ x ≡ c j [ZMOD ((q * p ^ j : ℕ) : ℤ)]) := by
          intro j _ ⟨h0, hcj⟩
          have hmod := h0.symm.trans ((hcj.of_dvd (by push_cast; exact dvd_mul_right _ _)).trans
            (hc_q j))
          have hdvd : (q : ℤ) ∣ 1 := by
            have := Int.modEq_iff_dvd.mp hmod; simpa using this
          exact hq.not_dvd_one (by exact_mod_cast hdvd)
        have hp_pj_disj : ∀ i j, 1 ≤ i → 1 ≤ j → i < j →
            ¬ (x ≡ (p : ℤ) ^ (i - 1) [ZMOD ((p ^ i : ℕ) : ℤ)] ∧
               x ≡ (p : ℤ) ^ (j - 1) [ZMOD ((p ^ j : ℕ) : ℤ)]) := by
          intro i j hi hj hij ⟨hi_m, hj_m⟩
          rw [Nat.cast_pow] at hi_m hj_m
          have h0 : (p : ℤ) ^ (j - 1) ≡ 0 [ZMOD (p : ℤ) ^ i] :=
            Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
          have h := hi_m.symm.trans ((hj_m.of_dvd (pow_dvd_pow _ hij.le)).trans h0)
          exact hnot_p_dvd_pow i hi (Int.modEq_zero_iff_dvd.mp h)
        have hp_qpj_disj : ∀ i j, 1 ≤ i → 1 ≤ j →
            ¬ (x ≡ (p : ℤ) ^ (i - 1) [ZMOD ((p ^ i : ℕ) : ℤ)] ∧
               x ≡ c j [ZMOD ((q * p ^ j : ℕ) : ℤ)]) := by
          intro i j hi hj ⟨hi_m, hj_m⟩
          rw [Nat.cast_pow] at hi_m
          have hj_p : x ≡ 2 * (p : ℤ) ^ (j - 1) [ZMOD (p : ℤ) ^ j] :=
            (hj_m.of_dvd (by push_cast; exact dvd_mul_left _ _)).trans (hc_p j)
          rcases lt_trichotomy i j with hij | rfl | hji
          · have h0 : 2 * (p : ℤ) ^ (j - 1) ≡ 0 [ZMOD (p : ℤ) ^ i] :=
              Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) 2)
            have h := hi_m.symm.trans ((hj_p.of_dvd (pow_dvd_pow _ hij.le)).trans h0)
            exact hnot_p_dvd_pow i hi (Int.modEq_zero_iff_dvd.mp h)
          · have h := hi_m.symm.trans hj_p
            have hdvd : (p : ℤ) ^ i ∣ (p : ℤ) ^ (i - 1) := by
              have := Int.modEq_iff_dvd.mp h
              simpa [two_mul] using this
            exact hnot_p_dvd_pow i hi hdvd
          · have h0 : (p : ℤ) ^ (i - 1) ≡ 0 [ZMOD (p : ℤ) ^ j] :=
              Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
            have h := hj_p.symm.trans ((hi_m.of_dvd (pow_dvd_pow _ hji.le)).trans h0)
            exact hnot_p_dvd_two_pow j hj (Int.modEq_zero_iff_dvd.mp h)
        have hqp_qp_disj : ∀ i j, 1 ≤ i → 1 ≤ j → i < j →
            ¬ (x ≡ c i [ZMOD ((q * p ^ i : ℕ) : ℤ)] ∧
               x ≡ c j [ZMOD ((q * p ^ j : ℕ) : ℤ)]) := by
          intro i j hi hj hij ⟨hi_m, hj_m⟩
          have hi_p : x ≡ 2 * (p : ℤ) ^ (i - 1) [ZMOD (p : ℤ) ^ i] :=
            (hi_m.of_dvd (by push_cast; exact dvd_mul_left _ _)).trans (hc_p i)
          have hj_p : x ≡ 2 * (p : ℤ) ^ (j - 1) [ZMOD (p : ℤ) ^ j] :=
            (hj_m.of_dvd (by push_cast; exact dvd_mul_left _ _)).trans (hc_p j)
          have h0 : 2 * (p : ℤ) ^ (j - 1) ≡ 0 [ZMOD (p : ℤ) ^ i] :=
            Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) 2)
          have h := hi_p.symm.trans ((hj_p.of_dvd (pow_dvd_pow _ hij.le)).trans h0)
          exact hnot_p_dvd_two_pow i hi (Int.modEq_zero_iff_dvd.mp h)
        rcases h1 with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
          rcases h2 with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact absurd rfl hne
        · exact hcop_qp.pow_right j
        · exact absurd ⟨ha_q ▸ hx, ha_qpj j (mem_Icc.mp hj).1 ▸ hx'⟩
            (hq_disj j (mem_Icc.mp hj).1)
        · exact (hcop_qp.pow_right i).symm
        · exfalso
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact hp_pj_disj i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hij
              ⟨ha_pj i (mem_Icc.mp hi).1 ▸ hx, ha_pj j (mem_Icc.mp hj).1 ▸ hx'⟩
          · exact hne rfl
          · exact hp_pj_disj j i (mem_Icc.mp hj).1 (mem_Icc.mp hi).1 hji
              ⟨ha_pj j (mem_Icc.mp hj).1 ▸ hx', ha_pj i (mem_Icc.mp hi).1 ▸ hx⟩
        · exact absurd ⟨ha_pj i (mem_Icc.mp hi).1 ▸ hx, ha_qpj j (mem_Icc.mp hj).1 ▸ hx'⟩
            (hp_qpj_disj i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1)
        · exact absurd ⟨ha_q ▸ hx', ha_qpj i (mem_Icc.mp hi).1 ▸ hx⟩
            (hq_disj i (mem_Icc.mp hi).1)
        · exact absurd ⟨ha_pj j (mem_Icc.mp hj).1 ▸ hx', ha_qpj i (mem_Icc.mp hi).1 ▸ hx⟩
            (hp_qpj_disj j i (mem_Icc.mp hj).1 (mem_Icc.mp hi).1)
        · exfalso
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact hqp_qp_disj i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hij
              ⟨ha_qpj i (mem_Icc.mp hi).1 ▸ hx, ha_qpj j (mem_Icc.mp hj).1 ▸ hx'⟩
          · exact hne rfl
          · exact hqp_qp_disj j i (mem_Icc.mp hj).1 (mem_Icc.mp hi).1 hji
              ⟨ha_qpj j (mem_Icc.mp hj).1 ▸ hx', ha_qpj i (mem_Icc.mp hi).1 ▸ hx⟩
  · -- Density for any CD congruence set of `q * p ^ k`
    intro a ha
    let D : Finset ℕ := (q * p ^ k).divisors.filter (1 < ·)
    let t := Fintype.card D
    let e : Fin t ≃ D := (Fintype.equivFin D).symm
    let dFun : Fin t → ℕ := fun i => (e i).1
    let aFun : Fin t → ℤ := fun i => a (dFun i)
    have hdPos : ∀ i : Fin t, 0 < dFun i := fun i =>
      lt_trans Nat.zero_lt_one (mem_filter.mp (e i).2).2
    have hCD : ∀ i j : Fin t, i ≠ j →
        (∃ x : ℤ, x ≡ aFun i [ZMOD (dFun i : ℤ)] ∧ x ≡ aFun j [ZMOD (dFun j : ℤ)]) →
          Nat.Coprime (dFun i) (dFun j) := by
      intro i j hij hex
      have hi := mem_filter.mp (e i).2
      have hj := mem_filter.mp (e j).2
      exact ha (dFun i) hi.1 (dFun j) hj.1 hi.2 hj.2
        (fun h => hij (e.injective (Subtype.ext h))) hex
    have hlim := tendsto_coveredCount_div_of_coprimeDisjoint dFun aFun hdPos hCD
    have hfun_eq : (fun N : ℕ => ((((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ d ∈ (q * p ^ k).divisors, 1 < d ∧ (x : ℤ) ≡ a d [ZMOD (d : ℤ)]).card : ℕ) : ℝ) / N) =
        (fun N : ℕ => ((((Finset.Icc 1 N).filter fun x : ℕ =>
          ∃ i : Fin t, (x : ℤ) ≡ aFun i [ZMOD (dFun i : ℤ)]).card : ℕ) : ℝ) / N) := by
      funext N
      congr 3
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx, d, hd, hd1, hmod⟩
        exact ⟨hx, e.symm ⟨d, mem_filter.mpr ⟨hd, hd1⟩⟩, by simpa [dFun, aFun] using hmod⟩
      · rintro ⟨hx, i, hmod⟩
        have hi := mem_filter.mp (e i).2
        exact ⟨hx, dFun i, hi.1, hi.2, hmod⟩
    rw [hfun_eq]
    convert hlim using 2
    -- Evaluate the inclusion-exclusion sum over nonempty pairwise-coprime subsets of `Fin t`
    let goodIdx : Finset (Finset (Fin t)) :=
      (Finset.univ : Finset (Fin t)).powerset.filter fun S =>
        S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (dFun i) (dFun j)
    let goodD : Finset (Finset ℕ) :=
      D.powerset.filter fun T =>
        T.Nonempty ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Nat.Coprime x y
    have hsum_img : (∑ S ∈ goodIdx, (-1 : ℝ) ^ (S.card + 1) / ∏ i ∈ S, (dFun i : ℝ)) =
        ∑ T ∈ goodD, (-1 : ℝ) ^ (T.card + 1) / ∏ x ∈ T, (x : ℝ) := by
      have hdFun_inj : Function.Injective dFun := fun i j h => e.injective (Subtype.ext h)
      refine Finset.sum_bij (fun S _ => S.image dFun) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨_, hSne, hScop⟩ := mem_filter.mp hS
        refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, hSne.image dFun, ?_⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (e i).2
        · intro x hx y hy hxy
          obtain ⟨i, hiS, rfl⟩ := mem_image.mp hx
          obtain ⟨j, hjS, rfl⟩ := mem_image.mp hy
          exact hScop i hiS j hjS (fun h => hxy (congrArg dFun h))
      · intro S1 _ S2 _ h
        ext i
        have := Finset.ext_iff.mp h (dFun i)
        simpa only [mem_image, hdFun_inj.eq_iff, exists_eq_right] using this
      · intro T hT
        obtain ⟨hTD, hTne, hTcop⟩ := mem_filter.mp hT
        let S : Finset (Fin t) := Finset.univ.filter fun i => dFun i ∈ T
        have hSimg : S.image dFun = T := by
          ext x
          simp only [S, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            exact ⟨e.symm ⟨x, mem_powerset.mp hTD hx⟩, by simpa [dFun] using hx, by simp [dFun]⟩
        refine ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩, hSimg⟩
        · obtain ⟨x, hx⟩ := hTne
          exact ⟨e.symm ⟨x, mem_powerset.mp hTD hx⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa [dFun] using hx⟩⟩
        · intro i hi j hj hij
          exact hTcop (dFun i) (mem_filter.mp hi).2 (dFun j) (mem_filter.mp hj).2
            (fun h => hij (hdFun_inj h))
      · intro S _
        rw [Finset.card_image_of_injective S hdFun_inj,
          Finset.prod_image (fun i _ j _ h => hdFun_inj h)]
    rw [hsum_img]
    -- Classify `goodD`: singletons `{d}` (`d ∈ D`) and pairs `{q, p^j}` (`1 ≤ j ≤ k`)
    let singletons : Finset (Finset ℕ) := D.image fun d => {d}
    let pairs : Finset (Finset ℕ) := (Finset.Icc 1 k).image fun j => {q, p ^ j}
    have hq_mem_D : q ∈ D := mem_filter.mpr ((hdiv_char q).mpr (Or.inl rfl))
    have hpj_mem_D : ∀ j ∈ Finset.Icc 1 k, p ^ j ∈ D := fun j hj =>
      mem_filter.mpr ((hdiv_char (p ^ j)).mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
    have hqpj_mem_D : ∀ j ∈ Finset.Icc 1 k, q * p ^ j ∈ D := fun j hj =>
      mem_filter.mpr ((hdiv_char (q * p ^ j)).mpr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))
    have hq_ne_pj : ∀ j ∈ Finset.Icc 1 k, q ≠ p ^ j := fun j hj h =>
      hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow (show q ∣ p ^ j from h ▸ dvd_refl q))).symm
    have hgoodD_eq : goodD = singletons ∪ pairs := by
      ext T
      simp only [goodD, singletons, pairs, mem_filter, mem_powerset, mem_union, mem_image]
      constructor
      · rintro ⟨hTD, hTne, hTcop⟩
        by_cases hcard1 : T.card = 1
        · obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hcard1
          exact Or.inl ⟨d, hTD (mem_singleton_self d), rfl⟩
        · right
          have hcard2 : 2 ≤ T.card := by
            have := hTne.card_pos; omega
          have hex_ne : ∀ z : ℕ, ∃ y ∈ T, y ≠ z := fun z => by
            obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
            by_cases h : u = z
            · exact ⟨v, hv, fun h' => huv (h.trans h'.symm)⟩
            · exact ⟨u, hu, h⟩
          have hnot_qpj : ∀ j ∈ Finset.Icc 1 k, q * p ^ j ∉ T := by
            intro j hj hmem
            obtain ⟨y, hyT, hyne⟩ := hex_ne (q * p ^ j)
            have hcop_y := hTcop (q * p ^ j) hmem y hyT hyne.symm
            rcases (hdiv_char y).mp (mem_filter.mp (hTD hyT)) with hyq | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
            · rw [hyq] at hcop_y
              exact hq.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp hcop_y ▸
                Nat.dvd_gcd (dvd_mul_right q _) (dvd_refl q))
            · have hi1 := (mem_Icc.mp hi).1
              have hj1 := (mem_Icc.mp hj).1
              exact hp.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp hcop_y ▸
                Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q)
                  (dvd_pow_self p (by omega)))
            · exact hq.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp hcop_y ▸
                Nat.dvd_gcd (dvd_mul_right q _) (dvd_mul_right q _))
          -- Every element of `T` is `q` or `p ^ j`; at most one `p ^ j` can appear!
          have hp_unique : ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
              p ^ i ∈ T → p ^ j ∈ T → i = j := by
            intro i hi j hj hiT hjT
            by_contra hij
            have hne_p : p ^ i ≠ p ^ j := fun h => hij (Nat.pow_right_injective hp.two_le h)
            have hcop_p := hTcop (p ^ i) hiT (p ^ j) hjT hne_p
            have hi1 := (mem_Icc.mp hi).1
            have hj1 := (mem_Icc.mp hj).1
            exact hp.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp hcop_p ▸
              Nat.dvd_gcd (dvd_pow_self p (by omega)) (dvd_pow_self p (by omega)))
          obtain ⟨x, hxT⟩ := hTne
          obtain ⟨y, hyT, hyx⟩ := hex_ne x
          have hmem_pair : ∃ j ∈ Finset.Icc 1 k, q ∈ T ∧ p ^ j ∈ T := by
            rcases (hdiv_char x).mp (mem_filter.mp (hTD hxT)) with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
            · rcases (hdiv_char y).mp (mem_filter.mp (hTD hyT)) with
                rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
              · exact absurd rfl hyx
              · exact ⟨j, hj, hxT, hyT⟩
              · exact absurd hyT (hnot_qpj j hj)
            · rcases (hdiv_char y).mp (mem_filter.mp (hTD hyT)) with
                rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
              · exact ⟨i, hi, hyT, hxT⟩
              · exact absurd (congrArg (p ^ ·) (hp_unique i hi j hj hxT hyT)) hyx.symm
              · exact absurd hyT (hnot_qpj j hj)
            · exact absurd hxT (hnot_qpj i hi)
          obtain ⟨j, hj, hqT, hpjT⟩ := hmem_pair
          refine ⟨j, hj, ?_⟩
          ext z
          simp only [mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact hqT
            · exact hpjT
          · intro hzT
            rcases (hdiv_char z).mp (mem_filter.mp (hTD hzT)) with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (congrArg (p ^ ·) (hp_unique i hi j hj hzT hpjT))
            · exact absurd hzT (hnot_qpj i hi)
      · rintro (⟨d, hdD, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨Finset.singleton_subset_iff.mpr hdD, Finset.singleton_nonempty d,
            fun x hx y hy hxy =>
              absurd ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm) hxy⟩
        · refine ⟨Finset.insert_subset_iff.mpr ⟨hq_mem_D, Finset.singleton_subset_iff.mpr
              (hpj_mem_D j hj)⟩, Finset.insert_nonempty _ _, fun x hx y hy hxy => ?_⟩
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hcop_qp.pow_right j
          · exact (hcop_qp.pow_right j).symm
          · exact absurd rfl hxy
    have hdisj_sp : Disjoint singletons pairs := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      obtain ⟨d, _, rfl⟩ := mem_image.mp h1
      obtain ⟨j, hj, hEq⟩ := mem_image.mp h2
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_pair (hq_ne_pj j hj), Finset.card_singleton] at hcard
      omega
    rw [hgoodD_eq, Finset.sum_union hdisj_sp]
    have hsum_sing : ∑ T ∈ singletons, (-1 : ℝ) ^ (T.card + 1) / ∏ x ∈ T, (x : ℝ) =
        ∑ d ∈ D, (1 : ℝ) / (d : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun d _ => by simp
    have hsum_pairs : ∑ T ∈ pairs, (-1 : ℝ) ^ (T.card + 1) / ∏ x ∈ T, (x : ℝ) =
        -(∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / ((q : ℝ) * (p : ℝ) ^ j)) := by
      have hpairs_inj : Set.InjOn (fun j : ℕ => ({q, p ^ j} : Finset ℕ)) (Finset.Icc 1 k) := by
        intro i hi j hj hEq
        dsimp only at hEq
        have hmem : p ^ i ∈ ({q, p ^ j} : Finset ℕ) := by
          rw [← hEq]; simp
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact absurd h.symm (hq_ne_pj i hi)
        · exact Nat.pow_right_injective hp.two_le h
      rw [Finset.sum_image hpairs_inj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.card_pair (hq_ne_pj j hj), Finset.prod_pair (hq_ne_pj j hj)]
      norm_num
      ring
    -- Split `D` into `{q}`, `{p^j}`, and `{q * p^j}`
    let D1 : Finset ℕ := (Finset.Icc 1 k).image (p ^ ·)
    let D2 : Finset ℕ := (Finset.Icc 1 k).image (fun j => q * p ^ j)
    have hD_eq : D = insert q (D1 ∪ D2) := by
      ext d
      simp only [D, D1, D2, mem_filter, mem_insert, mem_union, mem_image]
      rw [hdiv_char d]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
      · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
    have hq_not_D12 : q ∉ D1 ∪ D2 := by
      simp only [D1, D2, mem_union, mem_image, not_or, not_exists, not_and]
      refine ⟨fun j hj h => hq_ne_pj j hj h.symm, fun j hj h => ?_⟩
      have h1 : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by have := (mem_Icc.mp hj).1; omega)
      have h2 := hq.pos
      nlinarith
    have hdisj_D12 : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
      obtain ⟨j, _, hEq⟩ := mem_image.mp h2
      have hdvd : q ∣ p ^ i := hEq ▸ dvd_mul_right q (p ^ j)
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)).symm
    have hsum_D : ∑ d ∈ D, (1 : ℝ) / (d : ℝ) =
        1 / (q : ℝ) + (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (p : ℝ) ^ j) +
          (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / ((q : ℝ) * (p : ℝ) ^ j)) := by
      rw [hD_eq, Finset.sum_insert hq_not_D12, Finset.sum_union hdisj_D12]
      have h1 : ∑ d ∈ D1, (1 : ℝ) / (d : ℝ) = ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (p : ℝ) ^ j := by
        rw [Finset.sum_image (fun i _ j _ h => Nat.pow_right_injective hp.two_le h)]
        refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
      have h2 : ∑ d ∈ D2, (1 : ℝ) / (d : ℝ) =
          ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / ((q : ℝ) * (p : ℝ) ^ j) := by
        rw [Finset.sum_image (fun i _ j _ h =>
          Nat.pow_right_injective hp.two_le (mul_left_cancel₀ hq.ne_zero h))]
        refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
      rw [h1, h2, add_assoc]
    rw [hsum_sing, hsum_pairs, hsum_D, sum_inv_prime_pow_real p k hp]
    ring

end MathlibExt.NumberTheory.ErdosGrahamCoveringWanted

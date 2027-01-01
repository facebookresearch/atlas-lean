/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PanGenomeCurves
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Observed prevalence after pooling two site-visits

Pooling two indexed rows of recorded labels by union keeps every other row and drops one
index. The incidence frequency of a label loses exactly one when both pooled rows record it,
the union of all rows is unchanged, and the resulting observed prevalence need not equal the
original one.

* `WantedExt.Biology.ObservedPrevalencePoolingWanted.pooledRows`
* `WantedExt.Biology.ObservedPrevalencePoolingWanted.observedPrevalence`
* `WantedExt.Biology.ObservedPrevalencePoolingWanted.observedPrevalence_pooling`

No separate `2 ≤ N` premise is needed since two distinct indices `a, b : Fin N` already force
`2 ≤ N`.

Sources: Colwell et al. (2012), “Sample-based incidence data” and the incidence
reference sample,
https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf;
Oscar Levin, *Discrete Mathematics: An Open Introduction*, “Additive and
Multiplicative Principles”, “Principle of Inclusion/Exclusion”,
https://discrete.openmathbooks.org/dmoi2/sec_counting-addmult.html. Colwell et al. supply
the incidence frequency and Levin the two-set identity; the sources do not prove the
pooling identity, the unchanged union or the example over `Bool`.
-/

@[expose] public section

namespace WantedExt.Biology.ObservedPrevalencePoolingWanted

open Domains.Biology.Omics.PanGenomeCurves

/-- Pool indexed rows `a` and `b` by retaining their union at `a`, removing index `b`,
and retaining every other row. -/
def pooledRows {N : ℕ} {F : Type*} [DecidableEq F] (S : Fin N → Finset F)
    (a b : Fin N) (i : {i : Fin N // i ≠ b}) : Finset F :=
  if i.val = a then S a ∪ S b else S i.val

/-- The fraction of indexed rows recording a label, using the incidence frequency
of the pan-genome model. -/
noncomputable def observedPrevalence {I F : Type*} [Fintype I] [DecidableEq F]
    (S : I → Finset F) (f : F) : ℝ :=
  (sizeCurves.frequency (fun i f => f ∈ S i) f : ℝ) / Fintype.card I

/-- Removing one index leaves `N - 1` rows. -/
private theorem card_pooledIndex {N : ℕ} (b : Fin N) :
    Fintype.card {i : Fin N // i ≠ b} = N - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne' _ b,
    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]

/-- The pooled incidence frequency is the original one minus the indicator of both pooled
rows recording the label. -/
private theorem frequency_pooledRows {N : ℕ} {F : Type*} [DecidableEq F]
    (S : Fin N → Finset F) (a b : Fin N) (hab : a ≠ b) (f : F) :
    sizeCurves.frequency (fun i f => f ∈ pooledRows S a b i) f =
      sizeCurves.frequency (fun i f => f ∈ S i) f -
        (if f ∈ S a ∩ S b then 1 else 0) := by
  have hbridge : sizeCurves.frequency (fun i f => f ∈ pooledRows S a b i) f =
      (Finset.univ.filter
        (fun j : Fin N => j ≠ b ∧ f ∈ (if j = a then S a ∪ S b else S j))).card := by
    have e : {i : {j : Fin N // j ≠ b} // f ∈ pooledRows S a b i} ≃
        {j : Fin N // j ≠ b ∧ f ∈ (if j = a then S a ∪ S b else S j)} :=
      { toFun := fun i => ⟨i.val.val, i.val.property, i.property⟩
        invFun := fun j => ⟨⟨j.val, j.property.1⟩, j.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := Fintype.card_congr e
    simpa only [Fintype.card_subtype, sizeCurves.frequency] using h
  rw [hbridge]
  simp only [sizeCurves.frequency]
  by_cases ha : f ∈ S a <;> by_cases hb : f ∈ S b
  · have hinter : f ∈ S a ∩ S b := Finset.mem_inter.mpr ⟨ha, hb⟩
    rw [ite_eq_left hinter]
    have hmem : b ∈ Finset.univ.filter (fun j : Fin N => f ∈ S j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
    have hset : Finset.univ.filter
          (fun j : Fin N => j ≠ b ∧ f ∈ (if j = a then S a ∪ S b else S j)) =
          (Finset.univ.filter (fun j : Fin N => f ∈ S j)).erase b := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hjb : j = b <;> by_cases hja : j = a <;> subst_vars <;>
        simp_all [Finset.mem_union]
    rw [hset, Finset.card_erase_of_mem hmem]
  · have hinter : f ∉ S a ∩ S b := fun h => hb (Finset.mem_inter.mp h).2
    rw [ite_eq_right hinter, Nat.sub_zero]
    have hset : Finset.univ.filter
          (fun j : Fin N => j ≠ b ∧ f ∈ (if j = a then S a ∪ S b else S j)) =
          Finset.univ.filter (fun j : Fin N => f ∈ S j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjb : j = b <;> by_cases hja : j = a <;> subst_vars <;>
        simp_all [Finset.mem_union]
    rw [hset]
  · have hinter : f ∉ S a ∩ S b := fun h => ha (Finset.mem_inter.mp h).1
    rw [ite_eq_right hinter, Nat.sub_zero]
    have hmem : b ∈ Finset.univ.filter (fun j : Fin N => f ∈ S j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
    have hnotmem : a ∉ (Finset.univ.filter (fun j : Fin N => f ∈ S j)).erase b :=
      fun h => ha (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
    have hset : Finset.univ.filter
          (fun j : Fin N => j ≠ b ∧ f ∈ (if j = a then S a ∪ S b else S j)) =
          insert a ((Finset.univ.filter (fun j : Fin N => f ∈ S j)).erase b) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_insert]
      by_cases hjb : j = b <;> by_cases hja : j = a <;> subst_vars <;>
        simp_all [Finset.mem_union]
    rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hmem]
    have hpos : 0 < (Finset.univ.filter (fun j : Fin N => f ∈ S j)).card :=
      Finset.card_pos.mpr ⟨b, hmem⟩
    omega
  · have hinter : f ∉ S a ∩ S b := fun h => ha (Finset.mem_inter.mp h).1
    rw [ite_eq_right hinter, Nat.sub_zero]
    have hset : Finset.univ.filter
          (fun j : Fin N => j ≠ b ∧ f ∈ (if j = a then S a ∪ S b else S j)) =
          Finset.univ.filter (fun j : Fin N => f ∈ S j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjb : j = b <;> by_cases hja : j = a <;> subst_vars <;>
        simp_all [Finset.mem_union]
    rw [hset]

/-- Pooling by union does not change the union of all rows. -/
private theorem biUnion_pooledRows {N : ℕ} {F : Type*} [DecidableEq F]
    (S : Fin N → Finset F) (a b : Fin N) (hab : a ≠ b) :
    Finset.univ.biUnion (pooledRows S a b) = Finset.univ.biUnion S := by
  ext f
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hia : i.val = a
    · simp only [pooledRows, hia, ite_true, Finset.mem_union] at hi
      rcases hi with h | h
      · exact ⟨a, h⟩
      · exact ⟨b, h⟩
    · simp only [pooledRows, ite_eq_right hia] at hi
      exact ⟨i.val, hi⟩
  · rintro ⟨j, hj⟩
    by_cases hjb : j = b
    · subst hjb
      refine ⟨⟨a, hab⟩, ?_⟩
      simpa only [pooledRows, ite_true, Finset.mem_union] using Or.inr hj
    · refine ⟨⟨j, hjb⟩, ?_⟩
      by_cases hja : j = a
      · subst hja
        simpa only [pooledRows, ite_true, Finset.mem_union] using Or.inl hj
      · simpa only [pooledRows, ite_eq_right hja] using hj

/-- Two rows over `Bool` whose observed prevalence changes under pooling. -/
private theorem exists_ne_prevalence :
    ∃ T : Fin 2 → Finset Bool,
      observedPrevalence (pooledRows T 0 1) true ≠ observedPrevalence T true := by
  let T : Fin 2 → Finset Bool := fun i => if i = 0 then {true} else ∅
  refine ⟨T, ?_⟩
  have hfreqT : sizeCurves.frequency (fun i f => f ∈ T i) true = 1 := by decide
  have hinter : true ∉ T 0 ∩ T 1 := by decide
  have hfreqP := frequency_pooledRows T 0 1 (by decide) true
  rw [hfreqT, ite_eq_right hinter, Nat.sub_zero] at hfreqP
  have hcard : Fintype.card {i : Fin 2 // i ≠ 1} = 2 - 1 := card_pooledIndex 1
  unfold observedPrevalence
  rw [hfreqP, hfreqT, hcard, Fintype.card_fin]
  norm_num

/-- **Observed prevalence after pooling two site-visits.** Let `S` be `N ≥ 2` indexed
rows of finite recorded-label sets from an arbitrary common catalog, and let `a ≠ b`.
Replace these two rows by their union, retaining all other rows. There are `N - 1`
resulting rows. For every label `f`, its incidence frequency loses exactly one when
both pooled rows record it, and its resulting observed prevalence is
`(d_f - 𝟙{f ∈ S_a ∩ S_b}) / (N - 1)`, where `d_f` is its original incidence frequency.
The union of all recorded labels is unchanged. Observed prevalence need not be
preserved, as witnessed by two rows over `Bool`. Pooling changes the observational
unit; it does not correct for missing detections.

Sources: Colwell et al. (2012), “Sample-based incidence data” and the incidence
reference sample,
https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf;
Oscar Levin, *Discrete Mathematics: An Open Introduction*, “Additive and
Multiplicative Principles”, “Principle of Inclusion/Exclusion”,
https://discrete.openmathbooks.org/dmoi2/sec_counting-addmult.html. Colwell et al. supply
the incidence frequency and Levin the two-set identity; the sources do not prove the
pooling identity, the unchanged union or the example over `Bool`. -/
public theorem observedPrevalence_pooling {N : ℕ} {F : Type*} [DecidableEq F]
    (S : Fin N → Finset F) (a b : Fin N) (hab : a ≠ b) :
    Fintype.card {i : Fin N // i ≠ b} = N - 1 ∧
    (∀ f : F,
      sizeCurves.frequency (fun i f => f ∈ pooledRows S a b i) f =
        sizeCurves.frequency (fun i f => f ∈ S i) f -
          (if f ∈ S a ∩ S b then 1 else 0) ∧
      observedPrevalence (pooledRows S a b) f =
        ((sizeCurves.frequency (fun i f => f ∈ S i) f -
          (if f ∈ S a ∩ S b then 1 else 0) : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) ∧
    Finset.univ.biUnion (pooledRows S a b) = Finset.univ.biUnion S ∧
    (∃ T : Fin 2 → Finset Bool,
      observedPrevalence (pooledRows T 0 1) true ≠ observedPrevalence T true) := by
  refine ⟨card_pooledIndex b, ?_, biUnion_pooledRows S a b hab, exists_ne_prevalence⟩
  intro f
  refine ⟨frequency_pooledRows S a b hab f, ?_⟩
  unfold observedPrevalence
  rw [frequency_pooledRows S a b hab f, card_pooledIndex b]

end WantedExt.Biology.ObservedPrevalencePoolingWanted

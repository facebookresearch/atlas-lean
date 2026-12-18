/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.UniquenessGeneralQ
public import PhyslibExt.StatisticalMechanics.RandomCluster.FKG
public import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris

/-!
# FKG inequality for the free infinite-volume FK measure

For `q ≥ 1` increasing events are positively correlated under the free infinite-volume
random-cluster measure on `ℤ^d`.

## i. Overview

For an increasing event depending on the edges of a box `Λ_N`, the finite-volume FKG inequality
holds under the free measure on every larger box `Λ_m`. The free infinite-volume measure is the weak
limit of these measures, and box events have converging probabilities, so the inequality passes to
the limit. Continuity along decreasing intersections then extends it to countable decreasing
intersections of such events. All results are proved unconditionally (only `0 < p < 1` and `1 ≤ q`).

## ii. Key results

- `fkgq_freeInfiniteVolume_fkg` : FKG for increasing events of the box `Λ_N`.
- `fkgq_freeInfiniteVolume_fkg_of_dependsOn` : FKG for increasing events depending only on the edges
  of a box.
- `fkgq_freeInfiniteVolume_fkg_iInter_of_dependsOn` : FKG for decreasing intersections of such
  events.

## iii. Table of contents

- A. Finite-volume FKG for box events
- B. Passage to the infinite-volume limit
- C. Decreasing intersections

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Chapter 4.
-/

@[expose] public section

open MeasureTheory Filter Topology SimpleGraph
open StatMech.Lattice StatMech.IsingFK

namespace StatMech.FK

variable {d : Nat}

/-! ## A. Finite-volume FKG for box events -/

lemma fkgq_freeFiniteMeasure_fkg
    (N m : Nat) (hNm : N <= m) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsIncreasing S₁) (hS₂ : IsIncreasing S₂) :
    (freeFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (boxRestrict d N ⁻¹' S₁) *
        (freeFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (boxRestrict d N ⁻¹' S₂) <=
      (freeFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  let T₁ := boxRestrictLE d hNm ⁻¹' S₁
  let T₂ := boxRestrictLE d hNm ⁻¹' S₂
  have hT₁inc : IsIncreasing T₁ := IsUpperSet.preimage hS₁ (boxRestrictLE_monotone d hNm)
  have hT₂inc : IsIncreasing T₂ := IsUpperSet.preimage hS₂ (boxRestrictLE_monotone d hNm)
  have hlift (S : Set (ConfigSpace (Sym2 (boxVerts d N)))) :
      boxRestrict d N ⁻¹' S = boxRestrict d m ⁻¹' (boxRestrictLE d hNm ⁻¹' S) := by
    ext omega
    simp only [Set.mem_preimage, boxRestrictLE_boxRestrict]
  rw [hlift S₁, hlift S₂, <- Set.preimage_inter,
    freeFiniteMeasure_real_boxRestrictEvent m hp hp1
      (zero_lt_one.trans_le hq) T₁ (measurableSet_boxRestrict_preimage m T₁),
    freeFiniteMeasure_real_boxRestrictEvent m hp hp1
      (zero_lt_one.trans_le hq) T₂ (measurableSet_boxRestrict_preimage m T₂),
    freeFiniteMeasure_real_boxRestrictEvent m hp hp1
      (zero_lt_one.trans_le hq) (T₁ ∩ T₂) (measurableSet_boxRestrict_preimage m (T₁ ∩ T₂))]
  have hfkg := fkProb_positively_associated_events (boxGraph d m) hp hp1 hq
    hT₁inc hT₂inc
  calc
    (∑ omega, T₁.indicator (fun _ => (1 : Real)) omega *
          fkProb (boxGraph d m) p q omega) *
        (∑ omega, T₂.indicator (fun _ => (1 : Real)) omega *
          fkProb (boxGraph d m) p q omega) =
      (∑ omega, fkProb (boxGraph d m) p q omega *
          T₁.indicator (fun _ => (1 : Real)) omega) *
        (∑ omega, fkProb (boxGraph d m) p q omega *
          T₂.indicator (fun _ => (1 : Real)) omega) := by
            rw [Finset.sum_congr rfl
                (fun omega _ => mul_comm (T₁.indicator _ omega) _),
              Finset.sum_congr rfl
                (fun omega _ => mul_comm (T₂.indicator _ omega) _)]
    _ <= ∑ omega, fkProb (boxGraph d m) p q omega *
        (T₁ ∩ T₂).indicator (fun _ => (1 : Real)) omega := hfkg
    _ = ∑ omega, (T₁ ∩ T₂).indicator (fun _ => (1 : Real)) omega *
        fkProb (boxGraph d m) p q omega :=
      Finset.sum_congr rfl (fun omega _ => mul_comm _ _)

/-! ## B. Passage to the infinite-volume limit -/

/-- FKG inequality for the free infinite-volume measure on `ℤ^d`, `q ≥ 1`, for increasing
events of the box `Λ_N`. -/
lemma fkgq_freeInfiniteVolume_fkg
    (N : Nat) {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsIncreasing S₁) (hS₂ : IsIncreasing S₂) :
    (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (boxRestrict d N ⁻¹' S₁) *
        (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (boxRestrict d N ⁻¹' S₂) <=
      (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  have hlim₁ := fkgq_free_infinite_measure N hp hp1 hq hS₁
  have hlim₂ := fkgq_free_infinite_measure N hp hp1 hq hS₂
  have hlimcap := fkgq_free_infinite_measure N hp hp1 hq (hS₁.inter hS₂)
  have hlimcap' : Tendsto
      (fun m => (freeFiniteMeasure d m hp hp1
        (zero_lt_one.trans_le hq) : Measure _).real
          (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂)) atTop
      (nhds ((freeInfiniteVolume d hp hp1
        (zero_lt_one.trans_le hq) : Measure _).real
          (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂))) := by
    simpa only [Set.preimage_inter] using hlimcap
  apply le_of_tendsto_of_tendsto (hlim₁.mul hlim₂) hlimcap'
  filter_upwards [eventually_ge_atTop N] with m hm
  exact fkgq_freeFiniteMeasure_fkg N m hm hp hp1 hq hS₁ hS₂

/-- An event that depends only on the edges of the box `Λ_N` is the pull-back, under restriction
to `Λ_N`, of its pull-back under the extension `extendEdge d N` of box configurations. -/
private lemma eq_boxRestrict_preimage_extendEdge_of_dependsOn
    (N : Nat) {A : Set (ConfigSpace (Sym2 (Site d)))}
    (hAdep : StatMech.DependsOn A (Set.range (edgeIncl d N))) :
    A = boxRestrict d N ⁻¹' (extendEdge d N ⁻¹' A) := by
  have hrestrict_extend (omega : ConfigSpace (Sym2 (Site d))) :
      ∀ e ∈ Set.range (edgeIncl d N),
        omega e = extendEdge d N (boxRestrict d N omega) e := by
    rintro _ ⟨eb, rfl⟩
    rw [extendEdge_eq_of_range]
    rfl
  ext omega
  apply hAdep omega (extendEdge d N (boxRestrict d N omega))
  intro e he
  exact (hrestrict_extend omega e he).symm

/-- FKG inequality for the free infinite-volume measure, `q ≥ 1`, for increasing events that
depend only on the edges of a box. -/
theorem fkgq_freeInfiniteVolume_fkg_of_dependsOn
    (N : Nat) {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    {A B : Set (ConfigSpace (Sym2 (Site d)))}
    (hAdep : StatMech.DependsOn A (Set.range (edgeIncl d N)))
    (hBdep : StatMech.DependsOn B (Set.range (edgeIncl d N)))
    (hA : IsIncreasing A) (hB : IsIncreasing B) :
    (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real A *
        (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real B <=
      (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (A ∩ B) := by
  rw [eq_boxRestrict_preimage_extendEdge_of_dependsOn N hAdep,
    eq_boxRestrict_preimage_extendEdge_of_dependsOn N hBdep]
  exact fkgq_freeInfiniteVolume_fkg N hp hp1 hq
    (isIncreasing_preimage_extendEdge d N hA) (isIncreasing_preimage_extendEdge d N hB)

/-! ## C. Decreasing intersections -/

lemma fkgq_freeInfiniteVolume_fkg_iInter
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (N : Nat -> Nat)
    (S₁ S₂ : (n : Nat) -> Set (ConfigSpace (Sym2 (boxVerts d (N n)))))
    (hS₁ : forall n, IsIncreasing (S₁ n))
    (hS₂ : forall n, IsIncreasing (S₂ n))
    (hanti₁ : Antitone (fun n => boxRestrict d (N n) ⁻¹' S₁ n))
    (hanti₂ : Antitone (fun n => boxRestrict d (N n) ⁻¹' S₂ n)) :
    let mu := (freeInfiniteVolume d hp hp1
      (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d))))
    mu.real (⋂ n, boxRestrict d (N n) ⁻¹' S₁ n) *
        mu.real (⋂ n, boxRestrict d (N n) ⁻¹' S₂ n) <=
      mu.real ((⋂ n, boxRestrict d (N n) ⁻¹' S₁ n) ∩
        (⋂ n, boxRestrict d (N n) ⁻¹' S₂ n)) := by
  let mu := (freeInfiniteVolume d hp hp1
    (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d))))
  apply StatMech.ih_harris_iInter_of_antitone mu
    (fun n => boxRestrict d (N n) ⁻¹' S₁ n)
    (fun n => boxRestrict d (N n) ⁻¹' S₂ n) hanti₁ hanti₂
  · intro n
    exact measurableSet_boxRestrict_preimage (N n) (S₁ n)
  · intro n
    exact measurableSet_boxRestrict_preimage (N n) (S₂ n)
  · intro n
    exact fkgq_freeInfiniteVolume_fkg (N n) hp hp1 hq (hS₁ n) (hS₂ n)

/-- FKG inequality for decreasing intersections of increasing box-local events under the free
infinite-volume measure. -/
lemma fkgq_freeInfiniteVolume_fkg_iInter_of_dependsOn
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (N : Nat -> Nat)
    (A B : Nat -> Set (ConfigSpace (Sym2 (Site d))))
    (hAdep : forall n,
      StatMech.DependsOn (A n) (Set.range (edgeIncl d (N n))))
    (hBdep : forall n,
      StatMech.DependsOn (B n) (Set.range (edgeIncl d (N n))))
    (hA : forall n, IsIncreasing (A n))
    (hB : forall n, IsIncreasing (B n))
    (hAmeas : forall n, MeasurableSet (A n))
    (hBmeas : forall n, MeasurableSet (B n))
    (hantiA : Antitone A) (hantiB : Antitone B) :
    let mu := (freeInfiniteVolume d hp hp1
      (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d))))
    mu.real (⋂ n, A n) * mu.real (⋂ n, B n) <=
      mu.real ((⋂ n, A n) ∩ (⋂ n, B n)) := by
  let mu := (freeInfiniteVolume d hp hp1
    (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d))))
  apply StatMech.ih_harris_iInter_of_antitone mu A B hantiA hantiB
    hAmeas hBmeas
  intro n
  exact fkgq_freeInfiniteVolume_fkg_of_dependsOn (N n) hp hp1 hq
    (hAdep n) (hBdep n) (hA n) (hB n)

end StatMech.FK

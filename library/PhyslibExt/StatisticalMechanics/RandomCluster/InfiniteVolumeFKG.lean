/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.FreeWeakLimit
public import PhyslibExt.StatisticalMechanics.RandomCluster.MonotoneWeakLimit
/-!
# FKG inequality and ordering for infinite-volume FK measures at `q = 2`

The chosen free and wired infinite-volume measures at `q = 2` satisfy the FKG inequality and
`φ⁰ ≤ φ¹` on increasing cylinder events.

## i. Overview

A cylinder event of the box `Λ_N` is a preimage `boxRestrict d N ⁻¹' S`. For `m ≥ N` it is
also a cylinder event of `Λ_m`, so the finite-volume FKG inequality applies to the box measures
`φ⁰_m` and `φ¹_m`. At `q = 2` the probabilities of increasing cylinder events converge along
the whole sequence `m → ∞` to their values under `freeInfiniteVolume` and
`wiredInfiniteVolume` (`fk_free_infinite_measure`, `fk_wired_infinite_measure`), so the FKG
inequality and the domination `φ⁰_m ≼ φ¹_m` pass to the limit. The restriction to `q = 2`
comes from those convergence lemmas; the finite-volume inputs hold for all `q ≥ 1`.

## ii. Key results

- `ivp_iv_fkg` : FKG for the free infinite-volume measure on increasing cylinder events.
- `wiredFkProb_positively_associated_events` : FKG for the wired measure on a finite graph.
- `ivp_iv_fkg_wired` : FKG for the wired infinite-volume measure on increasing cylinder events.
- `ivp_iv_monotone` : `φ⁰(A) ≤ φ¹(A)` for increasing cylinder events `A`.

## iii. Table of contents

- A. The FKG inequality for the free measures
- B. The FKG inequality for the wired measures
- C. Ordering of the infinite-volume measures

## iv. References

- C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially
  ordered sets*, Comm. Math. Phys. 22 (1971).
- G. R. Grimmett, *The Random-Cluster Model*, Springer, 2006.
-/

@[expose] public section

open MeasureTheory Filter Topology SimpleGraph
open scoped BigOperators
open StatMech.Lattice StatMech.IsingFK

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace StatMech

namespace FK

variable {d : ℕ}

/-!
## A. The FKG inequality for the free measures
-/

/-- Lifting the FKG inequality to a smaller box: let `N ≤ m`, let `μ` be a measure on
configurations of `ℤ^d` and `w` a real weight on configurations of `Λ_m` such that
`μ.real (boxRestrict d m ⁻¹' T) = ∑ ω, 1_T(ω) * w(ω)` for every set `T` of configurations of
`Λ_m`, and suppose `(∑ ω, w(ω) * 1_A(ω)) * (∑ ω, w(ω) * 1_B(ω)) ≤ ∑ ω, w(ω) * 1_{A ∩ B}(ω)` for
all increasing `A`, `B`. Then for increasing `S₁`, `S₂` on `Λ_N`, the cylinder events
`Eᵢ = boxRestrict d N ⁻¹' Sᵢ` satisfy `μ.real E₁ * μ.real E₂ ≤ μ.real (E₁ ∩ E₂)`. -/
private lemma fkg_cylinder_lift {N m : ℕ} (hNm : N ≤ m)
    (μ : Measure (ConfigSpace (Sym2 (Site d))))
    (w : ConfigSpace (Sym2 (boxVerts d m)) → ℝ)
    (hμ : ∀ T, μ.real (boxRestrict d m ⁻¹' T) = ∑ ω, T.indicator (fun _ => (1 : ℝ)) ω * w ω)
    (hw : ∀ {A B : Set (ConfigSpace (Sym2 (boxVerts d m)))}, IsIncreasing A → IsIncreasing B →
      (∑ ω, w ω * A.indicator (fun _ => (1 : ℝ)) ω)
          * (∑ ω, w ω * B.indicator (fun _ => (1 : ℝ)) ω)
        ≤ ∑ ω, w ω * (A ∩ B).indicator (fun _ => (1 : ℝ)) ω)
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsIncreasing S₁) (hS₂ : IsIncreasing S₂) :
    μ.real (boxRestrict d N ⁻¹' S₁) * μ.real (boxRestrict d N ⁻¹' S₂)
      ≤ μ.real (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  have hinc : ∀ {S : Set (ConfigSpace (Sym2 (boxVerts d N)))}, IsIncreasing S →
      IsIncreasing (boxRestrictLE d hNm ⁻¹' S) :=
    fun hS a b hab ha => hS (boxRestrictLE_monotone d hNm hab) ha
  have heq : ∀ S : Set (ConfigSpace (Sym2 (boxVerts d N))),
      boxRestrict d N ⁻¹' S = boxRestrict d m ⁻¹' (boxRestrictLE d hNm ⁻¹' S) := by
    intro S; ext ω; simp only [Set.mem_preimage, boxRestrictLE_boxRestrict]
  rw [heq S₁, heq S₂, ← Set.preimage_inter, hμ, hμ, hμ]
  simp_rw [mul_comm (Set.indicator _ _ _) (w _)]
  exact hw (hinc hS₁) (hinc hS₂)

/-- FKG inequality for the free box measure `φ⁰_m` (`q = 2`) on two increasing cylinder events of a
smaller box `Λ_N`, `N ≤ m`. -/
lemma freeFiniteMeasure_fkg (N m : ℕ) (hNm : N ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsIncreasing S₁) (hS₂ : IsIncreasing S₂) :
    (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S₁)
      * (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S₂)
      ≤ (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
            (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  exact fkg_cylinder_lift hNm (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2))
    (fkProb (boxGraph d m) p 2)
    (fun T => freeFiniteMeasure_real_boxRestrictEvent m hp hp1 (by norm_num) T
      (measurableSet_boxRestrict_preimage m T))
    (fkProb_positively_associated_events (boxGraph d m) hp hp1 (by norm_num : (1 : ℝ) ≤ 2))
    hS₁ hS₂

/-- The FKG inequality passes to limits: let `μ m` (`m : ℕ`) and `ν` be measures on
configurations of `ℤ^d`, and write `Eᵢ = boxRestrict d N ⁻¹' Sᵢ`. Suppose that for every
`m ≥ N` and all increasing `S₁`, `S₂` on `Λ_N`,
`(μ m).real E₁ * (μ m).real E₂ ≤ (μ m).real (E₁ ∩ E₂)`, and that
`(μ m).real (boxRestrict d N ⁻¹' S)` tends to `ν.real (boxRestrict d N ⁻¹' S)` as `m → ∞` for
every increasing `S` on `Λ_N`. Then `ν.real E₁ * ν.real E₂ ≤ ν.real (E₁ ∩ E₂)` for all
increasing `S₁`, `S₂` on `Λ_N`. -/
private lemma fkg_of_tendsto (N : ℕ) (μ : ℕ → Measure (ConfigSpace (Sym2 (Site d))))
    (ν : Measure (ConfigSpace (Sym2 (Site d))))
    (hconv : ∀ {S : Set (ConfigSpace (Sym2 (boxVerts d N)))}, IsIncreasing S →
      Tendsto (fun m => (μ m).real (boxRestrict d N ⁻¹' S)) atTop
        (𝓝 (ν.real (boxRestrict d N ⁻¹' S))))
    (hfin : ∀ m ≥ N, ∀ {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))},
      IsIncreasing S₁ → IsIncreasing S₂ →
        (μ m).real (boxRestrict d N ⁻¹' S₁) * (μ m).real (boxRestrict d N ⁻¹' S₂)
          ≤ (μ m).real (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂))
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsIncreasing S₁) (hS₂ : IsIncreasing S₂) :
    ν.real (boxRestrict d N ⁻¹' S₁) * ν.real (boxRestrict d N ⁻¹' S₂)
      ≤ ν.real (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  rw [← Set.preimage_inter]
  refine le_of_tendsto_of_tendsto ((hconv hS₁).mul (hconv hS₂)) (hconv (hS₁.inter hS₂)) ?_
  filter_upwards [eventually_ge_atTop N] with m hNm
  rw [Set.preimage_inter]
  exact hfin m hNm hS₁ hS₂

/-- FKG inequality for the free infinite-volume measure at `q = 2` on increasing cylinder events of
a box. -/
lemma ivp_iv_fkg (N : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsIncreasing S₁) (hS₂ : IsIncreasing S₂) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S₁)
      * (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S₂)
      ≤ (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
            (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  exact fkg_of_tendsto N (fun m => freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2))
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)) (fk_free_infinite_measure N hp hp1)
    (fun m hNm => freeFiniteMeasure_fkg N m hNm hp hp1) hS₁ hS₂

/-!
## B. The FKG inequality for the wired measures
-/

section Wired
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (bdry : V → Prop) [DecidablePred bdry]

omit [DecidablePred bdry] in
/-- The wired random-cluster measure satisfies the FKG lattice condition when `q ≥ 1`. -/
lemma wiredFkProb_FKGLatticeCondition {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    FKGLatticeCondition (fun ω => wiredFkProb G bdry p q ω) := by
  classical
  intro a b
  simp only [← bcProb_clique_eq_wiredFkProb]
  have hcross := bcProb_cross G (StatMech.Lattice.boundaryCliqueGraph bdry)
    (StatMech.Lattice.boundaryCliqueGraph bdry) le_rfl hp hp1 hq a b
  calc bcProb G (StatMech.Lattice.boundaryCliqueGraph bdry) p q a
        * bcProb G (StatMech.Lattice.boundaryCliqueGraph bdry) p q b
      ≤ bcProb G (StatMech.Lattice.boundaryCliqueGraph bdry) p q (a ⊓ b)
          * bcProb G (StatMech.Lattice.boundaryCliqueGraph bdry) p q (a ⊔ b) := hcross
    _ = bcProb G (StatMech.Lattice.boundaryCliqueGraph bdry) p q (a ⊔ b)
          * bcProb G (StatMech.Lattice.boundaryCliqueGraph bdry) p q (a ⊓ b) := mul_comm _ _

omit [DecidablePred bdry] in
/-- FKG inequality for the wired random-cluster measure on a finite graph: increasing events are
positively correlated when `q ≥ 1`. -/
lemma wiredFkProb_positively_associated_events {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {A B : Set (ConfigSpace (Sym2 V))} (hA : IsIncreasing A) (hB : IsIncreasing B) :
    (∑ ω, wiredFkProb G bdry p q ω * A.indicator (fun _ => (1 : ℝ)) ω)
        * (∑ ω, wiredFkProb G bdry p q ω * B.indicator (fun _ => (1 : ℝ)) ω)
      ≤ ∑ ω, wiredFkProb G bdry p q ω * (A ∩ B).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  exact fkg_inequality_events
    (fun ω => wiredFkProb_nonneg G bdry hp hp1 hq0 ω)
    (wiredFkProb_sum_eq_one G bdry hp hp1 hq0)
    (wiredFkProb_FKGLatticeCondition G bdry hp hp1 hq) hA hB

end Wired

/-- FKG inequality for the wired box measure `φ¹_m` (`q = 2`) on two increasing cylinder events of a
smaller box `Λ_N`, `N ≤ m`. -/
lemma wiredFiniteMeasure_fkg (N m : ℕ) (hNm : N ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsIncreasing S₁) (hS₂ : IsIncreasing S₂) :
    (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S₁)
      * (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S₂)
      ≤ (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
            (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  exact fkg_cylinder_lift hNm (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2))
    (wiredFkProb (boxGraph d m) (boxBoundary d m) p 2)
    (fun T => wiredFiniteMeasure_real_boxRestrictEvent m hp hp1 T
      (measurableSet_boxRestrict_preimage m T))
    (wiredFkProb_positively_associated_events (boxGraph d m) (boxBoundary d m) hp hp1
      (by norm_num : (1 : ℝ) ≤ 2))
    hS₁ hS₂

/-- FKG inequality for the wired infinite-volume measure at `q = 2` on increasing cylinder events of
a box. -/
lemma ivp_iv_fkg_wired (N : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsIncreasing S₁) (hS₂ : IsIncreasing S₂) :
    (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S₁)
      * (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S₂)
      ≤ (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
            (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  exact fkg_of_tendsto N (fun m => wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2))
    (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)) (fk_wired_infinite_measure N hp hp1)
    (fun m hNm => wiredFiniteMeasure_fkg N m hNm hp hp1) hS₁ hS₂

/-!
## C. Ordering of the infinite-volume measures
-/

/-- At `q = 2` the free infinite-volume measure gives every increasing cylinder event at most the
probability the wired one gives it. -/
lemma ivp_iv_monotone (N : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsIncreasing S) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S)
      ≤ (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S) := by
  have hAinc : IsIncreasing (boxRestrict d N ⁻¹' S) :=
    isIncreasing_boxRestrict_preimage N hS
  have hAmeas : MeasurableSet (boxRestrict d N ⁻¹' S) :=
    measurableSet_boxRestrict_preimage N S
  have hfree := fk_free_infinite_measure N hp hp1 hS
  have hwired := fk_wired_infinite_measure N hp hp1 hS
  have heventually :
      ∀ᶠ m in atTop,
        (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S)
          ≤ (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S) := by
    filter_upwards with m
    have hdom := (freeFiniteMeasure_dominated d m hp hp1 (by norm_num : (1 : ℝ) ≤ 2)).real
      (boxRestrict d N ⁻¹' S) hAmeas hAinc
    exact hdom
  exact le_of_tendsto_of_tendsto hfree hwired heventually

end FK

end StatMech

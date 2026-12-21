/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.BoxSurfaceVolume
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.Clusters
public import MathlibExt.Probability.Percolation.InfiniteClusterCount
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneUniqueness
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneMerge
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifurcationCount
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmEndsDistinct
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestLeafInjectionBound
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GlobalCutSeparation
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SingleCutSeparation
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.PrivateArmTwoTrif
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestPeel
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.HallArmEnds
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmEndDisjoint
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DivergentArmOrder
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClawDivergentArmOrder
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.PairwiseCutSeparation
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DirectionalDivergence
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedTreeArmSelection
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedColoredForest
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedSpanningForest

/-!
# Three-arm covers and rooted private arms

Three separated arms covering all branches of each trifurcation, together with rooted private arms,
give a rooted spanning forest and the trifurcation count.

## i. Overview

`fcc_ThreeArmCover ω n` gives each trifurcation three arms, pairwise disconnected after its removal,
that meet every branch. `fcc_RootedSingleCutSeparation` and `fcc_RootedPrivateArm` choose infinite
arm sites with an injective rank such that higher trifurcations do not reach lower arms. Together
with a three-arm cover these are equivalent to the rooted spanning forest
`stt_RootedSpanningForest`, which gives `Tcount ≤ |∂B_n|`.

No certificate of this kind can hold for every configuration: each one yields the
trifurcation-to-boundary injection `tfc_DistinctArmEnds`, and `tfc_not_forall_distinctArmEnds` shows
that this injection fails for some configuration in every dimension `d ≥ 1` (in `tfc_lineConfig`
every site is a trifurcation in the sense of `IsTrifurcation`). The certificate is useful
configuration by configuration; the deterministic counting bound is the reusable content.

## ii. Key results

- `fcc_threeArmCover_of_rootedSpanningForest` : a rooted spanning forest gives a three-arm cover
- `fcc_rootedSpanningForest_iff` : the characterisation of rooted spanning forests
- `fcc_Tcount_le_boundary_of_armsPrivate` : the counting bound
- `fcc_rootedSingleCutSeparation_of_claw` : the certificate for a claw

## iii. Table of contents

- A. Definitions
- B. Results

## iv. References

- R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989),
  501–505.
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), §8.2.
-/

@[expose] public section

open Set SimpleGraph Finset MeasureTheory
open scoped BigOperators ENNReal NNReal

open StatMech.Lattice StatMech.ConfigSpace

namespace StatMech

namespace Percolation

variable {d : ℕ}

/-! ## A. Definitions -/

/-- A three-arm cover for `B_n`: each trifurcation has three arms, pairwise disconnected after its
removal, that meet every branch. -/
def fcc_ThreeArmCover (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ arms : Site d → Fin 3 → Site d,
    ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      (∀ i j, i ≠ j → ¬ Connected d (removeSite y ω) (arms y i) (arms y j)) ∧
      (∀ w, Connected d ω y w → y ≠ w →
        ∃ i, Connected d (removeSite y ω) (arms y i) (fsp_armWitness ω y w))

/-- Rooted single-cut separation: arm sites `b x ∈ B_n` connected to each trifurcation `x` of `B_n`,
with clusters infinite after all trifurcations of `B_n` are removed, and a rank injective on
connected trifurcations, such that for connected `x ≠ y` with `rank x < rank y`, `b x` and `b y` are
disconnected once `y` is removed. -/
def fcc_RootedSingleCutSeparation (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ (b : Site d → Site d) (rank : Site d → ℕ ×ₗ ℕ),
    (∀ x, x ∈ box d n → IsTrifurcation d ω x →
      b x ∈ box d n ∧ Connected d ω x (b x) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x)).Infinite) ∧
    (∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x ≠ rank y) ∧
    (∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x < rank y →
      ¬ Connected d (removeSite y ω) (b x) (b y))

/-! ## B. Results -/

lemma fcc_notSameArm_of_singleCut (ω : ConfigSpace (Sym2 (Site d))) {y u v : Site d}
    (hyu : Connected d ω y u) (hneu : y ≠ u)
    (hyv : Connected d ω y v) (hnev : y ≠ v)
    (hsep : ¬ Connected d (removeSite y ω) u v) :
    ¬ fsp_sameArm ω y u v := by
  intro hsame
  unfold fsp_sameArm at hsame
  have hwu : Connected d (removeSite y ω) (fsp_armWitness ω y u) u :=
    fsp_armWitness_inArm ω hyu hneu
  have hwv : Connected d (removeSite y ω) (fsp_armWitness ω y v) v :=
    fsp_armWitness_inArm ω hyv hnev
  exact hsep (hwu.symm.trans (hsame.trans hwv))

open Classical in
/-- A representative branch site of `y` with colour `i`, or `y` if there is none. -/
noncomputable def fcc_colorRep (ω : ConfigSpace (Sym2 (Site d))) (c : Site d → Site d → Fin 3)
    (y : Site d) (i : Fin 3) : Site d :=
  if h : ∃ w, Connected d ω y w ∧ y ≠ w ∧ c y w = i then h.choose else y

lemma fcc_removeSite_self_eq (ω : ConfigSpace (Sym2 (Site d))) {y v : Site d}
    (h : Connected d (removeSite y ω) y v) : v = y := by
  have h' : Connected d (removeSites {y} ω) y v := by rwa [daep_removeSites_singleton]
  exact stac_removeSites_connected_eq {y} ω (Finset.mem_singleton_self y) h'

lemma fcc_two_distinct_arms (ω : ConfigSpace (Sym2 (Site d))) {y : Site d}
    (htri : IsTrifurcation d ω y) :
    ∃ u v, (Connected d ω y u ∧ y ≠ u) ∧ (Connected d ω y v ∧ y ≠ v) ∧
      ¬ fsp_sameArm ω y u v := by
  obtain ⟨a₁, a₂, a₃, ⟨h12, h13, h23⟩, ⟨hc1, hc2, hc3⟩, _hinf, ⟨hd12, hd13, hd23⟩⟩ := htri
  by_cases e1 : y = a₁
  · have ne2 : y ≠ a₂ := fun h => h12 (e1.symm.trans h)
    have ne3 : y ≠ a₃ := fun h => h13 (e1.symm.trans h)
    exact ⟨a₂, a₃, ⟨hc2, ne2⟩, ⟨hc3, ne3⟩, fcc_notSameArm_of_singleCut ω hc2 ne2 hc3 ne3 hd23⟩
  · by_cases e2 : y = a₂
    · have ne3 : y ≠ a₃ := fun h => h23 (e2.symm.trans h)
      exact ⟨a₁, a₃, ⟨hc1, e1⟩, ⟨hc3, ne3⟩, fcc_notSameArm_of_singleCut ω hc1 e1 hc3 ne3 hd13⟩
    · exact ⟨a₁, a₂, ⟨hc1, e1⟩, ⟨hc2, e2⟩, fcc_notSameArm_of_singleCut ω hc1 e1 hc2 e2 hd12⟩

lemma fcc_threeArmCover_of_faithful (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (c : Site d → Site d → Fin 3)
    (hcolor : ∀ y, y ∈ box d n → IsTrifurcation d ω y → ∀ u v,
      Connected d ω y u → y ≠ u → Connected d ω y v → y ≠ v →
      (c y u = c y v ↔ fsp_sameArm ω y u v)) :
    fcc_ThreeArmCover ω n := by
  classical
  refine ⟨fcc_colorRep ω c, ?_⟩
  intro y hybox htriy
  have hrep_real : ∀ i, (∃ w, Connected d ω y w ∧ y ≠ w ∧ c y w = i) →
      Connected d ω y (fcc_colorRep ω c y i) ∧ y ≠ fcc_colorRep ω c y i ∧
      c y (fcc_colorRep ω c y i) = i := by
    intro i hex
    rw [fcc_colorRep, dite_eq_left hex]; exact hex.choose_spec
  have hcover : ∀ w, Connected d ω y w → y ≠ w →
      ∃ i, Connected d (removeSite y ω) (fcc_colorRep ω c y i) (fsp_armWitness ω y w) := by
    intro w hyw hnew
    refine ⟨c y w, ?_⟩
    have hex : ∃ w', Connected d ω y w' ∧ y ≠ w' ∧ c y w' = c y w := ⟨w, hyw, hnew, rfl⟩
    obtain ⟨hr_conn, hr_ne, hr_col⟩ := hrep_real (c y w) hex
    have hsame : fsp_sameArm ω y (fcc_colorRep ω c y (c y w)) w :=
      (hcolor y hybox htriy _ _ hr_conn hr_ne hyw hnew).mp hr_col
    unfold fsp_sameArm at hsame
    have hwr : Connected d (removeSite y ω) (fsp_armWitness ω y (fcc_colorRep ω c y (c y w)))
        (fcc_colorRep ω c y (c y w)) := fsp_armWitness_inArm ω hr_conn hr_ne
    exact hwr.symm.trans hsame
  have hsep : ∀ i j, i ≠ j →
      ¬ Connected d (removeSite y ω) (fcc_colorRep ω c y i) (fcc_colorRep ω c y j) := by
    intro i j hij hconn
    by_cases hi : ∃ w, Connected d ω y w ∧ y ≠ w ∧ c y w = i
    · by_cases hj : ∃ w, Connected d ω y w ∧ y ≠ w ∧ c y w = j
      · obtain ⟨hi_conn, hi_ne, hi_col⟩ := hrep_real i hi
        obtain ⟨hj_conn, hj_ne, hj_col⟩ := hrep_real j hj
        have hcd : c y (fcc_colorRep ω c y i) ≠ c y (fcc_colorRep ω c y j) := by
          rw [hi_col, hj_col]; exact hij
        have hns : ¬ fsp_sameArm ω y (fcc_colorRep ω c y i) (fcc_colorRep ω c y j) := fun hsame =>
          hcd ((hcolor y hybox htriy _ _ hi_conn hi_ne hj_conn hj_ne).mpr hsame)
        apply hns
        unfold fsp_sameArm
        have hwi : Connected d (removeSite y ω) (fsp_armWitness ω y (fcc_colorRep ω c y i))
            (fcc_colorRep ω c y i) := fsp_armWitness_inArm ω hi_conn hi_ne
        have hwj : Connected d (removeSite y ω) (fsp_armWitness ω y (fcc_colorRep ω c y j))
            (fcc_colorRep ω c y j) := fsp_armWitness_inArm ω hj_conn hj_ne
        exact hwi.trans (hconn.trans hwj.symm)
      · obtain ⟨_, hi_ne, _⟩ := hrep_real i hi
        have hjy : fcc_colorRep ω c y j = y := by rw [fcc_colorRep, dite_eq_right hj]
        rw [hjy] at hconn
        exact hi_ne (fcc_removeSite_self_eq ω hconn.symm).symm
    · have hiy : fcc_colorRep ω c y i = y := by rw [fcc_colorRep, dite_eq_right hi]
      rw [hiy] at hconn
      have hjy : fcc_colorRep ω c y j = y := fcc_removeSite_self_eq ω hconn
      by_cases hj : ∃ w, Connected d ω y w ∧ y ≠ w ∧ c y w = j
      · obtain ⟨_, hj_ne, _⟩ := hrep_real j hj
        exact hj_ne hjy.symm
      · obtain ⟨u, v, ⟨hyu, hneu⟩, ⟨hyv, hnev⟩, huv⟩ := fcc_two_distinct_arms ω htriy
        have hcuv : c y u ≠ c y v := fun hce =>
          huv ((hcolor y hybox htriy u v hyu hneu hyv hnev).mp hce)
        have hu_i : c y u ≠ i := fun he => hi ⟨u, hyu, hneu, he⟩
        have hu_j : c y u ≠ j := fun he => hj ⟨u, hyu, hneu, he⟩
        have hv_i : c y v ≠ i := fun he => hi ⟨v, hyv, hnev, he⟩
        have hv_j : c y v ≠ j := fun he => hj ⟨v, hyv, hnev, he⟩
        have hle : ({c y u, c y v, i, j} : Finset (Fin 3)).card ≤ Fintype.card (Fin 3) :=
          Finset.card_le_univ _
        have hcard : ({c y u, c y v, i, j} : Finset (Fin 3)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · rw [Finset.mem_singleton]; exact hij
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hv_i, hv_j⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hcuv, hu_i, hu_j⟩
        rw [hcard, Fintype.card_fin] at hle
        omega
  exact ⟨hsep, hcover⟩

/-- Let `b` assign to each trifurcation `x` of `B_n` a site `b x ∈ B_n` connected to `x` in `ω`
whose cluster is infinite after all trifurcations of `B_n` are removed. Then for trifurcations
`x`, `y` of `B_n` with `x` connected to `y`, the site `b x` differs from `y` and is connected
to `y`. -/
private lemma fcc_armSite_ne_connected (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (b : Site d → Site d)
    (hbdata : ∀ x, x ∈ box d n → IsTrifurcation d ω x →
      b x ∈ box d n ∧ Connected d ω x (b x) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x)).Infinite)
    {x y : Site d} (hxbox : x ∈ box d n) (htri : IsTrifurcation d ω x)
    (hybox : y ∈ box d n) (htriy : IsTrifurcation d ω y) (hconn : Connected d ω x y) :
    y ≠ b x ∧ Connected d ω y (b x) := by
  have hyT : y ∈ tfc_trifFinset ω n := tfc_mem_trifFinset.mpr ⟨hybox, htriy⟩
  refine ⟨fun heq => ?_, hconn.symm.trans (hbdata x hxbox htri).2.1⟩
  exact stac_infiniteCluster_notMem (tfc_trifFinset ω n) ω (hbdata x hxbox htri).2.2 (heq ▸ hyT)

lemma fcc_rootedSpanningForest_of_coverSep (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (hcov : fcc_ThreeArmCover ω n) (hsep : fcc_RootedSingleCutSeparation ω n) :
    stt_RootedSpanningForest ω n := by
  classical
  obtain ⟨arms, harms⟩ := hcov
  obtain ⟨b, rank, hbdata, hrank, hbsep⟩ := hsep
  refine ⟨b, rank, (fun y => stac_colorOf ω y (arms y)), hbdata, ?_, hrank, ?_⟩
  · intro y hybox htriy u v hyu hneu hyv hnev
    obtain ⟨hsep', hcov'⟩ := harms y hybox htriy
    exact stac_colorOf_faithful ω y (arms y) hsep' hcov' hyu hneu hyv hnev
  · intro x hxbox htri y hybox htriy hxy hconn hlt
    obtain ⟨hne_y_bx, hy_bx⟩ := fcc_armSite_ne_connected ω n b hbdata hxbox htri hybox htriy hconn
    obtain ⟨hne_y_by, hy_by⟩ :=
      fcc_armSite_ne_connected ω n b hbdata hybox htriy hybox htriy (connected_refl ω _)
    have hsingleCut : ¬ Connected d (removeSite y ω) (b x) (b y) :=
      hbsep x hxbox htri y hybox htriy hxy hconn hlt
    have hdiv : ¬ fsp_sameArm ω y (b x) (b y) :=
      fcc_notSameArm_of_singleCut ω hy_bx hne_y_bx hy_by hne_y_by hsingleCut
    obtain ⟨hsep', hcov'⟩ := harms y hybox htriy
    intro hcoleq
    exact hdiv
      ((stac_colorOf_faithful ω y (arms y) hsep' hcov' hy_bx hne_y_bx hy_by hne_y_by).mp hcoleq)

lemma fcc_threeArmCover_of_rootedSpanningForest (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (h : stt_RootedSpanningForest ω n) : fcc_ThreeArmCover ω n := by
  obtain ⟨_b, _rank, c, _hbdata, hcolor, _hinj, _hdiv⟩ := h
  exact fcc_threeArmCover_of_faithful ω n c hcolor

lemma fcc_rootedSingleCutSeparation_of_rootedSpanningForest (ω : ConfigSpace (Sym2 (Site d)))
    (n : ℕ) (h : stt_RootedSpanningForest ω n) : fcc_RootedSingleCutSeparation ω n := by
  classical
  obtain ⟨b, rank, c, hbdata, hcolor, hinj, hdiv⟩ := h
  refine ⟨b, rank, hbdata, hinj, ?_⟩
  intro x hxbox htri y hybox htriy hxy hconn hlt
  have hcoldiff : c y (b x) ≠ c y (b y) := hdiv x hxbox htri y hybox htriy hxy hconn hlt
  obtain ⟨hne_y_bx, hy_bx⟩ := fcc_armSite_ne_connected ω n b hbdata hxbox htri hybox htriy hconn
  obtain ⟨hne_y_by, hy_by⟩ :=
    fcc_armSite_ne_connected ω n b hbdata hybox htriy hybox htriy (connected_refl ω _)
  have hns : ¬ fsp_sameArm ω y (b x) (b y) := by
    intro hsame
    exact hcoldiff ((hcolor y hybox htriy (b x) (b y) hy_bx hne_y_bx hy_by hne_y_by).mpr hsame)
  exact fsp_sep_of_notSameArm ω hy_bx hne_y_bx hy_by hne_y_by hns

lemma fcc_rootedSpanningForest_iff (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) :
    stt_RootedSpanningForest ω n ↔
      (fcc_ThreeArmCover ω n ∧ fcc_RootedSingleCutSeparation ω n) :=
  ⟨fun h => ⟨fcc_threeArmCover_of_rootedSpanningForest ω n h,
      fcc_rootedSingleCutSeparation_of_rootedSpanningForest ω n h⟩,
    fun ⟨hcov, hsep⟩ => fcc_rootedSpanningForest_of_coverSep ω n hcov hsep⟩

/-- Rooted private arms: arm sites `b x ∈ B_n` connected to each trifurcation `x` of `B_n`, with
clusters infinite after all trifurcations of `B_n` are removed, and a rank injective on connected
trifurcations, such that for connected `x ≠ y` with `rank x < rank y`, once `y` is removed `b x` is
still connected to `x` and `b y` is not. -/
def fcc_RootedPrivateArm (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ (b : Site d → Site d) (rank : Site d → ℕ ×ₗ ℕ),
    (∀ x, x ∈ box d n → IsTrifurcation d ω x →
      b x ∈ box d n ∧ Connected d ω x (b x) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x)).Infinite) ∧
    (∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x ≠ rank y) ∧
    (∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x < rank y →
      Connected d (removeSite y ω) (b x) x ∧ ¬ Connected d (removeSite y ω) (b y) x)

lemma fcc_rootedSingleCutSeparation_of_rootedPrivateArm (ω : ConfigSpace (Sym2 (Site d)))
    (n : ℕ) (h : fcc_RootedPrivateArm ω n) : fcc_RootedSingleCutSeparation ω n := by
  obtain ⟨b, rank, hbdata, hrank, hpair⟩ := h
  refine ⟨b, rank, hbdata, hrank, ?_⟩
  intro x hxbox htri y hybox htriy hxy hconn hlt
  obtain ⟨hfar, hpriv⟩ := hpair x hxbox htri y hybox htriy hxy hconn hlt
  intro hbxby
  exact hpriv (hbxby.symm.trans hfar)

lemma fcc_rootedSpanningForest_of_armsPrivate (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (hcov : fcc_ThreeArmCover ω n) (hpriv : fcc_RootedPrivateArm ω n) :
    stt_RootedSpanningForest ω n :=
  fcc_rootedSpanningForest_of_coverSep ω n hcov
    (fcc_rootedSingleCutSeparation_of_rootedPrivateArm ω n hpriv)

lemma fcc_Tcount_le_boundary_of_armsPrivate (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (hn : 1 ≤ n) (hcov : fcc_ThreeArmCover ω n) (hpriv : fcc_RootedPrivateArm ω n) :
    Tcount d ω n ≤ boxSV_boundaryCard d n :=
  stt_Tcount_le_boundary_of_rootedSpanningForest ω n hn
    (fcc_rootedSpanningForest_of_armsPrivate ω n hcov hpriv)

lemma fcc_threeArmCover_of_noTrif (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (hno : ∀ x, x ∈ box d n → ¬ IsTrifurcation d ω x) :
    fcc_ThreeArmCover ω n := by
  refine ⟨fun _ _ => (0 : Site d), ?_⟩
  intro y hybox htriy; exact absurd htriy (hno y hybox)

lemma fcc_threeArmCover_of_claw (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (x₀ : Site d) (y : Fin 3 → Site d) (lx : Site d → Fin 3) (ly : Fin 3 → Site d → Fin 3)
    (hx0box : x₀ ∈ box d n) (htri0 : IsTrifurcation d ω x₀)
    (hydata : ∀ i, y i ∈ box d n ∧ IsTrifurcation d ω (y i) ∧ x₀ ≠ y i ∧
      Connected d ω x₀ (y i))
    (hyinj : Function.Injective y)
    (hlxf : ∀ u v, Connected d ω x₀ u → x₀ ≠ u → Connected d ω x₀ v → x₀ ≠ v →
      (lx u = lx v ↔ fsp_sameArm ω x₀ u v))
    (hlyf : ∀ i u v, Connected d ω (y i) u → y i ≠ u → Connected d ω (y i) v → y i ≠ v →
      (ly i u = ly i v ↔ fsp_sameArm ω (y i) u v))
    (hsingle : ∀ x, x ∈ box d n → IsTrifurcation d ω x → x = x₀ ∨ ∃ i, x = y i) :
    fcc_ThreeArmCover ω n := by
  classical
  have hx0y : ∀ i, x₀ ≠ y i := fun i => (hydata i).2.2.1
  set c : Site d → Site d → Fin 3 :=
    fun z => if z = x₀ then lx else ly (Function.invFun y z) with hc
  have hcyi : ∀ i, c (y i) = ly i := fun i => by
    simp [hc, (hx0y i).symm, Function.leftInverse_invFun hyinj i]
  have hcx0 : c x₀ = lx := by simp [hc]
  refine fcc_threeArmCover_of_faithful ω n c ?_
  intro yy hyybox htriy u v hyu hneu hyv hnev
  rcases hsingle yy hyybox htriy with rfl | ⟨i, rfl⟩
  · rw [hcx0]; exact hlxf u v hyu hneu hyv hnev
  · rw [hcyi i]; exact hlyf i u v hyu hneu hyv hnev

lemma fcc_rootedPrivateArm_of_noTrif (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (hno : ∀ x, x ∈ box d n → ¬ IsTrifurcation d ω x) :
    fcc_RootedPrivateArm ω n := by
  refine ⟨id, (fun _ => toLex (0, 0)), ?_, ?_, ?_⟩
  · intro x hxbox htri; exact absurd htri (hno x hxbox)
  · intro x hxbox htri; exact absurd htri (hno x hxbox)
  · intro x hxbox htri; exact absurd htri (hno x hxbox)

lemma fcc_rootedPrivateArm_of_twoTrif (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    {x₀ y₀ : Site d} (b : Site d → Site d) (hx0y0 : x₀ ≠ y₀)
    (htwo : ∀ x, x ∈ box d n → IsTrifurcation d ω x → x = x₀ ∨ x = y₀)
    (hbx0 : b x₀ ∈ box d n ∧ Connected d ω x₀ (b x₀) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x₀)).Infinite)
    (hby0 : b y₀ ∈ box d n ∧ Connected d ω y₀ (b y₀) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b y₀)).Infinite)
    (hfar : Connected d (removeSite y₀ ω) (b x₀) x₀)
    (hpriv : ¬ Connected d (removeSite y₀ ω) (b y₀) x₀) :
    fcc_RootedPrivateArm ω n := by
  classical
  refine ⟨b, (fun z => if z = y₀ then toLex (1, 0) else toLex (0, 0)), ?_, ?_, ?_⟩
  · intro x hxbox htri
    rcases htwo x hxbox htri with rfl | rfl
    · exact hbx0
    · exact hby0
  · intro x hxbox htri x' hx'box htri' hxx' _
    rcases htwo x hxbox htri with rfl | rfl
    · rcases htwo x' hx'box htri' with rfl | rfl
      · exact absurd rfl hxx'
      · simp only [ite_eq_right hx0y0, ite_eq_left]; exact stt_lex_ne_fst (by norm_num)
    · rcases htwo x' hx'box htri' with rfl | rfl
      · simp only [ite_eq_right hx0y0, ite_eq_left]; exact (stt_lex_ne_fst (by norm_num))
      · exact absurd rfl hxx'
  · intro x hxbox htri x' hx'box htri' hxx' _ hlt
    rcases htwo x hxbox htri with rfl | rfl
    · rcases htwo x' hx'box htri' with rfl | rfl
      · exact absurd rfl hxx'
      · exact ⟨hfar, hpriv⟩
    · rcases htwo x' hx'box htri' with rfl | rfl
      · simp only [ite_eq_right hx0y0, ite_eq_left] at hlt
        exact absurd hlt (stt_lex_not_lt_fst (by norm_num))
      · exact absurd rfl hxx'

lemma fcc_rootedSingleCutSeparation_of_noTrif (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (hno : ∀ x, x ∈ box d n → ¬ IsTrifurcation d ω x) :
    fcc_RootedSingleCutSeparation ω n := by
  refine ⟨id, (fun _ => toLex (0, 0)), ?_, ?_, ?_⟩
  · intro x hxbox htri; exact absurd htri (hno x hxbox)
  · intro x hxbox htri; exact absurd htri (hno x hxbox)
  · intro x hxbox htri; exact absurd htri (hno x hxbox)

lemma fcc_rootedSingleCutSeparation_of_claw (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (x₀ : Site d) (y : Fin 3 → Site d) (lx : Site d → Fin 3) (ly : Fin 3 → Site d → Fin 3)
    (hx0box : x₀ ∈ box d n) (htri0 : IsTrifurcation d ω x₀)
    (hydata : ∀ i, y i ∈ box d n ∧ IsTrifurcation d ω (y i) ∧ x₀ ≠ y i ∧
      Connected d ω x₀ (y i))
    (hyinj : Function.Injective y)
    (hlyf : ∀ i u v, Connected d ω (y i) u → y i ≠ u → Connected d ω (y i) v → y i ≠ v →
      (ly i u = ly i v ↔ fsp_sameArm ω (y i) u v))
    (hGstar : ∀ i w, Connected d ω x₀ w → x₀ ≠ w → Connected d ω (y i) w → y i ≠ w →
      (ly i w = 0 ↔ lx w ≠ i))
    (hsingle : ∀ x, x ∈ box d n → IsTrifurcation d ω x → x = x₀ ∨ ∃ i, x = y i)
    (b : Site d → Site d)
    (hbdata : ∀ x, x ∈ box d n → IsTrifurcation d ω x →
      b x ∈ box d n ∧ Connected d ω x (b x) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x)).Infinite)
    (hcy : ∀ i, lx (b (y i)) = i)
    {j₀ : Fin 3} (hcx : lx (b x₀) = j₀)
    (hcentral : ly j₀ (b x₀) ≠ ly j₀ (b (y j₀))) :
    fcc_RootedSingleCutSeparation ω n := by
  classical
  have hx0y : ∀ i, x₀ ≠ y i := fun i => (hydata i).2.2.1
  obtain ⟨hne_bx0, hx0bx0⟩ :=
    fcc_armSite_ne_connected ω n b hbdata hx0box htri0 hx0box htri0 (connected_refl ω _)
  choose hne_x0_byi hx0byi using fun i =>
    fcc_armSite_ne_connected ω n b hbdata (hydata i).1 (hydata i).2.1 hx0box htri0
      (hydata i).2.2.2.symm
  choose hne_yi_byj hyi_byj using fun i j =>
    fcc_armSite_ne_connected ω n b hbdata (hydata j).1 (hydata j).2.1 (hydata i).1 (hydata i).2.1
      ((hydata j).2.2.2.symm.trans (hydata i).2.2.2)
  choose hne_yi_bx0 hyi_bx0 using fun i =>
    fcc_armSite_ne_connected ω n b hbdata hx0box htri0 (hydata i).1 (hydata i).2.1
      (hydata i).2.2.2
  have hyi_byi : ∀ i, Connected d ω (y i) (b (y i)) := fun i => hyi_byj i i
  set rk : Site d → ℕ ×ₗ ℕ :=
    fun z => if z = x₀ then toLex (0, 0)
             else toLex (1, ((Function.invFun y z : Fin 3) : ℕ)) with hrk
  have hrkx0 : rk x₀ = toLex (0, 0) := by simp [hrk]
  have hrkyi : ∀ i, rk (y i) = toLex (1, (i : ℕ)) := fun i => by
    simp [hrk, (hx0y i).symm, Function.leftInverse_invFun hyinj i]
  have hnotSameArm : ∀ k u, Connected d ω x₀ u → x₀ ≠ u → Connected d ω (y k) u → y k ≠ u →
      lx u ≠ k → ¬ fsp_sameArm ω (y k) u (b (y k)) := by
    intro k u hx0u hne_x0u hyku hne_yku hlxu hsame
    have hG_u : ly k u = 0 := (hGstar k u hx0u hne_x0u hyku hne_yku).mpr hlxu
    have hG_byk : ly k (b (y k)) ≠ 0 :=
      (not_iff_not.mpr (hGstar k (b (y k)) (hx0byi k) (hne_x0_byi k)
        (hyi_byi k) (hne_yi_byj k k))).mpr (by rw [not_not, hcy k])
    have hcolly : ly k u = ly k (b (y k)) :=
      (hlyf k u (b (y k)) hyku hne_yku (hyi_byi k) (hne_yi_byj k k)).mpr hsame
    exact hG_byk (hcolly.symm.trans hG_u)
  refine ⟨b, rk, hbdata, ?_, ?_⟩
  · intro x hxbox htri x' hx'box htri' hxx' _hconn
    rcases hsingle x hxbox htri with rfl | ⟨i, rfl⟩
    · rcases hsingle x' hx'box htri' with rfl | ⟨i, rfl⟩
      · exact absurd rfl hxx'
      · rw [hrkx0, hrkyi i]; exact stt_lex_ne_fst (by norm_num)
    · rcases hsingle x' hx'box htri' with rfl | ⟨j, rfl⟩
      · rw [hrkx0, hrkyi i]; exact (stt_lex_ne_fst (by norm_num)).symm
      · rw [hrkyi i, hrkyi j]
        refine stt_lex_ne_snd ?_
        intro hij; exact hxx' (by rw [Fin.val_inj.mp hij])
  · intro x hxbox htri x' hx'box htri' hxx' _hconn hlt
    rcases hsingle x hxbox htri with rfl | ⟨i, rfl⟩
    · rcases hsingle x' hx'box htri' with rfl | ⟨i, rfl⟩
      · exact absurd rfl hxx'
      · refine fsp_sep_of_notSameArm ω (hyi_bx0 i) (hne_yi_bx0 i) (hyi_byi i)
          (hne_yi_byj i i) ?_
        by_cases hji : (j₀ : Fin 3) = i
        · subst hji
          intro hsame
          exact hcentral ((hlyf j₀ (b x) (b (y j₀)) (hyi_bx0 j₀) (hne_yi_bx0 j₀)
            (hyi_byi j₀) (hne_yi_byj j₀ j₀)).mpr hsame)
        · exact hnotSameArm i (b x) hx0bx0 hne_bx0 (hyi_bx0 i) (hne_yi_bx0 i)
            (by rw [hcx]; exact hji)
    · rcases hsingle x' hx'box htri' with rfl | ⟨j, rfl⟩
      · rw [hrkx0, hrkyi i] at hlt
        exact absurd hlt (stt_lex_not_lt_fst (by norm_num))
      · have hij' : i ≠ j := fun h => hxx' (by rw [h])
        refine fsp_sep_of_notSameArm ω (hyi_byj j i) (hne_yi_byj j i) (hyi_byi j)
          (hne_yi_byj j j) ?_
        exact hnotSameArm j (b (y i)) (hx0byi i) (hne_x0_byi i) (hyi_byj j i) (hne_yi_byj j i)
          (by rw [hcy i]; exact hij')

end Percolation

end StatMech

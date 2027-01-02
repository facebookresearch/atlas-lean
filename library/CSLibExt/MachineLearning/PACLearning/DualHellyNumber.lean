/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VersionSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.Radon

/-!
# Dual Helly number of a concept class

For a binary concept class `H`, the version space `setVersionSpace` over a set of
labelled examples, the dual Helly number `dualHellyNumber` (the least bound on
inconsistent subsets), hollow stars `IsHollowStar` and their supremum
`hollowStarNumber`, the combinatorial closedness predicate `IsHellyClosed`,
and the class `halfspaces` of affine halfspaces in `ℝⁿ`.

The main result `hollowStarNumber_le_dualHellyNumber` shows the hollow star
number is at most the dual Helly number, with equality for finite dual Helly
number or closed classes; that singletons on `ℕ` have hollow star number `2`
and infinite dual Helly number; and that halfspaces in `ℝⁿ` have hollow star
number `n + 2`. The inequality holds because a hollow star's range is
inconsistent and each of its inconsistent subsets has the star's full length;
the equalities list a minimal inconsistent set as a hollow star; the halfspace
upper bound uses Helly's theorem in parameter space, and the lower bound an
explicit vertex set.

O. Bousquet, S. Hanneke, S. Moran and N. Zhivotovskiy,
*Proper Learning, Helly Number, and an Optimal SVM Bound*, COLT 2020,
arXiv:2005.11818, Definitions 2 and 3, Lemma 5 and Examples 1 and 3.

The paper assumes at least three classifiers. The comparison for binary classes with fewer than
three classifiers and the dimension-zero halfspace case are derived here.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- The version space for a set of labelled examples, including infinite samples. -/
def setVersionSpace {X : Type*} (H : ConceptClass X Bool) (S : Set (X × Bool)) :
    ConceptClass X Bool :=
  {h ∈ H | ∀ p ∈ S, h p.1 = p.2}

/-- The least finite bound on the size of an inconsistent subset of every inconsistent
sample, or `⊤` if there is no such bound (Bousquet et al., Definition 3). -/
noncomputable def dualHellyNumber {X : Type*} (H : ConceptClass X Bool) : ℕ∞ :=
  sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (X × Bool),
    setVersionSpace H S = ∅ → ∃ W ⊆ S,
      W.encard ≤ (k : ℕ∞) ∧ setVersionSpace H W = ∅})

/-- An unrealizable sequence for which flipping any one label makes it realizable
(Bousquet et al., Definition 2). -/
def IsHollowStar {X : Type*} {k : ℕ} (H : ConceptClass X Bool)
    (S : LabeledSample X Bool k) : Prop :=
  ¬ Realizable H S ∧ ∀ i : Fin k,
    Realizable H (Function.update S i ((S i).1, !(S i).2))

/-- The supremum of hollow-star sequence lengths, or `⊤` for unbounded lengths
(Bousquet et al., Definition 2). -/
noncomputable def hollowStarNumber {X : Type*} (H : ConceptClass X Bool) : ℕ∞ :=
  sSup ((fun k : ℕ => (k : ℕ∞)) ''
    {k | ∃ S : LabeledSample X Bool k, IsHollowStar H S})

/-- Every inconsistent sample has a finite inconsistent subset. This is the
combinatorial closedness condition of Bousquet et al., Lemma 5. -/
def IsHellyClosed {X : Type*} (H : ConceptClass X Bool) : Prop :=
  ∀ S : Set (X × Bool), setVersionSpace H S = ∅ →
    ∃ W ⊆ S, W.Finite ∧ setVersionSpace H W = ∅

/-- Affine halfspaces with closed positive side, as in Bousquet et al., Example 1
and its footnote: a boundary point has label `true`. All linear functionals,
including the zero functional, and all real thresholds are allowed. -/
noncomputable def halfspaces (n : ℕ) : ConceptClass (EuclideanSpace ℝ (Fin n)) Bool := by
  classical
  exact {h | ∃ (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (v : ℝ),
    h = fun x => decide (v ≤ L x)}

/-- A hollow star sequence is injective: a repeated point would force two
contradictory labels on it after a one-bit flip. -/
private theorem hollowStar_injective {X : Type*} {k : ℕ} {H : ConceptClass X Bool}
    {S : LabeledSample X Bool k} (hS : IsHollowStar H S) : Function.Injective S := by
  intro i j hij
  by_contra hne
  obtain ⟨c, _, hagree⟩ := hS.2 i
  have hi := hagree i
  have hj := hagree j
  rw [Function.update_self] at hi
  rw [Function.update_of_ne (Ne.symm hne)] at hj
  rw [← hij] at hj
  have hi2 : (!(S i).2) = c (S i).1 := hi
  rw [hj] at hi2
  have hcon : ∀ b : Bool, (!b) ≠ b := fun b => by cases b <;> decide
  exact hcon _ hi2

/-- An unrealizable sample has empty set-version-space over its range. -/
private theorem setVersionSpace_range_eq_empty {X : Type*} {k : ℕ} {H : ConceptClass X Bool}
    {S : LabeledSample X Bool k} (hS : ¬ Realizable H S) :
    setVersionSpace H (Set.range S) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro h hh
  obtain ⟨hhH, hhagree⟩ := hh
  exact hS ⟨h, hhH, fun i => (hhagree (S i) (Set.mem_range_self i)).symm⟩

/-- Every inconsistent subset of a hollow star's range has size at least the
star's length: a smaller subset misses some point, hence is realized by the
corresponding one-bit-flip witness. -/
private theorem le_encard_of_hollowStar_subset {X : Type*} {k : ℕ} {H : ConceptClass X Bool}
    {S : LabeledSample X Bool k} {W : Set (X × Bool)} (hS : IsHollowStar H S)
    (hsub : W ⊆ Set.range S) (hW : setVersionSpace H W = ∅) :
    (k : ℕ∞) ≤ W.encard := by
  by_contra hlt
  rw [not_le] at hlt
  have hrange : (Set.range S).encard = (k : ℕ∞) := by
    simpa using (hollowStar_injective hS).encard_range
  have hne : W ≠ Set.range S := by
    rintro rfl
    rw [hrange] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨p, hpS, hpW⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  obtain ⟨i, rfl⟩ := hpS
  obtain ⟨c, hcH, hagree⟩ := hS.2 i
  have hcW : c ∈ setVersionSpace H W := by
    refine ⟨hcH, fun w hw => ?_⟩
    obtain ⟨j, rfl⟩ := hsub hw
    have hji : j ≠ i := by
      rintro rfl
      exact hpW hw
    have hj := hagree j
    rw [Function.update_of_ne hji] at hj
    exact hj.symm
  rw [hW] at hcW
  exact Set.notMem_empty c hcW

/-- A minimal inconsistent finite set, listed as a sequence, is a hollow star:
deleting any point leaves a realizable set, and the witness must take the
flipped label at the deleted point (else it would realize the whole set). -/
private theorem hollowStar_of_minimal {X : Type*} {H : ConceptClass X Bool}
    {W : Set (X × Bool)} {F : Finset (X × Bool)} (hF : ↑F = W)
    (hW : setVersionSpace H W = ∅)
    (hmin : ∀ V ⊆ W, V ≠ W → setVersionSpace H V ≠ ∅) :
    ∃ S : LabeledSample X Bool F.card, IsHollowStar H S := by
  classical
  have hcard : Fintype.card ↥(↑F : Set (X × Bool)) = F.card := Fintype.card_coe F
  set e : ↥(↑F : Set (X × Bool)) ≃ Fin F.card :=
    Fintype.equivFinOfCardEq hcard
  have hmem : ∀ i : Fin F.card, (fun j => (e.symm j).val) i ∈ W := by
    intro i
    rw [← hF]
    exact (e.symm i).property
  have hinj : Function.Injective (fun j : Fin F.card => (e.symm j).val) :=
    Subtype.coe_injective.comp e.symm.injective
  refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
  · rintro ⟨c, hcH, hagree⟩
    have hcW : c ∈ setVersionSpace H W := by
      refine ⟨hcH, fun p hp => ?_⟩
      rw [← hF] at hp
      have hj := hagree (e ⟨p, hp⟩)
      change ((e.symm (e ⟨p, hp⟩)).val).2 = c ((e.symm (e ⟨p, hp⟩)).val).1 at hj
      rw [Equiv.symm_apply_apply] at hj
      exact hj.symm
    rw [hW] at hcW
    exact Set.notMem_empty c hcW
  · intro i
    have hVs : W \ {(fun j => (e.symm j).val) i} ≠ W := by
      intro hcon
      have hmem' : (fun j => (e.symm j).val) i ∈ W \ {(fun j => (e.symm j).val) i} := by
        rw [hcon]
        exact hmem i
      rw [Set.mem_sdiff, Set.mem_singleton_iff] at hmem'
      exact absurd rfl hmem'.2
    obtain ⟨h, hhH, hhagree⟩ :=
      Set.nonempty_iff_ne_empty.mpr (hmin _ Set.sdiff_subset hVs)
    refine ⟨h, hhH, fun j => ?_⟩
    by_cases hji : j = i
    · rw [hji]
      have hSi : h ((fun j => (e.symm j).val) i).1 ≠ ((fun j => (e.symm j).val) i).2 := by
        intro hcon
        have hWW : h ∈ setVersionSpace H W := by
          refine ⟨hhH, fun p hp => ?_⟩
          by_cases hpi : p = (fun j => (e.symm j).val) i
          · rw [hpi]
            exact hcon
          · exact hhagree p ⟨hp, by rwa [Set.mem_singleton_iff]⟩
        rw [hW] at hWW
        exact Set.notMem_empty h hWW
      rw [Function.update_self]
      change (!((fun j => (e.symm j).val) i).2) = h ((fun j => (e.symm j).val) i).1
      exact (Bool.eq_not_iff.mpr hSi).symm
    · rw [Function.update_of_ne hji]
      have hjW : (fun j => (e.symm j).val) j ∈ W \ {(fun j => (e.symm j).val) i} := by
        refine ⟨hmem j, ?_⟩
        rw [Set.mem_singleton_iff]
        exact fun hcon => hji (hinj hcon)
      have hj := hhagree _ hjW
      exact hj.symm

/-- For a binary concept class, every finite inconsistent set of labelled examples contains
an inconsistent subset of size at most the hollow star number. -/
private theorem exists_inconsistent_subset_le_hollowStarNumber {X : Type*} {H : ConceptClass X Bool}
    {W : Set (X × Bool)} (hfin : W.Finite) (hW : setVersionSpace H W = ∅) :
    ∃ V ⊆ W, V.encard ≤ hollowStarNumber H ∧ setVersionSpace H V = ∅ := by
  obtain ⟨V, ⟨hVW, hV⟩, hmin⟩ :=
    (hfin.finite_subsets.sep fun V => setVersionSpace H V = ∅).exists_minimal
      ⟨W, Set.Subset.rfl, hW⟩
  have hVfin := hfin.subset hVW
  obtain ⟨S, hS⟩ := hollowStar_of_minimal hVfin.coe_toFinset hV fun U hU hne hU0 =>
    hne (hU.antisymm (hmin ⟨hU.trans hVW, hU0⟩ hU))
  refine ⟨V, hVW, ?_, hV⟩
  rw [hVfin.encard_eq_coe_toFinset_card]
  exact le_sSup ⟨hVfin.toFinset.card, ⟨S, hS⟩, rfl⟩

/-- The hollow star number is at most the dual Helly number. -/
private theorem hollow_le_dual {X : Type*} (H : ConceptClass X Bool) :
    hollowStarNumber H ≤ dualHellyNumber H := by
  unfold hollowStarNumber dualHellyNumber
  refine sSup_le fun b hb => ?_
  obtain ⟨k, hk, rfl⟩ := hb
  obtain ⟨S, hS⟩ := hk
  refine le_sInf fun c hc => ?_
  obtain ⟨m, hm, rfl⟩ := hc
  have hVS : setVersionSpace H (Set.range S) = ∅ :=
    setVersionSpace_range_eq_empty hS.1
  obtain ⟨W, hsub, hle, hW⟩ := hm _ hVS
  exact le_trans (le_encard_of_hollowStar_subset hS hsub hW) hle

/-- For a Helly-closed binary concept class, the dual Helly number is at most the hollow
star number. -/
private theorem dual_le_hollow_of_closed {X : Type*} {H : ConceptClass X Bool}
    (hclosed : IsHellyClosed H) : dualHellyNumber H ≤ hollowStarNumber H := by
  rcases eq_or_ne (hollowStarNumber H) ⊤ with htop | hne
  · rw [htop]
    exact le_top
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hne
  refine sInf_le ⟨t, fun S hS => ?_, ht⟩
  obtain ⟨W, hWS, hWfin, hW⟩ := hclosed S hS
  obtain ⟨V, hVW, hle, hV⟩ := exists_inconsistent_subset_le_hollowStarNumber hWfin hW
  exact ⟨V, hVW.trans hWS, hle.trans_eq ht.symm, hV⟩

/-- For a binary concept class with finite dual Helly number, that number is at most the
hollow star number: the finite bound implies Helly-closedness. -/
private theorem dual_le_hollow_of_lt_top {X : Type*} {H : ConceptClass X Bool}
    (hfin : dualHellyNumber H < ⊤) : dualHellyNumber H ≤ hollowStarNumber H := by
  obtain ⟨_, ⟨k, hk, rfl⟩, -⟩ := sInf_lt_iff.1 hfin
  refine dual_le_hollow_of_closed fun S hS => ?_
  obtain ⟨W, hWS, hWk, hW⟩ := hk S hS
  exact ⟨W, hWS, Set.encard_lt_top_iff.1 (hWk.trans_lt (ENat.natCast_lt_top _)), hW⟩

/-- An all-false sample is realizable by the singleton class: take a fresh point. -/
private theorem singleton_realizable_of_all_false {m : ℕ} {T : LabeledSample ℕ Bool m}
    (hT : ∀ i, (T i).2 = false) :
    Realizable (Set.range fun (t x : ℕ) => decide (x = t)) T := by
  classical
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (Finset.univ.image fun i => (T i).1)
  refine ⟨(fun x => decide (x = n)), Set.mem_range_self n, fun i => ?_⟩
  rw [hT i]
  have hne : (T i).1 ≠ n := by
    intro hcon
    have hmem : (T i).1 ∈ Finset.univ.image fun i => (T i).1 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hcon] at hmem
    have hmem2 := hn hmem
    rw [Finset.mem_range] at hmem2
    exact lt_irrefl _ hmem2
  exact (decide_eq_false hne).symm

/-- The singleton class has a hollow star of length two. -/
private theorem singleton_hollowStar_two :
    IsHollowStar (Set.range fun (t x : ℕ) => decide (x = t)) (![(0, true), (1, true)]) := by
  constructor
  · rintro ⟨c, hc, hagree⟩
    obtain ⟨t, rfl⟩ := hc
    have h00 : (![(0, true), (1, true)] : Fin 2 → ℕ × Bool) 0 = (0, true) := by decide
    have h11 : (![(0, true), (1, true)] : Fin 2 → ℕ × Bool) 1 = (1, true) := by decide
    have h0 := hagree 0
    have h1 := hagree 1
    rw [h00] at h0
    rw [h11] at h1
    change true = decide (0 = t) at h0
    change true = decide (1 = t) at h1
    have ht0 : 0 = t := of_decide_eq_true h0.symm
    have ht1 : 1 = t := of_decide_eq_true h1.symm
    omega
  · intro j
    fin_cases j
    · refine ⟨(fun x => decide (x = 1)), Set.mem_range_self 1, fun i => ?_⟩
      fin_cases i <;> decide
    · refine ⟨(fun x => decide (x = 0)), Set.mem_range_self 0, fun i => ?_⟩
      fin_cases i <;> decide

/-- The singleton class on `ℕ` has no hollow star of length at least three. -/
private theorem singleton_no_hollowStar_of_three_le {k : ℕ} {S : LabeledSample ℕ Bool k}
    (hS : IsHollowStar (Set.range fun (t x : ℕ) => decide (x = t)) S) (hk : 3 ≤ k) : False := by
  by_cases htrue : ∃ i, (S i).2 = true
  · obtain ⟨i, hi⟩ := htrue
    refine hS.1 ⟨_, Set.mem_range_self (S i).1, fun j => ?_⟩
    -- Flipping a third label preserves both examples, and the positive one fixes the singleton.
    obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hk
    obtain ⟨_, ⟨t, rfl⟩, hagree⟩ := hS.2 m
    have hit := hagree i
    rw [Function.update_of_ne hmi.symm, hi] at hit
    have ht : (S i).1 = t := of_decide_eq_true hit.symm
    rw [ht]
    simpa only [Function.update_of_ne hmj.symm] using hagree j
  · exact hS.1 (singleton_realizable_of_all_false fun i =>
      Bool.eq_false_iff.mpr fun hi => htrue ⟨i, hi⟩)

/-- The singleton class on `ℕ` has hollow star number `2`. -/
private theorem singleton_hollowStarNumber :
    hollowStarNumber (Set.range fun (t x : ℕ) => decide (x = t)) = 2 := by
  apply le_antisymm
  · change sSup _ ≤ 2
    refine sSup_le fun b hb => ?_
    obtain ⟨k, hk, rfl⟩ := hb
    obtain ⟨S, hS⟩ := hk
    by_cases hk2 : k ≤ 2
    · have hle : ((k : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr hk2
      simpa using hle
    · exfalso
      have hk3 : 3 ≤ k := by omega
      exact singleton_no_hollowStar_of_three_le hS hk3
  · change (2 : ℕ∞) ≤ sSup _
    refine le_sSup ⟨2, ⟨_, singleton_hollowStar_two⟩, ?_⟩
    norm_cast

/-- The singleton class on `ℕ` has infinite dual Helly number: the all-false
sample is inconsistent, but every finite subset is realizable. -/
private theorem singleton_dualHellyNumber :
    dualHellyNumber (Set.range fun (t x : ℕ) => decide (x = t)) = ⊤ := by
  change sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (ℕ × Bool),
    setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) S = ∅ → ∃ W ⊆ S,
      W.encard ≤ (k : ℕ∞) ∧
        setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) W = ∅}) = ⊤
  have hset : ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (ℕ × Bool),
      setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) S = ∅ → ∃ W ⊆ S,
        W.encard ≤ (k : ℕ∞) ∧
          setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) W = ∅}) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨k, hk, rfl⟩ := hb
    have hSstar : setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t))
        {p : ℕ × Bool | p.2 = false} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro h hh
      obtain ⟨hhH, hhagree⟩ := hh
      obtain ⟨t, rfl⟩ := hhH
      have ht := hhagree (t, false) rfl
      change decide (t = t) = false at ht
      rw [decide_eq_true rfl] at ht
      exact absurd ht (by decide)
    obtain ⟨W, hWS, hWle, hW⟩ := hk _ hSstar
    have hall : ∀ n : ℕ, (n, false) ∈ W := by
      intro n
      by_contra hcon
      have hmem : (fun x => decide (x = n)) ∈
          setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) W := by
        refine ⟨Set.mem_range_self n, fun p hp => ?_⟩
        have hp2 : p.2 = false := hWS hp
        have hne : p.1 ≠ n := by
          intro hcon2
          have hp_eq : p = (n, false) := Prod.ext hcon2 hp2
          apply hcon
          rw [← hp_eq]
          exact hp
        rw [hp2]
        exact decide_eq_false hne
      rw [hW] at hmem
      exact Set.notMem_empty _ hmem
    have hinf : W.Infinite := by
      refine Set.infinite_of_injective_forall_mem ?_ hall
      intro a b hab
      simpa using hab
    rw [Set.Infinite.encard_eq hinf] at hWle
    exact lt_irrefl _ (lt_of_le_of_lt hWle (ENat.natCast_lt_top _))
  rw [hset, sInf_empty]

/-- The parameter constraint imposed by one labelled point: the set of `(L, v)`
pairs consistent with it. -/
private def halfspaceConstraint (n k : ℕ)
    (S : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool k) (i : Fin k) :
    Set ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ) :=
  {p | (S i).2 = decide (p.2 ≤ p.1 (S i).1)}

/-- Evaluation-minus-threshold is linear on parameter space. -/
private theorem isLinearMap_eval_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsLinearMap ℝ
      (fun p : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ => p.1 x - p.2) := by
  refine ⟨fun p q => ?_, fun c p => ?_⟩
  · change ((p.1 + q.1) x - (p.2 + q.2)) = ((p.1 x - p.2) + (q.1 x - q.2))
    rw [LinearMap.add_apply]
    ring
  · change ((c • p.1) x - c • p.2) = c • (p.1 x - p.2)
    rw [LinearMap.smul_apply]
    simp only [smul_eq_mul]
    ring

/-- Each one-point parameter constraint is convex. -/
private theorem convex_halfspaceConstraint (n k : ℕ)
    (S : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool k) (i : Fin k) :
    Convex ℝ (halfspaceConstraint n k S i) := by
  by_cases h : (S i).2 = true
  · have hset : halfspaceConstraint n k S i =
        {p : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ | (0 : ℝ) ≤ p.1 (S i).1 - p.2} := by
      ext p
      simp [halfspaceConstraint, h]
    rw [hset]
    exact convex_halfSpace_ge (isLinearMap_eval_sub n (S i).1) 0
  · have h2 : (S i).2 = false := Bool.eq_false_iff.mpr h
    have hset : halfspaceConstraint n k S i =
        {p : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ | p.1 (S i).1 - p.2 < (0 : ℝ)} := by
      ext p
      simp [halfspaceConstraint, h2]
    rw [hset]
    exact convex_halfSpace_lt (isLinearMap_eval_sub n (S i).1) 0

/-- The parameter space `(E →ₗ[ℝ] ℝ) × ℝ` has dimension `n + 1`. -/
private theorem halfspace_finrank (n : ℕ) :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ) = n + 1 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    have hb := Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rwa [Fintype.card_fin] at hb
  have hDual : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) = n :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := EuclideanSpace ℝ (Fin n))).trans hE
  rw [Module.finrank_prod, hDual, Module.finrank_self]

/-- Every hollow star for halfspaces in `ℝⁿ` has length at most `n + 2`,
by Helly's theorem in the `(n + 1)`-dimensional parameter space. -/
private theorem halfspaces_hollowStar_le {n k : ℕ}
    {S : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool k}
    (hS : IsHollowStar (halfspaces n) S) : k ≤ n + 2 := by
  classical
  by_cases hkk : k ≤ n + 2
  · exact hkk
  · exfalso
    rw [not_le] at hkk
    have hproper : ∀ I : Finset (Fin k), I ⊂ Finset.univ →
        (⋂ i ∈ I, halfspaceConstraint n k S i).Nonempty := by
      intro I hss
      obtain ⟨j, _, hjI⟩ := Finset.exists_of_ssubset hss
      obtain ⟨c, hc, hagree⟩ := hS.2 j
      obtain ⟨L, v, rfl⟩ := hc
      refine ⟨(L, v), ?_⟩
      simp only [Set.mem_iInter]
      intro i hi
      have hne : i ≠ j := ne_of_mem_of_not_mem hi hjI
      have hij := hagree i
      rw [Function.update_of_ne hne] at hij
      exact hij
    have hconvex : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        Convex ℝ (halfspaceConstraint n k S i) :=
      fun i _ => convex_halfspaceConstraint n k S i
    have hfull : ¬ (⋂ i ∈ (Finset.univ : Finset (Fin k)),
        halfspaceConstraint n k S i).Nonempty := by
      intro hne
      obtain ⟨p, hp⟩ := hne
      simp only [Set.mem_iInter] at hp
      apply hS.1
      refine ⟨(fun x => decide (p.2 ≤ p.1 x)), ⟨p.1, p.2, rfl⟩, fun i => ?_⟩
      exact hp i (Finset.mem_univ i)
    have hhelly := Convex.helly_theorem' (F := halfspaceConstraint n k S)
      (s := Finset.univ) hconvex
    have hinter : ∀ I ⊆ (Finset.univ : Finset (Fin k)),
        I.card ≤ Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ) + 1 →
        (⋂ i ∈ I, halfspaceConstraint n k S i).Nonempty := by
      intro I hsub hcard
      rw [halfspace_finrank] at hcard
      have hneI : I ≠ Finset.univ := by
        intro hcon
        rw [hcon, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      exact hproper I (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneI⟩)
    exact hfull (hhelly hinter)

/-- A sample with an explicit separating halfspace is realizable. -/
private theorem realizable_of_separator (n m : ℕ)
    (T : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool m)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (v : ℝ)
    (h : ∀ j, (T j).2 = decide (v ≤ L (T j).1)) : Realizable (halfspaces n) T :=
  ⟨_, ⟨L, v, rfl⟩, h⟩

/-- Coordinate sums of standard basis vectors. -/
private theorem halfspace_sum_single (n : ℕ) (m : Fin n) :
    (∑ j, EuclideanSpace.single m (1 : ℝ) j) = 1 := by
  simp only [PiLp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The separator excluding the `k`-th vertex: sum of coordinates minus
`(n + 1)` times the `k`-th coordinate. -/
private noncomputable def halfspaceExcl (n : ℕ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  (∑ j, EuclideanSpace.projₗ j) - ((n : ℝ) + 1) • EuclideanSpace.projₗ k

/-- The separator excluding the negative-sum vertex: sum of coordinates. -/
private noncomputable def halfspaceSum (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  ∑ j, EuclideanSpace.projₗ j

/-- Values of the excluding separator on vertices. -/
private theorem halfspaceExcl_apply (n : ℕ) (k m : Fin n) :
    halfspaceExcl n k (EuclideanSpace.single m 1) =
      1 - ((n : ℝ) + 1) * (if k = m then (1 : ℝ) else 0) := by
  unfold halfspaceExcl
  rw [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  change (∑ j, EuclideanSpace.single m (1 : ℝ) j) - ((n : ℝ) + 1) •
    EuclideanSpace.single m 1 k = _
  rw [halfspace_sum_single, smul_eq_mul]
  have hsingle : EuclideanSpace.single m (1 : ℝ) k =
      (if k = m then (1 : ℝ) else 0) := by simp
  rw [hsingle]

/-- Values of the excluding separator on the negative-sum vertex. -/
private theorem halfspaceExcl_sum (n : ℕ) (k : Fin n) :
    halfspaceExcl n k (-∑ m, EuclideanSpace.single m (1 : ℝ)) = 1 := by
  rw [map_neg]
  have hsum : halfspaceExcl n k (∑ m, EuclideanSpace.single m (1 : ℝ)) = -1 := by
    rw [map_sum]
    simp only [halfspaceExcl_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [hsum, neg_neg]

/-- Values of the sum separator on vertices. -/
private theorem halfspaceSum_apply (n : ℕ) (m : Fin n) :
    halfspaceSum n (EuclideanSpace.single m 1) = 1 := by
  unfold halfspaceSum
  rw [LinearMap.sum_apply]
  change (∑ j, EuclideanSpace.single m (1 : ℝ) j) = 1
  exact halfspace_sum_single n m

/-- Values of the sum separator on the negative-sum vertex. -/
private theorem halfspaceSum_neg_sum (n : ℕ) :
    halfspaceSum n (-∑ m, EuclideanSpace.single m (1 : ℝ)) = -(n : ℝ) := by
  rw [map_neg]
  have hsum : halfspaceSum n (∑ m, EuclideanSpace.single m (1 : ℝ)) = (n : ℝ) := by
    rw [map_sum]
    simp only [halfspaceSum_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum]

/-- Halfspaces in `ℝⁿ` have a hollow star of length `n + 2`: the vertices
`e₁, …, eₙ, -∑ eᵢ` labelled `true` and the origin labelled `false`. -/
private theorem halfspaces_hollowStar_exists (n : ℕ) :
    ∃ S : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool (n + 2),
      IsHollowStar (halfspaces n) S := by
  classical
  set P : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.snoc (fun j => EuclideanSpace.single j 1)
      (-∑ j, EuclideanSpace.single j (1 : ℝ)) with hP_def
  set S : Fin (n + 2) → EuclideanSpace ℝ (Fin n) × Bool :=
    Fin.snoc (fun j : Fin (n + 1) => (P j, true)) (0, false) with hS_def
  have hS_castSucc : ∀ j : Fin (n + 1), S j.castSucc = (P j, true) := by
    intro j
    rw [hS_def, Fin.snoc_castSucc]
  have hS_last : S (Fin.last (n + 1)) = (0, false) := by
    rw [hS_def, Fin.snoc_last]
  have hP_castSucc : ∀ m : Fin n, P m.castSucc = EuclideanSpace.single m 1 := by
    intro m
    rw [hP_def, Fin.snoc_castSucc]
  have hP_last : P (Fin.last n) = -∑ j, EuclideanSpace.single j (1 : ℝ) := by
    rw [hP_def, Fin.snoc_last]
  refine ⟨S, ?_, ?_⟩
  · rintro ⟨c, hc, hagree⟩
    obtain ⟨L, v, rfl⟩ := hc
    have hLP : ∀ j : Fin (n + 1), v ≤ L (P j) := by
      intro j
      have hj := hagree j.castSucc
      rw [hS_castSucc] at hj
      change true = decide (v ≤ L (P j)) at hj
      exact of_decide_eq_true hj.symm
    have hlast := hagree (Fin.last (n + 1))
    rw [hS_last] at hlast
    change false = decide (v ≤ L 0) at hlast
    have hsum0 : ∑ j : Fin (n + 1), P j = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [hP_castSucc, hP_last]
      exact add_neg_cancel _
    have hle : ∑ _j : Fin (n + 1), v ≤ ∑ j, L (P j) := Finset.sum_le_sum fun j _ => hLP j
    rw [← map_sum, hsum0, map_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hle
    have hv : v ≤ 0 := nonpos_of_mul_nonpos_right hle (by positivity)
    simp [hv] at hlast
  · refine fun i => Fin.lastCases ?_ (fun i' => ?_) i
    · refine realizable_of_separator n _ _ 0 0 (Fin.lastCases ?_ fun j => ?_)
      · rw [Function.update_self, hS_last]
        simp
      · rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, hS_castSucc]
        simp
    · -- A separator that is below `1 / 2` at `P i'` and at no other vertex.
      obtain ⟨L, hL, hL'⟩ : ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ,
          L (P i') < 1 / 2 ∧ ∀ j, j ≠ i' → (1 / 2 : ℝ) ≤ L (P j) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        refine Fin.lastCases ?_ (fun k => ?_) i'
        · refine ⟨halfspaceSum n, ?_, Fin.lastCases (fun h => absurd rfl h) fun m _ => ?_⟩
          · rw [hP_last, halfspaceSum_neg_sum]
            linarith
          · rw [hP_castSucc, halfspaceSum_apply]
            norm_num
        · refine ⟨halfspaceExcl n k, ?_, Fin.lastCases (fun _ => ?_) fun m hm => ?_⟩
          · rw [hP_castSucc, halfspaceExcl_apply, ite_eq_left rfl, mul_one]
            linarith
          · rw [hP_last, halfspaceExcl_sum]
            norm_num
          · rw [hP_castSucc, halfspaceExcl_apply, ite_eq_right fun h : k = m => hm (h ▸ rfl)]
            norm_num
      refine realizable_of_separator n _ _ L (1 / 2) (Fin.lastCases ?_ fun j => ?_)
      · rw [Function.update_of_ne (Fin.castSucc_lt_last i').ne', hS_last]
        simp
      · rcases eq_or_ne j i' with rfl | hj
        · rw [Function.update_self, hS_castSucc]
          simpa using hL
        · rw [Function.update_of_ne fun h => hj (Fin.castSucc_injective _ h), hS_castSucc]
          simpa using hL' j hj

/-- Affine halfspaces in `ℝⁿ` have hollow star number `n + 2`. -/
private theorem halfspaces_hollowStarNumber (n : ℕ) :
    hollowStarNumber (halfspaces n) = ((n + 2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · change sSup _ ≤ _
    refine sSup_le fun b hb => ?_
    obtain ⟨k, hk, rfl⟩ := hb
    obtain ⟨S, hS⟩ := hk
    have hle : k ≤ n + 2 := halfspaces_hollowStar_le hS
    have hle2 : ((k : ℕ) : ℕ∞) ≤ (((n + 2 : ℕ)) : ℕ∞) :=
      ENat.natCast_le_natCast.mpr hle
    simpa using hle2
  · change (((n + 2 : ℕ)) : ℕ∞) ≤ sSup _
    obtain ⟨S, hS⟩ := halfspaces_hollowStar_exists n
    exact le_sSup ⟨n + 2, ⟨S, hS⟩, rfl⟩

/-- The hollow star number is at most the dual Helly number. They are equal if the
dual Helly number is finite or if the class is closed: every inconsistent sample,
finite or infinite, has a finite inconsistent subset.

For the singleton class on `ℕ`, the hollow star number is `2` and the dual Helly
number is infinite. Affine halfspaces in `ℝⁿ`, with closed positive side and with
the zero functional allowed, have hollow star number `n + 2`, including `n = 0`.

Source: O. Bousquet, S. Hanneke, S. Moran and N. Zhivotovskiy,
*Proper Learning, Helly Number, and an Optimal SVM Bound*, COLT 2020,
arXiv:2005.11818, Definitions 2 and 3, Lemma 5 and Examples 1 and 3.

The paper assumes at least three classifiers. The comparison for binary classes with fewer than
three classifiers and the dimension-zero halfspace case are derived here. -/
public theorem hollowStarNumber_le_dualHellyNumber {X : Type*} (H : ConceptClass X Bool) :
    hollowStarNumber H ≤ dualHellyNumber H ∧
      ((dualHellyNumber H < ⊤ ∨ IsHellyClosed H) →
        hollowStarNumber H = dualHellyNumber H) ∧
      (let Hs : ConceptClass ℕ Bool := Set.range (fun t x => decide (x = t))
       hollowStarNumber Hs = 2 ∧ dualHellyNumber Hs = ⊤) ∧
      ∀ n : ℕ, hollowStarNumber (halfspaces n) = n + 2
    := by
  refine ⟨hollow_le_dual H, ?_, ?_, ?_⟩
  · intro h
    rcases h with hfin | hclosed
    · exact le_antisymm (hollow_le_dual H) (dual_le_hollow_of_lt_top hfin)
    · exact le_antisymm (hollow_le_dual H) (dual_le_hollow_of_closed hclosed)
  · exact ⟨singleton_hollowStarNumber, singleton_dualHellyNumber⟩
  · intro n
    rw [halfspaces_hollowStarNumber n]
    norm_cast

end Cslib.MachineLearning.PACLearning

end

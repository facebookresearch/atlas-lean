/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CubicalRandomWalk.Unfolding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Face records of unfolded paths

A path in `ℝⁿ` folds to a path in the unit cube. For a finite sequence `f` of sides of the cube,
`CrossingRecord f` is an open condition on paths in `ℝⁿ` (`isOpen_setOf_crossingRecord`).

* If no two consecutive sides of `f` are equal, `CrossingRecord f` implies that the folded path has
  face record `f` (`CrossingRecord.faceRecord`).
* Conversely, let the folded path have face record `f` and be in the open cube at the times `0` and
  `1`. Then positive rational times separate the entries of `f` (`exists_recordWindows`). If the
  path in `ℝⁿ` also satisfies `CrossesLevels`, that is, between any two positive rational times each
  of its coordinates takes values on both sides of every integer it attains there, then it satisfies
  `CrossingRecord f` (`RecordWindows.crossingRecord`).
* Let the unfolded walk have no integer coordinate at the start and after each of its first `M`
  moves, where `M > 0`, and let the displacements of these moves have absolute value less than one.
  If the folded image of its polygonal path has a face record, that record is the list of the
  crossed sides without its immediate repetitions (`destutter_unfoldedCrossings`).
-/

@[expose] public section

open MeasureTheory Set Topology

namespace WantedExt.Biology.CubicalRandomWalkWanted

variable {n : ℕ}

/-- There are times `q 0 ≤ … ≤ q r` in `[0, 1]` such that the folded path of `y` meets no side of
the cube up to `q 0` and from `q r` on, and, between `q i` and `q (i + 1)`, meets no side other than
`f i`, while the coordinate of `y` that belongs to `f i` takes values below and above some
integer. -/
def CrossingRecord {r : ℕ} (f : Fin r → Fin n × Bool) (y : C(Icc (0 : ℝ) 1, Fin n → ℝ)) : Prop :=
  ∃ q : Fin (r + 1) → Icc (0 : ℝ) 1, Monotone q ∧
    (∀ t ≤ q 0, ∀ s, foldPoint (y t) ∉ sideFace n s) ∧
    (∀ t ≥ q (Fin.last r), ∀ s, foldPoint (y t) ∉ sideFace n s) ∧
    (∀ i : Fin r, ∀ t ∈ Icc (q i.castSucc) (q i.succ), ∀ s ≠ f i,
      foldPoint (y t) ∉ sideFace n s) ∧
    ∀ i : Fin r, ∃ z : ℤ, (∃ t ∈ Icc (q i.castSucc) (q i.succ), y t (f i).1 < z) ∧
      ∃ t ∈ Icc (q i.castSucc) (q i.succ), (z : ℝ) < y t (f i).1

private theorem isClosed_sideFace (s : Fin n × Bool) : IsClosed (sideFace n s) := by
  have hc : Continuous fun u : Cube n => u.1 s.1 := by fun_prop
  exact isClosed_eq hc continuous_const

private theorem isOpen_setOf_notMem_sideFace (p : Fin n × Bool → Prop) :
    IsOpen {u : Cube n | ∀ s, p s → u ∉ sideFace n s} := by
  have : {u : Cube n | ∀ s, p s → u ∉ sideFace n s} = ⋂ s, {u | p s → u ∉ sideFace n s} := by
    ext; simp
  rw [this]
  refine isOpen_iInter_of_finite fun s => ?_
  by_cases hs : p s
  · have : {u : Cube n | p s → u ∉ sideFace n s} = (sideFace n s)ᶜ := by ext; simp [hs]
    rw [this]
    exact (isClosed_sideFace s).isOpen_compl
  · simp [hs]

/-- For every finite sequence `f` of sides, the paths with `CrossingRecord f` form an open set in
the topology of uniform convergence on `[0, 1]`. -/
theorem isOpen_setOf_crossingRecord {r : ℕ} (f : Fin r → Fin n × Bool) :
    IsOpen {y : C(Icc (0 : ℝ) 1, Fin n → ℝ) | CrossingRecord f y} := by
  have hO : ∀ p : Fin n × Bool → Prop,
      IsOpen {x : Fin n → ℝ | ∀ s, p s → foldPoint x ∉ sideFace n s} := fun p =>
    (isOpen_setOf_notMem_sideFace p).preimage continuous_foldPoint
  have hmaps : ∀ (K : Set (Icc (0 : ℝ) 1)) (p : Fin n × Bool → Prop), IsClosed K →
      IsOpen {y : C(Icc (0 : ℝ) 1, Fin n → ℝ) |
        ∀ t ∈ K, ∀ s, p s → foldPoint (y t) ∉ sideFace n s} := fun K p hK =>
    ContinuousMap.isOpen_setOfPred_mapsTo hK.isCompact (hO p)
  have heval : ∀ (t : Icc (0 : ℝ) 1) (k : Fin n),
      Continuous fun y : C(Icc (0 : ℝ) 1, Fin n → ℝ) => y t k := fun t k =>
    (continuous_apply k).comp (continuous_eval_const t)
  simp only [CrossingRecord, ofPred_exists, ofPred_and]
  refine isOpen_iUnion fun q => ?_
  refine isOpen_const.inter (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)))
  · simpa using hmaps (Iic (q 0)) (fun _ => True) isClosed_Iic
  · simpa using hmaps (Ici (q (Fin.last r))) (fun _ => True) isClosed_Ici
  · rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    exact hmaps (Icc (q i.castSucc) (q i.succ)) (fun s => s ≠ f i) isClosed_Icc
  · rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    simp only [ofPred_exists, ofPred_and]
    refine isOpen_iUnion fun z => IsOpen.inter ?_ ?_
    · exact isOpen_iUnion fun t => isOpen_const.inter (isOpen_lt (heval t _) continuous_const)
    · exact isOpen_iUnion fun t => isOpen_const.inter (isOpen_lt continuous_const (heval t _))

private theorem foldPoint_mem_sideFace_iff (x : Fin n → ℝ) (s : Fin n × Bool) :
    foldPoint x ∈ sideFace n s ↔ foldCoordinate (x s.1) = if s.2 then 1 else 0 := Iff.rfl

private theorem foldCoordinate_intCast (z : ℤ) :
    foldCoordinate (z : ℝ) = if decide (Odd z) then 1 else 0 := by
  rw [foldCoordinate_of_mem (j := z) le_rfl (by linarith)]
  by_cases h : Even z
  · simp [h, Int.not_odd_iff_even.2 h]
  · simp [h, Int.not_even_iff_odd.1 h]

/-- A coordinate folds to an end point of the unit interval exactly at the integers. -/
private theorem exists_int_of_foldCoordinate {x : ℝ} {b : Bool}
    (h : foldCoordinate x = if b then 1 else 0) : ∃ z : ℤ, x = z ∧ b = decide (Odd z) := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have h2 := foldCoordinate_of_mem h0 h1.le
  rw [h] at h2
  by_cases hj : Even ⌊x⌋
  · rw [ite_eq_left hj] at h2
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h2
      exact ⟨⌊x⌋, by linarith, by simp [Int.not_odd_iff_even.2 hj]⟩
    · simp only [ite_true] at h2; linarith
  · rw [ite_eq_right hj] at h2
    have hodd := Int.not_even_iff_odd.1 hj
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h2; linarith
    · simp only [ite_true] at h2
      exact ⟨⌊x⌋, by linarith, by simp [hodd]⟩

/-- If a path `y` in `ℝⁿ` has `CrossingRecord f` and no two consecutive sides of `f` are equal, then
`f` is the face record of the folded path of `y`. -/
theorem CrossingRecord.faceRecord {r : ℕ} {f : Fin r → Fin n × Bool}
    {y : C(Icc (0 : ℝ) 1, Fin n → ℝ)} (hy : CrossingRecord f y)
    (hf : ∀ i j : Fin r, (i : ℕ) + 1 = j → f i ≠ f j) :
    FaceRecord 1 (fun s u => u ∈ sideFace n s) (fun t => foldPoint (y t)) r f := by
  obtain ⟨q, hq, h0, h1, h2, h3⟩ := hy
  have hcont : Continuous fun t => foldPoint (y t) := continuous_foldPoint.comp y.continuous
  have hhit : ∀ i : Fin r, ∃ t ∈ Icc (q i.castSucc) (q i.succ),
      foldPoint (y t) ∈ sideFace n (f i) := by
    intro i
    obtain ⟨z, ⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩ := h3 i
    have hc : Continuous fun t => y t (f i).1 := (continuous_apply _).comp y.continuous
    obtain ⟨t, ht, htz⟩ : ∃ t ∈ uIcc a b, y t (f i).1 = z :=
      intermediate_value_uIcc hc.continuousOn (mem_uIcc.2 (Or.inl ⟨haz.le, hbz.le⟩))
    have ht' : t ∈ Icc (q i.castSucc) (q i.succ) := (ordConnected_Icc.uIcc_subset ha hb) ht
    have hside : foldPoint (y t) ∈ sideFace n ((f i).1, decide (Odd z)) := by
      rw [foldPoint_mem_sideFace_iff, htz, foldCoordinate_intCast]
    refine ⟨t, ht', ?_⟩
    by_contra hne
    exact h2 i t ht' _ (fun h => hne (h ▸ hside)) hside
  have hleast : ∀ i : Fin r, ∃ t, IsLeast {t | t ∈ Icc (q i.castSucc) (q i.succ) ∧
      foldPoint (y t) ∈ sideFace n (f i)} t := fun i =>
    (isClosed_Icc.inter ((isClosed_sideFace (f i)).preimage hcont)).isCompact.exists_isLeast
      (hhit i)
  choose τ hτ using hleast
  have hcons : ∀ i j : Fin r, (i : ℕ) + 1 = j → τ i < τ j := fun i j hij => by
    have hs : i.succ = j.castSucc := Fin.ext (by simpa using hij)
    have hle : τ i ≤ τ j := (hτ i).1.1.2.trans (hs ▸ (hτ j).1.1.1)
    refine lt_of_le_of_ne hle fun heq => ?_
    exact h2 j (τ j) (hτ j).1.1 (f i) (hf i j hij) (heq ▸ (hτ i).1.2)
  refine ⟨τ, ?_, fun i => (hτ i).1.2, hf, fun t a hat => ?_⟩
  · rcases r with _ | r
    · exact fun i => i.elim0
    · exact Fin.strictMono_iff_lt_succ.2 fun i => hcons i.castSucc i.succ (by simp)
  · have hq0 : q 0 < t := lt_of_not_ge fun h => h0 t h a hat
    have hq1 : t < q (Fin.last r) := lt_of_not_ge fun h => h1 t h a hat
    obtain ⟨i, hi0, hi1⟩ : ∃ i : Fin r, q i.castSucc ≤ t ∧ t < q i.succ := by
      by_contra hcon
      push Not at hcon
      have : ∀ i : Fin (r + 1), q i ≤ t := fun i => by
        induction i using Fin.induction with
        | zero => exact hq0.le
        | succ i ih => exact hcon i ih
      exact absurd (this (Fin.last r)) (not_le.2 hq1)
    have ha : a = f i := by
      by_contra hne
      exact h2 i t ⟨hi0, hi1.le⟩ a hne hat
    refine ⟨i, (hτ i).2 ⟨⟨hi0, hi1.le⟩, ha ▸ hat⟩, ha, fun j hj => ?_⟩
    by_contra hlt
    have hij : i.succ ≤ j.castSucc := Fin.le_def.2 (by
      have := Fin.lt_def.1 (not_le.1 hlt)
      simpa using this)
    exact absurd (((hq hij).trans (hτ j).1.1.1).trans hj) (not_le.2 hi1)

/-- The times `q` separate the entries of the sequence `f` of sides for the path `ρ` in the unit
cube: `ρ` meets no side face up to `q 0` and from `q r` on, and, between `q i` and `q (i + 1)`, it
meets the side face `f i` and no other side. -/
def RecordWindows {r : ℕ} (f : Fin r → Fin n × Bool) (q : Fin (r + 1) → Icc (0 : ℝ) 1)
    (ρ : C(Icc (0 : ℝ) 1, Cube n)) : Prop :=
  (∀ t ≤ q 0, ∀ s, ρ t ∉ sideFace n s) ∧
    (∀ t ≥ q (Fin.last r), ∀ s, ρ t ∉ sideFace n s) ∧
    (∀ i : Fin r, ∀ t ∈ Icc (q i.castSucc) (q i.succ), ∀ s ≠ f i, ρ t ∉ sideFace n s) ∧
    ∀ i : Fin r, ∃ t ∈ Icc (q i.castSucc) (q i.succ), ρ t ∈ sideFace n (f i)

/-- For fixed sides `f` and times `q`, the paths in the unit cube with `RecordWindows f q` form a
Borel set for the topology of uniform convergence. -/
theorem measurableSet_setOf_recordWindows {r : ℕ} (f : Fin r → Fin n × Bool)
    (q : Fin (r + 1) → Icc (0 : ℝ) 1) :
    MeasurableSet[borel _] {ρ : C(Icc (0 : ℝ) 1, Cube n) | RecordWindows f q ρ} := by
  borelize C(Icc (0 : ℝ) 1, Cube n)
  have hmaps : ∀ (K : Set (Icc (0 : ℝ) 1)) (p : Fin n × Bool → Prop), IsClosed K →
      IsOpen {ρ : C(Icc (0 : ℝ) 1, Cube n) | ∀ t ∈ K, ∀ s, p s → ρ t ∉ sideFace n s} :=
    fun K p hK => ContinuousMap.isOpen_setOfPred_mapsTo hK.isCompact
      (isOpen_setOf_notMem_sideFace p)
  simp only [RecordWindows, ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · have := hmaps (Iic (q 0)) (fun _ => True) isClosed_Iic
    simpa using this.measurableSet
  · have := hmaps (Ici (q (Fin.last r))) (fun _ => True) isClosed_Ici
    simpa using this.measurableSet
  · rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact (hmaps (Icc (q i.castSucc) (q i.succ)) (fun s => s ≠ f i) isClosed_Icc).measurableSet
  · rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    convert (hmaps (Icc (q i.castSucc) (q i.succ)) (fun s => s = f i)
      isClosed_Icc).measurableSet.compl using 1
    ext ρ
    constructor
    · rintro ⟨t, ht, hts⟩ hcon
      exact hcon t ht _ rfl hts
    · intro hcon
      by_contra hne
      exact hcon fun t ht s hs hts => hne ⟨t, ht, hs ▸ hts⟩

/-- The rational times of the unit interval. -/
def ratTimes : Set (Icc (0 : ℝ) 1) := {t | ∃ p : ℚ, (t : ℝ) = p}

/-- If a path in the unit cube has face record `f` and is in the open cube at the times `0` and `1`,
then there are positive rational times `q 0 < … < q r` that separate the entries of `f` in the sense
of `RecordWindows`. -/
theorem exists_recordWindows {r : ℕ} {f : Fin r → Fin n × Bool} {ρ : C(Icc (0 : ℝ) 1, Cube n)}
    (h : FaceRecord 1 (fun s u => u ∈ sideFace n s) ρ r f)
    (h0 : ρ ⟨0, le_rfl, zero_le_one⟩ ∈ cubeInterior n)
    (h1 : ρ ⟨1, zero_le_one, le_rfl⟩ ∈ cubeInterior n) :
    ∃ q : Fin (r + 1) → Icc (0 : ℝ) 1, StrictMono q ∧ (∀ i, 0 < (q i : ℝ)) ∧
      (∀ i, q i ∈ ratTimes) ∧ RecordWindows f q ρ := by
  obtain ⟨τ, hτ, hτf, hf, hlast⟩ := h
  set o : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩ with ho
  set e : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩ with he
  have hoe : o < e := Subtype.coe_lt_coe.1 (by norm_num [ho, he])
  have hint : ∀ u ∈ cubeInterior n, ∀ s, u ∉ sideFace n s := fun u hu s hs => by
    have h2 := hu s.1
    change u.1 s.1 = if s.2 then 1 else 0 at hs
    split_ifs at hs <;> linarith [h2.1, h2.2]
  have hrat : ∀ a b : Icc (0 : ℝ) 1, a < b → ∃ q ∈ ratTimes, a < q ∧ q < b := fun a b hab => by
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (Subtype.coe_lt_coe.2 hab)
    exact ⟨⟨p, a.2.1.trans hp1.le, hp2.le.trans b.2.2⟩, ⟨p, rfl⟩, hp1, hp2⟩
  -- A rational time just before the `i`-th entry, after which no face is met until that entry.
  have key : ∀ i : Fin (r + 1), ∃ q ∈ ratTimes, 0 < (q : ℝ) ∧
      (∀ j : Fin r, (j : ℕ) + 1 = i → τ j < q) ∧ (∀ j : Fin r, (j : ℕ) = i → q < τ j) ∧
      ∀ t, q ≤ t → (∀ j : Fin r, (j : ℕ) = i → t < τ j) → ∀ s, ρ t ∉ sideFace n s := by
    intro i
    -- the right end of the window
    obtain ⟨R, hR0, hR1, hR2, hR3⟩ : ∃ R : Icc (0 : ℝ) 1, o < R ∧
        (∀ j : Fin r, (j : ℕ) + 1 = i → τ j < R) ∧ (∀ j : Fin r, (j : ℕ) = i → R = τ j) ∧
        ((∀ j : Fin r, (j : ℕ) ≠ i) → R = e) := by
      by_cases hi : (i : ℕ) < r
      · refine ⟨τ ⟨i, hi⟩, ?_, fun j hj => hτ (Fin.lt_def.2 (by simp; omega)),
          fun j hj => by congr 1; exact Fin.ext hj.symm, fun hcon => absurd rfl (hcon ⟨i, hi⟩)⟩
        refine lt_of_le_of_ne (Subtype.coe_le_coe.1 (τ ⟨i, hi⟩).2.1) fun heq => ?_
        exact hint _ h0 _ (heq ▸ hτf ⟨i, hi⟩)
      · refine ⟨e, hoe, fun j _ => ?_, fun j hj => absurd j.2 (by omega), fun _ => rfl⟩
        refine lt_of_le_of_ne (Subtype.coe_le_coe.1 (τ j).2.2) fun heq => ?_
        exact hint _ h1 _ (heq ▸ hτf j)
    -- the previous side is not met near `R`
    obtain ⟨l, hl, hlR⟩ : ∃ l < R, ∀ t, l < t → t ≤ R → ∀ j : Fin r, (j : ℕ) + 1 = i →
        ρ t ∉ sideFace n (f j) := by
      by_cases hi : ∃ j : Fin r, (j : ℕ) + 1 = i
      · obtain ⟨j, hj⟩ := hi
        have hRj : ρ R ∉ sideFace n (f j) := by
          by_cases hi' : (i : ℕ) < r
          · intro hcon
            obtain ⟨i', h2, h3, h4⟩ := hlast R _ hcon
            have h5 := hR2 ⟨i, hi'⟩ rfl
            have h6 := h4 ⟨i, hi'⟩ h5.ge
            rw [h5] at h2
            have h7 : i' = ⟨i, hi'⟩ := le_antisymm (hτ.le_iff_le.1 h2) h6
            exact hf j ⟨i, hi'⟩ hj (h7 ▸ h3)
          · rw [hR3 fun j hj => by have := j.2; omega]
            exact hint _ h1 _
        have hopen : {t | ρ t ∉ sideFace n (f j)} ∈ 𝓝 R :=
          ((isClosed_sideFace (f j)).isOpen_compl.preimage ρ.continuous).mem_nhds hRj
        obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hopen ⟨o, hR0⟩
        refine ⟨l, hl, fun t h2 h3 j' hj' => ?_⟩
        have : j' = j := Fin.ext (by omega)
        subst this
        exact hsub ⟨h2, h3⟩
      · exact ⟨o, hR0, fun _ _ _ j hj => absurd ⟨j, hj⟩ hi⟩
    -- the left end of the window
    obtain ⟨L, hL0, hL1, hL2⟩ : ∃ L < R, o ≤ L ∧ ∀ j : Fin r, (j : ℕ) + 1 = i → τ j ≤ L := by
      by_cases hi : ∃ j : Fin r, (j : ℕ) + 1 = i
      · obtain ⟨j, hj⟩ := hi
        refine ⟨τ j, hR1 j hj, Subtype.coe_le_coe.1 (τ j).2.1, fun j' hj' => ?_⟩
        rw [show j' = j from Fin.ext (by omega)]
      · exact ⟨o, hR0, le_rfl, fun j hj => absurd ⟨j, hj⟩ hi⟩
    obtain ⟨q, hq, hq1, hq2⟩ := hrat (max l L) R (max_lt hl hL0)
    have hqL : L < q := (le_max_right _ _).trans_lt hq1
    refine ⟨q, hq, Subtype.coe_lt_coe.2 (hL1.trans_lt hqL), fun j hj => (hL2 j hj).trans_lt hqL,
      fun j hj => hR2 j hj ▸ hq2, fun t hqt htR s hs => ?_⟩
    obtain ⟨i', h2, h3, h4⟩ := hlast t s hs
    have h5 : (i' : ℕ) < i := by
      by_contra hcon
      by_cases hi : (i : ℕ) < r
      · have h6 := htR ⟨i, hi⟩ rfl
        have h7 : τ ⟨i, hi⟩ ≤ τ i' := hτ.monotone (Fin.le_def.2 (by simp; omega))
        exact absurd (h7.trans h2) (not_le.2 h6)
      · have := i'.2; omega
    have h6 : (i' : ℕ) + 1 = i := by
      have hj : (i : ℕ) - 1 < r := by have := i.2; omega
      have h7 := h4 ⟨i - 1, hj⟩ ((hL2 ⟨i - 1, hj⟩ (by simp; omega)).trans (hqL.le.trans hqt))
      have h8 := Fin.le_def.1 h7
      simp only at h8
      omega
    have htR' : t ≤ R := by
      by_cases hi : (i : ℕ) < r
      · rw [hR2 ⟨i, hi⟩ rfl]; exact (htR ⟨i, hi⟩ rfl).le
      · rw [hR3 fun j hj => by have := j.2; omega]
        exact Subtype.coe_le_coe.1 t.2.2
    exact hlR t (((le_max_left _ _).trans_lt hq1).trans_le hqt) htR' i' h6 (h3 ▸ hs)
  choose q hq hq0 hqL hqR hqn using key
  have hqs : ∀ i : Fin r, q i.castSucc < τ i ∧ τ i < q i.succ := fun i =>
    ⟨hqR _ i (by simp), hqL _ i (by simp)⟩
  refine ⟨q, ?_, hq0, hq, fun t ht s hs => ?_, fun t ht s hs => ?_, fun i t ht s hne hs => ?_,
    fun i => ⟨τ i, ⟨(hqs i).1.le, (hqs i).2.le⟩, hτf i⟩⟩
  · exact Fin.strictMono_iff_lt_succ.2 fun i => (hqs i).1.trans (hqs i).2
  · obtain ⟨i', h2, -, -⟩ := hlast t s hs
    have hr : 0 < r := i'.pos
    have h3 : t < τ ⟨0, hr⟩ := ht.trans_lt (hqR 0 ⟨0, hr⟩ rfl)
    exact absurd ((hτ.monotone (Fin.le_def.2 (Nat.zero_le _))).trans h2) (not_le.2 h3)
  · exact hqn (Fin.last r) t ht (fun j hj => absurd j.2 (by simp at hj; omega)) s hs
  · obtain ⟨i', h2, h3, h4⟩ := hlast t s hs
    have h5 : τ i ≤ t := by
      by_contra hcon
      refine hqn i.castSucc t ht.1 (fun j hj => ?_) s hs
      rw [show j = i from Fin.ext (by simpa using hj)]
      exact not_le.1 hcon
    have h6 : i ≤ i' := h4 i h5
    have h7 : i' ≤ i := by
      by_contra hcon
      have h8 : (i : ℕ) + 1 ≤ i' := Fin.lt_def.1 (not_le.1 hcon)
      have h9 : (i : ℕ) + 1 < r := h8.trans_lt i'.2
      have h10 := hqR i.succ ⟨i + 1, h9⟩ (by simp)
      have h11 : τ ⟨i + 1, h9⟩ ≤ τ i' := hτ.monotone (Fin.le_def.2 h8)
      exact absurd ((h11.trans h2).trans ht.2) (not_le.2 h10)
    exact hne (h3.trans (by rw [le_antisymm h7 h6]))

/-- On every interval between two rational times `p < q` with `0 < p`, ends included, every
coordinate of the path takes values below and above each integer that it attains there. -/
def CrossesLevels (y : C(Icc (0 : ℝ) 1, Fin n → ℝ)) : Prop :=
  ∀ p ∈ ratTimes, ∀ q ∈ ratTimes, 0 < (p : ℝ) → p < q → ∀ (k : Fin n) (z : ℤ),
    (∃ t ∈ Icc p q, y t k = z) → (∃ t ∈ Icc p q, y t k < z) ∧ ∃ t ∈ Icc p q, (z : ℝ) < y t k

/-- Let `y` be a path in `ℝⁿ` with `CrossesLevels`, and let `q 0 < … < q r` be positive rational
times that separate the entries of `f` for the folded path of `y`, in the sense of `RecordWindows`.
Then `y` has `CrossingRecord f`. -/
theorem RecordWindows.crossingRecord {r : ℕ} {f : Fin r → Fin n × Bool}
    {q : Fin (r + 1) → Icc (0 : ℝ) 1} {y : C(Icc (0 : ℝ) 1, Fin n → ℝ)}
    (hy : CrossesLevels y) (hq : StrictMono q) (hq0 : ∀ i, 0 < (q i : ℝ))
    (hqr : ∀ i, q i ∈ ratTimes)
    (h : RecordWindows f q ((⟨foldPoint, continuous_foldPoint⟩ : C(_, _)).comp y)) :
    CrossingRecord f y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨q, hq.monotone, h1, h2, h3, fun i => ?_⟩
  obtain ⟨t, ht, hts⟩ := h4 i
  obtain ⟨z, hz, -⟩ := exists_int_of_foldCoordinate ((foldPoint_mem_sideFace_iff _ _).1 hts)
  exact ⟨z, hy _ (hqr _) _ (hqr _) (hq0 _) (hq (Fin.castSucc_lt_succ)) (f i).1 z ⟨t, ht, hz⟩⟩

/-- The position of the unfolded walk after `j + 1` moves is its position after `j` moves, moved by
the next move. -/
theorem unfoldedPosition_succ (x : Fin n → ℝ) (a : ℕ → Fin n × ℝ) (j : ℕ) :
    unfoldedPosition (j + 1) x (fun i => a i) =
      movePoint (unfoldedPosition j x fun i => a i) (a j) := by
  induction j generalizing x a with
  | zero => rfl
  | succ j ih => exact ih (movePoint x (a 0)) fun i => a (i + 1)

private theorem unfoldedCrossings_succ (x : Fin n → ℝ) (a : ℕ → Fin n × ℝ) (j : ℕ) :
    unfoldedCrossings (j + 1) x (fun i => a i) =
      unfoldedCrossings j x (fun i => a i) ++
        (crossedSide (unfoldedPosition j x fun i => a i) (a j)).toList := by
  induction j generalizing x a with
  | zero => simp [unfoldedCrossings, unfoldedPosition]
  | succ j ih =>
    have h := ih (movePoint x (a 0)) fun i => a (i + 1)
    rw [unfoldedCrossings]
    refine (congrArg ((crossedSide x (a 0)).toList ++ ·) h).trans ?_
    rw [← List.append_assoc]
    rfl

/-- During one move by less than one, with no integer coordinate before and after it, the folded
straight path meets a side of the cube only when the move crosses an integer level, exactly once,
and then on the crossed side. -/
private theorem sides_met_in_move {p : Fin n → ℝ} {a : Fin n × ℝ} (hp : ∀ k, ∀ z : ℤ, p k ≠ z)
    (hp' : ∀ k, ∀ z : ℤ, movePoint p a k ≠ z) (hsmall : |a.2| < 1) :
    (crossedSide p a = none → ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s,
      foldPoint (fun k => (1 - θ) * p k + θ * movePoint p a k) ∉ sideFace n s) ∧
    ∀ s, crossedSide p a = some s → ∃ θ ∈ Icc (0 : ℝ) 1,
      foldPoint (fun k => (1 - θ) * p k + θ * movePoint p a k) ∈ sideFace n s ∧
      ∀ θ' ∈ Icc (0 : ℝ) 1, ∀ s',
        foldPoint (fun k => (1 - θ') * p k + θ' * movePoint p a k) ∈ sideFace n s' →
          θ' = θ ∧ s' = s := by
  obtain ⟨k, δ⟩ := a
  have hcoord : ∀ θ, (1 - θ) * p k + θ * movePoint p (k, δ) k = p k + θ * δ := fun θ => by
    rw [movePoint, Function.update_self]; ring
  have hother : ∀ θ, ∀ k' ≠ k, (1 - θ) * p k' + θ * movePoint p (k, δ) k' = p k' :=
    fun θ k' hk' => by
      rw [movePoint, Function.update_of_ne hk']; ring
  have hw : ∀ z : ℤ, p k + δ ≠ z := fun z => by
    have := hp' k z
    rwa [movePoint, Function.update_self] at this
  -- a side met at time `θ` is met in the moving coordinate, at an integer level
  have hmeet : ∀ θ s', foldPoint (fun k' => (1 - θ) * p k' + θ * movePoint p (k, δ) k') ∈
      sideFace n s' → ∃ z : ℤ, p k + θ * δ = z ∧ s' = (k, decide (Odd z)) := by
    rintro θ ⟨k', b⟩ hs
    obtain ⟨z, hz, hb⟩ := exists_int_of_foldCoordinate ((foldPoint_mem_sideFace_iff _ _).1 hs)
    dsimp only at hz hb
    by_cases hk' : k' = k
    · subst hk'
      rw [hcoord] at hz
      exact ⟨z, hz, by rw [hb]⟩
    · rw [hother θ k' hk'] at hz
      exact absurd hz (hp k' z)
  have hu0 := lt_of_le_of_ne (Int.floor_le (p k)) (Ne.symm (hp k _))
  have hu1 := Int.lt_floor_add_one (p k)
  have hw0 := lt_of_le_of_ne (Int.floor_le (p k + δ)) (Ne.symm (hw _))
  have hw1 := Int.lt_floor_add_one (p k + δ)
  obtain ⟨hδ0, hδ1⟩ := abs_lt.1 hsmall
  simp only at hδ0 hδ1
  have hlo : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ L, L < p k → L < p k + δ → L < p k + θ * δ := by
    rintro θ ⟨h0, h1⟩ L h2 h3
    rcases le_total 0 δ with h | h
    · nlinarith [mul_nonneg h0 h]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h)]
  have hhi : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ L, p k < L → p k + δ < L → p k + θ * δ < L := by
    rintro θ ⟨h0, h1⟩ L h2 h3
    rcases le_total 0 δ with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) h]
    · nlinarith [mul_nonneg h0 (neg_nonneg.2 h)]
  unfold crossedSide
  simp only
  refine ⟨fun hnone θ hθ s hs => ?_, fun s hsome => ?_⟩
  · have heq : ⌊p k + δ⌋ = ⌊p k⌋ := by
      by_contra hne
      rw [ite_eq_right hne] at hnone
      exact absurd hnone (by simp)
    obtain ⟨z, hz, -⟩ := hmeet θ s hs
    rw [heq] at hw0 hw1
    have h1 : (⌊p k⌋ : ℝ) < z := by rw [← hz]; exact hlo θ hθ _ hu0 hw0
    have h2 : (z : ℝ) < ⌊p k⌋ + 1 := by rw [← hz]; exact hhi θ hθ _ hu1 hw1
    have h3 : ⌊p k⌋ < z := by exact_mod_cast h1
    have h4 : z < ⌊p k⌋ + 1 := by exact_mod_cast h2
    omega
  · have hne : ⌊p k + δ⌋ ≠ ⌊p k⌋ := by
      intro heq
      rw [ite_eq_left heq] at hsome
      exact absurd hsome (by simp)
    rw [ite_eq_right hne] at hsome
    have hs := (Option.some.inj hsome).symm
    set m := max ⌊p k⌋ ⌊p k + δ⌋ with hm
    have hδne : δ ≠ 0 := fun h => hne (by rw [h, add_zero])
    have hbetween : (p k < m ∧ (m : ℝ) < p k + δ) ∨ (p k + δ < m ∧ (m : ℝ) < p k) := by
      rcases lt_or_gt_of_ne hne with h | h
      · right
        rw [hm, max_eq_left h.le]
        have : ((⌊p k + δ⌋ : ℝ) + 1) ≤ ⌊p k⌋ := by exact_mod_cast h
        exact ⟨by linarith, hu0⟩
      · left
        rw [hm, max_eq_right h.le]
        have : ((⌊p k⌋ : ℝ) + 1) ≤ ⌊p k + δ⌋ := by exact_mod_cast h
        exact ⟨by linarith, hw0⟩
    have hθ : p k + (m - p k) / δ * δ = m := by field_simp; ring
    refine ⟨(m - p k) / δ, ?_, ?_, fun θ' hθ' s' hs' => ?_⟩
    · rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : 0 < δ := by linarith
        exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
      · have : δ < 0 := by linarith
        exact ⟨div_nonneg_of_nonpos (by linarith) this.le,
          (div_le_one_of_neg this).2 (by linarith)⟩
    · rw [hs, foldPoint_mem_sideFace_iff]
      dsimp only
      rw [hcoord, hθ, foldCoordinate_intCast]
    · obtain ⟨z, hz, hsz⟩ := hmeet θ' s' hs'
      have hzm : z = m := by
        have h1 : |(z : ℝ) - m| < 1 := by
          have h3 : (m : ℝ) - 1 < z := by
            rw [← hz]
            rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact hlo θ' hθ' _ (by linarith) (by linarith)
          have h4 : (z : ℝ) < m + 1 := by
            rw [← hz]
            rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact hhi θ' hθ' _ (by linarith) (by linarith)
          rw [abs_lt]
          constructor <;> linarith
        have h2 : |z - m| < 1 := by exact_mod_cast h1
        have h3 := Int.abs_lt_one_iff.1 h2
        omega
      subst hzm
      refine ⟨?_, by rw [hsz, hs]⟩
      have h1 : θ' * δ = (m - p k) / δ * δ := by linarith
      exact mul_right_cancel₀ hδne h1

/-- Let `M > 0`, and let the unfolded walk from `x` have no integer coordinate at the start and
after each of its first `M` moves, whose displacements all have absolute value less than one. Let
`y` be the path on `[0, 1]` that is at the position of the walk after `j` moves at the time `j / M`,
for `j ≤ M`, and is linear in between. If the folded path of `y` has face record `f`, then `f` is
the list of the sides crossed in the first `M` moves without its immediate repetitions. -/
theorem destutter_unfoldedCrossings {M : ℕ} (hM : 0 < M) (x : Fin n → ℝ)
    (a : ℕ → Fin n × ℝ)
    (hint : ∀ j ≤ M, ∀ k, ∀ z : ℤ, unfoldedPosition j x (fun i => a i) k ≠ z)
    (hsmall : ∀ j < M, |(a j).2| < 1)
    (y : C(Icc (0 : ℝ) 1, Fin n → ℝ))
    (hy : ∀ j < M, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) * M = j + θ → ∀ k,
      y t k = (1 - θ) * unfoldedPosition j x (fun i => a i) k +
        θ * unfoldedPosition (j + 1) x (fun i => a i) k)
    {r : ℕ} {f : Fin r → Fin n × Bool}
    (h : FaceRecord 1 (fun s u => u ∈ sideFace n s) (fun t => foldPoint (y t)) r f) :
    (unfoldedCrossings M x fun i => a i).destutter (· ≠ ·) = List.ofFn f := by
  obtain ⟨τ, hτ, hτf, hf, hlast⟩ := h
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set P : ℕ → Fin n → ℝ := fun j => unfoldedPosition j x fun i => a i with hP
  have hyt : ∀ j < M, ∀ t : Icc (0 : ℝ) 1, (j : ℝ) ≤ t * M → (t : ℝ) * M ≤ j + 1 →
      y t = fun k => (1 - ((t : ℝ) * M - j)) * P j k +
        ((t : ℝ) * M - j) * movePoint (P j) (a j) k := by
    intro j hj t h1 h2
    funext k
    rw [hy j hj ((t : ℝ) * M - j) ⟨by linarith, by linarith⟩ t (by ring) k, unfoldedPosition_succ]
  have main : ∀ j ≤ M, ∃ i ≤ r, (∀ i' : Fin r, (i' : ℕ) < i → (τ i' : ℝ) * M ≤ j) ∧
      (∀ i' : Fin r, i ≤ (i' : ℕ) → (j : ℝ) < τ i' * M) ∧
      (unfoldedCrossings j x fun i => a i).destutter (· ≠ ·) = (List.ofFn f).take i := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, Nat.zero_le _, fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun i' _ => ?_, by
        simp [unfoldedCrossings]⟩
      rw [Nat.cast_zero]
      refine mul_pos (lt_of_le_of_ne (τ i').2.1 fun h0 => ?_) hMR
      have h1 := hyt 0 hM (τ i') (by rw [← h0]; simp) (by rw [← h0]; simp)
      have h2 := hτf i'
      simp only at h2
      rw [h1] at h2
      obtain ⟨z, hz, -⟩ := exists_int_of_foldCoordinate ((foldPoint_mem_sideFace_iff _ _).1 h2)
      rw [← h0] at hz
      simp only [zero_mul, Nat.cast_zero, sub_zero, one_mul, add_zero] at hz
      exact hint 0 hM.le _ z hz
    | succ j ih =>
      intro hj
      obtain ⟨i, hir, hi1, hi2, hi3⟩ := ih (by omega)
      have hjM : j < M := hj
      obtain ⟨hnone, hsome⟩ := sides_met_in_move (hint j (by omega))
        (fun k z => by rw [← unfoldedPosition_succ]; exact hint (j + 1) hj k z) (hsmall j hjM)
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [unfoldedCrossings_succ]
      rcases hc : crossedSide (unfoldedPosition j x fun i => a i) (a j) with _ | s
      · -- no level is crossed, so no entry of the record falls in this move
        refine ⟨i, hir, fun i' hi' => ?_, fun i' hi' => ?_, by simpa using hi3⟩
        · rw [hcast]; linarith [hi1 i' hi']
        · rw [hcast]
          by_contra hcon
          have h1 := hi2 i' hi'
          have h2 := hτf i'
          simp only at h2
          rw [hyt j hjM (τ i') h1.le (not_lt.1 hcon)] at h2
          exact hnone hc _ ⟨by linarith, by linarith [not_lt.1 hcon]⟩ _ h2
      · -- one level is crossed, at time `t`, and the record at that time ends with the side `s`
        obtain ⟨θ, hθ, hθs, hθu⟩ := hsome s hc
        set t : Icc (0 : ℝ) 1 := ⟨(j + θ) / M, by have := hθ.1; positivity, by
          rw [div_le_one hMR]
          have : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
          linarith [hθ.2]⟩ with ht
        have htM : (t : ℝ) * M = j + θ := by rw [ht]; field_simp
        have hyθ := hyt j hjM t (by linarith [hθ.1]) (by linarith [hθ.2])
        have hhit : foldPoint (y t) ∈ sideFace n s := by
          rw [hyθ, htM, add_sub_cancel_left]; exact hθs
        obtain ⟨i₁, h1, h2, h3⟩ := hlast t s hhit
        -- entries of the record inside this move occur at time `t`
        have honly : ∀ i' : Fin r, (j : ℝ) < τ i' * M → (τ i' : ℝ) * M ≤ j + 1 → τ i' = t := by
          intro i' h4 h5
          have h6 := hτf i'
          simp only at h6
          rw [hyt j hjM (τ i') h4.le h5] at h6
          have h7 := (hθu _ ⟨by linarith, by linarith⟩ _ h6).1
          apply Subtype.ext
          have : (τ i' : ℝ) * M = t * M := by rw [htM]; linarith
          exact mul_right_cancel₀ hMR.ne' this
        have h1M : (τ i₁ : ℝ) * M ≤ j + θ := by
          rw [← htM]; exact mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 h1) hMR.le
        have hbefore : ∀ i' : Fin r, (i' : ℕ) < i₁ + 1 → (τ i' : ℝ) * M ≤ ((j + 1 : ℕ) : ℝ) :=
          fun i' hi' => by
            have h4 : τ i' ≤ τ i₁ := hτ.monotone (Fin.le_def.2 (by omega))
            have h5 := mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 h4) hMR.le
            rw [hcast]; linarith [hθ.2]
        have hafter : ∀ i' : Fin r, (i₁ : ℕ) + 1 ≤ i' → ((j + 1 : ℕ) : ℝ) < τ i' * M :=
          fun i' hi' => by
            have h4 : t < τ i' := by
              by_contra hcon
              have := Fin.le_def.1 (h3 i' (not_lt.1 hcon))
              omega
            have h5 : (t : ℝ) * M < τ i' * M :=
              mul_lt_mul_of_pos_right (Subtype.coe_lt_coe.2 h4) hMR
            rw [hcast]
            by_contra hcon
            exact h4.ne' (honly i' (by linarith [hθ.1]) (not_lt.1 hcon))
        refine ⟨i₁ + 1, i₁.2, hbefore, hafter, ?_⟩
        have hget : (List.ofFn f)[(i₁ : ℕ)]? = some s := by simp [h2]
        by_cases hold : (τ i₁ : ℝ) * M ≤ j
        · -- the side repeats the last entry
          have hi : i = i₁ + 1 := by
            have h4 : (i₁ : ℕ) < i := by
              by_contra hcon
              exact absurd (hi2 i₁ (not_lt.1 hcon)) (not_lt.2 hold)
            by_contra hne
            have h5 : (i₁ : ℕ) + 1 < r := by omega
            have h6 := hi1 ⟨i₁ + 1, h5⟩ (by simp; omega)
            have h7 := hafter ⟨i₁ + 1, h5⟩ le_rfl
            rw [hcast] at h7
            linarith
          rw [Option.toList_some, destutter_append_singleton, hi3, hi, ite_eq_left]
          rw [List.getLast?_take]
          simp [h2]
        · -- the side is a new entry
          have h4 : τ i₁ = t := honly i₁ (not_le.1 hold) (by linarith [hθ.2])
          have hi : i = i₁ := by
            refine le_antisymm ?_ ?_
            · by_contra hcon
              exact hold (hi1 i₁ (not_le.1 hcon))
            · by_contra hcon
              have h5 : i < r := by have := i₁.2; omega
              have h6 := hi2 ⟨i, h5⟩ le_rfl
              have h7 : τ ⟨i, h5⟩ < τ i₁ := hτ (Fin.lt_def.2 (by simp; omega))
              have h8 : (τ ⟨i, h5⟩ : ℝ) * M < τ i₁ * M :=
                mul_lt_mul_of_pos_right (Subtype.coe_lt_coe.2 h7) hMR
              exact h7.ne ((honly ⟨i, h5⟩ h6 (by linarith [hθ.2])).trans h4.symm)
          rw [Option.toList_some, destutter_append_singleton, hi3, hi, ite_eq_right]
          · rw [List.take_add_one, hget]; rfl
          · rw [List.getLast?_take]
            split_ifs with h0
            · simp
            · have h5 : (i₁ : ℕ) - 1 < r := by have := i₁.2; omega
              have h6 := hf ⟨i₁ - 1, h5⟩ i₁ (by simp; omega)
              rw [← h2] at h6
              simp [h5, h6]
  obtain ⟨i, hir, -, hi2, hi3⟩ := main M le_rfl
  have : i = r := by
    by_contra hne
    have h1 := hi2 ⟨i, by omega⟩ le_rfl
    have h2 := (τ ⟨i, by omega⟩).2.2
    nlinarith
  rw [hi3, this, List.take_of_length_le (by simp)]

end WantedExt.Biology.CubicalRandomWalkWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConway
import MathlibExt.GameTheory.FairDivision.SelfridgeConwayIntervals
public import MathlibExtTest.GameTheory.FairDivision.CutAndChoose
import MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts
import MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayTrim
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for the Selfridge–Conway protocol

Three profiles built from `unif` and `rightHalf`.

* **No-trim boundary** (`profileA`, three `unif` agents). The trimmer values all thirds equally,
  so it does not trim, and stage 2 hands out empty pieces. The canonical allocation is
  `(2/3, 1]`, `(1/3, 2/3]`, `[0, 1/3]` (`selfridgeConway_profileA`).
* **Nonempty trimming** (`profileB`: `unif` cutter, `rightHalf` trimmer, `unif` chooser). The
  trimmer trims `(2/3, 1]` at `5/6`; the chooser takes `[0, 1/3]` (tied with `(1/3, 2/3]`), the
  trimmer must take the trimmed piece, the chooser trisects the trimmings at `8/9` and `17/18`.
  The canonical run equals `runB`, including its scrap picks (`canonicalRun_profileB`); its
  allocation is computed and shown to be envy-free and proportional.
  The run `runB_bad`, in which the trimmer leaves the trimmed piece to the cutter, breaks only
  the forced-pick rule; it is not envy-free, so that rule cannot be dropped.
* **The cutter may envy a scrap piece alone** (`profileC`: `rightHalf` cutter, `unif` trimmer and
  chooser). The cutter cuts at `2/3` and `5/6`; the trimmer trims `[0, 2/3]` at `1/6`; the
  chooser takes the trimmed piece and the trimmer trisects the trimmings `(1/6, 2/3]` at `1/3` and
  `1/2`. The recipient takes `(1/2, 2/3]`, worth `1/3` to the cutter, whose own scrap piece is
  worth `0` to it; still the cutter values the recipient's whole share exactly as much as its
  own, `1/3`.

For any legal run, `run_cut_provenance` checks that the two cuts of the cake and the two
cuts of the trimmings are Robertson–Webb answers. A strict trim is also a cut answer; when there
is no trim, the recorded endpoint is the existing right end of the named piece.
-/

open Function MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb
open MathlibExt.GameTheory.FairDivision.SelfridgeConway
open MathlibExtTest.GameTheory.FairDivision.CutAndChoose
open MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts
open MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayTrim

namespace MathlibExtTest.GameTheory.FairDivision.SelfridgeConway

theorem unif_Ioc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    unif.measure.real (Ioc x y) = y - x :=
  unif_eval hx hxy hy

theorem unif_Icc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    unif.measure.real (Icc x y) = y - x := by
  rw [unif.measureReal_Icc]
  exact unif_eval hx hxy hy

theorem rightHalf_Ioc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    rightHalf.measure.real (Ioc x y) = 2 * (max y (1 / 2) - max x (1 / 2)) :=
  rightHalf_eval hx hxy hy

theorem rightHalf_Icc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    rightHalf.measure.real (Icc x y) = 2 * (max y (1 / 2) - max x (1 / 2)) := by
  rw [rightHalf.measureReal_Icc]
  exact rightHalf_eval hx hxy hy

/-! ### Profile A: no trim -/

/-- Three uniform agents. -/
noncomputable def profileA : Fin 3 → RWValuation :=
  ![unif, unif, unif]

theorem cutterPieces_profileA : cutterPieces profileA = thirds :=
  trisection_unif_cake

theorem trimmerValues_profileA : trimmerValues profileA = fun _ => 1 / 3 := by
  unfold trimmerValues
  rw [cutterPieces_profileA]
  exact pieceValues_unif_thirds

theorem not_trims_profileA (k : Fin 3) : ¬ Trims profileA k := by
  unfold Trims
  rw [trimmerValues_profileA]
  simp [runnerUp]

theorem canonicalTop_profileA : canonicalTop profileA = 0 := by
  unfold canonicalTop
  rw [trimmerValues_profileA]
  simp [argmax3]

theorem stagePiece_profileA : stagePiece profileA 0 = thirds.piece := by
  funext m
  rw [stagePiece_eq_piece (Or.inr (not_trims_profileA 0)), cutterPieces_profileA]

theorem canonicalChooserPick_profileA : canonicalChooserPick profileA = 0 := by
  unfold canonicalChooserPick
  rw [canonicalTop_profileA, stagePiece_profileA]
  change argmax3 (pieceValues unif thirds) = 0
  rw [pieceValues_unif_thirds]
  simp [argmax3]

theorem canonicalTrimmerPick_profileA : canonicalTrimmerPick profileA = 1 := by
  unfold canonicalTrimmerPick
  rw [canonicalTop_profileA, canonicalChooserPick_profileA, stagePiece_profileA,
    ite_eq_right (fun h => not_trims_profileA 0 h.1)]
  change bestOther (pieceValues unif thirds) 0 = 1
  rw [pieceValues_unif_thirds]
  simp [bestOther, otherLo]

/-- **No-trim boundary.** With three uniform agents nothing is trimmed, stage 2 hands out empty
pieces, and the canonical allocation gives the chooser `[0, 1/3]`, the trimmer `(1/3, 2/3]` and
the cutter `(2/3, 1]`. -/
theorem selfridgeConway_profileA :
    selfridgeConway profileA = ![Ioc (2 / 3) 1, Ioc (1 / 3) (2 / 3), Icc 0 (1 / 3)] := by
  have hpick : (canonicalRun profileA).pick = ![2, 1, 0] := by
    change ![third (canonicalTrimmerPick profileA) (canonicalChooserPick profileA),
      canonicalTrimmerPick profileA, canonicalChooserPick profileA] = _
    rw [canonicalTrimmerPick_profileA, canonicalChooserPick_profileA]
    decide
  have htop : (canonicalRun profileA).top = 0 := canonicalTop_profileA
  have hscrap : ∀ n, (canonicalRun profileA).scrapPiece profileA n = ∅ := by
    intro n
    have hsub := scrapPieces_subset_scraps (V := profileA) (isLargest_argmax3 _)
      (canonicalChooserPick profileA) n
    rw [scraps_eq_empty (not_trims_profileA _), subset_empty_iff] at hsub
    exact hsub
  funext i
  unfold selfridgeConway Run.allocation Run.firstPiece
  rw [hscrap, union_empty, htop, stagePiece_profileA, hpick]
  fin_cases i <;> rfl

/-- On a tie the cutter may receive the named piece: the scrap recipient need not hold it. -/
theorem exists_legal_cutter_gets_named_piece :
    ∃ ρ : Run, ρ.IsLegal profileA ∧ ¬ Trims profileA ρ.top ∧
      ρ.pick 0 = ρ.top ∧ ρ.pick ρ.recipient ≠ ρ.top := by
  let ρ : Run := ⟨0, id, id⟩
  have htop : IsLargest (trimmerValues profileA) 0 := by
    rw [trimmerValues_profileA]
    exact fun _ => le_rfl
  have hbase (m : Fin 3) : unif.measure.real (stagePiece profileA 0 m) = 1 / 3 := by
    rw [stagePiece_profileA]
    exact congrFun pieceValues_unif_thirds m
  have hempty (n : Fin 3) : ρ.scrapPiece profileA n = ∅ := by
    have h := scrapPieces_subset_scraps htop (2 : Fin 3) n
    rw [scraps_eq_empty (not_trims_profileA 0), subset_empty_iff] at h
    exact h
  refine ⟨ρ, ?_, not_trims_profileA _, rfl, by decide⟩
  refine ⟨htop, injective_id, ?_, ?_, ?_, injective_id, ?_, ?_⟩
  · intro m
    change unif.measure.real (stagePiece profileA 0 m) ≤ unif.measure.real (stagePiece profileA 0 2)
    rw [hbase, hbase]
  · intro m _
    change unif.measure.real (stagePiece profileA 0 m) ≤ unif.measure.real (stagePiece profileA 0 1)
    rw [hbase, hbase]
  · exact fun h _ => (not_trims_profileA 0 h).elim
  · intro n
    simp only [hempty, measureReal_empty, le_refl]
  · intro n _
    simp only [hempty, measureReal_empty, le_refl]

/-! ### Profile B: a nonempty trim -/

/-- A uniform cutter, a `rightHalf` trimmer and a uniform chooser. -/
@[expose] public noncomputable def profileB : Fin 3 → RWValuation :=
  ![unif, rightHalf, unif]

theorem cutterPieces_profileB : cutterPieces profileB = thirds :=
  trisection_unif_cake

theorem trimmerValues_profileB : trimmerValues profileB = ![0, 1 / 3, 2 / 3] := by
  unfold trimmerValues
  rw [cutterPieces_profileB]
  exact pieceValues_rightHalf_thirds

theorem trims_profileB : Trims profileB 2 := by
  unfold Trims
  rw [trimmerValues_profileB]
  norm_num [runnerUp]

theorem trimCut_profileB : trimCut profileB 2 = 5 / 6 := by
  unfold trimCut
  rw [cutterPieces_profileB]
  exact trimPoint_rightHalf_thirds

theorem stagePiece_profileB :
    stagePiece profileB 2 = ![Icc 0 (1 / 3), Ioc (1 / 3) (2 / 3), Ioc (2 / 3) (5 / 6)] := by
  unfold stagePiece
  rw [trimCut_profileB, cutterPieces_profileB]
  funext m
  fin_cases m <;> rfl

theorem scrapPieces_profileB : scrapPieces profileB 2 0 = ⟨false, 5 / 6, 8 / 9, 17 / 18, 1⟩ := by
  unfold scrapPieces
  rw [trimCut_profileB, cutterPieces_profileB]
  change trisection unif false (5 / 6) 1 = _
  obtain ⟨h1, h2⟩ := unif_trisect (x := 5 / 6) (y := 1) (by norm_num) (by norm_num) le_rfl
  unfold trisection
  rw [h1, h2]
  norm_num

/-- The chooser takes `[0, 1/3]`, the trimmer the trimmed piece `(2/3, 5/6]`, the cutter
`(1/3, 2/3]`; the trimmer is the recipient, takes the first scrap piece, the cutter the second,
the chooser the third. -/
@[expose] public def runB : Run :=
  ⟨2, ![1, 2, 0], ![1, 0, 2]⟩

theorem runB_scrapPiece : runB.scrapPiece profileB =
    ![Ioc (5 / 6) (8 / 9), Ioc (8 / 9) (17 / 18), Ioc (17 / 18) 1] := by
  unfold Run.scrapPiece
  change (scrapPieces profileB 2 0).piece = _
  rw [scrapPieces_profileB]
  funext n
  fin_cases n <;> rfl

/-- With nonempty trimmings, the canonical run gives the trimmed piece to the trimmer and
assigns the scraps to recipient, cutter and scrap cutter in that order. -/
theorem canonicalRun_profileB : canonicalRun profileB = runB := by
  have ht : canonicalTop profileB = 2 := by
    rw [canonicalTop, trimmerValues_profileB]
    norm_num [argmax3]
  have hc : canonicalChooserPick profileB = 0 := by
    rw [canonicalChooserPick, ht, stagePiece_profileB]
    norm_num [argmax3, profileB, unif_Icc, unif_Ioc]
  have htrim : canonicalTrimmerPick profileB = 2 := by
    rw [canonicalTrimmerPick, ht, hc, ite_eq_left ⟨trims_profileB, by decide⟩]
  have hs : canonicalScrapPiece profileB = runB.scrapPiece profileB := by
    rw [canonicalScrapPiece, ht, hc]
    rfl
  have hr : canonicalRecipientScrapPick profileB = 0 := by
    rw [canonicalRecipientScrapPick, ht, hc, hs, runB_scrapPiece]
    norm_num [recipient, argmax3, profileB, rightHalf_Ioc]
  have h0 : canonicalCutterScrapPick profileB = 1 := by
    rw [canonicalCutterScrapPick, hr, hs, runB_scrapPiece]
    norm_num [bestOther, otherLo, otherHi, profileB, unif_Ioc]
  rw [canonicalRun, ht, hc, htrim, hr, h0]
  rfl

theorem runB_recipient : runB.recipient = 1 := rfl

public theorem runB_isLegal : runB.IsLegal profileB where
  top_isLargest := by
    change IsLargest (trimmerValues profileB) 2
    rw [trimmerValues_profileB]
    intro m
    fin_cases m <;> norm_num
  pick_injective := by decide
  chooser_best := by
    intro m
    change unif.measure.real (stagePiece profileB 2 m) ≤
      unif.measure.real (stagePiece profileB 2 0)
    rw [stagePiece_profileB]
    fin_cases m <;> norm_num [unif_Ioc, unif_Icc]
  trimmer_best := by
    intro m _
    change rightHalf.measure.real (stagePiece profileB 2 m) ≤
      rightHalf.measure.real (stagePiece profileB 2 2)
    rw [stagePiece_profileB]
    fin_cases m <;> norm_num [rightHalf_Ioc, rightHalf_Icc]
  trimmer_takes_trimmed := fun _ _ => rfl
  scrapPick_injective := by decide
  recipient_best := by
    intro n
    rw [runB_recipient, runB_scrapPiece]
    change rightHalf.measure.real _ ≤ rightHalf.measure.real (Ioc (5 / 6) (8 / 9))
    fin_cases n <;> norm_num [rightHalf_Ioc]
  cutter_best := by
    intro n _
    rw [runB_scrapPiece]
    change unif.measure.real _ ≤ unif.measure.real (Ioc (8 / 9) (17 / 18))
    fin_cases n <;> norm_num [unif_Ioc]

/-- **Nonempty trimming.** The allocation of `runB`. The trimmer's share `(2/3, 5/6] ∪ (5/6, 8/9]`
is the trimmed piece followed by its first scrap piece. -/
theorem runB_allocation : runB.allocation profileB =
    ![Ioc (1 / 3) (2 / 3) ∪ Ioc (8 / 9) (17 / 18), Ioc (2 / 3) (5 / 6) ∪ Ioc (5 / 6) (8 / 9),
      Icc 0 (1 / 3) ∪ Ioc (17 / 18) 1] := by
  funext i
  unfold Run.allocation Run.firstPiece
  rw [runB_scrapPiece]
  change stagePiece profileB 2 _ ∪ _ = _
  rw [stagePiece_profileB]
  fin_cases i <;> rfl

public theorem runB_fair : IsCakePartition (runB.allocation profileB) ∧
    IsEnvyFree profileB (runB.allocation profileB) ∧
    IsProportional profileB (runB.allocation profileB) :=
  ⟨runB_isLegal.isCakePartition_allocation, runB_isLegal.isEnvyFree_allocation,
    runB_isLegal.isProportional_allocation⟩

/-- The trimmer leaves the trimmed piece `(2/3, 5/6]` to the cutter. -/
def runB_bad : Run :=
  ⟨2, ![2, 1, 0], ![1, 0, 2]⟩

/-- **The forced pick cannot be dropped.** `runB_bad` breaks the rule that the trimmer takes the
trimmed piece, and its allocation is not envy-free: the cutter values its share at most `2/9`
and the trimmer's at least `1/3`. -/
theorem runB_bad_not_fair :
    ¬ (Trims profileB runB_bad.top → runB_bad.pick 2 ≠ runB_bad.top →
        runB_bad.pick 1 = runB_bad.top) ∧
      ¬ IsEnvyFree profileB (runB_bad.allocation profileB) ∧ ¬ runB_bad.IsLegal profileB := by
  have hnot : ¬ IsEnvyFree profileB (runB_bad.allocation profileB) := by
    intro hE
    have h := hE 0 1
    have hS : runB_bad.scrapPiece profileB = runB.scrapPiece profileB := rfl
    unfold Run.allocation Run.firstPiece at h
    rw [hS, runB_scrapPiece] at h
    change unif.measure.real (stagePiece profileB 2 1 ∪ Ioc (5 / 6) (8 / 9)) ≤
      unif.measure.real (stagePiece profileB 2 2 ∪ Ioc (8 / 9) (17 / 18)) at h
    rw [stagePiece_profileB] at h
    change unif.measure.real (Ioc (1 / 3) (2 / 3) ∪ Ioc (5 / 6) (8 / 9)) ≤
      unif.measure.real (Ioc (2 / 3) (5 / 6) ∪ Ioc (8 / 9) (17 / 18)) at h
    have := unif.probability
    have hlow : unif.measure.real (Ioc (1 / 3 : ℝ) (2 / 3)) ≤
        unif.measure.real (Ioc (1 / 3) (2 / 3) ∪ Ioc (5 / 6) (8 / 9)) :=
      measureReal_mono subset_union_left
    have hhigh := measureReal_union_le (μ := unif.measure) (Ioc (2 / 3 : ℝ) (5 / 6))
      (Ioc (8 / 9) (17 / 18))
    rw [unif_Ioc (by norm_num) (by norm_num) (by norm_num)] at hlow
    rw [unif_Ioc (by norm_num) (by norm_num) (by norm_num),
      unif_Ioc (by norm_num) (by norm_num) (by norm_num)] at hhigh
    linarith
  refine ⟨fun h => ?_, hnot, fun hL => hnot hL.isEnvyFree_allocation⟩
  have h1 := h trims_profileB (by decide)
  exact absurd h1 (by decide)

/-! ### Profile C: the cutter envies a scrap piece, not a share -/

/-- A `rightHalf` cutter, a uniform trimmer and a uniform chooser. -/
noncomputable def profileC : Fin 3 → RWValuation :=
  ![rightHalf, unif, unif]

/-- `rightHalf`'s thirds of the cake. -/
noncomputable def thirdsC : ThreePieces :=
  ⟨true, 0, 2 / 3, 5 / 6, 1⟩

theorem cutterPieces_profileC : cutterPieces profileC = thirdsC := by
  change trisection rightHalf true 0 1 = thirdsC
  unfold trisection
  rw [rightHalf_trisect_cake.1, rightHalf_trisect_cake.2]
  rfl

theorem trimmerValues_profileC : trimmerValues profileC = ![2 / 3, 1 / 6, 1 / 6] := by
  unfold trimmerValues
  rw [cutterPieces_profileC]
  funext m
  rw [pieceValues_eq]
  fin_cases m
  · change unif.eval 0 (2 / 3) = 2 / 3
    rw [unif_eval le_rfl (by norm_num) (by norm_num)]
    norm_num
  · change unif.eval (2 / 3) (5 / 6) = 1 / 6
    rw [unif_eval (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · change unif.eval (5 / 6) 1 = 1 / 6
    rw [unif_eval (by norm_num) (by norm_num) le_rfl]
    norm_num

theorem trimCut_profileC : trimCut profileC 0 = 1 / 6 := by
  have hT : runnerUp (trimmerValues profileC) 0 < trimmerValues profileC 0 := by
    rw [trimmerValues_profileC]
    norm_num [runnerUp]
  have hβ : runnerUp (trimmerValues profileC) 0 = 1 / 6 := by
    rw [trimmerValues_profileC]
    norm_num [runnerUp]
  unfold trimCut trimPoint
  change (if runnerUp (trimmerValues profileC) 0 < trimmerValues profileC 0 then
    unif.cutFrom ((cutterPieces profileC).left 0) (runnerUp (trimmerValues profileC) 0)
    else (cutterPieces profileC).right 0) = 1 / 6
  rw [ite_eq_left hT, hβ, cutterPieces_profileC]
  change unif.cutFrom 0 (1 / 6) = 1 / 6
  rw [unif_cutFrom le_rfl (by norm_num) (by norm_num)]
  norm_num

theorem stagePiece_profileC :
    stagePiece profileC 0 = ![Icc 0 (1 / 6), Ioc (2 / 3) (5 / 6), Ioc (5 / 6) 1] := by
  unfold stagePiece
  rw [trimCut_profileC, cutterPieces_profileC]
  funext m
  fin_cases m <;> rfl

theorem scrapPieces_profileC : scrapPieces profileC 0 0 = ⟨false, 1 / 6, 1 / 3, 1 / 2, 2 / 3⟩ := by
  unfold scrapPieces
  rw [trimCut_profileC, cutterPieces_profileC]
  change trisection unif false (1 / 6) (2 / 3) = _
  obtain ⟨h1, h2⟩ := unif_trisect (x := 1 / 6) (y := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  unfold trisection
  rw [h1, h2]
  norm_num

/-- The chooser takes the trimmed piece `[0, 1/6]`, the trimmer `(2/3, 5/6]`, the cutter
`(5/6, 1]`. The chooser is the recipient and takes the scrap piece `(1/2, 2/3]`; the cutter takes
`(1/6, 1/3]`; the trimmer, the scrap cutter, gets `(1/3, 1/2]`. -/
def runC : Run :=
  ⟨0, ![2, 1, 0], ![0, 1, 2]⟩

theorem runC_scrapPiece :
    runC.scrapPiece profileC =
      ![Ioc (1 / 6) (1 / 3), Ioc (1 / 3) (1 / 2), Ioc (1 / 2) (2 / 3)] := by
  unfold Run.scrapPiece
  change (scrapPieces profileC 0 0).piece = _
  rw [scrapPieces_profileC]
  funext n
  fin_cases n <;> rfl

theorem runC_recipient : runC.recipient = 2 := rfl

theorem runC_isLegal : runC.IsLegal profileC where
  top_isLargest := by
    change IsLargest (trimmerValues profileC) 0
    rw [trimmerValues_profileC]
    intro m
    fin_cases m <;> norm_num
  pick_injective := by decide
  chooser_best := by
    intro m
    change unif.measure.real (stagePiece profileC 0 m) ≤
      unif.measure.real (stagePiece profileC 0 0)
    rw [stagePiece_profileC]
    fin_cases m <;> norm_num [unif_Ioc, unif_Icc]
  trimmer_best := by
    intro m _
    change unif.measure.real (stagePiece profileC 0 m) ≤
      unif.measure.real (stagePiece profileC 0 1)
    rw [stagePiece_profileC]
    fin_cases m <;> norm_num [unif_Ioc, unif_Icc]
  trimmer_takes_trimmed := fun _ h => absurd rfl h
  scrapPick_injective := by decide
  recipient_best := by
    intro n
    rw [runC_recipient, runC_scrapPiece]
    change unif.measure.real _ ≤ unif.measure.real (Ioc (1 / 2) (2 / 3))
    fin_cases n <;> norm_num [unif_Ioc]
  cutter_best := by
    intro n hn
    rw [runC_scrapPiece]
    change rightHalf.measure.real _ ≤ rightHalf.measure.real (Ioc (1 / 6) (1 / 3))
    fin_cases n
    · norm_num [rightHalf_Ioc]
    · norm_num [rightHalf_Ioc]
    · exact absurd rfl hn

/-- **The cutter envies a scrap piece but not a share.** The cutter values the recipient's scrap
piece at `1/3` and its own at `0`, yet values the recipient's share and its own share both at
exactly `1/3`: the recipient's stage-1 piece is worth `0` to the cutter. -/
theorem runC_cutter_envies_scrap_only :
    rightHalf.measure.real (runC.scrapPiece profileC (runC.scrapPick runC.recipient)) = 1 / 3 ∧
      rightHalf.measure.real (runC.scrapPiece profileC (runC.scrapPick 0)) = 0 ∧
      rightHalf.measure.real (runC.allocation profileC runC.recipient) = 1 / 3 ∧
      rightHalf.measure.real (runC.allocation profileC 0) = 1 / 3 := by
  have hS2 : rightHalf.measure.real (runC.scrapPiece profileC (runC.scrapPick runC.recipient)) =
      1 / 3 := by
    rw [runC_scrapPiece]
    change rightHalf.measure.real (Ioc (1 / 2) (2 / 3)) = 1 / 3
    norm_num [rightHalf_Ioc]
  have hS0 : rightHalf.measure.real (runC.scrapPiece profileC (runC.scrapPick 0)) = 0 := by
    rw [runC_scrapPiece]
    change rightHalf.measure.real (Ioc (1 / 6) (1 / 3)) = 0
    norm_num [rightHalf_Ioc]
  have hP0 : rightHalf.measure.real (runC.firstPiece profileC (runC.pick 0)) = 1 / 3 := by
    change rightHalf.measure.real (stagePiece profileC 0 2) = 1 / 3
    rw [stagePiece_profileC]
    change rightHalf.measure.real (Ioc (5 / 6) 1) = 1 / 3
    norm_num [rightHalf_Ioc]
  have := rightHalf.probability
  have hE' := runC_isLegal.isEnvyFree_allocation 0 runC.recipient
  have hlow : rightHalf.measure.real (runC.scrapPiece profileC (runC.scrapPick runC.recipient)) ≤
      rightHalf.measure.real (runC.allocation profileC runC.recipient) :=
    measureReal_mono subset_union_right
  have hhigh := measureReal_union_le (μ := rightHalf.measure)
    (runC.firstPiece profileC (runC.pick 0)) (runC.scrapPiece profileC (runC.scrapPick 0))
  change rightHalf.measure.real (runC.allocation profileC runC.recipient) ≤
    rightHalf.measure.real (runC.allocation profileC 0) at hE'
  change rightHalf.measure.real (runC.allocation profileC 0) ≤ _ at hhigh
  refine ⟨hS2, hS0, ?_, ?_⟩ <;> linarith

/-- At most five cut points. -/
theorem runC_cutPoints : (runC.cutPoints profileC).card ≤ 5 :=
  runC.card_cutPoints_le

/-! ### Query provenance for every run -/

/-- In any legal run, the cutter's two cuts of the cake and the scrap cutter's two cuts of the
trimmings are answers of their respective `RWValuation.cut` queries. The trimmer's endpoint is a
cut answer on a strict trim and the right end of the named piece otherwise. -/
theorem run_cut_provenance (V : Fin 3 → RWValuation) (ρ : Run) (h : ρ.IsLegal V) :
    (∃ hx hα, (cutterPieces V).x₁ = (V 0).cut 0 ((V 0).eval 0 1 / 3) hx hα) ∧
    (∃ hx hα, (cutterPieces V).x₂ =
      (V 0).cut (cutterPieces V).x₁ ((V 0).eval 0 1 / 3) hx hα) ∧
    (Trims V ρ.top → ∃ hx hα, trimCut V ρ.top =
      (V 1).cut ((cutterPieces V).left ρ.top) (runnerUp (trimmerValues V) ρ.top) hx hα) ∧
    (¬ Trims V ρ.top → trimCut V ρ.top = (cutterPieces V).right ρ.top) ∧
    (∃ hx hα, (scrapPieces V ρ.top (ρ.pick 2)).x₁ = (V ρ.scrapCutter).cut (trimCut V ρ.top)
      ((V ρ.scrapCutter).eval (trimCut V ρ.top) ((cutterPieces V).right ρ.top) / 3) hx hα) ∧
    (∃ hx hα, (scrapPieces V ρ.top (ρ.pick 2)).x₂ = (V ρ.scrapCutter).cut
      (scrapPieces V ρ.top (ρ.pick 2)).x₁
      ((V ρ.scrapCutter).eval (trimCut V ρ.top) ((cutterPieces V).right ρ.top) / 3) hx hα) := by
  have hk := h.top_isLargest
  obtain ⟨hc1, hc2⟩ := trisection_points_eq_cut (V 0) le_rfl zero_le_one le_rfl
  obtain ⟨hs1, hs2⟩ := trisection_points_eq_cut (V ρ.scrapCutter) (trimCut_nonneg hk)
    (trimCut_mem hk).2 (ThreePieces.right_le_x₃ (cutterPieces_isOrdered V) ρ.top)
  exact ⟨hc1, hc2,
    fun hT => trimPoint_eq_cut_of_lt (V 1) (cutterPieces_isOrdered V) le_rfl le_rfl hk hT,
    fun hT => trimPoint_of_not_lt (V 1) _ _ hT, hs1, hs2⟩

/-! ### Actual cut calls and shared interval ownership -/

-- A trimmer tie issues precisely the two initial calls, not three more
-- queries with repeated answers. The empty scrap slots do not count as cells.
example : ((canonicalRun profileA).cutTrace profileA).map CutCall.agent = [0, 0] ∧
    ((canonicalRun profileA).cutTrace profileA).length = 2 ∧
    ((canonicalRun profileA).nonemptySegments profileA).card ≤ 3 := by
  have hn : ¬ Trims profileA (canonicalRun profileA).top := not_trims_profileA _
  refine ⟨?_, ?_, ?_⟩
  · simp [Run.cutTrace, hn, trisectCalls]
  · rw [Run.length_cutTrace, ite_eq_right hn]
  · simpa only [ite_eq_right hn] using (canonicalRun_isLegal profileA).card_nonemptySegments_le

-- The trimmer receives the trimmed piece. The chooser makes the final
-- pair of calls and the trim itself is counted separately in its position.
example : (runB.cutTrace profileB).map CutCall.agent = [0, 0, 1, 2, 2] ∧
    (runB.cutTrace profileB).map CutCall.answer = [1 / 3, 2 / 3, 5 / 6, 8 / 9, 17 / 18] ∧
    (scraps profileB runB.top).Nonempty := by
  have hT : Trims profileB runB.top := trims_profileB
  have hL := canonicalRun_isLegal profileB
  rw [canonicalRun_profileB] at hL
  refine ⟨?_, ?_, hL.trims_iff_scraps_nonempty.mp hT⟩
  · simp [Run.cutTrace, hT, trisectCalls]
    rfl
  · rw [runB.cutTrace_answers, ite_eq_left hT]
    change [(cutterPieces profileB).x₁, (cutterPieces profileB).x₂, trimCut profileB 2,
      (scrapPieces profileB 2 0).x₁, (scrapPieces profileB 2 0).x₂] = _
    rw [cutterPieces_profileB, trimCut_profileB, scrapPieces_profileB]
    rfl

-- A full strict-trim trace distinguishes starting the second query at the
-- first answer from restarting at the left endpoint.
example : (runB.cutTrace profileB).map CutCall.start = [0, 1 / 3, 2 / 3, 5 / 6, 8 / 9] ∧
    (runB.cutTrace profileB).map CutCall.target = [1 / 3, 1 / 3, 1 / 3, 1 / 18, 1 / 18] := by
  have hT : Trims profileB runB.top := trims_profileB
  simp only [Run.cutTrace, ite_eq_left hT, List.map_append, List.map_cons]
  change [0, (cutterPieces profileB).x₁, (cutterPieces profileB).left 2, trimCut profileB 2,
    (scrapPieces profileB 2 0).x₁] = _ ∧
    [(profileB 0).eval 0 1 / 3, (profileB 0).eval 0 1 / 3,
     runnerUp (trimmerValues profileB) 2, unif.eval (trimCut profileB 2) 1 / 3,
     unif.eval (trimCut profileB 2) 1 / 3] = _
  rw [cutterPieces_profileB, trimCut_profileB, scrapPieces_profileB, trimmerValues_profileB,
    (profileB 0).eval_zero_one, unif_eval (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num) le_rfl]
  constructor
  · rfl
  · norm_num [runnerUp]

-- All six slots in the strict-trim fixture are nonempty, so this example
-- attains the interval-cell bound before any optional merging.
example : (runB.nonemptySegments profileB).card = 6 := by
  classical
  have hfull : runB.nonemptySegments profileB = Finset.univ := by
    ext j
    simp only [Run.nonemptySegments, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases j with m | n
    · change (stagePiece profileB 2 m).Nonempty
      rw [stagePiece_profileB]
      fin_cases m <;> norm_num [Set.nonempty_Ioc, Set.nonempty_Icc]
    · change (runB.scrapPiece profileB n).Nonempty
      rw [runB_scrapPiece]
      fin_cases n <;> norm_num [Set.nonempty_Ioc]
  rw [hfull]
  simp

-- The chooser receives the trimmed piece in this profile, so the trimmer
-- makes both scrap cuts. The trim target is the runner-up value 1/6, not
-- the discarded value 1/2. The trim and both scrap calls stop at the
-- original piece's right edge 2/3. The cutter envies a scrap, not its owner's share.
example : (runC.cutTrace profileC).map CutCall.agent = [0, 0, 1, 1, 1] ∧
    ((runC.cutTrace profileC)[2]?).map CutCall.target = some (1 / 6) ∧
    (runC.cutTrace profileC).map CutCall.limit = [1, 1, 2 / 3, 2 / 3, 2 / 3] ∧
    IsEnvyFree profileC (runC.allocation profileC) ∧
    rightHalf.measure.real (runC.scrapPiece profileC (runC.scrapPick 0)) <
      rightHalf.measure.real (runC.scrapPiece profileC (runC.scrapPick runC.recipient)) := by
  have hT : Trims profileC runC.top := by
    change Trims profileC 0
    unfold Trims
    rw [trimmerValues_profileC]
    norm_num [runnerUp]
  obtain ⟨hr, h0, _, _⟩ := runC_cutter_envies_scrap_only
  refine ⟨?_, ?_, ?_, runC_isLegal.isEnvyFree_allocation, by rw [hr, h0]; norm_num⟩
  · simp [Run.cutTrace, hT, trisectCalls]
    rfl
  · rw [Run.cutTrace, ite_eq_left hT]
    change some (runnerUp (trimmerValues profileC) 0) = _
    rw [trimmerValues_profileC]
    norm_num [runnerUp]
  · rw [Run.cutTrace, ite_eq_left hT, cutterPieces_profileC]
    rfl

-- The last scrap is a genuine interval owned only by player 2. Assigning it
-- to the scrap cutter instead would not satisfy the shared-partition theorem.
example (i : Fin 3) : Ioc (1 / 2 : ℝ) (2 / 3) ⊆ runC.allocation profileC i ↔ i = 2 := by
  classical
  let s : Fin 3 ⊕ Fin 3 := .inr 2
  have hcell : runC.segment profileC s = Ioc (1 / 2) (2 / 3) := by
    change runC.scrapPiece profileC 2 = _
    rw [runC_scrapPiece]
    rfl
  have hs : s ∈ runC.nonemptySegments profileC := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by rw [hcell]; exact nonempty_Ioc.mpr (by norm_num)⟩
  have h2 : runC.segment profileC s ⊆ runC.allocation profileC 2 := subset_union_right
  obtain ⟨j, _, hj⟩ := runC_isLegal.segment_existsUnique_owner ⟨s, hs⟩
  rw [← hcell]
  exact ⟨fun hi => (hj i hi).trans (hj 2 h2).symm, fun hi => hi.symm ▸ h2⟩

-- Two queries can share exactly the same answer. For the right-half
-- valuation, this nonempty interval is worthless and both calls return zero.
example : trisectCalls profileC 0 0 (1 / 2) =
    [⟨0, 0, 1 / 2, 0, 0⟩, ⟨0, 0, 1 / 2, 0, 0⟩] := by
  apply trisectCalls_of_eval_zero profileC 0 (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  change rightHalf.eval 0 (1 / 2) = 0
  rw [rightHalf_eval le_rfl (by norm_num) (by norm_num)]
  norm_num

end MathlibExtTest.GameTheory.FairDivision.SelfridgeConway

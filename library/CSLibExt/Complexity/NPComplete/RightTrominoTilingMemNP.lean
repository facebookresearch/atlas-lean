/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RightTrominoTilingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TILING A REGION WITH RIGHT TROMINOES belongs to NP

TILING A REGION WITH RIGHT TROMINOES, `rightTrominoTilingDec`, belongs to `Cslib.Complexity.NP`
(`rightTrominoTiling_mem_NP`).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MaximumWeightConnectedSubgraph (length_encode_list_le polyNatAdd)

/-- When `t.1 < 4`, the cell `c` lies in the right tromino in rotation `t.1` at the block with
lower left cell `t.2`. When `t.1 ≥ 4`, every cell of that block passes. -/
private def inTile (t : ℕ × ℕ × ℕ) (c : ℕ × ℕ) : Bool :=
  (decide (c.1 = t.2.1) && decide (c.2 = t.2.2) && !decide (t.1 = 0)) ||
    (decide (t.2.1 + 1 = c.1) && decide (c.2 = t.2.2) && !decide (t.1 = 1)) ||
    (decide (c.1 = t.2.1) && decide (t.2.2 + 1 = c.2) && !decide (t.1 = 2)) ||
    (decide (t.2.1 + 1 = c.1) && decide (t.2.2 + 1 = c.2) && !decide (t.1 = 3))

/-- Membership in a right tromino, as the test `inTile`. -/
private theorem mem_trominoCells_iff {o : ℕ} (ho : o < 4) (p c : ℕ × ℕ) :
    c ∈ trominoCells ⟨o, ho⟩ p ↔ inTile (o, p) c = true := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨px, py⟩ := p
  rw [trominoCells_eq, blockCells_eq]
  interval_cases o <;>
    simp only [inTile, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
      List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] <;>
    simp <;> omega

-- The certificate lists the placed trominoes, the numbers of cells and tiles, and the cell
-- indices. It is checked on the raw input with the loops over frames of
-- `Cslib.Complexity.PolynomialEncoding.FrameLoop`.

/-- The check of a certificate `(tiles, m, k, I)` against a region `i`. -/
private def check (i : RightTrominoTilingInstance)
    (w : List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) : Bool :=
  decide (i.length = w.2.1) &&
    ((decide (w.2.1 = 0) || w.2.2.2.any fun a => decide (a = 0)) &&
      (w.2.2.2.all fun j => decide (j < w.2.1)) &&
      w.2.2.2.all fun j => decide (j + 1 = w.2.1) || w.2.2.2.any fun a => decide (j + 1 = a)) &&
    (w.2.2.2.all fun a => w.2.2.2.all fun b => !decide (a < i.length) || !decide (b < i.length) ||
      decide (a = b) || !(decide ((i.getD a (0, 0)).1 = (i.getD b (0, 0)).1) &&
        decide ((i.getD a (0, 0)).2 = (i.getD b (0, 0)).2))) &&
    (w.1.all fun t => decide (t.1 < 4)) &&
    (i.all fun c => w.1.any fun t => inTile t c) &&
    (decide (w.1.length = w.2.2.1) && decide (w.2.2.1 * 3 ≤ w.2.1 * 1) &&
      decide (w.2.1 * 1 ≤ w.2.2.1 * 3))

/-- The tiles of a certificate, with their rotations in `Fin 4`. -/
private def placed (tiles : List (ℕ × ℕ × ℕ)) : List (Fin 4 × (ℕ × ℕ)) :=
  tiles.map fun t => (Fin.ofNat 4 t.1, t.2)

/-- A passing certificate gives a well-formed, tileable region. -/
private theorem check_sound {i : RightTrominoTilingInstance}
    {w : List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × List ℕ))} (h : check i w = true) :
    WellFormed i ∧ RightTrominoTilingFeasible i := by
  obtain ⟨tiles, m, k, I⟩ := w
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hm, ⟨h0, hlt⟩, hsucc⟩, hnd⟩, ho⟩, hcov⟩, ⟨hk, hk1⟩, hk2⟩ := h
  -- every position below `m` is in `I`
  have hI : ∀ a < m, a ∈ I := by
    intro a
    induction a with
    | zero =>
      intro ha
      obtain h0 | ⟨b, hb, rfl⟩ := h0
      · omega
      · exact hb
    | succ a ih =>
      intro ha
      obtain h1 | ⟨b, hb, hab⟩ := hsucc a (ih (by omega))
      · omega
      · exact hab ▸ hb
  have hnodup : i.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    have hne' : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
    have := hnd a (hI a (by omega)) b (hI b (by omega))
    simp only [a.2, b.2] at this
    rw [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2] at this
    simp only [List.get_eq_getElem] at hab
    rw [hab] at this
    exact hne' (by simpa using this)
  refine ⟨(wellFormed_iff i).mpr hnodup, (rightTrominoTilingFeasible_iff i).mpr ⟨placed tiles, ?_⟩⟩
  -- the region is a subset of the cells of the tiles, of the same length
  have hsub : i ⊆ (placed tiles).flatMap fun t => trominoCells t.1 t.2 := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := hcov c hc
    simp only [List.mem_flatMap, placed, List.mem_map]
    refine ⟨(Fin.ofNat 4 t.1, t.2), ⟨t, ht, rfl⟩, ?_⟩
    have h4 := ho t ht
    have : Fin.ofNat 4 t.1 = ⟨t.1, h4⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt h4])
    rw [this, mem_trominoCells_iff h4]
    exact hct
  have hlen : ((placed tiles).flatMap fun t => trominoCells t.1 t.2).length = i.length := by
    have h3 : ((placed tiles).map fun t => (trominoCells t.1 t.2).length) =
        List.replicate tiles.length 3 := by
      simp [placed, Function.comp_def, trominoCells_eq, blockCells_eq, List.length_eraseIdx]
    rw [List.length_flatMap, h3, List.sum_replicate, smul_eq_mul]
    omega
  exact ((hnodup.subperm hsub).perm_of_length_le hlen.le).symm

/-- A tiling of a well-formed region gives a passing certificate. -/
private theorem check_complete {i : RightTrominoTilingInstance} (hw : WellFormed i)
    {tiles : List (Fin 4 × (ℕ × ℕ))} (hp : (tiles.flatMap fun t => trominoCells t.1 t.2).Perm i) :
    check i (tiles.map fun t => ((t.1 : ℕ), t.2), (i.length, (tiles.length,
      List.range i.length))) = true := by
  have hnodup := (wellFormed_iff i).mp hw
  have hlen : i.length = tiles.length * 3 := by
    rw [← hp.length_eq, List.length_flatMap]
    have h3 : (tiles.map fun t => (trominoCells t.1 t.2).length) =
        List.replicate tiles.length 3 := by
      simp [trominoCells_eq, blockCells_eq, List.length_eraseIdx]
    rw [h3, List.sum_replicate, smul_eq_mul]
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', List.mem_range, List.length_map, List.mem_map]
  refine ⟨⟨⟨⟨⟨trivial, ⟨?_, fun j hj => hj⟩, fun j hj => ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ⟨trivial, by omega⟩, by omega⟩
  · by_cases h : i.length = 0
    · exact Or.inl h
    · exact Or.inr ⟨0, by omega, rfl⟩
  · by_cases h : j + 1 = i.length
    · exact Or.inl h
    · exact Or.inr ⟨j + 1, by omega, rfl⟩
  · intro a ha b hb
    by_cases hab : a = b
    · exact Or.inl (Or.inr hab)
    · right
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
      have hne : i[a] ≠ i[b] := fun he => hab ((List.Nodup.getElem_inj_iff hnodup).mp he)
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hne (Prod.ext hc.1 hc.2)
  · rintro _ ⟨t, -, rfl⟩
    exact t.1.2
  · intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp (hp.symm.subset hc)
    refine ⟨((t.1 : ℕ), t.2), ⟨t, ht, rfl⟩, ?_⟩
    rw [← mem_trominoCells_iff t.1.2]
    exact hct

/-- `inTile` on a raw tile `delimit o ++ (delimit x ++ y)` and a raw cell `delimit u ++ v`. -/
private def inTileRaw (t c : List Bool) : Bool :=
  (decide (decodeNat (firstFrame c) = decodeNat (firstFrame (afterFrame t))) &&
      decide (decodeNat (afterFrame c) = decodeNat (afterFrame (afterFrame t))) &&
      !decide (decodeNat (firstFrame t) = decodeNat [])) ||
    (decide (decodeNat (firstFrame (afterFrame t)) + decodeNat [true] =
        decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame c) = decodeNat (afterFrame (afterFrame t))) &&
      !decide (decodeNat (firstFrame t) = decodeNat [true])) ||
    (decide (decodeNat (firstFrame c) = decodeNat (firstFrame (afterFrame t))) &&
      decide (decodeNat (afterFrame (afterFrame t)) + decodeNat [true] =
        decodeNat (afterFrame c)) &&
      !decide (decodeNat (firstFrame t) = decodeNat [false, true])) ||
    (decide (decodeNat (firstFrame (afterFrame t)) + decodeNat [true] =
        decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame (afterFrame t)) + decodeNat [true] =
        decodeNat (afterFrame c)) &&
      !decide (decodeNat (firstFrame t) = decodeNat [true, true]))

/-- The raw check, on the region `R` and the fields `T`, `M`, `K`, `I` of the certificate. -/
private def checkFields (R T M K I : List Bool) : Bool :=
  frameCountEq M R &&
    ((M.isEmpty || anyF (fun _ a => a.isEmpty) [] I) &&
      allF (fun c j => decide (decodeNat j < decodeNat c)) M I &&
      allF (fun c j => decide (decodeNat j + decodeNat [true] = decodeNat (firstFrame c)) ||
          anyF (fun j a => decide (decodeNat j + decodeNat [true] = decodeNat a)) j
            (afterFrame c))
        (delimit M ++ I) I) &&
    allF (fun c a => allF (fun d b => !frameLt (firstFrame d) (afterFrame d) ||
          !frameLt b (afterFrame d) || decide (decodeNat (firstFrame d) = decodeNat b) ||
          !(decide (decodeNat (firstFrame (frameAt (firstFrame d) (afterFrame d))) =
              decodeNat (firstFrame (frameAt b (afterFrame d)))) &&
            decide (decodeNat (afterFrame (frameAt (firstFrame d) (afterFrame d))) =
              decodeNat (afterFrame (frameAt b (afterFrame d))))))
        (delimit a ++ afterFrame c) (firstFrame c))
      (delimit I ++ R) I &&
    allF (fun _ t => decide (decodeNat (firstFrame t) < decodeNat [false, false, true])) [] T &&
    allF (fun c u => anyF (fun u t => inTileRaw t u) u c) T R &&
    (frameCountEq K T &&
      decide (decodeNat K * decodeNat [true, true] ≤ decodeNat M * decodeNat [true]) &&
      decide (decodeNat M * decodeNat [true] ≤ decodeNat K * decodeNat [true, true]))

/-- On decoded fields, the raw check is the check. -/
private theorem checkFields_eq {R T M K I : List Bool} {i : RightTrominoTilingInstance}
    {tiles : List (ℕ × ℕ × ℕ)} {Iv : List ℕ} (hR : bitDecode R = some i)
    (hT : bitDecode T = some tiles) (hI : bitDecode I = some Iv) :
    checkFields R T M K I = check i (tiles, (decodeNat M, (decodeNat K, Iv))) := by
  have hempty : ∀ p : List Bool, p.isEmpty = decide (decodeNat p = 0) := fun p => by
    cases p <;> simp [decodeNat_eq_zero_iff]
  have h1 : decodeNat [true] = 1 := rfl
  have h2 : decodeNat [false, true] = 2 := rfl
  have h3 : decodeNat [true, true] = 3 := rfl
  have h4 : decodeNat [false, false, true] = 4 := rfl
  have h0 : decodeNat [] = 0 := rfl
  -- a raw tile and a raw cell, read through their fields
  have hin : ∀ {t c : List Bool} {tv : ℕ × ℕ × ℕ} {cv : ℕ × ℕ}, bitDecode t = some tv →
      bitDecode c = some cv → inTileRaw t c = inTile tv cv := by
    intro t c tv cv ht hc
    obtain ⟨ho, hp⟩ := decode_pair_fields ht
    obtain ⟨hx, hy⟩ := decode_pair_fields hp
    obtain ⟨hcx, hcy⟩ := decode_pair_fields hc
    simp only [inTileRaw, inTile, Option.some.inj ho, Option.some.inj hx, Option.some.inj hy,
      Option.some.inj hcx, Option.some.inj hcy, h0, h1, h2, h3]
  unfold checkFields check
  rw [frameCountEq_decode hR, frameCountEq_decode hT, hempty,
    anyF_decode (Q := fun a : ℕ => decide (a = 0)) hI fun b a hb => by
      rw [hempty, ← Option.some.inj hb],
    allF_decode (Q := fun j : ℕ => decide (j < decodeNat M)) hI fun b a hb => by
      rw [← Option.some.inj hb],
    allF_decode (Q := fun j : ℕ => decide (j + 1 = decodeNat M) ||
        Iv.any fun a => decide (j + 1 = a)) hI fun b a hb => by
      simp only [firstFrame_delimit, afterFrame_delimit, h1]
      rw [anyF_decode (Q := fun a' : ℕ => decide (decodeNat b + 1 = a')) hI fun b' a' hb' => by
        rw [← Option.some.inj hb'], ← Option.some.inj hb],
    allF_decode (Q := fun a : ℕ => Iv.all fun b => !decide (a < i.length) ||
        !decide (b < i.length) || decide (a = b) ||
        !(decide ((i.getD a (0, 0)).1 = (i.getD b (0, 0)).1) &&
          decide ((i.getD a (0, 0)).2 = (i.getD b (0, 0)).2))) hI fun b a hb => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      refine allF_decode hI fun b' a' hb' => ?_
      simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hR]
      rw [← Option.some.inj hb, ← Option.some.inj hb']
      by_cases ha : decodeNat b < i.length
      · by_cases hb2 : decodeNat b' < i.length
        · obtain ⟨ha1, ha2⟩ := decode_pair_fields (frameAt_decode hR ha)
          obtain ⟨hb1, hb2'⟩ := decode_pair_fields (frameAt_decode hR hb2)
          rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb2, Option.some.inj ha1,
            Option.some.inj ha2, Option.some.inj hb1, Option.some.inj hb2']
          simp only [List.get_eq_getElem]
        · simp [hb2]
      · simp [ha],
    allF_decode (Q := fun t : ℕ × ℕ × ℕ => decide (t.1 < 4)) hT fun b a hb => by
      rw [h4, (decode_pair_fields hb).1 |> Option.some.inj],
    allF_decode (P := fun c u => anyF (fun u t => inTileRaw t u) u c)
      (Q := fun c : ℕ × ℕ => tiles.any fun t => inTile t c) hR fun b a hb =>
        anyF_decode (P := fun u t => inTileRaw t u) hT fun b' a' hb' => hin hb' hb,
    h1, h3]

/-- `inTileRaw` is polynomial-time. -/
private theorem polyInTileRaw {t c : List Bool → List Bool} (ht : IsPolyTime t)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => inTileRaw (t s) (c s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ho := ht.comp hF
  have hx := (ht.comp hA).comp hF
  have hy := (ht.comp hA).comp hA
  have hcx := hc.comp hF
  have hcy := hc.comp hA
  have h1 := polyConst [true]
  unfold inTileRaw
  exact combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.and (combine Bool.and (polyNatEq hcx hx) (polyNatEq hcy hy))
      (polyNotB (polyNatEq ho (polyConst []))))
    (combine Bool.and (combine Bool.and (polyNatAdd hx h1 hcx) (polyNatEq hcy hy))
      (polyNotB (polyNatEq ho h1))))
    (combine Bool.and (combine Bool.and (polyNatEq hcx hx) (polyNatAdd hy h1 hcy))
      (polyNotB (polyNatEq ho (polyConst [false, true])))))
    (combine Bool.and (combine Bool.and (polyNatAdd hx h1 hcx) (polyNatAdd hy h1 hcy))
      (polyNotB (polyNatEq ho (polyConst [true, true]))))

/-- The raw check is polynomial-time in its fields. -/
private theorem polyCheckFields {R T M K I : List Bool → List Bool} (hR : IsPolyTime R)
    (hT : IsPolyTime T) (hM : IsPolyTime M) (hK : IsPolyTime K) (hI : IsPolyTime I) :
    IsPolyTime fun s => checkFields (R s) (T s) (M s) (K s) (I s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyConst []
  have h1 := polyConst [true]
  have hzero := polyAnyF (P := fun _ a => a.isEmpty) (hA.comp polyIsEmpty) hE hI
  have hlt := polyAllF (P := fun c j => decide (decodeNat j < decodeNat c)) (polyNatLt hA hF) hM hI
  have hsucc := polyAllF (P := fun c j => decide (decodeNat j + decodeNat [true] =
      decodeNat (firstFrame c)) || anyF (fun j a => decide (decodeNat j + decodeNat [true] =
        decodeNat a)) j (afterFrame c))
    (combine Bool.or (polyNatAdd hA h1 (hF.comp hF))
      (polyAnyF (P := fun j a => decide (decodeNat j + decodeNat [true] = decodeNat a))
        (polyNatAdd hF h1 hA) hA (hF.comp hA)))
    (polyPack hM hI) hI
  have hX := polyFrameAt (hF.comp hF) (hF.comp hA)
  have hY := polyFrameAt hA (hF.comp hA)
  have hP2 : IsPolyTime fun s => !frameLt (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) ||
      !frameLt (afterFrame s) (afterFrame (firstFrame s)) ||
      decide (decodeNat (firstFrame (firstFrame s)) = decodeNat (afterFrame s)) ||
      !(decide (decodeNat (firstFrame (frameAt (firstFrame (firstFrame s))
            (afterFrame (firstFrame s)))) =
          decodeNat (firstFrame (frameAt (afterFrame s) (afterFrame (firstFrame s))))) &&
        decide (decodeNat (afterFrame (frameAt (firstFrame (firstFrame s))
            (afterFrame (firstFrame s)))) =
          decodeNat (afterFrame (frameAt (afterFrame s) (afterFrame (firstFrame s)))))) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNotB (polyFrameLt (hF.comp hF) (hF.comp hA)))
      (polyNotB (polyFrameLt hA (hF.comp hA))))
      (polyNatEq (hF.comp hF) hA))
      (polyNotB (combine Bool.and (polyNatEq (hX.comp hF) (hY.comp hF))
        (polyNatEq (hX.comp hA) (hY.comp hA))))
  have hP1 := polyAllF (P := fun d b => !frameLt (firstFrame d) (afterFrame d) ||
      !frameLt b (afterFrame d) || decide (decodeNat (firstFrame d) = decodeNat b) ||
      !(decide (decodeNat (firstFrame (frameAt (firstFrame d) (afterFrame d))) =
          decodeNat (firstFrame (frameAt b (afterFrame d)))) &&
        decide (decodeNat (afterFrame (frameAt (firstFrame d) (afterFrame d))) =
          decodeNat (afterFrame (frameAt b (afterFrame d))))))
    hP2 (polyPack hA (hF.comp hA)) (hF.comp hF)
  have hnd := polyAllF (P := fun c a => allF (fun d b => !frameLt (firstFrame d) (afterFrame d) ||
        !frameLt b (afterFrame d) || decide (decodeNat (firstFrame d) = decodeNat b) ||
        !(decide (decodeNat (firstFrame (frameAt (firstFrame d) (afterFrame d))) =
            decodeNat (firstFrame (frameAt b (afterFrame d)))) &&
          decide (decodeNat (afterFrame (frameAt (firstFrame d) (afterFrame d))) =
            decodeNat (afterFrame (frameAt b (afterFrame d))))))
      (delimit a ++ afterFrame c) (firstFrame c))
    hP1 (polyPack hI hR) hI
  have hrot := polyAllF (P := fun _ t => decide (decodeNat (firstFrame t) <
      decodeNat [false, false, true])) (polyNatLt (hA.comp hF) (polyConst _)) hE hT
  have hcov := polyAllF (P := fun c u => anyF (fun u t => inTileRaw t u) u c)
    (polyAnyF (P := fun u t => inTileRaw t u) (polyInTileRaw hA hF) hA hF) hT hR
  have hlen := combine Bool.and (combine Bool.and (polyFrameCountEq hK hT)
      (polyNatMulLe hK (polyConst [true, true]) hM h1))
    (polyNatMulLe hM h1 hK (polyConst [true, true]))
  unfold checkFields
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameCountEq hM hR)
      (combine Bool.and (combine Bool.and
        (combine Bool.or (hM.comp polyIsEmpty) hzero) hlt) hsucc))
    hnd) hrot) hcov) hlen

/-- The coordinates of the cells of a decoded region have at most as many bits as the input. -/
private theorem size_cell_le {x : List Bool} {i : RightTrominoTilingInstance}
    (hx : bitDecode x = some i) {c : ℕ × ℕ} (hc : c ∈ i) :
    c.1.size ≤ x.length ∧ c.2.size ≤ x.length := by
  have hsize : ∀ p : List Bool, (decodeNat p).size ≤ p.length + 1 := fun p => by
    rw [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  have hpart : ∀ (b : List Bool) (a : ℕ × ℕ), bitDecode b = some a →
      a.1.size ≤ b.length ∧ a.2.size ≤ b.length := fun b a hb => by
    obtain ⟨u, v⟩ := a
    obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    have h1 := hsize p
    have h2 := hsize r
    rw [← Option.some.inj hp, ← Option.some.inj hr]
    simp only [List.length_append, length_delimit]
    exact ⟨by omega, by omega⟩
  have s1 := sum_le_of_decode (fun a : ℕ × ℕ => a.1.size) (fun b a hb => (hpart b a hb).1) hx
  have s2 := sum_le_of_decode (fun a : ℕ × ℕ => a.2.size) (fun b a hb => (hpart b a hb).2) hx
  exact ⟨(List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.1.size) hc)).trans s1,
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.2.size) hc)).trans s2⟩

/-- **The certificate is short.** The certificate of a tiling of a decoded region has at most
`40 (|x| + 1)²` bits on an encoding `x`. -/
private theorem length_certificate_le {x : List Bool} {i : RightTrominoTilingInstance}
    (hx : bitDecode x = some i) {tiles : List (Fin 4 × (ℕ × ℕ))}
    (hp : (tiles.flatMap fun t => trominoCells t.1 t.2).Perm i) :
    (bitEncode ((tiles.map fun t => ((t.1 : ℕ), t.2), (i.length, (tiles.length,
      List.range i.length))) : List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × List ℕ)))).length ≤
      40 * (x.length + 1) ^ 2 := by
  set X := x.length
  have hm : i.length ≤ X := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
  have hlen : i.length = tiles.length * 3 := by
    rw [← hp.length_eq, List.length_flatMap]
    have h3 : (tiles.map fun t => (trominoCells t.1 t.2).length) =
        List.replicate tiles.length 3 := by
      simp [trominoCells_eq, blockCells_eq, List.length_eraseIdx]
    rw [h3, List.sum_replicate, smul_eq_mul]
  have hsize_le : ∀ n : ℕ, n.size ≤ n := fun n => Nat.size_le.mpr Nat.lt_two_pow_self
  -- every tile has at most `3 X + 6` bits
  have htile : ∀ e ∈ tiles.map (fun t => ((t.1 : ℕ), t.2)), (bitEncode e).length ≤ 3 * X + 6 := by
    intro e he
    obtain ⟨⟨⟨o, ho⟩, px, py⟩, ht, rfl⟩ := List.mem_map.mp he
    -- the first cell of the tile lies in the region and bounds the corner
    have hmem : (px, py) ∈ trominoCells ⟨o, ho⟩ (px, py) ∨
        (px + 1, py) ∈ trominoCells ⟨o, ho⟩ (px, py) := by
      rw [mem_trominoCells_iff ho, mem_trominoCells_iff ho]
      interval_cases o <;> simp [inTile]
    have hcell : ∃ c ∈ i, px ≤ c.1 ∧ py ≤ c.2 := by
      rcases hmem with h | h
      · exact ⟨_, hp.subset (List.mem_flatMap.mpr ⟨_, ht, h⟩), le_rfl, le_rfl⟩
      · exact ⟨_, hp.subset (List.mem_flatMap.mpr ⟨_, ht, h⟩), Nat.le_succ _, le_rfl⟩
    obtain ⟨c, hc, hcx, hcy⟩ := hcell
    have hb := size_cell_le hx hc
    have hsx := (Nat.size_le_size hcx).trans hb.1
    have hsy := (Nat.size_le_size hcy).trans hb.2
    have hso : o.size ≤ 2 := Nat.size_le.mpr (by omega)
    change (delimit (bitEncode o) ++ (delimit (bitEncode px) ++ bitEncode py)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hT := length_encode_list_le (3 * X + 6) _ htile
  rw [List.length_map] at hT
  have hI := bounded_nat_list_encode_length_le (List.range i.length) i.length (by simp) (by simp)
  change (delimit (bitEncode (tiles.map fun t => ((t.1 : ℕ), t.2))) ++
    (delimit (bitEncode i.length) ++ (delimit (bitEncode tiles.length) ++
      bitEncode (List.range i.length)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have h1 := hsize_le i.length
  have h2 := hsize_le tiles.length
  have hk : tiles.length ≤ X := by omega
  have hT' : (bitEncode (tiles.map fun t => ((t.1 : ℕ), t.2))).length ≤ X * (2 * (3 * X + 6) + 1) :=
    hT.trans (Nat.mul_le_mul_right _ hk)
  have hI' : (bitEncode (List.range i.length)).length ≤ X * (2 * X + 1) :=
    hI.trans (Nat.mul_le_mul hm (by omega))
  nlinarith

/-- **TILING A REGION WITH RIGHT TROMINOES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem rightTrominoTiling_mem_NP :
    rightTrominoTilingDec ∈ Cslib.Complexity.NP := by
  classical
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hcell : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hpoly := combine Bool.and (combine Bool.and (polyDecodable_list hcell _ hx)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat hcell))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list polyDecodable_nat))) _ hw))
    (polyCheckFields hx (hw.comp hF) ((hw.comp hA).comp hF) (((hw.comp hA).comp hA).comp hF)
      (((hw.comp hA).comp hA).comp hA))
  -- the check on the fields of a decoded certificate
  have hfields : ∀ {x w : List Bool} {i : RightTrominoTilingInstance}
      {c : List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × List ℕ))}, bitDecode x = some i → bitDecode w = some c →
      checkFields x (firstFrame w) (firstFrame (afterFrame w))
        (firstFrame (afterFrame (afterFrame w))) (afterFrame (afterFrame (afterFrame w))) =
        check i c := by
    intro x w i c hxi hwc
    obtain ⟨tiles, m, k, Iv⟩ := c
    obtain ⟨hT, h1⟩ := decode_pair_fields hwc
    obtain ⟨hM, h2⟩ := decode_pair_fields h1
    obtain ⟨hK, hI⟩ := decode_pair_fields h2
    rw [checkFields_eq hxi hT hI, Option.some.inj hM, Option.some.inj hK]
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2,
    fun q => (bitDecode (α := RightTrominoTilingInstance) q.1).isSome &&
      (bitDecode (α := List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) q.2).isSome &&
      checkFields q.1 (firstFrame q.2) (firstFrame (afterFrame q.2))
        (firstFrame (afterFrame (afterFrame q.2))) (afterFrame (afterFrame (afterFrame q.2))),
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hpoly fun q => ?_,
    fun x => ?_⟩
  · obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  rw [rightTrominoTilingDec_eq_true_iff]
  constructor
  · rintro ⟨i, hi, hwf, hf⟩
    obtain ⟨tiles, hp⟩ := (rightTrominoTilingFeasible_iff i).mp hf
    refine ⟨bitEncode ((tiles.map fun t => ((t.1 : ℕ), t.2), (i.length, (tiles.length,
      List.range i.length))) : List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × List ℕ))), ?_, ?_⟩
    · simpa using length_certificate_le hi hp
    · simp only [hi, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      rw [hfields hi (bitDecode_bitEncode _)]
      exact check_complete hwf hp
  · rintro ⟨w, -, hv⟩
    cases hxi : bitDecode (α := RightTrominoTilingInstance) x with
    | none => simp [hxi] at hv
    | some i =>
      cases hwc : bitDecode (α := List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) w with
      | none => simp [hxi, hwc] at hv
      | some c =>
        simp only [hxi, hwc, Option.isSome_some, Bool.true_and] at hv
        rw [hfields hxi hwc] at hv
        exact ⟨i, rfl, check_sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling

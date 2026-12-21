/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueUnitThreeTrackDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# CLIQUE on unit 3-track interval graphs belongs to NP

The certificate gives a list of clique vertices, a positive common denominator and a table.
Each row contains a vertex label and the three numerators of its left endpoints. The verifier
checks the edge list, the clique size and adjacencies, coverage of both ends of each edge by
the table, and agreement between edges and interval intersections for every pair of differently
labelled rows.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack

open BitstringEncoding Computability ComplexityTheory BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open UnitMultiTrackIntervalRecognition (IsUnitMultiTrackIntervalGraph)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open MaximumLeafSpanningTree (inListRaw pairEqRaw pairEqRaw_eq)
open BanksWinner (nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)
open IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Cert := ℕ × List ℕ × List Row

private def coord (r : Row) (j : Fin 3) : ℕ :=
  if j = 0 then r.2.1 else if j = 1 then r.2.2.1 else r.2.2.2

private def linked (es : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ es ∨ (b, a) ∈ es

private def listed (rs : List Row) (a : ℕ) : Prop := ∃ r ∈ rs, r.1 = a

private def meets (d : ℕ) (r s : Row) : Prop :=
  ∃ j, coord r j ≤ coord s j + d ∧ coord s j ≤ coord r j + d

/-- The decoded verifier predicate uses the endpoint-table scheme of
`CSLibExt.Complexity.NPComplete.CliqueBOneVPGMemNP` (`accept`), with scaled unit intervals
instead of grid paths. Labels may repeat, and every pair with distinct labels is checked. -/
private def accepts (i : CliqueUnitThreeTrackInstance) (w : Cert) : Prop :=
  0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ 0 < w.1 ∧ i.2.1.Nodup ∧
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1 ∧
    listed w.2.2 e.1 ∧ listed w.2.2 e.2) ∧
  w.2.1.Nodup ∧ w.2.1.length = i.2.2 ∧ (∀ x ∈ w.2.1, x < i.1) ∧
  (∀ x ∈ w.2.1, ∀ y ∈ w.2.1, x ≠ y → linked i.2.1 x y) ∧
  (∀ r ∈ w.2.2, ∀ s ∈ w.2.2, r.1 ≠ s.1 → (linked i.2.1 r.1 s.1 ↔ meets w.1 r s))

private theorem unit_inter (x y : ℝ) :
    (Set.Icc x (x + 1) ∩ Set.Icc y (y + 1)).Nonempty ↔ x ≤ y + 1 ∧ y ≤ x + 1 := by
  simp [Set.Icc_inter_Icc, sup_le_iff, le_inf_iff, and_comm]

-- Rank both parts of an endpoint separately. Include right endpoints so that translation
-- by one advances the integer rank by exactly one, even across gaps in the input.
private theorem rank_strict {α : Type} [ord : LinearOrder α] (s : Finset α) :
    StrictMonoOn (fun x => (s.filter (· < x)).card) (s : Set α) := by
  intro x hx y _ hxy
  apply Finset.card_lt_card
  refine ⟨fun a ha => ?_, fun h => ?_⟩
  · exact Finset.mem_filter.mpr ((Finset.mem_filter.mp ha).imp_right (·.trans hxy))
  · exact lt_irrefl x (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hx, hxy⟩))).2

private theorem compress {n : ℕ} (T : Finset (Fin n)) (l : Fin n → ℝ) :
    ∃ f : Fin n → ℕ, (∀ u, f u ≤ 2 * T.card * (2 * T.card + 1) + 2 * T.card) ∧
      ∀ u ∈ T, ∀ v ∈ T, f u ≤ f v + (2 * T.card + 1) ↔ l u ≤ l v + 1 := by
  let U := T.image l ∪ T.image (fun v => l v + 1)
  let F := U.image Int.floor
  let R := U.image Int.fract
  let d := 2 * T.card + 1
  let a (x : ℝ) := (F.filter (· < ⌊x⌋)).card
  let b (x : ℝ) := (R.filter (· < Int.fract x)).card
  let code (x : ℝ) := a x * d + b x
  have hu : U.card ≤ 2 * T.card := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hb (x : ℝ) : b x ≤ 2 * T.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hu)
  have mono : StrictMonoOn code (U : Set ℝ) := by
    intro x hx y hy hxy
    rcases (Int.floor_mono hxy.le).eq_or_lt with h | h
    · have hfrac : Int.fract x < Int.fract y := by
        rw [Int.fract, Int.fract, h]
        exact sub_lt_sub_right hxy _
      have hlt : b x < b y := rank_strict R (Finset.mem_image_of_mem _ hx)
        (Finset.mem_image_of_mem _ hy) hfrac
      have he : a x = a y := by simp only [a, h]
      simpa only [code, he, add_lt_add_iff_left] using hlt
    · have hlt : a x < a y := rank_strict F (Finset.mem_image_of_mem _ hx)
        (Finset.mem_image_of_mem _ hy) h
      calc
        code x < (a x + 1) * d := by
          rw [Nat.add_mul, one_mul]
          exact Nat.add_lt_add_left (Nat.lt_succ_of_le (hb x)) _
        _ ≤ a y * d := Nat.mul_le_mul_right d hlt
        _ ≤ code y := Nat.le_add_right _ _
  have shift (x : ℝ) (hx : x ∈ U) : code (x + 1) = code x + d := by
    have h : F.filter (· < ⌊x⌋ + 1) = insert ⌊x⌋ (F.filter (· < ⌊x⌋)) := by
      ext z
      have hm : ⌊x⌋ ∈ F := Finset.mem_image_of_mem _ hx
      simp only [Finset.mem_filter, Finset.mem_insert]
      grind
    simp only [code, a, b, Int.floor_add_one, Int.fract_add_one, h,
      Finset.card_insert_of_notMem (by simp : ⌊x⌋ ∉ F.filter (· < ⌊x⌋)), Nat.add_mul, one_mul]
    omega
  refine ⟨fun u => code (l u), fun u => Nat.add_le_add (Nat.mul_le_mul_right d ?_) (hb _), ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hu)
  · intro u hu v hv
    have left (v) (h : v ∈ T) : l v ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
    rw [← show code (l v + 1) = code (l v) + (2 * T.card + 1) from shift _ (left v hv)]
    exact mono.le_iff_le (left _ hu) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))

private theorem table_model {i : CliqueUnitThreeTrackInstance} {d : ℕ} {rs : List Row}
    (hd : 0 < d) (cover : ∀ e ∈ i.2.1, listed rs e.1 ∧ listed rs e.2)
    (pairs : ∀ r ∈ rs, ∀ s ∈ rs, r.1 ≠ s.1 → (linked i.2.1 r.1 s.1 ↔ meets d r s)) :
    IsUnitMultiTrackIntervalGraph 3 (Graph i) := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let pos (r : Row) (j : Fin 3) : ℝ := coord r j / (d : ℝ)
  let neg (u : Fin i.1) : ℝ := -2 * ((u.val : ℝ) + 1)
  have pick (u : Fin i.1) : ∃ f : Fin 3 → ℝ,
      (∃ r ∈ rs, r.1 = u.val ∧ f = pos r) ∨ (¬listed rs u.val ∧ f = fun _ => neg u) := by
    by_cases hu : listed rs u.val
    · obtain ⟨r, hr, he⟩ := hu
      exact ⟨_, Or.inl ⟨_, hr, he, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨hu, rfl⟩⟩
  choose f hf using pick
  have isolated (u v : Fin i.1) (hne : u ≠ v) (j : Fin 3) :
      ¬(neg u ≤ f v j + 1 ∧ f v j ≤ neg u + 1) := by
    rcases hf v with ⟨r, _, _, h⟩ | ⟨_, h⟩
    · rw [h]
      have h0 : 0 ≤ pos r j := div_nonneg (Nat.cast_nonneg _) hd'.le
      unfold neg
      rintro ⟨_, hle⟩
      linarith [Nat.cast_nonneg (α := ℝ) u.val]
    · rw [h]
      unfold neg
      rintro ⟨h₁, h₂⟩
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with huv | hvu
      · have h : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast huv
        linarith
      · have h : (v.val : ℝ) + 1 ≤ u.val := by exact_mod_cast hvu
        linarith
  have noEdge (u v : Fin i.1) (hu : ¬listed rs u.val) : ¬(Graph i).Adj u v := by
    rintro ⟨_, h | h⟩
    · exact hu (cover _ h).1
    · exact hu (cover _ h).2
  have scaled (r s : Row) (j : Fin 3) :
      pos r j ≤ pos s j + 1 ↔ coord r j ≤ coord s j + d := by
    unfold pos
    rw [div_le_iff₀ hd', add_mul, div_mul_cancel₀ _ hd'.ne', one_mul]
    exact_mod_cast Iff.rfl
  refine ⟨f, fun u v hne => ?_⟩
  simp only [unit_inter]
  rcases hf u with ⟨r, hr, er, fr⟩ | ⟨hu, fu⟩
  · rcases hf v with ⟨s, hs, es, fs⟩ | ⟨hv, fv⟩
    · have hp := pairs r hr s hs (by rw [er, es]; exact mt Fin.ext hne)
      rw [er, es] at hp
      simp only [fr, fs, scaled]
      exact (and_iff_right hne).trans hp
    · refine iff_of_false (noEdge _ _ hv ∘ SimpleGraph.Adj.symm) ?_
      rintro ⟨j, h⟩
      rw [fv] at h
      exact isolated v u hne.symm j h.symm
  · refine iff_of_false (noEdge _ _ hu) ?_
    rintro ⟨j, h⟩
    rw [fu] at h
    exact isolated u v hne j h

private theorem sound {i : CliqueUnitThreeTrackInstance} {w : Cert} (ha : accepts i w) :
    WellFormed i ∧ CliqueUnitThreeTrackFeasible i := by
  obtain ⟨hk, hkn, hd, he, hends, hn, hl, hb, hc, hp⟩ := ha
  have hs (x) (h : x ∈ w.2.1.toFinset) := hb x (List.mem_toFinset.mp h)
  refine ⟨⟨⟨he, ?_⟩, table_model hd (fun e h => (hends e h).2.2.2.2) hp, hk, hkn⟩,
    w.2.1.toFinset.attachFin hs, ?_, ?_⟩
  · intro e h
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hends e h
    exact ⟨h₁, h₂, h₃, h₄⟩
  · rw [Finset.card_attachFin, List.toFinset_card_of_nodup hn, hl]
  · intro u hu v hv hne
    simp only [Finset.mem_coe, Finset.mem_attachFin, List.mem_toFinset] at hu hv
    exact ⟨hne, hc _ hu _ hv (mt Fin.ext hne)⟩

-- The count bound m controls the two list lengths; b bounds the bit length of any field.
private noncomputable def budget : Polynomial ℕ :=
  let m := Polynomial.C 4 * Polynomial.X + 1
  let b := m * m + m
  Polynomial.C 2 * b + 1 + (Polynomial.C 2 * (m * (Polynomial.C 2 * b + 1)) + 1 +
    m * (Polynomial.C 2 * (Polynomial.C 7 * b + Polynomial.C 3) + 1))

private theorem short {x : Bits} {i : CliqueUnitThreeTrackInstance} (hx : bitDecode x = some i)
    (T : Finset (Fin i.1)) (ht : T.card ≤ 2 * i.2.1.length) (S : Finset (Fin i.1))
    (hs : S.card ≤ T.card + 1) (f : Fin 3 → Fin i.1 → ℕ)
    (hf : ∀ j v, f j v ≤ 2 * T.card * (2 * T.card + 1) + 2 * T.card) :
    (bitEncode (2 * T.card + 1, (S.image Fin.val).toList,
      T.toList.map fun v => (v.val, f 0 v, f 1 v, f 2 v))).length ≤ budget.eval x.length := by
  let m := 4 * x.length + 1
  let b := m * m + m
  have hlen : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ b := by
    have h := size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    unfold b m
    omega
  have hd : 2 * T.card + 1 ≤ m := by unfold m; omega
  have hnum (j v) : (f j v).size ≤ b :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((hf j v).trans
      (Nat.add_le_add (Nat.mul_le_mul (by omega) hd) (by omega)))
  let L := (S.image Fin.val).toList
  let R := T.toList.map fun v => (v.val, f 0 v, f 1 v, f 2 v)
  have hL : (bitEncode L).length ≤ m * (2 * b + 1) := by
    apply (list_nat_encode_length_le L b ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
      exact (Nat.size_le_size v.isLt.le).trans hn
    · unfold L
      rw [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective]
      omega
  have hR : (bitEncode R).length ≤ m * (2 * (7 * b + 3) + 1) := by
    apply (length_encode_list_le R (7 * b + 3) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro r hr
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      change (delimit (bitEncode v.val) ++ (delimit (bitEncode (f 0 v)) ++
        bitEncode (f 1 v, f 2 v))).length ≤ _
      simp only [List.length_append, length_delimit, length_bitEncode, bitEncode_pair_nat_length]
      have := (Nat.size_le_size v.isLt.le).trans hn
      have := hnum 0 v
      have := hnum 1 v
      have := hnum 2 v
      omega
    · simp only [R, List.length_map, Finset.length_toList]
      omega
  have hd' : (2 * T.card + 1).size ≤ b :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hd.trans (Nat.le_add_left _ _))
  change (delimit (bitEncode (2 * T.card + 1)) ++ (delimit (bitEncode L) ++ bitEncode R)).length ≤ _
  simp only [List.length_append, length_delimit, length_bitEncode, budget, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hd'))
    (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hL)) hR)

private theorem complete {x : Bits} {i : CliqueUnitThreeTrackInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hc : CliqueUnitThreeTrackFeasible i) :
    ∃ w, (bitEncode w).length ≤ budget.eval x.length ∧ accepts i w := by
  obtain ⟨⟨he, hv⟩, ⟨l, hl⟩, hk, hkn⟩ := hw
  obtain ⟨C, hC, hcl⟩ := hc
  obtain ⟨S, hsub, hs⟩ := Finset.exists_subset_card_eq hC
  let ends := i.2.1.flatMap fun e => [e.1, e.2]
  have hbound (a) (ha : a ∈ ends.toFinset) : a < i.1 := by
    obtain ⟨e, h, hmem⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
    rcases List.mem_cons.mp hmem with rfl | h'
    · exact (hv _ h).1
    · rw [List.mem_singleton.mp h']
      exact (hv _ h).2.1
  let T := ends.toFinset.attachFin hbound
  have ht : T.card ≤ 2 * i.2.1.length := by
    unfold T
    rw [Finset.card_attachFin]
    simpa [ends, List.length_flatMap, Nat.mul_comm] using List.toFinset_card_le ends
  have endpoints (e) (h : e ∈ i.2.1) : e.1 ∈ ends ∧ e.2 ∈ ends :=
    ⟨List.mem_flatMap.mpr ⟨e, h, by simp⟩, List.mem_flatMap.mpr ⟨e, h, by simp⟩⟩
  -- A singleton clique may use an isolated vertex; larger cliques lie entirely in T.
  have small : S.card ≤ T.card + 1 := by
    by_cases h : 1 < S.card
    · suffices S ⊆ T from (Finset.card_le_card this).trans (Nat.le_succ _)
      intro v hv
      obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_ne h v
      apply (Finset.mem_attachFin _).mpr
      apply List.mem_toFinset.mpr
      rcases (hcl (hsub hu) (hsub hv) hu').2 with ha | ha
      · exact (endpoints _ ha).2
      · exact (endpoints _ ha).1
    · omega
  choose f hf hcmp using fun j => compress T (fun u => l u j)
  let row (v : Fin i.1) : Row := (v.val, f 0 v, f 1 v, f 2 v)
  have atTrack (v) (j : Fin 3) : coord (row v) j = f j v := by
    match j with
    | 0 | 1 | 2 => rfl
  have lookup (a) (ha : a ∈ ends) : listed (T.toList.map row) a := by
    let u : Fin i.1 := ⟨a, hbound _ (List.mem_toFinset.mpr ha)⟩
    have hu : u ∈ T := (Finset.mem_attachFin _).mpr (List.mem_toFinset.mpr ha)
    exact ⟨row u, List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩, rfl⟩
  refine ⟨(2 * T.card + 1, (S.image Fin.val).toList, T.toList.map row),
    short hx T ht S small f hf, hk, hkn, Nat.succ_pos _, he, ?_, Finset.nodup_toList _,
    ?_, ?_, ?_, ?_⟩
  · intro e h
    obtain ⟨ha, hb, ne, rev⟩ := hv e h
    exact ⟨ha, hb, ne, rev, lookup _ (endpoints e h).1, lookup _ (endpoints e h).2⟩
  · rw [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective, hs]
  · intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
    exact u.isLt
  · intro a ha b hb ne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hb)
    exact (hcl (hsub hu) (hsub hv) (mt (congrArg Fin.val) ne)).2
  · intro r hr s hs ne
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    have hne : u ≠ v := mt (congrArg Fin.val) ne
    have hu' := Finset.mem_toList.mp hu
    have hv' := Finset.mem_toList.mp hv
    refine (and_iff_right hne).symm.trans ((hl u v hne).trans ?_)
    simp only [meets, atTrack, unit_inter, hcmp _ u hu' v hv', hcmp _ v hv' u hu']

/-! ### The verifier on bit strings -/

-- In the outer scan, carry the common context and the whole list. In the inner scan,
-- replace the list in the context by the current outer entry.
private def scanPairs (p : Bits → Bits → Bits → Bool) (c xs : Bits) : Bool :=
  allF (fun q a => allF (fun t b => p (firstFrame t) (afterFrame t) b)
    (delimit (firstFrame q) ++ a) (afterFrame q)) (delimit c ++ xs) xs

private def edge (E a b : Bits) : Bool :=
  inListRaw E (delimit a ++ b) || inListRaw E (delimit b ++ a)

private def hasRow (R x : Bits) : Bool :=
  anyF (fun a r => decide (decodeNat (firstFrame r) = decodeNat a)) x R

-- q carries the vertex count, edge list and table, in that order.
private def checkEnd (q e : Bits) : Bool :=
  let N := firstFrame q
  let E := firstFrame (afterFrame q)
  let R := afterFrame (afterFrame q)
  let a := firstFrame e
  let b := afterFrame e
  decide (decodeNat a < decodeNat N) && decide (decodeNat b < decodeNat N) &&
    !decide (decodeNat a = decodeNat b) && !inListRaw E (delimit b ++ a) &&
    hasRow R a && hasRow R b

private def checkClique (E a b : Bits) : Bool := decide (decodeNat a = decodeNat b) || edge E a b

private def near (d a b : Bits) : Bool :=
  decide (decodeNat a ≤ decodeNat b + decodeNat d) &&
    decide (decodeNat b ≤ decodeNat a + decodeNat d)

private def cross (d a b : Bits) : Bool :=
  near d (firstFrame a) (firstFrame b) ||
    near d (firstFrame (afterFrame a)) (firstFrame (afterFrame b)) ||
    near d (afterFrame (afterFrame a)) (afterFrame (afterFrame b))

-- q carries the denominator and edge list.
private def checkRows (q r s : Bits) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame s)) ||
    (edge (afterFrame q) (firstFrame r) (firstFrame s) ==
      cross (firstFrame q) (afterFrame r) (afterFrame s))

private def check (N E K D L R : Bits) : Bool :=
  decide (decodeNat [] < decodeNat K) && !decide (decodeNat N < decodeNat K) &&
    decide (decodeNat [] < decodeNat D) && nodupRaw false E &&
    allF checkEnd (delimit N ++ (delimit E ++ R)) E && nodupRaw true L && frameCountEq K L &&
    allF (fun n a => decide (decodeNat a < decodeNat n)) N L &&
    scanPairs checkClique E L && scanPairs checkRows (delimit D ++ E) R

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := CliqueUnitThreeTrackInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem scan_iff {α : Type} [enc : BitstringEncoding α] {p : Bits → Bits → Bool}
    {c x : Bits} {xs : List α} (h : bitDecode x = some xs) (P : α → Prop)
    (hp : ∀ t a, bitDecode t = some a → (p c t = true ↔ P a)) :
    allF p c x = true ↔ ∀ a ∈ xs, P a := by
  classical
  rw [allF_decode h (Q := fun a => decide (P a)) (fun t a ht =>
    Bool.eq_iff_iff.mpr (by rw [hp t a ht, decide_eq_true_eq]))]
  simp

private theorem scanPairs_iff {α : Type} [enc : BitstringEncoding α]
    {p : Bits → Bits → Bits → Bool} {c x : Bits} {xs : List α}
    (h : bitDecode x = some xs) (P : α → α → Prop)
    (hp : ∀ r a, bitDecode r = some a → ∀ s b, bitDecode s = some b →
      (p c r s = true ↔ P a b)) :
    scanPairs p c x = true ↔ ∀ a ∈ xs, ∀ b ∈ xs, P a b := by
  unfold scanPairs
  refine scan_iff h _ (fun r a hr => ?_)
  simp only [firstFrame_delimit, afterFrame_delimit]
  refine scan_iff h _ (fun s b hs => ?_)
  simpa only [firstFrame_delimit, afterFrame_delimit] using hp r a hr s b hs

private theorem arc_iff {E : Bits} {es : List (ℕ × ℕ)} (he : bitDecode E = some es) (a b : Bits) :
    inListRaw E (delimit a ++ b) = true ↔ (decodeNat a, decodeNat b) ∈ es := by
  have h : bitDecode (delimit a ++ b) = some (decodeNat a, decodeNat b) := by
    rw [GraphColoring.Verification.Top.decode_delimit_append]
    rfl
  rw [inListRaw, anyF_decode he (Q := fun e => decide ((decodeNat a, decodeNat b) = e))
    (fun _ _ ht => pairEqRaw_eq h ht)]
  simp

private theorem edge_iff {E : Bits} {es : List (ℕ × ℕ)} (he : bitDecode E = some es) (a b : Bits) :
    edge E a b = true ↔ linked es (decodeNat a) (decodeNat b) := by
  rw [edge, Bool.or_eq_true, arc_iff he, arc_iff he, linked]

private theorem hasRow_iff {R : Bits} {rs : List Row} (hr : bitDecode R = some rs) (a : Bits) :
    hasRow R a = true ↔ listed rs (decodeNat a) := by
  rw [hasRow, anyF_decode hr (Q := fun r => decide (r.1 = decodeNat a))]
  · simp [listed]
  · intro t r ht
    rw [Option.some.inj (decode_pair_fields ht).1]

private theorem cross_iff {r s : Row} {a b : Bits} (hr : bitDecode a = some r)
    (hs : bitDecode b = some s) (D : Bits) :
    cross D (afterFrame a) (afterFrame b) = true ↔ meets (decodeNat D) r s := by
  obtain ⟨hx, hyz⟩ := decode_pair_fields (decode_pair_fields hr).2
  obtain ⟨hy, hz⟩ := decode_pair_fields hyz
  obtain ⟨hu, hvw⟩ := decode_pair_fields (decode_pair_fields hs).2
  obtain ⟨hv, hw⟩ := decode_pair_fields hvw
  simp only [cross, near, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Option.some.inj hx, Option.some.inj hy, Option.some.inj hz, Option.some.inj hu,
    Option.some.inj hv, Option.some.inj hw, meets, Fin.exists_fin_succ, or_assoc]
  simp only [Fin.exists_fin_zero, or_false]
  rfl

private theorem check_iff {N E K D L R : Bits} {n k d : ℕ} {es : List (ℕ × ℕ)}
    {l : List ℕ} {rs : List Row} (hn : decodeNat N = n) (he : bitDecode E = some es)
    (hk : decodeNat K = k) (hd : decodeNat D = d) (hl : bitDecode L = some l)
    (hr : bitDecode R = some rs) :
    check N E K D L R = true ↔ accepts (n, es, k) (d, l, rs) := by
  subst n k d
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, show decodeNat [] = 0 from rfl, nodupRaw_pair he,
    nodupRaw_nat hl, frameCountEq_decode hl, and_assoc, accepts]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ (and_congr_right fun _ => and_congr_right fun _ =>
      and_congr ?_ (and_congr ?_ ?_))
  · refine scan_iff he _ (fun t e ht => ?_)
    obtain ⟨ha, hb⟩ := decode_pair_fields ht
    simp only [checkEnd, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, arc_iff he, hasRow_iff hr,
      Option.some.inj ha, Option.some.inj hb, and_assoc, ne_eq]
  · exact scan_iff hl _ fun t a ht => by rw [decide_eq_true_eq, Option.some.inj ht]
  · refine scanPairs_iff hl _ (fun a u hu b v hv => ?_)
    rw [checkClique, Bool.or_eq_true, decide_eq_true_eq, edge_iff he, Option.some.inj hu,
      Option.some.inj hv, or_iff_not_imp_left]
  · refine scanPairs_iff hr _ (fun a r ha b s hb => ?_)
    rw [checkRows, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, Bool.eq_iff_iff, edge_iff he, cross_iff ha hb,
      Option.some.inj (decode_pair_fields ha).1, Option.some.inj (decode_pair_fields hb).1,
      or_iff_not_imp_left]

private theorem verify_iff {x y : Bits} {i : CliqueUnitThreeTrackInstance} {w : Cert}
    (hx : bitDecode x = some i) (hy : bitDecode y = some w) :
    verify (x, y) = true ↔ accepts i w := by
  obtain ⟨hn, hek⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hek
  obtain ⟨hd, hlr⟩ := decode_pair_fields hy
  obtain ⟨hl, hr⟩ := decode_pair_fields hlr
  simp only [verify, hx, hy, Option.isSome_some, Bool.true_and]
  exact check_iff (Option.some.inj hn) he (Option.some.inj hk) (Option.some.inj hd) hl hr

/-! ### Polynomial time -/

private theorem polyScanPairs {p : Bits → Bits → Bits → Bool} {c l : Bits → Bits}
    (hp : IsPolyTime fun s => p (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
      (afterFrame s)) (hc : IsPolyTime c) (hl : IsPolyTime l) :
    IsPolyTime fun s => scanPairs p (c s) (l s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold scanPairs
  apply polyAllF _ (polyPack hc hl) hl
  exact polyAllF (P := fun t b => p (firstFrame t) (afterFrame t) b) hp
    (polyPack (f.comp f) g) (f.comp g)

private theorem polyArc {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => inListRaw (E s) (delimit (a s) ++ b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  exact polyAnyF (P := pairEqRaw) (combine Bool.and (polyNatEq (f.comp f) (g.comp f))
    (polyNatEq (f.comp g) (g.comp g))) (polyPack ha hb) he

private theorem polyEdge {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => edge (E s) (a s) (b s) :=
  combine Bool.or (polyArc he ha hb) (polyArc he hb ha)

private theorem polyEnds : IsPolyTime fun s => checkEnd (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have n := f.comp f
  have e := (f.comp g).comp f
  have r := (f.comp g).comp g
  have a := g.comp f
  have b := g.comp g
  have row {x : Bits → Bits} (h : IsPolyTime x) :
      IsPolyTime fun s => hasRow (afterFrame (afterFrame (firstFrame s))) (x s) :=
    polyAnyF (P := fun a r => decide (decodeNat (firstFrame r) = decodeNat a))
      (polyNatEq (g.comp f) f) h r
  have bounds := combine Bool.and (polyNatLt a n) (polyNatLt b n)
  have noLoop := combine Bool.and bounds (polyNotB (polyNatEq a b))
  have valid := combine Bool.and noLoop (polyNotB (polyArc e b a))
  exact combine Bool.and (combine Bool.and valid (row a)) (row b)

private theorem polyNear {d a b : Bits → Bits} (hd : IsPolyTime d) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => near (d s) (a s) (b s) := by
  have p := polyNotB (polyNatLt (polyEncodeAdd hb hd) ha)
  have q := polyNotB (polyNatLt (polyEncodeAdd ha hd) hb)
  simpa only [near, decode_encodeNat, ← decide_not, not_lt] using combine Bool.and p q

private theorem polyRows : IsPolyTime fun s =>
    checkRows (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have d := (f.comp f).comp f
  have e := (f.comp f).comp g
  have u := (f.comp g).comp f
  have v := g.comp f
  have a := (f.comp g).comp g
  have b := g.comp g
  have h₀ := polyNear d (a.comp f) (b.comp f)
  have h₁ := polyNear d ((a.comp g).comp f) ((b.comp g).comp f)
  have h₂ := polyNear d ((a.comp g).comp g) ((b.comp g).comp g)
  exact combine Bool.or (polyNatEq u v) (combine (· == ·) (polyEdge e u v)
    (combine Bool.or (combine Bool.or h₀ h₁) h₂))

private theorem polyCheck {N E K D L R : Bits → Bits} (n : IsPolyTime N) (e : IsPolyTime E)
    (k : IsPolyTime K) (d : IsPolyTime D) (l : IsPolyTime L) (r : IsPolyTime R) :
    IsPolyTime fun s => check (N s) (E s) (K s) (D s) (L s) (R s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have h₁ := combine Bool.and (polyNatLt (polyConst []) k) (polyNotB (polyNatLt n k))
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyNatLt (polyConst []) d))
    (polyNodupRaw false e)
  have h₃ := combine Bool.and h₂ (polyAllF (P := checkEnd) polyEnds (polyPack n (polyPack e r)) e)
  have h₄ := combine Bool.and (combine Bool.and h₃ (polyNodupRaw true l)) (polyFrameCountEq k l)
  have h₅ := combine Bool.and h₄ (polyAllF (P := fun n a => decide (decodeNat a < decodeNat n))
    (polyNatLt g f) n l)
  have h₆ := polyScanPairs (p := checkClique) (combine Bool.or (polyNatEq (f.comp g) g)
    (polyEdge (f.comp f) (f.comp g) g)) e l
  exact combine Bool.and (combine Bool.and h₅ h₆)
    (polyScanPairs (p := checkRows) polyRows (polyPack d e) r)

/-- The verifier is polynomial-time on encoded pairs of bit strings. The unframing step follows
`CSLibExt.Complexity.NPComplete.CliqueHamiltonianMemNP` (`polyVerify`). -/
private theorem polyVerify : IsPolyTime verify := by
  have n := polyDecodable_nat
  have pair := polyDecodable_prod n n
  have input : PolyDecodable CliqueUnitThreeTrackInstance :=
    polyDecodable_prod n (polyDecodable_prod (polyDecodable_list pair) n)
  have cert : PolyDecodable Cert := polyDecodable_prod n (polyDecodable_prod (polyDecodable_list n)
    (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n pair))))
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have f := polyFirstFrame
  have g := polyAfterFrame
  have x := f.comp unframe
  have y := g.comp unframe
  have parse := combine Bool.and (input _ x) (cert _ y)
  have run := polyCheck (x.comp f) ((x.comp g).comp f) ((x.comp g).comp g)
    (y.comp f) ((y.comp g).comp f) ((y.comp g).comp g)
  refine polyFromRaw (combine Bool.and parse run) ?_
  rintro ⟨s, t⟩
  simp only [verify, show bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-- **CLIQUE on unit 3-track interval graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem cliqueUnitThreeTrack_mem_NP :
    cliqueUnitThreeTrackDec ∈ Cslib.Complexity.NP := by
  refine ⟨budget, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CliqueUnitThreeTrackInstance) x with
  | none => simp [cliqueUnitThreeTrackDec, hx, verify]
  | some i =>
    simp only [cliqueUnitThreeTrackDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hc⟩
      obtain ⟨w, hb, ha⟩ := complete hx hw hc
      exact ⟨bitEncode w, hb, (verify_iff hx (bitDecode_bitEncode w)).mpr ha⟩
    · rintro ⟨y, _, hy⟩
      cases hw : bitDecode (α := Cert) y with
      | none => simp [verify, hw] at hy
      | some w => exact sound ((verify_iff hx hw).mp hy)

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueUnitThreeTrackDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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

open BitstringEncoding BinaryNatEncoding
open Cslib.Complexity.PolyTimeKit Cslib.Complexity.PolynomialEncoding FrameLoop
open UnitMultiTrackIntervalRecognition (IsUnitMultiTrackIntervalGraph)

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

private theorem short {n x : ℕ} (hn : n.size ≤ x) (T : Finset (Fin n)) (ht : T.card ≤ 2 * x)
    (S : Finset (Fin n)) (hs : S.card ≤ T.card + 1) (f : Fin 3 → Fin n → ℕ)
    (hf : ∀ j v, f j v ≤ 2 * T.card * (2 * T.card + 1) + 2 * T.card) :
    (bitEncode (2 * T.card + 1, (S.image Fin.val).toList,
      T.toList.map fun v => (v.val, f 0 v, f 1 v, f 2 v))).length ≤ budget.eval x := by
  let m := 4 * x + 1
  let b := m * m + m
  have hv (v : Fin n) : v.val.size ≤ b := by
    have := Nat.size_le_size v.isLt.le
    unfold b m
    omega
  have hd : 2 * T.card + 1 ≤ m := by unfold m; omega
  have hnum (j v) : (f j v).size ≤ b := (size_le_self _).trans ((hf j v).trans
    (Nat.add_le_add (Nat.mul_le_mul (by omega) hd) (by omega)))
  have hL : (bitEncode (S.image Fin.val).toList).length ≤ m * (2 * b + 1) := by
    apply (list_nat_encode_length_le _ b ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
      exact hv v
    · rw [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective]
      omega
  have hR : (bitEncode (T.toList.map fun v => (v.val, f 0 v, f 1 v, f 2 v))).length ≤
      m * (2 * (7 * b + 3) + 1) := by
    apply (length_bitEncode_list_le (m := 7 * b + 3) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro r hr
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      simp only [length_bitEncode_prod, length_bitEncode]
      have := hv v
      have := hnum 0 v
      have := hnum 1 v
      have := hnum 2 v
      omega
    · rw [List.length_map, Finset.length_toList]
      omega
  have hd' : (2 * T.card + 1).size ≤ b := (size_le_self _).trans (hd.trans (Nat.le_add_left _ _))
  simp only [length_bitEncode_prod, length_bitEncode, budget, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hd'))
    (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hL)) hR)

private theorem complete {i : CliqueUnitThreeTrackInstance}
    (hw : WellFormed i) (hc : CliqueUnitThreeTrackFeasible i) :
    ∃ w, accepts i w ∧ (bitEncode w).length ≤ budget.eval (bitEncode i).length := by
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
  have hlen : i.2.1.length ≤ (bitEncode i).length :=
    decoded_middle_list_length_le (bitDecode_bitEncode i)
  have hi : i.1.size ≤ (bitEncode i).length := by
    rw [length_bitEncode_prod, length_bitEncode]
    omega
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
    ⟨hk, hkn, Nat.succ_pos _, he, ?_, Finset.nodup_toList _, ?_, ?_, ?_, ?_⟩,
    short hi T (ht.trans (Nat.mul_le_mul_left 2 hlen)) S small f hf⟩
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

/-! ### Polynomial time -/

attribute [local fun_prop] BinaryNatGcd.le2

private theorem meets_iff (d : ℕ) (r s : Row) : meets d r s ↔
    (r.2.1 ≤ s.2.1 + d ∧ s.2.1 ≤ r.2.1 + d) ∨ (r.2.2.1 ≤ s.2.2.1 + d ∧ s.2.2.1 ≤ r.2.2.1 + d) ∨
      (r.2.2.2 ≤ s.2.2.2 + d ∧ s.2.2.2 ≤ r.2.2.2 + d) := by
  simp [meets, coord, Fin.exists_fin_succ]

open Classical in
private theorem polyRaw_accepts :
    PolyRaw fun z : CliqueUnitThreeTrackInstance × Cert => decide (accepts z.1 z.2) := by
  simp only [accepts, linked, listed, meets_iff, ne_eq, ← or_iff_not_imp_left,
    ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or, Bool.decide_iff_dist, beq_eq_decide,
    decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **CLIQUE on unit 3-track interval graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem cliqueUnitThreeTrack_mem_NP :
    cliqueUnitThreeTrackDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hp := polyCanonical_prod hn hn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (β := Cert)
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list hp) hn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list hn)
      (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn hp)))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dp)))))
    (P := fun i => WellFormed i ∧ CliqueUnitThreeTrackFeasible i) (fun x => ?_) polyRaw_accepts
    (fun _ _ h => sound (of_decide_eq_true h)) budget fun i h => ?_
  · cases h : bitDecode (α := CliqueUnitThreeTrackInstance) x <;> simp [cliqueUnitThreeTrackDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack

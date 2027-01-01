/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KAnonymityDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# SAT reduces to k-ANONYMITY with entry suppression

The anonymity parameter and the suppression budget are part of the instance. The rows are
pairwise distinct and the alphabet is the natural numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KAnonymity

open Finset
open DensestKSubgraph (DensestKSubgraphFeasible DensestKSubgraphInstance)

/-! ### Rectangles of unsuppressed entries -/

private def entry (i : KAnonymityInstance) (v : Fin i.2.1.length) (a : Fin i.1) : ℕ :=
  (i.2.1.get v).getD a 0

private def kept (i : KAnonymityInstance) (s : Fin i.2.1.length → Fin i.1 → Bool) :=
  univ.filter fun p : Fin i.2.1.length × Fin i.1 => ¬ s p.1 p.2 = true

private theorem cell_count (i : KAnonymityInstance) (s : Fin i.2.1.length → Fin i.1 → Bool) :
    (univ.filter fun p : Fin i.2.1.length × Fin i.1 => s p.1 p.2 = true).card +
      (kept i s).card = i.2.1.length * i.1 := by
  rw [kept, card_filter_add_card_filter_not]
  simp

-- Keep a rectangle of zeroes. Both the chosen rows and their complement have size k.
private theorem of_rectangle (i : KAnonymityInstance) {k t : ℕ} (hn : i.2.1.length = 2 * k)
    (hk : i.2.2.1 = k) (hb : i.2.2.2 = 2 * k * i.1 - k * t)
    (R : Finset (Fin i.2.1.length)) (C : Finset (Fin i.1)) (hR : R.card = k)
    (hC : t ≤ C.card) (hz : ∀ v ∈ R, ∀ a ∈ C, entry i v a = 0) : KAnonymityFeasible i := by
  let s (v : Fin i.2.1.length) (a : Fin i.1) := decide (¬ (v ∈ R ∧ a ∈ C))
  refine ⟨s, ?_, fun v => ?_⟩
  · have he : kept i s = R ×ˢ C := by ext; simp [kept, s]
    have hc := cell_count i s
    rw [he, card_product, hR] at hc
    conv_rhs at hc => rw [hn]
    rw [hb]
    have := Nat.mul_le_mul_left k hC
    omega
  · rw [hk]
    by_cases hv : v ∈ R
    · rw [← hR]
      apply card_le_card
      intro w hw
      refine mem_filter.mpr ⟨mem_univ _, funext fun a => ?_⟩
      by_cases ha : a ∈ C
      · simpa [suppressed, s, hv, hw, ha, entry] using (hz _ hw _ ha).trans (hz _ hv _ ha).symm
      · simp [suppressed, s, ha]
    · have hrc : Rᶜ.card = k := by rw [card_compl, Fintype.card_fin, hR, hn]; omega
      rw [← hrc]
      apply card_le_card
      intro w hw
      refine mem_filter.mpr ⟨mem_univ _, funext fun a => ?_⟩
      simp [suppressed, s, hv, mem_compl.mp hw]

-- Every nonzero symbol identifies its row, so no such symbol can survive. A row with no
-- zeroes forces one class to be fully suppressed. Any other class fills all remaining slots.
private theorem rectangle_of (i : KAnonymityInstance) {k t : ℕ} (hn : i.2.1.length = 2 * k)
    (hk : i.2.2.1 = k) (hb : i.2.2.2 = 2 * k * i.1 - k * t)
    (hk₂ : 1 < k) (ht : 0 < t) (htm : t ≤ i.1)
    (hsym : ∀ v a, entry i v a = 0 ∨ entry i v a = v.val + 1)
    (hd : ∃ d, ∀ a, entry i d a ≠ 0) (hf : KAnonymityFeasible i) :
    ∃ R : Finset (Fin i.2.1.length), ∃ C : Finset (Fin i.1),
      R.card = k ∧ t ≤ C.card ∧ ∀ v ∈ R, ∀ a ∈ C, entry i v a = 0 := by
  classical
  obtain ⟨s, hcost, hgroup⟩ := hf
  let group (v : Fin i.2.1.length) := univ.filter fun w => suppressed i s w = suppressed i s v
  have size (v) : k ≤ (group v).card := hk ▸ hgroup v
  have zero (v a) (ha : ¬ s v a = true) : entry i v a = 0 := by
    obtain ⟨w, hw, hne⟩ := exists_mem_ne (hk₂.trans_le (size v)) v
    have he := congrFun (mem_filter.mp hw).2 a
    simp only [suppressed, ha] at he
    split at he
    · contradiction
    have h : w.val ≠ v.val := fun h => hne (Fin.ext h)
    have he' : entry i w a = entry i v a := Option.some.inj he
    rcases hsym w a with hw | hw <;> rcases hsym v a with hv | hv <;> omega
  obtain ⟨d, hd⟩ := hd
  have blank (w) (hw : w ∈ group d) (a) : s w a = true := by
    have h := congrFun (mem_filter.mp hw).2 a
    have hda : s d a = true := by_contra fun h => hd a (zero d a h)
    simpa [suppressed, hda] using h
  have hmin : k * t ≤ (kept i s).card := by
    have hc := cell_count i s
    conv_rhs at hc => rw [hn]
    rw [hb] at hcost
    have hle := Nat.mul_le_mul (show k ≤ 2 * k by omega) htm
    omega
  obtain ⟨⟨v, a⟩, hva⟩ := card_pos.mp ((Nat.mul_pos (by omega) ht).trans_le hmin)
  have ha : ¬ s v a = true := (mem_filter.mp hva).2
  have disj : Disjoint (group v) (group d) := by
    refine disjoint_left.mpr fun w hw hdw => ha (blank v ?_ a)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.symm.trans (mem_filter.mp hdw).2⟩
  have hcard : (group v ∪ group d).card = 2 * k := by
    have hle := card_le_univ (group v ∪ group d)
    rw [Fintype.card_fin] at hle
    rw [card_union_of_disjoint disj] at hle ⊢
    have := size v
    have := size d
    omega
  have hall : group v ∪ group d = univ :=
    eq_univ_of_card _ (hcard.trans (by rw [Fintype.card_fin, hn]))
  have hR : (group v).card = k := by
    rw [card_union_of_disjoint disj] at hcard
    have := size v
    have := size d
    omega
  let C := univ.filter fun b => ¬ s v b = true
  have same (w) (hw : w ∈ group v) (b) : s w b = true ↔ s v b = true := by
    have h := congrArg Option.isNone (congrFun (mem_filter.mp hw).2 b)
    cases hw' : s w b <;> cases hv' : s v b <;> simp [suppressed, hw', hv'] at h ⊢
  refine ⟨group v, C, hR, ?_, fun w hw b hb => zero w b fun h =>
    (mem_filter.mp hb).2 ((same w hw b).mp h)⟩
  have hsub : kept i s ⊆ group v ×ˢ C := by
    rintro ⟨w, b⟩ hw
    have hwb : ¬ s w b = true := (mem_filter.mp hw).2
    have hmem : w ∈ group v ∪ group d := hall.symm ▸ mem_univ w
    have hgw := (mem_union.mp hmem).resolve_right fun h => hwb (blank w h b)
    exact mem_product.mpr ⟨hgw, mem_filter.mpr ⟨mem_univ _, mt (same w hgw b).mpr hwb⟩⟩
  have hle := hmin.trans (card_le_card hsub)
  rw [card_product, hR] at hle
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-! ### The edge table -/

private abbrev Edge := ℕ × ℕ

private def cell (b v : ℕ) (e : Edge) : ℕ :=
  if v < b ∧ v ≠ e.1 ∧ v ≠ e.2 then 0 else v + 1

private def row (b : ℕ) (es : List Edge) (v : ℕ) := (v + 1) :: es.map (cell b v)

private def labels (es : List Edge) : List (Option Edge) := none :: es.map some

-- The first column distinguishes the rows. Among the first k + r rows, an edge column
-- carries zero except at its endpoints. All later rows contain only their own identifier.
-- The budget asks to keep at least k * t cells.
private abbrev table (k r t : ℕ) (es : List Edge) : KAnonymityInstance :=
  ((labels es).length, (List.range (2 * k)).map (row (k + r) es), k,
    2 * k * (labels es).length - k * t)

private theorem table_length (k r t : ℕ) (es : List Edge) :
    (table k r t es).2.1.length = 2 * k := by simp

private theorem table_wf (k r t : ℕ) (es : List Edge) : WellFormed (table k r t es) := by
  refine ⟨List.nodup_range.map ?_, ?_⟩
  · intro u v h
    exact Nat.succ.inj (List.cons.inj h).1
  · simp [row, labels]

private theorem table_entry (k r t : ℕ) (es : List Edge) (v : Fin (table k r t es).2.1.length)
    (a : Fin (labels es).length) :
    entry (table k r t es) v a = ((labels es).get a).elim (v.val + 1) (cell (k + r) v) := by
  have he : row (k + r) es v = (labels es).map
      (fun e => e.elim (v.val + 1) (cell (k + r) v)) := by simp [row, labels, Function.comp_def]
  have hv : (table k r t es).2.1.get v = row (k + r) es v := by
    rw [List.get_eq_getElem]
    simp [table]
  unfold entry
  rw [hv, he, List.getD_eq_getElem _ _ (by simp)]
  simp

private def inside (S : Finset ℕ) (e : Edge) : Bool := e.1 ∈ S && e.2 ∈ S

private def columns (es : List Edge) (S : Finset ℕ) :=
  univ.filter fun a => ((labels es).get a).elim false (inside S)

private theorem columns_card (es : List Edge) (S : Finset ℕ) :
    (columns es S).card = (es.filter (inside S)).length := by
  let p := fun e : Option Edge => e.elim false (inside S)
  have he := List.countP_ofFn (labels es).get p
  rw [List.ofFn_get] at he
  change (univ.filter fun a => p ((labels es).get a)).card = _
  rw [← he, ← List.countP_eq_length_filter, labels, List.countP_cons, List.countP_map]
  simp [p, Function.comp_def]

private theorem table_complete {n k r t : ℕ} {es : List Edge} (hn : n < k)
    (h : DensestKSubgraphFeasible (n, es, r, t)) : KAnonymityFeasible (table k r t es) := by
  classical
  obtain ⟨S, hS, hcard, fs, hsub, hsize, hends⟩ := h
  change S.card = r at hcard
  change t ≤ fs.length at hsize
  change fs.Sublist es at hsub
  have hs : S ⊆ range n := fun v hv => mem_range.mpr (hS v hv)
  have hr : r ≤ n := by simpa only [hcard, card_range] using card_le_card hs
  let P := range (k + r) \ S
  have hp : P.card = k := by
    unfold P
    rw [card_sdiff_of_subset (hs.trans (range_mono (by omega))), card_range, hcard]
    omega
  let R := P.preimage (Fin.val : Fin (table k r t es).2.1.length → ℕ) Fin.val_injective.injOn
  have hR : R.card = k := by
    have hmem (v) (hv : v ∈ P) : v ∈ Set.range (Fin.val : Fin (table k r t es).2.1.length → ℕ) := by
      have := mem_range.mp (mem_sdiff.mp hv).1
      exact ⟨⟨v, by rw [table_length]; omega⟩, rfl⟩
    unfold R
    rw [card_preimage, filter_true_of_mem hmem, hp]
  refine of_rectangle _ (table_length k r t es) rfl rfl R (columns es S) hR ?_ ?_
  · have hf : fs.filter (inside S) = fs := List.filter_eq_self.mpr fun e he => by
      simp [inside, (hends e he).1, (hends e he).2]
    rw [columns_card]
    exact hsize.trans (by simpa only [hf] using (hsub.filter (inside S)).length_le)
  · intro v hv a ha
    have hv' : v.val ∈ P := mem_preimage.mp hv
    obtain ⟨hv₁, hv₂⟩ := mem_sdiff.mp hv'
    rw [table_entry]
    have hcol : ((labels es).get a).elim false (inside S) = true := (mem_filter.mp ha).2
    cases hlabel : (labels es).get a with
    | none => rw [hlabel] at hcol; contradiction
    | some e =>
      rw [hlabel] at hcol
      have hs' : e.1 ∈ S ∧ e.2 ∈ S := by simpa [inside] using hcol
      have h₁ : v.val ≠ e.1 := fun h => hv₂ (h ▸ hs'.1)
      have h₂ : v.val ≠ e.2 := fun h => hv₂ (h ▸ hs'.2)
      simp [cell, mem_range.mp hv₁, h₁, h₂]

private theorem table_sound {n k r t : ℕ} {es : List Edge} (hn : n < k) (hk : 1 < k)
    (hr : r ≤ n) (ht : t ≤ es.length) (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hf : KAnonymityFeasible (table k r t es)) : DensestKSubgraphFeasible (n, es, r, t) := by
  by_cases ht₀ : t = 0
  · exact ⟨range r, fun v hv => (mem_range.mp hv).trans_le hr, card_range _, [],
      List.nil_sublist _, ht₀.le, by simp⟩
  have hsym (v : Fin (table k r t es).2.1.length) (a : Fin (labels es).length) :
      entry (table k r t es) v a = 0 ∨ entry (table k r t es) v a = v.val + 1 := by
    rw [table_entry]
    cases (labels es).get a with
    | none => exact Or.inr rfl
    | some e => simp only [Option.elim, cell]; split <;> simp
  let d : Fin (table k r t es).2.1.length := ⟨k + r, by rw [table_length]; omega⟩
  have hd (a) : entry (table k r t es) d a ≠ 0 := by
    rw [table_entry]
    cases (labels es).get a <;> simp [cell, d]
  obtain ⟨R, C, hR, hC, hz⟩ := rectangle_of _ (table_length k r t es) rfl rfl hk
    (Nat.pos_of_ne_zero ht₀) (by simp [labels]; omega) hsym ⟨d, hd⟩ hf
  obtain ⟨a, ha⟩ := card_pos.mp ((Nat.pos_of_ne_zero ht₀).trans_le hC)
  have zero_iff (v : ℕ) (e : Edge) :
      cell (k + r) v e = 0 ↔ v < k + r ∧ v ≠ e.1 ∧ v ≠ e.2 := by simp [cell]
  let U := R.image Fin.val
  have hU : U ⊆ range (k + r) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    have hz' := hz w hw a ha
    rw [table_entry] at hz'
    cases hl : (labels es).get a with
    | none => rw [hl] at hz'; exact (Nat.succ_ne_zero _ hz').elim
    | some e =>
      rw [hl] at hz'
      exact mem_range.mpr ((zero_iff w e).mp hz').1
  have hsmall : (range n \ U).card ≤ r := by
    have hsub : range n \ U ⊆ range (k + r) \ U :=
      sdiff_subset_sdiff (range_mono (by omega)) (Subset.refl _)
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset hU, card_range, show U.card = k from
      (card_image_of_injective _ Fin.val_injective).trans hR] at hc
    omega
  obtain ⟨S, hsub, hs, hsc⟩ := exists_subsuperset_card_eq (sdiff_subset (s := range n)
    (t := U)) hsmall (by simpa using hr)
  have hcols : C ⊆ columns es S := by
    intro b hb
    have hz' (v) (hv : v ∈ R) := hz v hv b hb
    simp only [table_entry] at hz'
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases hl : (labels es).get b with
    | none =>
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < R.card by omega)
      rw [hl] at hz'
      simpa using hz' v hv
    | some e =>
      have hem : e ∈ es := by
        have := List.get_mem (labels es) b
        rw [hl] at this
        simpa [labels] using this
      rw [hl] at hz'
      have avoid (v) (hv : v ∈ R) : v.val ≠ e.1 ∧ v.val ≠ e.2 :=
        ((zero_iff v e).mp (hz' v hv)).2
      have left : e.1 ∉ U := by
        intro h
        obtain ⟨v, hv, hve⟩ := mem_image.mp h
        exact (avoid _ hv).1 hve
      have right : e.2 ∉ U := by
        intro h
        obtain ⟨v, hv, hve⟩ := mem_image.mp h
        exact (avoid _ hv).2 hve
      have h₁ := hsub (mem_sdiff.mpr ⟨mem_range.mpr (he e hem).1, left⟩)
      have h₂ := hsub (mem_sdiff.mpr ⟨mem_range.mpr (he e hem).2, right⟩)
      simp [inside, h₁, h₂]
  refine ⟨S, fun _ hv => mem_range.mp (hs hv), hsc, es.filter (inside S),
    List.filter_sublist, hC.trans ((card_le_card hcols).trans_eq (columns_card es S)), ?_⟩
  intro e he'
  simpa [inside] using (List.mem_filter.mp he').2

/-! ### Transforming the encodings -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding

private def graphData (x : List Bool) : DensestKSubgraphInstance :=
  (bitDecode (cliqueToDensest x)).elim (0, [], 1, 0) id

private def output (k : ℕ) (g : DensestKSubgraphInstance) : List Bool :=
  if g.1 < g.2.2.1 ∨ g.2.1.length < g.2.2.2 then []
  else bitEncode (table k g.2.2.1 g.2.2.2 g.2.1)

private def reduce (x : List Bool) := output x.length (graphData x)

open BinaryNatArith (natAdd_raw natMul_raw natSub_raw)
open FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst)

private theorem polyGraphData : PolyRaw graphData := by
  have hcan : PolyCanonical DensestKSubgraphInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hdec : PolyDecodable DensestKSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  exact PolyRaw.of_bits
    (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
      (PolyRaw.decodeElim hcan hdec PolyRaw.id (0, [], 1, 0)))

private theorem polyCell : PolyRaw (fun p : (ℕ × ℕ) × Edge => cell p.1.1 p.1.2 p.2) := by
  have hv : PolyRaw (fun p : (ℕ × ℕ) × Edge => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hb : PolyRaw (fun p : (ℕ × ℕ) × Edge => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hu : PolyRaw (fun p : (ℕ × ℕ) × Edge => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hw : PolyRaw (fun p : (ℕ × ℕ) × Edge => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have h := PolyRaw.boolOp (fun b c => b && !c) ((hv.pair hb).comp PolyRaw.natLt)
    (PolyRaw.boolOp Bool.or ((hv.pair hu).comp PolyRaw.natEq) ((hv.pair hw).comp PolyRaw.natEq))
  exact (PolyRaw.ite h (PolyRaw.const 0) (hv.comp PolyRaw.succ)).congr fun p => by
    simp [cell]

private theorem polyRow : PolyRaw (fun p : (ℕ × List Edge) × ℕ => row p.1.1 p.1.2 p.2) := by
  have hv : PolyRaw (fun p : (ℕ × List Edge) × ℕ => p.2) := PolyRaw.snd
  have hb : PolyRaw (fun p : (ℕ × List Edge) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hes : PolyRaw (fun p : (ℕ × List Edge) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hctx : PolyRaw (fun q : ((ℕ × List Edge) × ℕ) × Edge => ((q.1.1.1, q.1.2), q.2)) :=
    (PolyRaw.fst.comp (hb.pair hv)).pair PolyRaw.snd
  have hcells := PolyRaw.listMap (f := fun (p : (ℕ × List Edge) × ℕ) => cell p.1.1 p.2)
    hes (hctx.comp polyCell)
  exact PolyRaw.cons (hv.comp PolyRaw.succ) hcells

private theorem polyRows : PolyRaw (fun x : List Bool =>
    (List.range (2 * x.length)).map (row (x.length + (graphData x).2.2.1) (graphData x).2.1)) := by
  have add : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := natAdd_raw
  have mul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := natMul_raw
  have hk : PolyRaw (fun x : List Bool => x.length) := PolyRaw.length
  have hes := (polyGraphData.comp PolyRaw.snd).comp PolyRaw.fst
  have hr := ((polyGraphData.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hb := (hk.pair hr).comp add
  have hrows := ((PolyRaw.const 2).pair hk).comp mul
  have hindices := hrows.range (Polynomial.C 2 * Polynomial.X) (fun x => by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul_left _ (PolyRaw.length_le_encode_list x))
  have hctx : PolyRaw (fun p : List Bool × ℕ =>
      ((p.1.length + (graphData p.1).2.2.1, (graphData p.1).2.1), p.2)) :=
    (PolyRaw.fst.comp (hb.pair hes)).pair PolyRaw.snd
  exact PolyRaw.listMap (f := fun (x : List Bool) =>
    row (x.length + (graphData x).2.2.1) (graphData x).2.1) hindices (hctx.comp polyRow)

private theorem polyReduce : IsPolyTime reduce := by
  have mul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := natMul_raw
  have sub : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) := natSub_raw
  have hk : PolyRaw (fun x : List Bool => x.length) := PolyRaw.length
  have hn := polyGraphData.comp PolyRaw.fst
  have hes := (polyGraphData.comp PolyRaw.snd).comp PolyRaw.fst
  have hrt := (polyGraphData.comp PolyRaw.snd).comp PolyRaw.snd
  have hr := hrt.comp PolyRaw.fst
  have ht := hrt.comp PolyRaw.snd
  have hrows := ((PolyRaw.const 2).pair hk).comp mul
  have hm := hes.comp PolyRaw.length
  have hw := hm.comp PolyRaw.succ
  have hbudget := (((hrows.pair hw).comp mul).pair ((hk.pair ht).comp mul)).comp sub
  have htab : PolyRaw (fun x : List Bool =>
      table x.length (graphData x).2.2.1 (graphData x).2.2.2 (graphData x).2.1) :=
    (hw.pair (polyRows.pair (hk.pair hbudget))).congr fun x => by simp [table, labels]
  have hbad := PolyRaw.boolOp Bool.or ((hn.pair hr).comp PolyRaw.natLt)
    ((hm.pair ht).comp PolyRaw.natLt)
  unfold reduce output
  simpa only [Function.comp_def, Bool.or_eq_true, decide_eq_true_eq] using
    polyIte hbad.isPolyTime (polyConst []) (htab.isPolyTime.comp polyEncode)

private theorem output_correct {k n r t : ℕ} {es : List Edge} (hn : n < k) (hk : 1 < k)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    DensestKSubgraphFeasible (n, es, r, t) ↔
      kAnonymityDec (output k (n, es, r, t)) = true := by
  have reject : kAnonymityDec [] = false := rfl
  simp only [output]
  split
  · rename_i hbad
    rw [reject, Bool.false_eq_true, iff_false]
    rintro ⟨S, hs, hc, fs, hsub, hsize, _⟩
    have hsn : S ⊆ range n := fun _ hv => mem_range.mpr (hs _ hv)
    have h₁ := card_le_card hsn
    rw [card_range, hc] at h₁
    exact hbad.elim (not_lt_of_ge h₁) (not_lt_of_ge (hsize.trans hsub.length_le))
  · rename_i hgood
    push Not at hgood
    simp only [kAnonymityDec, bitDecode_bitEncode, decide_eq_true_eq, table_wf, true_and]
    exact ⟨table_complete hn, table_sound hn hk hgood.1 hgood.2 he⟩

private theorem reduce_correct (x : List Bool) : cliqueDec x = kAnonymityDec (reduce x) := by
  unfold reduce graphData cliqueToDensest
  cases hx : decodeKG x with
  | none => exact kgDec_of_decodeKG_eq_none hx
  | some g =>
    obtain ⟨r, n, bs⟩ := g
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    unfold cliqueDec
    rw [kgDec_encodeKG_eq_true]
    by_cases hb : bs.length = (pairs n).length
    · simp only [hb, true_and, ite_true, bitDecode_bitEncode, Option.elim_some, id_eq,
        ← feasible_edges_iff hb]
      apply output_correct
      · simp [encodeKG]; omega
      · simp [encodeKG]; omega
      · intro e he
        obtain ⟨h₁, h₂⟩ := edge_increasing he
        exact ⟨h₁.trans h₂, h₂⟩
    · simp only [hb, false_and, ite_false]
      exact iff_of_false id (by change false ≠ true; decide)

/-- **SAT reduces to k-ANONYMITY with entry suppression.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Meyerson and Williams (2004), Theorem 3.1. -/
public theorem satDec_polyManyOneRed_kAnonymity :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kAnonymityDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.KAnonymity

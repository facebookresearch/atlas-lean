/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT reduces to BICLIQUE EDGE COVER

Use the SAT-to-3-COLOR reduction and the edge-list transducer from `GraphColoring.Hardness`.
Pad the resulting loop-free graph with isolated vertices to a size `n` computed from the
unary input length. On both shores, make an ordinary vertex `i` and an auxiliary vertex
`n + i` for each of the `n` vertices. Put in both diagonals and the edge from `i` to `n + i`.
For `j ≠ i` with `(i, j)` absent from the input edge list,
join both `i` and `n + i` to `j`. Only the listed orientation needs to forbid a pair from
receiving the same color.

The auxiliary diagonal forces `n` distinct bicliques, none of which can cover an ordinary
diagonal edge. These `n` bicliques can cover everything off the ordinary diagonal, leaving
three bicliques for the color classes. The construction and proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability

private def cell (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) : List (ℕ × ℕ) :=
  if i = j then [(i, i), (i, n + i), (n + i, n + i)]
  else if (i, j) ∈ es then [] else [(i, j), (n + i, j)]

private def edges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n ×ˢ List.range n).flatMap fun p => cell n es p.1 p.2

private def target (n : ℕ) (es : List (ℕ × ℕ)) : BicliqueEdgeCoverInstance :=
  (n + n, n + n, edges n es, n + 3)

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_edges {a b : ℕ} : (a, b) ∈ edges n es ↔
    ∃ i < n, (a = i ∧ b = i) ∨ ((a = i ∨ a = n + i) ∧
      (b = n + i ∨ (b < n ∧ i ≠ b ∧ (i, b) ∉ es))) := by
  simp only [edges, List.mem_flatMap, Prod.exists, List.mem_product, List.mem_range]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, h⟩
    refine ⟨i, hi, ?_⟩
    unfold cell at h
    split at h
    · simp at h
      tauto
    · split at h
      · simp at h
      · simp only [List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rintro ⟨i, hi, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨ha, rfl | ⟨hb, hne, he⟩⟩
    · exact ⟨_, _, ⟨hi, hi⟩, by simp [cell]⟩
    · exact ⟨_, _, ⟨hi, hi⟩, by simp [cell]; tauto⟩
    · exact ⟨_, _, ⟨hi, hb⟩, by simp [cell, hne, he]; tauto⟩

private theorem wellFormed_target : WellFormed (target n es) := by
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · rintro ⟨i, j⟩ h
      simp at h
      dsimp only
      unfold cell
      split <;> [skip; split] <;> simp <;> omega
    · apply (List.nodup_range.product List.nodup_range).imp_of_mem
      rintro ⟨i, j⟩ ⟨k, l⟩ hij hkl hne ⟨a, b⟩ h₁ h₂
      have loc {u v : ℕ} (h : (a, b) ∈ cell n es u v) :
          (a = u ∨ a = n + u) ∧ (b = v ∨ b = n + v) := by
        unfold cell at h
        split at h
        · subst v; simp at h; tauto
        · split at h <;> simp at h
          tauto
      have := loc h₁
      have := loc h₂
      simp at hij hkl hne
      omega
  · rintro ⟨a, b⟩ h
    obtain ⟨i, hi, h⟩ := mem_edges.mp h
    change a < n + n ∧ b < n + n
    omega

private theorem cover_of_coloring (c : ℕ → Fin 3) (hc : ColProper c es) :
    BicliqueEdgeCoverFeasible (target n es) := by
  let row (i : ℕ) := ([i, n + i], (n + i) ::
    (List.range n).filter fun j => decide (i ≠ j ∧ (i, j) ∉ es))
  let group (k : Fin 3) := (List.range n).filter fun i => decide (c i = k)
  let groups := (List.finRange 3).map fun k => (group k, group k)
  refine ⟨(List.range n).map row ++ groups, by simp [groups, target], ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range] at hi
      constructor <;> intro u hu <;> simp [row, target] at hu ⊢ <;> omega
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      constructor <;> intro u hu <;> simp [group, target] at hu ⊢ <;> omega
  · rintro ⟨a, b⟩ hab
    obtain ⟨i, hi, h⟩ := mem_edges.mp hab
    rcases h with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
    · refine ⟨(group (c b), group (c b)), List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_finRange (c b), rfl⟩),
        by simp [group, hi], by simp [group, hi], ?_⟩
      intro u hu v hv
      simp only [group, List.mem_filter, List.mem_range, decide_eq_true_eq] at hu hv
      apply mem_edges.mpr
      refine ⟨u, hu.1, ?_⟩
      by_cases h : u = v
      · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨hv.1, h, fun he =>
          hc (u, v) he (hu.2.trans hv.2.symm)⟩⟩
    · refine ⟨row i, List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
        by simpa [row] using ha, by simpa [row] using hb, ?_⟩
      intro u hu v hv
      exact mem_edges.mpr ⟨i, hi, Or.inr ⟨by simpa [row] using hu, by simpa [row] using hv⟩⟩

private theorem coloring_of_cover (h : BicliqueEdgeCoverFeasible (target n es))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : ∃ c, ColProper c es := by
  classical
  obtain ⟨bs, hlen, -, hcover⟩ := h
  change bs.length ≤ n + 3 at hlen
  have diag (i : ℕ) (hi : i < n + n) : (i, i) ∈ edges n es := by
    apply mem_edges.mpr
    by_cases h : i < n
    · exact ⟨i, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i - n, by omega, Or.inr ⟨Or.inr (by omega), Or.inl (by omega)⟩⟩
  -- Choose only bicliques certified complete by the coverage condition: the definition
  -- imposes no such condition on unused members of the list.
  choose! p hp hl hr hrect using fun i hi => hcover (i, i) (diag i hi)
  have cross {i j : ℕ} (hi : i < n + n) (hj : j < n + n) (he : p i = p j) :
      (i, j) ∈ edges n es :=
    hrect i hi i (hl i hi) j (he.symm ▸ hr j hj)
  let aux := (Finset.range n).image fun i => p (n + i)
  have haux : aux ⊆ bs.toFinset := by
    intro b h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (hp _ (Nat.add_lt_add_left (Finset.mem_range.mp hi) n))
  have hcard : aux.card = n := by
    unfold aux
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    obtain ⟨k, hk, h⟩ := mem_edges.mp (cross (by omega) (by omega) he)
    omega
  let free := bs.toFinset \ aux
  have hfree : free.card ≤ 3 := by
    have he : free.card + aux.card = bs.toFinset.card := Finset.card_sdiff_add_card_eq_card haux
    have := bs.toFinset_card_le
    omega
  have hmem (i : ℕ) (hi : i < n) : p i ∈ free := by
    refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hp i (by omega)), ?_⟩
    intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hj
    obtain ⟨k, hk, h₁⟩ := mem_edges.mp (cross (by omega) (by omega) he)
    obtain ⟨l, hl, h₂⟩ := mem_edges.mp (cross (by omega) (by omega) he.symm)
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥free ≤ Fintype.card (Fin 3) by simpa)
  refine ⟨fun i => if hi : i < n then f ⟨p i, hmem i hi⟩ else 0, ?_⟩
  rintro ⟨i, j⟩ he hij
  obtain ⟨hi, hj, hne⟩ := hb (i, j) he
  simp only [dite_eq_left hi, dite_eq_left hj] at hij
  have heq : p i = p j := congrArg Subtype.val (f.injective hij)
  obtain ⟨k, hk, h⟩ := mem_edges.mp (cross (by omega) (by omega) heq)
  have : k = i := by omega
  subst k
  rcases h with ⟨-, rfl⟩ | ⟨-, h | ⟨-, -, h⟩⟩
  · exact hne rfl
  · omega
  · exact h he

/-! ### Writing a polynomial-time output for every index in a unary range -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyLengthLe polySize)

private abbrev Bits := List Bool

-- A state contains a framed input `w` (context followed by a unary countdown), framed
-- padding and the output so far. Each step spends padding to prepend the next output.
private noncomputable def padded (p : Polynomial ℕ) (w acc : Bits) : Bits :=
  delimit w ++ (delimit (List.replicate (w.length * p.eval w.length) false) ++ acc)

private noncomputable def advance (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  let w := firstFrame s
  let next := delimit (firstFrame w) ++ (afterFrame w).tail
  padded p next (f next ++ afterFrame (afterFrame s))

-- On arbitrary strings, not just correctly padded states, forbid any length increase.
private noncomputable def step (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  if (afterFrame (firstFrame s)).isEmpty then s
  else if decide ((advance p f s).length ≤ s.length) then advance p f s else s

private theorem polyStep (p : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (step p f) := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hn := polyPack (polyFirstFrame.comp polyFirstFrame)
    ((polyFirstFrame.comp polyAfterFrame).comp polyTail)
  have hpad := polySize (Polynomial.X * p)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hpad
  have ha : IsPolyTime (advance p f) := polyPack hn (polyPack (hn.comp hpad)
    (polyAppend (hn.comp hf) (polyAfterFrame.comp polyAfterFrame)))
  exact polyIte ((polyFirstFrame.comp polyAfterFrame).comp polyIsEmpty) hid
    (polyIte ((polyPair hid ha).comp polyLengthLe) ha hid)

-- If `p` bounds the output length on a word of length `m`, the drop in padding from
-- `(m + 1) * p(m + 1)` to `m * p(m)` pays for that output. Thus the guard never blocks
-- a step of the countdown. The final state remains fixed during any extra iterations.
private theorem run_range (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (h : ∀ w : Bits, (f (firstFrame w) (afterFrame w).length).length ≤ p.eval w.length)
    (c xs acc : Bits) (k : ℕ) (hk : xs.length ≤ k) :
    afterFrame (afterFrame ((step p (fun w => f (firstFrame w) (afterFrame w).length))^[k]
      (padded p (delimit c ++ xs) acc))) = (List.range xs.length).flatMap (f c) ++ acc := by
  induction k generalizing xs acc with
  | zero =>
    have : xs = [] := by simpa using hk
    simp [this, padded]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have hnil : ∀ g, step p g (padded p (delimit c ++ []) acc) =
          padded p (delimit c ++ []) acc := by
        intro g
        simp only [step, padded, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ite_true]
      rw [hnil, ih [] acc (by simp)]
    | cons b xs =>
      let w := delimit c ++ xs
      have hlen : (padded p w (f c xs.length ++ acc)).length ≤
          (padded p (delimit c ++ b :: xs) acc).length := by
        have he : (delimit c ++ b :: xs).length = w.length + 1 := by simp [w, Nat.add_assoc]
        have hf : (f c xs.length).length ≤ p.eval w.length := by simpa [w] using h w
        have hp : p.eval w.length ≤ p.eval (w.length + 1) :=
          TM2Composition.eval_mono p (Nat.le_succ w.length)
        have hm := Nat.mul_le_mul_left w.length hp
        have len (a r : Bits) : (padded p a r).length =
            2 * a.length + 1 + (2 * (a.length * p.eval a.length) + 1 + r.length) := by
          simp [padded]
        have ha : (f c xs.length ++ acc).length = (f c xs.length).length + acc.length :=
          List.length_append
        rw [len, len, he, Nat.succ_mul w.length, ha]
        omega
      have hs : step p (fun s => f (firstFrame s) (afterFrame s).length)
          (padded p (delimit c ++ b :: xs) acc) = padded p w (f c xs.length ++ acc) := by
        simp only [step, advance, padded, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ite_false, List.tail_cons, w]
        exact ite_eq_left (decide_eq_true hlen)
      rw [hs, ih xs _ (by simpa using hk)]
      simp [List.range_succ, List.append_assoc]

private theorem polyRange {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => (List.range (xs s).length).flatMap (f (c s)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hpad := polySize (Polynomial.X * p)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hpad
  have hw := polyPack hc hx
  have hi : IsPolyTime fun s => padded p (delimit (c s) ++ xs s) [] :=
    polyPack hw (polyPack (hw.comp hpad) (polyConst []))
  have hit := (polyStep p hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · omega
    · split
      · rename_i h
        rw [decide_eq_true_eq] at h
        omega
      · omega)
  convert (hi.comp hit).comp (polyAfterFrame.comp polyAfterFrame) using 2 with s
  simp only [Function.comp_apply]
  rw [run_range p f hp, List.append_nil]
  simp only [length_bitEncode_bits, padded, List.length_append, length_delimit]
  omega

/-! ### Writing the canonical instance -/

/-- Convert a unary count to the binary code of the count. The host setup follows
`CardinalitySubsetSum.polyFramedLength` in `Computability/Complexity/Karp/CardinalitySubsetSum`,
here using `UnaryNat.run_raw` to emit the payload without a frame. -/
private theorem polyLength : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨v, U, hr, ho, -⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, U, by simpa [S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

-- Default to the empty graph on malformed edge lists, so that the running-time proof
-- applies to arbitrary strings, independently of the range of the preceding reduction.
private def readEdges (x : Bits) : List (ℕ × ℕ) := (bitDecode x).getD []

private theorem polyMem {e i j : Bits → Bits} (he : IsPolyTime e)
    (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime fun s => decide (((i s).length, (j s).length) ∈ readEdges (e s)) := by
  let same (a b : Bits) :=
    decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))
  have test : IsPolyTime fun s => same (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  have hv := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat) e he
  have ha := polyAnyF (P := same) test (polyPack (hi.comp polyLength) (hj.comp polyLength)) he
  convert IsPolyTime.combine Bool.and hv ha using 2 with s
  unfold readEdges
  cases hd : bitDecode (α := List (ℕ × ℕ)) (e s) with
  | none => simp
  | some es =>
    simp only [Option.isSome_some, Bool.true_and, Option.getD_some, Function.comp_apply]
    rw [anyF_decode (Q := fun p => decide (((i s).length, (j s).length) = p)) hd]
    · apply Bool.eq_iff_iff.mpr
      simp
    · rintro b ⟨u, v⟩ hb
      obtain ⟨hu, hv⟩ := decode_pair_fields hb
      change some (decodeNat (firstFrame b)) = some u at hu
      change some (decodeNat (afterFrame b)) = some v at hv
      simp [same, Option.some.inj hu, Option.some.inj hv, decode_encodeNat]

private theorem polyCell {e m i j : Bits → Bits} (he : IsPolyTime e) (hm : IsPolyTime m)
    (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime fun s =>
      bitEncode (cell (m s).length (readEdges (e s)) (i s).length (j s).length) := by
  have hEq : IsPolyTime fun s => decide ((i s).length = (j s).length) := by
    simpa [Function.comp_def, decode_encodeNat] using polyNatEq (hi.comp polyLength)
      (hj.comp polyLength)
  have a := hi.comp polyLength
  have b := hj.comp polyLength
  have u : IsPolyTime fun s => bitEncode ((m s).length + (i s).length) := by
    simpa only [Function.comp_def, List.length_append] using (polyAppend hm hi).comp polyLength
  have hd := polyPack (polyPack a a) (polyPack (polyPack a u)
    (polyPack (polyPack u u) (polyConst [])))
  have ho := polyPack (polyPack a b) (polyPack (polyPack u b) (polyConst []))
  convert polyIte hEq hd (polyIte (polyMem he hi hj) (polyConst []) ho) using 2 with s
  simp only [cell, decide_eq_true_eq]
  split <;> [rfl; split <;> rfl]

-- Apply the range construction twice. The outer loop keeps the vertex count and edge list;
-- the inner one also keeps the row index, so the cell test sees both indices in unary.
private theorem polyEdges {m e : Bits → Bits} (hm : IsPolyTime m) (he : IsPolyTime e) :
    IsPolyTime fun s => bitEncode (edges (m s).length (readEdges (e s))) := by
  let row (c : Bits) (i : ℕ) := (List.range (firstFrame c).length).flatMap fun j =>
    bitEncode (cell (firstFrame c).length (readEdges (afterFrame c)) i j)
  have hr : IsPolyTime fun s => row (firstFrame s) (afterFrame s).length := by
    have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
    refine polyRange (f := fun t j => bitEncode (cell (firstFrame (firstFrame t)).length
      (readEdges (afterFrame (firstFrame t))) (afterFrame t).length j)) ?_ hid
      (polyFirstFrame.comp polyFirstFrame)
    have hc := polyFirstFrame.comp polyFirstFrame
    exact polyCell (hc.comp polyAfterFrame) (hc.comp polyFirstFrame)
      (polyFirstFrame.comp polyAfterFrame) polyAfterFrame
  convert polyRange (f := row) hr (polyPack hm he) hm using 2 with s
  simp only [row, firstFrame_delimit, afterFrame_delimit]
  change bitEncode (((List.range (m s).length).product (List.range (m s).length)).flatMap
    fun p => cell (m s).length (readEdges (e s)) p.1 p.2) = _
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.product,
    List.flatMap_assoc, List.flatMap_map]

-- Use the edge-list field of the GRAPH COLORING transducer. Twice the length of its unary
-- input suffices for the new graph's vertices; additional isolated vertices do not matter.
private def reduce (x : Bits) : Bits :=
  bitEncode (target (x ++ x).length
    (readEdges (firstFrame (afterFrame (GraphColoring.Transducer.convF x)))))

private theorem polyReduce : IsPolyTime reduce := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hm := polyAppend hid hid
  have he := (GraphColoring.Transducer.isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  have hn : IsPolyTime fun x : Bits => bitEncode ((x ++ x).length + (x ++ x).length) := by
    simpa only [Function.comp_def, List.length_append] using (polyAppend hm hm).comp polyLength
  have hk : IsPolyTime fun x : Bits => bitEncode ((x ++ x).length + 3) := by
    simpa only [Function.comp_def, List.length_append, List.length_cons, List.length_nil]
      using (polyAppend hm (polyConst [false, false, false])).comp polyLength
  exact polyPack hn (polyPack hn (polyPack (polyEdges hm he) hk))

private theorem reduce_correct (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = bicliqueEdgeCoverDec (reduce (encodeE n es)) := by
  let m := (encodeE n es ++ encodeE n es).length
  let gs := GraphColoring.Hardness.gad n es
  have hsize : n + 3 * es.length ≤ m := by
    have he : 2 * es.length ≤ (edgeBits es).length := by
      clear hb
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
    simp only [m, List.length_append, encodeE_eq, List.length_replicate, List.length_cons]
    omega
  have hfields : reduce (encodeE n es) = bitEncode (target m gs) := by
    rw [reduce, GraphColoring.Hardness.convF_encodeE]
    change bitEncode (target m (readEdges (firstFrame (afterFrame
      (delimit (bitEncode (n + 3 * es.length)) ++ (delimit (bitEncode gs) ++ bitEncode (3 : ℕ)))))))
      = _
    simp [readEdges]
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (GraphColoring.Hardness.gad_good n es n le_rfl hr).2
  have hgs : ∀ e ∈ gs, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨-, hu, hv, hne, -⟩ := hg e he
    exact ⟨hu, hv, hne⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb, hfields]
  change (edgeGraph (n + 3 * es.length) gs).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hgs]
  simp only [bicliqueEdgeCoverDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed_target,
    true_and]
  exact ⟨fun ⟨c, hc⟩ => cover_of_coloring c hc, fun h => coloring_of_cover h fun e he =>
    ⟨(hgs e he).1.trans_le hsize, (hgs e he).2.1.trans_le hsize, (hgs e he).2.2⟩⟩

/-- **SAT reduces to BICLIQUE EDGE COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BICLIQUE COVER. -/
public theorem satDec_polyManyOneRed_bicliqueEdgeCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bicliqueEdgeCoverDec := by
  refine ⟨reduce ∘ reduceCol, isPolyTime_reduceCol.comp polyReduce, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact reduce_correct hb

end MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

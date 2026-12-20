/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT reduces to covering by complete bipartite subgraphs

Use the graph produced by the SAT to 3-COLOR reduction. For each vertex `i`, make two
rows `i, n + i` and two columns `2n + i, 3n + i`. Row `i` meets column `2n + i` on the
diagonal. Both rows meet the private column `3n + i` and the columns `2n + j` for which
`j ≠ i` and `(i, j)` is absent from the input list.

The private edges `(n + i, 3n + i)` force `n` distinct bicliques, none of which can cover
a diagonal edge. Conversely, one biclique per private edge suffices to cover everything
except the diagonal. The remaining budget of three covers the diagonal exactly when the
original graph admits a proper three-coloring.

The binary length conversion uses `PolynomialEncoding.UnaryNat.run_raw` with the host
construction for counting input bits as in `Karp.CardinalitySubsetSum` (there framed).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

/-! ### Enumerating a unary range in polynomial time

The counter goes down, so we prepend each chunk to the output. The padding has length
`m * q(m)` where `m` is the length of the framed context followed by the counter and `q`
bounds a chunk's length. Decrementing the counter pays for the entire next chunk. The
length check makes iteration safe even on states with missing padding.
-/

private noncomputable def buffer (q : Polynomial ℕ) (c t acc : Bits) : Bits :=
  delimit c ++ (delimit t ++ (delimit (List.replicate
    ((Polynomial.X * q).eval (delimit c ++ t).length) false) ++ acc))

private noncomputable def advance (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let t := (firstFrame (afterFrame s)).tail
  buffer q c t (f c t.length ++ afterFrame (afterFrame (afterFrame s)))

private noncomputable def tick (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if decide ((advance q f s).length ≤ s.length) then advance q f s else s

private theorem enumerate (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (c : Bits)
    (hb : ∀ t : Bits, (f c t.length).length ≤ q.eval (delimit c ++ t).length)
    (t acc : Bits) (k : ℕ) (hk : t.length ≤ k) :
    (tick q f)^[k] (buffer q c t acc) =
      buffer q c [] ((List.range t.length).flatMap (f c) ++ acc) := by
  induction t generalizing k acc with
  | nil =>
    have hs : tick q f (buffer q c [] acc) = buffer q c [] acc := by simp [tick, buffer]
    simpa using Function.iterate_fixed hs k
  | cons b t ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have ha : advance q f (buffer q c (b :: t) acc) =
          buffer q c t (f c t.length ++ acc) := by simp [advance, buffer]
      have hlen : (buffer q c t (f c t.length ++ acc)).length ≤
          (buffer q c (b :: t) acc).length := by
        let m := (delimit c ++ t).length
        have hpay : m * q.eval m + (f c t.length).length ≤ (m + 1) * q.eval (m + 1) := by
          rw [Nat.succ_mul]
          have h := TM2Composition.eval_mono q (Nat.le_succ m)
          exact Nat.add_le_add (Nat.mul_le_mul_left _ h) ((hb t).trans h)
        unfold m at hpay
        simp only [buffer, List.length_append, length_delimit, List.length_cons,
          List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X, ← Nat.add_assoc] at hpay ⊢
        omega
      have hs : tick q f (buffer q c (b :: t) acc) = buffer q c t (f c t.length ++ acc) := by
        rw [tick, ha, ite_eq_right (by simp [buffer]), ite_eq_left (decide_eq_true hlen)]
      rw [Function.iterate_succ_apply, hs, ih _ k (by simpa using hk)]
      simp [List.range_succ]

private theorem polyRange (f : Bits → ℕ → Bits)
    (hf : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun s => f (a s) (b s).length)
    {c t : Bits → Bits} (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime fun s => (List.range (t s).length).flatMap (f (c s)) := by
  obtain ⟨q, hq⟩ := (hf polyFirstFrame polyAfterFrame).length_bound
  have hbuf {a b d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) (hd : IsPolyTime d) :
      IsPolyTime fun s => buffer q (a s) (b s) (d s) :=
    polyPack ha (polyPack hb (polyPack ((polyPack ha hb).comp (polySize (Polynomial.X * q))) hd))
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hctr := polyAfterFrame.comp polyFirstFrame
  have hout := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have ha : IsPolyTime (advance q f) :=
    hbuf polyFirstFrame (hctr.comp polyTail)
      (polyAppend (hf polyFirstFrame (hctr.comp polyTail)) hout)
  have hstep : IsPolyTime (tick q f) := polyIte (hctr.comp polyIsEmpty) hid
    (polyIte ((polyPair hid ha).comp polyLengthLe) ha hid)
  have hrun := hstep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold tick
    split_ifs <;> simp_all only [decide_eq_true_eq, Nat.add_zero] <;> omega)
  have h := ((hbuf hc ht (polyConst [])).comp hrun).comp hout
  convert h using 2 with s
  simp only [Function.comp_apply]
  rw [enumerate q f _ (fun t => by simpa using hq (delimit (c s) ++ t)) _ _ _ (by
    rw [length_bitEncode_bits]
    simp only [buffer, List.length_append, length_delimit]
    omega)]
  simp [buffer]

/-! ### The four copies of the vertex set

An entry `(i,j)` is blocked by the *ordered* pair `(i,j)` in the input list. We need not
symmetrize it: a biclique containing two diagonal edges must contain both cross entries.
-/

private def cell (n i j : ℕ) (blocked : Bool) : List (ℕ × ℕ) :=
  if i = j then [(i, 2 * n + i), (i, 3 * n + i), (n + i, 3 * n + i)]
  else if blocked then [] else [(i, 2 * n + j), (n + i, 2 * n + j)]

private def edges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n ×ˢ List.range n).flatMap fun p => cell n p.1 p.2 (decide (p ∈ es))

private def target (n : ℕ) (es : List (ℕ × ℕ)) : CoveringByCompleteBipartiteSubgraphsInstance :=
  (4 * n, edges n es, n + 3)

variable {n : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ}

private theorem cell_coords {i j : ℕ} {b : Bool} (h : (x, y) ∈ cell n i j b) :
    (x = i ∨ x = n + i) ∧ (y = 2 * n + j ∨ y = 3 * n + j) := by
  unfold cell at h
  split_ifs at h <;> simp at h <;> omega

private theorem nodup_edges (n : ℕ) (es : List (ℕ × ℕ)) : (edges n es).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · rintro ⟨i, j⟩ h
    simp only [List.mem_product, List.mem_range] at h
    dsimp only [cell]
    split_ifs <;> simp <;> omega
  · apply List.Pairwise.imp_of_mem _ (List.nodup_range.product List.nodup_range)
    rintro ⟨i, j⟩ ⟨a, b⟩ hij hab hne ⟨x, y⟩ h₁ h₂
    simp only [List.mem_product, List.mem_range] at hij hab
    have h := cell_coords h₁
    have h' := cell_coords h₂
    apply hne
    simp only [Prod.mk.injEq]
    dsimp at h h'
    omega

private def column (n : ℕ) (es : List (ℕ × ℕ)) (i y : ℕ) : Prop :=
  y = 3 * n + i ∨ ∃ j < n, i ≠ j ∧ (i, j) ∉ es ∧ y = 2 * n + j

private theorem mem_edges : (x, y) ∈ edges n es ↔ ∃ i < n,
    (x = i ∧ y = 2 * n + i) ∨ ((x = i ∨ x = n + i) ∧ column n es i y) := by
  simp only [edges, List.mem_flatMap, Prod.exists, List.mem_product, List.mem_range]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, h⟩
    refine ⟨i, hi, ?_⟩
    by_cases hij : i = j
    · subst j
      simp [cell] at h
      unfold column
      tauto
    · by_cases he : (i, j) ∈ es
      · simp [cell, hij, he] at h
      simp [cell, hij, he] at h
      exact .inr ⟨by tauto, .inr ⟨j, hj, hij, he, by tauto⟩⟩
  · rintro ⟨i, hi, h | ⟨hx, hy | ⟨j, hj, hij, he, hy⟩⟩⟩
    · exact ⟨i, i, ⟨hi, hi⟩, by simp [cell, h]⟩
    · exact ⟨i, i, ⟨hi, hi⟩, by rcases hx with rfl | rfl <;> simp [cell, hy]⟩
    · exact ⟨i, j, ⟨hi, hj⟩, by rcases hx with rfl | rfl <;> simp [cell, hij, he, hy]⟩

private theorem sides (h : (x, y) ∈ edges n es) : x < 2 * n ∧ 2 * n ≤ y ∧ y < 4 * n := by
  obtain ⟨i, hi, h | ⟨hx, h | ⟨j, hj, _, _, h⟩⟩⟩ := mem_edges.mp h <;> omega

-- The whole matching of size 2n is present, including the n private edges.
private theorem matching (hx : x < 2 * n) : (x, 2 * n + x) ∈ edges n es := by
  apply mem_edges.mpr
  by_cases h : x < n
  · exact ⟨x, h, .inl ⟨rfl, rfl⟩⟩
  exact ⟨x - n, by omega, .inr ⟨.inr (by omega), .inl (by omega)⟩⟩

private theorem valid (hn : 3 ≤ n) : WellFormed (target n es) := by
  refine ⟨⟨nodup_edges n es, ?_⟩, Nat.succ_pos _, ?_⟩
  · rintro ⟨x, y⟩ h
    have hb := sides h
    change x < 4 * n ∧ y < 4 * n ∧ x ≠ y ∧ (y, x) ∉ edges n es
    exact ⟨by omega, hb.2.2, by omega, fun h' => by have := sides h'; omega⟩
  · let f := fun x : ℕ => (x, 2 * n + x)
    have h : ((List.range (2 * n)).map f).Nodup :=
      List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
    have hsub : (List.range (2 * n)).map f ⊆ edges n es := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact matching (List.mem_range.mp hx)
    have := h.length_le_of_subset hsub
    rw [List.length_map, List.length_range] at this
    exact le_trans (show n + 3 ≤ 2 * n by omega) this

/-! ### A coloring and a cover determine one another -/

private theorem adj_of_edge {u v : Fin (4 * n)} (h : (u.val, v.val) ∈ edges n es) :
    (Graph (target n es)).Adj u v := by
  have hb := sides h
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => by subst v; omega, .inl h⟩

private theorem cover_of_color {c : ℕ → Fin 3} (hc : ColProper c es) :
    CoveringByCompleteBipartiteSubgraphsFeasible (target n es) := by
  -- The first n rectangles cover the private columns and the unblocked off-diagonal
  -- entries. The last three are squares on the color classes.
  let A (k : Fin (n + 3)) : Set (Fin (4 * n)) := {u | if k.val < n then
    u.val = k.val ∨ u.val = n + k.val else u.val < n ∧ k.val = n + (c u.val).val}
  let B (k : Fin (n + 3)) : Set (Fin (4 * n)) := {v | if k.val < n then
    column n es k.val v.val else ∃ j < n, k.val = n + (c j).val ∧ v.val = 2 * n + j}
  have covered (u v : Fin (4 * n)) (h : (u.val, v.val) ∈ edges n es) :
      ∃ k, u ∈ A k ∧ v ∈ B k := by
    obtain ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := mem_edges.mp h
    · refine ⟨⟨n + (c i).val, by omega⟩, ?_⟩
      simp only [A, B, Set.mem_ofPred_eq, Nat.not_lt_of_le (Nat.le_add_right n _), ↓reduceIte, hu]
      exact ⟨⟨hi, trivial⟩, i, hi, rfl, hv⟩
    · exact ⟨⟨i, by omega⟩, by simpa [A, hi] using hu, by simpa [B, hi] using hv⟩
  refine ⟨n + 3, le_rfl, A, B, ?_, ?_⟩
  · intro k
    change (edgeGraph (4 * n) (edges n es)).IsCompleteBetween (A k) (B k)
    intro u hu v hv
    apply adj_of_edge (es := es)
    apply mem_edges.mpr
    simp only [A, B, Set.mem_ofPred_eq] at hu hv
    by_cases hk : k.val < n
    · rw [ite_eq_left hk] at hu hv
      exact ⟨k.val, hk, .inr ⟨hu, hv⟩⟩
    rw [ite_eq_right hk] at hu hv
    obtain ⟨j, hj, hjc, hv⟩ := hv
    refine ⟨u.val, hu.1, ?_⟩
    by_cases e : u.val = j
    · exact .inl ⟨rfl, by omega⟩
    have hcol : c u.val = c j := Fin.ext (Nat.add_left_cancel (hu.2.symm.trans hjc))
    exact .inr ⟨.inl rfl, .inr ⟨j, hj, e, fun h => hc _ h hcol, hv⟩⟩
  · intro u v huv
    obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp huv
    · obtain ⟨k, hk⟩ := covered u v h
      exact ⟨k, .inl hk⟩
    · obtain ⟨k, hk⟩ := covered v u h
      exact ⟨k, .inr hk⟩

private theorem oriented {u v : Fin (4 * n)} (hu : u.val < 2 * n)
    (h : (Graph (target n es)).Adj u v) : (u.val, v.val) ∈ edges n es := by
  obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · exact h
  · exact False.elim ((Nat.not_le_of_lt hu) (sides (n := n) (es := es) h).2.1)

-- Assign each edge of the matching to one of the covering bicliques. Two assignments
-- to the same biclique force the corresponding cross edge, regardless of orientation.
private theorem slots_of_cover (h : CoveringByCompleteBipartiteSubgraphsFeasible (target n es)) :
    ∃ k ≤ n + 3, ∃ s : Fin (2 * n) → Fin k,
      ∀ i j, s i = s j → (i.val, 2 * n + j.val) ∈ edges n es := by
  obtain ⟨k, hk, A, B, hc, hcov⟩ := h
  let L (i : Fin (2 * n)) : Fin (4 * n) := ⟨i.val, by omega⟩
  let R (i : Fin (2 * n)) : Fin (4 * n) := ⟨2 * n + i.val, by omega⟩
  have hit (i : Fin (2 * n)) := hcov (L i) (R i) (adj_of_edge (matching i.isLt))
  choose s hs using hit
  refine ⟨k, hk, s, fun i j he => ?_⟩
  have hi := hs i
  rw [he] at hi
  have cross {a b : Fin (2 * n)} (h : (Graph (target n es)).Adj (L a) (L b)) : False :=
    (Nat.not_le_of_lt b.isLt) (sides (oriented a.isLt h)).2.1
  apply oriented (u := L i) (v := R j) i.isLt
  rcases hi with ⟨h₁, _⟩ | ⟨_, h₁⟩ <;> rcases hs j with ⟨h₂, h₃⟩ | ⟨h₃, h₂⟩
  · exact hc _ h₁ h₃
  · exact (cross (hc _ h₁ h₂)).elim
  · exact (cross (hc _ h₂ h₁)).elim
  · exact (hc _ h₃ h₁).symm

private theorem private_col (h : (x, 3 * n + y) ∈ edges n es) :
    x = y ∨ x = n + y := by
  obtain ⟨i, hi, h | ⟨hx, h | ⟨j, hj, _, _, h⟩⟩⟩ := mem_edges.mp h <;> omega

private theorem color_of_cover (h : CoveringByCompleteBipartiteSubgraphsFeasible (target n es)) :
    (edgeGraph n es).Colorable 3 := by
  classical
  obtain ⟨k, hk, s, cross⟩ := slots_of_cover h
  let p (i : Fin n) : Fin (2 * n) := ⟨n + i.val, by omega⟩
  let d (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩
  have forced (x : Fin (2 * n)) (i : Fin n) (e : s x = s (p i)) :
      x.val = i.val ∨ x.val = n + i.val := by
    apply private_col (es := es)
    rw [show 3 * n + i.val = 2 * n + (p i).val by dsimp [p]; omega]
    exact cross _ _ e
  let reserved : Fin n ↪ Fin k := ⟨s ∘ p, fun i j e => by
    have hij := forced (p i) j e
    dsimp [p] at hij
    exact Fin.ext (by omega)⟩
  have free (i : Fin n) : s (d i) ∈ (Set.range reserved)ᶜ := by
    rintro ⟨j, hj⟩
    have hij := forced (d i) j hj.symm
    have hji := cross (p j) (d i) hj
    dsimp [d] at hij
    dsimp [p, d] at hji
    obtain ⟨a, ha, he | ⟨hx, he | ⟨b, hb, hab, _, he⟩⟩⟩ := mem_edges.mp hji <;> omega
  have hcard : Fintype.card ↥(Set.range reserved)ᶜ ≤ Fintype.card (Fin 3) := by
    rw [Fintype.card_compl_set, Fintype.card_range]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨paint⟩ := Function.Embedding.nonempty_of_card_le hcard
  let c (i : Fin n) := paint ⟨s (d i), free i⟩
  have neq (i j : Fin n) (hij : i ≠ j) (he : (i.val, j.val) ∈ es) : c i ≠ c j := by
    intro eq
    have e : s (d i) = s (d j) := congrArg Subtype.val (paint.injective eq)
    have h' := cross (d i) (d j) e
    dsimp [d] at h'
    obtain ⟨a, ha, h | ⟨hx, h | ⟨b, hb, _, hn, h⟩⟩⟩ := mem_edges.mp h'
    · exact hij (Fin.ext (by omega))
    · omega
    · apply hn
      rwa [show a = i.val by omega, show b = j.val by omega]
  refine ⟨SimpleGraph.Coloring.mk c fun {i j} hij => ?_⟩
  obtain ⟨hne, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hij
  · exact neq i j hne h
  · exact (neq j i hne.symm h).symm

/-! ### Emitting the canonical encoding

Reuse the 3-COLOR to binary CSP transducer as a parser. Its domain list has one frame per
vertex and its constraint list records the two ordered endpoints first in each frame.
-/

private def width (c : Bits) : Bits := marks [false] (firstFrame c)

private def samePair (p e : Bits) : Bool :=
  decide (Computability.decodeNat (firstFrame p) = Computability.decodeNat (firstFrame e)) &&
    decide (Computability.decodeNat (afterFrame p) =
      Computability.decodeNat (firstFrame (afterFrame e)))

private def chunk (c : Bits) (i j : ℕ) : Bits :=
  bitEncode (cell (width c).length i j (anyF samePair (bitEncode (i, j)) (afterFrame c)))

private def emit (c : Bits) : Bits :=
  let r := List.range (width c).length
  r.flatMap fun i => r.flatMap (chunk c i)

private def convertGraph (c : Bits) : Bits :=
  delimit (bitEncode (4 * (width c).length)) ++
    (delimit (emit c) ++ bitEncode ((width c).length + 3))

private theorem width_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    (width (bitEncode (cspOfGraph n es))).length = n := by
  change (marks [false] (firstFrame (delimit (bitEncode (cspOfGraph n es).1) ++
    bitEncode (cspOfGraph n es).2))).length = n
  rw [firstFrame_delimit]
  change (marks [false] ((((cspOfGraph n es).1.map bitEncode).map delimit).flatten)).length = n
  rw [marks_frames, List.flatten_replicate_singleton]
  simp [cspOfGraph]

private theorem chunk_csp (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) :
    chunk (bitEncode (cspOfGraph n es)) i j = bitEncode (cell n i j (decide ((i, j) ∈ es))) := by
  rw [chunk, width_csp]
  suffices anyF samePair (bitEncode (i, j)) (afterFrame (bitEncode (cspOfGraph n es))) =
      decide ((i, j) ∈ es) by rw [this]
  have hpair (e : ℕ × ℕ) :
      samePair (bitEncode (i, j)) (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) = true ↔
        e = (i, j) := by
    change samePair (delimit (bitEncode i) ++ bitEncode j)
      (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2) ++ bitEncode (cspEdgeRel e.1 e.2))) =
        true ↔ _
    obtain ⟨u, v⟩ := e
    simp only [samePair, firstFrame_delimit, afterFrame_delimit, BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    exact and_congr eq_comm eq_comm
  change anyF samePair (bitEncode (i, j)) (afterFrame (delimit (bitEncode (cspOfGraph n es).1) ++
    bitEncode (cspOfGraph n es).2)) = _
  rw [afterFrame_delimit, Bool.eq_iff_iff]
  change anyF samePair _ (((cspOfGraph n es).2.map bitEncode).map delimit).flatten = true ↔ _
  rw [anyF, undelimitBlocks_flatten_delimit]
  simp [cspOfGraph, List.any_eq_true, hpair]

private theorem convertGraph_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (bitEncode (cspOfGraph n es)) = bitEncode (target n es) := by
  have h : emit (bitEncode (cspOfGraph n es)) = bitEncode (edges n es) := by
    rw [emit, width_csp, DenseSAT.Converter.bitEncode_eq_flatMap, edges]
    change (List.range n).flatMap _ = (((List.range n).flatMap fun i =>
      (List.range n).map (Prod.mk i)).flatMap _).flatMap _
    simp only [List.flatMap_assoc, List.flatMap_map]
    congr 1
    funext i
    congr 1
    funext j
    exact (chunk_csp n es i j).trans (DenseSAT.Converter.bitEncode_eq_flatMap _)
  rw [convertGraph, width_csp, h]
  rfl

private theorem polyWidth : IsPolyTime width := by
  exact polyFirstFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))

-- Count the input bits on stack A and use UnaryNat's raw binary output.
private theorem polyBin : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let init := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k)))
    EmitSS.K.A (x.map fun _ => EmitSS.U)
  obtain ⟨w, out, hrun, hbits, _⟩ := UnaryNat.run_raw x.length [] false init
    (by simp [init, TM2Program.cnt]) (by simp [init]) (by simp [init]) (by simp [init])
    (by simp [init])
  refine ⟨w, out, ?_, ?_⟩
  · simpa [UnaryNat.component, init] using hrun
  · change out .O = List.map id _
    simpa using hbits

private theorem polyOffset (m : ℕ) {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => bitEncode (m * (a s).length + (b s).length) := by
  have h := (polyAppend (ha.comp (polySize (Polynomial.C m * Polynomial.X))) hb).comp polyBin
  simpa only [Function.comp_def, List.length_append, List.length_replicate,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using h

private theorem polyChunk {a b d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hd : IsPolyTime d) : IsPolyTime fun s => chunk (a s) (b s).length (d s).length := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hsame : IsPolyTime fun s => samePair (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) ((hA.comp hA).comp hF))
  have hi := hb.comp polyBin
  have hj := hd.comp polyBin
  have hm : IsPolyTime fun s => anyF samePair (bitEncode ((b s).length, (d s).length))
      (afterFrame (a s)) := polyAnyF (P := samePair) hsame (polyPack hi hj) (ha.comp hA)
  have heq : IsPolyTime fun s => decide ((b s).length = (d s).length) := by
    simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
      using polyNatEq hi hj
  have hn := ha.comp polyWidth
  have hrow := polyOffset 1 hn hb
  simp only [one_mul] at hrow
  have hdiag := polyOffset 2 hn hb
  have hpriv := polyOffset 3 hn hb
  have hcol := polyOffset 2 hn hd
  have hnil := polyConst []
  have hyes := polyPack (polyPack hi hdiag) (polyPack (polyPack hi hpriv)
    (polyPack (polyPack hrow hpriv) hnil))
  have hno := polyPack (polyPack hi hcol) (polyPack (polyPack hrow hcol) hnil)
  convert polyIte heq hyes (polyIte hm hnil hno) using 2 with s
  simp only [chunk, cell, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem polyEmit : IsPolyTime emit := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine polyRange (fun c i => (List.range (width c).length).flatMap (chunk c i)) ?_ hid polyWidth
  intro a b ha hb
  have h := polyRange (fun z j => chunk (firstFrame z) (afterFrame z).length j)
    (fun hc hd => polyChunk (hc.comp polyFirstFrame) (hc.comp polyAfterFrame) hd)
    (polyPack ha hb) (ha.comp polyWidth)
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hsize := polyOffset 4 polyWidth (polyConst [])
  have hbound := polyOffset 1 polyWidth (polyConst [false, false, false])
  simp only [List.length_nil, List.length_cons, Nat.add_zero, one_mul] at hsize hbound
  exact polyPack hsize (polyPack polyEmit hbound)

private theorem correct (hn : 3 ≤ n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = coveringByCompleteBipartiteSubgraphsDec
      (convertGraph (reduceCsp (encodeE n es))) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr]
  simp only [reduceCsp, decodeE_encodeE, convertGraph_csp, coveringByCompleteBipartiteSubgraphsDec,
    bitDecode_bitEncode, decide_eq_true_eq, valid hn, true_and]
  refine ⟨fun h => ?_, color_of_cover⟩
  obtain ⟨c, hc⟩ := (colorable_iff_exists_colProper hb).mp h
  exact cover_of_color hc

/-- **SAT reduces to COVERING BY COMPLETE BIPARTITE SUBGRAPHS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT18]; Orlin (1977). -/
public theorem satDec_polyManyOneRed_coveringByCompleteBipartiteSubgraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec coveringByCompleteBipartiteSubgraphsDec := by
  refine ⟨convertGraph ∘ reduceCsp ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_reduceCsp).comp polyConvertGraph, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol]
  simp only [Function.comp_apply, reduceCol]
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [noCol]
    apply correct <;> decide
  | some φ =>
    have hg := colGood_colSt φ
    exact correct (es := (colSt φ).em.reverse) hg.three_le fun e he =>
      hg.em_lt e (List.mem_reverse.mp he)

end MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Nodup

/-!
# SAT reduces to independent dominating set

Use `GraphColoring.Hardness` to obtain a simple graph to three-color. Pad it with isolated
vertices and replace each vertex by a block of eight: three colors forming a triangle, and
five guards adjacent only to the three colors. Between adjacent blocks, join matching colors.
Domination costs at least one vertex per block; at that budget a guard cannot be chosen,
since it misses the other guards. Independence then says exactly that the coloring is proper.

The power-of-two block size makes the edge relabelings finite-state scans on binary codes.
To generate the within-block edges we also use the graph-coloring transducer as a counter:
its first and fourth edges per gadget end at the same fresh vertex, advancing by three.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open GraphColoring.Hardness GraphColoring.Transducer

-- Three runs of the counter enumerate the diagonal of the padded vertex set, by residue.
private def diagonal (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range 3) ×ˢ (List.range k)).map fun (r, i) => (r + 3 * i, r + 3 * i)

private theorem mem_diagonal (k u v : ℕ) :
    (u, v) ∈ diagonal k ↔ u < 3 * k ∧ u = v := by
  simp only [diagonal, List.mem_map, Prod.exists, List.mem_product, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, i, ⟨hr, hi⟩, rfl, rfl⟩
    exact ⟨by omega, rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u % 3, u / 3, ⟨by omega, by omega⟩, by omega, by omega⟩

private theorem diagonal_nodup (k : ℕ) : (diagonal k).Nodup := by
  apply (List.nodup_range.product List.nodup_range).map_on
  rintro ⟨r, i⟩ hr ⟨s, j⟩ hs h
  simp only [List.mem_product, List.mem_range, Prod.mk.injEq] at hr hs h ⊢
  omega

private def within : List (ℕ × ℕ) :=
  ((List.range 3) ×ˢ (List.range 8)).filter fun a => a.1 < a.2

private def across : List (ℕ × ℕ) := (List.range 3).map fun i => (i, i)

private def label (a e : ℕ × ℕ) : ℕ × ℕ := (8 * e.1 + a.1, 8 * e.2 + a.2)

private def layers (tags es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (tags ×ˢ es).map fun (a, e) => label a e

private theorem mem_layers {tags : List (ℕ × ℕ)} (ht : ∀ a ∈ tags, a.1 < 8 ∧ a.2 < 8)
    (es : List (ℕ × ℕ)) (u v : ℕ) :
    (u, v) ∈ layers tags es ↔ (u % 8, v % 8) ∈ tags ∧ (u / 8, v / 8) ∈ es := by
  rw [layers, List.mem_map]
  constructor
  · rintro ⟨⟨a, e⟩, h, heq⟩
    have := ht a (List.mem_product.mp h).1
    simp only [label, Prod.mk.injEq] at heq
    rw [show (u % 8, v % 8) = a by ext <;> dsimp <;> omega,
      show (u / 8, v / 8) = e by ext <;> dsimp <;> omega]
    exact List.mem_product.mp h
  · rintro ⟨ha, he⟩
    exact ⟨_, List.mem_product.mpr ⟨ha, he⟩, Prod.ext (by dsimp [label]; omega)
      (by dsimp [label]; omega)⟩

private theorem layers_nodup {tags es : List (ℕ × ℕ)} (ht : ∀ a ∈ tags, a.1 < 8 ∧ a.2 < 8)
    (hn : tags.Nodup) (he : es.Nodup) : (layers tags es).Nodup := by
  apply (hn.product he).map_on
  rintro ⟨a, x⟩ ha ⟨b, y⟩ hb h
  have := ht a (List.mem_product.mp ha).1
  have := ht b (List.mem_product.mp hb).1
  simp only [label, Prod.mk.injEq] at h ⊢
  constructor <;> apply Prod.ext <;> omega

private def edges (k : ℕ) (es : List (ℕ × ℕ)) :=
  layers within (diagonal k) ++ layers across es

private theorem mem_edges (k : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    (u, v) ∈ edges k es ↔
      (u % 8 < 3 ∧ u % 8 < v % 8 ∧ u / 8 < 3 * k ∧ u / 8 = v / 8) ∨
      (u % 8 < 3 ∧ u % 8 = v % 8 ∧ (u / 8, v / 8) ∈ es) := by
  rw [edges, List.mem_append, mem_layers (tags := within) (by decide),
    mem_layers (tags := across) (by decide), mem_diagonal]
  simp [within, across, and_assoc, Nat.mod_lt v (by decide : 0 < 8)]
  grind

private def instanceOf (k : ℕ) (es : List (ℕ × ℕ)) : IndependentDominatingSetInstance :=
  (8 * (3 * k), edges k es, 3 * k)

private theorem wellFormed {k : ℕ} {es : List (ℕ × ℕ)} (h : WellFormed (3 * k, es, 3)) :
    WellFormed (instanceOf k es) := by
  rcases h with ⟨hn, h⟩
  dsimp only at h
  constructor
  · apply List.nodup_append.mpr
    refine ⟨layers_nodup (tags := within) (by decide) (by decide) (diagonal_nodup k),
      layers_nodup (tags := across) (by decide) (by decide) hn, ?_⟩
    rintro ⟨u, v⟩ hu _ hv rfl
    rw [mem_layers (tags := within) (by decide)] at hu
    rw [mem_layers (tags := across) (by decide)] at hv
    simp [within, across] at hu hv
    omega
  · rintro ⟨u, v⟩ huv
    simp only [instanceOf, mem_edges] at huv ⊢
    rcases huv with hlocal | ⟨hc, he, he'⟩
    · omega
    · have ht := h _ he'
      dsimp only at ht
      exact ⟨by omega, by omega, by omega, fun hr => ht.2.2.2 (hr.resolve_left (by omega)).2.2⟩

private theorem of_coloring {k : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    (hc : ColProper c es) : IndependentDominatingSetFeasible (instanceOf k es) := by
  let pick (i : Fin (3 * k)) : Fin (8 * (3 * k)) := ⟨8 * i.val + (c i).val, by omega⟩
  refine ⟨Finset.univ.image pick, Finset.card_image_le.trans (by simp [instanceOf]), ?_, ?_⟩
  · intro v
    change Fin (8 * (3 * k)) at v
    let i : Fin (3 * k) := ⟨v.val / 8, by omega⟩
    have hi : pick i ∈ Finset.univ.image pick := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    by_cases he : pick i = v
    · exact Or.inl (he ▸ hi)
    refine Or.inr ⟨pick i, hi, he, ?_⟩
    change ((pick i).val, v.val) ∈ edges k es ∨ (v.val, (pick i).val) ∈ edges k es
    rw [mem_edges, mem_edges]
    have hne := mt Fin.ext he
    dsimp only [pick, i] at hne ⊢
    omega
  · intro u hu v hv _ hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have noEdge (a b : Fin (3 * k)) : ((pick a).val, (pick b).val) ∉ edges k es := by
      rw [mem_edges]
      have ha : (pick a).val / 8 = a.val := by dsimp [pick]; omega
      have hb : (pick b).val / 8 = b.val := by dsimp [pick]; omega
      rw [ha, hb]
      rintro (⟨_, hlt, _, he⟩ | ⟨_, he, hm⟩)
      · exact (ne_of_lt hlt) (by rw [Fin.ext he])
      · apply hc _ hm
        apply Fin.ext
        dsimp [pick] at he ⊢
        omega
    exact hadj.2.elim (noEdge i j) (noEdge j i)

private theorem coloring_of_feasible {k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < 3 * k ∧ e.2 < 3 * k ∧ e.1 ≠ e.2)
    (h : IndependentDominatingSetFeasible (instanceOf k es)) : ∃ c, ColProper c es := by
  obtain ⟨S, hcard, hdom, hind⟩ := h
  dsimp only [Graph, instanceOf] at S hcard hdom hind
  let block (v : Fin (8 * (3 * k))) := v.val / 8
  have guard (i j : ℕ) (hi : i < 3 * k) (hj : 3 ≤ j) (hj' : j < 8) :
      ∃ v ∈ S, block v = i ∧ (v.val % 8 = j ∨ v.val % 8 < 3) := by
    let w : Fin (8 * (3 * k)) := ⟨8 * i + j, by omega⟩
    rcases hdom w with hw | ⟨v, hv, hadj⟩
    · exact ⟨w, hw, by dsimp [block, w]; omega, Or.inl (by dsimp [w]; omega)⟩
    · refine ⟨v, hv, ?_⟩
      have hm : (v.val, w.val) ∈ edges k es ∨ (w.val, v.val) ∈ edges k es := hadj.2
      rw [mem_edges, mem_edges] at hm
      dsimp [block, w] at hm ⊢
      omega
  have hall : Finset.range (3 * k) ⊆ S.image block := by
    intro i hi
    obtain ⟨v, hv, he, _⟩ := guard i 3 (Finset.mem_range.mp hi) le_rfl (by decide)
    exact Finset.mem_image.mpr ⟨v, hv, he⟩
  have hinj : Set.InjOn block ↑S := by
    apply Finset.injOn_of_card_image_eq
    exact le_antisymm Finset.card_image_le (hcard.trans (by simpa using Finset.card_le_card hall))
  have pick (i : ℕ) : ∃ a : Fin 3, i < 3 * k → ∃ v ∈ S, v.val = 8 * i + a.val := by
    by_cases hi : i < 3 * k
    · obtain ⟨v, hv, he, h₃⟩ := guard i 3 hi le_rfl (by decide)
      obtain ⟨w, hw, hf, h₄⟩ := guard i 4 hi (by decide) (by decide)
      have : v = w := hinj hv hw (he.trans hf.symm)
      subst w
      dsimp [block] at he
      exact ⟨⟨v.val % 8, by omega⟩, fun _ => ⟨v, hv, by dsimp; omega⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose c hc using pick
  refine ⟨c, ?_⟩
  rintro ⟨a, b⟩ hab he
  obtain ⟨ha, hb, hne⟩ := hb _ hab
  obtain ⟨u, hu, eu⟩ := hc a ha
  obtain ⟨v, hv, ev⟩ := hc b hb
  change c a = c b at he
  dsimp only at hne
  have huv : u ≠ v := fun h => hne (by subst v; omega)
  apply hind u hu v hv huv
  refine ⟨huv, Or.inl ?_⟩
  change (u.val, v.val) ∈ edges k es
  rw [mem_edges, eu, ev, he]
  refine Or.inr ⟨by omega, by omega, ?_⟩
  rwa [show (8 * a + (c b).val) / 8 = a by omega, show (8 * b + (c b).val) / 8 = b by omega]

/-! ### Relabeling edges on canonical encodings -/

open Computability Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def low (a : ℕ) : List Bool := [a % 2 == 1, a / 2 % 2 == 1, a / 4 % 2 == 1]

-- Empty payloads encode zero, so they require a canonical code rather than three padded bits.
private def tagged (a : ℕ) (p : List Bool) := if p = [] then encodeNat a else low a ++ p

private theorem tagged_nat (a u : ℕ) (ha : a < 8) :
    tagged a (encodeNat u) = encodeNat (8 * u + a) := by
  have bit (n i : ℕ) (hn : 0 < n) :
      encodeNat (2 * n + i) = (i % 2 == 1) :: encodeNat (n + i / 2) := by
    by_cases hi : i % 2 = 1
    · rw [show 2 * n + i = 2 * (n + i / 2) + 1 by omega, Emit3.encodeNat_bit1]
      simp [hi]
    · rw [show 2 * n + i = 2 * (n + i / 2) by omega, Emit3.encodeNat_bit0 _ (by omega)]
      simp [hi]
  simp only [tagged, Emit3.encodeNat_eq_nil]
  split
  · subst u; simp
  · rw [show 8 * u = 2 * (4 * u) by omega, bit _ _ (by omega),
      show 4 * u = 2 * (2 * u) by omega, bit _ _ (by omega), bit _ _ (by omega),
      show a / 2 / 2 / 2 = 0 by omega, Nat.add_zero, Nat.div_div_eq_div_mul]
    rfl

-- In projection mode (`none`) discard the first endpoint. Otherwise relabel both endpoints.
-- `some b` means the first field, with `b` indicating a pending payload bit. The second
-- state component records whether the current endpoint is nonempty.
private def pairStep (t : Option (ℕ × ℕ)) :
    Option Bool × Bool → Bool → (Option Bool × Bool) × List Bool
  | (some false, seen), true => ((some true, true), match t with
    | some a => if seen then [] else (low a.1).flatMap fun b => [true, b]
    | none => [])
  | (some true, _), b => ((some false, true), if t.isSome then [true, b] else [])
  | (some false, seen), false => ((none, false), match t with
    | some a => if seen then [false] else delimit (encodeNat a.1)
    | none => [])
  | (none, seen), b => ((none, true), match t with
    | some a => if seen then [b] else low a.2 ++ [b]
    | none => [b])

private def pairEnd (t : Option (ℕ × ℕ)) (q : Option Bool × Bool) : List Bool :=
  match t with
  | some a => if q.2 then [] else encodeNat a.2
  | none => []

private theorem pair_scan (t : Option (ℕ × ℕ)) (p r : List Bool) :
    scan (pairStep t) (pairEnd t) (some false, false) (delimit p ++ r) =
      match t with
      | none => r
      | some a => delimit (tagged a.1 p) ++ tagged a.2 r := by
  have tail (s : List Bool) : scan (pairStep t) (pairEnd t) (none, true) s = s := by
    induction s with
    | nil => cases t <;> rfl
    | cons b s ih => cases t <;> simp [scan, pairStep, ih]
  have right : scan (pairStep t) (pairEnd t) (none, false) r =
      match t with | none => r | some a => tagged a.2 r := by
    cases r with
    | nil => cases t <;> rfl
    | cons b s =>
      rw [scan, show (pairStep t (none, false) b).1 = (none, true) by rfl, tail]
      cases t <;> rfl
  have left (s : List Bool) : scan (pairStep t) (pairEnd t) (some false, true) (delimit s ++ r) =
      match t with | none => r | some a => delimit s ++ tagged a.2 r := by
    induction s with
    | nil => cases t <;> simp [delimit, scan, pairStep, right]
    | cons b s ih => cases t <;> simp_all only [delimit, List.cons_append, scan, pairStep,
        Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  cases p with
  | nil => cases t <;> simp [tagged, delimit, scan, pairStep, right]
  | cons b s =>
    specialize left s
    cases t <;> simp only [delimit, List.cons_append, scan, pairStep, Option.isSome_some,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.nil_append, left]
    rfl

private def relabel (t : Option (ℕ × ℕ)) := frameMap (pairStep t) (pairEnd t) (some false, false)

private theorem relabel_edges (a : ℕ × ℕ) (ha : a.1 < 8 ∧ a.2 < 8) (es : List (ℕ × ℕ)) :
    relabel (some a) (bitEncode es) = bitEncode (es.map (label a)) := by
  change relabel _ ((es.map bitEncode).map delimit).flatten =
    (((es.map (label a)).map bitEncode).map delimit).flatten
  rw [relabel, frameMap_frames]
  simp only [List.map_map, Function.comp_def]
  congr 2
  funext e
  change delimit (scan _ _ _ (delimit (encodeNat e.1) ++ encodeNat e.2)) = _
  rw [pair_scan]
  dsimp only
  rw [tagged_nat _ _ ha.1, tagged_nat _ _ ha.2]
  rfl

private theorem project_edges (es : List (ℕ × ℕ)) :
    relabel none (bitEncode es) = bitEncode (es.map Prod.snd) := by
  change relabel _ ((es.map bitEncode).map delimit).flatten =
    (((es.map Prod.snd).map bitEncode).map delimit).flatten
  rw [relabel, frameMap_frames]
  simp only [List.map_map, Function.comp_def]
  congr 2
  funext e
  exact congrArg delimit (pair_scan none (bitEncode e.1) (bitEncode e.2))

private def emitLayers (tags : List (ℕ × ℕ)) (x : List Bool) :=
  tags.flatMap fun a => relabel (some a) x

private theorem poly_layers (tags : List (ℕ × ℕ)) : IsPolyTime (emitLayers tags) := by
  induction tags with
  | nil => exact polyConst []
  | cons a tags ih => exact polyAppend (polyFrameMap (pairStep (some a)) (pairEnd (some a)) _) ih

private theorem emit_layers {tags : List (ℕ × ℕ)} (ht : ∀ a ∈ tags, a.1 < 8 ∧ a.2 < 8)
    (es : List (ℕ × ℕ)) : emitLayers tags (bitEncode es) = bitEncode (layers tags es) := by
  induction tags with
  | nil => rfl
  | cons a tags ih =>
    change relabel (some a) (bitEncode es) ++ emitLayers tags (bitEncode es) = _
    rw [relabel_edges _ (ht _ (by simp)), ih (fun b h => ht b (by simp [h]))]
    simp only [layers, List.product_cons, List.map_append, List.map_map, Function.comp_def,
      bitEncode_eq_flatMap, List.flatMap_append]

/-! ### Enumerating the padded vertices -/

-- After projection, take fields zero and three of every six. Give the first an extra
-- framing layer and terminate the pair at the end of the second.
private def collectStep : Fin 6 × Bool → Bool → (Fin 6 × Bool) × List Bool
  | (j, true), b => ((j, false), if j = 0 then [true, true, true, b]
      else if j = 3 then [true, b] else [])
  | (j, false), true => ((j, true), [])
  | (j, false), false => ((j + 1, false), if j = 0 then [true, false]
      else if j = 3 then [false] else [])

private def collect (j : Fin 6) := scan collectStep (fun _ => []) (j, false)

private theorem collect_frame (j : Fin 6) (p r : List Bool) :
    collect j (delimit p ++ r) =
      (if j = 0 then (delimit p).flatMap fun b => [true, b]
       else if j = 3 then delimit p else []) ++ collect (j + 1) r := by
  induction p with
  | nil => simp [collect, delimit, scan, collectStep]
  | cons b p ih =>
    unfold collect at ih ⊢
    simp only [delimit, List.cons_append, scan, collectStep, List.nil_append, ih]
    split_ifs <;> rfl

private theorem collect_gad (k r : ℕ) :
    collect 0 (bitEncode ((gad r (List.replicate k (0, 0))).map Prod.snd)) =
      bitEncode ((List.range k).map fun i => (r + 3 * i, r + 3 * i)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, gad, gadget, List.map_append, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.map_nil, List.cons_append, List.nil_append,
      bitEncode_cons]
    rw [collect_frame, collect_frame, collect_frame, collect_frame, collect_frame, collect_frame]
    change (delimit (bitEncode r)).flatMap (fun b => [true, b]) ++
      (delimit (bitEncode r) ++ collect 0
        (bitEncode ((gad (r + 3) (List.replicate k (0, 0))).map Prod.snd))) = _
    rw [ih, ← List.append_assoc, ← delimit_append]
    simp only [Nat.mul_zero, Nat.add_zero, Function.comp_def,
      show ∀ i, r + 3 * i.succ = r + 3 + 3 * i from fun i => by omega]
    rfl

private def dummy (r : ℕ) (x : List Bool) := encodeE r (List.replicate x.length (0, 0))

private theorem poly_dummy (r : ℕ) : IsPolyTime (dummy r) := by
  let step (_ : Unit) (_ : Bool) := ((), [false, false])
  have h : dummy r = fun x =>
      (List.replicate r true ++ [false]) ++ scan step (fun _ => []) () x := by
    funext x
    rw [dummy, encodeE_eq, List.append_assoc, List.singleton_append]
    suffices edgeBits (List.replicate x.length (0, 0)) = scan step (fun _ => []) () x by rw [this]
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.length_cons, List.replicate_succ, scan, ← ih]
      rfl
  rw [h]
  exact polyAppend (polyConst _) (polyScan _ _ _)

private def edgeField (x : List Bool) := field true false (field false true (convF x))

private theorem poly_edgeField : IsPolyTime edgeField :=
  (isPolyTime_convF.comp (polyField false true)).comp (polyField true false)

private theorem edgeField_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeField (encodeE n es) = bitEncode (gad n es) := by
  rw [edgeField, convF_encodeE]
  change field _ _ (field _ _ (delimit (bitEncode (n + 3 * es.length)) ++
    (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
  simp [field_delimit]

private def counter (r : ℕ) (x : List Bool) := collect 0 (relabel none (edgeField (dummy r x)))

private theorem poly_counter (r : ℕ) : IsPolyTime (counter r) :=
  (((poly_dummy r).comp poly_edgeField).comp (polyFrameMap _ _ _)).comp (polyScan _ _ _)

private def allBlocks (x : List Bool) := counter 0 x ++ counter 1 x ++ counter 2 x

private theorem allBlocks_eq (x : List Bool) : allBlocks x = bitEncode (diagonal x.length) := by
  unfold allBlocks counter dummy
  simp only [edgeField_encode, project_edges, collect_gad]
  unfold diagonal
  rw [show List.range 3 = [0, 1, 2] by rfl]
  simp only [List.product_cons, List.nil_product, List.map_append, List.map_map,
    Function.comp_def, List.append_nil, bitEncode_eq_flatMap, List.flatMap_append,
    List.append_assoc]

-- The transducer's count starts at zero and grows by three per dummy edge.
private def budget (x : List Bool) := field true false (convF (dummy 0 x))

private theorem budget_eq (x : List Bool) : budget x = encodeNat (3 * x.length) := by
  rw [budget, dummy, convF_encodeE]
  change field _ _ (delimit (bitEncode (0 + 3 * (List.replicate x.length ((0, 0) : ℕ × ℕ)).length))
    ++ bitEncode (gad 0 (List.replicate x.length (0, 0)), (3 : ℕ))) = _
  simp [field_delimit]

/-! ### The reduction on arbitrary bit strings -/

private def build (x : List Bool) : List Bool :=
  delimit (low 0 ++ budget x) ++
    (delimit (emitLayers within (allBlocks x) ++ emitLayers across (edgeField x)) ++ budget x)

private theorem poly_build : IsPolyTime build := by
  have hb : IsPolyTime budget := ((poly_dummy 0).comp isPolyTime_convF).comp (polyField true false)
  have ha : IsPolyTime allBlocks :=
    polyAppend (polyAppend (poly_counter 0) (poly_counter 1)) (poly_counter 2)
  exact polyAppend ((polyAppend (polyConst (low 0)) hb).comp polyDelimit)
    (polyAppend ((polyAppend (ha.comp (poly_layers within))
      (poly_edgeField.comp (poly_layers across))).comp polyDelimit) hb)

private theorem build_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    build (encodeE n es) = bitEncode (instanceOf (encodeE n es).length (gad n es)) := by
  have hpos : 3 * (encodeE n es).length ≠ 0 := by simp [encodeE]
  have h := tagged_nat 0 (3 * (encodeE n es).length) (by decide)
  simp only [tagged, Emit3.encodeNat_eq_nil, hpos, ↓reduceIte, Nat.add_zero] at h
  rw [build, budget_eq, h, allBlocks_eq, edgeField_encode,
    emit_layers (tags := within) (by decide), emit_layers (tags := across) (by decide)]
  let k := (encodeE n es).length
  change _ = delimit (encodeNat (8 * (3 * k))) ++
    (delimit (bitEncode (edges k (gad n es))) ++ encodeNat (3 * k))
  simp only [edges, bitEncode_eq_flatMap, List.flatMap_append, k]

private theorem build_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    independentDominatingSetDec (build (encodeE n es)) = col3Dec (encodeE n es) := by
  let k := (encodeE n es).length
  have pad : n + 3 * es.length ≤ 3 * k := by
    have h : es.length ≤ (edgeBits es).length := by
      clear hb
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
    simp only [k, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hbound : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨hn, hm⟩ := wellFormed_target hbound
  dsimp only [target] at hm
  have hw : WellFormed (3 * k, gad n es, 3) := by
    refine ⟨hn, ?_⟩
    intro e he
    obtain ⟨hu, hv, hne, hr⟩ := hm e he
    exact ⟨hu.trans_le pad, hv.trans_le pad, hne, hr⟩
  rw [build_encode]
  apply Bool.eq_iff_iff.mpr
  simp only [independentDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq,
    col3Dec_encodeE_eq_true, ← colorable_target_iff hb]
  rw [and_iff_right (wellFormed hw), and_iff_right hbound]
  change IndependentDominatingSetFeasible (instanceOf k (gad n es)) ↔
    (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3
  rw [colorable_iff_exists_colProper (fun e he =>
    ⟨(hm e he).1, (hm e he).2.1, (hm e he).2.2.1⟩)]
  exact ⟨coloring_of_feasible (fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩), fun ⟨_, hc⟩ => of_coloring hc⟩

/-- **SAT reduces to INDEPENDENT DOMINATING SET.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), INDEPENDENT DOMINATING SET (a small maximal independent set). -/
public theorem satDec_polyManyOneRed_independentDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentDominatingSetDec := by
  refine ⟨build ∘ reduceCol, isPolyTime_reduceCol.comp poly_build, fun x => ?_⟩
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, h, build_correct hb]

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

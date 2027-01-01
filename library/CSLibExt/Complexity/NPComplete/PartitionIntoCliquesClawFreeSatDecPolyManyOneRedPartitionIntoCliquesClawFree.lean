/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesClawFreeDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to partition into cliques for claw-free graphs

The reduction passes through vertex cover. For each source edge, build a path on three vertices.
Join path ends that represent the same source vertex. A clique partition needs a separate block
for each middle vertex. At least one end of each path belongs to another block, whose ends all
represent the same source vertex. These blocks therefore give a vertex cover. Conversely, a cover
selects an end of each path. Group selected ends by source vertex and pair each remaining end
with its middle vertex.

The constructed graph is claw-free because each neighborhood is the union of at most two cliques.
Enumerating pairs of path vertices produces its edge list in polynomial time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open BitstringEncoding ComplexityTheory Computability

private def endpoint (es : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  let e := es.getD (u / 3) (0, 0)
  if u % 3 = 0 then e.1 else e.2

private def Touch (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u % 3 < 2 ∧ v % 3 < 2 ∧ endpoint es u = endpoint es v) ∨
    (u / 3 = v / 3 ∧ ((u % 3 = 2 ∧ v % 3 < 2) ∨ (v % 3 = 2 ∧ u % 3 < 2)))

private instance instDecidableTouch (es : List (ℕ × ℕ)) (u v : ℕ) : Decidable (Touch es u v) := by
  unfold Touch
  infer_instance

private def edgeList (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let r := List.range (3 * es.length)
  (r ×ˢ r).filter fun (u, v) => decide (u < v ∧ Touch es u v)

private def target (es : List (ℕ × ℕ)) (k : ℕ) : PartitionIntoCliquesInstance :=
  (3 * es.length, edgeList es, es.length + k)

private theorem mem_edgeList {es : List (ℕ × ℕ)} {u v : ℕ} :
    (u, v) ∈ edgeList es ↔ u < 3 * es.length ∧ v < 3 * es.length ∧ u < v ∧ Touch es u v := by
  simp [edgeList, List.mem_product, and_assoc]

private theorem touch_comm {es : List (ℕ × ℕ)} {u v : ℕ} : Touch es u v ↔ Touch es v u := by
  unfold Touch
  tauto

private theorem adj_target {es : List (ℕ × ℕ)} {k : ℕ} {u v : Fin (3 * es.length)} :
    (Graph (target es k)).Adj u v ↔ u ≠ v ∧ Touch es u.val v.val := by
  simp only [Graph, target, edgeGraph, SimpleGraph.fromRel_adj, mem_edgeList,
    u.isLt, v.isLt, true_and]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.2⟩
    · exact ⟨hne, touch_comm.mp h.2⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hgt, touch_comm.mp h⟩

private theorem no_claw (es : List (ℕ × ℕ)) {c a b d : ℕ}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : Touch es c a) (hb : Touch es c b) (hd : Touch es c d)
    (nab : ¬ Touch es a b) (nad : ¬ Touch es a d) (nbd : ¬ Touch es b d) : False := by
  by_cases h : c % 3 = 2
  · simp only [Touch] at ha hb hd
    omega
  · have kind {v : ℕ} (hv : Touch es c v) :
        (v % 3 < 2 ∧ endpoint es v = endpoint es c) ∨ v = 3 * (c / 3) + 2 := by
      rcases hv with ⟨_, hrole, he⟩ | h'
      · exact Or.inl ⟨hrole, he.symm⟩
      · exact Or.inr (by omega)
    have touch {u v : ℕ} (hu : u % 3 < 2 ∧ endpoint es u = endpoint es c)
        (hv : v % 3 < 2 ∧ endpoint es v = endpoint es c) : Touch es u v :=
      Or.inl ⟨hu.1, hv.1, hu.2.trans hv.2.symm⟩
    rcases kind ha with ha' | ha' <;> rcases kind hb with hb' | hb' <;>
      rcases kind hd with hd' | hd' <;>
      first | exact nab (touch ha' hb') | exact nad (touch ha' hd') |
        exact nbd (touch hb' hd') | omega

private theorem clawFree_target (es : List (ℕ × ℕ)) (k : ℕ) : (Graph (target es k)).IsClawFree := by
  rintro ⟨c, a, b, d, -, -, -, hab, had, hbd, ha, hb, hd, nab, nad, nbd⟩
  exact no_claw es (mt Fin.ext hab) (mt Fin.ext had) (mt Fin.ext hbd) (adj_target.mp ha).2
    (adj_target.mp hb).2 (adj_target.mp hd).2 (fun h => nab (adj_target.mpr ⟨hab, h⟩))
    (fun h => nad (adj_target.mpr ⟨had, h⟩)) (fun h => nbd (adj_target.mpr ⟨hbd, h⟩))

private theorem wellFormed_target {es : List (ℕ × ℕ)} {k : ℕ} (hk : k < es.length) :
    WellFormed (target es k) := by
  refine ⟨⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, ?_, ?_⟩,
    clawFree_target es k⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, h, _⟩ := mem_edgeList.mp he
    exact ⟨hu, hv, h.ne, fun hr => h.not_gt (mem_edgeList.mp hr).2.2.1⟩
  · change 0 < es.length + k
    omega
  · change es.length + k ≤ 3 * es.length
    omega

private def path {m : ℕ} (i : Fin m) (r : Fin 3) : Fin (3 * m) :=
  ⟨3 * i.val + r.val, by have := i.isLt; have := r.isLt; omega⟩

private theorem path_div {m : ℕ} (i : Fin m) (r : Fin 3) :
    (path i r).val / 3 = i.val := by
  have := r.isLt
  dsimp [path]
  omega

private theorem path_mod {m : ℕ} (i : Fin m) (r : Fin 3) :
    (path i r).val % 3 = r.val := by
  have := r.isLt
  dsimp [path]
  omega

private theorem path_surj (m : ℕ) (u : Fin (3 * m)) : ∃ i r, path i r = u := by
  have hu := u.isLt
  exact ⟨⟨u.val / 3, by omega⟩, ⟨u.val % 3, by omega⟩, Fin.ext (by dsimp [path]; omega)⟩

private theorem endpoint_path (es : List (ℕ × ℕ)) (i : Fin es.length) (r : Fin 3) :
    endpoint es (path i r).val = if r.val = 0 then es[i.val].1 else es[i.val].2 := by
  simp [endpoint, path_div, path_mod, i.isLt]

private theorem path_ne {m : ℕ} {i j : Fin m} {r s : Fin 3} (h : i ≠ j ∨ r ≠ s) :
    path i r ≠ path j s := by
  intro he
  have hi := congrArg (fun x : Fin (3 * m) => x.val / 3) he
  have hr := congrArg (fun x : Fin (3 * m) => x.val % 3) he
  simp only [path_div] at hi
  simp only [path_mod] at hr
  exact h.elim (fun h' => h' (Fin.ext hi)) (fun h' => h' (Fin.ext hr))

private theorem cover_to_partition {es : List (ℕ × ℕ)} {k n : ℕ}
    (S : Finset (Fin n)) (hs : S.card ≤ k)
    (hc : ∀ i : Fin es.length, ∃ a : ↥S, a.val.val = es[i.val].1 ∨ a.val.val = es[i.val].2) :
    PartitionIntoCliquesFeasible (target es k) := by
  classical
  choose a ha using hc
  let r (i : Fin es.length) : Fin 3 := if (a i).val.val = es[i.val].1 then 0 else 1
  have hr (i : Fin es.length) : (r i).val < 2 := by
    dsimp [r]
    split <;> decide
  have hent (i : Fin es.length) : endpoint es (path i (r i)).val = (a i).val.val := by
    rw [endpoint_path]
    dsimp only [r]
    split <;> rename_i h
    · exact h.symm
    · exact (ha i).resolve_left h |>.symm
  let I := Fin es.length ⊕ ↥S
  let e := Fintype.equivFin I
  let label (u : Fin (3 * es.length)) : I :=
    let i : Fin es.length := ⟨u.val / 3, by have := u.isLt; omega⟩
    if u.val % 3 = (r i).val then Sum.inr (a i) else Sum.inl i
  have hl (i : Fin es.length) (t : Fin 3) :
      label (path i t) = if t = r i then Sum.inr (a i) else Sum.inl i := by
    simp [label, path_div, path_mod, Fin.ext_iff]
  have hcard : Fintype.card I ≤ es.length + k := by simpa [I] using hs
  refine ⟨Fintype.card I, hcard, e ∘ label, ?_⟩
  intro j u hu v hv huv
  obtain ⟨i, t, rfl⟩ := path_surj _ u
  obtain ⟨l, s, rfl⟩ := path_surj _ v
  have he : label (path i t) = label (path l s) := e.injective (hu.trans hv.symm)
  rw [hl, hl] at he
  refine adj_target.mpr ⟨huv, ?_⟩
  simp only [Touch, path_div, path_mod]
  split at he <;> split at he
  · rename_i ht hss
    subst t
    subst s
    have eq := congrArg (fun x : ↥S => x.val.val) (Sum.inr.inj he)
    exact Or.inl ⟨hr i, hr l, by rw [hent, hent, eq]⟩
  · cases he
  · cases he
  · rename_i ht hss
    obtain rfl := Sum.inl.inj he
    have ht' : t.val ≠ (r i).val := mt Fin.ext ht
    have hs' : s.val ≠ (r i).val := mt Fin.ext hss
    have hts : t.val ≠ s.val := fun h => huv (congrArg (path i) (Fin.ext h))
    have := t.isLt
    have := s.isLt
    have := hr i
    exact Or.inr ⟨rfl, by omega⟩

private theorem partition_to_cover {es : List (ℕ × ℕ)} {k n : ℕ}
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (h : PartitionIntoCliquesFeasible (target es k)) :
    ∃ S : Finset (Fin n), S.card ≤ k ∧
      ∀ i : Fin es.length, ∃ a : ↥S, a.val.val = es[i.val].1 ∨ a.val.val = es[i.val].2 := by
  classical
  obtain ⟨l, hl, c, hc⟩ := h
  let middle (i : Fin es.length) := c (path i 2)
  have same {u v : Fin (3 * es.length)} (he : c u = c v) (hn : u ≠ v) :
      Touch es u.val v.val := (adj_target.mp (hc (c v) he rfl hn)).2
  have mid_inj : Function.Injective middle := by
    intro i j he
    by_contra hn
    have ht := same he (path_ne (Or.inl hn))
    simp [Touch, path_div, path_mod] at ht
  let M := Finset.univ.image middle
  have card_M : M.card = es.length := by
    rw [Finset.card_image_of_injective _ mid_inj]
    simp
  have match_mid (i : Fin es.length) (r : Fin 3) (hr : r.val < 2)
      (hm : c (path i r) ∈ M) : c (path i r) = middle i := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
    have hne : r ≠ 2 := fun he => by simp [he] at hr
    have ht := same hj.symm (path_ne (Or.inr hne))
    have he : i = j := Fin.ext (by simpa [Touch, path_div, path_mod, hr] using ht)
    simpa [he] using hj.symm
  have available (i : Fin es.length) :
      ∃ r : Fin 3, r.val < 2 ∧ c (path i r) ∉ M := by
    by_cases h₀ : c (path i 0) ∈ M
    · refine ⟨1, by decide, fun h₁ => ?_⟩
      have he := (match_mid i 0 (by decide) h₀).trans (match_mid i 1 (by decide) h₁).symm
      have ht := same he (path_ne (Or.inr (by decide)))
      have hp := hb _ (List.getElem_mem i.isLt)
      exact hp.1.ne (by simpa [Touch, path_div, path_mod, endpoint_path] using ht)
    · exact ⟨0, by decide, h₀⟩
  let W := (Finset.univ \ M).filter fun j => ∃ u, c u = j
  have chooseVertex (j : ↥W) : ∃ u, c u = j.val := (Finset.mem_filter.mp j.property).2
  choose v hv using chooseVertex
  have end_lt (u : Fin (3 * es.length)) : endpoint es u.val < n := by
    obtain ⟨i, r, rfl⟩ := path_surj _ u
    have h := hb _ (List.getElem_mem i.isLt)
    rw [endpoint_path]
    split <;> omega
  let read (j : ↥W) : Fin n := ⟨endpoint es (v j).val, end_lt (v j)⟩
  let S := W.attach.image read
  refine ⟨S, Finset.card_image_le.trans ?_, fun i => ?_⟩
  · rw [Finset.card_attach]
    have h₁ : W.card ≤ (Finset.univ \ M).card := Finset.card_filter_le _ _
    have h₂ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
    simp only [card_M, Finset.card_univ, Fintype.card_fin] at h₂
    change l ≤ es.length + k at hl
    omega
  · obtain ⟨r, hr, hm⟩ := available i
    let j : ↥W := ⟨c (path i r), Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩, ⟨_, rfl⟩⟩⟩
    have he : endpoint es (path i r).val = endpoint es (v j).val := by
      by_cases h' : path i r = v j
      · rw [h']
      · have ht := same (hv j).symm h'
        have hvend : (v j).val % 3 ≠ 2 := by
          obtain ⟨i', s, hs⟩ := path_surj _ (v j)
          intro hmid
          rw [← hs, path_mod] at hmid
          have hs' : s = 2 := Fin.ext hmid
          have hin : c (v j) ∈ M := by
            rw [← hs, hs']
            exact Finset.mem_image_of_mem middle (Finset.mem_univ i')
          apply hm
          change j.val ∈ M
          rwa [← hv j]
        simp only [Touch, path_div, path_mod] at ht
        rcases ht with ⟨_, _, he⟩ | ⟨_, h | h⟩
        · exact he
        · omega
        · exact (hvend h.1).elim
    refine ⟨⟨read j, Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩, ?_⟩
    change endpoint es (v j).val = _ ∨ endpoint es (v j).val = _
    rw [← he, endpoint_path]
    split <;> simp

private theorem lookup_mem {p : ℕ × ℕ} {xs : List ((ℕ × ℕ) × Bool)}
    (h : xs.lookup p = some true) : (p, true) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨q, b⟩ := x
    by_cases hp : p = q
    · subst q
      simp at h
      simp [h]
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hp] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem indexed_edges {n : ℕ} {bits : List Bool} {u v : ℕ}
    (hl : bits.length = (pairs n).length) :
    (u, v) ∈ edgesOfBits n bits ↔
      u < v ∧ v < n ∧ adjBits n bits u v = true := by
  have hkeys : (((pairs n).zip bits).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by omega)]
    exact pairs_nodup n
  constructor
  · intro he
    obtain ⟨⟨p, b⟩, hp, h⟩ := List.mem_filterMap.mp he
    cases b with
    | false => cases h
    | true =>
      have heq : p = (u, v) := Option.some.inj h
      subst p
      obtain ⟨hu, hv⟩ := mem_pairs.mp (List.of_mem_zip hp).1
      refine ⟨hu, hv, ?_⟩
      rw [adjBits, min_eq_left hu.le, max_eq_right hu.le, KGVerify.lookup_of_mem hkeys hp]
      rfl
  · rintro ⟨hu, -, he⟩
    rw [adjBits, min_eq_left hu.le, max_eq_right hu.le] at he
    have hm : ((pairs n).zip bits).lookup (u, v) = some true := by
      cases h : ((pairs n).zip bits).lookup (u, v) <;> simp_all
    exact List.mem_filterMap.mpr ⟨_, lookup_mem hm, rfl⟩

private theorem input_bounds {n : ℕ} {bits : List Bool} (hl : bits.length = (pairs n).length) :
    ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := by
  rintro ⟨u, v⟩ h
  exact ⟨(indexed_edges hl |>.mp h).1, (indexed_edges hl |>.mp h).2.1⟩

private theorem isCover_iff {n : ℕ} {bits : List Bool} (hl : bits.length = (pairs n).length)
    (S : Finset (Fin n)) :
    (toGraph n bits).IsVertexCover ↑S ↔
      ∀ i : Fin (edgesOfBits n bits).length, ∃ a : ↥S,
        a.val.val = (edgesOfBits n bits)[i.val].1 ∨
          a.val.val = (edgesOfBits n bits)[i.val].2 := by
  constructor
  · intro h i
    obtain ⟨huv, hv, hb⟩ := (indexed_edges hl).mp (List.getElem_mem i.isLt)
    let u : Fin n := ⟨(edgesOfBits n bits)[i.val].1, huv.trans hv⟩
    let v : Fin n := ⟨(edgesOfBits n bits)[i.val].2, hv⟩
    have ha : (toGraph n bits).Adj u v := ⟨fun he => huv.ne (congrArg Fin.val he), hb⟩
    rcases h ha with hs | hs
    · exact ⟨⟨u, hs⟩, Or.inl rfl⟩
    · exact ⟨⟨v, hs⟩, Or.inr rfl⟩
  · intro h u v huv
    have ordered (a b : Fin n) (hab : a.val < b.val) (he : (toGraph n bits).Adj a b) :
        a ∈ S ∨ b ∈ S := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((indexed_edges hl).mpr ⟨hab, b.isLt, he.2⟩)
      obtain ⟨z, hz | hz⟩ := h i
      · exact Or.inl (Fin.ext (hz.trans (congrArg Prod.fst hi)) ▸ z.property)
      · exact Or.inr (Fin.ext (hz.trans (congrArg Prod.snd hi)) ▸ z.property)
    rcases lt_or_gt_of_ne (mt Fin.ext huv.ne) with hlt | hgt
    · exact ordered u v hlt huv
    · exact (ordered v u hgt huv.symm).symm

private theorem exact_cover {n k : ℕ} {bits : List Bool} (hk : k ≤ n) (S : Finset (Fin n))
    (hS : S.card ≤ k) (hc : (toGraph n bits).IsVertexCover ↑S) :
    ∃ T : Finset (Fin n), T.card = k ∧ (toGraph n bits).IsVertexCover ↑T := by
  classical
  obtain ⟨T, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS
    (by simpa using hk)
  exact ⟨T, ht, fun _ _ he => (hc he).imp (fun hu => hst hu) (fun hv => hst hv)⟩

/-! ### Enumerating the edge list -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyLengthLe polySize)

private theorem polyId : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

-- The first frame is the argument to the body, itself containing the unary index.
-- The second frame reserves space for the remaining output.
private def buffer (p : Polynomial ℕ) (arg out : Bits) : Bits :=
  delimit arg ++ (delimit (List.replicate (p.eval arg.length) false) ++ out)

private theorem polyBuffer (p : Polynomial ℕ) {a o : Bits → Bits}
    (ha : IsPolyTime a) (ho : IsPolyTime o) :
    IsPolyTime (fun x => buffer p (a x) (o x)) :=
  polyPack ha (polyPack (ha.comp (polySize p)) ho)

private def tabStep (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  let arg := firstFrame s
  let i := firstFrame arg
  let next := delimit i.tail ++ afterFrame arg
  let updated := buffer p next (f next ++ afterFrame (afterFrame s))
  if !i.isEmpty && decide (updated.length ≤ s.length) then updated else s

private theorem polyTabStep (p : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (tabStep p f) := by
  have hi := polyFirstFrame.comp polyFirstFrame
  have hn := polyPack (hi.comp polyTail) (polyFirstFrame.comp polyAfterFrame)
  have hu := polyBuffer p hn (polyAppend (hn.comp hf) (polyAfterFrame.comp polyAfterFrame))
  exact polyIte (IsPolyTime.combine Bool.and (polyNotB (hi.comp polyIsEmpty))
    ((polyPair polyId hu).comp polyLengthLe)) hu polyId

private theorem tab_run {q : Polynomial ℕ} {f : Bits → Bits}
    (hq : ∀ x, (f x).length ≤ q.eval x.length) (x out : Bits) (n t : ℕ) (ht : n ≤ t) :
    (tabStep (Polynomial.X * q) f)^[t]
        (buffer (Polynomial.X * q) (delimit (List.replicate n false) ++ x) out) =
      buffer (Polynomial.X * q) (delimit [] ++ x)
        ((List.range n).flatMap (fun i => f (delimit (List.replicate i false) ++ x)) ++ out) := by
  induction n generalizing t out with
  | zero =>
    simp only [List.replicate_zero, List.range_zero, List.flatMap_nil, List.nil_append]
    exact Function.iterate_fixed (by simp [tabStep, buffer]) t
  | succ n ih =>
    let a := delimit (List.replicate n false) ++ x
    let b := delimit (List.replicate (n + 1) false) ++ x
    have hlen : b.length = a.length + 2 := by
      simp only [a, b, List.length_append, length_delimit, List.length_replicate]
      omega
    have hspace := Nat.mul_le_mul_left b.length (TM2Composition.eval_mono q (by omega :
      a.length ≤ b.length))
    have hf := hq a
    have hcap : (buffer (Polynomial.X * q) a (f a ++ out)).length ≤
        (buffer (Polynomial.X * q) b out).length := by
      rw [hlen, Nat.add_mul] at hspace
      simp only [buffer, List.length_append, length_delimit, List.length_replicate,
        Polynomial.eval_mul, Polynomial.eval_X]
      rw [hlen]
      omega
    have hnext : tabStep (Polynomial.X * q) f (buffer (Polynomial.X * q) b out) =
        buffer (Polynomial.X * q) a (f a ++ out) := by
      simp only [tabStep, buffer, b, firstFrame_delimit, afterFrame_delimit,
        List.replicate_succ, List.tail_cons, List.isEmpty_cons, Bool.not_false, Bool.true_and]
      exact ite_eq_left (decide_eq_true hcap)
    obtain _ | t := t
    · omega
    rw [Function.iterate_succ_apply, hnext, ih (f a ++ out) t (by omega)]
    rw [List.range_succ, List.flatMap_append]
    simp [a, List.append_assoc]

private theorem polyTabulate {f fuel data : Bits → Bits}
    (hf : IsPolyTime f) (hw : IsPolyTime fuel) (hx : IsPolyTime data) :
    IsPolyTime fun s => (List.range (fuel s).length).flatMap
      (fun i => f (delimit (List.replicate i false) ++ data s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let p := Polynomial.X * q
  have hp := (polyTabStep p hf).iterate 0 (fun s => by
    simp only [length_bitEncode_bits, tabStep, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> omega)
  have hinit := polyBuffer p (polyPack (hw.comp (polySize Polynomial.X)) hx) (polyConst [])
  have h := (hinit.comp hp).comp (polyAfterFrame.comp polyAfterFrame)
  convert h using 1
  funext s
  symm
  simp only [Function.comp_apply, Polynomial.eval_X]
  rw [tab_run hq (data s) [] (fuel s).length _ (by
    simp only [p, length_bitEncode_bits, buffer, List.length_append, length_delimit,
      List.length_replicate]
    omega)]
  simp [buffer]

private theorem encode_graph (k n : ℕ) (bits : Bits) (h : bits.length = (pairs n).length) :
    cliqueToDensest (encodeKG k n bits) =
      delimit (encodeNat n) ++
        (delimit (bitEncode (edgesOfBits n bits)) ++
          (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
  rw [cliqueToDensest, decodeKG_encodeKG]
  simp only [h, ite_true]
  rfl

-- A list with one unit summand per input bit has the input length as its sum.
-- The first field of the PARTITION to SUBSET-SUM reduction encodes this sum.
private theorem polyLengthBin : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  let units := scan (fun (_ : Unit) (_ : Bool) => ((), delimit (encodeNat 1))) (fun _ => []) ()
  have units_eq (x : Bits) : units x = bitEncode (List.replicate x.length (1 : ℕ)) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (delimit (encodeNat 1) ++ ·) ih
  have hs := (show IsPolyTime units from polyScan _ _ _).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  convert hs using 1
  funext x
  change encodeNat x.length = firstFrame (Partition.reduceToSubsetSum (units x))
  rw [units_eq]
  simp [Partition.reduceToSubsetSum, encodeSS]

private def quotientStep (r : Fin 3) (_ : Bool) : Fin 3 × Bits :=
  (r + 1, if r = 2 then [false] else [])

private def quotient (x : Bits) : Bits :=
  scan quotientStep (fun _ => []) 0 x

private def remainder (x : Bits) : Bits :=
  scan (fun (r : Fin 3) _ => (r + 1, [])) (fun r => encodeNat r.val) 0 x

private theorem quotient_length (x : Bits) : (quotient x).length = x.length / 3 := by
  suffices h : ∀ r : Fin 3,
      (scan quotientStep (fun _ => []) r x).length = (x.length + r.val) / 3 from h 0
  induction x with
  | nil => intro r; have := r.isLt; simp [scan]; omega
  | cons b x ih =>
    intro r
    simp only [scan, quotientStep, List.length_append, ih, List.length_cons]
    fin_cases r
    · simp
    · simp
    · simp
      omega

private theorem remainder_eq (x : Bits) : remainder x = encodeNat (x.length % 3) := by
  suffices h : ∀ r : Fin 3,
      scan (fun (r : Fin 3) _ => (r + 1, [])) (fun r => encodeNat r.val) r x =
        encodeNat ((x.length + r.val) % 3) from h 0
  induction x with
  | nil =>
    intro r
    simp [scan, Nat.mod_eq_of_lt r.isLt]
  | cons b x ih =>
    intro r
    simp only [scan, List.nil_append, ih, List.length_cons]
    congr 1
    fin_cases r
    · simp
    · simp
    · simp
      omega

private theorem polyQuot : IsPolyTime fun x : Bits => encodeNat (x.length / 3) := by
  simpa only [Function.comp_def, quotient_length] using
    (show IsPolyTime quotient from polyScan _ _ _).comp polyLengthBin

private theorem polyRem : IsPolyTime fun x : Bits => encodeNat (x.length % 3) := by
  rw [← funext remainder_eq]
  exact polyScan _ _ _

private theorem polyAnd {P Q : Bits → Prop} [DecidablePred P] [DecidablePred Q]
    (hp : IsPolyTime fun s => decide (P s)) (hq : IsPolyTime fun s => decide (Q s)) :
    IsPolyTime fun s => decide (P s ∧ Q s) := by
  exact IsPolyTime.combine Bool.and hp hq

private theorem polyOr {P Q : Bits → Prop} [DecidablePred P] [DecidablePred Q]
    (hp : IsPolyTime fun s => decide (P s)) (hq : IsPolyTime fun s => decide (Q s)) :
    IsPolyTime fun s => decide (P s ∨ Q s) := by
  exact IsPolyTime.combine Bool.or hp hq

private theorem polyEq {a b : Bits → ℕ} (ha : IsPolyTime fun s => encodeNat (a s))
    (hb : IsPolyTime fun s => encodeNat (b s)) :
    IsPolyTime fun s => decide (a s = b s) := by
  simpa only [decode_encodeNat] using polyNatEq ha hb

private theorem polyLt {a b : Bits → ℕ} (ha : IsPolyTime fun s => encodeNat (a s))
    (hb : IsPolyTime fun s => encodeNat (b s)) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa only [decode_encodeNat] using polyNatLt ha hb

private def wireEnd (u es : Bits) : Bits :=
  let p := frameAt (encodeNat (u.length / 3)) es
  if u.length % 3 = 0 then firstFrame p else afterFrame p

private theorem polyWireEnd {u es : Bits → Bits} (hu : IsPolyTime u) (he : IsPolyTime es) :
    IsPolyTime fun s => wireEnd (u s) (es s) := by
  have hp := polyFrameAt (hu.comp polyQuot) he
  simpa only [wireEnd, Function.comp_apply, decide_eq_true_eq] using
    polyIte (polyEq (hu.comp polyRem) (polyConst (encodeNat 0)))
      (hp.comp polyFirstFrame) (hp.comp polyAfterFrame)

private theorem wireEnd_correct {u : Bits} {es : List (ℕ × ℕ)} (hu : u.length < 3 * es.length) :
    decodeNat (wireEnd u (bitEncode es)) = endpoint es u.length := by
  have hi : u.length / 3 < es.length := by omega
  have hd := frameAt_decode (bitDecode_bitEncode es)
    (j := encodeNat (u.length / 3)) (by simpa only [decode_encodeNat] using hi)
  simp only [decode_encodeNat] at hd
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
  unfold wireEnd endpoint
  rw [List.getD_eq_getElem _ _ hi]
  split
  · exact Option.some.inj h₁
  · exact Option.some.inj h₂

private def wireTest (u v es : Bits) : Prop :=
  u.length < v.length ∧
    ((u.length % 3 < 2 ∧ v.length % 3 < 2 ∧
        decodeNat (wireEnd u es) = decodeNat (wireEnd v es)) ∨
      (u.length / 3 = v.length / 3 ∧
        ((u.length % 3 = 2 ∧ v.length % 3 < 2) ∨
          (v.length % 3 = 2 ∧ u.length % 3 < 2))))

private instance instDecidableWireTest (u v es : Bits) : Decidable (wireTest u v es) := by
  unfold wireTest
  infer_instance

private theorem polyWireTest {u v es : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (he : IsPolyTime es) : IsPolyTime fun s => decide (wireTest (u s) (v s) (es s)) := by
  have ru := hu.comp polyRem
  have rv := hv.comp polyRem
  have two := polyConst (encodeNat 2)
  have eu := polyLt ru two
  have ev := polyLt rv two
  exact polyAnd (polyLt (hu.comp polyLengthBin) (hv.comp polyLengthBin))
    (polyOr (polyAnd eu (polyAnd ev (polyNatEq (polyWireEnd hu he) (polyWireEnd hv he))))
      (polyAnd (polyEq (hu.comp polyQuot) (hv.comp polyQuot))
        (polyOr (polyAnd (polyEq ru two) ev) (polyAnd (polyEq rv two) eu))))

private def emitWire (u v es : Bits) : Bits :=
  if wireTest u v es then delimit (bitEncode (u.length, v.length)) else []

private theorem polyEmitWire {u v es : Bits → Bits}
    (hu : IsPolyTime u) (hv : IsPolyTime v) (he : IsPolyTime es) :
    IsPolyTime fun s => emitWire (u s) (v s) (es s) := by
  have pairCode (a b : ℕ) : bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl
  simpa only [emitWire, pairCode, Function.comp_apply, decide_eq_true_eq] using
    polyIte (polyWireTest hu hv he)
      ((polyPack (hu.comp polyLengthBin) (hv.comp polyLengthBin)).comp polyDelimit) (polyConst [])

private theorem emitWire_correct (es : List (ℕ × ℕ)) (u v : ℕ)
    (hu : u < 3 * es.length) (hv : v < 3 * es.length) :
    emitWire (List.replicate u false) (List.replicate v false) (bitEncode es) =
      if u < v ∧ Touch es u v then delimit (bitEncode (u, v)) else [] := by
  have heu := wireEnd_correct (u := List.replicate u false) (es := es) (by simpa using hu)
  have hev := wireEnd_correct (u := List.replicate v false) (es := es) (by simpa using hv)
  simp only [List.length_replicate] at heu hev
  have test : wireTest (List.replicate u false) (List.replicate v false) (bitEncode es) ↔
      u < v ∧ Touch es u v := by
    unfold wireTest Touch
    simp only [List.length_replicate]
    rw [heu, hev]
  simp only [emitWire, test, List.length_replicate]

private def marks : Bits → Bits := FrameMap.frameMarks

private theorem polyMarks : IsPolyTime marks := polyScan FrameMap.marksStep (fun _ => []) false

private theorem marks_encode (es : List (ℕ × ℕ)) : (marks (bitEncode es)).length = es.length := by
  change (FrameMap.frameMarks ((es.map bitEncode).map delimit).flatten).length = _
  rw [FrameMap.frameMarks_frames, List.length_replicate, List.length_map]

private def vertexFuel (es : Bits) : Bits :=
  List.replicate (3 * (marks es).length) false

private theorem polyVertexFuel : IsPolyTime vertexFuel := by
  have h := polySize (Polynomial.C 3 * Polynomial.X)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
  exact polyMarks.comp h

private def wireList (es : Bits) : Bits :=
  let r := List.range (vertexFuel es).length
  r.flatMap fun u => r.flatMap fun v =>
    emitWire (List.replicate u false) (List.replicate v false) es

private theorem polyWireList : IsPolyTime wireList := by
  unfold wireList
  have body := polyEmitWire (polyAfterFrame.comp polyFirstFrame) polyFirstFrame
    (polyAfterFrame.comp polyAfterFrame)
  simpa only [Function.comp_apply, id_eq, firstFrame_delimit, afterFrame_delimit] using
    polyTabulate (polyTabulate body (polyAfterFrame.comp polyVertexFuel) polyId)
      polyVertexFuel polyId

private theorem wireList_correct (es : List (ℕ × ℕ)) :
    wireList (bitEncode es) = bitEncode (edgeList es) := by
  have h : (vertexFuel (bitEncode es)).length = 3 * es.length := by simp [vertexFuel, marks_encode]
  rw [wireList, h, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap (edgeList es)]
  let f (e : ℕ × ℕ) := delimit (bitEncode e)
  have filter (xs : List (ℕ × ℕ)) :
      (xs.filter fun (u, v) => decide (u < v ∧ Touch es u v)).flatMap f =
        xs.flatMap fun (u, v) => if u < v ∧ Touch es u v then f (u, v) else [] := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      obtain ⟨u, v⟩ := e
      by_cases he : u < v ∧ Touch es u v <;>
        simp only [List.filter_cons, decide_eq_true_eq, he, true_and, ite_true, ite_false,
          List.flatMap_cons, List.nil_append, ih]
  unfold edgeList
  rw [filter]
  simp only [SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]
  refine List.flatMap_congr fun u hu => ?_
  refine List.flatMap_congr fun v hv => ?_
  exact emitWire_correct es u v (List.mem_range.mp hu) (List.mem_range.mp hv)

private def yesInstance : PartitionIntoCliquesInstance := (1, [], 1)

private theorem yesInstance_accepts :
    partitionIntoCliquesClawFreeDec (bitEncode yesInstance) = true := by
  have : Subsingleton (Fin yesInstance.1) := inferInstanceAs (Subsingleton (Fin 1))
  simp only [partitionIntoCliquesClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by simp [yesInstance], by simp [yesInstance]⟩, by decide, by decide⟩, ?_⟩,
    ⟨1, by decide, fun _ => 0, ?_⟩⟩
  · rintro ⟨c, a, b, d, h, -⟩
    exact h (Subsingleton.elim c a)
  · intro j u hu v hv hn
    exact (hn (Subsingleton.elim u v)).elim

private def coverOutput (es bound : Bits) : Bits :=
  let m := (marks es).length
  if decodeNat bound < m then
    delimit (encodeNat (vertexFuel es).length) ++ (delimit (wireList es) ++
      encodeNat (m + decodeNat bound))
  else bitEncode yesInstance

private def convertCover (x : Bits) : Bits :=
  let g := cliqueToDensest x
  let fields := afterFrame g
  let bound := firstFrame (afterFrame fields)
  if g.isEmpty || decide (decodeNat (firstFrame g) < decodeNat bound) then []
  else coverOutput (firstFrame fields) bound

private theorem polyConvertCover : IsPolyTime convertCover := by
  unfold convertCover coverOutput
  have hd := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have fields := hd.comp polyAfterFrame
  have es := fields.comp polyFirstFrame
  have k := (fields.comp polyAfterFrame).comp polyFirstFrame
  have m := (es.comp polyMarks).comp polyLengthBin
  have build := polyPack ((es.comp polyVertexFuel).comp polyLengthBin)
    (polyPack (es.comp polyWireList) (polyEncodeAdd m k))
  have reject := IsPolyTime.combine Bool.or (hd.comp polyIsEmpty)
    (polyNatLt (hd.comp polyFirstFrame) k)
  simpa only [Function.comp_apply, decide_eq_true_eq, decode_encodeNat]
    using polyIte reject (polyConst [])
      (polyIte (polyNatLt k m) build (polyConst (bitEncode yesInstance)))

private theorem cover_by_first {n k : ℕ} {bits : Bits}
    (hl : bits.length = (pairs n).length) (hm : (edgesOfBits n bits).length ≤ k) (hk : k ≤ n) :
    ∃ T : Finset (Fin n), T.card = k ∧ (toGraph n bits).IsVertexCover ↑T := by
  classical
  let left (i : Fin (edgesOfBits n bits).length) : Fin n :=
    ⟨(edgesOfBits n bits)[i.val].1, by
      have h := input_bounds hl _ (List.getElem_mem i.isLt)
      exact h.1.trans h.2⟩
  let S := Finset.univ.image left
  refine exact_cover hk S (Finset.card_image_le.trans (by simpa using hm))
    ((isCover_iff hl S).mpr fun i => ?_)
  exact ⟨⟨left i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, Or.inl rfl⟩

private theorem convertCover_correct (x : Bits) :
    vertexCoverDec x = partitionIntoCliquesClawFreeDec (convertCover x) := by
  have hfalse : partitionIntoCliquesClawFreeDec [] = false := rfl
  have reject (hd : cliqueToDensest x = []) :
      partitionIntoCliquesClawFreeDec (convertCover x) = false := by
    rw [convertCover, hd]
    exact hfalse
  cases hx : decodeKG x with
  | none =>
    rw [reject (by rw [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some d =>
    obtain ⟨k, n, bits⟩ := d
    by_cases h : bits.length = (pairs n).length
    · obtain rfl := (decodeKG_eq_some_iff.mp hx).symm
      let es := edgesOfBits n bits
      have hdata : (delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
          (delimit (encodeNat k) ++ encodeNat (k.choose 2)))).isEmpty = false := by
        cases encodeNat n <;> rfl
      simp only [convertCover, coverOutput, encode_graph _ _ _ h, hdata, Bool.false_or,
        firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decide_eq_true_eq, marks_encode]
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right h]
      by_cases hk : n < k
      · rw [ite_eq_left hk, hfalse, Bool.false_eq_true, iff_false]
        rintro ⟨S, hS, -⟩
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        omega
      · rw [ite_eq_right hk]
        by_cases hm : k < es.length
        · rw [ite_eq_left hm, wireList_correct]
          have hv : (vertexFuel (bitEncode es)).length = 3 * es.length := by
            simp [vertexFuel, marks_encode]
          rw [hv]
          change _ ↔ partitionIntoCliquesClawFreeDec (bitEncode (target es k)) = true
          simp only [partitionIntoCliquesClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq,
            wellFormed_target hm, true_and]
          constructor
          · rintro ⟨S, hS, hcov⟩
            exact cover_to_partition S hS.le ((isCover_iff h S).mp hcov)
          · intro hp
            obtain ⟨S, hS, hc⟩ := partition_to_cover (input_bounds h) hp
            exact exact_cover (le_of_not_gt hk) S hS ((isCover_iff h S).mpr hc)
        · rw [ite_eq_right hm, yesInstance_accepts]
          exact iff_of_true (cover_by_first h (le_of_not_gt hm) (le_of_not_gt hk)) rfl
    · rw [reject (by simp only [cliqueToDensest, hx, h, ite_false])]
      obtain rfl := (decodeKG_eq_some_iff.mp hx).symm
      rw [vertexCoverDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
      exact fun a => h a.1

/-- **SAT reduces to PARTITION INTO CLIQUES for claw-free graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT15]; Maffray and Preissmann
(1996); de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesClawFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesClawFreeDec := by
  exact (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans
    ⟨convertCover, polyConvertCover, convertCover_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree

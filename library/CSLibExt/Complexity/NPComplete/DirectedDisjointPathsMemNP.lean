/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedDisjointPathsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# DIRECTED DISJOINT PATHS belongs to NP

The certificate lists one path per terminal pair. A lockstep scan compares each path with its
own tail followed by the out-of-range vertex `n`. This checks the arcs and marks the last vertex
without having to compute a binary index. A single distinctness test on the concatenated paths
checks both simplicity and disjointness. The verifier checks distinctness on decoded vertex
values.

Even when `n` is large, a simple path has at most one more vertex than there are arcs, and each
vertex takes at most as many bits as `n` in canonical form.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MinimumEquivalentDigraph (list_frames size_decodeNat_le length_encode_list_le pairEqRaw arcOk
  arcOkRaw arcOkRaw_eq polyArcOkRaw)

private abbrev Instance := DirectedDisjointPathsInstance

/-! ### Distinctness on noncanonical inputs -/

-- Count raw frames and check, with the value test `r`, that equal values have equal payloads.
private def distinctBy (r : List Bool → List Bool → Bool) (x : List Bool) : Bool :=
  FrameCount.countCheck false x [true, true] &&
    allF (fun xs a => allF (fun b c => !r b c || decide (b = c)) a xs) x x

private theorem distinctBy_iff {α : Type} [BitstringEncoding α] {r : List Bool → List Bool → Bool}
    (hr : ∀ (p q : List Bool) (a b : α), bitDecode p = some a → bitDecode q = some b →
      (r p q = true ↔ a = b)) {x : List Bool} {as : List α} (hx : bitDecode x = some as) :
    distinctBy r x = true ↔ as.Nodup := by
  obtain ⟨ps, rfl, hp⟩ := list_frames hx
  have hd : ps.map (bitDecode (α := α)) = as.map some := by
    clear hx
    induction hp with
    | nil => rfl
    | cons h _ ih => simp [h, ih]
  have hr' : ∀ p ∈ ps, ∀ q ∈ ps, (r p q = true ↔ bitDecode (α := α) p = bitDecode q) := by
    intro p hp' q hq'
    obtain ⟨a, -, ha⟩ := List.mem_map.mp (hd ▸ List.mem_map_of_mem hp')
    obtain ⟨b, -, hb⟩ := List.mem_map.mp (hd ▸ List.mem_map_of_mem hq')
    rw [hr p q a b ha.symm hb.symm, ← ha, ← hb, Option.some_inj]
  have hc : FrameCount.countCheck false (ps.map delimit).flatten [true, true] = true ↔
      ps.Nodup := by
    simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
      beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil,
      List.nodup_iff_count_le_one]
    constructor
    · intro h a
      by_cases ha : a ∈ ps
      · have := h a ha
        omega
      · simp [List.count_eq_zero_of_not_mem ha]
    · intro h a _
      have := h a
      omega
  rw [distinctBy, Bool.and_eq_true, hc, ← List.nodup_map_iff (Option.some_injective α), ← hd]
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine h₁.map_on fun p hp' q hq' h => (h₂ p hp' q hq').resolve_left ?_
    simp [(hr' p hp' q hq').mpr h]
  · intro h
    have h₁ := h.of_map _
    refine ⟨h₁, fun p hp' q hq' => ?_⟩
    by_cases hpq : r p q = true
    · exact .inr ((List.nodup_map_iff_inj_on h₁).mp h p hp' q hq' ((hr' p hp' q hq').mp hpq))
    · exact .inl (by simpa using hpq)

private theorem polyDistinctBy {r : List Bool → List Bool → Bool}
    (hr : IsPolyTime fun s => r (firstFrame s) (afterFrame s))
    {X : List Bool → List Bool} (hX : IsPolyTime X) : IsPolyTime fun s => distinctBy r (X s) := by
  have he := (polyPair polyFirstFrame polyAfterFrame).comp
    MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP.polyListEq
  have hc := (polyPair hX (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have inner : IsPolyTime fun s => allF (fun b c => !r b c || decide (b = c))
      (afterFrame s) (firstFrame s) :=
    polyAllF (combine Bool.or (polyNotB hr) he) polyAfterFrame polyFirstFrame
  exact combine Bool.and hc (polyAllF inner hX hX)

-- The arc test of `MinimumEquivalentDigraph`, on two bit strings that decode to arcs.
private theorem pairEqRaw_iff {k e : List Bool} {a b : ℕ × ℕ} (hk : bitDecode k = some a)
    (he : bitDecode e = some b) : pairEqRaw k e = true ↔ a = b := by
  obtain ⟨hk₁, hk₂⟩ := decode_pair_fields hk
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [pairEqRaw, Option.some.inj hk₁, Option.some.inj hk₂, Option.some.inj he₁,
    Option.some.inj he₂, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
  exact and_congr eq_comm eq_comm

/-! ### Reading nested lists -/

private theorem unframe_paths {w : List Bool} {paths : List (List ℕ)}
    (hw : bitDecode w = some paths) : bitDecode (unframeBits w) = some paths.flatten := by
  obtain ⟨ps, rfl, hp⟩ := list_frames hw
  clear hw
  induction hp with
  | nil => simp [unframeBits, decode_list_nat]; rfl
  | @cons p l ps ls h _ ih =>
    rw [decode_list_nat] at h ih ⊢
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨cs, hc, hd⟩ := Option.map_eq_some_iff.mp ih
    have hu : unframeBits (delimit p ++ (ps.map delimit).flatten) =
        p ++ unframeBits (ps.map delimit).flatten := by simp [unframeBits, blocks_frame]
    rw [List.map_cons, List.flatten_cons, hu, blocks_decode_sound hb, blocks_decode_sound hc,
      ← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit]
    simp [hd]

-- The first frame and the shifted list with a final sentinel, including for the empty path.
private theorem shift_path {w : List Bool} {l : List ℕ} (hw : bitDecode w = some l)
    (N : List Bool) :
    decodeNat (firstFrame w) = l.getD 0 0 ∧
      bitDecode (afterFrame w ++ delimit N) = some (l.tail ++ [decodeNat N]) := by
  rw [decode_list_nat] at hw
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [blocks_decode_sound hp, decode_list_nat]
  have he : afterFrame (ps.map delimit).flatten ++ delimit N =
      ((ps.tail ++ [N]).map delimit).flatten := by cases ps <;> simp
  rw [he, undelimitBlocks_flatten_delimit]
  cases ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons => simp [List.getD_eq_getElem?_getD]

/-! ### Path checks -/

private def Path (i : Instance) (e : ℕ × ℕ) (l : List ℕ) : Prop :=
  l.length ≥ 1 ∧ l.getD 0 0 = e.1 ∧ l.getD (l.length - 1) 0 = e.2 ∧
    (∀ v ∈ l, v < i.1) ∧ ∀ j, j + 1 < l.length → DAdj i.2.1 (l.getD j 0) (l.getD (j + 1) 0)

private def Step (i : Instance) (t a b : ℕ) : Prop :=
  a < i.1 ∧ (if b = i.1 then a = t else DAdj i.2.1 a b = true)

private theorem steps_iff (i : Instance) (e : ℕ × ℕ) (l : List ℕ) :
    l.getD 0 0 = e.1 ∧ List.Forall₂ (Step i e.2) l (l.tail ++ [i.1]) ↔ Path i e l := by
  rw [List.forall₂_iff_get]
  simp only [List.get_eq_getElem, List.length_append, List.length_tail, List.length_cons,
    List.length_nil, Step]
  constructor
  · rintro ⟨hhead, hlen, hs⟩
    have hlt (j : ℕ) (hj : j < l.length) := (hs j hj (by omega)).1
    refine ⟨by omega, hhead, ?_, List.forall_mem_iff_getElem.mpr hlt, ?_⟩
    · have h := (hs (l.length - 1) (by omega) (by omega)).2
      rw [List.getElem_append_right (by simp)] at h
      rw [List.getD_eq_getElem _ _ (show l.length - 1 < l.length by omega)]
      simpa using h
    · intro j hj
      have h := (hs j (by omega) (by omega)).2
      rw [List.getElem_append_left (by simp; omega), List.getElem_tail,
        ite_eq_right (hlt _ hj).ne] at h
      rwa [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hj), List.getD_eq_getElem _ _ hj]
  · rintro ⟨hlen, hhead, hlast, hlt, hs⟩
    refine ⟨hhead, by omega, fun j hj _ => ⟨hlt _ (List.getElem_mem hj), ?_⟩⟩
    by_cases h : j + 1 < l.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_tail,
        ite_eq_right (hlt _ (List.getElem_mem h)).ne]
      simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ h] using hs j h
    · have he : j = l.length - 1 := by omega
      subst j
      rw [List.getElem_append_right (by simp)]
      rw [List.getD_eq_getElem _ _ hj] at hlast
      simpa using hlast

-- The context holds the target followed by the instance.
private def stepRaw (c a b : List Bool) : Bool :=
  decide (decodeNat a < decodeNat (firstFrame (afterFrame c))) &&
    if decide (decodeNat b = decodeNat (firstFrame (afterFrame c))) then
      decide (decodeNat a = decodeNat (firstFrame c))
    else anyF pairEqRaw (delimit a ++ b) (firstFrame (afterFrame (afterFrame c)))

private def pathRaw (x e w : List Bool) : Bool :=
  decide (decodeNat (firstFrame w) = decodeNat (firstFrame e)) &&
    all2 stepRaw (delimit (afterFrame e) ++ x) w (afterFrame w ++ delimit (firstFrame x))

private theorem pathRaw_iff {x e w : List Bool} {i : Instance} {a : ℕ × ℕ} {l : List ℕ}
    (hx : bitDecode x = some i) (he : bitDecode e = some a) (hw : bitDecode w = some l) :
    pathRaw x e w = true ↔ Path i a l := by
  classical
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hr
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  obtain ⟨hhead, htail⟩ := shift_path hw (firstFrame x)
  rw [Option.some.inj hN] at htail
  rw [pathRaw, Bool.and_eq_true, decide_eq_true_eq, hhead, Option.some.inj h₁, ← steps_iff,
    all2_decode (Q := fun u v => decide (Step i a.2 u v)) hw htail ?_, List.forall₂_iff_zip]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
  intro p q u v hp hq
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [stepRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hp,
    Option.some.inj hq, Option.some.inj hN, Option.some.inj h₂, Bool.and_eq_true,
    decide_eq_true_eq, Step]
  rw [anyF_decode (Q := fun b => decide ((u, v) = b)) hE (by
    intro r b hb
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    simp [pairEqRaw, Option.some.inj hb₁, Option.some.inj hb₂, Option.some.inj hp,
      Option.some.inj hq, Prod.ext_iff, eq_comm])]
  split <;> simp [DAdj]

/-! ### The verifier and its specification -/

private def checkPathsRaw (x w : List Bool) : Bool :=
  let E := firstFrame (afterFrame x)
  distinctBy pairEqRaw E && (allF arcOkRaw (firstFrame x) E &&
    (distinctBy (fun b c => decide (decodeNat b = decodeNat c)) (unframeBits w) &&
      all2 pathRaw x (afterFrame (afterFrame x)) w))

private def verifyPaths (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := List (List ℕ)) q.2).isSome &&
    checkPathsRaw q.1 q.2

private def Valid (i : Instance) (paths : List (List ℕ)) : Prop :=
  i.2.1.Nodup ∧ (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
    paths.flatten.Nodup ∧ List.Forall₂ (Path i) i.2.2 paths

private theorem verifyPaths_iff {x w : List Bool} {i : Instance} {paths : List (List ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some paths) :
    verifyPaths (x, w) = true ↔ Valid i paths := by
  classical
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hP⟩ := decode_pair_fields hr
  simp only [verifyPaths, hx, hw, Option.isSome_some, Bool.true_and, checkPathsRaw,
    Bool.and_eq_true, distinctBy_iff (fun _ _ _ _ => pairEqRaw_iff) hE,
    distinctBy_iff (r := fun b c => decide (decodeNat b = decodeNat c)) (fun _ _ _ _ hp hq => by
      rw [decide_eq_true_iff, Option.some.inj hp, Option.some.inj hq]) (unframe_paths hw),
    all2_decode (Q := fun e l => decide (Path i e l)) hP hw (fun _ _ _ _ he hl =>
      Bool.eq_iff_iff.mpr ((pathRaw_iff hx he hl).trans decide_eq_true_iff.symm)),
    allF_decode (P := arcOkRaw) (c := firstFrame x) (Q := arcOk i.1) hE
      (fun _ _ he => by rw [arcOkRaw_eq _ he, Option.some.inj hN]),
    Valid, List.forall₂_iff_zip]
  simp [arcOk, and_assoc]

private theorem valid_sound {i : Instance} {paths : List (List ℕ)} (h : Valid i paths) :
    WellFormed i ∧ DirectedDisjointPathsFeasible i := by
  obtain ⟨hE, ha, hnd, hp⟩ := h
  obtain ⟨hlen, hpath⟩ := List.forall₂_iff_get.mp hp
  obtain ⟨hsimple, hdis⟩ := List.nodup_flatten.mp hnd
  refine ⟨⟨hE, ha, List.forall_mem_iff_getElem.mpr ?_⟩, paths, hlen.symm, ?_, ?_⟩
  · intro j hj
    have hj' : j < paths.length := by omega
    obtain ⟨hl, hs, ht, hv, -⟩ := hpath j hj hj'
    simp only [List.get_eq_getElem] at hl hs ht hv
    rw [← hs, ← ht, List.getD_eq_getElem _ _ (show 0 < paths[j].length by omega),
      List.getD_eq_getElem _ _ (show paths[j].length - 1 < paths[j].length by omega)]
    exact ⟨hv _ (List.getElem_mem _), hv _ (List.getElem_mem _)⟩
  · intro j hj
    have hj' : j < paths.length := by omega
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj]
    exact ⟨hsimple _ (List.getElem_mem hj'), hpath j hj hj'⟩
  · intro p hp q hq hne v _
    have hp' : p < paths.length := by omega
    have hq' : q < paths.length := by omega
    rw [List.getD_eq_getElem _ _ hp', List.getD_eq_getElem _ _ hq']
    have hpair := List.pairwise_iff_getElem.mp hdis
    intro hv
    rcases hne.lt_or_gt with h | h
    · exact List.disjoint_left.mp (hpair p q hp' hq' h) hv
    · exact List.disjoint_left.mp (hpair q p hq' hp' h).symm hv

private theorem valid_complete {i : Instance} (hw : WellFormed i)
    (hf : DirectedDisjointPathsFeasible i) : ∃ paths, Valid i paths := by
  obtain ⟨paths, hlen, hp, hd⟩ := hf
  have hpath (j : ℕ) (hj : j < paths.length) (hj' : j < i.2.2.length) :
      paths[j].Nodup ∧ Path i i.2.2[j] paths[j] := by
    simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj', Path] using hp j hj'
  refine ⟨paths, hw.1, hw.2.1, List.nodup_flatten.mpr ⟨List.forall_mem_iff_getElem.mpr
    (fun j hj => (hpath j hj (by omega)).1), List.pairwise_iff_getElem.mpr ?_⟩,
    List.forall₂_iff_get.mpr ⟨hlen.symm, fun j hj hj' => (hpath j hj' hj).2⟩⟩
  intro p q hp' hq' hpq
  refine List.disjoint_left.mpr fun v hv => ?_
  have hlt := (hpath p hp' (by omega)).2.2.2.2.1 v hv
  have h := hd p (by omega) q (by omega) hpq.ne v hlt
  rw [List.getD_eq_getElem _ _ hp', List.getD_eq_getElem _ _ hq'] at h
  exact h hv

/-! ### Time complexity -/

private theorem polyPath : IsPolyTime fun s => pathRaw (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have u := A.comp F
  have v := A.comp A
  have n := (F.comp A).comp F
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A))
  have hs : IsPolyTime fun s => stepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatLt u n) (polyIteB (polyNatEq v n) (polyNatEq u (F.comp F))
      (polyAnyF hPair (polyPack u v) (((F.comp A).comp A).comp F)))
  exact combine Bool.and (polyNatEq (v.comp F) (u.comp F))
    (polyAll2 hs (polyPack (u.comp A) F) v (polyAppend (v.comp A) ((F.comp F).comp polyDelimit)))

private theorem polyVerifyPaths : IsPolyTime verifyPaths := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have U : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := F.comp U
  have W := A.comp U
  have E := (X.comp A).comp F
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list pair) (polyDecodable_list pair))
  have cert := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A))
  have h : IsPolyTime fun s =>
      checkPathsRaw (unframeBits (firstFrame s)) (unframeBits (afterFrame s)) :=
    combine Bool.and (polyDistinctBy hPair E) (combine Bool.and
      (polyAllF polyArcOkRaw (X.comp F) E)
      (combine Bool.and (polyDistinctBy (polyNatEq F A) (W.comp U))
        (polyAll2 polyPath X ((X.comp A).comp A) W)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ X) (cert _ W)) h) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp [he, unframeBits_encode, verifyPaths]

/-! ### Certificate size -/

-- Apart from the first vertex, every vertex is the head of some arc.
private theorem path_length {i : Instance} {e : ℕ × ℕ} {l : List ℕ} (hp : Path i e l)
    (hnd : l.Nodup) : l.length ≤ i.2.1.length + 1 := by
  have hsub : l ⊆ e.1 :: i.2.1.map Prod.snd := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    cases j with
    | zero =>
      have h := hp.2.1
      rw [List.getD_eq_getElem _ _ hj] at h
      exact List.mem_cons.mpr (.inl h)
    | succ j =>
      have h := hp.2.2.2.2 j hj
      rw [DAdj, List.contains_iff_mem, List.getD_eq_getElem _ _ hj] at h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  simpa using (hnd.subperm hsub).length_le

private theorem certificate_bound {x : List Bool} {i : Instance} {paths : List (List ℕ)}
    (hx : bitDecode x = some i) (h : Valid i paths) :
    (bitEncode paths).length ≤ 8 * (x.length + 1) ^ 3 := by
  obtain ⟨-, -, hnd, hp⟩ := h
  obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hp
  have hn : i.1.size ≤ x.length := by
    obtain ⟨N, r, rfl, hN, -⟩ := decoded_pair_parts hx
    have he : decodeNat N = i.1 := Option.some.inj hN
    rw [← he, List.length_append, length_delimit]
    have := size_decodeNat_le N
    omega
  have hE : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hP : paths.length ≤ x.length := by
    obtain ⟨N, r, rfl, -, hr⟩ := decoded_pair_parts hx
    rw [← hlen, List.length_append]
    exact (decoded_snd_list_length_le hr).trans (Nat.le_add_left _ _)
  have hbits : ∀ l ∈ paths, (bitEncode l).length ≤ (x.length + 1) * (2 * x.length + 1) := by
    intro l hl
    have hd := (List.nodup_flatten.mp hnd).1 l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
    have hv := hall j (hlen.symm ▸ hj) hj
    simp only [List.get_eq_getElem] at hv
    have hb := path_length hv hd
    exact (list_nat_encode_length_le _ x.length fun v h =>
      (Nat.size_le_size (hv.2.2.2.1 v h).le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  refine (length_encode_list_le paths _ hbits).trans ((Nat.mul_le_mul_right _ hP).trans ?_)
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **DIRECTED DISJOINT PATHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem directedDisjointPaths_mem_NP :
    directedDisjointPathsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 3, verifyPaths, polyVerifyPaths, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [directedDisjointPathsDec, hx, verifyPaths]
  | some i =>
    simp only [directedDisjointPathsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨paths, hp⟩ := valid_complete hw hf
      exact ⟨bitEncode paths, by simpa using certificate_bound hx hp,
        (verifyPaths_iff hx (bitDecode_bitEncode paths)).mpr hp⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (List ℕ)) w with
      | none => simp [verifyPaths, hw] at hv
      | some paths => exact valid_sound ((verifyPaths_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

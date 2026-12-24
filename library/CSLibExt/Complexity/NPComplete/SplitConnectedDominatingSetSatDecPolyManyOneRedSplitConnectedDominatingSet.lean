/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSetDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to connected domination on split graphs

`satDec_polyManyOneRed_splitConnectedDominatingSet` factors through vertex cover.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet

section Helpers

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst polyLengthLe)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction

private abbrev Word := List Bool

private theorem polySelf : IsPolyTime (fun x : Word => x) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  have e : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () = fun x => x := by
    funext x
    induction x <;> simp_all [scan]
  rwa [e] at h

private def unary (n : ℕ) := List.replicate n true

private def paint (b : Bool) : Word → Word :=
  scan (fun (_ : Unit) _ => ((), [b])) (fun _ => []) ()

private theorem paint_eq (b : Bool) (x : Word) : paint b x = List.replicate x.length b := by
  unfold paint
  induction x <;> simp_all [scan, List.replicate_succ]

private theorem polyPaint (b : Bool) : IsPolyTime (paint b) := polyScan _ _ _

-- The converter writes the unary parameter as the third field of the output tuple.
private def binary (x : Word) :=
  firstFrame (afterFrame (afterFrame (cliqueToDensest (x ++ [false, false]))))

private theorem polyBinary : IsPolyTime binary :=
  (((polyAppend polySelf (polyConst [false, false])).comp isPolyTime_cliqueToDensest).comp
    polyAfterFrame).comp (polyAfterFrame.comp polyFirstFrame)

private theorem tuple_fields (n k : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (n, es, k, k.choose 2) =
      delimit (bitEncode n) ++ (delimit (bitEncode es) ++
        (delimit (bitEncode k) ++ bitEncode (k.choose 2))) := rfl

private theorem binary_eq (n : ℕ) : binary (unary n) = bitEncode n := by
  change firstFrame (afterFrame (afterFrame (cliqueToDensest (encodeKG n 0 [])))) = _
  rw [cliqueToDensest, decodeKG_encodeKG]
  simp only [show (pairs 0).length = 0 from rfl, List.length_nil, ite_true, tuple_fields]
  simp only [afterFrame_delimit, firstFrame_delimit]

-- A quadratic reserve pays for the growing output of an indexed traversal.
private def reserve (i xs : Word) :=
  List.replicate (32 * (i.length + (xs.length + xs.length) + 1) ^ 2) false

private def state (i xs out : Word) :=
  delimit i ++ (delimit xs ++ (delimit out ++ reserve i xs))

private theorem polyState {i xs out : Word → Word}
    (hi : IsPolyTime i) (hx : IsPolyTime xs) (ho : IsPolyTime out) :
    IsPolyTime (fun x => state (i x) (xs x) (out x)) := by
  apply polyPack hi
  apply polyPack hx
  apply polyPack ho
  have h := (polyAppend hi (polyAppend hx hx)).comp
    (polySize (Polynomial.C 32 * (Polynomial.X + 1) ^ 2))
  convert h using 1
  funext x
  simp [reserve]

private def next (f : Word → Word) (s : Word) :=
  let i := firstFrame s
  let xs := firstFrame (afterFrame s)
  let out := firstFrame (afterFrame (afterFrame s))
  if xs.isEmpty then s else
    state (true :: i) (afterFrame xs) (out ++ f (delimit i ++ firstFrame xs))

private def step (f : Word → Word) (s : Word) :=
  if (next f s).length ≤ s.length then next f s else s

private theorem polyStep {f : Word → Word} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hi := polyFirstFrame
  have hx := polyAfterFrame.comp polyFirstFrame
  have ho := polyAfterFrame.comp hx
  have hn : IsPolyTime (next f) :=
    polyIte (hx.comp polyIsEmpty) polySelf
      (polyState (polyAppend (polyConst [true]) hi) (hx.comp polyAfterFrame)
        (polyAppend ho ((polyPack hi (hx.comp hi)).comp hf)))
  unfold step
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte ((polyPair polySelf hn).comp polyLengthLe) hn polySelf

private def walk (f : Word → Word) (i xs : Word) :=
  let s := state i xs []
  firstFrame (afterFrame (afterFrame ((step f)^[(bitEncode s).length + 1] s)))

private theorem polyWalk {f i xs : Word → Word}
    (hf : IsPolyTime f) (hi : IsPolyTime i) (hx : IsPolyTime xs) :
    IsPolyTime (fun x => walk f (i x) (xs x)) := by
  have ht := (polyStep hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split <;> omega)
  exact ((polyState hi hx (polyConst [])).comp ht).comp
    (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))

private def emit (f : Word → Word) : ℕ → List Word → Word
  | _, [] => []
  | i, x :: xs => f (delimit (unary i) ++ x) ++ emit f (i + 1) xs

private def frames (xs : List Word) := (xs.map delimit).flatten

private theorem walk_eq (f : Word → Word) (i : ℕ) (xs : List Word)
    (hb : ∀ j x, (f (delimit (unary j) ++ x)).length ≤ 16 * (j + x.length + 1)) :
    walk f (unary i) (frames xs) = emit f i xs := by
  suffices h : ∀ (ys : List Word) (j : ℕ) (out : Word) (k : ℕ), ys.length ≤ k →
      firstFrame (afterFrame (afterFrame ((step f)^[k] (state (unary j) (frames ys) out)))) =
        out ++ emit f j ys by
    apply h xs i []
    have := length_le_length_flatten_delimit xs
    rw [length_bitEncode_bits]
    simp only [state, frames, List.length_append, length_delimit]
    omega
  intro ys
  induction ys with
  | nil =>
    intro j out k _
    have he : step f (state (unary j) (frames []) out) = state (unary j) (frames []) out := by
      simp [step, next, state, frames]
    rw [Function.iterate_fixed he]
    simp [state, emit]
  | cons x ys ih =>
    intro j out k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      let b := f (delimit (unary j) ++ x)
      have he : next f (state (unary j) (frames (x :: ys)) out) =
          state (unary (j + 1)) (frames ys) (out ++ b) := by
        have hn : delimit x ≠ [] := by cases x <;> simp [delimit]
        simp [next, state, frames, unary, List.replicate_succ, hn, b]
      have hl : (next f (state (unary j) (frames (x :: ys)) out)).length ≤
          (state (unary j) (frames (x :: ys)) out).length := by
        rw [he]
        have hb' : b.length ≤ 16 * (j + x.length + 1) := hb j x
        change _ ≤ (state _ (delimit x ++ frames ys) _).length
        simp only [state, reserve, List.length_append, length_delimit, List.length_replicate,
          unary] at *
        nlinarith
      rw [Function.iterate_succ_apply, step, ite_eq_left hl, he, ih _ _ _ (by simpa using hk)]
      simp [emit, b]

private def extract (x : Word) := firstFrame (afterFrame (cliqueToDensest x))

private theorem polyExtract : IsPolyTime extract :=
  isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame)

private theorem extract_eq (k n : ℕ) (w : Word) (hw : w.length = (pairs n).length) :
    extract (encodeKG k n w) = bitEncode (edgesOfBits n w) := by
  simp only [extract, cliqueToDensest, decodeKG_encodeKG, hw, ite_true, tuple_fields,
    afterFrame_delimit, firstFrame_delimit]

private def triangle (x : Word) := walk firstFrame [] (paint false x)

private theorem triangle_eq (n : ℕ) :
    triangle (unary n) = unary (pairs n).length := by
  have he (j m : ℕ) : emit firstFrame j (List.replicate m []) =
      unary ((pairs m).length + m * j) := by
    induction m generalizing j with
    | zero => simp [emit, pairs, unary]
    | succ m ih =>
      rw [List.replicate_succ, emit, firstFrame_delimit, ih, length_pairs_succ]
      unfold unary
      rw [← List.replicate_add]
      congr 1
      ring
  have hf : paint false (unary n) = frames (List.replicate n []) := by
    rw [paint_eq]
    simp only [unary, List.length_replicate]
    induction n <;> simp_all [frames, List.replicate_succ, delimit]
  rw [triangle, hf]
  change walk firstFrame (unary 0) (frames (List.replicate n [])) = _
  rw [
    walk_eq firstFrame 0 _ (by intros; rw [firstFrame_delimit]; simp [unary]; omega), he]
  simp

private theorem polyTriangle : IsPolyTime triangle :=
  polyWalk polyFirstFrame (polyConst []) (polyPaint false)

private def completeEdges (x : Word) :=
  extract ([false] ++ (x ++ ([false] ++ triangle x)))

private theorem polyComplete : IsPolyTime completeEdges :=
  (polyAppend (polyConst [false]) (polyAppend polySelf
    (polyAppend (polyConst [false]) polyTriangle))).comp polyExtract

private theorem complete_eq (n : ℕ) : completeEdges (unary n) = bitEncode (pairs n) := by
  rw [completeEdges, triangle_eq]
  change extract (encodeKG 0 n (unary (pairs n).length)) = _
  rw [extract_eq _ _ _ (by simp [unary])]
  suffices h : ∀ es : List (ℕ × ℕ), markedEdges es (unary es.length) = es by
    exact congrArg bitEncode (h _)
  intro es
  induction es <;> simp_all [markedEdges, unary, List.replicate_succ]

private def spokes (s : Word) :=
  let z := binary (firstFrame s)
  let p := afterFrame s
  delimit (delimit (firstFrame p) ++ z) ++ delimit (delimit (afterFrame p) ++ z)

private theorem polySpokes : IsPolyTime spokes := by
  have hz := polyFirstFrame.comp polyBinary
  exact polyAppend ((polyPack (polyAfterFrame.comp polyFirstFrame) hz).comp polyDelimit)
    ((polyPack (polyAfterFrame.comp polyAfterFrame) hz).comp polyDelimit)

private def links : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | j, e :: es => (e.1, j) :: (e.2, j) :: links (j + 1) es

private theorem links_eq (i : ℕ) (es : List (ℕ × ℕ)) :
    walk spokes (unary i) (bitEncode es) = bitEncode (links i es) := by
  have hb (j : ℕ) (x : Word) :
      (spokes (delimit (unary j) ++ x)).length ≤ 16 * (j + x.length + 1) := by
    have := length_frames x
    have hj : j.size ≤ j := Nat.size_le.mpr (Nat.lt_two_pow_self)
    simp only [spokes, firstFrame_delimit, afterFrame_delimit, binary_eq, List.length_append,
      length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  change walk spokes (unary i) (frames (es.map bitEncode)) = _
  rw [walk_eq _ _ _ hb]
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    have hp : bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 := rfl
    simp only [List.map_cons, emit, ih, spokes, firstFrame_delimit, afterFrame_delimit,
      hp, binary_eq, List.append_assoc]
    rfl

private theorem count_eq (es : List (ℕ × ℕ)) :
    walk (fun _ => [true]) [] (bitEncode es) = unary es.length := by
  change walk _ (unary 0) (frames (es.map bitEncode)) = _
  rw [walk_eq _ _ _ (by intros; simp; omega)]
  generalize 0 = i
  induction es generalizing i with
  | nil => rfl
  | cons e es ih => simp [emit, ih, unary, List.replicate_succ]

private def cut (left : Bool) : Word → Word :=
  scan (fun q b => (q && b, if (if left then q && b else !q) then [b] else []))
    (fun _ => []) true

private theorem cut_eq (left : Bool) (n : ℕ) (r : Word) :
    cut left (unary n ++ false :: r) = if left then unary n else r := by
  have ht (l : Bool) :
      scan (fun q b => (q && b, if (if l then q && b else !q) then [b] else []))
        (fun _ => []) false r = if l then [] else r := by
    induction r <;> cases l <;> simp_all [scan]
  unfold cut unary
  induction n with
  | zero =>
    cases left
    · simpa [scan] using ht false
    · simpa [scan] using ht true
  | succ n ih => cases left <;> simp_all [List.replicate_succ, scan]

private def build (n k : ℕ) (es : List (ℕ × ℕ)) : SplitConnectedDominatingSetInstance :=
  (n + 2 + es.length, pairs (n + 1) ++ (n, n + 1) :: links (n + 2) es, k + 1)

private def assemble (n k es : Word) :=
  let a := [true] ++ n
  let b := [true] ++ a
  delimit (binary (b ++ walk (fun _ => [true]) [] es)) ++
    (delimit (completeEdges a ++
      (delimit (delimit (binary n) ++ binary a) ++ walk spokes b es)) ++
      binary ([true] ++ k))

private def transform (s : Word) :=
  let n := cut true (cut false s)
  let k := cut true s
  if k.length ≤ n.length then assemble n k (extract s) else []

private theorem polyTransform : IsPolyTime transform := by
  have hk : IsPolyTime (cut true) := polyScan _ _ _
  have hr : IsPolyTime (cut false) := polyScan _ _ _
  have hn := hr.comp hk
  have ha := polyAppend (polyConst [true]) hn
  have hb := polyAppend (polyConst [true]) ha
  have hc := polyWalk (polyConst [true]) (polyConst []) polyExtract
  have he := polyPack (hn.comp polyBinary) (ha.comp polyBinary)
  have hl := polyAppend (ha.comp polyComplete)
    (polyPack he (polyWalk polySpokes hb polyExtract))
  have h := polyPack ((polyAppend hb hc).comp polyBinary)
    (polyPack hl ((polyAppend (polyConst [true]) hk).comp polyBinary))
  unfold transform assemble
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte ((polyPair hn hk).comp polyLengthLe) h (polyConst [])

private theorem transform_eq (k n : ℕ) (w : Word) (hw : w.length = (pairs n).length) :
    transform (encodeKG k n w) =
      if k ≤ n then bitEncode (build n k (edgesOfBits n w)) else [] := by
  have hc : encodeKG k n w = unary k ++ false :: (unary n ++ false :: w) := rfl
  have hl (i : ℕ) : (unary i).length = i := List.length_replicate
  have ha (i : ℕ) : [true] ++ unary i = unary (i + 1) := (List.replicate_succ ..).symm
  have hd (i j : ℕ) : unary i ++ unary j = unary (i + j) := (List.replicate_add ..).symm
  unfold transform
  rw [extract_eq _ _ _ hw, hc]
  simp only [cut_eq, Bool.false_eq_true, ite_false, ite_true, hl, assemble, ha,
    count_eq, hd, binary_eq, complete_eq, links_eq]
  have happ (xs ys : List (ℕ × ℕ)) : bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    change frames ((xs ++ ys).map bitEncode) = _
    simp only [frames, List.map_append, List.flatten_append]
    rfl
  unfold build
  split
  · change _ = delimit (bitEncode _) ++ (delimit (bitEncode
      (pairs (n + 1) ++ (n, n + 1) :: links (n + 2) (edgesOfBits n w))) ++ bitEncode _)
    rw [happ]
    rfl
  · rfl

private abbrev Valid (n : ℕ) (es : List (ℕ × ℕ)) :=
  ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private theorem mem_links (j a b : ℕ) (es : List (ℕ × ℕ)) :
    (a, b) ∈ links j es ↔ ∃ i : ℕ, ∃ h : i < es.length,
      b = j + i ∧ (a = es[i].1 ∨ a = es[i].2) := by
  induction es generalizing j with
  | nil => simp [links]
  | cons e es ih =>
    simp only [links, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, he, ha⟩)
      · exact ⟨0, by simp, rfl, Or.inl rfl⟩
      · exact ⟨0, by simp, rfl, Or.inr rfl⟩
      · exact ⟨i + 1, by simpa, by omega, ha⟩
    · rintro ⟨_ | i, hi, he, ha⟩
      · simp only [List.getElem_cons_zero] at ha
        rcases ha with ha | ha
        · exact Or.inl ⟨ha, he⟩
        · exact Or.inr (Or.inl ⟨ha, he⟩)
      · exact Or.inr (Or.inr ⟨i, by simpa using hi, by omega, ha⟩)

private theorem nodup_links {n : ℕ} {es : List (ℕ × ℕ)} (hv : Valid n es) (j : ℕ) :
    (links j es).Nodup := by
  induction es generalizing j with
  | nil => simp [links]
  | cons e es ih =>
    have h := hv e (by simp)
    have hn (a : ℕ) : (a, j) ∉ links (j + 1) es := by
      rw [mem_links]
      rintro ⟨i, _, he, _⟩
      omega
    simp [links, hn, h.1.ne, ih (fun p hp => hv p (by simp [hp]))]

variable {n k : ℕ} {es : List (ℕ × ℕ)}

private theorem bounds (hv : Valid n es) {a b : ℕ}
    (h : (a, b) ∈ (build n k es).2.1) :
    a ≤ n ∧ a < b ∧ b < n + 2 + es.length := by
  simp only [build, List.mem_append, mem_pairs, List.mem_cons, Prod.mk.injEq, mem_links] at h
  rcases h with h | h | ⟨i, hi, hb, ha⟩
  · omega
  · omega
  · have := hv _ (List.getElem_mem hi)
    omega

private abbrev V (n : ℕ) (es : List (ℕ × ℕ)) := Fin (n + 2 + es.length)

private theorem adjacent (u v : V n es) :
    (Graph (build n k es)).Adj u v ↔ u ≠ v ∧
      ((u.val, v.val) ∈ (build n k es).2.1 ∨ (v.val, u.val) ∈ (build n k es).2.1) :=
  Iff.rfl

private theorem clique (n k : ℕ) (es : List (ℕ × ℕ)) :
    (Graph (build n k es)).IsClique {v | v.val ≤ n} := by
  intro u hu v hv hne
  change u.val ≤ n at hu
  change v.val ≤ n at hv
  have := Fin.val_ne_of_ne hne
  apply (adjacent (n := n) (es := es) (k := k) u v).mpr
  refine ⟨hne, ?_⟩
  simp only [build, List.mem_append, mem_pairs]
  omega

private theorem wellFormed (hv : Valid n es) : WellFormed (build n k es) := by
  refine ⟨⟨?_, ?_⟩, ⟨_, clique n k es, ?_⟩, Nat.succ_pos _⟩
  · change (pairs (n + 1) ++ (n, n + 1) :: links (n + 2) es).Nodup
    rw [List.nodup_append]
    refine ⟨pairs_nodup _, List.nodup_cons.mpr ⟨?_, nodup_links hv _⟩, ?_⟩
    · rw [mem_links]
      rintro ⟨i, _, he, _⟩
      omega
    · rintro ⟨a, b⟩ ha p hb heq
      rw [mem_pairs] at ha
      subst p
      simp only [List.mem_cons, Prod.mk.injEq, mem_links] at hb
      rcases hb with h | ⟨i, _, he, _⟩ <;> omega
  · rintro ⟨a, b⟩ he
    obtain ⟨_, h, hb⟩ := bounds hv he
    exact ⟨h.trans hb, hb, h.ne, fun hr => h.not_gt (bounds hv hr).2.1⟩
  · intro u hu v hv' _ h
    change ¬u.val ≤ n at hu
    change ¬v.val ≤ n at hv'
    exact (adjacent u v |>.mp h).2.elim (fun e => hu (bounds hv e).1)
      (fun e => hv' (bounds hv e).1)

private def Covers (k : ℕ) (es : List (ℕ × ℕ)) :=
  ∃ t : Finset ℕ, t.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ t ∨ e.2 ∈ t

private theorem feasible (hv : Valid n es) (hc : Covers k es) :
    SplitConnectedDominatingSetFeasible (build n k es) := by
  obtain ⟨t, ht, hit⟩ := hc
  let s := Finset.univ.filter (fun v : V n es => v.val ∈ insert n t ∧ v.val ≤ n)
  have hs (v : V n es) : v ∈ s ↔ v.val ∈ insert n t ∧ v.val ≤ n := by simp [s]
  let d : V n es := ⟨n, by omega⟩
  have hd : d ∈ s := (hs _).mpr ⟨Finset.mem_insert_self .., le_rfl⟩
  have hcl {u v : V n es} (hu : u ∈ s) (hh : v.val ≤ n) (hne : u ≠ v) :
      (Graph (build n k es)).Adj u v := clique n k es ((hs u).mp hu).2 hh hne
  refine ⟨s, ?_, ?_, ?_⟩
  · have hsub : s.image Fin.val ⊆ insert n t := by
      intro a ha
      obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp ha
      exact ((hs v).mp hv').1
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h
    exact h.trans ((Finset.card_insert_le ..).trans (Nat.succ_le_succ ht))
  · intro v
    change v ∈ s ∨ ∃ u ∈ s, (Graph (build n k es)).Adj u v
    by_cases he : d = v
    · exact Or.inl (he ▸ hd)
    right
    by_cases h : v.val ≤ n
    · exact ⟨d, hd, hcl hd h he⟩
    by_cases hl : v.val = n + 1
    · refine ⟨d, hd, (adjacent _ _).mpr ⟨he, Or.inl ?_⟩⟩
      simp [build, d, hl]
    change Fin (n + 2 + es.length) at v
    let i := v.val - (n + 2)
    have hlt : v.val < n + 2 + es.length := v.isLt
    have hi : i < es.length := by unfold i; omega
    have hb := hv _ (List.getElem_mem hi)
    obtain ⟨a, ha, hm, heq⟩ : ∃ a, a < n ∧ a ∈ t ∧ (a = es[i].1 ∨ a = es[i].2) := by
      rcases hit _ (List.getElem_mem hi) with hm | hm
      · exact ⟨_, hb.1.trans hb.2, hm, Or.inl rfl⟩
      · exact ⟨_, hb.2, hm, Or.inr rfl⟩
    let u : V n es := ⟨a, by omega⟩
    refine ⟨u, (hs u).mpr ⟨Finset.mem_insert_of_mem hm, ha.le⟩,
      (adjacent u v).mpr ⟨?_, Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))⟩⟩
    · intro eq
      have : a = v.val := congrArg Fin.val eq
      omega
    · exact (mem_links _ _ _ _).mpr ⟨i, hi, by unfold i; omega, heq⟩
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    let u : (↑s : Set (V n es)) := ⟨d, hd⟩
    refine ⟨u, fun v => ?_⟩
    by_cases he : u = v
    · subst v
      exact SimpleGraph.Reachable.refl _
    exact SimpleGraph.Adj.reachable (show
      ((Graph (build n k es)).induce (↑s : Set (V n es))).Adj u v from
        hcl u.property ((hs _).mp v.property).2 (fun h => he (Subtype.ext h)))

private theorem recover (hv : Valid n es)
    (hc : SplitConnectedDominatingSetFeasible (build n k es)) : Covers k es := by
  obtain ⟨s, hs, dom, _⟩ := hc
  change Finset (V n es) at s
  change s.card ≤ k + 1 at hs
  have reaches (b : ℕ) (hb : n < b) (hl : b < n + 2 + es.length) :
      ∃ u ∈ s, u.val = b ∨ (u.val, b) ∈ (build n k es).2.1 := by
    let v : V n es := ⟨b, hl⟩
    rcases dom v with h | ⟨u, hu, h⟩
    · exact ⟨v, h, Or.inl rfl⟩
    · rcases ((adjacent (k := k) (n := n) (es := es) u v).mp h).2 with he | he
      · exact ⟨u, hu, Or.inr he⟩
      · exact (hb.not_ge (bounds hv he).1).elim
  obtain ⟨d, hd, hd'⟩ := reaches (n + 1) (by omega) (by omega)
  have hdv : d.val = n ∨ d.val = n + 1 := by
    simp only [build, List.mem_append, mem_pairs, List.mem_cons, Prod.mk.injEq, mem_links] at hd'
    rcases hd' with h | h | h | ⟨i, _, he, _⟩ <;> omega
  let proj (u : V n es) :=
    if u.val < n then u.val else (es[u.val - (n + 2)]?.getD (0, 0)).1
  refine ⟨(s.erase d).image proj, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hd]
    omega
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hb := hv _ (List.getElem_mem hi)
  obtain ⟨u, hu, hu'⟩ := reaches (n + 2 + i) (by omega) (by omega)
  have hx : u.val = n + 2 + i ∨ u.val = es[i].1 ∨ u.val = es[i].2 := by
    simp only [build, List.mem_append, mem_pairs, List.mem_cons, Prod.mk.injEq, mem_links] at hu'
    rcases hu' with h | h | h | ⟨j, hj, he, hm⟩
    · exact Or.inl h
    · omega
    · omega
    · obtain rfl : i = j := by omega
      exact Or.inr hm
  have hne : u ≠ d := fun h => by have := congrArg Fin.val h; omega
  have hm := Finset.mem_image_of_mem proj (Finset.mem_erase.mpr ⟨hne, hu⟩)
  rcases hx with h | h | h
  · left
    simpa [proj, h, show ¬n + 2 + i < n by omega, List.getElem?_eq_getElem hi] using hm
  · left
    simpa [proj, h, hb.1.trans hb.2] using hm
  · right
    simpa [proj, h, hb.2] using hm

private theorem marked {w : Word} (hw : w.length = (pairs n).length) (a b : ℕ) :
    (a, b) ∈ edgesOfBits n w ↔ a < b ∧ b < n ∧ adjBits n w a b = true := by
  have hkeys : ((pairs n).zip w).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have hlook (z : Bool) (hz : ((a, b), z) ∈ (pairs n).zip w) (hab : a < b) :
      adjBits n w a b = z := by
    rw [adjBits, min_eq_left hab.le, max_eq_right hab.le,
      KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) hz]
    rfl
  have hm : (∃ z, ((a, b), z) ∈ (pairs n).zip w) ↔ a < b ∧ b < n := by
    rw [← mem_pairs]
    conv_rhs => rw [← hkeys, List.mem_map]
    simp
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, z⟩, hz, he⟩
    cases z with
    | false => contradiction
    | true =>
      obtain rfl : p = (a, b) := Option.some.inj he
      obtain ⟨ha, hb⟩ := hm.mp ⟨true, hz⟩
      exact ⟨ha, hb, hlook true hz ha⟩
  · rintro ⟨ha, hb, he⟩
    obtain ⟨z, hz⟩ := hm.mpr ⟨ha, hb⟩
    obtain rfl : z = true := (hlook z hz ha).symm.trans he
    exact ⟨_, hz, rfl⟩

private theorem cover_iff {w : Word} (hw : w.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n w) = true ↔ Covers k (edgesOfBits n w) := by
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hw, KGVerify.cover_iff]
  constructor
  · rintro ⟨s, hs, hit⟩
    refine ⟨s.image Fin.val, Finset.card_image_le.trans hs.le, ?_⟩
    rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hadj⟩ := (marked hw a b).mp he
    have h := hit ⟨a, ha.trans hb⟩ ⟨b, hb⟩ ha
    simp [KGVerify.Mode.ok, hadj] at h
    exact h.imp (Finset.mem_image_of_mem Fin.val) (Finset.mem_image_of_mem Fin.val)
  · rintro ⟨t, ht, hit⟩
    let s := Finset.univ.filter (fun v : Fin n => v.val ∈ t)
    have hsub : s.image Fin.val ⊆ t := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hv).2
    have hc := (Finset.card_le_card hsub).trans ht
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
    obtain ⟨r, hsr, _, hr⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ s) hc (by simpa using hk)
    refine ⟨r, hr, ?_⟩
    intro i j hij
    cases he : adjBits n w i j with
    | false => simp [KGVerify.Mode.ok]
    | true =>
      have h := hit _ ((marked hw i j).mpr ⟨hij, j.isLt, he⟩)
      have hj : i ∈ r ∨ j ∈ r := h.imp (fun hi => hsr (by simp [s, hi]))
        (fun hj => hsr (by simp [s, hj]))
      simpa [KGVerify.Mode.ok] using hj

private theorem correct (k n : ℕ) (w : Word) (hw : w.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n w) = splitConnectedDominatingSetDec
      (transform (encodeKG k n w)) := by
  classical
  rw [transform_eq k n w hw]
  split
  next hk =>
    have hv : Valid n (edgesOfBits n w) := by
      rintro ⟨a, b⟩ he
      obtain ⟨ha, hb, _⟩ := (marked hw a b).mp he
      exact ⟨ha, hb⟩
    rw [Bool.eq_iff_iff, cover_iff hw hk]
    simp only [splitConnectedDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq,
      wellFormed hv, true_and]
    exact ⟨feasible hv, recover hv⟩
  next hk =>
    have h : vertexCoverDec (encodeKG k n w) = false := by
      rw [Bool.eq_false_iff, vertexCoverDec, ne_eq, kgDec_encodeKG_eq_true]
      rintro ⟨_, s, hs, _⟩
      have : s.card ≤ n := by simpa using Finset.card_le_univ s
      omega
    rw [h]
    rfl

private theorem finalStep (x : Word) :
    vertexCoverDec (isToVc (flipKG (reduceClique x))) =
      splitConnectedDominatingSetDec (transform (isToVc (flipKG (reduceClique x)))) := by
  have hno := correct 1 0 [] rfl
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [reduceClique, h]
    exact hno
  | some φ =>
    simp only [reduceClique, h, toClique, flipKG, decodeKG_encodeKG, isToVc]
    split
    · apply correct
      simp [cliqueBits]
    · exact hno

end Helpers

/-- **SAT reduces to CONNECTED DOMINATING SET ON SPLIT GRAPHS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: White, Farber and Pulleyblank (1985); Mohanapriya, Renjith
and Sadagopan (2024). -/
public theorem satDec_polyManyOneRed_splitConnectedDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec splitConnectedDominatingSetDec
    := by
  open Cslib.Complexity.Karp in
  refine ⟨transform ∘ isToVc ∘ flipKG ∘ reduceClique,
    ((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc).comp
      polyTransform, ?_⟩
  intro x
  exact (Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique x).trans
    ((Cslib.Complexity.Karp.cliqueDec_eq_indSetDec_flipKG _).trans
      ((Cslib.Complexity.Karp.indSetDec_eq_vertexCoverDec_isToVc _).trans (finalStep x)))

end MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

/-!
# Recognising comparability graphs of posets of dimension at most `d` belongs to NP

For fixed `d ≥ 3`, the certificate consists of a GRAPH COLORING certificate for `n` colours
and a list of rows giving a vertex and its `d` ranks. Every edge endpoint needs a row;
isolated vertices need none. Distinct vertices must have distinct ranks in each coordinate
and must be adjacent exactly when all coordinates order them the same way.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree
  (gcInst gcCheck_eq pairEqRaw pairEqRaw_eq inListRaw length_encode_list_le)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × List ℕ
private abbrev Certificate := Edges × List Row

private def Listed (d : ℕ) (rs : List Row) (v : ℕ) : Prop :=
  ∃ f : Fin d → ℕ, (v, List.ofFn f) ∈ rs

private def Compatible (es : Edges) (a b : Row) : Prop :=
  a.1 = b.1 ∨ List.Forall₂ (· ≠ ·) a.2 b.2 ∧
    (((a.1, b.1) ∈ es ∨ (b.1, a.1) ∈ es) ↔
      List.Forall₂ (· < ·) a.2 b.2 ∨ List.Forall₂ (· < ·) b.2 a.2)

private def Accept (d n : ℕ) (es cs : Edges) (rs : List Row) : Prop :=
  GraphColoring.Verification.ok n n es cs = true ∧
    (∀ e ∈ es, Listed d rs e.1 ∧ Listed d rs e.2) ∧
    ∀ a ∈ rs, ∀ b ∈ rs, Compatible es a b

private theorem compatible_iff {n d : ℕ} {es : Edges} {u v : Fin n} (hne : u ≠ v)
    (f g : Fin d → ℕ) :
    Compatible es (u.val, List.ofFn f) (v.val, List.ofFn g) ↔
      (∀ j, f j ≠ g j) ∧ ((Graph (n, es)).Adj u v ↔ (∀ j, f j < g j) ∨ ∀ j, g j < f j) := by
  have aux (R : ℕ → ℕ → Prop) (a b : Fin d → ℕ) :
      List.Forall₂ R (List.ofFn a) (List.ofFn b) ↔ ∀ j, R (a j) (b j) := by
    simp [List.forall₂_iff_get, Fin.forall_iff]
  simp only [Compatible, Fin.val_inj, hne, false_or, aux, Graph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, and_iff_right hne]

/-! ### Extending sparse rankings -/

private theorem perm_of_scores {n : ℕ} (s : Fin n → ℕ) (hs : Function.Injective s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u v, σ u < σ v ↔ s u < s v := by
  let e := Equiv.ofInjective s hs
  let _ := Fintype.ofEquiv (Fin n) e
  let t := Fintype.orderIsoFinOfCardEq (Set.range s)
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin n))
  exact ⟨e.trans t.symm.toEquiv, fun u v => t.symm.lt_iff_lt⟩

-- The unlisted vertices come before all listed ones in coordinate zero and after them
-- in the other coordinates, in reverse order.
private theorem extend {n d : ℕ} (hd : 3 ≤ d) (A : Fin n → Prop) (f : Fin n → Fin d → ℕ)
    (hi : ∀ u v, A u → A v → u ≠ v → ∀ j, f u j ≠ f v j) :
    ∃ σ : Fin d → Equiv.Perm (Fin n), ∀ u v,
      (∀ j, σ j u < σ j v) ↔ A u ∧ A v ∧ ∀ j, f u j < f v j := by
  classical
  let top (j : Fin d) := Finset.univ.sup fun v => f v j
  have bound (v : Fin n) (j : Fin d) : f v j ≤ top j :=
    Finset.le_sup (f := fun u => f u j) (Finset.mem_univ v)
  let s (j : Fin d) (v : Fin n) :=
    if A v then n + f v j else if j.val = 0 then v.val else n + top j + (n - v.val)
  have inj (j : Fin d) : Function.Injective (s j) := by
    intro u v huv
    by_contra hne
    have hu := bound u j
    have hv := bound v j
    by_cases au : A u <;> by_cases av : A v <;> simp only [s, au, av, ↓reduceIte] at huv
    · exact hi u v au av hne j (Nat.add_left_cancel huv)
    all_goals split at huv <;> omega
  choose σ hσ using fun j => perm_of_scores (s j) (inj j)
  refine ⟨σ, fun u v => ?_⟩
  simp only [hσ]
  constructor
  · intro h
    have h₀ := h ⟨0, by omega⟩
    have h₁ := h ⟨1, by omega⟩
    have hu := bound u ⟨1, by omega⟩
    have hv := bound v ⟨1, by omega⟩
    by_cases au : A u <;> by_cases av : A v <;> simp [s, au, av] at h₀ h₁ ⊢
    · simpa [s, au, av] using h
    all_goals omega
  · rintro ⟨au, av, h⟩
    simpa [s, au, av] using h

private theorem sound {d n : ℕ} (hd : 3 ≤ d) {es cs : Edges} {rs : List Row}
    (h : Accept d n es cs rs) :
    WellFormed (n, es) ∧ ComparabilityGraphDimensionRecognitionFeasible d (n, es) := by
  classical
  obtain ⟨hc, he, hp⟩ := h
  let A (v : Fin n) := Listed d rs v.val
  let f (v : Fin n) := if hv : A v then hv.choose else fun _ => 0
  have row (v : Fin n) (hv : A v) : (v.val, List.ofFn (f v)) ∈ rs := by
    simpa only [f, hv, ↓reduceDIte] using hv.choose_spec
  have good (u v : Fin n) (hu : A u) (hv : A v) (hne : u ≠ v) :=
    (compatible_iff hne (f u) (f v)).mp (hp _ (row u hu) _ (row v hv))
  obtain ⟨σ, hσ⟩ := extend hd A f fun u v hu hv hne => (good u v hu hv hne).1
  let r (u v : Fin n) := ∀ j, σ j u < σ j v
  have strict : IsStrictOrder (Fin n) r :=
    { irrefl := fun u h => lt_irrefl _ (h ⟨0, by omega⟩)
      trans := fun _ _ _ huv hvw j => lt_trans (huv j) (hvw j) }
  refine ⟨(GraphColoring.Verification.sound hc).1, r, strict, ?_, d, le_rfl, σ, fun _ _ => Iff.rfl⟩
  intro u v
  by_cases hne : u = v
  · subst v
    simp [strict.irrefl]
  simp only [r, hσ]
  constructor
  · intro ha
    have ends : A u ∧ A v := ha.2.elim (he _) (fun h => (he _ h).symm)
    obtain ⟨hu, hv⟩ := ends
    exact ((good u v hu hv hne).2.mp ha).imp (fun h => ⟨hu, hv, h⟩) (fun h => ⟨hv, hu, h⟩)
  · rintro (⟨hu, hv, h⟩ | ⟨hv, hu, h⟩)
    · exact (good u v hu hv hne).2.mpr (.inl h)
    · exact (good u v hu hv hne).2.mpr (.inr h)

/-! ### Constructing a short certificate -/

private theorem pad {n d : ℕ} (H : SimpleGraph (Fin n))
    (h : IsComparabilityGraphOfDimensionAtMost H d) :
    ∃ σ : Fin d → Equiv.Perm (Fin n), ∀ u v,
      H.Adj u v ↔ (∀ j, σ j u < σ j v) ∨ ∀ j, σ j v < σ j u := by
  obtain ⟨r, hs, ha, k, hk, τ, ht⟩ := h
  by_cases hp : 0 < k
  · let p (j : Fin d) : Fin k := if h : j.val < k then ⟨j.val, h⟩ else ⟨0, hp⟩
    have e (u v : Fin n) : r u v ↔ ∀ j, τ (p j) u < τ (p j) v := by
      rw [ht]
      exact ⟨fun h j => h (p j), fun h j => by simpa [p] using h (j.castLE hk)⟩
    exact ⟨τ ∘ p, fun u v => (ha u v).trans (or_congr (e u v) (e v u))⟩
  · obtain rfl := Nat.eq_zero_of_not_pos hp
    refine ⟨fun _ => Equiv.refl _, fun u => ?_⟩
    exact (hs.irrefl u ((ht u u).mpr fun j => j.elim0)).elim

private theorem complete {n d : ℕ} {es : Edges} (hw : WellFormed (n, es))
    (hf : ComparabilityGraphDimensionRecognitionFeasible d (n, es)) :
    ∃ rs : List Row, (∀ e ∈ es, Listed d rs e.1 ∧ Listed d rs e.2) ∧
      (∀ a ∈ rs, ∀ b ∈ rs, Compatible es a b) ∧ rs.length = 2 * es.length ∧
      ∀ a ∈ rs, (bitEncode a).length ≤ 2 * n.size + 1 + d * (2 * n.size + 1) := by
  obtain ⟨σ, hσ⟩ := pad (Graph (n, es)) hf
  let f (u : Fin n) (j : Fin d) := (σ j u).val
  let row (u : Fin n) : Row := (u.val, List.ofFn (f u))
  let left (e : {e // e ∈ es}) : Fin n := ⟨e.val.1, (hw.2 _ e.property).1⟩
  let right (e : {e // e ∈ es}) : Fin n := ⟨e.val.2, (hw.2 _ e.property).2.1⟩
  let vs := es.attach.map left ++ es.attach.map right
  refine ⟨vs.map row, ?_, ?_, by simp [vs, two_mul], ?_⟩
  · intro e he
    let t : {e // e ∈ es} := ⟨e, he⟩
    have ht : t ∈ es.attach := List.mem_attach _ _
    exact ⟨⟨f (left t), List.mem_map.mpr ⟨left t, List.mem_append_left _
      (List.mem_map_of_mem ht), rfl⟩⟩, ⟨f (right t), List.mem_map.mpr ⟨right t,
        List.mem_append_right _ (List.mem_map_of_mem ht), rfl⟩⟩⟩
  · simp only [List.forall_mem_map]
    intro u _ v _
    by_cases h : u = v
    · exact Or.inl (congrArg Fin.val h)
    exact (compatible_iff h (f u) (f v)).mpr
      ⟨fun j eq => h ((σ j).injective (Fin.ext eq)), hσ u v⟩
  · simp only [List.forall_mem_map]
    intro u _
    have ranks := list_nat_encode_length_le (List.ofFn (f u)) n.size
      (List.forall_mem_ofFn_iff.mpr fun j => Nat.size_le_size (σ j u).isLt.le)
    change (delimit (bitEncode u.val) ++ bitEncode (List.ofFn (f u))).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    rw [List.length_ofFn] at ranks
    have := Nat.size_le_size u.isLt.le
    omega

/-! ### Verifying the ranks on raw bit strings -/

private def hasRow (d : ℕ) (v a : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame a)) && frameCountEq (bitEncode d) (afterFrame a)

private def covered (d : ℕ) (rs e : List Bool) : Bool :=
  anyF (hasRow d) (firstFrame e) rs && anyF (hasRow d) (afterFrame e) rs

private def compareAll (p : ℕ → ℕ → Bool) (a b : List Bool) : Bool :=
  all2 (fun _ x y => p (decodeNat x) (decodeNat y)) [] (afterFrame a) (afterFrame b)

-- The context holds the edges followed by the first row.
private def comparePair (c b : List Bool) : Bool :=
  let es := firstFrame c
  let a := afterFrame c
  let u := firstFrame a
  let v := firstFrame b
  decide (decodeNat u = decodeNat v) ||
    (compareAll (fun x y => !decide (x = y)) a b &&
      ((inListRaw es (delimit u ++ v) || inListRaw es (delimit v ++ u)) ==
        (compareAll (fun x y => decide (x < y)) a b || compareAll (fun x y => decide (x < y)) b a)))

private def compareRow (c a : List Bool) : Bool :=
  allF comparePair (delimit (firstFrame c) ++ a) (afterFrame c)

private def verify (d : ℕ) (q : List Bool × List Bool) : Bool :=
  let n := firstFrame q.1
  let es := afterFrame q.1
  let rs := afterFrame q.2
  (bitDecode (α := ComparabilityGraphDimensionRecognitionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    (GraphColoring.Verification.gcCheck (gcInst n es) (firstFrame q.2) &&
      (allF (covered d) rs es && allF compareRow (delimit es ++ rs) rs))

private theorem hasRow_iff (d : ℕ) {R v : List Bool} {rs : List Row} {u : ℕ}
    (hr : bitDecode R = some rs) (hv : bitDecode v = some u) :
    anyF (hasRow d) v R = true ↔ Listed d rs u := by
  have enc : decodeNat (bitEncode d) = d := Option.some.inj (bitDecode_bitEncode d)
  rw [anyF_decode hr (Q := fun a => decide (u = a.1) && decide (a.2.length = d)) (by
    intro b a hb
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    rw [hasRow, frameCountEq_decode h₂, enc, Option.some.inj hv, Option.some.inj h₁])]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Listed]
  constructor
  · rintro ⟨⟨w, l⟩, h, rfl, hl⟩
    change l.length = d at hl
    subst d
    exact ⟨l.get, by simpa only [List.ofFn_get] using h⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, hf, rfl, List.length_ofFn⟩

private theorem compareAll_iff (p : ℕ → ℕ → Bool) {a b : List Bool} {r t : Row}
    (ha : bitDecode a = some r) (hb : bitDecode b = some t) :
    compareAll p a b = true ↔ List.Forall₂ (fun x y => p x y = true) r.2 t.2 := by
  rw [compareAll, all2_decode (Q := p) (decode_pair_fields ha).2 (decode_pair_fields hb).2 (by
    intro x y i j hi hj
    rw [Option.some.inj hi, Option.some.inj hj])]
  simp [List.forall₂_iff_zip, Prod.forall]

private theorem edge_iff {E u v : List Bool} {es : Edges} {i j : ℕ} (he : bitDecode E = some es)
    (hu : bitDecode u = some i) (hv : bitDecode v = some j) :
    inListRaw E (delimit u ++ v) = true ↔ (i, j) ∈ es := by
  have hp : bitDecode (delimit u ++ v) = some (i, j) := by
    rw [GraphColoring.Verification.Top.decode_delimit_append, hu, hv]
    rfl
  rw [inListRaw, anyF_decode he (Q := fun e => decide ((i, j) = e))
    (fun _ _ h => pairEqRaw_eq hp h)]
  simp

private theorem comparePair_iff {E a b : List Bool} {es : Edges} {r t : Row}
    (he : bitDecode E = some es) (ha : bitDecode a = some r) (hb : bitDecode b = some t) :
    comparePair (delimit E ++ a) b = true ↔ Compatible es r t := by
  have hu := (decode_pair_fields ha).1
  have hv := (decode_pair_fields hb).1
  simp only [comparePair, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, Option.some.inj hu, Option.some.inj hv, decide_eq_true_eq,
    compareAll_iff _ ha hb, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, edge_iff he hu hv, edge_iff he hv hu,
    compareAll_iff _ ha hb, compareAll_iff _ hb ha]
  simp only [decide_eq_true_eq, Compatible, ne_eq]

private theorem verify_iff (d : ℕ) {x w : List Bool} {n : ℕ} {es cs : Edges} {rs : List Row}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some (cs, rs)) :
    verify d (x, w) = true ↔ Accept d n es cs rs := by
  classical
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨hc, hr⟩ := decode_pair_fields hw
  have cov : allF (covered d) (afterFrame w) (afterFrame x) =
      es.all fun e => decide (Listed d rs e.1 ∧ Listed d rs e.2) := by
    apply allF_decode he
    intro b e hb
    rw [Bool.eq_iff_iff, covered, Bool.and_eq_true, decide_eq_true_eq,
      hasRow_iff d hr (decode_pair_fields hb).1, hasRow_iff d hr (decode_pair_fields hb).2]
  have pairs : allF compareRow (delimit (afterFrame x) ++ afterFrame w) (afterFrame w) =
      rs.all fun r => rs.all fun t => decide (Compatible es r t) := by
    apply allF_decode hr
    intro a r ha
    rw [compareRow, firstFrame_delimit, afterFrame_delimit]
    apply allF_decode hr
    intro b t hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq, comparePair_iff he ha hb]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, gcCheck_eq hn he hc,
    cov, pairs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Accept]

/-! ### Polynomial running time -/

private theorem polyComparePair :
    IsPolyTime fun s => comparePair (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := F.comp A
  have u := a.comp F
  have v := A.comp F
  have x := a.comp A
  have y := A.comp A
  have eq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (F.comp F) v) (polyNatEq a y)
  have adj := combine Bool.or (polyAnyF eq (polyPack u v) (F.comp F))
    (polyAnyF eq (polyPack v u) (F.comp F))
  have lt : IsPolyTime fun s => compareAll (fun i j => decide (i < j))
      (afterFrame (firstFrame s)) (afterFrame s) :=
    polyAll2 (P := fun _ i j => decide (decodeNat i < decodeNat j))
      (polyNatLt v y) (polyConst []) x y
  have gt := polyAll2 (P := fun _ i j => decide (decodeNat i < decodeNat j))
    (polyNatLt v y) (polyConst []) y x
  have ne := polyAll2 (P := fun _ i j => !decide (decodeNat i = decodeNat j))
    (polyNotB (polyNatEq v y)) (polyConst []) x y
  exact combine Bool.or (polyNatEq u v)
    (combine Bool.and ne (combine (· == ·) adj (combine Bool.or lt gt)))

private theorem polyVerify (d : ℕ) : IsPolyTime (verify d) := by
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have F := polyFirstFrame
  have A := polyAfterFrame
  have x := F.comp bits
  have w := A.comp bits
  have n := x.comp F
  have es := x.comp A
  have rs := w.comp A
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst := polyDecodable_prod polyDecodable_nat edges
  have cert := polyDecodable_prod edges (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)))
  have gc := (StreamScan.polyPair (StreamScan.polyAppend
    (StreamScan.polyAppend (n.comp StreamScan.polyDelimit) (es.comp StreamScan.polyDelimit)) n)
    (w.comp F)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have listed : IsPolyTime fun s => hasRow d (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq F (A.comp F))
      (polyFrameCountEq (polyConst (bitEncode d)) (A.comp A))
  have cov : IsPolyTime fun s => covered d (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF listed (A.comp F) F) (polyAnyF listed (A.comp A) F)
  have row : IsPolyTime fun s => compareRow (firstFrame s) (afterFrame s) :=
    polyAllF polyComparePair (polyPack (F.comp F) A) (F.comp A)
  have check := combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    (combine Bool.and gc (combine Bool.and (polyAllF cov rs es) (polyAllF row (polyPack es rs) rs)))
  refine polyFromRaw check fun ⟨a, b⟩ => ?_
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify, gcInst]

/-! ### Certificate size and membership -/

private noncomputable def budget (d : ℕ) : Polynomial ℕ :=
  let m := Polynomial.X
  let b := 2 * (m + 1) + 1
  2 * (m * (6 * (2 * m) + 3)) + 1 + 2 * m * (2 * (b + Polynomial.C d * b) + 1)

private theorem witness {d n : ℕ} {es : Edges} {x : List Bool} (hx : bitDecode x = some (n, es))
    (hw : WellFormed (n, es)) (hf : ComparabilityGraphDimensionRecognitionFeasible d (n, es)) :
    ∃ w : List Bool, w.length ≤ (budget d).eval x.length ∧ verify d (x, w) = true := by
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n es).colorable_of_fintype
  obtain ⟨cs, hc, hl, hb⟩ := GraphColoring.Verification.complete (K := n) hw hcol
  obtain ⟨rs, he, hp, hr, hs⟩ := complete hw hf
  refine ⟨bitEncode (cs, rs), ?_, (verify_iff d hx (bitDecode_bitEncode _)).mpr ⟨hc, he, hp⟩⟩
  have hlen := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have h := MaximumWeightConnectedSubgraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    omega
  have hcsize := GraphColoring.Verification.witness_length_le cs _ hb
  have hrsize := length_encode_list_le rs hs
  rw [hl] at hcsize
  rw [hr] at hrsize
  change (delimit (bitEncode cs) ++ bitEncode rs).length ≤ _
  rw [List.length_append, length_delimit]
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  apply (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcsize) 1) hrsize).trans
  gcongr

/-- **RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d belongs to NP for every
fixed d ≥ 3.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem comparabilityGraphDimensionRecognition_mem_NP (d : ℕ) (_hd : 3 ≤ d) :
    comparabilityGraphDimensionRecognitionDec d ∈ Cslib.Complexity.NP := by
  refine ⟨budget d, verify d, polyVerify d, fun x => ?_⟩
  cases hx : bitDecode (α := ComparabilityGraphDimensionRecognitionInstance) x with
  | none => simp [comparabilityGraphDimensionRecognitionDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [comparabilityGraphDimensionRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · exact fun h => witness hx h.1 h.2
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨cs, rs⟩ := c
        exact sound _hd ((verify_iff d hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition

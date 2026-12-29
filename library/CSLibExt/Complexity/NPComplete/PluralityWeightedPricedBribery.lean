/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PluralityWeightedPricedBriberyDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted plurality bribery with prices

`pluralityWeightedPricedBribery_npComplete` uses one indicator per voter and a reduction
from binary PARTITION with two candidates.

Source for the statement: Faliszewski, Hemaspaandra and Hemaspaandra, *How hard is bribery
in elections?*, JAIR 35 (2009), Theorem 3.2 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PluralityWeightedPricedBribery

section Helpers

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Election := PluralityWeightedPricedBriberyInstance
private abbrev Ballot := List ℕ × ℕ × ℕ

private theorem identityPoly : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime _⟩

-- The first field of the PARTITION membership reduction is the sum.
private def addFrames (s : Bits) := firstFrame (Partition.reduceToSubsetSum s)

private theorem polyAddFrames : IsPolyTime addFrames :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem addFrames_eq {s : Bits} {l : List ℕ} (h : bitDecode s = some l) :
    addFrames s = bitEncode l.sum := by
  simp [addFrames, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]

private theorem binaryLength : IsPolyTime (fun s : Bits => bitEncode s.length) := by
  let emit := fun (_ : Unit) (_ : Bool) => ((), delimit (bitEncode (1 : ℕ)))
  have e (s : Bits) : scan emit (fun _ => []) () s =
      bitEncode (List.replicate s.length (1 : ℕ)) := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      rw [List.length_cons, List.replicate_succ, scan, show (emit () b).1 = () from rfl, ih]
      change _ ++ _ = delimit (bitEncode (1 : ℕ)) ++ bitEncode (List.replicate s.length (1 : ℕ))
      rfl
  convert (polyScan emit (fun _ => []) ()).comp polyAddFrames using 2 with s
  rw [Function.comp_apply, e, addFrames_eq (bitDecode_bitEncode _)]
  simp

section Programs

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- The outputs of intermediate programs may use any valid representation.
private def Computes (f : A → B) :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x →
    bitDecode (r s) = some (f x)

private def Checks (p : A → Prop) :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s x, bitDecode s = some x →
    (r s = true ↔ p x)

private theorem input : Computes (fun x : A => x) :=
  ⟨id, identityPoly, fun _ _ h => h⟩

private theorem fixed (v : B) : Computes (fun _ : A => v) :=
  ⟨_, polyConst (bitEncode v), fun _ _ _ => bitDecode_bitEncode v⟩

private theorem pack_ok {s t : Bits} {x : A} {y : B} (hx : bitDecode s = some x)
    (hy : bitDecode t = some y) : bitDecode (delimit s ++ t) = some (x, y) := by
  conv_lhs => whnf
  simp [hx, hy]

private theorem Computes.pair {f : A → B} {g : A → C} (u : Computes f) (v : Computes g) :
    Computes (fun x => (f x, g x)) := by
  obtain ⟨_, a, h⟩ := u
  obtain ⟨_, b, k⟩ := v
  exact ⟨_, polyPack a b, fun s x e => pack_ok (h s x e) (k s x e)⟩

private theorem Computes.left {f : A → B × C} (u : Computes f) :
    Computes (fun x => (f x).1) := by
  obtain ⟨_, a, h⟩ := u
  exact ⟨_, a.comp polyFirstFrame, fun s x e => (decode_pair_fields (h s x e)).1⟩

private theorem Computes.right {f : A → B × C} (u : Computes f) :
    Computes (fun x => (f x).2) := by
  obtain ⟨_, a, h⟩ := u
  exact ⟨_, a.comp polyAfterFrame, fun s x e => (decode_pair_fields (h s x e)).2⟩

private theorem Computes.lift {f : A → B} (u : Computes f) :
    Computes (fun x : A × C => f x.1) := by
  obtain ⟨_, a, h⟩ := u
  exact ⟨_, polyFirstFrame.comp a, fun _ _ e => h _ _ (decode_pair_fields e).1⟩

private theorem Computes.count {l : A → List B} (u : Computes l) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x →
      (r s).length = (l x).length := by
  obtain ⟨r, a, h⟩ := u
  refine ⟨_, a.comp (show IsPolyTime frameMarks from polyScan ..), fun s x e => ?_⟩
  specialize h s x e
  change (undelimitBlocks (r s)).bind (List.mapM bitDecode) = _ at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Function.comp_apply, blocks_decode_sound hb, frameMarks_frames, List.length_replicate,
    length_eq_of_mapM_eq_some bitDecode hm]

private theorem Computes.len {l : A → List B} (u : Computes l) :
    Computes (fun x => (l x).length) := by
  obtain ⟨_, a, h⟩ := u.count
  refine ⟨_, a.comp binaryLength, fun s x e => ?_⟩
  rw [Function.comp_apply, h s x e, bitDecode_bitEncode]

private theorem Computes.atD {l : A → List B} {j : A → ℕ} (u : Computes l) (v : Computes j)
    (d : B) : Computes (fun x => (l x).getD (j x) d) := by
  obtain ⟨r, a, h⟩ := u
  obtain ⟨i, b, k⟩ := v
  refine ⟨_, polyIte (polyFrameLt b a) (polyFrameAt b a) (polyConst (bitEncode d)), ?_⟩
  intro s x e
  have eq : decodeNat (i s) = j x := Option.some.inj (k s x e)
  dsimp only
  rw [frameLt_decode (h s x e), ← eq]
  by_cases hi : decodeNat (i s) < (l x).length
  · rw [ite_eq_left (decide_eq_true hi), List.getD_eq_getElem _ _ hi]
    exact frameAt_decode (h s x e) hi
  · simp [hi]

private theorem decode_table (is : List ℕ) (f : ℕ → Bits) (g : ℕ → B)
    (h : ∀ i, bitDecode (f i) = some (g i)) :
    bitDecode (is.flatMap fun i => delimit (f i)) = some (is.map g) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [decode_list_delimit, h, ih]

private theorem Computes.table {l : A → List B} {f : A × ℕ → C} (u : Computes l)
    (v : Computes f) : Computes (fun x => (List.range (l x).length).map fun i => f (x, i)) := by
  obtain ⟨_, a, h⟩ := u.count
  obtain ⟨r, b, k⟩ := v
  refine ⟨_, polyTabulate a identityPoly
    (f := fun i s => delimit (r (delimit s ++ bitEncode i.length)))
    (((polyPack polyAfterFrame (polyFirstFrame.comp binaryLength)).comp b).comp polyDelimit), ?_⟩
  intro s x e
  simp only [h s x e, List.length_replicate, id_eq]
  exact decode_table _ (fun i => r (delimit s ++ bitEncode i)) _ fun i =>
    k _ _ (pack_ok e (bitDecode_bitEncode i))

private theorem Computes.sum {l : A → List ℕ} (u : Computes l) :
    Computes (fun x => (l x).sum) := by
  obtain ⟨_, a, h⟩ := u
  refine ⟨_, a.comp polyAddFrames, fun s x e => ?_⟩
  rw [Function.comp_apply, addFrames_eq (h s x e), bitDecode_bitEncode]

omit [BitstringEncoding B] in
private theorem range_eq (n : ℕ) (f : ℕ → B) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

private theorem Computes.total {l : A → List B} {f : A × ℕ → ℕ} (u : Computes l)
    (v : Computes f) : Computes (fun x => ∑ i : Fin (l x).length, f (x, i.val)) := by
  simpa only [range_eq, List.sum_ofFn] using (u.table v).sum

private theorem Checks.both {p q : A → Prop} (u : Checks p) (v : Checks q) :
    Checks (fun x => p x ∧ q x) := by
  obtain ⟨_, a, h⟩ := u
  obtain ⟨_, b, k⟩ := v
  refine ⟨_, IsPolyTime.combine Bool.and a b, fun s x e => ?_⟩
  rw [Bool.and_eq_true_iff, h s x e, k s x e]

private theorem Checks.neg {p : A → Prop} (u : Checks p) : Checks (fun x => ¬p x) := by
  obtain ⟨_, a, h⟩ := u
  refine ⟨_, polyNotB a, fun s x e => ?_⟩
  simp [← h s x e]

private theorem Checks.choose {p : A → Prop} [∀ x, Decidable (p x)] {f g : A → B}
    (u : Checks p) (v : Computes f) (w : Computes g) :
    Computes (fun x => if p x then f x else g x) := by
  obtain ⟨_, a, h⟩ := u
  obtain ⟨_, b, k⟩ := v
  obtain ⟨_, c, j⟩ := w
  refine ⟨_, polyIte a b c, fun s x e => ?_⟩
  simp only [h s x e]
  split
  · exact k s x e
  · exact j s x e

private theorem Computes.lt {f g : A → ℕ} (u : Computes f) (v : Computes g) :
    Checks (fun x => f x < g x) := by
  obtain ⟨r, a, h⟩ := u
  obtain ⟨t, b, k⟩ := v
  refine ⟨_, polyNatLt a b, fun s x e => ?_⟩
  have hf : decodeNat (r s) = f x := Option.some.inj (h s x e)
  have hg : decodeNat (t s) = g x := Option.some.inj (k s x e)
  simp only [decide_eq_true_iff, hf, hg]

private theorem Computes.le {f g : A → ℕ} (u : Computes f) (v : Computes g) :
    Checks (fun x => f x ≤ g x) := by simpa using (v.lt u).neg

private theorem Computes.eq {f g : A → ℕ} (u : Computes f) (v : Computes g) :
    Checks (fun x => f x = g x) := by
  simpa only [le_antisymm_iff] using (u.le v).both (v.le u)

private theorem Computes.every {l : A → List B} {p : A × B → Prop} (u : Computes l)
    (v : Checks p) : Checks (fun x => ∀ y ∈ l x, p (x, y)) := by
  classical
  obtain ⟨_, a, h⟩ := u
  obtain ⟨r, b, k⟩ := v
  let test := fun s t => r (delimit s ++ t)
  have ht : IsPolyTime (fun z => test (firstFrame z) (afterFrame z)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp b
  refine ⟨_, polyAllF (P := test) ht identityPoly a, fun s x e => ?_⟩
  have eq (t y) (hy : bitDecode t = some y) : test s t = decide (p (x, y)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact k _ _ (pack_ok e hy)
  rw [id_eq, allF_decode (h s x e) eq]
  simp

private theorem Computes.contains {l : A → List ℕ} {f : A → ℕ} (u : Computes l)
    (v : Computes f) : Checks (fun x => f x ∈ l x) := by
  have j := (input (A := A × ℕ)).right
  simpa using (u.every (j.eq v.lift).neg).neg

private theorem Computes.perm {l : A → List ℕ} {m : A → ℕ} (u : Computes l)
    (v : Computes m) : Checks (fun x => (l x).Perm (List.range (m x))) := by
  have j := (input (A := A × ℕ)).right
  have indices : Computes (fun x => List.range (l x).length) := by simpa using u.table j
  have test := (u.len.eq v).both (indices.every (u.lift.contains j))
  convert test using 1
  funext x
  apply propext
  constructor
  · intro hp
    have he := hp.length_eq
    rw [List.length_range] at he
    exact ⟨he, fun i hi => hp.mem_iff.mpr (by rwa [← he])⟩
  · rintro ⟨he, hs⟩
    rw [← he]
    have sub : List.range (l x).length ⊆ l x := fun _ hi => hs _ hi
    exact ((List.subperm_of_subset List.nodup_range sub).perm_of_length_le (by simp)).symm

end Programs

/-! ### Switching the entire bribe set to the preferred candidate -/

private def tally (x : Election) (S : Finset (Voter x)) (a : ℕ) :=
  ∑ i : Voter x, if (if i ∈ S then x.2.1 else (x.2.2.1.get i).1.getD 0 0) = a
    then (x.2.2.1.get i).2.1 else 0

private def wins (x : Election) (S : Finset (Voter x)) :=
  (∑ i ∈ S, (x.2.2.1.get i).2.2) ≤ x.2.2.2 ∧
    ∀ a < x.1, tally x S a ≤ tally x S x.2.1

private theorem head_eq {x : Election} (hw : WellFormed x) (i : Voter x) :
    (x.2.2.1.get i).1.head? = some ((x.2.2.1.get i).1.getD 0 0) := by
  have h := (hw.2 _ (List.get_mem _ i)).length_eq
  have hp := hw.1
  rw [List.length_range] at h
  cases he : (x.2.2.1.get i).1 with
  | nil => rw [he, List.length_nil] at h; omega
  | cons => rfl

private theorem feasible {x : Election} (hw : WellFormed x) :
    PluralityWeightedPricedBriberyFeasible x ↔ ∃ S, wins x S := by
  constructor
  · rintro ⟨S, hc, P, _, hu, hwin⟩
    refine ⟨S, hc, fun a ha => ?_⟩
    by_cases he : a = x.2.1
    · rw [he]
    refine le_trans ?_ ((hwin a ha).trans ?_)
    · apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ S
      · simp [hi, Ne.symm he]
      · simp only [hi, ↓reduceIte, hu i hi, head_eq hw, Option.some.injEq, le_refl]
    · apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        split <;> simp
      · simp only [hi, ↓reduceIte, hu i hi, head_eq hw, Option.some.injEq, le_refl]
  · rintro ⟨S, hc, hwin⟩
    let P := fun i : Voter x => if i ∈ S then x.2.1 :: (List.range x.1).erase x.2.1
      else (x.2.2.1.get i).1
    refine ⟨S, hc, P, ?_, fun i hi => ite_eq_right hi, ?_⟩
    · intro i
      unfold P
      split
      · exact (List.perm_cons_erase (List.mem_range.mpr hw.1)).symm
      · exact hw.2 _ (List.get_mem _ i)
    · have eq (a) : weightedScore x P a = tally x S a := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [P, hi]
        · simp only [P, hi, ↓reduceIte, head_eq hw, Option.some.injEq]
      intro a ha
      rw [eq, eq]
      exact hwin a ha

private def marked (x : Election) (c : List ℕ) :=
  Finset.univ.filter (fun i : Voter x => c.getD i.val 0 = 1)

private abbrev Data := Election × List ℕ

private theorem polyTally {A : Type} [BitstringEncoding A] {x : A → Election}
    {c : A → List ℕ} {a : A → ℕ} (hx : Computes x) (hc : Computes c) (ha : Computes a) :
    Computes (fun q => tally (x q) (marked (x q) (c q)) (a q)) := by
  have j := (input (A := A × ℕ)).right
  have voters := hx.right.right.left
  have row := voters.lift.atD j ([], 0, 0)
  have paid := (hc.lift.atD j 0).eq (fixed 1)
  have top := paid.choose hx.right.left.lift (row.left.atD (fixed 0) 0)
  have ht := voters.total ((top.eq ha.lift).choose row.right.left (fixed 0))
  simp only [tally, marked, Finset.mem_filter, Finset.mem_univ, true_and]
  simpa [List.getD] using! ht

private theorem polyWins :
    Checks (fun q : Data => WellFormed q.1 ∧ wins q.1 (marked q.1 q.2)) := by
  have x := (input (A := Data)).left
  have c := (input (A := Data)).right
  have voters := x.right.right.left
  have j := (input (A := Data × ℕ)).right
  have row := voters.lift.atD j ([], 0, 0)
  have paid := (c.lift.atD j 0).eq (fixed 1)
  have cost := (voters.total (paid.choose row.right.right (fixed 0))).le x.right.right.right
  have b := (input (A := Data × Ballot)).right
  have wf : Checks (fun q : Data => WellFormed q.1) :=
    (x.right.left.lt x.left).both (voters.every (b.left.perm x.left.lift))
  have p := polyTally x c x.right.left
  have a := (input (A := (Data × Ballot) × ℕ)).right
  have all := voters.every (b.left.every ((polyTally x.lift.lift c.lift.lift a).le p.lift.lift))
  have budget : Checks (fun q : Data =>
      (∑ i ∈ marked q.1 q.2, (q.1.2.2.1.get i).2.2) ≤ q.1.2.2.2) := by
    simp only [marked, Finset.sum_filter]
    simpa [List.getD] using! cost
  convert wf.both (budget.both all) using 1
  funext q
  apply propext
  refine and_congr_right fun hw => and_congr_right fun _ => ?_
  constructor
  · intro h v hv d hd
    exact h d (List.mem_range.mp ((hw.2 v hv).mem_iff.mp hd))
  · intro h d hd
    by_cases hn : q.1.2.2.1 = []
    · have : IsEmpty (Voter q.1) := by simp [Voter, hn]
      simp [tally]
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hn
    exact h v hv d ((hw.2 v hv).mem_iff.mpr (List.mem_range.mpr hd))

private theorem membership : pluralityWeightedPricedBriberyDec ∈ NP := by
  classical
  obtain ⟨test, ht, ok⟩ := polyWins
  have nat := polyDecodable_nat
  have ballot : PolyDecodable Ballot :=
    polyDecodable_prod (polyDecodable_list nat) (polyDecodable_prod nat nat)
  have dec : PolyDecodable Election := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list ballot) nat))
  let verify := fun q : Bits × Bits =>
    (bitDecode (α := Election) q.1).isSome &&
    ((bitDecode (α := List ℕ) q.2).isSome && test (delimit q.1 ++ q.2))
  have hv : IsPolyTime verify := by
    have raw : IsPolyTime unframeBits := polyBlocks ..
    have l := (polyFirstFrame.comp raw)
    have r := (polyAfterFrame.comp raw)
    apply polyFromRaw (IsPolyTime.combine Bool.and (dec _ l)
      (IsPolyTime.combine Bool.and (polyDecodable_list nat _ r) ((polyPack l r).comp ht)))
    intro q
    rw [show bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 from rfl]
    simp [unframeBits_encode, verify]
  let n : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  refine ⟨n * (Polynomial.C 2 * n + 1), verify, hv, fun s => ?_⟩
  unfold pluralityWeightedPricedBriberyDec
  cases hx : bitDecode (α := Election) s with
  | none => simp [verify, hx]
  | some x =>
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨S, hs⟩ := (feasible hw).mp hf
      let c := List.ofFn fun i : Voter x => if i ∈ S then 1 else (0 : ℕ)
      have eq : marked x c = S := by
        ext i
        simp [marked, c, List.getD]
      refine ⟨bitEncode c, ?_, ?_⟩
      · simp only [n, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_one]
        apply bounded_nat_list_encode_length_le
        · have bound := (decoded_middle_list_length_le (decode_pair_fields hx).2).trans
            (length_afterFrame_le s)
          simp only [c, List.length_ofFn]
          exact bound.trans (Nat.le_add_right _ 2)
        · intro j hj
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
          split <;> omega
      · have he := ok _ _ (pack_ok hx (bitDecode_bitEncode c))
        simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact he.mpr ⟨hw, by simpa only [eq] using hs⟩
    · rintro ⟨w, _, h⟩
      obtain ⟨_, h'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hc, ht'⟩ := Bool.and_eq_true_iff.mp h'
      obtain ⟨c, hd⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨hw, hs⟩ := (ok _ _ (pack_ok hx hd)).mp ht'
      exact ⟨hw, (feasible hw).mpr ⟨_, hs⟩⟩

/-! ### A tie encodes an exact partition -/

private def item (w : ℕ) : Ballot := ([1, 0], w, w * 2)

private def contest (l : List ℕ) : Election := (2, 0, l.map item, l.sum)

private theorem polyContest : Computes contest := by
  have xs := input (A := List ℕ)
  have i := (input (A := List ℕ × ℕ)).right
  have w := xs.lift.atD i 0
  have twice : Computes (fun q : List ℕ × ℕ => q.1.getD q.2 0 * 2) := by
    have h := ((fixed (A := List ℕ × ℕ) [0, 0]).table w.lift).sum
    simpa [show List.range 2 = [0, 1] from rfl, Nat.mul_two] using h
  have rows : Computes (fun l : List ℕ => l.map item) := by
    have h := xs.table ((fixed [1, 0]).pair (w.pair twice))
    convert h using 1
    funext l
    apply List.ext_getElem
    · simp
    · intro j h₁ _
      have hj : j < l.length := by simpa using h₁
      simp [item, List.getElem?_eq_getElem hj]
  exact (fixed 2).pair ((fixed 0).pair (rows.pair xs.sum))

private def wt (l : List ℕ) (i : Voter (contest l)) :=
  ((contest l).2.2.1.get i).2.1

private theorem weights (l : List ℕ) :
    (List.finRange (contest l).2.2.1.length).map (wt l) = l := by
  rw [← List.ofFn_eq_map]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    change (l.map item).length = l.length
    simp
  · intro j _ _
    rw [List.getElem_ofFn]
    simp only [wt, List.get_eq_getElem]
    simp [contest, item]

private theorem sums (l : List ℕ) :
    Partition.PartitionFeasible l ↔
      ∃ S : Finset (Voter (contest l)), (∑ i ∈ S, wt l i) * 2 = l.sum := by
  have h (n : ℕ) : (∃ t : List ℕ, t.Sublist l ∧ t.sum = n) ↔
      ∃ S : Finset (Voter (contest l)), ∑ i ∈ S, wt l i = n := by
    simpa only [weights, List.mem_finRange, implies_true, true_and] using
      List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _) (wt l) n
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨S, hs⟩ := (h t.sum).mp ⟨t, ht, rfl⟩
    exact ⟨S, by rw [hs, he]⟩
  · rintro ⟨S, hs⟩
    obtain ⟨t, ht, he⟩ := (h _).mpr ⟨S, rfl⟩
    exact ⟨t, ht, by rw [he, hs]⟩

private theorem contestWins (l : List ℕ) (S : Finset (Voter (contest l))) :
    wins (contest l) S ↔ (∑ i ∈ S, wt l i) * 2 = l.sum := by
  have head (i : Voter (contest l)) : ((contest l).2.2.1.get i).1.getD 0 0 = 1 := by
    simp only [List.get_eq_getElem]
    simp [contest, item]
  have cost : (∑ i ∈ S, ((contest l).2.2.1.get i).2.2) = (∑ i ∈ S, wt l i) * 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [wt, List.get_eq_getElem]
    simp [contest, item]
  have zero : tally (contest l) S 0 = ∑ i ∈ S, wt l i := by
    have eq : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
    have he := Finset.sum_filter (s := Finset.univ) (fun i => i ∈ S) (wt l)
    rw [eq] at he
    rw [he, tally]
    apply Finset.sum_congr rfl
    intro i _
    rw [head]
    by_cases hi : i ∈ S <;> simp [hi, show (contest l).2.1 = 0 from rfl, wt]
  have total : tally (contest l) S 0 + tally (contest l) S 1 = l.sum := by
    have he : ∑ i, wt l i = l.sum := by
      rw [← List.sum_ofFn, List.ofFn_eq_map, weights]
    rw [tally, tally, ← Finset.sum_add_distrib, ← he]
    apply Finset.sum_congr rfl
    intro i _
    rw [head]
    by_cases hi : i ∈ S <;> simp [hi, show (contest l).2.1 = 0 from rfl, wt]
  unfold wins
  rw [cost]
  change (_ ≤ l.sum ∧ ∀ a < 2, tally (contest l) S a ≤ tally (contest l) S 0) ↔ _
  constructor
  · rintro ⟨hc, hw⟩
    have := hw 1 (by decide)
    omega
  · intro h
    refine ⟨h.le, fun a ha => ?_⟩
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> omega

private theorem contestCorrect (l : List ℕ) :
    (WellFormed (contest l) ∧ PluralityWeightedPricedBriberyFeasible (contest l)) ↔
      Partition.PartitionFeasible l := by
  have hw : WellFormed (contest l) := by
    refine ⟨by change 0 < 2; decide, ?_⟩
    intro b hb
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
    exact List.Perm.swap 0 1 []
  rw [and_iff_right hw, feasible hw, sums]
  exact exists_congr (contestWins l)

private theorem reduction :
    Cslib.CookLevin.PolyManyOneRed Partition.partitionDec pluralityWeightedPricedBriberyDec := by
  classical
  obtain ⟨_, hr, h⟩ := polyContest
  have valid := polyDecodable_list polyDecodable_nat _ identityPoly
  refine ⟨_, polyIte valid hr (polyConst []), fun s => ?_⟩
  unfold Partition.partitionDec pluralityWeightedPricedBriberyDec
  cases e : bitDecode (α := List ℕ) s with
  | none =>
    simp only [id_eq, e, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some l =>
    rw [Bool.eq_iff_iff]
    simp [e, h s l e, contestCorrect]

end Helpers

/-- **PLURALITY-WEIGHTED-$BRIBERY is NP-complete.** Source: Faliszewski, Hemaspaandra and
Hemaspaandra (2009), Theorem 3.2. -/
public theorem pluralityWeightedPricedBribery_npComplete :
    pluralityWeightedPricedBriberyDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pluralityWeightedPricedBriberyDec
    := by
  exact ⟨membership, fun L hL => (Partition.partition_npComplete.2 L hL).trans reduction⟩

end MetaMathlibExt.Complexity.NPComplete.PluralityWeightedPricedBribery

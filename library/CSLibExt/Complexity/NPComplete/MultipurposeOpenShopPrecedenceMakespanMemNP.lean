/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort

/-!
# NP membership of the unit-time multipurpose open shop with precedence

The certificate contains two matrices of binary numbers (start times and machine indices),
and enumerations of the jobs and stages. Checking the enumerations allows bounded quantification
by scanning frames, without a loop up to a binary machine count or deadline. Unit operations
conflict exactly when their start times coincide.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyFromRaw polyConst)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Reading and testing fields in a decoded context

A field need not be canonically encoded. Require the computation to work on *every* string
that decodes to the given context. A bounded quantifier extends that context by one field.
-/

private inductive Reads {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (f : A → B) : Prop where
  | mk (run : Bits → Bits) (poly : IsPolyTime run)
      (spec : ∀ s x, bitDecode s = some x → bitDecode (run s) = some (f x))

private inductive Checks {A : Type} [BitstringEncoding A] (P : A → Prop) : Prop where
  | mk (run : Bits → Bool) (poly : IsPolyTime run)
      (spec : ∀ s x, bitDecode s = some x → (run s = true ↔ P x))

section
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem Reads.self : Reads (fun x : A => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.left {f : A → B × C} (hf : Reads f) : Reads fun x => (f x).1 := by
  obtain ⟨r, p, h⟩ := hf
  exact ⟨_, p.comp polyFirstFrame, fun s x hs => (decode_pair_fields (h s x hs)).1⟩

private theorem Reads.right {f : A → B × C} (hf : Reads f) : Reads fun x => (f x).2 := by
  obtain ⟨r, p, h⟩ := hf
  exact ⟨_, p.comp polyAfterFrame, fun s x hs => (decode_pair_fields (h s x hs)).2⟩

private theorem Reads.lookup {f : A → List B} {i : A → ℕ} (d : B) (hf : Reads f) (hi : Reads i) :
    Reads fun x => (f x).getD (i x) d := by
  obtain ⟨r, p, h⟩ := hf
  obtain ⟨j, q, k⟩ := hi
  refine ⟨_, polyIte (polyFrameLt q p) (polyFrameAt q p) (polyConst (bitEncode d)), ?_⟩
  intro s x hs
  have e : decodeNat (j s) = i x := Option.some.inj (k s x hs)
  rw [frameLt_decode (h s x hs), ← e]
  by_cases b : decodeNat (j s) < (f x).length
  · simpa [b, List.getD_eq_getElem _ _ b] using frameAt_decode (h s x hs) b
  · simp [b, bitDecode_bitEncode]

private theorem Checks.both {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun x => P x ∧ Q x := by
  obtain ⟨_, p, h⟩ := hp
  obtain ⟨_, q, k⟩ := hq
  exact ⟨_, combine Bool.and p q, fun s x hs => by rw [Bool.and_eq_true, h s x hs, k s x hs]⟩

private theorem Checks.neg {P : A → Prop} (hp : Checks P) : Checks fun x => ¬ P x := by
  obtain ⟨_, p, h⟩ := hp
  exact ⟨_, polyNotB p, fun s x hs => by simp [← h s x hs]⟩

private theorem Checks.imp {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun x => P x → Q x := by
  simpa only [not_and, not_not] using (hp.both hq.neg).neg

private theorem Checks.eq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun x => f x = g x := by
  obtain ⟨r, p, h⟩ := hf
  obtain ⟨t, q, k⟩ := hg
  refine ⟨_, polyNatEq p q, fun s x hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r s) = f x from Option.some.inj (h s x hs),
    show decodeNat (t s) = g x from Option.some.inj (k s x hs)]

private theorem Checks.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun x => f x < g x := by
  obtain ⟨r, p, h⟩ := hf
  obtain ⟨t, q, k⟩ := hg
  refine ⟨_, polyNatLt p q, fun s x hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r s) = f x from Option.some.inj (h s x hs),
    show decodeNat (t s) = g x from Option.some.inj (k s x hs)]

private theorem Checks.count {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun x => (f x).length = g x := by
  obtain ⟨_, p, h⟩ := hf
  obtain ⟨t, q, k⟩ := hg
  refine ⟨_, polyFrameCountEq q p, fun s x hs => ?_⟩
  rw [frameCountEq_decode (h s x hs), decide_eq_true_eq,
    show decodeNat (t s) = g x from Option.some.inj (k s x hs)]

private theorem Checks.each {f : A → List B} {P : A → B → Prop} (hf : Reads f)
    (hp : Checks fun z : A × B => P z.1 z.2) : Checks fun x => ∀ b ∈ f x, P x b := by
  classical
  obtain ⟨_, p, h⟩ := hf
  obtain ⟨r, q, k⟩ := hp
  refine ⟨_, polyAllF (P := fun c b => r (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp q)
    (show IsPolyTime (id : Bits → Bits) from ⟨Turing.idComputableInPolyTime bitEncode⟩) p, ?_⟩
  intro s x hs
  rw [allF_decode (Q := fun b => decide (P x b)) (h s x hs) ?_]
  · simp
  intro t b ht
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact k _ (x, b) (by simp [bitDecode_prod_eq, undelimit_delimit, hs, ht])

private theorem Checks.member {f : A → ℕ} {g : A → List ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun x => f x ∈ g x := by
  obtain ⟨r, p, h⟩ := hf
  obtain ⟨_, q, k⟩ := hg
  refine ⟨_, polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) p q, fun s x hs => ?_⟩
  rw [anyF_decode (Q := fun a => decide (f x = a)) (k s x hs) ?_]
  · simp
  intro t b ht
  rw [show decodeNat (r s) = f x from Option.some.inj (h s x hs),
    show decodeNat t = b from Option.some.inj ht]

private theorem Checks.edge {f g : A → ℕ} {l : A → List (ℕ × ℕ)}
    (hf : Reads f) (hg : Reads g) (hl : Reads l) :
    Checks fun x => (f x, g x) ∈ l x := by
  have h : Checks fun x => ¬ ∀ e ∈ l x, ¬ (f x = e.1 ∧ g x = e.2) := by
    apply Checks.neg
    apply Checks.each hl
    apply Checks.neg
    apply Checks.both
    · apply Checks.eq _ Reads.self.right.left
      obtain ⟨_, p, k⟩ := hf
      exact ⟨_, polyFirstFrame.comp p, fun s x hs => k _ _ (decode_pair_fields hs).1⟩
    · apply Checks.eq _ Reads.self.right.right
      obtain ⟨_, p, k⟩ := hg
      exact ⟨_, polyFirstFrame.comp p, fun s x hs => k _ _ (decode_pair_fields hs).1⟩
  simpa [Prod.forall] using h

/-! ### Checking an enumeration

Comparing successive frames, including a final sentinel `d`, certifies strict increase and
an upper bound. With exactly `d` entries this forces the full range.
-/

private theorem shifted {s : Bits} {l : List ℕ} (h : bitDecode s = some l) (d : Bits) :
    bitDecode (afterFrame (s ++ delimit d)) = some (l ++ [decodeNat d]).tail := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, decode_list_nat]
  cases bs with
  | nil =>
    rw [List.map_nil, List.flatten_nil, List.nil_append, ← List.append_nil (delimit d),
      afterFrame_delimit]
    rfl
  | cons b bs =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit,
      show (bs.map delimit).flatten ++ delimit d = ((bs ++ [d]).map delimit).flatten by simp,
      undelimitBlocks_flatten_delimit]
    simp

private theorem zip_shift (l : List ℕ) (d : ℕ) :
    ((l.zip (l ++ [d]).tail).all fun p => decide (p.1 < p.2)) = true ↔
      (l ++ [d]).IsChain (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simpa using and_congr_right fun _ : a < b => ih

private theorem Checks.range {f : A → List ℕ} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun x => f x = List.range (g x) := by
  have chain : Checks fun x => (f x ++ [g x]).IsChain (· < ·) := by
    obtain ⟨r, p, h⟩ := hf
    obtain ⟨t, q, k⟩ := hg
    refine ⟨_, polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
      (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
      (polyConst []) p ((polyAppend p (q.comp polyDelimit)).comp polyAfterFrame), ?_⟩
    intro s x hs
    have hd := shifted (h s x hs) (t s)
    rw [show decodeNat (t s) = g x from Option.some.inj (k s x hs)] at hd
    rw [Function.comp_apply, Function.comp_apply,
      all2_decode (Q := fun a b => decide (a < b)) (h s x hs) hd ?_]
    · simp only [List.length_tail, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        decide_true, Bool.true_and, zip_shift]
    intro a b u v ha hb
    rw [show decodeNat a = u from Option.some.inj ha, show decodeNat b = v from Option.some.inj hb]
  have e (x : A) : (f x).length = g x ∧ (f x ++ [g x]).IsChain (· < ·) ↔
      f x = List.range (g x) := by
    constructor
    · rintro ⟨len, inc⟩
      obtain ⟨sorted, _, lt⟩ := List.pairwise_append.mp inc.pairwise
      have sub : f x ⊆ List.range (g x) := fun a ha => List.mem_range.mpr (lt a ha _ (by simp))
      exact ((sorted.nodup.subperm sub).perm_of_length_le (by simp [len])).eq_of_pairwise'
        sorted List.pairwise_lt_range
    · intro he
      rw [he, ← List.range_succ, List.isChain_iff_pairwise]
      exact ⟨List.length_range, List.pairwise_lt_range⟩
  simpa only [e] using (Checks.count hf hg).both chain

end

/-! ### The conditions checked on the instance and certificate -/

private abbrev Shop := MultipurposeFlowShopPrecedenceMakespanInstance
private abbrev Grid := List (List ℕ)
private abbrev Plan := (ℕ × List ℕ) × (ℕ × List ℕ) × Grid × Grid

private def dimensions (z : Shop × Plan) : Prop :=
  z.1.2.2.1.length = z.2.1.1 ∧ z.2.1.2 = List.range z.2.1.1 ∧
  z.1.2.1.length = z.2.2.1.1 ∧ z.2.2.1.2 = List.range z.2.2.1.1

private def environment (z : Shop × Plan) : Prop :=
  let μ := z.1.2.1
  let ss := z.2.2.1.2
  0 < z.2.2.1.1 ∧
    (∀ M ∈ μ, ¬ M.length = 0 ∧ ∀ k ∈ M, k < z.1.1) ∧
    (∀ s ∈ ss, ∀ t ∈ ss,
      (∀ k ∈ μ.getD s [], k ∈ μ.getD t []) → (∀ k ∈ μ.getD t [], k ∈ μ.getD s []) → s = t) ∧
    ∀ row ∈ z.1.2.2.1, row.length = z.2.2.1.1 ∧ ∀ p ∈ row, p = 1

private def orderOk (z : Shop × Plan) : Prop :=
  let es := z.1.2.2.2.1
  (∀ e ∈ es, e.1 < z.2.1.1 ∧ e.2 < z.2.1.1 ∧ ¬ e.1 = e.2) ∧
    ∀ e ∈ es, ∀ f ∈ es, e.2 = f.1 → (e.1, f.2) ∈ es

-- Short rows are padded with zeroes. This still defines a total schedule, and all its
-- entries, including the padding, are subject to exactly the same checks.
private def cell (g : Grid) (j s : ℕ) := (g.getD j []).getD s 0

private def slots (z : Shop × Plan) : Prop :=
  let js := z.2.1.2
  let ss := z.2.2.1.2
  let t := cell z.2.2.2.1
  let a := cell z.2.2.2.2
  ∀ j ∈ js, ∀ s ∈ ss,
    a j s ∈ z.1.2.1.getD s [] ∧ t j s < z.1.2.2.2.2 ∧
    ∀ k ∈ js, ∀ u ∈ ss,
      ((j, k) ∈ z.1.2.2.2.1 → t j s < t k u) ∧
      (t j s = t k u → j = k → s = u) ∧
      (t j s = t k u → a j s = a k u → j = k ∧ s = u)

private def valid (z : Shop × Plan) : Prop := dimensions z ∧ environment z ∧ orderOk z ∧ slots z

-- Compile the bounded quantifiers and comparisons first, then follow projections in
-- the successively extended contexts. Only literal constants use `Reads.const`.
local macro "checkFields" : tactic => `(tactic|
  (repeat' first | apply Checks.both | apply Checks.each | apply Checks.neg | apply Checks.imp
                 | apply Checks.range | apply Checks.count | apply Checks.eq | apply Checks.lt
                 | apply Checks.member | apply Checks.edge
                 | apply Reads.self | apply Reads.left | apply Reads.right | apply Reads.lookup
                 | apply Reads.const))

private theorem checks_dimensions : Checks dimensions := by
  unfold dimensions
  checkFields

private theorem checks_environment : Checks environment := by
  unfold environment
  checkFields

private theorem checks_order : Checks orderOk := by
  unfold orderOk
  checkFields

private theorem checks_slots : Checks slots := by
  unfold slots cell
  checkFields

/-! ### Meaning of the checks -/

private def plan (i : Shop) (t a : Grid) : Plan :=
  ((i.2.2.1.length, List.range i.2.2.1.length), (i.2.1.length, List.range i.2.1.length), t, a)

private theorem all_range {n : ℕ} {P : ℕ → Prop} :
    (∀ j ∈ List.range n, P j) ↔ ∀ j : Fin n, P j.val := by
  simp only [List.mem_range, Fin.forall_iff]

private theorem sets_distinct (μ : Grid) :
    (∀ s : Fin μ.length, ∀ t : Fin μ.length,
      (∀ k ∈ μ.getD s.val [], k ∈ μ.getD t.val []) →
      (∀ k ∈ μ.getD t.val [], k ∈ μ.getD s.val []) → s.val = t.val) ↔
    (μ.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  simp only [Function.Injective, List.length_map, List.getElem_map, Fin.forall_iff, Fin.mk.injEq]
  constructor
  · intro h s hs t ht he
    apply h s hs t ht <;> rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht]
    · intro k hk
      exact List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk)
    · intro k hk
      exact List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk)
  · intro h s hs t ht hst hts
    rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at hst hts
    apply h s hs t ht
    ext k
    simp only [List.mem_toFinset]
    exact ⟨hst k, hts k⟩

private theorem order_iff (i : Shop) (t a : Grid) :
    orderOk (i, plan i t a) ↔ PrecedenceWellFormed i.2.2.1.length i.2.2.2.1 := by
  dsimp only [orderOk, plan, PrecedenceWellFormed]
  constructor
  · rintro ⟨bounds, close⟩
    refine ⟨fun e he => ⟨(bounds e he).1, (bounds e he).2.1⟩, ?_⟩
    exact { irrefl := fun j hj => (bounds (j.val, j.val) hj).2.2 rfl
            trans := fun j k l h k' => close (j.val, k.val) h (k.val, l.val) k' rfl }
  · rintro ⟨b, h⟩
    constructor
    · rintro ⟨j, k⟩ he
      refine ⟨(b _ he).1, (b _ he).2, ?_⟩
      change j ≠ k
      rintro rfl
      exact h.irrefl (⟨j, (b _ he).1⟩ : Job i) he
    · rintro ⟨j, k⟩ he ⟨k', l⟩ hf (rfl : k = k')
      exact h.trans ⟨j, (b _ he).1⟩ ⟨k, (b _ he).2⟩ ⟨l, (b _ hf).2⟩ he hf

private theorem wellFormed_iff (i : Shop) (t a : Grid) :
    environment (i, plan i t a) ∧ orderOk (i, plan i t a) ↔ WellFormed i := by
  rw [order_iff]
  simp only [environment, plan, all_range, sets_distinct, WellFormed, StagesWellFormed,
    List.length_eq_zero_iff, List.length_pos_iff, forall_and]
  tauto

private def entry (i : Shop) (g : Grid) (j : Job i) (s : Stage i) : ℕ := cell g j s

private def fits (i : Shop) (t a : Job i → Stage i → ℕ) : Prop :=
  ∀ j s, a j s ∈ i.2.1.get s ∧ t j s < i.2.2.2.2 ∧
    ∀ k u, (Prec i.2.2.2.1 j k → t j s < t k u) ∧
      (t j s = t k u → j.val = k.val → s.val = u.val) ∧
      (t j s = t k u → a j s = a k u → j.val = k.val ∧ s.val = u.val)

private theorem slots_iff (i : Shop) (t a : Grid) :
    slots (i, plan i t a) ↔ fits i (entry i t) (entry i a) := by
  simp only [slots, plan, all_range, fits, entry, Prec, List.get_eq_getElem,
    List.getD_eq_getElem _ _ (Fin.isLt _)]

private theorem fits_iff (i : Shop) (t : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) :
    fits i t (fun j s => (a j s).val) ↔
      IsMPMOpenShopPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 t a ∧
        ∀ j, completionTime (fun _ _ => 1) t j ≤ i.2.2.2.2 := by
  simp only [IsMPMOpenShopPrecedenceSchedule, IsMPMOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Nat.succ_le_iff]
  constructor
  · intro h
    refine ⟨⟨⟨fun j s => (h j s).1, ?_, ?_⟩, ?_⟩, fun j s => (h j s).2.1⟩
    · intro j s u hne he
      exact hne (Fin.ext (((h j s).2.2 j u).2.1 he rfl))
    · intro j s k u hne ha he
      obtain ⟨hj, hs⟩ := ((h j s).2.2 k u).2.2 he (congrArg Fin.val ha)
      exact hne (Prod.ext (Fin.ext hj) (Fin.ext hs))
    · exact fun j k hjk u s => ((h j s).2.2 k u).1 hjk
  · rintro ⟨⟨⟨mem, job, mach⟩, prec⟩, bound⟩ j s
    refine ⟨mem j s, bound j s, fun k u => ⟨fun h => prec j k h u s, ?_, ?_⟩⟩
    · intro he hj
      obtain rfl := Fin.ext hj
      exact congrArg Fin.val (not_ne_iff.mp fun hn => job j s u hn he)
    · intro he ha
      have eq : (j, s) = (k, u) := not_ne_iff.mp fun hn => mach j s k u hn (Fin.ext ha) he
      rw [Prod.mk.injEq] at eq
      simp [eq.1, eq.2]

private theorem sound {i : Shop} {w : Plan} (h : valid (i, w)) :
    WellFormed i ∧ MultipurposeOpenShopPrecedenceMakespanFeasible i := by
  obtain ⟨⟨n, js⟩, ⟨r, ss⟩, t, a⟩ := w
  obtain ⟨dim, env, ord, hs⟩ := h
  dsimp only [dimensions] at dim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dim
  have hw := (wellFormed_iff i t a).mp ⟨env, ord⟩
  have hf := (slots_iff i t a).mp hs
  let m : Job i → Stage i → Fin i.1 := fun j s =>
    ⟨entry i a j s, hw.1.2.1 _ (List.get_mem _ s) _ (hf j s).1⟩
  exact ⟨hw, entry i t, m, (fits_iff i _ m).mp hf⟩

private def table {n r : ℕ} (f : Fin n → Fin r → ℕ) : Grid :=
  List.ofFn fun j => List.ofFn (f j)

private theorem entry_table (i : Shop) (f : Job i → Stage i → ℕ) : entry i (table f) = f := by
  funext j s
  simp [entry, cell, table]

private theorem complete {i : Shop} (hw : WellFormed i) {t a : Job i → Stage i → ℕ}
    (hf : fits i t a) : valid (i, plan i (table t) (table a)) := by
  have h := (wellFormed_iff i (table t) (table a)).mpr hw
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, h.1, h.2, (slots_iff i _ _).mpr ?_⟩
  rwa [entry_table, entry_table]

/-! ### A cubic certificate bound in the raw input length -/

private theorem table_bound {n r L : ℕ} (f : Fin n → Fin r → ℕ) (hn : n ≤ L) (hr : r ≤ L)
    (h : ∀ j s, (f j s).size ≤ L + 1) :
    (bitEncode (table f)).length ≤ L * (2 * (L * (2 * (L + 1) + 1)) + 1) := by
  have aux (rows : Grid) (b : ∀ row ∈ rows, (bitEncode row).length ≤ L * (2 * (L + 1) + 1)) :
      (bitEncode rows).length ≤ rows.length * (2 * (L * (2 * (L + 1) + 1)) + 1) := by
    induction rows with
    | nil => simp only [List.length_nil, Nat.zero_mul]; exact le_rfl
    | cons row rows ih =>
      have h₁ := b row (by simp)
      have h₂ := ih (fun y hy => b y (List.mem_cons_of_mem _ hy))
      rw [show bitEncode (row :: rows) = delimit (bitEncode row) ++ bitEncode rows by rfl,
        List.length_append, length_delimit, List.length_cons, Nat.succ_mul rows.length]
      omega
  apply (aux (table f) ?_).trans (Nat.mul_le_mul_right _ (by simpa [table] using hn))
  intro row hy
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  apply (list_nat_encode_length_le _ (L + 1) ?_).trans (Nat.mul_le_mul_right _ (by simpa using hr))
  intro y hm
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hm
  exact h j s

private theorem input_sizes {x : Bits} {i : Shop} (hx : bitDecode x = some i) :
    i.2.2.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧
    i.1.size ≤ x.length + 1 ∧ i.2.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨m, μ, jobs, es, K⟩ := i
  obtain ⟨b, r, rfl, hm, h⟩ := decoded_pair_parts hx
  obtain ⟨u, r, rfl, hu, h⟩ := decoded_pair_parts h
  obtain ⟨p, r, rfl, hp, h⟩ := decoded_pair_parts h
  obtain ⟨e, k, rfl, _, hk⟩ := decoded_pair_parts h
  have size (s : Bits) : (decodeNat s).size ≤ s.length + 1 := by
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  have hμ := decoded_list_length_le hu
  have hj := decoded_list_length_le hp
  have hb := size b
  have hd := size k
  rw [show decodeNat b = m from Option.some.inj hm] at hb
  rw [show decodeNat k = K from Option.some.inj hk] at hd
  simp only [List.length_append, length_delimit]
  omega

private noncomputable def budget : Polynomial ℕ :=
  let x := Polynomial.X
  let row := x * (2 * (x + 1) + 1)
  4 * (2 * x + 1 + row) + 3 + 3 * (x * (2 * row + 1))

private theorem plan_bound {x : Bits} {i : Shop} (hx : bitDecode x = some i)
    {t a : Job i → Stage i → ℕ} (hf : fits i t a) (ha : ∀ j s, a j s < i.1) :
    (bitEncode (plan i (table t) (table a))).length ≤ budget.eval x.length := by
  obtain ⟨hn, hr, hm, hd⟩ := input_sizes hx
  have ht := table_bound t hn hr fun j s => (Nat.size_le_size (hf j s).2.1.le).trans hd
  have hb := table_bound a hn hr fun j s => (Nat.size_le_size (ha j s).le).trans hm
  have pair {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (u : A) (v : B) :
      (bitEncode (u, v)).length = 2 * (bitEncode u).length + 1 + (bitEncode v).length := by
    change (delimit (bitEncode u) ++ bitEncode v).length = _
    rw [List.length_append, length_delimit]
  have enum (n : ℕ) (h : n ≤ x.length) : (bitEncode (n, List.range n)).length ≤
      2 * x.length + 1 + x.length * (2 * (x.length + 1) + 1) := by
    have hs : n.size ≤ x.length := Nat.size_le.mpr (lt_of_le_of_lt h Nat.lt_two_pow_self)
    rw [pair, BinaryNatEncoding.length_bitEncode]
    apply Nat.add_le_add (by omega)
    apply (list_nat_encode_length_le _ (x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using h))
    exact fun v hv => (Nat.size_le_size (List.mem_range.mp hv).le).trans (by omega)
  have ej := enum _ hn
  have es := enum _ hr
  unfold plan
  rw [pair, pair _ (table t, table a), pair (table t) (table a)]
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

/-! ### The verifier on arbitrary bitstrings -/

private theorem verifier : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid (i, c) := by
  have hc : Checks valid := checks_dimensions.both
    (checks_environment.both (checks_order.both checks_slots))
  obtain ⟨r, p, h⟩ := hc
  have grid := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have nat := polyDecodable_nat
  have indices := polyDecodable_prod nat (polyDecodable_list nat)
  have dec : PolyDecodable (Shop × Plan) := polyDecodable_prod
    (polyDecodable_prod nat (polyDecodable_prod grid (polyDecodable_prod grid
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat)) nat))))
    (polyDecodable_prod indices (polyDecodable_prod indices (polyDecodable_prod grid grid)))
  let check := fun s => (bitDecode (α := Shop × Plan) s).isSome && r s
  refine ⟨fun q => check (delimit q.1 ++ q.2), ?_, ?_⟩
  · have bits : IsPolyTime unframeBits := polyBlocks _ _ _
    have pack := polyPack (polyFirstFrame.comp bits) (polyAfterFrame.comp bits)
    refine polyFromRaw (combine Bool.and (dec _ pack) (pack.comp p)) ?_
    rintro ⟨x, w⟩
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, check]
  · intro x w
    unfold check
    rw [Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, c⟩, hd⟩, hr⟩
      have hf := decode_pair_fields hd
      rw [firstFrame_delimit, afterFrame_delimit] at hf
      exact ⟨i, c, hf.1, hf.2, (h _ _ hd).mp hr⟩
    · rintro ⟨i, c, hi, hw, hv⟩
      have hd : bitDecode (delimit x ++ w) = some (i, c) := by
        rw [bitDecode_prod_eq, undelimit_delimit]
        simp [hi, hw]
      exact ⟨⟨_, hd⟩, (h _ _ hd).mpr hv⟩

/-- **`OMPM|prec; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopPrecedenceMakespan_mem_NP :
    multipurposeOpenShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨R, poly, spec⟩ := verifier
  refine ⟨budget, R, poly, fun x => ?_⟩
  unfold multipurposeOpenShopPrecedenceMakespanDec
  constructor
  · intro hx
    split at hx
    · rename_i i hi
      obtain ⟨hw, t, a, hs⟩ := of_decide_eq_true hx
      have hf := (fits_iff i t a).mpr hs
      refine ⟨bitEncode (plan i (table t) (table fun j s => (a j s).val)),
        plan_bound hi hf (fun j s => (a j s).isLt), (spec _ _).mpr ?_⟩
      exact ⟨i, _, hi, bitDecode_bitEncode _, complete hw hf⟩
    · contradiction
  · rintro ⟨w, _, hr⟩
    obtain ⟨i, c, hi, _, hv⟩ := (spec x w).mp hr
    rw [hi]
    exact decide_eq_true (sound hv)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan

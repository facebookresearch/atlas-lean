/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PossibleWinnerBordaDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Computability.TuringMachine.Composition

/-!
# POSSIBLE WINNER for Borda belongs to NP

`possibleWinnerBorda_mem_NP` states that the decision problem POSSIBLE WINNER for Borda
(`possibleWinnerBordaDec`) belongs to NP. A certificate lists one ranking of the alternatives for
each voter.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open PolyRaw (fst snd const pair)

/-! ### Points and raw polynomial-time tests

The declarations of this section are public, without pages, for reuse in
`CSLibExt.Complexity.NPComplete.PossibleWinnerBordaHardness`. -/

-- The points a ranking gives an alternative count the alternatives ranked below it.
public theorem points_eq_card {C l : List ℕ} (hC : C.Nodup) (h : l.Perm C) {a : ℕ} (ha : a ∈ C) :
    C.length - 1 - l.idxOf a = {b ∈ C.toFinset | l.idxOf a < l.idxOf b}.card := by
  have ha' : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr (h.mem_iff.mpr ha)
  have himg : {b ∈ C.toFinset | l.idxOf a < l.idxOf b}.image l.idxOf =
      Finset.Ioo (l.idxOf a) l.length := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Finset.mem_Ioo]
    constructor
    · rintro ⟨b, ⟨hb, hab⟩, rfl⟩
      exact ⟨hab, List.idxOf_lt_length_iff.mpr (h.mem_iff.mpr hb)⟩
    · rintro ⟨hai, hi⟩
      have hn : l.idxOf l[i] = i := (h.nodup_iff.mpr hC).idxOf_getElem i hi
      exact ⟨l[i], ⟨h.mem_iff.mp (List.getElem_mem hi), by rwa [hn]⟩, hn⟩
  rw [← Finset.card_image_of_injOn (f := l.idxOf), himg, Nat.card_Ioo, h.length_eq]
  · omega
  · intro b hb b' _ hbb
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    exact (List.idxOf_inj (h.mem_iff.mpr (List.mem_toFinset.mp hb'))).mp hbb

section Tests

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

public theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (pair hf hg).comp PolyRaw.natLt

public theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (pair hf hg).comp PolyRaw.natEq

public theorem polyFilter {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a d => if p a d then [d] else []) hh
    (hp.ite snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons d l ih => cases hd : p a d <;> simp [hd, ih]

public theorem polyAny {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).any (p a) := by
  refine (polyLt (const 0) ((polyFilter hh hp).comp PolyRaw.length)).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_pos_iff_exists_mem]

private theorem polyNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  PolyRaw.boolOp (fun s _ => !s) hp hp

private theorem polyAll {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).all (p a) :=
  (polyNot (polyAny (p := fun a d => !p a d) hh (polyNot hp))).congr fun a => by
    simp [List.all_eq_not_any_not]

end Tests

/-! ### The certificate check -/

private abbrev Ballots := List (List ℕ)

private def mem (l : List ℕ) (a : ℕ) : Bool := l.any fun b => decide (b = a)

private def memPair (o : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  o.any fun q => decide (q.1 = a) && decide (q.2 = b)

-- The ranking `p` puts `a` before `b`.
private def before (p : List ℕ) (a b : ℕ) : Bool :=
  p.zipIdx.any fun s => decide (s.1 = a) &&
    p.zipIdx.any fun t => decide (t.1 = b) && decide (s.2 < t.2)

-- The pairs `o` name alternatives of `C` and form a strict partial order.
private def orderOK (C : List ℕ) (o : List (ℕ × ℕ)) : Bool :=
  o.all fun q => (mem C q.1 && mem C q.2) && (!decide (q.1 = q.2) &&
    o.all fun r => !decide (q.2 = r.1) || memPair o q.1 r.2)

-- The instance is well formed.
private def instanceOK (i : PossibleWinnerBordaInstance) : Bool :=
  (i.1.all fun a => decide ((i.1.filter fun b => decide (b = a)).length = 1)) &&
    (mem i.1 i.2.2 && i.2.1.all (orderOK i.1))

-- `p` lists every alternative of `C` once, for `C` without repetition.
private def isRanking (C p : List ℕ) : Bool := decide (p.length = C.length) && C.all (mem p)

-- The ranking `p` respects the pairs `o`.
private def extendsPairs (o : List (ℕ × ℕ)) (p : List ℕ) : Bool := o.all fun q => before p q.1 q.2

-- The points of `a`, one for each voter and each alternative that the voter ranks below `a`.
private def score (C : List ℕ) (P : Ballots) (a : ℕ) : ℕ :=
  (P.flatMap fun p => C.filter fun b => before p a b).length

-- The instance is well formed, there is one ranking for each voter, which respects the voter's
-- pairs, and every alternative other than the one that is to win has fewer points than it.
private def check (x : PossibleWinnerBordaInstance × Ballots) : Bool :=
  instanceOK x.1 && (decide (x.2.length = x.1.2.1.length) && (x.2.all (isRanking x.1.1) &&
    ((x.1.2.1.zip x.2).all (fun y => extendsPairs y.1 y.2) &&
      x.1.1.all fun a => decide (a = x.1.2.2) ||
        decide (score x.1.1 x.2 a < score x.1.1 x.2 x.1.2.2))))

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem polyMem {l : α → List ℕ} {a : α → ℕ} (hl : PolyRaw l) (ha : PolyRaw a) :
    PolyRaw fun c => mem (l c) (a c) :=
  polyAny hl (polyEq snd (fst.comp ha))

private theorem polyMemPair {o : α → List (ℕ × ℕ)} {a b : α → ℕ} (ho : PolyRaw o)
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw fun c => memPair (o c) (a c) (b c) :=
  polyAny ho ((polyEq (snd.comp fst) (fst.comp ha)).boolOp and
    (polyEq (snd.comp snd) (fst.comp hb)))

private theorem polyBefore {p : α → List ℕ} {a b : α → ℕ} (hp : PolyRaw p) (ha : PolyRaw a)
    (hb : PolyRaw b) : PolyRaw fun c => before (p c) (a c) (b c) :=
  polyAny (hp.comp PolyRaw.zipIdx) ((polyEq (snd.comp fst) (fst.comp ha)).boolOp and
    (polyAny ((fst.comp hp).comp PolyRaw.zipIdx)
      ((polyEq (snd.comp fst) ((fst.comp fst).comp hb)).boolOp and
        (polyLt ((fst.comp snd).comp snd) (snd.comp snd)))))

private theorem polyOrderOK : PolyRaw fun x : List ℕ × List (ℕ × ℕ) => orderOK x.1 x.2 := by
  have hC : PolyRaw fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1 := fst.comp fst
  have ho : PolyRaw fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2 := fst.comp snd
  exact polyAll snd (((polyMem hC (snd.comp fst)).boolOp and (polyMem hC (snd.comp snd))).boolOp and
    ((polyNot (polyEq (snd.comp fst) (snd.comp snd))).boolOp and
      (polyAll ho ((polyNot (polyEq ((fst.comp snd).comp snd) (snd.comp fst))).boolOp or
        (polyMemPair (fst.comp ho) ((fst.comp snd).comp fst) (snd.comp snd))))))

private theorem polyInstanceOK : PolyRaw instanceOK :=
  (polyAll fst (polyEq ((polyFilter (fst.comp fst) (polyEq snd (fst.comp snd))).comp
    PolyRaw.length) (const 1))).boolOp and
    ((polyMem fst (snd.comp snd)).boolOp and
      (polyAll (snd.comp fst) ((pair (fst.comp fst) snd).comp polyOrderOK)))

private theorem polyScore {C : α → List ℕ} {P : α → Ballots} {a : α → ℕ} (hC : PolyRaw C)
    (hP : PolyRaw P) (ha : PolyRaw a) : PolyRaw fun c => score (C c) (P c) (a c) :=
  (PolyRaw.listFlatMap (f := fun c p => (C c).filter fun b => before p (a c) b) hP
    (polyFilter (fst.comp hC)
      (polyBefore (fst.comp snd) ((fst.comp fst).comp ha) snd))).comp PolyRaw.length

private theorem polyCheck : PolyRaw check := by
  have hC : PolyRaw fun x : PossibleWinnerBordaInstance × Ballots => x.1.1 := fst.comp fst
  have hO : PolyRaw fun x : PossibleWinnerBordaInstance × Ballots => x.1.2.1 :=
    (fst.comp snd).comp fst
  have hc : PolyRaw fun x : PossibleWinnerBordaInstance × Ballots => x.1.2.2 :=
    (fst.comp snd).comp snd
  have hranking : PolyRaw fun q : List ℕ × List ℕ => isRanking q.1 q.2 :=
    (polyEq (snd.comp PolyRaw.length) (fst.comp PolyRaw.length)).boolOp and
      (polyAll fst (polyMem (fst.comp snd) snd))
  have hextends : PolyRaw fun q : List (ℕ × ℕ) × List ℕ => extendsPairs q.1 q.2 :=
    polyAll fst (polyBefore (fst.comp snd) (snd.comp fst) (snd.comp snd))
  exact (fst.comp polyInstanceOK).boolOp and
    ((polyEq (snd.comp PolyRaw.length) (hO.comp PolyRaw.length)).boolOp and
      ((polyAll snd ((pair (fst.comp hC) snd).comp hranking)).boolOp and
        ((polyAll ((pair hO snd).comp PolyRaw.zip) (snd.comp hextends)).boolOp and
          (polyAll hC ((polyEq snd (fst.comp hc)).boolOp or
            (polyLt (polyScore (fst.comp hC) (fst.comp snd) snd)
              (polyScore (fst.comp hC) (fst.comp snd) (fst.comp hc))))))))

end Poly

/-! ### Correctness of the check -/

private theorem mem_iff {l : List ℕ} {a : ℕ} : mem l a = true ↔ a ∈ l := by simp [mem]

private theorem memPair_iff {o : List (ℕ × ℕ)} {a b : ℕ} : memPair o a b = true ↔ (a, b) ∈ o := by
  simp [memPair]

private theorem before_iff {p : List ℕ} (hp : p.Nodup) {a b : ℕ} (ha : a ∈ p) (hb : b ∈ p) :
    before p a b = true ↔ p.idxOf a < p.idxOf b := by
  simp only [before, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, rfl, t, ht, rfl, hst⟩
    obtain ⟨hs', hs⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hs)
    obtain ⟨ht', ht⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ht)
    rwa [← hs, ← ht, hp.idxOf_getElem, hp.idxOf_getElem]
  · intro h
    exact ⟨(a, p.idxOf a), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_idxOf ha), rfl,
      (b, p.idxOf b), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_idxOf hb), rfl, h⟩

private theorem orderOK_iff {C : List ℕ} {o : List (ℕ × ℕ)} : orderOK C o = true ↔
    (∀ q ∈ o, q.1 ∈ C ∧ q.2 ∈ C) ∧ (∀ a, (a, a) ∉ o) ∧
      ∀ a b c, (a, b) ∈ o → (b, c) ∈ o → (a, c) ∈ o := by
  simp only [orderOK, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_iff, memPair_iff]
  constructor
  · exact fun h => ⟨fun q hq => (h q hq).1, fun a ha => (h _ ha).2.1 rfl, fun a b c hab hbc =>
      ((h _ hab).2.2 _ hbc).resolve_left fun hne => hne rfl⟩
  · rintro ⟨h₁, h₂, h₃⟩ ⟨a, b⟩ hab
    refine ⟨h₁ _ hab, fun h => h₂ a (by rwa [← show a = b from h] at hab), ?_⟩
    rintro ⟨b', c⟩ hbc
    by_cases h : b = b'
    · subst h
      exact Or.inr (h₃ a b c hab hbc)
    · exact Or.inl h

private theorem instanceOK_iff {i : PossibleWinnerBordaInstance} :
    instanceOK i = true ↔ WellFormed i := by
  simp only [instanceOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, mem_iff,
    orderOK_iff, WellFormed, List.nodup_iff_count_eq_one, List.count_eq_length_filter]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ⟨fun o ho => (h o ho).1, fun v => ?_⟩,
    fun h o ho => ⟨h.1 o ho, ?_⟩⟩)
  · obtain ⟨-, h₁, h₂⟩ := h _ (List.get_mem i.2.1 v)
    exact { irrefl := h₁, trans := h₂ }
  · obtain ⟨v, rfl⟩ := List.mem_iff_get.mp ho
    have := h.2 v
    exact ⟨irrefl_of (Pref i v), fun _ _ _ => trans_of (Pref i v)⟩

private theorem isRanking_iff {C p : List ℕ} (hC : C.Nodup) : isRanking C p = true ↔ p.Perm C := by
  simp only [isRanking, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, mem_iff]
  exact ⟨fun h => ((hC.subperm h.2).perm_of_length_le h.1.le).symm,
    fun h => ⟨h.length_eq, fun a ha => h.mem_iff.mpr ha⟩⟩

private theorem score_eq {C : List ℕ} (hC : C.Nodup) {P : Ballots} (hP : ∀ p ∈ P, p.Perm C)
    {a : ℕ} (ha : a ∈ C) :
    score C P a = (P.map fun p => C.length - 1 - p.idxOf a).sum := by
  rw [score, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hp' := hP p hp
  rw [points_eq_card hC hp' ha, ← List.toFinset_card_of_nodup (hC.filter _), List.toFinset_filter]
  refine congrArg Finset.card (Finset.filter_congr fun b hb => ?_)
  exact before_iff (hp'.nodup_iff.mpr hC) (hp'.mem_iff.mpr ha)
    (hp'.mem_iff.mpr (List.mem_toFinset.mp hb))

private theorem check_iff {i : PossibleWinnerBordaInstance} {P : Ballots} :
    check (i, P) = true ↔ WellFormed i ∧ P.length = i.2.1.length ∧ (∀ p ∈ P, p.Perm i.1) ∧
      (∀ y ∈ i.2.1.zip P, ∀ q ∈ y.1, y.2.idxOf q.1 < y.2.idxOf q.2) ∧
      ∀ a ∈ i.1, a ≠ i.2.2 → (P.map fun p => i.1.length - 1 - p.idxOf a).sum <
        (P.map fun p => i.1.length - 1 - p.idxOf i.2.2).sum := by
  simp only [check, Bool.and_eq_true, instanceOK_iff, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, extendsPairs]
  refine and_congr_right fun hw => and_congr_right fun _ => ?_
  rw [show (∀ p ∈ P, isRanking i.1 p = true) ↔ ∀ p ∈ P, p.Perm i.1 from
    forall₂_congr fun p _ => isRanking_iff hw.1]
  refine and_congr_right fun hP => and_congr ?_ ?_
  · refine forall₂_congr fun y hy => forall₂_congr fun q hq => ?_
    obtain ⟨h₁, h₂⟩ := List.of_mem_zip hy
    have hp := hP _ h₂
    have hq' := hw.2.2.1 _ h₁ q hq
    exact before_iff (hp.nodup_iff.mpr hw.1) (hp.mem_iff.mpr hq'.1) (hp.mem_iff.mpr hq'.2)
  · refine forall₂_congr fun a ha => ?_
    rw [score_eq hw.1 hP ha, score_eq hw.1 hP hw.2.1, or_iff_not_imp_left]

private theorem sound {i : PossibleWinnerBordaInstance} {P : Ballots} (h : check (i, P) = true) :
    WellFormed i ∧ PossibleWinnerBordaFeasible i := by
  obtain ⟨hw, hl, hP, hv, hwin⟩ := check_iff.mp h
  have hlt (v : Voter i) : v.val < P.length := v.isLt.trans_eq hl.symm
  have hs (a : ℕ) : bordaScore i (fun v => P[v.val]'(hlt v)) a =
      (P.map fun p => i.1.length - 1 - p.idxOf a).sum := by
    rw [bordaScore, ← Fin.sum_univ_fun_getElem]
    exact Fintype.sum_equiv (finCongr hl.symm) _ _ fun _ => rfl
  refine ⟨hw, fun v => P[v.val]'(hlt v), fun v => hP _ (List.getElem_mem _), fun v a b hab => ?_,
    fun a ha hac => ?_⟩
  · refine hv (i.2.1[v.val], P[v.val]'(hlt v)) ?_ (a, b) hab
    rw [← List.getElem_zip (h := by simp [hl])]
    exact List.getElem_mem _
  · rw [hs, hs]
    exact hwin a ha hac

private theorem complete {i : PossibleWinnerBordaInstance} (hw : WellFormed i)
    (h : PossibleWinnerBordaFeasible i) : ∃ P : Ballots, check (i, P) = true := by
  obtain ⟨P, hP, hv, hwin⟩ := h
  have hs (a : ℕ) : ((List.ofFn P).map fun p => i.1.length - 1 - p.idxOf a).sum =
      bordaScore i P a := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  refine ⟨List.ofFn P, check_iff.mpr ⟨hw, List.length_ofFn, fun p hp => ?_, fun y hy q hq => ?_,
    fun a ha hac => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact hP v
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj' : j < i.2.1.length := by simp at hj; omega
    rw [List.getElem_zip] at hq ⊢
    simp only [List.getElem_ofFn] at hq ⊢
    exact hv ⟨j, hj'⟩ q.1 q.2 hq
  · rw [hs, hs]
    exact hwin a ha hac

private theorem length_ballots_le {x : List Bool} {i : PossibleWinnerBordaInstance} {P : Ballots}
    (hx : bitDecode x = some i) (h : check (i, P) = true) :
    (bitEncode P).length ≤ x.length * (6 * x.length + 1) := by
  obtain ⟨-, hl, hP, -⟩ := check_iff.mp h
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  have hC := decoded_list_nat_encode_length_le hp
  have hO : i.2.1.length ≤ r.length := decoded_fst_list_length_le hr
  rw [PolyRaw.encode_list, List.length_flatten]
  refine (List.sum_le_length_nsmul _ (6 * (delimit p ++ r).length + 1) fun k hk => ?_).trans ?_
  · simp only [List.mem_map] at hk
    obtain ⟨_, ⟨_, ⟨l, hlP, rfl⟩, rfl⟩, rfl⟩ := hk
    have he : (bitEncode l).length = (bitEncode i.1).length := by
      rw [PolyRaw.encode_list, PolyRaw.encode_list]
      exact (((hP l hlP).map bitEncode).map delimit).flatten.length_eq
    simp only [length_delimit, List.length_append, he]
    omega
  · simp only [List.length_map, smul_eq_mul, hl]
    refine Nat.mul_le_mul_right _ ?_
    simp only [List.length_append]
    omega

/-! ### The verifier -/

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PossibleWinnerBordaInstance × Ballots) (delimit q.1 ++ q.2)).elim false check

private theorem verify_iff {x w : List Bool} : verify (x, w) = true ↔
    ∃ i P, bitDecode x = some i ∧ bitDecode w = some P ∧ check (i, P) = true := by
  rw [verify, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases hx : bitDecode (α := PossibleWinnerBordaInstance) x with
  | none => simp [hx]
  | some i => cases hw : bitDecode (α := Ballots) w <;> simp [hx, hw]

private theorem polyVerify : IsPolyTime verify := by
  have h : PolyRaw fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    PolyRaw.append (fst.comp (PolyRaw.of_bits StreamScan.polyDelimit)) snd
  have c := polyCanonical_nat
  have d := FrameLoop.polyDecodable_nat
  have cs := polyCanonical_list c
  have ds := FrameLoop.polyDecodable_list d
  exact h.isPolyTime.comp (PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_prod cs (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod c c))) c))
      (polyCanonical_list cs))
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_prod ds (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod d d))) d))
      (FrameLoop.polyDecodable_list ds)) polyCheck false)

/-- **POSSIBLE WINNER for Borda belongs to NP.** The decision problem `possibleWinnerBordaDec`
belongs to `MetaMathlibExt.ComplexityTheory.NP`: a yes-instance has a certificate of polynomially
bounded length, which lists one ranking of the alternatives for each voter and is checked in
polynomial time. This is derived here. -/
public theorem possibleWinnerBorda_mem_NP :
    possibleWinnerBordaDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 6 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  constructor
  · intro h
    unfold possibleWinnerBordaDec at h
    split at h
    · rename_i i hi
      rw [decide_eq_true_eq] at h
      obtain ⟨P, hP⟩ := complete h.1 h.2
      exact ⟨bitEncode P, length_ballots_le hi hP,
        verify_iff.mpr ⟨i, P, hi, bitDecode_bitEncode P, hP⟩⟩
    · contradiction
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, P, hi, -, hP⟩ := verify_iff.mp hw
    simp only [possibleWinnerBordaDec, hi, decide_eq_true_eq]
    exact sound hP

end MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

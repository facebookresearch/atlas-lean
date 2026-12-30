/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LobbyingInMultipleReferendaDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to lobbying in multiple referenda
-/

namespace MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding

private abbrev Pairs := List (ℕ × ℕ)

private def ballot (n r : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (3 * n < r) || decide (r = e.1) || decide (r = e.2)

private def poll (n : ℕ) (ps : Pairs) : LobbyingInMultipleReferendaInstance :=
  ((List.range (4 * n + 1)).map fun r => ps.map (ballot n r), ps.map fun _ => true, n)

private def triangle (v : ℕ) : Pairs :=
  [(3 * v, 3 * v + 1), (3 * v, 3 * v + 2), (3 * v + 1, 3 * v + 2)]

private def matching (e : ℕ × ℕ) : Pairs :=
  [(3 * e.1, 3 * e.2), (3 * e.1 + 1, 3 * e.2 + 1), (3 * e.1 + 2, 3 * e.2 + 2)]

private def conflicts (n : ℕ) (es : Pairs) : Pairs :=
  (List.range n).flatMap triangle ++ es.flatMap matching

private def election (n : ℕ) (es : Pairs) :=
  poll n ((3 * n, 3 * n) :: conflicts n es)

private def selection (n : ℕ) (ps : Pairs) : Prop :=
  ∃ S : Finset ℕ, S.card = n ∧ (∀ r ∈ S, r < 3 * n) ∧ ∀ e ∈ ps, e.1 ∈ S → e.2 ∉ S

private theorem feasible_iff (i : LobbyingInMultipleReferendaInstance) :
    LobbyingInMultipleReferendaFeasible i ↔
      ∃ S : Finset (Voter i), S.card = i.2.2 ∧ ∀ j : Issue i, i.1.length <
        2 * (Finset.univ.filter fun r => r ∈ S ∨ vote i r j = target i j).card := by
  constructor
  · rintro ⟨S, hc, F, hF, h⟩
    refine ⟨S, hc, fun j => (h j).trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, or_iff_not_imp_left.mpr fun hn => ?_⟩
    rw [← hF r hn j]
    exact (Finset.mem_filter.mp hr).2
  · rintro ⟨S, hc, h⟩
    refine ⟨S, hc, fun r j => if r ∈ S then target i j else vote i r j,
      fun r hr j => ite_eq_right hr, fun j => ?_⟩
    refine (h j).trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    split
    · rfl
    · rename_i hn
      exact (Finset.mem_filter.mp hr).2.resolve_left hn

private def padding (n : ℕ) := Finset.Ico (3 * n + 1) (4 * n + 1)

private def supporters (n : ℕ) (S : Finset ℕ) (e : ℕ × ℕ) :=
  insert e.1 (insert e.2 (S ∪ padding n))

private theorem tally {n : ℕ} {ps : Pairs} (S : Finset (Voter (poll n ps)))
    (j : Issue (poll n ps)) (e : ℕ × ℕ) (hj : ps[j.val]? = some e)
    (he : e.1 ≤ 3 * n ∧ e.2 ≤ 3 * n) :
    (Finset.univ.filter fun r => r ∈ S ∨ vote (poll n ps) r j = target (poll n ps) j).card =
      (supporters n (S.image Fin.val) e).card := by
  have len : (poll n ps).1.length = 4 * n + 1 := by simp [poll]
  have entry (r : Voter (poll n ps)) : vote (poll n ps) r j = target (poll n ps) j ↔
      3 * n < r.val ∨ r.val = e.1 ∨ r.val = e.2 := by
    unfold vote target
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [poll, List.getD, hj, ballot, or_assoc]
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, entry,
    supporters, Finset.mem_insert, Finset.mem_union, padding, Finset.mem_Ico]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with h | h | h | h
    · exact .inr (.inr (.inl ⟨_, h, rfl⟩))
    · exact .inr (.inr (.inr ⟨h, r.isLt.trans_le len.le⟩))
    · exact .inl h
    · exact .inr (.inl h)
  · rintro (ha | ha | ⟨r, hr, rfl⟩ | ha)
    · exact ⟨⟨a, by omega⟩, .inr (.inr (.inl ha)), rfl⟩
    · exact ⟨⟨a, by omega⟩, .inr (.inr (.inr ha)), rfl⟩
    · exact ⟨r, .inl hr, rfl⟩
    · exact ⟨⟨a, by omega⟩, .inr (.inl ha.1), rfl⟩

private theorem poll_iff (n : ℕ) (ps : Pairs)
    (hp : ∀ e ∈ ps, e.1 < 3 * n ∧ e.2 < 3 * n) :
    LobbyingInMultipleReferendaFeasible (poll n ((3 * n, 3 * n) :: ps)) ↔ selection n ps := by
  let qs := (3 * n, 3 * n) :: ps
  have len : (poll n qs).1.length = 4 * n + 1 := by simp [poll]
  have size : (poll n qs).2.1.length = qs.length := List.length_map _
  have bound (e) (he : e ∈ qs) : e.1 ≤ 3 * n ∧ e.2 ≤ 3 * n := by
    rcases List.mem_cons.mp he with rfl | hm
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨(hp _ hm).1.le, (hp _ hm).2.le⟩
  have pad : (padding n).card = n := by rw [padding, Nat.card_Ico]; omega
  rw [feasible_iff]
  constructor
  · rintro ⟨A, hc, h⟩
    let S := A.image Fin.val
    have hs : S.card = n := (Finset.card_image_of_injective A Fin.val_injective).trans hc
    have win (e) (he : e ∈ qs) : 4 * n + 1 < 2 * (supporters n S e).card := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      let k : Issue (poll n qs) := ⟨j, by rwa [size]⟩
      have ht := tally A k _ (List.getElem?_eq_getElem hj) (bound _ (List.getElem_mem hj))
      rw [← len, ← ht]
      exact h k
    have hguard := win (3 * n, 3 * n) List.mem_cons_self
    simp only [supporters, Finset.insert_idem] at hguard
    have hu := Finset.card_union_le S (padding n)
    have ht := Finset.card_insert_le (3 * n) (S ∪ padding n)
    have hd : Disjoint S (padding n) := Finset.card_union_eq_card_add_card.mp (by omega)
    refine ⟨S, hs, ?_, ?_⟩
    · intro r hr
      have hr' : r < 4 * n + 1 := by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
        exact len ▸ v.isLt
      have hn := Finset.disjoint_left.mp hd hr
      rw [padding, Finset.mem_Ico] at hn
      by_contra! hle
      obtain rfl : r = 3 * n := by omega
      rw [Finset.card_insert_of_mem (Finset.mem_union_left _ hr)] at hguard
      omega
    · intro e he ha hb
      have hw := win e (List.mem_cons_of_mem _ he)
      rw [supporters, Finset.insert_eq_of_mem (Finset.mem_union_left _ hb),
        Finset.insert_eq_of_mem (Finset.mem_union_left _ ha)] at hw
      omega
  · rintro ⟨S, hc, hs, h⟩
    have hd : Disjoint S (padding n) := by
      rw [Finset.disjoint_left]
      intro a ha hpad
      have := hs a ha
      rw [padding, Finset.mem_Ico] at hpad
      omega
    have hu := Finset.card_union_of_disjoint hd
    have hm (r) (hr : r ∈ S) : r < (poll n qs).1.length := by
      rw [len]; have := hs r hr; omega
    refine ⟨S.attachFin hm, (Finset.card_attachFin S hm).trans hc, fun j => ?_⟩
    have hj : j.val < qs.length := size ▸ j.isLt
    have he := List.getElem_mem hj
    rw [tally _ j _ (List.getElem?_eq_getElem hj) (bound _ he),
      Finset.image_val_attachFin, len]
    have miss (a) (ha : a ≤ 3 * n) (hn : a ∉ S) : a ∉ S ∪ padding n := by
      simp only [Finset.mem_union, hn, false_or, padding, Finset.mem_Ico]; omega
    generalize qs[j.val] = e at he ⊢
    rcases List.mem_cons.mp he with rfl | he
    · have hn : 3 * n ∉ S := fun h => (lt_irrefl _ (hs _ h))
      rw [supporters, Finset.insert_idem, Finset.card_insert_of_notMem (miss _ le_rfl hn)]
      omega
    · obtain ⟨ha, hb⟩ := hp e he
      rw [supporters]
      by_cases hy : e.2 ∈ S
      · have hx : e.1 ∉ S := fun hx => h e he hx hy
        rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ hy),
          Finset.card_insert_of_notMem (miss _ ha.le hx)]
        omega
      · have hsub := Finset.card_le_card (Finset.subset_insert e.1 (insert e.2 (S ∪ padding n)))
        rw [Finset.card_insert_of_notMem (miss _ hb.le hy)] at hsub
        omega

private theorem mem_conflicts {n a b : ℕ} {es : Pairs} :
    (a, b) ∈ conflicts n es ↔
      (a / 3 < n ∧ a / 3 = b / 3 ∧ a < b) ∨
      ((a / 3, b / 3) ∈ es ∧ a % 3 = b % 3) := by
  have tri (v : ℕ) : (a, b) ∈ triangle v ↔ a / 3 = v ∧ b / 3 = v ∧ a < b := by
    simp [triangle]; omega
  have edge (e : ℕ × ℕ) : (a, b) ∈ matching e ↔ (a / 3, b / 3) = e ∧ a % 3 = b % 3 := by
    simp [matching, Prod.ext_iff]; omega
  simp only [conflicts, List.mem_append, List.mem_flatMap, List.mem_range, tri, edge]
  constructor
  · rintro (⟨v, hv, ha, hb, hab⟩ | ⟨e, he, rfl, h⟩)
    · left; omega
    · exact Or.inr ⟨he, h⟩
  · rintro (⟨hn, h, hab⟩ | ⟨he, h⟩)
    · exact Or.inl ⟨_, hn, rfl, h.symm, hab⟩
    · exact Or.inr ⟨_, he, rfl, h⟩

private theorem conflicts_valid {n : ℕ} {es : Pairs}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ e ∈ conflicts n es, e.1 < 3 * n ∧ e.2 < 3 * n := by
  rintro ⟨a, b⟩ h
  rcases mem_conflicts.mp h with h | ⟨he, _⟩
  · dsimp; omega
  · have := hb _ he
    dsimp at this ⊢
    omega

private theorem selection_iff {n : ℕ} {es : Pairs}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    selection n (conflicts n es) ↔ ∃ f, ColProper f es := by
  constructor
  · rintro ⟨S, hc, hs, h⟩
    have hinj : Set.InjOn (· / 3) (S : Set ℕ) := by
      intro a ha b hb' heq
      have ha' := hs a ha
      dsimp at heq
      rcases lt_trichotomy a b with hab | hab | hab
      · exact (h (a, b) (mem_conflicts.mpr (.inl ⟨by omega, heq, hab⟩)) ha hb').elim
      · exact hab
      · exact (h (b, a) (mem_conflicts.mpr (.inl ⟨by omega, heq.symm, hab⟩)) hb' ha).elim
    have hall : S.image (· / 3) = Finset.range n := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        have := hs a ha
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injOn hinj, hc, Finset.card_range]
    have pick (v : ℕ) (hv : v < n) : ∃ a ∈ S, a / 3 = v :=
      Finset.mem_image.mp (hall.symm ▸ Finset.mem_range.mpr hv : v ∈ S.image (· / 3))
    choose! g hmem hdiv using pick
    refine ⟨fun v => ⟨g v % 3, by omega⟩, fun e he heq => ?_⟩
    obtain ⟨hu, hv⟩ := hb e he
    apply h (g e.1, g e.2) _ (hmem _ hu) (hmem _ hv)
    exact mem_conflicts.mpr (.inr ⟨by rwa [hdiv _ hu, hdiv _ hv], congrArg Fin.val heq⟩)
  · rintro ⟨f, hf⟩
    let g (v : ℕ) := 3 * v + (f v).val
    have div (v : ℕ) : g v / 3 = v := by unfold g; omega
    have rem (v : ℕ) : g v % 3 = (f v).val := by unfold g; omega
    refine ⟨(Finset.range n).image g, ?_, ?_, ?_⟩
    · have hinj : Function.Injective g := fun a b h => by rw [← div a, h, div]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    · intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      have := Finset.mem_range.mp hv
      unfold g; omega
    · rintro ⟨a, b⟩ hab ha hb'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (show a ∈ _ from ha)
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (show b ∈ _ from hb')
      rw [mem_conflicts, div, div, rem, rem] at hab
      rcases hab with ⟨_, rfl, hlt⟩ | ⟨he, heq⟩
      · exact lt_irrefl _ hlt
      · exact hf _ he (Fin.ext heq)

private abbrev Input := List Bool × GraphColoring.GraphColoringInstance

private def build (p : Input) := election (3 * p.1.length) p.2.2.1

private theorem polyTriangle : PolyRaw triangle := by
  have ht : PolyRaw fun x : ℕ => 3 * x := (PolyRaw.const 3).natMul PolyRaw.id
  have hu := ht.comp PolyRaw.succ
  have hv := hu.comp PolyRaw.succ
  exact (ht.pair hu).cons ((ht.pair hv).cons (hu.pair hv).singleton)

private theorem polyMatching : PolyRaw matching := by
  have hu : PolyRaw fun e : ℕ × ℕ => 3 * e.1 := (PolyRaw.const 3).natMul PolyRaw.fst
  have hv : PolyRaw fun e : ℕ × ℕ => 3 * e.2 := (PolyRaw.const 3).natMul PolyRaw.snd
  have hu' := hu.comp PolyRaw.succ
  have hv' := hv.comp PolyRaw.succ
  exact (hu.pair hv).cons ((hu'.pair hv').cons
    ((hu'.comp PolyRaw.succ).pair (hv'.comp PolyRaw.succ)).singleton)

private theorem polyBuild : PolyRaw build := by
  have hn : PolyRaw fun p : Input => 3 * p.1.length :=
    (PolyRaw.const 3).natMul (PolyRaw.fst.comp PolyRaw.length)
  have bound (p : Input) : 3 * p.1.length ≤ (bitEncode p).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit, FrameLoop.length_bitEncode_bits]
    omega
  have hv := hn.range Polynomial.X (by simpa using bound)
  have hr := (((PolyRaw.const 4).natMul hn).comp PolyRaw.succ).range
    (Polynomial.C 4 * Polynomial.X + 1) (by intro p; simp; have := bound p; omega)
  have he : PolyRaw fun p : Input => p.2.2.1 := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have ht := (PolyRaw.const 3).natMul hn
  have hp : PolyRaw fun p : Input => (3 * (3 * p.1.length), 3 * (3 * p.1.length)) ::
      conflicts (3 * p.1.length) p.2.2.1 :=
    (ht.pair ht).cons ((hv.listFlatMap (f := fun _ => triangle)
      (PolyRaw.snd.comp polyTriangle)).append (he.listFlatMap (f := fun _ => matching)
        (PolyRaw.snd.comp polyMatching)))
  refine PolyRaw.pair (hr.listMap (f := fun p r =>
    ((3 * (3 * p.1.length), 3 * (3 * p.1.length)) :: conflicts (3 * p.1.length) p.2.2.1).map
      (ballot (3 * p.1.length) r)) ?_) ((hp.listMap (f := fun _ _ => true)
        (PolyRaw.const true)).pair hn)
  refine (PolyRaw.fst.comp hp).listMap (f := fun q => ballot (3 * q.1.1.length) q.2) ?_
  have hrow : PolyRaw fun q : (Input × ℕ) × (ℕ × ℕ) => q.1.2 := PolyRaw.fst.comp PolyRaw.snd
  exact PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or
    ((((PolyRaw.fst.comp PolyRaw.fst).comp ht).pair hrow).comp PolyRaw.natLt)
    ((hrow.pair (PolyRaw.snd.comp PolyRaw.fst)).comp PolyRaw.natEq))
    ((hrow.pair (PolyRaw.snd.comp PolyRaw.snd)).comp PolyRaw.natEq)

private theorem correct (n : ℕ) (es : Pairs)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = lobbyingInMultipleReferendaDec
      (bitEncode (build (encodeE n es, GraphColoring.Hardness.target n es))) := by
  let N := 3 * (encodeE n es).length
  let gs := GraphColoring.Hardness.gad n es
  have small : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih => simp [edgeBits] at ih ⊢; omega
  have hN : n + 3 * es.length < N := by simp [N, encodeE_eq]; omega
  have he : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hg : ∀ e ∈ gs, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e h
    obtain ⟨_, hu, hv, hne, _⟩ := (GraphColoring.Hardness.gad_good n es n le_rfl he).2 e h
    exact ⟨hu, hv, hne⟩
  have hg' : ∀ e ∈ gs, e.1 < N ∧ e.2 < N := fun e h =>
    ⟨(hg e h).1.trans hN, (hg e h).2.1.trans hN⟩
  have hw : WellFormed (election N gs) := by
    simp [WellFormed, election, poll]; omega
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right he,
    ← GraphColoring.Hardness.colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) gs).Colorable 3 ↔
    lobbyingInMultipleReferendaDec (bitEncode (election N gs)) = true
  simp only [colorable_iff_exists_colProper hg, lobbyingInMultipleReferendaDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  rw [election, poll_iff N _ (conflicts_valid hg'), selection_iff hg']

/-- **SAT reduces to LOBBYING IN MULTIPLE REFERENDA.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Christian, Fellows, Rosamond, and Slinko (2007); Erdélyi,
Fernau, Goldsmith, Mattei, Raible, and Rothe (arXiv:0906.4431). -/
public theorem satDec_polyManyOneRed_lobbyingInMultipleReferenda :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lobbyingInMultipleReferendaDec := by
  obtain ⟨g, hg, he⟩ := polyBuild
  have ht := FrameLoop.polyPack (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
    (α := List Bool)) GraphColoring.Transducer.isPolyTime_convF
  refine ⟨_, (isPolyTime_reduceCol.comp ht).comp hg, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  simp only [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx,
    GraphColoring.Hardness.convF_encodeE]
  rw [← PolyRaw.encode_pair, he]
  exact correct n es hb

end MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda

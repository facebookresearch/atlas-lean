/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Nat

/-!
# CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with B = 31 belongs to NP

Both the number of variables and the memory bound are binary. Instead of listing all
variables or all bytes, give a table of locations for the instructions and their targets,
plus a list of reserved second bytes. A count guarantees that the unmentioned variables
fit: first inject *all* objects into the nonreserved bytes, then permute those bytes to
agree with the table. The table needs no sorting: starting at index zero, every instruction
except the last must have a successor in the table.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le)
open CodeGenerationUnfixedVariableLocations (targetLocation)

private abbrev Input := CodeGenerationUnfixedVariableLocationsFixedBoundInstance
private abbrev Object (i : Input) := Fin i.2.1.length ⊕ Fin i.1
private abbrev Key := ℕ × ℕ
-- Key, address, and address plus the span bound.
private abbrev Row := Key × ℕ × ℕ
-- Counts n, k, n + m, n + m + k, then the location table and the k reserved bytes.
private abbrev Cert := (ℕ × ℕ × ℕ × ℕ) × List Row × List ℕ

private def key {i : Input} : Object i → Key
  | .inl x => (0, x.val)
  | .inr v => (1, v.val)

private theorem key_inj {i : Input} : Function.Injective (key (i := i)) := by
  rintro (x | v) (y | w) <;> simp [key, Fin.val_inj]

private def Valid (m n M : ℕ) (g : List Key) : Prop :=
  0 < M ∧ ∀ e ∈ g, (e.1 = 0 ∧ e.2 < n) ∨ (e.1 = 1 ∧ e.2 < m)

private def Compatible (r s : Row) : Prop :=
  (r.1 = s.1 ↔ r.2.1 = s.2.1) ∧
    (r.1.1 = 0 → s.1.1 = 0 → r.1.2 < s.1.2 → r.2.1 < s.2.1)

private def Step (n : ℕ) (g : List Key) (T : List Row) (L : List ℕ) (r : Row) : Prop :=
  r.1.2 < n ∧
  (r.1.2 + 1 = n ∨ ∃ s ∈ T, s.1.1 = 0 ∧ r.1.2 + 1 = s.1.2) ∧
  ∃ s ∈ T, s.1 = g.getD r.1.2 (0, 0) ∧
    ((r.2.1 < s.2.2 ∧ s.2.1 < r.2.2) ∨ ∃ b ∈ L, r.2.1 + 1 = b)

private def Table (n M : ℕ) (g : List Key) (T : List Row) (L : List ℕ) : Prop :=
  (n = 0 ∨ ∃ r ∈ T, r.1 = (0, 0)) ∧ (∀ b ∈ L, b ≤ M) ∧
  ∀ r ∈ T, (1 ≤ r.2.1 ∧ r.2.1 ≤ M ∧ r.2.1 + 31 = r.2.2) ∧
    (∀ b ∈ L, ¬r.2.1 = b) ∧ (∀ s ∈ T, Compatible r s) ∧
    (r.1.1 = 0 → Step n g T L r)

private def Check (i : Input) (c : Cert) : Prop :=
  i.2.1.length = c.1.1 ∧ c.2.2.length = c.1.2.1 ∧
  c.1.1 + i.1 = c.1.2.2.1 ∧ c.1.2.2.1 + c.1.2.1 = c.1.2.2.2 ∧ c.1.2.2.2 ≤ i.2.2 ∧
  Valid i.1 c.1.1 i.2.2 i.2.1 ∧ Table c.1.1 i.2.2 i.2.1 c.2.1 c.2.2

private theorem target_exists {i : Input} (hw : WellFormed i) (x : Fin i.2.1.length) :
    ∃ u : Object i, key u = i.2.1.getD x.val (0, 0) ∧
      ∀ f : Object i → ℕ, targetLocation (i.1, i.2.1, 31, i.2.2) f x = f u := by
  rw [List.getD_eq_getElem _ _ x.isLt]
  have h := hw.1 i.2.1[x.val] (List.getElem_mem x.isLt)
  change (i.2.1[x.val].1 = 0 ∧ i.2.1[x.val].2 < i.2.1.length) ∨
    (i.2.1[x.val].1 = 1 ∧ i.2.1[x.val].2 < i.1) at h
  rcases h with ⟨ht, hj⟩ | ⟨ht, hj⟩
  · refine ⟨.inl ⟨_, hj⟩, Prod.ext ht.symm rfl, fun f => ?_⟩
    simp [targetLocation, ht, hj]
  · refine ⟨.inr ⟨_, hj⟩, Prod.ext ht.symm rfl, fun f => ?_⟩
    simp [targetLocation, ht, hj]

private theorem covered {n M : ℕ} {g : List Key} {T : List Row} {L : List ℕ}
    (h : Table n M g T L) (j : ℕ) (hj : j < n) : ∃ r ∈ T, r.1 = (0, j) := by
  induction j with
  | zero => exact h.1.resolve_left (by omega)
  | succ j ih =>
    obtain ⟨r, hr, he⟩ := ih (by omega)
    have hs := (h.2.2 r hr).2.2.2 (congrArg Prod.fst he)
    have hh := hs.2.1
    rw [he] at hh
    obtain ⟨s, hs', ht, hj'⟩ := hh.resolve_left (by dsimp; omega)
    exact ⟨s, hs', Prod.ext ht hj'.symm⟩

private def bytes (M : ℕ) := Finset.Icc 1 M

private theorem card_bytes (M : ℕ) : (bytes M).card = M := by
  simp [bytes, Nat.card_Icc]

/-- Fill in the missing objects without using reserved bytes or moving listed objects. -/
private theorem extend_table {i : Input} {T : List Row} {L : List ℕ}
    (h : Table i.2.1.length i.2.2 i.2.1 T L) (hc : i.2.1.length + i.1 + L.length ≤ i.2.2) :
    ∃ f : Object i → ℕ, (∀ u, 1 ≤ f u ∧ f u ≤ i.2.2) ∧ Function.Injective f ∧
      (∀ u, f u ∉ L) ∧ ∀ u r, r ∈ T → r.1 = key u → f u = r.2.1 := by
  classical
  let B := bytes i.2.2 \ L.toFinset
  have hb : Fintype.card (Object i) ≤ B.card := by
    have hd := Finset.le_card_sdiff L.toFinset (bytes i.2.2)
    rw [card_bytes] at hd
    simp only [Object, Fintype.card_sum, Fintype.card_fin]
    exact le_trans (by have := L.toFinset_card_le; omega) hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Object i) ≤ Fintype.card B by simpa using hb)
  let D := {u : Object i // ∃ r ∈ T, r.1 = key u}
  have hh (u : D) : ∃ r ∈ T, r.1 = key u.val := u.property
  choose R hR hk using hh
  have hr (u : D) : (R u).2.1 ∈ B := by
    obtain ⟨⟨ha, hb', -⟩, hn, -⟩ := h.2.2 _ (hR u)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hb'⟩,
      fun hm => hn _ (List.mem_toFinset.mp hm) rfl⟩
  let a : D → B := fun u => ⟨_, hr u⟩
  have ha : Function.Injective a := by
    intro u v huv
    have he := ((h.2.2 _ (hR u)).2.2.1 _ (hR v)).1.mpr (congrArg Subtype.val huv)
    exact Subtype.ext (key_inj ((hk u).symm.trans (he.trans (hk v))))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun u : D => e u.val) a
    (e.injective.comp Subtype.val_injective) ha
  refine ⟨fun u => (σ (e u)).val, fun u => Finset.mem_Icc.mp
    (Finset.mem_sdiff.mp (σ (e u)).property).1,
    Subtype.val_injective.comp (σ.injective.comp e.injective),
    fun u hu => (Finset.mem_sdiff.mp (σ (e u)).property).2 (List.mem_toFinset.mpr hu), ?_⟩
  intro u r hr' he
  let v : D := ⟨u, r, hr', he⟩
  exact (congrArg Subtype.val (hσ v)).trans
    (((h.2.2 _ (hR v)).2.2.1 r hr').1.mp ((hk v).trans he.symm))

private theorem check_sound {i : Input} {c : Cert} (h : Check i c) :
    WellFormed i ∧ CodeGenerationUnfixedVariableLocationsFixedBoundFeasible i := by
  obtain ⟨⟨n, k, a, b⟩, T, L⟩ := c
  dsimp only [Check] at h
  obtain ⟨rfl, rfl, rfl, rfl, hc, ⟨hM, hg⟩, ht⟩ := h
  have hw : WellFormed i := ⟨hg, Nat.zero_lt_succ 30, hM⟩
  obtain ⟨f, hb, hi, hL, hT⟩ := extend_table (i := i) ht hc
  dsimp only [CodeGenerationUnfixedVariableLocationsFixedBoundFeasible,
    CodeGenerationUnfixedVariableLocations.CodeGenerationUnfixedVariableLocationsFeasible,
    withBound]
  refine ⟨hw, f, hb, hi, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨r, hr, he⟩ := covered ht x.val x.isLt
    obtain ⟨s, hs, hd⟩ := covered ht y.val y.isLt
    rw [hT (.inl x) r hr he, hT (.inl y) s hs hd]
    apply ((ht.2.2 r hr).2.2.1 s hs).2 (congrArg Prod.fst he) (congrArg Prod.fst hd)
    rw [he, hd]
    exact hxy
  · intro x
    obtain ⟨r, hr, he⟩ := covered ht x.val x.isLt
    obtain ⟨u, hu, hf⟩ := target_exists hw x
    obtain ⟨s, hs, hd, hcase⟩ := ((ht.2.2 r hr).2.2.2 (congrArg Prod.fst he)).2.2
    rw [he] at hd
    rw [hf, hT (.inl x) r hr he, hT u s hs (hd.trans hu.symm)]
    rcases hcase with ⟨h₁, h₂⟩ | ⟨z, hz, hz'⟩
    · left
      have h₃ := (ht.2.2 r hr).1.2.2
      have h₄ := (ht.2.2 s hs).1.2.2
      change ((r.2.1 : ℤ) - s.2.1).natAbs < 31
      omega
    · right
      rw [hz']
      exact ⟨ht.2.1 _ hz, by rintro ⟨v, rfl⟩; exact hL v hz⟩

private def row {i : Input} (f : Object i → ℕ) (u : Object i) : Row :=
  (key u, f u, f u + 31)

private theorem check_complete {i : Input} (hw : WellFormed i)
    (hf : CodeGenerationUnfixedVariableLocationsFixedBoundFeasible i) :
    ∃ c : Cert, Check i c ∧ c.2.1.length ≤ 2 * i.2.1.length ∧ c.2.2.length ≤ i.2.1.length ∧
      ∀ r ∈ c.2.1, r.1.1 ≤ i.2.2 ∧ r.1.2 ≤ i.2.2 := by
  classical
  dsimp only [CodeGenerationUnfixedVariableLocationsFixedBoundFeasible,
    CodeGenerationUnfixedVariableLocations.CodeGenerationUnfixedVariableLocationsFeasible,
    withBound] at hf
  obtain ⟨f, hb, hi, hmono, hspan⟩ := hf
  change Object i → ℕ at f
  change ∀ u, 1 ≤ f u ∧ f u ≤ i.2.2 at hb
  choose t ht hloc using target_exists hw
  let U : List (Object i) := List.ofFn Sum.inl ++ List.ofFn t
  let T := U.map (row f)
  have hI (x : Fin i.2.1.length) : row f (.inl x) ∈ T :=
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_ofFn.mpr ⟨x, rfl⟩))
  have htarget (x : Fin i.2.1.length) : row f (t x) ∈ T :=
    List.mem_map_of_mem (List.mem_append_right _ (List.mem_ofFn.mpr ⟨x, rfl⟩))
  -- Reserve just those successor addresses that are in memory and vacant.
  let S := (Finset.univ.image fun x : Fin i.2.1.length => f (.inl x) + 1).filter
    fun b => b ≤ i.2.2 ∧ b ∉ Set.range f
  have hS (b : ℕ) (h : b ∈ S) : b ≤ i.2.2 ∧ b ∉ Set.range f := (Finset.mem_filter.mp h).2
  have hdis : Disjoint (Finset.univ.image f) S := by
    refine Finset.disjoint_left.mpr fun b hb' hs => ?_
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hb'
    exact (hS _ hs).2 ⟨u, rfl⟩
  have hsub : Finset.univ.image f ∪ S ⊆ bytes i.2.2 := by
    intro b h
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h
      exact hb u
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact ⟨by omega, (hS _ h).1⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hi,
    Finset.card_univ, card_bytes] at hcount
  simp only [Fintype.card_sum, Fintype.card_fin] at hcount
  have hlen : S.card ≤ i.2.1.length := by
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  have hM : 0 < i.2.2 := hw.2.2
  refine ⟨((i.2.1.length, S.card, i.2.1.length + i.1, i.2.1.length + i.1 + S.card),
    T, S.toList), ⟨rfl, Finset.length_toList _, rfl, rfl, hcount, ⟨hM, hw.1⟩, ?_⟩,
    by simp [T, U, two_mul], by simpa using hlen, ?_⟩
  · refine ⟨?_, fun b h => (hS b (Finset.mem_toList.mp h)).1, ?_⟩
    · by_cases h : i.2.1.length = 0
      · exact Or.inl h
      · exact Or.inr ⟨_, hI ⟨0, Nat.pos_of_ne_zero h⟩, rfl⟩
    intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨⟨(hb u).1, (hb u).2, rfl⟩, fun b h he =>
      (hS b (Finset.mem_toList.mp h)).2 ⟨u, he⟩, ?_, ?_⟩
    · intro s hs
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
      refine ⟨key_inj.eq_iff.trans hi.eq_iff.symm, ?_⟩
      cases u with
      | inr v => simp [row, key]
      | inl x =>
        cases v with
        | inr w => simp [row, key]
        | inl y => exact fun _ _ h => hmono x y h
    · cases u with
      | inr v => simp [row, key]
      | inl x =>
        intro _
        refine ⟨x.isLt, ?_, _, htarget x, ht x, ?_⟩
        · by_cases h : x.val + 1 = i.2.1.length
          · exact Or.inl h
          · exact Or.inr ⟨_, hI ⟨x.val + 1, by omega⟩, rfl, rfl⟩
        · rcases hspan x with h | h
          · rw [hloc x f] at h
            change ((f (.inl x) : ℤ) - f (t x)).natAbs < 31 at h
            left
            change f (.inl x) < f (t x) + 31 ∧ f (t x) < f (.inl x) + 31
            omega
          · exact Or.inr ⟨_, Finset.mem_toList.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, h⟩), rfl⟩
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    cases u <;> simp only [row, key] <;> omega

/-! ### Polynomial tests on decoded data

Each test below works on every decodable payload, not just on the output of `bitEncode`.
The running-time proof also covers arbitrary malformed strings. For a bounded quantifier,
pass the whole context and one list element to the test of the body.
-/

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → bitDecode (F s) = some (f x)

private def Tests (P : α → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → (F s = true ↔ P x)

private theorem readsId : Reads (fun x : α => x) :=
  ⟨_, polyDecode polyEncode, fun _ _ h => h⟩

private theorem readsConst (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads fun x => (f x).1 := by
  obtain ⟨F, hf, he⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun s x hs => (decode_pair_fields (he s x hs)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads fun x => (f x).2 := by
  obtain ⟨F, hf, he⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun s x hs => (decode_pair_fields (he s x hs)).2⟩

private theorem Reads.up {f : α → β} (h : Reads f) : Reads fun x : α × γ => f x.1 := by
  obtain ⟨F, hf, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hf, fun _ _ hs => he _ _ (decode_pair_fields hs).1⟩

private theorem Reads.atD {f : α → List β} {j : α → ℕ} (h : Reads f) (hj : Reads j) (b : β) :
    Reads fun x => (f x).getD (j x) b := by
  obtain ⟨F, hf, he⟩ := h
  obtain ⟨J, hp, hj'⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hp hf) (polyFrameAt hp hf) (polyConst (bitEncode b)), ?_⟩
  intro s x hs
  have e : decodeNat (J s) = j x := Option.some.inj (hj' s x hs)
  dsimp only
  rw [frameLt_decode (he s x hs), ← e]
  by_cases hjx : decodeNat (J s) < (f x).length
  · simpa only [hjx, decide_true, ite_true, List.getD_eq_getElem _ _ hjx] using
      frameAt_decode (he s x hs) hjx
  · simp [hjx]

variable {P Q : α → Prop} {a b c : α → ℕ}

private theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ∧ Q x := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, h', e'⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.and h h', fun s x hs => ?_⟩
  rw [Bool.and_eq_true, e s x hs, e' s x hs]

private theorem Tests.not (hp : Tests P) : Tests fun x => ¬P x := by
  obtain ⟨_, h, e⟩ := hp
  refine ⟨_, polyNotB h, fun s x hs => ?_⟩
  simp [← e s x hs]

private theorem Tests.or (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ∨ Q x := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, h', e'⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.or h h', fun s x hs => ?_⟩
  rw [Bool.or_eq_true, e s x hs, e' s x hs]

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests fun x => P x → Q x := by
  simp only [imp_iff_not_or]
  exact hp.not.or hq

private theorem Tests.iff (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ↔ Q x := by
  simp only [iff_iff_implies_and_implies]
  exact (hp.imp hq).and (hq.imp hp)

private theorem Reads.eq (ha : Reads a) (hb : Reads b) : Tests fun x => a x = b x := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, h', e'⟩ := hb
  refine ⟨_, polyNatEq h h', fun s x hs => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (e s x hs), Option.some.inj (e' s x hs)]

private theorem Reads.keyEq {f g : α → Key} (hf : Reads f) (hg : Reads g) :
    Tests fun x => f x = g x := by
  simp only [Prod.ext_iff]
  exact (hf.fst.eq hg.fst).and (hf.snd.eq hg.snd)

private theorem Reads.lt (ha : Reads a) (hb : Reads b) : Tests fun x => a x < b x := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, h', e'⟩ := hb
  refine ⟨_, polyNatLt h h', fun s x hs => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (e s x hs), Option.some.inj (e' s x hs)]

private theorem Reads.le (ha : Reads a) (hb : Reads b) : Tests fun x => a x ≤ b x := by
  simpa only [not_lt] using (hb.lt ha).not

private theorem Reads.addEq (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests fun x => a x + b x = c x := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, h', e'⟩ := hb
  obtain ⟨_, h'', e''⟩ := hc
  refine ⟨_, polyNatAdd h h' h'', fun s x hs => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (e s x hs), Option.some.inj (e' s x hs),
    Option.some.inj (e'' s x hs)]

private theorem Reads.count {f : α → List β} (hf : Reads f) (ha : Reads a) :
    Tests fun x => (f x).length = a x := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, h', e'⟩ := ha
  refine ⟨_, polyFrameCountEq h' h, fun s x hs => ?_⟩
  rw [frameCountEq_decode (e s x hs), decide_eq_true_eq, Option.some.inj (e' s x hs)]

private theorem decode_pack {s t : Bits} {x : α} {y : β}
    (hs : bitDecode s = some x) (ht : bitDecode t = some y) :
    bitDecode (delimit s ++ t) = some (x, y) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [undelimit_delimit, hs, ht]

private theorem Reads.all {f : α → List β} {p : α → β → Prop} (hf : Reads f)
    (hp : Tests fun z : α × β => p z.1 z.2) : Tests fun x => ∀ y ∈ f x, p x y := by
  classical
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨R, hR, eR⟩ := hp
  let A := fun s t => R (delimit s ++ t)
  have hA : IsPolyTime fun s => A (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hR
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine ⟨_, polyAllF hA hid hF, fun s x hs => ?_⟩
  have he (t : Bits) (y : β) (ht : bitDecode t = some y) : A s t = decide (p x y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact eR _ _ (decode_pack hs ht)
  rw [allF_decode (eF s x hs) he]
  simp

private theorem Reads.ex {f : α → List β} {p : α → β → Prop} (hf : Reads f)
    (hp : Tests fun z : α × β => p z.1 z.2) : Tests fun x => ∃ y ∈ f x, p x y := by
  simpa only [not_forall, exists_prop, not_not] using
    (hf.all (p := fun x y => ¬p x y) hp.not).not

private theorem testsValid {m n M : α → ℕ} {g : α → List Key} (hm : Reads m) (hn : Reads n)
    (hM : Reads M) (hg : Reads g) : Tests fun x => Valid (m x) (n x) (M x) (g x) := by
  unfold Valid
  refine ((readsConst 0).lt hM).and (hg.all ?_)
  have e := (readsId (α := α × Key)).snd
  exact ((e.fst.eq (readsConst 0)).and (e.snd.lt hn.up)).or
    ((e.fst.eq (readsConst 1)).and (e.snd.lt hm.up))

private theorem testsCompatible {r s : α → Row} (hr : Reads r) (hs : Reads s) :
    Tests fun x => Compatible (r x) (s x) :=
  ((hr.fst.keyEq hs.fst).iff (hr.snd.fst.eq hs.snd.fst)).and
    ((hr.fst.fst.eq (readsConst 0)).imp ((hs.fst.fst.eq (readsConst 0)).imp
      ((hr.fst.snd.lt hs.fst.snd).imp (hr.snd.fst.lt hs.snd.fst))))

private theorem testsStep {n : α → ℕ} {g : α → List Key} {T : α → List Row} {L : α → List ℕ}
    {r : α → Row} (hn : Reads n) (hg : Reads g) (hT : Reads T) (hL : Reads L) (hr : Reads r) :
    Tests fun x => Step (n x) (g x) (T x) (L x) (r x) := by
  unfold Step
  have j := hr.fst.snd
  have s := (readsId (α := α × Row)).snd
  have u := hr.up (γ := Row)
  refine (j.lt hn).and (((j.addEq (readsConst 1) hn).or (hT.ex ?_)).and (hT.ex ?_))
  · exact (s.fst.fst.eq (readsConst 0)).and (j.up.addEq (readsConst 1) s.fst.snd)
  · refine (s.fst.keyEq (hg.atD j (0, 0)).up).and
      (((u.snd.fst.lt s.snd.snd).and (s.snd.fst.lt u.snd.snd)).or (hL.up.ex ?_))
    exact u.snd.fst.up.addEq (readsConst 1) readsId.snd

private theorem testsTable {n M : α → ℕ} {g : α → List Key} {T : α → List Row}
    {L : α → List ℕ} (hn : Reads n) (hM : Reads M) (hg : Reads g) (hT : Reads T) (hL : Reads L) :
    Tests fun x => Table (n x) (M x) (g x) (T x) (L x) := by
  unfold Table
  have r := (readsId (α := α × Row)).snd
  refine ((hn.eq (readsConst 0)).or (hT.ex ?_)).and ((hL.all ?_).and (hT.all ?_))
  · exact r.fst.keyEq (readsConst (0, 0))
  · exact (readsId (α := α × ℕ)).snd.le hM.up
  · have a := r.snd.fst
    refine (((readsConst 1).le a).and ((a.le hM.up).and (a.addEq (readsConst 31) r.snd.snd))).and
      ((hL.up.all ?_).and ((hT.up.all ?_).and ((r.fst.fst.eq (readsConst 0)).imp
        (testsStep hn.up hg.up hT.up hL.up r))))
    · exact (a.up.eq readsId.snd).not
    · exact testsCompatible r.up readsId.snd

private theorem testsCheck : Tests fun x : Input × Cert => Check x.1 x.2 := by
  have i := (readsId (α := Input × Cert)).fst
  have c := (readsId (α := Input × Cert)).snd
  have n := c.fst.fst
  have k := c.fst.snd.fst
  have a := c.fst.snd.snd.fst
  have b := c.fst.snd.snd.snd
  have g := i.snd.fst
  have M := i.snd.snd
  exact (g.count n).and ((c.snd.snd.count k).and ((n.addEq i.fst a).and
    ((a.addEq k b).and ((b.le M).and ((testsValid i.fst n M g).and
      (testsTable n M g c.snd.fst c.snd.snd))))))

end Tests

private theorem verifier_exists :
    ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  obtain ⟨R, hR, eR⟩ := testsCheck
  have d := polyDecodable_nat
  have p := polyDecodable_prod d d
  have di : PolyDecodable Input :=
    polyDecodable_prod d (polyDecodable_prod (polyDecodable_list p) d)
  have dc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_prod d (polyDecodable_prod d p))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod p p)) (polyDecodable_list d))
  let V : Bits × Bits → Bool := fun q => (bitDecode (α := Input) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && R (delimit q.1 ++ q.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (di _ hx) (dc _ hw))
      ((polyPack hx hw).comp hR)
    refine polyFromRaw h fun ⟨x, w⟩ => ?_
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  · cases hx : bitDecode (α := Input) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c => simp [V, hx, hw, eR _ _ (decode_pack hx hw)]

/-! ### Certificate size and membership -/

private theorem short_cert {x : Bits} {i : Input} (hx : bitDecode x = some i) {c : Cert}
    (h : Check i c) (hT : c.2.1.length ≤ 2 * i.2.1.length) (hL : c.2.2.length ≤ i.2.1.length)
    (hk : ∀ r ∈ c.2.1, r.1.1 ≤ i.2.2 ∧ r.1.2 ≤ i.2.2) :
    (bitEncode c).length ≤ 600 * (x.length + 1) ^ 2 := by
  have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hm : i.2.2.size ≤ x.length + 1 := by
    have hd := (decode_pair_fields (decode_pair_fields hx).2).2
    have hs := size_decodeNat_le (afterFrame (afterFrame x))
    rw [Option.some.inj hd] at hs
    exact hs.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      (length_afterFrame_le x)) 1)
  let d := x.length + 6
  have hs (a : ℕ) (ha : a ≤ i.2.2 + 31) : a.size ≤ d := by
    have hpow := Nat.size_le.mp hm
    apply Nat.size_le.mpr
    change a < 2 ^ (x.length + 1 + 5)
    rw [pow_add]
    omega
  obtain ⟨⟨n, k, a, b⟩, T, L⟩ := c
  dsimp only [Check] at h
  dsimp only at hT hL hk ⊢
  obtain ⟨rfl, rfl, rfl, rfl, hc, -, ht⟩ := h
  have hrows := length_encode_list_le (9 * d + 4) T fun r hr => by
    obtain ⟨h₁, h₂⟩ := hk r hr
    obtain ⟨-, h₃, h₄⟩ := (ht.2.2 r hr).1
    have he : bitEncode r = delimit (bitEncode r.1) ++ bitEncode r.2 := rfl
    rw [he, List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    have s₁ := hs r.1.1 (by omega)
    have s₂ := hs r.1.2 (by omega)
    have s₃ := hs r.2.1 (by omega)
    have s₄ := hs r.2.2 (by omega)
    omega
  have hbytes := list_nat_encode_length_le L d fun z hz => hs z (by have := ht.2.1 z hz; omega)
  have h₁ := hrows.trans (Nat.mul_le_mul_right _ (hT.trans (Nat.mul_le_mul_left 2 hn)))
  have h₂ := hbytes.trans (Nat.mul_le_mul_right _ (hL.trans hn))
  have h₃ := hs i.2.1.length (by omega)
  have h₄ := hs L.length (by omega)
  have h₅ := hs (i.2.1.length + i.1) (by omega)
  have h₆ := hs (i.2.1.length + i.1 + L.length) (by omega)
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (u : α) (v : β) :
      (bitEncode (u, v)).length = 2 * (bitEncode u).length + 1 + (bitEncode v).length := by
    change (delimit (bitEncode u) ++ bitEncode v).length = _
    rw [List.length_append, length_delimit]
  simp only [pair, BinaryNatEncoding.length_bitEncode]
  dsimp only [d] at h₁ h₂ h₃ h₄ h₅ h₆
  ring_nf at h₁ h₂ ⊢
  omega

/-- **CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with `B = 31` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem codeGenerationUnfixedVariableLocationsFixedBound_mem_NP :
    codeGenerationUnfixedVariableLocationsFixedBoundDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier_exists
  refine ⟨Polynomial.C 600 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [codeGenerationUnfixedVariableLocationsFixedBoundDec, hx, hv]
  | some i =>
    simp only [codeGenerationUnfixedVariableLocationsFixedBoundDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hT, hL, hk⟩ := check_complete hw hf
      exact ⟨bitEncode c, by simpa using short_cert hx hc hT hL hk,
        (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, hc⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := (hv _ _).mp hw
      rw [hx, Option.some.injEq] at hj
      exact hj.symm ▸ check_sound hc

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound

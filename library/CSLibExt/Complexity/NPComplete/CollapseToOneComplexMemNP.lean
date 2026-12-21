/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CollapseToOneComplexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Collapsing a 3-complex to a 1-complex is in NP

The certificate lists the successive complexes, each as a list of all its faces. We need not
check the order: one entry must be the initial complex, and each entry above dimension one
must have an elementary collapse to another entry. The number of faces strictly decreases.
To check the initial entry we check closure under single-vertex deletions, rather than computing
powersets on possibly malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Face := List ℕ
private abbrev State := List Face
private abbrev Family := Finset (Finset ℕ)

private def faces (k : State) : Family := (k.map List.toFinset).toFinset

/-! ### Polynomial tests on decoded data

A test only promises its specification on successfully decoded inputs. A bounded quantifier
extends its environment by one raw frame; even a noncanonical encoding may be used unchanged.
-/

section Tests

variable {E A B : Type} [BitstringEncoding E] [BitstringEncoding A] [BitstringEncoding B]

private def Reads (f : E → A) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x e, bitDecode x = some e → bitDecode (g x) = some (f e)

private def Tests (P : E → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x e, bitDecode x = some e → (g x = true ↔ P e)

private theorem join_decode {x b : Bits} {e : E} {a : A}
    (he : bitDecode x = some e) (ha : bitDecode b = some a) :
    bitDecode (delimit x ++ b) = some (e, a) := by
  have h : (bitDecode (α := E × A) (delimit x ++ b)).isSome := by
    simp [decode_pair_isSome, undelimit_delimit, he, ha]
  obtain ⟨⟨u, v⟩, hu⟩ := Option.isSome_iff_exists.mp h
  have hf := decode_pair_fields hu
  simp only [firstFrame_delimit, afterFrame_delimit, he, ha, Option.some.injEq] at hf
  rw [hf.1, hf.2, hu]

private theorem Reads.left : Reads (fun e : E × A => e.1) :=
  ⟨_, polyFirstFrame, fun _ _ h => (decode_pair_fields h).1⟩

private theorem Reads.right : Reads (fun e : E × A => e.2) :=
  ⟨_, polyAfterFrame, fun _ _ h => (decode_pair_fields h).2⟩

private theorem Reads.lift {f : E → A} (hf : Reads f) : Reads (fun e : E × B => f e.1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hx => h _ _ (decode_pair_fields hx).1⟩

variable {P Q : E → Prop}

private theorem Tests.congr (h : Tests P) (he : ∀ e, P e ↔ Q e) : Tests Q := by
  rwa [← funext fun e => propext (he e)]

private theorem Tests.not (h : Tests P) : Tests (fun e => ¬ P e) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, polyNotB hg, fun x e hx => by simp [← h x e hx]⟩

private theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests (fun e => P e ∧ Q e) := by
  obtain ⟨g, hg, h⟩ := hp
  obtain ⟨f, hf, h'⟩ := hq
  exact ⟨_, combine Bool.and hg hf, fun x e hx => by simp [h x e hx, h' x e hx]⟩

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun e => P e → Q e) :=
  (hp.and hq.not).not.congr fun _ => by simp

private theorem Tests.all {xs : E → List A} (hx : Reads xs) {R : E → A → Prop}
    (hr : Tests (fun e : E × A => R e.1 e.2)) : Tests (fun e => ∀ a ∈ xs e, R e a) := by
  classical
  obtain ⟨g, hg, h⟩ := hx
  obtain ⟨f, hf, h'⟩ := hr
  have hi : IsPolyTime (fun x : Bits => x) :=
    polyFromRaw (f := unframeBits) (polyBlocks _ _ _) unframeBits_encode
  refine ⟨_, polyAllF (P := fun c b => f (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hf) hi hg, fun x e he => ?_⟩
  rw [allF_decode (Q := fun a => decide (R e a)) (h x e he) ?_]
  · simp
  · intro b a hb
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact h' _ _ (join_decode he hb)

private theorem Tests.ex {xs : E → List A} (hx : Reads xs) {R : E → A → Prop}
    (hr : Tests (fun e : E × A => R e.1 e.2)) : Tests (fun e => ∃ a ∈ xs e, R e a) :=
  (Tests.all hx (R := fun e a => ¬ R e a) hr.not).not.congr fun _ => by simp

private theorem Tests.vertices {s : E → Face} (hs : Reads s) {R : E → ℕ → Prop}
    (hr : Tests (fun e : E × ℕ => R e.1 e.2)) :
    Tests (fun e => ∀ v ∈ (s e).toFinset, R e v) := by
  simpa using Tests.all hs (R := R) hr

private theorem Tests.someVertex {s : E → Face} (hs : Reads s) {R : E → ℕ → Prop}
    (hr : Tests (fun e : E × ℕ => R e.1 e.2)) :
    Tests (fun e => ∃ v ∈ (s e).toFinset, R e v) := by
  simpa using Tests.ex hs (R := R) hr

private theorem Tests.eachFace {k : E → State} (hk : Reads k) {R : E → Finset ℕ → Prop}
    (hr : Tests (fun e : E × Face => R e.1 e.2.toFinset)) :
    Tests (fun e => ∀ s ∈ faces (k e), R e s) := by
  simpa [faces] using Tests.all hk (R := fun e a => R e a.toFinset) hr

private theorem Tests.someFace {k : E → State} (hk : Reads k) {R : E → Finset ℕ → Prop}
    (hr : Tests (fun e : E × Face => R e.1 e.2.toFinset)) :
    Tests (fun e => ∃ s ∈ faces (k e), R e s) := by
  simpa [faces] using Tests.ex hk (R := fun e a => R e a.toFinset) hr

variable {s t : E → Face} {a b : E → ℕ} {k l : E → State}

private theorem Tests.eqNat (ha : Reads a) (hb : Reads b) : Tests (fun e => a e = b e) := by
  obtain ⟨f, hf, hf'⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  refine ⟨_, polyNatEq hf hg, fun x e hx => ?_⟩
  have h₁ : some (decodeNat (f x)) = some (a e) := hf' x e hx
  have h₂ : some (decodeNat (g x)) = some (b e) := hg' x e hx
  simp [Option.some.inj h₁, Option.some.inj h₂]

private theorem Tests.mem (ha : Reads a) (hs : Reads s) :
    Tests (fun e => a e ∈ (s e).toFinset) := by
  simpa using Tests.ex hs (R := fun e v => a e = v) (Tests.eqNat ha.lift Reads.right)

private theorem Tests.sub (hs : Reads s) (ht : Reads t) :
    Tests (fun e => (s e).toFinset ⊆ (t e).toFinset) := by
  simp only [Finset.subset_iff]
  apply Tests.vertices hs
  exact Tests.mem Reads.right ht.lift

private theorem Tests.eqFace (hs : Reads s) (ht : Reads t) :
    Tests (fun e => (s e).toFinset = (t e).toFinset) :=
  ((Tests.sub hs ht).and (Tests.sub ht hs)).congr fun _ => le_antisymm_iff.symm

private theorem Tests.inState (hs : Reads s) (hk : Reads k) :
    Tests (fun e => (s e).toFinset ∈ faces (k e)) := by
  simpa using Tests.someFace hk (R := fun e f => (s e).toFinset = f)
    (Tests.eqFace hs.lift Reads.right)

/-! ### Local checks on faces and complexes -/

private theorem Tests.facet (hk : Reads k) (hs : Reads s) :
    Tests (fun e => IsFacet (faces (k e)) (s e).toFinset) := by
  unfold IsFacet
  apply Tests.and (Tests.inState hs hk)
  apply Tests.eachFace hk
  exact (Tests.sub hs.lift Reads.right).imp (Tests.eqFace Reads.right hs.lift)

private theorem Tests.free (hk : Reads k) (hs : Reads s) :
    Tests (fun e => IsFreeFace (faces (k e)) (s e).toFinset) := by
  unfold IsFreeFace Finset.Nonempty
  apply Tests.and
  · simpa using Tests.someVertex hs (R := fun _ v => v = v)
      (Tests.eqNat Reads.right Reads.right)
  apply Tests.and (Tests.inState hs hk)
  apply Tests.and (Tests.facet hk hs).not
  apply Tests.someFace hk
  apply Tests.and (Tests.facet hk.lift Reads.right)
  apply Tests.and (Tests.sub hs.lift Reads.right)
  apply Tests.eachFace hk.lift
  apply Tests.imp (Tests.facet hk.lift.lift Reads.right)
  apply Tests.imp (Tests.sub hs.lift.lift Reads.right)
  exact Tests.eqFace Reads.right Reads.right.lift

private theorem Tests.removal (hk : Reads k) (hl : Reads l) (hs : Reads s) :
    Tests (fun e => faces (l e) = (faces (k e)).filter (fun t => ¬ (s e).toFinset ⊆ t)) := by
  simp only [le_antisymm_iff, Finset.subset_iff, Finset.mem_filter,
    and_imp]
  apply Tests.and
  · apply Tests.eachFace hl
    exact (Tests.inState Reads.right hk.lift).and (Tests.sub hs.lift Reads.right).not
  · apply Tests.eachFace hk
    exact (Tests.sub hs.lift Reads.right).not.imp (Tests.inState Reads.right hl.lift)

private theorem Tests.step (hk : Reads k) (hl : Reads l) :
    Tests (fun e => ElementaryCollapse (faces (k e)) (faces (l e))) := by
  refine (Tests.someFace hk (R := fun e f => IsFreeFace (faces (k e)) f ∧
    faces (l e) = (faces (k e)).filter fun t => ¬ f ⊆ t)
      ((Tests.free hk.lift Reads.right).and
        (Tests.removal hk.lift hl.lift Reads.right))).congr ?_
  exact fun _ => ⟨fun ⟨f, _, h⟩ => ⟨f, h⟩, fun ⟨f, h, r⟩ => ⟨f, h.2.1, h, r⟩⟩

private theorem Tests.low (hk : Reads k) : Tests (fun e => topCard (faces (k e)) ≤ 2) := by
  simp only [topCard, Finset.sup_le_iff]
  simp only [← not_lt, Finset.two_lt_card]
  apply Tests.eachFace hk
  apply Tests.not
  apply Tests.someVertex Reads.right
  apply Tests.someVertex Reads.right.lift
  apply Tests.someVertex Reads.right.lift.lift
  apply Tests.and (Tests.eqNat Reads.right.lift.lift Reads.right.lift).not
  exact (Tests.eqNat Reads.right.lift.lift Reads.right).not.and
    (Tests.eqNat Reads.right.lift Reads.right).not

private theorem Tests.deletion (hs : Reads s) (ha : Reads a) (ht : Reads t) :
    Tests (fun e => (t e).toFinset = (s e).toFinset.erase (a e)) := by
  simp only [le_antisymm_iff, Finset.subset_erase]
  apply Tests.and ((Tests.sub ht hs).and (Tests.mem ha ht).not)
  simp only [Finset.subset_iff, Finset.mem_erase, and_comm (a := _ ≠ _), and_imp]
  apply Tests.vertices hs
  exact (Tests.eqNat Reads.right ha.lift).not.imp (Tests.mem Reads.right ht.lift)

private def Closed (K : Family) : Prop := ∀ s ∈ K, ∀ a ∈ s, s.erase a ∈ K

private theorem Tests.closed (hk : Reads k) : Tests (fun e => Closed (faces (k e))) := by
  unfold Closed
  apply Tests.eachFace hk
  apply Tests.vertices Reads.right
  simpa using Tests.someFace hk.lift.lift
    (R := fun (e : (E × Face) × ℕ) t => t = e.1.2.toFinset.erase e.2)
    (Tests.deletion Reads.right.lift.lift Reads.right.lift Reads.right)

private theorem closed_subset {K : Family} (hc : Closed K) {s t : Finset ℕ}
    (ht : t ∈ K) (hs : s ⊆ t) : s ∈ K := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : s = t
    · exact h.symm ▸ ht
    obtain ⟨a, ha, hs'⟩ := Finset.ssubset_iff_exists_subset_erase.mp (ssubset_of_subset_of_ne hs h)
    exact ih _ (Finset.erase_ssubset ha) (hc _ ht _ ha) hs'

private theorem initial_iff (i : State) (K : Family) :
    K = complex i ↔ Closed K ∧ (∀ s ∈ faces i, s ∈ K) ∧ ∀ s ∈ K, ∃ t ∈ faces i, s ⊆ t := by
  have hm (s : Finset ℕ) : s ∈ complex i ↔ ∃ t ∈ faces i, s ⊆ t := by
    simp only [complex, faces, Finset.mem_biUnion, Finset.mem_powerset]
  constructor
  · rintro rfl
    refine ⟨?_, fun s hs => (hm s).mpr ⟨s, hs, le_rfl⟩, fun s => (hm s).mp⟩
    intro s hs a _
    obtain ⟨t, ht, h⟩ := (hm s).mp hs
    exact (hm _).mpr ⟨t, ht, (Finset.erase_subset _ _).trans h⟩
  · rintro ⟨hc, hi, hk⟩
    ext s
    rw [hm]
    exact ⟨hk s, fun ⟨t, ht, h⟩ => closed_subset hc (hi t ht) h⟩

private theorem Tests.initial (hi : Reads l) (hk : Reads k) :
    Tests (fun e => faces (k e) = complex (l e)) := by
  simp only [initial_iff]
  apply Tests.and (Tests.closed hk)
  apply Tests.and
  · apply Tests.eachFace hi
    exact Tests.inState Reads.right hk.lift
  · apply Tests.eachFace hk
    apply Tests.someFace hi.lift
    exact Tests.sub Reads.right.lift Reads.right

/-! ### Checking the generators -/

private theorem split_face {x : Bits} {f : Face} (h : bitDecode x = some f) :
    bitDecode (firstFrame x) = some (f.headD 0) ∧ bitDecode (afterFrame x) = some f.tail := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
      List.tail_cons]
    exact ⟨rfl, by rw [decode_list_nat, undelimitBlocks_flatten_delimit]; rfl⟩

private theorem Tests.lengthEq (hs : Reads s) (n : ℕ) : Tests (fun e => (s e).length = n) := by
  obtain ⟨g, hg, h⟩ := hs
  refine ⟨_, polyFrameCountEq (polyConst (encodeNat n)) hg, fun x e he => ?_⟩
  simp [frameCountEq_decode (h x e he)]

private theorem Tests.bounded (n : ℕ) (hs : Reads s) :
    Tests (fun e => (s e).Nodup ∧ (s e).length ≤ n) := by
  induction n generalizing s with
  | zero =>
    exact (Tests.lengthEq hs 0).congr fun e => by cases s e <;> simp
  | succ n ih =>
    have hh : Reads (fun e => (s e).headD 0) := by
      obtain ⟨g, hg, h⟩ := hs
      exact ⟨_, hg.comp polyFirstFrame, fun x e he => (split_face (h x e he)).1⟩
    have ht : Reads (fun e => (s e).tail) := by
      obtain ⟨g, hg, h⟩ := hs
      exact ⟨_, hg.comp polyAfterFrame, fun x e he => (split_face (h x e he)).2⟩
    refine ((Tests.mem hh ht).not.and (ih ht)).congr fun e => ?_
    cases s e <;> simp [and_assoc]

private theorem Tests.wellFormed (hi : Reads k) : Tests (fun e => WellFormed (k e)) := by
  unfold WellFormed
  apply Tests.and
  · apply Tests.all hi
    exact Tests.bounded 4 Reads.right
  · apply Tests.ex hi
    exact Tests.lengthEq Reads.right 4

end Tests

/-! ### Certificates and correctness -/

private def Valid (K : Family) (w : List State) : Prop :=
  (∃ k ∈ w, faces k = K) ∧
    ∀ k ∈ w, ¬ topCard (faces k) ≤ 2 → ∃ l ∈ w, ElementaryCollapse (faces k) (faces l)

private theorem testsValid : Tests (fun e : State × List State =>
    WellFormed e.1 ∧ Valid (complex e.1) e.2) := by
  unfold Valid
  apply Tests.and (Tests.wellFormed Reads.left)
  apply Tests.and
  · apply Tests.ex Reads.right
    exact Tests.initial Reads.left.lift Reads.right
  · apply Tests.all Reads.right
    apply Tests.imp (Tests.low Reads.right).not
    apply Tests.ex Reads.right.lift
    exact Tests.step Reads.right.lift Reads.right

private theorem smaller {K L : Family} (h : ElementaryCollapse K L) : L ⊂ K := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  exact (Finset.mem_filter.mp (hsub hs.2.1)).2 le_rfl

private theorem sound {K : Family} {w : List State} (h : Valid K w) :
    ∃ L, Collapses K L ∧ topCard L ≤ 2 := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases ht : topCard K ≤ 2
    · exact ⟨K, .refl, ht⟩
    obtain ⟨⟨k, hk, rfl⟩, hw⟩ := h
    obtain ⟨l, hl, hs⟩ := hw k hk ht
    obtain ⟨L, hc, hL⟩ := ih _ (smaller hs) ⟨⟨l, hl, rfl⟩, hw⟩
    exact ⟨L, .head hs hc, hL⟩

private noncomputable def render (K : Family) : State := K.toList.map Finset.toList

private theorem faces_render (K : Family) : faces (render K) = K := by
  simp [render, faces, Function.comp_def]

private theorem complete {K L : Family} (hc : Collapses K L) (ht : topCard L ≤ 2) :
    ∃ w, Valid K w ∧ w.length ≤ K.card + 1 ∧ ∀ k ∈ w, ∃ M ⊆ K, k = render M := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    rcases hc.cases_head with rfl | ⟨M, hs, hr⟩
    · refine ⟨[render K], ⟨⟨_, by simp, faces_render K⟩, ?_⟩, by simp, ?_⟩
      · simp [faces_render, ht]
      · simpa using (show ∃ M ⊆ K, render K = render M from ⟨K, le_rfl, rfl⟩)
    · have hm := smaller hs
      obtain ⟨w, ⟨⟨m, hmw, he⟩, hw⟩, hn, hb⟩ := ih M hm hr
      refine ⟨render K :: w, ⟨⟨_, List.mem_cons_self, faces_render K⟩, ?_⟩, ?_, ?_⟩
      · intro k hk hhigh
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨m, List.mem_cons_of_mem _ hmw, by rwa [faces_render, he]⟩
        obtain ⟨l, hl, hstep⟩ := hw k hk hhigh
        exact ⟨l, List.mem_cons_of_mem _ hl, hstep⟩
      · have := Finset.card_lt_card hm
        simp only [List.length_cons]
        omega
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨K, le_rfl, rfl⟩
        obtain ⟨N, hN, heq⟩ := hb k hk
        exact ⟨N, hN.trans hm.1, heq⟩

/-! ### Certificate length -/

private theorem complex_bound {i : State} (h : WellFormed i) :
    (complex i).card ≤ i.length * 16 := by
  have hf : (faces i).card ≤ i.length := by
    simpa [faces] using List.toFinset_card_le (i.map List.toFinset)
  calc
    (complex i).card ≤ ∑ s ∈ faces i, s.powerset.card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ faces i, 16 := by
      apply Finset.sum_le_sum
      intro s hs
      simp only [faces, List.mem_toFinset, List.mem_map] at hs
      obtain ⟨f, hf, rfl⟩ := hs
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide : 0 < 2)
        ((List.toFinset_card_le f).trans (h.1 f hf).2)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right 16 hf

private theorem list_bound {A : Type} [BitstringEncoding A] {l : List A} {m : ℕ}
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil => simp [show bitEncode ([] : List A) = [] from rfl]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul l.length]
    omega

private theorem vertex_size {x : Bits} {i : State} (hx : bitDecode x = some i)
    {f : Face} (hf : f ∈ i) {v : ℕ} (hv : v ∈ f) : v.size ≤ 3 * x.length + 2 := by
  have hb := sum_le_of_decode (fun s : Face => (bitEncode s).length / 3)
    (fun _ _ hs => by have := decoded_list_nat_encode_length_le hs; omega) hx
  have hl : (bitEncode f).length / 3 ≤ x.length := by
    refine le_trans ?_ hb
    clear hb hx
    induction i with
    | nil => simp at hf
    | cons a i ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hf with rfl | h
      · omega
      · exact le_trans (ih h) (Nat.le_add_left _ _)
  suffices v.size ≤ (bitEncode f).length by omega
  clear hl hf
  induction f with
  | nil => simp at hv
  | cons a f ih =>
    change v.size ≤ (delimit (bitEncode a) ++ bitEncode f).length
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    rcases List.mem_cons.mp hv with rfl | h
    · omega
    · exact le_trans (ih h) (Nat.le_add_left _ _)

private theorem state_bound {x : Bits} {i : State} (hx : bitDecode x = some i)
    (hw : WellFormed i) {K : Family} (hk : K ⊆ complex i) :
    (bitEncode (render K)).length ≤
      x.length * 16 * (2 * (4 * (2 * (3 * x.length + 2) + 1)) + 1) := by
  have hc := (Finset.card_le_card hk).trans ((complex_bound hw).trans
    (Nat.mul_le_mul_right 16 (decoded_list_length_le hx)))
  refine (list_bound (m := 4 * (2 * (3 * x.length + 2) + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [render] using hc))
  intro f hf
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
  have h := hk (Finset.mem_toList.mp hs)
  simp only [complex, Finset.mem_biUnion, Finset.mem_powerset, List.mem_toFinset,
    List.mem_map] at h
  obtain ⟨_, ⟨a, ha, rfl⟩, hsub⟩ := h
  refine (list_nat_encode_length_le _ (3 * x.length + 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · exact fun _ hv => vertex_size hx ha (List.mem_toFinset.mp (hsub (Finset.mem_toList.mp hv)))
  · rw [Finset.length_toList]
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le a).trans (hw.1 a ha).2)

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  (X * 16 + 1) * (2 * (X * 16 * (2 * (4 * (2 * (3 * X + 2) + 1)) + 1)) + 1)

private theorem short_certificate {x : Bits} {i : State} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : CollapseToOneComplexFeasible i) :
    ∃ w, (bitEncode w).length ≤ budget.eval x.length ∧ Valid (complex i) w := by
  obtain ⟨L, hc, ht⟩ := hf
  obtain ⟨w, hv, hn, hb⟩ := complete hc ht
  refine ⟨w, ?_, hv⟩
  have hl := hn.trans (Nat.add_le_add_right ((complex_bound hw).trans
    (Nat.mul_le_mul_right 16 (decoded_list_length_le hx))) 1)
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  refine (list_bound ?_).trans (Nat.mul_le_mul_right _ hl)
  intro k hk
  obtain ⟨M, hm, rfl⟩ := hb k hk
  exact state_bound hx hw hm

/-- **COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem collapseToOneComplex_mem_NP :
    collapseToOneComplexDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨test, hp, htest⟩ := testsValid
  let ok (x w : Bits) := (bitDecode (α := State) x).isSome &&
    (bitDecode (α := List State) w).isSome && test (delimit x ++ w)
  refine ⟨budget, fun q => ok q.1 q.2, ?_, fun x => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hi : PolyDecodable State := polyDecodable_list (polyDecodable_list polyDecodable_nat)
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have ht := combine Bool.and (combine Bool.and (hi _ hx) (polyDecodable_list hi _ hw))
      ((polyPack hx hw).comp hp)
    refine polyFromRaw ht fun ⟨x, w⟩ => ?_
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, ok]
  cases hx : bitDecode (α := State) x with
  | none => simp [collapseToOneComplexDec, ok, hx]
  | some i =>
    simp only [collapseToOneComplexDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hb, hv⟩ := short_certificate hx hw hf
      refine ⟨bitEncode w, hb, ?_⟩
      simp [ok, hx, bitDecode_bitEncode, htest _ _ (join_decode hx (bitDecode_bitEncode w)), hw, hv]
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := List State) w with
      | none => simp [ok, hw] at h
      | some c =>
        have hv := (htest _ _ (join_decode hx hw)).mp (Bool.and_eq_true_iff.mp h).2
        exact ⟨hv.1, sound hv.2⟩

end MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex

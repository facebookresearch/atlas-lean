/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CollapseToOneComplexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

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

variable {E : Type} [BitstringEncoding E]
variable {P Q : E → Prop}

private theorem Tests.congr (h : Checks P) (he : ∀ e, P e ↔ Q e) : Checks Q := by
  rwa [← funext fun e => propext (he e)]

private theorem Tests.vertices {s : E → Face} (hs : Reads s) {R : E → ℕ → Prop}
    (hr : Checks (fun e : E × ℕ => R e.1 e.2)) :
    Checks (fun e => ∀ v ∈ (s e).toFinset, R e v) := by
  simpa using Checks.all hs (p := R) hr

private theorem Tests.someVertex {s : E → Face} (hs : Reads s) {R : E → ℕ → Prop}
    (hr : Checks (fun e : E × ℕ => R e.1 e.2)) :
    Checks (fun e => ∃ v ∈ (s e).toFinset, R e v) := by
  simpa using Checks.any hs (p := R) hr

private theorem Tests.eachFace {k : E → State} (hk : Reads k) {R : E → Finset ℕ → Prop}
    (hr : Checks (fun e : E × Face => R e.1 e.2.toFinset)) :
    Checks (fun e => ∀ s ∈ faces (k e), R e s) := by
  simpa [faces] using Checks.all hk (p := fun e a => R e a.toFinset) hr

private theorem Tests.someFace {k : E → State} (hk : Reads k) {R : E → Finset ℕ → Prop}
    (hr : Checks (fun e : E × Face => R e.1 e.2.toFinset)) :
    Checks (fun e => ∃ s ∈ faces (k e), R e s) := by
  simpa [faces] using Checks.any hk (p := fun e a => R e a.toFinset) hr

variable {s t : E → Face} {a : E → ℕ} {k l : E → State}

private theorem Tests.mem (ha : Reads a) (hs : Reads s) :
    Checks (fun e => a e ∈ (s e).toFinset) := by
  simpa using Checks.mem ha hs

private theorem Tests.sub (hs : Reads s) (ht : Reads t) :
    Checks (fun e => (s e).toFinset ⊆ (t e).toFinset) := by
  simp only [Finset.subset_iff]
  apply Tests.vertices hs
  exact Tests.mem Reads.self.snd ht.lift

private theorem Tests.eqFace (hs : Reads s) (ht : Reads t) :
    Checks (fun e => (s e).toFinset = (t e).toFinset) :=
  Tests.congr ((Tests.sub hs ht).and (Tests.sub ht hs)) fun _ => le_antisymm_iff.symm

private theorem Tests.inState (hs : Reads s) (hk : Reads k) :
    Checks (fun e => (s e).toFinset ∈ faces (k e)) := by
  simpa using Tests.someFace hk (R := fun e f => (s e).toFinset = f)
    (Tests.eqFace hs.lift Reads.self.snd)

/-! ### Local checks on faces and complexes -/

private theorem Tests.facet (hk : Reads k) (hs : Reads s) :
    Checks (fun e => IsFacet (faces (k e)) (s e).toFinset) := by
  unfold IsFacet
  apply Checks.and (Tests.inState hs hk)
  apply Tests.eachFace hk
  exact (Tests.sub hs.lift Reads.self.snd).imp (Tests.eqFace Reads.self.snd hs.lift)

private theorem Tests.free (hk : Reads k) (hs : Reads s) :
    Checks (fun e => IsFreeFace (faces (k e)) (s e).toFinset) := by
  unfold IsFreeFace Finset.Nonempty
  apply Checks.and
  · simpa using Tests.someVertex hs (R := fun _ v => v = v)
      (Checks.eq Reads.self.snd Reads.self.snd)
  apply Checks.and (Tests.inState hs hk)
  apply Checks.and (Tests.facet hk hs).not
  apply Tests.someFace hk
  apply Checks.and (Tests.facet hk.lift Reads.self.snd)
  apply Checks.and (Tests.sub hs.lift Reads.self.snd)
  apply Tests.eachFace hk.lift
  apply Checks.imp (Tests.facet hk.lift.lift Reads.self.snd)
  apply Checks.imp (Tests.sub hs.lift.lift Reads.self.snd)
  exact Tests.eqFace Reads.self.snd Reads.self.snd.lift

private theorem Tests.removal (hk : Reads k) (hl : Reads l) (hs : Reads s) :
    Checks (fun e => faces (l e) = (faces (k e)).filter (fun t => ¬ (s e).toFinset ⊆ t)) := by
  simp only [le_antisymm_iff, Finset.subset_iff, Finset.mem_filter,
    and_imp]
  apply Checks.and
  · apply Tests.eachFace hl
    exact (Tests.inState Reads.self.snd hk.lift).and (Tests.sub hs.lift Reads.self.snd).not
  · apply Tests.eachFace hk
    exact (Tests.sub hs.lift Reads.self.snd).not.imp (Tests.inState Reads.self.snd hl.lift)

private theorem Tests.step (hk : Reads k) (hl : Reads l) :
    Checks (fun e => ElementaryCollapse (faces (k e)) (faces (l e))) := by
  refine Tests.congr (Tests.someFace hk (R := fun e f => IsFreeFace (faces (k e)) f ∧
    faces (l e) = (faces (k e)).filter fun t => ¬ f ⊆ t)
      ((Tests.free hk.lift Reads.self.snd).and
        (Tests.removal hk.lift hl.lift Reads.self.snd))) ?_
  exact fun _ => ⟨fun ⟨f, _, h⟩ => ⟨f, h⟩, fun ⟨f, h, r⟩ => ⟨f, h.2.1, h, r⟩⟩

private theorem Tests.low (hk : Reads k) : Checks (fun e => topCard (faces (k e)) ≤ 2) := by
  simp only [topCard, Finset.sup_le_iff]
  simp only [← not_lt, Finset.two_lt_card]
  apply Tests.eachFace hk
  apply Checks.not
  apply Tests.someVertex Reads.self.snd
  apply Tests.someVertex Reads.self.snd.lift
  apply Tests.someVertex Reads.self.snd.lift.lift
  apply Checks.and (Checks.eq Reads.self.snd.lift.lift Reads.self.snd.lift).not
  exact (Checks.eq Reads.self.snd.lift.lift Reads.self.snd).not.and
    (Checks.eq Reads.self.snd.lift Reads.self.snd).not

private theorem Tests.deletion (hs : Reads s) (ha : Reads a) (ht : Reads t) :
    Checks (fun e => (t e).toFinset = (s e).toFinset.erase (a e)) := by
  simp only [le_antisymm_iff, Finset.subset_erase]
  apply Checks.and ((Tests.sub ht hs).and (Tests.mem ha ht).not)
  simp only [Finset.subset_iff, Finset.mem_erase, and_comm (a := _ ≠ _), and_imp]
  apply Tests.vertices hs
  exact (Checks.eq Reads.self.snd ha.lift).not.imp (Tests.mem Reads.self.snd ht.lift)

private def Closed (K : Family) : Prop := ∀ s ∈ K, ∀ a ∈ s, s.erase a ∈ K

private theorem Tests.closed (hk : Reads k) : Checks (fun e => Closed (faces (k e))) := by
  unfold Closed
  apply Tests.eachFace hk
  apply Tests.vertices Reads.self.snd
  simpa using Tests.someFace hk.lift.lift
    (R := fun (e : (E × Face) × ℕ) t => t = e.1.2.toFinset.erase e.2)
    (Tests.deletion Reads.self.snd.lift.lift Reads.self.snd.lift Reads.self.snd)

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
    Checks (fun e => faces (k e) = complex (l e)) := by
  simp only [initial_iff]
  apply Checks.and (Tests.closed hk)
  apply Checks.and
  · apply Tests.eachFace hi
    exact Tests.inState Reads.self.snd hk.lift
  · apply Tests.eachFace hk
    apply Tests.someFace hi.lift
    exact Tests.sub Reads.self.snd.lift Reads.self.snd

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

private theorem Tests.bounded (n : ℕ) (hs : Reads s) :
    Checks (fun e => (s e).Nodup ∧ (s e).length ≤ n) := by
  induction n generalizing s with
  | zero =>
    exact Tests.congr (Checks.lengthEq hs (.const 0)) fun e => by cases s e <;> simp
  | succ n ih =>
    have hh : Reads (fun e => (s e).headD 0) := by
      obtain ⟨g, hg, h⟩ := hs
      exact ⟨_, hg.comp polyFirstFrame, fun he => (split_face (h he)).1⟩
    have ht : Reads (fun e => (s e).tail) := by
      obtain ⟨g, hg, h⟩ := hs
      exact ⟨_, hg.comp polyAfterFrame, fun he => (split_face (h he)).2⟩
    refine Tests.congr ((Checks.mem hh ht).not.and (ih ht)) fun e => ?_
    cases s e <;> simp [and_assoc]

private theorem Tests.wellFormed (hi : Reads k) : Checks (fun e => WellFormed (k e)) := by
  unfold WellFormed
  apply Checks.and
  · apply Checks.all hi
    exact Tests.bounded 4 Reads.self.snd
  · apply Checks.any hi
    exact Checks.lengthEq Reads.self.snd (.const 4)

end Tests

/-! ### Certificates and correctness -/

private def Valid (K : Family) (w : List State) : Prop :=
  (∃ k ∈ w, faces k = K) ∧
    ∀ k ∈ w, ¬ topCard (faces k) ≤ 2 → ∃ l ∈ w, ElementaryCollapse (faces k) (faces l)

private theorem testsValid : Checks (fun e : State × List State =>
    WellFormed e.1 ∧ Valid (complex e.1) e.2) := by
  unfold Valid
  apply Checks.and (Tests.wellFormed Reads.self.fst)
  apply Checks.and
  · apply Checks.any Reads.self.snd
    exact Tests.initial Reads.self.fst.lift Reads.self.snd
  · apply Checks.all Reads.self.snd
    apply Checks.imp (Tests.low Reads.self.snd).not
    apply Checks.any Reads.self.snd.lift
    exact Tests.step Reads.self.snd.lift Reads.self.snd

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

private theorem vertex_size {x : Bits} {i : State} (hx : bitDecode x = some i)
    {f : Face} (hf : f ∈ i) {v : ℕ} (hv : v ∈ f) : v.size ≤ 3 * x.length + 2 := by
  have hb := sum_le_of_decode (fun s : Face => (bitEncode s).length / 3)
    (fun _ _ hs => by have := decoded_list_nat_encode_length_le hs; omega) hx
  have hl := (List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun s : Face => (bitEncode s).length / 3) hf)).trans hb
  have hv' := length_bitEncode_le_of_mem hv
  rw [BinaryNatEncoding.length_bitEncode] at hv'
  omega

private theorem state_bound {x : Bits} {i : State} (hx : bitDecode x = some i)
    (hw : WellFormed i) {K : Family} (hk : K ⊆ complex i) :
    (bitEncode (render K)).length ≤
      x.length * 16 * (2 * (4 * (2 * (3 * x.length + 2) + 1)) + 1) := by
  have hc := (Finset.card_le_card hk).trans ((complex_bound hw).trans
    (Nat.mul_le_mul_right 16 (decoded_list_length_le hx)))
  refine (length_bitEncode_list_le (m := 4 * (2 * (3 * x.length + 2) + 1)) ?_).trans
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
  refine (length_bitEncode_list_le ?_).trans (Nat.mul_le_mul_right _ hl)
  intro k hk
  obtain ⟨M, hm, rfl⟩ := hb k hk
  exact state_bound hx hw hm

/-- **COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem collapseToOneComplex_mem_NP :
    collapseToOneComplexDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable State := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ CollapseToOneComplexFeasible i)
    (check := fun i w => WellFormed i ∧ Valid (complex i) w) hi (polyDecodable_list hi) budget
    (fun x => ?_) testsValid (fun _ _ h => ⟨h.1, sound h.2⟩) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := State) x <;> simp [collapseToOneComplexDec, hx]
  · obtain ⟨w, hb, hv⟩ := short_certificate hx hg.1 hg.2
    exact ⟨w, ⟨hg.1, hv⟩, hb⟩

end MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.AnotherThreeColoringDefs
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD

/-!
# ANOTHER 3-COLORING belongs to NP

The certificate replaces the given color list. Check well-formedness with each list, then
try all six permutations as three-entry lookup tables. A simultaneous scan compares the
lists at every vertex, so even a change confined to isolated vertices is detected.

The `Reads` and `Tests` combinators from `CodeGenerationUnfixedVariableLocationsFixedBound`
work on decoded fields, including noncanonical encodings. The loops run over supplied lists,
never up to the binary vertex count. For a yes-instance the given list already has one entry
per vertex, and each certificate entry costs at most five bits including its frame.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open CodeGenerationUnfixedVariableLocationsFixedBound (Reads Tests readsId readsConst)

private abbrev Input := AnotherThreeColoringInstance × List ℕ

/-! ### Checking a single coloring -/

private theorem given_val {i : AnotherThreeColoringInstance} (hl : i.2.2.length = i.1)
    (hb : ∀ a ∈ i.2.2, a < 3) (v : Fin i.1) : (given i v).val = i.2.2.getD v 0 := by
  rw [given, Fin.val_ofNat, List.getD_eq_getElem _ _ (hl.symm ▸ v.isLt)]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem _))

-- With valid endpoints it is enough to check color inequality on the listed orientations.
private theorem wellFormed_iff (i : AnotherThreeColoringInstance) :
    WellFormed i ↔ (i.2.1.Nodup ∧ ∀ e ∈ i.2.1,
      e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
      i.2.2.length = i.1 ∧ (∀ a ∈ i.2.2, a < 3) ∧
      ∀ e ∈ i.2.1, i.2.2.getD e.1 0 ≠ i.2.2.getD e.2 0 := by
  unfold WellFormed
  refine and_congr_right fun hg => and_congr_right fun hl => and_congr_right fun hb => ?_
  constructor
  · intro hp e he
    obtain ⟨hu, hv, hne, -⟩ := hg.2 e he
    have h := hp ⟨e.1, hu⟩ ⟨e.2, hv⟩ ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rwa [Ne, Fin.ext_iff, given_val hl hb, given_val hl hb] at h
  · intro hp u v huv
    rw [Ne, Fin.ext_iff, given_val hl hb, given_val hl hb]
    rcases huv.2 with h | h
    · exact hp _ h
    · exact (hp _ h).symm

private theorem testsWellFormed {n : Input → ℕ} {es : Input → List (ℕ × ℕ)} {c : Input → List ℕ}
    (hn : Reads n) (he : Reads es) (hc : Reads c) :
    Tests fun p => WellFormed (n p, es p, c p) := by
  have hnd : Tests fun p => (es p).Nodup := by
    obtain ⟨t, ht, h⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
    obtain ⟨_, hf, hf'⟩ := he
    exact ⟨_, hf.comp ht, fun s p hs => h _ _ (hf' s p hs)⟩
  have hr : Tests fun z : Input × ℕ × ℕ => (z.2.2, z.2.1) ∉ es z.1 := by
    have e := (readsId (α := (Input × ℕ × ℕ) × ℕ × ℕ)).snd
    have d := (readsId (α := (Input × ℕ × ℕ) × ℕ × ℕ)).fst.snd
    have rev : Tests fun z : Input × ℕ × ℕ => ∃ a ∈ es z.1, a.1 = z.2.2 ∧ a.2 = z.2.1 :=
      he.up.ex ((e.fst.eq d.snd).and (e.snd.eq d.fst))
    obtain ⟨_, ht, h⟩ := rev
    refine ⟨_, polyNotB ht, fun s z hs => ?_⟩
    simpa [Prod.exists] using not_congr (h s z hs)
  have e := (readsId (α := Input × ℕ × ℕ)).snd
  have a := hc.up.atD e.fst 0
  have b := hc.up.atD e.snd 0
  simp only [wellFormed_iff, ne_iff_lt_or_gt]
  refine Tests.and (hnd.and (he.all ?_)) ((hc.count hn).and (Tests.and (hc.all ?_) (he.all ?_)))
  · have distinct := (e.fst.lt e.snd).or (e.snd.lt e.fst)
    exact (e.fst.lt hn.up).and ((e.snd.lt hn.up).and (distinct.and hr))
  · exact readsId.snd.lt (readsConst 3)
  · exact (a.lt b).or (b.lt a)

/-! ### Comparing the two color lists -/

private def table (σ : Equiv.Perm (Fin 3)) : List ℕ := List.ofFn fun a => (σ a).val

private def Renames (c d t : List ℕ) : Prop :=
  List.Forall₂ (fun a b => b = t.getD a 0) c d

private theorem renames_iff {i : AnotherThreeColoringInstance} {d : List ℕ}
    (hc : WellFormed i) (hd : WellFormed (i.1, i.2.1, d)) (σ : Equiv.Perm (Fin 3)) :
    Renames i.2.2 d (table σ) ↔ ∀ v, given (i.1, i.2.1, d) v = σ (given i v) := by
  have hl : d.length = i.1 := hd.2.1
  have atVertex (v : Fin i.1) : given (i.1, i.2.1, d) v = σ (given i v) ↔
      d.getD v 0 = (table σ).getD (i.2.2.getD v 0) 0 := by
    rw [Fin.ext_iff, given_val hd.2.1 hd.2.2.1, ← given_val hc.2.1 hc.2.2.1]
    have ht : (given i v).val < (table σ).length := by
      rw [table, List.length_ofFn]
      exact (given i v).isLt
    rw [List.getD_eq_getElem _ _ ht]
    simp only [table, List.getElem_ofFn, Fin.eta]
  rw [Renames, List.forall₂_iff_get]
  constructor
  · intro h v
    have h₁ : v.val < i.2.2.length := hc.2.1.symm ▸ v.isLt
    have h₂ : v.val < d.length := hl.symm ▸ v.isLt
    rw [atVertex, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
    exact h.2 v h₁ h₂
  · intro h
    refine ⟨hc.2.1.trans hl.symm, fun k hk hk' => ?_⟩
    let v : Fin i.1 := ⟨k, hl ▸ hk'⟩
    have hv := (atVertex v).mp (h v)
    simpa only [v, List.get_eq_getElem, List.getD_eq_getElem _ _ hk,
      List.getD_eq_getElem _ _ hk'] using hv

-- Run the lookup and comparison on two aligned frames, passing the table as context.
private theorem testsRenames : Tests fun z : Input × List ℕ =>
    Renames z.1.1.2.2 z.1.2 z.2 := by
  have p := readsId (α := List ℕ × ℕ × ℕ)
  obtain ⟨r, hr, h⟩ := p.snd.snd.eq (p.fst.atD p.snd.fst 0)
  let step := fun t a b => r (delimit t ++ (delimit a ++ b))
  have hp : IsPolyTime fun s => step (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    (polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))).comp hr
  have z := readsId (α := Input × List ℕ)
  obtain ⟨_, ht, et⟩ := z.snd
  obtain ⟨_, hc, ec⟩ := z.fst.fst.snd.snd
  obtain ⟨_, hd, ed⟩ := z.fst.snd
  refine ⟨_, polyAll2 hp ht hc hd, fun s x hx => ?_⟩
  rw [all2_decode (ec s x hx) (ed s x hx) (Q := fun a b => decide (b = x.2.getD a 0))]
  · simp [Renames, List.forall₂_iff_zip, Prod.forall]
  · intro u v a b hu hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    apply h _ (x.2, a, b)
    simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, et s x hx, hu, hv,
      Option.map_some]

private def Check (i : AnotherThreeColoringInstance) (d : List ℕ) : Prop :=
  WellFormed i ∧ WellFormed (i.1, i.2.1, d) ∧ ¬ ∃ σ, Renames i.2.2 d (table σ)

private theorem testsCheck : Tests fun p : Input => Check p.1 p.2 := by
  classical
  have ht : Tests fun p : Input =>
      ∃ t ∈ Finset.univ.toList.map table, Renames p.1.2.2 p.2 t :=
    (readsConst (Finset.univ.toList.map table)).ex testsRenames
  have p := readsId (α := Input)
  refine (testsWellFormed p.fst.fst p.fst.snd.fst p.fst.snd.snd).and
    ((testsWellFormed p.fst.fst p.fst.snd.fst p.snd).and ?_)
  obtain ⟨_, hu, h⟩ := ht
  refine ⟨_, polyNotB hu, fun s x hx => ?_⟩
  simpa [List.mem_map] using not_congr (h s x hx)

/-! ### The verifier on bit strings -/

-- A single decodability check on the packed pair rejects both bad inputs and bad witnesses.
private theorem verifier : ∃ v : List Bool × List Bool → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i d, bitDecode x = some i ∧ bitDecode w = some d ∧ Check i d := by
  obtain ⟨t, ht, he⟩ := testsCheck
  have hn := polyDecodable_nat
  have hc := polyDecodable_list hn
  have dec : PolyDecodable Input := polyDecodable_prod (polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hc)) hc
  let v := fun q : List Bool × List Bool =>
    (bitDecode (α := Input) (delimit q.1 ++ q.2)).isSome && t (delimit q.1 ++ q.2)
  refine ⟨v, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    refine polyFromRaw (IsPolyTime.combine Bool.and (dec _ hp) (hp.comp ht)) fun ⟨x, w⟩ => ?_
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, v]
  · have packed := bitDecode_prod_eq (α := AnotherThreeColoringInstance) (β := List ℕ)
      (delimit x ++ w)
    rw [undelimit_delimit, Option.bind_some] at packed
    cases hx : bitDecode (α := AnotherThreeColoringInstance) x with
    | none => simp [v, packed, hx]
    | some i =>
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [v, packed, hx, hw]
      | some d =>
        simp only [hx, hw, Option.bind_some, Option.map_some] at packed
        simp [v, packed, he _ _ packed]

private theorem sound {i : AnotherThreeColoringInstance} {d : List ℕ} (h : Check i d) :
    WellFormed i ∧ AnotherThreeColoringFeasible i := by
  obtain ⟨hc, hd, hne⟩ := h
  refine ⟨hc, SimpleGraph.Coloring.mk (given (i.1, i.2.1, d)) (fun {u v} => hd.2.2.2 u v), ?_⟩
  rintro ⟨σ, hσ⟩
  exact hne ⟨σ, (renames_iff hc hd σ).mpr hσ⟩

private theorem complete {x : List Bool} {i : AnotherThreeColoringInstance}
    (hx : bitDecode x = some i) (hc : WellFormed i) (hf : AnotherThreeColoringFeasible i) :
    ∃ d, (bitEncode d).length ≤ x.length * 5 ∧ Check i d := by
  obtain ⟨f, hne⟩ := hf
  let d := List.ofFn fun v => (f v).val
  have hl : d.length = i.1 := List.length_ofFn
  have hb : ∀ a ∈ d, a < 3 := by
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    exact (f v).isLt
  have eq (v : Fin i.1) : given (i.1, i.2.1, d) v = f v := by
    change Fin.ofNat 3 (d.getD v 0) = f v
    rw [List.getD_eq_getElem d 0 (hl.symm ▸ v.isLt)]
    simp only [d, List.getElem_ofFn, Fin.eta, Fin.ofNat_val_eq_self]
  have hd : WellFormed (i.1, i.2.1, d) := by
    refine ⟨hc.1, hl, hb, fun u v huv => ?_⟩
    rw [eq, eq]
    exact f.valid huv
  refine ⟨d, ?_, hc, hd, ?_⟩
  · have hlen : i.2.2.length ≤ x.length :=
      (decoded_snd_list_length_le (decode_pair_fields hx).2).trans (length_afterFrame_le x)
    have hsize := list_nat_encode_length_le d 2 fun a ha =>
      Nat.size_le.mpr (lt_trans (hb a ha) (by decide))
    exact hsize.trans (Nat.mul_le_mul_right 5 (hl.trans hc.2.1.symm ▸ hlen))
  · rintro ⟨σ, hσ⟩
    exact hne ⟨σ, fun v => (eq v).symm.trans ((renames_iff hc hd σ).mp hσ v)⟩

/-- **ANOTHER 3-COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem anotherThreeColoring_mem_NP :
    anotherThreeColoringDec ∈ Cslib.Complexity.NP := by
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.X * Polynomial.C 5, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := AnotherThreeColoringInstance) x with
  | none => simp [anotherThreeColoringDec, hx, spec]
  | some i =>
    simp only [anotherThreeColoringDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · rintro ⟨hc, hf⟩
      obtain ⟨d, hb, hd⟩ := complete hx hc hf
      exact ⟨bitEncode d, hb, (spec _ _).mpr ⟨i, d, hx, bitDecode_bitEncode d, hd⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, d, hj, -, hd⟩ := (spec x w).mp hw
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact sound hd

end MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

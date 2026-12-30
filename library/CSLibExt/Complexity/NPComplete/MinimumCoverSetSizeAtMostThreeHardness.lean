/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.Dedup

/-!
# SAT reduces to MINIMUM COVER with sets of size at most three

Compose the reduction to EXACT COVER BY 3-SETS with the budget `q` on a universe of size `3q`.
A cover within this budget must be exact. In the other direction, repeated occurrences of the
same triple in an exact cover count only once, so we take a duplicate-free sublist.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open SetCover (SetCoverInstance SetCoverFeasible)

-- Project the incidences (triple, element) onto the universe. Exactness means that this
-- surjection is injective, since uniqueness in the source is uniqueness of the list value.
private theorem cover_count {q : ℕ} {sub : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, sub))
    (hc : ∀ x < 3 * q, ∃ s ∈ sub, x ∈ s) :
    q ≤ sub.dedup.length ∧ (sub.dedup.length ≤ q ↔ ∀ x < 3 * q, ∃! s ∈ sub, x ∈ s) := by
  let inc : Finset (Σ _ : List ℕ, ℕ) := sub.toFinset.sigma fun s => s.toFinset
  let proj := fun p : Σ _ : List ℕ, ℕ => p.2
  have mem (s : List ℕ) (x : ℕ) : ⟨s, x⟩ ∈ inc ↔ s ∈ sub ∧ x ∈ s := by simp [inc]
  have card : inc.card = sub.dedup.length * 3 := by
    rw [Finset.card_sigma, ← List.card_toFinset]
    apply Finset.sum_const_nat
    intro s hs
    obtain ⟨hlen, hnd, _⟩ := hw s (List.mem_toFinset.mp hs)
    exact (List.toFinset_card_of_nodup hnd).trans hlen
  have image : inc.image proj = Finset.range (3 * q) := by
    ext x
    rw [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨s, y⟩, h, rfl⟩
      obtain ⟨hs, hy⟩ := (mem s y).mp h
      exact (hw s hs).2.2 y hy
    · intro hx
      obtain ⟨s, hs, hxs⟩ := hc x hx
      exact ⟨⟨s, x⟩, (mem s x).mpr ⟨hs, hxs⟩, rfl⟩
  have exact_iff : Set.InjOn proj inc ↔ ∀ x < 3 * q, ∃! s ∈ sub, x ∈ s := by
    constructor
    · intro hinj x hx
      obtain ⟨s, hs⟩ := hc x hx
      refine ⟨s, hs, fun t ht => ?_⟩
      exact congrArg Sigma.fst (hinj ((mem t x).mpr ht) ((mem s x).mpr hs) rfl)
    · rintro h ⟨s, x⟩ hs ⟨t, y⟩ ht (rfl : x = y)
      have hs' := (mem s x).mp hs
      have hx := (hw s hs'.1).2.2 x hs'.2
      rw [(h x hx).unique hs' ((mem t x).mp ht)]
  have hle := Finset.card_image_le (s := inc) (f := proj)
  rw [← Finset.card_image_iff, image, Finset.card_range, card] at exact_iff
  rw [image, Finset.card_range, card] at hle
  rw [← exact_iff]
  omega

-- The target already checks distinctness and range for every set. Check length here, even
-- for sets the cover will not use. At q = 0 an extra empty set allows a positive budget.
private def toCover (i : ExactCoverBy3SetsInstance) : SetCoverInstance :=
  if i.2.all (fun s => decide (s.length = 3)) then
    if decide (i.1 = 0) then (0, [] :: i.2, 1) else (3 * i.1, i.2, i.1)
  else (0, [], 0)

private theorem toCover_correct (i : ExactCoverBy3SetsInstance) :
    ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i ↔
      WellFormed (toCover i) ∧ SetCoverFeasible (toCover i) := by
  obtain ⟨q, sets⟩ := i
  simp only [toCover, List.all_eq_true, decide_eq_true_eq]
  split
  · rename_i hlen
    have hsize : ∀ s ∈ sets, s.length ≤ 3 := fun s hs => (hlen s hs).le
    split
    · subst q
      constructor
      · rintro ⟨hw, _⟩
        refine ⟨⟨?_, ?_, by simp, by simp⟩, [], List.nil_sublist _, by simp, by simp⟩
        · simpa [SetCover.WellFormed] using fun s hs => (hw s hs).2
        · simpa using hsize
      · rintro ⟨hw, _⟩
        refine ⟨fun s hs => ⟨hlen s hs, ?_⟩, [], List.nil_sublist _, by simp⟩
        simpa using hw.1 s (List.mem_cons_of_mem _ hs)
    · rename_i hq
      constructor
      · rintro ⟨hw, sub, hsub, hex⟩
        have hc := fun x hx => (hex x hx).exists
        obtain ⟨hlo, hiff⟩ := cover_count (q := q) (sub := sub)
          (fun s hs => hw s (hsub.subset hs)) hc
        have hd := (List.dedup_sublist sub).trans hsub
        exact ⟨⟨fun s hs => (hw s hs).2, hsize, Nat.pos_of_ne_zero hq, hlo.trans hd.length_le⟩,
          sub.dedup, hd, hiff.mpr hex, by simpa using hc⟩
      · rintro ⟨hw, sub, hsub, hbudget, hc⟩
        have valid : ExactCoverBy3Sets.WellFormed (q, sets) := fun s hs => ⟨hlen s hs, hw.1 s hs⟩
        refine ⟨valid, sub, hsub, ?_⟩
        exact (cover_count (q := q) (sub := sub) (fun s hs => valid s (hsub.subset hs)) hc).2.mp
          ((List.dedup_sublist sub).length_le.trans hbudget)
  · rename_i hlen
    have bad : ¬ ExactCoverBy3Sets.WellFormed (q, sets) := fun hw => hlen fun s hs => (hw s hs).1
    simp [bad, WellFormed]

private theorem polyToCover : PolyRaw toCover := by
  have q : PolyRaw (fun i : ExactCoverBy3SetsInstance => i.1) := PolyRaw.fst
  have sets : PolyRaw (fun i : ExactCoverBy3SetsInstance => i.2) := PolyRaw.snd
  have guard : PolyRaw (fun i : ExactCoverBy3SetsInstance =>
      i.2.all fun s => decide (s.length = 3)) := by
    have len : PolyRaw (fun p : ExactCoverBy3SetsInstance × List ℕ => p.2.length) :=
      PolyRaw.snd.comp PolyRaw.length
    have marks := sets.listFlatMap (f := fun _ s => if decide (s.length = 3) then [] else [false])
      (((len.pair (PolyRaw.const 3)).comp PolyRaw.natEq).ite PolyRaw.nil (PolyRaw.const [false]))
    refine (((marks.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr
      fun i => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    simp
  have size : PolyRaw (fun i : ExactCoverBy3SetsInstance => 3 * i.1) :=
    ((PolyRaw.const 3).pair q).comp BinaryNatArith.natMul_raw
  exact guard.ite (((q.pair (PolyRaw.const 0)).comp PolyRaw.natEq).ite
    ((PolyRaw.const 0).pair (((PolyRaw.const []).cons sets).pair (PolyRaw.const 1)))
    (size.pair (sets.pair q))) (PolyRaw.const (0, [], 0))

/-- **SAT reduces to MINIMUM COVER for sets of size at most 3.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP5]; Karp (1972). -/
public theorem satDec_polyManyOneRed_minimumCoverSetSizeAtMostThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCoverSetSizeAtMostThreeDec := by
  apply ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_list polyDecodable_nat))
  have h := PolyRaw.decodeElim hc hd polyToCover (0, [], 0)
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold exactCoverBy3SetsDec minimumCoverSetSizeAtMostThreeDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [WellFormed]
  | some i =>
    classical
    rw [Option.elim_some, decide_eq_true_eq, decide_eq_true_eq]
    exact toCover_correct i

end MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree

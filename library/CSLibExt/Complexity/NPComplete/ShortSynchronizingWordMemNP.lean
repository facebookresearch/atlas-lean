/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortSynchronizingWord
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Computability.DFA

/-!
# SHORT SYNCHRONIZING WORD belongs to NP

A certificate is a word, given by the numbers of its letters. The verifier checks that the
transition table is well formed, that the word has at most `m` letters, all below `k`, and that
exactly one state is reached by the word from the states `0, …, n - 1`. A yes-instance has such a
word of length at most `min m ((n - 1) n²)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Short reset words -/

section Reset

variable {Q L : Type*}

-- Two copies of an automaton run side by side on one word, as a Mathlib automaton on pairs.
private def pairRun (A : Cslib.FLTS Q L) (s : Q × Q) : DFA L (Q × Q) where
  step p a := (A.tr p.1 a, A.tr p.2 a)
  start := s
  accept := ∅

private theorem pairRun_evalFrom (A : Cslib.FLTS Q L) (s t : Q × Q) (w : List L) :
    (pairRun A s).evalFrom t w = (A.mtr t.1 w, A.mtr t.2 w) := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih => exact ih _

-- A word merging two states can be shortened below the number of pairs of states: cut a loop
-- of the pair automaton out of a longer one.
private theorem merge_short [Fintype Q] (A : Cslib.FLTS Q L) {p q : Q} {w : List L}
    (hw : A.mtr p w = A.mtr q w) :
    ∃ v : List L, v.length < Fintype.card Q * Fintype.card Q ∧ A.mtr p v = A.mtr q v := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hlt : n < Fintype.card Q * Fintype.card Q
    · exact ⟨w, hn ▸ hlt, hw⟩
    · have hle : Fintype.card (Q × Q) ≤ w.length := by
        rw [Fintype.card_prod]
        omega
      obtain ⟨r, a, b, c, rfl, -, hb, ha, hbr, hc⟩ := (pairRun A (p, q)).evalFrom_split hle rfl
      have hac : (pairRun A (p, q)).evalFrom (p, q) (a ++ c) =
          (pairRun A (p, q)).evalFrom (p, q) (a ++ b ++ c) := by
        rw [DFA.evalFrom_of_append, ha, hc]
      rw [pairRun_evalFrom, pairRun_evalFrom, Prod.mk.injEq] at hac
      refine ih (a ++ c).length ?_ (by rw [hac.1, hac.2]; exact hw) rfl
      have hpos := List.length_pos_of_ne_nil hb
      simp only [List.length_append] at hn ⊢
      omega

-- If every two states can be merged, a word of length at most `(|S| - 1) |Q|²` sends a finite set
-- `S` of states to at most one state: merge two of its states at a time.
private theorem collapse_short [Fintype Q] [DecidableEq Q] (A : Cslib.FLTS Q L)
    (hA : ∀ p q : Q, ∃ w : List L, A.mtr p w = A.mtr q w) (S : Finset Q) :
    ∃ w : List L, w.length ≤ (S.card - 1) * (Fintype.card Q * Fintype.card Q) ∧
      (S.image fun s => A.mtr s w).card ≤ 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h1 : n ≤ 1
    · exact ⟨[], Nat.zero_le _, Finset.card_image_le.trans (hn ▸ h1)⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨u, hu, hpqu⟩ := merge_short A (hA p q).choose_spec
      have hlt : (S.image fun s => A.mtr s u).card < n := by
        rw [← hn]
        refine lt_of_le_of_ne Finset.card_image_le fun h => hpq ?_
        exact Finset.card_image_iff.mp h hp hq hpqu
      obtain ⟨v, hv, hv1⟩ := ih _ hlt _ rfl
      refine ⟨u ++ v, ?_, ?_⟩
      · generalize Fintype.card Q * Fintype.card Q = N at hu hv ⊢
        generalize (S.image fun s => A.mtr s u).card = c at hlt hv
        have hmul : (c - 1 + 1) * N ≤ (n - 1) * N := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hmul
        rw [List.length_append]
        omega
      · simpa only [Cslib.FLTS.mtr_append_eq, Finset.image_image, Function.comp_def] using hv1

-- A word sending every state to one state can be taken of length at most `(|Q| - 1) |Q|²`.
private theorem reset_short [Fintype Q] [DecidableEq Q] (A : Cslib.FLTS Q L) {w : List L}
    (hw : (Finset.univ.image fun s => A.mtr s w).card = 1) :
    ∃ v : List L, v.length ≤ (Fintype.card Q - 1) * (Fintype.card Q * Fintype.card Q) ∧
      (Finset.univ.image fun s => A.mtr s v).card = 1 := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hw
  have hall (s : Q) : A.mtr s w = c :=
    Finset.mem_singleton.mp (hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
  obtain ⟨v, hv, hv1⟩ :=
    collapse_short A (fun p q => ⟨w, (hall p).trans (hall q).symm⟩) Finset.univ
  refine ⟨v, by simpa [Finset.card_univ] using hv, le_antisymm hv1 ?_⟩
  have hne : (Finset.univ : Finset Q).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw
  exact Finset.card_pos.mpr (hne.image _)

end Reset

/-! ### The check on decoded instances and words -/

-- The states that the states in `R` reach by the letter `a`, read off the table `T`; a missing row
-- or entry is read as `0`.
private def stepAll (T : List (List ℕ)) (R : List ℕ) (a : ℕ) : List ℕ :=
  R.map fun s => (T.getD s []).getD a 0

-- The states that the row indices `0, 1, …` of the table `T` reach after the word `w`.
private def reached (T : List (List ℕ)) (w : List ℕ) : List ℕ :=
  w.foldl (stepAll T) (List.range T.length)

-- The instance is well formed, `w` has at most `m` letters, all below `k`, and exactly one state is
-- reached by `w`.
private def check (i : ShortSynchronizingWordInstance) (w : List ℕ) : Bool :=
  decide (i.2.2.1.length = i.1) &&
    (i.2.2.1.all fun r => decide (r.length = i.2.1) && r.all fun s => decide (s < i.1)) &&
    decide (w.length ≤ i.2.2.2) && (w.all fun a => decide (a < i.2.1)) &&
    decide ((reached i.2.2.1 w).dedup.length = 1)

-- On a well-formed instance, the table and the automaton reach the same states.
private theorem reached_map_val {i : ShortSynchronizingWordInstance} (hw : WellFormed i)
    (τ : List (Fin i.2.1)) : reached i.2.2.1 (τ.map Fin.val) =
      (List.finRange i.1).map fun q => ((automaton i).mtr q τ).val := by
  induction τ using List.reverseRecOn with
  | nil => simp [reached, hw.1]
  | append_singleton τ a ih =>
    rw [reached] at ih ⊢
    rw [List.map_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, stepAll, List.map_map,
      Cslib.FLTS.mtr_concat_eq]
    refine List.map_congr_left fun q _ => (Nat.mod_eq_of_lt ?_).symm
    have hq : ((automaton i).mtr q τ).val < i.2.2.1.length := by rw [hw.1]; exact Fin.isLt _
    obtain ⟨hl, hs⟩ := hw.2 _ (List.getElem_mem hq)
    rw [Function.comp_apply, List.getD_eq_getElem _ _ hq,
      List.getD_eq_getElem _ _ (by rw [hl]; exact a.isLt)]
    exact hs _ (List.getElem_mem _)

private theorem check_iff (i : ShortSynchronizingWordInstance) (w : List ℕ) :
    check i w = true ↔ WellFormed i ∧ ∃ τ : List (Fin i.2.1), τ.map Fin.val = w ∧
      τ.length ≤ i.2.2.2 ∧ (Finset.univ.image fun s => (automaton i).mtr s τ).card = 1 := by
  have hcard (hw : WellFormed i) (τ : List (Fin i.2.1)) :
      (reached i.2.2.1 (τ.map Fin.val)).dedup.length =
        (Finset.univ.image fun s => (automaton i).mtr s τ).card := by
    rw [reached_map_val hw, ← List.card_toFinset,
      ← Finset.card_image_of_injective _ Fin.val_injective, Finset.image_image]
    congr 1
  have hwf : (i.2.2.1.length = i.1 ∧ ∀ r ∈ i.2.2.1, r.length = i.2.1 ∧ ∀ s ∈ r, s < i.1) ↔
      WellFormed i := Iff.rfl
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hwf]
  constructor
  · rintro ⟨⟨⟨hw, hm⟩, hl⟩, hr⟩
    lift w to List (Fin i.2.1) using hl
    exact ⟨hw, w, rfl, by simpa using hm, hcard hw w ▸ hr⟩
  · rintro ⟨hw, τ, rfl, hm, hr⟩
    exact ⟨⟨⟨hw, by simpa using hm⟩, by simp⟩, (hcard hw τ).trans hr⟩

/-! ### Polynomial time -/

-- If the encoding of `T` has length `ℓ`, the list reached after any word has an encoding of length
-- at most `ℓ (2 ℓ + 1)`: it has one state for each row of `T`, and each state is a row index, an
-- entry of `T` or `0`.
private theorem reached_encode_le (T : List (List ℕ)) (w : List ℕ) :
    (bitEncode (reached T w)).length ≤
      (bitEncode T).length * (2 * (bitEncode T).length + 1) := by
  have h : (reached T w).length = T.length ∧
      ∀ s ∈ reached T w, (bitEncode s).length ≤ (bitEncode T).length := by
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨by simp [reached], fun s hs => ?_⟩
      have hs : s < T.length := by simpa [reached] using hs
      have := PolyRaw.length_le_encode_list T
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hs.le.trans this)
    | append_singleton w a ih =>
      rw [reached] at ih ⊢
      rw [List.foldl_append]
      refine ⟨by simpa [stepAll] using ih.1, fun s hs => ?_⟩
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
      have h₁ := PolyRaw.length_encode_getD_le (T.getD t []) a 0
      have h₂ := PolyRaw.length_encode_getD_le T t []
      have h₃ : (bitEncode (0 : ℕ)).length = 0 := rfl
      have h₄ : (bitEncode ([] : List ℕ)).length = 0 := rfl
      omega
  refine (PolyRaw.length_encode_list_le _ _ h.2).trans (Nat.mul_le_mul_right _ ?_)
  exact h.1 ▸ PolyRaw.length_le_encode_list T

private theorem polyRaw_reached :
    PolyRaw fun z : ShortSynchronizingWordInstance × List ℕ => reached z.1.2.2.1 z.2 := by
  have hstep : PolyRaw fun p : (ShortSynchronizingWordInstance × List ℕ) × List ℕ × ℕ =>
      stepAll p.1.1.2.2.1 p.2.1 p.2.2 := by
    unfold stepAll
    fun_prop
  refine PolyRaw.foldl_ctx (c := fun z => List.range z.1.2.2.1.length) (l := fun z => z.2)
    (by fun_prop) (by fun_prop) hstep (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1))
    fun z j => ?_
  have h₁ := PolyRaw.length_encode_fst_le z
  have h₂ := PolyRaw.length_encode_snd_le z.1
  have h₃ := PolyRaw.length_encode_snd_le z.1.2
  have h₄ := PolyRaw.length_encode_fst_le z.1.2.2
  have h : (bitEncode z.1.2.2.1).length ≤ (bitEncode z).length := by omega
  refine (reached_encode_le z.1.2.2.1 (z.2.take j)).trans ?_
  simpa using Nat.mul_le_mul h (by omega)

attribute [local fun_prop] PolyRaw.le polyRaw_reached

private theorem polyRaw_check :
    PolyRaw fun z : ShortSynchronizingWordInstance × List ℕ => check z.1 z.2 := by
  unfold check
  fun_prop

/-! ### Membership in NP -/

-- On a well-formed instance with a state, whose encoding has length `ℓ`, a word of length at most
-- `(n - 1) n²` has an encoding of length at most `ℓ³ (2 ℓ + 1)`: the numbers `n` of states and `k`
-- of letters are at most `ℓ`, since the table has `n ≥ 1` rows of `k` entries.
private theorem word_encode_le {i : ShortSynchronizingWordInstance} (hw : WellFormed i)
    (hn : 0 < i.1) {τ : List (Fin i.2.1)} (hτ : τ.length ≤ (i.1 - 1) * (i.1 * i.1)) :
    (bitEncode (τ.map Fin.val)).length ≤
      (bitEncode i).length ^ 3 * (2 * (bitEncode i).length + 1) := by
  have h₁ := PolyRaw.length_encode_snd_le i
  have h₂ := PolyRaw.length_encode_snd_le i.2
  have h₃ := PolyRaw.length_encode_fst_le i.2.2
  have hnx : i.1 ≤ (bitEncode i).length := by
    have := hw.1 ▸ PolyRaw.length_le_encode_list i.2.2.1
    omega
  have hkx : i.2.1 ≤ (bitEncode i).length := by
    have hmem := List.getElem_mem (hw.1.symm ▸ hn : 0 < i.2.2.1.length)
    have h₄ := PolyRaw.length_encode_mem_le hmem
    have h₅ := (hw.2 _ hmem).1 ▸ PolyRaw.length_le_encode_list _
    omega
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun a ha => ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (b.isLt.le.trans hkx)
  · rw [List.length_map]
    calc τ.length ≤ (i.1 - 1) * (i.1 * i.1) := hτ
      _ ≤ (bitEncode i).length * ((bitEncode i).length * (bitEncode i).length) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hnx hnx)
      _ = (bitEncode i).length ^ 3 := by ring

/-- **SHORT SYNCHRONIZING WORD belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shortSynchronizingWord_mem_NP :
    shortSynchronizingWordDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ShortSynchronizingWordFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn)))
    (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn)))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check (fun i w h => ?_)
    (Polynomial.X ^ 3 * (Polynomial.C 2 * Polynomial.X + 1)) fun i ⟨hw, τ, hτ, hreset⟩ => ?_
  · cases hx : bitDecode (α := ShortSynchronizingWordInstance) x <;>
      simp [shortSynchronizingWordDec, hx]
  · obtain ⟨hw, τ, -, hτ⟩ := (check_iff i w).mp h
    exact ⟨hw, τ, hτ⟩
  · obtain ⟨σ, hσm, hσn, hσ⟩ : ∃ σ : List (Fin i.2.1), σ.length ≤ i.2.2.2 ∧
        σ.length ≤ (i.1 - 1) * (i.1 * i.1) ∧
        (Finset.univ.image fun s => (automaton i).mtr s σ).card = 1 := by
      by_cases hle : τ.length ≤ (i.1 - 1) * (i.1 * i.1)
      · exact ⟨τ, hτ, hle, hreset⟩
      · obtain ⟨v, hv, hvreset⟩ := reset_short (automaton i) hreset
        rw [Fintype.card_fin] at hv
        exact ⟨v, by omega, hv, hvreset⟩
    have hn : 0 < i.1 := (Finset.card_eq_one.mp hreset).choose.pos
    exact ⟨σ.map Fin.val, (check_iff i _).mpr ⟨hw, σ, rfl, hσm, hσ⟩,
      by simpa using word_encode_le hw hn hσn⟩

end MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

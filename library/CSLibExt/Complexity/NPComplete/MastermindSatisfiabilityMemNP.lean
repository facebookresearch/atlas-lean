/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# MASTERMIND SATISFIABILITY belongs to NP

This module proves `mastermindSatisfiability_mem_NP`. A certificate is a code, written as a list
of colors. The check `check` asks that the instance is well formed and, unless it has no guesses,
that the list has `ℓ` colors, all below `κ`, and gives every guess its score.

On lists, the black pegs of a guess `g` against a code `s` are the positions where the two lists
agree (`blacks`), and the color matches are `∑ min(#{i | gᵢ = c}, #{i | sᵢ = c})` over the
distinct colors `c` of `g` (`common`), not over all `κ` colors, whose number can be exponential in
the length of the instance. For a guess of `ℓ` colors below `κ` the two counts give the score
(`score_eq`). A well-formed instance without guesses passes with every list, and the proof of
completeness takes the empty one, since `ℓ` can then be exponential in the length of the instance.

The check is a composition of raw polynomial-time maps (`polyRaw_check`), and
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns it into a verifier on bit strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_list polyDecodable_nat polyDecodable_prod)

/-! ### The score on lists -/

-- The number of positions where the lists `g` and `s` agree.
private def blacks (g s : List ℕ) : ℕ := ((g.zip s).filter fun p => decide (p.1 = p.2)).length

-- The number of entries of `l` equal to `c`.
private def occ (c : ℕ) (l : List ℕ) : ℕ := (l.filter fun a => decide (a = c)).length

-- The sum over the distinct entries `c` of `g` of the smaller of the numbers of entries of `g` and
-- of `s` equal to `c`; the truncated difference `a - (a - b)` is the minimum of `a` and `b`.
private def common (g s : List ℕ) : ℕ :=
  (g.dedup.map fun c => occ c g - (occ c g - occ c s)).sum

private theorem card_eq_occ {ℓ : ℕ} (f : Fin ℓ → ℕ) (c : ℕ) :
    (Finset.univ.filter fun i => f i = c).card = occ c (List.ofFn f) := by
  rw [occ, ← List.countP_eq_length_filter, List.countP_ofFn]
  simp

/-- **The score on lists.** The score of a guess `g` of `ℓ` colors below `κ` under a code `σ` is
the number of positions where `g` agrees with the list of the colors of `σ`, and the sum `common`
of `g` and that list less that number. -/
private theorem score_eq {ℓ κ : ℕ} {g : List ℕ} (hℓ : g.length = ℓ) (hκ : ∀ c ∈ g, c < κ)
    (σ : Fin ℓ → Fin κ) :
    score g σ = (blacks g (List.ofFn fun i => (σ i : ℕ)),
      common g (List.ofFn fun i => (σ i : ℕ)) - blacks g (List.ofFn fun i => (σ i : ℕ))) := by
  have hg : List.ofFn (fun i : Fin ℓ => g.getD i 0) = g := by
    subst hℓ
    simp
  have hb : blackPegs g σ = blacks g (List.ofFn fun i => (σ i : ℕ)) := by
    have hz : g.zip (List.ofFn fun i => (σ i : ℕ)) =
        List.ofFn fun i : Fin ℓ => (g.getD i 0, (σ i : ℕ)) := by
      refine List.ext_getElem (by simp [hℓ]) fun i h _ => ?_
      have hi : i < g.length := by simp at h; omega
      simp [hi]
    rw [blacks, hz, ← List.countP_eq_length_filter, List.countP_ofFn, blackPegs]
    simp
  have hc : colorMatches g σ = common g (List.ofFn fun i => (σ i : ℕ)) := by
    have hj (j : Fin κ) : min (Finset.univ.filter fun i : Fin ℓ => g.getD i 0 = j).card
        (Finset.univ.filter fun i : Fin ℓ => σ i = j).card =
          min (occ j g) (occ j (List.ofFn fun i => (σ i : ℕ))) := by
      simp only [Fin.ext_iff]
      rw [card_eq_occ, card_eq_occ, hg]
    rw [colorMatches, Finset.sum_congr rfl fun j _ => hj j, common,
      Fin.sum_univ_eq_sum_range
        (fun c => min (occ c g) (occ c (List.ofFn fun i => (σ i : ℕ)))) κ]
    simp only [Nat.sub_sub_eq_min]
    rw [← List.sum_toFinset _ g.nodup_dedup, List.toFinset_dedup]
    symm
    refine Finset.sum_subset (fun c h => Finset.mem_range.2 (hκ c (List.mem_toFinset.1 h)))
      fun c _ h => ?_
    have h0 : occ c g = 0 := by
      rw [occ, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha hac
      exact h (List.mem_toFinset.2 (of_decide_eq_true hac ▸ ha))
    rw [h0, Nat.zero_min]
  rw [score, hb, hc]

/-! ### The check -/

-- The check of a code `s`, a list of colors, against an instance `(κ, ℓ, G)`.
private def check (z : MastermindSatisfiabilityInstance × List ℕ) : Bool :=
  decide (1 < z.1.1) && decide ((z.1.2.2.map Prod.fst).dedup = z.1.2.2.map Prod.fst) &&
    (z.1.2.2.all fun q => decide (q.1.length = z.1.2.1) && q.1.all fun c => decide (c < z.1.1)) &&
    (z.1.2.2.isEmpty ||
      (decide (z.2.length = z.1.2.1) && (z.2.all fun c => decide (c < z.1.1)) &&
        z.1.2.2.all fun q =>
          decide ((blacks q.1 z.2, common q.1 z.2 - blacks q.1 z.2) = q.2)))

attribute [local fun_prop] PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  have hz {f g : (MastermindSatisfiabilityInstance × List ℕ) × (List ℕ × ℕ × ℕ) → List ℕ}
      (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => (f a).zip (g a) :=
    PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.zip
  unfold check blacks common occ
  fun_prop

private theorem check_iff {i : MastermindSatisfiabilityInstance} {s : List ℕ} :
    check (i, s) = true ↔ WellFormed i ∧ (i.2.2 = [] ∨ s.length = i.2.1 ∧ (∀ c ∈ s, c < i.1) ∧
      ∀ q ∈ i.2.2, (blacks q.1 s, common q.1 s - blacks q.1 s) = q.2) := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.isEmpty_iff, List.dedup_eq_self, and_assoc]

/-- **MASTERMIND SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem mastermindSatisfiability_mem_NP :
    mastermindSatisfiabilityDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ MastermindSatisfiabilityFeasible i) (fun x => ?_)
    polyRaw_check ?_ (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · rw [mastermindSatisfiabilityDec]
    cases bitDecode (α := MastermindSatisfiabilityInstance) x <;> simp
  · rintro ⟨κ, ℓ, G⟩ s h
    obtain ⟨hw, rfl | ⟨rfl, hs, hq⟩⟩ := check_iff.1 h
    · exact ⟨hw, fun _ => ⟨0, Nat.zero_lt_of_lt hw.1⟩, by simp⟩
    · refine ⟨hw, fun j => ⟨s[j], hs _ (List.getElem_mem _)⟩, fun q hqG => ?_⟩
      rw [score_eq (hw.2.2 q hqG).1 (hw.2.2 q hqG).2, ← hq q hqG]
      simp
  · rintro ⟨κ, ℓ, G⟩ ⟨hw, σ, hσ⟩
    by_cases hG : G = []
    · exact ⟨[], check_iff.2 ⟨hw, .inl hG⟩, by simp [PolyRaw.encode_nil]⟩
    refine ⟨List.ofFn fun i => (σ i : ℕ), check_iff.2 ⟨hw, .inr ⟨by simp, ?_, fun q hq => ?_⟩⟩, ?_⟩
    · simp [List.mem_ofFn]
    · rw [← score_eq (hw.2.2 q hq).1 (hw.2.2 q hq).2, hσ q hq]
    -- The colors are below `κ`, and there are as many as in a guess of the instance.
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil G hG
    have h₁ := PolyRaw.length_encode_fst_le (κ, ℓ, G)
    have h₂ := PolyRaw.length_encode_snd_le (κ, ℓ, G)
    have h₃ := PolyRaw.length_encode_snd_le (ℓ, G)
    have h₄ := PolyRaw.length_encode_mem_le hq
    have h₅ := PolyRaw.length_encode_fst_le q
    have h₆ := PolyRaw.length_le_encode_list q.1
    have hℓ := (hw.2.2 q hq).1
    refine (PolyRaw.length_encode_list_le _ (bitEncode κ).length fun c hc => ?_).trans ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      exact PolyRaw.length_encode_nat_mono (σ i).2.le
    · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      dsimp only at h₁ h₂ h₃ hℓ
      gcongr
      omega

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# NP membership for single-machine scheduling with precedence time lags

`precedenceTimeLagMakespan_mem_NP` uses the list of binary job start times as its certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan

section Helpers

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The certificate `ss` lists one start time per job. For the instance `(jobs, pairs, l, K)`, every
-- processing time is `1`, the start times are distinct and less than `K`, every pair names two
-- jobs, the second starting more than `l` after the first, and the pairs are transitively closed.
private def ScheduleChecks (i : PrecedenceTimeLagMakespanInstance) (ss : List ℕ) : Prop :=
  i.1.length = ss.length ∧ (∀ p ∈ i.1, p = 1) ∧ ss.Nodup ∧
    (∀ t ∈ ss, t < i.2.2.2) ∧
    (∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length) ∧
    (∀ p ∈ i.2.1, ss.getD p.1 0 + i.2.2.1 < ss.getD p.2 0) ∧
    (∀ p ∈ i.2.1, ∀ q ∈ i.2.1, ¬p.2 = q.1 ∨ (p.1, q.2) ∈ i.2.1)

private theorem feasible_of_checks {i : PrecedenceTimeLagMakespanInstance} {ss : List ℕ}
    (h : ScheduleChecks i ss) : WellFormed i ∧ PrecedenceTimeLagMakespanFeasible i := by
  obtain ⟨hlen, hu, hd, hk, hr, hl, ht⟩ := h
  have get_eq (j : Job i) : ss.getD j 0 = ss[j.val]'(hlen ▸ j.isLt) := List.getD_eq_getElem _ _ _
  refine ⟨⟨hu, hr, ?_⟩, fun j => ss.getD j 0, ⟨fun a b hab => ?_, fun _ _ => Nat.succ_le_of_lt⟩,
    fun a b hab => ?_, fun j => ?_⟩
  · exact {
      irrefl := fun j hj => by have := hl (j.val, j.val) hj; simp at this
      trans := fun a b c hab hbc =>
        (ht (a.val, b.val) hab (b.val, c.val) hbc).resolve_left (not_not.mpr rfl) }
  · exact Fin.ext (hd.getElem_inj_iff.mp ((get_eq a).symm.trans (hab.trans (get_eq b))))
  · have hlt := hl (a.val, b.val) hab
    dsimp only at hlt ⊢
    omega
  · dsimp only
    rw [get_eq]
    exact hk _ (List.getElem_mem _)

private theorem checks_of_feasible {i : PrecedenceTimeLagMakespanInstance}
    (hw : WellFormed i) {σ : Job i → ℕ} (hs : Function.Injective σ)
    (hl : ∀ j j', Prec i j j' → σ j + 1 + i.2.2.1 ≤ σ j')
    (hk : ∀ j, σ j + 1 ≤ i.2.2.2) :
    ScheduleChecks i (List.ofFn σ) := by
  obtain ⟨hu, hr, ho⟩ := hw
  refine ⟨by simp, hu, List.nodup_ofFn.mpr hs, ?_, hr, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact hk j
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := hr (a, b) hp
    have h := hl ⟨a, ha⟩ ⟨b, hb⟩ hp
    dsimp only at ha hb ⊢
    rw [List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa),
      List.getElem_ofFn, List.getElem_ofFn]
    omega
  · rintro ⟨a, b⟩ hp ⟨b', c⟩ hq
    refine not_or_of_imp fun hab => ?_
    obtain rfl : b = b' := hab
    exact ho.trans ⟨a, (hr _ hp).1⟩ ⟨b, (hr _ hp).2⟩ ⟨c, (hr _ hq).2⟩ hp hq

private theorem membership : precedenceTimeLagMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw fun z : PrecedenceTimeLagMakespanInstance × List ℕ =>
      decide (ScheduleChecks z.1 z.2) := by
    simp only [ScheduleChecks, ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and,
      Bool.decide_or, decide_not]
    fun_prop
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PrecedenceTimeLagMakespanFeasible i)
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cn)) (polyCanonical_prod cn cn)))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dn dn)))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) hV
    (fun i ss h => feasible_of_checks (of_decide_eq_true h))
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold precedenceTimeLagMakespanDec
    cases bitDecode (α := PrecedenceTimeLagMakespanInstance) x <;> simp
  · rintro i ⟨hw, σ, hs, hl, hk⟩
    refine ⟨List.ofFn σ, decide_eq_true (checks_of_feasible hw hs.1 hl hk), ?_⟩
    have hK : (bitEncode i.2.2.2).length ≤ (bitEncode i).length :=
      (PolyRaw.length_encode_snd_le i.2.2).trans
        ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
    refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun t ht => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      exact (PolyRaw.length_encode_nat_mono (Nat.le_of_succ_le (hk j))).trans hK
    · simpa using (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)

end Helpers

/-- **`1|prec(l); pᵢ = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem precedenceTimeLagMakespan_mem_NP :
    precedenceTimeLagMakespanDec ∈ Cslib.Complexity.NP := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan

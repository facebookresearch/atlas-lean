/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Precedence-constrained unit-task tardiness belongs to NP

This module proves `precedenceUnitTaskTardiness_mem_NP`. A certificate lists the start times of
the tasks in the order of the instance. The verifier checks, on the decoded instance and
certificate, that the instance is well-formed, that the start times are distinct and obey the
precedence constraints, and that the total tardiness is at most the bound `K`. In a well-formed
instance, a schedule of weighted tardiness at most `K` starts each task by `K` plus its deadline,
so a yes-instance has an accepted certificate of polynomially bounded encoded length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness

open MetaMathlibExt BitstringEncoding
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline IsOneProcessorSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := PrecedenceUnitTaskTardinessInstance

/-- The test of a list `q.2` of start times for the instance `q.1`. The first two lines check that
the list has one entry per task and distinct entries, that the tasks have length and weight `1` and
positive deadlines, and that the bound `K` is positive. The next three check that every listed pair
names two tasks, the first of which starts earlier, and that the listed pairs are transitive; they
are then irreflexive too. The last line checks that the total tardiness is at most `K`. -/
private def check (q : Inst × List ℕ) : Bool :=
  decide (q.2.length = q.1.1.1.length) && decide (q.2.dedup = q.2) &&
  (q.1.1.1.all fun x => decide (x.1 = 1 ∧ x.2.1 = 1 ∧ 0 < x.2.2)) && decide (0 < q.1.1.2) &&
  (q.1.2.all fun p => decide (p.1 < q.2.length ∧ p.2 < q.2.length ∧
    q.2.getD p.1 0 < q.2.getD p.2 0) &&
      q.1.2.all fun r => !decide (p.2 = r.1) || decide ((p.1, r.2) ∈ q.1.2)) &&
  decide (((q.1.1.1.zip q.2).map fun x => x.2 + 1 - x.1.2.2).sum ≤ q.1.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

/-- The list of the start times `σ` of the tasks passes the test exactly when the instance is
well-formed and `σ` is a one-processor schedule that obeys the precedence constraints and has
weighted tardiness at most `K`. -/
private theorem check_ofFn (i : Inst) (σ : Task i.1 → ℕ) : check (i, List.ofFn σ) = true ↔
    WellFormed i ∧ IsOneProcessorSchedule (taskLength i.1) σ ∧
      (∀ t t', Prec i t t' → σ t + taskLength i.1 t ≤ σ t') ∧
      ∑ t ∈ Finset.univ.filter (fun t => deadline i.1 t < σ t + taskLength i.1 t),
        (σ t + taskLength i.1 t - deadline i.1 t) * weight i.1 t ≤ i.1.2 := by
  by_cases hu : ∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1
  swap
  · refine iff_of_false (fun h => hu ?_) fun h => hu h.1.2.1
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact fun x hx => ⟨(h.1.1.1.2 x hx).1, (h.1.1.1.2 x hx).2.1⟩
  have hl t : taskLength i.1 t = 1 := (hu _ (List.get_mem _ t)).1
  have hw t : weight i.1 t = 1 := (hu _ (List.get_mem _ t)).2
  have hcost : ((i.1.1.zip (List.ofFn σ)).map fun x => x.2 + 1 - x.1.2.2).sum =
      ∑ t ∈ Finset.univ.filter (fun t => deadline i.1 t < σ t + 1),
        (σ t + 1 - deadline i.1 t) := by
    rw [Finset.sum_filter_of_ne fun t _ h => by omega, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) (by simp [deadline]))
  have hget {k : ℕ} (hk : k < i.1.1.length) : (List.ofFn σ).getD k 0 = σ ⟨k, hk⟩ := by
    simp [List.getD, hk]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_ofFn,
    List.dedup_eq_self, List.nodup_ofFn, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, ← imp_iff_not_or, hcost, hl, hw, mul_one, true_and, WellFormed,
    SequencingToMinimizeWeightedTardiness.WellFormed, IsOneProcessorSchedule, Nat.succ_le_iff]
  constructor
  · rintro ⟨⟨⟨⟨hs, hj⟩, hK⟩, hp⟩, hc⟩
    have ho t t' (h : Prec i t t') : σ t < σ t' := by
      simpa only [hget t.isLt, hget t'.isLt] using (hp _ h).1.2.2
    exact ⟨⟨⟨fun x hx => by simp [hj x hx], hK⟩, hu, fun p h => ⟨(hp p h).1.1, (hp p h).1.2.1⟩,
      { irrefl := fun t h => (ho t t h).false, trans := fun _ _ _ h k => (hp _ h).2 _ k rfl }⟩,
      ⟨hs, fun _ _ h => h⟩, ho, hc⟩
  · rintro ⟨⟨⟨hj, hK⟩, -, hp, hT⟩, ⟨hs, -⟩, ho, hc⟩
    refine ⟨⟨⟨⟨hs, fun x hx => ⟨(hu x hx).1, (hu x hx).2, (hj x hx).2.2⟩⟩, hK⟩, fun p h =>
      ⟨⟨(hp p h).1, (hp p h).2, ?_⟩, fun r k he => ?_⟩⟩, hc⟩
    · rw [hget (hp p h).1, hget (hp p h).2]
      exact ho _ _ h
    · exact hT.trans ⟨p.1, (hp p h).1⟩ ⟨p.2, (hp p h).2⟩ ⟨r.2, (hp r k).2⟩ h
        (by simpa [Prec, he] using k)

/-- If every start time `σ t` is at most `K` plus the deadline of the task `t`, then the list of the
start times has an encoding of length at most `L * (2 * L + 1)`, for `L` the length of the encoding
of the instance. -/
private theorem length_encode_ofFn_le {i : Inst} {σ : Task i.1 → ℕ}
    (h : ∀ t, σ t ≤ i.1.2 + deadline i.1 t) : (bitEncode (List.ofFn σ)).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have h₁ := PolyRaw.length_encode_prod i
  have h₂ := PolyRaw.length_encode_prod i.1
  have hn := PolyRaw.length_le_encode_list i.1.1
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; omega))
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
  have hd : (bitEncode (deadline i.1 t)).length ≤ (bitEncode i.1.1).length :=
    ((PolyRaw.length_encode_snd_le _).trans (PolyRaw.length_encode_snd_le _)).trans
      (PolyRaw.length_encode_mem_le (List.get_mem i.1.1 t))
  have := (PolyRaw.length_encode_nat_mono (h t)).trans (PolyRaw.length_encode_add_le _ _)
  omega

/-- **SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and unit tasks belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceUnitTaskTardiness_mem_NP :
    precedenceUnitTaskTardinessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod cn (polyCanonical_prod cn cn))) cn)
      (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod dn (polyDecodable_prod dn dn))) dn)
      (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i) (fun x => ?_)
    polyRaw_check (fun i c h => ?_) (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hi, σ, h⟩ => ?_
  · unfold precedenceUnitTaskTardinessDec
    cases bitDecode (α := Inst) x <;> simp
  · have hc : c.length = i.1.1.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1
    obtain ⟨σ, rfl⟩ : ∃ σ : Fin i.1.1.length → ℕ, List.ofFn σ = c :=
      hc ▸ ⟨c.get, List.ofFn_get c⟩
    obtain ⟨hi, hσ⟩ := (check_ofFn i σ).mp h
    exact ⟨hi, σ, hσ⟩
  · have hσ t : σ t ≤ i.1.2 + deadline i.1 t := by
      by_contra! hlt
      have hw : 0 < weight i.1 t := (hi.1.1 _ (List.get_mem _ t)).2.1
      have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, by omega⟩)).trans h.2.2
      have := (Nat.le_mul_of_pos_right _ hw).trans this
      omega
    exact ⟨_, (check_ofFn i σ).mpr ⟨hi, h⟩, by simpa using length_encode_ofFn_le hσ⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness

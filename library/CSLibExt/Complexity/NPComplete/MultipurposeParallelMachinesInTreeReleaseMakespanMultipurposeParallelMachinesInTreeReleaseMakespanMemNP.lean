/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Multipurpose parallel machine scheduling belongs to NP

* `multipurposeParallelMachinesInTreeReleaseMakespan_mem_NP` gives polynomial-time
  verification with a polynomially bounded certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan

open PrecedenceConstrainedScheduling (Task taskLength Prec)
open ParallelMachinesInTreeReleaseMakespan (releaseDate)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Instance := MultipurposeParallelMachinesInTreeReleaseMakespanInstance

attribute [local fun_prop] PolyRaw.le

/-- The start time that the list `c` gives to job `t`: the first component of entry `t`, and `0`
when `c` has no entry `t`. -/
private def start (c : List (ℕ × ℕ)) (t : ℕ) : ℕ := (c.getD t (0, 0)).1

/-- The machine that the list `c` gives to job `t`: the second component of entry `t`, and `0`
when `c` has no entry `t`. -/
private def machine (c : List (ℕ × ℕ)) (t : ℕ) : ℕ := (c.getD t (0, 0)).2

/-- The test, for numbers `a` and `b`, that `(a, b)` is a listed precedence pair of `i` and that no
job `c` of `i` has both `(a, c)` and `(c, b)` listed. -/
private def immediate (i : Instance) (a b : ℕ) : Bool :=
  decide ((a, b) ∈ i.1.1.2.2.1) && (List.range i.1.1.1.length).all fun c =>
    !(decide ((a, c) ∈ i.1.1.2.2.1) && decide ((c, b) ∈ i.1.1.2.2.1))

/-- The test that the instance `i` is well-formed. -/
private def checkInstance (i : Instance) : Bool :=
  (i.1.1.1.all fun l => decide (l = 1)) && decide (0 < i.1.1.2.1) && decide (0 < i.1.1.2.2.2) &&
  (i.1.1.2.2.1.all fun p => decide (p.1 < i.1.1.1.length) && decide (p.2 < i.1.1.1.length)) &&
  ((List.range i.1.1.1.length).all fun a => !decide ((a, a) ∈ i.1.1.2.2.1)) &&
  ((List.range i.1.1.1.length).all fun a => (List.range i.1.1.1.length).all fun b =>
    (List.range i.1.1.1.length).all fun c => !decide ((a, b) ∈ i.1.1.2.2.1) ||
      (!decide ((b, c) ∈ i.1.1.2.2.1) || decide ((a, c) ∈ i.1.1.2.2.1))) &&
  decide (i.1.2.length = i.1.1.1.length) &&
  ((List.range i.1.1.1.length).all fun t => (List.range i.1.1.1.length).all fun a =>
    (List.range i.1.1.1.length).all fun b =>
      !immediate i t a || (!immediate i t b || decide (a = b))) &&
  decide (i.2.length = i.1.1.1.length) &&
  (i.2.all fun μ => !μ.isEmpty && μ.all fun k => decide (k < i.1.1.2.1))

/-- The test that starting every job `t` of the instance `i` at time `start c t` on machine
`machine c t` is a feasible schedule. -/
private def checkSchedule (i : Instance) (c : List (ℕ × ℕ)) : Bool :=
  (List.range i.1.1.1.length).all fun t =>
    decide (machine c t ∈ i.2.getD t []) && decide (i.1.2.getD t 0 ≤ start c t) &&
    decide (start c t + i.1.1.1.getD t 0 ≤ i.1.1.2.2.2) &&
    (List.range i.1.1.1.length).all fun u =>
      (decide (t = u) || (!decide (machine c t = machine c u) ||
        (decide (start c t + i.1.1.1.getD t 0 ≤ start c u) ||
          decide (start c u + i.1.1.1.getD u 0 ≤ start c t)))) &&
      (!decide ((t, u) ∈ i.1.1.2.2.1) || decide (start c t + i.1.1.1.getD t 0 ≤ start c u))

private theorem polyRaw_check :
    PolyRaw fun z : Instance × List (ℕ × ℕ) => checkInstance z.1 && checkSchedule z.1 z.2 := by
  unfold checkInstance checkSchedule immediate start machine
  fun_prop

private theorem forall_mem_range {n : ℕ} {P : ℕ → Prop} :
    (∀ t ∈ List.range n, P t) ↔ ∀ t : Fin n, P t := by
  simp [Fin.forall_iff]

private theorem checkInstance_iff (i : Instance) : checkInstance i = true ↔ WellFormed i := by
  have him (a b : Task i.1.1) : immediate i a b = true ↔
      PrecedenceConstrainedSchedulingOpposingForests.ImmediatePredecessor i.1.1 a b := by
    simp [immediate, PrecedenceConstrainedSchedulingOpposingForests.ImmediatePredecessor, Prec,
      Fin.forall_iff, ← imp_iff_not_or]
  have ho : IsStrictOrder (Task i.1.1) (Prec i.1.1) ↔ (∀ a, ¬ Prec i.1.1 a a) ∧
      ∀ a b c, Prec i.1.1 a b → Prec i.1.1 b c → Prec i.1.1 a c :=
    ⟨fun h => ⟨h.irrefl, h.trans⟩, fun h => { irrefl := h.1, trans := h.2 }⟩
  simp only [checkInstance, Bool.and_eq_true, List.all_eq_true, forall_mem_range, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, him, decide_eq_true_eq, ← imp_iff_not_or,
    List.isEmpty_iff, Fin.val_inj, WellFormed, ParallelMachinesInTreeReleaseMakespan.WellFormed,
    PrecedenceConstrainedScheduling.WellFormed, ho, Prec, ne_eq]
  tauto

private theorem checkSchedule_iff (i : Instance) (c : List (ℕ × ℕ)) :
    checkSchedule i c = true ↔
      (∀ t : Task i.1.1, machine c t ∈ eligible i t) ∧
      (∀ t u : Task i.1.1, t ≠ u → machine c t = machine c u →
        start c t + taskLength i.1.1 t ≤ start c u ∨
          start c u + taskLength i.1.1 u ≤ start c t) ∧
      (∀ t : Task i.1.1, releaseDate i.1 t ≤ start c t) ∧
      (∀ t u : Task i.1.1, Prec i.1.1 t u → start c t + taskLength i.1.1 t ≤ start c u) ∧
      ∀ t : Task i.1.1, start c t + taskLength i.1.1 t ≤ i.1.1.2.2.2 := by
  have hl (t : Task i.1.1) : i.1.1.1.getD t 0 = taskLength i.1.1 t :=
    List.getD_eq_getElem _ _ t.isLt
  simp only [checkSchedule, Bool.and_eq_true, List.all_eq_true, forall_mem_range, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, ← imp_iff_not_or, Fin.val_inj, hl,
    eligible, releaseDate, Prec, forall_and, or_iff_not_imp_left (a := _ = _), ne_eq]
  tauto

/-- An instance `i` with a feasible schedule has a list that passes `checkSchedule i` and whose
encoding has length at most `N * (6 * N + 3)`, where `N` is the length of the encoding of `i`. -/
private theorem exists_checkSchedule {i : Instance}
    (h : MultipurposeParallelMachinesInTreeReleaseMakespanFeasible i) :
    ∃ c, checkSchedule i c = true ∧ (bitEncode c).length ≤
      (Polynomial.X * (6 * Polynomial.X + 3) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨σ, a, he, h⟩ := h
  have hg (t : Task i.1.1) : (List.ofFn fun t => (σ t, a t)).getD t (0, 0) = (σ t, a t) := by
    simp
  refine ⟨List.ofFn fun t => (σ t, a t), (checkSchedule_iff _ _).mpr ?_, ?_⟩
  · simpa only [start, machine, hg] using ⟨he, h⟩
  · have h₁ := PolyRaw.length_encode_prod i
    have h₂ := PolyRaw.length_encode_prod i.1
    have h₃ := PolyRaw.length_encode_prod i.1.1
    have h₄ := PolyRaw.length_encode_prod i.1.1.2
    have h₅ := PolyRaw.length_encode_prod i.1.1.2.2
    have hn := PolyRaw.length_le_encode_list i.1.1.1
    refine (PolyRaw.length_encode_list_le _ (3 * (bitEncode i).length + 1) fun x hx => ?_).trans ?_
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
      have hs := PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans (h.2.2.2 t))
      have hm := (PolyRaw.length_encode_mem_le (he t)).trans
        (PolyRaw.length_encode_getD_le i.2 t [])
      rw [PolyRaw.encode_nil, List.length_nil] at hm
      rw [PolyRaw.length_encode_prod]
      dsimp only
      omega
    · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- **MPM PARALLEL MACHINES `PMPM|intree; p_i = 1; r_i|C_max` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem multipurposeParallelMachinesInTreeReleaseMakespan_mem_NP :
    multipurposeParallelMachinesInTreeReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_prod cl (polyCanonical_prod cn
      (polyCanonical_prod cp cn))) cl) (polyCanonical_list cl))
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_prod dl (polyDecodable_prod dn
      (polyDecodable_prod dp dn))) dl) (polyDecodable_list dl))
    cp dp (P := fun i => WellFormed i ∧ MultipurposeParallelMachinesInTreeReleaseMakespanFeasible i)
    (fun x => ?_) polyRaw_check (fun i c h => ?_)
    (Polynomial.X * (6 * Polynomial.X + 3)) fun i h => ?_
  · unfold multipurposeParallelMachinesInTreeReleaseMakespanDec
    cases bitDecode (α := Instance) x <;> simp
  · rw [Bool.and_eq_true, checkInstance_iff, checkSchedule_iff] at h
    exact ⟨h.1, _, _, h.2⟩
  · obtain ⟨c, hc, hb⟩ := exists_checkSchedule h.2
    exact ⟨c, by rw [(checkInstance_iff i).mpr h.1, hc, Bool.and_self], hb⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan

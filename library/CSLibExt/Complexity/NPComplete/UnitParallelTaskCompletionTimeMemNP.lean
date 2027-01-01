/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UNIT-TIME PARALLEL-TASK SCHEDULING, TOTAL COMPLETION TIME (P|sizeⱼ, pⱼ = 1|∑ Cⱼ) belongs to NP
-/
module

public import CSLibExt.Complexity.NPComplete.UnitParallelTaskCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound belongs to NP

A certificate is the list `s` of the start times of the tasks. The check `check i s` asks that the
instance `(m, q, K)` is well formed, that `s` gives one start time per task, that at each start
time `t` in `s` the tasks started at `t` need at most `m` processors in total (`load`), and that
the total completion time `∑ⱼ (sⱼ + 1)` is at most `K`. Every start time of a schedule whose total
completion time is at most `K` is below `K`, so the certificate stays short when `m` and `K` are
large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  schedule whose total completion time is at most `K` (no task starts at a time that `s` does not
  contain), and a well-formed instance with such a schedule passes the certificate of its start
  times, which has at most `ℓ (2 ℓ + 1)` bits when the instance has `ℓ` bits
  (`length_certificate_le`).
* `polyCheck`: the check is a raw polynomial-time map of the instance and the certificate.
* `unitParallelTaskCompletionTime_mem_NP`: UNIT-TIME PARALLEL-TASK SCHEDULING with total completion
  time bound belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_list polyDecodable_nat polyDecodable_prod)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-! ### The check on decoded instances -/

/-- The certificate: the start time of each task. -/
private abbrev Certificate := List ℕ

-- The total size of the tasks started at time `t`, for sizes `qs` and start times `ss` read in
-- lockstep.
private def load (t : ℕ) (qs ss : List ℕ) : ℕ :=
  ((qs.zip ss).map fun p => if p.2 = t then p.1 else 0).sum

/-- The check of a certificate against a decoded instance `(m, q, K)`: the instance is well
formed, there is one start time per task, the tasks started at each start time that occurs need at
most `m` processors in total, and the total completion time is at most `K`. -/
private def check (i : UnitParallelTaskInstance) (s : Certificate) : Bool :=
  decide (0 < i.1) && i.2.1.all (fun q => decide (0 < q) && decide (q ≤ i.1)) &&
    decide (0 < i.2.2) && decide (i.2.1.length = s.length) &&
    s.all (fun t => decide (load t i.2.1 s ≤ i.1)) && decide ((s.map (· + 1)).sum ≤ i.2.2)

-- The load of a schedule given as a function on the tasks is the total size of the tasks it
-- starts at `t`.
private theorem load_ofFn (t : ℕ) (qs : List ℕ) (f : Fin qs.length → ℕ) :
    load t qs (List.ofFn f) = (Finset.univ.filter fun j => f j = t).sum fun j => qs.get j := by
  rw [Finset.sum_filter, ← List.sum_ofFn, load]
  exact congrArg List.sum (List.ext_getElem (by simp) (by simp))

-- No task is started at a time that the start times do not contain.
private theorem load_eq_zero {t : ℕ} (qs ss : List ℕ) (h : t ∉ ss) : load t qs ss = 0 := by
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact ite_eq_right fun ht : p.2 = t => h (ht ▸ (List.of_mem_zip hp).2)

-- A list as the function on its positions.
private theorem eq_ofFn_get {n : ℕ} (s : List ℕ) (hl : n = s.length) :
    s = List.ofFn fun j : Fin n => s.get (j.cast hl) := by
  subst hl
  exact (List.ofFn_get s).symm

/-- **Soundness.** A passing certificate gives a well-formed instance with a schedule whose total
completion time is at most `K`. -/
private theorem check_sound {i : UnitParallelTaskInstance} {s : Certificate}
    (h : check i s = true) : WellFormed i ∧ UnitParallelTaskCompletionTimeFeasible i := by
  obtain ⟨m, qs, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, hqs⟩, hK⟩, hl⟩, hload⟩, htot⟩ := h
  have hs := eq_ofFn_get s hl
  refine ⟨⟨hm, fun q hq => ?_, hK⟩, fun j => s.get (j.cast hl), fun t => ?_, ?_⟩
  · simpa using hqs q hq
  · dsimp only
    rw [← load_ofFn t qs (fun j => s.get (j.cast hl)), ← hs]
    by_cases ht : t ∈ s
    · exact hload t ht
    · rw [load_eq_zero qs s ht]
      exact Nat.zero_le _
  · dsimp only
    have hsum : (s.map (· + 1)).sum = ∑ j : Fin qs.length, (s.get (j.cast hl) + 1) := by
      conv_lhs => rw [hs]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    exact hsum ▸ htot

/-- **Completeness.** A well-formed instance with a schedule whose total completion time is at
most `K` passes the certificate of its start times. -/
private theorem check_complete {i : UnitParallelTaskInstance} (hw : WellFormed i)
    {f : Fin i.2.1.length → ℕ}
    (hload : ∀ t, ((Finset.univ.filter fun j => f j = t).sum fun j => i.2.1.get j) ≤ i.1)
    (htot : ∑ j, (f j + 1) ≤ i.2.2) : check i (List.ofFn f) = true := by
  obtain ⟨m, qs, K⟩ := i
  obtain ⟨hm, hqs, hK⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_ofFn]
  refine ⟨⟨⟨⟨⟨hm, fun q hq => by simpa using hqs q hq⟩, hK⟩, trivial⟩, fun t _ => ?_⟩, ?_⟩
  · rw [load_ofFn]
    exact hload t
  · rw [List.map_ofFn, List.sum_ofFn]
    exact htot

/-! ### The check is polynomial-time and its certificate is short -/

-- The check of a certificate against an instance is raw polynomial-time.
private theorem polyCheck :
    PolyRaw fun z : UnitParallelTaskInstance × Certificate => check z.1 z.2 := by
  have hz : PolyRaw fun y : (UnitParallelTaskInstance × Certificate) × ℕ =>
      y.1.1.2.1.zip y.1.2 :=
    PolyRaw.comp (f := fun y : (UnitParallelTaskInstance × Certificate) × ℕ =>
      (y.1.1.2.1, y.1.2)) (by fun_prop) PolyRaw.zip
  simp only [check, load]
  fun_prop

/-- **The certificate is short.** If the start times `f` of the tasks of an instance `i = (m, q, K)`
have total completion time `∑ⱼ (f j + 1)` at most `K`, then their list has an encoding of at most
`ℓ (2 ℓ + 1)` bits, where `ℓ` is the length of the encoding of `i`. -/
private theorem length_certificate_le {i : UnitParallelTaskInstance} {f : Fin i.2.1.length → ℕ}
    (htot : ∑ j, (f j + 1) ≤ i.2.2) :
    (bitEncode (List.ofFn f)).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hn := PolyRaw.length_le_encode_list i.2.1
  have hi : (bitEncode i).length =
      2 * i.1.size + 1 + (2 * (bitEncode i.2.1).length + 1 + i.2.2.size) := by
    simp [PolyRaw.encode_prod]
  refine (list_nat_encode_length_le _ i.2.2.size fun a ha => ?_).trans
    (Nat.mul_le_mul (by simp; omega) (by omega))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact Nat.size_le_size ((Nat.le_succ _).trans
    ((Finset.single_le_sum (f := fun j => f j + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans htot))

/-- **UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound (`P|sizeⱼ, pⱼ = 1|∑ Cⱼ`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem unitParallelTaskCompletionTime_mem_NP :
    unitParallelTaskCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ UnitParallelTaskCompletionTimeFeasible i) (fun x => ?_)
    polyCheck (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold unitParallelTaskCompletionTimeDec
    cases bitDecode (α := UnitParallelTaskInstance) x <;> simp
  · rintro i ⟨hw, f, hload, htot⟩
    exact ⟨List.ofFn f, check_complete hw hload htot, by simpa using length_certificate_le htot⟩

end MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

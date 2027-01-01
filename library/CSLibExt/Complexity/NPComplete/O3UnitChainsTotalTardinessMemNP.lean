/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Three-machine unit-time open shop with chains and total tardiness belongs to NP

A certificate lists the three start times of each job. The check on the decoded instance and this
list tests that the arcs are distinct and name jobs, that no two of them share a source or a target,
that the start times on each machine and those of each job are distinct, that every operation of an
arc's source starts before every operation of its target, and that the total tardiness is at most
`K`. It does not test for cycles: start times increase strictly along the arcs, which rules them
out. Membership in NP then follows from `mem_NP_of_polyRaw`.

There is no need to remove idle time: in a schedule of total tardiness at most `K`, every start
time of a job with due date `d` is less than `d + K`. This bounds the encoded length of the
certificate that `complete` builds from the schedule.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsTotalTardiness

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)

/-! ### The check on decoded values -/

/-- The start time on machine `k` in row `j` of the list `c`, or `0` if `c` has no row `j`. -/
private def start (c : List (ℕ × ℕ × ℕ)) (k : Fin 3) (j : ℕ) : ℕ :=
  ![(c.getD j (0, 0, 0)).1, (c.getD j (0, 0, 0)).2.1, (c.getD j (0, 0, 0)).2.2] k

/-- The test of an instance `z.1 = (d, chains, K)` against a list `z.2` of rows of start times: the
arcs, then the start times of each job and on each machine, then the total tardiness. -/
private def check (z : F3UnitChainsLateJobsInstance × List (ℕ × ℕ × ℕ)) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) &&
  (z.1.2.1.all fun a => decide (a.1 < z.1.1.length ∧ a.2 < z.1.1.length) &&
    (z.1.2.1.all fun b => decide (a = b) || !decide (a.1 = b.1) && !decide (a.2 = b.2)) &&
    decide (∀ k l, start z.2 k a.1 < start z.2 l a.2)) &&
  ((List.range z.1.1.length).all fun i =>
    decide (∀ k l, decide (k = l) || !decide (start z.2 k i = start z.2 l i)) &&
    (List.range z.1.1.length).all fun j =>
      decide (∀ k, decide (i = j) || !decide (start z.2 k i = start z.2 k j))) &&
  decide (((List.range z.1.1.length).map fun j =>
    (Finset.univ.sup fun k => start z.2 k j + 1) - z.1.1.getD j 0).sum ≤ z.1.2.2)

section PolyRaw

variable {α : Type} [BitstringEncoding α]

-- For raw polynomial-time `c` and `j`, looking up a start time is raw polynomial-time.
@[local fun_prop]
private theorem polyRaw_start {c : α → List (ℕ × ℕ × ℕ)} {j : α → ℕ} (hc : PolyRaw c)
    (hj : PolyRaw j) (k : Fin 3) : PolyRaw fun a => start (c a) k (j a) := by
  fin_cases k <;> dsimp [start] <;> fun_prop

-- If the test of `p a k` is raw polynomial-time for each of the three `k`, so is that of
-- `∀ k, p a k`.
@[local fun_prop]
private theorem polyRaw_forall {p : α → Fin 3 → Prop} [∀ a k, Decidable (p a k)]
    (h : ∀ k, PolyRaw fun a => decide (p a k)) : PolyRaw fun a => decide (∀ k, p a k) :=
  (((h 0).and_comp (h 1)).and_comp (h 2)).congr fun a => by
    simp [Fin.forall_fin_succ, Bool.and_assoc]

-- If `f a k` is raw polynomial-time in `a` for each of the three `k`, so is its maximum over `k`.
@[local fun_prop]
private theorem polyRaw_sup {f : α → Fin 3 → ℕ} (h : ∀ k, PolyRaw fun a => f a k) :
    PolyRaw fun a => Finset.univ.sup (f a) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  refine PolyRaw.congr (f := fun a => f a 0 + (f a 1 - f a 0) +
    (f a 2 - (f a 0 + (f a 1 - f a 0)))) (by fun_prop) fun a => ?_
  simp [Fin.univ_succ]
  omega

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

end PolyRaw

/-! ### Correctness and size of the certificate -/

-- The check accepts `c` exactly when the arcs form chains and the start times that `c` lists are a
-- schedule of total tardiness at most `K`.
private theorem check_iff {i : F3UnitChainsLateJobsInstance} {c : List (ℕ × ℕ × ℕ)} :
    check (i, c) = true ↔ WellFormed i ∧
      IsUnitOpenShopSchedule 3 i.1.length i.2.1 (fun k j => start c k j) ∧
      ∑ j, (completionTime (fun _ _ => 1) (fun j k => start c k j) j - i.1.get j) ≤ i.2.2 := by
  have hsum : ∑ j : Fin i.1.length,
      (completionTime (fun _ _ => 1) (fun j k => start c k j) j - i.1.get j) =
        ((List.range i.1.length).map fun j =>
          (Finset.univ.sup fun k => start c k j + 1) - i.1.getD j 0).sum := by
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun j =>
      (Finset.univ.sup fun k => start c k j + 1) - i.1.getD j 0) _)
    simp [completionTime]
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, hsum]
  constructor
  · rintro ⟨⟨⟨hn, ha⟩, hs⟩, hK⟩
    refine ⟨⟨hn, fun a h => (ha a h).1.1,
      fun a h b hb e => ((ha a h).1.2 b hb).resolve_right (·.1 e),
      fun a h b hb e => ((ha a h).1.2 b hb).resolve_right (·.2 e), fun j hj => ?_⟩,
      ⟨fun k i j e => Fin.ext (((hs i i.2).2 j j.2 k).resolve_right (· e)),
      fun j k l e => ((hs j j.2).1 k l).resolve_right (· e), fun i j h => (ha _ h).2⟩, hK⟩
    have h := hj.lift (p := (· < ·)) (start c 0) fun a b h => (ha _ h).2 0 0
    exact lt_irrefl _ (Relation.transGen_eq_self (r := ((· < ·) : ℕ → ℕ → Prop)) ▸ h)
  · rintro ⟨⟨hn, hb, h1, h2, -⟩, ⟨hm, hj, hp⟩, hK⟩
    refine ⟨⟨⟨hn, fun a ha => ⟨⟨hb a ha, fun b hb => ?_⟩,
      hp ⟨_, (hb a ha).1⟩ ⟨_, (hb a ha).2⟩ ha⟩⟩, fun i hi => ⟨fun k l => ?_, fun j hj k => ?_⟩⟩, hK⟩
    · exact or_iff_not_imp_left.mpr fun e => ⟨(e <| h1 a ha b hb ·), (e <| h2 a ha b hb ·)⟩
    · exact or_iff_not_imp_left.mpr fun e h => e (hj ⟨i, hi⟩ h)
    · exact or_iff_not_imp_left.mpr fun e h => e (congrArg Fin.val (@hm k ⟨i, hi⟩ ⟨j, hj⟩ h))

-- If the arcs of `i` form chains and `σ` is a schedule of total tardiness at most `K`, then the
-- check accepts some list of encoded length at most `L (10 L + 5)`, where `L` is that of `i`.
private theorem complete {i : F3UnitChainsLateJobsInstance} (hw : WellFormed i)
    {σ : Fin 3 → Fin i.1.length → ℕ} (hs : IsUnitOpenShopSchedule 3 i.1.length i.2.1 σ)
    (hc : ∑ j, (completionTime (fun _ _ => 1) (fun j k => σ k j) j - i.1.get j) ≤ i.2.2) :
    ∃ c, check (i, c) = true ∧
      (bitEncode c).length ≤ (bitEncode i).length * (10 * (bitEncode i).length + 5) := by
  refine ⟨List.ofFn fun j => (σ 0 j, σ 1 j, σ 2 j), check_iff.mpr ?_, ?_⟩
  · have h (k : Fin 3) (j : Fin i.1.length) :
        start (List.ofFn fun j => (σ 0 j, σ 1 j, σ 2 j)) k j = σ k j := by
      fin_cases k <;> simp [start]
    simpa only [h] using ⟨hw, hs, hc⟩
  · have hn := PolyRaw.length_le_encode_list i.1
    have hi := PolyRaw.length_encode_prod i
    have hi' := PolyRaw.length_encode_prod i.2
    refine (PolyRaw.length_encode_list_le _ (5 * (bitEncode i).length + 2) ?_).trans ?_
    · rw [List.forall_mem_ofFn_iff]
      intro j
      have h (k : Fin 3) : (bitEncode (σ k j)).length ≤ (bitEncode i).length := by
        have h1 : σ k j + 1 ≤ completionTime (fun _ _ => 1) (fun j k => σ k j) j :=
          Finset.le_sup (f := fun k => σ k j + 1) (Finset.mem_univ k)
        have h2 := (Finset.single_le_sum (f := fun j =>
          completionTime (fun _ _ => 1) (fun j k => σ k j) j - i.1.get j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hc
        have h3 := PolyRaw.length_encode_nat_mono (show σ k j ≤ i.1.get j + i.2.2 by omega)
        have h4 := PolyRaw.length_encode_add_le (i.1.get j) i.2.2
        have h5 := PolyRaw.length_encode_mem_le (List.get_mem i.1 j)
        omega
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp only [PolyRaw.length_encode_prod]
      omega
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- **OPEN SHOP `O3|p_ij=1;chains|ΣT_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o3UnitChainsTotalTardiness_mem_NP :
    o3UnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := F3UnitChainsLateJobsInstance)
    (P := fun i => WellFormed i ∧ O3UnitChainsTotalTardinessFeasible i)
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    (fun x => ?_) polyRaw_check (fun i c h => ?_)
    (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) fun i hi => ?_
  · unfold o3UnitChainsTotalTardinessDec
    cases bitDecode (α := F3UnitChainsLateJobsInstance) x <;> simp
  · obtain ⟨hw, h⟩ := check_iff.mp h
    exact ⟨hw, _, h⟩
  · obtain ⟨hw, σ, hs, hc⟩ := hi
    simpa using complete hw hs hc

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsTotalTardiness

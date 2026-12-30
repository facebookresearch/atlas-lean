/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES

This module proves that SAT has a polynomial-time many-one reduction to
`P2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`, the decision problem
`twoProcessorConcurrencyUnitChainsReleaseMakespanDec` of
`CSLibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanDefs`.

Source:
P. Brucker, S. Knust, D. Roper and Y. Zinder, "Scheduling UET task systems with concurrency on
two parallel identical processors", Mathematical Methods of Operations Research 52 (2000),
369-387, doi:10.1007/s001860000089 (the full text was not available to us);
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Table 11.5
(`MPT2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`, NP-hard in the strong sense, Brucker et al.).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespan

open Finset Relation
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open ResourceConstrainedScheduling (Task req running)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound (Prec)
open ResourceConstrainedSchedulingForestPrecedence (ImmediatePredecessor)
open TwoProcessorUnitSizeChainsMaxLateness (TwoProcessorUnitSizeChainsMaxLatenessFeasible intOf
  satDec_polyManyOneRed_twoProcessorUnitSizeChainsMaxLateness
  twoProcessorUnitSizeChainsMaxLatenessDec)

/-! ### The order of the chains -/

private abbrev Arc (A : List (ℕ × ℕ)) (i j : ℕ) : Prop := (i, j) ∈ A

-- One round of a search from `q.2` along the arcs `q.1`: the start, and the heads of the arcs whose
-- tails are in `R`.
private def step (q : List (ℕ × ℕ) × ℕ) (R : List ℕ) : List ℕ :=
  q.2 :: (q.1.filter fun p => p.1 ∈ R).map Prod.snd

-- The task `v` and the tasks to which arcs of `A` lead from `v`.
private def reach (A : List (ℕ × ℕ)) (v : ℕ) : List ℕ := (step (A, v))^[A.length] [v]

-- The pairs `(c, a)` for which arcs of `A` lead from `a` to `c`.
private def order (A : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  A.flatMap fun p => (reach A p.2).map fun c => (c, p.1)

private theorem mem_step {A : List (ℕ × ℕ)} {v c : ℕ} {R : List ℕ} :
    c ∈ step (A, v) R ↔ c = v ∨ ∃ x ∈ R, Arc A x c := by
  simp [step, and_comm]

private theorem mem_reach {A : List (ℕ × ℕ)} (hA : ∀ i, ¬ TransGen (Arc A) i i) {v c : ℕ} :
    c ∈ reach A v ↔ ReflTransGen (Arc A) v c := by
  classical
  unfold reach
  constructor
  · generalize A.length = k
    induction k generalizing c with
    | zero => simp +contextual [ReflTransGen.refl]
    | succ k ih =>
      rw [Function.iterate_succ_apply', mem_step]
      rintro (rfl | ⟨x, hx, h⟩)
      · exact .refl
      · exact (ih hx).tail h
  · -- The arcs that can come before `c` bound the number of rounds it takes to find `c`.
    intro h
    suffices H : ∀ k, #{p ∈ A.toFinset | ReflTransGen (Arc A) p.2 c} ≤ k →
        c ∈ (step (A, v))^[k] [v] from H _ ((card_filter_le ..).trans A.toFinset_card_le)
    induction h with
    | refl => rintro (_ | k) - <;> simp [Function.iterate_succ_apply', mem_step]
    | @tail x c _ hxc ih =>
      intro k hk
      have hlt : #{p ∈ A.toFinset | ReflTransGen (Arc A) p.2 x} <
          #{p ∈ A.toFinset | ReflTransGen (Arc A) p.2 c} := by
        refine card_lt_card ((ssubset_iff_of_subset
          (monotone_filter_right _ fun p _ hp => hp.tail hxc)).mpr ⟨(x, c), ?_, ?_⟩)
        · simp [hxc, ReflTransGen.refl]
        · simp only [mem_filter, not_and]
          exact fun _ h => hA c (.tail' h hxc)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      rw [Function.iterate_succ_apply', mem_step]
      exact .inr ⟨x, ih k (by omega), hxc⟩

private theorem mem_order {A : List (ℕ × ℕ)} (hA : ∀ i, ¬ TransGen (Arc A) i i) {a c : ℕ} :
    (c, a) ∈ order A ↔ TransGen (Arc A) a c := by
  simp [order, mem_reach hA, TransGen.head'_iff]

private theorem swap_mem_order {A : List (ℕ × ℕ)} {a b : ℕ} (h : Arc A a b) :
    (b, a) ∈ order A := by
  refine List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
  unfold reach
  cases A.length <;> simp [Function.iterate_succ_apply', mem_step]

/-! ### Time reversal -/

-- The reduction starts from the instances of `P2|chains; pᵢ = 1; sizeᵢ|L_max`.
private abbrev Source :=
  TwoProcessorUnitSizeChainsMaxLateness.TwoProcessorUnitSizeChainsMaxLatenessInstance

-- The time `d + K` by which a task of due date `d` has to end. It is `0`, a time by which no task
-- ends, when `d + K` is negative.
private def deadline (i : Source) (t : ℕ × ℕ × ℕ) : ℕ := t.2.1 + i.2.2.1 - (t.2.2 + i.2.2.2)

-- The sum of the deadlines, a time by which every task has to end.
private def horizon (i : Source) : ℕ := (i.1.map (deadline i)).sum

-- The instance seen backwards from the horizon. When two arcs share their tail or their head, it
-- has no processors and is therefore malformed.
private def reversed (i : Source) : TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance :=
  (((if (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map Prod.snd).Nodup then 2 else 0, 1, [2],
      i.1.map fun t => [t.1], horizon i), order i.2.1), i.1.map fun t => horizon i - deadline i t)

private theorem length_reversed (i : Source) :
    (reversed i).1.1.2.2.2.1.length = i.1.length := List.length_map _

private theorem req_reversed (i : Source) (t : Task (reversed i).1.1) :
    req (reversed i).1.1 t 0 = (i.1.get (t.cast (length_reversed i))).1 := by
  rw [req, List.getD_eq_getElem _ _ t.2]
  simp only [reversed, List.getElem_map]
  rfl

private theorem releaseDate_reversed (i : Source) (t : Task (reversed i).1.1) :
    releaseDate (reversed i) t =
      horizon i - deadline i (i.1.get (t.cast (length_reversed i))) := by
  rw [releaseDate, List.getD_eq_getElem _ _ (by simpa [reversed] using t.2)]
  simp only [reversed, List.getElem_map]
  rfl

private theorem wellFormed_reversed (i : Source) :
    WellFormed (reversed i) ↔
      TwoProcessorUnitSizeChainsMaxLateness.WellFormed i ∧ 0 < horizon i := by
  have hlen := length_reversed i
  constructor
  · rintro ⟨⟨⟨-, -, -, -, -, hH⟩, hname, hord⟩, hm, -, -, hsize, -, hne, -⟩
    obtain ⟨h₁, h₂⟩ : (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map Prod.snd).Nodup := by
      by_contra h
      simp [reversed, h] at hm
    have hmem : ∀ a c, TransGen (Arc i.2.1) a c → (c, a) ∈ order i.2.1 := by
      intro a c h
      induction h with
      | single h => exact swap_mem_order h
      | @tail b c _ h ih =>
        have hb := hname _ ih
        have hc := hname _ (swap_mem_order h)
        exact hord.trans ⟨c, hc.1⟩ ⟨b, hb.1⟩ ⟨a, hb.2⟩ (swap_mem_order h) ih
    refine ⟨⟨by simpa [reversed] using hne, fun x hx => ?_, h₁.of_map, fun a ha => ?_,
      List.inj_on_of_nodup_map h₁, List.inj_on_of_nodup_map h₂, fun a h => ?_⟩, hH⟩
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
      simpa [req_reversed] using hsize (j.cast hlen.symm)
    · exact hlen ▸ (hname _ (swap_mem_order ha)).symm
    · exact hord.irrefl ⟨a, (hname _ (hmem a a h)).1⟩ (hmem a a h)
  · rintro ⟨⟨hne, hsize, hnd, hname, htail, hhead, hacyc⟩, hH⟩
    have hprec : ∀ t t' : Task (reversed i).1.1, Prec (reversed i).1 t t' ↔
        TransGen (Arc i.2.1) t' t := fun _ _ => mem_order hacyc
    -- An immediate predecessor in the reversed order is the head of an arc.
    have harc : ∀ t t', ImmediatePredecessor (reversed i).1 t t' → Arc i.2.1 t' t := by
      rintro t t' ⟨h, hno⟩
      obtain ⟨b, hb, h⟩ := TransGen.head'_iff.mp ((hprec _ _).mp h)
      rcases reflTransGen_iff_eq_or_transGen.mp h with h | h
      · rwa [h]
      · exact absurd ⟨(hprec t ⟨b, hlen ▸ (hname _ hb).2⟩).mpr h, (hprec _ _).mpr (.single hb)⟩
          (hno _)
    have hm : (reversed i).1.1.1 = 2 := ite_eq_left
      ⟨(List.nodup_map_iff_inj_on hnd).mpr htail, (List.nodup_map_iff_inj_on hnd).mpr hhead⟩
    have hord : IsStrictOrder (Task (reversed i).1.1) (Prec (reversed i).1) :=
      { irrefl := fun t h => hacyc _ ((hprec t t).mp h)
        trans := fun a b c h h' =>
          (hprec a c).mpr (((hprec b c).mp h').trans ((hprec a b).mp h)) }
    refine ⟨⟨⟨hm ▸ two_pos, one_pos, rfl, by simp [reversed], fun row hrow => ?_, hH⟩, ?_, hord⟩,
      hm, rfl, rfl, fun t => ?_, ⟨fun t a b ha hb => ?_, fun t a b ha hb => ?_⟩,
      by simpa [reversed] using hne, by simp [reversed]⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hrow
      refine ⟨rfl, fun k hk => ?_⟩
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      rcases hsize x hx with h | h <;> simp [reversed, h]
    · rintro ⟨c, a⟩ h
      have h := (mem_order hacyc).mp h
      obtain ⟨_, ha, -⟩ := TransGen.head'_iff.mp h
      obtain ⟨_, -, hc⟩ := TransGen.tail'_iff.mp h
      exact hlen.symm ▸ ⟨(hname _ hc).2, (hname _ ha).1⟩
    · rw [req_reversed]
      exact hsize _ (List.get_mem ..)
    · exact Fin.ext (congrArg Prod.fst (hhead _ (harc _ _ ha) _ (harc _ _ hb) rfl))
    · exact Fin.ext (congrArg Prod.snd (htail _ (harc _ _ ha) _ (harc _ _ hb) rfl))

private theorem deadline_le_horizon (i : Source) (j : Fin i.1.length) :
    deadline i (i.1.get j) ≤ horizon i :=
  List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem ..))

private theorem lt_deadline_iff (i : Source) (j : Fin i.1.length) (s : ℕ) :
    ((s + 1 : ℕ) : ℤ) - intOf (i.1.get j).2 ≤ intOf i.2.2 ↔ s < deadline i (i.1.get j) := by
  simp only [intOf, deadline]
  omega

private theorem sum_running (i : Source) (σ : Fin i.1.length → ℕ) (u : ℕ) :
    ∑ t ∈ running (reversed i).1.1 (fun t => σ (t.cast (length_reversed i))) u,
      req (reversed i).1.1 t 0 = ∑ j with σ j = u, (i.1.get j).1 := by
  refine sum_equiv (finCongr (length_reversed i)) (fun t => ?_) fun t _ => req_reversed i t
  simp only [running, mem_filter, mem_univ, true_and, finCongr_apply]
  omega

-- The tasks that start at `u` in the reversed schedule start together in the schedule `S`.
private theorem load_le_two {n H : ℕ} {S w : Fin n → ℕ} (hS : ∀ j, S j < H)
    (h : ∀ u, ∑ j with S j = u, w j ≤ 2) (u : ℕ) : ∑ j with H - 1 - S j = u, w j ≤ 2 := by
  refine (sum_le_sum_of_subset fun j hj => ?_).trans (h (H - 1 - u))
  have := hS j
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  omega

private theorem feasible_reversed {i : Source}
    (hi : TwoProcessorUnitSizeChainsMaxLateness.WellFormed i) (hr : WellFormed (reversed i)) :
    TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible (reversed i) ↔
      TwoProcessorUnitSizeChainsMaxLatenessFeasible i := by
  have hlen := length_reversed i
  have hle := deadline_le_horizon i
  obtain ⟨-, -, -, hname, -, -, hacyc⟩ := hi
  constructor
  · rintro ⟨σ, hrel, hD, -, hprec, hres⟩
    replace hD : ∀ t, σ t + 1 ≤ horizon i := hD
    refine ⟨fun j => horizon i - 1 - σ (j.cast hlen.symm), load_le_two (fun j => hD _) fun u => ?_,
      fun j k h => ?_, fun j => (lt_deadline_iff i j _).mpr ?_⟩
    · exact (sum_running i (fun j => σ (j.cast hlen.symm)) u).symm.trans_le (hres u 0 one_pos)
    · have h₁ := hprec (k.cast hlen.symm) (j.cast hlen.symm) (swap_mem_order h)
      have h₂ := hD (j.cast hlen.symm)
      dsimp only
      omega
    · have h₁ := hrel (j.cast hlen.symm)
      have h₂ := hD (j.cast hlen.symm)
      have h₃ := hle j
      rw [releaseDate_reversed, Fin.cast_cast, Fin.cast_eq_self] at h₁
      dsimp only
      omega
  · rintro ⟨S, hcap, harc, hd⟩
    simp only [lt_deadline_iff] at hd
    have hS : ∀ j, S j < horizon i := fun j => (hd j).trans_le (hle j)
    have hlt : ∀ (a : Fin i.1.length) (c : ℕ), TransGen (Arc i.2.1) a c →
        ∀ hc : c < i.1.length, S a < S ⟨c, hc⟩ := by
      intro a c h
      induction h with
      | single h => exact fun hc => harc a ⟨_, hc⟩ h
      | tail _ h ih =>
        exact fun hc => (ih (hname _ h).1).trans (harc ⟨_, (hname _ h).1⟩ ⟨_, hc⟩ h)
    have hload : ∀ u, ∑ t ∈ running (reversed i).1.1
        (fun t => horizon i - 1 - S (t.cast hlen)) u, req (reversed i).1.1 t 0 ≤ 2 := fun u =>
      (sum_running i (fun j => horizon i - 1 - S j) u).trans_le (load_le_two hS hcap u)
    refine ⟨fun t => horizon i - 1 - S (t.cast hlen), fun t => ?_, fun t => ?_, fun u => ?_,
      fun t t' h => ?_, fun u k hk => ?_⟩
    · have h₁ := hd (t.cast hlen)
      have h₂ := hle (t.cast hlen)
      rw [releaseDate_reversed]
      dsimp only
      omega
    · have := hS (t.cast hlen)
      change _ - _ + 1 ≤ horizon i
      omega
    · rw [hr.2.1, card_eq_sum_ones]
      refine (sum_le_sum fun t _ => ?_).trans (hload u)
      rcases hr.2.2.2.2.1 t with h | h <;> omega
    · have h₁ : S (t'.cast hlen) < S (t.cast hlen) :=
        hlt _ _ ((mem_order (a := t') (c := t) hacyc).mp h) (t.cast hlen).2
      have h₂ := hS (t.cast hlen)
      dsimp only
      omega
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      exact hload u

private theorem reversed_correct (i : Source) :
    TwoProcessorUnitSizeChainsMaxLateness.WellFormed i ∧
        TwoProcessorUnitSizeChainsMaxLatenessFeasible i ↔
      WellFormed (reversed i) ∧
        TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible (reversed i) := by
  constructor
  · rintro ⟨hi, hf⟩
    have hH : 0 < horizon i := by
      obtain ⟨S, -, -, hd⟩ := hf
      have h := (lt_deadline_iff i ⟨0, List.length_pos_iff.mpr hi.1⟩ _).mp (hd _)
      exact (Nat.zero_lt_of_lt h).trans_le (deadline_le_horizon i _)
    have hr := (wellFormed_reversed i).mpr ⟨hi, hH⟩
    exact ⟨hr, (feasible_reversed hi hr).mpr hf⟩
  · rintro ⟨hr, hf⟩
    have hi := ((wellFormed_reversed i).mp hr).1
    exact ⟨hi, (feasible_reversed hi hr).mp hf⟩

/-! ### Polynomial time -/

@[local fun_prop]
private theorem polyRaw_horizon : PolyRaw horizon :=
  (show PolyRaw fun i : Source => i.1.map (deadline i) by unfold deadline; fun_prop).comp .sum

@[local fun_prop]
private theorem polyRaw_reach : PolyRaw fun q : List (ℕ × ℕ) × ℕ => reach q.1 q.2 := by
  refine PolyRaw.iterate_ctx (c := fun q => [q.2]) (by fun_prop) .fst (by unfold step; fun_prop)
    ((Polynomial.X + 1) * (2 * Polynomial.X + 1)) fun q t _ => ?_
  -- A round lists the start and at most one number for each arc.
  obtain ⟨hl, hb⟩ : ((step q)^[t] [q.2]).length ≤ q.1.length + 1 ∧
      ∀ x ∈ (step q)^[t] [q.2], (bitEncode x).length ≤ (bitEncode q).length := by
    obtain _ | t := t
    · exact ⟨Nat.le_add_left 1 _, List.forall_mem_singleton.mpr (PolyRaw.length_encode_snd_le q)⟩
    rw [Function.iterate_succ_apply']
    refine ⟨by simpa [step] using List.length_filter_le _ q.1, ?_⟩
    simp only [step, List.mem_cons, List.mem_map, List.mem_filter]
    rintro _ (rfl | ⟨p, ⟨hp, -⟩, rfl⟩)
    · exact PolyRaw.length_encode_snd_le q
    · exact (PolyRaw.length_encode_snd_le p).trans
        ((PolyRaw.length_encode_mem_le hp).trans (PolyRaw.length_encode_fst_le q))
  have h₁ := PolyRaw.length_le_encode_list q.1
  have h₂ := PolyRaw.length_encode_fst_le q
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  exact (PolyRaw.length_encode_list_le _ _ hb).trans (Nat.mul_le_mul_right _ (by omega))

private theorem polyRaw_reversed : PolyRaw reversed := by
  unfold reversed order deadline
  simp only [← List.dedup_eq_self]
  fun_prop

/-- **SAT reduces to TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES
(`P2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`).** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker, Knust, Roper and Zinder (2000); Brucker (2007),
Table 11.5. -/
public theorem satDec_polyManyOneRed_twoProcessorConcurrencyUnitChainsReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorConcurrencyUnitChainsReleaseMakespanDec := by
  have hC := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hD := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine satDec_polyManyOneRed_twoProcessorUnitSizeChainsMaxLateness.trans
    ⟨fun x => bitEncode ((bitDecode (α := Source) x).elim (((0, 0, [], [], 0), []), []) reversed),
      (PolyRaw.decodeElim
        (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat hC))
          (polyCanonical_prod (polyCanonical_list hC) hC))
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat hD))
          (polyDecodable_prod (polyDecodable_list hD) hD))
        polyRaw_reversed _).comp polyEncode, fun x => ?_⟩
  simp only [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, bitDecode_bitEncode,
    twoProcessorUnitSizeChainsMaxLatenessDec]
  cases bitDecode (α := Source) x with
  | none => simp [WellFormed]
  | some i => exact decide_eq_decide.mpr (reversed_correct i)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespan

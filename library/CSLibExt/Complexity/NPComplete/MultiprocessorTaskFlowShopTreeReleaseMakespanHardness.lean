/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLatenessSatDecPolyManyOneRedMultiprocessorTaskFlowShopTreeLateness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to the unit-time MPT flow shop with tree precedence and release dates

`FMPT|tree; r_i; p_ij = 1|C_max` is `FMPT|tree; p_ij = 1|L_max` with time reversed. The reduction
from SAT to the latter problem is composed with the map that reverses the stages and the precedence
arcs and releases a job with deadline `D` at time `T - D`, where the horizon `T` is at least every
deadline and becomes the makespan bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor IsTreePrecedence dueDate bound
  MultiprocessorTaskFlowShopTreeLatenessInstance MultiprocessorTaskFlowShopTreeLatenessFeasible
  multiprocessorTaskFlowShopTreeLatenessDec
  satDec_polyManyOneRed_multiprocessorTaskFlowShopTreeLateness)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding

/-! ### Reversing a schedule -/

/-- Some schedule runs every operation of each job `j` within the time window `[lo j, hi j)`. -/
private def Fits (μ : List (List ℕ)) (prs : List (ℕ × ℕ)) {n : ℕ} (lo hi : Fin n → ℕ) : Prop :=
  ∃ σ : Fin n → Fin μ.length → ℕ, IsMPTPrecedenceSchedule μ prs σ ∧
    ∀ j s, lo j ≤ σ j s ∧ σ j s < hi j

private theorem prec_swap {prs : List (ℕ × ℕ)} {n : ℕ} {j k : Fin n} :
    Prec (prs.map Prod.swap) j k ↔ Prec prs k j := by
  simp [Prec]

/-- Running a schedule backwards from time `T` reverses the stages, the arcs and the windows. -/
private theorem Fits.reverse {μ : List (List ℕ)} {prs : List (ℕ × ℕ)} {n : ℕ} {lo hi : Fin n → ℕ}
    (h : Fits μ prs lo hi) (T : ℕ) (hT : ∀ j, hi j ≤ T) :
    Fits μ.reverse (prs.map Prod.swap) (fun j => T - hi j) fun j => T - lo j := by
  obtain ⟨σ, ⟨⟨hstage, hconf⟩, hprec⟩, hw⟩ := h
  let back (s : Fin μ.reverse.length) : Fin μ.length := (s.cast List.length_reverse).rev
  have hlt j s : σ j s < T := (hw j s).2.trans_le (hT j)
  refine ⟨fun j s => T - 1 - σ j (back s), ⟨⟨fun j s hs => ?_, fun j s k t hne hm => ?_⟩,
    fun j k hjk s => Finset.sup_le fun t _ => ?_⟩, fun j s => ?_⟩
  · have hv : (back ⟨s + 1, hs⟩).val + 1 = (back s).val := by
      simp only [List.length_reverse] at hs
      simp [back]
      omega
    have h := hstage j (back ⟨s + 1, hs⟩) (hv ▸ (back s).isLt)
    simp only [hv, Fin.eta] at h
    have := hlt j (back s)
    dsimp only
    omega
  · have hget (s) : μ.reverse.get s = μ.get (back s) := by
      simp [back, Nat.sub_sub, Nat.add_comm]
    rw [hget, hget] at hm
    have h := hconf j (back s) k (back t) (fun h => hne (by simpa [back] using h)) hm
    have := hlt j (back s)
    have := hlt k (back t)
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h ⊢
    omega
  · have h : σ k (back s) + 1 ≤ σ j (back t) :=
      Finset.sup_le_iff.mp (hprec k j (prec_swap.mp hjk) (back t)) (back s) (Finset.mem_univ _)
    have := hlt j (back t)
    dsimp only
    omega
  · have := hw j (back s)
    have := hT j
    dsimp only
    omega

/-! ### Reversing an instance -/

private abbrev Source := MultiprocessorTaskFlowShopTreeLatenessInstance

/-- The deadline `d + K` of a job with due date `d`, for the lateness bound `K`; it is `0` when
`d + K` is negative. -/
private def deadline (K : ℕ × ℕ) (job : List ℕ × ℕ × ℕ) : ℕ := job.2.1 + K.1 - (job.2.2 + K.2)

/-- The sum of the deadlines, a time no earlier than any of them. -/
private def horizon (i : Source) : ℕ := (i.2.2.1.map (deadline i.2.2.2.2)).sum

/-- The release-date instance whose schedules are those of `i` run backwards from the horizon. -/
private def mirror (i : Source) : MultiprocessorTaskFlowShopTreeReleaseMakespanInstance :=
  (i.1, i.2.1.reverse, i.2.2.1.map fun job => (job.1, horizon i - deadline i.2.2.2.2 job),
    i.2.2.2.1.map Prod.swap, horizon i)

private theorem lateness_iff_fits (i : Source) (hr : i.2.1 ≠ []) :
    MultiprocessorTaskFlowShopTreeLatenessFeasible i ↔
      Fits i.2.1 i.2.2.2.1 (fun _ => 0) fun j => deadline i.2.2.2.2 (i.2.2.1.get j) := by
  refine exists_congr fun σ => and_congr_right fun _ => forall_congr' fun j => ?_
  unfold dueDate bound deadline
  constructor
  · intro h s
    have : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)
    dsimp only
    omega
  · intro h
    have h₀ := h ⟨0, List.length_pos_iff.mpr hr⟩
    have : completionTime (fun _ _ => 1) σ j ≤ _ := Finset.sup_le fun s _ => (h s).2
    dsimp only at *
    omega

private theorem release_iff_fits {m : ℕ} {μ : List (List ℕ)} {jobs : List (List ℕ × ℕ)}
    {prs : List (ℕ × ℕ)} {T n : ℕ} (hn : jobs.length = n) :
    MultiprocessorTaskFlowShopTreeReleaseMakespanFeasible (m, μ, jobs, prs, T) ↔
      Fits μ prs (fun j : Fin n => (jobs.get (j.cast hn.symm)).2) fun _ => T := by
  subst hn
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  simp [releaseDate, completionTime, Finset.sup_le_iff, forall_and]

private theorem feasible_mirror (i : Source) (hr : i.2.1 ≠ []) :
    MultiprocessorTaskFlowShopTreeReleaseMakespanFeasible (mirror i) ↔
      MultiprocessorTaskFlowShopTreeLatenessFeasible i := by
  have hT (j : Fin i.2.2.1.length) : deadline i.2.2.2.2 i.2.2.1[j.val] ≤ horizon i :=
    List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.getElem_mem _))
  rw [lateness_iff_fits i hr, mirror, release_iff_fits (List.length_map _)]
  constructor <;> intro h
  · simpa [Function.comp_def, Nat.sub_sub_self (hT _)] using h.reverse (horizon i) fun _ => le_rfl
  · simpa using h.reverse (horizon i) hT

private theorem path_swap {prs : List (ℕ × ℕ)} {n : ℕ} {a b : Fin n} :
    Relation.TransGen (Prec (prs.map Prod.swap)) a b ↔ Relation.TransGen (Prec prs) b a := by
  have h : Function.swap (Prec (n := n) (prs.map Prod.swap)) = Prec prs := by
    ext
    exact prec_swap
  rw [← Relation.transGen_swap, h]

/-- Unlike the release-date problem, the maximum-lateness problem requires a job. -/
private theorem wellFormed_mirror (i : Source) :
    MultiprocessorTaskFlowShopTreeLateness.WellFormed i ↔
      i.2.2.1 ≠ [] ∧ WellFormed (mirror i) := by
  have hprec {n : ℕ} : PrecWellFormed n (i.2.2.2.1.map Prod.swap) ↔ PrecWellFormed n i.2.2.2.1 :=
    and_congr (List.forall_mem_map.trans (forall₂_congr fun _ _ => and_comm)) (by simp [path_swap])
  have htree {n : ℕ} :
      IsTreePrecedence n (i.2.2.2.1.map Prod.swap) ↔ IsTreePrecedence n i.2.2.2.1 := by
    have h {a b : Fin n} : ImmediatePredecessor (i.2.2.2.1.map Prod.swap) a b ↔
        ImmediatePredecessor i.2.2.2.1 b a :=
      and_congr path_swap (forall_congr' fun _ => by rw [path_swap, path_swap, and_comm])
    simp only [IsTreePrecedence, h]
    exact or_comm
  simp [MultiprocessorTaskFlowShopTreeLateness.WellFormed, WellFormed, mirror, StagesWellFormed,
    Function.comp_def, hprec, htree]

/-! ### Polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd const natAdd natSub listMap encode_pair encode_cons)
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-- A left fold is raw polynomial-time when each step adds at most the length of one list entry. -/
private theorem polyFold {α γ : Type} [BitstringEncoding α] [BitstringEncoding γ] {f : γ × α → γ}
    (hf : PolyRaw f) (h : ∀ c a, (bitEncode (f (c, a))).length ≤
      (bitEncode c).length + 2 * (bitEncode a).length + 1) :
    PolyRaw fun p : γ × List α => p.2.foldl (fun c a => f (c, a)) p.1 := by
  refine PolyRaw.foldl hf Polynomial.X fun c l => ?_
  have key (c : γ) : (bitEncode (l.foldl (fun c a => f (c, a)) c)).length ≤
      (bitEncode c).length + (bitEncode l).length := by
    induction l generalizing c with
    | nil => exact Nat.le_add_right _ _
    | cons a l ih =>
      have := ih (f (c, a))
      have := h c a
      simp only [List.foldl_cons, encode_cons, List.length_append, length_delimit]
      omega
  have := key c
  simp only [Polynomial.eval_X, encode_pair, List.length_append, length_delimit]
  omega

private theorem polyReverse {α : Type} [BitstringEncoding α] :
    PolyRaw (List.reverse : List α → List α) := by
  have h := polyFold (f := fun p : List α × α => p.2 :: p.1) (PolyRaw.cons snd fst) fun c a => by
    simp only [encode_cons, List.length_append, length_delimit]
    omega
  exact ((pair PolyRaw.nil PolyRaw.id).comp h).congr fun l => by simp

private theorem polySum : PolyRaw (List.sum : List ℕ → ℕ) := by
  have h := polyFold (f := fun p : ℕ × ℕ => p.1 + p.2) (natAdd fst snd) fun c a => by
    suffices (c + a).size ≤ c.size + a.size + 1 by
      simp only [BinaryNatEncoding.length_bitEncode]
      omega
    rw [Nat.size_le, pow_succ, pow_add]
    nlinarith [Nat.lt_size_self c, Nat.lt_size_self a]
  exact ((pair (const 0) PolyRaw.id).comp h).congr fun l => List.sum_eq_foldl_nat.symm

private theorem polyMirror : PolyRaw mirror := by
  have jobs : PolyRaw fun i : Source => i.2.2.1 := snd_snd.comp fst
  have arcs : PolyRaw fun i : Source => i.2.2.2.1 := snd_snd.comp snd_fst
  have late : PolyRaw fun i : Source => i.2.2.2.2 := snd_snd.comp snd_snd
  have due : PolyRaw fun q : Source × List ℕ × ℕ × ℕ => deadline q.1.2.2.2.2 q.2 :=
    natSub (natAdd (snd_snd.comp fst) (fst.comp (late.comp fst)))
      (natAdd (snd_snd.comp snd) (fst.comp (late.comp snd)))
  have time : PolyRaw horizon := (listMap jobs due).comp polySum
  exact pair fst (pair (snd_fst.comp polyReverse) (pair
    (listMap jobs (pair snd_fst (natSub (fst.comp time) due)))
    (pair (listMap arcs (pair snd_snd snd_fst)) time)))

/-- `FMPT|tree; p_ij = 1|L_max` reduces to `FMPT|tree; r_i; p_ij = 1|C_max`. -/
private theorem lateness_polyManyOneRed : Cslib.Complexity.PolyManyOneRed
    multiprocessorTaskFlowShopTreeLatenessDec multiprocessorTaskFlowShopTreeReleaseMakespanDec := by
  -- Undecodable inputs and instances without jobs are sent to an instance without stages.
  let reject : MultiprocessorTaskFlowShopTreeReleaseMakespanInstance := (0, [], [], [], 0)
  have hreject : ¬ WellFormed reject := fun h => h.1.1 rfl
  have hc : PolyCanonical Source :=
    have n := polyCanonical_nat
    have l := polyCanonical_list n
    polyCanonical_prod n (polyCanonical_prod (polyCanonical_list l) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod l (polyCanonical_prod n n)))
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod n n)) (polyCanonical_prod n n))))
  have hd : PolyDecodable Source :=
    have n := polyDecodable_nat
    have l := polyDecodable_list n
    polyDecodable_prod n (polyDecodable_prod (polyDecodable_list l) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod l (polyDecodable_prod n n)))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n n)) (polyDecodable_prod n n))))
  have hg : PolyRaw fun i : Source => if decide (i.2.2.1.length = 0) then reject else mirror i :=
    PolyRaw.ite ((pair ((snd_snd.comp fst).comp PolyRaw.length) (const 0)).comp PolyRaw.natEq)
      (const reject) polyMirror
  refine ⟨_, (PolyRaw.decodeElim hc hd hg reject).comp KeyTheorems.PHCollapse.polyEncode,
    fun x => ?_⟩
  rw [Function.comp_apply, multiprocessorTaskFlowShopTreeReleaseMakespanDec, bitDecode_bitEncode,
    multiprocessorTaskFlowShopTreeLatenessDec, Bool.eq_iff_iff]
  cases bitDecode (α := Source) x with
  | none => simp [hreject]
  | some i =>
    by_cases hJ : i.2.2.1 = []
    · simp [hJ, hreject, wellFormed_mirror]
    · rw [Option.elim_some, ite_eq_right (by simpa using hJ)]
      simp only [decide_eq_true_eq, wellFormed_mirror, and_iff_right hJ]
      exact and_congr_right fun hw => (feasible_mirror i (by simpa [mirror] using hw.1.1)).symm

/-- **SAT reduces to `FMPT|tree; r_i; p_ij = 1|C_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust (1999); Brucker and Knust, *Complexity
results for scheduling problems*; Brucker (2004), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskFlowShopTreeReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskFlowShopTreeReleaseMakespanDec :=
  satDec_polyManyOneRed_multiprocessorTaskFlowShopTreeLateness.trans lateness_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan

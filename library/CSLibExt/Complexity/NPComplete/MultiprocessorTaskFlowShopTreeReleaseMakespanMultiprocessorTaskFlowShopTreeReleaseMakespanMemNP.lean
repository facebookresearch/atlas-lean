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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Fin.Basic

/-!
# `FMPT|tree; r_i; p_ij = 1|C_max` belongs to NP

`multiprocessorTaskFlowShopTreeReleaseMakespan_mem_NP` uses a certificate containing start times
and the reachability relation on jobs. The verifier checks that reachability contains the arcs,
is transitive, and justifies every reachable pair by a final arc. Start times strictly increase
along arcs, so those justifications terminate. The tree test then checks the immediate
predecessors or successors in this relation.

`TreeReleaseVerifier` also serves the open shop. Within each job the verifier tests that
start times preserve the relation `<` on stages for the flow shop, or `≠` for the open shop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor IsTreePrecedence)

namespace TreeReleaseVerifier

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev InstanceData := MultiprocessorTaskFlowShopTreeReleaseMakespanInstance

/-- A matrix of start times, read with one row per job, and a list of pairs of jobs, read as the
reachability relation. -/
private abbrev Certificate := List (List ℕ) × List (ℕ × ℕ)

/-- The test that `p` is true at every position of `l`. -/
private def each {β : Type} (l : List β) (p : ℕ → Bool) : Bool := (List.range l.length).all p

private theorem each_iff {β : Type} {l : List β} {p : ℕ → Bool} :
    each l p = true ↔ ∀ j : Fin l.length, p j = true := by
  simp [each, Fin.forall_iff]

/-- The entry of the matrix `S` in row `j` and column `s`, or `0` outside the matrix. -/
private def start (S : List (List ℕ)) (j s : ℕ) : ℕ := (S.getD j []).getD s 0

/-- The test that `a < b` when `flow` is true, and that `a ≠ b` when it is false. -/
private def stageRel (flow : Bool) (a b : ℕ) : Bool :=
  if flow then decide (a < b) else !decide (a = b)

/-- The test that there is a stage, that the machine sets of the stages are nonempty, contain only
machines of the instance and are pairwise different, and that every job has one unit processing
time per stage. -/
private def shopCheck (i : InstanceData) : Bool :=
  !i.2.1.isEmpty && (i.2.1.all fun M => M.all fun p => decide (p < i.1)) &&
    decide (i.2.1.Pairwise fun M N =>
      (!((M.all fun p => decide (p ∈ N)) && N.all fun p => decide (p ∈ M))) = true) &&
    (i.2.1.all fun M => !M.isEmpty) &&
    i.2.2.1.all fun j => decide (j.1.length = i.2.1.length) && j.1.all fun p => decide (p = 1)

/-- The test that the start times `S` preserve `stageRel flow` within each job, differ for distinct
operations that share a machine, are smaller at every stage of the first job of an arc than at every
stage of the second, and meet the release dates and the makespan bound. -/
private def scheduleCheck (flow : Bool) (i : InstanceData) (S : List (List ℕ)) : Bool :=
  (each i.2.2.1 fun j => each i.2.1 fun s => each i.2.1 fun t =>
    !stageRel flow s t || stageRel flow (start S j s) (start S j t)) &&
  (each i.2.2.1 fun j => each i.2.1 fun s => each i.2.2.1 fun k => each i.2.1 fun t =>
    decide ((j, s) = (k, t)) || !((i.2.1.getD s []).any fun p => decide (p ∈ i.2.1.getD t [])) ||
      !decide (start S j s = start S k t)) &&
  (each i.2.2.1 fun j => each i.2.2.1 fun k => !decide ((j, k) ∈ i.2.2.2.1) ||
    each i.2.1 fun t => each i.2.1 fun s => decide (start S j s < start S k t)) &&
  (each i.2.2.1 fun j => each i.2.1 fun s => decide ((i.2.2.1.getD j ([], 0)).2 ≤ start S j s)) &&
  each i.2.2.1 fun j => each i.2.1 fun s => decide (start S j s < i.2.2.2.2)

/-- The test that every arc names two jobs and is in `T`, and that on the jobs of `i` the relation
`T` is transitive and each of its pairs `(j, k)` is an arc or is justified by a final arc `(a, k)`
with `(j, a)` in `T`. -/
private def closureCheck (i : InstanceData) (T : List (ℕ × ℕ)) : Bool :=
  (i.2.2.2.1.all fun a => decide (a.1 < i.2.2.1.length) && decide (a.2 < i.2.2.1.length)) &&
  (i.2.2.2.1.all fun a => decide (a ∈ T)) &&
  (each i.2.2.1 fun j => each i.2.2.1 fun k => each i.2.2.1 fun a =>
    !(decide ((j, k) ∈ T) && decide ((k, a) ∈ T)) || decide ((j, a) ∈ T)) &&
  each i.2.2.1 fun j => each i.2.2.1 fun k => !decide ((j, k) ∈ T) ||
    (decide ((j, k) ∈ i.2.2.2.1) ||
      !each i.2.2.1 fun a => !(decide ((j, a) ∈ T) && decide ((a, k) ∈ i.2.2.2.1)))

/-- The test that `T` contains `(j, k)` but no pairs `(j, a)` and `(a, k)` for a job `a` of `i`. -/
private def cover (i : InstanceData) (T : List (ℕ × ℕ)) (j k : ℕ) : Bool :=
  decide ((j, k) ∈ T) && each i.2.2.1 fun a => !(decide ((j, a) ∈ T) && decide ((a, k) ∈ T))

/-- The test that `cover i T` relates every job to at most one job, or relates at most one job to
every job. -/
private def treeCheck (i : InstanceData) (T : List (ℕ × ℕ)) : Bool :=
  (each i.2.2.1 fun j => each i.2.2.1 fun a => each i.2.2.1 fun b =>
    !(cover i T j a && cover i T j b) || decide (a = b)) ||
  each i.2.2.1 fun j => each i.2.2.1 fun a => each i.2.2.1 fun b =>
    !(cover i T a j && cover i T b j) || decide (a = b)

/-- The verifier on a decoded instance and a decoded certificate: all of the tests above. -/
private def check (flow : Bool) (z : InstanceData × Certificate) : Bool :=
  shopCheck z.1 && scheduleCheck flow z.1 z.2.1 && closureCheck z.1 z.2.2 && treeCheck z.1 z.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyRaw_check (flow : Bool) : PolyRaw (check flow) := by
  unfold check shopCheck scheduleCheck closureCheck treeCheck cover start stageRel each
  fun_prop

private theorem completion_le_iff {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (b : ℕ) :
    completionTime (fun _ _ => 1) σ j ≤ b ↔ ∀ s, σ j s < b := by
  simp only [completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  exact forall_congr' fun _ => by omega

private theorem shopCheck_iff {i : InstanceData} : shopCheck i = true ↔
    StagesWellFormed i.1 i.2.1 ∧ (∀ M ∈ i.2.1, M ≠ []) ∧
      UnitJobs i.2.1.length (i.2.2.1.map Prod.fst) := by
  simp [shopCheck, StagesWellFormed, UnitJobs, List.Nodup, List.pairwise_map,
    Finset.Subset.antisymm_iff, Finset.subset_iff, or_iff_not_imp_left, and_assoc]

-- A unit-time schedule in which each job's start times preserve the relation `R` on stage
-- indices. Distinct operations sharing a processor have different start times, and along each
-- listed arc the first job finishes no later than any operation of the second job starts.
def Schedule (R : ℕ → ℕ → Prop) (i : MultiprocessorTaskFlowShopTreeReleaseMakespanInstance)
    (σ : Fin i.2.2.1.length → Fin i.2.1.length → ℕ) : Prop :=
  ((∀ j s t, R s.val t.val → R (σ j s) (σ j t)) ∧
    ∀ j s k t, (j, s) ≠ (k, t) → (∃ p, p ∈ i.2.1.get s ∧ p ∈ i.2.1.get t) →
      σ j s ≠ σ k t) ∧
    ∀ j k, Prec i.2.2.2.1 j k → ∀ t, completionTime (fun _ _ => 1) σ j ≤ σ k t

private theorem scheduleCheck_iff {flow : Bool} {i : InstanceData} {S : List (List ℕ)}
    {σ : Fin i.2.2.1.length → Fin i.2.1.length → ℕ}
    (hσ : ∀ (j : Fin i.2.2.1.length) (s : Fin i.2.1.length), start S j s = σ j s) :
    scheduleCheck flow i S = true ↔ Schedule (if flow then (· < ·) else (· ≠ ·)) i σ ∧
      (∀ j s, releaseDate i j ≤ σ j s) ∧ ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2 := by
  cases flow <;>
    simp [scheduleCheck, each_iff, Schedule, completion_le_iff, hσ, stageRel, releaseDate, Prec,
      Fin.val_inj, and_assoc, imp_iff_not_or, or_assoc]

-- If some numbers `f` attached to the jobs increase strictly along the arcs, then a relation that
-- passes `closureCheck` is reachability along the arcs.
private theorem closure_exact {i : InstanceData} {T : List (ℕ × ℕ)} {f : Fin i.2.2.1.length → ℕ}
    (hf : ∀ j k, Prec i.2.2.2.1 j k → f j < f k) (h : closureCheck i T = true)
    (j k : Fin i.2.2.1.length) :
    (j.val, k.val) ∈ T ↔ Relation.TransGen (Prec i.2.2.2.1) j k := by
  simp only [closureCheck, Bool.and_eq_true, List.all_eq_true, each_iff, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, not_forall, not_not,
    ← imp_iff_not_or, and_imp] at h
  obtain ⟨⟨⟨-, ha⟩, ht⟩, hj⟩ := h
  refine ⟨?_, fun h => ?_⟩
  · induction hn : f k using Nat.strong_induction_on generalizing k with
    | ind n ih =>
      intro hk
      obtain h | ⟨a, h, hak⟩ := hj j k hk
      · exact .single h
      · exact (ih _ (hn ▸ hf a k hak) a rfl h).tail hak
  · induction h with
    | single h => exact ha _ h
    | tail _ h ih => exact ht _ _ _ ih (ha _ h)

private theorem treeCheck_iff {i : InstanceData} {T : List (ℕ × ℕ)}
    (hT : ∀ j k : Fin i.2.2.1.length,
      (j.val, k.val) ∈ T ↔ Relation.TransGen (Prec i.2.2.2.1) j k) :
    treeCheck i T = true ↔ IsTreePrecedence i.2.2.1.length i.2.2.2.1 := by
  have hc (j k : Fin i.2.2.1.length) :
      cover i T j k = true ↔ ImmediatePredecessor i.2.2.2.1 j k := by
    simp [cover, each_iff, ImmediatePredecessor, hT, imp_iff_not_or]
  simp only [treeCheck, Bool.or_eq_true, each_iff, Bool.not_eq_true', ← Bool.not_eq_true, hc,
    decide_eq_true_eq, Fin.val_inj, Bool.and_eq_true, ← imp_iff_not_or, and_imp, IsTreePrecedence]

-- A well-formed instance with a schedule `σ` that meets the release dates and the makespan bound
-- has an accepted certificate, namely the table of `σ` and the list of the reachable pairs of jobs.
-- Its encoded length is at most `14 * (b + 1) ^ 3` for an instance of encoded length `b`.
private theorem check_complete {flow : Bool} {i : InstanceData} (hw : WellFormed i)
    {σ : Fin i.2.2.1.length → Fin i.2.1.length → ℕ}
    (hσ : Schedule (if flow then (· < ·) else (· ≠ ·)) i σ) (hr : ∀ j s, releaseDate i j ≤ σ j s)
    (hb : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    ∃ c, check flow (i, c) = true ∧
      (bitEncode c).length ≤ 14 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨hs, hne, hu, hp, ht⟩ := hw
  let S := List.ofFn fun j => List.ofFn (σ j)
  let T := ((List.finRange i.2.2.1.length ×ˢ List.finRange i.2.2.1.length).filter fun e =>
    Relation.TransGen (Prec i.2.2.2.1) e.1 e.2).map fun e => (e.1.val, e.2.val)
  have hS (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) : start S j s = σ j s := by
    simp [S, start]
  have hT (j k : Fin i.2.2.1.length) :
      (j.val, k.val) ∈ T ↔ Relation.TransGen (Prec i.2.2.2.1) j k := by
    simp [T, Fin.val_inj]
  have hc : closureCheck i T = true := by
    simp only [closureCheck, Bool.and_eq_true, List.all_eq_true, each_iff, Bool.or_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, not_forall, not_not,
      ← imp_iff_not_or, and_imp, hT]
    refine ⟨⟨⟨hp.1, fun a ha => ?_⟩, fun _ _ _ => .trans⟩, fun j k h => ?_⟩
    · exact (hT ⟨a.1, (hp.1 a ha).1⟩ ⟨a.2, (hp.1 a ha).2⟩).mpr (.single ha)
    · cases h with
      | single h => exact .inl h
      | tail h h' => exact .inr ⟨_, h, h'⟩
  refine ⟨(S, T), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true]
    exact ⟨⟨⟨shopCheck_iff.mpr ⟨hs, hne, hu⟩, (scheduleCheck_iff hS).mpr ⟨hσ, hr, hb⟩⟩, hc⟩,
      (treeCheck_iff hT).mpr ht⟩
  · set b := (bitEncode i).length with hi
    have hj := PolyRaw.length_le_encode_list i.2.2.1
    have hm := PolyRaw.length_le_encode_list i.2.1
    simp only [PolyRaw.length_encode_prod] at hi
    replace hj : i.2.2.1.length ≤ b := by omega
    replace hm : i.2.1.length ≤ b := by omega
    have hS' : (bitEncode S).length ≤ b * (2 * (b * (2 * b + 1)) + 1) := by
      refine (PolyRaw.length_encode_list_le S (b * (2 * b + 1)) fun l hl => ?_).trans
        (Nat.mul_le_mul_right _ (by simpa [S] using hj))
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      refine (PolyRaw.length_encode_list_le _ b fun t ht => ?_).trans
        (Nat.mul_le_mul_right _ (by simpa using hm))
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
      have := PolyRaw.length_encode_nat_mono ((completion_le_iff σ j _).mp (hb j) s).le
      omega
    have hT' : (bitEncode T).length ≤ b * b * (2 * (3 * b + 1) + 1) := by
      have hsz (j : Fin i.2.2.1.length) : (bitEncode j.val).length ≤ b := by
        rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (j.isLt.le.trans hj)
      refine (PolyRaw.length_encode_list_le T (3 * b + 1) fun e he => ?_).trans
        (Nat.mul_le_mul_right _ (le_trans ?_ (Nat.mul_le_mul hj hj)))
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp he
        have h₁ := hsz e.1
        have h₂ := hsz e.2
        rw [PolyRaw.length_encode_prod]
        dsimp only
        omega
      · rw [List.length_map]
        exact (List.length_filter_le _ _).trans_eq
          (by rw [List.length_product, List.length_finRange])
    rw [PolyRaw.length_encode_prod]
    dsimp only
    nlinarith

-- A decision problem belongs to NP if it accepts exactly the bitstrings decoding to
-- well-formed tree-precedence instances with a unit-time schedule meeting the release dates
-- and makespan bound. Within each job, start times must increase in stage order for `flow = true`
-- and need only be pairwise distinct for `flow = false`.
theorem mem_NP (flow : Bool) {L : DecisionProblem}
    (hL : ∀ x, L x ↔ ∃ i : MultiprocessorTaskFlowShopTreeReleaseMakespanInstance,
      bitDecode x = some i ∧ WellFormed i ∧
      ∃ σ : Fin i.2.2.1.length → Fin i.2.1.length → ℕ,
        Schedule (if flow then (· < ·) else (· ≠ ·)) i σ ∧ (∀ j s, releaseDate i j ≤ σ j s) ∧
          ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    L ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have cp := polyCanonical_prod cn cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cl cn))
        (polyCanonical_prod (polyCanonical_list cp) cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dl dn))
        (polyDecodable_prod (polyDecodable_list dp) dn))))
    (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_list cp))
    (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_list dp))
    hL (polyRaw_check flow) (fun i c h => ?_) (14 * (Polynomial.X + 1) ^ 3)
    fun i ⟨hw, σ, hσ, hr, hb⟩ => by simpa using check_complete hw hσ hr hb
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs, hσ⟩, hc⟩, ht⟩ := h
  obtain ⟨hs, hne, hu⟩ := shopCheck_iff.mp hs
  replace hσ := (scheduleCheck_iff (σ := fun j s => start c.1 j s) fun _ _ => rfl).mp hσ
  let s₀ : Fin i.2.1.length := ⟨0, List.length_pos_iff.mpr hs.1⟩
  have hf (j k : Fin i.2.2.1.length) (h : Prec i.2.2.2.1 j k) : start c.1 j s₀ < start c.1 k s₀ :=
    (completion_le_iff _ _ _).mp (hσ.1.2 j k h s₀) s₀
  refine ⟨⟨hs, hne, hu, ⟨?_, fun j h => ?_⟩, (treeCheck_iff (closure_exact hf hc)).mp ht⟩, _, hσ⟩
  · simp only [closureCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1
  · have hlt (k) (h : Relation.TransGen (Prec i.2.2.2.1) j k) :
        start c.1 j s₀ < start c.1 k s₀ := by
      induction h with
      | single h => exact hf _ _ h
      | tail _ h ih => exact ih.trans (hf _ _ h)
    exact (hlt j h).false


end TreeReleaseVerifier

private theorem stageOrder_iff {n : ℕ} (f : Fin n → ℕ) :
    (∀ (s : Fin n) (hs : s.val + 1 < n), f s + 1 ≤ f ⟨s.val + 1, hs⟩) ↔
      ∀ s t : Fin n, s.val < t.val → f s < f t := by
  constructor
  · intro h
    have hmono : StrictMono f := by
      cases n with
      | zero => exact fun {s} => Fin.elim0 s
      | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun s => h s.castSucc s.succ.isLt
    exact fun _ _ hst => hmono hst
  · exact fun h s hs => h s ⟨s.val + 1, hs⟩ (Nat.lt_succ_self _)

/-- **`FMPT|tree; r_i; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskFlowShopTreeReleaseMakespan_mem_NP :
    multiprocessorTaskFlowShopTreeReleaseMakespanDec ∈ Cslib.Complexity.NP
    := by
  classical
  apply TreeReleaseVerifier.mem_NP true
  intro x
  cases hx : BitstringEncoding.bitDecode
      (α := MultiprocessorTaskFlowShopTreeReleaseMakespanInstance) x with
  | none => simp [multiprocessorTaskFlowShopTreeReleaseMakespanDec, hx]
  | some i =>
    simp only [multiprocessorTaskFlowShopTreeReleaseMakespanDec, hx, decide_eq_true_eq,
      Option.some.injEq, exists_eq_left', ite_true,
      MultiprocessorTaskFlowShopTreeReleaseMakespanFeasible, IsMPTPrecedenceSchedule,
      MultiprocessorTaskFlowShopPrecedenceMakespan.IsMPTFlowShopSchedule,
      TreeReleaseVerifier.Schedule, stageOrder_iff, Nat.Ico_succ_singleton,
      Finset.disjoint_singleton]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan

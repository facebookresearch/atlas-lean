/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Enum
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# NP membership for two-processor unit multiprocessor-task job shop

The verifier reads only start times from the certificate. It uses the jobs in the instance to
check processor conflicts, task order, release dates and the weighted completion budget.
For a well-formed feasible instance of canonical encoded length `N`, we keep the positive-weight
jobs in place and move each zero-weight job `j` to consecutive slots starting at `2^N + j * 2^N`
(numbering jobs from zero). This gives an accepted certificate of polynomial encoded length
in which each start time uses at most `2 * N` bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted

open MetaMathlibExt BitstringEncoding
open UnitMultiPurposeJobShopMakespan (Operation eligible IsMPMInstance)
open UnitMultiprocessorTaskJobShopMakespan (IsUnitMPTSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := UnitMultiprocessorTaskJobShopReleaseWeightedInstance

-- A missing entry means time zero. Extra entries do not create tasks: all loops range over
-- the instance, not the certificate.
private def start (s : List (List ℕ)) (j k : ℕ) : ℕ := (s.getD j []).getD k 0

private def check (p : Instance × List (List ℕ)) : Bool :=
  let i := p.1
  let jobs := i.1.2.1
  let σ := start p.2
  decide (i.1.1 = 2) &&
    (jobs.all fun job => !decide (job = [])) &&
    (jobs.all fun job => job.all fun ms => !decide (ms = [])) &&
    (jobs.all fun job => job.all fun ms => ms.all fun m => decide (1 ≤ m ∧ m ≤ i.1.1)) &&
    decide (i.2.length = jobs.length) &&
    (jobs.zipIdx.all fun j => j.1.zipIdx.all fun k =>
      jobs.zipIdx.all fun l => l.1.zipIdx.all fun u =>
        decide (j.2 = l.2 ∧ k.2 = u.2) ||
          (!(k.1.any fun m => decide (m ∈ u.1)) || !decide (σ j.2 k.2 = σ l.2 u.2))) &&
    (jobs.zipIdx.all fun j => j.1.zipIdx.all fun k => j.1.zipIdx.all fun u =>
      !decide (u.2 = k.2 + 1) || decide (σ j.2 k.2 + 1 ≤ σ j.2 u.2)) &&
    (jobs.zipIdx.all fun j => j.1.zipIdx.all fun k =>
      !decide (k.2 = 0) || decide ((i.2.getD j.2 (0, 0)).1 ≤ σ j.2 k.2)) &&
    decide ((jobs.zipIdx.map fun j =>
      (i.2.getD j.2 (0, 0)).2 * (σ j.2 (j.1.length - 1) + 1)).sum ≤ i.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw check := by
  unfold check start
  dsimp only
  fun_prop

private theorem check_iff (i : Instance) (s : List (List ℕ)) :
    check (i, s) = true ↔ WellFormed i ∧
      IsUnitMPTSchedule i.1 (fun t => start s t.1 t.2) ∧
      (∀ j (k : Fin (i.1.2.1.get j).length), k.val = 0 →
        (i.2.getD j (0, 0)).1 ≤ start s j k) ∧
      (∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 *
        (start s j ((i.1.2.1.get j).length - 1) + 1)) ≤ i.1.2.2 := by
  have heq (t u : Operation i.1) : t = u ↔ t.1.val = u.1.val ∧ t.2.val = u.2.val := by
    refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨hj, hk⟩
    exact Sigma.ext (Fin.ext hj) ((Fin.heq_ext_iff (by rw [Fin.ext hj])).mpr hk)
  have hsum (f : List (List ℕ) × ℕ → ℕ) : (i.1.2.1.zipIdx.map f).sum =
      ∑ j : Fin i.1.2.1.length, f (i.1.2.1.get j, j) := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add,
        List.get_eq_getElem]
  have hw : WellFormed i ↔ (i.1.1 = 2 ∧ IsMPMInstance i.1) ∧ i.2.length = i.1.2.1.length := Iff.rfl
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.forall_mem_zipIdx',
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, decide_eq_true_eq,
    or_iff_not_imp_left, not_not, hw, IsMPMInstance, IsUnitMPTSchedule, ne_eq, heq, Operation,
    Sigma.forall, Fin.forall_iff, eligible, hsum, List.get_eq_getElem, and_assoc]

private theorem sound {i : Instance} {s : List (List ℕ)} (h : check (i, s) = true) :
    WellFormed i ∧ UnitMultiprocessorTaskJobShopReleaseWeightedFeasible i := by
  obtain ⟨hw, hs, hr, hb⟩ := (check_iff i s).mp h
  refine ⟨hw, _, hs, hr, fun j => start s j ((i.1.2.1.get j).length - 1) + 1, ?_, hb⟩
  intro j k hk
  simp only [show (i.1.2.1.get j).length - 1 = k.val by omega]

/-! ### Constructing a short witness for a well-formed feasible instance -/

private theorem increasing {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ k k' : Fin n, k'.val = k.val + 1 → f k + 1 ≤ f k') : StrictMono f := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact h i.castSucc i.succ rfl

private def lastTask {i : Instance} (hi : IsMPMInstance i.1) (j : Fin i.1.2.1.length) :
    Fin (i.1.2.1.get j).length :=
  ⟨(i.1.2.1.get j).length - 1, by
    have := List.length_pos_iff.mpr (hi.1 _ (List.get_mem _ j))
    omega⟩

private theorem lastTask_spec {i : Instance} (hi : IsMPMInstance i.1)
    (j : Fin i.1.2.1.length) : (lastTask hi j).val + 1 = (i.1.2.1.get j).length := by
  change (i.1.2.1.get j).length - 1 + 1 = _
  exact Nat.sub_add_cancel (List.length_pos_iff.mpr (hi.1 _ (List.get_mem _ j)))

private theorem boundedSchedule {i : Instance} {N : ℕ}
    (hw : WellFormed i) (h : UnitMultiprocessorTaskJobShopReleaseWeightedFeasible i)
    (hn : i.1.2.1.length ≤ N) (hlen : ∀ j, (i.1.2.1.get j).length ≤ N)
    (hbudget : i.1.2.2.size ≤ N)
    (hdates : ∀ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).1.size ≤ N) :
    ∃ σ : Operation i.1 → ℕ, IsUnitMPTSchedule i.1 σ ∧
      (∀ j (k : Fin (i.1.2.1.get j).length), k.val = 0 →
        (i.2.getD j (0, 0)).1 ≤ σ ⟨j, k⟩) ∧
      (∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 *
        (σ ⟨j, lastTask hw.1.2 j⟩ + 1)) ≤ i.1.2.2 ∧
      ∀ t, (σ t).size ≤ 2 * N := by
  obtain ⟨σ, hs, hr, C, hc, hcost⟩ := h
  let weight (j : Fin i.1.2.1.length) := (i.2.getD j (0, 0)).2
  let B := 2 ^ N
  have hNB : N < B := Nat.lt_two_pow_self
  have hK : i.1.2.2 < B := Nat.size_le.mp hbudget
  have hpos (t : Operation i.1) (hwgt : weight t.1 ≠ 0) : σ t + 1 ≤ i.1.2.2 := by
    have hterm : weight t.1 * C t.1 ≤ i.1.2.2 :=
      (Finset.single_le_sum (f := fun j => weight j * C j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1)).trans hcost
    have hc' : C t.1 ≤ i.1.2.2 :=
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hwgt)).trans hterm
    let k := lastTask hw.1.2 t.1
    have hle : t.2 ≤ k := by
      have := lastTask_spec hw.1.2 t.1
      exact Fin.le_iff_val_le_val.mpr (by omega)
    have hmono := (increasing (hs.2 t.1)).monotone hle
    have hlast := hc t.1 k (lastTask_spec hw.1.2 t.1)
    change σ ⟨t.1, t.2⟩ + 1 ≤ _
    omega
  -- Reserve a separate block of slots for each zero-weight job.
  let tailTime (t : Operation i.1) := B + t.1.val * B + t.2.val
  have htail (t : Operation i.1) : t.2.val < B := (t.2.isLt.trans_le (hlen t.1)).trans hNB
  have horder (t u : Operation i.1) (hju : t.1.val < u.1.val) : tailTime t < tailTime u := by
    have hshift := Nat.mul_le_mul_right B (show t.1.val + 1 ≤ u.1.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at hshift
    have := htail t
    unfold tailTime
    omega
  have hinj : Function.Injective tailTime := by
    rintro ⟨j, k⟩ ⟨l, u⟩ he
    have hval : j.val = l.val := le_antisymm
      (Nat.le_of_not_gt (fun h => (horder ⟨l, u⟩ ⟨j, k⟩ h).ne he.symm))
      (Nat.le_of_not_gt (fun h => (horder ⟨j, k⟩ ⟨l, u⟩ h).ne he))
    have hj : j = l := Fin.ext hval
    subst l
    have hk : k = u := Fin.ext (Nat.add_left_cancel he)
    subst u
    rfl
  let τ (t : Operation i.1) := if weight t.1 = 0 then tailTime t else σ t
  refine ⟨τ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t u hne hm
    by_cases ht : weight t.1 = 0 <;> by_cases hu : weight u.1 = 0
    · simpa [τ, ht, hu] using hinj.ne hne
    · have hp := hpos u hu
      simpa [τ, ht, hu] using (show tailTime t ≠ σ u by unfold tailTime; omega)
    · have hp := hpos t ht
      simpa [τ, ht, hu] using (show σ t ≠ tailTime u by unfold tailTime; omega)
    · simpa [τ, ht, hu] using hs.1 t u hne hm
  · intro j k u hku
    by_cases hz : weight j = 0
    · simp only [τ, hz, ↓reduceIte, tailTime]
      omega
    · simpa [τ, hz] using hs.2 j k u hku
  · intro j k hk
    by_cases hz : weight j = 0
    · have hl : (i.2.getD j (0, 0)).1 < B := Nat.size_le.mp (hdates j)
      simp only [τ, hz, ↓reduceIte, tailTime]
      omega
    · simpa [τ, hz] using hr j k hk
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hcost
    change weight j * (τ ⟨j, lastTask hw.1.2 j⟩ + 1) = weight j * C j
    by_cases hz : weight j = 0
    · simp [hz]
    · simp only [τ, hz, ↓reduceIte, hc j _ (lastTask_spec hw.1.2 j)]
  · intro t
    apply Nat.size_le.mpr
    have hbig : B + N * B ≤ 2 ^ (2 * N) := by
      rw [two_mul, pow_add, add_comm, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right B hNB
    by_cases hz : weight t.1 = 0
    · have hj := Nat.mul_le_mul_right B (show t.1.val + 1 ≤ N from t.1.isLt.trans_le hn)
      rw [Nat.add_mul, Nat.one_mul] at hj
      have hk := htail t
      simp only [τ, hz, ↓reduceIte, tailTime]
      omega
    · have ht := hpos t hz
      simp only [τ, hz, ↓reduceIte]
      omega

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : UnitMultiprocessorTaskJobShopReleaseWeightedFeasible i) :
    let N := (bitEncode i).length
    ∃ s, check (i, s) = true ∧
      (bitEncode s).length ≤ N * (2 * (N * (2 * (2 * N) + 1)) + 1) := by
  let N := (bitEncode i).length
  have hrest := (PolyRaw.length_encode_snd_le i.1).trans (PolyRaw.length_encode_fst_le i)
  have hjobs := (PolyRaw.length_encode_fst_le i.1.2).trans hrest
  have hn := (PolyRaw.length_le_encode_list _).trans hjobs
  have hlen (j : Fin i.1.2.1.length) : (i.1.2.1.get j).length ≤ N :=
    (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans hjobs)
  have hbudget : i.1.2.2.size ≤ N := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_snd_le i.1.2).trans hrest
  have hdates (j : Fin i.1.2.1.length) : (i.2.getD j (0, 0)).1.size ≤ N := by
    have hj : j.val < i.2.length := hw.2.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj, ← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_fst_le _).trans
      ((PolyRaw.length_encode_mem_le (List.getElem_mem hj)).trans (PolyRaw.length_encode_snd_le i))
  obtain ⟨σ, hs, hr, hb, ht⟩ := boundedSchedule hw hf hn hlen hbudget hdates
  let s := List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩
  have hget (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :
      start s j k = σ ⟨j, k⟩ := by
    simp [start, s, List.getD_eq_getElem?_getD]
  refine ⟨s, (check_iff i s).mpr ⟨hw, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hget] using hs
  · simpa only [hget] using hr
  · change (∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 *
      (start s j (lastTask hw.1.2 j) + 1)) ≤ i.1.2.2
    simpa only [hget] using hb
  · refine (PolyRaw.length_encode_list_le s (N * (2 * (2 * N) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [s] using hn))
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (PolyRaw.length_encode_list_le _ (2 * N) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hlen j))
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    rw [BinaryNatEncoding.length_bitEncode]
    exact ht ⟨j, k⟩

/-- **MULTIPROCESSOR-TASK JOB SHOP `JMPT2|r_i;p_ij=1|Σw_iC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiprocessorTaskJobShopReleaseWeighted_mem_NP :
    unitMultiprocessorTaskJobShopReleaseWeightedDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyCanonical Instance := by
    repeat' first | exact polyCanonical_nat | apply polyCanonical_list | apply polyCanonical_prod
  have hd : PolyDecodable Instance := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  let X : Polynomial ℕ := Polynomial.X
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ UnitMultiprocessorTaskJobShopReleaseWeightedFeasible i)
    hi hd (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat)) (fun x => ?_)
    polyCheck (fun _ _ => sound) (X * (2 * (X * (2 * (2 * X) + 1)) + 1)) ?_
  · cases h : bitDecode (α := Instance) x <;>
      simp [unitMultiprocessorTaskJobShopReleaseWeightedDec, h]
  · rintro i ⟨hw, hf⟩
    simpa [X] using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted

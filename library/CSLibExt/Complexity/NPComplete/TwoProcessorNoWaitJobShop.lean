/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn

/-!
# Two-processor no-wait job-shop scheduling belongs to NP

A certificate lists a processor, start and finish for each task, keyed by job and task
indices. Closure under successor in each index guarantees coverage without requiring the list
to be sorted. Pairwise checks enforce consecutive-task constraints and processor conflicts,
including ties at zero-length tasks. The decoded tests read the task for each record by
indexing first into the list of jobs and then into the selected job.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop

open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit Decoded

/-! ### Schedule records -/

/-- `((job, position), processor, start, finish)`. -/
private abbrev Row := (ℕ × ℕ) × ℕ × ℕ × ℕ
private abbrev Instance := JobShopSchedulingInstance

private def Covers (w : List Row) (j k : ℕ) : Prop := ∃ r ∈ w, r.1 = (j, k)

private def Local (i : Instance) (w : List Row) (r : Row) : Prop :=
  let job := i.2.1.getD r.1.1 []
  let task := job.getD r.1.2 (0, 0)
  r.1.1 < i.2.1.length ∧ r.1.2 < job.length ∧ r.2.1 = task.2 ∧
  0 < r.2.1 ∧ r.2.1 ≤ 2 ∧ r.2.2.1 + task.1 = r.2.2.2 ∧ r.2.2.2 ≤ i.2.2 ∧
  (r.1.1 + 1 < i.2.1.length → Covers w (r.1.1 + 1) 0) ∧
  (r.1.2 + 1 < job.length → Covers w r.1.1 (r.1.2 + 1))

private def Compatible (a b : Row) : Prop :=
  (a.1.1 = b.1.1 ∧ a.1.2 + 1 = b.1.2 → a.2.1 ≠ b.2.1 ∧ a.2.2.2 = b.2.2.1) ∧
  (a.2.1 = b.2.1 → (a.2.2.1 = b.2.2.1 → a.1 = b.1) ∧
    (a.2.2.1 < b.2.2.1 → a.2.2.2 ≤ b.2.2.1))

private def Valid (i : Instance) (w : List Row) : Prop :=
  i.1 = 2 ∧ 0 < i.2.2 ∧ (0 < i.2.1.length → Covers w 0 0) ∧
  ∀ a ∈ w, Local i w a ∧ ∀ b ∈ w, Compatible a b

private def entry (i : Instance) (σ : Task i → ℕ) (t : Task i) : Row :=
  ((t.1.val, t.2.val), taskProcessor i t, σ t, σ t + taskLength i t)

private theorem sound {i : Instance} {w : List Row} (h : Valid i w) :
    WellFormed i ∧ TwoProcessorNoWaitJobShopFeasible i := by
  obtain ⟨hm, hd, hfirst, hrows⟩ := h
  have start (j : ℕ) (hj : j < i.2.1.length) : Covers w j 0 := by
    induction j with
    | zero => exact hfirst hj
    | succ j ih =>
      obtain ⟨a, ha, he⟩ := ih (by omega)
      have hl := (hrows a ha).1
      simp only [Local, he] at hl
      obtain ⟨-, -, -, -, -, -, -, moreJobs, -⟩ := hl
      exact moreJobs hj
  have nonempty (j : Fin i.2.1.length) : 0 < (i.2.1.get j).length := by
    obtain ⟨a, ha, he⟩ := start j j.isLt
    have hl := (hrows a ha).1
    simp only [Local, he, List.getD_eq_getElem _ _ j.isLt] at hl
    exact hl.2.1
  have cover (j : Fin i.2.1.length) (k : ℕ) (hk : k < (i.2.1.get j).length) : Covers w j k := by
    induction k with
    | zero => exact start j j.isLt
    | succ k ih =>
      obtain ⟨a, ha, he⟩ := ih (by omega)
      have hl := (hrows a ha).1
      simp only [Local, he, List.getD_eq_getElem _ _ j.isLt] at hl
      obtain ⟨-, -, -, -, -, -, -, -, moreTasks⟩ := hl
      exact moreTasks hk
  have witness (t : Task i) : ∃ s : ℕ, ((t.1.val, t.2.val), taskProcessor i t, s,
      s + taskLength i t) ∈ w ∧ (0 < taskProcessor i t ∧ taskProcessor i t ≤ 2) ∧
      s + taskLength i t ≤ i.2.2 := by
    obtain ⟨⟨p, m, s, e⟩, ha, hp⟩ := cover t.1 t.2 t.2.isLt
    have hl := (hrows _ ha).1
    change p = _ at hp
    subst p
    have hk : t.2.val < i.2.1[t.1.val].length := t.2.isLt
    simp only [Local, List.getD_eq_getElem _ _ t.1.isLt, List.getD_eq_getElem _ _ hk] at hl
    obtain ⟨-, -, rfl, hpos, hle, rfl, hfin, -⟩ := hl
    exact ⟨s, ha, ⟨hpos, hle⟩, hfin⟩
  choose σ hσ using witness
  have pairs (a b : Task i) : Compatible (entry i σ a) (entry i σ b) :=
    (hrows _ (hσ a).1).2 _ (hσ b).1
  have next (j : Fin i.2.1.length) (k k' : Fin (i.2.1.get j).length) (he : k'.val = k.val + 1) :
      σ ⟨j, k'⟩ = σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ :=
    ((pairs ⟨j, k⟩ ⟨j, k'⟩).1 ⟨rfl, he.symm⟩).2.symm
  refine ⟨⟨⟨by omega, ?_, ?_, ?_, hd⟩, hm⟩, σ, ?_, ?_,
    fun j k k' he => (next j k k' he).symm.le, fun j k _ => (hσ ⟨j, k⟩).2.2, next⟩
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact List.length_pos_iff.mp (nonempty j)
  · intro job hj task ht
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
    rw [hm]
    exact (hσ ⟨j, k⟩).2.1
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    apply List.isChain_iff_getElem.mpr
    intro k hk
    exact ((pairs ⟨j, ⟨k, by omega⟩⟩ ⟨j, ⟨k + 1, hk⟩⟩).1 ⟨rfl, rfl⟩).1
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp hs
    have he := ((pairs ⟨j, k⟩ ⟨j', k'⟩).2 hp).1 hs
    have ej : j = j' := Fin.ext (congrArg Prod.fst he)
    subst j'
    have ek : k = k' := Fin.ext (congrArg Prod.snd he)
    rw [ek]
  · exact fun a b hp hs => ((pairs b a).2 hp.symm).2 hs

private def certificate (i : Instance) (σ : Task i → ℕ) : List Row :=
  (List.ofFn fun j : Fin i.2.1.length =>
    List.ofFn fun k : Fin (i.2.1.get j).length => entry i σ ⟨j, k⟩).flatten

private theorem mem_certificate {i : Instance} {σ : Task i → ℕ} {r : Row} :
    r ∈ certificate i σ ↔ ∃ t, entry i σ t = r := by
  simp only [certificate, List.mem_flatten, List.mem_ofFn, Sigma.exists]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, h⟩
    exact ⟨j, List.mem_ofFn.mp h⟩
  · rintro ⟨j, k, hk⟩
    exact ⟨_, ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨k, hk⟩⟩

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : TwoProcessorNoWaitJobShopFeasible i) : ∃ σ, Valid i (certificate i σ) := by
  obtain ⟨⟨-, hn, hp, hc, hd⟩, hm⟩ := hw
  obtain ⟨σ, hinj, hsep, -, hlast, hnext⟩ := hf
  let rec deadline (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2 := by
    by_cases h : k.val + 1 = (i.2.1.get j).length
    · exact hlast j k h
    · let k' : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
      rw [← hnext j k k' rfl]
      exact (Nat.le_add_right _ _).trans (deadline j k')
  termination_by (i.2.1.get j).length - k.val
  decreasing_by omega
  have cov (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      Covers (certificate i σ) j k := ⟨_, mem_certificate.mpr ⟨⟨j, k⟩, rfl⟩, rfl⟩
  have start (j : ℕ) (hj : j < i.2.1.length) : Covers (certificate i σ) j 0 :=
    cov ⟨j, hj⟩ ⟨0, List.length_pos_iff.mpr (hn _ (List.get_mem _ _))⟩
  refine ⟨σ, hm, hd, start 0, ?_⟩
  intro a ha
  obtain ⟨⟨j, k⟩, rfl⟩ := mem_certificate.mp ha
  constructor
  · have hproc := hp _ (List.get_mem _ j) _ (List.get_mem _ k)
    rw [hm] at hproc
    have hk : k.val < i.2.1[j.val].length := k.isLt
    simp only [Local, entry, List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ hk]
    exact ⟨j.isLt, k.isLt, rfl, hproc.1, hproc.2, rfl, deadline j k, start _,
      fun h => cov j ⟨k.val + 1, h⟩⟩
  · intro b hb
    obtain ⟨⟨l, m⟩, rfl⟩ := mem_certificate.mp hb
    constructor
    · rintro ⟨hj, hk⟩
      have he : j = l := Fin.ext hj
      subst l
      change k.val + 1 = m.val at hk
      refine ⟨?_, (hnext j k m hk.symm).symm⟩
      have h := List.isChain_iff_getElem.mp (hc _ (List.get_mem _ j)) k.val (by omega)
      simpa only [entry, taskProcessor, List.get_eq_getElem, ← hk] using h
    · intro he
      exact ⟨fun hs => congrArg (fun t => (t.1.val, t.2.val)) (hinj _ _ he hs),
        hsep _ _ he.symm⟩

/-! ### Certificate length -/

private theorem certificate_length (i : Instance) (σ : Task i → ℕ) :
    (certificate i σ).length = (i.2.1.map List.length).sum := by
  simp only [certificate, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn,
    List.get_eq_getElem, List.ofFn_getElem_eq_map]

private theorem short {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    {σ : Task i → ℕ} (hv : Valid i (certificate i σ)) :
    (bitEncode (certificate i σ)).length ≤ x.length * (22 * (x.length + 2) + 11) := by
  obtain ⟨m, jobs, d⟩ := i
  obtain ⟨a, b, hab, -, hb⟩ := decoded_pair_parts hx
  obtain ⟨u, v, huv, hu, hvd⟩ := decoded_pair_parts hb
  have hlen := congrArg List.length hab
  simp only [huv, List.length_append, length_delimit] at hlen
  have hc := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hu
  have hj := decoded_list_length_le hu
  have hd : d.size ≤ v.length + 1 := by
    have e : decodeNat v = d := Option.some.inj hvd
    rw [← e, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _
  refine (length_bitEncode_list_le (m := 11 * (x.length + 2) + 5) ?_).trans ?_
  · intro r hr
    have hl := (hv.2.2.2 r hr).1
    simp only [Local] at hl
    obtain ⟨h₁, h₂, -, -, hp, he, hf, -⟩ := hl
    change r.1.1 < jobs.length at h₁
    change r.1.2 < (jobs.getD r.1.1 []).length at h₂
    rw [List.getD_eq_getElem _ _ h₁] at h₂
    have hk := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.getElem_mem h₁))
    have hs : r.2.2.1 ≤ d := (Nat.le_add_right _ _).trans (he.le.trans hf)
    have hss := Nat.size_le_size hs
    have hfs := Nat.size_le_size (show r.2.2.2 ≤ d from hf)
    have hps := size_le_self r.2.1
    have hjs := size_le_self r.1.1
    have hks := size_le_self r.1.2
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [certificate_length]
    exact Nat.mul_le_mul (hc.trans (by omega)) (by omega)

/-! ### Polynomial-time tests on decoded schedules -/

private theorem validTest : Test (fun z : Instance × List Row => Valid z.1 z.2) := by
  have h : Readable (fun z : Instance × List Row => z) := Readable.input
  have jobs := h.fst.snd.fst
  have w := h.snd
  simp only [Valid, Local, Covers, Compatible, Prod.ext_iff, ne_eq]
  apply Test.and (Test.eq h.fst.fst (.const 2))
  apply Test.and (Test.lt (.const 0) h.fst.snd.snd)
  apply Test.and
  · apply Test.imp (Test.lt (.const 0) jobs.len)
    apply Test.ex w
    exact (Test.eq Readable.input.snd.fst.fst (.const 0)).and
      (Test.eq Readable.input.snd.fst.snd (.const 0))
  apply Test.all w
  have a : Readable (fun z : (Instance × List Row) × Row => z.2) := Readable.input.snd
  have j := a.fst.fst
  have k := a.fst.snd
  have p := a.snd.fst
  have start := a.snd.snd.fst
  have finish := a.snd.snd.snd
  apply Test.and
  · have job := jobs.lift.get j []
    have task := job.get k (0, 0)
    apply Test.and (Test.lt j jobs.len.lift)
    apply Test.and (Test.lt k job.len)
    apply Test.and (Test.eq p task.snd)
    apply Test.and (Test.lt (.const 0) p)
    apply Test.and (Test.le p (.const 2))
    apply Test.and (Test.eq (start.add task.fst) finish)
    apply Test.and (Test.le finish h.fst.snd.snd.lift)
    apply Test.and
    · apply Test.imp (Test.lt (j.add (.const 1)) jobs.len.lift)
      apply Test.ex w.lift
      exact (Test.eq Readable.input.snd.fst.fst (j.add (.const 1)).lift).and
        (Test.eq Readable.input.snd.fst.snd (.const 0))
    · apply Test.imp (Test.lt (k.add (.const 1)) job.len)
      apply Test.ex w.lift
      exact (Test.eq Readable.input.snd.fst.fst j.lift).and
        (Test.eq Readable.input.snd.fst.snd (k.add (.const 1)).lift)
  · apply Test.all w.lift
    have b := Readable.input (Γ := ((Instance × List Row) × Row) × Row)
    have sameJob := Test.eq j.lift b.snd.fst.fst
    have sameProc := Test.eq p.lift b.snd.snd.fst
    have next := Test.eq (k.add (.const 1)).lift b.snd.fst.snd
    have s := b.snd.snd.snd.fst
    exact ((sameJob.and next).imp (sameProc.not.and (Test.eq finish.lift s))).and
      (sameProc.imp (((Test.eq start.lift s).imp (sameJob.and (Test.eq k.lift b.snd.fst.snd))).and
        ((Test.lt start.lift s).imp (Test.le finish.lift s))))

/-- **TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitJobShop_mem_NP :
    twoProcessorNoWaitJobShopDec ∈ Cslib.Complexity.NP := by
  have n := polyDecodable_nat
  have pair := polyDecodable_prod n n
  have inst : PolyDecodable Instance := polyDecodable_prod n
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list pair)) n)
  have cert : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod pair (polyDecodable_prod n pair))
  refine DecodedInputTests.mem_NP_of_checks (check := Valid)
    (good := fun i => WellFormed i ∧ TwoProcessorNoWaitJobShopFeasible i)
    inst cert (Polynomial.X * (22 * (Polynomial.X + 2) + 11)) (fun x => ?_)
    validTest (fun _ _ => sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [twoProcessorNoWaitJobShopDec, hx]
  · obtain ⟨σ, hv⟩ := complete hg.1 hg.2
    exact ⟨certificate i σ, hv, by simpa using short hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop

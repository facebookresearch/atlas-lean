/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeadlockRecoveryDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# DEADLOCK RECOVERY belongs to NP

For an instance with bounds `B₀, …, B_{m-1}` and processes `0, …, n-1`, a certificate lists:

* an abort mask: process `q` is aborted when its bit is `true` (the set `A`);
* the slack `s` of the cost bound;
* one record per resource `j`: the index `j`, a triple `(r_j(q), a_j(q), e_q)` for each process
  `q`, and a number `D_j`;
* one step per process, in the order in which the processes are run, aborted ones included:
  the process `l` and, for each resource `j`, the free amounts `w_j` before and `w'_j` after the
  step;
* the free amounts after the last step.

The check `check i c` asks that `s + Σ_{q ∈ A} c(q) = K`; that the resource records have distinct
indices, one for each resource, with `r_j(q) + a_j(q) + e_q = B_j` for each process,
`D_j + Σ_q r_j(q) = B_j` and `D_j + Σ_{q ∈ A} r_j(q) = w_j` for the free amounts `w_j` before the
first step (the final free amounts when there is no step); that every process has vectors of
length `m` and some resource with `D_j < a_j(p)`; and that the steps name distinct processes, one
for each process, each step's free amounts after it being the next step's free amounts before it
(the last free amounts after the last step), and each step of a process `l` outside `A`
satisfying `a_j(l) ≤ w_j` and `w_j + r_j(l) = w'_j`, while a step of an aborted process keeps
`w'_j = w_j`. Sums are read by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`,
comparisons of numbers by `Cslib.Complexity.PolynomialEncoding.FrameLoop.polyNatLt` and
`polyNatEq`, bounds on indices by `frameLt`, equal lengths by `all2`, and distinctness by
`MetaMathlibExt.Complexity.NPComplete.BanksWinner.nodupRaw`. The lists of first
components that these checks read are computed on raw bit strings through
`Cslib.Complexity.PolynomialEncoding.PolyCanonical` and
`Cslib.Complexity.PolynomialEncoding.PolyRaw`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  recovery, and a well-formed instance with a recovery passes the certificate of that recovery,
  which has at most `250 (|x| + 1)³` bits on an encoding `x` (`length_certificateOf_le`).
* `checkRaw`: the check on raw bit strings (`checkRaw_eq` relates it to `check`), computed in
  polynomial time (`polyCheckRaw`).
* `deadlockRecovery_mem_NP`: DEADLOCK RECOVERY belongs to NP.

The verifier in the proof of `deadlockRecovery_mem_NP`, the proof that it is polynomial-time and
the rest of that proof follow `verify`, `polyVerify` and `conjunctiveBooleanQuery_mem_NP` of
`ConjunctiveBooleanQueryMemNP.lean`. `ssAll` sums through `ssCheck` with every number chosen, as
`guard` of `KAnonymityMemNP.lean` does.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Algorithms.Concurrency.DeadlockDetection
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open Cslib.Complexity.PolynomialEncoding (PolyCanonical PolyRaw polyCanonical_nat
  polyCanonical_list polyCanonical_prod)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyPair polyAppend polyDelimit
  unframeBits)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open ResourceConstrainedScheduling (decodeNat_eq_of_decode size_decodeNat_le)

/-! ### The check on decoded instances -/

/-- A resource record: a resource `j`, a triple `(r_j(q), a_j(q), e)` for each process `q`, and
`D_j`. -/
private abbrev ResRec := ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- The certificate: the abort mask over the processes, the slack of the cost bound, the resource
records, the steps (each a process `l` and a pair `(w_j, w'_j)` for each resource `j`) and the
final free vector. -/
private abbrev Certificate := List Bool × ℕ × List ResRec × List (ℕ × List (ℕ × ℕ)) × List ℕ

/-- The free vectors of the steps `st`, followed by the final free vector `w`: the first components
of the pairs of each step, in order, and then `w`. -/
private def vecs (st : List (ℕ × List (ℕ × ℕ))) (w : List ℕ) : List (List ℕ) :=
  st.map (fun σ => σ.2.map (·.1)) ++ [w]

/-- The check of the entry `t` of the column of resource `j`, with bound `b`, at the process `p`:
`t = (r_j(p), a_j(p), e)` with `r_j(p) + a_j(p) + e = b`. -/
private def colOk (b j : ℕ) (t : ℕ × ℕ × ℕ) (p : ℕ × List ℕ × List ℕ) : Bool :=
  decide (t.1 = p.2.1.getD j 0) && decide (t.2.1 = p.2.2.getD j 0) &&
    decide ([t.1, t.2.1, t.2.2].sum = b)

/-- The check of a resource record `ρ = (j, col, D)` against the bounds `B`, the processes `ps`,
the abort mask and the first free vector `W0`: `j` is below the length `m` of `B`, `col` has one
entry for each process and each passes `colOk`, `D` and the first components of `col` sum to
`B_j`, and `D` and the first components of `col` at the aborted processes sum to `W0_j`. -/
private def resOk (B : List ℕ) (ps : List (ℕ × List ℕ × List ℕ)) (mask : List Bool)
    (W0 : List ℕ) (ρ : ResRec) : Bool :=
  decide (ρ.1 < B.length) &&
    (decide (ρ.2.1.length = ps.length) &&
      (ρ.2.1.zip ps).all fun x => colOk (B.getD ρ.1 0) ρ.1 x.1 x.2) &&
    decide ((ρ.2.2 :: ρ.2.1.map (·.1)).sum = B.getD ρ.1 0) &&
    decide ((pick (ρ.2.2 :: ρ.2.1.map (·.1)) (true :: mask)).sum = W0.getD ρ.1 0)

/-- The check of a process `p`: its allocation and request vectors have the length of the bound
list `B`, and some resource record `(j, _, D_j)` has `D_j < a_j(p)`. -/
private def procOk (B : List ℕ) (rs : List ResRec) (p : ℕ × List ℕ × List ℕ) : Bool :=
  decide (p.2.1.length = B.length) && decide (p.2.2.length = B.length) &&
    rs.any fun ρ => decide (ρ.2.2 < p.2.2.getD ρ.1 0)

/-- The check of a step `σ = (l, U)` with the next free vector `w`: `l` is a process; unless `l`
is aborted, the request vector of `l` has one entry for each pair `(w_j, w'_j)` of `U` and
`a_j(l) ≤ w_j`; the allocation vector of `l` has one entry for each pair of `U`, and
`w_j + r_j(l) = w'_j`, or `w'_j = w_j` when `l` is aborted; and the `w'_j` are the entries of
`w`. -/
private def stepOk (ps : List (ℕ × List ℕ × List ℕ)) (mask : List Bool) (σ : ℕ × List (ℕ × ℕ))
    (w : List ℕ) : Bool :=
  decide (σ.1 < ps.length) &&
    (mask.getD σ.1 false ||
      (decide ((ps.getD σ.1 (0, [], [])).2.2.length = σ.2.length) &&
        ((ps.getD σ.1 (0, [], [])).2.2.zip σ.2).all fun x => !decide (x.2.1 < x.1))) &&
    (decide ((ps.getD σ.1 (0, [], [])).2.1.length = σ.2.length) &&
      ((ps.getD σ.1 (0, [], [])).2.1.zip σ.2).all fun x =>
        decide ((pick [x.2.1, x.1] [true, !mask.getD σ.1 false]).sum = x.2.2)) &&
    (decide (σ.2.length = w.length) && (σ.2.zip w).all fun x => decide (x.1.2 = x.2))

/-- The check of a certificate against a decoded instance. -/
private def check (i : DeadlockRecoveryInstance) (c : Certificate) : Bool :=
  decide ((pick (c.2.1 :: i.2.1.map (·.1)) (true :: c.1)).sum = i.2.2) &&
    decide (c.2.2.1.length = i.1.length) && decide (c.2.2.1.map (·.1)).Nodup &&
    c.2.2.1.all (resOk i.1 i.2.1 c.1 ((vecs c.2.2.2.1 c.2.2.2.2).headD [])) &&
    i.2.1.all (procOk i.1 c.2.2.1) &&
    decide (c.2.2.2.1.length = i.2.1.length) && decide (c.2.2.2.1.map (·.1)).Nodup &&
    (c.2.2.2.1.zip (vecs c.2.2.2.1 c.2.2.2.2).tail).all fun x => stepOk i.2.1 c.1 x.1 x.2

/-! ### Soundness -/

private theorem forall₂_of_all {α β : Type} {P : α → β → Bool} {xs : List α} {ys : List β}
    (hl : xs.length = ys.length) (h : ((xs.zip ys).all fun x => P x.1 x.2) = true) :
    List.Forall₂ (fun a b => P a b = true) xs ys := by
  rw [List.all_eq_true] at h
  exact List.forall₂_iff_zip.mpr ⟨hl, fun hab => h _ hab⟩

private theorem getD_le_of_forall₂ {xs : List ℕ} {us : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun a u => (!decide (u.1 < a)) = true) xs us) (j : ℕ) :
    xs.getD j 0 ≤ (us.map (·.1)).getD j 0 := by
  induction h generalizing j with
  | nil => simp
  | cons hab _ ih =>
    cases j with
    | zero => simpa using hab
    | succ j => simpa using ih j

private theorem getD_add_of_forall₂ {xs : List ℕ} {us : List (ℕ × ℕ)} {ws : List ℕ} {b : Bool}
    (h : List.Forall₂ (fun x u => decide ((pick [u.1, x] [true, b]).sum = u.2) = true) xs us)
    (h' : List.Forall₂ (fun u w => decide (u.2 = w) = true) us ws) (j : ℕ) :
    (us.map (·.1)).getD j 0 + (if b then xs.getD j 0 else 0) = ws.getD j 0 := by
  induction h generalizing ws j with
  | nil => cases h'; cases b <;> simp
  | cons hab _ ih =>
    cases h' with
    | cons huw h'' =>
      cases j with
      | zero => cases b <;> simp_all [pick]
      | succ j => simpa using ih h'' j

private theorem sum_pick_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ) (w : List Bool),
    (pick (List.ofFn f) w).sum = ∑ q : Fin n, if w.getD q false then f q else 0
  | 0, f, w => by simp [pick]
  | n + 1, f, w => by
    rw [List.ofFn_succ, Fin.sum_univ_succ, Cslib.Complexity.Karp.SSVerify.sum_pick_cons,
      sum_pick_ofFn]
    cases w <;> simp

/-- A duplicate-free list of `m` naturals below `m` holds each natural below `m`. -/
private theorem mem_of_nodup {l : List ℕ} {m : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < m)
    (hlen : l.length = m) {j : ℕ} (hj : j < m) : j ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range m := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hcard : (Finset.range m).card ≤ l.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
  have := Finset.eq_of_subset_of_card_le hsub hcard
  exact List.mem_toFinset.mp (this ▸ Finset.mem_range.mpr hj)

/-- The entries of `L` that are processes (below `n`) not aborted by `mask`, in order. -/
private def redSeq (n : ℕ) (mask : List Bool) (L : List ℕ) : List (Fin n) :=
  L.filterMap fun l => if h : l < n ∧ mask.getD l false = false then some ⟨l, h.1⟩ else none

private theorem mem_redSeq {n : ℕ} {mask : List Bool} {L : List ℕ} {q : Fin n} :
    q ∈ redSeq n mask L ↔ q.val ∈ L ∧ mask.getD q false = false := by
  simp only [redSeq, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    split at he
    · next h =>
      cases he
      exact ⟨hl, h.2⟩
    · cases he
  · rintro ⟨hq, hm⟩
    refine ⟨q.val, hq, ?_⟩
    exact dite_eq_left_of_eq_true (eq_true ⟨q.isLt, hm⟩)

private theorem nodup_redSeq {n : ℕ} {mask : List Bool} {L : List ℕ} (h : L.Nodup) :
    (redSeq n mask L).Nodup := by
  refine h.filterMap fun a a' b ha ha' => ?_
  have key : ∀ x, b ∈ (if h : x < n ∧ mask.getD x false = false then some (⟨x, h.1⟩ : Fin n)
      else none) → x = b.val := by
    intro x hx
    rw [Option.mem_def] at hx
    split at hx
    · exact congrArg Fin.val (Option.some.inj hx)
    · exact absurd hx (by simp)
  exact (key a ha).trans (key a' ha').symm

/-- **The steps reduce.** The processes of passing steps that are not aborted form a reduction
sequence from the first free vector. -/
private theorem reduces_of_steps (i : DeadlockRecoveryInstance) (mask : List Bool) (we : List ℕ) :
    ∀ st : List (ℕ × List (ℕ × ℕ)),
      ((st.zip (vecs st we).tail).all fun x => stepOk i.2.1 mask x.1 x.2) = true →
      (state i).Reduces (fun j => ((vecs st we).headD []).getD j 0)
        (redSeq i.2.1.length mask (st.map (·.1)))
  | [], _ => trivial
  | σ :: rest, h => by
    have hV : vecs rest we = (vecs rest we).headD [] :: (vecs rest we).tail := by
      cases rest <;> rfl
    have ht : (vecs (σ :: rest) we).tail = vecs rest we := rfl
    rw [ht, hV, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have ih := reduces_of_steps i mask we rest (by rw [hV]; exact h.2)
    have h1 := h.1
    simp only [stepOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨hlt, hreq⟩, hu₁, hu₂⟩, hl₁, hl₂⟩ := h1
    have hp : i.2.1.getD σ.1 (0, [], []) = i.2.1[σ.1] := List.getD_eq_getElem _ _ hlt
    rw [hp] at hreq hu₁ hu₂
    have hU := forall₂_of_all
      (P := fun x u => decide ((pick [u.1, x] [true, !mask.getD σ.1 false]).sum = u.2)) hu₁ hu₂
    have hL := forall₂_of_all (P := fun u w => decide (u.2 = w)) hl₁ hl₂
    have hw : ((vecs (σ :: rest) we).headD []) = σ.2.map (·.1) := rfl
    rw [hw]
    simp only [List.map_cons, redSeq, List.filterMap_cons]
    by_cases hm : mask.getD σ.1 false = true
    · have hc : ¬(σ.1 < i.2.1.length ∧ mask.getD σ.1 false = false) := by
        rintro ⟨-, h'⟩
        exact absurd (hm.symm.trans h') (by decide)
      rw [dite_eq_right_of_eq_false (eq_false hc)]
      have he : (fun j : Fin (numResources i) => (σ.2.map (·.1)).getD j 0) =
          fun j : Fin (numResources i) => ((vecs rest we).headD []).getD j 0 := by
        funext j
        have := getD_add_of_forall₂ hU hL j
        simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false, add_zero] at this
        exact this
      rw [he]
      exact ih
    · have hm' : mask.getD σ.1 false = false := by simpa using hm
      rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hm'⟩)]
      simp only [hm', Bool.false_eq_true, false_or] at hreq
      have hR := forall₂_of_all (P := fun a u => !decide (u.1 < a)) hreq.1 hreq.2
      refine ⟨fun j => getD_le_of_forall₂ hR j, ?_⟩
      have he : (fun j : Fin (numResources i) => (σ.2.map (·.1)).getD j 0) +
          (state i).alloc ⟨σ.1, hlt⟩ =
            fun j : Fin (numResources i) => ((vecs rest we).headD []).getD j 0 := by
        funext j
        have := getD_add_of_forall₂ hU hL j
        simp only [hm', Bool.not_false, ite_true] at this
        simpa [state, alloc] using this
      rw [he]
      exact ih

private theorem forall_mem_of_forall₂ {α β : Type} {R : α → β → Prop} {P : α → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (hP : ∀ a b, R a b → P a) :
    ∀ a ∈ xs, P a := by
  induction h with
  | nil => simp
  | cons hab _ ih => exact List.forall_mem_cons.mpr ⟨hP _ _ hab, ih⟩

/-- What a passing resource record says about its resource. -/
private theorem resOk_spec {B : List ℕ} {ps : List (ℕ × List ℕ × List ℕ)} {mask : List Bool}
    {W0 : List ℕ} {ρ : ResRec} (h : resOk B ps mask W0 ρ = true) :
    ρ.1 < B.length ∧
      (∀ q : Fin ps.length, ps[q].2.1.getD ρ.1 0 + ps[q].2.2.getD ρ.1 0 ≤ B.getD ρ.1 0) ∧
      ρ.2.2 + ∑ q : Fin ps.length, ps[q].2.1.getD ρ.1 0 = B.getD ρ.1 0 ∧
      ρ.2.2 + (∑ q : Fin ps.length, if mask.getD q false then ps[q].2.1.getD ρ.1 0 else 0) =
        W0.getD ρ.1 0 := by
  simp only [resOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj, hl, hall⟩, hsum⟩, hfree⟩ := h
  have hF := forall₂_of_all (P := fun t p => colOk (B.getD ρ.1 0) ρ.1 t p) hl hall
  have hcol : ρ.2.1.map (·.1) = List.ofFn fun q : Fin ps.length => ps[q].2.1.getD ρ.1 0 := by
    apply List.ext_getElem (by simp [hl])
    intro k hk₁ hk₂
    have := hF.get (i := k) (by simpa using hk₁) (by simpa [hl] using hk₁)
    simp only [colOk, Bool.and_eq_true, decide_eq_true_eq, List.get_eq_getElem] at this
    simp only [List.getElem_map, List.getElem_ofFn, Fin.getElem_fin]
    exact this.1.1
  refine ⟨hj, fun q => ?_, ?_, ?_⟩
  · have := hF.get (i := q) (by rw [hl]; exact q.isLt) q.isLt
    simp only [colOk, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons, List.sum_nil,
      List.get_eq_getElem] at this
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
    have h₃' := of_decide_eq_true h₃
    simp only [Fin.getElem_fin]
    omega
  · rwa [List.sum_cons, hcol, List.sum_ofFn] at hsum
  · rw [hcol] at hfree
    simpa only [pick, List.headD_cons, ite_true, List.tail_cons, List.sum_cons,
      sum_pick_ofFn] using hfree

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible
recovery. -/
private theorem check_sound {i : DeadlockRecoveryInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ DeadlockRecoveryFeasible i := by
  classical
  obtain ⟨B, ps, K⟩ := i
  obtain ⟨mask, s, rs, st, we⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hcost, hrlen⟩, hrnd⟩, hres⟩, hprocs⟩, hslen⟩, hsnd⟩, hsteps⟩ := h
  rw [List.all_eq_true] at hres hprocs
  have hres' := fun ρ hρ => resOk_spec (hres ρ hρ)
  have hcov : ∀ j < B.length, ∃ ρ ∈ rs, ρ.1 = j := by
    intro j hj
    refine List.mem_map.mp (mem_of_nodup hrnd (fun x hx => ?_) (by simpa using hrlen) hj)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    exact (hres' ρ hρ).1
  have hVlen : (vecs st we).tail.length = st.length := by simp [vecs]
  have hstF := forall₂_of_all (P := fun σ w => stepOk ps mask σ w) hVlen.symm hsteps
  have hstlt : ∀ x ∈ st.map (·.1), x < ps.length := by
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
    refine forall_mem_of_forall₂ hstF (P := fun σ => σ.1 < ps.length) (fun σ w hσw => ?_) σ hσ
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hσw
    exact hσw.1.1.1
  refine ⟨⟨fun p hp => ?_, fun j hj => ?_, fun p j hj => ?_, fun p => ?_⟩, ?_⟩
  · have := hprocs p hp
    simp only [procOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2⟩
  · obtain ⟨ρ, hρ, rfl⟩ := hcov j hj
    have := (hres' ρ hρ).2.2.1
    change (∑ q : Fin ps.length, ps[q].2.1.getD ρ.1 0) ≤ B.getD ρ.1 0
    omega
  · obtain ⟨ρ, hρ, rfl⟩ := hcov j hj
    exact (hres' ρ hρ).2.1 p
  · have := hprocs ps[p] (List.getElem_mem p.isLt)
    simp only [procOk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at this
    obtain ⟨-, ρ, hρ, hlt⟩ := this
    obtain ⟨hj, -, hsum, -⟩ := hres' ρ hρ
    refine ⟨ρ.1, hj, ?_⟩
    change B.getD ρ.1 0 < ps[p].2.2.getD ρ.1 0 + ∑ q : Fin ps.length, ps[q].2.1.getD ρ.1 0
    omega
  · refine ⟨Finset.univ.filter fun q : Fin ps.length => mask.getD q false = true, ?_,
      redSeq ps.length mask (st.map (·.1)), nodup_redSeq hsnd, fun q => ?_, ?_⟩
    · have hofn : ps.map (·.1) = List.ofFn fun q : Fin ps.length => ps[q].1 :=
        (List.ofFn_getElem_eq_map (l := ps) (f := fun p => p.1)).symm
      rw [hofn] at hcost
      simp only [pick, List.headD_cons, ite_true, List.tail_cons, List.sum_cons,
        sum_pick_ofFn] at hcost
      have he : (∑ q ∈ Finset.univ.filter fun q : Fin ps.length => mask.getD q false = true,
          cost (B, ps, K) q) = ∑ q : Fin ps.length, if mask.getD q false then ps[q].1 else 0 := by
        rw [Finset.sum_filter]
        rfl
      rw [he]
      exact hcost ▸ Nat.le_add_left _ _
    · rw [mem_redSeq, Finset.mem_filter]
      have hq := mem_of_nodup hsnd hstlt (by simpa using hslen) q.isLt
      simp [hq]
    · have he : free (B, ps, K) (Finset.univ.filter fun q : Fin ps.length =>
          mask.getD q false = true) =
            fun j : Fin (numResources (B, ps, K)) => ((vecs st we).headD []).getD j 0 := by
        funext j
        obtain ⟨ρ, hρ, hρj⟩ := hcov j j.isLt
        obtain ⟨-, -, h₁, h₂⟩ := hres' ρ hρ
        rw [hρj] at h₁ h₂
        simp only [free, Finset.compl_filter, Finset.sum_filter]
        change B.getD j 0 - _ = _
        have hs : (∑ q : Fin ps.length, ps[q].2.1.getD j 0) =
            (∑ q : Fin ps.length, if mask.getD q false then ps[q].2.1.getD j 0 else 0) +
              ∑ q : Fin ps.length, if ¬mask.getD q false = true then
                alloc (B, ps, K) q j else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          cases mask.getD q false <;> simp [alloc]
        omega
      rw [he]
      exact reduces_of_steps (B, ps, K) mask we st hsteps

/-! ### Completeness -/

/-- The steps and the final free vector that run the processes of `l` from the free vector `f`,
skipping the free-vector update of the processes in `A`. -/
private def stepsOf (i : DeadlockRecoveryInstance) (A : Finset (Fin i.2.1.length)) :
    (Fin (numResources i) → ℕ) → List (Fin i.2.1.length) → List (ℕ × List (ℕ × ℕ)) × List ℕ
  | f, [] => ([], List.ofFn f)
  | f, q :: rest =>
    ((q.val, List.ofFn fun j => (f j, (if q ∈ A then f else f + (state i).alloc q) j)) ::
        (stepsOf i A (if q ∈ A then f else f + (state i).alloc q) rest).1,
      (stepsOf i A (if q ∈ A then f else f + (state i).alloc q) rest).2)

private theorem map_stepsOf (i : DeadlockRecoveryInstance) (A : Finset (Fin i.2.1.length)) :
    ∀ (l : List (Fin i.2.1.length)) (f : Fin (numResources i) → ℕ),
      (stepsOf i A f l).1.map (·.1) = l.map Fin.val
  | [], _ => rfl
  | q :: rest, f => by
    simp only [stepsOf, List.map_cons, map_stepsOf i A rest]

private theorem all_zip_of_getElem {α β : Type} {xs : List α} {ys : List β}
    {P : α × β → Bool}
    (h : ∀ k (h₁ : k < xs.length) (h₂ : k < ys.length), P (xs[k], ys[k]) = true) :
    (xs.zip ys).all P = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_zip, lt_min_iff] at hk
  simpa [List.getElem_zip] using h k hk.1 hk.2

/-- **The steps of a reduction pass.** For a well-formed instance, if the processes of `l` outside
`A`, in order, form a reduction sequence from `f`, the steps of `stepsOf` pass, and their first
free vector is `f`. -/
private theorem chain_stepsOf {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    (A : Finset (Fin i.2.1.length)) :
    ∀ (l : List (Fin i.2.1.length)) (f : Fin (numResources i) → ℕ),
      (state i).Reduces f (l.filter fun q => decide (q ∉ A)) →
      ((stepsOf i A f l).1.zip (vecs (stepsOf i A f l).1 (stepsOf i A f l).2).tail).all
          (fun x => stepOk i.2.1 (List.ofFn fun q => decide (q ∈ A)) x.1 x.2) = true ∧
        (vecs (stepsOf i A f l).1 (stepsOf i A f l).2).headD [] = List.ofFn f
  | [], f, _ => ⟨rfl, rfl⟩
  | q :: rest, f, h => by
    set f' := if q ∈ A then f else f + (state i).alloc q with hf'
    have hred : (state i).Reduces f' (rest.filter fun q => decide (q ∉ A)) ∧
        (q ∉ A → (state i).request q ≤ f) := by
      by_cases hq : q ∈ A
      · simp only [List.filter_cons, hq, not_true_eq_false, decide_false] at h
        exact ⟨by simpa [hf', hq] using h, fun h' => absurd hq h'⟩
      · simp only [List.filter_cons, hq, not_false_eq_true, decide_true, ite_true,
          State.reduces_cons] at h
        exact ⟨by simpa [hf', hq] using h.2, fun _ => h.1⟩
    obtain ⟨ih₁, ih₂⟩ := chain_stepsOf hw A rest f' hred.1
    set r := stepsOf i A f' rest with hr
    have hV : vecs r.1 r.2 = List.ofFn f' :: (vecs r.1 r.2).tail := by
      rw [← ih₂]
      cases r.1 <;> rfl
    have hs : stepsOf i A f (q :: rest) =
        ((q.val, List.ofFn fun j => (f j, f' j)) :: r.1, r.2) := rfl
    refine ⟨?_, by rw [hs]; simp [vecs, List.map_ofFn, Function.comp_def]⟩
    rw [hs]
    change ((((q.val, List.ofFn fun j => (f j, f' j)) :: r.1).zip (vecs r.1 r.2)).all _) = true
    rw [hV, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ih₁⟩
    have hmq : (List.ofFn fun q => decide (q ∈ A)).getD q.val false = decide (q ∈ A) := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hp : i.2.1.getD q.val (0, [], []) = i.2.1[q.val] := List.getD_eq_getElem _ _ q.isLt
    have hlen := hw.1 i.2.1[q.val] (List.getElem_mem q.isLt)
    simp only [stepOk, hmq, hp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.length_ofFn]
    refine ⟨⟨⟨q.isLt, ?_⟩, hlen.1, ?_⟩, by simp, ?_⟩
    · by_cases hq : q ∈ A
      · exact Or.inl hq
      · refine Or.inr ⟨hlen.2, all_zip_of_getElem fun k h₁ h₂ => ?_⟩
        have := hred.2 hq ⟨k, by simpa using h₂⟩
        simp only [List.getElem_ofFn, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
        simp only [state, request, Fin.getElem_fin, List.getD_eq_getElem _ _ h₁] at this
        exact this
    · refine all_zip_of_getElem fun k h₁ h₂ => ?_
      simp only [List.getElem_ofFn, decide_eq_true_eq]
      by_cases hq : q ∈ A
      · simp [hf', hq, pick]
      · simp only [hf', hq, ite_false, decide_false, Bool.not_false, pick, List.headD_cons,
          ite_true, List.tail_cons, List.sum_cons, List.sum_nil, add_zero,
          Pi.add_apply, state, alloc, Fin.getElem_fin, List.getD_eq_getElem _ _ h₁]
    · exact all_zip_of_getElem fun k h₁ h₂ => by simp

/-- The certificate of an abort set `A` and an order `L` of the other processes: the mask of `A`,
the slack of the cost bound, the record of every resource (its index, its column of entries and
`D_j`), and the steps, with the final free vector, that run `L` and then the processes of `A`. -/
private noncomputable def certificateOf (i : DeadlockRecoveryInstance)
    (A : Finset (Fin i.2.1.length))
    (L : List (Fin i.2.1.length)) : Certificate :=
  (List.ofFn fun q => decide (q ∈ A), i.2.2 - ∑ q ∈ A, cost i q,
    List.ofFn fun j : Fin (numResources i) => (j.val,
      List.ofFn fun q : Fin i.2.1.length =>
        (alloc i q j, request i q j, bound i j - (alloc i q j + request i q j)),
      bound i j - ∑ q, alloc i q j),
    (stepsOf i A (free i A) (L ++ A.toList)).1, (stepsOf i A (free i A) (L ++ A.toList)).2)

/-- **Completeness.** A well-formed instance with a feasible recovery passes the certificate of
that recovery. -/
private theorem check_complete {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    {A : Finset (Fin i.2.1.length)} (hA : ∑ q ∈ A, cost i q ≤ i.2.2)
    {L : List (Fin i.2.1.length)} (hnd : L.Nodup) (hmem : ∀ q, q ∈ L ↔ q ∉ A)
    (hred : (state i).Reduces (free i A) L) : check i (certificateOf i A L) = true := by
  classical
  obtain ⟨B, ps, K⟩ := i
  change ∑ q ∈ A, cost (B, ps, K) q ≤ K at hA
  set F := A.toList with hF
  have hFmem : ∀ q, q ∈ F ↔ q ∈ A := fun q => Finset.mem_toList
  have hFnd : F.Nodup := A.nodup_toList
  have hfilt : (L ++ F).filter (fun q => decide (q ∉ A)) = L := by
    rw [List.filter_append, List.filter_eq_self.mpr fun q hq => by simpa using (hmem q).mp hq,
      List.filter_eq_nil_iff.mpr fun q hq => by simpa using (hFmem q).mp hq, List.append_nil]
  obtain ⟨hch, hhead⟩ := chain_stepsOf hw A (L ++ F) (free _ A) (by rw [hfilt]; exact hred)
  have hLcard : L.length = Aᶜ.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext q
    simp [hmem]
  have hFcard : F.length = A.card := A.length_toList
  have hofn : ps.map (·.1) = List.ofFn fun q : Fin ps.length => ps[q].1 :=
    (List.ofFn_getElem_eq_map (l := ps) (f := fun p => p.1)).symm
  have hmq : ∀ q : Fin ps.length,
      (List.ofFn fun q : Fin ps.length => decide (q ∈ A)).getD q false = decide (q ∈ A) :=
    fun q => by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp only [check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨decide_eq_true ?_, decide_eq_true (by simp [certificateOf, numResources])⟩,
    decide_eq_true ?_⟩, ?_⟩, ?_⟩, decide_eq_true ?_⟩, decide_eq_true ?_⟩, hch⟩
  · dsimp only [certificateOf]
    rw [hofn]
    simp only [pick, List.headD_cons, ite_true, List.tail_cons, List.sum_cons, sum_pick_ofFn,
      hmq, decide_eq_true_eq, Fintype.sum_ite_mem]
    change (K - ∑ q ∈ A, cost (B, ps, K) q) + ∑ q ∈ A, cost (B, ps, K) q = K
    omega
  · dsimp only [certificateOf]
    simp only [List.map_ofFn, Function.comp_def]
    exact List.nodup_ofFn.mpr Fin.val_injective
  · dsimp only [certificateOf]
    refine List.all_eq_true.mpr fun ρ hρ => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hρ
    rw [hhead]
    have hcol : (List.ofFn fun q : Fin ps.length => (alloc (B, ps, K) q j, request (B, ps, K) q j,
        bound (B, ps, K) j - (alloc (B, ps, K) q j + request (B, ps, K) q j))).map (·.1) =
        List.ofFn fun q => alloc (B, ps, K) q j := by
      simp [List.map_ofFn, Function.comp_def]
    have hsum := hw.2.1 j j.isLt
    simp only [resOk, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn]
    refine ⟨⟨⟨j.isLt, by simp, all_zip_of_getElem fun k h₁ h₂ => ?_⟩, ?_⟩, ?_⟩
    · have := hw.2.2.1 ⟨k, h₂⟩ j j.isLt
      simp only [List.getElem_ofFn, colOk, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons,
        List.sum_nil]
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      change alloc (B, ps, K) ⟨k, h₂⟩ j + (request (B, ps, K) ⟨k, h₂⟩ j +
        (bound (B, ps, K) j - (alloc (B, ps, K) ⟨k, h₂⟩ j + request (B, ps, K) ⟨k, h₂⟩ j)) +
          0) = bound (B, ps, K) j
      omega
    · rw [List.sum_cons, hcol, List.sum_ofFn]
      change (bound (B, ps, K) j - ∑ q, alloc (B, ps, K) q j) + ∑ q, alloc (B, ps, K) q j =
        bound (B, ps, K) j
      omega
    · rw [hcol]
      simp only [pick, List.headD_cons, ite_true, List.tail_cons, List.sum_cons, sum_pick_ofFn,
        hmq, decide_eq_true_eq, Fintype.sum_ite_mem]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      have hsplit := Finset.sum_add_sum_compl A fun q => alloc (B, ps, K) q j
      change (bound (B, ps, K) j - ∑ q, alloc (B, ps, K) q j) + ∑ q ∈ A, alloc (B, ps, K) q j =
        bound (B, ps, K) j - ∑ q ∈ Aᶜ, alloc (B, ps, K) q j
      change _ ≤ bound (B, ps, K) j at hsum
      omega
  · dsimp only [certificateOf]
    refine List.all_eq_true.mpr fun p hp => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, hlt⟩ := hw.2.2.2 ⟨k, hk⟩
    have hlen := hw.1 ps[k] hp
    simp only [procOk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_ofFn]
    refine ⟨hlen, _, ⟨⟨j, hj⟩, rfl⟩, ?_⟩
    have hsum := hw.2.1 j hj
    change bound (B, ps, K) j - ∑ q, alloc (B, ps, K) q j < request (B, ps, K) ⟨k, hk⟩ j
    omega
  · dsimp only [certificateOf]
    rw [← List.length_map (f := (·.1)), map_stepsOf, List.length_map, List.length_append,
      hLcard, hFcard, Nat.add_comm, Finset.card_add_card_compl, Fintype.card_fin]
  · dsimp only [certificateOf]
    rw [map_stepsOf]
    refine (List.nodup_append.mpr ⟨hnd, hFnd, fun a ha b hb hab => ?_⟩).map Fin.val_injective
    exact (hmem a).mp ha (hab ▸ (hFmem b).mp hb)

/-! ### Raw bit strings -/

/-- A raw polynomial-time map out of a polynomial-time canonicalizable type is computed in
polynomial time on every bit string that decodes. -/
private theorem exists_rawMap {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hc : PolyCanonical α) (hg : PolyRaw g) :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ x a, bitDecode (α := α) x = some a → F x = bitEncode (g a) := by
  obtain ⟨C, hC, hCe⟩ := hc
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨fun x => G (C x), hC.comp hG, fun x a h => (congrArg G (hCe x a h)).trans (hGe a)⟩

/-- The first components of a list of pairs of a natural and an element of a polynomial-time
canonicalizable type are computed in polynomial time on every bit string that decodes. -/
private theorem exists_fstMap {β : Type} [BitstringEncoding β] (hβ : PolyCanonical β) :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ x (l : List (ℕ × β)), bitDecode x = some l → F x = bitEncode (l.map (·.1)) :=
  exists_rawMap (polyCanonical_list (polyCanonical_prod polyCanonical_nat hβ))
    (PolyRaw.listMap PolyRaw.id (PolyRaw.comp PolyRaw.snd PolyRaw.fst))

open Classical in
/-- The first components of a raw list of pairs of a natural and an element of `β`, through a
polynomial-time map chosen to give, on every bit string that decodes as such a list, the encoding
of its list of first components (`firsts_eq`); the identity when there is no such map. -/
private noncomputable def firsts (β : Type) [BitstringEncoding β] (x : List Bool) : List Bool :=
  if h : ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ y (l : List (ℕ × β)), bitDecode y = some l → F y = bitEncode (l.map (·.1)) then
    h.choose x
  else x

private theorem firsts_eq {β : Type} [BitstringEncoding β] (hβ : PolyCanonical β)
    {x : List Bool} {l : List (ℕ × β)} (h : bitDecode x = some l) :
    firsts β x = bitEncode (l.map (·.1)) := by
  have hex := exists_fstMap hβ
  rw [firsts, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2 x l h

private theorem isPolyTime_firsts {β : Type} [BitstringEncoding β] (hβ : PolyCanonical β) :
    IsPolyTime (firsts β) := by
  have hex := exists_fstMap hβ
  have he : firsts β = hex.choose := funext fun x => by
    rw [firsts, dite_eq_left_of_eq_true (eq_true hex)]
  rw [he]
  exact hex.choose_spec.1

/-- The free vectors of steps and a final free vector are computed in polynomial time on every
bit string that decodes. -/
private theorem exists_vecsMap : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ x (p : List (ℕ × List (ℕ × ℕ)) × List ℕ), bitDecode x = some p →
      F x = bitEncode (vecs p.1 p.2) :=
  exists_rawMap (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
      (polyCanonical_list polyCanonical_nat))
    (PolyRaw.append (PolyRaw.listMap PolyRaw.fst
      (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
        (PolyRaw.listMap PolyRaw.id (PolyRaw.comp PolyRaw.snd PolyRaw.fst))))
      (PolyRaw.singleton PolyRaw.snd))

/-- The free vectors of raw steps and a raw final free vector, through a polynomial-time map
chosen to give, on every bit string that decodes as steps and a final free vector, the encoding
of their free vectors (`vecsRaw_eq`). -/
private noncomputable def vecsRaw : List Bool → List Bool := exists_vecsMap.choose

private theorem vecsRaw_eq {y : List Bool} {st : List (ℕ × List (ℕ × ℕ))} {we : List ℕ}
    (h : bitDecode y = some (st, we)) : vecsRaw y = bitEncode (vecs st we) :=
  exists_vecsMap.choose_spec.2 y (st, we) h

/-- A raw payload, normalized and framed. -/
private def nrm (p : List Bool) : List Bool := delimit (normalizeNat p)

private theorem nrm_eq (p : List Bool) : nrm p = delimit (bitEncode (decodeNat p)) := by
  rw [nrm, normalizeNat_eq_encode_decode]
  rfl

private theorem nrm_append (p : List Bool) (l : List ℕ) :
    nrm p ++ bitEncode l = bitEncode (decodeNat p :: l) := by
  rw [nrm_eq, PolyRaw.encode_cons]

private theorem nrm_single (p : List Bool) : nrm p = bitEncode [decodeNat p] := by
  rw [← nrm_append, PolyRaw.encode_nil, List.append_nil]

/-- The SUBSET-SUM check with every number chosen. -/
private def ssAll (z : List Bool) : Bool := ssCheck z (z.map fun _ => true)

/-- On a target `t` followed by numbers `l`, the SUBSET-SUM verifier with choice bits `w` checks
that the numbers chosen by `w` sum to `t`. -/
private theorem ssCheck_frames (t : ℕ) (l : List ℕ) (w : List Bool) :
    ssCheck (delimit (bitEncode t) ++ bitEncode l) w = decide ((pick l w).sum = t) := by
  have he : delimit (bitEncode t) ++ bitEncode l = Cslib.Complexity.Karp.encodeSS l t := by
    simp only [Cslib.Complexity.Karp.encodeSS, PolyRaw.encode_list, List.flatMap, List.map_map]
    rfl
  rw [he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]

private theorem ssAll_frames (t : ℕ) (l : List ℕ) :
    ssAll (delimit (bitEncode t) ++ bitEncode l) = decide (l.sum = t) := by
  rw [ssAll, ssCheck_frames, List.map_const', Cslib.Complexity.SSVerifierSum.pick_all _ _ ?_]
  have := PolyRaw.length_le_encode_list l
  simp only [List.length_append]
  omega

private theorem decodeNat_frameAt {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) (j : List Bool) :
    decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact Option.some.inj (frameAt_decode h hj)
  · obtain ⟨bs, rfl, hf⟩ := (KAnonymity.bitDecode_list_iff x as).mp h
    rw [List.getD_eq_default _ _ (by omega)]
    simp only [frameAt, undelimitBlocks_flatten_delimit]
    rw [List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)]
    rfl

private theorem headD_frameAt {x : List Bool} {as : List Bool}
    (h : bitDecode (α := List Bool) x = some as) (j : List Bool) :
    (frameAt j x).headD false = as.getD (decodeNat j) false := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj, bool_eq_of_decode (frameAt_decode h hj)]
    rfl
  · obtain ⟨bs, rfl, hf⟩ := (KAnonymity.bitDecode_list_iff x as).mp h
    rw [List.getD_eq_default _ _ (by omega)]
    simp only [frameAt, undelimitBlocks_flatten_delimit]
    rw [List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)]
    rfl

private theorem eq_encode_of_decode {M mask : List Bool}
    (h : bitDecode (α := List Bool) M = some mask) : M = bitEncode mask := by
  obtain ⟨bs, rfl, hf⟩ := (KAnonymity.bitDecode_list_iff M mask).mp h
  clear h
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    rw [List.map_cons, List.flatten_cons, bool_eq_of_decode hba, ih]
    rfl

/-! ### The check on raw bit strings -/

/-- A column entry `t` at a process `p`, read on `delimit j ++ b` for a resource `j` with bound
`b`. -/
private def colOkRaw (c t p : List Bool) : Bool :=
  decide (decodeNat (firstFrame t) =
      decodeNat (frameAt (firstFrame c) (firstFrame (afterFrame p)))) &&
    decide (decodeNat (firstFrame (afterFrame t)) =
      decodeNat (frameAt (firstFrame c) (afterFrame (afterFrame p)))) &&
    ssAll (nrm (afterFrame c) ++ (nrm (firstFrame t) ++ (nrm (firstFrame (afterFrame t)) ++
      nrm (afterFrame (afterFrame t)))))

/-- A resource record `ρ`, read on `delimit B ++ delimit P ++ delimit M ++ W` for the bounds `B`,
the processes `P`, the abort mask `M` and the first free vector `W`. -/
private noncomputable def resOkRaw (c ρ : List Bool) : Bool :=
  frameLt (firstFrame ρ) (firstFrame c) &&
    all2 colOkRaw (delimit (firstFrame ρ) ++ frameAt (firstFrame ρ) (firstFrame c))
      (firstFrame (afterFrame ρ)) (firstFrame (afterFrame c)) &&
    ssAll (nrm (frameAt (firstFrame ρ) (firstFrame c)) ++
      (nrm (afterFrame (afterFrame ρ)) ++ firsts (ℕ × ℕ) (firstFrame (afterFrame ρ)))) &&
    ssCheck (nrm (frameAt (firstFrame ρ) (afterFrame (afterFrame (afterFrame c)))) ++
        (nrm (afterFrame (afterFrame ρ)) ++ firsts (ℕ × ℕ) (firstFrame (afterFrame ρ))))
      (true :: unframeBits (firstFrame (afterFrame (afterFrame c))))

/-- A process `p`, read on `delimit B ++ R` for the bounds `B` and the resource records `R`. -/
private def procOkRaw (c p : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (firstFrame (afterFrame p)) (firstFrame c) &&
    all2 (fun _ _ _ => true) [] (afterFrame (afterFrame p)) (firstFrame c) &&
    anyF (fun a ρ => decide (decodeNat (afterFrame (afterFrame ρ)) <
      decodeNat (frameAt (firstFrame ρ) a))) (afterFrame (afterFrame p)) (afterFrame c)

/-- A step `σ` with the next free vector `v`, read on `delimit P ++ M` for the processes `P` and
the abort mask `M`. -/
private def stepOkRaw (c σ v : List Bool) : Bool :=
  frameLt (firstFrame σ) (firstFrame c) &&
    ((frameAt (firstFrame σ) (afterFrame c)).headD false ||
      all2 (fun _ a u => !decide (decodeNat (firstFrame u) < decodeNat a)) []
        (afterFrame (afterFrame (frameAt (firstFrame σ) (firstFrame c)))) (afterFrame σ)) &&
    all2 (fun b x u => ssCheck (nrm (afterFrame u) ++ (nrm (firstFrame u) ++ nrm x)) (true :: b))
      (if (frameAt (firstFrame σ) (afterFrame c)).headD false then [false] else [true])
      (firstFrame (afterFrame (frameAt (firstFrame σ) (firstFrame c)))) (afterFrame σ) &&
    all2 (fun _ u v => decide (decodeNat (afterFrame u) = decodeNat v)) [] (afterFrame σ) v

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private noncomputable def checkRaw (x w : List Bool) : Bool :=
  let P := firstFrame (afterFrame x)
  let R := firstFrame (afterFrame (afterFrame w))
  let S := firstFrame (afterFrame (afterFrame (afterFrame w)))
  let V := vecsRaw (afterFrame (afterFrame (afterFrame w)))
  ssCheck (nrm (afterFrame (afterFrame x)) ++ (nrm (firstFrame (afterFrame w)) ++
      firsts (List ℕ × List ℕ) P)) (true :: unframeBits (firstFrame w)) &&
    all2 (fun _ _ _ => true) [] R (firstFrame x) &&
    BanksWinner.nodupRaw true (firsts (List (ℕ × ℕ × ℕ) × ℕ) R) &&
    allF resOkRaw (delimit (firstFrame x) ++ (delimit P ++ (delimit (firstFrame w) ++
      firstFrame V))) R &&
    allF procOkRaw (delimit (firstFrame x) ++ R) P &&
    all2 (fun _ _ _ => true) [] S P &&
    BanksWinner.nodupRaw true (firsts (List (ℕ × ℕ)) S) &&
    all2 stepOkRaw (delimit P ++ firstFrame w) S (afterFrame V)

/-! ### The raw check reads the decoded instance -/

private theorem colOkRaw_eq (j b t p : List Bool) {tr : ℕ × ℕ × ℕ}
    {pr : ℕ × List ℕ × List ℕ} (ht : bitDecode t = some tr) (hp : bitDecode p = some pr) :
    colOkRaw (delimit j ++ b) t p = colOk (decodeNat b) (decodeNat j) tr pr := by
  obtain ⟨t₁, t₂, t₃⟩ := tr
  obtain ⟨c, r, a⟩ := pr
  obtain ⟨ht₁, ht'⟩ := decode_pair_fields ht
  obtain ⟨ht₂, ht₃⟩ := decode_pair_fields ht'
  obtain ⟨-, hp'⟩ := decode_pair_fields hp
  obtain ⟨hr, ha⟩ := decode_pair_fields hp'
  simp only [colOkRaw, colOk, firstFrame_delimit, afterFrame_delimit]
  rw [nrm_single (afterFrame (afterFrame t)), nrm_append (firstFrame (afterFrame t)),
    nrm_append (firstFrame t), nrm_eq b, ssAll_frames, decodeNat_frameAt hr, decodeNat_frameAt ha,
    decodeNat_eq_of_decode ht₁,
    decodeNat_eq_of_decode ht₂,
    decodeNat_eq_of_decode ht₃]

private theorem resOkRaw_eq {Bw Pw Mw Ww ρw : List Bool} {B : List ℕ}
    {ps : List (ℕ × List ℕ × List ℕ)} {mask : List Bool} {W0 : List ℕ} {ρ : ResRec}
    (hB : bitDecode Bw = some B) (hP : bitDecode Pw = some ps) (hM : bitDecode Mw = some mask)
    (hW : bitDecode Ww = some W0) (hρ : bitDecode ρw = some ρ) :
    resOkRaw (delimit Bw ++ (delimit Pw ++ (delimit Mw ++ Ww))) ρw = resOk B ps mask W0 ρ := by
  obtain ⟨j, col, D⟩ := ρ
  obtain ⟨hj, hρ'⟩ := decode_pair_fields hρ
  obtain ⟨hcol, hD⟩ := decode_pair_fields hρ'
  have ej := decodeNat_eq_of_decode hj
  simp only [resOkRaw, resOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hB,
    all2_decode hcol hP (fun t p tr pr ht hp => colOkRaw_eq _ _ t p ht hp),
    firsts_eq (polyCanonical_prod polyCanonical_nat polyCanonical_nat) hcol]
  rw [nrm_append (afterFrame (afterFrame ρw)), nrm_eq (frameAt (firstFrame ρw) Bw),
    nrm_eq (frameAt (firstFrame ρw) Ww), ssAll_frames, ssCheck_frames, decodeNat_frameAt hB,
    decodeNat_frameAt hW, decodeNat_eq_of_decode hD, ej,
    eq_encode_of_decode hM, Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

private theorem procOkRaw_eq {Bw Rw pw : List Bool} {B : List ℕ} {rs : List ResRec}
    {p : ℕ × List ℕ × List ℕ} (hB : bitDecode Bw = some B) (hR : bitDecode Rw = some rs)
    (hp : bitDecode pw = some p) :
    procOkRaw (delimit Bw ++ Rw) pw = procOk B rs p := by
  obtain ⟨c, r, a⟩ := p
  obtain ⟨-, hp'⟩ := decode_pair_fields hp
  obtain ⟨hr, ha⟩ := decode_pair_fields hp'
  simp only [procOkRaw, procOk, firstFrame_delimit, afterFrame_delimit]
  rw [all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) hr hB fun _ _ _ _ _ _ => rfl,
    all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) ha hB fun _ _ _ _ _ _ => rfl]
  have ht : ∀ (l : List ℕ) (m : List ℕ), ((l.zip m).all fun _ => true) = true :=
    fun _ _ => List.all_eq_true.mpr fun _ _ => rfl
  rw [ht, ht, Bool.and_true, Bool.and_true]
  congr 1
  refine anyF_decode hR fun ρw ρ hρ => ?_
  obtain ⟨hj, hρ'⟩ := decode_pair_fields hρ
  obtain ⟨-, hD⟩ := decode_pair_fields hρ'
  rw [decodeNat_eq_of_decode hD, decodeNat_frameAt ha,
    decodeNat_eq_of_decode hj]

private theorem stepOkRaw_eq {Pw Mw σw vw : List Bool} {ps : List (ℕ × List ℕ × List ℕ)}
    {mask : List Bool} {σ : ℕ × List (ℕ × ℕ)} {v : List ℕ} (hP : bitDecode Pw = some ps)
    (hM : bitDecode Mw = some mask) (hσ : bitDecode σw = some σ) (hv : bitDecode vw = some v) :
    stepOkRaw (delimit Pw ++ Mw) σw vw = stepOk ps mask σ v := by
  obtain ⟨l, U⟩ := σ
  obtain ⟨hl, hU⟩ := decode_pair_fields hσ
  have el := decodeNat_eq_of_decode hl
  simp only [stepOkRaw, stepOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hP, el,
    headD_frameAt hM]
  by_cases hlt : l < ps.length
  · obtain ⟨-, hpl'⟩ := decode_pair_fields (frameAt_decode hP (j := firstFrame σw)
      (by rw [el]; exact hlt))
    obtain ⟨hr, ha⟩ := decode_pair_fields hpl'
    simp only [el, List.get_eq_getElem] at hr ha
    rw [List.getD_eq_getElem _ _ hlt]
    rw [all2_decode (Q := fun a u => !decide (u.1 < a)) ha hU (fun a u a' u' ha' hu' => by
        rw [decodeNat_eq_of_decode ha', decodeNat_eq_of_decode (decode_pair_fields hu').1]),
      all2_decode (Q := fun x u => decide ((pick [u.1, x] [true, !mask.getD l false]).sum = u.2))
        hr hU (fun x u x' u' hx' hu' => by
          rw [nrm_single x, nrm_append (firstFrame u), nrm_eq (afterFrame u), ssCheck_frames,
            decodeNat_eq_of_decode hx',
            decodeNat_eq_of_decode (decode_pair_fields hu').1,
            decodeNat_eq_of_decode (decode_pair_fields hu').2]
          cases mask.getD l false <;> rfl),
      all2_decode (Q := fun u v => decide (u.2 = v)) hU hv (fun u v u' v' hu' hv' => by
        rw [decodeNat_eq_of_decode (decode_pair_fields hu').2, decodeNat_eq_of_decode hv'])]
  · simp [hlt]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DeadlockRecoveryInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨B, ps, K⟩ := i
  obtain ⟨mask, s, rs, st, we⟩ := c
  obtain ⟨hB, hx'⟩ := decode_pair_fields hx
  obtain ⟨hP, hK⟩ := decode_pair_fields hx'
  obtain ⟨hM, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hs, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hR, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hS, -⟩ := decode_pair_fields hw₃
  have hVc : vecs st we = (vecs st we).headD [] :: (vecs st we).tail := by
    cases st <;> rfl
  have hV : vecsRaw (afterFrame (afterFrame (afterFrame w))) =
      delimit (bitEncode ((vecs st we).headD [])) ++ bitEncode (vecs st we).tail := by
    rw [vecsRaw_eq hw₃, ← PolyRaw.encode_cons, ← hVc]
  have hV₁ : bitDecode (firstFrame (vecsRaw (afterFrame (afterFrame (afterFrame w))))) =
      some ((vecs st we).headD []) := by
    rw [hV, firstFrame_delimit, bitDecode_bitEncode]
  have hV₂ : bitDecode (afterFrame (vecsRaw (afterFrame (afterFrame (afterFrame w))))) =
      some (vecs st we).tail := by
    rw [hV, afterFrame_delimit, bitDecode_bitEncode]
  have hVlen : (vecs st we).tail.length = st.length := by simp [vecs]
  simp only [checkRaw, check]
  rw [allF_decode (P := resOkRaw) hR (fun ρw ρ hρ => resOkRaw_eq hB hP hM hV₁ hρ),
    allF_decode (P := procOkRaw) hP (fun pw p hp => procOkRaw_eq hB hR hp),
    all2_decode (P := stepOkRaw) hS hV₂ (fun σw vw σ v hσ hv => stepOkRaw_eq hP hM hσ hv),
    all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) hR hB fun _ _ _ _ _ _ => rfl,
    all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) hS hP fun _ _ _ _ _ _ => rfl,
    firsts_eq (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list polyCanonical_nat)) hP,
    firsts_eq (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) polyCanonical_nat) hR,
    firsts_eq (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) hS,
    BanksWinner.nodupRaw_nat (bitDecode_bitEncode _),
    BanksWinner.nodupRaw_nat (bitDecode_bitEncode _), nrm_append (firstFrame (afterFrame w)),
    nrm_eq (afterFrame (afterFrame x)), ssCheck_frames,
    decodeNat_eq_of_decode hK,
    decodeNat_eq_of_decode hs, eq_encode_of_decode hM,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, hVlen]
  have ht : ∀ {γ δ : Type} (l : List γ) (m : List δ), ((l.zip m).all fun _ => true) = true :=
    fun _ _ => List.all_eq_true.mpr fun _ _ => rfl
  simp only [ht, Bool.and_true, decide_true]
  rfl

/-! ### The raw check is polynomial-time -/

private theorem polyMapConst (b : Bool) : IsPolyTime fun z : List Bool => z.map fun _ => b := by
  have he (z : List Bool) : scan (fun (_ : Unit) (_ : Bool) => ((), [b])) (fun _ => []) () z =
      z.map fun _ => b := by
    induction z <;> simp_all [scan]
  rw [show (fun z : List Bool => z.map fun _ => b) =
    scan (fun (_ : Unit) (_ : Bool) => ((), [b])) (fun _ => []) () from
      funext fun z => (he z).symm]
  exact polyScan _ _ _

private theorem polyTrue2 {c xs ys : List Bool → List Bool} (hc : IsPolyTime c)
    (hxs : IsPolyTime xs) (hys : IsPolyTime ys) :
    IsPolyTime fun s => all2 (fun _ _ _ => true) (c s) (xs s) (ys s) :=
  polyAll2 (Cslib.Complexity.isPolyTime_const true) hc hxs hys

private theorem polyColOkRaw {c t p : List Bool → List Bool} (hc : IsPolyTime c)
    (ht : IsPolyTime t) (hp : IsPolyTime p) :
    IsPolyTime fun s => colOkRaw (c s) (t s) (p s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn : IsPolyTime nrm :=
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp polyDelimit
  have hz := polyAppend ((hc.comp hA).comp hn) (polyAppend ((ht.comp hF).comp hn)
    (polyAppend (((ht.comp hA).comp hF).comp hn) (((ht.comp hA).comp hA).comp hn)))
  exact combine Bool.and (combine Bool.and
    (polyNatEq (ht.comp hF) (polyFrameAt (hc.comp hF) ((hp.comp hA).comp hF)))
    (polyNatEq ((ht.comp hA).comp hF) (polyFrameAt (hc.comp hF) ((hp.comp hA).comp hA))))
    ((polyPair hz (hz.comp (polyMapConst true))).comp Cslib.Complexity.Karp.isPolyTime_ssCheck)

private theorem polyResOkRaw {c ρ : List Bool → List Bool} (hc : IsPolyTime c)
    (hρ : IsPolyTime ρ) : IsPolyTime fun s => resOkRaw (c s) (ρ s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn : IsPolyTime nrm :=
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp polyDelimit
  have hj := hρ.comp hF
  have hcol := (hρ.comp hA).comp hF
  have hb := polyFrameAt hj (hc.comp hF)
  have hl := polyAppend (((hρ.comp hA).comp hA).comp hn)
    (hcol.comp (isPolyTime_firsts (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
  have hz := polyAppend (hb.comp hn) hl
  have hz' := polyAppend ((polyFrameAt hj (((hc.comp hA).comp hA).comp hA)).comp hn) hl
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hmask :
      IsPolyTime fun s => true :: unframeBits (firstFrame (afterFrame (afterFrame (c s)))) :=
    polyAppend (Cslib.Complexity.isPolyTime_const [true]) ((((hc.comp hA).comp hA).comp hF).comp hu)
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt hj (hc.comp hF))
    (polyAll2 (polyColOkRaw hF (hA.comp hF) (hA.comp hA)) (polyPack hj hb) hcol
      ((hc.comp hA).comp hF)))
    ((polyPair hz (hz.comp (polyMapConst true))).comp Cslib.Complexity.Karp.isPolyTime_ssCheck))
    ((polyPair hz' hmask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck)

private theorem polyProcOkRaw {c p : List Bool → List Bool} (hc : IsPolyTime c)
    (hp : IsPolyTime p) : IsPolyTime fun s => procOkRaw (c s) (p s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil := Cslib.Complexity.isPolyTime_const (α := List Bool) ([] : List Bool)
  exact combine Bool.and (combine Bool.and
    (polyTrue2 hnil ((hp.comp hA).comp hF) (hc.comp hF))
    (polyTrue2 hnil ((hp.comp hA).comp hA) (hc.comp hF)))
    (polyAnyF (polyNatLt ((hA.comp hA).comp hA) (polyFrameAt (hA.comp hF) hF))
      ((hp.comp hA).comp hA) (hc.comp hA))

private theorem polyStepOkRaw {c σ v : List Bool → List Bool} (hc : IsPolyTime c)
    (hσ : IsPolyTime σ) (hv : IsPolyTime v) :
    IsPolyTime fun s => stepOkRaw (c s) (σ s) (v s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil := Cslib.Complexity.isPolyTime_const (α := List Bool) ([] : List Bool)
  have hl := hσ.comp hF
  have hU := hσ.comp hA
  have hp := polyFrameAt hl (hc.comp hF)
  have hab := polyHead (polyFrameAt hl (hc.comp hA))
  have hn : IsPolyTime nrm :=
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp polyDelimit
  have hupd : IsPolyTime fun s => ssCheck (nrm (afterFrame (afterFrame (afterFrame s))) ++
      (nrm (firstFrame (afterFrame (afterFrame s))) ++ nrm (firstFrame (afterFrame s))))
      (true :: firstFrame s) :=
    (polyPair (polyAppend (((hA.comp hA).comp hA).comp hn)
      (polyAppend (((hA.comp hA).comp hF).comp hn) ((hA.comp hF).comp hn)))
      (polyAppend (Cslib.Complexity.isPolyTime_const [true]) hF)).comp
        Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt hl (hc.comp hF))
    (combine Bool.or hab (polyAll2
      (polyNotB (polyNatLt ((hA.comp hA).comp hF) (hA.comp hF))) hnil
      ((hp.comp hA).comp hA) hU)))
    (polyAll2 hupd (polyIte hab (Cslib.Complexity.isPolyTime_const [false])
      (Cslib.Complexity.isPolyTime_const [true])) ((hp.comp hA).comp hF) hU))
    (polyAll2 (polyNatEq ((hA.comp hF).comp hA) (hA.comp hA)) hnil hU hv)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil := Cslib.Complexity.isPolyTime_const (α := List Bool) ([] : List Bool)
  have hn : IsPolyTime nrm :=
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp polyDelimit
  have hB := hX.comp hF
  have hP := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hM := hW.comp hF
  have hs := (hW.comp hA).comp hF
  have hR := ((hW.comp hA).comp hA).comp hF
  have hS := (((hW.comp hA).comp hA).comp hA).comp hF
  have hV := (((hW.comp hA).comp hA).comp hA).comp exists_vecsMap.choose_spec.1
  have hcost := polyAppend (hK.comp hn) (polyAppend (hs.comp hn)
    (hP.comp (isPolyTime_firsts (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list polyCanonical_nat)))))
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hmask := polyAppend (Cslib.Complexity.isPolyTime_const [true]) (hM.comp hu)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
    ((polyPair hcost hmask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck)
    (polyTrue2 hnil hR hB))
    (BanksWinner.polyNodupRaw true (hR.comp (isPolyTime_firsts (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) polyCanonical_nat)))))
    (polyAllF (polyResOkRaw hF hA) (polyPack hB (polyPack hP (polyPack hM (hV.comp hF)))) hR))
    (polyAllF (polyProcOkRaw hF hA) (polyPack hB hR) hP))
    (polyTrue2 hnil hS hP))
    (BanksWinner.polyNodupRaw true (hS.comp (isPolyTime_firsts
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))))
    (polyAll2 (polyStepOkRaw hF (hA.comp hF) (hA.comp hA)) (polyPack hP hM) hS (hV.comp hA))

/-! ### The certificate is short -/

/-- The binary sizes of the entries of a decoded list of naturals, each lowered by one, sum to at
most the length of the bit string. -/
private theorem sum_size_le {y : List Bool} {l : List ℕ} (h : bitDecode y = some l) :
    (l.map fun n => n.size - 1).sum ≤ y.length :=
  sum_le_of_decode _ (fun b n hb => by
    have := size_decodeNat_le b
    rw [decodeNat_eq_of_decode hb] at this
    omega) h

private theorem size_getD_le {y : List Bool} {l : List ℕ} (h : bitDecode y = some l)
    (j : ℕ) : (l.getD j 0).size ≤ y.length + 1 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj]
    have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun n : ℕ => n.size - 1)
      (List.getElem_mem hj))
    have h₂ := sum_size_le h
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

/-- The numbers and lengths of a decoded instance are bounded by its encoding. -/
private theorem sizes_of_decode {x : List Bool} {i : DeadlockRecoveryInstance}
    (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.1.length ≤ x.length ∧ i.2.2.size ≤ x.length + 1 ∧
      (∀ j, (i.1.getD j 0).size ≤ x.length + 1) ∧
      ∀ p ∈ i.2.1, p.1.size ≤ x.length + 1 ∧ (∀ j, (p.2.1.getD j 0).size ≤ x.length + 1) ∧
        ∀ j, (p.2.2.getD j 0).size ≤ x.length + 1 := by
  obtain ⟨B, ps, K⟩ := i
  obtain ⟨Bp, r₁, rfl, hB, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Pp, Kp, rfl, hP, hK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have hlen : Bp.length + Pp.length + Kp.length ≤ (delimit Bp ++ (delimit Pp ++ Kp)).length := by
    simp only [List.length_append, length_delimit]
    omega
  have hsz : ∀ (b : List Bool) (n : ℕ), bitDecode b = some n → n.size ≤ b.length + 1 :=
    fun b n hb => by
      have := size_decodeNat_le b
      rwa [decodeNat_eq_of_decode hb] at this
  -- the binary sizes, each lowered by one, of the numbers of a process
  have hproc := sum_le_of_decode (fun p : ℕ × List ℕ × List ℕ => p.1.size - 1 +
      ((p.2.1.map fun n => n.size - 1).sum + (p.2.2.map fun n => n.size - 1).sum))
    (fun b p hb => by
      obtain ⟨cp, rest, rfl, hc, hrest⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
      obtain ⟨rp, ap, rfl, hr, ha⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hrest
      have h₁ : p.1.size - 1 ≤ cp.length := by
        have := hsz cp _ hc
        omega
      refine le_trans (Nat.add_le_add h₁ (Nat.add_le_add (sum_size_le hr) (sum_size_le ha))) ?_
      simp only [List.length_append, length_delimit]
      omega) hP
  refine ⟨(Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hP).trans (by omega),
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hB).trans (by omega),
    (hsz Kp K hK).trans (by omega), fun j => (size_getD_le hB j).trans (by omega),
    fun p hp => ?_⟩
  have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : ℕ × List ℕ × List ℕ =>
    p.1.size - 1 + ((p.2.1.map fun n => n.size - 1).sum +
      (p.2.2.map fun n => n.size - 1).sum)) hp)
  dsimp only at h₁
  have hmem : ∀ (l : List ℕ) (j : ℕ), (l.getD j 0).size ≤ (l.map fun n => n.size - 1).sum + 1 :=
    fun l j => by
      by_cases hj : j < l.length
      · rw [List.getD_eq_getElem _ _ hj]
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun n : ℕ => n.size - 1)
          (List.getElem_mem hj))
        omega
      · rw [List.getD_eq_default _ _ (by omega)]
        simp
  refine ⟨by omega, fun j => ?_, fun j => ?_⟩
  · have := hmem p.2.1 j
    omega
  · have := hmem p.2.2 j
    omega

/-- **The free amounts of `stepsOf` are at most `C`.** If `f` plus the allocations of the
processes of `l` outside `A` is at most `C`, every step of `stepsOf` names a process and holds
one pair for each resource, every free amount in the steps and the final free vector is at most
some `C j`, and the final free vector has one entry for each resource. -/
private theorem stepsOf_le {i : DeadlockRecoveryInstance} (A : Finset (Fin i.2.1.length))
    (C : Fin (numResources i) → ℕ) :
    ∀ (l : List (Fin i.2.1.length)) (f : Fin (numResources i) → ℕ),
      (∀ j, f j + ((l.filter fun q => decide (q ∉ A)).map fun q => alloc i q j).sum ≤ C j) →
      (∀ σ ∈ (stepsOf i A f l).1, σ.1 < i.2.1.length ∧ σ.2.length = numResources i ∧
        ∀ u ∈ σ.2, ∃ j, u.1 ≤ C j ∧ u.2 ≤ C j) ∧
        (stepsOf i A f l).2.length = numResources i ∧ ∀ v ∈ (stepsOf i A f l).2, ∃ j, v ≤ C j
  | [], f, h => ⟨by simp [stepsOf], by simp [stepsOf], fun v hv => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact ⟨j, by simpa using h j⟩⟩
  | q :: rest, f, h => by
    set f' := if q ∈ A then f else f + (state i).alloc q with hf'
    have h' : ∀ j, f' j + ((rest.filter fun q => decide (q ∉ A)).map
        fun q => alloc i q j).sum ≤ C j := by
      intro j
      have := h j
      by_cases hq : q ∈ A
      · simpa [hf', hq, List.filter_cons] using this
      · simp only [List.filter_cons, hq, not_false_eq_true, decide_true, ite_true,
          List.map_cons, List.sum_cons] at this
        simp only [hf', hq, ite_false, Pi.add_apply, state]
        omega
    obtain ⟨ih₁, ih₂⟩ := stepsOf_le A C rest f' h'
    refine ⟨fun σ hσ => ?_, ih₂⟩
    rcases List.mem_cons.mp hσ with rfl | hσ
    · refine ⟨q.isLt, by simp, fun u hu => ?_⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      have h₁ := h j
      have h₂ := h' j
      have h₃ : (if q ∈ A then f else f + (state i).alloc q) j = f' j := by rw [hf']
      exact ⟨j, by omega, by omega⟩
    · exact ih₁ σ hσ

/-- **The certificate is short.** For a well-formed instance decoded from `x`, the certificate of
an abort set `A` and a duplicate-free list `L` of the processes outside `A` is at most
`250 (|x| + 1)³` bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : DeadlockRecoveryInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {A : Finset (Fin i.2.1.length)}
    {L : List (Fin i.2.1.length)} (hnd : L.Nodup) (hmem : ∀ q, q ∈ L ↔ q ∉ A) :
    (bitEncode (certificateOf i A L)).length ≤ 250 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨hn, hm, hK, hB, hps⟩ := sizes_of_decode hx
  set Y := x.length + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have hlt : ∀ k, k < Y → k.size ≤ Y := fun k hk =>
    Nat.size_le.mpr (hk.trans (Nat.lt_two_pow_self))
  have hle : ∀ a b : ℕ, a ≤ b → b.size ≤ Y → a.size ≤ Y := fun a b hab hb =>
    (Nat.size_le_size hab).trans hb
  set F := A.toList
  have hfilt : (L ++ F).filter (fun q => decide (q ∉ A)) = L := by
    rw [List.filter_append, List.filter_eq_self.mpr fun q hq => by simpa using (hmem q).mp hq,
      List.filter_eq_nil_iff.mpr fun q hq => by simpa [F] using hq, List.append_nil]
  have hinit : ∀ j, free i A j + ((L ++ F).filter (fun q => decide (q ∉ A)) |>.map
      fun q => alloc i q j).sum ≤ bound i j := by
    intro j
    rw [hfilt, ← List.sum_toFinset _ hnd]
    have hL : L.toFinset = Aᶜ := by
      ext q
      simp [hmem]
    rw [hL]
    have h₁ : ∑ q ∈ Aᶜ, alloc i q j ≤ ∑ q, alloc i q j :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h₂ := hw.2.1 j j.isLt
    simp only [free]
    omega
  obtain ⟨hst, hwe⟩ := stepsOf_le A (fun j => bound i j) (L ++ F) (free i A) hinit
  -- every number of the certificate has at most `Y` bits
  have hnat : ∀ a : ℕ, a.size ≤ Y → (bitEncode a).length ≤ Y := fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact ha
  have halloc : ∀ (q : Fin i.2.1.length) (j : ℕ), (alloc i q j).size ≤ Y := fun q j =>
    (hps _ (List.getElem_mem q.isLt)).2.1 j
  have hreq : ∀ (q : Fin i.2.1.length) (j : ℕ), (request i q j).size ≤ Y := fun q j =>
    (hps _ (List.getElem_mem q.isLt)).2.2 j
  have hmask : (bitEncode (List.ofFn fun q : Fin i.2.1.length => decide (q ∈ A))).length ≤
      Y * 3 := by
    rw [length_bitEncode_bits, List.length_ofFn]
    omega
  have hs : (bitEncode (i.2.2 - ∑ q ∈ A, cost i q)).length ≤ Y :=
    hnat _ (hle _ i.2.2 (Nat.sub_le _ _) hK)
  have hrs : (bitEncode (List.ofFn fun j : Fin (numResources i) => (j.val,
      List.ofFn fun q : Fin i.2.1.length =>
        (alloc i q j, request i q j, bound i j - (alloc i q j + request i q j)),
      bound i j - ∑ q, alloc i q j))).length ≤
        Y * (2 * (2 * Y + 1 + (2 * (Y * (2 * (5 * Y + 2) + 1)) + 1 + Y)) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ _ fun ρ hρ => ?_).trans
      (Nat.mul_le_mul (by simp only [List.length_ofFn, numResources]; omega) le_rfl)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hρ
    have hcol : (bitEncode (List.ofFn fun q : Fin i.2.1.length =>
        (alloc i q j, request i q j, bound i j - (alloc i q j + request i q j)))).length ≤
        Y * (2 * (5 * Y + 2) + 1) := by
      refine (MinimumEquivalentDigraph.length_encode_list_le _ _ fun t ht => ?_).trans
        (Nat.mul_le_mul (by simp only [List.length_ofFn]; omega) le_rfl)
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ht
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      have := hnat _ (halloc q j)
      have := hnat _ (hreq q j)
      have := hnat (bound i j - (alloc i q j + request i q j))
        (hle _ (bound i j) (Nat.sub_le _ _) (hB j))
      omega
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := hnat j.val (hlt j.val (by have := j.isLt; unfold numResources at this; omega))
    have := hnat (bound i j - ∑ q, alloc i q j) (hle _ (bound i j) (Nat.sub_le _ _) (hB j))
    generalize Y * (2 * (5 * Y + 2) + 1) = Z at hcol ⊢
    omega
  have hsteps : (bitEncode (stepsOf i A (free i A) (L ++ F)).1).length ≤
      Y * (2 * (2 * Y + 1 + Y * (2 * (3 * Y + 1) + 1)) + 1) := by
    have hlen : (stepsOf i A (free i A) (L ++ F)).1.length ≤ Y := by
      rw [← List.length_map (f := (·.1)), map_stepsOf, List.length_map]
      have : (L ++ F).length ≤ i.2.1.length := by
        have hsub : (L ++ F).Nodup := List.nodup_append.mpr ⟨hnd, A.nodup_toList,
          fun a ha b hb hab => (hmem a).mp ha (hab ▸ Finset.mem_toList.mp hb)⟩
        simpa using hsub.length_le_card
      omega
    refine (MinimumEquivalentDigraph.length_encode_list_le _ _ fun σ hσ => ?_).trans
      (Nat.mul_le_mul hlen le_rfl)
    obtain ⟨hσ₁, hσlen, hσ₂⟩ := hst σ hσ
    have hU : (bitEncode σ.2).length ≤ Y * (2 * (3 * Y + 1) + 1) := by
      refine (MinimumEquivalentDigraph.length_encode_list_le _ _ fun u hu => ?_).trans
        (Nat.mul_le_mul (by rw [hσlen]; unfold numResources; omega) le_rfl)
      obtain ⟨j, hj₁, hj₂⟩ := hσ₂ u hu
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      have := hnat _ (hle _ _ hj₁ (hB j))
      have := hnat _ (hle _ _ hj₂ (hB j))
      omega
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := hnat _ (hlt σ.1 (by omega))
    generalize Y * (2 * (3 * Y + 1) + 1) = Z at hU ⊢
    omega
  obtain ⟨hwelen, hwe'⟩ := hwe
  have hwe'' : (bitEncode (stepsOf i A (free i A) (L ++ F)).2).length ≤ Y * (2 * Y + 1) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y fun v hv => ?_).trans
      (Nat.mul_le_mul (by rw [hwelen]; unfold numResources; omega) le_rfl)
    obtain ⟨j, hj⟩ := hwe' v hv
    exact hle _ _ hj (hB j)
  change (bitEncode (List.ofFn fun q : Fin i.2.1.length => decide (q ∈ A), i.2.2 - ∑ q ∈ A,
    cost i q, List.ofFn fun j : Fin (numResources i) => (j.val,
      List.ofFn fun q : Fin i.2.1.length =>
        (alloc i q j, request i q j, bound i j - (alloc i q j + request i q j)),
      bound i j - ∑ q, alloc i q j), (stepsOf i A (free i A) (L ++ F)).1,
      (stepsOf i A (free i A) (L ++ F)).2)).length ≤ _
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
  have h₁ : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY1 (by norm_num)
  have h₂ : Y ≤ Y ^ 3 := by simpa using Nat.pow_le_pow_right hY1 (show 1 ≤ 3 by norm_num)
  have h₃ : 1 ≤ Y ^ 3 := Nat.one_le_pow _ _ hY1
  nlinarith

/-- **DEADLOCK RECOVERY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem deadlockRecovery_mem_NP :
    deadlockRecoveryDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 250 * (Polynomial.X + 1) ^ 3, fun q =>
    (bitDecode (α := DeadlockRecoveryInstance) q.1).isSome &&
      (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2, ?_, fun x => ?_⟩
  · have hu : IsPolyTime unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hX := polyFirstFrame.comp hu
    have hW := polyAfterFrame.comp hu
    have hI : PolyDecodable DeadlockRecoveryInstance :=
      polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
            (polyDecodable_list polyDecodable_nat)))) polyDecodable_nat)
    have hC : PolyDecodable Certificate :=
      polyDecodable_prod (polyDecodable_list polyDecodable_bool)
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
            (polyDecodable_list (polyDecodable_prod polyDecodable_nat
              (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)))
          (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
            (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
            (polyDecodable_list polyDecodable_nat))))
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (combine Bool.and (combine Bool.and (hI _ hX) (hC _ hW)) (polyCheckRaw hX hW))
      fun q => ?_
    obtain ⟨x, w⟩ := q
    simp only [PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  · cases hx : bitDecode (α := DeadlockRecoveryInstance) x with
    | none => simp [deadlockRecoveryDec, hx]
    | some i =>
      simp only [deadlockRecoveryDec, hx, decide_eq_true_eq, Option.isSome_some, Bool.true_and]
      constructor
      · rintro ⟨hw, A, hA, L, hnd, hmem, hred⟩
        refine ⟨bitEncode (certificateOf i A L),
          by simpa using length_certificateOf_le hx hw hnd hmem, ?_⟩
        rw [bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode _)]
        simpa using check_complete hw hA hnd hmem hred
      · rintro ⟨w, -, hv⟩
        cases hw : bitDecode (α := Certificate) w with
        | none => simp [hw] at hv
        | some c =>
          rw [hw, checkRaw_eq hx hw] at hv
          exact check_sound (by simpa using hv)

end MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery

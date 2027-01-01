/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeadlockRecoveryDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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
`w'_j = w_j`. Missing mask bits count as `false`; extra bits are ignored.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  recovery, and a well-formed instance with a recovery passes the certificate of that recovery,
  which has at most `250 (|x| + 1)³` bits for the canonical encoding `x` of the instance
  (`length_certificateOf_le`).
* `deadlockRecovery_mem_NP`: `PolyRaw` gives polynomial time for the check on decoded values.
  `mem_NP_of_polyRaw` handles decoding and canonicalization of both the instance and certificate,
  including the size bound for inputs that are not canonical.

The original bit-string verifier and membership proof followed `verify`, `polyVerify` and
`conjunctiveBooleanQuery_mem_NP` of `ConjunctiveBooleanQueryMemNP.lean`. They used
`BanksWinner.nodupRaw` for distinctness and summed through the SUBSET-SUM verifier `ssCheck`
with every number chosen as in `guard` of `KAnonymityMemNP.lean`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery

open MetaMathlibExt BitstringEncoding
open Cslib.Algorithms.Concurrency.DeadlockDetection
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-- Sum the entries whose corresponding abort bit is true, ignoring unmatched entries or bits. -/
private def abortedSum (xs : List ℕ) (mask : List Bool) : ℕ :=
  ((xs.zip mask).map fun t => if t.2 then t.1 else 0).sum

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
    decide (ρ.2.2 + abortedSum (ρ.2.1.map (·.1)) mask = W0.getD ρ.1 0)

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
        decide (x.2.1 + (if !mask.getD σ.1 false then x.1 else 0) = x.2.2)) &&
    (decide (σ.2.length = w.length) && (σ.2.zip w).all fun x => decide (x.1.2 = x.2))

/-- The check of a certificate against a decoded instance. -/
private def check (i : DeadlockRecoveryInstance) (c : Certificate) : Bool :=
  decide (c.2.1 + abortedSum (i.2.1.map (·.1)) c.1 = i.2.2) &&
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
    (h : List.Forall₂ (fun x u => decide (u.1 + (if b then x else 0) = u.2) = true) xs us)
    (h' : List.Forall₂ (fun u w => decide (u.2 = w) = true) us ws) (j : ℕ) :
    (us.map (·.1)).getD j 0 + (if b then xs.getD j 0 else 0) = ws.getD j 0 := by
  induction h generalizing ws j with
  | nil => cases h'; cases b <;> simp
  | cons hab _ ih =>
    cases h' with
    | cons huw h'' =>
      cases j with
      | zero => exact (of_decide_eq_true hab).trans (of_decide_eq_true huw)
      | succ j => simpa using ih h'' j

private theorem abortedSum_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ) (w : List Bool),
    abortedSum (List.ofFn f) w = ∑ q : Fin n, if w.getD q false then f q else 0
  | 0, f, w => by simp [abortedSum]
  | n + 1, f, [] => by simp [abortedSum]
  | n + 1, f, b :: w => by
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    simp [abortedSum]
    simpa [abortedSum] using abortedSum_ofFn (fun i : Fin n => f i.succ) w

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
      (P := fun x u => decide (u.1 + (if !mask.getD σ.1 false then x else 0) = u.2)) hu₁ hu₂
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
  · rwa [hcol, abortedSum_ofFn] at hfree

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
      rw [hofn, abortedSum_ofFn] at hcost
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
      · simp [hf', hq]
      · simp only [hf', hq, ite_false, decide_false, Bool.not_false, ite_true,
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
    simp only [abortedSum_ofFn, hmq, decide_eq_true_eq, Fintype.sum_ite_mem]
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
      simp only [abortedSum_ofFn, hmq, decide_eq_true_eq, Fintype.sum_ite_mem]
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

/-! ### The certificate is short -/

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

/-- **The certificate is short.** For a well-formed instance with canonical encoding `x`,
an abort set `A` and a duplicate-free list `L` containing exactly the processes outside `A`,
the certificate has at most `250 (|x| + 1)³` bits. -/
private theorem length_certificateOf_le {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    {A : Finset (Fin i.2.1.length)} {L : List (Fin i.2.1.length)} (hnd : L.Nodup)
    (hmem : ∀ q, q ∈ L ↔ q ∉ A) :
    (bitEncode (certificateOf i A L)).length ≤ 250 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  set Y := (bitEncode i).length + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have hm := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have hn := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hB (j : Fin (numResources i)) {a : ℕ} (ha : a ≤ bound i j) :
      (bitEncode a).length ≤ Y := by
    refine (PolyRaw.length_encode_nat_mono ha).trans ?_
    rw [bound, List.getD_eq_getElem _ _ j.isLt]
    exact (PolyRaw.length_encode_mem_le (List.getElem_mem j.isLt)).trans
      ((PolyRaw.length_encode_fst_le i).trans (Nat.le_succ _))
  have hlt (k : ℕ) (hk : k < Y) : (bitEncode k).length ≤ Y := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (hk.trans Nat.lt_two_pow_self)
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
  have hmask : (bitEncode (List.ofFn fun q : Fin i.2.1.length => decide (q ∈ A))).length ≤
      Y * 3 := by
    rw [length_bitEncode_bits, List.length_ofFn]
    omega
  have hs : (bitEncode (i.2.2 - ∑ q ∈ A, cost i q)).length ≤ Y :=
    (PolyRaw.length_encode_nat_mono (Nat.sub_le _ _)).trans
      ((PolyRaw.length_encode_snd_le i.2).trans ((PolyRaw.length_encode_snd_le i).trans
        (Nat.le_succ _)))
  have hrs : (bitEncode (List.ofFn fun j : Fin (numResources i) => (j.val,
      List.ofFn fun q : Fin i.2.1.length =>
        (alloc i q j, request i q j, bound i j - (alloc i q j + request i q j)),
      bound i j - ∑ q, alloc i q j))).length ≤
        Y * (2 * (2 * Y + 1 + (2 * (Y * (2 * (5 * Y + 2) + 1)) + 1 + Y)) + 1) := by
    refine (PolyRaw.length_encode_list_le _ _ fun ρ hρ => ?_).trans
      (Nat.mul_le_mul (by simp only [List.length_ofFn, numResources]; omega) le_rfl)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hρ
    have hcol : (bitEncode (List.ofFn fun q : Fin i.2.1.length =>
        (alloc i q j, request i q j, bound i j - (alloc i q j + request i q j)))).length ≤
        Y * (2 * (5 * Y + 2) + 1) := by
      refine (PolyRaw.length_encode_list_le _ _ fun t ht => ?_).trans
        (Nat.mul_le_mul (by simp only [List.length_ofFn]; omega) le_rfl)
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ht
      simp only [PolyRaw.length_encode_prod]
      have hfit := hw.2.2.1 q j j.isLt
      have := hB j ((Nat.le_add_right _ _).trans hfit)
      have := hB j ((Nat.le_add_left _ _).trans hfit)
      have := hB j (Nat.sub_le _ (alloc i q j + request i q j))
      omega
    simp only [PolyRaw.length_encode_prod]
    have := hlt j.val (by have := j.isLt; unfold numResources at this; omega)
    have := hB j (Nat.sub_le _ (∑ q, alloc i q j))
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
    refine (PolyRaw.length_encode_list_le _ _ fun σ hσ => ?_).trans
      (Nat.mul_le_mul hlen le_rfl)
    obtain ⟨hσ₁, hσlen, hσ₂⟩ := hst σ hσ
    have hU : (bitEncode σ.2).length ≤ Y * (2 * (3 * Y + 1) + 1) := by
      refine (PolyRaw.length_encode_list_le _ _ fun u hu => ?_).trans
        (Nat.mul_le_mul (by rw [hσlen]; unfold numResources; omega) le_rfl)
      obtain ⟨j, hj₁, hj₂⟩ := hσ₂ u hu
      simp only [PolyRaw.length_encode_prod]
      have := hB j hj₁
      have := hB j hj₂
      omega
    simp only [PolyRaw.length_encode_prod]
    have := hlt σ.1 (by omega)
    generalize Y * (2 * (3 * Y + 1) + 1) = Z at hU ⊢
    omega
  obtain ⟨hwelen, hwe'⟩ := hwe
  have hwe'' : (bitEncode (stepsOf i A (free i A) (L ++ F)).2).length ≤ Y * (2 * Y + 1) := by
    refine (PolyRaw.length_encode_list_le _ Y fun v hv => ?_).trans
      (Nat.mul_le_mul (by rw [hwelen]; unfold numResources; omega) le_rfl)
    obtain ⟨j, hj⟩ := hwe' v hv
    exact hB j hj
  simp only [certificateOf, PolyRaw.length_encode_prod]
  have h₁ : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY1 (by norm_num)
  have h₂ : Y ≤ Y ^ 3 := by simpa using Nat.pow_le_pow_right hY1 (show 1 ≤ 3 by norm_num)
  have h₃ : 1 ≤ Y ^ 3 := Nat.one_le_pow _ _ hY1
  nlinarith

/-! ### Polynomial-time verification -/

attribute [local fun_prop] PolyRaw.listSum PolyRaw.zip PolyRaw.tail in
private theorem polyCheck :
    PolyRaw (fun z : DeadlockRecoveryInstance × Certificate => check z.1 z.2) := by
  unfold check
  delta resOk procOk
  simp only [colOk, stepOk, vecs, abortedSum, ← List.dedup_eq_self]
  fun_prop

/-- **DEADLOCK RECOVERY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem deadlockRecovery_mem_NP :
    deadlockRecoveryDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DeadlockRecoveryFeasible i)
    ?canI ?decI ?canC ?decC (fun x => ?_) polyCheck (fun _ _ => check_sound)
    (Polynomial.C 250 * (Polynomial.X + 1) ^ 3) ?_
  case canI | canC =>
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list
                  | exact polyCanonical_nat | exact polyCanonical_bool
  case decI | decC =>
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list
                  | exact polyDecodable_nat | exact polyDecodable_bool
  · cases hx : bitDecode (α := DeadlockRecoveryInstance) x <;> simp [deadlockRecoveryDec, hx]
  · rintro i ⟨hw, A, hA, L, hnd, hmem, hred⟩
    exact ⟨certificateOf i A L, check_complete hw hA hnd hmem hred,
      by simpa using length_certificateOf_le hw hnd hmem⟩

end MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery

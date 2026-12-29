/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# FEASIBLE REGISTER ASSIGNMENT belongs to NP

An instance `(n, A, K, f)` gives a digraph on the vertices `0, …, n - 1` by its arc list `A`, the
bound `K`, and the register `f u < K` of each vertex `u`. A certificate gives the arcs again as
two-entry lists, and the `n + 1` records of a computation, with their vertices also as a separate
list: the record at step `k` holds the vertex computed at step `k + 1` (the number `n` for the last
record), the vertices held in registers after step `k`, and their registers. The check `check i T`
asks that

* the endpoints of the arcs are below `n`, `0 < K`, `f` has `n` entries, each below `K`, and the
  two-entry lists are the arcs with no repetition, so that `A` has no repeated arc;
* the record vertices are at most `n`, more than `n` of them and with no repetition, so that they
  are `0, …, n` in some order, and the first record holds nothing;
* every record holds at most `K` vertices, each below `n`, with no register twice;
* pairing each record with the next one, the last with the first, a record whose vertex is not `n`
  makes a step: its vertex is held afterwards, every other vertex held afterwards was held before,
  and every operand of its vertex was held before. Since the first record holds nothing, the
  record with the vertex `n` is the last one;
* the last record holds every vertex that is no arc's operand.

The ordering of the computation is the list of record vertices without the last, and its register
sets are the held vertices. The digraph has no cycle because each operand of a vertex is computed
before it (`acyclic_of_computation`), so the check does not test acyclicity. Repeated entries are
found with the frame-multiplicity check of `Cslib.Complexity.PolynomialEncoding.FrameCount`, after
the numbers are put in canonical form by a finite-state scan mapped over the frames with
`Cslib.Complexity.PolynomialEncoding.FrameMap`. The two-entry lists, the pairing of each record with
the next one and the covering of `0, …, n` by the record vertices use
`Cslib.Complexity.PolynomialEncoding.FrameRows`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  computation that uses the register assignment, and in a well-formed instance such a computation
  gives a passing certificate, with at most `100 (|x| + 1)³` bits on an encoding `x`
  (`length_cert_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `feasibleRegisterAssignment_mem_NP`: the problem belongs to NP.

One section, after the completeness proof, holds the helpers copied or adapted from private
declarations of other modules (`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`,
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and two whose statements appear privately
elsewhere), each with a comment naming its source.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency (Graph)

/-! ### The check on decoded instances -/

/-- A record of the computation: the vertex computed at the next step (the number `n` for the last
record), the vertices held in registers, and their registers. -/
private abbrev Rec := ℕ × List ℕ × List ℕ

/-- The certificate: the arcs as two-entry lists, the vertices of the records in order, and the
records. -/
private abbrev Certificate := List (List ℕ) × List ℕ × List Rec

/-- A record `r` holds at most `K` vertices, each below `n`, and lists their registers under the
assignment `f`, with no register twice. -/
private def recB (n K : ℕ) (f : List ℕ) (r : Rec) : Bool :=
  !decide (K < r.2.1.length) && r.2.1.all (fun u => decide (u < n)) &&
    (decide (r.2.1.length = r.2.2.length) &&
      (r.2.1.zip r.2.2).all fun p => decide (f.getD p.1 0 = p.2)) &&
    decide r.2.2.Nodup

/-- A step from the record `a` to the next record `b`: the vertex `a.1` computed at the step is
held afterwards, every other vertex held afterwards was held before, and every operand of `a.1`
(every `u` with an arc `(a.1, u)`) was held before. -/
private def stepB (A : List (ℕ × ℕ)) (a b : Rec) : Bool :=
  b.2.1.contains a.1 && b.2.1.all (fun u => decide (u = a.1) || a.2.1.contains u) &&
    A.all fun e => !decide (e.1 = a.1) || a.2.1.contains e.2

/-- The last record `r` has the vertex `n`, and every vertex of `W` other than `n` is the operand of
an arc or held in `r`. -/
private def lastB (n : ℕ) (W : List ℕ) (A : List (ℕ × ℕ)) (r : Rec) : Bool :=
  decide (r.1 = n) &&
    W.all fun u => decide (u = n) || A.any (fun e => decide (e.2 = u)) || r.2.1.contains u

/-- The check of a certificate against a decoded instance. -/
private def check (i : FeasibleRegisterAssignmentInstance) (T : Certificate) : Bool :=
  i.2.1.all (fun a => decide (a.1 < i.1) && decide (a.2 < i.1)) && decide (0 < i.2.2.1) &&
    decide (i.2.2.2.length = i.1) && i.2.2.2.all (fun r => decide (r < i.2.2.1)) &&
    (decide (i.2.1.length = T.1.length) &&
      (i.2.1.zip T.1).all fun p => decide (p.2 = [p.1.1, p.1.2])) &&
    decide T.1.Nodup &&
    T.2.1.all (fun u => !decide (i.1 < u)) && decide (i.1 < T.2.1.length) &&
    decide T.2.1.Nodup &&
    (decide (T.2.1.length = T.2.2.length) &&
      (T.2.1.zip T.2.2).all fun p => decide (p.1 = p.2.1)) &&
    decide ((T.2.2.headD (0, [], [])).2.1.length = 0) &&
    T.2.2.all (recB i.1 i.2.2.1 i.2.2.2) &&
    (decide (T.2.2 ≠ []) &&
      (T.2.2.zip (T.2.2.rotate 1)).all fun p => decide (p.1.1 = i.1) || stepB i.2.1 p.1 p.2) &&
    T.2.2.any (lastB i.1 T.2.1 i.2.1)

/-! ### Soundness -/

private theorem map_eq_of_zip {X Y : Type} (f : X → Y) {us : List X} {t : List Y}
    (hl : us.length = t.length) (h : ∀ p ∈ us.zip t, f p.1 = p.2) : us.map f = t := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  exact ⟨hl, fun hab => h _ hab⟩

-- The check on the pair of the record at `j` with the record at `k`, the next one, cyclically.
private theorem pair_at {n : ℕ} {A : List (ℕ × ℕ)} {Z : List Rec}
    (hall : ∀ p ∈ Z.zip (Z.rotate 1), (decide (p.1.1 = n) || stepB A p.1 p.2) = true)
    {j k : ℕ} (hj : j < Z.length) (hk : k < Z.length) (hjk : k = (j + 1) % Z.length) :
    (decide (Z[j].1 = n) || stepB A Z[j] Z[k]) = true := by
  have hj' : j < (Z.zip (Z.rotate 1)).length := by simp [hj]
  have h := hall _ (List.getElem_mem hj')
  simp only [List.getElem_zip, List.getElem_rotate] at h
  subst hjk
  exact h

-- The vertices held at step `j` were computed earlier.
private theorem held_before {n : ℕ} (v : Fin n → Fin n) (S : Fin (n + 1) → Finset (Fin n))
    (h0 : S 0 = ∅) (hstep : ∀ k : Fin n, S k.succ \ {v k} ⊆ S k.castSucc) :
    ∀ (j : ℕ) (hj : j < n + 1) (u : Fin n), u ∈ S ⟨j, hj⟩ → ∃ i : Fin n, (i : ℕ) < j ∧ v i = u
  | 0, _, u, hu => by simp [show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, h0] at hu
  | j + 1, hj, u, hu => by
    by_cases hv : u = v ⟨j, by omega⟩
    · exact ⟨⟨j, by omega⟩, by simp, hv.symm⟩
    · have h := hstep ⟨j, by omega⟩ (Finset.mem_sdiff.2 ⟨hu, by simpa using hv⟩)
      obtain ⟨i, hi, hvi⟩ := held_before v S h0 hstep j (by omega) u h
      exact ⟨i, by omega, hvi⟩

-- A computation strictly orders the vertices along the arcs, so the digraph has no cycle.
private theorem acyclic_of_computation {i : FeasibleRegisterAssignmentInstance}
    (v : Equiv.Perm (Fin i.1)) (S : Fin (i.1 + 1) → Finset (Fin i.1)) (h0 : S 0 = ∅)
    (hstep : ∀ k : Fin i.1, S k.succ \ {v k} ⊆ S k.castSucc ∧
      ∀ u, (Graph (toRegisterSufficiency i)).Adj (v k) u → u ∈ S k.castSucc) :
    ∀ x, ¬ Relation.TransGen (Graph (toRegisterSufficiency i)).Adj x x := by
  have hlt : ∀ x y : Fin i.1, (Graph (toRegisterSufficiency i)).Adj x y →
      (v.symm y : ℕ) < (v.symm x : ℕ) := by
    intro x y hxy
    have hy := (hstep (v.symm x)).2 y (by rw [Equiv.apply_symm_apply]; exact hxy)
    obtain ⟨j, hj, hvj⟩ := held_before v S h0 (fun k => (hstep k).1) _ _ y hy
    rw [← hvj, Equiv.symm_apply_apply]
    exact hj
  have htrans : ∀ x y : Fin i.1, Relation.TransGen (Graph (toRegisterSufficiency i)).Adj x y →
      (v.symm y : ℕ) < (v.symm x : ℕ) := by
    intro x y h
    induction h with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact (hlt _ _ h).trans ih
  intro x hx
  exact lt_irrefl _ (htrans x x hx)

/-- **Soundness.** A passing certificate gives a well-formed instance with a computation that uses
the given register assignment. -/
private theorem check_sound {i : FeasibleRegisterAssignmentInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ FeasibleRegisterAssignmentFeasible i := by
  obtain ⟨n, A, K, f⟩ := i
  obtain ⟨G, W, Z⟩ := T
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hK⟩, hfl⟩, hfK⟩, ⟨hGl, hGz⟩⟩, hGnd⟩, hWn⟩, hWl⟩, hWnd⟩,
    ⟨hWZl, hWZ⟩⟩, hS0⟩, hrec⟩, ⟨-, hpairs⟩⟩, hlast⟩ := h
  have hG : A.map (fun a => [a.1, a.2]) = G := map_eq_of_zip _ hGl fun p hp => (hGz p hp).symm
  have hZW : Z.map (·.1) = W := by
    refine map_eq_of_zip (fun r : Rec => r.1) hWZl.symm fun p hp => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    have hj' : j < (W.zip Z).length := by simp only [List.length_zip] at hj ⊢; omega
    have h := hWZ _ (List.getElem_mem hj')
    simp only [List.getElem_zip] at h ⊢
    exact h.symm
  -- The vertices `W` are `0, …, n` in some order.
  have hWlt : ∀ u ∈ W, u < n + 1 := fun u hu => Nat.lt_succ_of_le (hWn u hu)
  have hWlen : W.length = n + 1 := by
    have := (hWnd.subperm fun u hu => List.mem_range.2 (hWlt u hu)).length_le
    simp only [List.length_range] at this
    omega
  have hcov : ∀ k < n + 1, k ∈ W := fun k hk =>
    Cslib.Complexity.PolynomialEncoding.FrameRows.mem_of_nodup_of_lt_of_length_le hWnd hWlt
      (by omega) hk
  have hZl : Z.length = n + 1 := by rw [← hWZl, hWlen]
  have hZ0 : 0 < Z.length := by omega
  have hZv : ∀ k (hk : k < Z.length), Z[k].1 = W[k]'(by omega) := by
    intro k hk
    simp only [← hZW, List.getElem_map]
  -- The first record holds nothing.
  have hS0' : Z[0].2.1 = [] := by
    cases Z with
    | nil => simp at hZ0
    | cons a l => simpa using hS0
  -- The last record has the vertex `n`.
  have hWlast : W[n]'(by omega) = n := by
    obtain ⟨j, hj, hjn⟩ := List.getElem_of_mem (hcov n (by omega))
    by_contra hne
    have hjn' : j ≠ n := fun h => hne (by subst h; exact hjn)
    have hp := pair_at hpairs (j := n) (k := 0) (by omega) hZ0 (by rw [hZl, Nat.mod_self])
    rw [hZv n (by omega)] at hp
    have hWn' : W[n]'(by omega) ≠ n := hne
    simp only [hWn', decide_false, Bool.false_or, stepB, hS0', List.contains_nil,
      Bool.false_and, Bool.false_eq_true] at hp
  have hWk : ∀ k (hk : k < n), W[k]'(by omega) < n := by
    intro k hk
    refine lt_of_le_of_ne (hWn _ (List.getElem_mem _)) fun he => ?_
    have := (List.Nodup.getElem_inj_iff hWnd).1 (he.trans hWlast.symm)
    omega
  -- The ordering.
  set vf : Fin n → Fin n := fun k => ⟨W[(k : ℕ)]'(by omega), hWk k k.isLt⟩ with hvf
  have hinj : Function.Injective vf := by
    intro a b hab
    simp only [hvf, Fin.mk.injEq] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hWnd).1 hab)
  set v : Equiv.Perm (Fin n) := Equiv.ofBijective vf (Finite.injective_iff_bijective.1 hinj)
    with hv
  have hvk : ∀ k : Fin n, (v k : ℕ) = W[(k : ℕ)]'(by omega) := fun k => rfl
  -- The register sets.
  have hSn : ∀ (k : ℕ) (hk : k < Z.length), ∀ u ∈ Z[k].2.1, u < n := by
    intro k hk u hu
    have := hrec _ (List.getElem_mem hk)
    simp only [recB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, decide_eq_true_eq] at this
    exact this.1.1.2 u hu
  set S : Fin (n + 1) → Finset (Fin n) := fun k =>
    ((Z[k]'(by omega)).2.1.pmap (fun u h => (⟨u, h⟩ : Fin n)) (hSn k (by omega))).toFinset
    with hS
  have hmemS : ∀ (k : Fin (n + 1)) (u : Fin n), u ∈ S k ↔ (u : ℕ) ∈ (Z[k]'(by omega)).2.1 := by
    intro k u
    simp only [hS, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hu
      exact ⟨u, hu, rfl⟩
  have hrecs : ∀ (k : ℕ) (hk : k < Z.length), recB n K f Z[k] = true :=
    fun k hk => hrec _ (List.getElem_mem hk)
  -- The steps.
  have hstep : ∀ k : Fin n, v k ∈ S k.succ ∧ S k.succ \ {v k} ⊆ S k.castSucc ∧
      ∀ u, (Graph (toRegisterSufficiency (n, A, K, f))).Adj (v k) u → u ∈ S k.castSucc := by
    intro k
    have hp := pair_at hpairs (j := k) (k := k + 1) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)).symm
    rw [hZv k (by omega)] at hp
    have hne : W[(k : ℕ)]'(by omega) ≠ n := (hWk k k.isLt).ne
    rw [decide_eq_false hne, Bool.false_or] at hp
    have hp' := hp
    simp only [stepB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem, Bool.not_eq_true', decide_eq_false_iff_not, hZv k (by omega)] at hp'
    obtain ⟨⟨hin, hsub⟩, hops⟩ := hp'
    refine ⟨?_, fun u hu => ?_, fun u hu => ?_⟩
    · rw [hmemS, hvk]
      simpa using hin
    · obtain ⟨hu₁, hu₂⟩ := Finset.mem_sdiff.1 hu
      have hu₂' : u ≠ v k := by simpa using hu₂
      rw [hmemS] at hu₁ ⊢
      rcases hsub _ (by simpa using hu₁) with he | he
      · exact absurd (Fin.ext (by rw [hvk]; exact he)) hu₂'
      · simpa using he
    · refine (hmemS _ u).2 ?_
      have he : ((v k : ℕ), (u : ℕ)) ∈ A := hu
      rcases hops _ he with h₁ | h₁
      · exact absurd (hvk k) h₁
      · simpa using h₁
  have h0 : S 0 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
    have hu' : (u : ℕ) ∈ (Z[0]'hZ0).2.1 := (hmemS 0 u).1 hu
    rw [hS0'] at hu'
    exact List.not_mem_nil hu'
  refine ⟨⟨⟨List.Nodup.of_map _ (hG ▸ hGnd), hA, acyclic_of_computation (i := (n, A, K, f)) v S h0
    fun k => (hstep k).2, hK⟩, hfl, hfK⟩, v, S, fun k => ?_, h0, fun u hu => ?_, hstep,
    fun k _ u hu w hw hfw => ?_⟩
  · -- At most `K` registers.
    have hr := hrecs k (by omega)
    simp only [recB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hr
    calc (S k).card ≤ ((Z[k]'(by omega)).2.1.pmap _ (hSn k (by omega))).length :=
          List.toFinset_card_le _
      _ ≤ K := by rw [List.length_pmap]; exact hr.1.1.1
  · -- The last record holds every vertex that is no operand.
    obtain ⟨r, hr, hrl⟩ := hlast
    simp only [lastB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      List.any_eq_true, List.contains_iff_mem] at hrl
    obtain ⟨hrn, hrW⟩ := hrl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hjn : n = j := by
      rw [hZv j hj] at hrn
      exact ((List.Nodup.getElem_inj_iff hWnd).1 (hrn.trans hWlast.symm)).symm
    subst hjn
    have hun : (u : ℕ) < n := u.isLt
    rcases hrW _ (hcov u (by omega)) with (h₁ | ⟨e, he, he₂⟩) | h₁
    · exact absurd h₁ (by omega)
    · exact absurd (show (Graph (toRegisterSufficiency (n, A, K, f))).Adj
        ⟨e.1, (hA e he).1⟩ u by
          change ((e.1 : ℕ), (u : ℕ)) ∈ A
          rw [← he₂]
          exact he) (hu _)
    · exact (hmemS _ u).2 h₁
  · -- Distinct registers.
    have hr := hrecs k (by omega)
    simp only [recB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
    obtain ⟨⟨⟨-, -⟩, hlen, hzip⟩, hnd⟩ := hr
    have hmap := map_eq_of_zip (fun u => f.getD u 0) hlen hzip
    rw [← hmap] at hnd
    rw [hmemS] at hu hw
    exact Fin.ext (List.inj_on_of_nodup_map hnd hu hw hfw)

/-! ### Completeness -/

/-- The vertex of the record at step `k`: the vertex computed at the next step, or `n` for the
last record. -/
private def vertexAt {n : ℕ} (v : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  if h : k < n then (v ⟨k, h⟩ : ℕ) else n

open Classical in
/-- The vertices held after step `k`, as a list of numbers. -/
private noncomputable def heldAt {n : ℕ} (S : Fin (n + 1) → Finset (Fin n)) (k : ℕ) : List ℕ :=
  if h : k < n + 1 then (S ⟨k, h⟩).toList.map Fin.val else []

/-- The records of a computation. -/
private noncomputable def recordsOf {n : ℕ} (f : List ℕ) (v : Equiv.Perm (Fin n))
    (S : Fin (n + 1) → Finset (Fin n)) : List Rec :=
  (List.range (n + 1)).map fun k => (vertexAt v k, heldAt S k, (heldAt S k).map (f.getD · 0))

/-- The certificate of a computation. -/
private noncomputable def certificateOf (i : FeasibleRegisterAssignmentInstance)
    (v : Equiv.Perm (Fin i.1)) (S : Fin (i.1 + 1) → Finset (Fin i.1)) : Certificate :=
  (i.2.1.map fun a => [a.1, a.2], (recordsOf i.2.2.2 v S).map (·.1), recordsOf i.2.2.2 v S)

private theorem mem_heldAt {n : ℕ} {S : Fin (n + 1) → Finset (Fin n)} {k : ℕ} (hk : k < n + 1)
    {u : ℕ} : u ∈ heldAt S k ↔ ∃ w ∈ S ⟨k, hk⟩, (w : ℕ) = u := by
  simp [heldAt, hk]

/-- **Completeness.** A computation that uses the register assignment of a well-formed instance
gives a passing certificate. -/
private theorem check_complete {i : FeasibleRegisterAssignmentInstance} (hw : WellFormed i)
    (v : Equiv.Perm (Fin i.1)) (S : Fin (i.1 + 1) → Finset (Fin i.1))
    (hcard : ∀ k, (S k).card ≤ i.2.2.1) (h0 : S 0 = ∅)
    (hlast : ∀ u, (∀ w, ¬ (Graph (toRegisterSufficiency i)).Adj w u) → u ∈ S (Fin.last i.1))
    (hstep : ∀ k : Fin i.1, v k ∈ S k.succ ∧ S k.succ \ {v k} ⊆ S k.castSucc ∧
      ∀ u, (Graph (toRegisterSufficiency i)).Adj (v k) u → u ∈ S k.castSucc)
    (hreg : ∀ k : Fin (i.1 + 1), 0 < (k : ℕ) → ∀ u ∈ S k, ∀ w ∈ S k,
      i.2.2.2.getD u 0 = i.2.2.2.getD w 0 → u = w) :
    check i (certificateOf i v S) = true := by
  classical
  obtain ⟨n, A, K, f⟩ := i
  obtain ⟨⟨hAnd, hA, -, hK⟩, hfl, hfK⟩ := hw
  dsimp only at hcard h0 hlast hstep hreg hAnd hA hK hfl hfK
  set Z := recordsOf f v S with hZ
  have hZl : Z.length = n + 1 := by simp [hZ, recordsOf]
  have hZk : ∀ k (hk : k < Z.length),
      Z[k] = (vertexAt v k, heldAt S k, (heldAt S k).map (f.getD · 0)) := by
    intro k hk
    simp [hZ, recordsOf]
  have hW : Z.map (·.1) = (List.range (n + 1)).map (vertexAt v) := by
    simp [hZ, recordsOf, Function.comp_def]
  have hvlt : ∀ k, vertexAt v k ≤ n := by
    intro k
    unfold vertexAt
    split_ifs with h
    · exact (v ⟨k, h⟩).isLt.le
    · exact le_rfl
  have hWnd : ((List.range (n + 1)).map (vertexAt v)).Nodup := by
    refine List.nodup_range.map_on fun a ha b hb hab => ?_
    rw [List.mem_range] at ha hb
    unfold vertexAt at hab
    split_ifs at hab with h₁ h₂ h₂
    · have := v.injective (Fin.ext hab)
      simpa using this
    · exact absurd hab (v ⟨a, h₁⟩).isLt.ne
    · exact absurd hab.symm (v ⟨b, h₂⟩).isLt.ne
    · omega
  have hheld : ∀ k (hk : k < n + 1), ∀ u ∈ heldAt S k, u < n := by
    intro k hk u hu
    obtain ⟨w, -, rfl⟩ := (mem_heldAt hk).1 hu
    exact w.isLt
  have hheld0 : heldAt S 0 = [] := by simp [heldAt, show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, h0]
  simp only [check, certificateOf, ← hZ, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, not_lt,
    List.length_map]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hK⟩, hfl⟩, hfK⟩, ⟨trivial, fun p hp => ?_⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ⟨trivial, fun p hp => ?_⟩⟩, ?_⟩, fun r hr => ?_⟩,
    ⟨List.ne_nil_of_length_pos (by omega), fun p hp => ?_⟩⟩,
    ⟨Z[n]'(by omega), List.getElem_mem _, ?_⟩⟩
  · -- The arcs as two-entry lists.
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    simp [List.getElem_zip]
  · -- No arc twice, so no two-entry list twice.
    refine hAnd.map fun a b hab => ?_
    simp only [List.cons.injEq, and_true] at hab
    exact Prod.ext hab.1 hab.2
  · rw [hW]
    intro u hu
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
    exact hvlt k
  · omega
  · rw [hW]
    exact hWnd
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    simp [List.getElem_zip]
  · -- The first record holds nothing.
    cases hc : Z with
    | nil => simp [hc] at hZl
    | cons a l =>
      have h := hZk 0 (by omega)
      simp only [hc, List.getElem_cons_zero] at h
      simp [h, hheld0]
  · -- Every record.
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    rw [hZk k hk]
    have hk' : k < n + 1 := by omega
    simp only [recB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      List.all_eq_true, decide_eq_true_eq, List.length_map]
    refine ⟨⟨⟨?_, hheld k hk'⟩, trivial, fun p hp => ?_⟩, ?_⟩
    · simp only [heldAt, hk', ↓reduceDIte, List.length_map, Finset.length_toList]
      exact hcard _
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
      simp [List.getElem_zip]
    · rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [hheld0]
      · refine List.Nodup.map_on (fun a ha b hb hab => ?_) ?_
        · obtain ⟨wa, hwa, rfl⟩ := (mem_heldAt hk').1 ha
          obtain ⟨wb, hwb, rfl⟩ := (mem_heldAt hk').1 hb
          exact congrArg Fin.val (hreg ⟨k, hk'⟩ hpos wa hwa wb hwb hab)
        · simp only [heldAt, hk', ↓reduceDIte]
          exact (Finset.nodup_toList _).map Fin.val_injective
  · -- Every step.
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    have hjZ : j < Z.length := by simp only [List.length_zip] at hj; omega
    simp only [List.getElem_zip, List.getElem_rotate, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hjn : j < n
    · right
      rw [hZk j hjZ, hZk _ (Nat.mod_lt _ (by omega)),
        Nat.mod_eq_of_lt (show j + 1 < Z.length by omega)]
      have hv : vertexAt v j = (v ⟨j, hjn⟩ : ℕ) := by simp [vertexAt, hjn]
      obtain ⟨hin, hsub, hops⟩ := hstep ⟨j, hjn⟩
      simp only [stepB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.contains_iff_mem, Bool.not_eq_true', decide_eq_false_iff_not, hv]
      refine ⟨⟨(mem_heldAt (by omega)).2 ⟨_, hin, rfl⟩, fun u hu => ?_⟩, fun e he => ?_⟩
      · obtain ⟨w, hw, rfl⟩ := (mem_heldAt (by omega)).1 hu
        by_cases hwv : w = v ⟨j, hjn⟩
        · exact Or.inl (by rw [hwv])
        · exact Or.inr ((mem_heldAt (by omega)).2
            ⟨w, hsub (Finset.mem_sdiff.2 ⟨hw, by simpa using hwv⟩), rfl⟩)
      · by_cases he₁ : e.1 = (v ⟨j, hjn⟩ : ℕ)
        · right
          have hadj : (Graph (toRegisterSufficiency (n, A, K, f))).Adj (v ⟨j, hjn⟩)
              ⟨e.2, (hA e he).2⟩ := by
            change ((v ⟨j, hjn⟩ : ℕ), e.2) ∈ A
            rw [← he₁]
            exact he
          exact (mem_heldAt (by omega)).2 ⟨_, hops _ hadj, rfl⟩
        · exact Or.inl he₁
    · left
      have hjn' : j = n := by omega
      subst hjn'
      rw [hZk j hjZ]
      simp [vertexAt]
  · -- The last record.
    rw [hZk n (by omega)]
    have hvn : vertexAt v n = n := by simp [vertexAt]
    simp only [lastB, hvn, decide_true, Bool.true_and, List.all_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem]
    intro u hu
    rw [hW] at hu
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    rw [List.mem_range] at hk
    by_cases hkn : k < n
    · have hv : vertexAt v k = (v ⟨k, hkn⟩ : ℕ) := by simp [vertexAt, hkn]
      rw [hv]
      by_cases hin : ∃ e ∈ A, e.2 = (v ⟨k, hkn⟩ : ℕ)
      · exact Or.inl (Or.inr hin)
      · refine Or.inr ((mem_heldAt (by omega)).2 ⟨_, hlast _ fun w hadj => hin ⟨_, hadj, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (by simp [vertexAt, hkn]))

/-! ### Helpers copied from other modules

Each helper of this section is copied or adapted from a private declaration of a module of
`main`, which its comment names. -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameCount
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameRows

-- Copy of the private lemma `decodeNat_eq_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- Copy of the private definition `natStep` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`:
-- the step of the finite-state scan that puts a number in canonical form copies the bits.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private definition `natFinish` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`:
-- the scan adds a last bit `true` after a last bit `false`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private lemma `scan_nat_aux` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Adapted from the private lemma `scan_nat` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem scan_nat (p : List Bool) :
    scan natStep natFinish none p = encodeNat (decodeNat p) := by
  rw [scan_nat_aux, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- Adapted from the private definition `verify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, for any types and raw check `c`:
-- the instance and the certificate decode, and the check passes.
private def verifyWith (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (c : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && c q.1 q.2

-- Adapted from the private lemma `verify_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem verifyWith_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : List Bool → List Bool → Bool} {x w : List Bool} {a : α} {b : β}
    (hx : bitDecode x = some a) (hw : bitDecode w = some b) : verifyWith α β c (x, w) = c x w := by
  simp [verifyWith, hx, hw]

-- Adapted from the private lemma `verify_of_decode_none_left` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem verifyWith_none_left {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : List Bool → List Bool → Bool} {x : List Bool} (hx : bitDecode (α := α) x = none)
    (w : List Bool) : verifyWith α β c (x, w) = false := by
  simp [verifyWith, hx]

-- Adapted from the private lemma `verify_of_decode_none_right` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem verifyWith_none_right {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : List Bool → List Bool → Bool} {w : List Bool} (hw : bitDecode (α := β) w = none)
    (x : List Bool) : verifyWith α β c (x, w) = false := by
  simp [verifyWith, hw]

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine) in
-- Adapted from the private lemma `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, for any decodable types and any
-- polynomial-time raw check.
private theorem polyVerifyWith {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => c (X s) (W s)) : IsPolyTime (verifyWith α β c) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hc hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verifyWith]

-- The length of the encoding of a pair; it has the statement of the private lemma
-- `csp_s2_gen_pair` of `CSLibExt.Computability.Complexity.Karp.BinaryCspCorrect`.
private theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

-- The encoding of a list whose entries have encodings of length at most `k`. Adapted from the
-- private lemma `length_encode_pairs_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; it has the statement of the
-- private lemma `list_encode_le` of
-- `CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`.
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (k : ℕ) :
    ∀ (as : List α), (∀ a ∈ as, (bitEncode a).length ≤ k) →
      (bitEncode as).length ≤ as.length * (2 * k + 1)
  | [], _ => by change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | a :: as, h => by
    have ha := h a (by simp)
    have hs := length_bitEncode_list_le k as fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ### The check on raw bit strings -/

/-- The numbers of a raw list of numbers, each put in canonical form. -/
private def normNats : List Bool → List Bool := frameMap natStep natFinish none

/-- The numbers of a raw list of lists of numbers, each put in canonical form. -/
private def normLists : List Bool → List Bool :=
  frameMap (frameStep natStep natFinish none) (fun _ => []) (false, none)

/-- A raw record `r`, with the context `c = delimit n ++ delimit K ++ f`. -/
private def recRaw (c r : List Bool) : Bool :=
  !frameLt (firstFrame (afterFrame c)) (firstFrame (afterFrame r)) &&
    allF (fun n u => decide (decodeNat u < decodeNat n)) (firstFrame c)
      (firstFrame (afterFrame r)) &&
    all2 (fun f u g => decide (decodeNat (frameAt u f) = decodeNat g)) (afterFrame (afterFrame c))
      (firstFrame (afterFrame r)) (afterFrame (afterFrame r)) &&
    countCheck false (normNats (afterFrame (afterFrame r))) [true, true]

/-- A raw step from the record `a` to the record `b`, with the arcs `A` as context; membership of
a number `v` in a raw list `L` of numbers is the frame loop
`anyF (fun v a => decide (decodeNat a = decodeNat v)) v L`. -/
private def stepRaw (A a b : List Bool) : Bool :=
  anyF (fun v a => decide (decodeNat a = decodeNat v)) (firstFrame a)
      (firstFrame (afterFrame b)) &&
    allF (fun a u => decide (decodeNat u = decodeNat (firstFrame a)) ||
      anyF (fun v a => decide (decodeNat a = decodeNat v)) u (firstFrame (afterFrame a))) a
      (firstFrame (afterFrame b)) &&
    allF (fun a e => !decide (decodeNat (firstFrame e) = decodeNat (firstFrame a)) ||
      anyF (fun v a => decide (decodeNat a = decodeNat v)) (afterFrame e)
        (firstFrame (afterFrame a))) a A

/-- A raw record `a` and the next one `b`, with the context `c = delimit n ++ A`. -/
private def pairRaw (c a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame c)) || stepRaw (afterFrame c) a b

/-- The raw last record `r`, with the context `c = delimit n ++ delimit W ++ A`: every vertex `u` of
`W` is `n`, an operand of an arc or held in `r`, read with the context
`d = delimit n ++ delimit A ++ S`. -/
private def lastRaw (c r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame c)) &&
    allF (fun d u => decide (decodeNat u = decodeNat (firstFrame d)) ||
        anyF (fun u e => decide (decodeNat (afterFrame e) = decodeNat u)) u
          (firstFrame (afterFrame d)) ||
        anyF (fun v a => decide (decodeNat a = decodeNat v)) u (afterFrame (afterFrame d)))
      (delimit (firstFrame c) ++ (delimit (afterFrame (afterFrame c)) ++ firstFrame (afterFrame r)))
      (firstFrame (afterFrame c))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun n a => decide (decodeNat (firstFrame a) < decodeNat n) &&
      decide (decodeNat (afterFrame a) < decodeNat n)) (firstFrame x)
      (firstFrame (afterFrame x)) &&
    decide (decodeNat [] < decodeNat (firstFrame (afterFrame (afterFrame x)))) &&
    frameCountEq (firstFrame x) (afterFrame (afterFrame (afterFrame x))) &&
    allF (fun K r => decide (decodeNat r < decodeNat K)) (firstFrame (afterFrame (afterFrame x)))
      (afterFrame (afterFrame (afterFrame x))) &&
    all2 (fun _ a g => twoEntriesRaw (firstFrame a) (afterFrame a) g) []
      (firstFrame (afterFrame x)) (firstFrame w) &&
    countCheck false (normLists (firstFrame w)) [true, true] &&
    allF (fun n u => !decide (decodeNat n < decodeNat u)) (firstFrame x)
      (firstFrame (afterFrame w)) &&
    frameLt (firstFrame x) (firstFrame (afterFrame w)) &&
    countCheck false (normNats (firstFrame (afterFrame w))) [true, true] &&
    all2 (fun _ u r => decide (decodeNat u = decodeNat (firstFrame r))) []
      (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    frameCountEq [] (firstFrame (afterFrame (firstFrame (afterFrame (afterFrame w))))) &&
    allF recRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame (afterFrame x))) ++
      afterFrame (afterFrame (afterFrame x)))) (afterFrame (afterFrame w)) &&
    all2 pairRaw (delimit (firstFrame x) ++ firstFrame (afterFrame x)) (afterFrame (afterFrame w))
      (afterFrame (afterFrame (afterFrame w)) ++
        delimit (firstFrame (afterFrame (afterFrame w)))) &&
    anyF lastRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame w)) ++
      firstFrame (afterFrame x))) (afterFrame (afterFrame w))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private abbrev verify : List Bool × List Bool → Bool :=
  verifyWith FeasibleRegisterAssignmentInstance Certificate checkRaw

/-! ### The raw check reads the decoded instance -/

private theorem blocks_of_list {α : Type} [BitstringEncoding α] {L : List Bool} {l : List α}
    (hL : bitDecode (α := List α) L = some l) :
    ∃ bs : List (List Bool), L = (bs.map delimit).flatten ∧
      bs.mapM (bitDecode (α := α)) = some l := by
  obtain ⟨bs, hbs, hm⟩ := Option.mem_bind_iff.mp hL
  rw [Option.mem_def] at hbs hm
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, hm⟩

private theorem decode_nil_nat : bitDecode (α := ℕ) [] = some 0 := rfl

-- The frame of a raw list at a binary index, the default value past its end.
private theorem frameAt_decodeD {β : Type} [BitstringEncoding β] {X : List Bool} {xs : List β}
    (hX : bitDecode (α := List β) X = some xs) {d : β} (hd : bitDecode (α := β) [] = some d)
    (j : List Bool) : bitDecode (α := β) (frameAt j X) = some (xs.getD (decodeNat j) d) := by
  by_cases h : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ h]
    exact frameAt_decode hX h
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    obtain ⟨bs, hbs, hm⟩ := Option.mem_bind_iff.mp hX
    rw [Option.mem_def] at hbs hm
    have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    have hf : frameAt j X = [] := by
      simp only [frameAt, hbs]
      exact List.getD_eq_default _ _ (by omega)
    rw [hf]
    exact hd

-- A raw list that decodes to the empty list is empty.
private theorem eq_nil_of_decode {α : Type} [BitstringEncoding α] {L : List Bool}
    (hL : bitDecode (α := List α) L = some []) : L = [] := by
  obtain ⟨bs, rfl, hm⟩ := blocks_of_list hL
  have := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
  cases bs with
  | nil => rfl
  | cons b bs => simp at this

-- A raw nonempty list is the frame of its first entry followed by a raw list of the others.
private theorem eq_delimit_append {α : Type} [BitstringEncoding α] {L : List Bool} {a : α}
    {l : List α} (hL : bitDecode (α := List α) L = some (a :: l)) :
    ∃ p r : List Bool, L = delimit p ++ r ∧ bitDecode (α := α) p = some a ∧
      bitDecode (α := List α) r = some l := by
  obtain ⟨bs, rfl, hm⟩ := blocks_of_list hL
  cases bs with
  | nil => simp at hm
  | cons b bs =>
    rw [List.map_cons, List.flatten_cons, Cslib.Complexity.PolynomialEncoding.decode_list_delimit,
      Option.bind_eq_some_iff] at hL
    obtain ⟨a', ha', hm'⟩ := hL
    obtain ⟨l', hl', hal⟩ := Option.map_eq_some_iff.1 hm'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hal
    exact ⟨b, _, rfl, ha', hl'⟩

-- Appending a frame to a raw list appends its entry to the decoded list.
private theorem decode_append_frame {α : Type} [BitstringEncoding α] {p : List Bool} {a : α}
    (hp : bitDecode (α := α) p = some a) :
    ∀ {r : List Bool} {l : List α}, bitDecode (α := List α) r = some l →
      bitDecode (α := List α) (r ++ delimit p) = some (l ++ [a])
  | r, [], hr => by
    rw [eq_nil_of_decode hr, List.nil_append, ← List.append_nil (delimit p),
      Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hp]
    rfl
  | r, b :: l, hr => by
    obtain ⟨q, r', rfl, hq, hr'⟩ := eq_delimit_append hr
    rw [List.append_assoc, Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hq,
      Option.bind_some, decode_append_frame hp hr']
    rfl

-- A raw nonempty list with its first frame moved to the end decodes to the rotated list, and its
-- first frame to its first entry.
private theorem decode_rot {α : Type} [BitstringEncoding α] {L : List Bool} {a : α} {l : List α}
    (hL : bitDecode (α := List α) L = some (a :: l)) :
    bitDecode (α := List α) (afterFrame L ++ delimit (firstFrame L)) = some (l ++ [a]) ∧
      bitDecode (α := α) (firstFrame L) = some a := by
  obtain ⟨p, r, rfl, hp, hr⟩ := eq_delimit_append hL
  rw [firstFrame_delimit, afterFrame_delimit]
  exact ⟨decode_append_frame hp hr, hp⟩

-- Mapping a scan over the frames of a list decoding, where the scan sends each frame to the
-- encoding of its decoding, gives the encoding of the list.
private theorem frames_encode {α : Type} [BitstringEncoding α] (f : List Bool → List Bool)
    (hf : ∀ b a, bitDecode (α := α) b = some a → f b = bitEncode a) :
    ∀ (bs : List (List Bool)) (l : List α), bs.mapM (bitDecode (α := α)) = some l →
      (bs.map fun p => delimit (f p)).flatten = bitEncode l
  | [], l, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    rfl
  | b :: bs, l, hm => by
    rw [List.mapM_cons] at hm
    cases hb : bitDecode (α := α) b with
    | none => simp [hb] at hm
    | some a =>
      cases hr : bs.mapM (bitDecode (α := α)) with
      | none => simp [hb, hr] at hm
      | some l' =>
        simp only [hb, hr, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at hm
        subst hm
        simp only [List.map_cons, List.flatten_cons, frames_encode f hf bs l' hr, hf b a hb]
        rfl

-- A raw list of numbers, put in canonical form, is the encoding of its decoding.
private theorem normNats_eq {L : List Bool} {l : List ℕ} (hL : bitDecode (α := List ℕ) L = some l) :
    normNats L = bitEncode l := by
  obtain ⟨bs, rfl, hm⟩ := blocks_of_list hL
  rw [normNats, frameMap_frames]
  exact frames_encode _ (fun b a hb => by rw [scan_nat, decodeNat_eq_of_decode hb]; rfl) bs l hm

-- A raw list of lists of numbers, put in canonical form, is the encoding of its decoding.
private theorem normLists_eq {L : List Bool} {l : List (List ℕ)}
    (hL : bitDecode (α := List (List ℕ)) L = some l) : normLists L = bitEncode l := by
  obtain ⟨bs, rfl, hm⟩ := blocks_of_list hL
  rw [normLists, frameMap_frames]
  exact frames_encode _ (fun b a hb => normNats_eq hb) bs l hm

private theorem recRaw_eq {nr Kr fr r : List Bool} {n K : ℕ} {f : List ℕ} {rec : Rec}
    (hn : bitDecode (α := ℕ) nr = some n) (hK : bitDecode (α := ℕ) Kr = some K)
    (hf : bitDecode fr = some f) (hr : bitDecode r = some rec) :
    recRaw (delimit nr ++ (delimit Kr ++ fr)) r = recB n K f rec := by
  obtain ⟨v, S, R⟩ := rec
  obtain ⟨-, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hS, hR⟩ := decode_pair_fields hr₁
  simp only [recRaw, recB, firstFrame_delimit, afterFrame_delimit]
  rw [frameLt_decode hS, decodeNat_eq_of_decode hK,
    allF_decode hS fun b a hb => by rw [decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hn],
    all2_decode hS hR fun u g a b hu hg => by
      rw [decodeNat_eq_of_decode (frameAt_decodeD hf decode_nil_nat u), decodeNat_eq_of_decode hu,
        decodeNat_eq_of_decode hg],
    normNats_eq hR, countCheck_bitEncode]

private theorem stepRaw_eq {Ar a b : List Bool} {A : List (ℕ × ℕ)} {ra rb : Rec}
    (hA : bitDecode Ar = some A) (ha : bitDecode a = some ra) (hb : bitDecode b = some rb) :
    stepRaw Ar a b = stepB A ra rb := by
  obtain ⟨va, Sa, Ra⟩ := ra
  obtain ⟨vb, Sb, Rb⟩ := rb
  obtain ⟨hva, ha₁⟩ := decode_pair_fields ha
  obtain ⟨hSa, -⟩ := decode_pair_fields ha₁
  obtain ⟨-, hb₁⟩ := decode_pair_fields hb
  obtain ⟨hSb, -⟩ := decode_pair_fields hb₁
  -- Membership of a raw number in a raw list of numbers, read on the decoded list.
  have hmem : ∀ {L : List Bool} {l : List ℕ}, bitDecode L = some l → ∀ v : List Bool,
      anyF (fun v a => decide (decodeNat a = decodeNat v)) v L = l.contains (decodeNat v) :=
    fun hL v => (anyF_decode hL fun b a hb => by rw [decodeNat_eq_of_decode hb]; rfl).trans
      List.any_beq'
  simp only [stepRaw, stepB]
  rw [hmem hSb, decodeNat_eq_of_decode hva,
    allF_decode hSb fun u x hu => by
      rw [hmem hSa, decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hva],
    allF_decode hA fun e p he => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields he
      rw [hmem hSa, decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₂,
        decodeNat_eq_of_decode hva]]

private theorem pairRaw_eq {nr Ar a b : List Bool} {n : ℕ} {A : List (ℕ × ℕ)} {ra rb : Rec}
    (hn : bitDecode (α := ℕ) nr = some n) (hA : bitDecode Ar = some A)
    (ha : bitDecode a = some ra) (hb : bitDecode b = some rb) :
    pairRaw (delimit nr ++ Ar) a b = (decide (ra.1 = n) || stepB A ra rb) := by
  obtain ⟨hva, -⟩ := decode_pair_fields ha
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, stepRaw_eq hA ha hb,
    decodeNat_eq_of_decode hva, decodeNat_eq_of_decode hn]

private theorem lastRaw_eq {nr Wr Ar r : List Bool} {n : ℕ} {W : List ℕ} {A : List (ℕ × ℕ)}
    {rec : Rec} (hn : bitDecode (α := ℕ) nr = some n) (hW : bitDecode Wr = some W)
    (hA : bitDecode Ar = some A) (hr : bitDecode r = some rec) :
    lastRaw (delimit nr ++ (delimit Wr ++ Ar)) r = lastB n W A rec := by
  obtain ⟨v, S, R⟩ := rec
  obtain ⟨hv, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hS, -⟩ := decode_pair_fields hr₁
  simp only [lastRaw, lastB, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hv,
    decodeNat_eq_of_decode hn]
  rw [allF_decode hW fun u x hu => by
    simp only [firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hu,
      decodeNat_eq_of_decode hn]
    rw [anyF_decode hA fun e p he => by
        obtain ⟨-, h₂⟩ := decode_pair_fields he
        rw [decodeNat_eq_of_decode h₂, decodeNat_eq_of_decode hu],
      (anyF_decode hS fun b a hb => by rw [decodeNat_eq_of_decode hb]; rfl).trans List.any_beq',
      decodeNat_eq_of_decode hu]]

-- The first raw record holds nothing, read on the decoded records.
private theorem firstHeld_eq {Zr : List Bool} {Z : List Rec} (hZ : bitDecode Zr = some Z) :
    frameCountEq [] (firstFrame (afterFrame (firstFrame Zr))) =
      decide ((Z.headD (0, [], [])).2.1.length = 0) := by
  cases Z with
  | nil =>
    rw [eq_nil_of_decode hZ]
    rfl
  | cons r rest =>
    obtain ⟨-, h₂⟩ := decode_pair_fields (decode_rot hZ).2
    obtain ⟨hS, -⟩ := decode_pair_fields h₂
    rw [frameCountEq_decode hS, decodeNat_eq_of_decode decode_nil_nat]
    rfl

-- The raw records paired with the next ones, cyclically, read on the decoded records.
private theorem pairs_eq {nr Ar Zr : List Bool} {n : ℕ} {A : List (ℕ × ℕ)} {Z : List Rec}
    (hn : bitDecode (α := ℕ) nr = some n) (hA : bitDecode Ar = some A)
    (hZ : bitDecode Zr = some Z) :
    all2 pairRaw (delimit nr ++ Ar) Zr (afterFrame Zr ++ delimit (firstFrame Zr)) =
      (decide (Z ≠ []) &&
        (Z.zip (Z.rotate 1)).all fun p => decide (p.1.1 = n) || stepB A p.1 p.2) := by
  cases Z with
  | nil =>
    rw [eq_nil_of_decode hZ]
    rfl
  | cons r rest =>
    rw [all2_decode hZ (decode_rot hZ).1 fun a b ra rb ha hb => pairRaw_eq hn hA ha hb,
      List.rotate_cons_succ, List.rotate_zero]
    simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : FeasibleRegisterAssignmentInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨n, A, K, f⟩ := i
  obtain ⟨G, W, Z⟩ := T
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hK, hf⟩ := decode_pair_fields hx₂
  obtain ⟨hG, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hW, hZ⟩ := decode_pair_fields hw₁
  simp only [checkRaw, check]
  rw [allF_decode hA fun e p he => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields he
      rw [decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₂],
    frameCountEq_decode hf,
    allF_decode hf fun r a hr => by rw [decodeNat_eq_of_decode hr],
    all2_decode hA hG fun e g p l he hg => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields he
      rw [twoEntriesRaw_eq hg, decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₂],
    normLists_eq hG, countCheck_bitEncode,
    allF_decode hW fun u a hu => by rw [decodeNat_eq_of_decode hu],
    frameLt_decode hW, normNats_eq hW, countCheck_bitEncode,
    all2_decode hW hZ fun u r a b hu hr => by
      obtain ⟨h₁, -⟩ := decode_pair_fields hr
      rw [decodeNat_eq_of_decode hu, decodeNat_eq_of_decode h₁],
    firstHeld_eq hZ,
    allF_decode hZ fun r rec hr => recRaw_eq hn hK hf hr,
    pairs_eq hn hA hZ,
    anyF_decode hZ fun r rec hr => lastRaw_eq hn hW hA hr,
    decodeNat_eq_of_decode hn, decodeNat_eq_of_decode hK, decodeNat_eq_of_decode decode_nil_nat]

/-! ### The verifier is polynomial-time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem polyRecRaw : IsPolyTime fun s => recRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := hF.comp hF
  have hK := (hF.comp hA).comp hF
  have hf := (hF.comp hA).comp hA
  have hS := (hA.comp hA).comp hF
  have hR := (hA.comp hA).comp hA
  have hlt : IsPolyTime fun s => (fun n u => decide (decodeNat u < decodeNat n)) (firstFrame s)
      (afterFrame s) := polyNatLt hA hF
  have hreg : IsPolyTime fun s => (fun f u g => decide (decodeNat (frameAt u f) = decodeNat g))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (polyFrameAt (hA.comp hF) hF) (hA.comp hA)
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (polyFrameLt hK hS))
    (polyAllF hlt hn hS)) (polyAll2 hreg hf hS hR))
    ((polyPair (hR.comp (polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (isPolyTime_countCheck false))

private theorem polyStepRaw : IsPolyTime fun s => stepRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hAr := hF
  have ha := hA.comp hF
  have hb := hA.comp hA
  have hva := ha.comp hF
  have hSa := (ha.comp hA).comp hF
  have hSb := (hb.comp hA).comp hF
  -- Membership of a raw number in a raw list of numbers.
  have hmem : ∀ {V L : List Bool → List Bool}, IsPolyTime V → IsPolyTime L →
      IsPolyTime fun s => anyF (fun v a => decide (decodeNat a = decodeNat v)) (V s) (L s) :=
    fun hV hL => polyAnyF (P := fun v a => decide (decodeNat a = decodeNat v))
      (polyNatEq hA hF) hV hL
  have hheld : IsPolyTime fun s => (fun a u => decide (decodeNat u = decodeNat (firstFrame a)) ||
      anyF (fun v a => decide (decodeNat a = decodeNat v)) u (firstFrame (afterFrame a)))
      (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hA (hF.comp hF)) (hmem hA ((hF.comp hA).comp hF))
  have hops : IsPolyTime fun s => (fun a e => !decide (decodeNat (firstFrame e) =
      decodeNat (firstFrame a)) || anyF (fun v a => decide (decodeNat a = decodeNat v))
        (afterFrame e) (firstFrame (afterFrame a))) (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hA.comp hF) (hF.comp hF)))
      (hmem (hA.comp hA) ((hF.comp hA).comp hF))
  exact combine Bool.and (combine Bool.and (hmem hva hSb) (polyAllF hheld ha hSb))
    (polyAllF hops ha hAr)

private theorem polyPairRaw : IsPolyTime fun s => pairRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hs : IsPolyTime fun s => stepRaw (afterFrame (firstFrame s)) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have h := polyStepRaw
    have hc : IsPolyTime fun s => delimit (afterFrame (firstFrame s)) ++ afterFrame s :=
      polyAppend ((hF.comp hA).comp polyDelimit) hA
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hc.comp h
  exact combine Bool.or (polyNatEq ((hA.comp hF).comp hF) (hF.comp hF)) hs

private theorem polyLastRaw : IsPolyTime fun s => lastRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := hF.comp hF
  have hW := (hF.comp hA).comp hF
  have hAr := (hF.comp hA).comp hA
  have hS := (hA.comp hA).comp hF
  have hedge : IsPolyTime fun s => (fun u e => decide (decodeNat (afterFrame e) = decodeNat u))
      (firstFrame s) (afterFrame s) := polyNatEq (hA.comp hA) hF
  have hvert : IsPolyTime fun s => (fun d u => decide (decodeNat u = decodeNat (firstFrame d)) ||
      anyF (fun u e => decide (decodeNat (afterFrame e) = decodeNat u)) u
        (firstFrame (afterFrame d)) ||
      anyF (fun v a => decide (decodeNat a = decodeNat v)) u (afterFrame (afterFrame d)))
      (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq hA (hF.comp hF))
      (polyAnyF hedge hA ((hF.comp hA).comp hF)))
      (polyAnyF (P := fun v a => decide (decodeNat a = decodeNat v)) (polyNatEq hA hF) hA
        ((hF.comp hA).comp hA))
  exact combine Bool.and (polyNatEq (hA.comp hF) hn)
    (polyAllF hvert (polyPack hn (polyPack hAr hS)) hW)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := hX.comp hF
  have hAr := (hX.comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hF
  have hf := ((hX.comp hA).comp hA).comp hA
  have hG := hW.comp hF
  have hWr := (hW.comp hA).comp hF
  have hZ := (hW.comp hA).comp hA
  have harcs : IsPolyTime fun s => (fun n a => decide (decodeNat (firstFrame a) < decodeNat n) &&
      decide (decodeNat (afterFrame a) < decodeNat n)) (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF)
  have hregs : IsPolyTime fun s => (fun K r => decide (decodeNat r < decodeNat K)) (firstFrame s)
      (afterFrame s) := polyNatLt hA hF
  have hverts : IsPolyTime fun s => (fun n u => !decide (decodeNat n < decodeNat u))
      (firstFrame s) (afterFrame s) := polyNotB (polyNatLt hF hA)
  have hwz : IsPolyTime fun s => (fun _ u r => decide (decodeNat u = decodeNat (firstFrame r)))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (hA.comp hF) ((hA.comp hA).comp hF)
  have htwo : IsPolyTime fun s => (fun _ a g => twoEntriesRaw (firstFrame a) (afterFrame a) g)
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    isPolyTime_twoEntriesRaw ((hA.comp hF).comp hF) ((hA.comp hF).comp hA) (hA.comp hA)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyAllF harcs hn hAr)
    (polyNatLt (polyConst []) hK)) (polyFrameCountEq hn hf)) (polyAllF hregs hK hf))
    (polyAll2 htwo (polyConst []) hAr hG))
    ((polyPair (hG.comp (polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (isPolyTime_countCheck false)))
    (polyAllF hverts hn hWr)) (polyFrameLt hn hWr))
    ((polyPair (hWr.comp (polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (isPolyTime_countCheck false)))
    (polyAll2 hwz (polyConst []) hWr hZ))
    (polyFrameCountEq (polyConst []) (((hZ.comp hF).comp hA).comp hF)))
    (polyAllF polyRecRaw (polyPack hn (polyPack hK hf)) hZ))
    (polyAll2 polyPairRaw (polyPack hn hAr) hZ
      (polyAppend (hZ.comp hA) ((hZ.comp hF).comp polyDelimit))))
    (polyAnyF polyLastRaw (polyPack hn (polyPack hWr hAr)) hZ)

private theorem polyVerify : IsPolyTime verify := by
  have hpairs : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hnats : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable FeasibleRegisterAssignmentInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hpairs
      (polyDecodable_prod polyDecodable_nat hnats))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hnats) (polyDecodable_prod hnats
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hnats hnats))))
  exact polyVerifyWith hinst hcert polyCheckRaw

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a computation for a well-formed instance is
at most `100 (|x| + 1)³` bits long on an encoding `x`. -/
private theorem length_cert_le {x : List Bool} {i : FeasibleRegisterAssignmentInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (v : Equiv.Perm (Fin i.1))
    (S : Fin (i.1 + 1) → Finset (Fin i.1)) :
    (bitEncode (certificateOf i v S)).length ≤ 100 * (x.length + 1) ^ 3 := by
  have hlen : ∀ {a m : ℕ}, a ≤ m → (bitEncode a).length ≤ m := fun h =>
    (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _).trans h
  obtain ⟨n, A, K, f⟩ := i
  obtain ⟨⟨-, hA, -, -⟩, hfl, hfK⟩ := hw
  dsimp only at hA hfl hfK v S
  -- The input bounds `n`, the number of arcs and the registers.
  obtain ⟨mr, r₁, hxe, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ar, r₂, hr₁e, hAr, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Kr, fr, hr₂e, hKr, hfr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have hAl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAr
  have hfl' := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hfr
  have hxl : Ar.length + Kr.length + fr.length ≤ x.length := by
    rw [hxe, hr₁e, hr₂e]
    simp only [List.length_append, length_delimit]
    omega
  set N := x.length
  have hn : n ≤ N := by omega
  have hreg : ∀ r < K, (bitEncode r).length ≤ N + 1 := by
    intro r hr
    have h₁ : (bitEncode r).length = r.size := BinaryNatEncoding.length_encodeNat r
    have h₂ : (encodeNat K).length = K.size := BinaryNatEncoding.length_encodeNat K
    have h₃ := Cslib.Complexity.FramedCNF.length_normalizeNat_le Kr
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      decodeNat_eq_of_decode hKr] at h₃
    have h₄ : r.size ≤ K.size := Nat.size_le_size hr.le
    omega
  -- The three parts of the certificate.
  have hG := length_bitEncode_list_le (4 * N + 2) (A.map fun a => [a.1, a.2]) fun g hg => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2) ++ [])).length ≤ _
    simp only [List.length_append, length_delimit, List.length_nil]
    have := hlen ((hA a ha).1.le.trans hn)
    have := hlen ((hA a ha).2.le.trans hn)
    omega
  have hvert : ∀ k, vertexAt v k ≤ n := by
    intro k
    unfold vertexAt
    split_ifs with h
    · exact (v ⟨k, h⟩).isLt.le
    · exact le_rfl
  have hheld : ∀ k, (heldAt S k).length ≤ n ∧ ∀ u ∈ heldAt S k, u < n := by
    intro k
    unfold heldAt
    split_ifs with h
    · refine ⟨?_, fun u hu => ?_⟩
      · rw [List.length_map, Finset.length_toList]
        exact (Finset.card_le_univ _).trans (by simp)
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
        exact w.isLt
    · simp
  have hrec : ∀ r ∈ recordsOf f v S, (bitEncode r).length ≤ 6 * N * N + 7 * N + 2 := by
    intro r hr
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    rw [length_bitEncode_pair, length_bitEncode_pair]
    obtain ⟨hl, hlt⟩ := hheld k
    have h₁ := hlen ((hvert k).trans hn)
    have h₂ := length_bitEncode_list_le N (heldAt S k) fun u hu =>
      hlen ((hlt u hu).le.trans hn)
    have h₃ := length_bitEncode_list_le (N + 1) ((heldAt S k).map (f.getD · 0)) fun r hr => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      have hu' : u < f.length := by rw [hfl]; exact hlt u hu
      rw [List.getD_eq_getElem _ _ hu']
      exact hreg _ (hfK _ (List.getElem_mem hu'))
    rw [List.length_map] at h₃
    have h₄ : (heldAt S k).length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ (hl.trans hn)
    have h₅ : (heldAt S k).length * (2 * (N + 1) + 1) ≤ N * (2 * (N + 1) + 1) :=
      Nat.mul_le_mul_right _ (hl.trans hn)
    nlinarith
  have hZ := length_bitEncode_list_le _ (recordsOf f v S) hrec
  have hW := length_bitEncode_list_le N ((recordsOf f v S).map (·.1)) fun u hu => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    exact hlen ((hvert k).trans hn)
  have hZl : (recordsOf f v S).length = n + 1 := by simp [recordsOf]
  simp only [List.length_map, hZl] at hG hW hZ
  have hm₁ : A.length * (2 * (4 * N + 2) + 1) ≤ N * (2 * (4 * N + 2) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hm₂ : (n + 1) * (2 * N + 1) ≤ (N + 1) * (2 * N + 1) := Nat.mul_le_mul_right _ (by omega)
  have hm₃ : (n + 1) * (2 * (6 * N * N + 7 * N + 2) + 1) ≤
      (N + 1) * (2 * (6 * N * N + 7 * N + 2) + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold certificateOf
  rw [length_bitEncode_pair, length_bitEncode_pair]
  nlinarith

/-- **FEASIBLE REGISTER ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem feasibleRegisterAssignment_mem_NP :
    feasibleRegisterAssignmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := FeasibleRegisterAssignmentInstance) x with
  | none =>
    simp only [feasibleRegisterAssignmentDec, hx, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    intro w _
    simp [verifyWith_none_left (β := Certificate) (c := checkRaw) hx w]
  | some i =>
    simp only [feasibleRegisterAssignmentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, v, S, hcard, h0, hlast, hstep, hreg⟩
      refine ⟨bitEncode (certificateOf i v S), ?_, ?_⟩
      · simpa using length_cert_le hx hw v S
      · change verifyWith FeasibleRegisterAssignmentInstance Certificate checkRaw _ = true
        rw [verifyWith_of_decode hx (bitDecode_bitEncode _), checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw v S hcard h0 hlast hstep hreg
    · rintro ⟨w, -, hv⟩
      change verifyWith FeasibleRegisterAssignmentInstance Certificate checkRaw _ = true at hv
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyWith_none_right (α := FeasibleRegisterAssignmentInstance)
          (c := checkRaw) hw] at hv
      | some T =>
        rw [verifyWith_of_decode hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment

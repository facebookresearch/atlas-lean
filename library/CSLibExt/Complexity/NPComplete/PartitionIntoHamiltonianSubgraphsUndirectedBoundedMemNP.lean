/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBoundedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTITION INTO HAMILTONIAN SUBGRAPHS (undirected, at most K parts) belongs to NP

A certificate for an instance `(n, E, K)` has two parts.

The first part is a GRAPH COLORING certificate for `(n, E, n)`, checked by
`GraphColoring.Verification.gcCheck`. Since every simple graph on `n` vertices is `n`-colorable,
some first part passes exactly when `E` satisfies the simple-graph well-formedness conditions of
`WellFormed` (`E` has no duplicates, endpoints are below `n` and distinct, and no edge is listed
in both orientations).

The second part is a list `R` of vertex records `(v, w, c, d)` representing a permutation `σ` of
`Fin n` together with a cycle label `c < K` and a rank `d` that decreases strictly along `σ`
whenever `d > 0` toward a root vertex (`d = 0`) in each cycle. The check `check i R` verifies that:

* `0 < K`;
* `R` has `n` records whose vertex fields `v` are strictly increasing and below `n`, so every
  vertex of `Fin n` appears in `R`;
* for each record `(v, w, c, d)`, the pair `(v, w)` is listed in `E` in either orientation, and
  `c < K`;
* for every pair of records `(v, w, c, d)` and `(v', w', c', d')`:
  - `w = w'` implies `v = v'` (injectivity, hence a permutation `σ` of `Fin n`);
  - `w = v'` implies `w' ≠ v` (no cycle of length two), `c = c'` (constant cycle label along `σ`),
    and either `d = 0` or `d' < d` (iterating `σ` from any vertex reaches a root with `d = 0`;
    accepted ranks need not equal exact distances to a root or stay below `n`);
  - `d = 0`, `d' = 0` and `c = c'` imply `v = v'` (at most one root per cycle label, hence at most
    `K` cycle factors).

Because every vertex of a feasible instance is incident to at least one edge of `E`, `n ≤ 2 |E|`.
The raw verifier does not restrict `d` to be below `n`, so arbitrary accepted certificates can have
larger ranks; however, in the completeness construction (`check_complete`), choosing `c` from the
cycle-factor enumeration and `d` as the exact distance to each cycle's chosen root shows that each
yes-instance admits a passing certificate in which all four entries of every record are below `n`
and whose full encoding has at most `180 (|x| + 1)²` bits on an encoding `x` of the instance.

* `check_sound`, `check_complete`: soundness of `check` on arbitrary passing certificates, and
  completeness showing that every well-formed feasible instance admits a passing certificate with
  all record fields bounded below `n`.
* `verify`: the bit-string verifier combining `GraphColoring.Verification.gcCheck` and the
  polynomial-time frame loops of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`);
  `checkRaw_eq` relates the raw check to `check`.
* `partitionIntoHamiltonianSubgraphsUndirectedBounded_mem_NP`: PARTITION INTO HAMILTONIAN SUBGRAPHS
  belongs to NP for undirected graphs with a bound `K` on the number of parts. Membership is
  derived here directly from the permutation characterization in
  `PartitionIntoHamiltonianSubgraphsUndirectedBoundedDefs`.

The private helpers `ascending_iff`, `decode_shift`, `isEmpty_of_decode`, `length_encode_list_le`
and `length_encode_vrec_le` are adapted from
`CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP`, and the `gcCheck` wrapper (`reduce`,
`decode_reduce`, `length_reduce_le`) is adapted from
`CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- A vertex record `(v, w, c, d)`: vertex `v`, image `w = σ v`, cycle label `c`, and a descent
rank `d` toward a root (`d = 0`) of its cycle (chosen as the exact distance to the root in
`check_complete`, though `check` enforces only strict descent `d' < d` when `d > 0`). -/
private abbrev VRec := ℕ × ℕ × ℕ × ℕ

/-- The pair `(u, v)` is listed in `E` in either orientation. -/
private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- Consistency of two vertex records `ρ = (v, w, c, d)` and `ρ' = (v', w', c', d')`. -/
private def pairOk (ρ ρ' : VRec) : Bool :=
  (!decide (ρ.2.1 = ρ'.2.1) || decide (ρ.1 = ρ'.1)) &&
    (!decide (ρ.2.1 = ρ'.1) ||
      (!decide (ρ'.2.1 = ρ.1) && decide (ρ.2.2.1 = ρ'.2.2.1) &&
        (decide (ρ.2.2.2 = 0) || decide (ρ'.2.2.2 < ρ.2.2.2)))) &&
    (!decide (ρ.2.2.2 = 0) || !decide (ρ'.2.2.2 = 0) ||
      !decide (ρ.2.2.1 = ρ'.2.2.1) || decide (ρ.1 = ρ'.1))

/-- The list `R` is nonempty and its vertex fields, followed by `n`, increase strictly. -/
private def ascending (R : List VRec) (n : ℕ) : Bool :=
  decide (R.length = (R.tail ++ [(n, 0, 0, 0)]).length) &&
    (R.zip (R.tail ++ [(n, 0, 0, 0)])).all fun p => decide (p.1.1 < p.2.1)

/-- The check of the vertex records `R` against a decoded instance `(n, E, K)`. -/
private def check (i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)
    (R : List VRec) : Bool :=
  decide (0 < i.2.2) && decide (R.length = i.1) &&
    (R.isEmpty || ascending R i.1) &&
    R.all (fun ρ => hasEdge i.2.1 ρ.1 ρ.2.1) &&
    R.all (fun ρ => decide (ρ.2.2.1 < i.2.2)) &&
    R.all (fun ρ => R.all (pairOk ρ))

private theorem ascending_iff {R : List VRec} {n : ℕ} :
    ascending R n = true ↔
      R ≠ [] ∧ (R.map (·.1)).Pairwise (· < ·) ∧ ∀ ρ ∈ R, ρ.1 < n := by
  cases R with
  | nil => simp [ascending]
  | cons a t =>
    have hchain : ascending (a :: t) n = true ↔
        (((a :: t) ++ [(n, 0, 0, 0)]).map Prod.fst).IsChain (· < ·) := by
      rw [List.isChain_map, List.isChain_cons_append_singleton_iff_forall₂,
        List.forall₂_iff_zip]
      simp [ascending]
    rw [hchain, List.isChain_iff_pairwise, List.map_append, List.pairwise_append]
    simp only [List.forall_mem_map, List.mem_singleton, forall_eq]
    simp only [List.map_cons, List.map_nil, List.pairwise_singleton, true_and, ne_eq,
      reduceCtorEq, not_false_eq_true]

/-- **Soundness.** When `E` satisfies the simple-graph conditions of `WellFormed`, a list `R` of
vertex records passing `check` gives a well-formed, feasible instance. -/
private theorem check_sound {i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance}
    (hwE : GraphColoring.WellFormed (i.1, i.2.1, i.1)) {R : List VRec} (h : check i R = true) :
    WellFormed i ∧ PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  dsimp only at hwE ⊢
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hK, hRlen⟩, hasc⟩, hedge⟩, hclt⟩, hpair⟩ := h
  refine ⟨⟨hwE, hK⟩, ?_⟩
  rcases hasc with hempty | hasc
  · rw [List.isEmpty_iff] at hempty
    subst hempty
    have hn0 : n = 0 := hRlen.symm
    subst hn0
    refine ⟨1, fun v => Fin.elim0 v, ?_⟩
    simp [Equiv.Perm.cycleFactorsFinset_one]
  · obtain ⟨-, hpw, hlt⟩ := ascending_iff.mp hasc
    have hcov : ∀ v : Fin n, ∃ ρ ∈ R, ρ.1 = (v : ℕ) := by
      intro v
      have hperm :=
        (List.subperm_of_subset (hpw.imp ne_of_lt) fun a ha => by
          obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
          exact List.mem_range.mpr (hlt ρ hρ)).perm_of_length_le (by simp [hRlen])
      obtain ⟨ρ, hρ, hρv⟩ := List.mem_map.mp (hperm.mem_iff.mpr (List.mem_range.mpr v.2))
      exact ⟨ρ, hρ, hρv⟩
    let recOf (v : Fin n) : VRec := Classical.choose (hcov v)
    have hrecMem (v : Fin n) : recOf v ∈ R := (Classical.choose_spec (hcov v)).1
    have hrecVal (v : Fin n) : (recOf v).1 = (v : ℕ) := (Classical.choose_spec (hcov v)).2
    have hrecEdge (v : Fin n) :
        ((v : ℕ), (recOf v).2.1) ∈ E ∨ ((recOf v).2.1, (v : ℕ)) ∈ E := by
      have he := hedge (recOf v) (hrecMem v)
      simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, hrecVal v] at he
      obtain ⟨⟨a, b⟩, heE, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
      · exact Or.inl heE
      · exact Or.inr heE
    have hrecWlt (v : Fin n) : (recOf v).2.1 < n ∧ (v : ℕ) ≠ (recOf v).2.1 := by
      rcases hrecEdge v with he | he
      · have hwf := hwE.2 _ he
        exact ⟨hwf.2.1, hwf.2.2.1⟩
      · have hwf := hwE.2 _ he
        exact ⟨hwf.1, Ne.symm hwf.2.2.1⟩
    let σFun (v : Fin n) : Fin n := ⟨(recOf v).2.1, (hrecWlt v).1⟩
    have hσInj : Function.Injective σFun := by
      intro u v huv
      have hp := hpair (recOf u) (hrecMem u) (recOf v) (hrecMem v)
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hp
      have hwEq : (recOf u).2.1 = (recOf v).2.1 := congrArg Fin.val huv
      have hvEq : (recOf u).1 = (recOf v).1 := hp.1.1.resolve_left (not_not.mpr hwEq)
      exact Fin.ext (by rw [← hrecVal u, ← hrecVal v, hvEq])
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσInj)
    have hσApply (v : Fin n) : (σ v : ℕ) = (recOf v).2.1 := rfl
    have hstep (v : Fin n) :
        (σ (σ v) : ℕ) ≠ (v : ℕ) ∧ (recOf v).2.2.1 = (recOf (σ v)).2.2.1 ∧
          ((recOf v).2.2.2 = 0 ∨ (recOf (σ v)).2.2.2 < (recOf v).2.2.2) := by
      have hp := hpair (recOf v) (hrecMem v) (recOf (σ v)) (hrecMem (σ v))
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hp
      have hmatch : (recOf v).2.1 = (recOf (σ v)).1 := by rw [hrecVal (σ v), hσApply v]
      have hmid := hp.1.2.resolve_left (not_not.mpr hmatch)
      refine ⟨?_, hmid.1.2, hmid.2⟩
      rw [hσApply (σ v), ← hrecVal v]
      exact hmid.1.1
    have hreach : ∀ k : ℕ, ∀ v : Fin n, (recOf v).2.2.2 = k →
        ∃ m : ℕ, (recOf ((σ ^ m) v)).2.2.2 = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro v hv
        rcases (hstep v).2.2 with h0 | hlt'
        · exact ⟨0, by simpa using h0⟩
        · obtain ⟨m, hm⟩ := ih (recOf (σ v)).2.2.2 (hv ▸ hlt') (σ v) rfl
          refine ⟨m + 1, ?_⟩
          rwa [pow_succ, Equiv.Perm.mul_apply]
    have hroot : ∀ τ ∈ σ.cycleFactorsFinset, ∃ r ∈ τ.support, (recOf r).2.2.2 = 0 := by
      intro τ hτ
      obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1.nonempty_support
      obtain ⟨m, hm⟩ := hreach (recOf x).2.2.2 x rfl
      refine ⟨(σ ^ m) x, ?_, hm⟩
      have hz : (σ ^ (m : ℤ)) x ∈ (⟨τ, hτ⟩ : σ.cycleFactorsFinset).1.support ↔
          x ∈ (⟨τ, hτ⟩ : σ.cycleFactorsFinset).1.support :=
        Equiv.Perm.zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
      simpa only [zpow_natCast] using hz.mpr hx
    refine ⟨σ, fun v => ⟨?_, fun h2 => (hstep v).1 (congrArg Fin.val h2)⟩, ?_⟩
    · simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
        Fin.ext_iff, hσApply v]
      exact ⟨(hrecWlt v).2, hrecEdge v⟩
    · let f : σ.cycleFactorsFinset → Fin K := fun τ =>
        ⟨(recOf (Classical.choose (hroot τ.1 τ.2))).2.2.1,
          hclt _ (hrecMem (Classical.choose (hroot τ.1 τ.2)))⟩
      have hfInj : Function.Injective f := by
        rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ hfeq
        let r₁ := Classical.choose (hroot τ₁ hτ₁)
        let r₂ := Classical.choose (hroot τ₂ hτ₂)
        have hr₁ := Classical.choose_spec (hroot τ₁ hτ₁)
        have hr₂ := Classical.choose_spec (hroot τ₂ hτ₂)
        have hcEq : (recOf r₁).2.2.1 = (recOf r₂).2.2.1 := congrArg Fin.val hfeq
        have hp := hpair (recOf r₁) (hrecMem r₁) (recOf r₂) (hrecMem r₂)
        simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq] at hp
        have hrEq : r₁ = r₂ := by
          have hvEq : (recOf r₁).1 = (recOf r₂).1 := by
            rcases hp.2 with ((h | h) | h) | h
            · exact absurd hr₁.2 h
            · exact absurd hr₂.2 h
            · exact absurd hcEq h
            · exact h
          exact Fin.ext (by rw [← hrecVal r₁, ← hrecVal r₂, hvEq])
        apply Subtype.ext
        exact (Equiv.Perm.cycle_is_cycleOf hr₁.1 hτ₁).trans
          ((congrArg σ.cycleOf hrEq).trans (Equiv.Perm.cycle_is_cycleOf hr₂.1 hτ₂).symm)
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hfInj

/-- **Completeness.** A well-formed, feasible instance has a list `R` of `n` vertex records that
passes `check`, with every entry of every record below `n`, and `n ≤ 2 |E|`. -/
private theorem check_complete {i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance}
    (hw : WellFormed i) (hf : PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible i) :
    ∃ R : List VRec, check i R = true ∧ R.length = i.1 ∧ i.1 ≤ 2 * i.2.1.length ∧
      ∀ ρ ∈ R, ρ.1 < i.1 ∧ ρ.2.1 < i.1 ∧ ρ.2.2.1 < i.1 ∧ ρ.2.2.2 < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hwE, hK⟩ := hw
  obtain ⟨σ, hσ, hcard⟩ := hf
  dsimp only at hwE hK hσ hcard ⊢
  have hfix : ∀ v : Fin n, σ v ≠ v := fun v he => (hσ v).1.ne he.symm
  have hsupp : ∀ v : Fin n, v ∈ σ.support := fun v => Equiv.Perm.mem_support.mpr (hfix v)
  have hmemCyc : ∀ v : Fin n, σ.cycleOf v ∈ σ.cycleFactorsFinset := fun v =>
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (hsupp v)
  have hrootEx : ∀ τ ∈ σ.cycleFactorsFinset, ∃ x : Fin n, x ∈ τ.support := fun τ hτ =>
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1.nonempty_support
  let root (τ : σ.cycleFactorsFinset) : Fin n := Classical.choose (hrootEx τ.1 τ.2)
  have hrootMem (τ : σ.cycleFactorsFinset) : root τ ∈ τ.1.support :=
    Classical.choose_spec (hrootEx τ.1 τ.2)
  have hrootInj : Function.Injective root := by
    intro τ₁ τ₂ hEq
    apply Subtype.ext
    rw [Equiv.Perm.cycle_is_cycleOf (hrootMem τ₁) τ₁.2,
      Equiv.Perm.cycle_is_cycleOf (hrootMem τ₂) τ₂.2, hEq]
  have hcardN : σ.cycleFactorsFinset.card ≤ n := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective root hrootInj
  let enum : σ.cycleFactorsFinset ≃ Fin σ.cycleFactorsFinset.card :=
    σ.cycleFactorsFinset.equivFin
  let cycSub (v : Fin n) : σ.cycleFactorsFinset := ⟨σ.cycleOf v, hmemCyc v⟩
  let cFn (v : Fin n) : ℕ := (enum (cycSub v) : ℕ)
  have hsameRoot (v : Fin n) : σ.SameCycle v (root (cycSub v)) :=
    (Equiv.Perm.mem_support_cycleOf_iff' (hfix v)).mp (hrootMem (cycSub v))
  have hreachEx (v : Fin n) : ∃ m : ℕ, (σ ^ m) v = root (cycSub v) := by
    obtain ⟨m, -, hm⟩ := (hsameRoot v).exists_pow_eq_of_mem_support (hsupp v)
    exact ⟨m, hm⟩
  let dFn (v : Fin n) : ℕ := Nat.find (hreachEx v)
  have hdSpec (v : Fin n) : (σ ^ dFn v) v = root (cycSub v) := Nat.find_spec (hreachEx v)
  have hdLt (v : Fin n) : dFn v < n := by
    obtain ⟨m, hmLt, hmEq⟩ := (hsameRoot v).exists_pow_eq_of_mem_support (hsupp v)
    have hle : dFn v ≤ m := Nat.find_min' (hreachEx v) hmEq
    have hsuppLe : (σ.cycleOf v).support.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (σ.cycleOf v).support
    omega
  have hcStep (v : Fin n) : cycSub (σ v) = cycSub v :=
    Subtype.ext (Equiv.Perm.cycleOf_self_apply σ v)
  have hdZero (v : Fin n) : dFn v = 0 ↔ v = root (cycSub v) := by
    constructor
    · intro h0
      have hs := hdSpec v
      rw [h0, pow_zero, Equiv.Perm.one_apply] at hs
      exact hs
    · intro hv
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hreachEx v) (by simpa using hv))
  have hdStep (v : Fin n) (h0 : dFn v ≠ 0) : dFn (σ v) < dFn v := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hEq : (σ ^ m) (σ v) = root (cycSub (σ v)) := by
      rw [hcStep v, ← hdSpec v, hm, pow_succ, Equiv.Perm.mul_apply]
    have hle : dFn (σ v) ≤ m := Nat.find_min' (hreachEx (σ v)) hEq
    omega
  have hnE : n ≤ 2 * E.length := by
    have hsub : List.range n ⊆ E.map Prod.fst ++ E.map Prod.snd := by
      intro a ha
      have haLt : a < n := List.mem_range.mp ha
      have hadj := (hσ ⟨a, haLt⟩).1
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      rw [List.mem_append, List.mem_map, List.mem_map]
      rcases hadj.2 with he | he
      · exact Or.inl ⟨(a, (σ ⟨a, haLt⟩ : ℕ)), he, rfl⟩
      · exact Or.inr ⟨((σ ⟨a, haLt⟩ : ℕ), a), he, rfl⟩
    have hlen := (List.nodup_range.subperm hsub).length_le
    simp only [List.length_range, List.length_append, List.length_map] at hlen
    omega
  let R : List VRec := List.ofFn fun v : Fin n => ((v : ℕ), (σ v : ℕ), cFn v, dFn v)
  have hmemR : ∀ ρ ∈ R, ∃ v : Fin n, ρ = ((v : ℕ), (σ v : ℕ), cFn v, dFn v) := by
    intro ρ hρ
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
    exact ⟨v, rfl⟩
  refine ⟨R, ?_, by simp [R], hnE, fun ρ hρ => ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.length_ofFn, R]
    refine ⟨⟨⟨⟨⟨hK, trivial⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · cases n with
      | zero => left; rfl
      | succ m =>
        right
        rw [ascending_iff]
        refine ⟨by simp, ?_, ?_⟩
        · have hmap : (List.ofFn fun v : Fin (m + 1) => ((v : ℕ), (σ v : ℕ), cFn v, dFn v)).map
              (·.1) = List.range (m + 1) := by
            rw [List.map_ofFn]
            apply List.ext_getElem (by simp)
            intro j hj _
            simp only [Function.comp_def, List.getElem_ofFn, List.getElem_range]
          rw [hmap]
          exact List.pairwise_lt_range
        · intro ρ hρ
          obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
          exact v.2
    · intro ρ hρ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
      have hadj := (hσ v).1
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hadj.2 with he | he
      · exact ⟨((v : ℕ), (σ v : ℕ)), he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨((σ v : ℕ), (v : ℕ)), he, Or.inr ⟨rfl, rfl⟩⟩
    · intro ρ hρ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
      exact (enum (cycSub v)).2.trans_le hcard
    · intro ρ hρ ρ' hρ'
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hρ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ'
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases hEq : (σ u : ℕ) = (σ v : ℕ)
        · exact Or.inr (congrArg Fin.val (σ.injective (Fin.ext hEq)))
        · exact Or.inl hEq
      · by_cases hEq : (σ u : ℕ) = (v : ℕ)
        · have huv : σ u = v := Fin.ext hEq
          subst huv
          right
          refine ⟨⟨fun h2 => (hσ u).2 (Fin.ext h2), ?_⟩, ?_⟩
          · dsimp only [cFn]
            rw [hcStep u]
          · by_cases h0 : dFn u = 0
            · exact Or.inl h0
            · exact Or.inr (hdStep u h0)
        · exact Or.inl hEq
      · by_cases h0u : dFn u = 0
        · by_cases h0v : dFn v = 0
          · by_cases hc : cFn u = cFn v
            · right
              have hcyc : cycSub u = cycSub v := enum.injective (Fin.ext hc)
              have hu := (hdZero u).mp h0u
              have hv := (hdZero v).mp h0v
              rw [hu, hv, hcyc]
            · exact Or.inl (Or.inr hc)
          · exact Or.inl (Or.inl (Or.inr h0v))
        · exact Or.inl (Or.inl (Or.inl h0u))
  · obtain ⟨v, rfl⟩ := hmemR ρ hρ
    exact ⟨v.2, (σ v).2, (enum (cycSub v)).2.trans_le hcardN, hdLt v⟩

/-! ### The raw verifier -/

/-- Rewrite a raw instance `(n, E, K)` as the GRAPH COLORING instance `(n, E, n)`. -/
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- The raw edge `e` matches the endpoints `(v, w)` of record `ρ` in either orientation. -/
private def edgeMatchRaw (ρ e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame ρ)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame (afterFrame ρ)))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (firstFrame (afterFrame ρ))) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame ρ)))

/-- Some raw edge of `E` matches the endpoints `(v, w)` of record `ρ`. -/
private def hasEdgeRaw (E ρ : List Bool) : Bool :=
  anyF edgeMatchRaw ρ E

/-- The cycle label of record `ρ` lies below `K`. -/
private def cycleLtRaw (K ρ : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame (afterFrame ρ))) < decodeNat K)

/-- Raw consistency check of two vertex records `ρ` and `ρ'`. -/
private def pairOkRaw (ρ ρ' : List Bool) : Bool :=
  (!decide (decodeNat (firstFrame (afterFrame ρ)) = decodeNat (firstFrame (afterFrame ρ'))) ||
      decide (decodeNat (firstFrame ρ) = decodeNat (firstFrame ρ'))) &&
    (!decide (decodeNat (firstFrame (afterFrame ρ)) = decodeNat (firstFrame ρ')) ||
      (!decide (decodeNat (firstFrame (afterFrame ρ')) = decodeNat (firstFrame ρ)) &&
        decide (decodeNat (firstFrame (afterFrame (afterFrame ρ))) =
          decodeNat (firstFrame (afterFrame (afterFrame ρ')))) &&
        (decide (decodeNat (afterFrame (afterFrame (afterFrame ρ))) = decodeNat []) ||
          decide (decodeNat (afterFrame (afterFrame (afterFrame ρ'))) <
            decodeNat (afterFrame (afterFrame (afterFrame ρ))))))) &&
    (!decide (decodeNat (afterFrame (afterFrame (afterFrame ρ))) = decodeNat []) ||
      !decide (decodeNat (afterFrame (afterFrame (afterFrame ρ'))) = decodeNat []) ||
      !decide (decodeNat (firstFrame (afterFrame (afterFrame ρ))) =
        decodeNat (firstFrame (afterFrame (afterFrame ρ')))) ||
      decide (decodeNat (firstFrame ρ) = decodeNat (firstFrame ρ')))

/-- Every record in `rw` is consistent with `ρ`. -/
private def pairRowRaw (rw ρ : List Bool) : Bool :=
  allF pairOkRaw ρ rw

/-- Strict increase of the vertex fields of two raw records. -/
private def keyLtRaw (_c ρ ρ' : List Bool) : Bool :=
  decide (decodeNat (firstFrame ρ) < decodeNat (firstFrame ρ'))

/-- The sentinel record `(n, 0, 0, 0)` for a raw `n`. -/
private def sentinel (N : List Bool) : List Bool :=
  delimit N ++ [false, false]

/-- The raw check of an encoded instance `x` against encoded vertex records `rw`. -/
private def checkRaw (x rw : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    frameCountEq (firstFrame x) rw &&
    (rw.isEmpty || all2 keyLtRaw [] rw (afterFrame rw ++ delimit (sentinel (firstFrame x)))) &&
    allF hasEdgeRaw (firstFrame (afterFrame x)) rw &&
    allF cycleLtRaw (afterFrame (afterFrame x)) rw &&
    allF pairRowRaw rw rw

/-- **The verifier.** The instance and the record list decode, the first certificate part passes
the GRAPH COLORING verifier on `(n, E, n)`, and the record list passes `checkRaw`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) q.1).isSome &&
    (bitDecode (α := List VRec) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

/-! ### The raw check reads the decoded instance -/

private theorem decode_reduce {x : List Bool}
    {i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance} (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (i.1, i.2.1, i.1) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hN, hR⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hR
  simp only [reduce, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hN, hE, Option.map_some]

private theorem decode_vrec_fields {ρ : List Bool} {a : VRec} (h : bitDecode ρ = some a) :
    decodeNat (firstFrame ρ) = a.1 ∧
      decodeNat (firstFrame (afterFrame ρ)) = a.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame ρ))) = a.2.2.1 ∧
      decodeNat (afterFrame (afterFrame (afterFrame ρ))) = a.2.2.2 := by
  obtain ⟨v, w, c, d⟩ := a
  obtain ⟨hv, h₁⟩ := decode_pair_fields h
  obtain ⟨hw, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hc, hd⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj hv, Option.some.inj hw, Option.some.inj hc, Option.some.inj hd⟩

private theorem decode_shift {α : Type} [BitstringEncoding α] {x s : List Bool} {as : List α}
    {b : α} (hx : bitDecode (α := List α) x = some as) (hs : bitDecode (α := α) s = some b) :
    bitDecode (α := List α) (afterFrame x ++ delimit s) = some (as.tail ++ [b]) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hxe : x = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have he : afterFrame x ++ delimit s = ((bs.tail ++ [s]).map delimit).flatten := by
    subst hxe
    cases bs with
    | nil => simp
    | cons b₀ bs => simp [afterFrame_delimit]
  change (undelimitBlocks (afterFrame x ++ delimit s)).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  apply List.mapM_eq_some_iff_forall₂.mpr
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => exact List.Forall₂.cons hs List.Forall₂.nil
  | cons _ hrest => exact List.rel_append hrest (List.Forall₂.cons hs List.Forall₂.nil)

private theorem decode_sentinel (N : List Bool) :
    bitDecode (α := VRec) (sentinel N) = some (decodeNat N, 0, 0, 0) := by
  rw [sentinel, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  rfl

private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (hx : bitDecode (α := List α) x = some as) : x.isEmpty = as.isEmpty := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
  have hxe := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, hxe, ← List.length_eq_zero_iff,
    ← List.length_eq_zero_iff (l := as), hl]
  cases bs with
  | nil => simp
  | cons b bs => simp

private theorem hasEdgeRaw_eq {Ew ρ : List Bool} {E : List (ℕ × ℕ)} {a : VRec}
    (hE : bitDecode Ew = some E) (hρ : bitDecode ρ = some a) :
    hasEdgeRaw Ew ρ = hasEdge E a.1 a.2.1 := by
  obtain ⟨hv, hw, -, -⟩ := decode_vrec_fields hρ
  refine anyF_decode hE fun e p he => ?_
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [edgeMatchRaw, hv, hw, Option.some.inj he₁, Option.some.inj he₂]

private theorem pairOkRaw_eq {ρ ρ' : List Bool} {a b : VRec}
    (hρ : bitDecode ρ = some a) (hρ' : bitDecode ρ' = some b) :
    pairOkRaw ρ ρ' = pairOk a b := by
  obtain ⟨hv, hw, hc, hd⟩ := decode_vrec_fields hρ
  obtain ⟨hv', hw', hc', hd'⟩ := decode_vrec_fields hρ'
  simp only [pairOkRaw, pairOk, hv, hw, hc, hd, hv', hw', hc', hd']
  rfl

/-- On a decoded instance and vertex-record list, the raw check agrees with `check`. -/
private theorem checkRaw_eq {x rw : List Bool}
    {i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance} {R : List VRec}
    (hx : bitDecode x = some i) (hR : bitDecode rw = some R) :
    checkRaw x rw = check i R := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  have eN : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hsent : bitDecode (α := VRec) (sentinel (firstFrame x)) = some (n, 0, 0, 0) := by
    rw [decode_sentinel, eN]
  simp only [checkRaw, check, ascending, eK, frameCountEq_decode hR, eN, isEmpty_of_decode hR]
  rw [all2_decode hR (decode_shift hR hsent) (Q := fun a b => decide (a.1 < b.1)) fun ρ ρ' a b hρ
      hρ' => by
      simp only [keyLtRaw, (decode_vrec_fields hρ).1, (decode_vrec_fields hρ').1],
    allF_decode hR fun ρ a hρ => hasEdgeRaw_eq hE hρ,
    allF_decode hR (Q := fun a => decide (a.2.2.1 < K)) fun ρ a hρ => by
      simp only [cycleLtRaw, (decode_vrec_fields hρ).2.2.1, eK],
    allF_decode hR fun ρ a hρ => by
      simp only [pairRowRaw]
      exact allF_decode hR fun ρ' b hρ' => pairOkRaw_eq hρ hρ']
  rfl

/-! ### The verifier is polynomial-time -/

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem polyCheckRaw {X R : List Bool → List Bool} (hX : IsPolyTime X)
    (hR : IsPolyTime R) : IsPolyTime fun s => checkRaw (X s) (R s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hApp := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have hEdgeMatch : IsPolyTime fun s => edgeMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) ((hF.comp hA).comp hF)))
      (combine Bool.and (polyNatEq (hA.comp hF) ((hF.comp hA).comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hHasEdge : IsPolyTime fun s => hasEdgeRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hEdgeMatch hA hF
  have hCycleLt : IsPolyTime fun s => cycleLtRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (((hA.comp hA).comp hA).comp hF) hF
  have hv := hF.comp hF
  have hw := (hF.comp hA).comp hF
  have hc := ((hF.comp hA).comp hA).comp hF
  have hd := ((hF.comp hA).comp hA).comp hA
  have hv' := hA.comp hF
  have hw' := (hA.comp hA).comp hF
  have hc' := ((hA.comp hA).comp hA).comp hF
  have hd' := ((hA.comp hA).comp hA).comp hA
  have hPairOk : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.and
        (combine Bool.or (polyNotB (polyNatEq hw hw')) (polyNatEq hv hv'))
        (combine Bool.or (polyNotB (polyNatEq hw hv'))
          (combine Bool.and
            (combine Bool.and (polyNotB (polyNatEq hw' hv)) (polyNatEq hc hc'))
            (combine Bool.or (polyNatEq hd (polyConst [])) (polyNatLt hd' hd)))))
      (combine Bool.or
        (combine Bool.or
          (combine Bool.or (polyNotB (polyNatEq hd (polyConst [])))
            (polyNotB (polyNatEq hd' (polyConst []))))
          (polyNotB (polyNatEq hc hc')))
        (polyNatEq hv hv'))
  have hPairRow : IsPolyTime fun s => pairRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPairOk hA hF
  have hKeyLt : IsPolyTime fun s =>
      keyLtRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hSent : IsPolyTime fun s => delimit (sentinel (firstFrame (X s))) :=
    (hApp (hN.comp hD) (polyConst [false, false])).comp hD
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and (polyNatLt (polyConst []) hK) (polyFrameCountEq hN hR))
          (combine Bool.or (hR.comp polyIsEmpty)
            (polyAll2 hKeyLt (polyConst []) hR (hApp (hR.comp hA) hSent))))
        (polyAllF hHasEdge hE hR))
      (polyAllF hCycleLt hK hR))
    (polyAllF hPairRow hR hR)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hvrec : PolyDecodable VRec :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (hX.comp polyReduce)
    (hW.comp polyFirstFrame)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    ((polyDecodable_list hvrec) _ (hW.comp polyAfterFrame))) hgc)
    (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_reduce_le {x : List Bool}
    {i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance} (hx : bitDecode x = some i) :
    (reduce x).length ≤ 2 * x.length := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, r₂, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  simp only [reduce, firstFrame_delimit, afterFrame_delimit, List.length_append, length_delimit]
  omega

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) {B : ℕ}
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

private theorem length_encode_vrec_le (ρ : VRec) {M : ℕ} (h₁ : ρ.1 < M) (h₂ : ρ.2.1 < M)
    (h₃ : ρ.2.2.1 < M) (h₄ : ρ.2.2.2 < M) : (bitEncode ρ).length ≤ 7 * M + 3 := by
  have hs : ∀ a : ℕ, a < M → a.size ≤ M := fun a ha =>
    Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
  change (delimit (bitEncode ρ.1) ++ (delimit (bitEncode ρ.2.1) ++
    (delimit (bitEncode ρ.2.2.1) ++ bitEncode ρ.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := hs _ h₁
  have := hs _ h₂
  have := hs _ h₃
  have := hs _ h₄
  omega

private theorem length_certificate_le {x : List Bool}
    {i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance} (hx : bitDecode x = some i)
    {R : List VRec} (hRlen : R.length = i.1) (hnE : i.1 ≤ 2 * i.2.1.length)
    (hRlt : ∀ ρ ∈ R, ρ.1 < i.1 ∧ ρ.2.1 < i.1 ∧ ρ.2.2.1 < i.1 ∧ ρ.2.2.2 < i.1)
    {w₁ : List Bool}
    (hw₁ : w₁.length ≤ GraphColoring.Verification.witnessBound.eval (reduce x).length) :
    (delimit w₁ ++ bitEncode R).length ≤
      (Polynomial.C 180 * (Polynomial.X + 1) ^ 2).eval x.length := by
  obtain ⟨n, E, K⟩ := i
  dsimp only at hRlen hnE hRlt
  rw [GraphColoring.Verification.eval_witnessBound] at hw₁
  have hRed := length_reduce_le hx
  have hEx : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hRenc : (bitEncode R).length ≤ n * (14 * n + 7) := by
    have hb := length_encode_list_le R (B := 7 * n + 3) fun ρ hρ => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hRlt ρ hρ
      exact length_encode_vrec_le ρ h₁ h₂ h₃ h₄
    rw [hRlen] at hb
    exact hb.trans (Nat.mul_le_mul_left n (by omega))
  have hlen : (delimit w₁ ++ bitEncode R).length = 2 * w₁.length + 1 + (bitEncode R).length := by
    simp only [List.length_append, length_delimit]
  rw [hlen]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have hRedSq : ((reduce x).length + 1) ^ 2 ≤ (2 * x.length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- **PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP for undirected graphs with a bound `K` on
the number of parts.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem partitionIntoHamiltonianSubgraphsUndirectedBounded_mem_NP :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 180 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) x with
  | none =>
    simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, hx, verify]
  | some i =>
    simp only [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, hRc, hRlen, hnE, hRlt⟩ := check_complete hw hf
      have hgc : GraphColoring.graphColoringDec (reduce x) = true := by
        simp only [GraphColoring.graphColoringDec, decode_reduce hx, decide_eq_true_eq]
        exact ⟨hw.1, by simpa [GraphColoring.GraphColoringFeasible] using
          (GraphColoring.Graph (i.1, i.2.1, i.1)).colorable_of_fintype⟩
      obtain ⟨w₁, hw₁, hc₁⟩ :=
        (GraphColoring.Verification.graphColoringDec_iff (reduce x)).mp hgc
      refine ⟨delimit w₁ ++ bitEncode R, length_certificate_le hx hRlen hnE hRlt hw₁, ?_⟩
      have hd : bitDecode (bitEncode R) = some R := bitDecode_bitEncode R
      simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hd, Option.isSome_some, hc₁,
        Bool.true_and, checkRaw_eq hx hd]
      exact hRc
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, hx, Option.isSome_some, true_and] at hv
      obtain ⟨⟨hm, hgc⟩, hc⟩ := hv
      obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hm
      rw [checkRaw_eq hx hR] at hc
      refine check_sound ?_ hc
      cases hw₁ : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [GraphColoring.Verification.gcCheck, decode_reduce hx, hw₁] at hgc
      | some cs =>
        have hok : GraphColoring.Verification.ok i.1 i.1 i.2.1 cs = true := by
          simpa [GraphColoring.Verification.gcCheck, decode_reduce hx, hw₁] using hgc
        exact (GraphColoring.Verification.sound hok).1

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded

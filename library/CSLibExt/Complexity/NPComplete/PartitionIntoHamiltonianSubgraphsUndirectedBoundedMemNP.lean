/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBoundedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PARTITION INTO HAMILTONIAN SUBGRAPHS (undirected, at most K parts) belongs to NP

A certificate for an instance `(n, E, K)` is a list `R` of vertex records `(v, w, c, d)`.
In a passing list, the records describe a permutation `σ` of `Fin n` by giving the successor
`w = σ v` of each vertex `v`, a cycle label `c` and a rank `d`. The decoded check verifies that:

* `E` has no duplicate edges in either orientation, no loops and all endpoints below `n`,
  and `0 < K`;
* `R` has length `n` and its vertex fields list `0, …, n - 1` in order. The check constructs
  this range from the length of `R`, not from the binary input `n`;
* for each record `(v, w, c, d)`, the pair `(v, w)` is listed in `E` in either orientation, and
  `c < K`;
* for every pair of records `(v, w, c, d)` and `(v', w', c', d')`:
  - `w = w'` implies `v = v'` (injectivity, hence a permutation `σ` of `Fin n`);
  - `w = v'` implies `w' ≠ v` (no cycle of length two), `c = c'` (constant cycle label along `σ`),
    and either `d = 0` or `d' < d` (iterating `σ` from any vertex reaches a root with `d = 0`;
    accepted ranks need not equal exact distances to a root or stay below `n`);
  - `d = 0`, `d' = 0` and `c = c'` imply `v = v'` (at most one root per cycle label, hence at most
    `K` cycle factors).

Every vertex of a feasible instance is incident to an edge, so `n ≤ 2 |E|`. For a well-formed
feasible instance, `check_complete` numbers the cycles from zero and takes the distance to a
chosen root as the rank. The passing list it constructs has `n` records with all four fields
below `n` and uses at most `7 L²` bits, where `L` is the canonical instance encoding length.

`mem_NP_of_polyRaw` handles decoding and lifts the polynomial-time check to bit strings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

/-- A vertex record `(v, w, c, d)`: vertex `v`, image `w = σ v`, cycle label `c`, and a descent
rank `d` toward a root (`d = 0`) of its cycle (chosen as the exact distance to the root in
`check_complete`, though `check` enforces only strict descent `d' < d` when `d > 0`). -/
private abbrev VRec := ℕ × ℕ × ℕ × ℕ

/-- Consistency of two vertex records `ρ = (v, w, c, d)` and `ρ' = (v', w', c', d')`. -/
private def pairOk (ρ ρ' : VRec) : Bool :=
  (!decide (ρ.2.1 = ρ'.2.1) || decide (ρ.1 = ρ'.1)) &&
    (!decide (ρ.2.1 = ρ'.1) ||
      (!decide (ρ'.2.1 = ρ.1) && decide (ρ.2.2.1 = ρ'.2.2.1) &&
        (decide (ρ.2.2.2 = 0) || decide (ρ'.2.2.2 < ρ.2.2.2)))) &&
    (!decide (ρ.2.2.2 = 0) || !decide (ρ'.2.2.2 = 0) ||
      !decide (ρ.2.2.1 = ρ'.2.2.1) || decide (ρ.1 = ρ'.1))

/-- Check well-formedness of the decoded instance and the vertex records in order. -/
private def check (i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)
    (R : List VRec) : Bool :=
  @decide (WellFormed i) (by unfold WellFormed; infer_instance) &&
    decide (R.length = i.1) && decide (R.map Prod.fst = List.range R.length) &&
    R.all (fun ρ => decide ((ρ.1, ρ.2.1) ∈ i.2.1) || decide ((ρ.2.1, ρ.1) ∈ i.2.1)) &&
    R.all (fun ρ => decide (ρ.2.2.1 < i.2.2)) &&
    R.all (fun ρ => R.all (pairOk ρ))

private theorem polyCheck : PolyRaw (fun z :
    PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance × List VRec => check z.1 z.2) := by
  unfold check pairOk
  simp only [WellFormed, ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and, ne_eq,
    decide_not]
  fun_prop

/-- **Soundness.** If a list of vertex records passes `check`, the instance is well-formed and
feasible. -/
private theorem check_sound {i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance}
    {R : List VRec} (h : check i R = true) :
    WellFormed i ∧ PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hw, hRlen⟩, hmap⟩, hedge⟩, hclt⟩, hpair⟩ := h
  constructor
  · exact hw
  · have hcov : ∀ v : Fin n, ∃ ρ ∈ R, ρ.1 = (v : ℕ) := by
      intro v
      rw [← List.mem_map (f := Prod.fst), hmap, hRlen, List.mem_range]
      exact v.2
    let recOf (v : Fin n) : VRec := Classical.choose (hcov v)
    have hrecMem (v : Fin n) : recOf v ∈ R := (Classical.choose_spec (hcov v)).1
    have hrecVal (v : Fin n) : (recOf v).1 = (v : ℕ) := (Classical.choose_spec (hcov v)).2
    have hrecEdge (v : Fin n) :
        ((v : ℕ), (recOf v).2.1) ∈ E ∨ ((recOf v).2.1, (v : ℕ)) ∈ E := by
      simpa only [hrecVal v] using hedge (recOf v) (hrecMem v)
    have hrecWlt (v : Fin n) : (recOf v).2.1 < n ∧ (v : ℕ) ≠ (recOf v).2.1 := by
      rcases hrecEdge v with he | he
      · have hwf := hw.1.2 _ he
        exact ⟨hwf.2.1, hwf.2.2.1⟩
      · have hwf := hw.1.2 _ he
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
  obtain ⟨σ, hσ, hcard⟩ := hf
  dsimp only at hσ hcard ⊢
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
  refine ⟨R, ?_, by simp [R], hnE, fun ρ hρ => ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.length_ofFn, R]
    refine ⟨⟨⟨⟨⟨hw, trivial⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [List.map_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range]
      rfl
    · intro ρ hρ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
      have hadj := (hσ v).1
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      exact hadj.2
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
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
    exact ⟨v.2, (σ v).2, (enum (cycSub v)).2.trans_le hcardN, hdLt v⟩

/-! ### Membership in NP -/

/-- **PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP for undirected graphs with a bound `K` on
the number of parts.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem partitionIntoHamiltonianSubgraphsUndirectedBounded_mem_NP :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec ∈ Cslib.Complexity.NP := by
  have hcPair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hdPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hcPair) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hdPair) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat hcPair)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat hdPair)))
    (P := fun i => WellFormed i ∧ PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible i)
    ?_ polyCheck (fun _ _ h => check_sound h) (Polynomial.C 7 * Polynomial.X ^ 2) ?_
  · intro x
    cases h : bitDecode (α := PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) x <;>
      simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨R, hcheck, hlen, hnE, hlt⟩ := check_complete hw hf
    refine ⟨R, hcheck, ?_⟩
    -- In each constructed record, three fields are delimited and the last is not.
    have hR := PolyRaw.length_encode_list_le R (7 * (bitEncode i.1).length + 3) fun ρ hρ => by
      obtain ⟨hv, hw', hc, hd⟩ := hlt ρ hρ
      have := PolyRaw.length_encode_nat_mono hv.le
      have := PolyRaw.length_encode_nat_mono hw'.le
      have := PolyRaw.length_encode_nat_mono hc.le
      have := PolyRaw.length_encode_nat_mono hd.le
      simp only [PolyRaw.length_encode_prod]
      omega
    refine hR.trans ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sq,
      mul_left_comm]
    have := PolyRaw.length_le_encode_list i.2.1
    simp only [PolyRaw.length_encode_prod]
    exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded

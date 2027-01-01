/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianPathCubic.Internal.CubicDigraph
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.HamPathDetours
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Chain

/-!
# SAT reduces to HAMILTONIAN PATH on cubic graphs

The reduction proved here is derived here. Starting from MONOTONE 3-SAT
(`MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.monotoneThreeSat_npComplete`), each
nonempty 3-CNF formula is translated into a digraph `D` on `N` vertices with distinguished start
and end vertices `s ≠ t` in which every vertex other than `s` has in-degree `2` (and `s` has
in-degree `0`) and every vertex other than `t` has out-degree `2` (and `t` has out-degree `0`).
Each clause becomes a 6-vertex 3-way inclusive-OR gadget (`a_p → b_p`, `a_p → a_{p+1}`,
`b_{p+1} → b_p` mod 3) coupling its three literal arcs, and each variable gets a bidirectional row
of two-vertex segments joined between shared top vertices `s = top_0, ..., top_k = t`.

Each vertex `v` of `D` is then expanded into a 6-vertex cubic block
`entry(v) - m1(v) - {m2(v), m3(v)} - m4(v) - exit(v)` (a `K_4 - e` diamond between `entry(v)` and
`exit(v)`), with 4-vertex `K_4 - e` caps attached to `entry(s)` and `exit(t)` so that every vertex
has degree exactly `3`. The caps force one endpoint of any Hamiltonian path into each cap (the
path built from a directed Hamiltonian path starts at cap vertex `1` and ends at cap vertex `5`);
between the caps the path enters the blocks at `entry(s)` and leaves them at `exit(t)`, and each
diamond forces its block to be traversed consecutively. An empty MONOTONE 3-SAT formula maps to
`K_4`, and a malformed MONOTONE 3-SAT input maps to two disjoint copies of `K_4`.

Polynomial-time computability is proved from the `FrameLoop` and `UnaryRange` combinators and
the prefix-dropping lemma `polyDrop` without custom Turing machines.

For the underlying NP-hardness result:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 199, problem [GT39] HAMILTONIAN PATH, comment (not
read; unverified);
M. R. Garey, D. S. Johnson and R. E. Tarjan, *The planar Hamiltonian circuit problem is
NP-complete*, SIAM Journal on Computing 5 (1976), 704-714, doi:10.1137/0205049 (not read;
unverified);
ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_1100` (cubic),
problem Hamiltonian path (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic.Internal
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Logic.LegacyPL
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Bits := List Bool

private theorem dec_yesCubic : hamiltonianPathCubicDec (bitEncode yesCubic) = true := by
  have hwf : CubicWellFormed yesCubic := ⟨yesCubic_wellFormed, yesCubic_regular⟩
  simp [hamiltonianPathCubicDec, bitDecode_bitEncode, hwf, yesCubic_feasible]

private theorem dec_noCubic : hamiltonianPathCubicDec (bitEncode noCubic) = false := by
  simp [hamiltonianPathCubicDec, bitDecode_bitEncode, noCubic_infeasible]

/-! ### Correctness of the 3-CNF-to-digraph construction -/

private theorem flatten_triples_length {φ : CNF} (h3 : ∀ c ∈ φ, c.length = 3) :
    φ.flatten.length = 3 * φ.length := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h3 c List.mem_cons_self, ih (fun d hd => h3 d (List.mem_cons_of_mem _ hd))]
    omega

private theorem satisfies_iff_flatten {φ : CNF} (h3 : ∀ c ∈ φ, c.length = 3) (val : ℕ → Bool) :
    CNF.Satisfies val φ ↔
      ∀ j < φ.length,
        ∃ p < 3, val (litVar φ.flatten (3 * j + p)) = litPol φ.flatten (3 * j + p) := by
  induction φ with
  | nil => simp
  | cons c φ ih =>
    have hc3 : c.length = 3 := h3 c List.mem_cons_self
    have hφ3 : ∀ d ∈ φ, d.length = 3 := fun d hd => h3 d (List.mem_cons_of_mem _ hd)
    rw [CNF.satisfies_cons, ih hφ3]
    have hclause : CNFClause.Satisfies val c ↔
        ∃ p < 3, val (litVar (c ++ φ.flatten) p) = litPol (c ++ φ.flatten) p := by
      rw [CNFClause.satisfies_def]
      constructor
      · rintro ⟨l, hl, hvl⟩
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
        refine ⟨p, hc3 ▸ hp, ?_⟩
        have hlt : p < (c ++ φ.flatten).length := by simp; omega
        simp only [litVar, litPol, List.getD_eq_getElem _ _ hlt, List.getElem_append_left hp]
        exact hvl
      · rintro ⟨p, hp, hvp⟩
        have hpc : p < c.length := hc3.symm ▸ hp
        have hlt : p < (c ++ φ.flatten).length := by simp; omega
        refine ⟨c[p], List.getElem_mem hpc, ?_⟩
        simp only [litVar, litPol, List.getD_eq_getElem _ _ hlt,
          List.getElem_append_left hpc] at hvp
        exact hvp
    have hshift (j p : ℕ) (hj : j < φ.length) (hp : p < 3) :
        (c ++ φ.flatten).getD (3 * (j + 1) + p) (0, false) =
          φ.flatten.getD (3 * j + p) (0, false) := by
      have hlen := flatten_triples_length hφ3
      have h1 : 3 * (j + 1) + p < (c ++ φ.flatten).length := by
        simp only [List.length_append, hc3, hlen]; omega
      have h2 : 3 * j + p < φ.flatten.length := by omega
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2,
        List.getElem_append_right (by omega)]
      congr 1; omega
    constructor
    · rintro ⟨hc, hφ⟩ j hj
      cases j with
      | zero => simpa [List.flatten_cons] using hclause.mp hc
      | succ j =>
        have hj' : j < φ.length := by simpa using hj
        obtain ⟨p, hp, hvp⟩ := hφ j hj'
        refine ⟨p, hp, ?_⟩
        simp only [List.flatten_cons, litVar, litPol, hshift j p hj' hp]
        exact hvp
    · intro hall
      refine ⟨hclause.mpr (by simpa [List.flatten_cons] using hall 0 (by simp)), fun j hj => ?_⟩
      obtain ⟨p, hp, hvp⟩ := hall (j + 1) (by simpa using hj)
      refine ⟨p, hp, ?_⟩
      simp only [List.flatten_cons, litVar, litPol, hshift j p hj hp] at hvp
      exact hvp

/-! #### Forward direction: satisfying assignment to directed Hamiltonian path -/

private def satLit (val : ℕ → Bool) (L : List (ℕ × Bool)) (r : ℕ) : Bool :=
  decide (val (litVar L r) = litPol L r)

private def orDetour (val : ℕ → Bool) (L : List (ℕ × Bool)) (r : ℕ) : List ℕ :=
  let j := r / 3
  let r1 := 3 * j + (r % 3 + 1) % 3
  let r2 := 3 * j + (r % 3 + 2) % 3
  if satLit val L r1 then [aV r, bV r]
  else if satLit val L r2 then [aV r, aV r1, bV r1, bV r]
  else [aV r, aV r1, aV r2, bV r2, bV r1, bV r]

private def segPath (val : ℕ → Bool) (L : List (ℕ × Bool)) (dir : Bool) (r : ℕ) : List ℕ :=
  if dir then [lV r] ++ (if litPol L r then orDetour val L r else []) ++ [rV r]
  else [rV r] ++ (if litPol L r then [] else orDetour val L r) ++ [lV r]

private def varOccs (L : List (ℕ × Bool)) (i : ℕ) : List ℕ :=
  (List.range L.length).filter fun r => decide (varIdx L (firstOcc L r) = i)

private def diamondPath (val : ℕ → Bool) (L : List (ℕ × Bool)) (i : ℕ) : List ℕ :=
  let os := varOccs L i
  let dir := val (litVar L (os.headD 0))
  topV L.length i :: (if dir then os else os.reverse).flatMap (segPath val L dir)

private def fullPath (val : ℕ → Bool) (L : List (ℕ × Bool)) : List ℕ :=
  (List.range (numVars L)).flatMap (diamondPath val L) ++ [topV L.length (numVars L)]

private theorem varOccs_spec {L : List (ℕ × Bool)} {i : ℕ} (hi : i < numVars L) :
    ∃ f l, f < L.length ∧ l < L.length ∧ isFirst L f = true ∧ varIdx L f = i ∧
      firstOcc L l = f ∧ nextOcc L l = L.length ∧
      (varOccs L i).head? = some f ∧ (varOccs L i).getLast? = some l ∧
      (varOccs L i).IsChain (fun a b => nextOcc L a = b) := by
  obtain ⟨f, hf, hff, hfi⟩ := varIdx_surj L L.length i hi
  obtain ⟨l, hl, hlf, hln⟩ := exists_lastOcc hf hff
  have hmem (r : ℕ) : r ∈ varOccs L i ↔ r < L.length ∧ firstOcc L r = f := by
    simp only [varOccs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hr, hvi⟩
      exact ⟨hr, varIdx_inj (firstOcc_spec L r).2.2.1 hff (hvi.trans hfi.symm)⟩
    · rintro ⟨hr, hfr⟩
      exact ⟨hr, hfr ▸ hfi⟩
  have hne : varOccs L i ≠ [] :=
    List.ne_nil_of_mem ((hmem f).mpr ⟨hf, firstOcc_eq_self_iff.mpr hff⟩)
  have hsorted : (varOccs L i).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hhead : (varOccs L i).head? = some f := by
    obtain ⟨h0, rest, heq⟩ := List.exists_cons_of_ne_nil hne
    rw [heq, List.head?_cons]
    have hh_mem : h0 ∈ varOccs L i := by simp [heq]
    obtain ⟨hh_lt, hh_f⟩ := (hmem h0).mp hh_mem
    have hf_le : f ≤ h0 := hh_f ▸ (firstOcc_spec L h0).1
    have hf_mem : f ∈ h0 :: rest := heq ▸ (hmem f).mpr ⟨hf, firstOcc_eq_self_iff.mpr hff⟩
    rcases List.mem_cons.mp hf_mem with rfl | hf_rest
    · rfl
    · have hlt := (List.pairwise_cons.mp (heq ▸ hsorted)).1 f hf_rest
      omega
  have hlast : (varOccs L i).getLast? = some l := by
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    let g := (varOccs L i).getLast hne
    obtain ⟨hg_lt, hg_f⟩ := (hmem g).mp (List.getLast_mem hne)
    have hl_mem : l ∈ varOccs L i := (hmem l).mpr ⟨hl, hlf⟩
    obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem hl_mem
    have hg_eq : g = (varOccs L i)[(varOccs L i).length - 1]'(by omega) :=
      List.getLast_eq_getElem hne
    have hle : l ≤ g := by
      by_cases hjl' : j = (varOccs L i).length - 1
      · subst hjl'; rw [← hg_eq] at hjl; omega
      · have := List.pairwise_iff_getElem.mp hsorted j ((varOccs L i).length - 1) hj
          (by omega) (by omega)
        rw [hjl, ← hg_eq] at this; omega
    have hge : g ≤ l := by
      by_contra hgt
      have hveq : litVar L l = litVar L g := by
        have h1 := (firstOcc_spec L l).2.1
        have h2 := (firstOcc_spec L g).2.1
        rw [← h1, hlf, ← hg_f, h2]
      exact (nextOcc_eq_length_iff hl).mp hln g (by omega) hg_lt hveq.symm
    exact le_antisymm hge hle
  have hchain : (varOccs L i).IsChain (fun a b => nextOcc L a = b) := by
    rw [List.isChain_iff_getElem]
    intro j hj
    let a := (varOccs L i)[j]'(Nat.lt_of_succ_lt hj)
    let b := (varOccs L i)[j + 1]'hj
    have ha : a < L.length ∧ firstOcc L a = f := (hmem a).mp (List.getElem_mem _)
    have hb : b < L.length ∧ firstOcc L b = f := (hmem b).mp (List.getElem_mem _)
    have hab : a < b := List.pairwise_iff_getElem.mp hsorted j (j + 1)
      (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self j)
    have hveq : litVar L a = litVar L b := by
      have h1 := (firstOcc_spec L a).2.1
      have h2 := (firstOcc_spec L b).2.1
      rw [← h1, ha.2, ← hb.2, h2]
    obtain ⟨hgt, hle, hgap, hhit⟩ := nextOcc_spec ha.1
    rcases Nat.lt_trichotomy (nextOcc L a) b with hlt | heq | hgt'
    · exfalso
      have hn_lt : nextOcc L a < L.length := hlt.trans hb.1
      have hn_mem : nextOcc L a ∈ varOccs L i :=
        (hmem _).mpr ⟨hn_lt, (firstOcc_congr (hhit hn_lt)).trans ha.2⟩
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hn_mem
      have hjk : j < k := by
        by_contra hle'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle') with hlt' | rfl
        · have := List.pairwise_iff_getElem.mp hsorted k j hk (Nat.lt_of_succ_lt hj) hlt'
          rw [hkeq] at this; change nextOcc L a < a at this; omega
        · change a = nextOcc L a at hkeq; omega
      have hkj1 : k < j + 1 := by
        by_contra hle'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle') with hlt' | rfl
        · have := List.pairwise_iff_getElem.mp hsorted (j + 1) k hj hk hlt'
          rw [hkeq] at this; change b < nextOcc L a at this; omega
        · change b = nextOcc L a at hkeq; omega
      omega
    · exact heq
    · exact (hgap b hab hgt' hveq.symm).elim
  exact ⟨f, l, hf, hl, hff, hfi, hlf, hln, hhead, hlast, hchain⟩

private theorem orDetour_chain {val : ℕ → Bool} {L : List (ℕ × Bool)} {r : ℕ}
    (hdiv : L.length % 3 = 0) (hr : r < L.length) :
    (orDetour val L r).IsChain (Path.arc (digraphN L) (digraphArcs L)) ∧
      (orDetour val L r).head? = some (aV r) ∧ (orDetour val L r).getLast? = some (bV r) := by
  let j := r / 3
  have hj : j < L.length / 3 := by omega
  let r1 := 3 * j + (r % 3 + 1) % 3
  let r2 := 3 * j + (r % 3 + 2) % 3
  have harc {x y : ℕ} (h : (x, y) ∈ clauseArcs j) :
      Path.arc (digraphN L) (digraphArcs L) x y := by
    refine ⟨mem_digraphArcs.mpr (.inl ⟨j, hj, h⟩), ?_, ?_⟩ <;>
    · simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h
      unfold digraphN; omega
  have ha_b (q : ℕ) (hq : q = 3 * j ∨ q = 3 * j + 1 ∨ q = 3 * j + 2) :
      (aV q, bV q) ∈ clauseArcs j := by
    rcases hq with rfl | rfl | rfl <;> simp [clauseArcs]
  have ha_a (q q' : ℕ) (h : (q = 3 * j ∧ q' = 3 * j + 1) ∨
      (q = 3 * j + 1 ∧ q' = 3 * j + 2) ∨ (q = 3 * j + 2 ∧ q' = 3 * j)) :
      (aV q, aV q') ∈ clauseArcs j := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [clauseArcs]
  have hb_b (q' q : ℕ) (h : (q = 3 * j ∧ q' = 3 * j + 1) ∨
      (q = 3 * j + 1 ∧ q' = 3 * j + 2) ∨ (q = 3 * j + 2 ∧ q' = 3 * j)) :
      (bV q', bV q) ∈ clauseArcs j := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [clauseArcs]
  have h1 : (r = 3 * j ∧ r1 = 3 * j + 1 ∧ r2 = 3 * j + 2) ∨
      (r = 3 * j + 1 ∧ r1 = 3 * j + 2 ∧ r2 = 3 * j) ∨
      (r = 3 * j + 2 ∧ r1 = 3 * j ∧ r2 = 3 * j + 1) := by
    dsimp only [r1, r2, j]; omega
  unfold orDetour
  dsimp only
  change (if satLit val L r1 then [aV r, bV r]
      else if satLit val L r2 then [aV r, aV r1, bV r1, bV r]
      else [aV r, aV r1, aV r2, bV r2, bV r1, bV r]).IsChain _ ∧ _
  split
  · refine ⟨List.isChain_pair.mpr (harc (ha_b r (by omega))), rfl, rfl⟩
  · split
    · refine ⟨?_, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨harc (ha_a r r1 (by omega)), harc (ha_b r1 (by omega)),
        harc (hb_b r1 r (by omega))⟩
    · refine ⟨?_, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨harc (ha_a r r1 (by omega)), harc (ha_a r1 r2 (by omega)),
        harc (ha_b r2 (by omega)), harc (hb_b r2 r1 (by omega)), harc (hb_b r1 r (by omega))⟩

private theorem segPath_chain {val : ℕ → Bool} {L : List (ℕ × Bool)} {dir : Bool} {r : ℕ}
    (hdiv : L.length % 3 = 0) (hr : r < L.length) :
    (segPath val L dir r).IsChain (Path.arc (digraphN L) (digraphArcs L)) ∧
      (segPath val L dir r).head? = some (if dir then lV r else rV r) ∧
      (segPath val L dir r).getLast? = some (if dir then rV r else lV r) := by
  obtain ⟨hod_ch, hod_h, hod_l⟩ := orDetour_chain (val := val) hdiv hr
  have harc {x y : ℕ} (h : (x, y) ∈ litSegArcs L r) :
      Path.arc (digraphN L) (digraphArcs L) x y := by
    refine ⟨mem_digraphArcs.mpr (.inr (.inl ⟨r, hr, h⟩)), ?_, ?_⟩ <;>
    · unfold litSegArcs at h; split at h <;>
      · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h
        unfold digraphN; omega
  cases dir <;> cases hpol : litPol L r
  · -- `dir = false, litPol = false`: `rV r :: orDetour ++ [lV r]`
    have hne : orDetour val L r ≠ [] := by intro h; simp [h] at hod_h
    refine ⟨?_, by simp [segPath, hpol],
      by
        unfold segPath
        simp only [Bool.false_eq_true, ↓reduceIte, hpol,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]⟩
    simp only [segPath, Bool.false_eq_true, ↓reduceIte, hpol]
    apply List.IsChain.append
    · apply List.IsChain.append (List.isChain_singleton _) hod_ch
      intro a ha b hb
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj (hb.symm.trans hod_h)
      exact harc (by simp [litSegArcs, hpol])
    · exact List.isChain_singleton _
    · intro a ha b hb
      rw [List.getLast?_append_of_ne_nil _ hne] at ha
      obtain rfl := Option.some.inj (ha.symm.trans hod_l)
      obtain rfl := Option.some.inj hb
      exact harc (by simp [litSegArcs, hpol])
  · -- `dir = false, litPol = true`: `[rV r, lV r]`
    simp only [segPath, Bool.false_eq_true, ↓reduceIte, hpol, List.append_nil, List.cons_append,
      List.nil_append, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, and_true]
    exact List.isChain_pair.mpr (harc (by simp [litSegArcs, hpol]))
  · -- `dir = true, litPol = false`: `[lV r, rV r]`
    simp only [segPath, ↓reduceIte, hpol, Bool.false_eq_true, List.append_nil, List.cons_append,
      List.nil_append, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, and_true]
    exact List.isChain_pair.mpr (harc (by simp [litSegArcs, hpol]))
  · -- `dir = true, litPol = true`: `lV r :: orDetour ++ [rV r]`
    have hne : orDetour val L r ≠ [] := by intro h; simp [h] at hod_h
    refine ⟨?_, by simp [segPath, hpol],
      by
        unfold segPath
        simp only [↓reduceIte, hpol,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]⟩
    simp only [segPath, ↓reduceIte, hpol]
    apply List.IsChain.append
    · apply List.IsChain.append (List.isChain_singleton _) hod_ch
      intro a ha b hb
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj (hb.symm.trans hod_h)
      exact harc (by simp [litSegArcs, hpol])
    · exact List.isChain_singleton _
    · intro a ha b hb
      rw [List.getLast?_append_of_ne_nil _ hne] at ha
      obtain rfl := Option.some.inj (ha.symm.trans hod_l)
      obtain rfl := Option.some.inj hb
      exact harc (by simp [litSegArcs, hpol])

private theorem flatMap_seg_chain {val : ℕ → Bool} {L : List (ℕ × Bool)} {dir : Bool}
    (hdiv : L.length % 3 = 0) :
    ∀ (os : List ℕ) (h0 : os ≠ []), (∀ r ∈ os, r < L.length) →
      os.IsChain (fun a b => if dir then nextOcc L a = b else nextOcc L b = a) →
      (os.flatMap (segPath val L dir)).IsChain (Path.arc (digraphN L) (digraphArcs L)) ∧
      (os.flatMap (segPath val L dir)).head? =
        some (if dir then lV (os.head h0) else rV (os.head h0)) ∧
      (os.flatMap (segPath val L dir)).getLast? =
        some (if dir then rV (os.getLast h0) else lV (os.getLast h0))
  | [], h0, _, _ => (h0 rfl).elim
  | [r], _, hb, _ => by
    simpa using segPath_chain (val := val) (dir := dir) hdiv (hb r List.mem_cons_self)
  | r :: r' :: os, _, hb, hch => by
    obtain ⟨hrr', htail⟩ := List.isChain_cons_cons.mp hch
    have hr := hb r List.mem_cons_self
    have hr' := hb r' (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hs_ch, hs_h, hs_l⟩ := segPath_chain (val := val) (dir := dir) hdiv hr
    obtain ⟨ht_ch, ht_h, ht_l⟩ := flatMap_seg_chain hdiv (r' :: os) (List.cons_ne_nil _ _)
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) htail
    have hs_ne : segPath val L dir r ≠ [] := by intro h; simp [h] at hs_h
    have ht_ne : (r' :: os).flatMap (segPath val L dir) ≠ [] := by
      intro h; rw [h] at ht_h; simp at ht_h
    rw [List.flatMap_cons]
    refine ⟨List.IsChain.append hs_ch ht_ch fun a ha b hb' => ?_,
      by rw [List.head?_append_of_ne_nil _ hs_ne]; exact hs_h,
      by rw [List.getLast?_append_of_ne_nil _ ht_ne]; exact ht_l⟩
    obtain rfl := Option.some.inj (ha.symm.trans hs_l)
    obtain rfl := Option.some.inj (hb'.symm.trans ht_h)
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte, List.head_cons] at hrr' ⊢
      refine ⟨mem_digraphArcs.mpr (.inr (.inr ⟨r', hr', ?_⟩)),
        by unfold lV digraphN; omega, by unfold rV digraphN; omega⟩
      simp [litLinkArcs, hrr', hr]
    · simp only [↓reduceIte, List.head_cons] at hrr' ⊢
      refine ⟨mem_digraphArcs.mpr (.inr (.inr ⟨r, hr, ?_⟩)),
        by unfold rV digraphN; omega, by unfold lV digraphN; omega⟩
      simp [litLinkArcs, hrr', hr']

private theorem digraph_forward {L : List (ℕ × Bool)} {val : ℕ → Bool}
    (hM : 0 < L.length) (hdiv : L.length % 3 = 0)
    (hsat : ∀ j < L.length / 3, ∃ p < 3, val (litVar L (3 * j + p)) = litPol L (3 * j + p)) :
    ∃ p, IsHamPath (digraphN L) (digraphArcs L) (digraphS L) (digraphT L) p := by
  let q := fullPath val L
  have hkpos := numVars_pos hM
  -- Membership of every vertex `< digraphN L` in `q`.
  have hmem (v : ℕ) (hv : v < digraphN L) : v ∈ q := by
    by_cases hv4 : v < 4 * L.length
    · obtain ⟨r, hr, hrem⟩ : ∃ r < L.length, v = aV r ∨ v = bV r ∨ v = lV r ∨ v = rV r :=
        ⟨v / 4, by omega, by simp only [aV, bV, lV, rV]; omega⟩
      have mem_seg (r' : ℕ) (hr' : r' < L.length) :
          ∃ i < numVars L, ∃ dir, dir = val (litVar L r') ∧
            ∀ x ∈ segPath val L dir r', x ∈ q := by
        let i := varIdx L (firstOcc L r')
        have hi : i < numVars L :=
          varIdx_lt_of_isFirst (Nat.lt_of_le_of_lt (firstOcc_spec L r').1 hr')
            (firstOcc_spec L r').2.2.1
        obtain ⟨f, l, hf, hl, hff, hfi, _, _, hoh, _, _⟩ := varOccs_spec hi
        have hf_eq : firstOcc L r' = f := varIdx_inj (firstOcc_spec L r').2.2.1 hff hfi.symm
        have hdir : val (litVar L ((varOccs L i).headD 0)) = val (litVar L r') := by
          have : (varOccs L i).headD 0 = f := by cases h : varOccs L i <;> simp_all
          rw [this, ← hf_eq, (firstOcc_spec L r').2.1]
        have hr'_in : r' ∈ varOccs L i :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hr', by simp [i]⟩
        refine ⟨i, hi, val (litVar L r'), rfl, fun x hx => ?_⟩
        simp only [q, fullPath, List.mem_append, List.mem_flatMap, List.mem_range]
        left
        refine ⟨i, hi, ?_⟩
        simp only [diamondPath, hdir, List.mem_cons, List.mem_flatMap]
        right
        split <;> exact ⟨r', by simpa using hr'_in, hx⟩
      rcases hrem with rfl | rfl | rfl | rfl
      · -- `aV r`: find the active literal `r*` in clause `r / 3` covering `r`.
        let j := r / 3
        have hj : j < L.length / 3 := by omega
        obtain ⟨p0, hp0, hsat0⟩ := hsat j hj
        let r0 := 3 * j + r % 3
        let rm1 := 3 * j + (r % 3 + 2) % 3
        let rm2 := 3 * j + (r % 3 + 1) % 3
        have hr0 : r0 = r := by dsimp only [r0, j]; omega
        by_cases hs0 : satLit val L r = true
        · obtain ⟨_, _, dir, rfl, hsub⟩ := mem_seg r hr
          apply hsub
          have hpol : litPol L r = val (litVar L r) := by simpa [satLit, eq_comm] using hs0
          cases hd : val (litVar L r) <;>
          · simp only [segPath, hd, hpol, ↓reduceIte, Bool.false_eq_true, List.mem_append]
            left; right; unfold orDetour; dsimp only; split <;> [simp; (split <;> simp)]
        · by_cases hs1 : satLit val L rm1 = true
          · obtain ⟨_, _, dir, rfl, hsub⟩ := mem_seg rm1 (by dsimp only [rm1, j]; omega)
            apply hsub
            have hpol : litPol L rm1 = val (litVar L rm1) := by simpa [satLit, eq_comm] using hs1
            have h1eq : 3 * (rm1 / 3) + (rm1 % 3 + 1) % 3 = r := by dsimp only [rm1, j]; omega
            cases hd : val (litVar L rm1) <;>
            · simp only [segPath, hd, hpol, ↓reduceIte, Bool.false_eq_true, List.mem_append]
              left; right; unfold orDetour; dsimp only; rw [h1eq, Bool.eq_false_iff.mpr hs0]
              simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
          · have hs2 : satLit val L rm2 = true := by
              have hcases : 3 * j + p0 = r ∨ 3 * j + p0 = rm1 ∨ 3 * j + p0 = rm2 := by
                dsimp only [rm1, rm2, j]; omega
              rcases hcases with h | h | h
              · exact (hs0 (by simp [satLit, ← h, hsat0])).elim
              · exact (hs1 (by simp [satLit, ← h, hsat0])).elim
              · simp [satLit, ← h, hsat0]
            obtain ⟨_, _, dir, rfl, hsub⟩ := mem_seg rm2 (by dsimp only [rm2, j]; omega)
            apply hsub
            have hpol : litPol L rm2 = val (litVar L rm2) := by simpa [satLit, eq_comm] using hs2
            have h1eq : 3 * (rm2 / 3) + (rm2 % 3 + 1) % 3 = rm1 := by
              dsimp only [rm1, rm2, j]; omega
            have h2eq : 3 * (rm2 / 3) + (rm2 % 3 + 2) % 3 = r := by dsimp only [rm2, j]; omega
            cases hd : val (litVar L rm2) <;>
            · simp only [segPath, hd, hpol, ↓reduceIte, Bool.false_eq_true, List.mem_append]
              left; right; unfold orDetour; dsimp only
              rw [h1eq, h2eq, Bool.eq_false_iff.mpr hs1, Bool.eq_false_iff.mpr hs0]
              simp
      · -- `bV r`: identical argument.
        let j := r / 3
        have hj : j < L.length / 3 := by omega
        obtain ⟨p0, hp0, hsat0⟩ := hsat j hj
        let rm1 := 3 * j + (r % 3 + 2) % 3
        let rm2 := 3 * j + (r % 3 + 1) % 3
        by_cases hs0 : satLit val L r = true
        · obtain ⟨_, _, dir, rfl, hsub⟩ := mem_seg r hr
          apply hsub
          have hpol : litPol L r = val (litVar L r) := by simpa [satLit, eq_comm] using hs0
          cases hd : val (litVar L r) <;>
          · simp only [segPath, hd, hpol, ↓reduceIte, Bool.false_eq_true, List.mem_append]
            left; right; unfold orDetour; dsimp only; split <;> [simp; (split <;> simp)]
        · by_cases hs1 : satLit val L rm1 = true
          · obtain ⟨_, _, dir, rfl, hsub⟩ := mem_seg rm1 (by dsimp only [rm1, j]; omega)
            apply hsub
            have hpol : litPol L rm1 = val (litVar L rm1) := by simpa [satLit, eq_comm] using hs1
            have h1eq : 3 * (rm1 / 3) + (rm1 % 3 + 1) % 3 = r := by dsimp only [rm1, j]; omega
            cases hd : val (litVar L rm1) <;>
            · simp only [segPath, hd, hpol, ↓reduceIte, Bool.false_eq_true, List.mem_append]
              left; right; unfold orDetour; dsimp only; rw [h1eq, Bool.eq_false_iff.mpr hs0]
              simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
          · have hs2 : satLit val L rm2 = true := by
              have hcases : 3 * j + p0 = r ∨ 3 * j + p0 = rm1 ∨ 3 * j + p0 = rm2 := by
                dsimp only [rm1, rm2, j]; omega
              rcases hcases with h | h | h
              · exact (hs0 (by simp [satLit, ← h, hsat0])).elim
              · exact (hs1 (by simp [satLit, ← h, hsat0])).elim
              · simp [satLit, ← h, hsat0]
            obtain ⟨_, _, dir, rfl, hsub⟩ := mem_seg rm2 (by dsimp only [rm2, j]; omega)
            apply hsub
            have hpol : litPol L rm2 = val (litVar L rm2) := by simpa [satLit, eq_comm] using hs2
            have h1eq : 3 * (rm2 / 3) + (rm2 % 3 + 1) % 3 = rm1 := by
              dsimp only [rm1, rm2, j]; omega
            have h2eq : 3 * (rm2 / 3) + (rm2 % 3 + 2) % 3 = r := by dsimp only [rm2, j]; omega
            cases hd : val (litVar L rm2) <;>
            · simp only [segPath, hd, hpol, ↓reduceIte, Bool.false_eq_true, List.mem_append]
              left; right; unfold orDetour; dsimp only
              rw [h1eq, h2eq, Bool.eq_false_iff.mpr hs1, Bool.eq_false_iff.mpr hs0]
              simp
      · obtain ⟨_, _, dir, _, hsub⟩ := mem_seg r hr
        apply hsub; cases dir <;> simp [segPath]
      · obtain ⟨_, _, dir, _, hsub⟩ := mem_seg r hr
        apply hsub; cases dir <;> simp [segPath]
    · -- `v = topV M i` for `i ≤ numVars L`.
      let i := v - 4 * L.length
      have hveq : v = topV L.length i := by unfold topV; omega
      rw [hveq]
      by_cases hi : i < numVars L
      · simp only [q, fullPath, List.mem_append, List.mem_flatMap, List.mem_range]
        exact .inl ⟨i, hi, by simp [diamondPath]⟩
      · have hi_eq : i = numVars L := by unfold digraphN at hv; omega
        rw [hi_eq]; simp [q, fullPath]
  -- Length of `q` is `digraphN L`.
  have hlen : q.length = digraphN L := by
    have hseg_len (r : ℕ) (dir : Bool) (hdir : dir = val (litVar L r)) :
        (segPath val L dir r).length =
          2 + if satLit val L r then (orDetour val L r).length else 0 := by
      subst hdir
      cases hd : val (litVar L r) <;> cases hp : litPol L r
      · simp only [segPath, satLit, hd, hp, ↓reduceIte, Bool.false_eq_true, decide_true,
          List.length_append, List.length_cons, List.length_nil]; omega
      · simp [segPath, satLit, hd, hp]
      · simp [segPath, satLit, hd, hp]
      · simp only [segPath, satLit, hd, hp, ↓reduceIte, decide_true,
          List.length_append, List.length_cons, List.length_nil]; omega
    have hdp_len (i : ℕ) (hi : i < numVars L) :
        (diamondPath val L i).length = 1 +
          ((varOccs L i).map fun r =>
            2 + if satLit val L r then (orDetour val L r).length else 0).sum := by
      obtain ⟨f, _, hf, _, hff, hfi, _, _, hoh, _, _⟩ := varOccs_spec hi
      have hdir (r : ℕ) (hr : r ∈ varOccs L i) :
          val (litVar L ((varOccs L i).headD 0)) = val (litVar L r) := by
        have hh : (varOccs L i).headD 0 = f := by cases h : varOccs L i <;> simp_all
        have hvi : varIdx L (firstOcc L r) = i := by
          simp only [varOccs, List.mem_filter, decide_eq_true_eq] at hr; exact hr.2
        have hfr : firstOcc L r = f := varIdx_inj (firstOcc_spec L r).2.2.1 hff (hvi.trans hfi.symm)
        rw [hh, ← hfr, (firstOcc_spec L r).2.1]
      unfold diamondPath
      dsimp only
      rw [List.length_cons, Nat.add_comm 1]
      congr 1
      rw [List.length_flatMap]
      split
      · congr 1
        exact List.map_congr_left fun r hr => hseg_len r _ (hdir r hr)
      · rw [List.map_reverse, List.sum_reverse]
        congr 1
        exact List.map_congr_left fun r hr => hseg_len r _ (hdir r hr)
    -- Sum of `g r` over all `varOccs L i` equals sum of `g r` over `List.range L.length`.
    let g (r : ℕ) : ℕ := 2 + if satLit val L r then (orDetour val L r).length else 0
    have hpart : ((List.range (numVars L)).map fun i => ((varOccs L i).map g).sum).sum =
        ((List.range L.length).map g).sum := by
      have haux (l : List ℕ) (hb : ∀ r ∈ l, varIdx L (firstOcc L r) < numVars L) :
          ((List.range (numVars L)).map fun i =>
            ((l.filter fun r => decide (varIdx L (firstOcc L r) = i)).map g).sum).sum =
          (l.map g).sum := by
        induction l with
        | nil => simp
        | cons r rs ih =>
          have hri := hb r List.mem_cons_self
          have hrs := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
          rw [List.map_cons, List.sum_cons, ← hrs]
          have hsplit (n : ℕ) (hn : varIdx L (firstOcc L r) < n) :
              ((List.range n).map fun i =>
                (((r :: rs).filter fun x => decide (varIdx L (firstOcc L x) = i)).map g).sum).sum =
              g r + ((List.range n).map fun i =>
                ((rs.filter fun x => decide (varIdx L (firstOcc L x) = i)).map g).sum).sum := by
            induction n with
            | zero => omega
            | succ n ih' =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_append,
                List.sum_append, List.map_singleton, List.sum_singleton, List.map_singleton,
                List.sum_singleton, List.filter_cons]
              by_cases heq : varIdx L (firstOcc L r) = n
              · have hzero (k : ℕ) (hk : k ≤ n) :
                    ((List.range k).map fun i =>
                      (((r :: rs).filter fun x =>
                        decide (varIdx L (firstOcc L x) = i)).map g).sum).sum =
                    ((List.range k).map fun i =>
                      ((rs.filter fun x =>
                        decide (varIdx L (firstOcc L x) = i)).map g).sum).sum := by
                  congr 1
                  refine List.map_congr_left fun i hi => ?_
                  rw [List.mem_range] at hi
                  simp [show varIdx L (firstOcc L r) ≠ i by omega]
                rw [hzero n le_rfl]
                simp only [heq, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
                omega
              · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte]
                rw [ih' (by omega)]
                omega
          exact hsplit (numVars L) hri
      exact haux (List.range L.length) fun r hr => by
        rw [List.mem_range] at hr
        exact varIdx_lt_of_isFirst (Nat.lt_of_le_of_lt (firstOcc_spec L r).1 hr)
          (firstOcc_spec L r).2.2.1
    -- Sum of `g r` over each triple `3j, 3j+1, 3j+2` is `6 + 6 = 12`.
    have htriple (j : ℕ) (hj : j < L.length / 3) :
        g (3 * j) + g (3 * j + 1) + g (3 * j + 2) = 12 := by
      obtain ⟨p0, hp0, hsat0⟩ := hsat j hj
      have hne : satLit val L (3 * j) = true ∨ satLit val L (3 * j + 1) = true ∨
          satLit val L (3 * j + 2) = true := by
        have : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
        rcases this with rfl | rfl | rfl
        · left; simpa [satLit] using hsat0
        · right; left; simp [satLit, hsat0]
        · right; right; simp [satLit, hsat0]
      have h0 : (3 * j) / 3 = j ∧ (3 * j) % 3 = 0 := ⟨by omega, by omega⟩
      have h1 : (3 * j + 1) / 3 = j ∧ (3 * j + 1) % 3 = 1 := ⟨by omega, by omega⟩
      have h2 : (3 * j + 2) / 3 = j ∧ (3 * j + 2) % 3 = 2 := ⟨by omega, by omega⟩
      simp only [g, orDetour, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
      cases hs0 : satLit val L (3 * j) <;> cases hs1 : satLit val L (3 * j + 1) <;>
        cases hs2 : satLit val L (3 * j + 2) <;> simp_all
    have hsum_range (m : ℕ) (hm : 3 * m ≤ L.length) :
        ((List.range (3 * m)).map g).sum = 12 * m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hr3 : List.range (3 * (m + 1)) =
            List.range (3 * m) ++ [3 * m, 3 * m + 1, 3 * m + 2] := by
          rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega,
            List.range_succ, List.range_succ, List.range_succ]
          simp [List.append_assoc]
        rw [hr3, List.map_append, List.sum_append, ih (by omega)]
        have ht := htriple m (by omega)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    have hqlen : q.length =
        ((List.range (numVars L)).map fun i => (diamondPath val L i).length).sum + 1 := by
      simp [q, fullPath, List.length_flatMap]
    rw [hqlen]
    have hmap : ((List.range (numVars L)).map fun i => (diamondPath val L i).length).sum =
        numVars L + ((List.range (numVars L)).map fun i => ((varOccs L i).map g).sum).sum := by
      have hcongr : (List.range (numVars L)).map (fun i => (diamondPath val L i).length) =
          (List.range (numVars L)).map (fun i => 1 + ((varOccs L i).map g).sum) :=
        List.map_congr_left fun i hi => hdp_len i (List.mem_range.mp hi)
      rw [hcongr]
      have h1sum (is : List ℕ) : (is.map fun i => 1 + ((varOccs L i).map g).sum).sum =
          is.length + (is.map fun i => ((varOccs L i).map g).sum).sum := by
        induction is with
        | nil => simp
        | cons i is ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
          omega
      have h := h1sum (List.range (numVars L))
      rwa [List.length_range] at h
    rw [hmap, hpart]
    have hM3 : 3 * (L.length / 3) = L.length := by omega
    have hsr := hsum_range (L.length / 3) (by omega)
    rw [hM3] at hsr
    rw [hsr]
    unfold digraphN
    omega
  have hperm := ((List.nodup_range (n := digraphN L)).subperm (l₂ := q)
    (fun _ hv => hmem _ (List.mem_range.mp hv))).perm_of_length_le (by simp [hlen])
  -- Now verify `head?`, `getLast?`, and `IsChain`.
  have hdp_chain (i : ℕ) (hi : i < numVars L) :
      (diamondPath val L i).IsChain (Path.arc (digraphN L) (digraphArcs L)) ∧
      (diamondPath val L i).head? = some (topV L.length i) ∧
      ∃ z, (diamondPath val L i).getLast? = some z ∧
        Path.arc (digraphN L) (digraphArcs L) z (topV L.length (i + 1)) := by
    obtain ⟨f, l, hf, hl, hff, hfi, hlf, hln, hoh, hol, ho_ch⟩ := varOccs_spec hi
    have hne : varOccs L i ≠ [] := by intro h; simp [h] at hoh
    have hhb : ∀ r ∈ varOccs L i, r < L.length := fun r hr => by
      simp only [varOccs, List.mem_filter, List.mem_range] at hr; exact hr.1
    unfold diamondPath
    dsimp only
    cases hdir : val (litVar L ((varOccs L i).headD 0))
    · -- `dir = false`: traverse `(varOccs L i).reverse` from `l` to `f`.
      have hrev_ne : (varOccs L i).reverse ≠ [] := by simpa using hne
      have hrev_ch : (varOccs L i).reverse.IsChain (fun a b => nextOcc L b = a) :=
        List.isChain_reverse.mpr ho_ch
      obtain ⟨hf_ch, hf_h, hf_l⟩ := flatMap_seg_chain (val := val) (dir := false) hdiv
        (varOccs L i).reverse hrev_ne (fun r hr => hhb r (List.mem_reverse.mp hr))
        (by simpa using hrev_ch)
      have hhead_rev : (varOccs L i).reverse.head hrev_ne = l := by
        have := List.head?_reverse (l := varOccs L i)
        rw [hol, List.head?_eq_some_head hrev_ne] at this
        exact Option.some.inj this
      have hlast_rev : (varOccs L i).reverse.getLast hrev_ne = f := by
        have := List.getLast?_reverse (l := varOccs L i)
        rw [hoh, List.getLast?_eq_some_getLast hrev_ne] at this
        exact Option.some.inj this
      have hf_ne : (varOccs L i).reverse.flatMap (segPath val L false) ≠ [] := by
        intro h; simp [h] at hf_h
      refine ⟨?_, rfl, lV f, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply List.IsChain.append (l₁ := [topV L.length i]) (List.isChain_singleton _) hf_ch
        intro a ha b hb
        obtain rfl : a = topV L.length i := by simpa using ha.symm
        obtain rfl := Option.some.inj (hb.symm.trans hf_h)
        simp only [Bool.false_eq_true, ↓reduceIte, hhead_rev]
        refine ⟨mem_digraphArcs.mpr (.inr (.inr ⟨l, hl, ?_⟩)),
          by unfold topV digraphN; omega, by unfold rV digraphN; omega⟩
        simp [litLinkArcs, hln, hlf, hfi]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.getLast?_cons_of_ne_nil hf_ne]
        simpa [hlast_rev] using hf_l
      · refine ⟨mem_digraphArcs.mpr (.inr (.inr ⟨f, hf, ?_⟩)),
          by unfold lV digraphN; omega, by unfold topV digraphN; omega⟩
        simp [litLinkArcs, hff, hfi]
    · -- `dir = true`: traverse `varOccs L i` from `f` to `l`.
      obtain ⟨hf_ch, hf_h, hf_l⟩ := flatMap_seg_chain (val := val) (dir := true) hdiv
        (varOccs L i) hne hhb (by simpa using ho_ch)
      have hhead_os : (varOccs L i).head hne = f := by
        rw [List.head?_eq_some_head hne] at hoh; exact Option.some.inj hoh
      have hlast_os : (varOccs L i).getLast hne = l := by
        rw [List.getLast?_eq_some_getLast hne] at hol; exact Option.some.inj hol
      have hf_ne : (varOccs L i).flatMap (segPath val L true) ≠ [] := by
        intro h; simp [h] at hf_h
      refine ⟨?_, rfl, rV l, ?_, ?_⟩
      · simp only [↓reduceIte]
        apply List.IsChain.append (l₁ := [topV L.length i]) (List.isChain_singleton _) hf_ch
        intro a ha b hb
        obtain rfl : a = topV L.length i := by simpa using ha.symm
        obtain rfl := Option.some.inj (hb.symm.trans hf_h)
        simp only [↓reduceIte, hhead_os]
        refine ⟨mem_digraphArcs.mpr (.inr (.inr ⟨f, hf, ?_⟩)),
          by unfold topV digraphN; omega, by unfold lV digraphN; omega⟩
        simp [litLinkArcs, hff, hfi]
      · simp only [↓reduceIte]
        rw [List.getLast?_cons_of_ne_nil hf_ne]
        simpa [hlast_os] using hf_l
      · refine ⟨mem_digraphArcs.mpr (.inr (.inr ⟨l, hl, ?_⟩)),
          by unfold rV digraphN; omega, by unfold topV digraphN; omega⟩
        simp [litLinkArcs, hln, hlf, hfi]
  have hprefix (k : ℕ) (hk : 0 < k) (hkle : k ≤ numVars L) :
      ((List.range k).flatMap (diamondPath val L)).IsChain (Path.arc (digraphN L) (digraphArcs L)) ∧
      ((List.range k).flatMap (diamondPath val L)).head? = some (topV L.length 0) ∧
      ∃ z, ((List.range k).flatMap (diamondPath val L)).getLast? = some z ∧
        Path.arc (digraphN L) (digraphArcs L) z (topV L.length k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hdp_chain 0 hkle
      | succ k =>
        obtain ⟨h1_ch, h1_h, z1, h1_l, h1_arc⟩ := ih (Nat.zero_lt_succ _) (by omega)
        obtain ⟨h2_ch, h2_h, z2, h2_l, h2_arc⟩ := hdp_chain (k + 1) hkle
        have h1_ne : (List.range (k + 1)).flatMap (diamondPath val L) ≠ [] := by
          intro h; simp [h] at h1_h
        have h2_ne : diamondPath val L (k + 1) ≠ [] := by intro h; simp [h] at h2_h
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        refine ⟨List.IsChain.append h1_ch h2_ch fun a ha b hb => ?_,
          by rw [List.head?_append_of_ne_nil _ h1_ne]; exact h1_h,
          z2, by rw [List.getLast?_append_of_ne_nil _ h2_ne]; exact h2_l, h2_arc⟩
        obtain rfl := Option.some.inj (ha.symm.trans h1_l)
        obtain rfl := Option.some.inj (hb.symm.trans h2_h)
        exact h1_arc
  obtain ⟨hp_ch, hp_h, z, hp_l, hz_arc⟩ := hprefix (numVars L) hkpos le_rfl
  have hp_ne : (List.range (numVars L)).flatMap (diamondPath val L) ≠ [] := by
    intro h; simp [h] at hp_h
  refine ⟨q, hperm.nodup List.nodup_range, hlen,
    fun v hv => List.mem_range.mp (hperm.mem_iff.mpr hv), ?_, ?_, ?_⟩
  · change ((List.range (numVars L)).flatMap (diamondPath val L) ++ [digraphT L]).head? =
      some (digraphS L)
    rw [List.head?_append_of_ne_nil _ hp_ne]; exact hp_h
  · simp [q, fullPath, digraphT]
  · apply List.IsChain.append hp_ch (List.isChain_singleton _)
    intro a ha b hb
    obtain rfl := Option.some.inj (ha.symm.trans hp_l)
    obtain rfl := Option.some.inj hb
    exact hz_arc

/-! #### Backward direction: directed Hamiltonian path to satisfying assignment -/

private def uLit (L : List (ℕ × Bool)) (r : ℕ) : ℕ := if litPol L r then lV r else rV r
private def vLit (L : List (ℕ × Bool)) (r : ℕ) : ℕ := if litPol L r then rV r else lV r

private theorem digraph_backward {L : List (ℕ × Bool)} (hM : 0 < L.length)
    (hdiv : L.length % 3 = 0) {p : List ℕ}
    (hp : IsHamPath (digraphN L) (digraphArcs L) (digraphS L) (digraphT L) p) :
    ∃ val : ℕ → Bool,
      ∀ j < L.length / 3, ∃ q < 3, val (litVar L (3 * j + q)) = litPol L (3 * j + q) := by
  obtain ⟨hnd, hlen, hlt, hhead, hlast, hch⟩ := hp
  have hmem := fun {v} (hv : v < digraphN L) =>
    mem_of_isHamPath ⟨hnd, hlen, hlt, hhead, hlast, hch⟩ hv
  have harc {u v : ℕ} (h : [u, v] <:+: p) : (u, v) ∈ digraphArcs L :=
    (List.isChain_pair.mp (hch.infix h)).1
  have hpred {v : ℕ} (hv : v < digraphN L) (hne : v ≠ digraphS L) :
      ∃ u, [u, v] <:+: p ∧ (u, v) ∈ digraphArcs L := by
    obtain ⟨u, hu'⟩ := exists_pair_infix_right (List.mem_reverse.mpr (hmem hv))
      (by simp [hhead, hne.symm])
    have hu : [u, v] <:+: p := by simpa using hu'.reverse
    exact ⟨u, hu, harc hu⟩
  have hsucc {v : ℕ} (hv : v < digraphN L) (hne : v ≠ digraphT L) :
      ∃ w, [v, w] <:+: p ∧ (v, w) ∈ digraphArcs L := by
    obtain ⟨w, hw⟩ := exists_pair_infix_right (hmem hv) (by rw [hlast]; simp [hne.symm])
    exact ⟨w, hw, harc hw⟩
  -- In- and out-neighbours of `aV r` and `bV r`.
  have aV_out {r w : ℕ} (hr : r < L.length) (h : (aV r, w) ∈ digraphArcs L) :
      w = bV r ∨ w = aV (3 * (r / 3) + (r % 3 + 1) % 3) := by
    rw [mem_digraphArcs] at h
    rcases h with ⟨j, _, h⟩ | ⟨r', _, h⟩ | ⟨r', _, h⟩
    · simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h ⊢
      omega
    · unfold litSegArcs at h; split at h <;>
      · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
    · unfold litLinkArcs at h; rw [List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp only [topV, lV, aV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
        · simp at h
      · split at h <;>
        · simp only [topV, lV, rV, aV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
  have aV_in {r u : ℕ} (hr : r < L.length) (h : (u, aV r) ∈ digraphArcs L) :
      u = uLit L r ∨ u = aV (3 * (r / 3) + (r % 3 + 2) % 3) := by
    rw [mem_digraphArcs] at h
    rcases h with ⟨j, _, h⟩ | ⟨r', _, h⟩ | ⟨r', _, h⟩
    · right
      simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h ⊢
      omega
    · left
      unfold litSegArcs at h
      have hr' : r' = r := by
        split at h <;>
        · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
      subst hr'
      unfold uLit
      split at h <;> rename_i hpol <;>
      · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
    · exfalso
      unfold litLinkArcs at h; rw [List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp only [topV, lV, aV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
        · simp at h
      · split at h <;>
        · simp only [topV, lV, rV, aV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
  have bV_in {r u : ℕ} (hr : r < L.length) (h : (u, bV r) ∈ digraphArcs L) :
      u = aV r ∨ u = bV (3 * (r / 3) + (r % 3 + 1) % 3) := by
    rw [mem_digraphArcs] at h
    rcases h with ⟨j, _, h⟩ | ⟨r', _, h⟩ | ⟨r', _, h⟩
    · simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h ⊢
      omega
    · unfold litSegArcs at h; split at h <;>
      · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
    · unfold litLinkArcs at h; rw [List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp only [topV, lV, bV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
        · simp at h
      · split at h <;>
        · simp only [topV, lV, rV, bV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
  have bV_out {r w : ℕ} (hr : r < L.length) (h : (bV r, w) ∈ digraphArcs L) :
      w = vLit L r ∨ w = bV (3 * (r / 3) + (r % 3 + 2) % 3) := by
    rw [mem_digraphArcs] at h
    rcases h with ⟨j, _, h⟩ | ⟨r', _, h⟩ | ⟨r', _, h⟩
    · right
      simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h ⊢
      omega
    · left
      unfold litSegArcs at h
      have hr' : r' = r := by
        split at h <;>
        · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
      subst hr'
      unfold vLit
      split at h <;> rename_i hpol <;>
      · simp only [hpol, ↓reduceIte, Bool.false_eq_true, aV, bV, lV, rV, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
    · exfalso
      unfold litLinkArcs at h; rw [List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp only [topV, lV, bV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
        · simp at h
      · split at h <;>
        · simp only [topV, lV, rV, bV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
  -- Helper: if `xs ++ [y] <:+: p` and `[y, z] <:+: p`, then `(xs ++ [y]) ++ [z] <:+: p`.
  have glue {xs : List ℕ} {y z : ℕ} (h1 : xs ++ [y] <:+: p) (h2 : [y, z] <:+: p) :
      (xs ++ [y]) ++ [z] <:+: p := by
    obtain ⟨l1, l2, hp1⟩ := h1
    cases l2 with
    | nil =>
      obtain ⟨j, hj, hy, _⟩ := pair_infix_mem_idx h2
      have hp1' : (l1 ++ xs) ++ [y] = p := by simpa [List.append_assoc] using hp1
      have hlen1 : p.length = (l1 ++ xs).length + 1 := by
        rw [← hp1', List.length_append, List.length_singleton]
      have hyl : p[(l1 ++ xs).length]'(by omega) = y := by
        have := congrArg (fun l => l[(l1 ++ xs).length]?) hp1'
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this.symm
      have := hnd.getElem_inj_iff.mp (hyl.trans hy.symm)
      omega
    | cons w l2' =>
      have hyw : [y, w] <:+: p := ⟨l1 ++ xs, l2', by rw [← hp1]; simp [List.append_assoc]⟩
      obtain rfl := pair_infix_right_unique hnd hyw h2
      exact ⟨l1, l2', by rw [← hp1]; simp [List.append_assoc]⟩
  -- For any `r < M`, if `[uLit L r, aV r] <:+: p`, then `p` traverses `aV`/`bV` vertices of clause
  -- `r / 3` and exits straight to `vLit L r`.
  let keep (v : ℕ) : Bool := decide (4 * L.length ≤ v ∨ 2 ≤ v % 4)
  have hkeep_u (r : ℕ) : keep (uLit L r) = true := by
    apply decide_eq_true; unfold uLit; split <;> (simp only [lV, rV]; omega)
  have hkeep_v (r : ℕ) : keep (vLit L r) = true := by
    apply decide_eq_true; unfold vLit; split <;> (simp only [lV, rV]; omega)
  have hdrop_a {r : ℕ} (hr : r < L.length) : keep (aV r) = false :=
    decide_eq_false (by simp only [aV]; omega)
  have hdrop_b {r : ℕ} (hr : r < L.length) : keep (bV r) = false :=
    decide_eq_false (by simp only [bV]; omega)
  -- Key 3-way OR-gadget traversal lemma.
  have hor_traverse {r : ℕ} (hr : r < L.length) (hu : [uLit L r, aV r] <:+: p) :
      ∃ mid : List ℕ, (∀ x ∈ mid, keep x = false) ∧ [uLit L r] ++ mid ++ [vLit L r] <:+: p := by
    let j := r / 3
    let r1 := 3 * j + (r % 3 + 1) % 3
    let r2 := 3 * j + (r % 3 + 2) % 3
    have hr1 : r1 < L.length := by dsimp only [r1, j]; omega
    have hr2 : r2 < L.length := by dsimp only [r2, j]; omega
    have hnext0 : 3 * (r / 3) + (r % 3 + 1) % 3 = r1 := rfl
    have hnext1 : 3 * (r1 / 3) + (r1 % 3 + 1) % 3 = r2 := by dsimp only [r1, r2, j]; omega
    have hnext2 : 3 * (r2 / 3) + (r2 % 3 + 1) % 3 = r := by dsimp only [r2, j]; omega
    have hprev0 : 3 * (r / 3) + (r % 3 + 2) % 3 = r2 := rfl
    have hdrop2 : [aV r2, bV r2] <:+: p := by
      obtain ⟨w, hw, haw⟩ := hsucc (v := aV r2) (by unfold aV digraphN; omega)
        (by unfold aV digraphT topV; omega)
      rcases aV_out hr2 haw with rfl | rfl
      · exact hw
      · rw [hnext2] at hw
        have := pair_infix_left_unique hnd hu hw
        simp only [uLit, aV] at this; split at this <;> (simp only [lV, rV] at this; omega)
    have hexit0 : [bV r, vLit L r] <:+: p := by
      obtain ⟨w, hw, hbw⟩ := hsucc (v := bV r) (by unfold bV digraphN; omega)
        (by unfold bV digraphT topV; omega)
      rcases bV_out hr hbw with rfl | rfl
      · exact hw
      · rw [hprev0] at hw
        have := pair_infix_left_unique hnd hdrop2 hw
        unfold aV bV at this; omega
    obtain ⟨w0, hw0, haw0⟩ := hsucc (v := aV r) (by unfold aV digraphN; omega)
      (by unfold aV digraphT topV; omega)
    have hu' : [uLit L r] ++ [aV r] <:+: p := hu
    rcases aV_out hr haw0 with rfl | rfl
    · refine ⟨[aV r, bV r], by simp [hdrop_a hr, hdrop_b hr], ?_⟩
      simpa [List.append_assoc] using glue (glue hu' hw0) hexit0
    · rw [hnext0] at hw0
      have hb10 : [bV r1, bV r] <:+: p := by
        obtain ⟨u, hu1, hub⟩ := hpred (v := bV r) (by unfold bV digraphN; omega)
          (by unfold bV digraphS topV; omega)
        rcases bV_in hr hub with rfl | rfl
        · have := pair_infix_right_unique hnd hw0 hu1
          unfold aV bV at this; omega
        · rwa [hnext0] at hu1
      obtain ⟨w1, hw1, haw1⟩ := hsucc (v := aV r1) (by unfold aV digraphN; omega)
        (by unfold aV digraphT topV; omega)
      rcases aV_out hr1 haw1 with rfl | rfl
      · refine ⟨[aV r, aV r1, bV r1, bV r],
          by simp [hdrop_a hr, hdrop_a hr1, hdrop_b hr1, hdrop_b hr], ?_⟩
        simpa [List.append_assoc] using glue (glue (glue (glue hu' hw0) hw1) hb10) hexit0
      · rw [hnext1] at hw1
        have hb21 : [bV r2, bV r1] <:+: p := by
          obtain ⟨u, hu1, hub⟩ := hpred (v := bV r1) (by unfold bV digraphN; omega)
            (by unfold bV digraphS topV; omega)
          rcases bV_in hr1 hub with rfl | rfl
          · have := pair_infix_right_unique hnd hw1 hu1
            unfold aV bV at this; omega
          · rwa [hnext1] at hu1
        refine ⟨[aV r, aV r1, aV r2, bV r2, bV r1, bV r],
          by simp [hdrop_a hr, hdrop_a hr1, hdrop_a hr2, hdrop_b hr2, hdrop_b hr1, hdrop_b hr], ?_⟩
        simpa [List.append_assoc] using
          glue (glue (glue (glue (glue (glue hu' hw0) hw1) hdrop2) hb21) hb10) hexit0
  -- Every clause `j < M / 3` has at least one active literal `r ∈ {3j, 3j+1, 3j+2}`.
  have hclause_active (j : ℕ) (hj : j < L.length / 3) :
      ∃ q < 3, [uLit L (3 * j + q), aV (3 * j + q)] <:+: p := by
    have hr0 : 3 * j < L.length := by omega
    have hr1 : 3 * j + 1 < L.length := by omega
    have hr2 : 3 * j + 2 < L.length := by omega
    obtain ⟨w0, hw0, haw0⟩ := hsucc (v := aV (3 * j)) (by unfold aV digraphN; omega)
      (by unfold aV digraphT topV; omega)
    obtain ⟨w1, hw1, haw1⟩ := hsucc (v := aV (3 * j + 1)) (by unfold aV digraphN; omega)
      (by unfold aV digraphT topV; omega)
    obtain ⟨w2, hw2, haw2⟩ := hsucc (v := aV (3 * j + 2)) (by unfold aV digraphN; omega)
      (by unfold aV digraphT topV; omega)
    have hact {r r' : ℕ} (hr' : r' < L.length) (hprev : 3 * (r' / 3) + (r' % 3 + 2) % 3 = r)
        (hd : [aV r, bV r] <:+: p) : [uLit L r', aV r'] <:+: p := by
      obtain ⟨u, hu, hua⟩ := hpred (v := aV r') (by unfold aV digraphN; omega)
        (by unfold aV digraphS topV; omega)
      rcases aV_in hr' hua with rfl | rfl
      · exact hu
      · rw [hprev] at hu
        have := pair_infix_right_unique hnd hd hu
        unfold bV aV at this; omega
    rcases aV_out hr0 haw0 with rfl | rfl
    · exact ⟨1, by omega, hact hr1 (by omega) hw0⟩
    · rcases aV_out hr1 haw1 with rfl | rfl
      · exact ⟨2, by omega, hact hr2 (by omega) hw1⟩
      · rcases aV_out hr2 haw2 with rfl | rfl
        · exact ⟨0, by omega, hact hr0 (by omega) hw2⟩
        · exfalso
          have e0 : 3 * (3 * j / 3) + (3 * j % 3 + 1) % 3 = 3 * j + 1 := by omega
          have e1 : 3 * ((3 * j + 1) / 3) + ((3 * j + 1) % 3 + 1) % 3 = 3 * j + 2 := by omega
          have e2 : 3 * ((3 * j + 2) / 3) + ((3 * j + 2) % 3 + 1) % 3 = 3 * j := by omega
          rw [e0] at hw0; rw [e1] at hw1; rw [e2] at hw2
          exact not_cycle3 hnd hw0 hw1 hw2
  -- Filter `p` to the row and top vertices.
  let p' := p.filter keep
  have hp'_nd : p'.Nodup := hnd.filter keep
  have hp'_mem {v : ℕ} (hv : v < digraphN L) (hk : keep v = true) : v ∈ p' :=
    List.mem_filter.mpr ⟨hmem hv, hk⟩
  have hfilter_infix {x y : ℕ} {mid : List ℕ} (hx : keep x = true) (hy : keep y = true)
      (hmid : ∀ z ∈ mid, keep z = false) (hin : [x] ++ mid ++ [y] <:+: p) : [x, y] <:+: p' := by
    obtain ⟨l1, l2, rfl⟩ := hin
    refine ⟨l1.filter keep, l2.filter keep, ?_⟩
    have hm : mid.filter keep = [] := List.filter_eq_nil_iff.mpr fun z hz => by simp [hmid z hz]
    simp [p', List.filter_append, hx, hy, hm]
  -- Every consecutive pair `[x, y] <:+: p'` is either a direct arc or `(uLit L r, vLit L r)`.
  have hp'_step {x y : ℕ} (hxy : [x, y] <:+: p') :
      (x, y) ∈ digraphArcs L ∨ ∃ r < L.length, x = uLit L r ∧ y = vLit L r := by
    -- Extract the contiguous segment `x :: mid ++ [y]` in `p` with all of `mid` dropped by `keep`.
    have hex : ∃ mid : List ℕ, (∀ z ∈ mid, keep z = false) ∧ [x] ++ mid ++ [y] <:+: p := by
      have aux : ∀ l : List ℕ, [x, y] <:+: l.filter keep →
          ∃ mid : List ℕ, (∀ z ∈ mid, keep z = false) ∧ [x] ++ mid ++ [y] <:+: l := by
        intro l h
        induction l with
        | nil =>
          obtain ⟨a, b, hab⟩ := h
          simp at hab
        | cons z zs ih =>
          rw [List.filter_cons] at h
          cases hz : keep z
          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨mid, hmid, hin⟩ := ih h
            exact ⟨mid, hmid, hin.trans ⟨[z], [], by simp⟩⟩
          · simp only [hz, ↓reduceIte] at h
            obtain ⟨a, b, hab⟩ := h
            cases a with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hab
              obtain ⟨rfl, hrest⟩ := hab
              -- Now `y` is the first element of `zs` with `keep = true`.
              have find_y : ∀ s : List ℕ, s.filter keep = y :: b →
                  ∃ mid : List ℕ, (∀ w ∈ mid, keep w = false) ∧ mid ++ [y] <+: s := by
                intro s hs
                induction s with
                | nil => simp at hs
                | cons w ws ihw =>
                  rw [List.filter_cons] at hs
                  cases hw : keep w
                  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hs
                    obtain ⟨m, hm, hp'⟩ := ihw hs
                    exact ⟨w :: m, fun u hu => by
                      rcases List.mem_cons.mp hu with rfl | hu'
                      · exact hw
                      · exact hm u hu', by obtain ⟨t, rfl⟩ := hp'; exact ⟨t, rfl⟩⟩
                  · simp only [hw, ↓reduceIte, List.cons.injEq] at hs
                    exact ⟨[], by simp, ⟨ws, by simp [hs.1]⟩⟩
              obtain ⟨mid, hmid, ⟨tail, htail⟩⟩ := find_y zs hrest.symm
              exact ⟨mid, hmid,
                ⟨[], tail, by simpa [List.append_assoc] using congrArg (x :: ·) htail⟩⟩
            | cons a0 a' =>
              simp only [List.cons_append, List.cons.injEq] at hab
              obtain ⟨mid, hmid, hin⟩ := ih ⟨a', b, hab.2⟩
              exact ⟨mid, hmid, hin.trans ⟨[z], [], by simp⟩⟩
      exact aux p hxy
    obtain ⟨mid, hmid, hin⟩ := hex
    cases mid with
    | nil => exact .inl (harc (by simpa using hin))
    | cons z mid' =>
      have hxz : [x, z] <:+: p := by
        obtain ⟨l1, l2, rfl⟩ := hin
        exact ⟨l1, mid' ++ y :: l2, by simp [List.append_assoc]⟩
      have hzx_arc := harc hxz
      have hz_drop : keep z = false := hmid z List.mem_cons_self
      have hx_keep : keep x = true := by
        have hx_in : x ∈ p' := hxy.subset (by simp)
        exact (List.mem_filter.mp hx_in).2
      -- `x` passes `keep` and `z` fails `keep`, so `z = aV r` and `x = uLit L r` for some `r < M`.
      have hzr : ∃ r < L.length, z = aV r ∧ x = uLit L r := by
        have hz4 : z < 4 * L.length ∧ z % 4 < 2 := by
          simp only [keep, decide_eq_false_iff_not] at hz_drop; omega
        have hx4 : 4 * L.length ≤ x ∨ 2 ≤ x % 4 := by
          simp only [keep, decide_eq_true_eq] at hx_keep; omega
        obtain ⟨r, hr, hrem⟩ : ∃ r < L.length, z = aV r ∨ z = bV r :=
          ⟨z / 4, by omega, by simp only [aV, bV]; omega⟩
        rcases hrem with rfl | rfl
        · rcases aV_in hr hzx_arc with rfl | rfl
          · exact ⟨r, hr, rfl, rfl⟩
          · simp only [aV] at hx4; omega
        · rcases bV_in hr hzx_arc with rfl | rfl <;> (simp only [aV, bV] at hx4; omega)
      obtain ⟨r, hr, rfl, rfl⟩ := hzr
      obtain ⟨mid2, hmid2, hin2⟩ := hor_traverse hr hxz
      -- Both `[uLit L r, y]` and `[uLit L r, vLit L r]` are infixes of `p'`, so `y = vLit L r`.
      have hv_in : [uLit L r, vLit L r] <:+: p' :=
        hfilter_infix (hkeep_u r) (hkeep_v r) hmid2 hin2
      obtain rfl := pair_infix_right_unique hp'_nd hxy hv_in
      exact .inr ⟨r, hr, rfl, rfl⟩
  -- Level function on kept vertices: non-decreasing along `p'`.
  let lvl (v : ℕ) : ℕ :=
    if 4 * L.length ≤ v then 2 * (v - 4 * L.length)
    else 2 * varIdx L (firstOcc L (v / 4)) + 1
  have hlvl_step {x y : ℕ} (hxy : [x, y] <:+: p') : lvl x ≤ lvl y := by
    have hx_k : keep x = true := (List.mem_filter.mp (hxy.subset (by simp))).2
    have hy_k : keep y = true := (List.mem_filter.mp (hxy.subset (by simp))).2
    rcases hp'_step hxy with h | ⟨r, hr, rfl, rfl⟩
    · rw [mem_digraphArcs] at h
      rcases h with ⟨j, _, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩
      · exfalso
        simp only [keep, decide_eq_true_eq] at hx_k
        simp only [clauseArcs, aV, bV, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h; omega
      · unfold litSegArcs at h
        have hxyr : (x = rV r ∧ y = lV r) ∨ (x = lV r ∧ y = rV r) := by
          have hxk' : 4 * L.length ≤ x ∨ 2 ≤ x % 4 := by simpa [keep] using hx_k
          have hyk' : 4 * L.length ≤ y ∨ 2 ≤ y % 4 := by simpa [keep] using hy_k
          split at h <;>
          · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h
            simp only [lV, rV]; omega
        rcases hxyr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [lvl, lV, rV, show ¬ (4 * L.length ≤ 4 * r + 2) by omega,
            show ¬ (4 * L.length ≤ 4 * r + 3) by omega, ↓reduceIte,
            show (4 * r + 2) / 4 = r by omega, show (4 * r + 3) / 4 = r by omega, le_refl]
      · unfold litLinkArcs at h
        rw [List.mem_append] at h
        rcases h with h | h
        · split at h
          · rename_i hfr
            have hfeq : firstOcc L r = r := firstOcc_eq_self_iff.mpr hfr
            simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [lvl, hfeq, show 4 * L.length ≤ 4 * L.length + varIdx L r by omega,
                show ¬ (4 * L.length ≤ 4 * r + 2) by omega, ↓reduceIte,
                show (4 * r + 2) / 4 = r by omega]; omega
            · simp only [lvl, hfeq, show 4 * L.length ≤ 4 * L.length + (varIdx L r + 1) by omega,
                show ¬ (4 * L.length ≤ 4 * r + 2) by omega, ↓reduceIte,
                show (4 * r + 2) / 4 = r by omega]; omega
          · simp at h
        · split at h
          · rename_i hnxt
            have hf_eq : firstOcc L (nextOcc L r) = firstOcc L r :=
              firstOcc_congr ((nextOcc_spec hr).2.2.2 hnxt)
            simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · simp only [lvl, show ¬ (4 * L.length ≤ 4 * r + 3) by omega,
                show ¬ (4 * L.length ≤ 4 * nextOcc L r + 2) by omega, ↓reduceIte,
                show (4 * r + 3) / 4 = r by omega,
                show (4 * nextOcc L r + 2) / 4 = nextOcc L r by omega, hf_eq, le_refl]
          · simp only [topV, rV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [lvl,
                show 4 * L.length ≤ 4 * L.length + varIdx L (firstOcc L r) by omega,
                show ¬ (4 * L.length ≤ 4 * r + 3) by omega, ↓reduceIte,
                show (4 * r + 3) / 4 = r by omega]; omega
            · simp only [lvl,
                show 4 * L.length ≤ 4 * L.length + (varIdx L (firstOcc L r) + 1) by omega,
                show ¬ (4 * L.length ≤ 4 * r + 3) by omega, ↓reduceIte,
                show (4 * r + 3) / 4 = r by omega]; omega
    · unfold uLit vLit
      split <;>
      · simp only [lvl, lV, rV, show ¬ (4 * L.length ≤ 4 * r + 2) by omega,
          show ¬ (4 * L.length ≤ 4 * r + 3) by omega, ↓reduceIte,
          show (4 * r + 2) / 4 = r by omega, show (4 * r + 3) / 4 = r by omega, le_refl]
  -- Monotonicity of `lvl` along `p'`: if `i ≤ j`, then `lvl p'[i] ≤ lvl p'[j]`.
  have hlvl_mono {i j : ℕ} (hij : i ≤ j) (hj : j < p'.length) :
      lvl (p'[i]'(Nat.lt_of_le_of_lt hij hj)) ≤ lvl (p'[j]'hj) := by
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ j ih =>
      by_cases hij' : i = j + 1
      · subst hij'; exact le_rfl
      · have hstep : [p'[j]'(by omega), p'[j + 1]'hj] <:+: p' :=
          ⟨p'.take j, p'.drop (j + 2), by
            have := List.take_append_drop j p'
            have hd : p'.drop j = p'[j]'(by omega) :: p'[j + 1]'hj :: p'.drop (j + 2) := by
              rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj]
            rw [hd] at this
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using this⟩
        exact (ih (by omega) (by omega)).trans (hlvl_step hstep)
  -- `p'` ends at `topV M (numVars L)` (maximal `lvl`).
  have hp'_last : p'.getLast? = some (digraphT L) := by
    obtain ⟨pre, hpeq⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [show p' = (pre ++ [digraphT L]).filter keep by rw [← hpeq], List.filter_append]
    have hkt : keep (digraphT L) = true :=
      decide_eq_true (by simp only [digraphT, topV]; omega)
    simp [hkt]
  -- Virtual out-neighbours of `topV M i`, `lV r`, `rV r` in `p'`.
  have htop_out {i y : ℕ} (hi : i < numVars L) (hy : [topV L.length i, y] <:+: p') :
      ∃ f l, f < L.length ∧ l < L.length ∧ isFirst L f = true ∧ varIdx L f = i ∧
        firstOcc L l = f ∧ nextOcc L l = L.length ∧ (y = lV f ∨ y = rV l) := by
    obtain ⟨f, l, hf, hl, hff, hfi, hlf, hln, _, _, _⟩ := varOccs_spec hi
    refine ⟨f, l, hf, hl, hff, hfi, hlf, hln, ?_⟩
    rcases hp'_step hy with h | ⟨r, hr, h1, _⟩
    · have hD := digraph_cubicDigraph hM hdiv
      rw [mem_digraphArcs] at h
      rcases h with ⟨j, _, h⟩ | ⟨r, _, h⟩ | ⟨r, hr, h⟩
      · simp only [clauseArcs, aV, bV, topV, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h; omega
      · unfold litSegArcs at h; split at h <;>
        · simp only [aV, bV, lV, rV, topV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; omega
      · unfold litLinkArcs at h; rw [List.mem_append] at h
        rcases h with h | h
        · split at h
          · rename_i hfr
            simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            have hvi : varIdx L r = i := by omega
            obtain rfl : r = f := varIdx_inj hfr hff (hvi.trans hfi.symm)
            left; unfold lV; omega
          · simp at h
        · split at h
          · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h; omega
          · rename_i hnl
            simp only [topV, rV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            have hvi : varIdx L (firstOcc L r) = i := by omega
            have hfe : firstOcc L r = f :=
              varIdx_inj (firstOcc_spec L r).2.2.1 hff (hvi.trans hfi.symm)
            have hne : nextOcc L r = L.length := by have := (nextOcc_spec hr).2.1; omega
            obtain rfl : r = l := lastOcc_unique hr hl (hfe.trans hlf.symm) hne hln
            right; unfold rV; omega
    · simp only [uLit, topV] at h1; split at h1 <;> (simp only [lV, rV] at h1; omega)
  have hlV_out {r y : ℕ} (hr : r < L.length) (hy : [lV r, y] <:+: p') :
      y = rV r ∨
      (isFirst L r = true ∧ y = topV L.length (varIdx L r + 1)) ∨
      (∃ r' < r, nextOcc L r' = r ∧ y = rV r') := by
    rcases hp'_step hy with h | ⟨r', hr', h1, h2⟩
    · rw [mem_digraphArcs] at h
      rcases h with ⟨j, _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩
      · simp only [clauseArcs, aV, bV, lV, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h; omega
      · unfold litSegArcs at h
        have hy_k : keep y = true := (List.mem_filter.mp (hy.subset (by simp))).2
        simp only [keep, decide_eq_true_eq] at hy_k
        split at h <;>
        · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; left; unfold rV; omega
      · unfold litLinkArcs at h; rw [List.mem_append] at h
        rcases h with h | h
        · split at h
          · rename_i hfr'
            simp only [topV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            obtain rfl : r' = r := by omega
            right; left; exact ⟨hfr', by unfold topV; omega⟩
          · simp at h
        · split at h
          · rename_i hnxt
            simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            have heqn : nextOcc L r' = r := by omega
            right; right; exact ⟨r', heqn ▸ (nextOcc_spec hr').1, heqn, by unfold rV; omega⟩
          · simp only [topV, rV, lV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h; omega
    · left
      unfold uLit at h1; unfold vLit at h2
      split at h1 <;> rename_i hpol <;>
      · simp only [hpol, ↓reduceIte, Bool.false_eq_true, lV, rV] at h1 h2 ⊢; omega
  have hrV_out {r y : ℕ} (hr : r < L.length) (hy : [rV r, y] <:+: p') :
      y = lV r ∨
      (nextOcc L r < L.length ∧ y = lV (nextOcc L r)) ∨
      (nextOcc L r = L.length ∧ y = topV L.length (varIdx L (firstOcc L r) + 1)) := by
    rcases hp'_step hy with h | ⟨r', hr', h1, h2⟩
    · rw [mem_digraphArcs] at h
      rcases h with ⟨j, _, h⟩ | ⟨r', _, h⟩ | ⟨r', hr', h⟩
      · simp only [clauseArcs, aV, bV, rV, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h; omega
      · unfold litSegArcs at h
        have hy_k : keep y = true := (List.mem_filter.mp (hy.subset (by simp))).2
        simp only [keep, decide_eq_true_eq] at hy_k
        split at h <;>
        · simp only [aV, bV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h; left; unfold lV; omega
      · unfold litLinkArcs at h; rw [List.mem_append] at h
        rcases h with h | h
        · split at h
          · simp only [topV, lV, rV, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h; omega
          · simp at h
        · split at h
          · rename_i hnxt
            simp only [rV, lV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            obtain rfl : r' = r := by omega
            right; left; exact ⟨hnxt, by unfold lV; omega⟩
          · rename_i hnl
            simp only [topV, rV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            obtain rfl : r = r' := by omega
            have hne : nextOcc L r = L.length := by have := (nextOcc_spec hr).2.1; omega
            right; right; exact ⟨hne, by unfold topV; omega⟩
    · left
      unfold uLit at h1; unfold vLit at h2
      split at h1 <;> rename_i hpol <;>
      · simp only [hpol, ↓reduceIte, Bool.false_eq_true, lV, rV] at h1 h2 ⊢; omega
  -- Left-to-right propagation: if `[topV M i, lV f] <:+: p'`, then for every `r ∈ varOccs L i`,
  -- `[lV r, rV r] <:+: p'`.
  have prop_ltr {i f : ℕ} (hi : i < numVars L) (hf : f < L.length) (hff : isFirst L f = true)
      (hfi : varIdx L f = i) (hstart : [topV L.length i, lV f] <:+: p') :
      ∀ r < L.length, firstOcc L r = f → [lV r, rV r] <:+: p' := by
    -- Strong induction on `r`.
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr hfr
      have hlv_mem : lV r ∈ p' := hp'_mem (by unfold lV digraphN; omega)
        (decide_eq_true (by simp only [lV]; omega))
      have hrv_mem : rV r ∈ p' := hp'_mem (by unfold rV digraphN; omega)
        (decide_eq_true (by simp only [rV]; omega))
      obtain ⟨y, hy⟩ := exists_pair_infix_right hlv_mem
        (by rw [hp'_last]; simp only [ne_eq, Option.some.injEq, lV, digraphT, topV]; omega)
      rcases hlV_out hr hy with rfl | ⟨hfr', rfl⟩ | ⟨r', hr'r, hr'nxt, rfl⟩
      · exact hy
      · exfalso
        have hrf : r = f := (firstOcc_eq_self_iff.mpr hfr').symm.trans hfr
        subst hrf
        obtain ⟨k1, hk1, htop, hlf1⟩ := pair_infix_mem_idx hstart
        obtain ⟨k2, hk2, hlf2, htop2⟩ := pair_infix_mem_idx hy
        have hk12 : k1 + 1 = k2 := hp'_nd.getElem_inj_iff.mp (hlf1.trans hlf2.symm)
        obtain ⟨j, hj, hrvj⟩ := List.getElem_of_mem hrv_mem
        have hl_top : lvl (topV L.length i) = 2 * i := by simp [lvl, topV]
        have hl_rv : lvl (rV r) = 2 * i + 1 := by
          simp only [lvl, rV, show ¬ (4 * L.length ≤ 4 * r + 3) by omega, ↓reduceIte,
            show (4 * r + 3) / 4 = r by omega, firstOcc_eq_self_iff.mpr hff, hfi]
        have hl_top2 : lvl (topV L.length (varIdx L r + 1)) = 2 * i + 2 := by
          simp only [lvl, topV, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, hfi]
          omega
        rcases le_or_gt j k1 with hle | hgt
        · have := hlvl_mono hle (Nat.lt_of_succ_lt hk1)
          rw [hrvj, htop, hl_rv, hl_top] at this; omega
        · have hge : k2 + 1 ≤ j := by
            by_contra hlt'
            have hjeq : j = k2 := by omega
            subst hjeq; rw [hlf2] at hrvj; unfold lV rV at hrvj; omega
          have := hlvl_mono hge hj
          rw [htop2, hrvj, hl_top2, hl_rv] at this; omega
      · exfalso
        have hr'_lt : r' < L.length := hr'r.trans hr
        have hveq : litVar L r = litVar L r' := by
          have := (nextOcc_spec hr'_lt).2.2.2 (hr'nxt.symm ▸ hr)
          rwa [hr'nxt] at this
        have hfr' : firstOcc L r' = f := (firstOcc_congr hveq.symm).trans hfr
        have hprev := ih r' hr'r hr'_lt hfr'
        obtain ⟨z, hz⟩ := exists_pair_infix_right
          (hp'_mem (v := rV r') (by unfold rV digraphN; omega)
            (decide_eq_true (by simp only [rV]; omega)))
          (by rw [hp'_last]; simp only [ne_eq, Option.some.injEq, rV, digraphT, topV]; omega)
        rcases hrV_out hr'_lt hz with rfl | ⟨_, rfl⟩ | ⟨hnl, _⟩
        · exact not_pair_infix_swap hp'_nd hprev hz
        · rw [hr'nxt] at hz
          exact not_pair_infix_swap hp'_nd hy hz
        · omega
  -- Right-to-left propagation: if `[topV M i, rV l] <:+: p'`, then for every `r ∈ varOccs L i`,
  -- `[rV r, lV r] <:+: p'`.
  have prop_rtl {i f l : ℕ} (hi : i < numVars L) (hf : f < L.length) (hl : l < L.length)
      (hff : isFirst L f = true) (hfi : varIdx L f = i) (hlf : firstOcc L l = f)
      (hln : nextOcc L l = L.length) (hstart : [topV L.length i, rV l] <:+: p') :
      ∀ r < L.length, firstOcc L r = f → [rV r, lV r] <:+: p' := by
    suffices h : ∀ d r,
        L.length - r ≤ d → r < L.length → firstOcc L r = f → [rV r, lV r] <:+: p' from
      fun r hr hfr => h (L.length - r) r le_rfl hr hfr
    intro d
    induction d with
    | zero => intro r hd hr; omega
    | succ d ih =>
      intro r hd hr hfr
      have hlv_mem : lV r ∈ p' := hp'_mem (by unfold lV digraphN; omega)
        (decide_eq_true (by simp only [lV]; omega))
      have hrv_mem : rV r ∈ p' := hp'_mem (by unfold rV digraphN; omega)
        (decide_eq_true (by simp only [rV]; omega))
      obtain ⟨y, hy⟩ := exists_pair_infix_right hrv_mem
        (by rw [hp'_last]; simp only [ne_eq, Option.some.injEq, rV, digraphT, topV]; omega)
      rcases hrV_out hr hy with rfl | ⟨hnxt, rfl⟩ | ⟨hnl, rfl⟩
      · exact hy
      · exfalso
        let r' := nextOcc L r
        have hgt : r < r' := (nextOcc_spec hr).1
        have hfr' : firstOcc L r' = f :=
          (firstOcc_congr ((nextOcc_spec hr).2.2.2 hnxt)).trans hfr
        have hprev := ih r' (by omega) hnxt hfr'
        obtain ⟨z, hz⟩ := exists_pair_infix_right
          (hp'_mem (v := lV r') (by unfold lV digraphN; omega)
            (decide_eq_true (by simp only [lV]; omega)))
          (by rw [hp'_last]; simp only [ne_eq, Option.some.injEq, lV, digraphT, topV]; omega)
        rcases hlV_out hnxt hz with rfl | ⟨hfr'', _⟩ | ⟨r0, hr0_lt, hr0_nxt, rfl⟩
        · exact not_pair_infix_swap hp'_nd hprev hz
        · have := isFirst_iff.mp hfr'' r hgt ((nextOcc_spec hr).2.2.2 hnxt).symm
          exact this.elim
        · have heq : r0 = r := nextOcc_inj (hr0_lt.trans hnxt) hr (hr0_nxt.symm ▸ hnxt) hnxt hr0_nxt
          subst heq
          exact not_pair_infix_swap hp'_nd hy hz
      · exfalso
        obtain rfl : r = l := lastOcc_unique hr hl (hfr.trans hlf.symm) hnl hln
        obtain ⟨k1, hk1, htop, hrv1⟩ := pair_infix_mem_idx hstart
        obtain ⟨k2, hk2, hrv2, htop2⟩ := pair_infix_mem_idx hy
        have hk12 : k1 + 1 = k2 := hp'_nd.getElem_inj_iff.mp (hrv1.trans hrv2.symm)
        obtain ⟨j, hj, hlvj⟩ := List.getElem_of_mem hlv_mem
        have hl_top : lvl (topV L.length i) = 2 * i := by simp [lvl, topV]
        have hl_lv : lvl (lV r) = 2 * i + 1 := by
          simp only [lvl, lV, show ¬ (4 * L.length ≤ 4 * r + 2) by omega, ↓reduceIte,
            show (4 * r + 2) / 4 = r by omega, hlf, hfi]
        have hl_top2 : lvl (topV L.length (varIdx L (firstOcc L r) + 1)) = 2 * i + 2 := by
          simp only [lvl, topV, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, hlf, hfi]
          omega
        rcases le_or_gt j k1 with hle | hgt
        · have := hlvl_mono hle (Nat.lt_of_succ_lt hk1)
          rw [hlvj, htop, hl_lv, hl_top] at this; omega
        · have hge : k2 + 1 ≤ j := by
            by_contra hlt'
            have hjeq : j = k2 := by omega
            subst hjeq; rw [hrv2] at hlvj; unfold lV rV at hlvj; omega
          have := hlvl_mono hge hj
          rw [htop2, hlvj, hl_top2, hl_lv] at this; omega
  -- Define the assignment from the direction chosen at each diamond top.
  classical
  let val (v : ℕ) : Bool :=
    decide (∃ f < L.length, isFirst L f = true ∧ litVar L f = v ∧
      [topV L.length (varIdx L f), lV f] <:+: p')
  refine ⟨val, fun j hj => ?_⟩
  obtain ⟨q, hq, hact⟩ := hclause_active j hj
  let r := 3 * j + q
  have hr : r < L.length := by omega
  obtain ⟨mid, hmid, hin⟩ := hor_traverse hr hact
  have hstep : [uLit L r, vLit L r] <:+: p' :=
    hfilter_infix (hkeep_u r) (hkeep_v r) hmid hin
  let f := firstOcc L r
  have hf : f < L.length := Nat.lt_of_le_of_lt (firstOcc_spec L r).1 hr
  have hff : isFirst L f = true := (firstOcc_spec L r).2.2.1
  have hfvar : litVar L f = litVar L r := (firstOcc_spec L r).2.1
  let i := varIdx L f
  have hi : i < numVars L := varIdx_lt_of_isFirst hf hff
  obtain ⟨y, hy⟩ := exists_pair_infix_right
    (hp'_mem (v := topV L.length i) (by unfold topV digraphN; omega)
      (decide_eq_true (by simp only [topV]; omega)))
    (by rw [hp'_last]; simp [digraphT, topV]; omega)
  obtain ⟨f', l', hf', hl', hff', hfi', hlf', hln', hy_cases⟩ := htop_out hi hy
  obtain rfl : f' = f := varIdx_inj hff' hff hfi'
  refine ⟨q, hq, ?_⟩
  cases hpol : litPol L r
  · -- Negative literal: `[rV r, lV r] <:+: p'`, so `val (litVar L r) = false`.
    simp only [uLit, vLit, hpol, Bool.false_eq_true, ↓reduceIte] at hstep
    suffices hval : val (litVar L r) = false by exact hval
    simp only [val, decide_eq_false_iff_not]
    rintro ⟨f2, hf2, hff2, hf2v, hstart2⟩
    have hf2eq : f2 = f := by
      have := firstOcc_congr (hf2v.trans hfvar.symm)
      rwa [firstOcc_eq_self_iff.mpr hff2, firstOcc_eq_self_iff.mpr hff] at this
    subst hf2eq
    exact not_pair_infix_swap hp'_nd hstep (prop_ltr hi hf hff rfl hstart2 r hr rfl)
  · -- Positive literal: `[lV r, rV r] <:+: p'`, so `val (litVar L r) = true`.
    simp only [uLit, vLit, hpol, ↓reduceIte] at hstep
    rcases hy_cases with rfl | rfl
    · simp only [val, decide_eq_true_eq]
      exact ⟨f, hf, hff, hfvar, hy⟩
    · exact (not_pair_infix_swap hp'_nd hstep
        (prop_rtl hi hf hl' hff rfl hlf' hln' hy r hr rfl)).elim

/-! ### Polynomial-time reduction from MONOTONE 3-SAT -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost (polyDrop)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polyLengthLe)
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat (MonotoneThreeSatInstance
  MonotoneThreeSatFeasible monotoneThreeSatDec monotoneThreeSat_npComplete)

private def edgeBits (u v : ℕ) : Bits :=
  delimit (delimit (bitEncode u) ++ bitEncode v)

private theorem bitEncode_edges_eq_flatMap (es : Edges) :
    bitEncode es = es.flatMap fun e => edgeBits e.1 e.2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode es = _
    rw [ih]; rfl

private theorem polyEdge {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun s => edgeBits (u s).length (v s).length) :=
  (polyPack (hu.comp polyLength) (hv.comp polyLength)).comp polyDelimit

private theorem polyAddConst (c : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => List.replicate c false ++ f s) :=
  polyAppend (polyConst (List.replicate c false)) hf

private theorem polyScale (k : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => (List.replicate k (f s)).flatten) := by
  induction k with
  | zero => exact polyConst []
  | succ k ih => simpa [List.replicate_succ] using polyAppend hf ih

private theorem length_scale (k : ℕ) (x : Bits) :
    (List.replicate k x).flatten.length = k * x.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem polyLtLen {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide ((a s).length < (b s).length)) := by
  have h := polyNotB ((polyPair ha hb).comp polyLengthLe)
  have heq : (fun s => decide ((a s).length < (b s).length)) =
      (fun x => !((fun q : Bits × Bits => decide (q.2.length ≤ q.1.length)) ∘
        fun x => (a x, b x)) x) := by
    funext s
    rw [Bool.eq_iff_iff]
    simp
  rw [heq]; exact h

-- Validation of well-formed `MonotoneThreeSatInstance` bitstrings.
private def clauseOK (nBits cBits : Bits) : Bool :=
  frameCountEq (bitEncode (3 : ℕ)) cBits &&
    allF (fun nb lit => decide (Computability.decodeNat (firstFrame lit) <
      Computability.decodeNat nb)) nBits cBits &&
    (allF (fun _ lit => (afterFrame lit).headD false) [] cBits ||
      allF (fun _ lit => !(afterFrame lit).headD false) [] cBits)

private def validMonotone (x : Bits) : Bool :=
  (bitDecode (α := MonotoneThreeSatInstance) x).isSome &&
    allF clauseOK (firstFrame x) (afterFrame x)

private theorem polyDecMonotone : PolyDecodable MonotoneThreeSatInstance :=
  polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))

private theorem isPolyTime_validMonotone : IsPolyTime validMonotone := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hcl : IsPolyTime (fun s => clauseOK (firstFrame s) (afterFrame s)) := by
    have h1 := polyFrameCountEq (polyConst (bitEncode (3 : ℕ))) polyAfterFrame
    have h2 := polyAllF (P := fun nb lit =>
        decide (Computability.decodeNat (firstFrame lit) < Computability.decodeNat nb))
      (polyNatLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      polyFirstFrame polyAfterFrame
    have h3a := polyAllF (P := fun _ lit => (afterFrame lit).headD false)
      (polyHead (polyAfterFrame.comp polyAfterFrame)) (polyConst []) polyAfterFrame
    have h3b := polyAllF (P := fun _ lit => !(afterFrame lit).headD false)
      (polyNotB (polyHead (polyAfterFrame.comp polyAfterFrame))) (polyConst []) polyAfterFrame
    exact IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and h1 h2)
      (IsPolyTime.combine Bool.or h3a h3b)
  exact IsPolyTime.combine Bool.and (polyDecMonotone id hid)
    (polyAllF hcl polyFirstFrame polyAfterFrame)

private theorem validMonotone_iff (x : Bits) :
    validMonotone x = true ↔
      ∃ i : MonotoneThreeSatInstance, bitDecode x = some i ∧ MonotoneThreeSat.WellFormed i := by
  unfold validMonotone
  rw [Bool.and_eq_true]
  cases hd : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp
  | some i =>
    obtain ⟨n, φ⟩ := i
    obtain ⟨hn, hφ⟩ := decode_pair_fields hd
    have hn_eq : Computability.decodeNat (firstFrame x) = n := Option.some.inj hn
    have hcl_eq (cBits : Bits) (c : CNFClause) (hc : bitDecode cBits = some c) :
        clauseOK (firstFrame x) cBits = decide (c.length = 3 ∧ (∀ l ∈ c, l.1 < n) ∧
          ((∀ l ∈ c, l.2 = true) ∨ (∀ l ∈ c, l.2 = false))) := by
      have hlen : frameCountEq (bitEncode (3 : ℕ)) cBits = decide (c.length = 3) := by
        rw [frameCountEq_decode hc, show Computability.decodeNat (bitEncode (3 : ℕ)) = 3 from
          Computability.decode_encodeNat 3]
      have hlt : allF (fun nb lit => decide (Computability.decodeNat (firstFrame lit) <
          Computability.decodeNat nb)) (firstFrame x) cBits = c.all (fun l => decide (l.1 < n)) :=
        allF_decode hc fun b l hb => by
          obtain ⟨h1, _⟩ := decode_pair_fields hb
          rw [Option.some.inj h1, hn_eq]
      have ht : allF (fun _ lit => (afterFrame lit).headD false) [] cBits =
          c.all (fun l => l.2) :=
        allF_decode hc fun b l hb => by
          obtain ⟨_, h2⟩ := decode_pair_fields hb
          rw [bool_eq_of_decode h2]; rfl
      have hf : allF (fun _ lit => !(afterFrame lit).headD false) [] cBits =
          c.all (fun l => !l.2) :=
        allF_decode hc fun b l hb => by
          obtain ⟨_, h2⟩ := decode_pair_fields hb
          rw [bool_eq_of_decode h2]; rfl
      rw [clauseOK, hlen, hlt, ht, hf, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.not_eq_true']
      tauto
    rw [allF_decode hφ hcl_eq]
    simp only [Option.isSome_some, true_and, List.all_eq_true, decide_eq_true_eq,
      Option.some.injEq, exists_eq_left', MonotoneThreeSat.WellFormed]

-- Flattening a decoded CNF bitstring via `unframeBits`.
private theorem bitDecode_unframeBits {r : Bits} {φ : CNF} (h : bitDecode r = some φ) :
    bitDecode (α := List (ℕ × Bool)) (unframeBits r) = some φ.flatten ∧
      (frameMarks r).length = φ.length ∧
      (frameMarks (unframeBits r)).length = φ.flatten.length := by
  have hblocks {α : Type} [BitstringEncoding α] {w : Bits} {as : List α}
      (hw : bitDecode (α := List α) w = some as) :
      ∃ ps : List Bits, w = (ps.map delimit).flatten ∧
        List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
    change (undelimitBlocks w).bind (List.mapM bitDecode) = some as at hw
    obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hw
    exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
      List.mapM_eq_some_iff_forall₂.mp hm⟩
  have hunframe (ps : List Bits) : unframeBits (ps.map delimit).flatten = ps.flatten := by
    induction ps with
    | nil => simp [unframeBits]
    | cons p ps ih =>
      simp only [List.map_cons, List.flatten_cons]
      unfold unframeBits at ih ⊢
      rw [blocks_frame, ih]; simp
  obtain ⟨cs, rfl, hcs⟩ := hblocks h
  rw [hunframe, frameMarks_frames, List.length_replicate, hcs.length_eq]
  suffices aux : ∃ ls : List Bits, cs.flatten = (ls.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode (α := ℕ × Bool) p = some a) ls φ.flatten by
    obtain ⟨ls, heq, hls⟩ := aux
    rw [heq, frameMarks_frames, List.length_replicate, hls.length_eq]
    refine ⟨?_, rfl, rfl⟩
    change (undelimitBlocks (ls.map delimit).flatten).bind (List.mapM bitDecode) = some φ.flatten
    rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
    exact hls
  clear h
  induction hcs with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons hc _ ih =>
    obtain ⟨ls1, rfl, hls1⟩ := hblocks hc
    obtain ⟨ls2, heq2, hls2⟩ := ih
    exact ⟨ls1 ++ ls2, by simp [heq2], List.rel_append hls1 hls2⟩

private theorem isEmpty_iff_nil_of_decode {r : Bits} {φ : CNF} (h : bitDecode r = some φ) :
    r.isEmpty = true ↔ φ = [] := by
  cases φ with
  | nil =>
    change (undelimitBlocks r).bind (List.mapM bitDecode) = some [] at h
    obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
    cases ps with
    | nil =>
      have hr := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
      simp [hr]
    | cons p ps =>
      rw [List.mapM_cons] at hm
      cases h1 : bitDecode (α := CNFClause) p with
      | none => simp [h1] at hm
      | some _ =>
        cases h2 : ps.mapM (bitDecode (α := CNFClause)) with
        | none => simp [h1, h2] at hm
        | some _ => simp [h1, h2] at hm
  | cons c φ' =>
    have hm := (bitDecode_unframeBits h).2.1
    constructor
    · intro he
      rw [List.isEmpty_iff.mp he] at hm
      simp [frameMarks, scan] at hm
    · intro h'; cases h'

-- Bit-level operations on the flattened literal list `lb`.
private def litAtB (lb : Bits) (r : ℕ) : Bits := frameAt (bitEncode r) lb

private def sameVarB (lb : Bits) (r₁ r₂ : ℕ) : Bool :=
  decide (Computability.decodeNat (firstFrame (litAtB lb r₁)) =
    Computability.decodeNat (firstFrame (litAtB lb r₂)))

private def polAtB (lb : Bits) (r : ℕ) : Bool :=
  (afterFrame (litAtB lb r)).headD false

private def isFirstB (lb : Bits) (r : ℕ) : Bool :=
  ((List.range r).flatMap fun r' => if sameVarB lb r' r then [false] else []).isEmpty

private def varIdxB (lb : Bits) (r : ℕ) : Bits :=
  (List.range r).flatMap fun r' => if isFirstB lb r' then [false] else []

private def countPrefixB (P : Bits → ℕ → Bool) (ctx : Bits) (n : ℕ) : Bits :=
  (List.range n).flatMap fun k =>
    if ((List.range (k + 1)).flatMap fun d => if P ctx d then [] else [false]).isEmpty
    then [false] else []

private def firstOccB (lb : Bits) (r : ℕ) : Bits :=
  countPrefixB (fun c d => !sameVarB c d r) lb r

private def nextOccB (lb : Bits) (r : ℕ) : Bits :=
  List.replicate (r + 1) false ++
    countPrefixB (fun c d => !sameVarB c (r + 1 + d) r) lb ((frameMarks lb).length - (r + 1))

private theorem polyLitAtB {lb i : Bits → Bits} (hlb : IsPolyTime lb) (hi : IsPolyTime i) :
    IsPolyTime (fun s => litAtB (lb s) (i s).length) :=
  polyFrameAt (hi.comp polyLength) hlb

private theorem polySameVarB {lb i j : Bits → Bits} (hlb : IsPolyTime lb)
    (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime (fun s => sameVarB (lb s) (i s).length (j s).length) :=
  polyNatEq ((polyLitAtB hlb hi).comp polyFirstFrame) ((polyLitAtB hlb hj).comp polyFirstFrame)

private theorem polyPolAtB {lb i : Bits → Bits} (hlb : IsPolyTime lb) (hi : IsPolyTime i) :
    IsPolyTime (fun s => polAtB (lb s) (i s).length) :=
  polyHead ((polyLitAtB hlb hi).comp polyAfterFrame)

private theorem polyIsFirstB {lb i : Bits → Bits} (hlb : IsPolyTime lb) (hi : IsPolyTime i) :
    IsPolyTime (fun s => isFirstB (lb s) (i s).length) := by
  have h := polyRange
    (f := fun c r' => if sameVarB (firstFrame c) r' (afterFrame c).length then [false] else [])
    (polyIte (polySameVarB (polyFirstFrame.comp polyFirstFrame) polyAfterFrame
        (polyFirstFrame.comp polyAfterFrame))
      (polyConst [false]) (polyConst []))
    (polyPack hlb hi) hi
  convert h.comp polyIsEmpty using 2 with s
  simp [isFirstB]

private theorem polyVarIdxB {lb i : Bits → Bits} (hlb : IsPolyTime lb) (hi : IsPolyTime i) :
    IsPolyTime (fun s => varIdxB (lb s) (i s).length) :=
  polyRange (f := fun c r' => if isFirstB c r' then [false] else [])
    (polyIte (polyIsFirstB polyFirstFrame polyAfterFrame) (polyConst [false]) (polyConst []))
    hlb hi

private theorem polyCountPrefixB {P : Bits → ℕ → Bool}
    (hP : ∀ {c d : Bits → Bits}, IsPolyTime c → IsPolyTime d →
      IsPolyTime (fun s => P (c s) (d s).length))
    {ctx n : Bits → Bits} (hc : IsPolyTime ctx) (hn : IsPolyTime n) :
    IsPolyTime (fun s => countPrefixB P (ctx s) (n s).length) := by
  refine polyRange
    (f := fun c k =>
      if ((List.range (k + 1)).flatMap fun d => if P c d then [] else [false]).isEmpty
      then [false] else [])
    ?_ hc hn
  have hinner := polyRange (f := fun c' d => if P c' d then [] else [false])
    (polyIte (hP polyFirstFrame polyAfterFrame) (polyConst []) (polyConst [false]))
    polyFirstFrame (polyAddConst 1 polyAfterFrame)
  have hinner' : IsPolyTime (fun s =>
      ((List.range ((afterFrame s).length + 1)).flatMap fun d =>
        if P (firstFrame s) d then [] else [false]).isEmpty) := by
    have heq : (fun s => ((List.range ((afterFrame s).length + 1)).flatMap fun d =>
          if P (firstFrame s) d then [] else [false]).isEmpty) =
        (List.isEmpty ∘ fun s =>
          (List.range (List.replicate 1 false ++ afterFrame s).length).flatMap
            fun d => if P (firstFrame s) d then [] else [false]) := by
      funext s; simp
    rw [heq]; exact hinner.comp polyIsEmpty
  exact polyIte hinner' (polyConst [false]) (polyConst [])

private theorem polyFirstOccB {lb i : Bits → Bits} (hlb : IsPolyTime lb) (hi : IsPolyTime i) :
    IsPolyTime (fun s => firstOccB (lb s) (i s).length) := by
  have h := polyCountPrefixB (P := fun c d => !sameVarB (firstFrame c) d (afterFrame c).length)
    (fun {c d} hc hd =>
      polyNotB (polySameVarB (hc.comp polyFirstFrame) hd (hc.comp polyAfterFrame)))
    (polyPack hlb hi) hi
  have heq : (fun s => firstOccB (lb s) (i s).length) =
      (fun s => countPrefixB (fun c d => !sameVarB (firstFrame c) d (afterFrame c).length)
        (delimit (lb s) ++ i s) (i s).length) := by
    funext s; simp [firstOccB, countPrefixB]
  rw [heq]; exact h

private theorem polyNextOccB {lb i : Bits → Bits} (hlb : IsPolyTime lb) (hi : IsPolyTime i) :
    IsPolyTime (fun s => nextOccB (lb s) (i s).length) := by
  have hmarks : IsPolyTime (fun s => frameMarks (lb s)) := hlb.comp (polyScan _ _ _)
  have hrem : IsPolyTime (fun s => (frameMarks (lb s)).drop ((i s).length + 1)) := by
    have h1 := polyDrop (polyAddConst 1 hi) hmarks
    have heq : (fun s => (frameMarks (lb s)).drop ((i s).length + 1)) =
        (fun s => (frameMarks (lb s)).drop (List.replicate 1 false ++ i s).length) := by
      funext s; simp
    rw [heq]; exact h1
  have hcnt := polyCountPrefixB
    (P := fun c d => !sameVarB (firstFrame c) ((afterFrame c).length + 1 + d) (afterFrame c).length)
    (fun {c d} hc hd => by
      have ha := polyAppend (polyAddConst 1 (hc.comp polyAfterFrame)) hd
      have hs := polyNotB (polySameVarB (hc.comp polyFirstFrame) ha (hc.comp polyAfterFrame))
      have heq : (fun s => !sameVarB (firstFrame (c s))
            ((afterFrame (c s)).length + 1 + (d s).length) (afterFrame (c s)).length) =
          (fun s => !sameVarB (firstFrame (c s))
            ((List.replicate 1 false ++ afterFrame (c s)) ++ d s).length
            (afterFrame (c s)).length) := by
        funext s; congr 2; simp only [List.length_append, List.length_replicate]; omega
      rw [heq]; exact hs)
    (polyPack hlb hi) hrem
  have h0 : IsPolyTime (fun s => List.replicate (i s).length false) := by
    simpa [Function.comp_def] using
      hi.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize Polynomial.X)
  have hpref : IsPolyTime (fun s => List.replicate ((i s).length + 1) false) := by
    have heq : (fun s => List.replicate ((i s).length + 1) false) =
        (fun s => List.replicate 1 false ++ List.replicate (i s).length false) := by
      funext s; simp [List.replicate_succ]
    rw [heq]; exact polyAddConst 1 h0
  have hfull := polyAppend hpref hcnt
  have heq : (fun s => nextOccB (lb s) (i s).length) =
      (fun s => List.replicate ((i s).length + 1) false ++
        countPrefixB (fun c d => !sameVarB (firstFrame c) ((afterFrame c).length + 1 + d)
          (afterFrame c).length) (delimit (lb s) ++ i s)
          ((frameMarks (lb s)).drop ((i s).length + 1)).length) := by
    funext s; simp [nextOccB, countPrefixB]
  rw [heq]; exact hfull

-- Agreement of bit-level helpers with the combinatorial functions on a decoded list `L`.
private theorem litAtB_eq {lb : Bits} {L : List (ℕ × Bool)} (h : bitDecode lb = some L)
    {r : ℕ} (hr : r < L.length) :
    Computability.decodeNat (firstFrame (litAtB lb r)) = litVar L r ∧
      polAtB lb r = litPol L r := by
  have hfr : bitDecode (α := ℕ × Bool) (litAtB lb r) = some L[r] := by
    have := frameAt_decode h (j := bitEncode r) (by simpa [Computability.decode_encodeNat] using hr)
    simpa [litAtB, Computability.decode_encodeNat] using this
  obtain ⟨h1, h2⟩ := decode_pair_fields hfr
  rw [litVar, litPol, List.getD_eq_getElem _ _ hr]
  exact ⟨Option.some.inj h1, by rw [polAtB, bool_eq_of_decode h2]; rfl⟩

private theorem sameVarB_eq {lb : Bits} {L : List (ℕ × Bool)} (h : bitDecode lb = some L)
    {r₁ r₂ : ℕ} (h1 : r₁ < L.length) (h2 : r₂ < L.length) :
    sameVarB lb r₁ r₂ = decide (litVar L r₁ = litVar L r₂) := by
  simp [sameVarB, (litAtB_eq h h1).1, (litAtB_eq h h2).1]

private theorem isFirstB_eq {lb : Bits} {L : List (ℕ × Bool)} (h : bitDecode lb = some L)
    {r : ℕ} (hr : r < L.length) : isFirstB lb r = isFirst L r := by
  rw [Bool.eq_iff_iff, isFirstB, List.isEmpty_iff, List.flatMap_eq_nil_iff, isFirst_iff]
  constructor
  · intro hnil r' hr'
    have h0 := hnil r' (List.mem_range.mpr hr')
    rw [sameVarB_eq h (hr'.trans hr) hr] at h0
    split at h0
    · cases h0
    · rename_i hne; simpa using hne
  · intro hall r' hr'
    rw [List.mem_range] at hr'
    rw [sameVarB_eq h (hr'.trans hr) hr]
    simp [hall r' hr']

private theorem length_flatMap_ite_singleton (l : List ℕ) (P : ℕ → Bool) :
    (l.flatMap fun k => if P k then [false] else []).length = (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.filter_cons]
    cases P a <;> simp [Nat.add_comm]

private theorem varIdxB_length {lb : Bits} {L : List (ℕ × Bool)} (h : bitDecode lb = some L)
    {r : ℕ} (hr : r ≤ L.length) : (varIdxB lb r).length = varIdx L r := by
  rw [varIdxB, length_flatMap_ite_singleton, varIdx]
  congr 1
  exact List.filter_congr fun r' hr' => by
    rw [isFirstB_eq h (Nat.lt_of_lt_of_le (List.mem_range.mp hr') hr)]

private theorem countPrefixB_length (P : Bits → ℕ → Bool) (ctx : Bits) (n : ℕ) :
    (countPrefixB P ctx n).length = countPrefix (P ctx) n := by
  rw [countPrefixB, length_flatMap_ite_singleton, countPrefix]
  congr 1
  refine List.filter_congr fun k _ => ?_
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.flatMap_eq_nil_iff, List.all_eq_true]
  constructor
  · intro hnil d hd
    have h0 := hnil d hd
    cases hp : P ctx d
    · simp [hp] at h0
    · rfl
  · intro hall d hd
    simp [hall d hd]

private theorem firstOccB_length {lb : Bits} {L : List (ℕ × Bool)} (h : bitDecode lb = some L)
    {r : ℕ} (hr : r < L.length) : (firstOccB lb r).length = firstOcc L r := by
  rw [firstOccB, countPrefixB_length, firstOcc, countPrefix, countPrefix]
  congr 1
  refine List.filter_congr fun k hk => ?_
  rw [List.mem_range] at hk
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun d hd => ?_
  rw [List.mem_range] at hd
  rw [sameVarB_eq h (by omega) hr]
  simp

private theorem nextOccB_length {lb : Bits} {L : List (ℕ × Bool)} (h : bitDecode lb = some L)
    (hm : (frameMarks lb).length = L.length) {r : ℕ} (hr : r < L.length) :
    (nextOccB lb r).length = nextOcc L r := by
  rw [nextOccB, List.length_append, List.length_replicate, countPrefixB_length, hm, nextOcc]
  congr 1
  rw [countPrefix, countPrefix]
  congr 1
  refine List.filter_congr fun k hk => ?_
  rw [List.mem_range] at hk
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun d hd => ?_
  rw [List.mem_range] at hd
  rw [sameVarB_eq h (by omega) hr]
  simp

-- Bit-level emitters for `toCubic (digraphS L) (digraphT L) (digraphN L) (digraphArcs L)`.
private def emitCap (s t : ℕ) : Bits :=
  (capEdges s t).flatMap fun e => edgeBits e.1 e.2

private def emitBlock (v : ℕ) : Bits :=
  (blockEdges v).flatMap fun e => edgeBits e.1 e.2

private def emitClause (j : ℕ) : Bits :=
  ((clauseArcs j).map fun e => (exitV e.1, entryV e.2)).flatMap fun e => edgeBits e.1 e.2

private def emitLitSeg (lb : Bits) (r : ℕ) : Bits :=
  if polAtB lb r then
    edgeBits (exitV (rV r)) (entryV (lV r)) ++
    edgeBits (exitV (lV r)) (entryV (aV r)) ++
    edgeBits (exitV (bV r)) (entryV (rV r))
  else
    edgeBits (exitV (lV r)) (entryV (rV r)) ++
    edgeBits (exitV (rV r)) (entryV (aV r)) ++
    edgeBits (exitV (bV r)) (entryV (lV r))

private def emitLitLink (lb : Bits) (r : ℕ) : Bits :=
  let M := (frameMarks lb).length
  let vr := (varIdxB lb r).length
  let nxt := (nextOccB lb r).length
  let vf := (varIdxB lb (firstOccB lb r).length).length
  (if isFirstB lb r then
    edgeBits (exitV (topV M vr)) (entryV (lV r)) ++
    edgeBits (exitV (lV r)) (entryV (topV M (vr + 1)))
   else []) ++
  (if decide (nxt < M) then
    edgeBits (exitV (rV r)) (entryV (lV nxt)) ++
    edgeBits (exitV (lV nxt)) (entryV (rV r))
   else
    edgeBits (exitV (topV M vf)) (entryV (rV r)) ++
    edgeBits (exitV (rV r)) (entryV (topV M (vf + 1))))

private def emitGraph (x : Bits) : Bits :=
  let lb := unframeBits (afterFrame x)
  let m := (frameMarks (afterFrame x)).length
  let M := (frameMarks lb).length
  let k := (varIdxB lb M).length
  let s := 4 * M
  let t := 4 * M + k
  let N := 4 * M + k + 1
  delimit (bitEncode (6 * N + 8)) ++
    (emitCap s t ++
     (List.range N).flatMap emitBlock ++
     (List.range m).flatMap emitClause ++
     (List.range M).flatMap (emitLitSeg lb) ++
     (List.range M).flatMap (emitLitLink lb))

private def reduceMonotone (x : Bits) : Bits :=
  if !validMonotone x then bitEncode noCubic
  else if (afterFrame x).isEmpty then bitEncode yesCubic
  else emitGraph x

-- Helper: polynomial-time linear affine combinations on unary lengths.
private theorem polyAffine (a b : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => List.replicate b false ++ (List.replicate a (f s)).flatten) :=
  polyAddConst b (polyScale a hf)

private theorem polyEdgeAffine (a1 b1 a2 b2 : ℕ) {u v : Bits → Bits}
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun s => edgeBits (a1 * (u s).length + b1) (a2 * (v s).length + b2)) := by
  convert polyEdge (polyAffine a1 b1 hu) (polyAffine a2 b2 hv) using 2 with s
  simp only [List.length_append, List.length_replicate, length_scale]
  apply congrArg₂ edgeBits <;> omega

private theorem isPolyTime_emitGraph : IsPolyTime emitGraph := by
  have hlb : IsPolyTime (fun x => unframeBits (afterFrame x)) :=
    polyAfterFrame.comp (polyBlocks _ _ _)
  have hm : IsPolyTime (fun x => frameMarks (afterFrame x)) :=
    polyAfterFrame.comp (polyScan _ _ _)
  have hM : IsPolyTime (fun x => frameMarks (unframeBits (afterFrame x))) :=
    hlb.comp (polyScan _ _ _)
  have hk : IsPolyTime (fun x => varIdxB (unframeBits (afterFrame x))
      (frameMarks (unframeBits (afterFrame x))).length) :=
    polyVarIdxB hlb hM
  have hs : IsPolyTime
      (fun x => (List.replicate 4 (frameMarks (unframeBits (afterFrame x)))).flatten) :=
    polyScale 4 hM
  have ht : IsPolyTime (fun x =>
      (List.replicate 4 (frameMarks (unframeBits (afterFrame x)))).flatten ++
      varIdxB (unframeBits (afterFrame x)) (frameMarks (unframeBits (afterFrame x))).length) :=
    polyAppend hs hk
  have hN : IsPolyTime (fun x => List.replicate 1 false ++
      ((List.replicate 4 (frameMarks (unframeBits (afterFrame x)))).flatten ++
       varIdxB (unframeBits (afterFrame x)) (frameMarks (unframeBits (afterFrame x))).length)) :=
    polyAddConst 1 ht
  have hhdr : IsPolyTime (fun x => delimit (bitEncode
      (6 * (4 * (frameMarks (unframeBits (afterFrame x))).length +
        (varIdxB (unframeBits (afterFrame x))
          (frameMarks (unframeBits (afterFrame x))).length).length + 1) + 8))) := by
    convert ((polyAffine 6 8 hN).comp polyLength).comp polyDelimit using 2 with x
    simp only [Function.comp_apply, List.length_append, List.length_replicate, length_scale]
    congr 2; omega
  have hcap : IsPolyTime (fun x => emitCap
      (4 * (frameMarks (unframeBits (afterFrame x))).length)
      (4 * (frameMarks (unframeBits (afterFrame x))).length +
        (varIdxB (unframeBits (afterFrame x))
          (frameMarks (unframeBits (afterFrame x))).length).length)) := by
    have h0 := polyEdgeAffine 0 0 6 8 (polyConst []) hs
    have h1 := polyEdgeAffine 0 1 6 8 (polyConst []) hs
    have h4 := polyEdgeAffine 0 4 6 13 (polyConst []) ht
    have h5 := polyEdgeAffine 0 5 6 13 (polyConst []) ht
    have hc1 : IsPolyTime (fun _ : Bits => edgeBits 0 2 ++ edgeBits 0 3 ++ edgeBits 1 2 ++
        edgeBits 1 3 ++ edgeBits 2 3) := polyConst _
    have hc2 : IsPolyTime (fun _ : Bits => edgeBits 4 6 ++ edgeBits 4 7 ++ edgeBits 5 6 ++
        edgeBits 5 7 ++ edgeBits 6 7) := polyConst _
    convert polyAppend (polyAppend (polyAppend h0 h1) hc1)
      (polyAppend (polyAppend h4 h5) hc2) using 2 with x
    simp only [emitCap, capEdges, entryV, exitV, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, List.length_append, length_scale,
      Nat.zero_mul, Nat.zero_add]
  have hblk : IsPolyTime (fun x => (List.range
      (4 * (frameMarks (unframeBits (afterFrame x))).length +
        (varIdxB (unframeBits (afterFrame x))
          (frameMarks (unframeBits (afterFrame x))).length).length + 1)).flatMap emitBlock) := by
    have h := polyRange (f := fun _ v => emitBlock v)
      (by
        have hv := polyAfterFrame
        have e1 := polyEdgeAffine 6 8 6 9 hv hv
        have e2 := polyEdgeAffine 6 9 6 10 hv hv
        have e3 := polyEdgeAffine 6 9 6 11 hv hv
        have e4 := polyEdgeAffine 6 10 6 11 hv hv
        have e5 := polyEdgeAffine 6 10 6 12 hv hv
        have e6 := polyEdgeAffine 6 11 6 12 hv hv
        have e7 := polyEdgeAffine 6 12 6 13 hv hv
        convert polyAppend e1 (polyAppend e2 (polyAppend e3 (polyAppend e4
          (polyAppend e5 (polyAppend e6 e7))))) using 2 with s
        simp only [emitBlock, blockEdges, entryV, mid1, mid2, mid3, mid4, exitV,
          List.flatMap_cons, List.flatMap_nil, List.append_nil])
      (polyConst []) hN
    convert h using 2 with x
    simp only [List.length_append, List.length_replicate, length_scale]
    congr 1; congr 1; omega
  have hcls : IsPolyTime
      (fun x => (List.range (frameMarks (afterFrame x)).length).flatMap emitClause) := by
    refine polyRange (f := fun _ j => emitClause j) ?_ (polyConst []) hm
    have hj := polyAfterFrame
    have e1 := polyEdgeAffine 72 13 72 14 hj hj
    have e2 := polyEdgeAffine 72 13 72 32 hj hj
    have e3 := polyEdgeAffine 72 43 72 14 hj hj
    have e4 := polyEdgeAffine 72 37 72 38 hj hj
    have e5 := polyEdgeAffine 72 37 72 56 hj hj
    have e6 := polyEdgeAffine 72 67 72 38 hj hj
    have e7 := polyEdgeAffine 72 61 72 62 hj hj
    have e8 := polyEdgeAffine 72 61 72 8 hj hj
    have e9 := polyEdgeAffine 72 19 72 62 hj hj
    convert polyAppend e1 (polyAppend e2 (polyAppend e3 (polyAppend e4
      (polyAppend e5 (polyAppend e6 (polyAppend e7 (polyAppend e8 e9))))))) using 2 with s
    simp only [emitClause, clauseArcs, aV, bV, exitV, entryV, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    repeat (apply congrArg₂ (· ++ ·); · (apply congrArg₂ edgeBits <;> omega))
    apply congrArg₂ edgeBits <;> omega
  have hseg : IsPolyTime (fun x =>
      (List.range (frameMarks (unframeBits (afterFrame x))).length).flatMap
      (emitLitSeg (unframeBits (afterFrame x)))) := by
    refine polyRange ?_ hlb hM
    have hc := polyFirstFrame
    have hr := polyAfterFrame
    have ht1 := polyEdgeAffine 24 31 24 20 hr hr
    have ht2 := polyEdgeAffine 24 25 24 8 hr hr
    have ht3 := polyEdgeAffine 24 19 24 26 hr hr
    have hf1 := polyEdgeAffine 24 25 24 26 hr hr
    have hf2 := polyEdgeAffine 24 31 24 8 hr hr
    have hf3 := polyEdgeAffine 24 19 24 20 hr hr
    convert polyIte (polyPolAtB hc hr)
      (polyAppend (polyAppend ht1 ht2) ht3)
      (polyAppend (polyAppend hf1 hf2) hf3) using 2 with s
    simp only [emitLitSeg, exitV, entryV, aV, bV, lV, rV]
    split <;>
    · apply congrArg₂ (· ++ ·)
      · apply congrArg₂ (· ++ ·) <;> (apply congrArg₂ edgeBits <;> omega)
      · apply congrArg₂ edgeBits <;> omega
  have hlnk : IsPolyTime (fun x =>
      (List.range (frameMarks (unframeBits (afterFrame x))).length).flatMap
      (emitLitLink (unframeBits (afterFrame x)))) := by
    refine polyRange ?_ hlb hM
    have hc := polyFirstFrame
    have hr := polyAfterFrame
    have hMc : IsPolyTime (fun s => frameMarks (firstFrame s)) := hc.comp (polyScan _ _ _)
    have hvr : IsPolyTime (fun s => varIdxB (firstFrame s) (afterFrame s).length) :=
      polyVarIdxB hc hr
    have hnxt : IsPolyTime (fun s => nextOccB (firstFrame s) (afterFrame s).length) :=
      polyNextOccB hc hr
    have hvf : IsPolyTime (fun s =>
        varIdxB (firstFrame s) (firstOccB (firstFrame s) (afterFrame s).length).length) :=
      polyVarIdxB hc (polyFirstOccB hc hr)
    have htopVr : IsPolyTime (fun s => (List.replicate 4 (frameMarks (firstFrame s))).flatten ++
        varIdxB (firstFrame s) (afterFrame s).length) := polyAppend (polyScale 4 hMc) hvr
    have htopVf : IsPolyTime (fun s => (List.replicate 4 (frameMarks (firstFrame s))).flatten ++
        varIdxB (firstFrame s) (firstOccB (firstFrame s) (afterFrame s).length).length) :=
      polyAppend (polyScale 4 hMc) hvf
    have hp1 : IsPolyTime (fun s =>
        if isFirstB (firstFrame s) (afterFrame s).length then
          edgeBits (exitV (topV (frameMarks (firstFrame s)).length
              (varIdxB (firstFrame s) (afterFrame s).length).length))
            (entryV (lV (afterFrame s).length)) ++
          edgeBits (exitV (lV (afterFrame s).length))
            (entryV (topV (frameMarks (firstFrame s)).length
              ((varIdxB (firstFrame s) (afterFrame s).length).length + 1)))
        else []) := by
      have ea := polyEdgeAffine 6 13 24 20 htopVr hr
      have eb := polyEdgeAffine 24 25 6 14 hr htopVr
      convert polyIte (polyIsFirstB hc hr) (polyAppend ea eb) (polyConst []) using 2 with s
      simp only [exitV, entryV, topV, lV, List.length_append, length_scale]
      split
      · apply congrArg₂ (· ++ ·) <;> (apply congrArg₂ edgeBits <;> omega)
      · rfl
    have hp2 : IsPolyTime (fun s =>
        if decide ((nextOccB (firstFrame s) (afterFrame s).length).length <
            (frameMarks (firstFrame s)).length) then
          edgeBits (exitV (rV (afterFrame s).length))
            (entryV (lV (nextOccB (firstFrame s) (afterFrame s).length).length)) ++
          edgeBits (exitV (lV (nextOccB (firstFrame s) (afterFrame s).length).length))
            (entryV (rV (afterFrame s).length))
        else
          edgeBits (exitV (topV (frameMarks (firstFrame s)).length
              (varIdxB (firstFrame s)
                (firstOccB (firstFrame s) (afterFrame s).length).length).length))
            (entryV (rV (afterFrame s).length)) ++
          edgeBits (exitV (rV (afterFrame s).length))
            (entryV (topV (frameMarks (firstFrame s)).length
              ((varIdxB (firstFrame s)
                (firstOccB (firstFrame s) (afterFrame s).length).length).length + 1)))) := by
      have e1 := polyEdgeAffine 24 31 24 20 hr hnxt
      have e2 := polyEdgeAffine 24 25 24 26 hnxt hr
      have e3 := polyEdgeAffine 6 13 24 26 htopVf hr
      have e4 := polyEdgeAffine 24 31 6 14 hr htopVf
      convert polyIte (polyLtLen hnxt hMc) (polyAppend e1 e2) (polyAppend e3 e4) using 2 with s
      simp only [exitV, entryV, topV, lV, rV, List.length_append, length_scale]
      split <;> (apply congrArg₂ (· ++ ·) <;> (congr 1 <;> omega))
    exact polyAppend hp1 hp2
  exact polyAppend hhdr (polyAppend (polyAppend (polyAppend (polyAppend hcap hblk) hcls) hseg) hlnk)

private theorem isPolyTime_reduceMonotone : IsPolyTime reduceMonotone :=
  polyIte (polyNotB isPolyTime_validMonotone) (polyConst (bitEncode noCubic))
    (polyIte (polyAfterFrame.comp polyIsEmpty)
      (polyConst (bitEncode yesCubic)) isPolyTime_emitGraph)

private theorem emitGraph_eq {x : Bits} {n : ℕ} {φ : CNF}
    (hx : bitDecode (α := MonotoneThreeSatInstance) x = some (n, φ))
    (h3 : ∀ c ∈ φ, c.length = 3) :
    let L := φ.flatten
    emitGraph x = bitEncode (toCubic (digraphS L) (digraphT L) (digraphN L) (digraphArcs L)) := by
  intro L
  obtain ⟨_, hφ⟩ := decode_pair_fields hx
  obtain ⟨hlb, hm, hM⟩ := bitDecode_unframeBits hφ
  have hL3 : L.length = 3 * φ.length := flatten_triples_length h3
  have hdiv : L.length / 3 = φ.length := by omega
  have hk : (varIdxB (unframeBits (afterFrame x)) L.length).length = numVars L :=
    varIdxB_length hlb le_rfl
  have hseg_eq (r : ℕ) (hr : r < L.length) :
      emitLitSeg (unframeBits (afterFrame x)) r =
        ((litSegArcs L r).map fun e =>
          (exitV e.1, entryV e.2)).flatMap fun e => edgeBits e.1 e.2 := by
    rw [emitLitSeg, (litAtB_eq hlb hr).2, litSegArcs]
    cases litPol L r <;> simp [List.append_assoc]
  have hlnk_eq (r : ℕ) (hr : r < L.length) :
      emitLitLink (unframeBits (afterFrame x)) r =
        ((litLinkArcs L r).map fun e =>
          (exitV e.1, entryV e.2)).flatMap fun e => edgeBits e.1 e.2 := by
    have hfirst := isFirstB_eq hlb hr
    have hvr := varIdxB_length hlb hr.le
    have hnxt := nextOccB_length hlb hM hr
    have hfocc := firstOccB_length hlb hr
    have hvf := varIdxB_length hlb (Nat.le_trans (firstOcc_spec L r).1 hr.le)
    unfold emitLitLink litLinkArcs
    dsimp only
    rw [hM, hfirst, hvr, hnxt, hfocc, hvf, List.map_append, List.flatMap_append]
    congr 1
    · cases isFirst L r <;> simp [L]
    · by_cases hlt : nextOcc φ.flatten r < φ.flatten.length
      · simp only [L, hlt, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
      · simp only [L, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change emitGraph x = delimit (bitEncode (6 * digraphN L + 8)) ++
    bitEncode (capEdges (digraphS L) (digraphT L) ++ (List.range (digraphN L)).flatMap blockEdges ++
      (digraphArcs L).map fun e => (exitV e.1, entryV e.2))
  rw [bitEncode_edges_eq_flatMap, digraphArcs, List.map_append, List.map_append,
    List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    List.map_flatMap, List.map_flatMap, List.map_flatMap, List.flatMap_assoc, List.flatMap_assoc,
    List.flatMap_assoc, List.flatMap_assoc]
  have hseg_all : (List.range L.length).flatMap (emitLitSeg (unframeBits (afterFrame x))) =
      (List.range L.length).flatMap fun r =>
        ((litSegArcs L r).map fun e => (exitV e.1, entryV e.2)).flatMap fun e => edgeBits e.1 e.2 :=
    List.flatMap_congr fun r hr => hseg_eq r (List.mem_range.mp hr)
  have hlnk_all : (List.range L.length).flatMap (emitLitLink (unframeBits (afterFrame x))) =
      (List.range L.length).flatMap fun r =>
        ((litLinkArcs L r).map fun e =>
          (exitV e.1, entryV e.2)).flatMap fun e => edgeBits e.1 e.2 :=
    List.flatMap_congr fun r hr => hlnk_eq r (List.mem_range.mp hr)
  unfold emitGraph
  dsimp only
  rw [hm, hM, hk, hseg_all, hlnk_all, ← hdiv]
  simp only [emitCap, digraphS, digraphT, digraphN, topV, Nat.add_zero,
    List.flatMap_map, List.append_assoc]
  rfl

private theorem reduceMonotone_correct (x : Bits) :
    monotoneThreeSatDec x = hamiltonianPathCubicDec (reduceMonotone x) := by
  classical
  unfold reduceMonotone
  by_cases hv : validMonotone x = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨n, φ⟩, hx, hwf⟩ := (validMonotone_iff x).mp hv
    obtain ⟨_, hφ⟩ := decode_pair_fields hx
    have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc => (hwf c hc).1
    by_cases he : (afterFrame x).isEmpty = true
    · simp only [he, ↓reduceIte, dec_yesCubic]
      obtain rfl : φ = [] := (isEmpty_iff_nil_of_decode hφ).mp he
      simp only [monotoneThreeSatDec, hx, decide_eq_true_eq]
      exact ⟨hwf, List.replicate n false, List.length_replicate, CNF.satisfies_nil _⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hne : φ ≠ [] := fun h => he ((isEmpty_iff_nil_of_decode hφ).mpr h)
      let L := φ.flatten
      have hL3 : L.length = 3 * φ.length := flatten_triples_length h3
      have hM : 0 < L.length := by
        cases φ with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp at hL3; omega
      have hdiv : L.length % 3 = 0 := by omega
      have hD := digraph_cubicDigraph hM hdiv
      have hcw : CubicWellFormed (toCubic (digraphS L) (digraphT L) (digraphN L) (digraphArcs L)) :=
        ⟨toCubic_wf hD, toCubic_regular hD⟩
      have hemit : emitGraph x =
          bitEncode (toCubic (digraphS L) (digraphT L) (digraphN L) (digraphArcs L)) :=
        emitGraph_eq hx h3
      rw [hemit, monotoneThreeSatDec, hx, hamiltonianPathCubicDec, bitDecode_bitEncode,
        Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, hwf, hcw, true_and]
      constructor
      · rintro ⟨assign, _, hsat⟩
        have hsat' : ∀ j < φ.length,
            ∃ p < 3, assign.getD (litVar L (3 * j + p)) false = litPol L (3 * j + p) :=
          (satisfies_iff_flatten h3 (fun x => assign.getD x false)).mp hsat
        obtain ⟨p, hp⟩ := digraph_forward (L := L) (val := fun x => assign.getD x false)
          hM hdiv (fun j hj => hsat' j (by omega))
        exact toCubic_expand hD hp
      · intro hfeas
        obtain ⟨p, hp⟩ := toCubic_contract hD hfeas
        obtain ⟨val, hsat⟩ := digraph_backward hM hdiv hp
        have hsat' : CNF.Satisfies val φ :=
          (satisfies_iff_flatten h3 val).mpr (fun j hj => hsat j (by omega))
        refine ⟨(List.range n).map val, by simp, ?_⟩
        rw [CNF.satisfies_def] at hsat' ⊢
        intro c hc
        rw [CNFClause.satisfies_def]
        obtain ⟨l, hl, hvl⟩ := CNFClause.satisfies_def.mp (hsat' c hc)
        have hln : l.1 < n := (hwf c hc).2.1 l hl
        refine ⟨l, hl, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simpa using hln)]
        simpa using hvl
  · have hvf : validMonotone x = false := Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.not_false, ↓reduceIte, dec_noCubic]
    unfold monotoneThreeSatDec
    cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
    | none => rfl
    | some i =>
      have hnw : ¬ MonotoneThreeSat.WellFormed i := fun hw =>
        hv ((validMonotone_iff x).mpr ⟨i, hx, hw⟩)
      simp [hnw]

/-- **SAT reduces to HAMILTONIAN PATH on cubic graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT39], comment; Garey, Johnson
and Tarjan (1976); ISGCI (`gc_1100`). -/
public theorem satDec_polyManyOneRed_hamiltonianPathCubic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianPathCubicDec := by
  obtain ⟨f, hf, hfg⟩ := monotoneThreeSat_npComplete.2 Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨reduceMonotone ∘ f, hf.comp isPolyTime_reduceMonotone,
    fun x => (hfg x).trans (reduceMonotone_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic

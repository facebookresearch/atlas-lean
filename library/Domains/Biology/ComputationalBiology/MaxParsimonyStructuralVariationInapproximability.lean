/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.DenseSATInNP
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Algebra.BigOperators.Fin

/-!
# Haploid MPSV-CR is hard to approximate within $n^{1 - \varepsilon}$

This file proves the theorem `haploid_not_approximable` of the namespace
`WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted`: unless
$\mathrm{P} = \mathrm{NP}$, for every $\varepsilon > 0$ no polynomial-time algorithm returns, on
every instance with $n \ge 1$ clusters, a satisfiable set of clusters of cost at most
$n^{1 - \varepsilon}$ times the optimum, for a haploid genome and weights $k = l = 1$.

The number $n$ counts the clusters only, so copies of a read widen a gap without changing $n$.
The proof reduces from dense CNF satisfiability (`Cslib.Complexity.DenseSAT.denseSatDec`), which
is NP-complete (`Cslib.Complexity.CookLevin.Hardness.denseSatDec_npComplete`).

* **The instance.** A dense formula `w` has its variables among $x_0, \dots, x_{m-1}$,
  $m = |w| + 1$. Its instance has $n = 2m + 2$ clusters, cluster $i$ consisting of the alignment
  $i$: a switch $0$, a bonus $1$, and a cluster $2 + 2j + b$ for each literal $x_j = b$. The
  switch conflicts with the bonus, and the two literals of each variable conflict. The reads are
  $M = (2|w| + 6)^2$ copies of a read covered by the bonus only, and $N = (2|w| + 6)^3$ copies of
  a read for each clause, covered by the switch and by the clusters of the clause's literals.
* **The gap.** If the formula is satisfiable, a satisfying assignment with the bonus costs at most
  $m + 1$, while a satisfiable set with the switch cannot contain the bonus, which conflicts with
  it, and so leaves the $M > n (m + 1)$ bonus reads uncovered. If the formula is not satisfiable,
  the switch alone costs $1 + M$, while a satisfiable set without the switch leaves the
  $N > n (M + 1)$ copies of some clause read uncovered. As $n^{1 - \varepsilon} \le n$, the set that
  a polynomial-time $n^{1 - \varepsilon}$-approximation algorithm returns omits the switch exactly
  when the formula is satisfiable (`sat_iff_not_mem`), so such an algorithm would decide
  `denseSatDec` in polynomial time.
* **Polynomial time.** Whether a list of numbers omits $0$ is read off its encoding by a
  finite-state scan. The encoding of the instance is written by finite-state scans of
  `Cslib.Complexity.PolynomialEncoding.StreamScan` and by two machines run by
  `Cslib.Complexity.Host`: one repeats a word once per bit of another, the other writes the clause
  reads, keeping the slot index in binary. The counts $M$ and $N$ are lengths of repeated padding
  words; the clusters and the conflicts are scans of the clause reads of the formula with one
  clause holding the negative literal of every variable.

## References

* F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and
  S. C. Sahinalp, *Next-generation VariationHunter: combinatorial algorithms for transposon
  insertion discovery*, Bioinformatics 26 (2010), i350–i357,
  <https://doi.org/10.1093/bioinformatics/btq216>, PMCID PMC2881400: Section 4.2.1 and
  Theorem 4.1. The theorem's docstring credits the source's proof, an approximation-preserving
  reduction from minimum independent dominating set (Supplementary Material, Section 2). The
  proof here does not follow it: its gap reduction from satisfiability is derived here.
-/

namespace Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation.Inapproximability

/-! ### The instance and the gap -/

section Gap

open Finset Cslib.Complexity.DenseSAT

/-- The variable bound `|w| + 1`: every slot index of the formula decoded from `w` is below it. -/
def vb (w : List Bool) : ℕ := w.length + 1

/-- The number of clusters, `2 vb + 2`. -/
def ncl (w : List Bool) : ℕ := 2 * vb w + 2

/-- The length `2 |w| + 6` of the padding word whose powers count the copies of reads. -/
def pad (w : List Bool) : ℕ := 2 * w.length + 6

/-- The number of copies of the read of the bonus cluster. -/
def mB (w : List Bool) : ℕ := pad w ^ 2

/-- The number of copies of each clause read. -/
def nC (w : List Bool) : ℕ := pad w ^ 3

/-- The label of the literal `x_j = b`, which is also the index of its cluster. -/
def lab (j : ℕ) (b : Bool) : ℕ := 2 + 2 * j + if b then 1 else 0

/-- The labels of the literals of a dense clause whose first slot is slot `j`. -/
def litIds : ℕ → Clause → List ℕ
  | _, [] => []
  | j, none :: c => litIds (j + 1) c
  | j, some b :: c => lab j b :: litIds (j + 1) c

/-- Every element of a list, twice. -/
def dbl (l : List ℕ) : List ℕ := l.flatMap fun x => [x, x]

/-- The read of a clause: the label `0` of the switch cluster, then the labels of the clause's
literals, each twice. -/
def readD (c : Clause) : List ℕ := 0 :: dbl (litIds 0 c)

/-- The reads: `mB` copies of the bonus read `[1]`, then `nC` copies of the list of the clause
reads. -/
def reads (w : List Bool) : List (List ℕ) :=
  List.replicate (mB w) [1] ++ (List.replicate (nC w) ((decodeCNF w).map readD)).flatten

theorem mem_readD {c : Clause} {x : ℕ} : x ∈ readD c ↔ x = 0 ∨ x ∈ litIds 0 c := by
  simp [readD, dbl]

theorem ncl_mul_lt_mB (w : List Bool) : ncl w * (vb w + 1) < mB w := by
  unfold ncl vb mB pad; nlinarith

theorem ncl_mul_lt_nC (w : List Bool) : ncl w * (mB w + 1) < nC w := by
  unfold ncl vb mB nC pad; nlinarith

/-- The clusters `0, …, ncl - 1`, cluster `i` consisting of the alignment `i`: the switch `0`,
the bonus `1` and the literal clusters `lab j b`. -/
def clusters (w : List Bool) : List (List ℕ) := (List.range (ncl w)).map fun i => [i]

/-- The conflicting pairs: the switch and the bonus, and the two literals of each variable. -/
def conflicts (w : List Bool) : List (ℕ × ℕ) :=
  (0, 1) :: (List.range (vb w)).map fun j => (lab j false, lab j true)

/-- The MPSV-CR instance of a dense formula. -/
def inst (w : List Bool) : RawInstance := (reads w, clusters w, conflicts w)

theorem lab_lt {w : List Bool} {j : ℕ} (hj : j < vb w) (b : Bool) : lab j b < ncl w := by
  unfold lab ncl; split_ifs <;> omega

theorem mem_litIds {j t : ℕ} {c : Clause} :
    t ∈ litIds j c ↔ ∃ i b, c[i]? = some (some b) ∧ t = lab (j + i) b := by
  induction c generalizing j with
  | nil => simp [litIds]
  | cons s c ih =>
    cases s with
    | none =>
      rw [litIds, ih]
      constructor
      · rintro ⟨i, b, h1, rfl⟩
        exact ⟨i + 1, b, by simpa using h1, by rw [show j + (i + 1) = j + 1 + i by omega]⟩
      · rintro ⟨i, b, h1, rfl⟩
        cases i with
        | zero => simp at h1
        | succ i => exact ⟨i, b, by simpa using h1, by rw [show j + (i + 1) = j + 1 + i by omega]⟩
    | some b =>
      rw [litIds, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, b', h1, rfl⟩)
        · exact ⟨0, b, by simp, by simp⟩
        · exact ⟨i + 1, b', by simpa using h1, by rw [show j + (i + 1) = j + 1 + i by omega]⟩
      · rintro ⟨i, b', h1, rfl⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
          subst h1
          left; simp
        | succ i =>
          right
          exact ⟨i, b', by simpa using h1, by rw [show j + (i + 1) = j + 1 + i by omega]⟩

theorem length_clusters (w : List Bool) : (inst w).2.1.length = ncl w := by
  simp [inst, clusters]

private theorem getElem_range_singleton {l : List (List ℕ)} {n : ℕ}
    (hl : l = (List.range n).map fun i => [i]) (j : Fin l.length) : l[j] = [j.1] := by
  subst hl
  simp

theorem clusters_getElem (w : List Bool) (j : Fin (inst w).2.1.length) :
    (inst w).2.1[j] = [j.1] :=
  getElem_range_singleton (n := ncl w) rfl j

/-- A cluster covers a read exactly when the read lists the cluster's index. -/
theorem covers_iff (w : List Bool) (V : Fin (inst w).2.1.length) (pe : Fin (inst w).1.length) :
    (inst w).toInstance.Covers V pe ↔ V.1 ∈ (inst w).1[pe] := by
  simp only [Instance.Covers, RawInstance.toInstance, clusters_getElem, List.mem_toFinset,
    List.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro h; exact ⟨V.1, h, rfl⟩

/-- The number of reads no cluster of `SC` covers, as a sum over the list of reads. -/
theorem uncovered_eq_sum (w : List Bool) (SC : Finset (Fin (inst w).2.1.length)) :
    (inst w).toInstance.uncovered SC =
      ((inst w).1.map fun r => if ∃ V ∈ SC, V.1 ∈ r then 0 else 1).sum := by
  unfold Instance.uncovered Instance.delta
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun pe _ => ?_
  by_cases hc : ∃ V ∈ SC, (inst w).toInstance.Covers V pe
  · obtain ⟨V, hV, h⟩ := hc
    rw [ite_eq_left ⟨V, hV, h⟩, ite_eq_left ⟨V, hV, (covers_iff w V pe).1 h⟩]
  · rw [ite_eq_right hc, ite_eq_right fun ⟨V, hV, h⟩ => hc ⟨V, hV, (covers_iff w V pe).2 h⟩]

theorem cost_eq (w : List Bool) (SC : Finset (Fin (inst w).2.1.length)) :
    (inst w).toInstance.cost 1 1 SC = SC.card + (inst w).toInstance.uncovered SC := by
  simp [Instance.cost]

/-- Slot indices are below the variable bound. -/
theorem lt_vb_of_getElem {w : List Bool} {c : Clause} (hc : c ∈ decodeCNF w) {i : ℕ}
    {s : Option Bool} (h : c[i]? = some s) : i < vb w := by
  have hlen := length_le_of_mem_decodeAux w [] c hc
  have hi := (List.getElem?_eq_some_iff.1 h).1
  simp only [List.length_nil, zero_add] at hlen
  unfold vb
  omega

theorem conflict_adj (w : List Bool) {u v : ℕ} (huv : u ≠ v) (h : (u, v) ∈ (inst w).2.2)
    (hu : u < (inst w).2.1.length) (hv : v < (inst w).2.1.length) :
    (inst w).conflictGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [RawInstance.conflictGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq]
  exact ⟨huv, Or.inl h⟩

/-- The pairs of conflicting clusters. -/
theorem adj_iff (w : List Bool) (u v : Fin (inst w).2.1.length) :
    (inst w).conflictGraph.Adj u v ↔
      u ≠ v ∧ ((u.1, v.1) ∈ (inst w).2.2 ∨ (v.1, u.1) ∈ (inst w).2.2) := by
  simp [RawInstance.conflictGraph, SimpleGraph.fromRel_adj]

theorem mem_conflicts_iff (w : List Bool) (u v : ℕ) :
    (u, v) ∈ (inst w).2.2 ↔ (u = 0 ∧ v = 1) ∨ ∃ j < vb w, u = lab j false ∧ v = lab j true := by
  simp only [inst, conflicts, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨j, hj, he1, he2⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨j, hj, he1.symm, he2.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨j, hj, rfl, rfl⟩

theorem lab_inj {j j' : ℕ} {b b' : Bool} (h : lab j b = lab j' b') : j = j' ∧ b = b' := by
  unfold lab at h
  cases b <;> cases b' <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at h <;>
    first | exact ⟨by omega, rfl⟩ | (exfalso; omega)

theorem lab_ne_zero (j : ℕ) (b : Bool) : lab j b ≠ 0 := by unfold lab; omega

theorem lab_ne_one (j : ℕ) (b : Bool) : lab j b ≠ 1 := by unfold lab; split_ifs <;> omega

theorem rpow_le_self_of_one_le {n : ℝ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) : n ^ (1 - ε) ≤ n := by
  calc n ^ (1 - ε) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    _ = n := Real.rpow_one n

section

variable (w : List Bool)

/-- The uncovered-read indicator of a read for a set of clusters. -/
def unc (SC : Finset (Fin (inst w).2.1.length)) (r : List ℕ) : ℕ :=
  if ∃ V ∈ SC, V.1 ∈ r then 0 else 1

theorem unc_readD (SC : Finset (Fin (inst w).2.1.length)) (c : Clause) :
    unc w SC (readD c) = unc w SC (0 :: litIds 0 c) := by
  unfold unc
  congr 1
  apply propext
  constructor
  · rintro ⟨V, hV, h⟩
    exact ⟨V, hV, by rcases mem_readD.1 h with h | h <;> simp [h]⟩
  · rintro ⟨V, hV, h⟩
    refine ⟨V, hV, mem_readD.2 ?_⟩
    rcases List.mem_cons.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem uncovered_eq (SC : Finset (Fin (inst w).2.1.length)) :
    (inst w).toInstance.uncovered SC =
      mB w * unc w SC [1] +
        ((decodeCNF w).map fun c => nC w * unc w SC (0 :: litIds 0 c)).sum := by
  rw [uncovered_eq_sum]
  change ((reads w).map (unc w SC)).sum = _
  simp only [reads, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    smul_eq_mul, List.map_flatten, List.sum_flatten, List.map_map]
  congr 1
  rw [← List.sum_map_mul_left]
  simp [unc_readD]

theorem mB_le_uncovered {SC : Finset (Fin (inst w).2.1.length)} (h : unc w SC [1] = 1) :
    mB w ≤ (inst w).toInstance.uncovered SC := by
  rw [uncovered_eq, h]
  omega

theorem nC_le_uncovered {SC : Finset (Fin (inst w).2.1.length)} {c : Clause}
    (hc : c ∈ decodeCNF w) (h : unc w SC (0 :: litIds 0 c) = 1) :
    nC w ≤ (inst w).toInstance.uncovered SC := by
  rw [uncovered_eq]
  have hmem : nC w * unc w SC (0 :: litIds 0 c) ∈
      (decodeCNF w).map fun c => nC w * unc w SC (0 :: litIds 0 c) :=
    List.mem_map_of_mem hc
  have := List.le_sum_of_mem hmem
  rw [h, mul_one] at this
  omega

theorem one_le_ncl : 1 ≤ ((inst w).2.1.length : ℝ) := by
  rw [length_clusters]; unfold ncl; norm_cast; omega

/-- The cluster of index `i < ncl`. -/
def cl (i : ℕ) (hi : i < ncl w) : Fin (inst w).2.1.length := ⟨i, by rw [length_clusters]; exact hi⟩

theorem isSatisfiable_iff (SC : Finset (Fin (inst w).2.1.length)) :
    (inst w).toInstance.IsSatisfiable 1 (inst w).conflictGraph SC ↔
      ∀ u ∈ SC, ∀ v ∈ SC, (u.1, v.1) ∉ (inst w).2.2 := by
  rw [Instance.isSatisfiable_one_iff]
  constructor
  · rintro ⟨-, hind⟩ u hu v hv huv
    have hne : u ≠ v := by
      intro h
      subst h
      rcases (mem_conflicts_iff w _ _).1 huv with ⟨h0, h1⟩ | ⟨j, -, h0, h1⟩
      · omega
      · rw [h0] at h1; exact absurd (lab_inj h1).2 (by decide)
    exact hind hu hv hne ((adj_iff w u v).2 ⟨hne, Or.inl huv⟩)
  · intro h
    refine ⟨fun x _ => by simp [RawInstance.toInstance], fun u hu v hv hne hadj => ?_⟩
    rcases ((adj_iff w u v).1 hadj).2 with h1 | h1
    · exact h u hu v hv h1
    · exact h v hv u hu h1

/-- A satisfiable set of clusters covering every clause read, without the switch, gives a
satisfying assignment. -/
theorem sat_of_covers {SC : Finset (Fin (inst w).2.1.length)}
    (hsat : ∀ u ∈ SC, ∀ v ∈ SC, (u.1, v.1) ∉ (inst w).2.2)
    (h0 : ∀ V ∈ SC, V.1 ≠ 0)
    (hcov : ∀ c ∈ decodeCNF w, unc w SC (0 :: litIds 0 c) = 0) : SAT w := by
  refine ⟨(List.range (vb w)).map fun j => decide (∃ V ∈ SC, V.1 = lab j true), fun c hc => ?_⟩
  have h := hcov c hc
  unfold unc at h
  split_ifs at h with hex
  obtain ⟨V, hV, hmem⟩ := hex
  rcases List.mem_cons.1 hmem with h1 | h1
  · exact absurd h1 (h0 V hV)
  obtain ⟨i, b, hi, hlab⟩ := mem_litIds.1 h1
  rw [zero_add] at hlab
  have hiv := lt_vb_of_getElem hc hi
  refine ⟨i, b, hi, ?_⟩
  rw [List.getElem?_map, List.getElem?_range hiv, Option.map_some, Option.some.injEq]
  cases b with
  | true => exact decide_eq_true ⟨V, hV, hlab⟩
  | false =>
    refine decide_eq_false ?_
    rintro ⟨U, hU, hUl⟩
    refine hsat V hV U hU ?_
    rw [hlab, hUl, mem_conflicts_iff]
    exact Or.inr ⟨i, hiv, rfl, rfl⟩

theorem mem_solutionOf {L : List ℕ} {V : Fin (inst w).2.1.length} :
    V ∈ (inst w).solutionOf L ↔ V.1 ∈ L := by
  simp [RawInstance.solutionOf]

theorem unc_le_one (SC : Finset (Fin (inst w).2.1.length)) (r : List ℕ) : unc w SC r ≤ 1 := by
  unfold unc; split_ifs <;> omega

/-- The clusters of an assignment, with the bonus cluster. -/
def yesSet (a : List Bool) : Finset (Fin (inst w).2.1.length) :=
  insert (cl w 1 (by unfold ncl; omega))
    ((univ : Finset (Fin (vb w))).image fun j => cl w (lab j.1 (a.getD j.1 false)) (lab_lt j.2 _))

theorem yesSet_card (a : List Bool) : (yesSet w a).card ≤ vb w + 1 := by
  unfold yesSet
  calc _ ≤ ((univ : Finset (Fin (vb w))).image fun j =>
          cl w (lab j.1 (a.getD j.1 false)) (lab_lt j.2 _)).card + 1 := card_insert_le _ _
    _ ≤ (univ : Finset (Fin (vb w))).card + 1 := by gcongr; exact card_image_le
    _ = vb w + 1 := by simp

theorem mem_yesSet {a : List Bool} {V : Fin (inst w).2.1.length} :
    V ∈ yesSet w a ↔ V.1 = 1 ∨ ∃ j < vb w, V.1 = lab j (a.getD j false) := by
  unfold yesSet
  simp only [mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j.1, j.2, rfl⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr ⟨⟨j, hj⟩, Fin.ext h.symm⟩

theorem yesSet_sat (a : List Bool) :
    ∀ u ∈ yesSet w a, ∀ v ∈ yesSet w a, (u.1, v.1) ∉ (inst w).2.2 := by
  intro u hu v hv huv
  rw [mem_yesSet] at hu hv
  rcases (mem_conflicts_iff w _ _).1 huv with ⟨h0, -⟩ | ⟨j, -, h0, h1⟩
  · rcases hu with h | ⟨j, -, h⟩
    · omega
    · exact lab_ne_zero _ _ (h ▸ h0)
  · rcases hu with h | ⟨j', -, h⟩
    · exact lab_ne_one j false (h0 ▸ h)
    rcases hv with h' | ⟨j'', -, h'⟩
    · exact lab_ne_one j true (h1 ▸ h')
    obtain ⟨rfl, ha⟩ := lab_inj (h0.symm.trans h)
    obtain ⟨rfl, ha'⟩ := lab_inj (h1.symm.trans h')
    rw [← ha] at ha'
    exact absurd ha' (by decide)

theorem yesSet_uncovered {a : List Bool} (ha : cnfSat (decodeCNF w) a) :
    (inst w).toInstance.uncovered (yesSet w a) = 0 := by
  rw [uncovered_eq]
  have h1 : unc w (yesSet w a) [1] = 0 := by
    unfold unc
    rw [ite_eq_left ⟨cl w 1 (by unfold ncl; omega), (mem_yesSet w).2 (Or.inl rfl), by simp [cl]⟩]
  have h2 : ∀ c ∈ decodeCNF w, unc w (yesSet w a) (0 :: litIds 0 c) = 0 := by
    intro c hc
    obtain ⟨i, b, hi, hai⟩ := ha c hc
    have hiv := lt_vb_of_getElem hc hi
    have hab : a.getD i false = b := by simp [List.getD_eq_getElem?_getD, hai]
    unfold unc
    refine ite_eq_left ⟨cl w (lab i b) (lab_lt hiv b), (mem_yesSet w).2 (Or.inr ⟨i, hiv, ?_⟩), ?_⟩
    · simp only [cl, hab]
    · simp only [cl, List.mem_cons]
      exact Or.inr (mem_litIds.2 ⟨i, b, hi, by simp⟩)
  rw [h1, mul_zero, zero_add, List.sum_eq_zero]
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  rw [h2 c hc, mul_zero]

theorem cast_ncl : ((inst w).2.1.length : ℝ) = (ncl w : ℝ) := by rw [length_clusters]

/-- **The gap, satisfiable case.** For `ε > 0`, an `n^{1-ε}`-approximate solution of the instance of
a satisfiable formula does not contain the switch cluster `0`. -/
theorem gap_yes {L : List ℕ} {ε : ℝ} (hε : 0 < ε)
    (hsat : (inst w).toInstance.IsSatisfiable 1 (inst w).conflictGraph ((inst w).solutionOf L))
    (happ : ∀ SC, (inst w).toInstance.IsSatisfiable 1 (inst w).conflictGraph SC →
      (inst w).toInstance.cost 1 1 ((inst w).solutionOf L) ≤
        ((inst w).2.1.length : ℝ) ^ (1 - ε) * (inst w).toInstance.cost 1 1 SC)
    (hS : SAT w) : 0 ∉ L := by
  obtain ⟨a, ha⟩ := hS
  have hind := (isSatisfiable_iff w _).1 hsat
  have h1 := happ (yesSet w a) ((isSatisfiable_iff w _).2 (yesSet_sat w a))
  rw [cost_eq, cost_eq, yesSet_uncovered w ha] at h1
  have hcard : ((yesSet w a).card : ℝ) ≤ vb w + 1 := by exact_mod_cast yesSet_card w a
  have hpow := rpow_le_self_of_one_le (one_le_ncl w) hε
  have hb : ((inst w).2.1.length : ℝ) ^ (1 - ε) * ((yesSet w a).card + (0 : ℕ)) ≤
      (ncl w : ℝ) * (vb w + 1) := by
    rw [← cast_ncl, Nat.cast_zero, add_zero]
    exact mul_le_mul hpow hcard (Nat.cast_nonneg _) (by linarith)
  intro h0
  have h0' : cl w 0 (by unfold ncl; omega) ∈ (inst w).solutionOf L := (mem_solutionOf w).2 h0
  have hone : 1 ∉ L := by
    intro h1L
    have h1' : cl w 1 (by unfold ncl; omega) ∈ (inst w).solutionOf L := (mem_solutionOf w).2 h1L
    exact hind _ h0' _ h1' ((mem_conflicts_iff w 0 1).2 (Or.inl ⟨rfl, rfl⟩))
  have hunc : unc w ((inst w).solutionOf L) [1] = 1 := by
    unfold unc
    refine ite_eq_right fun ⟨V, hV, hmem⟩ => hone ?_
    rw [List.mem_singleton] at hmem
    exact hmem ▸ (mem_solutionOf w).1 hV
  have hge := mB_le_uncovered w hunc
  have hge' : (mB w : ℝ) ≤ (inst w).toInstance.uncovered ((inst w).solutionOf L) := by
    exact_mod_cast hge
  have hmB : (ncl w : ℝ) * (vb w + 1) + 1 ≤ mB w := by
    have := ncl_mul_lt_mB w
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((inst w).solutionOf L).card := Nat.cast_nonneg _
  linarith

/-- **The gap, unsatisfiable case.** For `ε > 0`, an `n^{1-ε}`-approximate solution of the instance
of an unsatisfiable formula contains the switch cluster `0`. -/
theorem gap_no {L : List ℕ} {ε : ℝ} (hε : 0 < ε)
    (hsat : (inst w).toInstance.IsSatisfiable 1 (inst w).conflictGraph ((inst w).solutionOf L))
    (happ : ∀ SC, (inst w).toInstance.IsSatisfiable 1 (inst w).conflictGraph SC →
      (inst w).toInstance.cost 1 1 ((inst w).solutionOf L) ≤
        ((inst w).2.1.length : ℝ) ^ (1 - ε) * (inst w).toInstance.cost 1 1 SC)
    (hS : ¬ SAT w) : 0 ∈ L := by
  have hind := (isSatisfiable_iff w _).1 hsat
  set s0 := cl w 0 (by unfold ncl; omega)
  have hs0 : ∀ u ∈ ({s0} : Finset _), ∀ v ∈ ({s0} : Finset _), (u.1, v.1) ∉ (inst w).2.2 := by
    intro u hu v hv huv
    rw [mem_singleton] at hu hv
    subst hu; subst hv
    rcases (mem_conflicts_iff w _ _).1 huv with ⟨-, h⟩ | ⟨j, -, h, -⟩
    · simp [s0, cl] at h
    · exact lab_ne_zero _ _ (by simpa [s0, cl] using h.symm)
  have h1 := happ {s0} ((isSatisfiable_iff w _).2 hs0)
  have hu0 : (inst w).toInstance.uncovered {s0} = mB w := by
    rw [uncovered_eq]
    have ha : unc w {s0} [1] = 1 := by
      unfold unc
      refine ite_eq_right ?_
      rintro ⟨V, hV, hmem⟩
      rw [mem_singleton] at hV
      subst hV
      simp [s0, cl] at hmem
    have hb : ∀ c ∈ decodeCNF w, unc w {s0} (0 :: litIds 0 c) = 0 := by
      intro c _
      unfold unc
      exact ite_eq_left ⟨s0, mem_singleton_self _, by simp [s0, cl]⟩
    rw [ha, mul_one, List.sum_eq_zero, add_zero]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    rw [hb c hc, mul_zero]
  rw [cost_eq, cost_eq, hu0, card_singleton] at h1
  have hpow := rpow_le_self_of_one_le (one_le_ncl w) hε
  have hb : ((inst w).2.1.length : ℝ) ^ (1 - ε) * (((1 : ℕ) : ℝ) + (mB w : ℝ)) ≤
      (ncl w : ℝ) * (mB w + 1) := by
    rw [← cast_ncl, Nat.cast_one, add_comm (1 : ℝ)]
    exact mul_le_mul hpow le_rfl (by positivity) (by linarith)
  by_contra h0
  have hno0 : ∀ V ∈ (inst w).solutionOf L, V.1 ≠ 0 := by
    intro V hV hV0
    exact h0 (hV0 ▸ (mem_solutionOf w).1 hV)
  have hex : ∃ c ∈ decodeCNF w, unc w ((inst w).solutionOf L) (0 :: litIds 0 c) = 1 := by
    by_contra hall
    push Not at hall
    refine hS (sat_of_covers w hind hno0 fun c hc => ?_)
    have := unc_le_one w ((inst w).solutionOf L) (0 :: litIds 0 c)
    have := hall c hc
    omega
  obtain ⟨c, hc, hunc⟩ := hex
  have hge := nC_le_uncovered w hc hunc
  have hge' : (nC w : ℝ) ≤ (inst w).toInstance.uncovered ((inst w).solutionOf L) := by
    exact_mod_cast hge
  have hnC : (ncl w : ℝ) * (mB w + 1) + 1 ≤ nC w := by
    have := ncl_mul_lt_nC w
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((inst w).solutionOf L).card := Nat.cast_nonneg _
  linarith

/-- **The gap.** For `ε > 0` and an `n^{1-ε}`-approximate solution named by `L`, the formula is
satisfiable exactly when `L` does not list the switch cluster `0`. -/
theorem sat_iff_not_mem {L : List ℕ} {ε : ℝ} (hε : 0 < ε)
    (hsat : (inst w).toInstance.IsSatisfiable 1 (inst w).conflictGraph ((inst w).solutionOf L))
    (happ : ∀ SC, (inst w).toInstance.IsSatisfiable 1 (inst w).conflictGraph SC →
      (inst w).toInstance.cost 1 1 ((inst w).solutionOf L) ≤
        ((inst w).2.1.length : ℝ) ^ (1 - ε) * (inst w).toInstance.cost 1 1 SC) :
    SAT w ↔ 0 ∉ L :=
  ⟨gap_yes w hε hsat happ, fun h => by_contra fun hS => h (gap_no w hε hsat happ hS)⟩

end

end Gap

/-! ### Testing for the switch

A finite-state scan of the canonical encoding of a list of numbers tells whether the list omits
`0`: the frame of `0` is the only empty one. -/

section Switch

open Cslib.Complexity.DenseSAT MetaMathlibExt MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- The scan state: whether an empty frame was seen, and the position in the current frame
(`0` at a frame start, `1` after a marker `true`, `2` after a payload bit). -/
abbrev ZQ := Bool × Fin 3

/-- One step of the scan for an empty frame. -/
def zStep : ZQ → Bool → ZQ × List Bool
  | (_, 0), false => ((true, 0), [])
  | (f, 0), true => ((f, 1), [])
  | (f, 1), _ => ((f, 2), [])
  | (f, 2), true => ((f, 1), [])
  | (f, 2), false => ((f, 0), [])

/-- The answer: no empty frame was seen. -/
def zFinish : ZQ → List Bool := fun q => [!q.1]

theorem scan_eq_foldl {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (hstep : ∀ q b, (step q b).2 = []) (q : Q) (x : List Bool) :
    scan step finish q x = finish (x.foldl (fun q b => (step q b).1) q) := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => simp [scan, hstep, ih]

theorem zStep_snd (q : ZQ) (b : Bool) : (zStep q b).2 = [] := by
  rcases q with ⟨f, i⟩
  fin_cases i <;> cases b <;> rfl

/-- Inside a frame, after a payload bit, the rest of the frame returns to a frame start. -/
theorem zfold_rest (f : Bool) (p : List Bool) :
    (delimit p).foldl (fun q b => (zStep q b).1) (f, 2) = (f, 0) := by
  induction p with
  | nil => rfl
  | cons b p ih => simpa [delimit, zStep] using ih

theorem zfold_frame (f : Bool) (p : List Bool) :
    (delimit p).foldl (fun q b => (zStep q b).1) (f, 0) = (f || p.isEmpty, 0) := by
  cases p with
  | nil => simp [delimit, zStep]
  | cons b p => simpa [delimit, zStep] using zfold_rest f p

theorem zfold_list (f : Bool) (L : List ℕ) :
    (bitEncode L).foldl (fun q b => (zStep q b).1) (f, 0) = (f || decide (0 ∈ L), 0) := by
  induction L generalizing f with
  | nil => simp [bitEncode, BitstringEncoding.toEncoding]
  | cons n L ih =>
    have he : bitEncode (n :: L) = delimit (bitEncode n) ++ bitEncode L := rfl
    rw [he, List.foldl_append, zfold_frame, ih]
    congr 1
    simp only [BinaryNatEncoding.bitEncode_nat, List.mem_cons]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : Computability.encodeNat 0 = [] := rfl
      simp [h0]
    · have hne : (Computability.encodeNat n).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, BinaryNatEncoding.length_encodeNat]
        exact Nat.size_pos.2 hn
      rw [hne, Bool.or_false]
      simp [(Nat.pos_iff_ne_zero.1 hn).symm]

/-- **Testing for the cluster `0`.** Deciding whether a list of natural numbers omits `0` is
polynomial-time. -/
theorem isPolyTime_notMemZero : IsPolyTime (fun L : List ℕ => decide (0 ∉ L)) := by
  refine polyEncoded (polyScan zStep zFinish (false, 0)) fun L => ?_
  rw [scan_eq_foldl _ _ zStep_snd, zfold_list]
  simp [zFinish, bitEncode, BitstringEncoding.toEncoding]

end Switch

/-! ### Repeating a word

`repRaw (delimit s ++ u) = rep s |u|`: the first self-delimited block of the input, repeated once
per remaining input bit. A four-stack component machine reads the block onto a buffer and then,
for each remaining bit, copies the buffer onto its output stack, restoring the buffer. -/

namespace Repeat

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.ClosestValidityTools Cslib.Complexity.PolynomialEncoding

/-- The payload of the first self-delimited block of a raw bit string, and the rest after it. -/
def splitD : List Bool → List Bool × List Bool
  | true :: b :: r => (b :: (splitD r).1, (splitD r).2)
  | false :: r => ([], r)
  | _ => ([], [])

theorem splitD_delimit_append (c d : List Bool) : splitD (delimit c ++ d) = (c, d) := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [delimit, splitD, ih]

theorem length_splitD_le : ∀ x : List Bool,
    (splitD x).1.length + (splitD x).2.length ≤ x.length
  | true :: b :: r => by
    have := length_splitD_le r
    simp only [splitD, List.length_cons]
    omega
  | false :: r => by simp [splitD]
  | [true] => by simp [splitD]
  | [] => by simp [splitD]

/-- What the machine computes: the first block, repeated once per remaining bit. -/
def repRaw (x : List Bool) : List Bool := rep (splitD x).1 (splitD x).2.length

theorem repRaw_delimit_append (c d : List Bool) : repRaw (delimit c ++ d) = rep c d.length := by
  simp [repRaw, splitD_delimit_append]

/-- Stacks: the input `X`, the buffer `B`, the scratch `T` and the output `Z`. -/
inductive K | X | B | T | Z
  deriving DecidableEq

instance : Fintype K where
  elems := ⟨↑[K.X, .B, .T, .Z], by decide⟩
  complete := fun x => by cases x <;> decide

/-- Labels. -/
inductive Lab | rd | bit | mv | lp | cp1 | cp2 | done
  deriving DecidableEq

instance : Fintype Lab where
  elems := ⟨↑[Lab.rd, .bit, .mv, .lp, .cp1, .cp2, .done], by decide⟩
  complete := fun x => by cases x <;> decide

/-- The program. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .rd => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .mv)
      (.pop .X (fun _ o => o.getD false) <|
        .branch id (.goto fun _ => .bit) (.goto fun _ => .mv))
  | .bit => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .mv)
      (.pop .X (fun _ o => o.getD false) <| .push .T id <| .goto fun _ => .rd)
  | .mv => moveB .T .B some id .mv .lp
  | .lp => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .done)
      (.pop .X (fun _ o => o.getD false) <| .goto fun _ => .cp1)
  | .cp1 => moveB .B .T some id .cp1 .cp2
  | .cp2 => splitB .T .B .Z some id id .cp2 .lp
  | .done => .halt

/-- Stack contents. -/
def st (x b t z : List Bool) : K → List Bool
  | .X => x
  | .B => b
  | .T => t
  | .Z => z

theorem st_upd_X (x b t z l : List Bool) : update (st x b t z) .X l = st l b t z := by
  funext k; cases k <;> rfl

theorem st_upd_B (x b t z l : List Bool) : update (st x b t z) .B l = st x l t z := by
  funext k; cases k <;> rfl

theorem st_upd_T (x b t z l : List Bool) : update (st x b t z) .T l = st x b l z := by
  funext k; cases k <;> rfl

theorem st_upd_Z (x b t z l : List Bool) : update (st x b t z) .Z l = st x b t l := by
  funext k; cases k <;> rfl

theorem read_run : ∀ (x acc : List Bool) (v : Bool), ∃ v',
    RunLe prog (x.length + 1) ⟨some .rd, v, st x [] acc []⟩
      ⟨some .mv, v', st (splitD x).2 [] ((splitD x).1.reverse ++ acc) []⟩
  | [], acc, v => ⟨true, Run.le (Run.single (by simp [prog, st, splitD])) (by simp)⟩
  | false :: r, acc, v => ⟨false, Run.le (Run.single (by
      simp [prog, st, splitD, st_upd_X])) (by simp)⟩
  | [true], acc, v => by
    refine ⟨true, Run.le (Run.head (d := ⟨some Lab.bit, true, st [] [] acc []⟩) ?_
      (Run.single ?_)) (by simp)⟩
    · simp [TM2.step, prog, st, st_upd_X]
    · simp [prog, st, splitD]
  | true :: b :: r, acc, v => by
    obtain ⟨v', h⟩ := read_run r (b :: acc) b
    refine ⟨v', ?_⟩
    have h₁ : Run prog 2 ⟨some .rd, v, st (true :: b :: r) [] acc []⟩
        ⟨some .rd, b, st r [] (b :: acc) []⟩ := by
      refine Run.head (d := ⟨some Lab.bit, true, st (b :: r) [] acc []⟩) ?_ (Run.single ?_)
      · simp [TM2.step, prog, st, st_upd_X]
      · simp [prog, st, st_upd_X, st_upd_T]
    have h₂ : RunLe prog ((true :: b :: r).length + 1)
        ⟨some .rd, v, st (true :: b :: r) [] acc []⟩
        ⟨some .mv, v', st (splitD r).2 [] ((splitD r).1.reverse ++ b :: acc) []⟩ :=
      ((h₁.le le_rfl).trans h).mono (by simp; omega)
    simpa [splitD, List.reverse_cons, List.append_assoc] using h₂

theorem loop_run (s : List Bool) : ∀ (u z : List Bool) (v : Bool), ∃ v' S',
    RunLe prog (u.length * (2 * s.length + 3) + 1) ⟨some .lp, v, st u s [] z⟩
      ⟨some .done, v', S'⟩ ∧ S' .Z = rep s u.length ++ z
  | [], z, v => ⟨true, st [] s [] z, Run.le (Run.single (by simp [prog, st])) (by simp),
      by simp [st, rep]⟩
  | b :: u, z, v => by
    have h₁ : Run prog 1 ⟨some .lp, v, st (b :: u) s [] z⟩ ⟨some .cp1, b, st u s [] z⟩ :=
      Run.single (by simp [prog, st, st_upd_X])
    have h₂ := copy_run (M := prog) (a := K.B) (b := K.Z) (t := K.T) (first := Lab.cp1)
      (second := Lab.cp2) (next := Lab.lp) rfl rfl (by decide) (by decide) (by decide)
      (st u s [] z) b rfl
    have hs : update (st u s [] z) .Z ((st u s [] z) .B ++ (st u s [] z) .Z) =
        st u s [] (s ++ z) := by
      rw [st_upd_Z]; rfl
    rw [hs] at h₂
    obtain ⟨v', S', h₃, hZ⟩ := loop_run s u (s ++ z) false
    refine ⟨v', S', ((h₁.le le_rfl).trans (h₂.trans h₃)).mono ?_, ?_⟩
    · simp only [st, List.length_cons]
      nlinarith
    · rw [hZ, List.length_cons, rep_succ', List.append_assoc]

theorem prog_run (x : List Bool) : ∃ v S',
    RunLe prog (3 * (x.length + 1) * (x.length + 1)) ⟨some .rd, false, st x [] [] []⟩
      ⟨some .done, v, S'⟩ ∧ S' .Z = repRaw x := by
  obtain ⟨v₁, h₁⟩ := read_run x [] false
  rw [List.append_nil] at h₁
  obtain ⟨v₂, h₂⟩ := move_run (M := prog) (a := K.T) (b := K.B) (self := Lab.mv)
    (next := Lab.lp) rfl (by decide) (st (splitD x).2 [] (splitD x).1.reverse []) v₁
  have hs : update (update (st (splitD x).2 [] (splitD x).1.reverse []) .T []) .B
      (((st (splitD x).2 [] (splitD x).1.reverse []) .T).reverse ++
        (st (splitD x).2 [] (splitD x).1.reverse []) .B) =
      st (splitD x).2 (splitD x).1 [] [] := by
    simp [st_upd_T, st_upd_B, st]
  rw [hs] at h₂
  obtain ⟨v₃, S', h₃, hZ⟩ := loop_run (splitD x).1 (splitD x).2 [] v₂
  refine ⟨v₃, S', ((h₁.trans h₂).trans h₃).mono ?_, by rw [hZ, List.append_nil]; rfl⟩
  have hl := length_splitD_le x
  simp only [st, List.length_reverse]
  nlinarith

/-- The component machine. -/
def comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.X, .B, .T, .Z]
  ks_nodup := by decide
  mem_ks := by decide

/-- **Repeating a block is polynomial-time.** -/
theorem isPolyTime_repRaw : ComplexityTheory.IsPolyTime repRaw := by
  refine Host.isPolyTime_reduction (c := comp) (cX := K.X) (cO := K.Z)
    (gX := id) (start := Lab.rd) (done := Lab.done) (Equiv.refl Bool) repRaw
    (Polynomial.C 3 * (Polynomial.X + 1) * (Polynomial.X + 1)) rfl ?_
  intro x
  obtain ⟨v, S', h, hS⟩ := prog_run x
  refine ⟨v, S', ?_, hS.trans (List.map_id _).symm⟩
  have hi : update (fun _ : K => ([] : List Bool)) .X (x.map id) = st x [] [] [] := by
    funext k
    cases k <;> simp [st]
  change RunLe prog ((Polynomial.C 3 * (Polynomial.X + 1) * (Polynomial.X + 1)).eval x.length)
    ⟨some .rd, false, update (fun _ : K => ([] : List Bool)) .X (x.map id)⟩
    ⟨some .done, v, S'⟩
  rw [hi]
  exact h.mono (by simp)

end Repeat

/-! ### Writing the clause reads

`labRaw w` is the canonical encoding of the list of the clause reads `readD c` of the formula
decoded from `w`. A six-stack component machine reads `w` two bits at a time, keeps the current
slot index plus one as a binary counter, writes the frame of each literal's label twice into a
clause buffer, and appends the buffer to an accumulator when the clause ends; a clause cut off by
the end of the input is dropped, as `decodeCNF` drops it. -/

namespace ClauseReads

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.ClosestValidityTools Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT

/-! ### The output -/

/-- Each bit `c` written as `true, c`. -/
def dbl2 (l : List Bool) : List Bool := l.flatMap fun c => [true, c]

/-- Each bit `c` written as `true, true, true, c`. -/
def quad (l : List Bool) : List Bool := l.flatMap fun c => [true, true, true, c]

/-- For `m ≥ 1`, the frame of the label `2 m + b` written inside a read frame. -/
def labFrame (b : Bool) (m : ℕ) : List Bool :=
  [true, true, true, b] ++ quad (Computability.encodeNat m) ++ [true, false]

/-- The bits written for the slots of a clause whose first slot is slot `j`. -/
def body : ℕ → Clause → List Bool
  | _, [] => []
  | j, none :: c => body (j + 1) c
  | j, some b :: c => labFrame b (j + 1) ++ labFrame b (j + 1) ++ body (j + 1) c

/-- The frame of the read of a clause. -/
def frame (c : Clause) : List Bool := [true, false] ++ body 0 c ++ [false]

/-- The canonical encoding of the clause reads of the formula decoded from `w`. -/
def labRaw (w : List Bool) : List Bool := bitEncode ((decodeCNF w).map readD)

theorem dbl2_append (a b : List Bool) : dbl2 (a ++ b) = dbl2 a ++ dbl2 b := by
  simp [dbl2]

theorem delimit_eq (l : List Bool) : delimit l = dbl2 l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, dbl2, ih] at *

theorem dbl2_dbl2 (l : List Bool) : dbl2 (dbl2 l) = quad l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [dbl2, quad, List.flatMap_cons] at *; simp [ih]

theorem encodeNat_lab (j : ℕ) (b : Bool) :
    Computability.encodeNat (lab j b) = b :: Computability.encodeNat (j + 1) := by
  cases b with
  | false =>
    have h : lab j false = 2 * (j + 1) := by
      unfold lab; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    rw [h, TM2Recursive.encodeNat_eq_cons (by omega), show 2 * (j + 1) % 2 = 0 by omega,
      show 2 * (j + 1) / 2 = j + 1 by omega]
    rfl
  | true =>
    have h : lab j true = 2 * (j + 1) + 1 := by
      unfold lab; simp only [↓reduceIte]; omega
    rw [h, TM2Recursive.encodeNat_eq_cons (by omega), show (2 * (j + 1) + 1) % 2 = 1 by omega,
      show (2 * (j + 1) + 1) / 2 = j + 1 by omega]
    rfl

theorem dbl2_delimit_lab (j : ℕ) (b : Bool) :
    dbl2 (delimit (Computability.encodeNat (lab j b))) = labFrame b (j + 1) := by
  rw [encodeNat_lab, delimit, delimit_eq]
  have h := dbl2_dbl2 (Computability.encodeNat (j + 1))
  simp only [dbl2] at h ⊢
  simp [labFrame, h]

theorem bitEncode_listNat_cons (x : ℕ) (l : List ℕ) :
    bitEncode (x :: l) = delimit (Computability.encodeNat x) ++ bitEncode l := by
  rw [← BinaryNatEncoding.bitEncode_nat]; rfl

theorem dbl2_bitEncode_dbl (j : ℕ) (c : Clause) :
    dbl2 (bitEncode (dbl (litIds j c))) = body j c := by
  induction c generalizing j with
  | nil => rfl
  | cons s c ih =>
    cases s with
    | none => simpa [litIds, body] using ih (j + 1)
    | some b =>
      have h : dbl (litIds j (some b :: c)) = lab j b :: lab j b :: dbl (litIds (j + 1) c) := by
        simp [litIds, dbl]
      rw [h, bitEncode_listNat_cons, bitEncode_listNat_cons, dbl2_append, dbl2_append,
        dbl2_delimit_lab, ih, body, List.append_assoc]

theorem delimit_bitEncode_readD (c : Clause) : delimit (bitEncode (readD c)) = frame c := by
  rw [readD, bitEncode_listNat_cons, delimit_eq, dbl2_append, dbl2_bitEncode_dbl]
  rfl

theorem bitEncode_reads (L : List Clause) :
    bitEncode (L.map readD) = L.flatMap frame := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    change delimit (bitEncode (readD c)) ++ bitEncode (L.map readD) = _
    rw [delimit_bitEncode_readD, ih, List.flatMap_cons]

/-- The bits written for one slot, the `i`-th of its clause. -/
def slotBits (i : ℕ) : Option Bool → List Bool
  | none => []
  | some b => labFrame b (i + 1) ++ labFrame b (i + 1)

theorem body_append_slot (j : ℕ) (c : Clause) (s : Option Bool) :
    body j (c ++ [s]) = body j c ++ slotBits (j + c.length) s := by
  induction c generalizing j with
  | nil => cases s <;> simp [body, slotBits]
  | cons t c ih =>
    cases t with
    | none => simp [body, ih, Nat.add_assoc, Nat.add_comm 1]
    | some b => simp [body, ih, Nat.add_assoc, Nat.add_comm 1]

/-! ### The machine -/

/-- Stacks: the input `X`, the clause buffer `Y`, the scratch `T`, the accumulator `A`, the
binary counter `C` and the output `O`. -/
inductive K | X | Y | T | A | C | O
  deriving DecidableEq

instance : Fintype K where
  elems := ⟨↑[K.X, .Y, .T, .A, .C, .O], by decide⟩
  complete := fun x => by cases x <;> decide

/-- Labels. -/
inductive Lab
  | cs | cc | c1 | sl | s0 | s1
  | h (b k : Bool) | w (b k : Bool) | r (b k : Bool) | e (b k : Bool)
  | inc | incB | ce | m1 | m2 | fin | done
  deriving DecidableEq

instance : Fintype Lab where
  elems := ⟨↑[Lab.cs, .cc, .c1, .sl, .s0, .s1,
    .h false false, .h false true, .h true false, .h true true,
    .w false false, .w false true, .w true false, .w true true,
    .r false false, .r false true, .r true false, .r true true,
    .e false false, .e false true, .e true false, .e true true,
    .inc, .incB, .ce, .m1, .m2, .fin, .done], by decide⟩
  complete := fun x => by
    cases x with
    | h b k => cases b <;> cases k <;> decide
    | w b k => cases b <;> cases k <;> decide
    | r b k => cases b <;> cases k <;> decide
    | e b k => cases b <;> cases k <;> decide
    | _ => decide

/-- The program. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .cs => emit .Y [true, false] .cc
  | .cc => cleanS [.C] .cc .c1
  | .c1 => emit .C [true] .sl
  | .sl => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .fin)
      (.pop .X (fun _ o => o.getD false) <|
        .branch id (.goto fun _ => .s1) (.goto fun _ => .s0))
  | .s0 => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .fin)
      (.pop .X (fun _ o => o.getD false) <|
        .branch id (.goto fun _ => .inc) (.goto fun _ => .ce))
  | .s1 => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .fin)
      (.pop .X (fun _ o => o.getD false) <| .goto fun s => .h (!s) false)
  | .h b k => emit .Y [true, true, true, b] (.w b k)
  | .w b k => .peek .C (fun _ o => o.isNone) <| .branch id (.goto fun _ => .r b k)
      (.pop .C (fun _ o => o.getD false) <| .push .T id <| .push .Y (fun _ => true) <|
        .push .Y (fun _ => true) <| .push .Y (fun _ => true) <| .push .Y id <|
          .goto fun _ => .w b k)
  | .r b k => moveB .T .C some id (.r b k) (.e b k)
  | .e b k => emit .Y [true, false] (if k then .inc else .h b true)
  | .inc => ClosestBinarySucc.carry .C .T .inc .incB
  | .incB => moveB .T .C some id .incB .sl
  | .ce => emit .Y [false] .m1
  | .m1 => moveB .Y .T some id .m1 .m2
  | .m2 => moveB .T .A some id .m2 .cs
  | .fin => moveB .A .O some id .fin .done
  | .done => .halt

/-- Stack contents. -/
def st (x y t a c o : List Bool) : K → List Bool
  | .X => x
  | .Y => y
  | .T => t
  | .A => a
  | .C => c
  | .O => o

@[simp] theorem st_X (x y t a c o : List Bool) : st x y t a c o .X = x := rfl
@[simp] theorem st_Y (x y t a c o : List Bool) : st x y t a c o .Y = y := rfl
@[simp] theorem st_T (x y t a c o : List Bool) : st x y t a c o .T = t := rfl
@[simp] theorem st_A (x y t a c o : List Bool) : st x y t a c o .A = a := rfl
@[simp] theorem st_C (x y t a c o : List Bool) : st x y t a c o .C = c := rfl
@[simp] theorem st_O (x y t a c o : List Bool) : st x y t a c o .O = o := rfl

@[simp] theorem st_upd_X (x y t a c o l : List Bool) :
    update (st x y t a c o) .X l = st l y t a c o := by funext k; cases k <;> rfl
@[simp] theorem st_upd_Y (x y t a c o l : List Bool) :
    update (st x y t a c o) .Y l = st x l t a c o := by funext k; cases k <;> rfl
@[simp] theorem st_upd_T (x y t a c o l : List Bool) :
    update (st x y t a c o) .T l = st x y l a c o := by funext k; cases k <;> rfl
@[simp] theorem st_upd_A (x y t a c o l : List Bool) :
    update (st x y t a c o) .A l = st x y t l c o := by funext k; cases k <;> rfl
@[simp] theorem st_upd_C (x y t a c o l : List Bool) :
    update (st x y t a c o) .C l = st x y t a l o := by funext k; cases k <;> rfl
@[simp] theorem st_upd_O (x y t a c o l : List Bool) :
    update (st x y t a c o) .O l = st x y t a c l := by funext k; cases k <;> rfl

theorem walk_run (b k : Bool) (x a o : List Bool) : ∀ (p y acc : List Bool) (v : Bool),
    Run prog (p.length + 1) ⟨some (.w b k), v, st x y acc a p o⟩
      ⟨some (.r b k), true, st x ((quad p).reverse ++ y) (p.reverse ++ acc) a [] o⟩
  | [], y, acc, v => Run.single (by simp [prog, st, quad])
  | c :: p, y, acc, v => by
    have h₁ : Run prog 1 ⟨some (.w b k), v, st x y acc a (c :: p) o⟩
        ⟨some (.w b k), c, st x (c :: true :: true :: true :: y) (c :: acc) a p o⟩ :=
      Run.single (by simp [prog, st])
    have h₂ := walk_run b k x a o p (c :: true :: true :: true :: y) (c :: acc) c
    have h := (h₁.trans h₂).of_eq (show 1 + (p.length + 1) = (c :: p).length + 1 by
      simp; omega)
    simpa [quad, List.reverse_cons, List.append_assoc] using h

/-- One label frame, written from the counter, which is restored. -/
theorem frame_run (b k : Bool) (x a o y q : List Bool) (v : Bool) : ∃ v',
    RunLe prog (2 * q.length + 4) ⟨some (.h b k), v, st x y [] a q o⟩
      ⟨some (if k then .inc else .h b true), v',
        st x (([true, true, true, b] ++ quad q ++ [true, false]).reverse ++ y) [] a q o⟩ := by
  have h₁ : Run prog 1 ⟨some (.h b k), v, st x y [] a q o⟩
      ⟨some (.w b k), v, st x ([true, true, true, b].reverse ++ y) [] a q o⟩ := by
    simpa using emit_run (M := prog) (self := Lab.h b k) (next := .w b k) (k := K.Y)
      (xs := [true, true, true, b]) rfl v (st x y [] a q o)
  have h₂ := walk_run b k x a o q ([true, true, true, b].reverse ++ y) [] v
  obtain ⟨v₃, h₃⟩ := move_run (M := prog) (a := K.T) (b := K.C) (self := Lab.r b k)
    (next := .e b k) rfl (by decide)
    (st x ((quad q).reverse ++ ([true, true, true, b].reverse ++ y)) (q.reverse ++ []) a [] o)
    true
  have h₄ : Run prog 1 ⟨some (.e b k), v₃,
      st x ((quad q).reverse ++ ([true, true, true, b].reverse ++ y)) [] a q o⟩
      ⟨some (if k then .inc else .h b true), v₃,
        st x ([true, false].reverse ++ ((quad q).reverse ++ ([true, true, true, b].reverse ++ y)))
          [] a q o⟩ := by
    simpa using emit_run (M := prog) (self := Lab.e b k) (next := if k then .inc else .h b true)
      (k := K.Y) (xs := [true, false]) rfl v₃
      (st x ((quad q).reverse ++ ([true, true, true, b].reverse ++ y)) [] a q o)
  refine ⟨v₃, ?_⟩
  have h₃' : RunLe prog (q.length + 1) ⟨some (.r b k), true,
      st x ((quad q).reverse ++ ([true, true, true, b].reverse ++ y)) (q.reverse ++ []) a [] o⟩
      ⟨some (.e b k), v₃,
        st x ((quad q).reverse ++ ([true, true, true, b].reverse ++ y)) [] a q o⟩ := by
    simpa using h₃
  have h := ((h₁.le le_rfl).trans ((h₂.le le_rfl).trans (h₃'.trans (h₄.le le_rfl)))).mono
    (show 1 + (q.length + 1 + (q.length + 1 + 1)) ≤ 2 * q.length + 4 by omega)
  simpa [List.reverse_append, List.append_assoc] using h

/-- A literal: its label frame twice, then the counter is incremented. -/
theorem lit_run (b : Bool) (x a o y : List Bool) (m : ℕ) (v : Bool) : ∃ v',
    RunLe prog (6 * m.size + 12) ⟨some (.h b false), v,
        st x y [] a (Computability.encodeNat m) o⟩
      ⟨some .sl, v', st x ((labFrame b m ++ labFrame b m).reverse ++ y) [] a
        (Computability.encodeNat (m + 1)) o⟩ := by
  obtain ⟨v₁, h₁⟩ := frame_run b false x a o y (Computability.encodeNat m) v
  obtain ⟨v₂, h₂⟩ := frame_run b true x a o ((labFrame b m).reverse ++ y)
    (Computability.encodeNat m) v₁
  simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  obtain ⟨v₃, h₃⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := K.C) (t := K.T)
    (self := Lab.inc) (back := Lab.incB) (next := Lab.sl) rfl rfl (by decide)
    (st x ((labFrame b m).reverse ++ ((labFrame b m).reverse ++ y)) [] a
      (Computability.encodeNat m) o) v₂ rfl m rfl
  refine ⟨v₃, ?_⟩
  have hl := BinaryNatEncoding.length_encodeNat m
  have h := (h₁.trans (h₂.trans h₃)).mono
    (show 2 * (Computability.encodeNat m).length + 4 +
      (2 * (Computability.encodeNat m).length + 4 + (2 * m.size + 2)) ≤ 6 * m.size + 12 by
        omega)
  simpa [labFrame, List.reverse_append, List.append_assoc] using h

/-- An empty slot: the counter is incremented. -/
theorem inc_run (x y a o : List Bool) (m : ℕ) (v : Bool) : ∃ v',
    RunLe prog (2 * m.size + 2) ⟨some .inc, v, st x y [] a (Computability.encodeNat m) o⟩
      ⟨some .sl, v', st x y [] a (Computability.encodeNat (m + 1)) o⟩ := by
  obtain ⟨v', h⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := K.C) (t := K.T)
    (self := Lab.inc) (back := Lab.incB) (next := Lab.sl) rfl rfl (by decide)
    (st x y [] a (Computability.encodeNat m) o) v rfl m rfl
  exact ⟨v', by simpa using h⟩

/-- The end of a clause: its frame goes onto the accumulator and a new clause starts. -/
theorem end_run (x y a q o : List Bool) (v : Bool) : ∃ v',
    RunLe prog (2 * y.length + q.length + 8) ⟨some .ce, v, st x y [] a q o⟩
      ⟨some .sl, v', st x [false, true] [] (false :: y ++ a) [true] o⟩ := by
  have h₁ : Run prog 1 ⟨some .ce, v, st x y [] a q o⟩
      ⟨some .m1, v, st x (false :: y) [] a q o⟩ := by
    simpa using emit_run (M := prog) (self := Lab.ce) (next := .m1) (k := K.Y)
      (xs := [false]) rfl v (st x y [] a q o)
  obtain ⟨v₂, h₂⟩ := move_run (M := prog) (a := K.Y) (b := K.T) (self := Lab.m1)
    (next := .m2) rfl (by decide) (st x (false :: y) [] a q o) v
  obtain ⟨v₃, h₃⟩ := move_run (M := prog) (a := K.T) (b := K.A) (self := Lab.m2)
    (next := .cs) rfl (by decide) (st x [] ((false :: y).reverse) a q o) v₂
  have h₄ : Run prog 1 ⟨some .cs, v₃, st x [] [] (false :: y ++ a) q o⟩
      ⟨some .cc, v₃, st x [false, true] [] (false :: y ++ a) q o⟩ := by
    simpa using emit_run (M := prog) (self := Lab.cs) (next := .cc) (k := K.Y)
      (xs := [true, false]) rfl v₃ (st x [] [] (false :: y ++ a) q o)
  have h₅ := clear_run (M := prog) (a := K.C) (self := Lab.cc) (next := Lab.c1) rfl
    (st x [false, true] [] (false :: y ++ a) q o) v₃
  have h₆ : Run prog 1 ⟨some .c1, false, st x [false, true] [] (false :: y ++ a) [] o⟩
      ⟨some .sl, false, st x [false, true] [] (false :: y ++ a) [true] o⟩ := by
    simpa using emit_run (M := prog) (self := Lab.c1) (next := .sl) (k := K.C)
      (xs := [true]) rfl false (st x [false, true] [] (false :: y ++ a) [] o)
  refine ⟨false, ?_⟩
  have h₂' : RunLe prog (y.length + 2) ⟨some .m1, v, st x (false :: y) [] a q o⟩
      ⟨some .m2, v₂, st x [] ((false :: y).reverse) a q o⟩ := by
    simpa using h₂
  have h₃' : RunLe prog (y.length + 2) ⟨some .m2, v₂, st x [] ((false :: y).reverse) a q o⟩
      ⟨some .cs, v₃, st x [] [] (false :: y ++ a) q o⟩ := by
    simpa using h₃
  have h₅' : RunLe prog (q.length + 1) ⟨some .cc, v₃, st x [false, true] [] (false :: y ++ a) q o⟩
      ⟨some .c1, false, st x [false, true] [] (false :: y ++ a) [] o⟩ := by
    simpa using h₅
  exact ((h₁.le le_rfl).trans (h₂'.trans (h₃'.trans ((h₄.le le_rfl).trans
    (h₅'.trans (h₆.le le_rfl)))))).mono (by omega)

/-- The end of the input: the accumulator, reversed, becomes the output. -/
theorem fin_run (x y t a c : List Bool) (v : Bool) : ∃ v' S',
    RunLe prog (a.length + 1) ⟨some .fin, v, st x y t a c []⟩ ⟨some .done, v', S'⟩ ∧
      S' .O = a.reverse := by
  obtain ⟨v', h⟩ := move_run (M := prog) (a := K.A) (b := K.O) (self := Lab.fin)
    (next := .done) rfl (by decide) (st x y t a c []) v
  exact ⟨v', _, by simpa using h, by simp⟩

theorem size_le_self (m : ℕ) : m.size ≤ m := Nat.size_le.2 Nat.lt_two_pow_self

/-- The buffer contents for the clause read so far, in reverse. -/
def buf (cur : Clause) : List Bool := ([true, false] ++ body 0 cur.reverse).reverse

/-- The remaining output. -/
def rem (r : List Bool) (cur : Clause) : List Bool := (decodeAux r cur).flatMap frame

theorem main_run (n : ℕ) : ∀ (r : List Bool) (cur : Clause) (acc : List Bool) (v : Bool),
    2 * cur.length + r.length ≤ n → ∃ v' S',
      RunLe prog ((r.length + 1) * (6 * n + 20) + 3 * (rem r cur).length + acc.length + 1)
        ⟨some .sl, v, st r (buf cur) [] acc.reverse
          (Computability.encodeNat (cur.length + 1)) []⟩ ⟨some .done, v', S'⟩ ∧
        S' .O = acc ++ rem r cur
  | [], cur, acc, v, _ => by
    have h₁ : Run prog 1 ⟨some .sl, v, st [] (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩
        ⟨some .fin, true, st [] (buf cur) [] acc.reverse
          (Computability.encodeNat (cur.length + 1)) []⟩ :=
      Run.single (by simp [prog])
    obtain ⟨v', S', h₂, hO⟩ := fin_run [] (buf cur) [] acc.reverse
      (Computability.encodeNat (cur.length + 1)) true
    refine ⟨v', S', ((h₁.le le_rfl).trans h₂).mono (by simp; omega), ?_⟩
    simp [hO, rem, decodeAux]
  | [false], cur, acc, v, _ => by
    have h₁ : Run prog 2 ⟨some .sl, v, st [false] (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩
        ⟨some .fin, true, st [] (buf cur) [] acc.reverse
          (Computability.encodeNat (cur.length + 1)) []⟩ :=
      Run.head (d := ⟨some Lab.s0, false, st [] (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩) (by simp [TM2.step, prog])
        (Run.single (by simp [prog]))
    obtain ⟨v', S', h₂, hO⟩ := fin_run [] (buf cur) [] acc.reverse
      (Computability.encodeNat (cur.length + 1)) true
    refine ⟨v', S', ((h₁.le le_rfl).trans h₂).mono (by simp; nlinarith), ?_⟩
    simp [hO, rem, decodeAux]
  | [true], cur, acc, v, _ => by
    have h₁ : Run prog 2 ⟨some .sl, v, st [true] (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩
        ⟨some .fin, true, st [] (buf cur) [] acc.reverse
          (Computability.encodeNat (cur.length + 1)) []⟩ :=
      Run.head (d := ⟨some Lab.s1, true, st [] (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩) (by simp [TM2.step, prog])
        (Run.single (by simp [prog]))
    obtain ⟨v', S', h₂, hO⟩ := fin_run [] (buf cur) [] acc.reverse
      (Computability.encodeNat (cur.length + 1)) true
    refine ⟨v', S', ((h₁.le le_rfl).trans h₂).mono (by simp; nlinarith), ?_⟩
    simp [hO, rem, decodeAux]
  | false :: false :: r, cur, acc, v, hn => by
    have h₁ : Run prog 2 ⟨some .sl, v, st (false :: false :: r) (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩
        ⟨some .ce, false, st r (buf cur) [] acc.reverse
          (Computability.encodeNat (cur.length + 1)) []⟩ :=
      Run.head (d := ⟨some Lab.s0, false, st (false :: r) (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩) (by simp [TM2.step, prog])
        (Run.single (by simp [prog]))
    obtain ⟨v₂, h₂⟩ := end_run r (buf cur) acc.reverse
      (Computability.encodeNat (cur.length + 1)) [] false
    have hbuf : false :: buf cur ++ acc.reverse = (acc ++ frame cur.reverse).reverse := by
      simp [buf, frame, List.reverse_append, List.append_assoc]
    rw [hbuf] at h₂
    obtain ⟨v₃, S', h₃, hO⟩ := main_run n r [] (acc ++ frame cur.reverse) v₂
      (by simp at hn ⊢; omega)
    have hb : buf [] = [false, true] := rfl
    have he : Computability.encodeNat ([] : Clause).length.succ = [true] := rfl
    rw [hb] at h₃
    refine ⟨v₃, S', ((h₁.le le_rfl).trans (h₂.trans h₃)).mono ?_, ?_⟩
    · have hl : (buf cur).length + 1 = (frame cur.reverse).length := by
        simp [buf, frame]
      have hc := BinaryNatEncoding.length_encodeNat (cur.length + 1)
      have hs := size_le_self (cur.length + 1)
      have hr : rem (false :: false :: r) cur = frame cur.reverse ++ rem r [] := by
        simp [rem, decodeAux]
      rw [hr, List.length_append]
      simp only [List.length_cons, List.length_append, List.length_nil] at *
      nlinarith
    · rw [hO]
      simp [rem, decodeAux, List.append_assoc]
  | false :: true :: r, cur, acc, v, hn => by
    have h₁ : Run prog 2 ⟨some .sl, v, st (false :: true :: r) (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩
        ⟨some .inc, true, st r (buf cur) [] acc.reverse
          (Computability.encodeNat (cur.length + 1)) []⟩ :=
      Run.head (d := ⟨some Lab.s0, false, st (true :: r) (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩) (by simp [TM2.step, prog])
        (Run.single (by simp [prog]))
    obtain ⟨v₂, h₂⟩ := inc_run r (buf cur) acc.reverse [] (cur.length + 1) true
    have hbuf : buf cur = buf (none :: cur) := by
      simp [buf, body_append_slot, slotBits]
    obtain ⟨v₃, S', h₃, hO⟩ := main_run n r (none :: cur) acc v₂ (by simp at hn ⊢; omega)
    rw [← hbuf] at h₃
    have h₃' : RunLe prog
        ((r.length + 1) * (6 * n + 20) + 3 * (rem r (none :: cur)).length + acc.length + 1)
        ⟨some .sl, v₂, st r (buf cur) [] acc.reverse
          (Computability.encodeNat (cur.length + 1 + 1)) []⟩ ⟨some .done, v₃, S'⟩ := by
      simpa using h₃
    refine ⟨v₃, S', ((h₁.le le_rfl).trans (h₂.trans h₃')).mono ?_, ?_⟩
    · have hs := size_le_self (cur.length + 1)
      have hr : rem (false :: true :: r) cur = rem r (none :: cur) := by
        simp [rem, decodeAux]
      rw [hr]
      simp only [List.length_cons] at *
      nlinarith
    · rw [hO]
      simp [rem, decodeAux]
  | true :: s :: r, cur, acc, v, hn => by
    have h₁ : Run prog 2 ⟨some .sl, v, st (true :: s :: r) (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩
        ⟨some (.h (!s) false), s, st r (buf cur) [] acc.reverse
          (Computability.encodeNat (cur.length + 1)) []⟩ :=
      Run.head (d := ⟨some Lab.s1, true, st (s :: r) (buf cur) [] acc.reverse
        (Computability.encodeNat (cur.length + 1)) []⟩) (by simp [TM2.step, prog])
        (Run.single (by simp [prog]))
    obtain ⟨v₂, h₂⟩ := lit_run (!s) r acc.reverse [] (buf cur) (cur.length + 1) s
    have hbuf : (labFrame (!s) (cur.length + 1) ++ labFrame (!s) (cur.length + 1)).reverse ++
        buf cur = buf (some (!s) :: cur) := by
      simp [buf, body_append_slot, slotBits, List.reverse_append, List.append_assoc]
    rw [hbuf] at h₂
    obtain ⟨v₃, S', h₃, hO⟩ := main_run n r (some (!s) :: cur) acc v₂ (by simp at hn ⊢; omega)
    have h₃' : RunLe prog
        ((r.length + 1) * (6 * n + 20) + 3 * (rem r (some (!s) :: cur)).length + acc.length + 1)
        ⟨some .sl, v₂, st r (buf (some (!s) :: cur)) [] acc.reverse
          (Computability.encodeNat (cur.length + 1 + 1)) []⟩ ⟨some .done, v₃, S'⟩ := by
      simpa using h₃
    refine ⟨v₃, S', ((h₁.le le_rfl).trans (h₂.trans h₃')).mono ?_, ?_⟩
    · have hs := size_le_self (cur.length + 1)
      have hr : rem (true :: s :: r) cur = rem r (some (!s) :: cur) := by
        simp [rem, decodeAux]
      rw [hr]
      simp only [List.length_cons] at *
      nlinarith
    · rw [hO]
      simp [rem, decodeAux]

/-! ### Size and running time -/

theorem length_labFrame (b : Bool) (m : ℕ) : (labFrame b m).length = 6 + 4 * m.size := by
  simp [labFrame, quad, BinaryNatEncoding.length_encodeNat]
  omega

theorem length_body_le (j : ℕ) (c : Clause) :
    (body j c).length ≤ c.length * (12 + 8 * (j + c.length)) := by
  induction c generalizing j with
  | nil => simp [body]
  | cons s c ih =>
    have h := ih (j + 1)
    cases s with
    | none =>
      simp only [body, List.length_cons]
      nlinarith
    | some b =>
      have hs := size_le_self (j + 1)
      simp only [body, List.length_append, length_labFrame, List.length_cons]
      nlinarith

theorem length_frame_le (c : Clause) : (frame c).length ≤ 3 + c.length * (12 + 8 * c.length) := by
  have h := length_body_le 0 c
  simp only [frame, List.length_append, List.length_cons, List.length_nil, zero_add] at h ⊢
  omega

theorem length_rem_le : ∀ (r : List Bool) (cur : Clause),
    (rem r cur).length ≤ (r.length + 2 * cur.length + 2) * (4 * (r.length + cur.length) + 10)
  | false :: false :: r, cur => by
    have h₁ := length_frame_le cur.reverse
    have h₂ := length_rem_le r []
    have hr : rem (false :: false :: r) cur = frame cur.reverse ++ rem r [] := by
      simp [rem, decodeAux]
    rw [hr, List.length_append]
    simp only [List.length_reverse, List.length_nil, List.length_cons] at h₁ h₂ ⊢
    nlinarith
  | false :: true :: r, cur => by
    have h := length_rem_le r (none :: cur)
    have hr : rem (false :: true :: r) cur = rem r (none :: cur) := by simp [rem, decodeAux]
    rw [hr]
    simp only [List.length_cons] at h ⊢
    nlinarith
  | true :: s :: r, cur => by
    have h := length_rem_le r (some (!s) :: cur)
    have hr : rem (true :: s :: r) cur = rem r (some (!s) :: cur) := by simp [rem, decodeAux]
    rw [hr]
    simp only [List.length_cons] at h ⊢
    nlinarith
  | [], cur => by simp [rem, decodeAux]
  | [_], cur => by simp [rem, decodeAux]

theorem labRaw_eq (w : List Bool) : labRaw w = rem w [] := by
  rw [labRaw, bitEncode_reads]; rfl

theorem prog_run (x : List Bool) : ∃ v S',
    RunLe prog (100 * (x.length + 1) * (x.length + 1)) ⟨some .cs, false, st x [] [] [] [] []⟩
      ⟨some .done, v, S'⟩ ∧ S' .O = labRaw x := by
  have h₁ : Run prog 1 ⟨some .cs, false, st x [] [] [] [] []⟩
      ⟨some .cc, false, st x [false, true] [] [] [] []⟩ := by
    simpa using emit_run (M := prog) (self := Lab.cs) (next := .cc) (k := K.Y)
      (xs := [true, false]) rfl false (st x [] [] [] [] [])
  have h₂ := clear_run (M := prog) (a := K.C) (self := Lab.cc) (next := Lab.c1) rfl
    (st x [false, true] [] [] [] []) false
  have h₃ : Run prog 1 ⟨some .c1, false, st x [false, true] [] [] [] []⟩
      ⟨some .sl, false, st x [false, true] [] [] [true] []⟩ := by
    simpa using emit_run (M := prog) (self := Lab.c1) (next := .sl) (k := K.C)
      (xs := [true]) rfl false (st x [false, true] [] [] [] [])
  obtain ⟨v, S', h₄, hO⟩ := main_run x.length x [] [] false (by simp)
  have h₂' : RunLe prog 1 ⟨some .cc, false, st x [false, true] [] [] [] []⟩
      ⟨some .c1, false, st x [false, true] [] [] [] []⟩ := by
    simpa using h₂
  have h₄' : RunLe prog ((x.length + 1) * (6 * x.length + 20) + 3 * (rem x []).length + 1)
      ⟨some .sl, false, st x [false, true] [] [] [true] []⟩ ⟨some .done, v, S'⟩ := by
    have hb : buf [] = [false, true] := rfl
    have he : Computability.encodeNat (([] : Clause).length + 1) = [true] := rfl
    rw [hb, he] at h₄
    simpa using h₄
  refine ⟨v, S', ((h₁.le le_rfl).trans (h₂'.trans ((h₃.le le_rfl).trans h₄'))).mono ?_, ?_⟩
  · have h := length_rem_le x []
    simp only [List.length_nil] at h
    nlinarith
  · rw [hO, labRaw_eq]; simp

/-- The component machine. -/
def comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.X, .Y, .T, .A, .C, .O]
  ks_nodup := by decide
  mem_ks := by decide

/-- **Writing the clause reads is polynomial-time.** -/
theorem isPolyTime_labRaw : ComplexityTheory.IsPolyTime labRaw := by
  refine Host.isPolyTime_reduction (c := comp) (cX := K.X) (cO := K.O)
    (gX := id) (start := Lab.cs) (done := Lab.done) (Equiv.refl Bool) labRaw
    (Polynomial.C 100 * (Polynomial.X + 1) * (Polynomial.X + 1)) rfl ?_
  intro x
  obtain ⟨v, S', h, hS⟩ := prog_run x
  refine ⟨v, S', ?_, hS.trans (List.map_id _).symm⟩
  have hi : update (fun _ : K => ([] : List Bool)) .X (x.map id) = st x [] [] [] [] [] := by
    funext k
    cases k <;> simp [st]
  change RunLe prog ((Polynomial.C 100 * (Polynomial.X + 1) * (Polynomial.X + 1)).eval x.length)
    ⟨some .cs, false, update (fun _ : K => ([] : List Bool)) .X (x.map id)⟩
    ⟨some .done, v, S'⟩
  rw [hi]
  exact h.mono (by simp)

end ClauseReads

/-! ### Writing the instance -/

namespace Encoding

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT ClauseReads Repeat

/-! ### Scans: running a transducer on a concatenation -/

/-- The state reached and the bits written by a transducer on a word. -/
def runS {Q : Type} (step : Q → Bool → Q × List Bool) : Q → List Bool → Q × List Bool
  | q, [] => (q, [])
  | q, b :: x => ((runS step (step q b).1 x).1, (step q b).2 ++ (runS step (step q b).1 x).2)

theorem scan_append {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q : Q) (x y : List Bool) :
    scan step finish q (x ++ y) = (runS step q x).2 ++ scan step finish (runS step q x).1 y := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => simp [scan, runS, ih]

theorem runS_append {Q : Type} (step : Q → Bool → Q × List Bool) (q : Q) (x y : List Bool) :
    runS step q (x ++ y) = ((runS step (runS step q x).1 y).1,
      (runS step q x).2 ++ (runS step (runS step q x).1 y).2) := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => simp [runS, ih]

/-! ### The stateless scans -/

/-- Each input bit becomes `true, true`, followed by a fixed tail. -/
def twice (tail : List Bool) : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [true, true])) (fun _ => tail) ()

theorem twice_eq (tail x : List Bool) :
    twice tail x = x.flatMap (fun _ => [true, true]) ++ tail := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [twice, scan] at ih ⊢; rw [ih]; rfl

theorem length_twice (tail x : List Bool) : (twice tail x).length = 2 * x.length + tail.length := by
  rw [twice_eq]
  induction x with
  | nil => simp
  | cons b x ih => simp at ih ⊢; omega

/-- A constant word. -/
def const (c : List Bool) : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [])) (fun _ => c) ()

theorem const_eq (c x : List Bool) : const c x = c := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [const, scan] using ih

/-! ### The scans of the clusters and the conflicts -/

/-- Scan states: the frame of the label `0`, or a label frame (`c` tells the second copy),
expecting a marker (`m`) or a payload bit (`p`); `fst` tells the first payload bit. -/
inductive SQ | z | m (c fst : Bool) | p (c fst : Bool)
  deriving DecidableEq

instance : Fintype SQ where
  elems := ⟨↑[SQ.z, .m false false, .m false true, .m true false, .m true true,
    .p false false, .p false true, .p true false, .p true true], by decide⟩
  complete := fun x => by
    cases x with
    | z => decide
    | m c f => cases c <;> cases f <;> decide
    | p c f => cases c <;> cases f <;> decide

/-- The canonical frames of the singleton clusters `[0]` and `[1]`. -/
def cz : List Bool := [true, false, false, true, true, true, true, true, false, false]

/-- The scan writing the clusters. -/
def cStep : SQ → Bool → SQ × List Bool
  | .z, false => (.m false true, cz)
  | .z, true => (.z, [])
  | .m c fst, true => (.p c fst, [true, true])
  | .m c _, false => (.m (!c) true, [true, false, false])
  | .p c fst, g => (.m c false, [true, if c && fst then true else g])

/-- The canonical frame of the conflict `(0, 1)`. -/
def ez : List Bool := [true, false, true, true, false]

/-- The scan writing the conflicts. -/
def eStep : SQ → Bool → SQ × List Bool
  | .z, false => (.m false true, ez)
  | .z, true => (.z, [])
  | .m false fst, true => (.p false fst, [true, true])
  | .m false _, false => (.m true true, [true, false])
  | .p false _, g => (.m false false, [true, g])
  | .m true fst, true => (.p true fst, [])
  | .m true _, false => (.m false true, [false])
  | .p true fst, g => (.m true false, [true, if fst then true else g])

@[simp] theorem flatMap_tc_tc (q : List Bool) :
    (q.flatMap fun c => [true, c]).flatMap (fun c => [true, c]) =
      q.flatMap fun c => [true, true, true, c] := by
  induction q with
  | nil => rfl
  | cons c q ih => simp [ih]

theorem cRest (c : Bool) (q : List Bool) :
    runS cStep (.m c false) (delimit q) = (.m (!c) true, quad q ++ [true, false, false]) := by
  induction q with
  | nil => rfl
  | cons g q ih =>
    simp only [delimit, runS, cStep, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    rw [ih]
    simp [quad]

theorem cFrame (c : Bool) (q : List Bool) :
    runS cStep (.m c true) (delimit (false :: q)) =
      (.m (!c) true, delimit (delimit (c :: q))) := by
  simp only [delimit, runS, cStep, Bool.and_true]
  rw [cRest]
  cases c <;> simp [delimit_eq, quad, dbl2]

theorem eRest0 (q : List Bool) :
    runS eStep (.m false false) (delimit q) = (.m true true, quad q ++ [true, false]) := by
  induction q with
  | nil => rfl
  | cons g q ih =>
    simp only [delimit, runS, eStep] at ih ⊢
    rw [ih]
    simp [quad]

theorem eRest1 (q : List Bool) :
    runS eStep (.m true false) (delimit q) = (.m false true, dbl2 q ++ [false]) := by
  induction q with
  | nil => rfl
  | cons g q ih =>
    simp only [delimit, runS, eStep, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    rw [ih]
    simp [dbl2]

theorem eFrames (q : List Bool) :
    runS eStep (.m false true) (delimit (false :: q) ++ delimit (false :: q)) =
      (.m false true, delimit (delimit (false :: q) ++ (true :: q))) := by
  rw [runS_append]
  simp only [delimit, runS, eStep]
  rw [eRest0, eRest1]
  simp [delimit_eq, quad, dbl2]

theorem cFrames (q : List Bool) :
    runS cStep (.m false true) (delimit (false :: q) ++ delimit (false :: q)) =
      (.m false true, delimit (delimit (false :: q)) ++ delimit (delimit (true :: q))) := by
  rw [runS_append, cFrame]
  simp only [Bool.not_false]
  rw [cFrame]
  rfl

theorem scanC_frames : ∀ qs : List (List Bool),
    scan cStep (fun _ => []) (.m false true)
        (qs.flatMap fun q => delimit (false :: q) ++ delimit (false :: q)) =
      qs.flatMap fun q => delimit (delimit (false :: q)) ++ delimit (delimit (true :: q))
  | [] => rfl
  | q :: qs => by
    rw [List.flatMap_cons, scan_append, cFrames, scanC_frames qs, List.flatMap_cons]

theorem scanE_frames : ∀ qs : List (List Bool),
    scan eStep (fun _ => []) (.m false true)
        (qs.flatMap fun q => delimit (false :: q) ++ delimit (false :: q)) =
      qs.flatMap fun q => delimit (delimit (false :: q) ++ (true :: q))
  | [] => rfl
  | q :: qs => by
    rw [List.flatMap_cons, scan_append, eFrames, scanE_frames qs, List.flatMap_cons]

/-! ### The formula with every negative literal -/

/-- The dense code of one clause holding the negative literal of each of `|w| + 1` variables. -/
def synth : List Bool → List Bool := twice [true, true, false, false]

theorem decodeAux_twos (x r : List Bool) (cur : Clause) :
    decodeAux (x.flatMap (fun _ => [true, true]) ++ r) cur =
      decodeAux r (List.replicate x.length (some false) ++ cur) := by
  induction x generalizing cur with
  | nil => rfl
  | cons b x ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, decodeAux, Bool.not_true,
      List.length_cons]
    rw [ih]
    simp [List.replicate_succ']

theorem decodeCNF_synth (w : List Bool) :
    decodeCNF (synth w) = [List.replicate (vb w) (some false)] := by
  rw [decodeCNF, synth, twice_eq, decodeAux_twos]
  simp [decodeAux, vb, List.replicate_succ']

theorem litIds_replicate (j K : ℕ) :
    litIds j (List.replicate K (some false)) = (List.range K).map fun i => lab (j + i) false := by
  induction K generalizing j with
  | zero => rfl
  | succ K ih =>
    rw [List.replicate_succ, litIds, ih, List.range_succ_eq_map]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem bitEncode_dbl (L : List ℕ) :
    bitEncode (dbl L) = L.flatMap fun x =>
      delimit (Computability.encodeNat x) ++ delimit (Computability.encodeNat x) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [show dbl (x :: L) = x :: x :: dbl L by simp [dbl], bitEncode_listNat_cons,
      bitEncode_listNat_cons, ih, List.flatMap_cons, List.append_assoc]

theorem unframeBits_delimit (p : List Bool) : unframeBits (delimit p) = p := by
  have h := blocks_frame [] (fun b => [b]) (fun _ => []) p []
  simp only [List.append_nil, blocks_nil, List.nil_append] at h
  rw [unframeBits, h]
  simp

/-- The tails after the low bit, one per negative-literal slot. -/
def qs (K : ℕ) : List (List Bool) := (List.range K).map fun j => Computability.encodeNat (j + 1)

theorem inner_synth (w : List Bool) :
    unframeBits (labRaw (synth w)) =
      false :: (qs (vb w)).flatMap fun q => delimit (false :: q) ++ delimit (false :: q) := by
  rw [labRaw_eq, rem, ← decodeCNF, decodeCNF_synth, List.flatMap_singleton,
    ← delimit_bitEncode_readD, unframeBits_delimit, readD, bitEncode_listNat_cons,
    bitEncode_dbl, litIds_replicate]
  simp [qs, encodeNat_lab, List.flatMap_map]
  rfl

/-- The canonical encoding of the clusters, from a scan. -/
def ecRaw (w : List Bool) : List Bool :=
  scan cStep (fun _ => []) .z (unframeBits (labRaw (synth w)))

/-- The canonical encoding of the conflicts, from a scan. -/
def eeRaw (w : List Bool) : List Bool :=
  scan eStep (fun _ => []) .z (unframeBits (labRaw (synth w)))

theorem range_two_mul_add_two (K : ℕ) :
    List.range (2 * K + 2) =
      [0, 1] ++ (List.range K).flatMap fun j => [lab j false, lab j true] := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [show 2 * (K + 1) + 2 = 2 * K + 2 + 1 + 1 by ring, List.range_succ, List.range_succ, ih,
      List.range_succ, List.flatMap_append]
    simp [lab]
    omega

theorem bitEncode_listListNat (L : List (List ℕ)) :
    bitEncode L = L.flatMap fun r => delimit (bitEncode r) := by
  induction L with
  | nil => rfl
  | cons r L ih => change delimit (bitEncode r) ++ bitEncode L = _; rw [ih, List.flatMap_cons]

theorem bitEncode_singleton_nat (i : ℕ) :
    bitEncode ([i] : List ℕ) = delimit (Computability.encodeNat i) := by
  rw [bitEncode_listNat_cons]; exact List.append_nil _

theorem ecRaw_eq (w : List Bool) : ecRaw w = bitEncode (inst w).2.1 := by
  rw [ecRaw, inner_synth, scan, cStep]
  simp only
  rw [scanC_frames]
  change _ = bitEncode (clusters w)
  rw [bitEncode_listListNat, clusters, ncl, range_two_mul_add_two, List.map_append,
    List.flatMap_append, List.map_flatMap]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    bitEncode_singleton_nat, List.flatMap_assoc, qs, List.flatMap_map, encodeNat_lab]
  rfl

theorem bitEncode_pair_nat (a b : ℕ) :
    bitEncode (a, b) = delimit (Computability.encodeNat a) ++ Computability.encodeNat b := by
  change delimit (bitEncode a) ++ bitEncode b = _
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat]

theorem bitEncode_listPair (L : List (ℕ × ℕ)) :
    bitEncode L = L.flatMap fun e => delimit (bitEncode e) := by
  induction L with
  | nil => rfl
  | cons r L ih => change delimit (bitEncode r) ++ bitEncode L = _; rw [ih, List.flatMap_cons]

theorem eeRaw_eq (w : List Bool) : eeRaw w = bitEncode (inst w).2.2 := by
  rw [eeRaw, inner_synth, scan, eStep]
  simp only
  rw [scanE_frames]
  change _ = bitEncode (conflicts w)
  rw [bitEncode_listPair, conflicts]
  simp only [List.flatMap_cons, List.flatMap_map, bitEncode_pair_nat, qs, encodeNat_lab]
  rfl

/-! ### The reads -/

/-- The padding word of length `2 |w| + 6`. -/
def aRaw : List Bool → List Bool := twice [true, true, true, true, true, true]

theorem length_aRaw (w : List Bool) : (aRaw w).length = pad w := by
  rw [aRaw, length_twice]; rfl

theorem length_rep {α : Type} (ys : List α) (n : ℕ) : (rep ys n).length = n * ys.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep_succ, List.length_append, ih]; ring

/-- A word of length `mB w`. -/
def uB (w : List Bool) : List Bool := repRaw (delimit (aRaw w) ++ aRaw w)

/-- A word of length `nC w`. -/
def uC (w : List Bool) : List Bool := repRaw (delimit (uB w) ++ aRaw w)

theorem length_uB (w : List Bool) : (uB w).length = mB w := by
  rw [uB, repRaw_delimit_append, length_rep, length_aRaw, mB]; ring

theorem length_uC (w : List Bool) : (uC w).length = nC w := by
  rw [uC, repRaw_delimit_append, length_rep, length_aRaw, length_uB, mB, nC]; ring

/-- The canonical frame of the bonus read `[1]`. -/
def f1 : List Bool := delimit (bitEncode ([1] : List ℕ))

/-- The canonical encoding of the reads. -/
def erRaw (w : List Bool) : List Bool :=
  repRaw (const (delimit f1) w ++ uB w) ++ repRaw (delimit (labRaw w) ++ uC w)

theorem bitEncode_append_lists (l₁ l₂ : List (List ℕ)) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  rw [bitEncode_listListNat, bitEncode_listListNat, bitEncode_listListNat, List.flatMap_append]

theorem bitEncode_replicate (x : List ℕ) (m : ℕ) :
    bitEncode (List.replicate m x) = rep (delimit (bitEncode x)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, rep_succ, ← ih]
    rfl

theorem bitEncode_flatten_replicate (L : List (List ℕ)) (m : ℕ) :
    bitEncode (List.replicate m L).flatten = rep (bitEncode L) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, bitEncode_append_lists, ih, rep_succ]

theorem erRaw_eq (w : List Bool) : erRaw w = bitEncode (inst w).1 := by
  change _ = bitEncode (reads w)
  rw [erRaw, const_eq, repRaw_delimit_append, repRaw_delimit_append, length_uB, length_uC, reads,
    bitEncode_append_lists, bitEncode_replicate, bitEncode_flatten_replicate]
  rfl

/-- The canonical encoding of the instance. -/
def eRaw (w : List Bool) : List Bool := delimit (erRaw w) ++ (delimit (ecRaw w) ++ eeRaw w)

theorem eRaw_eq (w : List Bool) : eRaw w = bitEncode (inst w) := by
  rw [eRaw, erRaw_eq, ecRaw_eq, eeRaw_eq]
  rfl

/-- **The instance is written in polynomial time.** -/
theorem isPolyTime_inst : ComplexityTheory.IsPolyTime inst := by
  have hU : ComplexityTheory.IsPolyTime unframeBits := polyBlocks _ _ _
  have hA : ComplexityTheory.IsPolyTime aRaw := polyScan _ _ _
  have hS : ComplexityTheory.IsPolyTime synth := polyScan _ _ _
  have hK : ComplexityTheory.IsPolyTime (const (delimit f1)) := polyScan _ _ _
  have hRep := isPolyTime_repRaw
  have hLab := isPolyTime_labRaw
  have huB : ComplexityTheory.IsPolyTime uB := (polyAppend (hA.comp polyDelimit) hA).comp hRep
  have huC : ComplexityTheory.IsPolyTime uC := (polyAppend (huB.comp polyDelimit) hA).comp hRep
  have hER : ComplexityTheory.IsPolyTime erRaw :=
    polyAppend ((polyAppend hK huB).comp hRep) ((polyAppend (hLab.comp polyDelimit) huC).comp hRep)
  have hEC : ComplexityTheory.IsPolyTime ecRaw :=
    ((hS.comp hLab).comp hU).comp (polyScan cStep (fun _ => []) SQ.z)
  have hEE : ComplexityTheory.IsPolyTime eeRaw :=
    ((hS.comp hLab).comp hU).comp (polyScan eStep (fun _ => []) SQ.z)
  have hE : ComplexityTheory.IsPolyTime eRaw :=
    polyAppend (hER.comp polyDelimit) (polyAppend (hEC.comp polyDelimit) hEE)
  refine polyEncoded (hU.comp hE) fun w => ?_
  change eRaw (unframeBits (bitEncode w)) = bitEncode (inst w)
  rw [unframeBits_encode, eRaw_eq]

end Encoding

/-! ### The theorem -/

section Main

open Cslib.Complexity.DenseSAT MetaMathlibExt MetaMathlibExt.ComplexityTheory

/-- **The theorem.** Unless $\mathrm{P} = \mathrm{NP}$, for $\varepsilon > 0$ there is no
polynomial-time $n^{1 - \varepsilon}$-approximation algorithm: such an algorithm would decide dense
CNF satisfiability, an NP-complete problem, in polynomial time. -/
theorem not_approximable :
    ComplexityTheory.P ≠ ComplexityTheory.NP → ∀ ε : ℝ, 0 < ε →
      ¬ ∃ A : RawInstance → List ℕ, ComplexityTheory.IsPolyTime A ∧
        ∀ x : RawInstance, 1 ≤ x.2.1.length →
          x.toInstance.IsSatisfiable 1 x.conflictGraph (x.solutionOf (A x)) ∧
            ∀ SC, x.toInstance.IsSatisfiable 1 x.conflictGraph SC →
              x.toInstance.cost 1 1 (x.solutionOf (A x)) ≤
                (x.2.1.length : ℝ) ^ (1 - ε) * x.toInstance.cost 1 1 SC := by
  rintro hPNP ε hε ⟨A, hA, hgood⟩
  apply hPNP
  have hdec : denseSatDec ∈ P := by
    have heq : denseSatDec = (fun L : List ℕ => decide (0 ∉ L)) ∘ A ∘ inst := by
      funext w
      obtain ⟨h1, h2⟩ := hgood (inst w) (by rw [length_clusters]; unfold ncl; omega)
      simp only [denseSatDec, Function.comp]
      exact decide_eq_decide.2 (sat_iff_not_mem w hε h1 h2)
    rw [heq]
    exact (Encoding.isPolyTime_inst.comp hA).comp isPolyTime_notMemZero
  exact Cslib.Complexity.NPComplete.P_eq_NP
    Cslib.Complexity.CookLevin.Hardness.denseSatDec_npComplete hdec

end Main

end Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation.Inapproximability

namespace WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted

open Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation MetaMathlibExt

/-- **Haploid MPSV-CR is hard to approximate within $n^{1 - \varepsilon}$** (Theorem 4.1).
Suppose $\mathrm{P} \ne \mathrm{NP}$ and let $\varepsilon > 0$. Then there is no
polynomial-time computable map $A$ from finite data $x$ of MPSV-CR instances to lists of
natural numbers such that, for every $x$ with $n \ge 1$ clusters, the set of clusters named by
$A(x)$ is satisfiable for a haploid genome with the conflict graph of $x$ and its cost
$g = |\mathrm{SC}| + \sum_{pe} \delta(\mathrm{SC}, pe)$ (weights $k = l = 1$) is at most
$n^{1 - \varepsilon}$ times the cost of every satisfiable set of clusters.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and Theorem
4.1; the proof, an approximation-preserving reduction from minimum independent dominating set, is in
Supplementary Material, Section 2. -/
public theorem haploid_not_approximable :
    ComplexityTheory.P ≠ ComplexityTheory.NP → ∀ ε : ℝ, 0 < ε →
      ¬ ∃ A : RawInstance → List ℕ, ComplexityTheory.IsPolyTime A ∧
        ∀ x : RawInstance, 1 ≤ x.2.1.length →
          x.toInstance.IsSatisfiable 1 x.conflictGraph (x.solutionOf (A x)) ∧
            ∀ SC, x.toInstance.IsSatisfiable 1 x.conflictGraph SC →
              x.toInstance.cost 1 1 (x.solutionOf (A x)) ≤
                (x.2.1.length : ℝ) ^ (1 - ε) * x.toInstance.cost 1 1 SC :=
  Inapproximability.not_approximable

end WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.MarkovRandomField
import MathlibExt.Order.IncidenceAlgebra.MoebiusInversion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Hammersley–Clifford: positive Markov weights factorize over cliques

For a strictly positive finite weight, the pairwise, local, and global Markov
properties from `MarkovRandomField` are each equivalent to Gibbs factorization
over the cliques of the graph. The pairwise-to-Gibbs direction uses the signed
log-potential (Möbius) expansion of `log p`: the interaction potential at a set
`A` vanishes unless `A` is a clique, because for a nonedge inside `A` the
pairwise Markov property gives a cross-ratio identity among the four
restrictions obtained by toggling that pair.

Positivity is essential: `fourCycleWeight`, supported on `1100`, `0010`, and
`0001` over the four-cycle, is pairwise Markov and nonnegative but does not
factorize over cliques.

## References

* E. P. Xing, 10-708 Probabilistic Graphical Models, Lecture 3: Undirected
  Graphical Models, Carnegie Mellon University (2019).
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open MetaMathlibExt.FiniteWeight

private def restrictFinset {V α : Type*} [DecidableEq V] (x r : V → α) (B : Finset V) :
    V → α :=
  fun v => if v ∈ B then x v else r v

private theorem restrictFinset_univ {V α : Type*} [Fintype V] [DecidableEq V]
    (x r : V → α) : restrictFinset x r Finset.univ = x := by
  funext v
  simp [restrictFinset]

private theorem restrictFinset_congr_finset {V α : Type*} [DecidableEq V]
    {x y r : V → α} {A B : Finset V}
    (h : ∀ v ∈ A, x v = y v) (hB : B ⊆ A) :
    restrictFinset x r B = restrictFinset y r B := by
  funext v
  simp only [restrictFinset]
  by_cases hv : v ∈ B
  · simp only [hv, ↓reduceIte]
    exact h v (hB hv)
  · simp [hv]

private theorem marginal_restrictFinset_insert {V α : Type*} [finV : Fintype V]
    [decV : DecidableEq V] [finα : Fintype α] (p : (V → α) → ℝ) {U : Set V} {a : V}
    (ha : a ∉ U) (x r : V → α) (B : Finset V) :
    marginal p U (restrictFinset x r (insert a B)) = marginal p U (restrictFinset x r B) :=
  marginal_congr fun v hv => by
    simp [restrictFinset, show v ≠ a from fun h => ha (h ▸ hv)]

private theorem cross_ratio_quartet {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    {a b : V} (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (hPM : PairwiseMarkov G p) (hp : ∀ x, 0 < p x)
    (B : Finset V) (x r : V → α) :
    p (restrictFinset x r (insert a (insert b B))) * p (restrictFinset x r B) =
      p (restrictFinset x r (insert a B)) * p (restrictFinset x r (insert b B)) := by
  have eA : ({a} ∪ ({a, b} : Set V)ᶜ) = {b}ᶜ := by
    ext v
    by_cases hva : v = a <;> simp [hva, hab]
  have eB : ({b} ∪ ({a, b} : Set V)ᶜ) = {a}ᶜ := by
    ext v
    by_cases hvb : v = b <;> simp [hvb, hab.symm]
  have eFull : ({a} ∪ {b} ∪ ({a, b} : Set V)ᶜ) = Set.univ := by
    rw [Set.singleton_union, Set.union_compl_self]
  have hCI : ∀ y, p y * marginal p ({a, b} : Set V)ᶜ y =
      marginal p ({b} : Set V)ᶜ y * marginal p ({a} : Set V)ᶜ y := fun y => by
    have h := hPM hab hnab y
    rwa [eFull, eA, eB, marginal_univ] at h
  have e0 := hCI (restrictFinset x r B)
  have ea := hCI (restrictFinset x r (insert a B))
  have eb := hCI (restrictFinset x r (insert b B))
  have eab := hCI (restrictFinset x r (insert a (insert b B)))
  have ia := marginal_restrictFinset_insert p (U := {a}ᶜ) (a := a) (by simp) x r
  have ib := marginal_restrictFinset_insert p (U := {b}ᶜ) (a := b) (by simp) x r
  have ja := marginal_restrictFinset_insert p (U := {a, b}ᶜ) (a := a) (by simp) x r
  have jb := marginal_restrictFinset_insert p (U := {a, b}ᶜ) (a := b) (by simp) x r
  have ib' := ib (insert a B)
  rw [Finset.insert_comm] at ib'
  rw [ja, ia] at ea
  rw [jb, ib] at eb
  rw [ja, jb, ia, ib'] at eab
  -- The four identities now have the same positive conditioning marginal.
  have hM : marginal p ({a, b} : Set V)ᶜ (restrictFinset x r B) ≠ 0 := by
    have h := marginal_anti (fun y => (hp y).le) (Set.subset_univ ({a, b} : Set V)ᶜ)
      (restrictFinset x r B)
    rw [marginal_univ] at h
    exact (lt_of_lt_of_le (hp _) h).ne'
  refine mul_right_cancel₀ (mul_ne_zero hM hM) ?_
  rw [mul_mul_mul_comm, eab, e0, mul_mul_mul_comm (p _) (p _), ea, eb]
  ac_rfl

/-- Log interaction potential at `A`: the signed subset Möbius sum of `log p`
over `B ⊆ A`, with coordinates outside `B` fixed to the reference `r`. -/
private noncomputable def logPotential {V α : Type*} [DecidableEq V]
    (p : (V → α) → ℝ) (r : V → α) (A : Finset V) (x : V → α) : ℝ :=
  ∑ B ∈ A.powerset, ((-1 : ℝ) ^ (A.card - B.card)) * Real.log (p (restrictFinset x r B))

/-- The log potential at `A` sees only the coordinates in `A`. -/
private theorem logPotential_congr {V α : Type*} [DecidableEq V]
    {p : (V → α) → ℝ} {r x y : V → α} {A : Finset V}
    (h : ∀ v ∈ A, x v = y v) :
    logPotential p r A x = logPotential p r A y := by
  simp only [logPotential]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBA : B ⊆ A := Finset.mem_powerset.mp hB
  have hR : restrictFinset x r B = restrictFinset y r B :=
    restrictFinset_congr_finset h hBA
  rw [hR]

/-- The exponentiated log potential at `A` depends only on `A`. -/
private theorem dependsOn_exp_logPotential {V α : Type*} [DecidableEq V]
    {p : (V → α) → ℝ} {r : V → α} {A : Finset V} :
    DependsOn (fun x => Real.exp (logPotential p r A x)) ↑A := by
  intro x y h
  apply congrArg Real.exp
  apply logPotential_congr
  intro v hv
  exact h v (Finset.mem_coe.mpr hv)

open MathlibExt.Order.IncidenceAlgebra.MoebiusInversion in
/-- Product recovery: under strict positivity, the exponentiated log potentials
over all `A ⊆ univ` multiply to `p x`. -/
private theorem prod_exp_logPotential {V α : Type*} [Fintype V] [DecidableEq V]
    {p : (V → α) → ℝ} (hp : ∀ x, 0 < p x) (r x : V → α) :
    ∏ A ∈ Finset.univ.powerset, Real.exp (logPotential p r A x) = p x := by
  let f := fun B : Finset V => Real.log (p (restrictFinset x r B))
  have recover := (moebius_inversion_iff (fun A => logPotential p r A x) f).mpr (by
    intro A
    rw [Finset.Iic_eq_powerset, logPotential]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBA := Finset.mem_powerset.mp hB
    rw [mu_finset_of_subset hBA, Finset.card_sdiff_of_subset hBA, mul_comm]) Finset.univ
  rw [Finset.Iic_eq_powerset] at recover
  rw [← Real.exp_sum, ← recover]
  simp only [f, restrictFinset_univ, Real.exp_log (hp x)]

/-- Non-clique witness: a finset whose coercion is not a clique contains two
distinct nonadjacent vertices. -/
private theorem not_isClique_witness {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (hA : ¬ G.IsClique (A : Set V)) :
    ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ ¬ G.Adj a b := by
  simp only [SimpleGraph.IsClique, Set.Pairwise] at hA
  push Not at hA
  obtain ⟨a, haA, b, hbA, hab, hnab⟩ := hA
  exact ⟨a, b, Finset.mem_coe.mp haA, Finset.mem_coe.mp hbA, hab, hnab⟩

-- Pair subsets with and without the new vertex to take one finite difference.
private theorem signedSum_insert {V : Type*} [decV : DecidableEq V] {a : V} {A : Finset V}
    (ha : a ∉ A) (f : Finset V → ℝ) :
    ∑ B ∈ (insert a A).powerset, (-1 : ℝ) ^ ((insert a A).card - B.card) * f B =
      ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * (f (insert a B) - f B) := by
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBA := Finset.mem_powerset.mp hB
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem fun h => ha (hBA h),
    Nat.add_sub_add_right, Nat.sub_add_comm (Finset.card_le_card hBA), pow_succ]
  ring

/-- Let $G$ be a simple graph on a finite vertex type $V$ with decidable equality and let
$\alpha$ be a finite alphabet. Suppose $p : \alpha^V \to \mathbb{R}$ is strictly positive and
pairwise Markov for $G$. For distinct nonadjacent vertices $a,b$ outside a finite set
$B \subseteq V$, the log potential at $B \cup \{a,b\}$ vanishes for every reference $r$ and
configuration $x$ in $\alpha^V$. -/
private theorem logPotential_insert_insert_eq_zero {V α : Type*} [Fintype V]
    [DecidableEq V] [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    {a b : V} (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (hPM : PairwiseMarkov G p) (hp : ∀ x, 0 < p x)
    (B : Finset V) (haB : a ∉ B) (hbB : b ∉ B) (r x : V → α) :
    logPotential p r (insert a (insert b B)) x = 0 := by
  have haB' : a ∉ insert b B := by simp [hab, haB]
  rw [logPotential, signedSum_insert haB', signedSum_insert hbB]
  refine Finset.sum_eq_zero fun C _ => mul_eq_zero_of_right _ ?_
  rw [sub_eq_zero, sub_eq_sub_iff_add_eq_add, ← Real.log_mul (hp _).ne' (hp _).ne',
    ← Real.log_mul (hp _).ne' (hp _).ne', cross_ratio_quartet hab hnab hPM hp C x r]

/-- Non-clique vanishing: the log potential at a non-clique finset is zero. -/
private theorem logPotential_eq_zero_of_not_isClique {V α : Type*} [Fintype V]
    [DecidableEq V] [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    {A : Finset V} (hA : ¬ G.IsClique (A : Set V))
    (hp : ∀ x, 0 < p x) (hPM : PairwiseMarkov G p)
    (r x : V → α) : logPotential p r A x = 0 := by
  obtain ⟨a, b, haA, hbA, hab, hnab⟩ := not_isClique_witness G A hA
  have hbA' : b ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hbA⟩
  have haB : a ∉ (A.erase a).erase b := by simp
  have hbB : b ∉ (A.erase a).erase b := Finset.notMem_erase b _
  have hAeq : A = insert a (insert b ((A.erase a).erase b)) := by
    rw [Finset.insert_erase hbA', Finset.insert_erase haA]
  rw [hAeq]
  exact logPotential_insert_insert_eq_zero hab hnab hPM hp _ haB hbB r x

/-- Clique potential at a set `C`: the exponentiated log potential at the
finset of `C`. On coercions of finsets this recovers `logPotential` at that
finset (`cliquePotential_coe`). -/
private noncomputable def cliquePotential {V α : Type*} [Fintype V] [DecidableEq V]
    (p : (V → α) → ℝ) (r : V → α) (C : Set V) (x : V → α) : ℝ :=
  Real.exp (logPotential p r (Set.toFinite C).toFinset x)

private theorem cliquePotential_coe {V α : Type*} [Fintype V] [DecidableEq V]
    {p : (V → α) → ℝ} {r : V → α} {A : Finset V} :
    cliquePotential p r (A : Set V) = fun x => Real.exp (logPotential p r A x) := by
  funext x
  simp only [cliquePotential, Finset.finite_toSet_toFinset]

/-- **Hammersley–Clifford, pairwise form.** Let $V$ be a finite set of vertices with decidable
equality and $\alpha$ a finite set of values. Let $G$ be a simple graph on $V$ and
$p : \alpha^V \to \mathbb{R}$ a strictly positive weight. If $p$ satisfies the pairwise Markov
property for $G$, then $p$ factorizes as a product of nonnegative potentials over the cliques of
$G$. -/
theorem gibbsFactorization_of_pairwiseMarkov_of_pos {V α : Type*} [Fintype V]
    [DecidableEq V] [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (hp : ∀ x, 0 < p x) (h : PairwiseMarkov G p) : GibbsFactorization G p := by
  classical
  by_cases hempty : Nonempty (V → α)
  · obtain ⟨r⟩ := hempty
    refine ⟨(Finset.univ.powerset.filter
      (fun A : Finset V => G.IsClique (A : Set V))).image
      (fun A : Finset V => (A : Set V)), cliquePotential p r, ?_, ?_, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_image] at hC
      obtain ⟨A, hA, rfl⟩ := hC
      rw [Finset.mem_filter] at hA
      exact hA.2
    · intro C _ x
      exact Real.exp_nonneg _
    · intro C hC
      rw [Finset.mem_image] at hC
      obtain ⟨A, hA, rfl⟩ := hC
      rw [cliquePotential_coe]
      exact dependsOn_exp_logPotential
    · funext x
      have hinj : Set.InjOn (fun A : Finset V => (A : Set V))
          ↑(Finset.univ.powerset.filter
            (fun A : Finset V => G.IsClique (A : Set V))) := by
        intro A _ B _ hAB
        exact Finset.coe_injective hAB
      have hψ : ∀ A : Finset V, cliquePotential p r (A : Set V) x
          = Real.exp (logPotential p r A x) := fun A => by
        simp only [cliquePotential_coe]
      have hsub : ∏ A ∈ Finset.univ.powerset.filter
            (fun A : Finset V => G.IsClique (A : Set V)),
            Real.exp (logPotential p r A x)
          = ∏ A ∈ Finset.univ.powerset, Real.exp (logPotential p r A x) :=
        Finset.prod_subset (Finset.filter_subset _ _) (fun A hA hAnot => by
          have hnot : ¬ G.IsClique (A : Set V) :=
            fun hc => hAnot (Finset.mem_filter.mpr ⟨hA, hc⟩)
          rw [logPotential_eq_zero_of_not_isClique hnot hp h r x, Real.exp_zero])
      calc p x = ∏ A ∈ Finset.univ.powerset, Real.exp (logPotential p r A x) :=
            (prod_exp_logPotential hp r x).symm
        _ = ∏ A ∈ Finset.univ.powerset.filter
              (fun A : Finset V => G.IsClique (A : Set V)),
              Real.exp (logPotential p r A x) := hsub.symm
        _ = ∏ A ∈ Finset.univ.powerset.filter
              (fun A : Finset V => G.IsClique (A : Set V)),
              cliquePotential p r (A : Set V) x :=
            Finset.prod_congr rfl (fun A _ => (hψ A).symm)
        _ = ∏ C ∈ (Finset.univ.powerset.filter
              (fun A : Finset V => G.IsClique (A : Set V))).image
              (fun A : Finset V => (A : Set V)),
              cliquePotential p r C x :=
            (Finset.prod_image (f := fun C => cliquePotential p r C x) hinj).symm
  · refine ⟨∅, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
    · intro C hC
      exact absurd hC (Finset.notMem_empty C)
    · intro C hC
      exact absurd hC (Finset.notMem_empty C)
    · intro C hC
      exact absurd hC (Finset.notMem_empty C)
    · funext x
      exact absurd ⟨x⟩ hempty

/-- **Hammersley–Clifford, global form.** Let $V$ be a finite set of vertices with decidable
equality and $\alpha$ a finite set of values. Let $G$ be a simple graph on $V$ and
$p : \alpha^V \to \mathbb{R}$ a strictly positive weight. If $p$ satisfies the global Markov
property for $G$ (graph separation implies conditional independence), then $p$ factorizes as a
product of nonnegative potentials over the cliques of $G$. -/
theorem gibbsFactorization_of_globalMarkov_of_pos {V α : Type*} [Fintype V]
    [DecidableEq V] [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (hp : ∀ x, 0 < p x) (h : GlobalMarkov G p) : GibbsFactorization G p := by
  exact gibbsFactorization_of_pairwiseMarkov_of_pos hp
    (pairwiseMarkov_of_localMarkov (fun x => le_of_lt (hp x))
      (localMarkov_of_globalMarkov h))

/-- **Hammersley–Clifford, local form.** Let $G$ be a simple graph on finite $V$, let $\alpha$ be
finite, and let $p : \alpha^V \to \mathbb{R}$ be strictly positive. If $p$ is locally Markov for
$G$, then $p$ factorizes over its cliques. -/
theorem gibbsFactorization_of_localMarkov_of_pos {V α : Type*} [Fintype V]
    [DecidableEq V] [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (hp : ∀ x, 0 < p x) (h : LocalMarkov G p) : GibbsFactorization G p := by
  exact gibbsFactorization_of_pairwiseMarkov_of_pos hp
    (pairwiseMarkov_of_localMarkov (fun x => le_of_lt (hp x)) h)

/-- **Hammersley-Clifford for positive weights.** Let $V$ and $\alpha$ be finite, $G$ a graph on
$V$, and $p$ a strictly positive weight on configurations $x \in \alpha^V$. Then $p$ has a Gibbs
factorization over $G$ ($p(x) = \prod_{C} \psi_C(x)$ over a finite family of cliques $C$ of $G$,
with each $\psi_C \ge 0$ depending only on $x_C$) if and only if $p$ satisfies the global Markov
property (whenever $S$ separates $A$ from $B$ in $G$, $x_A$ and $x_B$ are conditionally independent
given $x_S$ under $p$). -/
theorem gibbsFactorization_iff_globalMarkov_of_pos {V α : Type*} [Fintype V]
    [DecidableEq V] [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (hp : ∀ x, 0 < p x) : GibbsFactorization G p ↔ GlobalMarkov G p := by
  constructor
  · exact globalMarkov_of_gibbsFactorization
  · exact gibbsFactorization_of_globalMarkov_of_pos hp

/-- **Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov.** Let
$G$ be a simple graph on a finite vertex set $V$, let $\alpha$ be a finite state set, and let
$p : \alpha^V \to \mathbb{R}$ be strictly positive. Then $p$ factorizes over cliques of $G$ if and
only if $p$ is pairwise Markov for $G$. -/
theorem gibbsFactorization_iff_pairwiseMarkov_of_pos {V α : Type*} [Fintype V]
    [DecidableEq V] [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (hp : ∀ x, 0 < p x) : GibbsFactorization G p ↔ PairwiseMarkov G p := by
  constructor
  · exact pairwiseMarkov_of_gibbsFactorization
  · exact gibbsFactorization_of_pairwiseMarkov_of_pos hp

/-- The four-cycle on `Fin 4`, with edges `0-1-2-3-0`. -/
def fourCycleGraph : SimpleGraph (Fin 4) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
    (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)
  symm := ⟨by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩
  loopless := ⟨by
    intro a h
    fin_cases a <;> simp_all⟩

/-- **A nonnegative weight on the four-cycle.** The weight on Boolean configurations
$x = x_0x_1x_2x_3$ is defined to be $1$ on the three configurations $1100$, $0010$ and $0001$, and
$0$ on all others. -/
def fourCycleWeight (x : Fin 4 → Bool) : ℝ :=
  if (x 0 = true ∧ x 1 = true ∧ x 2 = false ∧ x 3 = false) ∨
      (x 0 = false ∧ x 1 = false ∧ x 2 = true ∧ x 3 = false) ∨
      (x 0 = false ∧ x 1 = false ∧ x 2 = false ∧ x 3 = true) then 1 else 0

private def wNat (x : Fin 4 → Bool) : ℕ :=
  if (x 0 = true ∧ x 1 = true ∧ x 2 = false ∧ x 3 = false) ∨
      (x 0 = false ∧ x 1 = false ∧ x 2 = true ∧ x 3 = false) ∨
      (x 0 = false ∧ x 1 = false ∧ x 2 = false ∧ x 3 = true) then 1 else 0

-- A marginal of the four-cycle weight is a sum of natural numbers.
private lemma marginal_eq_cast (U : Set (Fin 4)) [decU : DecidablePred (· ∈ U)]
    (x : Fin 4 → Bool) :
    marginal fourCycleWeight U x = ((∑ y with ∀ v ∈ U, y v = x v, wNat y : ℕ) : ℝ) := by
  have hw : ∀ y, fourCycleWeight y = wNat y := fun y => by
    simp only [fourCycleWeight, wNat]
    split_ifs <;> norm_num
  rw [marginal, Nat.cast_sum]
  exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun y _ => hw y

theorem fourCycleWeight_nonneg : ∀ x, 0 ≤ fourCycleWeight x := by
  intro x
  simp only [fourCycleWeight]
  split_ifs <;> norm_num

theorem fourCycleWeight_pairwiseMarkov :
    PairwiseMarkov fourCycleGraph fourCycleWeight := by
  intro a b hab hnab x
  -- After casting back to counts, the identity on each nonedge is decidable.
  simp only [marginal_eq_cast]
  norm_cast
  revert x
  fin_cases a <;> fin_cases b <;>
    first
    | exact (hab rfl).elim
    | (refine absurd ?_ hnab; simp [fourCycleGraph]; done)
    | decide

theorem fourCycleWeight_not_gibbsFactorization :
    ¬ GibbsFactorization fourCycleGraph fourCycleWeight := by
  rintro ⟨𝒞, ψ, hcl, -, hdep, hp⟩
  obtain ⟨C, hC, hz⟩ := Finset.prod_eq_zero_iff.1
    ((congrFun hp fun _ => false).symm.trans (by simp [fourCycleWeight]))
  -- No configuration of weight one vanishes on `C`.
  have key : ∀ s : Fin 4 → Bool, fourCycleWeight s = 1 → ¬ ∀ v ∈ C, s v = false := by
    intro s hs h
    rw [hp] at hs
    exact zero_ne_one ((Finset.prod_eq_zero hC ((hdep C hC h).trans hz)).symm.trans hs)
  by_cases h2 : 2 ∈ C
  · by_cases h3 : 3 ∈ C
    · refine key ![true, true, false, false] (by simp [fourCycleWeight]) fun v hv => ?_
      fin_cases v
      · exact absurd (hcl C hC hv h2 (by decide)) (by simp [fourCycleGraph])
      · exact absurd (hcl C hC hv h3 (by decide)) (by simp [fourCycleGraph])
      all_goals rfl
    · refine key ![false, false, false, true] (by simp [fourCycleWeight]) fun v hv => ?_
      fin_cases v <;> first | rfl | exact absurd hv h3
  · refine key ![false, false, true, false] (by simp [fourCycleWeight]) fun v hv => ?_
    fin_cases v <;> first | rfl | exact absurd hv h2

theorem fourCycleWeight_not_pos : ¬ ∀ x, 0 < fourCycleWeight x := by
  intro h
  have h0 := h (fun _ => false)
  simp only [fourCycleWeight] at h0
  simp at h0

end Cslib.MachineLearning.GraphicalModels

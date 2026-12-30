/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteWeightSemigraphoid
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Markov random fields: Gibbs factorization and the Markov properties

For an undirected graph `G` on a finite type `V` and a real weight `p` on
configurations `V → α` (`α` finite), in the sense of
`MetaMathlibExt.FiniteWeight`:

* `GibbsFactorization G p`: `p` is a finite product of nonnegative potentials,
  one per clique of `G`, each depending only on its clique (the empty clique
  carries global constants such as `1 / Z`);
* `SimpleGraph.SeparatedBy G A B S`: every walk from `A` to `B` meets `S`;
* `GlobalMarkov`, `LocalMarkov`, `PairwiseMarkov`: the three Markov properties.

Main results: Gibbs factorization implies the global Markov property
(`globalMarkov_of_gibbsFactorization`, no positivity needed), global implies
local (`localMarkov_of_globalMarkov`), and local implies pairwise for
nonnegative weights (`pairwiseMarkov_of_localMarkov`). No converse is claimed;
the positive-distribution Hammersley–Clifford direction is out of scope.

## References

* E. P. Xing, 10-708 Probabilistic Graphical Models, Lecture 3: Undirected
  Graphical Models, Carnegie Mellon University (2019).
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open MetaMathlibExt.FiniteWeight

/-- Graph separation in an undirected graph: every walk from a vertex of `A` to a vertex
of `B` passes through a vertex of `S`. -/
def _root_.SimpleGraph.SeparatedBy {V : Type*} (G : SimpleGraph V) (A B S : Set V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ∀ w : G.Walk a b, ∃ v ∈ S, v ∈ w.support

/-- **Gibbs factorization.** For a graph $G$ on a finite set of variables, each taking values in a
finite set, a weight $p$ on configurations factorizes over the cliques of $G$ if there are a finite
family of cliques $\mathcal{C}$ and nonnegative potentials $\psi_C$, each depending only on the
variables in $C$, with $p(x) = \prod_{C \in \mathcal{C}} \psi_C(x)$ for every configuration $x$. The
weight need not be normalized; the family may include the empty clique, whose constant potential can
carry a normalizing constant. -/
def GibbsFactorization {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (p : (V → α) → ℝ) : Prop :=
  ∃ (𝒞 : Finset (Set V)) (ψ : Set V → (V → α) → ℝ),
    (∀ C ∈ 𝒞, G.IsClique C) ∧
    (∀ C ∈ 𝒞, ∀ x, 0 ≤ ψ C x) ∧
    (∀ C ∈ 𝒞, DependsOn (ψ C) C) ∧
    p = fun x => ∏ C ∈ 𝒞, ψ C x

/-- **Global Markov property.** Let $G$ be an undirected graph on a finite vertex set $V$, and let
$p$ be a real weight on configurations $x : V \to \alpha$ with $\alpha$ finite. For $U \subseteq V$
write $p(x_U)$ for the total weight of the configurations that agree with $x$ on $U$. The weight $p$
has the global Markov property with respect to $G$ when, for all vertex sets $A, B, S$ such that $S$
separates $A$ from $B$ in $G$,

$$p(x_{A \cup B \cup S})\, p(x_S) = p(x_{A \cup S})\, p(x_{B \cup S})$$

for every configuration $x$. When $p$ is nonnegative with positive total weight, this says that the
variables in $A$ and $B$ are conditionally independent given those in $S$. -/
def GlobalMarkov {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (p : (V → α) → ℝ) : Prop :=
  ∀ A B S : Set V, G.SeparatedBy A B S → CondIndep p A B S

/-- **Local Markov property.** For a graph $G$ on a finite set $V$ of variables with values in a
finite set, and a real weight $p$ on configurations $x : V \to \alpha$, write $p(x_U)$ for the total
weight of the configurations that agree with $x$ on $U \subseteq V$. The weight $p$ has the local
Markov property when, for every vertex $v$ with neighbor set $N(v)$ and
$B = V \setminus (\{v\} \cup N(v))$,

$$p(x_{\{v\} \cup B \cup N(v)})\, p(x_{N(v)}) = p(x_{\{v\} \cup N(v)})\, p(x_{B \cup N(v)})$$

for every configuration $x$. When $p$ is nonnegative with total weight $1$, this says each variable
is conditionally independent of the variables outside its closed neighborhood given its neighbors.
-/
def LocalMarkov {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (p : (V → α) → ℝ) : Prop :=
  ∀ v : V, CondIndep p {v} ({v} ∪ G.neighborSet v)ᶜ (G.neighborSet v)

/-- **Pairwise Markov property.** Let $G$ be a graph on a finite vertex set $V$, with a finite
alphabet, and let $p$ be a real weight on configurations $x : V \to \alpha$ (not required to be
nonnegative or to sum to $1$). For $U \subseteq V$ write $p(x_U)$ for the total weight of the
configurations agreeing with $x$ on $U$. The weight $p$ has the pairwise Markov property if for any
two distinct nonadjacent vertices $a, b$, with $S = V \setminus \{a, b\}$, every configuration $x$
satisfies $p(x_{\{a,b\} \cup S})\, p(x_S) = p(x_{\{a\} \cup S})\, p(x_{\{b\} \cup S})$. When $p$ is
nonnegative with total weight $1$, this says that $a$ and $b$ are conditionally independent given
all the other vertices. -/
def PairwiseMarkov {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (p : (V → α) → ℝ) : Prop :=
  ∀ ⦃a b : V⦄, a ≠ b → ¬ G.Adj a b → CondIndep p {a} {b} ({a, b} : Set V)ᶜ

/-- **Gibbs soundness**: a weight that factorizes over the cliques of `G` satisfies the
global Markov property with respect to `G`. No positivity is needed. -/
theorem globalMarkov_of_gibbsFactorization {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (h : GibbsFactorization G p) : GlobalMarkov G p := by
  classical
  obtain ⟨𝒞, ψ, hcl, _hnn, hdep, rfl⟩ := h
  intro A B S hsep
  set P : Set V :=
    S ∪ {v | ∃ a ∈ A \ S, ∃ w : G.Walk a v, ∀ u ∈ w.support, u ∈ S → u = v} with hP
  set Q : Set V := (P \ S)ᶜ with hQ
  have hSP : S ⊆ P := Set.subset_union_left
  have hAP : ∀ v ∈ A \ S, v ∈ P := fun v hv => Or.inr ⟨v, hv, .nil, by simp⟩
  have hPQ : ∀ v, v ∈ P ∨ v ∈ Q := fun v => by
    by_cases hv : v ∈ P <;> simp [hQ, hv]
  have hPQcap : P ∩ Q = S := Set.sdiff_sdiff_cancel_left hSP
  have hAQ : ∀ v ∈ A \ S, v ∉ Q := fun v hv h => h ⟨hAP v hv, hv.2⟩
  have hBP : ∀ v ∈ B \ S, v ∉ P := by
    rintro v hv (hs | ⟨a, ha, w, hw⟩)
    · exact hv.2 hs
    · obtain ⟨u, huS, hu⟩ := hsep ha.1 hv.1 w
      exact hv.2 (hw u hu huS ▸ huS)
  have hclique : ∀ C ∈ 𝒞, C ⊆ P ∨ C ⊆ Q := by
    intro C hC
    by_cases hsub : C ⊆ P
    · exact Or.inl hsub
    obtain ⟨u, huC, huP⟩ := Set.not_subset.mp hsub
    -- A vertex of C in P outside S would extend the walk to u without meeting S.
    refine Or.inr fun t ht htPS => ?_
    have hadj : G.Adj t u := hcl C hC ht huC fun h => huP (h ▸ htPS.1)
    obtain ⟨a, ha, w, hw⟩ := htPS.1.resolve_left htPS.2
    refine huP (Or.inr ⟨a, ha, w.concat hadj, fun m hm hmS => ?_⟩)
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hm
    exact hm.resolve_left fun hm => htPS.2 (hw m hm hmS ▸ hmS)
  have hprod : ∀ (S : Finset (Set V)) (P : Set V),
      (∀ C ∈ S, DependsOn (ψ C) P) → DependsOn (fun x => ∏ C ∈ S, ψ C x) P := by
    intro S P hS x y hxy
    exact Finset.prod_congr rfl fun C hC => hS C hC hxy
  set f : (V → α) → ℝ := fun x => ∏ C ∈ 𝒞.filter (· ⊆ P), ψ C x with hf_def
  set g : (V → α) → ℝ := fun x => ∏ C ∈ 𝒞.filter (fun C => ¬ C ⊆ P), ψ C x with hg_def
  have hf : DependsOn f P := hprod _ _ fun C hC => by
    obtain ⟨hC, hCP⟩ := Finset.mem_filter.mp hC
    exact (hdep C hC).mono hCP
  have hg : DependsOn g Q := hprod _ _ fun C hC => by
    obtain ⟨hC, hCP⟩ := Finset.mem_filter.mp hC
    exact (hdep C hC).mono ((hclique C hC).resolve_left hCP)
  have hfg : f * g = fun x => ∏ C ∈ 𝒞, ψ C x := by
    funext x
    simp only [hf_def, hg_def, Pi.mul_apply]
    exact Finset.prod_filter_mul_prod_filter_not 𝒞 (· ⊆ P) (fun C => ψ C x)
  have hci := condIndep_of_dependsOn hf hg hPQ hAQ hBP
  rw [hfg, hPQcap] at hci
  exact condIndep_of_sdiff hci

/-- **The global Markov property implies the local one.** Let $G$ be a simple graph on finite $V$,
let $\alpha$ be finite, and let $p : \alpha^V \to \mathbb{R}$ be a weight. If $p$ satisfies the
global Markov property for $G$, it satisfies the local Markov property for $G$. -/
theorem localMarkov_of_globalMarkov {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (h : GlobalMarkov G p) : LocalMarkov G p := by
  intro v
  apply h
  rintro a b rfl hb w
  cases w with
  | nil => simp at hb
  | cons hadj w' => exact ⟨_, hadj, List.mem_cons_of_mem _ w'.start_mem_support⟩

/-- **The local Markov property implies the pairwise one.** For a finite graph $G$, a finite value
set and a nonnegative weight $p$ on configurations, if $p$ has the local Markov property with
respect to $G$, then it has the pairwise Markov property. -/
theorem pairwiseMarkov_of_localMarkov {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : LocalMarkov G p) : PairwiseMarkov G p := by
  intro a b hab hnab
  have ha := h a
  set R : Set V := ({a} ∪ G.neighborSet a)ᶜ with hR
  have hbR : b ∈ R := by simp [hR, hab.symm, hnab]
  have hRsplit : {b} ∪ (R \ {b}) = R := Set.union_sdiff_cancel (Set.singleton_subset_iff.2 hbR)
  have hwu := condIndep_weak_union (A := {b}) (W := R \ {b}) hp (by rw [hRsplit]; exact ha.symm)
    (by rw [hRsplit]; simp [hR])
  have hcond : G.neighborSet a ∪ (R \ {b}) = ({a, b} : Set V)ᶜ := by
    ext v
    by_cases hva : v = a
    · simp [hva, hR]
    by_cases hvb : v = b
    · simp [hvb, hnab]
    · simp [hva, hvb, hR, em]
  rw [hcond] at hwu
  exact hwu.symm

/-- A Gibbs weight is nonnegative: it is a product of nonnegative potentials. -/
theorem GibbsFactorization.nonneg {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (h : GibbsFactorization G p) : ∀ x, 0 ≤ p x := by
  obtain ⟨𝒞, ψ, _, hnn, _, hp⟩ := h
  intro x
  rw [hp]
  exact Finset.prod_induction (fun C => ψ C x) (fun r => 0 ≤ r) (fun _ _ => mul_nonneg)
    zero_le_one fun C hC => hnn C hC x

/-- A Gibbs weight satisfies the pairwise Markov property. -/
theorem pairwiseMarkov_of_gibbsFactorization {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ}
    (h : GibbsFactorization G p) : PairwiseMarkov G p := by
  exact pairwiseMarkov_of_localMarkov h.nonneg
    (localMarkov_of_globalMarkov (globalMarkov_of_gibbsFactorization h))


/-- **Gibbs factorization is preserved by nonnegative scaling.** Let $V$ be a finite set of vertices
with decidable equality and $\alpha$ a finite set of values. If a weight
$p : \alpha^V \to \mathbb{R}$ factorizes over the cliques of a simple graph $G$ on $V$ and
$c \ge 0$, then $c \cdot p$ also factorizes over the cliques of $G$. -/
theorem GibbsFactorization.const_mul {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : GibbsFactorization G p) : GibbsFactorization G (fun x => c * p x) := by
  classical
  obtain ⟨𝒞, ψ, hcl, hnn, hdep, hp⟩ := h
  -- Scale the empty clique's potential, taking it to be 1 if the clique was absent.
  let ψ' := Function.update ψ ∅ fun x => c * if ∅ ∈ 𝒞 then ψ ∅ x else 1
  refine ⟨insert ∅ 𝒞, ψ', ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact SimpleGraph.isClique_empty
    · exact hcl C hC
  · intro C hC x
    rcases eq_or_ne C ∅ with rfl | hC0
    · simp only [ψ', Function.update_self]
      apply mul_nonneg hc
      split_ifs with hmem
      · exact hnn ∅ hmem x
      · exact zero_le_one
    · simp only [ψ', Function.update_of_ne hC0]
      exact hnn C (Finset.mem_of_mem_insert_of_ne hC hC0) x
  · intro C hC
    rcases eq_or_ne C ∅ with rfl | hC0
    · intro x y hxy
      simp only [ψ', Function.update_self]
      split_ifs with hmem
      · rw [hdep ∅ hmem hxy]
      · rfl
    · simp only [ψ', Function.update_of_ne hC0]
      exact hdep C (Finset.mem_of_mem_insert_of_ne hC hC0)
  · funext x
    have hE : ∏ C ∈ 𝒞.erase ∅, ψ' C x = ∏ C ∈ 𝒞.erase ∅, ψ C x := by
      refine Finset.prod_congr rfl fun C hC => ?_
      simp only [ψ', Function.update_of_ne (Finset.ne_of_mem_erase hC)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_insert_self ∅ 𝒞), Finset.erase_insert_eq_erase, hE,
      hp]
    simp only [ψ', Function.update_self]
    split_ifs with hmem
    · rw [mul_assoc, Finset.mul_prod_erase _ (fun C => ψ C x) hmem]
    · rw [mul_one, Finset.erase_eq_of_notMem hmem]

/-- **Global Markov property gives conditional independence of separated sets.** Let $V$ be a finite
set of vertices with decidable equality and $\alpha$ a finite set of values. If a weight $p$
satisfies the global Markov property for a simple graph $G$ on $V$, then for pairwise disjoint sets
$A$, $B$, $S$ of vertices such that $S$ separates $A$ from $B$ in $G$, the variables on $A$ and on
$B$ are conditionally independent given those on $S$ under $p$. This is the global Markov property
in its usual form, for pairwise disjoint sets. -/
theorem GlobalMarkov.condIndep_of_disjoint {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] {G : SimpleGraph V} {p : (V → α) → ℝ} (h : GlobalMarkov G p)
    {A B S : Set V} (_hAB : Disjoint A B) (_hAS : Disjoint A S) (_hBS : Disjoint B S)
    (hsep : G.SeparatedBy A B S) : CondIndep p A B S := by
  exact h _ _ _ hsep

end Cslib.MachineLearning.GraphicalModels

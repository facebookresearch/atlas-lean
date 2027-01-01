/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.MetricDistortion
public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
public import MathlibExt.GameTheory.Matching.ManyToOneDemandTypes
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The domination graph of a candidate

For voters $V$, finitely many candidates $C$ (at least one) and a ranking profile $\sigma$, each
voter $v$ has a top choice $\mathrm{top}(v)$, the candidate it ranks first. The domination graph
$G_\sigma(a)$ of a candidate $a$ is the bipartite graph whose two sides are copies of $V$, with an
edge between $v$ on the left and $v'$ on the right when $v$ ranks $a$ at least as high as
$\mathrm{top}(v')$. Gkatzelis, Halpern and Shah show that some candidate's domination graph has a
perfect matching, and that such a candidate has metric distortion at most $3$.

## Main definitions

* `topChoice`: the top choice of a voter.
* `dominationGraph`: the domination graph of a candidate, a simple graph on `V ⊕ V`.

## Main results

* `exists_equiv_of_isPerfectMatching_and_exists_isPerfectMatching`: the perfect matchings of the
  domination graph of $a$ are the bijections $\pi : V \to V$ with $a \succeq_v \mathrm{top}(\pi(v))$
  for every voter $v$.
* `socialCost_le_three_mul_of_isPerfectMatching`: if the domination graph of $a$ has a perfect
  matching, then under every pseudometric consistent with the profile the social cost of $a$ is at
  most three times that of every candidate.

## Implementation notes

* Profiles are main's `Profile C V`, as for `IsConsistent` and `distortion`: each voter has a
  strict total order on the candidates. The top choice is a candidate that the voter ranks above
  every other one, top-ranked in the sense of main's `GibbardSatterthwaiteWanted.IsTopRanked`
  (`topChoice_spec`). It exists by main's `Matching.ManyToOne.exists_greatest`, since the
  candidates are finitely many and at least one, and it is unique
  (`eq_topChoice_of_forall_ne_lt`).
* The two copies of the voters are the left and right summands of `V ⊕ V`, and the graph has no
  edge within a copy. A perfect matching is Mathlib's `SimpleGraph.Subgraph.IsPerfectMatching`.
* The voters need not be finitely many.

## References

* V. Gkatzelis, D. Halpern and N. Shah, *Resolving the optimal metric distortion conjecture*,
  FOCS 2020, arXiv:2004.07447v2 (the version read): Section 2 (p. 4), the top choice
  $\mathrm{top}(i)$ and weak defeat; Section 3, Definition 5 (p. 9), the integral domination graph,
  and Corollary 1 (p. 9), its perfect matchings as bijections; Section 4, the proof of Theorem 1
  (pp. 9–10), the bound on the social cost.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortion

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile StrictTotalOrder)
open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted (IsTopRanked)

variable {V C : Type*}

/-! ### Top choices -/

/-- **Top choice of a voter.** For a type $V$ of voters, finitely many candidates $C$ (at least
one), a ranking profile $\sigma$, giving each voter $v$ a strict total ranking $\succ_v$ of $C$,
and a voter $v$, the candidate $\mathrm{top}(v)$ that $v$ ranks above every other candidate:
$\mathrm{top}(v) \succ_v b$ for every candidate $b \ne \mathrm{top}(v)$.

Source: introduced here, for the top choice $\mathrm{top}(i)$ of V. Gkatzelis, D. Halpern and
N. Shah, *Resolving the optimal metric distortion conjecture*, FOCS 2020, arXiv:2004.07447v2 (the
version read): Section 2 (p. 4), which is stated there for a finite set of voters and a finite set
of candidates. -/
noncomputable def topChoice [Finite C] [Nonempty C] (σ : Profile C V) (v : V) : C :=
  letI := Fintype.ofFinite C
  Classical.choose (Matching.ManyToOne.exists_greatest (σ v) (Finset.univ_nonempty (α := C)))

-- A voter's top choice is top-ranked by the voter: it ranks it above every other candidate.
theorem topChoice_spec [Finite C] [Nonempty C] (σ : Profile C V) (v : V) :
    IsTopRanked (σ v) (topChoice σ v) := by
  let _ : Fintype C := Fintype.ofFinite C
  exact fun b hb => (Classical.choose_spec (Matching.ManyToOne.exists_greatest (σ v)
    (Finset.univ_nonempty (α := C)))).2 b (Finset.mem_univ b) hb

-- A candidate that a voter ranks above every other one is the voter's top choice.
theorem eq_topChoice_of_forall_ne_lt [Finite C] [Nonempty C] (σ : Profile C V) {v : V} {t : C}
    (ht : ∀ b, b ≠ t → (σ v).lt t b) : t = topChoice σ v := by
  by_contra h
  exact (σ v).irrefl t ((σ v).trans (ht _ (Ne.symm h)) (topChoice_spec σ v t h))

-- Under a consistent pseudometric, a voter is at least as close to its top choice as to every
-- candidate.
theorem dist_topChoice_le [Finite C] [Nonempty C] {σ : Profile C V} {d : PseudoMetric (V ⊕ C) ℝ}
    (hd : IsConsistent σ d) (v : V) (c : C) :
    d (.inl v) (.inr (topChoice σ v)) ≤ d (.inl v) (.inr c) := by
  by_contra h
  have h1 := hd v c (topChoice σ v) (not_le.1 h)
  by_cases hc : c = topChoice σ v
  · subst hc
    exact (σ v).irrefl _ h1
  · exact (σ v).irrefl _ ((σ v).trans (topChoice_spec σ v c hc) h1)

/-! ### The domination graph -/

/-- **Domination graph of a candidate.** For a type $V$ of voters, finitely many candidates $C$
(at least one), a ranking profile $\sigma$, giving each voter $v$ a strict total ranking $\succ_v$
of $C$, and a candidate $a$, let $\mathrm{top}(v)$ be the candidate that $v$ ranks first. The
domination graph $G_\sigma(a)$ is the bipartite graph whose two sides are copies of $V$, with an
edge between $v$ on the left and $v'$ on the right exactly when $v$ ranks $a$ at least as high as
$\mathrm{top}(v')$, that is, $a = \mathrm{top}(v')$ or $a \succ_v \mathrm{top}(v')$, and no edge
between two vertices of the same side.

Source: introduced here, for the integral domination graph $G_E(a)$ of V. Gkatzelis, D. Halpern
and N. Shah, *Resolving the optimal metric distortion conjecture*, FOCS 2020, arXiv:2004.07447v2
(the version read): Section 3, Definition 5 (p. 9), with the top choice and weak defeat of
Section 2 (p. 4), which are stated there for a finite set of voters and a finite set of
candidates. -/
def dominationGraph [Finite C] [Nonempty C] (σ : Profile C V) (a : C) : SimpleGraph (V ⊕ V) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | .inl v, .inr v' => a = topChoice σ v' ∨ (σ v).lt a (topChoice σ v')
    | _, _ => False

-- An edge from `v` on the left to `v'` on the right: `v` ranks `a` at least as high as `top(v')`.
@[simp]
theorem dominationGraph_adj_inl_inr [Finite C] [Nonempty C] (σ : Profile C V) (a : C) (v v' : V) :
    (dominationGraph σ a).Adj (.inl v) (.inr v') ↔
      a = topChoice σ v' ∨ (σ v).lt a (topChoice σ v') := by
  simp [dominationGraph, SimpleGraph.fromRel_adj]

-- The same edge, read from the right.
@[simp]
theorem dominationGraph_adj_inr_inl [Finite C] [Nonempty C] (σ : Profile C V) (a : C) (v v' : V) :
    (dominationGraph σ a).Adj (.inr v') (.inl v) ↔
      a = topChoice σ v' ∨ (σ v).lt a (topChoice σ v') := by
  rw [SimpleGraph.adj_comm, dominationGraph_adj_inl_inr]

-- No edge joins two voters on the left.
@[simp]
theorem not_dominationGraph_adj_inl_inl [Finite C] [Nonempty C] (σ : Profile C V) (a : C)
    (v w : V) : ¬ (dominationGraph σ a).Adj (.inl v) (.inl w) := by
  simp [dominationGraph, SimpleGraph.fromRel_adj]

-- No edge joins two voters on the right.
@[simp]
theorem not_dominationGraph_adj_inr_inr [Finite C] [Nonempty C] (σ : Profile C V) (a : C)
    (v w : V) : ¬ (dominationGraph σ a).Adj (.inr v) (.inr w) := by
  simp [dominationGraph, SimpleGraph.fromRel_adj]

/-! ### Perfect matchings -/

-- The subgraph of the domination graph matching each `v` on the left to `π v` on the right.
private def matchingOfEquiv [Finite C] [Nonempty C] (σ : Profile C V) (a : C) (π : V ≃ V)
    (hπ : ∀ v, a = topChoice σ (π v) ∨ (σ v).lt a (topChoice σ (π v))) :
    (dominationGraph σ a).Subgraph where
  verts := Set.univ
  Adj x y := match x, y with
    | .inl v, .inr w => w = π v
    | .inr w, .inl v => w = π v
    | _, _ => False
  adj_sub {x y} h := by
    rcases x with v | w <;> rcases y with v' | w'
    · exact h.elim
    · simp only at h
      subst h
      exact (dominationGraph_adj_inl_inr σ a v _).2 (hπ v)
    · simp only at h
      subst h
      exact (dominationGraph_adj_inr_inl σ a v' _).2 (hπ v')
    · exact h.elim
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun x y h => by
    rcases x with v | w <;> rcases y with v' | w'
    · exact h.elim
    · exact h
    · exact h
    · exact h.elim⟩

/-- **Perfect matchings of the domination graph are bijections.** For a type $V$ of voters,
finitely many candidates $C$ (at least one), a ranking profile $\sigma$, giving each voter $v$ a
strict total ranking $\succ_v$ of $C$, and a candidate $a$, let $\mathrm{top}(v)$ be the
candidate that $v$ ranks first, write $a \succeq_v c$ for $a = c$ or $a \succ_v c$, and let
$G_\sigma(a)$ be the domination graph of $a$, on two copies of $V$, with an edge between $v$ on
the left and $v'$ on the right exactly when $a \succeq_v \mathrm{top}(v')$. A perfect matching of
$G_\sigma(a)$, a set of its edges meeting every vertex exactly once, amounts to a bijection
$\pi : V \to V$ with $a \succeq_v \mathrm{top}(\pi(v))$ for every voter $v$:

1. for every perfect matching $M$ of $G_\sigma(a)$ there is such a bijection $\pi$, and $M$
   matches each voter $v$ on the left to $\pi(v)$ on the right;
2. for every such bijection $\pi$ there is a perfect matching of $G_\sigma(a)$ that matches each
   voter $v$ on the left to $\pi(v)$ on the right.

Source: derived here, for the perfect matchings of the integral domination graph in Corollary 1
(p. 9) of V. Gkatzelis, D. Halpern and N. Shah, *Resolving the optimal metric distortion
conjecture*, FOCS 2020, arXiv:2004.07447v2 (the version read), Section 3, which describes them
there as bijections $M : V \to V$ with $a \succeq_i \mathrm{top}(M(i))$ for every voter $i$, for a
finite set of voters and a finite set of candidates. -/
theorem exists_equiv_of_isPerfectMatching_and_exists_isPerfectMatching [Finite C] [Nonempty C]
    (σ : Profile C V) (a : C) :
    (∀ M : (dominationGraph σ a).Subgraph, M.IsPerfectMatching →
      ∃ π : V ≃ V, (∀ v, a = topChoice σ (π v) ∨ (σ v).lt a (topChoice σ (π v))) ∧
        ∀ v w, M.Adj (.inl v) (.inr w) ↔ w = π v) ∧
    ∀ π : V ≃ V, (∀ v, a = topChoice σ (π v) ∨ (σ v).lt a (topChoice σ (π v))) →
      ∃ M : (dominationGraph σ a).Subgraph, M.IsPerfectMatching ∧
        ∀ v w, M.Adj (.inl v) (.inr w) ↔ w = π v := by
  refine ⟨fun M hM => ?_, fun π hπ => ⟨matchingOfEquiv σ a π hπ, ?_, fun v w => Iff.rfl⟩⟩
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    -- Each voter on one side has exactly one partner, on the other side.
    have hl : ∀ v, ∃ w, M.Adj (.inl v) (.inr w) := fun v => by
      obtain ⟨x, hx, -⟩ := hM (.inl v)
      rcases x with u | w
      · exact absurd (M.adj_sub hx) (not_dominationGraph_adj_inl_inl σ a v u)
      · exact ⟨w, hx⟩
    have hr : ∀ w, ∃ v, M.Adj (.inr w) (.inl v) := fun w => by
      obtain ⟨x, hx, -⟩ := hM (.inr w)
      rcases x with v | u
      · exact ⟨v, hx⟩
      · exact absurd (M.adj_sub hx) (not_dominationGraph_adj_inr_inr σ a w u)
    choose f hf using hl
    choose g hg using hr
    have huniq : ∀ x y z, M.Adj x y → M.Adj x z → y = z := fun x y z hy hz =>
      (hM x).unique hy hz
    have hgf : ∀ v, g (f v) = v := fun v =>
      Sum.inl_injective (huniq _ _ _ (hg (f v)) (M.adj_symm (hf v)))
    have hfg : ∀ w, f (g w) = w := fun w =>
      Sum.inr_injective (huniq _ _ _ (hf (g w)) (M.adj_symm (hg w)))
    refine ⟨⟨f, g, hgf, hfg⟩, fun v => ?_, fun v w => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (dominationGraph_adj_inl_inr σ a v (f v)).1 (M.adj_sub (hf v))
    · exact Sum.inr_injective (huniq _ _ _ h (hf v))
    · subst h
      exact hf v
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    rintro (v | w)
    · refine ⟨.inr (π v), rfl, fun y hy => ?_⟩
      rcases y with u | w
      · exact hy.elim
      · exact congrArg Sum.inr hy
    · refine ⟨.inl (π.symm w), by simp [matchingOfEquiv], fun y hy => ?_⟩
      rcases y with v | u
      · have : w = π v := hy
        subst this
        simp
      · exact hy.elim

/-! ### The distortion certificate -/

/-- **A perfect matching in the domination graph certifies distortion three.** For a finite type
$V$ of voters, finitely many candidates $C$ (at least one), a ranking profile $\sigma$, giving each
voter $v$ a strict total ranking $\succ_v$ of $C$, and a candidate $a$, let $G_\sigma(a)$ be the
domination graph of $a$: the bipartite graph on two copies of $V$ with an edge between $v$ on the
left and $v'$ on the right exactly when $v$ ranks $a$ at least as high as the candidate that $v'$
ranks first. If $G_\sigma(a)$ has a perfect matching, then for every pseudometric $d$ on
$V \sqcup C$ consistent with $\sigma$ (whenever $d(v, c) < d(v, c')$, voter $v$ ranks $c$ above
$c'$) and every candidate $b$,
$$\mathrm{SC}(a, d) \le 3\, \mathrm{SC}(b, d),$$
where $\mathrm{SC}(c, d) = \sum_{v \in V} d(v, c)$ is the social cost of $c$.

Source: V. Gkatzelis, D. Halpern and N. Shah, *Resolving the optimal metric distortion
conjecture*, FOCS 2020 (not read; unverified), read in arXiv:2004.07447v2: the upper bound in the
proof of Theorem 1 (Section 4, pp. 9–10) at $\alpha = 1$, which bounds there, by $2 + \alpha$ times
the cost of any candidate, the cost of a candidate with a perfect matching in its integral
domination graph, for metrics on finite sets of voters and candidates; every metric is
$1$-decisive (Section 4, p. 9). -/
theorem socialCost_le_three_mul_of_isPerfectMatching [Fintype V] [Finite C] [Nonempty C]
    {σ : Profile C V} {a : C} {M : (dominationGraph σ a).Subgraph} (hM : M.IsPerfectMatching)
    {d : PseudoMetric (V ⊕ C) ℝ} (hd : IsConsistent σ d) (b : C) :
    socialCost d a ≤ 3 * socialCost d b := by
  obtain ⟨π, hπ, -⟩ := (exists_equiv_of_isPerfectMatching_and_exists_isPerfectMatching σ a).1 M hM
  -- Each voter is at most as far from `a` as from the top choice of its partner `π v`, which in
  -- turn is at most as far from `π v` as `b` is.
  have hle : ∀ v, d (.inl v) (.inr a) ≤ d (.inl v) (.inr b) + 2 * d (.inl (π v)) (.inr b) := by
    intro v
    have h1 : d (.inl v) (.inr a) ≤ d (.inl v) (.inr (topChoice σ (π v))) := by
      rcases hπ v with h | h
      · exact (congrArg (fun c => d (.inl v) (.inr c)) h).le
      · exact not_lt.1 fun h' => (σ v).irrefl a ((σ v).trans h (hd v _ _ h'))
    have h2 := d.triangle (.inl v) (.inr b) (.inr (topChoice σ (π v)))
    have h3 := d.triangle (.inr b) (.inl (π v)) (.inr (topChoice σ (π v)))
    have h4 := dist_topChoice_le hd (π v) b
    rw [d.symm (.inr b) (.inl (π v))] at h3
    linarith
  have hsum : ∑ v, d (.inl (π v)) (.inr b) = ∑ v, d (.inl v) (.inr b) :=
    Equiv.sum_comp π fun w => d (.inl w) (.inr b)
  unfold socialCost
  calc ∑ v, d (.inl v) (.inr a)
      ≤ ∑ v, (d (.inl v) (.inr b) + 2 * d (.inl (π v)) (.inr b)) :=
        Finset.sum_le_sum fun v _ => hle v
    _ = 3 * ∑ v, d (.inl v) (.inr b) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
        ring

end MathlibExt.GameTheory.SocialChoice.MetricDistortion

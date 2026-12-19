/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Distribution of the number of shortest paths by x-polynomials

For a finite network whose edges are present independently, `shortestCount_distribution` states
that the x-polynomial of Ren, Ay and Kahveci, the product of one edge polynomial per edge, after
the collapse and select operators, is the probability generating polynomial of the number of
shortest present `s`–`t` paths, and that its coefficients give the expectation. It also states
the expansion of the x-polynomial over edge patterns, what collapse and select compute on each
pattern, the attained maximum count, and the soundness of early collapse and early select.

## Main results

* `shortestCount_distribution`: the whole statement above, with the full name it had as a wanted
  statement in `WantedExt.Biology.ShortestPathCountWanted`; the definitions keep their names too.

## Implementation notes

The proof is derived here. Expanding the product of the edge polynomials gives one monomial per
edge pattern `A`, with exponent `pathExponent H A` and coefficient `patternWeight p F A`. Collapse,
select and early collapse act monomial by monomial (`collapse`, `select` and `collapseAt` are sums
over the support, so they are additive), so they can be computed on that expansion even though
equal monomials merge in the polynomial. A path is complete in a pattern exactly when its exponent
reaches its length, so select returns `shortestCount H A` on the pattern `A`, and grouping the
patterns by that count gives the probabilities of `μ`. For early collapse, the factors left after
the edges of path `i` contain no `x_i`; for early select, they change no completed path of length
at most `k`, and their coefficients sum to `∏ (p e + (1 - p e)) = 1`.

These are the source's arguments: the proof of Theorem 1 (p. 6) reads the distribution off the
selected terms, and the proof of Lemma 1 (pp. 7–8) uses that the coefficients of the remaining edge
polynomials sum to `∏ (p_i + q_i) = 1`.

## References

* [Y. Ren, A. Ay and T. Kahveci, *Shortest path counting in probabilistic biological networks*
  (Definition 1 and Eqs. (2)–(3), p. 4; Eqs. (4)–(6), p. 5; Eqs. (7)–(8), Theorem 1 and
  Corollary 1, p. 6; Lemma 1, p. 7)][ren2018shortestpath]
-/

@[expose] public section

namespace WantedExt.Biology.ShortestPathCountWanted

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- Edge identities along a quiver path, in reverse traversal order. -/
def edgeLabels {V E : Type*} [Quiver V]
    (label : {a b : V} → (a ⟶ b) → E) {s t : V} : Quiver.Path s t → List E
  | .nil => []
  | .cons q e => label e :: edgeLabels label q

open Classical in
/-- The edges used by at least one indexed path. -/
def usedEdges {I E : Type*} [Fintype I] (H : I → Finset E) : Finset E :=
  Finset.univ.biUnion H

open Classical in
/-- Present paths in the edge realization `A`. -/
def presentPaths {I E : Type*} [Fintype I] (H : I → Finset E)
    (A : Finset E) : Finset I :=
  Finset.univ.filter (fun i => H i ⊆ A)

open Classical in
/-- Number of present paths of minimum length; the empty family gives zero. -/
def shortestCount {I E : Type*} [Fintype I] (H : I → Finset E)
    (A : Finset E) : ℕ :=
  ((presentPaths H A).filter fun i =>
    ∀ j ∈ presentPaths H A, (H i).card ≤ (H j).card).card

open Classical in
/-- Largest value of `shortestCount H A` over all edge realizations `A ⊆ usedEdges H`,
realizations of probability zero included. -/
def maxCount {I E : Type*} [Fintype I] (H : I → Finset E) : ℕ :=
  (usedEdges H).powerset.sup (shortestCount H)

open Classical in
/-- Probability weight of a presence/absence pattern on the edge set `F`. -/
def patternWeight {E : Type*} (p : E → ℝ) (F A : Finset E) : ℝ :=
  ∏ e ∈ F, if e ∈ A then p e else 1 - p e

open Classical in
/-- The edge polynomial of `e`: `p e` times the product of the variables of the paths through
`e`, plus `1 - p e`. -/
def edgeFactor {I E : Type*} [Fintype I] (H : I → Finset E)
    (p : E → ℝ) (e : E) : MvPolynomial I ℝ :=
  MvPolynomial.C (p e) *
      ∏ i ∈ Finset.univ.filter (fun i => e ∈ H i), MvPolynomial.X i +
    MvPolynomial.C (1 - p e)

open Classical in
/-- Product of the factors already processed. -/
def edgeProduct {I E : Type*} [Fintype I] (H : I → Finset E)
    (p : E → ℝ) (F : Finset E) : MvPolynomial I ℝ :=
  ∏ e ∈ F, edgeFactor H p e

open Classical in
/-- Path exponents of the expansion summand indexed by the present edge set `A`. -/
def pathExponent {I E : Type*} [Fintype I] (H : I → Finset E)
    (A : Finset E) : I →₀ ℕ :=
  ∑ i, Finsupp.single i (H i ∩ A).card

open Classical in
/-- Counts completed paths by length, including paths of length zero. -/
def collapsedExponent {I E : Type*} [Fintype I] (H : I → Finset E)
    (c : I →₀ ℕ) : ℕ →₀ ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => c i = (H i).card),
    Finsupp.single (H i).card 1

open Classical in
/-- Sends each monomial `a ∏ x_i^{c_i}` to `a ∏_l t_l^{n_l}`, where `n_l` counts the paths of
length `l` whose exponent equals their length (`collapsedExponent`), and extends additively. -/
def collapse {I E : Type*} [Fintype I] (H : I → Finset E)
    (P : MvPolynomial I ℝ) : MvPolynomial ℕ ℝ :=
  ∑ c ∈ P.support, MvPolynomial.monomial (collapsedExponent H c) (P.coeff c)

open Classical in
/-- Multiplicity at the smallest occurring length, or zero for a constant monomial. -/
def selectedCount (d : ℕ →₀ ℕ) : ℕ :=
  if h : d.support.Nonempty then d (d.support.min' h) else 0

open Classical in
/-- Sends each length monomial `a ∏_l t_l^{d_l}` to `a y^{d_r}`, where `r` is the smallest length
with `d_r > 0` (`y^0` when `d = 0`; `selectedCount`), and extends additively. -/
def select (P : MvPolynomial ℕ ℝ) : Polynomial ℝ :=
  ∑ d ∈ P.support, Polynomial.monomial (selectedCount d) (P.coeff d)

open Classical in
/-- Collapse just path `i`; other path variables and length variables have distinct tags. -/
def collapsedAtExponent {I E : Type*} [Fintype I] (H : I → Finset E)
    (i : I) (c : I →₀ ℕ) : Sum I ℕ →₀ ℕ :=
  (∑ j ∈ Finset.univ.erase i, Finsupp.single (Sum.inl j) (c j)) +
    if c i = (H i).card then Finsupp.single (Sum.inr (H i).card) 1 else 0

open Classical in
/-- Monomial-wise early collapse of one completed path. -/
def collapseAt {I E : Type*} [Fintype I] (H : I → Finset E)
    (i : I) (P : MvPolynomial I ℝ) : MvPolynomial (Sum I ℕ) ℝ :=
  ∑ c ∈ P.support, MvPolynomial.monomial (collapsedAtExponent H i c) (P.coeff c)

open Classical in
/-- Terms containing a completed length-`k` path and no completed shorter path. -/
def eligiblePart {I E : Type*} [Fintype I] (H : I → Finset E)
    (k : ℕ) (P : MvPolynomial I ℝ) : MvPolynomial I ℝ :=
  ∑ c ∈ P.support.filter (fun c =>
      (∃ i, (H i).card = k ∧ c i = (H i).card) ∧
        ∀ i, (H i).card < k → c i ≠ (H i).card),
    MvPolynomial.monomial c (P.coeff c)


section Lemmas

variable {V E I : Type*}

private lemma length_edgeLabels [Quiver V] (label : {a b : V} → (a ⟶ b) → E) {s t : V}
    (q : Quiver.Path s t) : (edgeLabels label q).length = q.length := by
  induction q with
  | nil => rfl
  | cons q e ih => simp [edgeLabels, ih]

open Classical in
private lemma pathExponent_apply [Fintype I] (H : I → Finset E) (A : Finset E) (i : I) :
    pathExponent H A i = (H i ∩ A).card := by
  simp [pathExponent, Finset.sum_apply', Finsupp.single_apply]

open Classical in
private lemma collapsedExponent_apply [Fintype I] (H : I → Finset E) (c : I →₀ ℕ) (ℓ : ℕ) :
    collapsedExponent H c ℓ =
      (Finset.univ.filter fun i => c i = (H i).card ∧ (H i).card = ℓ).card := by
  simp [collapsedExponent, Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole,
    Finset.filter_filter]

open Classical in
private lemma patternWeight_eq {p : E → ℝ} {F A : Finset E} (hA : A ⊆ F) :
    patternWeight p F A = (∏ e ∈ A, p e) * ∏ e ∈ F \ A, (1 - p e) := by
  rw [patternWeight, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext e; simp

open Classical in
private lemma sum_patternWeight (p : E → ℝ) (F : Finset E) :
    ∑ A ∈ F.powerset, patternWeight p F A = 1 := by
  have h := Finset.prod_add p (fun e => 1 - p e) F
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [patternWeight_eq (Finset.mem_powerset.1 hA)]

open Classical in
private lemma edgeProduct_eq_sum [Fintype I] (H : I → Finset E) (p : E → ℝ) (F : Finset E) :
    edgeProduct H p F =
      ∑ A ∈ F.powerset, MvPolynomial.monomial (pathExponent H A) (patternWeight p F A) := by
  rw [edgeProduct]
  simp only [edgeFactor]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAF := Finset.mem_powerset.1 hA
  rw [patternWeight_eq hAF, Finset.prod_mul_distrib, ← map_prod, ← map_prod]
  have hX : ∀ e, (∏ i ∈ Finset.univ.filter (fun i => e ∈ H i), MvPolynomial.X i :
      MvPolynomial I ℝ) = MvPolynomial.monomial
        (∑ i ∈ Finset.univ.filter (fun i => e ∈ H i), Finsupp.single i 1) 1 := by
    intro e
    rw [MvPolynomial.monomial_sum_one]
    rfl
  have key : (∑ e ∈ A, ∑ i ∈ Finset.univ.filter (fun i => e ∈ H i), Finsupp.single i 1) =
      pathExponent H A := by
    ext i
    rw [pathExponent_apply]
    simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.sum_boole, Nat.cast_id]
    rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
  simp_rw [hX]
  rw [← MvPolynomial.monomial_sum_one, key, MvPolynomial.C_mul_monomial, mul_one, mul_comm,
    MvPolynomial.C_mul_monomial, mul_comm]


open Classical in
private lemma collapse_sum [Fintype I] {α : Type*} (H : I → Finset E) (s : Finset α)
    (g : α → I →₀ ℕ) (w : α → ℝ) :
    collapse H (∑ a ∈ s, MvPolynomial.monomial (g a) (w a)) =
      ∑ a ∈ s, MvPolynomial.monomial (collapsedExponent H (g a)) (w a) := by
  have h : ∀ P : MvPolynomial I ℝ, collapse H P =
      Finsupp.sum (AddMonoidAlgebra.coeff P)
        (fun c b => MvPolynomial.monomial (collapsedExponent H c) b) :=
    fun P => MvPolynomial.sum_def.symm
  rw [h, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (fun _ => map_zero _)
      (fun _ _ _ => map_add _ _ _)]
  exact Finset.sum_congr rfl fun a _ => MvPolynomial.sum_monomial_eq (map_zero _)

open Classical in
private lemma select_sum {α : Type*} (s : Finset α) (g : α → ℕ →₀ ℕ) (w : α → ℝ) :
    select (∑ a ∈ s, MvPolynomial.monomial (g a) (w a)) =
      ∑ a ∈ s, Polynomial.monomial (selectedCount (g a)) (w a) := by
  have h : ∀ P : MvPolynomial ℕ ℝ, select P =
      Finsupp.sum (AddMonoidAlgebra.coeff P)
        (fun d b => Polynomial.monomial (selectedCount d) b) :=
    fun P => MvPolynomial.sum_def.symm
  rw [h, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (fun _ => map_zero _)
      (fun _ _ _ => map_add _ _ _)]
  exact Finset.sum_congr rfl fun a _ => MvPolynomial.sum_monomial_eq (map_zero _)

open Classical in
private lemma collapseAt_sum [Fintype I] {α : Type*} (H : I → Finset E) (i : I) (s : Finset α)
    (g : α → I →₀ ℕ) (w : α → ℝ) :
    collapseAt H i (∑ a ∈ s, MvPolynomial.monomial (g a) (w a)) =
      ∑ a ∈ s, MvPolynomial.monomial (collapsedAtExponent H i (g a)) (w a) := by
  have h : ∀ P : MvPolynomial I ℝ, collapseAt H i P =
      Finsupp.sum (AddMonoidAlgebra.coeff P)
        (fun c b => MvPolynomial.monomial (collapsedAtExponent H i c) b) :=
    fun P => MvPolynomial.sum_def.symm
  rw [h, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (fun _ => map_zero _)
      (fun _ _ _ => map_add _ _ _)]
  exact Finset.sum_congr rfl fun a _ => MvPolynomial.sum_monomial_eq (map_zero _)

open Classical in
private lemma selectedCount_eq_of_agree {d d' : ℕ →₀ ℕ} {k : ℕ} (hagree : ∀ ℓ ≤ k, d ℓ = d' ℓ)
    (hk : d k ≠ 0) : selectedCount d = selectedCount d' := by
  have hk' : d' k ≠ 0 := by rwa [← hagree k le_rfl]
  have hs : d.support.Nonempty := ⟨k, Finsupp.mem_support_iff.2 hk⟩
  have hs' : d'.support.Nonempty := ⟨k, Finsupp.mem_support_iff.2 hk'⟩
  have hm : d.support.min' hs ≤ k := Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hk)
  have hm' : d'.support.min' hs' ≤ k := Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hk')
  have h1 : d.support.min' hs ≤ d'.support.min' hs' := by
    refine Finset.min'_le _ _ (Finsupp.mem_support_iff.2 ?_)
    rw [hagree _ hm']
    exact Finsupp.mem_support_iff.1 (Finset.min'_mem _ _)
  have h2 : d'.support.min' hs' ≤ d.support.min' hs := by
    refine Finset.min'_le _ _ (Finsupp.mem_support_iff.2 ?_)
    rw [← hagree _ hm]
    exact Finsupp.mem_support_iff.1 (Finset.min'_mem _ _)
  rw [selectedCount, selectedCount, dite_eq_left hs, dite_eq_left hs', le_antisymm h1 h2,
    hagree _ hm']

open Classical in
private lemma collapsedExponent_pathExponent [Fintype I] (H : I → Finset E) (A : Finset E) (ℓ : ℕ) :
    collapsedExponent H (pathExponent H A) ℓ =
      ((presentPaths H A).filter (fun i => (H i).card = ℓ)).card := by
  rw [collapsedExponent_apply, presentPaths, Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [pathExponent_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left h1.ge),
      h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [Finset.inter_eq_left.2 h1], h2⟩

open Classical in
private lemma selectedCount_collapsedExponent [Fintype I] (H : I → Finset E) (A : Finset E) :
    selectedCount (collapsedExponent H (pathExponent H A)) = shortestCount H A := by
  set d := collapsedExponent H (pathExponent H A) with hd
  have hdℓ := collapsedExponent_pathExponent H A
  rcases (presentPaths H A).eq_empty_or_nonempty with hS | hS
  · have : d.support = ∅ := by
      ext ℓ
      simp only [Finsupp.mem_support_iff, ne_eq, Finset.notMem_empty, iff_false, not_not]
      rw [hd, hdℓ, hS]; simp
    rw [selectedCount, dite_eq_right (by rw [this]; simp), shortestCount, hS]
    simp
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ (fun i => (H i).card) hS
    have hmem : (H i₀).card ∈ d.support := by
      rw [Finsupp.mem_support_iff, hd, hdℓ]
      exact Finset.card_ne_zero.2 ⟨i₀, Finset.mem_filter.2 ⟨hi₀, rfl⟩⟩
    have hne : d.support.Nonempty := ⟨_, hmem⟩
    have hmin' : d.support.min' hne = (H i₀).card := by
      refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun ℓ hℓ => ?_)
      rw [Finsupp.mem_support_iff, hd, hdℓ] at hℓ
      obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 hℓ
      rw [Finset.mem_filter] at hi
      rw [← hi.2]
      exact hmin i hi.1
    rw [selectedCount, dite_eq_left hne, hmin', hd, hdℓ, shortestCount]
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    constructor
    · intro h
      exact fun j hj => h ▸ hmin j hj
    · intro h
      exact le_antisymm (h i₀ hi₀) (hmin i hi)

open Classical in
private lemma pathExponent_apply_eq_zero [Fintype I] {H : I → Finset E} {B F : Finset E} {j : I}
    (hB : Disjoint B F) (hj : H j ⊆ F) : pathExponent H B j = 0 := by
  rw [pathExponent_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [Finset.mem_inter] at he
  exact Finset.disjoint_left.1 hB he.2 (hj he.1)

open Classical in
private lemma collapsedAtExponent_add [Fintype I] (H : I → Finset E) (i : I) (c c' : I →₀ ℕ)
    (hc' : c' i = 0) :
    collapsedAtExponent H i (c + c') =
      collapsedAtExponent H i c + Finsupp.mapDomain Sum.inl c' := by
  have hmap : Finsupp.mapDomain Sum.inl c' =
      ∑ j ∈ Finset.univ.erase i, Finsupp.single (Sum.inl j : Sum I ℕ) (c' j) := by
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _),
      Finset.sum_erase _ (by rw [hc', Finsupp.single_zero])]
  rw [hmap, collapsedAtExponent, collapsedAtExponent]
  simp only [Finsupp.coe_add, Pi.add_apply, hc', add_zero, Finsupp.single_add,
    Finset.sum_add_distrib]
  abel

open Classical in
private lemma edgeProduct_sdiff_mul [Fintype I] (H : I → Finset E) (p : E → ℝ) {F U : Finset E}
    (hF : F ⊆ U) : edgeProduct H p U = edgeProduct H p F * edgeProduct H p (U \ F) := by
  rw [edgeProduct, edgeProduct, edgeProduct, mul_comm, Finset.prod_sdiff hF]

end Lemmas

set_option linter.unusedFintypeInType false in
open Classical in
/-- For a finite independent-edge network, the collapsed and selected x-polynomial is
the probability generating polynomial of the number of shortest present paths, and its
coefficients give the expectation. The indexed expansion has one summand per edge pattern;
equal monomials may merge and zero-weight summands may disappear.

The enumeration contains every vertex-simple `s`–`t` quiver path exactly once. Edge labels
identify the independently sampled edges and do not repeat within a simple path. Directed
edges retain their orientation; opposite arrows may share a label for an undirected edge.
Lengths count edges. When `s = t`, the empty path is included and collapse checks all path
indices, including those absent from exponent support. Only edges on some path are sampled
by `μ`; its product mass formula expresses their independence. Finite vertices, edge identities
and path indices make the expansion, maximum and expectation finite.

Early collapse commutes with the remaining factors once all edges of the selected path have
been processed. Early select finalizes the eligible terms once every path of length at most
the current length is resolved; terms with a shorter present path have already been removed.
The selection equality aggregates all remaining presence/absence patterns, whose total mass
is one, rather than identifying their individual probability weights.

The hypotheses `_hV` (that `V` is finite), `_hsimple`, `_hinjective` and `_hcomplete` (that
`paths` lists each vertex-simple `s`–`t` path exactly once) are part of the statement but unused:
every conclusion holds for any indexed family of paths whose edge labels are distinct
(`hedgeDistinct`) and whose edge sets are `H` (`hH`).

Source: Y. Ren, A. Ay and T. Kahveci, "Shortest path counting in probabilistic biological
networks", BMC Bioinformatics (2018), Definition 1, Eqs. (2)–(8), Theorem 1,
Corollary 1 and Lemma 1, https://doi.org/10.1186/s12859-018-2480-z. -/
theorem shortestCount_distribution
    {V E I : Type*} [_hV : Fintype V] [Fintype E] [Fintype I] [Quiver V]
    [MeasurableSpace (Finset E)] [MeasurableSingletonClass (Finset E)]
    (s t : V) (label : {a b : V} → (a ⟶ b) → E)
    (paths : I → Quiver.Path s t) (H : I → Finset E)
    (_hsimple : ∀ i, (t :: (paths i).toList).Nodup)
    (_hinjective : Function.Injective paths)
    (_hcomplete : ∀ q : Quiver.Path s t, (t :: q.toList).Nodup → ∃ i, paths i = q)
    (hedgeDistinct : ∀ i, (edgeLabels label (paths i)).Nodup)
    (hH : ∀ i, H i = (edgeLabels label (paths i)).toFinset)
    (p : E → ℝ) (hp : ∀ e ∈ usedEdges H, 0 ≤ p e ∧ p e ≤ 1)
    (μ : PMF (Finset E))
    (hindependent : ∀ A, μ A = if A ⊆ usedEdges H then
      ENNReal.ofReal (patternWeight p (usedEdges H) A) else 0) :
    let Z := edgeProduct H p (usedEdges H)
    let pk := fun k => ((μ.map (shortestCount H)) k).toReal
    (∀ i, (H i).card = (paths i).length) ∧
    (∀ A, presentPaths H A = ∅ → shortestCount H A = 0) ∧
    (usedEdges H).powerset.card = 2 ^ (usedEdges H).card ∧
    (∀ F ⊆ usedEdges H, edgeProduct H p F =
      ∑ A ∈ F.powerset, MvPolynomial.monomial (pathExponent H A) (patternWeight p F A)) ∧
    (∀ A ⊆ usedEdges H, ∀ ℓ, collapsedExponent H (pathExponent H A) ℓ =
      ((presentPaths H A).filter (fun i => (H i).card = ℓ)).card) ∧
    (∀ A ⊆ usedEdges H,
      selectedCount (collapsedExponent H (pathExponent H A)) = shortestCount H A) ∧
    select (collapse H Z) =
      ∑ k ∈ Finset.range (maxCount H + 1), Polynomial.monomial k (pk k) ∧
    (∀ k, (select (collapse H Z)).coeff k = pk k) ∧
    (∫ A, (shortestCount H A : ℝ) ∂μ.toMeasure) =
      ∑ k ∈ Finset.range (maxCount H + 1), (k : ℝ) * pk k ∧
    ((∃ A ⊆ usedEdges H, shortestCount H A = maxCount H) ∧
      ∀ A ⊆ usedEdges H, shortestCount H A ≤ maxCount H) ∧
    (∀ F ⊆ usedEdges H, ∀ i, H i ⊆ F →
      collapseAt H i Z = collapseAt H i (edgeProduct H p F) *
        MvPolynomial.rename Sum.inl (edgeProduct H p (usedEdges H \ F))) ∧
    (∀ F ⊆ usedEdges H, ∀ k, (∀ i, (H i).card ≤ k → H i ⊆ F) →
      let P := eligiblePart H k (edgeProduct H p F)
      select (collapse H P) =
        select (collapse H (P * edgeProduct H p (usedEdges H \ F)))) := by
  intro Z pk
  have hw : ∀ A, 0 ≤ patternWeight p (usedEdges H) A := fun A =>
    Finset.prod_nonneg fun e he => by
      split_ifs
      · exact (hp e he).1
      · linarith [(hp e he).2]
  have hpk : ∀ k, pk k = ∑ A ∈ (usedEdges H).powerset with shortestCount H A = k,
      patternWeight p (usedEdges H) A := by
    intro k
    simp only [pk, PMF.map_apply, tsum_fintype, hindependent]
    rw [ENNReal.toReal_sum (fun A _ => by split_ifs <;> simp), Finset.sum_filter,
      ← Finset.sum_subset (Finset.subset_univ (usedEdges H).powerset)]
    · refine Finset.sum_congr rfl fun A hA => ?_
      rw [ite_eq_left (Finset.mem_powerset.1 hA)]
      by_cases h : shortestCount H A = k
      · rw [ite_eq_left h.symm, ite_eq_left h, ENNReal.toReal_ofReal (hw A)]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
    · intro A _ hA
      have hA' : ¬ A ⊆ usedEdges H := by simpa using hA
      simp [hA']
  have hmaps : ∀ A ∈ (usedEdges H).powerset,
      shortestCount H A ∈ Finset.range (maxCount H + 1) := fun A hA =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := shortestCount H) hA))
  have hsel : select (collapse H Z) = ∑ A ∈ (usedEdges H).powerset,
      Polynomial.monomial (shortestCount H A) (patternWeight p (usedEdges H) A) := by
    rw [show Z = _ from edgeProduct_eq_sum H p _, collapse_sum, select_sum]
    exact Finset.sum_congr rfl fun A _ => by rw [selectedCount_collapsedExponent]
  have h7 : select (collapse H Z) =
      ∑ k ∈ Finset.range (maxCount H + 1), Polynomial.monomial k (pk k) := by
    rw [hsel, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpk, map_sum]
    exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2]
  have hpk0 : ∀ k, k ∉ Finset.range (maxCount H + 1) → pk k = 0 := by
    intro k hk
    rw [hpk, Finset.sum_eq_zero]
    intro A hA
    rw [Finset.mem_filter] at hA
    exact absurd (hA.2 ▸ hmaps A hA.1) hk
  refine ⟨fun i => ?_, fun A h => ?_, Finset.card_powerset _, fun F _ => edgeProduct_eq_sum H p F,
    fun A _ ℓ => collapsedExponent_pathExponent H A ℓ,
    fun A _ => selectedCount_collapsedExponent H A, h7, fun k => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH, List.toFinset_card_of_nodup (hedgeDistinct i), length_edgeLabels]
  · simp [shortestCount, h]
  · rw [h7, Polynomial.finsetSum_coeff,
      Finset.sum_congr rfl
        (fun x _ => Polynomial.coeff_monomial_apply (n := x) (m := k) (a := pk x)),
      Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact (hpk0 k hk).symm
  · rw [PMF.integral_eq_sum]
    have : ∀ A, (μ A).toReal • (shortestCount H A : ℝ) =
        if A ∈ (usedEdges H).powerset then
          (shortestCount H A : ℝ) * patternWeight p (usedEdges H) A else 0 := by
      intro A
      simp only [hindependent A, smul_eq_mul, Finset.mem_powerset]
      split_ifs
      · rw [ENNReal.toReal_ofReal (hw A), mul_comm]
      · simp
    simp only [this]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2]
  · obtain ⟨A, hA, hsup⟩ := Finset.exists_mem_eq_sup _ (Finset.powerset_nonempty _)
      (shortestCount H)
    exact ⟨⟨A, Finset.mem_powerset.1 hA, hsup.symm⟩, fun A hA =>
      Finset.le_sup (f := shortestCount H) (Finset.mem_powerset.2 hA)⟩
  · intro F hF i hi
    have hZ : Z = edgeProduct H p F * edgeProduct H p (usedEdges H \ F) :=
      edgeProduct_sdiff_mul H p hF
    rw [hZ, edgeProduct_eq_sum H p F, edgeProduct_eq_sum H p (usedEdges H \ F),
      Finset.sum_mul_sum, ← Finset.sum_product']
    simp only [MvPolynomial.monomial_mul_monomial]
    rw [collapseAt_sum, collapseAt_sum, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_product] at hx
    have hdisj : Disjoint x.2 F :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.1 hx.2) Finset.sdiff_disjoint
    rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
      collapsedAtExponent_add H i _ _ (pathExponent_apply_eq_zero hdisj hi)]
  · intro F hF k hk P
    set S := (edgeProduct H p F).support.filter (fun c =>
      (∃ i, (H i).card = k ∧ c i = (H i).card) ∧ ∀ i, (H i).card < k → c i ≠ (H i).card)
    have hP : P = ∑ c ∈ S, MvPolynomial.monomial c ((edgeProduct H p F).coeff c) := rfl
    have hterm : ∀ c ∈ S, ∀ B ∈ (usedEdges H \ F).powerset,
        selectedCount (collapsedExponent H (c + pathExponent H B)) =
          selectedCount (collapsedExponent H c) := by
      intro c hc B hB
      have hdisj : Disjoint B F :=
        Finset.disjoint_of_subset_left (Finset.mem_powerset.1 hB) Finset.sdiff_disjoint
      obtain ⟨⟨i, hik, hci⟩, -⟩ := (Finset.mem_filter.1 hc).2
      refine (selectedCount_eq_of_agree (k := k) (fun ℓ hℓ => ?_) ?_).symm
      · rw [collapsedExponent_apply, collapsedExponent_apply]
        congr 1
        refine Finset.filter_congr fun j _ => ?_
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rw [Finsupp.add_apply, pathExponent_apply_eq_zero hdisj (hk j (h2 ▸ hℓ)), add_zero]
          exact h1
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rwa [Finsupp.add_apply, pathExponent_apply_eq_zero hdisj (hk j (h2 ▸ hℓ)),
            add_zero] at h1
      · rw [collapsedExponent_apply]
        exact Finset.card_ne_zero.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hci, hik⟩⟩
    rw [hP, edgeProduct_eq_sum H p (usedEdges H \ F), Finset.sum_mul_sum,
      ← Finset.sum_product']
    simp only [MvPolynomial.monomial_mul_monomial]
    rw [collapse_sum, select_sum, collapse_sum, select_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_congr rfl fun B hB => by rw [hterm c hc B hB], ← map_sum]
    congr 1
    dsimp only
    rw [← Finset.mul_sum, sum_patternWeight, mul_one]

end

end WantedExt.Biology.ShortestPathCountWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# An exact qubit catalyst window for Schmidt majorization

Jonathan and Plenio exhibit two incomparable Schmidt probability vectors that become comparable
when each is tensored with the same two-component probability vector. Their example uses the
larger catalyst probability $r=3/5$. For their particular pair the entire closed interval is
$3/5\le r\le5/8$. This file proves the majorization statement, not a theorem about LOCC.

We use the equal-total, equal-cardinality subset-sum criterion of `majorize_iff_exists_sum_perm`.
In the window the target entries have one common decreasing order. A fixed subset sum of a tensor
spectrum is affine in $r$, so comparisons with a fixed target prefix need only be checked at the
two endpoints. Conversely, two source entries give the upper bound and four give the lower bound.

Jonathan and Plenio, *Entanglement-assisted local manipulation of pure quantum states*, Phys.
Rev. Lett. 83 (1999), 3566–3569, [DOI](https://doi.org/10.1103/PhysRevLett.83.3566),
[arXiv:quant-ph/9905071v2, pp. 1–2](https://arxiv.org/pdf/quant-ph/9905071v2#page=2),
state Nielsen's criterion: deterministic conversion of pure bipartite states by local operations
and classical communication is equivalent to majorization of the source Schmidt probabilities by
the target probabilities. Nielsen is cited as attributed (not read). The criterion supplies the
quantum interpretation of the example; the results below concern the spectra alone.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

namespace SchmidtCatalysis

/-- **Source Schmidt probabilities.** The squared Schmidt amplitudes for the source in
Jonathan and Plenio's example, in decreasing order, are $(2/5,2/5,1/10,1/10)$.

Source: D. Jonathan and M. B. Plenio, *Entanglement-assisted local manipulation of pure quantum
states*, Phys. Rev. Lett. 83 (1999), 3566–3569,
[DOI](https://doi.org/10.1103/PhysRevLett.83.3566), read in
[arXiv:quant-ph/9905071v2, (2), p. 2](https://arxiv.org/pdf/quant-ph/9905071v2#page=2). -/
def source : Fin 4 → ℝ := ![2 / 5, 2 / 5, 1 / 10, 1 / 10]

/-- **Target Schmidt probabilities.** The target of the Jonathan–Plenio example has squared
Schmidt amplitudes $(1/2,1/4,1/4,0)$; the zero pads the distribution to the source dimension.

Source: D. Jonathan and M. B. Plenio, *Entanglement-assisted local manipulation of pure quantum
states*, Phys. Rev. Lett. 83 (1999), 3566–3569,
[DOI](https://doi.org/10.1103/PhysRevLett.83.3566), read in
[arXiv:quant-ph/9905071v2, (2), p. 2](https://arxiv.org/pdf/quant-ph/9905071v2#page=2). -/
def target : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 4, 0]

/-- **Tensor spectrum for a qubit catalyst.** Multiply each component of a Schmidt probability
vector by both $r$ and $1-r$. For $1/2\le r\le1$ these are the probabilities of the catalyst,
with the larger one first. The joint entries themselves are not assumed to be sorted.

Source: D. Jonathan and M. B. Plenio, *Entanglement-assisted local manipulation of pure quantum
states*, Phys. Rev. Lett. 83 (1999), 3566–3569,
[DOI](https://doi.org/10.1103/PhysRevLett.83.3566), read in
[arXiv:quant-ph/9905071v2, (4)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9905071v2#page=2).
The two-component parametrization is defined here. -/
def withQubit (p : Fin 4 → ℝ) (r : ℝ) (i : Fin 4 × Fin 2) : ℝ :=
  p i.1 * (if i.2 = 0 then r else 1 - r)

/-! ## Criterion for the product spectra -/

/-- Unsorted finite majorization, in the subset-sum form of `majorize_iff_exists_sum_perm`. -/
private abbrev Below {ι : Type*} [Fintype ι] (x y : ι → ℝ) :=
  (∑ i, x i = ∑ i, y i) ∧ ∀ s : Finset ι, ∃ t : Finset ι,
    t.card = s.card ∧ ∑ i ∈ s, x i ≤ ∑ i ∈ t, y i

/-- The eight product-basis labels. -/
private abbrev J := Fin 4 × Fin 2

/-- Source or target weights in twentieths, according to the flag. -/
private def weights (t : Bool) : Fin 4 → ℤ :=
  if t then ![10, 5, 5, 0] else ![8, 8, 2, 2]

/-- Integer coefficients of $r$ and $1-r$ in twenty times a subset sum. -/
private def coeff (t : Bool) (s : Finset J) : ℤ × ℤ :=
  (∑ i ∈ s, if i.2 = 0 then weights t i.1 else 0,
   ∑ i ∈ s, if i.2 = 0 then 0 else weights t i.1)

/-- Value of a linear combination with weights $r$ and $1-r$. -/
private def val (c : ℤ × ℤ) (r : ℝ) := (c.1 : ℝ) * r + (c.2 : ℝ) * (1 - r)

private lemma sum_eq (t : Bool) (s : Finset J) (r : ℝ) :
    20 * (∑ i ∈ s, withQubit (if t then target else source) r i) = val (coeff t s) r := by
  simp only [val, coeff, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl; intro ⟨i, j⟩ _
  cases t <;> fin_cases i <;> fin_cases j <;> norm_num [source, target, withQubit, weights] <;> ring

/-- Integer endpoint evaluation: at $r=p/(p+q)$, multiply the real value by $p+q$. -/
private def sample (c : ℤ × ℤ) (p q : ℤ) := c.1 * p + c.2 * q

private lemma endpoint {c d : ℤ × ℤ} {p q : ℤ} (h : sample c p q ≤ sample d p q)
    (hpos : 0 < (p : ℝ) + q) : val c (p / ((p : ℝ) + q)) ≤ val d (p / ((p : ℝ) + q)) := by
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  have he (z : ℤ × ℤ) : val z (p / ((p : ℝ) + q)) * (p + q) = (sample z p q : ℝ) := by
    unfold val sample; push_cast; field_simp; ring
  rw [he, he]; exact_mod_cast h

-- An affine difference nonnegative at both endpoints is nonnegative between them.
private lemma between {c d : ℤ × ℤ} {l r u : ℝ} (hl : l ≤ r) (hu : r ≤ u)
    (h₁ : val c l ≤ val d l) (h₂ : val c u ≤ val d u) : val c r ≤ val d r := by
  unfold val at *
  by_cases h : (c.1 : ℝ) - c.2 ≤ (d.1 : ℝ) - d.2
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_not_ge h))]

/-- The positions of target entries in decreasing order throughout the window. -/
private def position (i : J) : ℕ := !![0, 1; 2, 4; 3, 5; 6, 7] i.1 i.2

/-- Select the first $k$ target positions. -/
private def initial (k : ℕ) : Finset J := univ.filter fun i ↦ position i < k

-- Evaluate all 256 subsets with kernel reduction; both comparisons use the same target subset.
set_option maxRecDepth 10000 in
private lemma inside_check : ∀ s : Finset J,
    let t := initial s.card
    t.card = s.card ∧ sample (coeff false s) 3 2 ≤ sample (coeff true t) 3 2 ∧
      sample (coeff false s) 5 3 ≤ sample (coeff true t) 5 3 := by decide

-- The order of the two largest target entries changes at 2/3. The largest four use the
-- same four positions on the full interval. Test each affine bound at its endpoints.
set_option maxRecDepth 10000 in
private lemma bound_check : ∀ t : Finset J,
    (t.card = 2 → sample (coeff true t) 1 1 ≤ sample (10, 10) 1 1 ∧
      sample (coeff true t) 2 1 ≤ sample (10, 10) 2 1 ∧
      sample (coeff true t) 2 1 ≤ sample (15, 0) 2 1 ∧
      sample (coeff true t) 1 0 ≤ sample (15, 0) 1 0) ∧
    (t.card = 4 → sample (coeff true t) 1 1 ≤ sample (20, 10) 1 1 ∧
      sample (coeff true t) 1 0 ≤ sample (20, 10) 1 0) := by decide

private lemma total (t : Bool) (r : ℝ) :
    ∑ i, withQubit (if t then target else source) r i = 1 := by
  cases t <;>
    norm_num [withQubit, source, target, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring

private lemma sufficient {r : ℝ} (hl : 3 / 5 ≤ r) (hu : r ≤ 5 / 8) :
    Below (withQubit source r) (withQubit target r) := by
  refine ⟨(total false r).trans (total true r).symm, ?_⟩
  intro s; obtain ⟨hc, hlo, hhi⟩ := inside_check s
  refine ⟨initial s.card, hc, ?_⟩
  have e₁ := endpoint hlo (by norm_num)
  have e₂ := endpoint hhi (by norm_num)
  norm_num at e₁ e₂
  have h := between hl hu e₁ e₂
  have hx := sum_eq false s r; have hy := sum_eq true (initial s.card) r
  simp only [Bool.false_eq_true, ite_false, ite_true] at hx hy; linarith

/-- Two entries, each of mass $2r/5$. -/
private def two : Finset J := {(0, 0), (1, 0)}

/-- Four entries of total mass $4/5$. -/
private def four : Finset J := {(0, 0), (0, 1), (1, 0), (1, 1)}

private lemma necessary {r : ℝ} (hl : 1 / 2 ≤ r) (hu : r ≤ 1)
    (h : Below (withQubit source r) (withQubit target r)) : 3 / 5 ≤ r ∧ r ≤ 5 / 8 := by
  obtain ⟨s, hs, h₂⟩ := h.2 two
  obtain ⟨t, ht, h₄⟩ := h.2 four
  have hs' : s.card = 2 := hs.trans (by decide)
  have ht' : t.card = 4 := ht.trans (by decide)
  obtain ⟨a, b, c, d⟩ := (bound_check s).1 hs'
  obtain ⟨e, f⟩ := (bound_check t).2 ht'
  have x₂ : val (16, 0) r ≤ val (coeff true s) r := by
    rw [← show coeff false two = (16, 0) from by decide, ← sum_eq, ← sum_eq]
    exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
  have x₄ : val (16, 16) r ≤ val (coeff true t) r := by
    rw [← show coeff false four = (16, 16) from by decide, ← sum_eq, ← sum_eq]
    exact mul_le_mul_of_nonneg_left h₄ (by norm_num)
  have epA := endpoint a (by norm_num); have epB := endpoint b (by norm_num)
  have epC := endpoint c (by norm_num); have epD := endpoint d (by norm_num)
  have epE := endpoint e (by norm_num); have epF := endpoint f (by norm_num)
  norm_num at epA epB epC epD epE epF
  have low := (x₄.trans (between hl hu epE epF)); norm_num [val] at low
  refine ⟨by linarith, ?_⟩
  by_cases hr : r ≤ 2 / 3
  · have up := x₂.trans (between hl hr epA epB); norm_num [val] at up; linarith
  · have up := x₂.trans (between (le_of_not_ge hr) hu epC epD); norm_num [val] at up; linarith

/-! ## The spectra without the catalyst -/

private lemma base_sum (t : Bool) (s : Finset (Fin 4)) :
    20 * ∑ i ∈ s, (if t then target else source) i = ((∑ i ∈ s, weights t i : ℤ) : ℝ) := by
  rw [Finset.mul_sum, Int.cast_sum]; apply sum_congr rfl; intro i _
  cases t <;> fin_cases i <;> norm_num [weights, target, source]

private lemma base_fail (flip : Bool) :
    ¬ Below (if flip then target else source) (if flip then source else target) := by
  let s : Finset (Fin 4) := if flip then {0} else {0, 1}
  intro h; obtain ⟨t, hc, hsum⟩ := h.2 s
  have hi : ∑ i ∈ t, weights (!flip) i < ∑ i ∈ s, weights flip i := by
    clear hsum; revert hc; dsimp [s]; revert t; cases flip <;> decide
  have ha := base_sum flip s; have hb := base_sum (!flip) t
  have hh : ((∑ i ∈ t, weights (!flip) i : ℤ) : ℝ) < ((∑ i ∈ s, weights flip i : ℤ) : ℝ) := by
    exact_mod_cast hi
  cases flip <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
    ite_true] at ha hb hh hsum <;> linarith

/-- **Incomparability without a catalyst.** The source $(2/5,2/5,1/10,1/10)$ and target
$(1/2,1/4,1/4,0)$ both have total mass one. Neither majorizes the other: the largest source entry is
$2/5<1/2$, but the two largest source entries sum to $4/5>3/4$. Here majorization compares
all subset sums of each cardinality.

Source: D. Jonathan and M. B. Plenio, *Entanglement-assisted local manipulation of pure quantum
states*, Phys. Rev. Lett. 83 (1999), 3566–3569,
[DOI](https://doi.org/10.1103/PhysRevLett.83.3566), read in
[arXiv:quant-ph/9905071v2, (1)–(2), p. 2](https://arxiv.org/pdf/quant-ph/9905071v2#page=2). -/
theorem incomparable :
    (∑ i, source i) = 1 ∧ (∑ i, target i) = 1 ∧
    ¬(∀ s : Finset (Fin 4), ∃ t : Finset (Fin 4), t.card = s.card ∧
      ∑ i ∈ s, source i ≤ ∑ i ∈ t, target i) ∧
    ¬(∀ s : Finset (Fin 4), ∃ t : Finset (Fin 4), t.card = s.card ∧
      ∑ i ∈ s, target i ≤ ∑ i ∈ t, source i) := by
  have x : ∑ i, source i = 1 := by norm_num [source, Fin.sum_univ_succ]
  have y : ∑ i, target i = 1 := by norm_num [target, Fin.sum_univ_succ]
  exact ⟨x, y, fun h ↦ base_fail false ⟨x.trans y.symm, h⟩,
    fun h ↦ base_fail true ⟨y.trans x.symm, h⟩⟩

/-! ## Binding prefix sums and the exact window -/

/-- The constants giving the maximum sums at sizes two and four, in units of $1/20$. -/
private def topCoeff (t twoTerms : Bool) : ℤ × ℤ :=
  if twoTerms then (if t then (10, 10) else (16, 0)) else (if t then (20, 10) else (16, 16))

/-- An attaining subset for each of the two binding comparisons. -/
private def topSet (t twoTerms : Bool) : Finset J :=
  if t then initial (if twoTerms then 2 else 4) else if twoTerms then two else four

-- The source and target have fixed decreasing orders between 1/2 and 2/3. Verify the
-- upper bounds at both ends on the integer weights, including tied entries.
set_option maxRecDepth 10000 in
private lemma topCheck : ∀ (t k : Bool) (s : Finset J), s.card = (if k then 2 else 4) →
    sample (coeff t s) 1 1 ≤ sample (topCoeff t k) 1 1 ∧
    sample (coeff t s) 2 1 ≤ sample (topCoeff t k) 2 1 := by decide

private lemma topHit : ∀ t k : Bool, (topSet t k).card = (if k then 2 else 4) ∧
    coeff t (topSet t k) = topCoeff t k := by decide

private lemma peak (t k : Bool) {r : ℝ} (hl : 1 / 2 ≤ r) (hu : r ≤ 2 / 3) :
    IsGreatest {z : ℝ | ∃ s : Finset J, s.card = (if k then 2 else 4) ∧
      ∑ i ∈ s, withQubit (if t then target else source) r i = z} (val (topCoeff t k) r / 20) := by
  obtain ⟨hc, he⟩ := topHit t k
  constructor
  · refine ⟨topSet t k, hc, ?_⟩; have h := sum_eq t (topSet t k) r; rw [he] at h; linarith
  · rintro _ ⟨s, hcard, rfl⟩; obtain ⟨h₁, h₂⟩ := topCheck t k s hcard
    have a := endpoint h₁ (by norm_num); have b := endpoint h₂ (by norm_num); norm_num at a b
    have h := between hl hu a b; have e := sum_eq t s r; linarith

/-- **The two binding prefix comparisons.** For $1/2\le r\le2/3$, tensor the source
$(2/5,2/5,1/10,1/10)$ and the target $(1/2,1/4,1/4,0)$ with $(r,1-r)$. The largest two
source and target entries sum to $4r/5$ and $1/2$, respectively. The largest four sum to
$4/5$ and $(1+r)/2$, respectively. Thus the size-two comparison is tight at $r=5/8$ and
the size-four comparison at $r=3/5$.

Source: D. Jonathan and M. B. Plenio, *Entanglement-assisted local manipulation of pure quantum
states*, Phys. Rev. Lett. 83 (1999), 3566–3569,
[DOI](https://doi.org/10.1103/PhysRevLett.83.3566), read in
[arXiv:quant-ph/9905071v2, (2), (4)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9905071v2#page=2).
These prefix formulas for variable $r$ are derived here. -/
lemma binding_prefixes {r : ℝ} (hl : 1 / 2 ≤ r) (hu : r ≤ 2 / 3) :
    let sums := fun (p : Fin 4 → ℝ) (k : ℕ) ↦ {z : ℝ | ∃ s : Finset (Fin 4 × Fin 2),
      s.card = k ∧ ∑ i ∈ s, withQubit p r i = z}
    IsGreatest (sums source 2) (4 * r / 5) ∧ IsGreatest (sums target 2) (1 / 2) ∧
      IsGreatest (sums source 4) (4 / 5) ∧ IsGreatest (sums target 4) ((1 + r) / 2) := by
  have eq (t k : Bool) : val (topCoeff t k) r / 20 =
      (if k then (if t then 1 / 2 else 4 * r / 5) else (if t then (1 + r) / 2 else 4 / 5)) := by
    cases t <;> cases k <;> norm_num [val, topCoeff] <;> ring
  have h (t k : Bool) := peak t k hl hu
  simp_rw [eq] at h
  exact ⟨h false true, h true true, h false false, h true false⟩

/-- **Sharp two-component catalyst window.** Tensor the source and the target Schmidt vectors
with the *same* ordered probability vector $(r,1-r)$, where $1/2\le r\le1$. The source product
is majorized by the target product exactly for $3/5\le r\le5/8$. Here the source is
$(2/5,2/5,1/10,1/10)$ and the target is $(1/2,1/4,1/4,0)$. The left side compares subset
sums at each cardinality and requires equal totals; the indices need not be sorted.

Source: D. Jonathan and M. B. Plenio, *Entanglement-assisted local manipulation of pure quantum
states*, Phys. Rev. Lett. 83 (1999), 3566–3569,
[DOI](https://doi.org/10.1103/PhysRevLett.83.3566), read in
[arXiv:quant-ph/9905071v2, (2), (4)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9905071v2#page=2).
The paper exhibits $r=3/5$; the entire closed interval for this pair is derived here. -/
theorem catalyst_window {r : ℝ} (hl : 1 / 2 ≤ r) (hu : r ≤ 1) :
    ((∑ i, withQubit source r i) = ∑ i, withQubit target r i) ∧
      (∀ s : Finset (Fin 4 × Fin 2), ∃ t : Finset (Fin 4 × Fin 2), t.card = s.card ∧
        ∑ i ∈ s, withQubit source r i ≤ ∑ i ∈ t, withQubit target r i) ↔
    3 / 5 ≤ r ∧ r ≤ 5 / 8 :=
  ⟨necessary hl hu, fun h ↦ sufficient h.1 h.2⟩

/-- **Convex mixtures of permutations in the catalyst window.** For the Schmidt vectors
$x=(2/5,2/5,1/10,1/10)$ and $y=(1/2,1/4,1/4,0)$, tensor each with $(r,1-r)$. The source
product spectrum is a convex mixture of permutations of the target product spectrum
if and only if $3/5\le r\le5/8$, where $r$ is the larger qubit catalyst probability. The weights
are nonnegative and sum to one. This is a statement about real probability vectors, not the
construction of a quantum protocol.

Source: D. Jonathan and M. B. Plenio, *Entanglement-assisted local manipulation of pure quantum
states*, Phys. Rev. Lett. 83 (1999), 3566–3569,
[DOI](https://doi.org/10.1103/PhysRevLett.83.3566), read in
[arXiv:quant-ph/9905071v2, (2), (4)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9905071v2#page=2).
This permutation form is derived here. -/
lemma permutation_window {r : ℝ} (hl : 1 / 2 ≤ r) (hu : r ≤ 1) :
    (∃ w : Equiv.Perm (Fin 4 × Fin 2) → ℝ, (∀ π, 0 ≤ w π) ∧ (∑ π, w π) = 1 ∧
      withQubit source r = ∑ π, w π • (π.permMatrix ℝ *ᵥ withQubit target r)) ↔
    3 / 5 ≤ r ∧ r ≤ 5 / 8 :=
  majorize_iff_exists_sum_perm.symm.trans (catalyst_window hl hu)

end SchmidtCatalysis

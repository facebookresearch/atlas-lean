/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Probability.Distributions.Uniform

/-!
# Self-correction of Reed–Muller codes by interpolation along lines

To read a codeword $p \in \mathrm{RM}_q(m, d)$ at a point $x$ from a received word $w$, the
interpolation decoder picks a direction $v$, queries $w$ at the points $x + \nu v$ for the nodes
$\nu$ of a set $S$ of $d + 1$ nonzero field elements, and returns $h(0)$ for the interpolant $h$ of
degree at most $d$ of these values. The restriction of $p$ to a line has degree at most $d$, so the
decoder is exact on uncorrupted lines; each query point is a bijective image of the direction,
which bounds the number of bad directions by $(d + 1)$ times the number of corrupted points.

## Main definitions

* `lineRestriction P x v`: the univariate polynomial $t \mapsto P(x + t v)$.
* `lineInterpolant S w x v`, `interpolationDecode S w x v`: the interpolant of
  $\nu \mapsto w(x + \nu v)$ on the nodes $S$, and its value at $0$.
* `lagrangeWeight S ν`: the Lagrange weight at $0$ of the node $\nu$.

## Main results

* `natDegree_lineRestriction_le`: a polynomial of total degree at most $d$ restricts to lines as
  a univariate polynomial of degree at most $d$.
* `interpolationDecode_eq_sum`, `eq_sum_lagrangeWeight_of_mem_code`: the decoder is
  $\sum_\nu \lambda_\nu w(x + \nu v)$, and every codeword satisfies
  $p(x) = \sum_\nu \lambda_\nu\, p(x + \nu v)$.
* `card_interpolationDecode_ne_le`: at most $|S| \cdot d_H(w, p)$ directions make the decoder err.
* `self_correction`: the decoder returns $p(x)$ with probability at least $1 - (d + 1)\delta$.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

open Polynomial Finset MeasureTheory

variable {F σ : Type*} [Field F]

/-! ### Restriction to a line -/

/-- **Restriction of a polynomial to a line.** For a polynomial $P$ in the variables $\sigma$ over a
field $F$ and points $x, v \in F^\sigma$, the univariate polynomial
$P(x + t v) = P\bigl((x_i + v_i t)_i\bigr) \in F[t]$.

Source: derived here. -/
noncomputable def lineRestriction (P : MvPolynomial σ F) (x v : σ → F) : F[X] :=
  MvPolynomial.aeval (fun i => C (x i) + C (v i) * X) P

/-- **Evaluating the restriction to a line.** For a polynomial $P$ in the variables $\sigma$ over a
field $F$, points $x, v \in F^\sigma$ and $t \in F$, the restriction of $P$ to the line through $x$
with direction $v$ takes the value $P(x + t v)$ at $t$; for $v = 0$ it is the constant $P(x)$.

Source: derived here. -/
theorem eval_lineRestriction (P : MvPolynomial σ F) (x v : σ → F) (t : F) :
    (lineRestriction P x v).eval t = MvPolynomial.eval (x + t • v) P := by
  have h := congrArg (fun φ => φ P) (MvPolynomial.comp_aeval (R := F)
    (f := fun i => C (x i) + C (v i) * X) (Polynomial.aeval t))
  simp only [AlgHom.comp_apply] at h
  have hfun : (fun i => Polynomial.aeval t (C (x i) + C (v i) * X)) = x + t • v := by
    funext i
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [lineRestriction, ← Polynomial.coe_aeval_eq_eval, h, hfun, MvPolynomial.aeval_def,
    Algebra.algebraMap_self]
  rfl

/-- **Restrictions to lines keep the degree bound.** For a polynomial $P$ in the variables $\sigma$
over a field $F$ and points $x, v \in F^\sigma$, the restriction $t \mapsto P(x + t v)$ is a
univariate polynomial of degree at most the total degree of $P$.

Source: derived here, from Mathlib's `MvPolynomial.aeval_natDegree_le`. -/
theorem natDegree_lineRestriction_le (P : MvPolynomial σ F) (x v : σ → F) :
    (lineRestriction P x v).natDegree ≤ P.totalDegree := by
  simpa [lineRestriction] using MvPolynomial.aeval_natDegree_le (n := 1) P le_rfl _ fun i =>
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

/-! ### The interpolation decoder -/

variable [DecidableEq F]

/-- **Line interpolant.** For a set $S$ of nodes in a field $F$ with decidable equality, a received
word
$w : F^\sigma \to F$, a point $x$ and a direction $v$, the Lagrange interpolant of degree less than
$|S|$ of the values $w(x + \nu v)$ at the nodes $\nu \in S$.

Source: derived here. -/
noncomputable def lineInterpolant (S : Finset F) (w : (σ → F) → F) (x v : σ → F) : F[X] :=
  Lagrange.interpolate S (fun t => t) (fun t => w (x + t • v))

/-- **Interpolation decoder.** For a set $S$ of nodes in a field $F$ with decidable equality, a
received word $w : F^\sigma \to F$, a point $x$ and a direction $v$, the value at $0$ of the
interpolant of the values $w(x + \nu v)$ at the nodes $\nu \in S$.

Source: the ATLAS roadmap page *Self-correction of Reed-Muller codes by interpolation along lines*,
which attributes the decoder to S. Yekhanin, *Locally Decodable Codes*, Foundations and Trends in
Theoretical Computer Science 6(3), 2012, §2.2.1, Proposition 2.4 and its proof
(not read; unverified). -/
noncomputable def interpolationDecode (S : Finset F) (w : (σ → F) → F) (x v : σ → F) : F :=
  (lineInterpolant S w x v).eval 0

/-- **Lagrange weight at zero.** For a set $S$ of nodes in a field $F$ with decidable equality and a
node $\nu$, the value
$\lambda_\nu = \prod_{\mu \in S \setminus \{\nu\}} (0 - \mu)/(\nu - \mu)$ at $0$ of the Lagrange
basis polynomial of $\nu$.

Source: derived here. -/
noncomputable def lagrangeWeight (S : Finset F) (ν : F) : F :=
  (Lagrange.basis S (fun t => t) ν).eval 0

/-- **The decoder is a weighted sum of the queries.** For a set $S$ of nodes in a field $F$ with
decidable equality, a
received word $w : F^\sigma \to F$, a point $x$ and a direction $v$, the interpolation decoder
returns $\sum_{\nu \in S} \lambda_\nu\, w(x + \nu v)$, where $\lambda_\nu$ is the Lagrange weight at
$0$ of the node $\nu$.

Source: derived here. -/
theorem interpolationDecode_eq_sum (S : Finset F) (w : (σ → F) → F) (x v : σ → F) :
    interpolationDecode S w x v = ∑ ν ∈ S, lagrangeWeight S ν * w (x + ν • v) := by
  simp only [interpolationDecode, lineInterpolant, lagrangeWeight, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun ν _ => mul_comm _ _

/-- **Characterization of the line interpolant.** For a set $S$ of $d + 1$ nodes in a field $F$ with
decidable equality, a received word
$w : F^\sigma \to F$, a point $x$ and a direction $v$, the line interpolant has degree at most $d$
and takes the value $w(x + \nu v)$ at every node $\nu \in S$; every polynomial $g$ of degree at most
$d$ with these values is the line interpolant.

Source: derived here. -/
theorem lineInterpolant_spec {S : Finset F} {d : ℕ} (hS : S.card = d + 1) (w : (σ → F) → F)
    (x v : σ → F) :
    (lineInterpolant S w x v).degree ≤ d ∧
      (∀ ν ∈ S, (lineInterpolant S w x v).eval ν = w (x + ν • v)) ∧
      ∀ g : F[X], g.degree ≤ d → (∀ ν ∈ S, g.eval ν = w (x + ν • v)) →
        g = lineInterpolant S w x v := by
  have hinj : Set.InjOn (fun t : F => t) S := fun _ _ _ _ h => h
  have hlt : ∀ g : F[X], g.degree ≤ d → g.degree < S.card := fun g hg => by
    rw [hS]
    exact lt_of_le_of_lt hg (by exact_mod_cast Nat.lt_succ_self d)
  refine ⟨?_, fun ν hν => Lagrange.eval_interpolate_at_node _ hinj hν, fun g hg hgS => ?_⟩
  · have := Lagrange.degree_interpolate_le (r := fun t => w (x + t • v)) hinj
    rwa [hS, Nat.add_sub_cancel] at this
  · exact Lagrange.eq_interpolate_of_eval_eq _ hinj (hlt g hg) hgS

/-- **Codewords satisfy the interpolation identity.** Let $S$ be a set of at least $d + 1$ nodes in
a field $F$ with decidable equality and $p$ a word of the Reed–Muller code of order $d$ in the
variables $\sigma$, that is, the evaluation table of a polynomial of total degree at most $d$. Then
for every point $x$ and direction $v$, $p(x) = \sum_{\nu \in S} \lambda_\nu\, p(x + \nu v)$ with the
Lagrange weights $\lambda_\nu$ at $0$; equivalently, the interpolation decoder returns $p(x)$ on
$p$.

Source: derived here. -/
theorem eq_sum_lagrangeWeight_of_mem_code {S : Finset F} {d : ℕ} (hS : d + 1 ≤ S.card)
    {p : (σ → F) → F} (hp : p ∈ code F σ d) (x v : σ → F) :
    interpolationDecode S p x v = p x ∧
      p x = ∑ ν ∈ S, lagrangeWeight S ν * p (x + ν • v) := by
  obtain ⟨P, hPdeg, hPp⟩ := mem_code_iff.mp hp
  have hinj : Set.InjOn (fun t : F => t) S := fun _ _ _ _ h => h
  -- the restriction of `p` to the line is the line interpolant
  have hdeg : (lineRestriction P x v).degree < S.card := by
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have h1 := (natDegree_lineRestriction_le P x v).trans hPdeg
    exact_mod_cast lt_of_le_of_lt h1 (Nat.lt_of_succ_le hS)
  have heq : lineRestriction P x v = lineInterpolant S p x v := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg fun ν _ => ?_
    rw [eval_lineRestriction, hPp]
  have h0 : interpolationDecode S p x v = p x := by
    rw [interpolationDecode, ← heq, eval_lineRestriction, zero_smul, add_zero, hPp]
  exact ⟨h0, h0.symm.trans (interpolationDecode_eq_sum S p x v)⟩

/-! ### Counting bad directions -/

/-- **Counting the directions that err.** Let $F$ be a finite field and $\sigma$ a finite set of
variables, both with decidable equality, $S$ a set of at least $d + 1$ nonzero nodes, $p$ a word of
the Reed–Muller code of order $d$ (the evaluation table on $F^\sigma$ of a polynomial of total
degree at most $d$) and $w : F^\sigma \to F$ any word. For every point $x$, at most
$|S| \cdot d_H(w, p)$ directions $v \in F^\sigma$ make the interpolation decoder return a value
other than $p(x)$, where $d_H(w, p)$ is the number of points where $w$ and $p$ differ.

Source: derived here. -/
theorem card_interpolationDecode_ne_le [Fintype F] [Fintype σ] [DecidableEq σ] {S : Finset F}
    {d : ℕ} (hS0 : 0 ∉ S) (hS : d + 1 ≤ S.card) {p : (σ → F) → F} (hp : p ∈ code F σ d)
    (w : (σ → F) → F) (x : σ → F) :
    (univ.filter fun v => interpolationDecode S w x v ≠ p x).card ≤ S.card * hammingDist w p := by
  -- an erring direction sends some query to a corrupted point
  have hsub : (univ.filter fun v => interpolationDecode S w x v ≠ p x) ⊆
      S.biUnion fun ν => univ.filter fun v => w (x + ν • v) ≠ p (x + ν • v) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    by_contra hall
    push Not at hall
    apply hv
    rw [interpolationDecode_eq_sum, (eq_sum_lagrangeWeight_of_mem_code hS hp x v).2]
    exact Finset.sum_congr rfl fun ν hν => by rw [hall ν hν]
  -- each node's query point is a bijective image of the direction
  have hcard : ∀ ν ∈ S, (univ.filter fun v => w (x + ν • v) ≠ p (x + ν • v)).card =
      hammingDist w p := by
    intro ν hν
    have hν0 : ν ≠ 0 := fun h => hS0 (h ▸ hν)
    rw [hammingDist]
    refine Finset.card_nbij' (fun v => x + ν • v) (fun y => ν⁻¹ • (y - x)) ?_ ?_ ?_ ?_
    · intro v hv
      simpa using hv
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      rwa [smul_smul, mul_inv_cancel₀ hν0, one_smul, add_sub_cancel]
    · intro v _
      simp [smul_smul, inv_mul_cancel₀ hν0]
    · intro y _
      simp [smul_smul, mul_inv_cancel₀ hν0]
  calc (univ.filter fun v => interpolationDecode S w x v ≠ p x).card
      ≤ (S.biUnion fun ν => univ.filter fun v => w (x + ν • v) ≠ p (x + ν • v)).card :=
        card_le_card hsub
    _ ≤ ∑ ν ∈ S, (univ.filter fun v => w (x + ν • v) ≠ p (x + ν • v)).card := card_biUnion_le
    _ = ∑ _ν ∈ S, hammingDist w p := Finset.sum_congr rfl hcard
    _ = S.card * hammingDist w p := by rw [sum_const, smul_eq_mul]

/-! ### Self-correction -/

/-- **Self-correction of Reed–Muller codes.** Let $F$ be a finite field with $q$ elements and
decidable equality, and $m, d$ natural numbers. If $d < q - 1$, there is a set of $d + 1$ nonzero
nodes. For a set $S$ of $d + 1$ nonzero nodes, the line interpolant of a received word $w$ at a
point $x$ and a direction $v$ is the unique polynomial $h$ of degree at most $d$ with
$h(\nu) = w(x + \nu v)$ for all $\nu \in S$, and the interpolation decoder returns $h(0)$. If $w$
differs from a word $p$ of the Reed–Muller code $\mathrm{RM}_q(m, d)$ (the evaluation tables on
$F^m$ of the polynomials of total degree at most $d$) on at most a fraction $\delta$ of the $q^m$
points, then for every $x$ the decoder returns $p(x)$ with probability at least $1 - (d + 1)\delta$,
for a direction $v$ drawn uniformly from all of $F^m$ (zero included), with every set of directions
measurable.

Source: the ATLAS roadmap page *Self-correction of Reed-Muller codes by interpolation along lines*,
for the statement and its argument, which the page attributes to S. Yekhanin, *Locally Decodable
Codes*, Foundations and Trends in Theoretical Computer Science 6(3), 2012, §2.2.1, Proposition 2.4
and its proof (not read; unverified). The Lean proof, the weighted-sum form
(`interpolationDecode_eq_sum`, `eq_sum_lagrangeWeight_of_mem_code`), the count of erring directions
(`card_interpolationDecode_ne_le`) and the existence of the nodes for $d < q - 1$ are derived
here. -/
theorem self_correction [Fintype F] (m d : ℕ) :
    letI : MeasurableSpace (Fin m → F) := ⊤
    let q := Fintype.card F
    (d < q - 1 → ∃ S : Finset F, 0 ∉ S ∧ S.card = d + 1) ∧
    ∀ S : Finset F, 0 ∉ S → S.card = d + 1 →
      (∀ (w : (Fin m → F) → F) (x v : Fin m → F),
        (lineInterpolant S w x v).degree ≤ d ∧
          (∀ ν ∈ S, (lineInterpolant S w x v).eval ν = w (x + ν • v)) ∧
          (∀ g : F[X], g.degree ≤ d → (∀ ν ∈ S, g.eval ν = w (x + ν • v)) →
            g = lineInterpolant S w x v) ∧
          interpolationDecode S w x v = (lineInterpolant S w x v).eval 0) ∧
      ∀ p ∈ code F (Fin m) d, ∀ (w : (Fin m → F) → F) (δ : ℝ),
        (hammingDist w p : ℝ) / (q : ℝ) ^ m ≤ δ → ∀ x : Fin m → F,
          1 - ((d : ℝ) + 1) * δ ≤
            (Measure.uniformOfFinset (univ : Finset (Fin m → F))).real
              {v | interpolationDecode S w x v = p x} := by
  let _ : MeasurableSpace (Fin m → F) := ⊤
  refine ⟨fun hd => ?_, fun S hS0 hS => ⟨fun w x v => ?_, fun p hp w δ hδ x => ?_⟩⟩
  · -- choose `d + 1` nonzero nodes
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (s := (univ : Finset F).erase 0)
      (n := d + 1) (by rw [card_erase_of_mem (mem_univ 0), card_univ]; omega)
    exact ⟨S, fun h => by simpa using hSsub h, hScard⟩
  · obtain ⟨h1, h2, h3⟩ := lineInterpolant_spec hS w x v
    exact ⟨h1, h2, h3, rfl⟩
  · have : MeasurableSingletonClass (Fin m → F) := ⟨fun _ => trivial⟩
    set q := Fintype.card F with hq
    have hqpos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (by exact_mod_cast Fintype.card_pos) m
    have hcardU : ((univ : Finset (Fin m → F)).card : ℝ) = (q : ℝ) ^ m := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rfl
    -- the probability is the fraction of good directions
    have hprob : (Measure.uniformOfFinset (univ : Finset (Fin m → F))).real
        {v | interpolationDecode S w x v = p x} =
        ((univ.filter fun v => interpolationDecode S w x v = p x).card : ℝ) / (q : ℝ) ^ m := by
      classical
      rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ← hcardU]
      simp
    have hbad := card_interpolationDecode_ne_le hS0 (le_of_eq hS.symm) hp w x
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
      (p := fun v => interpolationDecode S w x v = p x)
    rw [hprob]
    have hsplit' : ((univ.filter fun v => interpolationDecode S w x v = p x).card : ℝ) +
        ((univ.filter fun v => interpolationDecode S w x v ≠ p x).card : ℝ) = (q : ℝ) ^ m := by
      rw [← hcardU]
      exact_mod_cast hsplit
    have hbad' : ((univ.filter fun v => interpolationDecode S w x v ≠ p x).card : ℝ) ≤
        ((d : ℝ) + 1) * (hammingDist w p : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hbad
      rw [hS] at this
      push_cast at this
      linarith
    have hδ' : (hammingDist w p : ℝ) ≤ δ * (q : ℝ) ^ m := (div_le_iff₀ hqpos).1 hδ
    rw [le_div_iff₀ hqpos]
    nlinarith

end Cslib.CodingTheory.ReedMuller

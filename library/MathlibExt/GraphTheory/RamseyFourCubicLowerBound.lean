/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Coding.HermitianEvaluationPoints
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound

/-!
# A cubic lower bound for the Ramsey numbers `R(4, k)`

`ramseyFourCubicLowerBound_holds` proves that `R(4, k)` is at least a constant times
`k ^ 3 / (log k) ^ C`, for some constant `C` and all large `k`. The proof gives `C = 4`, as in the
theorem of Mattheus and Verstraëte.

Let `q` be a large prime, and let `σ x = x ^ q` on the field with `q ^ 2` elements. The vertices of
the graph are the `q ^ 4 - q ^ 3` lines `y = m * x + b` which are not tangent to the curve
`σ y + y = σ x * x`. The curve has `q ^ 3` points, at least `q + 1` of them on each of the lines.

* No four of the lines meet pairwise in six different points of the curve (`no_onan`).
* At every point of the curve, give each line through it one of two colors. Join two lines if they
  have different colors at a common point. This graph contains no `K₄` (`blockGraph_cliqueFree`).
* For a suitable choice of the colors, every set `X` of at least `9 * q ^ 2` lines contains a line
  which is joined to at least `|X| / (144 * q)` lines of `X` (`exists_coloring`,
  `exists_le_degree`).
* Deleting such lines one at a time bounds the number of independent sets (`indepSum_le_pow`).
* The lines can be split into about `q / (log q) ^ 2` classes so that no class contains an
  independent set of size `4000 * q * (log q) ^ 2`. A class of at least average size then gives the
  bound (`exists_large_avoiding`).

For given `k`, the prime `q` is taken of order `k / (log k) ^ 2`.

The graph and the plan to count its independent sets are those of S. Mattheus and J. Verstraëte,
*The asymptotics of r(4, t)*, Ann. of Math. (2024), arXiv:2306.04007 (not read; unverified). The
arguments below are worked out here.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.RamseyFourCubicErdosProblem166Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #166, https://www.erdosproblems.com/166 (status
PROVED). UnsolvedMath record UM-30006747 (`EP-166`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`R(4, k)` is MathlibExt's `SimpleGraph.graphRamsey 4 k`, the least `N` such that every graph on `N`
vertices contains `K_4` or its complement contains `K_k` (the set is nonempty by Ramsey's theorem);
the bound is stated for all large `k` with constants `c, C > 0`. Compared with the
formal-conjectures statement `ErdosProblems/166.lean` (equivalent to `erdos_166`; no code imported).
-/

open Filter Finset

/-- Erdős Problem 166: `R(4, k) ≫ k³ / (log k)^{O(1)}`: there are `c, C > 0` such that
`R(4, k) ≥ c k³ / (log k)^C` for all large `k`, where `R(4, k) = SimpleGraph.graphRamsey 4 k`. -/
def ramseyFourCubicLowerBound : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    c * k ^ 3 / Real.log k ^ C ≤ (SimpleGraph.graphRamsey 4 k : ℝ)

/-! ### Lines and the Hermitian curve -/

section Curve

variable {F : Type*} [Field F] (σ : F →+* F) {a b c d e g l₁ l₂ l₃ l₄ : F × F}

/-- The point `p` lies on the curve `σ y + y = σ x * x`. -/
private def OnCurve (p : F × F) : Prop := σ p.2 + p.2 = σ p.1 * p.1

/-- The equation of the line `y = l.1 * x + l.2` at the point `p`: the line contains `p` if and
only if this value is zero. -/
private def lineEq (l p : F × F) : F := p.2 - (l.1 * p.1 + l.2)

/-- The sesquilinear form which defines the curve, at two points `p` and `p'` of the curve. -/
private def form (p p' : F × F) : F := p'.2 - p.2 - σ p.1 * (p'.1 - p.1)

/-- The determinant of `b - a` and `c - a`. -/
private def det (a b c : F × F) : F := (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

variable {σ}

/-- The Gram determinant of three points of the curve. -/
private lemma form_mul_form (ha : OnCurve σ a) (hb : OnCurve σ b) (hc : OnCurve σ c) :
    form σ a b * form σ b c * form σ c a + form σ a c * form σ c b * form σ b a =
      σ (det a b c) * det a b c := by
  have ha' : σ a.2 = σ a.1 * a.1 - a.2 := eq_sub_of_add_eq ha
  have hb' : σ b.2 = σ b.1 * b.1 - b.2 := eq_sub_of_add_eq hb
  have hc' : σ c.2 = σ c.1 * c.1 - c.2 := eq_sub_of_add_eq hc
  simp only [form, det, map_sub, map_mul, ha', hb', hc']
  ring

/-- Let `b`, `c` and `d` be points of the curve on a line `l₁`, let `l₄` be a line through `d`, and
write `L` for its equation. Then `σ (L c) * L b * form σ b c` changes its sign when `b` and `c` are
exchanged. -/
private lemma lineEq_mul_form (hb : OnCurve σ b) (hc : OnCurve σ c) (hd : OnCurve σ d)
    (b₁ : lineEq l₁ b = 0) (c₁ : lineEq l₁ c = 0) (d₁ : lineEq l₁ d = 0) (d₄ : lineEq l₄ d = 0) :
    σ (lineEq l₄ c) * lineEq l₄ b * form σ b c =
      -(σ (lineEq l₄ b) * lineEq l₄ c * form σ c b) := by
  obtain ⟨m, k⟩ := l₁
  obtain ⟨x, y⟩ := b
  obtain ⟨x', y'⟩ := c
  obtain ⟨z, w⟩ := d
  simp only [lineEq] at b₁ c₁ d₁ d₄
  obtain rfl : y = m * x + k := sub_eq_zero.1 b₁
  obtain rfl : y' = m * x' + k := sub_eq_zero.1 c₁
  obtain rfl : w = m * z + k := sub_eq_zero.1 d₁
  have h (u : F) : lineEq l₄ (u, m * u + k) = (m - l₄.1) * (u - z) := by
    simp only [lineEq]
    linear_combination d₄
  simp only [OnCurve, map_add, map_mul] at hb hc hd
  rw [h, h]
  simp only [form, map_mul, map_sub]
  linear_combination (σ m - σ l₄.1) * (m - l₄.1) * (x' - x) *
    ((σ x' - σ z) * (hb - hd) - (σ x - σ z) * (hc - hd))

/-- **There is no O'Nan configuration.** Let `a`, `b`, `c` be points of the curve with `b, c ∈ l₁`,
`a, c ∈ l₂` and `a, b ∈ l₃`. If a line `l₄` through none of them meets `l₁`, `l₂` and `l₃` in points
of the curve, then `a ∈ l₁` or `b ∈ l₂`. -/
private lemma no_onan (ha : OnCurve σ a) (hb : OnCurve σ b) (hc : OnCurve σ c)
    (hd : OnCurve σ d) (he : OnCurve σ e) (hg : OnCurve σ g)
    (b₁ : lineEq l₁ b = 0) (c₁ : lineEq l₁ c = 0) (d₁ : lineEq l₁ d = 0)
    (a₂ : lineEq l₂ a = 0) (c₂ : lineEq l₂ c = 0) (e₂ : lineEq l₂ e = 0)
    (a₃ : lineEq l₃ a = 0) (b₃ : lineEq l₃ b = 0) (g₃ : lineEq l₃ g = 0)
    (d₄ : lineEq l₄ d = 0) (e₄ : lineEq l₄ e = 0) (g₄ : lineEq l₄ g = 0)
    (a₄ : lineEq l₄ a ≠ 0) (b₄ : lineEq l₄ b ≠ 0) (c₄ : lineEq l₄ c ≠ 0) :
    lineEq l₁ a = 0 ∨ lineEq l₂ b = 0 := by
  have h₁ := lineEq_mul_form hb hc hd b₁ c₁ d₁ d₄
  have h₂ := lineEq_mul_form hc ha he c₂ a₂ e₂ e₄
  have h₃ := lineEq_mul_form ha hb hg a₃ b₃ g₃ g₄
  have hN : σ (lineEq l₄ a * lineEq l₄ b * lineEq l₄ c) *
      (lineEq l₄ a * lineEq l₄ b * lineEq l₄ c) ≠ 0 := by
    simp [a₄, b₄, c₄]
  have h₄ : form σ a b * form σ b c * form σ c a + form σ a c * form σ c b * form σ b a = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hN
    simp only [map_mul]
    linear_combination congr($h₁ * $h₂ * $h₃)
  have h₅ : det a b c = 0 := by
    rw [form_mul_form ha hb hc, mul_eq_zero, map_eq_zero, or_self] at h₄
    exact h₄
  have h₆ : det a b c = (c.1 - b.1) * lineEq l₁ a := by
    simp only [det, lineEq] at *
    linear_combination (a.1 - c.1) * b₁ + (b.1 - a.1) * c₁
  rw [h₅] at h₆
  refine (mul_eq_zero.1 h₆.symm).symm.imp_right fun h => ?_
  simp only [lineEq] at *
  linear_combination c₂ - (l₁.1 - l₂.1) * h - c₁ + b₁

end Curve

/-! ### Coloring the blocks through each point -/

section Coloring

variable {V P : Type*}

/-- Any two blocks `I v` and `I w` have at most one common point. -/
private def IsLinear (I : V → Finset P) : Prop :=
  ∀ v w, v ≠ w → ∀ p ∈ I v, p ∈ I w → ∀ p' ∈ I v, p' ∈ I w → p = p'

/-- Among four blocks that meet pairwise, some three have a common point. -/
private def IsONanFree (I : V → Finset P) : Prop :=
  ∀ a b c d, (∃ p ∈ I a, p ∈ I b) → (∃ p ∈ I a, p ∈ I c) → (∃ p ∈ I a, p ∈ I d) →
    (∃ p ∈ I b, p ∈ I c) → (∃ p ∈ I b, p ∈ I d) → (∃ p ∈ I c, p ∈ I d) →
    (∃ p ∈ I a, p ∈ I b ∧ p ∈ I c) ∨ (∃ p ∈ I a, p ∈ I b ∧ p ∈ I d) ∨
      (∃ p ∈ I a, p ∈ I c ∧ p ∈ I d) ∨ ∃ p ∈ I b, p ∈ I c ∧ p ∈ I d

/-- The graph on the blocks for a coloring `χ` of the blocks through each point: two blocks are
adjacent when they have a common point at which their colors differ. -/
private def blockGraph (I : V → Finset P) (χ : (_ : V) × P → Bool) : SimpleGraph V where
  Adj v w := ∃ p ∈ I v, p ∈ I w ∧ χ ⟨v, p⟩ ≠ χ ⟨w, p⟩
  symm := ⟨fun _ _ ⟨p, hv, hw, h⟩ => ⟨p, hw, hv, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, h⟩ => h rfl⟩

variable {I : V → Finset P}

/-- With only two colors at each point, the graph on the blocks contains no `K₄`. -/
private lemma blockGraph_cliqueFree (hI : IsLinear I) (hI' : IsONanFree I)
    (χ : (_ : V) × P → Bool) : (blockGraph I χ).CliqueFree 4 := by
  classical
  -- three pairwise adjacent blocks have no common point, as there are only two colors
  have key {a b c : V} (hab : (blockGraph I χ).Adj a b) (hac : (blockGraph I χ).Adj a c)
      (hbc : (blockGraph I χ).Adj b c) : ¬ ∃ p ∈ I a, p ∈ I b ∧ p ∈ I c := by
    rintro ⟨p, ha, hb, hc⟩
    have h {v w : V} (hvw : (blockGraph I χ).Adj v w) (hv : p ∈ I v) (hw : p ∈ I w) :
        χ ⟨v, p⟩ ≠ χ ⟨w, p⟩ := by
      obtain ⟨p', hv', hw', hne⟩ := id hvw
      rwa [hI v w hvw.ne p hv hw p' hv' hw']
    exact h hbc hb hc ((Bool.eq_not_of_ne (h hab ha hb).symm).trans
      (Bool.eq_not_of_ne (h hac ha hc).symm).symm)
  have meet {v w : V} (h : (blockGraph I χ).Adj v w) : ∃ p ∈ I v, p ∈ I w :=
    h.imp fun _ hp => ⟨hp.1, hp.2.1⟩
  intro s hs
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.1 hs.card_eq
  have h₁ := hs.isClique (by simp) (by simp) hab
  have h₂ := hs.isClique (by simp) (by simp) hac
  have h₃ := hs.isClique (by simp) (by simp) had
  have h₄ := hs.isClique (by simp) (by simp) hbc
  have h₅ := hs.isClique (by simp) (by simp) hbd
  have h₆ := hs.isClique (by simp) (by simp) hcd
  rcases hI' a b c d (meet h₁) (meet h₂) (meet h₃) (meet h₄) (meet h₅) (meet h₆) with
    h | h | h | h
  exacts [key h₁ h₂ h₄ h, key h₁ h₃ h₅ h, key h₂ h₃ h₆ h, key h₄ h₅ h₆ h]

/-- The first moment method: if the sum of all weights is less than the number of elements of `Ω`,
then all the weights at some `ω` are less than one. -/
private lemma exists_forall_lt_one {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (w : Ω → ι → ℝ)
    (hw : ∀ ω i, 0 ≤ w ω i) (h : ∑ i ∈ s, ∑ ω, w ω i < Fintype.card Ω) :
    ∃ ω, ∀ i ∈ s, w ω i < 1 := by
  obtain ⟨ω, -, hω⟩ := exists_lt_of_sum_lt (s := univ) (f := fun ω => ∑ i ∈ s, w ω i)
    (g := fun _ => 1) (by simpa [sum_comm (s := univ)] using h)
  exact ⟨ω, fun i hi => (single_le_sum (fun j _ => hw ω j) hi).trans_lt hω⟩

/-- The exponential moment, over all colorings `χ`, of the number of elements of `S` with the
color prescribed by `f`. -/
private lemma sum_pow_card_eq {E : Type*} [Fintype E] [DecidableEq E] (S : Finset E) (f : E → Bool)
    (t : ℝ) : ∑ χ : E → Bool, t ^ #{e ∈ S | χ e = f e} =
      2 ^ Fintype.card E * ((1 + t) / 2) ^ #S := by
  have h₁ (χ : E → Bool) : t ^ #{e ∈ S | χ e = f e} =
      ∏ e, if e ∈ S ∧ χ e = f e then t else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one, ← filter_filter, filter_univ_mem]
  have h₂ (e : E) : (∑ b : Bool, if e ∈ S ∧ b = f e then t else 1) =
      2 * if e ∈ S then (1 + t) / 2 else 1 := by
    by_cases he : e ∈ S <;> cases f e <;> simp [he] <;> ring
  simp_rw [h₁]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    (fun e b => if e ∈ S ∧ b = f e then t else 1)]
  simp_rw [h₂]
  rw [prod_mul_distrib, prod_const, card_univ, prod_ite, prod_const, prod_const_one, mul_one,
    filter_univ_mem]

/-- The sum of `z ^ |X|` over all sets `X` of at least `R ≥ 1` elements is less than one if `z` is
small. -/
private lemma sum_pow_card_lt_one {V : Type*} [Fintype V] {z : ℝ} {R : ℕ} (hz : 0 ≤ z)
    (hR : 0 < R) (hV : Fintype.card V * z ≤ 1 / 2) : ∑ X : Finset V with R ≤ #X, z ^ #X < 1 := by
  classical
  have h₁ : ∑ X : Finset V, z ^ #X < 2 := by
    have h₂ : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    calc ∑ X : Finset V, z ^ #X = (z + 1) ^ Fintype.card V := by
          simpa using sum_pow_mul_eq_add_pow z 1 (univ : Finset V)
      _ ≤ Real.exp z ^ Fintype.card V := by gcongr; exact Real.add_one_le_exp z
      _ = Real.exp (Fintype.card V * z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hV
      _ < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two h₂
  have h₃ : (∅ : Finset V) ∉ ({X | R ≤ #X} : Finset (Finset V)) := by simp [hR.ne']
  have h₄ := sum_le_sum_of_subset_of_nonneg (f := fun X : Finset V => z ^ #X)
    (subset_univ (insert ∅ ({X | R ≤ #X} : Finset (Finset V)))) fun X _ _ => pow_nonneg hz #X
  rw [sum_insert h₃, card_empty, pow_zero] at h₄
  linarith

/-- Let every block have at least `2 * r` points, and let `r` and `R ≥ 1` be so large that
`|V| * (3 / 4) ^ r ≤ 1 / 2` and `3 * |P| ≤ r * R`. Then for a suitable coloring `χ` every set `X`
of at least `R` blocks has the following property. For every choice `f` of a color at each point,
at least one in eight of the incidences of `X` has the chosen color. -/
private lemma exists_coloring [Fintype V] [Fintype P] {r R : ℕ}
    (hr : ∀ v, 2 * r ≤ #(I v)) (hR : 0 < R) (hP : 3 * Fintype.card P ≤ r * R)
    (hV : Fintype.card V * (3 / 4 : ℝ) ^ r ≤ 1 / 2) :
    ∃ χ : (_ : V) × P → Bool, ∀ X : Finset V, R ≤ #X → ∀ f : P → Bool,
      #(X.sigma I) ≤ 8 * #{e ∈ X.sigma I | χ e = f e.2} := by
  classical
  let 𝒳 : Finset (Finset V) := {X | R ≤ #X}
  let w (χ : (_ : V) × P → Bool) (i : Finset V × (P → Bool)) : ℝ :=
    (4 / 3) ^ #(i.1.sigma I) * ((3 / 4) ^ 8) ^ #{e ∈ i.1.sigma I | χ e = i.2 e.2}
  have h₁ (i : Finset V × (P → Bool)) :
      ∑ χ, w χ i ≤ 2 ^ Fintype.card ((_ : V) × P) * (3 / 4) ^ #(i.1.sigma I) := by
    rw [← mul_sum, sum_pow_card_eq (i.1.sigma I) fun e => i.2 e.2, mul_left_comm, ← mul_pow]
    gcongr
    norm_num
  have h₂ (X : Finset V) (hX : R ≤ #X) :
      2 ^ Fintype.card P * (3 / 4 : ℝ) ^ #(X.sigma I) ≤ ((3 / 4) ^ r) ^ #X := by
    have h₃ : 3 * Fintype.card P + r * #X ≤ #(X.sigma I) := by
      have h₄ : #X * (2 * r) ≤ #(X.sigma I) := by
        rw [card_sigma, ← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun v _ => hr v
      linarith [Nat.mul_le_mul_left r hX]
    calc 2 ^ Fintype.card P * (3 / 4 : ℝ) ^ #(X.sigma I)
        ≤ 2 ^ Fintype.card P * (3 / 4 : ℝ) ^ (3 * Fintype.card P + r * #X) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h₃)
            (by positivity)
      _ = (2 * (3 / 4) ^ 3) ^ Fintype.card P * ((3 / 4) ^ r) ^ #X := by
          rw [pow_add, mul_pow, pow_mul, pow_mul, mul_assoc]
      _ ≤ ((3 / 4) ^ r) ^ #X :=
          mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have h₃ : ∑ i ∈ 𝒳 ×ˢ univ, ∑ χ, w χ i < Fintype.card ((_ : V) × P → Bool) := by
    calc ∑ i ∈ 𝒳 ×ˢ univ, ∑ χ, w χ i
        ≤ ∑ i ∈ 𝒳 ×ˢ (univ : Finset (P → Bool)),
            2 ^ Fintype.card ((_ : V) × P) * (3 / 4) ^ #(i.1.sigma I) := sum_le_sum fun i _ => h₁ i
      _ = 2 ^ Fintype.card ((_ : V) × P) *
            ∑ X ∈ 𝒳, 2 ^ Fintype.card P * (3 / 4) ^ #(X.sigma I) := by
          simp [sum_product, mul_sum, mul_left_comm]
      _ ≤ 2 ^ Fintype.card ((_ : V) × P) * ∑ X ∈ 𝒳, ((3 / 4) ^ r) ^ #X := by
          gcongr with X hX
          exact h₂ X (mem_filter.1 hX).2
      _ < 2 ^ Fintype.card ((_ : V) × P) * 1 := by
          gcongr
          exact sum_pow_card_lt_one (by positivity) hR hV
      _ = Fintype.card ((_ : V) × P → Bool) := by simp
  obtain ⟨χ, hχ⟩ := exists_forall_lt_one _ w (fun _ _ => by positivity) h₃
  refine ⟨χ, fun X hX f => ?_⟩
  by_contra! h
  refine (hχ (X, f) (by simp [𝒳, hX])).not_ge ?_
  calc (1 : ℝ) = (4 / 3) ^ #(X.sigma I) * (3 / 4) ^ #(X.sigma I) := by rw [← mul_pow]; norm_num
    _ ≤ w χ (X, f) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le

/-- Let any two blocks have at most one common point, and let every block have at least `2 * r`
points. If a nonempty set `X` of blocks has the property in `exists_coloring`, then some block of
`X` is adjacent to at least `r ^ 2 * |X| / (16 * |P|)` blocks of `X`. -/
private lemma exists_le_degree [Fintype P] (hI : IsLinear I)
    {χ : (_ : V) × P → Bool} [DecidableRel (blockGraph I χ).Adj] {X : Finset V} {r : ℕ}
    (hr : ∀ v, 2 * r ≤ #(I v)) (hX : X.Nonempty)
    (hχ : ∀ f : P → Bool, #(X.sigma I) ≤ 8 * #{e ∈ X.sigma I | χ e = f e.2}) :
    ∃ v ∈ X, r ^ 2 * #X ≤ 16 * Fintype.card P * #{w ∈ X | (blockGraph I χ).Adj v w} := by
  classical
  -- the blocks of `X` with color `b` at the point `p`, and a color `f p` in the minority there
  let A (p : P) (b : Bool) : Finset V := {v ∈ X | p ∈ I v ∧ χ ⟨v, p⟩ = b}
  have hA (p : P) : ∃ b, #(A p b) ≤ #(A p !b) := by
    rcases le_total #(A p true) #(A p false) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  choose f hf using hA
  have h₁ : #{e ∈ X.sigma I | χ e = f e.2} = ∑ p, #(A p (f p)) := by
    simp only [A, card_filter, sum_sigma, ite_and]
    rw [sum_comm]
    simp
  -- two blocks with different colors at a point are adjacent, and they determine the point
  have h₂ : ∑ p, #(A p (f p)) ^ 2 ≤ ∑ v ∈ X, #{w ∈ X | (blockGraph I χ).Adj v w} := by
    calc ∑ p, #(A p (f p)) ^ 2 ≤ ∑ p, #(A p (f p) ×ˢ A p !(f p)) := by
          gcongr with p
          rw [card_product, sq]
          exact Nat.mul_le_mul_left _ (hf p)
      _ = #(univ.sigma fun p => A p (f p) ×ˢ A p !(f p)) := (card_sigma _ _).symm
      _ ≤ #(X.sigma fun v => {w ∈ X | (blockGraph I χ).Adj v w}) := by
          refine card_le_card_of_injOn (fun e => ⟨e.2.1, e.2.2⟩) ?_ ?_
          · rintro ⟨p, v, w⟩ h
            simp only [A, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter] at h ⊢
            obtain ⟨-, ⟨hv, hpv, hv'⟩, hw, hpw, hw'⟩ := h
            exact ⟨hv, hw, p, hpv, hpw, by simp [hv', hw']⟩
          · rintro ⟨p, v, w⟩ h ⟨p', v', w'⟩ h' heq
            simp only [Sigma.mk.injEq, heq_eq_eq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            simp only [A, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter] at h h'
            obtain ⟨-, ⟨-, hpv, hv⟩, -, hpw, hw⟩ := h
            obtain ⟨-, ⟨-, hpv', -⟩, -, hpw', -⟩ := h'
            have hvw : v ≠ w := by
              rintro rfl
              simp [hv] at hw
            rw [hI v w hvw p hpv hpw p' hpv' hpw']
      _ = _ := card_sigma _ _
  have h₃ : (∑ p, #(A p (f p))) ^ 2 ≤ Fintype.card P * ∑ p, #(A p (f p)) ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p => (#(A p (f p)) : ℝ))
  have h₄ : #X * (2 * r) ≤ 8 * ∑ p, #(A p (f p)) := by
    refine le_trans ?_ (h₁ ▸ hχ f)
    rw [card_sigma, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v _ => hr v
  by_contra! h
  have h₅ := sum_lt_sum_of_nonempty hX h
  rw [← mul_sum, sum_const, smul_eq_mul] at h₅
  nlinarith [Nat.pow_le_pow_left (by linarith : r * #X ≤ 4 * ∑ p, #(A p (f p))) 2,
    Nat.mul_le_mul_left (16 * Fintype.card P) h₂]

end Coloring

/-! ### Counting independent sets -/

section IndepSum

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The independence polynomial at `l` of the subgraph of `G` induced on `X`. -/
private noncomputable def indepSum (l : ℝ) (X : Finset V) : ℝ :=
  ∑ S ∈ X.powerset, if G.IsIndepSet (S : Set V) then l ^ #S else 0

variable {G} {l : ℝ} {X : Finset V}

/-- The independent subsets of `X` are those without `v`, and those which contain `v` and otherwise
only vertices not adjacent to `v`. -/
private lemma indepSum_eq {v : V} (hv : v ∈ X) : indepSum G l X =
    indepSum G l (X.erase v) + l * indepSum G l {w ∈ X.erase v | ¬ G.Adj v w} := by
  have h (S : Finset V) (hS : S ⊆ X.erase v) : G.IsIndepSet ((insert v S : Finset V) : Set V) ↔
      S ⊆ ({w ∈ X.erase v | ¬ G.Adj v w} : Finset V) ∧ G.IsIndepSet (S : Set V) := by
    rw [coe_insert, ← SimpleGraph.isClique_compl, SimpleGraph.isClique_insert,
      SimpleGraph.isClique_compl, and_comm, subset_iff]
    refine and_congr_left' (forall₂_congr fun w hw => ?_)
    have hvw : v ≠ w := fun h => notMem_erase v X (h ▸ hS hw)
    simp only [ne_eq, hvw, not_false_eq_true, forall_const, SimpleGraph.compl_adj, true_and,
      mem_filter, hS hw]
  unfold indepSum
  conv_lhs => rw [← insert_erase hv]
  rw [sum_powerset_insert (notMem_erase v X), mul_sum]
  congr 1
  rw [← sum_subset (powerset_mono.2 (filter_subset (fun w => ¬ G.Adj v w) (X.erase v)))]
  · refine sum_congr rfl fun S hS => ?_
    have hS := mem_powerset.1 hS
    have hS' := hS.trans (filter_subset _ _)
    rw [card_insert_of_notMem fun hvS => notMem_erase v X (hS' hvS), mul_ite, mul_zero, pow_succ']
    exact if_congr ((h S hS').trans (and_iff_right hS)) rfl rfl
  · intro S hS hS'
    exact ite_eq_right fun h' => hS' (mem_powerset.2 ((h S (mem_powerset.1 hS)).1 h').1)

private lemma indepSum_le (hl : 0 ≤ l) : indepSum G l X ≤ Real.exp (l * #X) := by
  calc indepSum G l X ≤ ∑ S ∈ X.powerset, l ^ #S := by
        refine sum_le_sum fun S _ => ?_
        split_ifs
        exacts [le_rfl, by positivity]
    _ = (l + 1) ^ #X := by simpa using sum_pow_mul_eq_add_pow l 1 X
    _ ≤ Real.exp l ^ #X := by gcongr; exact Real.add_one_le_exp l
    _ = Real.exp (l * #X) := by rw [← Real.exp_nat_mul, mul_comm]

/-- Suppose that every nonempty set `X` of at least `R` vertices contains a vertex which is adjacent
to at least `β * |X|` vertices of `X`. Deleting such vertices one at a time bounds the independence
polynomial at `l ≥ 0`, if `k` is so large that `l * |V| ≤ exp (β * (k + 1))`. -/
private lemma indepSum_le_pow [Fintype V] {β : ℝ} {R k : ℕ} (hl : 0 ≤ l)
    (hβ : ∀ X : Finset V, R ≤ #X → X.Nonempty → ∃ v ∈ X, β * #X ≤ #{w ∈ X | G.Adj v w})
    (hk : l * Fintype.card V ≤ Real.exp (β * (k + 1))) (X : Finset V) :
    indepSum G l X ≤ Real.exp (l * R) * (1 + #X) ^ (k + 1) := by
  induction hn : #X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  by_cases hX : R ≤ #X ∧ X.Nonempty
  · obtain ⟨v, hv, hd⟩ := hβ X hX.1 hX.2
    have hn₀ : 0 < n := hn ▸ hX.2.card_pos
    set Y : Finset V := {w ∈ X.erase v | ¬ G.Adj v w} with hY
    have hcard : #(X.erase v) + 1 = n := by rw [card_erase_add_one hv, hn]
    have hYn : #Y + 1 + #{w ∈ X | G.Adj v w} = n := by
      rw [← hcard, ← card_filter_add_card_filter_not (s := X.erase v) (G.Adj v), ← hY,
        filter_erase, erase_eq_of_notMem (by simp)]
      ring
    have h₁ := ih _ (by omega) (X.erase v) rfl
    have h₂ := ih _ (by omega) Y rfl
    have hcard' : (1 + #(X.erase v) : ℝ) = n := by exact_mod_cast add_comm 1 _ ▸ hcard
    have hY' : (1 + #Y : ℝ) ≤ Real.exp (-β) * n := by
      have h₃ : (#Y + 1 + #{w ∈ X | G.Adj v w} : ℝ) = n := by exact_mod_cast hYn
      rw [hn] at hd
      nlinarith [Real.add_one_le_exp (-β)]
    have h₃ : l * (1 + #Y : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ k := by
      have h₄ : l * n ≤ Real.exp (β * (k + 1)) := by
        refine le_trans ?_ hk
        gcongr
        exact hn ▸ card_le_univ X
      calc l * (1 + #Y : ℝ) ^ (k + 1) ≤ l * (Real.exp (-β) * n) ^ (k + 1) := by gcongr
        _ = l * n * Real.exp (-(β * (k + 1))) * n ^ k := by
            rw [mul_pow, ← Real.exp_nat_mul]
            push_cast
            ring_nf
        _ ≤ Real.exp (β * (k + 1)) * Real.exp (-(β * (k + 1))) * n ^ k := by gcongr
        _ = (n : ℝ) ^ k := by simp [← Real.exp_add]
    have h₅ : (n : ℝ) ^ (k + 1) + n ^ k ≤ (1 + n) ^ (k + 1) := by
      have : (n : ℝ) ^ k ≤ (1 + n) ^ k := by gcongr; linarith
      rw [pow_succ, pow_succ]
      nlinarith
    calc indepSum G l X = indepSum G l (X.erase v) + l * indepSum G l Y := indepSum_eq hv
      _ ≤ Real.exp (l * R) * n ^ (k + 1) + l * (Real.exp (l * R) * (1 + #Y) ^ (k + 1)) := by
          rw [← hcard']
          gcongr
      _ = Real.exp (l * R) * (n ^ (k + 1) + l * (1 + #Y) ^ (k + 1)) := by ring
      _ ≤ Real.exp (l * R) * (1 + n) ^ (k + 1) := by
          gcongr
          linarith
  · have hXR : #X ≤ R := by
      rw [not_and, not_nonempty_iff_eq_empty] at hX
      by_contra h
      simp [hX (by omega)] at h
    calc indepSum G l X ≤ Real.exp (l * #X) := indepSum_le hl
      _ ≤ Real.exp (l * R) := by gcongr
      _ ≤ Real.exp (l * R) * (1 + n) ^ (k + 1) :=
          le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by simp))

end IndepSum

/-! ### Large sets of vertices with no large independent set -/

/-- If `B` contains fewer than `M ^ (t - 1)` sets, all of size `t`, then some set of at least the
average size `|V| / M` contains none of them. -/
private lemma exists_large_avoiding {V : Type*} [Fintype V] {B : Finset (Finset V)} {t M : ℕ}
    (hM : 0 < M) (hB : ∀ S ∈ B, #S = t) (h : #B * M < M ^ t) :
    ∃ W : Finset V, Fintype.card V ≤ M * #W ∧ ∀ S ∈ B, ¬ S ⊆ W := by
  classical
  -- split `V` into `M` classes at random; the class `i.2` contains the set `i.1` of size `t` for
  -- one in `M ^ t` of the splittings `c`
  let w (c : V → Fin M) (i : Finset V × Fin M) : ℝ := if ∀ v ∈ i.1, c v = i.2 then 1 else 0
  have h₁ (i : Finset V × Fin M) (hi : i ∈ B ×ˢ univ) :
      (∑ c, w c i) * M ^ t = M ^ Fintype.card V := by
    have h₂ : ({c | ∀ v ∈ i.1, c v = i.2} : Finset (V → Fin M)) =
        Fintype.piFinset fun v => if v ∈ i.1 then {i.2} else univ := by
      ext c
      simp only [mem_filter_univ, Fintype.mem_piFinset]
      exact forall_congr' fun v => by split_ifs with hv <;> simp [hv]
    have h₃ : ∏ v, #(if v ∈ i.1 then {i.2} else (univ : Finset (Fin M))) = M ^ #(i.1ᶜ) := by
      simp [apply_ite card, prod_ite, filter_not, compl_eq_univ_sdiff]
    rw [sum_boole, h₂, Fintype.card_piFinset, h₃, ← hB i.1 (mem_product.1 hi).1]
    push_cast
    rw [← pow_add, card_compl_add_card]
  obtain ⟨c, hc⟩ := exists_forall_lt_one (B ×ˢ univ) w (fun c i => by positivity) (by
    have hM' : (0 : ℝ) < M ^ t := by positivity
    rw [← mul_lt_mul_iff_left₀ hM', sum_mul, sum_congr rfl h₁]
    simp only [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_fun]
    rw [mul_comm]
    have : 0 < M ^ Fintype.card V := by positivity
    exact_mod_cast Nat.mul_lt_mul_of_pos_left h this)
  -- take a class of at least average size
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin M)))
    (f := fun _ => Fintype.card V) (g := fun j => M * #{v | c v = j}) ⟨⟨0, hM⟩, mem_univ _⟩ (by
      rw [← mul_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]
      simp)
  refine ⟨_, hj, fun S hS hSW => ?_⟩
  have := hc (S, j) (by simp [hS])
  simp only [w] at this
  rw [ite_eq_left fun v hv => (mem_filter.1 (hSW hv)).2] at this
  exact lt_irrefl _ this

open MathlibExt.Combinatorics.RamseyErdosLowerBound (classicalRamsey_mono exists_classicalRamsey) in
/-- If `G` contains no `K₄`, and `W` contains no independent set of size `t`, then
`|W| < R(4, k)` for all `k ≥ t`. -/
private lemma card_lt_graphRamsey {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {W : Finset V} {t k : ℕ} (htk : t ≤ k)
    (hW : ∀ S ⊆ W, #S = t → ¬ G.IsIndepSet (S : Set V)) : #W < SimpleGraph.graphRamsey 4 k := by
  let e : Fin #W ↪ V := W.equivFin.symm.toEmbedding.trans (.subtype _)
  have h₁ : (G.comap e).CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap e G).isContained
  have h₂ : (G.comap e)ᶜ.CliqueFree k := by
    refine SimpleGraph.CliqueFree.mono htk fun s hs => ?_
    refine hW (s.map e) (fun v hv => ?_) (by rw [card_map, hs.card_eq]) ?_
    · obtain ⟨i, -, rfl⟩ := mem_map.1 hv
      exact (W.equivFin.symm i).2
    · rw [coe_map]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
      exact (hs.isClique hi hj fun h => hij (h ▸ rfl)).2
  by_contra! hle
  have h : SimpleGraph.classicalRamsey 4 k (SimpleGraph.graphRamsey 4 k) :=
    Nat.sInf_mem (s := {N | SimpleGraph.classicalRamsey 4 k N}) (exists_classicalRamsey 4 k)
  rcases classicalRamsey_mono hle h (G.comap e) with h | h
  exacts [(SimpleGraph.not_cliqueFree_iff_top_isContained 4).2 h h₁,
    (SimpleGraph.not_cliqueFree_iff_top_isContained k).2 h h₂]

/-! ### The blocks -/

/-- For a prime `q` let `σ x = x ^ q` on the field with `q ^ 2` elements. The points are the
`q ^ 3` points of the curve `σ y + y = σ x * x`, and the blocks are the lines `y = m * x + b` which
are not tangent to it, that is, with `σ b + b + σ m * m ≠ 0`. -/
private lemma exists_blocks {q : ℕ} (hq : q.Prime) :
    ∃ (V P : Type) (_ : Fintype V) (_ : Fintype P) (I : V → Finset P),
      IsLinear I ∧ IsONanFree I ∧ (∀ v, q + 1 ≤ #(I v)) ∧ Fintype.card P = q ^ 3 ∧
        Fintype.card V + q ^ 3 = q ^ 4 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let F := GaloisField q 2
  have : Fintype F := Fintype.ofFinite F
  have hF : Module.finrank (ZMod q) F = 2 := GaloisField.finrank q two_ne_zero
  have hF' : Fintype.card F = q ^ 2 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card q 2 two_ne_zero)
  let σ : F →+* F := frobenius F q
  have hσ (x : F) : σ x = x ^ q := frobenius_def q x
  have hσσ (x : F) : σ (σ x) = x := by
    rw [hσ, hσ, ← pow_mul, ← sq, ← hF', FiniteField.pow_card]
  let V := {l : F × F // σ l.2 + l.2 + σ l.1 * l.1 ≠ 0}
  let P := {p : F × F // OnCurve σ p}
  let I (l : V) : Finset P := {p | lineEq l.1 p.1 = 0}
  have hI {l : V} {p : P} : p ∈ I l ↔ lineEq l.1 p.1 = 0 := mem_filter_univ p
  obtain ⟨hvert, -, hcurve⟩ := FiniteField.hermitian_affine_grid (ZMod q) F hF
  simp only [Nat.card_zmod, pow_succ _ q, ← hσ] at hvert hcurve
  have hP : Fintype.card P = q ^ 3 := by rw [← Nat.card_eq_fintype_card]; exact hcurve
  refine ⟨V, P, inferInstance, inferInstance, I, ?_, ?_, ?_, hP, ?_⟩
  · -- two lines meet in at most one point
    intro v w hvw p hv hw p' hv' hw'
    rw [hI] at hv hw hv' hw'
    simp only [lineEq] at hv hw hv' hw'
    have h₁ : (v.1.1 - w.1.1) * (p.1.1 - p'.1.1) = 0 := by linear_combination hw - hv - hw' + hv'
    have h₂ : v.1.1 - w.1.1 ≠ 0 := fun h =>
      hvw (Subtype.ext (Prod.ext (sub_eq_zero.1 h) (by linear_combination hw - hv - p.1.1 * h)))
    have h₃ := (mul_eq_zero.1 h₁).resolve_left h₂
    exact Subtype.ext (Prod.ext (sub_eq_zero.1 h₃) (by linear_combination hv - hv' + v.1.1 * h₃))
  · -- there is no O'Nan configuration
    rintro l₁ l₂ l₃ l₄ ⟨c, c₁, c₂⟩ ⟨b, b₁, b₃⟩ ⟨d, d₁, d₄⟩ ⟨a, a₂, a₃⟩ ⟨e, e₂, e₄⟩ ⟨g, g₃, g₄⟩
    by_cases a₄ : a ∈ I l₄
    · exact .inr (.inr (.inr ⟨a, a₂, a₃, a₄⟩))
    by_cases b₄ : b ∈ I l₄
    · exact .inr (.inr (.inl ⟨b, b₁, b₃, b₄⟩))
    by_cases c₄ : c ∈ I l₄
    · exact .inr (.inl ⟨c, c₁, c₂, c₄⟩)
    simp only [hI] at *
    rcases no_onan a.2 b.2 c.2 d.2 e.2 g.2 b₁ c₁ d₁ a₂ c₂ e₂ a₃ b₃ g₃ d₄ e₄ g₄ a₄ b₄ c₄ with h | h
    exacts [.inl ⟨a, h, a₂, a₃⟩, .inl ⟨b, b₁, h, b₃⟩]
  · -- an automorphism of the curve maps the line `y = m * x + b` to the line `y = b + c`
    rintro ⟨⟨m, b⟩, hl⟩
    obtain ⟨⟨c, hc⟩⟩ : Nonempty {c : F // σ c + c = σ m * m} :=
      (Nat.card_pos_iff.1 (by rw [hvert]; exact hq.pos)).1
    have hbc : Algebra.trace (ZMod q) F (b + c) ≠ 0 := by
      intro h
      have := FiniteField.algebraMap_trace_eq_sum_pow (ZMod q) F (b + c)
      simp only [h, hF, sum_range_succ, sum_range_zero, Nat.card_zmod, pow_zero, pow_one, zero_add,
        map_zero, ← hσ, map_add] at this
      exact hl (by linear_combination -this - hc)
    have hcard := FiniteField.hermitian_horizontal_count (ZMod q) F hF (b + c)
    simp only [Nat.card_zmod, hbc, pow_succ _ q, ← hσ, ite_false] at hcard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    rw [← hcard]
    refine card_le_card_of_surjOn (fun p => p.1.1 - σ m) fun x hx => ?_
    have hx : σ b + σ c + (b + c) = σ x * x := by simpa using hx
    refine ⟨⟨(x + σ m, m * (x + σ m) + b), ?_⟩, ?_, by simp⟩
    · simp only [OnCurve, map_add, map_mul, hσσ]
      linear_combination hx - hc
    · rw [mem_coe, hI]
      exact sub_self _
  · -- the tangents `y = m * x - b` correspond to the points `(m, b)` of the curve
    have h : Fintype.card {l : F × F // ¬ (σ l.2 + l.2 + σ l.1 * l.1 ≠ 0)} = q ^ 3 := by
      rw [← hP]
      refine Fintype.card_congr (((Equiv.refl F).prodCongr (Equiv.neg F)).subtypeEquiv fun l => ?_)
      simp only [OnCurve, not_not, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
        Equiv.neg_apply, map_neg]
      constructor <;> intro h <;> linear_combination -h
    rw [← h, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _), Fintype.card_prod, hF',
      ← pow_add]

/-- The combinatorial core: blocks with at least `2 * r` points each give a lower bound for
`R(4, K)`. Here `R` is the number of blocks from which on `exists_coloring` applies, `β` is the
density in `indepSum_le_pow`, `l` is the argument of the independence polynomial, and `M` is the
number of classes in `exists_large_avoiding`. -/
private lemma card_lt_mul_graphRamsey {V P : Type*} [Fintype V] [Fintype P] {I : V → Finset P}
    (hI : IsLinear I) (hI' : IsONanFree I) {r R M k t K : ℕ} {l β : ℝ} (hr : ∀ v, 2 * r ≤ #(I v))
    (hR : 0 < R) (hP₀ : 0 < Fintype.card P) (hP : 3 * Fintype.card P ≤ r * R)
    (hV : Fintype.card V * (3 / 4 : ℝ) ^ r ≤ 1 / 2) (hl : 0 < l) (hM : 0 < M)
    (hβ : β * (16 * Fintype.card P) ≤ (r : ℝ) ^ 2)
    (hk : l * Fintype.card V ≤ Real.exp (β * (k + 1)))
    (ht : Real.exp (l * R) * (1 + Fintype.card V) ^ (k + 1) * M < (l * M) ^ t) (htK : t ≤ K) :
    Fintype.card V < M * SimpleGraph.graphRamsey 4 K := by
  classical
  obtain ⟨χ, hχ⟩ := exists_coloring hr hR hP hV
  let G := blockGraph I χ
  have hdeg (X : Finset V) (hX : R ≤ #X) (hX' : X.Nonempty) :
      ∃ v ∈ X, β * #X ≤ #{w ∈ X | G.Adj v w} := by
    obtain ⟨v, hv, h⟩ := exists_le_degree hI hr hX' (hχ X hX)
    have h : (r : ℝ) ^ 2 * #X ≤ 16 * Fintype.card P * #{w ∈ X | G.Adj v w} := by exact_mod_cast h
    refine ⟨v, hv, le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 16 * Fintype.card P)⟩
    calc 16 * Fintype.card P * (β * #X) = β * (16 * Fintype.card P) * #X := by ring
      _ ≤ (r : ℝ) ^ 2 * #X := by gcongr
      _ ≤ _ := h
  let B : Finset (Finset V) := {S | #S = t ∧ G.IsIndepSet (S : Set V)}
  have hB : #B * M < M ^ t := by
    have h₁ : #B * l ^ t ≤ Real.exp (l * R) * (1 + Fintype.card V) ^ (k + 1) := by
      calc #B * l ^ t = ∑ S ∈ B, if G.IsIndepSet (S : Set V) then l ^ #S else 0 := by
            rw [← nsmul_eq_mul, ← sum_const]
            refine sum_congr rfl fun S hS => ?_
            obtain ⟨-, hS, hS'⟩ := mem_filter.1 hS
            rw [ite_eq_left hS', hS]
        _ ≤ indepSum G l univ :=
            sum_le_sum_of_subset_of_nonneg (by simp) fun S _ _ => by split_ifs <;> positivity
        _ ≤ _ := indepSum_le_pow hl.le hdeg hk univ
    have h₂ : (#B * M : ℝ) * l ^ t < M ^ t * l ^ t := by
      calc (#B * M : ℝ) * l ^ t = #B * l ^ t * M := by ring
        _ ≤ Real.exp (l * R) * (1 + Fintype.card V) ^ (k + 1) * M := by gcongr
        _ < (l * M) ^ t := ht
        _ = M ^ t * l ^ t := by rw [mul_pow, mul_comm]
    exact_mod_cast lt_of_mul_lt_mul_right h₂ (by positivity)
  obtain ⟨W, hW, hWB⟩ := exists_large_avoiding hM (fun S hS => (mem_filter.1 hS).2.1) hB
  refine hW.trans_lt (Nat.mul_lt_mul_of_pos_left ?_ hM)
  exact card_lt_graphRamsey (blockGraph_cliqueFree hI hI' χ) htK fun S hSW hS hS' =>
    hWB S (by simp [B, G, hS, hS']) hSW

/-! ### The choice of the parameters -/

private lemma eventually_large : ∀ᶠ q : ℕ in atTop, 3 ≤ q ∧ 1 ≤ Real.log q ∧ Real.log q ^ 2 ≤ q ∧
    (q : ℝ) ^ 4 * (3 / 4) ^ (q / 2) ≤ 1 / 2 := by
  have h₁ : ∀ᶠ q : ℕ in atTop, 1 ≤ Real.log q :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have h₂ : ∀ᶠ q : ℕ in atTop, Real.log q ^ 2 ≤ q := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound one_pos)] with q hq
    simpa using hq
  have h₃ : ∀ᶠ r : ℕ in atTop, (r : ℝ) ^ 4 * (3 / 4) ^ r ≤ 1 / 162 :=
    ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by norm_num [abs_lt])).eventually_lt_const
      (by norm_num)).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop 3, h₁, h₂,
    (Nat.tendsto_div_const_atTop two_ne_zero).eventually h₃] with q hq h₁ h₂ h₃
  refine ⟨hq, h₁, h₂, ?_⟩
  have h₄ : (q : ℝ) ≤ 3 * (q / 2 : ℕ) := by exact_mod_cast (by omega : q ≤ 3 * (q / 2))
  calc (q : ℝ) ^ 4 * (3 / 4) ^ (q / 2)
      ≤ (3 * ((q / 2 : ℕ) : ℝ)) ^ 4 * (3 / 4) ^ (q / 2) := by gcongr
    _ = 81 * (((q / 2 : ℕ) : ℝ) ^ 4 * (3 / 4) ^ (q / 2)) := by ring
    _ ≤ 1 / 2 := by linarith

/-- For a large prime `q`, the blocks of `exists_blocks` give `R(4, K) ≥ q ^ 3 * (log q) ^ 2 / 4` as
soon as `K ≥ 4000 * q * (log q) ^ 2`. -/
private lemma eventually_le_graphRamsey : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ K : ℕ,
    4000 * q * Real.log q ^ 2 ≤ K →
      (q : ℝ) ^ 3 * Real.log q ^ 2 / 4 ≤ SimpleGraph.graphRamsey 4 K := by
  filter_upwards [eventually_large] with q ⟨h₃, hL, hL₂, hq₄⟩ hq K hK
  obtain ⟨V, P, _, _, I, hI, hI', hIq, hP, hV⟩ := exists_blocks hq
  set L := Real.log q
  set n := Fintype.card V
  have hq₀ : (3 : ℝ) ≤ q := by exact_mod_cast h₃
  have hqL : Real.exp L = q := Real.exp_log (by linarith)
  have hq₂ : (q : ℝ) ≤ 3 * (q / 2 : ℕ) := by exact_mod_cast (by omega : q ≤ 3 * (q / 2))
  -- the number of blocks
  obtain ⟨hn, hn'⟩ : (q : ℝ) ^ 4 / 2 ≤ n ∧ (n : ℝ) ≤ (q : ℝ) ^ 4 := by
    have h₁ : (n : ℝ) + (q : ℝ) ^ 3 = (q : ℝ) ^ 4 := by exact_mod_cast hV
    have h₂ : (q : ℝ) ^ 3 * 3 ≤ (q : ℝ) ^ 3 * q := by gcongr
    have h₃ : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
    constructor <;> linarith
  -- the number `M` of classes, the argument `l` and the exponent `k` in `indepSum_le_pow`
  set M := ⌈q / L ^ 2⌉₊
  have hM : 0 < M := Nat.ceil_pos.2 (by positivity)
  have hM₀ : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hM₁ : q / L ^ 2 ≤ M := Nat.le_ceil _
  have hM₂ : (M : ℝ) ≤ 2 * (q / L ^ 2) := by
    linarith [Nat.ceil_lt_add_one (a := q / L ^ 2) (by positivity),
      (one_le_div (by positivity)).2 hL₂]
  have hM₃ : (M : ℝ) ≤ Real.exp L := by
    rw [hqL]
    exact_mod_cast Nat.ceil_le.2 (div_le_self (by positivity) (one_le_pow₀ hL))
  set l := Real.exp 1 / M
  have hl : l ≤ Real.exp 1 := div_le_self (Real.exp_pos _).le (by exact_mod_cast hM)
  set k := ⌈720 * q * L⌉₊
  have hk₁ : 720 * q * L ≤ k := Nat.le_ceil _
  have hk₂ : k ≤ 720 * q * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  -- the hypotheses of `card_lt_mul_graphRamsey` for `r = q / 2`, `R = 9 * q ^ 2`
  have hP₁ : 3 * Fintype.card P ≤ q / 2 * (9 * q ^ 2) := by
    calc 3 * Fintype.card P = q * (3 * q ^ 2) := by rw [hP]; ring
      _ ≤ 3 * (q / 2) * (3 * q ^ 2) := by gcongr; omega
      _ = q / 2 * (9 * q ^ 2) := by ring
  have hβ : 1 / (144 * q) * (16 * Fintype.card P) ≤ ((q / 2 : ℕ) : ℝ) ^ 2 := by
    calc (1 / (144 * q) * (16 * Fintype.card P) : ℝ) = (q / 3) ^ 2 := by
          rw [hP]
          push_cast
          field_simp
          norm_num
      _ ≤ _ := by gcongr; linarith
  have hk : l * n ≤ Real.exp (1 / (144 * q) * (k + 1)) := by
    calc l * n ≤ Real.exp 1 * Real.exp L ^ 4 := by rw [hqL]; gcongr
      _ = Real.exp (1 + 4 * L) := by rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
      _ ≤ _ := by
        rw [Real.exp_le_exp, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        nlinarith
  have ht : Real.exp (l * (9 * q ^ 2 : ℕ)) * (1 + n) ^ (k + 1) * M <
      (l * M) ^ ⌈4000 * q * L ^ 2⌉₊ := by
    have h₁ : l * (9 * q ^ 2 : ℕ) ≤ 27 * q * L ^ 2 := by
      calc l * (9 * q ^ 2 : ℕ) ≤ 3 / (q / L ^ 2) * (9 * q ^ 2 : ℕ) := by
            gcongr ?_ * _
            exact div_le_div₀ (by norm_num) (by linarith [Real.exp_one_lt_d9]) (by positivity) hM₁
        _ = 27 * q * L ^ 2 := by push_cast; field_simp; norm_num
    have h₂ : (1 + n : ℝ) ≤ Real.exp L ^ 5 := by
      rw [hqL]
      nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ q) (n := 4)]
    calc Real.exp (l * (9 * q ^ 2 : ℕ)) * (1 + n) ^ (k + 1) * M
        ≤ Real.exp (27 * q * L ^ 2) * (Real.exp L ^ 5) ^ (k + 1) * Real.exp L := by gcongr
      _ = Real.exp (27 * q * L ^ 2 + 5 * (k + 1) * L + L) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        push_cast
        ring_nf
      _ < Real.exp (⌈4000 * q * L ^ 2⌉₊ * 1) := by
        rw [Real.exp_lt_exp, mul_one]
        refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
        nlinarith [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L)]
      _ = _ := by rw [Real.exp_nat_mul, div_mul_cancel₀ _ hM₀.ne']
  have key : (n : ℝ) < M * SimpleGraph.graphRamsey 4 K := by
    exact_mod_cast card_lt_mul_graphRamsey hI hI' (fun v => le_trans (by omega) (hIq v))
      (by positivity) (hP ▸ pow_pos hq.pos 3) hP₁ (le_trans (by gcongr) hq₄) (by positivity) hM hβ
      hk ht (Nat.ceil_le.2 hK)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * (q / L ^ 2))
  calc (2 * (q / L ^ 2) * (q ^ 3 * L ^ 2 / 4) : ℝ) = q ^ 4 / 2 := by field_simp; norm_num
    _ ≤ M * SimpleGraph.graphRamsey 4 K := hn.trans key.le
    _ ≤ _ := by gcongr

private lemma eventually_log_sq_le_sqrt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, c * Real.log k ^ 2 ≤ √k := by
  have h : Tendsto (fun k : ℕ => √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (by positivity : 0 < 1 / (4 * c)))] with k hk
  rw [Real.log_sqrt k.cast_nonneg, Real.norm_of_nonneg (sq_nonneg _), id,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hk
  calc c * Real.log k ^ 2 = 4 * c * (Real.log k / 2) ^ 2 := by ring
    _ ≤ 4 * c * (1 / (4 * c) * √k) := by gcongr
    _ = √k := by field_simp

/--
Resolved true: Mattheus and Verstraëte proved `R(4, k) = Ω(k³ / (log k)⁴)`, which is the statement
with `C = 4`; erdosproblems.com/166 lists the problem as proved. Source: T. F. Bloom, Erdős
Problems, Problem #166, https://www.erdosproblems.com/166 (status PROVED); resolution: S. Mattheus
and J. Verstraëte, The asymptotics of r(4, t), Ann. of Math. (2024), arXiv:2306.04007, abstract:
r(4, t) = Ω(t³ / log⁴ t); erdosproblems.com/166, https://arxiv.org/abs/2306.04007.
-/
theorem ramseyFourCubicLowerBound_holds : ramseyFourCubicLowerBound := by
  refine ⟨1 / (16 * 9000 ^ 3), 4, by norm_num, by norm_num, ?_⟩
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 eventually_le_graphRamsey
  have h₁ : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log k :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have h₂ : ∀ᶠ k : ℕ in atTop, (q₀ : ℝ) ≤ √k :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h₁, h₂, eventually_log_sq_le_sqrt (c := 9000) (by norm_num)] with k h₁ h₂ h₃
  rw [Real.rpow_ofNat]
  set L := Real.log k with hL
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hs₁ : 1 ≤ √(k : ℝ) := by nlinarith
  have hs : √(k : ℝ) ≤ k / (9000 * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc √(k : ℝ) * (9000 * L ^ 2) ≤ √k * √k := by gcongr
      _ = k := Real.mul_self_sqrt hk
  -- take a prime `q` between `k / (9000 * L ^ 2)` and twice this number
  obtain ⟨q, hq, hq₁, hq₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊k / (9000 * L ^ 2)⌋₊
    (Nat.floor_pos.2 (hs₁.trans hs)).ne'
  have hq₁ : k / (9000 * L ^ 2) ≤ q := (Nat.lt_of_floor_lt hq₁).le
  have hq₂ : (q : ℝ) ≤ 2 * (k / (9000 * L ^ 2)) := by
    calc (q : ℝ) ≤ 2 * (⌊k / (9000 * L ^ 2)⌋₊ : ℝ) := by exact_mod_cast hq₂
      _ ≤ _ := by gcongr; exact Nat.floor_le (by positivity)
  have hqk : (q : ℝ) ≤ k := by
    refine hq₂.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ h₁ (n := 2)]
  have hL₁ : Real.log q ≤ L := Real.log_le_log (by exact_mod_cast hq.pos) hqk
  have hL₂ : L / 2 ≤ Real.log q := by
    rw [hL, ← Real.log_sqrt hk]
    exact Real.log_le_log (by linarith) (hs.trans hq₁)
  refine le_trans ?_ (hq₀ q (by exact_mod_cast h₂.trans (hs.trans hq₁)) hq k ?_)
  · calc 1 / (16 * 9000 ^ 3) * (k : ℝ) ^ 3 / L ^ 4
        = (k / (9000 * L ^ 2)) ^ 3 * (L / 2) ^ 2 / 4 := by field_simp; ring
      _ ≤ _ := by gcongr
  · calc (4000 * q * Real.log q ^ 2 : ℝ)
        ≤ 4000 * (2 * (k / (9000 * L ^ 2))) * L ^ 2 := by gcongr
      _ = 8 / 9 * k := by field_simp; ring
      _ ≤ k := by linarith

end MathlibExt.GraphTheory.RamseyFourCubicErdosProblem166Wanted

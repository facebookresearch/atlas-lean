/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumMinimax
import MathlibExt.GameTheory.ZeroSumBestResponse
import Mathlib.Tactic

/-!
# A matrix game with a spy: mixing stops paying at once

In a zero-sum matrix game the first player draws its row from a mixed strategy. Suppose that with
probability $\pi$ the second player sees the row that was drawn before it chooses its column, and
otherwise chooses without seeing it, the first player not knowing which. Should the first player
change its mixture gradually as the chance of being seen grows?

* `spiedGuarantee`: the guarantee
  $G_\pi(x) = (1 - \pi) \min_j \sum_i x_i A_{ij} + \pi \sum_i x_i \min_j A_{ij}$ of a mixed
  strategy $x$.
* `isLeast_spiedGuarantee`: for $0 \le \pi \le 1$ it is the least expected payoff over an
  uninformed mixed reply and a mixed reply to each seen row.
* `spiedGuarantee_le`: for $0 \le \pi \le 1$ no mixed strategy guarantees more than
  $(1 - \pi) v + \pi w$, with $v$ the value without a spy and $w$ what the best pure row guarantees;
  a pure row guarantees its minimum.
* `no_saddle_point_two_iff`: in the $2 \times 2$ game with rows $(a, b)$ and $(c, d)$ no pure row
  and column form a saddle point if and only if $(a - b)(d - c) > 0$ and $(a - c)(d - b) > 0$.
* `spiedGuarantee_two_le`: in a $2 \times 2$ game in which no pure row and column form a saddle
  point, for every real $\pi$ the largest guarantee is $\max\{(1 - \pi) v + \pi m^\ast, w\}$: the
  strategy $x^\ast$ of the game without a spy guarantees the first number and the better pure row
  the second, where $m^\ast$ is what $x^\ast$ guarantees against a spy who sees the row with
  probability $1$.
* `spiedGuarantee_two_regimes`: with $\pi^\ast = (v - w)/(v - m^\ast)$, every best strategy is
  $x^\ast$ for $\pi < \pi^\ast$ and a pure row for $\pi^\ast < \pi \le 1$; at
  $\pi = \pi^\ast$ every mixture between $x^\ast$ and the better pure row is a best strategy.

**Reading.** In a $2 \times 2$ game without a saddle point, up to the chance
$\pi^\ast = (v - w)/(v - m^\ast)$ of being seen the strategy of the game without a spy stays the
best one, and above it a pure row is the best one: mixing stops paying at once, not gradually. The
largest guarantee falls linearly, from $v$ at $\pi = 0$ to $w$ at $\pi = \pi^\ast$, and then stays
at $w$. For example, with rows $(4, -2)$ and $(-1, 1)$, $x^\ast = 1/4$, $v = 1/4$, $m^\ast = -5/4$,
$w = -1$ and $\pi^\ast = 5/6$; in matching pennies $\pi^\ast = 1$, and no pure row is as good as the
mixture before the second player sees the row with probability $1$.

Nothing is claimed for larger games beyond `isLeast_spiedGuarantee` and `spiedGuarantee_le`, or for
a second player who sees the mixture rather than the drawn row.

## References

* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen 100 (1928).
* E. Solan and L. Yariv, *Games with espionage*, Games and Economic Behavior 47 (2004).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SpiedMatrixGame

open Finset Matrix Convexity
open MathlibExt.GameTheory.ZeroSumBestResponse (single_weights_dotProduct)

/-- **The guarantee of a mixed strategy of the first player when the second player sees the drawn
row with probability $\pi$: $(1 - \pi) \min_j \sum_i x_i A_{ij} + \pi \sum_i x_i \min_j A_{ij}$.**
For a real $m \times n$ matrix $A$ with $n \ge 1$, a real $\pi$ and a mixed strategy $x$ of the
first player, the value is $(1 - \pi) \min_j \sum_i x_i A_{ij} + \pi \sum_i x_i \min_j A_{ij}$. For
$0 \le \pi \le 1$ it stands for what the first player, who draws its row from $x$, is sure to earn
on average when, with probability $\pi$, the second player sees the drawn row before it chooses its
column, and otherwise chooses without seeing it, the first player not knowing which; for other $\pi$
it is only the formula.

Source: in substance, games in which a player may learn the other's action are the subject of E.
Solan and L. Yariv, *Games with espionage*, Games and Economic Behavior 47 (2004); written here for
a matrix game, as notation. -/
noncomputable def spiedGuarantee {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (π : ℝ)
    (x : StdSimplex ℝ (Fin m)) : ℝ :=
  (1 - π) * univ.inf' univ_nonempty (x.weights ᵥ* A) +
    π * ∑ k, x.weights k * univ.inf' univ_nonempty (A k)

/-! ### Mixtures and minima -/

-- A mixture of the entries of a vector is at least their minimum.
private lemma inf'_le_dotProduct {n : ℕ} [NeZero n] (f : Fin n → ℝ) (q : StdSimplex ℝ (Fin n)) :
    univ.inf' univ_nonempty f ≤ f ⬝ᵥ q.weights := by
  have h := Finset.inf_le_centerMass (s := univ) (f := f) (w := q.weights)
    (fun j _ => q.weights_nonneg j) (by rw [StdSimplex.total_of_fintype]; exact one_pos)
  rw [Finset.centerMass_eq_of_sum_1 _ _ (StdSimplex.total_of_fintype q)] at h
  simpa only [dotProduct, smul_eq_mul, mul_comm] using h

-- A mixture of the entries of a vector is at most their maximum.
private lemma dotProduct_le_sup' {m : ℕ} [NeZero m] (f : Fin m → ℝ) (x : StdSimplex ℝ (Fin m)) :
    ∑ i, x.weights i * f i ≤ univ.sup' univ_nonempty f := by
  have h := Finset.centerMass_le_sup (s := univ) (f := f) (w := x.weights)
    (fun j _ => x.weights_nonneg j) (by rw [StdSimplex.total_of_fintype]; exact one_pos)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ (StdSimplex.total_of_fintype x)] at h

-- The payoff of a mixed row against a pure column.
private lemma dotProduct_mulVec_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ)
    (j : Fin n) : v ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) = (v ᵥ* A) j := by
  rw [dotProduct_mulVec, dotProduct_comm, single_weights_dotProduct]

-- The entry of a row against a pure column.
private lemma mulVec_single_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) : (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) i = A i j := by
  rw [mulVec, dotProduct_comm, single_weights_dotProduct]

/-! ### Two rows and two columns -/

-- The guarantee of the first row's weight `t` in the game with rows `(a, b)` and `(c, d)`.
private noncomputable def g2 (a b c d π t : ℝ) : ℝ :=
  (1 - π) * min (t * a + (1 - t) * c) (t * b + (1 - t) * d) +
    π * (t * min a b + (1 - t) * min c d)

-- The minimum over two columns.
private lemma inf'_fin_two (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (inf'_le f (mem_univ 0)) (inf'_le f (mem_univ 1))
  · exact Finset.le_inf' _ _ fun i _ => by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _

-- The guarantee in a 2 × 2 game depends only on the weight of the first row.
private lemma spiedGuarantee_two (a b c d π : ℝ) (x : StdSimplex ℝ (Fin 2)) :
    spiedGuarantee !![a, b; c, d] π x = g2 a b c d π (x.weights 0) := by
  have h1 : x.weights 1 = 1 - x.weights 0 := by
    have := x.total_fin_two
    linarith
  simp only [spiedGuarantee, g2, inf'_fin_two, Fin.sum_univ_two]
  simp [vecMul, dotProduct, Fin.sum_univ_two, h1]

-- The guarantee is unchanged when the two columns are exchanged.
private lemma g2_swap (a b c d π t : ℝ) : g2 b a d c π t = g2 a b c d π t := by
  simp only [g2, min_comm b a, min_comm d c]
  rw [min_comm (t * b + (1 - t) * d)]

-- The case `b < a`, `c < d`, `c < a`, `b < d` of the 2 × 2 analysis.
private lemma case_one {a b c d π xs v ms w : ℝ} (hab : b < a) (hcd : c < d) (hca : c < a)
    (hbd : b < d) (hxs : xs = (d - c) / (a - b - c + d))
    (hv : v = (a * d - b * c) / (a - b - c + d)) (hms' : ms = xs * min a b + (1 - xs) * min c d)
    (hw' : w = max (min a b) (min c d)) :
    0 < xs ∧ xs < 1 ∧ ms < v ∧ w < v ∧ ms ≤ w ∧
    (∀ t, 0 ≤ t → t ≤ 1 → g2 a b c d π t ≤ max ((1 - π) * v + π * ms) w) ∧
    g2 a b c d π xs = (1 - π) * v + π * ms ∧
    (w < (1 - π) * v + π * ms → ∀ t, 0 ≤ t → t ≤ 1 →
      g2 a b c d π t = max ((1 - π) * v + π * ms) w → t = xs) ∧
    (π ≤ 1 → (1 - π) * v + π * ms < w → ∀ t, 0 ≤ t → t ≤ 1 →
      g2 a b c d π t = max ((1 - π) * v + π * ms) w →
        (t = 1 ∧ min c d < min a b) ∨ (t = 0 ∧ min a b < min c d)) ∧
    ((1 - π) * v + π * ms = w →
      (min c d ≤ min a b → ∀ t, xs ≤ t → t ≤ 1 → g2 a b c d π t = w) ∧
      (min a b ≤ min c d → ∀ t, 0 ≤ t → t ≤ xs → g2 a b c d π t = w)) := by
  set K := (1 - π) * v + π * ms with hKdef
  have hD : 0 < a - b - c + d := by linarith
  have hmab : min a b = b := min_eq_right hab.le
  have hmcd : min c d = c := min_eq_left hcd.le
  have hxsD : xs * (a - b - c + d) = d - c := by rw [hxs]; exact div_mul_cancel₀ _ hD.ne'
  have hx0 : 0 < xs := by rw [hxs]; exact div_pos (by linarith) hD
  have hx1 : xs < 1 := by rw [hxs]; exact (div_lt_one hD).2 (by linarith)
  have hv1 : v = c + xs * (a - c) := by
    have : v * (a - b - c + d) = a * d - b * c := by rw [hv]; exact div_mul_cancel₀ _ hD.ne'
    have h' : (c + xs * (a - c)) * (a - b - c + d) = a * d - b * c := by
      have : (c + xs * (a - c)) * (a - b - c + d) =
          c * (a - b - c + d) + (xs * (a - b - c + d)) * (a - c) := by ring
      rw [this, hxsD]
      ring
    exact mul_right_cancel₀ hD.ne' (this.trans h'.symm)
  have hv2 : v = b + (1 - xs) * (d - b) := by
    rw [hv1]
    linear_combination hxsD
  have hms : ms = xs * b + (1 - xs) * c := by rw [hms', hmab, hmcd]
  have hw : w = max b c := by rw [hw', hmab, hmcd]
  set σ₁ := (1 - π) * (a - c) + π * (b - c) with hσ₁
  set σ₂ := (1 - π) * (d - b) + π * (c - b) with hσ₂
  have hK1 : K = c + xs * σ₁ := by rw [hKdef, hv1, hms, hσ₁]; ring
  have hK2 : K = b + (1 - xs) * σ₂ := by rw [hKdef, hv2, hms, hσ₂]; ring
  -- the guarantee is affine on each side of `xs`
  have lin1 : ∀ t, t ≤ xs → g2 a b c d π t = c + t * σ₁ := by
    intro t ht
    have hle : t * a + (1 - t) * c ≤ t * b + (1 - t) * d := by
      linarith [mul_le_mul_of_nonneg_right ht hD.le]
    simp only [g2, min_eq_left hle, hmab, hmcd, hσ₁]
    ring
  have lin2 : ∀ t, xs ≤ t → g2 a b c d π t = b + (1 - t) * σ₂ := by
    intro t ht
    have hle : t * b + (1 - t) * d ≤ t * a + (1 - t) * c := by
      linarith [mul_le_mul_of_nonneg_right ht hD.le]
    simp only [g2, min_eq_right hle, hmab, hmcd, hσ₂]
    ring
  have hbw : b ≤ w := hw ▸ le_max_left b c
  have hcw : c ≤ w := hw ▸ le_max_right b c
  have hwv : w < v := by
    rw [hw]
    exact max_lt (by rw [hv2]; linarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 hbd)])
      (by rw [hv1]; linarith [mul_pos hx0 (sub_pos.2 hca)])
  have hmsw : ms ≤ w := by
    rw [hms]
    linarith [mul_le_mul_of_nonneg_left hbw hx0.le,
      mul_le_mul_of_nonneg_left hcw (sub_nonneg.2 hx1.le)]
  refine ⟨hx0, hx1, by rw [hv1, hms]; linarith [mul_pos hx0 (sub_pos.2 hab)], hwv, hmsw, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro t ht0 ht1
    rcases le_total t xs with h | h
    · rw [lin1 t h]
      rcases le_total 0 σ₁ with hs | hs
      · exact le_max_of_le_left (by rw [hK1]; linarith [mul_le_mul_of_nonneg_right h hs])
      · exact le_max_of_le_right (by linarith [mul_nonpos_of_nonneg_of_nonpos ht0 hs])
    · rw [lin2 t h]
      rcases le_total 0 σ₂ with hs | hs
      · exact le_max_of_le_left (by
          rw [hK2]; linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - t ≤ 1 - xs) hs])
      · exact le_max_of_le_right (by
          linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - t) hs])
  · exact (lin1 xs le_rfl).trans hK1.symm
  · intro hlt t ht0 ht1 ht
    rw [max_eq_left hlt.le] at ht
    have hs1 : 0 < σ₁ := by
      by_contra hc
      push Not at hc
      linarith [mul_nonpos_of_nonneg_of_nonpos hx0.le hc]
    have hs2 : 0 < σ₂ := by
      by_contra hc
      push Not at hc
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx1.le) hc]
    rcases lt_trichotomy t xs with h | h | h
    · rw [lin1 t h.le, hK1] at ht
      linarith [mul_lt_mul_of_pos_right h hs1]
    · exact h
    · rw [lin2 t h.le, hK2] at ht
      linarith [mul_lt_mul_of_pos_right (by linarith : 1 - t < 1 - xs) hs2]
  · intro h1 hlt t ht0 ht1 ht
    rw [max_eq_right hlt.le] at ht
    rw [hmab, hmcd]
    have hbc : b ≠ c := by
      intro e
      have hmw : ms = w := by rw [hms, hw, e]; simp; ring
      have : w ≤ K := by
        rw [hKdef, hmw]
        linarith [mul_le_mul_of_nonneg_left hwv.le (by linarith : (0 : ℝ) ≤ 1 - π)]
      linarith
    rcases le_total t xs with h | h
    · rw [lin1 t h] at ht
      have hs : σ₁ < 0 := by
        by_contra hc
        push Not at hc
        linarith [mul_le_mul_of_nonneg_right h hc]
      have htz : t * σ₁ = 0 := by
        linarith [mul_nonpos_of_nonneg_of_nonpos ht0 hs.le]
      rcases mul_eq_zero.1 htz with e | e
      · right
        refine ⟨e, ?_⟩
        have : c = w := by rw [e] at ht; linarith
        rcases lt_or_gt_of_ne hbc with h' | h'
        · exact h'
        · rw [hw, max_eq_left h'.le] at this
          exact absurd this h'.ne
      · exact absurd e hs.ne
    · rw [lin2 t h] at ht
      have hs : σ₂ < 0 := by
        by_contra hc
        push Not at hc
        linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - t ≤ 1 - xs) hc]
      have htz : (1 - t) * σ₂ = 0 := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - t) hs.le]
      rcases mul_eq_zero.1 htz with e | e
      · left
        refine ⟨by linarith, ?_⟩
        have : b = w := by rw [e] at ht; linarith
        rcases lt_or_gt_of_ne hbc with h' | h'
        · rw [hw, max_eq_right h'.le] at this
          exact absurd this h'.ne
        · exact h'
      · exact absurd e hs.ne
  · intro hKw
    rw [hmab, hmcd]
    refine ⟨fun hcb t ht ht1 => ?_, fun hbc t ht0 ht => ?_⟩
    · have hwb : w = b := by rw [hw]; exact max_eq_left hcb
      have hs : σ₂ = 0 := by
        have : (1 - xs) * σ₂ = 0 := by linarith
        rcases mul_eq_zero.1 this with e | e
        · linarith
        · exact e
      rw [lin2 t ht, hs, hwb]
      ring
    · have hwc : w = c := by rw [hw]; exact max_eq_right hbc
      have hs : σ₁ = 0 := by
        have : xs * σ₁ = 0 := by linarith
        rcases mul_eq_zero.1 this with e | e
        · linarith
        · exact e
      rw [lin1 t ht, hs, hwc]
      ring

-- Both cases of a 2 × 2 game without a saddle point.
private lemma two_by_two {a b c d π xs v ms w : ℝ} (h1 : 0 < (a - b) * (d - c))
    (h2 : 0 < (a - c) * (d - b)) (hxs : xs = (d - c) / (a - b - c + d))
    (hv : v = (a * d - b * c) / (a - b - c + d)) (hms' : ms = xs * min a b + (1 - xs) * min c d)
    (hw' : w = max (min a b) (min c d)) :
    0 < xs ∧ xs < 1 ∧ ms < v ∧ w < v ∧ ms ≤ w ∧
    (∀ t, 0 ≤ t → t ≤ 1 → g2 a b c d π t ≤ max ((1 - π) * v + π * ms) w) ∧
    g2 a b c d π xs = (1 - π) * v + π * ms ∧
    (w < (1 - π) * v + π * ms → ∀ t, 0 ≤ t → t ≤ 1 →
      g2 a b c d π t = max ((1 - π) * v + π * ms) w → t = xs) ∧
    (π ≤ 1 → (1 - π) * v + π * ms < w → ∀ t, 0 ≤ t → t ≤ 1 →
      g2 a b c d π t = max ((1 - π) * v + π * ms) w →
        (t = 1 ∧ min c d < min a b) ∨ (t = 0 ∧ min a b < min c d)) ∧
    ((1 - π) * v + π * ms = w →
      (min c d ≤ min a b → ∀ t, xs ≤ t → t ≤ 1 → g2 a b c d π t = w) ∧
      (min a b ≤ min c d → ∀ t, 0 ≤ t → t ≤ xs → g2 a b c d π t = w)) := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · exact case_one (by linarith) (by linarith) (by linarith) (by linarith) hxs hv hms' hw'
  · exfalso; linarith
  · exfalso; linarith
  · have hD : a - b - c + d ≠ 0 := by linarith
    have hD' : b - a - d + c ≠ 0 := by linarith
    have := case_one (a := b) (b := a) (c := d) (d := c) (π := π) (xs := xs) (v := v) (ms := ms)
      (w := w) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [hxs, div_eq_div_iff hD hD']; ring) (by rw [hv, div_eq_div_iff hD hD']; ring)
      (by rw [hms', min_comm b a, min_comm d c]) (by rw [hw', min_comm b a, min_comm d c])
    have hg : ∀ t, g2 b a d c π t = g2 a b c d π t := fun t => g2_swap a b c d π t
    simp only [hg] at this
    rw [min_comm b a, min_comm d c] at this
    exact this

/-! ### Documented results -/

/-- **For $0 \le \pi \le 1$, the guarantee of a mixed strategy $x$ of the first player is the least
expected payoff over every mixed reply $q$ of the second player when it does not see the row and
every mixed reply $r_i$ to each seen row $i$.** Let $A$ be a real $m \times n$ matrix with
$n \ge 1$, the payoff that the second player, who chooses a column, pays to the first player, who
chooses a row, and let $x$ be a mixed strategy of the first player. With probability $\pi$ the
second player sees the row that was drawn before it chooses its column, and otherwise it chooses
without seeing it; the first player does not know which. The guarantee of $x$ is
$G_\pi(x) = (1 - \pi) \min_j \sum_i x_i A_{ij} + \pi \sum_i x_i \min_j A_{ij}$. Let
$0 \le \pi \le 1$. Then for all mixed strategies $q$ and $r_1, \dots, r_m$ of the second player, the
expected payoff $(1 - \pi) \sum_i x_i (A q)_i + \pi \sum_i x_i (A r_i)_i$ is at least $G_\pi(x)$,
and it equals $G_\pi(x)$ for some of them.

Source: in substance, games in which a player may learn the other's action are the subject of E.
Solan and L. Yariv, *Games with espionage*, Games and Economic Behavior 47 (2004). Derived here:
this statement, with its proof. -/
theorem isLeast_spiedGuarantee {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) {π : ℝ}
    (h0 : 0 ≤ π) (h1 : π ≤ 1) (x : StdSimplex ℝ (Fin m)) :
    IsLeast (Set.range fun qr : StdSimplex ℝ (Fin n) × (Fin m → StdSimplex ℝ (Fin n)) =>
      (1 - π) * (x.weights ⬝ᵥ (A *ᵥ qr.1.weights)) +
        π * ∑ k, x.weights k * (A *ᵥ (qr.2 k).weights) k) (spiedGuarantee A π x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty (x.weights ᵥ* A)
    choose r _ hr using fun i => Finset.exists_mem_eq_inf' univ_nonempty (A i)
    refine ⟨(StdSimplex.single j₀, fun i => StdSimplex.single (r i)), ?_⟩
    simp only [spiedGuarantee, dotProduct_mulVec_single, mulVec_single_apply, hj₀, hr]
  · rintro _ ⟨⟨q, r⟩, rfl⟩
    simp only [spiedGuarantee]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) h0)
    · rw [dotProduct_mulVec]
      exact inf'_le_dotProduct _ q
    · exact mul_le_mul_of_nonneg_left (inf'_le_dotProduct (A i) (r i)) (x.weights_nonneg i)

/-- **For $0 \le \pi \le 1$ and a matrix with $m, n \ge 1$, no mixed strategy of the first player
guarantees more than $(1 - \pi) v + \pi w$, where $v$ is the value of the game without a spy and $w$
what the best pure row guarantees, and every pure row $i$ guarantees $\min_j A_{ij}$.** Let $A$ be a
real $m \times n$ matrix with $m, n \ge 1$, the payoff that the second player, who chooses a column,
pays to the first player, who chooses a row, and let $x$ be a mixed strategy of the first player.
With probability $\pi$ the second player sees the row that was drawn before it chooses its column,
and otherwise it chooses without seeing it; the first player does not know which. The guarantee of
$x$ is $G_\pi(x) = (1 - \pi) \min_j \sum_i x_i A_{ij} + \pi \sum_i x_i \min_j A_{ij}$. Let
$0 \le \pi \le 1$, let $v = \sup_p \inf_q \sum_{i, j} p_i A_{ij} q_j$ over mixed strategies $p$ and
$q$, and $w = \max_i \min_j A_{ij}$. Then $G_\pi(x) \le (1 - \pi) v + \pi w$ for every $x$, and the
pure strategy of row $i$ has $G_\pi = \min_j A_{ij}$.

Source: derived here; $v$ is the value of J. von Neumann, *Zur Theorie der Gesellschaftsspiele*,
Mathematische Annalen 100 (1928). -/
theorem spiedGuarantee_le {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    (∀ x : StdSimplex ℝ (Fin m), spiedGuarantee A π x ≤
      (1 - π) * (⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n),
        p.weights ⬝ᵥ (A *ᵥ q.weights)) +
        π * univ.sup' univ_nonempty fun k => univ.inf' univ_nonempty (A k)) ∧
      ∀ k, spiedGuarantee A π (StdSimplex.single k) = univ.inf' univ_nonempty (A k) := by
  refine ⟨fun x => ?_, fun i => ?_⟩
  · simp only [spiedGuarantee]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith))
      (mul_le_mul_of_nonneg_left (dotProduct_le_sup' _ x) h0)
    have hbdd : BddAbove (Set.range fun p : StdSimplex ℝ (Fin m) =>
        ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights)) := by
      refine ⟨univ.sup' univ_nonempty fun i => A i 0, ?_⟩
      rintro _ ⟨p, rfl⟩
      have hb : BddBelow (Set.range fun q : StdSimplex ℝ (Fin n) =>
          p.weights ⬝ᵥ (A *ᵥ q.weights)) := ⟨univ.inf' univ_nonempty (p.weights ᵥ* A), by
        rintro _ ⟨q, rfl⟩
        dsimp only
        rw [dotProduct_mulVec]
        exact inf'_le_dotProduct _ q⟩
      refine (ciInf_le hb (StdSimplex.single 0)).trans ?_
      rw [dotProduct_mulVec_single]
      exact dotProduct_le_sup' (fun i => A i 0) p
    refine le_trans ?_ (le_ciSup hbdd x)
    have : Nonempty (StdSimplex ℝ (Fin n)) := ⟨StdSimplex.single 0⟩
    refine le_ciInf fun q => ?_
    rw [dotProduct_mulVec]
    exact inf'_le_dotProduct _ q
  · have hv : (StdSimplex.single (R := ℝ) i).weights ᵥ* A = A i := by
      funext j
      exact single_weights_dotProduct i fun k => A k j
    have hs : ∑ k, (StdSimplex.single (R := ℝ) i).weights k * univ.inf' univ_nonempty (A k) =
        univ.inf' univ_nonempty (A i) :=
      single_weights_dotProduct i fun k => univ.inf' univ_nonempty (A k)
    simp only [spiedGuarantee, hv, hs]
    ring

/-- **In a $2 \times 2$ matrix game no pure row and column form a saddle point if and only if
$(a - b)(d - c) > 0$ and $(a - c)(d - b) > 0$.** Let $A = \begin{pmatrix} a & b \\ c & d
\end{pmatrix}$ be a real $2 \times 2$ matrix, the payoff that the second player, who chooses a
column, pays to the first player, who chooses a row. A row and a column form a saddle point when
their entry is the least of its row and the largest of its column. No entry of $A$ has both
properties if and only if the two products are positive: against each row the second player prefers
a different column, and against each column the first player prefers a different row.

Source: derived here, with its proof. -/
theorem no_saddle_point_two_iff (a b c d : ℝ) :
    (¬ (a ≤ b ∧ c ≤ a) ∧ ¬ (b ≤ a ∧ d ≤ b) ∧ ¬ (c ≤ d ∧ a ≤ c) ∧ ¬ (d ≤ c ∧ b ≤ d)) ↔
      0 < (a - b) * (d - c) ∧ 0 < (a - c) * (d - b) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [not_and, not_le] at h1 h2 h3 h4
    rcases le_total a b with hab | hab
    · have h5 := h1 hab
      have h6 : d < c := lt_of_not_ge fun h => absurd (h3 h) (not_lt.2 h5.le)
      have h7 := h4 h6.le
      have h8 : a < b := lt_of_not_ge fun h => absurd (h2 h) (not_lt.2 h7.le)
      exact ⟨mul_pos_of_neg_of_neg (sub_neg.2 h8) (sub_neg.2 h6),
        mul_pos_of_neg_of_neg (sub_neg.2 h5) (sub_neg.2 h7)⟩
    · have h5 := h2 hab
      have h6 : c < d := lt_of_not_ge fun h => absurd (h4 h) (not_lt.2 h5.le)
      have h7 := h3 h6.le
      have h8 : b < a := lt_of_not_ge fun h => absurd (h1 h) (not_lt.2 h7.le)
      exact ⟨mul_pos (sub_pos.2 h8) (sub_pos.2 h6), mul_pos (sub_pos.2 h7) (sub_pos.2 h5)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨f3, f4⟩ | ⟨f3, f4⟩ <;> linarith

/-- **In a $2 \times 2$ matrix game in which no pure row and column form a saddle point, for every
real $\pi$ the largest guarantee of the first player is $\max\{(1 - \pi) v + \pi m^\ast, w\}$, the
first number being what the strategy $x^\ast$ of the game without a spy guarantees and the second
what the better pure row guarantees, with $0 < x^\ast < 1$, $m^\ast < v$, $w < v$ and
$m^\ast \le w$.** Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ be a real $2 \times 2$
matrix, the payoff that the second player, who chooses a column, pays to the first player, who
chooses a row. With probability $\pi$ the second player sees the row that was drawn before it
chooses its column, and otherwise it chooses without seeing it; the first player does not know
which. The guarantee of a mixed strategy $x$ of the first player is
$G_\pi(x) = (1 - \pi) \min_j \sum_i x_i A_{ij} + \pi \sum_i x_i \min_j A_{ij}$. Assume
$(a - b)(d - c) > 0$ and $(a - c)(d - b) > 0$, that is, that no pure row and column form a saddle
point: against each row the second player prefers a different column, and against each column the
first player prefers a different row. Write $x^\ast = (d - c)/(a - b - c + d)$ for the weight of the
first row in the first player's optimal strategy without a spy, $v = (ad - bc)/(a - b - c + d)$ for
its value, $w = \max(\min(a, b), \min(c, d))$ for what the better pure row guarantees, and
$m^\ast = x^\ast \min(a, b) + (1 - x^\ast) \min(c, d)$ for what $x^\ast$ guarantees against a spy
who sees the row with probability $1$. Then $0 < x^\ast < 1$, $m^\ast < v$, $w < v$ and
$m^\ast \le w$; and for every real $\pi$ and every mixed $x$,
$G_\pi(x) \le \max\{(1 - \pi) v + \pi m^\ast, w\}$, the strategy with weight $x^\ast$ on the first
row has $G_\pi = (1 - \pi) v + \pi m^\ast$, and a pure row whose minimum is $w$ has $G_\pi = w$.

Source: in substance, games in which a player may learn the other's action are the subject of E.
Solan and L. Yariv, *Games with espionage*, Games and Economic Behavior 47 (2004). Derived here: the
formula, with its proof. -/
theorem spiedGuarantee_two_le {a b c d xs v ms w : ℝ} (h1 : 0 < (a - b) * (d - c))
    (h2 : 0 < (a - c) * (d - b)) (hxs : xs = (d - c) / (a - b - c + d))
    (hv : v = (a * d - b * c) / (a - b - c + d)) (hms : ms = xs * min a b + (1 - xs) * min c d)
    (hw : w = max (min a b) (min c d)) (π : ℝ) :
    0 < xs ∧ xs < 1 ∧ ms < v ∧ w < v ∧ ms ≤ w ∧
    (∀ x : StdSimplex ℝ (Fin 2), spiedGuarantee !![a, b; c, d] π x ≤
      max ((1 - π) * v + π * ms) w) ∧
    (∀ x : StdSimplex ℝ (Fin 2), x.weights 0 = xs →
      spiedGuarantee !![a, b; c, d] π x = (1 - π) * v + π * ms) ∧
    ∀ x : StdSimplex ℝ (Fin 2),
      (x.weights 0 = 1 ∧ min c d ≤ min a b) ∨ (x.weights 0 = 0 ∧ min a b ≤ min c d) →
        spiedGuarantee !![a, b; c, d] π x = w := by
  obtain ⟨hx0, hx1, hmsv, hwv, hmsw, hU, hX, -, -, -⟩ :=
    two_by_two (π := π) h1 h2 hxs hv hms hw
  have hw1 : ∀ x : StdSimplex ℝ (Fin 2), x.weights 0 ≤ 1 := fun x => by
    have := x.total_fin_two
    linarith [x.weights_nonneg 1]
  refine ⟨hx0, hx1, hmsv, hwv, hmsw, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [spiedGuarantee_two]
    exact hU _ (x.weights_nonneg 0) (hw1 x)
  · rw [spiedGuarantee_two, hx]
    exact hX
  · rw [spiedGuarantee_two]
    rcases hx with ⟨e, hm⟩ | ⟨e, hm⟩
    · rw [e, hw, max_eq_left hm]
      simp only [g2]
      ring_nf
    · rw [e, hw, max_eq_right hm]
      simp only [g2]
      ring_nf

/-- **In a $2 \times 2$ matrix game in which no pure row and column form a saddle point, with
$\pi^\ast = (v - w)/(v - m^\ast)$: for $\pi < \pi^\ast$ every best strategy is $x^\ast$, for
$\pi^\ast < \pi \le 1$ every best strategy is a pure row with a strictly larger minimum, and at
$\pi = \pi^\ast$ every mixture between $x^\ast$ and a pure row with minimum $w$ is a best
strategy.** Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ be a real $2 \times 2$ matrix,
the payoff that the second player, who chooses a column, pays to the first player, who chooses a
row. With probability $\pi$ the second player sees the row that was drawn before it chooses its
column, and otherwise it chooses without seeing it; the first player does not know which. The
guarantee of a mixed strategy $x$ of the first player is
$G_\pi(x) = (1 - \pi) \min_j \sum_i x_i A_{ij} + \pi \sum_i x_i \min_j A_{ij}$. Assume
$(a - b)(d - c) > 0$ and $(a - c)(d - b) > 0$, that is, that no pure row and column form a saddle
point: against each row the second player prefers a different column, and against each column the
first player prefers a different row. Write $x^\ast = (d - c)/(a - b - c + d)$ for the weight of the
first row in the first player's optimal strategy without a spy, $v = (ad - bc)/(a - b - c + d)$ for
its value, $w = \max(\min(a, b), \min(c, d))$ for what the better pure row guarantees, and
$m^\ast = x^\ast \min(a, b) + (1 - x^\ast) \min(c, d)$ for what $x^\ast$ guarantees against a spy
who sees the row with probability $1$. Let $\pi^\ast = (v - w)/(v - m^\ast)$, and call $x$ a best
strategy when $G_\pi(x) = \max\{(1 - \pi) v + \pi m^\ast, w\}$. Then:

1. if $\pi < \pi^\ast$, every best strategy puts weight $x^\ast$ on the first row;
2. if $\pi^\ast < \pi \le 1$, every best strategy is the pure first row, with
   $\min(c, d) < \min(a, b)$, or the pure second row, with $\min(a, b) < \min(c, d)$;
3. if $\pi = \pi^\ast$, every $x$ whose weight on the first row lies between $x^\ast$ and $1$ has
   $G_\pi(x) = w$ when $\min(c, d) \le \min(a, b)$, and every $x$ whose weight lies between $0$ and
   $x^\ast$ has $G_\pi(x) = w$ when $\min(a, b) \le \min(c, d)$.

Source: in substance, games in which a player may learn the other's action are the subject of E.
Solan and L. Yariv, *Games with espionage*, Games and Economic Behavior 47 (2004). Derived here: the
threshold and the three cases, with their proofs. -/
theorem spiedGuarantee_two_regimes {a b c d xs v ms w : ℝ} (h1 : 0 < (a - b) * (d - c))
    (h2 : 0 < (a - c) * (d - b)) (hxs : xs = (d - c) / (a - b - c + d))
    (hv : v = (a * d - b * c) / (a - b - c + d)) (hms : ms = xs * min a b + (1 - xs) * min c d)
    (hw : w = max (min a b) (min c d)) (π : ℝ) :
    (π < (v - w) / (v - ms) → ∀ x : StdSimplex ℝ (Fin 2),
      spiedGuarantee !![a, b; c, d] π x = max ((1 - π) * v + π * ms) w → x.weights 0 = xs) ∧
    ((v - w) / (v - ms) < π → π ≤ 1 → ∀ x : StdSimplex ℝ (Fin 2),
      spiedGuarantee !![a, b; c, d] π x = max ((1 - π) * v + π * ms) w →
        (x.weights 0 = 1 ∧ min c d < min a b) ∨ (x.weights 0 = 0 ∧ min a b < min c d)) ∧
    (π = (v - w) / (v - ms) →
      (min c d ≤ min a b → ∀ x : StdSimplex ℝ (Fin 2), xs ≤ x.weights 0 →
        spiedGuarantee !![a, b; c, d] π x = w) ∧
      (min a b ≤ min c d → ∀ x : StdSimplex ℝ (Fin 2), x.weights 0 ≤ xs →
        spiedGuarantee !![a, b; c, d] π x = w)) := by
  obtain ⟨hx0, hx1, hmsv, hwv, hmsw, -, -, hS1, hS2, hS3⟩ :=
    two_by_two (π := π) h1 h2 hxs hv hms hw
  have hw1 : ∀ x : StdSimplex ℝ (Fin 2), x.weights 0 ≤ 1 := fun x => by
    have := x.total_fin_two
    linarith [x.weights_nonneg 1]
  have hpos : 0 < v - ms := by linarith
  have iff1 : π < (v - w) / (v - ms) ↔ w < (1 - π) * v + π * ms := by
    rw [lt_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  have iff2 : (v - w) / (v - ms) < π ↔ (1 - π) * v + π * ms < w := by
    rw [div_lt_iff₀ hpos]
    constructor <;> intro h <;> linarith
  have iff3 : π = (v - w) / (v - ms) ↔ (1 - π) * v + π * ms = w := by
    rw [eq_div_iff hpos.ne']
    constructor <;> intro h <;> linarith
  refine ⟨fun hπ x hx => ?_, fun hπ h1' x hx => ?_, fun hπ => ?_⟩
  · rw [spiedGuarantee_two] at hx
    exact hS1 (iff1.1 hπ) _ (x.weights_nonneg 0) (hw1 x) hx
  · rw [spiedGuarantee_two] at hx
    exact hS2 h1' (iff2.1 hπ) _ (x.weights_nonneg 0) (hw1 x) hx
  · obtain ⟨hA, hB⟩ := hS3 (iff3.1 hπ)
    refine ⟨fun hm x hx => ?_, fun hm x hx => ?_⟩
    · rw [spiedGuarantee_two]
      exact hA hm _ hx (hw1 x)
    · rw [spiedGuarantee_two]
      exact hB hm _ (x.weights_nonneg 0) hx

end MathlibExt.GameTheory.SpiedMatrixGame

end

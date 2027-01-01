/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Geometry.Euclidean.JohnsonLindenstrauss

/-!
# Dimension reduction for finite metric data

For a tolerance $\varepsilon\ge0$, the least dimension of a fixed finite set is attained by an
admissible map (not necessarily injective), and its maximum over all sets of any feasible
cardinality is attained. The affine-span and Johnson-Lindenstrauss bounds apply to that maximum.
For $0\le\varepsilon<1$, the squared-distance criterion also yields an injective map with a
scaled bi-Lipschitz distortion bound.
-/

@[expose] public section

namespace MetricEmbedding

open scoped ENNReal

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An injective metric map has distortion at most `D` if `D ≥ 1` and a positive
scale bounds all image distances between `r` and `D * r` times the source distances.
See Linial, London and Rabinovich, *The geometry of graphs and some of its algorithmic
applications*, Combinatorica 15 (1995). -/
def distortionAtMost {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (D : ℝ) : Prop :=
  Function.Injective f ∧ 1 ≤ D ∧ ∃ r : ℝ, 0 < r ∧ ∀ x y : X,
    r * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ D * r * dist x y

/-- **Target dimensions preserving squared distances on a finite point set.**
A dimension is admissible if some map of the points into that Euclidean space changes every
squared distance by factors between $1-\varepsilon$ and $1+\varepsilon$. The map need not be
linear, and no extension to the ambient space is part of the criterion.

Source: Larsen and Nelson, [*Optimality of the Johnson–Lindenstrauss lemma*, (1), p. 1](https://arxiv.org/pdf/1609.02094v2#page=1). -/
def admissibleDimensions {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : Set ℕ :=
  {k | ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y : S,
    (1 - ε) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 ≤ ‖f x - f y‖ ^ 2 ∧
      ‖f x - f y‖ ^ 2 ≤ (1 + ε) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2}

private theorem ambient_mem {d : ℕ} (S : Finset (Space d)) {ε : ℝ} (hε : 0 ≤ ε) :
    d ∈ admissibleDimensions S ε := by
  refine ⟨Subtype.val, fun x y ↦ ?_⟩
  have h := mul_nonneg hε (sq_nonneg ‖(x : Space d) - y‖)
  constructor <;> nlinarith

/-- **Least dimension of a squared-distance embedding.**
For a finite point set, minimize over the natural dimensions admitting a map that preserves
squared distances within the tolerance. At nonnegative tolerance the set of admissible
dimensions contains the ambient dimension, so the minimum exists. The natural infimum is
totalized to zero on an empty set.

Source: Larsen and Nelson, [equation (1) and discussion of dimension bounds, pp. 1–2](https://arxiv.org/pdf/1609.02094v2#page=1). -/
noncomputable def leastDimension {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : ℕ :=
  sInf (admissibleDimensions S ε)

/-- **The least target dimension is attained.**
For $\varepsilon\ge0$, the least dimension is itself admissible: some map (an admissible map,
not necessarily injective) into that dimension preserves squared distances within factors
$1\pm\varepsilon$, and every admissible dimension is at least the least one.

Source: Larsen and Nelson, [equation (1), p. 1](https://arxiv.org/pdf/1609.02094v2#page=1),
for the distance criterion. Attainment follows here by well-ordering and the identity map. -/
theorem leastDimension_isLeast {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ}
    (hε : 0 ≤ ε) :
    IsLeast (admissibleDimensions S ε) (leastDimension S ε) := by
  exact ⟨Nat.sInf_mem ⟨d, ambient_mem S hε⟩, fun _ h ↦ Nat.sInf_le h⟩

/-- **Worst-case least target dimension at fixed cardinality.**
For a feasible size $n$ and nonnegative tolerance, take the greatest of the least dimensions
among all $n$-point subsets of the given Euclidean space. Infeasible sizes give zero.

Source: Larsen and Nelson, [p. 2, discussion preceding Conjecture 1](https://arxiv.org/pdf/1609.02094v2#page=2),
for the worst-case dimension question. Here the comparison is in the squared-distance convention. -/
noncomputable def worstDimension (n d : ℕ) (ε : ℝ) : ℕ :=
  sSup {k | ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n ∧ k = leastDimension S ε}

/-- **A worst-case point set attains the dimension bound.**
For nonnegative tolerance and feasible cardinality, some point set attains the greatest minimum
embedding dimension. The point sets form an infinite family in general, but their minimum
dimensions are natural numbers bounded by the ambient dimension.

Source: Larsen and Nelson, [p. 2, discussion preceding Conjecture 1](https://arxiv.org/pdf/1609.02094v2#page=2),
for the worst-case question. The attainment argument is proved here. -/
theorem worstDimension_isGreatest {n d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (feasible : ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n) :
    IsGreatest {k | ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n ∧ k = leastDimension S ε}
      (worstDimension n d ε) := by
  obtain ⟨S, hs⟩ := feasible
  have bound : BddAbove {k | ∃ S : Finset (Space d), S.card = n ∧ k = leastDimension S ε} := by
    refine ⟨d, ?_⟩
    rintro k ⟨T, _, rfl⟩; exact (leastDimension_isLeast T hε).2 (ambient_mem T hε)
  exact ⟨Nat.sSup_mem ⟨_, S, hs, rfl⟩ bound, fun _ hk ↦ le_csSup bound hk⟩

/-- **Metric distortion and Euclidean dimension reduction.** The optimal distortion
`c_Y(X)` is the infimum of the admissible distortions of maps from `X` to `Y`.
It takes values in the extended nonnegative reals, with value `∞` when no such map exists.
For every finite set `S ⊆ ℝ^d` and `0 < ε < 1`, `m d S ε` is the least target dimension
admitting a map that preserves every squared Euclidean distance within factors `1 ± ε`.
For each feasible cardinality `n`, `M n d ε` is the maximum of these least dimensions over
all sets of cardinality `n`. Feasibility explicitly excludes an empty family of sets,
as can occur when `d = 0`; empty sets and target dimension zero are otherwise allowed.

Sources: William B. Johnson and Joram Lindenstrauss, *Extensions of Lipschitz mappings
into a Hilbert space*, Contemp. Math. 26 (1984); Kasper Green Larsen and Jelani Nelson,
*Optimality of the Johnson-Lindenstrauss Lemma*, FOCS (2017), arXiv:1609.02094;
Nathan Linial, Eran London and Yuri Rabinovich, *The geometry of graphs and some of its
algorithmic applications*, Combinatorica 15 (1995). -/
noncomputable def distortionAndDimensionReduction (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    { c : ℝ≥0∞ // c = sInf { δ : ℝ≥0∞ |
        ∃ (D : ℝ) (f : X → Y), distortionAtMost f D ∧ δ = ENNReal.ofReal D } } ×
    Σ m : (∀ d : ℕ, Finset (EuclideanSpace ℝ (Fin d)) → ℝ → ℕ),
    { M : ℕ → ℕ → ℝ → ℕ //
        (∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
            (_hεpos : 0 < ε) (_hεlt : ε < 1),
          IsLeast { k : ℕ | ∃ f : S → EuclideanSpace ℝ (Fin k),
            ∀ x y : S,
              (1 - ε) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 ≤ ‖f x - f y‖ ^ 2 ∧
                ‖f x - f y‖ ^ 2 ≤
                  (1 + ε) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 }
            (m d S ε)) ∧
        ∀ (n d : ℕ) (ε : ℝ)
            (_hfeasible : ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n)
            (_hεpos : 0 < ε) (_hεlt : ε < 1),
          IsGreatest { k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
            S.card = n ∧ k = m d S ε } (M n d ε) } :=
  ⟨⟨_, rfl⟩, ⟨fun _ S ε ↦ leastDimension S ε, ⟨worstDimension,
    (fun _ S _ hε _ ↦ leastDimension_isLeast S hε.le),
    (fun _ _ _ feasible hε _ ↦ worstDimension_isGreatest hε.le feasible)⟩⟩⟩

/-- **Exact affine compression bounds the least target dimension.**
For nonnegative tolerance, the least admissible target dimension is at most the smaller of
the ambient dimension and the number of points minus one (truncated at zero). Translation
by one point puts the differences in a subspace of rank at most $|S|-1$; orthonormal
coordinates there preserve distances exactly.

Source: Larsen and Nelson, [p. 2, paragraph after Theorem 2](https://arxiv.org/pdf/1609.02094v2#page=2),
for the identity and linear-span bounds. Translating first gives the affine improvement here. -/
theorem leastDimension_le_affine {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ}
    (hε : 0 ≤ ε) : leastDimension S ε ≤ min d (S.card - 1) := by
  classical
  refine le_min ((leastDimension_isLeast S hε).2 (ambient_mem S hε)) ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · apply (leastDimension_isLeast _ hε).2
    exact ⟨fun _ ↦ 0, fun x ↦ False.elim (Finset.notMem_empty _ x.2)⟩
  let W := vectorSpan ℝ (S : Set (Space d))
  let shifted (x : S) : W := ⟨x.val - a, vsub_mem_vectorSpan ℝ x.property ha⟩
  let e := (stdOrthonormalBasis ℝ W).repr
  have bound : Module.finrank ℝ W ≤ S.card - 1 := by
    have h := Finset.card_pos.mpr (show S.Nonempty from ⟨a, ha⟩)
    have eS : S.image id = S := Finset.image_id
    have hr := finrank_vectorSpan_image_finset_le ℝ id S (n := S.card - 1) (by omega)
    rw [eS] at hr; exact hr
  apply le_trans _ bound
  apply (leastDimension_isLeast S hε).2
  refine ⟨fun x ↦ e (shifted x), fun x y ↦ ?_⟩
  have eq : ‖e (shifted x) - e (shifted y)‖ = ‖x.val - y.val‖ := by
    rw [← map_sub, e.norm_map]
    change ‖(x.val - a) - (y.val - a)‖ = _
    rw [sub_sub_sub_cancel_right]
  rw [eq]
  have h := mul_nonneg hε (sq_nonneg ‖x.val - y.val‖)
  constructor <;> nlinarith

/-- **Worst-case upper bounds for Euclidean dimension reduction.**
There is an absolute $C>0$ such that for feasible $n\ge 2$ and $0<\varepsilon<1$, the worst
least dimension for squared distances is at most $\min(d,n-1,k)$ whenever the integer $k$
is strictly greater than $C\varepsilon^{-2}\log n$. The maximum is attained by a point set;
the squared-distance guarantee follows by using a smaller tolerance in the norm bound.

Source: Larsen and Nelson, [p. 2, discussion following Theorem 2](https://arxiv.org/pdf/1609.02094v2#page=2),
for the asymptotic upper bound with $n$ and $d$. The integer threshold and translated
$n-1$ bound in this statement are derived here. -/
theorem worstDimension_le_johnsonLindenstrauss : ∃ C : ℝ, 0 < C ∧
    ∀ {n d : ℕ} {ε : ℝ}, 2 ≤ n → 0 < ε → ε < 1 →
      (∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n) → ∀ k : ℕ,
      C * ε⁻¹ ^ 2 * Real.log n < k → worstDimension n d ε ≤ min (min d (n - 1)) k := by
  obtain ⟨C, hC, jl⟩ :=
    MathlibExt.Geometry.Euclidean.JohnsonLindenstraussWanted.johnson_lindenstrauss
  refine ⟨9 * C, by positivity, ?_⟩
  intro n d ε hn hε hε1 feasible k hk
  obtain ⟨S, hS, hmax⟩ := (worstDimension_isGreatest hε.le feasible).1
  rw [hmax]
  refine le_min (hS ▸ leastDimension_le_affine S hε.le) ?_
  have hk' : C * (ε / 3)⁻¹ ^ 2 * Real.log n < k := by
    convert hk using 1; ring
  obtain ⟨f, hf⟩ := jl (ε / 3) (by positivity) d n hn S hS k hk'
  apply (leastDimension_isLeast S hε.le).2
  refine ⟨fun x ↦ f x.val, fun x y ↦ ?_⟩
  obtain ⟨lo, hi⟩ := hf x.val x.2 y.val y.2
  let r := ‖x.val - y.val‖
  have h0 : 0 ≤ (1 - ε / 3) * r := mul_nonneg (by linarith) (norm_nonneg _)
  have l := pow_le_pow_left₀ h0 lo 2
  have u := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [mul_pow] at l u
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (sq_nonneg _)) l
  · have hz := mul_nonneg hε.le (sub_nonneg.mpr hε1.le)
    exact le_trans u (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

/-- **Squared-distance preservation gives a bi-Lipschitz distortion bound.**
For $0\le\varepsilon<1$, a map preserving squared distances within factors $1\pm\varepsilon$
is injective and has distortion at most $\sqrt{1+\varepsilon}/\sqrt{1-\varepsilon}$ at
scale $\sqrt{1-\varepsilon}$. This compares the two conventions without identifying them.

Source: Larsen and Nelson, [equation (1), p. 1](https://arxiv.org/pdf/1609.02094v2#page=1),
for the squared-distance criterion. The scale and ratio follow here by taking square roots. -/
theorem distortionAtMost_of_squared {d k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hε : 0 ≤ ε) (hlt : ε < 1) (f : S → EuclideanSpace ℝ (Fin k))
    (hf : ∀ x y : S, (1 - ε) * ‖x.val - y.val‖ ^ 2 ≤ ‖f x - f y‖ ^ 2 ∧
      ‖f x - f y‖ ^ 2 ≤ (1 + ε) * ‖x.val - y.val‖ ^ 2) :
    distortionAtMost f (Real.sqrt (1 + ε) / Real.sqrt (1 - ε)) := by
  have pos := Real.sqrt_pos.2 (sub_pos.mpr hlt)
  have bounds (x y : S) : Real.sqrt (1 - ε) * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.sqrt (1 + ε) * dist x y := by
    obtain ⟨lo, hi⟩ := hf x y
    have l := Real.sqrt_le_sqrt lo
    have u := Real.sqrt_le_sqrt hi
    change _ * ‖x.val - y.val‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ _ * ‖x.val - y.val‖
    rw [Real.sqrt_mul (sub_nonneg.mpr hlt.le), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at l
    rw [Real.sqrt_mul (by linarith : 0 ≤ 1 + ε), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at u
    exact ⟨l, u⟩
  refine ⟨?_, (one_le_div pos).2 (Real.sqrt_le_sqrt (by linarith)), _, pos, fun x y ↦ ?_⟩
  · intro x y heq
    by_contra hne
    have hh := (bounds x y).1
    rw [heq, dist_self] at hh
    exact (not_le_of_gt (mul_pos pos (dist_pos.mpr hne))) hh
  · rw [div_mul_cancel₀ _ pos.ne']
    exact bounds x y

/-- **Zero target dimension is possible exactly for at most one point.**
For $0\le\varepsilon<1$, the least target dimension is zero if and only if the point set has
at most one member. A map into the zero-dimensional space cannot separate two distinct points.

Source: Larsen and Nelson, [equation (1), p. 1](https://arxiv.org/pdf/1609.02094v2#page=1),
for the squared-distance inequalities. This zero-dimensional case is derived here. -/
theorem leastDimension_eq_zero_iff {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ}
    (hε : 0 ≤ ε) (hlt : ε < 1) : leastDimension S ε = 0 ↔ S.card ≤ 1 := by
  constructor
  · intro h
    have mem := (leastDimension_isLeast S hε).1
    rw [h] at mem
    obtain ⟨f, hf⟩ := mem
    have inj := (distortionAtMost_of_squared hε hlt f hf).1
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact congrArg Subtype.val (inj (Subsingleton.elim (f ⟨x, hx⟩) (f ⟨y, hy⟩)))
  · intro small
    have := leastDimension_le_affine S hε
    omega

end MetricEmbedding

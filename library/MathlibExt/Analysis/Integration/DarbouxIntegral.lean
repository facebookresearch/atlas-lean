/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Integration.RiemannCommonRefinement
public import MathlibExt.Analysis.Integration.RiemannSumRefinement
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Darboux sums and the Riemann integral

For `f : ℝ → ℝ` and a partition `a = x₀ < x₁ < ⋯ < xₙ = b` of `[a, b]`, the lower and upper
Darboux sums are `∑ mᵢ (xᵢ - xᵢ₋₁)` and `∑ Mᵢ (xᵢ - xᵢ₋₁)`, where `mᵢ` and `Mᵢ` are the infimum
and supremum of `f` on `[xᵢ₋₁, xᵢ]`. The lower Darboux integral is the supremum of the lower sums
over all partitions and the upper Darboux integral the infimum of the upper sums. A bounded function
with equal integrals on `a < b` is Riemann integrable, and `riemannIntegral f a b` is their common
value. For `b < a`, this implementation gives zero, not a signed reverse integral.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, pp. 2–7, where
the Darboux sums and integrals are called lower and upper Riemann sums and integrals. See also Jiří
Lebl, *Basic Analysis I*, v6.3, §5.1.

The partitions are the `Partition a b` of `RiemannPartition.lean`; the refinement estimate reuses
the tagged-refinement data of `RiemannSumRefinement.lean` and the common refinement of
`RiemannCommonRefinement.lean`.

Mathlib's `BoxIntegral` treats Riemann integrability on boxes through tagged prepartitions and
integration filters; it has no lower or upper Darboux sums or integrals.

## Main definitions

* `lowerDarbouxSum f P`, `upperDarbouxSum f P`: the Darboux sums of `f` for a partition `P`.
* `lowerDarbouxIntegral f a b`, `upperDarbouxIntegral f a b`: the lower and upper Darboux
  integrals.
* `RiemannIntegrable f a b`: `f` is bounded on `[a, b]` and its lower and upper Darboux integrals
  agree.
* `riemannIntegral f a b`: the Riemann integral, the upper Darboux integral.

## Main results

* `lowerDarbouxSum_le_upperDarbouxSum_of_bounds`: `m (b - a) ≤ L(P, f) ≤ U(P, f) ≤ M (b - a)`.
* `lowerDarbouxSum_le_and_upperDarbouxSum_le_of_isRefinement`: for `f` bounded on `[a, b]`,
  refining a partition raises the lower sum and lowers the upper sum.
* `lowerDarbouxSum_le_upperDarbouxSum`: for `f` bounded on `[a, b]`, every lower sum is at most
  every upper sum.
* `lowerDarbouxIntegral_le_upperDarbouxIntegral_of_bounds`: for `a < b`,
  `m (b - a) ≤ lower integral ≤ upper integral ≤ M (b - a)`.
* `riemannIntegral_mem_Icc_of_bounds`: for `a < b` and integrable `f`,
  `m (b - a) ≤ ∫ₐᵇ f ≤ M (b - a)`.
* `riemannIntegrable_of_forall_exists_sub_lt`: the `ε`-criterion for Riemann integrability.
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.Integration

variable {a b : ℝ}

/-- **Lower Darboux sum.** Let $f : \mathbb{R} \to \mathbb{R}$ and let $P$ be a partition
$a = x_0 < x_1 < \dots < x_n = b$ of $[a, b]$. For $i = 1, \dots, n$ let
$m_i = \inf \{ f(x) : x_{i-1} \le x \le x_i \}$. The lower Darboux sum of $f$ for $P$ is

$$L(P, f) = \sum_{i=1}^{n} m_i \, (x_i - x_{i-1}).$$

Lebl defines it for $f$ bounded on $[a, b]$; here it is defined for every $f$, with the
convention that the infimum of a set of reals that is not bounded below is $0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, Definition 1.3,
p. 2. See also Jiří Lebl, *Basic Analysis I*, v6.3, Definition 5.1.1, §5.1, p. 181. -/
noncomputable def lowerDarbouxSum (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ i : Fin P.n, sInf (f '' Icc (P.points i.castSucc) (P.points i.succ)) *
    (P.points i.succ - P.points i.castSucc)

/-- **Upper Darboux sum.** Let $f : \mathbb{R} \to \mathbb{R}$ and let $P$ be a partition
$a = x_0 < x_1 < \dots < x_n = b$ of $[a, b]$. For $i = 1, \dots, n$ let
$M_i = \sup \{ f(x) : x_{i-1} \le x \le x_i \}$. The upper Darboux sum of $f$ for $P$ is

$$U(P, f) = \sum_{i=1}^{n} M_i \, (x_i - x_{i-1}).$$

Lebl defines it for $f$ bounded on $[a, b]$; here it is defined for every $f$, with the
convention that the supremum of a set of reals that is not bounded above is $0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, Definition 1.3,
p. 2. See also Jiří Lebl, *Basic Analysis I*, v6.3, Definition 5.1.1, §5.1, p. 181. -/
noncomputable def upperDarbouxSum (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ i : Fin P.n, sSup (f '' Icc (P.points i.castSucc) (P.points i.succ)) *
    (P.points i.succ - P.points i.castSucc)

/-- **Lower Darboux integral.** For $f : \mathbb{R} \to \mathbb{R}$ and real numbers $a, b$, the
lower Darboux integral of $f$ on $[a, b]$ is the supremum of the lower Darboux sums $L(P, f)$
over all partitions $P$ of $[a, b]$.

Lebl defines it for $f$ bounded on $[a, b]$ and $a < b$; here it is defined for all $f$, $a$,
$b$, with the convention that the supremum of a family of reals that is empty or not bounded
above is $0$ (there is no partition of $[a, b]$ when $b < a$).

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, Definition 1.7,
p. 4. See also Jiří Lebl, *Basic Analysis I*, v6.3, Definition 5.1.3, §5.1, p. 182. -/
noncomputable def lowerDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ⨆ P : Partition a b, lowerDarbouxSum f P

/-- **Upper Darboux integral.** For $f : \mathbb{R} \to \mathbb{R}$ and real numbers $a, b$, the
upper Darboux integral of $f$ on $[a, b]$ is the infimum of the upper Darboux sums $U(P, f)$
over all partitions $P$ of $[a, b]$.

Lebl defines it for $f$ bounded on $[a, b]$ and $a < b$; here it is defined for all $f$, $a$,
$b$, with the convention that the infimum of a family of reals that is empty or not bounded
below is $0$ (there is no partition of $[a, b]$ when $b < a$).

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, Definition 1.7,
p. 4. See also Jiří Lebl, *Basic Analysis I*, v6.3, Definition 5.1.3, §5.1, p. 182. -/
noncomputable def upperDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ⨅ P : Partition a b, upperDarbouxSum f P

/-- **Riemann integrable function.** A function $f : \mathbb{R} \to \mathbb{R}$ is Riemann
integrable on $[a, b]$ when it is bounded on $[a, b]$ (bounded below and bounded above there) and
its lower Darboux integral on $[a, b]$ equals its upper Darboux integral on $[a, b]$.

Only the values of $f$ on $[a, b]$ matter. Lebl takes $a < b$; the definition here applies
to all real $a, b$, with the conventions of the lower and upper Darboux integrals (in particular,
when $b < a$ there is no partition of $[a, b]$ and both integrals are $0$).

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, Definition 1.9,
p. 5. See also Jiří Lebl, *Basic Analysis I*, v6.3, Definition 5.1.9 and §5.1.3, pp. 185 and 188. -/
def RiemannIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  BddBelow (f '' Icc a b) ∧ BddAbove (f '' Icc a b) ∧
    lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b

/-- **Riemann integral.** For $f : \mathbb{R} \to \mathbb{R}$ and real numbers $a, b$, the Riemann
integral $\int_a^b f$ is defined here as the upper Darboux integral of $f$ on $[a, b]$. When $f$
is Riemann integrable on $[a, b]$ this is the common value of the lower and upper Darboux
integrals, which is how Lebl defines the integral; for other $f$ it is still defined, as
the upper Darboux integral. When $b < a$ there is no partition of $[a, b]$ and the value is $0$:
Lebl's convention (§5.1.3, p. 188) gives $\int_a^b f=-\int_b^a f$ when $b<a$ and $f$ is
Riemann integrable on $[b,a]$. That convention is not used here.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, Definition 1.9,
p. 5. See also Jiří Lebl, *Basic Analysis I*, v6.3, Definition 5.1.9, §5.1, p. 185. -/
noncomputable def riemannIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  upperDarbouxIntegral f a b

/-! ### Darboux sums -/

/-- Each closed subinterval of a partition of `[a, b]` lies in `[a, b]`. -/
private lemma Partition.Icc_subset (P : Partition a b) (i : Fin P.n) :
    Icc (P.points i.castSucc) (P.points i.succ) ⊆ Icc a b := by
  apply Icc_subset_Icc
  · exact P.first.symm.le.trans (P.ordered.monotone (Fin.zero_le _))
  · exact (P.ordered.monotone (Fin.le_last _)).trans P.last.le

private lemma Partition.image_nonempty (f : ℝ → ℝ) (P : Partition a b) (i : Fin P.n) :
    (f '' Icc (P.points i.castSucc) (P.points i.succ)).Nonempty :=
  (nonempty_Icc.mpr (P.ordered.monotone (Fin.castSucc_le_succ i))).image f

/-- **Bounds on Darboux sums.** Let $f : \mathbb{R} \to \mathbb{R}$ and $m, M \in \mathbb{R}$ with
$m \le f(x) \le M$ for all $x \in [a, b]$. Then for every partition $P$ of $[a, b]$,

$$m (b - a) \le L(P, f) \le U(P, f) \le M (b - a).$$

Source: Lebl, Basic Analysis I, v6.3, Proposition 5.1.2, §5.1, p. 182. -/
theorem lowerDarbouxSum_le_upperDarbouxSum_of_bounds {f : ℝ → ℝ} {m M : ℝ}
    (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M) (P : Partition a b) :
    m * (b - a) ≤ lowerDarbouxSum f P ∧ lowerDarbouxSum f P ≤ upperDarbouxSum f P ∧
      upperDarbouxSum f P ≤ M * (b - a) := by
  have hbb : ∀ i : Fin P.n, BddBelow (f '' Icc (P.points i.castSucc) (P.points i.succ)) :=
    fun i => ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact hm x (P.Icc_subset i hx)⟩
  have hba : ∀ i : Fin P.n, BddAbove (f '' Icc (P.points i.castSucc) (P.points i.succ)) :=
    fun i => ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x (P.Icc_subset i hx)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← P.sum_sub_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (P.succ_sub_castSucc_nonneg i)
    refine le_csInf (P.image_nonempty f i) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hm x (P.Icc_subset i hx)
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (P.succ_sub_castSucc_nonneg i)
    exact csInf_le_csSup (P.image_nonempty f i) (hbb i) (hba i)
  · rw [← P.sum_sub_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (P.succ_sub_castSucc_nonneg i)
    refine csSup_le (P.image_nonempty f i) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hM x (P.Icc_subset i hx)

/-- A partition with each tag at the left endpoint of its subinterval. -/
private noncomputable def Partition.leftTagged (P : Partition a b) : TaggedPartition a b where
  toPartition := P
  tags i := P.points i.castSucc
  tag_mem i := ⟨le_rfl, P.ordered.monotone (Fin.castSucc_le_succ i)⟩

/-- A sum over the subintervals of `T` regrouped over the subintervals of `T'`, given
tagged-refinement data. -/
private lemma sum_mul_eq_sum_assign (T T' : TaggedPartition a b) (d : T.IsTaggedRefinement T')
    (c : Fin T.n → ℝ) :
    ∑ k : Fin T.n, c k * (T.points k.succ - T.points k.castSucc) =
      ∑ j : Fin T'.n, c (d.assign j) * (T'.points j.succ - T'.points j.castSucc) := by
  conv_lhs => arg 2; ext k; rw [← d.telescope k, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := d.assign) (fun i _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

/-- The Darboux sums move monotonically along tagged-refinement data. -/
private lemma darbouxSum_mono_of_isTaggedRefinement {f : ℝ → ℝ}
    (hbb : BddBelow (f '' Icc a b)) (hba : BddAbove (f '' Icc a b))
    (T T' : TaggedPartition a b) (d : T.IsTaggedRefinement T') :
    lowerDarbouxSum f T.toPartition ≤ lowerDarbouxSum f T'.toPartition ∧
      upperDarbouxSum f T'.toPartition ≤ upperDarbouxSum f T.toPartition := by
  have hsub : ∀ j : Fin T'.n,
      f '' Icc (T'.points j.castSucc) (T'.points j.succ) ⊆
        f '' Icc (T.points (d.assign j).castSucc) (T.points (d.assign j).succ) :=
    fun j => image_mono (Icc_subset_Icc (d.contained_left j) (d.contained_right j))
  constructor
  · unfold lowerDarbouxSum
    rw [sum_mul_eq_sum_assign T T' d]
    refine Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ?_ (T'.toPartition.succ_sub_castSucc_nonneg j)
    exact csInf_le_csInf (hbb.mono (image_mono (T.toPartition.Icc_subset _)))
      (T'.toPartition.image_nonempty f j) (hsub j)
  · unfold upperDarbouxSum
    rw [sum_mul_eq_sum_assign T T' d]
    refine Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ?_ (T'.toPartition.succ_sub_castSucc_nonneg j)
    exact csSup_le_csSup (hba.mono (image_mono (T.toPartition.Icc_subset _)))
      (T'.toPartition.image_nonempty f j) (hsub j)

/-- **Darboux sums under refinement.** Let $f : \mathbb{R} \to \mathbb{R}$ be bounded on
$[a, b]$, let $P$ be a partition of $[a, b]$ and let $\tilde P$ be a refinement of $P$, that is, a
partition of $[a, b]$ containing every point of $P$. Then

$$L(P, f) \le L(\tilde P, f) \quad\text{and}\quad U(\tilde P, f) \le U(P, f).$$

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, 1.5, p. 3. See
also Jiří Lebl, *Basic Analysis I*, v6.3, Proposition 5.1.7, §5.1, p. 183. -/
theorem lowerDarbouxSum_le_and_upperDarbouxSum_le_of_isRefinement {f : ℝ → ℝ}
    (hbb : BddBelow (f '' Icc a b)) (hba : BddAbove (f '' Icc a b)) {P P' : Partition a b}
    (href : P'.IsRefinement P) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f P' ∧ upperDarbouxSum f P' ≤ upperDarbouxSum f P := by
  obtain ⟨d⟩ := P.leftTagged.nonempty_isTaggedRefinement_of_isRefinement P'.leftTagged href
  exact darbouxSum_mono_of_isTaggedRefinement hbb hba P.leftTagged P'.leftTagged d

/-- **Lower Darboux sums are at most upper Darboux sums.** Let $f : \mathbb{R} \to \mathbb{R}$ be
bounded on $[a, b]$. Then for any two partitions $P_1$ and $P_2$ of $[a, b]$,
$L(P_1, f) \le U(P_2, f)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, 1.6, p. 4. See
also Jiří Lebl, *Basic Analysis I*, v6.3, proof of Proposition 5.1.8, §5.1, pp. 184–185. -/
theorem lowerDarbouxSum_le_upperDarbouxSum {f : ℝ → ℝ}
    (hbb : BddBelow (f '' Icc a b)) (hba : BddAbove (f '' Icc a b)) (P₁ P₂ : Partition a b) :
    lowerDarbouxSum f P₁ ≤ upperDarbouxSum f P₂ := by
  obtain ⟨T, ⟨d₁⟩, ⟨d₂⟩⟩ := P₁.leftTagged.exists_commonRefinement P₂.leftTagged
  obtain ⟨m, hm⟩ := hbb
  obtain ⟨M, hM⟩ := hba
  have h1 := (darbouxSum_mono_of_isTaggedRefinement ⟨m, hm⟩ ⟨M, hM⟩ _ _ d₁).1
  have h2 := (darbouxSum_mono_of_isTaggedRefinement ⟨m, hm⟩ ⟨M, hM⟩ _ _ d₂).2
  have h3 := (lowerDarbouxSum_le_upperDarbouxSum_of_bounds
    (fun x hx => hm ⟨x, hx, rfl⟩) (fun x hx => hM ⟨x, hx, rfl⟩) T.toPartition).2.1
  exact h1.trans (h3.trans h2)

/-! ### Darboux integrals -/

/-- The partition `{a, b}` of `[a, b]` when `a < b`. -/
private def Partition.trivial (hab : a < b) : Partition a b where
  n := 1
  points := ![a, b]
  ordered := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simpa using hab
  first := rfl
  last := rfl

private lemma lower_upper_aux {f : ℝ → ℝ} {m M : ℝ}
    (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M) :
    BddAbove (range fun P : Partition a b => lowerDarbouxSum f P) ∧
      BddBelow (range fun P : Partition a b => upperDarbouxSum f P) := by
  constructor
  · refine ⟨M * (b - a), ?_⟩
    rintro _ ⟨P, rfl⟩
    have h := lowerDarbouxSum_le_upperDarbouxSum_of_bounds hm hM P
    exact h.2.1.trans h.2.2
  · refine ⟨m * (b - a), ?_⟩
    rintro _ ⟨P, rfl⟩
    have h := lowerDarbouxSum_le_upperDarbouxSum_of_bounds hm hM P
    exact h.1.trans h.2.1

private lemma lowerDarbouxIntegral_le_upperDarbouxIntegral_of_nonempty {f : ℝ → ℝ} {m M : ℝ}
    [Nonempty (Partition a b)]
    (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M) :
    lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b :=
  ciSup_le fun P => le_ciInf fun Q =>
    lowerDarbouxSum_le_upperDarbouxSum ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact hm x hx⟩
      ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩ P Q

/-- **Bounds on the lower and upper Darboux integrals.** Let $a < b$, let
$f : \mathbb{R} \to \mathbb{R}$ and let $m, M \in \mathbb{R}$ with $m \le f(x) \le M$ for all
$x \in [a, b]$. Then

$$m (b - a) \le \underline{\int_a^b} f \le \overline{\int_a^b} f \le M (b - a),$$

where $\underline{\int_a^b} f$ and $\overline{\int_a^b} f$ are the lower and upper Darboux
integrals of $f$ on $[a, b]$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Section 1A, 1.8, p. 5, and
1.13, p. 7. See also Jiří Lebl, *Basic Analysis I*, v6.3, Proposition 5.1.8, §5.1, p. 184. -/
theorem lowerDarbouxIntegral_le_upperDarbouxIntegral_of_bounds {f : ℝ → ℝ} {m M : ℝ}
    (hab : a < b) (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M) :
    m * (b - a) ≤ lowerDarbouxIntegral f a b ∧
      lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b ∧
      upperDarbouxIntegral f a b ≤ M * (b - a) := by
  have : Nonempty (Partition a b) := ⟨Partition.trivial hab⟩
  obtain ⟨hA, hB⟩ := lower_upper_aux hm hM
  have h0 := lowerDarbouxSum_le_upperDarbouxSum_of_bounds hm hM (Partition.trivial hab)
  refine ⟨?_, lowerDarbouxIntegral_le_upperDarbouxIntegral_of_nonempty hm hM, ?_⟩
  · exact le_ciSup_of_le hA (Partition.trivial hab) h0.1
  · exact ciInf_le_of_le hB (Partition.trivial hab) h0.2.2

/-- **Bounds on the Riemann integral.** Let $a < b$, let $f : \mathbb{R} \to \mathbb{R}$ be
Riemann integrable on $[a, b]$, and let $m, M \in \mathbb{R}$ with $m \le f(x) \le M$ for all
$x \in [a, b]$. Then

$$m (b - a) \le \int_a^b f \le M (b - a).$$

Source: Lebl, Basic Analysis I, v6.3, Proposition 5.1.10, §5.1, p. 185. -/
theorem riemannIntegral_mem_Icc_of_bounds {f : ℝ → ℝ} {m M : ℝ} (hab : a < b)
    (hf : RiemannIntegrable f a b) (hm : ∀ x ∈ Icc a b, m ≤ f x)
    (hM : ∀ x ∈ Icc a b, f x ≤ M) :
    m * (b - a) ≤ riemannIntegral f a b ∧ riemannIntegral f a b ≤ M * (b - a) := by
  obtain ⟨h1, -, h3⟩ := lowerDarbouxIntegral_le_upperDarbouxIntegral_of_bounds hab hm hM
  refine ⟨?_, h3⟩
  rw [riemannIntegral, ← hf.2.2]
  exact h1

/-- **A criterion for Riemann integrability.** Let $f : \mathbb{R} \to \mathbb{R}$ be bounded on
$[a, b]$. Suppose that for every $\varepsilon > 0$ there is a partition $P$ of $[a, b]$ with
$U(P, f) - L(P, f) < \varepsilon$, where $U(P, f)$ and $L(P, f)$ are the upper and lower Darboux
sums for $P$. Then $f$ is Riemann integrable on $[a, b]$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Exercises 1A, Exercise 3,
p. 7 (one direction of the equivalence stated there). See also Jiří Lebl, *Basic Analysis I*, v6.3,
Proposition 5.1.13, §5.1, p. 187. -/
theorem riemannIntegrable_of_forall_exists_sub_lt {f : ℝ → ℝ}
    (hbb : BddBelow (f '' Icc a b)) (hba : BddAbove (f '' Icc a b))
    (h : ∀ ε > 0, ∃ P : Partition a b, upperDarbouxSum f P - lowerDarbouxSum f P < ε) :
    RiemannIntegrable f a b := by
  obtain ⟨m, hm⟩ := hbb
  obtain ⟨M, hM⟩ := hba
  have hm' : ∀ x ∈ Icc a b, m ≤ f x := fun x hx => hm ⟨x, hx, rfl⟩
  have hM' : ∀ x ∈ Icc a b, f x ≤ M := fun x hx => hM ⟨x, hx, rfl⟩
  refine ⟨⟨m, hm⟩, ⟨M, hM⟩, ?_⟩
  obtain ⟨P₀, -⟩ := h 1 one_pos
  have : Nonempty (Partition a b) := ⟨P₀⟩
  obtain ⟨hA, hB⟩ := lower_upper_aux hm' hM'
  have hle := lowerDarbouxIntegral_le_upperDarbouxIntegral_of_nonempty hm' hM'
  refine le_antisymm hle (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨P, hP⟩ := h ε hε
  have hL : lowerDarbouxSum f P ≤ lowerDarbouxIntegral f a b := le_ciSup hA P
  have hU : upperDarbouxIntegral f a b ≤ upperDarbouxSum f P := ciInf_le hB P
  linarith

end MathlibExt.Analysis.Integration

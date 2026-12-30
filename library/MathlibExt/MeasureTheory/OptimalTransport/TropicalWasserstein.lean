/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import MathlibExt.Probability.Statistics.EmpiricalMallows
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Projection and embedding tropical Wasserstein distances

For $n \in \mathbb{N}$, the *tropical projective torus* $\mathbb{R}^n/\mathbb{R}\mathbf{1}$ is the
quotient of $\mathbb{R}^n$ that identifies $x$ with $x + a\mathbf{1}$ for every $a \in \mathbb{R}$,
and its *tropical metric* is $d_{\mathrm{tr}}(x, y) = \max_i (x_i - y_i) - \min_i (x_i - y_i)$. A
*tropical matrix* $M \in \overline{\mathbb{R}}^{m \times n}$ has entries in
$\overline{\mathbb{R}} = \mathbb{R} \cup \{-\infty\}$ and a real entry in every row. It sends
$x \in \mathbb{R}^n$ to $Mx$, with $(Mx)_i = \max_j (M_{ij} + x_j)$, and so gives a map
$\mathbb{R}^n/\mathbb{R}\mathbf{1} \to \mathbb{R}^m/\mathbb{R}\mathbf{1}$. A *simple projection*
is a tropical matrix with $m < n$ and no two real entries in the same column. For probability
measures $\mu$ on $\mathbb{R}^m/\mathbb{R}\mathbf{1}$ and $\nu$ on
$\mathbb{R}^n/\mathbb{R}\mathbf{1}$, the projection distance is
$W^-_p(\mu, \nu) = \inf_M W_p(\mu, M_*\nu)$ and the embedding distance is
$W^+_p(\mu, \nu) = \inf \{W_p(\alpha, \nu) : M_*\alpha = \mu\}$, both infima running over
the simple projections $M$, where $M_*$ is the push-forward by the map of $M$ and $W_p$ is the
$p$-Wasserstein distance of $d_{\mathrm{tr}}$.

## Main definitions

* `TropicalTorus n`: the tropical projective torus $\mathbb{R}^n/\mathbb{R}\mathbf{1}$, with the
  tropical norm `TropicalTorus.tropicalAddGroupNorm` and the Borel σ-algebra of its metric;
* `TropicalMatrix m n`, `TropicalMatrix.mulVec`, `TropicalMatrix.toTorus`,
  `TropicalMatrix.IsSimpleProjection`;
* `TropicalMatrix.fibreCell`, `TropicalMatrix.IsMaximalFibreCell`: the cells of a fibre
  $M^{-1}(y)$ and its maximal cells;
* `projectionWasserstein`, `embeddingWasserstein`: $W^-_p$ and $W^+_p$.

## Main result

* `projection_embedding_tropicalWasserstein`: the maps of tropical matrices do not increase
  $d_{\mathrm{tr}}$, and for $p \ge 0$ they do not increase $W_p$ and preserve the finiteness of
  $p$-th moments; for $1 \le m < n$, the simple projections are exactly the tropical matrices for
  which, over each point, all maximal cells of the fibre are $(n - m)$-dimensional;
  $W^-_p = W^+_p$ for $p > 0$, with a finite value when $m < n$, $p \ge 1$ and both measures have
  finite $p$-th moments; under these conditions the common value is $1$-Lipschitz and its values
  at the empirical measures of two i.i.d. samples converge almost surely to its value at the two
  laws; and, for $p > 0$, $W^-_p(\mu, \nu) = 0$ whenever $\mu = M_*\nu$ for a simple projection
  $M$.

## Implementation notes

* Entries of a tropical matrix lie in `WithBot ℝ`, with `⊥` for $-\infty$.
* Talbut et al. define the cells $C_y^S$ of a fibre $F_y = M^{-1}(y)$ only for the types $S$ of
  points, as $X_S \cap B_y^S$ with $X_S$ the type cell, and show in the proof of their Lemma 13
  that $X_S \cap B_y^S = X_S \cap F_y$. Here `fibreCell y S` is $X_S \cap F_y$ for every tuple $S$,
  and maximal cells are taken among the tuples that cover $\{1, \dots, m\}$, as the types of points
  do.
* Finite $p$-th moments are taken about the class of the zero vector.
* The bodies of the definitions are not visible to importing modules. Each definition has public,
  undocumented rewriting lemmas instead, such as `TropicalTorus.mk_surjective`,
  `TropicalTorus.mk_eq_mk_iff`, `TropicalTorus.norm_mk`, `TropicalMatrix.coe_mulVec`,
  `TropicalMatrix.toTorus_mk`, `TropicalMatrix.isSimpleProjection_iff`,
  `TropicalMatrix.mem_fibreCell_iff`, `TropicalMatrix.isMaximalFibreCell_iff` and
  `projectionWasserstein_eq_iInf`.

## References

* [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for tropical
  spaces of different dimensions*][talbut2024probability]
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.MeasureTheory.OptimalTransport.TropicalWasserstein

/-! ### The tropical projective torus -/

-- The raw tropical norm `max_i x_i - min_i x_i` of `x ∈ ℝⁿ` (`0` when `n = 0`), for the proofs
-- below; the public norm of `TropicalTorus n` writes the same formula out.
private noncomputable def tropicalNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := (⨆ i, x i) - ⨅ i, x i

private theorem sub_le_tropicalNorm {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    x i - x j ≤ tropicalNorm x :=
  sub_le_sub (le_ciSup (Set.finite_range x).bddAbove i) (ciInf_le (Set.finite_range x).bddBelow j)

private theorem tropicalNorm_le {n : ℕ} {x : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, x i - x j ≤ c) : tropicalNorm x ≤ c := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simpa [tropicalNorm] using hc
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := x)
    rw [tropicalNorm, ← hi, ← hj]
    exact h i j

private theorem tropicalNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ tropicalNorm x := by
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i⟩⟩
  · simp [tropicalNorm]
  · simpa using sub_le_tropicalNorm x i i

private theorem tropicalNorm_add_smul_one {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    tropicalNorm (x + a • 1) = tropicalNorm x := by
  refine le_antisymm (tropicalNorm_le (tropicalNorm_nonneg x) fun i j => ?_)
    (tropicalNorm_le (tropicalNorm_nonneg _) fun i j => ?_)
  · have := sub_le_tropicalNorm x i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  · have := sub_le_tropicalNorm (x + a • 1) i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
    linarith

private theorem tropicalNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    tropicalNorm (x + y) ≤ tropicalNorm x + tropicalNorm y :=
  tropicalNorm_le (add_nonneg (tropicalNorm_nonneg x) (tropicalNorm_nonneg y)) fun i j => by
    have h1 := sub_le_tropicalNorm x i j
    have h2 := sub_le_tropicalNorm y i j
    simp only [Pi.add_apply]
    linarith

private theorem tropicalNorm_neg {n : ℕ} (x : Fin n → ℝ) : tropicalNorm (-x) = tropicalNorm x := by
  apply le_antisymm
  · exact tropicalNorm_le (tropicalNorm_nonneg x) fun i j => by
      have := sub_le_tropicalNorm x j i
      simp only [Pi.neg_apply]
      linarith
  · exact tropicalNorm_le (tropicalNorm_nonneg _) fun i j => by
      have := sub_le_tropicalNorm (-x) j i
      simp only [Pi.neg_apply] at this
      linarith

private theorem tropicalNorm_smul_le {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    tropicalNorm (a • x) ≤ |a| * tropicalNorm x :=
  tropicalNorm_le (mul_nonneg (abs_nonneg a) (tropicalNorm_nonneg x)) fun i j => by
    have h1 := sub_le_tropicalNorm x i j
    have h2 := sub_le_tropicalNorm x j i
    simp only [Pi.smul_apply, smul_eq_mul]
    calc a * x i - a * x j = a * (x i - x j) := by ring
      _ ≤ |a * (x i - x j)| := le_abs_self _
      _ = |a| * |x i - x j| := abs_mul _ _
      _ ≤ |a| * tropicalNorm x :=
        mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, h1⟩) (abs_nonneg a)

private theorem tropicalNorm_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    tropicalNorm (a • x) = |a| * tropicalNorm x := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, abs_zero, zero_mul]
    exact le_antisymm (tropicalNorm_le le_rfl fun i j => by simp) (tropicalNorm_nonneg _)
  · refine le_antisymm (tropicalNorm_smul_le a x) ?_
    have h := tropicalNorm_smul_le a⁻¹ (a • x)
    rw [inv_smul_smul₀ ha, abs_inv] at h
    have ha' : 0 < |a| := abs_pos.2 ha
    calc |a| * tropicalNorm x ≤ |a| * (|a|⁻¹ * tropicalNorm (a • x)) := by gcongr
      _ = tropicalNorm (a • x) := by field_simp

private theorem tropicalNorm_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} :
    tropicalNorm x = 0 ↔ x ∈ ℝ ∙ (1 : Fin n → ℝ) := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim x 0]
      exact zero_mem _
    · refine Submodule.mem_span_singleton.2 ⟨x i₀, funext fun j => ?_⟩
      have h1 := sub_le_tropicalNorm x j i₀
      have h2 := sub_le_tropicalNorm x i₀ j
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith
  · intro h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact le_antisymm (tropicalNorm_le le_rfl fun i j => by simp) (tropicalNorm_nonneg _)

/-- **Tropical projective torus.** For $n \in \mathbb{N}$, `TropicalTorus n` is the quotient
$\mathbb{R}^n/\mathbb{R}\mathbf{1}$ of $\mathbb{R}^n$ by the line spanned by the all-ones vector
$\mathbf{1}$; it identifies $x$ with $x + a\mathbf{1}$ for every $a \in \mathbb{R}$.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, Definition 3)][talbut2024probability].
-/
def TropicalTorus (n : ℕ) : Type := (Fin n → ℝ) ⧸ (ℝ ∙ (1 : Fin n → ℝ))

namespace TropicalTorus

variable {n : ℕ}

-- The additive group structure of `ℝⁿ/ℝ𝟏`, inherited from `ℝⁿ`.
instance instAddCommGroup : AddCommGroup (TropicalTorus n) :=
  inferInstanceAs (AddCommGroup ((Fin n → ℝ) ⧸ (ℝ ∙ (1 : Fin n → ℝ))))

-- The real vector space structure of `ℝⁿ/ℝ𝟏`, inherited from `ℝⁿ`.
instance instModule : Module ℝ (TropicalTorus n) :=
  inferInstanceAs (Module ℝ ((Fin n → ℝ) ⧸ (ℝ ∙ (1 : Fin n → ℝ))))

-- The real vector space `ℝⁿ/ℝ𝟏` is finite-dimensional.
instance instFiniteDimensional : FiniteDimensional ℝ (TropicalTorus n) :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin n → ℝ) ⧸ (ℝ ∙ (1 : Fin n → ℝ))))

/-- **Class of a vector.** For $n \in \mathbb{N}$ and $x \in \mathbb{R}^n$, `mk x` is the class of
$x$ in the tropical projective torus $\mathbb{R}^n/\mathbb{R}\mathbf{1}$, the quotient of
$\mathbb{R}^n$ by the line spanned by the all-ones vector $\mathbf{1}$.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, Definition 3)][talbut2024probability].
-/
def mk (x : Fin n → ℝ) : TropicalTorus n := Submodule.Quotient.mk x

-- Unfolding lemma (no page): every point of `TropicalTorus n` is a class `mk x`.
theorem mk_surjective : Function.Surjective (mk (n := n)) :=
  Submodule.Quotient.mk_surjective _

@[elab_as_elim] private theorem induction_on {P : TropicalTorus n → Prop} (q : TropicalTorus n)
    (h : ∀ x, P (mk x)) : P q := by
  obtain ⟨x, rfl⟩ := mk_surjective q
  exact h x

-- Unfolding lemma (no page): the class of the zero vector is `0`.
theorem mk_zero : mk (0 : Fin n → ℝ) = 0 := (rfl)

-- Unfolding lemma (no page): `mk` is additive.
theorem mk_add (x y : Fin n → ℝ) : mk (x + y) = mk x + mk y := (rfl)

-- Unfolding lemma (no page): `mk` sends differences to differences.
theorem mk_sub (x y : Fin n → ℝ) : mk (x - y) = mk x - mk y := (rfl)

-- Unfolding lemma (no page): `mk` is homogeneous.
theorem mk_smul (a : ℝ) (x : Fin n → ℝ) : mk (a • x) = a • mk x := (rfl)

private theorem mk_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) :
    mk (∑ i ∈ s, f i) = ∑ i ∈ s, mk (f i) :=
  map_sum (ℝ ∙ (1 : Fin n → ℝ)).mkQ f s

private theorem mk_eq_zero_iff {x : Fin n → ℝ} : mk x = 0 ↔ x ∈ ℝ ∙ (1 : Fin n → ℝ) :=
  Submodule.Quotient.mk_eq_zero _

-- Unfolding lemma (no page): two classes agree exactly when the difference of the vectors is
-- constant.
theorem mk_eq_mk_iff {x y : Fin n → ℝ} : mk x = mk y ↔ x - y ∈ ℝ ∙ (1 : Fin n → ℝ) :=
  Submodule.Quotient.eq _

private theorem mk_add_smul_one (x : Fin n → ℝ) (a : ℝ) : mk (x + a • 1) = mk x :=
  mk_eq_mk_iff.2 (by rw [add_sub_cancel_left]; exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩)

private theorem subsingleton_of_isEmpty [IsEmpty (Fin n)] : Subsingleton (TropicalTorus n) :=
  inferInstanceAs (Subsingleton ((Fin n → ℝ) ⧸ (ℝ ∙ (1 : Fin n → ℝ))))

/-- **Tropical norm on the tropical projective torus.** For $n \in \mathbb{N}$, the additive group
norm on the quotient $\mathbb{R}^n/\mathbb{R}\mathbf{1}$ of $\mathbb{R}^n$ by the line spanned by
the all-ones vector $\mathbf{1}$ that sends the class of $x \in \mathbb{R}^n$ to
$\max_i x_i - \min_i x_i$ (read as $0$ when $n = 0$).

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, Definition 3)][talbut2024probability].
-/
noncomputable def tropicalAddGroupNorm (n : ℕ) : AddGroupNorm (TropicalTorus n) where
  toFun := Quotient.lift (fun x : Fin n → ℝ => (⨆ i, x i) - ⨅ i, x i) fun x y hxy => by
    have h : x - y ∈ ℝ ∙ (1 : Fin n → ℝ) := (Submodule.quotientRel_def _).1 hxy
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have : x = y + a • 1 := by rw [ha]; abel
    change tropicalNorm x = tropicalNorm y
    rw [this, tropicalNorm_add_smul_one]
  map_zero' := by exact tropicalNorm_eq_zero_iff.2 (zero_mem _)
  add_le' q r := by
    induction q using induction_on with | h x => ?_
    induction r using induction_on with | h y => ?_
    exact tropicalNorm_add_le x y
  neg' q := by
    induction q using induction_on with | h x => ?_
    exact tropicalNorm_neg x
  eq_zero_of_map_eq_zero' q hq := by
    induction q using induction_on with | h x => ?_
    exact mk_eq_zero_iff.2 (tropicalNorm_eq_zero_iff.1 hq)

-- The normed group of the tropical norm `tropicalAddGroupNorm`. The distance between the classes
-- of `x` and `y` is the tropical metric `max_i (x_i - y_i) - min_i (x_i - y_i)` (`dist_mk_mk`).
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (TropicalTorus n) :=
  (tropicalAddGroupNorm n).toNormedAddCommGroup

-- Unfolding lemma (no page): the value of `tropicalAddGroupNorm n` on a class is max − min.
theorem tropicalAddGroupNorm_mk (x : Fin n → ℝ) :
    tropicalAddGroupNorm n (mk x) = (⨆ i, x i) - ⨅ i, x i := (rfl)

private theorem norm_mk_eq_tropicalNorm (x : Fin n → ℝ) : ‖mk x‖ = tropicalNorm x := rfl

-- Unfolding lemma (no page): the norm of a class is max − min.
theorem norm_mk (x : Fin n → ℝ) : ‖mk x‖ = (⨆ i, x i) - ⨅ i, x i := (rfl)

-- The tropical norm is absolutely homogeneous. Mathlib also derives this class from the
-- normed-space instance below; this instance carries the proof, which the body of that instance
-- cannot reach from outside the module.
instance instNormSMulClass : NormSMulClass ℝ (TropicalTorus n) where
  norm_smul a q := by
    induction q using induction_on with | h x => ?_
    rw [Real.norm_eq_abs]
    exact tropicalNorm_smul a x

-- The tropical norm makes `ℝⁿ/ℝ𝟏` a normed real vector space.
noncomputable instance instNormedSpace : NormedSpace ℝ (TropicalTorus n) where
  norm_smul_le a q := (_root_.norm_smul a q).le

-- The Borel σ-algebra of the tropical metric on `ℝⁿ/ℝ𝟏`.
noncomputable instance instMeasurableSpace : MeasurableSpace (TropicalTorus n) := borel _

-- The σ-algebra of `ℝⁿ/ℝ𝟏` is the Borel σ-algebra of the tropical metric.
instance instBorelSpace : BorelSpace (TropicalTorus n) := ⟨rfl⟩

private theorem dist_mk_mk_eq_tropicalNorm (x y : Fin n → ℝ) :
    dist (mk x) (mk y) = tropicalNorm (x - y) := by
  rw [dist_eq_norm, ← mk_sub, norm_mk_eq_tropicalNorm]

-- Unfolding lemma (no page): the distance between two classes is the tropical metric
-- `max_i (x_i - y_i) - min_i (x_i - y_i)`.
theorem dist_mk_mk (x y : Fin n → ℝ) :
    dist (mk x) (mk y) = (⨆ i, (x i - y i)) - ⨅ i, (x i - y i) :=
  dist_mk_mk_eq_tropicalNorm x y

end TropicalTorus

open TropicalTorus

/-! ### Tropical matrices and simple projections -/

/-- **Tropical matrix.** For $m, n \in \mathbb{N}$, a tropical matrix
$M \in \overline{\mathbb{R}}^{m \times n}$ is an $m \times n$ matrix with entries $M_{ij}$ in
$\overline{\mathbb{R}} = \mathbb{R} \cup \{-\infty\}$ and a real entry in every row.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, §2.1.2)][talbut2024probability].
-/
structure TropicalMatrix (m n : ℕ) where
  /-- The entries $M_{ij} \in \mathbb{R} \cup \{-\infty\}$ of the tropical matrix $M$, with
  $-\infty$ written `⊥`. -/
  entry : Matrix (Fin m) (Fin n) (WithBot ℝ)
  /-- Every row $i$ of the tropical matrix $M$ has an entry $M_{ij}$ that is not $-\infty$. -/
  exists_ne_bot : ∀ i, ∃ j, entry i j ≠ ⊥

namespace TropicalMatrix

variable {m n : ℕ} (M : TropicalMatrix m n)

-- Every row has a real entry, so the maximum below is never `⊥` (`sup_ne_bot`, `coe_mulVec`).
/-- **Tropical matrix-vector product.** Let $M \in \overline{\mathbb{R}}^{m \times n}$ be a tropical
matrix (entries $M_{ij} \in \mathbb{R} \cup \{-\infty\}$, a real entry in every row), let
$x \in \mathbb{R}^n$ and let $i$ be a row. Then `M.mulVec x i` is $(Mx)_i = \max_j (M_{ij} + x_j)$,
the maximum taken in $\mathbb{R} \cup \{-\infty\}$ with $-\infty + a = -\infty$ for
$a \in \mathbb{R}$; a maximum equal to $-\infty$ is read as $0$.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, Definition 1, §2.1.2 and
Definition 6)][talbut2024probability].
-/
noncomputable def mulVec (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  (Finset.univ.sup fun j => M.entry i j + ((x j : ℝ) : WithBot ℝ)).unbotD 0

private theorem sup_ne_bot (x : Fin n → ℝ) (i : Fin m) :
    (Finset.univ.sup fun j => M.entry i j + ((x j : ℝ) : WithBot ℝ)) ≠ ⊥ := by
  obtain ⟨j, hj⟩ := M.exists_ne_bot i
  refine ne_bot_of_le_ne_bot ?_
    (Finset.le_sup (f := fun j => M.entry i j + ((x j : ℝ) : WithBot ℝ)) (Finset.mem_univ j))
  exact WithBot.add_ne_bot.2 ⟨hj, WithBot.coe_ne_bot⟩

-- Unfolding lemma (no page): `M.mulVec x i`, in `WithBot ℝ`, is the max-plus formula.
theorem coe_mulVec (x : Fin n → ℝ) (i : Fin m) :
    ((M.mulVec x i : ℝ) : WithBot ℝ) =
      Finset.univ.sup fun j => M.entry i j + ((x j : ℝ) : WithBot ℝ) := by
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.1 (M.sup_ne_bot x i)
  simp only [mulVec]
  rw [← hb, WithBot.unbotD_coe]

private theorem le_mulVec {x : Fin n → ℝ} {i : Fin m} {j : Fin n} {a : ℝ} (h : M.entry i j = a) :
    a + x j ≤ M.mulVec x i := by
  have := Finset.le_sup (f := fun j => M.entry i j + ((x j : ℝ) : WithBot ℝ)) (Finset.mem_univ j)
  rw [← M.coe_mulVec] at this
  simp only [h] at this
  exact_mod_cast this

private theorem exists_mulVec_eq (x : Fin n → ℝ) (i : Fin m) :
    ∃ j, ∃ a : ℝ, M.entry i j = a ∧ M.mulVec x i = a + x j := by
  obtain ⟨j₀, -⟩ := M.exists_ne_bot i
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j₀, Finset.mem_univ _⟩
    (fun j => M.entry i j + ((x j : ℝ) : WithBot ℝ))
  have hne : M.entry i j ≠ ⊥ := by
    intro hb
    apply M.sup_ne_bot x i
    rw [hj, hb, WithBot.bot_add]
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hne
  refine ⟨j, a, ha.symm, ?_⟩
  have := M.coe_mulVec x i
  rw [hj, ← ha] at this
  exact_mod_cast this

private theorem mulVec_add_smul_one (x : Fin n → ℝ) (c : ℝ) :
    M.mulVec (x + c • 1) = M.mulVec x + c • 1 := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  apply le_antisymm
  · obtain ⟨j, a, ha, h⟩ := M.exists_mulVec_eq (x + c • 1) i
    have := M.le_mulVec (x := x) ha
    rw [h]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  · obtain ⟨j, a, ha, h⟩ := M.exists_mulVec_eq x i
    have := M.le_mulVec (x := x + c • 1) ha
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
    linarith

private theorem tropicalNorm_mulVec_sub_le (x y : Fin n → ℝ) :
    tropicalNorm (M.mulVec x - M.mulVec y) ≤ tropicalNorm (x - y) :=
  tropicalNorm_le (tropicalNorm_nonneg _) fun i i' => by
    obtain ⟨k, a, ha, hk⟩ := M.exists_mulVec_eq x i
    have h1 := M.le_mulVec (x := y) ha
    obtain ⟨l, b, hb, hl⟩ := M.exists_mulVec_eq y i'
    have h2 := M.le_mulVec (x := x) hb
    have h3 := sub_le_tropicalNorm (x - y) k l
    simp only [Pi.sub_apply] at h3 ⊢
    linarith

-- It is well defined because `M(x + c𝟏) = Mx + c𝟏` for every real `c` (`mulVec_add_smul_one`).
/-- **Tropical matrix map.** For a tropical matrix $M \in \overline{\mathbb{R}}^{m \times n}$
(entries in $\mathbb{R} \cup \{-\infty\}$, a real entry in every row), the map
$\mathbb{R}^n/\mathbb{R}\mathbf{1} \to \mathbb{R}^m/\mathbb{R}\mathbf{1}$ between tropical
projective tori (the quotients by the lines spanned by the all-ones vectors) that sends the class
of $x \in \mathbb{R}^n$ to the class of $Mx$, where $(Mx)_i = \max_j (M_{ij} + x_j)$.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, §2.1.2)][talbut2024probability].
-/
noncomputable def toTorus : TropicalTorus n → TropicalTorus m :=
  Quotient.lift (fun x => TropicalTorus.mk (M.mulVec x)) fun x y hxy => by
    have h : x - y ∈ ℝ ∙ (1 : Fin n → ℝ) := (Submodule.quotientRel_def _).1 hxy
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have : x = y + a • 1 := by rw [ha]; abel
    rw [this, M.mulVec_add_smul_one, mk_add_smul_one]

-- Unfolding lemma (no page): the map of `M` sends the class of `x` to the class of `M.mulVec x`.
theorem toTorus_mk (x : Fin n → ℝ) :
    M.toTorus (TropicalTorus.mk x) = TropicalTorus.mk (M.mulVec x) := (rfl)

private theorem dist_toTorus_le (x y : TropicalTorus n) :
    dist (M.toTorus x) (M.toTorus y) ≤ dist x y := by
  induction x using TropicalTorus.induction_on with | h x => ?_
  induction y using TropicalTorus.induction_on with | h y => ?_
  rw [toTorus_mk, toTorus_mk, dist_mk_mk_eq_tropicalNorm, dist_mk_mk_eq_tropicalNorm]
  exact M.tropicalNorm_mulVec_sub_le x y

private theorem lipschitzWith_toTorus : LipschitzWith 1 M.toTorus :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using M.dist_toTorus_le x y

private theorem continuous_toTorus : Continuous M.toTorus := M.lipschitzWith_toTorus.continuous

private theorem measurable_toTorus : Measurable M.toTorus := M.continuous_toTorus.measurable

private theorem lintegral_enorm_rpow_map_lt_top {p : ℝ} (hp : 0 ≤ p)
    {ν : ProbabilityMeasure (TropicalTorus n)}
    (hν : ∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure (TropicalTorus n)) < ∞) :
    ∫⁻ y, ‖y‖ₑ ^ p ∂((ν.map M.toTorus : ProbabilityMeasure (TropicalTorus m)) :
      Measure (TropicalTorus m)) < ∞ := by
  rw [ProbabilityMeasure.toMeasure_map,
    lintegral_map (measurable_eNorm.pow_const p) M.measurable_toTorus]
  set c : ℝ≥0∞ := ‖M.toTorus 0‖ₑ
  have hb : ∀ x, ‖M.toTorus x‖ₑ ^ p ≤ 2 ^ p * (‖x‖ₑ ^ p + c ^ p) := by
    intro x
    have h1 : ‖M.toTorus x‖ₑ ≤ ‖x‖ₑ + c := by
      calc ‖M.toTorus x‖ₑ = edist (M.toTorus x) 0 := (edist_zero_right _).symm
        _ ≤ edist (M.toTorus x) (M.toTorus 0) + edist (M.toTorus 0) 0 := edist_triangle _ _ _
        _ ≤ edist x 0 + c := by
          gcongr
          · simpa using M.lipschitzWith_toTorus.edist_le_mul x 0
          · exact (edist_zero_right _).le
        _ = ‖x‖ₑ + c := by rw [edist_zero_right]
    calc ‖M.toTorus x‖ₑ ^ p ≤ (‖x‖ₑ + c) ^ p := ENNReal.rpow_le_rpow h1 hp
      _ ≤ (2 * max ‖x‖ₑ c) ^ p := by
        refine ENNReal.rpow_le_rpow ?_ hp
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 ^ p * (max ‖x‖ₑ c) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
      _ ≤ 2 ^ p * (‖x‖ₑ ^ p + c ^ p) := by
        gcongr
        rcases le_total ‖x‖ₑ c with h | h
        · rw [max_eq_right h]
          exact le_add_self
        · rw [max_eq_left h]
          exact le_self_add
  calc ∫⁻ x, ‖M.toTorus x‖ₑ ^ p ∂(ν : Measure (TropicalTorus n))
      ≤ ∫⁻ x, 2 ^ p * (‖x‖ₑ ^ p + c ^ p) ∂(ν : Measure (TropicalTorus n)) := lintegral_mono hb
    _ = 2 ^ p * (∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure (TropicalTorus n)) + c ^ p) := by
      rw [lintegral_const_mul _ ((measurable_eNorm.pow_const p).add_const _),
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp (by simp))
      (ENNReal.add_lt_top.2 ⟨hν, ENNReal.rpow_lt_top_of_nonneg hp eNorm_ne_top⟩)

/-- **Simple projection.** For $m, n \in \mathbb{N}$, a tropical matrix
$M \in \overline{\mathbb{R}}^{m \times n}$ (entries in $\mathbb{R} \cup \{-\infty\}$, a real
entry in every row) is a simple projection when $m < n$ and no column of $M$ has two real
entries: if $M_{ij}$ and $M_{i'j}$ are both real, then $i = i'$. So no matrix with $n \le m$ is
a simple projection.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2,
Definition 15)][talbut2024probability].
-/
def IsSimpleProjection : Prop :=
  m < n ∧ ∀ (j : Fin n) (i i' : Fin m), M.entry i j ≠ ⊥ → M.entry i' j ≠ ⊥ → i = i'

-- Unfolding lemma (no page) for `IsSimpleProjection`.
theorem isSimpleProjection_iff : M.IsSimpleProjection ↔
    m < n ∧ ∀ (j : Fin n) (i i' : Fin m), M.entry i j ≠ ⊥ → M.entry i' j ≠ ⊥ → i = i' :=
  Iff.rfl

private theorem exists_isSimpleProjection (h : m < n) :
    ∃ M : TropicalMatrix m n, M.IsSimpleProjection := by
  classical
  let e : Matrix (Fin m) (Fin n) (WithBot ℝ) := fun i j => if (j : ℕ) = i then 0 else ⊥
  have key : ∀ i j, e i j ≠ ⊥ → (j : ℕ) = i := fun i j hij => by
    by_contra hne
    simp [e, hne] at hij
  refine ⟨⟨e, fun i => ⟨⟨i, i.2.trans h⟩, by simp [e]⟩⟩, h, fun j i i' hi hi' => ?_⟩
  exact Fin.ext ((key i j hi).symm.trans (key i' j hi'))

private theorem mulVec_add_comp (σ : Fin n → Fin m) (hσ : ∀ i j, M.entry i j ≠ ⊥ → σ j = i)
    (x : Fin n → ℝ) (δ : Fin m → ℝ) :
    M.mulVec (x + fun j => δ (σ j)) = M.mulVec x + δ := by
  funext i
  simp only [Pi.add_apply]
  apply le_antisymm
  · obtain ⟨j, a, ha, h⟩ := M.exists_mulVec_eq (x + fun j => δ (σ j)) i
    have h1 := M.le_mulVec (x := x) ha
    have h2 : σ j = i := hσ i j (by rw [ha]; exact WithBot.coe_ne_bot)
    rw [h]
    simp only [Pi.add_apply, h2]
    linarith
  · obtain ⟨j, a, ha, h⟩ := M.exists_mulVec_eq x i
    have h1 := M.le_mulVec (x := x + fun j => δ (σ j)) ha
    have h2 : σ j = i := hσ i j (by rw [ha]; exact WithBot.coe_ne_bot)
    simp only [Pi.add_apply, h2] at h1
    linarith

private theorem IsSimpleProjection.exists_rowOf {M : TropicalMatrix m n}
    (hM : M.IsSimpleProjection) (i₀ : Fin m) :
    ∃ σ : Fin n → Fin m, ∀ i j, M.entry i j ≠ ⊥ → σ j = i := by
  classical
  refine ⟨fun j => if h : ∃ i, M.entry i j ≠ ⊥ then h.choose else i₀, fun i j hij => ?_⟩
  dsimp only
  split_ifs with h
  · exact hM.2 j _ _ h.choose_spec hij
  · exact absurd ⟨i, hij⟩ h

/- For a simple projection `M`, every point `x` of `ℝⁿ/ℝ𝟏` can be moved to a point `Φ(z, x)` with
`M Φ(z, x) = z` at tropical distance at most `d_tr(z, Mx)`: shift each block of coordinates
`J_i = {j : M_ij ∈ ℝ}` by `z_i - (Mx)_i`, and every other coordinate by the shift of one block. -/
private theorem IsSimpleProjection.exists_lift {M : TropicalMatrix m n}
    (hM : M.IsSimpleProjection) :
    ∃ Φ : TropicalTorus m × TropicalTorus n → TropicalTorus n, Continuous Φ ∧
      (∀ z x, M.toTorus (Φ (z, x)) = z) ∧ (∀ z x, dist (Φ (z, x)) x ≤ dist z (M.toTorus x)) := by
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
  · have := TropicalTorus.subsingleton_of_isEmpty (n := m)
    exact ⟨Prod.snd, continuous_snd, fun z x => Subsingleton.elim _ _, fun z x => by simp⟩
  · obtain ⟨σ, hσ⟩ := hM.exists_rowOf i₀
    let Esel : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ σ
    have hE : (ℝ ∙ (1 : Fin m → ℝ)) ≤ (ℝ ∙ (1 : Fin n → ℝ)).comap Esel := by
      intro v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
      exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩
    let E : TropicalTorus m →ₗ[ℝ] TropicalTorus n :=
      (ℝ ∙ (1 : Fin m → ℝ)).mapQ (ℝ ∙ (1 : Fin n → ℝ)) Esel hE
    have hEmk : ∀ v, E (TropicalTorus.mk v) = TropicalTorus.mk (fun j => v (σ j)) := fun v => rfl
    have hEnorm : ∀ q, ‖E q‖ ≤ ‖q‖ := by
      intro q
      induction q using TropicalTorus.induction_on with | h v => ?_
      rw [hEmk, norm_mk_eq_tropicalNorm, norm_mk_eq_tropicalNorm]
      exact tropicalNorm_le (tropicalNorm_nonneg v) fun j j' =>
        sub_le_tropicalNorm v (σ j) (σ j')
    refine ⟨fun w => w.2 + E (w.1 - M.toTorus w.2), ?_, ?_, ?_⟩
    · exact continuous_snd.add (E.continuous_of_finiteDimensional.comp
        (continuous_fst.sub (M.continuous_toTorus.comp continuous_snd)))
    · intro z x
      induction z using TropicalTorus.induction_on with | h z => ?_
      induction x using TropicalTorus.induction_on with | h x => ?_
      simp only
      rw [toTorus_mk, ← TropicalTorus.mk_sub, hEmk, ← TropicalTorus.mk_add, toTorus_mk,
        M.mulVec_add_comp σ hσ, add_sub_cancel]
    · intro z x
      simp only
      rw [dist_eq_norm, add_sub_cancel_left, dist_eq_norm]
      exact hEnorm _

end TropicalMatrix

private theorem wasserstein_map_le_of_lipschitzWith {X Y : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y] {f : X → Y}
    (hf : LipschitzWith 1 f) (hfm : Measurable f) {p : ℝ} (hp : 0 ≤ p)
    (α ν : ProbabilityMeasure X) :
    wasserstein p (α.map f) (ν.map f) ≤ wasserstein p α ν := by
  unfold wasserstein
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hp)
  unfold transportCost
  refine le_iInf₂ fun π hπ => ?_
  have hmap : Measurable (Prod.map f f) := hfm.prodMap hfm
  have hπ' : IsCoupling (α.map f) (ν.map f) (π.map (Prod.map f f)) := by
    constructor
    · change (α : Measure X).map f = ((π : Measure (X × X)).map (Prod.map f f)).map Prod.fst
      rw [Measure.map_map measurable_fst hmap, hπ.1, Measure.map_map hfm measurable_fst]
      rfl
    · change (ν : Measure X).map f = ((π : Measure (X × X)).map (Prod.map f f)).map Prod.snd
      rw [Measure.map_map measurable_snd hmap, hπ.2, Measure.map_map hfm measurable_snd]
      rfl
  refine (iInf₂_le _ hπ').trans ?_
  rw [ProbabilityMeasure.toMeasure_map]
  refine (lintegral_map_le _ hmap.aemeasurable).trans (lintegral_mono fun z => ?_)
  exact ENNReal.rpow_le_rpow (by simpa using hf.edist_le_mul z.1 z.2) hp

/-! ### Cells of the fibres of a tropical matrix -/

namespace TropicalMatrix

variable {m n : ℕ} (M : TropicalMatrix m n)

/-- **Cell of a fibre.** Let $M \in \overline{\mathbb{R}}^{m \times n}$ be a tropical matrix
(entries in $\mathbb{R} \cup \{-\infty\}$, a real entry in every row), acting by
$(Mx)_i = \max_k (M_{ik} + x_k)$. The type of $x \in \mathbb{R}^n$ is the $n$-tuple
$(T_1, \dots, T_n)$ in which $T_j$ is the set of the rows $i$ with $(Mx)_i = M_{ij} + x_j$, the rows
whose maximum is reached at $j$. For $y \in \mathbb{R}^m/\mathbb{R}\mathbf{1}$ and an $n$-tuple
$S = (S_1, \dots, S_n)$ of subsets of $\{1, \dots, m\}$, `fibreCell y S` is the set of the classes
in $\mathbb{R}^n/\mathbb{R}\mathbf{1}$ of the $x \in \mathbb{R}^n$ such that the class of $Mx$ is
$y$ and $S_j \subseteq T_j$ for every $j$: the points of the fibre $M^{-1}(y)$ whose type
contains $S$.

Source: introduced here for every tuple $S$; Talbut et al. define the cells only for the types $S$
of points, and the proof of their Lemma 13 shows that each such cell is the set of the points of
the fibre whose type contains $S$ ([R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod,
*Probability metrics for tropical spaces of different dimensions* (arXiv:2307.02846v2,
Definition 6, Definition 11 and the proof of Lemma 13)][talbut2024probability]).
-/
def fibreCell (y : TropicalTorus m) (S : Fin n → Finset (Fin m)) : Set (TropicalTorus n) :=
  TropicalTorus.mk '' {x | TropicalTorus.mk (M.mulVec x) = y ∧
    ∀ j, ∀ i ∈ S j, M.entry i j + ((x j : ℝ) : WithBot ℝ) = ((M.mulVec x i : ℝ) : WithBot ℝ)}

-- Unfolding lemma (no page) for membership in `fibreCell`.
theorem mem_fibreCell_iff {y : TropicalTorus m} {S : Fin n → Finset (Fin m)}
    {q : TropicalTorus n} :
    q ∈ M.fibreCell y S ↔ ∃ x : Fin n → ℝ, TropicalTorus.mk x = q ∧
      TropicalTorus.mk (M.mulVec x) = y ∧
        ∀ j, ∀ i ∈ S j, M.entry i j + ((x j : ℝ) : WithBot ℝ) = ((M.mulVec x i : ℝ) : WithBot ℝ) :=
  ⟨fun ⟨x, ⟨h₁, h₂⟩, h⟩ => ⟨x, h, h₁, h₂⟩, fun ⟨x, h, h₁, h₂⟩ => ⟨x, ⟨h₁, h₂⟩, h⟩⟩

/-- **Maximal cell of a fibre.** Let $M \in \overline{\mathbb{R}}^{m \times n}$ be a tropical matrix
(entries in $\mathbb{R} \cup \{-\infty\}$, a real entry in every row) and
$y \in \mathbb{R}^m/\mathbb{R}\mathbf{1}$. For an $n$-tuple $S = (S_1, \dots, S_n)$ of subsets of
$\{1, \dots, m\}$, the cell $C_y^S$ (`fibreCell y S`) is the set of the points of the fibre
$M^{-1}(y)$ whose type contains $S$, the type of $x \in \mathbb{R}^n$ being the tuple
$(T_1, \dots, T_n)$ in which $T_j$ is the set of the rows $i$ with
$\max_k (M_{ik} + x_k) = M_{ij} + x_j$. `IsMaximalFibreCell y S` holds when $S$ covers
$\{1, \dots, m\}$ (every $i$ lies in some $S_j$), $C_y^S$ is nonempty, and no cell $C_y^T$ with
$T$ covering $\{1, \dots, m\}$ strictly contains $C_y^S$.

Source: introduced here, with maximality taken among the cells of the tuples that cover
$\{1, \dots, m\}$; Talbut et al. take the maximal cells of the polyhedral complex formed by the
cells of the types of points ([R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod,
*Probability metrics for tropical spaces of different dimensions* (arXiv:2307.02846v2, proof of
Lemma 13 and Remark 14)][talbut2024probability]).
-/
def IsMaximalFibreCell (y : TropicalTorus m) (S : Fin n → Finset (Fin m)) : Prop :=
  (∀ i, ∃ j, i ∈ S j) ∧ (M.fibreCell y S).Nonempty ∧
    ∀ T : Fin n → Finset (Fin m), (∀ i, ∃ j, i ∈ T j) →
      M.fibreCell y S ⊆ M.fibreCell y T → M.fibreCell y T = M.fibreCell y S

-- Unfolding lemma (no page) for `IsMaximalFibreCell`.
theorem isMaximalFibreCell_iff {y : TropicalTorus m} {S : Fin n → Finset (Fin m)} :
    M.IsMaximalFibreCell y S ↔ (∀ i, ∃ j, i ∈ S j) ∧ (M.fibreCell y S).Nonempty ∧
      ∀ T : Fin n → Finset (Fin m), (∀ i, ∃ j, i ∈ T j) →
        M.fibreCell y S ⊆ M.fibreCell y T → M.fibreCell y T = M.fibreCell y S :=
  Iff.rfl

private def IsCellRep (y : TropicalTorus m) (S : Fin n → Finset (Fin m)) (x : Fin n → ℝ) : Prop :=
  TropicalTorus.mk (M.mulVec x) = y ∧
    ∀ j, ∀ i ∈ S j, M.entry i j + ((x j : ℝ) : WithBot ℝ) = ((M.mulVec x i : ℝ) : WithBot ℝ)

private theorem fibreCell_eq (y : TropicalTorus m) (S : Fin n → Finset (Fin m)) :
    M.fibreCell y S = TropicalTorus.mk '' {x | M.IsCellRep y S x} := rfl

private theorem entry_add_eq_coe_iff {i : Fin m} {j : Fin n} {u v : ℝ} :
    M.entry i j + ((u : ℝ) : WithBot ℝ) = ((v : ℝ) : WithBot ℝ) ↔
      ∃ a : ℝ, M.entry i j = a ∧ a + u = v := by
  rw [WithBot.add_eq_coe]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rw [WithBot.coe_inj] at hb
    exact ⟨a, ha.symm, hb ▸ h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, u, ha.symm, rfl, h⟩

private theorem mulVec_mono {x x' : Fin n → ℝ} (h : x ≤ x') : M.mulVec x ≤ M.mulVec x' := by
  intro i
  obtain ⟨k, a, ha, hk⟩ := M.exists_mulVec_eq x i
  have := M.le_mulVec (x := x') ha
  rw [hk]
  linarith [h k]

private theorem mulVec_sub_single_apply {x : Fin n → ℝ} {i : Fin m} {j k : Fin n} (hkj : k ≠ j)
    (hk : M.entry i k + ((x k : ℝ) : WithBot ℝ) = ((M.mulVec x i : ℝ) : WithBot ℝ)) {t : ℝ}
    (ht : 0 ≤ t) : M.mulVec (x - t • Pi.single j 1) i = M.mulVec x i := by
  apply le_antisymm
  · refine M.mulVec_mono (fun l => ?_) i
    have : 0 ≤ t * (Pi.single j 1 : Fin n → ℝ) l :=
      mul_nonneg ht (by by_cases hl : l = j <;> simp [hl])
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · obtain ⟨a, ha, h1⟩ := M.entry_add_eq_coe_iff.1 hk
    have h2 := M.le_mulVec (x := x - t • Pi.single j 1) ha
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hkj, smul_eq_mul, mul_zero,
      sub_zero] at h2
    linarith

private theorem isCellRep_sub_single {y : TropicalTorus m} {S : Fin n → Finset (Fin m)}
    (hS : ∀ i, ∃ k, i ∈ S k) {x : Fin n → ℝ} (hx : M.IsCellRep y S x) {j : Fin n}
    (hj : S j = ∅) {t : ℝ} (ht : 0 ≤ t) :
    M.mulVec (x - t • Pi.single j 1) = M.mulVec x ∧ M.IsCellRep y S (x - t • Pi.single j 1) := by
  have hne : ∀ k i, i ∈ S k → k ≠ j := fun k i hi hkj => by
    subst hkj
    simp [hj] at hi
  have heq : M.mulVec (x - t • Pi.single j 1) = M.mulVec x := by
    funext i
    obtain ⟨k, hk⟩ := hS i
    exact M.mulVec_sub_single_apply (hne k i hk) (hx.2 k i hk) ht
  refine ⟨heq, ?_, fun k i hi => ?_⟩
  · rw [heq]
    exact hx.1
  · rw [heq]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne (hne k i hi), smul_eq_mul,
      mul_zero, sub_zero]
    exact hx.2 k i hi

private theorem isCellRep_mono {y : TropicalTorus m} {S T : Fin n → Finset (Fin m)}
    {x : Fin n → ℝ} (hTS : ∀ j, T j ⊆ S j) (hx : M.IsCellRep y S x) : M.IsCellRep y T x :=
  ⟨hx.1, fun j i hi => hx.2 j i (hTS j hi)⟩

private theorem fibreCell_mono {y : TropicalTorus m} {S T : Fin n → Finset (Fin m)}
    (hTS : ∀ j, T j ⊆ S j) : M.fibreCell y S ⊆ M.fibreCell y T := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, M.isCellRep_mono hTS hx, rfl⟩

private theorem isCellRep_of_mk_eq {y : TropicalTorus m} {S : Fin n → Finset (Fin m)}
    {x z : Fin n → ℝ} (hz : M.IsCellRep y S z) (h : TropicalTorus.mk z = TropicalTorus.mk x) :
    M.IsCellRep y S x := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (TropicalTorus.mk_eq_mk_iff.1 h)
  have hzx : z = x + c • 1 := by rw [hc]; abel
  subst hzx
  obtain ⟨hz1, hz2⟩ := hz
  rw [M.mulVec_add_smul_one] at hz1 hz2
  refine ⟨by rw [← hz1, TropicalTorus.mk_add_smul_one], fun j i hi => ?_⟩
  obtain ⟨a, ha, h1⟩ := M.entry_add_eq_coe_iff.1 (hz2 j i hi)
  refine M.entry_add_eq_coe_iff.2 ⟨a, ha, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1
  linarith

end TropicalMatrix

private theorem linearIndependent_mk_single {n : ℕ} {s : Finset (Fin n)} {j₀ : Fin n}
    (hj₀ : j₀ ∉ s) :
    LinearIndependent ℝ (fun j : s => TropicalTorus.mk (Pi.single (j : Fin n) (1 : ℝ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hsum : TropicalTorus.mk (∑ i : s, g i • Pi.single (i : Fin n) (1 : ℝ)) = 0 := by
    rw [← hg, TropicalTorus.mk_sum]
    simp only [TropicalTorus.mk_smul]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (TropicalTorus.mk_eq_zero_iff.1 hsum)
  have hval : (∑ i : s, g i • Pi.single (i : Fin n) (1 : ℝ)) j = g j := by
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp
    · intro i hij
      have : (j : Fin n) ≠ i := fun h => hij (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne this]
  have hval0 : (∑ i : s, g i • Pi.single (i : Fin n) (1 : ℝ)) j₀ = 0 := by
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : j₀ ≠ i := fun h => hj₀ (h ▸ i.2)
    simp [Pi.single_eq_of_ne this]
  have h1 := congrFun ha j₀
  have h2 := congrFun ha j
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1 h2
  rw [hval0] at h1
  rw [hval] at h2
  rw [← h2, h1]

private theorem mk_mem_span_single {n : ℕ} {s : Finset (Fin n)} {d : Fin n → ℝ} {c : ℝ}
    (hd : ∀ j ∉ s, d j = c) :
    TropicalTorus.mk d ∈ Submodule.span ℝ
      (Set.range fun j : s => TropicalTorus.mk (Pi.single (j : Fin n) (1 : ℝ))) := by
  have hdec : d = c • 1 + ∑ j : s, (d j - c) • Pi.single (j : Fin n) (1 : ℝ) := by
    funext k
    by_cases hk : k ∈ s
    · rw [Pi.add_apply, Finset.sum_apply, Fintype.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i hi
        have : k ≠ i := fun h => hi (Subtype.ext h.symm)
        simp [Pi.single_eq_of_ne this]
    · rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero]
      · simp [hd k hk]
      · intro i _
        have : k ≠ i := fun h => hk (h ▸ i.2)
        simp [Pi.single_eq_of_ne this]
  rw [hdec, TropicalTorus.mk_add, TropicalTorus.mk_eq_zero_iff.2
    (Submodule.mem_span_singleton.2 ⟨c, rfl⟩), zero_add, TropicalTorus.mk_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [TropicalTorus.mk_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

namespace TropicalMatrix

variable {m n : ℕ} {M : TropicalMatrix m n}

private theorem card_le_finrank_of_free {y : TropicalTorus m} {S : Fin n → Finset (Fin m)}
    (hcov : ∀ i, ∃ k, i ∈ S k) {x₀ : Fin n → ℝ} (hx₀ : M.IsCellRep y S x₀)
    {free : Finset (Fin n)} (hfree : ∀ j ∈ free, S j = ∅) {j₀ : Fin n} (hj₀ : j₀ ∉ free) :
    free.card ≤ Module.finrank ℝ (vectorSpan ℝ (M.fibreCell y S)) := by
  have hlow : Submodule.span ℝ
      (Set.range fun j : free => TropicalTorus.mk (Pi.single (j : Fin n) (1 : ℝ))) ≤
        vectorSpan ℝ (M.fibreCell y S) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨-, hx⟩ := M.isCellRep_sub_single hcov hx₀ (hfree j j.2) zero_le_one
    have hm1 : TropicalTorus.mk x₀ ∈ M.fibreCell y S := Set.mem_image_of_mem _ hx₀
    have hm2 : TropicalTorus.mk (x₀ - (1 : ℝ) • Pi.single (j : Fin n) 1) ∈ M.fibreCell y S :=
      Set.mem_image_of_mem _ hx
    have := vsub_mem_vectorSpan ℝ hm1 hm2
    rw [vsub_eq_sub, ← TropicalTorus.mk_sub, one_smul, sub_sub_cancel] at this
    exact this
  calc free.card = Fintype.card free := (Fintype.card_coe free).symm
    _ = Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun j : free => TropicalTorus.mk (Pi.single (j : Fin n) (1 : ℝ)))) :=
      (finrank_span_eq_card (linearIndependent_mk_single hj₀)).symm
    _ ≤ _ := Submodule.finrank_mono hlow

private theorem IsSimpleProjection.finrank_fibreCell (hM : M.IsSimpleProjection) (hm : 0 < m)
    {y : TropicalTorus m} {S : Fin n → Finset (Fin m)} (hmax : M.IsMaximalFibreCell y S) :
    Module.finrank ℝ (vectorSpan ℝ (M.fibreCell y S)) = n - m := by
  classical
  obtain ⟨hcov, ⟨_, x₀, hx₀, rfl⟩, hmaxT⟩ := hmax
  have hx₀ : M.IsCellRep y S x₀ := hx₀
  have hreal : ∀ j, ∀ i ∈ S j, M.entry i j ≠ ⊥ := fun j i hi => by
    obtain ⟨a, ha, -⟩ := M.entry_add_eq_coe_iff.1 (hx₀.2 j i hi)
    rw [ha]
    exact WithBot.coe_ne_bot
  have h1 : ∀ j, ∀ i ∈ S j, ∀ i' ∈ S j, i = i' := fun j i hi i' hi' =>
    hM.2 j i i' (hreal j i hi) (hreal j i' hi')
  have h2 : ∀ i j j', i ∈ S j → i ∈ S j' → j = j' := by
    intro i j j' hj hj'
    by_contra hne
    let S' := Function.update S j' ∅
    have hS'le : ∀ k, S' k ⊆ S k := fun k => by
      by_cases hk : k = j'
      · subst hk
        simp [S']
      · simp [S', Function.update_of_ne hk]
    have hcov' : ∀ i'', ∃ k, i'' ∈ S' k := by
      intro i''
      obtain ⟨k, hk⟩ := hcov i''
      by_cases hkj : k = j'
      · subst hkj
        obtain rfl := h1 _ _ hk _ hj'
        exact ⟨j, by simp [S', Function.update_of_ne hne, hj]⟩
      · exact ⟨k, by simp [S', Function.update_of_ne hkj, hk]⟩
    have heq := hmaxT S' hcov' (M.fibreCell_mono hS'le)
    obtain ⟨hMx, hx'⟩ := M.isCellRep_sub_single hcov' (M.isCellRep_mono hS'le hx₀)
      (j := j') (by simp [S']) zero_le_one
    have hmem : TropicalTorus.mk (x₀ - (1 : ℝ) • Pi.single j' 1) ∈ M.fibreCell y S := by
      rw [← heq]
      exact ⟨_, hx', rfl⟩
    obtain ⟨z, hz, hzx⟩ := hmem
    have e1 := (M.isCellRep_of_mk_eq hz hzx).2 j' i hj'
    rw [hMx] at e1
    obtain ⟨a, ha, h3⟩ := M.entry_add_eq_coe_iff.1 e1
    obtain ⟨b, hb, h4⟩ := M.entry_add_eq_coe_iff.1 (hx₀.2 j' i hj')
    have hab : a = b := by
      rw [ha] at hb
      exact_mod_cast hb
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h3
    linarith
  choose J hJ using hcov
  have hJinj : Function.Injective J := fun i i' h => h1 (J i) i (hJ i) i' (h ▸ hJ i')
  let free : Finset (Fin n) := Finset.univ \ Finset.univ.image J
  have hfree : ∀ j ∈ free, S j = ∅ := by
    intro j hj
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hJi : J i = j := h2 i (J i) j (hJ i) hi
    simp only [free, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
      not_exists] at hj
    exact hj i hJi
  have hcard : free.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hJinj, Finset.card_univ, Fintype.card_fin]
  have hj₀ : J ⟨0, hm⟩ ∉ free := by simp [free]
  have hup : vectorSpan ℝ (M.fibreCell y S) ≤ Submodule.span ℝ
      (Set.range fun j : free => TropicalTorus.mk (Pi.single (j : Fin n) (1 : ℝ))) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, ← TropicalTorus.mk_sub]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (TropicalTorus.mk_eq_mk_iff.1 (hx.1.trans hx'.1.symm))
    refine mk_mem_span_single (c := c) fun j hj => ?_
    have : j ∈ Finset.univ.image J := by simpa [free] using hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 this
    obtain ⟨a, ha, e1⟩ := M.entry_add_eq_coe_iff.1 (hx.2 (J i) i (hJ i))
    obtain ⟨b, hb, e2⟩ := M.entry_add_eq_coe_iff.1 (hx'.2 (J i) i (hJ i))
    have hab : a = b := by
      rw [ha] at hb
      exact_mod_cast hb
    have := congrFun hc i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply] at this ⊢
    linarith
  apply le_antisymm
  · calc Module.finrank ℝ (vectorSpan ℝ (M.fibreCell y S))
        ≤ Module.finrank ℝ (Submodule.span ℝ
          (Set.range fun j : free => TropicalTorus.mk (Pi.single (j : Fin n) (1 : ℝ)))) :=
          Submodule.finrank_mono hup
      _ ≤ Fintype.card free := finrank_range_le_card _
      _ = n - m := by rw [Fintype.card_coe, hcard]
  · rw [← hcard]
    exact card_le_finrank_of_free (fun i => ⟨J i, hJ i⟩) hx₀ hfree hj₀

private theorem exists_isMaximalFibreCell_finrank_ne (hmn : m < n)
    (hM : ¬ M.IsSimpleProjection) :
    ∃ y S, M.IsMaximalFibreCell y S ∧
      Module.finrank ℝ (vectorSpan ℝ (M.fibreCell y S)) ≠ n - m := by
  classical
  obtain ⟨jstar, i₀, i₁, h₀, h₁, hne⟩ :
      ∃ j i i', M.entry i j ≠ ⊥ ∧ M.entry i' j ≠ ⊥ ∧ i ≠ i' := by
    by_contra h
    refine hM ⟨hmn, fun j i i' hi hi' => ?_⟩
    by_contra hii
    exact h ⟨j, i, i', hi, hi', hii⟩
  let a : Fin m → Fin n → ℝ := fun i j => (M.entry i j).unbotD 0
  let K : ℝ := ∑ i, ∑ j, 2 * |a i j|
  have hK : ∀ i j, 2 * |a i j| ≤ K := fun i j =>
    (Finset.single_le_sum (f := fun j => 2 * |a i j|) (fun j _ => by positivity)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, 2 * |a i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i))
  have ha : ∀ i j (r : ℝ), M.entry i j = r → a i j = r := fun i j r h => by
    simp only [a, h, WithBot.unbotD_coe]
  let x : Fin n → ℝ := Pi.single jstar K
  have hstar : ∀ i, M.entry i jstar ≠ ⊥ →
      M.entry i jstar + ((x jstar : ℝ) : WithBot ℝ) = ((M.mulVec x i : ℝ) : WithBot ℝ) := by
    intro i hi
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.1 hi
    refine M.entry_add_eq_coe_iff.2 ⟨b, hb.symm, le_antisymm (M.le_mulVec hb.symm) ?_⟩
    obtain ⟨j', a', ha', h'⟩ := M.exists_mulVec_eq x i
    rw [h']
    by_cases hj' : j' = jstar
    · subst hj'
      have : a' = b := by
        rw [ha'] at hb
        exact_mod_cast hb.symm
      rw [this]
    · have e1 := hK i j'
      have e2 := hK i jstar
      rw [ha i j' a' ha'] at e1
      rw [ha i jstar b hb.symm] at e2
      simp only [x, Pi.single_eq_of_ne hj', Pi.single_eq_same]
      have := le_abs_self a'
      have := neg_abs_le b
      linarith
  let c : Fin m → Fin n := fun i =>
    if M.entry i jstar ≠ ⊥ then jstar else (M.exists_mulVec_eq x i).choose
  have hc : ∀ i, M.entry i (c i) + ((x (c i) : ℝ) : WithBot ℝ) =
      ((M.mulVec x i : ℝ) : WithBot ℝ) := by
    intro i
    simp only [c]
    split_ifs with hi
    · exact hstar i hi
    · obtain ⟨r, hr, h⟩ := (M.exists_mulVec_eq x i).choose_spec
      exact M.entry_add_eq_coe_iff.2 ⟨r, hr, h.symm⟩
  let S : Fin n → Finset (Fin m) := fun j => Finset.univ.filter (fun i => c i = j)
  have hcov : ∀ i, ∃ j, i ∈ S j := fun i => ⟨c i, by simp [S]⟩
  have hx : M.IsCellRep (TropicalTorus.mk (M.mulVec x)) S x := ⟨rfl, fun j i hi => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    subst hi
    exact hc i⟩
  let free : Finset (Fin n) := Finset.univ \ Finset.univ.image c
  have hfree : ∀ j ∈ free, S j = ∅ := by
    intro j hj
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [free, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
      not_exists] at hj
    exact hj i hi
  have hc₀ : c i₀ = jstar := by simp [c, h₀]
  have hc₁ : c i₁ = jstar := by simp [c, h₁]
  have hNcard : (Finset.univ.image c).card < m := by
    have hle : (Finset.univ.image c).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_image_le
    have hne' : (Finset.univ.image c).card ≠ (Finset.univ : Finset (Fin m)).card := fun h =>
      hne (Finset.card_image_iff.1 h (Finset.mem_coe.2 (Finset.mem_univ i₀))
        (Finset.mem_coe.2 (Finset.mem_univ i₁)) (hc₀.trans hc₁.symm))
    rw [Finset.card_univ, Fintype.card_fin] at hle hne'
    omega
  have hcard : n - m < free.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ (Finset.univ.image c)
    rw [Fintype.card_fin] at this
    omega
  have hj₀ : c i₀ ∉ free := by simp [free]
  have hlow := card_le_finrank_of_free hcov hx hfree hj₀
  obtain ⟨T, ⟨hTcov, hTsub⟩, hTmax⟩ := Set.Finite.exists_maximalFor
    (fun T => M.fibreCell (TropicalTorus.mk (M.mulVec x)) T)
    {T | (∀ i, ∃ j, i ∈ T j) ∧ M.fibreCell (TropicalTorus.mk (M.mulVec x)) S ⊆
      M.fibreCell (TropicalTorus.mk (M.mulVec x)) T} (Set.toFinite _) ⟨S, hcov, le_rfl⟩
  refine ⟨TropicalTorus.mk (M.mulVec x), T, ⟨hTcov, ⟨_, hTsub ⟨x, hx, rfl⟩⟩, ?_⟩, ?_⟩
  · intro T' hT'cov hT'sub
    exact le_antisymm (hTmax ⟨hT'cov, hTsub.trans hT'sub⟩ hT'sub) hT'sub
  · have := Submodule.finrank_mono (vectorSpan_mono ℝ hTsub)
    omega

private theorem isSimpleProjection_iff_finrank (hmn : m < n) (hm : 0 < m) :
    M.IsSimpleProjection ↔ ∀ y S, M.IsMaximalFibreCell y S →
      Module.finrank ℝ (vectorSpan ℝ (M.fibreCell y S)) = n - m := by
  refine ⟨fun hM y S hmax => hM.finrank_fibreCell hm hmax, fun h => ?_⟩
  by_contra hM
  obtain ⟨y, S, hmax, hne⟩ := exists_isMaximalFibreCell_finrank_ne hmn hM
  exact hne (h y S hmax)

end TropicalMatrix

/-! ### Projection and embedding Wasserstein distances -/

section Distances

variable {m n : ℕ}

/-- **Projection tropical Wasserstein distance.** Let $m, n \in \mathbb{N}$, $p \in \mathbb{R}$, and
let $\mu$ and $\nu$ be probability measures on the tropical projective tori
$\mathbb{R}^m/\mathbb{R}\mathbf{1}$ and $\mathbb{R}^n/\mathbb{R}\mathbf{1}$ (the quotients by the
lines spanned by the all-ones vectors), with the Borel σ-algebras of the tropical metric
$d_{\mathrm{tr}}(x, y) = \max_i (x_i - y_i) - \min_i (x_i - y_i)$. Then
$W^-_p(\mu, \nu) = \inf_M W_p(\mu, M_*\nu)$, the infimum in $[0, \infty]$ over the simple
projections $M$: the tropical matrices $M \in \overline{\mathbb{R}}^{m \times n}$ (entries in
$\mathbb{R} \cup \{-\infty\}$, a real entry in every row) with $m < n$ and no two real entries in
the same column. Here $M_*\nu$ is the push-forward of $\nu$ by the map that sends the class of $x$
to the class of $Mx$, where $(Mx)_i = \max_j (M_{ij} + x_j)$, and, for probability measures
$\alpha, \beta$ on one torus,
$W_p(\alpha, \beta) = (\inf_\pi \int d_{\mathrm{tr}}(x, y)^p \, d\pi(x, y))^{1/p}$, the
infimum running over the couplings $\pi$ of $\alpha$ and $\beta$ (the probability measures on
the product with marginals $\alpha$ and $\beta$), with $1/p$ read as $0$ when $p = 0$, so that
$W_0 = 1$; for $p \ge 1$ this is the $p$-Wasserstein distance of $d_{\mathrm{tr}}$. There are
no simple projections when $m \ge n$, and the infimum over the empty set is $\infty$.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, Definition 7 and
§4.1)][talbut2024probability], where $p \in [1, \infty)$.
-/
noncomputable def projectionWasserstein (p : ℝ) (μ : ProbabilityMeasure (TropicalTorus m))
    (ν : ProbabilityMeasure (TropicalTorus n)) : ℝ≥0∞ :=
  ⨅ (M : TropicalMatrix m n) (_ : M.IsSimpleProjection), wasserstein p μ (ν.map M.toTorus)

-- Unfolding lemma (no page) for `projectionWasserstein`.
theorem projectionWasserstein_eq_iInf (p : ℝ) (μ : ProbabilityMeasure (TropicalTorus m))
    (ν : ProbabilityMeasure (TropicalTorus n)) :
    projectionWasserstein p μ ν =
      ⨅ (M : TropicalMatrix m n) (_ : M.IsSimpleProjection), wasserstein p μ (ν.map M.toTorus) :=
  (rfl)

/-- **Embedding tropical Wasserstein distance.** Let $m, n \in \mathbb{N}$, $p \in \mathbb{R}$, and
let $\mu$ and $\nu$ be probability measures on the tropical projective tori
$\mathbb{R}^m/\mathbb{R}\mathbf{1}$ and $\mathbb{R}^n/\mathbb{R}\mathbf{1}$ (the quotients by the
lines spanned by the all-ones vectors), with the Borel σ-algebras of the tropical metric
$d_{\mathrm{tr}}(x, y) = \max_i (x_i - y_i) - \min_i (x_i - y_i)$. Then
$W^+_p(\mu, \nu) = \inf \{W_p(\alpha, \nu) : M_*\alpha = \mu\}$, the infimum in $[0, \infty]$
over the simple projections $M$ and the probability measures $\alpha$ on
$\mathbb{R}^n/\mathbb{R}\mathbf{1}$ with $M_*\alpha = \mu$, an infimum over the empty set being
$\infty$. A simple projection is a tropical matrix $M \in \overline{\mathbb{R}}^{m \times n}$
(entries in $\mathbb{R} \cup \{-\infty\}$, a real entry in every row) with $m < n$ and no two real
entries in the same column, and $M_*\alpha$ is the push-forward of $\alpha$ by the map that sends
the class of $x$ to the class of $Mx$, where $(Mx)_i = \max_j (M_{ij} + x_j)$. For probability
measures $\alpha, \gamma$ on $\mathbb{R}^n/\mathbb{R}\mathbf{1}$,
$W_p(\alpha, \gamma) = (\inf_\pi \int d_{\mathrm{tr}}(x, y)^p \, d\pi(x, y))^{1/p}$, the
infimum running over the couplings $\pi$ of $\alpha$ and $\gamma$ (the probability measures on
the product with marginals $\alpha$ and $\gamma$), with $1/p$ read as $0$ when $p = 0$, so that
$W_0 = 1$; for $p \ge 1$ this is the $p$-Wasserstein distance of $d_{\mathrm{tr}}$. There are
no simple projections when $m \ge n$.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, Definition 7 and
§4.1)][talbut2024probability], where $p \in [1, \infty)$.
-/
noncomputable def embeddingWasserstein (p : ℝ) (μ : ProbabilityMeasure (TropicalTorus m))
    (ν : ProbabilityMeasure (TropicalTorus n)) : ℝ≥0∞ :=
  ⨅ (M : TropicalMatrix m n) (_ : M.IsSimpleProjection) (α : ProbabilityMeasure (TropicalTorus n))
    (_ : α.map M.toTorus = μ), wasserstein p α ν

-- Unfolding lemma (no page) for `embeddingWasserstein`.
theorem embeddingWasserstein_eq_iInf (p : ℝ) (μ : ProbabilityMeasure (TropicalTorus m))
    (ν : ProbabilityMeasure (TropicalTorus n)) :
    embeddingWasserstein p μ ν =
      ⨅ (M : TropicalMatrix m n) (_ : M.IsSimpleProjection)
        (α : ProbabilityMeasure (TropicalTorus n)) (_ : α.map M.toTorus = μ), wasserstein p α ν :=
  (rfl)

private theorem wasserstein_map_toTorus_le (M : TropicalMatrix m n) {p : ℝ} (hp : 0 ≤ p)
    (α ν : ProbabilityMeasure (TropicalTorus n)) :
    wasserstein p (α.map M.toTorus) (ν.map M.toTorus) ≤ wasserstein p α ν :=
  wasserstein_map_le_of_lipschitzWith M.lipschitzWith_toTorus M.measurable_toTorus hp α ν

private theorem projectionWasserstein_le_embeddingWasserstein {p : ℝ} (hp : 0 ≤ p)
    (μ : ProbabilityMeasure (TropicalTorus m)) (ν : ProbabilityMeasure (TropicalTorus n)) :
    projectionWasserstein p μ ν ≤ embeddingWasserstein p μ ν := by
  refine le_iInf fun M => le_iInf fun hM => le_iInf fun α => le_iInf fun hα => ?_
  calc projectionWasserstein p μ ν ≤ wasserstein p μ (ν.map M.toTorus) := iInf₂_le M hM
    _ = wasserstein p (α.map M.toTorus) (ν.map M.toTorus) := by rw [hα]
    _ ≤ wasserstein p α ν := wasserstein_map_toTorus_le M hp α ν

/- Given a coupling `π` of `μ` and `M_*ν`, glue it to the law of `(Mx, x)` under `ν` and move `x`
by the lift of `TropicalMatrix.IsSimpleProjection.exists_lift`: this gives a measure `α` with
`M_*α = μ` and a coupling of `α` and `ν` whose transport cost is at most that of `π`. This
replaces the homeomorphism of `ℝⁿ/ℝ𝟏` with `ℝᵐ/ℝ𝟏 × F_0` that Talbut et al. use. -/
private theorem TropicalMatrix.IsSimpleProjection.exists_coupling {M : TropicalMatrix m n}
    (hM : M.IsSimpleProjection) {p : ℝ} (hp : 0 ≤ p) {μ : ProbabilityMeasure (TropicalTorus m)}
    {ν : ProbabilityMeasure (TropicalTorus n)}
    (π : ProbabilityMeasure (TropicalTorus m × TropicalTorus m))
    (hπ : IsCoupling μ (ν.map M.toTorus) π) :
    ∃ α : ProbabilityMeasure (TropicalTorus n), α.map M.toTorus = μ ∧
      ∃ σ : ProbabilityMeasure (TropicalTorus n × TropicalTorus n), IsCoupling α ν σ ∧
        ∫⁻ z, edist z.1 z.2 ^ p ∂(σ : Measure (TropicalTorus n × TropicalTorus n)) ≤
          ∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (TropicalTorus m × TropicalTorus m)) := by
  obtain ⟨Φ, hΦc, hΦ1, hΦ2⟩ := hM.exists_lift
  have hf : Measurable M.toTorus := M.measurable_toTorus
  have hΦ : Measurable Φ := hΦc.measurable
  have hγm : Measurable (fun x : TropicalTorus n => (M.toTorus x, x)) := hf.prodMk measurable_id
  set γ : Measure (TropicalTorus m × TropicalTorus n) :=
    (ν : Measure (TropicalTorus n)).map (fun x => (M.toTorus x, x)) with hγ
  have : IsProbabilityMeasure γ := inferInstance
  have hglue : (π : Measure (TropicalTorus m × TropicalTorus m)).map Prod.snd =
      γ.map Prod.fst := by
    rw [← hπ.2, hγ, Measure.map_map measurable_fst hγm]
    rfl
  obtain ⟨ρ, hρp, hρ1, hρ2⟩ :=
    exists_gluing (π : Measure (TropicalTorus m × TropicalTorus m)) γ hglue
  have hh : Measurable (fun w : (TropicalTorus m × TropicalTorus m) × TropicalTorus n =>
      (w.1.2, w.2)) := measurable_fst.snd.prodMk measurable_snd
  have hg : Measurable (fun w : (TropicalTorus m × TropicalTorus m) × TropicalTorus n =>
      (Φ (w.1.1, w.2), w.2)) :=
    (hΦ.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_snd
  let σ : ProbabilityMeasure (TropicalTorus n × TropicalTorus n) :=
    ⟨ρ.map (fun w => (Φ (w.1.1, w.2), w.2)), inferInstance⟩
  have hae : ∀ᵐ w ∂ρ, M.toTorus w.2 = w.1.2 := by
    have hA : MeasurableSet {q : TropicalTorus m × TropicalTorus n | M.toTorus q.2 = q.1} :=
      (isClosed_eq (M.continuous_toTorus.comp continuous_snd) continuous_fst).measurableSet
    have h1 : ∀ᵐ q ∂γ, M.toTorus q.2 = q.1 := by
      rw [hγ, ae_map_iff hγm.aemeasurable hA]
      exact ae_of_all _ fun x => rfl
    rw [← hρ2, ae_map_iff hh.aemeasurable hA] at h1
    exact h1
  refine ⟨σ.map Prod.fst, ?_, σ, ⟨rfl, ?_⟩, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    change ((ρ.map (fun w => (Φ (w.1.1, w.2), w.2))).map Prod.fst).map M.toTorus =
      (μ : Measure (TropicalTorus m))
    rw [Measure.map_map measurable_fst hg, Measure.map_map hf (measurable_fst.comp hg), hπ.1,
      ← hρ1, Measure.map_map measurable_fst measurable_fst]
    congr 1
    funext w
    exact hΦ1 w.1.1 w.2
  · change (ν : Measure (TropicalTorus n)) =
      (ρ.map (fun w => (Φ (w.1.1, w.2), w.2))).map Prod.snd
    rw [Measure.map_map measurable_snd hg]
    have : (Prod.snd ∘ fun w : (TropicalTorus m × TropicalTorus m) × TropicalTorus n =>
        (Φ (w.1.1, w.2), w.2)) = Prod.snd ∘ (fun w => (w.1.2, w.2)) := rfl
    rw [this, ← Measure.map_map measurable_snd hh, hρ2, hγ, Measure.map_map measurable_snd hγm]
    exact Measure.map_id.symm
  · have hint : Measurable (fun z : TropicalTorus n × TropicalTorus n => edist z.1 z.2 ^ p) :=
      measurable_edist.pow_const p
    have hint' : Measurable (fun z : TropicalTorus m × TropicalTorus m => edist z.1 z.2 ^ p) :=
      measurable_edist.pow_const p
    change ∫⁻ z, edist z.1 z.2 ^ p ∂(ρ.map (fun w => (Φ (w.1.1, w.2), w.2))) ≤
      ∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (TropicalTorus m × TropicalTorus m))
    rw [lintegral_map hint hg, ← hρ1, lintegral_map hint' measurable_fst]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with w hw
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [← hw, edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hΦ2 _ _)

private theorem embeddingWasserstein_le_projectionWasserstein {p : ℝ} (hp : 0 < p)
    (μ : ProbabilityMeasure (TropicalTorus m)) (ν : ProbabilityMeasure (TropicalTorus n)) :
    embeddingWasserstein p μ ν ≤ projectionWasserstein p μ ν := by
  refine le_iInf fun M => le_iInf fun hM => ?_
  rw [wasserstein_eq_iInf hp]
  refine le_iInf fun π => le_iInf fun hπ => ?_
  obtain ⟨α, hα, σ, hσ, hcost⟩ := hM.exists_coupling hp.le π hπ
  calc embeddingWasserstein p μ ν ≤ wasserstein p α ν :=
        (iInf₂_le (f := fun (M : TropicalMatrix m n) (_ : M.IsSimpleProjection) =>
          ⨅ (α : ProbabilityMeasure (TropicalTorus n)) (_ : α.map M.toTorus = μ),
            wasserstein p α ν) M hM).trans (iInf₂_le α hα)
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(σ : Measure (TropicalTorus n × TropicalTorus n))) ^ (1 / p) :=
        wasserstein_le_of_isCoupling hp.le hσ
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (TropicalTorus m × TropicalTorus m))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hcost (one_div_nonneg.2 hp.le)

private theorem wasserstein_lt_top_of_moments {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {μ ν : ProbabilityMeasure (TropicalTorus k)}
    (hμ : ∫⁻ x, ‖x‖ₑ ^ p ∂(μ : Measure (TropicalTorus k)) < ∞)
    (hν : ∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure (TropicalTorus k)) < ∞) : wasserstein p μ ν < ∞ := by
  refine wasserstein_lt_top hp 0 ?_ ?_
  · simpa [edist_zero_left, eNorm_eq_nnNorm] using hμ
  · simpa [edist_zero_left, eNorm_eq_nnNorm] using hν

private theorem projectionWasserstein_lt_top (hmn : m < n) {p : ℝ} (hp : 1 ≤ p)
    {μ : ProbabilityMeasure (TropicalTorus m)} {ν : ProbabilityMeasure (TropicalTorus n)}
    (hμ : ∫⁻ x, ‖x‖ₑ ^ p ∂(μ : Measure (TropicalTorus m)) < ∞)
    (hν : ∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure (TropicalTorus n)) < ∞) :
    projectionWasserstein p μ ν < ∞ := by
  obtain ⟨M, hM⟩ := TropicalMatrix.exists_isSimpleProjection hmn
  exact lt_of_le_of_lt (iInf₂_le M hM) (wasserstein_lt_top_of_moments hp hμ
    (M.lintegral_enorm_rpow_map_lt_top (zero_le_one.trans hp) hν))

private theorem projectionWasserstein_le_add {p : ℝ} (hp : 1 ≤ p)
    (μ₁ μ₂ : ProbabilityMeasure (TropicalTorus m)) (ν₁ ν₂ : ProbabilityMeasure (TropicalTorus n)) :
    projectionWasserstein p μ₁ ν₁ ≤
      wasserstein p μ₁ μ₂ + projectionWasserstein p μ₂ ν₂ + wasserstein p ν₂ ν₁ := by
  have key : ∀ M : TropicalMatrix m n, M.IsSimpleProjection → projectionWasserstein p μ₁ ν₁ ≤
      wasserstein p μ₁ μ₂ + wasserstein p μ₂ (ν₂.map M.toTorus) + wasserstein p ν₂ ν₁ := by
    intro M hM
    calc projectionWasserstein p μ₁ ν₁ ≤ wasserstein p μ₁ (ν₁.map M.toTorus) := iInf₂_le M hM
      _ ≤ wasserstein p μ₁ μ₂ + wasserstein p μ₂ (ν₁.map M.toTorus) :=
          wasserstein_triangle hp _ _ _
      _ ≤ wasserstein p μ₁ μ₂ + (wasserstein p μ₂ (ν₂.map M.toTorus) +
            wasserstein p (ν₂.map M.toTorus) (ν₁.map M.toTorus)) := by
          gcongr
          exact wasserstein_triangle hp _ _ _
      _ ≤ wasserstein p μ₁ μ₂ + (wasserstein p μ₂ (ν₂.map M.toTorus) + wasserstein p ν₂ ν₁) := by
          gcongr
          exact wasserstein_map_toTorus_le M (zero_le_one.trans hp) ν₂ ν₁
      _ = _ := by rw [add_assoc]
  calc projectionWasserstein p μ₁ ν₁ ≤ ⨅ (M : TropicalMatrix m n) (_ : M.IsSimpleProjection),
        (wasserstein p μ₁ μ₂ + wasserstein p μ₂ (ν₂.map M.toTorus) + wasserstein p ν₂ ν₁) :=
      le_iInf₂ key
    _ = wasserstein p μ₁ μ₂ + projectionWasserstein p μ₂ ν₂ + wasserstein p ν₂ ν₁ := by
      simp only [projectionWasserstein, ENNReal.add_iInf, ENNReal.iInf_add]

private theorem abs_toReal_projectionWasserstein_sub_le (hmn : m < n) {p : ℝ} (hp : 1 ≤ p)
    {μ₁ μ₂ : ProbabilityMeasure (TropicalTorus m)} {ν₁ ν₂ : ProbabilityMeasure (TropicalTorus n)}
    (hμ₁ : ∫⁻ x, ‖x‖ₑ ^ p ∂(μ₁ : Measure (TropicalTorus m)) < ∞)
    (hμ₂ : ∫⁻ x, ‖x‖ₑ ^ p ∂(μ₂ : Measure (TropicalTorus m)) < ∞)
    (hν₁ : ∫⁻ x, ‖x‖ₑ ^ p ∂(ν₁ : Measure (TropicalTorus n)) < ∞)
    (hν₂ : ∫⁻ x, ‖x‖ₑ ^ p ∂(ν₂ : Measure (TropicalTorus n)) < ∞) :
    |(projectionWasserstein p μ₁ ν₁).toReal - (projectionWasserstein p μ₂ ν₂).toReal| ≤
      (wasserstein p μ₁ μ₂).toReal + (wasserstein p ν₁ ν₂).toReal := by
  have hWμ := (wasserstein_lt_top_of_moments hp hμ₁ hμ₂).ne
  have hWν := (wasserstein_lt_top_of_moments hp hν₁ hν₂).ne
  have h₁ := (projectionWasserstein_lt_top hmn hp hμ₁ hν₁).ne
  have h₂ := (projectionWasserstein_lt_top hmn hp hμ₂ hν₂).ne
  have e₁ := projectionWasserstein_le_add hp μ₁ μ₂ ν₁ ν₂
  have e₂ := projectionWasserstein_le_add hp μ₂ μ₁ ν₂ ν₁
  rw [wasserstein_comm p ν₂ ν₁] at e₁
  rw [wasserstein_comm p μ₂ μ₁] at e₂
  have e₁' := ENNReal.toReal_mono (by finiteness) e₁
  have e₂' := ENNReal.toReal_mono (by finiteness) e₂
  rw [ENNReal.toReal_add (by finiteness) hWν, ENNReal.toReal_add hWμ h₂] at e₁'
  rw [ENNReal.toReal_add (by finiteness) hWν, ENNReal.toReal_add hWμ h₁] at e₂'
  rw [abs_sub_le_iff]
  constructor <;> linarith

private theorem tendsto_projectionWasserstein_empirical (hmn : m < n) {p : ℝ} (hp : 1 ≤ p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → TropicalTorus m} {Y : ℕ → Ω → TropicalTorus n}
    (hXm : ∀ i, Measurable (X i)) (hXi : iIndepFun X P) (hXd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hYm : ∀ i, Measurable (Y i)) (hYi : iIndepFun Y P) (hYd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {μ : ProbabilityMeasure (TropicalTorus m)} {ν : ProbabilityMeasure (TropicalTorus n)}
    (hXμ : P.map (X 0) = μ) (hYν : P.map (Y 0) = ν)
    (hμ : ∫⁻ x, ‖x‖ₑ ^ p ∂(μ : Measure (TropicalTorus m)) < ∞)
    (hν : ∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure (TropicalTorus n)) < ∞)
    (F : ℕ → Ω → ProbabilityMeasure (TropicalTorus m))
    (G : ℕ → Ω → ProbabilityMeasure (TropicalTorus n))
    (hF : ∀ r ω, (F r ω : Measure (TropicalTorus m)) =
      ((r + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (r + 1), Measure.dirac (X i ω))
    (hG : ∀ s ω, (G s ω : Measure (TropicalTorus n)) =
      ((s + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (s + 1), Measure.dirac (Y i ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun rs : ℕ × ℕ => projectionWasserstein p (F rs.1 ω) (G rs.2 ω))
      (atTop ×ˢ atTop) (𝓝 (projectionWasserstein p μ ν)) := by
  have hF0 := MathlibExt.Probability.Statistics.BootstrapWanted.tendsto_wasserstein_empirical hp
    hXm hXi hXd μ hXμ hμ F hF
  have hG0 := MathlibExt.Probability.Statistics.BootstrapWanted.tendsto_wasserstein_empirical hp
    hYm hYi hYd ν hYν hν G hG
  filter_upwards [hF0, hG0] with ω hω₁ hω₂
  have ha : Tendsto (fun rs : ℕ × ℕ => wasserstein p (F rs.1 ω) μ + wasserstein p (G rs.2 ω) ν)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (hω₁.comp tendsto_fst).add (hω₂.comp tendsto_snd)
  rw [ENNReal.tendsto_nhds (projectionWasserstein_lt_top hmn hp hμ hν).ne]
  intro ε hε
  filter_upwards [(ENNReal.tendsto_nhds ENNReal.zero_ne_top).1 ha ε hε] with rs hrs
  have hle : wasserstein p (F rs.1 ω) μ + wasserstein p (G rs.2 ω) ν ≤ ε := by
    simpa using hrs.2
  constructor
  · have e := projectionWasserstein_le_add hp μ (F rs.1 ω) ν (G rs.2 ω)
    rw [wasserstein_comm p μ (F rs.1 ω)] at e
    calc projectionWasserstein p μ ν - ε
        ≤ projectionWasserstein p μ ν -
          (wasserstein p (F rs.1 ω) μ + wasserstein p (G rs.2 ω) ν) := tsub_le_tsub_left hle _
      _ ≤ projectionWasserstein p (F rs.1 ω) (G rs.2 ω) := by
        rw [tsub_le_iff_right]
        calc projectionWasserstein p μ ν ≤ _ := e
          _ = _ := by ring
  · have e := projectionWasserstein_le_add hp (F rs.1 ω) μ (G rs.2 ω) ν
    rw [wasserstein_comm p ν (G rs.2 ω)] at e
    calc projectionWasserstein p (F rs.1 ω) (G rs.2 ω)
        ≤ _ := e
      _ = projectionWasserstein p μ ν +
          (wasserstein p (F rs.1 ω) μ + wasserstein p (G rs.2 ω) ν) := by ring
      _ ≤ projectionWasserstein p μ ν + ε := by gcongr

private theorem projectionWasserstein_eq_zero {p : ℝ} (hp : 0 < p) {M : TropicalMatrix m n}
    (hM : M.IsSimpleProjection) {μ : ProbabilityMeasure (TropicalTorus m)}
    {ν : ProbabilityMeasure (TropicalTorus n)} (h : μ = ν.map M.toTorus) :
    projectionWasserstein p μ ν = 0 :=
  le_antisymm ((iInf₂_le M hM).trans (by rw [h, wasserstein_self hp])) bot_le

end Distances

/-! ### The main theorem -/

universe u

/-- **Projection and embedding tropical Wasserstein distances agree.** Let $m, n \in \mathbb{N}$.
For $k \in \mathbb{N}$, the tropical projective torus $\mathbb{R}^k/\mathbb{R}\mathbf{1}$ is the
quotient of $\mathbb{R}^k$ that identifies $x$ with $x + a\mathbf{1}$ for every $a \in \mathbb{R}$;
it carries the tropical metric
$d_{\mathrm{tr}}(x, y) = \max_i (x_i - y_i) - \min_i (x_i - y_i)$ (and $0$ when $k = 0$) and its
Borel σ-algebra. A tropical matrix $M \in \overline{\mathbb{R}}^{m \times n}$ has entries $M_{ij}$
in $\overline{\mathbb{R}} = \mathbb{R} \cup \{-\infty\}$ and a real entry in every row; it acts by
$(Mx)_i = \max_j (M_{ij} + x_j)$, with $-\infty + a = -\infty$, and its map
$\mathbb{R}^n/\mathbb{R}\mathbf{1} \to \mathbb{R}^m/\mathbb{R}\mathbf{1}$, also written $M$, sends
the class of $x$ to the class of $Mx$; $M_*$ is the push-forward by this map. $M$ is a simple
projection when $m < n$ and no column of $M$ has two real entries. For $p \in \mathbb{R}$ and
probability measures $\alpha, \beta$ on one torus,
$W_p(\alpha, \beta) = (\inf_\pi \int d_{\mathrm{tr}}(x, y)^p \, d\pi(x, y))^{1/p}$, the infimum
running over the couplings $\pi$ of $\alpha$ and $\beta$, with $1/p$ read as $0$ when $p = 0$ (so
that $W_0 = 1$); for $p \ge 1$ this is the $p$-Wasserstein distance. For probability measures
$\mu$ on $\mathbb{R}^m/\mathbb{R}\mathbf{1}$ and $\nu$ on $\mathbb{R}^n/\mathbb{R}\mathbf{1}$,
$W^-_p(\mu, \nu) = \inf_M W_p(\mu, M_*\nu)$ and
$W^+_p(\mu, \nu) = \inf \{W_p(\alpha, \nu) : M_*\alpha = \mu\}$ are the projection and embedding
distances, both infima in $[0, \infty]$ over the simple projections $M$ (and, for $W^+_p$, over
the probability measures $\alpha$ on $\mathbb{R}^n/\mathbb{R}\mathbf{1}$), an infimum over the
empty set being $\infty$; there are no simple projections when $m \ge n$. A
probability measure $\mu$ has finite $p$-th moment when
$\int d_{\mathrm{tr}}(0, x)^p \, d\mu(x) < \infty$, where $0$ is the class of the zero vector. For
$y \in \mathbb{R}^m/\mathbb{R}\mathbf{1}$ and an $n$-tuple $S = (S_1, \dots, S_n)$ of subsets of
$\{1, \dots, m\}$, the cell $C_y^S$ of the fibre $M^{-1}(y)$ is the set of its points whose type
contains $S$, the type of $x \in \mathbb{R}^n$ being the tuple $(T_1, \dots, T_n)$ in which $T_j$
is the set of the rows $i$ with $(Mx)_i = M_{ij} + x_j$. A maximal cell of $M^{-1}(y)$ is a
nonempty cell $C_y^S$, with $S$ covering $\{1, \dots, m\}$, that no cell $C_y^T$ with $T$ covering
$\{1, \dots, m\}$ strictly contains; the dimension of a nonempty cell is that of its affine hull,
that is, of the linear span of the differences of its points.

1. The map of a tropical matrix never increases the tropical distance:
   $d_{\mathrm{tr}}(Mx, My) \le d_{\mathrm{tr}}(x, y)$ for all
   $x, y \in \mathbb{R}^n/\mathbb{R}\mathbf{1}$. For $p \ge 0$,
   $W_p(M_*\alpha, M_*\nu) \le W_p(\alpha, \nu)$ for all probability measures $\alpha, \nu$ on
   $\mathbb{R}^n/\mathbb{R}\mathbf{1}$, and $M_*\nu$ has finite $p$-th moment whenever $\nu$ has.
2. Let $1 \le m < n$. A tropical matrix $M \in \overline{\mathbb{R}}^{m \times n}$ is a simple
   projection exactly when, for each $y \in \mathbb{R}^m/\mathbb{R}\mathbf{1}$, the fibre
   $M^{-1}(y)$ has only maximal cells of dimension $n - m$.
3. For $p > 0$ and all probability measures $\mu$ on $\mathbb{R}^m/\mathbb{R}\mathbf{1}$ and $\nu$
   on $\mathbb{R}^n/\mathbb{R}\mathbf{1}$, $W^-_p(\mu, \nu) = W^+_p(\mu, \nu)$. If $m < n$,
   $p \ge 1$ and $\mu, \nu$ have finite $p$-th moments, this common value is finite.
4. Let $m < n$ and $p \ge 1$. For probability measures $\mu_1, \mu_2$ on
   $\mathbb{R}^m/\mathbb{R}\mathbf{1}$ and $\nu_1, \nu_2$ on
   $\mathbb{R}^n/\mathbb{R}\mathbf{1}$ with finite $p$-th moments,
   $|W^-_p(\mu_1, \nu_1) - W^-_p(\mu_2, \nu_2)| \le W_p(\mu_1, \mu_2) + W_p(\nu_1, \nu_2)$, all of
   these values being finite. If $X_0, X_1, \dots$ are independent
   $\mathbb{R}^m/\mathbb{R}\mathbf{1}$-valued random variables with common law $\mu$ and
   $Y_0, Y_1, \dots$ are independent $\mathbb{R}^n/\mathbb{R}\mathbf{1}$-valued random variables
   with common law $\nu$, where $\mu$ and $\nu$ have finite $p$-th moments, and $\hat\mu_r$ and
   $\hat\nu_s$ are the empirical measures of $X_0, \dots, X_r$ and of $Y_0, \dots, Y_s$, then
   almost surely $W^-_p(\hat\mu_r, \hat\nu_s) \to W^-_p(\mu, \nu)$ as $\min(r, s) \to \infty$.
   Finally, for $p > 0$, $W^-_p(\mu, \nu) = 0$ whenever $\mu = M_*\nu$ for a simple projection
   $M$.

Source: [R. Talbut, D. Tramontano, Y. Cao, M. Drton and A. Monod, *Probability metrics for
tropical spaces of different dimensions* (arXiv:2307.02846v2, Definition 7 and §4.1 for the
distances, Proposition 9, Lemma 16, Proposition 19, Remark 20, Corollary 21, Theorem 22,
Remark 24, Proposition 25 and Corollary 26)][talbut2024probability]. There Definition 7 takes
$p \in [1, \infty)$; Proposition 19 bounds $W_p$ under simple projections for measures with finite
$p$-th moments, and Remark 20 notes that its proof works for every tropical matrix map;
Corollary 21 shows that push-forwards by simple projections keep finite $p$-th moments;
Theorem 22 gives item 3 for $p \ge 1$ and measures with finite $p$-th moments; Corollary 26 states
the consistency of the plug-in value on empirical measures of independent samples; at Remark 24
it is noted that the distance can vanish when one measure is a push-forward of the other; and the
cells of Lemma 16 are built from the first row of $M$ (proof of Lemma 13), which presupposes
$m \ge 1$. The Wasserstein bound for all probability measures, the moment bound for every tropical
matrix and $p \ge 0$, item 3 for $p > 0$ and all probability measures, the almost sure
convergence and the vanishing statement are derived here.
-/
theorem projection_embedding_tropicalWasserstein (m n : ℕ) :
    (∀ (M : TropicalMatrix m n) (x y : TropicalTorus n),
        dist (M.toTorus x) (M.toTorus y) ≤ dist x y) ∧
    (∀ (M : TropicalMatrix m n) (p : ℝ), 0 ≤ p → ∀ α ν : ProbabilityMeasure (TropicalTorus n),
        wasserstein p (α.map M.toTorus) (ν.map M.toTorus) ≤ wasserstein p α ν) ∧
    (∀ (M : TropicalMatrix m n) (p : ℝ), 0 ≤ p → ∀ ν : ProbabilityMeasure (TropicalTorus n),
        ∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure (TropicalTorus n)) < ∞ →
        ∫⁻ y, ‖y‖ₑ ^ p ∂((ν.map M.toTorus : ProbabilityMeasure (TropicalTorus m)) :
          Measure (TropicalTorus m)) < ∞) ∧
    (m < n → 0 < m → ∀ M : TropicalMatrix m n, M.IsSimpleProjection ↔
        ∀ (y : TropicalTorus m) (S : Fin n → Finset (Fin m)), M.IsMaximalFibreCell y S →
          Module.finrank ℝ (vectorSpan ℝ (M.fibreCell y S)) = n - m) ∧
    (∀ p : ℝ, 0 < p → ∀ (μ : ProbabilityMeasure (TropicalTorus m))
        (ν : ProbabilityMeasure (TropicalTorus n)),
        projectionWasserstein p μ ν = embeddingWasserstein p μ ν) ∧
    (m < n → ∀ p : ℝ, 1 ≤ p → ∀ (μ : ProbabilityMeasure (TropicalTorus m))
        (ν : ProbabilityMeasure (TropicalTorus n)),
        ∫⁻ x, ‖x‖ₑ ^ p ∂(μ : Measure (TropicalTorus m)) < ∞ →
        ∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure (TropicalTorus n)) < ∞ →
        projectionWasserstein p μ ν < ∞) ∧
    (m < n → ∀ p : ℝ, 1 ≤ p → ∀ (μ₁ μ₂ : ProbabilityMeasure (TropicalTorus m))
        (ν₁ ν₂ : ProbabilityMeasure (TropicalTorus n)),
        ∫⁻ x, ‖x‖ₑ ^ p ∂(μ₁ : Measure (TropicalTorus m)) < ∞ →
        ∫⁻ x, ‖x‖ₑ ^ p ∂(μ₂ : Measure (TropicalTorus m)) < ∞ →
        ∫⁻ x, ‖x‖ₑ ^ p ∂(ν₁ : Measure (TropicalTorus n)) < ∞ →
        ∫⁻ x, ‖x‖ₑ ^ p ∂(ν₂ : Measure (TropicalTorus n)) < ∞ →
        |(projectionWasserstein p μ₁ ν₁).toReal - (projectionWasserstein p μ₂ ν₂).toReal| ≤
          (wasserstein p μ₁ μ₂).toReal + (wasserstein p ν₁ ν₂).toReal) ∧
    (m < n → ∀ p : ℝ, 1 ≤ p → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (X : ℕ → Ω → TropicalTorus m) (Y : ℕ → Ω → TropicalTorus n)
        (μ : ProbabilityMeasure (TropicalTorus m)) (ν : ProbabilityMeasure (TropicalTorus n))
        (F : ℕ → Ω → ProbabilityMeasure (TropicalTorus m))
        (G : ℕ → Ω → ProbabilityMeasure (TropicalTorus n)),
        (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, IdentDistrib (X i) (X 0) P P) →
        (∀ i, Measurable (Y i)) → iIndepFun Y P → (∀ i, IdentDistrib (Y i) (Y 0) P P) →
        P.map (X 0) = μ → P.map (Y 0) = ν →
        ∫⁻ x, ‖x‖ₑ ^ p ∂(μ : Measure (TropicalTorus m)) < ∞ →
        ∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure (TropicalTorus n)) < ∞ →
        (∀ r ω, (F r ω : Measure (TropicalTorus m)) =
          ((r + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (r + 1), Measure.dirac (X i ω)) →
        (∀ s ω, (G s ω : Measure (TropicalTorus n)) =
          ((s + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (s + 1), Measure.dirac (Y i ω)) →
        ∀ᵐ ω ∂P, Tendsto (fun rs : ℕ × ℕ => projectionWasserstein p (F rs.1 ω) (G rs.2 ω))
          (atTop ×ˢ atTop) (𝓝 (projectionWasserstein p μ ν))) ∧
    (∀ p : ℝ, 0 < p → ∀ M : TropicalMatrix m n, M.IsSimpleProjection →
        ∀ (μ : ProbabilityMeasure (TropicalTorus m)) (ν : ProbabilityMeasure (TropicalTorus n)),
          μ = ν.map M.toTorus → projectionWasserstein p μ ν = 0) :=
  ⟨fun M x y => M.dist_toTorus_le x y,
    fun M _ hp α ν => wasserstein_map_toTorus_le M hp α ν,
    fun M _ hp _ hν => M.lintegral_enorm_rpow_map_lt_top hp hν,
    fun hmn hm M => TropicalMatrix.isSimpleProjection_iff_finrank (M := M) hmn hm,
    fun _ hp μ ν => le_antisymm (projectionWasserstein_le_embeddingWasserstein hp.le μ ν)
      (embeddingWasserstein_le_projectionWasserstein hp μ ν),
    fun hmn _ hp _ _ hμ hν => projectionWasserstein_lt_top hmn hp hμ hν,
    fun hmn _ hp _ _ _ _ hμ₁ hμ₂ hν₁ hν₂ =>
      abs_toReal_projectionWasserstein_sub_le hmn hp hμ₁ hμ₂ hν₁ hν₂,
    fun hmn _ hp _ _ _ _ _ _ _ _ F G hXm hXi hXd hYm hYi hYd hXμ hYν hμ hν hF hG =>
      tendsto_projectionWasserstein_empirical hmn hp hXm hXi hXd hYm hYi hYd hXμ hYν hμ hν F G
        hF hG,
    fun _ hp _ hM _ _ h => projectionWasserstein_eq_zero hp hM h⟩

end MathlibExt.MeasureTheory.OptimalTransport.TropicalWasserstein

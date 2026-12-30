/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedSimplicialFaceLaws
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron

/-!
# Local spectral expanders

A pure weighted complex of dimension `d` is a local spectral expander when the links of its
faces of dimension at most `d - 2`, the empty face included, are connected and the random walks
on their underlying graphs have small nontrivial eigenvalues. The one-sided condition bounds the
second largest eigenvalue; the two-sided condition bounds the absolute value of every nontrivial
eigenvalue.

Faces are indexed by cardinality, so a face of dimension `i` has `k = i + 1` vertices and
`-1 ≤ i ≤ d - 2` reads `k < d`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.PureWeightedComplex

open Filter
open MetaMathlibExt.Matrix (IsSupportIrreducible)
open RationalSimplicialHomologyShared (facesOfCard)

/-- **Second largest eigenvalue.** For a linear endomorphism $T$ of a finite-dimensional real
vector space, list the real roots of its characteristic polynomial in decreasing order, each
repeated as often as its multiplicity. The second largest eigenvalue $\lambda_2(T)$ is the second
entry of this list, so it equals the first entry when that root is repeated. It is $0$ by
convention when the list has fewer than two entries. -/
def secondEigenvalue {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : Module.End ℝ V) : ℝ :=
  (T.charpoly.roots.sort (· ≥ ·)).getD 1 0

/-- **Underlying graph of a complex.** For a finite family $L$ of finite subsets of $\mathbb N$,
the simple graph whose vertices are the one-element members of $L$, two distinct vertices
$\{a\}$ and $\{b\}$ being adjacent exactly when $\{a,b\} \in L$. For a simplicial complex this is
its $1$-skeleton. -/
def underlyingGraph (L : Finset (Finset ℕ)) : SimpleGraph (facesOfCard L 1) :=
  SimpleGraph.fromRel fun u v => u.val ∪ v.val ∈ L

variable {K : Finset (Finset ℕ)} {d : ℕ}

/-- **One-sided local spectral expander.** Let $X$ be a pure weighted complex of dimension $d$:
a finite family of finite subsets of $\mathbb N$ closed under taking subsets, each of whose
members lies in a top face, that is a member with $d+1$ elements, together with a probability
distribution giving every top face positive mass. For a real number $\lambda$, $X$ is a one-sided
$\lambda$-local spectral expander when $0 \le \lambda < 1$ and, for every face $\tau$ of dimension
$i$ with $-1 \le i \le d-2$, the underlying graph of the link $X_\tau$ is connected and the second
largest eigenvalue of its random-walk operator $M_\tau$ satisfies $\lambda_2(M_\tau) \le \lambda$.

The link $X_\tau$ consists of the differences $\sigma \setminus \tau$ over the faces
$\sigma \supseteq \tau$, and its underlying graph joins two of its vertices when they span an edge
of $X_\tau$. Its top faces are weighted by the distribution of $X$ conditioned on containing
$\tau$, and an edge by the probability that it is a uniformly chosen pair of vertices of a random
top face of $X_\tau$. The operator $M_\tau$ sends a real function $f$ on the vertices to
$u \mapsto \sum_v p(u,v) f(v)$, where $p(u,v)$ is the weight of the edge $\{u,v\}$ divided by the
total weight of the edges at $u$, and is $0$ when $\{u,v\}$ is not an edge. Its eigenvalues are
counted with multiplicity.

The empty face has dimension $-1$ and link $X$, so for $d \ge 1$ the condition covers the graph of
$X$ itself. For $d = 0$ there is no face $\tau$ to check and only $0 \le \lambda < 1$ remains.

Source:
- I. Oppenheim, *Local spectral expansion approach to high dimensional expanders Part I: Descent
  of spectral gaps*, Discrete & Computational Geometry 59 (2018) 293-330, arXiv:1709.04431
  (not read; unverified).
- [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement expanders*
  (FOCS 2017, ECCC TR17-089)][dinur2017agreement] (not read; unverified).
- [T. Kaufman and D. Mass, *High dimensional random walks and colorful expansion*
  (ITCS 2017, arXiv:1604.02947)][kaufman2017colorful] (not read; unverified).
- A. Lubotzky, *High dimensional expanders*, Proceedings of the ICM (2018), arXiv:1712.02526
  (not read; unverified). -/
def IsOneSidedLocalSpectralExpander (X : PureWeightedComplex K d) (lam : ℝ) : Prop :=
  lam ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ (k : ℕ) (hk : k < d) (τ : facesOfCard K k),
    (underlyingGraph (RationalSimplicialHomologyShared.link K τ.val)).Connected ∧
      secondEigenvalue (Matrix.toLin' (X.link τ hk).operator) ≤ lam

/-- **Two-sided local spectral expander.** A pure weighted complex $X$ of dimension $d$, on a
finite family of finite subsets of $\mathbb N$, is a two-sided $\lambda$-local spectral expander,
for a real number $\lambda$, when it is a one-sided $\lambda$-local spectral expander and moreover,
for every face $\tau$ of dimension $i$ with $-1 \le i \le d-2$, every nontrivial eigenvalue $\mu$ of
$M_\tau$ satisfies $|\mu| \le \lambda$. As in the one-sided condition, $M_\tau$ is the random-walk
operator on the underlying graph of the link $X_\tau$, a step from a vertex going along an edge
with probability proportional to its weight. That condition includes $0 \le \lambda < 1$ and the
connectedness of these graphs. The nontrivial eigenvalues are the real eigenvalues other than
$1$, which is the eigenvalue of the constant functions.

For $d = 0$ there is no face $\tau$ to check and only $0 \le \lambda < 1$ remains.

Source:
- I. Oppenheim, *Local spectral expansion approach to high dimensional expanders Part I: Descent
  of spectral gaps*, Discrete & Computational Geometry 59 (2018) 293-330, arXiv:1709.04431
  (not read; unverified).
- [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement expanders*
  (FOCS 2017, ECCC TR17-089)][dinur2017agreement] (not read; unverified).
- [T. Kaufman and D. Mass, *High dimensional random walks and colorful expansion*
  (ITCS 2017, arXiv:1604.02947)][kaufman2017colorful] (not read; unverified).
- A. Lubotzky, *High dimensional expanders*, Proceedings of the ICM (2018), arXiv:1712.02526
  (not read; unverified). -/
def IsTwoSidedLocalSpectralExpander (X : PureWeightedComplex K d) (lam : ℝ) : Prop :=
  X.IsOneSidedLocalSpectralExpander lam ∧ ∀ (k : ℕ) (hk : k < d) (τ : facesOfCard K k) (μ : ℝ),
    Module.End.HasEigenvalue (Matrix.toLin' (X.link τ hk).operator) μ → μ ≠ 1 → |μ| ≤ lam

/-- **Bounded-degree high-dimensional expanders.** Let $X_0, X_1, \dots$ be pure weighted complexes
of one dimension $d$, each on a finite family of finite subsets of $\mathbb N$. They form a family
of bounded-degree high-dimensional expanders when

- the number of vertices $|X_n(0)|$ tends to infinity with $n$;
- there is one real number $\lambda$, with $0 \le \lambda < 1$, such that every $X_n$ is a one-sided
  $\lambda$-local spectral expander;
- there is one natural number $C$ such that, for every $n$, every vertex of $X_n$ lies in at most
  $C$ faces with $d+1$ elements, the top faces.

The spectral condition is the one-sided one, which a two-sided $\lambda$-local spectral expander
satisfies by definition. For $d = 0$ it holds for every $X_n$ and each vertex is the only top face
containing it, so only the first requirement remains.

Source:
- I. Oppenheim, *Local spectral expansion approach to high dimensional expanders Part I: Descent
  of spectral gaps*, Discrete & Computational Geometry 59 (2018) 293-330, arXiv:1709.04431
  (not read; unverified).
- [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement expanders*
  (FOCS 2017, ECCC TR17-089)][dinur2017agreement] (not read; unverified).
- [T. Kaufman and D. Mass, *High dimensional random walks and colorful expansion*
  (ITCS 2017, arXiv:1604.02947)][kaufman2017colorful] (not read; unverified).
- A. Lubotzky, *High dimensional expanders*, Proceedings of the ICM (2018), arXiv:1712.02526
  (not read; unverified). -/
def IsBoundedDegreeExpanderFamily {K : ℕ → Finset (Finset ℕ)}
    (X : ∀ n, PureWeightedComplex (K n) d) : Prop :=
  Tendsto (fun n => (facesOfCard (K n) 1).card) atTop atTop ∧
    (∃ lam, ∀ n, (X n).IsOneSidedLocalSpectralExpander lam) ∧
    ∃ C : ℕ, ∀ n, ∀ v ∈ facesOfCard (K n) 1,
      ((facesOfCard (K n) (d + 1)).filter (v ⊆ ·)).card ≤ C

-- Balance the walk by the square roots of its stationary weights: the result is symmetric and has
-- the same characteristic polynomial, whose roots are therefore all real.
private theorem card_roots_charpoly {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    {w : α → ℝ} (hw : ∀ u, 0 < w u) (hrev : ∀ u v, w u * M u v = w v * M v u) :
    M.charpoly.roots.card = Fintype.card α := by
  let s : α → ℝ := fun u => √(w u)
  have hs (u : α) : s u ≠ 0 := (Real.sqrt_pos.mpr (hw u)).ne'
  let S := Matrix.diagonal s * M * Matrix.diagonal fun u => (s u)⁻¹
  have hS : S.IsHermitian := by
    ext u v
    simp only [S, Matrix.conjTranspose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      star_trivial]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (hs u) (hs v)]
    linear_combination M v u * Real.mul_self_sqrt (hw v).le -
      M u v * Real.mul_self_sqrt (hw u).le - hrev u v
  have hc : S.charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hs _), Matrix.diagonal_one, Matrix.one_mul]
  rw [← hc, Polynomial.splits_iff_card_roots.mp hS.splits_charpoly,
    Matrix.charpoly_natDegree_eq_dim]

-- The eigenvalue one of an irreducible reversible walk is the largest one and is a simple root, so
-- the second entry of the decreasing list of eigenvalues is the first one other than one.
private theorem isGreatest_of_reversible {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {M : Matrix α α ℝ} {w : α → ℝ} (hM : ∀ u v, 0 ≤ M u v) (hrow : ∀ u, ∑ v, M u v = 1)
    (hw : ∀ u, 0 < w u) (hrev : ∀ u v, w u * M u v = w v * M v u)
    (hirr : IsSupportIrreducible M) :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' M) μ ∧ μ ≠ 1}
      (secondEigenvalue (Matrix.toLin' M)) := by
  let T : Module.End ℝ (α → ℝ) := Matrix.toLin' M
  have hmem (μ : ℝ) : μ ∈ T.charpoly.roots.sort (· ≥ ·) ↔ T.HasEigenvalue μ := by
    rw [Multiset.mem_sort, Polynomial.mem_roots T.charpoly_monic.ne_zero,
      T.hasEigenvalue_iff_isRoot_charpoly]
  have hle (μ : ℝ) (hμ : T.HasEigenvalue μ) : μ ≤ 1 := by
    obtain ⟨u, hu⟩ := eigenvalue_mem_ball hμ
    have h := (abs_le.mp (Metric.mem_closedBall.mp hu)).2
    simp only [Real.norm_of_nonneg (hM u _)] at h
    linarith [hrow u, Finset.add_sum_erase Finset.univ (M u) (Finset.mem_univ u)]
  have hcount : (T.charpoly.roots.sort (· ≥ ·)).count 1 = 1 := by
    rw [← Multiset.coe_count, Multiset.sort_eq, Polynomial.count_roots, Matrix.charpoly_toLin']
    refine hirr.rootMultiplicity_charpoly_eq_one (fun u v _ => hM u v) hw (fun _ => zero_lt_one)
      (v := 1) ?_ ?_
    · ext u
      simp [Matrix.mulVec, dotProduct, hrow]
    · ext v
      simp only [Matrix.vecMul, dotProduct, hrev _ v, ← Finset.mul_sum, hrow, mul_one, one_smul]
  have hone : 1 ∈ T.charpoly.roots.sort (· ≥ ·) := List.count_pos_iff.mp (hcount ▸ one_pos)
  have hlen : 1 < (T.charpoly.roots.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort, Matrix.charpoly_toLin', card_roots_charpoly hw hrev]
    exact Fintype.one_lt_card
  have hsort := T.charpoly.roots.pairwise_sort (· ≥ ·)
  change IsGreatest {μ : ℝ | T.HasEigenvalue μ ∧ μ ≠ 1} ((T.charpoly.roots.sort (· ≥ ·)).getD 1 0)
  simp only [← hmem] at hle ⊢
  -- The list is `1 :: b :: t` with `b` different from `1`.
  match T.charpoly.roots.sort (· ≥ ·), hle, hone, hcount, hlen, hsort with
  | a :: b :: t, hle, hone, hcount, _, hsort =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hsort
    have ha₁ : a = 1 := le_antisymm (hle a List.mem_cons_self) <| by
      rcases List.mem_cons.mp hone with h | h
      · exact h.le
      · exact ha 1 h
    subst ha₁
    refine ⟨⟨by simp, ?_⟩, fun μ ⟨hμ, hμ₁⟩ => ?_⟩
    · rintro (rfl : b = 1)
      simp at hcount
    · rcases List.mem_cons.mp ((List.mem_cons.mp hμ).resolve_left hμ₁) with rfl | h
      · exact le_rfl
      · exact (List.pairwise_cons.mp hb).1 μ h

variable {k : ℕ}

-- The weights of the edges at a vertex have a positive finite sum, by which the corresponding row
-- of the walk is normalized.
private theorem exists_reversing_weights (X : PureWeightedComplex K d) (hk : k < d)
    (τ : facesOfCard K k) :
    ∃ w : facesOfCard (RationalSimplicialHomologyShared.link K τ.val) 1 → ℝ, (∀ u, 0 < w u) ∧
      ∀ u v, w u * (X.link τ hk).operator u v = ((X.link τ hk).graph u v).toReal := by
  let Z := X.link τ hk
  have hZ (u v) : Z.walk u v = Z.graph u v * (∑' t, Z.graph u t)⁻¹ := rfl
  have hsum (u) : ∑' t, Z.graph u t ≠ 0 ∧ ∑' t, Z.graph u t ≠ ⊤ := by
    obtain ⟨v, hv⟩ := (Z.walk u).support_nonempty
    rw [PMF.mem_support_iff, hZ] at hv
    exact ⟨fun h => left_ne_zero_of_mul hv (tsum_eq_zero_iff.mp h v),
      fun h => right_ne_zero_of_mul hv (by rw [h, ENNReal.inv_top])⟩
  refine ⟨fun u => (∑' t, Z.graph u t).toReal,
    fun u => ENNReal.toReal_pos (hsum u).1 (hsum u).2, fun u v => ?_⟩
  change _ * (Z.walk u v).toReal = _
  rw [hZ, ← ENNReal.toReal_mul, mul_left_comm, ENNReal.mul_inv_cancel (hsum u).1 (hsum u).2,
    mul_one]

/-- **The second eigenvalue of a connected link is its largest nontrivial eigenvalue.** Let $X$ be
a pure weighted complex of dimension $d$ and $\tau$ a face of $X$ with $k < d$ vertices, the empty
face included, and suppose that the underlying graph of the link $X_\tau$ is connected. Let
$M_\tau$ be the random-walk operator on that graph. Then its second largest eigenvalue
$\lambda_2(M_\tau)$, counted with multiplicity, is an eigenvalue of $M_\tau$ other than $1$, and
every real eigenvalue of $M_\tau$ other than $1$ is at most $\lambda_2(M_\tau)$. Thus the condition
$\lambda_2(M_\tau) \le \lambda$ of a one-sided $\lambda$-local spectral expander says exactly that
every nontrivial eigenvalue of $M_\tau$ is at most $\lambda$. The proof is derived here in Lean. -/
theorem isGreatest_secondEigenvalue_link (X : PureWeightedComplex K d) (hk : k < d)
    (τ : facesOfCard K k)
    (hG : (underlyingGraph (RationalSimplicialHomologyShared.link K τ.val)).Connected) :
    IsGreatest
      {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' (X.link τ hk).operator) μ ∧ μ ≠ 1}
      (secondEigenvalue (Matrix.toLin' (X.link τ hk).operator)) := by
  let Z := X.link τ hk
  obtain ⟨w, hw, hwZ⟩ := X.exists_reversing_weights hk τ
  have hnonneg (u v) : 0 ≤ Z.operator u v := ENNReal.toReal_nonneg
  have hrow (u) : ∑ v, Z.operator u v = 1 := by
    have h := (Z.walk u).tsum_coe
    rw [tsum_fintype] at h
    change ∑ v, (Z.walk u v).toReal = 1
    rw [← ENNReal.toReal_sum fun v _ => (Z.walk u).apply_ne_top v, h, ENNReal.toReal_one]
  let L := RationalSimplicialHomologyShared.link K τ.val
  have h₂ : 2 ≤ d - k + 1 := by omega
  let p (s : Finset ℕ) := if hs : s ∈ facesOfCard L 2 then Z.complex.faceLaw h₂ ⟨s, hs⟩ else 0
  have hZ (u v) : Z.graph u v = p (u.val ∪ v.val) := rfl
  have hadj (u v) (h : (underlyingGraph L).Adj u v) : 0 < Z.operator u v := by
    obtain ⟨hne, huv⟩ := (SimpleGraph.fromRel_adj _ u v).mp h
    have huv : u.val ∪ v.val ∈ facesOfCard L 2 := by
      refine Finset.mem_filter.mpr ⟨huv.elim id fun h => Finset.union_comm u.val v.val ▸ h, ?_⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp u.property).2
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp v.property).2
      rw [ha, hb, ← Finset.insert_eq, Finset.card_pair]
      rintro rfl
      exact hne (Subtype.ext (ha.trans hb.symm))
    refine pos_of_mul_pos_right ?_ (hw u).le
    rw [hwZ, show (X.link τ hk).graph u v = Z.complex.faceLaw h₂ ⟨_, huv⟩ from dite_eq_left huv]
    exact Z.complex.faceLaw_toReal_pos h₂ _
  have : Nontrivial (facesOfCard L 1) := by
    obtain ⟨σ, _⟩ := Z.complex.topLaw.support_nonempty
    obtain ⟨hσ, hcard⟩ := Finset.mem_filter.mp σ.property
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < σ.val.card by omega)
    let vertex (a : ℕ) (ha : a ∈ σ.val) : facesOfCard L 1 := ⟨{a}, Finset.mem_filter.mpr
      ⟨Z.complex.simplicial _ hσ _ (Finset.singleton_subset_iff.mpr ha), Finset.card_singleton a⟩⟩
    exact ⟨vertex a ha, vertex b hb, fun h =>
      hab (Finset.singleton_injective (congrArg Subtype.val h))⟩
  refine isGreatest_of_reversible hnonneg hrow hw (fun u v => ?_) (.of_reachable
    (fun u v => (SimpleGraph.reachable_iff_reflTransGen u v).mp (hG.preconnected u v))
    fun u v h => ⟨h.ne, (hadj u v h).ne'⟩)
  rw [hwZ, hwZ, hZ, hZ, Finset.union_comm]

end MathlibExt.Combinatorics.PureWeightedComplex

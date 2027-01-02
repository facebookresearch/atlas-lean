/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MathlibExt.Probability.FiniteDist
public import MathlibExt.Probability.MarkovMixing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite probability vectors, couplings and the earthmover value

Finite probability vectors as raw real-valued functions (the convention
of `MathlibExt.Probability.MarkovMixing.tvDist`), couplings between two
weight vectors, transport cost, and the earthmover (optimal-transport)
value between two probability distributions, together with the basic
total-variation lemmas, the probability-vector property of the
vector-matrix product `S ᵥ* Matrix.of M` (Mathlib's `Matrix.vecMul`:
the pushforward of `S` along the kernel `M`), and the transport bound
for the gap between the weighted sums of a `1`-Lipschitz score.

`earthmover` takes its marginals in the subtype `{p // IsDist p}` of
probability vectors, so its defining infimum ranges over a nonempty set
of couplings, which contains the independent coupling
(`isCoupling_mul`). The auxiliary `bias S T f` is the absolute
difference of the weighted sums of a single real-valued score under two
weight vectors `S` and `T`; it is an expectation gap when both weight
vectors are nonnegative and sum to one.

The definition of the earthmover value does not constrain the ground cost
`d`, so for signed costs the value can be negative and is not a distance; it
is the earthmover distance when `d` is a metric. Some lemmas assume a cost
that is nonnegative, symmetric, zero on the diagonal or satisfies the triangle
inequality, and say so. This finite, real-valued
setting differs on purpose from the measure-theoretic one of
`MathlibExt.MeasureTheory.OptimalTransport.Wasserstein` (couplings of
probability measures on an extended metric space, costs `d(x, y) ^ p`
valued in `[0, ∞]`) and from the joint-`PMF` couplings of
`MathlibExt.Probability.TotalVariationCoupling`: here couplings are
real matrices with prescribed row and column sums, the ground cost is
any real function, and the coupling-level bounds hold for general
weight vectors.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace MathlibExt.Probability.FiniteTransport

@[expose] public section

noncomputable section

export MathlibExt.Probability.FiniteDist (IsDist)

open MathlibExt.Probability.MarkovMixing (tvDist)

/-- **Pushforward of a probability vector along a row-stochastic kernel.** If `S` is a
probability vector on a finite type `V` (nonnegative entries summing to `1`) and every row
`M x` of `M : V → O → ℝ` is a probability vector on a finite type `O`, then the
vector-matrix product `S ᵥ* Matrix.of M`, whose entry at `o` is `∑ x, S x * M x o`, is a
probability vector on `O`. -/
theorem isDist_vecMul {V O : Type*} [Fintype V] [Fintype O]
    {M : V → O → ℝ} {S : V → ℝ} (hS : IsDist S)
    (hrows : ∀ x, IsDist (M x)) :
    IsDist (S ᵥ* Matrix.of M) := by
  obtain ⟨hS_nonneg, hS_sum⟩ := hS
  refine ⟨?_, ?_⟩
  · intro o
    rw [Matrix.vecMul_apply_eq_sum]
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (hS_nonneg x) ((hrows x).1 o)
  · have hswap : (∑ o, (S ᵥ* Matrix.of M) o) = ∑ x, ∑ o, S x * M x o :=
      Finset.sum_comm
    rw [hswap]
    calc (∑ x, ∑ o, S x * M x o)
        = ∑ x, S x * ∑ o, M x o := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      _ = ∑ x, S x := by
          refine Finset.sum_congr rfl fun x _ => by rw [(hrows x).2, mul_one]
      _ = 1 := hS_sum

/-- **Coupling of two weight vectors.** A matrix `π : V → V → ℝ` on a finite type `V` is a
coupling of `S T : V → ℝ` when its entries are nonnegative, its row sums are `S` and its column
sums are `T`: `0 ≤ π x y`, `∑ y, π x y = S x` and `∑ x, π x y = T y` for all `x, y`. The weight
vectors `S` and `T` need not be probability vectors. -/
def IsCoupling {V : Type*} [Fintype V] (S T : V → ℝ) (π : V → V → ℝ) :
    Prop :=
  (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = S x) ∧ (∀ y, ∑ x, π x y = T y)

/-- **Transport cost of a plan.** For a ground cost `d : V → V → ℝ` and a matrix
`π : V → V → ℝ` on a finite type, the cost of the single plan `π` is
`∑ x, ∑ y, π x y * d x y`. For fixed probability vectors `S` and `T`, the infimum of
`transportCost d π` over couplings `π` of `S` and `T` is `earthmover d S T`. -/
def transportCost {V : Type*} [Fintype V] (d : V → V → ℝ) (π : V → V → ℝ) :
    ℝ :=
  ∑ x, ∑ y, π x y * d x y

/-- **Earthmover value.** For probability distributions `S` and `T` on a finite type `V`
(nonnegative entries summing to `1`) and a ground cost `d : V → V → ℝ`, the earthmover
(optimal-transport) value is the infimum of `transportCost d π` over all couplings `π` of
`S` and `T`. The marginals range over the subtype of probability vectors, so a coupling
always exists (`isCoupling_mul`) and the infimum is over a nonempty index set. The ground
cost is unconstrained, so for signed costs the value can be negative and is not in general
a distance; it is the earthmover distance when `d` is a metric. -/
noncomputable def earthmover {V : Type*} [Fintype V] (d : V → V → ℝ)
    (S T : {p : V → ℝ // IsDist p}) : ℝ :=
  ⨅ π : {π // IsCoupling S.1 T.1 π}, transportCost d π

/-- **Expectation gap of a score.** For weight vectors `S T : V → ℝ` and a score
`f : V → ℝ` on a finite type, `bias S T f = |∑ x, S x * f x - ∑ x, T x * f x|`, the
absolute difference of the weighted score sums. When `S` and `T` are probability
distributions (nonnegative entries summing to `1`) it is the gap between the expectations
of `f` under `S` and under `T`; for other weights it need not be an expectation gap. -/
def bias {V : Type*} [Fintype V] (S T f : V → ℝ) : ℝ :=
  |∑ x, S x * f x - ∑ x, T x * f x|

/-- **Total variation distance is nonnegative.** For any `p q : α → ℝ` on a finite type,
`0 ≤ tvDist p q`. -/
theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) :
    0 ≤ tvDist p q := by
  unfold tvDist
  apply mul_nonneg
  · norm_num
  · exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

/-- **Triangle inequality for total variation distance.** For any `p q r : α → ℝ` on a
finite type, `tvDist p r ≤ tvDist p q + tvDist q r`. -/
theorem tvDist_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  have h : ∀ i : α, |p i - r i| ≤ |p i - q i| + |q i - r i| :=
    fun i => abs_sub_le _ _ _
  have hsum : ∑ i, |p i - r i| ≤ ∑ i, (|p i - q i| + |q i - r i|) :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [Finset.sum_add_distrib] at hsum
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc (1 / 2) * ∑ i, |p i - r i|
      ≤ (1 / 2) * (∑ i, |p i - q i| + ∑ i, |q i - r i|) :=
        mul_le_mul_of_nonneg_left hsum h12
    _ = (1 / 2) * ∑ i, |p i - q i| + (1 / 2) * ∑ i, |q i - r i| :=
        mul_add _ _ _

/-- **Event masses differ by at most the total variation distance.** For `p q : α → ℝ` on
a finite type with equal total mass, `∑ i, p i = ∑ i, q i`, and any set `E` of points,
`|∑ i ∈ E, p i - ∑ i ∈ E, q i| ≤ tvDist p q`. -/
theorem abs_event_sub_le_tvDist {α : Type*} [Fintype α] (p q : α → ℝ)
    (hsum : ∑ i, p i = ∑ i, q i) (E : Finset α) :
    |∑ i ∈ E, p i - ∑ i ∈ E, q i| ≤ tvDist p q := by
  classical
  have hE := Finset.abs_sum_le_sum_abs (fun i => p i - q i) E
  have hEc := Finset.abs_sum_le_sum_abs (fun i => p i - q i) Eᶜ
  have hc : ∑ i ∈ Eᶜ, p i - ∑ i ∈ Eᶜ, q i = -(∑ i ∈ E, p i - ∑ i ∈ E, q i) := by
    linarith only [Finset.sum_add_sum_compl E p, Finset.sum_add_sum_compl E q, hsum]
  rw [Finset.sum_sub_distrib] at hE hEc
  rw [hc, abs_neg] at hEc
  unfold tvDist
  linarith only [hE, hEc, Finset.sum_add_sum_compl E fun i => |p i - q i|]

/-- **Total variation distance between probability vectors is at most `1`.** For
probability vectors `p` and `q` on a finite type (nonnegative entries summing to `1`),
`tvDist p q ≤ 1`. -/
theorem tvDist_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsDist p) (hq : IsDist q) :
    tvDist p q ≤ 1 := by
  obtain ⟨hp_nonneg, hp_sum⟩ := hp
  obtain ⟨hq_nonneg, hq_sum⟩ := hq
  unfold tvDist
  have hpt : ∀ i : α, |p i - q i| ≤ p i + q i := by
    intro i
    rw [abs_sub_le_iff]
    constructor <;> linarith [hp_nonneg i, hq_nonneg i]
  have hsum : ∑ i, |p i - q i| ≤ ∑ i, (p i + q i) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  rw [Finset.sum_add_distrib, hp_sum, hq_sum] at hsum
  linarith [hsum]

/-- **Independent coupling.** For probability distributions `S` and `T` on a finite type
(nonnegative entries summing to `1`), the product matrix with entries `S x * T y` is a
coupling of `S` and `T`: its entries are nonnegative, its row sums are `S` and its column
sums are `T`. -/
theorem isCoupling_mul {V : Type*} [Fintype V] {S T : V → ℝ}
    (hS : IsDist S) (hT : IsDist T) :
    IsCoupling S T (fun x y => S x * T y) := by
  obtain ⟨hS_nonneg, hS_sum⟩ := hS
  obtain ⟨hT_nonneg, hT_sum⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact mul_nonneg (hS_nonneg x) (hT_nonneg y)
  · intro x
    change (∑ y, S x * T y) = S x
    rw [← Finset.mul_sum, hT_sum, mul_one]
  · intro y
    change (∑ x, S x * T y) = T y
    rw [← Finset.sum_mul, hS_sum, one_mul]

/-- **Couplings of probability distributions exist.** For probability distributions `S`
and `T` on a finite type (nonnegative entries summing to `1`), the type of couplings of
`S` and `T`, the index set of `earthmover`, is nonempty. -/
theorem nonempty_couplingSubtype {V : Type*} [Fintype V]
    (S T : {p : V → ℝ // IsDist p}) :
    Nonempty {π // IsCoupling S.1 T.1 π} :=
  ⟨⟨_, isCoupling_mul S.2 T.2⟩⟩

/-- **Lower bounds for the earthmover value.** Let `S` and `T` be probability
distributions on a finite type (nonnegative entries summing to `1`) and `d` a ground cost.
A real number `a` with `a ≤ transportCost d π` for every coupling `π` of `S` and `T`
satisfies `a ≤ earthmover d S T`. -/
theorem le_earthmover {V : Type*} [Fintype V] {d : V → V → ℝ}
    {S T : {p : V → ℝ // IsDist p}} {a : ℝ}
    (h : ∀ π, IsCoupling S.1 T.1 π → a ≤ transportCost d π) :
    a ≤ earthmover d S T := by
  have hne := nonempty_couplingSubtype S T
  unfold earthmover
  exact @le_ciInf _ _ _ hne _ _ (fun π' => h π'.1 π'.2)

/-- **The earthmover value is at most the cost of any coupling.** Let `S` and `T` be
probability distributions on a finite type (nonnegative entries summing to `1`), `d` a
ground cost and `π` a coupling of `S` and `T`. Then
`earthmover d S T ≤ transportCost d π`. -/
theorem earthmover_le_transportCost {V : Type*} [Fintype V] {d : V → V → ℝ}
    {S T : {p : V → ℝ // IsDist p}} {π : V → V → ℝ}
    (hπ : IsCoupling S.1 T.1 π) :
    earthmover d S T ≤ transportCost d π := by
  classical
  have hSle : ∀ x, S.1 x ≤ 1 := by
    intro x
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := S.1) (fun i _ => S.2.1 i) (Finset.mem_univ x)
    rwa [S.2.2] at h
  have hbdd : BddBelow (Set.range
      (fun π' : {π // IsCoupling S.1 T.1 π} => transportCost d π'.1)) := by
    refine ⟨-(∑ x, ∑ y, |d x y|), ?_⟩
    rintro - ⟨π', rfl⟩
    obtain ⟨hnn, hrow, -⟩ := π'.2
    have hle1 : ∀ x y, π'.1 x y ≤ 1 := by
      intro x y
      calc π'.1 x y ≤ ∑ y', π'.1 x y' :=
            Finset.single_le_sum (f := π'.1 x) (fun i _ => hnn x i)
              (Finset.mem_univ y)
        _ = S.1 x := hrow x
        _ ≤ 1 := hSle x
    unfold transportCost
    calc -(∑ x, ∑ y, |d x y|) = ∑ x, ∑ y, -|d x y| := by
          simp only [← Finset.sum_neg_distrib]
      _ ≤ ∑ x, ∑ y, π'.1 x y * d x y := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          have h1 : π'.1 x y * |d x y| ≤ |d x y| :=
            mul_le_of_le_one_left (abs_nonneg _) (hle1 x y)
          have h2 : -(π'.1 x y * d x y) ≤ π'.1 x y * |d x y| := by
            have h := neg_le_abs (π'.1 x y * d x y)
            rwa [abs_mul, abs_of_nonneg (hnn x y)] at h
          linarith
  unfold earthmover
  exact ciInf_le hbdd ⟨π, hπ⟩

private theorem compact_plans {V : Type*} [Fintype V]
    (p q : {r : V → ℝ // IsDist r}) :
    IsCompact {π : V → V → ℝ | IsCoupling p.val q.val π} := by
  let rows : (V → V → ℝ) → V → ℝ := fun π u => ∑ v, π u v
  let cols : (V → V → ℝ) → V → ℝ := fun π v => ∑ u, π u v
  have he : {π : V → V → ℝ | IsCoupling p.val q.val π} =
      Set.Ici 0 ∩ ({π | rows π = p.val} ∩ {π | cols π = q.val}) := by
    ext π
    simp only [IsCoupling, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici,
      funext_iff, rows, cols]
    rfl
  apply (isCompact_Icc (a := (0 : V → V → ℝ)) (b := 1)).of_isClosed_subset
  · rw [he]
    exact isClosed_Ici.inter ((isClosed_eq (by dsimp [rows]; fun_prop) continuous_const).inter
      (isClosed_eq (by dsimp [cols]; fun_prop) continuous_const))
  · intro π hπ
    refine ⟨hπ.1, fun u v => ?_⟩
    calc π u v ≤ ∑ j, π u j :=
          Finset.single_le_sum (fun j _ => hπ.1 u j) (Finset.mem_univ v)
      _ = p.val u := hπ.2.1 u
      _ ≤ ∑ i, p.val i := Finset.single_le_sum (fun i _ => p.property.1 i) (Finset.mem_univ u)
      _ = 1 := p.property.2

/-- For any two probability vectors `p,q` (nonnegative entries summing to one) on the same
finite type and any real cost matrix `d`, there is a nonnegative plan with row sums `p` and
column sums `q` whose cost `∑ u, ∑ v, π u v * d u v` equals the infimum over all such plans.
For a metric cost this is the minimum defining the 1-Wasserstein distance. Neither symmetry
nor nonnegativity of the cost matrix is needed for attainment itself.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (1)–(3),
<https://doi.org/10.1038/s41467-019-12915-x>; attainment for arbitrary real costs is
proved here by compactness of the finite coupling polytope. -/
theorem exists_optimalPlan_general {V : Type*} [Fintype V] (d : V → V → ℝ)
    (p q : {r : V → ℝ // IsDist r}) :
    ∃ π, IsCoupling p.val q.val π ∧ transportCost d π = earthmover d p q := by
  have hc : Continuous (transportCost d) := by
    change Continuous (fun π : V → V → ℝ => ∑ u, ∑ v, π u v * d u v)
    fun_prop
  obtain ⟨π, hπ, hmin⟩ := (compact_plans p q).exists_isMinOn
    ⟨_, isCoupling_mul p.property q.property⟩ hc.continuousOn
  exact ⟨π, hπ, le_antisymm (le_earthmover (isMinOn_iff.mp hmin)) (earthmover_le_transportCost hπ)⟩

/-- **Score-gap bound for one coupling.** Let `S T : V → ℝ` be weight vectors on a finite
type, not necessarily probability distributions, and `π` a coupling of them (nonnegative
entries, row sums `S`, column sums `T`). For a score `f : V → ℝ` with
`|f x - f y| ≤ d x y` for all `x, y`, the gap
`bias S T f = |∑ x, S x * f x - ∑ x, T x * f x|` is at most `transportCost d π`. -/
theorem bias_le_transportCost {V : Type*} [Fintype V] {d : V → V → ℝ}
    {S T f : V → ℝ} {π : V → V → ℝ} (hπ : IsCoupling S T π)
    (hf : ∀ x y, |f x - f y| ≤ d x y) :
    bias S T f ≤ transportCost d π := by
  obtain ⟨hπ_nonneg, hπ_row, hπ_col⟩ := hπ
  have hS : (∑ x, S x * f x) = ∑ x, ∑ y, π x y * f x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← hπ_row x, Finset.sum_mul]
  have hT : (∑ y, T y * f y) = ∑ y, ∑ x, π x y * f y := by
    apply Finset.sum_congr rfl
    intro y _
    rw [← hπ_col y, Finset.sum_mul]
  have hswap : (∑ y, ∑ x, π x y * f y) = ∑ x, ∑ y, π x y * f y :=
    Finset.sum_comm
  have hdiff : (∑ x, S x * f x) - (∑ x, T x * f x)
      = ∑ x, ∑ y, π x y * (f x - f y) := by
    rw [hS, hT, hswap, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    change (∑ y, π x y * f x) - (∑ y, π x y * f y)
      = ∑ y, π x y * (f x - f y)
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    change π x y * f x - π x y * f y = π x y * (f x - f y)
    rw [mul_sub]
  unfold bias transportCost
  rw [hdiff]
  calc |∑ x, ∑ y, π x y * (f x - f y)|
      ≤ ∑ x, |∑ y, π x y * (f x - f y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, |π x y * (f x - f y)| :=
        Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ x, ∑ y, π x y * |f x - f y| := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [abs_mul, abs_of_nonneg (hπ_nonneg x y)]
    _ ≤ ∑ x, ∑ y, π x y * d x y := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hf x y) (hπ_nonneg x y)

/-- **Score-gap bound by the earthmover value.** Let `S` and `T` be probability
distributions on a finite type `V` (nonnegative entries summing to `1`) and `f : V → ℝ` a
score with `|f x - f y| ≤ d x y` for all `x, y`. Then the gap between the expectations of
`f` under `S` and under `T`, `bias S T f = |∑ x, S x * f x - ∑ x, T x * f x|`, is at most
`earthmover d S T`. -/
theorem bias_le_earthmover {V : Type*} [Fintype V]
    {d : V → V → ℝ} {S T : {p : V → ℝ // IsDist p}} {f : V → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ d x y) :
    bias S.1 T.1 f ≤ earthmover d S T :=
  le_earthmover (fun _π hπ => bias_le_transportCost hπ hf)

-- The entries of a coupling of two probability vectors sum to `1`.
private theorem sum_coupling {V : Type*} [Fintype V] {S T : {p : V → ℝ // IsDist p}}
    {π : V → V → ℝ} (hπ : IsCoupling S.1 T.1 π) : ∑ x, ∑ y, π x y = 1 := by
  rw [Finset.sum_congr rfl fun x _ => hπ.2.1 x]
  exact S.2.2

/-- **For probability vectors on a finite type and costs with $d \le d' + k$, the earthmover value
for $d$ is at most that for $d'$ plus $k$.** For real functions $d$, $d'$ on pairs of points of a
finite type, a real $k$ with $d(x, y) \le d'(x, y) + k$ for all $x$, $y$, and probability vectors
$S$ and $T$, $\mathrm{EM}_d(S, T) \le \mathrm{EM}_{d'}(S, T) + k$. With $k = 0$ the earthmover
value is monotone in the cost.

Source: derived here. -/
theorem earthmover_le_add {V : Type*} [Fintype V] {d d' : V → V → ℝ} {k : ℝ}
    (h : ∀ x y, d x y ≤ d' x y + k) (S T : {p : V → ℝ // IsDist p}) :
    earthmover d S T ≤ earthmover d' S T + k := by
  have : earthmover d S T - k ≤ earthmover d' S T := le_earthmover fun π hπ => by
    have h1 := earthmover_le_transportCost (d := d) hπ
    have h2 : transportCost d π ≤ ∑ x, ∑ y, π x y * (d' x y + k) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (h x y) (hπ.1 x y)
    have h3 : ∑ x, ∑ y, π x y * (d' x y + k) = transportCost d' π + k * ∑ x, ∑ y, π x y := by
      simp only [transportCost, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_comm k]
    rw [h3, sum_coupling hπ] at h2
    linarith
  linarith

/-- **For probability vectors on a finite type and a nonnegative cost, the earthmover value is
nonnegative.** For a real function $d \ge 0$ on pairs of points of a finite type and probability
vectors $S$ and $T$, $0 \le \mathrm{EM}_d(S, T)$. This is the score-gap bound for the score that is
zero everywhere.

Source: derived here. -/
theorem earthmover_nonneg {V : Type*} [Fintype V] {d : V → V → ℝ} (h : ∀ x y, 0 ≤ d x y)
    (S T : {p : V → ℝ // IsDist p}) : 0 ≤ earthmover d S T := by
  simpa [bias] using bias_le_earthmover (S := S) (T := T) (f := fun _ => (0 : ℝ))
    fun x y => by simpa using h x y

/-- **For probability vectors on a finite type and a cost at most $B$, the earthmover value is at
most $B$.** For a real function $d$ on pairs of points of a finite type with $d(x, y) \le B$ for
all $x$, $y$, and probability vectors $S$ and $T$, $\mathrm{EM}_d(S, T) \le B$.

Source: derived here. -/
theorem earthmover_le_of_le {V : Type*} [Fintype V] {d : V → V → ℝ} {B : ℝ}
    (h : ∀ x y, d x y ≤ B) (S T : {p : V → ℝ // IsDist p}) : earthmover d S T ≤ B := by
  have hπ := isCoupling_mul S.2 T.2
  refine (earthmover_le_transportCost hπ).trans ?_
  calc transportCost d (fun x y => S.1 x * T.1 y) ≤ ∑ x, ∑ y, S.1 x * T.1 y * B :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (h x y) (hπ.1 x y)
    _ = B := by simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, T.2.2, one_mul, S.2.2]

/-- **For a probability vector on a finite type and a nonnegative cost that vanishes on the
diagonal, the earthmover value from the vector to itself is $0$.** For a real function $d \ge 0$
on pairs of points of a finite type with $d(x, x) = 0$ for all $x$, and a probability vector $S$,
$\mathrm{EM}_d(S, S) = 0$.

Source: derived here. -/
theorem earthmover_self {V : Type*} [Fintype V] {d : V → V → ℝ} (h0 : ∀ x, d x x = 0)
    (h : ∀ x y, 0 ≤ d x y) (S : {p : V → ℝ // IsDist p}) : earthmover d S S = 0 := by
  classical
  refine le_antisymm ?_ (earthmover_nonneg h S S)
  have hπ : IsCoupling S.1 S.1 fun x y => if x = y then S.1 x else 0 :=
    ⟨fun x y => by by_cases hxy : x = y <;> simp [hxy, S.2.1], fun x => by simp,
      fun y => by simp [eq_comm]⟩
  exact (earthmover_le_transportCost hπ).trans (le_of_eq (Finset.sum_eq_zero fun x _ =>
    Finset.sum_eq_zero fun y _ => by by_cases hxy : x = y <;> simp [hxy, h0]))

/-- **For probability vectors on a finite type and a symmetric cost, the earthmover value is
symmetric.** For a real function $d$ on pairs of points of a finite type with
$d(x, y) = d(y, x)$ for all $x$, $y$, and probability vectors $S$ and $T$,
$\mathrm{EM}_d(S, T) = \mathrm{EM}_d(T, S)$.

Source: derived here. -/
theorem earthmover_comm {V : Type*} [Fintype V] {d : V → V → ℝ} (h : ∀ x y, d x y = d y x)
    (S T : {p : V → ℝ // IsDist p}) : earthmover d S T = earthmover d T S := by
  have key : ∀ S T : {p : V → ℝ // IsDist p}, earthmover d S T ≤ earthmover d T S :=
    fun S T => le_earthmover fun π hπ => by
      have hπ' : IsCoupling S.1 T.1 fun x y => π y x := ⟨fun x y => hπ.1 y x, hπ.2.2, hπ.2.1⟩
      refine (earthmover_le_transportCost hπ').trans (le_of_eq ?_)
      rw [transportCost, transportCost, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [h]
  exact le_antisymm (key S T) (key T S)

/-- **For probability vectors on a finite type and a cost with the triangle inequality, the
earthmover value has the triangle inequality.** For a real function $d$ on pairs of points of a
finite type with $d(x, z) \le d(x, y) + d(y, z)$ for all $x$, $y$, $z$, and probability vectors
$S$, $T$ and $U$, $\mathrm{EM}_d(S, U) \le \mathrm{EM}_d(S, T) + \mathrm{EM}_d(T, U)$. The proof
glues two couplings along the middle vector.

Source: the gluing lemma of optimal transport, in substance, for finite couplings. -/
theorem earthmover_triangle {V : Type*} [Fintype V] {d : V → V → ℝ}
    (h : ∀ x y z, d x z ≤ d x y + d y z) (S T U : {p : V → ℝ // IsDist p}) :
    earthmover d S U ≤ earthmover d S T + earthmover d T U := by
  suffices key : ∀ π₁, IsCoupling S.1 T.1 π₁ → ∀ π₂, IsCoupling T.1 U.1 π₂ →
      earthmover d S U ≤ transportCost d π₁ + transportCost d π₂ by
    have : earthmover d S U - earthmover d T U ≤ earthmover d S T := le_earthmover fun π₁ h₁ => by
      have : earthmover d S U - transportCost d π₁ ≤ earthmover d T U :=
        le_earthmover fun π₂ h₂ => by linarith [key π₁ h₁ π₂ h₂]
      linarith
    linarith
  intro π₁ h₁ π₂ h₂
  let w : V → V → V → ℝ := fun x y z => π₁ x y * π₂ y z * (T.1 y)⁻¹
  have hw0 : ∀ x y z, 0 ≤ w x y z := fun x y z =>
    mul_nonneg (mul_nonneg (h₁.1 x y) (h₂.1 y z)) (inv_nonneg.2 (T.2.1 y))
  have hcol : ∀ y, T.1 y = 0 → ∀ x, π₁ x y = 0 := fun y hy x =>
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ => h₁.1 x y).1 ((h₁.2.2 y).trans hy) x
      (Finset.mem_univ x)
  have hrow : ∀ y, T.1 y = 0 → ∀ z, π₂ y z = 0 := fun y hy z =>
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ => h₂.1 y z).1 ((h₂.2.1 y).trans hy) z
      (Finset.mem_univ z)
  have hz : ∀ x y, ∑ z, w x y z = π₁ x y := fun x y => by
    simp only [w]
    rw [← Finset.sum_mul, ← Finset.mul_sum, h₂.2.1 y]
    by_cases hy : T.1 y = 0
    · rw [hy, hcol y hy x, zero_mul, zero_mul]
    · rw [mul_assoc, mul_inv_cancel₀ hy, mul_one]
  have hx : ∀ y z, ∑ x, w x y z = π₂ y z := fun y z => by
    simp only [w]
    rw [← Finset.sum_mul, ← Finset.sum_mul, h₁.2.2 y]
    by_cases hy : T.1 y = 0
    · rw [hy, hrow y hy z, mul_zero, zero_mul]
    · rw [mul_comm (T.1 y), mul_assoc, mul_inv_cancel₀ hy, mul_one]
  have hπ : IsCoupling S.1 U.1 fun x z => ∑ y, w x y z := by
    refine ⟨fun x z => Finset.sum_nonneg fun y _ => hw0 x y z, fun x => ?_, fun z => ?_⟩
    · rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => hz x y]
      exact h₁.2.1 x
    · rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => hx y z]
      exact h₂.2.2 z
  refine (earthmover_le_transportCost hπ).trans ?_
  calc transportCost d (fun x z => ∑ y, w x y z)
      = ∑ x, ∑ y, ∑ z, w x y z * d x z := by
        simp only [transportCost, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ x, ∑ y, ∑ z, (w x y z * d x y + w x y z * d y z) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (h x y z) (hw0 x y z)
    _ = transportCost d π₁ + transportCost d π₂ := by
        simp only [Finset.sum_add_distrib, transportCost]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, hz]
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul, hx]

/-- **For two point masses on a finite type, the earthmover value is the cost between their
points.** For a real function $d$ on pairs of points of a finite type with decidable equality,
points $x$ and $y$, and probability vectors $S$ and $T$ that are the point masses at $x$ and at
$y$, $\mathrm{EM}_d(S, T) = d(x, y)$.

Source: derived here. -/
theorem earthmover_dirac {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ)
    (S T : {p : V → ℝ // IsDist p}) (x y : V) (hS : ∀ z, S.1 z = if z = x then 1 else 0)
    (hT : ∀ z, T.1 z = if z = y then 1 else 0) : earthmover d S T = d x y := by
  have hπ : IsCoupling S.1 T.1 fun u v => if u = x ∧ v = y then 1 else 0 := by
    refine ⟨fun u v => by dsimp only; split_ifs <;> norm_num, fun u => ?_, fun v => ?_⟩
    · rw [hS]; by_cases hu : u = x <;> simp [hu]
    · rw [hT]; by_cases hv : v = y <;> simp [hv]
  refine le_antisymm ((earthmover_le_transportCost hπ).trans (le_of_eq ?_))
    (le_earthmover fun π hπ' => le_of_eq ?_)
  · simp [transportCost, ite_and]
  · have h0 : ∀ u v, ¬ (u = x ∧ v = y) → π u v = 0 := fun u v huv => by
      by_cases hu : u = x
      · have hv : v ≠ y := fun hv => huv ⟨hu, hv⟩
        exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hπ'.1 u v).1
          ((hπ'.2.2 v).trans (by simp [hT, hv])) u (Finset.mem_univ u)
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hπ'.1 u v).1
          ((hπ'.2.1 u).trans (by simp [hS, hu])) v (Finset.mem_univ v)
    have h1 : π x y = 1 := by
      rw [← Finset.sum_eq_single y (fun v _ hv => h0 x v fun h => hv h.2)
        (fun h => absurd (Finset.mem_univ y) h), hπ'.2.1 x, hS]
      simp
    rw [transportCost, Finset.sum_eq_single x (fun u _ hu => Finset.sum_eq_zero fun v _ => by
      rw [h0 u v fun h => hu h.1, zero_mul]) (fun h => absurd (Finset.mem_univ x) h),
      Finset.sum_eq_single y (fun v _ hv => by rw [h0 x v fun h => hv h.2, zero_mul])
        (fun h => absurd (Finset.mem_univ y) h), h1, one_mul]

end

end

end MathlibExt.Probability.FiniteTransport

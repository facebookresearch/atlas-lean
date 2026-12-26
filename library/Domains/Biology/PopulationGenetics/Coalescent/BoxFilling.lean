/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.InhomogeneousGaltonWatsonTree
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Box-filling coalescence and its branching genealogy

**The process.** Infinitely many boxes, numbered `0, 1, 2, …`, hold one ball each at step `0`.
At step `n + 1` the boxes of step `n` are merged, in their order, into consecutive groups of
sizes `M (n + 1) 0, M (n + 1) 1, …`: box `i` of step `n + 1` receives the balls of the
`M (n + 1) i` boxes of step `n` that follow those used by the groups before it, and it is empty
when `M (n + 1) i = 0`. `boxSize M n i` is the number of balls in box `i` at step `n` for one
realization `M` of the group sizes. In the random model (`IsBoxFillingModel`) the group sizes are
independent over all steps and boxes, and those of step `n` have the law `ν n`, the coalescing
mechanism at step `n`. `HasGrowthRate`, `IsSubcritical`, `IsCritical` and `IsSupercritical`
classify the process by the geometric growth of the integral of the size of the first box (its
mean size when `P` is a probability measure).

**The genealogy.** `ancestralTree M n i` is the genealogy of box `i` of step `n`, read backward
to step `0`, as a one-root forest `CutForest` of `MathlibExt.Probability.FellerGenealogy`: the
children of a box are the boxes of the previous step that it merged, in their order, so a box
formed from a group of size zero is a childless node (an empty box can still have children: the
empty boxes it merged). A box holds one ball for each of its ancestral boxes at
step `0` (`boxSize_eq_width`). The time-inhomogeneous Bienaymé–Galton–Watson genealogies it is
compared with are `bgwTree` of
`MathlibExt.Probability.BranchingProcess.InhomogeneousGaltonWatsonTree`.

**Exactly solvable mechanisms.** `thetaMech zc θ a b` is the total real formula of the
generalized linear-fractional mechanisms; the source reads it as the generating function of a
coalescing mechanism only for parameters for which it is one, and no such reading is assumed
here. For `θ ≠ 0`, `a_k > 0`, `b_k ≥ 0` and `z < zc` these formulas are closed under composition
(`stepComp_thetaMech`), an algebraic identity, which gives the value of the composition at `0`
(`stepComp_thetaMech_zero`, for `0 < zc`) and, for `1 < zc` and formulas fixing `1`, its
derivative at `1` (`hasDerivAt_stepComp_thetaMech_one`). `quadStep a b n` is likewise a total
real function; for `0 < a`, `0 < b` and `1 ≤ a * b`, each `quadStep a b n` is the generating
function of a law on `{0, 1, 2}` and their compositions are the normalized iterates of the
quadratic map `quadMap a b` (`quadMap_iterate`, `quadStep_spec`).

## References

* [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
  (Sections 2 and 3)][grosjean2017coalescence]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.BoxFilling

open MathlibExt.Probability.FellerGenealogy MathlibExt.Probability.InhomogeneousGaltonWatsonTree

/-! ### The box-filling process -/

/-- **Box sizes of the box-filling coalescence process.** Let $M_{n+1}(i)$, for $n, i \ge 0$, be
natural numbers: the sizes of the consecutive groups of boxes merged at step $n + 1$, the boxes
being numbered from $0$. The box sizes $K^*_n(i)$ are $K^*_0(i) = 1$ and

$$K^*_{n+1}(i) = \sum_{m=0}^{M_{n+1}(i)-1} K^*_n\Bigl(\sum_{j=0}^{i-1} M_{n+1}(j) + m\Bigr):$$

box $i$ of step $n + 1$ holds the balls of the $M_{n+1}(i)$ boxes of step $n$ that follow the
boxes merged by the groups $0, \dots, i - 1$, and it is empty when $M_{n+1}(i) = 0$.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.1, Definition 1, Eq. (1))][grosjean2017coalescence]. -/
def boxSize (M : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => ∑ m ∈ range (M (n + 1) i), boxSize M n (∑ j ∈ range i, M (n + 1) j + m)

/-- **The box-filling coalescence model.** Let $(\Omega, P)$ be a measurable space with a measure
and let $\nu_1, \nu_2, \dots$ be laws on $\mathbb N$, the coalescing mechanisms. Random group sizes
$M_{n+1}(i)$, for $n, i \ge 0$, form a box-filling coalescence model when they are measurable,
independent over all pairs $(n, i)$, and $M_{n+1}(i)$ has law $\nu_{n+1}$ for every $i$. The box
sizes are then the random variables $\omega \mapsto K^*_n(i)$ computed by `boxSize` from the
realization $M(\omega)$. The variables $M_0(i)$ and the law $\nu_0$ play no role.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.1)][grosjean2017coalescence]. -/
structure IsBoxFillingModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : ℕ → PMF ℕ)
    (M : ℕ → ℕ → Ω → ℕ) : Prop where
  measurable (n i : ℕ) : Measurable (M (n + 1) i)
  indep : iIndepFun (fun p : ℕ × ℕ => M (p.1 + 1) p.2) P
  map_eq (n i : ℕ) : P.map (M (n + 1) i) = (ν (n + 1)).toMeasure

/-- **Growth rate of a box-filling coalescence process.** Let $(\Omega, P)$ be a measurable space
with a measure and let $M_{n+1}(i)$, for $n, i \ge 0$, be random group sizes, with box sizes
$K^*_n(i)$ computed by `boxSize` from the realization $M(\omega)$. Let
$I_N = \int K^*_N(0)\, dP \in [0, \infty]$, the mean size of the first box at step $N$ when $P$
is a probability measure. A number $\mu \in [0, \infty]$ is the growth rate of the process when
$I_N^{1/N} \to \mu$ as $N \to \infty$.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.1, Definition 2)][grosjean2017coalescence], whose typical box $K^*_N$ is the first box
$K^*_N(1)$ in its numbering from $1$ (Proposition 1). -/
def HasGrowthRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : ℕ → ℕ → Ω → ℕ)
    (μ : ℝ≥0∞) : Prop :=
  Tendsto (fun N : ℕ => (∫⁻ ω, (boxSize (fun k l => M k l ω) N 0 : ℝ≥0∞) ∂P) ^ (1 / (N : ℝ)))
    atTop (𝓝 μ)

/-- **Subcritical box-filling coalescence.** Let $(\Omega, P)$ be a measurable space with a
measure and let $M_{n+1}(i)$ be random group sizes, with box sizes $K^*_n(i)$. The box-filling
coalescence process they drive is subcritical when the $N$-th root of the integral
$\int K^*_N(0)\, dP$ (the mean size of the first box at step $N$ when $P$ is a probability
measure) tends to a limit $\mu < 1$ (`HasGrowthRate`).

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.1, Definition 2)][grosjean2017coalescence]. -/
def IsSubcritical {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : ℕ → ℕ → Ω → ℕ) :
    Prop :=
  ∃ μ < 1, HasGrowthRate P M μ

/-- **Critical box-filling coalescence.** Let $(\Omega, P)$ be a measurable space with a measure
and let $M_{n+1}(i)$ be random group sizes, with box sizes $K^*_n(i)$. The box-filling
coalescence process they drive is critical when the $N$-th root of the integral
$\int K^*_N(0)\, dP$ (the mean size of the first box at step $N$ when $P$ is a probability
measure) tends to $1$ (`HasGrowthRate`).

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.1, Definition 2)][grosjean2017coalescence]. -/
def IsCritical {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : ℕ → ℕ → Ω → ℕ) : Prop :=
  HasGrowthRate P M 1

/-- **Supercritical box-filling coalescence.** Let $(\Omega, P)$ be a measurable space with a
measure and let $M_{n+1}(i)$ be random group sizes, with box sizes $K^*_n(i)$. The box-filling
coalescence process they drive is supercritical when the $N$-th root of the integral
$\int K^*_N(0)\, dP$ (the mean size of the first box at step $N$ when $P$ is a probability
measure) tends to a limit $\mu > 1$ (`HasGrowthRate`). The limit is taken in $[0, \infty]$, so
$\mu = \infty$ counts as supercritical.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.1, Definition 2)][grosjean2017coalescence], which calls the case of infinite mean group
sizes, with $\mu = \infty$, strongly supercritical. -/
def IsSupercritical {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : ℕ → ℕ → Ω → ℕ) :
    Prop :=
  ∃ μ, 1 < μ ∧ HasGrowthRate P M μ

/-! ### Ancestral trees -/

/-- **Ancestral tree of a box.** For a realization $M$ of the group sizes, `ancestralTree M n i`
is the genealogy of box $i$ of step $n$, read backward to step $0$, as an ordered forest with one
root (`CutForest`): the root is that box, the children of a box of step $k + 1$ are the boxes of
step $k$ that it merged, in their order, so a box formed from a group of size zero has no
children; an empty box can still have children, the empty boxes that it merged. The lineages at
cut $n$ are the boxes of step $0$.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.2, Theorem 2 and its proof)][grosjean2017coalescence]. -/
def ancestralTree (M : ℕ → ℕ → ℕ) : ℕ → ℕ → CutForest
  | 0, _ => .cons .nil .nil
  | n + 1, i => .cons ((List.range (M (n + 1) i)).foldr
      (fun m f => (ancestralTree M n (∑ j ∈ range i, M (n + 1) j + m)).append f) .nil) .nil

-- Lineages of forests placed side by side add up.
private theorem width_foldr_append (F : ℕ → CutForest) (k : ℕ) :
    ∀ l : List ℕ, (l.foldr (fun m f => (F m).append f) .nil).width k =
      (l.map fun m => (F m).width k).sum
  | [] => rfl
  | a :: l => by
    rw [List.foldr_cons, CutForest.width_append, width_foldr_append F k l, List.map_cons,
      List.sum_cons]

/-- **A box holds one ball for each of its ancestral boxes at step $0$.** For every realization
$M$ of the group sizes and all $n$ and $i$, the size $K^*_n(i)$ of box $i$ at step $n$ is the
number of lineages at cut $n$ (`CutForest.width`) of its ancestral tree, the boxes of step $0$
that merge into it.

Source: derived here. -/
theorem boxSize_eq_width (M : ℕ → ℕ → ℕ) (n i : ℕ) :
    boxSize M n i = (ancestralTree M n i).width n := by
  induction n generalizing i with
  | zero => simp [boxSize, ancestralTree, CutForest.width]
  | succ n ih =>
    simp only [boxSize, ancestralTree, CutForest.width, width_foldr_append, add_zero]
    change ((List.range (M (n + 1) i)).map
      fun m => boxSize M n (∑ j ∈ range i, M (n + 1) j + m)).sum = _
    congr 1
    exact List.map_congr_left fun m _ => ih _

/-! ### Generalized linear-fractional mechanisms -/

/-- **Generalized linear-fractional mechanism formulas.** For real numbers $z_c$, $\theta$, $a$
and $b$, `thetaMech zc θ a b` is the real function
$z \mapsto z_c - \bigl(a (z_c - z)^{-\theta} + b\bigr)^{-1/\theta}$ with real powers, where
$\theta = 1$ gives the linear-fractional mechanisms. The function is total: for $\theta = 0$,
Lean's convention $0^{-1} = 0$ makes the outer exponent $0$ and the function the constant
$z_c - 1$, and for $z \ge z_c$ the real powers follow Mathlib's conventions for a nonpositive
base. The source takes $|\theta| \le 1$, $a, b > 0$ and $z_c \ge 1$ such that the function is
a probability generating function with value $1$ at $1$, the generating function of a coalescing
mechanism; that reading is not assumed here. As real formulas, compositions of these functions
with parameters $a_k, b_k$ are again such functions, with an explicit value at $0$ and derivative
at $1$, provided $\theta \ne 0$, $a_k > 0$, $b_k \ge 0$ and $z < z_c$; the value at $0$ also
needs $z_c > 0$, and the derivative at $1$ also needs $z_c > 1$ and that every composed function
has value $1$ at $1$ (`stepComp_thetaMech`, `stepComp_thetaMech_zero`,
`hasDerivAt_stepComp_thetaMech_one`).

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 3.1, Eq. (6))][grosjean2017coalescence]; the source states the composition identities as
Proposition 3 and Eqs. (7)–(8), for $|\theta| \le 1$, $a_k, b_k > 0$ and $z_c \ge 1$ with every
$f_k$ a generating function, and in the generality above they are derived here. -/
noncomputable def thetaMech (zc θ a b : ℝ) (z : ℝ) : ℝ :=
  zc - (a * (zc - z) ^ (-θ) + b) ^ (-θ)⁻¹

-- One composition step.
private theorem thetaMech_comp {zc θ a b : ℝ} (a' b' : ℝ) (hθ : θ ≠ 0) (ha : 0 < a)
    (hb : 0 ≤ b) {z : ℝ} (hz : z < zc) :
    thetaMech zc θ a' b' (thetaMech zc θ a b z) = thetaMech zc θ (a' * a) (a' * b + b') z := by
  have hX : 0 ≤ a * (zc - z) ^ (-θ) + b :=
    add_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (sub_pos.2 hz).le _)) hb
  simp only [thetaMech, sub_sub_cancel, Real.rpow_inv_rpow hX (neg_ne_zero.2 hθ)]
  ring_nf

/-- **The generalized linear-fractional mechanisms are closed under composition.** Let $z_c$ and
$\theta \ne 0$ be real numbers, let $n$ be a natural number, let $a_k > 0$ and $b_k \ge 0$ for
$1 \le k \le n$, and let $f_k(z) = z_c - \bigl(a_k (z_c - z)^{-\theta} + b_k\bigr)^{-1/\theta}$.
Then for every $z < z_c$,

$$f_n(f_{n-1}(\cdots f_1(z))) = z_c - \bigl(A^*_n (z_c - z)^{-\theta} + B^*_n\bigr)^{-1/\theta},
\qquad A^*_n = \prod_{m=1}^n a_m,\quad B^*_n = \sum_{k=1}^n b_k \prod_{l=k+1}^n a_l.$$

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 3.1, Proposition 3)][grosjean2017coalescence], stated there for $|\theta| \le 1$,
$a_k, b_k > 0$ and $z_c \ge 1$ with every $f_k$ a generating function; the identity in this
generality is derived here. -/
theorem stepComp_thetaMech {zc θ : ℝ} (hθ : θ ≠ 0) {a b : ℕ → ℝ} {z : ℝ} (hz : z < zc)
    (n : ℕ) (ha : ∀ k ∈ Icc 1 n, 0 < a k) (hb : ∀ k ∈ Icc 1 n, 0 ≤ b k) :
    stepComp (fun k => thetaMech zc θ (a k) (b k)) n z =
      thetaMech zc θ (∏ m ∈ Icc 1 n, a m) (∑ k ∈ Icc 1 n, b k * ∏ l ∈ Ioc k n, a l) z := by
  induction n with
  | zero =>
    have h0 : 0 ≤ zc - z := (sub_pos.2 hz).le
    have he : Icc 1 0 = (∅ : Finset ℕ) := Icc_eq_empty (by omega)
    simp only [stepComp, he, prod_empty, sum_empty, thetaMech, one_mul, add_zero,
      Real.rpow_rpow_inv h0 (neg_ne_zero.2 hθ)]
    ring
  | succ n ih =>
    have hsub : Icc 1 n ⊆ Icc 1 (n + 1) := Icc_subset_Icc_right (by omega)
    have hA : 0 < ∏ m ∈ Icc 1 n, a m := prod_pos fun m hm => ha m (hsub hm)
    have hB : 0 ≤ ∑ k ∈ Icc 1 n, b k * ∏ l ∈ Ioc k n, a l :=
      sum_nonneg fun k hk => mul_nonneg (hb k (hsub hk))
        (prod_nonneg fun l hl => (ha l (hsub (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_left (by simp only [mem_Icc] at hk; omega)) hl))).le)
    change thetaMech zc θ (a (n + 1)) (b (n + 1)) (stepComp _ n z) = _
    rw [ih (fun k hk => ha k (hsub hk)) (fun k hk => hb k (hsub hk)),
      thetaMech_comp _ _ hθ hA hB hz]
    congr 1
    · rw [prod_Icc_succ_top (by omega), mul_comm]
    · rw [sum_Icc_succ_top (by omega), Ioc_self, prod_empty, mul_one, mul_sum]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := (mem_Icc.1 hk).2
      rw [show Ioc k (n + 1) = insert (n + 1) (Ioc k n) by
        ext l; simp only [mem_Ioc, mem_insert]; omega,
        prod_insert (by simp)]
      ring

/-- **The composition of generalized linear-fractional mechanisms at $0$.** Let $z_c > 0$ and
$\theta \ne 0$ be real numbers, let $N$ be a natural number, let $a_k > 0$ and $b_k \ge 0$ for
$1 \le k \le N$, and let $f_k(z) = z_c - \bigl(a_k (z_c - z)^{-\theta} + b_k\bigr)^{-1/\theta}$.
Then $f_N(f_{N-1}(\cdots f_1(0))) = z_c - \bigl(A^*_N z_c^{-\theta} + B^*_N\bigr)^{-1/\theta}$,
where $A^*_N = \prod_{m=1}^N a_m$ and $B^*_N = \sum_{k=1}^N b_k \prod_{l=k+1}^N a_l$.

Source claims: when the $f_k$ are the generating functions of the coalescing mechanisms, this
value is the probability that a box is empty at step $N$ (Section 3.1, Eq. (7)).

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 3.1, Eq. (7))][grosjean2017coalescence], stated there for $|\theta| \le 1$,
$a_k, b_k > 0$ and $z_c \ge 1$ with every $f_k$ a generating function; the identity in this
generality is derived here. -/
theorem stepComp_thetaMech_zero {zc θ : ℝ} (hθ : θ ≠ 0) (hzc : 0 < zc) {a b : ℕ → ℝ} (N : ℕ)
    (ha : ∀ k ∈ Icc 1 N, 0 < a k) (hb : ∀ k ∈ Icc 1 N, 0 ≤ b k) :
    stepComp (fun k => thetaMech zc θ (a k) (b k)) N 0 =
      zc - ((∏ m ∈ Icc 1 N, a m) * zc ^ (-θ) + ∑ k ∈ Icc 1 N, b k * ∏ l ∈ Ioc k N, a l) ^
        (-θ)⁻¹ := by
  rw [stepComp_thetaMech hθ hzc N ha hb, thetaMech, sub_zero]

-- The derivative of a mechanism.
private theorem hasDerivAt_thetaMech {zc θ a b z : ℝ} (hθ : θ ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (hz : z < zc) :
    HasDerivAt (thetaMech zc θ a b)
      (a * (zc - z) ^ (-θ - 1) * (a * (zc - z) ^ (-θ) + b) ^ ((-θ)⁻¹ - 1)) z := by
  have hpos : 0 < zc - z := sub_pos.2 hz
  have hX : 0 < a * (zc - z) ^ (-θ) + b :=
    add_pos_of_pos_of_nonneg (mul_pos ha (Real.rpow_pos_of_pos hpos _)) hb
  have h1 : HasDerivAt (fun y => zc - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub zc
  have h2 := (h1.rpow_const (p := -θ) (Or.inl hpos.ne')).const_mul a |>.add_const b
  have h3 := h2.rpow_const (p := (-θ)⁻¹) (Or.inl hX.ne')
  refine HasDerivAt.congr_deriv (f := thetaMech zc θ a b) (h3.const_sub zc) ?_
  field_simp

/-- **Derivative at $1$ of the composed generalized linear-fractional mechanisms.** Let $z_c > 1$
and $\theta \ne 0$ be real numbers, let $N$ be a natural number, and let $a_k > 0$ and
$b_k \ge 0$ for $1 \le k \le N$ be such that every
$f_k(z) = z_c - \bigl(a_k (z_c - z)^{-\theta} + b_k\bigr)^{-1/\theta}$ satisfies $f_k(1) = 1$.
Then the composition $f_N \circ \dots \circ f_1$ has derivative $\prod_{k=1}^N a_k$ at $1$.

Source claims: when the $f_k$ are the generating functions of the coalescing mechanisms, this
derivative is the mean box size at step $N$ (Section 3.1, Eq. (8)).

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 3.1, Eq. (8))][grosjean2017coalescence], stated there for $|\theta| \le 1$,
$a_k, b_k > 0$ and $z_c \ge 1$ with every $f_k$ a generating function; this declaration takes
$z_c > 1$, so that $1$ lies in the domain $z < z_c$ of the formula, and the derivative in this
generality is derived here. -/
theorem hasDerivAt_stepComp_thetaMech_one {zc θ : ℝ} (hzc : 1 < zc) (hθ : θ ≠ 0)
    {a b : ℕ → ℝ} (N : ℕ) (ha : ∀ k ∈ Icc 1 N, 0 < a k) (hb : ∀ k ∈ Icc 1 N, 0 ≤ b k)
    (h1 : ∀ k ∈ Icc 1 N, thetaMech zc θ (a k) (b k) 1 = 1) :
    HasDerivAt (stepComp (fun k => thetaMech zc θ (a k) (b k)) N) (∏ k ∈ Icc 1 N, a k) 1 := by
  have hpos : 0 < zc - 1 := sub_pos.2 hzc
  -- A mechanism fixing `1` has derivative `a` there.
  have hone : ∀ a b : ℝ, 0 < a → 0 ≤ b → thetaMech zc θ a b 1 = 1 →
      HasDerivAt (thetaMech zc θ a b) a 1 := by
    intro a b ha hb h1
    have hX : 0 < a * (zc - 1) ^ (-θ) + b :=
      add_pos_of_pos_of_nonneg (mul_pos ha (Real.rpow_pos_of_pos hpos _)) hb
    have hroot : (a * (zc - 1) ^ (-θ) + b) ^ (-θ)⁻¹ = zc - 1 := by
      simp only [thetaMech] at h1
      linarith
    have hval : a * (zc - 1) ^ (-θ) + b = (zc - 1) ^ (-θ) := by
      have := Real.rpow_inv_rpow hX.le (neg_ne_zero.2 hθ)
      rw [hroot] at this
      exact this.symm
    convert hasDerivAt_thetaMech hθ ha hb hzc using 1
    rw [Real.rpow_sub_one hpos.ne', Real.rpow_sub_one hX.ne', hroot, hval]
    field_simp
  induction N with
  | zero =>
    rw [show Icc 1 0 = (∅ : Finset ℕ) from Icc_eq_empty (by omega), prod_empty]
    exact hasDerivAt_id' 1
  | succ N ih =>
    have hsub : Icc 1 N ⊆ Icc 1 (N + 1) := Icc_subset_Icc_right (by omega)
    have hlast : N + 1 ∈ Icc 1 (N + 1) := by simp
    -- The compositions map `1` to `1`.
    have hfix : ∀ m ≤ N + 1, stepComp (fun k => thetaMech zc θ (a k) (b k)) m 1 = 1 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        change thetaMech zc θ (a (m + 1)) (b (m + 1)) (stepComp _ m 1) = 1
        rw [ihm (by omega), h1 (m + 1) (by simp only [mem_Icc]; omega)]
    have hc := (hone _ _ (ha _ hlast) (hb _ hlast) (h1 _ hlast)).comp_of_eq (1 : ℝ)
      (ih (fun k hk => ha k (hsub hk)) (fun k hk => hb k (hsub hk))
        (fun k hk => h1 k (hsub hk))) (hfix N (by omega)).symm
    rw [prod_Icc_succ_top (by omega), mul_comm]
    exact hc

/-! ### A quadratic mechanism -/

/-- **A quadratic map.** For real numbers $a$ and $b$, `quadMap a b` is the map
$z \mapsto a (b + z)^2 - b$.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 3.2)][grosjean2017coalescence]. -/
def quadMap (a b z : ℝ) : ℝ := a * (b + z) ^ 2 - b

/-- **Iterates of the quadratic map.** For real numbers $a$, $b$, $z$ and every natural number
$n$, the $n$-th iterate of $f(z) = a (b + z)^2 - b$ is
$f^{\circ n}(z) = a^{2^n - 1} (b + z)^{2^n} - b$.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 3.2, Eq. (14))][grosjean2017coalescence]. -/
theorem quadMap_iterate (a b z : ℝ) (n : ℕ) :
    (quadMap a b)^[n] z = a ^ (2 ^ n - 1) * (b + z) ^ 2 ^ n - b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]
      omega
    rw [Function.iterate_succ_apply', ih, quadMap, e]
    ring

/-- **The quadratic coalescing mechanisms.** For real numbers $a$, $b$ and every natural number
$n$, with $f(z) = a (b + z)^2 - b$ and $c_n = f^{\circ n}(1)$, `quadStep a b n` is the map
$z \mapsto f(c_n z) / f(c_n)$, a total real function. For $a, b > 0$ and $a b \ge 1$, the case
`quadStep_spec` treats, $f(c_n) > 0$ and it is the generating function of a law on
$\{0, 1, 2\}$, the coalescing mechanism $f_{n+1}$ at step $n + 1$; when $f(c_n) = 0$, Lean's
convention $x / 0 = 0$ makes it the zero function.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 3.2, Proposition 4 and its proof)][grosjean2017coalescence]. -/
noncomputable def quadStep (a b : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  quadMap a b ((quadMap a b)^[n] 1 * z) / quadMap a b ((quadMap a b)^[n] 1)

-- With `a b ≥ 1`, the map at least doubles every `c ≥ 0`.
private theorem two_mul_le_quadMap {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a * b)
    (hc : 0 ≤ c) : 2 * c ≤ quadMap a b c := by
  unfold quadMap
  nlinarith [mul_nonneg ha.le (sq_nonneg c), mul_nonneg hb.le (sub_nonneg.2 hab),
    mul_le_mul_of_nonneg_right hab hc]

-- The iterates at `1` are at least `1`.
private theorem one_le_quadMap_iterate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a * b)
    (n : ℕ) : 1 ≤ (quadMap a b)^[n] 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    linarith [two_mul_le_quadMap ha hb hab (zero_le_one.trans ih)]

/-- **The normalized iterates of a quadratic map are an explicit coalescence process.** Let
$a, b > 0$ with $a b \ge 1$, let $f(z) = a (b + z)^2 - b$, and let
$f_{n+1}(z) = f(c_n z) / f(c_n)$ with $c_n = f^{\circ n}(1)$. Then:

* every $f_{n+1}$ is the generating function of a law on $\{0, 1, 2\}$:
  $f_{n+1}(z) = p_0 + p_1 z + p_2 z^2$ with $p_0, p_1, p_2 \ge 0$ and $p_0 + p_1 + p_2 = 1$;
* for every $n$ and $z$, $f_n(f_{n-1}(\cdots f_1(z))) = f^{\circ n}(z) / f^{\circ n}(1)$.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 3.2, Proposition 4 and Eqs. (15)–(16))][grosjean2017coalescence]. -/
theorem quadStep_spec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a * b) :
    (∀ n, ∃ p₀ p₁ p₂ : ℝ, 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₀ + p₁ + p₂ = 1 ∧
      ∀ z, quadStep a b n z = p₀ + p₁ * z + p₂ * z ^ 2) ∧
    ∀ n z, stepComp (fun k => quadStep a b (k - 1)) n z =
      (quadMap a b)^[n] z / (quadMap a b)^[n] 1 := by
  refine ⟨fun n => ?_, fun n z => ?_⟩
  · set c := (quadMap a b)^[n] 1 with hc
    have hc1 : 1 ≤ c := one_le_quadMap_iterate ha hb hab n
    have hD : 0 < quadMap a b c := by
      linarith [two_mul_le_quadMap ha hb hab (zero_le_one.trans hc1)]
    refine ⟨b * (a * b - 1) / quadMap a b c, 2 * a * b * c / quadMap a b c,
      a * c ^ 2 / quadMap a b c, div_nonneg (mul_nonneg hb.le (by linarith)) hD.le,
      div_nonneg (by positivity) hD.le, div_nonneg (by positivity) hD.le, ?_, fun z => ?_⟩
    · field_simp
      unfold quadMap
      ring
    · simp only [quadStep, ← hc]
      field_simp
      unfold quadMap
      ring
  · induction n with
    | zero => simp [stepComp]
    | succ n ih =>
      have hc : (quadMap a b)^[n] 1 ≠ 0 :=
        (zero_lt_one.trans_le (one_le_quadMap_iterate ha hb hab n)).ne'
      change quadStep a b (n + 1 - 1) (stepComp _ n z) = _
      rw [ih, Nat.add_sub_cancel, quadStep, mul_div_cancel₀ _ hc,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

end Domains.Biology.PopulationGenetics.Coalescent.BoxFilling

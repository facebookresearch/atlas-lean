/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.Analysis.Complex.HartogsExtension

/-!
# Semiadditivity of analytic capacity

The analytic capacity of a set `K ⊆ ℂ` is `γ(K) = sup |f'(∞)|` over the functions `f` holomorphic on
`ℂ \ K` with `|f| ≤ 1` and `f(z) → 0` as `z → ∞`, where `f'(∞) = lim_{z → ∞} z f(z)`, valued in
`ℝ≥0∞`. This file proves that `γ` is semiadditive on compact sets: there is a constant `M` with
`γ(K₁ ∪ K₂) ≤ M (γ(K₁) + γ(K₂))` for all compact `K₁, K₂ ⊆ ℂ`.

Below, `Ns` abbreviates the namespace
`MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted`.

## Main definitions

* `Ns.derivativesAtInfinity`: the values `f'(∞)` of the admissible functions of a set.
* `Ns.analyticCapacity`: analytic capacity.
* `Ns.analyticCapacitySemiadditive`: the statement that analytic capacity is semiadditive.

## Main results

* `Ns.analyticCapacitySemiadditive_holds`: analytic capacity is semiadditive.

## Outline of the proof

The proof compares `γ` with a capacity defined by positive measures, as the source does, but works
with finite sums over grid points.

* *Reduction.* By scaling and an ultrafilter limit of functions exceeding a capacity threshold it is
  enough to treat finite unions of closed unit cells centred at points of `ℤ²`. For a finite set `S`
  of grid points let `κ(S)` be the supremum of masses of measures on `S` that have linear growth at
  radii `r ≥ 1` and whose maximal truncated Cauchy transform (truncations `r ≥ 1`) is of weak type
  `(1, 1)` with constant one. Clearly `κ(S ∪ T) ≤ κ(S) + κ(T)`.
* *Lower bound for `γ`.* A separation argument turns the weak type inequality into a density for
  which the Cauchy transform is bounded, so `κ(S)` is at most a constant times `γ` of the cells.
* *A `T(b)` theorem.* Suppressed Cauchy kernels, two independent random dyadic lattices and
  martingale differences adapted to a bounded function `b` show that a measure `m` for which the
  Cauchy transform of `b m` is bounded off a small set, and `b` has a large integral, is bounded in
  `L²` on a large subset. A Cotlar inequality and a Calderón–Zygmund decomposition for measures with
  linear growth then give the weak type `(1, 1)` inequality.
* *Covering.* A separation argument also gives a dual potential for `κ(S)`. The dyadic Whitney
  squares of the set where the maximal function of this potential is large cover `S`; the sum of
  `κ` over the parts of `S` near these squares and `κ` of their union are at most a constant times
  `κ(S)`.
* *Upper bound for `γ`.* By induction on the number of cells `γ ≤ C κ`. A function above a capacity
  threshold is localized to the Whitney squares with a `C²` partition of unity (Vitushkin's
  localization),
  its localized derivatives at infinity are spread uniformly over the squares, and the `T(b)`
  theorem applies to the resulting measure.

## References

* W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary Edition
  (2019), arXiv:1809.07200, Problem 7.39 (J. Korevaar). Problem statement from UnsolvedMath record
  UM-02307039 (`AMR-022-7039`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0; the analytic capacity
  definition follows `OpenConjectures/Analysis/AnalyticCapacityExactSubadditivity` (with
  normalization `f(∞) = 0`).
* X. Tolsa, Painlevé's problem and the semiadditivity of analytic capacity, Acta Math. 190 (2003),
  105-149; arXiv:math/0204027, https://doi.org/10.1007/BF02393237.
-/

@[expose] public section

namespace MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted

open Filter Topology
open scoped ENNReal NNReal

/-- The derivatives at infinity `f'(∞) = lim_{z → ∞} z f(z)` of the analytic functions `f` on
`ℂ \ K` with `|f| ≤ 1` and `f(∞) = 0`. -/
def derivativesAtInfinity (K : Set ℂ) : Set ℂ :=
  {a | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Kᶜ ∧ (∀ z ∉ K, ‖f z‖ ≤ 1) ∧
    Tendsto f (cocompact ℂ) (𝓝 0) ∧ Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 a)}

/-- The analytic capacity `γ(K) = sup |f'(∞)|`. -/
noncomputable def analyticCapacity (K : Set ℂ) : ℝ≥0∞ :=
  ⨆ a : derivativesAtInfinity K, (‖(a : ℂ)‖₊ : ℝ≥0∞)

/-- The subadditivity problem for analytic capacity, with a positive answer: there is a constant
`M` with `γ(K₁ ∪ K₂) ≤ M (γ(K₁) + γ(K₂))` for all compact `K₁, K₂ ⊆ ℂ` (semiadditivity). -/
def analyticCapacitySemiadditive : Prop :=
  ∃ M : ℝ≥0, ∀ K₁ K₂ : Set ℂ, IsCompact K₁ → IsCompact K₂ →
    analyticCapacity (K₁ ∪ K₂) ≤ M * (analyticCapacity K₁ + analyticCapacity K₂)

end MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted

end

noncomputable section

namespace MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted

namespace Grid

open Filter
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Grid points, suppressed Cauchy kernels and finite sums -/

/-- Grid points. -/
private abbrev P := ℤ × ℤ
/-- The complex number of a grid point. -/
private def c (x : P) : ℂ := ⟨(x.1 : ℝ), (x.2 : ℝ)⟩
/-- Euclidean distance of grid points. -/
private def dst (x y : P) : ℝ := ‖c x - c y‖
/-- 1-Lipschitz and at least 1. -/
private def Lip (Θ : P → ℝ) : Prop := (∀ x, 1 ≤ Θ x) ∧ ∀ x y, Θ x ≤ Θ y + dst x y
/-- suppressed Cauchy kernel -/
private def K (Θ : P → ℝ) (x y : P) : ℂ := conj (c x - c y) / ((dst x y ^ 2 + Θ x * Θ y : ℝ) : ℂ)
/-- constant suppression radius `r` -/
private def cst (r : ℝ) : P → ℝ := fun _ => r
/-- transform of the complex measure `f` on `F` -/
private def op (Θ : P → ℝ) (F : Finset P) (f : P → ℂ) (x : P) : ℂ := ∑ y ∈ F, K Θ x y * f y
/-- Total variation of the complex measure `f` on `F`. -/
private def l1 (F : Finset P) (f : P → ℂ) : ℝ := ∑ y ∈ F, ‖f y‖
open scoped Classical in
/-- mass of the set `A` -/
private def ms (F : Finset P) (m : P → ℝ) (A : P → Prop) : ℝ := ∑ x ∈ F with A x, m x
/-- mass of a ball -/
private def bm (F : Finset P) (m : P → ℝ) (x : P) (r : ℝ) : ℝ := ms F m (fun y => dst x y ≤ r)
/-- `L²(m)` norm -/
private def nn (F : Finset P) (m : P → ℝ) (f : P → ℂ) : ℝ := √(∑ x ∈ F, ‖f x‖ ^ 2 * m x)
/-- bilinear form of the kernel on `L²(m)` -/
private def B (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (f g : P → ℂ) : ℂ :=
  ∑ x ∈ F, ∑ y ∈ F, K Θ x y * f y * g x * m x * m y
open scoped Classical in
/-- The function `f` restricted to `A`, extended by zero. -/
private def ind (A : P → Prop) (f : P → ℂ) : P → ℂ := fun x => if A x then f x else 0

/-! ### The capacity of a finite set of grid points -/

/-- Measures on `F` with linear growth at radii `r ≥ 1` whose maximal truncated Cauchy transform
(for truncations `r ≥ 1`) is of weak type `(1, 1)` with constant one. -/
private def Adm (F : Finset P) (σ : P → ℝ) : Prop :=
  (∀ x, 0 ≤ σ x) ∧ (∀ x, x ∉ F → σ x = 0) ∧ (∀ x r, 1 ≤ r → bm F σ x r ≤ r) ∧
  ∀ (Λ : Finset P) (l : P → ℂ) (t : ℝ), 0 < t →
    t * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) ≤ l1 Λ l
/-- The supremum of masses of measures in `Adm F`. -/
private def kap (F : Finset P) : ℝ := sSup {M | ∃ σ, Adm F σ ∧ M = ∑ x ∈ F, σ x}

/-! ### Shifted dyadic lattices and adapted martingale differences -/

/-- index of the level `k` square (side `2^k`) of the lattice shifted by `w` containing `x` -/
private def q (w : P) (k : ℕ) (x : P) : P := ((x.1 + w.1) / 2 ^ k, (x.2 + w.2) / 2 ^ k)
/-- `y` is within `ρ` of another level `k` square -/
private def strip (w : P) (k : ℕ) (ρ : ℝ) (y : P) : Prop := ∃ z, dst y z ≤ ρ ∧ q w k z ≠ q w k y
/-- shifts: the `4^L` shifts `w` with `u + w ∈ [0, 2^L)²`. If `F ⊆ u + [0,2^L)²` then `F` lies in
one
level `L+1` square for each such shift -/
private def W (L : ℕ) (u : P) : Finset P :=
  Finset.Ico (-u.1) (-u.1 + 2 ^ L) ×ˢ Finset.Ico (-u.2) (-u.2 + 2 ^ L)
/-- Mass of the level `k` square containing `x`. -/
private def cm (F : Finset P) (m : P → ℝ) (w : P) (k : ℕ) (x : P) : ℝ := ms F m (fun y => q w k y =
    q w k x)
open scoped Classical in
/-- `∫_Q h dm`, `Q` the level `k` square containing `x` -/
private def ci (F : Finset P) (m : P → ℝ) (w : P) (k : ℕ) (h : P → ℂ) (x : P) : ℂ :=
  ∑ y ∈ F with q w k y = q w k x, h y * m y
/-- `⟨h⟩_Q / ⟨b⟩_Q` -/
private def co (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (k : ℕ) (h : P → ℂ) (x : P) : ℂ :=
  ci F m w k h x / ci F m w k b x
open scoped Classical in
/-- `b`-adapted conditional expectation; `tr k x` says that the level `k` square of `x` is transit
-/
private def Ek (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (tr : ℕ → P → Prop) (k : ℕ) (f : P →
    ℂ)
    (x : P) : ℂ := if tr k x then co F m b w k f x * b x else f x
/-- martingale difference: parent level `k+1`, children level `k` -/
private def Dk (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (tr : ℕ → P → Prop) (k : ℕ) (f : P →
    ℂ)
    (x : P) : ℂ := Ek F m b w tr k f x - Ek F m b w tr (k + 1) f x
open scoped Classical in
/-- size majorant of `Dk`, constant on transit children -/
private def Ds (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (tr : ℕ → P → Prop) (k : ℕ) (f : P →
    ℂ)
    (x : P) : ℝ := if tr k x then ‖co F m b w k f x - co F m b w (k + 1) f x‖
      else ‖Dk F m b w tr k f x‖
/-- a lattice with top level `L`, transit squares, accretivity constant `cd` -/
private structure Sys (F : Finset P) (m : P → ℝ) (b : P → ℂ) (cd : ℝ) (w : P) (L : ℕ)
    (tr : ℕ → P → Prop) : Prop where
  ne : F.Nonempty
  mpos : ∀ x ∈ F, 0 < m x
  bb : ∀ x, ‖b x‖ ≤ 1
  top : ∀ x ∈ F, ∀ y ∈ F, q w L x = q w L y
  trtop : ∀ x ∈ F, tr L x
  trup : ∀ k x, tr k x → tr (k + 1) x
  trcube : ∀ k x y, q w k x = q w k y → (tr k x ↔ tr k y)
  acc : ∀ k ≤ L, ∀ x ∈ F, tr k x → cd * cm F m w k x ≤ ‖ci F m w k b x‖
/-- hypotheses on the suppressed kernel -/
private structure KH (F : Finset P) (m : P → ℝ) (b : P → ℂ) (Θ : P → ℝ) (C1 : ℝ) : Prop where
  lip : Lip Θ
  gr : ∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C1 * r
  tb : ∀ x ∈ F, ‖op Θ F (fun y => b y * m y) x‖ ≤ C1
/-- the kernel is suppressed inside terminal squares: `Θ x ≥ dist (x, F \ Q)` -/
private def Sup (F : Finset P) (Θ : P → ℝ) (w : P) (L : ℕ) (tr : ℕ → P → Prop) : Prop :=
  ∀ k ≤ L, ∀ x ∈ F, ∀ ρ : ℝ, ¬ tr k x → (∀ y ∈ F, dst x y ≤ ρ → q w k y = q w k x) → ρ ≤ Θ x
/-- `ψ` (decomposed in the lattice `w'`) only uses squares that are good with respect to `w` -/
private def Good (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w w' : P) (L : ℕ) (tr' : ℕ → P → Prop) (m0
    : ℕ)
    (ψ : P → ℂ) : Prop :=
  ∀ l < L, ∀ y ∈ F, Dk F m b w' tr' l ψ y ≠ 0 → ∀ y', q w' (l + 1) y' = q w' (l + 1) y →
    ∀ k, l + 1 + m0 ≤ k → k ≤ L → ∀ z, dst y' z ≤ 10 * 2 ^ ((k + l + 1) / 2) → q w k z = q w k y'

/-! ### Whitney tiles -/

/-- `lev x` is the level of the tile (dyadic square of the unshifted lattice) containing `x` -/
private def Wh (lev : P → ℕ) : Prop :=
  (∀ x y, q 0 (lev x) y = q 0 (lev x) x → lev y = lev x) ∧
  ∀ x y, dst x y ≤ 100 * 2 ^ lev x → lev y ≤ lev x + 1 ∧ lev x ≤ lev y + 1
/-- The level and the index of the tile containing `x`. -/
private def tile (lev : P → ℕ) (x : P) : ℕ × P := (lev x, q 0 (lev x) x)
/-- the level `k` square of the unshifted lattice containing `x`, as a finset -/
private def ts (k : ℕ) (x : P) : Finset P :=
  Finset.Ico (x.1 / 2 ^ k * 2 ^ k) (x.1 / 2 ^ k * 2 ^ k + 2 ^ k) ×ˢ
    Finset.Ico (x.2 / 2 ^ k * 2 ^ k) (x.2 / 2 ^ k * 2 ^ k + 2 ^ k)
open scoped Classical in
/-- points of `S` within `4 * side` of the tile of `x` -/
private def near (S : Finset P) (lev : P → ℕ) (x : P) : Finset P :=
  {s ∈ S | ∃ y, tile lev y = tile lev x ∧ dst y s ≤ 4 * 2 ^ lev x}
/-- potential of `l`, `τ` is large at `z` -/
private def bad (Λ : Finset P) (l : P → ℂ) (J : Finset (P × ℕ)) (τ : P × ℕ → ℝ) (D t : ℝ) (z : P) :
    Prop :=
  (∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l z‖) ∨ (∃ r, 1 ≤ r ∧ t * r < bm Λ (fun y => ‖l y‖) z r) ∨
    t < ∑ j ∈ J, if dst z j.1 ≤ D * 2 ^ j.2 then τ j / 2 ^ j.2 else 0

/-! ### Unit cells and the pairing with test functions -/

/-- The closed unit square centred at a grid point. -/
private def cell (s : P) : Set ℂ := {z | |z.re - s.1| ≤ 1 / 2 ∧ |z.im - s.2| ≤ 1 / 2}
/-- The union of the cells of `S`. -/
private def cells (S : Finset P) : Set ℂ := ⋃ s ∈ S, cell s
/-- admissible function for the capacity of `cells S` with derivative `a` at infinity -/
private structure AF (S : Finset P) (f : ℂ → ℂ) (a : ℂ) : Prop where
  dif : DifferentiableOn ℂ f (cells S)ᶜ
  bd : ∀ z ∉ cells S, ‖f z‖ ≤ 1
  zero : Tendsto f (cocompact ℂ) (𝓝 0)
  der : Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 a)
open scoped Classical in
/-- pairing `⟨∂̄f/π, φ⟩ = -π⁻¹ ∫ f ∂̄φ`, with `f` replaced by `0` on the cells -/
private def pr (f : ℂ → ℂ) (S : Finset P) (φ : ℂ → ℂ) : ℂ :=
  -(Real.pi : ℂ)⁻¹ * ∫ z, (if z ∈ cells S then 0 else f z) *
    MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z

/-! ### Suppressed kernels and distances -/

section

private theorem dst_comm (x y : P) : dst x y = dst y x := norm_sub_rev _ _
private theorem dst_tri (x y z : P) : dst x z ≤ dst x y + dst y z :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
/-- comparison of `dst` with the coordinates -/
private theorem dst_coord (x y : P) : |(x.1 : ℝ) - y.1| ≤ dst x y ∧ |(x.2 : ℝ) - y.2| ≤ dst x y ∧
    dst x y ≤ |(x.1 : ℝ) - y.1| + |(x.2 : ℝ) - y.2| :=
  ⟨Complex.abs_re_le_norm (c x - c y), Complex.abs_im_le_norm (c x - c y),
    Complex.norm_le_abs_re_add_abs_im (c x - c y)⟩
private theorem dst_nonneg (x y : P) : 0 ≤ dst x y := norm_nonneg _
private theorem dst_one {x y : P} (h : x ≠ y) : 1 ≤ dst x y := by
  obtain ⟨h1, h2, -⟩ := dst_coord x y
  have key : ∀ a b : ℤ, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - b| := fun a b hab => by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hab)
  by_cases h3 : x.1 = y.1
  · exact (key _ _ fun h4 => h (Prod.ext h3 h4)).trans h2
  · exact (key _ _ h3).trans h1
private theorem kera_div {a b w : ℤ} {k : ℕ} (h : (a + w) / 2 ^ k = (b + w) / 2 ^ k) :
    |(a : ℝ) - b| ≤ 2 ^ k := by
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  have h1 := Int.mul_ediv_add_emod (a + w) (2 ^ k)
  have h2 := Int.mul_ediv_add_emod (b + w) (2 ^ k)
  have h3 := Int.emod_nonneg (a + w) hp.ne'
  have h4 := Int.emod_nonneg (b + w) hp.ne'
  have h5 := Int.emod_lt_of_pos (a + w) hp
  have h6 := Int.emod_lt_of_pos (b + w) hp
  rw [h] at h1
  have h7 : |a - b| ≤ 2 ^ k := abs_le.2 ⟨by linarith, by linarith⟩
  exact_mod_cast h7
/-- same level `k` square implies distance `≤ 2 * 2^k` -/
private theorem dst_of_q {w : P} {k : ℕ} {x y : P} (h : q w k x = q w k y) : dst x y ≤ 2 * 2 ^ k :=
    by
  have h1 := kera_div (congrArg Prod.fst h)
  have h2 := kera_div (congrArg Prod.snd h)
  linarith [(dst_coord x y).2.2]

private theorem lip_cst {r : ℝ} (hr : 1 ≤ r) : Lip (cst r) :=
  ⟨fun _ => hr, fun x y => le_add_of_nonneg_right (dst_nonneg x y)⟩
private theorem lip_max {Θ Θ' : P → ℝ} (h : Lip Θ) (h' : Lip Θ') : Lip (fun x => max (Θ x) (Θ' x))
    :=
  ⟨fun x => (h.1 x).trans (le_max_left _ _), fun x y => max_le
    ((h.2 x y).trans (add_le_add_left (le_max_left _ _) _))
    ((h'.2 x y).trans (add_le_add_left (le_max_right _ _) _))⟩

private theorem ker_antisymm (Θ : P → ℝ) (x y : P) : K Θ y x = -K Θ x y := by
  unfold K
  rw [dst_comm y x, mul_comm (Θ y), ← neg_sub (c x) (c y), map_neg, neg_div]

/-- lower bound of the denominator -/
private theorem kera_den {Θ : P → ℝ} (h : Lip Θ) (x y : P) :
    (dst x y + Θ x) ^ 2 / 4 ≤ dst x y ^ 2 + Θ x * Θ y := by
  have h1 := h.2 x y
  have h2 := h.1 x
  have h3 : Θ x * (Θ x - dst x y) ≤ Θ x * Θ y :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [sq_nonneg (dst x y - Θ x)]
private theorem kera_abs {Θ : P → ℝ} (h : Lip Θ) (x y : P) : |Θ x - Θ y| ≤ dst x y := by
  have h1 := h.2 x y
  have h2 := h.2 y x
  rw [dst_comm y x] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩
private theorem kera_norm {Θ : P → ℝ} (h : Lip Θ) (x y : P) :
    ‖K Θ x y‖ = dst x y / (dst x y ^ 2 + Θ x * Θ y) := by
  have h1 := h.1 x
  have h2 := h.1 y
  have h3 : 0 ≤ dst x y ^ 2 + Θ x * Θ y := by positivity
  rw [K, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg h3]
  rfl

private theorem kera_size {t a b : ℝ} (ht : 0 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a ≤ b + t) :
    t * (t + a) ≤ 2 * (t ^ 2 + a * b) := by
  have h3 : a * (a - t) ≤ a * b := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : 0 ≤ a * b := by positivity
  rcases le_total a t with h5 | h5
  · nlinarith [mul_le_mul_of_nonneg_left h5 ht]
  · nlinarith [mul_nonneg (sub_nonneg.2 h5) (by linarith : 0 ≤ 2 * a - t)]
private theorem ker_size {Θ : P → ℝ} (h : Lip Θ) (x y : P) : ‖K Θ x y‖ ≤ 2 / (dst x y + Θ x) := by
  have h1 := h.1 x
  have h2 := h.1 y
  have h0 := dst_nonneg x y
  rw [kera_norm h, div_le_div_iff₀ (by positivity) (by positivity)]
  exact kera_size h0 h1 h2 (h.2 x y)

/-- difference of two fractions -/
private theorem kera_frac (u u' : ℂ) {D D' : ℝ} (hD : 0 < D) (hD' : 0 < D') :
    ‖conj u / (D : ℂ) - conj u' / (D' : ℂ)‖ ≤ ‖u - u'‖ / D + ‖u'‖ * |D' - D| / (D * D') := by
  have h1 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have h2 : (D' : ℂ) ≠ 0 := by exact_mod_cast hD'.ne'
  have h3 : conj u / (D : ℂ) - conj u' / (D' : ℂ) =
      conj (u - u') / (D : ℂ) + conj u' * ((D' - D : ℝ) : ℂ) / ((D * D' : ℝ) : ℂ) := by
    rw [map_sub]
    push_cast
    field_simp
    ring
  rw [h3]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hD.le,
    Real.norm_of_nonneg (mul_pos hD hD').le, Real.norm_eq_abs]

private theorem kera_fin {A D D' s N : ℝ} (hA : 0 < A) (hD : A ^ 2 / 4 ≤ D) (hD' : A ^ 2 / 16 ≤ D')
    (hs : 0 ≤ s) (hN : N ≤ 6 * A ^ 2 * s) :
    s / D + N / (D * D') ≤ 400 * s / A ^ 2 := by
  have h1 : s / D ≤ s / (A ^ 2 / 4) := div_le_div_of_nonneg_left hs (by positivity) hD
  have h2 : N / (D * D') ≤ 6 * A ^ 2 * s / (A ^ 2 / 4 * (A ^ 2 / 16)) :=
    div_le_div₀ (by positivity) hN (by positivity)
      (mul_le_mul hD hD' (by positivity) (le_trans (by positivity) hD))
  have h3 : s / (A ^ 2 / 4) + 6 * A ^ 2 * s / (A ^ 2 / 4 * (A ^ 2 / 16)) = 388 * s / A ^ 2 := by
    field_simp
    ring
  have h4 : 388 * s / A ^ 2 ≤ 400 * s / A ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith
private theorem kera_num {t t' a b b' s : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (ha : 1 ≤ a)
    (h1 : |t' - t| ≤ s) (h2 : |b' - b| ≤ s) (h3 : 2 * s ≤ t + a) :
    t' * |t' ^ 2 + a * b' - (t ^ 2 + a * b)| ≤ 6 * (t + a) ^ 2 * s := by
  have hs : 0 ≤ s := (abs_nonneg _).trans h1
  have h4 : t' ≤ 3 / 2 * (t + a) := by linarith [(abs_le.1 h1).2]
  have h5 : |t' ^ 2 + a * b' - (t ^ 2 + a * b)| ≤ 7 / 2 * (t + a) * s := by
    have e : t' ^ 2 + a * b' - (t ^ 2 + a * b) = (t' - t) * (t' + t) + a * (b' - b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg ht' ht), abs_of_nonneg (by linarith : 0 ≤ a)]
    have h6 : |t' - t| * (t' + t) ≤ s * (3 / 2 * (t + a) + t) :=
      mul_le_mul h1 (by linarith) (by linarith) hs
    have h7 : a * |b' - b| ≤ a * s := mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith [mul_nonneg ht hs, mul_nonneg (by linarith : 0 ≤ a) hs]
  have h8 := mul_le_mul h4 h5 (abs_nonneg _) (by linarith)
  have h9 : 0 ≤ (t + a) ^ 2 * s := by positivity
  linarith [h8, h9, (by ring : 3 / 2 * (t + a) * (7 / 2 * (t + a) * s) =
    21 / 4 * ((t + a) ^ 2 * s))]

private theorem ker_reg : ∃ C > 0, ∀ Θ : P → ℝ, Lip Θ → ∀ x y y', 2 * dst y y' ≤ dst x y + Θ x →
    ‖K Θ x y - K Θ x y'‖ ≤ C * dst y y' / (dst x y + Θ x) ^ 2 := by
  refine ⟨400, by norm_num, fun Θ h x y y' hs => ?_⟩
  have ha := h.1 x
  have ht := dst_nonneg x y
  have ht' := dst_nonneg x y'
  have hA : 0 < dst x y + Θ x := by linarith
  have hD := kera_den h x y
  have t1 := dst_tri x y y'
  have t2 := dst_tri x y' y
  rw [dst_comm y' y] at t2
  have hD' : (dst x y + Θ x) ^ 2 / 16 ≤ dst x y' ^ 2 + Θ x * Θ y' := by
    have h1 := kera_den h x y'
    have h2 : ((dst x y + Θ x) / 2) ^ 2 ≤ (dst x y' + Θ x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith [(by ring : ((dst x y + Θ x) / 2) ^ 2 = (dst x y + Θ x) ^ 2 / 4)]
  have h3 := kera_frac (c x - c y) (c x - c y') (lt_of_lt_of_le (by positivity) hD)
    (lt_of_lt_of_le (by positivity) hD')
  have h4 : ‖c x - c y - (c x - c y')‖ = dst y y' := by
    rw [sub_sub_sub_cancel_left, dst_comm]
    rfl
  rw [h4] at h3
  refine h3.trans (kera_fin hA hD hD' (dst_nonneg y y') ?_)
  have h5 : |dst x y' - dst x y| ≤ dst y y' := abs_le.2 ⟨by linarith, by linarith⟩
  refine kera_num ht ht' ha h5 ?_ hs
  rw [abs_sub_comm]
  exact kera_abs h y y'

private theorem ker_cmp : ∃ C > 0, ∀ Θ Θ' : P → ℝ, Lip Θ → Lip Θ' → ∀ x y, Θ x = Θ' x →
    ‖K Θ x y - K Θ' x y‖ ≤ C * Θ x / (dst x y + Θ x) ^ 2 := by
  refine ⟨32, by norm_num, fun Θ Θ' h h' x y e => ?_⟩
  have ha := h.1 x
  have ht := dst_nonneg x y
  have hA : 0 < dst x y + Θ x := by linarith
  have hD := kera_den h x y
  have hD' := kera_den h' x y
  have b1 := kera_abs h x y
  have b2 := kera_abs h' x y
  rw [← e] at hD' b2
  have h3 := kera_frac (c x - c y) (c x - c y) (lt_of_lt_of_le (by positivity) hD)
    (lt_of_lt_of_le (by positivity) hD')
  rw [sub_self, norm_zero, zero_div, zero_add] at h3
  unfold K
  rw [← e]
  refine h3.trans ?_
  have h5 : |dst x y ^ 2 + Θ x * Θ' y - (dst x y ^ 2 + Θ x * Θ y)| ≤ Θ x * (2 * dst x y) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Θ x)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have h6 : dst x y * |dst x y ^ 2 + Θ x * Θ' y - (dst x y ^ 2 + Θ x * Θ y)| ≤
      2 * Θ x * (dst x y + Θ x) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h5 ht).trans ?_
    have h7 : dst x y ^ 2 ≤ (dst x y + Θ x) ^ 2 := pow_le_pow_left₀ ht (by linarith) 2
    have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 2 * Θ x)
    linarith [(by ring : dst x y * (Θ x * (2 * dst x y)) = 2 * Θ x * dst x y ^ 2)]
  refine (div_le_div₀ (by positivity) h6 (by positivity)
    (mul_le_mul hD hD' (by positivity) (le_trans (by positivity) hD))).trans (le_of_eq ?_)
  field_simp
  ring

end

/-! ### Poisson sums and good points -/

section

private theorem kerb_ite (n : ℕ) {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 < ρ) (h : t ≤ 2 ^ n * ρ) :
    1 / (t + ρ) ^ 2 ≤ ∑ i ∈ Finset.range (n + 1),
      4 / (4 ^ i * ρ ^ 2) * (if t ≤ 2 ^ i * ρ then 1 else 0) := by
  induction n with
  | zero =>
    have h' : t ≤ ρ := by simpa using h
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, h', ite_true,
      mul_one]
    apply div_le_div₀ (by norm_num) (by norm_num) (by positivity)
    exact pow_le_pow_left₀ hρ.le (by linarith) 2
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h1 : t ≤ 2 ^ n * ρ
    · refine (ih h1).trans (le_add_of_nonneg_right ?_)
      split_ifs; positivity
    · push Not at h1
      rw [ite_eq_left h, mul_one]
      refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ?_))
      · have e : (4 : ℝ) / (4 ^ (n + 1) * ρ ^ 2) = 1 / (2 ^ n * ρ) ^ 2 := by
          have e2 : ((2 : ℝ) ^ n * ρ) ^ 2 = 4 ^ n * ρ ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
          rw [e2, pow_succ]
          field_simp
        rw [e]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      · split_ifs <;> positivity

private theorem kerb_geom (n : ℕ) : ∑ i ∈ Finset.range n, (1 : ℝ) / 2 ^ i ≤ 2 := by
  have h : ∑ i ∈ Finset.range n, (1 : ℝ) / 2 ^ i = 2 - 2 / 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [h]
  have : (0 : ℝ) ≤ 2 / 2 ^ n := by positivity
  linarith

private theorem kerb_exists_pow (F : Finset P) (x : P) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n : ℕ, ∀ y ∈ F, dst x y ≤ 2 ^ n * ρ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∑ y ∈ F, dst x y) / ρ) (one_lt_two (α := ℝ))
  refine ⟨n, fun y hy => ?_⟩
  have h1 := Finset.single_le_sum (f := fun y => dst x y) (fun i _ => dst_nonneg x i) hy
  rw [div_lt_iff₀ hρ] at hn
  exact h1.trans hn.le

private theorem kerb_bm (F : Finset P) (m : P → ℝ) (x : P) (r : ℝ) :
    ∑ y ∈ F, m y * (if dst x y ≤ r then 1 else 0) = bm F m x r := by
  unfold bm ms
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- growth at `x` for radii `≥ ρ` gives a Poisson bound -/
private theorem pois_sum {F : Finset P} {m : P → ℝ} (hm : ∀ x, 0 ≤ m x) {x : P} {ρ A : ℝ} (hρ : 0 <
    ρ)
    (hA : 0 ≤ A) (hg : ∀ r, ρ ≤ r → bm F m x r ≤ A * r) :
    ∑ y ∈ F, m y / (dst x y + ρ) ^ 2 ≤ 16 * A / ρ := by
  obtain ⟨n, hn⟩ := kerb_exists_pow F x hρ
  have h1 : ∀ y ∈ F, m y / (dst x y + ρ) ^ 2 ≤ ∑ i ∈ Finset.range (n + 1),
      4 / (4 ^ i * ρ ^ 2) * (m y * (if dst x y ≤ 2 ^ i * ρ then 1 else 0)) := by
    intro y hy
    have h := mul_le_mul_of_nonneg_left
      (kerb_ite n (dst_nonneg x y) hρ (hn y hy)) (hm y)
    rw [mul_one_div, Finset.mul_sum] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => by ring))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ i ∈ Finset.range (n + 1), ∑ y ∈ F, 4 / (4 ^ i * ρ ^ 2) *
      (m y * (if dst x y ≤ 2 ^ i * ρ then 1 else 0)) ≤ 4 * A / ρ * (1 / 2 ^ i) := by
    intro i _
    rw [← Finset.mul_sum, kerb_bm]
    have h3 := hg (2 ^ i * ρ) (le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num)))
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    have e2 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
    rw [e2]
    field_simp
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (kerb_geom (n + 1)) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hρ.le

private theorem kerb_card (F : Finset P) (x0 : P) (r : ℝ) (hr : 1 ≤ r)
    (h : ∀ y ∈ F, dst x0 y ≤ r) : (F.card : ℝ) ≤ 9 * r ^ 2 := by
  have hsub : F ⊆ Finset.Icc (x0.1 - ⌊r⌋) (x0.1 + ⌊r⌋) ×ˢ Finset.Icc (x0.2 - ⌊r⌋) (x0.2 + ⌊r⌋) := by
    intro y hy
    obtain ⟨h1, h2, -⟩ := dst_coord x0 y
    have h1' := abs_le.1 (h1.trans (h y hy))
    have h2' := abs_le.1 (h2.trans (h y hy))
    have a1 : x0.1 - y.1 ≤ ⌊r⌋ := Int.le_floor.2 (by push_cast; linarith [h1'.2])
    have a2 : y.1 - x0.1 ≤ ⌊r⌋ := Int.le_floor.2 (by push_cast; linarith [h1'.1])
    have a3 : x0.2 - y.2 ≤ ⌊r⌋ := Int.le_floor.2 (by push_cast; linarith [h2'.2])
    have a4 : y.2 - x0.2 ≤ ⌊r⌋ := Int.le_floor.2 (by push_cast; linarith [h2'.1])
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hc := Finset.card_le_card hsub
  have h0 : 0 ≤ ⌊r⌋ := Int.floor_nonneg.2 (by linarith)
  have hI : ∀ a : ℤ, ((Finset.Icc (a - ⌊r⌋) (a + ⌊r⌋)).card : ℝ) ≤ 3 * r := by
    intro a
    have e : ((Finset.Icc (a - ⌊r⌋) (a + ⌊r⌋)).card : ℤ) = 2 * ⌊r⌋ + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]; ring
    have e' : ((Finset.Icc (a - ⌊r⌋) (a + ⌊r⌋)).card : ℝ) = 2 * (⌊r⌋ : ℝ) + 1 := by
      exact_mod_cast e
    rw [e']
    linarith [Int.floor_le r]
  rw [Finset.card_product] at hc
  have hc' : (F.card : ℝ) ≤ ((Finset.Icc (x0.1 - ⌊r⌋) (x0.1 + ⌊r⌋)).card : ℝ) *
      ((Finset.Icc (x0.2 - ⌊r⌋) (x0.2 + ⌊r⌋)).card : ℝ) := by exact_mod_cast hc
  refine hc'.trans ((mul_le_mul (hI _) (hI _) (Nat.cast_nonneg _) (by linarith)).trans ?_)
  exact le_of_eq (by ring)

private theorem kerb_ite1 (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 / (t + 1) ≤ ∑ i ∈ Finset.range n,
      2 / 2 ^ i * (if t ≤ 2 ^ i then (1 : ℝ) else 0) + 2 / 2 ^ n := by
  have hs : ∀ n : ℕ, 0 ≤ ∑ i ∈ Finset.range n, 2 / 2 ^ i * (if t ≤ 2 ^ i then (1 : ℝ) else 0) :=
    fun n => Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  induction n with
  | zero =>
    have : 1 / (t + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
    linarith
  | succ n ih =>
    by_cases h : t ≤ 2 ^ n
    · rw [Finset.sum_range_succ, ite_eq_left h, mul_one]
      exact ih.trans (le_add_of_nonneg_right (by positivity))
    · push Not at h
      refine le_trans ?_ (le_add_of_nonneg_left (hs _))
      have e : (2 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n := by rw [pow_succ]; field_simp
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem kerb_geom2 (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- number of grid points in a ball and `∑ 1/(1+|x-y|)` over a ball -/
private theorem grid_sum : ∃ C > 0, ∀ (F : Finset P) (x x0 : P) (r : ℝ), 1 ≤ r → (∀ y ∈ F, dst x0 y
    ≤ r) →
    (F.card : ℝ) ≤ C * r ^ 2 ∧ ∑ y ∈ F, 1 / (dst x y + 1) ≤ C * r := by
  refine ⟨54, by norm_num, fun F x x0 r hr h => ?_⟩
  have hc := kerb_card F x0 r hr h
  refine ⟨hc.trans (by nlinarith), ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hr (one_lt_two (α := ℝ))
  refine (Finset.sum_le_sum fun y _ => kerb_ite1 n (dst_nonneg x y)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∀ i ∈ Finset.range n, ∑ y ∈ F, 2 / 2 ^ i * (if dst x y ≤ 2 ^ i then (1 : ℝ) else 0) ≤
      18 * 2 ^ i := by
    intro i _
    rw [← Finset.mul_sum, Finset.sum_boole]
    have h3 := kerb_card (F.filter fun y => dst x y ≤ 2 ^ i) x (2 ^ i)
      (one_le_pow₀ (by norm_num)) (fun y hy => (Finset.mem_filter.1 hy).2)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h4 : ∑ i ∈ Finset.range n, ∑ y ∈ F, 2 / 2 ^ i * (if dst x y ≤ 2 ^ i then (1 : ℝ) else 0) ≤
      18 * r := by
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    linarith [kerb_geom2 n]
  have h5 : (F.card : ℝ) * (2 / 2 ^ n) ≤ 36 * r := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    rw [mul_div_assoc', div_le_iff₀ hp]
    rw [pow_succ] at hn2
    have : r * r ≤ r * (2 ^ n * 2) := mul_le_mul_of_nonneg_left hn2.le (by linarith)
    linarith
  linarith

private theorem kerb_sq {t t' r : ℝ} {C : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hr : 0 < r) (hC : 0 ≤ C)
    (h : t' ≤ t + r) : C * r / (t + r) ^ 2 ≤ 4 * C * r / (t' + r) ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (t' + r) ^ 2 ≤ (2 * (t + r)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hr.le)
  linarith

private theorem kerb_diff {C2 C3 : ℝ} (hC2 : 0 < C2) (hC3 : 0 < C3)
    (h2 : ∀ Θ Θ' : P → ℝ, Lip Θ → Lip Θ' → ∀ x y, Θ x = Θ' x →
      ‖K Θ x y - K Θ' x y‖ ≤ C2 * Θ x / (dst x y + Θ x) ^ 2)
    (h3 : ∀ Θ : P → ℝ, Lip Θ → ∀ x y y', 2 * dst y y' ≤ dst x y + Θ x →
      ‖K Θ x y - K Θ x y'‖ ≤ C3 * dst y y' / (dst x y + Θ x) ^ 2)
    {Θ : P → ℝ} (hΘ : Lip Θ) {x x' : P} (hx : dst x x' ≤ Θ x) (y : P) :
    ‖K Θ x y - K (cst (Θ x)) x' y‖ ≤ (4 * C2 + 4 * C3 + 36) * Θ x / (dst x' y + Θ x) ^ 2 := by
  have hr1 := hΘ.1 x
  have hc := lip_cst hr1
  have a1 := h2 Θ (cst (Θ x)) hΘ hc x y rfl
  have hr : 0 < Θ x := by linarith
  have ht := dst_nonneg x y
  have ht' := dst_nonneg x' y
  have htt : dst x' y ≤ dst x y + Θ x := by
    have := dst_tri x' x y
    rw [dst_comm x' x] at this
    linarith
  have b1 := a1.trans (kerb_sq ht ht' hr hC2.le htt)
  have b2 : ‖K (cst (Θ x)) x y - K (cst (Θ x)) x' y‖ ≤
      (4 * C3 + 36) * Θ x / (dst x' y + Θ x) ^ 2 := by
    by_cases hd : 2 * dst x x' ≤ dst y x + Θ x
    · have a2 := h3 (cst (Θ x)) hc y x x' hd
      rw [ker_antisymm _ x y, ker_antisymm _ x' y, neg_sub_neg, norm_sub_rev, dst_comm y x] at a2
      change _ ≤ C3 * dst x x' / (dst x y + Θ x) ^ 2 at a2
      have a3 : C3 * dst x x' / (dst x y + Θ x) ^ 2 ≤ C3 * Θ x / (dst x y + Θ x) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC3.le) (by positivity)
      refine ((a2.trans a3).trans (kerb_sq ht ht' hr hC3.le htt)).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr.le)
        (by positivity)
    · push Not at hd
      rw [dst_comm y x] at hd
      have s1 := ker_size hc x y
      have s2 := ker_size hc x' y
      change _ ≤ 2 / (dst x y + Θ x) at s1
      change _ ≤ 2 / (dst x' y + Θ x) at s2
      have s3 : 2 / (dst x y + Θ x) ≤ 2 / Θ x :=
        div_le_div_of_nonneg_left (by norm_num) hr (by linarith)
      have s4 : 2 / (dst x' y + Θ x) ≤ 2 / Θ x :=
        div_le_div_of_nonneg_left (by norm_num) hr (by linarith)
      have s5 : 2 / Θ x + 2 / Θ x ≤ 36 * Θ x / (dst x' y + Θ x) ^ 2 := by
        rw [← add_div, div_le_div_iff₀ hr (by positivity)]
        have : (dst x' y + Θ x) ^ 2 ≤ (3 * Θ x) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      have s6 : 36 * Θ x / (dst x' y + Θ x) ^ 2 ≤
          (4 * C3 + 36) * Θ x / (dst x' y + Θ x) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr.le)
          (by positivity)
      linarith [norm_sub_le (K (cst (Θ x)) x y) (K (cst (Θ x)) x' y)]
  have e : (4 * C2 + 4 * C3 + 36) * Θ x / (dst x' y + Θ x) ^ 2 =
      4 * C2 * Θ x / (dst x' y + Θ x) ^ 2 + (4 * C3 + 36) * Θ x / (dst x' y + Θ x) ^ 2 := by ring
  rw [e]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b1 b2)

/-- a good point near `x` controls the suppressed transform at `x` -/
private theorem op_supp : ∃ C > 0, ∀ (C1 : ℝ), 1 ≤ C1 → ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ)
    (Θ : P → ℝ) (x x' : P), (∀ x, 0 ≤ m x) → (∀ x, ‖b x‖ ≤ 1) → Lip Θ → dst x x' ≤ Θ x →
    (∀ r, 1 ≤ r → bm F m x' r ≤ C1 * r) →
    (∀ r, 1 ≤ r → ‖op (cst r) F (fun y => b y * m y) x'‖ ≤ C1) →
    ‖op Θ F (fun y => b y * m y) x‖ ≤ C * C1 := by
  obtain ⟨C2, hC2, h2⟩ := ker_cmp
  obtain ⟨C3, hC3, h3⟩ := ker_reg
  refine ⟨16 * (4 * C2 + 4 * C3 + 36) + 1, by positivity, ?_⟩
  intro C1 hC1 F m b Θ x x' hm hb hΘ hx hg ho
  have hr1 := hΘ.1 x
  have hr : 0 < Θ x := by linarith
  have hD : ‖op Θ F (fun y => b y * m y) x - op (cst (Θ x)) F (fun y => b y * m y) x'‖ ≤
      16 * (4 * C2 + 4 * C3 + 36) * C1 := by
    unfold op
    rw [← Finset.sum_sub_distrib]
    have hp := pois_sum hm hr (by linarith : (0 : ℝ) ≤ C1) (x := x') (F := F)
      (fun s hs => hg s (hr1.trans hs))
    have hs : ∀ y ∈ F, ‖K Θ x y * (b y * m y) - K (cst (Θ x)) x' y * (b y * m y)‖ ≤
        (4 * C2 + 4 * C3 + 36) * Θ x * (m y / (dst x' y + Θ x) ^ 2) := by
      intro y _
      rw [← sub_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm y)]
      have k1 := kerb_diff hC2 hC3 h2 h3 hΘ hx y
      have k2 : ‖b y‖ * m y ≤ m y := mul_le_of_le_one_left (hm y) (hb y)
      refine (mul_le_mul k1 k2 (mul_nonneg (norm_nonneg _) (hm y))
        ((norm_nonneg _).trans k1)).trans (le_of_eq (by ring))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hs).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h1 := ho (Θ x) hr1
  have h4 := norm_le_norm_add_norm_sub' (op Θ F (fun y => b y * m y) x)
    (op (cst (Θ x)) F (fun y => b y * m y) x')
  linarith

end

/-! ### Maximal functions and covering -/

section

private theorem dst_self (x : P) : dst x x = 0 := by simp [dst]
private theorem max_cs (F : Finset P) (m u v : P → ℝ) (hm : ∀ x, 0 ≤ m x) :
    (∑ x ∈ F, u x * v x * m x) ^ 2 ≤ (∑ x ∈ F, u x ^ 2 * m x) * ∑ x ∈ F, v x ^ 2 * m x := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun i _ => ?_) (fun i _ => ?_) fun i _ => ?_
  · exact mul_nonneg (sq_nonneg _) (hm i)
  · exact mul_nonneg (sq_nonneg _) (hm i)
  · exact le_of_eq (by ring)
open scoped Classical in
/-- averaging kernel -/
private def max_A (ρ : P → ℝ) (x y : P) : ℝ := if dst x y ≤ ρ x then 1 / ρ x else 0
/-- averaging operator -/
private def max_T (F : Finset P) (m : P → ℝ) (ρ : P → ℝ) (u : P → ℝ) (x : P) : ℝ :=
  ∑ y ∈ F, max_A ρ x y * u y * m y
private def max_Q (F : Finset P) (m : P → ℝ) (Θ : P → ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ ρ u : P → ℝ, (∀ x, Θ x ≤ ρ x) → (∀ x, 0 ≤ u x) →
    ∑ x ∈ F, max_T F m ρ u x ^ 2 * m x ≤ b * ∑ x ∈ F, u x ^ 2 * m x
private theorem max_A_nonneg {ρ : P → ℝ} (h : ∀ x, 1 ≤ ρ x) (x y : P) : 0 ≤ max_A ρ x y := by
  unfold max_A
  split_ifs
  · exact div_nonneg zero_le_one (zero_le_one.trans (h x))
  · exact le_rfl
private theorem max_A_le {ρ : P → ℝ} (h : ∀ x, 1 ≤ ρ x) (x y : P) : max_A ρ x y ≤ 1 := by
  unfold max_A
  split_ifs
  · exact (div_le_one (zero_lt_one.trans_le (h x))).2 (h x)
  · exact zero_le_one
private theorem max_T_nonneg {F : Finset P} {m ρ u : P → ℝ} (hm : ∀ x, 0 ≤ m x)
    (h : ∀ x, 1 ≤ ρ x) (hu : ∀ x, 0 ≤ u x) (x : P) : 0 ≤ max_T F m ρ u x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (max_A_nonneg h x y) (hu y)) (hm y)
private theorem max_Q_init {F : Finset P} {m Θ : P → ℝ} (hm : ∀ x, 0 ≤ m x)
    (hΘ : ∀ x, 1 ≤ Θ x) : max_Q F m Θ ((∑ x ∈ F, m x) ^ 2) := by
  refine ⟨sq_nonneg _, fun ρ u hρ hu => ?_⟩
  have h1 : ∀ x, 1 ≤ ρ x := fun x => (hΘ x).trans (hρ x)
  have h2 : ∀ x ∈ F, max_T F m ρ u x ^ 2 * m x ≤
      ((∑ x ∈ F, u x ^ 2 * m x) * ∑ x ∈ F, m x) * m x := by
    intro x _
    refine mul_le_mul_of_nonneg_right ?_ (hm x)
    have h3 := max_cs F m u (fun _ => 1) hm
    simp only [mul_one, one_pow, one_mul] at h3
    refine le_trans (pow_le_pow_left₀ (max_T_nonneg hm h1 hu x) ?_ 2) h3
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hm y)
    exact mul_le_of_le_one_left (hu y) (max_A_le h1 x y)
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  ring
/-- composition kernel bound -/
private theorem max_comp {F : Finset P} {m Θ ρ : P → ℝ} {C1 : ℝ} (hm : ∀ x, 0 ≤ m x)
    (hΘ : ∀ x, 1 ≤ Θ x)
    (hg : ∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C1 * r) (hρ : ∀ x, Θ x ≤ ρ x) {x x' : P}
    (hx' : x' ∈ F) (hle : ρ x' ≤ ρ x) :
    ∑ y ∈ F, max_A ρ x y * max_A ρ x' y * m y ≤ 2 * C1 * max_A (fun z => 2 * ρ z) x x' := by
  have hx0 : 0 < ρ x := by linarith [hΘ x, hρ x]
  have hx0' : 0 < ρ x' := by linarith [hΘ x', hρ x']
  by_cases hd : dst x x' ≤ 2 * ρ x
  · have h1 : ∑ y ∈ F, max_A ρ x y * max_A ρ x' y * m y ≤
        1 / ρ x * (1 / ρ x' * bm F m x' (ρ x')) := by
      unfold bm ms
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have h0 := hm y
      have h2 : (0 : ℝ) ≤ 1 / ρ x := by positivity
      have h2' : (0 : ℝ) ≤ 1 / ρ x' := by positivity
      unfold max_A
      split_ifs
      · exact (mul_assoc _ _ _).le
      · simp
      · simp only [zero_mul]
        exact mul_nonneg h2 (mul_nonneg h2' h0)
      · simp
    refine h1.trans ?_
    have h3 := hg x' hx' _ (hρ x')
    have h4 : 1 / ρ x' * bm F m x' (ρ x') ≤ C1 := by
      rw [one_div, inv_mul_le_iff₀ hx0', mul_comm]
      exact h3
    have h5 : max_A (fun z => 2 * ρ z) x x' = 1 / (2 * ρ x) := ite_eq_left hd
    rw [h5]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    field_simp
  · have h5 : max_A (fun z => 2 * ρ z) x x' = 0 := ite_eq_right hd
    rw [h5, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
    unfold max_A
    split_ifs with h6 h7
    · exfalso
      have h8 := dst_tri x y x'
      rw [dst_comm y x'] at h8
      linarith
    · simp
    · simp
    · simp
private theorem max_comp' {F : Finset P} {m Θ ρ : P → ℝ} {C1 : ℝ} (hm : ∀ x, 0 ≤ m x)
    (hΘ : ∀ x, 1 ≤ Θ x) (hC : 0 ≤ C1)
    (hg : ∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C1 * r) (hρ : ∀ x, Θ x ≤ ρ x) {x x' : P}
    (hx : x ∈ F) (hx' : x' ∈ F) :
    ∑ y ∈ F, max_A ρ x y * max_A ρ x' y * m y ≤
      2 * C1 * (max_A (fun z => 2 * ρ z) x x' + max_A (fun z => 2 * ρ z) x' x) := by
  have h1 : ∀ x, 1 ≤ 2 * ρ x := fun x => by linarith [hΘ x, hρ x]
  have h2 := max_A_nonneg h1 x x'
  have h3 := max_A_nonneg h1 x' x
  have h4 := mul_nonneg hC h2
  have h5 := mul_nonneg hC h3
  rcases le_total (ρ x') (ρ x) with h | h
  · refine (max_comp hm hΘ hg hρ hx' h).trans ?_
    linarith
  · have h6 := max_comp hm hΘ hg hρ hx h
    have h7 : ∑ y ∈ F, max_A ρ x y * max_A ρ x' y * m y =
        ∑ y ∈ F, max_A ρ x' y * max_A ρ x y * m y :=
      Finset.sum_congr rfl fun y _ => by ring
    rw [h7]
    refine h6.trans ?_
    linarith
/-- the adjoint -/
private def max_S (F : Finset P) (m : P → ℝ) (ρ : P → ℝ) (v : P → ℝ) (y : P) : ℝ :=
  ∑ x ∈ F, max_A ρ x y * v x * m x
private theorem max_S_sq (F : Finset P) (m ρ v : P → ℝ) :
    ∑ y ∈ F, max_S F m ρ v y ^ 2 * m y =
      ∑ x ∈ F, ∑ x' ∈ F, v x * v x' * m x * m x' *
        ∑ y ∈ F, max_A ρ x y * max_A ρ x' y * m y := by
  have h1 : ∀ y, max_S F m ρ v y ^ 2 * m y = ∑ x ∈ F, ∑ x' ∈ F,
      v x * v x' * m x * m x' * (max_A ρ x y * max_A ρ x' y * m y) := by
    intro y
    unfold max_S
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x' _ => by ring
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
private theorem max_S_le {F : Finset P} {m Θ ρ v : P → ℝ} {C1 b : ℝ} (hm : ∀ x, 0 ≤ m x)
    (hΘ : ∀ x, 1 ≤ Θ x) (hC : 0 ≤ C1)
    (hg : ∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C1 * r) (hρ : ∀ x, Θ x ≤ ρ x)
    (hv : ∀ x, 0 ≤ v x) (hb : max_Q F m Θ b) :
    ∑ y ∈ F, max_S F m ρ v y ^ 2 * m y ≤ 4 * C1 * √b * ∑ x ∈ F, v x ^ 2 * m x := by
  set A' := max_A (fun z => 2 * ρ z) with hA'
  set X := ∑ x ∈ F, v x * max_T F m (fun z => 2 * ρ z) v x * m x with hX
  have e1 : ∑ x ∈ F, ∑ x' ∈ F, v x * v x' * m x * m x' * A' x x' = X := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold max_T
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x' _ => by ring
  have e2 : ∑ x ∈ F, ∑ x' ∈ F, v x * v x' * m x * m x' * A' x' x = X := by
    rw [Finset.sum_comm, ← e1]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
  have h1 : ∑ y ∈ F, max_S F m ρ v y ^ 2 * m y ≤ 2 * C1 * (X + X) := by
    rw [max_S_sq]
    nth_rewrite 1 [← e1]
    rw [← e2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x' hx' => ?_
    have h2 := max_comp' hm hΘ hC hg hρ hx hx'
    have h3 : 0 ≤ v x * v x' * m x * m x' :=
      mul_nonneg (mul_nonneg (mul_nonneg (hv x) (hv x')) (hm x)) (hm x')
    refine (mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq ?_)
    ring
  set V := ∑ x ∈ F, v x ^ 2 * m x with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hm x)
  have h4 : X ^ 2 ≤ V * (b * V) := by
    refine (max_cs F m v _ hm).trans (mul_le_mul_of_nonneg_left ?_ hV0)
    exact hb.2 _ v (fun x => by linarith [hΘ x, hρ x]) hv
  have h5 : X ≤ √b * V := by
    refine le_trans (le_abs_self X) (abs_le_of_sq_le_sq ?_ (by positivity)) |>.trans le_rfl
    rw [mul_pow, Real.sq_sqrt hb.1]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hC
  linarith
private theorem max_Q_step {F : Finset P} {m Θ : P → ℝ} {C1 b : ℝ} (hm : ∀ x, 0 ≤ m x)
    (hΘ : ∀ x, 1 ≤ Θ x) (hC : 0 ≤ C1)
    (hg : ∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C1 * r) (hb : max_Q F m Θ b) :
    max_Q F m Θ (4 * C1 * √b) := by
  refine ⟨by positivity, fun ρ u hρ hu => ?_⟩
  have h1 : ∀ x, 1 ≤ ρ x := fun x => (hΘ x).trans (hρ x)
  set v := max_T F m ρ u with hv
  have hv0 : ∀ x, 0 ≤ v x := max_T_nonneg hm h1 hu
  set V := ∑ x ∈ F, v x ^ 2 * m x with hV
  set U := ∑ x ∈ F, u x ^ 2 * m x with hU
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hm x)
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hm x)
  have e1 : V = ∑ y ∈ F, u y * max_S F m ρ v y * m y := by
    have h2 : ∀ x ∈ F, v x ^ 2 * m x = ∑ y ∈ F, u y * (max_A ρ x y * v x * m x) * m y := by
      intro x _
      have h3 : v x ^ 2 * m x = (∑ y ∈ F, max_A ρ x y * u y * m y) * (v x * m x) := by
        change _ = v x * _
        ring
      rw [h3, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hV, Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold max_S
    rw [Finset.mul_sum, Finset.sum_mul]
  have h4 : V ^ 2 ≤ U * (4 * C1 * √b * V) := by
    nth_rewrite 1 [e1]
    refine (max_cs F m u _ hm).trans (mul_le_mul_of_nonneg_left ?_ hU0)
    exact max_S_le hm hΘ hC hg hρ hv0 hb
  rcases hV0.eq_or_lt with h5 | h5
  · rw [← h5]
    positivity
  · refine le_of_mul_le_mul_right ?_ h5
    calc V * V = V ^ 2 := by ring
      _ ≤ _ := h4
      _ = _ := by ring
private theorem max_Q_final {F : Finset P} {m Θ : P → ℝ} {C1 : ℝ} (hm : ∀ x, 0 ≤ m x)
    (hΘ : ∀ x, 1 ≤ Θ x) (hC : 0 ≤ C1)
    (hg : ∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C1 * r) :
    max_Q F m Θ ((4 * C1) ^ 2) := by
  set I := {b | max_Q F m Θ b} with hI
  have hne : I.Nonempty := ⟨_, max_Q_init hm hΘ⟩
  have hbd : BddBelow I := ⟨0, fun b hb => hb.1⟩
  have h0 : 0 ≤ sInf I := le_csInf hne fun b hb => hb.1
  have h1 : max_Q F m Θ (sInf I) := by
    refine ⟨h0, fun ρ u hρ hu => ?_⟩
    set U := ∑ x ∈ F, u x ^ 2 * m x with hU
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hm x)
    rcases hU0.eq_or_lt with h5 | h5
    · have h6 := (max_Q_init (F := F) hm hΘ).2 ρ u hρ hu
      rw [← hU, ← h5, mul_zero] at h6
      rw [← h5, mul_zero]
      exact h6
    · rw [← div_le_iff₀ h5]
      exact le_csInf hne fun b hb => (div_le_iff₀ h5).2 (hb.2 ρ u hρ hu)
  have h2 : sInf I ≤ 4 * C1 * √(sInf I) := csInf_le hbd (max_Q_step hm hΘ hC hg h1)
  have h3 : sInf I ≤ (4 * C1) ^ 2 := by
    set s := √(sInf I) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h4 : s ^ 2 = sInf I := Real.sq_sqrt h0
    rw [← h4] at h2 ⊢
    refine pow_le_pow_left₀ hs0 ?_ 2
    rcases hs0.eq_or_lt with h5 | h5
    · rw [← h5]
      positivity
    · refine le_of_mul_le_mul_right ?_ h5
      linarith [sq s]
  refine ⟨sq_nonneg _, fun ρ u hρ hu => (h1.2 ρ u hρ hu).trans ?_⟩
  exact mul_le_mul_of_nonneg_right h3
    (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hm x))
/-- the Poisson kernel is dominated by dyadic averages -/
private theorem max_ker {t θ : ℝ} (ht : 0 ≤ t) (hθ : 1 ≤ θ) {n : ℕ} (hn : t ≤ 2 ^ n) :
    θ / (t + θ) ^ 2 ≤ ∑ i ∈ Finset.range (n + 1),
      4 * (1 / 2) ^ i * (if t ≤ 2 ^ i * θ then 1 / (2 ^ i * θ) else 0) := by
  have hθ0 : 0 < θ := by linarith
  have hex : ∃ i : ℕ, t ≤ 2 ^ i * θ :=
    ⟨n, hn.trans (le_mul_of_one_le_right (by positivity) hθ)⟩
  classical
  set i := Nat.find hex with hi
  have h1 : t ≤ 2 ^ i * θ := Nat.find_spec hex
  have h2 : i ≤ n := Nat.find_le (hn.trans (le_mul_of_one_le_right (by positivity) hθ))
  have h3 : θ / (t + θ) ^ 2 ≤
      4 * (1 / 2) ^ i * (if t ≤ 2 ^ i * θ then 1 / (2 ^ i * θ) else 0) := by
    rw [ite_eq_left h1]
    have h4 : 2 ^ i * θ ≤ 2 * (t + θ) := by
      rcases Nat.eq_zero_or_pos i with h5 | h5
      · rw [h5]
        linarith
      · have h6 : ¬ t ≤ 2 ^ (i - 1) * θ := Nat.find_min hex (by omega)
        have h7 : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [h7]
        linarith
    have h8 : (0 : ℝ) < 2 ^ i := by positivity
    have h9 : 4 * (1 / 2) ^ i * (1 / (2 ^ i * θ)) = 4 * θ / (2 ^ i * θ) ^ 2 := by
      rw [one_div_pow]
      field_simp
    rw [h9, div_le_div_iff₀ (by positivity) (by positivity)]
    have h10 := pow_le_pow_left₀ (by positivity) h4 2
    have h11 := mul_le_mul_of_nonneg_left h10 hθ0.le
    linarith [h11]
  refine h3.trans (Finset.single_le_sum (f := fun i : ℕ =>
    4 * (1 / 2) ^ i * (if t ≤ 2 ^ i * θ then 1 / (2 ^ i * θ) else 0)) (fun j _ => ?_)
    (Finset.mem_range.2 (by omega)))
  have h12 : (0 : ℝ) < 2 ^ j * θ := by positivity
  split_ifs <;> positivity
private theorem max_geom (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have h := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) n
  have h1 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  have h2 : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2) ^ n) := by
    ring
  rw [h, h2]
  linarith
/-- Poisson-type maximal bound on `L²(m)` for a measure with growth beyond the scale `Θ` -/
private theorem pois_l2 : ∃ C > 0, ∀ (C1 : ℝ), 1 ≤ C1 → ∀ (F : Finset P) (m : P → ℝ) (Θ : P → ℝ)
    (f : P → ℂ), (∀ x, 0 ≤ m x) → Lip Θ → (∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C1 * r) →
    ∑ x ∈ F, (∑ y ∈ F, Θ x / (dst x y + Θ x) ^ 2 * ‖f y‖ * m y) ^ 2 * m x
      ≤ (C * C1) ^ 2 * nn F m f ^ 2 := by
  refine ⟨32, by norm_num, fun C1 hC1 F m Θ f hm hL hg => ?_⟩
  have hΘ := hL.1
  have hC : 0 ≤ C1 := by linarith
  have hQ := max_Q_final hm hΘ hC hg
  have hU0 : 0 ≤ ∑ x ∈ F, ‖f x‖ ^ 2 * m x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hm x)
  have e0 : nn F m f ^ 2 = ∑ x ∈ F, ‖f x‖ ^ 2 * m x := Real.sq_sqrt hU0
  rw [e0]
  set U := ∑ x ∈ F, ‖f x‖ ^ 2 * m x with hU
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x ∈ F, ∀ y ∈ F, dst x y ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ x ∈ F, ∑ y ∈ F, dst x y) (one_lt_two (α := ℝ))
    refine ⟨n, fun x hx y hy => le_trans ?_ hn.le⟩
    have h0 : ∀ x y, 0 ≤ dst x y := fun x y => norm_nonneg _
    refine (Finset.single_le_sum (f := fun y => dst x y) (fun y _ => h0 x y) hy).trans ?_
    exact Finset.single_le_sum (f := fun x => ∑ y ∈ F, dst x y)
      (fun x _ => Finset.sum_nonneg fun y _ => h0 x y) hx
  set T := fun (i : ℕ) (x : P) => max_T F m (fun z => 2 ^ i * Θ z) (fun y => ‖f y‖) x with hT
  have hρ : ∀ (i : ℕ) x, Θ x ≤ 2 ^ i * Θ x := fun i x =>
    le_mul_of_one_le_left (by linarith [hΘ x]) (one_le_pow₀ one_le_two)
  have h1 : ∀ x ∈ F, ∑ y ∈ F, Θ x / (dst x y + Θ x) ^ 2 * ‖f y‖ * m y ≤
      ∑ i ∈ Finset.range (n + 1), 4 * (1 / 2) ^ i * T i x := by
    intro x hx
    have h2 : ∑ i ∈ Finset.range (n + 1), 4 * (1 / 2) ^ i * T i x = ∑ y ∈ F,
        (∑ i ∈ Finset.range (n + 1), 4 * (1 / 2) ^ i * max_A (fun z => 2 ^ i * Θ z) x y) *
          ‖f y‖ * m y := by
      simp only [hT, max_T, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hm y)
    exact max_ker (norm_nonneg _) (hΘ x) (hn x hx y hy)
  have h3 : ∀ x ∈ F, (∑ y ∈ F, Θ x / (dst x y + Θ x) ^ 2 * ‖f y‖ * m y) ^ 2 ≤
      32 * ∑ i ∈ Finset.range (n + 1), (1 / 2) ^ i * T i x ^ 2 := by
    intro x hx
    have h4 : 0 ≤ ∑ y ∈ F, Θ x / (dst x y + Θ x) ^ 2 * ‖f y‖ * m y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (div_nonneg (by linarith [hΘ x])
        (sq_nonneg _)) (norm_nonneg _)) (hm y)
    refine (pow_le_pow_left₀ h4 (h1 x hx) 2).trans ?_
    have h5 : (∑ i ∈ Finset.range (n + 1), 4 * (1 / 2) ^ i * T i x) ^ 2 ≤
        (∑ i ∈ Finset.range (n + 1), 16 * (1 / 2 : ℝ) ^ i) *
          ∑ i ∈ Finset.range (n + 1), (1 / 2) ^ i * T i x ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ?_) (fun i _ => ?_)
        fun i _ => ?_
      · positivity
      · positivity
      · exact le_of_eq (by ring)
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => by positivity))
    rw [← Finset.mul_sum]
    linarith [max_geom (n + 1)]
  calc _ ≤ ∑ x ∈ F, (32 * ∑ i ∈ Finset.range (n + 1), (1 / 2) ^ i * T i x ^ 2) * m x :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (h3 x hx) (hm x)
    _ = 32 * ∑ i ∈ Finset.range (n + 1), (1 / 2) ^ i * ∑ x ∈ F, T i x ^ 2 * m x := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 32 * ∑ i ∈ Finset.range (n + 1), (1 / 2) ^ i * ((4 * C1) ^ 2 * U) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hQ.2 _ _ (hρ i) fun y => norm_nonneg _
    _ = 32 * ((4 * C1) ^ 2 * U) * ∑ i ∈ Finset.range (n + 1), (1 / 2) ^ i := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ 32 * ((4 * C1) ^ 2 * U) * 2 :=
        mul_le_mul_of_nonneg_left (max_geom _) (by positivity)
    _ = (32 * C1) ^ 2 * U := by ring
/-- finite Vitali covering lemma -/
private theorem vitali (s : Finset P) (r : P → ℝ) (hr : ∀ x ∈ s, 0 < r x) :
    ∃ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, x ≠ y → r x + r y < dst x y) ∧
      ∀ x ∈ s, ∃ y ∈ t, r x ≤ r y ∧ dst x y ≤ r x + r y := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨x0, hx0, hmax⟩ := s.exists_max_image r hne
      have hsub : s.filter (fun y => r x0 + r y < dst x0 y) ⊂ s := by
        refine Finset.filter_ssubset.2 ⟨x0, hx0, ?_⟩
        rw [dst_self, not_lt]
        linarith [hr x0 hx0]
      obtain ⟨t, hts, hd, hcov⟩ := ih _ hsub fun x hx => hr x (Finset.mem_filter.1 hx).1
      have hts' : ∀ y ∈ t, r x0 + r y < dst x0 y := fun y hy =>
        (Finset.mem_filter.1 (hts hy)).2
      refine ⟨insert x0 t, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hx0 (hts.trans (Finset.filter_subset _ _))
      · intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hxt
        · rcases Finset.mem_insert.1 hy with rfl | hyt
          · exact absurd rfl hxy
          · exact hts' y hyt
        · rcases Finset.mem_insert.1 hy with rfl | hyt
          · rw [dst_comm, add_comm]
            exact hts' x hxt
          · exact hd x hxt y hyt hxy
      · intro x hx
        by_cases h : r x0 + r x < dst x0 x
        · obtain ⟨y, hy, h1⟩ := hcov x (Finset.mem_filter.2 ⟨hx, h⟩)
          exact ⟨y, Finset.mem_insert_of_mem hy, h1⟩
        · refine ⟨x0, Finset.mem_insert_self _ _, hmax x hx, ?_⟩
          rw [dst_comm, add_comm]
          exact not_lt.1 h
/-- weak (1,1) for the centred maximal function with radii `≥ 1`, tested against `σ` -/
private theorem weak_max (F G : Finset P) (σ g : P → ℝ) (hσ : ∀ x, 0 ≤ σ x) (hg : ∀ x, 0 ≤ g x) (t
    : ℝ)
    (ht : 0 < t) : t * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t * bm F σ x (3 * r) < bm G g x r)
      ≤ ∑ y ∈ G, g y := by
  classical
  set E := fun x => ∃ r, 1 ≤ r ∧ t * bm F σ x (3 * r) < bm G g x r with hE
  have hch : ∀ x, ∃ r : ℝ, 1 ≤ r ∧ (E x → t * bm F σ x (3 * r) < bm G g x r) := by
    intro x
    by_cases h : E x
    · obtain ⟨r, h1, h2⟩ := h
      exact ⟨r, h1, fun _ => h2⟩
    · exact ⟨1, le_rfl, fun h' => absurd h' h⟩
  choose r hr1 hr2 using hch
  obtain ⟨s, hs, hd, hcov⟩ := vitali (F.filter E) r fun x _ => by linarith [hr1 x]
  have h1 : ms F σ E ≤ ∑ y ∈ s, bm F σ y (3 * r y) := by
    have h2 : ms F σ E ≤ ∑ x ∈ F.filter E, ∑ y ∈ s, if dst y x ≤ 3 * r y then σ x else 0 := by
      have h3 : ms F σ E = ∑ x ∈ F.filter E, σ x := by
        unfold ms
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
      rw [h3]
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨y, hy, h4, h5⟩ := hcov x hx
      have h6 : dst y x ≤ 3 * r y := by
        rw [dst_comm]
        linarith [hr1 y]
      refine le_trans (le_of_eq (ite_eq_left h6).symm) (Finset.single_le_sum
        (f := fun y => if dst y x ≤ 3 * r y then σ x else 0) (fun z _ => ?_) hy)
      split_ifs
      · exact hσ x
      · exact le_rfl
    refine h2.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold bm ms
    rw [Finset.sum_filter (fun x => dst y x ≤ 3 * r y)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => ?_) (le_of_eq (Finset.sum_congr rfl fun x _ => by congr))
    split_ifs
    · exact hσ x
    · exact le_rfl
  have h7 : ∑ y ∈ s, bm G g y (r y) ≤ ∑ y ∈ G, g y := by
    have h8 : ∀ y, bm G g y (r y) = ∑ z ∈ G.filter (fun z => dst y z ≤ r y), g z := by
      intro y
      unfold bm ms
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    simp only [h8]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hg x
      exact Finset.biUnion_subset.2 fun y _ => Finset.filter_subset _ _
    · intro y hy y' hy' hne
      refine Finset.disjoint_left.2 fun z hz hz' => ?_
      have h9 := (Finset.mem_filter.1 hz).2
      have h10 := (Finset.mem_filter.1 hz').2
      have h11 := hd y hy y' hy' hne
      have h12 := dst_tri y z y'
      rw [dst_comm z y'] at h12
      linarith
  calc t * ms F σ E ≤ t * ∑ y ∈ s, bm F σ y (3 * r y) := mul_le_mul_of_nonneg_left h1 ht.le
    _ = ∑ y ∈ s, t * bm F σ y (3 * r y) := Finset.mul_sum _ _ _
    _ ≤ ∑ y ∈ s, bm G g y (r y) :=
        Finset.sum_le_sum fun y hy => (hr2 y (Finset.mem_filter.1 (hs hy)).2).le
    _ ≤ _ := h7

end

/-! ### A Cotlar inequality -/

section

private theorem cotlar_real {t r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) (h : R ≤ t) :
    t * |1 / (t ^ 2 + r * r) - 1 / (t ^ 2 + R * R)| ≤ 2 * R / (t + R) ^ 2 := by
  have h1 : 0 < t := by linarith
  have h2 : 0 < R := by linarith
  have h3 : 0 < r := by linarith
  have h4 : r * r ≤ R * R := by nlinarith
  have h5 : 1 / (t ^ 2 + R * R) ≤ 1 / (t ^ 2 + r * r) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [abs_of_nonneg (by linarith)]
  have h6 : 1 / (t ^ 2 + r * r) ≤ 1 / t ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h7 : t * (1 / t ^ 2 - 1 / (t ^ 2 + R * R)) = R * R / (t * (t ^ 2 + R * R)) := by
    field_simp
    ring
  calc t * (1 / (t ^ 2 + r * r) - 1 / (t ^ 2 + R * R))
      ≤ t * (1 / t ^ 2 - 1 / (t ^ 2 + R * R)) := by gcongr
    _ = R * R / (t * (t ^ 2 + R * R)) := h7
    _ ≤ 2 * R / (t + R) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : (t + R) ^ 2 ≤ 2 * (t ^ 2 + R * R) := by nlinarith [sq_nonneg (t - R)]
      have h9 : R * (t + R) ^ 2 ≤ t * (2 * (t ^ 2 + R * R)) :=
        mul_le_mul h h8 (by positivity) h1.le
      nlinarith [mul_le_mul_of_nonneg_left h9 h2.le]

private theorem cotlar_ker_far {r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) (x y : P) (h : R ≤ dst x y) :
    ‖K (cst r) x y - K (cst R) x y‖ ≤ 2 * R / (dst x y + R) ^ 2 := by
  have h1 : K (cst r) x y - K (cst R) x y = conj (c x - c y) *
      ((1 / (dst x y ^ 2 + r * r) - 1 / (dst x y ^ 2 + R * R) : ℝ) : ℂ) := by
    simp only [K, cst]
    push_cast
    ring
  rw [h1, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  exact cotlar_real hr hR h

private theorem cotlar_ker_near {r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) (x y : P) :
    ‖K (cst r) x y - K (cst R) x y‖ ≤ 4 * (1 / (dst x y + r)) := by
  have h0 := dst_nonneg x y
  have h1 := ker_size (lip_cst hr) x y
  have h2 := ker_size (lip_cst (hr.trans hR)) x y
  have h3 : 2 / (dst x y + R) ≤ 2 / (dst x y + r) := by
    apply div_le_div_of_nonneg_left <;> linarith
  simp only [cst] at h1 h2
  have h4 : 4 * (1 / (dst x y + r)) = 2 / (dst x y + r) + 2 / (dst x y + r) := by ring
  rw [h4]
  exact (norm_sub_le _ _).trans (add_le_add h1 (h2.trans h3))

private theorem cotlar_dyad {t r : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r) (j : ℕ) (h : t ≤ 9 ^ j * r) :
    1 / (t + r) ≤ ∑ i ∈ Finset.range (j + 1),
      9 / (9 ^ i * r) * (if t ≤ 9 ^ i * r then 1 else 0) := by
  have h0 : 0 < r := by linarith
  induction j with
  | zero =>
    simp only [pow_zero, one_mul] at h
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, h, ite_true,
      mul_one]
    rw [div_le_div_iff₀ (by linarith) h0]
    linarith
  | succ j ih =>
    rw [Finset.sum_range_succ]
    by_cases h1 : t ≤ 9 ^ j * r
    · have h2 := ih h1
      have h3 : 0 ≤ 9 / (9 ^ (j + 1) * r) * (if t ≤ 9 ^ (j + 1) * r then (1 : ℝ) else 0) := by
        split_ifs
        positivity
      linarith
    · have h2 : 0 ≤ ∑ i ∈ Finset.range (j + 1),
          9 / (9 ^ i * r) * (if t ≤ 9 ^ i * r then (1 : ℝ) else 0) := by
        apply Finset.sum_nonneg
        intro i _
        split_ifs <;> positivity
      have h3 : 1 / (t + r) ≤ 9 / (9 ^ (j + 1) * r) * 1 := by
        have h4 : (9 : ℝ) / (9 ^ (j + 1) * r) * 1 = 1 / (9 ^ j * r) := by
          field_simp
          ring
        rw [h4]
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      rw [ite_eq_left h]
      linarith

open scoped Classical in
private theorem cotlar_bm (F : Finset P) (m : P → ℝ) (x : P) (r : ℝ) :
    bm F m x r = ∑ y ∈ F, (if dst x y ≤ r then 1 else 0) * m y := by
  simp only [bm, ms, Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

private theorem cotlar_bm_mono {F : Finset P} {m : P → ℝ} (hm : ∀ x, 0 ≤ m x) (x : P) {r r' : ℝ}
    (h : r ≤ r') : bm F m x r ≤ bm F m x r' := by
  rw [cotlar_bm, cotlar_bm]
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_right _ (hm y)
  by_cases h1 : dst x y ≤ r
  · rw [ite_eq_left h1, ite_eq_left (h1.trans h)]
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

private theorem cotlar_near_sum {F : Finset P} {g : P → ℝ} (hg : ∀ x, 0 ≤ g x) (x : P) {r : ℝ}
    (hr : 1 ≤ r) (j : ℕ) :
    ∑ y ∈ F, (if dst x y ≤ 9 ^ j * r then 1 else 0) * (1 / (dst x y + r)) * g y ≤
      ∑ i ∈ Finset.range (j + 1), 9 / (9 ^ i * r) * bm F g x (9 ^ i * r) := by
  have h0 : 0 < r := by linarith
  simp only [cotlar_bm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  have h1 : ∑ i ∈ Finset.range (j + 1),
      9 / (9 ^ i * r) * ((if dst x y ≤ 9 ^ i * r then 1 else 0) * g y) =
      (∑ i ∈ Finset.range (j + 1),
        9 / (9 ^ i * r) * (if dst x y ≤ 9 ^ i * r then 1 else 0)) * g y := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  apply mul_le_mul_of_nonneg_right _ (hg y)
  by_cases h2 : dst x y ≤ 9 ^ j * r
  · rw [ite_eq_left h2, one_mul]
    exact cotlar_dyad (dst_nonneg x y) hr j h2
  · rw [ite_eq_right h2, zero_mul]
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> positivity

/-- geometric sum below the first doubling radius -/
private theorem cotlar_geom (M : ℕ → ℝ) (r : ℝ) (hr : 1 ≤ r) (j : ℕ) (hM : ∀ i, 0 ≤ M i)
    (h : ∀ i < j, 81 * M i ≤ M (i + 1)) :
    ∑ i ∈ Finset.range j, M (i + 1) / (9 ^ i * r) ≤ 11 * (M j / (9 ^ j * r)) := by
  have h0 : 0 < r := by linarith
  induction j with
  | zero => simpa using div_nonneg (hM 0) h0.le
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 : M j / (9 ^ j * r) ≤ 1 / 9 * (M (j + 1) / (9 ^ (j + 1) * r)) := by
      have h3 := h j (by omega)
      have h4 : 1 / 9 * (M (j + 1) / (9 ^ (j + 1) * r)) = (M (j + 1) / 81) / (9 ^ j * r) := by
        field_simp
        ring
      rw [h4]
      gcongr
      linarith
    have h5 : M (j + 1) / (9 ^ j * r) = 9 * (M (j + 1) / (9 ^ (j + 1) * r)) := by
      field_simp
      ring
    have h6 : 0 ≤ M (j + 1) / (9 ^ (j + 1) * r) := div_nonneg (hM _) (by positivity)
    rw [h5]
    linarith

private theorem cotlar_exists_doubling {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) {x : P}
    (hx : x ∈ F) (hx0 : 0 < σ x) {r : ℝ} (hr : 1 ≤ r) :
    ∃ j : ℕ, bm F σ x (9 ^ (j + 1) * r) ≤ 81 * bm F σ x (9 ^ j * r) := by
  by_contra h
  push Not at h
  have h1 : ∀ j : ℕ, 81 ^ j * σ x ≤ bm F σ x (9 ^ j * r) := by
    intro j
    induction j with
    | zero =>
      rw [cotlar_bm, pow_zero, one_mul]
      have h2 := Finset.single_le_sum (f := fun y =>
        (if dst x y ≤ 9 ^ 0 * r then (1 : ℝ) else 0) * σ y)
        (fun y _ => mul_nonneg (by split_ifs <;> norm_num) (hσ y)) hx
      have h3 : dst x x ≤ 9 ^ 0 * r := by
        simp only [dst, sub_self, norm_zero, pow_zero, one_mul]
        linarith
      simp only [ite_eq_left h3, one_mul] at h2
      exact h2
    | succ j ih =>
      have h2 := h j
      rw [pow_succ]
      nlinarith
  have h2 : ∀ j : ℕ, 81 ^ j * σ x ≤ ∑ y ∈ F, σ y := by
    intro j
    refine (h1 j).trans ?_
    rw [cotlar_bm]
    apply Finset.sum_le_sum
    intro y _
    split_ifs
    · simp
    · simpa using hσ y
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∑ y ∈ F, σ y) / σ x) (by norm_num : (1 : ℝ) < 81)
  rw [div_lt_iff₀ hx0] at hn
  exact absurd (h2 n) (not_le.mpr hn)

/-- Cauchy--Schwarz in the form used here -/
private theorem cotlar_cs {F : Finset P} {σ u e : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (he : ∀ x, 0 ≤ e x)
    {s N : ℝ} (hs : 0 < s) (h1 : ∑ y ∈ F, e y * (u y ^ 2 * σ y) ≤ s ^ 2 * N)
    (h2 : ∑ y ∈ F, e y * σ y ≤ N) : ∑ y ∈ F, e y * (u y * σ y) ≤ s * N := by
  have h3 : ∀ y ∈ F, e y * (u y * σ y) ≤
      1 / (2 * s) * (e y * (u y ^ 2 * σ y)) + s / 2 * (e y * σ y) := by
    intro y _
    have h4 : u y ≤ 1 / (2 * s) * u y ^ 2 + s / 2 := by
      have h5 : 1 / (2 * s) * u y ^ 2 + s / 2 - u y = 1 / (2 * s) * (u y - s) ^ 2 := by
        field_simp
        ring
      have h6 : 0 ≤ 1 / (2 * s) * (u y - s) ^ 2 := by positivity
      linarith
    have h7 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (he y) (hσ y))
    linarith
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h8 : 1 / (2 * s) * ∑ y ∈ F, e y * (u y ^ 2 * σ y) ≤ 1 / (2 * s) * (s ^ 2 * N) := by gcongr
  have h9 : s / 2 * ∑ y ∈ F, e y * σ y ≤ s / 2 * N := by gcongr
  have h10 : 1 / (2 * s) * (s ^ 2 * N) = s / 2 * N := by
    field_simp
  linarith

private theorem cotlar_nn_sq {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (f : P → ℂ) :
    nn F σ f ^ 2 = ∑ x ∈ F, ‖f x‖ ^ 2 * σ x :=
  Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (hσ x))

/-- strong `L²` bound -/
private theorem cotlar_l2 {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) {A : ℝ} (hA : 1 ≤ A)
    (hB : ∀ f g : P → ℂ, ‖B (cst 1) F σ f g‖ ≤ A * nn F σ f * nn F σ g) (f : P → ℂ) :
    ∑ x ∈ F, ‖op (cst 1) F (fun y => f y * σ y) x‖ ^ 2 * σ x ≤
      A ^ 2 * ∑ x ∈ F, ‖f x‖ ^ 2 * σ x := by
  set T1 : P → ℂ := op (cst 1) F (fun y => f y * σ y) with hT
  have h1 := hB f (fun x => conj (T1 x))
  have h2 : B (cst 1) F σ f (fun x => conj (T1 x)) = ((nn F σ T1 ^ 2 : ℝ) : ℂ) := by
    rw [cotlar_nn_sq hσ]
    push_cast
    unfold B
    apply Finset.sum_congr rfl
    intro x _
    have h3 : (‖T1 x‖ : ℂ) ^ 2 = T1 x * conj (T1 x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [h3]
    conv_rhs => rw [hT]
    simp only [op]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    simp only [hT, op]
    ring
  have h3 : nn F σ (fun x => conj (T1 x)) = nn F σ T1 := by
    simp only [nn, RCLike.norm_conj]
  have h4 : 0 ≤ nn F σ T1 := Real.sqrt_nonneg _
  have h5 : 0 ≤ nn F σ f := Real.sqrt_nonneg _
  rw [h2, h3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  have h6 : nn F σ T1 ≤ A * nn F σ f := by
    rcases h4.eq_or_lt with h7 | h7
    · rw [← h7]
      positivity
    · nlinarith
  rw [← cotlar_nn_sq hσ, ← cotlar_nn_sq hσ, ← mul_pow]
  exact pow_le_pow_left₀ h4 h6 2

private theorem cotlar_ker_far2 : ∃ C ≥ 1, ∀ (R : ℝ), 1 ≤ R → ∀ x x' y : P, dst x x' ≤ R →
    ‖K (cst R) x y - (if dst x y ≤ 3 * R then 0 else K (cst 1) x' y)‖ ≤
      C * (R * (1 / (dst x y + R) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := ker_reg
  refine ⟨C + 8, by linarith, ?_⟩
  intro R hR x x' y hx
  have h0 := dst_nonneg x y
  have h0' := dst_nonneg x x'
  have hR0 : 0 < R := by linarith
  have hQ : 0 ≤ R * (1 / (dst x y + R) ^ 2) := by positivity
  split_ifs with h1
  · rw [sub_zero]
    have h2 := ker_size (lip_cst hR) x y
    simp only [cst] at h2
    have h3 : 2 / (dst x y + R) ≤ 8 * (R * (1 / (dst x y + R) ^ 2)) := by
      rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith
  · push Not at h1
    have h2 := h (cst R) (lip_cst hR) y x x' (by
      simp only [cst]
      rw [dst_comm y x]
      linarith)
    rw [ker_antisymm (cst R) x y, ker_antisymm (cst R) x' y, dst_comm y x] at h2
    have h3 : ‖K (cst R) x y - K (cst R) x' y‖ ≤ C * (R * (1 / (dst x y + R) ^ 2)) := by
      have h4 : K (cst R) x y - K (cst R) x' y = -(-K (cst R) x y - -K (cst R) x' y) := by ring
      rw [h4, norm_neg]
      refine h2.trans ?_
      simp only [cst]
      rw [mul_div_assoc, div_eq_mul_one_div (dst x x')]
      gcongr
    have h5 : dst x y ≤ R + dst x' y := (dst_tri x x' y).trans (by linarith)
    have h6 := cotlar_ker_far le_rfl hR x' y (by linarith)
    have h7 : 2 * R / (dst x' y + R) ^ 2 ≤ 8 * (R * (1 / (dst x y + R) ^ 2)) := by
      rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      have h8 : dst x y + R ≤ 2 * (dst x' y + R) := by linarith
      have h9 : (dst x y + R) ^ 2 ≤ (2 * (dst x' y + R)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h8 2
      nlinarith
    have h10 : K (cst R) x y - K (cst 1) x' y =
        (K (cst R) x y - K (cst R) x' y) - (K (cst 1) x' y - K (cst R) x' y) := by ring
    rw [h10]
    refine (norm_sub_le _ _).trans ?_
    linarith

private theorem cotlar_gr {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) {u : P → ℝ} {s : ℝ}
    (hs : 0 < s) {x : P}
    (h1 : ∀ r, 1 ≤ r → bm F (fun y => u y ^ 2 * σ y) x r ≤ s ^ 2 * bm F σ x (3 * r)) {r : ℝ}
    (hr : 1 ≤ r) : bm F (fun y => u y * σ y) x r ≤ s * bm F σ x (3 * r) := by
  have h2 := h1 r hr
  have h3 := cotlar_bm_mono (F := F) hσ x (show r ≤ 3 * r by linarith)
  rw [cotlar_bm] at h2 ⊢
  rw [cotlar_bm F σ x r] at h3
  exact cotlar_cs hσ (fun y => by split_ifs <;> norm_num) hs h2 h3

private theorem cotlar_pois {F : Finset P} {g : P → ℝ} (hg : ∀ x, 0 ≤ g x) {x : P} {D R : ℝ}
    (hD : 0 ≤ D) (hR : 1 ≤ R) (h : ∀ r, 1 ≤ r → bm F g x r ≤ D * r) :
    ∑ y ∈ F, R * (1 / (dst x y + R) ^ 2) * g y ≤ 16 * D := by
  have hR0 : 0 < R := by linarith
  have h1 := pois_sum hg hR0 hD fun r hr => h r (hR.trans hr)
  have h2 : ∑ y ∈ F, R * (1 / (dst x y + R) ^ 2) * g y =
      R * ∑ y ∈ F, g y / (dst x y + R) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2]
  calc R * ∑ y ∈ F, g y / (dst x y + R) ^ 2 ≤ R * (16 * D / R) := by gcongr
    _ = 16 * D := by field_simp

/-- the sum over the non-doubling scales -/
private theorem cotlar_scales {F : Finset P} {σ g : P → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    (hg : ∀ x, 0 ≤ g x) {A s : ℝ} (hs : 0 < s) {x : P}
    (hgr : ∀ r, 1 ≤ r → bm F σ x r ≤ A * r)
    (hG : ∀ r, 1 ≤ r → bm F g x r ≤ s * bm F σ x (3 * r)) {r : ℝ} (hr : 1 ≤ r) (j : ℕ)
    (hj : ∀ i < j, 81 * bm F σ x (9 ^ i * r) ≤ bm F σ x (9 ^ (i + 1) * r)) :
    ∑ y ∈ F, (if dst x y ≤ 9 ^ j * r then 1 else 0) * (1 / (dst x y + r)) * g y ≤
      180 * A * s := by
  have h0 : 0 < r := by linarith
  have h9 : ∀ i : ℕ, 1 ≤ 9 ^ i * r := fun i => by
    have := one_le_pow₀ (n := i) (by norm_num : (1 : ℝ) ≤ 9)
    nlinarith
  have hM : ∀ i, 0 ≤ bm F σ x (9 ^ i * r) := fun i => by
    rw [cotlar_bm]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (by split_ifs <;> norm_num) (hσ y)
  refine (cotlar_near_sum hg x hr j).trans ?_
  have h1 : ∀ i ∈ Finset.range (j + 1), 9 / (9 ^ i * r) * bm F g x (9 ^ i * r) ≤
      9 * s * (bm F σ x (9 ^ (i + 1) * r) / (9 ^ i * r)) := by
    intro i _
    have h2 := (hG _ (h9 i)).trans (mul_le_mul_of_nonneg_left (cotlar_bm_mono (F := F) hσ x
      (show 3 * (9 ^ i * r) ≤ 9 ^ (i + 1) * r by rw [pow_succ]; nlinarith [h9 i])) hs.le)
    calc 9 / (9 ^ i * r) * bm F g x (9 ^ i * r)
        ≤ 9 / (9 ^ i * r) * (s * bm F σ x (9 ^ (i + 1) * r)) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_succ]
  have h2 := cotlar_geom (fun i => bm F σ x (9 ^ i * r)) r hr j hM hj
  have h3 : bm F σ x (9 ^ j * r) / (9 ^ j * r) ≤ A := by
    rw [div_le_iff₀ (by linarith [h9 j])]
    exact hgr _ (h9 j)
  have h4 : bm F σ x (9 ^ (j + 1) * r) / (9 ^ j * r) ≤ 9 * A := by
    rw [div_le_iff₀ (by linarith [h9 j])]
    refine (hgr _ (h9 (j + 1))).trans (le_of_eq ?_)
    ring
  have h5 : 9 * s * (20 * A) = 180 * A * s := by ring
  rw [← h5]
  gcongr
  linarith

private theorem cotlar_step1 {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) {f : P → ℂ} {D N : ℝ}
    {x : P} {r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R)
    (h1 : ∑ y ∈ F, (if dst x y ≤ R then 1 else 0) * (1 / (dst x y + r)) * (‖f y‖ * σ y) ≤ N)
    (h2 : ∑ y ∈ F, R * (1 / (dst x y + R) ^ 2) * (‖f y‖ * σ y) ≤ D) :
    ‖op (cst r) F (fun y => f y * σ y) x - op (cst R) F (fun y => f y * σ y) x‖ ≤
      4 * N + 2 * D := by
  have hR0 : 0 < R := by linarith
  simp only [op]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h3 : ∀ y ∈ F, ‖K (cst r) x y * (f y * σ y) - K (cst R) x y * (f y * σ y)‖ ≤
      4 * ((if dst x y ≤ R then 1 else 0) * (1 / (dst x y + r)) * (‖f y‖ * σ y)) +
      2 * (R * (1 / (dst x y + R) ^ 2) * (‖f y‖ * σ y)) := by
    intro y _
    have h4 : 0 ≤ ‖f y‖ * σ y := mul_nonneg (norm_nonneg _) (hσ y)
    have h5 : ‖(f y * σ y : ℂ)‖ = ‖f y‖ * σ y := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ y)]
    rw [← sub_mul, norm_mul, h5, ← mul_assoc 4, ← mul_assoc 2, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ h4
    have h6 : 0 ≤ R * (1 / (dst x y + R) ^ 2) := by positivity
    by_cases h7 : dst x y ≤ R
    · rw [ite_eq_left h7, one_mul]
      linarith [cotlar_ker_near hr hR x y]
    · rw [ite_eq_right h7]
      have h8 := cotlar_ker_far hr hR x y (not_le.mp h7).le
      have h9 : 2 * R / (dst x y + R) ^ 2 = 2 * (R * (1 / (dst x y + R) ^ 2)) := by ring
      linarith
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

private theorem cotlar_step2 {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) {f : P → ℂ}
    {C D R : ℝ} (hC : 0 ≤ C) {x x' : P}
    (hK : ∀ y, ‖K (cst R) x y - (if dst x y ≤ 3 * R then 0 else K (cst 1) x' y)‖ ≤
      C * (R * (1 / (dst x y + R) ^ 2)))
    (h2 : ∑ y ∈ F, R * (1 / (dst x y + R) ^ 2) * (‖f y‖ * σ y) ≤ D) :
    ‖op (cst R) F (fun y => f y * σ y) x‖ ≤ C * D + ‖op (cst 1) F (fun y => f y * σ y) x'‖ +
      ‖op (cst 1) F (fun y => ind (fun y => dst x y ≤ 3 * R) f y * σ y) x'‖ := by
  have h3 : op (cst R) F (fun y => f y * σ y) x = (∑ y ∈ F, (K (cst R) x y -
      (if dst x y ≤ 3 * R then 0 else K (cst 1) x' y)) * (f y * σ y)) +
      op (cst 1) F (fun y => f y * σ y) x' -
      op (cst 1) F (fun y => ind (fun y => dst x y ≤ 3 * R) f y * σ y) x' := by
    simp only [op]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : dst x y ≤ 3 * R
    · simp only [ind, h, ite_true]
      ring
    · simp only [ind, h, ite_false]
      ring
  have h4 : ‖∑ y ∈ F, (K (cst R) x y -
      (if dst x y ≤ 3 * R then 0 else K (cst 1) x' y)) * (f y * σ y)‖ ≤ C * D := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hC)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have h5 : ‖(f y * σ y : ℂ)‖ = ‖f y‖ * σ y := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ y)]
    rw [norm_mul, h5, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (hK y) (mul_nonneg (norm_nonneg (f y)) (hσ y))
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have h6 := norm_add_le (∑ y ∈ F, (K (cst R) x y -
      (if dst x y ≤ 3 * R then 0 else K (cst 1) x' y)) * (f y * σ y))
      (op (cst 1) F (fun y => f y * σ y) x')
  linarith

private theorem cotlar_ind_sum {F : Finset P} {σ : P → ℝ} (f : P → ℂ) (x : P) (r : ℝ) :
    ∑ y ∈ F, ‖ind (fun y => dst x y ≤ r) f y‖ ^ 2 * σ y =
      bm F (fun y => ‖f y‖ ^ 2 * σ y) x r := by
  rw [cotlar_bm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : dst x y ≤ r
  · simp [ind, h]
  · simp [ind, h]

/-- averaging over the ball -/
private theorem cotlar_avg {F : Finset P} {σ u v : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) {x : P}
    {R a E s A : ℝ} (hs : 0 < s) (hA : 1 ≤ A) (hR : 1 ≤ R) (hpos : 0 < bm F σ x R)
    (hdb : bm F σ x (9 * R) ≤ 81 * bm F σ x R)
    (hu : bm F (fun y => u y ^ 2 * σ y) x R ≤ s ^ 2 * bm F σ x (3 * R))
    (hv : ∑ y ∈ F, v y ^ 2 * σ y ≤ A ^ 2 * (s ^ 2 * bm F σ x (9 * R)))
    (h : ∀ y ∈ F, dst x y ≤ R → a ≤ E + u y + v y) : a ≤ E + 81 * s + 9 * A * s := by
  have h39 := cotlar_bm_mono (F := F) hσ x (show 3 * R ≤ 9 * R by linarith)
  have h13 := cotlar_bm_mono (F := F) hσ x (show R ≤ 3 * R by linarith)
  have he : ∀ y, 0 ≤ (if dst x y ≤ R then (1 : ℝ) else 0) := fun y => by
    split_ifs <;> norm_num
  have h1 : ∑ y ∈ F, (if dst x y ≤ R then 1 else 0) * (u y * σ y) ≤ s * bm F σ x (3 * R) := by
    refine cotlar_cs hσ he hs ?_ ?_
    · rw [← cotlar_bm F (fun y => u y ^ 2 * σ y)]
      exact hu
    · rw [← cotlar_bm]
      exact h13
  have h2 : ∑ y ∈ F, (if dst x y ≤ R then 1 else 0) * (v y * σ y) ≤ 9 * A * s * bm F σ x R := by
    refine cotlar_cs hσ he (by positivity) ?_ (by rw [← cotlar_bm])
    refine le_trans (Finset.sum_le_sum (g := fun y => v y ^ 2 * σ y) fun y _ => ?_) (hv.trans ?_)
    · have h3 : 0 ≤ v y ^ 2 * σ y := mul_nonneg (sq_nonneg _) (hσ y)
      split_ifs
      · linarith
      · linarith
    · calc A ^ 2 * (s ^ 2 * bm F σ x (9 * R)) ≤ A ^ 2 * (s ^ 2 * (81 * bm F σ x R)) := by gcongr
        _ = (9 * A * s) ^ 2 * bm F σ x R := by ring
  have h3 : a * bm F σ x R ≤ E * bm F σ x R +
      ∑ y ∈ F, (if dst x y ≤ R then 1 else 0) * (u y * σ y) +
      ∑ y ∈ F, (if dst x y ≤ R then 1 else 0) * (v y * σ y) := by
    rw [cotlar_bm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y hy
    split_ifs with h4
    · have := mul_le_mul_of_nonneg_right (h y hy h4) (hσ y)
      linarith
    · simp
  have h4 : a * bm F σ x R ≤ (E + 81 * s + 9 * A * s) * bm F σ x R := by
    have h5 : s * bm F σ x (3 * R) ≤ s * (81 * bm F σ x R) := by
      gcongr
      exact h39.trans hdb
    linarith
  exact le_of_mul_le_mul_right h4 hpos

/-- pointwise bound off the exceptional sets -/
private theorem cotlar_point : ∀ A : ℝ, 1 ≤ A → ∃ C ≥ 1, ∀ (F : Finset P) (σ : P → ℝ),
    (∀ x, 0 ≤ σ x) → (∀ x r, 1 ≤ r → bm F σ x r ≤ A * r) →
    (∀ f g : P → ℂ, ‖B (cst 1) F σ f g‖ ≤ A * nn F σ f * nn F σ g) →
    ∀ (f : P → ℂ) (s : ℝ), 0 < s → ∀ x ∈ F, 0 < σ x →
      (∀ r, 1 ≤ r → bm F (fun y => ‖f y‖ ^ 2 * σ y) x r ≤ s ^ 2 * bm F σ x (3 * r)) →
      (∀ r, 1 ≤ r → bm F (fun y => ‖op (cst 1) F (fun z => f z * σ z) y‖ ^ 2 * σ y) x r ≤
        s ^ 2 * bm F σ x (3 * r)) →
      ∀ r, 1 ≤ r → ‖op (cst r) F (fun y => f y * σ y) x‖ ≤ C * s := by
  intro A hA
  obtain ⟨C, hC, hK⟩ := cotlar_ker_far2
  refine ⟨4 * (180 * A) + 2 * (48 * A) + (C * (48 * A) + 81 + 9 * A), by nlinarith, ?_⟩
  intro F σ hσ hgr hB f s hs x hx hx0 h1 h2 r hr
  have hex := cotlar_exists_doubling hσ hx hx0 hr
  classical
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, bm F σ x (9 ^ (j + 1) * r) ≤ 81 * bm F σ x (9 ^ j * r) ∧
      ∀ i < j, 81 * bm F σ x (9 ^ i * r) ≤ bm F σ x (9 ^ (i + 1) * r) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => (not_le.mp (Nat.find_min hex hi)).le⟩
  have hg : ∀ y, 0 ≤ ‖f y‖ * σ y := fun y => mul_nonneg (norm_nonneg _) (hσ y)
  have hG : ∀ r, 1 ≤ r → bm F (fun y => ‖f y‖ * σ y) x r ≤ s * bm F σ x (3 * r) :=
    fun r hr => cotlar_gr hσ hs h1 hr
  have hN := cotlar_scales hσ hg hs (hgr x) hG hr j hj2
  have h9 : 1 ≤ (9 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hrR : r ≤ 9 ^ j * r := by nlinarith
  have h99 : 9 ^ (j + 1) * r = 9 * (9 ^ j * r) := by ring
  rw [h99] at hj1
  generalize 9 ^ j * r = R at hN hrR hj1
  have hR : 1 ≤ R := hr.trans hrR
  have hD := cotlar_pois (D := 3 * A * s) hg (by positivity) hR fun r hr =>
    (hG r hr).trans (by
      have := mul_le_mul_of_nonneg_left (hgr x (3 * r) (by linarith)) hs.le
      linarith)
  have hS1 := cotlar_step1 hσ hr hrR hN hD
  have hpos : 0 < bm F σ x R := by
    rw [cotlar_bm]
    refine lt_of_lt_of_le hx0 ?_
    have h3 := Finset.single_le_sum (f := fun y => (if dst x y ≤ R then (1 : ℝ) else 0) * σ y)
      (fun y _ => mul_nonneg (by split_ifs <;> norm_num) (hσ y)) hx
    have h4 : dst x x ≤ R := by
      simp only [dst, sub_self, norm_zero]
      linarith
    simp only [ite_eq_left h4, one_mul] at h3
    exact h3
  have hv := cotlar_l2 hσ hA hB (ind (fun y => dst x y ≤ 3 * R) f)
  rw [cotlar_ind_sum] at hv
  have hv2 := h1 (3 * R) (by linarith)
  have h39 : 3 * (3 * R) = 9 * R := by ring
  rw [h39] at hv2
  have hv3 := hv.trans (mul_le_mul_of_nonneg_left hv2 (by positivity))
  have hfin := cotlar_avg (a := ‖op (cst R) F (fun y => f y * σ y) x‖)
    (E := C * (16 * (3 * A * s))) hσ hs hA hR hpos hj1 (h2 R hR) hv3
    fun x' _ hx' => cotlar_step2 hσ (by linarith) (fun y => hK R hR x x' y hx') hD
  have h5 := norm_add_le (op (cst r) F (fun y => f y * σ y) x -
    op (cst R) F (fun y => f y * σ y) x) (op (cst R) F (fun y => f y * σ y) x)
  rw [sub_add_cancel] at h5
  linarith

open scoped Classical in
private theorem cotlar_ms_le {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) {Q E1 E2 : P → Prop}
    (h : ∀ x ∈ F, 0 < σ x → Q x → E1 x ∨ E2 x) : ms F σ Q ≤ ms F σ E1 + ms F σ E2 := by
  simp only [ms, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have h0 := hσ x
  rcases h0.eq_or_lt with h1 | h1
  · simp [← h1]
  · have h2 := h x hx h1
    by_cases h3 : Q x
    · rcases h2 h3 with h4 | h4
      · simp only [h3, h4, ite_true]
        split_ifs <;> linarith
      · simp only [h3, h4, ite_true]
        split_ifs <;> linarith
    · simp only [h3, ite_false]
      split_ifs <;> linarith

private theorem cotlar : ∀ A : ℝ, 1 ≤ A → ∃ C ≥ 1, ∀ (F : Finset P) (σ : P → ℝ), (∀ x, 0 ≤ σ x) →
    (∀ x r, 1 ≤ r → bm F σ x r ≤ A * r) →
    (∀ f g : P → ℂ, ‖B (cst 1) F σ f g‖ ≤ A * nn F σ f * nn F σ g) →
    ∀ (f : P → ℂ) (t : ℝ), 0 < t →
      t ^ 2 * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) F (fun y => f y * σ y) x‖)
        ≤ C * nn F σ f ^ 2 := by
  intro A hA
  obtain ⟨C, hC, hP⟩ := cotlar_point A hA
  refine ⟨C ^ 2 * (1 + A ^ 2), by nlinarith [sq_nonneg A, one_le_pow₀ (n := 2) hC], ?_⟩
  intro F σ hσ hgr hB f t ht
  have hC0 : 0 < C := by linarith
  have hs : 0 < t / C := by positivity
  have h1 := weak_max F F σ (fun y => ‖f y‖ ^ 2 * σ y) hσ
    (fun y => mul_nonneg (sq_nonneg _) (hσ y)) ((t / C) ^ 2) (by positivity)
  have h2 := weak_max F F σ (fun y => ‖op (cst 1) F (fun z => f z * σ z) y‖ ^ 2 * σ y) hσ
    (fun y => mul_nonneg (sq_nonneg _) (hσ y)) ((t / C) ^ 2) (by positivity)
  have h3 := cotlar_l2 hσ hA hB f
  rw [cotlar_nn_sq hσ]
  have h4 := cotlar_ms_le (F := F) hσ
    (Q := fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) F (fun y => f y * σ y) x‖)
    (E1 := fun x => ∃ r, 1 ≤ r ∧ (t / C) ^ 2 * bm F σ x (3 * r) <
      bm F (fun y => ‖f y‖ ^ 2 * σ y) x r)
    (E2 := fun x => ∃ r, 1 ≤ r ∧ (t / C) ^ 2 * bm F σ x (3 * r) <
      bm F (fun y => ‖op (cst 1) F (fun z => f z * σ z) y‖ ^ 2 * σ y) x r) (by
    rintro x hx hx0 ⟨r, hr, hrt⟩
    by_contra hcon
    push Not at hcon
    have h5 := hP F σ hσ hgr hB f (t / C) hs x hx hx0 hcon.1 hcon.2 r hr
    rw [mul_div_cancel₀ _ hC0.ne'] at h5
    exact absurd hrt (not_lt.mpr h5))
  have h6 : t ^ 2 = C ^ 2 * (t / C) ^ 2 := by
    rw [← mul_pow, mul_div_cancel₀ _ hC0.ne']
  rw [h6, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (t / C))
  linarith

end

/-! ### The weak type inequality -/

section

open scoped Classical in
private theorem wt_ms_eq (F : Finset P) (σ : P → ℝ) (A : P → Prop) :
    ms F σ A = ∑ x ∈ F, if A x then σ x else 0 := by
  unfold ms
  rw [Finset.sum_filter]

private theorem wt_ms_mono {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) {A B' : P → Prop}
    (h : ∀ x ∈ F, A x → B' x) : ms F σ A ≤ ms F σ B' := by
  classical
  rw [wt_ms_eq, wt_ms_eq]
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases ha : A x
  · simp [ha, h x hx ha]
  · by_cases hb : B' x
    · simp [ha, hb, hσ x]
    · simp [ha, hb]

private theorem wt_ms_nonneg {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (A : P → Prop) :
    0 ≤ ms F σ A := by
  unfold ms
  exact Finset.sum_nonneg fun x _ => hσ x

private theorem wt_ms_or {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (A B' : P → Prop) :
    ms F σ (fun x => A x ∨ B' x) ≤ ms F σ A + ms F σ B' := by
  classical
  rw [wt_ms_eq, wt_ms_eq, wt_ms_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hσ x
  by_cases ha : A x <;> by_cases hb : B' x <;> simp [ha, hb, this]

private theorem wt_bm_mono {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (x : P) {r r' : ℝ}
    (h : r ≤ r') : bm F σ x r ≤ bm F σ x r' :=
  wt_ms_mono hσ fun _ _ hy => hy.trans h

private theorem wt_bm_shift {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (x y : P) {r r' : ℝ}
    (h : dst x y + r ≤ r') : bm F σ y r ≤ bm F σ x r' :=
  wt_ms_mono hσ fun z _ hz => ((dst_tri x y z).trans (by linarith)).trans h

/-- partial Riesz sums over a ball -/
private def wt_S (F : Finset P) (σ : P → ℝ) (y : P) (R r : ℝ) : ℝ :=
  ms F (fun x => σ x / (dst y x + R)) (fun x => dst y x ≤ r)

private theorem wt_S_zero {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (y : P) {R : ℝ}
    (hR : 0 < R) : wt_S F σ y R R ≤ bm F σ y R / R := by
  classical
  unfold wt_S bm
  rw [wt_ms_eq, wt_ms_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : dst y x ≤ R
  · simp only [h, ite_true]
    exact div_le_div_of_nonneg_left (hσ x) hR (by linarith [dst_nonneg y x])
  · simp [h]

private theorem wt_S_succ {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (y : P) {R r r' : ℝ}
    (hR : 0 < R) (hr : 0 < r) (h : r ≤ r') :
    wt_S F σ y R r' ≤ wt_S F σ y R r + bm F σ y r' / r := by
  classical
  unfold wt_S bm
  rw [wt_ms_eq, wt_ms_eq, wt_ms_eq, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h0 := dst_nonneg y x
  have h1 := hσ x
  by_cases h2 : dst y x ≤ r
  · have h3 : dst y x ≤ r' := h2.trans h
    simp only [h2, h3, ite_true]
    have : 0 ≤ σ x / r := by positivity
    linarith
  · by_cases h3 : dst y x ≤ r'
    · simp only [h2, h3, ite_true, ite_false, zero_add]
      push Not at h2
      exact div_le_div_of_nonneg_left h1 hr (by linarith)
    · simp [h2, h3]

private theorem wt_decay {V : ℕ → ℝ} {A R : ℝ} {k : ℕ}
    (hV : ∀ i, V i ≤ A * (16 ^ i * R)) (hk : ∀ i < k, 32 * V i < V (i + 1)) :
    ∀ j i, i + j = k → V i * 2 ^ j ≤ A * (16 ^ i * R) := by
  intro j
  induction j with
  | zero => intro i _; simpa using hV i
  | succ j ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    have h2 := hk i (by omega)
    have h3 : (0 : ℝ) < 2 ^ j := by positivity
    have h4 : 32 * V i * 2 ^ j ≤ V (i + 1) * 2 ^ j := by gcongr
    have h5 : (16 : ℝ) ^ (i + 1) = 16 * 16 ^ i := by ring
    rw [h5] at h1
    have h6 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [h6]
    linarith

private theorem wt_riesz {S V : ℕ → ℝ} {A R : ℝ} {k : ℕ} (hR : 0 < R) (hA : 0 ≤ A)
    (hV : ∀ j i, i + j = k → V i * 2 ^ j ≤ A * (16 ^ i * R))
    (h0 : S 0 ≤ V 0 / R) (hS : ∀ i, S (i + 1) ≤ S i + V (i + 1) / (16 ^ i * R)) :
    ∀ i j, i + j = k → S i * 2 ^ j ≤ 32 * A := by
  intro i
  induction i with
  | zero =>
    intro j hj
    have h1 := hV j 0 hj
    have h2 : S 0 * 2 ^ j ≤ V 0 / R * 2 ^ j := by gcongr
    have h3 : V 0 / R * 2 ^ j ≤ A := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      simpa using h1
    linarith
  | succ i ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have h2 := hV j (i + 1) hj
    have h3 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [h3] at h1
    have h4 : S (i + 1) * 2 ^ j ≤ (S i + V (i + 1) / (16 ^ i * R)) * 2 ^ j := by
      gcongr
      exact hS i
    have h5 : V (i + 1) / (16 ^ i * R) * 2 ^ j ≤ 16 * A := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := h2
        _ = _ := by ring
    linarith

/-- a doubling radius reached through non-doubling ones -/
private theorem wt_dbl {A : ℝ} (hA : 1 ≤ A) {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    (hg : ∀ x r, 1 ≤ r → bm F σ x r ≤ A * r) (y : P) {R : ℝ} (hR : 1 ≤ R) :
    ∃ R', R ≤ R' ∧ bm F σ y (16 * R') ≤ 32 * bm F σ y R' ∧ wt_S F σ y R R' ≤ 32 * A := by
  classical
  have hR0 : 0 < R := by linarith
  have hs : ∀ i : ℕ, R ≤ 16 ^ i * R := fun i =>
    le_mul_of_one_le_left hR0.le (one_le_pow₀ (by norm_num))
  have hex : ∃ k : ℕ, bm F σ y (16 * (16 ^ k * R)) ≤ 32 * bm F σ y (16 ^ k * R) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ x ∈ F, dst y x) (by norm_num : (1 : ℝ) < 16)
    refine ⟨n, ?_⟩
    have h1 : bm F σ y (16 * (16 ^ n * R)) ≤ bm F σ y (16 ^ n * R) := by
      refine wt_ms_mono hσ fun x hx _ => ?_
      have h2 := Finset.single_le_sum (f := fun x => dst y x)
        (fun x _ => dst_nonneg y x) hx
      have h3 : (16 : ℝ) ^ n ≤ 16 ^ n * R := le_mul_of_one_le_right (by positivity) hR
      linarith
    have h2 : 0 ≤ bm F σ y (16 ^ n * R) := wt_ms_nonneg hσ _
    linarith
  set k := Nat.find hex with hkdef
  have hk := Nat.find_spec hex
  have hlt : ∀ i < k, 32 * bm F σ y (16 ^ i * R) < bm F σ y (16 ^ (i + 1) * R) := by
    intro i hi
    have := Nat.find_min hex hi
    push Not at this
    rwa [← mul_assoc, ← pow_succ'] at this
  have hV := wt_decay (V := fun i => bm F σ y (16 ^ i * R)) (A := A) (R := R) (k := k)
    (fun i => hg y _ (hR.trans (hs i))) hlt
  have hS := wt_riesz (S := fun i => wt_S F σ y R (16 ^ i * R)) hR0 (by linarith) hV
    (by simpa using wt_S_zero hσ y hR0)
    (fun i => wt_S_succ hσ y hR0 (by positivity) (by
      gcongr
      · norm_num
      · omega))
  refine ⟨16 ^ k * R, hs k, hk, ?_⟩
  simpa using hS k 0 (by simp)

private theorem wt_layer_pt (u : ℝ) (J : ℕ) : min u (2 ^ J) ≤
    1 + ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * (if (2 : ℝ) ^ j < u then 1 else 0) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (2 : ℝ) ^ J < u
    · simp only [h, ite_true, mul_one]
      have h1 : 0 ≤ ∑ j ∈ Finset.range J,
          (2 : ℝ) ^ (j + 1) * (if (2 : ℝ) ^ j < u then 1 else 0) :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith [min_le_right u ((2 : ℝ) ^ (J + 1))]
    · simp only [h, ite_false, mul_zero, add_zero]
      push Not at h
      rw [min_eq_left h] at ih
      exact (min_le_left _ _).trans ih

/-- integration of a weak (2,2) bound -/
private theorem wt_layer {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (E : P → Prop)
    (u : P → ℝ) {H : ℝ} (hH : ∀ s, 1 ≤ s → s ^ 2 * ms F σ (fun x => s < u x) ≤ H) :
    ms F (fun x => u x * σ x) E ≤ ms F σ E + 4 * H := by
  classical
  have hH0 : 0 ≤ H := le_trans
    (by have := wt_ms_nonneg (F := F) hσ (fun x => 1 < u x); simpa) (hH 1 le_rfl)
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (∑ x ∈ F, |u x|) (by norm_num : (1 : ℝ) < 2)
  have hu : ∀ x ∈ F, u x ≤ 2 ^ J := fun x hx => by
    have h2 := Finset.single_le_sum (f := fun x => |u x|) (fun x _ => abs_nonneg (u x)) hx
    linarith [le_abs_self (u x)]
  have h1 : ms F (fun x => u x * σ x) E ≤ ∑ x ∈ F, ((if E x then σ x else 0) +
      ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * (if (2 : ℝ) ^ j < u x then σ x else 0)) := by
    rw [wt_ms_eq]
    refine Finset.sum_le_sum fun x hx => ?_
    have h2 := wt_layer_pt (u x) J
    rw [min_eq_left (hu x hx)] at h2
    have h3 : 0 ≤ ∑ j ∈ Finset.range J,
        (2 : ℝ) ^ (j + 1) * (if (2 : ℝ) ^ j < u x then σ x else 0) :=
      Finset.sum_nonneg fun j _ => by
        have := hσ x
        split_ifs <;> positivity
    by_cases hE : E x
    · simp only [hE, ite_true]
      have h4 := mul_le_mul_of_nonneg_right h2 (hσ x)
      rw [add_mul, one_mul, Finset.sum_mul] at h4
      refine h4.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · simpa [hE] using h3
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, ← wt_ms_eq, Finset.sum_comm]
  gcongr
  calc _ ≤ ∑ j ∈ Finset.range J, 2 * H * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.mul_sum, ← wt_ms_eq]
        have h2 := hH (2 ^ j) (one_le_pow₀ (by norm_num))
        have h3 : (0 : ℝ) < 2 ^ j := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h3]
        calc _ = 2 * ((2 ^ j) ^ 2 * ms F σ fun x => 2 ^ j < u x) := by ring
          _ ≤ _ := by gcongr
    _ = 2 * H * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 2 * H * 2 := by gcongr; exact sum_geometric_two_le J
    _ = _ := by ring

open scoped Classical in
/-- normalised indicator of a ball -/
private def wt_h (F : Finset P) (σ : P → ℝ) (y : P) (R : ℝ) (z : P) : ℝ :=
  if dst y z ≤ R then (bm F σ y R)⁻¹ else 0

private theorem wt_h_nonneg {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (y : P) (R : ℝ)
    (z : P) : 0 ≤ wt_h F σ y R z := by
  unfold wt_h
  have : 0 ≤ bm F σ y R := wt_ms_nonneg hσ _
  split_ifs <;> positivity

private theorem wt_h_sum (F : Finset P) (σ : P → ℝ) (y : P) (R : ℝ) :
    ∑ z ∈ F, wt_h F σ y R z * σ z = (bm F σ y R)⁻¹ * bm F σ y R := by
  classical
  have h1 : bm F σ y R = ∑ z ∈ F, if dst y z ≤ R then σ z else 0 := wt_ms_eq _ _ _
  have h2 : (bm F σ y R)⁻¹ * bm F σ y R =
      (bm F σ y R)⁻¹ * ∑ z ∈ F, if dst y z ≤ R then σ z else 0 := by rw [← h1]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold wt_h
  split_ifs
  · rfl
  · simp

open scoped Classical in
private theorem wt_l2_aux {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (R : P → ℝ) (y y' : P)
    (h : R y' ≤ R y) : ∑ z ∈ F, wt_h F σ y (R y) z * wt_h F σ y' (R y') z * σ z ≤
      if dst y y' ≤ 2 * R y then (bm F σ y (R y))⁻¹ else 0 := by
  have hM : 0 ≤ bm F σ y (R y) := wt_ms_nonneg hσ _
  have hM' : 0 ≤ bm F σ y' (R y') := wt_ms_nonneg hσ _
  split_ifs with hd
  · calc _ ≤ ∑ z ∈ F, (bm F σ y (R y))⁻¹ * (wt_h F σ y' (R y') z * σ z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (wt_h_nonneg hσ _ _ _) (hσ z))
          unfold wt_h
          split_ifs
          · exact le_rfl
          · positivity
      _ = (bm F σ y (R y))⁻¹ * ((bm F σ y' (R y'))⁻¹ * bm F σ y' (R y')) := by
          rw [← Finset.mul_sum, wt_h_sum]
      _ ≤ (bm F σ y (R y))⁻¹ * 1 := by
          gcongr
          exact inv_mul_le_one
      _ = _ := mul_one _
  · refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
    unfold wt_h
    by_cases h1 : dst y z ≤ R y
    · by_cases h2 : dst y' z ≤ R y'
      · exact absurd (by linarith [dst_tri y z y', dst_comm z y']) hd
      · simp [h2]
    · simp [h1]

private theorem wt_l2 {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (Λ : Finset P) (l : P → ℂ)
    {t : ℝ} (ht : 0 < t) (R : P → ℝ)
    (hP : ∀ y ∈ Λ, bm Λ (fun y => ‖l y‖) y (2 * R y) ≤ 32 * t * bm F σ y (R y)) :
    nn F σ (fun z => ∑ y ∈ Λ, l y * (wt_h F σ y (R y) z : ℂ)) ^ 2 ≤ 64 * t * l1 Λ l := by
  classical
  have h0 : 0 ≤ ∑ x ∈ F, ‖∑ y ∈ Λ, l y * (wt_h F σ y (R y) x : ℂ)‖ ^ 2 * σ x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (hσ x)
  unfold nn
  rw [Real.sq_sqrt h0]
  let a : P → P → ℝ := fun y y' => if dst y y' ≤ 2 * R y then (bm F σ y (R y))⁻¹ else 0
  have ha0 : ∀ y y', 0 ≤ a y y' := fun y y' => by
    have : 0 ≤ bm F σ y (R y) := wt_ms_nonneg hσ _
    simp only [a]
    split_ifs <;> positivity
  have hI : ∀ y y', ∑ z ∈ F, wt_h F σ y (R y) z * wt_h F σ y' (R y') z * σ z ≤
      a y y' + a y' y := by
    intro y y'
    rcases le_total (R y') (R y) with h | h
    · linarith [wt_l2_aux (F := F) hσ R y y' h, ha0 y' y]
    · have h1 := wt_l2_aux (F := F) hσ R y' y h
      have h2 : ∑ z ∈ F, wt_h F σ y (R y) z * wt_h F σ y' (R y') z * σ z =
          ∑ z ∈ F, wt_h F σ y' (R y') z * wt_h F σ y (R y) z * σ z :=
        Finset.sum_congr rfl fun z _ => by ring
      rw [h2]
      linarith [ha0 y y']
  have h1 : ∑ x ∈ F, ‖∑ y ∈ Λ, l y * (wt_h F σ y (R y) x : ℂ)‖ ^ 2 * σ x ≤
      ∑ y ∈ Λ, ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ * (a y y' + a y' y) := by
    calc _ ≤ ∑ x ∈ F, ∑ y ∈ Λ, ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ *
          (wt_h F σ y (R y) x * wt_h F σ y' (R y') x * σ x) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h2 : ‖∑ y ∈ Λ, l y * (wt_h F σ y (R y) x : ℂ)‖ ≤
              ∑ y ∈ Λ, ‖l y‖ * wt_h F σ y (R y) x := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_h_nonneg hσ _ _ _)]
          have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          refine (mul_le_mul_of_nonneg_right h3 (hσ x)).trans (le_of_eq ?_)
          rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y' _ => by ring
      _ = ∑ y ∈ Λ, ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ *
          ∑ x ∈ F, wt_h F σ y (R y) x * wt_h F σ y' (R y') x * σ x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y' _ => by rw [Finset.mul_sum]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
          exact mul_le_mul_of_nonneg_left (hI y y') (by positivity)
  have h2 : ∑ y ∈ Λ, ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ * (a y y' + a y' y) =
      2 * ∑ y ∈ Λ, ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ * a y y' := by
    have h3 : ∑ y ∈ Λ, ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ * a y' y =
        ∑ y ∈ Λ, ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ * a y y' := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h3]
    ring
  have h4 : ∑ y ∈ Λ, ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ * a y y' ≤ ∑ y ∈ Λ, ‖l y‖ * (32 * t) := by
    refine Finset.sum_le_sum fun y hy => ?_
    have h5 : ∑ y' ∈ Λ, ‖l y‖ * ‖l y'‖ * a y y' =
        ‖l y‖ * ((bm F σ y (R y))⁻¹ * bm Λ (fun y => ‖l y‖) y (2 * R y)) := by
      rw [bm, bm, wt_ms_eq Λ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [a, bm]
      split_ifs <;> ring
    rw [h5]
    have hM : 0 ≤ bm F σ y (R y) := wt_ms_nonneg hσ _
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc _ ≤ (bm F σ y (R y))⁻¹ * (32 * t * bm F σ y (R y)) := by
          gcongr
          exact hP y hy
      _ = 32 * t * ((bm F σ y (R y))⁻¹ * bm F σ y (R y)) := by ring
      _ ≤ 32 * t * 1 := by
          gcongr
          exact inv_mul_le_one
      _ = _ := mul_one _
  rw [← Finset.sum_mul] at h4
  rw [h2] at h1
  unfold l1
  linarith

/-- far from the ball: regularity of the kernel -/
private theorem wt_far {Cr : ℝ} (hCr : 0 < Cr)
    (hreg : ∀ Θ : P → ℝ, Lip Θ → ∀ x y y', 2 * dst y y' ≤ dst x y + Θ x →
      ‖K Θ x y - K Θ x y'‖ ≤ Cr * dst y y' / (dst x y + Θ x) ^ 2)
    {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (x y : P) {R r : ℝ} (hR : 1 ≤ R) (hr : 1 ≤ r)
    (hM : 0 < bm F σ y R) (hd : 2 * R ≤ dst y x) :
    ‖K (cst r) x y - op (cst r) F (fun z => (wt_h F σ y R z : ℂ) * σ z) x‖ ≤
      4 * Cr * R / (dst y x + R) ^ 2 := by
  have hsum : ∑ z ∈ F, wt_h F σ y R z * σ z = 1 := by
    rw [wt_h_sum, inv_mul_cancel₀ hM.ne']
  have h1 : K (cst r) x y - op (cst r) F (fun z => (wt_h F σ y R z : ℂ) * σ z) x =
      ∑ z ∈ F, (K (cst r) x y - K (cst r) x z) * ((wt_h F σ y R z * σ z : ℝ) : ℂ) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Complex.ofReal_sum, hsum]
    simp [op]
  rw [h1]
  have hd' : dst x y = dst y x := dst_comm x y
  calc _ ≤ ∑ z ∈ F, 4 * Cr * R / (dst y x + R) ^ 2 * (wt_h F σ y R z * σ z) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        have h2 := mul_nonneg (wt_h_nonneg (F := F) hσ y R z) (hσ z)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
        by_cases hz : dst y z ≤ R
        · refine mul_le_mul_of_nonneg_right ?_ h2
          have h3 := hreg (cst r) (lip_cst hr) x y z (by
            rw [hd']; unfold cst; linarith)
          refine h3.trans ?_
          rw [hd']
          unfold cst
          have h0 := dst_nonneg y x
          rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
          have h4 : Cr * dst y z ≤ Cr * R := by gcongr
          have h5 : (dst y x + R) ^ 2 ≤ 4 * (dst y x + r) ^ 2 := by
            have : (dst y x + R) ^ 2 ≤ (2 * (dst y x + r)) ^ 2 := by
              refine pow_le_pow_left₀ (by linarith) (by linarith) 2
            linarith [mul_pow (2 : ℝ) (dst y x + r) 2]
          calc _ ≤ Cr * R * (4 * (dst y x + r) ^ 2) := by
                refine mul_le_mul h4 h5 (by positivity) (by positivity)
            _ = _ := by ring
        · simp [wt_h, hz]
    _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

/-- near the ball: the weak (2,2) bound -/
private theorem wt_near {Cc : ℝ} {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    (hcot : ∀ (f : P → ℂ) (t : ℝ), 0 < t →
      t ^ 2 * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) F (fun y => f y * σ y) x‖)
        ≤ Cc * nn F σ f ^ 2) (y : P) {R : ℝ} (ρ : P → ℝ) (hρ : ∀ x, 1 ≤ ρ x)
    (hM : 0 < bm F σ y R) (h2 : bm F σ y (2 * R) ≤ 32 * bm F σ y R) :
    ms F (fun x => ‖op (cst (ρ x)) F (fun z => (wt_h F σ y R z : ℂ) * σ z) x‖ * σ x)
      (fun x => dst y x ≤ 2 * R) ≤ 32 + 4 * Cc := by
  classical
  set M := bm F σ y R with hMdef
  let f : P → ℂ := fun z => if dst y z ≤ R then 1 else 0
  have hn : nn F σ f ^ 2 = M := by
    unfold nn
    rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (hσ x)), hMdef, bm,
      wt_ms_eq]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [f]
    split_ifs <;> simp
  have h3 := wt_layer (F := F) hσ (fun x => dst y x ≤ 2 * R)
    (fun x => ‖op (cst (ρ x)) F (fun z => f z * σ z) x‖) (H := Cc * M) (by
      intro s hs
      rw [← hn]
      refine le_trans ?_ (hcot f s (by linarith))
      gcongr
      exact wt_ms_mono hσ fun x _ hx => ⟨ρ x, hρ x, hx⟩)
  have h4 : ∀ x, ‖op (cst (ρ x)) F (fun z => (wt_h F σ y R z : ℂ) * σ z) x‖ =
      M⁻¹ * ‖op (cst (ρ x)) F (fun z => f z * σ z) x‖ := by
    intro x
    have h5 : op (cst (ρ x)) F (fun z => (wt_h F σ y R z : ℂ) * σ z) x =
        ((M⁻¹ : ℝ) : ℂ) * op (cst (ρ x)) F (fun z => f z * σ z) x := by
      unfold op
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [f, wt_h, ← hMdef]
      split_ifs
      · push_cast; ring
      · simp
    rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h6 : ms F (fun x => ‖op (cst (ρ x)) F (fun z => (wt_h F σ y R z : ℂ) * σ z) x‖ * σ x)
      (fun x => dst y x ≤ 2 * R) =
      M⁻¹ * ms F (fun x => ‖op (cst (ρ x)) F (fun z => f z * σ z) x‖ * σ x)
        (fun x => dst y x ≤ 2 * R) := by
    rw [wt_ms_eq, wt_ms_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h4]
    split_ifs
    · ring
    · simp
  rw [h6]
  have h7 : ms F σ (fun x => dst y x ≤ 2 * R) ≤ 32 * M := h2
  calc _ ≤ M⁻¹ * (32 * M + 4 * (Cc * M)) := by
        gcongr
        linarith
    _ = _ := by field_simp

/-- total contribution of one bad piece off the exceptional set -/
private theorem wt_phi {A Cr Cc : ℝ} (hA : 1 ≤ A) (hCr : 0 < Cr)
    (hreg : ∀ Θ : P → ℝ, Lip Θ → ∀ x y y', 2 * dst y y' ≤ dst x y + Θ x →
      ‖K Θ x y - K Θ x y'‖ ≤ Cr * dst y y' / (dst x y + Θ x) ^ 2)
    {F : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (hg : ∀ x r, 1 ≤ r → bm F σ x r ≤ A * r)
    (hcot : ∀ (f : P → ℂ) (t : ℝ), 0 < t →
      t ^ 2 * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) F (fun y => f y * σ y) x‖)
        ≤ Cc * nn F σ f ^ 2) (y : P) {R : ℝ} (hR : 1 ≤ R) (ρ : P → ℝ) (hρ : ∀ x, 1 ≤ ρ x)
    (hM : 0 < bm F σ y R) (h2 : bm F σ y (2 * R) ≤ 32 * bm F σ y R) (G : P → Prop)
    (hQ : ms F (fun x => 2 / (dst y x + 1) * σ x) (fun x => G x ∧ dst y x ≤ 2 * R) ≤ 136 * A) :
    ms F (fun x => ‖K (cst (ρ x)) x y -
      op (cst (ρ x)) F (fun z => (wt_h F σ y R z : ℂ) * σ z) x‖ * σ x) G ≤
      136 * A + (32 + 4 * Cc) + 64 * Cr * A := by
  classical
  have h3 := wt_near hσ hcot y ρ hρ hM h2
  have h4 := pois_sum (F := F) hσ (x := y) (ρ := R) (A := A) (by linarith) (by linarith)
    (fun r hr => hg y r (hR.trans hr))
  have h5 : 4 * Cr * R * ∑ x ∈ F, σ x / (dst y x + R) ^ 2 ≤ 64 * Cr * A := by
    calc _ ≤ 4 * Cr * R * (16 * A / R) := by gcongr
      _ = _ := by field_simp; ring
  refine le_trans ?_ (add_le_add (add_le_add hQ h3) h5)
  rw [wt_ms_eq, wt_ms_eq, wt_ms_eq, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h0 := dst_nonneg y x
  have h6 : 0 ≤ 4 * Cr * R * (σ x / (dst y x + R) ^ 2) := by
    have := hσ x
    positivity
  by_cases hx : dst y x ≤ 2 * R
  · by_cases hG : G x
    · simp only [hx, hG, and_self, ite_true]
      have h7 : ‖K (cst (ρ x)) x y‖ ≤ 2 / (dst y x + 1) := by
        refine (ker_size (lip_cst (hρ x)) x y).trans ?_
        rw [dst_comm x y]
        have := hρ x
        unfold cst
        gcongr
      have h8 := (norm_sub_le (K (cst (ρ x)) x y)
        (op (cst (ρ x)) F (fun z => (wt_h F σ y R z : ℂ) * σ z) x)).trans
        (add_le_add_left h7 _)
      have h9 := mul_le_mul_of_nonneg_right h8 (hσ x)
      rw [add_mul] at h9
      linarith
    · simp only [hx, hG, false_and, ite_true, ite_false]
      have := mul_nonneg (norm_nonneg (op (cst (ρ x)) F
        (fun z => (wt_h F σ y R z : ℂ) * σ z) x)) (hσ x)
      linarith
  · simp only [hx, and_false, ite_false, zero_add]
    by_cases hG : G x
    · simp only [hG, ite_true]
      push Not at hx
      have h7 := mul_le_mul_of_nonneg_right
        (wt_far hCr hreg hσ x y hR (hρ x) hM hx.le) (hσ x)
      refine h7.trans (le_of_eq ?_)
      ring
    · simpa only [hG, ite_false] using h6

/-- the exceptional set -/
private def wt_Om (F Λ : Finset P) (σ : P → ℝ) (l : P → ℂ) (t : ℝ) (x : P) : Prop :=
  ∃ r, 1 ≤ r ∧ t * bm F σ x (3 * r) < bm Λ (fun y => ‖l y‖) x r

/-- the ball attached to `y` -/
private theorem wt_ball {A : ℝ} (hA : 1 ≤ A) {F Λ : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    (hg : ∀ x r, 1 ≤ r → bm F σ x r ≤ A * r) (l : P → ℂ) {t : ℝ} (ht : 0 < t)
    (hne : ∃ x ∈ F, ¬ wt_Om F Λ σ l t x) (y : P) :
    ∃ R, 1 ≤ R ∧ bm Λ (fun y => ‖l y‖) y (2 * R) ≤ 32 * t * bm F σ y R ∧
      bm F σ y (2 * R) ≤ 32 * bm F σ y R ∧
      ms F (fun x => 2 / (dst y x + 1) * σ x)
        (fun x => ¬ wt_Om F Λ σ l t x ∧ dst y x ≤ 2 * R) ≤ 136 * A := by
  classical
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image (F.filter fun x => ¬ wt_Om F Λ σ l t x)
    (fun x => dst y x) (by
      obtain ⟨x, hx, hx'⟩ := hne
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hx'⟩⟩)
  rw [Finset.mem_filter] at hx0
  set R0 := max 1 (dst y x0) with hR0
  have h1 : 1 ≤ R0 := le_max_left _ _
  have hd0 : dst y x0 ≤ R0 := le_max_right _ _
  obtain ⟨R, hRR, hdb, hS⟩ := wt_dbl hA hσ hg y h1
  have hR1 : 1 ≤ R := h1.trans hRR
  have hM0 : 0 ≤ bm F σ y R := wt_ms_nonneg hσ _
  have hl0 : ∀ y, 0 ≤ ‖l y‖ := fun y => norm_nonneg _
  have h2R : bm F σ y (2 * R) ≤ 32 * bm F σ y R :=
    (wt_bm_mono hσ y (by linarith)).trans hdb
  refine ⟨R, hR1, ?_, h2R, ?_⟩
  · have h2 := hx0.2
    unfold wt_Om at h2
    push Not at h2
    calc _ ≤ bm Λ (fun y => ‖l y‖) x0 (3 * R) :=
          wt_bm_shift hl0 x0 y (by rw [dst_comm x0 y]; linarith)
      _ ≤ t * bm F σ x0 (3 * (3 * R)) := h2 _ (by linarith)
      _ ≤ t * bm F σ y (16 * R) := by
          gcongr
          exact wt_bm_shift hσ y x0 (by linarith)
      _ ≤ t * (32 * bm F σ y R) := by gcongr
      _ = _ := by ring
  · have h3 : ms F (fun x => 2 / (dst y x + 1) * σ x)
        (fun x => ¬ wt_Om F Λ σ l t x ∧ dst y x ≤ 2 * R) ≤ 4 * wt_S F σ y R0 (2 * R) := by
      unfold wt_S
      rw [wt_ms_eq, wt_ms_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have h0 := dst_nonneg y x
      have h5 := hσ x
      by_cases hG : wt_Om F Λ σ l t x
      · simp only [hG, not_true_eq_false, false_and, ite_false]
        split_ifs <;> positivity
      · by_cases hd : dst y x ≤ 2 * R
        · simp only [hG, hd, not_false_eq_true, and_self, ite_true]
          have h6 := hmin x (Finset.mem_filter.2 ⟨hx, hG⟩)
          have h7 : R0 ≤ 1 + dst y x := max_le (by linarith) (by linarith)
          have h8 : 2 / (dst y x + 1) ≤ 4 / (dst y x + R0) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
          calc _ ≤ 4 / (dst y x + R0) * σ x := by gcongr
            _ = _ := by ring
        · simp [hd]
    have h4 := wt_S_succ hσ y (R := R0) (r := R) (r' := 2 * R) (F := F) (by linarith)
      (by linarith) (by linarith)
    have h5 : bm F σ y (2 * R) / R ≤ 2 * A := by
      rw [div_le_iff₀ (by linarith)]
      linarith [hg y (2 * R) (by linarith)]
    linarith

/-- Chebyshev for the bad part -/
private theorem wt_cheb {F Λ : Finset P} {σ : P → ℝ} (hσ : ∀ x, 0 ≤ σ x) (l : P → ℂ) {t D : ℝ}
    (G : P → Prop) (φ : P → P → ℝ) (hφ0 : ∀ y x, 0 ≤ φ y x)
    (hφ : ∀ y ∈ Λ, l y ≠ 0 → ms F (fun x => φ y x * σ x) G ≤ D) :
    t * ms F σ (fun x => G x ∧ t / 2 < ∑ y ∈ Λ, ‖l y‖ * φ y x) ≤ 2 * D * l1 Λ l := by
  classical
  have h1 : t / 2 * ms F σ (fun x => G x ∧ t / 2 < ∑ y ∈ Λ, ‖l y‖ * φ y x) ≤
      ∑ y ∈ Λ, ‖l y‖ * ms F (fun x => φ y x * σ x) G := by
    have h2 : ∑ y ∈ Λ, ‖l y‖ * ms F (fun x => φ y x * σ x) G =
        ∑ x ∈ F, if G x then (∑ y ∈ Λ, ‖l y‖ * φ y x) * σ x else 0 := by
      simp only [wt_ms_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
      · simp
    rw [h2, wt_ms_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h3 : 0 ≤ ∑ y ∈ Λ, ‖l y‖ * φ y x :=
      Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (hφ0 y x)
    by_cases hG : G x
    · by_cases ht : t / 2 < ∑ y ∈ Λ, ‖l y‖ * φ y x
      · simp only [hG, ht, and_self, ite_true]
        exact mul_le_mul_of_nonneg_right ht.le (hσ x)
      · simp only [hG, ht, and_false, ite_true, ite_false, mul_zero]
        exact mul_nonneg h3 (hσ x)
    · simp [hG]
  have h2 : ∑ y ∈ Λ, ‖l y‖ * ms F (fun x => φ y x * σ x) G ≤ D * l1 Λ l := by
    unfold l1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    by_cases hl : l y = 0
    · simp [hl]
    · rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (hφ y hy hl) (norm_nonneg _)
  linarith

/-- splitting of the transform into the good and the bad part -/
private theorem wt_split (F Λ : Finset P) (σ : P → ℝ) (l : P → ℂ) (Θ : P → ℝ) (h : P → P → ℝ)
    (x : P) : op Θ Λ l x = op Θ F (fun z => (∑ y ∈ Λ, l y * (h y z : ℂ)) * σ z) x +
      ∑ y ∈ Λ, l y * (K Θ x y - op Θ F (fun z => (h y z : ℂ) * σ z) x) := by
  have h1 : op Θ F (fun z => (∑ y ∈ Λ, l y * (h y z : ℂ)) * σ z) x =
      ∑ y ∈ Λ, l y * op Θ F (fun z => (h y z : ℂ) * σ z) x := by
    simp only [op, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  rw [h1, ← Finset.sum_add_distrib]
  unfold op
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `L²(σ)`-boundedness and growth imply the weak (1,1) bound of the maximal truncations -/
private theorem weak_type : ∀ A : ℝ, 1 ≤ A → ∃ C ≥ 1, ∀ (F : Finset P) (σ : P → ℝ), (∀ x, 0 ≤ σ x) →
    (∀ x r, 1 ≤ r → bm F σ x r ≤ A * r) →
    (∀ f g : P → ℂ, ‖B (cst 1) F σ f g‖ ≤ A * nn F σ f * nn F σ g) →
    ∀ (Λ : Finset P) (l : P → ℂ) (t : ℝ), 0 < t →
      t * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) ≤ C * l1 Λ l := by
  classical
  intro A hA
  obtain ⟨Cc, hCc, hcot⟩ := cotlar A hA
  obtain ⟨Cr, hCr, hreg⟩ := ker_reg
  set D := 136 * A + (32 + 4 * Cc) + 64 * Cr * A with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + (256 * Cc + 2 * D), by linarith, fun F σ hσ hg hB Λ l t ht => ?_⟩
  have hcot' := hcot F σ hσ hg hB
  have hN : 0 ≤ l1 Λ l := Finset.sum_nonneg fun y _ => norm_nonneg _
  have hOm : t * ms F σ (wt_Om F Λ σ l t) ≤ l1 Λ l :=
    weak_max F Λ σ (fun y => ‖l y‖) hσ (fun y => norm_nonneg _) t ht
  by_cases hne : ∃ x ∈ F, ¬ wt_Om F Λ σ l t x
  swap
  · push Not at hne
    have h1 : ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) ≤
        ms F σ (wt_Om F Λ σ l t) := wt_ms_mono hσ fun x hx _ => hne x hx
    have h2 : 0 ≤ (256 * Cc + 2 * D) * l1 Λ l := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 ht.le]
  choose R hR1 hRl hRd hRq using wt_ball hA hσ hg l ht hne
  let ρ : P → ℝ := fun x =>
    if h : ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖ then h.choose else 1
  have hρ1 : ∀ x, 1 ≤ ρ x := fun x => by
    simp only [ρ]
    split_ifs with h
    · exact h.choose_spec.1
    · exact le_rfl
  have hρt : ∀ x, (∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) → t < ‖op (cst (ρ x)) Λ l x‖ :=
    fun x h => by
      simp only [ρ, h, dite_true]
      exact h.choose_spec.2
  let g : P → ℂ := fun z => ∑ y ∈ Λ, l y * (wt_h F σ y (R y) z : ℂ)
  let φ : P → P → ℝ := fun y x => ‖K (cst (ρ x)) x y -
    op (cst (ρ x)) F (fun z => (wt_h F σ y (R y) z : ℂ) * σ z) x‖
  have hbad : t * ms F σ (fun x => ¬ wt_Om F Λ σ l t x ∧ t / 2 < ∑ y ∈ Λ, ‖l y‖ * φ y x) ≤
      2 * D * l1 Λ l := by
    refine wt_cheb hσ l _ φ (fun y x => norm_nonneg _) fun y hy hl => ?_
    refine wt_phi hA hCr hreg hσ hg hcot' y (hR1 y) ρ hρ1 ?_ (hRd y) _ (hRq y)
    have h1 : ‖l y‖ ≤ bm Λ (fun y => ‖l y‖) y (2 * R y) := by
      rw [bm, wt_ms_eq]
      have h2 := Finset.single_le_sum
        (f := fun z => if dst y z ≤ 2 * R y then ‖l z‖ else 0) (s := Λ)
        (fun z _ => by split_ifs <;> positivity) hy
      have h3 : dst y y ≤ 2 * R y := by rw [dst_self]; linarith [hR1 y]
      simpa only [h3, ite_true] using h2
    have h4 : 0 < ‖l y‖ := norm_pos_iff.2 hl
    have h5 : 0 < 32 * t * bm F σ y (R y) := by linarith [hRl y]
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h5
  have hgood : t * ms F σ (fun x => ∃ r, 1 ≤ r ∧
      t / 2 < ‖op (cst r) F (fun z => g z * σ z) x‖) ≤ 256 * Cc * l1 Λ l := by
    have h1 := hcot' g (t / 2) (by linarith)
    have h2 : nn F σ g ^ 2 ≤ 64 * t * l1 Λ l := wt_l2 hσ Λ l ht R fun y _ => hRl y
    have h3 : Cc * nn F σ g ^ 2 ≤ Cc * (64 * t * l1 Λ l) := by gcongr
    refine le_of_mul_le_mul_left ?_ ht
    calc _ = 4 * ((t / 2) ^ 2 * ms F σ (fun x => ∃ r, 1 ≤ r ∧
          t / 2 < ‖op (cst r) F (fun z => g z * σ z) x‖)) := by ring
      _ ≤ 4 * (Cc * (64 * t * l1 Λ l)) := by linarith
      _ = _ := by ring
  have hsub : ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) ≤
      ms F σ (fun x => wt_Om F Λ σ l t x ∨ ((∃ r, 1 ≤ r ∧
        t / 2 < ‖op (cst r) F (fun z => g z * σ z) x‖) ∨
        (¬ wt_Om F Λ σ l t x ∧ t / 2 < ∑ y ∈ Λ, ‖l y‖ * φ y x))) := by
    refine wt_ms_mono hσ fun x _ hx => ?_
    by_cases h1 : wt_Om F Λ σ l t x
    · exact Or.inl h1
    · refine Or.inr ?_
      by_contra hcon
      push Not at hcon
      have h2 := hcon.1 (ρ x) (hρ1 x)
      have h3 := hcon.2 h1
      have h4 := hρt x hx
      rw [wt_split F Λ σ l (cst (ρ x)) (fun y => wt_h F σ y (R y)) x] at h4
      have h5 : ‖∑ y ∈ Λ, l y * (K (cst (ρ x)) x y -
          op (cst (ρ x)) F (fun z => (wt_h F σ y (R y) z : ℂ) * σ z) x)‖ ≤
          ∑ y ∈ Λ, ‖l y‖ * φ y x := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun y _ => norm_mul _ _
      have h6 := h4.trans_le (norm_add_le _ _)
      linarith
  have hor1 := wt_ms_or (F := F) hσ (wt_Om F Λ σ l t) (fun x => (∃ r, 1 ≤ r ∧
        t / 2 < ‖op (cst r) F (fun z => g z * σ z) x‖) ∨
        (¬ wt_Om F Λ σ l t x ∧ t / 2 < ∑ y ∈ Λ, ‖l y‖ * φ y x))
  have hor2 := wt_ms_or (F := F) hσ (fun x => ∃ r, 1 ≤ r ∧
        t / 2 < ‖op (cst r) F (fun z => g z * σ z) x‖)
        (fun x => ¬ wt_Om F Λ σ l t x ∧ t / 2 < ∑ y ∈ Λ, ‖l y‖ * φ y x)
  have hall := mul_le_mul_of_nonneg_left (hsub.trans (hor1.trans (add_le_add_right hor2 _))) ht.le
  rw [mul_add, mul_add] at hall
  linarith

end

/-! ### Carleson embedding and adapted martingale differences -/

section

variable {F : Finset P} {m : P → ℝ} {b : P → ℂ} {w : P} {L : ℕ} {tr : ℕ → P → Prop}

private theorem marta_q_succ {w : P} {k : ℕ} {x y : P} (h : q w k x = q w k y) :
    q w (k + 1) x = q w (k + 1) y := by
  simp only [q, Prod.mk.injEq] at h ⊢
  have e : ∀ a : ℤ, a / 2 ^ (k + 1) = a / 2 ^ k / 2 := fun a => by
    rw [pow_succ, Int.ediv_ediv_of_nonneg (by positivity)]
  rw [e, e, e, e, h.1, h.2]
  exact ⟨rfl, rfl⟩

private theorem marta_q_zero {w : P} {x y : P} (h : q w 0 x = q w 0 y) : x = y := by
  simp only [q, Prod.mk.injEq, pow_zero, Int.ediv_one] at h
  exact Prod.ext (by linarith [h.1]) (by linarith [h.2])

open scoped Classical in
private theorem marta_fib {M : Type*} [AddCommMonoid M] (F : Finset P) (w : P) (k : ℕ) (x : P)
    (g : P → M) :
    ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x, g y =
      ∑ c ∈ (F.filter (fun y => q w (k + 1) y = q w (k + 1) x)).image (q w k),
        ∑ y ∈ F with q w k y = c, g y := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := q w k) (t := (F.filter (fun y => q w (k + 1) y = q w (k + 1) x)).image (q w k))
    (fun y hy => Finset.mem_image_of_mem _ hy)]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter] at hz ⊢
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (marta_q_succ h.2).trans hz.2⟩, h.2⟩⟩

private theorem marta_ci_congr {k : ℕ} {x y : P} (h : q w k x = q w k y) (f : P → ℂ) :
    ci F m w k f x = ci F m w k f y := by
  simp only [ci, h]

private theorem marta_cm_congr {k : ℕ} {x y : P} (h : q w k x = q w k y) :
    cm F m w k x = cm F m w k y := by
  simp only [cm, h]

open scoped Classical in
private theorem marta_ms (g : P → ℝ) (k : ℕ) (x : P) :
    ms F g (fun y => q w k y = q w k x) = ∑ y ∈ F with q w k y = q w k x, g y := by
  unfold ms
  congr

open scoped Classical in
private theorem marta_cm (k : ℕ) (x : P) :
    cm F m w k x = ∑ y ∈ F with q w k y = q w k x, m y := marta_ms m k x

private theorem marta_cm_pos (hm : ∀ x ∈ F, 0 < m x) {k : ℕ} {x : P} (hx : x ∈ F) :
    0 < cm F m w k x := by
  classical
  rw [marta_cm]
  exact Finset.sum_pos (fun y hy => hm y (Finset.mem_filter.1 hy).1)
    ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩

private theorem marta_cib {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) {k : ℕ} (hk : k ≤ L)
    {x : P} (hx : x ∈ F) (ht : tr k x) : ci F m w k b x ≠ 0 := by
  have h1 := hS.acc k hk x hx ht
  have h2 := mul_pos hcd (marta_cm_pos (w := w) (k := k) hS.mpos hx)
  exact norm_pos_iff.1 (h2.trans_le h1)

open scoped Classical in
private theorem marta_Ek_sum {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ)
    {k : ℕ} (hk : k ≤ L) {x : P} (hx : x ∈ F) :
    ∑ y ∈ F with q w k y = q w k x, Ek F m b w tr k f y * m y =
      ∑ y ∈ F with q w k y = q w k x, f y * m y := by
  by_cases ht : tr k x
  · have h0 := marta_cib hcd hS hk hx ht
    have h1 : ∀ y ∈ F.filter (fun y => q w k y = q w k x),
        Ek F m b w tr k f y * m y = co F m b w k f x * (b y * m y) := by
      intro y hy
      have hq := (Finset.mem_filter.1 hy).2
      rw [Ek, ite_eq_left ((hS.trcube k y x hq).2 ht), co, co, marta_ci_congr hq, marta_ci_congr hq]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    change ci F m w k f x / ci F m w k b x * ci F m w k b x = ci F m w k f x
    exact div_mul_cancel₀ _ h0
  · refine Finset.sum_congr rfl fun y hy => ?_
    have hq := (Finset.mem_filter.1 hy).2
    rw [Ek, ite_eq_right (fun h => ht ((hS.trcube k y x hq).1 h))]

private theorem marta_E0 {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ) {x : P}
    (hx : x ∈ F) : Ek F m b w tr 0 f x = f x := by
  classical
  have h := marta_Ek_sum hcd hS f (Nat.zero_le L) hx
  have h1 : F.filter (fun y => q w 0 y = q w 0 x) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => marta_q_zero h.2, fun h => by subst h; exact ⟨hx, rfl⟩⟩
  rw [h1, Finset.sum_singleton, Finset.sum_singleton] at h
  exact mul_right_cancel₀ (by exact_mod_cast (hS.mpos x hx).ne') h

private theorem marta_nn_sq (hm : ∀ x ∈ F, 0 < m x) (f : P → ℂ) :
    nn F m f ^ 2 = ∑ x ∈ F, ‖f x‖ ^ 2 * m x :=
  Real.sq_sqrt (Finset.sum_nonneg fun x hx => mul_nonneg (sq_nonneg _) (hm x hx).le)

/-- Cauchy–Schwarz -/
private theorem marta_cs {s : Finset P} (hm : ∀ x ∈ s, 0 < m x) (f : P → ℂ) :
    (∑ x ∈ s, ‖f x‖ * m x) ^ 2 ≤ (∑ x ∈ s, ‖f x‖ ^ 2 * m x) * ∑ x ∈ s, m x := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun x hx => mul_nonneg (sq_nonneg _) (hm x hx).le) (fun x hx => (hm x hx).le)
    fun x _ => le_of_eq ?_
  ring

open scoped Classical in
private theorem marta_ci_le (hm : ∀ x ∈ F, 0 < m x) (k : ℕ) (f : P → ℂ) (x : P) :
    ‖ci F m w k f x‖ ≤ ∑ y ∈ F with q w k y = q w k x, ‖f y‖ * m y := by
  unfold ci
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm y (Finset.mem_filter.1 hy).1).le]

private theorem marta_top {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ) {x : P}
    (hx : x ∈ F) : ‖co F m b w L f x‖ * √(∑ y ∈ F, m y) ≤ cd⁻¹ * nn F m f := by
  classical
  have hM : 0 < ∑ y ∈ F, m y := Finset.sum_pos hS.mpos ⟨x, hx⟩
  have hF : F.filter (fun y => q w L y = q w L x) = F :=
    Finset.filter_true_of_mem fun y hy => hS.top y hy x hx
  have h1 := hS.acc L le_rfl x hx (hS.trtop x hx)
  have h2 := marta_ci_le (w := w) hS.mpos L f x
  rw [hF] at h2
  have h3 : cm F m w L x = ∑ y ∈ F, m y := by
    rw [marta_cm, hF]
  rw [h3] at h1
  have h4 : ∑ y ∈ F, ‖f y‖ * m y ≤ nn F m f * √(∑ y ∈ F, m y) := by
    refine (Real.le_sqrt_of_sq_le (marta_cs hS.mpos f)).trans (le_of_eq ?_)
    exact Real.sqrt_mul (Finset.sum_nonneg fun x hx =>
      mul_nonneg (sq_nonneg _) (hS.mpos x hx).le) _
  have h5 : 0 < cd * ∑ y ∈ F, m y := mul_pos hcd hM
  have h6 : √(∑ y ∈ F, m y) * √(∑ y ∈ F, m y) = ∑ y ∈ F, m y := Real.mul_self_sqrt hM.le
  rw [co, norm_div, div_mul_eq_mul_div, div_le_iff₀ (h5.trans_le h1)]
  have h7 : 0 ≤ nn F m f := Real.sqrt_nonneg _
  calc ‖ci F m w L f x‖ * √(∑ y ∈ F, m y)
      ≤ (nn F m f * √(∑ y ∈ F, m y)) * √(∑ y ∈ F, m y) :=
        mul_le_mul_of_nonneg_right (h2.trans h4) (Real.sqrt_nonneg _)
    _ = cd⁻¹ * nn F m f * (cd * ∑ y ∈ F, m y) := by
        rw [mul_assoc, h6]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- one step of the Bellman induction -/
private theorem marta_step {A S N H M μ a u : ℝ} (hA : 0 < A) (hM : 0 < M) (hμ : 0 ≤ μ)
    (ha : 0 ≤ a) (hle : μ + a ≤ A * M) (hu : 0 ≤ u) (huH : u ≤ H)
    (h : S ≤ 4 * A * N - 4 * A ^ 2 * (H ^ 2 / (A * M + μ))) :
    S + a * (u / M) ^ 2 ≤ 4 * A * N - 4 * A ^ 2 * (H ^ 2 / (A * M + (μ + a))) := by
  have hAM : 0 < A * M := mul_pos hA hM
  have h1 : 0 < A * M + μ := by linarith
  have h2 : 0 < A * M + (μ + a) := by linarith
  have h3 : a * (u / M) ^ 2 ≤ a * (H / M) ^ 2 := by gcongr
  have h4 : (A * M + μ) * (A * M + (μ + a)) ≤ (2 * (A * M)) * (2 * (A * M)) := by
    apply mul_le_mul <;> linarith
  have h5 : 4 * A ^ 2 * (H ^ 2 / (A * M + μ)) - 4 * A ^ 2 * (H ^ 2 / (A * M + (μ + a))) =
      4 * A ^ 2 * (H ^ 2 * a) / ((A * M + μ) * (A * M + (μ + a))) := by
    field_simp
    ring
  have h6 : a * (H / M) ^ 2 = 4 * A ^ 2 * (H ^ 2 * a) / ((2 * (A * M)) * (2 * (A * M))) := by
    field_simp
    ring
  have h7 : a * (H / M) ^ 2 ≤
      4 * A ^ 2 * (H ^ 2 * a) / ((A * M + μ) * (A * M + (μ + a))) := by
    rw [h6]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos h1 h2) h4
  linarith

open scoped Classical in
private theorem marta_bell (hm : ∀ x ∈ F, 0 < m x) (θ : ℕ → P → ℝ) (hθ : ∀ j x, 0 ≤ θ j x) (A : ℝ)
    (hA : 0 < A) (hp : ∀ k ≤ L, ∀ x ∈ F, ∑ j ∈ Finset.range (k + 1),
      ms F (fun y => θ j y * m y) (fun y => q w k y = q w k x) ≤ A * cm F m w k x) (h : P → ℂ) :
    ∀ k ≤ L, ∀ x ∈ F, ∑ y ∈ F with q w k y = q w k x,
      ∑ j ∈ Finset.range (k + 1), θ j y * (‖ci F m w j h y‖ / cm F m w j y) ^ 2 * m y ≤
      4 * A * (∑ y ∈ F with q w k y = q w k x, ‖h y‖ ^ 2 * m y) -
      4 * A ^ 2 * ((∑ y ∈ F with q w k y = q w k x, ‖h y‖ * m y) ^ 2 /
        (A * cm F m w k x + ∑ y ∈ F with q w k y = q w k x,
          ∑ j ∈ Finset.range (k + 1), θ j y * m y)) := by
  have key : ∀ k ≤ L, ∀ x ∈ F, ∑ y ∈ F with q w k y = q w k x,
      ∑ j ∈ Finset.range k, θ j y * (‖ci F m w j h y‖ / cm F m w j y) ^ 2 * m y ≤
      4 * A * (∑ y ∈ F with q w k y = q w k x, ‖h y‖ ^ 2 * m y) -
      4 * A ^ 2 * ((∑ y ∈ F with q w k y = q w k x, ‖h y‖ * m y) ^ 2 /
        (A * cm F m w k x + ∑ y ∈ F with q w k y = q w k x,
          ∑ j ∈ Finset.range k, θ j y * m y)) →
      ∑ y ∈ F with q w k y = q w k x,
      ∑ j ∈ Finset.range (k + 1), θ j y * (‖ci F m w j h y‖ / cm F m w j y) ^ 2 * m y ≤
      4 * A * (∑ y ∈ F with q w k y = q w k x, ‖h y‖ ^ 2 * m y) -
      4 * A ^ 2 * ((∑ y ∈ F with q w k y = q w k x, ‖h y‖ * m y) ^ 2 /
        (A * cm F m w k x + ∑ y ∈ F with q w k y = q w k x,
          ∑ j ∈ Finset.range (k + 1), θ j y * m y)) := by
    intro k hk x hx hyp
    have hnn : ∀ j, ∀ y ∈ F, 0 ≤ θ j y * m y := fun j y hy => mul_nonneg (hθ j y) (hm y hy).le
    have e1 : ∑ y ∈ F with q w k y = q w k x, ∑ j ∈ Finset.range (k + 1), θ j y * m y =
        ∑ y ∈ F with q w k y = q w k x, ∑ j ∈ Finset.range k, θ j y * m y +
          ∑ y ∈ F with q w k y = q w k x, θ k y * m y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_range_succ _ _
    have e2 : ∑ y ∈ F with q w k y = q w k x, ∑ j ∈ Finset.range (k + 1),
        θ j y * (‖ci F m w j h y‖ / cm F m w j y) ^ 2 * m y =
        ∑ y ∈ F with q w k y = q w k x, ∑ j ∈ Finset.range k,
          θ j y * (‖ci F m w j h y‖ / cm F m w j y) ^ 2 * m y +
          (∑ y ∈ F with q w k y = q w k x, θ k y * m y) *
            (‖ci F m w k h x‖ / cm F m w k x) ^ 2 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hq := (Finset.mem_filter.1 hy).2
      rw [Finset.sum_range_succ, marta_ci_congr hq, marta_cm_congr hq]
      ring
    have e3 := hp k hk x hx
    simp only [marta_ms] at e3
    rw [Finset.sum_comm, e1] at e3
    rw [e1, e2]
    exact marta_step hA (marta_cm_pos hm hx)
      (Finset.sum_nonneg fun y hy => Finset.sum_nonneg fun j _ =>
        hnn j y (Finset.mem_filter.1 hy).1)
      (Finset.sum_nonneg fun y hy => hnn k y (Finset.mem_filter.1 hy).1) e3 (norm_nonneg _)
      (marta_ci_le hm k h x) hyp
  intro k
  induction k with
  | zero =>
    intro hk x hx
    refine key 0 hk x hx ?_
    have h1 := marta_cs (s := F.filter (fun y => q w 0 y = q w 0 x))
      (fun y hy => hm y (Finset.mem_filter.1 hy).1) h
    have h2 : 0 < cm F m w 0 x := marta_cm_pos hm hx
    rw [← marta_cm (m := m)] at h1
    simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, add_zero]
    rw [sub_nonneg]
    have h3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h2).2 h1) (by positivity : 0 ≤ 4 * A)
    refine le_trans (le_of_eq ?_) h3
    field_simp
  | succ k ih =>
    intro hk x hx
    refine key (k + 1) hk x hx ?_
    rw [marta_cm]
    simp only [marta_fib F w k x]
    rw [Finset.mul_sum (a := A), ← Finset.sum_add_distrib]
    have hc : ∀ c ∈ (F.filter (fun y => q w (k + 1) y = q w (k + 1) x)).image (q w k),
        ∃ z ∈ F, q w k z = c := by
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨z, (Finset.mem_filter.1 hz).1, rfl⟩
    have hT := Finset.sq_sum_div_le_sum_sq_div
      ((F.filter (fun y => q w (k + 1) y = q w (k + 1) x)).image (q w k))
      (fun c => ∑ y ∈ F with q w k y = c, ‖h y‖ * m y)
      (g := fun c => A * (∑ y ∈ F with q w k y = c, m y) +
        ∑ y ∈ F with q w k y = c, ∑ j ∈ Finset.range (k + 1), θ j y * m y) (by
        intro c hcc
        obtain ⟨z, hz, rfl⟩ := hc c hcc
        rw [← marta_cm]
        exact add_pos_of_pos_of_nonneg (mul_pos hA (marta_cm_pos hm hz))
          (Finset.sum_nonneg fun y hy => Finset.sum_nonneg fun j _ =>
            mul_nonneg (hθ j y) (hm y (Finset.mem_filter.1 hy).1).le))
    refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left hT (by positivity)) _)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun c hcc => ?_
    obtain ⟨z, hz, rfl⟩ := hc c hcc
    rw [← marta_cm (m := m)]
    exact ih (Nat.le_of_succ_le hk) z hz

/-- dyadic Carleson embedding -/
private theorem carleson (hm : ∀ x ∈ F, 0 < m x) (htop : ∀ x ∈ F, ∀ y ∈ F, q w L x = q w L y)
    (θ : ℕ → P → ℝ) (hθ : ∀ j x, 0 ≤ θ j x) (A : ℝ) (hA : 0 ≤ A)
    (hp : ∀ k ≤ L, ∀ x ∈ F, ∑ j ∈ Finset.range (k + 1),
      ms F (fun y => θ j y * m y) (fun y => q w k y = q w k x) ≤ A * cm F m w k x) (h : P → ℂ) :
    ∑ j ∈ Finset.range (L + 1), ∑ y ∈ F, θ j y * (‖ci F m w j h y‖ / cm F m w j y) ^ 2 * m y
      ≤ 4 * A * nn F m h ^ 2 := by
  classical
  have main : ∀ A' : ℝ, 0 < A' → A ≤ A' → ∑ j ∈ Finset.range (L + 1), ∑ y ∈ F,
      θ j y * (‖ci F m w j h y‖ / cm F m w j y) ^ 2 * m y ≤ 4 * A' * nn F m h ^ 2 := by
    intro A' hA' hAA
    rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [Finset.sum_empty, Finset.sum_const_zero]
      positivity
    have h1 := marta_bell (L := L) (w := w) hm θ hθ A' hA' (fun k hk x hx => (hp k hk x hx).trans
      (mul_le_mul_of_nonneg_right hAA (marta_cm_pos hm hx).le)) h L le_rfl x hx
    have hF : F.filter (fun y => q w L y = q w L x) = F :=
      Finset.filter_true_of_mem fun y hy => htop y hy x hx
    rw [hF, ← marta_nn_sq hm, Finset.sum_comm] at h1
    refine h1.trans (sub_le_self _ ?_)
    have h2 : 0 < cm F m w L x := marta_cm_pos hm hx
    have h3 : 0 ≤ ∑ y ∈ F, ∑ j ∈ Finset.range (L + 1), θ j y * m y :=
      Finset.sum_nonneg fun y hy => Finset.sum_nonneg fun j _ => mul_nonneg (hθ j y) (hm y hy).le
    positivity
  have hlim : Tendsto (fun e : ℝ => 4 * (A + e) * nn F m h ^ 2) (𝓝[>] 0)
      (𝓝 (4 * (A + 0) * nn F m h ^ 2)) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  exact main (A + e) (by linarith) (by linarith)
private theorem mart_decomp {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ) :
    (∀ x ∈ F, f x = co F m b w L f x * b x + ∑ k ∈ Finset.range L, Dk F m b w tr k f x) ∧
    ∀ x ∈ F, ‖co F m b w L f x‖ * √(∑ y ∈ F, m y) ≤ cd⁻¹ * nn F m f := by
  refine ⟨fun x hx => ?_, fun x hx => marta_top hcd hS f hx⟩
  have h1 : ∑ k ∈ Finset.range L, Dk F m b w tr k f x =
      Ek F m b w tr 0 f x - Ek F m b w tr L f x :=
    Finset.sum_range_sub' (fun k => Ek F m b w tr k f x) L
  have h2 : Ek F m b w tr L f x = co F m b w L f x * b x := ite_eq_left (hS.trtop x hx)
  rw [h1, marta_E0 hcd hS f hx, h2]
  ring
open scoped Classical in
private theorem mart_zero {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ) {k : ℕ}
    (hk : k < L) {x : P} (hx : x ∈ F) :
    ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x, Dk F m b w tr k f y * m y = 0 := by
  have h1 := marta_Ek_sum hcd hS f (Nat.succ_le_of_lt hk) hx
  have h2 : ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x, Ek F m b w tr k f y * m y =
      ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x, f y * m y := by
    rw [marta_fib, marta_fib]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
    exact marta_Ek_sum hcd hS f hk.le (Finset.mem_filter.1 hz).1
  simp only [Dk, sub_mul, Finset.sum_sub_distrib]
  rw [h2, h1, sub_self]

end

/-! ### Square functions -/

section

variable {F : Finset P} {m : P → ℝ} {b : P → ℂ} {w : P} {L : ℕ} {tr : ℕ → P → Prop}
private lemma martb_nest {w : P} {k n : ℕ} (h : k ≤ n) {x y : P} (e : q w k x = q w k y) :
    q w n x = q w n y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [q, Prod.mk.injEq] at e ⊢
  have hp : (0 : ℤ) ≤ 2 ^ k := by positivity
  simp only [pow_add, ← Int.ediv_ediv_of_nonneg hp]
  exact ⟨by rw [e.1], by rw [e.2]⟩
private lemma martb_zero {w : P} {x y : P} (e : q w 0 x = q w 0 y) : x = y := by
  simp only [q, Prod.mk.injEq, pow_zero, Int.ediv_one] at e
  exact Prod.ext (by linarith [e.1]) (by linarith [e.2])
private lemma martb_cm (F : Finset P) (m : P → ℝ) (w : P) (k : ℕ) (x : P) :
    cm F m w k x = ∑ y ∈ F with q w k y = q w k x, m y := by
  unfold cm ms
  congr!
private lemma martb_cmpos (hm : ∀ x ∈ F, 0 < m x) (k : ℕ) {x : P} (hx : x ∈ F) :
    0 < cm F m w k x := by
  rw [martb_cm]
  exact Finset.sum_pos (fun y hy => hm y (Finset.mem_filter.1 hy).1)
    ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
private lemma martb_cmcg {k : ℕ} {x y : P} (e : q w k x = q w k y) :
    cm F m w k x = cm F m w k y := by simp only [martb_cm, e]
private lemma martb_cicg {k : ℕ} {x y : P} (h : P → ℂ) (e : q w k x = q w k y) :
    ci F m w k h x = ci F m w k h y := by simp only [ci, e]
private lemma martb_cocg {k : ℕ} {x y : P} (h : P → ℂ) (e : q w k x = q w k y) :
    co F m b w k h x = co F m b w k h y := by simp only [co, martb_cicg _ e]
private lemma martb_fib (w : P) (k : ℕ) (A B : P → ℝ)
    (h : ∀ x ∈ F, ∑ y ∈ F with q w k y = q w k x, A y ≤ ∑ y ∈ F with q w k y = q w k x, B y) :
    ∑ y ∈ F, A y ≤ ∑ y ∈ F, B y := by
  have hm : ∀ x ∈ F, q w k x ∈ F.image (q w k) := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm A, ← Finset.sum_fiberwise_of_maps_to hm B]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
  exact h x hx
private lemma martb_fibC (w : P) (k : ℕ) (A B : P → ℂ)
    (h : ∀ x ∈ F, ∑ y ∈ F with q w k y = q w k x, A y = ∑ y ∈ F with q w k y = q w k x, B y) :
    ∑ y ∈ F, A y = ∑ y ∈ F, B y := by
  have hm : ∀ x ∈ F, q w k x ∈ F.image (q w k) := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm A, ← Finset.sum_fiberwise_of_maps_to hm B]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
  exact h x hx
/-- averages -/
private def martb_u (F : Finset P) (m : P → ℝ) (w : P) (k : ℕ) (h : P → ℂ) (x : P) : ℂ :=
  ci F m w k h x / (cm F m w k x : ℂ)
private lemma martb_ucg {k : ℕ} {x y : P} (h : P → ℂ) (e : q w k x = q w k y) :
    martb_u F m w k h x = martb_u F m w k h y := by
  simp only [martb_u, martb_cicg _ e, martb_cmcg e]
private lemma martb_proj (hm : ∀ x ∈ F, 0 < m x) (k : ℕ) (h v : P → ℂ)
    (hv : ∀ x ∈ F, ∀ y ∈ F, q w k x = q w k y → v x = v y) :
    ∑ y ∈ F, martb_u F m w k h y * v y * m y = ∑ y ∈ F, h y * v y * m y := by
  refine martb_fibC w k _ _ fun x hx => ?_
  have h1 : ∑ y ∈ F with q w k y = q w k x, martb_u F m w k h y * v y * m y =
      ∑ y ∈ F with q w k y = q w k x, martb_u F m w k h x * v x * m y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hy, e⟩ := Finset.mem_filter.1 hy
    rw [martb_ucg h e, hv y hy x hx e]
  have h2 : ∑ y ∈ F with q w k y = q w k x, h y * v y * m y =
      ∑ y ∈ F with q w k y = q w k x, v x * (h y * m y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hy, e⟩ := Finset.mem_filter.1 hy
    rw [hv y hy x hx e]; ring
  have h3 : (cm F m w k x : ℂ) = ∑ y ∈ F with q w k y = q w k x, (m y : ℂ) := by
    rw [martb_cm]; push_cast; rfl
  have h4 : (cm F m w k x : ℂ) ≠ 0 := by exact_mod_cast (martb_cmpos hm k hx).ne'
  rw [h1, h2, ← Finset.mul_sum, ← Finset.mul_sum, ← h3]
  change _ = v x * ci F m w k h x
  unfold martb_u
  field_simp
private lemma martb_u0 (hm : ∀ x ∈ F, 0 < m x) (h : P → ℂ) {x : P} (hx : x ∈ F) :
    martb_u F m w 0 h x = h x := by
  have e : (F.filter fun y => q w 0 y = q w 0 x) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hy => martb_zero hy.2, fun hy => by subst hy; exact ⟨hx, rfl⟩⟩
  have h4 : (m x : ℂ) ≠ 0 := by exact_mod_cast (hm x hx).ne'
  unfold martb_u
  rw [martb_cm, ci, e, Finset.sum_singleton, Finset.sum_singleton]
  field_simp
private lemma martb_ptsq (a c : ℂ) (t : ℝ) :
    ‖a - c‖ ^ 2 * t = ‖a‖ ^ 2 * t + ‖c‖ ^ 2 * t - 2 * (a * conj c * t).re := by
  have := Complex.normSq_sub a c
  simp only [Complex.normSq_eq_norm_sq] at this
  rw [this, Complex.re_mul_ofReal]; ring
private lemma martb_step (hm : ∀ x ∈ F, 0 < m x) (k : ℕ) (h : P → ℂ) :
    ∑ y ∈ F, ‖martb_u F m w k h y - martb_u F m w (k + 1) h y‖ ^ 2 * m y =
      ∑ y ∈ F, ‖martb_u F m w k h y‖ ^ 2 * m y -
        ∑ y ∈ F, ‖martb_u F m w (k + 1) h y‖ ^ 2 * m y := by
  have h1 := martb_proj (w := w) hm k h (fun y => conj (martb_u F m w (k + 1) h y))
    fun x _ y _ e => by rw [martb_ucg h (martb_nest k.le_succ e)]
  have h2 := martb_proj (w := w) hm (k + 1) h (fun y => conj (martb_u F m w (k + 1) h y))
    fun x _ y _ e => by rw [martb_ucg h e]
  have h3 := congrArg Complex.re (h1.trans h2.symm)
  simp only [Complex.re_sum] at h3
  have h4 : ∀ y ∈ F, (martb_u F m w (k + 1) h y * conj (martb_u F m w (k + 1) h y) * m y).re =
      ‖martb_u F m w (k + 1) h y‖ ^ 2 * m y := fun y _ => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Finset.sum_congr rfl h4] at h3
  simp only [martb_ptsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h3]; ring
private lemma martb_M (hm : ∀ x ∈ F, 0 < m x) (n : ℕ) (h : P → ℂ) :
    ∑ k ∈ Finset.range n, ∑ y ∈ F,
      ‖martb_u F m w k h y - martb_u F m w (k + 1) h y‖ ^ 2 * m y ≤ ∑ y ∈ F, ‖h y‖ ^ 2 * m y := by
  simp only [martb_step hm]
  rw [Finset.sum_range_sub']
  have h0 : ∑ y ∈ F, ‖martb_u F m w 0 h y‖ ^ 2 * m y = ∑ y ∈ F, ‖h y‖ ^ 2 * m y :=
    Finset.sum_congr rfl fun y hy => by rw [martb_u0 hm h hy]
  have h1 : 0 ≤ ∑ y ∈ F, ‖martb_u F m w n h y‖ ^ 2 * m y :=
    Finset.sum_nonneg fun y hy => mul_nonneg (sq_nonneg _) (hm y hy).le
  linarith
private lemma martb_filt {w : P} {k n : ℕ} (hk : k ≤ n) {x y : P} (e : q w n y = q w n x) :
    ((F.filter fun z => q w n z = q w n x).filter fun z => q w k z = q w k y) =
      F.filter fun z => q w k z = q w k y := by
  ext z
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (martb_nest hk h.2).trans e⟩, h.2⟩⟩
private lemma martb_uloc {k n : ℕ} (hk : k ≤ n) (h : P → ℂ) {x y : P} (e : q w n y = q w n x) :
    martb_u (F.filter fun z => q w n z = q w n x) m w k h y = martb_u F m w k h y := by
  simp only [martb_u, martb_cm, ci, martb_filt hk e]
private lemma martb_Mloc (hm : ∀ x ∈ F, 0 < m x) (n : ℕ) (h : P → ℂ) (x : P) :
    ∑ k ∈ Finset.range n, ∑ y ∈ F with q w n y = q w n x,
      ‖martb_u F m w k h y - martb_u F m w (k + 1) h y‖ ^ 2 * m y ≤
        ∑ y ∈ F with q w n y = q w n x, ‖h y‖ ^ 2 * m y := by
  refine le_trans (le_of_eq ?_) (martb_M (w := w) (F := F.filter fun z => q w n z = q w n x)
    (fun y hy => hm y (Finset.mem_filter.1 hy).1) n h)
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun y hy => ?_
  have hk := Finset.mem_range.1 hk
  have e := (Finset.mem_filter.1 hy).2
  rw [martb_uloc hk.le h e, martb_uloc hk h e]
private lemma martb_nnsq (hm : ∀ x ∈ F, 0 < m x) (f : P → ℂ) :
    nn F m f ^ 2 = ∑ x ∈ F, ‖f x‖ ^ 2 * m x :=
  Real.sq_sqrt (Finset.sum_nonneg fun y hy => mul_nonneg (sq_nonneg _) (hm y hy).le)
private lemma martb_carl (hm : ∀ x ∈ F, 0 < m x) (htop : ∀ x ∈ F, ∀ y ∈ F, q w L x = q w L y)
    (θ : ℕ → P → ℝ) (hθ : ∀ j x, 0 ≤ θ j x)
    (hp : ∀ n ≤ L, ∀ x ∈ F, ∑ k ∈ Finset.range n, ∑ y ∈ F with q w n y = q w n x, θ k y * m y ≤
      ∑ y ∈ F with q w n y = q w n x, m y) (h : P → ℂ) :
    ∑ k ∈ Finset.range L, ∑ y ∈ F, θ k y * ‖martb_u F m w (k + 1) h y‖ ^ 2 * m y ≤
      4 * ∑ y ∈ F, ‖h y‖ ^ 2 * m y := by
  have key := carleson hm htop (fun j x => if j = 0 then 0 else θ (j - 1) x)
    (fun j x => by split_ifs; exacts [le_rfl, hθ _ _]) 1 zero_le_one
    (fun n hn x hx => by
      rw [Finset.sum_range_succ', martb_cm, one_mul]
      refine le_trans (le_of_eq ?_) (hp n hn x hx)
      simp only [ms, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        ite_true, zero_mul, Finset.sum_const_zero, add_zero]) h
  rw [Finset.sum_range_succ', martb_nnsq hm, mul_one] at key
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        ite_true, zero_mul, Finset.sum_const_zero, add_zero] at key
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y hy => ?_
  rw [martb_u, norm_div, Complex.norm_real, Real.norm_of_nonneg (martb_cmpos hm _ hy).le]
private lemma martb_trmono {cd : ℝ} (hS : Sys F m b cd w L tr) {k n : ℕ} (h : k ≤ n) {x : P}
    (ht : tr k x) : tr n x := by
  induction n, h using Nat.le_induction with
  | base => exact ht
  | succ n _ ih => exact hS.trup _ _ ih
private lemma martb_co (hm : ∀ x ∈ F, 0 < m x) (k : ℕ) (h : P → ℂ) {x : P} (hx : x ∈ F) :
    co F m b w k h x = martb_u F m w k h x / martb_u F m w k b x := by
  have h4 : (cm F m w k x : ℂ) ≠ 0 := by exact_mod_cast (martb_cmpos hm k hx).ne'
  unfold co martb_u
  rw [div_div_div_cancel_right₀ h4]
private lemma martb_acc {cd : ℝ} (hS : Sys F m b cd w L tr) {k : ℕ} (hk : k ≤ L) {x : P}
    (hx : x ∈ F) (ht : tr k x) : cd ≤ ‖martb_u F m w k b x‖ := by
  have h4 := martb_cmpos (w := w) hS.mpos k hx
  rw [martb_u, norm_div, Complex.norm_real, Real.norm_of_nonneg h4.le, le_div_iff₀ h4]
  exact hS.acc k hk x hx ht
private lemma martb_alg {cd : ℝ} (hcd : 0 < cd) {a a' β β' : ℂ} (h : cd ≤ ‖β‖) (h' : cd ≤ ‖β'‖) :
    ‖a / β - a' / β'‖ ^ 2 ≤ 2 * cd⁻¹ ^ 2 * ‖a - a'‖ ^ 2 +
      2 * cd⁻¹ ^ 4 * (‖β - β'‖ ^ 2 * ‖a'‖ ^ 2) := by
  have h1 : β ≠ 0 := norm_pos_iff.1 (hcd.trans_le h)
  have h2 : β' ≠ 0 := norm_pos_iff.1 (hcd.trans_le h')
  have e : a / β - a' / β' = (a - a') * β⁻¹ + a' * (β' - β) * (β⁻¹ * β'⁻¹) := by
    field_simp; ring
  have i1 : ‖β⁻¹‖ ≤ cd⁻¹ := by rw [norm_inv]; exact inv_anti₀ hcd h
  have i2 : ‖β'⁻¹‖ ≤ cd⁻¹ := by rw [norm_inv]; exact inv_anti₀ hcd h'
  have hc : 0 < cd⁻¹ := inv_pos.2 hcd
  have h3 : ‖a / β - a' / β'‖ ≤ ‖a - a'‖ * cd⁻¹ + ‖a'‖ * ‖β - β'‖ * (cd⁻¹ * cd⁻¹) := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_sub_rev β' β]
    gcongr
  calc _ ≤ (‖a - a'‖ * cd⁻¹ + ‖a'‖ * ‖β - β'‖ * (cd⁻¹ * cd⁻¹)) ^ 2 := by gcongr
    _ ≤ 2 * (‖a - a'‖ * cd⁻¹) ^ 2 + 2 * (‖a'‖ * ‖β - β'‖ * (cd⁻¹ * cd⁻¹)) ^ 2 := by
      linarith [sq_nonneg (‖a - a'‖ * cd⁻¹ - ‖a'‖ * ‖β - β'‖ * (cd⁻¹ * cd⁻¹))]
    _ = _ := by ring
open scoped Classical in
private def martb_th (tr : ℕ → P → Prop) (k : ℕ) (y : P) : ℝ :=
  if ¬ tr k y ∧ tr (k + 1) y then 1 else 0
private lemma martb_th_nonneg (k : ℕ) (y : P) : 0 ≤ martb_th tr k y := by
  unfold martb_th; split_ifs <;> norm_num
open scoped Classical in
private lemma martb_th_sum {cd : ℝ} (hS : Sys F m b cd w L tr) (n : ℕ) (y : P) :
    ∑ k ∈ Finset.range n, martb_th tr k y ≤ 1 := by
  have e : ∀ k, martb_th tr k y = (if tr (k + 1) y then 1 else 0) - (if tr k y then 1 else 0) := by
    intro k
    have := hS.trup k y
    unfold martb_th
    by_cases h1 : tr k y
    · simp [h1, this h1]
    · by_cases h2 : tr (k + 1) y <;> simp [h1, h2]
  simp only [e]
  rw [Finset.sum_range_sub (fun k => if tr k y then (1 : ℝ) else 0)]
  split_ifs <;> norm_num
private lemma martb_th_le {cd : ℝ} (hS : Sys F m b cd w L tr) (S : Finset P) (hSF : S ⊆ F) (n : ℕ)
    (g : P → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ k ∈ Finset.range n, ∑ y ∈ S, martb_th tr k y * g y * m y ≤ ∑ y ∈ S, g y * m y := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y hy => ?_
  simp only [mul_assoc]
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg (hg y) (hS.mpos y (hSF hy)).le) (martb_th_sum hS n y)
open scoped Classical in
/-- square function majorant -/
private def martb_T (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (tr : ℕ → P → Prop) (k : ℕ)
    (g h : P → ℂ) (y : P) : ℝ :=
  if tr k y then ‖co F m b w k g y - co F m b w (k + 1) g y‖ ^ 2
  else if tr (k + 1) y then 2 * ‖h y‖ ^ 2 + 2 * ‖co F m b w (k + 1) g y‖ ^ 2 else 0
private lemma martb_T_le {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (g h : P → ℂ) {k : ℕ}
    (hk : k < L) {y : P} (hy : y ∈ F) :
    martb_T F m b w tr k g h y ≤
      2 * cd⁻¹ ^ 2 * ‖martb_u F m w k g y - martb_u F m w (k + 1) g y‖ ^ 2 +
      2 * cd⁻¹ ^ 4 * (‖martb_u F m w k b y - martb_u F m w (k + 1) b y‖ ^ 2 *
        ‖martb_u F m w (k + 1) g y‖ ^ 2) + 2 * (martb_th tr k y * ‖h y‖ ^ 2) +
      2 * cd⁻¹ ^ 2 * (martb_th tr k y * ‖martb_u F m w (k + 1) g y‖ ^ 2) := by
  have hc : 0 < cd⁻¹ := inv_pos.2 hcd
  have hθ := martb_th_nonneg (tr := tr) k y
  have p1 : 0 ≤ 2 * cd⁻¹ ^ 2 * ‖martb_u F m w k g y - martb_u F m w (k + 1) g y‖ ^ 2 := by
    positivity
  have p2 : 0 ≤ 2 * cd⁻¹ ^ 4 * (‖martb_u F m w k b y - martb_u F m w (k + 1) b y‖ ^ 2 *
        ‖martb_u F m w (k + 1) g y‖ ^ 2) := by positivity
  have p3 : 0 ≤ 2 * (martb_th tr k y * ‖h y‖ ^ 2) := by positivity
  have p4 : 0 ≤ 2 * cd⁻¹ ^ 2 * (martb_th tr k y * ‖martb_u F m w (k + 1) g y‖ ^ 2) := by
    positivity
  by_cases h1 : tr k y
  · have a1 := martb_acc hS hk.le hy h1
    have a2 := martb_acc hS hk hy (hS.trup _ _ h1)
    have := martb_alg (a := martb_u F m w k g y) (a' := martb_u F m w (k + 1) g y) hcd a1 a2
    rw [martb_T, ite_eq_left h1, martb_co hS.mpos k g hy, martb_co hS.mpos (k + 1) g hy]
    linarith
  · by_cases h2 : tr (k + 1) y
    · have a2 := martb_acc hS hk hy h2
      have e : martb_th tr k y = 1 := by rw [martb_th, ite_eq_left ⟨h1, h2⟩]
      rw [e] at p3 p4 ⊢
      rw [martb_T, ite_eq_right h1, ite_eq_left h2, martb_co hS.mpos (k + 1) g hy, norm_div,
        div_eq_mul_inv]
      have i2 : ‖martb_u F m w (k + 1) b y‖⁻¹ ≤ cd⁻¹ := inv_anti₀ hcd a2
      have : (‖martb_u F m w (k + 1) g y‖ * ‖martb_u F m w (k + 1) b y‖⁻¹) ^ 2 ≤
        (‖martb_u F m w (k + 1) g y‖ * cd⁻¹) ^ 2 := by gcongr
      rw [mul_pow _ cd⁻¹] at this
      linarith
    · rw [martb_T, ite_eq_right h1, ite_eq_right h2]
      linarith
private lemma martb_AB {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (g h : P → ℂ) :
    ∑ k ∈ Finset.range L, ∑ y ∈ F, martb_T F m b w tr k g h y * m y ≤
      (10 * cd⁻¹ ^ 2 + 8 * cd⁻¹ ^ 4) * (∑ y ∈ F, ‖g y‖ ^ 2 * m y) +
        2 * ∑ y ∈ F, ‖h y‖ ^ 2 * m y := by
  have hm := hS.mpos
  have s1 := martb_M (w := w) hm L g
  have s2 := martb_carl hm hS.top
    (fun k y => ‖martb_u F m w k b y - martb_u F m w (k + 1) b y‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun n _ x _ => (martb_Mloc hm n b x).trans (Finset.sum_le_sum fun y hy =>
      mul_le_of_le_one_left (hm y (Finset.mem_filter.1 hy).1).le
        (pow_le_one₀ (norm_nonneg _) (hS.bb y)))) g
  have s3 := martb_th_le hS F subset_rfl L (fun y => ‖h y‖ ^ 2) (fun _ => sq_nonneg _)
  have s4 := martb_carl hm hS.top (martb_th tr) martb_th_nonneg
    (fun n _ x _ => by
      simpa using martb_th_le hS (F.filter fun y => q w n y = q w n x) (Finset.filter_subset _ _) n
        (fun _ => 1) (fun _ => zero_le_one)) g
  have hc : 0 < cd⁻¹ := inv_pos.2 hcd
  have t2 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 2 * cd⁻¹ ^ 4)
  have t1 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 2 * cd⁻¹ ^ 2)
  have t4 := mul_le_mul_of_nonneg_left s4 (by positivity : 0 ≤ 2 * cd⁻¹ ^ 2)
  have t0 : ∑ k ∈ Finset.range L, ∑ y ∈ F, martb_T F m b w tr k g h y * m y ≤
      ∑ k ∈ Finset.range L, ∑ y ∈ F,
      (2 * cd⁻¹ ^ 2 * (‖martb_u F m w k g y - martb_u F m w (k + 1) g y‖ ^ 2 * m y) +
      2 * cd⁻¹ ^ 4 * (‖martb_u F m w k b y - martb_u F m w (k + 1) b y‖ ^ 2 *
        ‖martb_u F m w (k + 1) g y‖ ^ 2 * m y) + 2 * (martb_th tr k y * ‖h y‖ ^ 2 * m y) +
      2 * cd⁻¹ ^ 2 * (martb_th tr k y * ‖martb_u F m w (k + 1) g y‖ ^ 2 * m y)) := by
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun y hy => ?_
    refine (mul_le_mul_of_nonneg_right (martb_T_le hcd hS g h (Finset.mem_range.1 hk) hy)
      (hm y hy).le).trans (le_of_eq (by ring))
  refine t0.trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith
private lemma martb_D1 {cd : ℝ} (hS : Sys F m b cd w L tr) (f : P → ℂ) {k : ℕ} {x : P}
    (h : tr k x) : Dk F m b w tr k f x =
      (co F m b w k f x - co F m b w (k + 1) f x) * b x := by
  rw [Dk, Ek, Ek, ite_eq_left h, ite_eq_left (hS.trup _ _ h)]; ring
private lemma martb_D2 (f : P → ℂ) {k : ℕ} {x : P} (h : ¬ tr k x) (h' : tr (k + 1) x) :
    Dk F m b w tr k f x = f x - co F m b w (k + 1) f x * b x := by
  rw [Dk, Ek, Ek, ite_eq_right h, ite_eq_left h']
private lemma martb_D3 {cd : ℝ} (hS : Sys F m b cd w L tr) (f : P → ℂ) {k : ℕ} {x : P}
    (h : ¬ tr (k + 1) x) : Dk F m b w tr k f x = 0 := by
  rw [Dk, Ek, Ek, ite_eq_right h, ite_eq_right fun h' => h (hS.trup _ _ h'), sub_self]
private lemma martb_two (a c e : ℂ) (he : ‖e‖ ≤ 1) :
    ‖a - c * e‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h1 : ‖a - c * e‖ ≤ ‖a‖ + ‖c‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) he) _
  have h2 : ‖a - c * e‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 := by gcongr
  linarith [sq_nonneg (‖a‖ - ‖c‖)]
private lemma martb_D_T {cd : ℝ} (hS : Sys F m b cd w L tr) (f : P → ℂ) (k : ℕ) (y : P) :
    ‖Dk F m b w tr k f y‖ ^ 2 ≤ martb_T F m b w tr k f f y := by
  unfold martb_T
  split_ifs with h1 h2
  · rw [martb_D1 hS f h1, norm_mul]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (hS.bb y)
  · rw [martb_D2 f h1 h2]
    exact martb_two _ _ _ (hS.bb y)
  · rw [martb_D3 hS f h2]; simp
private lemma martb_b2 {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) {k : ℕ} (hk : k ≤ L)
    {x : P} (hx : x ∈ F) (h : tr k x) :
    ∑ y ∈ F with q w k y = q w k x, m y ≤
      cd⁻¹ ^ 2 * ∑ y ∈ F with q w k y = q w k x, ‖b y‖ ^ 2 * m y := by
  have h1 := hS.acc k hk x hx h
  have h2 : ‖ci F m w k b x‖ ≤ ∑ y ∈ F with q w k y = q w k x,
      (cd⁻¹ / 2 * (‖b y‖ ^ 2 * m y) + cd / 2 * m y) := by
    refine norm_sum_le_of_le _ fun y hy => ?_
    have hy := hS.mpos y (Finset.mem_filter.1 hy).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
    have h3 : ‖b y‖ ≤ cd⁻¹ / 2 * ‖b y‖ ^ 2 + cd / 2 := by
      have := mul_nonneg (inv_pos.2 hcd).le (sq_nonneg (‖b y‖ - cd))
      have e : cd⁻¹ * (‖b y‖ - cd) ^ 2 = cd⁻¹ * ‖b y‖ ^ 2 - 2 * ‖b y‖ + cd := by field_simp; ring
      linarith
    calc _ ≤ (cd⁻¹ / 2 * ‖b y‖ ^ 2 + cd / 2) * m y := by gcongr
      _ = _ := by ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  rw [martb_cm] at h1
  set M := ∑ y ∈ F with q w k y = q w k x, m y
  set Z := ∑ y ∈ F with q w k y = q w k x, ‖b y‖ ^ 2 * m y
  have h4 : cd * M ≤ cd⁻¹ * Z := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hcd).le
  rw [inv_mul_cancel_left₀ hcd.ne'] at h5
  linarith
private lemma martb_Ds {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ) {k : ℕ}
    (hk : k < L) :
    nn F m (fun x => (Ds F m b w tr k f x : ℂ)) ≤ (1 + cd⁻¹ ^ 2) * nn F m (Dk F m b w tr k f) := by
  have hc : 0 < cd⁻¹ := inv_pos.2 hcd
  have hn : ∀ g, 0 ≤ nn F m g := fun g => Real.sqrt_nonneg _
  refine (sq_le_sq₀ (hn _) (mul_nonneg (by positivity) (hn _))).1 ?_
  rw [mul_pow, martb_nnsq hS.mpos, martb_nnsq hS.mpos, Finset.mul_sum]
  refine martb_fib w k _ _ fun x hx => ?_
  have hc1 : 1 ≤ (1 + cd⁻¹ ^ 2) ^ 2 := one_le_pow₀ (by linarith [sq_nonneg cd⁻¹])
  have hc2 : cd⁻¹ ^ 2 ≤ (1 + cd⁻¹ ^ 2) ^ 2 := by
    linarith [sq_nonneg cd⁻¹, sq_nonneg (cd⁻¹ ^ 2)]
  rw [← Finset.mul_sum]
  have hpos : ∀ g : P → ℂ, 0 ≤ ∑ y ∈ F with q w k y = q w k x, ‖g y‖ ^ 2 * m y := fun g =>
    Finset.sum_nonneg fun y hy =>
      mul_nonneg (sq_nonneg _) (hS.mpos y (Finset.mem_filter.1 hy).1).le
  by_cases ht : tr k x
  · set d := co F m b w k f x - co F m b w (k + 1) f x with hd
    have e1 : ∑ y ∈ F with q w k y = q w k x, ‖(Ds F m b w tr k f y : ℂ)‖ ^ 2 * m y =
        ‖d‖ ^ 2 * ∑ y ∈ F with q w k y = q w k x, m y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have e := (Finset.mem_filter.1 hy).2
      rw [Ds, ite_eq_left ((hS.trcube k y x e).2 ht), martb_cocg f e,
        martb_cocg f (martb_nest k.le_succ e), Complex.norm_real, norm_norm]
    have e2 : ∑ y ∈ F with q w k y = q w k x, ‖Dk F m b w tr k f y‖ ^ 2 * m y =
        ‖d‖ ^ 2 * ∑ y ∈ F with q w k y = q w k x, ‖b y‖ ^ 2 * m y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have e := (Finset.mem_filter.1 hy).2
      rw [martb_D1 hS f ((hS.trcube k y x e).2 ht), martb_cocg f e,
        martb_cocg f (martb_nest k.le_succ e), norm_mul, mul_pow, mul_assoc]
    rw [e1, e2]
    have h1 := (martb_b2 hcd hS hk.le hx ht).trans (mul_le_mul_of_nonneg_right hc2 (hpos b))
    calc _ ≤ ‖d‖ ^ 2 * ((1 + cd⁻¹ ^ 2) ^ 2 *
          ∑ y ∈ F with q w k y = q w k x, ‖b y‖ ^ 2 * m y) := by gcongr
      _ = _ := by ring
  · have e1 : ∑ y ∈ F with q w k y = q w k x, ‖(Ds F m b w tr k f y : ℂ)‖ ^ 2 * m y =
        ∑ y ∈ F with q w k y = q w k x, ‖Dk F m b w tr k f y‖ ^ 2 * m y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have e := (Finset.mem_filter.1 hy).2
      rw [Ds, ite_eq_right fun h => ht ((hS.trcube k y x e).1 h), Complex.norm_real, norm_norm]
    rw [e1]
    exact le_mul_of_one_le_left (hpos _) hc1
private lemma martb_Cpos {cd : ℝ} (hcd : 0 < cd) : 0 < 10 * cd⁻¹ ^ 2 + 8 * cd⁻¹ ^ 4 + 2 := by
  have hc : 0 < cd⁻¹ := inv_pos.2 hcd
  positivity
private theorem mart_sum (cd : ℝ) (hcd : 0 < cd) : ∃ C > 0, ∀ (F : Finset P) (m : P → ℝ) (b : P →
    ℂ) (w : P)
    (L : ℕ) (tr : ℕ → P → Prop), Sys F m b cd w L tr → ∀ f : P → ℂ,
    ∑ k ∈ Finset.range L, nn F m (Dk F m b w tr k f) ^ 2 ≤ C * nn F m f ^ 2 ∧
    ∀ k < L, nn F m (fun x => (Ds F m b w tr k f x : ℂ)) ≤ C * nn F m (Dk F m b w tr k f) ∧
      ∀ x ∈ F, ‖Dk F m b w tr k f x‖ ≤ Ds F m b w tr k f x := by
  refine ⟨_, martb_Cpos hcd, fun F m b w L tr hS f => ⟨?_, fun k hk => ⟨?_, fun x _ => ?_⟩⟩⟩
  · have h1 := martb_AB hcd hS f f
    simp only [martb_nnsq hS.mpos]
    have h2 : ∑ k ∈ Finset.range L, ∑ y ∈ F, ‖Dk F m b w tr k f y‖ ^ 2 * m y ≤
        ∑ k ∈ Finset.range L, ∑ y ∈ F, martb_T F m b w tr k f f y * m y :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_right (martb_D_T hS f k y) (hS.mpos y hy).le
    linarith
  · refine (martb_Ds hcd hS f hk).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : 0 ≤ cd⁻¹ ^ 4 := by positivity
    linarith [sq_nonneg cd⁻¹]
  · unfold Ds
    split_ifs with h
    · rw [martb_D1 hS f h, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hS.bb x)
    · exact le_rfl
open scoped Classical in
/-- adjoint differences -/
private def martb_hs (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (tr : ℕ → P → Prop) (h : P → ℂ)
    (k : ℕ) (y : P) : ℂ :=
  if tr k y then co F m b w k (fun z => h z * b z) y - co F m b w (k + 1) (fun z => h z * b z) y
  else if tr (k + 1) y then h y - co F m b w (k + 1) (fun z => h z * b z) y else 0
private lemma martb_hs_T (h : P → ℂ) (k : ℕ) (y : P) :
    ‖martb_hs F m b w tr h k y‖ ^ 2 ≤ martb_T F m b w tr k (fun z => h z * b z) h y := by
  unfold martb_T martb_hs
  split_ifs with h1 h2
  · exact le_rfl
  · simpa using martb_two (h y) (co F m b w (k + 1) (fun z => h z * b z) y) 1 (by simp)
  · simp
private lemma martb_T_nonneg (g h : P → ℂ) (k : ℕ) (y : P) : 0 ≤ martb_T F m b w tr k g h y := by
  unfold martb_T
  split_ifs <;> positivity
private lemma martb_cine {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) {k : ℕ} (hk : k ≤ L)
    {x : P} (hx : x ∈ F) (ht : tr k x) : ci F m w k b x ≠ 0 :=
  norm_pos_iff.1 ((mul_pos hcd (martb_cmpos hS.mpos k hx)).trans_le (hS.acc k hk x hx ht))
private lemma martb_rep {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (h : P → ℂ) {k : ℕ}
    (hk : k < L) (f : P → ℂ) {x : P} (hx : x ∈ F) :
    ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x, h y * Dk F m b w tr k f y * m y =
      ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x,
        martb_hs F m b w tr h k y * Dk F m b w tr k f y * m y := by
  by_cases ht : tr (k + 1) x
  swap
  · have : ∀ y ∈ F.filter (fun y => q w (k + 1) y = q w (k + 1) x), Dk F m b w tr k f y = 0 :=
      fun y hy => martb_D3 hS f fun h' => ht ((hS.trcube _ y x (Finset.mem_filter.1 hy).2).1 h')
    exact Finset.sum_congr rfl fun y hy => by rw [this y hy, mul_zero, mul_zero]
  set c := co F m b w (k + 1) (fun z => h z * b z) x with hc
  have key : ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x, h y * Dk F m b w tr k f y * m y =
      ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x,
        (martb_hs F m b w tr h k y + c) * Dk F m b w tr k f y * m y := by
    refine martb_fibC w k _ _ fun x' hx' => ?_
    obtain ⟨hx', e'⟩ := Finset.mem_filter.1 hx'
    rw [martb_filt k.le_succ e']
    have hcc : ∀ y, q w k y = q w k x' → co F m b w (k + 1) (fun z => h z * b z) y = c :=
      fun y hy => martb_cocg _ ((martb_nest k.le_succ hy).trans e')
    by_cases ht' : tr k x'
    · set d := co F m b w k f x' - co F m b w (k + 1) f x'
      have hD : ∀ y, q w k y = q w k x' → Dk F m b w tr k f y = d * b y := fun y hy => by
        rw [martb_D1 hS f ((hS.trcube k y x' hy).2 ht'), martb_cocg f hy,
          martb_cocg f (martb_nest k.le_succ hy)]
      have e1 : ∑ y ∈ F with q w k y = q w k x', h y * Dk F m b w tr k f y * m y =
          d * ci F m w k (fun z => h z * b z) x' := by
        rw [ci, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hD y (Finset.mem_filter.1 hy).2]; ring
      have e2 : ∑ y ∈ F with q w k y = q w k x',
          (martb_hs F m b w tr h k y + c) * Dk F m b w tr k f y * m y =
          d * co F m b w k (fun z => h z * b z) x' * ci F m w k b x' := by
        rw [ci, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy := (Finset.mem_filter.1 hy).2
        rw [hD y hy, martb_hs, ite_eq_left ((hS.trcube k y x' hy).2 ht'), hcc y hy,
          martb_cocg _ hy]
        ring
      have h0 := martb_cine hcd hS hk.le hx' ht'
      rw [e1, e2, co]
      field_simp
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hy := (Finset.mem_filter.1 hy).2
      have h1 : tr (k + 1) y := (hS.trcube _ y x ((martb_nest k.le_succ hy).trans e')).2 ht
      rw [martb_hs, ite_eq_right fun h => ht' ((hS.trcube k y x' hy).1 h), ite_eq_left h1, hcc y hy,
        sub_add_cancel]
  have hz := mart_zero hcd hS f hk hx
  rw [key]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [add_eq_left]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, hz, mul_zero]
private lemma martb_hs_loc (h : P → ℂ) (U : P → Prop) (k : ℕ) {y : P} (hy : y ∈ F)
    (hU : ∀ z ∈ F, q w (k + 1) z = q w (k + 1) y → U z) :
    martb_hs F m b w tr h k y = martb_hs F m b w tr (ind U h) k y := by
  have h1 : ∀ n ≤ k + 1, ci F m w n (fun z => h z * b z) y =
      ci F m w n (fun z => ind U h z * b z) y := fun n hn => by
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hz, e⟩ := Finset.mem_filter.1 hz
    have hi : ind U h z = h z := ite_eq_left (hU z hz (martb_nest hn e))
    simp only [hi]
  have h2 : h y = ind U h y := (ite_eq_left (hU y hy rfl)).symm
  simp only [martb_hs, co]
  rw [h1 k k.le_succ, h1 (k + 1) le_rfl, h2]
open scoped Classical in
/-- adjoint differences, packaged: they represent `h` against each difference, square by square, and
satisfy a localized square function bound -/
private theorem mart_dual (cd : ℝ) (hcd : 0 < cd) : ∃ C > 0, ∀ (F : Finset P) (m : P → ℝ) (b : P →
    ℂ)
    (w : P) (L : ℕ) (tr : ℕ → P → Prop), Sys F m b cd w L tr → ∀ h : P → ℂ, ∃ hs : ℕ → P → ℂ,
    (∀ k < L, ∀ f : P → ℂ, ∀ x ∈ F,
      ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x, h y * Dk F m b w tr k f y * m y =
      ∑ y ∈ F with q w (k + 1) y = q w (k + 1) x, hs k y * Dk F m b w tr k f y * m y) ∧
    ∀ U : P → Prop, ∑ k ∈ Finset.range L,
      ∑ y ∈ F with (∀ z ∈ F, q w (k + 1) z = q w (k + 1) y → U z), ‖hs k y‖ ^ 2 * m y
        ≤ C * ∑ y ∈ F with U y, ‖h y‖ ^ 2 * m y := by
  refine ⟨_, martb_Cpos hcd, fun F m b w L tr hS h => ⟨martb_hs F m b w tr h,
    fun k hk f x hx => martb_rep hcd hS h hk f hx, fun U => ?_⟩⟩
  have h1 := martb_AB hcd hS (fun z => ind U h z * b z) (ind U h)
  have h2 : ∑ y ∈ F with U y, ‖h y‖ ^ 2 * m y = ∑ y ∈ F, ‖ind U h y‖ ^ 2 * m y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold ind
    split_ifs <;> simp
  have h3 : ∑ y ∈ F, ‖ind U h y * b y‖ ^ 2 * m y ≤ ∑ y ∈ F, ‖ind U h y‖ ^ 2 * m y := by
    refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (hS.mpos y hy).le
    rw [norm_mul]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (hS.bb y)
  have h4 : ∑ k ∈ Finset.range L,
      ∑ y ∈ F with (∀ z ∈ F, q w (k + 1) z = q w (k + 1) y → U z),
        ‖martb_hs F m b w tr h k y‖ ^ 2 * m y ≤ ∑ k ∈ Finset.range L, ∑ y ∈ F,
        martb_T F m b w tr k (fun z => ind U h z * b z) (ind U h) y * m y := by
    refine Finset.sum_le_sum fun k _ => ?_
    refine le_trans (Finset.sum_le_sum fun y hy => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun y hy _ =>
        mul_nonneg (martb_T_nonneg _ _ k y) (hS.mpos y hy).le)
    obtain ⟨hy, hU⟩ := Finset.mem_filter.1 hy
    rw [martb_hs_loc h U k hy hU]
    exact mul_le_mul_of_nonneg_right (martb_hs_T _ k y) (hS.mpos y hy).le
  have hc : 0 < cd⁻¹ := inv_pos.2 hcd
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 10 * cd⁻¹ ^ 2 + 8 * cd⁻¹ ^ 4)
  rw [h2]
  linarith
private lemma martb_G0 {cd : ℝ} (hS : Sys F m b cd w L tr) (f : P → ℂ) (s : P → Prop) {j : ℕ}
    {x : P} (h : ¬ tr (j + 1) x) : ind s (Dk F m b w tr j f) x = 0 := by
  unfold ind
  split_ifs
  exacts [martb_D3 hS f h, rfl]
private lemma martb_G1 {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ)
    {s : P → Prop} {j n : ℕ} (hs : ∀ x y, q w (j + 1) x = q w (j + 1) y → (s x ↔ s y))
    (hj : j < L) (hn : j + 1 ≤ n) (x : P) : ci F m w n (ind s (Dk F m b w tr j f)) x = 0 := by
  have h1 : ∑ y ∈ F with q w n y = q w n x, ind s (Dk F m b w tr j f) y * m y =
      ∑ y ∈ F with q w n y = q w n x, (0 : ℂ) := by
    refine martb_fibC w (j + 1) _ _ fun x' hx' => ?_
    obtain ⟨hx', e'⟩ := Finset.mem_filter.1 hx'
    rw [martb_filt hn e', Finset.sum_const_zero]
    by_cases h : s x'
    · rw [← mart_zero hcd hS f hj hx']
      refine Finset.sum_congr rfl fun y hy => ?_
      have hi : ind s (Dk F m b w tr j f) y = Dk F m b w tr j f y :=
        ite_eq_left ((hs y x' (Finset.mem_filter.1 hy).2).2 h)
      rw [hi]
    · refine Finset.sum_eq_zero fun y hy => ?_
      have hi : ind s (Dk F m b w tr j f) y = 0 :=
        ite_eq_right fun h' => h ((hs y x' (Finset.mem_filter.1 hy).2).1 h')
      rw [hi, zero_mul]
  rw [ci, h1, Finset.sum_const_zero]
private lemma martb_E {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ)
    {s : P → Prop} {j n : ℕ} (hs : ∀ x y, q w (j + 1) x = q w (j + 1) y → (s x ↔ s y))
    (hj : j < L) {x : P} (hx : x ∈ F) :
    Ek F m b w tr n (ind s (Dk F m b w tr j f)) x =
      if n ≤ j then ind s (Dk F m b w tr j f) x else 0 := by
  by_cases hn : n ≤ j
  · rw [ite_eq_left hn, Ek]
    split_ifs with ht
    swap
    · rfl
    have hc : ∃ e : ℂ, ∀ y, q w n y = q w n x → ind s (Dk F m b w tr j f) y = e * b y := by
      by_cases h : s x
      · refine ⟨co F m b w j f x - co F m b w (j + 1) f x, fun y hy => ?_⟩
        have hy' := martb_nest hn hy
        have hi : ind s (Dk F m b w tr j f) y = Dk F m b w tr j f y :=
          ite_eq_left ((hs y x (martb_nest j.le_succ hy')).2 h)
        rw [hi, martb_D1 hS f ((hS.trcube j y x hy').2 (martb_trmono hS hn ht)), martb_cocg f hy',
          martb_cocg f (martb_nest j.le_succ hy')]
      · refine ⟨0, fun y hy => ?_⟩
        rw [zero_mul]
        exact ite_eq_right fun h' =>
          h ((hs y x (martb_nest j.le_succ (martb_nest hn hy))).1 h')
    obtain ⟨e, he⟩ := hc
    have h0 := martb_cine hcd hS (hn.trans hj.le) hx ht
    have h1 : ci F m w n (ind s (Dk F m b w tr j f)) x = e * ci F m w n b x := by
      rw [ci, ci, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [he y (Finset.mem_filter.1 hy).2, mul_assoc]
    rw [co, h1, he x rfl, mul_div_cancel_right₀ _ h0]
  · rw [ite_eq_right hn, Ek]
    replace hn := not_le.1 hn
    split_ifs with ht
    · rw [co, martb_G1 hcd hS f hs hj hn, zero_div, zero_mul]
    · exact martb_G0 hS f s fun h => ht (martb_trmono hS hn h)
private lemma martb_ciS (n : ℕ) (I : Finset ℕ) (g : ℕ → P → ℂ) (x : P) :
    ci F m w n (fun y => ∑ j ∈ I, g j y) x = ∑ j ∈ I, ci F m w n (g j) x := by
  simp only [ci, Finset.sum_mul]
  rw [Finset.sum_comm]
private lemma martb_ES (n : ℕ) (I : Finset ℕ) (g : ℕ → P → ℂ) (x : P) :
    Ek F m b w tr n (fun y => ∑ j ∈ I, g j y) x = ∑ j ∈ I, Ek F m b w tr n (g j) x := by
  unfold Ek
  split_ifs
  · simp only [co, martb_ciS, Finset.sum_div, Finset.sum_mul]
  · rfl
private lemma martb_Dg {cd : ℝ} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ)
    {s : ℕ → P → Prop} (hs : ∀ k x y, q w (k + 1) x = q w (k + 1) y → (s k x ↔ s k y)) {k : ℕ}
    (hk : k < L) {x : P} (hx : x ∈ F) :
    Dk F m b w tr k (fun x => ∑ j ∈ Finset.range L, ind (s j) (Dk F m b w tr j f) x) x =
      ind (s k) (Dk F m b w tr k f) x := by
  rw [Dk, martb_ES, martb_ES, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)]
  · rw [martb_E hcd hS f (hs k) hk hx, martb_E hcd hS f (hs k) hk hx]
    simp
  · intro j hj hjk
    have hj := Finset.mem_range.1 hj
    rw [martb_E hcd hS f (hs j) hj hx, martb_E hcd hS f (hs j) hj hx]
    by_cases h : k ≤ j
    · rw [ite_eq_left h, ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right h, ite_eq_right (by omega), sub_self]
/-- sums of selected differences; `s k` is constant on parent squares (level `k+1`) -/
private theorem mart_synth (cd : ℝ) (hcd : 0 < cd) : ∃ C > 0, ∀ (F : Finset P) (m : P → ℝ) (b : P →
    ℂ)
    (w : P) (L : ℕ) (tr : ℕ → P → Prop), Sys F m b cd w L tr → ∀ (f : P → ℂ) (s : ℕ → P → Prop),
    (∀ k x y, q w (k + 1) x = q w (k + 1) y → (s k x ↔ s k y)) →
    let fs : P → ℂ := fun x => ∑ k ∈ Finset.range L, ind (s k) (Dk F m b w tr k f) x
    nn F m fs ^ 2 ≤ C * ∑ k ∈ Finset.range L, nn F m (ind (s k) (Dk F m b w tr k f)) ^ 2 ∧
    (∀ k < L, ∀ x ∈ F, Dk F m b w tr k fs x = ind (s k) (Dk F m b w tr k f) x) ∧
    ∀ x ∈ F, co F m b w L fs x = 0 := by
  obtain ⟨C, hC, H⟩ := mart_dual cd hcd
  refine ⟨C, hC, fun F m b w L tr hS f s hs => ?_⟩
  intro fs
  have hD : ∀ k < L, ∀ x ∈ F, Dk F m b w tr k fs x = ind (s k) (Dk F m b w tr k f) x :=
    fun k hk x hx => martb_Dg hcd hS f hs hk hx
  refine ⟨?_, hD, fun x _ => ?_⟩
  swap
  · rw [co, martb_ciS, Finset.sum_eq_zero, zero_div]
    intro j hj
    have hj := Finset.mem_range.1 hj
    exact martb_G1 hcd hS f (hs j) hj hj x
  obtain ⟨hh, h1, h2⟩ := H F m b w L tr hS (fun x => conj (fs x))
  have h2 := h2 fun _ => True
  simp only [implies_true, Finset.filter_true, RCLike.norm_conj] at h2
  have h3 : ∑ x ∈ F, conj (fs x) * fs x * m x =
      ∑ k ∈ Finset.range L, ∑ x ∈ F, hh k x * ind (s k) (Dk F m b w tr k f) x * m x := by
    have e1 : ∀ x ∈ F, conj (fs x) * fs x * m x =
        ∑ k ∈ Finset.range L, conj (fs x) * Dk F m b w tr k fs x * m x := fun x hx => by
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_congr rfl fun k hk => hD k (Finset.mem_range.1 hk) x hx]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [martb_fibC w (k + 1) _ _ (h1 k hk fs)]
    exact Finset.sum_congr rfl fun x hx => by rw [hD k hk x hx]
  have h4 : ∑ x ∈ F, ‖fs x‖ ^ 2 * m x ≤ ∑ k ∈ Finset.range L, ∑ x ∈ F,
      (C⁻¹ / 2 * (‖hh k x‖ ^ 2 * m x) +
        C / 2 * (‖ind (s k) (Dk F m b w tr k f) x‖ ^ 2 * m x)) := by
    have e0 : ((∑ x ∈ F, ‖fs x‖ ^ 2 * m x : ℝ) : ℂ) = ∑ x ∈ F, conj (fs x) * fs x * m x := by
      push_cast
      exact Finset.sum_congr rfl fun x _ => by rw [Complex.conj_mul']
    have e1 : ∑ x ∈ F, ‖fs x‖ ^ 2 * m x ≤ ‖∑ x ∈ F, conj (fs x) * fs x * m x‖ := by
      rw [← e0, Complex.norm_real]; exact le_abs_self _
    refine e1.trans ?_
    rw [h3]
    refine norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun x hx => ?_
    have hx := hS.mpos x hx
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
    set u := ‖hh k x‖
    set v := ‖ind (s k) (Dk F m b w tr k f) x‖
    have e2 : u * v ≤ C⁻¹ / 2 * u ^ 2 + C / 2 * v ^ 2 := by
      have := mul_nonneg (inv_pos.2 hC).le (sq_nonneg (u - C * v))
      have e : C⁻¹ * (u - C * v) ^ 2 = C⁻¹ * u ^ 2 - 2 * (u * v) + C * v ^ 2 := by
        field_simp; ring
      linarith
    calc _ ≤ (C⁻¹ / 2 * u ^ 2 + C / 2 * v ^ 2) * m x := by gcongr
      _ = _ := by ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  simp only [martb_nnsq hS.mpos]
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C⁻¹ / 2)
  have e : C⁻¹ / 2 * (C * ∑ x ∈ F, ‖fs x‖ ^ 2 * m x) = (∑ x ∈ F, ‖fs x‖ ^ 2 * m x) / 2 := by
    field_simp
  rw [e] at h5
  linarith

end

/-! ### Interaction with much smaller squares -/

section

private theorem rega1_schur {ι κ : Type*} (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ)
    (p u : ι → ℝ) (r v : κ → ℝ) (S : ℝ) (hS : 0 ≤ S) (hA : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ A i j)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hr : ∀ j ∈ J, 0 ≤ r j)
    (h1 : ∀ i ∈ I, ∑ j ∈ J, A i j * r j ≤ S) (h2 : ∀ j ∈ J, ∑ i ∈ I, A i j * p i ≤ S) :
    ∑ i ∈ I, ∑ j ∈ J, A i j * (u i * v j) * (p i * r j) ≤
      S * √(∑ i ∈ I, u i ^ 2 * p i) * √(∑ j ∈ J, v j ^ 2 * r j) := by
  have ha : 0 ≤ ∑ i ∈ I, u i ^ 2 * p i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hp i hi)
  have e1 : ∑ i ∈ I, ∑ j ∈ J, A i j * u i ^ 2 * (p i * r j) ≤ S * ∑ i ∈ I, u i ^ 2 * p i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_right (h1 i hi) (mul_nonneg (sq_nonneg (u i)) (hp i hi))
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i ∈ I, ∑ j ∈ J, A i j * v j ^ 2 * (p i * r j) ≤ S * ∑ j ∈ J, v j ^ 2 * r j := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_right (h2 j hj) (mul_nonneg (sq_nonneg (v j)) (hr j hj))
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have n2 : 0 ≤ ∑ i ∈ I, ∑ j ∈ J, A i j * v j ^ 2 * (p i * r j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hA i hi j hj) (sq_nonneg _)) (mul_nonneg (hp i hi) (hr j hj))
  have cs : (∑ i ∈ I, ∑ j ∈ J, A i j * (u i * v j) * (p i * r j)) ^ 2 ≤
      (∑ i ∈ I, ∑ j ∈ J, A i j * u i ^ 2 * (p i * r j)) *
        ∑ i ∈ I, ∑ j ∈ J, A i j * v j ^ 2 * (p i * r j) := by
    simp only [← Finset.sum_product']
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_product] at hz
      exact mul_nonneg (mul_nonneg (hA _ hz.1 _ hz.2) (sq_nonneg _))
        (mul_nonneg (hp _ hz.1) (hr _ hz.2))
    · intro z hz
      rw [Finset.mem_product] at hz
      exact mul_nonneg (mul_nonneg (hA _ hz.1 _ hz.2) (sq_nonneg _))
        (mul_nonneg (hp _ hz.1) (hr _ hz.2))
    · intro z _
      exact le_of_eq (by ring)
  refine le_trans (Real.le_sqrt_of_sq_le (cs.trans
    (mul_le_mul e1 e2 n2 (mul_nonneg hS ha)))) (le_of_eq ?_)
  rw [show ∀ a b : ℝ, S * a * (S * b) = S ^ 2 * (a * b) from fun a b => by ring,
    Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS, Real.sqrt_mul ha, mul_assoc]

private theorem rega1_cs {ι : Type*} (I : Finset ι) (p u v : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i) :
    ∑ i ∈ I, u i * v i * p i ≤ √(∑ i ∈ I, u i ^ 2 * p i) * √(∑ i ∈ I, v i ^ 2 * p i) := by
  have ha : 0 ≤ ∑ i ∈ I, u i ^ 2 * p i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hp i hi)
  rw [← Real.sqrt_mul ha]
  refine Real.le_sqrt_of_sq_le (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_)
  · exact fun i hi => mul_nonneg (sq_nonneg _) (hp i hi)
  · exact fun i hi => mul_nonneg (sq_nonneg _) (hp i hi)
  · intro i _
    exact le_of_eq (by ring)

private theorem rega1_geo {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (I : Finset ℕ) (φ : ℕ → ℕ)
    (hφ : Set.InjOn φ I) : ∑ i ∈ I, s ^ φ i ≤ (1 - s)⁻¹ := by
  rw [← Finset.sum_image (f := fun n => s ^ n) hφ, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun n _ => pow_nonneg h0 n

private theorem rega1_disc {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (L m0 : ℕ) (a b : ℕ → ℝ) :
    ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with l + 1 + m0 ≤ k, s ^ (k - l) * (a k * b l) ≤
      (1 - s)⁻¹ * √(∑ k ∈ Finset.range L, a k ^ 2) * √(∑ l ∈ Finset.range L, b l ^ 2) := by
  have := rega1_schur (Finset.range L) (Finset.range L)
    (fun k l => if l + 1 + m0 ≤ k then s ^ (k - l) else 0) (fun _ => 1) a (fun _ => 1) b
    (1 - s)⁻¹ (inv_nonneg.2 (by linarith)) ?_ (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
    ?_ ?_
  · simp only [mul_one] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  · intro i _ j _
    split_ifs
    · exact pow_nonneg h0 _
    · exact le_rfl
  · intro k _
    simp only [mul_one]
    rw [← Finset.sum_filter]
    refine rega1_geo h0 h1 _ (fun l => k - l) ?_
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy hxy
    omega
  · intro l _
    simp only [mul_one]
    rw [← Finset.sum_filter]
    refine rega1_geo h0 h1 _ (fun k => k - l) ?_
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy hxy
    omega

open scoped Classical in
private theorem rega1_pois0 {F : Finset P} {m : P → ℝ} {b : P → ℂ} {Θ : P → ℝ} {C1 : ℝ}
    (hm : ∀ x ∈ F, 0 < m x) (hK : KH F m b Θ C1) (hC1 : 1 ≤ C1) {x : P} (hx : x ∈ F) {M : ℝ}
    (hM : 0 < M) (hMΘ : Θ x ≤ M) :
    ∑ y ∈ F, m y / (dst x y + M) ^ 2 ≤ 16 * C1 / M := by
  have e : ∀ r, bm F (fun y => if y ∈ F then m y else 0) x r = bm F m x r := by
    intro r
    unfold bm ms
    refine Finset.sum_congr rfl fun y hy => ?_
    exact ite_eq_left (Finset.mem_filter.1 hy).1
  have h := pois_sum (F := F) (m := fun y => if y ∈ F then m y else 0) ?_ (x := x) hM
    (A := C1) (by linarith) ?_
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun y hy => ?_)) h
    simp only [ite_eq_left hy]
  · intro y
    split_ifs with hy
    · exact (hm y hy).le
    · exact le_rfl
  · intro r hr
    rw [e]
    exact hK.gr x hx r (hMΘ.trans hr)

private theorem rega1_pois {F : Finset P} {m : P → ℝ} {b : P → ℂ} {Θ : P → ℝ} {C1 : ℝ}
    (hm : ∀ x ∈ F, 0 < m x) (hK : KH F m b Θ C1) (hC1 : 1 ≤ C1) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ x ∈ F, ∑ y ∈ F, 1 / (dst x y + max ρ (Θ x)) ^ 2 * m y ≤ 64 * C1 / ρ) ∧
    ∀ y ∈ F, ∑ x ∈ F, 1 / (dst x y + max ρ (Θ x)) ^ 2 * m x ≤ 64 * C1 / ρ := by
  have h0 : ∀ x ∈ F, ∑ y ∈ F, m y / (dst x y + max ρ (Θ x)) ^ 2 ≤ 16 * C1 / ρ := by
    intro x hx
    refine (rega1_pois0 hm hK hC1 hx (lt_max_of_lt_left hρ) (le_max_right _ _)).trans ?_
    exact div_le_div_of_nonneg_left (by linarith) hρ (le_max_left _ _)
  have h64 : 4 * (16 * C1 / ρ) = 64 * C1 / ρ := by ring
  have hpos : 0 ≤ 16 * C1 / ρ := div_nonneg (by linarith) hρ.le
  constructor
  · intro x hx
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) ((h0 x hx).trans ?_)
    · ring
    · linarith
  · intro y hy
    rw [← h64]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h0 y hy) (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hd := dst_nonneg x y
    have hM : 0 < max ρ (Θ x) := lt_max_of_lt_left hρ
    have hM' : 0 < max ρ (Θ y) := lt_max_of_lt_left hρ
    have hl : max ρ (Θ y) ≤ max ρ (Θ x) + dst x y := by
      refine max_le ?_ ?_
      · linarith [le_max_left ρ (Θ x)]
      · have := hK.lip.2 y x
        rw [dst_comm] at this
        linarith [le_max_right ρ (Θ x)]
    rw [dst_comm y x, one_div_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h2 : (dst x y + max ρ (Θ y)) ^ 2 ≤ (2 * (dst x y + max ρ (Θ x))) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have := mul_le_mul_of_nonneg_left h2 (hm x hx).le
    linarith

private theorem rega1_reg : ∃ C > 0, ∀ Θ : P → ℝ, Lip Θ → ∀ (x x' y : P) (ρ t : ℝ), 0 < t → t ≤ ρ →
    dst x x' ≤ 2 * t → 10 * ρ ≤ dst x y + Θ x →
    ‖K Θ x y - K Θ x' y‖ ≤ C * t * (1 / (dst x y + max ρ (Θ x)) ^ 2) := by
  obtain ⟨C, hC, h⟩ := ker_reg
  refine ⟨8 * C, by linarith, fun Θ hΘ x x' y ρ t ht htρ hx hs => ?_⟩
  have hd := dst_nonneg x y
  have hΘx := hΘ.1 x
  have hΘy := hΘ.1 y
  have hl := hΘ.2 x y
  have h1 : (dst x y + Θ x) / 2 ≤ dst y x + Θ y := by
    rw [dst_comm y x]
    linarith
  have h2 := h Θ hΘ y x x' (by linarith)
  rw [ker_antisymm Θ y x, ker_antisymm Θ y x', ← neg_sub', norm_neg]
  refine h2.trans ?_
  have hM : 0 < max ρ (Θ x) := lt_max_of_lt_left (by linarith)
  have h3 : dst x y + max ρ (Θ x) ≤ 2 * (dst y x + Θ y) := by
    have : max ρ (Θ x) ≤ Θ x + ρ := max_le (by linarith) (by linarith)
    rw [dst_comm y x] at h1 ⊢
    rcases le_total ρ (Θ x) with h4 | h4
    · rw [max_eq_right h4]
      linarith
    · rw [max_eq_left h4]
      linarith
  have h5 : (dst x y + max ρ (Θ x)) ^ 2 ≤ (2 * (dst y x + Θ y)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h3 2
  have h6 : 0 < dst y x + Θ y := by linarith [dst_nonneg y x]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 : C * dst x x' ≤ C * (2 * t) := mul_le_mul_of_nonneg_left hx hC.le
  have h8 := mul_le_mul h7 h5 (sq_nonneg _) (by positivity)
  linarith

open scoped Classical in
private def rega1_d (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (tr : ℕ → P → Prop) (k : ℕ)
    (f : P → ℂ) (x : P) : ℂ :=
  if tr k x then co F m b w k f x - co F m b w (k + 1) f x else 0

private theorem rega1_q {w : P} {k : ℕ} {x y : P} (h : q w k x = q w k y) :
    q w (k + 1) x = q w (k + 1) y := by
  have e : ∀ a : ℤ, a / 2 ^ (k + 1) = a / 2 ^ k / 2 := by
    intro a
    rw [pow_succ, Int.ediv_ediv_of_nonneg (by positivity)]
  unfold q at h ⊢
  rw [Prod.mk.injEq] at h
  rw [e, e, e, e, h.1, h.2]

private theorem rega1_co (F : Finset P) (m : P → ℝ) (b : P → ℂ) (f : P → ℂ) {w : P} {k : ℕ}
    {x y : P} (h : q w k x = q w k y) : co F m b w k f x = co F m b w k f y := by
  unfold co ci
  rw [h]

private theorem rega1_d_congr {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w : P} {L : ℕ}
    {tr : ℕ → P → Prop} (hS : Sys F m b cd w L tr) (f : P → ℂ) {k : ℕ} {x y : P}
    (h : q w k x = q w k y) : rega1_d F m b w tr k f x = rega1_d F m b w tr k f y := by
  classical
  unfold rega1_d
  have e := hS.trcube k x y h
  rw [rega1_co F m b f h, rega1_co F m b f (rega1_q h)]
  by_cases hx : tr k x
  · rw [ite_eq_left hx, ite_eq_left (e.1 hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h' => hx (e.2 h'))]

private theorem rega1_Dk {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w : P} {L : ℕ}
    {tr : ℕ → P → Prop} (hS : Sys F m b cd w L tr) (f : P → ℂ) {k : ℕ} {x y : P}
    (h : q w k y = q w k x) (hx : tr k x) :
    Dk F m b w tr k f y - rega1_d F m b w tr k f x * b y = 0 := by
  classical
  have hy := (hS.trcube k y x h).2 hx
  rw [← rega1_d_congr hS f h]
  unfold rega1_d Dk Ek
  rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left (hS.trup k y hy)]
  ring

private theorem rega1_d_le (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P)
    (tr : ℕ → P → Prop) (f : P → ℂ) (k : ℕ) (x : P) :
    ‖rega1_d F m b w tr k f x‖ ≤ ‖(Ds F m b w tr k f x : ℂ)‖ := by
  classical
  unfold rega1_d Ds
  split_ifs with h
  · simp
  · simp

private theorem rega1_nn_mono {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) {f g : P → ℂ}
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : nn F m f ≤ nn F m g := by
  unfold nn
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x hx => ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h x) 2) (hm x hx).le

/-- the cancellation of `D_l ψ` on level `l+1` squares -/
private theorem rega1_cancel {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w : P} {L : ℕ}
    {tr : ℕ → P → Prop} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (ψ : P → ℂ) {l : ℕ} (hl : l < L)
    (g : P → ℂ) (hg : ∀ x ∈ F, Dk F m b w tr l ψ x ≠ 0 → ∀ x' ∈ F,
      q w (l + 1) x' = q w (l + 1) x → g x' = g x) :
    ∑ x ∈ F, g x * Dk F m b w tr l ψ x * m x = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image (q w (l + 1))) (g := q w (l + 1))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h : ∃ x ∈ F, q w (l + 1) x = r ∧ Dk F m b w tr l ψ x ≠ 0
  · obtain ⟨x, hx, hr, h0⟩ := h
    have h1 := mart_zero hcd hS ψ hl hx
    have h2 : ∑ y ∈ F with q w (l + 1) y = r, g y * Dk F m b w tr l ψ y * m y =
        g x * ∑ y ∈ F with q w (l + 1) y = q w (l + 1) x, Dk F m b w tr l ψ y * m y := by
      rw [Finset.mul_sum, hr]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_filter] at hy
      rw [hg x hx h0 y hy.1 (hy.2.trans hr.symm), mul_assoc]
    rw [h2, h1, mul_zero]
  · refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.mem_filter] at hy
    have : Dk F m b w tr l ψ y = 0 := by
      by_contra h0
      exact h ⟨y, hy.1, hy.2, h0⟩
    rw [this]
    ring

/-- far away, or strongly suppressed, or no contribution -/
private theorem rega1_far {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w : P} {L : ℕ}
    {tr : ℕ → P → Prop} {Θ : P → ℝ} (hS : Sys F m b cd w L tr) (hΘ : Lip Θ)
    (hsup : Sup F Θ w L tr) (φ : P → ℂ) {k : ℕ} (hk : k ≤ L) {x : P} (hx : x ∈ F) {ρ : ℝ}
    (hg : ∀ z, dst x z ≤ ρ → q w k z = q w k x) (y : P) :
    Dk F m b w tr k φ y - rega1_d F m b w tr k φ x * b y = 0 ∨ ρ ≤ dst x y + Θ x := by
  by_cases hy : q w k y = q w k x
  · by_cases ht : tr k x
    · exact Or.inl (rega1_Dk hS φ hy ht)
    · right
      have := hsup k hk x hx ρ ht fun y _ h => hg y h
      linarith [dst_nonneg x y]
  · right
    have : ρ < dst x y := by
      by_contra h
      exact hy (hg y (not_lt.1 h))
    linarith [hΘ.1 x]

private theorem rega1_rho {k l : ℕ} (h : l + 1 ≤ k) :
    (2 : ℝ) ^ (l + 1) ≤ 2 ^ ((k + l + 1) / 2) ∧
      (2 : ℝ) ^ l / 2 ^ ((k + l + 1) / 2) ≤ √(1 / 2) ^ (k - l) := by
  constructor
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, k = l + j := ⟨k - l, by omega⟩
    have e : l + j - l = j := by omega
    rw [e]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num), div_pow, one_div, inv_pow,
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_mul, ← pow_mul, one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- the splitting of one pair into a cancelled kernel -/
private theorem rega1_split {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w1 w2 : P} {L : ℕ}
    {tr1 tr2 : ℕ → P → Prop} (Θ : P → ℝ) (hcd : 0 < cd) (h1 : Sys F m b cd w1 L tr1)
    (h2 : Sys F m b cd w2 L tr2) (φ ψ : P → ℂ) {k l : ℕ} (hl : l < L)
    (hg : ∀ x ∈ F, Dk F m b w2 tr2 l ψ x ≠ 0 → ∀ x' ∈ F,
      q w2 (l + 1) x' = q w2 (l + 1) x → q w1 k x' = q w1 k x)
    (rep : P → P) (hrep : ∀ x x', q w2 (l + 1) x' = q w2 (l + 1) x → rep x' = rep x) :
    B Θ F m (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ) -
      ∑ x ∈ F, rega1_d F m b w1 tr1 k φ x * op Θ F (fun y => b y * m y) x *
        Dk F m b w2 tr2 l ψ x * m x =
    ∑ x ∈ F, ∑ y ∈ F, (K Θ x y - K Θ (rep x) y) *
      (Dk F m b w1 tr1 k φ y - rega1_d F m b w1 tr1 k φ x * b y) * Dk F m b w2 tr2 l ψ x *
        m x * m y := by
  have e2 : ∑ x ∈ F, ∑ y ∈ F, K Θ (rep x) y *
      (Dk F m b w1 tr1 k φ y - rega1_d F m b w1 tr1 k φ x * b y) * Dk F m b w2 tr2 l ψ x *
        m x * m y = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← Finset.sum_mul, rega1_cancel hcd h2 ψ hl (fun x => K Θ (rep x) y *
      (Dk F m b w1 tr1 k φ y - rega1_d F m b w1 tr1 k φ x * b y)) ?_, zero_mul]
    intro x hx h0 x' hx' h
    simp only [hrep x x' h, rega1_d_congr h1 φ (hg x hx h0 x' hx' h)]
  refine Eq.trans ?_ (add_zero _)
  rw [← e2, ← sub_eq_zero]
  unfold B op
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  ring

private theorem rega1_schur2 {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x)
    (A : P → P → ℝ) (hA : ∀ x ∈ F, ∀ y ∈ F, 0 ≤ A x y) {S : ℝ} (hS : 0 ≤ S)
    (h1 : ∀ x ∈ F, ∑ y ∈ F, A x y * m y ≤ S) (h2 : ∀ y ∈ F, ∑ x ∈ F, A x y * m x ≤ S)
    (f d G : P → ℂ) :
    ∑ x ∈ F, ∑ y ∈ F, A x y * (‖f y‖ + ‖d x‖) * ‖G x‖ * m x * m y ≤
      S * (nn F m f + nn F m d) * nn F m G := by
  have hm' : ∀ x ∈ F, 0 ≤ m x := fun x hx => (hm x hx).le
  have e1 := rega1_schur F F A m (fun x => ‖G x‖) m (fun y => ‖f y‖) S hS hA hm' hm' h1 h2
  have e2 : ∑ x ∈ F, ∑ y ∈ F, A x y * (‖d x‖ * ‖G x‖ * m x) * m y ≤
      S * (nn F m d * nn F m G) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (rega1_cs F m (fun x => ‖d x‖)
      (fun x => ‖G x‖) hm') hS)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h1 x hx)
      (mul_nonneg (mul_nonneg (norm_nonneg (d x)) (norm_nonneg (G x))) (hm' x hx)))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have e3 : ∑ x ∈ F, ∑ y ∈ F, A x y * (‖f y‖ + ‖d x‖) * ‖G x‖ * m x * m y =
      ∑ x ∈ F, ∑ y ∈ F, A x y * (‖G x‖ * ‖f y‖) * (m x * m y) +
      ∑ x ∈ F, ∑ y ∈ F, A x y * (‖d x‖ * ‖G x‖ * m x) * m y := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e3]
  refine (add_le_add e1 e2).trans (le_of_eq ?_)
  unfold nn
  ring

private theorem rega1_pair (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) : ∃ C > 0, ∀ (F : Finset P)
    (m : P → ℝ) (b : P → ℂ) (Θ : P → ℝ) (L m0 : ℕ) (w1 w2 : P) (tr1 tr2 : ℕ → P → Prop),
    Sys F m b cd w1 L tr1 → Sys F m b cd w2 L tr2 → KH F m b Θ C1 → Sup F Θ w1 L tr1 →
    ∀ φ ψ : P → ℂ, Good F m b w1 w2 L tr2 m0 ψ → ∀ k < L, ∀ l < L, l + 1 + m0 ≤ k →
    ‖B Θ F m (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ) -
      ∑ x ∈ F, rega1_d F m b w1 tr1 k φ x * op Θ F (fun y => b y * m y) x *
        Dk F m b w2 tr2 l ψ x * m x‖ ≤
      C * (√(1 / 2) ^ (k - l) *
        (nn F m (Dk F m b w1 tr1 k φ) * nn F m (Dk F m b w2 tr2 l ψ))) := by
  obtain ⟨C, hC, hreg⟩ := rega1_reg
  obtain ⟨C2, hC2, hsum⟩ := mart_sum cd hcd
  refine ⟨C * 2 * 64 * C1 * (1 + C2), by positivity, ?_⟩
  intro F m b Θ L m0 w1 w2 tr1 tr2 h1 h2 hK hsup φ ψ hgood k hk l hl hkl
  have hq0 : ∀ x : P, q w2 (l + 1) (Function.invFun (q w2 (l + 1)) (q w2 (l + 1) x)) =
      q w2 (l + 1) x := fun x => Function.invFun_eq ⟨x, rfl⟩
  obtain ⟨hr1, hr2⟩ := rega1_rho (k := k) (l := l) (by omega)
  have hρ : (0 : ℝ) < 2 ^ ((k + l + 1) / 2) := by positivity
  have hball : ∀ x ∈ F, Dk F m b w2 tr2 l ψ x ≠ 0 → ∀ z,
      dst x z ≤ 10 * 2 ^ ((k + l + 1) / 2) → q w1 k z = q w1 k x :=
    fun x hx h0 z hz => hgood l hl x hx h0 x rfl k hkl hk.le z hz
  have hg : ∀ x ∈ F, Dk F m b w2 tr2 l ψ x ≠ 0 → ∀ x' ∈ F,
      q w2 (l + 1) x' = q w2 (l + 1) x → q w1 k x' = q w1 k x := by
    intro x hx h0 x' _ h
    refine hball x hx h0 x' ((dst_of_q h.symm).trans ?_)
    linarith
  rw [rega1_split Θ hcd h1 h2 φ ψ hl hg
    (fun x => Function.invFun (q w2 (l + 1)) (q w2 (l + 1) x)) (fun x x' h => by simp only [h])]
  obtain ⟨p1, p2⟩ := rega1_pois h1.mpos hK hC1 hρ
  have key := rega1_schur2 h1.mpos
    (fun x y => 1 / (dst x y + max (2 ^ ((k + l + 1) / 2)) (Θ x)) ^ 2)
    (fun x _ y _ => by positivity) (by positivity) p1 p2 (Dk F m b w1 tr1 k φ)
    (rega1_d F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ)
  have hd : nn F m (rega1_d F m b w1 tr1 k φ) ≤ C2 * nn F m (Dk F m b w1 tr1 k φ) :=
    (rega1_nn_mono h1.mpos (rega1_d_le F m b w1 tr1 φ k)).trans
      (((hsum F m b w1 L tr1 h1 φ).2 k hk).1)
  have hpt : ∀ x ∈ F, ∀ y ∈ F, ‖(K Θ x y -
      K Θ (Function.invFun (q w2 (l + 1)) (q w2 (l + 1) x)) y) *
      (Dk F m b w1 tr1 k φ y - rega1_d F m b w1 tr1 k φ x * b y) * Dk F m b w2 tr2 l ψ x *
        m x * m y‖ ≤ C * 2 ^ (l + 1) *
      (1 / (dst x y + max (2 ^ ((k + l + 1) / 2)) (Θ x)) ^ 2 *
        (‖Dk F m b w1 tr1 k φ y‖ + ‖rega1_d F m b w1 tr1 k φ x‖) * ‖Dk F m b w2 tr2 l ψ x‖ *
        m x * m y) := by
    intro x hx y hy
    have hmx := (h1.mpos x hx).le
    have hmy := (h1.mpos y hy).le
    have hrhs : 0 ≤ C * 2 ^ (l + 1) *
      (1 / (dst x y + max (2 ^ ((k + l + 1) / 2)) (Θ x)) ^ 2 *
        (‖Dk F m b w1 tr1 k φ y‖ + ‖rega1_d F m b w1 tr1 k φ x‖) * ‖Dk F m b w2 tr2 l ψ x‖ *
        m x * m y) := by positivity
    by_cases h0 : Dk F m b w2 tr2 l ψ x = 0
    · refine le_trans (le_of_eq ?_) hrhs
      rw [h0, mul_zero, zero_mul, zero_mul, norm_zero]
    rcases rega1_far h1 hK.lip hsup φ hk.le hx (hball x hx h0) y with h | h
    · rw [h, mul_zero, zero_mul, zero_mul, zero_mul, norm_zero]
      exact hrhs
    · have a1 := hreg Θ hK.lip x (Function.invFun (q w2 (l + 1)) (q w2 (l + 1) x)) y _ _
        (by positivity) hr1 (dst_of_q (hq0 x).symm) h
      have a2 : ‖Dk F m b w1 tr1 k φ y - rega1_d F m b w1 tr1 k φ x * b y‖ ≤
          ‖Dk F m b w1 tr1 k φ y‖ + ‖rega1_d F m b w1 tr1 k φ x‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (h1.bb y)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hmx,
        Complex.norm_of_nonneg hmy]
      have a3 := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      have a4 := mul_le_mul_of_nonneg_right a3
        (mul_nonneg (mul_nonneg (norm_nonneg (Dk F m b w2 tr2 l ψ x)) hmx) hmy)
      refine le_trans (le_of_eq ?_) (a4.trans (le_of_eq ?_)) <;> ring
  have hn := (norm_sum_le_of_le F fun x hx => norm_sum_le_of_le F fun y hy => hpt x hx y hy)
  simp only [← Finset.mul_sum] at hn
  refine hn.trans ((mul_le_mul_of_nonneg_left key (by positivity)).trans ?_)
  have hf0 : 0 ≤ nn F m (Dk F m b w1 tr1 k φ) := Real.sqrt_nonneg _
  have hG0 : 0 ≤ nn F m (Dk F m b w2 tr2 l ψ) := Real.sqrt_nonneg _
  have hd0 : 0 ≤ nn F m (rega1_d F m b w1 tr1 k φ) := Real.sqrt_nonneg _
  clear hn hpt key hball hg
  generalize nn F m (Dk F m b w1 tr1 k φ) = a at *
  generalize nn F m (Dk F m b w2 tr2 l ψ) = g at *
  generalize nn F m (rega1_d F m b w1 tr1 k φ) = d at *
  have b1 : (2 : ℝ) ^ l / 2 ^ ((k + l + 1) / 2) * ((a + d) * g) ≤
      √(1 / 2) ^ (k - l) * ((1 + C2) * a * g) := by
    refine mul_le_mul hr2 (mul_le_mul_of_nonneg_right (by linarith) hG0) ?_ (by positivity)
    exact mul_nonneg (add_nonneg hf0 hd0) hG0
  have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ C * 2 * 64 * C1 by positivity)
  refine le_trans (le_of_eq ?_) (b2.trans (le_of_eq ?_))
  · rw [pow_succ]
    ring
  · ring

open scoped Classical in
/-- small squares of `ψ`: everything except the paraproduct -/
private theorem small_ker (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) : ∃ C > 0, ∀ (F : Finset P) (m
    : P → ℝ)
    (b : P → ℂ) (Θ : P → ℝ) (L m0 : ℕ) (w1 w2 : P) (tr1 tr2 : ℕ → P → Prop),
    Sys F m b cd w1 L tr1 → Sys F m b cd w2 L tr2 → KH F m b Θ C1 → Sup F Θ w1 L tr1 →
    ∀ φ ψ : P → ℂ, Good F m b w1 w2 L tr2 m0 ψ →
    ‖∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with l + 1 + m0 ≤ k,
        B Θ F m (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ) -
      ∑ l ∈ Finset.range L, ∑ x ∈ F, (∑ k ∈ Finset.range L with l + 1 + m0 ≤ k,
        if tr1 k x then co F m b w1 k φ x - co F m b w1 (k + 1) φ x else 0) *
        op Θ F (fun y => b y * m y) x * Dk F m b w2 tr2 l ψ x * m x‖
      ≤ C * nn F m φ * nn F m ψ := by
  obtain ⟨C, hC, hpair⟩ := rega1_pair cd C1 hcd hC1
  obtain ⟨C2, hC2, hsum⟩ := mart_sum cd hcd
  have hs1 : √(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have hs0 : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
  have hs2 : 0 < (1 - √(1 / 2 : ℝ))⁻¹ := inv_pos.2 (by linarith)
  refine ⟨C * ((1 - √(1 / 2 : ℝ))⁻¹ * C2), by positivity, ?_⟩
  intro F m b Θ L m0 w1 w2 tr1 tr2 h1 h2 hK hsup φ ψ hgood
  have e : ∑ l ∈ Finset.range L, ∑ x ∈ F, (∑ k ∈ Finset.range L with l + 1 + m0 ≤ k,
        if tr1 k x then co F m b w1 k φ x - co F m b w1 (k + 1) φ x else 0) *
        op Θ F (fun y => b y * m y) x * Dk F m b w2 tr2 l ψ x * m x =
      ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with l + 1 + m0 ≤ k,
        ∑ x ∈ F, rega1_d F m b w1 tr1 k φ x * op Θ F (fun y => b y * m y) x *
        Dk F m b w2 tr2 l ψ x * m x := by
    rw [Finset.sum_comm' (t' := Finset.range L)
      (s' := fun l => {k ∈ Finset.range L | l + 1 + m0 ≤ k})
      (fun k l => by simp only [Finset.mem_filter, Finset.mem_range]; tauto)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold rega1_d
    rfl
  rw [e]
  simp only [← Finset.sum_sub_distrib]
  have hn := norm_sum_le_of_le (Finset.range L) fun k hk =>
    norm_sum_le_of_le ({l ∈ Finset.range L | l + 1 + m0 ≤ k}) fun l hl =>
      hpair F m b Θ L m0 w1 w2 tr1 tr2 h1 h2 hK hsup φ ψ hgood k (Finset.mem_range.1 hk) l
        (Finset.mem_range.1 (Finset.mem_filter.1 hl).1) (Finset.mem_filter.1 hl).2
  simp only [← Finset.mul_sum] at hn
  refine hn.trans ?_
  have hd := rega1_disc hs0 hs1 L m0 (fun k => nn F m (Dk F m b w1 tr1 k φ))
    (fun l => nn F m (Dk F m b w2 tr2 l ψ))
  have hφ0 : 0 ≤ nn F m φ := Real.sqrt_nonneg _
  have hψ0 : 0 ≤ nn F m ψ := Real.sqrt_nonneg _
  have g1 := Real.sqrt_le_sqrt (hsum F m b w1 L tr1 h1 φ).1
  have g2 := Real.sqrt_le_sqrt (hsum F m b w2 L tr2 h2 ψ).1
  rw [Real.sqrt_mul hC2.le, Real.sqrt_sq hφ0] at g1
  rw [Real.sqrt_mul hC2.le, Real.sqrt_sq hψ0] at g2
  have g3 := mul_le_mul g1 g2 (Real.sqrt_nonneg _) (by positivity)
  have g4 := mul_le_mul_of_nonneg_left g3 hs2.le
  rw [← mul_assoc] at g4
  refine (mul_le_mul_of_nonneg_left (hd.trans g4) hC.le).trans (le_of_eq ?_)
  have := Real.mul_self_sqrt hC2.le
  linear_combination (C * (1 - √(1 / 2 : ℝ))⁻¹ * nn F m φ * nn F m ψ) * this

end

/-! ### The paraproduct -/

section

private theorem rega2_memf {F : Finset P} {p : P → Prop} {i : DecidablePred p} {x : P}
    (h : x ∈ @Finset.filter P p i F) : x ∈ F ∧ p x := by
  rwa [Finset.mem_filter] at h

private theorem rega2_ff {F : Finset P} {p U : P → Prop} {i : DecidablePred p}
    {i' : ∀ x, Decidable (U x)} {i'' : DecidablePred U} {g : P → ℝ} (hg : ∀ x ∈ F, 0 ≤ g x) :
    ∑ x ∈ @Finset.filter P p i F, @ite _ (U x) (i' x) (g x) 0 ≤
      ∑ x ∈ @Finset.filter P U i'' F, g x := by
  obtain rfl : i'' = fun x => i' x := Subsingleton.elim _ _
  rw [Finset.sum_filter (fun x => U x)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => ?_
  have := hg x hx
  split_ifs <;> [exact this; exact le_rfl]

open scoped Classical in
private theorem rega2_fiber (F : Finset P) (r : P → P) (g1 g2 : P → ℂ)
    (h : ∀ x ∈ F, ∑ y ∈ F with r y = r x, g1 y = ∑ y ∈ F with r y = r x, g2 y) :
    ∑ x ∈ F, g1 x = ∑ x ∈ F, g2 x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := F.image r)
    (fun x hx => Finset.mem_image_of_mem r hx) g1,
    ← Finset.sum_fiberwise_of_maps_to (g := r) (t := F.image r)
    (fun x hx => Finset.mem_image_of_mem r hx) g2]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  exact h x hx

open scoped Classical in
private theorem rega2_tele (a : ℕ → ℂ) (T : ℕ → Prop) (hT : ∀ k, T k → T (k + 1)) (n L : ℕ)
    (hTL : T L) (hn : n ≤ L) : ∃ j, n ≤ j ∧ j ≤ L ∧ T j ∧ (∀ i, n ≤ i → i < j → ¬ T i) ∧
    ∑ k ∈ Finset.range L with n ≤ k, (if T k then a k - a (k + 1) else 0) = a j - a L := by
  have hex : ∃ j, n ≤ j ∧ T j := ⟨L, hn, hTL⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have h3 : Nat.find hex ≤ L := Nat.find_min' hex ⟨hn, hTL⟩
  have h4 : ∀ i, n ≤ i → i < Nat.find hex → ¬ T i := fun i hi hij hTi =>
    Nat.find_min hex hij ⟨hi, hTi⟩
  generalize Nat.find hex = j at h1 h2 h3 h4
  refine ⟨j, h1, h3, h2, h4, ?_⟩
  have h5 : ∀ k, j ≤ k → T k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact h2
    | succ k _ ih => exact hT k ih
  have h6 : ∀ M, j ≤ M → ∑ k ∈ Finset.Ico j M, (a k - a (k + 1)) = a j - a M := fun M hM => by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
  rw [← h6 L h3, ← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hk, hnk, hTk⟩
    exact ⟨not_lt.1 fun hlt => h4 k hnk hlt hTk, hk⟩
  · rintro ⟨hjk, hk⟩
    exact ⟨hk, h1.trans hjk, h5 k hjk⟩

private theorem rega2_ci {F : Finset P} {m : P → ℝ} {w : P} {k : ℕ} {f : P → ℂ} {x y : P}
    (h : q w k x = q w k y) : ci F m w k f x = ci F m w k f y := by
  simp only [ci, h]

private theorem rega2_co {F : Finset P} {m : P → ℝ} {b : P → ℂ} {w : P} {k : ℕ} {f : P → ℂ}
    {x y : P} (h : q w k x = q w k y) : co F m b w k f x = co F m b w k f y := by
  simp only [co, rega2_ci h]

/-- the square of `y` carries a nonzero part of the difference -/
private def rega2_gd (F : Finset P) (D : ℕ → P → ℂ) (w : P) (l : ℕ) (y : P) : Prop :=
  ∃ z ∈ F, q w (l + 1) z = q w (l + 1) y ∧ D l z ≠ 0

private theorem rega2_good {F : Finset P} {m : P → ℝ} {b : P → ℂ} {w1 w2 : P} {L m0 : ℕ}
    {tr2 : ℕ → P → Prop} {ψ : P → ℂ} (hG : Good F m b w1 w2 L tr2 m0 ψ) {l : ℕ} (hl : l < L)
    {x y : P} (hx : rega2_gd F (fun l => Dk F m b w2 tr2 l ψ) w2 l x)
    (hxy : q w2 (l + 1) y = q w2 (l + 1) x) {k : ℕ} (hk : l + 1 + m0 ≤ k) (hkL : k ≤ L) :
    q w1 k y = q w1 k x := by
  obtain ⟨z, hz, hzx, hD⟩ := hx
  refine hG l hl z hz hD x hzx.symm k hk hkL y ((dst_of_q hxy.symm).trans ?_)
  have h1 : (2 : ℝ) ^ (l + 1) ≤ 2 ^ ((k + l + 1) / 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (0 : ℝ) < 2 ^ (l + 1) := by positivity
  linarith

private theorem rega2_cm {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) (w : P) (k : ℕ)
    {x : P} (hx : x ∈ F) : 0 < cm F m w k x := by
  unfold cm ms
  refine Finset.sum_pos (fun y hy => hm y (rega2_memf hy).1) ⟨x, ?_⟩
  simp [hx]

private theorem rega2_cobd {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} (hcd : 0 < cd) {w : P}
    {L : ℕ} {tr : ℕ → P → Prop} (hS : Sys F m b cd w L tr) (f : P → ℂ) {k : ℕ} (hk : k ≤ L)
    {x : P} (hx : x ∈ F) (ht : tr k x) :
    ‖co F m b w k f x‖ ^ 2 ≤ cd⁻¹ ^ 2 * (‖ci F m w k f x‖ / cm F m w k x) ^ 2 := by
  have h0 := rega2_cm hS.mpos w k hx
  have h1 := hS.acc k hk x hx ht
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [co, norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h1).trans (le_of_eq ?_)
  field_simp

open scoped Classical in
/-- one Carleson estimate: `s l j y` selects at most one `j` for each `l`, `y` -/
private theorem rega2_pack {F : Finset P} {m : P → ℝ} {b h : P → ℂ} {cd C1 C : ℝ} {w1 w2 : P}
    {L : ℕ} {tr1 : ℕ → P → Prop} (hS : Sys F m b cd w1 L tr1) (hC : 0 < C) (hC1 : 1 ≤ C1)
    (hh : ∀ x ∈ F, ‖h x‖ ≤ C1) (hs : ℕ → P → ℂ)
    (hd : ∀ U : P → Prop, ∑ k ∈ Finset.range L,
      ∑ y ∈ F with (∀ z ∈ F, q w2 (k + 1) z = q w2 (k + 1) y → U z), ‖hs k y‖ ^ 2 * m y
        ≤ C * ∑ y ∈ F with U y, ‖h y‖ ^ 2 * m y)
    (s : ℕ → ℕ → P → Prop) (hs1 : ∀ l < L, ∀ j ≤ L, ∀ y ∈ F, s l j y → ∀ k, j ≤ k → k ≤ L →
      ∀ z ∈ F, q w2 (l + 1) z = q w2 (l + 1) y → q w1 k z = q w1 k y)
    (hs2 : ∀ l j j' y, s l j y → s l j' y → j = j') (φ : P → ℂ) :
    ∑ l ∈ Finset.range L, ∑ y ∈ F, (∑ j ∈ Finset.range (L + 1),
      if s l j y then (‖ci F m w1 j φ y‖ / cm F m w1 j y) ^ 2 else 0) * ‖hs l y‖ ^ 2 * m y
      ≤ 4 * (C * C1 ^ 2) * nn F m φ ^ 2 := by
  have key := carleson (F := F) (m := m) (w := w1) (L := L) hS.mpos hS.top
    (fun j y => ∑ l ∈ Finset.range L, if s l j y then ‖hs l y‖ ^ 2 else 0)
    (fun j y => Finset.sum_nonneg fun l _ => by split_ifs <;> positivity) (C * C1 ^ 2)
    (by positivity) ?_ φ
  · refine le_trans (le_of_eq ?_) key
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  · intro k hk x hx
    have h1 : ∀ l ∈ Finset.range L, ∀ y ∈ F.filter (fun y => q w1 k y = q w1 k x),
        ∑ j ∈ Finset.range (k + 1), (if s l j y then ‖hs l y‖ ^ 2 else 0) * m y ≤
        if (∀ z ∈ F, q w2 (l + 1) z = q w2 (l + 1) y → q w1 k z = q w1 k x) then
          ‖hs l y‖ ^ 2 * m y else 0 := by
      intro l hl y hy
      obtain ⟨hyF, hyx⟩ := rega2_memf hy
      have hm := (hS.mpos y hyF).le
      by_cases hex : ∃ j ∈ Finset.range (k + 1), s l j y
      · obtain ⟨j, hj, hsj⟩ := hex
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [Finset.sum_eq_single_of_mem j hj fun j' _ hne => by
          rw [ite_eq_right fun hc => hne (hs2 l j' j y hc hsj), zero_mul],
          ite_eq_left hsj, ite_eq_left]
        intro z hz hzy
        rw [hs1 l (Finset.mem_range.1 hl) j (hjk.trans hk) y hyF hsj k hjk hk z hz hzy, hyx]
      · rw [Finset.sum_eq_zero fun j hj => by rw [ite_eq_right fun hc => hex ⟨j, hj, hc⟩, zero_mul]]
        split_ifs <;> positivity
    have h2 : ∑ j ∈ Finset.range (k + 1), ms F (fun y => (∑ l ∈ Finset.range L,
        if s l j y then ‖hs l y‖ ^ 2 else 0) * m y) (fun y => q w1 k y = q w1 k x) =
        ∑ l ∈ Finset.range L, ∑ y ∈ F with q w1 k y = q w1 k x,
          ∑ j ∈ Finset.range (k + 1), (if s l j y then ‖hs l y‖ ^ 2 else 0) * m y := by
      simp only [ms, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
    rw [h2]
    refine (Finset.sum_le_sum fun l hl => Finset.sum_le_sum (h1 l hl)).trans ?_
    refine (Finset.sum_le_sum fun l _ => ?_).trans
      ((hd fun z => q w1 k z = q w1 k x).trans ?_)
    · exact rega2_ff fun y hy => mul_nonneg (by positivity) (hS.mpos y hy).le
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      rw [cm, ms, Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hyF := (rega2_memf hy).1
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hh y hyF) 2)
        (hS.mpos y hyF).le

private theorem rega2_nn {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) (f : P → ℂ) :
    nn F m f ^ 2 = ∑ x ∈ F, ‖f x‖ ^ 2 * m x :=
  Real.sq_sqrt (Finset.sum_nonneg fun x hx => mul_nonneg (by positivity) (hm x hx).le)

/-- Cauchy–Schwarz for a double sum -/
private theorem rega2_cs {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) (L : ℕ)
    (a : ℕ → P → ℝ) (g D : ℕ → P → ℂ) (u : ℕ → P → ℂ) {X Y : ℝ}
    (hu : ∀ l < L, ∀ x ∈ F, D l x ≠ 0 → ‖u l x‖ ^ 2 ≤ a l x) (ha : ∀ l x, 0 ≤ a l x)
    (hX : ∑ l ∈ Finset.range L, ∑ x ∈ F, a l x * ‖g l x‖ ^ 2 * m x ≤ X)
    (hY : ∑ l ∈ Finset.range L, ∑ x ∈ F, ‖D l x‖ ^ 2 * m x ≤ Y) :
    ‖∑ l ∈ Finset.range L, ∑ x ∈ F, u l x * g l x * D l x * m x‖ ≤ √X * √Y := by
  have h1 : ‖∑ l ∈ Finset.range L, ∑ x ∈ F, u l x * g l x * D l x * m x‖ ≤
      ∑ p ∈ Finset.range L ×ˢ F, (√(a p.1 p.2) * ‖g p.1 p.2‖ * √(m p.2)) *
        (‖D p.1 p.2‖ * √(m p.2)) := by
    rw [Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    have hmx := (hm x hx).le
    have e : (√(a l x) * ‖g l x‖ * √(m x)) * (‖D l x‖ * √(m x)) =
        √(a l x) * ‖g l x‖ * ‖D l x‖ * m x := by
      calc _ = √(a l x) * ‖g l x‖ * ‖D l x‖ * (√(m x) * √(m x)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hmx]
    simp only [e]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmx]
    by_cases hD : D l x = 0
    · simp [hD]
    · have := Real.le_sqrt_of_sq_le (hu l (Finset.mem_range.1 hl) x hx hD)
      gcongr
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  rw [Finset.sum_product, Finset.sum_product]
  refine mul_le_mul (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) hX))
    (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) hY)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x hx => ?_
    simp only [mul_pow]
    rw [Real.sq_sqrt (ha l x), Real.sq_sqrt (hm x hx).le]
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x hx => ?_
    simp only [mul_pow]
    rw [Real.sq_sqrt (hm x hx).le]

open scoped Classical in
/-- the paraproduct coefficient -/
private def rega2_A (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w1 : P) (tr1 : ℕ → P → Prop)
    (L m0 : ℕ) (φ : P → ℂ) (l : ℕ) (x : P) : ℂ :=
  ∑ k ∈ Finset.range L with l + 1 + m0 ≤ k,
    if tr1 k x then co F m b w1 k φ x - co F m b w1 (k + 1) φ x else 0

open scoped Classical in
private theorem rega2_swap {F : Finset P} {m : P → ℝ} {b h g : P → ℂ} {cd : ℝ} {w1 w2 : P}
    {L m0 : ℕ} {tr1 tr2 : ℕ → P → Prop} (hS : Sys F m b cd w1 L tr1) {φ ψ : P → ℂ}
    (hG : Good F m b w1 w2 L tr2 m0 ψ) {l : ℕ} (hl : l < L)
    (hd : ∀ x ∈ F, ∑ y ∈ F with q w2 (l + 1) y = q w2 (l + 1) x, h y * Dk F m b w2 tr2 l ψ y * m y =
      ∑ y ∈ F with q w2 (l + 1) y = q w2 (l + 1) x, g y * Dk F m b w2 tr2 l ψ y * m y) :
    ∑ x ∈ F, rega2_A F m b w1 tr1 L m0 φ l x * h x * Dk F m b w2 tr2 l ψ x * m x =
    ∑ x ∈ F, rega2_A F m b w1 tr1 L m0 φ l x * g x * Dk F m b w2 tr2 l ψ x * m x := by
  refine rega2_fiber F (q w2 (l + 1)) _ _ fun x hx => ?_
  by_cases hgd : rega2_gd F (fun l => Dk F m b w2 tr2 l ψ) w2 l x
  · have hA : ∀ y, q w2 (l + 1) y = q w2 (l + 1) x →
        rega2_A F m b w1 tr1 L m0 φ l y = rega2_A F m b w1 tr1 L m0 φ l x := by
      intro y hy
      unfold rega2_A
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      have hk3 := Finset.mem_range.1 hk1
      have e1 := rega2_good hG hl hgd hy hk2 hk3.le
      have e2 := rega2_good hG hl hgd hy (hk2.trans (Nat.le_succ k)) hk3
      rw [rega2_co e1, rega2_co e2]
      simp only [hS.trcube k y x e1]
    have hB : ∀ g : P → ℂ, ∑ y ∈ F with q w2 (l + 1) y = q w2 (l + 1) x,
        rega2_A F m b w1 tr1 L m0 φ l y * g y * Dk F m b w2 tr2 l ψ y * m y =
        rega2_A F m b w1 tr1 L m0 φ l x * ∑ y ∈ F with q w2 (l + 1) y = q w2 (l + 1) x,
          g y * Dk F m b w2 tr2 l ψ y * m y := by
      intro g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hA y (Finset.mem_filter.1 hy).2]
      ring
    rw [hB, hB, hd x hx]
  · refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hyF, hyx⟩ := Finset.mem_filter.1 hy
    have : Dk F m b w2 tr2 l ψ y = 0 := by
      by_contra hne
      exact hgd ⟨y, hyF, hyx, hne⟩
    rw [this]
    ring

private def rega2_s1 (gd : ℕ → P → Prop) (tr : ℕ → P → Prop) (m0 l j : ℕ) (y : P) : Prop :=
  gd l y ∧ l + 1 + m0 ≤ j ∧ tr j y ∧ ∀ i, l + 1 + m0 ≤ i → i < j → ¬ tr i y

private def rega2_s2 (gd : ℕ → P → Prop) (L m0 l j : ℕ) (y : P) : Prop :=
  gd l y ∧ l + 1 + m0 ≤ j ∧ j = L

open scoped Classical in
private theorem rega2_Abd {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} (hcd : 0 < cd)
    {w1 : P} {L : ℕ} (m0 : ℕ) {tr1 : ℕ → P → Prop} (hS : Sys F m b cd w1 L tr1) (φ : P → ℂ)
    (gd : ℕ → P → Prop) {l : ℕ} {x : P} (hx : x ∈ F) (hg : gd l x) :
    ‖rega2_A F m b w1 tr1 L m0 φ l x‖ ^ 2 ≤ 2 * cd⁻¹ ^ 2 *
      ((∑ j ∈ Finset.range (L + 1), if rega2_s1 gd tr1 m0 l j x then
          (‖ci F m w1 j φ x‖ / cm F m w1 j x) ^ 2 else 0) +
        ∑ j ∈ Finset.range (L + 1), if rega2_s2 gd L m0 l j x then
          (‖ci F m w1 j φ x‖ / cm F m w1 j x) ^ 2 else 0) := by
  have hnn : ∀ s : ℕ → Prop, ∀ j ∈ Finset.range (L + 1),
      0 ≤ if s j then (‖ci F m w1 j φ x‖ / cm F m w1 j x) ^ 2 else 0 := fun s j _ => by
    split_ifs <;> positivity
  by_cases hL : l + 1 + m0 ≤ L
  · obtain ⟨j, h1, h2, h3, h4, h5⟩ := rega2_tele (fun k => co F m b w1 k φ x) (fun k => tr1 k x)
      (fun k => hS.trup k x) (l + 1 + m0) L (hS.trtop x hx) hL
    have e : rega2_A F m b w1 tr1 L m0 φ l x = co F m b w1 j φ x - co F m b w1 L φ x := h5
    have c1 := rega2_cobd hcd hS φ h2 hx h3
    have c2 := rega2_cobd hcd hS φ le_rfl hx (hS.trtop x hx)
    have d1 := Finset.single_le_sum (hnn fun j => rega2_s1 gd tr1 m0 l j x)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h2))
    have d2 := Finset.single_le_sum (hnn fun j => rega2_s2 gd L m0 l j x)
      (Finset.mem_range.2 (Nat.lt_succ_self L))
    rw [ite_eq_left ⟨hg, h1, h3, h4⟩] at d1
    rw [ite_eq_left ⟨hg, hL, rfl⟩] at d2
    have t : ‖co F m b w1 j φ x - co F m b w1 L φ x‖ ^ 2 ≤
        2 * (‖co F m b w1 j φ x‖ ^ 2 + ‖co F m b w1 L φ x‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
    rw [e]
    calc _ ≤ _ := t
      _ ≤ 2 * (cd⁻¹ ^ 2 * (‖ci F m w1 j φ x‖ / cm F m w1 j x) ^ 2 +
          cd⁻¹ ^ 2 * (‖ci F m w1 L φ x‖ / cm F m w1 L x) ^ 2) := by gcongr
      _ = 2 * cd⁻¹ ^ 2 * ((‖ci F m w1 j φ x‖ / cm F m w1 j x) ^ 2 +
          (‖ci F m w1 L φ x‖ / cm F m w1 L x) ^ 2) := by ring
      _ ≤ _ := by gcongr
  · have e : rega2_A F m b w1 tr1 L m0 φ l x = 0 := by
      unfold rega2_A
      rw [Finset.filter_false_of_mem, Finset.sum_empty]
      intro k hk
      have := Finset.mem_range.1 hk
      omega
    rw [e, norm_zero, zero_pow two_ne_zero]
    have a1 := Finset.sum_nonneg (hnn fun j => rega2_s1 gd tr1 m0 l j x)
    have a2 := Finset.sum_nonneg (hnn fun j => rega2_s2 gd L m0 l j x)
    exact mul_nonneg (by positivity) (add_nonneg a1 a2)

open scoped Classical in
/-- the paraproduct -/
private theorem small_para (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) : ∃ C > 0, ∀ (F : Finset P)
    (m : P → ℝ) (b : P → ℂ) (h : P → ℂ) (L m0 : ℕ) (w1 w2 : P) (tr1 tr2 : ℕ → P → Prop),
    Sys F m b cd w1 L tr1 → Sys F m b cd w2 L tr2 → (∀ x ∈ F, ‖h x‖ ≤ C1) →
    ∀ φ ψ : P → ℂ, Good F m b w1 w2 L tr2 m0 ψ →
    ‖∑ l ∈ Finset.range L, ∑ x ∈ F, (∑ k ∈ Finset.range L with l + 1 + m0 ≤ k,
        if tr1 k x then co F m b w1 k φ x - co F m b w1 (k + 1) φ x else 0) *
        h x * Dk F m b w2 tr2 l ψ x * m x‖ ≤ C * nn F m φ * nn F m ψ := by
  obtain ⟨Cs, hCs, hsum⟩ := mart_sum cd hcd
  obtain ⟨C, hC, hdual⟩ := mart_dual cd hcd
  refine ⟨√(2 * cd⁻¹ ^ 2 * (8 * (C * C1 ^ 2))) * √Cs, by positivity, ?_⟩
  intro F m b h L m0 w1 w2 tr1 tr2 hS1 hS2 hh φ ψ hG
  obtain ⟨hs, hd1, hd2⟩ := hdual F m b w2 L tr2 hS2 h
  have hm := hS1.mpos
  have hY : ∑ l ∈ Finset.range L, ∑ x ∈ F, ‖Dk F m b w2 tr2 l ψ x‖ ^ 2 * m x ≤
      Cs * nn F m ψ ^ 2 := by
    refine le_trans (le_of_eq ?_) (hsum F m b w2 L tr2 hS2 ψ).1
    exact Finset.sum_congr rfl fun l _ => (rega2_nn hm _).symm
  set gd := rega2_gd F (fun l => Dk F m b w2 tr2 l ψ) w2 with hgd
  have hp1 := rega2_pack hS1 hC hC1 hh hs hd2 (rega2_s1 gd tr1 m0)
    (fun l hl j _ y _ hs k hjk hk z _ hzy => rega2_good hG hl hs.1 hzy (hs.2.1.trans hjk) hk)
    (fun l j j' y h1 h2 => by
      rcases lt_trichotomy j j' with hlt | heq | hlt
      · exact absurd h1.2.2.1 (h2.2.2.2 j h1.2.1 hlt)
      · exact heq
      · exact absurd h2.2.2.1 (h1.2.2.2 j' h2.2.1 hlt)) φ
  have hp2 := rega2_pack hS1 hC hC1 hh hs hd2 (rega2_s2 gd L m0)
    (fun l hl j _ y _ hs k hjk hk z _ hzy => rega2_good hG hl hs.1 hzy (hs.2.1.trans hjk) hk)
    (fun l j j' y h1 h2 => h1.2.2.trans h2.2.2.symm) φ
  have e : ∑ l ∈ Finset.range L, ∑ x ∈ F, rega2_A F m b w1 tr1 L m0 φ l x * h x *
      Dk F m b w2 tr2 l ψ x * m x = ∑ l ∈ Finset.range L, ∑ x ∈ F,
        rega2_A F m b w1 tr1 L m0 φ l x * hs l x * Dk F m b w2 tr2 l ψ x * m x :=
    Finset.sum_congr rfl fun l hl => rega2_swap hS1 hG (Finset.mem_range.1 hl)
      (hd1 l (Finset.mem_range.1 hl) ψ)
  change ‖∑ l ∈ Finset.range L, ∑ x ∈ F, rega2_A F m b w1 tr1 L m0 φ l x * h x *
      Dk F m b w2 tr2 l ψ x * m x‖ ≤ _
  rw [e]
  refine (rega2_cs hm L (fun l x => 2 * cd⁻¹ ^ 2 *
      ((∑ j ∈ Finset.range (L + 1), if rega2_s1 gd tr1 m0 l j x then
          (‖ci F m w1 j φ x‖ / cm F m w1 j x) ^ 2 else 0) +
        ∑ j ∈ Finset.range (L + 1), if rega2_s2 gd L m0 l j x then
          (‖ci F m w1 j φ x‖ / cm F m w1 j x) ^ 2 else 0)) hs
      (fun l => Dk F m b w2 tr2 l ψ) (rega2_A F m b w1 tr1 L m0 φ)
      (X := 2 * cd⁻¹ ^ 2 * (8 * (C * C1 ^ 2)) * nn F m φ ^ 2)
      (fun l _ x hx hD => rega2_Abd hcd m0 hS1 φ gd hx ⟨x, hx, rfl, hD⟩) ?_ ?_ hY).trans ?_
  · intro l x
    refine mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun j _ => ?_)
      (Finset.sum_nonneg fun j _ => ?_)) <;> split_ifs <;> positivity
  · have e2 : ∀ (c : ℝ) (u v : ℕ → P → ℝ), ∑ l ∈ Finset.range L, ∑ x ∈ F,
        c * (u l x + v l x) * ‖hs l x‖ ^ 2 * m x =
        c * (∑ l ∈ Finset.range L, ∑ x ∈ F, u l x * ‖hs l x‖ ^ 2 * m x +
          ∑ l ∈ Finset.range L, ∑ x ∈ F, v l x * ‖hs l x‖ ^ 2 * m x) := by
      intro c u v
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e2, mul_assoc (2 * cd⁻¹ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  · have n1 : 0 ≤ nn F m φ := Real.sqrt_nonneg _
    have n2 : 0 ≤ nn F m ψ := Real.sqrt_nonneg _
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCs.le, Real.sqrt_sq n1, Real.sqrt_sq n2]
    exact le_of_eq (by ring)

end

/-! ### Sum over much smaller squares -/

section

/-- squares of `ψ` much smaller than those of `φ` -/
private theorem reg_small (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) : ∃ C > 0, ∀ (F : Finset P) (m
    : P → ℝ)
    (b : P → ℂ) (Θ : P → ℝ) (L m0 : ℕ) (w1 w2 : P) (tr1 tr2 : ℕ → P → Prop),
    Sys F m b cd w1 L tr1 → Sys F m b cd w2 L tr2 → KH F m b Θ C1 → Sup F Θ w1 L tr1 →
    ∀ φ ψ : P → ℂ, Good F m b w1 w2 L tr2 m0 ψ →
    ‖∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with l + 1 + m0 ≤ k,
        B Θ F m (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ)‖ ≤ C * nn F m φ * nn F m ψ := by
  obtain ⟨A, hA, h1⟩ := small_ker cd C1 hcd hC1
  obtain ⟨A', hA', h2⟩ := small_para cd C1 hcd hC1
  refine ⟨A + A', by positivity, ?_⟩
  intro F m b Θ L m0 w1 w2 tr1 tr2 hS1 hS2 hK hSup φ ψ hG
  have e1 := h1 F m b Θ L m0 w1 w2 tr1 tr2 hS1 hS2 hK hSup φ ψ hG
  have e2 := h2 F m b (op Θ F (fun y => b y * m y)) L m0 w1 w2 tr1 tr2 hS1 hS2 hK.tb φ ψ hG
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
  ring

end

/-! ### Distant squares of comparable size -/

section

/-- the squares of `x` (level `l+1`, lattice `w2`) and `y` (level `k`, lattice `w1`) are far -/
private def farr (w1 w2 : P) (k l : ℕ) (x y : P) : Prop := ∀ x' y', q w2 (l + 1) x' = q w2 (l + 1)
    x →
  q w1 k y' = q w1 k y → 8 * 2 ^ max k l < dst x' y'

/-- Schur's test with weights -/
private theorem regc1_schur {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → κ → ℝ)
    (m : ι → ℝ) (n : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) {A : ℝ}
    (ha : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ a i j) (hm : ∀ i ∈ s, 0 ≤ m i) (hn : ∀ j ∈ t, 0 ≤ n j)
    (h1 : ∀ i ∈ s, ∑ j ∈ t, a i j * n j ≤ A) (h2 : ∀ j ∈ t, ∑ i ∈ s, a i j * m i ≤ A)
    (hA : 0 ≤ A) :
    ∑ i ∈ s, ∑ j ∈ t, a i j * u i * v j * m i * n j ≤
      A * √(∑ i ∈ s, u i ^ 2 * m i) * √(∑ j ∈ t, v j ^ 2 * n j) := by
  have key : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ a i j * m i * n j := fun i hi j hj =>
    mul_nonneg (mul_nonneg (ha i hi j hj) (hm i hi)) (hn j hj)
  have h := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ t)
    (fun p => √(a p.1 p.2 * m p.1 * n p.2) * u p.1) (fun p => √(a p.1 p.2 * m p.1 * n p.2) * v p.2)
  have e0 : ∑ p ∈ s ×ˢ t, √(a p.1 p.2 * m p.1 * n p.2) * u p.1 *
      (√(a p.1 p.2 * m p.1 * n p.2) * v p.2) =
      ∑ i ∈ s, ∑ j ∈ t, a i j * u i * v j * m i * n j := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have := Real.mul_self_sqrt (key i hi j hj)
    calc _ = (√(a i j * m i * n j) * √(a i j * m i * n j)) * (u i * v j) := by ring
      _ = _ := by rw [this]; ring
  have e1 : ∑ p ∈ s ×ˢ t, (√(a p.1 p.2 * m p.1 * n p.2) * u p.1) ^ 2 ≤
      A * ∑ i ∈ s, u i ^ 2 * m i := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have : ∑ j ∈ t, (√(a i j * m i * n j) * u i) ^ 2 =
        (∑ j ∈ t, a i j * n j) * (u i ^ 2 * m i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mul_pow, Real.sq_sqrt (key i hi j hj)]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h1 i hi) (mul_nonneg (sq_nonneg _) (hm i hi))
  have e2 : ∑ p ∈ s ×ˢ t, (√(a p.1 p.2 * m p.1 * n p.2) * v p.2) ^ 2 ≤
      A * ∑ j ∈ t, v j ^ 2 * n j := by
    rw [Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have : ∑ i ∈ s, (√(a i j * m i * n j) * v j) ^ 2 =
        (∑ i ∈ s, a i j * m i) * (v j ^ 2 * n j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (key i hi j hj)]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h2 j hj) (mul_nonneg (sq_nonneg _) (hn j hj))
  rw [e0] at h
  refine h.trans ((mul_le_mul (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  rw [Real.sqrt_mul hA, Real.sqrt_mul hA]
  calc _ = (√A * √A) * √(∑ i ∈ s, u i ^ 2 * m i) * √(∑ j ∈ t, v j ^ 2 * n j) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hA]

private theorem regc1_pois {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) {x : P} {ρ A : ℝ}
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hg : ∀ r, ρ ≤ r → bm F m x r ≤ A * r) :
    ∑ y ∈ F, m y / (dst x y + ρ) ^ 2 ≤ 16 * A / ρ := by
  have h := pois_sum (F := F) (m := fun y => |m y|) (fun y => abs_nonneg _) (x := x) hρ hA
    (fun r hr => by
      refine le_trans (le_of_eq ?_) (hg r hr)
      unfold bm ms
      exact Finset.sum_congr rfl fun y hy => abs_of_pos (hm y (Finset.mem_filter.1 hy).1))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y hy => ?_)) h
  rw [abs_of_pos (hm y hy)]

private theorem regc1_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ 3 * a) :
    1 / a ^ 2 ≤ 9 / b ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- the truncated Poisson kernel -/
private def regc1_p (Θ : P → ℝ) (s : ℝ) (x y : P) : ℝ :=
  open scoped Classical in if s < dst x y then 1 / (dst x y + Θ y) ^ 2 else 0

private theorem regc1_p_nonneg (Θ : P → ℝ) (s : ℝ) (x y : P) : 0 ≤ regc1_p Θ s x y := by
  unfold regc1_p; split_ifs <;> positivity

private theorem regc1_p_le {Θ : P → ℝ} (h : Lip Θ) {s : ℝ} (hs : 0 < s) (x y z : P)
    (hz : z = x ∨ z = y) : regc1_p Θ s x y ≤ 9 / (dst x y + max s (Θ z)) ^ 2 := by
  unfold regc1_p
  have hd := dst_nonneg x y
  have h1 := h.1 y
  have h2 := h.1 z
  have h3 := h.2 x y
  split_ifs with hh
  · refine regc1_inv (by linarith) (by positivity) ?_
    have : max s (Θ z) ≤ s + Θ z := max_le (by linarith) (by linarith)
    rcases hz with rfl | rfl <;> linarith
  · positivity

private theorem regc1_col {F : Finset P} {m : P → ℝ} {b : P → ℂ} {Θ : P → ℝ} {C1 : ℝ}
    (hm : ∀ x ∈ F, 0 < m x) (hC1 : 1 ≤ C1) (hK : KH F m b Θ C1) {s : ℝ} (hs : 0 < s) {y : P}
    (hy : y ∈ F) : ∑ x ∈ F, regc1_p Θ s x y * m x ≤ 144 * C1 / s := by
  have h1 := hK.lip.1 y
  have hp := regc1_pois hm (x := y) (ρ := max s (Θ y)) (A := C1) (by positivity) (by linarith)
    (fun r hr => hK.gr y hy r ((le_max_right _ _).trans hr))
  calc _ ≤ ∑ x ∈ F, 9 * (m x / (dst y x + max s (Θ y)) ^ 2) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have := mul_le_mul_of_nonneg_right (regc1_p_le hK.lip hs x y y (Or.inr rfl)) (hm x hx).le
        refine this.trans (le_of_eq ?_)
        rw [dst_comm y x]; ring
    _ = 9 * ∑ x ∈ F, m x / (dst y x + max s (Θ y)) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 9 * (16 * C1 / max s (Θ y)) := by linarith
    _ ≤ 9 * (16 * C1 / s) := by
        have : 16 * C1 / max s (Θ y) ≤ 16 * C1 / s :=
          div_le_div_of_nonneg_left (by linarith) hs (le_max_left _ _)
        linarith
    _ = _ := by ring

private theorem regc1_row {F : Finset P} {m : P → ℝ} {b : P → ℂ} {Θ : P → ℝ} {C1 : ℝ}
    (hm : ∀ x ∈ F, 0 < m x) (hC1 : 1 ≤ C1) (hK : KH F m b Θ C1) {s : ℝ} (hs : 0 < s) {x : P}
    (hx : x ∈ F) : ∑ y ∈ F, regc1_p Θ s x y * m y ≤ 144 * C1 / s := by
  have h1 := hK.lip.1 x
  have hp := regc1_pois hm (x := x) (ρ := max s (Θ x)) (A := C1) (by positivity) (by linarith)
    (fun r hr => hK.gr x hx r ((le_max_right _ _).trans hr))
  calc _ ≤ ∑ y ∈ F, 9 * (m y / (dst x y + max s (Θ x)) ^ 2) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have := mul_le_mul_of_nonneg_right (regc1_p_le hK.lip hs x y x (Or.inl rfl)) (hm y hy).le
        refine this.trans (le_of_eq ?_)
        ring
    _ = 9 * ∑ y ∈ F, m y / (dst x y + max s (Θ x)) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 9 * (16 * C1 / max s (Θ x)) := by linarith
    _ ≤ 9 * (16 * C1 / s) := by
        have : 16 * C1 / max s (Θ x) ≤ 16 * C1 / s :=
          div_le_div_of_nonneg_left (by linarith) hs (le_max_left _ _)
        linarith
    _ = _ := by ring

private theorem regc1_farr {w1 w2 : P} {k l : ℕ} {x y : P} (h : farr w1 w2 k l x y) :
    8 * 2 ^ max k l < dst x y := h x y rfl rfl

private theorem regc1_farr_congr {w1 w2 : P} {k l : ℕ} {x x' y : P}
    (h : q w2 (l + 1) x = q w2 (l + 1) x') : farr w1 w2 k l x y ↔ farr w1 w2 k l x' y := by
  unfold farr; rw [h]

/-- representative of a level `l` square -/
private def regc1_r (w : P) (l : ℕ) (x : P) : P := Classical.epsilon fun z => q w l z = q w l x

private theorem regc1_r_spec (w : P) (l : ℕ) (x : P) : q w l (regc1_r w l x) = q w l x :=
  Classical.epsilon_spec (p := fun z => q w l z = q w l x) ⟨x, rfl⟩

private theorem regc1_r_congr {w : P} {l : ℕ} {x x' : P} (h : q w l x = q w l x') :
    regc1_r w l x = regc1_r w l x' := by
  unfold regc1_r; rw [h]

open scoped Classical in
/-- a function constant on squares integrates to zero against a function of mean zero -/
private theorem regc1_mean {F : Finset P} {m : P → ℝ} {w : P} {l : ℕ} (g H : P → ℂ)
    (hg : ∀ x ∈ F, ∑ y ∈ F with q w l y = q w l x, g y * m y = 0)
    (hH : ∀ x x', q w l x = q w l x' → H x = H x') : ∑ x ∈ F, H x * g x * m x = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image (q w l)) (g := q w l)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
  rw [← mul_zero (H x), ← hg x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hH y x (Finset.mem_filter.1 hy).2, mul_assoc]

private theorem regc1_diff {C : ℝ} (hC : 0 < C) (hreg : ∀ Θ : P → ℝ, Lip Θ → ∀ x y y',
    2 * dst y y' ≤ dst x y + Θ x → ‖K Θ x y - K Θ x y'‖ ≤ C * dst y y' / (dst x y + Θ x) ^ 2)
    {Θ : P → ℝ} (h : Lip Θ) {w1 w2 : P} {k l : ℕ} {x y : P} (hf : farr w1 w2 k l x y) :
    ‖K Θ x y - K Θ (regc1_r w2 (l + 1) x) y‖ ≤
      C * (4 * 2 ^ l) * regc1_p Θ (2 ^ max k l) x y := by
  have hf1 := regc1_farr hf
  have hd : dst x (regc1_r w2 (l + 1) x) ≤ 4 * 2 ^ l := by
    refine (dst_of_q (regc1_r_spec w2 (l + 1) x).symm).trans (le_of_eq ?_)
    ring
  have hl : (2 : ℝ) ^ l ≤ 2 ^ max k l := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have hpos : (0 : ℝ) < 2 ^ max k l := by positivity
  have hΘ := h.1 y
  have h1 := hreg Θ h y x (regc1_r w2 (l + 1) x) (by rw [dst_comm y x]; linarith)
  rw [ker_antisymm Θ y x, ker_antisymm Θ y (regc1_r w2 (l + 1) x), ← norm_neg]
  rw [show -(-K Θ y x - -K Θ y (regc1_r w2 (l + 1) x)) =
    K Θ y x - K Θ y (regc1_r w2 (l + 1) x) by ring]
  refine h1.trans ?_
  unfold regc1_p
  rw [ite_eq_left (by linarith), dst_comm y x, mul_one_div]
  gcongr

open scoped Classical in
private theorem regc1_pair {C : ℝ} (hC : 0 < C) (hreg : ∀ Θ : P → ℝ, Lip Θ → ∀ x y y',
    2 * dst y y' ≤ dst x y + Θ x → ‖K Θ x y - K Θ x y'‖ ≤ C * dst y y' / (dst x y + Θ x) ^ 2)
    {F : Finset P} {m : P → ℝ} {b : P → ℂ} {Θ : P → ℝ} {C1 : ℝ}
    (hm : ∀ x ∈ F, 0 < m x) (hC1 : 1 ≤ C1) (hK : KH F m b Θ C1) {w1 w2 : P} {k l : ℕ}
    (f g : P → ℂ)
    (hg : ∀ x ∈ F, ∑ y ∈ F with q w2 (l + 1) y = q w2 (l + 1) x, g y * m y = 0) :
    ‖∑ x ∈ F, ∑ y ∈ F, if farr w1 w2 k l x y then K Θ x y * f y * g x * m x * m y else 0‖ ≤
      576 * C * C1 * nn F m f * nn F m g := by
  set r := regc1_r w2 (l + 1) with hr
  have hz : ∑ x ∈ F, ∑ y ∈ F,
      (if farr w1 w2 k l x y then K Θ (r x) y * f y * g x * m x * m y else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    have := regc1_mean (m := m) g
      (fun x => if farr w1 w2 k l x y then K Θ (r x) y * f y * m y else 0) hg (by
        intro x x' h
        simp only [regc1_farr_congr h, hr, regc1_r_congr h])
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this
    split_ifs
    · ring
    · ring
  have hs : ∑ x ∈ F, ∑ y ∈ F,
      (if farr w1 w2 k l x y then K Θ x y * f y * g x * m x * m y else 0) =
      ∑ x ∈ F, ∑ y ∈ F,
      (if farr w1 w2 k l x y then (K Θ x y - K Θ (r x) y) * f y * g x * m x * m y else 0) := by
    rw [← sub_zero (∑ x ∈ F, ∑ y ∈ F, _), ← hz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · ring
    · ring
  rw [hs]
  set s : ℝ := 2 ^ max k l with hsdef
  have hs0 : 0 < s := by positivity
  set D : ℝ := C * (4 * 2 ^ l) with hD
  have hD0 : 0 ≤ D := by positivity
  have hDs : D * (144 * C1 / s) ≤ 576 * C * C1 := by
    have hl : (2 : ℝ) ^ l ≤ s := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have : (2 : ℝ) ^ l / s ≤ 1 := (div_le_one hs0).2 hl
    calc _ = 576 * C * C1 * (2 ^ l / s) := by rw [hD]; ring
      _ ≤ 576 * C * C1 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hb : ‖∑ x ∈ F, ∑ y ∈ F,
      (if farr w1 w2 k l x y then (K Θ x y - K Θ (r x) y) * f y * g x * m x * m y else 0)‖ ≤
      ∑ x ∈ F, ∑ y ∈ F, (D * regc1_p Θ s x y) * ‖g x‖ * ‖f y‖ * m x * m y := by
    refine norm_sum_le_of_le _ fun x hx => norm_sum_le_of_le _ fun y hy => ?_
    have hx0 := (hm x hx).le
    have hy0 := (hm y hy).le
    have hp0 := regc1_p_nonneg Θ s x y
    split_ifs with hf
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hx0, Real.norm_of_nonneg hy0]
      have h1 := regc1_diff hC hreg hK.lip hf
      calc _ ≤ (D * regc1_p Θ s x y) * ‖f y‖ * ‖g x‖ * m x * m y := by gcongr
        _ = _ := by ring
    · rw [norm_zero]; positivity
  have hsch := regc1_schur F F (fun x y => D * regc1_p Θ s x y) m m (fun x => ‖g x‖)
    (fun y => ‖f y‖) (A := D * (144 * C1 / s))
    (fun x _ y _ => mul_nonneg hD0 (regc1_p_nonneg Θ s x y)) (fun x hx => (hm x hx).le)
    (fun x hx => (hm x hx).le)
    (fun x hx => by
      simp only [mul_assoc D]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (regc1_row hm hC1 hK hs0 hx) hD0)
    (fun y hy => by
      simp only [mul_assoc D]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (regc1_col hm hC1 hK hs0 hy) hD0)
    (by positivity)
  refine hb.trans (hsch.trans ?_)
  change D * (144 * C1 / s) * nn F m g * nn F m f ≤ _
  have h1 : 0 ≤ nn F m g := Real.sqrt_nonneg _
  have h2 : 0 ≤ nn F m f := Real.sqrt_nonneg _
  calc _ ≤ 576 * C * C1 * nn F m g * nn F m f := by gcongr
    _ = _ := by ring

private theorem regc1_card (L m0 k : ℕ) :
    ∑ l ∈ Finset.range L, (if k ≤ l + m0 ∧ l ≤ k + m0 then (1 : ℝ) else 0) * 1 ≤ 2 * m0 + 1 := by
  simp only [mul_one]
  rw [Finset.sum_boole]
  have : (Finset.range L).filter (fun l => k ≤ l + m0 ∧ l ≤ k + m0) ⊆
      Finset.Ico (k - m0) (k - m0 + (2 * m0 + 1)) := by
    intro l hl
    have := (Finset.mem_filter.1 hl).2
    rw [Finset.mem_Ico]; omega
  have h := Finset.card_le_card this
  rw [Nat.card_Ico] at h
  have h' : ((Finset.range L).filter (fun l => k ≤ l + m0 ∧ l ≤ k + m0)).card ≤ 2 * m0 + 1 := by
    omega
  exact_mod_cast h'

/-- double sums over `|k - l| ≤ m0` -/
private theorem regc1_band (L m0 : ℕ) (u v : ℕ → ℝ) :
    ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, u k * v l ≤
      (2 * m0 + 1) * √(∑ k ∈ Finset.range L, u k ^ 2) * √(∑ l ∈ Finset.range L, v l ^ 2) := by
  have h := regc1_schur (Finset.range L) (Finset.range L)
    (fun k l => if k ≤ l + m0 ∧ l ≤ k + m0 then (1 : ℝ) else 0) (fun _ => 1) (fun _ => 1) u v
    (A := 2 * m0 + 1) (fun i _ j _ => by split_ifs <;> norm_num) (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one) (fun k _ => regc1_card L m0 k)
    (fun l _ => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (regc1_card L m0 l)
      simp only [and_comm])
    (by positivity)
  simp only [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

open scoped Classical in
private theorem comp_far (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) (m0 : ℕ) : ∃ C > 0, ∀ (F :
    Finset P)
    (m : P → ℝ) (b : P → ℂ) (Θ : P → ℝ) (L : ℕ) (w1 w2 : P) (tr1 tr2 : ℕ → P → Prop),
    Sys F m b cd w1 L tr1 → Sys F m b cd w2 L tr2 → KH F m b Θ C1 → ∀ φ ψ : P → ℂ,
    ‖∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
      ∑ x ∈ F, ∑ y ∈ F, if farr w1 w2 k l x y then
        K Θ x y * Dk F m b w1 tr1 k φ y * Dk F m b w2 tr2 l ψ x * m x * m y else 0‖
      ≤ C * nn F m φ * nn F m ψ := by
  obtain ⟨C, hC, hreg⟩ := ker_reg
  obtain ⟨Cm, hCm, hsum⟩ := mart_sum cd hcd
  refine ⟨576 * C * C1 * (2 * m0 + 1) * Cm, by positivity, ?_⟩
  intro F m b Θ L w1 w2 tr1 tr2 hS1 hS2 hK φ ψ
  set u : ℕ → ℝ := fun k => nn F m (Dk F m b w1 tr1 k φ) with hu
  set v : ℕ → ℝ := fun l => nn F m (Dk F m b w2 tr2 l ψ) with hv
  have hφ : 0 ≤ nn F m φ := Real.sqrt_nonneg _
  have hψ : 0 ≤ nn F m ψ := Real.sqrt_nonneg _
  have h1 : √(∑ k ∈ Finset.range L, u k ^ 2) ≤ √Cm * nn F m φ := by
    rw [← Real.sqrt_sq hφ, ← Real.sqrt_mul hCm.le]
    exact Real.sqrt_le_sqrt (hsum F m b w1 L tr1 hS1 φ).1
  have h2 : √(∑ l ∈ Finset.range L, v l ^ 2) ≤ √Cm * nn F m ψ := by
    rw [← Real.sqrt_sq hψ, ← Real.sqrt_mul hCm.le]
    exact Real.sqrt_le_sqrt (hsum F m b w2 L tr2 hS2 ψ).1
  calc _ ≤ ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
        576 * C * C1 * (u k * v l) := by
        refine norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l hl => ?_
        have hl' := Finset.mem_range.1 (Finset.mem_filter.1 hl).1
        refine (regc1_pair hC hreg hS1.mpos hC1 hK (w1 := w1) (w2 := w2) (k := k) (l := l)
          (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ)
          fun x hx => mart_zero hcd hS2 ψ hl' hx).trans (le_of_eq ?_)
        rw [hu, hv]; ring
    _ = 576 * C * C1 * ∑ k ∈ Finset.range L,
        ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, u k * v l := by
        simp only [Finset.mul_sum]
    _ ≤ 576 * C * C1 * ((2 * m0 + 1) * (√Cm * nn F m φ) * (√Cm * nn F m ψ)) := by
        refine mul_le_mul_of_nonneg_left ((regc1_band L m0 u v).trans ?_) (by positivity)
        gcongr
    _ = 576 * C * C1 * (2 * m0 + 1) * (√Cm * √Cm) * nn F m φ * nn F m ψ := by ring
    _ = _ := by rw [Real.mul_self_sqrt hCm.le]

end

/-! ### Close squares of comparable size -/

section

private lemma regc2_nn_sq {X : Finset P} {m : P → ℝ} (hm : ∀ x ∈ X, 0 ≤ m x) (f : P → ℂ) :
    nn X m f ^ 2 = ∑ x ∈ X, ‖f x‖ ^ 2 * m x :=
  Real.sq_sqrt (Finset.sum_nonneg fun x hx => mul_nonneg (sq_nonneg _) (hm x hx))

private lemma regc2_nn_nonneg (X : Finset P) (m : P → ℝ) (f : P → ℂ) : 0 ≤ nn X m f :=
  Real.sqrt_nonneg _

private lemma regc2_nn_mono {X Y : Finset P} {m : P → ℝ} (h : X ⊆ Y) (hm : ∀ x ∈ Y, 0 ≤ m x)
    {f g : P → ℂ} (hfg : ∀ x ∈ X, ‖f x‖ ≤ ‖g x‖) : nn X m f ≤ nn Y m g := by
  refine Real.sqrt_le_sqrt ?_
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun x hx _ => mul_nonneg (sq_nonneg _) (hm x hx))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hfg x hx) 2) (hm x (h hx))

private def regc2_S (Θ m : P → ℝ) (f g : P → ℂ) (X Y : Finset P) : ℂ :=
  ∑ x ∈ X, ∑ y ∈ Y, K Θ x y * f y * g x * m x * m y

open scoped Classical in
private lemma regc2_S_left (Θ m : P → ℝ) (f g : P → ℂ) (X Y : Finset P) (p : P → Prop) :
    regc2_S Θ m f g X Y =
      regc2_S Θ m f g (X.filter p) Y + regc2_S Θ m f g (X.filter fun x => ¬ p x) Y :=
  (Finset.sum_filter_add_sum_filter_not X p _).symm

open scoped Classical in
private lemma regc2_S_right (Θ m : P → ℝ) (f g : P → ℂ) (X Y : Finset P) (p : P → Prop) :
    regc2_S Θ m f g X Y =
      regc2_S Θ m f g X (Y.filter p) + regc2_S Θ m f g X (Y.filter fun x => ¬ p x) := by
  unfold regc2_S
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_filter_add_sum_filter_not Y p _).symm

open scoped Classical in
private lemma regc2_nn_ind {F Y : Finset P} (hY : Y ⊆ F) (m : P → ℝ) (f : P → ℂ) :
    nn F m (ind (fun y => y ∈ Y) f) = nn Y m f := by
  unfold nn
  congr 1
  refine (Finset.sum_subset hY fun x _ hx => ?_).symm.trans (Finset.sum_congr rfl fun x hx => ?_)
  · simp [ind, hx]
  · simp [ind, hx]

open scoped Classical in
private lemma regc2_N {F : Finset P} {m Θ : P → ℝ} {N : ℝ}
    (hN : ∀ f g, ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) (f g : P → ℂ) {X Y : Finset P}
    (hX : X ⊆ F) (hY : Y ⊆ F) : ‖regc2_S Θ m f g X Y‖ ≤ N * (nn Y m f * nn X m g) := by
  have h := hN (ind (fun y => y ∈ Y) f) (ind (fun x => x ∈ X) g)
  rw [regc2_nn_ind hY, regc2_nn_ind hX, mul_assoc] at h
  convert h using 2
  unfold regc2_S B
  refine (Finset.sum_subset hX fun x _ hx => ?_).symm.trans (Finset.sum_congr rfl fun x hx => ?_)
    |>.symm
  · exact Finset.sum_eq_zero fun y _ => by simp [ind, hx]
  · refine (Finset.sum_subset hY fun y _ hy => ?_).symm.trans (Finset.sum_congr rfl fun y hy => ?_)
    · simp [ind, hy]
    · simp [ind, hx, hy]

private lemma regc2_l1 {X : Finset P} {m : P → ℝ} (hm : ∀ x ∈ X, 0 ≤ m x) (f : P → ℂ) :
    ∑ x ∈ X, ‖f x‖ * m x ≤ √(∑ x ∈ X, m x) * nn X m f := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt X (fun x => √(m x)) (fun x => ‖f x‖ * √(m x))
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun x hx => ?_
    have := Real.mul_self_sqrt (hm x hx)
    linear_combination (-‖f x‖) * this
  · unfold nn
    congr 2
    · exact Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hm x hx)
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [mul_pow, Real.sq_sqrt (hm x hx)]

private lemma regc2_size {m Θ : P → ℝ} (f g : P → ℂ) {X Y : Finset P} {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hmX : ∀ x ∈ X, 0 < m x) (hmY : ∀ x ∈ Y, 0 < m x)
    (hK : ∀ x ∈ X, ∀ y ∈ Y, ‖K Θ x y‖ * ∑ z ∈ X, m z ≤ Cs ∧ ‖K Θ x y‖ * ∑ z ∈ Y, m z ≤ Cs) :
    ‖regc2_S Θ m f g X Y‖ ≤ Cs * (nn Y m f * nn X m g) := by
  have h0 : 0 ≤ Cs * (nn Y m f * nn X m g) :=
    mul_nonneg hCs (mul_nonneg (regc2_nn_nonneg _ _ _) (regc2_nn_nonneg _ _ _))
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simpa [regc2_S] using h0
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simpa [regc2_S] using h0
  have hMX : 0 < ∑ z ∈ X, m z := Finset.sum_pos hmX hX
  have hMY : 0 < ∑ z ∈ Y, m z := Finset.sum_pos hmY hY
  set MX := ∑ z ∈ X, m z
  set MY := ∑ z ∈ Y, m z
  have hsX := Real.sqrt_pos.2 hMX
  have hsY := Real.sqrt_pos.2 hMY
  have hA : ∀ x ∈ X, ∀ y ∈ Y, ‖K Θ x y‖ ≤ Cs / (√MX * √MY) := by
    intro x hx y hy
    obtain ⟨h1, h2⟩ := hK x hx y hy
    rw [le_div_iff₀ (mul_pos hsX hsY)]
    refine abs_le_of_sq_le_sq' ?_ hCs |>.2
    have e : (‖K Θ x y‖ * (√MX * √MY)) ^ 2 = (‖K Θ x y‖ * MX) * (‖K Θ x y‖ * MY) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hMX.le, Real.sq_sqrt hMY.le]; ring
    rw [e, sq]
    exact mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) hMY.le) hCs
  have h1 : ‖regc2_S Θ m f g X Y‖ ≤
      Cs / (√MX * √MY) * ((∑ x ∈ X, ‖g x‖ * m x) * ∑ y ∈ Y, ‖f y‖ * m y) := by
    unfold regc2_S
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hmX x hx).le, Real.norm_of_nonneg (hmY y hy).le]
    have h2 := mul_le_mul_of_nonneg_right (hA x hx y hy)
      (mul_nonneg (mul_nonneg (norm_nonneg (g x)) (hmX x hx).le)
        (mul_nonneg (norm_nonneg (f y)) (hmY y hy).le))
    refine le_trans (le_of_eq ?_) h2
    ring
  refine h1.trans ?_
  have h2 := regc2_l1 (fun x hx => (hmX x hx).le) g
  have h3 := regc2_l1 (fun x hx => (hmY x hx).le) f
  have h4 : 0 ≤ ∑ y ∈ Y, ‖f y‖ * m y :=
    Finset.sum_nonneg fun y hy => mul_nonneg (norm_nonneg _) (hmY y hy).le
  have h5 := mul_le_mul h2 h3 h4 (mul_nonneg hsX.le (regc2_nn_nonneg _ _ _))
  refine (mul_le_mul_of_nonneg_left h5 (div_nonneg hCs (mul_pos hsX hsY).le)).trans (le_of_eq ?_)
  change Cs / (√MX * √MY) * (√MX * nn X m g * (√MY * nn Y m f)) = _
  field_simp

private lemma regc2_zero (Θ m : P → ℝ) (b f g : P → ℂ) (Z Z' : Finset P) (d d' : ℂ)
    (hZ : Z' = Z) (hf : ∀ y ∈ Z, f y = d * b y) (hg : ∀ x ∈ Z, g x = d' * b x) :
    regc2_S Θ m f g Z' Z = 0 := by
  subst hZ
  rename Finset P => Z
  have h : regc2_S Θ m f g Z Z = -regc2_S Θ m f g Z Z := by
    conv_lhs => unfold regc2_S; rw [Finset.sum_comm]
    unfold regc2_S
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [ker_antisymm Θ x y, hf x hx, hf y hy, hg x hx, hg y hy]
    ring
  exact self_eq_neg.1 h

open scoped Classical in
private lemma regc2_pair {F : Finset P} {m Θ : P → ℝ} {N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ f g, ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) (hm : ∀ x ∈ F, 0 < m x)
    {f g f' g' : P → ℂ} (hf : ∀ y ∈ F, ‖f y‖ ≤ ‖f' y‖) (hg : ∀ y ∈ F, ‖g y‖ ≤ ‖g' y‖)
    {X Y : Finset P} (hX : X ⊆ F) (hY : Y ⊆ F) (S1 S2 E E' : P → Prop) (bd : P → P → Prop) {Cs : ℝ}
    (hCs : 0 ≤ Cs) (hK : ∀ x ∈ X, ∀ y ∈ Y, bd x y →
      ‖K Θ x y‖ * ∑ z ∈ X, m z ≤ Cs ∧ ‖K Θ x y‖ * ∑ z ∈ Y, m z ≤ Cs)
    (h1 : ∀ x ∈ X, ∀ y ∈ Y, ¬ E x → ¬ S1 x → bd x y)
    (h2 : ∀ x ∈ X, ∀ y ∈ Y, E x → ¬ E' y → ¬ S2 y → bd x y)
    (h3 : regc2_S Θ m f g (X.filter E) (Y.filter E') = 0) :
    ‖regc2_S Θ m f g X Y‖ ≤ N * (nn Y m f' * nn X m (ind S1 g') + nn Y m (ind S2 f') * nn X m g') +
      2 * Cs * (nn Y m f' * nn X m g') := by
  have hmX : ∀ x ∈ X, 0 ≤ m x := fun x hx => (hm x (hX hx)).le
  have hmY : ∀ x ∈ Y, 0 ≤ m x := fun x hx => (hm x (hY hx)).le
  have key : ∀ X1 ⊆ X, ∀ Y1 ⊆ Y, (∀ x ∈ X1, ∀ y ∈ Y1, bd x y) →
      ‖regc2_S Θ m f g X1 Y1‖ ≤ Cs * (nn Y m f' * nn X m g') := by
    intro X1 hX1 Y1 hY1 hb
    refine (regc2_size f g hCs (fun x hx => hm x (hX (hX1 hx))) (fun x hx => hm x (hY (hY1 hx)))
      fun x hx y hy => ?_).trans ?_
    · obtain ⟨k1, k2⟩ := hK x (hX1 hx) y (hY1 hy) (hb x hx y hy)
      exact ⟨(mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hX1
        fun x hx _ => hmX x hx) (norm_nonneg _)).trans k1,
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hY1
        fun x hx _ => hmY x hx) (norm_nonneg _)).trans k2⟩
    · exact mul_le_mul_of_nonneg_left (mul_le_mul
        (regc2_nn_mono hY1 hmY fun y hy => hf y (hY (hY1 hy)))
        (regc2_nn_mono hX1 hmX fun y hy => hg y (hX (hX1 hy))) (regc2_nn_nonneg _ _ _)
        (regc2_nn_nonneg _ _ _)) hCs
  have e : regc2_S Θ m f g X Y =
      ((0 + (regc2_S Θ m f g (X.filter E) ((Y.filter fun y => ¬ E' y).filter S2) +
        regc2_S Θ m f g (X.filter E) ((Y.filter fun y => ¬ E' y).filter fun y => ¬ S2 y))) +
      (regc2_S Θ m f g ((X.filter fun x => ¬ E x).filter S1) Y +
        regc2_S Θ m f g ((X.filter fun x => ¬ E x).filter fun x => ¬ S1 x) Y)) := by
    rw [regc2_S_left Θ m f g X Y E, regc2_S_right Θ m f g (X.filter E) Y E', h3,
      ← regc2_S_left, ← regc2_S_right]
  have kN1 : ∀ X1 ⊆ X, ∀ Y1 ⊆ Y, (∀ y ∈ Y1, S2 y) →
      ‖regc2_S Θ m f g X1 Y1‖ ≤ N * (nn Y m (ind S2 f') * nn X m g') := by
    intro X1 hX1 Y1 hY1 hb
    refine (regc2_N hN f g (hX1.trans hX) (hY1.trans hY)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (regc2_nn_mono hY1 hmY fun y hy => ?_)
        (regc2_nn_mono hX1 hmX fun y hy => hg y (hX (hX1 hy))) (regc2_nn_nonneg _ _ _)
        (regc2_nn_nonneg _ _ _)) hN0)
    simpa [ind, hb y hy] using hf y (hY (hY1 hy))
  have kN2 : ∀ X1 ⊆ X, ∀ Y1 ⊆ Y, (∀ y ∈ X1, S1 y) →
      ‖regc2_S Θ m f g X1 Y1‖ ≤ N * (nn Y m f' * nn X m (ind S1 g')) := by
    intro X1 hX1 Y1 hY1 hb
    refine (regc2_N hN f g (hX1.trans hX) (hY1.trans hY)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (regc2_nn_mono hY1 hmY fun y hy => hf y (hY (hY1 hy)))
        (regc2_nn_mono hX1 hmX fun y hy => ?_) (regc2_nn_nonneg _ _ _)
        (regc2_nn_nonneg _ _ _)) hN0)
    simpa [ind, hb y hy] using hg y (hX (hX1 hy))
  rw [e, zero_add]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (kN1 _ ?_ _ ?_ fun y hy => ?_) (key _ ?_ _ ?_ fun x hx y hy => ?_)))
    ((norm_add_le _ _).trans (add_le_add
    (kN2 _ ?_ _ subset_rfl fun y hy => ?_) (key _ ?_ _ subset_rfl fun x hx y hy => ?_))))
    (le_of_eq ?_))
  · exact Finset.filter_subset _ _
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · exact (Finset.mem_filter.1 hy).2
  · exact Finset.filter_subset _ _
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · simp only [Finset.mem_filter] at hx hy
    exact h2 x hx.1 y hy.1.1 hx.2 hy.1.2 hy.2
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · exact (Finset.mem_filter.1 hy).2
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · simp only [Finset.mem_filter] at hx
    exact h1 x hx.1.1 y hy hx.1.2 hx.2
  ring

/-- kernel times mass bound -/
private lemma regc2_ker {F : Finset P} {m : P → ℝ} {b : P → ℂ} {Θ : P → ℝ} {C1 : ℝ} (hC1 : 1 ≤ C1)
    (hm : ∀ x ∈ F, 0 < m x) (hK : KH F m b Θ C1) {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m0 : ℕ}
    {x y : P} (h : δ * T ≤ dst x y + Θ x ∨ δ * T ≤ dst x y + Θ y) {z : P}
    (hzF : z ∈ F) (hz : z = x ∨ z = y) {j : ℕ} (hj : (2 : ℝ) ^ j ≤ 2 ^ m0 * T) {A : Finset P}
    (hA : A ⊆ F) (hAz : ∀ a ∈ A, dst z a ≤ 2 * 2 ^ j) :
    ‖K Θ x y‖ * ∑ a ∈ A, m a ≤ 8 * C1 * 2 ^ m0 / δ := by
  classical
  have hxy : 0 ≤ dst x y := norm_nonneg _
  have t1 := hK.lip.2 y x
  have t2 := hK.lip.1 x
  rw [dst_comm] at t1
  set s := dst x y + Θ x with hs
  have hs0 : 0 < s := by linarith
  have hsT : δ * T ≤ 2 * s := by rcases h with h | h <;> linarith
  have hzs : Θ z ≤ s := by rcases hz with rfl | rfl <;> linarith
  have h2 : (1 : ℝ) ≤ 2 ^ m0 := one_le_pow₀ (by norm_num)
  have hTs : T ≤ 2 * s / δ := by rw [le_div_iff₀ hδ]; linarith
  have hr : max (2 * 2 ^ j) (Θ z) ≤ 4 * 2 ^ m0 / δ * s := by
    refine max_le ?_ ?_
    · have h3 : (2 : ℝ) ^ m0 * T ≤ 2 ^ m0 * (2 * s / δ) :=
        mul_le_mul_of_nonneg_left hTs (by positivity)
      calc 2 * (2 : ℝ) ^ j ≤ 2 * (2 ^ m0 * (2 * s / δ)) := by linarith
        _ = _ := by ring
    · refine hzs.trans ?_
      have : 1 ≤ 4 * 2 ^ m0 / δ := by rw [le_div_iff₀ hδ]; linarith
      nlinarith
  have hM : ∑ a ∈ A, m a ≤ C1 * (4 * 2 ^ m0 / δ * s) := by
    refine le_trans ?_ ((hK.gr z hzF _ (le_max_right (2 * 2 ^ j) _)).trans
      (mul_le_mul_of_nonneg_left hr (by linarith)))
    unfold bm ms
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a ha _ =>
      (hm a (Finset.mem_filter.1 ha).1).le
    exact Finset.mem_filter.2 ⟨hA ha, (hAz a ha).trans (le_max_left _ _)⟩
  have hM0 : 0 ≤ ∑ a ∈ A, m a := Finset.sum_nonneg fun a ha => (hm a (hA ha)).le
  refine (mul_le_mul (ker_size hK.lip x y) hM hM0 (by positivity)).trans (le_of_eq ?_)
  rw [← hs]
  field_simp
  ring

open scoped Classical in
private lemma regc2_cs {ι κ : Type*} (U : Finset ι) (V : Finset κ) (r : ι → κ → Prop) (n : ℕ)
    (h1 : ∀ u ∈ U, (V.filter fun v => r u v).card ≤ n)
    (h2 : ∀ v ∈ V, (U.filter fun u => r u v).card ≤ n) (a : ι → ℝ) (b : κ → ℝ) :
    ∑ v ∈ V, ∑ u ∈ U, (if r u v then a u * b v else 0) ≤
      n * (√(∑ u ∈ U, a u ^ 2) * √(∑ v ∈ V, b v ^ 2)) := by
  have e : ∑ v ∈ V, ∑ u ∈ U, (if r u v then a u * b v else 0) =
      ∑ p ∈ (V ×ˢ U).filter (fun p => r p.2 p.1), a p.2 * b p.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [e]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun p : κ × ι => a p.2) fun p => b p.1).trans ?_
  have hA : ∑ p ∈ (V ×ˢ U).filter (fun p => r p.2 p.1), a p.2 ^ 2 ≤ n * ∑ u ∈ U, a u ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1 u hu) (sq_nonneg _)
  have hB : ∑ p ∈ (V ×ˢ U).filter (fun p => r p.2 p.1), b p.1 ^ 2 ≤ n * ∑ v ∈ V, b v ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2 u hu) (sq_nonneg _)
  refine (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_mul (Nat.cast_nonneg n)]
  have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  linear_combination (√(∑ u ∈ U, a u ^ 2) * √(∑ v ∈ V, b v ^ 2)) * this

private lemma regc2_div {a b w : ℤ} {T : ℕ} {j : ℕ} (h : |(a : ℝ) - b| ≤ T * 2 ^ j) :
    (a + w) / 2 ^ j ∈ Finset.Icc ((b + w) / 2 ^ j - T) ((b + w) / 2 ^ j + T) := by
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  have h' : |a - b| ≤ T * 2 ^ j := by exact_mod_cast h
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_ediv_iff_mul_le hp, sub_mul]
    have := Int.ediv_mul_le (b + w) hp.ne'
    linarith
  · have e : (b + w) / 2 ^ j + (T : ℤ) = (b + w + T * 2 ^ j) / 2 ^ j :=
      (Int.add_mul_ediv_right _ _ hp.ne').symm
    rw [e]
    exact Int.ediv_le_ediv hp (by linarith)

open scoped Classical in
/-- few squares are near a given point -/
private lemma regc2_card (V : Finset P) (w : P) (j T : ℕ) (r : P → Prop)
    (h : (∃ v, r v) → ∃ y, ∀ v, r v → ∃ x, q w j x = v ∧ dst x y ≤ T * 2 ^ j) :
    (V.filter r).card ≤ (2 * T + 1) ^ 2 := by
  by_cases h0 : ∃ v, r v
  swap
  · have : V.filter r = ∅ := Finset.filter_eq_empty_iff.2 fun v _ hv => h0 ⟨v, hv⟩
    simp [this]
  obtain ⟨y, hy⟩ := h h0
  have hs : V.filter r ⊆ Finset.Icc ((y.1 + w.1) / 2 ^ j - T) ((y.1 + w.1) / 2 ^ j + T) ×ˢ
      Finset.Icc ((y.2 + w.2) / 2 ^ j - T) ((y.2 + w.2) / 2 ^ j + T) := by
    intro v hv
    obtain ⟨x, rfl, hx⟩ := hy v (Finset.mem_filter.1 hv).2
    obtain ⟨d1, d2, -⟩ := dst_coord x y
    exact Finset.mem_product.2 ⟨regc2_div (d1.trans hx), regc2_div (d2.trans hx)⟩
  refine (Finset.card_le_card hs).trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have : ∀ c : ℤ, (c + T + 1 - (c - T)).toNat = 2 * T + 1 := fun c => by omega
  rw [this, this, sq]

private lemma regc2_q_succ {w : P} {k : ℕ} {x y : P} (h : q w k x = q w k y) :
    q w (k + 1) x = q w (k + 1) y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [q] at h1 h2
  simp only [q, pow_succ, ← Int.ediv_ediv_of_nonneg (show (0 : ℤ) ≤ 2 ^ k by positivity), h1, h2]

private lemma regc2_close {w1 w2 : P} {k l : ℕ} {x y : P} (h : ¬ farr w1 w2 k l x y) :
    dst x y ≤ 14 * 2 ^ max k l := by
  unfold farr at h
  push Not at h
  obtain ⟨x', y', hx, hy, h⟩ := h
  have a1 := dst_of_q hx
  have a2 := dst_of_q hy
  have t1 := dst_tri x x' y
  have t2 := dst_tri x' y' y
  rw [dst_comm] at a1
  have e1 : (2 : ℝ) ^ l ≤ 2 ^ max k l := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have e2 : (2 : ℝ) ^ k ≤ 2 ^ max k l := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  rw [pow_succ] at a1
  linarith

private lemma regc2_ci {F : Finset P} {m : P → ℝ} {w : P} {k : ℕ} (h : P → ℂ) {x y : P}
    (hq : q w k x = q w k y) : ci F m w k h x = ci F m w k h y := by
  unfold ci; rw [hq]

private lemma regc2_co {F : Finset P} {m : P → ℝ} {b : P → ℂ} {w : P} {k : ℕ} (h : P → ℂ) {x y : P}
    (hq : q w k x = q w k y) : co F m b w k h x = co F m b w k h y := by
  unfold co; rw [regc2_ci h hq, regc2_ci b hq]

/-- on a transit child the difference is a multiple of `b` -/
private lemma regc2_dk {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w : P} {L : ℕ}
    {tr : ℕ → P → Prop} (hS : Sys F m b cd w L tr) (k : ℕ) (f : P → ℂ) {x y : P} (hx : tr k x)
    (hq : q w k y = q w k x) : Dk F m b w tr k f y =
      (co F m b w k f x - co F m b w (k + 1) f x) * b y := by
  have hy : tr k y := (hS.trcube k y x hq).2 hx
  simp only [Dk, Ek, hy, hS.trup k y hy, ite_true]
  rw [regc2_co f hq, regc2_co f (regc2_q_succ hq)]
  ring

open scoped Classical in
private lemma regc2_sum_fib {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) (w : P) (k : ℕ)
    (f : P → ℂ) : √(∑ u ∈ F.image (q w k), nn (F.filter fun y => q w k y = u) m f ^ 2) =
      nn F m f := by
  unfold nn
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (q w k) hx)
    fun x => ‖f x‖ ^ 2 * m x]
  refine Finset.sum_congr rfl fun u _ => Real.sq_sqrt (Finset.sum_nonneg fun x hx => ?_)
  exact mul_nonneg (sq_nonneg _) (hm x (Finset.mem_filter.1 hx).1).le

private lemma regc2_bd {F : Finset P} {Θ : P → ℝ} {w : P} {L : ℕ} {tr : ℕ → P → Prop}
    (hSup : Sup F Θ w L tr) (hL : ∀ x, 1 ≤ Θ x) {k : ℕ} (hk : k ≤ L) {ρ : ℝ} {x y : P} (hx : x ∈ F)
    (hs : ¬ strip w k ρ x) (h : q w k y = q w k x → ¬ tr k x) : ρ ≤ dst x y + Θ x := by
  have h0 : 0 ≤ dst x y := norm_nonneg _
  have h1 := hL x
  have hs' : ∀ z, dst x z ≤ ρ → q w k z = q w k x := by
    intro z hz
    by_contra hne
    exact hs ⟨z, hz, hne⟩
  by_cases hq : q w k y = q w k x
  · have := hSup k hk x hx ρ (h hq) fun y _ hy => hs' y hy
    linarith
  · by_contra hlt
    exact hq (hs' y (by linarith))

private lemma regc2_farr {w1 w2 : P} {k l : ℕ} {x y x' y' : P} (hx : q w2 l x = q w2 l x')
    (hy : q w1 k y = q w1 k y') : farr w1 w2 k l x y ↔ farr w1 w2 k l x' y' := by
  unfold farr
  rw [regc2_q_succ hx, hy]

private lemma regc2_max {m0 k l : ℕ} (h : k ≤ l + m0) (h' : l ≤ k + m0) :
    (2 : ℝ) ^ max k l ≤ 2 ^ m0 * 2 ^ min k l := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

open scoped Classical in
private lemma regc2_one {F : Finset P} {m : P → ℝ} {b : P → ℂ} {Θ : P → ℝ} {cd C1 : ℝ}
    (hC1 : 1 ≤ C1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m0 L : ℕ} {w1 w2 : P}
    {tr1 tr2 : ℕ → P → Prop} {N : ℝ} (hS1 : Sys F m b cd w1 L tr1) (hS2 : Sys F m b cd w2 L tr2)
    (hK : KH F m b Θ C1) (hs1 : Sup F Θ w1 L tr1) (hs2 : Sup F Θ w2 L tr2) (hN0 : 0 ≤ N)
    (hN : ∀ f g, ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) (φ ψ : P → ℂ) {k l : ℕ} (hk : k < L)
    (hl : l < L) (hkl : k ≤ l + m0) (hlk : l ≤ k + m0) {f' g' : P → ℂ}
    (hf : ∀ y ∈ F, ‖Dk F m b w1 tr1 k φ y‖ ≤ ‖f' y‖)
    (hg : ∀ y ∈ F, ‖Dk F m b w2 tr2 l ψ y‖ ≤ ‖g' y‖) (x0 y0 : P) :
    ‖regc2_S Θ m (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ)
      (F.filter fun x => q w2 l x = q w2 l x0) (F.filter fun y => q w1 k y = q w1 k y0)‖ ≤
      N * (nn (F.filter fun y => q w1 k y = q w1 k y0) m f' *
          nn (F.filter fun x => q w2 l x = q w2 l x0) m
            (ind (strip w1 k (δ * 2 ^ min k l)) g') +
        nn (F.filter fun y => q w1 k y = q w1 k y0) m (ind (strip w2 l (δ * 2 ^ min k l)) f') *
          nn (F.filter fun x => q w2 l x = q w2 l x0) m g') +
      2 * (8 * C1 * 2 ^ m0 / δ) * (nn (F.filter fun y => q w1 k y = q w1 k y0) m f' *
        nn (F.filter fun x => q w2 l x = q w2 l x0) m g') := by
  have hmm := regc2_max hkl hlk
  have hjl : (2 : ℝ) ^ l ≤ 2 ^ m0 * 2 ^ min k l :=
    (pow_le_pow_right₀ (by norm_num) (le_max_right _ _)).trans hmm
  have hjk : (2 : ℝ) ^ k ≤ 2 ^ m0 * 2 ^ min k l :=
    (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)).trans hmm
  have hp : ∀ E E' : P → Prop, _ := fun E E' => regc2_pair hN0 hN hS1.mpos hf hg
    (X := F.filter fun x => q w2 l x = q w2 l x0) (Y := F.filter fun y => q w1 k y = q w1 k y0)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (strip w1 k (δ * 2 ^ min k l))
    (strip w2 l (δ * 2 ^ min k l)) E E' (fun x y => δ * 2 ^ min k l ≤ dst x y + Θ x ∨
      δ * 2 ^ min k l ≤ dst x y + Θ y) (Cs := 8 * C1 * 2 ^ m0 / δ) (by positivity)
    (fun x hx y hy h => by
      rw [Finset.mem_filter] at hx hy
      exact ⟨regc2_ker hC1 hS1.mpos hK hδ hδ1 h hx.1 (Or.inl rfl) hjl (Finset.filter_subset _ _)
        fun a ha => dst_of_q (hx.2.trans (Finset.mem_filter.1 ha).2.symm),
        regc2_ker hC1 hS1.mpos hK hδ hδ1 h hy.1 (Or.inr rfl) hjk (Finset.filter_subset _ _)
        fun a ha => dst_of_q (hy.2.trans (Finset.mem_filter.1 ha).2.symm)⟩)
  by_cases t1 : tr1 k y0
  swap
  · refine hp (fun _ => False) (fun _ => False) (fun x hx y hy _ hs => Or.inl ?_)
      (fun x hx y hy h => h.elim) (by simp [regc2_S])
    rw [Finset.mem_filter] at hx hy
    exact regc2_bd hs1 hK.lip.1 hk.le hx.1 hs fun h h' =>
      t1 ((hS1.trcube k x y0 (h.symm.trans hy.2)).1 h')
  by_cases t2 : tr2 l x0
  swap
  · refine hp (fun _ => True) (fun _ => False) (fun x hx y hy h => (h trivial).elim)
      (fun x hx y hy _ _ hs => Or.inr ?_) (by simp [regc2_S])
    rw [Finset.mem_filter] at hx hy
    rw [dst_comm]
    exact regc2_bd hs2 hK.lip.1 hl.le hy.1 hs fun h h' =>
      t2 ((hS2.trcube l y x0 (h.symm.trans hx.2)).1 h')
  refine hp (fun z => q w1 k z = q w1 k y0) (fun z => q w2 l z = q w2 l x0)
    (fun x hx y hy h hs => Or.inl ?_) (fun x hx y hy _ h hs => Or.inr ?_) ?_
  · rw [Finset.mem_filter] at hx hy
    exact regc2_bd hs1 hK.lip.1 hk.le hx.1 hs fun h' => (h (h'.symm.trans hy.2)).elim
  · rw [Finset.mem_filter] at hx hy
    rw [dst_comm]
    exact regc2_bd hs2 hK.lip.1 hl.le hy.1 hs fun h' => (h (h'.symm.trans hx.2)).elim
  · refine regc2_zero Θ m b _ _ _ _ _ _ (Finset.ext fun x => ?_)
      (fun y hy => regc2_dk hS1 k φ t1 ?_) (fun x hx => regc2_dk hS2 l ψ t2 ?_)
    · simp only [Finset.mem_filter]
      tauto
    · simp only [Finset.mem_filter] at hy
      exact hy.1.2
    · simp only [Finset.mem_filter] at hx
      exact hx.2

private def regc2_r (F : Finset P) (w1 w2 : P) (k l : ℕ) (u v : P) : Prop :=
  ∃ x ∈ F, ∃ y ∈ F, q w2 l x = v ∧ q w1 k y = u ∧ ¬ farr w1 w2 k l x y

open scoped Classical in
private lemma regc2_split (F : Finset P) (w1 w2 : P) (k l : ℕ) (H : P → P → ℂ) :
    (∑ x ∈ F, ∑ y ∈ F, if farr w1 w2 k l x y then 0 else H x y) =
    ∑ v ∈ F.image (q w2 l), ∑ u ∈ F.image (q w1 k),
      if regc2_r F w1 w2 k l u v then
        ∑ x ∈ F with q w2 l x = v, ∑ y ∈ F with q w1 k y = u, H x y else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (q w2 l) hx)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : ∀ x, (∑ y ∈ F, if farr w1 w2 k l x y then 0 else H x y) = ∑ u ∈ F.image (q w1 k),
      ∑ y ∈ F with q w1 k y = u, if farr w1 w2 k l x y then 0 else H x y := fun x =>
    (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (q w1 k) hx) _).symm
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · obtain ⟨x0, _, y0, _, hx0, hy0, h0⟩ := h
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
      ite_eq_right fun hf => h0 ?_
    rw [Finset.mem_filter] at hx hy
    exact (regc2_farr (hx.2.trans hx0.symm) (hy.2.trans hy0.symm)).1 hf
  · refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ite_eq_left ?_
    rw [Finset.mem_filter] at hx hy
    by_contra hf
    exact h ⟨x, hx.1, y, hy.1, hx.2, hy.2, hf⟩

open scoped Classical in
private lemma regc2_kl {F : Finset P} {m : P → ℝ} {b : P → ℂ} {Θ : P → ℝ} {cd C1 : ℝ}
    (hC1 : 1 ≤ C1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m0 L : ℕ} {w1 w2 : P}
    {tr1 tr2 : ℕ → P → Prop} {N : ℝ} (hS1 : Sys F m b cd w1 L tr1) (hS2 : Sys F m b cd w2 L tr2)
    (hK : KH F m b Θ C1) (hs1 : Sup F Θ w1 L tr1) (hs2 : Sup F Θ w2 L tr2) (hN0 : 0 ≤ N)
    (hN : ∀ f g, ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) (φ ψ : P → ℂ) {k l : ℕ} (hk : k < L)
    (hl : l < L) (hkl : k ≤ l + m0) (hlk : l ≤ k + m0) {f' g' : P → ℂ}
    (hf : ∀ y ∈ F, ‖Dk F m b w1 tr1 k φ y‖ ≤ ‖f' y‖)
    (hg : ∀ y ∈ F, ‖Dk F m b w2 tr2 l ψ y‖ ≤ ‖g' y‖) :
    ‖∑ x ∈ F, ∑ y ∈ F, if farr w1 w2 k l x y then 0 else
        K Θ x y * Dk F m b w1 tr1 k φ y * Dk F m b w2 tr2 l ψ x * m x * m y‖ ≤
      ((2 * (16 * 2 ^ m0) + 1) ^ 2 : ℕ) *
      (N * (nn F m f' * nn F m (ind (strip w1 k (δ * 2 ^ min k l)) g') +
        nn F m (ind (strip w2 l (δ * 2 ^ min k l)) f') * nn F m g') +
      2 * (8 * C1 * 2 ^ m0 / δ) * (nn F m f' * nn F m g')) := by
  rw [regc2_split]
  set r : P → P → Prop := regc2_r F w1 w2 k l with hr
  set n : ℕ := (2 * (16 * 2 ^ m0) + 1) ^ 2 with hn
  have hmm := regc2_max hkl hlk
  have el : (2 : ℝ) ^ l ≤ 2 ^ max k l := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have ek : (2 : ℝ) ^ k ≤ 2 ^ max k l := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have mk : (2 : ℝ) ^ min k l ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
  have ml : (2 : ℝ) ^ min k l ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  have p0 : (0 : ℝ) < 2 ^ m0 := by positivity
  have mk' := mul_le_mul_of_nonneg_left mk p0.le
  have ml' := mul_le_mul_of_nonneg_left ml p0.le
  have c1 : ∀ u ∈ F.image (q w1 k), ((F.image (q w2 l)).filter fun v => r u v).card ≤ n := by
    intro u _
    refine regc2_card _ w2 l (16 * 2 ^ m0) (fun v => r u v) ?_
    rintro ⟨v, x1, _, y1, _, _, hy1, _⟩
    refine ⟨y1, ?_⟩
    rintro v' ⟨x, _, y, _, hx, hy, h⟩
    refine ⟨x, hx, ?_⟩
    have a1 := regc2_close h
    have a2 := dst_of_q (hy.trans hy1.symm)
    have a3 := dst_tri x y y1
    push_cast
    linarith
  have c2 : ∀ v ∈ F.image (q w2 l), ((F.image (q w1 k)).filter fun u => r u v).card ≤ n := by
    intro v0 _
    refine regc2_card _ w1 k (16 * 2 ^ m0) (fun u => r u v0) ?_
    rintro ⟨v, x1, _, y1, _, hx1, _, _⟩
    refine ⟨x1, ?_⟩
    rintro v' ⟨x, _, y, _, hx, hy, h⟩
    refine ⟨y, hy, ?_⟩
    have a1 := regc2_close h
    have a2 := dst_of_q (hx.trans hx1.symm)
    have a3 := dst_tri y x x1
    rw [dst_comm y x] at a3
    push_cast
    linarith
  have key : ∀ f g : P → ℂ, _ := fun f g => regc2_cs (F.image (q w1 k)) (F.image (q w2 l)) r n c1 c2
    (fun u => nn (F.filter fun y => q w1 k y = u) m f)
    (fun v => nn (F.filter fun x => q w2 l x = v) m g)
  simp only [regc2_sum_fib hS1.mpos] at key
  have k1 := key f' (ind (strip w1 k (δ * 2 ^ min k l)) g')
  have k2 := key (ind (strip w2 l (δ * 2 ^ min k l)) f') g'
  have k3 := key f' g'
  have hCs : 0 ≤ 2 * (8 * C1 * 2 ^ m0 / δ) := by positivity
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add k1 k2) hN0)
    (mul_le_mul_of_nonneg_left k3 hCs)).trans (le_of_eq (by ring)))
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  by_cases h : r u v
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    obtain ⟨x0, _, y0, _, rfl, rfl, _⟩ := h
    exact regc2_one hC1 hδ hδ1 hS1 hS2 hK hs1 hs2 hN0 hN φ ψ hk hl hkl hlk hf hg x0 y0
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h]
    simp

/-- Cauchy–Schwarz over the pairs of neighbouring levels -/
private lemma regc2_lev (L m0 : ℕ) (a : ℕ → ℝ) (β : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, a k * β k l ≤
      √((2 * m0 + 1 : ℕ) * ∑ k ∈ Finset.range L, a k ^ 2) *
      √(∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, β k l ^ 2) := by
  have h : ∀ f : ℕ → ℕ → ℝ,
      ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, f k l =
      ∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter
        (fun p => p.1 ≤ p.2 + m0 ∧ p.2 ≤ p.1 + m0), f p.1 p.2 := fun f => by
    rw [Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_filter _ _
  have h1 : ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, a k ^ 2 ≤
      (2 * m0 + 1 : ℕ) * ∑ k ∈ Finset.range L, a k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : ((Finset.range L).filter fun l => k ≤ l + m0 ∧ l ≤ k + m0) ⊆
        Finset.Icc (k - m0) (k + m0) := fun l hl => by
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    exact_mod_cast this.trans (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _))
  rw [h, h, h]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun p : ℕ × ℕ => a p.1) fun p => β p.1 p.2

private lemma regc2_swap (L m0 : ℕ) (β : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, β k l =
    ∑ l ∈ Finset.range L, ∑ k ∈ Finset.range L with l ≤ k + m0 ∧ k ≤ l + m0, β k l := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    simp only [and_comm]

private lemma regc2_lin (L m0 : ℕ) (n N c : ℝ) (A B D : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
      n * (N * (A k l + B k l) + c * D k l) =
    n * (N * (∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, A k l +
      ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, B k l) +
      c * ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, D k l) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma regc2_sq {cd : ℝ} {Cm : ℝ} {F : Finset P} {m : P → ℝ} {b : P → ℂ}
    {w : P} {L : ℕ} {tr : ℕ → P → Prop} (_ : Sys F m b cd w L tr) {f : P → ℂ}
    (h : ∑ k ∈ Finset.range L, nn F m (Dk F m b w tr k f) ^ 2 ≤ Cm * nn F m f ^ 2 ∧
    ∀ k < L, nn F m (fun x => (Ds F m b w tr k f x : ℂ)) ≤ Cm * nn F m (Dk F m b w tr k f) ∧
      ∀ x ∈ F, ‖Dk F m b w tr k f x‖ ≤ Ds F m b w tr k f x) (m0 : ℕ) :
    √((2 * m0 + 1 : ℕ) * ∑ k ∈ Finset.range L, nn F m (fun x => (Ds F m b w tr k f x : ℂ)) ^ 2) ≤
      √((2 * m0 + 1 : ℕ) * Cm ^ 3) * nn F m f := by
  have h1 : ∑ k ∈ Finset.range L, nn F m (fun x => (Ds F m b w tr k f x : ℂ)) ^ 2 ≤
      Cm ^ 3 * nn F m f ^ 2 := by
    refine (Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (regc2_nn_nonneg _ _ _)
      (h.2 k (Finset.mem_range.1 hk)).1 2).trans ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h.1 (sq_nonneg Cm)).trans (le_of_eq (by ring))
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (regc2_nn_nonneg _ _ _)]

open scoped Classical in
private theorem comp_near (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) (m0 : ℕ) : ∃ C' > 0, ∀ δ : ℝ, 0
    < δ →
    δ ≤ 1 → ∃ C > 0, ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (Θ : P → ℝ) (L : ℕ) (w1 w2 : P)
    (tr1 tr2 : ℕ → P → Prop) (N : ℝ),
    Sys F m b cd w1 L tr1 → Sys F m b cd w2 L tr2 → KH F m b Θ C1 → Sup F Θ w1 L tr1 →
    Sup F Θ w2 L tr2 → 0 ≤ N → (∀ f g, ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) →
    ∀ φ ψ : P → ℂ,
    ‖∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
      ∑ x ∈ F, ∑ y ∈ F, if farr w1 w2 k l x y then 0 else
        K Θ x y * Dk F m b w1 tr1 k φ y * Dk F m b w2 tr2 l ψ x * m x * m y‖
      ≤ C * nn F m φ * nn F m ψ +
      C' * N * (nn F m φ * √(∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k +
        m0,
          nn F m (ind (strip w1 k (δ * 2 ^ min k l)) (fun x => (Ds F m b w2 tr2 l ψ x : ℂ))) ^ 2) +
        nn F m ψ * √(∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
          nn F m (ind (strip w2 l (δ * 2 ^ min k l))
            (fun x => (Ds F m b w1 tr1 k φ x : ℂ))) ^ 2)) := by
  obtain ⟨Cm, hCm, hms⟩ := mart_sum cd hcd
  set E := √((2 * m0 + 1 : ℕ) * Cm ^ 3) with hE
  have hE0 : 0 < E := Real.sqrt_pos.2 (by positivity)
  set n : ℕ := (2 * (16 * 2 ^ m0) + 1) ^ 2 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  refine ⟨n * E, by positivity, fun δ hδ hδ1 => ⟨n * (2 * (8 * C1 * 2 ^ m0 / δ)) * E ^ 2,
    by positivity, ?_⟩⟩
  intro F m b Θ L w1 w2 tr1 tr2 N hS1 hS2 hK hs1 hs2 hN0 hN φ ψ
  have m1 := hms F m b w1 L tr1 hS1 φ
  have m2 := hms F m b w2 L tr2 hS2 ψ
  have q1 := regc2_sq hS1 m1 m0
  have q2 := regc2_sq hS2 m2 m0
  set f' : ℕ → P → ℂ := fun k x => (Ds F m b w1 tr1 k φ x : ℂ) with hf'
  set g' : ℕ → P → ℂ := fun k x => (Ds F m b w2 tr2 k ψ x : ℂ) with hg'
  have T1 := (regc2_lev L m0 (fun k => nn F m (f' k)) fun k l =>
    nn F m (ind (strip w1 k (δ * 2 ^ min k l)) (g' l))).trans
      (mul_le_mul_of_nonneg_right q1 (Real.sqrt_nonneg _))
  have T2 := (regc2_lev L m0 (fun l => nn F m (g' l)) fun l k =>
    nn F m (ind (strip w2 l (δ * 2 ^ min k l)) (f' k))).trans
      (mul_le_mul_of_nonneg_right q2 (Real.sqrt_nonneg _))
  rw [← regc2_swap L m0 fun k l => nn F m (g' l) *
      nn F m (ind (strip w2 l (δ * 2 ^ min k l)) (f' k)),
    ← regc2_swap L m0 fun k l => nn F m (ind (strip w2 l (δ * 2 ^ min k l)) (f' k)) ^ 2] at T2
  have T3 : ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
      nn F m (f' k) * nn F m (g' l) ≤ E * nn F m φ * (E * nn F m ψ) := by
    refine (regc2_lev L m0 (fun k => nn F m (f' k)) fun k l => nn F m (g' l)).trans
      (mul_le_mul q1 (le_trans (Real.sqrt_le_sqrt ?_) q2) (Real.sqrt_nonneg _)
        (mul_nonneg hE0.le (regc2_nn_nonneg _ _ _)))
    rw [regc2_swap, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : ((Finset.range L).filter fun l => k ≤ l + m0 ∧ l ≤ k + m0) ⊆
        Finset.Icc (k - m0) (k + m0) := fun l hl => by
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    exact_mod_cast this.trans (by omega)
  have M : ‖∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
      ∑ x ∈ F, ∑ y ∈ F, if farr w1 w2 k l x y then 0 else
        K Θ x y * Dk F m b w1 tr1 k φ y * Dk F m b w2 tr2 l ψ x * m x * m y‖ ≤
      ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
        (n * (N * (nn F m (f' k) * nn F m (ind (strip w1 k (δ * 2 ^ min k l)) (g' l)) +
          nn F m (g' l) * nn F m (ind (strip w2 l (δ * 2 ^ min k l)) (f' k))) +
          2 * (8 * C1 * 2 ^ m0 / δ) * (nn F m (f' k) * nn F m (g' l))) : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hl
    rw [Finset.mem_range] at hk
    have := regc2_kl hC1 hδ hδ1 hS1 hS2 hK hs1 hs2 hN0 hN φ ψ hk hl.1 hl.2.1 hl.2.2
      (f' := f' k) (g' := g' l)
      (fun y hy => ((m1.2 k hk).2 y hy).trans (by simpa [hf'] using le_abs_self _))
      (fun y hy => ((m2.2 l hl.1).2 y hy).trans (by simpa [hg'] using le_abs_self _))
    rw [mul_comm (nn F m (g' l))]
    exact this
  refine M.trans ?_
  rw [regc2_lin]
  have hCs : 0 ≤ 2 * (8 * C1 * 2 ^ m0 / δ) := by positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add T1 T2) hN0)
    (mul_le_mul_of_nonneg_left T3 hCs)) hn0.le).trans (le_of_eq ?_)
  ring

end

/-! ### Sum over squares of comparable size -/

section

/-- squares of comparable size -/
private theorem reg_comp (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) (m0 : ℕ) : ∃ C' > 0, ∀ δ : ℝ, 0
    < δ →
    δ ≤ 1 → ∃ C > 0, ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (Θ : P → ℝ) (L : ℕ) (w1 w2 : P)
    (tr1 tr2 : ℕ → P → Prop) (N : ℝ),
    Sys F m b cd w1 L tr1 → Sys F m b cd w2 L tr2 → KH F m b Θ C1 → Sup F Θ w1 L tr1 →
    Sup F Θ w2 L tr2 → 0 ≤ N → (∀ f g, ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) →
    ∀ φ ψ : P → ℂ,
    ‖∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
        B Θ F m (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ)‖ ≤ C * nn F m φ * nn F m ψ +
      C' * N * (nn F m φ * √(∑ k ∈ Finset.range L,
        ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
          nn F m (ind (strip w1 k (δ * 2 ^ min k l)) (fun x => (Ds F m b w2 tr2 l ψ x : ℂ))) ^ 2) +
        nn F m ψ * √(∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
          nn F m (ind (strip w2 l (δ * 2 ^ min k l))
            (fun x => (Ds F m b w1 tr1 k φ x : ℂ))) ^ 2)) := by
  classical
  obtain ⟨A, hA, h1⟩ := comp_far cd C1 hcd hC1 m0
  obtain ⟨C', hC', h2⟩ := comp_near cd C1 hcd hC1 m0
  refine ⟨C', hC', fun δ hδ hδ1 => ?_⟩
  obtain ⟨A', hA', h3⟩ := h2 δ hδ hδ1
  refine ⟨A + A', by positivity, ?_⟩
  intro F m b Θ L w1 w2 tr1 tr2 N hS1 hS2 hK hSup1 hSup2 hN hB φ ψ
  have e1 := h1 F m b Θ L w1 w2 tr1 tr2 hS1 hS2 hK φ ψ
  have e2 := h3 F m b Θ L w1 w2 tr1 tr2 N hS1 hS2 hK hSup1 hSup2 hN hB φ ψ
  have e : ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
      B Θ F m (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ) =
      (∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
        ∑ x ∈ F, ∑ y ∈ F, if farr w1 w2 k l x y then
          K Θ x y * Dk F m b w1 tr1 k φ y * Dk F m b w2 tr2 l ψ x * m x * m y else 0) +
      ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
        ∑ x ∈ F, ∑ y ∈ F, if farr w1 w2 k l x y then 0 else
          K Θ x y * Dk F m b w1 tr1 k φ y * Dk F m b w2 tr2 l ψ x * m x * m y := by
    unfold B
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
  ring

end

/-! ### Random lattices -/

section

private theorem prob_res (a v : ℤ) (n k L : ℕ) (hn : (2 : ℤ) ^ L ≤ 2 ^ k * n) :
    (({x ∈ Finset.Ico a (a + 2 ^ L) | x ≡ v [ZMOD 2 ^ k]}.card : ℕ) : ℤ) ≤ n := by
  have h2 : (0 : ℤ) < 2 ^ k := by positivity
  refine le_trans (Int.ofNat_le.2 (Finset.card_le_card (t := {x ∈ Finset.Ico a (a + 2 ^ k * n) |
    x ≡ v [ZMOD 2 ^ k]}) ?_)) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
  · rw [Int.Ico_filter_modEq_card _ _ h2]
    have : (((a + 2 ^ k * n : ℤ) - v : ℚ)) / ((2 ^ k : ℤ) : ℚ) =
        ((a - v : ℚ)) / ((2 ^ k : ℤ) : ℚ) + ((n : ℤ) : ℚ) := by
      push_cast
      field_simp
      ring
    rw [this, Int.ceil_add_intCast]
    simp

open scoped Classical in
private theorem prob_one (a s : ℤ) (k L : ℕ) (hk : k ≤ L + 1) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (({x ∈ Finset.Ico a (a + 2 ^ L) | ∃ t : ℤ, |(s : ℝ) - t| ≤ ρ ∧
      (t + x) / 2 ^ k ≠ (s + x) / 2 ^ k}.card : ℕ) : ℝ) ≤ 4 * (ρ / 2 ^ k) * 2 ^ L := by
  set R : ℕ := ⌊ρ⌋₊ with hR
  have hRρ : (R : ℝ) ≤ ρ := Nat.floor_le hρ
  have h2 : (0 : ℤ) < 2 ^ k := by positivity
  have hM : 2 ^ L ≤ 2 ^ k * 2 ^ (L - k) ∧ 2 ^ k * 2 ^ (L - k) ≤ 2 * 2 ^ L := by
    rcases Nat.lt_or_ge L k with h | h
    · obtain rfl : k = L + 1 := by omega
      have : L - (L + 1) = 0 := by omega
      rw [this, pow_succ]
      constructor <;> omega
    · rw [← pow_add, show k + (L - k) = L by omega]
      constructor <;> omega
  have hcard : {x ∈ Finset.Ico a (a + 2 ^ L) | ∃ t : ℤ, |(s : ℝ) - t| ≤ ρ ∧
      (t + x) / 2 ^ k ≠ (s + x) / 2 ^ k}.card ≤ (2 * R) * 2 ^ (L - k) := by
    have hsub : {x ∈ Finset.Ico a (a + 2 ^ L) | ∃ t : ℤ, |(s : ℝ) - t| ≤ ρ ∧
        (t + x) / 2 ^ k ≠ (s + x) / 2 ^ k} ⊆ (Finset.Ico (-(R : ℤ)) R).biUnion
          (fun v => {x ∈ Finset.Ico a (a + 2 ^ L) | x ≡ v - s [ZMOD 2 ^ k]}) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
      obtain ⟨hx1, t, ht, hne⟩ := hx
      have ht' : |s - t| ≤ (R : ℤ) := by
        have : |s - t|.natAbs ≤ R := by
          apply Nat.le_floor
          rw [Nat.cast_natAbs]
          push_cast
          simpa using ht
        have h0 := abs_nonneg (s - t)
        omega
      rw [abs_le] at ht'
      have e1 := Int.emod_add_mul_ediv (s + x) (2 ^ k)
      have e2 := Int.emod_nonneg (s + x) h2.ne'
      have e3 := Int.emod_lt_of_pos (s + x) h2
      set e := (s + x) % 2 ^ k
      set d := (s + x) / 2 ^ k
      have key : e < R ∨ 2 ^ k - R ≤ e := by
        by_contra hcon
        push Not at hcon
        apply hne
        have : t + x = (e + (t - s)) + 2 ^ k * d := by linarith
        rw [this, Int.add_mul_ediv_left _ _ h2.ne', Int.ediv_eq_zero_of_lt (by linarith [hcon.1])
          (by linarith [hcon.2])]
        simp
      rcases key with h | h
      · refine ⟨e, Finset.mem_Ico.2 ⟨by linarith [Int.natCast_nonneg R], h⟩, hx1, ?_⟩
        rw [Int.modEq_iff_dvd]
        exact ⟨-d, by linarith⟩
      · refine ⟨e - 2 ^ k, Finset.mem_Ico.2 ⟨by linarith, by linarith [Int.natCast_nonneg R]⟩,
          hx1, ?_⟩
        rw [Int.modEq_iff_dvd]
        exact ⟨-d - 1, by linarith⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le_card_mul _ _ (2 ^ (L - k)) ?_).trans ?_
    · intro v _
      have := prob_res a (v - s) (2 ^ (L - k)) k L (by exact_mod_cast hM.1)
      exact_mod_cast this
    · rw [Int.card_Ico]
      apply Nat.mul_le_mul_right
      omega
  have h1 : (({x ∈ Finset.Ico a (a + 2 ^ L) | ∃ t : ℤ, |(s : ℝ) - t| ≤ ρ ∧
      (t + x) / 2 ^ k ≠ (s + x) / 2 ^ k}.card : ℕ) : ℝ) ≤ (2 * R) * 2 ^ (L - k) := by
    exact_mod_cast hcard
  have h3 : (2 : ℝ) ^ k * 2 ^ (L - k) ≤ 2 * 2 ^ L := by exact_mod_cast hM.2
  have h4 : (0 : ℝ) < 2 ^ k := by positivity
  refine h1.trans ?_
  have h5 : 4 * (ρ / 2 ^ k) * 2 ^ L = 2 * ρ * (2 * 2 ^ L) / 2 ^ k := by ring
  rw [h5, le_div_iff₀ h4]
  calc 2 * (R : ℝ) * 2 ^ (L - k) * 2 ^ k = 2 * R * (2 ^ k * 2 ^ (L - k)) := by ring
    _ ≤ 2 * ρ * (2 * 2 ^ L) := by gcongr

private theorem W_card (L : ℕ) (u : P) : (W L u).card = 4 ^ L := by
  rw [W, Finset.card_product, Int.card_Ico, Int.card_Ico]
  have h : ∀ a : ℤ, (a + 2 ^ L - a).toNat = 2 ^ L := by
    intro a
    rw [add_sub_cancel_left]
    exact_mod_cast Int.toNat_natCast (2 ^ L)
  rw [h, h, ← mul_pow]
  norm_num

open scoped Classical in
private theorem prob_strip8 (L k : ℕ) (u y : P) (ρ : ℝ) (hk : k ≤ L + 1) (hρ : 0 ≤ ρ) :
    (({w ∈ W L u | strip w k ρ y}.card : ℕ) : ℝ) ≤ 8 * (ρ / 2 ^ k) * (W L u).card := by
  set A1 := {x ∈ Finset.Ico (-u.1) (-u.1 + 2 ^ L) | ∃ t : ℤ, |(y.1 : ℝ) - t| ≤ ρ ∧
      (t + x) / 2 ^ k ≠ (y.1 + x) / 2 ^ k} with hA1
  set A2 := {x ∈ Finset.Ico (-u.2) (-u.2 + 2 ^ L) | ∃ t : ℤ, |(y.2 : ℝ) - t| ≤ ρ ∧
      (t + x) / 2 ^ k ≠ (y.2 + x) / 2 ^ k} with hA2
  have hsub : {w ∈ W L u | strip w k ρ y} ⊆
      (A1 ×ˢ Finset.Ico (-u.2) (-u.2 + 2 ^ L)) ∪ (Finset.Ico (-u.1) (-u.1 + 2 ^ L) ×ˢ A2) := by
    intro w hw
    simp only [Finset.mem_filter, W, Finset.mem_product, Finset.mem_union, hA1, hA2] at hw ⊢
    obtain ⟨⟨h1, h2⟩, z, hz, hne⟩ := hw
    have hc := dst_coord y z
    by_cases h : (z.1 + w.1) / 2 ^ k = (y.1 + w.1) / 2 ^ k
    · refine Or.inr ⟨h1, h2, z.2, hc.2.1.trans hz, fun h' => hne ?_⟩
      exact Prod.ext h h'
    · exact Or.inl ⟨⟨h1, z.1, hc.1.trans hz, h⟩, h2⟩
  have hI : ∀ a : ℤ, (Finset.Ico a (a + 2 ^ L)).card = 2 ^ L := by
    intro a
    rw [Int.card_Ico, add_sub_cancel_left]
    exact_mod_cast Int.toNat_natCast (2 ^ L)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product, hI, hI] at hc
  have hc' : (({w ∈ W L u | strip w k ρ y}.card : ℕ) : ℝ) ≤
      (A1.card : ℝ) * 2 ^ L + 2 ^ L * (A2.card : ℝ) := by exact_mod_cast hc
  have h1 := prob_one (-u.1) y.1 k L hk ρ hρ
  have h2 := prob_one (-u.2) y.2 k L hk ρ hρ
  rw [← hA1] at h1
  rw [← hA2] at h2
  rw [W_card]
  have h4 : (((4 : ℕ) ^ L : ℕ) : ℝ) = 2 ^ L * 2 ^ L := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [h4]
  have hp : (0 : ℝ) ≤ 2 ^ L := by positivity
  have h1' := mul_le_mul_of_nonneg_right h1 hp
  have h2' := mul_le_mul_of_nonneg_left h2 hp
  linarith

open scoped Classical in
private theorem prob_strip : ∃ C > 0, ∀ (L k : ℕ) (u y : P) (ρ : ℝ), k ≤ L + 1 → 0 ≤ ρ →
    (({w ∈ W L u | strip w k ρ y}.card : ℕ) : ℝ) ≤ C * (ρ / 2 ^ k) * (W L u).card :=
  ⟨8, by norm_num, fun L k u y ρ hk hρ => prob_strip8 L k u y ρ hk hρ⟩

private theorem prob_geom (m0 n : ℕ) :
    ∑ j ∈ Finset.Ico m0 n, ((1 : ℝ) / 2) ^ (j / 2) ≤ 4 * (1 / 2) ^ (m0 / 2) := by
  rcases Nat.lt_or_ge n m0 with h | h
  · rw [Finset.Ico_eq_empty_of_le h.le]
    simp only [Finset.sum_empty]
    positivity
  · have key : ∑ j ∈ Finset.Ico m0 n, ((1 : ℝ) / 2) ^ (j / 2) +
        (2 * (1 / 2) ^ (n / 2) + 2 * (1 / 2) ^ ((n + 1) / 2)) =
        2 * (1 / 2) ^ (m0 / 2) + 2 * (1 / 2) ^ ((m0 + 1) / 2) := by
      induction n, h using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [← ih, Finset.sum_Ico_succ_top hn, show (n + 1 + 1) / 2 = n / 2 + 1 by omega, pow_succ]
        ring
    have h1 : ((1 : ℝ) / 2) ^ ((m0 + 1) / 2) ≤ (1 / 2) ^ (m0 / 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (0 : ℝ) ≤ 2 * (1 / 2) ^ (n / 2) + 2 * (1 / 2) ^ ((n + 1) / 2) := by positivity
    linarith

private theorem prob_rho (l j : ℕ) :
    (10 * 2 ^ ((l + 1 + j + l + 1) / 2) + 2 * 2 ^ (l + 1) : ℝ) / 2 ^ (l + 1 + j) ≤
      12 * (1 / 2) ^ (j / 2) := by
  have h1 : (l + 1 + j + l + 1) / 2 = (l + 1) + j / 2 := by omega
  have h2 : (2 : ℝ) ^ (l + 1) ≤ 2 ^ (l + 1) * 2 ^ (j / 2) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h3 : (2 : ℝ) ^ (j / 2) * 2 ^ (j / 2) ≤ 2 ^ j := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [h1, pow_add, div_le_iff₀ (by positivity), one_div, inv_pow]
  have h4 : (2 : ℝ) ^ (j / 2) ≤ (2 ^ (j / 2))⁻¹ * 2 ^ j := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h3
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 12 * 2 ^ (l + 1))
  rw [pow_add 2 (l + 1) j]
  linarith

open scoped Classical in
private theorem prob_bad : ∃ C > 0, ∀ (L m0 l : ℕ) (u w2 y : P),
    (({w ∈ W L u | ∃ k, l + 1 + m0 ≤ k ∧ k ≤ L + 1 ∧ ∃ y' z, q w2 (l + 1) y' = q w2 (l + 1) y ∧
      dst y' z ≤ 10 * 2 ^ ((k + l + 1) / 2) ∧ q w k z ≠ q w k y'}.card : ℕ) : ℝ)
      ≤ C * (1 / 2) ^ (m0 / 2) * (W L u).card := by
  refine ⟨384, by norm_num, fun L m0 l u w2 y => ?_⟩
  set ρ : ℕ → ℝ := fun j => 10 * 2 ^ ((l + 1 + j + l + 1) / 2) + 2 * 2 ^ (l + 1) with hρ
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by positivity
  have hsub : {w ∈ W L u | ∃ k, l + 1 + m0 ≤ k ∧ k ≤ L + 1 ∧ ∃ y' z,
      q w2 (l + 1) y' = q w2 (l + 1) y ∧
      dst y' z ≤ 10 * 2 ^ ((k + l + 1) / 2) ∧ q w k z ≠ q w k y'} ⊆
      (Finset.Ico m0 (L + 1 - l)).biUnion (fun j => {w ∈ W L u | strip w (l + 1 + j) (ρ j) y}) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hw ⊢
    obtain ⟨hw, k, h1, h2, y', z, h3, h4, h5⟩ := hw
    obtain ⟨j, rfl⟩ : ∃ j, k = l + 1 + j := ⟨k - (l + 1), by omega⟩
    refine ⟨j, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hw, ?_⟩
    have h6 : dst y y' ≤ 2 * 2 ^ (l + 1) := dst_of_q h3.symm
    by_cases h : q w (l + 1 + j) y' = q w (l + 1 + j) y
    · refine ⟨z, ?_, by rwa [← h]⟩
      have := dst_tri y y' z
      simp only [hρ]
      linarith
    · refine ⟨y', ?_, h⟩
      have : (0 : ℝ) ≤ 10 * 2 ^ ((l + 1 + j + l + 1) / 2) := by positivity
      simp only [hρ]
      linarith
  have hc : (({w ∈ W L u | ∃ k, l + 1 + m0 ≤ k ∧ k ≤ L + 1 ∧ ∃ y' z,
      q w2 (l + 1) y' = q w2 (l + 1) y ∧
      dst y' z ≤ 10 * 2 ^ ((k + l + 1) / 2) ∧ q w k z ≠ q w k y'}.card : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Ico m0 (L + 1 - l),
        (({w ∈ W L u | strip w (l + 1 + j) (ρ j) y}.card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hc.trans ?_
  have hterm : ∀ j ∈ Finset.Ico m0 (L + 1 - l),
      (({w ∈ W L u | strip w (l + 1 + j) (ρ j) y}.card : ℕ) : ℝ) ≤
        96 * (W L u).card * (1 / 2) ^ (j / 2) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    refine (prob_strip8 L (l + 1 + j) u y (ρ j) (by omega) (hρ0 j)).trans ?_
    have := mul_le_mul_of_nonneg_right (prob_rho l j) (Nat.cast_nonneg (α := ℝ) (W L u).card)
    simp only [hρ]
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (prob_geom m0 (L + 1 - l))
    (by positivity : (0 : ℝ) ≤ 96 * (W L u).card)
  linarith

private theorem W_top {L : ℕ} {u w x y : P} (hw : w ∈ W L u)
    (hx : u.1 ≤ x.1 ∧ x.1 < u.1 + 2 ^ L ∧ u.2 ≤ x.2 ∧ x.2 < u.2 + 2 ^ L)
    (hy : u.1 ≤ y.1 ∧ y.1 < u.1 + 2 ^ L ∧ u.2 ≤ y.2 ∧ y.2 < u.2 + 2 ^ L) :
    q w (L + 1) x = q w (L + 1) y := by
  simp only [W, Finset.mem_product, Finset.mem_Ico] at hw
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  have hz : ∀ a : ℤ, 0 ≤ a → a < 2 * 2 ^ L → a / 2 ^ (L + 1) = 0 := fun a h h' =>
    Int.ediv_eq_zero_of_lt h (by rw [pow_succ]; linarith)
  simp only [q]
  rw [hz (x.1 + w.1) (by linarith) (by linarith), hz (x.2 + w.2) (by linarith) (by linarith),
    hz (y.1 + w.1) (by linarith) (by linarith), hz (y.2 + w.2) (by linarith) (by linarith)]

end

/-! ### The estimate for good functions -/

section

private theorem det_anti (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (f g : P → ℂ) :
    B Θ F m f g = -B Θ F m g f := by
  unfold B
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ker_antisymm Θ x y]
  ring

private theorem det_add_left (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (f f1 f2 g : P → ℂ)
    (h : ∀ x ∈ F, f x = f1 x + f2 x) : B Θ F m f g = B Θ F m f1 g + B Θ F m f2 g := by
  unfold B
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h y hy]
  ring

private theorem det_sum_left (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (s : Finset ℕ)
    (f : ℕ → P → ℂ) (g : P → ℂ) :
    B Θ F m (fun x => ∑ k ∈ s, f k x) g = ∑ k ∈ s, B Θ F m (f k) g := by
  unfold B
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]

private theorem det_sum_right (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (s : Finset ℕ)
    (f : ℕ → P → ℂ) (g : P → ℂ) :
    B Θ F m g (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, B Θ F m g (f k) := by
  rw [det_anti, det_sum_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => (det_anti Θ F m g (f k)).symm

private theorem det_add_right (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (f f1 f2 g : P → ℂ)
    (h : ∀ x ∈ F, f x = f1 x + f2 x) : B Θ F m g f = B Θ F m g f1 + B Θ F m g f2 := by
  rw [det_anti, det_add_left Θ F m f f1 f2 g h, det_anti Θ F m g f1, det_anti Θ F m g f2]
  ring

private theorem det_const (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (b : P → ℂ) (a a' : ℂ) :
    B Θ F m (fun x => a * b x) (fun x => a' * b x) = 0 := by
  have h : B Θ F m (fun x => a * b x) (fun x => a' * b x) =
      B Θ F m (fun x => a' * b x) (fun x => a * b x) := by
    unfold B
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have h2 := det_anti Θ F m (fun x => a * b x) (fun x => a' * b x)
  rw [← h] at h2
  exact self_eq_neg.1 h2

private theorem det_top {Θ : P → ℝ} {F : Finset P} {m : P → ℝ} {b : P → ℂ} {C1 : ℝ}
    (hC1 : 0 ≤ C1) (hm : ∀ x ∈ F, 0 < m x)
    (htb : ∀ x ∈ F, ‖op Θ F (fun y => b y * m y) x‖ ≤ C1) (a : ℂ) (g : P → ℂ) :
    ‖B Θ F m (fun x => a * b x) g‖ ≤ C1 * (‖a‖ * √(∑ y ∈ F, m y)) * nn F m g := by
  have h1 : B Θ F m (fun x => a * b x) g =
      ∑ x ∈ F, op Θ F (fun y => b y * m y) x * (a * (g x * m x)) := by
    unfold B op
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have h2 : ∑ x ∈ F, ‖g x‖ * m x ≤ √(∑ y ∈ F, m y) * nn F m g := by
    unfold nn
    have := Real.sum_mul_le_sqrt_mul_sqrt F (fun x => √(m x)) (fun x => ‖g x‖ * √(m x))
    refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun x hx => ?_
      have := Real.mul_self_sqrt (hm x hx).le
      calc ‖g x‖ * m x = ‖g x‖ * (√(m x) * √(m x)) := by rw [this]
        _ = _ := by ring
    · congr 2
      · exact Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hm x hx).le
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [mul_pow, Real.sq_sqrt (hm x hx).le]
  rw [h1]
  calc ‖∑ x ∈ F, op Θ F (fun y => b y * m y) x * (a * (g x * m x))‖
      ≤ ∑ x ∈ F, C1 * ‖a‖ * (‖g x‖ * m x) := by
        refine norm_sum_le_of_le _ fun x hx => ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm x hx).le,
          ← mul_assoc]
        have := hm x hx
        gcongr
        exact htb x hx
    _ = C1 * ‖a‖ * ∑ x ∈ F, ‖g x‖ * m x := by rw [Finset.mul_sum]
    _ ≤ C1 * ‖a‖ * (√(∑ y ∈ F, m y) * nn F m g) := by gcongr
    _ = _ := by ring

private theorem det_split (L m0 : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L, f k l =
      (∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with l + 1 + m0 ≤ k, f k l) +
      (∑ l ∈ Finset.range L, ∑ k ∈ Finset.range L with k + 1 + m0 ≤ l, f k l) +
      ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0, f k l := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (f := fun l k => if k + 1 + m0 ≤ l then f k l else 0),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l + 1 + m0 ≤ k
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  · by_cases h2 : k + 1 + m0 ≤ l
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega)]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega)]
      ring

/-- top coefficient, chosen constant -/
private theorem det_coef {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w : P} {L : ℕ}
    {tr : ℕ → P → Prop} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) (f : P → ℂ) :
    ∃ a : ℂ, (∀ x ∈ F, f x = a * b x + ∑ k ∈ Finset.range L, Dk F m b w tr k f x) ∧
      ‖a‖ * √(∑ y ∈ F, m y) ≤ cd⁻¹ * nn F m f := by
  obtain ⟨x0, h0⟩ := hS.ne
  obtain ⟨h1, h2⟩ := mart_decomp hcd hS f
  refine ⟨co F m b w L f x0, fun x hx => ?_, h2 x0 h0⟩
  have : co F m b w L f x = co F m b w L f x0 := by
    simp only [co, ci, hS.top x hx x0 h0]
  rw [← this]
  exact h1 x hx

private theorem det_decomp {Θ : P → ℝ} {F : Finset P} {m : P → ℝ} {b : P → ℂ} (L : ℕ)
    (φ ψ : P → ℂ) (a a' : ℂ) (D D' : ℕ → P → ℂ)
    (h : ∀ x ∈ F, φ x = a * b x + ∑ k ∈ Finset.range L, D k x)
    (h' : ∀ x ∈ F, ψ x = a' * b x + ∑ k ∈ Finset.range L, D' k x) :
    B Θ F m φ ψ = B Θ F m (fun x => a * b x) ψ - B Θ F m (fun x => a' * b x) φ +
      ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L, B Θ F m (D k) (D' l) := by
  have e1 := det_add_left Θ F m φ (fun x => a * b x) (fun x => ∑ k ∈ Finset.range L, D k x) ψ h
  have e2 := det_add_right Θ F m ψ (fun x => a' * b x) (fun x => ∑ k ∈ Finset.range L, D' k x)
    (fun x => ∑ k ∈ Finset.range L, D k x) h'
  have e3 := det_add_left Θ F m φ (fun x => a * b x) (fun x => ∑ k ∈ Finset.range L, D k x)
    (fun x => a' * b x) h
  rw [det_const, zero_add] at e3
  rw [e1, e2, ← e3, det_anti Θ F m φ, det_sum_left]
  simp only [det_sum_right]
  ring

/-- deterministic estimate for good functions -/
private theorem det (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) (m0 : ℕ) : ∃ C' > 0, ∀ δ : ℝ, 0 < δ →
    δ ≤ 1 → ∃ C > 0, ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (Θ : P → ℝ) (L : ℕ) (w1 w2 : P)
    (tr1 tr2 : ℕ → P → Prop) (N : ℝ),
    Sys F m b cd w1 L tr1 → Sys F m b cd w2 L tr2 → KH F m b Θ C1 → Sup F Θ w1 L tr1 →
    Sup F Θ w2 L tr2 → 0 ≤ N → (∀ f g, ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) →
    ∀ φ ψ : P → ℂ, Good F m b w1 w2 L tr2 m0 ψ → Good F m b w2 w1 L tr1 m0 φ →
    ‖B Θ F m φ ψ‖ ≤ C * nn F m φ * nn F m ψ +
      C' * N * (nn F m φ *
          √(∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
          nn F m (ind (strip w1 k (δ * 2 ^ min k l)) (fun x => (Ds F m b w2 tr2 l ψ x : ℂ))) ^ 2) +
        nn F m ψ * √(∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L with k ≤ l + m0 ∧ l ≤ k + m0,
          nn F m (ind (strip w2 l (δ * 2 ^ min k l))
            (fun x => (Ds F m b w1 tr1 k φ x : ℂ))) ^ 2)) := by
  obtain ⟨Cs, hCs, hsm⟩ := reg_small cd C1 hcd hC1
  obtain ⟨C', hC', hco⟩ := reg_comp cd C1 hcd hC1 m0
  refine ⟨C', hC', fun δ hδ hδ1 => ?_⟩
  obtain ⟨Cc, hCc, hco⟩ := hco δ hδ hδ1
  refine ⟨2 * (C1 * cd⁻¹) + 2 * Cs + Cc, by positivity, ?_⟩
  intro F m b Θ L w1 w2 tr1 tr2 N hS1 hS2 hK hU1 hU2 hN hBN φ ψ hψ hφ
  have r1 := hsm F m b Θ L m0 w1 w2 tr1 tr2 hS1 hS2 hK hU1 φ ψ hψ
  have r2 := hsm F m b Θ L m0 w2 w1 tr2 tr1 hS2 hS1 hK hU2 ψ φ hφ
  have r3 := hco F m b Θ L w1 w2 tr1 tr2 N hS1 hS2 hK hU1 hU2 hN hBN φ ψ
  obtain ⟨a, ha, ha'⟩ := det_coef hcd hS1 φ
  obtain ⟨a', hb, hb'⟩ := det_coef hcd hS2 ψ
  have hC0 : 0 ≤ C1 := by linarith
  have t1 := det_top hC0 hS1.mpos hK.tb a ψ
  have t2 := det_top hC0 hS1.mpos hK.tb a' φ
  have n1 : 0 ≤ nn F m φ := Real.sqrt_nonneg _
  have n2 : 0 ≤ nn F m ψ := Real.sqrt_nonneg _
  have t1' : C1 * (‖a‖ * √(∑ y ∈ F, m y)) * nn F m ψ ≤ C1 * (cd⁻¹ * nn F m φ) * nn F m ψ := by
    gcongr
  have t2' : C1 * (‖a'‖ * √(∑ y ∈ F, m y)) * nn F m φ ≤ C1 * (cd⁻¹ * nn F m ψ) * nn F m φ := by
    gcongr
  have r2' : ‖∑ l ∈ Finset.range L, ∑ k ∈ Finset.range L with k + 1 + m0 ≤ l,
      B Θ F m (Dk F m b w1 tr1 k φ) (Dk F m b w2 tr2 l ψ)‖ ≤ Cs * nn F m ψ * nn F m φ := by
    refine (le_of_eq ?_).trans r2
    rw [← norm_neg]
    simp only [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    exact (det_anti _ _ _ _ _).symm
  rw [det_decomp L φ ψ a a' _ _ ha hb, det_split L m0]
  refine (norm_add_le _ _).trans ?_
  have s1 := norm_sub_le (B Θ F m (fun x => a * b x) ψ) (B Θ F m (fun x => a' * b x) φ)
  refine (add_le_add s1 ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))).trans ?_
  linarith

end

/-! ### Averaging over lattices -/

section

private theorem expo_nn_sq {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) (f : P → ℂ) :
    nn F m f ^ 2 = ∑ x ∈ F, ‖f x‖ ^ 2 * m x := by
  unfold nn
  exact Real.sq_sqrt (Finset.sum_nonneg fun x hx => mul_nonneg (sq_nonneg _) (hm x hx).le)
private theorem expo_nn_nonneg (F : Finset P) (m : P → ℝ) (f : P → ℂ) : 0 ≤ nn F m f :=
  Real.sqrt_nonneg _
private theorem expo_nn_mono {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) {f g : P → ℂ}
    (h : ∀ x ∈ F, ‖f x‖ ≤ ‖g x‖) : nn F m f ≤ nn F m g :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2) (hm x hx).le)
private theorem expo_norm_sub_sq (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have h0 := norm_nonneg (a - b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
private theorem expo_nn_sub_sq {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) (f g : P → ℂ) :
    nn F m (fun x => f x - g x) ^ 2 ≤ 2 * nn F m f ^ 2 + 2 * nn F m g ^ 2 := by
  rw [expo_nn_sq hm, expo_nn_sq hm, expo_nn_sq hm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have := mul_le_mul_of_nonneg_right (expo_norm_sub_sq (f x) (g x)) (hm x hx).le
  linarith
private theorem expo_B_left (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (f h g : P → ℂ) :
    B Θ F m f g = B Θ F m (fun x => f x - h x) g + B Θ F m h g := by
  simp only [B, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring
private theorem expo_B_right (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (f h g : P → ℂ) :
    B Θ F m g f = B Θ F m g (fun x => f x - h x) + B Θ F m g h := by
  simp only [B, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring
private theorem expo_co_sub (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (k : ℕ) (f g : P → ℂ)
    (x : P) : co F m b w k (fun x => f x - g x) x = co F m b w k f x - co F m b w k g x := by
  simp only [co, ci, sub_mul, Finset.sum_sub_distrib, sub_div]
private theorem expo_Dk_sub (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (tr : ℕ → P → Prop)
    (k : ℕ) (f g : P → ℂ) (x : P) : Dk F m b w tr k (fun x => f x - g x) x =
      Dk F m b w tr k f x - Dk F m b w tr k g x := by
  simp only [Dk, Ek, expo_co_sub]
  split_ifs <;> ring
private theorem expo_q_succ {w : P} {k : ℕ} {x y : P} (h : q w k x = q w k y) :
    q w (k + 1) x = q w (k + 1) y := by
  simp only [q, Prod.mk.injEq] at h ⊢
  have e : ∀ a : ℤ, a / 2 ^ (k + 1) = a / 2 ^ k / 2 := fun a => by
    rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ]
  rw [e, e, e, e, h.1, h.2]
  exact ⟨rfl, rfl⟩
private theorem expo_co_congr (F : Finset P) (m : P → ℝ) (b : P → ℂ) {w : P} {k : ℕ} {x y : P}
    (f : P → ℂ) (h : q w k y = q w k x) : co F m b w k f y = co F m b w k f x := by
  simp only [co, ci, h]
private theorem expo_Ds_nonneg (F : Finset P) (m : P → ℝ) (b : P → ℂ) (w : P) (tr : ℕ → P → Prop)
    (k : ℕ) (f : P → ℂ) (x : P) : 0 ≤ Ds F m b w tr k f x := by
  unfold Ds
  split_ifs <;> exact norm_nonneg _
private theorem expo_Dk_tr {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w : P} {L : ℕ}
    {tr : ℕ → P → Prop} (hS : Sys F m b cd w L tr) {k : ℕ} (f : P → ℂ) {x y : P}
    (h : q w k y = q w k x) (ht : tr k x) : Dk F m b w tr k f y =
      (co F m b w k f x - co F m b w (k + 1) f x) * b y := by
  have h1 : tr k y := (hS.trcube k y x h).2 ht
  have h2 : tr (k + 1) y := hS.trup k y h1
  simp only [Dk, Ek, h1, h2, ite_true]
  rw [expo_co_congr F m b f h, expo_co_congr F m b f (expo_q_succ h)]
  ring
open scoped Classical in
private theorem expo_ms_ge {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) {A : P → Prop}
    {x : P} (hx : x ∈ F) (hA : A x) : m x ≤ ms F m A :=
  Finset.single_le_sum (f := m) (fun y hy => (hm y (Finset.mem_filter.1 hy).1).le)
    (Finset.mem_filter.2 ⟨hx, hA⟩)
private theorem expo_Ds_le {F : Finset P} {m : P → ℝ} {b : P → ℂ} {cd : ℝ} {w : P} {L : ℕ}
    {tr : ℕ → P → Prop} (hcd : 0 < cd) (hS : Sys F m b cd w L tr) {k : ℕ} (hk : k < L)
    (φ f : P → ℂ) (h : ∀ y ∈ F, ‖Dk F m b w tr k φ y‖ ≤ ‖Dk F m b w tr k f y‖) {x : P}
    (hx : x ∈ F) : Ds F m b w tr k φ x ≤ Ds F m b w tr k f x := by
  unfold Ds
  split_ifs with ht
  · obtain ⟨y, hy, hq, hb⟩ : ∃ y ∈ F, q w k y = q w k x ∧ b y ≠ 0 := by
      by_contra hc
      push Not at hc
      have h0 : ci F m w k b x = 0 := by
        unfold ci
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_filter] at hy
        rw [hc y hy.1 hy.2, zero_mul]
      have h1 := hS.acc k hk.le x hx ht
      rw [h0, norm_zero] at h1
      have h2 : m x ≤ cm F m w k x := expo_ms_ge hS.mpos (A := fun y => q w k y = q w k x) hx rfl
      have h3 := hS.mpos x hx
      have h4 : 0 < cd * cm F m w k x := mul_pos hcd (h3.trans_le h2)
      linarith
    have h1 := h y hy
    rw [expo_Dk_tr hS φ hq ht, expo_Dk_tr hS f hq ht, norm_mul, norm_mul] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hb)
  · exact h x hx
open scoped Classical in
private theorem expo_count {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) (V : Finset P)
    (A : P → P → Prop) (h : P → ℂ) (p : ℝ)
    (hp : ∀ x ∈ F, (({w ∈ V | A w x}.card : ℕ) : ℝ) ≤ p) :
    ∑ w ∈ V, nn F m (ind (A w) h) ^ 2 ≤ p * nn F m h ^ 2 := by
  simp only [expo_nn_sq hm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have e : ∀ w, ‖ind (A w) h x‖ ^ 2 * m x = if A w x then ‖h x‖ ^ 2 * m x else 0 := fun w => by
    unfold ind
    split_ifs <;> simp
  simp only [e]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hp x hx) (mul_nonneg (sq_nonneg _) (hm x hx).le)
private theorem expo_cs (V : Finset P) (a : P → ℝ) (κ A : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (h : ∑ w ∈ V, a w ^ 2 ≤ κ ^ 2 * V.card * A ^ 2) : ∑ w ∈ V, a w ≤ κ * V.card * A := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := V) (f := a)
  have hn : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := h1
    _ ≤ (V.card : ℝ) * (κ ^ 2 * V.card * A ^ 2) := mul_le_mul_of_nonneg_left h hn
    _ = _ := by ring

/-- the level `l + 1` square of `x` in the lattice `w'` is bad with respect to `w` -/
private def expo_Bd (L m0 : ℕ) (w w' : P) (l : ℕ) (x : P) : Prop :=
  ∃ k, l + 1 + m0 ≤ k ∧ k ≤ L + 1 ∧ ∃ y' z, q w' (l + 1) y' = q w' (l + 1) x ∧
    dst y' z ≤ 10 * 2 ^ ((k + l + 1) / 2) ∧ q w k z ≠ q w k y'
/-- bad part -/
private def expo_fb (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L m0 : ℕ) (w w' : P)
    (tr' : ℕ → P → Prop) (f : P → ℂ) : P → ℂ := fun x =>
  ∑ k ∈ Finset.range (L + 1), ind (expo_Bd L m0 w w' k) (Dk F m b w' tr' k f) x

private theorem expo_ind_le (A : P → Prop) (h : P → ℂ) (x : P) : ‖ind A h x‖ ≤ ‖h x‖ := by
  unfold ind
  split_ifs <;> simp

private theorem expo_split (cd : ℝ) (hcd : 0 < cd) : ∃ Cg > 0, ∃ Cb > 0, ∃ Cd > 0,
    ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L : ℕ) (u : P) (m0 : ℕ) (w' : P)
    (tr' : ℕ → P → Prop) (f : P → ℂ), Sys F m b cd w' (L + 1) tr' →
    (∀ w, nn F m (fun x => f x - expo_fb F m b L m0 w w' tr' f x) ≤ Cg * nn F m f ∧
      Good F m b w w' (L + 1) tr' m0 (fun x => f x - expo_fb F m b L m0 w w' tr' f x) ∧
      ∀ k < L + 1, ∀ x ∈ F, Ds F m b w' tr' k (fun x => f x - expo_fb F m b L m0 w w' tr' f x) x
        ≤ Ds F m b w' tr' k f x) ∧
    ∑ w ∈ W L u, nn F m (expo_fb F m b L m0 w w' tr' f) ^ 2
      ≤ Cb * (1 / 2) ^ (m0 / 2) * (W L u).card * nn F m f ^ 2 ∧
    ∑ l ∈ Finset.range (L + 1), nn F m (fun x => (Ds F m b w' tr' l f x : ℂ)) ^ 2
      ≤ Cd * nn F m f ^ 2 := by
  obtain ⟨Cs, hCs, hs⟩ := mart_synth cd hcd
  obtain ⟨Cm, hCm, hms⟩ := mart_sum cd hcd
  obtain ⟨Cp, hCp, hp⟩ := prob_bad
  refine ⟨√(2 + 2 * (Cs * Cm)), by positivity, Cs * Cp * Cm, by positivity, Cm ^ 2 * Cm,
    by positivity, ?_⟩
  intro F m b L u m0 w' tr' f hS
  have hm := hS.mpos
  obtain ⟨hsum, hDs⟩ := hms F m b w' (L + 1) tr' hS f
  have hsy := fun w => hs F m b w' (L + 1) tr' hS f (expo_Bd L m0 w w')
    (fun k x y hxy => by unfold expo_Bd; rw [hxy])
  have hDk : ∀ w, ∀ k < L + 1, ∀ x ∈ F,
      Dk F m b w' tr' k (fun x => f x - expo_fb F m b L m0 w w' tr' f x) x =
      Dk F m b w' tr' k f x - ind (expo_Bd L m0 w w' k) (Dk F m b w' tr' k f) x := by
    intro w k hk x hx
    rw [expo_Dk_sub, ← (hsy w).2.1 k hk x hx]
    rfl
  refine ⟨fun w => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have h1 := expo_nn_sub_sq hm f (expo_fb F m b L m0 w w' tr' f)
    have h2 : nn F m (expo_fb F m b L m0 w w' tr' f) ^ 2 ≤ Cs * (Cm * nn F m f ^ 2) := by
      refine (hsy w).1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hsum) hCs.le)
      exact Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (expo_nn_nonneg _ _ _)
        (expo_nn_mono hm fun x _ => expo_ind_le _ _ x) 2
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (expo_nn_nonneg _ _ _))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  · intro l hl y hy hne y' hy' k hk1 hk2 z hz
    by_contra hq
    refine hne ?_
    rw [hDk w l hl y hy]
    have : expo_Bd L m0 w w' l y := ⟨k, hk1, hk2, y', z, hy', hz, hq⟩
    simp [ind, this]
  · intro k hk x hx
    refine expo_Ds_le hcd hS hk _ _ (fun y hy => ?_) hx
    rw [hDk w k hk y hy]
    unfold ind
    split_ifs <;> simp
  · calc _ ≤ ∑ w ∈ W L u, Cs * ∑ k ∈ Finset.range (L + 1),
          nn F m (ind (expo_Bd L m0 w w' k) (Dk F m b w' tr' k f)) ^ 2 :=
          Finset.sum_le_sum fun w _ => (hsy w).1
      _ = Cs * ∑ k ∈ Finset.range (L + 1), ∑ w ∈ W L u,
          nn F m (ind (expo_Bd L m0 w w' k) (Dk F m b w' tr' k f)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ Cs * ∑ k ∈ Finset.range (L + 1), Cp * (1 / 2) ^ (m0 / 2) * (W L u).card *
          nn F m (Dk F m b w' tr' k f) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hCs.le
          refine expo_count hm (W L u) (fun w => expo_Bd L m0 w w' k) _ _ fun x _ => ?_
          exact hp L m0 k u w' x
      _ ≤ Cs * (Cp * (1 / 2) ^ (m0 / 2) * (W L u).card * (Cm * nn F m f ^ 2)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hCs.le
      _ = _ := by ring
  · calc _ ≤ ∑ l ∈ Finset.range (L + 1), Cm ^ 2 * nn F m (Dk F m b w' tr' l f) ^ 2 := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (expo_nn_nonneg _ _ _) (hDs l (Finset.mem_range.1 hl)).1 2
      _ ≤ _ := by
          rw [← Finset.mul_sum, mul_assoc]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem expo_close (L m0 l : ℕ) :
    ({k ∈ Finset.range (L + 1) | k ≤ l + m0 ∧ l ≤ k + m0}.card : ℝ) ≤ 2 * m0 + 1 := by
  have h : {k ∈ Finset.range (L + 1) | k ≤ l + m0 ∧ l ≤ k + m0} ⊆ Finset.Icc (l - m0) (l + m0) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_Icc]
    omega
  have h1 := Finset.card_le_card h
  rw [Nat.card_Icc] at h1
  have h2 : {k ∈ Finset.range (L + 1) | k ≤ l + m0 ∧ l ≤ k + m0}.card ≤ 2 * m0 + 1 := by omega
  exact_mod_cast h2

private theorem expo_strip : ∃ Cp > 0, ∀ (F : Finset P) (m : P → ℝ) (L : ℕ) (u : P)
    (h : ℕ → P → ℂ) (m0 : ℕ) (δ : ℝ), (∀ x ∈ F, 0 < m x) → 0 ≤ δ →
    ∑ w ∈ W L u, ∑ l ∈ Finset.range (L + 1),
      ∑ k ∈ Finset.range (L + 1) with k ≤ l + m0 ∧ l ≤ k + m0,
        nn F m (ind (strip w k (δ * 2 ^ min k l)) (h l)) ^ 2
      ≤ Cp * δ * (2 * m0 + 1) * (W L u).card * ∑ l ∈ Finset.range (L + 1), nn F m (h l) ^ 2 := by
  obtain ⟨Cp, hCp, hp⟩ := prob_strip
  refine ⟨Cp, hCp, ?_⟩
  intro F m L u h m0 δ hm hδ
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.sum_comm]
  calc _ ≤ ∑ k ∈ Finset.range (L + 1) with k ≤ l + m0 ∧ l ≤ k + m0,
        Cp * δ * (W L u).card * nn F m (h l) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
        refine expo_count hm (W L u) (fun w => strip w k (δ * 2 ^ min k l)) _ _ fun x _ => ?_
        refine (hp L k u x (δ * 2 ^ min k l) hk1.le (by positivity)).trans ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCp.le)
          (Nat.cast_nonneg _)
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (min_le_left _ _)) hδ
    _ = ({k ∈ Finset.range (L + 1) | k ≤ l + m0 ∧ l ≤ k + m0}.card : ℝ) *
        (Cp * δ * (W L u).card * nn F m (h l) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * m0 + 1) * (Cp * δ * (W L u).card * nn F m (h l) ^ 2) :=
        mul_le_mul_of_nonneg_right (expo_close L m0 l) (by positivity)
    _ = _ := by ring

/-- the strip terms -/
private def expo_S (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L m0 : ℕ) (δ : ℝ) (w w' : P)
    (tr' : ℕ → P → Prop) (f : P → ℂ) : ℝ := ∑ l ∈ Finset.range (L + 1),
  ∑ k ∈ Finset.range (L + 1) with k ≤ l + m0 ∧ l ≤ k + m0,
    nn F m (ind (strip w k (δ * 2 ^ min k l)) (fun x => (Ds F m b w' tr' l f x : ℂ))) ^ 2

private theorem expo_S_mono {F : Finset P} {m : P → ℝ} (hm : ∀ x ∈ F, 0 < m x) (b : P → ℂ)
    (L m0 : ℕ) (δ : ℝ) (w w' : P) (tr' : ℕ → P → Prop) (φ f : P → ℂ)
    (h : ∀ k < L + 1, ∀ x ∈ F, Ds F m b w' tr' k φ x ≤ Ds F m b w' tr' k f x) :
    expo_S F m b L m0 δ w w' tr' φ ≤ expo_S F m b L m0 δ w w' tr' f := by
  refine Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun k _ => ?_
  refine pow_le_pow_left₀ (expo_nn_nonneg _ _ _) (expo_nn_mono hm fun x hx => ?_) 2
  unfold ind
  split_ifs
  · rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (expo_Ds_nonneg _ _ _ _ _ _ _ _),
      Real.norm_of_nonneg (expo_Ds_nonneg _ _ _ _ _ _ _ _)]
    exact h l (Finset.mem_range.1 hl) x hx
  · exact le_rfl
private theorem expo_S_nonneg (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L m0 : ℕ) (δ : ℝ) (w w' : P)
    (tr' : ℕ → P → Prop) (f : P → ℂ) : 0 ≤ expo_S F m b L m0 δ w w' tr' f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
private theorem expo_S_one (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L m0 : ℕ) (δ : ℝ) (w1 w2 : P)
    (tr2 : ℕ → P → Prop) (ψ : P → ℂ) :
    ∑ k ∈ Finset.range (L + 1), ∑ l ∈ Finset.range (L + 1) with k ≤ l + m0 ∧ l ≤ k + m0,
      nn F m (ind (strip w1 k (δ * 2 ^ min k l)) (fun x => (Ds F m b w2 tr2 l ψ x : ℂ))) ^ 2 =
    expo_S F m b L m0 δ w1 w2 tr2 ψ := by
  unfold expo_S
  refine Finset.sum_comm' fun k l => ?_
  simp only [Finset.mem_filter]
  tauto
private theorem expo_S_two (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L m0 : ℕ) (δ : ℝ) (w1 w2 : P)
    (tr1 : ℕ → P → Prop) (φ : P → ℂ) :
    ∑ k ∈ Finset.range (L + 1), ∑ l ∈ Finset.range (L + 1) with k ≤ l + m0 ∧ l ≤ k + m0,
      nn F m (ind (strip w2 l (δ * 2 ^ min k l)) (fun x => (Ds F m b w1 tr1 k φ x : ℂ))) ^ 2 =
    expo_S F m b L m0 δ w2 w1 tr1 φ := by
  unfold expo_S
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun l _ => ?_
  · exact Finset.filter_congr fun l _ => and_comm
  · rw [min_comm]

/-- summary of the decomposition for one function in one lattice, averaged over the other one -/
private theorem expo_avg (cd : ℝ) (hcd : 0 < cd) : ∃ Cg > 0, ∀ κb > 0, ∃ m0 : ℕ, ∀ κs > 0,
    ∃ δ > 0, δ ≤ 1 ∧
    ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L : ℕ) (u : P) (w' : P)
    (tr' : ℕ → P → Prop) (f : P → ℂ) (A : ℝ), Sys F m b cd w' (L + 1) tr' → nn F m f ≤ A →
    (∀ w, nn F m (fun x => f x - expo_fb F m b L m0 w w' tr' f x) ≤ Cg * A ∧
      Good F m b w w' (L + 1) tr' m0 (fun x => f x - expo_fb F m b L m0 w w' tr' f x) ∧
      expo_S F m b L m0 δ w w' tr' (fun x => f x - expo_fb F m b L m0 w w' tr' f x)
        ≤ expo_S F m b L m0 δ w w' tr' f) ∧
    ∑ w ∈ W L u, nn F m (expo_fb F m b L m0 w w' tr' f) ≤ κb * (W L u).card * A ∧
    ∑ w ∈ W L u, √(expo_S F m b L m0 δ w w' tr' f) ≤ κs * (W L u).card * A := by
  obtain ⟨Cg, hCg, Cb, hCb, Cd, hCd, h⟩ := expo_split cd hcd
  obtain ⟨Cp, hCp, hst⟩ := expo_strip
  refine ⟨Cg, hCg, fun κb hκb => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < κb ^ 2 / Cb by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨2 * n, fun κs hκs => ?_⟩
  have hD : 0 < Cp * (2 * ((2 * n : ℕ) : ℝ) + 1) * Cd := by positivity
  refine ⟨min 1 (κs ^ 2 / (Cp * (2 * ((2 * n : ℕ) : ℝ) + 1) * Cd)), lt_min one_pos (by positivity),
    min_le_left _ _, ?_⟩
  set δ := min 1 (κs ^ 2 / (Cp * (2 * ((2 * n : ℕ) : ℝ) + 1) * Cd)) with hδ
  have hδ0 : 0 ≤ δ := le_min zero_le_one (by positivity)
  have hδ1 : δ * (Cp * (2 * ((2 * n : ℕ) : ℝ) + 1) * Cd) ≤ κs ^ 2 :=
    (le_div_iff₀ hD).1 (min_le_right _ _)
  intro F m b L u w' tr' f A hS hA
  have h0 := expo_nn_nonneg F m f
  have hA0 : 0 ≤ A := h0.trans hA
  have hm := hS.mpos
  have hsq : nn F m f ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ h0 hA 2
  obtain ⟨h1, h2, h3⟩ := h F m b L u (2 * n) w' tr' f hS
  refine ⟨fun w => ⟨(h1 w).1.trans (mul_le_mul_of_nonneg_left hA hCg.le), (h1 w).2.1,
    expo_S_mono hm b L _ δ w w' tr' _ _ (h1 w).2.2⟩, ?_, ?_⟩
  · refine expo_cs _ _ _ _ hκb.le hA0 (h2.trans ?_)
    rw [Nat.mul_div_cancel_left n two_pos]
    have h4 : Cb * (1 / 2) ^ n ≤ κb ^ 2 := by
      rw [lt_div_iff₀ hCb] at hn
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)) hsq (sq_nonneg _)
      (by positivity)
  · refine expo_cs _ _ _ _ hκs.le hA0 ?_
    simp only [Real.sq_sqrt (expo_S_nonneg _ _ _ _ _ _ _ _ _ _)]
    refine (hst F m L u (fun l x => (Ds F m b w' tr' l f x : ℂ)) (2 * n) δ hm hδ0).trans ?_
    calc _ ≤ Cp * δ * (2 * ((2 * n : ℕ) : ℝ) + 1) * (W L u).card * (Cd * A ^ 2) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hsq hCd.le))
            (by positivity)
      _ = δ * (Cp * (2 * ((2 * n : ℕ) : ℝ) + 1) * Cd) * (W L u).card * A ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _))
          (sq_nonneg _)

private theorem expo_pair {Θ : P → ℝ} {F : Finset P} {m : P → ℝ} {f g fb gb : P → ℂ}
    {N Af Ag Cg C C' S1 S2 T1 T2 : ℝ} (hN : 0 ≤ N) (hC : 0 < C) (hC' : 0 < C')
    (hCg : 0 < Cg) (hAf : 0 ≤ Af)
    (hB : ∀ f g, ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) (hg : nn F m g ≤ Ag)
    (hfg : nn F m (fun x => f x - fb x) ≤ Cg * Af) (hgg : nn F m (fun x => g x - gb x) ≤ Cg * Ag)
    (hS1 : S1 ≤ T1) (hS2 : S2 ≤ T2)
    (hd : ‖B Θ F m (fun x => f x - fb x) (fun x => g x - gb x)‖ ≤
      C * nn F m (fun x => f x - fb x) * nn F m (fun x => g x - gb x) +
      C' * N * (nn F m (fun x => f x - fb x) * √S1 + nn F m (fun x => g x - gb x) * √S2)) :
    ‖B Θ F m f g‖ ≤ C * Cg ^ 2 * Af * Ag + (C' * N * Cg * Af * √T1 + N * Cg * Af * nn F m gb) +
      (C' * N * Cg * Ag * √T2 + N * Ag * nn F m fb) := by
  have hAg : 0 ≤ Ag := (expo_nn_nonneg F m g).trans hg
  rw [expo_B_left Θ F m f fb g, expo_B_right Θ F m g gb]
  have t1 := norm_add₃_le (a := B Θ F m (fun x => f x - fb x) (fun x => g x - gb x))
    (b := B Θ F m (fun x => f x - fb x) gb) (c := B Θ F m fb g)
  have t2 : ‖B Θ F m (fun x => f x - fb x) gb‖ ≤ N * (Cg * Af) * nn F m gb :=
    (hB _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfg hN)
      (expo_nn_nonneg _ _ _))
  have t3 : ‖B Θ F m fb g‖ ≤ N * nn F m fb * Ag :=
    (hB _ _).trans (mul_le_mul_of_nonneg_left hg (mul_nonneg hN (expo_nn_nonneg _ _ _)))
  have t4 : C * nn F m (fun x => f x - fb x) * nn F m (fun x => g x - gb x) ≤
      C * (Cg * Af) * (Cg * Ag) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hfg hC.le) hgg (expo_nn_nonneg _ _ _) (by positivity)
  have t5 : nn F m (fun x => f x - fb x) * √S1 ≤ Cg * Af * √T1 :=
    mul_le_mul hfg (Real.sqrt_le_sqrt hS1) (Real.sqrt_nonneg _) (by positivity)
  have t6 : nn F m (fun x => g x - gb x) * √S2 ≤ Cg * Ag * √T2 :=
    mul_le_mul hgg (Real.sqrt_le_sqrt hS2) (Real.sqrt_nonneg _) (by positivity)
  have t7 := mul_le_mul_of_nonneg_left (add_le_add t5 t6) (mul_nonneg hC'.le hN)
  linarith

private theorem expo_sum (V : Finset P) (z : P → P → ℂ) (x x' y y' : P → P → ℝ)
    (c0 c1 c2 c3 c4 X X' Y Y' : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4)
    (hz : ∀ v ∈ V, ∀ w ∈ V, ‖z v w‖ ≤ c0 + (c1 * x v w + c2 * x' v w) + (c3 * y v w + c4 * y' v w))
    (hx : ∀ w ∈ V, ∑ v ∈ V, x v w ≤ X) (hx' : ∀ w ∈ V, ∑ v ∈ V, x' v w ≤ X')
    (hy : ∀ v ∈ V, ∑ w ∈ V, y v w ≤ Y) (hy' : ∀ v ∈ V, ∑ w ∈ V, y' v w ≤ Y') :
    ‖∑ v ∈ V, ∑ w ∈ V, z v w‖ ≤ (V.card : ℝ) ^ 2 * c0 +
      V.card * (c1 * X + c2 * X' + c3 * Y + c4 * Y') := by
  have sw : ∀ t : P → P → ℝ, ∀ T : ℝ, (∀ v ∈ V, ∑ w ∈ V, t v w ≤ T) →
      ∑ v ∈ V, ∑ w ∈ V, t v w ≤ V.card * T := fun t T h => by
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have ex := sw (fun w v => x v w) X hx
  have ex' := sw (fun w v => x' v w) X' hx'
  rw [Finset.sum_comm] at ex ex'
  have ey := mul_le_mul_of_nonneg_left (sw y Y hy) h3
  have ey' := mul_le_mul_of_nonneg_left (sw y' Y' hy') h4
  have ex1 := mul_le_mul_of_nonneg_left ex h1
  have ex1' := mul_le_mul_of_nonneg_left ex' h2
  have hs : ‖∑ v ∈ V, ∑ w ∈ V, z v w‖ ≤ ∑ v ∈ V, ∑ w ∈ V,
      (c0 + (c1 * x v w + c2 * x' v w) + (c3 * y v w + c4 * y' v w)) :=
    norm_sum_le_of_le _ fun v hv => norm_sum_le_of_le _ fun w hw => hz v hv w hw
  refine hs.trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  nlinarith

/-- averaged bilinear estimate over pairs of lattices -/
private theorem expo (cd C1 : ℝ) (hcd : 0 < cd) (hC1 : 1 ≤ C1) (ε : ℝ) (hε : 0 < ε) : ∃ C > 0,
    ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L : ℕ) (u : P) (tr : P → ℕ → P → Prop)
    (Θ : P → P → P → ℝ) (N Af Ag : ℝ) (f g : P → P → ℂ),
    (∀ w ∈ W L u, Sys F m b cd w (L + 1) (tr w)) →
    (∀ w1 ∈ W L u, ∀ w2 ∈ W L u, KH F m b (Θ w1 w2) C1 ∧ Sup F (Θ w1 w2) w1 (L + 1) (tr w1) ∧
      Sup F (Θ w1 w2) w2 (L + 1) (tr w2)) → 0 ≤ N →
    (∀ w1 ∈ W L u, ∀ w2 ∈ W L u, ∀ f g, ‖B (Θ w1 w2) F m f g‖ ≤ N * nn F m f * nn F m g) →
    0 ≤ Af → 0 ≤ Ag → (∀ w ∈ W L u, nn F m (f w) ≤ Af) → (∀ w ∈ W L u, nn F m (g w) ≤ Ag) →
    ‖∑ w1 ∈ W L u, ∑ w2 ∈ W L u, B (Θ w1 w2) F m (f w1) (g w2)‖
      ≤ (C + ε * N) * ((W L u).card : ℝ) ^ 2 * Af * Ag := by
  obtain ⟨Cg, hCg, h⟩ := expo_avg cd hcd
  obtain ⟨m0, h⟩ := h (ε / (2 * (1 + Cg))) (by positivity)
  obtain ⟨C', hC', hd⟩ := det cd C1 hcd hC1 m0
  obtain ⟨δ, hδ, hδ1, h⟩ := h (ε / (4 * C' * Cg)) (by positivity)
  obtain ⟨C, hC, hd⟩ := hd δ hδ hδ1
  refine ⟨C * Cg ^ 2, by positivity, ?_⟩
  intro F m b L u tr Θ N Af Ag f g hS hK hN hB hAf hAg hf hg
  have hF := fun w hw => h F m b L u w (tr w) (f w) Af (hS w hw) (hf w hw)
  have hG := fun w hw => h F m b L u w (tr w) (g w) Ag (hS w hw) (hg w hw)
  have key := expo_sum (W L u) (fun w1 w2 => B (Θ w1 w2) F m (f w1) (g w2))
    (fun w1 w2 => √(expo_S F m b L m0 δ w1 w2 (tr w2) (g w2)))
    (fun w1 w2 => nn F m (expo_fb F m b L m0 w1 w2 (tr w2) (g w2)))
    (fun w1 w2 => √(expo_S F m b L m0 δ w2 w1 (tr w1) (f w1)))
    (fun w1 w2 => nn F m (expo_fb F m b L m0 w2 w1 (tr w1) (f w1)))
    (C * Cg ^ 2 * Af * Ag) (C' * N * Cg * Af) (N * Cg * Af) (C' * N * Cg * Ag) (N * Ag)
    _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) ?_
    (fun w hw => (hG w hw).2.2) (fun w hw => (hG w hw).2.1)
    (fun w hw => (hF w hw).2.2) (fun w hw => (hF w hw).2.1)
  · refine key.trans (le_of_eq ?_)
    field_simp
    ring
  · intro w1 h1 w2 h2
    obtain ⟨a1, a2, a3⟩ := hK w1 h1 w2 h2
    obtain ⟨f1, f2, f3⟩ := (hF w1 h1).1 w2
    obtain ⟨g1, g2, g3⟩ := (hG w2 h2).1 w1
    have d := hd F m b (Θ w1 w2) (L + 1) w1 w2 (tr w1) (tr w2) N (hS w1 h1) (hS w2 h2) a1 a2 a3 hN
      (hB w1 h1 w2 h2) _ _ g2 f2
    rw [expo_S_one, expo_S_two] at d
    exact expo_pair hN hC hC' hCg hAf (hB w1 h1 w2 h2) (hg w2 h2) f1 g1 g3 f3 d

end

/-! ### Transit squares -/

section

private theorem tb1_q_mono {w x y : P} {k j : ℕ} (h : q w k x = q w k y) (hkj : k ≤ j) :
    q w j x = q w j y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkj
  simp only [q, Prod.mk.injEq] at h ⊢
  have h2 : (0 : ℤ) ≤ 2 ^ k := by positivity
  rw [pow_add, ← Int.ediv_ediv_of_nonneg h2, ← Int.ediv_ediv_of_nonneg h2,
    ← Int.ediv_ediv_of_nonneg h2, ← Int.ediv_ediv_of_nonneg h2, h.1, h.2]
  exact ⟨rfl, rfl⟩

private theorem tb1_norm_sum_le {F : Finset P} {m : P → ℝ} {b : P → ℂ} (hm : ∀ x, 0 ≤ m x)
    (hb : ∀ x, ‖b x‖ ≤ 1) : ‖∑ x ∈ F, b x * m x‖ ≤ ∑ x ∈ F, m x := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm x)]
  exact mul_le_of_le_one_left (hm x) (hb x)

open scoped Classical in
/-- the squares of maximal level satisfying `fl` carry little of the complex measure -/
private theorem tb1_stop {c0 : ℝ} (hc0 : 0 < c0) {F : Finset P} {m : P → ℝ} {b : P → ℂ} {N : ℕ}
    {w : P} (hm : ∀ x, 0 ≤ m x) (fl : ℕ → P → Prop) (H : Finset (ℕ × P)) (e : ℝ)
    (hH : ∑ h ∈ H, ‖∑ x ∈ F with q w h.1 x = h.2, b x * m x‖ ≤ e)
    (hfl : ∀ j a, fl j a → (j, a) ∈ H ∨
      ‖∑ x ∈ F with q w j x = a, b x * m x‖ ≤ c0 * ∑ x ∈ F with q w j x = a, m x) :
    ‖∑ x ∈ F with ∃ j ≤ N, fl j (q w j x), b x * m x‖ ≤ e + c0 * ∑ x ∈ F, m x := by
  set T : Finset P := {x ∈ F | ∃ j ≤ N, fl j (q w j x)} with hT
  let J : P → ℕ := fun x => Nat.findGreatest (fun j => fl j (q w j x)) N
  let p : P → ℕ × P := fun x => (J x, q w (J x) x)
  have hJ : ∀ x ∈ T, fl (J x) (q w (J x) x) := by
    intro x hx
    obtain ⟨j, hj, h⟩ := (Finset.mem_filter.1 hx).2
    exact Nat.findGreatest_spec (P := fun j => fl j (q w j x)) hj h
  have hfib : ∀ h ∈ T.image p, {x ∈ T | p x = h} = {x ∈ F | q w h.1 x = h.2} := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hh
    ext y
    simp only [Finset.mem_filter, p, Prod.mk.injEq]
    constructor
    · rintro ⟨hy, h1, h2⟩
      refine ⟨(Finset.mem_filter.1 hy).1, ?_⟩
      rw [← h2, h1]
    · rintro ⟨hy, h1⟩
      have hle : J x ≤ N := Nat.findGreatest_le _
      have hyT : y ∈ T := by
        refine Finset.mem_filter.2 ⟨hy, J x, hle, ?_⟩
        rw [h1]
        exact hJ x hx
      have h2 : J y = J x := by
        apply le_antisymm
        · by_contra hlt
          push Not at hlt
          have h3 : q w (J y) y = q w (J y) x := tb1_q_mono h1 hlt.le
          have h4 := hJ y hyT
          rw [h3] at h4
          have : J y ≤ J x := Nat.le_findGreatest (P := fun j => fl j (q w j x))
            (Nat.findGreatest_le _) h4
          omega
        · refine Nat.le_findGreatest (P := fun j => fl j (q w j y)) hle ?_
          rw [h1]
          exact hJ x hx
      exact ⟨hyT, h2, by rw [h2, h1]⟩
  have hmap : ∀ x ∈ T, p x ∈ T.image p := fun x hx => Finset.mem_image_of_mem p hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have key : ∀ h ∈ T.image p, ‖∑ x ∈ T with p x = h, b x * m x‖ ≤
      (if h ∈ H then ‖∑ x ∈ F with q w h.1 x = h.2, b x * m x‖ else 0) +
        c0 * ∑ x ∈ T with p x = h, m x := by
    intro h hh
    rw [hfib h hh]
    have h0 : 0 ≤ ∑ x ∈ F with q w h.1 x = h.2, m x := Finset.sum_nonneg fun x _ => hm x
    by_cases hhH : h ∈ H
    · rw [ite_eq_left hhH]
      have := mul_nonneg hc0.le h0
      linarith
    · rw [ite_eq_right hhH, zero_add]
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hh
      exact (hfl _ _ (hJ x hx)).resolve_left hhH
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmap]
  refine add_le_add (le_trans ?_ hH) (mul_le_mul_of_nonneg_left ?_ hc0.le)
  · rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
    intro h hh
    exact (Finset.mem_filter.1 hh).2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hm x

open scoped Classical in
/-- transit squares and the good set for one lattice -/
private theorem tb1_core {c0 : ℝ} (hc0 : 0 < c0) {F : Finset P} {m : P → ℝ}
    {b : P → ℂ} {L : ℕ} {G0 : P → Prop} {w : P} (hF : F.Nonempty) (hm : ∀ x, 0 ≤ m x)
    (hmF : ∀ x ∈ F, 0 < m x) (hb : ∀ x, ‖b x‖ ≤ 1)
    (htop : ∀ x ∈ F, ∀ y ∈ F, q w (L + 1) x = q w (L + 1) y)
    (hacc : c0 * ∑ x ∈ F, m x ≤ ‖∑ x ∈ F, b x * m x‖) (H : Finset (ℕ × P))
    (hH : ∑ h ∈ H, ‖∑ x ∈ F with q w h.1 x = h.2, b x * m x‖ ≤ c0 / 8 * ∑ x ∈ F, m x)
    (hG : ms F m (fun x => ¬ G0 x ∧ ∀ h ∈ H, q w h.1 x ≠ h.2) ≤ c0 / 8 * ∑ x ∈ F, m x) :
    ∃ (tr : ℕ → P → Prop) (Gd : Finset P), Gd ⊆ F ∧ (∀ x ∈ Gd, G0 x) ∧ (∀ x ∈ Gd, ∀ k, tr k x) ∧
      Sys F m b (c0 / 8) w (L + 1) tr ∧ c0 / 2 * ∑ x ∈ F, m x ≤ ∑ x ∈ Gd, m x := by
  set M := ∑ x ∈ F, m x with hM
  have hMpos : 0 < M := Finset.sum_pos hmF hF
  have hcM : 0 < c0 * M := mul_pos hc0 hMpos
  -- squares of level `≥ L+1` meeting `F` contain `F`
  have hbig : ∀ j, L + 1 ≤ j → ∀ x ∈ F, {y ∈ F | q w j y = q w j x} = F := by
    intro j hj x hx
    exact Finset.filter_true_of_mem fun y hy => tb1_q_mono (htop y hy x hx) hj
  have hbigH : ∀ j, L + 1 ≤ j → ∀ x ∈ F, (j, q w j x) ∉ H := by
    intro j hj x hx hmem
    have h1 := Finset.single_le_sum
      (f := fun h : ℕ × P => ‖∑ x ∈ F with q w h.1 x = h.2, b x * m x‖)
      (fun _ _ => norm_nonneg _) hmem
    simp only [hbig j hj x hx] at h1
    linarith
  let fl : ℕ → P → Prop := fun j a => (j, a) ∈ H ∨
    ‖∑ x ∈ F with q w j x = a, b x * m x‖ < c0 / 8 * ∑ x ∈ F with q w j x = a, m x
  let tr : ℕ → P → Prop := fun k x => ∀ j, k ≤ j → j ≤ L + 1 → ¬ fl j (q w j x)
  set T : Finset P := {x ∈ F | ∃ j ≤ L + 1, fl j (q w j x)} with hT
  set U : Finset P := {x ∈ F | ¬ ∃ j ≤ L + 1, fl j (q w j x)} with hU
  have hstop : ‖∑ x ∈ T, b x * (m x : ℂ)‖ ≤ c0 / 8 * M + c0 / 8 * M := by
    have h := tb1_stop (N := L + 1) (w := w) (by positivity : 0 < c0 / 8) hm fl H _ hH
      (fun j a h => h.imp id le_of_lt)
    convert h
  have hsplit : ∑ x ∈ T, b x * m x + ∑ x ∈ U, b x * m x = ∑ x ∈ F, b x * m x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hUm : c0 * M - (c0 / 8 * M + c0 / 8 * M) ≤ ∑ x ∈ U, m x := by
    have h1 : ‖∑ x ∈ U, b x * (m x : ℂ)‖ ≤ ∑ x ∈ U, m x := tb1_norm_sum_le hm hb
    have h2 := norm_add_le (∑ x ∈ T, b x * (m x : ℂ)) (∑ x ∈ U, b x * m x)
    rw [hsplit] at h2
    linarith
  have hUspl : ∑ x ∈ U with G0 x, m x + ∑ x ∈ U with ¬ G0 x, m x = ∑ x ∈ U, m x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hUbad : ∑ x ∈ U with ¬ G0 x, m x ≤ c0 / 8 * M := by
    refine le_trans ?_ hG
    unfold ms
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hm x
    intro x hx
    obtain ⟨hxU, hxG⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxF, hxn⟩ := Finset.mem_filter.1 hxU
    simp only [Finset.mem_filter]
    refine ⟨hxF, hxG, ?_⟩
    rintro ⟨j, a⟩ hh hqa
    simp only at hqa
    subst hqa
    rcases le_total j (L + 1) with hj | hj
    · exact hxn ⟨j, hj, Or.inl hh⟩
    · exact hbigH j hj x hxF hh
  refine ⟨tr, {x ∈ U | G0 x}, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · intro x hx
    exact (Finset.mem_filter.1 hx).2
  · intro x hx k j _ hj hf
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2 ⟨j, hj, hf⟩
  · refine ⟨hF, hmF, hb, htop, ?_, ?_, ?_, ?_⟩
    · intro x hx j hj hj' hf
      rcases hf with hf | hf
      · exact hbigH j hj x hx hf
      · rw [hbig j hj x hx] at hf
        linarith
    · intro k x h j hj hj'
      exact h j (by omega) hj'
    · intro k x y hxy
      have h1 : ∀ j, k ≤ j → q w j x = q w j y := fun j hj => tb1_q_mono hxy hj
      constructor
      · intro h j hj hj'
        rw [← h1 j hj]
        exact h j hj hj'
      · intro h j hj hj'
        rw [h1 j hj]
        exact h j hj hj'
    · intro k hk x _ h
      have h1 := h k le_rfl hk
      have h2 := not_lt.1 (not_or.1 h1).2
      unfold cm ms ci
      convert h2
  · linarith

/-- distance to the good set -/
private theorem tb1_phi {Gd : Finset P} (hne : Gd.Nonempty) : ∃ Φ : P → ℝ, Lip Φ ∧
    (∀ x, ∃ y ∈ Gd, dst x y ≤ Φ x) ∧ ∀ x ∈ Gd, Φ x ≤ 1 := by
  refine ⟨fun x => max 1 (Gd.inf' hne (dst x)), ⟨fun x => le_max_left _ _, ?_⟩, ?_, ?_⟩
  · intro x y
    have h0 : 0 ≤ dst x y := norm_nonneg _
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_eq_inf' hne (dst y)
    refine max_le ?_ ?_
    · have := le_max_left 1 (Gd.inf' hne (dst y))
      linarith
    · have h1 : Gd.inf' hne (dst x) ≤ dst x z := Finset.inf'_le _ hz
      have h2 := dst_tri x y z
      have h3 := le_max_right 1 (Gd.inf' hne (dst y))
      rw [hz'] at h3
      change _ ≤ max 1 (Gd.inf' hne (dst y)) + dst x y
      rw [hz']
      linarith
  · intro x
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_eq_inf' hne (dst x)
    exact ⟨z, hz, hz' ▸ le_max_right _ _⟩
  · intro x hx
    refine max_le le_rfl ?_
    have h1 : Gd.inf' hne (dst x) ≤ dst x x := Finset.inf'_le _ hx
    rw [dst_self] at h1
    linarith

private theorem tb1_bm_le {F : Finset P} {m : P → ℝ} (hm : ∀ x, 0 ≤ m x) {x x' : P} {r : ℝ}
    (h : dst x x' ≤ r) : bm F m x r ≤ bm F m x' (2 * r) := by
  unfold bm ms
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hm x
  intro y hy
  obtain ⟨hyF, hy1⟩ := Finset.mem_filter.1 hy
  refine Finset.mem_filter.2 ⟨hyF, ?_⟩
  have h1 := dst_tri x' x y
  rw [dst_comm x' x] at h1
  linarith

open scoped Classical in
/-- transit squares and suppression functions attached to each lattice -/
private theorem lat_data (c0 C1 : ℝ) (hc0 : 0 < c0) (_hc1 : c0 ≤ 1) (hC1 : 1 ≤ C1) : ∃ C2 ≥ 1,
    ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L : ℕ) (u : P) (G0 : P → Prop), F.Nonempty →
    (∀ x, 0 ≤ m x) → (∀ x ∈ F, 0 < m x) → (∀ x, ‖b x‖ ≤ 1) →
    (∀ x ∈ F, u.1 ≤ x.1 ∧ x.1 < u.1 + 2 ^ L ∧ u.2 ≤ x.2 ∧ x.2 < u.2 + 2 ^ L) →
    c0 * ∑ x ∈ F, m x ≤ ‖∑ x ∈ F, b x * m x‖ →
    (∀ x ∈ F, G0 x → ∀ r, 1 ≤ r → bm F m x r ≤ C1 * r ∧
      ‖op (cst r) F (fun y => b y * m y) x‖ ≤ C1) →
    (∀ w : P, ∃ H : Finset (ℕ × P), ∑ h ∈ H, ‖∑ x ∈ F with q w h.1 x = h.2, b x * m x‖
        ≤ c0 / 8 * ∑ x ∈ F, m x ∧
      ms F m (fun x => ¬ G0 x ∧ ∀ h ∈ H, q w h.1 x ≠ h.2) ≤ c0 / 8 * ∑ x ∈ F, m x) →
    ∃ (tr : P → ℕ → P → Prop) (Φ : P → P → ℝ), ∀ w ∈ W L u,
      Sys F m b (c0 / 8) w (L + 1) (tr w) ∧ Lip (Φ w) ∧
      (∀ Θ, Lip Θ → (∀ x, Φ w x ≤ Θ x) → KH F m b Θ C2 ∧ Sup F Θ w (L + 1) (tr w)) ∧
      c0 / 2 * ∑ x ∈ F, m x ≤ ms F m (fun x => Φ w x ≤ 1 ∧ G0 x) := by
  obtain ⟨C, hC, hop⟩ := op_supp
  have hCC : 0 < C * C1 := by positivity
  refine ⟨C * C1 + 2 * C1, by linarith, ?_⟩
  intro F m b L u G0 hF hm hmF hb hbox hacc hgood hH
  have main : ∀ w, ∃ (tr : ℕ → P → Prop) (Φ : P → ℝ), w ∈ W L u →
      Sys F m b (c0 / 8) w (L + 1) tr ∧ Lip Φ ∧
      (∀ Θ, Lip Θ → (∀ x, Φ x ≤ Θ x) →
        KH F m b Θ (C * C1 + 2 * C1) ∧ Sup F Θ w (L + 1) tr) ∧
      c0 / 2 * ∑ x ∈ F, m x ≤ ms F m (fun x => Φ x ≤ 1 ∧ G0 x) := by
    intro w
    by_cases hw : w ∈ W L u
    swap
    · exact ⟨fun _ _ => True, fun _ => 1, fun h => absurd h hw⟩
    obtain ⟨H, hH1, hH2⟩ := hH w
    obtain ⟨tr, Gd, hGF, hG0, hGtr, hSys, hGm⟩ := tb1_core hc0 hF hm hmF hb
      (fun x hx y hy => W_top hw (hbox x hx) (hbox y hy)) hacc H hH1 hH2
    have hne : Gd.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hGm
      have := mul_pos hc0 (Finset.sum_pos hmF hF)
      linarith
    obtain ⟨Φ, hΦ, hnear, hone⟩ := tb1_phi hne
    refine ⟨tr, Φ, fun _ => ⟨hSys, hΦ, ?_, ?_⟩⟩
    · intro Θ hΘ hle
      refine ⟨⟨hΘ, ?_, ?_⟩, ?_⟩
      · intro x _ r hr
        obtain ⟨x', hx', hd⟩ := hnear x
        have hd' : dst x x' ≤ r := hd.trans ((hle x).trans hr)
        have hr1 : 1 ≤ r := (hΘ.1 x).trans hr
        have h1 := (hgood x' (hGF hx') (hG0 x' hx') (2 * r) (by linarith)).1
        have h2 := tb1_bm_le (F := F) hm hd'
        have h3 : 0 ≤ C * C1 * r := by positivity
        linarith
      · intro x _
        obtain ⟨x', hx', hd⟩ := hnear x
        have h1 := hgood x' (hGF hx') (hG0 x' hx')
        have h2 := hop C1 hC1 F m b Θ x x' hm hb hΘ (hd.trans (hle x))
          (fun r hr => (h1 r hr).1) (fun r hr => (h1 r hr).2)
        linarith
      · intro k _ x _ ρ hntr hin
        obtain ⟨x', hx', hd⟩ := hnear x
        by_contra hlt
        push Not at hlt
        have h1 := hin x' (hGF hx') (hd.trans ((hle x).trans hlt.le))
        exact hntr ((hSys.trcube k x' x h1).1 (hGtr x' hx' k))
    · refine hGm.trans ?_
      unfold ms
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hm x
      intro x hx
      simp only [Finset.mem_filter]
      exact ⟨hGF hx, hone x hx, hG0 x hx⟩
  choose tr Φ h using main
  exact ⟨tr, Φ, h⟩

end

/-! ### Removing the dependence on the lattice -/

section

private lemma tb2_antisymm (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (f g : P → ℂ) :
    B Θ F m f g = -B Θ F m g f := by
  unfold B
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ker_antisymm Θ x y]
  ring

private lemma tb2_sum_left (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (s : Finset P)
    (f : P → P → ℂ) (g : P → ℂ) :
    ∑ w ∈ s, B Θ F m (f w) g = B Θ F m (fun x => ∑ w ∈ s, f w x) g := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]

private lemma tb2_sum_right (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (s : Finset P)
    (f : P → ℂ) (g : P → P → ℂ) :
    ∑ w ∈ s, B Θ F m f (g w) = B Θ F m f (fun x => ∑ w ∈ s, g w x) := by
  rw [tb2_antisymm, ← tb2_sum_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun w _ => tb2_antisymm _ _ _ _ _

private lemma tb2_smul (Θ : P → ℝ) (F : Finset P) (m : P → ℝ) (a : ℂ) (f g : P → ℂ) :
    B Θ F m (fun x => a * f x) (fun x => a * g x) = a ^ 2 * B Θ F m f g := by
  unfold B
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma tb2_nn_nonneg (F : Finset P) (m : P → ℝ) (f : P → ℂ) : 0 ≤ nn F m f :=
  Real.sqrt_nonneg _

private lemma tb2_nn_sq (F : Finset P) (m : P → ℝ) (hm : ∀ x, 0 ≤ m x) (f : P → ℂ) :
    nn F m f ^ 2 = ∑ x ∈ F, ‖f x‖ ^ 2 * m x :=
  Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hm x))

private lemma tb2_ms_le (F : Finset P) (m : P → ℝ) (hm : ∀ x, 0 ≤ m x) (A : P → Prop) :
    ms F m A ≤ ∑ x ∈ F, m x := by
  classical
  unfold ms
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hm x

private lemma tb2_cs (F : Finset P) (m : P → ℝ) (hm : ∀ x, 0 ≤ m x) (g : P → ℂ) (a : P → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (h : ∑ x ∈ F, a x ^ 2 * m x ≤ A ^ 2) :
    ∑ x ∈ F, ‖g x‖ * a x * m x ≤ A * nn F m g := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt F (fun x => ‖g x‖ * √(m x)) (fun x => a x * √(m x))
  have h2 : ∀ x, (‖g x‖ * √(m x)) * (a x * √(m x)) = ‖g x‖ * a x * m x := fun x => by
    have := Real.mul_self_sqrt (hm x)
    calc _ = ‖g x‖ * a x * (√(m x) * √(m x)) := by ring
      _ = _ := by rw [this]
  have h3 : ∀ x, (‖g x‖ * √(m x)) ^ 2 = ‖g x‖ ^ 2 * m x := fun x => by
    rw [mul_pow, Real.sq_sqrt (hm x)]
  have h4 : ∀ x, (a x * √(m x)) ^ 2 = a x ^ 2 * m x := fun x => by
    rw [mul_pow, Real.sq_sqrt (hm x)]
  simp only [h2, h3, h4] at h1
  refine h1.trans ?_
  rw [mul_comm A]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨hA, h⟩

private lemma tb2_triv (Θ : P → ℝ) (hΘ : Lip Θ) (F : Finset P) (m : P → ℝ) (hm : ∀ x, 0 ≤ m x)
    (f g : P → ℂ) : ‖B Θ F m f g‖ ≤ 2 * (∑ x ∈ F, m x) * nn F m f * nn F m g := by
  have hM : 0 ≤ ∑ x ∈ F, m x := Finset.sum_nonneg fun x _ => hm x
  have hl : ∀ h : P → ℂ, ∑ x ∈ F, ‖h x‖ * m x ≤ √(∑ x ∈ F, m x) * nn F m h := fun h => by
    have := tb2_cs F m hm h (fun _ => 1) (√(∑ x ∈ F, m x)) (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt hM]; simp)
    simpa using this
  have hK : ∀ x y, ‖K Θ x y‖ ≤ 2 := fun x y => by
    refine (ker_size hΘ x y).trans ?_
    have h1 := hΘ.1 x
    have h2 : 0 ≤ dst x y := norm_nonneg _
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1 : ‖B Θ F m f g‖ ≤ 2 * ((∑ y ∈ F, ‖f y‖ * m y) * ∑ x ∈ F, ‖g x‖ * m x) := by
    unfold B
    rw [mul_comm (∑ y ∈ F, ‖f y‖ * m y), Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm _)]
    calc ‖K Θ x y‖ * ‖f y‖ * ‖g x‖ * m x * m y = ‖K Θ x y‖ * (‖g x‖ * m x * (‖f y‖ * m y)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK x y) (mul_nonneg
          (mul_nonneg (norm_nonneg _) (hm _)) (mul_nonneg (norm_nonneg _) (hm _)))
  refine h1.trans ?_
  have h2 := mul_le_mul (hl f) (hl g)
    (Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (hm x))
    (mul_nonneg (Real.sqrt_nonneg _) (tb2_nn_nonneg F m f))
  have h3 := Real.mul_self_sqrt hM
  calc _ ≤ 2 * (√(∑ x ∈ F, m x) * nn F m f * (√(∑ x ∈ F, m x) * nn F m g)) := by linarith
    _ = 2 * (√(∑ x ∈ F, m x) * √(∑ x ∈ F, m x)) * nn F m f * nn F m g := by ring
    _ = _ := by rw [h3]

/-- changing the suppression away from the support of `g` -/
private lemma tb2_err : ∃ E > 0, ∀ C1 : ℝ, 1 ≤ C1 → ∀ (Θ Θ' : P → ℝ) (F : Finset P) (m : P → ℝ)
    (f g : P → ℂ), Lip Θ → Lip Θ' → (∀ x, 0 ≤ m x) →
    (∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C1 * r) → (∀ x, g x ≠ 0 → Θ x = Θ' x) →
    ‖B Θ F m f g - B Θ' F m f g‖ ≤ E * C1 * nn F m f * nn F m g := by
  obtain ⟨Ck, hCk, hk⟩ := ker_cmp
  obtain ⟨Cp, hCp, hp⟩ := pois_l2
  refine ⟨Ck * Cp, mul_pos hCk hCp, fun C1 hC1 Θ Θ' F m f g hΘ hΘ' hm hgr hg => ?_⟩
  set a : P → ℝ := fun x => ∑ y ∈ F, Θ x / (dst x y + Θ x) ^ 2 * ‖f y‖ * m y with ha
  have h1 : ‖B Θ F m f g - B Θ' F m f g‖ ≤ Ck * ∑ x ∈ F, ‖g x‖ * a x * m x := by
    unfold B
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.sum_sub_distrib, ha]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    by_cases hx : g x = 0
    · simp [hx]
    have h2 := hk Θ Θ' hΘ hΘ' x y (hg x hx)
    have h3 : K Θ x y * f y * g x * m x * m y - K Θ' x y * f y * g x * m x * m y
        = (K Θ x y - K Θ' x y) * (f y * g x * m x * m y) := by ring
    rw [h3, norm_mul]
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm _)]
    ring
  have h2 := hp C1 hC1 F m Θ f hm hΘ hgr
  have h0 : 0 ≤ Cp * C1 * nn F m f :=
    mul_nonneg (mul_nonneg hCp.le (by linarith)) (tb2_nn_nonneg F m f)
  have h3 := tb2_cs F m hm g a (Cp * C1 * nn F m f) h0 (by rw [mul_pow]; exact h2)
  calc _ ≤ Ck * (Cp * C1 * nn F m f * nn F m g) := h1.trans (mul_le_mul_of_nonneg_left h3 hCk.le)
    _ = _ := by ring

open scoped Classical in
/-- pointwise quantile of a finite family -/
private lemma tb2_quant (s : Finset P) (Φ : P → P → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hs : κ ≤ (s.card : ℝ)) : ∃ Ψ : P → ℝ,
    (∀ x, κ ≤ (({w ∈ s | Φ w x ≤ Ψ x}.card : ℕ) : ℝ)) ∧
    ∀ x t, κ ≤ (({w ∈ s | Φ w x ≤ t}.card : ℕ) : ℝ) → Ψ x ≤ t := by
  have key : ∀ x, ∃ a : ℝ, κ ≤ (({w ∈ s | Φ w x ≤ a}.card : ℕ) : ℝ) ∧
      ∀ t, κ ≤ (({w ∈ s | Φ w x ≤ t}.card : ℕ) : ℝ) → a ≤ t := by
    intro x
    have hred : ∀ t, κ ≤ (({w ∈ s | Φ w x ≤ t}.card : ℕ) : ℝ) → ∃ v ∈ s, Φ v x ≤ t ∧
        κ ≤ (({w ∈ s | Φ w x ≤ Φ v x}.card : ℕ) : ℝ) := by
      intro t ht
      have hne : ({w ∈ s | Φ w x ≤ t} : Finset P).Nonempty := by
        rw [← Finset.card_pos]
        exact_mod_cast hκ.trans_le ht
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ (fun w => Φ w x) hne
      rw [Finset.mem_filter] at hv
      refine ⟨v, hv.1, hv.2, ht.trans ?_⟩
      refine Nat.cast_le.mpr (Finset.card_le_card fun w hw => ?_)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hmax w hw⟩
    have hsne : s.Nonempty := by
      rw [← Finset.card_pos]
      exact_mod_cast hκ.trans_le hs
    obtain ⟨v0, _, hv0⟩ := Finset.exists_max_image s (fun w => Φ w x) hsne
    obtain ⟨v1, hv1, _, hv1'⟩ := hred (Φ v0 x) (by rwa [Finset.filter_true_of_mem hv0])
    have hne : ({v ∈ s | κ ≤ (({w ∈ s | Φ w x ≤ Φ v x}.card : ℕ) : ℝ)} : Finset P).Nonempty :=
      ⟨v1, Finset.mem_filter.mpr ⟨hv1, hv1'⟩⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ (fun w => Φ w x) hne
    refine ⟨Φ v x, (Finset.mem_filter.mp hv).2, fun t ht => ?_⟩
    obtain ⟨v', h1, h2, h3⟩ := hred t ht
    exact (hmin v' (Finset.mem_filter.mpr ⟨h1, h3⟩)).trans h2
  choose Ψ h1 h2 using key
  exact ⟨Ψ, h1, h2⟩

open scoped Classical in
private lemma tb2_quant_lip (s : Finset P) (Φ : P → P → ℝ) (κ : ℝ) (hκ : 0 < κ) (Ψ : P → ℝ)
    (h1 : ∀ x, κ ≤ (({w ∈ s | Φ w x ≤ Ψ x}.card : ℕ) : ℝ))
    (h2 : ∀ x t, κ ≤ (({w ∈ s | Φ w x ≤ t}.card : ℕ) : ℝ) → Ψ x ≤ t)
    (hΦ : ∀ w ∈ s, Lip (Φ w)) : (∀ x, ∃ w ∈ s, Φ w x ≤ Ψ x) ∧ Lip Ψ := by
  have h3 : ∀ x, ∃ w ∈ s, Φ w x ≤ Ψ x := fun x => by
    have hne : ({w ∈ s | Φ w x ≤ Ψ x} : Finset P).Nonempty := by
      rw [← Finset.card_pos]
      exact_mod_cast hκ.trans_le (h1 x)
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  refine ⟨h3, fun x => ?_, fun x y => ?_⟩
  · obtain ⟨w, hw, h⟩ := h3 x
    exact ((hΦ w hw).1 x).trans h
  · refine h2 x _ ((h1 y).trans (Nat.cast_le.mpr (Finset.card_le_card fun w hw => ?_)))
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, ((hΦ w hw.1).2 x y).trans (by linarith [hw.2])⟩

open scoped Classical in
/-- the points of the quantile set carry a large part of the mass -/
private lemma tb2_mass (s F : Finset P) (m : P → ℝ) (hm : ∀ x, 0 ≤ m x) (Φ : P → P → ℝ)
    (G0 : P → Prop) (β : ℝ) (hβ : 0 < β) (hs : 0 < (s.card : ℝ)) (Ψ : P → ℝ)
    (h2 : ∀ x t, β / 2 * s.card ≤ (({w ∈ s | Φ w x ≤ t}.card : ℕ) : ℝ) → Ψ x ≤ t)
    (h : ∀ w ∈ s, β * ∑ x ∈ F, m x ≤ ms F m (fun x => Φ w x ≤ 1 ∧ G0 x)) :
    ∑ x ∈ F, m x ≤ 2 / β * ∑ x ∈ F with Ψ x ≤ 1 ∧ G0 x, m x := by
  set n : ℝ := ((s.card : ℕ) : ℝ) with hn
  have a1 : n * (β * ∑ x ∈ F, m x) ≤ ∑ w ∈ s, ms F m (fun x => Φ w x ≤ 1 ∧ G0 x) := by
    rw [hn, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ h
  have a2 : ∑ w ∈ s, ms F m (fun x => Φ w x ≤ 1 ∧ G0 x)
      = ∑ x ∈ F, (({w ∈ s | Φ w x ≤ 1 ∧ G0 x}.card : ℕ) : ℝ) * m x := by
    unfold ms
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have a3 : ∀ x ∈ F, (({w ∈ s | Φ w x ≤ 1 ∧ G0 x}.card : ℕ) : ℝ) * m x
      ≤ n * (if Ψ x ≤ 1 ∧ G0 x then m x else 0) + β / 2 * n * m x := by
    intro x _
    have hmx := hm x
    have hb : 0 ≤ β / 2 * n * m x := by positivity
    by_cases hx : Ψ x ≤ 1 ∧ G0 x
    · rw [ite_eq_left hx]
      have : (({w ∈ s | Φ w x ≤ 1 ∧ G0 x}.card : ℕ) : ℝ) ≤ n :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have := mul_le_mul_of_nonneg_right this hmx
      linarith
    · rw [ite_eq_right hx, mul_zero, zero_add]
      refine mul_le_mul_of_nonneg_right ?_ hmx
      by_cases hg : G0 x
      · have hlt : ¬ β / 2 * n ≤ (({w ∈ s | Φ w x ≤ 1}.card : ℕ) : ℝ) :=
          fun hc => hx ⟨h2 x 1 hc, hg⟩
        simpa only [hg, and_true] using (not_le.mp hlt).le
      · simp only [hg, and_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
        positivity
  have a4 := a1.trans (a2.le.trans (Finset.sum_le_sum a3))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter] at a4
  set A := ∑ x ∈ F, m x
  set D := ∑ x ∈ F with Ψ x ≤ 1 ∧ G0 x, m x
  have a5 : n * (β * A) ≤ n * (D + β / 2 * A) := by linarith
  have a6 := le_of_mul_le_mul_left a5 hs
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
  linarith

open scoped Classical in
/-- the pieces `1_{Φ_w ≤ Ψ} f / p` -/
private def tb2_pc (s : Finset P) (Φ : P → P → ℝ) (Ψ : P → ℝ) (f : P → ℂ) (w x : P) : ℂ :=
  if Φ w x ≤ Ψ x then
    ((s.card / ({v ∈ s | Φ v x ≤ Ψ x}.card : ℕ) : ℝ) : ℂ) * f x else 0

open scoped Classical in
private lemma tb2_pc_sum (s : Finset P) (Φ : P → P → ℝ) (Ψ : P → ℝ) (f : P → ℂ) (x : P)
    (h : 0 < (({w ∈ s | Φ w x ≤ Ψ x}.card : ℕ) : ℝ)) :
    ∑ w ∈ s, tb2_pc s Φ Ψ f w x = (s.card : ℂ) * f x := by
  unfold tb2_pc
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h' : (({w ∈ s | Φ w x ≤ Ψ x}.card : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast h.ne'
  push_cast
  field_simp

open scoped Classical in
private lemma tb2_pc_nn (s : Finset P) (Φ : P → P → ℝ) (Ψ : P → ℝ) (f : P → ℂ) (w : P)
    (β : ℝ) (hβ : 0 < β) (hs : 0 < (s.card : ℝ)) (F : Finset P) (m : P → ℝ) (hm : ∀ x, 0 ≤ m x)
    (h : ∀ x, β / 2 * s.card ≤ (({w ∈ s | Φ w x ≤ Ψ x}.card : ℕ) : ℝ)) :
    nn F m (tb2_pc s Φ Ψ f w) ≤ 2 / β * nn F m f := by
  have h0 : 0 ≤ 2 / β * nn F m f := mul_nonneg (by positivity) (tb2_nn_nonneg _ _ _)
  refine Real.sqrt_le_iff.mpr ⟨h0, ?_⟩
  rw [mul_pow, tb2_nn_sq F m hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hm x)
  unfold tb2_pc
  split_ifs
  · rw [norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := h x
    have h2 : 0 < β / 2 * (s.card : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (h2.trans_le h1) hβ]
    linarith
  · rw [norm_zero]
    positivity

private lemma tb2_pc_supp (s : Finset P) (Φ : P → P → ℝ) (Ψ : P → ℝ) (f : P → ℂ) (w x : P)
    (h : tb2_pc s Φ Ψ f w x ≠ 0) : Φ w x ≤ Ψ x := by
  unfold tb2_pc at h
  by_contra hc
  exact h (ite_eq_right hc)

/-- restricting to a set on which the suppression is trivial -/
private lemma tb2_restrict (F G : Finset P) (hG : G ⊆ F) (m : P → ℝ) (Ψ : P → ℝ)
    (h : ∀ x ∈ G, Ψ x = 1) (f g : P → ℂ) :
    B (cst 1) G m f g = B Ψ F m (ind (· ∈ G) f) (ind (· ∈ G) g) := by
  unfold B
  rw [← Finset.sum_subset hG]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_subset hG]
    · refine Finset.sum_congr rfl fun y hy => ?_
      simp only [ind, ite_eq_left hx, ite_eq_left hy, K, cst, h x hx, h y hy]
    · intro y _ hy
      simp [ind, hy]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [ind, hx]

private lemma tb2_nn_ind (F G : Finset P) (hG : G ⊆ F) (m : P → ℝ) (f : P → ℂ) :
    nn F m (ind (· ∈ G) f) = nn G m f := by
  unfold nn
  congr 1
  rw [← Finset.sum_subset hG]
  · exact Finset.sum_congr rfl fun x hx => by simp only [ind, ite_eq_left hx]
  · intro x _ hx
    simp [ind, hx]

/-- the halving argument -/
private lemma tb2_halve (Q : ℝ → Prop) (C0 N0 : ℝ) (hC0 : 0 ≤ C0) (hN0 : 0 ≤ N0) (h0 : Q N0)
    (hmono : ∀ N N', N ≤ N' → Q N → Q N') (h : ∀ N, 0 ≤ N → Q N → Q (C0 + N / 2)) (k : ℕ) :
    Q (2 * C0 + N0 / 2 ^ k) := by
  induction k with
  | zero => exact hmono N0 _ (by simp; linarith) h0
  | succ k ih =>
    have h1 := h _ (by positivity) ih
    have h2 : C0 + (2 * C0 + N0 / 2 ^ k) / 2 = 2 * C0 + N0 / 2 ^ (k + 1) := by
      rw [pow_succ]
      field_simp
      ring
    rwa [h2] at h1

private lemma tb2_alg (β n N Ce D a c : ℝ) (hβ : 0 < β) :
    (Ce + β ^ 2 / 8 * N) * n ^ 2 * (2 / β * a) * (2 / β * c)
      + n * (n * (2 * D * (2 / β * a) * (2 / β * c)))
      = n ^ 2 * (((2 / β) ^ 2 * (Ce + 2 * D) + N / 2) * a * c) := by
  field_simp
  ring

/-- the self-improving step -/
private lemma tb2_step (cd C2 β : ℝ) (hcd : 0 < cd) (hC2 : 1 ≤ C2) (hβ : 0 < β) : ∃ C0 > 0,
    ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L : ℕ) (u : P)
      (tr : P → ℕ → P → Prop) (Φ : P → P → ℝ) (Ψ : P → ℝ), (∀ x, 0 ≤ m x) →
    (∀ w ∈ W L u, Sys F m b cd w (L + 1) (tr w) ∧ Lip (Φ w) ∧
      (∀ Θ, Lip Θ → (∀ x, Φ w x ≤ Θ x) → KH F m b Θ C2 ∧ Sup F Θ w (L + 1) (tr w))) →
    0 < ((W L u).card : ℝ) →
    (∀ x, ∃ w ∈ W L u, Φ w x ≤ Ψ x) →
    (∀ f, ∀ w, nn F m (tb2_pc (W L u) Φ Ψ f w) ≤ 2 / β * nn F m f) →
    (∀ f x, ∑ w ∈ W L u, tb2_pc (W L u) Φ Ψ f w x = ((W L u).card : ℂ) * f x) →
    ∀ N, 0 ≤ N → (∀ Θ, Lip Θ → (∀ x, Ψ x ≤ Θ x) → ∀ f g,
      ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) →
    ∀ Θ, Lip Θ → (∀ x, Ψ x ≤ Θ x) → ∀ f g,
      ‖B Θ F m f g‖ ≤ (C0 + N / 2) * nn F m f * nn F m g := by
  obtain ⟨E, hE, herr⟩ := tb2_err
  obtain ⟨Ce, hCe, hex⟩ := expo cd C2 hcd hC2 (β ^ 2 / 8) (by positivity)
  refine ⟨(2 / β) ^ 2 * (Ce + 2 * (E * C2)), by positivity, ?_⟩
  intro F m b L u tr Φ Ψ hm hw hn hex1 hpn hps N hN hQ Θ hΘ hΨ f g
  set s := W L u with hs
  set n : ℝ := (s.card : ℝ) with hnd
  set fw := tb2_pc s Φ Ψ f with hfw
  set gw := tb2_pc s Φ Ψ g with hgw
  have hgr : ∀ Θ, Lip Θ → (∀ x, Ψ x ≤ Θ x) → ∀ x ∈ F, ∀ r, Θ x ≤ r → bm F m x r ≤ C2 * r := by
    intro Θ hΘ hΨ x hx r hr
    obtain ⟨w, hws, hwx⟩ := hex1 x
    have h1 := ((hw w hws).2.2 _ (lip_max hΘ (hw w hws).2.1) (fun x => le_max_right _ _)).1.gr x hx
    exact h1 r (max_le hr ((hwx.trans (hΨ x)).trans hr))
  set Θ1 : P → P → ℝ := fun w2 x => max (Θ x) (Φ w2 x) with hΘ1
  set Θ2 : P → P → P → ℝ := fun w1 w2 x => max (Θ1 w2 x) (Φ w1 x) with hΘ2
  have hl1 : ∀ w2 ∈ s, Lip (Θ1 w2) := fun w2 h2 => lip_max hΘ (hw w2 h2).2.1
  have hl2 : ∀ w1 ∈ s, ∀ w2 ∈ s, Lip (Θ2 w1 w2) := fun w1 h1 w2 h2 =>
    lip_max (hl1 w2 h2) (hw w1 h1).2.1
  have hp1 : ∀ w2 x, Ψ x ≤ Θ1 w2 x := fun w2 x => (hΨ x).trans (le_max_left _ _)
  have hp2 : ∀ w1 w2 x, Ψ x ≤ Θ2 w1 w2 x := fun w1 w2 x => (hp1 w2 x).trans (le_max_left _ _)
  have hnf := tb2_nn_nonneg F m f
  have hng := tb2_nn_nonneg F m g
  have hβ' : 0 < 2 / β := by positivity
  set Af := 2 / β * nn F m f with hAf
  set Ag := 2 / β * nn F m g with hAg
  have hAf0 : 0 ≤ Af := mul_nonneg hβ'.le hnf
  have hAg0 : 0 ≤ Ag := mul_nonneg hβ'.le hng
  have hmain := hex F m b L u tr Θ2 N Af Ag fw gw (fun w h => (hw w h).1)
    (fun w1 h1 w2 h2 => ⟨((hw w1 h1).2.2 _ (hl2 w1 h1 w2 h2) (fun x => le_max_right _ _)).1,
      ((hw w1 h1).2.2 _ (hl2 w1 h1 w2 h2) (fun x => le_max_right _ _)).2,
      ((hw w2 h2).2.2 _ (hl2 w1 h1 w2 h2)
        (fun x => (le_max_right _ _).trans (le_max_left _ _))).2⟩) hN
    (fun w1 h1 w2 h2 => hQ _ (hl2 w1 h1 w2 h2) (hp2 w1 w2)) hAf0 hAg0
    (fun w _ => hpn f w) (fun w _ => hpn g w)
  have hEC : 0 ≤ E * C2 := by positivity
  have hpair : ∀ w1 ∈ s, ∀ w2 ∈ s,
      ‖B Θ F m (fw w1) (gw w2) - B (Θ2 w1 w2) F m (fw w1) (gw w2)‖ ≤ 2 * (E * C2) * Af * Ag := by
    intro w1 h1 w2 h2
    have hnn : nn F m (fw w1) * nn F m (gw w2) ≤ Af * Ag :=
      mul_le_mul (hpn f w1) (hpn g w2) (tb2_nn_nonneg _ _ _) hAf0
    have e1 := herr C2 hC2 Θ (Θ1 w2) F m (fw w1) (gw w2) hΘ (hl1 w2 h2) hm (hgr Θ hΘ hΨ)
      (fun x hx => (max_eq_left ((tb2_pc_supp _ _ _ _ _ _ hx).trans (hΨ x))).symm)
    have e2 := herr C2 hC2 (Θ1 w2) (Θ2 w1 w2) F m (gw w2) (fw w1) (hl1 w2 h2) (hl2 w1 h1 w2 h2) hm
      (hgr _ (hl1 w2 h2) (hp1 w2))
      (fun x hx => (max_eq_left ((tb2_pc_supp _ _ _ _ _ _ hx).trans (hp1 w2 x))).symm)
    have e3 : B Θ F m (fw w1) (gw w2) - B (Θ2 w1 w2) F m (fw w1) (gw w2)
        = (B Θ F m (fw w1) (gw w2) - B (Θ1 w2) F m (fw w1) (gw w2))
          - (B (Θ1 w2) F m (gw w2) (fw w1) - B (Θ2 w1 w2) F m (gw w2) (fw w1)) := by
      rw [tb2_antisymm (Θ1 w2) F m (gw w2), tb2_antisymm (Θ2 w1 w2) F m (gw w2)]
      ring
    rw [e3]
    refine (norm_sub_le _ _).trans ((add_le_add e1 e2).trans ?_)
    have := mul_le_mul_of_nonneg_left hnn hEC
    linarith
  have hsum : ∑ w1 ∈ s, ∑ w2 ∈ s, B Θ F m (fw w1) (gw w2) = (n : ℂ) ^ 2 * B Θ F m f g := by
    simp only [tb2_sum_right, tb2_sum_left]
    rw [← tb2_smul]
    congr 1
    · funext x
      rw [hfw, hps f x, hnd]
      norm_cast
    · funext x
      rw [hgw, hps g x, hnd]
      norm_cast
  have hdiff : ‖∑ w1 ∈ s, ∑ w2 ∈ s, B Θ F m (fw w1) (gw w2)
      - ∑ w1 ∈ s, ∑ w2 ∈ s, B (Θ2 w1 w2) F m (fw w1) (gw w2)‖
      ≤ n * (n * (2 * (E * C2) * Af * Ag)) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [hnd, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun w1 h1 => ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun w2 h2 => hpair w1 h1 w2 h2
  have hfin : n ^ 2 * ‖B Θ F m f g‖
      ≤ n ^ 2 * (((2 / β) ^ 2 * (Ce + 2 * (E * C2)) + N / 2) * nn F m f * nn F m g) := by
    have h1 : n ^ 2 * ‖B Θ F m f g‖ = ‖(n : ℂ) ^ 2 * B Θ F m f g‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hn.le]
    rw [h1, ← hsum]
    have h2 := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hmain hdiff)
    exact h2.trans (le_of_eq (tb2_alg β n N Ce (E * C2) _ _ hβ))
  exact le_of_mul_le_mul_left hfin (by positivity)

/-- bootstrapping: from the averaged estimate to one large good set -/
private theorem boot (cd C2 β : ℝ) (hcd : 0 < cd) (hC2 : 1 ≤ C2) (hβ : 0 < β) : ∃ C ≥ 1,
    ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L : ℕ) (u : P) (G0 : P → Prop)
      (tr : P → ℕ → P → Prop) (Φ : P → P → ℝ), F.Nonempty → (∀ x, 0 ≤ m x) →
    (∀ w ∈ W L u, Sys F m b cd w (L + 1) (tr w) ∧ Lip (Φ w) ∧
      (∀ Θ, Lip Θ → (∀ x, Φ w x ≤ Θ x) → KH F m b Θ C2 ∧ Sup F Θ w (L + 1) (tr w)) ∧
      β * ∑ x ∈ F, m x ≤ ms F m (fun x => Φ w x ≤ 1 ∧ G0 x)) →
    ∃ G ⊆ F, ∑ x ∈ F, m x ≤ C * ∑ x ∈ G, m x ∧ (∀ x ∈ G, G0 x) ∧
      ∀ f g : P → ℂ, ‖B (cst 1) G m f g‖ ≤ C * nn G m f * nn G m g := by
  classical
  obtain ⟨C0, hC0, hstep⟩ := tb2_step cd C2 β hcd hC2 hβ
  refine ⟨1 + 2 / β + 2 * C0, by have : 0 < 2 / β := by positivity
                                 linarith, ?_⟩
  intro F m b L u G0 tr Φ hF hm hw
  have hβ' : 0 < 2 / β := by positivity
  have hn : 0 < ((W L u).card : ℝ) := by
    rw [W_card]
    positivity
  have hWne : (W L u).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hn
  obtain ⟨w0, hw0⟩ := hWne
  have hM : 0 < ∑ x ∈ F, m x := Finset.sum_pos (hw w0 hw0).1.mpos hF
  have hβ1 : β ≤ 1 := by
    have h1 := (hw w0 hw0).2.2.2
    have h2 : ms F m (fun x => Φ w0 x ≤ 1 ∧ G0 x) ≤ ∑ x ∈ F, m x :=
      tb2_ms_le F m hm _
    have h3 : β * ∑ x ∈ F, m x ≤ 1 * ∑ x ∈ F, m x := by linarith
    exact le_of_mul_le_mul_right h3 hM
  have hκ : 0 < β / 2 * ((W L u).card : ℝ) := by positivity
  obtain ⟨Ψ, hq1, hq2⟩ := tb2_quant (W L u) Φ (β / 2 * (W L u).card) hκ (by
    have := mul_le_mul_of_nonneg_right hβ1 hn.le
    linarith)
  obtain ⟨hq3, hΨ⟩ := tb2_quant_lip (W L u) Φ _ hκ Ψ hq1 hq2 fun w h => (hw w h).2.1
  have hmass := tb2_mass (W L u) F m hm Φ G0 β hβ hn Ψ hq2 fun w h => (hw w h).2.2.2
  have hS := hstep F m b L u tr Φ Ψ hm (fun w h => ⟨(hw w h).1, (hw w h).2.1, (hw w h).2.2.1⟩) hn
    hq3 (fun f w => tb2_pc_nn _ Φ Ψ f w β hβ hn F m hm hq1)
    (fun f x => tb2_pc_sum _ Φ Ψ f x (hκ.trans_le (hq1 x)))
  have hhalf := tb2_halve (fun N => ∀ Θ, Lip Θ → (∀ x, Ψ x ≤ Θ x) → ∀ f g,
      ‖B Θ F m f g‖ ≤ N * nn F m f * nn F m g) C0 (2 * ∑ x ∈ F, m x) hC0.le (by positivity)
    (fun Θ hΘ _ f g => tb2_triv Θ hΘ F m hm f g)
    (fun N N' hNN h Θ hΘ hle f g => (h Θ hΘ hle f g).trans (by
      have h1 := tb2_nn_nonneg F m f
      have h2 := tb2_nn_nonneg F m g
      gcongr)) hS
  have hlim : ∀ f g, ‖B Ψ F m f g‖ ≤ 2 * C0 * nn F m f * nn F m g := by
    intro f g
    have ht : Tendsto (fun k : ℕ => (2 * C0 + (2 * ∑ x ∈ F, m x) / 2 ^ k) * nn F m f * nn F m g)
        atTop (𝓝 ((2 * C0 + 0) * nn F m f * nn F m g)) := by
      refine Tendsto.mul_const _ (Tendsto.mul_const _ (Tendsto.const_add _ ?_))
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * ∑ x ∈ F, m x)
      rw [mul_zero] at h1
      refine h1.congr fun k => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [add_zero] at ht
    exact ge_of_tendsto' ht fun k => hhalf k Ψ hΨ (fun x => le_rfl) f g
  have hG : ({x ∈ F | Ψ x ≤ 1 ∧ G0 x} : Finset P) ⊆ F := Finset.filter_subset _ _
  refine ⟨{x ∈ F | Ψ x ≤ 1 ∧ G0 x}, hG, ?_, fun x hx => (Finset.mem_filter.mp hx).2.2,
    fun f g => ?_⟩
  · refine hmass.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Finset.sum_nonneg fun x _ => hm x))
  · rw [tb2_restrict F _ hG m Ψ
      (fun x hx => le_antisymm (Finset.mem_filter.mp hx).2.1 (hΨ.1 x)) f g]
    refine (hlim _ _).trans ?_
    rw [tb2_nn_ind F _ hG, tb2_nn_ind F _ hG]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (tb2_nn_nonneg _ _ _)) (tb2_nn_nonneg _ _ _)

end

/-! ### The `T(b)` theorem -/

section

open scoped Classical in
/-- the `T(b)` theorem -/
private theorem tb (c0 C1 : ℝ) (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (hC1 : 1 ≤ C1) : ∃ C ≥ 1,
    ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (L : ℕ) (u : P) (G0 : P → Prop), F.Nonempty →
    (∀ x, 0 ≤ m x) → (∀ x ∈ F, 0 < m x) → (∀ x, ‖b x‖ ≤ 1) →
    (∀ x ∈ F, u.1 ≤ x.1 ∧ x.1 < u.1 + 2 ^ L ∧ u.2 ≤ x.2 ∧ x.2 < u.2 + 2 ^ L) →
    c0 * ∑ x ∈ F, m x ≤ ‖∑ x ∈ F, b x * m x‖ →
    (∀ x ∈ F, G0 x → ∀ r, 1 ≤ r → bm F m x r ≤ C1 * r ∧
      ‖op (cst r) F (fun y => b y * m y) x‖ ≤ C1) →
    (∀ w : P, ∃ H : Finset (ℕ × P), ∑ h ∈ H, ‖∑ x ∈ F with q w h.1 x = h.2, b x * m x‖
        ≤ c0 / 8 * ∑ x ∈ F, m x ∧
      ms F m (fun x => ¬ G0 x ∧ ∀ h ∈ H, q w h.1 x ≠ h.2) ≤ c0 / 8 * ∑ x ∈ F, m x) →
    ∃ G ⊆ F, ∑ x ∈ F, m x ≤ C * ∑ x ∈ G, m x ∧ (∀ x ∈ G, G0 x) ∧
      ∀ f g : P → ℂ, ‖B (cst 1) G m f g‖ ≤ C * nn G m f * nn G m g := by
  obtain ⟨C2, hC2, h1⟩ := lat_data c0 C1 hc0 hc1 hC1
  obtain ⟨C, hC, h2⟩ := boot (c0 / 8) C2 (c0 / 2) (by positivity) hC2 (by positivity)
  refine ⟨C, hC, ?_⟩
  intro F m b L u G0 hF hm hmF hb hbox hacc hgood hH
  obtain ⟨tr, Φ, h⟩ := h1 F m b L u G0 hF hm hmF hb hbox hacc hgood hH
  exact h2 F m b L u G0 tr Φ hF hm h

end

/-! ### The capacity of finite sets -/

section

open scoped Classical in
private theorem kap_ms_ite (F : Finset P) (σ : P → ℝ) (A : P → Prop) :
    ms F σ A = ∑ x ∈ F, if A x then σ x else 0 := by
  unfold ms; rw [Finset.sum_filter]

private theorem kap_ms_le {F G : Finset P} {σ τ : P → ℝ} {A A' : P → Prop}
    (h0 : ∀ x, 0 ≤ τ x) (hFG : F ⊆ G) (h1 : ∀ x ∈ F, σ x ≤ τ x)
    (hA : ∀ x ∈ F, A x → A' x) : ms F σ A ≤ ms G τ A' := by
  classical
  rw [kap_ms_ite, kap_ms_ite]
  refine le_trans (Finset.sum_le_sum (g := fun x => if A' x then τ x else 0) ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hFG ?_)
  · intro x hx
    by_cases h : A x
    · simp only [h, hA x hx h, ite_true]; exact h1 x hx
    · simp only [h, ite_false]; split_ifs
      · exact h0 x
      · exact le_rfl
  · intro x _ _
    split_ifs
    · exact h0 x
    · exact le_rfl

private theorem kap_ms_smul (F : Finset P) (σ : P → ℝ) (A : P → Prop) (a : ℝ) :
    ms F (fun x => a * σ x) A = a * ms F σ A := by
  unfold ms; rw [Finset.mul_sum]

private theorem kap_ms_total {F : Finset P} {σ : P → ℝ} (h0 : ∀ x, 0 ≤ σ x) (A : P → Prop) :
    ms F σ A ≤ ∑ x ∈ F, σ x := by
  classical
  unfold ms
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => h0 x

private theorem kap_l1_nonneg (Λ : Finset P) (l : P → ℂ) : 0 ≤ l1 Λ l :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem kap_restr {F H : Finset P} {σ : P → ℝ} (h : Adm H σ) (hF : F ⊆ H) :
    ∃ σ' : P → ℝ, Adm F σ' ∧ ∀ x ∈ F, σ' x = σ x := by
  classical
  obtain ⟨h0, _, h2, h3⟩ := h
  have hle : ∀ x, (if x ∈ F then σ x else 0) ≤ σ x := fun x => by
    split_ifs
    · exact le_rfl
    · exact h0 x
  refine ⟨fun x => if x ∈ F then σ x else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    dsimp only
    split_ifs
    · exact h0 x
    · exact le_rfl
  · intro x hx
    simp [hx]
  · intro x r hr
    exact (kap_ms_le h0 hF (fun x _ => hle x) fun _ _ h => h).trans (h2 x r hr)
  · intro Λ l t ht
    exact (mul_le_mul_of_nonneg_left (kap_ms_le h0 hF (fun x _ => hle x) fun _ _ h => h)
      ht.le).trans (h3 Λ l t ht)
  · intro x hx
    simp [hx]

private theorem kap_adm_mono {F G : Finset P} {σ : P → ℝ} (h : Adm F σ) (hFG : F ⊆ G) :
    Adm G σ := by
  classical
  obtain ⟨h0, h1, h2, h3⟩ := h
  have key : ∀ A : P → Prop, ms G σ A = ms F σ A := by
    intro A
    rw [kap_ms_ite, kap_ms_ite]
    refine (Finset.sum_subset hFG fun x _ hx => ?_).symm
    simp [h1 x hx]
  refine ⟨h0, fun x hx => h1 x fun h => hx (hFG h), fun x r hr => ?_, fun Λ l t ht => ?_⟩
  · unfold bm
    rw [key]
    exact h2 x r hr
  · rw [key]
    exact h3 Λ l t ht

private theorem kap_adm_zero (F : Finset P) : Adm F fun _ => 0 := by
  refine ⟨fun _ => le_rfl, fun _ _ => rfl, fun x r hr => ?_, fun Λ l t _ => ?_⟩
  · simp only [bm, ms, Finset.sum_const_zero]
    linarith
  · simp only [ms, Finset.sum_const_zero, mul_zero]
    exact kap_l1_nonneg Λ l

private theorem kap_adm_card {F : Finset P} {σ : P → ℝ} (h : Adm F σ) :
    ∑ x ∈ F, σ x ≤ F.card := by
  classical
  have : ∀ x ∈ F, σ x ≤ 1 := by
    intro x hx
    refine le_trans ?_ (h.2.2.1 x 1 le_rfl)
    unfold bm ms
    refine Finset.single_le_sum (f := σ) (fun y _ => h.1 y) ?_
    rw [Finset.mem_filter]
    exact ⟨hx, (dst_self x).le.trans zero_le_one⟩
  calc ∑ x ∈ F, σ x ≤ ∑ _x ∈ F, (1 : ℝ) := Finset.sum_le_sum this
    _ = F.card := by simp

private theorem kap_bdd (F : Finset P) : BddAbove {M | ∃ σ, Adm F σ ∧ M = ∑ x ∈ F, σ x} := by
  refine ⟨F.card, ?_⟩
  rintro M ⟨σ, h, rfl⟩
  exact kap_adm_card h
private theorem le_kap {F : Finset P} {σ : P → ℝ} (h : Adm F σ) : ∑ x ∈ F, σ x ≤ kap F :=
  le_csSup (kap_bdd F) ⟨σ, h, rfl⟩
private theorem kap_nonneg (F : Finset P) : 0 ≤ kap F := by
  have := le_kap (kap_adm_zero F)
  simpa using this
private theorem kap_le {F : Finset P} {M : ℝ} (h : ∀ σ, Adm F σ → ∑ x ∈ F, σ x ≤ M) : kap F ≤ M :=
    by
  refine csSup_le ⟨_, _, kap_adm_zero F, rfl⟩ ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact h σ hσ
private theorem kap_mono {F G : Finset P} (h : F ⊆ G) : kap F ≤ kap G := by
  refine kap_le fun σ hσ => le_trans ?_ (le_kap (kap_adm_mono hσ h))
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => hσ.1 x
private theorem kap_union (F G : Finset P) : kap (F ∪ G) ≤ kap F + kap G := by
  classical
  refine kap_le fun σ hσ => ?_
  obtain ⟨σ1, h1, e1⟩ := kap_restr hσ (Finset.subset_union_left (s₁ := F) (s₂ := G))
  obtain ⟨σ2, h2, e2⟩ := kap_restr hσ (Finset.subset_union_right (s₁ := F) (s₂ := G))
  have k1 := le_kap h1
  have k2 := le_kap h2
  rw [Finset.sum_congr rfl e1] at k1
  rw [Finset.sum_congr rfl e2] at k2
  have := Finset.sum_union_inter (s₁ := F) (s₂ := G) (f := σ)
  have h3 : 0 ≤ ∑ x ∈ F ∩ G, σ x := Finset.sum_nonneg fun x _ => hσ.1 x
  linarith

private theorem kap_K_le_one {r : ℝ} (hr : 1 ≤ r) (x y : P) : ‖K (cst r) x y‖ ≤ 1 := by
  have hd := dst_nonneg x y
  have hpos : 0 < dst x y ^ 2 + r * r := by nlinarith
  have e : ‖K (cst r) x y‖ = dst x y / (dst x y ^ 2 + r * r) := by
    unfold K cst
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rfl
  rw [e, div_le_one hpos]
  nlinarith [sq_nonneg (dst x y - 1)]

private theorem kap_op_le_l1 {r : ℝ} (hr : 1 ≤ r) (Λ : Finset P) (l : P → ℂ) (x : P) :
    ‖op (cst r) Λ l x‖ ≤ l1 Λ l := by
  unfold op l1
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (kap_K_le_one hr x y)

private theorem one_le_kap {F : Finset P} (h : F.Nonempty) : 1 ≤ kap F := by
  classical
  obtain ⟨x0, hx0⟩ := h
  have h0 : ∀ x : P, (0 : ℝ) ≤ if x = x0 then 1 else 0 := fun x => by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hs : ∑ x ∈ F, (if x = x0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq' F x0]; simp [hx0]
  have : Adm F fun x => if x = x0 then 1 else 0 := by
    refine ⟨h0, ?_, ?_, ?_⟩
    · intro x hx
      have : x ≠ x0 := fun e => hx (e ▸ hx0)
      simp [this]
    · intro x r hr
      exact (kap_ms_total h0 _).trans (hs.le.trans hr)
    · intro Λ l t ht
      by_cases hb : ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x0‖
      · obtain ⟨r, hr, hb⟩ := hb
        have h1 := kap_ms_total (F := F) h0 (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖)
        rw [hs] at h1
        calc _ ≤ t * 1 := mul_le_mul_of_nonneg_left h1 ht.le
          _ = t := mul_one t
          _ ≤ _ := hb.le.trans (kap_op_le_l1 hr Λ l x0)
      · have : ms F (fun x => if x = x0 then (1 : ℝ) else 0)
            (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) = 0 := by
          unfold ms
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_filter] at hx
          have : x ≠ x0 := fun e => hb (e ▸ hx.2)
          simp [this]
        rw [this, mul_zero]
        exact kap_l1_nonneg Λ l
  exact hs.symm.le.trans (le_kap this)

private theorem le_kap_of {F : Finset P} {σ : P → ℝ} {C : ℝ} (hC : 0 < C) (h0 : ∀ x, 0 ≤ σ x)
    (hF : ∀ x, x ∉ F → σ x = 0) (hg : ∀ x r, 1 ≤ r → bm F σ x r ≤ C * r)
    (hw : ∀ (Λ : Finset P) (l : P → ℂ) (t : ℝ), 0 < t →
      t * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) ≤ C * l1 Λ l) :
    ∑ x ∈ F, σ x ≤ C * kap F := by
  have : Adm F fun x => C⁻¹ * σ x := by
    refine ⟨fun x => mul_nonneg (inv_nonneg.2 hC.le) (h0 x), fun x hx => ?_, fun x r hr => ?_,
      fun Λ l t ht => ?_⟩
    · simp [hF x hx]
    · unfold bm
      rw [kap_ms_smul, inv_mul_le_iff₀ hC]
      exact hg x r hr
    · rw [kap_ms_smul, mul_left_comm, inv_mul_le_iff₀ hC]
      exact hw Λ l t ht
  have h := le_kap this
  rw [← Finset.mul_sum, inv_mul_le_iff₀ hC] at h
  exact h

/-- lower bound for the number of grid points in a ball -/
private theorem kap_ball_card (F : Finset P) (x : P) (r : ℝ) (hr : 1 ≤ r)
    (hF : ∀ y, dst x y ≤ r → y ∈ F) : r ^ 2 / 4 ≤ F.card := by
  classical
  set n : ℕ := ⌊r / 2⌋₊ with hn
  have hn1 : (n : ℝ) ≤ r / 2 := Nat.floor_le (by linarith)
  have hn2 : r / 2 < n + 1 := Nat.lt_floor_add_one _
  let e : ℕ × ℕ → P := fun p => (x.1 + p.1, x.2 + p.2)
  have hinj : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [e, Prod.mk.injEq, add_right_inj, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  have hsub : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).image e) ⊆ F := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := hy
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    apply hF
    refine (dst_coord _ _).2.2.trans ?_
    have ha : (a : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hp.1
    have hb : (b : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hp.2
    have e1 : (x.1 : ℝ) - ((x.1 + (a : ℤ) : ℤ) : ℝ) = -a := by push_cast; ring
    have e2 : (x.2 : ℝ) - ((x.2 + (b : ℤ) : ℤ) : ℝ) = -b := by push_cast; ring
    simp only [e]
    rw [e1, e2, abs_neg, abs_neg, Nat.abs_cast, Nat.abs_cast]
    linarith
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range] at hc
  have hc' : ((n : ℝ) + 1) * (n + 1) ≤ F.card := by exact_mod_cast hc
  nlinarith

/-- Chebyshev bound for the maximal truncations -/
private theorem kap_cheb {F : Finset P} {σ : P → ℝ} {A : ℝ} (h0 : ∀ x, 0 ≤ σ x)
    (hA : ∀ y, ∑ x ∈ F, σ x * (2 / (dst x y + 1)) ≤ A) (Λ : Finset P) (l : P → ℂ)
    (t : ℝ) :
    t * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) ≤ A * l1 Λ l := by
  classical
  have h1 : t * ms F σ (fun x => ∃ r, 1 ≤ r ∧ t < ‖op (cst r) Λ l x‖) ≤
      ∑ x ∈ F, ∑ y ∈ Λ, σ x * (2 / (dst x y + 1)) * ‖l y‖ := by
    rw [kap_ms_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn : ∀ y ∈ Λ, 0 ≤ σ x * (2 / (dst x y + 1)) * ‖l y‖ := fun y _ =>
      mul_nonneg (mul_nonneg (h0 x) (div_nonneg zero_le_two
        (add_nonneg (dst_nonneg x y) zero_le_one))) (norm_nonneg _)
    split_ifs with hb
    · obtain ⟨r, hr, hb⟩ := hb
      have h2 : ‖op (cst r) Λ l x‖ ≤ ∑ y ∈ Λ, 2 / (dst x y + 1) * ‖l y‖ := by
        unfold op
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((ker_size (lip_cst hr) x y).trans ?_) (norm_nonneg _)
        have := dst_nonneg x y
        exact div_le_div_of_nonneg_left zero_le_two (by linarith) (by unfold cst; linarith)
      calc t * σ x ≤ (∑ y ∈ Λ, 2 / (dst x y + 1) * ‖l y‖) * σ x :=
            mul_le_mul_of_nonneg_right (hb.le.trans h2) (h0 x)
        _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
    · rw [mul_zero]
      exact Finset.sum_nonneg hnn
  refine h1.trans ?_
  rw [Finset.sum_comm, l1, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hA y) (norm_nonneg _)

private theorem kap_ball : ∃ C > 0, ∀ (F : Finset P) (x : P) (r : ℝ), 1 ≤ r → (∀ y, dst x y ≤ r → y
    ∈ F) →
    r ≤ C * kap F := by
  classical
  obtain ⟨C, hC, hgrid⟩ := grid_sum
  refine ⟨8 * C, by positivity, fun F x r hr hF => ?_⟩
  have hr0 : 0 < r := by linarith
  set G : Finset P := F.filter fun y => dst x y ≤ r with hG
  have hGF : G ⊆ F := Finset.filter_subset _ _
  have hGm : ∀ y ∈ G, dst x y ≤ r := fun y hy => (Finset.mem_filter.1 hy).2
  have hcard := kap_ball_card G x r hr fun y hy => Finset.mem_filter.2 ⟨hF y hy, hy⟩
  let σ : P → ℝ := fun y => if y ∈ G then r⁻¹ else 0
  have hσG : ∀ y ∈ G, σ y = r⁻¹ := fun y hy => ite_eq_left hy
  have h0 : ∀ y, 0 ≤ σ y := fun y => by
    simp only [σ]
    split_ifs
    · exact inv_nonneg.2 hr0.le
    · exact le_rfl
  have hms : ∀ A : P → Prop, ms G σ A = r⁻¹ * (G.filter A).card := by
    intro A
    unfold ms
    rw [Finset.sum_congr rfl fun y hy => hσG y (Finset.mem_filter.1 hy).1, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have key : ∑ y ∈ G, σ y ≤ 2 * C * kap G := by
    refine le_kap_of (by positivity) h0 (fun y hy => ite_eq_right hy) ?_ ?_
    · intro x' r' hr'
      unfold bm
      rw [hms, inv_mul_le_iff₀ hr0]
      have a1 := (hgrid (G.filter fun y => dst x' y ≤ r') x x' r' hr'
        fun y hy => (Finset.mem_filter.1 hy).2).1
      have a2 := (hgrid (G.filter fun y => dst x' y ≤ r') x x r hr
        fun y hy => hGm y (Finset.mem_filter.1 hy).1).1
      rcases le_total r r' with h | h
      · have : C * r ^ 2 ≤ C * (r * r') := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          nlinarith
        have : 0 ≤ C * (r * r') := by positivity
        nlinarith
      · have : C * r' ^ 2 ≤ C * (r * r') := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          nlinarith
        have : 0 ≤ C * (r * r') := by positivity
        nlinarith
    · refine fun Λ l t _ => kap_cheb h0 (fun y => ?_) Λ l t
      have a := (hgrid G y x r hr hGm).2
      calc ∑ z ∈ G, σ z * (2 / (dst z y + 1)) = 2 * r⁻¹ * ∑ z ∈ G, 1 / (dst y z + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z hz => ?_
            rw [hσG z hz, dst_comm z y]; ring
        _ ≤ 2 * r⁻¹ * (C * r) := mul_le_mul_of_nonneg_left a (by positivity)
        _ = 2 * C := by field_simp
  have hsum : ∑ y ∈ G, σ y = r⁻¹ * G.card := by
    rw [Finset.sum_congr rfl hσG, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : r / 4 ≤ ∑ y ∈ G, σ y := by
    rw [hsum]
    calc r / 4 = r⁻¹ * (r ^ 2 / 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)
  have h4 : 2 * C * kap G ≤ 2 * C * kap F :=
    mul_le_mul_of_nonneg_left (kap_mono hGF) (by positivity)
  linarith

private theorem kap_pot3 {D : ℝ} (hD : 1 ≤ D) {F : Finset P} {σ : P → ℝ} (h : Adm F σ)
    (J : Finset (P × ℕ)) (τ : P × ℕ → ℝ) (t : ℝ) (hτ : ∀ j, 0 ≤ τ j) :
    t * ms F σ (fun z => t < ∑ j ∈ J, if dst z j.1 ≤ D * 2 ^ j.2 then τ j / 2 ^ j.2 else 0)
      ≤ D * ∑ j ∈ J, τ j := by
  classical
  have h1 : t * ms F σ
      (fun z => t < ∑ j ∈ J, if dst z j.1 ≤ D * 2 ^ j.2 then τ j / 2 ^ j.2 else 0) ≤
      ∑ z ∈ F, ∑ j ∈ J, σ z * (if dst z j.1 ≤ D * 2 ^ j.2 then τ j / 2 ^ j.2 else 0) := by
    rw [kap_ms_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hnn : 0 ≤ ∑ j ∈ J, if dst z j.1 ≤ D * 2 ^ j.2 then τ j / 2 ^ j.2 else 0 := by
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact div_nonneg (hτ j) (by positivity)
      · exact le_rfl
    rw [← Finset.mul_sum]
    split_ifs with hb
    · rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left hb.le (h.1 z)
    · rw [mul_zero]
      exact mul_nonneg (h.1 z) hnn
  refine h1.trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp : (1 : ℝ) ≤ 2 ^ j.2 := one_le_pow₀ one_le_two
  have hp0 : (0 : ℝ) < 2 ^ j.2 := by linarith
  have hb := h.2.2.1 j.1 (D * 2 ^ j.2) (by nlinarith)
  have e : ∑ z ∈ F, σ z * (if dst z j.1 ≤ D * 2 ^ j.2 then τ j / 2 ^ j.2 else 0) =
      τ j / 2 ^ j.2 * bm F σ j.1 (D * 2 ^ j.2) := by
    unfold bm
    rw [kap_ms_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [dst_comm z j.1]
    split_ifs <;> ring
  rw [e]
  calc _ ≤ τ j / 2 ^ j.2 * (D * 2 ^ j.2) :=
        mul_le_mul_of_nonneg_left hb (div_nonneg (hτ j) hp0.le)
    _ = D * τ j := by field_simp

private theorem kap_pot2 {F : Finset P} {σ : P → ℝ} (h : Adm F σ) (Λ : Finset P) (l : P → ℂ)
    (t : ℝ) (ht : 0 < t) :
    t * ms F σ (fun z => ∃ r, 1 ≤ r ∧ t * r < bm Λ (fun y => ‖l y‖) z r) ≤ 3 * l1 Λ l := by
  have h1 := weak_max F Λ σ (fun y => ‖l y‖) h.1 (fun _ => norm_nonneg _) (t / 3) (by positivity)
  have h2 : ms F σ (fun z => ∃ r, 1 ≤ r ∧ t * r < bm Λ (fun y => ‖l y‖) z r) ≤
      ms F σ (fun x => ∃ r, 1 ≤ r ∧ t / 3 * bm F σ x (3 * r) < bm Λ (fun y => ‖l y‖) x r) := by
    refine kap_ms_le h.1 subset_rfl (fun _ _ => le_rfl) ?_
    rintro z _ ⟨r, hr, hb⟩
    refine ⟨r, hr, lt_of_le_of_lt ?_ hb⟩
    have := mul_le_mul_of_nonneg_left (h.2.2.1 z (3 * r) (by linarith))
      (by positivity : 0 ≤ t / 3)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ t / 3)
  unfold l1
  linarith

private theorem kap_ms_or {F : Finset P} {σ : P → ℝ} (h0 : ∀ x, 0 ≤ σ x) (A1 A2 A3 : P → Prop)
    (h : ∀ x ∈ F, A1 x ∨ A2 x ∨ A3 x) : ∑ x ∈ F, σ x ≤ ms F σ A1 + ms F σ A2 + ms F σ A3 := by
  classical
  rw [kap_ms_ite, kap_ms_ite, kap_ms_ite, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx0 := h0 x
  have a : ∀ A : P → Prop, 0 ≤ if A x then σ x else 0 := fun A => by
    split_ifs
    · exact hx0
    · exact le_rfl
  have a1 := a A1
  have a2 := a A2
  have a3 := a A3
  rcases h x hx with h | h | h
  · rw [ite_eq_left h] at a1 ⊢; linarith
  · rw [ite_eq_left h] at a2 ⊢; linarith
  · rw [ite_eq_left h] at a3 ⊢; linarith

private theorem kap_pot (D : ℝ) (hD : 1 ≤ D) : ∃ C > 0, ∀ (F Λ : Finset P) (l : P → ℂ)
    (J : Finset (P × ℕ)) (τ : P × ℕ → ℝ) (t : ℝ), 0 < t → (∀ j, 0 ≤ τ j) →
    (∀ z ∈ F, bad Λ l J τ D t z) → t * kap F ≤ C * (l1 Λ l + ∑ j ∈ J, τ j) := by
  refine ⟨4 + D, by linarith, fun F Λ l J τ t ht hτ hbad => ?_⟩
  have hl := kap_l1_nonneg Λ l
  have hs : 0 ≤ ∑ j ∈ J, τ j := Finset.sum_nonneg fun j _ => hτ j
  rw [mul_comm, ← le_div_iff₀ ht]
  refine kap_le fun σ hσ => ?_
  rw [le_div_iff₀ ht, mul_comm]
  have h1 := hσ.2.2.2 Λ l t ht
  have h2 := kap_pot2 hσ Λ l t ht
  have h3 := kap_pot3 hD hσ J τ t hτ
  have h4 := mul_le_mul_of_nonneg_left (kap_ms_or hσ.1 _ _ _ hbad) ht.le
  have h5 : 0 ≤ D * l1 Λ l := by positivity
  rw [mul_add, mul_add] at h4
  linarith

end

/-! ### Lower bounds for the capacity -/

section

private theorem tbk_box (F : Finset P) : ∃ (L : ℕ) (u : P),
    ∀ x ∈ F, u.1 ≤ x.1 ∧ x.1 < u.1 + 2 ^ L ∧ u.2 ≤ x.2 ∧ x.2 < u.2 + 2 ^ L := by
  set N : ℕ := ∑ x ∈ F, (x.1.natAbs + x.2.natAbs) with hN
  refine ⟨2 * N + 1, (-N, -N), fun x hx => ?_⟩
  have h1 : x.1.natAbs + x.2.natAbs ≤ N :=
    Finset.single_le_sum (f := fun x : P => x.1.natAbs + x.2.natAbs) (fun _ _ => Nat.zero_le _) hx
  have h2 : 2 * N + 1 < 2 ^ (2 * N + 1) := Nat.lt_two_pow_self
  have h3 : (2 * N + 1 : ℤ) < 2 ^ (2 * N + 1) := by exact_mod_cast h2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem tbk_ms_le {F G : Finset P} {m : P → ℝ} {A A' : P → Prop} (h0 : ∀ x, 0 ≤ m x)
    (hFG : G ⊆ F) (hA : ∀ x ∈ G, A x → A' x) : ms G m A ≤ ms F m A' := by
  classical
  unfold ms
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => h0 x
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hFG hx.1, hA x hx.1 hx.2⟩

private theorem tbk_growth {F G : Finset P} {m : P → ℝ} {C1 : ℝ} (hC1 : 1 ≤ C1)
    (h0 : ∀ x, 0 ≤ m x) (hFG : G ⊆ F) (hg : ∀ x ∈ G, ∀ r, 1 ≤ r → bm F m x r ≤ C1 * r)
    (x : P) (r : ℝ) (hr : 1 ≤ r) : bm G m x r ≤ 2 * C1 * r := by
  classical
  by_cases h : ∃ x' ∈ G, dst x x' ≤ r
  · obtain ⟨x', hx', hd⟩ := h
    have h1 := hg x' hx' (2 * r) (by linarith)
    refine le_trans (tbk_ms_le h0 hFG fun y _ hy => ?_) (h1.trans (by linarith))
    have := dst_tri x' x y
    rw [dst_comm x' x] at this
    linarith
  · have : bm G m x r = 0 := by
      unfold bm ms
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.mem_filter] at hy
      exact absurd ⟨y, hy.1, hy.2⟩ h
    rw [this]
    positivity

/-- growth and `L²` boundedness on `G` give a lower bound for `kap G` -/
private theorem tbk_kap (A : ℝ) (hA : 1 ≤ A) : ∃ C ≥ 1, ∀ (G : Finset P) (m : P → ℝ),
    (∀ x, 0 ≤ m x) → (∀ x r, 1 ≤ r → bm G m x r ≤ A * r) →
    (∀ f g : P → ℂ, ‖B (cst 1) G m f g‖ ≤ A * nn G m f * nn G m g) →
    ∑ x ∈ G, m x ≤ C * kap G := by
  classical
  obtain ⟨C, hC, h⟩ := weak_type A hA
  refine ⟨C + A, by linarith, fun G m h0 hg hB => ?_⟩
  have hw := h G m h0 hg hB
  have hms : ∀ Q : P → Prop, ms G (fun x => if x ∈ G then m x else 0) Q = ms G m Q := by
    intro Q
    unfold ms
    exact Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.1 hx).1
  have key := le_kap_of (F := G) (σ := fun x => if x ∈ G then m x else 0) (C := C + A)
    (by linarith) ?_ (fun x hx => ite_eq_right hx) ?_ ?_
  · rwa [Finset.sum_congr rfl fun x hx => ite_eq_left hx] at key
  · intro x
    split_ifs
    · exact h0 x
    · exact le_rfl
  · intro x r hr
    unfold bm
    rw [hms]
    have := hg x r hr
    unfold bm at this
    nlinarith
  · intro Λ l t ht
    rw [hms]
    have hl : 0 ≤ l1 Λ l := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have := hw Λ l t ht
    have h2 : 0 ≤ A * l1 Λ l := by positivity
    linarith

private theorem tbk_nn (G : Finset P) (m : P → ℝ) (f : P → ℂ) : 0 ≤ nn G m f :=
  Real.sqrt_nonneg _

open scoped Classical in
/-- hypotheses of `tb` give a lower bound for `kap` -/
private theorem tbk (c0 C1 : ℝ) (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (hC1 : 1 ≤ C1) : ∃ C ≥ 1,
    ∀ (F : Finset P) (m : P → ℝ) (b : P → ℂ) (G0 : P → Prop), F.Nonempty →
    (∀ x, 0 ≤ m x) → (∀ x ∈ F, 0 < m x) → (∀ x, ‖b x‖ ≤ 1) →
    c0 * ∑ x ∈ F, m x ≤ ‖∑ x ∈ F, b x * m x‖ →
    (∀ x ∈ F, G0 x → ∀ r, 1 ≤ r → bm F m x r ≤ C1 * r ∧
      ‖op (cst r) F (fun y => b y * m y) x‖ ≤ C1) →
    (∀ w : P, ∃ H : Finset (ℕ × P), ∑ h ∈ H, ‖∑ x ∈ F with q w h.1 x = h.2, b x * m x‖
        ≤ c0 / 8 * ∑ x ∈ F, m x ∧
      ms F m (fun x => ¬ G0 x ∧ ∀ h ∈ H, q w h.1 x ≠ h.2) ≤ c0 / 8 * ∑ x ∈ F, m x) →
    ∑ x ∈ F, m x ≤ C * kap F := by
  obtain ⟨C0, hC0, htb⟩ := tb c0 C1 hc0 hc1 hC1
  obtain ⟨C2, hC2, hk⟩ := tbk_kap (2 * C1 + C0) (by linarith)
  refine ⟨C0 * C2, one_le_mul_of_one_le_of_one_le hC0 hC2, ?_⟩
  intro F m b G0 hne h0 hpos hb hacc hG0 hH
  obtain ⟨L, u, hbox⟩ := tbk_box F
  obtain ⟨G, hGF, hmass, hGG0, hB⟩ := htb F m b L u G0 hne h0 hpos hb hbox hacc hG0 hH
  have hgr := tbk_growth hC1 h0 hGF fun x hx r hr => (hG0 x (hGF hx) (hGG0 x hx) r hr).1
  have h1 := hk G m h0 (fun x r hr => (hgr x r hr).trans (by nlinarith)) fun f g => by
    refine (hB f g).trans ?_
    have hf := tbk_nn G m f
    have hg := tbk_nn G m g
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hf) hg
    linarith
  calc ∑ x ∈ F, m x ≤ C0 * ∑ x ∈ G, m x := hmass
    _ ≤ C0 * (C2 * kap G) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ C0 * (C2 * kap F) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kap_mono hGF) ?_) ?_ <;>
          linarith
    _ = C0 * C2 * kap F := by ring

end

/-! ### Separation of convex sets -/

section

/-- separation of a compact convex set from a sup-norm ball, dual form -/
private theorem sep {ι : Type} [Fintype ι] (A : Set (ι → ℂ)) (hc : Convex ℝ A) (hk : IsCompact A)
    (hne : A.Nonempty) (r : ℝ) (hr : 0 < r) (h : ∀ a ∈ A, r ≤ ‖a‖) :
    ∃ l : ι → ℂ, ∑ i, ‖l i‖ ≤ 1 ∧ ∀ a ∈ A, r ≤ (∑ i, l i * a i).re := by
  classical
  have _ := hk
  have hdis : Disjoint (Metric.ball (0 : ι → ℂ) r) A := by
    rw [Set.disjoint_left]
    intro a ha ha'
    rw [mem_ball_zero_iff] at ha
    exact absurd (h a ha') (not_le.mpr ha)
  obtain ⟨f, u, hf1, hf2⟩ := RCLike.geometric_hahn_banach_open (𝕜 := ℂ) (convex_ball _ _)
    Metric.isOpen_ball hc hdis
  let e : ι → ℂ := fun i => f fun j => if i = j then 1 else 0
  have hfe (v : ι → ℂ) : f v = ∑ i, e i * v i := by
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℂ) →ₗ[ℂ] ℂ) v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let N : ℝ := ∑ i, ‖e i‖
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hu : 0 < u := by
    have := hf1 0 (Metric.mem_ball_self hr)
    simpa using this
  have key : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → ρ * N ≤ u := by
    intro ρ h0 h1
    have hv := hf1 (fun i => (ρ : ℂ) * (conj (e i) / (‖e i‖ : ℂ))) (by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg h0).2 fun i => ?_) h1
      rw [norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real, Complex.norm_real, norm_norm,
        Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (div_self_le_one _))
    rw [hfe] at hv
    have h2 : ∑ i, e i * ((ρ : ℂ) * (conj (e i) / (‖e i‖ : ℂ))) = ((ρ * N : ℝ) : ℂ) := by
      push_cast [N]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : e i = 0
      · simp [hi]
      · have hn : (‖e i‖ : ℂ) ≠ 0 := by simpa using hi
        have := Complex.mul_conj' (e i)
        field_simp
        linear_combination (ρ : ℂ) * this
    rw [h2] at hv
    exact le_of_lt (by simpa using hv)
  have hrN : r * N ≤ u := by
    refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
    by_cases hx0 : x ≤ 0
    · exact hx0.trans hu.le
    push Not at hx0
    have hNp : 0 < N := by
      rcases hN0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hx; simp at hx; linarith
    have := key (x / N) (by positivity) ((div_lt_iff₀ hNp).2 hx)
    rwa [div_mul_cancel₀ _ hNp.ne'] at this
  have hNp : 0 < N := by
    rcases hN0.lt_or_eq with h | h
    · exact h
    · obtain ⟨a, ha⟩ := hne
      have h1 := hf2 a ha
      have h2 : ∀ i, e i = 0 := fun i => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => norm_nonneg (e i)).1 h.symm i
          (Finset.mem_univ i)
        simpa using this
      rw [hfe] at h1
      simp [h2] at h1
      linarith
  refine ⟨fun i => ((N⁻¹ : ℝ) : ℂ) * e i, ?_, fun a ha => ?_⟩
  · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hN0)]
    rw [← Finset.mul_sum]
    exact (inv_mul_cancel₀ hNp.ne').le
  · have h1 := hf2 a ha
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← hfe, Complex.re_ofReal_mul, ← div_eq_inv_mul, le_div_iff₀ hNp]
    exact hrN.trans h1

end

/-! ### Tiles -/

section

variable {lev : P → ℕ}
private theorem tilesa_div {a b d : ℤ} (hd : 0 < d) :
    (a * d ≤ b ∧ b < a * d + d) ↔ b / d = a := by
  rw [Int.ediv_eq_iff_of_pos hd]
private theorem mem_ts {k : ℕ} {x y : P} : y ∈ ts k x ↔ q 0 k y = q 0 k x := by
  have hd : (0 : ℤ) < 2 ^ k := by positivity
  simp only [ts, q, Finset.mem_product, Finset.mem_Ico, Prod.mk.injEq, Prod.fst_zero,
    Prod.snd_zero, add_zero, tilesa_div hd]
private theorem card_ts (k : ℕ) (x : P) : (ts k x).card = 4 ^ k := by
  have h : ((2 : ℤ) ^ k).toNat = 2 ^ k := by
    have : ((2 : ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  rw [ts, Finset.card_product, Int.card_Ico, Int.card_Ico, add_sub_cancel_left,
    add_sub_cancel_left, h, ← mul_pow]
  norm_num
private theorem mem_ts_iff_tile (h : Wh lev) {x y : P} : y ∈ ts (lev x) x ↔ tile lev y = tile lev x
    := by
  rw [mem_ts]
  constructor
  · intro e
    have := h.1 x y e
    simp only [tile, this, e]
  · intro e
    simp only [tile, Prod.mk.injEq] at e
    rw [e.1] at e
    exact e.2
private theorem tilesa_quot {a b : ℤ} {k : ℕ} (h : |(a : ℝ) - b| ≤ 50 * 2 ^ k) :
    a / 2 ^ k - b / 2 ^ k ∈ Finset.Icc (-51 : ℤ) 51 := by
  have hd : (0 : ℤ) < 2 ^ k := by positivity
  have h' : |a - b| ≤ 50 * 2 ^ k := by exact_mod_cast h
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  have a1 := Int.emod_nonneg a hd.ne'
  have a2 := Int.emod_lt_of_pos a hd
  have b1 := Int.emod_nonneg b hd.ne'
  have b2 := Int.emod_lt_of_pos b hd
  have a3 := Int.mul_ediv_add_emod a (2 ^ k)
  have b3 := Int.mul_ediv_add_emod b (2 ^ k)
  generalize a / 2 ^ k = u at *
  generalize b / 2 ^ k = v at *
  generalize a % 2 ^ k = r at *
  generalize b % 2 ^ k = s at *
  generalize (2 : ℤ) ^ k = d at *
  rw [Finset.mem_Icc]
  constructor
  · by_contra hc
    have : u - v ≤ -52 := by omega
    nlinarith
  · by_contra hc
    have : 52 ≤ u - v := by omega
    nlinarith
/-- bounded overlap of dilated tiles; `I` has one point in each tile -/
private theorem overlap : ∃ C : ℕ, ∀ lev : P → ℕ, Wh lev → ∀ I : Finset P, Set.InjOn (tile lev) I →
    ∀ y : P,
    (Finset.card {x ∈ I | dst x y ≤ 50 * 2 ^ lev x}) ≤ C := by
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℤ, J = Finset.Icc (-51 : ℤ) 51 := ⟨_, rfl⟩
  refine ⟨(Finset.range 3 ×ˢ (J ×ˢ J)).card, ?_⟩
  intro lev h I hI y
  have hl : ∀ x, dst x y ≤ 50 * 2 ^ lev x → lev y ≤ lev x + 1 ∧ lev x ≤ lev y + 1 := by
    intro x hx
    refine h.2 x y (hx.trans ?_)
    have : (0 : ℝ) < 2 ^ lev x := by positivity
    linarith
  refine Finset.card_le_card_of_injOn
    (fun x => (lev x + 1 - lev y, q 0 (lev x) x - q 0 (lev x) y)) ?_ ?_
  · intro x hx
    have hx := (Finset.mem_filter.1 hx).2
    obtain ⟨c1, c2, -⟩ := dst_coord x y
    obtain ⟨l1, l2⟩ := hl x hx
    refine Finset.mem_product.2 ⟨?_, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · rw [Finset.mem_range]
      change lev x + 1 - lev y < 3
      omega
    · simpa only [q, Prod.fst_zero, add_zero, hJ, Prod.fst_sub] using tilesa_quot (c1.trans hx)
    · simpa only [q, Prod.snd_zero, add_zero, hJ, Prod.snd_sub] using tilesa_quot (c2.trans hx)
  · intro x hx x' hx' e
    have hx := Finset.mem_filter.1 hx
    have hx' := Finset.mem_filter.1 hx'
    obtain ⟨l1, -⟩ := hl x hx.2
    obtain ⟨l1', -⟩ := hl x' hx'.2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have el : lev x = lev x' := by omega
    refine hI hx.1 hx'.1 ?_
    rw [el] at e2
    simp only [tile, el, sub_left_inj.1 e2]
/-- a set of representatives for finitely many tiles -/
private theorem reps (_h : Wh lev) (F : Finset P) : ∃ I ⊆ F, Set.InjOn (tile lev) I ∧
    ∀ x ∈ F, ∃ y ∈ I, tile lev y = tile lev x := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, by simp, by simp⟩
  | insert a F _ ih =>
    obtain ⟨I, hIF, hI, hr⟩ := ih
    by_cases ha : ∃ y ∈ I, tile lev y = tile lev a
    · refine ⟨I, hIF.trans (Finset.subset_insert _ _), hI, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha
      · exact hr x hx
    · refine ⟨insert a I, Finset.insert_subset_insert _ hIF, ?_, fun x hx => ?_⟩
      · intro x hx y hy e
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | ix <;>
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | iy
        · rfl
        · exact absurd ⟨y, iy, e.symm⟩ ha
        · exact absurd ⟨x, ix, e⟩ ha
        · exact hI ix iy e
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨x, Finset.mem_insert_self _ _, rfl⟩
        · obtain ⟨y, hy, e⟩ := hr x hx
          exact ⟨y, Finset.mem_insert_of_mem hy, e⟩
private theorem ts_disj (h : Wh lev) {x y : P} (hxy : tile lev x ≠ tile lev y) :
    Disjoint (ts (lev x) x) (ts (lev y) y) := by
  rw [Finset.disjoint_left]
  intro z hx hy
  exact hxy (((mem_ts_iff_tile h).1 hx).symm.trans ((mem_ts_iff_tile h).1 hy))

end

/-! ### Whitney squares -/

section

variable {lev : P → ℕ}
/-- the level `k` square of `x` is admissible -/
private def tilesb_adm (G : Set P) (k : ℕ) (x : P) : Prop :=
  k = 0 ∨ ∀ y, q 0 k y = q 0 k x → ∀ z ∈ G, 1000 * 2 ^ k ≤ dst y z
private theorem tilesb_q_mono {w x y : P} {k k' : ℕ} (hk : k ≤ k') (h : q w k x = q w k y) :
    q w k' x = q w k' y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [q, Prod.mk.injEq] at h ⊢
  have hd : (0 : ℤ) ≤ 2 ^ k := by positivity
  rw [pow_add, ← Int.ediv_ediv_of_nonneg hd, ← Int.ediv_ediv_of_nonneg hd,
    ← Int.ediv_ediv_of_nonneg hd, ← Int.ediv_ediv_of_nonneg hd, h.1, h.2]
  exact ⟨rfl, rfl⟩
private theorem tilesb_congr {G : Set P} {k : ℕ} {x y : P} (h : q 0 k x = q 0 k y)
    (ha : tilesb_adm G k x) : tilesb_adm G k y := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr fun y' e => ha y' (e.trans h.symm)
private theorem tilesb_lev {G : Set P} (hG : G.Nonempty) (x : P) :
    ∃ k, tilesb_adm G k x ∧ ∀ j, tilesb_adm G j x → j ≤ k := by
  classical
  obtain ⟨g, hg⟩ := hG
  have hb : ∀ j, tilesb_adm G j x → j ≤ ⌈dst x g⌉₊ := by
    intro j hj
    rcases hj with rfl | hj
    · exact Nat.zero_le _
    · have h1 := hj x rfl g hg
      have h2 : (j : ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
      have h3 := Nat.le_ceil (dst x g)
      have h4 : (j : ℝ) ≤ ⌈dst x g⌉₊ := by
        have : (0 : ℝ) < 2 ^ j := by positivity
        linarith
      exact_mod_cast h4
  refine ⟨Nat.findGreatest (fun j => tilesb_adm G j x) ⌈dst x g⌉₊, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun j => tilesb_adm G j x) (Nat.zero_le _) (Or.inl rfl)
  · exact fun j hj => Nat.le_findGreatest (hb j hj) hj
private theorem tilesb_pow {a b : ℕ} (h : (2 : ℝ) ^ a < 4 * 2 ^ b) : a ≤ b + 1 := by
  have h' : (2 : ℝ) ^ a < 2 ^ (b + 2) := by rw [pow_add]; linarith
  have := (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h'
  omega
/-- maximal admissible squares form a Whitney decomposition relative to `G` -/
private theorem whitney (G : Set P) (hG : G.Nonempty) : ∃ lev : P → ℕ, Wh lev ∧
    (∀ x, lev x = 0 ∨ ∀ z ∈ G, 1000 * 2 ^ lev x ≤ dst x z) ∧
    ∀ x, ∃ z ∈ G, dst x z ≤ 2010 * 2 ^ lev x := by
  choose lev h1 h2 using tilesb_lev hG
  have A : ∀ x, lev x = 0 ∨ ∀ z ∈ G, 1000 * 2 ^ lev x ≤ dst x z := by
    intro x
    rcases h1 x with h | h
    · exact Or.inl h
    · exact Or.inr (h x rfl)
  have B : ∀ x, ∃ z ∈ G, dst x z ≤ 2010 * 2 ^ lev x := by
    intro x
    have hn : ¬ tilesb_adm G (lev x + 1) x := fun h => by have := h2 x _ h; omega
    simp only [tilesb_adm, not_or, not_forall, not_le] at hn
    obtain ⟨-, y, hy, z, hz, hyz⟩ := hn
    refine ⟨z, hz, ?_⟩
    have t1 := dst_tri x y z
    have t2 := dst_of_q hy.symm
    rw [pow_succ] at hyz t2
    have : (0 : ℝ) < 2 ^ lev x := by positivity
    linarith
  refine ⟨lev, ⟨?_, ?_⟩, A, B⟩
  · intro x y e
    have i1 : lev x ≤ lev y := h2 y _ (tilesb_congr e.symm (h1 x))
    exact le_antisymm (h2 x _ (tilesb_congr (tilesb_q_mono i1 e) (h1 y))) i1
  · intro x y hxy
    have p1 : (0 : ℝ) < 2 ^ lev x := by positivity
    have p2 : (0 : ℝ) < 2 ^ lev y := by positivity
    constructor
    · rcases A y with h | h
      · omega
      · obtain ⟨z, hz, hd⟩ := B x
        have t1 := h z hz
        have t2 := dst_tri y x z
        rw [dst_comm y x] at t2
        exact tilesb_pow (by linarith)
    · rcases A x with h | h
      · omega
      · obtain ⟨z, hz, hd⟩ := B y
        have t1 := h z hz
        have t2 := dst_tri x y z
        exact tilesb_pow (by linarith)

end

/-! ### Comparison with analytic capacity -/

section

private theorem capb_kernel {u w : ℂ} (h1 : ‖u - w‖ ≤ 1) (h2 : 1 / 2 ≤ ‖u‖) :
    ‖1 / u - conj w / ((‖w‖ ^ 2 + 1 : ℝ) : ℂ)‖ ≤ 12 / (‖w‖ + 1) ^ 2 := by
  have hu : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at h2
    linarith
  have hw0 := norm_nonneg w
  have hD : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hD' : ((‖w‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have e : 1 / u - conj w / ((‖w‖ ^ 2 + 1 : ℝ) : ℂ) =
      (1 + (w - u) * conj w) / (u * ((‖w‖ ^ 2 + 1 : ℝ) : ℂ)) := by
    have hm := Complex.mul_conj' w
    rw [div_sub_div _ _ hu hD']
    congr 1
    push_cast
    linear_combination -hm
  have hn : ‖1 + (w - u) * conj w‖ ≤ 1 + ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj, norm_sub_rev w u]
    have := mul_le_mul_of_nonneg_right h1 hw0
    linarith
  have hu2 : (1 + ‖w‖) / 6 ≤ ‖u‖ := by
    have h3 : ‖w‖ ≤ ‖u‖ + 1 := by
      have := norm_sub_le u (u - w)
      rw [sub_sub_cancel] at this
      linarith
    rcases le_total ‖w‖ 2 with h | h <;> linarith
  have hup : 0 < ‖u‖ := by linarith
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖1 + (w - u) * conj w‖ * (‖w‖ + 1) ^ 2 ≤ (1 + ‖w‖) * (2 * (‖w‖ ^ 2 + 1)) := by
        refine mul_le_mul hn ?_ (by positivity) (by positivity)
        nlinarith [sq_nonneg (‖w‖ - 1)]
    _ = 12 * ((1 + ‖w‖) / 6 * (‖w‖ ^ 2 + 1)) := by ring
    _ ≤ 12 * (‖u‖ * (‖w‖ ^ 2 + 1)) := by gcongr

/-- nearest grid point -/
private def capb_nr (z : ℂ) : P := (round z.re, round z.im)

private theorem capb_nr_dist (z : ℂ) : ‖z - c (capb_nr z)‖ ≤ 1 := by
  have h1 := abs_sub_round z.re
  have h2 := abs_sub_round z.im
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [c, capb_nr, Complex.sub_re, Complex.sub_im]
  linarith

private theorem capb_off {S : Finset P} {z : ℂ} (hz : z ∉ cells S) {s : P} (hs : s ∈ S) :
    1 / 2 ≤ ‖z - c s‖ := by
  by_contra h
  push Not at h
  apply hz
  simp only [cells, Set.mem_iUnion]
  refine ⟨s, hs, ?_, ?_⟩
  · have := Complex.abs_re_le_norm (z - c s)
    simp only [c, Complex.sub_re] at this h
    exact this.trans h.le
  · have := Complex.abs_im_le_norm (z - c s)
    simp only [c, Complex.sub_im] at this h
    exact this.trans h.le

private def capb_F (S : Finset P) (ν : P → ℝ) (z : ℂ) : ℂ := ∑ s ∈ S, (ν s : ℂ) * (z - c s)⁻¹

private theorem capb_cmp {S : Finset P} {ν : P → ℝ} (h0 : ∀ x, 0 ≤ ν x)
    (hg : ∀ x r, 1 ≤ r → bm S ν x r ≤ r) {z : ℂ} (hz : z ∉ cells S) :
    ‖capb_F S ν z - op (cst 1) S (fun s => (ν s : ℂ)) (capb_nr z)‖ ≤ 192 := by
  have hp := pois_sum (F := S) h0 (x := capb_nr z) (ρ := 1) (A := 1) one_pos zero_le_one
    (fun r hr => by simpa using hg (capb_nr z) r hr)
  have : ‖capb_F S ν z - op (cst 1) S (fun s => (ν s : ℂ)) (capb_nr z)‖ ≤
      ∑ s ∈ S, 12 * (ν s / (dst (capb_nr z) s + 1) ^ 2) := by
    unfold capb_F op
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
    have hk := capb_kernel (u := z - c s) (w := c (capb_nr z) - c s)
      (by simpa using capb_nr_dist z) (capb_off hz hs)
    have e : (ν s : ℂ) * (z - c s)⁻¹ - K (cst 1) (capb_nr z) s * (ν s : ℂ) = (ν s : ℂ) *
        (1 / (z - c s) - conj (c (capb_nr z) - c s) /
          ((‖c (capb_nr z) - c s‖ ^ 2 + 1 : ℝ) : ℂ)) := by
      simp only [K, cst, dst, mul_one, one_div]
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 s)]
    refine (mul_le_mul_of_nonneg_left hk (h0 s)).trans (le_of_eq ?_)
    simp only [dst]
    ring
  refine this.trans ?_
  rw [← Finset.mul_sum]
  linarith

private theorem capb_inv_tendsto (a : ℂ) :
    Tendsto (fun z : ℂ => (z - a)⁻¹) (cocompact ℂ) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => z - a) (cocompact ℂ) (cocompact ℂ) := by
    simpa [sub_eq_add_neg] using (Homeomorph.addRight (-a)).isClosedEmbedding.tendsto_cocompact
  have h2 : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝 0) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded
  exact h2.comp h

private theorem capb_mul_inv_tendsto (a : ℂ) :
    Tendsto (fun z : ℂ => z * (z - a)⁻¹) (cocompact ℂ) (𝓝 1) := by
  have h : Tendsto (fun z : ℂ => 1 + a * (z - a)⁻¹) (cocompact ℂ) (𝓝 1) := by
    simpa using ((capb_inv_tendsto a).const_mul a).const_add 1
  refine h.congr' ?_
  have h2 : ∀ᶠ z : ℂ in cocompact ℂ, z ∈ ({a} : Set ℂ)ᶜ :=
    isCompact_singleton.compl_mem_cocompact
  filter_upwards [h2] with z hz
  have : z - a ≠ 0 := sub_ne_zero.2 hz
  field_simp
  ring

private theorem capb_F_zero (S : Finset P) (ν : P → ℝ) :
    Tendsto (capb_F S ν) (cocompact ℂ) (𝓝 0) := by
  have := tendsto_finsetSum S fun s _ => (capb_inv_tendsto (c s)).const_mul (ν s : ℂ)
  simp only [mul_zero, Finset.sum_const_zero] at this
  exact this

private theorem capb_F_der (S : Finset P) (ν : P → ℝ) :
    Tendsto (fun z => z * capb_F S ν z) (cocompact ℂ) (𝓝 ((∑ s ∈ S, ν s : ℝ) : ℂ)) := by
  have := tendsto_finsetSum S fun s _ => (capb_mul_inv_tendsto (c s)).const_mul (ν s : ℂ)
  simp only [mul_one] at this
  push_cast
  refine this.congr fun z => ?_
  rw [capb_F, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem capb_F_diff (S : Finset P) (ν : P → ℝ) :
    DifferentiableOn ℂ (capb_F S ν) (cells S)ᶜ := by
  unfold capb_F
  refine DifferentiableOn.fun_sum fun s hs => ?_
  refine (DifferentiableOn.inv (by fun_prop) fun z hz h => ?_).const_mul _
  have := capb_off hz hs
  rw [h, norm_zero] at this
  linarith

/-- the grid points close to `S` -/
private def capb_Z (S : Finset P) (n : ℤ) : Finset P :=
  S.biUnion fun s => Finset.Icc (s.1 - n) (s.1 + n) ×ˢ Finset.Icc (s.2 - n) (s.2 + n)

private theorem capb_far {S : Finset P} {n : ℤ} {p : P} (hp : p ∉ capb_Z S n) {s : P}
    (hs : s ∈ S) : (n : ℝ) ≤ dst p s := by
  by_contra h
  push Not at h
  apply hp
  obtain ⟨h1, h2, -⟩ := dst_coord p s
  have h3 : |p.1 - s.1| < n := by
    have := h1.trans_lt h
    exact_mod_cast this
  have h4 : |p.2 - s.2| < n := by
    have := h2.trans_lt h
    exact_mod_cast this
  rw [abs_lt] at h3 h4
  simp only [capb_Z, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc]
  exact ⟨s, hs, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem capb_far_bd {S : Finset P} {ν : P → ℝ} (h0 : ∀ x, 0 ≤ ν x) {M : ℝ} (hM : 0 < M)
    (hν : ∑ s ∈ S, ν s ≤ M) {n : ℤ} (hn : M + 1 ≤ n) {z : ℂ} (hz : capb_nr z ∉ capb_Z S n) :
    ‖capb_F S ν z‖ ≤ 1 := by
  have : ‖capb_F S ν z‖ ≤ ∑ s ∈ S, ν s * M⁻¹ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (h0 s)]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hM ?_) (h0 s)
    have h1 := capb_far hz hs
    have h2 := capb_nr_dist z
    have h3 : dst (capb_nr z) s ≤ ‖z - c (capb_nr z)‖ + ‖z - c s‖ := by
      rw [dst, norm_sub_rev z (c (capb_nr z))]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  refine this.trans ?_
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact (div_le_one hM).2 hν

/-- from a density with bounded transform to capacity -/
private theorem capb_cap {S : Finset P} {ν : P → ℝ} (h0 : ∀ x, 0 ≤ ν x)
    (hg : ∀ x r, 1 ≤ r → bm S ν x r ≤ r) {M : ℝ} (hM : 0 < M) (hν : ∑ s ∈ S, ν s ≤ M)
    {n : ℤ} (hn : M + 1 ≤ n)
    (hb : ∀ p ∈ capb_Z S n, ‖op (cst 1) S (fun s => (ν s : ℂ)) p‖ ≤ 3) :
    ENNReal.ofReal ((∑ s ∈ S, ν s) / 195) ≤ analyticCapacity (cells S) := by
  have hbd : ∀ z ∉ cells S, ‖capb_F S ν z‖ ≤ 195 := by
    intro z hz
    by_cases h : capb_nr z ∈ capb_Z S n
    · have h1 := capb_cmp h0 hg hz
      have h2 := hb _ h
      have h3 := norm_sub_norm_le (capb_F S ν z)
        (op (cst 1) S (fun s => (ν s : ℂ)) (capb_nr z))
      linarith
    · have := capb_far_bd h0 hM hν hn h
      linarith
  have hmem : (((∑ s ∈ S, ν s) / 195 : ℝ) : ℂ) ∈ derivativesAtInfinity (cells S) := by
    refine ⟨fun z => (195 : ℂ)⁻¹ * capb_F S ν z, (capb_F_diff S ν).const_mul _, ?_, ?_, ?_⟩
    · intro z hz
      have := hbd z hz
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
      linarith
    · simpa using (capb_F_zero S ν).const_mul (195 : ℂ)⁻¹
    · have := (capb_F_der S ν).const_mul (195 : ℂ)⁻¹
      have e : (((∑ s ∈ S, ν s) / 195 : ℝ) : ℂ) = (195 : ℂ)⁻¹ * ((∑ s ∈ S, ν s : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e]
      exact this.congr fun z => by ring
  refine le_trans (le_of_eq ?_) (le_iSup (fun a : derivativesAtInfinity (cells S) =>
    (‖(a : ℂ)‖₊ : ℝ≥0∞)) ⟨_, hmem⟩)
  have hs : 0 ≤ (∑ s ∈ S, ν s) / 195 := div_nonneg (Finset.sum_nonneg fun s _ => h0 s) (by norm_num)
  simp only
  rw [← eNorm_eq_nnNorm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hs]

/-- the dual estimate: outside the exceptional set of `l` the form is small -/
private theorem capb_dual {S Z : Finset P} {σ : P → ℝ} (hσ : Adm S σ) {M : ℝ} (hM : 0 < M)
    (hMe : ∑ s ∈ S, σ s = M) (l : P → ℂ) (hl : ∑ z ∈ Z, ‖l z‖ ≤ 1) :
    ∃ h : P → ℝ, (∀ s, 0 ≤ h s ∧ h s ≤ 1) ∧ M / 2 ≤ ∑ s ∈ S, h s * σ s ∧
      (∑ z ∈ Z, l z * op (cst 1) S (fun s => ((h s * σ s : ℝ) : ℂ)) z).re ≤ 2 := by
  classical
  obtain ⟨h0, -, -, hw⟩ := hσ
  have ht : 0 < 2 / M := by positivity
  let A : P → Prop := fun x => ∃ r, 1 ≤ r ∧ 2 / M < ‖op (cst r) Z l x‖
  have hA : ms S σ A ≤ M / 2 := by
    have h1 := (hw Z l (2 / M) ht).trans hl
    rw [div_mul_eq_mul_div, div_le_one hM] at h1
    linarith
  have hms : ms S σ A = ∑ s ∈ S, if A s then σ s else 0 := by
    rw [ms, Finset.sum_filter]
  refine ⟨fun s => if A s then 0 else 1, fun s => by dsimp only; split_ifs <;> simp, ?_, ?_⟩
  · have : ∑ s ∈ S, (if A s then 0 else 1) * σ s + ms S σ A = M := by
      rw [hms, ← Finset.sum_add_distrib, ← hMe]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    linarith
  · refine (Complex.re_le_norm _).trans ?_
    have e : ∑ z ∈ Z, l z * op (cst 1) S
        (fun s => (((if A s then 0 else 1) * σ s : ℝ) : ℂ)) z =
        ∑ s ∈ S, -((((if A s then 0 else 1) * σ s : ℝ) : ℂ) * op (cst 1) Z l s) := by
      simp only [op, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ker_antisymm (cst 1) s z]
      ring
    rw [e]
    have h2 : ∑ s ∈ S, σ s * (2 / M) = 2 := by
      rw [← Finset.sum_mul, hMe]
      field_simp
    rw [← h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [norm_neg, norm_mul, Complex.norm_real]
    by_cases hs : A s
    · simp only [hs, ite_true, zero_mul, norm_zero]
      exact mul_nonneg (h0 s) ht.le
    · simp only [hs, ite_false, one_mul]
      rw [Real.norm_of_nonneg (h0 s)]
      refine mul_le_mul_of_nonneg_left ?_ (h0 s)
      by_contra hc
      exact hs ⟨1, le_rfl, not_le.1 hc⟩

/-- the linear map `h ↦ op (h σ)` restricted to `Z` -/
private def capb_T (S Z : Finset P) (σ : P → ℝ) : (P → ℝ) →ₗ[ℝ] (Z → ℂ) where
  toFun h z := op (cst 1) S (fun s => ((h s * σ s : ℝ) : ℂ)) z
  map_add' h h' := by
    funext z
    simp only [op, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  map_smul' a h := by
    funext z
    simp only [op, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring

private theorem capb_T_cont (S Z : Finset P) (σ : P → ℝ) : Continuous (capb_T S Z σ) := by
  refine continuous_pi fun z => ?_
  change Continuous fun h : P → ℝ => op (cst 1) S (fun s => ((h s * σ s : ℝ) : ℂ)) z
  unfold op
  fun_prop

/-- the admissible densities -/
private def capb_H (S : Finset P) (σ : P → ℝ) (M : ℝ) : Set (P → ℝ) :=
  Set.Icc 0 1 ∩ {h | M / 2 ≤ ∑ s ∈ S, h s * σ s}

private theorem capb_H_compact (S : Finset P) (σ : P → ℝ) (M : ℝ) : IsCompact (capb_H S σ M) := by
  refine IsCompact.inter_right ?_ (isClosed_le continuous_const (by fun_prop))
  rw [← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private theorem capb_H_convex (S : Finset P) (σ : P → ℝ) (M : ℝ) : Convex ℝ (capb_H S σ M) := by
  refine (convex_Icc _ _).inter ?_
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  have e : ∑ s ∈ S, (a * x s + b * y s) * σ s =
      a * ∑ s ∈ S, x s * σ s + b * ∑ s ∈ S, y s * σ s := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e]
  calc M / 2 = a * (M / 2) + b * (M / 2) := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := by gcongr

private theorem capb_exists {S : Finset P} (Z : Finset P) {σ : P → ℝ} (hσ : Adm S σ) {M : ℝ}
    (hM : 0 < M) (hMe : ∑ s ∈ S, σ s = M) :
    ∃ h ∈ capb_H S σ M, ‖capb_T S Z σ h‖ ≤ 3 := by
  by_contra hcon
  push Not at hcon
  have hne : (capb_T S Z σ '' capb_H S σ M).Nonempty := by
    refine ⟨_, 1, ⟨⟨zero_le_one, le_rfl⟩, ?_⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, Pi.one_apply, one_mul, hMe]
    linarith
  obtain ⟨l, hl1, hl2⟩ := sep (capb_T S Z σ '' capb_H S σ M)
    ((capb_H_convex S σ M).linear_image _) ((capb_H_compact S σ M).image (capb_T_cont S Z σ))
    hne 3 (by norm_num) (by rintro _ ⟨h, hh, rfl⟩; exact (hcon h hh).le)
  let l' : P → ℂ := fun z => if hz : z ∈ Z then l ⟨z, hz⟩ else 0
  have hl' (z : Z) : l' z = l z := by simp [l']
  obtain ⟨h, hh1, hh2, hh3⟩ := capb_dual (Z := Z) hσ hM hMe l' (by
    rw [← Finset.sum_coe_sort]
    simpa only [hl'] using hl1)
  have := hl2 _ ⟨h, ⟨⟨fun s => (hh1 s).1, fun s => (hh1 s).2⟩, hh2⟩, rfl⟩
  rw [← Finset.sum_coe_sort] at hh3
  simp only [hl'] at hh3
  have h4 := this.trans hh3
  norm_num at h4

private theorem capb_main {S : Finset P} {σ : P → ℝ} (hσ : Adm S σ) :
    ENNReal.ofReal (∑ s ∈ S, σ s) ≤ ENNReal.ofReal 390 * analyticCapacity (cells S) := by
  rcases le_or_gt (∑ s ∈ S, σ s) 0 with h | hM
  · rw [ENNReal.ofReal_of_nonpos h]
    exact zero_le
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ s ∈ S, σ s + 1)
  obtain ⟨h, ⟨⟨hh0, hh1⟩, hh2⟩, hh3⟩ := capb_exists (capb_Z S n) hσ hM rfl
  have h01 : ∀ s, h s * σ s ≤ σ s := fun s => mul_le_of_le_one_left (hσ.1 s) (hh1 s)
  have := capb_cap (S := S) (ν := fun s => h s * σ s) (fun s => mul_nonneg (hh0 s) (hσ.1 s))
    (fun x r hr => (Finset.sum_le_sum fun s _ => h01 s).trans (hσ.2.2.1 x r hr)) hM
    (Finset.sum_le_sum fun s _ => h01 s) (n := n) (by exact_mod_cast hn)
    (fun p hp => (norm_le_pi_norm (capb_T S (capb_Z S n) σ h) ⟨p, hp⟩).trans hh3)
  refine le_trans ?_ (mul_le_mul_right this _)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Set.mem_ofPred_eq] at hh2
  linarith

/-- `kap` is dominated by analytic capacity -/
private theorem kap_le_cap : ∃ C > 0, ∀ S : Finset P, S.Nonempty →
    ENNReal.ofReal (kap S) ≤ ENNReal.ofReal C * analyticCapacity (cells S) := by
  refine ⟨390, by norm_num, fun S _ => ?_⟩
  by_cases htop : ENNReal.ofReal 390 * analyticCapacity (cells S) = ⊤
  · rw [htop]
    exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine kap_le fun σ hσ => ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal htop]
    exact capb_main hσ

end

/-! ### The dual potential -/

section

private def dual_sx (ι : Type) [Fintype ι] : Set (ι → ℝ) := {σ | (∀ i, 0 ≤ σ i) ∧ ∑ i, σ i = 1}

private theorem dual_sx_convex (ι : Type) [Fintype ι] : Convex ℝ (dual_sx ι) := by
  intro σ hσ σ' hσ' a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hσ.1 i)) (mul_nonneg hb (hσ'.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hσ.2, hσ'.2, mul_one, hab]

private theorem dual_sx_compact (ι : Type) [Fintype ι] : IsCompact (dual_sx ι) := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have e : dual_sx ι = (⋂ i, {σ : ι → ℝ | 0 ≤ σ i}) ∩ {σ | ∑ i, σ i = 1} := by
      ext σ
      simp [dual_sx]
    rw [e]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro σ hσ
    refine ⟨fun i => hσ.1 i, fun i => ?_⟩
    rw [Pi.one_apply, ← hσ.2]
    exact Finset.single_le_sum (fun j _ => hσ.1 j) (Finset.mem_univ i)

private theorem dual_sx_single {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ dual_sx ι := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private theorem dual_sep (S Λ : Finset P) (J : Finset (P × ℕ)) (hS : S.Nonempty)
    (u : P → P → ℂ) (v : P → P × ℕ → ℂ) (r : ℝ) (hr : 0 < r)
    (h : ∀ σ : P → ℝ, (∀ x, 0 ≤ σ x) → (∀ x, x ∉ S → σ x = 0) → ∑ s ∈ S, σ s = 1 →
      (∃ z ∈ Λ, r ≤ ‖∑ s ∈ S, (σ s : ℂ) * u s z‖) ∨
        ∃ j ∈ J, r ≤ ‖∑ s ∈ S, (σ s : ℂ) * v s j‖) :
    ∃ (l : P → ℂ) (τ : P × ℕ → ℂ), ∑ z ∈ Λ, ‖l z‖ + ∑ j ∈ J, ‖τ j‖ ≤ 1 ∧
      ∀ s ∈ S, r ≤ ‖∑ z ∈ Λ, l z * u s z‖ + ∑ j ∈ J, ‖τ j‖ * ‖v s j‖ := by
  classical
  let ι := {z // z ∈ Λ} ⊕ {j // j ∈ J}
  let w : {s // s ∈ S} → ι → ℂ := fun s i => Sum.elim (fun z => u s z.1) (fun j => v s j.1) i
  let L := Fintype.linearCombination ℝ w
  have hL : ∀ (σ : {s // s ∈ S} → ℝ) (i : ι), L σ i = ∑ s, (σ s : ℂ) * w s i := by
    intro σ i
    simp [L, Fintype.linearCombination_apply, Finset.sum_apply]
  obtain ⟨s0, hs0⟩ := hS
  have key : ∀ a ∈ L '' dual_sx {s // s ∈ S}, r ≤ ‖a‖ := by
    rintro a ⟨σ, hσ, rfl⟩
    let σ' : P → ℝ := fun x => if hx : x ∈ S then σ ⟨x, hx⟩ else 0
    have e1 : ∀ g : P → ℂ, ∑ s ∈ S, (σ' s : ℂ) * g s = ∑ s : {s // s ∈ S}, (σ s : ℂ) * g s := by
      intro g
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun s _ => by simp [σ']
    have e2 : ∑ s ∈ S, σ' s = 1 := by
      rw [← Finset.sum_coe_sort S, ← hσ.2]
      exact Finset.sum_congr rfl fun s _ => by simp [σ']
    rcases h σ' (fun x => by
        by_cases hx : x ∈ S
        · simpa [σ', hx] using hσ.1 ⟨x, hx⟩
        · simp [σ', hx]) (fun x hx => by simp [σ', hx]) e2 with ⟨z, hz, h1⟩ | ⟨j, hj, h1⟩
    · refine h1.trans ?_
      rw [e1 (fun s => u s z)]
      have := norm_le_pi_norm (L σ) (Sum.inl ⟨z, hz⟩ : ι)
      rwa [hL] at this
    · refine h1.trans ?_
      rw [e1 (fun s => v s j)]
      have := norm_le_pi_norm (L σ) (Sum.inr ⟨j, hj⟩ : ι)
      rwa [hL] at this
  obtain ⟨l, hl, hl2⟩ := sep (L '' dual_sx {s // s ∈ S})
    ((dual_sx_convex _).linear_image L)
    ((dual_sx_compact _).image L.continuous_of_finiteDimensional)
    ⟨_, Set.mem_image_of_mem _ (dual_sx_single (⟨s0, hs0⟩ : {s // s ∈ S}))⟩ r hr key
  refine ⟨fun z => if hz : z ∈ Λ then l (Sum.inl ⟨z, hz⟩) else 0,
    fun j => if hj : j ∈ J then l (Sum.inr ⟨j, hj⟩) else 0, ?_, ?_⟩
  · rw [Fintype.sum_sum_type] at hl
    rw [← Finset.sum_coe_sort Λ, ← Finset.sum_coe_sort J]
    simpa using hl
  · intro s hs
    have h1 := hl2 _ (Set.mem_image_of_mem L (dual_sx_single (⟨s, hs⟩ : {s // s ∈ S})))
    have h2 : ∀ i, L (Pi.single (⟨s, hs⟩ : {s // s ∈ S}) 1) i = w ⟨s, hs⟩ i := by
      intro i
      rw [hL, Finset.sum_eq_single (⟨s, hs⟩ : {s // s ∈ S})]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    simp only [h2] at h1
    refine h1.trans ((Complex.re_le_norm _).trans ?_)
    rw [Fintype.sum_sum_type]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add (le_of_eq ?_) ?_
    · rw [← Finset.sum_coe_sort Λ]
      simp [w]
    · rw [← Finset.sum_coe_sort J]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp [w]

private theorem dual_far1 {d r : ℝ} (hr : 1 ≤ r) (hd : 8 * r ≤ d) :
    d * |1 / (d ^ 2 + r * r) - 1 / (d ^ 2 + 1 * 1)| ≤ 4 * r / (d + r) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have e : 1 / (d ^ 2 + r * r) - 1 / (d ^ 2 + 1 * 1) =
      -((r ^ 2 - 1) / ((d ^ 2 + r ^ 2) * (d ^ 2 + 1))) := by
    field_simp
    ring
  have hr2 : 0 ≤ r ^ 2 - 1 := by nlinarith
  rw [e, abs_neg, abs_of_nonneg (by positivity), ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (d + r) ^ 2 ≤ 2 * (d ^ 2 + r ^ 2) := by nlinarith [sq_nonneg (d - r)]
  have h2 : d * (r ^ 2 - 1) ≤ 2 * r * (d ^ 2 + 1) := by
    have : r * (d * r) ≤ r * (d * d) := by gcongr; linarith
    nlinarith
  have h3 : 0 ≤ d * (r ^ 2 - 1) := by positivity
  calc d * (r ^ 2 - 1) * (d + r) ^ 2 ≤ (2 * r * (d ^ 2 + 1)) * (2 * (d ^ 2 + r ^ 2)) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = _ := by ring

private theorem dual_far {x y : P} {r : ℝ} (hr : 1 ≤ r) (hd : 8 * r ≤ dst x y) :
    ‖K (cst r) x y - K (cst 1) x y‖ ≤ 4 * r / (dst x y + r) ^ 2 := by
  refine le_trans (le_of_eq ?_) (dual_far1 hr hd)
  have e : K (cst r) x y - K (cst 1) x y = conj (c x - c y) *
      ((1 / (dst x y ^ 2 + r * r) - 1 / (dst x y ^ 2 + 1 * 1) : ℝ) : ℂ) := by
    simp only [K, cst]
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, RCLike.norm_conj, Real.norm_eq_abs]
  rfl

/-- per point average comparison -/
private theorem dual_ker : ∃ C > 0, ∀ (x y : P) (r : ℝ) (Q : Finset P), 1 ≤ r →
    (∀ z ∈ Q, dst x z ≤ 2 * r) → r ^ 2 ≤ Q.card →
    ‖(Q.card : ℂ) * K (cst r) x y - ∑ z ∈ Q, K (cst 1) z y‖ ≤
      Q.card * (C * r / (dst x y + r) ^ 2) := by
  obtain ⟨C0, hC0, H0⟩ := ker_reg
  obtain ⟨C1, hC1, H1⟩ := grid_sum
  refine ⟨4 + 8 * C0 + 18 + 324 * C1, by positivity, fun x y r Q hr hQ hc => ?_⟩
  have hd0 := dst_nonneg x y
  set d := dst x y with hd
  have hq : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hc
  have hs : 0 < (d + r) ^ 2 := by positivity
  have mono : ∀ A, 0 ≤ A → A ≤ 4 + 8 * C0 + 18 + 324 * C1 →
      Q.card * (A * r / (d + r) ^ 2) ≤
        Q.card * ((4 + 8 * C0 + 18 + 324 * C1) * r / (d + r) ^ 2) := fun A _ h => by gcongr
  rcases le_total (8 * r) d with h | h
  · refine le_trans ?_ (mono (4 + 8 * C0) (by positivity) (by linarith))
    have e : (Q.card : ℂ) * K (cst r) x y - ∑ z ∈ Q, K (cst 1) z y =
        ∑ z ∈ Q, (K (cst r) x y - K (cst 1) z y) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [e, ← nsmul_eq_mul]
    refine norm_sum_le_of_le _ (fun z hz => ?_) |>.trans (le_of_eq (Finset.sum_const _))
    have hz2 := hQ z hz
    have a1 := dual_far hr h
    have a2 := H0 (cst 1) (lip_cst le_rfl) y x z (by
      rw [dst_comm y x]
      simp only [cst]
      linarith)
    rw [dst_comm y x, ← hd] at a2
    have a3 : C0 * dst x z / (d + cst 1 y) ^ 2 ≤ 8 * C0 * r / (d + r) ^ 2 := by
      simp only [cst]
      have b1 : (d + r) ^ 2 ≤ 4 * (d + 1) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc C0 * dst x z * (d + r) ^ 2 ≤ C0 * (2 * r) * (4 * (d + 1) ^ 2) := by gcongr
        _ = _ := by ring
    have e2 : K (cst r) x y - K (cst 1) z y =
        (K (cst r) x y - K (cst 1) x y) - (K (cst 1) y x - K (cst 1) y z) := by
      rw [ker_antisymm _ x y, ker_antisymm _ z y]; ring
    rw [e2]
    refine (norm_sub_le _ _).trans ((add_le_add a1 (a2.trans a3)).trans (le_of_eq ?_))
    ring
  · refine le_trans ?_ (mono (18 + 324 * C1) (by positivity) (by linarith))
    refine (norm_sub_le _ _).trans ?_
    have a1 : ‖(Q.card : ℂ) * K (cst r) x y‖ ≤ Q.card * (18 * r / (d + r) ^ 2) := by
      rw [norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((ker_size (lip_cst hr) x y).trans ?_) hq.le
      simp only [cst]
      rw [← hd, div_le_div_iff₀ (by positivity) hs]
      have : 0 ≤ (d + r) * (9 * r - (d + r)) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have a2 : ‖∑ z ∈ Q, K (cst 1) z y‖ ≤ 4 * C1 * r := by
      refine (norm_sum_le_of_le _ (fun z _ => ker_size (lip_cst le_rfl) z y)).trans ?_
      have := (H1 Q y x (2 * r) (by linarith) hQ).2
      calc ∑ z ∈ Q, 2 / (dst z y + cst 1 z) = 2 * ∑ z ∈ Q, 1 / (dst y z + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by rw [dst_comm z y, cst]; ring
        _ ≤ _ := by linarith
    have a3 : 4 * C1 * r ≤ Q.card * (324 * C1 * r / (d + r) ^ 2) := by
      have b1 : (d + r) ^ 2 ≤ 81 * r ^ 2 := by nlinarith
      rw [← mul_div_assoc, le_div_iff₀ hs]
      calc 4 * C1 * r * (d + r) ^ 2 ≤ 4 * C1 * r * (81 * r ^ 2) := by gcongr
        _ = r ^ 2 * (324 * C1 * r) := by ring
        _ ≤ _ := by gcongr
    refine (add_le_add a1 (a2.trans a3)).trans (le_of_eq ?_)
    ring

private theorem dual_box (x : P) (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (hN : r ≤ N) :
    ∃ Q : Finset P, Q ⊆ Finset.Icc (x.1 - N) (x.1 + N) ×ˢ Finset.Icc (x.2 - N) (x.2 + N) ∧
      (∀ z ∈ Q, dst x z ≤ 2 * r) ∧ r ^ 2 ≤ Q.card := by
  have h1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
  have h2 : r < ⌊r⌋₊ + 1 := Nat.lt_floor_add_one r
  set n := ⌊r⌋₊
  have h3 : n ≤ N := by exact_mod_cast h1.trans hN
  refine ⟨Finset.Icc (x.1 - n) (x.1 + n) ×ˢ Finset.Icc (x.2 - n) (x.2 + n), ?_, ?_, ?_⟩
  · refine Finset.product_subset_product ?_ ?_ <;>
      exact Finset.Icc_subset_Icc (by omega) (by omega)
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_Icc] at hz
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    have b1 : (x.1 : ℝ) - n ≤ z.1 := by exact_mod_cast a1
    have b2 : (z.1 : ℝ) ≤ x.1 + n := by exact_mod_cast a2
    have b3 : (x.2 : ℝ) - n ≤ z.2 := by exact_mod_cast a3
    have b4 : (z.2 : ℝ) ≤ x.2 + n := by exact_mod_cast a4
    have c1 : |(x.1 : ℝ) - z.1| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
    have c2 : |(x.2 : ℝ) - z.2| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [(dst_coord x z).2.2]
  · have e : ∀ a : ℤ, (Finset.Icc (a - n) (a + n)).card = 2 * n + 1 := by
      intro a
      rw [Int.card_Icc]
      omega
    rw [Finset.card_product, e, e]
    push_cast
    nlinarith

private theorem dual_op : ∃ C > 0, ∀ (S Λ : Finset P) (σ : P → ℝ) (N : ℕ), (∀ x, 0 ≤ σ x) →
    (∀ x ∈ S, Finset.Icc (x.1 - N) (x.1 + N) ×ˢ Finset.Icc (x.2 - N) (x.2 + N) ⊆ Λ) →
    ∑ x ∈ S, σ x ≤ N →
    (∀ x ∈ S, ∀ r, 1 ≤ r → bm S σ x r ≤ 2 * r) →
    (∀ z ∈ Λ, ‖op (cst 1) S (fun y => (σ y : ℂ)) z‖ ≤ 1) →
    ∀ x ∈ S, ∀ r, 1 ≤ r → ‖op (cst r) S (fun y => (σ y : ℂ)) x‖ ≤ C := by
  obtain ⟨C, hC, H⟩ := dual_ker
  refine ⟨2 + 32 * C, by positivity, fun S Λ σ N h0 hΛ hN hg hb x hx r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  rcases le_total r N with h | h
  · obtain ⟨Q, q1, q2, q3⟩ := dual_box x r hr N h
    have hq : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) q3
    have e : (Q.card : ℂ) * op (cst r) S (fun y => (σ y : ℂ)) x =
        ∑ z ∈ Q, op (cst 1) S (fun y => (σ y : ℂ)) z +
          ∑ y ∈ S, ((Q.card : ℂ) * K (cst r) x y - ∑ z ∈ Q, K (cst 1) z y) * σ y := by
      simp only [op, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := S), Finset.mul_sum]
      simp only [mul_assoc]
      ring
    have a1 : ‖∑ z ∈ Q, op (cst 1) S (fun y => (σ y : ℂ)) z‖ ≤ Q.card := by
      refine (norm_sum_le_of_le _ (fun z hz => hb z (hΛ x hx (q1 hz)))).trans ?_
      simp
    have a2 : ‖∑ y ∈ S, ((Q.card : ℂ) * K (cst r) x y - ∑ z ∈ Q, K (cst 1) z y) * σ y‖ ≤
        Q.card * (32 * C) := by
      have b1 := pois_sum h0 (x := x) hr0 (zero_le_two) (fun r' hr' => hg x hx r' (hr.trans hr'))
      calc _ ≤ ∑ y ∈ S, Q.card * (C * r / (dst x y + r) ^ 2) * σ y := by
            refine norm_sum_le_of_le _ (fun y _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
            exact mul_le_mul_of_nonneg_right (H x y r Q hr q2 q3) (h0 y)
        _ = Q.card * (C * r) * ∑ y ∈ S, σ y / (dst x y + r) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ Q.card * (C * r) * (16 * 2 / r) := by gcongr
        _ = _ := by field_simp; ring
    have a3 : Q.card * ‖op (cst r) S (fun y => (σ y : ℂ)) x‖ ≤ Q.card * (2 + 32 * C) := by
      have := (norm_add_le _ _).trans (add_le_add a1 a2)
      rw [← e, norm_mul, Complex.norm_natCast] at this
      nlinarith
    exact le_of_mul_le_mul_left a3 hq
  · have : ‖op (cst r) S (fun y => (σ y : ℂ)) x‖ ≤ ∑ y ∈ S, 2 / r * σ y := by
      refine norm_sum_le_of_le _ (fun y _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
      refine mul_le_mul_of_nonneg_right ((ker_size (lip_cst hr) x y).trans ?_) (h0 y)
      have := dst_nonneg x y
      simp only [cst]
      gcongr
      linarith
    rw [← Finset.mul_sum] at this
    have h2 : 2 / r * ∑ y ∈ S, σ y ≤ 2 / r * r := by
      have := hN.trans h
      gcongr
    rw [div_mul_cancel₀ _ hr0.ne'] at h2
    linarith

private theorem dual_bm {S : Finset P} {σ : P → ℝ} (h0 : ∀ x, 0 ≤ σ x) {x : P} {r r' : ℝ}
    (h : ∀ y ∈ S, dst x y ≤ r → dst x y ≤ r') : bm S σ x r ≤ bm S σ x r' := by
  classical
  unfold bm ms
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => h0 y)
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, h y hy.1 hy.2⟩

private theorem dual_gr (S : Finset P) (σ : P → ℝ) (K0 : ℕ) (h0 : ∀ x, 0 ≤ σ x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dst x y ≤ 2 ^ K0)
    (hb : ∀ x ∈ S, ∀ k ≤ K0, bm S σ x (2 ^ k) ≤ 2 ^ k) :
    (∀ x ∈ S, ∀ r, 1 ≤ r → bm S σ x r ≤ 2 * r) := by
  intro x hx r hr
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near hr (one_lt_two (α := ℝ))
  rcases Nat.lt_or_ge n K0 with h | h
  · refine (dual_bm h0 (fun y _ hy => hy.trans n2.le)).trans ((hb x hx (n + 1) h).trans ?_)
    rw [pow_succ]
    linarith
  · refine (dual_bm h0 (fun y hy _ => hd x hx y hy)).trans ((hb x hx K0 le_rfl).trans ?_)
    have : (2 : ℝ) ^ K0 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two h
    linarith

private theorem dual_diam (S : Finset P) : ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, dst x y ≤ 2 ^ k := by
  classical
  obtain ⟨M, hM⟩ := ((S ×ˢ S).image fun p => dst p.1 p.2).exists_le
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
  refine ⟨k, fun x hx y hy => (hM _ ?_).trans hk.le⟩
  exact Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩

private theorem dual_main : ∃ C > 0, ∀ S : Finset P, S.Nonempty → ∃ (Λ : Finset P)
    (J : Finset (P × ℕ)), ∀ σ : P → ℝ, (∀ x, 0 ≤ σ x) → (∀ x, x ∉ S → σ x = 0) →
    (∀ z ∈ Λ, ‖op (cst 1) S (fun y => (σ y : ℂ)) z‖ ≤ 1) →
    (∀ j ∈ J, bm S σ j.1 (2 ^ j.2) ≤ 2 ^ j.2) → ∑ s ∈ S, σ s ≤ C * kap S := by
  classical
  obtain ⟨C1, hC1, H1⟩ := dual_op
  obtain ⟨C, hC, H⟩ := tbk 1 (C1 + 2) one_pos le_rfl (by linarith)
  refine ⟨C, by linarith, fun S hS => ?_⟩
  obtain ⟨K0, hK⟩ := dual_diam S
  refine ⟨S.biUnion fun x => Finset.Icc (x.1 - (2 ^ K0 : ℕ)) (x.1 + (2 ^ K0 : ℕ)) ×ˢ
    Finset.Icc (x.2 - (2 ^ K0 : ℕ)) (x.2 + (2 ^ K0 : ℕ)), S ×ˢ Finset.range (K0 + 1),
    fun σ h0 _ hΛ hJ => ?_⟩
  have hb : ∀ x ∈ S, ∀ k ≤ K0, bm S σ x (2 ^ k) ≤ 2 ^ k := fun x hx k hk =>
    hJ (x, k) (Finset.mem_product.2 ⟨hx, Finset.mem_range.2 (by omega)⟩)
  have hg := dual_gr S σ K0 h0 hK hb
  have ht : ∑ x ∈ S, σ x ≤ (2 ^ K0 : ℕ) := by
    obtain ⟨x, hx⟩ := hS
    have := hb x hx K0 le_rfl
    rw [bm, ms, Finset.filter_true_of_mem (hK x hx)] at this
    exact_mod_cast this
  have ho := H1 S _ σ _ h0 (fun x hx => Finset.subset_biUnion_of_mem
    (fun x : P => Finset.Icc (x.1 - (2 ^ K0 : ℕ)) (x.1 + (2 ^ K0 : ℕ)) ×ˢ
      Finset.Icc (x.2 - (2 ^ K0 : ℕ)) (x.2 + (2 ^ K0 : ℕ))) hx) ht hg hΛ
  set F := S.filter fun x => 0 < σ x with hF
  have hFS : F ⊆ S := Finset.filter_subset _ _
  have hz : ∀ x ∈ S, x ∉ F → σ x = 0 := by
    intro x hx hx'
    by_contra hne
    exact hx' (Finset.mem_filter.2 ⟨hx, lt_of_le_of_ne (h0 x) (Ne.symm hne)⟩)
  have hsum : ∑ x ∈ F, σ x = ∑ x ∈ S, σ x := Finset.sum_subset hFS hz
  rw [← hsum]
  rcases F.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    exact mul_nonneg (by linarith) (kap_nonneg S)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (kap_mono hFS) (by linarith))
  refine H F σ (fun _ => 1) (fun _ => True) h h0 (fun x hx => (Finset.mem_filter.1 hx).2)
    (fun _ => by simp) ?_ (fun x hx _ r hr => ⟨?_, ?_⟩) (fun w => ⟨∅, ?_, ?_⟩)
  · simp only [one_mul]
    rw [← Complex.ofReal_sum, Complex.norm_real]
    exact le_abs_self _
  · have e : bm F σ x r ≤ bm S σ x r := by
      unfold bm ms
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hFS)
        (fun y _ _ => h0 y)
    have := hg x (hFS hx) r hr
    nlinarith
  · have e : op (cst r) F (fun y => (1 : ℂ) * σ y) x = op (cst r) S (fun y => (σ y : ℂ)) x := by
      simp only [op, one_mul]
      exact Finset.sum_subset hFS (fun y hy hy' => by rw [hz y hy hy']; simp)
    rw [e]
    linarith [ho x (hFS hx) r hr]
  · rw [Finset.sum_empty]
    have := Finset.sum_nonneg (s := F) fun x _ => h0 x
    positivity
  · have e : ms F σ (fun x => ¬ True ∧ ∀ h ∈ (∅ : Finset (ℕ × P)), q w h.1 x ≠ h.2) = 0 := by
      simp [ms]
    rw [e]
    have := Finset.sum_nonneg (s := F) fun x _ => h0 x
    positivity

/-- dual potential -/
private theorem dualp : ∃ C > 0, ∀ S : Finset P, S.Nonempty → ∃ (Λ : Finset P) (l : P → ℂ)
    (J : Finset (P × ℕ)) (τ : P × ℕ → ℝ), (∀ j, 0 ≤ τ j) ∧ l1 Λ l + ∑ j ∈ J, τ j ≤ C * kap S ∧
    ∀ s ∈ S, 1 ≤ ‖op (cst 1) Λ l s‖ +
      ∑ j ∈ J, if dst s j.1 ≤ 2 ^ j.2 then τ j / 2 ^ j.2 else 0 := by
  classical
  obtain ⟨C, hC, H⟩ := dual_main
  refine ⟨2 * C, by positivity, fun S hS => ?_⟩
  obtain ⟨Λ, J, H⟩ := H S hS
  have hk := one_le_kap hS
  have hR : 0 < 2 * C * kap S := by positivity
  set R := 2 * C * kap S with hRdef
  obtain ⟨l, τ, h1, h2⟩ := dual_sep S Λ J hS (fun s z => K (cst 1) z s)
    (fun s j => if dst j.1 s ≤ 2 ^ j.2 then ((1 / 2 ^ j.2 : ℝ) : ℂ) else 0) R⁻¹ (by positivity) (by
      intro σ s0 s1 s2
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2⟩ := hcon
      have := H (fun x => R * σ x) (fun x => mul_nonneg hR.le (s0 x))
        (fun x hx => by simp [s1 x hx]) (fun z hz => by
          have e : op (cst 1) S (fun y => ((R * σ y : ℝ) : ℂ)) z =
              (R : ℂ) * ∑ s ∈ S, (σ s : ℂ) * K (cst 1) z s := by
            rw [op, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by push_cast; ring
          rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
          have := mul_le_mul_of_nonneg_left (c1 z hz).le hR.le
          rwa [mul_inv_cancel₀ hR.ne'] at this) (fun j hj => by
          have e : ∑ s ∈ S, (σ s : ℂ) *
              (if dst j.1 s ≤ 2 ^ j.2 then ((1 / 2 ^ j.2 : ℝ) : ℂ) else 0) =
              ((bm S σ j.1 (2 ^ j.2) / 2 ^ j.2 : ℝ) : ℂ) := by
            rw [bm, ms, Finset.sum_filter, Finset.sum_div, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> push_cast <;> ring
          have e2 : bm S (fun x => R * σ x) j.1 (2 ^ j.2) = R * bm S σ j.1 (2 ^ j.2) := by
            simp only [bm, ms, Finset.mul_sum]
          have := c2 j hj
          rw [e, Complex.norm_real] at this
          have h3 := (le_abs_self _).trans this.le
          rw [div_le_iff₀ (by positivity)] at h3
          have h4 := mul_le_mul_of_nonneg_left h3 hR.le
          rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h4
          rwa [e2])
      rw [← Finset.mul_sum, s2, mul_one, hRdef] at this
      have : 0 < C * kap S := by positivity
      linarith)
  refine ⟨Λ, fun z => (R : ℂ) * (-l z), J, fun j => R * ‖τ j‖,
    fun j => mul_nonneg hR.le (norm_nonneg _), ?_, fun s hs => ?_⟩
  · have e : l1 Λ (fun z => (R : ℂ) * (-l z)) = R * ∑ z ∈ Λ, ‖l z‖ := by
      rw [l1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [e, ← Finset.mul_sum, ← mul_add]
    have := mul_le_mul_of_nonneg_left h1 hR.le
    linarith
  · have h3 := mul_le_mul_of_nonneg_left (h2 s hs) hR.le
    rw [mul_inv_cancel₀ hR.ne', mul_add] at h3
    refine h3.trans (le_of_eq ?_)
    congr 1
    · have e : op (cst 1) Λ (fun z => (R : ℂ) * (-l z)) s =
          (R : ℂ) * ∑ z ∈ Λ, l z * K (cst 1) z s := by
        rw [op, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [ker_antisymm _ s y]; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dst_comm s]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        ring
      · simp

end

/-! ### The covering -/

section

private theorem cover_real {d ℓ D : ℝ} (hℓ : 1 ≤ ℓ) (hd : ℓ ≤ d) (hD : 0 < D)
    (hDd : D ≤ d + 7016 * ℓ) :
    d * |1 / (d ^ 2 + 1 * 1) - 1 / (d ^ 2 + 5000 * ℓ * (5000 * ℓ))| ≤ 200000000 * ℓ / D ^ 2 := by
  have hd0 : 0 < d := by linarith
  have h1 : 1 / (d ^ 2 + 5000 * ℓ * (5000 * ℓ)) ≤ 1 / (d ^ 2 + 1 * 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [abs_of_nonneg (by linarith)]
  have e : d * (1 / (d ^ 2 + 1 * 1) - 1 / (d ^ 2 + 5000 * ℓ * (5000 * ℓ))) =
      d * (25000000 * ℓ ^ 2 - 1) / ((d ^ 2 + 1) * (d ^ 2 + 25000000 * ℓ ^ 2)) := by
    have : d ^ 2 + 1 ≠ 0 := by positivity
    have : d ^ 2 + 25000000 * ℓ ^ 2 ≠ 0 := by positivity
    have e1 : d ^ 2 + 5000 * ℓ * (5000 * ℓ) = d ^ 2 + 25000000 * ℓ ^ 2 := by ring
    rw [e1, one_mul]
    field_simp
    ring
  rw [e]
  have h2 : d * (25000000 * ℓ ^ 2 - 1) / ((d ^ 2 + 1) * (d ^ 2 + 25000000 * ℓ ^ 2)) ≤
      25000000 * ℓ / (d ^ 2 + 25000000 * ℓ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : d * (25000000 * ℓ ^ 2 - 1) ≤ 25000000 * ℓ * (d ^ 2 + 1) := by
      have : d * ℓ * ℓ ≤ d * ℓ * d := by gcongr
      nlinarith
    calc _ ≤ 25000000 * ℓ * (d ^ 2 + 1) * (d ^ 2 + 25000000 * ℓ ^ 2) := by gcongr
      _ = _ := by ring
  refine h2.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : D ^ 2 ≤ 8 * (d ^ 2 + 25000000 * ℓ ^ 2) := by
    have : D ^ 2 ≤ (d + 7016 * ℓ) ^ 2 := by gcongr
    nlinarith [sq_nonneg (d - 7016 * ℓ), sq_nonneg ℓ, sq_nonneg d]
  calc _ ≤ 25000000 * ℓ * (8 * (d ^ 2 + 25000000 * ℓ ^ 2)) := by gcongr
    _ = _ := by ring

private theorem cover_K_eq (r : ℝ) (x y : P) :
    K (cst r) x y = conj (c x - c y) * ((1 / (dst x y ^ 2 + r * r) : ℝ) : ℂ) := by
  simp only [K, cst]
  push_cast
  ring

private theorem cover_ptw : ∃ C > 0, ∀ (s z y : P) (ℓ : ℝ), 1 ≤ ℓ → dst s z ≤ 2016 * ℓ →
    (y = s ∨ ℓ ≤ dst s y) →
    ‖K (cst 1) s y - K (cst (5000 * ℓ)) z y‖ ≤ C * ℓ / (dst z y + 5000 * ℓ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ker_reg
  refine ⟨200000000 + 2016 * C, by positivity, fun s z y ℓ hℓ hsz hy => ?_⟩
  have hr := h (cst (5000 * ℓ)) (lip_cst (by linarith)) y z s
    (by rw [dst_comm z s]; have := dst_nonneg y z; simp only [cst]; linarith)
  have hD : 0 < dst z y + 5000 * ℓ := by have := dst_nonneg z y; linarith
  have hr' : ‖K (cst (5000 * ℓ)) s y - K (cst (5000 * ℓ)) z y‖ ≤
      2016 * C * ℓ / (dst z y + 5000 * ℓ) ^ 2 := by
    rw [ker_antisymm _ y s, ker_antisymm _ y z, ← norm_neg]
    have e : -(-K (cst (5000 * ℓ)) y s - -K (cst (5000 * ℓ)) y z) =
      -(K (cst (5000 * ℓ)) y z - K (cst (5000 * ℓ)) y s) := by ring
    rw [e, norm_neg]
    refine hr.trans ?_
    rw [dst_comm y z, dst_comm z s]
    simp only [cst]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc C * dst s z ≤ C * (2016 * ℓ) := by gcongr
      _ = 2016 * C * ℓ := by ring
  have h1 : ‖K (cst 1) s y - K (cst (5000 * ℓ)) s y‖ ≤
      200000000 * ℓ / (dst z y + 5000 * ℓ) ^ 2 := by
    rcases hy with rfl | hy
    · simp only [K, sub_self, map_zero, zero_div, norm_zero]
      positivity
    · rw [cover_K_eq, cover_K_eq, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, RCLike.norm_conj]
      change dst s y * _ ≤ _
      refine cover_real hℓ hy hD ?_
      have := dst_tri z s y
      rw [dst_comm z s] at this
      linarith
  calc _ = ‖(K (cst 1) s y - K (cst (5000 * ℓ)) s y) +
        (K (cst (5000 * ℓ)) s y - K (cst (5000 * ℓ)) z y)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 hr'
    _ = _ := by ring

private theorem cover_ptw2 (s z y : P) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hsz : dst s z ≤ 2016 * ℓ)
    (hy : dst s y ≤ 26 * ℓ) :
    ‖K (cst (5000 * ℓ)) z y‖ ≤ 14084 * ℓ / (dst z y + 5000 * ℓ) ^ 2 := by
  have hD : 0 < dst z y + 5000 * ℓ := by have := dst_nonneg z y; linarith
  refine (ker_size (lip_cst (by linarith)) z y).trans ?_
  simp only [cst]
  rw [div_le_div_iff₀ hD (by positivity)]
  have h1 : dst z y + 5000 * ℓ ≤ 7042 * ℓ := by
    have := dst_tri z s y
    rw [dst_comm z s] at this
    linarith
  calc 2 * (dst z y + 5000 * ℓ) ^ 2 = 2 * (dst z y + 5000 * ℓ) * (dst z y + 5000 * ℓ) := by ring
    _ ≤ 2 * (7042 * ℓ) * (dst z y + 5000 * ℓ) := by gcongr
    _ = _ := by ring

/-- the part of the potential away from `U` is small at points `s` near a point `z` of `𝒢` -/
private theorem cover_far : ∃ C > 0, ∀ (Λ : Finset P) (l : P → ℂ) (t : ℝ) (s z : P) (ℓ : ℝ)
    (U : P → Prop) [DecidablePred U], 0 ≤ t → 1 ≤ ℓ → dst s z ≤ 2016 * ℓ →
    (∀ r, 1 ≤ r → ‖op (cst r) Λ l z‖ ≤ t) →
    (∀ r, 1 ≤ r → bm Λ (fun y => ‖l y‖) z r ≤ t * r) →
    (∀ y, U y → dst s y ≤ 26 * ℓ) → (∀ y, ¬ U y → y = s ∨ ℓ ≤ dst s y) →
    ‖∑ y ∈ Λ with ¬ U y, K (cst 1) s y * l y‖ ≤ C * t := by
  obtain ⟨C, hC, h⟩ := cover_ptw
  refine ⟨1 + (C + 14084), by positivity, fun Λ l t s z ℓ U _ ht hℓ hsz h1 h2 hU hU' => ?_⟩
  have hR : (0 : ℝ) < 5000 * ℓ := by linarith
  have e : ∑ y ∈ Λ with ¬ U y, K (cst 1) s y * l y = op (cst (5000 * ℓ)) Λ l z +
      ∑ y ∈ Λ, ((if ¬ U y then K (cst 1) s y else 0) - K (cst (5000 * ℓ)) z y) * l y := by
    rw [Finset.sum_filter, op, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have hp : ∀ y, ‖(if ¬ U y then K (cst 1) s y else 0) - K (cst (5000 * ℓ)) z y‖ ≤
      (C + 14084) * ℓ / (dst z y + 5000 * ℓ) ^ 2 := by
    intro y
    have hD : 0 < dst z y + 5000 * ℓ := by have := dst_nonneg z y; linarith
    by_cases hy : U y
    · rw [ite_eq_right (not_not.2 hy), zero_sub, norm_neg]
      refine (cover_ptw2 s z y ℓ hℓ hsz (hU y hy)).trans ?_
      gcongr
      linarith
    · rw [ite_eq_left hy]
      refine (h s z y ℓ hℓ hsz (hU' y hy)).trans ?_
      gcongr
      linarith
  have hs := pois_sum (F := Λ) (m := fun y => ‖l y‖) (fun y => norm_nonneg _) (x := z) hR ht
    (fun r hr => h2 r (by linarith))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖∑ y ∈ Λ, ((if ¬ U y then K (cst 1) s y else 0) - K (cst (5000 * ℓ)) z y) * l y‖ ≤
      (C + 14084) * t := by
    calc _ ≤ ∑ y ∈ Λ, (C + 14084) * ℓ * (‖l y‖ / (dst z y + 5000 * ℓ) ^ 2) := by
          refine norm_sum_le_of_le _ fun y _ => ?_
          rw [norm_mul]
          calc _ ≤ (C + 14084) * ℓ / (dst z y + 5000 * ℓ) ^ 2 * ‖l y‖ := by gcongr; exact hp y
            _ = _ := by ring
      _ = (C + 14084) * ℓ * ∑ y ∈ Λ, ‖l y‖ / (dst z y + 5000 * ℓ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (C + 14084) * ℓ * (16 * t / (5000 * ℓ)) := by gcongr
      _ = (C + 14084) * t * (16 / 5000) := by field_simp
      _ ≤ (C + 14084) * t * 1 := by gcongr; norm_num
      _ = _ := by ring
  have := h1 (5000 * ℓ) (by linarith)
  linarith

/-- same for the ball potentials -/
private theorem cover_far2 (J : Finset (P × ℕ)) (τ : P × ℕ → ℝ) (t : ℝ) (s z : P) (ℓ : ℝ)
    (U : P → Prop) [DecidablePred U] (hτ : ∀ j, 0 ≤ τ j) (hsz : dst s z ≤ 2016 * ℓ)
    (hU : ∀ y, ¬ U y → ∀ i : ℕ, dst s y ≤ 2 ^ i → ℓ ≤ 2 ^ i)
    (h : ∑ j ∈ J, (if dst z j.1 ≤ 6000 * 2 ^ j.2 then τ j / 2 ^ j.2 else 0) ≤ t) :
    ∑ j ∈ J with ¬ U j.1, (if dst s j.1 ≤ 2 ^ j.2 then τ j / 2 ^ j.2 else 0) ≤ t := by
  refine le_trans ?_ h
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : 0 ≤ τ j / 2 ^ j.2 := div_nonneg (hτ j) (by positivity)
  by_cases h1 : ¬ U j.1 ∧ dst s j.1 ≤ 2 ^ j.2
  · have a := hU _ h1.1 _ h1.2
    have b := dst_tri z s j.1
    rw [dst_comm z s] at b
    have h0 : (0 : ℝ) < 2 ^ j.2 := by positivity
    have h3 : dst z j.1 ≤ 6000 * 2 ^ j.2 := by linarith [h1.2]
    rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left h3]
  · have e : (if ¬ U j.1 then (if dst s j.1 ≤ 2 ^ j.2 then τ j / 2 ^ j.2 else 0) else 0) = 0 := by
      rw [← ite_and, ite_eq_right h1]
    rw [e]
    split_ifs
    · exact hj
    · exact le_rfl

private theorem cover_box (x : P) (r : ℝ) : ∃ F : Finset P, ∀ y, y ∈ F ↔ dst x y ≤ r := by
  have h : {y : P | dst x y ≤ r}.Finite := by
    refine (Finset.finite_toSet (Finset.Icc (x.1 - ⌈r⌉) (x.1 + ⌈r⌉) ×ˢ
      Finset.Icc (x.2 - ⌈r⌉) (x.2 + ⌈r⌉))).subset fun y hy => ?_
    obtain ⟨h1, h2, -⟩ := dst_coord x y
    have h3 := (h1.trans hy).trans (Int.le_ceil r)
    have h4 := (h2.trans hy).trans (Int.le_ceil r)
    have h5 : |x.1 - y.1| ≤ ⌈r⌉ := by exact_mod_cast h3
    have h6 : |x.2 - y.2| ≤ ⌈r⌉ := by exact_mod_cast h4
    rw [abs_le] at h5 h6
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  exact ⟨h.toFinset, fun y => by simp⟩

/-- the potential at `s` comes from `U` -/
private theorem cover_key : ∃ C > 0, ∀ (Λ : Finset P) (l : P → ℂ) (J : Finset (P × ℕ))
    (τ : P × ℕ → ℝ) (t : ℝ) (s z : P) (ℓ : ℝ) (U : P → Prop) [DecidablePred U], 0 ≤ t →
    (∀ j, 0 ≤ τ j) → 1 ≤ ℓ → dst s z ≤ 2016 * ℓ → ¬ bad Λ l J τ 6000 t z →
    (∀ y, U y → dst s y ≤ 26 * ℓ) → (∀ y, ¬ U y → y = s ∨ ℓ ≤ dst s y) →
    (∀ y, ¬ U y → ∀ i : ℕ, dst s y ≤ 2 ^ i → ℓ ≤ 2 ^ i) →
    1 ≤ ‖op (cst 1) Λ l s‖ + ∑ j ∈ J, (if dst s j.1 ≤ 2 ^ j.2 then τ j / 2 ^ j.2 else 0) →
    1 - C * t ≤ ‖op (cst 1) (Λ.filter U) l s‖ +
      ∑ j ∈ J with U j.1, (if dst s j.1 ≤ 2 ^ j.2 then τ j / 2 ^ j.2 else 0) := by
  obtain ⟨C, hC, h⟩ := cover_far
  refine ⟨C + 1, by positivity, fun Λ l J τ t s z ℓ U _ ht hτ hℓ hsz hb hU hU' hU2 h1 => ?_⟩
  simp only [bad, not_or, not_exists, not_and, not_lt] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  have a1 := h Λ l t s z ℓ U ht hℓ hsz b1 b2 hU hU'
  have a2 := cover_far2 J τ t s z ℓ U hτ hsz hU2 b3
  have e1 : op (cst 1) Λ l s = op (cst 1) (Λ.filter U) l s +
      ∑ y ∈ Λ with ¬ U y, K (cst 1) s y * l y := by
    simp only [op]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have e2 := Finset.sum_filter_add_sum_filter_not J (fun j => U j.1)
    (fun j => if dst s j.1 ≤ 2 ^ j.2 then τ j / 2 ^ j.2 else 0)
  have a3 := norm_add_le (op (cst 1) (Λ.filter U) l s)
    (∑ y ∈ Λ with ¬ U y, K (cst 1) s y * l y)
  rw [← e1] at a3
  linarith

private theorem cover_sum {ι : Type*} (I : Finset P) (A : Finset ι) (f : ι → ℝ) (p : P → ι → Prop)
    [∀ i, DecidablePred fun x => p x i] (N : ℕ) (hf : ∀ i, 0 ≤ f i)
    (hN : ∀ i, (Finset.card {x ∈ I | p x i}) ≤ N) :
    ∑ x ∈ I, ∑ i ∈ A with p x i, f i ≤ N * ∑ i ∈ A, f i := by
  calc _ = ∑ i ∈ A, ∑ x ∈ I with p x i, f i := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
    _ = ∑ i ∈ A, (Finset.card {x ∈ I | p x i} : ℝ) * f i := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ A, (N : ℝ) * f i := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hf i)
        exact_mod_cast hN i
    _ = _ := by rw [Finset.mul_sum]

/-- capacity of the part of `S` near one tile -/
private theorem cover_near : ∃ t : ℝ, 0 < t ∧ ∃ C > 0, ∀ (S Λ : Finset P) (l : P → ℂ)
    (J : Finset (P × ℕ)) (τ : P × ℕ → ℝ) (lev : P → ℕ), (∀ j, 0 ≤ τ j) →
    (∀ s ∈ S, 1 ≤ ‖op (cst 1) Λ l s‖ +
      ∑ j ∈ J, (if dst s j.1 ≤ 2 ^ j.2 then τ j / 2 ^ j.2 else 0)) →
    (∀ x, ∃ z, ¬ bad Λ l J τ 6000 t z ∧ dst x z ≤ 2010 * 2 ^ lev x) →
    (∀ x, ∀ s ∈ S, lev x = 0 → dst x s ≤ 20 → bad Λ l J τ 6000 t x) ∧
    ∀ x, kap (near S lev x) ≤ C * (∑ y ∈ Λ with dst x y ≤ 20 * 2 ^ lev x, ‖l y‖ +
      ∑ j ∈ J with dst x j.1 ≤ 20 * 2 ^ lev x, τ j) := by
  obtain ⟨C, hC, h⟩ := cover_key
  obtain ⟨C1, hC1, hpot⟩ := kap_pot 1 le_rfl
  refine ⟨1 / (2 * C), by positivity, 8 * C1, by positivity,
    fun S Λ l J τ lev hτ hS hz => ⟨fun x s hs _ hxs => ?_, fun x => ?_⟩⟩
  · by_contra hb
    have := h Λ l J τ (1 / (2 * C)) s x 1 (fun _ => False) (by positivity) hτ le_rfl
      (by rw [dst_comm]; linarith) hb (fun _ h => h.elim)
      (fun y _ => by
        by_cases hy : y = s
        · exact Or.inl hy
        · exact Or.inr (dst_one (Ne.symm hy)))
      (fun y _ i _ => one_le_pow₀ (by norm_num)) (hS s hs)
    have e : C * (1 / (2 * C)) = 1 / 2 := by field_simp
    rw [e] at this
    simp [op] at this
    norm_num at this
  · obtain ⟨z, hz1, hz2⟩ := hz x
    have hℓ : (1 : ℝ) ≤ 2 ^ lev x := one_le_pow₀ (by norm_num)
    have hp := hpot (near S lev x) (Λ.filter fun y => dst x y ≤ 20 * 2 ^ lev x) l
      (J.filter fun j => dst x j.1 ≤ 20 * 2 ^ lev x) τ (1 / 8) (by norm_num) hτ ?_
    · simp only [l1] at hp
      linarith
    · intro s hs
      simp only [near, Finset.mem_filter] at hs
      obtain ⟨hs, y, hy, hys⟩ := hs
      simp only [tile, Prod.mk.injEq] at hy
      have hyx : dst x y ≤ 2 * 2 ^ lev x := by
        refine dst_of_q (w := 0) ?_
        rw [← hy.2, hy.1]
      have hxs : dst x s ≤ 6 * 2 ^ lev x := by linarith [dst_tri x y s]
      have hU1 : ∀ v, ¬ dst x v ≤ 20 * 2 ^ lev x → 14 * 2 ^ lev x ≤ dst s v := fun v hv => by
        linarith [dst_tri x s v]
      have := h Λ l J τ (1 / (2 * C)) s z (2 ^ lev x) (fun y => dst x y ≤ 20 * 2 ^ lev x)
        (by positivity) hτ hℓ (by linarith [dst_tri s x z, dst_comm s x]) hz1
        (fun v hv => by linarith [dst_tri s x v, dst_comm s x])
        (fun v hv => Or.inr (by linarith [hU1 v hv]))
        (fun v hv i hi => by linarith [hU1 v hv]) (hS s hs)
      have e : C * (1 / (2 * C)) = 1 / 2 := by field_simp
      rw [e] at this
      by_cases h8 : 1 / 8 < ‖op (cst 1) (Λ.filter fun y => dst x y ≤ 20 * 2 ^ lev x) l s‖
      · exact Or.inl ⟨1, le_rfl, h8⟩
      · refine Or.inr (Or.inr ?_)
        simp only [one_mul]
        linarith

private theorem cover : ∃ C ≥ 1, ∀ S : Finset P, S.Nonempty → ∃ lev : P → ℕ, Wh lev ∧
    (∀ x, ∀ s ∈ S, dst x s ≤ 20 * 2 ^ lev x → 2 ^ lev x ≤ C * kap S) ∧
    (∀ F : Finset P, (∀ x ∈ F, ∃ s ∈ S, dst x s ≤ 20 * 2 ^ lev x) → kap F ≤ C * kap S) ∧
    ∀ I : Finset P, Set.InjOn (tile lev) I → ∑ x ∈ I, kap (near S lev x) ≤ C * kap S := by
  obtain ⟨C0, hC0, hdual⟩ := dualp
  obtain ⟨t, ht, C1, hC1, hnear⟩ := cover_near
  obtain ⟨Cb, hCb, hball⟩ := kap_ball
  obtain ⟨Cp, hCp, hpot⟩ := kap_pot 6000 (by norm_num)
  obtain ⟨Co, hover⟩ := overlap
  refine ⟨1 + (Cb * (Cp * C0 / t) + Cp * C0 / t + C1 * (Co * C0)), by
    have : 0 ≤ Cb * (Cp * C0 / t) + Cp * C0 / t + C1 * (Co * C0) := by positivity
    linarith, fun S hS => ?_⟩
  obtain ⟨Λ, l, J, τ, hτ, hT, hs⟩ := hdual S hS
  have hk1 := one_le_kap hS
  have hk0 : 0 ≤ kap S := kap_nonneg S
  have hb1 : ∀ F : Finset P, (∀ z ∈ F, bad Λ l J τ 6000 t z) → kap F ≤ Cp * C0 / t * kap S := by
    intro F hF
    have := (hpot F Λ l J τ t ht hτ hF).trans (mul_le_mul_of_nonneg_left hT hCp.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith
  have hb2 : ∀ (x : P) (r : ℝ), 1 ≤ r → (∀ y, dst x y ≤ r → bad Λ l J τ 6000 t y) →
      r ≤ Cb * (Cp * C0 / t) * kap S := by
    intro x r hr hx
    obtain ⟨F, hF⟩ := cover_box x r
    have h1 := hball F x r hr fun y hy => (hF y).2 hy
    have h2 := hb1 F fun z hz => hx z ((hF z).1 hz)
    calc r ≤ Cb * kap F := h1
      _ ≤ Cb * (Cp * C0 / t * kap S) := by gcongr
      _ = _ := by ring
  have hG : {z | ¬ bad Λ l J τ 6000 t z}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
    have h1 : 0 ≤ Cb * (Cp * C0 / t) * kap S := by positivity
    have := hb2 0 (Cb * (Cp * C0 / t) * kap S + 1) (by linarith) fun y _ => not_not.1 (hne y)
    linarith
  obtain ⟨lev, hW, hl1, hl2⟩ := whitney _ hG
  obtain ⟨n1, n2⟩ := hnear S Λ l J τ lev hτ hs hl2
  have hp1 : 0 ≤ Cb * (Cp * C0 / t) * kap S := by positivity
  have hp2 : 0 ≤ Cp * C0 / t * kap S := by positivity
  have hp3 : 0 ≤ C1 * (Co * C0) * kap S := by positivity
  refine ⟨lev, hW, fun x s hs hxs => ?_, fun F hF => ?_, fun I hI => ?_⟩
  · have : (2 : ℝ) ^ lev x ≤ kap S + Cb * (Cp * C0 / t) * kap S := by
      rcases hl1 x with h0 | h0
      · rw [h0, pow_zero]
        linarith
      · have := hb2 x (2 ^ lev x) (one_le_pow₀ (by norm_num)) fun y hy => by
          by_contra hy'
          have h3 := h0 y hy'
          have : (0 : ℝ) < 2 ^ lev x := by positivity
          linarith
        linarith
    linarith
  · have := hb1 F fun x hx => by
      obtain ⟨s, hs, hxs⟩ := hF x hx
      rcases hl1 x with h0 | h0
      · refine n1 x s hs h0 ?_
        rw [h0] at hxs
        linarith
      · by_contra hx'
        have h3 := h0 x hx'
        have h4 : (0 : ℝ) < 2 ^ lev x := by positivity
        have h5 : dst x x = 0 := by simp [dst]
        linarith
    linarith
  · have hc : ∀ y, (Finset.card {x ∈ I | dst x y ≤ 20 * 2 ^ lev x}) ≤ Co := fun y => by
      refine (Finset.card_le_card fun x hx => ?_).trans (hover lev hW I hI y)
      rw [Finset.mem_filter] at hx ⊢
      have : (0 : ℝ) < 2 ^ lev x := by positivity
      exact ⟨hx.1, by linarith [hx.2]⟩
    have s1 := cover_sum I Λ (fun y => ‖l y‖) (fun x y => dst x y ≤ 20 * 2 ^ lev x) Co
      (fun y => norm_nonneg _) hc
    have s2 := cover_sum I J τ (fun x j => dst x j.1 ≤ 20 * 2 ^ lev x) Co hτ fun j => hc j.1
    have : ∑ x ∈ I, kap (near S lev x) ≤ C1 * (Co * C0) * kap S := by
      calc _ ≤ ∑ x ∈ I, C1 * (∑ y ∈ Λ with dst x y ≤ 20 * 2 ^ lev x, ‖l y‖ +
            ∑ j ∈ J with dst x j.1 ≤ 20 * 2 ^ lev x, τ j) := Finset.sum_le_sum fun x _ => n2 x
        _ = C1 * (∑ x ∈ I, ∑ y ∈ Λ with dst x y ≤ 20 * 2 ^ lev x, ‖l y‖ +
            ∑ x ∈ I, ∑ j ∈ J with dst x j.1 ≤ 20 * 2 ^ lev x, τ j) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ C1 * (Co * ∑ y ∈ Λ, ‖l y‖ + Co * ∑ j ∈ J, τ j) := by gcongr
        _ = C1 * (Co * (l1 Λ l + ∑ j ∈ J, τ j)) := by rw [l1]; ring
        _ ≤ C1 * (Co * (C0 * kap S)) := by gcongr
        _ = _ := by ring
    linarith

end

/-! ### A partition of unity -/

section

/-- one-dimensional bump -/
private def pou_beta : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 13 / 20, by norm_num, by norm_num⟩

private theorem pou_beta_zero {s : ℝ} (h : pou_beta s ≠ 0) : -(3 / 20) ≤ s ∧ s ≤ 23 / 20 := by
  have h1 : s ∈ Function.support pou_beta := h
  rw [pou_beta.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h1
  have h2 : pou_beta.rOut = 13 / 20 := rfl
  rw [h2] at h1
  constructor <;> linarith [h1.1, h1.2]

private theorem pou_beta_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : pou_beta s = 1 := by
  apply pou_beta.one_of_mem_closedBall
  have h2 : pou_beta.rIn = 1 / 2 := rfl
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le, h2]
  constructor <;> linarith

private theorem pou_beta_lip : ∃ M : ℝ≥0, LipschitzWith M pou_beta :=
  ⟨_, (pou_beta.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    pou_beta.hasCompactSupport one_ne_zero |>.choose_spec⟩

private def pou_u (s : ℝ) (k : ℕ) (a : ℤ) : ℝ := (s + 1 / 2) / 2 ^ k - a

/-- two-dimensional bump of the square `t` -/
private def pou_phi (t : ℕ × P) (z : ℂ) : ℝ :=
  pou_beta (pou_u z.re t.1 t.2.1) * pou_beta (pou_u z.im t.1 t.2.2)

private theorem pou_phi_smooth (t : ℕ × P) : ContDiff ℝ 2 (pou_phi t) := by
  have hr : ContDiff ℝ 2 (fun z : ℂ => pou_u z.re t.1 t.2.1) :=
    ((Complex.reCLM.contDiff.add contDiff_const).div_const _).sub contDiff_const
  have hi : ContDiff ℝ 2 (fun z : ℂ => pou_u z.im t.1 t.2.2) :=
    ((Complex.imCLM.contDiff.add contDiff_const).div_const _).sub contDiff_const
  exact (pou_beta.contDiff.comp hr).mul (pou_beta.contDiff.comp hi)

private theorem pou_phi_nonneg (t : ℕ × P) (z : ℂ) : 0 ≤ pou_phi t z :=
  mul_nonneg pou_beta.nonneg pou_beta.nonneg

private theorem pou_phi_le (t : ℕ × P) (z : ℂ) : pou_phi t z ≤ 1 :=
  (mul_le_of_le_one_right pou_beta.nonneg pou_beta.le_one).trans pou_beta.le_one

private theorem pou_u_sub (s s' : ℝ) (k : ℕ) (a : ℤ) :
    |pou_u s k a - pou_u s' k a| = |s - s'| / 2 ^ k := by
  have h : pou_u s k a - pou_u s' k a = (s - s') / 2 ^ k := by unfold pou_u; ring
  rw [h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]

private theorem pou_mul_sub {p q p' q' : ℝ} (hq : |q| ≤ 1) (hp : |p'| ≤ 1) :
    |p * q - p' * q'| ≤ |p - p'| + |q - q'| := by
  have h : p * q - p' * q' = (p - p') * q + p' * (q - q') := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hq)
    (mul_le_of_le_one_left (abs_nonneg _) hp)

private theorem pou_beta_abs (s : ℝ) : |pou_beta s| ≤ 1 := by
  rw [abs_of_nonneg pou_beta.nonneg]; exact pou_beta.le_one

private theorem pou_phi_lip : ∃ M : ℝ, 0 ≤ M ∧ ∀ t z, ‖fderiv ℝ (pou_phi t) z‖ ≤ M / 2 ^ t.1 := by
  obtain ⟨M, hM⟩ := pou_beta_lip
  have hb : ∀ s s', |pou_beta s - pou_beta s'| ≤ M * |s - s'| := fun s s' => by
    simpa [Real.dist_eq] using hM.dist_le_mul s s'
  refine ⟨2 * M, by positivity, fun t z => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ t.1 := by positivity
  have hC : (0 : ℝ) ≤ 2 * M / 2 ^ t.1 := by positivity
  have hl : LipschitzWith ⟨2 * M / 2 ^ t.1, hC⟩ (pou_phi t) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [Real.dist_eq, dist_eq_norm]
    refine (pou_mul_sub (pou_beta_abs _) (pou_beta_abs _)).trans ?_
    have e1 := hb (pou_u z.re t.1 t.2.1) (pou_u w.re t.1 t.2.1)
    have e2 := hb (pou_u z.im t.1 t.2.2) (pou_u w.im t.1 t.2.2)
    rw [pou_u_sub] at e1 e2
    have f1 : |z.re - w.re| ≤ ‖z - w‖ := by simpa using Complex.abs_re_le_norm (z - w)
    have f2 : |z.im - w.im| ≤ ‖z - w‖ := by simpa using Complex.abs_im_le_norm (z - w)
    have g1 : M * (|z.re - w.re| / 2 ^ t.1) ≤ M * (‖z - w‖ / 2 ^ t.1) := by gcongr
    have g2 : M * (|z.im - w.im| / 2 ^ t.1) ≤ M * (‖z - w‖ / 2 ^ t.1) := by gcongr
    calc _ ≤ M * (‖z - w‖ / 2 ^ t.1) + M * (‖z - w‖ / 2 ^ t.1) :=
          add_le_add (e1.trans g1) (e2.trans g2)
      _ = 2 * M / 2 ^ t.1 * ‖z - w‖ := by ring
  exact norm_fderiv_le_of_lipschitz ℝ hl

/-- one-dimensional nearest grid point in an interval -/
private theorem pou_near1 (s : ℝ) (k : ℕ) (a : ℤ) (h0 : -(3 / 20) ≤ pou_u s k a)
    (h1 : pou_u s k a ≤ 23 / 20) : ∃ n : ℤ, n / 2 ^ k = a ∧ |s - n| ≤ 13 / 20 * 2 ^ k := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2z : (0 : ℤ) < 2 ^ k := by positivity
  have e : s + 1 / 2 = (pou_u s k a + a) * 2 ^ k := by unfold pou_u; field_simp; ring
  have l0 : ((a : ℝ) - 3 / 20) * 2 ^ k ≤ s + 1 / 2 := by
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have l1 : s + 1 / 2 ≤ ((a : ℝ) + 23 / 20) * 2 ^ k := by
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have r0 := abs_le.1 (abs_sub_round s)
  have key : ∀ n : ℤ, a * 2 ^ k ≤ n → n < (a + 1) * 2 ^ k → n / 2 ^ k = a := fun n p1 p2 =>
    le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul h2z).2 p2))
      ((Int.le_ediv_iff_mul_le h2z).2 p1)
  rcases lt_or_ge (round s) (a * 2 ^ k) with p | p
  · refine ⟨a * 2 ^ k, key _ le_rfl (by linarith), ?_⟩
    have p' : (round s : ℝ) + 1 ≤ a * 2 ^ k := by exact_mod_cast p
    push_cast
    rw [abs_le]
    constructor <;> linarith
  rcases lt_or_ge (round s) ((a + 1) * 2 ^ k) with p1 | p1
  · refine ⟨round s, key _ p p1, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨(a + 1) * 2 ^ k - 1, key _ (by linarith) (by linarith), ?_⟩
    have p' : ((a : ℝ) + 1) * 2 ^ k ≤ round s := by exact_mod_cast p1
    push_cast
    rw [abs_le]
    constructor <;> linarith

private theorem pou_near {lev : P → ℕ} (h : Wh lev) (x : P) (z : ℂ)
    (h1 : -(3 / 20) ≤ pou_u z.re (tile lev x).1 (tile lev x).2.1 ∧
      pou_u z.re (tile lev x).1 (tile lev x).2.1 ≤ 23 / 20)
    (h2 : -(3 / 20) ≤ pou_u z.im (tile lev x).1 (tile lev x).2.2 ∧
      pou_u z.im (tile lev x).1 (tile lev x).2.2 ≤ 23 / 20) :
    ∃ y, tile lev y = tile lev x ∧ ‖z - c y‖ ≤ 2 ^ lev x := by
  obtain ⟨n1, e1, f1⟩ := pou_near1 _ _ _ h1.1 h1.2
  obtain ⟨n2, e2, f2⟩ := pou_near1 _ _ _ h2.1 h2.2
  have hq : q 0 (lev x) (n1, n2) = q 0 (lev x) x := by
    have e1' : n1 / 2 ^ lev x = (q 0 (lev x) x).1 := e1
    have e2' : n2 / 2 ^ lev x = (q 0 (lev x) x).2 := e2
    refine Prod.ext ?_ ?_
    · rw [← e1']; simp [q]
    · rw [← e2']; simp [q]
  have hl := h.1 _ _ hq
  refine ⟨(n1, n2), by unfold tile; rw [hl, hq], ?_⟩
  have f1' : |(z - c (n1, n2)).re| ≤ 13 / 20 * 2 ^ lev x := f1
  have f2' : |(z - c (n1, n2)).im| ≤ 13 / 20 * 2 ^ lev x := f2
  have h2 : (0 : ℝ) < 2 ^ lev x := by positivity
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_iff.2 ⟨h2.le, ?_⟩
  have g1 := pow_le_pow_left₀ (abs_nonneg _) f1' 2
  have g2 := pow_le_pow_left₀ (abs_nonneg _) f2' 2
  rw [sq_abs, mul_pow] at g1 g2
  nlinarith [sq_nonneg ((2 : ℝ) ^ lev x)]

private theorem pou_near_supp {lev : P → ℕ} (h : Wh lev) (x : P) (z : ℂ)
    (hz : z ∈ tsupport (pou_phi (tile lev x))) :
    ∃ y, tile lev y = tile lev x ∧ ‖z - c y‖ ≤ 2 ^ lev x := by
  have hc : IsClosed {z : ℂ | (-(3 / 20) ≤ pou_u z.re (tile lev x).1 (tile lev x).2.1 ∧
      pou_u z.re (tile lev x).1 (tile lev x).2.1 ≤ 23 / 20) ∧
      (-(3 / 20) ≤ pou_u z.im (tile lev x).1 (tile lev x).2.2 ∧
      pou_u z.im (tile lev x).1 (tile lev x).2.2 ≤ 23 / 20)} := by
    have cr : Continuous (fun z : ℂ => pou_u z.re (tile lev x).1 (tile lev x).2.1) := by
      unfold pou_u; fun_prop
    have ci : Continuous (fun z : ℂ => pou_u z.im (tile lev x).1 (tile lev x).2.2) := by
      unfold pou_u; fun_prop
    exact ((isClosed_le continuous_const cr).inter (isClosed_le cr continuous_const)).inter
      ((isClosed_le continuous_const ci).inter (isClosed_le ci continuous_const))
  have hm := closure_minimal (s := Function.support (pou_phi (tile lev x))) (by
    intro w hw
    exact ⟨pou_beta_zero (left_ne_zero_of_mul hw), pou_beta_zero (right_ne_zero_of_mul hw)⟩) hc hz
  exact pou_near h x z hm.1 hm.2

/-- nearest grid point -/
private def pou_g (z : ℂ) : P := (round z.re, round z.im)

private theorem pou_g_dist (z : ℂ) : ‖z - c (pou_g z)‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |(z - c (pou_g z)).re| ≤ 1 / 2 := abs_sub_round z.re
  have h2 : |(z - c (pou_g z)).im| ≤ 1 / 2 := abs_sub_round z.im
  linarith

private theorem pou_u_g (s : ℝ) (k : ℕ) :
    0 ≤ pou_u s k (round s / 2 ^ k) ∧ pou_u s k (round s / 2 ^ k) ≤ 1 := by
  have r0 := abs_le.1 (abs_sub_round s)
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h2z : (0 : ℤ) < 2 ^ k := by positivity
  have p1 : round s / 2 ^ k * 2 ^ k ≤ round s := Int.ediv_mul_le _ h2z.ne'
  have p2 : round s + 1 ≤ (round s / 2 ^ k + 1) * 2 ^ k := Int.lt_ediv_add_one_mul_self _ h2z
  have p1' : ((round s / 2 ^ k : ℤ) : ℝ) * 2 ^ k ≤ round s := by exact_mod_cast p1
  have p2' : (round s : ℝ) + 1 ≤ (((round s / 2 ^ k : ℤ) : ℝ) + 1) * 2 ^ k := by exact_mod_cast p2
  unfold pou_u
  constructor
  · rw [sub_nonneg, le_div_iff₀ h2]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h2]; linarith

private theorem pou_phi_g (lev : P → ℕ) (z : ℂ) : pou_phi (tile lev (pou_g z)) z = 1 := by
  have h1 := pou_u_g z.re (lev (pou_g z))
  have h2 := pou_u_g z.im (lev (pou_g z))
  have e : tile lev (pou_g z) = (lev (pou_g z), (round z.re / 2 ^ lev (pou_g z),
      round z.im / 2 ^ lev (pou_g z))) := by simp [tile, q, pou_g]
  rw [e]
  unfold pou_phi
  rw [pou_beta_one h1.1 h1.2, pou_beta_one h2.1 h2.2, one_mul]

private theorem pou_lev {lev : P → ℕ} (h : Wh lev) {x : P} {z z0 : ℂ}
    (hx : ‖z - c x‖ ≤ 2 ^ lev x) (hz : ‖z - z0‖ < 1 / 2) :
    dst x (pou_g z0) ≤ 10 * 2 ^ lev x ∧ lev (pou_g z0) ≤ lev x + 1 ∧
      lev x ≤ lev (pou_g z0) + 1 := by
  have h1 := pou_g_dist z0
  have h3 : (1 : ℝ) ≤ 2 ^ lev x := one_le_pow₀ (by norm_num)
  have hd : dst x (pou_g z0) ≤ 10 * 2 ^ lev x := by
    have e : c x - c (pou_g z0) = (z - z0) - (z - c x) + (z0 - c (pou_g z0)) := by ring
    unfold dst
    rw [e]
    have := norm_add_le ((z - z0) - (z - c x)) (z0 - c (pou_g z0))
    have := norm_sub_le (z - z0) (z - c x)
    linarith
  exact ⟨hd, h.2 _ _ (hd.trans (by linarith))⟩

/-- locally only boundedly many tiles matter -/
private theorem pou_loc : ∃ N : ℕ, ∀ lev : P → ℕ, Wh lev → ∀ z0 : ℂ, ∃ I : Finset P,
    Set.InjOn (tile lev) I ∧ I.card ≤ N ∧ (∀ x ∈ I, lev (pou_g z0) ≤ lev x + 1) ∧
    ∀ z, ‖z - z0‖ < 1 / 2 → ∀ x, pou_phi (tile lev x) z ≠ 0 →
      ∃ y ∈ I, tile lev y = tile lev x := by
  classical
  obtain ⟨N, hN⟩ := overlap
  refine ⟨N, fun lev h z0 => ?_⟩
  set g := pou_g z0 with hg
  set R : ℤ := 10 * 2 ^ (lev g + 1) with hR
  set F : Finset P := {x ∈ Finset.Icc (g.1 - R) (g.1 + R) ×ˢ Finset.Icc (g.2 - R) (g.2 + R) |
    dst x g ≤ 10 * 2 ^ lev x} with hF
  obtain ⟨I, hIF, hinj, hI⟩ := reps h F
  have hd : ∀ x ∈ I, dst x g ≤ 10 * 2 ^ lev x := fun x hx => (Finset.mem_filter.1 (hIF hx)).2
  refine ⟨I, hinj, ?_, fun x hx => ?_, fun z hz x hx => ?_⟩
  · refine le_trans (Finset.card_le_card fun x hx => ?_) (hN lev h I hinj g)
    refine Finset.mem_filter.2 ⟨hx, (hd x hx).trans ?_⟩
    gcongr; norm_num
  · refine (h.2 x g ((hd x hx).trans ?_)).1
    gcongr; norm_num
  · obtain ⟨y, hy, hyz⟩ := pou_near_supp h x z (subset_tsupport _ hx)
    have hl : lev y = lev x := congrArg Prod.fst hy
    rw [← hl] at hyz
    obtain ⟨d1, -, d3⟩ := pou_lev h hyz hz
    have hyF : y ∈ F := by
      have hco := dst_coord y g
      have hle : dst y g ≤ (R : ℝ) := by
        refine d1.trans ?_
        rw [hR]; push_cast
        gcongr
        norm_num
      have c1 := abs_le.1 (hco.1.trans hle)
      have c2 := abs_le.1 (hco.2.1.trans hle)
      have c11 : -R ≤ y.1 - g.1 := by exact_mod_cast c1.1
      have c12 : y.1 - g.1 ≤ R := by exact_mod_cast c1.2
      have c21 : -R ≤ y.2 - g.2 := by exact_mod_cast c2.1
      have c22 : y.2 - g.2 ≤ R := by exact_mod_cast c2.2
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩,
        Finset.mem_Icc.2 ⟨?_, ?_⟩⟩, d1⟩ <;> linarith
    obtain ⟨w, hw, hwy⟩ := hI y hyF
    exact ⟨w, hw, hwy.trans hy⟩

open scoped Classical in
/-- the sum of all bumps -/
private def pou_Phi (lev : P → ℕ) (z : ℂ) : ℝ :=
  ∑ᶠ t : ℕ × P, if t ∈ Set.range (tile lev) then pou_phi t z else 0

private theorem pou_Phi_eq {lev : P → ℕ} {I : Finset P} (hI : Set.InjOn (tile lev) I) {z : ℂ}
    (h : ∀ x, pou_phi (tile lev x) z ≠ 0 → ∃ y ∈ I, tile lev y = tile lev x) :
    pou_Phi lev z = ∑ x ∈ I, pou_phi (tile lev x) z := by
  classical
  unfold pou_Phi
  rw [finsum_eq_sum_of_support_subset (s := I.image (tile lev)), Finset.sum_image hI]
  · exact Finset.sum_congr rfl fun x _ => ite_eq_left ⟨x, rfl⟩
  · intro t ht
    rw [Function.mem_support] at ht
    split_ifs at ht with h1
    · obtain ⟨x, rfl⟩ := h1
      obtain ⟨y, hy, e⟩ := h x ht
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, hy, e⟩)
    · exact absurd rfl ht

private theorem pou_Phi_loc : ∃ C : ℝ, 0 ≤ C ∧ ∀ lev : P → ℕ, Wh lev → ∀ z : ℂ,
    ContDiffAt ℝ 2 (pou_Phi lev) z ∧ 1 ≤ pou_Phi lev z ∧
    (∀ x, pou_phi (tile lev x) z ≤ pou_Phi lev z) ∧
    ‖fderiv ℝ (pou_Phi lev) z‖ ≤ C / 2 ^ lev (pou_g z) := by
  obtain ⟨N, hN⟩ := pou_loc
  obtain ⟨M, hM0, hM⟩ := pou_phi_lip
  refine ⟨N * (2 * M), by positivity, fun lev h z => ?_⟩
  obtain ⟨I, hinj, hcard, hlev, hI⟩ := hN lev h z
  have hev : pou_Phi lev =ᶠ[𝓝 z] fun w => ∑ x ∈ I, pou_phi (tile lev x) w := by
    filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    exact pou_Phi_eq hinj (hI w hw)
  have hle : ∀ x, pou_phi (tile lev x) z ≤ pou_Phi lev z := fun x => by
    rw [hev.eq_of_nhds]
    by_cases hx : pou_phi (tile lev x) z = 0
    · rw [hx]; exact Finset.sum_nonneg fun y _ => pou_phi_nonneg _ _
    · obtain ⟨y, hy, e⟩ := hI z (by simp) x hx
      rw [← e]
      exact Finset.single_le_sum (f := fun y => pou_phi (tile lev y) z)
        (fun y _ => pou_phi_nonneg _ _) hy
  refine ⟨?_, ?_, hle, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (ContDiff.sum fun x _ => pou_phi_smooth _).contDiffAt
  · rw [← pou_phi_g lev z]; exact hle _
  · rw [hev.fderiv_eq, fderiv_fun_sum fun x _ =>
      (pou_phi_smooth _).differentiable (by norm_num) z]
    have h1 : ∀ x ∈ I, ‖fderiv ℝ (pou_phi (tile lev x)) z‖ ≤ 2 * M / 2 ^ lev (pou_g z) := by
      intro x hx
      refine (hM _ _).trans ?_
      have e : (tile lev x).1 = lev x := rfl
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℝ) ^ lev (pou_g z) ≤ 2 ^ (lev x + 1) :=
        pow_le_pow_right₀ (by norm_num) (hlev x hx)
      calc M * 2 ^ lev (pou_g z) ≤ M * 2 ^ (lev x + 1) := by gcongr
        _ = 2 * M * 2 ^ lev x := by ring
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    gcongr

private def pou_psi (lev : P → ℕ) (x : P) (z : ℂ) : ℝ := pou_phi (tile lev x) z / pou_Phi lev z

private theorem pou_quot {f g : ℂ → ℝ} {z : ℂ} {A B : ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hg1 : 1 ≤ g z) (hf0 : 0 ≤ f z) (hfg : f z ≤ g z)
    (hA : ‖fderiv ℝ f z‖ ≤ A) (hB : ‖fderiv ℝ g z‖ ≤ B) :
    ‖fderiv ℝ (fun w => f w / g w) z‖ ≤ A + B := by
  have h0 : 0 < g z := zero_lt_one.trans_le hg1
  have hi := (hasDerivAt_inv h0.ne').comp_hasFDerivAt z hg.hasFDerivAt
  have e : (fun w => f w / g w) = f * ((fun y => y⁻¹) ∘ g) := by
    ext w; exact div_eq_mul_inv _ _
  rw [e, HasFDerivAt.fderiv (hf.hasFDerivAt.mul hi), add_comm A B]
  have h1 : f z * (g z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have h2 : (g z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [smul_smul, norm_smul, mul_neg, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hB
  · rw [norm_smul, Function.comp_apply, Real.norm_of_nonneg (inv_nonneg.2 h0.le : 0 ≤ (g z)⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hA

/-- `C²` partition of unity subordinate to the tiles -/
private theorem pou : ∃ C ≥ 1, ∀ lev : P → ℕ, Wh lev → ∃ ψ : P → ℂ → ℝ,
    (∀ x y, tile lev x = tile lev y → ψ x = ψ y) ∧ (∀ x, ContDiff ℝ 2 (ψ x)) ∧
    (∀ x z, 0 ≤ ψ x z ∧ ψ x z ≤ 1) ∧
    (∀ x, ∀ z ∈ tsupport (ψ x), ∃ y, tile lev y = tile lev x ∧ ‖z - c y‖ ≤ 2 ^ lev x) ∧
    (∀ x z, ‖fderiv ℝ (ψ x) z‖ ≤ C / 2 ^ lev x) ∧
    ∀ (z : ℂ) (I : Finset P), Set.InjOn (tile lev) I →
      (∀ x, ψ x z ≠ 0 → ∃ y ∈ I, tile lev y = tile lev x) → ∑ x ∈ I, ψ x z = 1 := by
  obtain ⟨M, hM0, hM⟩ := pou_phi_lip
  obtain ⟨C, hC0, hC⟩ := pou_Phi_loc
  refine ⟨M + 2 * C + 1, by linarith, fun lev h => ⟨pou_psi lev, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y e
    unfold pou_psi; rw [e]
  · intro x
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    exact (pou_phi_smooth _).contDiffAt.div (hC lev h z).1
      (zero_lt_one.trans_le (hC lev h z).2.1).ne'
  · intro x z
    have h1 := zero_lt_one.trans_le (hC lev h z).2.1
    exact ⟨div_nonneg (pou_phi_nonneg _ _) h1.le, (div_le_one h1).2 ((hC lev h z).2.2.1 x)⟩
  · intro x z hz
    refine pou_near_supp h x z (closure_mono (fun w hw => ?_) hz)
    intro h0
    exact hw (by simp [pou_psi, h0])
  · intro x z
    have h2 : (0 : ℝ) < 2 ^ lev x := by positivity
    by_cases hz : z ∈ tsupport (pou_phi (tile lev x))
    · obtain ⟨c1, c2, c3, c4⟩ := hC lev h z
      refine (pou_quot ((pou_phi_smooth _).differentiable (by norm_num) z)
        (c1.differentiableAt (by norm_num)) c2 (pou_phi_nonneg _ _) (c3 x) (hM _ _) c4).trans ?_
      obtain ⟨y, hy, hyz⟩ := pou_near_supp h x z hz
      have hl : lev y = lev x := congrArg Prod.fst hy
      rw [← hl] at hyz
      have hlv := (pou_lev h hyz (z0 := z) (by simp)).2.2
      rw [hl] at hlv
      have e : (tile lev x).1 = lev x := rfl
      have h3 : C / 2 ^ lev (pou_g z) ≤ 2 * C / 2 ^ lev x := by
        rw [div_le_div_iff₀ (by positivity) h2]
        have : (2 : ℝ) ^ lev x ≤ 2 ^ (lev (pou_g z) + 1) := pow_le_pow_right₀ (by norm_num) hlv
        calc C * 2 ^ lev x ≤ C * 2 ^ (lev (pou_g z) + 1) := by gcongr
          _ = 2 * C * 2 ^ lev (pou_g z) := by ring
      have h4 : 0 ≤ 1 / (2 : ℝ) ^ lev x := by positivity
      rw [e, add_div, add_div]
      linarith
    · have hev : pou_psi lev x =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
        simp [pou_psi, hw]
      rw [hev.fderiv_eq]
      simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity
  · intro z I hinj hI
    have h1 := zero_lt_one.trans_le (hC lev h z).2.1
    have e := pou_Phi_eq hinj (z := z) fun x hx => hI x (div_ne_zero hx h1.ne')
    unfold pou_psi
    rw [← Finset.sum_div, ← e, div_self h1.ne']

end

/-! ### Localization -/

section

open MeasureTheory MathlibExt.Analysis.Complex.HartogsWanted _root_.Complex in
private theorem vita_kerInt (r : ℝ) :
    Integrable ((Metric.ball (0 : ℂ) r).indicator (fun t : ℂ => ‖t‖⁻¹)) := by
  have h := (locallyIntegrable_cauchyGreenKernel.integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) r)).mono_set Metric.ball_subset_closedBall
  have h2 := (h.norm.const_mul Real.pi)
  rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  refine h2.congr (Eventually.of_forall fun t => ?_)
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [cauchyGreenKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  field_simp

private def vita_C1 : ℝ := ∫ t in Metric.ball (0 : ℂ) 1, ‖t‖⁻¹

private theorem vita_C1_nonneg : 0 ≤ vita_C1 :=
  MeasureTheory.integral_nonneg fun t => by positivity

open MeasureTheory in
private theorem vita_scale {l : ℝ} (hl : 0 < l) :
    ∫ t, (Metric.ball (0 : ℂ) l).indicator (fun t : ℂ => ‖t‖⁻¹) t = vita_C1 * l := by
  rw [integral_indicator Metric.isOpen_ball.measurableSet]
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℂ) (fun t : ℂ => ‖t‖⁻¹)
    (Metric.ball (0 : ℂ) 1) hl
  rw [smul_unitBall_of_pos hl, Complex.finrank_real_complex] at h
  have h3 : ∫ x in Metric.ball (0 : ℂ) 1, ‖l • x‖⁻¹ = l⁻¹ * vita_C1 := by
    rw [vita_C1, ← integral_const_mul]
    congr 1 with x
    rw [norm_smul, mul_inv, Real.norm_eq_abs, abs_of_pos hl]
  rw [h3, smul_eq_mul] at h
  have h4 : ∫ x in Metric.ball (0 : ℂ) l, ‖x‖⁻¹ =
      l ^ 2 * ((l ^ 2)⁻¹ * ∫ x in Metric.ball (0 : ℂ) l, ‖x‖⁻¹) := by
    rw [mul_inv_cancel_left₀ (by positivity)]
  rw [h4, ← h]
  field_simp

/-- the majorant -/
private def vita_H (z0 : ℂ) (l : ℝ) (z w : ℂ) : ℝ :=
  (Metric.closedBall z0 l).indicator (fun _ => l⁻¹) w +
    (Metric.ball (0 : ℂ) l).indicator (fun t : ℂ => ‖t‖⁻¹) (z - w)

open MeasureTheory in
private theorem vita_H_int (z0 : ℂ) {l : ℝ} (hl : 0 < l) (z : ℂ) :
    Integrable (vita_H z0 l z) ∧ ∫ w, vita_H z0 l z w = (Real.pi + vita_C1) * l := by
  have h1 : Integrable ((Metric.closedBall z0 l).indicator (fun _ => l⁻¹)) := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact (continuousOn_const).integrableOn_compact (isCompact_closedBall z0 l)
  have h2 : Integrable (fun w => (Metric.ball (0 : ℂ) l).indicator (fun t : ℂ => ‖t‖⁻¹) (z - w)) :=
    (vita_kerInt l).comp_sub_left z
  refine ⟨h1.add h2, ?_⟩
  have h3 : ∫ w, vita_H z0 l z w = (∫ w, (Metric.closedBall z0 l).indicator (fun _ => l⁻¹) w) +
      ∫ w, (Metric.ball (0 : ℂ) l).indicator (fun t : ℂ => ‖t‖⁻¹) (z - w) :=
    integral_add h1 h2
  rw [h3, integral_sub_left_eq_self
    (fun t => (Metric.ball (0 : ℂ) l).indicator (fun t : ℂ => ‖t‖⁻¹) t) volume z, vita_scale hl,
    integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, measureReal_def,
    Complex.volume_closedBall]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hl.le]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
  field_simp

private theorem vita_H_bd {z0 z w : ℂ} {l : ℝ} (hl : 0 < l) (hw : w ∈ Metric.closedBall z0 l) :
    ‖z - w‖⁻¹ ≤ vita_H z0 l z w := by
  rw [vita_H, Set.indicator_of_mem hw]
  by_cases h : z - w ∈ Metric.ball (0 : ℂ) l
  · rw [Set.indicator_of_mem h]
    have := inv_pos.2 hl
    linarith
  · rw [Set.indicator_of_notMem h, add_zero]
    rw [mem_ball_zero_iff, not_lt] at h
    exact inv_anti₀ hl h

/-- bounded, measurable, supported in a ball -/
private structure vita_BS (g : ℂ → ℂ) (M : ℝ) (z0 : ℂ) (l : ℝ) : Prop where
  mea : Measurable g
  bd : ∀ w, ‖g w‖ ≤ M
  su : ∀ w, w ∉ Metric.closedBall z0 l → g w = 0

open MeasureTheory in
private theorem vita_BS.int {g : ℂ → ℂ} {M : ℝ} {z0 : ℂ} {l : ℝ} (h : vita_BS g M z0 l) :
    Integrable g := by
  have h1 : Integrable ((Metric.closedBall z0 l).indicator (fun _ => M)) := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact (continuousOn_const).integrableOn_compact (isCompact_closedBall z0 l)
  refine h1.mono' h.mea.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Metric.closedBall z0 l
  · rw [Set.indicator_of_mem hw]
    exact h.bd w
  · rw [Set.indicator_of_notMem hw, h.su w hw, norm_zero]

private theorem vita_BS.ptw {g : ℂ → ℂ} {M : ℝ} {z0 : ℂ} {l : ℝ} (h : vita_BS g M z0 l)
    (hl : 0 < l) (z w : ℂ) : ‖g w / (z - w)‖ ≤ M * vita_H z0 l z w := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.bd w)
  by_cases hw : w ∈ Metric.closedBall z0 l
  · rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul (h.bd w) (vita_H_bd hl hw) (by positivity) hM
  · rw [h.su w hw, zero_div, norm_zero]
    refine mul_nonneg hM (add_nonneg ?_ ?_)
    · exact Set.indicator_nonneg (fun _ _ => (inv_pos.2 hl).le) _
    · exact Set.indicator_nonneg (fun _ _ => by positivity) _

open MeasureTheory in
private theorem vita_BS.int2 {g : ℂ → ℂ} {M : ℝ} {z0 : ℂ} {l : ℝ} (h : vita_BS g M z0 l)
    (hl : 0 < l) (z : ℂ) : Integrable (fun w => g w / (z - w)) :=
  ((vita_H_int z0 hl z).1.const_mul M).mono'
    (h.mea.div (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun w => h.ptw hl z w)

open MeasureTheory _root_.Complex in
private theorem vita_BS.trans_bd {g : ℂ → ℂ} {M : ℝ} {z0 : ℂ} {l : ℝ} (h : vita_BS g M z0 l)
    (hl : 0 < l) (z : ℂ) :
    ‖cauchyGreenTransform g z‖ ≤ Real.pi⁻¹ * (M * ((Real.pi + vita_C1) * l)) := by
  rw [cauchyGreenTransform_apply', norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 Real.pi_pos).le
  rw [← (vita_H_int z0 hl z).2, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((vita_H_int z0 hl z).1.const_mul M)
    (Eventually.of_forall fun w => h.ptw hl z w)

open MeasureTheory _root_.Complex in
/-- the transform is holomorphic where the density vanishes locally -/
private theorem vita_BS.dif {g : ℂ → ℂ} {M : ℝ} {z0 : ℂ} {l : ℝ} (h : vita_BS g M z0 l)
    (hl : 0 < l) {z : ℂ} (hz : ∀ᶠ w in 𝓝 z, g w = 0) :
    DifferentiableAt ℂ (cauchyGreenTransform g) z := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hz
  have e : cauchyGreenTransform g = fun z => (Real.pi : ℂ)⁻¹ * ∫ w, g w / (z - w) :=
    funext fun z => cauchyGreenTransform_apply' g z
  rw [e]
  refine DifferentiableAt.const_mul ?_ _
  have far : ∀ w, g w ≠ 0 → ∀ x ∈ Metric.ball z (r / 2), r / 2 ≤ ‖x - w‖ := by
    intro w hw x hx
    have h1 : r ≤ dist w z := by
      by_contra hc
      exact hw (hb w (not_le.1 hc))
    rw [Metric.mem_ball] at hx
    have h2 := dist_triangle_left w z x
    rw [← dist_eq_norm]
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x w => g w / (x - w)) (F' := fun x w => -(g w) / (x - w) ^ 2)
    (bound := fun w => ‖g w‖ * ((r / 2) ^ 2)⁻¹) (s := Metric.ball z (r / 2))
    (Metric.ball_mem_nhds z (by positivity)) ?_ (h.int2 hl z) ?_ ?_ ?_ ?_).2.differentiableAt
  · exact Eventually.of_forall fun x =>
      (h.mea.div (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact (h.mea.neg.div
      ((measurable_const.sub measurable_id).pow_const 2)).aestronglyMeasurable
  · refine Eventually.of_forall fun w x hx => ?_
    by_cases hw : g w = 0
    · simp [hw]
    · have h1 := far w hw x hx
      rw [norm_div, norm_neg, norm_pow, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (norm_nonneg _)
      exact pow_le_pow_left₀ (by positivity) h1 2
  · exact h.int.norm.mul_const _
  · refine Eventually.of_forall fun w x hx => ?_
    by_cases hw : g w = 0
    · simp only [hw, zero_div, neg_zero]
      exact hasDerivAt_const x 0
    · have h1 := far w hw x hx
      have h2 : x - w ≠ 0 := by
        intro h3
        rw [h3, norm_zero] at h1
        linarith
      have h4 := (hasDerivAt_const x (g w)).div ((hasDerivAt_id x).sub_const w) h2
      refine h4.congr_deriv ?_
      simp

open MeasureTheory _root_.Complex in
private theorem vita_BS.add {g1 g2 : ℂ → ℂ} {M1 M2 : ℝ} {z0 : ℂ} {l : ℝ}
    (h1 : vita_BS g1 M1 z0 l) (h2 : vita_BS g2 M2 z0 l) (hl : 0 < l) :
    cauchyGreenTransform (fun w => g1 w + g2 w) =
      fun z => cauchyGreenTransform g1 z + cauchyGreenTransform g2 z := by
  funext z
  rw [cauchyGreenTransform_apply', cauchyGreenTransform_apply', cauchyGreenTransform_apply',
    ← mul_add, ← integral_add (h1.int2 hl z) (h2.int2 hl z)]
  simp only [add_div]

private theorem vita_cg : (cocompact ℂ).IsCountablyGenerated := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  infer_instance

open MeasureTheory _root_.Complex in
private theorem vita_BS.lim {g : ℂ → ℂ} {M : ℝ} {z0 : ℂ} {l : ℝ} (h : vita_BS g M z0 l) :
    Tendsto (fun z => z * cauchyGreenTransform g z) (cocompact ℂ)
      (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ w, g w)) := by
  have e : (fun z => z * cauchyGreenTransform g z) =
      fun z => (Real.pi : ℂ)⁻¹ * ∫ w, g w * (z / (z - w)) := by
    funext z
    rw [cauchyGreenTransform_apply', mul_left_comm, ← integral_const_mul]
    congr 2 with w
    ring
  rw [e]
  refine Tendsto.const_mul _ ?_
  have := vita_cg
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖g w‖ * 2) ?_ ?_
    (h.int.norm.mul_const _) ?_
  · exact Eventually.of_forall fun z => (h.mea.mul
      (measurable_const.div (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards [hn.eventually_ge_atTop (2 * (‖z0‖ + |l| + 1))] with z hz
    refine Eventually.of_forall fun w => ?_
    by_cases hw : w ∈ Metric.closedBall z0 l
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [mem_closedBall_iff_norm] at hw
      have h1 : ‖w‖ ≤ ‖z0‖ + |l| := by
        have := norm_le_norm_add_norm_sub' w z0
        have := le_abs_self l
        linarith
      have h2 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        simpa using norm_add_le (z - w) w
      have h3 : 0 ≤ ‖z0‖ := norm_nonneg _
      have h4 : 0 ≤ |l| := abs_nonneg _
      rw [norm_div, div_le_iff₀ (by linarith)]
      linarith
    · simp [h.su w hw]
  · refine Eventually.of_forall fun w => ?_
    have h1 : Tendsto (fun z : ℂ => z - w) (cocompact ℂ) (cocompact ℂ) := by
      simpa [sub_eq_add_neg] using (Homeomorph.addRight (-w)).isClosedEmbedding.tendsto_cocompact
    have h2 : Tendsto (fun z : ℂ => 1 + w * (z - w)⁻¹) (cocompact ℂ) (𝓝 (1 + w * 0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul w ?_)
      rw [← Metric.cobounded_eq_cocompact] at h1 ⊢
      exact Filter.tendsto_inv₀_cobounded.comp h1
    have h3 : Tendsto (fun z : ℂ => z / (z - w)) (cocompact ℂ) (𝓝 1) := by
      rw [mul_zero, add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hn.eventually_gt_atTop ‖w‖] with z hz
      have : z - w ≠ 0 := by
        intro h3
        rw [sub_eq_zero.1 h3] at hz
        exact lt_irrefl _ hz
      field_simp
      ring
    simpa using h3.const_mul (g w)

/-- extension of `f` by zero -/
private def vita_F (S : Finset P) (f : ℂ → ℂ) : ℂ → ℂ := (cells S)ᶜ.indicator f

private theorem vita_cells_closed (S : Finset P) : IsClosed (cells S) := by
  refine isClosed_biUnion_finset fun s _ => ?_
  have h1 : IsClosed {z : ℂ | |z.re - s.1| ≤ 1 / 2} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {z : ℂ | |z.im - s.2| ≤ 1 / 2} := isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

private theorem vita_F_mea {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) :
    Measurable (vita_F S f) := by
  classical
  have h1 : vita_F S f = (cells S)ᶜ.piecewise f (fun _ => 0) := by
    funext z
    rw [vita_F, Set.indicator_apply, Set.piecewise]
  rw [h1]
  exact h.dif.continuousOn.measurable_piecewise continuousOn_const
    (vita_cells_closed S).isOpen_compl.measurableSet

private theorem vita_F_bd {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) (z : ℂ) :
    ‖vita_F S f z‖ ≤ 1 := by
  by_cases hz : z ∈ cells S
  · rw [vita_F, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz), norm_zero]
    exact zero_le_one
  · rw [vita_F, Set.indicator_of_mem hz]
    exact h.bd z hz

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vita_pr (S : Finset P) (f φ : ℂ → ℂ) :
    pr f S φ = -((Real.pi : ℂ)⁻¹ * ∫ z, vita_F S f z * barDeriv φ z) := by
  rw [pr, neg_mul]
  congr 3 with z
  by_cases hz : z ∈ cells S
  · rw [ite_eq_left hz, vita_F, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz)]
  · rw [ite_eq_right hz, vita_F, Set.indicator_of_mem hz]

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vita_bar_zero {φ : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport φ) : barDeriv φ z = 0 := by
  rw [barDeriv, fderiv_of_notMem_tsupport ℝ hz]
  simp

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vita_bar_bd {φ : ℂ → ℂ} {z : ℂ} {M : ℝ} (h : ‖fderiv ℝ φ z‖ ≤ M) :
    ‖barDeriv φ z‖ ≤ M := by
  have h1 : ‖fderiv ℝ φ z 1‖ ≤ M := by
    refine ((fderiv ℝ φ z).le_opNorm 1).trans ?_
    simpa using h
  have h2 : ‖fderiv ℝ φ z Complex.I‖ ≤ M := by
    refine ((fderiv ℝ φ z).le_opNorm Complex.I).trans ?_
    simpa using h
  have h3 := norm_add_le (fderiv ℝ φ z 1) (Complex.I * fderiv ℝ φ z Complex.I)
  rw [norm_mul, Complex.norm_I, one_mul] at h3
  rw [barDeriv, norm_mul, norm_inv, Complex.norm_ofNat]
  linarith

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vita_bar_c1 {φ : ℂ → ℂ} (h : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (barDeriv φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := h.fderiv_right (by norm_num)
  unfold barDeriv
  exact contDiff_const.mul ((h1.clm_apply contDiff_const).add
    (contDiff_const.mul (h1.clm_apply contDiff_const)))

open MathlibExt.Analysis.Complex.HartogsWanted in
/-- Leibniz rule at a point where one factor is holomorphic -/
private theorem vita_bar_sub {φ f u : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hf : DifferentiableAt ℂ f z) (hu : DifferentiableAt ℝ u z) :
    barDeriv (fun w => φ w * f w - u w) z = f z * barDeriv φ z - barDeriv u z := by
  have hf' : DifferentiableAt ℝ f z := hf.restrictScalars ℝ
  have h1 : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := by
    rw [hf.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.coe_restrictScalars']
    simp
  rw [barDeriv, barDeriv, barDeriv, fderiv_fun_sub (hφ.fun_mul hf') hu, fderiv_fun_mul hφ hf']
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, h1]
  linear_combination (2 : ℂ)⁻¹ * φ z * fderiv ℝ f z 1 * Complex.I_mul_I

open MathlibExt.Analysis.Complex.HartogsWanted _root_.Complex in
/-- holomorphy off the cells of `S` -/
private theorem vita_hol {S : Finset P} {f φ : ℂ → ℂ} {a z0 z : ℂ} {M l : ℝ} (hf : AF S f a)
    (hφ : ContDiff ℝ 2 φ) (hl : 0 < l)
    (hB : vita_BS (fun w => vita_F S f w * barDeriv φ w) M z0 l) (hz : z ∉ cells S) :
    DifferentiableAt ℂ (fun w => φ w * vita_F S f w -
      cauchyGreenTransform (fun w => vita_F S f w * barDeriv φ w) w) z := by
  set g : ℂ → ℂ := fun w => vita_F S f w * barDeriv φ w with hg
  have ho : IsOpen (cells S)ᶜ := (vita_cells_closed S).isOpen_compl
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho z hz
  let χ : ContDiffBump z := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hχ : ContDiff ℝ 1 (fun w => (χ w : ℂ)) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχ0 : ∀ w, 0 ≤ χ w := fun w => χ.nonneg
  have hχ1 : ∀ w, χ w ≤ 1 := fun w => χ.le_one
  have hχm : Measurable (fun w => (χ w : ℂ)) := hχ.continuous.measurable
  have hFf : ∀ w ∈ (cells S)ᶜ, vita_F S f =ᶠ[𝓝 w] f := fun w hw => by
    filter_upwards [ho.mem_nhds hw] with y hy
    rw [vita_F, Set.indicator_of_mem hy]
  have h1 : vita_BS (fun w => (χ w : ℂ) * g w) M z0 l := by
    refine ⟨hχm.mul hB.mea, fun w => ?_, fun w hw => ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ0 w)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 w)).trans (hB.bd w)
    · rw [hB.su w hw, mul_zero]
  have h2 : vita_BS (fun w => (1 - (χ w : ℂ)) * g w) M z0 l := by
    refine ⟨(measurable_const.sub hχm).mul hB.mea, fun w => ?_, fun w hw => ?_⟩
    · have : (1 - (χ w : ℂ)) = ((1 - χ w : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_mul, this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hχ1 w])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ0 w])).trans (hB.bd w)
    · rw [hB.su w hw, mul_zero]
  have hsum := h1.add h2 hl
  have hs : (fun w => (χ w : ℂ) * g w + (1 - (χ w : ℂ)) * g w) = g := by
    funext w
    ring
  rw [hs] at hsum
  have hts : tsupport (fun w => (χ w : ℂ)) ⊆ (cells S)ᶜ := by
    have hsu : Function.support (fun w => (χ w : ℂ)) = Function.support χ := by
      ext w
      simp
    rw [tsupport, hsu, ← tsupport, χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp only [χ]; linarith)).trans hb
  have hc : HasCompactSupport (fun w => (χ w : ℂ) * g w) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hd : ContDiff ℝ 1 (fun w => (χ w : ℂ) * g w) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ (cells S)ᶜ
    · have hf1 : ContDiffAt ℝ 1 f w :=
        ((hf.dif.contDiffOn ho).contDiffAt (ho.mem_nhds hw)).restrict_scalars ℝ
      exact hχ.contDiffAt.mul ((hf1.congr_of_eventuallyEq (hFf w hw)).mul
        (vita_bar_c1 hφ).contDiffAt)
    · have hw2 : w ∉ tsupport (fun w => (χ w : ℂ)) := fun h => hw (hts h)
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw2] with y hy
      have : (χ y : ℂ) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => (χ w : ℂ)) hy
      rw [this, zero_mul]
  have hu1 : DifferentiableAt ℝ (cauchyGreenTransform (fun w => (χ w : ℂ) * g w)) z :=
    (contDiff_cauchyGreenTransform (n := 1) hc hd).differentiable (by norm_num) z
  have hu2 : DifferentiableAt ℂ (cauchyGreenTransform (fun w => (1 - (χ w : ℂ)) * g w)) z := by
    refine h2.dif hl ?_
    filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy]
    simp
  have hfz : DifferentiableAt ℂ f z := hf.dif.differentiableAt (ho.mem_nhds hz)
  have hφz : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
  have hm : DifferentiableAt ℂ
      (fun w => φ w * f w - cauchyGreenTransform (fun w => (χ w : ℂ) * g w) w) z := by
    refine differentiableAt_of_barDeriv_eq_zero
      ((hφz.mul (hfz.restrictScalars ℝ)).sub hu1) ?_
    rw [vita_bar_sub hφz hfz hu1, barDeriv_cauchyGreenTransform hc hd, χ.one_of_mem_closedBall]
    · simp only [hg, vita_F, Set.indicator_of_mem (show z ∈ (cells S)ᶜ from hz)]
      push_cast
      ring
    · exact Metric.mem_closedBall_self χ.rIn_pos.le
  refine (hm.sub hu2).congr_of_eventuallyEq ?_
  filter_upwards [hFf z hz] with w hw
  rw [hw, hsum]
  simp only [Pi.sub_apply]
  ring

open MathlibExt.Analysis.Complex.HartogsWanted _root_.Complex in
/-- holomorphy off the support of `φ` -/
private theorem vita_hol2 {S : Finset P} {f φ : ℂ → ℂ} {z0 z : ℂ} {M l : ℝ} (hl : 0 < l)
    (hB : vita_BS (fun w => vita_F S f w * barDeriv φ w) M z0 l) (hz : z ∉ tsupport φ) :
    DifferentiableAt ℂ (fun w => φ w * vita_F S f w -
      cauchyGreenTransform (fun w => vita_F S f w * barDeriv φ w) w) z := by
  have he : ∀ᶠ w in 𝓝 z, w ∉ tsupport φ := (isClosed_tsupport _).isOpen_compl.mem_nhds hz
  have h1 := hB.dif hl (z := z) (by
    filter_upwards [he] with w hw
    rw [vita_bar_zero hw, mul_zero])
  refine h1.neg.congr_of_eventuallyEq ?_
  filter_upwards [he] with w hw
  rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, zero_sub]
  rfl

private theorem vita_scale_cap {K : Set ℂ} {h : ℂ → ℂ} {a : ℂ} {A : ℝ} (hA : 0 < A)
    (h1 : DifferentiableOn ℂ h Kᶜ) (h2 : ∀ z ∉ K, ‖h z‖ ≤ A) (h3 : Tendsto h (cocompact ℂ) (𝓝 0))
    (h4 : Tendsto (fun z => z * h z) (cocompact ℂ) (𝓝 a)) :
    ENNReal.ofReal ‖a‖ ≤ ENNReal.ofReal A * analyticCapacity K := by
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hm : (A : ℂ)⁻¹ * a ∈ derivativesAtInfinity K := by
    refine ⟨fun z => (A : ℂ)⁻¹ * h z, h1.const_mul _, fun z hz => ?_, ?_, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA,
        inv_mul_le_iff₀ hA, mul_one]
      exact h2 z hz
    · simpa using h3.const_mul (A : ℂ)⁻¹
    · refine (h4.const_mul (A : ℂ)⁻¹).congr fun z => ?_
      ring
  have h5 : (‖(A : ℂ)⁻¹ * a‖₊ : ℝ≥0∞) ≤ analyticCapacity K :=
    le_iSup (fun a : derivativesAtInfinity K => (‖(a : ℂ)‖₊ : ℝ≥0∞)) ⟨_, hm⟩
  have h6 : ENNReal.ofReal ‖a‖ = ENNReal.ofReal A * (‖(A : ℂ)⁻¹ * a‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_mul hA.le, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, mul_inv_cancel_left₀ hA.ne']
  rw [h6]
  gcongr

open MathlibExt.Analysis.Complex.HartogsWanted in
/-- the density -/
private def vita_g (S : Finset P) (f φ : ℂ → ℂ) (w : ℂ) : ℂ := vita_F S f w * barDeriv φ w

/-- a localized pairing is controlled by the capacity of the cells meeting the support -/
private theorem vit_loc : ∃ C > 0, ∀ (S S' : Finset P) (f : ℂ → ℂ) (a : ℂ), AF S f a → S' ⊆ S →
    ∀ (φ : ℂ → ℂ) (N l : ℝ) (z0 : ℂ), ContDiff ℝ 2 φ → 0 ≤ N → 0 < l →
    tsupport φ ⊆ Metric.closedBall z0 l → (∀ s ∈ S, (cell s ∩ tsupport φ).Nonempty → s ∈ S') →
    (∀ z, ‖φ z‖ ≤ N) → (∀ z, ‖fderiv ℝ φ z‖ ≤ N / l) →
    ENNReal.ofReal ‖pr f S φ‖ ≤ ENNReal.ofReal (C * N) * analyticCapacity (cells S') := by
  have hC1 := vita_C1_nonneg
  have hpi := Real.pi_pos
  refine ⟨1 + Real.pi⁻¹ * (Real.pi + vita_C1), by positivity, ?_⟩
  intro S S' f a hf _ φ N l z0 hφ hN hl hsu hcell hbd hdb
  have hB : vita_BS (vita_g S f φ) (N / l) z0 l := by
    refine ⟨(vita_F_mea hf).mul (vita_bar_c1 hφ).continuous.measurable, fun w => ?_, fun w hw => ?_⟩
    · rw [vita_g, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (vita_F_bd hf w)).trans (vita_bar_bd (hdb w))
    · rw [vita_g, vita_bar_zero (fun h => hw (hsu h)), mul_zero]
  rcases hN.eq_or_lt with hN0 | hN0
  · have h0 : ∀ w, MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ w = 0 := fun w => by
      have := vita_bar_bd (hdb w)
      rw [← hN0, zero_div] at this
      exact norm_le_zero_iff.1 this
    rw [vita_pr]
    simp [h0]
  have hlim : Tendsto (fun z => z * (φ z * vita_F S f z -
      Complex.cauchyGreenTransform (vita_g S f φ) z)) (cocompact ℂ)
      (𝓝 (pr f S φ)) := by
    rw [vita_pr]
    refine hB.lim.neg.congr' ?_
    have hK : (Metric.closedBall z0 l)ᶜ ∈ cocompact ℂ :=
      (isCompact_closedBall z0 l).compl_mem_cocompact
    filter_upwards [hK] with z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsu h))]
    ring
  refine vita_scale_cap (h := fun z => φ z * vita_F S f z -
      Complex.cauchyGreenTransform (vita_g S f φ) z) (by positivity) ?_ ?_ ?_ hlim
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h1 : z ∈ tsupport φ
    · refine vita_hol hf hφ hl hB fun h2 => hz ?_
      obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 h2
      exact Set.mem_iUnion₂.2 ⟨s, hcell s hs ⟨z, hzs, h1⟩, hzs⟩
    · exact vita_hol2 hl hB h1
  · intro z _
    have h1 := hB.trans_bd hl z
    have h2 : ‖φ z * vita_F S f z‖ ≤ N := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (vita_F_bd hf z)).trans (hbd z)
    refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    field_simp
  · have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Filter.tendsto_inv₀_cobounded
    have h1 := hi.mul hlim
    rw [zero_mul] at h1
    refine h1.congr' ?_
    have hK : ({0} : Set ℂ)ᶜ ∈ cocompact ℂ := isCompact_singleton.compl_mem_cocompact
    filter_upwards [hK] with z hz
    rw [inv_mul_cancel_left₀ hz]

end

/-! ### The pairing with test functions -/

section

open scoped Classical in
/-- extension by zero -/
private def vitb_ext (f : ℂ → ℂ) (S : Finset P) (z : ℂ) : ℂ := if z ∈ cells S then 0 else f z

private theorem vitb_pr (f : ℂ → ℂ) (S : Finset P) (φ : ℂ → ℂ) :
    pr f S φ = -(Real.pi : ℂ)⁻¹ * ∫ z, vitb_ext f S z *
      MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z := rfl

private theorem vitb_ext_in {f : ℂ → ℂ} {S : Finset P} {z : ℂ} (h : z ∈ cells S) :
    vitb_ext f S z = 0 := by simp [vitb_ext, h]

private theorem vitb_ext_out {f : ℂ → ℂ} {S : Finset P} {z : ℂ} (h : z ∉ cells S) :
    vitb_ext f S z = f z := by simp [vitb_ext, h]

private theorem vitb_cell_cpt (s : P) : IsCompact (cell s) := by
  have h : cell s ⊆ Metric.closedBall (c s) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := hz.1
    have h2 := hz.2
    simp only [Complex.sub_re, Complex.sub_im, c]
    linarith
  refine (isCompact_closedBall (c s) 1).of_isClosed_subset ?_ h
  have h1 : IsClosed {z : ℂ | |z.re - s.1| ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {z : ℂ | |z.im - s.2| ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

private theorem vitb_cells_cpt (S : Finset P) : IsCompact (cells S) :=
  S.isCompact_biUnion fun s _ => vitb_cell_cpt s

private theorem vitb_meas {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) :
    MeasureTheory.AEStronglyMeasurable (vitb_ext f S) := by
  classical
  have hc := (vitb_cells_cpt S).isClosed
  have h1 : vitb_ext f S = (cells S)ᶜ.indicator f := by
    funext z
    by_cases hz : z ∈ cells S <;> simp [vitb_ext, hz]
  rw [h1, aestronglyMeasurable_indicator_iff hc.isOpen_compl.measurableSet]
  exact h.dif.continuousOn.aestronglyMeasurable hc.isOpen_compl.measurableSet

private theorem vitb_ext_le {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) (z : ℂ) :
    ‖vitb_ext f S z‖ ≤ 1 := by
  by_cases hz : z ∈ cells S
  · simp [vitb_ext_in hz]
  · rw [vitb_ext_out hz]; exact h.bd z hz

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vitb_bar_cont {n : ℕ} {φ : ℂ → ℂ} (hφ : ContDiff ℝ (n + 1) φ) :
    ContDiff ℝ n (barDeriv φ) := by
  have h := hφ.fderiv_right (m := n) le_rfl
  unfold barDeriv
  exact contDiff_const.mul ((h.clm_apply contDiff_const).add
    (contDiff_const.mul (h.clm_apply contDiff_const)))

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vitb_bar_supp {φ : ℂ → ℂ} (hc : HasCompactSupport φ) :
    HasCompactSupport (barDeriv φ) := by
  refine (hc.fderiv ℝ).mono fun z hz => ?_
  rw [Function.mem_support] at hz ⊢
  intro h0
  exact hz (by simp [barDeriv, h0])

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vitb_bar_int {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    MeasureTheory.Integrable (barDeriv φ) :=
  (vitb_bar_cont (n := 1) (by simpa [one_add_one_eq_two] using
    hφ)).continuous.integrable_of_hasCompactSupport (vitb_bar_supp hc)

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vitb_int {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    MeasureTheory.Integrable fun z => vitb_ext f S z * barDeriv φ z :=
  (vitb_bar_int hφ hc).bdd_mul (vitb_meas h) (Eventually.of_forall (vitb_ext_le h))

open MathlibExt.Analysis.Complex.HartogsWanted in
private theorem vitb_bar_sum {ι : Type} (I : Finset ι)
    (φ : ι → ℂ → ℂ) (α : ι → ℂ) (hφ : ∀ i ∈ I, Differentiable ℝ (φ i)) (z : ℂ) :
    barDeriv (fun z => ∑ i ∈ I, α i * φ i z) z = ∑ i ∈ I, α i * barDeriv (φ i) z := by
  have h1 : fderiv ℝ (fun z => ∑ i ∈ I, α i * φ i z) z = ∑ i ∈ I, α i • fderiv ℝ (φ i) z := by
    rw [fderiv_fun_sum fun i hi => ((hφ i hi) z).const_mul (α i)]
    exact Finset.sum_congr rfl fun i hi => fderiv_const_mul ((hφ i hi) z) (α i)
  rw [barDeriv, h1]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, barDeriv]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem vit_sum {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) {ι : Type} (I : Finset ι)
    (φ : ι → ℂ → ℂ) (α : ι → ℂ) (hφ : ∀ i ∈ I, ContDiff ℝ 2 (φ i))
    (hc : ∀ i ∈ I, HasCompactSupport (φ i)) :
    pr f S (fun z => ∑ i ∈ I, α i * φ i z) = ∑ i ∈ I, α i * pr f S (φ i) := by
  simp only [vitb_pr]
  have h1 : ∀ z, vitb_ext f S z * MathlibExt.Analysis.Complex.HartogsWanted.barDeriv
      (fun z => ∑ i ∈ I, α i * φ i z) z = ∑ i ∈ I, α i * (vitb_ext f S z *
        MathlibExt.Analysis.Complex.HartogsWanted.barDeriv (φ i) z) := by
    intro z
    rw [vitb_bar_sum I φ α (fun i hi => (hφ i hi).differentiable (by norm_num)) z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h1]
  rw [MeasureTheory.integral_finsetSum _ fun i hi =>
    (vitb_int h (hφ i hi) (hc i hi)).const_mul (α i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul]
  ring

private theorem vit_triv {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ‖pr f S φ‖ ≤ ∫ z, ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z‖ := by
  have h1 : ‖∫ z, vitb_ext f S z * MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z‖ ≤
      ∫ z, ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z‖ := by
    refine MeasureTheory.norm_integral_le_of_norm_le (vitb_bar_int hφ hc).norm
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (vitb_ext_le h z)
  have h2 : ‖(-(Real.pi : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [vitb_pr, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h1

/-- the product of the extension and a function vanishing near the cells is `C²` -/
private theorem vitb_smooth {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) {ψ : ℂ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (h1 : ∀ᶠ z in 𝓝ˢ (cells S), ψ z = 0) (z : ℂ) :
    ContDiffAt ℝ 2 (fun z => vitb_ext f S z * ψ z) z ∧
    MathlibExt.Analysis.Complex.HartogsWanted.barDeriv (fun z => vitb_ext f S z * ψ z) z =
      vitb_ext f S z * MathlibExt.Analysis.Complex.HartogsWanted.barDeriv ψ z := by
  by_cases hz : z ∈ cells S
  · have h2 : ψ =ᶠ[𝓝 z] fun _ => 0 := eventually_nhdsSet_iff_forall.1 h1 z hz
    have h3 : (fun z => vitb_ext f S z * ψ z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h2] with w hw
      rw [hw, mul_zero]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq h3, ?_⟩
    simp only [MathlibExt.Analysis.Complex.HartogsWanted.barDeriv, h3.fderiv_eq, h2.fderiv_eq]
    simp
  · have ho : (cells S)ᶜ ∈ 𝓝 z := (vitb_cells_cpt S).isClosed.isOpen_compl.mem_nhds hz
    have h3 : (fun z => vitb_ext f S z * ψ z) =ᶠ[𝓝 z] fun z => f z * ψ z := by
      filter_upwards [ho] with w hw
      rw [vitb_ext_out hw]
    have hfa : AnalyticAt ℂ f z := h.dif.analyticAt ho
    have hf2 : ContDiffAt ℝ 2 f z := (hfa.contDiffAt (n := 2)).restrict_scalars ℝ
    refine ⟨(hf2.mul hψ.contDiffAt).congr_of_eventuallyEq h3, ?_⟩
    have hCR := (differentiableAt_complex_iff_differentiableAt_real.1 hfa.differentiableAt).2
    simp only [MathlibExt.Analysis.Complex.HartogsWanted.barDeriv, h3.fderiv_eq, vitb_ext_out hz]
    rw [fderiv_fun_mul (hf2.differentiableAt (by norm_num))
      (hψ.differentiable (by norm_num) z)]
    simp only [add_apply, smul_apply, smul_eq_mul, hCR]
    linear_combination (2 : ℂ)⁻¹ * ψ z * fderiv ℝ f z 1 * Complex.I_sq

private theorem vitb_lim_bd {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : MeasureTheory.Integrable g)
    (hs : ∀ w, g w ≠ 0 → ‖w‖ ≤ R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    ‖(∫ w, z * (g w / (z - w))) - ∫ w, g w‖ ≤ 2 * R / ‖z‖ * ∫ w, ‖g w‖ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have key : ∀ w, ‖z * (g w / (z - w)) - g w‖ ≤ 2 * R / ‖z‖ * ‖g w‖ := by
    intro w
    by_cases hw : g w = 0
    · simp [hw]
    · have h1 := hs w hw
      have h2 : ‖z‖ / 2 ≤ ‖z - w‖ := by
        have := norm_sub_norm_le z w
        linarith
      have h3 : z - w ≠ 0 := by
        rw [← norm_pos_iff]
        linarith
      have h4 : z * (g w / (z - w)) - g w = w / (z - w) * g w := by
        field_simp
        ring
      rw [h4, norm_mul, norm_div]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_div_iff₀ (by linarith) hz0]
      nlinarith [norm_nonneg w, norm_nonneg z]
  have hi : MeasureTheory.Integrable fun w => z * (g w / (z - w)) := by
    have h5 : MeasureTheory.Integrable fun w => z * (g w / (z - w)) - g w := by
      refine (hg.norm.const_mul (2 * R / ‖z‖)).mono' ?_ (Eventually.of_forall key)
      refine MeasureTheory.AEStronglyMeasurable.sub ?_ hg.aestronglyMeasurable
      refine MeasureTheory.AEStronglyMeasurable.const_mul ?_ z
      simp only [div_eq_mul_inv]
      exact hg.aestronglyMeasurable.mul
        (measurable_const.sub measurable_id).inv.aestronglyMeasurable
    exact (h5.add hg).congr (Eventually.of_forall fun w => sub_add_cancel _ _)
  rw [← MeasureTheory.integral_sub hi hg, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.norm_integral_le_of_norm_le (hg.norm.const_mul _)
    (Eventually.of_forall key)

private theorem vitb_lim {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun z => z * Complex.cauchyGreenTransform g z) (cocompact ℂ)
      (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ w, g w)) := by
  obtain ⟨R, hR, hs⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  have hgi := hg.integrable_of_hasCompactSupport (μ := MeasureTheory.volume) hc
  have h1 : Tendsto (fun z => ∫ w, z * (g w / (z - w))) (cocompact ℂ) (𝓝 (∫ w, g w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun z : ℂ => 2 * R / ‖z‖ * ∫ w, ‖g w‖) (cocompact ℂ) (𝓝 0) := by
      have h3 : Tendsto (fun z : ℂ => 2 * R / ‖z‖) (cocompact ℂ) (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds (tendsto_norm_cocompact_atTop)
      simpa using h3.mul_const (∫ w, ‖g w‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (2 * R)] with z hz
    exact vitb_lim_bd hR hgi (fun w hw => hs w (subset_tsupport g hw)) hz
  refine (h1.const_mul (Real.pi : ℂ)⁻¹).congr fun z => ?_
  rw [Complex.cauchyGreenTransform_apply', MeasureTheory.integral_const_mul]
  ring

private theorem vitb_inv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

private theorem vitb_van {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (Complex.cauchyGreenTransform g) (cocompact ℂ) (𝓝 0) := by
  have h1 := vitb_inv.mul (vitb_lim hg hc)
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1] with z hz
  have h0 : z ≠ 0 := by
    rw [← norm_pos_iff]
    linarith
  field_simp

private theorem vitb_bar_sub {φ φ' : ℂ → ℂ} (h : Differentiable ℝ φ) (h' : Differentiable ℝ φ')
    (z : ℂ) : MathlibExt.Analysis.Complex.HartogsWanted.barDeriv (fun z => φ z - φ' z) z =
      MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z -
      MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ' z := by
  simp only [MathlibExt.Analysis.Complex.HartogsWanted.barDeriv, fderiv_fun_sub (h z) (h' z),
    sub_apply]
  ring

/-- the pairing only depends on the test function near the cells -/
private theorem vit_congr {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) {φ φ' : ℂ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hφ' : ContDiff ℝ 2 φ')
    (hc' : HasCompactSupport φ') (h1 : ∀ᶠ z in 𝓝ˢ (cells S), φ z = φ' z) :
    pr f S φ = pr f S φ' := by
  set ψ : ℂ → ℂ := fun z => φ z - φ' z
  have hψ : ContDiff ℝ 2 ψ := hφ.sub hφ'
  have hψc : HasCompactSupport ψ := hc.sub hc'
  have hψ0 : ∀ᶠ z in 𝓝ˢ (cells S), ψ z = 0 := h1.mono fun z hz => sub_eq_zero.2 hz
  set u : ℂ → ℂ := fun z => vitb_ext f S z * ψ z
  have hu : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.2 fun z => (vitb_smooth h hψ hψ0 z).1
  have huc : HasCompactSupport u := hψc.mul_left
  have hub := fun z => (vitb_smooth h hψ hψ0 z).2
  have hT := Complex.cauchyGreenTransform_barDeriv huc (hu.of_le (by norm_num))
  have hbc := (vitb_bar_cont (n := 1) (by simpa [one_add_one_eq_two] using hu)).continuous
  have hl := vitb_lim hbc (vitb_bar_supp huc)
  rw [hT] at hl
  have hl2 : Tendsto (fun z => z * u z) (cocompact ℂ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [huc.isCompact.compl_mem_cocompact] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have h0 := tendsto_nhds_unique hl hl2
  have hp : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have h2 := (mul_eq_zero.1 h0).resolve_left hp
  have h3 : ∀ z, MathlibExt.Analysis.Complex.HartogsWanted.barDeriv u z =
      vitb_ext f S z * MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z -
      vitb_ext f S z * MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ' z := by
    intro z
    rw [hub z, vitb_bar_sub (hφ.differentiable (by norm_num)) (hφ'.differentiable (by norm_num)),
      mul_sub]
  simp only [h3] at h2
  rw [MeasureTheory.integral_sub (vitb_int h hφ hc) (vitb_int h hφ' hc'), sub_eq_zero] at h2
  rw [vitb_pr, vitb_pr, h2]

/-- the pairing with a cutoff equal to one near the cells is the derivative at infinity -/
private theorem vit_one {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) {φ : ℂ → ℂ} (hφ :
    ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (h1 : ∀ᶠ z in 𝓝ˢ (cells S), φ z = 1) : pr f S φ = a := by
  set ψ : ℂ → ℂ := fun z => (fun _ => (1 : ℂ)) z - φ z
  have hψ : ContDiff ℝ 2 ψ := contDiff_const.sub hφ
  have hψ0 : ∀ᶠ z in 𝓝ˢ (cells S), ψ z = 0 := h1.mono fun z hz => sub_eq_zero.2 hz.symm
  set u : ℂ → ℂ := fun z => vitb_ext f S z * ψ z
  have hu : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.2 fun z => (vitb_smooth h hψ hψ0 z).1
  set g := MathlibExt.Analysis.Complex.HartogsWanted.barDeriv u with hgdef
  have h3 : ∀ z, g z = -(vitb_ext f S z *
      MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z) := by
    intro z
    rw [hgdef, (vitb_smooth h hψ hψ0 z).2, vitb_bar_sub (differentiable_const _)
      (hφ.differentiable (by norm_num))]
    simp [MathlibExt.Analysis.Complex.HartogsWanted.barDeriv]
  have hg1 : ContDiff ℝ 1 g := vitb_bar_cont (n := 1) (by simpa [one_add_one_eq_two] using hu)
  have hgc : HasCompactSupport g := by
    refine (vitb_bar_supp hc).mono fun z hz => ?_
    rw [Function.mem_support] at hz ⊢
    intro h0
    exact hz (by rw [h3, h0, mul_zero, neg_zero])
  have hTd : Differentiable ℝ (Complex.cauchyGreenTransform g) :=
    (Complex.contDiff_cauchyGreenTransform (n := 1) hgc hg1).differentiable (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hev : u =ᶠ[cocompact ℂ] f := by
    filter_upwards [hc.isCompact.compl_mem_cocompact, (vitb_cells_cpt S).compl_mem_cocompact]
      with z hz hz'
    simp only [u, ψ]
    rw [image_eq_zero_of_notMem_tsupport hz, vitb_ext_out hz', sub_zero, mul_one]
  have hhol : Differentiable ℂ fun z => u z - Complex.cauchyGreenTransform g z := by
    intro z
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨(hud z).sub (hTd z), ?_⟩
    have h4 := vitb_bar_sub hud hTd z
    rw [Complex.barDeriv_cauchyGreenTransform hgc hg1, ← hgdef, sub_self,
      MathlibExt.Analysis.Complex.HartogsWanted.barDeriv] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left (by norm_num)
    rw [smul_eq_mul]
    linear_combination (-Complex.I) * h5 + fderiv ℝ (fun z => u z -
      Complex.cauchyGreenTransform g z) z Complex.I * Complex.I_sq
  have hlim : Tendsto (fun z => u z - Complex.cauchyGreenTransform g z) (cocompact ℂ) (𝓝 0) := by
    simpa using (h.zero.congr' hev.symm).sub (vitb_van hg1.continuous hgc)
  have heq : u = Complex.cauchyGreenTransform g := by
    funext z
    exact sub_eq_zero.1 (hhol.apply_eq_of_tendsto_cocompact z hlim)
  have hl := vitb_lim hg1.continuous hgc
  rw [← heq] at hl
  have hl2 : Tendsto (fun z => z * u z) (cocompact ℂ) (𝓝 a) := by
    refine h.der.congr' ?_
    filter_upwards [hev] with z hz
    rw [hz]
  rw [← tendsto_nhds_unique hl hl2, vitb_pr]
  simp only [h3, MeasureTheory.integral_neg]
  ring

private theorem vitb_scale (φ : ℂ → ℂ) (hφ : Differentiable ℝ φ) (z0 : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ z, ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv (fun z => φ (r⁻¹ • (z - z0))) z‖ =
      r * ∫ z, ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z‖ := by
  have h1 : ∀ z, ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv
      (fun z => φ (r⁻¹ • (z - z0))) z‖ = r⁻¹ *
      ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ (r⁻¹ • (z - z0))‖ := by
    intro z
    have h2 : HasFDerivAt (fun z => φ (r⁻¹ • (z - z0)))
        ((fderiv ℝ φ (r⁻¹ • (z - z0))).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
      (hφ (r⁻¹ • (z - z0))).hasFDerivAt.comp z (((hasFDerivAt_id z).sub_const z0).const_smul r⁻¹)
    have h3 : MathlibExt.Analysis.Complex.HartogsWanted.barDeriv
      (fun z => φ (r⁻¹ • (z - z0))) z = r⁻¹ •
        MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ (r⁻¹ • (z - z0)) := by
      simp only [MathlibExt.Analysis.Complex.HartogsWanted.barDeriv, h2.fderiv,
        ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
      simp only [Complex.real_smul]
      ring
    rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  simp only [h1]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self
    (fun z => ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ (r⁻¹ • z)‖) z0,
    MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg MeasureTheory.volume
    (fun z => ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z‖) hr.le,
    Complex.finrank_real_complex, smul_eq_mul]
  field_simp

private theorem vitb_bump : ∃ φ : ℂ → ℂ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
    ∀ z, ‖z‖ < 3 → φ z = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨3, 4, by norm_num, by norm_num⟩
  refine ⟨fun z => ((b z : ℝ) : ℂ), ?_, ?_, fun z hz => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · exact b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  · have : b z = 1 := b.one_of_mem_closedBall (by simpa using hz.le)
    simp [this]

private theorem cap_le_size : ∃ C > 0, ∀ (S : Finset P) (x0 : P) (r : ℝ), 1 ≤ r → (∀ s ∈ S, dst x0
    s ≤ r) →
    analyticCapacity (cells S) ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨φ, hφ, hc, h1⟩ := vitb_bump
  refine ⟨(∫ z, ‖MathlibExt.Analysis.Complex.HartogsWanted.barDeriv φ z‖) + 1, by positivity,
    fun S x0 r hr hS => ?_⟩
  have hr0 : 0 < r := by linarith
  refine iSup_le fun a => ?_
  obtain ⟨a, f, hf1, hf2, hf3, hf4⟩ := a
  have h : AF S f a := ⟨hf1, hf2, hf3, hf4⟩
  set φr : ℂ → ℂ := fun z => φ (r⁻¹ • (z - c x0))
  have hφr : ContDiff ℝ 2 φr := hφ.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hcr : HasCompactSupport φr := by
    refine hc.comp_homeomorph ((Homeomorph.subRight (c x0)).trans
      (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr0.ne')))
  have hcell : ∀ z ∈ cells S, ‖z - c x0‖ < 3 * r := by
    intro z hz
    obtain ⟨s, hs, hz⟩ := Set.mem_iUnion₂.1 hz
    have h2 : ‖z - c s‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 := hz.1
      have h2 := hz.2
      simp only [Complex.sub_re, Complex.sub_im, c]
      linarith
    have h3 : ‖c s - c x0‖ ≤ r := by
      rw [norm_sub_rev]
      exact hS s hs
    have h4 := norm_sub_le_norm_sub_add_norm_sub z (c s) (c x0)
    linarith
  have hφ1 : ∀ᶠ z in 𝓝ˢ (cells S), φr z = 1 := by
    have ho : IsOpen {z : ℂ | ‖z - c x0‖ < 3 * r} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhdsSet.2 hcell] with z hz
    refine h1 _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0), inv_mul_lt_iff₀ hr0]
    have : ‖z - c x0‖ < 3 * r := hz
    linarith
  have h5 := vit_triv h hφr hcr
  rw [vit_one h hφr hcr hφ1, vitb_scale φ (hφ.differentiable (by norm_num)) (c x0) hr0] at h5
  have h6 : ((‖a‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ‖a‖ := (ofReal_norm a).symm
  refine h6.trans_le ?_
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end

/-! ### Transform of the spread functional -/

section

open MathlibExt.Analysis.Complex.HartogsWanted (barDeriv)

private def nu1a_k (p : ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  conj (p - w) / ((‖p - w‖ ^ 2 + r * r : ℝ) : ℂ)

private theorem nu1a_D (p : ℂ) (r : ℝ) (w : ℂ) :
    ((‖p - w‖ ^ 2 + r * r : ℝ) : ℂ) = (p - w) * conj (p - w) + r * r := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

private theorem nu1a_Dpos (p : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) : 0 < ‖p - w‖ ^ 2 + r * r := by
  positivity

private theorem nu1a_Dne (p : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (p - w) * conj (p - w) + r * r ≠ (0 : ℂ) := by
  rw [← nu1a_D]
  exact_mod_cast (nu1a_Dpos p hr w).ne'

private theorem nu1a_hfd (p : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    DifferentiableAt ℝ (nu1a_k p r) w ∧ ∀ v, fderiv ℝ (nu1a_k p r) w v =
      (v * conj (p - w) ^ 2 - r * r * conj v) / ((‖p - w‖ ^ 2 + r * r : ℝ) : ℂ) ^ 2 := by
  have h1 : HasFDerivAt (fun w : ℂ => p - w) (-(ContinuousLinearMap.id ℝ ℂ)) w :=
    (hasFDerivAt_id w).const_sub p
  have h2 : HasFDerivAt (fun w : ℂ => conj (p - w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (-(ContinuousLinearMap.id ℝ ℂ))) w :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w h1
  have h3 := (h1.mul h2).add_const ((r : ℂ) * r)
  have hD := nu1a_Dne p hr w
  have h3' := ((hasDerivAt_inv hD).hasFDerivAt.restrictScalars ℝ).comp w h3
  have h4 := h2.mul h3'
  have he : nu1a_k p r = fun w => conj (p - w) * ((p - w) * conj (p - w) + r * r)⁻¹ := by
    funext w
    rw [nu1a_k, nu1a_D, div_eq_mul_inv]
  rw [he]
  refine ⟨h4.differentiableAt, fun v => ?_⟩
  have h5 := h4.fderiv
  rw [nu1a_D]
  refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h5).trans ?_
  simp
  field_simp
  ring

private theorem nu1a_cd (p : ℂ) {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (nu1a_k p r) := by
  have he : nu1a_k p r = fun w => conj (p - w) * ((p - w) * conj (p - w) + r * r)⁻¹ := by
    funext w
    rw [nu1a_k, nu1a_D, div_eq_mul_inv]
  rw [he]
  have h1 : ContDiff ℝ 2 (fun w : ℂ => p - w) := contDiff_const.sub contDiff_id
  have h2 : ContDiff ℝ 2 (fun w : ℂ => conj (p - w)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h1
  exact h2.mul (((h1.mul h2).add contDiff_const).fun_inv (nu1a_Dne p hr))

private theorem nu1a_nD (p : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖((‖p - w‖ ^ 2 + r * r : ℝ) : ℂ)‖ = ‖p - w‖ ^ 2 + r * r := by
  rw [Complex.norm_real, Real.norm_of_nonneg (nu1a_Dpos p hr w).le]

private theorem nu1a_fd (p : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖fderiv ℝ (nu1a_k p r) w‖ ≤ 1 / (‖p - w‖ ^ 2 + r * r) := by
  have hD := nu1a_Dpos p hr w
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [(nu1a_hfd p hr w).2 v, norm_div, norm_pow, nu1a_nD p hr w]
  have h : ‖v * conj (p - w) ^ 2 - r * r * conj v‖ ≤ (‖p - w‖ ^ 2 + r * r) * ‖v‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr.le]
    ring
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  field_simp

private theorem nu1a_bar (p : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖barDeriv (nu1a_k p r) w‖ = r ^ 2 / (‖p - w‖ ^ 2 + r * r) ^ 2 := by
  have h : barDeriv (nu1a_k p r) w =
      -((r : ℂ) ^ 2 / ((‖p - w‖ ^ 2 + r * r : ℝ) : ℂ) ^ 2) := by
    rw [barDeriv, (nu1a_hfd p hr w).2, (nu1a_hfd p hr w).2]
    have hD : ((‖p - w‖ ^ 2 + r * r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (nu1a_Dpos p hr w).ne'
    simp only [map_one, Complex.conj_I]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [h, norm_neg, norm_div, norm_pow, norm_pow, nu1a_nD p hr w, Complex.norm_real,
    Real.norm_of_nonneg hr.le]

private theorem nu1a_ksz (p : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) : ‖nu1a_k p r w‖ ≤ ‖p - w‖⁻¹ := by
  rw [nu1a_k, norm_div, nu1a_nD p hr w, RCLike.norm_conj]
  rcases (norm_nonneg (p - w)).eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [div_le_iff₀ (nu1a_Dpos p hr w)]
    rw [mul_add, sq, inv_mul_cancel_left₀ h.ne']
    have : 0 ≤ ‖p - w‖⁻¹ * (r * r) := by positivity
    linarith

private theorem nu1a_barmul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    barDeriv (fun w ↦ f w * g w) z = f z * barDeriv g z + barDeriv f z * g z := by
  have h : fderiv ℝ (fun w ↦ f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    fderiv_fun_mul hf hg
  simp only [barDeriv, h, add_apply, smul_apply,
    smul_eq_mul]
  ring

private theorem nu1a_barle (f : ℂ → ℂ) (z : ℂ) : ‖barDeriv f z‖ ≤ ‖fderiv ℝ f z‖ := by
  rw [barDeriv, norm_mul]
  have h1 := (fderiv ℝ f z).le_opNorm 1
  have h2 := (fderiv ℝ f z).le_opNorm Complex.I
  have h3 := norm_add_le (fderiv ℝ f z 1) (Complex.I * fderiv ℝ f z Complex.I)
  rw [norm_mul] at h3
  simp only [norm_one, Complex.norm_I, mul_one, one_mul] at h1 h2 h3
  have h4 : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by simp
  rw [h4]
  linarith

private def nu1a_g1 (u : ℂ) : ℝ := (Metric.closedBall (0 : ℂ) 1).indicator (fun u => ‖u‖⁻¹) u
private def nu1a_g2 (u : ℂ) : ℝ := ((1 + ‖u‖ ^ 2) ^ 2)⁻¹

private theorem nu1a_g1i : MeasureTheory.Integrable nu1a_g1 := by
  have h : MeasureTheory.LocallyIntegrable (fun u : ℂ => ‖u‖⁻¹) := by
    refine MeasureTheory.locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
      (Eventually.of_forall fun z => ?_) (by fun_prop)
    rw [Real.rpow_neg_one, one_mul, norm_inv, norm_norm]
  exact (h.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) 1)).integrable_indicator
    measurableSet_closedBall

private theorem nu1a_g2i : MeasureTheory.Integrable nu1a_g2 := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (r := 4)
    (μ := MeasureTheory.volume) (by norm_num [Complex.finrank_real_complex])
  refine h.congr (Eventually.of_forall fun u => ?_)
  have h0 : (0 : ℝ) ≤ 1 + ‖u‖ ^ 2 := by positivity
  change (1 + ‖u‖ ^ 2) ^ (-4 / 2 : ℝ) = ((1 + ‖u‖ ^ 2) ^ 2)⁻¹
  rw [show (-4 / 2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h0, Real.rpow_natCast]

private theorem nu1a_scale (g : ℂ → ℝ) (p : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫ w, (R ^ 2)⁻¹ * g (R⁻¹ • (w - p)) = ∫ w, g w := by
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun w => g (R⁻¹ • w)) p,
    MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg _ _ hR.le, Complex.finrank_real_complex,
    smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

private theorem nu1a_scalei {g : ℂ → ℝ} (hg : MeasureTheory.Integrable g) (p : ℂ) {R : ℝ}
    (hR : 0 < R) : MeasureTheory.Integrable fun w => (R ^ 2)⁻¹ * g (R⁻¹ • (w - p)) :=
  ((hg.comp_smul (inv_ne_zero hR.ne')).comp_sub_right p).const_mul _

private theorem nu1a_pt (p : ℂ) (r R N : ℝ) (φ : ℂ → ℂ) (hr : 0 < r) (hR : 0 < R) (hN : 0 ≤ N)
    (hφ : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ Metric.closedBall p R) (h1 : ∀ z, ‖φ z‖ ≤ 1)
    (h2 : ∀ z, ‖fderiv ℝ φ z‖ ≤ N / R) (z : ℂ) :
    ‖barDeriv (fun w => φ w * nu1a_k p r w) z‖ ≤
      N * ((R ^ 2)⁻¹ * nu1a_g1 (R⁻¹ • (z - p))) + (r ^ 2)⁻¹ * nu1a_g2 (r⁻¹ • (z - p)) := by
  rw [nu1a_barmul (hφ.differentiable (by norm_num) z) (nu1a_hfd p hr z).1, add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    by_cases hz : z ∈ tsupport φ
    · have hz' := hs hz
      rw [mem_closedBall_iff_norm] at hz'
      have hm : R⁻¹ • (z - p) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
          inv_mul_le_iff₀ hR]
        linarith
      rw [nu1a_g1, Set.indicator_of_mem hm, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        mul_inv, inv_inv]
      calc ‖barDeriv φ z‖ * ‖nu1a_k p r z‖ ≤ N / R * ‖p - z‖⁻¹ :=
            mul_le_mul ((nu1a_barle φ z).trans (h2 z)) (nu1a_ksz p hr z) (norm_nonneg _)
              (by positivity)
        _ = _ := by
            rw [norm_sub_rev]
            field_simp
    · have h0 : fderiv ℝ φ z = 0 := by
        by_contra h
        exact hz (support_fderiv_subset ℝ h)
      have h3 := nu1a_barle φ z
      rw [h0, norm_zero] at h3
      have h4 : ‖barDeriv φ z‖ = 0 := le_antisymm h3 (norm_nonneg _)
      rw [h4, zero_mul]
      have : 0 ≤ nu1a_g1 (R⁻¹ • (z - p)) := Set.indicator_nonneg (fun _ _ => by positivity) _
      positivity
  · rw [norm_mul, nu1a_bar p hr z]
    calc ‖φ z‖ * (r ^ 2 / (‖p - z‖ ^ 2 + r * r) ^ 2) ≤ 1 * (r ^ 2 / (‖p - z‖ ^ 2 + r * r) ^ 2) :=
          mul_le_mul_of_nonneg_right (h1 z) (by positivity)
      _ = _ := by
          rw [nu1a_g2, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, norm_sub_rev p z]
          field_simp
          ring

private theorem nu1a_int : ∃ C ≥ 1, ∀ (p : ℂ) (r R N : ℝ) (φ : ℂ → ℂ), 0 < r → 0 < R → 0 ≤ N →
    ContDiff ℝ 2 φ → tsupport φ ⊆ Metric.closedBall p R → (∀ z, ‖φ z‖ ≤ 1) →
    (∀ z, ‖fderiv ℝ φ z‖ ≤ N / R) →
    ∫ z, ‖barDeriv (fun w => φ w * nu1a_k p r w) z‖ ≤ C * (1 + N) := by
  have hi1 : 0 ≤ ∫ z, nu1a_g1 z := MeasureTheory.integral_nonneg fun z =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hi2 : 0 ≤ ∫ z, nu1a_g2 z := MeasureTheory.integral_nonneg fun z => by
    change (0 : ℝ) ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹
    positivity
  refine ⟨1 + (∫ z, nu1a_g1 z) + ∫ z, nu1a_g2 z, by linarith, ?_⟩
  intro p r R N φ hr hR hN hφ hs h1 h2
  have i1 := (nu1a_scalei nu1a_g1i p hR).const_mul N
  have i2 := nu1a_scalei nu1a_g2i p hr
  refine (MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
    (i1.add i2) (Eventually.of_forall (nu1a_pt p r R N φ hr hR hN hφ hs h1 h2))).trans ?_
  have e : ∫ z, (N * ((R ^ 2)⁻¹ * nu1a_g1 (R⁻¹ • (z - p))) +
      (r ^ 2)⁻¹ * nu1a_g2 (r⁻¹ • (z - p))) = N * (∫ z, nu1a_g1 z) + ∫ z, nu1a_g2 z := by
    rw [MeasureTheory.integral_add i1 i2, MeasureTheory.integral_const_mul, nu1a_scale _ p hR,
      nu1a_scale _ p hr]
  refine e.le.trans ?_
  have := mul_nonneg hN hi2
  nlinarith

private theorem nu1a_bump : ∃ C ≥ 1, ∀ (p : ℂ) (R : ℝ), 1 ≤ R → ∃ χ : ℂ → ℂ, ContDiff ℝ 2 χ ∧
    tsupport χ ⊆ Metric.closedBall p (2 * R) ∧ (∀ z, ‖χ z‖ ≤ 1) ∧
    (∀ z, ‖fderiv ℝ χ z‖ ≤ C / (2 * R)) ∧ ∀ z ∈ Metric.ball p R, χ z = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let h : ℂ → ℂ := fun z => (b z : ℂ)
  have hcd : ContDiff ℝ 2 h := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hcs : HasCompactSupport h := b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) rfl
  obtain ⟨A, hA⟩ := hcd.lipschitzWith_of_hasCompactSupport hcs (by norm_num)
  refine ⟨2 * A + 1, by have := A.2; linarith [show (0 : ℝ) ≤ A from A.2], fun p R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  refine ⟨fun z => h (R⁻¹ • (z - p)), ?_, ?_, ?_, ?_, ?_⟩
  · exact hcd.comp ((contDiff_id.sub contDiff_const).const_smul _)
  · refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_iff_norm]
    by_contra hlt
    push Not at hlt
    refine hz ?_
    change ((b (R⁻¹ • (z - p)) : ℝ) : ℂ) = 0
    rw [b.zero_of_le_dist, Complex.ofReal_zero]
    change 2 ≤ dist _ _
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, le_inv_mul_iff₀ hR0]
    linarith
  · intro z
    change ‖((b (R⁻¹ • (z - p)) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  · intro z
    have hl : LipschitzWith (A * ‖R⁻¹‖₊) (fun z => h (R⁻¹ • (z - p))) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      refine (hA.dist_le_mul _ _).trans (le_of_eq ?_)
      rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, dist_eq_norm,
        sub_sub_sub_cancel_right, mul_assoc]
    refine (norm_fderiv_le_of_lipschitz ℝ hl).trans ?_
    rw [NNReal.coe_mul, coe_nnNorm, norm_inv, Real.norm_of_nonneg hR0.le, ← div_eq_mul_inv,
      div_le_div_iff₀ hR0 (by positivity)]
    nlinarith [show (0 : ℝ) ≤ A from A.2]
  · intro z hz
    change ((b (R⁻¹ • (z - p)) : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall, Complex.ofReal_one]
    change _ ∈ Metric.closedBall (0 : ℂ) 1
    rw [mem_ball_iff_norm] at hz
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
      inv_mul_le_iff₀ hR0]
    linarith

private theorem nu1a_cellsub {s : P} {z : ℂ} (hz : z ∈ cell s) : ‖z - c s‖ < 1 := by
  obtain ⟨h1, h2⟩ := hz
  have h3 : ‖z - c s‖ ^ 2 = (z.re - s.1) ^ 2 + (z.im - s.2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, c]
    ring
  have h4 : (z.re - s.1) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h5 : (z.im - s.2) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [h3]
  norm_num at h4 h5 ⊢
  linarith

private theorem nu1a_real {w : ℂ} {A : ℝ} {m : ℝ≥0∞} (hA : 0 ≤ A) (hm : m ≠ ⊤)
    (h : ENNReal.ofReal ‖w‖ ≤ ENNReal.ofReal A * m) : ‖w‖ ≤ A * m.toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hA] at h1

private theorem nu1a_prsub {S : Finset P} {f : ℂ → ℂ} {a : ℂ} (h : AF S f a) {φ g : ℂ → ℂ} (e : ℂ)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hg : ContDiff ℝ 2 g) :
    pr f S (fun z => φ z * (g z - e)) = pr f S (fun z => φ z * g z) - e * pr f S φ := by
  have h1 := vit_sum h (Finset.univ : Finset Bool)
    (fun i => bif i then (fun z => φ z * g z) else φ) (fun i => bif i then 1 else -e)
    (by
      intro i _
      cases i
      · exact hφ
      · exact hφ.mul hg)
    (by
      intro i _
      cases i
      · exact hc
      · exact hc.mul_right)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, one_mul] at h1
  have h2 : (fun z => φ z * (g z - e)) = fun z => φ z * g z + -e * φ z := by
    funext z
    ring
  rw [h2, h1]
  ring

private theorem nu1a_kK (p y : P) (r : ℝ) : K (cst r) p y = nu1a_k (c p) r (c y) := rfl

/-- hypotheses on the bump of one tile -/
private structure nu1a_T (S S' : Finset P) (Cψ : ℝ) (x : P) (k : ℕ) (φ : ℂ → ℂ) : Prop where
  sub : S' ⊆ S
  cd : ContDiff ℝ 2 φ
  ts : tsupport φ ⊆ Metric.closedBall (c x) (3 * 2 ^ k)
  le : ∀ z, ‖φ z‖ ≤ 1
  fd : ∀ z, ‖fderiv ℝ φ z‖ ≤ Cψ / 2 ^ k
  ce : ∀ s ∈ S, (cell s ∩ tsupport φ).Nonempty → s ∈ S'
  sm : ∀ s ∈ S', dst x s ≤ 6 * 2 ^ k

private theorem nu1a_T.cs {S S' : Finset P} {Cψ : ℝ} {x : P} {k : ℕ} {φ : ℂ → ℂ}
    (h : nu1a_T S S' Cψ x k φ) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans h.ts)

private theorem nu1a_c1 (Cψ : ℝ) (hC : 1 ≤ Cψ) : ∃ C > 0, ∀ (S S' : Finset P) (f : ℂ → ℂ) (a : ℂ),
    AF S f a → ∀ (x : P) (k : ℕ) (φ : ℂ → ℂ), nu1a_T S S' Cψ x k φ →
    ENNReal.ofReal ‖pr f S φ‖ ≤ ENNReal.ofReal C * analyticCapacity (cells S') := by
  obtain ⟨C1, hC1, h1⟩ := vit_loc
  refine ⟨C1 * (3 * Cψ), by positivity, fun S S' f a hA x k φ h => ?_⟩
  refine h1 S S' f a hA h.sub φ (3 * Cψ) (3 * 2 ^ k) (c x) h.cd (by positivity) (by positivity)
    h.ts h.ce (fun z => (h.le z).trans (by linarith)) fun z => (h.fd z).trans (le_of_eq ?_)
  rw [mul_div_mul_left _ _ (by norm_num)]

private theorem nu1a_cap : ∃ C > 0, ∀ (S S' : Finset P) (Cψ : ℝ) (x : P) (k : ℕ) (φ : ℂ → ℂ),
    nu1a_T S S' Cψ x k φ → analyticCapacity (cells S') ≠ ⊤ ∧
      (analyticCapacity (cells S')).toReal ≤ C * 2 ^ k := by
  obtain ⟨C2, hC2, h2⟩ := cap_le_size
  refine ⟨C2 * 6, by positivity, fun S S' Cψ x k φ h => ?_⟩
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h3 := h2 S' x (6 * 2 ^ k) (by linarith) h.sm
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3, ?_⟩
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_ofReal (by positivity)] at h4
  linarith

private theorem nu1a_avg : ∃ C > 0, ∀ (p x : P) (k : ℕ) (r : ℝ), 1 ≤ r →
    ‖∑ y ∈ ts k x, K (cst r) p y‖ ≤ C * 2 ^ k := by
  obtain ⟨C3, hC3, h3⟩ := grid_sum
  refine ⟨4 * C3, by positivity, fun p x k r hr => ?_⟩
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h4 := (h3 (ts k x) p x (2 * 2 ^ k) (by linarith)
    fun y hy => dst_of_q (mem_ts.1 hy).symm).2
  refine (norm_sum_le _ _).trans ?_
  have h5 : ∀ y ∈ ts k x, ‖K (cst r) p y‖ ≤ 2 * (1 / (dst p y + 1)) := fun y _ => by
    refine (ker_size (lip_cst hr) p y).trans ?_
    have hd : 0 ≤ dst p y := norm_nonneg _
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by simpa [cst] using hr)
  refine (Finset.sum_le_sum h5).trans ?_
  rw [← Finset.mul_sum]
  linarith

private theorem nu1a_four (k : ℕ) : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]
  norm_num

private theorem nu1a_near1 (Cψ : ℝ) (hC : 1 ≤ Cψ) : ∃ C > 0, ∀ (S S' : Finset P) (f : ℂ → ℂ)
    (a : ℂ), AF S f a → ∀ (x : P) (k : ℕ) (φ : ℂ → ℂ), nu1a_T S S' Cψ x k φ →
    ∀ (p : P) (r : ℝ), 1 ≤ r →
      ‖pr f S φ / 4 ^ k * ∑ y ∈ ts k x, K (cst r) p y‖ ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := nu1a_c1 Cψ hC
  obtain ⟨C2, hC2, h2⟩ := nu1a_cap
  obtain ⟨C3, hC3, h3⟩ := nu1a_avg
  refine ⟨C1 * C2 * C3, by positivity, fun S S' f a hA x k φ h p r hr => ?_⟩
  obtain ⟨h4, h5⟩ := h2 S S' Cψ x k φ h
  have h6 := nu1a_real hC1.le h4 (h1 S S' f a hA x k φ h)
  have h7 : ‖pr f S φ‖ ≤ C1 * (C2 * 2 ^ k) := h6.trans (mul_le_mul_of_nonneg_left h5 hC1.le)
  have h8 := h3 p x k r hr
  have hL : (0 : ℝ) < 2 ^ k := by positivity
  rw [norm_mul, norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp, nu1a_four]
  calc ‖pr f S φ‖ / (2 ^ k * 2 ^ k) * ‖∑ y ∈ ts k x, K (cst r) p y‖
      ≤ C1 * (C2 * 2 ^ k) / (2 ^ k * 2 ^ k) * (C3 * 2 ^ k) := by gcongr
    _ = C1 * C2 * C3 := by field_simp

private theorem nu1a_near2 (Cψ : ℝ) (hC : 1 ≤ Cψ) : ∃ C > 0, ∀ (S S' : Finset P) (f : ℂ → ℂ)
    (a : ℂ), AF S f a → ∀ (x : P) (k : ℕ) (φ : ℂ → ℂ), nu1a_T S S' Cψ x k φ →
    ∀ (p : P) (r : ℝ), 1 ≤ r → dst p x ≤ 10 * 2 ^ k →
      ‖pr f S (fun z => φ z * nu1a_k (c p) r z)‖ ≤ C := by
  obtain ⟨C4, hC4, h4⟩ := nu1a_int
  refine ⟨C4 * (1 + 13 * Cψ), by positivity, fun S S' f a hA x k φ h p r hr hd => ?_⟩
  have hr0 : 0 < r := by linarith
  refine (vit_triv hA (h.cd.mul (nu1a_cd (c p) hr0)) h.cs.mul_right).trans ?_
  refine h4 (c p) r (13 * 2 ^ k) (13 * Cψ) φ hr0 (by positivity) (by positivity) h.cd
    (h.ts.trans fun z hz => ?_) h.le fun z => (h.fd z).trans (le_of_eq ?_)
  · rw [mem_closedBall_iff_norm] at hz ⊢
    have h5 := norm_sub_le_norm_sub_add_norm_sub z (c x) (c p)
    have h6 : ‖c x - c p‖ ≤ 10 * 2 ^ k := by
      rw [norm_sub_rev]
      exact hd
    linarith
  · rw [mul_div_mul_left _ _ (by norm_num)]

/-- oscillation of the kernel on a far tile -/
private theorem nu1a_osc (p x : P) {L r : ℝ} (hL : 1 ≤ L) (hr : 1 ≤ r) (hd : 10 * L < dst p x)
    {z w : ℂ} (hz : ‖z - c x‖ ≤ 3 * L) (hw : ‖w - c x‖ ≤ 2 * L) :
    ‖fderiv ℝ (nu1a_k (c p) r) z‖ ≤ 4 / dst p x ^ 2 ∧
    ‖nu1a_k (c p) r z - nu1a_k (c p) r w‖ ≤ 20 * L / dst p x ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < dst p x := by linarith
  have h1 : ∀ z ∈ Metric.closedBall (c x) (3 * L),
      ‖fderiv ℝ (nu1a_k (c p) r) z‖ ≤ 4 / dst p x ^ 2 := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    refine (nu1a_fd (c p) hr0 z).trans ?_
    have h2 := norm_sub_le_norm_sub_add_norm_sub (c p) z (c x)
    have h3 : dst p x = ‖c p - c x‖ := rfl
    have h4 : dst p x / 2 ≤ ‖c p - z‖ := by linarith
    have h5 : (dst p x / 2) ^ 2 ≤ ‖c p - z‖ ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
    have h6 : 0 < r * r := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hz' : z ∈ Metric.closedBall (c x) (3 * L) := mem_closedBall_iff_norm.2 hz
  have hw' : w ∈ Metric.closedBall (c x) (3 * L) := mem_closedBall_iff_norm.2 (by linarith)
  refine ⟨h1 z hz', ?_⟩
  refine ((convex_closedBall (c x) (3 * L)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (nu1a_hfd (c p) hr0 y).1) h1 hw' hz').trans ?_
  have h7 := norm_sub_le_norm_sub_add_norm_sub z (c x) w
  rw [norm_sub_rev (c x) w] at h7
  calc 4 / dst p x ^ 2 * ‖z - w‖ ≤ 4 / dst p x ^ 2 * (5 * L) := by gcongr; linarith
    _ = _ := by ring

private theorem nu1a_osc2 (p x : P) (k : ℕ) {r : ℝ} (hr : 1 ≤ r) (hd : 10 * 2 ^ k < dst p x)
    {z : ℂ} (hz : ‖z - c x‖ ≤ 3 * 2 ^ k) :
    ‖nu1a_k (c p) r z - (∑ y ∈ ts k x, K (cst r) p y) / 4 ^ k‖ ≤ 20 * 2 ^ k / dst p x ^ 2 := by
  have hL : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : nu1a_k (c p) r z - (∑ y ∈ ts k x, K (cst r) p y) / 4 ^ k =
      (∑ y ∈ ts k x, (nu1a_k (c p) r z - nu1a_k (c p) r (c y))) / 4 ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_ts, nsmul_eq_mul, sub_div]
    push_cast
    rw [mul_div_cancel_left₀ _ h4]
    rfl
  rw [h1, norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp, div_le_iff₀ (by positivity)]
  refine (norm_sum_le_of_le _ fun y hy => (nu1a_osc p x hL hr hd hz (w := c y) ?_).2).trans ?_
  · have := dst_of_q (mem_ts.1 hy)
    exact this
  · rw [Finset.sum_const, card_ts, nsmul_eq_mul]
    push_cast
    rw [mul_comm]

private theorem nu1a_far (Cψ : ℝ) (hC : 1 ≤ Cψ) : ∃ C > 0, ∀ (S S' : Finset P) (f : ℂ → ℂ)
    (a : ℂ), AF S f a → ∀ (x : P) (k : ℕ) (φ : ℂ → ℂ), nu1a_T S S' Cψ x k φ →
    ∀ (p : P) (r : ℝ), 1 ≤ r → 10 * 2 ^ k < dst p x →
      ‖pr f S φ / 4 ^ k * ∑ y ∈ ts k x, K (cst r) p y -
        pr f S (fun z => φ z * nu1a_k (c p) r z)‖ ≤
      C * (2 ^ k * (analyticCapacity (cells S')).toReal / dst p x ^ 2) := by
  obtain ⟨C1, hC1, h1⟩ := vit_loc
  obtain ⟨C2, hC2, h2⟩ := nu1a_cap
  refine ⟨C1 * (3 * (4 + 20 * Cψ)), by positivity, fun S S' f a hA x k φ h p r hr hd => ?_⟩
  have hr0 : 0 < r := by linarith
  have hL : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hd0 : 0 < dst p x := by linarith
  set e : ℂ := (∑ y ∈ ts k x, K (cst r) p y) / 4 ^ k with he
  have hk := nu1a_cd (c p) hr0
  have h3 := nu1a_prsub hA e h.cd h.cs hk
  have h4 : pr f S φ / 4 ^ k * ∑ y ∈ ts k x, K (cst r) p y -
      pr f S (fun z => φ z * nu1a_k (c p) r z) =
      -pr f S (fun z => φ z * (nu1a_k (c p) r z - e)) := by
    rw [h3, he]
    ring
  rw [h4, norm_neg]
  have hts : tsupport (fun z => φ z * (nu1a_k (c p) r z - e)) ⊆ tsupport φ :=
    closure_mono (Function.support_mul_subset_left _ _)
  have hz : ∀ z ∈ tsupport φ, ‖z - c x‖ ≤ 3 * 2 ^ k := fun z hz =>
    mem_closedBall_iff_norm.1 (h.ts hz)
  have hcd : ContDiff ℝ 2 (fun z => φ z * (nu1a_k (c p) r z - e)) :=
    h.cd.mul (hk.sub contDiff_const)
  have hN : 0 ≤ 3 * (4 + 20 * Cψ) * 2 ^ k / dst p x ^ 2 := by positivity
  have h5 := h1 S S' f a hA h.sub _ (3 * (4 + 20 * Cψ) * 2 ^ k / dst p x ^ 2) (3 * 2 ^ k) (c x)
    hcd hN (by positivity) (hts.trans h.ts)
    (fun s hs hne => h.ce s hs (hne.mono (Set.inter_subset_inter_right _ hts))) ?_ ?_
  · refine (nu1a_real (by positivity) (h2 S S' Cψ x k φ h).1 h5).trans (le_of_eq ?_)
    ring
  · intro z
    by_cases hzt : z ∈ tsupport φ
    · rw [norm_mul]
      have h6 := nu1a_osc2 p x k hr hd (hz z hzt)
      calc ‖φ z‖ * ‖nu1a_k (c p) r z - e‖ ≤ 1 * (20 * 2 ^ k / dst p x ^ 2) :=
            mul_le_mul (h.le z) h6 (norm_nonneg _) zero_le_one
        _ ≤ _ := by
            rw [one_mul]
            gcongr
            linarith
    · rw [image_eq_zero_of_notMem_tsupport hzt, zero_mul, norm_zero]
      exact hN
  · intro z
    by_cases hzt : z ∈ tsupport φ
    · have h6 := nu1a_osc2 p x k hr hd (hz z hzt)
      have h7 := (nu1a_osc p x hL hr hd (hz z hzt) (w := c x) (by simp)).1
      have h8 : fderiv ℝ (fun z => φ z * (nu1a_k (c p) r z - e)) z =
          φ z • fderiv ℝ (nu1a_k (c p) r) z + (nu1a_k (c p) r z - e) • fderiv ℝ φ z := by
        rw [fderiv_fun_mul (h.cd.differentiable (by norm_num) z)
          (((nu1a_hfd (c p) hr0 z).1).sub_const e), fderiv_sub_const]
      rw [h8]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      calc ‖φ z‖ * ‖fderiv ℝ (nu1a_k (c p) r) z‖ + ‖nu1a_k (c p) r z - e‖ * ‖fderiv ℝ φ z‖
          ≤ 1 * (4 / dst p x ^ 2) + 20 * 2 ^ k / dst p x ^ 2 * (Cψ / 2 ^ k) := by
            gcongr
            · exact h.le z
            · exact h.fd z
        _ = _ := by field_simp
    · have h0 : fderiv ℝ (fun z => φ z * (nu1a_k (c p) r z - e)) z = 0 := by
        by_contra h9
        exact hzt (hts (support_fderiv_subset ℝ h9))
      rw [h0, norm_zero]
      positivity

private theorem nu1a_tile (Cψ : ℝ) (hC : 1 ≤ Cψ) : ∃ C > 0, ∀ (S S' : Finset P) (f : ℂ → ℂ)
    (a : ℂ), AF S f a → ∀ (x : P) (k : ℕ) (φ : ℂ → ℂ), nu1a_T S S' Cψ x k φ →
    ∀ (p : P) (r : ℝ), 1 ≤ r →
      ‖pr f S φ / 4 ^ k * ∑ y ∈ ts k x, K (cst r) p y -
        pr f S (fun z => φ z * nu1a_k (c p) r z)‖ ≤
      C * if dst p x ≤ 10 * 2 ^ k then 1 else
        2 ^ k * (analyticCapacity (cells S')).toReal / dst p x ^ 2 := by
  obtain ⟨C1, hC1, h1⟩ := nu1a_near1 Cψ hC
  obtain ⟨C2, hC2, h2⟩ := nu1a_near2 Cψ hC
  obtain ⟨C3, hC3, h3⟩ := nu1a_far Cψ hC
  refine ⟨C1 + C2 + C3, by positivity, fun S S' f a hA x k φ h p r hr => ?_⟩
  split_ifs with hd
  · refine (norm_sub_le _ _).trans ?_
    have h4 := h1 S S' f a hA x k φ h p r hr
    have h5 := h2 S S' f a hA x k φ h p r hr hd
    linarith
  · refine (h3 S S' f a hA x k φ h p r hr (not_le.1 hd)).trans ?_
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    have : 0 ≤ (analyticCapacity (cells S')).toReal := ENNReal.toReal_nonneg
    positivity

private theorem nu1a_nhd {S : Finset P} {Q : ℂ → Prop} (h : ∀ s ∈ S, ∀ z, ‖z - c s‖ < 1 → Q z) :
    ∀ᶠ z in 𝓝ˢ (cells S), Q z := by
  have ho : IsOpen (⋃ s ∈ S, Metric.ball (c s) 1) :=
    isOpen_biUnion fun s _ => Metric.isOpen_ball
  have hs : cells S ⊆ ⋃ s ∈ S, Metric.ball (c s) 1 :=
    Set.iUnion₂_mono fun s _ z hz => mem_ball_iff_norm.2 (nu1a_cellsub hz)
  filter_upwards [ho.mem_nhdsSet.2 hs] with z hz
  simp only [Set.mem_iUnion, mem_ball_iff_norm] at hz
  obtain ⟨s, hs, hz⟩ := hz
  exact h s hs z hz

private theorem nu1a_glob : ∃ C ≥ 1, ∀ (S : Finset P) (f : ℂ → ℂ) (a : ℂ), AF S f a →
    ∀ Φ : ℂ → ℂ, ContDiff ℝ 2 Φ → HasCompactSupport Φ →
    (∀ s ∈ S, ∀ z, ‖z - c s‖ < 1 → Φ z = 1) → ∀ (p : P) (r : ℝ), 1 ≤ r →
    ‖pr f S (fun z => Φ z * nu1a_k (c p) r z)‖ ≤ C := by
  obtain ⟨C4, hC4, h4⟩ := nu1a_int
  obtain ⟨C5, hC5, h5⟩ := nu1a_bump
  refine ⟨C4 * (1 + C5), by nlinarith, fun S f a hA Φ hΦ hc h1 p r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hk := nu1a_cd (c p) hr0
  set R : ℝ := 1 + ∑ s ∈ S, dst p s with hR
  have hR1 : ∀ s ∈ S, dst p s + 1 ≤ R := fun s hs => by
    have := Finset.single_le_sum (f := fun s => dst p s) (fun i _ => norm_nonneg _) hs
    linarith
  have hR0 : 1 ≤ R := by
    have : 0 ≤ ∑ s ∈ S, dst p s := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  obtain ⟨χ, k1, k2, k3, k4, k5⟩ := h5 (c p) R hR0
  have hcχ : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans k2)
  have h6 : pr f S (fun z => Φ z * nu1a_k (c p) r z) =
      pr f S (fun z => χ z * nu1a_k (c p) r z) := by
    refine vit_congr hA (hΦ.mul hk) hc.mul_right (k1.mul hk) hcχ.mul_right
      (nu1a_nhd fun s hs z hz => ?_)
    rw [h1 s hs z hz, k5 z]
    rw [mem_ball_iff_norm]
    have h7 := norm_sub_le_norm_sub_add_norm_sub z (c s) (c p)
    have h8 := hR1 s hs
    rw [dst_comm] at h8
    have h9 : dst s p = ‖c s - c p‖ := rfl
    linarith
  rw [h6]
  refine (vit_triv hA (k1.mul hk) hcχ.mul_right).trans ?_
  exact h4 (c p) r (2 * R) C5 χ hr0 (by linarith) (by linarith) k1 k2 k3 k4

open scoped Classical in
private theorem nu1a_mem {S : Finset P} {lev : P → ℕ} {x s : P} : s ∈ near S lev x ↔
    s ∈ S ∧ ∃ y, tile lev y = tile lev x ∧ dst y s ≤ 4 * 2 ^ lev x := Finset.mem_filter

private theorem nu1a_mkT {Cψ : ℝ} {S : Finset P} {lev : P → ℕ} {x : P}
    {g : ℂ → ℝ} (hcd : ContDiff ℝ 2 g) (h01 : ∀ z, 0 ≤ g z ∧ g z ≤ 1)
    (hs : ∀ z ∈ tsupport g, ∃ y, tile lev y = tile lev x ∧ ‖z - c y‖ ≤ 2 ^ lev x)
    (hf : ∀ z, ‖fderiv ℝ g z‖ ≤ Cψ / 2 ^ lev x) :
    nu1a_T S (near S lev x) Cψ x (lev x) (fun z => (g z : ℂ)) := by
  have hL : (1 : ℝ) ≤ 2 ^ lev x := one_le_pow₀ (by norm_num)
  have hts : tsupport (fun z => (g z : ℂ)) ⊆ tsupport g := by
    refine closure_mono fun z hz => ?_
    rw [Function.mem_support] at hz ⊢
    exact fun h => hz (by rw [h, Complex.ofReal_zero])
  have hq : ∀ y, tile lev y = tile lev x → dst x y ≤ 2 * 2 ^ lev x := fun y hy => by
    have h1 : lev y = lev x := congrArg Prod.fst hy
    have h2 : q 0 (lev y) y = q 0 (lev x) x := congrArg Prod.snd hy
    rw [h1] at h2
    exact dst_of_q h2.symm
  refine ⟨fun s hs => (nu1a_mem.1 hs).1, Complex.ofRealCLM.contDiff.comp hcd, fun z hz => ?_,
    fun z => ?_, fun z => ?_, fun s hs' hne => ?_, fun s hs' => ?_⟩
  · obtain ⟨y, hy, hz'⟩ := hs z (hts hz)
    rw [mem_closedBall_iff_norm]
    have h1 := hq y hy
    rw [dst_comm] at h1
    have h2 : dst y x = ‖c y - c x‖ := rfl
    have h3 := norm_sub_le_norm_sub_add_norm_sub z (c y) (c x)
    linarith
  · rw [Complex.norm_real, Real.norm_of_nonneg (h01 z).1]
    exact (h01 z).2
  · have h1 : HasFDerivAt (fun z => (g z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hcd.differentiable (by norm_num) z).hasFDerivAt
    rw [h1.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact hf z
  · obtain ⟨z, hz1, hz2⟩ := hne
    obtain ⟨y, hy, hz'⟩ := hs z (hts hz2)
    refine nu1a_mem.2 ⟨hs', y, hy, ?_⟩
    have h1 := nu1a_cellsub hz1
    have h2 : dst y s = ‖c y - c s‖ := rfl
    have h3 := norm_sub_le_norm_sub_add_norm_sub (c y) z (c s)
    rw [norm_sub_rev (c y) z] at h3
    linarith
  · obtain ⟨_, y, hy, h1⟩ := nu1a_mem.1 hs'
    have h2 := dst_tri x y s
    have h3 := hq y hy
    linarith

/-- estimate of the transform of the smeared localized functional, tile by tile. `ψ` is the
partition
of unity of `pou` -/
private theorem nu_trans (Cψ : ℝ) (hC : 1 ≤ Cψ) : ∃ C ≥ 1, ∀ (S : Finset P) (f : ℂ → ℂ) (a : ℂ), AF
    S f a →
    ∀ lev : P → ℕ, Wh lev → ∀ ψ : P → ℂ → ℝ, (∀ x y, tile lev x = tile lev y → ψ x = ψ y) →
    (∀ x, ContDiff ℝ 2 (ψ x)) → (∀ x z, 0 ≤ ψ x z ∧ ψ x z ≤ 1) →
    (∀ x, ∀ z ∈ tsupport (ψ x), ∃ y, tile lev y = tile lev x ∧ ‖z - c y‖ ≤ 2 ^ lev x) →
    (∀ x z, ‖fderiv ℝ (ψ x) z‖ ≤ Cψ / 2 ^ lev x) →
    (∀ (z : ℂ) (I : Finset P), Set.InjOn (tile lev) I →
      (∀ x, ψ x z ≠ 0 → ∃ y ∈ I, tile lev y = tile lev x) → ∑ x ∈ I, ψ x z = 1) →
    ∀ I : Finset P, Set.InjOn (tile lev) I →
    (∀ x, (near S lev x).Nonempty → ∃ y ∈ I, tile lev y = tile lev x) →
    (∀ x, ENNReal.ofReal ‖pr f S (fun z => (ψ x z : ℂ))‖ ≤
      ENNReal.ofReal C * analyticCapacity (cells (near S lev x))) ∧
    ∑ x ∈ I, pr f S (fun z => (ψ x z : ℂ)) = a ∧
    ∀ (p : P) (r : ℝ), 1 ≤ r →
      ‖∑ x ∈ I, pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x * ∑ y ∈ ts (lev x) x, K (cst r) p y‖ ≤
        C * (1 + ∑ x ∈ I, if dst p x ≤ 10 * 2 ^ lev x then 1 else
          2 ^ lev x * (analyticCapacity (cells (near S lev x))).toReal / dst p x ^ 2) := by
  obtain ⟨C1, hC1, h1⟩ := nu1a_c1 Cψ hC
  obtain ⟨C2, hC2, h2⟩ := nu1a_tile Cψ hC
  obtain ⟨C3, hC3, h3⟩ := nu1a_glob
  refine ⟨C1 + C2 + C3, by linarith, ?_⟩
  intro S f a hA lev _ ψ _ hcd h01 hs hf hone I hI hrep
  have hT : ∀ x, nu1a_T S (near S lev x) Cψ x (lev x) (fun z => (ψ x z : ℂ)) := fun x =>
    nu1a_mkT (hcd x) (h01 x) (hs x) (hf x)
  have hΦcd : ContDiff ℝ 2 (fun z => ∑ x ∈ I, (ψ x z : ℂ)) :=
    ContDiff.sum fun x _ => (hT x).cd
  have hΦcs : HasCompactSupport (fun z => ∑ x ∈ I, (ψ x z : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (I.isCompact_biUnion fun x _ => (hT x).cs) fun z hz => ?_
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact Set.mem_biUnion (Finset.mem_coe.2 hx) (subset_tsupport _ hne)
  have hΦ1 : ∀ s ∈ S, ∀ z, ‖z - c s‖ < 1 → (∑ x ∈ I, (ψ x z : ℂ)) = 1 := by
    intro s hs' z hz
    rw [← Complex.ofReal_sum, hone z I hI, Complex.ofReal_one]
    intro x hx
    refine hrep x ⟨s, ?_⟩
    obtain ⟨y, hy, hz'⟩ := hs x z (subset_tsupport _ hx)
    refine nu1a_mem.2 ⟨hs', y, hy, ?_⟩
    have hL : (1 : ℝ) ≤ 2 ^ lev x := one_le_pow₀ (by norm_num)
    have h5 : dst y s = ‖c y - c s‖ := rfl
    have h6 := norm_sub_le_norm_sub_add_norm_sub (c y) z (c s)
    rw [norm_sub_rev (c y) z] at h6
    linarith
  refine ⟨fun x => ?_, ?_, fun p r hr => ?_⟩
  · refine (h1 S _ f a hA x _ _ (hT x)).trans ?_
    gcongr
    linarith
  · have h5 := vit_sum hA I (fun x z => (ψ x z : ℂ)) (fun _ => 1) (fun x _ => (hT x).cd)
      fun x _ => (hT x).cs
    simp only [one_mul] at h5
    rw [← h5]
    exact vit_one hA hΦcd hΦcs (nu1a_nhd hΦ1)
  · have hk := nu1a_cd (c p) (r := r) (by linarith)
    have h5 := vit_sum hA I (fun x z => (ψ x z : ℂ) * nu1a_k (c p) r z) (fun _ => 1)
      (fun x _ => (hT x).cd.mul hk) fun x _ => (hT x).cs.mul_right
    simp only [one_mul, ← Finset.sum_mul] at h5
    have h6 := h3 S f a hA _ hΦcd hΦcs hΦ1 p r hr
    rw [h5] at h6
    have h7 := norm_sum_le_of_le I fun x _ => h2 S _ f a hA x _ _ (hT x) p r hr
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h7
    set X := ∑ x ∈ I, pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x *
      ∑ y ∈ ts (lev x) x, K (cst r) p y
    set Y := ∑ x ∈ I, pr f S (fun z => (ψ x z : ℂ) * nu1a_k (c p) r z)
    have h8 : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
      have := norm_add_le (X - Y) Y
      rwa [sub_add_cancel] at this
    have h9 : 0 ≤ ∑ x ∈ I, if dst p x ≤ 10 * 2 ^ lev x then (1 : ℝ) else
        2 ^ lev x * (analyticCapacity (cells (near S lev x))).toReal / dst p x ^ 2 := by
      refine Finset.sum_nonneg fun x _ => ?_
      split_ifs
      · exact zero_le_one
      · have : 0 ≤ (analyticCapacity (cells (near S lev x))).toReal := ENNReal.toReal_nonneg
        positivity
    set Z := ∑ x ∈ I, if dst p x ≤ 10 * 2 ^ lev x then (1 : ℝ) else
        2 ^ lev x * (analyticCapacity (cells (near S lev x))).toReal / dst p x ^ 2
    have h10 : 0 ≤ C1 * (1 + Z) := by positivity
    have h11 : 0 ≤ C3 * Z := mul_nonneg (by linarith) h9
    nlinarith

end

/-! ### The spread functional on squares -/

section

private abbrev nu1b_bar := MathlibExt.Analysis.Complex.HartogsWanted.barDeriv

private theorem nu1b_tile {lev : P → ℕ} {x y : P} (h : tile lev x = tile lev y) :
    lev x = lev y ∧ q 0 (lev x) x = q 0 (lev x) y := by
  have h1 : lev x = lev y := congrArg Prod.fst h
  have h2 : q 0 (lev x) x = q 0 (lev y) y := congrArg Prod.snd h
  exact ⟨h1, by rw [h2, h1]⟩

private theorem nu1b_dst {lev : P → ℕ} {x y : P} (h : tile lev x = tile lev y) :
    dst x y ≤ 2 * 2 ^ lev x := dst_of_q (nu1b_tile h).2

private theorem nu1b_ts {lev : P → ℕ} {x y : P} (h : tile lev x = tile lev y) :
    ts (lev x) x = ts (lev y) y := by
  obtain ⟨h1, h2⟩ := nu1b_tile h
  ext p
  rw [mem_ts, mem_ts, h2, h1]

private theorem nu1b_sum {lev : P → ℕ} {g : P → ℂ} (hg : ∀ x y, tile lev x = tile lev y → g x = g y)
    {I J : Finset P} (hI : Set.InjOn (tile lev) I) (hJ : Set.InjOn (tile lev) J)
    (h1 : ∀ x ∈ I, g x ≠ 0 → ∃ y ∈ J, tile lev y = tile lev x)
    (h2 : ∀ x ∈ J, g x ≠ 0 → ∃ y ∈ I, tile lev y = tile lev x) :
    ∑ x ∈ I, g x = ∑ x ∈ J, g x := by
  classical
  choose! e he he' using h1
  refine Finset.sum_bij_ne_zero (fun x _ _ => e x) (fun x hx hx' => he x hx hx') ?_ ?_ ?_
  · intro x hx hx' y hy hy' hxy
    refine hI hx hy ?_
    rw [← he' x hx hx', ← he' y hy hy', hxy]
  · intro y hy hy'
    obtain ⟨x, hx, hxy⟩ := h2 y hy hy'
    have hx' : g x ≠ 0 := by rwa [hg x y hxy]
    exact ⟨x, hx, hx', hJ (he x hx hx') hy ((he' x hx hx').trans hxy)⟩
  · intro x hx hx'
    exact (hg _ _ (he' x hx hx')).symm

/-! #### Combinatorics of a square -/
private def nu1b_sq (w v : P) (j : ℕ) : Finset P :=
  Finset.Ico (v.1 * 2 ^ j - w.1) (v.1 * 2 ^ j - w.1 + 2 ^ j) ×ˢ
    Finset.Ico (v.2 * 2 ^ j - w.2) (v.2 * 2 ^ j - w.2 + 2 ^ j)

private theorem nu1b_mem_sq {w v : P} {j : ℕ} {y : P} : y ∈ nu1b_sq w v j ↔ q w j y = v := by
  have h2 : (0 : ℤ) < 2 ^ j := by positivity
  have key : ∀ a b d : ℤ, (a + b) / 2 ^ j = d ↔ d * 2 ^ j - b ≤ a ∧ a < d * 2 ^ j - b + 2 ^ j := by
    intro a b d
    rw [Int.ediv_eq_iff_of_pos h2]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [nu1b_sq, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, q, Prod.ext_iff, key, key]

private theorem nu1b_card_sq (w v : P) (j : ℕ) : (nu1b_sq w v j).card = 4 ^ j := by
  rw [nu1b_sq, Finset.card_product, Int.card_Ico, Int.card_Ico]
  have : (4 : ℕ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have h1 : ∀ a : ℤ, (a + 2 ^ j - a).toNat = 2 ^ j := by
    intro a
    rw [add_sub_cancel_left]
    exact_mod_cast Int.toNat_natCast (2 ^ j)
  rw [this, h1, h1]

private def nu1b_bd (a b n : ℤ) : Finset P :=
  ({a, a + n - 1} ×ˢ Finset.Ico b (b + n)) ∪ (Finset.Ico a (a + n) ×ˢ {b, b + n - 1})

private theorem nu1b_card_bd (a b : ℤ) (n : ℕ) : (nu1b_bd a b n).card ≤ 4 * n := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico]
  have h1 := Finset.card_le_two (a := a) (b := a + n - 1)
  have h2 := Finset.card_le_two (a := b) (b := b + n - 1)
  have h3 : (a + n - a).toNat = n := by simp
  have h4 : (b + n - b).toNat = n := by simp
  rw [h3, h4]
  nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_left n h2]

private theorem nu1b_seg {b n m t : ℤ} (hm : 0 < m) (hmn : m ≤ n) (h1 : b ≤ t) (h2 : t < b + n) :
    ∃ s, b ≤ s ∧ s + m ≤ b + n ∧ s ≤ t ∧ t < s + m := by
  rcases le_total t (b + n - m) with h | h
  · exact ⟨t, by omega, by omega, by omega, by omega⟩
  · exact ⟨b + n - m, by omega, by omega, by omega, by omega⟩

private theorem nu1b_real {a b m : ℤ} (h1 : a - b ≤ m) (h2 : b - a ≤ m) :
    |(a : ℝ) - b| ≤ m := by
  rw [abs_le]
  constructor
  · have : ((b - a : ℤ) : ℝ) ≤ m := by exact_mod_cast h2
    push_cast at this; linarith
  · have : ((a - b : ℤ) : ℝ) ≤ m := by exact_mod_cast h1
    push_cast at this; linarith

private theorem nu1b_int {a b : ℤ} {m : ℕ} {r : ℝ} (h : |(a : ℝ) - b| ≤ r) (hr : r ≤ 6 * m) :
    a - b ≤ 6 * m ∧ b - a ≤ 6 * m := by
  have h' := abs_le.1 (h.trans hr)
  constructor
  · have : ((a - b : ℤ) : ℝ) ≤ ((6 * m : ℤ) : ℝ) := by push_cast; linarith [h'.2]
    exact_mod_cast this
  · have : ((b - a : ℤ) : ℝ) ≤ ((6 * m : ℤ) : ℝ) := by push_cast; linarith [h'.1]
    exact_mod_cast this

open scoped Classical in
/-- a point near the boundary sees many boundary points -/
private theorem nu1b_count {a b : ℤ} {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) {x z : P}
    (hx : x ∈ Finset.Ico a (a + n) ×ˢ Finset.Ico b (b + n))
    (hz : z ∉ Finset.Ico a (a + n) ×ˢ Finset.Ico b (b + n)) (hd : dst x z ≤ 6 * m) :
    m ≤ (Finset.card {p ∈ nu1b_bd a b n | dst x p ≤ 50 * m}) := by
  obtain ⟨h1, h2, -⟩ := dst_coord x z
  obtain ⟨h1, h1'⟩ := nu1b_int h1 hd
  obtain ⟨h2, h2'⟩ := nu1b_int h2 hd
  rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hx hz
  obtain ⟨⟨hx1, hx2⟩, hx3, hx4⟩ := hx
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
  have hcol : ∀ d : ℤ, (d = a ∨ d = a + n - 1) → x.1 - d ≤ 6 * m → d - x.1 ≤ 6 * m →
      m ≤ (Finset.card {p ∈ nu1b_bd a b n | dst x p ≤ 50 * m}) := by
    intro d hd h5 h6
    obtain ⟨s, s1, s2, s3, s4⟩ := nu1b_seg hm' hmn' hx3 hx4
    have hc : ((Finset.Ico s (s + m)).image (fun t => ((d, t) : P))).card = m := by
      rw [Finset.card_image_of_injective _ (Prod.mk_right_injective d), Int.card_Ico]
      simp
    refine hc.symm.le.trans (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_Ico] at ht
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · refine Finset.mem_union_left _ (Finset.mem_product.2 ⟨?_, ?_⟩)
      · simpa using hd
      · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · have e1 := (dst_coord x (d, t)).2.2
      have e2 := nu1b_real (a := x.1) (b := d) (m := 6 * m) h5 h6
      have e3 := nu1b_real (a := x.2) (b := t) (m := m) (by omega) (by omega)
      push_cast at e2 e3
      have : (0 : ℝ) ≤ m := by positivity
      simp only at e1
      linarith
  have hrow : ∀ d : ℤ, (d = b ∨ d = b + n - 1) → x.2 - d ≤ 6 * m → d - x.2 ≤ 6 * m →
      m ≤ (Finset.card {p ∈ nu1b_bd a b n | dst x p ≤ 50 * m}) := by
    intro d hd h5 h6
    obtain ⟨s, s1, s2, s3, s4⟩ := nu1b_seg hm' hmn' hx1 hx2
    have hc : ((Finset.Ico s (s + m)).image (fun t => ((t, d) : P))).card = m := by
      rw [Finset.card_image_of_injective _ (Prod.mk_left_injective d), Int.card_Ico]
      simp
    refine hc.symm.le.trans (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_Ico] at ht
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · refine Finset.mem_union_right _ (Finset.mem_product.2 ⟨?_, ?_⟩)
      · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      · simpa using hd
    · have e1 := (dst_coord x (t, d)).2.2
      have e2 := nu1b_real (a := x.2) (b := d) (m := 6 * m) h5 h6
      have e3 := nu1b_real (a := x.1) (b := t) (m := m) (by omega) (by omega)
      push_cast at e2 e3
      have : (0 : ℝ) ≤ m := by positivity
      simp only at e1
      linarith
  by_cases k1 : z.1 < a
  · exact hcol a (Or.inl rfl) (by omega) (by omega)
  by_cases k2 : a + n ≤ z.1
  · exact hcol (a + n - 1) (Or.inr rfl) (by omega) (by omega)
  by_cases k3 : z.2 < b
  · exact hrow b (Or.inl rfl) (by omega) (by omega)
  by_cases k4 : b + n ≤ z.2
  · exact hrow (b + n - 1) (Or.inr rfl) (by omega) (by omega)
  exact absurd ⟨⟨by omega, by omega⟩, by omega, by omega⟩ hz

/-- total side of the small tiles near the boundary of the square -/
private theorem nu1b_bdry {M : ℕ} (hM : ∀ lev : P → ℕ, Wh lev → ∀ I : Finset P,
    Set.InjOn (tile lev) I → ∀ y : P, (Finset.card {x ∈ I | dst x y ≤ 50 * 2 ^ lev x}) ≤ M)
    {lev : P → ℕ} (hlev : Wh lev) {A : Finset P} (hA : Set.InjOn (tile lev) A) {w v : P} {j : ℕ}
    (h1 : ∀ x ∈ A, x ∈ nu1b_sq w v j ∧ lev x ≤ j ∧ ∃ z ∉ nu1b_sq w v j, dst x z ≤ 6 * 2 ^ lev x) :
    ∑ x ∈ A, (2 : ℝ) ^ lev x ≤ 4 * M * 2 ^ j := by
  classical
  set a := v.1 * 2 ^ j - w.1
  set b := v.2 * 2 ^ j - w.2
  have hs : nu1b_sq w v j =
      Finset.Ico a (a + (2 ^ j : ℕ)) ×ˢ Finset.Ico b (b + (2 ^ j : ℕ)) := by
    push_cast; rfl
  have h2 : ∑ x ∈ A, 2 ^ lev x ≤ ∑ x ∈ A,
      (Finset.card {p ∈ nu1b_bd a b (2 ^ j : ℕ) | dst x p ≤ 50 * 2 ^ lev x}) := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hx1, hx2, z, hz, hd⟩ := h1 x hx
    rw [hs] at hx1 hz
    have := nu1b_count (m := 2 ^ lev x) (by positivity) (Nat.pow_le_pow_right (by norm_num) hx2)
      hx1 hz (by push_cast; exact hd)
    push_cast at this ⊢
    convert this
  have h3 : ∑ x ∈ A, (Finset.card {p ∈ nu1b_bd a b (2 ^ j : ℕ) | dst x p ≤ 50 * 2 ^ lev x}) =
      ∑ p ∈ nu1b_bd a b (2 ^ j : ℕ), (Finset.card {x ∈ A | dst x p ≤ 50 * 2 ^ lev x}) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h4 : ∑ p ∈ nu1b_bd a b (2 ^ j : ℕ), (Finset.card {x ∈ A | dst x p ≤ 50 * 2 ^ lev x}) ≤
      (nu1b_bd a b (2 ^ j : ℕ)).card * M := by
    rw [← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
    convert hM lev hlev A hA p
  have h5 := Nat.mul_le_mul_right M (nu1b_card_bd a b (2 ^ j))
  have h6 : ∑ x ∈ A, 2 ^ lev x ≤ 4 * 2 ^ j * M := (h2.trans (h3.le.trans h4)).trans h5
  have h7 : ((∑ x ∈ A, 2 ^ lev x : ℕ) : ℝ) ≤ ((4 * 2 ^ j * M : ℕ) : ℝ) := by exact_mod_cast h6
  push_cast at h7
  linarith

/-! #### The test functions -/
private theorem nu1b_bar_le (φ : ℂ → ℂ) (z : ℂ) : ‖nu1b_bar φ z‖ ≤ ‖fderiv ℝ φ z‖ := by
  have h1 := (fderiv ℝ φ z).le_opNorm 1
  have h2 := (fderiv ℝ φ z).le_opNorm Complex.I
  rw [norm_one, mul_one] at h1
  rw [Complex.norm_I, mul_one] at h2
  change ‖2⁻¹ * ((fderiv ℝ φ z) 1 + Complex.I * (fderiv ℝ φ z) Complex.I)‖ ≤ _
  rw [norm_mul]
  have h3 := norm_add_le ((fderiv ℝ φ z) 1) (Complex.I * (fderiv ℝ φ z) Complex.I)
  rw [norm_mul, Complex.norm_I, one_mul] at h3
  have h4 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  rw [h4]
  linarith

private theorem nu1b_bar_eq {φ φ' : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] φ') :
    nu1b_bar φ z = nu1b_bar φ' z := by
  change 2⁻¹ * ((fderiv ℝ φ z) 1 + Complex.I * (fderiv ℝ φ z) Complex.I) =
    2⁻¹ * ((fderiv ℝ φ' z) 1 + Complex.I * (fderiv ℝ φ' z) Complex.I)
  rw [h.fderiv_eq]

private theorem nu1b_bar_const (a z : ℂ) : nu1b_bar (fun _ => a) z = 0 := by
  change 2⁻¹ * ((fderiv ℝ (fun _ : ℂ => a) z) 1 +
    Complex.I * (fderiv ℝ (fun _ : ℂ => a) z) Complex.I) = 0
  simp

private theorem nu1b_bar_supp {φ : ℂ → ℂ} {z : ℂ} (h : z ∉ tsupport φ) : nu1b_bar φ z = 0 := by
  rw [nu1b_bar_eq (φ' := fun _ => 0) (notMem_tsupport_iff_eventuallyEq.1 h), nu1b_bar_const]

private theorem nu1b_bar_sum (A : Finset P) (φ : P → ℂ → ℂ) (hφ : ∀ x, ContDiff ℝ 2 (φ x)) (z : ℂ) :
    nu1b_bar (fun z => ∑ x ∈ A, φ x z) z = ∑ x ∈ A, nu1b_bar (φ x) z := by
  change 2⁻¹ * ((fderiv ℝ (fun z => ∑ x ∈ A, φ x z) z) 1 +
    Complex.I * (fderiv ℝ (fun z => ∑ x ∈ A, φ x z) z) Complex.I) =
    ∑ x ∈ A, 2⁻¹ * ((fderiv ℝ (φ x) z) 1 + Complex.I * (fderiv ℝ (φ x) z) Complex.I)
  rw [fderiv_fun_sum fun x _ => ((hφ x).differentiable (by norm_num)).differentiableAt]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private theorem nu1b_bar_cont {φ : ℂ → ℂ} (h : ContDiff ℝ 2 φ) : Continuous (nu1b_bar φ) := by
  have h1 : Continuous (fderiv ℝ φ) := h.continuous_fderiv (by norm_num)
  change Continuous fun z =>
    2⁻¹ * ((fderiv ℝ φ z) 1 + Complex.I * (fderiv ℝ φ z) Complex.I)
  fun_prop

/-- integral of the `∂̄` derivative of one bump -/
private theorem nu1b_int_le {φ : ℂ → ℂ} {p : ℂ} {l C : ℝ} (hl : 0 < l)
    (hs : tsupport φ ⊆ Metric.closedBall p (3 * l)) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ C / l) :
    ∫ z, ‖nu1b_bar φ z‖ ≤ 9 * Real.pi * C * l := by
  have h1 : ∫ z in Metric.closedBall p (3 * l), ‖nu1b_bar φ z‖ = ∫ z, ‖nu1b_bar φ z‖ := by
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [nu1b_bar_supp fun h => hz (hs h), norm_zero]
  rw [← h1]
  have hv : MeasureTheory.volume.real (Metric.closedBall p (3 * l)) = 9 * l ^ 2 * Real.pi := by
    rw [MeasureTheory.measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  have h2 := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := Metric.closedBall p (3 * l)) (f := fun z => ‖nu1b_bar φ z‖) (C := C / l)
    (by rw [Complex.volume_closedBall]; finiteness)
    (fun z _ => by rw [norm_norm]; exact (nu1b_bar_le φ z).trans (hd z))
  rw [hv] at h2
  refine (le_abs_self _).trans (h2.trans (le_of_eq ?_))
  field_simp

private theorem nu1b_c_dst {x : P} {y : P} : ‖c x - c y‖ = dst x y := rfl

private theorem nu1b_cell {s : P} {z : ℂ} (h : z ∈ cell s) : ‖z - c s‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := h
  have h3 := Complex.norm_le_abs_re_add_abs_im (z - c s)
  simp only [Complex.sub_re, Complex.sub_im, c] at h3 ⊢
  linarith

/-- the hypotheses on the partition of unity -/
private structure nu1b_H (Cψ : ℝ) (lev : P → ℕ) (ψ : P → ℂ → ℝ) : Prop where
  C1 : 1 ≤ Cψ
  wh : Wh lev
  ti : ∀ x y, tile lev x = tile lev y → ψ x = ψ y
  cd : ∀ x, ContDiff ℝ 2 (ψ x)
  su : ∀ x, ∀ z ∈ tsupport (ψ x), ∃ y, tile lev y = tile lev x ∧ ‖z - c y‖ ≤ 2 ^ lev x
  gr : ∀ x z, ‖fderiv ℝ (ψ x) z‖ ≤ Cψ / 2 ^ lev x
  one : ∀ (z : ℂ) (I : Finset P), Set.InjOn (tile lev) I →
      (∀ x, ψ x z ≠ 0 → ∃ y ∈ I, tile lev y = tile lev x) → ∑ x ∈ I, ψ x z = 1

section
variable {Cψ : ℝ} {lev : P → ℕ} {ψ : P → ℂ → ℝ}

private theorem nu1b_H.cdc (h : nu1b_H Cψ lev ψ) (x : P) :
    ContDiff ℝ 2 (fun z => (ψ x z : ℂ)) := Complex.ofRealCLM.contDiff.comp (h.cd x)

private theorem nu1b_ts_sub (ψ : P → ℂ → ℝ) (x : P) :
    tsupport (fun z => (ψ x z : ℂ)) ⊆ tsupport (ψ x) := by
  refine closure_mono fun z hz => ?_
  rw [Function.mem_support] at hz ⊢
  exact fun h => hz (by rw [h, Complex.ofReal_zero])

private theorem nu1b_H.ball (h : nu1b_H Cψ lev ψ) (x : P) :
    tsupport (fun z => (ψ x z : ℂ)) ⊆ Metric.closedBall (c x) (3 * 2 ^ lev x) := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := h.su x z (nu1b_ts_sub ψ x hz)
  have h1 := nu1b_dst hy
  rw [(nu1b_tile hy).1] at h1
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h2 : ‖z - c x‖ ≤ ‖z - c y‖ + ‖c y - c x‖ := by
    simpa using norm_add_le (z - c y) (c y - c x)
  rw [nu1b_c_dst] at h2
  linarith

private theorem nu1b_H.cpt (h : nu1b_H Cψ lev ψ) (x : P) :
    HasCompactSupport (fun z => (ψ x z : ℂ)) :=
  (isCompact_closedBall (c x) (3 * 2 ^ lev x)).of_isClosed_subset (isClosed_tsupport _) (h.ball x)

private theorem nu1b_H.grc (h : nu1b_H Cψ lev ψ) (x : P) (z : ℂ) :
    ‖fderiv ℝ (fun z => (ψ x z : ℂ)) z‖ ≤ Cψ / 2 ^ lev x := by
  have h1 : HasFDerivAt (fun z => (ψ x z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (ψ x) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      (((h.cd x).differentiable (by norm_num)).differentiableAt).hasFDerivAt
  rw [h1.fderiv]
  refine le_trans ?_ (h.gr x z)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
  exact (fderiv ℝ (ψ x) z).le_opNorm u

private theorem nu1b_H.int (h : nu1b_H Cψ lev ψ) (x : P) :
    ∫ z, ‖nu1b_bar (fun z => (ψ x z : ℂ)) z‖ ≤ 9 * Real.pi * Cψ * 2 ^ lev x :=
  nu1b_int_le (by positivity) (h.ball x) (h.grc x)

private theorem nu1b_H.intble (h : nu1b_H Cψ lev ψ) (x : P) :
    MeasureTheory.Integrable (fun z => ‖nu1b_bar (fun z => (ψ x z : ℂ)) z‖) := by
  refine (Continuous.integrable_of_hasCompactSupport (nu1b_bar_cont (h.cdc x)) ?_).norm
  refine HasCompactSupport.intro (h.cpt x) fun z hz => nu1b_bar_supp hz

private theorem nu1b_H.pr_le (h : nu1b_H Cψ lev ψ) {S : Finset P} {f : ℂ → ℂ} {a : ℂ}
    (hf : AF S f a) (x : P) : ‖pr f S (fun z => (ψ x z : ℂ))‖ ≤ 9 * Real.pi * Cψ * 2 ^ lev x :=
  (vit_triv hf (h.cdc x) (h.cpt x)).trans (h.int x)

private theorem nu1b_H.pr_zero (h : nu1b_H Cψ lev ψ) {S : Finset P} {f : ℂ → ℂ} {a : ℂ}
    (hf : AF S f a) (x : P) (hx : ¬ (near S lev x).Nonempty) :
    pr f S (fun z => (ψ x z : ℂ)) = 0 := by
  classical
  have h0 : pr f S (fun _ => 0) = 0 := by
    have := vit_sum hf (∅ : Finset P) (fun x z => (ψ x z : ℂ)) (fun _ => 0) (by simp) (by simp)
    simpa using this
  rw [← h0]
  refine vit_congr hf (h.cdc x) (h.cpt x) contDiff_const HasCompactSupport.zero ?_
  have h1 : (tsupport (ψ x))ᶜ ∈ 𝓝ˢ (cells S) := by
    refine (isClosed_tsupport _).isOpen_compl.mem_nhdsSet.2 fun z hz hz' => hx ?_
    obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨y, hy, hzy⟩ := h.su x z hz'
    refine ⟨s, Finset.mem_filter.2 ⟨hs, y, hy, ?_⟩⟩
    have h2 := nu1b_cell hzs
    have h3 : ‖c y - c s‖ ≤ ‖z - c y‖ + ‖z - c s‖ := by
      have := norm_sub_le (z - c s) (z - c y)
      have e : z - c s - (z - c y) = c y - c s := by ring
      rw [e] at this
      linarith
    rw [nu1b_c_dst] at h3
    have h4 : (1 : ℝ) ≤ 2 ^ lev x := one_le_pow₀ (by norm_num)
    linarith
  filter_upwards [h1] with z hz
  rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero]

/-- near the support of the bump of an interior tile the sum of the bumps is one -/
private theorem nu1b_H.inner (h : nu1b_H Cψ lev ψ) {w v : P} {j : ℕ} {J : Finset P}
    (hJ : Set.InjOn (tile lev) J)
    (hJ1 : ∀ x ∈ nu1b_sq w v j, ∃ y ∈ J, tile lev y = tile lev x) {x : P}
    (hx : ∀ z, dst x z ≤ 6 * 2 ^ lev x → z ∈ nu1b_sq w v j) {z : ℂ} (hz : z ∈ tsupport (ψ x)) :
    (fun z => ∑ y ∈ J, (ψ y z : ℂ)) =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [Metric.ball_mem_nhds z one_pos] with z' hz'
  rw [Metric.mem_ball, dist_eq_norm] at hz'
  have key : ∑ y ∈ J, ψ y z' = 1 := by
    refine h.one z' J hJ fun y hy => ?_
    obtain ⟨x', hx', hzx⟩ := h.su x z hz
    obtain ⟨y', hy', hzy⟩ := h.su y z' (subset_tsupport _ hy)
    have h1 : dst x' y' ≤ ‖z - c x'‖ + ‖z' - z‖ + ‖z' - c y'‖ := by
      have e1 := norm_sub_le (z' - c y') (z' - c x')
      have e2 := norm_add_le (z' - z) (z - c x')
      have e : z' - c y' - (z' - c x') = c x' - c y' := by ring
      have e' : z' - z + (z - c x') = z' - c x' := by ring
      rw [e, nu1b_c_dst] at e1
      rw [e'] at e2
      linarith
    have lx := (nu1b_tile hx').1
    have ly := (nu1b_tile hy').1
    have ox : (1 : ℝ) ≤ 2 ^ lev x := one_le_pow₀ (by norm_num)
    have oy : (1 : ℝ) ≤ 2 ^ lev y := one_le_pow₀ (by norm_num)
    have h2 : lev y ≤ lev x + 1 := by
      rcases le_total (lev y) (lev x) with k | k
      · omega
      · have k' : (2 : ℝ) ^ lev x ≤ 2 ^ lev y := pow_le_pow_right₀ (by norm_num) k
        have := (h.wh.2 y' x' (by rw [ly, dst_comm]; linarith)).2
        rw [lx, ly] at this
        exact this
    have h3 : (2 : ℝ) ^ lev y ≤ 2 * 2 ^ lev x := by
      have : (2 : ℝ) ^ lev y ≤ 2 ^ (lev x + 1) := pow_le_pow_right₀ (by norm_num) h2
      rw [pow_succ] at this; linarith
    have h4 := dst_tri x x' y'
    have h5 := nu1b_dst hx'.symm
    obtain ⟨y0, hy0, hy1⟩ := hJ1 y' (hx y' (by linarith))
    exact ⟨y0, hy0, hy1.trans hy'⟩
  exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) key

/-- the total of the pairings over the tiles meeting the square -/
private theorem nu1b_H.total (h : nu1b_H Cψ lev ψ) {S : Finset P} {f : ℂ → ℂ} {a : ℂ}
    (hf : AF S f a) {w v : P} {j : ℕ} {J A : Finset P} (hJ : Set.InjOn (tile lev) J)
    (hJ1 : ∀ x ∈ nu1b_sq w v j, ∃ y ∈ J, tile lev y = tile lev x) (hAJ : A ⊆ J)
    (hA : ∀ x ∈ J, x ∉ A → ∀ z, dst x z ≤ 6 * 2 ^ lev x → z ∈ nu1b_sq w v j) :
    ‖∑ x ∈ J, pr f S (fun z => (ψ x z : ℂ))‖ ≤ 9 * Real.pi * Cψ * ∑ x ∈ A, 2 ^ lev x := by
  have h1 := vit_sum hf J (fun x z => (ψ x z : ℂ)) (fun _ => 1) (fun x _ => h.cdc x)
    (fun x _ => h.cpt x)
  simp only [one_mul] at h1
  have hcd : ContDiff ℝ 2 (fun z => ∑ x ∈ J, (ψ x z : ℂ)) := ContDiff.sum fun x _ => h.cdc x
  have hcp : HasCompactSupport (fun z => ∑ x ∈ J, (ψ x z : ℂ)) := by
    refine HasCompactSupport.intro (J.isCompact_biUnion fun x _ => h.cpt x) fun z hz => ?_
    refine Finset.sum_eq_zero fun x hx => ?_
    refine image_eq_zero_of_notMem_tsupport (f := fun z => (ψ x z : ℂ)) fun hz' => hz ?_
    exact Set.mem_biUnion hx hz'
  rw [← h1]
  refine (vit_triv hf hcd hcp).trans ?_
  have h2 : ∀ z, ‖nu1b_bar (fun z => ∑ x ∈ J, (ψ x z : ℂ)) z‖ ≤
      ∑ x ∈ A, ‖nu1b_bar (fun z => (ψ x z : ℂ)) z‖ := by
    intro z
    by_cases hz : ∃ x ∈ J, x ∉ A ∧ z ∈ tsupport (ψ x)
    · obtain ⟨x, hx, hxA, hxz⟩ := hz
      rw [nu1b_bar_eq (h.inner hJ hJ1 (hA x hx hxA) hxz), nu1b_bar_const, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · push Not at hz
      rw [nu1b_bar_sum J (fun x z => (ψ x z : ℂ)) h.cdc z]
      rw [← Finset.sum_subset hAJ fun x hx hxA =>
        nu1b_bar_supp fun hz' => hz x hx hxA (nu1b_ts_sub ψ x hz')]
      exact norm_sum_le _ _
  refine (MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
    (MeasureTheory.integrable_finsetSum A fun x _ => h.intble x)
    (Eventually.of_forall h2)).trans ?_
  rw [MeasureTheory.integral_finsetSum A fun x _ => h.intble x, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => h.int x

/-- number of points of the tile in the square -/
private def nu1b_N (lev : P → ℕ) (w v : P) (j : ℕ) (x : P) : ℕ :=
  Finset.card {y ∈ ts (lev x) x | q w j y = v}

private theorem nu1b_N_le (lev : P → ℕ) (w v : P) (j : ℕ) (x : P) :
    nu1b_N lev w v j x ≤ 4 ^ lev x ∧ nu1b_N lev w v j x ≤ 4 ^ j := by
  constructor
  · rw [← card_ts (lev x) x]
    exact Finset.card_filter_le _ _
  · rw [← nu1b_card_sq w v j]
    exact Finset.card_le_card fun y hy => nu1b_mem_sq.2 (Finset.mem_filter.1 hy).2

/-- the case of one large tile -/
private theorem nu1b_H.large (h : nu1b_H Cψ lev ψ) {M : ℕ}
    (hM : ∀ lev : P → ℕ, Wh lev → ∀ I : Finset P,
    Set.InjOn (tile lev) I → ∀ y : P, (Finset.card {x ∈ I | dst x y ≤ 50 * 2 ^ lev x}) ≤ M)
    {S : Finset P} {f : ℂ → ℂ} {a : ℂ}
    (hf : AF S f a) {w v : P} {j : ℕ} {J : Finset P} (hJ : Set.InjOn (tile lev) J)
    (hJ1 : J ⊆ nu1b_sq w v j) (hb : ∃ x ∈ J, j < lev x) :
    ‖∑ x ∈ J, pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x * (nu1b_N lev w v j x : ℂ)‖ ≤
      9 * Real.pi * Cψ * M * 2 ^ j := by
  obtain ⟨x0, hx0, hj⟩ := hb
  have hC := h.C1
  have h0 : ∀ x ∈ J, dst x x0 ≤ 2 * 2 ^ j := fun x hx => dst_of_q
    ((nu1b_mem_sq.1 (hJ1 hx)).trans (nu1b_mem_sq.1 (hJ1 hx0)).symm)
  have h1 : ∀ x ∈ J, j ≤ lev x := by
    intro x hx
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ lev x0 := pow_le_pow_right₀ (by norm_num) hj.le
    have h4 : (0 : ℝ) < 2 ^ lev x0 := by positivity
    have h3 := (h.wh.2 x0 x (by rw [dst_comm]; linarith [h0 x hx])).2
    omega
  have hcard : J.card ≤ M := by
    refine le_trans (le_of_eq ?_) (hM lev h.wh J hJ x0)
    congr 1
    refine (Finset.filter_true_of_mem fun x hx => ?_).symm
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ lev x := pow_le_pow_right₀ (by norm_num) (h1 x hx)
    linarith [h0 x hx, show (0 : ℝ) < 2 ^ lev x by positivity]
  have hterm : ∀ x ∈ J, ‖pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x * (nu1b_N lev w v j x : ℂ)‖ ≤
      9 * Real.pi * Cψ * 2 ^ j := by
    intro x hx
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ lev x := pow_le_pow_right₀ (by norm_num) (h1 x hx)
    have h3 : (nu1b_N lev w v j x : ℝ) ≤ 2 ^ j * 2 ^ j := by
      have : (nu1b_N lev w v j x : ℝ) ≤ 4 ^ j := by exact_mod_cast (nu1b_N_le lev w v j x).2
      refine this.trans (le_of_eq ?_)
      rw [← mul_pow]; norm_num
    have h4 : (4 : ℝ) ^ lev x = 2 ^ lev x * 2 ^ lev x := by rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < 2 ^ lev x := by positivity
    have h6 : (0 : ℝ) < 2 ^ j := by positivity
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have h7 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h7, h4]
    calc ‖pr f S (fun z => (ψ x z : ℂ))‖ / (2 ^ lev x * 2 ^ lev x) * (nu1b_N lev w v j x : ℝ)
        ≤ 9 * Real.pi * Cψ * 2 ^ lev x / (2 ^ lev x * 2 ^ lev x) * (2 ^ j * 2 ^ j) := by
          gcongr
          exact h.pr_le hf x
      _ = 9 * Real.pi * Cψ * 2 ^ j * (2 ^ j / 2 ^ lev x) := by field_simp
      _ ≤ 9 * Real.pi * Cψ * 2 ^ j * 1 := by
          have : (2 : ℝ) ^ j / 2 ^ lev x ≤ 1 := (div_le_one h5).2 h2
          have h8 : 0 ≤ 9 * Real.pi * Cψ * 2 ^ j := by positivity
          exact mul_le_mul_of_nonneg_left this h8
      _ = _ := mul_one _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  have h9 : (J.card : ℝ) ≤ M := by exact_mod_cast hcard
  have h8 : 0 ≤ 9 * Real.pi * Cψ * 2 ^ j := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h9 h8]

/-- the case of small tiles -/
private theorem nu1b_H.small (h : nu1b_H Cψ lev ψ) {M : ℕ}
    (hM : ∀ lev : P → ℕ, Wh lev → ∀ I : Finset P,
    Set.InjOn (tile lev) I → ∀ y : P, (Finset.card {x ∈ I | dst x y ≤ 50 * 2 ^ lev x}) ≤ M)
    {S : Finset P} {f : ℂ → ℂ} {a : ℂ}
    (hf : AF S f a) {w v : P} {j : ℕ} {J : Finset P} (hJ : Set.InjOn (tile lev) J)
    (hJ1 : J ⊆ nu1b_sq w v j) (hJ2 : ∀ x ∈ nu1b_sq w v j, ∃ y ∈ J, tile lev y = tile lev x)
    (hb : ∀ x ∈ J, lev x ≤ j) :
    ‖∑ x ∈ J, pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x * (nu1b_N lev w v j x : ℂ)‖ ≤
      72 * Real.pi * Cψ * M * 2 ^ j := by
  classical
  have hC := h.C1
  set α : P → ℂ := fun x => pr f S (fun z => (ψ x z : ℂ)) with hα
  set A : Finset P := {x ∈ J | ∃ z ∉ nu1b_sq w v j, dst x z ≤ 6 * 2 ^ lev x} with hAd
  have hAJ : A ⊆ J := Finset.filter_subset _ _
  have hA : ∀ x ∈ J, x ∉ A → ∀ z, dst x z ≤ 6 * 2 ^ lev x → z ∈ nu1b_sq w v j := by
    intro x hx hxA z hz
    by_contra hz'
    exact hxA (Finset.mem_filter.2 ⟨hx, z, hz', hz⟩)
  have hbd := nu1b_bdry hM h.wh (hJ.mono hAJ) (w := w) (v := v) (j := j)
    fun x hx => ⟨hJ1 (hAJ hx), hb x (hAJ hx), (Finset.mem_filter.1 hx).2⟩
  have htot := h.total hf hJ hJ2 hAJ hA
  have hsplit : ∑ x ∈ J, α x / 4 ^ lev x * (nu1b_N lev w v j x : ℂ) =
      ∑ x ∈ J, α x - ∑ x ∈ A, α x * (1 - (nu1b_N lev w v j x : ℂ) / 4 ^ lev x) := by
    rw [Finset.sum_subset hAJ (f := fun x => α x * (1 - (nu1b_N lev w v j x : ℂ) / 4 ^ lev x)),
      ← Finset.sum_sub_distrib]
    · refine Finset.sum_congr rfl fun x _ => ?_
      ring
    · intro x hx hxA
      have hN : nu1b_N lev w v j x = 4 ^ lev x := by
        rw [← card_ts (lev x) x, nu1b_N]
        congr 1
        refine Finset.filter_true_of_mem fun y hy => nu1b_mem_sq.1 (hA x hx hxA y ?_)
        have h1 := dst_of_q (mem_ts.1 hy).symm
        linarith [show (0 : ℝ) < 2 ^ lev x by positivity]
      rw [hN]
      push_cast
      rw [div_self (pow_ne_zero _ (by norm_num)), sub_self, mul_zero]
  have hrest : ‖∑ x ∈ A, α x * (1 - (nu1b_N lev w v j x : ℂ) / 4 ^ lev x)‖ ≤
      9 * Real.pi * Cψ * ∑ x ∈ A, 2 ^ lev x := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have h1 : (nu1b_N lev w v j x : ℝ) / 4 ^ lev x ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (nu1b_N_le lev w v j x).1
    have h2 : (0 : ℝ) ≤ (nu1b_N lev w v j x : ℝ) / 4 ^ lev x := by positivity
    have h3 : (1 - (nu1b_N lev w v j x : ℂ) / 4 ^ lev x) =
        ((1 - (nu1b_N lev w v j x : ℝ) / 4 ^ lev x : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, h3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h4 := h.pr_le hf x
    refine (mul_le_of_le_one_right (norm_nonneg _) (by linarith)).trans h4
  change ‖∑ x ∈ J, α x / 4 ^ lev x * (nu1b_N lev w v j x : ℂ)‖ ≤ _
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add htot hrest).trans ?_)
  have h8 : 0 ≤ 9 * Real.pi * Cψ := by positivity
  linarith [mul_le_mul_of_nonneg_left hbd h8]

end

open scoped Classical in
/-- the smeared functional of a square is at most a constant times its side -/
private theorem nu_square (Cψ : ℝ) (hC : 1 ≤ Cψ) : ∃ C ≥ 1, ∀ (S : Finset P) (f : ℂ → ℂ) (a : ℂ),
    AF S f a →
    ∀ lev : P → ℕ, Wh lev → ∀ ψ : P → ℂ → ℝ, (∀ x y, tile lev x = tile lev y → ψ x = ψ y) →
    (∀ x, ContDiff ℝ 2 (ψ x)) → (∀ x z, 0 ≤ ψ x z ∧ ψ x z ≤ 1) →
    (∀ x, ∀ z ∈ tsupport (ψ x), ∃ y, tile lev y = tile lev x ∧ ‖z - c y‖ ≤ 2 ^ lev x) →
    (∀ x z, ‖fderiv ℝ (ψ x) z‖ ≤ Cψ / 2 ^ lev x) →
    (∀ (z : ℂ) (I : Finset P), Set.InjOn (tile lev) I →
      (∀ x, ψ x z ≠ 0 → ∃ y ∈ I, tile lev y = tile lev x) → ∑ x ∈ I, ψ x z = 1) →
    ∀ I : Finset P, Set.InjOn (tile lev) I →
    (∀ x, (near S lev x).Nonempty → ∃ y ∈ I, tile lev y = tile lev x) →
    ∀ (w v : P) (j : ℕ), ‖∑ x ∈ I, pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x *
      (Finset.card {y ∈ ts (lev x) x | q w j y = v} : ℂ)‖ ≤ C * 2 ^ j := by
  obtain ⟨M, hM⟩ := overlap
  refine ⟨1 + 72 * Real.pi * Cψ * M, ?_, ?_⟩
  · have : 0 ≤ 72 * Real.pi * Cψ * M := by positivity
    linarith
  intro S f a hf lev hlev ψ h1 h2 _ h4 h5 h6 I hI hI1 w v j
  have h : nu1b_H Cψ lev ψ := ⟨hC, hlev, h1, h2, h4, h5, h6⟩
  obtain ⟨J, hJs, hJ, hJ1⟩ := reps hlev (nu1b_sq w v j)
  have hN : ∀ x, (Finset.card {y ∈ ts (lev x) x | q w j y = v} : ℂ) = nu1b_N lev w v j x := by
    intro x
    rw [nu1b_N]
  simp only [hN]
  have hsum : ∑ x ∈ I, pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x * (nu1b_N lev w v j x : ℂ) =
      ∑ x ∈ J, pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x * (nu1b_N lev w v j x : ℂ) := by
    refine nu1b_sum (lev := lev)
      (g := fun x => pr f S (fun z => (ψ x z : ℂ)) / 4 ^ lev x * (nu1b_N lev w v j x : ℂ))
      ?_ hI hJ ?_ ?_
    · intro x y hxy
      simp only [nu1b_N]
      rw [nu1b_ts hxy, h1 x y hxy, (nu1b_tile hxy).1]
    · intro x _ hx
      have hx' : nu1b_N lev w v j x ≠ 0 := fun h0 => hx (by simp only [h0, Nat.cast_zero, mul_zero])
      obtain ⟨y, hy⟩ := Finset.card_ne_zero.1 hx'
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      obtain ⟨z, hz, hz'⟩ := hJ1 y (nu1b_mem_sq.2 hy2)
      exact ⟨z, hz, hz'.trans ((mem_ts_iff_tile hlev).1 hy1)⟩
    · intro x _ hx
      refine hI1 x ?_
      by_contra hx'
      exact hx (by simp only [h.pr_zero hf x hx', zero_div, zero_mul])
  rw [hsum]
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  by_cases hb : ∃ x ∈ J, j < lev x
  · refine (h.large hM hf hJ hJs hb).trans ?_
    have : 0 ≤ 63 * Real.pi * Cψ * M * 2 ^ j := by positivity
    linarith
  · push Not at hb
    refine (h.small hM hf hJ hJs hJ1 hb).trans ?_
    linarith

end

/-! ### Sums of tails -/

section

/-- the measure with mass `g x` spread uniformly on the tile of `x`, `x ∈ I` -/
private def tm (lev : P → ℕ) (I : Finset P) (g : P → ℝ) (y : P) : ℝ :=
  ∑ x ∈ I, if y ∈ ts (lev x) x then g x / 4 ^ lev x else 0

private theorem nu2a_nonneg {lev : P → ℕ} {I : Finset P} {g : P → ℝ} (hg : ∀ x ∈ I, 0 ≤ g x)
    (y : P) : 0 ≤ tm lev I g y := by
  refine Finset.sum_nonneg fun x hx => ?_
  split_ifs
  · have := hg x hx
    positivity
  · exact le_rfl

private theorem nu2a_total {lev : P → ℕ} {I : Finset P} {g : P → ℝ} (hg : ∀ x ∈ I, 0 ≤ g x)
    (G : Finset P) : ∑ p ∈ G, tm lev I g p ≤ ∑ x ∈ I, g x := by
  classical
  unfold tm
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  have h0 : 0 ≤ g x / 4 ^ lev x := by
    have := hg x hx
    positivity
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : Finset.card {p ∈ G | p ∈ ts (lev x) x} ≤ 4 ^ lev x := by
    rw [← card_ts (lev x) x]
    exact Finset.card_le_card fun p hp => (Finset.mem_filter.1 hp).2
  have h2 : ((Finset.card {p ∈ G | p ∈ ts (lev x) x} : ℕ) : ℝ) ≤ 4 ^ lev x := by exact_mod_cast h1
  calc _ ≤ 4 ^ lev x * (g x / 4 ^ lev x) := mul_le_mul_of_nonneg_right h2 h0
    _ = g x := by field_simp

private theorem nu2a_growth {m : P → ℝ} (hm : ∀ x, 0 ≤ m x) {G U : Finset P} (hGU : G ⊆ U) {A : ℝ}
    (hA : 0 ≤ A) (hgr : ∀ p ∈ G, ∀ r, 1 ≤ r → bm U m p r ≤ A * r) (x : P) (r : ℝ) (hr : 1 ≤ r) :
    bm G m x r ≤ 2 * A * r := by
  classical
  unfold bm ms at *
  by_cases h : ∃ p ∈ G, dst x p ≤ r
  · obtain ⟨p, hp, hpr⟩ := h
    refine le_trans ?_ ((hgr p hp (2 * r) (by linarith)).trans_eq (by ring))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hm y
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hGU hy.1, ?_⟩
    have h1 := dst_tri p x y
    rw [dst_comm p x] at h1
    linarith [hy.2]
  · push Not at h
    rw [Finset.filter_false_of_mem fun p hp => not_le.2 (h p hp), Finset.sum_empty]
    positivity

private theorem nu2a_term {m d ρ γ : ℝ} (hm : 0 ≤ m) (hγ : 0 ≤ γ) (hρ : 0 < ρ) (h : ρ ≤ d) :
    m * (ρ * γ / d ^ 2) ≤ 4 * (ρ * γ) * (m / (d + ρ) ^ 2) := by
  have hd : 0 < d := by linarith
  have h1 : (d + ρ) ^ 2 ≤ 4 * d ^ 2 := by nlinarith
  have h2 : 1 / d ^ 2 ≤ 4 / (d + ρ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc m * (ρ * γ / d ^ 2) = (m * (ρ * γ)) * (1 / d ^ 2) := by ring
    _ ≤ (m * (ρ * γ)) * (4 / (d + ρ) ^ 2) := by gcongr
    _ = _ := by ring

private theorem nu2a_far {m : P → ℝ} (hm : ∀ x, 0 ≤ m x) {G : Finset P} {A : ℝ} (hA : 0 ≤ A)
    (hgr : ∀ x r, 1 ≤ r → bm G m x r ≤ 2 * A * r) (x : P) (k : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∑ p ∈ G, m p * (if dst p x ≤ 10 * 2 ^ k then 0 else 2 ^ k * γ / dst p x ^ 2) ≤
      128 * A * γ := by
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := pois_sum (F := G) hm (x := x) hk0 (by positivity : 0 ≤ 2 * A)
    (fun r hr => hgr x r (hk.trans hr))
  calc _ ≤ ∑ p ∈ G, 4 * (2 ^ k * γ) * (m p / (dst x p + 2 ^ k) ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have := hm p
        split_ifs with h
        · rw [mul_zero]
          positivity
        · rw [dst_comm x p]
          exact nu2a_term (hm p) hγ hk0 (by linarith)
    _ = 4 * (2 ^ k * γ) * ∑ p ∈ G, m p / (dst x p + 2 ^ k) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 * (2 ^ k * γ) * (16 * (2 * A) / 2 ^ k) := by gcongr
    _ = 128 * A * γ := by
        field_simp
        ring

/-- integral of the majorant of `nu_trans` over points with linear growth -/
private theorem sum_tail (C0 A : ℝ) (_hC0 : 1 ≤ C0) (hA : 1 ≤ A) : ∃ C ≥ 1, ∀ (lev : P → ℕ) (I :
    Finset P)
    (g : P → ℝ), Wh lev → Set.InjOn (tile lev) I → (∀ x ∈ I, 0 ≤ g x ∧ g x ≤ C0 * 2 ^ lev x) →
    ∀ G ⊆ I.biUnion (fun x => ts (lev x) x),
    (∀ p ∈ G, ∀ r, 1 ≤ r → bm (I.biUnion fun x => ts (lev x) x) (tm lev I g) p r ≤ A * r) →
    ∑ p ∈ G, tm lev I g p * (1 + ∑ x ∈ I, if dst p x ≤ 10 * 2 ^ lev x then 1 else
      2 ^ lev x * g x / dst p x ^ 2) ≤ C * ∑ x ∈ I, g x := by
  obtain ⟨N, hN⟩ := overlap
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨1 + N + 128 * A, by linarith, fun lev I g hW hinj hg G hG hgr => ?_⟩
  have hA0 : 0 ≤ A := by linarith
  have hm := nu2a_nonneg (lev := lev) fun x hx => (hg x hx).1
  have hgr' := nu2a_growth hm hG hA0 hgr
  have hcount : ∀ p, ∑ x ∈ I, (if dst p x ≤ 10 * 2 ^ lev x then (1 : ℝ) else 0) ≤ N := fun p => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine Nat.cast_le.2 (le_trans (Finset.card_le_card fun x hx => ?_) (hN lev hW I hinj p))
    rw [Finset.mem_filter] at hx ⊢
    have h1 : (0 : ℝ) < 2 ^ lev x := by positivity
    exact ⟨hx.1, by rw [dst_comm]; linarith [hx.2]⟩
  have hsplit : ∀ p x, (if dst p x ≤ 10 * 2 ^ lev x then 1 else 2 ^ lev x * g x / dst p x ^ 2) =
      (if dst p x ≤ 10 * 2 ^ lev x then (1 : ℝ) else 0) +
        if dst p x ≤ 10 * 2 ^ lev x then 0 else 2 ^ lev x * g x / dst p x ^ 2 := fun p x => by
    split_ifs <;> simp
  have hpt : ∀ p ∈ G, tm lev I g p * (1 + ∑ x ∈ I, if dst p x ≤ 10 * 2 ^ lev x then 1 else
      2 ^ lev x * g x / dst p x ^ 2) ≤ (1 + N) * tm lev I g p + ∑ x ∈ I, tm lev I g p *
        (if dst p x ≤ 10 * 2 ^ lev x then 0 else 2 ^ lev x * g x / dst p x ^ 2) := fun p _ => by
    simp_rw [hsplit p]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (hcount p) (hm p)
    linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have h1 := nu2a_total (lev := lev) (fun x hx => (hg x hx).1) G
  have h2 : ∑ x ∈ I, ∑ p ∈ G, tm lev I g p * (if dst p x ≤ 10 * 2 ^ lev x then 0 else
      2 ^ lev x * g x / dst p x ^ 2) ≤ 128 * A * ∑ x ∈ I, g x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => nu2a_far hm hA0 hgr' x (lev x) (g x) (hg x hx).1
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + (N : ℝ))
  linarith

end

/-! ### Lower bound from the spread functional -/

section

private theorem nu2_single {E : Type*} [AddCommMonoid E] {lev : P → ℕ} {I : Finset P}
    (h : Wh lev) (hI : Set.InjOn (tile lev) I) (f : P → E) {x y : P} (hx : x ∈ I)
    (hy : y ∈ ts (lev x) x) : (∑ z ∈ I, if y ∈ ts (lev z) z then f z else 0) = f x := by
  rw [Finset.sum_eq_single x]
  · simp [hy]
  · intro z hz hzx
    have hyz : y ∉ ts (lev z) z := fun hyz =>
      hzx (hI hz hx (((mem_ts_iff_tile h).1 hyz).symm.trans ((mem_ts_iff_tile h).1 hy)))
    simp [hyz]
  · exact fun hh => absurd hx hh

/-- density of the complex measure with respect to `tm` -/
private def nu2_b (C0 : ℝ) (lev : P → ℕ) (I : Finset P) (α : P → ℂ) (g : P → ℝ) (y : P) : ℂ :=
  ∑ x ∈ I, if y ∈ ts (lev x) x then α x / ((C0 * g x : ℝ) : ℂ) else 0

/-- the support of `tm` -/
private def nu2_F (lev : P → ℕ) (I : Finset P) (g : P → ℝ) : Finset P :=
  {y ∈ I.biUnion fun x => ts (lev x) x | 0 < tm lev I g y}

private theorem nu2_tm_nonneg {lev : P → ℕ} {I : Finset P} {g : P → ℝ} (hg : ∀ x ∈ I, 0 ≤ g x)
    (y : P) : 0 ≤ tm lev I g y := by
  unfold tm
  refine Finset.sum_nonneg fun x hx => ?_
  have := hg x hx
  split_ifs <;> positivity

private theorem nu2_disj {lev : P → ℕ} {I : Finset P} (h : Wh lev)
    (hI : Set.InjOn (tile lev) I) :
    (I : Set P).PairwiseDisjoint (fun x => ts (lev x) x) := by
  intro x hx y hy hxy
  exact ts_disj h fun e => hxy (hI hx hy e)

private theorem nu2_sum {lev : P → ℕ} {I : Finset P} (h : Wh lev)
    (hI : Set.InjOn (tile lev) I) {C0 : ℝ} (hC0 : 1 ≤ C0) {α : P → ℂ} {g : P → ℝ}
    (hg : ∀ x ∈ I, 0 ≤ g x) (hα : ∀ x ∈ I, ‖α x‖ ≤ C0 * g x) (φ : P → ℂ) :
    ∑ y ∈ nu2_F lev I g, φ y * (nu2_b C0 lev I α g y * (tm lev I g y : ℂ)) =
      ((1 / C0 : ℝ) : ℂ) * ∑ x ∈ I, α x / 4 ^ lev x * ∑ y ∈ ts (lev x) x, φ y := by
  unfold nu2_F
  rw [Finset.sum_filter_of_ne, Finset.sum_biUnion (nu2_disj h hI), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have e1 : tm lev I g y = g x / 4 ^ lev x := nu2_single h hI (fun x => g x / 4 ^ lev x) hx hy
    have e2 : nu2_b C0 lev I α g y = α x / ((C0 * g x : ℝ) : ℂ) :=
      nu2_single h hI (fun x => α x / ((C0 * g x : ℝ) : ℂ)) hx hy
    rw [e1, e2]
    have hC : (C0 : ℂ) ≠ 0 := by
      have : C0 ≠ 0 := by linarith
      exact_mod_cast this
    rcases (hg x hx).eq_or_lt with h0 | h0
    · have : α x = 0 := by
        have := hα x hx
        rw [← h0, mul_zero] at this
        exact norm_le_zero_iff.1 this
      simp [this]
    · have hgx : (g x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast
      field_simp
  · intro y _ hy
    refine lt_of_le_of_ne (nu2_tm_nonneg hg y) fun e => hy ?_
    rw [← e]
    simp

private theorem nu2_mass {lev : P → ℕ} {I : Finset P} (h : Wh lev)
    (hI : Set.InjOn (tile lev) I) {g : P → ℝ} (hg : ∀ x ∈ I, 0 ≤ g x) :
    ∑ y ∈ nu2_F lev I g, tm lev I g y = ∑ x ∈ I, g x := by
  unfold nu2_F
  rw [Finset.sum_filter_of_ne, Finset.sum_biUnion (nu2_disj h hI)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have e : ∀ y ∈ ts (lev x) x, tm lev I g y = g x / 4 ^ lev x := fun y hy =>
      nu2_single h hI (fun x => g x / 4 ^ lev x) hx hy
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_ts, nsmul_eq_mul]
    push_cast
    field_simp
  · intro y _ hy
    exact lt_of_le_of_ne (nu2_tm_nonneg hg y) (Ne.symm hy)

private theorem nu2_b_le {lev : P → ℕ} {I : Finset P} (h : Wh lev)
    (hI : Set.InjOn (tile lev) I) {C0 : ℝ} (hC0 : 1 ≤ C0) {α : P → ℂ} {g : P → ℝ}
    (hg : ∀ x ∈ I, 0 ≤ g x) (hα : ∀ x ∈ I, ‖α x‖ ≤ C0 * g x) (y : P) :
    ‖nu2_b C0 lev I α g y‖ ≤ 1 := by
  by_cases hy : ∃ x ∈ I, y ∈ ts (lev x) x
  · obtain ⟨x, hx, hy⟩ := hy
    have e2 : nu2_b C0 lev I α g y = α x / ((C0 * g x : ℝ) : ℂ) :=
      nu2_single h hI (fun x => α x / ((C0 * g x : ℝ) : ℂ)) hx hy
    have h0 : 0 ≤ C0 * g x := mul_nonneg (by linarith) (hg x hx)
    rw [e2, norm_div, Complex.norm_real, Real.norm_of_nonneg h0]
    exact div_le_one_of_le₀ (hα x hx) h0
  · push Not at hy
    unfold nu2_b
    rw [Finset.sum_eq_zero fun x hx => by simp [hy x hx]]
    simp

private theorem nu2_bm {lev : P → ℕ} {I : Finset P} {g : P → ℝ} (hg : ∀ x ∈ I, 0 ≤ g x) (p : P)
    (r : ℝ) : bm (I.biUnion fun x => ts (lev x) x) (tm lev I g) p r =
      bm (nu2_F lev I g) (tm lev I g) p r := by
  unfold bm ms nu2_F
  symm
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) ?_
  intro y hy hy'
  rw [Finset.mem_filter] at hy
  by_contra h0
  exact hy' (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hy.1,
    lt_of_le_of_ne (nu2_tm_nonneg hg y) (Ne.symm h0)⟩, hy.2⟩)

private def nu2_E : Finset P := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)

private theorem nu2_div (a b N : ℤ) (hN : 0 < N) (h1 : a ≤ b + N) (h2 : b ≤ a + N) :
    a / N - b / N ∈ ({-1, 0, 1} : Finset ℤ) := by
  have e1 : a / N ≤ b / N + 1 := by
    have := Int.ediv_le_ediv hN h1
    rwa [Int.add_ediv_of_dvd_right (dvd_refl N), Int.ediv_self hN.ne'] at this
  have e2 : b / N ≤ a / N + 1 := by
    have := Int.ediv_le_ediv hN h2
    rwa [Int.add_ediv_of_dvd_right (dvd_refl N), Int.ediv_self hN.ne'] at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem nu2_sq (w z h : P) (j : ℕ) (hd : dst z h ≤ 2 ^ j) :
    ∃ e ∈ nu2_E, q w j z = q w j h + e := by
  obtain ⟨h1, h2, -⟩ := dst_coord z h
  have a1 := abs_le.1 (h1.trans hd)
  have a2 := abs_le.1 (h2.trans hd)
  have hN : (0 : ℤ) < 2 ^ j := by positivity
  have b1 : z.1 ≤ h.1 + 2 ^ j := by
    have : (z.1 : ℝ) ≤ h.1 + 2 ^ j := by linarith [a1.2]
    exact_mod_cast this
  have b2 : h.1 ≤ z.1 + 2 ^ j := by
    have : (h.1 : ℝ) ≤ z.1 + 2 ^ j := by linarith [a1.1]
    exact_mod_cast this
  have b3 : z.2 ≤ h.2 + 2 ^ j := by
    have : (z.2 : ℝ) ≤ h.2 + 2 ^ j := by linarith [a2.2]
    exact_mod_cast this
  have b4 : h.2 ≤ z.2 + 2 ^ j := by
    have : (h.2 : ℝ) ≤ z.2 + 2 ^ j := by linarith [a2.1]
    exact_mod_cast this
  refine ⟨q w j z - q w j h, Finset.mem_product.2 ⟨?_, ?_⟩, by abel⟩
  · exact nu2_div (z.1 + w.1) (h.1 + w.1) (2 ^ j) hN (by linarith) (by linarith)
  · exact nu2_div (z.2 + w.2) (h.2 + w.2) (2 ^ j) hN (by linarith) (by linarith)

open scoped Classical in
private theorem nu2_pack (F t : Finset P) (m : P → ℝ) (r : P → ℝ) (hm : ∀ x, 0 ≤ m x)
    (hd : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → r x + r y < dst x y) :
    ∑ h ∈ t, bm F m h (r h) ≤ ∑ x ∈ F, m x := by
  unfold bm ms
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hm x
    exact Finset.biUnion_subset.2 fun x _ => Finset.filter_subset _ _
  · intro x hx y hy hxy
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    have h1 := (Finset.mem_filter.1 hz).2
    have h2 := (Finset.mem_filter.1 hz').2
    have h3 := dst_tri x z y
    rw [dst_comm z y] at h3
    linarith [hd x hx y hy hxy]

open scoped Classical in
private theorem nu2_cov (F : Finset P) (m : P → ℝ) (hm : ∀ x, 0 ≤ m x) (A : ℝ) (hA : 0 < A)
    (w : P) : ∃ H : Finset (ℕ × P), ∑ h ∈ H, (2 : ℝ) ^ h.1 ≤ 72 / A * ∑ x ∈ F, m x ∧
      ∀ x ∈ F, (∃ r, 1 ≤ r ∧ A * r < bm F m x r) → ∃ h ∈ H, q w h.1 x = h.2 := by
  have hr : ∀ x, ∃ r : ℝ, 1 ≤ r ∧ ((∃ r, 1 ≤ r ∧ A * r < bm F m x r) → A * r < bm F m x r) := by
    intro x
    by_cases hx : ∃ r, 1 ≤ r ∧ A * r < bm F m x r
    · obtain ⟨r, h1, h2⟩ := hx
      exact ⟨r, h1, fun _ => h2⟩
    · exact ⟨1, le_rfl, fun h => absurd h hx⟩
  choose r hr1 hr2 using hr
  have hj : ∀ x, ∃ j : ℕ, 4 * r x ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 8 * r x := by
    intro x
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 4 * r x by linarith [hr1 x])
      (one_lt_two)
    exact ⟨n + 1, h2.le, by rw [pow_succ]; linarith⟩
  choose j hj1 hj2 using hj
  obtain ⟨t, ht, hdis, hcov⟩ := vitali (F.filter fun x => ∃ r, 1 ≤ r ∧ A * r < bm F m x r) r
    fun x _ => by linarith [hr1 x]
  refine ⟨(t ×ˢ nu2_E).image fun p => (j p.1, q w (j p.1) p.1 + p.2), ?_, ?_⟩
  · have h1 : ∑ h ∈ t, A * r h ≤ ∑ x ∈ F, m x :=
      (Finset.sum_le_sum fun h hh => (hr2 h (Finset.mem_filter.1 (ht hh)).2).le).trans
        (nu2_pack F t m r hm hdis)
    rw [← Finset.mul_sum] at h1
    have hE : nu2_E.card = 9 := by decide
    calc _ ≤ ∑ p ∈ t ×ˢ nu2_E, (2 : ℝ) ^ j p.1 :=
          Finset.sum_image_le_of_nonneg (f := fun h : ℕ × P => (2 : ℝ) ^ h.1)
            fun u _ => by positivity
      _ = ∑ h ∈ t, 9 * (2 : ℝ) ^ j h := by
          rw [Finset.sum_product]
          simp [hE]
      _ ≤ ∑ h ∈ t, 72 * r h := Finset.sum_le_sum fun h _ => by linarith [hj2 h]
      _ = 72 / A * (A * ∑ h ∈ t, r h) := by
          rw [← Finset.mul_sum]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · intro x hx hx'
    obtain ⟨y, hy, h1, h2⟩ := hcov x (Finset.mem_filter.2 ⟨hx, hx'⟩)
    obtain ⟨e, he, h3⟩ := nu2_sq w x y (j y) (by linarith [hj1 y, hr1 y])
    exact ⟨_, Finset.mem_image.2 ⟨(y, e), Finset.mem_product.2 ⟨hy, he⟩, rfl⟩, h3⟩

open scoped Classical in
private theorem nu2_cheb (F : Finset P) (m V : P → ℝ) (Q R : P → Prop) (T M : ℝ) (hT : 0 < T)
    (hm : ∀ x, 0 ≤ m x) (hV : ∀ x, 0 ≤ V x) (hR : ∀ x ∈ F, R x → Q x ∧ T < V x)
    (h : ∑ x ∈ F with Q x, m x * V x ≤ M) : ms F m R ≤ M / T := by
  rw [le_div_iff₀ hT]
  refine le_trans ?_ h
  unfold ms
  rw [Finset.sum_mul]
  calc _ ≤ ∑ x ∈ F with R x, m x * V x := Finset.sum_le_sum fun x hx => by
        rw [Finset.mem_filter] at hx
        exact mul_le_mul_of_nonneg_left (hR x hx.1 hx.2).2.le (hm x)
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => mul_nonneg (hm x) (hV x)
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, (hR x hx.1 hx.2).1⟩

/-- majorant of the transform -/
private def nu2_V (lev : P → ℕ) (I : Finset P) (g : P → ℝ) (p : P) : ℝ :=
  1 + ∑ x ∈ I, if dst p x ≤ 10 * 2 ^ lev x then 1 else 2 ^ lev x * g x / dst p x ^ 2

private theorem nu2_V_nonneg {lev : P → ℕ} {I : Finset P} {g : P → ℝ} (hg : ∀ x ∈ I, 0 ≤ g x)
    (p : P) : 0 ≤ nu2_V lev I g p := by
  unfold nu2_V
  refine add_nonneg zero_le_one (Finset.sum_nonneg fun x hx => ?_)
  have := hg x hx
  split_ifs <;> positivity

private theorem nu2_scale {C0 : ℝ} (hC0 : 1 ≤ C0) {z : ℂ} {v : ℝ} (h : ‖z‖ ≤ C0 * v) :
    ‖((1 / C0 : ℝ) : ℂ) * z‖ ≤ v := by
  have h0 : 0 < C0 := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_le_iff₀ h0]
  exact h

open scoped Classical in
/-- the smeared functional satisfies the hypotheses of `tbk` -/
private theorem nu_kap (C0 : ℝ) (hC0 : 1 ≤ C0) : ∃ C > 0, ∀ (lev : P → ℕ) (I : Finset P) (α : P → ℂ)
    (g : P → ℝ), Wh lev → Set.InjOn (tile lev) I →
    (∀ x ∈ I, 0 ≤ g x ∧ g x ≤ C0 * 2 ^ lev x ∧ ‖α x‖ ≤ C0 * g x) →
    (∀ (p : P) (r : ℝ), 1 ≤ r →
      ‖∑ x ∈ I, α x / 4 ^ lev x * ∑ y ∈ ts (lev x) x, K (cst r) p y‖ ≤
        C0 * (1 + ∑ x ∈ I, if dst p x ≤ 10 * 2 ^ lev x then 1 else
          2 ^ lev x * g x / dst p x ^ 2)) →
    (∀ (w v : P) (j : ℕ), ‖∑ x ∈ I, α x / 4 ^ lev x *
      (Finset.card {y ∈ ts (lev x) x | q w j y = v} : ℂ)‖ ≤ C0 * 2 ^ j) →
    ∑ x ∈ I, g x ≤ C0 * ‖∑ x ∈ I, α x‖ →
    ‖∑ x ∈ I, α x‖ ≤ C * kap (I.biUnion fun x => ts (lev x) x) := by
  have hC2 : 1 ≤ C0 ^ 2 := one_le_pow₀ hC0
  have hA : 1 ≤ 576 * C0 ^ 2 := by linarith
  obtain ⟨Ct, hCt, htail⟩ := sum_tail C0 (576 * C0 ^ 2) hC0 hA
  have hT : 0 < 8 * Ct * C0 ^ 2 := by positivity
  obtain ⟨Ck, hCk, hk⟩ := tbk (1 / C0 ^ 2) (max (576 * C0 ^ 2) (8 * Ct * C0 ^ 2)) (by positivity)
    (by rw [div_le_one (by positivity)]; exact hC2) (hA.trans (le_max_left _ _))
  refine ⟨C0 * Ck, by positivity, ?_⟩
  intro lev I α g hW hI hall hop hsq hsum
  have hg : ∀ x ∈ I, 0 ≤ g x := fun x hx => (hall x hx).1
  have hα : ∀ x ∈ I, ‖α x‖ ≤ C0 * g x := fun x hx => (hall x hx).2.2
  have hm : ∀ x, 0 ≤ tm lev I g x := nu2_tm_nonneg hg
  have hM : ∑ x ∈ I, g x = ∑ y ∈ nu2_F lev I g, tm lev I g y := (nu2_mass hW hI hg).symm
  have hν : ‖∑ x ∈ I, α x‖ ≤ C0 * ∑ y ∈ nu2_F lev I g, tm lev I g y := by
    rw [← hM, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hα)
  have hkF : kap (nu2_F lev I g) ≤ kap (I.biUnion fun x => ts (lev x) x) :=
    kap_mono (Finset.filter_subset _ _)
  suffices hmain : ∑ y ∈ nu2_F lev I g, tm lev I g y ≤ Ck * kap (nu2_F lev I g) by
    calc _ ≤ _ := hν
      _ ≤ C0 * (Ck * kap (I.biUnion fun x => ts (lev x) x)) :=
          mul_le_mul_of_nonneg_left (hmain.trans
            (mul_le_mul_of_nonneg_left hkF (by linarith))) (by linarith)
      _ = _ := by ring
  rcases (nu2_F lev I g).eq_empty_or_nonempty with hF | hF
  · rw [hF, Finset.sum_empty]
    exact mul_nonneg (by linarith) (kap_nonneg _)
  refine hk (nu2_F lev I g) (tm lev I g) (nu2_b C0 lev I α g)
    (fun p => (∀ r, 1 ≤ r → bm (nu2_F lev I g) (tm lev I g) p r ≤ 576 * C0 ^ 2 * r) ∧
      nu2_V lev I g p ≤ 8 * Ct * C0 ^ 2) hF hm (fun x hx => (Finset.mem_filter.1 hx).2)
    (nu2_b_le hW hI hC0 hg hα) ?_ ?_ ?_
  · have e := nu2_sum hW hI hC0 hg hα (fun _ => 1)
    simp only [one_mul] at e
    have e' : ∀ x ∈ I, α x / 4 ^ lev x * ∑ y ∈ ts (lev x) x, (1 : ℂ) = α x := by
      intro x _
      rw [Finset.sum_const, card_ts, nsmul_eq_mul]
      push_cast
      field_simp
    rw [e, Finset.sum_congr rfl e', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← hM]
    calc _ ≤ 1 / C0 ^ 2 * (C0 * ‖∑ x ∈ I, α x‖) := by gcongr
      _ = _ := by field_simp
  · intro p _ hp r hr
    refine ⟨(hp.1 r hr).trans (by gcongr; exact le_max_left _ _), ?_⟩
    refine le_trans ?_ (hp.2.trans (le_max_right _ _))
    unfold op
    rw [nu2_sum hW hI hC0 hg hα (fun y => K (cst r) p y)]
    exact nu2_scale hC0 (hop p r hr)
  · intro w
    obtain ⟨H, hH1, hH2⟩ := nu2_cov (nu2_F lev I g) (tm lev I g) hm (576 * C0 ^ 2) (by linarith) w
    refine ⟨H, ?_, ?_⟩
    · have e : 72 / (576 * C0 ^ 2) = 1 / C0 ^ 2 / 8 := by field_simp; norm_num
      rw [← e]
      refine le_trans (Finset.sum_le_sum fun h _ => ?_) hH1
      have e1 := nu2_sum hW hI hC0 hg hα (fun y => if q w h.1 y = h.2 then 1 else 0)
      have e2 : ∑ x ∈ nu2_F lev I g with q w h.1 x = h.2, nu2_b C0 lev I α g x *
          (tm lev I g x : ℂ) = ∑ y ∈ nu2_F lev I g, (if q w h.1 y = h.2 then 1 else 0) *
            (nu2_b C0 lev I α g y * (tm lev I g y : ℂ)) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
      rw [e2, e1]
      refine nu2_scale hC0 ?_
      simp only [Finset.sum_boole]
      exact hsq w h.2 h.1
    · have ht := htail lev I g hW hI (fun x hx => ⟨hg x hx, (hall x hx).2.1⟩)
        {p ∈ nu2_F lev I g | ∀ r, 1 ≤ r →
          bm (nu2_F lev I g) (tm lev I g) p r ≤ 576 * C0 ^ 2 * r}
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (by
          intro p hp r hr
          rw [nu2_bm hg]
          exact (Finset.mem_filter.1 hp).2 r hr)
      refine (nu2_cheb (nu2_F lev I g) (tm lev I g) (nu2_V lev I g) _ _ _ _ hT hm
        (nu2_V_nonneg hg) ?_ ht).trans (le_of_eq ?_)
      · intro x hx hx'
        have h1 : ∀ r, 1 ≤ r → bm (nu2_F lev I g) (tm lev I g) x r ≤ 576 * C0 ^ 2 * r := by
          intro r hr
          by_contra hc
          obtain ⟨h, hh, hq⟩ := hH2 x hx ⟨r, hr, not_le.1 hc⟩
          exact hx'.2 h hh hq
        exact ⟨h1, not_le.1 fun hc => hx'.1 ⟨h1, hc⟩⟩
      · rw [hM]
        have : Ct ≠ 0 := by linarith
        field_simp

end

/-! ### Finite unions of cells -/

section

private theorem main_ball (s : P) (r : ℝ) : {x : P | dst x s ≤ r}.Finite := by
  refine ((Set.finite_Icc (s.1 - ⌈r⌉) (s.1 + ⌈r⌉)).prod
    (Set.finite_Icc (s.2 - ⌈r⌉) (s.2 + ⌈r⌉))).subset ?_
  intro x hx
  have h1 := dst_coord x s
  have hx' : dst x s ≤ (⌈r⌉ : ℝ) := le_trans hx (Int.le_ceil r)
  have h2 := abs_le.1 (h1.1.trans hx')
  have h3 := abs_le.1 (h1.2.1.trans hx')
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rify <;> linarith [h2.1, h2.2, h3.1, h3.2]

private theorem main_near_dst {S : Finset P} {lev : P → ℕ} {x s : P} (h : s ∈ near S lev x) :
    s ∈ S ∧ dst x s ≤ 6 * 2 ^ lev x := by
  classical
  simp only [near, Finset.mem_filter] at h
  obtain ⟨hs, y, hy, hd⟩ := h
  refine ⟨hs, ?_⟩
  simp only [tile, Prod.mk.injEq] at hy
  have h2 : q 0 (lev x) x = q 0 (lev x) y := by rw [← hy.2, hy.1]
  have h3 := dst_of_q h2
  have h4 := dst_tri x y s
  linarith

private theorem main_near_sub (S : Finset P) (lev : P → ℕ) (x : P) : near S lev x ⊆ S :=
  fun _ h => (main_near_dst h).1

private theorem main_fin (S : Finset P) : analyticCapacity (cells S) ≠ ⊤ := by
  obtain ⟨C, _, h⟩ := cap_le_size
  have h1 : ∃ r : ℝ, 1 ≤ r ∧ ∀ s ∈ S, dst 0 s ≤ r := by
    refine ⟨1 + ∑ s ∈ S, dst 0 s, ?_, fun s hs => ?_⟩
    · have : 0 ≤ ∑ s ∈ S, dst 0 s := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    · have : dst 0 s ≤ ∑ s ∈ S, dst 0 s :=
        Finset.single_le_sum (f := fun s => dst 0 s) (fun _ _ => norm_nonneg _) hs
      linarith
  obtain ⟨r, hr, hs⟩ := h1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h S 0 r hr hs)

private theorem main_ex {S : Finset P} (h0 : 0 < (analyticCapacity (cells S)).toReal) :
    ∃ f a, AF S f a ∧ (analyticCapacity (cells S)).toReal ≤ 2 * ‖a‖ := by
  by_contra hcon
  push Not at hcon
  have h1 : analyticCapacity (cells S) ≤
      ENNReal.ofReal ((analyticCapacity (cells S)).toReal / 2) := by
    conv_lhs => unfold analyticCapacity
    refine iSup_le fun a => ?_
    obtain ⟨a, f, h1, h2, h3, h4⟩ := a
    have h5 := hcon f a ⟨h1, h2, h3, h4⟩
    change ‖a‖ₑ ≤ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by linarith)] at h2
  linarith

private theorem main_kap : ∃ A : ℝ, 1 ≤ A ∧ ∀ S : Finset P, S.Nonempty →
    analyticCapacity (cells S) ≤ ENNReal.ofReal (A * kap S) := by
  classical
  obtain ⟨Cs, hCs, hsize⟩ := cap_le_size
  obtain ⟨Cv, hCv, hcov⟩ := cover
  obtain ⟨Cψ, hCψ, hpou⟩ := pou
  obtain ⟨C1, hC1, htr⟩ := nu_trans Cψ hCψ
  obtain ⟨C2, hC2, hsq⟩ := nu_square Cψ hCψ
  obtain ⟨C0, hC01, hC0a, hC0b, hC0c, hC0d⟩ : ∃ C0 : ℝ, 1 ≤ C0 ∧ C1 ≤ C0 ∧ C2 ≤ C0 ∧
      6 * Cs ≤ C0 ∧ 2 * Cv ≤ C0 :=
    ⟨max (max C1 C2) (max (6 * Cs) (2 * Cv)), by simp [hC1], by simp, by simp, by simp, by simp⟩
  obtain ⟨Cn, hCn, hnu⟩ := nu_kap C0 hC01
  obtain ⟨A0, hA1, hA2, hA3⟩ : ∃ A0 : ℝ, 1 ≤ A0 ∧ 6 * Cs * Cv ≤ A0 ∧ 2 * Cn * Cv ≤ A0 :=
    ⟨max 1 (max (6 * Cs * Cv) (2 * Cn * Cv)), by simp, by simp, by simp⟩
  refine ⟨A0, hA1, fun S => ?_⟩
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS
  obtain ⟨lev, hWh, hv1, hv2, hv3⟩ := hcov S hS
  have hkS : 1 ≤ kap S := one_le_kap hS
  have hnd : ∀ x, ∀ s ∈ near S lev x, dst x s ≤ 6 * 2 ^ lev x := fun x s h => (main_near_dst h).2
  have hp : ∀ x, (1 : ℝ) ≤ 2 ^ lev x := fun x => one_le_pow₀ (by norm_num)
  have hlev : ∀ x, (near S lev x).Nonempty → 2 ^ lev x ≤ Cv * kap S := by
    rintro x ⟨s, hs⟩
    exact hv1 x s (main_near_sub _ _ _ hs) (by linarith [hnd x s hs, hp x])
  by_cases hall : ∃ x, near S lev x = S
  · obtain ⟨x, hx⟩ := hall
    have h1 := hsize S x (6 * 2 ^ lev x) (by linarith [hp x]) (fun s hs => hnd x s (by rwa [hx]))
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := hlev x (by rwa [hx])
    calc Cs * (6 * 2 ^ lev x) ≤ Cs * (6 * (Cv * kap S)) := by gcongr
      _ = 6 * Cs * Cv * kap S := by ring
      _ ≤ A0 * kap S := by gcongr
  push Not at hall
  have hss : ∀ x, near S lev x ⊂ S := fun x =>
    (main_near_sub S lev x).ssubset_of_ne (hall x)
  have hfin : {x | (near S lev x).Nonempty}.Finite := by
    refine (S.finite_toSet.biUnion fun s _ => main_ball s (6 * (Cv * kap S))).subset ?_
    rintro x ⟨s, hs⟩
    simp only [Set.mem_iUnion]
    refine ⟨s, main_near_sub _ _ _ hs, ?_⟩
    have h1 := hnd x s hs
    have h2 := hlev x ⟨s, hs⟩
    change dst x s ≤ _
    linarith
  obtain ⟨I, hIF, hinj, hrep⟩ := reps hWh hfin.toFinset
  have hIn : ∀ x ∈ I, (near S lev x).Nonempty := fun x hx => by simpa using hIF hx
  have hrep' : ∀ x, (near S lev x).Nonempty → ∃ y ∈ I, tile lev y = tile lev x := fun x hx =>
    hrep x (by simpa using hx)
  obtain ⟨g, hg⟩ : ∃ g : P → ℝ, ∀ x, g x = (analyticCapacity (cells (near S lev x))).toReal :=
    ⟨_, fun _ => rfl⟩
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; exact ENNReal.toReal_nonneg
  have hg1 : ∀ x, g x ≤ 6 * Cs * 2 ^ lev x := fun x => by
    have h1 := hsize (near S lev x) x (6 * 2 ^ lev x) (by linarith [hp x]) (hnd x)
    rw [hg]
    refine ENNReal.toReal_le_of_le_ofReal (by have := hp x; positivity) (h1.trans_eq ?_)
    congr 1
    ring
  have hg2 : ∀ x ∈ I, g x ≤ A0 * kap (near S lev x) := fun x hx => by
    rw [hg]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (kap_nonneg _))
      (ih _ (hss x) (hIn x hx))
  have hg3 : ∑ x ∈ I, g x ≤ Cv * (A0 * kap S) := by
    calc ∑ x ∈ I, g x ≤ ∑ x ∈ I, A0 * kap (near S lev x) := Finset.sum_le_sum hg2
      _ = A0 * ∑ x ∈ I, kap (near S lev x) := by rw [Finset.mul_sum]
      _ ≤ A0 * (Cv * kap S) := by gcongr; exact hv3 I hinj
      _ = _ := by ring
  by_contra hcon
  push Not at hcon
  have hcap : A0 * kap S < (analyticCapacity (cells S)).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (main_fin S)).1 hcon
  have hpos : 0 < (analyticCapacity (cells S)).toReal := lt_of_le_of_lt (by positivity) hcap
  obtain ⟨f, a, haf, ha⟩ := main_ex hpos
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := hpou lev hWh
  obtain ⟨ht1, ht2, ht3⟩ := htr S f a haf lev hWh ψ h1 h2 h3 h4 h5 h6 I hinj hrep'
  have hs1 := hsq S f a haf lev hWh ψ h1 h2 h3 h4 h5 h6 I hinj hrep'
  have hα : ∀ x, ‖pr f S (fun z => (ψ x z : ℂ))‖ ≤ C1 * g x := fun x => by
    have h7 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (main_fin (near S lev x))) (ht1 x)
    rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ← hg] at h7
  have hfinal := hnu lev I (fun x => pr f S (fun z => (ψ x z : ℂ))) g hWh hinj
    (fun x _ => ⟨hg0 x, (hg1 x).trans (by gcongr), (hα x).trans
      (mul_le_mul_of_nonneg_right hC0a (hg0 x))⟩)
    (fun p r hr => by
      have h8 := ht3 p r hr
      simp only [← hg] at h8
      refine h8.trans (mul_le_mul_of_nonneg_right hC0a ?_)
      refine add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => ?_)
      split_ifs
      · exact zero_le_one
      · have := hg0 x
        positivity)
    (fun w v j => (hs1 w v j).trans (by gcongr))
    (by
      rw [ht2]
      calc ∑ x ∈ I, g x ≤ Cv * (A0 * kap S) := hg3
        _ ≤ Cv * (2 * ‖a‖) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 2 * Cv * ‖a‖ := by ring
        _ ≤ C0 * ‖a‖ := by gcongr)
  rw [ht2] at hfinal
  have hU : kap (I.biUnion fun x => ts (lev x) x) ≤ Cv * kap S := by
    refine hv2 _ fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨s, hs⟩ := hIn x hx
    have h7 := (mem_ts_iff_tile hWh).1 hyx
    have h8 : lev y = lev x := congrArg Prod.fst h7
    have h9 := dst_of_q (mem_ts.1 hyx)
    refine ⟨s, main_near_sub _ _ _ hs, ?_⟩
    have h10 := dst_tri y x s
    have h11 := hnd x s hs
    rw [h8]
    linarith [hp x]
  have : 2 * ‖a‖ ≤ A0 * kap S := by
    calc 2 * ‖a‖ ≤ 2 * (Cn * (Cv * kap S)) := by gcongr; exact hfinal.trans (by gcongr)
      _ = 2 * Cn * Cv * kap S := by ring
      _ ≤ A0 * kap S := by gcongr
  linarith

/-- semiadditivity for finite unions of unit cells -/
private theorem cells_semi : ∃ M : ℝ≥0, ∀ S₁ S₂ : Finset P, analyticCapacity (cells (S₁ ∪ S₂)) ≤
    M * (analyticCapacity (cells S₁) + analyticCapacity (cells S₂)) := by
  obtain ⟨A, hA, h⟩ := main_kap
  obtain ⟨C, hC, h'⟩ := kap_le_cap
  refine ⟨Real.toNNReal (A * C) + 1, fun S₁ S₂ => ?_⟩
  rcases S₁.eq_empty_or_nonempty with rfl | h1
  · rw [Finset.empty_union]
    calc analyticCapacity (cells S₂) = 1 * analyticCapacity (cells S₂) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by simp) le_add_self
  rcases S₂.eq_empty_or_nonempty with rfl | h2
  · rw [Finset.union_empty]
    calc analyticCapacity (cells S₁) = 1 * analyticCapacity (cells S₁) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by simp) le_self_add
  have hA0 : 0 ≤ A := by linarith
  calc analyticCapacity (cells (S₁ ∪ S₂)) ≤ ENNReal.ofReal (A * kap (S₁ ∪ S₂)) :=
        h _ (h1.mono Finset.subset_union_left)
    _ ≤ ENNReal.ofReal (A * (kap S₁ + kap S₂)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (kap_union _ _) hA0)
    _ = ENNReal.ofReal A * (ENNReal.ofReal (kap S₁) + ENNReal.ofReal (kap S₂)) := by
        rw [ENNReal.ofReal_mul hA0, ENNReal.ofReal_add (kap_nonneg _) (kap_nonneg _)]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal C * analyticCapacity (cells S₁) +
        ENNReal.ofReal C * analyticCapacity (cells S₂)) := by
        gcongr
        · exact h' _ h1
        · exact h' _ h2
    _ = ENNReal.ofReal (A * C) * (analyticCapacity (cells S₁) + analyticCapacity (cells S₂)) := by
        rw [← mul_add, ← mul_assoc, ENNReal.ofReal_mul hA0]
    _ ≤ _ := by
        gcongr
        rw [ENNReal.coe_add]
        exact le_self_add

end

/-! ### Compact sets -/

section

/-- second order Taylor estimate for a holomorphic function bounded by one -/
private theorem fin_taylor {F : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ F (Metric.ball z₀ R)) (hb : ∀ z ∈ Metric.ball z₀ R, ‖F z‖ ≤ 1) :
    ‖deriv F z₀‖ ≤ 3 / R ∧ ∀ z ∈ Metric.ball z₀ R,
      ‖F z - F z₀ - deriv F z₀ * (z - z₀)‖ ≤ 7 / R / R * ‖z - z₀‖ ^ 2 := by
  have h0 : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hm : Set.MapsTo F (Metric.ball z₀ R) (Metric.ball (F z₀) 3) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖F z - F z₀‖ ≤ ‖F z‖ + ‖F z₀‖ := norm_sub_le _ _
      _ < 3 := by linarith [hb z hz, hb z₀ h0]
  have hs : ∀ z ∈ Metric.ball z₀ R, ‖dslope F z₀ z‖ ≤ 3 / R := fun z hz =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hd (hm.mono_right Metric.ball_subset_closedBall) hz
  have hgd : DifferentiableOn ℂ (dslope F z₀) (Metric.ball z₀ R) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h0)).2 hd
  have hR7 : 3 / R + 3 / R < 7 / R := by
    rw [← add_div]
    exact div_lt_div_of_pos_right (by norm_num) hR
  have hm2 : Set.MapsTo (dslope F z₀) (Metric.ball z₀ R)
      (Metric.ball (dslope F z₀ z₀) (7 / R)) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖dslope F z₀ z - dslope F z₀ z₀‖ ≤ ‖dslope F z₀ z‖ + ‖dslope F z₀ z₀‖ := norm_sub_le _ _
      _ < 7 / R := by linarith [hs z hz, hs z₀ h0]
  refine ⟨by simpa using hs z₀ h0, fun z hz => ?_⟩
  have h1 : ‖dslope F z₀ z - dslope F z₀ z₀‖ ≤ 7 / R / R * ‖z - z₀‖ := by
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd
      (hm2.mono_right Metric.ball_subset_closedBall) hz
    rwa [dist_eq_norm, dist_eq_norm] at this
  have h2 : F z - F z₀ - deriv F z₀ * (z - z₀) =
      (dslope F z₀ z - dslope F z₀ z₀) * (z - z₀) := by
    have := sub_smul_dslope F z₀ z
    rw [smul_eq_mul] at this
    rw [dslope_same, ← this]
    ring
  rw [h2, norm_mul]
  calc _ ≤ 7 / R / R * ‖z - z₀‖ * ‖z - z₀‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring

private theorem fin_infty {F : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hd : ∀ z, R < ‖z‖ → DifferentiableAt ℂ F z) (hb : ∀ z, R < ‖z‖ → ‖F z‖ ≤ 1)
    (h0 : Tendsto F (cocompact ℂ) (𝓝 0)) (ha : Tendsto (fun z => z * F z) (cocompact ℂ) (𝓝 a)) :
    ‖a‖ ≤ 3 * R ∧ ∀ z, R < ‖z‖ → ‖F z - a / z‖ ≤ 7 * R * R / ‖z‖ ^ 2 := by
  have hinv : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  set G : ℂ → ℂ := Function.update (fun w => F w⁻¹) 0 0 with hG
  have hGn : ∀ w, w ≠ 0 → G w = F w⁻¹ := fun w hw => by simp [hG, hw]
  have hG0 : G 0 = 0 := by simp [hG]
  have hc : ContinuousAt G 0 := by
    rw [hG, continuousAt_update_same]
    exact h0.comp hinv
  have hlt : ∀ w ∈ Metric.ball (0 : ℂ) R⁻¹, w ≠ 0 → R < ‖w⁻¹‖ := by
    intro w hw hw0
    rw [mem_ball_zero_iff] at hw
    rw [norm_inv]
    exact (lt_inv_comm₀ (norm_pos_iff.2 hw0) hR).1 hw
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hdiff : DifferentiableOn ℂ G (Metric.ball 0 R⁻¹) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds 0 hRi)).1 ⟨fun w hw => ?_, hc⟩
    have hw0 : w ≠ 0 := hw.2
    have h1 : DifferentiableAt ℂ (fun w => F w⁻¹) w :=
      (hd _ (hlt w hw.1 hw0)).comp w (differentiableAt_inv hw0)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hw0] with v hv using hGn v hv
  have hbd : ∀ w ∈ Metric.ball (0 : ℂ) R⁻¹, ‖G w‖ ≤ 1 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0, hG0]
    · rw [hGn w hw0]
      exact hb _ (hlt w hw hw0)
  obtain ⟨hA, hB⟩ := fin_taylor hRi hdiff hbd
  have hder : deriv G 0 = a := by
    have h1 : HasDerivAt G (deriv G 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hRi)).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at h1
    refine tendsto_nhds_unique (h1.congr' ?_) (ha.comp hinv)
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [slope_def_field, hG0, hGn w hw, div_eq_inv_mul]
  rw [hder] at hA hB
  refine ⟨by simpa using hA, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans hz)
  have hzm : z⁻¹ ∈ Metric.ball (0 : ℂ) R⁻¹ := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_strictAnti₀ hR hz
  have := hB z⁻¹ hzm
  rw [hG0, hGn _ (inv_ne_zero hz0), inv_inv, sub_zero, sub_zero, norm_inv, ← div_eq_mul_inv] at this
  refine this.trans (le_of_eq ?_)
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  field_simp

private theorem fin_ulim (𝒰 : Ultrafilter ℕ) {u : ℕ → ℂ} {C : ℝ}
    (h : ∀ᶠ n in (𝒰 : Filter ℕ), ‖u n‖ ≤ C) : ∃ x, Tendsto u 𝒰 (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (𝒰.map u) (by
    rw [le_principal_iff]
    exact h.mono fun n hn => mem_closedBall_zero_iff.2 hn)
  exact ⟨x, hx⟩

private theorem fin_diff (𝒰 : Ultrafilter ℕ) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hF : ∀ᶠ n in (𝒰 : Filter ℕ), DifferentiableOn ℂ (F n) (Metric.ball z₀ R) ∧
      ∀ z ∈ Metric.ball z₀ R, ‖F n z‖ ≤ 1)
    (hf : ∀ z ∈ Metric.ball z₀ R, Tendsto (fun n => F n z) 𝒰 (𝓝 (f z))) :
    DifferentiableAt ℂ f z₀ := by
  obtain ⟨d, hd⟩ := fin_ulim 𝒰 (u := fun n => deriv (F n) z₀)
    (hF.mono fun n hn => (fin_taylor hR hn.1 hn.2).1)
  have key : ∀ z ∈ Metric.ball z₀ R,
      ‖f z - f z₀ - d * (z - z₀)‖ ≤ 7 / R / R * ‖z - z₀‖ ^ 2 := by
    intro z hz
    refine le_of_tendsto (((hf z hz).sub (hf z₀ (Metric.mem_ball_self hR))).sub
      (hd.mul_const (z - z₀))).norm ?_
    exact hF.mono fun n hn => (fin_taylor hR hn.1 hn.2).2 z hz
  have : HasDerivAt f d z₀ := by
    rw [hasDerivAt_iff_isLittleO]
    have h1 : (fun z => f z - f z₀ - (z - z₀) • d) =O[𝓝 z₀] fun z => ‖z - z₀‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (7 / R / R) ?_
      filter_upwards [Metric.ball_mem_nhds z₀ hR] with z hz
      rw [smul_eq_mul, mul_comm (z - z₀) d, Real.norm_of_nonneg (by positivity)]
      exact key z hz
    refine h1.trans_isLittleO ?_
    refine (Asymptotics.isLittleO_norm_pow_id one_lt_two).comp_tendsto (k := fun z => z - z₀) ?_
    have h2 : Continuous fun z : ℂ => z - z₀ := by fun_prop
    simpa using h2.tendsto z₀
  exact this.differentiableAt

private theorem fin_mono {K L : Set ℂ} (h : K ⊆ L) : analyticCapacity K ≤ analyticCapacity L := by
  refine iSup_le fun a => ?_
  obtain ⟨f, h1, h2, h3, h4⟩ := a.2
  exact le_iSup (fun a : derivativesAtInfinity L => (‖(a : ℂ)‖₊ : ℝ≥0∞))
    ⟨a, f, h1.mono (Set.compl_subset_compl.2 h), fun z hz => h2 z fun h' => hz (h h'), h3, h4⟩

private theorem fin_scale {r : ℝ} (hr : 0 < r) (K : Set ℂ) :
    ENNReal.ofReal r * analyticCapacity {z | (r : ℂ) * z ∈ K} ≤ analyticCapacity K := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hco : Tendsto (fun z : ℂ => (r : ℂ)⁻¹ * z) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (inv_ne_zero hr0)).isClosedEmbedding.tendsto_cocompact
  rw [analyticCapacity, ENNReal.mul_iSup]
  refine iSup_le fun a => ?_
  obtain ⟨f, h1, h2, h3, h4⟩ := a.2
  have hmem : (r : ℂ) * a ∈ derivativesAtInfinity K := by
    refine ⟨fun z => f ((r : ℂ)⁻¹ * z), ?_, ?_, h3.comp hco, ?_⟩
    · refine h1.comp (by fun_prop) fun z hz => ?_
      simpa [hr0] using hz
    · intro z hz
      exact h2 _ (by simpa [hr0] using hz)
    · refine ((h4.comp hco).const_mul (r : ℂ)).congr fun z => ?_
      simp only [Function.comp]
      field_simp
  refine le_trans (le_of_eq ?_)
    (le_iSup (fun a : derivativesAtInfinity K => (‖(a : ℂ)‖₊ : ℝ≥0∞)) ⟨_, hmem⟩)
  simp only [nnNorm_mul, ENNReal.coe_mul]
  congr 1
  rw [← eNorm_eq_nnNorm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr.le]

private theorem fin_scale_eq {r : ℝ} (hr : 0 < r) (K : Set ℂ) :
    analyticCapacity {z | (r : ℂ) * z ∈ K} = ENNReal.ofReal r⁻¹ * analyticCapacity K := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 := fin_scale hr K
  have h2 := fin_scale (inv_pos.2 hr) {z | (r : ℂ) * z ∈ K}
  have h3 : {z : ℂ | ((r⁻¹ : ℝ) : ℂ) * z ∈ {z | (r : ℂ) * z ∈ K}} = K := by
    ext z
    simp [hr0]
  rw [h3] at h2
  refine le_antisymm ?_ h2
  have h4 := mul_le_mul_right h1 (ENNReal.ofReal r⁻¹)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hr).le, inv_mul_cancel₀ hr.ne',
    ENNReal.ofReal_one, one_mul] at h4

private theorem fin_eps (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, 2 / (2 : ℝ) ^ n < ε := by
  have : Tendsto (fun n : ℕ => 2 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact this.eventually (gt_mem_nhds hε)

/-- upper semicontinuity of the capacity -/
private theorem fin_usc {K : Set ℂ} (hK : IsCompact K) {L : ℕ → Set ℂ}
    (hL : ∀ n, ∀ w ∈ L n, ∃ z ∈ K, ‖w - z‖ ≤ 2 / 2 ^ n) {b : ℝ≥0∞} (hb : analyticCapacity K < b) :
    ∀ᶠ n in atTop, analyticCapacity (L n) < b := by
  by_contra hcon
  obtain ⟨b', hb1, hb2⟩ := exists_between hb
  have hfr : ∃ᶠ n in atTop, b' < analyticCapacity (L n) := by
    refine (not_eventually.1 hcon).mono fun n hn => hb2.trans_le (not_lt.1 hn)
  have hne : (atTop ⊓ 𝓟 {n | b' < analyticCapacity (L n)}).NeBot :=
    frequently_mem_iff_neBot.1 hfr
  set 𝒰 := Ultrafilter.of (atTop ⊓ 𝓟 {n | b' < analyticCapacity (L n)}) with h𝒰
  have hle : (𝒰 : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | b' < analyticCapacity (L n)} := Ultrafilter.of_le _
  have htop : (𝒰 : Filter ℕ) ≤ atTop := hle.trans inf_le_left
  have hp : ∀ᶠ n in (𝒰 : Filter ℕ), b' < analyticCapacity (L n) :=
    le_principal_iff.1 (hle.trans inf_le_right)
  have hex : ∀ n, ∃ (f : ℂ → ℂ) (a : ℂ), b' < analyticCapacity (L n) →
      (DifferentiableOn ℂ f (L n)ᶜ ∧ (∀ z ∉ L n, ‖f z‖ ≤ 1) ∧ Tendsto f (cocompact ℂ) (𝓝 0) ∧
        Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 a)) ∧ b' < (‖a‖₊ : ℝ≥0∞) := by
    intro n
    by_cases h : b' < analyticCapacity (L n)
    · obtain ⟨⟨a, f, hf⟩, ha⟩ := lt_iSup_iff.1 h
      exact ⟨f, a, fun _ => ⟨hf, ha⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose F a hFa using hex
  -- local separation
  have hloc : ∀ z₀ ∉ K, ∃ R > 0, ∀ᶠ n in (𝒰 : Filter ℕ),
      DifferentiableOn ℂ (F n) (Metric.ball z₀ R) ∧ ∀ z ∈ Metric.ball z₀ R, ‖F n z‖ ≤ 1 := by
    intro z₀ hz₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z₀ hz₀
    refine ⟨ε / 2, half_pos hε, ?_⟩
    filter_upwards [hp, htop (fin_eps (ε / 2) (half_pos hε))] with n hn hn2
    have hsub : Metric.ball z₀ (ε / 2) ⊆ (L n)ᶜ := by
      intro w hw hwL
      obtain ⟨z, hzK, hwz⟩ := hL n w hwL
      refine hball (?_ : z ∈ Metric.ball z₀ ε) hzK
      rw [mem_ball_iff_norm] at hw ⊢
      calc ‖z - z₀‖ = ‖(w - z₀) - (w - z)‖ := by congr 1; ring
        _ ≤ ‖w - z₀‖ + ‖w - z‖ := norm_sub_le _ _
        _ < ε := by linarith
    exact ⟨(hFa n hn).1.1.mono hsub, fun z hz => (hFa n hn).1.2.1 z (hsub hz)⟩
  have hlim : ∀ z, ∃ x, z ∉ K → Tendsto (fun n => F n z) 𝒰 (𝓝 x) := by
    intro z
    by_cases hz : z ∈ K
    · exact ⟨0, fun h => absurd hz h⟩
    · obtain ⟨R, hR, h⟩ := hloc z hz
      obtain ⟨x, hx⟩ := fin_ulim 𝒰 (h.mono fun n hn => hn.2 z (Metric.mem_ball_self hR))
      exact ⟨x, fun _ => hx⟩
  choose f hf using hlim
  -- infinity
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R := max R₀ 0 + 2 with hRdef
  have hRp : 0 < R := by positivity
  have hKR : ∀ z, R < ‖z‖ → z ∉ K := by
    intro z hz hzK
    have := hR₀ z hzK
    have := le_max_left R₀ 0
    linarith
  have hinf : ∀ᶠ n in (𝒰 : Filter ℕ), ‖a n‖ ≤ 3 * R ∧
      ∀ z, R < ‖z‖ → ‖F n z - a n / z‖ ≤ 7 * R * R / ‖z‖ ^ 2 := by
    filter_upwards [hp, htop (fin_eps 1 one_pos)] with n hn hn2
    have hout : ∀ z, R < ‖z‖ → z ∉ closure (L n) := by
      have h1 : closure (L n) ⊆ Metric.closedBall 0 R := by
        refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
        obtain ⟨z, hzK, hwz⟩ := hL n w hw
        rw [mem_closedBall_zero_iff]
        have h2 := hR₀ z hzK
        have h3 := le_max_left R₀ 0
        have h4 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
        linarith
      intro z hz hzL
      exact absurd (mem_closedBall_zero_iff.1 (h1 hzL)) (not_le.2 hz)
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hFa n hn
    refine fin_infty hRp (fun z hz => ?_) (fun z hz => h2 z fun h => hout z hz (subset_closure h))
      h3 h4
    refine h1.differentiableAt ?_
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds (hout z hz))
      (Set.compl_subset_compl.2 subset_closure)
  obtain ⟨α, hα⟩ := fin_ulim 𝒰 (hinf.mono fun n hn => hn.1)
  have hfinf : ∀ z, R < ‖z‖ → ‖f z - α / z‖ ≤ 7 * R * R / ‖z‖ ^ 2 := by
    intro z hz
    exact le_of_tendsto ((hf z (hKR z hz)).sub (hα.div_const z)).norm
      (hinf.mono fun n hn => hn.2 z hz)
  have hnorm : ∀ᶠ z in cocompact ℂ, R < ‖z‖ :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R
  have hinv0 : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℂ))
  have hzf : Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hinv0.const_mul (7 * R * R))
    filter_upwards [hnorm] with z hz
    have hz0 : 0 < ‖z‖ := hRp.trans hz
    have hz1 : z ≠ 0 := norm_pos_iff.1 hz0
    have h1 : z * f z - α = z * (f z - α / z) := by field_simp
    rw [h1, norm_mul]
    calc _ ≤ ‖z‖ * (7 * R * R / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (hfinf z hz) hz0.le
      _ = _ := by field_simp
  have hf0 : Tendsto f (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using hinv0
    refine (by simpa using h1.mul hzf : Tendsto _ (cocompact ℂ) (𝓝 (0 : ℂ))).congr' ?_
    filter_upwards [hnorm] with z hz
    have hz1 : z ≠ 0 := norm_pos_iff.1 (hRp.trans hz)
    field_simp
  have hmem : α ∈ derivativesAtInfinity K := by
    refine ⟨f, fun z hz => ?_, fun z hz => ?_, hf0, hzf⟩
    · obtain ⟨r, hr, h⟩ := hloc z hz
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hz
      have hm : 0 < min r ε := lt_min hr hε
      refine (fin_diff 𝒰 hm (h.mono fun n hn => ⟨hn.1.mono ?_, fun w hw => hn.2 w ?_⟩)
        fun w hw => hf w (hball ?_)).differentiableWithinAt
      · exact Metric.ball_subset_ball (min_le_left _ _)
      · exact Metric.ball_subset_ball (min_le_left _ _) hw
      · exact Metric.ball_subset_ball (min_le_right _ _) hw
    · obtain ⟨r, hr, h⟩ := hloc z hz
      exact le_of_tendsto (hf z hz).norm (h.mono fun n hn => hn.2 z (Metric.mem_ball_self hr))
  have h1 : b' ≤ (‖α‖₊ : ℝ≥0∞) := by
    refine ge_of_tendsto (ENNReal.tendsto_coe.2 hα.nnNorm) ?_
    exact hp.mono fun n hn => (hFa n hn).2.le
  have h2 : (‖α‖₊ : ℝ≥0∞) ≤ analyticCapacity K :=
    le_iSup (fun a : derivativesAtInfinity K => (‖(a : ℂ)‖₊ : ℝ≥0∞)) ⟨α, hmem⟩
  exact absurd (h1.trans h2) (not_le.2 hb1)

/-- grid points whose cells meet the scaled set -/
private theorem fin_grid {K : Set ℂ} (hK : IsCompact K) (n : ℕ) : ∃ S : Finset P,
    ∀ s, s ∈ S ↔ ∃ z ∈ K, (((2 : ℝ) ^ n : ℝ) : ℂ) * z ∈ cell s := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hfin : {s : P | ∃ z ∈ K, (((2 : ℝ) ^ n : ℝ) : ℂ) * z ∈ cell s}.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 ^ n * R + 1)
    refine (Set.finite_Icc ((-N, -N) : P) (N, N)).subset ?_
    rintro s ⟨z, hz, h1, h2⟩
    rw [Complex.re_ofReal_mul] at h1
    rw [Complex.im_ofReal_mul] at h2
    have h3 : |(2 : ℝ) ^ n * z.re| ≤ 2 ^ n * R := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans (hR z hz)) (by positivity)
    have h4 : |(2 : ℝ) ^ n * z.im| ≤ 2 ^ n * R := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans (hR z hz)) (by positivity)
    rw [abs_le] at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> rify <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨hfin.toFinset, fun s => by simp⟩

private theorem fin_cells {S : Finset P} {z : ℂ} : z ∈ cells S ↔ ∃ s ∈ S, z ∈ cell s := by
  simp [cells]

private theorem fin_round (z : ℂ) : z ∈ cell (round z.re, round z.im) :=
  ⟨abs_sub_round _, abs_sub_round _⟩

private theorem fin_cell_dist {s : P} {z w : ℂ} (hz : z ∈ cell s) (hw : w ∈ cell s) :
    ‖w - z‖ ≤ 2 := by
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h3, h4⟩ := hw
  rw [abs_le] at h1 h2 h3 h4
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h5 : |(w - z).re| ≤ 1 := by
    rw [Complex.sub_re, abs_le]
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  have h6 : |(w - z).im| ≤ 1 := by
    rw [Complex.sub_im, abs_le]
    constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
  linarith

/-- approximation of a compact set by scaled cells -/
private theorem fin_approx {K : Set ℂ} (hK : IsCompact K) : ∃ S : ℕ → Finset P,
    (∀ n, K ⊆ {z | (((2 : ℝ) ^ n : ℝ) : ℂ) * z ∈ cells (S n)}) ∧
    Tendsto (fun n => analyticCapacity {z | (((2 : ℝ) ^ n : ℝ) : ℂ) * z ∈ cells (S n)}) atTop
      (𝓝 (analyticCapacity K)) := by
  choose S hS using fin_grid hK
  have hsub : ∀ n, K ⊆ {z | (((2 : ℝ) ^ n : ℝ) : ℂ) * z ∈ cells (S n)} := fun n z hz =>
    fin_cells.2 ⟨_, (hS n _).2 ⟨z, hz, fin_round _⟩, fin_round _⟩
  refine ⟨S, hsub, tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · exact Eventually.of_forall fun n => hb.trans_le (fin_mono (hsub n))
  · refine fin_usc hK (fun n w hw => ?_) hb
    obtain ⟨s, hs, hw⟩ := fin_cells.1 hw
    obtain ⟨z, hz, hzs⟩ := (hS n s).1 hs
    refine ⟨z, hz, ?_⟩
    have h1 := fin_cell_dist hzs hw
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le] at h1
    rwa [le_div_iff₀ h2, mul_comm]

/-- from cells to compact sets -/
private theorem semi_of_cells (h : ∃ M : ℝ≥0, ∀ S₁ S₂ : Finset P, analyticCapacity (cells (S₁ ∪
    S₂)) ≤
    M * (analyticCapacity (cells S₁) + analyticCapacity (cells S₂))) :
    analyticCapacitySemiadditive := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun K₁ K₂ h₁ h₂ => ?_⟩
  obtain ⟨S₁, hs₁, ht₁⟩ := fin_approx h₁
  obtain ⟨S₂, hs₂, ht₂⟩ := fin_approx h₂
  refine ge_of_tendsto' (ENNReal.Tendsto.const_mul (ht₁.add ht₂) (Or.inr ENNReal.coe_ne_top))
    fun n => ?_
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : K₁ ∪ K₂ ⊆ {z | (((2 : ℝ) ^ n : ℝ) : ℂ) * z ∈ cells (S₁ n ∪ S₂ n)} := by
    rintro z (hz | hz)
    · obtain ⟨s, hs, hzs⟩ := fin_cells.1 (hs₁ n hz)
      exact fin_cells.2 ⟨s, Finset.mem_union_left _ hs, hzs⟩
    · obtain ⟨s, hs, hzs⟩ := fin_cells.1 (hs₂ n hz)
      exact fin_cells.2 ⟨s, Finset.mem_union_right _ hs, hzs⟩
  refine (fin_mono h3).trans ?_
  rw [fin_scale_eq h2, fin_scale_eq h2, fin_scale_eq h2, ← mul_add, mul_left_comm]
  exact mul_le_mul_right (hM _ _) _

end

end Grid

end MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted

end

@[expose] public section

namespace MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted

/--
Resolved true: Tolsa proves that analytic capacity is semiadditive, `γ(E ∪ F) ≤ C (γ(E) + γ(F))` for
compact `E, F ⊆ ℂ` with an absolute constant `C`; Hayman and Lingham record (Update 7.39) that the
problem has been proved by Tolsa. Source: W. K. Hayman and E. F. Lingham, Research Problems in
Function Theory, Fiftieth Anniversary Edition (2019), arXiv:1809.07200, Problem 7.39 (J. Korevaar);
resolution: X. Tolsa, Painlevé's problem and the semiadditivity of analytic capacity, Acta Math. 190
(2003), 105-149; arXiv:math/0204027, abstract: γ(E) ≈ γ₊(E) with constants independent of E, and as
a corollary γ is semiadditive; Hayman-Lingham, Update 7.39: 'This has been proved by Tolsa',
https://doi.org/10.1007/BF02393237.
-/
public theorem analyticCapacitySemiadditive_holds : analyticCapacitySemiadditive :=
  Grid.semi_of_cells Grid.cells_semi

end MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted

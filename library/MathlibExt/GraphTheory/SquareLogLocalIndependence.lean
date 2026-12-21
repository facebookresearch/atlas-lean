/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.LocalIndependenceErdosProblem804LocalIndependenceCubeLogRefuted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local independence on the square-logarithmic scale

Use independent random edges of probability $1/(e^{64}\log n)$. A binomial tail at tilt
$e^{64}$ rules out too many edges in any prescribed-size vertex set, while a second union
bound rules out independent sets with more than a constant times $(\log n)^2$ vertices.
The two events are excluded in the same graph. The first question of Erdős Problem 804 is
from UnsolvedMath record UM-30007042 (`EP-804`), `ulamai/UnsolvedMath` v1.8.0, CC BY 4.0;
see T. F. Bloom, [Erdős Problems, #804](https://www.erdosproblems.com/804).
-/

@[expose] public section

namespace MathlibExt.GraphTheory.LocalIndependenceErdosProblem804Wanted

/-- **Erdős Problem 804, first question.**
The assertion asks whether, for every $\varepsilon>0$ and all sufficiently large $n$, every
simple graph on $n$ vertices with the following local property contains an independent set
of size at least $n^{1/2-\varepsilon}$. The property is that every set of
$\lfloor(\ln n)^2\rfloor$ vertices contains at least $\lceil\ln n\rceil$ mutually nonadjacent
vertices. Its [resolution](local-independence-square-log-refuted.md) is stated separately.

Sources:
- T. F. Bloom, [Erdős Problem 804, first question](https://www.erdosproblems.com/804), for
  the question of Erdős and Hajnal.
- N. Alon and B. Sudakov, [§1, pp. 1–2](https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal4.pdf#page=1),
  for the square-logarithmic formulation and natural logarithms. They suppress integer
  rounding; the statement here specifies the floor and ceiling. -/
def localIndependenceSquareLog : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    HasLocalIndependence G ⌊Real.log n ^ 2⌋₊ ⌈Real.log n⌉₊ →
      ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧
        (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ I.card

open Filter

private theorem choose_two_bounds (a : ℕ) (ha : 2 ≤ a) :
    (a : ℝ) ^ 2 / 4 ≤ a.choose 2 ∧ (a.choose 2 : ℝ) ≤ (a : ℝ) ^ 2 := by
  rw [Nat.cast_choose_two]
  have ar : (2 : ℝ) ≤ a := by exact_mod_cast ha
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr ar)]

/-- **Graphs with square-logarithmic local and global independence bounds.**
There is an absolute $C>0$ such that for every sufficiently large $n$ there is a graph on
$n$ vertices in which every set of $\lfloor(\log n)^2\rfloor$ vertices contains at least
$\lceil\log n\rceil$ mutually nonadjacent vertices, but every independent set of the whole
graph has size at most $C(\log n)^2$. The logarithms are natural.

Source: N. Alon and B. Sudakov, [*On graphs with subgraphs having large independence numbers*, §1, (1), and Theorem 2.3](https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal4.pdf#page=1),
for the asymptotic upper bound. The explicit tilt, constants and handling of integer
rounding in this proof are derived here. -/
theorem exists_square_log_counterexamples : ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), HasLocalIndependence G ⌊Real.log n ^ 2⌋₊ ⌈Real.log n⌉₊ ∧
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → (I.card : ℝ) ≤ C * Real.log n ^ 2 := by
  let b := Real.exp 64
  have bpos : 0 < b := Real.exp_pos _
  have b1 : 1 ≤ b := by dsimp [b]; exact Real.one_le_exp (by norm_num)
  refine ⟨8 * b + 3, by positivity, ?_⟩
  have grows : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop 32, eventually_ge_atTop 1] with n large hn
  let L := Real.log n
  have L32 : 32 ≤ L := large
  have Lpos : 0 < L := by linarith
  let m := ⌊L ^ 2⌋₊
  let t := ⌈L⌉₊
  let d := ⌊L / 8⌋₊
  let a := ⌈8 * b * L ^ 2⌉₊ + 2
  let k := m * d + 1
  have Lsq : 32 * L ≤ L ^ 2 := by nlinarith [mul_nonneg Lpos.le (sub_nonneg.mpr L32)]
  have mlo : L ^ 2 - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ 2)]
  have mhi : (m : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have m2 : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ m by linarith)
  have thi : (t : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one Lpos.le).le
  have dlo : L / 16 ≤ (d : ℝ) := by linarith [Nat.lt_floor_add_one (L / 8)]
  have dhi : (d : ℝ) ≤ L / 8 := Nat.floor_le (by positivity)
  have room : t * (2 * d + 1) < m := by
    have tbound : (t : ℝ) * (2 * d + 1 : ℝ) ≤ (L + 1) * (2 * (L / 8) + 1) := by gcongr
    exact_mod_cast (show (t : ℝ) * (2 * d + 1 : ℝ) < m by linarith only [tbound, mlo, Lsq, L32])
  have bp : 1 ≤ b * L := by nlinarith [mul_le_mul_of_nonneg_right b1 Lpos.le]
  let p : unitInterval := ⟨1 / (b * L), by positivity, (div_le_one (by positivity)).mpr bp⟩
  have localBound : (m : ℝ) * L + b * (p : ℝ) * m.choose 2 - (k : ℝ) * Real.log b ≤ -L := by
    have hC := (choose_two_bounds m m2).2
    have hmean : b * (p : ℝ) * m.choose 2 ≤ (m : ℝ) * L := by
      have prod := mul_le_mul_of_nonneg_left mhi (Nat.cast_nonneg (α := ℝ) m)
      calc _ = (m.choose 2 : ℝ) / L := by change b * (1 / (b * L)) * _ = _; field_simp
           _ ≤ _ := (div_le_iff₀ Lpos).mpr (by nlinarith only [hC, prod])
    have hk : (m : ℝ) * (L / 16) ≤ k := by
      dsimp [k]; push_cast
      nlinarith only [mul_le_mul_of_nonneg_left dlo (Nat.cast_nonneg (α := ℝ) m)]
    rw [show Real.log b = 64 from Real.log_exp _]
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith only [hmean, hk, mul_le_mul_of_nonneg_right m1 Lpos.le]
  have a2 : 2 ≤ a := by dsimp [a]; omega
  have alo : 8 * b * L ^ 2 ≤ (a : ℝ) := by
    dsimp [a]; push_cast; linarith [Nat.le_ceil (8 * b * L ^ 2)]
  have globalBound : (a : ℝ) * L - (p : ℝ) * a.choose 2 ≤ -L := by
    have hC := (choose_two_bounds a a2).1
    have hmean : 2 * a * L ≤ (p : ℝ) * a.choose 2 := by
      change _ ≤ 1 / (b * L) * _; rw [one_div_mul_eq_div]; apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hC, mul_le_mul_of_nonneg_right alo (Nat.cast_nonneg (α := ℝ) a)]
    have a1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    linarith only [hmean, mul_le_mul_of_nonneg_right a1 Lpos.le]
  have expSmall : Real.exp (-L) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]; apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [Real.add_one_le_exp L]
  obtain ⟨G, localSet, globalSet⟩ := exists_localIndependence_of_exponential_bound
    (a := a) hn p b bpos room.le (lt_of_le_of_lt
      (add_le_add (Real.exp_le_exp.mpr localBound) (Real.exp_le_exp.mpr globalBound))
      (by linarith only [expSmall]))
  refine ⟨G, localSet, fun I ind ↦ ?_⟩
  have Ilt : (I.card : ℝ) < a := by exact_mod_cast globalSet I ind
  have ahi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * b * L ^ 2)
  dsimp [a] at Ilt; push_cast at Ilt
  change _ ≤ (8 * b + 3) * L ^ 2; nlinarith only [Ilt, ahi, Lsq, L32]

/-- **Square-logarithmic local independence need not force any positive power globally.**
For every real $\gamma>0$ and all sufficiently large $n$, some graph on $n$ vertices has an
independent $\lceil\log n\rceil$-set in every $\lfloor(\log n)^2\rfloor$-set but has no
independent set of size at least $n^\gamma$.

Source: Alon and Sudakov, [§1, inequality (1), p. 1](https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal4.pdf#page=1),
for the $O((\log n)^2)$ upper bound on the guaranteed global independence number. The
statement below every fixed positive power is deduced here. -/
theorem exists_square_log_below_power (γ : ℝ) (hγ : 0 < γ) : ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), HasLocalIndependence G ⌊Real.log n ^ 2⌋₊ ⌈Real.log n⌉₊ ∧
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → (I.card : ℝ) < (n : ℝ) ^ γ := by
  obtain ⟨C, hC, family⟩ := exists_square_log_counterexamples
  have o := (isLittleO_log_rpow_rpow_atTop 2 hγ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := o.bound (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [family, small, eventually_ge_atTop 1] with n hn h npos
  obtain ⟨G, loc, global⟩ := hn; refine ⟨G, loc, fun I ind ↦ (global I ind).trans_lt ?_⟩
  have np : (0 : ℝ) < n := by exact_mod_cast npos
  have powpos := Real.rpow_pos_of_pos np γ
  change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ 1 / (2 * C) * ‖(n : ℝ) ^ γ‖ at h
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg powpos.le,
    one_div_mul_eq_div] at h
  have hmul := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp h
  linarith only [hmul, powpos]

/-- **Independence number under the square-logarithmic local condition.**
For an absolute $C>0$ and all sufficiently large $n$ there is a graph $G$ such that every
$\lfloor(\ln n)^2\rfloor$-set contains $\lceil\ln n\rceil$ independent vertices, while
$\alpha(G)\le C(\ln n)^2$.

Source: Alon and Sudakov, [§1, (1), p. 1](https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal4.pdf#page=1),
for the upper bound; the floor and ceiling are made explicit here. -/
theorem exists_square_log_indepNum : ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), HasLocalIndependence G ⌊Real.log n ^ 2⌋₊ ⌈Real.log n⌉₊ ∧
      (G.indepNum : ℝ) ≤ C * Real.log n ^ 2 := by
  obtain ⟨C, pos, family⟩ := exists_square_log_counterexamples
  refine ⟨C, pos, ?_⟩
  filter_upwards [family] with n hn
  obtain ⟨G, loc, all⟩ := hn
  obtain ⟨I, hi⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨G, loc, hi.card_eq ▸ all I hi.1⟩

/-- **Resolution of Erdős Problem 804, first question.**
The [square-logarithmic assertion](local-independence-square-log.md) is false: for some
$\varepsilon>0$ there are arbitrarily large $n$ and a simple graph on $n$ vertices such that
every $\lfloor(\ln n)^2\rfloor$-set contains an independent set of size at least $\lceil\ln
n\rceil$, but all independent sets have size strictly less than $n^{1/2-\varepsilon}$.

Sources:
- T. F. Bloom, [Erdős Problem 804, first question](https://www.erdosproblems.com/804), for
  the question of Erdős and Hajnal.
- N. Alon and B. Sudakov, *On graphs with subgraphs having large independence numbers*,
  [§1, inequality (1), p. 1](https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal4.pdf#page=1)
  and [Theorem 2.3 and its proof, pp. 3–5](https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal4.pdf#page=3),
  for the square-logarithmic upper bound. The explicit rounding and the deduction below
  every fixed positive power are derived here. -/
theorem localIndependenceSquareLog_refuted : ¬ localIndependenceSquareLog := by
  intro claim
  obtain ⟨n, ⟨G, localSet, globalSet⟩, universal⟩ :=
    ((exists_square_log_below_power (1 / 4) (by norm_num)).and
      (claim (1 / 4) (by norm_num))).exists
  obtain ⟨I, ind, large⟩ := universal G localSet
  norm_num at large
  exact (not_lt_of_ge large) (globalSet I ind)

end MathlibExt.GraphTheory.LocalIndependenceErdosProblem804Wanted

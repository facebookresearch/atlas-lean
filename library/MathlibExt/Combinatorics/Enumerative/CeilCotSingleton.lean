/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.NumberTheory.WatsonCotangentDerivatives

/-!
# Singleton values of the cotangent ceiling sequence

`MetaMathlibExt.ceil_cot_singleton_iff` characterizes, for $r \in \mathbb{N}$ and
$m \ge 2$, when $m$ is the only positive integer whose cotangent ceiling is $r$.
The ceilings of $\cot(\pi/(2m))$ for integers $m \ge 1$ have increments of zero or one,
and each positive integer occurs once or twice. For the multiplicity bound, the mean
value theorem shows that the real-valued cotangent increases by more than one in
any two consecutive steps on this range. For an integer $r \ge 1$, counting the disjoint
fibers for values $1$ through $r$ gives the number of indices $m \ge 2$ with ceiling at most $r$.

For the negative cotangent floors, the $n$th positive singleton value in absolute value
and its unique index $m ≥ 2$ satisfy Jeffery's identity for every $n ≥ 1$. The proof
shows that these singleton values occur infinitely often, so the indexing never uses
the default value of `Nat.nth`.

## References

* Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29 (2026),
  Article 26.1.8, pp. 1–23, Lemma 9 (p. 13), Lemma 10 (pp. 13–14), Lemma 11 (p. 14), and
  Theorem 12 (p. 14).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.pdf#page=14
* The derivative computation uses `MetaMathlibExt.hasDerivAt_cot` from
  `MathlibExt.NumberTheory.WatsonCotangentDerivatives`.
-/

namespace MetaMathlibExt

open Real

/-- The chord of sine from zero to `π / 4`, evaluated at `π / (2 * x)`. -/
private theorem sqrt_two_div_le_sin {x : ℝ} (hx : 2 ≤ x) :
    √2 / x ≤ sin (π / (2 * x)) := by
  have hx₀ : 0 < x := by linarith
  have ht : 2 / x ≤ 1 := (div_le_one hx₀).2 hx
  have chord := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
    (y := π / 4) ⟨by positivity, by linarith [pi_pos]⟩
    (sub_nonneg.mpr ht) (show 0 ≤ 2 / x by positivity) (sub_add_cancel _ _)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, sin_pi_div_four] at chord
  convert chord using 1 <;> ring_nf

/-- From the second index onwards the cotangents increase by at most one. -/
private theorem cot_step_bounds {x : ℝ} (hx : 2 ≤ x) :
    cot (π / (2 * (x + 1))) - cot (π / (2 * x)) ∈ Set.Icc 0 1 := by
  let a := π / (2 * x)
  let b := π / (2 * (x + 1))
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x + 1 := by positivity
  have hdiff : a - b = (π / 2) / (x * (x + 1)) := by
    dsimp [a, b]
    field_simp
    ring
  have hab : 0 ≤ a - b := hdiff ▸ by positivity
  have ha : a ≤ π := (div_le_iff₀ (by positivity : 0 < 2 * x)).2
    (le_mul_of_one_le_right pi_pos.le (by linarith))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsa : √2 / x ≤ sin a := sqrt_two_div_le_sin hx
  have hsb : √2 / (x + 1) ≤ sin b := sqrt_two_div_le_sin (by linarith)
  have hsa₀ : 0 < sin a := lt_of_lt_of_le (by positivity) hsa
  have hsb₀ : 0 < sin b := lt_of_lt_of_le (by positivity) hsb
  have hcot : cot b - cot a = sin (a - b) / (sin a * sin b) := by
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_sub]
    field_simp
  change cot b - cot a ∈ Set.Icc 0 1
  rw [hcot]
  refine ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi hab (by linarith)) (by positivity), ?_⟩
  apply (div_le_one (mul_pos hsa₀ hsb₀)).2
  calc
    sin (a - b) ≤ a - b := sin_le hab
    _ = (π / 2) / (x * (x + 1)) := hdiff
    _ ≤ 2 / (x * (x + 1)) := by gcongr; linarith [pi_le_four]
    _ = √2 / x * (√2 / (x + 1)) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ sin a * sin b := mul_le_mul hsa hsb (by positivity) hsa₀.le

private theorem ceil_cot_step_bounds (n : ℕ) (hn : 1 ≤ n) :
    let g : ℕ → ℤ := fun m => ⌈Real.cot (Real.pi / (2 * m))⌉
    g n ≤ g (n + 1) ∧ g (n + 1) ≤ g n + 1 := by
  dsimp only
  rcases eq_or_lt_of_le hn with rfl | hn
  · norm_num [cot_eq_cos_div_sin, sin_pi_div_two, cos_pi_div_two,
      sin_pi_div_four, cos_pi_div_four]
  · obtain ⟨hlo, hhi⟩ := cot_step_bounds (x := n) (by exact_mod_cast hn)
    rw [Nat.cast_add, Nat.cast_one, ← Int.ceil_add_one]
    exact ⟨Int.ceil_mono (sub_nonneg.mp hlo), Int.ceil_mono (sub_le_iff_le_add'.mp hhi)⟩

/-- The ceiling of $\cot(\pi/(2m))$ is monotone on the integers $m \ge 1$. -/
private theorem ceil_cot_monotoneOn :
    MonotoneOn (fun m : ℕ => ⌈Real.cot (Real.pi / (2 * m))⌉) (Set.Ici 1) :=
  monotoneOn_nat_Ici_of_le_succ fun n hn => (ceil_cot_step_bounds n hn).1

/-- **Values taken once by the ceiling of $\cot(\pi/(2m))$.** For $m \ge 1$ let
$g(m) = \lceil \cot(\pi/(2m)) \rceil$. Let $r \in \mathbb{N}$ and $m \ge 2$ be natural numbers.
Then $m$ is the only integer $m' \ge 1$ with $g(m') = r$ if and only if $g(m-1) = r - 1$,
$g(m) = r$ and $g(m+1) = r + 1$.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Lemma 11 (`jis-2026-26.1.8-lem-11`).
The source assumes $r \ge 1$; the case $r = 0$ (where both sides are false since $g(m) \ge 1$ for
$m \ge 2$) is derived here. -/
public theorem ceil_cot_singleton_iff (r m : ℕ) (hm : 2 ≤ m) :
    let g : ℕ → ℤ := fun m => ⌈Real.cot (Real.pi / (2 * m))⌉
    {m' : ℕ | 1 ≤ m' ∧ g m' = r} = {m} ↔
      g (m - 1) = (r : ℤ) - 1 ∧ g m = r ∧ g (m + 1) = (r : ℤ) + 1 := by
  intro g
  have step (n : ℕ) (hn : 1 ≤ n) : g n ≤ g (n + 1) ∧ g (n + 1) ≤ g n + 1 :=
    ceil_cot_step_bounds n hn
  have mono : MonotoneOn g (Set.Ici 1) := ceil_cot_monotoneOn
  have hprev : 1 ≤ m - 1 := by omega
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · rintro ⟨⟨_, hgm⟩, unique⟩
    have hp := step (m - 1) hprev
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
    have hs := step m (by omega)
    have hpne : g (m - 1) ≠ r := fun h => by
      have := unique (m - 1) ⟨hprev, h⟩
      omega
    have hsne : g (m + 1) ≠ r := fun h => by
      have := unique (m + 1) ⟨by omega, h⟩
      omega
    exact ⟨by omega, hgm, by omega⟩
  · rintro ⟨hp, hgm, hs⟩
    refine ⟨⟨by omega, hgm⟩, ?_⟩
    rintro n ⟨hn, heq⟩
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · have := mono hn hprev (show n ≤ m - 1 by omega)
      omega
    · rfl
    · have := mono (show 1 ≤ m + 1 by omega) hn (show m + 1 ≤ n by omega)
      omega

-- The derivative is greater than 1/2, so two steps of the cotangent span more than one.
private theorem cot_two_step_lt {x : ℝ} (hx : 1 ≤ x) :
    cot (π / (2 * x)) + 1 < cot (π / (2 * (x + 2))) := by
  let θ (y : ℝ) := π / (2 * y)
  let F (y : ℝ) := cot (θ y)
  let D (y : ℝ) := π / (2 * (y * sin (θ y)) ^ 2)
  have hsin (y : ℝ) (hy : 1 ≤ y) : 0 < sin (θ y) := by
    have hy₀ : 0 < y := by linarith
    apply sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity)
    exact (div_lt_iff₀ (by positivity)).mpr (lt_mul_of_one_lt_right pi_pos (by linarith))
  have hderiv (y : ℝ) (hy : 1 ≤ y) : HasDerivAt F (D y) y := by
    have hy₀ : 0 < y := by linarith
    have hs := (hsin y hy).ne'
    have hθ : HasDerivAt θ (-π / (2 * y ^ 2)) y := by
      convert (hasDerivAt_const y π).fun_div (hasDerivAt_const_mul (x := y) (2 : ℝ))
        (by positivity : (2 : ℝ) * y ≠ 0) using 1
      simp only [zero_mul, zero_sub]
      field_simp
    have hc := hasDerivAt_cot hs
    have hcot : -(1 + cot (θ y) ^ 2) = -1 / sin (θ y) ^ 2 := by
      rw [cot_eq_cos_div_sin]
      field_simp
      nlinarith [sin_sq_add_cos_sq (θ y)]
    rw [hcot] at hc
    have heq : (-1 / sin (θ y) ^ 2) * (-π / (2 * y ^ 2)) = D y := by
      dsimp only [D]
      field_simp
    rw [← heq]
    exact hc.comp y hθ
  have hbound (y : ℝ) (hy : 1 ≤ y) : 1 / 2 < D y := by
    have hy₀ : 0 < y := by linarith
    have hs := hsin y hy
    have ht : 0 < θ y := by dsimp [θ]; positivity
    have hprod : y * sin (θ y) ≤ π / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * y)).mp (sin_le ht.le)
      linarith only [h]
    have hsq : (y * sin (θ y)) ^ 2 ≤ (π / 2) ^ 2 := by gcongr
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_pos pi_pos (sub_pos.mpr pi_lt_four)]
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope F D (show x < x + 2 by linarith)
    (fun y hy => (hderiv y (hx.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hderiv y (hx.trans hy.1.le))
  have h := hbound c (hx.trans hc.1.le)
  rw [heq, show x + 2 - x = 2 by ring] at h
  change cot (π / (2 * x)) + 1 < F (x + 2)
  linarith only [h]

/-- For an integer $m \ge 1$, the ceiling of $\cot(\pi/(2m))$ is positive if and only if
$m \ge 2$. -/
private theorem ceil_cot_pos_iff {m : ℕ} (hm : 1 ≤ m) :
    0 < ⌈Real.cot (Real.pi / (2 * m))⌉ ↔ 2 ≤ m := by
  constructor
  · intro h
    by_contra! hm₂
    obtain rfl : m = 1 := by omega
    norm_num [cot_eq_cos_div_sin, cos_pi_div_two] at h
  · intro hm₂
    refine lt_of_lt_of_le ?_ (ceil_cot_monotoneOn (show 1 ≤ 2 by omega) hm hm₂)
    norm_num [cot_eq_cos_div_sin, cos_pi_div_four, sin_pi_div_four]

/-- **The ceiling of $\cot(\pi/(2m))$ rises in steps of $0$ or $1$.** For $m \ge 1$ let
$g(m) = \lceil \cot(\pi/(2m)) \rceil$. Then for every $m \ge 1$, $g(m) \le g(m+1)$ and
$g(m+1) - g(m) \in \{0, 1\}$; and for every integer $n \ge 1$, the number of $m \ge 1$ with
$g(m) = n$ is $1$ or $2$.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Lemma 9 (`jis-2026-26.1.8-lem-9`). -/
public theorem ceil_cot_pi_div_two_mul_steps :
    let g : ℕ → ℤ := fun m => ⌈Real.cot (Real.pi / (2 * m))⌉
    (∀ m, 1 ≤ m → g m ≤ g (m + 1)) ∧ (∀ m, 1 ≤ m → g (m + 1) - g m ∈ ({0, 1} : Set ℤ)) ∧
      ∀ n : ℕ, 1 ≤ n → {m : ℕ | 1 ≤ m ∧ g m = n}.ncard ∈ ({1, 2} : Set ℕ) := by
  intro g
  have hstep (m : ℕ) (hm : 1 ≤ m) : g m ≤ g (m + 1) ∧ g (m + 1) ≤ g m + 1 :=
    ceil_cot_step_bounds m hm
  have hmono : MonotoneOn g (Set.Ici 1) := ceil_cot_monotoneOn
  refine ⟨fun m hm => (hstep m hm).1, ?_, ?_⟩
  · intro m hm
    have := hstep m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hgap (m : ℕ) (hm : 1 ≤ m) : g m < g (m + 2) := by
    have h := cot_two_step_lt (x := m) (by exact_mod_cast hm)
    apply Int.lt_ceil.mpr
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (Int.ceil_lt_add_one (cot (π / (2 * (m : ℝ))))).trans h
  have hlarge (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) ≤ g (2 * k) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h : 0 < g (2 * 1) := (ceil_cot_pos_iff (by norm_num)).2 (by norm_num)
      omega
    | succ k hk ih =>
      have h := hgap (2 * k) (by omega)
      rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
      omega
  intro n hn
  have hex : ∃ m, 1 ≤ m ∧ (n : ℤ) ≤ g m := ⟨2 * n, by omega, hlarge n hn⟩
  let k := Nat.find hex
  have hk : 1 ≤ k ∧ (n : ℤ) ≤ g k := Nat.find_spec hex
  have hk₁ : 1 < k := (ceil_cot_pos_iff hk.1).1 (show 0 < g k by omega)
  have hkprev : g (k - 1) < n := by
    by_contra! h
    exact (Nat.find_min hex (show k - 1 < k by omega)) ⟨by omega, h⟩
  have hgk : g k = n := by
    have h := (hstep (k - 1) (by omega)).2
    rw [Nat.sub_add_cancel hk.1] at h
    omega
  let S : Set ℕ := {m | 1 ≤ m ∧ g m = n}
  have hsub : S ⊆ {k, k + 1} := by
    intro m hm
    have hm' : 1 ≤ m ∧ g m = n := hm
    have hlo : k ≤ m := Nat.find_min' hex ⟨hm'.1, hm'.2.ge⟩
    have hhi : m < k + 2 := by
      by_contra! h
      have := hmono (show 1 ≤ k + 2 by omega) hm'.1 h
      have := hgap k hk.1
      omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hfin : ({k, k + 1} : Set ℕ).Finite := (Set.finite_singleton _).insert _
  have hlo : 0 < S.ncard := (Set.ncard_pos (hfin.subset hsub)).mpr ⟨k, hk.1, hgk⟩
  have hhi := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair (by omega : k ≠ k + 1)] at hhi
  change S.ncard ∈ ({1, 2} : Set ℕ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- **Counting $m$ with $\lceil \cot(\pi/(2m)) \rceil \le r$.** Let
$g(m) = \lceil \cot(\pi / (2m)) \rceil$ for integers $m \ge 1$, and call an integer $j$ a
singleton if exactly one integer $m \ge 1$ satisfies $g(m) = j$. For an integer $r \ge 1$, let
$s(r)$ be the number of singletons in $\{1, \dots, r\}$. Then the number of integers $m \ge 2$
with $g(m) \le r$ equals $2r - s(r)$.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Lemma 10 (`jis-2026-26.1.8-lem-10`). -/
public theorem ncard_ceil_cot_le_eq_two_mul_sub_singletons (r : ℕ) (hr : 1 ≤ r) :
    let g : ℕ → ℤ := fun m => ⌈Real.cot (Real.pi / (2 * m))⌉
    let mult : ℕ → ℕ := fun j => {m : ℕ | 1 ≤ m ∧ g m = j}.ncard
    {m : ℕ | 2 ≤ m ∧ g m ≤ r}.ncard = 2 * r - ((Finset.Icc 1 r).filter fun j => mult j = 1).card
    := by
  classical
  intro g mult
  let fiber (j : ℕ) : Set ℕ := {m | 1 ≤ m ∧ g m = j}
  let I := Finset.Icc 1 r
  have hmult (j : ℕ) (hj : j ∈ I) : mult j = 1 ∨ mult j = 2 := by
    have hj' := Finset.mem_Icc.mp hj
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      ceil_cot_pi_div_two_mul_steps.2.2 j hj'.1
  have hfinite (j : ℕ) (hj : j ∈ (I : Set ℕ)) : (fiber j).Finite := by
    apply Set.finite_of_ncard_ne_zero
    rcases hmult j (Finset.mem_coe.mp hj) with h | h <;> exact h.trans_ne (by decide)
  have hdisj : (I : Set ℕ).PairwiseDisjoint fiber := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun m hm hn => hij ?_
    exact_mod_cast (hm.2.symm.trans hn.2)
  have hunion : {m : ℕ | 2 ≤ m ∧ g m ≤ r} = ⋃ j ∈ (I : Set ℕ), fiber j := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hm, hmr⟩
      have hm₁ : m ∈ Set.Ici (1 : ℕ) := (le_trans (by decide : 1 ≤ 2) hm : 1 ≤ m)
      have hpos : 0 < g m := (ceil_cot_pos_iff hm₁).2 hm
      refine ⟨(g m).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact ⟨hm₁, by omega⟩
    · rintro ⟨j, hj, hjm⟩
      obtain ⟨hj₁, hjr⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      rcases hjm with ⟨hm, hgm⟩
      exact ⟨(ceil_cot_pos_iff hm).1 (show 0 < g m by omega), by omega⟩
  have hsum : (⋃ j ∈ (I : Set ℕ), fiber j).ncard = ∑ j ∈ I, mult j := by
    rw [I.finite_toSet.ncard_biUnion hfinite hdisj,
      finsum_mem_eq_finite_toFinset_sum _ I.finite_toSet, Finset.finite_toSet_toFinset]
  have hcount : (∑ j ∈ I, mult j) + (I.filter fun j => mult j = 1).card = 2 * r := by
    have hfilter : (∑ j ∈ I, if mult j = 1 then 1 else 0 : ℕ) =
        (I.filter fun j => mult j = 1).card := by
      exact Finset.sum_boole _ _
    rw [← hfilter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ I, (2 : ℕ) := Finset.sum_congr rfl fun j hj => by
        rcases hmult j hj with h | h <;> simp [h]
      _ = 2 * r := by
        have hcard : I.card = r := by
          rw [show I = Finset.Icc 1 r from rfl, Nat.card_Icc, Nat.sub_add_comm hr,
            Nat.sub_add_cancel hr]
        simp [Finset.sum_const, hcard, Nat.mul_comm]
  change {m : ℕ | 2 ≤ m ∧ g m ≤ r}.ncard = 2 * r - (I.filter fun j => mult j = 1).card
  rw [hunion, hsum]
  omega

-- A slope strictly greater than 1/2 ensures infinitely many singleton fibers.
private theorem ceil_cot_linear_bound {m : ℕ} (hm : 3 ≤ m) :
    17 * (m : ℤ) < 32 * ⌈cot (π / (2 * (m : ℝ)))⌉ := by
  let t := π / (2 * (m : ℝ))
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₆ : t ≤ π / 6 := by
    dsimp [t]
    gcongr
    linarith
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hcos := cos_le_cos_of_nonneg_of_le_pi ht.le (by linarith [pi_pos]) ht₆
  rw [cos_pi_div_six] at hcos
  have hsqrt : (17 / 10 : ℝ) ≤ √3 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg (3 : ℝ)]
  have hcot : (17 : ℝ) * m < 32 * cot t := by
    rw [cot_eq_cos_div_sin, ← mul_div_assoc, lt_div_iff₀ hs]
    calc
      17 * (m : ℝ) * sin t ≤ 17 * (m : ℝ) * t := by gcongr; exact sin_le ht.le
      _ = 17 * π / 2 := by dsimp [t]; field_simp
      _ < 32 * cos t := by linarith [pi_lt_d2]
  have h : (17 : ℝ) * m < 32 * (↑⌈cot t⌉ : ℝ) :=
    hcot.trans_le (mul_le_mul_of_nonneg_left (Int.le_ceil (cot t)) (by norm_num))
  dsimp only [t] at h
  exact_mod_cast h

/-- **Jeffery's conjecture on singletons of $\lfloor \cot(\pi/(2m)) \rfloor$.** Let
$f(m) = \lfloor \cot(\pi / (2m)) \rfloor$ for nonzero integers $m$. Let $a_1 < a_2 < \cdots$ list
the integers $k \ge 1$ for which exactly one integer $m \ge 2$ satisfies $f(-m) = -k$, and let
$b_1 < b_2 < \cdots$ list the integers $k \ge 2$ with $f(-k-1) < f(-k) < f(-k+1)$. Then for every
integer $n \ge 1$, $2a_n = b_n + n - 1$ (A223577, A223578).

If either list has fewer than $n$ terms, its $n$-th term is taken to be $0$.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 12 (`jis-2026-26.1.8-thm-12`). -/
public theorem jeffery_floor_cot_singletons (n : ℕ) (hn : 1 ≤ n) :
    let f : ℤ → ℤ := fun m => ⌊Real.cot (Real.pi / (2 * m))⌋
    let A : ℕ → Prop := fun k => 1 ≤ k ∧ ∃! m : ℕ, 2 ≤ m ∧ -(k : ℤ) = f (-(m : ℤ))
    let B : ℕ → Prop := fun k => 2 ≤ k ∧
      f (-(k : ℤ) - 1) < f (-(k : ℤ)) ∧ f (-(k : ℤ)) < f (-(k : ℤ) + 1)
    2 * Nat.nth A (n - 1) = Nat.nth B (n - 1) + n - 1 := by
  classical
  intro f A B
  let g : ℕ → ℤ := fun m => ⌈cot (π / (2 * (m : ℝ)))⌉
  let fiber (r : ℕ) : Set ℕ := {m | 1 ≤ m ∧ g m = (r : ℤ)}
  have hf (m : ℕ) : f (-(m : ℤ)) = -g m := by
    dsimp only [f, g]
    simp only [Int.cast_neg, Int.cast_natCast, mul_neg, div_neg, ← tan_inv_eq_cot, tan_neg,
      inv_neg, Int.floor_neg]
  have hmono : MonotoneOn g (Set.Ici 1) := ceil_cot_monotoneOn
  have hA (r : ℕ) : A r ↔ 1 ≤ r ∧ ∃ m, fiber r = {m} := by
    dsimp only [A]
    simp only [hf, neg_inj, eq_comm (a := (r : ℤ))]
    apply and_congr_right
    intro hr
    have he (m : ℕ) : (2 ≤ m ∧ g m = r) ↔ m ∈ fiber r := by
      change (2 ≤ m ∧ g m = r) ↔ 1 ≤ m ∧ g m = r
      exact ⟨fun h => ⟨by omega, h.2⟩,
        fun h => ⟨(ceil_cot_pos_iff h.1).1 (show 0 < g m by omega), h.2⟩⟩
    simp only [he, Set.eq_singleton_iff_unique_mem, ExistsUnique]
  have hB (m : ℕ) : B m ↔ 2 ≤ m ∧ g (m - 1) < g m ∧ g m < g (m + 1) := by
    dsimp only [B]
    apply and_congr_right
    intro hm
    have hprev : -(m : ℤ) + 1 = -((m - 1 : ℕ) : ℤ) := by omega
    have hnext : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hprev, hnext, hf, hf, hf]
    simp only [neg_lt_neg_iff, and_comm]
  have hloc {r m : ℕ} (hr : 1 ≤ r) (h : fiber r = {m}) : B m ∧ g m = r := by
    have hm : m ∈ fiber r := by rw [h]; exact Set.mem_singleton _
    have hm₂ : 2 ≤ m := (ceil_cot_pos_iff hm.1).1 (show 0 < g m by have := hm.2; omega)
    obtain ⟨hp, hgm, hs⟩ := (ceil_cot_singleton_iff r m hm₂).mp h
    change g (m - 1) = (r : ℤ) - 1 at hp
    change g m = (r : ℤ) at hgm
    change g (m + 1) = (r : ℤ) + 1 at hs
    exact ⟨(hB m).mpr ⟨hm₂, by omega, by omega⟩, hgm⟩
  let value (m : ℕ) : ℕ := (g m).toNat
  have hvalue {m : ℕ} (hm : B m) : A (value m) ∧ fiber (value m) = {m} := by
    obtain ⟨hm₂, hp, hs⟩ := (hB m).mp hm
    have hpos : 0 < g m := (ceil_cot_pos_iff (by omega)).2 hm₂
    have hr : 1 ≤ value m := by dsimp [value]; omega
    have hcast : (value m : ℤ) = g m := by dsimp [value]; omega
    have hstep (j : ℕ) (hj : 1 ≤ j) : g (j + 1) ≤ g j + 1 := (ceil_cot_step_bounds j hj).2
    have hprev := hstep (m - 1) (by omega)
    have hnext := hstep m (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hprev
    have hfiber : fiber (value m) = {m} := (ceil_cot_singleton_iff (value m) m hm₂).mpr <|
      show g (m - 1) = (value m : ℤ) - 1 ∧ g m = value m ∧
          g (m + 1) = (value m : ℤ) + 1 from
        ⟨by rw [hcast]; omega, hcast.symm, by rw [hcast]; omega⟩
    exact ⟨(hA _).mpr ⟨hr, m, hfiber⟩, hfiber⟩
  have hcast {m : ℕ} (hm : B m) : (value m : ℤ) = g m :=
    (hloc ((hA _).mp (hvalue hm).1).1 (hvalue hm).2).2.symm
  have hstrict : StrictMonoOn value (Set.ofPred B) := by
    intro a ha b hb hab
    have haba := hmono (show 1 ≤ a from (le_trans (by decide) ((hB a).mp ha).1))
      (show 1 ≤ b from (le_trans (by decide) ((hB b).mp hb).1)) hab.le
    have hne : value a ≠ value b := by
      intro he
      have h := (hvalue ha).2.symm.trans (he ▸ (hvalue hb).2)
      exact hab.ne (Set.singleton_injective h)
    exact lt_of_le_of_ne (by exact_mod_cast (hcast ha).trans_le (haba.trans_eq (hcast hb).symm)) hne
  -- The finite count from Lemma 10 is the number of elements of A up through r.
  have hcount (r : ℕ) :
      ((Finset.Icc 1 r).filter fun j => (fiber j).ncard = 1) =
        (Finset.range (r + 1)).filter A := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Set.ncard_eq_one, hA,
      Nat.lt_succ_iff]
    tauto
  have hcount_le (r : ℕ) (hr : 1 ≤ r) :
      {m : ℕ | 2 ≤ m ∧ g m ≤ r}.ncard = 2 * r - Nat.count A (r + 1) := by
    rw [Nat.count_eq_card_filter_range, ← hcount]
    exact ncard_ceil_cot_le_eq_two_mul_sub_singletons r hr
  have hinf : (Set.ofPred A).Infinite := by
    intro hfin
    let t := hfin.toFinset.card + 1
    have hsize := Nat.count_le_card hfin (17 * t + 1)
    have hsmall : {m : ℕ | 2 ≤ m ∧ g m ≤ (17 * t : ℕ)} ⊆ Set.Icc 1 (32 * t) := by
      rintro m ⟨hm, hgm⟩
      refine ⟨by omega, ?_⟩
      change m ≤ 32 * t
      by_contra! hlarge
      have hg := ceil_cot_linear_bound (m := m) (by dsimp [t] at hlarge; omega)
      dsimp only [g] at hgm
      push_cast at hgm
      omega
    have hc := Set.ncard_le_ncard hsmall (Set.finite_Icc ..)
    rw [hcount_le _ (by dsimp [t]; omega), ← Finset.coe_Icc, Set.ncard_coe_finset,
      Nat.card_Icc] at hc
    dsimp [t] at hc hsize
    omega
  let r := Nat.nth A (n - 1)
  have hrA : A r := Nat.nth_mem_of_infinite hinf _
  obtain ⟨hr, m, hm⟩ := (hA r).mp hrA
  obtain ⟨hmB, hgm⟩ := hloc hr hm
  have hvm : value m = r := by dsimp [value]; omega
  have hrank : Nat.count B m = Nat.count A r := by
    simp only [Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun a _ => value a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨hal, haB⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (hvalue haB).1⟩
      exact (hstrict haB hmB (Finset.mem_range.mp hal)).trans_eq hvm
    · intro a ha b hb he
      exact hstrict.injOn (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he
    · intro j hj
      obtain ⟨hjl, hjA⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj₁, a, ha⟩ := (hA j).mp hjA
      obtain ⟨haB, hva⟩ := hloc hj₁ ha
      have hv : value a = j := by dsimp [value]; omega
      have hal : a < m := (hstrict.lt_iff_lt haB hmB).mp <| by
        simpa only [hv, hvm] using Finset.mem_range.mp hjl
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hal, haB⟩, hv⟩
  have hnr : Nat.count A r = n - 1 := Nat.count_nth_of_infinite hinf _
  have hnm : Nat.nth B (n - 1) = m := by rw [← hnr, ← hrank, Nat.nth_count hmB]
  have hs : Nat.count A (r + 1) = n := by rw [Nat.count_succ_eq_succ_count_iff.mpr hrA, hnr]; omega
  have hI : {a : ℕ | 2 ≤ a ∧ g a ≤ r} = Set.Icc 2 m := by
    ext a
    change (2 ≤ a ∧ g a ≤ r) ↔ 2 ≤ a ∧ a ≤ m
    apply and_congr_right
    intro ha
    have hm₂ := ((hB m).mp hmB).1
    constructor
    · intro hga
      by_contra! hma
      have he := hmono (show 1 ≤ m by omega) (show 1 ≤ a by omega) hma.le
      have haf : a ∈ fiber r := ⟨by omega, by omega⟩
      rw [hm, Set.mem_singleton_iff] at haf
      omega
    · intro ham
      exact (hmono (show 1 ≤ a by omega) (show 1 ≤ m by omega) ham).trans_eq hgm
  have hc := hcount_le r hr
  rw [hI, hs, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hc
  change 2 * r = Nat.nth B (n - 1) + n - 1
  rw [hnm]
  have hm₂ := ((hB m).mp hmB).1
  omega

end MetaMathlibExt

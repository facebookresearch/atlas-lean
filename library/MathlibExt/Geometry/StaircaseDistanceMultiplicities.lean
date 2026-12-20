/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Geometry.FiniteDistanceCounting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Point sets with distance multiplicities n - 1, …, 1 (Erdős Problem 958)

The counterexamples consist of a short arc of equally spaced unit vectors together with the origin.
The radii give one distance, and the chords give a different distance for every positive index gap.

Source: T. F. Bloom, Erdős Problems, Problem #958, https://www.erdosproblems.com/958. The negative
answer is due to Clemen, Dumitrescu and Liu, Acta Math. Hungar. 177 (2025), 231–245 (Observation
5.1); the problem is recorded as Erdős Problems, Problem #958. UnsolvedMath record UM-30007100
(`EP-958`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Multiplicities count unordered pairs (MathlibExt's `distanceMultiplicity`): `n - 1, …, 1` add up to
`C(n, 2)`, the number of unordered pairs, so 'ordered pairs' cannot be meant. Only the direction
that Clemen, Dumitrescu and Liu refute is stated (multiplicities `n - 1, …, 1` force equally spaced
points on a line or a circle); the converse direction is not formalized. Equally spaced points on a
circle are consecutive points along an arc at a fixed angular step `α ≠ 0` (`IsEquallySpacedOnArc`,
formal-conjectures' `IsEquidistantOnCircle`); the step need not close up around the circle. If the
arc is short (`(n - 1) |α| ≤ π`), the `n - 1` chord lengths `2 r sin (j |α| / 2)`, `1 ≤ j < n`,
are distinct and have multiplicities `n - 1, …, 1`. The short-arc bound is not part of
`IsEquallySpacedOnArc`: a regular square also satisfies the predicate but determines only two
distances, its side and its diagonal.

The refutation asserts arbitrarily large counterexamples: for every threshold `N` there is a
counterexample of some size `n ≥ N`. The construction gives one of size `max N 5`, hence one at
every size `n ≥ 5`. Compared with the formal-conjectures statement `ErdosProblems/958.lean`
(equivalent; no code imported).
-/

@[expose] public section

namespace MathlibExt.Geometry.StaircaseDistanceMultiplicitiesErdosProblem958Wanted

/-- `A` consists of `|A|` equally spaced points on a line: `a, a + v, …, a + (|A| - 1) v` with
`v ≠ 0`. -/
def IsEquallySpacedOnLine (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
    (A : Set (EuclideanSpace ℝ (Fin 2))) = {x | ∃ i : ℕ, i < A.card ∧ x = a + (i : ℝ) • v}

/-- `A` consists of `|A|` equally spaced points along an arc of a circle: the points of the circle
with centre `c` and radius `r > 0` at the angles `θ + i α`, `0 ≤ i < |A|`, for some step `α ≠ 0`.
The step need not close up around the circle (see the module documentation): this is the problem's
'equidistant points on a circle'. -/
def IsEquallySpacedOnArc (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (r θ α : ℝ), 0 < r ∧ α ≠ 0 ∧
    (A : Set (EuclideanSpace ℝ (Fin 2))) = {x | ∃ i : ℕ, i < A.card ∧
      x = c + r • !₂[Real.cos (θ + i * α), Real.sin (θ + i * α)]}

/-- **Erdős problem 958: distance multiplicities $n-1, \dots, 1$.** Erdős Problem 958 (the direction
Erdős expected to fail), for all large $n$: every set of $n$ points of the plane that determines
exactly $n - 1$ distances, with multiplicities $n - 1, \dots, 1$ (counting unordered pairs),
consists of equally spaced points $a, a + v, \dots, a + (n - 1) v$ ($v \ne 0$) on a line, or of the
points at the angles $\theta + i \alpha$ ($0 \le i < n$, $\alpha \ne 0$) on a circle of positive
radius. Bloom's statement asks whether this holds "if and only if" and counts ordered pairs; here
multiplicities count unordered pairs, as in Clemen, Dumitrescu and Liu (§1, first display,
$1 \le i < j \le n$). The restriction to this direction and the explicit forms of the equally spaced
sets are derived here; the sources say "equidistant points on a line or on a circle". Clemen,
Dumitrescu and Liu answer the question negatively (abstract, result (4)).

Source: T. F. Bloom, Erdős Problems, Problem #958, https://www.erdosproblems.com/958 (the problem
record).

Source: F. C. Clemen, A. Dumitrescu and D. Liu, *On multiplicities of interpoint distances*, Acta
Mathematica Hungarica 177 (2025), no. 1, 231–245, https://doi.org/10.1007/s10474-025-01562-y,
§1, first display, and Question (4); arXiv:2505.04283v5 (3 February 2026). -/
def staircaseMultiplicitiesForceEquallySpaced : Prop :=
  ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →
    (distanceSet A).card = A.card - 1 →
    (distanceSet A).image (distanceMultiplicity A) = Finset.Icc 1 (A.card - 1) →
      IsEquallySpacedOnLine A ∨ IsEquallySpacedOnArc A

open Finset

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def polar (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]

private lemma dist_sq_coords (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

private lemma dist_polar_zero (t : ℝ) : dist (polar t) 0 = 1 := by
  have h := dist_sq_coords (polar t) 0
  change dist (polar t) 0 ^ 2 = (Real.cos t - 0) ^ 2 + (Real.sin t - 0) ^ 2 at h
  nlinarith [Real.sin_sq_add_cos_sq t, dist_nonneg (x := polar t) (y := 0)]

private noncomputable def chord (t : ℝ) := Real.sqrt (2 - 2 * Real.cos t)

private lemma dist_polar (s t : ℝ) : dist (polar s) (polar t) = chord (t - s) := by
  have h := dist_sq_coords (polar s) (polar t)
  change dist (polar s) (polar t) ^ 2 =
    (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 at h
  unfold chord
  rw [← Real.sqrt_sq (dist_nonneg (x := polar s) (y := polar t))]
  congr 1
  rw [Real.cos_sub]
  linarith only [h, Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]

private lemma chord_lt {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ Real.pi) (hst : s < t) :
    chord s < chord t := by
  apply Real.sqrt_lt_sqrt (by linarith [Real.cos_le_one s])
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hs ht hst]

private noncomputable def vertex (m : ℕ) (α : ℝ) (i : Fin (m + 1)) : Plane :=
  if i.val = m then 0 else polar (((i.val : ℝ) - 1) * α)

-- Color each increasing pair by its index gap, reserving color zero for the radii.
private def gap {m : ℕ} (i j : Fin (m + 1)) := if j.val = m then 0 else j.val - i.val

private lemma gap_lt {m : ℕ} {i j : Fin (m + 1)} (h : i < j) : gap i j < m := by
  have := j.isLt
  change i.val < j.val at h
  unfold gap
  split <;> omega

private lemma gap_count (m k : ℕ) :
    ((univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun ij => ij.1 < ij.2 ∧ gap ij.1 ij.2 = k)).card = m - k := by
  classical
  rw [← card_range (m - k)]
  apply card_bij (fun ij _ => ij.1.val)
  · rintro ⟨i, j⟩ h
    obtain ⟨hij, he⟩ := (mem_filter.mp h).2
    change i.val < j.val at hij
    change (if j.val = m then 0 else j.val - i.val) = k at he
    have := j.isLt
    apply mem_range.mpr
    change i.val < m - k
    split at he <;> omega
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' he
    obtain rfl : i = i' := Fin.ext he
    congr 1
    apply Fin.ext
    obtain ⟨hij, e⟩ := (mem_filter.mp h).2
    obtain ⟨hij', e'⟩ := (mem_filter.mp h').2
    change i.val < j.val at hij
    change i.val < j'.val at hij'
    change (if j.val = m then 0 else j.val - i.val) = k at e
    change (if j'.val = m then 0 else j'.val - i.val) = k at e'
    split at e <;> split at e' <;> omega
  · intro a ha
    replace ha := mem_range.mp ha
    let i : Fin (m + 1) := ⟨a, by omega⟩
    let j : Fin (m + 1) := ⟨if k = 0 then m else a + k, by split <;> omega⟩
    refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    change a < (if k = 0 then m else a + k) ∧
      (if (if k = 0 then m else a + k) = m then 0 else (if k = 0 then m else a + k) - a) = k
    split <;> split <;> omega

-- Once the distances distinguish the colors, their multiplicities depend only on the labels.
private lemma staircase {m : ℕ} (p : Fin (m + 1) ↪ Plane) (length : ℕ → ℝ)
    (hinj : Set.InjOn length (range m : Set ℕ))
    (hd : ∀ i j, i < j → dist (p i) (p j) = length (gap i j)) :
    let A := univ.map p
    (distanceSet A).card = m ∧ (distanceSet A).image (distanceMultiplicity A) = Icc 1 m := by
  classical
  let A := univ.map p
  let fiber (k : ℕ) := (univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
    (fun ij => ij.1 < ij.2 ∧ gap ij.1 ij.2 = k)
  have mult (k : ℕ) (hk : k < m) : distanceMultiplicity A (length k) = m - k := by
    rw [distanceMultiplicity_map_eq_card_filter_lt]
    convert gap_count m k using 2
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_univ, true_and]
    apply and_congr_right
    intro hij
    rw [hd i j hij]
    exact ⟨hinj (mem_range.mpr (gap_lt hij)) (mem_range.mpr hk), congrArg length⟩
  have lengths : distanceSet A = (range m).image length := by
    rw [distanceSet_map_eq_image_filter_lt]
    ext d
    simp only [mem_image, mem_filter, mem_product, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      exact ⟨gap i j, gap_lt hij, (hd i j hij).symm⟩
    · rintro ⟨k, hk, rfl⟩
      have hf : 0 < (fiber k).card := (gap_count m k).symm ▸ Nat.sub_pos_of_lt hk
      obtain ⟨⟨i, j⟩, hij⟩ := card_pos.mp hf
      obtain ⟨hlt, he⟩ := (mem_filter.mp hij).2
      exact ⟨(i, j), hlt, (hd i j hlt).trans (congrArg length he)⟩
  change (distanceSet A).card = m ∧ _
  constructor
  · rw [lengths, card_image_of_injOn hinj, card_range]
  · change (distanceSet A).image (distanceMultiplicity A) = _
    rw [lengths, image_image]
    ext k
    simp only [mem_image, mem_range, Function.comp_apply, mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mult i hi]
      omega
    · rintro ⟨hk, hk'⟩
      refine ⟨m - k, by omega, ?_⟩
      rw [mult _ (by omega)]
      omega

private lemma not_line {A : Finset Plane} {α : ℝ} (hs : 0 < Real.sin α)
    (hO : 0 ∈ A) (hE : polar 0 ∈ A) (hP : polar α ∈ A) : ¬ IsEquallySpacedOnLine A := by
  rintro ⟨a, v, hv, he⟩
  have line (x : Plane) (hx : x ∈ A) : (x 0 - a 0) * v 1 = (x 1 - a 1) * v 0 := by
    have hmem : x ∈ (A : Set Plane) := hx
    rw [he] at hmem
    obtain ⟨i, _, rfl⟩ := hmem
    change (a 0 + i * v 0 - a 0) * v 1 = (a 1 + i * v 1 - a 1) * v 0
    ring
  have ho := line _ hO
  have heast := line _ hE
  have hp := line _ hP
  change (0 - a 0) * v 1 = (0 - a 1) * v 0 at ho
  change (Real.cos 0 - a 0) * v 1 = (Real.sin 0 - a 1) * v 0 at heast
  change (Real.cos α - a 0) * v 1 = (Real.sin α - a 1) * v 0 at hp
  rw [Real.cos_zero, Real.sin_zero] at heast
  have hy : v 1 = 0 := by linarith only [ho, heast]
  rw [hy] at hp ho
  have hx : Real.sin α * v 0 = 0 := by linarith only [ho, hp]
  have hx' := (mul_eq_zero.mp hx).resolve_left hs.ne'
  apply hv
  ext i
  fin_cases i <;> assumption

private lemma not_arc {A : Finset Plane} {α : ℝ} (hc : Real.cos α < 1)
    (hO : 0 ∈ A) (hE : polar 0 ∈ A) (hP : polar α ∈ A) (hM : polar (-α) ∈ A) :
    ¬ IsEquallySpacedOnArc A := by
  rintro ⟨c, r, θ, β, _, _, he⟩
  have circle (x : Plane) (hx : x ∈ A) : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 := by
    have hmem : x ∈ (A : Set Plane) := hx
    rw [he] at hmem
    obtain ⟨i, _, rfl⟩ := hmem
    change (c 0 + r * Real.cos (θ + i * β) - c 0) ^ 2 +
      (c 1 + r * Real.sin (θ + i * β) - c 1) ^ 2 = r ^ 2
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ + i * β)
  have ho := circle _ hO
  change (0 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 at ho
  have onArc (t : ℝ) (ht : polar t ∈ A) :
      2 * (Real.cos t * c 0 + Real.sin t * c 1) = 1 := by
    have h := circle _ ht
    change (Real.cos t - c 0) ^ 2 + (Real.sin t - c 1) ^ 2 = r ^ 2 at h
    linarith only [ho, h, Real.sin_sq_add_cos_sq t]
  have heast := onArc 0 hE
  have hp := onArc α hP
  have hm := onArc (-α) hM
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at heast
  rw [Real.cos_neg, Real.sin_neg] at hm
  have h : Real.cos α = 1 := by
    linear_combination (hp + hm) / 2 - Real.cos α * heast
  exact hc.ne h

/-- **Erdős problem 958: multiplicities $n-1, \dots, 1$ without equal spacing, as a statement.**
This is the statement that the forward direction of Erdős Problem 958 fails for arbitrarily large
sets: for every $N$ there are $n \ge N$ and a set of $n$ points of the plane that determines $n - 1$
distances with multiplicities $n - 1, \dots, 1$ (counting unordered pairs) and is neither a set of
equally spaced points on a line nor a set of equally spaced points along an arc of a circle. Clemen,
Dumitrescu and Liu give, for every $n$, a set of $n$ points of the plane, not all collinear or
cocircular, with these multiplicities (abstract, result (4)); Bloom's record describes it as
equidistant points on a short circular arc on a circle of radius $1$, together with the centre. That
such a set is not equally spaced on a line or along an arc, in the explicit forms used here, and the
restriction to the forward direction are derived here.

Source: T. F. Bloom, Erdős Problems, Problem #958, https://www.erdosproblems.com/958 (the problem
record; Bloom counts ordered pairs, and here multiplicities count unordered pairs).

Source: F. C. Clemen, A. Dumitrescu and D. Liu, *On multiplicities of interpoint distances*, Acta
Mathematica Hungarica 177 (2025), no. 1, 231–245, https://doi.org/10.1007/s10474-025-01562-y,
§1 (multiplicity) and abstract, result (4) (the counterexamples); arXiv:2505.04283v5
(3 February 2026).
-/
public theorem staircaseMultiplicitiesForceEquallySpaced_refuted :
    ¬ staircaseMultiplicitiesForceEquallySpaced := by
  classical
  rintro ⟨N, hall⟩
  let m := max N 5 - 1
  have hm : 4 ≤ m := by dsimp [m]; omega
  let α := (Real.pi / 3) / ((m : ℝ) + 1)
  have hα : 0 < α := by dsimp [α]; positivity
  have htotal : ((m : ℝ) + 1) * α = Real.pi / 3 := by
    dsimp [α]
    field_simp
  have small (j : ℕ) (hj : j ≤ m) : (j : ℝ) * α < Real.pi / 3 := by
    have h : (j : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (show j < m + 1 by omega)
    exact (mul_lt_mul_of_pos_right h hα).trans_eq htotal
  have step_lt : α < Real.pi / 3 := by simpa using small 1 (by omega)
  let length (k : ℕ) := if k = 0 then 1 else chord (k * α)
  have mono {i j : ℕ} (hij : i < j) (hj : j < m) :
      chord (i * α) < chord (j * α) := by
    apply chord_lt (by positivity) (by linarith [small j hj.le, Real.pi_pos])
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hα
  have below (k : ℕ) (hk : k < m) : chord (k * α) < 1 := by
    have h := chord_lt (by positivity : 0 ≤ (k : ℝ) * α)
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) (small k hk.le)
    rw [show chord (Real.pi / 3) = 1 by norm_num [chord, Real.cos_pi_div_three]] at h
    exact h
  have inj : Set.InjOn length (range m : Set ℕ) := by
    intro i hi j hj e
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    by_cases iz : i = 0 <;> by_cases jz : j = 0
    · exact iz.trans jz.symm
    · exact False.elim ((below j hj).ne' (by simpa [length, iz, jz] using e))
    · exact False.elim ((below i hi).ne (by simpa [length, iz, jz] using e))
    · have eq : chord (i * α) = chord (j * α) := by simpa [length, iz, jz] using e
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim ((mono h hj).ne eq)
      · exact h
      · exact False.elim ((mono h hi).ne' eq)
  have hd (i j : Fin (m + 1)) (hij : i < j) :
      dist (vertex m α i) (vertex m α j) = length (gap i j) := by
    change i.val < j.val at hij
    have hi : i.val ≠ m := by have := j.isLt; omega
    by_cases hj : j.val = m
    · simpa [vertex, gap, length, hi, hj] using dist_polar_zero (((i.val : ℝ) - 1) * α)
    · have hdiff : j.val - i.val ≠ 0 := by omega
      simp only [vertex, ite_eq_right hi, ite_eq_right hj, gap, length, ite_eq_right hdiff,
        dist_polar]
      rw [Nat.cast_sub hij.le]
      congr 1
      ring
  have sep {i j : Fin (m + 1)} (h : i < j) : vertex m α i ≠ vertex m α j := by
    apply dist_pos.mp
    rw [hd i j h]
    by_cases hz : gap i j = 0
    · simp [length, hz]
    · have lt := mono (Nat.pos_of_ne_zero hz) (gap_lt h)
      simpa [length, hz, chord] using lt
  let p : Fin (m + 1) ↪ Plane := ⟨vertex m α, fun i j he => by
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (sep h he)
    · exact h
    · exact False.elim (sep h he.symm)⟩
  let A := univ.map p
  have hcard : A.card = m + 1 := by simp [A]
  obtain ⟨hdcard, hmult⟩ := staircase p length inj hd
  have member (i : Fin (m + 1)) : vertex m α i ∈ A := mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have origin : 0 ∈ A := by simpa [vertex] using member ⟨m, by omega⟩
  have arc (i : ℕ) (hi : i < m) : polar (((i : ℝ) - 1) * α) ∈ A := by
    simpa [vertex, hi.ne] using member ⟨i, by omega⟩
  have east : polar 0 ∈ A := by simpa using arc 1 (by omega)
  have plus : polar α ∈ A := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using arc 2 (by omega)
  have minus : polar (-α) ∈ A := by simpa using arc 0 (by omega)
  have hπ : α < Real.pi := by linarith [Real.pi_pos]
  have hc : Real.cos α < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hπ.le hα
  have hN : N ≤ A.card := by rw [hcard]; dsimp [m]; omega
  rcases hall A hN (by simpa [hcard] using hdcard) (by simpa [hcard] using hmult) with h | h
  · exact not_line (Real.sin_pos_of_pos_of_lt_pi hα hπ) origin east plus h
  · exact not_arc hc origin east plus minus h

end MathlibExt.Geometry.StaircaseDistanceMultiplicitiesErdosProblem958Wanted

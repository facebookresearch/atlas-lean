/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DeathBirthMoran
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.DeriveFintype
import Domains.Biology.Ecology.StarGraphMoran
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic lower bound for the absorption-time equations on the double star

`absorption_time_ge` bounds the singleton average of any real solution. It does not
require an identification of that solution with the expectation in the source.

For `r > 1`, take the product on each half, over its mutants, of the star factors from
`Domains.Biology.Ecology.StarGraphMoran`. Use the actual centre degree `d = k + 1`,
so the size argument of the star formula is `d + 1`. The two directions of every
centre–leaf edge cancel in the drift of either product. Only copying across the bridge
into a half affects its product's drift. Such a step changes the product by less than
`r / d` and has probability at most `r / (2 * d ^ 2)`. Thus the difference, scaled by
`d ^ 3 / r ^ 2`, has drift strictly greater than `-1`, the drift of `t` off the boundary.
It vanishes on the boundary, so a minimum argument bounds it by `t`. Exchanging the
stars gives a positive lower bound on both sets of leaves. This comparison replaces
the estimate of the probability of early fixation in the source.

## References

* [L. A. Goldberg, J. Lapinskas and D. Richerby, *Phase Transitions of the Moran Process
  and Algorithmic Consequences* (§5, Theorem 44, pp. 29–30)][goldberg2019moran].
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.DoubleStarAbsorptionWanted

open Finset
open Domains.Biology.Ecology.DeathBirthMoran (fitness replace)

/-- The vertex set of the double star `D_k`: the centres `x₁` (`center1`) and `x₂`
(`center2`), the `k` leaves `L₁` (`leaf1`) joined to `x₁`, and the `k` leaves `L₂`
(`leaf2`) joined to `x₂`. Thus `|V(D_k)| = 2 * k + 2`. -/
inductive DoubleStar (k : ℕ) : Type
  | center1 : DoubleStar k
  | center2 : DoubleStar k
  | leaf1 : Fin k → DoubleStar k
  | leaf2 : Fin k → DoubleStar k
deriving DecidableEq, Fintype

/-- The neighbours of a vertex in `D_k`: each leaf is joined only to its centre, and
each centre is joined to the other centre and to its `k` leaves. -/
def neighbors (k : ℕ) : DoubleStar k → Finset (DoubleStar k)
  | .center1 => {DoubleStar.center2} ∪ univ.image DoubleStar.leaf1
  | .center2 => {DoubleStar.center1} ∪ univ.image DoubleStar.leaf2
  | .leaf1 _ => {DoubleStar.center1}
  | .leaf2 _ => {DoubleStar.center2}

/-- Total fitness `∑ i, fᵢ` of the population when the mutants occupy `S`. -/
def totalFitness (k : ℕ) (r : ℝ) (S : Finset (DoubleStar k)) : ℝ :=
  ∑ i, fitness r S i

/-- `t` solves the **absorption-time equations** of the Moran process (Birth-death
updating) on `D_k` with mutant fitness `r`: `t ∅ = 0` and `t univ = 0` (fixation and
extinction are absorbing, so no further steps are taken), and for every other mutant
set `S`, `t S = 1 + ∑ i, ∑ j ∈ neighbors k i, (fᵢ / ∑ f) * (1 / deg i) * t (replace S i j)`,
where `i` ranges over all vertices (the reproducer is chosen with probability
proportional to fitness) and `j` over the neighbours of `i` (the offspring is placed
on a uniformly random neighbour). -/
def IsAbsorptionTimeFunction (k : ℕ) (r : ℝ) (t : Finset (DoubleStar k) → ℝ) : Prop :=
  t ∅ = 0 ∧ t univ = 0 ∧ ∀ S : Finset (DoubleStar k), S ≠ ∅ → S ≠ univ →
    t S = 1 + ∑ i, ∑ j ∈ neighbors k i,
      fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹ * t (replace S i j)

open DoubleStar
open Domains.Biology.Ecology.StarGraphMoran (hCentre hLeaf)

variable {k : ℕ} {r : ℝ}

@[to_additive]
private theorem prod_vertices {M : Type*} [CommMonoid M] (f : DoubleStar k → M) :
    ∏ v, f v = f center1 * (f center2 *
      ((∏ i, f (leaf1 i)) * ∏ i, f (leaf2 i))) := by
  have h : (univ : Finset (DoubleStar k)) = insert center1 (insert center2
      (univ.image leaf1 ∪ univ.image leaf2)) := by
    ext x
    cases x <;> simp
  have h₁ : Function.Injective (@leaf1 k) := fun _ _ => leaf1.inj
  have h₂ : Function.Injective (@leaf2 k) := fun _ _ => leaf2.inj
  rw [h, prod_insert (by simp), prod_insert (by simp), prod_union,
    prod_image h₁.injOn, prod_image h₂.injOn]
  rw [disjoint_left]
  rintro _ hx
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  simp

-- The increment on a directed edge, weighted by the reproducer's fitness.
private noncomputable def change (r : ℝ) (S : Finset (DoubleStar k))
    (f : Finset (DoubleStar k) → ℝ) (i j : DoubleStar k) : ℝ :=
  fitness r S i * (f (replace S i j) - f S)

-- Multiply the mean increment by total fitness and centre degree to clear denominators.
private noncomputable def drift (r : ℝ) (S : Finset (DoubleStar k))
    (f : Finset (DoubleStar k) → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ neighbors k i,
    ((k + 1 : ℝ) * ((neighbors k i).card : ℝ)⁻¹) * change r S f i j

private theorem drift_split (S : Finset (DoubleStar k)) (f : Finset (DoubleStar k) → ℝ) :
    drift r S f = change r S f center1 center2 + change r S f center2 center1 +
      (∑ i, (change r S f center1 (leaf1 i) + (k + 1 : ℝ) * change r S f (leaf1 i) center1)) +
      ∑ i, (change r S f center2 (leaf2 i) + (k + 1 : ℝ) * change r S f (leaf2 i) center2) := by
  have h₁ : Function.Injective (@leaf1 k) := fun _ _ => leaf1.inj
  have h₂ : Function.Injective (@leaf2 k) := fun _ _ => leaf2.inj
  have hn₁ : (center2 : DoubleStar k) ∉ univ.image leaf1 := by simp
  have hn₂ : (center1 : DoubleStar k) ∉ univ.image leaf2 := by simp
  rw [drift, sum_vertices]
  simp only [neighbors, singleton_union, sum_insert hn₁, sum_insert hn₂,
    card_insert_of_notMem hn₁, card_insert_of_notMem hn₂, card_image_of_injective _ h₁,
    card_image_of_injective _ h₂, sum_image h₁.injOn, sum_image h₂.injOn, card_univ,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0),
    one_mul, card_singleton, inv_one, mul_one, sum_singleton, sum_add_distrib]
  ring

private theorem solution_drift (hr : 1 < r) {t : Finset (DoubleStar k) → ℝ}
    (ht : IsAbsorptionTimeFunction k r t) (S : Finset (DoubleStar k)) (hS : S ≠ ∅)
    (hU : S ≠ univ) : drift r S t ≤ -2 * (k + 1 : ℝ) ^ 2 := by
  have hF : 2 * (k + 1 : ℝ) ≤ totalFitness k r S := by
    calc
      _ = ∑ _ : DoubleStar k, (1 : ℝ) := by rw [sum_vertices]; simp; ring
      _ ≤ _ := sum_le_sum fun i _ => by unfold fitness; split <;> first | exact hr.le | rfl
  have hpos : 0 < totalFitness k r S := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn (i : DoubleStar k) : ((neighbors k i).card : ℝ) ≠ 0 := by
    have h : (neighbors k i).Nonempty := by cases i <;> simp [neighbors]
    exact_mod_cast (card_pos.mpr h).ne'
  have hsum : (∑ i, ∑ _j ∈ neighbors k i,
      fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹) = 1 := by
    calc
      _ = ∑ i, fitness r S i / totalFitness k r S := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_const, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ (hn i), mul_one]
      _ = 1 := by rw [← sum_div]; exact div_self hpos.ne'
  calc
    drift r S t = ((k + 1 : ℝ) * totalFitness k r S) *
        ((∑ i, ∑ j ∈ neighbors k i,
          fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹ * t (replace S i j)) -
          (∑ i, ∑ _j ∈ neighbors k i,
            fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹) * t S) := by
      simp only [drift, change, sum_mul, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      field_simp
    _ = -((k + 1 : ℝ) * totalFitness k r S) := by
      rw [hsum, one_mul]
      linear_combination -((k + 1 : ℝ) * totalFitness k r S) * ht.2.2 S hS hU
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ (k : ℝ) + 1)]

-- The last two identities balance the two orientations of a spoke, according to
-- which endpoint is mutant. The strict bound controls a change across the bridge.
private structure Balanced (r d c l : ℝ) : Prop where
  centre : 0 ≤ c ∧ c ≤ 1
  leaf : 0 ≤ l ∧ l ≤ 1
  bridge : r * (1 - c) < r ^ 2 / d
  outward : r * c * (1 - l) = d * (1 - c)
  inward : d * r * l * (1 - c) = 1 - l

private theorem star_bounds (k : ℕ) (hr : 1 < r) :
    Balanced r (k + 1) (hCentre r (k + 2)) (hLeaf r (k + 2)) ∧
      (r - 1) / r ≤ 1 - hLeaf r (k + 2) := by
  have hr₀ : 0 < r := by linarith
  have hr₂ : 1 < r ^ 2 := by nlinarith
  let d := (k : ℝ) + 1
  have hd : 1 ≤ d := by simp [d]
  have hd₀ : 0 < d := by positivity
  have he : ((k + 2 : ℕ) : ℝ) - 1 = d := by unfold d; push_cast; ring
  unfold hCentre hLeaf
  rw [he]
  change Balanced r d _ _ ∧ _
  refine ⟨⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · field_simp
    nlinarith [show 0 < r ^ 4 by positivity]
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hd)]

private theorem spoke_cancel (S : Finset (DoubleStar k)) (w : DoubleStar k → ℝ)
    (x y : DoubleStar k) (h : Balanced r (k + 1) (w x) (w y)) :
    change r S (fun T => ∏ v ∈ T, w v) x y +
      (k + 1 : ℝ) * change r S (fun T => ∏ v ∈ T, w v) y x = 0 := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp [change, replace, hx, hy]
  · simp only [change, fitness, replace, hx, hy, ite_true, ite_false, prod_insert hy,
      ← mul_prod_erase S w hx]
    linear_combination -(∏ v ∈ S.erase x, w v) * h.outward
  · simp only [change, fitness, replace, hx, hy, ite_true, ite_false, prod_insert hx,
      ← mul_prod_erase S w hy]
    linear_combination -(∏ v ∈ S.erase y, w v) * h.inward
  · simp [change, replace, hx, hy]

private theorem bridge_bound (hr : 1 < r) (S : Finset (DoubleStar k)) (w : DoubleStar k → ℝ)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (x y : DoubleStar k) (hx : x ∈ S) (hy : y ∉ S)
    (hbx : r * (1 - w x) < r ^ 2 / (k + 1)) (hby : r * (1 - w y) < r ^ 2 / (k + 1)) :
    |change r S (fun T => ∏ v ∈ T, w v) x y + change r S (fun T => ∏ v ∈ T, w v) y x| <
      r ^ 2 / (k + 1) := by
  have hp (T : Finset (DoubleStar k)) : 0 ≤ ∏ v ∈ T, w v ∧ (∏ v ∈ T, w v) ≤ 1 := by
    refine ⟨prod_nonneg fun v _ => (hw v).1, ?_⟩
    exact prod_le_one₀ (fun v _ => (hw v).1) (fun v _ => (hw v).2)
  have lo : 0 ≤ (1 - w x) * (∏ v ∈ S.erase x, w v) :=
    mul_nonneg (sub_nonneg.mpr (hw x).2) (hp _).1
  have hi := mul_le_of_le_one_right (sub_nonneg.mpr (hw x).2) (hp (S.erase x)).2
  have hy₀ : 0 ≤ r * (1 - w y) := mul_nonneg (by linarith) (sub_nonneg.mpr (hw y).2)
  have h₁ := mul_nonneg hy₀ (hp S).1
  have h₂ := mul_le_of_le_one_right hy₀ (hp S).2
  have h₃ := le_mul_of_one_le_left (sub_nonneg.mpr (hw x).2) hr.le
  simp only [change, replace, fitness, hx, hy, ite_true, ite_false, prod_insert hy, one_mul]
  rw [abs_lt]
  constructor <;> linarith only [lo, hi, h₁, h₂, h₃, hbx, hby, mul_prod_erase S w hx]

private def weights (c₁ l₁ c₂ l₂ : ℝ) : DoubleStar k → ℝ
  | center1 => c₁
  | center2 => c₂
  | leaf1 _ => l₁
  | leaf2 _ => l₂

private theorem product_drift (hr : 1 < r) {c₁ l₁ c₂ l₂ : ℝ}
    (h₁ : Balanced r (k + 1) c₁ l₁) (h₂ : Balanced r (k + 1) c₂ l₂)
    (S : Finset (DoubleStar k)) :
    |drift r S (fun T => ∏ v ∈ T, weights c₁ l₁ c₂ l₂ v)| < r ^ 2 / (k + 1) := by
  let w : DoubleStar k → ℝ := weights c₁ l₁ c₂ l₂
  have hw (v : DoubleStar k) : 0 ≤ w v ∧ w v ≤ 1 := by
    cases v
    · exact h₁.centre
    · exact h₂.centre
    · exact h₁.leaf
    · exact h₂.leaf
  have hs₁ (i : Fin k) := spoke_cancel S w center1 (leaf1 i) h₁
  have hs₂ (i : Fin k) := spoke_cancel S w center2 (leaf2 i) h₂
  change |drift r S (fun T => ∏ v ∈ T, w v)| < _
  rw [drift_split]
  simp only [hs₁, hs₂, sum_const_zero, add_zero]
  have hr₀ : 0 < r := by linarith
  by_cases hx : center1 ∈ S <;> by_cases hy : center2 ∈ S
  · simpa [change, replace, hx, hy] using (by positivity : 0 < r ^ 2 / (k + 1 : ℝ))
  · exact bridge_bound hr S w hw _ _ hx hy h₁.bridge h₂.bridge
  · rw [add_comm]
    exact bridge_bound hr S w hw _ _ hy hx h₂.bridge h₁.bridge
  · simpa [change, replace, hx, hy] using (by positivity : 0 < r ^ 2 / (k + 1 : ℝ))

-- At a negative minimum of the difference between the solution and the proposed
-- lower bound, every move has nonnegative increment. The drifts rule this out.
private theorem drift_compare (hr : 1 < r) {t : Finset (DoubleStar k) → ℝ}
    (ht : IsAbsorptionTimeFunction k r t) (p q : Finset (DoubleStar k) → ℝ)
    (h₀ : p ∅ = q ∅) (hU : p univ = q univ)
    (hp : ∀ S, |drift r S p| < r ^ 2 / (k + 1))
    (hq : ∀ S, |drift r S q| < r ^ 2 / (k + 1)) (X : Finset (DoubleStar k)) :
    ((k + 1 : ℝ) ^ 3 / r ^ 2) * (p X - q X) ≤ t X := by
  have hr₀ : 0 < r := by linarith
  let A := (k + 1 : ℝ) ^ 3 / r ^ 2
  have hA : 0 < A := by unfold A; positivity
  let g := fun S => t S - A * (p S - q S)
  obtain ⟨S, -, hm⟩ := univ.exists_min_image g ⟨X, mem_univ _⟩
  suffices 0 ≤ g S from sub_nonneg.mp (this.trans (hm X (mem_univ _)))
  by_cases hS : S = ∅
  · simp [g, hS, h₀, ht.1]
  by_cases hV : S = univ
  · simp [g, hV, hU, ht.2.1]
  have hcomp : A * (drift r S p - drift r S q) ≤ drift r S t := by
    simp only [drift, change, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hw : 0 ≤ (k + 1 : ℝ) * ((neighbors k i).card : ℝ)⁻¹ * fitness r S i :=
      mul_nonneg (by positivity) (Domains.Biology.Ecology.DeathBirthMoran.fitness_pos hr₀ S i).le
    have hi := hm (replace S i j) (mem_univ _)
    unfold g at hi
    linarith only [mul_le_mul_of_nonneg_left hi hw]
  have hlo : -2 * (k + 1 : ℝ) ^ 2 < A * (drift r S p - drift r S q) := by
    rw [show -2 * (k + 1 : ℝ) ^ 2 = A * (-2 * (r ^ 2 / (k + 1))) by
      unfold A; field_simp]
    apply mul_lt_mul_of_pos_left _ hA
    linarith only [(abs_lt.mp (hp S)).1, (abs_lt.mp (hq S)).2]
  exact (hlo.not_ge (hcomp.trans (solution_drift hr ht S hS hV))).elim

-- Taking the factors on just one star means putting weight one on the other.
-- Exchange the stars to use the positive difference at each starting vertex.
private theorem singleton_sum (hr : 1 < r) {t : Finset (DoubleStar k) → ℝ}
    (ht : IsAbsorptionTimeFunction k r t) :
    2 * (k : ℝ) * (((k + 1 : ℝ) ^ 3 / r ^ 2) * ((r - 1) / r)) ≤ ∑ v, t {v} := by
  let c := hCentre r (k + 2)
  let l := hLeaf r (k + 2)
  let A := (k + 1 : ℝ) ^ 3 / r ^ 2
  let p := fun S : Finset (DoubleStar k) => ∏ v ∈ S, weights c l 1 1 v
  let q := fun S : Finset (DoubleStar k) => ∏ v ∈ S, weights 1 1 c l v
  have hr₀ : 0 < r := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨hb, hl⟩ := star_bounds k hr
  have hu : Balanced r (k + 1) 1 1 := by
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    simpa using (by positivity : 0 < r ^ 2 / (k + 1 : ℝ))
  have hU : p univ = q univ := by
    simp [p, q, prod_vertices, weights]
  have h₁ := drift_compare hr ht q p (by simp [p, q]) hU.symm
    (product_drift hr hu hb) (product_drift hr hb hu)
  have h₂ := drift_compare hr ht p q (by simp [p, q]) hU
    (product_drift hr hb hu) (product_drift hr hu hb)
  have hcentre : 0 ≤ A * (1 - c) := mul_nonneg hA (sub_nonneg.mpr hb.centre.2)
  have hleaf : A * ((r - 1) / r) ≤ A * (1 - l) := mul_le_mul_of_nonneg_left hl hA
  rw [sum_vertices]
  have hc₁ : 0 ≤ t {center1} := hcentre.trans (by
    simpa [q, p, weights, A] using h₁ {center1})
  have hc₂ : 0 ≤ t {center2} := hcentre.trans (by
    simpa [q, p, weights, A] using h₂ {center2})
  have hl₁ (i : Fin k) : A * ((r - 1) / r) ≤ t {leaf1 i} := hleaf.trans (by
    simpa [q, p, weights, A] using h₁ {leaf1 i})
  have hl₂ (i : Fin k) : A * ((r - 1) / r) ≤ t {leaf2 i} := hleaf.trans (by
    simpa [q, p, weights, A] using h₂ {leaf2 i})
  calc
    _ = 0 + (0 + ((∑ _i : Fin k, A * ((r - 1) / r)) +
        ∑ _i : Fin k, A * ((r - 1) / r))) := by simp [A]; ring
    _ ≤ _ := add_le_add hc₁ (add_le_add hc₂ (add_le_add
      (sum_le_sum fun i _ => hl₁ i) (sum_le_sum fun i _ => hl₂ i)))

/-- **Cubic absorption time of the Moran process on the double star.** Let `k ≥ 1` and
`r > 1`. For every real solution `t` of the absorption-time equations on `D_k` (zero at
extinction and fixation, and elsewhere one plus the probability-weighted average of
`t` at the next mutant set), the average `(∑ v, t {v}) / |V(D_k)|` over the starting
vertices, where `|V(D_k)| = 2 * k + 2`, is at least `(r - 1)^2 / (2^5 * r^4) * |V(D_k)|^3`.

Source: [L. A. Goldberg, J. Lapinskas and D. Richerby, *Phase Transitions of the Moran Process
and Algorithmic Consequences* (§5, Theorem 44, pp. 29–30)][goldberg2019moran] for the expected
absorption time; the conditional form for solutions of the equations is derived here. -/
public theorem absorption_time_ge (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 1 < r)
    (t : Finset (DoubleStar k) → ℝ) (ht : IsAbsorptionTimeFunction k r t) :
    (∑ v, t {v}) / ((2 * k + 2 : ℕ) : ℝ)
      ≥ (r - 1)^2 / (2^5 * r^4) * ((2 * k + 2 : ℕ) : ℝ)^3 := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr₀ : 0 < r := by linarith
  let A := (k + 1 : ℝ) ^ 3 / r ^ 2
  let b := (r - 1) / r
  have hA : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ b := div_nonneg (by linarith) hr₀.le
  have hb' : b ≤ 1 := (div_le_iff₀ hr₀).mpr (by linarith)
  push_cast
  calc
    _ = A * (b ^ 2 / 4) := by unfold A b; ring
    _ ≤ A * (b / 2) := mul_le_mul_of_nonneg_left (by nlinarith) hA
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      apply le_trans _ (singleton_sum hr ht)
      change _ ≤ 2 * (k : ℝ) * (A * b)
      linarith only [mul_le_mul_of_nonneg_right hk' (mul_nonneg hA hb)]

end WantedExt.Biology.Ecology.DoubleStarAbsorptionWanted

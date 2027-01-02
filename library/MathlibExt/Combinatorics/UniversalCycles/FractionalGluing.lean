/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FractionalGrid
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gluing positive fractional grid decompositions from overlapping parent boxes
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **The subgrid specified by omitted letters.** A chart labels each point of an
$(a+1)^r$ product by an ambient edge. Omitting letter $j_i$ in coordinate $i$ leaves
the images of exactly those points avoiding every omitted letter.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: transversal constructions;
omitted-letter presentation)][glockJoosKuhnOsthus2020]. -/
@[expose] public def omitSubgrid {E : Type*} [DecidableEq E] {r a : ℕ}
    (chart : (Fin r → Fin (a + 1)) → E) (j : Fin r → Fin (a + 1)) : Finset E :=
  (Finset.univ.filter fun y ↦ ∀ i, y i ≠ j i).image chart

private theorem tile_hit {E : Type*} [DecidableEq E] {r a : ℕ}
    (chart : (Fin r → Fin (a + 1)) → E) (inj : Function.Injective chart) {x j} :
    chart x ∈ omitSubgrid chart j ↔ ∀ i, x i ≠ j i := by
  constructor
  · intro h; obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp h
    exact (inj eq) ▸ (Finset.mem_filter.mp hy).2
  · exact fun h ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

/-- **Positive fractional gluing for nearly regular parent boxes.** Suppose the full
parent boxes are injective charts in an edge set $H$. Let $B_e$ be their number through
$e$. If $a,D>0$, $B_e\le D$, and $2(a+1)^ra^r(D-B_e)\le B_e$ for every $e\in H$, then
positive rational weights on their indexed width-$a$ subgrids give every edge of $H$
exactly unit load. Each weight is between $1/(2Da^r)$ and $2/(Da^r)$. Repeated copies
may be indexed separately. The proof divides each edge's demand among the actual boxes
through it before applying the signed inverse inside each box.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: grid constructions;
normalized fractional gluing)][glockJoosKuhnOsthus2020]. -/
public theorem positive_subgrid_gluing {I E : Type*} [Fintype I] [DecidableEq E] (r a D : ℕ)
    (ha : 0 < a) (hD : 0 < D) (H : Finset E) (chart : I → (Fin r → Fin (a + 1)) → E)
    (inject : ∀ i, Function.Injective (chart i)) (inside : ∀ i x, chart i x ∈ H) :
    let deg := fun e ↦ (Finset.univ.filter fun i ↦ e ∈ Finset.univ.image (chart i)).card
    (∀ e ∈ H, deg e ≤ D ∧ 2 * (a + 1) ^ r * a ^ r * (D - deg e) ≤ deg e) →
    ∃ w : I → (Fin r → Fin (a + 1)) → ℚ, (∀ i j,
      1 / (2 * (D : ℚ) * a ^ r) ≤ w i j ∧ w i j ≤ 2 / ((D : ℚ) * a ^ r)) ∧
      ∀ e ∈ H, (∑ i, ∑ j, if e ∈ omitSubgrid (chart i) j then w i j else 0) = 1 := by
  classical
  intro deg regular
  let b : ℕ := (a + 1) ^ r
  let c : ℕ := a ^ r
  have bp : 0 < b := Nat.pow_pos (Nat.succ_pos a)
  have cp : 0 < c := Nat.pow_pos ha
  let v : ℚ := 1 / D
  let u : ℚ := 1 / (2 * D * b * c)
  have positive (e) (he : e ∈ H) : 0 < deg e := by
    by_contra! h
    have zero : deg e = 0 := Nat.eq_zero_of_le_zero h
    have le := (regular e he).2; rw [zero,Nat.sub_zero] at le
    exact (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) bp) cp) hD).not_ge le
  have err (e) (he : e ∈ H) : |(1 : ℚ) / deg e - v| ≤ u := by
    obtain ⟨low, high⟩ := regular e he
    have ds : 0 < (D : ℚ) := by exact_mod_cast hD
    have es : 0 < (deg e : ℚ) := by exact_mod_cast positive e he
    have bc : 0 < (b : ℚ) := by exact_mod_cast bp
    have cc : 0 < (c : ℚ) := by exact_mod_cast cp
    have dif : (deg e : ℚ) ≤ D := by exact_mod_cast low
    have budget : (2:ℚ) * b * c * ((D : ℚ) - deg e) ≤ deg e := by
      rw [← Nat.cast_sub low]; exact_mod_cast high
    dsimp only [v,u]; rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le es dif))]
    field_simp; nlinarith [budget]
  have un : 0 ≤ u := by dsimp only [u]; positivity
  choose w exactLoad near using fun i ↦ fractional_subgrid_demands r a ha v u un
    (fun x ↦ 1 / deg (chart i x)) (fun x ↦ err _ (inside i x))
  refine ⟨w, fun i j ↦ ?_, fun e he ↦ ?_⟩
  · have ds : 0 < (D : ℚ) := by exact_mod_cast hD
    have bs : 0 < (b : ℚ) := by exact_mod_cast bp
    have cs : 0 < (c : ℚ) := by exact_mod_cast cp
    have dc : (c : ℚ) = (a : ℚ) ^ r := Nat.cast_pow ..
    have bound := near i j
    change |w i j - v * (1 / (a : ℚ)) ^ r| ≤ ((a+1 : ℕ) : ℚ) ^ r * u at bound
    rw [div_pow, one_pow, ← dc, ← Nat.cast_pow] at bound
    change |w i j - v * (1 / (c : ℚ))| ≤ (b : ℚ) * u at bound
    dsimp only [u,v] at bound
    rw [← dc]; obtain ⟨lo,hi⟩ := abs_le.mp bound
    have base : (1 / (D : ℚ)) * (1 / c) = 1 / (D * (c : ℚ)) := by ring
    have half : (b : ℚ) * (1 / (2 * D * b * c)) = 1 / (2 * D * c) := by field_simp
    rw [base,half] at lo hi
    have mid : 1 / ((D : ℚ) * c) = 2 * (1 / (2 * D * c)) := by ring
    have upper : 2 / ((D : ℚ) * c) = 4 * (1 / (2 * D * c)) := by ring
    have nonneg : (0 : ℚ) ≤ 1 / (2 * D * c : ℚ) := by positivity
    rw [mid] at lo hi; rw [upper]; constructor <;> linarith
  · have per (i) : (∑ j, if e ∈ omitSubgrid (chart i) j then w i j else 0) =
        if e ∈ Finset.univ.image (chart i) then 1 / (deg e : ℚ) else 0 := by
      by_cases hit : e ∈ Finset.univ.image (chart i)
      · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hit
        simp only [tile_hit _ (inject i), Finset.mem_image_of_mem _ (Finset.mem_univ x), ↓reduceIte]
        exact exactLoad i x
      · have no (j) : e ∉ omitSubgrid (chart i) j := fun h ↦ hit
          ((Finset.image_subset_image (Finset.filter_subset _ _)) h)
        simp [hit,no]
    rw [Finset.sum_congr rfl (fun i _ ↦ per i), ← Finset.sum_filter, Finset.sum_const]
    change (deg e) • (1 / (deg e : ℚ)) = 1
    rw [nsmul_eq_mul]; field_simp [show (deg e : ℚ) ≠ 0 by exact_mod_cast (positive e he).ne']

end MathlibExt.Combinatorics.UniversalCycles

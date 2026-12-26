/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RealSumProductExponent
public import MathlibExt.Combinatorics.RealSumProductExponentBloomLowerBoundHolds.WeightedSlices
import MathlibExt.Combinatorics.SolymosiSumProduct
import MathlibExt.Geometry.SzemerediTrotter
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Ring.Pointwise.Finset

/-!
# Rudnev–Stevens lower bound for the real sum-product exponent

`MathlibExt.Combinatorics.RealSumProductExponentWanted.rudnevStevensLowerBound_holds`
establishes the lower bound $1558/1167$. Counting collisions of vector sums in ordered
blocks of slopes supplies a set with many quotient representations. Incidence and energy
bounds control the sumset of this set. The resulting finite inequality loses a power of
the logarithm, which disappears in the limit inferior.

Misha Rudnev and Sophie Stevens, *An update on the sum-product problem*, Mathematical
Proceedings of the Cambridge Philosophical Society 173 (2022), no. 2, 411-430, Theorem 1
and Sections 2–5. https://arxiv.org/abs/2005.11145
-/

public section

namespace MathlibExt.Combinatorics.RealSumProductExponentWanted

open Finset
open scoped Pointwise

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private lemma point_injective : Function.Injective (fun p : ℝ × ℝ => point p.1 p.2) := by
  intro p q hp
  exact Prod.ext (congrArg (fun z : Plane => z 0) hp) (congrArg (fun z : Plane => z 1) hp)

private noncomputable def graphLine (m b : ℝ) : AffineSubspace ℝ Plane :=
  line[ℝ, point 0 b, point 1 (m + b)]

private lemma mem_graphLine {x y m b : ℝ} :
    point x y ∈ graphLine m b ↔ y = m * x + b := by
  rw [graphLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have hx : r = x := by
      simpa [AffineMap.lineMap_apply_module, point] using congrArg (fun z : Plane => z 0) hr
    calc
      y = (AffineMap.lineMap (point 0 b) (point 1 (m + b)) r) 1 :=
        (congrArg (fun z : Plane => z 1) hr).symm
      _ = m * x + b := by simp [AffineMap.lineMap_apply_module, point, ← hx]; ring
  · intro h
    refine ⟨x, ?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, point, h]
    ring

private lemma graphLine_injective :
    Function.Injective (fun p : ℝ × ℝ => graphLine p.1 p.2) := by
  intro p q h
  change graphLine p.1 p.2 = graphLine q.1 q.2 at h
  have hb : p.2 = q.2 := by
    have hzero : point 0 p.2 ∈ graphLine q.1 q.2 := by
      rw [← h]
      exact mem_graphLine.mpr (by ring)
    simpa using mem_graphLine.mp hzero
  have hone : point 1 (p.1 + p.2) ∈ graphLine q.1 q.2 := by
    rw [← h]
    exact mem_graphLine.mpr (by ring)
  exact Prod.ext (by have := mem_graphLine.mp hone; linarith) hb

private noncomputable def gridIncidences (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)) :
    Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((X ×ˢ Y) ×ˢ L).filter fun p => p.1.2 = p.2.1 * p.1.1 + p.2.2

private lemma gridIncidences_le (X Y : Finset ℝ) (L : Finset (ℝ × ℝ))
    (hL : ∀ l ∈ L, l.1 ≠ 0) :
    (gridIncidences X Y L).card ≤ L.card * min X.card Y.card := by
  classical
  have maps (p) (hp : p ∈ gridIncidences X Y L) :
      (p.1.1 ∈ X ∧ p.1.2 ∈ Y) ∧ p.2 ∈ L ∧ p.1.2 = p.2.1 * p.1.1 + p.2.2 := by
    simpa [gridIncidences, and_assoc] using hp
  have hx : (gridIncidences X Y L).card ≤ L.card * X.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun p => (p.2, p.1.1))
      (fun p hp => mem_product.mpr ⟨(maps p hp).2.1, (maps p hp).1.1⟩) ?_
    intro p hp q hq h
    obtain ⟨hl, hx⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.ext hx (by rw [(maps p hp).2.2, (maps q hq).2.2, hl, hx])) hl
  have hy : (gridIncidences X Y L).card ≤ L.card * Y.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun p => (p.2, p.1.2))
      (fun p hp => mem_product.mpr ⟨(maps p hp).2.1, (maps p hp).1.2⟩) ?_
    intro p hp q hq h
    obtain ⟨hl, hy⟩ := Prod.mk.inj h
    have he := (maps p hp).2.2
    rw [hl, hy, (maps q hq).2.2] at he
    exact Prod.ext (Prod.ext (mul_left_cancel₀ (hL _ (maps q hq).2.1)
      (add_right_cancel he.symm)) hy) hl
  rcases le_total X.card Y.card with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private lemma pow_two_thirds_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (2 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- The smaller side bounds the intersection of a line of nonzero slope with a grid.
This absorbs the point term from the planar incidence bound. -/
private lemma exists_gridIncidence_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)),
      (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card) := by
  classical
  obtain ⟨C, hC, hST⟩ := MathlibExt.Geometry.SzemerediTrotter.szemerediTrotter
  refine ⟨max 1 (2 * C), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro X Y L hL
  let n : ℝ := (X.card : ℝ) * Y.card
  let m : ℝ := L.card
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hnm := mul_nonneg hn hm
  change _ ≤ max 1 (2 * C) * ((n * m) ^ (2 / 3 : ℝ) + m)
  by_cases hsmall : n ≤ m ^ 2
  · let P := (X ×ˢ Y).image (fun p => point p.1 p.2)
    let J := L.image (fun p => graphLine p.1 p.2)
    have hP : (P.card : ℝ) = n := by
      simp [P, card_image_of_injective _ point_injective, n]
    have hJ : (J.card : ℝ) = m := by
      simp [J, card_image_of_injective _ graphLine_injective, m]
    have hrep (l) (hl : l ∈ J) : ∃ a b : Plane, a ≠ b ∧ l = line[ℝ, a, b] := by
      obtain ⟨⟨s, t⟩, _, rfl⟩ := mem_image.mp hl
      refine ⟨point 0 t, point 1 (s + t), ?_, rfl⟩
      intro h
      have := (Prod.mk.inj (point_injective h)).1
      norm_num at this
    have hinc : (gridIncidences X Y L).card ≤
        ((P ×ˢ J).filter fun p => p.1 ∈ p.2).card := by
      refine card_le_card_of_injOn (fun p => (point p.1.1 p.1.2, graphLine p.2.1 p.2.2)) ?_ ?_
      · intro p hp
        obtain ⟨hp, he⟩ := mem_filter.mp hp
        obtain ⟨hxy, hl⟩ := mem_product.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hxy, mem_image_of_mem _ hl⟩,
          mem_graphLine.mpr he⟩
      · intro p _ q _ he
        obtain ⟨hp, hq⟩ := Prod.mk.inj he
        exact Prod.ext (point_injective hp) (graphLine_injective hq)
    have hpow : n ≤ (n * m) ^ (2 / 3 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Real.rpow_nonneg hnm _)
      rw [pow_two_thirds_cube hnm, mul_pow n m, pow_succ n 2]
      exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg n)
    calc
      _ ≤ (((P ×ˢ J).filter fun p => p.1 ∈ p.2).card : ℝ) := by exact_mod_cast hinc
      _ ≤ C * ((n * m) ^ (2 / 3 : ℝ) + n + m) := by
        simpa only [hP, hJ, Real.mul_rpow hn hm] using hST P J hrep
      _ ≤ 2 * C * ((n * m) ^ (2 / 3 : ℝ) + m) := by
        nlinarith [mul_le_mul_of_nonneg_left hpow hC.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (Real.rpow_nonneg hnm _) hm)
  · let d : ℝ := (min X.card Y.card : ℕ)
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hd₂ : d ^ 2 ≤ n := by
      have hx : d ≤ (X.card : ℝ) := by dsimp only [d]; exact_mod_cast min_le_left X.card Y.card
      have hy : d ≤ (Y.card : ℝ) := by dsimp only [d]; exact_mod_cast min_le_right X.card Y.card
      simpa only [sq, n] using mul_le_mul hx hy hd (Nat.cast_nonneg _)
    have hdm : d * m ≤ n := by
      rw [← sq_le_sq₀ (mul_nonneg hd hm) hn, mul_pow]
      simpa only [sq] using mul_le_mul hd₂ (le_of_not_ge hsmall) (sq_nonneg m) hn
    have hpow : m * d ≤ (n * m) ^ (2 / 3 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Real.rpow_nonneg hnm _)
      rw [pow_two_thirds_cube hnm, mul_pow, mul_pow]
      calc
        m ^ 3 * d ^ 3 = (d ^ 2 * (d * m)) * m ^ 2 := by ring
        _ ≤ n ^ 2 * m ^ 2 := by
          rw [sq n]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hd₂ hdm (mul_nonneg hd hm) hn) (sq_nonneg m)
        _ = _ := by ring
    calc
      _ ≤ m * d := by
        dsimp [m, d]
        exact_mod_cast gridIncidences_le X Y L hL
      _ ≤ (n * m) ^ (2 / 3 : ℝ) := hpow
      _ ≤ _ := le_mul_of_one_le_left (add_nonneg (Real.rpow_nonneg hnm _) hm)
        (le_max_left _ _) |>.trans' (le_add_of_nonneg_right hm)

private noncomputable def differencePairs (A B : Finset ℝ) (d : ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ B).filter fun p => p.1 - p.2 = d

private lemma differencePairs_card_le (A B : Finset ℝ) (d : ℝ) :
    (differencePairs A B d).card ≤ A.card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp q hq he
    exact Prod.ext he (by
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      change p.1 - p.2 = d at hp'
      change q.1 - q.2 = d at hq'
      change p.1 = q.1 at he
      linarith)

private lemma differencePairs_card_pos {A B : Finset ℝ} {d : ℝ} (hd : d ∈ A - B) :
    0 < (differencePairs A B d).card := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
  exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩

private noncomputable def productFactors (U V : Finset ℝ) (a : ℝ) : Finset ℝ :=
  U.filter fun u => a / u ∈ V

private lemma productFactors_sum_le {C : ℝ} (hC : 0 < C)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (A B D U V : Finset ℝ) (hD : D ⊆ A - B)
    (hU : ∀ u ∈ U, u ≠ 0) (hUV : U.card ≤ V.card) (hAV : A.card ≤ V.card) :
    (∑ e ∈ ((A ×ˢ B).filter fun e => e.1 - e.2 ∈ D),
        ((productFactors U V e.1).card : ℝ)) ≤
      2 * C * (((V.card : ℝ) * B.card * (U.card * (D.card : ℝ))) ^ (2 / 3 : ℝ)) := by
  classical
  let E := (A ×ˢ B).filter fun p => p.1 - p.2 ∈ D
  let F := (E ×ˢ U).filter fun p => p.1.1 / p.2 ∈ V
  let L := U ×ˢ (-D)
  have hF : F.card = ∑ p ∈ E, (productFactors U V p.1).card := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun p _ => (card_filter _ _).symm
  have hmap : F.card ≤ (gridIncidences V B L).card := by
    let f (p : (ℝ × ℝ) × ℝ) := ((p.1.1 / p.2, p.1.2), (p.2, -(p.1.1 - p.1.2)))
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp, hv⟩ := mem_filter.mp hp
      obtain ⟨hp, hu⟩ := mem_product.mp hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      obtain ⟨_, hb⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hv, hb⟩,
        mem_product.mpr ⟨hu, neg_mem_neg hd⟩⟩, ?_⟩
      change p.1.2 = p.2 * (p.1.1 / p.2) + -(p.1.1 - p.1.2)
      rw [mul_comm p.2, div_mul_cancel₀ _ (hU _ hu)]
      ring
    · intro p _ q _ he
      obtain ⟨hp, hq⟩ := Prod.mk.inj he
      obtain ⟨_, hbp⟩ := Prod.mk.inj hp
      obtain ⟨hu, hd⟩ := Prod.mk.inj hq
      change p.1.2 = q.1.2 at hbp
      change -(p.1.1 - p.1.2) = -(q.1.1 - q.1.2) at hd
      exact Prod.ext (Prod.ext (by linarith) hbp) hu
  let n : ℝ := (V.card : ℝ) * B.card
  let m : ℝ := (U.card : ℝ) * D.card
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hL : (L.card : ℝ) = m := by simp [L, m]
  have hD' : D.card ≤ A.card * B.card := (card_le_card hD).trans card_sub_le
  have hmn : m ≤ n ^ 2 := by
    dsimp [m, n]
    have hu : (U.card : ℝ) ≤ V.card := by exact_mod_cast hUV
    have hd : (D.card : ℝ) ≤ (V.card : ℝ) * B.card := by
      exact_mod_cast hD'.trans (Nat.mul_le_mul_right _ hAV)
    by_cases hB : B.Nonempty
    · have hb : (1 : ℝ) ≤ B.card := by exact_mod_cast one_le_card.mpr hB
      rw [sq]
      exact mul_le_mul (by simpa using mul_le_mul hu hb (by positivity) (by positivity))
        hd (Nat.cast_nonneg _) (by positivity)
    · have hb := not_nonempty_iff_eq_empty.mp hB
      simp_all
  have hm_pow : m ≤ (n * m) ^ (2 / 3 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide)
      (Real.rpow_nonneg (mul_nonneg hn hm) _)
    rw [pow_two_thirds_cube (mul_nonneg hn hm), mul_pow n m, pow_succ m 2]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmn (sq_nonneg m)
  calc
    _ = (F.card : ℝ) := by rw [hF, Nat.cast_sum]
    _ ≤ ((gridIncidences V B L).card : ℝ) := by exact_mod_cast hmap
    _ ≤ C * ((n * m) ^ (2 / 3 : ℝ) + m) := by
      rw [← hL]
      exact hgrid V B L fun l hl => hU _ (mem_product.mp hl).1
    _ ≤ 2 * C * ((n * m) ^ (2 / 3 : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hm_pow hC.le]

private lemma richProduct_difference_count {C T : ℝ} (hC : 0 < C)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (A B D U V : Finset ℝ) (hD : D ⊆ A - B)
    (hU : ∀ u ∈ U, u ≠ 0) (hUV : U.card ≤ V.card) (hAV : A.card ≤ V.card)
    (hT : ∀ a ∈ A, T ≤ ((productFactors U V a).card : ℝ)) :
    T * ∑ d ∈ D, ((differencePairs A B d).card : ℝ) ≤
      2 * C * (((V.card : ℝ) * B.card * (U.card * (D.card : ℝ))) ^ (2 / 3 : ℝ)) := by
  classical
  let E := (A ×ˢ B).filter fun p => p.1 - p.2 ∈ D
  have hE : E.card = ∑ d ∈ D, (differencePairs A B d).card := by
    unfold E differencePairs
    exact (sum_card_fiberwise_eq_card_filter _ _ _).symm
  rw [← Nat.cast_sum, ← hE]
  calc
    _ = ∑ _p ∈ E, T := by simp [mul_comm]
    _ ≤ ∑ p ∈ E, ((productFactors U V p.1).card : ℝ) :=
      sum_le_sum fun p hp => hT _ (mem_product.mp (mem_filter.mp hp).1).1
    _ ≤ _ := productFactors_sum_le hC hgrid A B D U V hD hU hUV hAV

private noncomputable def differenceEnergy (A B : Finset ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ A - B, ((differencePairs A B d).card : ℝ) ^ k

private lemma cubic_energy_of_difference_count {C T : ℝ} (hC : 0 < C) (hTpos : 0 < T)
    (A B U V : Finset ℝ) (hcount : ∀ D ⊆ A - B,
      T * ∑ d ∈ D, ((differencePairs A B d).card : ℝ) ≤
        2 * C * (((V.card : ℝ) * B.card * (U.card * (D.card : ℝ))) ^ (2 / 3 : ℝ))) :
    differenceEnergy A B 3 * T ^ 3 ≤
      8 * (2 * C) ^ 3 * (Nat.log 2 A.card + 1 : ℝ) *
        ((V.card : ℝ) * B.card * U.card) ^ 2 := by
  classical
  let level d := Nat.log 2 (differencePairs A B d).card
  let I := range (Nat.log 2 A.card + 1)
  have hmaps (d) (_ : d ∈ A - B) : level d ∈ I :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (differencePairs_card_le A B d)))
  unfold differenceEnergy
  rw [← sum_fiberwise_of_maps_to hmaps, sum_mul]
  let Q : ℝ := (V.card : ℝ) * B.card * U.card
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  calc
    _ ≤ ∑ _i ∈ I, 8 * (2 * C) ^ 3 * Q ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      let D := (A - B).filter fun d => level d = i
      let k : ℝ := (2 : ℕ) ^ i
      let N : ℝ := D.card
      have hk : 0 ≤ k := by dsimp [k]; positivity
      have hN : 0 ≤ N := by dsimp [N]; positivity
      have hsize (d) (hd : d ∈ D) :
          k ≤ ((differencePairs A B d).card : ℝ) ∧
            ((differencePairs A B d).card : ℝ) ≤ 2 * k := by
        obtain ⟨hd, hi⟩ := mem_filter.mp hd
        have hp := differencePairs_card_pos hd
        dsimp [k]
        rw [← hi]
        constructor
        · exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
        · exact_mod_cast (by
            simpa only [level, pow_succ, mul_comm] using
              (Nat.lt_pow_succ_log_self (b := 2) (by decide) (differencePairs A B d).card).le)
      have hlow : k * N ≤ ∑ d ∈ D, ((differencePairs A B d).card : ℝ) := by
        calc
          _ = ∑ _d ∈ D, k := by simp [N, mul_comm]
          _ ≤ _ := sum_le_sum fun d hd => (hsize d hd).1
      have hinc := hcount D (filter_subset _ _)
      have hcount : T * (k * N) ≤ 2 * C * ((Q * N) ^ (2 / 3 : ℝ)) := by
        exact (mul_le_mul_of_nonneg_left hlow hTpos.le).trans (by
          simpa only [Q, N, mul_assoc] using hinc)
      have hmain : N * (k * T) ^ 3 ≤ (2 * C) ^ 3 * Q ^ 2 := by
        rcases hN.eq_or_lt with hzero | hlarge
        · rw [← hzero, zero_mul]
          positivity
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hlarge)).mp
        calc
          _ = (T * (k * N)) ^ 3 := by ring
          _ ≤ (2 * C * ((Q * N) ^ (2 / 3 : ℝ))) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hcount _
          _ = _ := by
            rw [mul_pow, pow_two_thirds_cube (mul_nonneg hQ hN), mul_pow]
            ring
      calc
        (∑ d ∈ D, ((differencePairs A B d).card : ℝ) ^ 3) * T ^ 3
            ≤ (∑ _d ∈ D, (2 * k) ^ 3) * T ^ 3 := by
              gcongr with d hd
              exact (hsize d hd).2
        _ = 8 * (N * (k * T) ^ 3) := by simp only [sum_const, nsmul_eq_mul, N]; ring
        _ ≤ _ := by linarith
    _ = _ := by simp only [sum_const, nsmul_eq_mul, I, card_range, Nat.cast_add, Nat.cast_one]; ring

private lemma richProduct_cubic_energy {C T : ℝ} (hC : 0 < C) (hTpos : 0 < T)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (A B U V : Finset ℝ) (hU : ∀ u ∈ U, u ≠ 0) (hUV : U.card ≤ V.card)
    (hAV : A.card ≤ V.card) (hT : ∀ a ∈ A, T ≤ ((productFactors U V a).card : ℝ)) :
    differenceEnergy A B 3 * T ^ 3 ≤
      8 * (2 * C) ^ 3 * (Nat.log 2 A.card + 1 : ℝ) *
        ((V.card : ℝ) * B.card * U.card) ^ 2 := by
  exact cubic_energy_of_difference_count hC hTpos A B U V fun D hD =>
    richProduct_difference_count hC hgrid A B D U V hD hU hUV hAV hT

private lemma dyadic_pigeonhole {α : Type*} (S : Finset α) (r : α → ℕ) (n j : ℕ)
    (hr : ∀ a ∈ S, 0 < r a ∧ r a ≤ n) :
    ∃ k : ℕ, 0 < k ∧
      ∃ D ⊆ S, (∀ a ∈ D, k ≤ r a ∧ r a ≤ 2 * k) ∧
        (∑ a ∈ S, (r a : ℝ) ^ j) ≤ 2 ^ j * (Nat.log 2 n + 1 : ℝ) * D.card * (k : ℝ) ^ j := by
  classical
  let I := range (Nat.log 2 n + 1)
  let level a := Nat.log 2 (r a)
  let bucket i := S.filter fun a => level a = i
  let energy i := ∑ a ∈ bucket i, (r a : ℝ) ^ j
  have hi : I.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨i, _, hmax⟩ := exists_max_image I energy hi
  have hmaps (a) (ha : a ∈ S) : level a ∈ I :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hr _ ha).2))
  let k := (2 : ℕ) ^ i
  have hb (a) (ha : a ∈ bucket i) : k ≤ r a ∧ r a ≤ 2 * k := by
    obtain ⟨hs, he⟩ := mem_filter.mp ha
    dsimp [k]
    rw [← he]
    refine ⟨Nat.pow_log_le_self 2 (hr _ hs).1.ne', ?_⟩
    simpa only [level, pow_succ, mul_comm] using
      (Nat.lt_pow_succ_log_self (b := 2) (by decide) (r a)).le
  refine ⟨k, by dsimp [k]; positivity, bucket i, filter_subset _ _, hb, ?_⟩
  have henergy : energy i ≤ (bucket i).card * (2 * (k : ℝ)) ^ j := by
    calc
      _ ≤ ∑ _a ∈ bucket i, (2 * (k : ℝ)) ^ j := by
        refine sum_le_sum fun a ha => pow_le_pow_left₀ (by positivity) ?_ _
        exact_mod_cast (hb _ ha).2
      _ = _ := by simp
  calc
    (∑ a ∈ S, (r a : ℝ) ^ j) = ∑ i ∈ I, energy i := by
      rw [← sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ _j ∈ I, energy i := sum_le_sum fun _ hj => hmax _ hj
    _ ≤ ∑ _i ∈ I, (bucket i).card * (2 * (k : ℝ)) ^ j := sum_le_sum fun _ _ => henergy
    _ = _ := by simp [I, mul_pow]; ring

private lemma count_equal_values {α β γ : Type*} [DecidableEq γ]
    (S : Finset α) (R : Finset β) (D : Finset γ) (f : α → γ) (g : β → γ)
    (hf : ∀ a ∈ S, f a ∈ D) :
    ((S ×ˢ R).filter fun p => f p.1 = g p.2).card =
      ∑ d ∈ D, (S.filter fun a => f a = d).card * (R.filter fun b => g b = d).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p : α × β => f p.1) (t := D)]
  · apply sum_congr rfl
    intro d _
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_product]
    aesop
  · intro p hp
    exact hf _ (mem_product.mp (mem_filter.mp hp).1).1

private lemma card_sq_le_card_mul_equal_values {α β : Type*} [DecidableEq β]
    (S : Finset α) (D : Finset β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ D) :
    S.card ^ 2 ≤ D.card * ((S ×ˢ S).filter fun p => f p.1 = f p.2).card := by
  rw [count_equal_values S S D f f hf]
  have h := sum_mul_sq_le_sq_mul_sq (R := ℕ) D (fun _ => 1)
    (fun d => (S.filter fun a => f a = d).card)
  simpa only [sq, one_mul, mul_one, sum_const, nsmul_eq_mul, Nat.cast_id,
    ← card_eq_sum_card_fiberwise hf] using h

private lemma differenceEnergy_two (A B : Finset ℝ) :
    differenceEnergy A B 2 = (A.addEnergy B : ℝ) := by
  classical
  have hf (p : ℝ × ℝ) (hp : p ∈ A ×ˢ B) : p.1 - p.2 ∈ A - B :=
    sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2
  have heq := count_equal_values (A ×ˢ B) (A ×ˢ B) (A - B)
    (fun p => p.1 - p.2) (fun p => p.1 - p.2) hf
  have hcard : ((A ×ˢ B) ×ˢ A ×ˢ B).filter
      (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2) =
      ((A ×ˢ B) ×ˢ A ×ˢ B).filter (fun p => p.1.1 + p.2.2 = p.2.1 + p.1.2) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have h := card_equiv (Equiv.prodProdProdComm ℝ ℝ ℝ ℝ) (s :=
    ((A ×ˢ A) ×ˢ B ×ˢ B).filter (fun p => p.1.1 + p.2.2 = p.1.2 + p.2.1))
      (t := ((A ×ˢ B) ×ˢ A ×ˢ B).filter (fun p => p.1.1 + p.2.2 = p.2.1 + p.1.2))
      (by simp [and_and_and_comm])
  have hswap : (((A ×ˢ A) ×ˢ B ×ˢ B).filter
      (fun p => p.1.1 + p.2.2 = p.1.2 + p.2.1)).card = A.addEnergy B :=
    card_equiv (.prodCongr (.refl _) (.prodComm _ _)) (by simp [and_comm])
  rw [← hcard, heq, hswap] at h
  rw [h, Nat.cast_sum]
  simp only [differenceEnergy, differencePairs, Nat.cast_mul, sq]

private lemma differenceEnergy_mono {A B A' B' : Finset ℝ} (hA : A ⊆ A') (hB : B ⊆ B')
    (k : ℕ) : differenceEnergy A B k ≤ differenceEnergy A' B' k := by
  have hs : A - B ⊆ A' - B' := sub_subset_sub hA hB
  unfold differenceEnergy
  refine (sum_le_sum (g := fun d => ((differencePairs A' B' d).card : ℝ) ^ k)
    (fun d _ => ?_)).trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  gcongr
  exact filter_subset_filter _ (product_subset_product hA hB)

private lemma sum_differencePairs (A B : Finset ℝ) :
    (∑ d ∈ A - B, ((differencePairs A B d).card : ℝ)) = A.card * (B.card : ℝ) := by
  classical
  have h := card_eq_sum_card_fiberwise (s := A ×ˢ B) (t := A - B)
    (f := fun p : ℝ × ℝ => p.1 - p.2)
    (fun p hp => sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2)
  unfold differencePairs
  rw [← Nat.cast_sum, ← h]
  simp [card_product]

private noncomputable def sumPairs (A : Finset ℝ) (s : ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter fun p => p.1 + p.2 = s

private noncomputable def popularSums (A : Finset ℝ) : Finset ℝ :=
  (A + A).filter fun s => (A.card : ℝ) ^ 2 / (4 * ((A + A).card : ℝ)) ≤ (sumPairs A s).card

private noncomputable def popularPartners (A P : Finset ℝ) (a : ℝ) : Finset ℝ :=
  A.filter fun b => a + b ∈ P

private noncomputable def popularPart (A : Finset ℝ) : Finset ℝ :=
  A.filter fun a => A.card ≤ 2 * (popularPartners A (popularSums A) a).card

private lemma popularPart_large {A : Finset ℝ} (hA : A.Nonempty) :
    A.card ≤ 2 * (popularPart A).card := by
  classical
  let P := popularSums A
  let S := A + A
  let R := popularPart A
  let N := (A ×ˢ A).filter fun p => p.1 + p.2 ∉ P
  let low := S \ P
  have hN : N.card = ∑ s ∈ low, (sumPairs A s).card := by
    rw [card_eq_sum_card_fiberwise (f := fun p : ℝ × ℝ => p.1 + p.2) (t := low)]
    · refine sum_congr rfl fun s hs => congrArg card ?_
      ext p
      simp only [N, sumPairs, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸
        (mem_sdiff.mp hs).2⟩, h.2⟩⟩
    · intro p hp
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2, h⟩
  have hs : 0 < (S.card : ℝ) := by
    obtain ⟨x, hx⟩ := hA
    exact_mod_cast card_pos.mpr ⟨x + x, add_mem_add hx hx⟩
  have hupper : (N.card : ℝ) ≤ (A.card : ℝ) ^ 2 / 4 := by
    rw [hN, Nat.cast_sum]
    calc
      _ ≤ ∑ _s ∈ low, (A.card : ℝ) ^ 2 / (4 * S.card) := by
        refine sum_le_sum fun s hs => le_of_not_ge ?_
        intro h
        exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1, h⟩)
      _ ≤ S.card * ((A.card : ℝ) ^ 2 / (4 * S.card)) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sdiff_subset : low ⊆ S)))
          (by positivity)
      _ = _ := by field_simp
  have hlower : (A \ R).card * A.card ≤ 2 * N.card := by
    rw [card_filter, sum_product, mul_sum]
    have hb (a : ℝ) : (A.filter fun b => a + b ∉ P).card =
        ∑ b ∈ A, if a + b ∉ P then 1 else 0 := card_filter _ _
    simp_rw [← hb]
    calc
      _ = ∑ _a ∈ A \ R, A.card := by simp
      _ ≤ ∑ a ∈ A \ R, 2 * (A.filter fun b => a + b ∉ P).card := by
        refine sum_le_sum fun a ha => ?_
        have hac := card_filter_add_card_filter_not (s := A) (p := fun b => a + b ∈ P)
        have hnr : ¬ A.card ≤ 2 * (popularPartners A P a).card := fun h =>
          (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
        change ¬ A.card ≤ 2 * (A.filter fun b => a + b ∈ P).card at hnr
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hdiff : (A \ R).card + R.card = A.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hl : ((A \ R).card : ℝ) * A.card ≤ 2 * N.card := by exact_mod_cast hlower
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hhalf : 2 * ((A \ R).card : ℝ) ≤ A.card := by
    apply (mul_le_mul_iff_left₀ ha).mp
    nlinarith only [hl, hupper]
  have hh : 2 * (A \ R).card ≤ A.card := by exact_mod_cast hhalf
  change A.card ≤ 2 * R.card
  omega

private lemma count_triples_equal {α β : Type*} [DecidableEq β]
    (S : Finset α) (D : Finset β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ D) :
    ((S ×ˢ S ×ˢ S).filter fun p => f p.1 = f p.2.1 ∧ f p.1 = f p.2.2).card =
      ∑ d ∈ D, (S.filter fun a => f a = d).card ^ 3 := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α × α => f p.1) (t := D)]
  · refine sum_congr rfl fun d _ => ?_
    rw [show (S.filter fun a => f a = d).card ^ 3 =
        (S.filter fun a => f a = d).card * ((S.filter fun a => f a = d).card *
          (S.filter fun a => f a = d).card) by ring, ← card_product, ← card_product]
    apply congrArg card
    ext p
    simp only [mem_filter, mem_product]
    aesop
  · intro p hp
    exact hf _ (mem_product.mp (mem_filter.mp hp).1).1

private lemma differenceTriple_count (A : Finset ℝ) :
    (((((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
        p.1.1 - p.1.2 = p.2.1.1 - p.2.1.2 ∧
        p.1.1 - p.1.2 = p.2.2.1 - p.2.2.2).card : ℕ) : ℝ) =
      differenceEnergy A A 3 := by
  classical
  rw [count_triples_equal (A ×ˢ A) (D := A - A) (f := fun p => p.1 - p.2)
    (fun p hp => sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2)]
  simp [differenceEnergy, differencePairs]

private lemma popularDifference_lower (A R D : Finset ℝ) (hR : R ⊆ popularPart A) :
    (A.card : ℝ) ^ 2 * (∑ d ∈ D, ((differencePairs R R d).card : ℝ)) ^ 2 ≤
      4 * differenceEnergy A A 3 *
        (((D ×ˢ (A + A)).filter fun p => p.2 + p.1 ∈ popularSums A).card : ℝ) := by
  classical
  let U := (R ×ˢ R).filter fun p => p.1 - p.2 ∈ D
  let F := (U ×ˢ A).filter fun p => p.1.1 + p.2 ∈ popularSums A
  let E := (D ×ˢ (A + A)).filter fun p => p.2 + p.1 ∈ popularSums A
  let f (p : (ℝ × ℝ) × ℝ) := (p.1.1 - p.1.2, p.1.2 + p.2)
  have hU : U.card = ∑ d ∈ D, (differencePairs R R d).card := by
    unfold U differencePairs
    exact (sum_card_fiberwise_eq_card_filter _ _ _).symm
  have hF : A.card * U.card ≤ 2 * F.card := by
    conv_rhs => rw [card_filter, sum_product, mul_sum]
    calc
      _ = ∑ _p ∈ U, A.card := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun p hp => ?_
        rw [← card_filter]
        exact (mem_filter.mp (hR (mem_product.mp (mem_filter.mp hp).1).1)).2
  have hmem (p) (hp : p ∈ F) :
      p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A ∧ p.1.1 - p.1.2 ∈ D ∧
        p.1.1 + p.2 ∈ popularSums A := by
    have h : ((p.1.1 ∈ R ∧ p.1.2 ∈ R) ∧ p.1.1 - p.1.2 ∈ D) ∧
        p.2 ∈ A := by
      simpa only [U, mem_filter, mem_product] using (mem_filter.mp hp).1
    have hsub : R ⊆ A := hR.trans (filter_subset _ _)
    exact ⟨hsub h.1.1.1, hsub h.1.1.2, h.2, h.1.2, (mem_filter.mp hp).2⟩
  have hmap (p) (hp : p ∈ F) : f p ∈ E := by
    obtain ⟨_, h₂, h₃, hd, hP⟩ := hmem p hp
    apply mem_filter.mpr ⟨mem_product.mpr ⟨hd, add_mem_add h₂ h₃⟩, ?_⟩
    change (p.1.2 + p.2) + (p.1.1 - p.1.2) ∈ popularSums A
    rw [show (p.1.2 + p.2) + (p.1.1 - p.1.2) = p.1.1 + p.2 by ring]
    exact hP
  have hQ : (((F ×ˢ F).filter fun p => f p.1 = f p.2).card : ℝ) ≤
      differenceEnergy A A 3 := by
    rw [← differenceTriple_count]
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn
      (fun p => ((p.1.1.1, p.2.1.1), (p.1.1.2, p.2.1.2), (p.2.2, p.1.2))) ?_ ?_
    · intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨hp, hq⟩ := mem_product.mp hp
      obtain ⟨h₁, h₂, h₃, _, _⟩ := hmem p.1 hp
      obtain ⟨h₄, h₅, h₆, _, _⟩ := hmem p.2 hq
      obtain ⟨hd, hb⟩ := Prod.mk.inj he
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨h₁, h₄⟩, mem_product.mpr
          ⟨mem_product.mpr ⟨h₂, h₅⟩, mem_product.mpr ⟨h₆, h₃⟩⟩⟩, ?_⟩
      change p.1.1.1 - p.1.1.2 = p.2.1.1 - p.2.1.2 at hd
      change p.1.1.2 + p.1.2 = p.2.1.2 + p.2.2 at hb
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨⟨d, e⟩, f⟩⟩ _
        ⟨⟨⟨a', b'⟩, c'⟩, ⟨⟨d', e'⟩, f'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have hF' : (A.card : ℝ) * U.card ≤ 2 * F.card := by exact_mod_cast hF
  have hcs : (F.card : ℝ) ^ 2 ≤ E.card * differenceEnergy A A 3 := by
    refine (show (F.card : ℝ) ^ 2 ≤
      E.card * (((F ×ˢ F).filter fun p => f p.1 = f p.2).card : ℝ) by
        exact_mod_cast card_sq_le_card_mul_equal_values F E f hmap).trans ?_
    gcongr
  rw [← Nat.cast_sum, ← hU]
  change _ ≤ 4 * differenceEnergy A A 3 * (E.card : ℝ)
  nlinarith only [pow_le_pow_left₀ (by positivity) hF' 2, hcs]

private lemma sum_mul_sixth_le {α : Type*} (S : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ S, 0 ≤ f a) (hg : ∀ a ∈ S, 0 ≤ g a) :
    (∑ a ∈ S, f a * g a) ^ 6 ≤
      (∑ a ∈ S, f a) ^ 3 * (∑ a ∈ S, f a ^ 3) * (∑ a ∈ S, g a ^ 3) ^ 2 := by
  let X := ∑ a ∈ S, f a * g a ^ 2
  let Y := ∑ a ∈ S, f a ^ 2 * g a
  let F := ∑ a ∈ S, f a ^ 3
  let G := ∑ a ∈ S, g a ^ 3
  have hX : 0 ≤ X := sum_nonneg fun a ha => mul_nonneg (hf a ha) (sq_nonneg _)
  have hY : 0 ≤ Y := sum_nonneg fun a ha => mul_nonneg (sq_nonneg _) (hg a ha)
  have hF : 0 ≤ F := sum_nonneg fun a ha => pow_nonneg (hf a ha) _
  have hG : 0 ≤ G := sum_nonneg fun a ha => pow_nonneg (hg a ha) _
  have h₁ : (∑ a ∈ S, f a * g a) ^ 2 ≤ (∑ a ∈ S, f a) * X := by
    have h := sum_mul_sq_le_sq_mul_sq S (fun a => Real.sqrt (f a))
      (fun a => Real.sqrt (f a) * g a)
    have hab (a) (ha : a ∈ S) :
        Real.sqrt (f a) * (Real.sqrt (f a) * g a) = f a * g a := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (hf a ha)]
    have hright (a) (ha : a ∈ S) : (Real.sqrt (f a) * g a) ^ 2 = f a * g a ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hf a ha)]
    rw [sum_congr rfl hab, sum_congr rfl (fun a ha => Real.sq_sqrt (hf a ha)),
      sum_congr rfl hright] at h
    exact h
  have haux (u v : α → ℝ) (hv : ∀ a ∈ S, 0 ≤ v a) :
      (∑ a ∈ S, u a * v a ^ 2) ^ 2 ≤
        (∑ a ∈ S, u a ^ 2 * v a) * (∑ a ∈ S, v a ^ 3) := by
    have h := sum_mul_sq_le_sq_mul_sq S (fun a => u a * Real.sqrt (v a))
      (fun a => v a * Real.sqrt (v a))
    have hab (a) (ha : a ∈ S) : u a * Real.sqrt (v a) * (v a * Real.sqrt (v a)) =
        u a * v a ^ 2 := by
      rw [show u a * Real.sqrt (v a) * (v a * Real.sqrt (v a)) =
        u a * v a * (Real.sqrt (v a)) ^ 2 by ring, Real.sq_sqrt (hv a ha)]
      ring
    have hleft (a) (ha : a ∈ S) : (u a * Real.sqrt (v a)) ^ 2 = u a ^ 2 * v a := by
      rw [mul_pow, Real.sq_sqrt (hv a ha)]
    have hright (a) (ha : a ∈ S) : (v a * Real.sqrt (v a)) ^ 2 = v a ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (hv a ha), ← pow_succ]
    rwa [sum_congr rfl hab, sum_congr rfl hleft, sum_congr rfl hright] at h
  have h₂ : X ^ 2 ≤ Y * G := haux f g hg
  have h₃ : Y ^ 2 ≤ X * F := by
    simpa only [X, Y, F, mul_comm] using haux g f hf
  have h₄ : X ^ 3 ≤ F * G ^ 2 := by
    rcases hX.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_pow (by decide : 3 ≠ 0)]
      exact mul_nonneg hF (sq_nonneg _)
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      X ^ 3 * X = (X ^ 2) ^ 2 := by ring
      _ ≤ (Y * G) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₂ _
      _ ≤ (X * F) * G ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
      _ = _ := by ring
  calc
    _ = ((∑ a ∈ S, f a * g a) ^ 2) ^ 3 := by ring
    _ ≤ ((∑ a ∈ S, f a) * X) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h₄ (pow_nonneg (sum_nonneg hf) _)

private lemma differenceEnergy_comm (A B : Finset ℝ) (k : ℕ) :
    differenceEnergy A B k = differenceEnergy B A k := by
  classical
  have hneg (a : ℝ) (ha : a ∈ A - B) : -a ∈ B - A := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp ha
    simpa only [neg_sub] using sub_mem_sub hy hx
  apply sum_bij (fun d _ => -d) hneg
  · intro a _ b _ he
    exact neg_injective he
  · intro b hb
    obtain ⟨y, hy, x, hx, rfl⟩ := mem_sub.mp hb
    exact ⟨x - y, sub_mem_sub hx hy, neg_sub _ _⟩
  · intro a _
    have hrep : (differencePairs A B a).card = (differencePairs B A (-a)).card := by
      refine card_equiv (Equiv.prodComm ℝ ℝ) ?_
      intro p
      simp only [differencePairs, mem_filter, mem_product, Equiv.prodComm_apply,
        Prod.fst_swap, Prod.snd_swap]
      exact ⟨fun ⟨⟨h₁, h₂⟩, he⟩ => ⟨⟨h₂, h₁⟩, by linarith⟩,
        fun ⟨⟨h₂, h₁⟩, he⟩ => ⟨⟨h₁, h₂⟩, by linarith⟩⟩
    rw [hrep]

private lemma popularDifference_upper (A D : Finset ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hcubic : ∀ B : Finset ℝ, differenceEnergy A B 3 ≤ d * (B.card : ℝ) ^ 2) :
    let E := (D ×ˢ (A + A)).filter fun p => p.2 + p.1 ∈ popularSums A
    ((A.card : ℝ) ^ 2 / (4 * ((A + A).card : ℝ)) * E.card) ^ 6 ≤
      d ^ 3 * (A.card : ℝ) ^ 3 * (D.card : ℝ) ^ 5 * ((A + A).card : ℝ) ^ 4 := by
  classical
  dsimp only
  let S := A + A
  let E := (D ×ˢ S).filter fun p => p.2 + p.1 ∈ popularSums A
  let F := (E ×ˢ (A ×ˢ A)).filter fun p => p.2.1 + p.2.2 = p.1.2 + p.1.1
  let q := (A.card : ℝ) ^ 2 / (4 * (S.card : ℝ))
  change (q * E.card) ^ 6 ≤ _
  have hF : (F.card : ℝ) = ∑ p ∈ E, ((sumPairs A (p.2 + p.1)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [card_filter, sum_product]
    exact sum_congr rfl fun _ _ => (card_filter _ _).symm
  have hlow : q * E.card ≤ F.card := by
    rw [hF]
    calc
      _ = ∑ _p ∈ E, q := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun p hp => (mem_filter.mp (mem_filter.mp hp).2).2
  let U := ((A ×ˢ D) ×ˢ S ×ˢ A).filter fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2
  have hmap : F.card ≤ U.card := by
    let f (p : (ℝ × ℝ) × (ℝ × ℝ)) := ((p.2.1, p.1.1), (p.1.2, p.2.2))
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨hp, ha⟩ := mem_product.mp hp
      obtain ⟨hp₁, hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨hp₃, hp₄⟩ := mem_product.mp ha
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp₃, hp₁⟩,
        mem_product.mpr ⟨hp₂, hp₄⟩⟩, ?_⟩
      change p.2.1 - p.1.1 = p.1.2 - p.2.2
      linarith
    · rintro ⟨⟨a, b⟩, c, e⟩ _ ⟨⟨a', b'⟩, c', e'⟩ _ h
      simp only [f, Prod.mk.injEq] at h ⊢
      tauto
  let r (t : ℝ) : ℝ := (differencePairs A D t).card
  let s (t : ℝ) : ℝ := (differencePairs S A t).card
  have hU : (U.card : ℝ) = ∑ t ∈ A - D, r t * s t := by
    have h := count_equal_values (A ×ˢ D) (S ×ˢ A) (A - D)
      (fun p : ℝ × ℝ => p.1 - p.2) (fun p : ℝ × ℝ => p.1 - p.2)
      (fun p hp => sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2)
    simp only [U, h, Nat.cast_sum, Nat.cast_mul, r, s, differencePairs]
  have hr₁ : (∑ t ∈ A - D, r t) = A.card * (D.card : ℝ) := sum_differencePairs A D
  have hr₃ : (∑ t ∈ A - D, r t ^ 3) ≤ d * (D.card : ℝ) ^ 2 := hcubic D
  have hs₃ : (∑ t ∈ A - D, s t ^ 3) ≤ d * (S.card : ℝ) ^ 2 := by
    have h := hcubic S
    rw [differenceEnergy_comm] at h
    change (∑ t ∈ S - A, s t ^ 3) ≤ _ at h
    refine le_trans ?_ h
    calc
      _ = ∑ t ∈ (A - D).filter (fun t => t ∈ S - A), s t ^ 3 := by
        symm
        apply sum_subset (filter_subset _ _)
        intro t ht hnot
        by_contra hn
        apply hnot
        refine mem_filter.mpr ⟨ht, ?_⟩
        have hcard : (differencePairs S A t).card ≠ 0 := by
          intro he
          simp [s, he] at hn
        obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hcard)
        obtain ⟨⟨hp₁, hp₂⟩, he⟩ := by simpa only [differencePairs, mem_filter, mem_product] using hp
        exact mem_sub.mpr ⟨p.1, hp₁, p.2, hp₂, he⟩
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ ht => (mem_filter.mp ht).2)
        (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _)
  have h₀ : 0 ≤ q * (E.card : ℝ) := by dsimp [q]; positivity
  have hcast : (F.card : ℝ) ≤ U.card := by exact_mod_cast hmap
  calc
    _ ≤ (∑ t ∈ A - D, r t * s t) ^ 6 :=
      pow_le_pow_left₀ h₀ (hlow.trans (hcast.trans_eq hU)) _
    _ ≤ (∑ t ∈ A - D, r t) ^ 3 * (∑ t ∈ A - D, r t ^ 3) *
        (∑ t ∈ A - D, s t ^ 3) ^ 2 :=
      sum_mul_sixth_le _ _ _ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    _ ≤ ((A.card : ℝ) * D.card) ^ 3 * (d * (D.card : ℝ) ^ 2) *
        (d * (S.card : ℝ) ^ 2) ^ 2 := by
      rw [hr₁]
      gcongr
      exact sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
    _ = _ := by dsimp [S]; ring

private lemma card_pow_le_of_cubic_energy (A : Finset ℝ) (hA : A.Nonempty)
    {d : ℝ} (hd : 0 ≤ d)
    (hcubic : ∀ B : Finset ℝ, differenceEnergy A B 3 ≤ d * (B.card : ℝ) ^ 2) :
    (A.card : ℝ) ^ 41 ≤ 4 ^ 12 * (64 * (Nat.log 2 A.card + 1 : ℝ)) ^ 9 *
        d ^ 11 * ((A + A).card : ℝ) ^ 19 := by
  classical
  let R := popularPart A
  let n : ℝ := A.card
  let s : ℝ := (A + A).card
  let l : ℝ := Nat.log 2 A.card + 1
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast hA.card_pos
  have hs : 0 < s := by
    obtain ⟨a, ha⟩ := hA
    dsimp only [s]; exact_mod_cast card_pos.mpr ⟨a + a, add_mem_add ha ha⟩
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hRA : R ⊆ A := filter_subset _ _
  have hR : n ≤ 2 * (R.card : ℝ) := by dsimp only [n, R]; exact_mod_cast popularPart_large hA
  obtain ⟨k, hk, D, hDsub, hsize, hD⟩ := dyadic_pigeonhole (R - R)
    (fun z => (differencePairs R R z).card) A.card 2
    (fun z hz => ⟨differencePairs_card_pos hz,
      (differencePairs_card_le _ _ _).trans (card_le_card hRA)⟩)
  let m : ℝ := D.card
  let t : ℝ := k
  let e : ℝ := ((D ×ˢ (A + A)).filter fun p => p.2 + p.1 ∈ popularSums A).card
  have ht : 0 < t := by dsimp only [t]; exact_mod_cast hk
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hpow : n ^ 4 ≤ 64 * s * l * (m * t ^ 2) := by
    have hbase : (R.card : ℝ) ^ 4 ≤ s * differenceEnergy R R 2 := by
      rw [differenceEnergy_two]
      have h₁ : (R.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2 ≤
          ((R + R).card : ℝ) * (R.addEnergy R : ℝ) := by
        exact_mod_cast le_card_add_mul_addEnergy R R
      rw [← pow_add] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [s]
            exact_mod_cast card_le_card (add_subset_add hRA hRA)) (Nat.cast_nonneg _))
    norm_num only [Nat.reducePow, OfNat.ofNat] at hD
    change differenceEnergy R R 2 ≤ 4 * l * m * t ^ 2 at hD
    calc
      _ ≤ (2 * (R.card : ℝ)) ^ 4 := pow_le_pow_left₀ hn.le hR _
      _ = 16 * (R.card : ℝ) ^ 4 := by ring
      _ ≤ 16 * (s * differenceEnergy R R 2) := by gcongr
      _ ≤ 16 * (s * (4 * l * m * t ^ 2)) := by gcongr
      _ = _ := by ring
  have hm : 0 < m := by
    by_contra! hm
    have hm₀ : m = 0 := le_antisymm hm (Nat.cast_nonneg _)
    rw [hm₀, zero_mul, mul_zero] at hpow
    exact (pow_pos hn 4).not_ge hpow
  have hsum : m * t ≤ ∑ z ∈ D, ((differencePairs R R z).card : ℝ) := by
    calc
      _ = ∑ _z ∈ D, t := by simp [m]
      _ ≤ _ := sum_le_sum fun z hz => by dsimp only [t]; exact_mod_cast (hsize z hz).1
  have h₁ : (m * t) ^ 2 ≤ 4 * d * e := by
    apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
    calc
      _ ≤ n ^ 2 * (∑ z ∈ D, ((differencePairs R R z).card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hm.le ht.le) hsum 2) (sq_nonneg n)
      _ ≤ 4 * differenceEnergy A A 3 * e := popularDifference_lower A R D Subset.rfl
      _ ≤ 4 * (d * n ^ 2) * e := by gcongr; exact hcubic A
      _ = _ := by ring
  have h₂ : m * t ^ 3 ≤ d * n ^ 2 := by
    calc
      _ = ∑ _z ∈ D, t ^ 3 := by simp [m]
      _ ≤ ∑ z ∈ D, ((differencePairs R R z).card : ℝ) ^ 3 := by
        refine sum_le_sum fun z hz => pow_le_pow_left₀ ht.le ?_ _
        dsimp [t]
        exact_mod_cast (hsize z hz).1
      _ ≤ differenceEnergy R R 3 :=
        sum_le_sum_of_subset_of_nonneg hDsub (fun _ _ _ => by positivity)
      _ ≤ differenceEnergy A A 3 := differenceEnergy_mono hRA hRA _
      _ ≤ _ := hcubic A
  have h₃ := popularDifference_upper A D hd hcubic
  change (n ^ 2 / (4 * s) * e) ^ 6 ≤ d ^ 3 * n ^ 3 * m ^ 5 * s ^ 4 at h₃
  have h₄ : n ^ 9 * m ^ 7 * t ^ 12 ≤ 4 ^ 12 * d ^ 9 * s ^ 10 := by
    apply (mul_le_mul_iff_right₀ (mul_pos (pow_pos hn 3) (pow_pos hm 5))).mp
    have hh : n ^ 2 * (m * t) ^ 2 ≤ (16 * d * s) * (n ^ 2 / (4 * s) * e) := by
      calc
        _ ≤ n ^ 2 * (4 * d * e) := by gcongr
        _ = _ := by field_simp; ring
    calc
      _ = (n ^ 2 * (m * t) ^ 2) ^ 6 := by ring
      _ ≤ ((16 * d * s) * (n ^ 2 / (4 * s) * e)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) hh _
      _ ≤ (16 * d * s) ^ 6 * (d ^ 3 * n ^ 3 * m ^ 5 * s ^ 4) := by
        rw [mul_pow]
        gcongr
      _ = _ := by ring
  have h₅ : n ^ 5 * (m * t ^ 2) ^ 9 ≤ 4 ^ 12 * d ^ 11 * s ^ 10 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hn 4)).mp
    calc
      _ = (n ^ 9 * m ^ 7 * t ^ 12) * (m * t ^ 3) ^ 2 := by ring
      _ ≤ (4 ^ 12 * d ^ 9 * s ^ 10) * (d * n ^ 2) ^ 2 := by
        exact mul_le_mul h₄ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
          (by positivity)
      _ = _ := by ring
  change n ^ 41 ≤ _
  calc
    _ = n ^ 5 * (n ^ 4) ^ 9 := by ring
    _ ≤ n ^ 5 * (64 * s * l * (m * t ^ 2)) ^ 9 := by gcongr
    _ = (64 * l * s) ^ 9 * (n ^ 5 * (m * t ^ 2) ^ 9) := by ring
    _ ≤ (64 * l * s) ^ 9 * (4 ^ 12 * d ^ 11 * s ^ 10) := by gcongr
    _ = _ := by ring

private lemma card_pow_le_of_cubic_estimate {C T : ℝ} (hC : 0 < C) (hT : 0 < T)
    (A P : Finset ℝ) (hA : A.Nonempty)
    (henergy : ∀ B : Finset ℝ, differenceEnergy A B 3 * T ^ 3 ≤
      8 * (2 * C) ^ 3 * (Nat.log 2 A.card + 1 : ℝ) *
        ((P.card : ℝ) * B.card * P.card) ^ 2) :
    (A.card : ℝ) ^ 41 * T ^ 33 ≤
      4 ^ 12 * 64 ^ 9 * (8 * (2 * C) ^ 3) ^ 11 * (Nat.log 2 A.card + 1 : ℝ) ^ 20 *
        (P.card : ℝ) ^ 44 * ((A + A).card : ℝ) ^ 19 := by
  let c : ℝ := 8 * (2 * C) ^ 3
  let l : ℝ := Nat.log 2 A.card + 1
  let d := c * l * (P.card : ℝ) ^ 4 / T ^ 3
  have h₀ : 0 ≤ d := by dsimp [d, c, l]; positivity
  have h (B : Finset ℝ) : differenceEnergy A B 3 ≤ d * (B.card : ℝ) ^ 2 := by
    have hc := henergy B
    apply (mul_le_mul_iff_left₀ (pow_pos hT 3)).mp
    calc
      _ ≤ c * l * ((P.card : ℝ) * B.card * (P.card : ℝ)) ^ 2 := hc
      _ = _ := by dsimp [d]; field_simp
  have hb := card_pow_le_of_cubic_energy A hA h₀ h
  calc
    _ ≤ (4 ^ 12 * (64 * l) ^ 9 * d ^ 11 * ((A + A).card : ℝ) ^ 19) * T ^ 33 := by
      exact mul_le_mul_of_nonneg_right hb (pow_nonneg hT.le _)
    _ = _ := by dsimp [d, c, l]; field_simp

private lemma card_pow_le_of_rich_ratios {C : ℝ} (hC : 0 < C)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (A P : Finset ℝ) (hA : A.Nonempty) (hAP : A.card ≤ P.card) (hP : 0 ∉ P)
    {T : ℝ} (hT : 0 < T)
    (hrep : ∀ a ∈ A, T ≤ ((productFactors P⁻¹ P a).card : ℝ)) :
    (A.card : ℝ) ^ 41 * T ^ 33 ≤
      4 ^ 12 * 64 ^ 9 * (8 * (2 * C) ^ 3) ^ 11 * (Nat.log 2 A.card + 1 : ℝ) ^ 20 *
        (P.card : ℝ) ^ 44 * ((A + A).card : ℝ) ^ 19 := by
  apply card_pow_le_of_cubic_estimate hC hT A P hA
  intro B
  simpa using richProduct_cubic_energy hC hT hgrid A B P⁻¹ P (by
    intro u hu he
    subst u
    exact hP (by simpa using hu)) (by simp) hAP hrep

/-- There is an absolute `K > 0` with the following property. Let `H` be a nonempty
subset of a finite set `A` of positive reals. If each element of `H` has weight at least
`T > 0` for `A, A * A`, then `|H|^41 T^33` is at most
`K (1 + ⌊log₂ |H|⌋)^20 |A|^33 |A * A|^44 |H + H|^19`. -/
public theorem exists_productWeight_upper_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ A H : Finset ℝ, (∀ x ∈ A, 0 < x) → H ⊆ A → H.Nonempty →
      ∀ T : ℝ, 0 < T → (∀ a ∈ H, T ≤ (productWeight A (A * A) a : ℝ)) →
        (H.card : ℝ) ^ 41 * T ^ 33 ≤ K * (Nat.log 2 H.card + 1 : ℝ) ^ 20 *
          (A.card : ℝ) ^ 33 * ((A * A).card : ℝ) ^ 44 * ((H + H).card : ℝ) ^ 19 := by
  obtain ⟨C, hC, hgrid⟩ := exists_gridIncidence_bound
  refine ⟨4 ^ 12 * 64 ^ 9 * (8 * (2 * C) ^ 3) ^ 11, by positivity, ?_⟩
  intro A H hpos hHA hH T hT hw
  let P := A * A
  obtain ⟨a, ha⟩ := hH
  have hA := hHA ha
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨a, hA⟩
  have hP : ∀ u ∈ P, u ≠ 0 := by
    intro u hu
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hu
    exact (mul_pos (hpos x hx) (hpos y hy)).ne'
  have hHP : H.card ≤ P.card := (card_le_card hHA).trans
    (card_le_card_mul_left_of_injective hA (mul_right_injective₀ (hpos a hA).ne'))
  have hC' := mul_pos hn hC
  have henergy (B : Finset ℝ) := cubic_energy_of_difference_count hC' hT H B P P (by
    intro D hD
    rw [show 2 * ((A.card : ℝ) * C) = A.card * (2 * C) by ring, mul_assoc]
    refine weighted_difference_count A P D B H _ T hw ?_
    intro x hx
    have hxP : ({x} * P⁻¹).card = P.card := by
      exact (card_image₂_singleton_left P⁻¹ (mul_right_injective₀ (hpos x hx).ne')).trans
        (card_inv P)
    have hinc := productFactors_sum_le hC hgrid H B D P ({x} * P⁻¹) hD hP hxP.ge
      (hHP.trans hxP.ge)
    rwa [hxP] at hinc)
  refine (card_pow_le_of_cubic_estimate hC' hT H P ⟨a, ha⟩ henergy).trans_eq ?_
  dsimp only [P]
  ring

private noncomputable def secant (p q : ℝ × ℝ) : ℝ × ℝ :=
  let m := (q.2 - p.2) / (q.1 - p.1)
  (m, p.2 - m * p.1)

private noncomputable def gridLines (W : Finset ℝ) : Finset (ℝ × ℝ) :=
  (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2).image
    fun p => secant p.1 p.2

private noncomputable def linePoints (W : Finset ℝ) (l : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  (W ×ˢ W).filter fun p => p.2 = l.1 * p.1 + l.2

private lemma linePoints_left {W : Finset ℝ} {p q : ℝ × ℝ} (hp : p ∈ W ×ˢ W) :
    p ∈ linePoints W (secant p q) := by
  refine mem_filter.mpr ⟨hp, ?_⟩
  dsimp [secant]
  ring

private lemma linePoints_right {W : Finset ℝ} {p q : ℝ × ℝ} (hq : q ∈ W ×ˢ W)
    (hx : p.1 ≠ q.1) : q ∈ linePoints W (secant p q) := by
  refine mem_filter.mpr ⟨hq, ?_⟩
  dsimp [secant]
  field_simp [sub_ne_zero.mpr hx.symm]
  ring

private lemma linePoints_card_le (W : Finset ℝ) (l : ℝ × ℝ) :
    (linePoints W l).card ≤ W.card := by
  classical
  refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) ?_
  intro p hp q hq he
  exact Prod.ext he (by rw [(mem_filter.mp hp).2, (mem_filter.mp hq).2, he])

private lemma gridLines_slope_ne {W : Finset ℝ} {l : ℝ × ℝ} (hl : l ∈ gridLines W) :
    l.1 ≠ 0 := by
  obtain ⟨⟨p, q⟩, h, rfl⟩ := mem_image.mp hl
  have hh := (mem_filter.mp h).2
  exact div_ne_zero (sub_ne_zero.mpr hh.2.symm) (sub_ne_zero.mpr hh.1.symm)

private lemma gridLines_card_le (W : Finset ℝ) : (gridLines W).card ≤ W.card ^ 4 := by
  unfold gridLines
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  simp only [card_product]
  exact le_of_eq (by ring)

private lemma linePoints_card_sum (W : Finset ℝ) (L : Finset (ℝ × ℝ)) :
    (gridIncidences W W L).card = ∑ l ∈ L, (linePoints W l).card := by
  classical
  rw [gridIncidences, card_filter, sum_product, sum_comm]
  exact sum_congr rfl fun l _ => (card_filter _ _).symm

private lemma cubic_gridLines {C : ℝ} (hC : 0 < C)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (W : Finset ℝ) :
    (∑ l ∈ gridLines W, ((linePoints W l).card : ℝ) ^ 3) ≤
      8 * (2 * C) ^ 3 * (Nat.log 2 W.card + 1 : ℝ) * (W.card : ℝ) ^ 4 := by
  classical
  let I := range (Nat.log 2 W.card + 1)
  let level (l : ℝ × ℝ) := Nat.log 2 (linePoints W l).card
  have hmaps (l) (_ : l ∈ gridLines W) : level l ∈ I :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (linePoints_card_le W l)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _i ∈ I, 8 * (2 * C) ^ 3 * (W.card : ℝ) ^ 4 := by
      refine sum_le_sum fun i _ => ?_
      let L := (gridLines W).filter fun l => level l = i
      let k : ℝ := (2 : ℕ) ^ i
      let m : ℝ := L.card
      let n : ℝ := (W.card : ℝ) ^ 2
      have hk : 0 < k := by dsimp [k]; positivity
      have hm : 0 ≤ m := by dsimp [m]; positivity
      have hn : 0 ≤ n := sq_nonneg _
      have hsize (l) (hl : l ∈ L) :
          k ≤ ((linePoints W l).card : ℝ) ∧ ((linePoints W l).card : ℝ) ≤ 2 * k := by
        obtain ⟨hl, hi⟩ := mem_filter.mp hl
        obtain ⟨⟨p, q⟩, hp, rfl⟩ := mem_image.mp hl
        have hpos := card_pos.mpr ⟨p, linePoints_left (W := W) (q := q)
          (mem_product.mp (mem_filter.mp hp).1).1⟩
        dsimp [k]
        rw [← hi]
        constructor
        · exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
        · exact_mod_cast (by
            simpa only [level, pow_succ, mul_comm] using
              (Nat.lt_pow_succ_log_self (b := 2) (by decide) (linePoints W (secant p q)).card).le)
      have hinc : k * m ≤ C * ((n * m) ^ (2 / 3 : ℝ) + m) := by
        have hi := hgrid W W L fun l hl => gridLines_slope_ne (mem_filter.mp hl).1
        rw [linePoints_card_sum, Nat.cast_sum, ← sq] at hi
        refine le_trans ?_ hi
        calc
          _ = ∑ _l ∈ L, k := by simp [m, mul_comm]
          _ ≤ _ := sum_le_sum fun l hl => (hsize l hl).1
      have hmain : m * k ^ 3 ≤ (2 * C) ^ 3 * n ^ 2 := by
        by_cases hsmall : k ≤ 2 * C
        · have hcard : m ≤ n ^ 2 := by
            dsimp [m, n]
            rw [← pow_mul]
            exact_mod_cast (card_filter_le _ _).trans (gridLines_card_le _)
          simpa only [mul_comm] using
            mul_le_mul hcard (pow_le_pow_left₀ hk.le hsmall 3) (pow_nonneg hk.le _) (sq_nonneg n)
        rcases hm.eq_or_lt with hzero | hpos
        · rw [← hzero, zero_mul]
          positivity
        have hhalf : k * m ≤ 2 * C * (n * m) ^ (2 / 3 : ℝ) := by
          nlinarith only [hinc, mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) hm]
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hpos)).mp
        calc
          _ = (k * m) ^ 3 := by ring
          _ ≤ (2 * C * (n * m) ^ (2 / 3 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (mul_nonneg hk.le hm) hhalf _
          _ = _ := by rw [mul_pow, pow_two_thirds_cube (mul_nonneg hn hm), mul_pow]; ring
      calc
        (∑ l ∈ L, ((linePoints W l).card : ℝ) ^ 3) ≤ ∑ _l ∈ L, (2 * k) ^ 3 :=
          sum_le_sum fun l hl => pow_le_pow_left₀ (Nat.cast_nonneg _) (hsize l hl).2 _
        _ = 8 * (m * k ^ 3) := by simp [m]; ring
        _ ≤ 8 * ((2 * C) ^ 3 * n ^ 2) :=
          mul_le_mul_of_nonneg_left hmain (by norm_num)
        _ = _ := by dsimp [n]; ring
    _ = _ := by simp [I]; ring

private noncomputable def gridEdges (W : Finset ℝ) :
    Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun e => e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2

private noncomputable def slopeEdges (W : Finset ℝ) (t : ℝ) :
    Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (gridEdges W).filter fun e => (secant e.1 e.2).1 = t

private lemma secantEnergy_le (W S : Finset ℝ) :
    (∑ t ∈ S, ((slopeEdges W t).card : ℝ) ^ 2) ≤
      (W.card : ℝ) ^ 2 * ∑ l ∈ gridLines W, ((linePoints W l).card : ℝ) ^ 3 := by
  classical
  let Q := W ×ˢ W
  let L := gridLines W
  let F := gridEdges W
  let slope (e : (ℝ × ℝ) × (ℝ × ℝ)) := (secant e.1 e.2).1
  let E := (F ×ˢ F).filter fun p =>
    p.1.1 = p.2.1 ∧ slope p.1 = slope p.2 ∧ slope p.1 ∈ S
  let G := ((Q ×ˢ Q ×ˢ Q) ×ˢ L).filter fun p =>
    p.1.1 ∈ linePoints W p.2 ∧ p.1.2.1 ∈ linePoints W p.2 ∧
      p.1.2.2 ∈ linePoints W p.2
  have hE : E.card = ∑ t ∈ S,
      (((slopeEdges W t) ×ˢ (slopeEdges W t)).filter fun p => p.1.1 = p.2.1).card := by
    rw [card_eq_sum_card_fiberwise (f := fun p => slope p.1) (t := S)]
    · refine sum_congr rfl fun t ht => congrArg card ?_
      ext p
      simp only [E, slopeEdges, F, slope, mem_filter, mem_product]
      aesop
    · intro p hp
      exact (mem_filter.mp hp).2.2.2
  have hG : G.card = ∑ l ∈ L, (linePoints W l).card ^ 3 := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := L)]
    · refine sum_congr rfl fun l hl => ?_
      have hcard : (((linePoints W l) ×ˢ (linePoints W l) ×ˢ (linePoints W l)) ×ˢ {l}).card =
          (linePoints W l).card ^ 3 := by
        simp [card_product]
        ring
      rw [← hcard]
      congr 1
      ext x
      have hsub (p) (hp : p ∈ linePoints W l) : p ∈ Q := (mem_filter.mp hp).1
      simp only [G, mem_filter, mem_product, mem_singleton]
      constructor
      · rintro ⟨⟨_, h⟩, rfl⟩
        exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨⟨⟨⟨hsub _ h.1, hsub _ h.2.1, hsub _ h.2.2⟩, hl⟩, h⟩, rfl⟩
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).2
  have hmap : E.card ≤ G.card := by
    let f (p : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      ((p.1.1, p.1.2, p.2.2), secant p.1.1 p.1.2)
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨hp, ha, hs, _⟩ := mem_filter.mp hp
      obtain ⟨h₁, h₂⟩ := mem_product.mp hp
      obtain ⟨hp, hx, _⟩ := mem_filter.mp h₁
      obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
      obtain ⟨hp, hy, _⟩ := mem_filter.mp h₂
      obtain ⟨_, hp₃⟩ := mem_product.mp hp
      have hl : secant p.1.1 p.1.2 = secant p.2.1 p.2.2 := by
        change (secant p.1.1 p.1.2).1 = (secant p.2.1 p.2.2).1 at hs
        exact Prod.ext hs (by
          change p.1.1.2 - (secant p.1.1 p.1.2).1 * p.1.1.1 =
            p.2.1.2 - (secant p.2.1 p.2.2).1 * p.2.1.1
          rw [hs, ha])
      have hL : secant p.1.1 p.1.2 ∈ L := mem_image_of_mem _ h₁
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp₁,
        mem_product.mpr ⟨hp₂, hp₃⟩⟩, hL⟩,
        linePoints_left hp₁, linePoints_right hp₂ hx, ?_⟩
      change p.2.2 ∈ linePoints W (secant p.1.1 p.1.2)
      rw [hl]
      exact linePoints_right hp₃ hy
    · intro p hp q hq he
      obtain ⟨hp', _⟩ := Prod.mk.inj he
      obtain ⟨h₁, h₂, h₃⟩ := by simpa only [Prod.mk.injEq, f] using hp'
      have hp'' := (mem_filter.mp hp).2.1
      have hq'' := (mem_filter.mp hq).2.1
      exact Prod.ext (Prod.ext h₁ h₂) (Prod.ext (hp''.symm.trans (h₁.trans hq'')) h₃)
  have hcs (t : ℝ) : ((slopeEdges W t).card : ℝ) ^ 2 ≤ (W.card : ℝ) ^ 2 *
      ((((slopeEdges W t) ×ˢ (slopeEdges W t)).filter fun p => p.1.1 = p.2.1).card : ℝ) := by
    have h := card_sq_le_card_mul_equal_values (slopeEdges W t) Q Prod.fst fun p hp =>
      (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    simp only [Q, card_product, ← sq] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ t ∈ S, (W.card : ℝ) ^ 2 *
        ((((slopeEdges W t) ×ˢ (slopeEdges W t)).filter fun p => p.1.1 = p.2.1).card : ℝ) :=
      sum_le_sum fun t _ => hcs t
    _ = (W.card : ℝ) ^ 2 * E.card := by rw [← mul_sum, ← Nat.cast_sum, ← hE]
    _ ≤ (W.card : ℝ) ^ 2 * G.card := by gcongr
    _ = _ := by simp [hG, L]

private noncomputable def ratioPairs (A : Finset ℝ) (t : ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter fun p => p.1 / p.2 = t

private lemma mulEnergy_eq_ratioPairs (A B : Finset ℝ) (hA : 0 ∉ A) (hB : 0 ∉ B)
    (S : Finset ℝ) (hS : A / A ⊆ S) :
    (A.mulEnergy B : ℝ) =
      ∑ t ∈ S, ((ratioPairs A t).card : ℝ) * (ratioPairs B t).card := by
  classical
  let F := ((A ×ˢ A) ×ˢ B ×ˢ B).filter fun p =>
    p.1.1 / p.1.2 = p.2.1 / p.2.2
  have hF := count_equal_values (A ×ˢ A) (B ×ˢ B) S
    (fun p : ℝ × ℝ => p.1 / p.2) (fun p : ℝ × ℝ => p.1 / p.2)
    (fun p hp => hS (div_mem_div (mem_product.mp hp).1 (mem_product.mp hp).2))
  have hcard : A.mulEnergy B = F.card := by
    refine card_equiv (.prodCongr (.refl _) (.prodComm _ _)) ?_
    rintro ⟨⟨a, b⟩, c, d⟩
    simp only [F, mem_filter, mem_product, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.prodComm_apply, Prod.map_apply, Prod.swap_prod_mk]
    constructor
    · rintro ⟨⟨hab, hc, hd⟩, he⟩
      refine ⟨⟨hab, hd, hc⟩, (div_eq_div_iff (fun h => hA (h ▸ hab.2))
        (fun h => hB (h ▸ hc))).2 ?_⟩
      simpa only [mul_comm d b] using he
    · rintro ⟨⟨hab, hd, hc⟩, he⟩
      refine ⟨⟨hab, hc, hd⟩, ?_⟩
      simpa only [mul_comm d b] using (div_eq_div_iff (fun h => hA (h ▸ hab.2))
        (fun h => hB (h ▸ hc))).1 he
  rw [hcard, hF, Nat.cast_sum]
  simp only [ratioPairs, Nat.cast_mul]

private lemma mixed_mulEnergy_le (A B : Finset ℝ) (hA : 0 ∉ A) (hB : 0 ∉ B) :
    (A.mulEnergy B : ℝ) ^ 2 ≤ (A.mulEnergy A : ℝ) * (B.mulEnergy B : ℝ) := by
  classical
  let S := (A / A) ∪ (B / B)
  have h₁ : A / A ⊆ S := subset_union_left
  have h₂ : B / B ⊆ S := subset_union_right
  rw [mulEnergy_eq_ratioPairs A B hA hB S h₁, mulEnergy_eq_ratioPairs A A hA hA S h₁,
    mulEnergy_eq_ratioPairs B B hB hB S h₂]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq S
    (fun t => ((ratioPairs A t).card : ℝ)) (fun t => ((ratioPairs B t).card : ℝ))

private lemma richDifference_edges (W A : Finset ℝ) (hA : 0 ∉ A)
    {T : ℝ} (hT : 0 ≤ T) (hrep : ∀ a ∈ A, T ≤ ((differencePairs W W a).card : ℝ))
    (t : ℝ) :
    T ^ 2 * ((ratioPairs A t).card : ℝ) ≤ (slopeEdges W t).card := by
  classical
  let R := ratioPairs A t
  let F := R.sigma fun a => differencePairs W W a.1 ×ˢ differencePairs W W a.2
  have hF : (F.card : ℝ) =
      ∑ a ∈ R, ((differencePairs W W a.1).card : ℝ) * (differencePairs W W a.2).card := by
    simp [F, card_sigma, card_product]
  have hlow : T ^ 2 * (R.card : ℝ) ≤ F.card := by
    rw [hF]
    calc
      _ = ∑ _a ∈ R, T ^ 2 := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨ha₁, ha₂⟩ := mem_product.mp (mem_filter.mp ha).1
        rw [sq]
        exact mul_le_mul (hrep _ ha₁) (hrep _ ha₂) hT (Nat.cast_nonneg _)
  have hmap : F.card ≤ (slopeEdges W t).card := by
    let f (p : (a : ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      ((p.2.2.2, p.2.1.2), (p.2.2.1, p.2.1.1))
    have hmem (p) (hp : p ∈ F) :
        p.1 ∈ R ∧ p.2.1 ∈ differencePairs W W p.1.1 ∧
          p.2.2 ∈ differencePairs W W p.1.2 := by
      simpa only [F, mem_sigma, mem_product] using hp
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨hr, ha, hb⟩ := hmem p hp
      obtain ⟨⟨ha₁, ha₂⟩, hda⟩ := by
        simpa only [differencePairs, mem_filter, mem_product] using ha
      obtain ⟨⟨hb₁, hb₂⟩, hdb⟩ := by
        simpa only [differencePairs, mem_filter, mem_product] using hb
      have hr₀ := mem_filter.mp hr
      have hz₁ : p.1.1 ≠ 0 := fun h => hA (h ▸ (mem_product.mp hr₀.1).1)
      have hz₂ : p.1.2 ≠ 0 := fun h => hA (h ▸ (mem_product.mp hr₀.1).2)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hb₂, ha₂⟩,
        mem_product.mpr ⟨hb₁, ha₁⟩⟩, ?_⟩, ?_⟩
      · change p.2.2.2 ≠ p.2.2.1 ∧ p.2.1.2 ≠ p.2.1.1
        exact ⟨(sub_ne_zero.mp (hdb.symm ▸ hz₂)).symm,
          (sub_ne_zero.mp (hda.symm ▸ hz₁)).symm⟩
      · change (p.2.1.1 - p.2.1.2) / (p.2.2.1 - p.2.2.2) = t
        rw [hda, hdb]
        exact hr₀.2
    · intro p hp q hq he
      have hpair : p.2 = q.2 := by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
        exact Prod.ext (Prod.ext (Prod.mk.inj h₂).2 (Prod.mk.inj h₁).2)
          (Prod.ext (Prod.mk.inj h₂).1 (Prod.mk.inj h₁).1)
      have ha := (mem_filter.mp (hmem p hp).2.1).2
      have hb := (mem_filter.mp (hmem p hp).2.2).2
      have ha' := (mem_filter.mp (hmem q hq).2.1).2
      have hb' := (mem_filter.mp (hmem q hq).2.2).2
      change p.2.1.1 - p.2.1.2 = p.1.1 at ha
      change p.2.2.1 - p.2.2.2 = p.1.2 at hb
      change q.2.1.1 - q.2.1.2 = q.1.1 at ha'
      change q.2.2.1 - q.2.2.2 = q.1.2 at hb'
      rw [hpair, ha'] at ha
      rw [hpair, hb'] at hb
      exact Sigma.ext (Prod.ext ha.symm hb.symm) (heq_of_eq hpair)
  exact hlow.trans (Nat.cast_le.mpr hmap)

private lemma richDifference_mulEnergy {C : ℝ} (hC : 0 < C)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (W A : Finset ℝ) (hA : 0 ∉ A)
    {T : ℝ} (hT : 0 ≤ T) (hrep : ∀ a ∈ A, T ≤ ((differencePairs W W a).card : ℝ)) :
    (A.mulEnergy A : ℝ) * T ^ 4 ≤
      8 * (2 * C) ^ 3 * (Nat.log 2 W.card + 1 : ℝ) * (W.card : ℝ) ^ 6 := by
  rw [mulEnergy_eq_ratioPairs A A hA hA (A / A) Subset.rfl, sum_mul]
  calc
    _ ≤ ∑ t ∈ A / A, ((slopeEdges W t).card : ℝ) ^ 2 := by
      refine sum_le_sum fun t _ => ?_
      calc
        _ = (T ^ 2 * ((ratioPairs A t).card : ℝ)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (richDifference_edges W A hA hT hrep t) _
    _ ≤ (W.card : ℝ) ^ 2 * ∑ l ∈ gridLines W, ((linePoints W l).card : ℝ) ^ 3 :=
      secantEnergy_le W (A / A)
    _ ≤ (W.card : ℝ) ^ 2 *
        (8 * (2 * C) ^ 3 * (Nat.log 2 W.card + 1 : ℝ) * (W.card : ℝ) ^ 4) := by
      exact mul_le_mul_of_nonneg_left (cubic_gridLines hC hgrid W) (sq_nonneg _)
    _ = _ := by ring

private noncomputable def slopeAbscissas (A : Finset ℝ) (r : ℝ) : Finset ℝ :=
  (ratioPairs A r).image Prod.snd

private lemma mem_slopeAbscissas {A : Finset ℝ} (hA : 0 ∉ A) {r x : ℝ} :
    x ∈ slopeAbscissas A r ↔ x ∈ A ∧ r * x ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨⟨ha, hb⟩, he⟩ := by simpa only [ratioPairs, mem_filter, mem_product] using hp
    exact ⟨hb, (div_eq_iff (fun h => hA (h ▸ hb))).mp he ▸ ha⟩
  · rintro ⟨hx, hrx⟩
    refine mem_image.mpr ⟨(r * x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hrx, hx⟩, ?_⟩, rfl⟩
    exact (div_eq_iff (fun h => hA (h ▸ hx))).2 rfl

private lemma slopeAbscissas_card {A : Finset ℝ} (hA : 0 ∉ A) (r : ℝ) :
    (slopeAbscissas A r).card = (ratioPairs A r).card := by
  apply card_image_of_injOn
  intro p hp q hq he
  obtain ⟨hp', hp''⟩ := mem_filter.mp hp
  obtain ⟨hq', hq''⟩ := mem_filter.mp hq
  have hp₀ : p.2 ≠ 0 := fun h => hA (h ▸ (mem_product.mp hp').2)
  have hq₀ : q.2 ≠ 0 := fun h => hA (h ▸ (mem_product.mp hq').2)
  refine Prod.ext ?_ he
  rw [(div_eq_iff hp₀).mp hp'', (div_eq_iff hq₀).mp hq'', he]

private lemma richDifference_contact {C : ℝ} (hC : 0 < C)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (A B W : Finset ℝ) (hA : 0 ∉ A) (hB : 0 ∉ B) :
    let Q := ∑ t ∈ B ∩ (W - W), ((differencePairs W W t).card : ℝ)
    (A.card : ℝ) ^ 4 * Q ^ 4 ≤
      128 * (2 * C) ^ 3 * (Nat.log 2 W.card + 1 : ℝ) ^ 5 *
        (W.card : ℝ) ^ 6 * ((A * B).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) := by
  classical
  dsimp only
  let Q := ∑ t ∈ B ∩ (W - W), ((differencePairs W W t).card : ℝ)
  let l : ℝ := Nat.log 2 W.card + 1
  have hl : 0 < l := by dsimp [l]; positivity
  obtain ⟨k, hk, D, hD, hsize, hc⟩ := dyadic_pigeonhole (B ∩ (W - W))
    (fun t => (differencePairs W W t).card) W.card 1
    (fun t ht => ⟨differencePairs_card_pos (mem_inter.mp ht).2, differencePairs_card_le _ _ _⟩)
  let t : ℝ := k
  let x : ℝ := D.card
  have ht : 0 < t := by dsimp only [t]; exact_mod_cast hk
  have hb : D ⊆ B := fun u hu => (mem_inter.mp (hD hu)).1
  have hD₀ : 0 ∉ D := fun h => hB (hb h)
  have hQ : Q ≤ 2 * l * (x * t) := by
    simpa only [pow_one, Q, l, x, t, mul_assoc] using hc
  have hm : ((A * D).card : ℝ) ≤ (A * B).card := by
    exact_mod_cast card_le_card (mul_subset_mul Subset.rfl hb)
  have he : (A.card : ℝ) ^ 4 * x ^ 4 ≤
      ((A * B).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) * (D.mulEnergy D : ℝ) := by
    have hcs : (A.card : ℝ) ^ 2 * x ^ 2 ≤ ((A * D).card : ℝ) * (A.mulEnergy D : ℝ) := by
      dsimp [x]
      exact_mod_cast le_card_mul_mul_mulEnergy A D
    calc
      _ = ((A.card : ℝ) ^ 2 * x ^ 2) ^ 2 := by ring
      _ ≤ (((A * D).card : ℝ) * (A.mulEnergy D : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcs _
      _ ≤ ((A * B).card : ℝ) ^ 2 * ((A.mulEnergy A : ℝ) * (D.mulEnergy D : ℝ)) := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _)
          (mixed_mulEnergy_le A D hA hD₀) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hmul := richDifference_mulEnergy hC hgrid W D hD₀ ht.le (fun z hz => by
    dsimp [t]
    exact_mod_cast (hsize z hz).1)
  change _ ≤ 128 * (2 * C) ^ 3 * l ^ 5 * _ * _ * _
  calc
    _ ≤ (A.card : ℝ) ^ 4 * (2 * l * (x * t)) ^ 4 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun _ _ => Nat.cast_nonneg _) hQ _) (by positivity)
    _ = (2 * l) ^ 4 * ((A.card : ℝ) ^ 4 * x ^ 4) * t ^ 4 := by ring
    _ ≤ (2 * l) ^ 4 *
        (((A * B).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) * (D.mulEnergy D : ℝ)) * t ^ 4 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = (2 * l) ^ 4 * ((A * B).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) *
        ((D.mulEnergy D : ℝ) * t ^ 4) := by ring
    _ ≤ (2 * l) ^ 4 * ((A * B).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) *
        (8 * (2 * C) ^ 3 * l * (W.card : ℝ) ^ 6) := by
      exact mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by ring

private noncomputable def raySums (A : Finset ℝ) (r s : ℝ) : Finset (ℝ × ℝ) :=
  ((slopeAbscissas A r) ×ˢ (slopeAbscissas A s)).image
    fun p => (p.1 + p.2, r * p.1 + s * p.2)

private lemma raySums_card (A : Finset ℝ) {r s : ℝ} (hrs : r ≠ s) :
    (raySums A r s).card = (slopeAbscissas A r).card * (slopeAbscissas A s).card := by
  rw [raySums, card_image_of_injective, card_product]
  intro p q he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  have hd : (r - s) * (p.1 - q.1) = 0 := by linear_combination h₂ - s * h₁
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hrs))
  exact Prod.ext hx (by linarith)

private lemma raySums_comm (A : Finset ℝ) (r s : ℝ) : raySums A r s = raySums A s r := by
  ext v
  simp only [raySums, mem_image, mem_product, Prod.exists]
  constructor <;> rintro ⟨a, b, ⟨ha, hb⟩, hv⟩ <;>
    exact ⟨b, a, ⟨hb, ha⟩, by simpa only [add_comm] using hv⟩

private lemma raySums_mem_grid {A : Finset ℝ} (hA : 0 ∉ A) {r s : ℝ} {v : ℝ × ℝ}
    (hv : v ∈ raySums A r s) : v ∈ (A + A) ×ˢ (A + A) := by
  obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hv
  obtain ⟨hx, hy⟩ := mem_product.mp h
  have hx' := (mem_slopeAbscissas hA).mp hx
  have hy' := (mem_slopeAbscissas hA).mp hy
  exact mem_product.mpr ⟨add_mem_add hx'.1 hy'.1, add_mem_add hx'.2 hy'.2⟩

private lemma raySums_sector {A : Finset ℝ} (hA : ∀ a ∈ A, 0 < a) {r s : ℝ}
    (hrs : r < s) {v : ℝ × ℝ} (hv : v ∈ raySums A r s) : r < v.2 / v.1 ∧ v.2 / v.1 < s := by
  have hzero : 0 ∉ A := fun h => (hA _ h).false
  obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hv
  obtain ⟨hx, hy⟩ := mem_product.mp h
  have hxp := hA _ ((mem_slopeAbscissas hzero).mp hx).1
  have hyp := hA _ ((mem_slopeAbscissas hzero).mp hy).1
  change r < (r * x + s * y) / (x + y) ∧ (r * x + s * y) / (x + y) < s
  rw [lt_div_iff₀ (add_pos hxp hyp), div_lt_iff₀ (add_pos hxp hyp)]
  exact ⟨by nlinarith only [mul_pos (sub_pos.mpr hrs) hyp],
    by nlinarith only [mul_pos (sub_pos.mpr hrs) hxp]⟩

private lemma raySums_inter_contact (A : Finset ℝ) (_hA : 0 ∉ A)
    {r s u v : ℝ} (hrs : r ≠ s) (hru : r ≠ v) (hsu : s ≠ v) (huv : u ≠ v) :
    ∃ W : Finset ℝ, W.card ≤ (slopeAbscissas A r).card + (slopeAbscissas A s).card ∧
      (((raySums A r s ∩ raySums A u v).card : ℝ)) ≤
        ∑ t ∈ slopeAbscissas A u ∩ (W - W), ((differencePairs W W t).card : ℝ) := by
  classical
  let c := (r - v) / (u - v)
  let d := (v - s) / (u - v)
  let W := ((slopeAbscissas A r).image (c * ·)) ∪ ((slopeAbscissas A s).image (d * ·))
  refine ⟨W, (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le), ?_⟩
  let B := slopeAbscissas A u
  let E := (W ×ˢ W).filter fun p => p.1 - p.2 ∈ B ∩ (W - W)
  have hE : E.card = ∑ t ∈ B ∩ (W - W), (differencePairs W W t).card := by
    unfold E differencePairs
    exact (sum_card_fiberwise_eq_card_filter _ _ _).symm
  rw [← Nat.cast_sum, ← hE]
  apply Nat.cast_le.mpr
  let x (p : ℝ × ℝ) := (p.2 - s * p.1) / (r - s)
  let y (p : ℝ × ℝ) := p.1 - x p
  let f (p : ℝ × ℝ) := (c * x p, d * y p)
  have hx (a b : ℝ) : x (a + b, r * a + s * b) = a := by
    dsimp [x]
    apply (div_eq_iff (sub_ne_zero.mpr hrs)).2
    ring
  have hy (a b : ℝ) : y (a + b, r * a + s * b) = b := by
    dsimp [y]
    rw [hx]
    ring
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_inter.mp hp
    obtain ⟨⟨e₁, e₂⟩, he, hp'⟩ := mem_image.mp hp₂
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hp₁
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    have h₁ : c * a ∈ W := mem_union_left _ (mem_image_of_mem _ ha)
    have h₂ : d * b ∈ W := mem_union_right _ (mem_image_of_mem _ hb)
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj hp'
    have hdiff : c * a - d * b = e₁ := by
      dsimp [c, d]
      field_simp [sub_ne_zero.mpr huv]
      linear_combination -h₄ + v * h₃
    simp only [f, hx, hy]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁, h₂⟩,
      mem_inter.mpr ⟨hdiff ▸ (mem_product.mp he).1, sub_mem_sub h₁ h₂⟩⟩
  · intro p hp q hq he
    obtain ⟨hp₁, _⟩ := mem_inter.mp hp
    obtain ⟨hq₁, _⟩ := mem_inter.mp hq
    obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp hp₁
    obtain ⟨⟨a', b'⟩, _, rfl⟩ := mem_image.mp hq₁
    simp only [f, hx, hy, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := And.intro
      (mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr hru) (sub_ne_zero.mpr huv)) he.1)
      (mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr hsu.symm) (sub_ne_zero.mpr huv)) he.2)
    rfl

private lemma log_cast_le_binCount (n : ℕ) :
    Real.log (n : ℝ) ≤ Real.log 2 * (Nat.log 2 n + 1 : ℝ) := by
  by_cases hn : n = 0
  · simp [hn, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hp : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one, mul_comm] using Real.log_le_log hn' hp

private lemma binCount_le_three_mul {m n : ℕ} (h : m ≤ 4 * n) :
    (Nat.log 2 m + 1 : ℝ) ≤ 3 * (Nat.log 2 n + 1 : ℝ) := by
  have hlt : Nat.log 2 m < Nat.log 2 n + 3 := by
    by_cases hm : m = 0
    · simp [hm]
    by_contra! hh
    have hlow := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans (Nat.pow_log_le_self 2 hm)
    have hu := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (b := 2) (by decide) n)
      (by decide : 0 < 4)
    have he : 4 * 2 ^ (Nat.log 2 n + 1) = 2 ^ (Nat.log 2 n + 3) := by
      rw [show Nat.log 2 n + 3 = 2 + (Nat.log 2 n + 1) by omega, pow_add 2 2]
      rfl
    exact (lt_of_le_of_lt h (he ▸ hu)).not_ge hlow
  exact_mod_cast (by omega : Nat.log 2 m + 1 ≤ 3 * (Nat.log 2 n + 1))

private lemma card_biUnion_lower {α β : Type*} [DecidableEq β]
    (S : Finset α) (F : α → Finset β) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((F i ∩ F j).card : ℝ) ≤ H) :
    ∑ i ∈ S, ((F i).card : ℝ) ≤ ((S.biUnion F).card : ℝ) + (S.card : ℝ) ^ 2 * H := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hinter : ((F a ∩ S.biUnion F).card : ℝ) ≤ (S.card : ℝ) * H := by
      have hsub : F a ∩ S.biUnion F ⊆ S.biUnion (fun j => F a ∩ F j) := by
        intro b hb
        obtain ⟨h₁, h₂⟩ := mem_inter.mp hb
        obtain ⟨j, hj, h₃⟩ := mem_biUnion.mp h₂
        exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨h₁, h₃⟩⟩
      have hc := (card_le_card hsub).trans (card_biUnion_le (s := S) (t := fun j => F a ∩ F j))
      calc
        _ ≤ ∑ j ∈ S, ((F a ∩ F j).card : ℝ) := by exact_mod_cast hc
        _ ≤ ∑ _j ∈ S, H := sum_le_sum fun j hj =>
          h _ (mem_insert_self _ _) _ (mem_insert_of_mem hj) (fun he => ha (he ▸ hj))
        _ = _ := by simp
    have hu : (((F a ∪ S.biUnion F).card : ℝ)) + ((F a ∩ S.biUnion F).card : ℝ) =
        (F a).card + ((S.biUnion F).card : ℝ) := by
      exact_mod_cast card_union_add_card_inter (F a) (S.biUnion F)
    have hrest := ih (fun i hi j hj hij => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    nlinarith only [hinter, hu, hrest, hH, mul_nonneg (Nat.cast_nonneg S.card) hH]

private lemma ordered_blocks_bound (A B : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    (k N : ℕ) (hN : 0 < N) (hBN : 4 * N ≤ B.card)
    (hsize : ∀ r ∈ B, k ≤ (slopeAbscissas A r).card)
    (hsmall : ∀ r ∈ B, ∀ s ∈ B, ∀ u ∈ B, ∀ v ∈ B, r ≠ s → u ≠ v →
      r ≠ v → s ≠ v → ((raySums A r s ∩ raySums A u v).card : ℝ) ≤
        (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) :
    (B.card : ℝ) * N * (k : ℝ) ^ 2 ≤ 8 * ((A + A).card : ℝ) ^ 2 := by
  classical
  let w := 2 * N
  let b := B.card / w
  have hw : 0 < w := by dsimp [w]; omega
  have hemb : b * w ≤ B.card := Nat.div_mul_le_self _ _
  let emb := B.orderEmbOfCardLe hemb
  let index (j : Fin b) (i : Fin w) : Fin (b * w) :=
    ⟨j.val * w + i.val, (Nat.add_lt_add_left i.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩
  let r (j : Fin b) (i : Fin w) := emb (index j i)
  let u (j : Fin b) (i : Fin N) := r j ⟨i, i.isLt.trans_le (by dsimp [w]; omega)⟩
  let v (j : Fin b) (i : Fin N) := r j ⟨N + i, by dsimp [w]; omega⟩
  have hu (j i) : u j i ∈ B := B.orderEmbOfCardLe_mem hemb _
  have hv (j i) : v j i ∈ B := B.orderEmbOfCardLe_mem hemb _
  have huv (j i i') : u j i < v j i' := by
    apply emb.strictMono
    change j.val * w + i.val < j.val * w + (N + i'.val)
    omega
  have hui (j) : Function.Injective (u j) := by
    intro i i' hh
    have he := Fin.val_eq_of_eq (emb.injective hh)
    change j.val * w + i.val = j.val * w + i'.val at he
    exact Fin.ext (by omega)
  have hvi (j) : Function.Injective (v j) := by
    intro i i' hh
    have he := Fin.val_eq_of_eq (emb.injective hh)
    change j.val * w + (N + i.val) = j.val * w + (N + i'.val) at he
    exact Fin.ext (by omega)
  let F (j : Fin b) (i : Fin N × Fin N) := raySums A (u j i.1) (v j i.2)
  let G (j : Fin b) := (univ : Finset (Fin N × Fin N)).biUnion (F j)
  let h : ℝ := (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpair (j : Fin b) (i i' : Fin N × Fin N) (hne : i ≠ i') :
      ((F j i ∩ F j i').card : ℝ) ≤ h := by
    by_cases h₂ : i.2 = i'.2
    · have h₁ : i.1 ≠ i'.1 := fun e => hne (Prod.ext e h₂)
      change ((raySums A (u j i.1) (v j i.2) ∩ raySums A (u j i'.1) (v j i'.2)).card : ℝ) ≤ h
      rw [raySums_comm A (u j i'.1)]
      exact hsmall _ (hu _ _) _ (hv _ _) _ (hv _ _) _ (hu _ _)
        (huv _ _ _).ne (huv _ _ _).ne' (fun e => h₁ (hui _ e)) (huv _ _ _).ne'
    · exact hsmall _ (hu _ _) _ (hv _ _) _ (hu _ _) _ (hv _ _)
        (huv _ _ _).ne (huv _ _ _).ne (huv _ _ _).ne (fun e => h₂ (hvi _ e))
  have hsingle (j) : (N : ℝ) ^ 2 * (k : ℝ) ^ 2 / 2 ≤ (G j).card := by
    have hlower (i : Fin N × Fin N) : (k : ℝ) ^ 2 ≤ (F j i).card := by
      change (k : ℝ) ^ 2 ≤ (raySums A _ _).card
      rw [raySums_card A (huv _ _ _).ne]
      exact_mod_cast (by
        simpa only [sq] using Nat.mul_le_mul (hsize _ (hu j i.1)) (hsize _ (hv j i.2)))
    have h₁ := sum_le_sum (s := (univ : Finset (Fin N × Fin N))) (fun i _ => hlower i)
    have h₂ := card_biUnion_lower univ (F j) (by dsimp [h]; positivity)
      (fun i _ i' _ he => hpair j i i' he)
    have hc : (((univ : Finset (Fin N × Fin N)).card : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
      simp [Fintype.card_prod, sq]
    simp only [sum_const, nsmul_eq_mul, hc] at h₁
    rw [hc] at h₂
    have hh : ((N : ℝ) ^ 2) ^ 2 * h = (N : ℝ) ^ 2 * (k : ℝ) ^ 2 / 2 := by
      dsimp [h]
      field_simp
    rw [hh] at h₂
    dsimp only [G]
    linarith only [h₁.trans h₂]
  have hsep (j j' : Fin b) (hj : j < j') (i i' : Fin N) : v j i < u j' i' := by
    apply emb.strictMono
    change j.val * w + (N + i.val) < j'.val * w + i'.val
    have hh : j.val.succ * w ≤ j'.val * w := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hh
    have hi := i.isLt
    dsimp [w] at hh ⊢
    omega
  have hdisj : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint G := by
    intro j _ j' _ hne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨i', _, hi'⟩ := mem_biUnion.mp hp'
    have h₁ := raySums_sector hA (huv j i.1 i.2) hi
    have h₂ := raySums_sector hA (huv j' i'.1 i'.2) hi'
    rcases lt_or_gt_of_ne hne with hj | hj
    · exact (h₁.2.trans ((hsep j j' hj i.2 i'.1).trans h₂.1)).false
    · exact (h₂.2.trans ((hsep j' j hj i'.2 i.1).trans h₁.1)).false
  have hgrid : (∑ j : Fin b, ((G j).card : ℝ)) ≤ ((A + A).card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, ← card_biUnion hdisj]
    have hsub : (univ.biUnion G) ⊆ (A + A) ×ˢ (A + A) := by
      intro p hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hj
      exact raySums_mem_grid (fun h => (hA _ h).false) hi
    have hh := card_le_card hsub
    rw [card_product, ← sq] at hh
    exact_mod_cast hh
  have hbase : (1 : ℕ) ≤ b := by
    apply (Nat.le_div_iff_mul_le hw).2
    dsimp [w]
    omega
  have hcard : B.card ≤ 4 * b * N := by
    have hrem := Nat.mod_lt B.card hw
    have hh := Nat.mod_add_div B.card w
    have hwb : w ≤ w * b := by simpa using Nat.mul_le_mul_left w hbase
    change B.card % w + w * b = B.card at hh
    calc
      _ ≤ 2 * (w * b) := by omega
      _ = _ := by dsimp [w]; ring
  have hcard' : (B.card : ℝ) ≤ 4 * (b : ℝ) * (N : ℝ) := by exact_mod_cast hcard
  have hs : (b : ℝ) * ((N : ℝ) ^ 2 * (k : ℝ) ^ 2 / 2) ≤ ((A + A).card : ℝ) ^ 2 := by
    have hh := (sum_le_sum (s := (univ : Finset (Fin b))) (fun j _ => hsingle j)).trans hgrid
    simpa using hh
  calc
    _ ≤ (4 * (b : ℝ) * (N : ℝ)) * N * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard' hN'.le) (sq_nonneg _)
    _ = 8 * ((b : ℝ) * ((N : ℝ) ^ 2 * (k : ℝ) ^ 2 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

private def collisionConstant (C : ℝ) : ℝ := 4 * 128 * (2 * C) ^ 3 * 3 ^ 5 * 4 ^ 6

private lemma small_overlap_of_product_bound {C : ℝ} (hC : 0 < C)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (A D : Finset ℝ) (hA : A.Nonempty) (hA₀ : 0 ∉ A) (k N : ℕ) (hN : 0 < N)
    (hk : k ≤ A.card)
    (hE : (A.mulEnergy A : ℝ) ≤ 4 * (Nat.log 2 A.card + 1 : ℝ) * D.card * (k : ℝ) ^ 2)
    {r s u v : ℝ} (hrs : r ≠ s) (huv : u ≠ v) (hrv : r ≠ v) (hsv : s ≠ v)
    (hr : (slopeAbscissas A r).card ≤ 2 * k) (hs : (slopeAbscissas A s).card ≤ 2 * k)
    (hbad : 16 * collisionConstant C * (Nat.log 2 A.card + 1 : ℝ) ^ 6 * D.card *
      ((A * slopeAbscissas A u).card : ℝ) ^ 2 * (N : ℝ) ^ 8 < (A.card : ℝ) ^ 4) :
    ((raySums A r s ∩ raySums A u v).card : ℝ) ≤ (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) := by
  obtain ⟨W, hW, hQ⟩ := raySums_inter_contact A hA₀ hrs hrv hsv huv
  let l : ℝ := Nat.log 2 A.card + 1
  let n : ℝ := A.card
  let m : ℝ := (A * slopeAbscissas A u).card
  let q : ℝ := (raySums A r s ∩ raySums A u v).card
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast hA.card_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hW' : W.card ≤ 4 * k := by omega
  have hlog := binCount_le_three_mul (hW'.trans (Nat.mul_le_mul_left _ hk))
  have hw : (W.card : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hW'
  have hcontact := richDifference_contact hC hgrid A (slopeAbscissas A u) W hA₀
    (fun h => hA₀ ((mem_slopeAbscissas hA₀).mp h).1)
  dsimp only at hcontact
  have hh : n ^ 4 * q ^ 4 ≤ collisionConstant C * l ^ 6 * D.card * m ^ 2 * (k : ℝ) ^ 8 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 4)
        (pow_nonneg hn.le _)
      _ ≤ _ := hcontact
      _ ≤ 128 * (2 * C) ^ 3 * (3 * l) ^ 5 * (4 * (k : ℝ)) ^ 6 * m ^ 2 *
          (4 * l * D.card * (k : ℝ) ^ 2) := by gcongr
      _ = _ := by unfold collisionConstant; ring
  change q ≤ _
  apply (le_div_iff₀ (by positivity : 0 < 2 * (N : ℝ) ^ 2)).2
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ (pow_pos hn 4)).mp
  calc
    _ = (n ^ 4 * q ^ 4) * (16 * (N : ℝ) ^ 8) := by ring
    _ ≤ (collisionConstant C * l ^ 6 * D.card * m ^ 2 * (k : ℝ) ^ 8) *
        (16 * (N : ℝ) ^ 8) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (16 * collisionConstant C * l ^ 6 * D.card * m ^ 2 * (N : ℝ) ^ 8) *
        ((k : ℝ) ^ 2) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbad.le (by positivity)

private lemma productFactors_card_ge (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (r : ℝ) :
    (A * slopeAbscissas A r).card ≤ (productFactors (A * A)⁻¹ (A * A) r).card := by
  classical
  have hA₀ : 0 ∉ A := fun h => (hA _ h).false
  refine card_le_card_of_injOn Inv.inv ?_ fun _ _ _ _ h => inv_injective h
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hz
  obtain ⟨hb, hrb⟩ := (mem_slopeAbscissas hA₀).mp hb
  refine mem_filter.mpr ⟨inv_mem_inv (mul_mem_mul ha hb), ?_⟩
  rw [div_inv_eq_mul, mul_left_comm]
  exact mul_mem_mul ha hrb

private lemma exists_slice_base (A D : Finset ℝ) (hA : A.Nonempty) (hA₀ : 0 ∉ A)
    (k : ℕ) (hsize : ∀ r ∈ D, k ≤ (slopeAbscissas A r).card) :
    ∃ a ∈ A, ∃ B ⊆ D, D.card * k ≤ A.card * B.card ∧ ∀ r ∈ B, r * a ∈ A := by
  classical
  let R (a : ℝ) := D.filter fun r => a ∈ slopeAbscissas A r
  obtain ⟨a, ha, hamax⟩ := exists_max_image A (fun a => (R a).card) hA
  refine ⟨a, ha, R a, filter_subset _ _, ?_, ?_⟩
  · have he : (∑ r ∈ D, (slopeAbscissas A r).card) = ∑ x ∈ A, (R x).card := by
      have hl (r : ℝ) : slopeAbscissas A r = A.filter fun x => x ∈ slopeAbscissas A r := by
        ext x
        exact ⟨fun h => mem_filter.mpr ⟨((mem_slopeAbscissas hA₀).mp h).1, h⟩,
          fun h => (mem_filter.mp h).2⟩
      calc
        _ = ∑ r ∈ D, ∑ x ∈ A, if x ∈ slopeAbscissas A r then 1 else 0 :=
          sum_congr rfl fun r _ => by exact (congrArg card (hl r)).trans (card_filter _ _)
        _ = _ := by rw [sum_comm]; exact sum_congr rfl fun x _ => (card_filter _ _).symm
    calc
      _ = ∑ _r ∈ D, k := by simp
      _ ≤ ∑ r ∈ D, (slopeAbscissas A r).card := sum_le_sum hsize
      _ = _ := he
      _ ≤ ∑ _x ∈ A, (R a).card := sum_le_sum fun _ hx => hamax _ hx
      _ = _ := by simp
  · exact fun _ hr => ((mem_slopeAbscissas hA₀).mp (mem_filter.mp hr).2).2

private lemma exists_slice (A D : Finset ℝ) (hA : A.Nonempty) (hA₀ : 0 ∉ A)
    (k : ℕ) (hsize : ∀ r ∈ D, k ≤ (slopeAbscissas A r).card) :
    ∃ B ⊆ D, D.card * k ≤ A.card * B.card ∧ B.card ≤ A.card ∧
      (B + B).card ≤ (A + A).card := by
  obtain ⟨a, ha, B, hB, hcard, hmul⟩ := exists_slice_base A D hA hA₀ k hsize
  refine ⟨B, hB, hcard, ?_, ?_⟩
  · exact card_le_card_of_injOn (· * a) hmul (mul_left_injective₀ (fun h => hA₀ (h ▸ ha))).injOn
  · apply card_le_card_of_injOn (· * a)
    · intro r hr
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hr
      change (x + y) * a ∈ A + A
      rw [add_mul]
      exact add_mem_add (hmul x hx) (hmul y hy)
    · exact (mul_left_injective₀ (fun h => hA₀ (h ▸ ha))).injOn

private lemma finite_bound_algebra {c a n l p s d k b t : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hc : 0 ≤ c) (_ha : 0 ≤ a)
    (hl : 0 ≤ l) (hp : 0 ≤ p) (_hs : 0 ≤ s) (hk : 0 ≤ k) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hmass : n ^ 4 ≤ 4 * p * l * (d * k ^ 2))
    (hrich : n ^ 36 ≤ c * l ^ 14 * d * t ^ 2 * p ^ 8 * s ^ 16)
    (htp : t ≤ p) (hslice : d * k ≤ 2 * n * b)
    (hadd : b ^ 41 * t ^ 33 ≤ a * l ^ 20 * p ^ 44 * s ^ 19) :
    n ^ 1558 ≤ (2 ^ 82 * 4 ^ 41 * c ^ 41 * a ^ 2) * l ^ 655 * p ^ 473 * s ^ 694 := by
  have hcount : n ^ 36 ≤ c * l ^ 14 * d * p ^ 10 * s ^ 16 := by
    calc
      _ ≤ c * l ^ 14 * d * t ^ 2 * p ^ 8 * s ^ 16 := hrich
      _ ≤ c * l ^ 14 * d * p ^ 2 * p ^ 8 * s ^ 16 := by gcongr
      _ = _ := by ring
  have hmain : n ^ 1106 * (d * k ^ 2) ^ 41 * d ^ 8 ≤
      (2 ^ 82 * c ^ 33 * a ^ 2) * l ^ 502 * p ^ 352 * s ^ 566 := by
    apply (mul_le_mul_iff_right₀ (mul_pos (pow_pos hn 82) (pow_pos hd 33))).mp
    calc
      _ = (n ^ 36) ^ 33 * (d * k) ^ 82 := by ring
      _ ≤ (c * l ^ 14 * d * t ^ 2 * p ^ 8 * s ^ 16) ^ 33 * (2 * n * b) ^ 82 := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrich _)
          (pow_le_pow_left₀ (by positivity) hslice _) (by positivity) (by positivity)
      _ = ((2 ^ 82 * c ^ 33) * l ^ 462 * d ^ 33 * p ^ 264 * s ^ 528 * n ^ 82) *
            (b ^ 41 * t ^ 33) ^ 2 := by ring
      _ ≤ ((2 ^ 82 * c ^ 33) * l ^ 462 * d ^ 33 * p ^ 264 * s ^ 528 * n ^ 82) *
            (a * l ^ 20 * p ^ 44 * s ^ 19) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hadd _) (by positivity)
      _ = _ := by ring
  calc
    _ = n ^ 1106 * (n ^ 4) ^ 41 * (n ^ 36) ^ 8 := by ring
    _ ≤ n ^ 1106 * (4 * p * l * (d * k ^ 2)) ^ 41 * (c * l ^ 14 * d * p ^ 10 * s ^ 16) ^ 8 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hmass _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hcount _) (by positivity) (by positivity)
    _ = (n ^ 1106 * (d * k ^ 2) ^ 41 * d ^ 8) * (4 ^ 41 * c ^ 8 * l ^ 153 * p ^ 121 * s ^ 128) := by
      ring
    _ ≤ ((2 ^ 82 * c ^ 33 * a ^ 2) * l ^ 502 * p ^ 352 * s ^ 566) *
        (4 ^ 41 * c ^ 8 * l ^ 153 * p ^ 121 * s ^ 128) :=
      mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = _ := by ring

private lemma good_slopes_or_small {C : ℝ} (hC : 0 < C)
    (hgrid : ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
      ((gridIncidences X Y L).card : ℝ) ≤
        C * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card))
    (A : Finset ℝ) (hA : 2 ≤ A.card) (hpos : ∀ a ∈ A, 0 < a) :
    let n : ℝ := A.card
    let p : ℝ := (A * A).card
    let s : ℝ := (A + A).card
    let l : ℝ := Nat.log 2 A.card + 1
    let c₀ : ℝ := 256 + 2 * 1296
    n ^ 6 ≤ 32 * c₀ * p ^ 2 * l ^ 2 * s ^ 2 ∨
      ∃ (G : Finset ℝ) (k : ℕ) (d T : ℝ), G.Nonempty ∧ 0 < k ∧ 0 < d ∧ 0 < T ∧ T ≤ p ∧
        n ^ 4 ≤ 4 * p * l * (d * (k : ℝ) ^ 2) ∧
        n ^ 36 ≤ (16 * collisionConstant C * c₀ ^ 8) * l ^ 14 * d * T ^ 2 * p ^ 8 * s ^ 16 ∧
        d ≤ 2 * (G.card : ℝ) ∧ (∀ r ∈ G, k ≤ (slopeAbscissas A r).card) ∧
        (∀ r ∈ G, T ≤ ((productFactors (A * A)⁻¹ (A * A) r).card : ℝ)) := by
  classical
  let c₀ : ℝ := 256 + 2 * 1296
  let c := 16 * collisionConstant C * c₀ ^ 8
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hA₀ : 0 ∉ A := fun h => (hpos _ h).false
  let n : ℝ := A.card
  let P := A * A
  let p : ℝ := P.card
  let s : ℝ := (A + A).card
  let l : ℝ := Nat.log 2 A.card + 1
  have hn₁ : 1 ≤ n := by dsimp only [n]; exact_mod_cast one_le_card.mpr hAne
  have hn : 0 < n := zero_lt_one.trans_le hn₁
  have hAP : A.card ≤ P.card := by
    obtain ⟨x, hx⟩ := hAne
    exact card_le_card_of_injOn (x * ·) (fun y hy => mul_mem_mul hx hy)
      (fun _ _ _ _ h => mul_left_cancel₀ (hpos x hx).ne' h)
  have hnp : n ≤ p := by dsimp only [n, p]; exact_mod_cast hAP
  have hp : 0 < p := hn.trans_le hnp
  have hs : 0 < s := by
    obtain ⟨x, hx⟩ := hAne
    dsimp only [s]; exact_mod_cast card_pos.mpr ⟨x + x, add_mem_add hx hx⟩
  have hl : 1 ≤ l := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hl' : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨k, hk, D, _, hsize, hE⟩ := dyadic_pigeonhole (A / A)
    (fun r => (ratioPairs A r).card) A.card 2 (by
      intro r hr
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_div.mp hr
      refine ⟨card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩, ?_⟩
      rw [← slopeAbscissas_card hA₀]
      exact card_le_card fun z hz => ((mem_slopeAbscissas hA₀).mp hz).1)
  let d : ℝ := D.card
  let t : ℝ := k
  have ht : 0 < t := by dsimp only [t]; exact_mod_cast hk
  have hE' : (A.mulEnergy A : ℝ) ≤ 4 * l * d * t ^ 2 := by
    rw [mulEnergy_eq_ratioPairs A A hA₀ hA₀ (A / A) Subset.rfl]
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num, sq] at hE ⊢
    exact hE
  have hmass : n ^ 4 ≤ 4 * p * l * (d * t ^ 2) := by
    have he : n ^ 2 * n ^ 2 ≤ p * (A.mulEnergy A : ℝ) := by
      dsimp [n, p, P]
      exact_mod_cast le_card_mul_mul_mulEnergy A A
    calc
      _ = n ^ 2 * n ^ 2 := by ring
      _ ≤ _ := he
      _ ≤ p * (4 * l * d * t ^ 2) := mul_le_mul_of_nonneg_left hE' hp.le
      _ = _ := by ring
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [he, zero_mul, mul_zero] at hmass
    exact (pow_pos hn 4).not_ge hmass
  have hkA : k ≤ A.card := by
    have hD : D.Nonempty := card_pos.mp (by dsimp only [d] at hd; exact_mod_cast hd)
    obtain ⟨r, hr⟩ := hD
    exact (hsize r hr).1.trans (by
      rw [← slopeAbscissas_card hA₀]
      exact card_le_card fun z hz => ((mem_slopeAbscissas hA₀).mp hz).1)
  let x := 256 * p * l * s ^ 2 / n ^ 4
  let N := ⌈x⌉₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNlow : 256 * p * l * s ^ 2 ≤ (N : ℝ) * n ^ 4 := by
    apply (div_le_iff₀ (pow_pos hn 4)).mp
    exact (Nat.le_ceil x).trans (by dsimp [N]; push_cast; linarith)
  have hNhigh : (N : ℝ) * n ^ 4 ≤ c₀ * p * l * s ^ 2 := by
    have he : n ^ 4 ≤ 1296 * p * l * s ^ 2 := by
      have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      apply (mul_le_mul_iff_right₀ hlog).mp
      calc
        _ ≤ 1296 * p * s ^ 2 * Real.log (A.card : ℝ) :=
          MetaMathlibExt.solymosi_sum_product A hA
        _ ≤ 1296 * p * s ^ 2 * (Real.log 2 * l) :=
          mul_le_mul_of_nonneg_left (log_cast_le_binCount A.card) (by positivity)
        _ = _ := by ring
    have hceil : (N : ℝ) ≤ x + 2 := by
      have he := Nat.ceil_lt_add_one (by dsimp [x]; positivity : 0 ≤ x)
      dsimp [N]
      push_cast
      linarith
    calc
      _ ≤ (x + 2) * n ^ 4 := mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = 256 * p * l * s ^ 2 + 2 * n ^ 4 := by dsimp [x]; field_simp
      _ ≤ 256 * p * l * s ^ 2 + 2 * (1296 * p * l * s ^ 2) := by gcongr
      _ = _ := by dsimp [c₀]; ring
  by_cases hlarge : 8 * N ≤ D.card
  swap
  · have hdN : d ≤ 8 * (N : ℝ) := by dsimp only [d]; exact_mod_cast (le_of_not_ge hlarge)
    have htn : t ≤ n := by
      dsimp only [t, n]
      exact_mod_cast hkA
    have he : n ^ 6 ≤ (32 * c₀) * p ^ 2 * l ^ 2 * s ^ 2 := by
      apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
      calc
        _ = n ^ 4 * n ^ 4 := by ring
        _ ≤ (4 * p * l * (d * t ^ 2)) * n ^ 4 :=
          mul_le_mul_of_nonneg_right hmass (by positivity)
        _ ≤ (4 * p * l * (8 * (N : ℝ) * n ^ 2)) * n ^ 4 := by gcongr
        _ = (32 * p * l * n ^ 2) * ((N : ℝ) * n ^ 4) := by ring
        _ ≤ (32 * p * l * n ^ 2) * (c₀ * p * l * s ^ 2) :=
          mul_le_mul_of_nonneg_left hNhigh (by positivity)
        _ = _ := by ring
    exact Or.inl he
  let good (r : ℝ) := n ^ 4 ≤
    16 * collisionConstant C * l ^ 6 * d * ((A * slopeAbscissas A r).card : ℝ) ^ 2 * (N : ℝ) ^ 8
  let G := D.filter good
  let B₀ := D \ G
  have hGsub : G ⊆ D := filter_subset _ _
  have hG : D.card ≤ 2 * G.card := by
    by_contra! hbad
    have hparts : B₀.card + G.card = D.card := card_sdiff_add_card_eq_card hGsub
    have hB : 4 * N ≤ B₀.card := by omega
    have hD : D.card ≤ 2 * B₀.card := by omega
    have hsize' (r) (hr : r ∈ B₀) := hsize r (mem_sdiff.mp hr).1
    have h := ordered_blocks_bound A B₀ hpos k N hN hB
      (fun r hr => (slopeAbscissas_card hA₀ r).symm ▸ (hsize' r hr).1) (by
        intro r hr u hu v hv w hw hru hvw hrw huw
        have hb : ¬ good v := fun hg =>
          (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hg⟩)
        apply small_overlap_of_product_bound hC hgrid A D hAne hA₀ k N hN hkA hE'
          hru hvw hrw huw
        · simpa only [slopeAbscissas_card hA₀] using (hsize' r hr).2
        · simpa only [slopeAbscissas_card hA₀] using (hsize' u hu).2
        · exact lt_of_not_ge hb)
    have hh : d ≤ 2 * (B₀.card : ℝ) := by
      dsimp only [d]
      exact_mod_cast hD
    have hupper : d * (N : ℝ) * t ^ 2 ≤ 16 * s ^ 2 := by
      calc
        _ ≤ (2 * (B₀.card : ℝ)) * (N : ℝ) * t ^ 2 := by gcongr
        _ = 2 * ((B₀.card : ℝ) * (N : ℝ) * t ^ 2) := by ring
        _ ≤ _ := by linarith only [h]
    have hlower : 256 * p * l * s ^ 2 ≤ 4 * p * l * (16 * s ^ 2) := by
      calc
        _ ≤ (N : ℝ) * n ^ 4 := hNlow
        _ ≤ (N : ℝ) * (4 * p * l * (d * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hmass hNR.le
        _ = 4 * p * l * (d * (N : ℝ) * t ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hupper (by positivity)
    nlinarith only [hlower, mul_pos (mul_pos hp hl') (sq_pos_of_pos hs)]
  have hGne : G.Nonempty := card_pos.mp (by
    have hd' : 0 < D.card := by
      dsimp only [d] at hd
      exact_mod_cast hd
    omega)
  obtain ⟨r, hr, hmin⟩ := exists_min_image G (fun z => (A * slopeAbscissas A z).card) hGne
  let T : ℝ := (A * slopeAbscissas A r).card
  have hT : 0 < T := by
    have hz := (hsize _ (mem_filter.mp hr).1).1
    rw [← slopeAbscissas_card hA₀] at hz
    obtain ⟨y, hy⟩ := card_pos.mp (hk.trans_le hz)
    obtain ⟨x, hx⟩ := hAne
    dsimp only [T]
    exact_mod_cast card_pos.mpr ⟨x * y, mul_mem_mul hx hy⟩
  have hTp : T ≤ p := by
    dsimp [T, p, P]
    exact_mod_cast card_le_card (mul_subset_mul Subset.rfl
      (fun z hz => ((mem_slopeAbscissas hA₀).mp hz).1))
  have hrich : n ^ 36 ≤ c * l ^ 14 * d * T ^ 2 * p ^ 8 * s ^ 16 := by
    have hg : n ^ 4 ≤ 16 * collisionConstant C * l ^ 6 * d * T ^ 2 * (N : ℝ) ^ 8 :=
      (mem_filter.mp hr).2
    calc
      _ = n ^ 4 * n ^ 32 := by ring
      _ ≤ (16 * collisionConstant C * l ^ 6 * d * T ^ 2 * (N : ℝ) ^ 8) * n ^ 32 :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      _ = (16 * collisionConstant C * l ^ 6 * d * T ^ 2) * ((N : ℝ) * n ^ 4) ^ 8 := by ring
      _ ≤ (16 * collisionConstant C * l ^ 6 * d * T ^ 2) * (c₀ * p * l * s ^ 2) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNhigh _) (by
          unfold collisionConstant
          positivity)
      _ = _ := by dsimp [c]; ring
  refine Or.inr ⟨G, k, d, T, hGne, hk, hd, hT, hTp, hmass, hrich, ?_, ?_, ?_⟩
  · dsimp only [d]; exact_mod_cast hG
  · intro z hz
    rw [slopeAbscissas_card hA₀]
    exact (hsize z (hGsub hz)).1
  · intro z hz
    dsimp only [T]
    exact_mod_cast (hmin z hz).trans (productFactors_card_ge A hpos z)

private lemma positive_finite_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ A : Finset ℝ, 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
      (A.card : ℝ) ^ 1558 ≤ K * (Nat.log 2 A.card + 1 : ℝ) ^ 655 *
        (sumProductMaxCard A : ℝ) ^ 1167 := by
  classical
  obtain ⟨C, hC, hgrid⟩ := exists_gridIncidence_bound
  let c₀ : ℝ := 256 + 2 * 1296
  let c := 16 * collisionConstant C * c₀ ^ 8
  let a : ℝ := 4 ^ 12 * 64 ^ 9 * (8 * (2 * C) ^ 3) ^ 11
  let C₁ := 2 ^ 82 * 4 ^ 41 * c ^ 41 * a ^ 2
  let C₂ := (32 * c₀) ^ 260
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc : 0 < c := by dsimp [c, collisionConstant]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro A hA hpos
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hA₀ : 0 ∉ A := fun h => (hpos _ h).false
  let n : ℝ := A.card
  let P := A * A
  let p : ℝ := P.card
  let s : ℝ := (A + A).card
  let l : ℝ := Nat.log 2 A.card + 1
  let M : ℝ := sumProductMaxCard A
  have hn₁ : 1 ≤ n := by dsimp only [n]; exact_mod_cast one_le_card.mpr hAne
  have hn : 0 < n := zero_lt_one.trans_le hn₁
  have hP : 0 ∉ P := by
    intro h
    obtain ⟨x, hx, y, hy, he⟩ := mem_mul.mp h
    exact (mul_pos (hpos _ hx) (hpos _ hy)).ne' he
  have hAP : A.card ≤ P.card := by
    obtain ⟨x, hx⟩ := hAne
    exact card_le_card_of_injOn (x * ·) (fun y hy => mul_mem_mul hx hy)
      (fun _ _ _ _ h => mul_left_cancel₀ (hpos x hx).ne' h)
  have hnp : n ≤ p := by dsimp only [n, p]; exact_mod_cast hAP
  have hp : 0 < p := hn.trans_le hnp
  have hs : 0 < s := by
    obtain ⟨x, hx⟩ := hAne
    dsimp only [s]; exact_mod_cast card_pos.mpr ⟨x + x, add_mem_add hx hx⟩
  have hl : 1 ≤ l := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hpM : p ≤ M := by dsimp [p, P, M]; rw [sumProductMaxCard_eq]; exact_mod_cast le_max_right _ _
  have hsM : s ≤ M := by dsimp [s, M]; rw [sumProductMaxCard_eq]; exact_mod_cast le_max_left _ _
  have hM : 1 ≤ M := hn₁.trans (hnp.trans hpM)
  rcases good_slopes_or_small hC hgrid A hA hpos with he |
    ⟨G, k, d, T, hGne, hk, hd, hT, hTp, hmass, hrich, hG, hsize, hrep⟩
  · change n ^ 6 ≤ 32 * c₀ * p ^ 2 * l ^ 2 * s ^ 2 at he
    change n ^ 1558 ≤ max C₁ C₂ * l ^ 655 * M ^ 1167
    calc
      _ ≤ n ^ 1560 := pow_le_pow_right₀ hn₁ (by decide)
      _ = (n ^ 6) ^ 260 := by ring
      _ ≤ ((32 * c₀) * p ^ 2 * l ^ 2 * s ^ 2) ^ 260 :=
        pow_le_pow_left₀ (by positivity) he _
      _ = C₂ * l ^ 520 * p ^ 520 * s ^ 520 := by
        simp only [C₂, mul_pow, ← pow_mul, Nat.reduceMul]
        ac_rfl
      _ ≤ (max C₁ C₂ * l ^ 655) * M ^ 520 * M ^ 520 := by
        have hLp := pow_le_pow_right₀ hl (by decide : (520 : ℕ) ≤ 655)
        have hPp := pow_le_pow_left₀ hp.le hpM 520
        have hSp := pow_le_pow_left₀ hs.le hsM 520
        have hK := mul_le_mul (le_max_right C₁ C₂) hLp (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul hK hPp (by positivity) (by positivity))
          hSp (by positivity) (by positivity)
      _ = (max C₁ C₂ * l ^ 655) * M ^ 1040 := by rw [mul_assoc, ← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hM (by decide : (1040 : ℕ) ≤ 1167)) (by positivity)
  obtain ⟨B, hBG, hslice, hBA, hS⟩ := exists_slice A G hAne hA₀ k hsize
  have hB : B.Nonempty := card_pos.mp (by
    by_contra! hb
    rw [Nat.eq_zero_of_le_zero hb, mul_zero] at hslice
    exact (Nat.mul_pos hGne.card_pos hk).not_ge hslice)
  let b : ℝ := B.card
  have hslice' : d * (k : ℝ) ≤ 2 * n * b := by
    have h : (G.card : ℝ) * k ≤ n * b := by dsimp [n, b]; exact_mod_cast hslice
    calc
      _ ≤ (2 * (G.card : ℝ)) * k := by gcongr
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; gcongr
  have hadd : b ^ 41 * T ^ 33 ≤ a * l ^ 20 * p ^ 44 * s ^ 19 := by
    have hh := card_pow_le_of_rich_ratios hC hgrid B P hB (hBA.trans hAP) hP hT
      (fun z hz => hrep z (hBG hz))
    have hlB : (Nat.log 2 B.card + 1 : ℝ) ≤ l := by
      dsimp [l]
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hBA) 1
    have hSB : ((B + B).card : ℝ) ≤ s := by
      dsimp [s]
      exact_mod_cast hS
    change b ^ 41 * T ^ 33 ≤ a * (Nat.log 2 B.card + 1 : ℝ) ^ 20 * p ^ 44 *
      ((B + B).card : ℝ) ^ 19 at hh
    exact hh.trans (by gcongr)
  have hfinal := finite_bound_algebra hn hd hc.le ha.le hl'.le hp.le hs.le (Nat.cast_nonneg k)
    (Nat.cast_nonneg B.card) hT.le hmass hrich hTp hslice' hadd
  change n ^ 1558 ≤ max C₁ C₂ * l ^ 655 * M ^ 1167
  calc
    _ ≤ C₁ * l ^ 655 * p ^ 473 * s ^ 694 := hfinal
    _ ≤ max C₁ C₂ * l ^ 655 * M ^ 473 * M ^ 694 := by gcongr; exact le_max_left _ _
    _ = _ := by rw [mul_assoc, ← pow_add]

private lemma binCount_le_log_cast {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n + 1 : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  apply (mul_le_mul_iff_left₀ h₂).mp
  calc
    _ ≤ 2 * Real.log (n : ℝ) := by nlinarith only [h, hlog]
    _ = _ := by field_simp

open Filter in
private lemma rudnevStevens_of_finite_bound {K : ℝ} (hK : 0 < K)
    (hfinite : ∀ A : Finset ℝ, 2 ≤ A.card →
      (A.card : ℝ) ^ 1558 ≤ K * (Nat.log 2 A.card + 1 : ℝ) ^ 655 *
        (sumProductMaxCard A : ℝ) ^ 1167) :
    rudnevStevensLowerBound := by
  change (1558 : ℝ) / 1167 ≤ sumProductExponent
  rw [sumProductExponent_eq_liminf_add_two, Filter.liminf_nat_add sumProductLevelMinimum 2]
  apply (le_liminf_iff' sumProductLevelMinimum_isBoundedUnder_le.isCoboundedUnder_ge
    sumProductLevelMinimum_isBoundedUnder_ge).2
  intro t ht
  let δ := (1558 - 1167 * t) / 655
  have hδ : 0 < δ := by
    dsimp [δ]
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1167)).mp ht
    linarith
  let c := (2 / Real.log 2) * (K + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog := ((isLittleO_log_rpow_atTop hδ).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (inv_pos.mpr hc)
  filter_upwards [eventually_ge_atTop 2, hlog] with n hn hsmall
  have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hpos := zero_lt_one.trans hnR
  have hsmall' : Real.log (n : ℝ) ≤ c⁻¹ * (n : ℝ) ^ δ := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_pos hnR).le,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)] using hsmall
  let l : ℝ := Nat.log 2 n + 1
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hl' : (K + 1) * l ≤ (n : ℝ) ^ δ := by
    calc
      _ ≤ (K + 1) * (2 / Real.log 2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (binCount_le_log_cast hn) (by positivity)
      _ = c * Real.log (n : ℝ) := by dsimp [c]; ring
      _ ≤ c * (c⁻¹ * (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hsmall' hc.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hloss : K * l ^ 655 ≤ (n : ℝ) ^ (1558 - 1167 * t) := by
    have hK' : K ≤ (K + 1) ^ 655 := calc
      K ≤ K + 1 := by linarith
      _ ≤ (K + 1) ^ 655 :=
        le_self_pow₀ (by linarith) (by decide)
    calc
      _ ≤ (K + 1) ^ 655 * l ^ 655 := mul_le_mul_of_nonneg_right hK' (pow_nonneg hl _)
      _ = ((K + 1) * l) ^ 655 := by rw [mul_pow]
      _ ≤ ((n : ℝ) ^ δ) ^ (655 : ℕ) := pow_le_pow_left₀ (by positivity) hl' _
      _ = _ := by
        rw [← Real.rpow_mul_natCast hpos.le]
        congr 1
        dsimp [δ]
        ring
  obtain ⟨A, hA, hmin⟩ := (sumProductLevelMinimum_isLeast n).1
  have hA₂ : 2 ≤ A.card := hA ▸ hn
  have hb := hfinite A hA₂
  rw [hA] at hb
  change (n : ℝ) ^ 1558 ≤ K * l ^ 655 * (sumProductMaxCard A : ℝ) ^ 1167 at hb
  have hM : (n : ℝ) ^ t ≤ (sumProductMaxCard A : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 1167) (by decide) (Nat.cast_nonneg _)
    have hl' : 0 < l := by dsimp [l]; positivity
    have hscaled : K * l ^ 655 * ((n : ℝ) ^ t) ^ (1167 : ℕ) ≤
        K * l ^ 655 * (sumProductMaxCard A : ℝ) ^ 1167 := by
      calc
        _ ≤ (n : ℝ) ^ (1558 - 1167 * t) * ((n : ℝ) ^ t) ^ (1167 : ℕ) :=
          mul_le_mul_of_nonneg_right hloss (by positivity)
        _ = (n : ℝ) ^ (1558 : ℕ) := by
          rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos, ← Real.rpow_natCast]
          congr 1
          push_cast
          ring
        _ ≤ _ := hb
    exact (mul_le_mul_iff_right₀ (mul_pos hK (pow_pos hl' 655))).mp hscaled
  rw [hmin, sumProductRatio_eq, hA, le_div_iff₀ (Real.log_pos hnR), ← Real.log_rpow hpos]
  exact Real.log_le_log (Real.rpow_pos_of_pos hpos _) hM

private lemma positive_set_of_large_card (A : Finset ℝ) (hA : 2 ≤ A.card) :
    ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ A.card ≤ 3 * B.card ∧ B.card ≤ A.card ∧
      sumProductMaxCard B ≤ sumProductMaxCard A := by
  classical
  let P := A.filter fun x => 0 < x
  let Z := A.filter fun x => ¬ 0 < x
  let N := -(Z.erase 0)
  have hP : P ⊆ A := filter_subset _ _
  have hZ : Z ⊆ A := filter_subset _ _
  have hE : Z.erase 0 ⊆ A := (erase_subset _ _).trans hZ
  have hN : N.card = (Z.erase 0).card := card_neg (Z.erase 0)
  have hpart : P.card + Z.card = A.card := card_filter_add_card_filter_not (s := A) (0 < ·)
  have hZ' : Z.card ≤ N.card + 1 := by
    have hsub : Z ⊆ insert 0 (Z.erase 0) := by
      intro z hz
      by_cases he : z = 0
      · simp [he]
      · exact mem_insert_of_mem (mem_erase.mpr ⟨he, hz⟩)
    simpa [hN] using (card_le_card hsub).trans (card_insert_le (s := Z.erase 0) (a := 0))
  have mono {X Y : Finset ℝ} (h : X ⊆ Y) : sumProductMaxCard X ≤ sumProductMaxCard Y := by
    simp only [sumProductMaxCard_eq]
    exact max_le_max (card_le_card (add_subset_add h h)) (card_le_card (mul_subset_mul h h))
  by_cases h : N.card ≤ P.card
  · exact ⟨P, fun _ hx => (mem_filter.mp hx).2, by omega, card_le_card hP, mono hP⟩
  · refine ⟨N, ?_, by omega, by rw [hN]; exact card_le_card hE, ?_⟩
    · intro b hb
      have hmem := mem_erase.mp (mem_neg'.mp hb)
      exact neg_lt_zero.mp (lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hmem.2).2) hmem.1)
    · calc
        _ = sumProductMaxCard (Z.erase 0) := by
          have he : N + N = -((Z.erase 0) + (Z.erase 0)) :=
            (image_add (s := Z.erase 0) (t := Z.erase 0) (negAddMonoidHom : ℝ →+ ℝ)).symm
          simp only [sumProductMaxCard_eq, he, card_neg, N, neg_mul_neg]
        _ ≤ _ := mono hE

private lemma weight_lower_algebra {n d k b t w p s c l : ℝ}
    (hn : 0 < n) (hd : 0 ≤ d) (hk : 0 ≤ k) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hmass : n ^ 4 ≤ 4 * p * l * (d * k ^ 2))
    (hrich : n ^ 36 ≤ c * l ^ 14 * d * t ^ 2 * p ^ 8 * s ^ 16)
    (hslice : d * k ≤ 2 * n * b) (hw : b * t ≤ w) :
    n ^ 38 ≤ 16 * c * l ^ 15 * p ^ 9 * s ^ 16 * w ^ 2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  have h : d * k * t ≤ 2 * n * w := by
    calc
      _ ≤ 2 * n * b * t := mul_le_mul_of_nonneg_right hslice ht
      _ = 2 * n * (b * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  calc
    _ = n ^ 4 * n ^ 36 := by ring
    _ ≤ 4 * p * l * (d * k ^ 2) * (c * l ^ 14 * d * t ^ 2 * p ^ 8 * s ^ 16) :=
      mul_le_mul hmass hrich (by positivity) (by positivity)
    _ = 4 * c * l ^ 15 * p ^ 9 * s ^ 16 * (d * k * t) ^ 2 := by ring
    _ ≤ 4 * c * l ^ 15 * p ^ 9 * s ^ 16 * (2 * n * w) ^ 2 := by gcongr
    _ = _ := by ring

/-- There is an absolute `K > 0` such that each finite real set `S` of size at least two
admits a positive set `A` of size between `|S|/3` and `|S|` with no larger sum-product maximum.
For every `V ⊆ A` of size `v ≥ 2`, put `l = 1 + ⌊log₂ v⌋`, `p = |V * V|` and `s = |V + V|`.
Either `v^6 ≤ K p^2 l^2 s^2`, or some `b ∈ V` of weight `w` for `A, A * A` satisfies
`v^38 ≤ K l^15 p^9 s^16 w^2`. -/
public theorem exists_productWeight_lower_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Finset ℝ, 2 ≤ S.card →
      ∃ A : Finset ℝ, (∀ a ∈ A, 0 < a) ∧ S.card ≤ 3 * A.card ∧ A.card ≤ S.card ∧
        sumProductMaxCard A ≤ sumProductMaxCard S ∧ ∀ V ⊆ A, 2 ≤ V.card →
          let v : ℝ := V.card
          let l : ℝ := Nat.log 2 V.card + 1
          let p : ℝ := (V * V).card
          let s : ℝ := (V + V).card
          v ^ 6 ≤ K * p ^ 2 * l ^ 2 * s ^ 2 ∨
            ∃ b ∈ V, v ^ 38 ≤
              K * l ^ 15 * p ^ 9 * s ^ 16 * (productWeight A (A * A) b : ℝ) ^ 2 := by
  obtain ⟨C, hC, hgrid⟩ := exists_gridIncidence_bound
  let c₀ : ℝ := 256 + 2 * 1296
  let c := 16 * collisionConstant C * c₀ ^ 8
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc : 0 < c := by dsimp [c, collisionConstant]; positivity
  refine ⟨max (32 * c₀) (16 * c), by positivity, ?_⟩
  intro S hS
  obtain ⟨A, hpos, hsize, hAS, hmax⟩ := positive_set_of_large_card S hS
  refine ⟨A, hpos, hsize, hAS, hmax, ?_⟩
  intro V hVA hV
  have hv : (0 : ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have hV₀ : 0 ∉ V := fun h => (hpos _ (hVA h)).false
  rcases good_slopes_or_small hC hgrid V hV (fun x hx => hpos x (hVA hx)) with he |
    ⟨G, k, d, T, _, _, hd, hT, _, hmass, hrich, hG, hslopes, hrep⟩
  · exact Or.inl (he.trans (by gcongr; exact le_max_left _ _))
  obtain ⟨a, ha, R, hRG, hslice, hmul⟩ :=
    exists_slice_base V G (card_pos.mp (by omega)) hV₀ k hslopes
  have hs : d * k ≤ 2 * (V.card : ℝ) * R.card := by
    calc
      _ ≤ 2 * (G.card : ℝ) * k := by gcongr
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact_mod_cast Nat.mul_le_mul_left 2 hslice
  have hw := card_mul_le_productWeight A (A * A) (V * V) R (mul_subset_mul hVA hVA)
    a (hpos _ (hVA ha)).ne' (fun r hr => ⟨by
      rintro rfl
      exact hV₀ (by simpa using hmul _ hr), hVA (hmul r hr)⟩) T (fun r hr => hrep r (hRG hr))
  refine Or.inr ⟨a, ha, ?_⟩
  exact (weight_lower_algebra hv hd.le (Nat.cast_nonneg k) hT.le (Nat.cast_nonneg _)
    (by positivity) hc.le hmass hrich hs hw).trans (by gcongr; exact le_max_right _ _)

private lemma finite_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ A : Finset ℝ, 2 ≤ A.card →
      (A.card : ℝ) ^ 1558 ≤ K * (Nat.log 2 A.card + 1 : ℝ) ^ 655 *
        (sumProductMaxCard A : ℝ) ^ 1167 := by
  obtain ⟨K, hK, hbound⟩ := positive_finite_bound
  refine ⟨3 ^ 1558 * max 1 K, by positivity, ?_⟩
  intro A hA
  obtain ⟨B, hB, hsize, hBA, hM⟩ := positive_set_of_large_card A hA
  have hsize' : (A.card : ℝ) ≤ 3 * (B.card : ℝ) := by exact_mod_cast hsize
  have hlog : (Nat.log 2 B.card + 1 : ℝ) ≤ (Nat.log 2 A.card + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hBA) 1
  have hM' : (sumProductMaxCard B : ℝ) ≤ sumProductMaxCard A := by exact_mod_cast hM
  by_cases h₂ : 2 ≤ B.card
  · calc
      _ ≤ (3 * (B.card : ℝ)) ^ 1558 := pow_le_pow_left₀ (by positivity) hsize' _
      _ = 3 ^ 1558 * (B.card : ℝ) ^ 1558 := by rw [mul_pow]
      _ ≤ 3 ^ 1558 * (K * (Nat.log 2 B.card + 1 : ℝ) ^ 655 *
          (sumProductMaxCard B : ℝ) ^ 1167) :=
        mul_le_mul_of_nonneg_left (hbound B h₂ hB) (by positivity)
      _ ≤ 3 ^ 1558 * (max 1 K * (Nat.log 2 A.card + 1 : ℝ) ^ 655 *
          (sumProductMaxCard A : ℝ) ^ 1167) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul
          (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) hlog _)
            (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) hM' _) (by positivity) (by positivity)
      _ = _ := by simp only [mul_assoc]
  · have hsmall : (A.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : A.card ≤ 3)
    have hA₀ : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hA₀
    have hcard : 1 ≤ sumProductMaxCard A := by
      rw [sumProductMaxCard_eq]
      exact (card_pos.mpr ⟨x + x, add_mem_add hx hx⟩).trans_le (le_max_left _ _)
    have hcard' : (1 : ℝ) ≤ sumProductMaxCard A := by exact_mod_cast hcard
    have hlog' : (1 : ℝ) ≤ (Nat.log 2 A.card : ℝ) + 1 :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      _ ≤ (3 : ℝ) ^ 1558 := pow_le_pow_left₀ (by positivity) hsmall _
      _ ≤ 3 ^ 1558 * max 1 K := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      _ ≤ (3 ^ 1558 * max 1 K) * (Nat.log 2 A.card + 1 : ℝ) ^ 655 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog')
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hcard')

/--
**Rudnev–Stevens lower bound for the real sum-product exponent.** Let $C$ be the real
sum-product exponent: the limit inferior, as $n \to \infty$, of the least value of
$\log \max(|A + A|, |AA|) / \log |A|$ over $n$-element sets $A \subset \mathbb{R}$, where
$A + A$ and $AA$ are the sets of sums $a + b$ and products $ab$ of elements $a, b \in A$. Then
$C \ge 1558/1167$.

Rudnev and Stevens (arXiv:2005.11145, abstract) prove
$\max(|A + A|, |AA|) \ge |A|^{4/3 + 2/1167 - o(1)}$ for finite $A \subset \mathbb{R}$, and
$4/3 + 2/1167 = 1558/1167$; Optimization Problems 84b lists this bound [RuSt22].

Source: Paul Erdős and Endre Szemerédi,
On sums and products of integers, Studies in Pure Mathematics (1983), 213-218,
https://doi.org/10.1007/978-3-0348-5438-2_19; György Elekes, On the number of sums and products,
Acta Arithmetica 81 (1997), no. 4, 365-367, https://doi.org/10.4064/aa-81-4-365-367; József
Solymosi, On the number of sums and products, Bulletin of the London Mathematical Society 37
(2005), no. 4, 491-494, https://doi.org/10.1112/S0024609305004261; József Solymosi, Bounding
multiplicative energy by the sumset, Advances in Mathematics 222 (2009), no. 2, 402-408,
https://doi.org/10.1016/j.aim.2009.04.006; Misha Rudnev and Sophie Stevens, An update on the
sum-product problem, Mathematical Proceedings of the Cambridge Philosophical Society 173 (2022),
no. 2, 411-430, https://arxiv.org/abs/2005.11145; Thomas F. Bloom, A history of the sum-product
problem, https://thomasbloom.org/notes/sumproduct.html; Adam Cushman, A note on the sum-product
problem and the convex sumset problem, arXiv:2512.13849 (2025),
https://arxiv.org/abs/2512.13849; Thomas F. Bloom, Will Sawin, Carl Schildkraut, and Dmitrii
Zhelezov, The sum-product conjecture is false for real numbers, arXiv:2605.28781 (2026),
https://arxiv.org/abs/2605.28781; Optimization Problems, record 84b, Sum-product exponent for
the reals, tables of known upper and lower bounds (source commit
2c1968cd520b60f1cf3cf50749f7285e800e4e15),
https://github.com/teorth/optimizationproblems/blob/2c1968cd520b60f1cf3cf50749f7285e800e4e15/constants/84b.md.
Moved from `OpenConjectures/Combinatorics/RealSumProductExponent`.
-/
public theorem rudnevStevensLowerBound_holds : rudnevStevensLowerBound := by
  obtain ⟨K, hK, hfinite⟩ := finite_bound
  exact rudnevStevens_of_finite_bound hK hfinite

end MathlibExt.Combinatorics.RealSumProductExponentWanted

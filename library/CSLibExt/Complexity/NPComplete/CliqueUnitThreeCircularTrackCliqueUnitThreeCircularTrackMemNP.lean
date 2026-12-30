/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrackDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Tactic.Positivity

/-!
# Clique on unit three-circular track graphs belongs to NP

The certificate gives integer arc coordinates for the vertices incident to edges and lists
the vertices of a clique. A bounded rational solution of the arc inequalities yields
coordinates of polynomial bit length. When isolated vertices are present, a gap on each track
leaves room to extend the representation. The verifier checks the coordinates and the clique
against the encoded edge list in polynomial time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack

open scoped Matrix

open CliqueUnitThreeTrack (CliqueUnitThreeTrackInstance Graph CliqueUnitThreeTrackFeasible)

private def arc (c a ℓ : ℝ) : Set (AddCircle c) :=
  ((↑) : ℝ → AddCircle c) '' Set.Icc a (a + ℓ)

private theorem arc_congr {c a b ℓ : ℝ} (h : (a : AddCircle c) = b) :
    arc c a ℓ = arc c b ℓ := by
  have forward : ∀ {u v : ℝ}, (u : AddCircle c) = v → arc c u ℓ ⊆ arc c v ℓ := by
    rintro u v h' _ ⟨x, hx, rfl⟩
    refine ⟨v + (x - u), ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    rw [AddCircle.coe_add, ← h', ← AddCircle.coe_add]
    congr 1
    ring
  exact Set.Subset.antisymm (forward h) (forward h.symm)

private def near {R : Type*} [LE R] [Add R] (c ℓ a b : R) : Prop :=
  (a ≤ b + ℓ ∧ b ≤ a + ℓ) ∨ c + a ≤ b + ℓ ∨ c + b ≤ a + ℓ

private theorem meet_iff {c ℓ a b : ℝ} (hc : 0 < c) (hℓ : 0 ≤ ℓ)
    (ha : 0 ≤ a) (ha' : a < c) (hb : 0 ≤ b) (hb' : b < c) :
    (arc c a ℓ ∩ arc c b ℓ).Nonempty ↔ near c ℓ a b := by
  constructor
  · rintro ⟨p, ⟨x, hx, rfl⟩, y, hy, heq⟩
    have hz : ((y - x : ℝ) : AddCircle c) = 0 := by
      rw [AddCircle.coe_sub, heq, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff c).mp hz
    rw [zsmul_eq_mul] at hk
    by_cases h0 : k = 0
    · subst k
      simp at hk
      exact Or.inl ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
    · rcases lt_or_gt_of_ne h0 with hn | hp
      · have h : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hmul := mul_le_mul_of_nonneg_right h hc.le
        exact Or.inr (Or.inr (by linarith [hx.2, hy.1]))
      · have h : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hmul := mul_le_mul_of_nonneg_right h hc.le
        exact Or.inr (Or.inl (by linarith [hx.1, hy.2]))
  · rintro (⟨h₁, h₂⟩ | h | h)
    · refine ⟨(↑(max a b) : AddCircle c), ⟨_, ⟨le_max_left _ _, ?_⟩, rfl⟩,
        _, ⟨le_max_right _ _, ?_⟩, rfl⟩
      · exact max_le (by linarith) h₂
      · exact max_le h₁ (by linarith)
    · refine ⟨(a : AddCircle c), ⟨a, ⟨le_rfl, by linarith⟩, rfl⟩,
        a + c, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period _ _⟩
    · refine ⟨(b : AddCircle c), ⟨b + c, ⟨by linarith, by linarith⟩,
        AddCircle.coe_add_period _ _⟩, b, ⟨le_rfl, by linarith⟩, rfl⟩

private theorem representative {c : ℝ} (hc : 0 < c) (s x : ℝ) :
    ∃ y, s ≤ y ∧ y < s + c ∧ (y : AddCircle c) = x := by
  let instPositivePeriod : Fact (0 < c) := ⟨hc⟩
  let y := AddCircle.equivIco c s (x : AddCircle c)
  exact ⟨y, y.property.1, y.property.2, AddCircle.coe_equivIco⟩

private theorem meet_rescale {c ℓ a b : ℝ} (h : 0 < ℓ) :
    near (c / ℓ) (1 : ℝ) (a / ℓ) (b / ℓ) ↔ near c ℓ a b := by
  have aux (x y : ℝ) : x / ℓ ≤ y / ℓ + 1 ↔ x ≤ y + ℓ := by
    rw [← div_self h.ne', ← add_div, div_le_div_iff_of_pos_right h]
  simp only [near, ← add_div, aux]

private theorem meet_translate {c ℓ a b t : ℝ} :
    (arc c (a - t) ℓ ∩ arc c (b - t) ℓ).Nonempty ↔
      (arc c a ℓ ∩ arc c b ℓ).Nonempty := by
  have move : ∀ u v d : ℝ, (arc c u ℓ ∩ arc c v ℓ).Nonempty →
      (arc c (u + d) ℓ ∩ arc c (v + d) ℓ).Nonempty := by
    rintro u v d ⟨z, ⟨x, hx, rfl⟩, y, hy, heq⟩
    refine ⟨(x + d : ℝ), ⟨x + d, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩,
      y + d, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [AddCircle.coe_add, AddCircle.coe_add, heq]
  constructor
  · intro h
    simpa using move (a - t) (b - t) t h
  · intro h
    simpa only [← sub_eq_add_neg] using move a b (-t) h

private theorem near_of_gap {c ℓ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a + ℓ < c) (hb' : b + ℓ < c) :
    near c ℓ a b ↔ a ≤ b + ℓ ∧ b ≤ a + ℓ := by
  unfold near
  have h₁ : ¬c + a ≤ b + ℓ := by linarith
  have h₂ : ¬c + b ≤ a + ℓ := by linarith
  simp only [h₁, h₂, or_false]

open scoped Classical in
private theorem sparse_coordinates {n : ℕ} {G : SimpleGraph (Fin n)}
    (s : Finset (Fin n)) (hs : ∀ u v, G.Adj u v → u ∈ s ∧ v ∈ s)
    (hG : IsUnitCircularTrackGraph 3 G) :
    ∃ (c : Fin 3 → ℝ) (a : s → Fin 3 → ℝ), (∀ j, 0 < c j) ∧
      (∀ u j, 0 ≤ a u j ∧ a u j < c j) ∧
      (s ≠ Finset.univ → ∀ u j, a u j + 1 < c j) ∧
      ∀ u v : s, u ≠ v → (G.Adj u v ↔ ∃ j, near (c j) 1 (a u j) (a v j)) := by
  obtain ⟨c, l, hc, hG⟩ := hG
  let cut : Fin 3 → ℝ := if h : ∃ p : Fin n, p ∉ s then l h.choose else fun _ => 0
  have hn (u : Fin n) (j : Fin 3) :
      ∃ a, 0 ≤ a ∧ a < c j ∧ (a : AddCircle (c j)) = l u j - cut j := by
    simpa using representative (hc j) 0 (l u j - cut j)
  choose a ha ha' haeq using hn
  have hnear (u v : Fin n) (j : Fin 3) :
      near (c j) 1 (a u j) (a v j) ↔
        (arc (c j) (l u j) 1 ∩ arc (c j) (l v j) 1).Nonempty := by
    rw [← meet_iff (hc j) zero_le_one (ha u j) (ha' u j) (ha v j) (ha' v j),
      arc_congr (haeq u j), arc_congr (haeq v j), meet_translate]
  refine ⟨c, fun u => a u, hc, fun u j => ⟨ha u j, ha' u j⟩, ?_, ?_⟩
  · intro hproper u j
    have hp : ∃ p : Fin n, p ∉ s := by
      by_contra! h
      exact hproper (Finset.eq_univ_of_forall h)
    let p := hp.choose
    have hps : p ∉ s := hp.choose_spec
    have hpu : (u : Fin n) ≠ p := fun h => hps (h ▸ u.property)
    have hcut : cut j = l p j := by
      unfold cut
      rw [dite_eq_left hp]
    have hpzero : (a p j : AddCircle (c j)) = (0 : ℝ) := by
      rw [haeq, hcut, sub_self, AddCircle.coe_zero]
    let instPositivePeriod : Fact (0 < c j) := ⟨hc j⟩
    have hpval : a p j = 0 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
        ⟨ha p j, by simpa using ha' p j⟩ ⟨le_rfl, by simpa using hc j⟩).mp hpzero
    by_contra! h
    have hm : near (c j) 1 (a u j) (a p j) := by
      rw [hpval]
      exact Or.inr (Or.inr (by linarith))
    exact hps (hs _ _ ((hG u p hpu).mpr ⟨j, (hnear u p j).mp hm⟩)).2
  · intro u v huv
    exact (hG u v (fun h => huv (Subtype.ext h))).trans
      (exists_congr fun j => (hnear u v j).symm)

open scoped Classical in
private theorem extend_coordinates {n : ℕ} {G : SimpleGraph (Fin n)}
    (s : Finset (Fin n)) (hs : ∀ u v, G.Adj u v → u ∈ s ∧ v ∈ s)
    {c ℓ : Fin 3 → ℝ} {a : s → Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hℓ : ∀ j, 0 < ℓ j)
    (ha : ∀ u j, 0 ≤ a u j ∧ a u j < c j)
    (hgap : s ≠ Finset.univ → ∀ u j, a u j + ℓ j < c j)
    (hG : ∀ u v : s, u ≠ v → (G.Adj u v ↔ ∃ j, near (c j) (ℓ j) (a u j) (a v j))) :
    IsUnitCircularTrackGraph 3 G := by
  let C (j : Fin 3) := if s = Finset.univ then c j else c j + 2 * (n + 1) * ℓ j
  let A (u : Fin n) (j : Fin 3) :=
    if h : u ∈ s then a ⟨u, h⟩ j else c j + 2 * (u.val + 1) * ℓ j
  have hC (j) : 0 < C j := by
    have := hc j
    have := hℓ j
    unfold C
    split <;> positivity
  have hn (u : Fin n) : (u.val : ℝ) < n := by exact_mod_cast u.isLt
  have hA (u j) : 0 ≤ A u j ∧ A u j < C j := by
    have h₁ := hc j
    have h₂ := hℓ j
    by_cases hu : u ∈ s
    · obtain ⟨h₃, h₄⟩ := ha ⟨u, hu⟩ j
      simp only [A, dite_eq_left hu, C]
      split
      · exact ⟨h₃, h₄⟩
      · exact ⟨h₃, h₄.trans_le (le_add_of_nonneg_right (by positivity))⟩
    · have hne : s ≠ Finset.univ := fun he => hu (he ▸ Finset.mem_univ u)
      simp only [A, dite_eq_right hu, C, ite_eq_right hne]
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_pos (sub_pos.mpr (hn u)) h₂]
  have noWrap (hproper : s ≠ Finset.univ) (u j) : A u j + ℓ j < C j := by
    have h₂ := hℓ j
    by_cases hu : u ∈ s
    · simp only [A, dite_eq_left hu, C, ite_eq_right hproper]
      exact (hgap hproper ⟨u, hu⟩ j).trans_le (le_add_of_nonneg_right (by positivity))
    · simp only [A, dite_eq_right hu, C, ite_eq_right hproper]
      have h₃ : (u.val : ℝ) + 1 ≤ n := by exact_mod_cast u.isLt
      nlinarith [mul_nonneg (sub_nonneg.mpr h₃) h₂.le]
  have hrel (u v : Fin n) (hne : u ≠ v) :
      G.Adj u v ↔ ∃ j, near (C j) (ℓ j) (A u j) (A v j) := by
    by_cases hu : u ∈ s
    · by_cases hv : v ∈ s
      · refine (hG ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))).trans
          (exists_congr fun j => ?_)
        by_cases he : s = Finset.univ
        · simp [C, A, he]
        · rw [near_of_gap (hA u j).1 (hA v j).1 (noWrap he u j) (noWrap he v j),
            near_of_gap (ha ⟨u, hu⟩ j).1 (ha ⟨v, hv⟩ j).1
              (hgap he ⟨u, hu⟩ j) (hgap he ⟨v, hv⟩ j)]
          simp only [A, dite_eq_left hu, dite_eq_left hv]
      · have he : s ≠ Finset.univ := fun he => hv (he ▸ Finset.mem_univ v)
        refine iff_of_false (fun h => hv (hs _ _ h).2) ?_
        rintro ⟨j, hj⟩
        have h := ((near_of_gap (hA u j).1 (hA v j).1 (noWrap he u j) (noWrap he v j)).mp hj).2
        simp only [A, dite_eq_left hu, dite_eq_right hv] at h
        have hc' := hgap he ⟨u, hu⟩ j
        have hp : 0 < 2 * ((v.val : ℝ) + 1) * ℓ j := by have := hℓ j; positivity
        linarith
    · have he : s ≠ Finset.univ := fun he => hu (he ▸ Finset.mem_univ u)
      refine iff_of_false (fun h => hu (hs _ _ h).1) ?_
      rintro ⟨j, hj⟩
      have h := (near_of_gap (hA u j).1 (hA v j).1 (noWrap he u j) (noWrap he v j)).mp hj
      by_cases hv : v ∈ s
      · simp only [A, dite_eq_right hu, dite_eq_left hv] at h
        have hc' := hgap he ⟨v, hv⟩ j
        have hp : 0 < 2 * ((u.val : ℝ) + 1) * ℓ j := by have := hℓ j; positivity
        linarith [h.1]
      · simp only [A, dite_eq_right hu, dite_eq_right hv] at h
        have h₂ := hℓ j
        rcases lt_or_gt_of_ne (fun e : u.val = v.val => hne (Fin.ext e)) with hlt | hgt
        · have hlt' : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast hlt
          nlinarith [h.2, mul_nonneg (sub_nonneg.mpr hlt') h₂.le]
        · have hgt' : (v.val : ℝ) + 1 ≤ u.val := by exact_mod_cast hgt
          nlinarith [h.1, mul_nonneg (sub_nonneg.mpr hgt') h₂.le]
  refine ⟨fun j => C j / ℓ j, fun u j => A u j / ℓ j,
    fun j => div_pos (hC j) (hℓ j), fun u v huv => (hrel u v huv).trans ?_⟩
  refine exists_congr fun j => ?_
  exact (meet_rescale (hℓ j)).symm.trans
    (meet_iff (div_pos (hC j) (hℓ j)) zero_le_one
      (div_nonneg (hA u j).1 (hℓ j).le) (div_lt_div_of_pos_right (hA u j).2 (hℓ j))
      (div_nonneg (hA v j).1 (hℓ j).le) (div_lt_div_of_pos_right (hA v j).2 (hℓ j))).symm

private theorem bounded_integral_solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℤ) (b : κ → ℤ) (B : ℕ)
    (hA : ∀ k i, |A k i| ≤ 2 ^ B) (hb : ∀ k, |b k| ≤ 2 ^ B)
    {x : ι → ℝ} (hx : 0 ≤ x)
    (hAx : (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun k => (b k : ℝ)) :
    ∃ (D : ℕ) (z : ι → ℕ), 0 < D ∧
      (∀ k, ∑ i, A k i * (z i : ℤ) = (D : ℤ) * b k) ∧
      ∀ i, (z i).size ≤ (Fintype.card ι + Fintype.card κ + B + 2) ^ 2 * (Fintype.card ι + 1) := by
  obtain ⟨q, hq, heq, hsize⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le A b B hA hb hx hAx
  let M := (Fintype.card ι + Fintype.card κ + B + 2) ^ 2
  let D := ∏ i, (q i).den
  let z (i : ι) := (q i).num.natAbs * (D / (q i).den)
  have hD : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  have hz (i : ι) : (z i : ℚ) = (D : ℚ) * q i := by
    have hd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have he : (↑(D / (q i).den) : ℚ) * (q i).den = D := by
      exact_mod_cast Nat.div_mul_cancel hd
    change (↑((q i).num.natAbs * (D / (q i).den)) : ℚ) = _
    rw [Nat.cast_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq i))]
    calc
      ((q i).num : ℚ) * ↑(D / (q i).den) = (D : ℚ) * ((q i).num / (q i).den) := by
        rw [← mul_div_assoc]
        apply (eq_div_iff (by exact_mod_cast (q i).den_ne_zero : ((q i).den : ℚ) ≠ 0)).mpr
        rw [mul_assoc, he, mul_comm]
      _ = (D : ℚ) * q i := by rw [Rat.num_div_den]
  refine ⟨D, z, hD, ?_, ?_⟩
  · intro k
    have hk := congrFun heq k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hk
    exact_mod_cast (calc
      ∑ i, (A k i : ℚ) * (z i : ℚ) = (D : ℚ) * ∑ i, (A k i : ℚ) * q i := by
        simp only [hz, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (D : ℚ) * b k := by rw [hk])
  · intro i
    have hd : D ≤ 2 ^ (M * Fintype.card ι) := by
      calc
        D ≤ ∏ _ : ι, 2 ^ M :=
          Finset.prod_le_prod fun j _ => (Nat.size_le.mp (hsize j).2).le
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    have hi := Nat.size_le.mp (hsize i).1
    apply Nat.size_le.mpr
    rw [Nat.mul_succ, pow_add]
    rw [mul_comm (2 ^ (M * Fintype.card ι))]
    exact (Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans hd)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hi (by positivity))

open scoped Classical in
private theorem bounded_comparisons {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L R : κ → ι × ι) (strict : κ → Prop)
    (x : ι → ℝ) (hx : 0 ≤ x)
    (h : ∀ k, if strict k then x (L k).1 + x (L k).2 < x (R k).1 + x (R k).2
      else x (L k).1 + x (L k).2 ≤ x (R k).1 + x (R k).2) :
    ∃ z : ι → ℕ,
      (∀ k, if strict k then z (L k).1 + z (L k).2 < z (R k).1 + z (R k).2
        else z (L k).1 + z (L k).2 ≤ z (R k).1 + z (R k).2) ∧
      ∀ i, (z i).size ≤ (Fintype.card ι + 2 * Fintype.card κ + 3) ^ 2 *
        (Fintype.card ι + Fintype.card κ + 1) := by
  let δ (k : κ) := x (R k).1 + x (R k).2 - (x (L k).1 + x (L k).2)
  let b (k : κ) : ℤ := if strict k then 1 else 0
  let factor (k : κ) : ℝ := max 1 (if strict k then (δ k)⁻¹ else 1)
  let t : ℝ := (∑ k : κ, factor k) + 1
  have hf (k : κ) : 0 ≤ factor k := zero_le_one.trans (le_max_left _ _)
  have hsum : 0 ≤ ∑ k : κ, factor k := Finset.sum_nonneg fun k _ => hf k
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ (k : κ) : (b k : ℝ) ≤ t * δ k := by
    by_cases hk : strict k
    · have hp : 0 < δ k := sub_pos.mpr (by simpa only [ite_eq_left hk] using h k)
      have hle : (δ k)⁻¹ ≤ t := by
        have hkf : (δ k)⁻¹ ≤ factor k := by simp [factor, hk]
        have hkSum : factor k ≤ ∑ j : κ, factor j :=
          Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ k)
        exact hkf.trans (hkSum.trans (le_add_of_nonneg_right zero_le_one))
      simpa only [b, ite_eq_left hk, Int.cast_one, inv_mul_cancel₀ hp.ne'] using
        mul_le_mul_of_nonneg_right hle hp.le
    · have hp : 0 ≤ δ k := sub_nonneg.mpr (by simpa only [ite_eq_right hk] using h k)
      simpa only [b, ite_eq_right hk, Int.cast_zero] using mul_nonneg ht.le hp
  let A : Matrix κ (ι ⊕ κ) ℤ := fun k j => match j with
    | .inl i =>
      (if (R k).1 = i then 1 else 0) + (if (R k).2 = i then 1 else 0) -
        ((if (L k).1 = i then 1 else 0) + (if (L k).2 = i then 1 else 0))
    | .inr r => if k = r then -1 else 0
  have hA : ∀ k j, |A k j| ≤ 2 ^ 1 := by
    intro k j
    cases j <;> simp only [A, pow_one] <;> split_ifs <;> decide
  have hb : ∀ k, |b k| ≤ 2 ^ 1 := by
    intro k
    unfold b
    split <;> decide
  let X : ι ⊕ κ → ℝ := Sum.elim (fun i => t * x i) (fun k => t * δ k - b k)
  have hX : 0 ≤ X := by
    rintro (i | k)
    · exact mul_nonneg ht.le (hx i)
    · exact sub_nonneg.mpr (htδ k)
  have hform {F : Type} [CommRing F] (y : ι ⊕ κ → F) (k : κ) :
      ∑ j, (A k j : F) * y j =
        y (.inl (R k).1) + y (.inl (R k).2) -
          (y (.inl (L k).1) + y (.inl (L k).2)) - y (.inr k) := by
    simp only [A, Fintype.sum_sum_type, Int.cast_sub, Int.cast_add, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [apply_ite (Int.cast : ℤ → F), Int.cast_one, Int.cast_zero, Int.cast_neg, ite_mul,
      one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_eq_add_neg]
  have hAX : (A.map (Int.cast : ℤ → ℝ)) *ᵥ X = fun k => (b k : ℝ) := by
    funext k
    change ∑ j, (A k j : ℝ) * X j = (b k : ℝ)
    rw [hform X k]
    dsimp [X, δ]
    ring
  obtain ⟨D, z, hD, hz, hs⟩ := bounded_integral_solution A b 1 hA hb hX hAX
  refine ⟨fun i => z (.inl i), ?_, fun i => ?_⟩
  · intro k
    have hz' := hz k
    have hf := hform (fun j => (z j : ℤ)) k
    simp only [Int.cast_id] at hf
    rw [hf] at hz'
    have hd : (0 : ℤ) < D := by exact_mod_cast hD
    by_cases hk : strict k <;>
      simp only [b, hk, ite_true, ite_false, mul_one, mul_zero] at hz' ⊢ <;> omega
  · simpa only [Fintype.card_sum, Nat.add_assoc, two_mul, Nat.add_left_comm, Nat.add_comm,
      Nat.reduceAdd] using hs (.inl i)

private def coordinateBound {R : Type*} [Semiring R] (m : R) : R :=
  (m + 2 * (m * m * (m * m)) + 3) ^ 2 * (m + m * m * (m * m) + 1)

open scoped Classical in
private theorem discretize {ι : Type*} [Fintype ι] (o : ι) (x : ι → ℝ)
    (hx : 0 ≤ x) (ho : x o = 0) :
    ∃ z : ι → ℕ, z o = 0 ∧ (∀ i, (z i).size ≤ coordinateBound (Fintype.card ι)) ∧
      ∀ a b c d, (z a + z b ≤ z c + z d ↔ x a + x b ≤ x c + x d) := by
  let P := ι × ι
  let eval (p : P) := x p.1 + x p.2
  let good (p : P × P) := eval p.1 ≤ eval p.2
  let L (p : P × P) := if good p then p.1 else p.2
  let R (p : P × P) := if good p then p.2 else p.1
  obtain ⟨y, hy, hsz⟩ := bounded_comparisons L R (fun p => ¬ good p) x hx (by
    intro p
    by_cases h : good p
    · have hh : eval p.1 ≤ eval p.2 := h
      simpa only [L, R, h, ite_true, not_true_eq_false, ite_false, eval] using hh
    · simpa only [L, R, h, ite_false, not_false_eq_true, ite_true] using lt_of_not_ge h)
  have hy' (a b c d : ι) : y a + y b ≤ y c + y d ↔ x a + x b ≤ x c + x d := by
    have h := hy ((a, b), (c, d))
    by_cases hp : good ((a, b), (c, d))
    · simp only [L, R, hp, ite_true, not_true_eq_false, ite_false] at h
      exact iff_of_true h hp
    · simp only [L, R, hp, ite_false, not_false_eq_true, ite_true] at h
      exact iff_of_false (not_le.mpr h) hp
  have hy0 (i : ι) : y o ≤ y i := by
    have h := (hy' o o i o).mpr (by simpa [ho] using hx i)
    omega
  refine ⟨fun i => y i - y o, Nat.sub_self _, fun i => ?_, fun a b c d => ?_⟩
  · have hdim := hsz i
    simp only [P, Fintype.card_prod, coordinateBound] at hdim ⊢
    exact Nat.size_le.mpr ((Nat.sub_le ..).trans_lt (Nat.size_le.mp hdim))
  · have := hy0 a
    have := hy0 b
    have := hy0 c
    have := hy0 d
    change y a - y o + (y b - y o) ≤ y c - y o + (y d - y o) ↔ _
    rw [← hy' a b c d]
    omega

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Triple (α : Type) := α × α × α
private abbrev Tracks := Triple (ℕ × ℕ)
private abbrev Row := ℕ × Triple ℕ
private abbrev Certificate := Tracks × List Row × List ℕ
private abbrev Input := CliqueUnitThreeTrackInstance × Certificate

private def edgeOK (n : ℕ) (es : List (ℕ × ℕ)) :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ e.swap ∉ es

private theorem checkEdgeOK : Checks (fun q : Input => edgeOK q.1.1 q.1.2.1) := by
  have h (n : ℕ) (es : List (ℕ × ℕ)) :
      GraphColoring.Verification.ok n n es es = true ↔ edgeOK n es :=
    ⟨fun h => (GraphColoring.Verification.sound h).1, InducedPath.ok_self (K := n)⟩
  have i := (Reads.self (α := Input)).fst
  simpa only [h] using Checks.colour i.fst i.snd.fst i.snd.fst

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u, v) ∈ es ∨ (v, u) ∈ es

private theorem checkAdj {α : Type} [BitstringEncoding α] {es : α → List (ℕ × ℕ)}
    {u v : α → ℕ} (he : Reads es) (hu : Reads u) (hv : Reads v) :
    Checks (fun a => adj (es a) (u a) (v a)) :=
  (Checks.edge he hu hv).or (Checks.edge he hv hu)

private def tripleAt {α : Type} (t : Triple α) (j : Fin 3) : α :=
  match j with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

private def tripleOf {α : Type} (f : Fin 3 → α) : Triple α := (f 0, f 1, f 2)

@[simp] private theorem tripleAt_of {α : Type} (f : Fin 3 → α) (j : Fin 3) :
    tripleAt (tripleOf f) j = f j := by fin_cases j <;> rfl

private theorem readTrack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {t : α → Triple β} (ht : Reads t) (j : Fin 3) : Reads (fun a => tripleAt (t a) j) := by
  fin_cases j
  · exact ht.fst
  · exact ht.snd.fst
  · exact ht.snd.snd

private def coordsOK (t : Tracks) (rs : List Row) (dense : Prop) (es : List (ℕ × ℕ)) :=
  (∀ j, 0 < (tripleAt t j).1 ∧ 0 < (tripleAt t j).2) ∧
  (∀ r ∈ rs, ∀ j, tripleAt r.2 j < (tripleAt t j).1 ∧
    (dense ∨ tripleAt r.2 j + (tripleAt t j).2 < (tripleAt t j).1)) ∧
  ∀ r ∈ rs, ∀ s ∈ rs, r.1 ≠ s.1 →
    (adj es r.1 s.1 ↔ ∃ j, near (tripleAt t j).1 (tripleAt t j).2
      (tripleAt r.2 j) (tripleAt s.2 j))

private theorem checkTracks {α : Type} [BitstringEncoding α] {p : α → Fin 3 → Prop}
    (h : ∀ j, Checks (fun a => p a j)) : Checks (fun a => ∀ j, p a j) := by
  simpa [Fin.forall_fin_succ] using (h 0).and ((h 1).and (h 2))

private theorem checkSomeTrack {α : Type} [BitstringEncoding α] {p : α → Fin 3 → Prop}
    (h : ∀ j, Checks (fun a => p a j)) : Checks (fun a => ∃ j, p a j) := by
  simpa [Fin.exists_fin_succ] using (h 0).or ((h 1).or (h 2))

private theorem checkNear {α : Type} [BitstringEncoding α] {c ℓ a b : α → ℕ}
    (hc : Reads c) (hℓ : Reads ℓ) (ha : Reads a) (hb : Reads b) :
    Checks (fun q => near (c q) (ℓ q) (a q) (b q)) := by
  have a' := Decoded.Readable.add ha hℓ
  have b' := Decoded.Readable.add hb hℓ
  exact Checks.or (Checks.and (Decoded.Test.le ha b') (Decoded.Test.le hb a'))
    (Checks.or (Decoded.Test.le (Decoded.Readable.add hc ha) b')
      (Decoded.Test.le (Decoded.Readable.add hc hb) a'))

private theorem checkCoords : Checks (fun q : Input =>
    coordsOK q.2.1 q.2.2.1 (q.1.1 = q.2.2.1.length) q.1.2.1) := by
  have q := Reads.self (α := Input)
  have ht := q.snd.fst
  have hr := q.snd.snd.fst
  unfold coordsOK
  apply Checks.and
  · apply checkTracks
    intro j
    exact (Checks.lt (Reads.const 0) (readTrack ht j).fst).and
      (Checks.lt (Reads.const 0) (readTrack ht j).snd)
  apply Checks.and
  · apply Checks.all hr
    apply checkTracks
    intro j
    have t := readTrack (ht.lift (γ := Row)) j
    have a := readTrack (Reads.self (α := Input × Row)).snd.snd j
    apply Checks.and (Checks.lt a t.fst)
    apply Checks.or
    · simpa only [eq_comm] using Checks.lengthEq (hr.lift (γ := Row)) q.fst.fst.lift
    · exact Checks.lt (Decoded.Readable.add a t.snd) t.fst
  apply Checks.all hr
  apply Checks.all hr.lift
  have r := (Reads.self (α := (Input × Row) × Row)).fst.snd
  have s := (Reads.self (α := (Input × Row) × Row)).snd
  apply Checks.imp (Checks.eq r.fst s.fst).not
  have ha := checkAdj q.fst.snd.fst.lift.lift r.fst s.fst
  have hb : Checks (fun z : (Input × Row) × Row => ∃ j,
      near (tripleAt z.1.1.2.1 j).1 (tripleAt z.1.1.2.1 j).2
        (tripleAt z.1.2.2 j) (tripleAt z.2.2 j)) := by
    apply checkSomeTrack
    intro j
    have t := (readTrack ht j).lift (γ := Row)
    exact checkNear t.fst.lift t.snd.lift (readTrack r.snd j) (readTrack s.snd j)
  simpa only [iff_iff_implies_and_implies] using (ha.imp hb).and (hb.imp ha)

private def cliqueWitness (n k : ℕ) (edges : List (ℕ × ℕ)) (vs : List ℕ) : Prop :=
  (vs.Pairwise (· < ·) ∧ ∀ v ∈ vs, v < n) ∧ k ≤ vs.length ∧
    ∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → adj edges u v

private def certifies (i : CliqueUnitThreeTrackInstance) (w : Certificate) : Prop :=
  let (n, es, k) := i
  let (t, rs, cs) := w
  edgeOK n es ∧ (0 < k ∧ k ≤ n) ∧
  (rs.Pairwise (fun a b => a.1 < b.1) ∧ ∀ r ∈ rs, r.1 < n) ∧
  cliqueWitness n k es cs ∧
  (∀ e ∈ es, e.1 ∈ rs.map Prod.fst ∧ e.2 ∈ rs.map Prod.fst) ∧
  coordsOK t rs (n = rs.length) es

private theorem checkCertificate : Checks (fun q : Input => certifies q.1 q.2) := by
  have q := Reads.self (α := Input)
  have hn := q.fst.fst
  have he := q.fst.snd.fst
  have hk := q.fst.snd.snd
  have hr := q.snd.snd.fst
  have hc := q.snd.snd.snd
  unfold certifies cliqueWitness
  apply Checks.and checkEdgeOK
  apply Checks.and ((Checks.lt (Reads.const 0) hk).and (Decoded.Test.le hk hn))
  apply Checks.and
  · apply Checks.and
    · exact MinimumSpanningTreeDeletingKEdges.Reads.pairwise (s := fun r s : Row => r.1 < s.1)
        hr (Checks.lt Reads.self.fst.fst Reads.self.snd.fst)
    apply Checks.all hr
    exact Checks.lt Reads.self.snd.fst hn.lift
  apply Checks.and
  · apply Checks.and
    · apply Checks.and
      · exact MinimumSpanningTreeDeletingKEdges.Reads.pairwise (s := (· < ·)) hc
          (Checks.lt Reads.self.fst Reads.self.snd)
      apply Checks.all hc
      exact Checks.lt Reads.self.snd hn.lift
    apply Checks.and (Decoded.Test.le hk (Decoded.Readable.len hc))
    apply Checks.all hc
    apply Checks.all hc.lift
    exact (Checks.eq Reads.self.fst.snd Reads.self.snd).not.imp
      (checkAdj he.lift.lift Reads.self.fst.snd Reads.self.snd)
  apply Checks.and _ checkCoords
  apply Checks.all he
  simp only [List.mem_map]
  apply Checks.and <;> apply Checks.any hr.lift
  · exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst
  · exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd

private theorem in_graph {i : CliqueUnitThreeTrackInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ adj i.2.1 u.val v.val := Iff.rfl

private theorem cast_near (c l a b : ℕ) :
    near (c : ℝ) (l : ℝ) (a : ℝ) (b : ℝ) ↔ near c l a b := by
  unfold near
  norm_cast

private theorem card_map_of_order {α : Type} (f : α → ℕ) {xs : List α}
    (hx : xs.Pairwise (fun a b => f a < f b)) : (xs.map f).toFinset.card = xs.length := by
  have hn : (xs.map f).Nodup :=
    (hx.map f (fun a b hab => hab)).imp (fun h => h.ne)
  rw [List.toFinset_card_of_nodup hn, List.length_map]

private def vertices {n : ℕ} (us : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val ∈ us)

@[simp] private theorem mem_vertices {n : ℕ} (us : List ℕ) (v : Fin n) :
    v ∈ vertices us ↔ v.val ∈ us := by simp [vertices]

private theorem vertices_card {n : ℕ} {us : List ℕ}
    (hs : ∀ u ∈ us, u < n) : (vertices (n := n) us).card = us.toFinset.card := by
  have h : (vertices (n := n) us).map Fin.valEmbedding = us.toFinset := by
    ext u
    simp only [Finset.mem_map, Fin.valEmbedding_apply, mem_vertices, List.mem_toFinset]
    exact ⟨fun ⟨v, hv, he⟩ => he ▸ hv, fun hu => ⟨⟨u, hs u hu⟩, hu, rfl⟩⟩
  rw [← h, Finset.card_map]

private theorem certificate_sound {i : CliqueUnitThreeTrackInstance} {w : Certificate}
    (h : certifies i w) : WellFormed i ∧ CliqueUnitThreeTrackFeasible i := by
  obtain ⟨t, rs, cs⟩ := w
  obtain ⟨he, hk, hr, ⟨hs, hcard, hcl⟩, hends, hpos, hcoord, hnear⟩ := h
  let s : Finset (Fin i.1) := vertices (rs.map Prod.fst)
  have hacts (u v : Fin i.1) (h : (Graph i).Adj u v) : u ∈ s ∧ v ∈ s := by
    rcases (in_graph.mp h).2 with h | h
    · exact (hends _ h).imp (mem_vertices _ _).mpr (mem_vertices _ _).mpr
    · exact (hends _ h).symm.imp (mem_vertices _ _).mpr (mem_vertices _ _).mpr
  have hfind (u : s) : ∃ r ∈ rs, r.1 = (u.val : ℕ) :=
    List.mem_map.mp ((mem_vertices _ _).mp u.property)
  choose r hrmem hrkey using hfind
  refine ⟨⟨he, ?_, hk⟩, vertices cs, ?_, ?_⟩
  · refine extend_coordinates s hacts
      (c := fun j => ((tripleAt t j).1 : ℕ)) (ℓ := fun j => ((tripleAt t j).2 : ℕ))
      (a := fun u j => (tripleAt (r u).2 j : ℕ)) (fun j => by exact_mod_cast (hpos j).1)
      (fun j => by exact_mod_cast (hpos j).2) (fun u j => ⟨by positivity, ?_⟩) ?_ ?_
    · exact_mod_cast (hcoord _ (hrmem u) j).1
    · intro hproper u j
      have hh : i.1 ≠ rs.length := by
        intro hEq
        apply hproper
        apply s.card_eq_iff_eq_univ.mp
        rw [vertices_card (fun v hv => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
          exact hr.2 _ ha), card_map_of_order Prod.fst hr.1, ← hEq, Fintype.card_fin]
      exact_mod_cast ((hcoord _ (hrmem u) j).2.resolve_left hh)
    · intro u v huv
      have hn : (u.val : Fin i.1) ≠ v.val := fun h => huv (Subtype.ext h)
      have hkey : (r u).1 ≠ (r v).1 := by
        rw [hrkey, hrkey]
        exact fun h => hn (Fin.ext h)
      rw [in_graph, and_iff_right hn]
      simpa only [hrkey, ← cast_near] using hnear _ (hrmem u) _ (hrmem v) hkey
  · have hc : cs.toFinset.card = cs.length := by
      simpa only [List.map_id] using card_map_of_order id hs.1
    rwa [vertices_card hs.2, hc]
  · intro u hu v hv huv
    exact in_graph.mpr ⟨huv, hcl _ ((mem_vertices _ _).mp hu) _ ((mem_vertices _ _).mp hv)
      (fun h => huv (Fin.ext h))⟩

private theorem one_track {ι : Type*} [Fintype ι] {c : ℝ} {a : ι → ℝ} (hc : 0 < c)
    (ha : ∀ i, 0 ≤ a i ∧ a i < c) :
    ∃ (C L : ℕ) (A : ι → ℕ), 0 < C ∧ 0 < L ∧
      (∀ i, A i < C ∧ (a i + 1 < c → A i + L < C)) ∧
      (∀ i j, near C L (A i) (A j) ↔ near c 1 (a i) (a j)) ∧
      C.size ≤ coordinateBound (3 + Fintype.card ι) ∧
      L.size ≤ coordinateBound (3 + Fintype.card ι) ∧
      ∀ i, (A i).size ≤ coordinateBound (3 + Fintype.card ι) := by
  let o : Fin 3 ⊕ ι := .inl 0
  let k : Fin 3 ⊕ ι := .inl 1
  let l : Fin 3 ⊕ ι := .inl 2
  let x : Fin 3 ⊕ ι → ℝ := Sum.elim (fun j => tripleAt (0, c, 1) j) a
  have hx : 0 ≤ x := by
    rintro (j | h)
    · fin_cases j
      · exact le_rfl
      · exact hc.le
      · exact zero_le_one
    · exact (ha h).1
  obtain ⟨z, hz, hs, hcmp⟩ := discretize o x hx (by rfl)
  have hc' (p q r s) := hcmp p q r s
  have hlt (p q r s) : z p + z q < z r + z s ↔ x p + x q < x r + x s := by
    simp only [← not_le, hcmp]
  refine ⟨z k, z l, fun i => z (.inr i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hz, x, o, k, tripleAt] using (hlt o o k o).mpr (by simpa [x, o, k, tripleAt] using hc)
  · simpa [hz, x, o, l, tripleAt] using
      (hlt o o l o).mpr (by simp [x, o, l, tripleAt])
  · intro i
    refine ⟨?_, fun hi => ?_⟩
    · simpa [hz] using (hlt (.inr i) o k o).mpr (by simpa [x, o, k, tripleAt] using (ha i).2)
    · simpa [hz] using (hlt (.inr i) l k o).mpr (by simpa [x, o, k, l, tripleAt] using hi)
  · intro i j
    have h₁ := hc' (.inr i) o (.inr j) l
    have h₂ := hc' (.inr j) o (.inr i) l
    have h₃ := hc' k (.inr i) (.inr j) l
    have h₄ := hc' k (.inr j) (.inr i) l
    simp only [hz, add_zero, x, o, k, l, Sum.elim_inl, Sum.elim_inr, tripleAt]
      at h₁ h₂ h₃ h₄
    exact (or_congr (and_congr h₁ h₂) (or_congr h₃ h₄))
  · simpa using hs k
  · simpa using hs l
  · intro i
    simpa using hs (.inr i)

private def bitBudget {R : Type*} [Semiring R] (m : R) : R := coordinateBound (3 + 2 * m) + m + 1

private def certificateBound {R : Type*} [Semiring R] (m : R) : R :=
  200 * (m + 1) * (bitBudget m + 1)

private theorem strictly_sorted (s : Finset ℕ) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  exact ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)

open scoped Classical in
private theorem certificate_complete {x : List Bool} {i : CliqueUnitThreeTrackInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : CliqueUnitThreeTrackFeasible i) :
    ∃ w : Certificate, certifies i w ∧
      (bitEncode w).length ≤ certificateBound x.length := by
  let m := x.length
  let B := bitBudget m
  let es := i.2.1
  let us := es.flatMap fun e => [e.1, e.2]
  let s : Finset (Fin i.1) := vertices us
  have hus : ∀ u ∈ us, u < i.1 := by
    intro u hu
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hu
    rcases (show u = e.1 ∨ u = e.2 by simpa using hm) with rfl | rfl
    · exact (hw.1.2 e he).1
    · exact (hw.1.2 e he).2.1
  have hends (e : ℕ × ℕ) (he : e ∈ es) : e.1 ∈ us ∧ e.2 ∈ us :=
    ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
  have hacts (u v : Fin i.1) (h : (Graph i).Adj u v) : u ∈ s ∧ v ∈ s := by
    simp only [s, mem_vertices]
    rcases (in_graph.mp h).2 with h | h
    · exact hends _ h
    · exact (hends _ h).symm
  have hlen : s.card ≤ 2 * m := by
    rw [vertices_card hus]
    refine le_trans (List.toFinset_card_le us) ?_
    have eq : us.length = 2 * es.length := by
      simp [us, List.length_flatMap, Nat.mul_comm]
    rw [eq]
    exact Nat.mul_le_mul_left _ (decoded_middle_list_length_le hx)
  have hnat : i.1.size ≤ m + 1 := by
    obtain ⟨p, r, he, hp, _⟩ := decoded_pair_parts hx
    have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    have hn : decodeNat p = i.1 := Option.some.inj hp
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, hn] at hsize
    change i.1.size ≤ x.length + 1
    rw [he, List.length_append, length_delimit]
    omega
  have hvSize (v : Fin i.1) : v.val.size ≤ B := by
    have b := Nat.size_le.mp hnat
    exact (Nat.size_le.mpr (v.isLt.trans b)).trans (by unfold B bitBudget; omega)
  obtain ⟨c, a, hc, ha, hgap, hcir⟩ := sparse_coordinates s hacts hw.2.1
  have hsmall (j : Fin 3) := one_track (ι := s) (hc j) (fun u => ha u j)
  choose c' l' a' hpos hlen' har hiff hperiodSize hls has using hsmall
  have hsz : coordinateBound (3 + Fintype.card s) ≤ B := by
    have hd : Fintype.card s ≤ 2 * m := by simpa using hlen
    have h : coordinateBound (3 + Fintype.card s) ≤ coordinateBound (3 + 2 * m) := by
      unfold coordinateBound
      gcongr
    exact h.trans (by unfold B bitBudget; omega)
  let t := tripleOf fun j => (c' j, l' j)
  let sN := s.map Fin.valEmbedding
  let vs := sN.sort (· ≤ ·)
  have hvs (u : ℕ) : u ∈ vs ↔ u ∈ sN := Finset.mem_sort _
  let makeRow (v : ℕ) : Row :=
    if h : ∃ u : s, (u.val : ℕ) = v then (v, tripleOf fun j => a' j h.choose) else (v, 0, 0, 0)
  have rowKey (v : ℕ) : (makeRow v).1 = v := by
    unfold makeRow
    split <;> rfl
  have rowCoord (u : s) (j : Fin 3) : tripleAt (makeRow u.val.val).2 j = a' j u := by
    have h : ∃ v : s, (v.val : ℕ) = u.val.val := ⟨u, rfl⟩
    have he : h.choose = u := Subtype.ext (Fin.ext h.choose_spec)
    simp only [makeRow, dite_eq_left h, tripleAt_of, he]
  let rs := vs.map makeRow
  have hrs (r : Row) : r ∈ rs ↔ ∃ u : s, makeRow u.val.val = r := by
    rw [List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ((hvs _).mp hv)
      exact ⟨⟨u, hu⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, (hvs _).mpr (Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩), rfl⟩
  have hrslen : rs.length = s.card := by simp [rs, vs, sN, Finset.length_sort]
  obtain ⟨S, hS, hcl⟩ := hf
  have hSlen : S.card ≤ 2 * m + 1 := by
    by_cases h : S.card ≤ 1
    · omega
    · apply (Finset.card_le_card (t := s) ?_).trans (by omega)
      intro u hu
      have hex : ∃ v ∈ S, u ≠ v := by
        by_contra! h'
        have hh : S ⊆ {u} := fun v hv => Finset.mem_singleton.mpr (h' v hv).symm
        have := Finset.card_le_card hh
        simp at this
        omega
      obtain ⟨v, hv, hn⟩ := hex
      exact (hacts _ _ (hcl hu hv hn)).1
  let cs := (S.map Fin.valEmbedding).sort (· ≤ ·)
  have hcs (v : ℕ) : v ∈ cs ↔ ∃ u ∈ S, (u : ℕ) = v := by
    simp [cs, Finset.mem_sort]
  have hcslen : cs.length = S.card := by simp [cs, Finset.length_sort]
  refine ⟨(t, rs, cs), ?_, ?_⟩
  · refine ⟨hw.1, hw.2.2, ⟨?_, ?_⟩, ⟨⟨strictly_sorted _, ?_⟩, hcslen.symm ▸ hS, ?_⟩,
      ?_, ?_⟩
    · exact (strictly_sorted sN).map makeRow (fun a b h => by simpa [rowKey] using h)
    · intro r hr
      obtain ⟨u, rfl⟩ := (hrs _).mp hr
      simpa only [rowKey] using u.val.isLt
    · intro v hv
      obtain ⟨u, -, rfl⟩ := (hcs _).mp hv
      exact u.isLt
    · intro v hv w hw' hne
      obtain ⟨u, hu, rfl⟩ := (hcs _).mp hv
      obtain ⟨v, hv, rfl⟩ := (hcs _).mp hw'
      exact (in_graph.mp (hcl hu hv (fun h => hne (congrArg Fin.val h)))).2
    · intro e he
      have help (v : ℕ) (hv : v ∈ us) : v ∈ rs.map Prod.fst := by
        let u : s := ⟨⟨v, hus v hv⟩, (mem_vertices _ _).mpr hv⟩
        exact List.mem_map.mpr ⟨makeRow v, (hrs _).mpr ⟨u, rfl⟩, rowKey _⟩
      exact (hends e he).imp (help _) (help _)
    · refine ⟨fun j => by simpa [t] using And.intro (hpos j) (hlen' j), ?_, ?_⟩
      · intro r hr j
        obtain ⟨u, rfl⟩ := (hrs _).mp hr
        simp only [t, tripleAt_of, rowCoord]
        refine ⟨(har j u).1, ?_⟩
        by_cases hd : s = Finset.univ
        · exact Or.inl (by rw [hrslen, hd, Finset.card_univ, Fintype.card_fin])
        · exact Or.inr ((har j u).2 (hgap hd u j))
      · intro r hr v hv hne
        obtain ⟨u, rfl⟩ := (hrs _).mp hr
        obtain ⟨v, rfl⟩ := (hrs _).mp hv
        simp only [rowKey] at hne
        have hn : (u.val : Fin i.1) ≠ v.val := fun h => hne (congrArg Fin.val h)
        simp only [rowKey, t, tripleAt_of, rowCoord]
        exact ((in_graph.trans (and_iff_right hn)).symm.trans (hcir u v (fun h => hn
          (congrArg Subtype.val h)))).trans (exists_congr fun j => (hiff j u v).symm)
  · have ht (j : Fin 3) : (bitEncode (c' j, l' j)).length ≤ 3 * B + 1 := by
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      change 2 * (c' j).size + (l' j).size + 1 ≤ 3 * B + 1
      have := (hperiodSize j).trans hsz
      have := (hls j).trans hsz
      omega
    have ht' : (bitEncode t).length ≤ 15 * B + 8 := by
      dsimp only [t, tripleOf]
      rw [length_bitEncode_prod, length_bitEncode_prod ((c' 1, l' 1), (c' 2, l' 2))]
      dsimp only
      have := ht 0
      have := ht 1
      have := ht 2
      omega
    have hrow (r : Row) (hr : r ∈ rs) : (bitEncode r).length ≤ 7 * B + 3 := by
      obtain ⟨u, rfl⟩ := (hrs _).mp hr
      have he : makeRow u.val.val = (u.val.val, tripleOf fun j => a' j u) := by
        have hh : ∃ v : s, (v.val : ℕ) = u.val.val := ⟨u, rfl⟩
        have hchoose : hh.choose = u := Subtype.ext (Fin.ext hh.choose_spec)
        dsimp only [makeRow]
        rw [dite_eq_left hh, hchoose]
      simp only [he, tripleOf, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have := hvSize u.val
      have := (has 0 u).trans hsz
      have := (has 1 u).trans hsz
      have := (has 2 u).trans hsz
      omega
    have hrl := (length_bitEncode_list_le hrow).trans
      (Nat.mul_le_mul_right _ (hrslen.symm ▸ hlen))
    have hcl' := (list_nat_encode_length_le cs B (fun v hv => by
      obtain ⟨u, -, rfl⟩ := (hcs _).mp hv
      exact hvSize u)).trans (Nat.mul_le_mul_right _ (hcslen.symm ▸ hSlen))
    rw [length_bitEncode_prod, length_bitEncode_prod (rs, cs)]
    change 2 * (bitEncode t).length + 1 + (2 * (bitEncode rs).length + 1 +
      (bitEncode cs).length) ≤ 200 * (m + 1) * (B + 1)
    nlinarith

/-- **CLIQUE on unit 3-circular track graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem cliqueUnitThreeCircularTrack_mem_NP :
    cliqueUnitThreeCircularTrackDec ∈ Cslib.Complexity.NP := by
  classical
  have hx : PolyDecodable CliqueUnitThreeTrackInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have htr : ∀ {α : Type} [BitstringEncoding α], PolyDecodable α → PolyDecodable (Triple α) :=
    fun h => polyDecodable_prod h (polyDecodable_prod h h)
  have hw : PolyDecodable Certificate :=
    polyDecodable_prod (htr (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (htr polyDecodable_nat))) (polyDecodable_list polyDecodable_nat))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ CliqueUnitThreeTrackFeasible i)
    (check := certifies) hx hw (certificateBound Polynomial.X) (fun x => ?_) checkCertificate
    (fun _ _ h => certificate_sound h) (fun x i hi h => ?_)
  · cases hi : bitDecode (α := CliqueUnitThreeTrackInstance) x <;>
      simp [cliqueUnitThreeCircularTrackDec, hi]
  · obtain ⟨w, hc, hb⟩ := certificate_complete hi h.1 h.2
    exact ⟨w, hc, by simpa [certificateBound, bitBudget, coordinateBound] using hb⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack

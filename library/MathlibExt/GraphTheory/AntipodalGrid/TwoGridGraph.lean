/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.AntipodalGrid.LargeCoordinates
public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.GraphTheory.AntipodalGrid.GridDistance
import MathlibExt.GraphTheory.AntipodalGrid.GridCorrelations
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A four-clique-free graph on two copies of a grid

Within a side, adjacency requires a small squared norm of the sum. Across the two
sides it requires a large dot product. The two bounds are incompatible on a four-clique.
-/

open Finset Real

namespace MathlibExt.GraphTheory.AntipodalGrid

@[expose] public noncomputable section

open SimpleGraph

variable {d n t : ℕ}

private abbrev Vertex (d : ℕ) := Bool × ↥(good d)

private def near (t : ℕ) (x y : Point d) : Prop :=
  (∑ i, (coord x i + coord y i) ^ 2) ≤ radius d t

private theorem norm_lt (ht : 0 < t) (hd : d = 4 * t ^ 4) (x : ↥(good d)) :
    radius d t < ∑ i, coord x.val i ^ 2 := by
  apply lt_of_lt_of_le _ (good_norm x.property)
  have ht' : (t : ℝ) < 3 * d := by
    have hm := Nat.le_self_pow (by decide : 4 ≠ 0) t
    exact_mod_cast (by omega : t < 3 * d)
  have hp : 0 < d := by rw [hd]; positivity
  unfold radius
  linarith only [mul_lt_mul_of_pos_left ht' (by positivity : 0 < (d : ℝ) ^ 2)]

private theorem no_three (ht : 0 < t) (hd : d = 4 * t ^ 4) (a b c : ↥(good d))
    (hab : near t a.val b.val) (hac : near t a.val c.val) (hbc : near t b.val c.val) :
    False := by
  have hs := sum_nonneg (s := (univ : Finset (Fin d))) (fun i _ =>
    sq_nonneg (coord a.val i + coord b.val i + coord c.val i))
  have he (x y z : ℝ) : (x + y + z) ^ 2 =
      (x + y) ^ 2 + (x + z) ^ 2 + (y + z) ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := by ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib] at hs
  unfold near at hab hac hbc
  linarith only [hs, hab, hac, hbc, norm_lt ht hd a, norm_lt ht hd b, norm_lt ht hd c]

private theorem no_four (a b c e : Point d) (hab : near t a b) (hce : near t c e)
    (hac : radius d t < corr a c) (hae : radius d t < corr a e)
    (hbc : radius d t < corr b c) (hbe : radius d t < corr b e) : False := by
  have h := sum_nonneg (s := (univ : Finset (Fin d))) (fun i _ =>
    sq_nonneg (coord a i + coord b i - (coord c i + coord e i)))
  have eq (x y z w : ℝ) : (x + y - (z + w)) ^ 2 = (x + y) ^ 2 + (z + w) ^ 2 -
      (2 * (x * z) + 2 * (x * w) + 2 * (y * z) + 2 * (y * w)) := by ring
  simp_rw [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  unfold near at hab hce
  unfold corr at hac hae hbc hbe
  have h0 : 0 ≤ radius d t := by unfold radius; positivity
  linarith only [h, h0, hab, hce, hac, hae, hbc, hbe]

private def linked (t : ℕ) (x y : Vertex d) :=
  if x.1 = y.1 then near t x.2.val y.2.val else radius d t < corr x.2.val y.2.val

private theorem linked_symm {x y : Vertex d} (h : linked t x y) : linked t y x := by
  by_cases hxy : x.1 = y.1
  · simp only [linked, hxy, ↓reduceIte, near] at h ⊢
    simpa only [add_comm] using h
  · simp only [linked, hxy, Ne.symm hxy, ↓reduceIte, corr] at h ⊢
    simpa only [mul_comm] using h

private theorem not_self (ht : 0 < t) (hd : d = 4 * t ^ 4) (x : ↥(good d)) :
    ¬ near t x.val x.val := by
  have e (i) : (coord x.val i + coord x.val i) ^ 2 = 4 * coord x.val i ^ 2 := by ring
  unfold near
  simp_rw [e, ← mul_sum]
  have hr : 0 ≤ radius d t := by unfold radius; positivity
  linarith [norm_lt ht hd x]

private def graph (t : ℕ) (e : Fin n ≃ Vertex d) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => linked t (e i) (e j)

private theorem adjacent (ht : 0 < t) (hd : d = 4 * t ^ 4) (e : Fin n ≃ Vertex d) (i j : Fin n) :
    (graph t e).Adj i j ↔ linked t (e i) (e j) := by
  rw [graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact linked_symm h
  intro h
  refine ⟨?_, Or.inl h⟩
  rintro rfl
  exact not_self ht hd (e i).2 (by simpa [linked] using h)

private theorem incompatible (ht : 0 < t) (hd : d = 4 * t ^ 4) (a b c f : Vertex d)
    (hab : linked t a b) (hac : linked t a c) (haf : linked t a f)
    (hbc : linked t b c) (hbf : linked t b f) (hcf : linked t c f) : False := by
  have hcb := linked_symm hbc
  have hfb := linked_symm hbf
  have hfc := linked_symm hcf
  unfold linked at *
  generalize a.1 = A, b.1 = B, c.1 = C, f.1 = F at *
  cases A <;> cases B <;> cases C <;> cases F <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at *
  -- With three vertices on one side, use the sum of their three squared pair sums.
  -- In the two-two splits, order the same-side pairs first for `no_four`.
  all_goals first
    | exact no_three ht hd a.2 b.2 c.2 hab hac hbc
    | exact no_three ht hd a.2 b.2 f.2 hab haf hbf
    | exact no_three ht hd a.2 c.2 f.2 hac haf hcf
    | exact no_three ht hd b.2 c.2 f.2 hbc hbf hcf
    | exact no_four _ _ _ _ hab hcf hac haf hbc hbf
    | exact no_four _ _ _ _ hac hbf hab haf hcb hcf
    | exact no_four _ _ _ _ haf hbc hab hac hfb hfc

private theorem no_clique (ht : 0 < t) (hd : d = 4 * t ^ 4) (e : Fin n ≃ Vertex d) :
    (graph t e).CliqueFree 4 := by
  intro s hs
  obtain ⟨hc, hn⟩ := (graph t e).isNClique_iff.mp hs
  obtain ⟨a, b, c, f, hab, hac, haf, hbc, hbf, hcf, rfl⟩ := card_eq_four.mp hn
  have h {i j} (hi : i ∈ ({a, b, c, f} : Finset (Fin n)))
      (hj : j ∈ ({a, b, c, f} : Finset (Fin n))) (hne : i ≠ j) :=
    (adjacent ht hd e i j).mp (hc hi hj hne)
  exact incompatible ht hd (e a) (e b) (e c) (e f) (h (by simp) (by simp) hab)
    (h (by simp) (by simp) hac) (h (by simp) (by simp) haf) (h (by simp) (by simp) hbc)
    (h (by simp) (by simp) hbf) (h (by simp) (by simp) hcf)

private theorem antipodal (hd : 0 < d) (A : Finset (Point d))
    (ha : (16 * d) ^ d ≤ A.card * d ^ 3)
    (hr : 4 * (3 * (d : ℝ) + 72 * (16 * d : ℝ) ^ 2 * log d) ≤ radius d t) :
    ∃ x ∈ A, ∃ y ∈ A, near t x y := by
  have hn : 0 < A.card := Nat.pos_of_mul_pos_right
    (show 0 < A.card * d ^ 3 from lt_of_lt_of_le (by positivity) ha)
  -- The second set is the reflection of the first. The factor four below comes
  -- from the spacing of two between adjacent signed letters.
  let B := A.image (flip univ)
  have hcard : B.card = A.card := card_image_of_injective _
    (show Function.Involutive (flip (d := d) univ) from flip_flip _).injective
  obtain ⟨x, hx, u, hu, h⟩ := grid_distance (show 0 < 16 * d by positivity) A B
    (card_pos.mp hn) (card_pos.mp (by rwa [hcard]))
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  refine ⟨x, hx, y, hy, ?_⟩
  have hlog : -(3 * log (d : ℝ)) ≤ log (A.card / (16 * (d : ℝ)) ^ d) := by
    have hh : (1 : ℝ) / d ^ 3 ≤ A.card / (16 * (d : ℝ)) ^ d := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast ha
    have hh' := log_le_log (by positivity) hh
    rwa [one_div, log_inv, Real.log_pow, Nat.cast_ofNat] at hh'
  have eq (i : Fin d) : (coord x i + coord y i) ^ 2 =
      4 * (((x i).val : ℝ) - ((flip univ y i).val : ℝ)) ^ 2 := by
    have e : coord (flip univ y) i = -coord y i := by simp [coord_flip]
    rw [← neg_neg (coord y i), ← e]
    unfold coord
    ring
  rw [hcard] at h
  push_cast at h
  unfold near
  simp_rw [eq, ← mul_sum]
  apply le_trans _ hr
  linarith only [h, mul_le_mul_of_nonneg_left hlog (sq_nonneg (16 * (d : ℝ)))]

private theorem indep_bound (ht : 0 < t) (hd : d = 4 * t ^ 4)
    (hr : 4 * (3 * (d : ℝ) + 72 * (16 * d : ℝ) ^ 2 * log d) ≤ radius d t)
    (e : Fin n ≃ Vertex d) :
    (graph t e).indepNum * d ^ 3 < 2 * (16 * d) ^ d := by
  obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := graph t e)
  obtain ⟨hind, hcard⟩ := (graph t e).isNIndepSet_iff _ _ |>.mp hs
  have hpos : 0 < d := by rw [hd]; positivity
  have side (b : Bool) : (s.filter (fun i => (e i).1 = b)).card * d ^ 3 < (16 * d) ^ d := by
    let u := s.filter fun i => (e i).1 = b
    let f := fun i => (e i).2.val
    let A := u.image f
    have hinj : Set.InjOn f (u : Set (Fin n)) := by
      intro i hi j hj hij
      exact e.injective (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
        (Subtype.ext hij))
    have hA : A.card = u.card := card_image_of_injOn hinj
    by_contra! hm
    obtain ⟨_, hx, _, hy, hxy⟩ := antipodal hpos A (by rw [hA]; exact hm) hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨his, hbi⟩ := mem_filter.mp hi
    obtain ⟨hjs, hbj⟩ := mem_filter.mp hj
    have hne : i ≠ j := by rintro rfl; exact not_self ht hd (e i).2 hxy
    apply hind his hjs hne
    rw [adjacent ht hd, linked, ite_eq_left (hbi.trans hbj.symm)]
    exact hxy
  have hc := card_eq_sum_card_fiberwise (s := s) (t := univ) (f := fun i => (e i).1)
    (fun _ _ => mem_univ _)
  rw [Fintype.sum_bool] at hc
  rw [← hcard, hc, add_mul, two_mul]
  exact Nat.add_lt_add (side true) (side false)

private theorem edge_bound (ht : 0 < t) (hd : d = 4 * t ^ 4) (e : Fin n ≃ Vertex d) :
    (t - 3) * (good d).card ^ 2 ≤ 2 * t * (graph t e).edgeSet.ncard := by
  classical
  let A := (good d ×ˢ good d).filter fun p => radius d t < corr p.1 p.2
  have hA : A.card = ∑ x ∈ good d, ((good d).filter fun y => radius d t < corr x y).card := by
    simp only [A, card_filter, sum_product]
  have he : A.card ≤ (graph t e).edgeSet.ncard := by
    let f := fun (b : Bool) (x : ↥(good d)) => e.symm (b, x)
    let g : ↥A → (graph t e).edgeSet := fun p =>
      let i := f false ⟨p.val.1, (mem_product.mp (mem_filter.mp p.property).1).1⟩
      let j := f true ⟨p.val.2, (mem_product.mp (mem_filter.mp p.property).1).2⟩
      ⟨s(i, j), by
        rw [SimpleGraph.mem_edgeSet, adjacent ht hd]
        simpa [i, j, f, linked] using (mem_filter.mp p.property).2⟩
    have hinj : Function.Injective g := by
      intro p q h
      -- An equality with the two ends swapped would identify the two side labels.
      have h' : p.val.1 = q.val.1 ∧ p.val.2 = q.val.2 := by
        simpa [g, f] using congrArg Subtype.val h
      exact Subtype.ext (Prod.ext h'.1 h'.2)
    have h := Fintype.card_le_of_injective g hinj
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simpa only [Fintype.card_coe] using h
  have h := sum_le_sum (s := good d) (fun _ hx => positive_corr ht hd hx)
  rw [sum_const, smul_eq_mul, ← mul_sum, ← hA] at h
  linarith only [h, Nat.mul_le_mul_left (2 * t) he]

/-- For `t > 0`, `d = 4t⁴`, and `4(3d + 72(16d)² log d) ≤ d²t`, two copies of the good
words give a four-clique-free graph. Its order `n` is between `(16d)^d` and twice that
number, its independence number times `d³` is less than `2(16d)^d`, and its unordered
edge count times `8t` is at least `(t - 3)n²`, with natural subtraction. -/
theorem two_grid (ht : 0 < t) (hd : d = 4 * t ^ 4)
    (hr : 4 * (3 * (d : ℝ) + 72 * (16 * d : ℝ) ^ 2 * log d) ≤ (d : ℝ) ^ 2 * t) :
    ∃ n : ℕ, (16 * d) ^ d ≤ n ∧ n ≤ 2 * (16 * d) ^ d ∧ ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 4 ∧ G.indepNum * d ^ 3 < 2 * (16 * d) ^ d ∧
      (t - 3) * n ^ 2 ≤ 8 * t * G.edgeSet.ncard := by
  let n := 2 * (good d).card
  let e : Fin n ≃ Vertex d := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe])
  have hpos : 0 < d := by rw [hd]; positivity
  have hg : (good d).card ≤ (16 * d) ^ d := by
    simpa [Point, Fintype.card_fun] using card_le_univ (good d)
  refine ⟨n, good_card hpos, Nat.mul_le_mul_left _ hg, graph t e, no_clique ht hd e,
    indep_bound ht hd hr e, ?_⟩
  unfold n
  linarith only [edge_bound ht hd e]

end

end MathlibExt.GraphTheory.AntipodalGrid

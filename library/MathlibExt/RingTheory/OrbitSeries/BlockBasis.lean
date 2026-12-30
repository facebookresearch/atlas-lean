/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.StabilizerCoordinates
import Mathlib.Tactic.Ring

/-!
# The homogeneous basis of one block

The bounded products span, and their number is exactly the order of the pointwise
stabilizer. Comparing with an arbitrary nonsingular orbit matrix certifies independence.
Pairing each exponent vector with its complement computes the sum of the degrees.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries.Plane

open MvPolynomial GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))} {W : Plane p n}
local notation "K" => ZMod p
local notation "S" => MvPolynomial (Fin n) (ZMod p)

namespace Grid

private theorem size (D : W.Grid G) [Fintype (W.matrixStab G)] :
    Fintype.card (W.matrixStab G) = Fintype.card (∀ i, Fin (D.width i)) := by
  rw [Fintype.card_pi]
  have hf : (fun i => Fintype.card (Fin (D.width i))) = D.width :=
    funext fun _ => Fintype.card_fin _
  rw [hf, Fintype.prod_option, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (W.matrixEquiv G), D.card]
  change p ^ Module.finrank K D.space * Nat.card D.scales =
    Nat.card D.scales * ∏ _ : D.Directions, p
  have hd : Fintype.card D.Directions = Module.finrank K D.space := Fintype.card_fin _
  rw [Finset.prod_const, Finset.card_univ, hd, mul_comm]

private theorem degree (D : W.Grid G) [Fintype (W.matrixStab G)] :
    (∑ e, (boxDegree D.width e : ℚ)) =
      Fintype.card (W.matrixStab G) * hyperplaneTerm G W.val / 2 := by
  rw [box_degree_sum, ← D.size, Fintype.sum_option, D.term]
  have hs : 1 ≤ Nat.card D.scales := Nat.card_pos
  simp only [width, Finset.sum_const, Finset.card_univ, Directions, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hs, Nat.cast_one, Nat.cast_mul]
  ring

private theorem spans (D : W.Grid G) : columnSpan (W.matrixStab G) ≤
    Submodule.span S (Set.range fun e =>
      column (W.matrixStab G) (boxProduct D.width D.coord e)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, _, _, rfl⟩
  have he : (fun e => column (W.matrixStab G) (boxProduct D.width D.coord e)) =
      boxProduct D.width (fun i => column (W.matrixStab G) (D.coord i)) := by
    funext e; simp only [boxProduct, map_prod, map_pow]
  rw [he]
  exact D.column_in_box a

end Grid

/-- For a hyperplane over the prime field, the pointwise stabilizer admits a homogeneous
frame spanning all its columns. Twice the mean degree is the hyperplane term. -/
theorem block_basis (W : Plane p n) (G : Subgroup (GL (Fin n) (ZMod p)))
    [Fintype (W.matrixStab G)] [DecidableEq (W.matrixStab G)] :
    ∃ b : Frame (W.matrixStab G), b.rows = columnSpan (W.matrixStab G) ∧
      (∑ j, (b.d j : ℚ)) = Fintype.card (W.matrixStab G) * hyperplaneTerm G W.val / 2 := by
  obtain ⟨D⟩ := W.has_grid G
  have hd (e : ∀ i, Fin (D.width i)) :
      (boxProduct D.width D.coord e).IsHomogeneous (boxDegree D.width e) := by
    apply IsHomogeneous.prod
    intro i _
    simpa only [one_mul] using (D.coord_hom i).pow (e i).val
  obtain ⟨b, h, e⟩ := frame_of_span _ _ hd D.size D.spans
  exact ⟨b, h, e.trans D.degree⟩

end MathlibExt.OrbitSeries.Plane

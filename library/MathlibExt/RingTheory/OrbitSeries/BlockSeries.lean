/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.BlockBasis
public import MathlibExt.RingTheory.OrbitSeries.IntersectionDefect
import Mathlib.Tactic.Ring

/-!
# The coefficient of a single hyperplane

On a block with representative `g`, the column of `a` restricts to the stabilizer column
of `substBy g a`. As this substitution is bijective, all blocks give the same series.
The polynomial ring has normalized coefficients one and zero, so only the sum of basis
degrees contributes to the second coefficient of the quotient.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries.Plane

open MvPolynomial GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))} {W : Plane p n}
local notation "K" => ZMod p
local notation "S" => MvPolynomial (Fin n) (ZMod p)
local notation "H" => homogeneousSubmodule (Fin n) (ZMod p)
local notation "Gr" => Subgroup (GL (Fin n) (ZMod p))

private def enum (W : Plane p n) (G : Gr) : W.Block G × W.matrixStab G ≃ G :=
  (Equiv.prodCongr (Equiv.refl _) (W.matrixEquiv G).symm).trans (W.reindex G)

private theorem enum_block (W : Plane p n) (i : W.Block G) (h : W.matrixStab G) :
    W.block (W.enum G (i, h)) = i := W.block_reindex i _

private def pick (W : Plane p n) (i : W.Block G) : (G → S) →ₗ[S] (W.matrixStab G → S) where
  toFun v h := v (W.enum G (i, h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pick_column (W : Plane p n) (i : W.Block G) (a : S) :
    W.pick i (column G a) = column (W.matrixStab G) (substBy (W.rep i) a) := by
  funext g
  obtain ⟨h, rfl⟩ := (W.matrixEquiv G).surjective g
  change substBy (W.rep i * ((W.matrixEquiv G).symm (W.matrixEquiv G h)).val) a = _
  rw [Equiv.symm_apply_apply, substBy_mul]
  rfl

private theorem pick_span (W : Plane p n) (i : W.Block G) :
    (columnSpan G).map (W.pick i) = columnSpan (W.matrixStab G) := by
  unfold columnSpan
  rw [Submodule.map_span]
  congr 1
  ext v : 1
  constructor
  · rintro ⟨_, ⟨a, d, ha, rfl⟩, rfl⟩
    exact ⟨_, d, substBy_homogeneous (W.rep i) ha, (W.pick_column i a).symm⟩
  · rintro ⟨a, d, ha, rfl⟩
    refine ⟨column G (substBy (W.rep i)⁻¹ a),
      ⟨_, d, substBy_homogeneous (W.rep i)⁻¹ ha, rfl⟩, ?_⟩
    rw [pick_column, ← substBy_mul, inv_mul_cancel, substBy_one]

private theorem split_iff (W : Plane p n) (v : G → S) (m : ℕ) : v ∈ splitPiece G W m ↔
    ∀ i, W.pick i v ∈ columnPiece (W.matrixStab G) m := by
  constructor
  · intro hv i
    refine ⟨mem_rowPiece.mpr (fun _ => mem_rowPiece.mp hv.1 _), ?_⟩
    obtain ⟨w, hw, he⟩ := hv.2 i
    change W.pick i v ∈ columnSpan (W.matrixStab G)
    rw [← W.pick_span i]
    exact ⟨w, hw, funext fun g => (he _ (W.enum_block i g)).symm⟩
  · intro hv
    constructor
    · apply mem_rowPiece.mpr
      intro g
      obtain ⟨⟨i, h⟩, rfl⟩ := (W.enum G).surjective g
      exact mem_rowPiece.mp (hv i).1 h
    · intro i
      have hi : W.pick i v ∈ columnSpan (W.matrixStab G) := (hv i).2
      rw [← W.pick_span i] at hi
      obtain ⟨w, hw, he⟩ := hi
      refine ⟨w, hw, fun g hg => ?_⟩
      obtain ⟨⟨j, h⟩, rfl⟩ := (W.enum G).surjective g
      rw [enum_block] at hg
      subst j
      exact (congrFun he h).symm

private def arrange (W : Plane p n) (G : Gr) :
    (G → S) →ₗ[K] (W.Block G → W.matrixStab G → S) where
  toFun v i := W.pick i v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem arrange_bijective (W : Plane p n) (G : Gr) : Function.Bijective (W.arrange G) := by
  constructor
  · intro v w e
    funext g
    obtain ⟨⟨i, h⟩, rfl⟩ := (W.enum G).surjective g
    exact congrFun (congrFun e i) h
  · intro u
    refine ⟨fun g => Function.uncurry u ((W.enum G).symm g), ?_⟩
    funext i h
    change Function.uncurry u ((W.enum G).symm (W.enum G (i, h))) = u i h
    rw [Equiv.symm_apply_apply]; rfl

private theorem split_series (W : Plane p n) (G : Gr) [Fintype (W.Block G)] :
    hilbert (splitPiece G W) = ∑ _i : W.Block G, hilbert (columnPiece (W.matrixStab G)) := by
  have eq : (fun m => (splitPiece G W m).map (W.arrange G)) =
      shiftedPi (0 : W.Block G → ℕ) (columnPiece (W.matrixStab G)) := by
    funext m
    ext u : 1
    obtain ⟨v, rfl⟩ := (W.arrange_bijective G).2 u
    rw [Submodule.mem_map, mem_shiftedPi]
    simp only [(W.arrange_bijective G).1.eq_iff, exists_eq_right, Pi.zero_apply,
      Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact W.split_iff v m
  have fin (m : ℕ) : FiniteDimensional K (columnPiece (W.matrixStab G) m) := by
    have := row_finite (W.matrixStab G) m
    exact Submodule.finiteDimensional_of_le
      (show columnPiece (W.matrixStab G) m ≤ rowPiece (W.matrixStab G) m from inf_le_left)
  rw [← hilbert_map _ (W.arrange_bijective G).1, eq, hilbert_shiftedPi _ fin]
  simp only [Pi.zero_apply, pow_zero, one_mul]

private theorem frame_series [Fintype G] [DecidableEq G] (b : Frame G)
    (hb : b.rows = columnSpan G) :
    hilbert (columnPiece G) = ∑ i, PowerSeries.X ^ b.d i * hilbert H := by
  have eq : columnPiece G = fun m => (shiftedPi b.d H m).map b.combine := by
    funext m
    ext v : 1
    change (v ∈ rowPiece G m ∧ v ∈ columnSpan G) ↔ _
    rw [← hb, b.mem_rows, Submodule.mem_map]
    constructor
    · rintro ⟨h, u, rfl⟩; exact ⟨u, b.combine_mem.mp h, rfl⟩
    · rintro ⟨u, h, rfl⟩; exact ⟨b.combine_mem.mpr h, u, rfl⟩
  rw [eq, hilbert_map _ b.combine_injective, hilbert_shiftedPi _ (fun m => poly_finite p n m)]

private theorem local_jet (k : ℕ) (hp : PoleJet (hilbert H) k 1 0)
    (W : Plane p n) [Fintype (W.matrixStab G)] :
    PoleJet (hilbert (columnPiece (W.matrixStab G))) k (Fintype.card (W.matrixStab G))
      (-(Fintype.card (W.matrixStab G) * hyperplaneTerm G W.val / 2)) := by
  classical
  obtain ⟨b, hb, hs⟩ := W.block_basis G
  rw [frame_series _ hb]
  simpa only [hs, mul_one, mul_zero, zero_sub] using hp.shifts b.d

/-- If the full polynomial series over the prime field has coefficients one and zero at
exponent `k`, the row quotient for the span split along `W` has first coefficient zero and
second coefficient half the group order times the hyperplane term at the same exponent. -/
theorem split_jet [Fintype G] (k : ℕ) (hp : PoleJet (hilbert H) k 1 0) (W : Plane p n) :
    PoleJet (hilbert (rowPiece G) - hilbert (splitPiece G W)) k 0
      (Fintype.card G * hyperplaneTerm G W.val / 2) := by
  classical
  let _ := Fintype.ofFinite (W.matrixStab G)
  let _ := Fintype.ofFinite (W.Block G)
  have he := Fintype.card_congr (W.enum G)
  rw [Fintype.card_prod] at he
  have ht := W.local_jet (G := G) k hp
  have hs := PoleJet.sum (F := fun _ : W.Block G => hilbert (columnPiece (W.matrixStab G)))
    (a := fun _ => (Fintype.card (W.matrixStab G) : ℚ))
    (b := fun _ => -(Fintype.card (W.matrixStab G) * hyperplaneTerm G W.val / 2))
    Finset.univ (fun _ _ => ht)
  have hr := hp.shifts (0 : G → ℕ)
  have e : hilbert (rowPiece G) = ∑ i : G, PowerSeries.X ^ (0 : G → ℕ) i * hilbert H :=
    hilbert_shiftedPi _ (fun j => poly_finite p n j)
  rw [e, W.split_series]
  convert hr.sub hs using 1
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← he, Nat.cast_mul,
      sub_self]
  · simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_one, sub_zero, mul_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← he, Nat.cast_mul]
    ring

end MathlibExt.OrbitSeries.Plane

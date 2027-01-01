/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.RowSeparation
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Module

/-!
# The pointwise stabilizer of a hyperplane

Write each action as the identity plus a displacement vector times the normal functional.
The displacements with normal multiplier one form a vector space because the field is prime.
Comparing the two orders of multiplication determines the remaining displacements modulo
that space, without selecting a subgroup complement.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries.Plane

open GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))} {W : Plane p n}
local notation "K" => ZMod p
local notation "V" => Fin n → ZMod p
local notation "Gr" => Subgroup (GL (Fin n) (ZMod p))

/-- The pointwise stabilizer of `W` inside `G`, given by `fixingSubgroup` on its vectors. -/
def stab (W : Plane p n) (G : Gr) : Subgroup G :=
  fixingSubgroup G (W.val : Set V)

/-- The stabilizer subgroup has the cardinality counted in `hyperplaneTerm`. -/
theorem card_stab (W : Plane p n) (G : Gr) :
    Nat.card (W.stab G) = Nat.card (pointwiseStabilizer G W.val) := by
  exact Nat.card_congr {
    toFun := fun g => ⟨g.val.val, g.val.property, (mem_fixingSubgroup_iff G).mp g.property⟩
    invFun := fun g => ⟨⟨g.val, g.property.1⟩, (mem_fixingSubgroup_iff G).mpr g.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Two matrices `g, h` are in the same block exactly when `g⁻¹ * h` fixes the hyperplane
pointwise. -/
theorem block_iff (W : Plane p n) (g h : G) :
    W.block g = W.block h ↔ g⁻¹ * h ∈ W.stab G := by
  rw [block_eq, stab, mem_fixingSubgroup_iff]
  have he : (g⁻¹).val.val * g.val.val = 1 :=
    congrArg (fun y : G => y.val.val) (inv_mul_cancel g)
  constructor
  · intro e v hv
    change ((g⁻¹).val.val * h.val.val).mulVec v = v
    rw [← Matrix.mulVec_mulVec, ← e v hv, Matrix.mulVec_mulVec, he, Matrix.one_mulVec]
  · intro e v hv
    apply Matrix.mulVec_injective_of_isUnit (g⁻¹).val.isUnit
    rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    exact (e v hv).symm

/-- A fixed representative of each restriction to the hyperplane. -/
def rep (W : Plane p n) (i : W.Block G) : G := (W.onto G i).choose

/-- The chosen representative belongs to the specified block. -/
@[simp] theorem block_rep (W : Plane p n) (i : W.Block G) : W.block (W.rep i) = i :=
  (W.onto G i).choose_spec

/-- Multiplication of the representative by a stabilizer element enumerates exactly its block,
without repetitions. -/
def reindex (W : Plane p n) (G : Gr) : W.Block G × W.stab G ≃ G where
  toFun z := W.rep z.1 * z.2.val
  invFun g := ⟨W.block g, ⟨(W.rep (W.block g))⁻¹ * g, (W.block_iff _ _).mp (W.block_rep _)⟩⟩
  left_inv := by
    rintro ⟨i, g⟩
    have he : W.block (W.rep i * g.val) = i := by
      have e := (W.block_iff (W.rep i) (W.rep i * g.val)).mpr (by simp)
      exact e.symm.trans (W.block_rep i)
    apply Prod.ext he
    apply Subtype.ext
    change (W.rep (W.block (W.rep i * g.val)))⁻¹ * (W.rep i * g.val) = g.val
    rw [he, inv_mul_cancel_left]
  right_inv g := mul_inv_cancel_left _ _

/-- The block of a reindexed row is the first coordinate. -/
@[simp] theorem block_reindex (W : Plane p n) (i : W.Block G) (g : W.stab G) :
    W.block (W.reindex G (i, g)) = i := by
  exact congrArg Prod.fst ((W.reindex G).symm_apply_apply (i, g))

/-- Parameters for the action of the pointwise stabilizer of a hyperplane over the prime field.
The two coordinates vary independently, but this does not assert a direct product of groups. -/
structure Grid (W : Plane p n) (G : Gr) where
  /-- The possible normal multipliers. -/
  scales : Subgroup Kˣ
  /-- The translation space. -/
  space : Submodule K V
  /-- Translations are tangent to the hyperplane. -/
  tangent : space ≤ W.val
  /-- A vector transverse to the hyperplane. -/
  axis : V
  /-- The normal is normalized to one on that vector. -/
  level : W.normal axis = 1
  /-- The two coordinates enumerate the stabilizer once. -/
  rows : scales × space ≃ W.stab G
  /-- The action for each pair of coordinates. -/
  action : ∀ z v, (rows z).val.val.val.mulVec v = v + W.normal v •
    (((z.1.val.val - 1) • axis) + z.2.val)

private def move (g : G) := g.val.val.mulVecLin

private theorem move_mul (g h : G) (v : V) : move (g * h) v = move g (move h v) := by
  exact (Matrix.mulVec_mulVec v g.val.val h.val.val).symm

private theorem move_one (v : V) : move (1 : G) v = v := Matrix.one_mulVec v

private def delta (v : V) (g : W.stab G) := move g.val v - v

private def rate (v : V) (g : W.stab G) := W.normal (move g.val v)

private theorem action_eq {v : V} (hv : W.normal v = 1) (g : W.stab G) (w : V) :
    move g.val w = w + W.normal w • delta v g := by
  have he : move g.val (w - W.normal w • v) = w - W.normal w • v :=
    (mem_fixingSubgroup_iff G).mp g.property _ (W.mem_iff.mpr (by simp [hv]))
  rw [map_sub, map_smul] at he
  unfold delta
  rw [smul_sub]
  exact sub_eq_iff_eq_add.mp he |>.trans (by abel)

private theorem rate_apply {v : V} (hv : W.normal v = 1) (g : W.stab G) (w : V) :
    W.normal (move g.val w) = rate v g * W.normal w := by
  rw [action_eq hv g w, map_add, map_smul, delta, map_sub, hv, smul_eq_mul, rate]
  ring

private theorem rate_mul {v : V} (hv : W.normal v = 1) (g h : W.stab G) :
    rate v (g * h) = rate v g * rate v h := by
  change W.normal (move (g.val * h.val) v) = _
  rw [move_mul, rate_apply hv g]; rfl

private theorem delta_mul {v : V} (hv : W.normal v = 1) (g h : W.stab G) :
    delta v (g * h) = delta v h + rate v h • delta v g := by
  change move (g.val * h.val) v - v = _
  rw [move_mul, action_eq hv g]
  unfold delta rate
  abel

private theorem rate_hom (G : Gr) {v : V} (hv : W.normal v = 1) :
    ∃ f : W.stab G →* Kˣ, ∀ g, (f g).val = rate v g := by
  have he : rate v (1 : W.stab G) = 1 := (congrArg W.normal (move_one (G := G) v)).trans hv
  have hn (g : W.stab G) : rate v g ≠ 0 := by
    intro h
    have h' := rate_mul hv g g⁻¹
    rw [mul_inv_cancel, he, h, zero_mul] at h'
    exact one_ne_zero h'
  exact ⟨{ toFun := fun g => Units.mk0 _ (hn g)
           map_one' := Units.ext he
           map_mul' := fun g h => Units.ext (rate_mul hv g h) }, fun _ => rfl⟩

private theorem translations (G : Gr) {v : V} (hv : W.normal v = 1) :
    ∃ U : Submodule K V, U ≤ W.val ∧ ∀ w, w ∈ U ↔ ∃ g : W.stab G, rate v g = 1 ∧ delta v g = w := by
  have he : rate v (1 : W.stab G) = 1 := (congrArg W.normal (move_one (G := G) v)).trans hv
  have hz : delta v (1 : W.stab G) = 0 := sub_eq_zero.mpr (move_one (G := G) v)
  let B : AddSubgroup V := {
    carrier := {w | ∃ g : W.stab G, rate v g = 1 ∧ delta v g = w}
    zero_mem' := ⟨1, he, hz⟩
    add_mem' := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
      exact ⟨h * g, by rw [rate_mul hv, hh, hg, mul_one], by rw [delta_mul hv, hg, one_smul]⟩
    neg_mem' := by
      rintro _ ⟨g, hg, rfl⟩
      have h₁ := rate_mul hv g⁻¹ g
      have h₂ := delta_mul hv g⁻¹ g
      rw [inv_mul_cancel, he, hg, mul_one] at h₁
      rw [inv_mul_cancel, hz, hg, one_smul] at h₂
      exact ⟨g⁻¹, h₁.symm, eq_neg_iff_add_eq_zero.mpr ((add_comm ..).trans h₂.symm)⟩ }
  refine ⟨AddSubgroup.toZModSubmodule p B, ?_, fun _ => Iff.rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  unfold rate at hg
  rw [W.mem_iff, delta, map_sub, hv, hg, sub_self]

private theorem delta_sub {v : V} (hv : W.normal v = 1) (g h : W.stab G)
    (he : rate v g = rate v h) : rate v (g⁻¹ * h) = 1 ∧
      delta v (g⁻¹ * h) = delta v h - delta v g := by
  have ho : rate v (1 : W.stab G) = 1 := (congrArg W.normal (move_one (G := G) v)).trans hv
  have hz : delta v (1 : W.stab G) = 0 := sub_eq_zero.mpr (move_one (G := G) v)
  constructor
  · rw [rate_mul hv, ← he, ← rate_mul hv, inv_mul_cancel, ho]
  · have hd := delta_mul hv g⁻¹ g
    rw [inv_mul_cancel, hz] at hd
    have e := eq_neg_iff_add_eq_zero.mpr ((add_comm ..).trans hd.symm)
    rw [delta_mul hv, ← he, e, sub_eq_add_neg]

private theorem find_axis {v : V} (hv : W.normal v = 1) {U : Submodule K V}
    (hu : ∀ w, w ∈ U ↔ ∃ g : W.stab G, rate v g = 1 ∧ delta v g = w) :
    ∃ a : V, W.normal a = 1 ∧ ∀ g : W.stab G, delta v g - (rate v g - 1) • a ∈ U := by
  by_cases h : ∀ g : W.stab G, rate v g = 1
  · refine ⟨v, hv, fun g => ?_⟩
    rw [h g, sub_self, zero_smul, sub_zero]
    exact (hu _).mpr ⟨g, h g, rfl⟩
  push Not at h
  obtain ⟨r, hr⟩ := h
  have hn := sub_ne_zero.mpr hr
  refine ⟨(rate v r - 1)⁻¹ • delta v r, ?_, fun g => ?_⟩
  · rw [map_smul, delta, map_sub, hv, smul_eq_mul]
    exact inv_mul_cancel₀ hn
  · have he := delta_sub hv (r * g) (g * r) (by rw [rate_mul hv, rate_mul hv, mul_comm])
    have hm := (hu _).mpr ⟨_, he⟩
    rw [delta_mul hv, delta_mul hv] at hm
    have eq : delta v g - (rate v g - 1) • (rate v r - 1)⁻¹ • delta v r =
        (rate v r - 1)⁻¹ • ((delta v r + rate v r • delta v g) -
          (delta v g + rate v g • delta v r)) := by
      conv_lhs => lhs; rw [← inv_smul_smul₀ hn (delta v g)]
      module
    rw [eq]
    exact U.smul_mem _ hm

private theorem grid_equiv {v a : V} (hv : W.normal v = 1) {U : Submodule K V}
    (hu : ∀ w, w ∈ U ↔ ∃ g : W.stab G, rate v g = 1 ∧ delta v g = w)
    (ha : ∀ g : W.stab G, delta v g - (rate v g - 1) • a ∈ U)
    (f : W.stab G →* Kˣ) (hf : ∀ g, (f g).val = rate v g) :
    ∃ e : f.range × U ≃ W.stab G, ∀ z, delta v (e z) = (z.1.val.val - 1) • a + z.2.val := by
  let F : W.stab G → f.range × U := fun g => (f.rangeRestrict g, ⟨_, ha g⟩)
  have he (g : W.stab G) : delta v g = ((F g).1.val.val - 1) • a + (F g).2.val := by
    change delta v g = ((f g).val - 1) • a + (delta v g - (rate v g - 1) • a)
    rw [hf, add_sub_cancel]
  have hi : Function.Injective F := by
    intro g h e
    have hd : delta v g = delta v h := (he g).trans (by rw [e, ← he])
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply Matrix.mulVec_injective
    funext w
    change move g.val w = move h.val w
    rw [action_eq hv g, action_eq hv h, hd]
  have hs : Function.Surjective F := by
    rintro ⟨l, u⟩
    obtain ⟨g, rfl⟩ := f.rangeRestrict_surjective l
    obtain ⟨t, ht, he'⟩ := (hu _).mp (U.sub_mem u.property (ha g))
    refine ⟨g * t, Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext ?_)⟩
    · change (f (g * t)).val = (f g).val
      rw [hf, hf, rate_mul hv, ht, mul_one]
    · change delta v (g * t) - (rate v (g * t) - 1) • a = u.val
      rw [delta_mul hv, rate_mul hv, ht, mul_one, one_smul, he']
      abel
  let E := Equiv.ofBijective F ⟨hi, hs⟩
  refine ⟨E.symm, fun z => ?_⟩
  have hz : F (E.symm z) = z := E.apply_symm_apply z
  exact (he _).trans (by rw [hz])

/-- Over the prime field the pointwise stabilizer admits independent normal and tangential
parameters as in `Grid`, including when the group of normal multipliers is trivial. -/
theorem has_grid (W : Plane p n) (G : Gr) : Nonempty (W.Grid G) := by
  obtain ⟨v, hv⟩ := LinearMap.surjective_iff_ne_zero.mpr W.normal_ne 1
  obtain ⟨f, hf⟩ := rate_hom G hv
  obtain ⟨U, ht, hu⟩ := translations G hv
  obtain ⟨a, h, ha⟩ := find_axis hv hu
  obtain ⟨e, he⟩ := grid_equiv hv hu ha f hf
  refine ⟨⟨f.range, U, ht, a, h, e, fun z w => ?_⟩⟩
  change move (e z).val w = _
  rw [action_eq hv (e z) w, he]

/-- The scalar order times the prime raised to the translation dimension is the stabilizer
order, by `Nat.card_prod` and `Module.natCard_eq_pow_finrank`. -/
theorem Grid.card (D : W.Grid G) : Nat.card (W.stab G) =
    p ^ Module.finrank K D.space * Nat.card D.scales := by
  have hs : Nat.card D.space = Nat.card K ^ Module.finrank K D.space :=
    Module.natCard_eq_pow_finrank
  rw [← Nat.card_congr D.rows, Nat.card_prod, hs, Nat.card_zmod, mul_comm]

/-- In a stabilizer grid the hyperplane term counts the translation dimensions with weight
`p - 1` and adds the order of the scalar subgroup minus one. -/
theorem Grid.term (D : W.Grid G) : hyperplaneTerm G W.val =
    (((p - 1) * Module.finrank K D.space : ℕ) : ℚ) + (Nat.card D.scales : ℚ) - 1 := by
  let _ := Fintype.ofFinite D.scales
  have pos : 0 < Nat.card D.scales := Nat.card_pos
  have lt : Nat.card D.scales < p := by
    suffices Fintype.card D.scales < Fintype.card K by
      simpa only [ZMod.card, Nat.card_eq_fintype_card] using this
    apply Fintype.card_lt_of_injective_not_surjective (fun g : D.scales => g.val.val)
    · exact fun _ _ e => Subtype.ext (Units.ext e)
    · intro h
      obtain ⟨g, hg⟩ := h 0
      exact g.val.ne_zero hg
  have hp : p.Prime := Fact.out
  have he := Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt pos lt)
  unfold hyperplaneTerm
  dsimp only
  rw [← W.card_stab G, D.card, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) pos.ne',
    Finsupp.add_apply, he, add_zero, Nat.factorization_pow_self hp,
    Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

end MathlibExt.OrbitSeries.Plane

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimplyReducible.CharacterCounts

/-!
# Two families of simple representations

For a subgroup acting by scalars on a representation of a finite group, the
same scalars act on each simple constituent. Tensoring by that representation thus gives a matrix
from the ordinary sector (trivial action) to the sector with those scalars.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

variable {G H : Type} [Group G] [Group H]

/-- Each element of `S` acts on `V` by the specified scalar. -/
def ScalarOn (S : Subgroup G) (z : S → ℂ) (V : FDRep ℂ G) : Prop :=
  ∀ x : S, ∀ v : V, V.ρ x v = z x • v

/-- The simple classes on which `S` acts through `z`. -/
abbrev Sector (S : Subgroup G) (z : S → ℂ) := {i : Irr G // ScalarOn S z (rep i)}

variable {S : Subgroup G} {z w : S → ℂ} {V W : FDRep ℂ G}

/-- If a subgroup acts on `V` and `W` by scalars `z` and `w`, it acts on `V ⊗ W` by their
pointwise product. -/
theorem ScalarOn.tensor (hv : ScalarOn S z V) (hw : ScalarOn S w W) :
    ScalarOn S (z * w) (V ⊗ W) := by
  intro x v
  change TensorProduct.map (V.ρ x) (W.ρ x) v = (z x * w x) • v
  induction v using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.map_tmul, hv, hw, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul, mul_comm]
  | add u v hu hv => rw [map_add, hu, hv, smul_add]

/-- If a subgroup acts on `V` by scalars `z`, each element `x` of the subgroup acts on the
contragredient of `V` by `z x⁻¹`. -/
theorem ScalarOn.dual (hv : ScalarOn S z V) :
    ScalarOn S (fun x => z x⁻¹) (SimplyReducible.contr V) := by
  intro x f
  apply LinearMap.ext
  intro v
  change f (V.ρ (x⁻¹ : S) v) = z x⁻¹ * f v
  rw [hv, map_smul, smul_eq_mul]

/-- If a subgroup of a finite group acts on `V` by scalars `z`, it acts by the same scalars on any
simple `W` admitting a nonzero equivariant map to `V`. -/
theorem ScalarOn.of_pair [Finite G] [Simple W] (hv : ScalarOn S z V) (h : pair V W ≠ 0) :
    ScalarOn S z W := by
  let := irreducible_of_simple_fdrep G W
  rw [pair_intertwining] at h
  have : Nontrivial (Representation.IntertwiningMap W.ρ V.ρ) :=
    Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero h)
  obtain ⟨u, hu⟩ := exists_ne (0 : Representation.IntertwiningMap W.ρ V.ρ)
  intro x v
  apply (Representation.IsIrreducible.injective_or_eq_zero u).resolve_right hu
  rw [Representation.IntertwiningMap.isIntertwining, hv, map_smul]

variable [Fintype G]

/-- Every subgroup of a finite group acts by the constant scalar one on the chosen representative
of the trivial class. -/
theorem scalar_triv (S : Subgroup G) : ScalarOn S 1 (rep (Irr.triv G)) := by
  let T := FDRep.of (Representation.trivial ℂ G ℂ)
  have ht : ScalarOn S 1 T := by
    intro x v
    rw [Pi.one_apply, one_smul]
    rfl
  apply ht.of_pair
  have h : pair T (rep (Irr.triv G)) = pair (rep (Irr.triv G)) (rep (Irr.triv G)) := by
    apply pair_congr
    intro g
    rw [char_triv]
    change (Representation.trivial ℂ G ℂ).character g * _ = _
    rw [CharacterTheory.character_trivial, char_triv]
  rw [h, pair_self]
  exact one_ne_zero

open Classical in
/-- For a finite group, the simple classes on which a subgroup `S` acts by prescribed scalars `z`
form a finite type. -/
noncomputable instance fintypeSector (S : Subgroup G) (z : S → ℂ) : Fintype (Sector S z) :=
  Fintype.ofFinite _

private theorem ScalarOn.sum_sector (hv : ScalarOn S z V) (a : Irr G → ℕ) :
    ∑ k : Sector S z, a k * pair V (rep k.val) =
      ∑ i : Irr G, a i * pair V (rep i) := by
  refine Fintype.sum_of_injective (fun i : Sector S z => i.val) Subtype.val_injective _
    (fun i => a i * pair V (rep i)) ?_ (fun _ => rfl)
  intro i hi
  have h : pair V (rep i) = 0 := by
    by_contra he
    exact hi ⟨⟨i, hv.of_pair he⟩, rfl⟩
  rw [h, mul_zero]

/-- The dimension of the space of equivariant maps from `k` to the tensor product of
`V` with the ordinary simple `i`. For a finite group this is the multiplicity of `k`. -/
abbrev incidence (V : FDRep ℂ G) (i : Sector S 1) (k : Sector S z) : ℕ :=
  pair (V ⊗ rep i.val) (rep k.val)

omit [Fintype G] in
private theorem ScalarOn.forward (hv : ScalarOn S z V) (i : Sector S 1) :
    ScalarOn S z (V ⊗ rep i.val) := by
  simpa only [mul_one] using hv.tensor i.property

omit [Fintype G] in
private theorem ScalarOn.backward (hv : ScalarOn S z V) (hz : ∀ x, z x⁻¹ * z x = 1)
    (k : Sector S z) : ScalarOn S 1 (contr V ⊗ rep k.val) := by
  have h : (fun x : S => z x⁻¹) * z = 1 := funext hz
  rw [← h]
  exact hv.dual.tensor k.property

omit [Fintype G] in
private theorem incidence_adj [Finite G] (V : FDRep ℂ G) (i : Sector S 1) (k : Sector S z) :
    incidence V i k = pair (contr V ⊗ rep k.val) (rep i.val) := by
  unfold incidence
  rw [pair_comm]
  apply pair_congr
  intro g
  simp only [FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual]
  ring

/-- Suppose a subgroup `S` of a finite group acts on `V` by scalars `z`. For a simple class `i`
trivial on `S`, summing row `i` of the incidence matrix over the `z`-sector with weights given by
the column degrees gives the product of the degrees of `V` and `i`. -/
theorem ScalarOn.row_deg (hv : ScalarOn S z V) (i : Sector S 1) :
    ∑ k : Sector S z, deg (rep k.val) * incidence V i k = deg V * deg (rep i.val) := by
  rw [(hv.forward i).sum_sector (fun j => deg (rep j)), sum_deg, deg_tensor]

/-- Suppose a subgroup `S` of a finite group acts on `V` by scalars `z` with `z x⁻¹ * z x = 1` for
every `x`. For a simple class `k` in the `z`-sector, summing column `k` over the classes trivial
on `S` with weights given by their degrees gives the product of the degrees of `V` and `k`. -/
theorem ScalarOn.col_deg (hv : ScalarOn S z V) (hz : ∀ x, z x⁻¹ * z x = 1)
    (k : Sector S z) :
    ∑ i : Sector S 1, deg (rep i.val) * incidence V i k = deg V * deg (rep k.val) := by
  simp_rw [incidence_adj]
  rw [(hv.backward hz k).sum_sector (fun j => deg (rep j)), sum_deg, deg_tensor, deg_contr]

private theorem ScalarOn.pair_sector (hv : ScalarOn S z V) (W : FDRep ℂ G) :
    ∑ k : Sector S z, pair V (rep k.val) * pair W (rep k.val) = pair V W := by
  rw [pair_comm, ← sum_pair, ← hv.sum_sector (fun j => pair W (rep j))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Suppose a subgroup `S` of a finite group acts on `V` by scalars `z`. For any representation
`W` and simple classes `i, j` trivial on `S`, the dot product over the `z`-sector of row `i` for
`V` and row `j` for `W` equals the multiplicity of `j` in `contr W ⊗ (V ⊗ rep i.val)`. -/
theorem ScalarOn.rows (hv : ScalarOn S z V) (W : FDRep ℂ G) (i j : Sector S 1) :
    ∑ k : Sector S z, incidence V i k * incidence W j k =
      pair (contr W ⊗ (V ⊗ rep i.val)) (rep j.val) := by
  rw [(hv.forward i).pair_sector (W ⊗ rep j.val)]
  apply pair_congr
  intro g
  simp only [FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual]
  ring

private theorem ScalarOn.cols (hv : ScalarOn S z V) (hz : ∀ x, z x⁻¹ * z x = 1)
    (k l : Sector S z) :
    ∑ j : Sector S 1, incidence V j k * incidence V j l =
      pair (V ⊗ (contr V ⊗ rep k.val)) (rep l.val) := by
  simp_rw [incidence_adj]
  rw [(hv.backward hz k).pair_sector (contr V ⊗ rep l.val)]
  apply pair_congr
  intro g
  simp only [FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual, inv_inv]
  ring

/-- Suppose `V` and `W` have the same scalar action `z` on a subgroup of a finite
group, with reciprocal scalars at inverses. For their incidence matrices `A` and `B`,
the products `(A Aᵀ) B` and `B (Aᵀ A)` agree entrywise. -/
theorem ScalarOn.commute (hv : ScalarOn S z V) (hw : ScalarOn S z W)
    (hz : ∀ x, z x⁻¹ * z x = 1) (k : Sector S z) (i : Sector S 1) :
    ∑ j : Sector S 1, incidence W j k *
      (∑ l : Sector S z, incidence V i l * incidence V j l) =
    ∑ l : Sector S z, incidence W i l *
      (∑ j : Sector S 1, incidence V j k * incidence V j l) := by
  simp_rw [hv.rows V i, hv.cols hz k, incidence_adj W _ k]
  rw [(hw.backward hz k).pair_sector (contr V ⊗ (V ⊗ rep i.val)),
    (hw.forward i).pair_sector (V ⊗ (contr V ⊗ rep k.val)), pair_comm (W ⊗ rep i.val)]
  apply pair_congr
  intro g
  simp only [FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual, inv_inv]
  ring

/-- If a subgroup of a finite group acts on a simple representation `V` by scalars `z`, the sum of
the incidence entries in the trivial row over the `z`-sector is at most one. -/
theorem ScalarOn.unit_row [Simple V] (hv : ScalarOn S z V) :
    ∑ k : Sector S z, incidence V ⟨Irr.triv G, scalar_triv S⟩ k ≤ 1 := by
  let i : Sector S 1 := ⟨Irr.triv G, scalar_triv S⟩
  calc
    _ ≤ ∑ k : Sector S z, incidence V i k * incidence V i k :=
      sum_le_sum fun _ _ => Nat.le_mul_self _
    _ = pair V V := by
      rw [hv.rows]
      apply pair_congr
      intro g
      dsimp only [i]
      simp only [FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual, char_triv,
        mul_one, mul_comm]
    _ = 1 := pair_self V

end SimplyReducible

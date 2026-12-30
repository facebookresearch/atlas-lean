/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.Find

/-!
# Minimal factorizations into conjugates of relator powers

The cost is the number of conjugates, not the sum of the absolute exponents. A factorization of
minimal cost exists and its total absolute exponent is at least that cost.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

variable {G : Type*} [Group G]

/-- A conjugator together with a nonzero signed exponent. -/
public abbrev ConjugateFactor (G : Type*) := G × {k : ℤ // k ≠ 0}

/-- Evaluate a conjugate of a nonzero power of `w`. -/
@[expose] public def factorValue (w : G) (f : ConjugateFactor G) : G := f.1 * w ^ f.2.val * f.1⁻¹

private theorem factorization {w a : G} (ha : a ∈ Subgroup.normalClosure {w}) :
    ∃ cs : List (ConjugateFactor G), (cs.map (factorValue w)).prod = a := by
  let P (x : G) := ∃ cs : List (ConjugateFactor G), (cs.map (factorValue w)).prod = x
  have conj {z : G} (hz : z ∈ Group.conjugatesOfSet {w}) : ∃ t : G, t * w * t⁻¹ = z := by
    obtain ⟨v, hv, h⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    exact isConj_iff.mp ((Set.mem_singleton_iff.mp hv) ▸ h)
  apply Subgroup.closure_induction_left (p := fun x _ ↦ P x) _ _ _ ha
  · exact ⟨[], rfl⟩
  · intro z hz y _ hy
    obtain ⟨t, rfl⟩ := conj hz
    obtain ⟨cs, hcs⟩ := hy
    exact ⟨(t, ⟨1, by decide⟩) :: cs, by simp [factorValue, ← hcs]⟩
  · intro z hz y _ hy
    obtain ⟨t, rfl⟩ := conj hz
    obtain ⟨cs, hcs⟩ := hy
    exact ⟨(t, ⟨-1, by decide⟩) :: cs, by simp [factorValue, ← hcs, mul_assoc]⟩

/-- Minimality and the absolute-degree bound hold for one and the same factorization. -/
public theorem minimal_factorization {w a : G} (ha : a ∈ Subgroup.normalClosure {w}) :
    ∃ cs : List (ConjugateFactor G), (cs.map (factorValue w)).prod = a ∧
      cs.length ≤ (cs.map fun f ↦ f.2.val.natAbs).sum ∧
      ∀ ds : List (ConjugateFactor G),
        (ds.map (factorValue w)).prod = a → cs.length ≤ ds.length := by
  classical
  have ex : ∃ k, ∃ cs : List (ConjugateFactor G),
      cs.length = k ∧ (cs.map (factorValue w)).prod = a := by
    obtain ⟨cs, hc⟩ := factorization ha
    exact ⟨_, cs, rfl, hc⟩
  obtain ⟨cs, hlen, hc⟩ := Nat.find_spec ex
  have bound (ds : List (ConjugateFactor G)) : ds.length ≤ (ds.map fun f ↦ f.2.val.natAbs).sum := by
    induction ds with
    | nil => rfl
    | cons f ds ih =>
      have hp := Int.natAbs_pos.mpr f.2.property
      simpa only [List.length_cons, List.map_cons, List.sum_cons] using
        (show ds.length + 1 ≤ f.2.val.natAbs + (ds.map fun t ↦ t.2.val.natAbs).sum by omega)
  exact ⟨cs, hc, bound cs, fun ds hds ↦ hlen ▸ Nat.find_min' ex ⟨ds, rfl, hds⟩⟩

/-- Applying the inverse conclusion to the reversed list of inverse powers preserves the
minimal number of factors. This permits either orientation of the distinguished boundary. -/
public theorem inverse_factorization (w : G) (ds : List (ConjugateFactor G)) :
    ∃ cs : List (ConjugateFactor G), cs.length = ds.length ∧
      (cs.map (factorValue w)).prod = ((ds.map (factorValue w)).prod)⁻¹ := by
  let flip (d : ConjugateFactor G) : ConjugateFactor G := (d.1, ⟨-d.2.val, neg_ne_zero.mpr d.2.2⟩)
  have hf (d : ConjugateFactor G) : factorValue w (flip d) = (factorValue w d)⁻¹ := by
    simp [factorValue, flip, mul_assoc]
  refine ⟨(ds.map flip).reverse, by simp, ?_⟩
  simp only [List.map_reverse, List.map_map, Function.comp_def, hf, List.prod_inv_reverse]

/-- The image of `w` under conjugation by `t`, raised to `e`, is the corresponding conjugate
of the power of `w`. -/
private theorem factor_pow (t w : G) (e : ℤ) : (t * w * t⁻¹) ^ e = t * w ^ e * t⁻¹ :=
  (map_zpow (MulAut.conj t) w e).symm

/-- If the product between two factors transports the conjugated relator of the second to
that of the first, the two powers can be merged (or deleted if the exponents cancel).
Consequently such a pair cannot occur in a minimum-length factorization. -/
public theorem shorter_of_matching_factors (w : G) (u m v : List (ConjugateFactor G))
    (a b : ConjugateFactor G)
    (hm : a.1 * w * a.1⁻¹ = ((m.map (factorValue w)).prod * b.1) * w *
      ((m.map (factorValue w)).prod * b.1)⁻¹) :
    ∃ ds : List (ConjugateFactor G), ds.length < (u ++ a :: m ++ b :: v).length ∧
      (ds.map (factorValue w)).prod = ((u ++ a :: m ++ b :: v).map (factorValue w)).prod := by
  let M := (m.map (factorValue w)).prod
  let s := a.2.val + b.2.val
  have comb : factorValue w a * M * factorValue w b = M * (b.1 * w ^ s * b.1⁻¹) := by
    unfold factorValue
    rw [← factor_pow a.1, hm, factor_pow, mul_inv_rev]
    change M * b.1 * w ^ a.2.val * (b.1⁻¹ * M⁻¹) * M * (b.1 * w ^ b.2.val * b.1⁻¹) = _
    simp [s, zpow_add, mul_assoc]
  by_cases hz : s = 0
  · refine ⟨u ++ m ++ v, by simp; omega, ?_⟩
    have he : factorValue w a * M * factorValue w b = M := by simpa [hz] using comb
    simpa only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, M,
      mul_assoc] using
      congrArg (fun z ↦ (u.map (factorValue w)).prod * z * (v.map (factorValue w)).prod) he.symm
  · let f : ConjugateFactor G := (b.1, ⟨s, hz⟩)
    refine ⟨u ++ m ++ f :: v, by simp, ?_⟩
    have he : M * factorValue w f = factorValue w a * M * factorValue w b := comb.symm
    simpa only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, M,
      mul_assoc] using
      congrArg (fun z ↦ (u.map (factorValue w)).prod * z * (v.map (factorValue w)).prod) he

end MathlibExt.GroupTheory.WiegoldNormalRank

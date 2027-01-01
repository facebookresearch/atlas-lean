/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerCohomology
public import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerTorsionImage
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

/-! # The Selmer group of an elliptic curve

Let `W` be an elliptic curve over a field `K`, let `m` be a natural number, and let
`f : V → Type u` be a family of field extensions of `K`. With
`ContinuousCohomology.tateShafarevich f W.galoisPoints 1`, Mathlib's Tate-Shafarevich group of the
discrete `Field.absoluteGaloisGroup K`-module `W.galoisPoints` of points over `AlgebraicClosure K`
(the classes in `H¹(G_K, W(AlgebraicClosure K))` that vanish under restriction along
`Field.absoluteGaloisGroup.map (algebraMap K (f v))` for every `v`), the `m`-Selmer group
`WeierstrassCurve.selmerGroup W f m` is its preimage under the map
`H¹(G_K, W[m]) → H¹(G_K, W(AlgebraicClosure K))` induced by the inclusion of the `m`-torsion
points. That map restricts to `WeierstrassCurve.selmerToSha W f m` from the Selmer group to the
Tate-Shafarevich group.

For `K` perfect, `W` elliptic and `m ≠ 0`, the Kummer map `WeierstrassCurve.kummerMap` lands in
the Selmer group (`WeierstrassCurve.range_kummerMap_le_selmerGroup`), which gives
`WeierstrassCurve.kummerMapSelmer`, and the sequence
`0 → W(K)/mW(K) → Sel_m → Ш[m] → 0` is exact: the kernel of `kummerMapSelmer` is `m • ⊤`
(`WeierstrassCurve.ker_kummerMapSelmer`), its range is the kernel of `selmerToSha`
(`WeierstrassCurve.range_kummerMapSelmer`), and the range of `selmerToSha` is the `m`-torsion
`AddSubgroup.torsionBy _ m` of the Tate-Shafarevich group (`WeierstrassCurve.range_selmerToSha`).
The last statement also holds for `m = 0`, so it does not assume `m ≠ 0`.
Here `G_K = Field.absoluteGaloisGroup K`, and cohomology groups are the underlying `ℤ`-modules of
continuous cohomology.
-/

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve.Affine Pointwise

universe u v

namespace WeierstrassCurve

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)
  {V : Type v} (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)] (m : ℕ)

/-- The `m`-Selmer group of the Weierstrass curve `W` over `K` relative to the family `f` of field
extensions of `K`: the preimage of the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevich f W.galoisPoints 1` under the map
`H¹(G_K, W[m]) → H¹(G_K, W(AlgebraicClosure K))` on continuous cohomology of
`G_K = Field.absoluteGaloisGroup K` induced by the inclusion
`W.toAffine.torsionTopRepι (AlgebraicClosure K) m` of the `m`-torsion points. -/
noncomputable def selmerGroup :
    AddSubgroup (continuousCohomology 1 (W.galoisTorsion m)).toModuleCat :=
  (ContinuousCohomology.tateShafarevich f W.galoisPoints 1).comap
    (ContinuousCohomology.map (X := W.galoisTorsion m) (.id _)
      (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1).hom.toAddMonoidHom

-- Membership in the Selmer group, by definition.
theorem mem_selmerGroup (c : (continuousCohomology 1 (W.galoisTorsion m)).toModuleCat) :
    c ∈ W.selmerGroup f m ↔ (ContinuousCohomology.map (X := W.galoisTorsion m) (.id _)
      (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1).hom c ∈
        ContinuousCohomology.tateShafarevich f W.galoisPoints 1 :=
  Iff.rfl

/-- The map from the `m`-Selmer group `W.selmerGroup f m` to the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevich f W.galoisPoints 1`: the restriction of the map
`H¹(G_K, W[m]) → H¹(G_K, W(AlgebraicClosure K))` induced by the inclusion
`W.toAffine.torsionTopRepι (AlgebraicClosure K) m` of the `m`-torsion points. -/
noncomputable def selmerToSha :
    W.selmerGroup f m →+ ContinuousCohomology.tateShafarevich f W.galoisPoints 1 :=
  ((ContinuousCohomology.map (X := W.galoisTorsion m) (.id _)
      (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1).hom.toAddMonoidHom.comp
    (W.selmerGroup f m).subtype).codRestrict _ fun c => c.2

-- The value of `selmerToSha`, by definition.
theorem coe_selmerToSha_apply (c : W.selmerGroup f m) :
    (W.selmerToSha f m c : (continuousCohomology 1 W.galoisPoints).toModuleCat) =
      (ContinuousCohomology.map (X := W.galoisTorsion m) (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1).hom c :=
  rfl

variable [DecidableEq K] [PerfectField K] [W.IsElliptic] {m}

/-- Let `W` be an elliptic curve over a perfect field `K`, let `f` be a family of field extensions
of `K` and let `m ≠ 0` be a natural number. Then the range of the Kummer map `W.kummerMap hm` is
contained in the `m`-Selmer group `W.selmerGroup f m`. -/
theorem range_kummerMap_le_selmerGroup (hm : m ≠ 0) :
    (W.kummerMap hm).range ≤ W.selmerGroup f m := by
  intro c hc
  rw [W.range_kummerMap hm] at hc
  have h0 : (ContinuousCohomology.map (X := W.galoisTorsion m) (.id _)
      (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1).hom c = 0 := hc
  exact (W.mem_selmerGroup f m c).2 (h0 ▸ zero_mem _)

/-- The Kummer map `W.kummerMap hm` of the elliptic curve `W` over the perfect field `K` for
`m ≠ 0`, with codomain restricted to the `m`-Selmer group `W.selmerGroup f m`
(`WeierstrassCurve.range_kummerMap_le_selmerGroup`). -/
noncomputable def kummerMapSelmer (hm : m ≠ 0) : (W.toAffine⁄K).Point →+ W.selmerGroup f m :=
  (W.kummerMap hm).codRestrict _ fun P => W.range_kummerMap_le_selmerGroup f hm ⟨P, rfl⟩

-- The value of `kummerMapSelmer`, by definition.
theorem coe_kummerMapSelmer_apply (hm : m ≠ 0) (P : (W.toAffine⁄K).Point) :
    (W.kummerMapSelmer f hm P : (continuousCohomology 1 (W.galoisTorsion m)).toModuleCat) =
      W.kummerMap hm P :=
  rfl

/-- Let `W` be an elliptic curve over a perfect field `K`, let `f` be a family of field extensions
of `K` and let `m ≠ 0` be a natural number. Then the kernel of the Kummer map into the `m`-Selmer
group, `W.kummerMapSelmer f hm`, is `m • ⊤`, the subgroup of `m`-th multiples of points of `W`
over `K`. -/
theorem ker_kummerMapSelmer (hm : m ≠ 0) :
    (W.kummerMapSelmer f hm).ker = m • (⊤ : AddSubgroup (W.toAffine⁄K).Point) := by
  rw [kummerMapSelmer, AddMonoidHom.ker_codRestrict]
  exact W.ker_kummerMap hm

/-- Let `W` be an elliptic curve over a perfect field `K`, let `f` be a family of field extensions
of `K` and let `m ≠ 0` be a natural number. Then the range of the Kummer map into the `m`-Selmer
group, `W.kummerMapSelmer f hm`, is the kernel of the map `W.selmerToSha f m` from the Selmer
group to the Tate-Shafarevich group. -/
theorem range_kummerMapSelmer (hm : m ≠ 0) :
    (W.kummerMapSelmer f hm).range = (W.selmerToSha f m).ker := by
  ext c
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, ← Subtype.coe_inj, coe_selmerToSha_apply,
    ZeroMemClass.coe_zero]
  refine (exists_congr fun P => Subtype.ext_iff).trans ?_
  exact AddMonoidHom.mem_range.symm.trans ((SetLike.ext_iff.1 (W.range_kummerMap hm) c.1).trans
    Iff.rfl)

omit [DecidableEq K] in
/-- Let `W` be an elliptic curve over a perfect field `K`, let `f` be a family of field extensions
of `K` and let `m` be a natural number. Then the range of the map `W.selmerToSha f m` from the
`m`-Selmer group to the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevich f W.galoisPoints 1` is the `m`-torsion subgroup
`AddSubgroup.torsionBy _ m` of the Tate-Shafarevich group. The usual statement, for `m ≠ 0`, is
the special case; for `m = 0` both sides are the whole Tate-Shafarevich group. -/
theorem range_selmerToSha :
    (W.selmerToSha f m).range =
      AddSubgroup.torsionBy (ContinuousCohomology.tateShafarevich f W.galoisPoints 1) m := by
  have h := W.range_map_torsionTopRepι (m := m) 1
  ext x
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : (W.selmerToSha f m c : (continuousCohomology 1 W.galoisPoints).toModuleCat) ∈
        Submodule.torsionBy ℤ _ (m : ℤ) := h ▸ LinearMap.mem_range_self _ c.1
    exact show (m : ℤ) • W.selmerToSha f m c = 0 from
      Subtype.ext ((int_smul_eq_zsmul _ _ _).symm.trans
        ((Submodule.mem_torsionBy_iff _ _).1 hc))
  · intro hx
    have hx' : (x : (continuousCohomology 1 W.galoisPoints).toModuleCat) ∈
        Submodule.torsionBy ℤ _ (m : ℤ) :=
      (Submodule.mem_torsionBy_iff _ _).2 ((int_smul_eq_zsmul _ _ _).trans
        (congrArg Subtype.val (show (m : ℤ) • x = 0 from hx)))
    rw [← h] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact ⟨⟨c, (W.mem_selmerGroup f m c).2 (hc ▸ x.2)⟩, Subtype.ext hc⟩

end WeierstrassCurve

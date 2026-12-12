/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.SelmerSha

/-!
# The Selmer group of an elliptic curve

Membership in the Selmer group through Mathlib's description of the Tate-Shafarevich group, and
the exact sequence `0 → W(K)/mW(K) → Sel_m → Ш[m] → 0` read pointwise: the kernel of the Kummer
map into the Selmer group, the injectivity of the induced map on the quotient, exactness in the
middle as `Function.Exact`, and the surjectivity onto the `m`-torsion of the Tate-Shafarevich group.
-/

open CategoryTheory
open scoped WeierstrassCurve.Affine Pointwise

universe u v

namespace MathlibExtTest.SelmerSha

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)
  {V : Type v} (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]

example (m : ℕ) (c : (continuousCohomology 1 (W.galoisTorsion m)).toModuleCat) :
    c ∈ W.selmerGroup f m ↔ ∀ v, (ContinuousCohomology.map
      (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) 1).hom
        ((ContinuousCohomology.map (X := W.galoisTorsion m) (.id _)
          (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1).hom c) = 0 :=
  (W.mem_selmerGroup f m c).trans (ContinuousCohomology.mem_tateShafarevich _ _ _ _)

variable [DecidableEq K] [PerfectField K] [W.IsElliptic] {m : ℕ}

example (hm : m ≠ 0) (P : (W.toAffine⁄K).Point) :
    W.kummerMapSelmer f hm P = 0 ↔ ∃ Q : (W.toAffine⁄K).Point, m • Q = P := by
  rw [← AddMonoidHom.mem_ker, W.ker_kummerMapSelmer f hm,
    AddSubgroup.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨Q, _, h⟩ => ⟨Q, h⟩, fun ⟨Q, h⟩ => ⟨Q, trivial, h⟩⟩

example (hm : m ≠ 0) :
    Function.Injective (QuotientAddGroup.kerLift (W.kummerMapSelmer f hm)) :=
  QuotientAddGroup.kerLift_injective _

example (hm : m ≠ 0) :
    Function.Exact (W.kummerMapSelmer f hm) (W.selmerToSha f m) :=
  AddMonoidHom.exact_iff.2 (W.range_kummerMapSelmer f hm).symm

example (hm : m ≠ 0) (x : ContinuousCohomology.tateShafarevich f W.galoisPoints 1)
    (hx : (m : ℤ) • x = 0) : ∃ c, W.selmerToSha f m c = x :=
  AddMonoidHom.mem_range.1 ((W.range_selmerToSha f hm).symm ▸ hx)

example (P : (W.toAffine⁄K).Point) :
    W.selmerToSha f 2 (W.kummerMapSelmer f two_ne_zero P) = 0 :=
  AddMonoidHom.mem_ker.1
    (W.range_kummerMapSelmer f two_ne_zero ▸ (⟨P, rfl⟩ : W.kummerMapSelmer f two_ne_zero P ∈
      (W.kummerMapSelmer f two_ne_zero).range))

end MathlibExtTest.SelmerSha

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.SectionTrace

@[expose] public noncomputable section

/-!
# Independent obstruction classes by a dimension bound
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Charts k K} {a b c : K}

-- The pair `1, b` generates the line with transition `a`.
structure BasePointFree (X : Charts k K) (a b : K) : Prop where
  integral : a ∈ X.A
  sec : b ∈ X.scalars a
  base : ∀ v, a * v ∈ X.A → a * (b * v) ∈ X.A → v ∈ X.A

private theorem BasePointFree.lower (hc : BasePointFree X a c) {d : K}
    (hd : d ∈ X.scalars (a * a)) (hcd : c * d ∈ X.scalars (a * a)) : d ∈ X.scalars a := by
  have h1 := (Charts.mem_scalars d).mp hd
  have h2 := (Charts.mem_scalars _).mp hcd
  apply (Charts.mem_scalars d).mpr
  refine ⟨h1.1, hc.base _ ?_ ?_⟩
  · rw [← mul_assoc]; exact h1.2
  · rw [show a * (c * (a * d)) = a * a * (c * d) by ring]; exact h2.2

private theorem BasePointFree.lower_right (hb : BasePointFree X (a * a) b)
    (hc : BasePointFree X a c) {u v d : K} (hu : u ∈ X.scalars (a * a))
    (hv : v ∈ X.scalars (a * a)) (hd : d ∈ X.scalars (a * a)) (he : u + b * v = c * d) :
    v ∈ X.scalars a := by
  have h1 := (Charts.mem_scalars _).mp hv
  apply (Charts.mem_scalars _).mpr
  refine ⟨h1.1, hb.base _ ?_ ?_⟩
  · rw [show a * a * (a * v) = a * (a * a * v) by ring]
    exact X.A.mul_mem hc.integral h1.2
  · have ht : a * a * (b * (a * v)) = a * c * (a * a * d) - a * (a * a * u) := by
      calc
        _ = a * a * a * ((u + b * v) - u) := by ring
        _ = _ := by rw [he]; ring
    rw [ht]
    exact X.A.sub_mem (X.A.mul_mem ((Charts.mem_scalars _).mp hc.sec).2
      ((Charts.mem_scalars _).mp hd).2) (X.A.mul_mem hc.integral ((Charts.mem_scalars _).mp hu).2)

private theorem two_independent {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V]
    (f : V →ₗ[k] W) (h : 2 ≤ finrank k (LinearMap.range f)) :
    ∃ d e, ∀ x y : k, x • f d + y • f e = 0 → x = 0 ∧ y = 0 := by
  let b := finBasis k (LinearMap.range f)
  let i := (⟨0, by omega⟩ : Fin (finrank k (LinearMap.range f)))
  let j := (⟨1, by omega⟩ : Fin (finrank k (LinearMap.range f)))
  obtain ⟨d, hd⟩ := (b i).property
  obtain ⟨e, he⟩ := (b j).property
  refine ⟨d, e, fun x y hxy ↦ ?_⟩
  rw [hd, he] at hxy
  have h0 : x • b i + y • b j = 0 := Subtype.ext hxy
  have hij : i ≠ j := by intro hij; have := congrArg Fin.val hij; exact Nat.zero_ne_one this
  have h1 := congrArg (b.coord i) h0
  have h2 := congrArg (b.coord j) h0
  constructor
  · simpa [Basis.coord_apply, hij, hij.symm] using h1
  · simpa [Basis.coord_apply, hij, hij.symm] using h2

-- If the dimension of the space of sections of the square exceeds twice that for the
-- line by at least two, the two pencils supply independent obstruction classes.
theorem scalarPencil_of_dim (hb : BasePointFree X (a * a) b) (hc : BasePointFree X a c)
    [FiniteDimensional k (X.scalars a)] [FiniteDimensional k (X.scalars (a * a))]
    (h : 2 * finrank k (X.scalars a) + 2 ≤ finrank k (X.scalars (a * a))) :
    ∃ d e, ScalarPencil X (a * a) b c d e := by
  let P := X.scalars a
  let Q := X.scalars (a * a)
  let f := (Q.mkQ.comp (LinearMap.mulLeft k c)).domRestrict Q
  let g := (Q.mkQ.comp (LinearMap.mulLeft k b)).domRestrict P
  let S := LinearMap.range g
  let F := S.mkQ.comp f
  have h1 : finrank k (LinearMap.ker f) ≤ finrank k P := by
    have hk : ∀ z : LinearMap.ker f, z.val.val ∈ P := by
      intro z
      apply hc.lower z.val.property
      exact (Submodule.Quotient.mk_eq_zero Q).mp z.property
    let j := (Q.subtype.comp (LinearMap.ker f).subtype).codRestrict P hk
    exact LinearMap.finrank_le_finrank_of_injective (f := j)
      (fun x y e ↦ Subtype.ext (Subtype.ext (congrArg (fun z : P ↦ z.val) e)))
  have h2 : finrank k S ≤ finrank k P := g.finrank_range_le
  have h3 := f.finrank_range_add_finrank_ker
  have h4 := map_inf_ker_dim (LinearMap.range f) S.mkQ
  rw [Submodule.ker_mkQ, ← LinearMap.range_comp] at h4
  have h5 := Submodule.finrank_mono (inf_le_right : LinearMap.range f ⊓ S ≤ S)
  have hf : 2 ≤ finrank k (LinearMap.range F) := by
    change 2 * finrank k P + 2 ≤ finrank k Q at h
    change 2 ≤ finrank k (LinearMap.range (S.mkQ.comp f))
    omega
  obtain ⟨d, e, he⟩ := two_independent F hf
  have hcm : c ∈ Q := by
    have hh := (Charts.mem_scalars _).mp hc.sec
    refine (Charts.mem_scalars _).mpr ⟨hh.1, ?_⟩
    rw [mul_assoc]
    exact X.A.mul_mem hc.integral hh.2
  refine ⟨d.val, e.val, hb.integral, ⟨hb.sec, hcm, d.property, e.property⟩, hb.base, ?_⟩
  intro u hu v hv x y hxy
  let z : Q := x • d + y • e
  have hz : u + b * v = c * z.val := by
    change _ = c * (x • d.val + y • e.val)
    rw [mul_add, mul_smul_comm, mul_smul_comm]
    exact hxy
  have hv' := hb.lower_right hc hu hv z.property hz
  apply he x y
  rw [← map_smul, ← map_smul, ← map_add]
  apply (Submodule.Quotient.mk_eq_zero S).mpr
  refine ⟨⟨v, hv'⟩, ?_⟩
  change Q.mkQ (b * v) = Q.mkQ (c * z.val)
  rw [← hz, map_add, show Q.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero Q).mpr hu, zero_add]

end MathlibExt.LinearAlgebra.SectionPencil.Internal

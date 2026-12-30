/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CopyFamily

/-!
# Each copy is moved by the Sylow slice of its own side
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Remak
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G] {S Q : Subgroup G}

/-- The `i`th component of the family's coordinate map. -/
abbrev row (d : Family S Q) (i : Fin d.n) := (Pi.evalMonoidHom (fun _ : Fin d.n => PQ) i).comp d.f

/-- Every copy in a family lies inside the subgroup being decomposed. -/
theorem copy_le (d : Family S Q) (i : Fin d.n) : d.W i ≤ S :=
  le_sup_left.trans ((d.axis_eq i).le.trans (map_subtype_le _))

/-- An element of a different copy has trivial projection in this coordinate. -/
theorem off_row (d : Family S Q) {i j : Fin d.n} (h : i ≠ j) {v : S} (hv :
    v.val ∈ d.W j) : row d i v = 1 := by
  have hm : v.val ∈ pre S d.f (axis j) :=
    ((d.axis_eq j) ▸ (show d.W j ≤ d.W j ⊔ innerCenter S from le_sup_left) hv)
  obtain ⟨w, hw, he⟩ := hm
  obtain ⟨p, hp⟩ := hw
  have hvw : w = v := Subtype.ext he
  change d.f v i = 1; rw [← hvw, ← hp]; exact Pi.mulSingle_eq_of_ne (M := fun _ : Fin d.n => PQ) h p

/-- Every coordinate projection kills the center of `S`. -/
theorem center_row (d : Family S Q) (i : Fin d.n) {v : S} (hv : v.val ∈ innerCenter S) :
    row d i v = 1 := by
  have h : v ∈ center S := mem_center_iff.mpr fun w =>
    Subtype.ext (mem_centralizer_iff.mp hv.2 _ w.property)
  exact congrFun (d.ker.ge h : d.f v = 1) i

/-- If a five-subgroup of the operators generates the normal subgroup `S` by commutators, it
generates each of the family's copies by commutators as well. -/
theorem own_moved [S.Normal] (d : Family S Q) (K : Subgroup G) (hK : IsPGroup 5 K) (hk : K ≤ Q)
    (hgen : ⁅S, K⁆ = S) (i : Fin d.n) : ⁅d.W i, K⁆ = d.W i := by
  apply (copy_dichotomy _ _ (d.iso i) hK (hk.trans (d.norm i))).resolve_left
  intro hzero
  have zn : (innerCenter S).Normal := by unfold innerCenter; infer_instance
  let r := row d i
  have fixes (g : G) (hg : g ∈ K) (x : S) : r (MulAut.conjNormal g x) = r x := by
    let a := MulAut.conjNormal (H := S) g
    let T := (r.comp a.toMonoidHom).eqLocus r
    have hZ : innerCenter S ≤ T.map S.subtype := by
      intro z hz; let t : S := ⟨z, hz.1⟩
      have ht : (a t).val ∈ innerCenter S := (inferInstance :
        (innerCenter S).Normal).conj_mem z hz g
      exact ⟨t, (center_row d i ht).trans (center_row d i hz).symm, rfl⟩
    have hW (j : Fin d.n) : d.W j ≤ T.map S.subtype := by
      intro y hy; let v : S := ⟨y, copy_le d j hy⟩
      refine ⟨v, ?_, rfl⟩
      by_cases he : i = j
      · subst j
        have hc : Commute y g := (commuting_iff.mpr hzero) _ hy _ hg
        exact congrArg r (Subtype.ext hc.symm.mul_inv_cancel : a v = v)
      · have hv : (a v).val ∈ d.W j := (mem_normalizer_iff.mp (d.norm j (hk hg)) _).mp hy
        exact (off_row d he hv).trans (off_row d he hy).symm
    have hS := d.span.ge.trans (sup_le hZ (iSup_le hW))
    obtain ⟨v, hv, he⟩ := hS x.property
    exact (Subtype.ext he : v = x) ▸ hv
  have hle : S ≤ r.ker.map S.subtype := by
    conv_lhs => rw [← hgen, commutator_comm]
    apply commutator_le.mpr
    intro g hg x hx; let v : S := ⟨x, hx⟩
    refine ⟨MulAut.conjNormal g v * v⁻¹, ?_, rfl⟩
    change r (_ * _) = 1; rw [map_mul, map_inv, fixes g hg, mul_inv_cancel]
  have triv (x : S) : r x = 1 := by obtain ⟨v, hv, he⟩ := hle x.property; exact (Subtype.ext he :
    v = x) ▸ hv
  apply not_all_central; intro p _; obtain ⟨x, hx⟩ := d.sur (fun _ => p)
  have he : r x = p := congrFun hx i
  exact (he.symm.trans (triv x)).symm ▸ (center PQ).one_mem

end HeinekenWitness.Copies

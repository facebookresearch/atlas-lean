/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Generators below the maximum height of coset representatives

## References

* P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
  Theorem 13.6, pp. 75–76.
-/

namespace MetaMathlibExt
private lemma min_in {A : Type*} (h : A → ℝ) {s : Set A} (hs : s.Finite) (he : s.Nonempty) :
    ∃ u ∈ s, ∀ v ∈ s, h u ≤ h v := by
  classical
  obtain ⟨u,hu,H⟩ := hs.toFinset.exists_min_image h (by simpa using he)
  exact ⟨u,hs.mem_toFinset.mp hu,fun v hv ↦ H v (hs.mem_toFinset.mpr hv)⟩

/-- **The heights of coset representatives bound a generating set.**
Let $A$ be an abelian group and $h$ a real-valued quadratic form whose sublevel sets are
finite. Let $m\ge2$ with $A/mA$ finite, and choose one representative per coset. If $C$ is
the largest height of a representative, the elements $x$ with $h(x)\le C$ generate $A$.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
Theorem 13.6, pp. 75–76, gives precisely this generating bound. -/
public theorem quadratic_height_generators_from_coset_representatives {A : Type*} [AddCommGroup A]
    (h : QuadraticMap ℤ A ℝ) (hf : ∀ r : ℝ, Set.Finite {x | h x ≤ r}) (m : ℕ) (hm : 2 ≤ m)
    (C : Finset A) (hC : C.Nonempty) (hreps : Function.Bijective
      (fun y : C ↦ QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) m).range y.val)) :
    AddSubgroup.closure {x | h x ≤ C.sup' hC h} = ⊤ := by
  classical
  let b := C.sup' hC h
  let G := AddSubgroup.closure {x | h x ≤ b}
  have hn (x : A) : 0≤h x := by
    by_contra! H
    obtain ⟨v,hv,hh⟩ := min_in h (hf (h x)) ⟨x,show h x ≤ h x from le_rfl⟩
    change h v≤h x at hv
    have he : h (v+v)=4*h v := by rw [h.map_add_self]; simp [nsmul_eq_mul]
    have := hh (v+v) (show h (v+v)≤h x by rw [he]; linarith); linarith
  apply G.eq_top_iff'.mpr; intro x; by_contra hx
  let T := {z : A | h z≤h x ∧ z∉G}
  have hT : T.Finite := (hf (h x)).subset (fun _ hz ↦ hz.1)
  obtain ⟨v,⟨hv,hvg⟩,hh⟩ := min_in h hT ⟨x,le_rfl,hx⟩
  have hbv : b<h v := lt_of_not_ge (fun hle ↦ hvg (AddSubgroup.subset_closure hle))
  let q := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) m).range
  obtain ⟨y,hy⟩ := hreps.2 (q v)
  have hxmy : v-y.val ∈ (nsmulAddMonoidHom (α := A) m).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp hy.symm
  obtain ⟨w,hw⟩ := hxmy; change m • w=v-y.val at hw
  have hwy : h y.val≤b := Finset.le_sup' _ y.property
  have hwg : w∉G := by
    intro hmem; apply hvg; rw [← sub_add_cancel v y.val,← hw]
    exact G.add_mem (G.nsmul_mem hmem m) (AddSubgroup.subset_closure hwy)
  have para : h (v+y.val)+h (v-y.val)=2*h v+2*h y.val := by
    rw [sub_eq_add_neg,QuadraticMap.map_add h v y.val,QuadraticMap.map_add h v (-y.val),
      h.map_neg,h.polar_neg_right]; ring
  have hs : h (v-y.val)=(m:ℝ)^2*h w := by
    rw [← hw, ← natCast_zsmul w m, h.map_smul]; simp [zsmul_eq_mul,sq]
  have h4 : (4:ℝ)≤(m:ℝ)^2 := by
    have H : 2≤(m:ℝ) := by exact_mod_cast hm
    nlinarith [sq_nonneg ((m:ℝ)-2)]
  have hwlt : h w<h v := by
    have := hn (v+y.val); have := mul_le_mul_of_nonneg_right h4 (hn w); linarith
  exact (not_lt_of_ge (hh w ⟨hwlt.le.trans hv,hwg⟩)) hwlt

end MetaMathlibExt

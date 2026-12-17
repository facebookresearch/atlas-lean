/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The Zassenhaus butterfly lemma

For two pairs of relatively normal subgroups, the two wing quotients represent the same
quotient of the intersection. Normality in the ambient group is not required.

Source: H. Zassenhaus, *Zum Satz von Jordan–Hölder–Schreier*, Abh. Math. Sem. Univ. Hamburg 10
(1934) 106–108, doi:10.1007/BF02940667; T. W. Hungerford, *Algebra*, GTM 73, Ch. II, Lemma 8.9.
See also R. Gardner, *Modern Algebra*, Section II.8, Lemma II.8.9 (Zassenhaus' lemma).
-/

namespace Subgroup

open scoped Pointwise
open QuotientGroup

variable {G : Type*} [Group G]

/-- Factor an element of a wing as a star element times an intersection element. -/
private theorem butterfly_factor {N C : Subgroup G} (hn : C ≤ normalizer N)
    (x : (N ⊔ C : Subgroup G)) : ∃ (n : N) (c : C), (n : G) * c = x := by
  have hx := x.property
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left N C hn] at hx
  obtain ⟨n, hn', c, hc, h⟩ := hx
  exact ⟨⟨n, hn'⟩, ⟨c, hc⟩, h⟩

/-- Any two decompositions of a wing element have equal intersection components modulo `D`. -/
private theorem butterfly_factor_eq {N C : Subgroup G} {D : Subgroup C} [D.Normal]
    (hD : N.subgroupOf C ≤ D) {n m : N} {c d : C} (h : (n : G) * c = m * (d : G)) :
    (mk' D) c = (mk' D) d := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply hD
  change (c : G) / d ∈ N
  have eq : (c : G) / d = (n : G)⁻¹ * m := by
    apply (mul_left_cancel (a := (n : G)))
    simp [div_eq_mul_inv, ← mul_assoc, h]
  rw [eq]
  exact N.mul_mem (N.inv_mem n.property) m.property

/-- Extend the quotient map on `C` across the wing by killing `N`. -/
private theorem butterfly_hom {N C : Subgroup G} (hn : C ≤ normalizer N)
    (D : Subgroup C) [D.Normal] (hD : N.subgroupOf C ≤ D) :
    ∃ f : (N ⊔ C : Subgroup G) →* C ⧸ D,
      ∀ (x : (N ⊔ C : Subgroup G)) (n : N) (c : C), (n : G) * c = x → f x = (mk' D) c := by
  classical
  choose n c hc using butterfly_factor hn
  let F (x : (N ⊔ C : Subgroup G)) := (mk' D) (c x)
  have eval (x : (N ⊔ C : Subgroup G)) (a : N) (b : C) (h : (a : G) * b = x) :
      F x = (mk' D) b :=
    butterfly_factor_eq hD ((hc x).trans h.symm)
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_ }, eval⟩
  · exact (eval 1 1 1 (one_mul _)).trans (map_one _)
  · intro x y
    let k : N := ⟨(c x : G) * n y * (c x : G)⁻¹,
      (mem_normalizer_iff.mp (hn (c x).property) (n y)).mp (n y).property⟩
    rw [eval (x * y) (n x * k) (c x * c y) (by
      change (n x : G) * ((c x : G) * n y * (c x : G)⁻¹) * ((c x : G) * c y) = x * (y : G)
      rw [← hc x, ← hc y]
      simp [mul_assoc]), map_mul]

/-- On one wing, identify the kernel by factoring a representative of the identity coset. -/
private theorem butterfly_kernel {N C K : Subgroup G} (hn : C ≤ normalizer N) (hk : K ≤ C)
    (D : Subgroup C) [D.Normal] (products : (D : Set C) = N.subgroupOf C * K.subgroupOf C)
    (f : (N ⊔ C : Subgroup G) →* C ⧸ D)
    (eval : ∀ (x : (N ⊔ C : Subgroup G)) (n : N) (c : C),
      (n : G) * c = x → f x = (mk' D) c) :
    f.ker = (N ⊔ K).subgroupOf (N ⊔ C) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, c, hc⟩ := butterfly_factor hn x
    have hd : c ∈ D := (QuotientGroup.eq_one_iff c).mp ((eval x n c hc).symm.trans hx)
    rw [← SetLike.mem_coe, products] at hd
    obtain ⟨a, ha, k, hmem, heq⟩ := hd
    change (x : G) ∈ N ⊔ K
    rw [← hc, ← heq, Subgroup.coe_mul, ← mul_assoc]
    exact mul_mem ((le_sup_left : N ≤ N ⊔ K) (N.mul_mem n.property ha))
      ((le_sup_right : K ≤ N ⊔ K) hmem)
  · intro hx
    change (x : G) ∈ N ⊔ K at hx
    rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left N K (hk.trans hn)] at hx
    obtain ⟨n, hn', k, hk', heq⟩ := hx
    change f x = 1
    rw [eval x ⟨n, hn'⟩ ⟨k, hk hk'⟩ heq]
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [← SetLike.mem_coe, products]
    exact ⟨1, (N.subgroupOf C).one_mem, ⟨k, hk hk'⟩, hk', one_mul _⟩

/-- The map from a wing onto the common quotient has the smaller wing as kernel. -/
private theorem butterfly_wing {N C K : Subgroup G} (hn : C ≤ normalizer N) (hk : K ≤ C)
    (D : Subgroup C) [D.Normal] (products : (D : Set C) = N.subgroupOf C * K.subgroupOf C) :
    ∃ f : (N ⊔ C : Subgroup G) →* C ⧸ D, (Function.Surjective f) ∧
      f.ker = (N ⊔ K).subgroupOf (N ⊔ C) ∧
      ∀ c : C, f (inclusion le_sup_right c) = (mk' D) c := by
  have hd : N.subgroupOf C ≤ D := by
    intro c hc
    rw [← SetLike.mem_coe, products]
    exact ⟨c, hc, 1, (K.subgroupOf C).one_mem, mul_one _⟩
  obtain ⟨f, eval⟩ := butterfly_hom hn D hd
  have onC (c : C) : f (inclusion le_sup_right c) = (mk' D) c := eval _ 1 c (one_mul _)
  refine ⟨f, ?_, butterfly_kernel hn hk D products f eval, onC⟩
  intro q
  obtain ⟨c, rfl⟩ := mk'_surjective D q
  exact ⟨inclusion le_sup_right c, onC c⟩

/-- **Zassenhaus' butterfly lemma.** If `A'` is normal in `A` and `B'` in `B`, then
`A' (A ∩ B')` and `B' (A' ∩ B)` are normal in `A' (A ∩ B)` and `B' (A ∩ B)`, respectively.
Their quotient groups are isomorphic by an isomorphism carrying the class of every element
of `A ∩ B` on the left to its class on the right. The joins in the statement are subgroup
products because the intersection factors normalize the corresponding starred subgroups.

Source: H. Zassenhaus, *Zum Satz von Jordan–Hölder–Schreier*, Abh. Math. Sem. Univ. Hamburg 10
(1934) 106–108, doi:10.1007/BF02940667; T. W. Hungerford, *Algebra*, GTM 73, Ch. II, Lemma 8.9.
See also R. Gardner, *Modern Algebra*, [Section II.8, Lemma II.8.9](https://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf). -/
public theorem zassenhaus_butterfly {A' A B' B : Subgroup G} (ha : A' ≤ A) (hb : B' ≤ B)
    [(A'.subgroupOf A).Normal] [(B'.subgroupOf B).Normal] :
    let C := A ⊓ B
    let L := A' ⊔ C
    let R := B' ⊔ C
    let L₀ := (A' ⊔ (A ⊓ B')).subgroupOf L
    let R₀ := (B' ⊔ (A' ⊓ B)).subgroupOf R
    ∃ hl : L₀.Normal, ∃ hr : R₀.Normal, letI := hl; letI := hr
      ∃ e : L ⧸ L₀ ≃* R ⧸ R₀, ∀ c : C,
        e (QuotientGroup.mk (inclusion le_sup_right c)) =
          QuotientGroup.mk (inclusion le_sup_right c) := by
  let C := A ⊓ B
  let P := (A' ⊓ B).subgroupOf C
  let Q := (A ⊓ B').subgroupOf C
  have pn : P.Normal := inf_subgroupOf_inf_normal_of_left B
  have qn : Q.Normal := inf_subgroupOf_inf_normal_of_right A B' B
  have pa : A'.subgroupOf C = P := by ext c; exact ⟨fun h ↦ ⟨h, c.property.2⟩, And.left⟩
  have qb : B'.subgroupOf C = Q := by ext c; exact ⟨fun h ↦ ⟨c.property.1, h⟩, And.right⟩
  have na : C ≤ normalizer A' := inf_le_left.trans (le_normalizer_of_normal_subgroupOf ha)
  have nb : C ≤ normalizer B' := inf_le_right.trans (le_normalizer_of_normal_subgroupOf hb)
  obtain ⟨f, ontoF, kerF, onF⟩ := butterfly_wing na (inf_le_inf_left A hb) (P ⊔ Q) (by
    rw [pa]; exact Subgroup.mul_normal P Q)
  obtain ⟨g, ontoG, kerG, onG⟩ := butterfly_wing nb (inf_le_inf_right B ha) (P ⊔ Q) (by
    rw [qb, sup_comm]; exact Subgroup.mul_normal Q P)
  have hl : ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ C)).Normal := kerF ▸ MonoidHom.normal_ker f
  have hr : ((B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ C)).Normal := kerG ▸ MonoidHom.normal_ker g
  let between := MulEquiv.subgroupCongr ((MonoidHom.range_eq_top.mpr ontoF).trans
    (MonoidHom.range_eq_top.mpr ontoG).symm)
  let left := (quotientMulEquivOfEq kerF.symm).trans (quotientKerEquivRange f)
  let right := (quotientMulEquivOfEq kerG.symm).trans (quotientKerEquivRange g)
  refine ⟨hl, hr, (left.trans between).trans right.symm, fun c ↦ right.symm_apply_eq.mpr ?_⟩
  apply Subtype.ext
  change (quotientKerEquivRange f (quotientMulEquivOfEq kerF.symm (QuotientGroup.mk _)) :
    C ⧸ (P ⊔ Q)) =
    (quotientKerEquivRange g (quotientMulEquivOfEq kerG.symm (QuotientGroup.mk _)) : C ⧸ (P ⊔ Q))
  rw [quotientMulEquivOfEq_mk, quotientMulEquivOfEq_mk]
  exact (onF c).trans (onG c).symm

/-- The isomorphism `A' (A ∩ B) / A' (A ∩ B') ≅ B' (A ∩ B) / B' (A' ∩ B)`, for `A'` normal in `A`
and `B'` normal in `B`, given by `zassenhaus_butterfly`. -/
@[expose] public noncomputable def zassenhausButterflyEquiv {A' A B' B : Subgroup G}
    (ha : A' ≤ A) (hb : B' ≤ B) [(A'.subgroupOf A).Normal] [(B'.subgroupOf B).Normal] :
    let C := A ⊓ B
    let L := A' ⊔ C
    let R := B' ⊔ C
    let L₀ := (A' ⊔ (A ⊓ B')).subgroupOf L
    let R₀ := (B' ⊔ (A' ⊓ B)).subgroupOf R
    letI := (zassenhaus_butterfly ha hb).choose
    letI := (zassenhaus_butterfly ha hb).choose_spec.choose
    L ⧸ L₀ ≃* R ⧸ R₀ :=
  (zassenhaus_butterfly ha hb).choose_spec.choose_spec.choose

/-- The butterfly isomorphism sends the class of each element `c` of `A ⊓ B` in the left
quotient to the class of `c` in the right quotient. -/
@[simp] public theorem zassenhausButterflyEquiv_mk {A' A B' B : Subgroup G}
    (ha : A' ≤ A) (hb : B' ≤ B) [(A'.subgroupOf A).Normal] [(B'.subgroupOf B).Normal]
    (c : ↥(A ⊓ B)) :
    zassenhausButterflyEquiv ha hb (QuotientGroup.mk (inclusion le_sup_right c)) =
      QuotientGroup.mk (inclusion le_sup_right c) :=
  (zassenhaus_butterfly ha hb).choose_spec.choose_spec.choose_spec c

end Subgroup

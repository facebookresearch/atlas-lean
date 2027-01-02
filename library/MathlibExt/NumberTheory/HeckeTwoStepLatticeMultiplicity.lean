/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNSmul
import MathlibExt.NumberTheory.PrimeIndexComplexSublattices

/-!
# Fiber multiplicity in a two-step Hecke lattice correspondence

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31, Example 5.32.
-/

namespace PeriodPair

private lemma over_lattice {G : Type*} [AddCommGroup G] (A : AddSubgroup G) (p r : ℕ)
    [hp : Fact p.Prime] (hA : A.index = p ^ (r + 1)) : ∃ B : AddSubgroup G, A≤B ∧ B.index=p := by
  let F := G ⧸ A
  have hc : Nat.card (Multiplicative F)=p^(r+1) := hA
  let : Finite (Multiplicative F) := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative F) p
    (show p^r ∣ Nat.card (Multiplicative F) by rw [hc,pow_succ]; exact dvd_mul_right _ _)
  have hi := K.index_mul_card; rw [hK,hc,pow_succ'] at hi
  have eqn : K.index=p := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) hi
  let H : AddSubgroup F := K.toAddSubgroup
  let q := QuotientAddGroup.mk' A
  refine ⟨H.comap q,?_,(H.index_comap_of_surjective (QuotientAddGroup.mk'_surjective A)).trans eqn⟩
  intro x hx; change QuotientAddGroup.mk x ∈ H; rw [(QuotientAddGroup.eq_zero_iff x).mpr hx]
  exact H.zero_mem

/-- **The intermediate-lattice multiplicity in a two-step Hecke correspondence.**
Fix a complex lattice $L$ and a sublattice $A$ of index $p^{r+1}$ for $p$ prime and
$r\ge1$. The number of index-$p$ sublattices of $L$ containing $A$ is $p+1$ when
$A\subseteq pL$, and one otherwise. This counts the chains $L\supseteq B\supseteq A$ with
$[L:B]=p$. Milne assumes $r \ge 1$; the statement for every natural number $r$ is derived here.

Source: J. S. Milne, *Modular Functions and Modular Forms*,
https://www.jmilne.org/math/CourseNotes/MF.pdf, v1.31, §5, Example 5.32, pp. 82–83 (the prime-power
multiplication rule), with the two cases in the lattice count on p. 71. -/
public theorem hecke_two_step_lattice_multiplicity (L : PeriodPair) (p r : ℕ) [Fact p.Prime]
    (A : AddSubgroup L.lattice) (hA : A.index = p ^ (r + 1)) :
    let P := (nsmulAddMonoidHom (α := L.lattice) p).range
    let targets := {B : AddSubgroup L.lattice // B.index=p ∧ A ≤ B}
    (A ≤ P → Nat.card targets=p+1) ∧ (¬A ≤ P → Nat.card targets=1) := by
  classical
  intro P targets
  let S := {B : AddSubgroup L.lattice // B.index=p}
  obtain ⟨e, rows⟩ := prime_index_sublattice_rows L p
  constructor
  · intro h
    let f : targets ≃ S := {
      toFun := fun t => ⟨t.val,t.2.1⟩
      invFun := fun t => ⟨t.val,t.2,h.trans (by
        rintro y ⟨w,rfl⟩; change p • w ∈ t.val; simpa only [t.2] using t.val.nsmul_index_mem w)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr f,←Nat.card_congr e,Finite.card_option,Nat.card_zmod]
  · intro notle
    obtain ⟨w,hw,out⟩ := Set.not_subset.mp notle
    let B := L.latticeEquivProd.toAddEquiv
    let q := B w
    have nonzero : ¬ ((q.1:ZMod p)=0 ∧ (q.2:ZMod p)=0) := by
      rintro ⟨h1,h2⟩; apply out
      obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
      obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
      refine ⟨B.symm (a,b),B.injective ?_⟩
      change B (p • B.symm (a,b))=q
      rw [map_nsmul,B.apply_symm_apply]
      exact Prod.ext (by simpa using ha.symm) (by simpa using hb.symm)
    -- The nonzero reduction of w determines the only possible row.
    let slope := if (q.1 : ZMod p) = 0 then none else some ((q.2 : ZMod p) / q.1)
    have eq_row (T : targets) : T.val = (e slope).val := by
      obtain ⟨s, hs⟩ := e.surjective ⟨T.val, T.2.1⟩
      have hm : w ∈ (e s).val := by rw [hs]; exact T.2.2 hw
      suffices s = slope by rw [← this, hs]
      cases s with
      | none =>
        have hx : (q.1 : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((rows w).1.mp hm)
        simp [slope, hx]
      | some j =>
        have hd : (p : ℤ) ∣ q.2 - j.val * q.1 := ((rows w).2 j).mp hm
        have hy : (q.2 : ZMod p) = j * q.1 := by
          simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        have hx : (q.1 : ZMod p) ≠ 0 := fun h => nonzero ⟨h, by rw [hy, h, mul_zero]⟩
        simp [slope, hx, hy]
    have ss : Subsingleton targets := ⟨fun T U => Subtype.ext ((eq_row T).trans (eq_row U).symm)⟩
    obtain ⟨T,hT,hp⟩ := over_lattice A p r hA
    exact Nat.card_of_subsingleton (⟨T,hp,hT⟩ : targets)

end PeriodPair

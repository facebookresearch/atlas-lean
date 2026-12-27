/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.GroupTheory.IndexNSmul
import Mathlib.Tactic

/-!
# Coprime chains of sublattices in a Hecke correspondence

## References * J. S. Milne, *Modular Functions and Modular Forms*, Proposition 5.9(a).
-/

namespace PeriodPair
private abbrev scaled {M : Type*} [AddCommGroup M] (n : ℕ) := (nsmulAddMonoidHom (α := M) n).range
private lemma times_mem {M : Type*} [AddCommGroup M] (A : AddSubgroup M) {n m : ℕ}
    (e : A.index = m * n) {x : M} (h : x ∈ A ⊔ scaled n) : m • x ∈ A := by
  obtain ⟨a,ha,_,⟨y,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp h
  change m • (a + n • y) ∈ A
  rw [nsmul_add,←mul_smul,e.symm]; exact A.add_mem (A.nsmul_mem ha _) (A.nsmul_index_mem _)
private lemma lattice_split (L : PeriodPair) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cp : m.Coprime n) (A : AddSubgroup L.lattice) (e : A.index = m * n) :
    let H := A ⊔ scaled n
    let K := A ⊔ scaled m
    H.index = n ∧ K.index = m ∧ H ⊓ K = A ∧ H ⊔ K = ⊤ := by
  intro H K
  obtain ⟨a,b,bez⟩ := cp.isCoprime
  have reconstruct (x : L.lattice) : a • ((m:ℤ) • x) + b • ((n:ℤ) • x) = x := by
    rw [←mul_smul,←mul_smul,←add_smul,bez,one_smul]
  have e' : A.index = n * m := e.trans (Nat.mul_comm ..)
  have inf : H ⊓ K = A := le_antisymm (by
    intro x hx
    have h1 := times_mem A e hx.1; have h2 := times_mem A e' hx.2
    rw [←reconstruct x]; simp only [natCast_zsmul]
    exact A.add_mem (A.zsmul_mem h1 a) (A.zsmul_mem h2 b))
    (le_inf le_sup_left le_sup_left)
  have sup : H ⊔ K = ⊤ := top_unique (by
    intro x _; rw [←reconstruct x]; simp only [natCast_zsmul]
    apply AddSubgroup.add_mem
    · apply AddSubgroup.zsmul_mem
      exact (show scaled m ≤ H ⊔ K from le_sup_right.trans le_sup_right) ⟨x,rfl⟩
    · apply AddSubgroup.zsmul_mem
      exact (show scaled n ≤ H ⊔ K from le_sup_right.trans le_sup_left) ⟨x,rfl⟩)
  have bound {i j : ℕ} (cop : i.Coprime j) (hi : 0 < i) (h : A.index = i * j) :
      (A ⊔ scaled i).index ≤ i := by
    have b1 := AddSubgroup.index_dvd_of_le (show A ≤ A ⊔ scaled i from le_sup_left)
    have b2 := AddSubgroup.index_dvd_of_le (show scaled i ≤ A ⊔ scaled i from le_sup_right)
    let := Module.Free.of_basis L.latticeBasis; let := Module.Finite.of_basis L.latticeBasis
    rw [AddSubgroup.index_range_nsmul,L.finrank_lattice,pow_two] at b2
    rw [h] at b1; have d := Nat.dvd_gcd b1 b2
    rw [Nat.gcd_mul_left,cop.symm.gcd_eq_one,mul_one] at d; exact Nat.le_of_dvd hi d
  have bh := bound cp.symm hn e'; have bk := bound cp hm e
  have prod := AddSubgroup.index_inf_le (H := H) (K := K)
  rw [inf,e,mul_comm m n] at prod
  have h : H.index = n := by
    apply le_antisymm bh; by_contra! bad
    exact (not_lt_of_ge prod) ((Nat.mul_le_mul_left _ bk).trans_lt
      (Nat.mul_lt_mul_of_pos_right bad hm))
  rw [h] at prod; exact ⟨h,le_antisymm bk (Nat.le_of_mul_le_mul_left prod hn),inf,sup⟩

/-- **For coprime indices, each Hecke sublattice occurs in exactly one chain.**
Let $\Lambda$ be a lattice in $\mathbb C$, let $m,n$ be coprime positive integers, and let
$A\subset\Lambda$ have index $mn$. The unique lattice $L$ with $A\subset L\subset\Lambda$ and
$[\Lambda:L]=n$ is $A+n\Lambda$. Interchanging the indices gives $A+m\Lambda$: the two intermediates
have sum $\Lambda$ and intersection $A$. Forgetting the intermediate lattice thus gives an actual
bijection.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
version 1.31, Proposition 5.9(a), pp. 70–71. The formulas for the complementary intermediates
are derived from the coprime-index proof. -/
public theorem coprime_hecke_sublattice_chain_bijection (L : PeriodPair) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (cp : m.Coprime n) :
    let target := {A : AddSubgroup L.lattice // A.index = m * n}
    let chain := {p : AddSubgroup L.lattice × AddSubgroup L.lattice //
      p.1 ≤ p.2 ∧ p.2.index = n ∧ p.1.relIndex p.2 = m}
    ∃ e : chain ≃ target, (∀ s, (e s).val = s.val.1) ∧ ∀ A : target,
      let H := A.val ⊔ (nsmulAddMonoidHom (α := L.lattice) n).range
      let K := A.val ⊔ (nsmulAddMonoidHom (α := L.lattice) m).range
      (e.symm A).val.2 = H ∧ K.index = m ∧ H ⊓ K = A.val ∧ H ⊔ K = ⊤ := by
  intro target chain
  let forget (s : chain) : target := ⟨s.val.1,by
    rw [←AddSubgroup.relIndex_mul_index s.2.1,s.2.2.1,s.2.2.2]⟩
  let back (A : target) : chain := by
    let H := A.val ⊔ scaled n
    have l : A.val ≤ H := le_sup_left
    have idx : H.index = n := (lattice_split L hm hn cp A.val A.2).1
    refine ⟨(A.val,H),l,idx,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hn
    simpa only [idx,A.2] using AddSubgroup.relIndex_mul_index l
  let equiv : chain ≃ target := {
    toFun := forget
    invFun := back
    left_inv := by
      intro s; apply Subtype.ext
      change (s.val.1, s.val.1 ⊔ scaled n) = s.val
      refine Prod.ext rfl ?_
      let H := s.val.1 ⊔ scaled n
      have l : H ≤ s.val.2 := sup_le s.2.1 (by
        rintro _ ⟨x,rfl⟩; change n • x ∈ s.val.2
        have hx := s.val.2.nsmul_index_mem x
        rwa [s.2.2.1] at hx)
      have idx : H.index = n := (lattice_split L hm hn cp _ (forget s).2).1
      apply le_antisymm l; apply AddSubgroup.relIndex_eq_one.mp
      apply Nat.eq_of_mul_eq_mul_right hn
      simpa only [s.2.2.1,idx,one_mul] using AddSubgroup.relIndex_mul_index l
    right_inv := fun _ => Subtype.ext rfl }
  exact ⟨equiv,fun _ => rfl,fun A => ⟨rfl,(lattice_split L hm hn cp _ A.2).2⟩⟩
end PeriodPair

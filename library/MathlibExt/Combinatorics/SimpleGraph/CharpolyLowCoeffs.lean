/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Low-order coefficients of the adjacency characteristic polynomial

For a finite simple graph `G` with `n` vertices, `m` edges, `t` triangles (3-cliques), and
integer adjacency matrix `A`, the Leibniz expansion of `det (X • I - A)` determines the top
four coefficients of `A.charpoly`:

* `a₀ = 1` (coefficient of `X^n`),
* `a₁ = 0` when `n ≥ 1`,
* `a₂ = -m` when `n ≥ 2`,
* `a₃ = -2t` when `n ≥ 3`.
-/

@[expose] public section

namespace SimpleGraph

open Matrix Polynomial

section LeibnizHelpers

private lemma coeff_charpoly_of_diag_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (hdiag : ∀ i : V, A i i = 0) {k : ℕ} (hk : k ≤ Fintype.card V) :
    A.charpoly.coeff (Fintype.card V - k) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V => σ.support.card = k),
        (Equiv.Perm.sign σ : ℤ) * ∏ i ∈ σ.support, (-A (σ i) i) := by
  have hchar : A.charpoly =
      ∑ σ : Equiv.Perm V,
        C (Equiv.Perm.sign σ : ℤ) * ∏ i : V, charmatrix A (σ i) i := by
    rw [Matrix.charpoly, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [hchar, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm (σ : Equiv.Perm V) :
      (C (Equiv.Perm.sign σ : ℤ) * ∏ i : V, charmatrix A (σ i) i).coeff (Fintype.card V - k) =
        if σ.support.card = k then
          (Equiv.Perm.sign σ : ℤ) * ∏ i ∈ σ.support, (-A (σ i) i)
        else 0 := by
    have hprod : ∏ i : V, charmatrix A (σ i) i =
        C (∏ i ∈ σ.support, (-A (σ i) i)) * X ^ (Fintype.card V - σ.support.card) := by
      have hsplit : (Finset.univ : Finset V) = σ.support ∪ σ.supportᶜ :=
        (Finset.union_compl σ.support).symm
      rw [hsplit, Finset.prod_union disjoint_compl_right]
      have h1 : ∏ i ∈ σ.support, charmatrix A (σ i) i =
          C (∏ i ∈ σ.support, (-A (σ i) i)) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : σ i ≠ i := Equiv.Perm.mem_support.mp hi
        simp [charmatrix_apply_ne _ _ _ hne]
      have h2 : ∏ i ∈ σ.supportᶜ, charmatrix A (σ i) i =
          X ^ (Fintype.card V - σ.support.card) := by
        have hcard : σ.supportᶜ.card = Fintype.card V - σ.support.card := by
          rw [Finset.card_compl]
        rw [← hcard, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun i hi => ?_
        have heq : σ i = i := by
          simpa [Equiv.Perm.mem_support] using hi
        simp [heq, charmatrix_apply_eq, hdiag i]
      rw [h1, h2]
    rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    have hle : σ.support.card ≤ Fintype.card V := Finset.card_le_univ _
    have hiff : Fintype.card V - k = Fintype.card V - σ.support.card ↔ σ.support.card = k := by
      omega
    by_cases h : σ.support.card = k
    · simp [h]
    · have hne : Fintype.card V - k ≠ Fintype.card V - σ.support.card := mt hiff.mp h
      simp [h, hne]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_filter]

private lemma support_card_ne_one {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : σ.support.card ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hmem : a ∈ σ.support := by simp [ha]
  have hne : σ a ≠ a := Equiv.Perm.mem_support.mp hmem
  have hmem2 : σ a ∈ σ.support := Equiv.Perm.mem_support.mpr fun heq => hne (σ.injective heq)
  rw [ha, Finset.mem_singleton] at hmem2
  exact hne hmem2

private lemma support_eq_pair_of_card_two {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} (hcard : σ.support.card = 2) :
    ∃ a b : V, a ≠ b ∧ σ = Equiv.swap a b := by
  obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hcard
  refine ⟨a, b, hab, ?_⟩
  have ha : σ a ≠ a := Equiv.Perm.mem_support.mp (by simp [hsupp])
  have hσa_mem : σ a ∈ σ.support := Equiv.Perm.mem_support.mpr fun heq => ha (σ.injective heq)
  rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hσa_mem
  have hσa : σ a = b := hσa_mem.resolve_left ha
  have hb : σ b ≠ b := Equiv.Perm.mem_support.mp (by simp [hsupp])
  have hσb_mem : σ b ∈ σ.support := Equiv.Perm.mem_support.mpr fun heq => hb (σ.injective heq)
  rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hσb_mem
  have hσb : σ b = a := hσb_mem.resolve_right hb
  ext x
  by_cases hxa : x = a
  · subst hxa; simp [hσa]
  · by_cases hxb : x = b
    · subst hxb; simp [hσb]
    · have hfix : σ x = x := by
        by_contra hne
        have hx : x ∈ σ.support := Equiv.Perm.mem_support.mpr hne
        rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> contradiction
      rw [hfix, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma support_card_three_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} (hcard : σ.support.card = 3) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      σ.support = {a, b, c} ∧ σ = Equiv.swap a b * Equiv.swap b c ∧
      σ a = b ∧ σ b = c ∧ σ c = a := by
  have hne : σ.support.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let b := σ a
  let c := σ b
  have hab : a ≠ b := (Equiv.Perm.mem_support.mp ha).symm
  have hb : b ∈ σ.support := Equiv.Perm.mem_support.mpr fun heq => hab.symm (σ.injective heq)
  have hbc : b ≠ c := (Equiv.Perm.mem_support.mp hb).symm
  have hc : c ∈ σ.support := Equiv.Perm.mem_support.mpr fun heq => hbc.symm (σ.injective heq)
  have hca : c ≠ a := by
    intro heq
    have hsub : σ.support ⊆ {a, b} := by
      intro x hx
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hcard_ge : ({a, b, x} : Finset V).card ≤ σ.support.card := by
        refine Finset.card_le_card ?_
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hnot.1]),
          Finset.card_pair (Ne.symm hnot.2)]
      have heq_set : σ.support = {a, b, x} :=
        (Finset.eq_of_subset_of_card_le (by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption) (by omega)).symm
      have hσx : σ x ∈ σ.support :=
        Equiv.Perm.mem_support.mpr fun h => (Equiv.Perm.mem_support.mp hx) (σ.injective h)
      rw [heq_set, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hσx
      rcases hσx with h1 | h2 | h3'
      · exact hnot.2 (σ.injective (h1.trans heq.symm))
      · exact hnot.1 (σ.injective h2)
      · exact (Equiv.Perm.mem_support.mp hx) h3'
    have := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
    omega
  have hsupp : σ.support = {a, b, c} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcard, Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hca.symm]
  have hσc : σ c = a := by
    have hmem : σ c ∈ σ.support :=
      Equiv.Perm.mem_support.mpr fun h => (Equiv.Perm.mem_support.mp hc) (σ.injective h)
    rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · exact h1
    · exact absurd (σ.injective h2) hca
    · exact absurd h3 (Equiv.Perm.mem_support.mp hc)
  have hperm : σ = Equiv.swap a b * Equiv.swap b c := by
    ext x
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hca.symm,
        Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst hxb
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hca hbc.symm]
      · by_cases hxc : x = c
        · subst hxc
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_right, hσc]
        · have hfix : σ x = x := by
            by_contra hne'
            have hx : x ∈ σ.support := Equiv.Perm.mem_support.mpr hne'
            rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> contradiction
          simp [hfix, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
            Equiv.swap_apply_of_ne_of_ne hxa hxb]
  exact ⟨a, b, c, hab, hbc, hca, hsupp, hperm, rfl, rfl, hσc⟩

private lemma adjMatrix_int_diag_zero {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.adjMatrix ℤ i i = 0 := by
  simp [SimpleGraph.adjMatrix_apply]

end LeibnizHelpers

/-- **Low-order coefficients of the characteristic polynomial.** For a finite simple graph `G`
with `n` vertices, `m` edges, `t` triangles (3-cliques), and integer adjacency matrix `A`:

* `A.charpoly.coeff n = 1`,
* `1 ≤ n → A.charpoly.coeff (n - 1) = 0`,
* `2 ≤ n → A.charpoly.coeff (n - 2) = -m`,
* `3 ≤ n → A.charpoly.coeff (n - 3) = -2 * t`. -/
public theorem adjMatrix_charpoly_coeff_low {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V) = 1 ∧
      (1 ≤ Fintype.card V → (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 1) = 0) ∧
      (2 ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 2) = -(G.edgeFinset.card : ℤ)) ∧
      (3 ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 3) =
          -2 * ((G.cliqueFinset 3).card : ℤ)) :=
  by
  let A := G.adjMatrix ℤ
  have hdiag : ∀ i : V, A i i = 0 := adjMatrix_int_diag_zero G
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := coeff_charpoly_of_diag_zero A hdiag (Nat.zero_le _)
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm V => σ.support.card = 0) = {1} := by
      ext σ
      simp [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff]
    rw [show A.charpoly.coeff (Fintype.card V) = A.charpoly.coeff (Fintype.card V - 0) from rfl,
      h, hfilt]
    simp
  · intro hn
    rw [coeff_charpoly_of_diag_zero A hdiag hn]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact (support_card_ne_one σ hσ).elim
  · intro hn
    rw [coeff_charpoly_of_diag_zero A hdiag hn]
    let S2 := Finset.univ.filter (fun σ : Equiv.Perm V => σ.support.card = 2)
    let T2 := S2.filter (fun σ => ∀ i ∈ σ.support, G.Adj i (σ i))
    let toSwap : Sym2 V → Equiv.Perm V :=
      Sym2.lift ⟨fun a b => Equiv.swap a b, fun a b => Equiv.swap_comm a b⟩
    have hzero2 : ∀ σ ∈ S2, σ ∉ T2 →
        (Equiv.Perm.sign σ : ℤ) * ∏ i ∈ σ.support, (-A (σ i) i) = 0 := by
      intro σ hσ hnot
      simp only [T2, Finset.mem_filter, hσ, true_and, not_forall] at hnot
      obtain ⟨i, hi, hna⟩ := hnot
      have hAi : A (σ i) i = 0 := by
        simp [A, SimpleGraph.adjMatrix_apply, show ¬G.Adj (σ i) i from fun h => hna h.symm]
      have hprod0 : ∏ j ∈ σ.support, (-A (σ j) j) = 0 :=
        Finset.prod_eq_zero hi (by simp [hAi])
      simp [hprod0]
    rw [← Finset.sum_subset (Finset.filter_subset _ S2) hzero2]
    have hterm_eq :
        ∑ σ ∈ T2, (Equiv.Perm.sign σ : ℤ) * ∏ i ∈ σ.support, (-A (σ i) i) =
        ∑ _e ∈ G.edgeFinset, (-1 : ℤ) := by
      symm
      refine Finset.sum_bij (fun e _ => toSwap e) ?_ ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          have hab : a ≠ b := hadj.ne
          simp only [T2, S2, Finset.mem_filter, Finset.mem_univ, true_and, toSwap,
            Sym2.lift_mk, Equiv.Perm.support_swap hab, Finset.card_pair hab]
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · simpa [Equiv.swap_apply_left] using hadj
          · simpa [Equiv.swap_apply_right] using hadj.symm
      · intro e₁ he₁ e₂ he₂ heq
        induction e₁ using Sym2.ind with
        | _ a b =>
          induction e₂ using Sym2.ind with
          | _ c d =>
            have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp he₁).ne
            have hcd : c ≠ d := (SimpleGraph.mem_edgeFinset.mp he₂).ne
            change Equiv.swap a b = Equiv.swap c d at heq
            have hsupp : ({a, b} : Finset V) = {c, d} := by
              rw [← Equiv.Perm.support_swap hab, heq, Equiv.Perm.support_swap hcd]
            have ha : a = c ∨ a = d := by
              have : a ∈ ({c, d} : Finset V) := by rw [← hsupp]; simp
              simpa using this
            rcases ha with rfl | rfl
            · have hb : b = d := by
                have : b ∈ ({a, d} : Finset V) := by rw [← hsupp]; simp
                exact (by simpa using this : b = a ∨ b = d).resolve_left hab.symm
              subst hb; rfl
            · have hb : b = c := by
                have : b ∈ ({c, a} : Finset V) := by rw [← hsupp]; simp
                exact (by simpa using this : b = c ∨ b = a).resolve_right hab.symm
              subst hb; exact Sym2.eq_swap
      · intro σ hσ
        simp only [T2, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨a, b, hab, rfl⟩ := support_eq_pair_of_card_two hσ.1
        have hadj : G.Adj a b := by
          have := hσ.2 a (by rw [Equiv.Perm.support_swap hab]; simp)
          simpa [Equiv.swap_apply_left] using this
        exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          have hab : a ≠ b := hadj.ne
          have hsign : (Equiv.Perm.sign (Equiv.swap a b) : ℤ) = -1 := by
            simp [Equiv.Perm.sign_swap hab]
          have hAab : A a b = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hadj]
          have hAba : A b a = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hadj.symm]
          change (-1 : ℤ) = (Equiv.Perm.sign (Equiv.swap a b) : ℤ) *
            ∏ i ∈ (Equiv.swap a b).support, (-A (Equiv.swap a b i) i)
          rw [hsign, Equiv.Perm.support_swap hab, Finset.prod_pair hab]
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hAab, hAba]
    rw [hterm_eq, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro hn
    rw [coeff_charpoly_of_diag_zero A hdiag hn]
    let S3 := Finset.univ.filter (fun σ : Equiv.Perm V => σ.support.card = 3)
    let T3 := S3.filter (fun σ => ∀ i ∈ σ.support, G.Adj i (σ i))
    have hreduce :
        ∑ σ ∈ S3, (Equiv.Perm.sign σ : ℤ) * ∏ i ∈ σ.support, (-A (σ i) i) =
          ∑ σ ∈ T3, (-1 : ℤ) := by
      have hzero : ∀ σ ∈ S3, σ ∉ T3 →
          (Equiv.Perm.sign σ : ℤ) * ∏ i ∈ σ.support, (-A (σ i) i) = 0 := by
        intro σ hσ hnot
        simp only [T3, Finset.mem_filter, hσ, true_and, not_forall] at hnot
        obtain ⟨i, hi, hna⟩ := hnot
        have hAi : A (σ i) i = 0 := by
          simp [A, SimpleGraph.adjMatrix_apply, show ¬G.Adj (σ i) i from fun h => hna h.symm]
        have hprod0 : ∏ j ∈ σ.support, (-A (σ j) j) = 0 :=
          Finset.prod_eq_zero hi (by simp [hAi])
        simp [hprod0]
      rw [← Finset.sum_subset (Finset.filter_subset _ S3) hzero]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      simp only [T3, S3, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨a, b, c, hab, hbc, hca, hsupp, hperm, hσa, hσb, hσc⟩ :=
        support_card_three_cycle hσ.1
      have hsign : (Equiv.Perm.sign σ : ℤ) = 1 := by
        rw [hperm, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
        norm_num
      have hadj_ab : G.Adj a b := hσa ▸ hσ.2 a (by simp [hsupp])
      have hadj_bc : G.Adj b c := hσb ▸ hσ.2 b (by simp [hsupp])
      have hadj_ca : G.Adj c a := hσc ▸ hσ.2 c (by simp [hsupp])
      have hAba : A b a = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hadj_ab.symm]
      have hAcb : A c b = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hadj_bc.symm]
      have hAac : A a c = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hadj_ca.symm]
      rw [hsign, one_mul, hsupp,
        Finset.prod_insert (by simp [hab, hca.symm]),
        Finset.prod_pair hbc, hσa, hσb, hσc, hAba, hAcb, hAac]
      norm_num
    rw [hreduce, Finset.sum_const, nsmul_eq_mul]
    have hmap : ∀ σ ∈ T3, σ.support ∈ G.cliqueFinset 3 := by
      intro σ hσ
      simp only [T3, S3, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨a, b, c, hab, hbc, hca, hsupp, -, hσa, hσb, hσc⟩ :=
        support_card_three_cycle hσ.1
      have hadj_ab : G.Adj a b := hσa ▸ hσ.2 a (by simp [hsupp])
      have hadj_bc : G.Adj b c := hσb ▸ hσ.2 b (by simp [hsupp])
      have hadj_ca : G.Adj c a := hσc ▸ hσ.2 c (by simp [hsupp])
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
      exact ⟨a, b, c, hadj_ab, hadj_ca.symm, hadj_bc, hsupp⟩
    have hfib : ∀ t ∈ G.cliqueFinset 3,
        (T3.filter (fun σ => σ.support = t)).card = 2 := by
      intro t ht
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at ht
      obtain ⟨a, b, c, hadj_ab, hadj_ac, hadj_bc, rfl⟩ := ht
      have hab : a ≠ b := hadj_ab.ne
      have hbc : b ≠ c := hadj_bc.ne
      have hca : c ≠ a := hadj_ac.ne.symm
      let σ₁ : Equiv.Perm V := Equiv.swap a b * Equiv.swap b c
      let σ₂ : Equiv.Perm V := Equiv.swap a c * Equiv.swap c b
      have hσ₁_app : σ₁ a = b ∧ σ₁ b = c ∧ σ₁ c = a := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hca.symm,
            Equiv.swap_apply_left]
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hca hbc.symm]
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
      have hσ₂_app : σ₂ a = c ∧ σ₂ c = b ∧ σ₂ b = a := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hca.symm hab,
            Equiv.swap_apply_left]
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
      have hσ₁_supp : σ₁.support = {a, b, c} := by
        ext x
        rw [Equiv.Perm.mem_support]
        by_cases hxa : x = a
        · subst hxa; simp [hσ₁_app.1, hab.symm]
        · by_cases hxb : x = b
          · subst hxb; simp [hσ₁_app.2.1, hbc.symm]
          · by_cases hxc : x = c
            · subst hxc; simp [hσ₁_app.2.2, hca.symm]
            · simp [σ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
                Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb, hxc]
      have hσ₂_supp : σ₂.support = {a, b, c} := by
        ext x
        rw [Equiv.Perm.mem_support]
        by_cases hxa : x = a
        · subst hxa; simp [hσ₂_app.1, hca]
        · by_cases hxb : x = b
          · subst hxb; simp [hσ₂_app.2.2, hab]
          · by_cases hxc : x = c
            · subst hxc; simp [hσ₂_app.2.1, hbc]
            · simp [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxc hxb,
                Equiv.swap_apply_of_ne_of_ne hxa hxc, hxa, hxb, hxc]
      have hcard_t : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
        simp [hab, hca.symm]
      have hσ₁_mem : σ₁ ∈ T3.filter (fun σ => σ.support = {a, b, c}) := by
        simp only [Finset.mem_filter, T3, S3, Finset.mem_univ, true_and]
        refine ⟨⟨by rw [hσ₁_supp, hcard_t], ?_⟩, hσ₁_supp⟩
        intro i hi
        rw [hσ₁_supp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · rwa [hσ₁_app.1]
        · rwa [hσ₁_app.2.1]
        · rw [hσ₁_app.2.2]; exact hadj_ac.symm
      have hσ₂_mem : σ₂ ∈ T3.filter (fun σ => σ.support = {a, b, c}) := by
        simp only [Finset.mem_filter, T3, S3, Finset.mem_univ, true_and]
        refine ⟨⟨by rw [hσ₂_supp, hcard_t], ?_⟩, hσ₂_supp⟩
        intro i hi
        rw [hσ₂_supp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · rwa [hσ₂_app.1]
        · rw [hσ₂_app.2.2]; exact hadj_ab.symm
        · rw [hσ₂_app.2.1]; exact hadj_bc.symm
      have hne12 : σ₁ ≠ σ₂ := fun h => hbc (by
        have := congrArg (fun p : Equiv.Perm V => p a) h
        simpa [hσ₁_app.1, hσ₂_app.1] using this)
      have hset_eq : T3.filter (fun σ => σ.support = {a, b, c}) = {σ₁, σ₂} := by
        ext σ
        constructor
        · intro hσ
          simp only [Finset.mem_filter, T3, S3, Finset.mem_univ, true_and] at hσ
          have hσa_ne : σ a ≠ a := Equiv.Perm.mem_support.mp (by rw [hσ.2]; simp)
          have hσa_in : σ a ∈ ({a, b, c} : Finset V) := by
            rw [← hσ.2]
            exact Equiv.Perm.mem_support.mpr fun heq => hσa_ne (σ.injective heq)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hσa_in
          have hσa_bc : σ a = b ∨ σ a = c := hσa_in.resolve_left hσa_ne
          rcases hσa_bc with hσa | hσa
          · rw [Finset.mem_insert, Finset.mem_singleton]; left
            have hσb_ne : σ b ≠ b := Equiv.Perm.mem_support.mp (by rw [hσ.2]; simp)
            have hσb_in : σ b ∈ ({a, b, c} : Finset V) := by
              rw [← hσ.2]
              exact Equiv.Perm.mem_support.mpr fun heq => hσb_ne (σ.injective heq)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσb_in
            have hσb : σ b = c := by
              rcases hσb_in with h | h | h
              · exfalso
                have hcn : σ c ≠ c := Equiv.Perm.mem_support.mp (by rw [hσ.2]; simp)
                have hcin : σ c ∈ ({a, b, c} : Finset V) := by
                  rw [← hσ.2]
                  exact Equiv.Perm.mem_support.mpr fun heq => hcn (σ.injective heq)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hcin
                rcases hcin with hc1 | hc2 | hc3
                · exact hbc (σ.injective (h.trans hc1.symm))
                · exact hca (σ.injective (hc2.trans hσa.symm))
                · exact hcn hc3
              · exact absurd h hσb_ne
              · exact h
            have hσc_in : σ c ∈ ({a, b, c} : Finset V) := by
              rw [← hσ.2]
              have hcn : σ c ≠ c := Equiv.Perm.mem_support.mp (by rw [hσ.2]; simp)
              exact Equiv.Perm.mem_support.mpr fun heq => hcn (σ.injective heq)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσc_in
            have hσc : σ c = a := by
              rcases hσc_in with h | h | h
              · exact h
              · exact absurd (σ.injective (h.trans hσa.symm)) hca
              · exact absurd (σ.injective (h.trans hσb.symm)) hbc.symm
            ext x
            by_cases hxa : x = a
            · subst hxa; rw [hσa, hσ₁_app.1]
            · by_cases hxb : x = b
              · subst hxb; rw [hσb, hσ₁_app.2.1]
              · by_cases hxc : x = c
                · subst hxc; rw [hσc, hσ₁_app.2.2]
                · have hx1 : σ x = x := by
                    by_contra hne'
                    have hx : x ∈ σ.support := Equiv.Perm.mem_support.mpr hne'
                    rw [hσ.2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl <;> contradiction
                  have hx2 : σ₁ x = x := by
                    by_contra hne'
                    have hx : x ∈ σ₁.support := Equiv.Perm.mem_support.mpr hne'
                    rw [hσ₁_supp, Finset.mem_insert, Finset.mem_insert,
                      Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl <;> contradiction
                  rw [hx1, hx2]
          · rw [Finset.mem_insert, Finset.mem_singleton]; right
            have hσb_ne : σ b ≠ b := Equiv.Perm.mem_support.mp (by rw [hσ.2]; simp)
            have hσb_in : σ b ∈ ({a, b, c} : Finset V) := by
              rw [← hσ.2]
              exact Equiv.Perm.mem_support.mpr fun heq => hσb_ne (σ.injective heq)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσb_in
            have hσb : σ b = a := by
              rcases hσb_in with h | h | h
              · exact h
              · exact absurd h hσb_ne
              · exact absurd (σ.injective (h.trans hσa.symm)) hab.symm
            have hσc_ne : σ c ≠ c := Equiv.Perm.mem_support.mp (by rw [hσ.2]; simp)
            have hσc_in : σ c ∈ ({a, b, c} : Finset V) := by
              rw [← hσ.2]
              exact Equiv.Perm.mem_support.mpr fun heq => hσc_ne (σ.injective heq)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσc_in
            have hσc : σ c = b := by
              rcases hσc_in with h | h | h
              · exact absurd (σ.injective (h.trans hσb.symm)) hbc.symm
              · exact h
              · exact absurd h hσc_ne
            ext x
            by_cases hxa : x = a
            · subst hxa; rw [hσa, hσ₂_app.1]
            · by_cases hxb : x = b
              · subst hxb; rw [hσb, hσ₂_app.2.2]
              · by_cases hxc : x = c
                · subst hxc; rw [hσc, hσ₂_app.2.1]
                · have hx1 : σ x = x := by
                    by_contra hne'
                    have hx : x ∈ σ.support := Equiv.Perm.mem_support.mpr hne'
                    rw [hσ.2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl <;> contradiction
                  have hx2 : σ₂ x = x := by
                    by_contra hne'
                    have hx : x ∈ σ₂.support := Equiv.Perm.mem_support.mpr hne'
                    rw [hσ₂_supp, Finset.mem_insert, Finset.mem_insert,
                      Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl <;> contradiction
                  rw [hx1, hx2]
        · intro h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact hσ₁_mem
          · exact hσ₂_mem
      rw [hset_eq, Finset.card_pair hne12]
    have hcard_T3 : T3.card = 2 * (G.cliqueFinset 3).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hfib,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcard_T3, Nat.cast_mul, Nat.cast_ofNat]
    ring

end SimpleGraph

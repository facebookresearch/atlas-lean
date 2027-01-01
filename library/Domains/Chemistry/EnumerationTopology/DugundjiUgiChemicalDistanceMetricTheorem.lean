/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.EnumerationTopology.BondElectronMatrices
public import Mathlib.Algebra.Group.Int.Even

/-! # Dugundji–Ugi chemical distance -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

section DugundjiUgiHelpers

private theorem isSymm_apply {n : ℕ} {α : Type*} {M : Matrix (Fin n) (Fin n) α}
    (h : M.IsSymm) (i j : Fin n) : M j i = M i j :=
  congrFun (congrFun h i) j

private theorem sum_reindex {n : ℕ} {α : Type*} [AddCommMonoid α]
    (p : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) α) :
    ∑ i, ∑ j, Matrix.reindex p p M i j = ∑ i, ∑ j, M i j := by
  calc ∑ i, ∑ j, Matrix.reindex p p M i j
      = ∑ i, ∑ j, M (p.symm i) (p.symm j) := rfl
    _ = ∑ i, ∑ j, M i (p.symm j) :=
      Equiv.sum_comp p.symm fun i => ∑ j, M i (p.symm j)
    _ = ∑ i, ∑ j, M i j :=
      Finset.sum_congr rfl fun i _ => Equiv.sum_comp p.symm fun j => M i j

private theorem chemDist_zero_iff {n : ℕ} (B E : Matrix (Fin n) (Fin n) ℕ) :
    chemDist B E = 0 ↔ B = E := by
  unfold chemDist
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj]
  constructor
  · intro h; ext i j; exact (h i j).symm
  · intro h i j; rw [h]

private theorem chemDist_comm {n : ℕ} (B E : Matrix (Fin n) (Fin n) ℕ) :
    chemDist B E = chemDist E B := by
  unfold chemDist
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

private theorem chemDist_triangle {n : ℕ} (B E C : Matrix (Fin n) (Fin n) ℕ) :
    chemDist B C ≤ chemDist B E + chemDist E C := by
  unfold chemDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsub : (C i j : ℤ) - (B i j : ℤ) =
      ((C i j : ℤ) - (E i j : ℤ)) + ((E i j : ℤ) - (B i j : ℤ)) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hsub, add_comm (((E i j : ℤ) - (B i j : ℤ)).natAbs)]
  exact Int.natAbs_add_le _ _

private theorem even_chemDist_of_sum_eq {n N : ℕ} {B E : Matrix (Fin n) (Fin n) ℕ}
    (hB : ∑ i, ∑ j, B i j = N) (hE : ∑ i, ∑ j, E i j = N) :
    Even (chemDist B E) := by
  rw [← Int.even_natCast]
  have hcoe : (chemDist B E : ℤ) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((((E i j : ℤ) - (B i j : ℤ)).natAbs : ℤ) - ((E i j : ℤ) - (B i j : ℤ))) := by
    simp_rw [Finset.sum_sub_distrib]
    simp only [← Nat.cast_sum, hE, hB, sub_self, sub_zero]
    simp [chemDist, Nat.cast_sum]
  rw [hcoe]
  refine Finset.even_sum _ fun i _ => Finset.even_sum _ fun j _ => ?_
  let z : ℤ := (E i j : ℤ) - (B i j : ℤ)
  change Even ((z.natAbs : ℤ) - z)
  rcases le_total 0 z with hz | hz
  · rw [Int.natAbs_of_nonneg hz, sub_self]; exact Even.zero
  · refine ⟨-z, ?_⟩
    rw [Int.ofNat_natAbs_of_nonpos hz, sub_eq_add_neg, ← two_mul]

private theorem perm_inv_eq {n : ℕ} {Elt : Type} {el : Fin n → Elt}
    {p : Equiv.Perm (Fin n)} (hp : el ∘ ⇑p = el) :
    el ∘ ⇑p.symm = el := by
  ext x
  calc el (p.symm x) = el (p (p.symm x)) := (congrFun hp (p.symm x)).symm
    _ = el x := congrArg el (p.apply_symm_apply x)

private theorem perm_comp_eq {n : ℕ} {Elt : Type} {el : Fin n → Elt}
    {p q : Equiv.Perm (Fin n)} (hp : el ∘ ⇑p = el) (hq : el ∘ ⇑q = el) :
    el ∘ ⇑(p.trans q) = el := by
  ext x
  calc el ((p.trans q) x) = el (q (p x)) := rfl
    _ = el (p x) := congrFun hq (p x)
    _ = el x := congrFun hp x

private theorem chemDist_reindex {n : ℕ} (p : Equiv.Perm (Fin n))
    (B E : Matrix (Fin n) (Fin n) ℕ) :
    chemDist (Matrix.reindex p p B) (Matrix.reindex p p E) = chemDist B E := by
  unfold chemDist
  calc ∑ i, ∑ j,
        (((Matrix.reindex p p E i j : ℕ) : ℤ) - ((Matrix.reindex p p B i j : ℕ) : ℤ)).natAbs
      = ∑ i, ∑ j,
          ((E (p.symm i) (p.symm j) : ℤ) - (B (p.symm i) (p.symm j) : ℤ)).natAbs := rfl
    _ = ∑ i, ∑ j, ((E i (p.symm j) : ℤ) - (B i (p.symm j) : ℤ)).natAbs :=
      Equiv.sum_comp p.symm
        fun i => ∑ j, ((E i (p.symm j) : ℤ) - (B i (p.symm j) : ℤ)).natAbs
    _ = ∑ i, ∑ j, ((E i j : ℤ) - (B i j : ℤ)).natAbs :=
      Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp p.symm fun j => ((E i j : ℤ) - (B i j : ℤ)).natAbs

private theorem reindex_reindex {n : ℕ} (p q : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℕ) :
    Matrix.reindex q q (Matrix.reindex p p M) =
      Matrix.reindex (p.trans q) (p.trans q) M :=
  congrArg (fun e => e M) (Matrix.reindex_trans p p q q)

private theorem minChemDist_attained {n : ℕ} {Elt : Type} (el : Fin n → Elt)
    (B E : Matrix (Fin n) (Fin n) ℕ) :
    ∃ p : Equiv.Perm (Fin n), el ∘ ⇑p = el ∧
      minChemDist el B E = chemDist (Matrix.reindex p p B) E := by
  let S := {p : Equiv.Perm (Fin n) // el ∘ ⇑p = el}
  let f : S → ℕ := fun p => chemDist (Matrix.reindex p.1 p.1 B) E
  have hne : (Set.range f).Nonempty :=
    ⟨f ⟨Equiv.refl _, rfl⟩, ⟨⟨Equiv.refl _, rfl⟩, rfl⟩⟩
  obtain ⟨⟨p, hp⟩, hmin⟩ := Nat.sInf_mem hne
  exact ⟨p, hp, hmin.symm⟩

private theorem minChemDist_le {n : ℕ} {Elt : Type} (el : Fin n → Elt)
    {p : Equiv.Perm (Fin n)} (hp : el ∘ ⇑p = el)
    (B E : Matrix (Fin n) (Fin n) ℕ) :
    minChemDist el B E ≤ chemDist (Matrix.reindex p p B) E := by
  unfold minChemDist
  exact Nat.sInf_le ⟨⟨p, hp⟩, rfl⟩

private theorem minChemDist_perm_eq {n : ℕ} {Elt : Type} (el : Fin n → Elt)
    {p q : Equiv.Perm (Fin n)} (hp : el ∘ ⇑p = el) (hq : el ∘ ⇑q = el)
    (B E : Matrix (Fin n) (Fin n) ℕ) :
    minChemDist el (Matrix.reindex p p B) (Matrix.reindex q q E) = minChemDist el B E := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hmin⟩ := minChemDist_attained el B E
    let r : Equiv.Perm (Fin n) := (p.symm.trans s).trans q
    have hr : el ∘ ⇑r = el := perm_comp_eq (perm_comp_eq (perm_inv_eq hp) hs) hq
    have hre : Matrix.reindex r r (Matrix.reindex p p B) =
        Matrix.reindex q q (Matrix.reindex s s B) := by
      rw [reindex_reindex, reindex_reindex]
      have heqv : p.trans r = s.trans q := by ext x; simp [r]
      rw [heqv]
    calc minChemDist el (Matrix.reindex p p B) (Matrix.reindex q q E)
        ≤ chemDist (Matrix.reindex r r (Matrix.reindex p p B)) (Matrix.reindex q q E) :=
          minChemDist_le el hr _ _
      _ = chemDist (Matrix.reindex q q (Matrix.reindex s s B)) (Matrix.reindex q q E) := by
          rw [hre]
      _ = chemDist (Matrix.reindex s s B) E := chemDist_reindex q _ _
      _ = minChemDist el B E := hmin.symm
  · obtain ⟨r, hr, hmin⟩ :=
      minChemDist_attained el (Matrix.reindex p p B) (Matrix.reindex q q E)
    let s : Equiv.Perm (Fin n) := (p.trans r).trans q.symm
    have hs : el ∘ ⇑s = el := perm_comp_eq (perm_comp_eq hp hr) (perm_inv_eq hq)
    have hse : Matrix.reindex q q (Matrix.reindex s s B) =
        Matrix.reindex r r (Matrix.reindex p p B) := by
      rw [reindex_reindex, reindex_reindex]
      have heqv : s.trans q = p.trans r := by ext x; simp [s]
      rw [heqv]
    calc minChemDist el B E
        ≤ chemDist (Matrix.reindex s s B) E := minChemDist_le el hs _ _
      _ = chemDist (Matrix.reindex q q (Matrix.reindex s s B)) (Matrix.reindex q q E) :=
          (chemDist_reindex q _ _).symm
      _ = chemDist (Matrix.reindex r r (Matrix.reindex p p B)) (Matrix.reindex q q E) := by
          rw [hse]
      _ = minChemDist el (Matrix.reindex p p B) (Matrix.reindex q q E) := hmin.symm

end DugundjiUgiHelpers

/-- **Dugundji–Ugi chemical distance theorem.** As stated by M. Wochner, J. Brandt, A. von
Scholley and I. Ugi (below), the target statement to prove here: let $n$ and $N$ be natural
numbers, let
$\mathcal{B}_N$ be the set of symmetric $n \times n$ matrices with entries in $\mathbb{N}$ and
entry sum $N$, and let $\mathrm{el}$ assign an element to each of the $n$ atoms. Call an integer
$n \times n$ matrix a reaction matrix if it is symmetric with entry sum $0$, write
$d(B, E) = \sum_{i,j} |e_{ij} - b_{ij}|$, $(p \cdot B)_{ij} = b_{p^{-1}(i)\,p^{-1}(j)}$ for a
permutation $p$ of the atoms, $\mathfrak{S}$ for the permutations $p$ with
$\mathrm{el} \circ p = \mathrm{el}$, and $d_{\min}(B, E)$ for the least value of
$d(p \cdot B, E)$ over $p \in \mathfrak{S}$. Then, for all $B, E, C \in \mathcal{B}_N$:

1. $E - B$ is a reaction matrix; for every reaction matrix $R$, $B + R$ lies in $\mathcal{B}_N$
   exactly when all its entries are nonnegative; and the reaction matrices contain $0$ and are
   closed under sums and negatives;
2. $d(B, E) = 0$ exactly when $B = E$, $d(B, E) = d(E, B)$,
   $d(B, C) \le d(B, E) + d(E, C)$, and $d(B, E)$ is even;
3. for $p \in \mathfrak{S}$, $p \cdot B \in \mathcal{B}_N$ and
   $d(p \cdot B, p \cdot E) = d(B, E)$;
4. $d_{\min}(B, E) = d(p \cdot B, E)$ for some $p \in \mathfrak{S}$;
   $d_{\min}(p \cdot B, q \cdot E) = d_{\min}(B, E)$ for $p, q \in \mathfrak{S}$;
   $d_{\min}(B, E) = 0$ exactly when $p \cdot B = E$ for some $p \in \mathfrak{S}$;
   $d_{\min}(B, E) = d_{\min}(E, B)$; and $d_{\min}(B, C) \le d_{\min}(B, E) + d_{\min}(E, C)$.

Source: M. Wochner, J. Brandt, A. von Scholley and I. Ugi, *Chemical similarity, chemical
distance, and its exact determination*, Chimia 42 (1988), 217–225 (§4, p. 221), crediting J.
Dugundji and I. Ugi, *An algebraic model of constitutional chemistry as a basis for chemical
computer programs*, Fortschr. Chem. Forsch. 39 (1973), 19–64, which writes a reaction of an
ensemble with BE-matrix $B$ into one with BE-matrix $E$ as $B + R = E$ with a symmetric reaction
matrix $R$ of entry sum $0$, calls $d(B, E) = \sum_{i,j} |b_{ij} - e_{ij}|$ the chemical distance,
states that it is a genuine distance, the $\ell^1$ distance of the points representing $B$ and
$E$, and minimizes it over the renumberings $PBP^{-1}$ of the atoms. The cited sources do not state
the rest of (1), the evenness in (2), (3) or (4) beyond the definition of $d_{\min}$; they are part
of the target statement to prove here. -/
public theorem dugundji_ugi_chemical_distance :
    ∀ (n N : ℕ) (Elt : Type) (el : Fin n → Elt),
      let ι : Matrix (Fin n) (Fin n) ℕ → Matrix (Fin n) (Fin n) ℤ := fun B =>
        B.map fun x : ℕ => (x : ℤ)
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, IsReactionMatrix (ι E - ι B)) ∧
      (∀ B ∈ beMatrices n N, ∀ R : Matrix (Fin n) (Fin n) ℤ, IsReactionMatrix R →
        ((∃ C ∈ beMatrices n N, ι C = ι B + R) ↔ ∀ i j, 0 ≤ (B i j : ℤ) + R i j)) ∧
      IsReactionMatrix (0 : Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ R S : Matrix (Fin n) (Fin n) ℤ, IsReactionMatrix R → IsReactionMatrix S →
        IsReactionMatrix (R + S) ∧ IsReactionMatrix (-R)) ∧
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, ∀ C ∈ beMatrices n N,
        (chemDist B E = 0 ↔ B = E) ∧ chemDist B E = chemDist E B ∧
        chemDist B C ≤ chemDist B E + chemDist E C ∧ Even (chemDist B E)) ∧
      (∀ p : Equiv.Perm (Fin n), el ∘ ⇑p = el → ∀ B ∈ beMatrices n N,
        Matrix.reindex p p B ∈ beMatrices n N ∧
        ∀ E ∈ beMatrices n N,
          chemDist (Matrix.reindex p p B) (Matrix.reindex p p E) = chemDist B E) ∧
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, ∀ C ∈ beMatrices n N,
        (∃ p : Equiv.Perm (Fin n), el ∘ ⇑p = el ∧
          minChemDist el B E = chemDist (Matrix.reindex p p B) E) ∧
        (∀ p q : Equiv.Perm (Fin n), el ∘ ⇑p = el → el ∘ ⇑q = el →
          minChemDist el (Matrix.reindex p p B) (Matrix.reindex q q E) = minChemDist el B E) ∧
        (minChemDist el B E = 0 ↔
          ∃ p : Equiv.Perm (Fin n), el ∘ ⇑p = el ∧ Matrix.reindex p p B = E) ∧
        minChemDist el B E = minChemDist el E B ∧
        minChemDist el B C ≤ minChemDist el B E + minChemDist el E C) := by
  intro n N Elt el ι
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB E hE
    refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
    · simp only [ι, Matrix.sub_apply, Matrix.map_apply]
      rw [isSymm_apply hE.1 i j, isSymm_apply hB.1 i j]
    · simp only [ι, Matrix.sub_apply, Matrix.map_apply, Finset.sum_sub_distrib,
        ← Nat.cast_sum, hE.2, hB.2, sub_self]
  · intro B hB R hR
    constructor
    · rintro ⟨C, _, hCeq⟩ i j
      have hcij := congrFun (congrFun hCeq i) j
      simp only [ι, Matrix.add_apply, Matrix.map_apply] at hcij
      rw [← hcij]
      exact Int.natCast_nonneg _
    · intro hnn
      let C : Matrix (Fin n) (Fin n) ℕ := fun i j => ((B i j : ℤ) + R i j).toNat
      refine ⟨C, ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩, ?_⟩
      · apply Int.ofNat.inj
        change (C j i : ℤ) = (C i j : ℤ)
        dsimp only [C]
        rw [Int.toNat_of_nonneg (hnn j i), Int.toNat_of_nonneg (hnn i j),
          isSymm_apply hB.1 i j, isSymm_apply hR.1 i j]
      · apply Int.ofNat.inj
        have hsum_c : (∑ i, ∑ j, (C i j : ℤ)) = (N : ℤ) := by
          calc ∑ i, ∑ j, (C i j : ℤ)
              = ∑ i, ∑ j, ((B i j : ℤ) + R i j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                exact Int.toNat_of_nonneg (hnn i j)
            _ = (∑ i, ∑ j, (B i j : ℤ)) + ∑ i, ∑ j, R i j := by
                simp only [Finset.sum_add_distrib]
            _ = (N : ℤ) + 0 := by
                simp only [← Nat.cast_sum, hB.2, hR.2]
            _ = N := add_zero _
        simpa [Nat.cast_sum] using hsum_c
      · ext i j
        dsimp only [ι, C]
        rw [Matrix.add_apply, Matrix.map_apply]
        exact Int.toNat_of_nonneg (hnn i j)
  · exact ⟨Matrix.isSymm_zero, by simp⟩
  · intro R S hR hS
    refine ⟨⟨hR.1.add hS.1, ?_⟩, ⟨hR.1.neg, ?_⟩⟩
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, hR.2, hS.2, add_zero]
    · simp only [Matrix.neg_apply, Finset.sum_neg_distrib, hR.2, neg_zero]
  · intro B hB E hE C _
    exact ⟨chemDist_zero_iff B E, chemDist_comm B E, chemDist_triangle B E C,
      even_chemDist_of_sum_eq hB.2 hE.2⟩
  · intro p _ B hB
    refine ⟨⟨?_, ?_⟩, fun E _ => chemDist_reindex p B E⟩
    · rw [Matrix.IsSymm, Matrix.transpose_reindex, hB.1.eq]
    · rw [sum_reindex, hB.2]
  · intro B _ E _ C _
    refine ⟨minChemDist_attained el B E,
      fun p q hp hq => minChemDist_perm_eq el hp hq B E, ?_, ?_, ?_⟩
    · constructor
      · intro h0
        obtain ⟨p, hp, hmin⟩ := minChemDist_attained el B E
        rw [h0] at hmin
        exact ⟨p, hp, (chemDist_zero_iff _ _).mp hmin.symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact Nat.eq_zero_of_le_zero ((minChemDist_le el hp B _).trans
          (by rw [(chemDist_zero_iff _ _).mpr rfl]))
    · refine le_antisymm ?_ ?_
      · obtain ⟨p, hp, hmin⟩ := minChemDist_attained el E B
        calc minChemDist el B E
            ≤ chemDist (Matrix.reindex p.symm p.symm B) E :=
              minChemDist_le el (perm_inv_eq hp) B E
          _ = chemDist (Matrix.reindex p p (Matrix.reindex p.symm p.symm B))
                (Matrix.reindex p p E) :=
              (chemDist_reindex p _ _).symm
          _ = chemDist B (Matrix.reindex p p E) := by
              rw [reindex_reindex, Equiv.symm_trans_self, Matrix.reindex_refl_refl]
          _ = chemDist (Matrix.reindex p p E) B := chemDist_comm _ _
          _ = minChemDist el E B := hmin.symm
      · obtain ⟨p, hp, hmin⟩ := minChemDist_attained el B E
        calc minChemDist el E B
            ≤ chemDist (Matrix.reindex p.symm p.symm E) B :=
              minChemDist_le el (perm_inv_eq hp) E B
          _ = chemDist (Matrix.reindex p p (Matrix.reindex p.symm p.symm E))
                (Matrix.reindex p p B) :=
              (chemDist_reindex p _ _).symm
          _ = chemDist E (Matrix.reindex p p B) := by
              rw [reindex_reindex, Equiv.symm_trans_self, Matrix.reindex_refl_refl]
          _ = chemDist (Matrix.reindex p p B) E := chemDist_comm _ _
          _ = minChemDist el B E := hmin.symm
    · obtain ⟨p, hp, hpmin⟩ := minChemDist_attained el B E
      obtain ⟨q, hq, hqmin⟩ := minChemDist_attained el E C
      have hqp : el ∘ ⇑(p.trans q) = el := perm_comp_eq hp hq
      calc minChemDist el B C
          ≤ chemDist (Matrix.reindex (p.trans q) (p.trans q) B) C :=
            minChemDist_le el hqp B C
        _ = chemDist (Matrix.reindex q q (Matrix.reindex p p B)) C := by
            rw [← reindex_reindex]
        _ ≤ chemDist (Matrix.reindex q q (Matrix.reindex p p B)) (Matrix.reindex q q E) +
              chemDist (Matrix.reindex q q E) C :=
            chemDist_triangle _ _ _
        _ = chemDist (Matrix.reindex p p B) E + chemDist (Matrix.reindex q q E) C := by
            rw [chemDist_reindex q]
        _ = minChemDist el B E + minChemDist el E C := by
            rw [← hpmin, ← hqmin]

end WantedExt.Chemistry.EnumerationTopology

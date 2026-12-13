/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SubspaceCount
public import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Incidence moments for prescribed lines in a finite Grassmannian

Count the selected lines in each plane, first one at a time and then in ordered pairs.
Distinct lines span a two-dimensional space, so the second moment is independent of the
configuration of the lines. Its value controls how many planes meet the configuration.
-/

namespace Submodule.LineIncidence

open Module MathlibExt

variable {K : Type*} [Field K] [Finite K] {n : ℕ}

private abbrev V (K : Type*) (n : ℕ) := Fin n → K
private abbrev Gr (K : Type*) [Field K] (n k : ℕ) := {P : Submodule K (V K n) // finrank K P = k}
attribute [local instance] Fintype.ofFinite

private theorem containing (T : Submodule K (V K n)) (k : ℕ) :
    Nat.card {P : Gr K n k // T ≤ P.val} = if finrank K T ≤ k then
      gaussBinom (Nat.card K) (n - finrank K T) (k - finrank K T) else 0 := by
  classical
  by_cases ht : finrank K T ≤ k
  · rw [ite_eq_left ht]
    let E := T.comapMkQRelIso.toEquiv
    have hdim (P : Set.Ici T) : finrank K (E.symm P) + finrank K T = finrank K P.val := by
      have he := (Submodule.quotientQuotientEquivQuotient T P.val P.prop).finrank_eq
      have h₁ := (P.val.map T.mkQ).finrank_quotient_add_finrank
      have h₂ := T.finrank_quotient_add_finrank
      have h₃ := P.val.finrank_quotient_add_finrank
      change finrank K (P.val.map T.mkQ) + _ = _; omega
    let e : {P : Gr K n k // T ≤ P.val} ≃ {P : Set.Ici T // finrank K P.val = k} := {
      toFun := fun P => ⟨⟨P.val.val,P.prop⟩,P.val.prop⟩
      invFun := fun P => ⟨⟨P.val.val,P.prop⟩,P.val.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let f := E.symm.subtypeEquiv (p := fun P : Set.Ici T => finrank K P.val = k)
      (q := fun U : Submodule K (V K n ⧸ T) => finrank K U = k - finrank K T)
      (fun P => by have := hdim P; omega)
    have hq := T.finrank_quotient_add_finrank
    rw [finrank_fin_fun] at hq
    rw [Nat.card_congr (e.trans f), card_submodule_finrank_eq_gaussBinom,
      show finrank K (V K n ⧸ T) = n - finrank K T by omega]
  · have : IsEmpty {P : Gr K n k // T ≤ P.val} :=
      ⟨fun P => ht ((finrank_mono P.prop).trans P.val.prop.le)⟩
    rw [ite_eq_right ht, Nat.card_of_isEmpty]

omit [Finite K] in
private theorem span_dim {L M : Submodule K (V K n)} (hL : finrank K L = 1)
    (hM : finrank K M = 1) (hne : L ≠ M) : finrank K (L ⊔ M : Submodule K (V K n)) = 2 := by
  have hd := (isAtom_iff_finrank_eq_one.mpr hL).disjoint_of_ne
    (isAtom_iff_finrank_eq_one.mpr hM) hne
  have h := finrank_sup_add_finrank_inf_eq L M
  rw [hd.eq_bot, finrank_bot, add_zero, hL, hM] at h; exact h

open scoped Classical in
private theorem sum_hit (k : ℕ) (T : Submodule K (V K n)) :
    (∑ P : Gr K n k, if T ≤ P.val then 1 else 0) = Nat.card {P : Gr K n k // T ≤ P.val} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp

omit [Finite K] in
open scoped Classical in
private theorem line_count (S : Finset (Submodule K (V K n))) (P : Submodule K (V K n)) :
    (S.filter (· ≤ P)).card = ∑ L : S, if L.val ≤ P then 1 else 0 := by
  classical
  calc
    _ = ∑ L ∈ S, (if L ≤ P then 1 else 0 : ℕ) := by simp
    _ = _ := (Finset.sum_attach S (fun L => if L ≤ P then (1 : ℕ) else 0)).symm

end Submodule.LineIncidence

namespace Submodule

open LineIncidence Module MathlibExt
attribute [local instance] Fintype.ofFinite

open scoped Classical in
/-- **First moment of line incidences.** In an $n$-dimensional vector space over a finite field
of order $q$, let $S$ consist of $m$ distinct lines. For a $k$-plane $P$ write $N(P)$ for the
number of those lines contained in $P$. For $k\ge1$, the sum of $N(P)$ over all $k$-planes is
$m{n-1\brack k-1}_q$. The sum is empty for $k>n$.

Source: A. Gruica and A. Ravagnani, *Common Complements of Linear Subspaces and the Sparseness of
MRD Codes*, SIAM Journal on Applied Algebra and Geometry 6 (2022), no. 2, 79–110,
[DOI](https://doi.org/10.1137/21M1428947), read in
[arXiv:2011.02993v2](https://arxiv.org/pdf/2011.02993v2#page=10), Theorem 3.8 and proof, p. 10.
For $n\ge3$, $1\le k<n$, and a cone with at least $q$ elements, they give the degree of each
line of the cone. This gives the stated unnormalized moment; the empty family and dimensions
outside their range are proved here. -/
public theorem sum_card_line_incidence {K : Type*} [Field K] [Finite K] {n k : ℕ}
    (hk : 1 ≤ k) (S : Finset (Submodule K (Fin n → K))) (hS : ∀ L ∈ S, finrank K L = 1) :
    (∑ P : {P : Submodule K (Fin n → K) // finrank K P = k}, (S.filter (· ≤ P.val)).card) =
      S.card * gaussBinom (Nat.card K) (n - 1) (k - 1) := by
  classical
  simp_rw [line_count S]; rw [Finset.sum_comm]
  simp_rw [sum_hit, containing, hS _ (Subtype.prop _), ite_eq_left hk]
  simp

open scoped Classical in
/-- **Second moment of line incidences.** Let $S$ consist of $m$ distinct lines in a vector space
of dimension $n$ over a finite field of order $q$. For a $k$-plane $P$, let $N(P)$ count the
members of $S$ contained in $P$. For $k\ge1$, put $a={n-1\brack k-1}_q$ and put
$b={n-2\brack k-2}_q$ if $k\ge2$, or $b=0$ if $k=1$. Then $\sum_P N(P)^2=ma+m(m-1)b$.

Source: A. Gruica and A. Ravagnani, *Common Complements of Linear Subspaces and the Sparseness of
MRD Codes*, SIAM Journal on Applied Algebra and Geometry 6 (2022), no. 2, 79–110,
[DOI](https://doi.org/10.1137/21M1428947), read in
[arXiv:2011.02993v2](https://arxiv.org/pdf/2011.02993v2#page=10), Theorem 3.8 and proof, p. 10.
For a cone of at least $q$ elements, $n\ge3$ and $1\le k<n$, they give the common-neighbor
counts for equal and distinct ordered pairs of lines and their multiplicities. These give the
stated second moment; the empty family and dimensions outside their range are proved here. -/
public theorem sum_sq_card_line_incidence {K : Type*} [Field K] [Finite K] {n k : ℕ}
    (hk : 1 ≤ k) (S : Finset (Submodule K (Fin n → K))) (hS : ∀ L ∈ S, finrank K L = 1) :
    (∑ P : {P : Submodule K (Fin n → K) // finrank K P = k}, (S.filter (· ≤ P.val)).card ^ 2) =
      S.card * gaussBinom (Nat.card K) (n - 1) (k - 1) + S.card * (S.card - 1) *
        (if 2 ≤ k then gaussBinom (Nat.card K) (n - 2) (k - 2) else 0) := by
  classical
  let a := gaussBinom (Nat.card K) (n-1) (k-1)
  let b := if 2 ≤ k then gaussBinom (Nat.card K) (n-2) (k-2) else 0
  let hit (P : Gr K n k) (L : S) : ℕ := if L.val ≤ P.val then 1 else 0
  have pair (L M : S) : (∑ P : Gr K n k, hit P L * hit P M) = if M = L then a else b := by
    have h (P : Gr K n k) : hit P L * hit P M = if (L.val ⊔ M.val) ≤ P.val then 1 else 0 := by
      by_cases hL : L.val ≤ P.val <;> by_cases hM : M.val ≤ P.val <;> simp [hit, hL, hM]
    simp_rw [h]; rw [sum_hit, containing]
    by_cases he : M = L
    · subst M; rw [sup_idem, hS L.val L.prop, ite_eq_left hk, ite_eq_left rfl]
    · have hd := span_dim (hS L.val L.prop) (hS M.val M.prop) (fun h => he (Subtype.ext h.symm))
      simp [hd, he, b]
  have hsq (P : Gr K n k) : (S.filter (· ≤ P.val)).card ^ 2 =
      ∑ L : S, ∑ M : S, hit P L * hit P M := by
    rw [line_count S, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rfl
  have row (L : S) : (∑ M : S, if M = L then a else b) = a + (S.card - 1) * b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L), ite_eq_left rfl]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => b) (fun M hM =>
      ite_eq_right (Finset.ne_of_mem_erase hM))]
    simp
  simp_rw [hsq]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Gr K n k))) (t := (Finset.univ : Finset S)),
    pair, row]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; dsimp [a,b]; ring

open scoped Classical in
/-- **Bounds for planes containing at least one prescribed line.** For $k\ge1$, let $m\ge1$
distinct lines be given in an $n$-dimensional space over a finite field of order $q$. Set
$a={n-1\brack k-1}_q$,
and $b={n-2\brack k-2}_q$ if $k\ge2$ or $b=0$ for $k=1$. If $H$ counts the $k$-planes
containing at least one prescribed line, then $ma^2\le H(a+(m-1)b)$ and $H\le ma$.

Source: A. Gruica and A. Ravagnani, *Common Complements of Linear Subspaces and the Sparseness of
MRD Codes*, SIAM Journal on Applied Algebra and Geometry 6 (2022), no. 2, 79–110,
[DOI](https://doi.org/10.1137/21M1428947), read in
[arXiv:2011.02993v2](https://arxiv.org/pdf/2011.02993v2#page=10), Theorem 3.8 and proof, p. 10.
For a cone of at least $q$ elements, $n\ge3$ and $1\le k<n$, they bound the number of planes
meeting it nontrivially. Their proof displays the lower bound as $ma^2/(a+(m-1)b)$. The
denominator-free line-set bounds here follow from the two moments; the cases outside their
dimension range are proved here. -/
public theorem card_planes_meeting_lines_bounds {K : Type*} [Field K] [Finite K] {n k : ℕ}
    (hk : 1 ≤ k) (S : Finset (Submodule K (Fin n → K))) (hS : ∀ L ∈ S, finrank K L = 1)
    (hne : S.Nonempty) :
    let a := gaussBinom (Nat.card K) (n - 1) (k - 1)
    let b := if 2 ≤ k then gaussBinom (Nat.card K) (n - 2) (k - 2) else 0
    let H := Nat.card {P : {P : Submodule K (Fin n → K) // finrank K P = k} // ∃ L ∈ S, L ≤ P.val}
    S.card * a ^ 2 ≤ H * (a + (S.card - 1) * b) ∧ H ≤ S.card * a := by
  classical
  let a := gaussBinom (Nat.card K) (n-1) (k-1)
  let b := if 2 ≤ k then gaussBinom (Nat.card K) (n-2) (k-2) else 0
  let N (P : Gr K n k) := (S.filter (· ≤ P.val)).card
  let T := Finset.univ.filter (fun P : Gr K n k => 0 < N P)
  have he (P : Gr K n k) : 0 < N P ↔ ∃ L ∈ S, L ≤ P.val := by
    simp [N, Finset.card_pos, Finset.filter_nonempty_iff]
  have hcard : Nat.card {P : Gr K n k // ∃ L ∈ S, L ≤ P.val} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [T, he]
  have h₁ : ∑ P ∈ T, N P = S.card * a := by
    rw [show ∑ P ∈ T, N P = ∑ P, N P by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro P _
      by_cases hh : N P = 0 <;> simp [hh, Nat.pos_of_ne_zero]]
    exact sum_card_line_incidence hk S hS
  have h₂ : ∑ P ∈ T, N P ^ 2 = S.card * a + S.card * (S.card-1) * b := by
    rw [show ∑ P ∈ T, N P ^ 2 = ∑ P, N P ^ 2 by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro P _
      by_cases hh : N P = 0 <;> simp [hh, Nat.pos_of_ne_zero]]
    exact sum_sq_card_line_incidence hk S hS
  change S.card * a^2 ≤ _ ∧ _ ≤ S.card * a
  rw [hcard]
  constructor
  · have hh := sq_sum_le_card_mul_sum_sq (s := T) (f := N)
    rw [h₁,h₂] at hh
    apply Nat.le_of_mul_le_mul_left (c := S.card)
    · calc
        _ = (S.card*a)^2 := by ring
        _ ≤ _ := hh
        _ = _ := by dsimp [a,b]; ring
    · exact Finset.card_pos.mpr hne
  · rw [← h₁]
    calc
      _ = ∑ _P ∈ T, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2

end Submodule

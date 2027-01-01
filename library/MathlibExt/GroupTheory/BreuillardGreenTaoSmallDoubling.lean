/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.DoublingConst
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Additive.ApproximateSubgroup
import Mathlib.Combinatorics.Additive.RuzsaCovering
import MathlibExt.GroupTheory.ApproximateSubgroupNilpotentQuotient

/-!
# The Breuillard–Green–Tao theorem for sets of small doubling

`MetaMathlibExt.breuillard_green_tao_small_doubling` states that a nonempty finite subset `A` of a
group with `|A * A| ≤ K * |A|` is covered by at most `C` left cosets of a subgroup `N` which has a
normal subgroup `D ⊆ (A / A) ^ 4` such that `N ⧸ D` is nilpotent of class at most `C` and generated
by at most `C` elements, where `C > 0` depends only on `K`.

## Main results

* `MetaMathlibExt.breuillard_green_tao_small_doubling`: the structure of sets of small doubling.

## The proof

* Let `X` be a nonempty subset of `A` for which `|X * A| / |X|` is least. Then `|A| ≤ K * |X|`, and
  the Plünnecke–Petridis inequality gives `|X ^ 3| ≤ K ^ 2 * |X|`. So products of boundedly many
  factors `X` and `X⁻¹` are small, and Ruzsa's covering lemma shows that `X / X` is an approximate
  subgroup and that boundedly many of its left translates cover `A`.
* The fourth power of `X / X` lies in `(A / A) ^ 4`. So the structure theorem for the fourth power
  of a finite approximate subgroup,
  `MetaMathlibExt.exists_nilpotent_quotient_of_isApproximateSubgroup`, applied to `X / X` gives the
  subgroups `N` and `D`.

Source: S. Machado, *Topics in Geometric Group Theory* lecture notes, Theorem 1.8; original
E. Breuillard, B. Green, and T. Tao, *The structure of approximate groups*, Publ. Math. IHÉS
116 (2012).
-/

namespace MetaMathlibExt

open scoped Combinatorics.Additive Pointwise

/-- A nonempty finite set `A` with `|A * A| ≤ K * |A|` is covered by at most `K ^ 2` left translates
of a finite `(K ^ 2) ^ 9`-approximate subgroup `T` whose fourth power lies in `(A / A) ^ 4`. -/
private lemma exists_isApproximateSubgroup {G : Type*} [Group G] [DecidableEq G] {K : ℝ}
    {A : Finset G} (hA : A.Nonempty) (hAA : ((A * A).card : ℝ) ≤ K * A.card) :
    ∃ T : Set G, T.Finite ∧ IsApproximateSubgroup ((K ^ 2) ^ 9) T ∧
      T ^ 4 ⊆ ((A : Set G) / A) ^ 4 ∧ CovBySMul G (K ^ 2) (A : Set G) T := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hAmem : A ∈ A.powerset.erase ∅ := by simp [hA.ne_empty]
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image (A.powerset.erase ∅)
    (fun X => ((X * A).card : ℝ) / X.card) ⟨A, hAmem⟩
  obtain ⟨hX0, hXA⟩ : X.Nonempty ∧ X ⊆ A := by
    simpa [Finset.nonempty_iff_ne_empty] using hX
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX0.card_pos
  have hXA1 : ((X * A).card : ℝ) ≤ K * X.card :=
    (div_le_iff₀ hXpos).1 ((hmin A hAmem).trans ((div_le_iff₀ hA0).2 hAA))
  have hAX : (A.card : ℝ) ≤ K * X.card :=
    le_trans (by exact_mod_cast Finset.card_le_card_mul_left hX0) hXA1
  have hK : 0 ≤ K := (pos_of_mul_pos_left (hA0.trans_le hAX) hXpos.le).le
  have hpet := Finset.pluennecke_petridis_inequality_mul X (A := X) (B := A) fun X' hX' => by
    rcases X'.eq_empty_or_nonempty with rfl | h'
    · simp
    have h := hmin X' (by simp [h'.ne_empty, hX'.trans hXA])
    rw [div_le_div_iff₀ hXpos (by exact_mod_cast h'.card_pos)] at h
    exact_mod_cast h
  have htriple : ((X ^ 3).card : ℝ) ≤ K ^ 2 * X.card := by
    have h1 : ((X ^ 3).card : ℝ) ≤ (X * X * A).card := by
      rw [pow_succ, sq]
      exact_mod_cast Finset.card_le_card (Finset.mul_subset_mul_left hXA)
    have h2 : ((X * X).card : ℝ) ≤ (X * A).card := by
      exact_mod_cast Finset.card_le_card (Finset.mul_subset_mul_left hXA)
    have h3 : ((X * X * A).card : ℝ) * X.card ≤ (X * A).card * (X * X).card := by
      exact_mod_cast hpet
    refine le_of_mul_le_mul_right ?_ hXpos
    calc ((X ^ 3).card : ℝ) * X.card ≤ (X * X * A).card * X.card := by gcongr
      _ ≤ (X * A).card * (X * X).card := h3
      _ ≤ (K * X.card) * (K * X.card) := by
        gcongr
        exact h2.trans hXA1
      _ = K ^ 2 * X.card * X.card := by ring
  have hfive : (((X / X) ^ 2 * X).card : ℝ) ≤ (K ^ 2) ^ 9 * X.card := by
    have h := Finset.small_alternating_pow_of_small_tripling (m := 5) (by norm_num) htriple
      ![1, -1, 1, -1, 1] (by simp [Fin.forall_fin_succ])
    simpa [List.finRange_succ, div_eq_mul_inv, sq, mul_assoc] using h
  have htwo : ((A * X).card : ℝ) ≤ K ^ 2 * X.card := by
    have h : ((A * X).card : ℝ) ≤ (A * A).card := by
      exact_mod_cast Finset.card_le_card (Finset.mul_subset_mul_left hXA)
    calc ((A * X).card : ℝ) ≤ K * A.card := h.trans hAA
      _ ≤ K * (K * X.card) := by gcongr
      _ = K ^ 2 * X.card := by ring
  obtain ⟨F, -, hF, hXF⟩ := Finset.ruzsa_covering_mul hX0 hfive
  obtain ⟨E, -, hE, hAE⟩ := Finset.ruzsa_covering_mul hX0 htwo
  have hXA' : (X : Set G) ⊆ A := Finset.coe_subset.2 hXA
  refine ⟨(X : Set G) / X, X.finite_toSet.div X.finite_toSet,
    ⟨(Finset.coe_nonempty.2 hX0).one_mem_div, inv_div _ _, F, hF, ?_⟩,
    Set.pow_subset_pow_left (Set.div_subset_div hXA' hXA'), E, hE, ?_⟩
  · exact_mod_cast hXF
  · exact_mod_cast hAE

@[expose] public section

/-- **Breuillard–Green–Tao theorem (small doubling form).** For every real number $K$ there is a
natural number $C > 0$ with the following property. Let $G$ be a group and let $A$ be a nonempty
finite subset of $G$ such that the product set $A A = \{ab : a, b \in A\}$ satisfies
$|A A| \le K |A|$. Then there are a subgroup $N$ of $G$, a normal subgroup $D$ of $N$ and a finite
subset $S$ of $N / D$ with at most $C$ elements such that $N / D$ is nilpotent of class at most
$C$ (its upper central series reaches $N / D$ at step $C$), $S$ generates $N / D$, every element
of $D$ is a product of four elements of $A A^{-1} = \{ab^{-1} : a, b \in A\}$, and there are
$a_1, \dots, a_C \in G$ such that $A$ is contained in the union of the left cosets
$a_1 N, \dots, a_C N$ of $N$.

Sources: S. Machado, *Topics in Geometric Group Theory* lecture notes,
<https://sites.google.com/view/simonmachado/teaching>, Theorem 1.8;
original B. Breuillard, B. Green, T. Tao, *The structure of approximate
groups*, Publ. Math. IHÉS 116 (2012). -/
public theorem breuillard_green_tao_small_doubling {K : ℝ} :
    ∃ C : ℕ, 0 < C ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (A : Finset G)
        (_hA_nonempty : A.Nonempty) (_hA : ((σₘ[A] : ℚ≥0) : ℝ) ≤ K),
        ∃ (N : Subgroup G) (D : Subgroup N) (_hD : D.Normal)
          (S : Finset (N ⧸ D)),
          Subgroup.upperCentralSeries (N⧸ D) C = ⊤ ∧
            S.card ≤ C ∧
            Subgroup.closure (↑S : Set (N ⧸ D)) = ⊤ ∧
            ((↑) '' (D : Set N) : Set G) ⊆ ((A / A) ^ 4 : Set G) ∧
            ∃ a : Fin C → G, (A : Set G) ⊆ ⋃ i, a i • (N : Set G)
    := by
  classical
  obtain ⟨C, hC⟩ := exists_nilpotent_quotient_of_isApproximateSubgroup ((K ^ 2) ^ 9)
  refine ⟨max C (⌊K ^ 2⌋₊ * C) + 1, Nat.succ_pos _, fun {G} _ _ A hA hAK => ?_⟩
  have hAA : ((A * A).card : ℝ) ≤ K * A.card := by
    have h : ((σₘ[A] : ℚ≥0) : ℝ) * A.card = (A * A).card := by
      exact_mod_cast Finset.mulConst_mul_card A A
    rw [← h]
    gcongr
  obtain ⟨T, hTfin, hTapp, hT4, F, hF, hAF⟩ := exists_isApproximateSubgroup hA hAA
  obtain ⟨H, N, hN, S, F', h1, h2, h3, h4, h5, h6⟩ := hC hTfin hTapp
  have hCle : C ≤ max C (⌊K ^ 2⌋₊ * C) + 1 := (le_max_left _ _).trans (Nat.le_succ _)
  refine ⟨H, N, hN, S, top_le_iff.1 (h1.symm.le.trans (Subgroup.upperCentralSeries_mono _ hCle)),
    h2.trans hCle, h3, h4.trans hT4, ?_⟩
  have hcard : (F * F').card ≤ max C (⌊K ^ 2⌋₊ * C) + 1 :=
    (Finset.card_mul_le.trans (Nat.mul_le_mul (Nat.le_floor hF) h5)).trans
      ((le_max_right _ _).trans (Nat.le_succ _))
  refine ⟨fun i => if h : (i : ℕ) < (F * F').card then ((F * F').equivFin.symm ⟨i, h⟩ : G) else 1,
    fun a ha => ?_⟩
  obtain ⟨b, hb, t, ht, rfl⟩ := hAF ha
  obtain ⟨d, hd, x, hx, rfl⟩ := h6 (Set.subset_pow hTapp.one_mem (by norm_num) ht)
  have hbd : b * d ∈ F * F' := Finset.mul_mem_mul hb hd
  refine Set.mem_iUnion.2 ⟨⟨(F * F').equivFin ⟨b * d, hbd⟩,
    ((F * F').equivFin ⟨b * d, hbd⟩).2.trans_le hcard⟩, ?_⟩
  simp only [Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]
  exact ⟨x, hx, mul_assoc _ _ _⟩

end

end MetaMathlibExt

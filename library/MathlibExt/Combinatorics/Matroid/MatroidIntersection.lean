/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Order.CompletePartialOrder

@[expose] public section

section
namespace MathlibExt.Combinatorics.Matroid.MatroidIntersectionWanted

/-!
# Edmonds' matroid intersection min-max

Proves the finite matroid-intersection min-max theorem.
-/

/-- **Matroid intersection for abstract rank functions.** Let $E$ be a finite subset of a type
$\alpha$, let $k$ be a natural number, and let $r_1, r_2$ be functions from the finite subsets of
$\alpha$ to $\mathbb{N}$ such that, for $i = 1, 2$ and all finite $X, Y \subseteq \alpha$, we have
$r_i(X) \le |X|$, $r_i(X) \le r_i(Y)$ whenever $X \subseteq Y$, and
$r_i(X \cap Y) + r_i(X \cup Y) \le r_i(X) + r_i(Y)$. If every $X \subseteq E$ satisfies
$k \le r_1(X) + r_2(E \setminus X)$, then there is a set $I \subseteq E$ with
$r_1(I) = r_2(I) = |I|$ and $|I| \ge k$.

Proved by induction on $E$, via deletion and contraction. -/
theorem exists_common_indep_of_cut_le
    {α : Type*} [DecidableEq α]
    (E : Finset α) (k : ℕ) (r₁ r₂ : Finset α → ℕ)
    (hle₁ : ∀ X, r₁ X ≤ X.card)
    (hle₂ : ∀ X, r₂ X ≤ X.card)
    (hmono₁ : ∀ X Y, X ⊆ Y → r₁ X ≤ r₁ Y)
    (hmono₂ : ∀ X Y, X ⊆ Y → r₂ X ≤ r₂ Y)
    (hsub₁ : ∀ X Y, r₁ (X ∩ Y) + r₁ (X ∪ Y) ≤ r₁ X + r₁ Y)
    (hsub₂ : ∀ X Y, r₂ (X ∩ Y) + r₂ (X ∪ Y) ≤ r₂ X + r₂ Y)
    (hcut : ∀ X, X ⊆ E → k ≤ r₁ X + r₂ (E \ X)) :
    ∃ I, I ⊆ E ∧ r₁ I = I.card ∧ r₂ I = I.card ∧ k ≤ I.card := by
  induction E using Finset.induction_on generalizing k r₁ r₂ with
  | empty =>
    exact ⟨∅, subset_rfl, by simpa using hle₁ ∅, by simpa using hle₂ ∅,
      (hcut ∅ subset_rfl).trans (add_le_add (hle₁ ∅) (hle₂ ∅))⟩
  | insert e E₀ he ih =>
    by_cases hdel : ∀ X ⊆ E₀, k ≤ r₁ X + r₂ (E₀ \ X)
    · obtain ⟨J, hJ, h⟩ := ih k r₁ r₂ hle₁ hle₂ hmono₁ hmono₂ hsub₁ hsub₂ hdel
      exact ⟨J, hJ.trans (Finset.subset_insert e E₀), h⟩
    push Not at hdel
    obtain ⟨X, hXE, hX⟩ := hdel
    -- The two cuts of `insert e E₀` that a cut `Y` of `E₀` gives.
    have cut (Y : Finset α) (hY : Y ⊆ E₀) :
        k ≤ r₁ Y + r₂ (insert e (E₀ \ Y)) ∧ k ≤ r₁ (insert e Y) + r₂ (E₀ \ Y) := by
      have h := hcut Y (hY.trans (Finset.subset_insert e E₀))
      have h' := hcut (insert e Y) (Finset.insert_subset_insert e hY)
      rw [Finset.insert_sdiff_of_notMem _ fun h => he (hY h)] at h
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem he] at h'
      exact ⟨h, h'⟩
    -- If adding `e` raises the rank of some set, contracting `e` gives a rank function again.
    have contract (r : Finset α → ℕ) (hle : ∀ X, r X ≤ X.card)
        (hmono : ∀ X Y, X ⊆ Y → r X ≤ r Y)
        (hsub : ∀ X Y, r (X ∩ Y) + r (X ∪ Y) ≤ r X + r Y)
        (Z : Finset α) (heZ : e ∉ Z) (hZ : r Z < r (insert e Z)) :
        (∀ X, 1 ≤ r (insert e X)) ∧ (∀ X, r (insert e X) - 1 ≤ X.card) ∧
          (∀ X Y, X ⊆ Y → r (insert e X) - 1 ≤ r (insert e Y) - 1) ∧
          ∀ X Y, (r (insert e (X ∩ Y)) - 1) + (r (insert e (X ∪ Y)) - 1) ≤
            (r (insert e X) - 1) + (r (insert e Y) - 1) := by
      have hpos (X : Finset α) : 1 ≤ r (insert e X) := by
        have h := hsub {e} Z
        rw [Finset.singleton_inter_of_notMem heZ, Finset.singleton_union] at h
        have := hmono {e} (insert e X) (by simp)
        omega
      refine ⟨hpos, fun X => Nat.sub_le_of_le_add ((hle _).trans (Finset.card_insert_le e X)),
        fun X Y h => Nat.sub_le_sub_right (hmono _ _ (Finset.insert_subset_insert e h)) 1,
        fun X Y => ?_⟩
      have h := hsub (insert e X) (insert e Y)
      rw [← Finset.insert_inter_distrib, ← Finset.insert_union_distrib] at h
      have := hpos (X ∩ Y)
      have := hpos (X ∪ Y)
      omega
    have heX : e ∉ X := fun h => he (hXE h)
    have heX' : e ∉ E₀ \ X := fun h => he (Finset.sdiff_subset h)
    obtain ⟨hpos₁, hle₁', hmono₁', hsub₁'⟩ := contract r₁ hle₁ hmono₁ hsub₁ X heX
      (by have := (cut X hXE).2; omega)
    obtain ⟨hpos₂, hle₂', hmono₂', hsub₂'⟩ := contract r₂ hle₂ hmono₂ hsub₂ (E₀ \ X) heX'
      (by have := (cut X hXE).1; omega)
    by_cases hcon : ∀ Y ⊆ E₀, k - 1 ≤ (r₁ (insert e Y) - 1) + (r₂ (insert e (E₀ \ Y)) - 1)
    · obtain ⟨J, hJ, hJ₁, hJ₂, hJk⟩ :=
        ih (k - 1) _ _ hle₁' hle₂' hmono₁' hmono₂' hsub₁' hsub₂' hcon
      have hcard := Finset.card_insert_of_notMem fun h => he (hJ h)
      have := hpos₁ J
      have := hpos₂ J
      refine ⟨insert e J, Finset.insert_subset_insert e hJ, ?_, ?_, ?_⟩ <;> omega
    · push Not at hcon
      obtain ⟨Y, hYE, hY⟩ := hcon
      have h₁ := hsub₁ X (insert e Y)
      rw [Finset.inter_insert_of_notMem heX, Finset.union_insert] at h₁
      have h₂ := hsub₂ (E₀ \ X) (insert e (E₀ \ Y))
      rw [Finset.inter_insert_of_notMem heX', Finset.union_insert, ← Finset.sdiff_union_distrib,
        ← Finset.sdiff_inter_distrib_right] at h₂
      have := (cut (X ∩ Y) (Finset.inter_subset_left.trans hXE)).1
      have := (cut (X ∪ Y) (Finset.union_subset hXE hYE)).2
      have := hpos₁ Y
      have := hpos₂ (E₀ \ Y)
      omega

/--
**Edmonds' matroid intersection theorem.** Let $M_1$ and $M_2$ be matroids on a finite type
$\alpha$, with arbitrary ground sets, and let $k$ be a natural number. There is a set
$I \subseteq \alpha$ independent in both $M_1$ and $M_2$ with $|I| \ge k$ if and only if every
$X \subseteq \alpha$ satisfies $k \le r_1(X) + r_2(\alpha \setminus X)$, where $r_i(Y)$ is the
largest size of a subset of $Y$ independent in $M_i$.
-/
theorem edmonds_matroid_intersection'
    {α : Type*} [Finite α]
    {M₁ M₂ : Matroid α}
    {k : ℕ} :
    (∃ I : Finset α, M₁.Indep (I : Set α) ∧
      M₂.Indep (I : Set α) ∧ k ≤ I.card) ↔
    ∀ X : Set α, (k : ℕ∞) ≤ M₁.eRk X + M₂.eRk Xᶜ := by
  classical
  have := Fintype.ofFinite α
  constructor
  · rintro ⟨I, hI₁, hI₂, hk⟩ X
    calc (k : ℕ∞) ≤ (I : Set α).encard := by simpa using hk
      _ = (↑I ∩ X : Set α).encard + (↑I \ X : Set α).encard := by
        rw [add_comm, Set.encard_sdiff_add_encard_inter]
      _ ≤ M₁.eRk X + M₂.eRk Xᶜ := add_le_add
        ((hI₁.subset Set.inter_subset_left).encard_le_eRk_of_subset Set.inter_subset_right)
        ((hI₂.subset Set.sdiff_subset).encard_le_eRk_of_subset (Set.sdiff_subset_compl _ X))
  · intro hcut
    have hcast (M : Matroid α) (X : Finset α) : ((M.eRk X).toNat : ℕ∞) = M.eRk X :=
      ENat.natCast_toNat (Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite X.finite_toSet))
    have hrank (M : Matroid α) : (∀ X : Finset α, (M.eRk X).toNat ≤ X.card) ∧
        (∀ X Y : Finset α, X ⊆ Y → (M.eRk X).toNat ≤ (M.eRk Y).toNat) ∧
        ∀ X Y : Finset α, (M.eRk ↑(X ∩ Y)).toNat + (M.eRk ↑(X ∪ Y)).toNat ≤
          (M.eRk X).toNat + (M.eRk Y).toNat := by
      simp only [← ENat.natCast_le_natCast, Nat.cast_add, hcast,
        ← Set.encard_coe_eq_coe_finsetCard]
      exact ⟨fun X => M.eRk_le_encard X, fun X Y h => M.eRk_mono (Finset.coe_subset.mpr h),
        fun X Y => by simpa using M.eRk_inter_add_eRk_union_le X Y⟩
    have hindep (M : Matroid α) (I : Finset α) (h : (M.eRk I).toNat = I.card) : M.Indep I := by
      rw [Matroid.indep_iff_eRk_eq_encard_of_finite I.finite_toSet, ← hcast, h,
        Set.encard_coe_eq_coe_finsetCard]
    obtain ⟨hle₁, hmono₁, hsub₁⟩ := hrank M₁
    obtain ⟨hle₂, hmono₂, hsub₂⟩ := hrank M₂
    obtain ⟨I, -, hI₁, hI₂, hk⟩ := exists_common_indep_of_cut_le Finset.univ k _ _ hle₁ hle₂
      hmono₁ hmono₂ hsub₁ hsub₂ fun X _ => by
        rw [← ENat.natCast_le_natCast, Nat.cast_add, hcast, hcast, ← Finset.compl_eq_univ_sdiff,
          Finset.coe_compl]
        exact hcut X
    exact ⟨I, hindep M₁ I hI₁, hindep M₂ I hI₂, hk⟩

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
set_option linter.unusedVariables false in
/--
**Edmonds' matroid intersection theorem for matroids on the whole type.** Let $M_1$ and $M_2$ be
matroids on a finite type $\alpha$, each with ground set all of $\alpha$, and let $k$ be a natural
number. There is a set $I \subseteq \alpha$ independent in both $M_1$ and $M_2$ with $|I| \ge k$
if and only if every $X \subseteq \alpha$ satisfies $k \le r_1(X) + r_2(\alpha \setminus X)$,
where $r_i$ is the rank function of $M_i$.

The hypotheses on the ground sets are not needed; the general version drops them.

Proves `Wanted` entry `edmonds_matroid_intersection`.

Source: J. Edmonds, Submodular Functions, Matroids, and Certain Polyhedra, Combinatorial Structures
and Their Applications (1970), 69–87.
-/
theorem edmonds_matroid_intersection
    {α : Type*} [Fintype α] [DecidableEq α]
    {M₁ M₂ : Matroid α}
    (h₁ : M₁.E = Set.univ) (h₂ : M₂.E = Set.univ)
    {k : ℕ} :
    (∃ I : Finset α, M₁.Indep (I : Set α) ∧
      M₂.Indep (I : Set α) ∧ k ≤ I.card) ↔
    ∀ X : Set α, (k : ℕ∞) ≤ M₁.eRk X + M₂.eRk Xᶜ :=
  edmonds_matroid_intersection'

end MathlibExt.Combinatorics.Matroid.MatroidIntersectionWanted

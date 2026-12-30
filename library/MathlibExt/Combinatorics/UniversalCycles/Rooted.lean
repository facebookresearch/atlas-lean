/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset

/-!
# Rooted extensions inside a reserve

When a new vertex is placed, impose exactly the constraints from template edges completed
at that step. Roots need not be in the reserve. This applies both to rooting a cycle at one
edge and to rooting it everywhere except at the vertex opposite a completed link path.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def EmbedsOn {V : Type*} {n : ℕ} (F : Finset (Finset V))
    (G : Finset (Finset (Fin n))) (D : Finset V) (f : V → Fin n) :=
  Set.InjOn f ↑D ∧ ∀ e ∈ F, e ⊆ D → e.image f ∈ G

private theorem extend_root {V : Type*} [DecidableEq V] {n k b h : ℕ} (F : Finset (Finset V))
    (G : Finset (Finset (Fin n))) (U : Finset (Fin n)) (D : Finset V) (f : V → Fin n)
    (he : EmbedsOn F G D f) (y : V) (hy : y ∉ D) (hs : ∀ e ∈ F, e.card = k)
    (hd : (F.filter (y ∈ ·)).card ≤ h) (hroom : D.card + b * h < U.card)
    (hg : ∀ T : Finset (Finset (Fin n)), T.card ≤ h → (∀ s ∈ T, s.card = k - 1) →
      U.card - b * T.card ≤ (U.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G).card) :
    ∃ g : V → Fin n, (∀ t ∈ D, g t = f t) ∧ g y ∈ U ∧ EmbedsOn F G (insert y D) g := by
  classical
  let A := (F.filter (y ∈ ·)).filter fun e ↦ e.erase y ⊆ D
  let T := A.image fun e ↦ (e.erase y).image f
  have ht : T.card ≤ h := Finset.card_image_le.trans
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans hd)
  have hsize (s : Finset (Fin n)) (hst : s ∈ T) : s.card = k - 1 := by
    obtain ⟨e, ha, rfl⟩ := Finset.mem_image.mp hst
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp ha
    obtain ⟨hef, hye⟩ := Finset.mem_filter.mp h₁
    rw [Finset.card_image_of_injOn (he.1.mono h₂), Finset.card_erase_of_mem hye, hs e hef]
  let good := U.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G
  have hbig : (D.image f).card < good.card := by
    have hlow := hg T ht hsize
    have hmul := Nat.mul_le_mul_left b ht
    exact Finset.card_image_le.trans_lt (by dsimp [good]; omega)
  obtain ⟨x, hx, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hbig
  let g := Function.update f y x
  have gy : g y = x := Function.update_self ..
  have same (t : V) (ht : t ∈ D) : g t = f t :=
    Function.update_of_ne (fun h : t = y ↦ hy (h ▸ ht)) _ _
  have inj : Set.InjOn g ↑(insert y D) := by
    intro s hs t ht heq
    by_cases hsy : s = y
    · subst s
      by_cases hty : t = y
      · exact hty.symm
      · have htD := (Finset.mem_insert.mp ht).resolve_left hty
        exact False.elim (fresh (Finset.mem_image.mpr
          ⟨t, htD, (same t htD).symm.trans (heq.symm.trans gy)⟩))
    · have hsD := (Finset.mem_insert.mp hs).resolve_left hsy
      by_cases hty : t = y
      · subst t
        exact False.elim (fresh (Finset.mem_image.mpr
          ⟨s, hsD, (same s hsD).symm.trans (heq.trans gy)⟩))
      · have htD := (Finset.mem_insert.mp ht).resolve_left hty
        exact he.1 hsD htD ((same s hsD).symm.trans (heq.trans (same t htD)))
  refine ⟨g, same, gy ▸ (Finset.mem_filter.mp hx).1, inj, ?_⟩
  intro e hef hsub
  by_cases hye : y ∈ e
  · have her : e.erase y ⊆ D := fun t ht ↦ (Finset.mem_insert.mp
      (hsub (Finset.mem_erase.mp ht).2)).resolve_left (Finset.mem_erase.mp ht).1
    have ht' : (e.erase y).image f ∈ T := Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hef, hye⟩, her⟩, rfl⟩
    have heq : e.image g = insert x ((e.erase y).image f) := calc
      e.image g = (insert y (e.erase y)).image g := by rw [Finset.insert_erase hye]
      _ = insert x ((e.erase y).image f) := by
        rw [Finset.image_insert, gy, Finset.image_congr (fun t ht ↦ same t (her ht))]
    exact heq ▸ ((Finset.mem_filter.mp hx).2 _ ht').2
  · have hD : e ⊆ D := fun t ht ↦ (Finset.mem_insert.mp (hsub ht)).resolve_left
      (fun h ↦ hye (h ▸ ht))
    rw [Finset.image_congr (fun t ht ↦ same t (hD ht))]
    exact he.2 e hef hD

/-- **Rooted embedding in a common-neighbor reserve.** Let $F$ be a $k$-uniform hypergraph
on a finite vertex set $V$ with maximum vertex degree at most $h$. Its roots $D\subseteq V$
are labeled injectively on an $n$-letter alphabet; every edge contained in $D$ is already an
edge of the host $G$. Let $U$ be a reserve with $|U|\ge |V|+bh$. Suppose every family $T$
of at most $h$ sets of size $k-1$ has at least $|U|-b|T|$ common extending vertices in
$U$ for edges of $G$. Then the labeling extends to an injection of $V$ taking every edge of
$F$ into $G$ and every nonroot into $U$. Subtraction is truncated at $0$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted embedding; near-complete case)][glockKuhnLoOsthus2023]. -/
public theorem exists_rooted_embedding {V : Type*} [Fintype V] [DecidableEq V] {n k b h : ℕ}
    (F : Finset (Finset V)) (G : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (D : Finset V) (f : V → Fin n) (hinj : Set.InjOn f ↑D)
    (hroot : ∀ e ∈ F, e ⊆ D → e.image f ∈ G) (hs : ∀ e ∈ F, e.card = k)
    (hd : ∀ y, (F.filter (y ∈ ·)).card ≤ h) (hroom : Fintype.card V + b * h ≤ U.card)
    (hg : ∀ T : Finset (Finset (Fin n)), T.card ≤ h → (∀ s ∈ T, s.card = k - 1) →
      U.card - b * T.card ≤ (U.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G).card) :
    ∃ g : V ↪ Fin n, (∀ t ∈ D, g t = f t) ∧ (∀ t ∉ D, g t ∈ U) ∧ ∀ e ∈ F, e.image g ∈ G := by
  classical
  have fill (S : Finset V) : ∃ g : V → Fin n, (∀ t ∈ D, g t = f t) ∧
      (∀ t ∈ S, t ∉ D → g t ∈ U) ∧ EmbedsOn F G (D ∪ S) g := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, fun _ _ ↦ rfl, by simp, by simpa [EmbedsOn] using And.intro hinj hroot⟩
    | insert y S _ ih =>
      obtain ⟨g, hold, hU, he⟩ := ih
      rw [Finset.union_insert]
      by_cases hy : y ∈ D ∪ S
      · refine ⟨g, hold, ?_, by rwa [Finset.insert_eq_of_mem hy]⟩
        intro t ht hD
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hU t ((Finset.mem_union.mp hy).resolve_left hD) hD
        · exact hU t ht hD
      · have hlt : (D ∪ S).card < Fintype.card V := Finset.card_lt_univ_of_notMem hy
        obtain ⟨g', hkeep, hyU, he'⟩ := extend_root F G U (D ∪ S) g he y hy hs (hd y) (by omega) hg
        refine ⟨g', fun t ht ↦ (hkeep t (Finset.mem_union_left _ ht)).trans (hold t ht), ?_, he'⟩
        intro t ht hD
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hyU
        · exact hkeep t (Finset.mem_union_right _ ht) ▸ hU t ht hD
  obtain ⟨g, hkeep, hU, he⟩ := fill Finset.univ
  rw [Finset.union_eq_right.mpr (Finset.subset_univ D)] at he
  exact ⟨⟨g, fun _ _ h ↦ he.1 (Finset.mem_univ _) (Finset.mem_univ _) h⟩, hkeep,
    fun t ↦ hU t (Finset.mem_univ _), fun e heF ↦ he.2 e heF (Finset.subset_univ _)⟩

end MathlibExt.Combinatorics.UniversalCycles

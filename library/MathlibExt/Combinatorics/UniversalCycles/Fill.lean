/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Capacity

/-!
# Completing a prescribed labeling without repeating a window

Two windows completed at the same insertion need separate treatment from a new window and
an old one. The former share the inserted position and lie in its neighborhood, where the
labels are injective. For the latter the top-level incidence budget excludes equality.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

variable {I P : Type*} [DecidableEq P]

private abbrev filled {n : ℕ} (X : I → Finset P) (D : Finset P) (f : P → Fin n) (i : I) :=
  (X i ∩ D).image f

private structure Valid [Fintype I] {n : ℕ} (X : I → Finset P) (N : P → Finset P) (D : Finset P)
    (f : P → Fin n) (r B q : ℕ) : Prop where
  localInj : ∀ t, Set.InjOn f ↑(N t ∩ D)
  unique : ∀ i j, X i ⊆ D → X j ⊆ D → filled X D f i = filled X D f j → i = j
  budget : ∀ s : Finset (Fin n), s.card ≤ r →
    (Finset.univ.filter fun i ↦ s ⊆ filled X D f i).card ≤ 2 * B * q ^ (r - s.card)

private theorem filled_insert {n : ℕ} (X : I → Finset P) (D : Finset P) (f : P → Fin n)
    (y : P) (hy : y ∉ D) (x : Fin n) (i : I) :
    filled X (insert y D) (Function.update f y x) i =
      if y ∈ X i then insert x (filled X D f i) else filled X D f i := by
  have hold : (X i ∩ D).image (Function.update f y x) = filled X D f i := by
    apply Finset.image_congr
    intro a ha
    exact Function.update_of_ne (fun h : a = y ↦ hy (h ▸ (Finset.mem_inter.mp ha).2)) _ _
  by_cases hi : y ∈ X i
  · have he : X i ∩ insert y D = insert y (X i ∩ D) := by ext; grind
    simp only [filled, he, Finset.image_insert, Function.update_self, hi, ↓reduceIte]
    rw [hold]
  · have he : X i ∩ insert y D = X i ∩ D := by ext; grind
    simpa only [filled, he, hi, ↓reduceIte] using hold

private theorem fill_step_in [Fintype I] {n r B q d m : ℕ} (X : I → Finset P) (N : P → Finset P)
    (hX : Function.Injective X) (hsize : ∀ i, (X i).card = r + 1)
    (hdeg : ∀ y, (Finset.univ.filter fun i ↦ y ∈ X i).card ≤ m)
    (hnear : ∀ i t, t ∈ X i → X i ⊆ N t) (hsym : ∀ t y, y ∈ N t → t ∈ N y)
    (hN : ∀ y, (N y).card ≤ d) (hm : r + 1 ≤ m) (hB : m ≤ B) (hq : 0 < q)
    (pool : Finset (Fin n))
    (hroom : d * d + (m * 2 ^ r) * (2 * (r + 1) * q + 2 * B * (r + 1)) < pool.card)
    (D : Finset P) (f : P → Fin n) (y : P) (hy : y ∉ D) (hv : Valid X N D f r B q) :
    ∃ g : P → Fin n, (∀ t ∈ D, g t = f t) ∧ g y ∈ pool ∧ Valid X N (insert y D) g r B q := by
  classical
  let R := Finset.univ.filter fun i ↦ y ∈ X i
  let F := (((N y).biUnion N) ∩ D).image f
  have hF : F.card ≤ d * d := calc
    F.card ≤ (((N y).biUnion N) ∩ D).card := Finset.card_image_le
    _ ≤ ((N y).biUnion N).card := Finset.card_le_card Finset.inter_subset_left
    _ ≤ ∑ t ∈ N y, (N t).card := Finset.card_biUnion_le
    _ ≤ (N y).card * d := by simpa using Finset.sum_le_sum (fun t (_ : t ∈ N y) ↦ hN t)
    _ ≤ _ := Nat.mul_le_mul_right _ (hN y)
  have hW (i : I) : (filled X D f i).card ≤ r + 1 :=
    Finset.card_image_le.trans ((Finset.card_le_card Finset.inter_subset_left).trans (hsize i).le)
  have hsmall (i : I) (hi : i ∈ R) : (filled X D f i).card ≤ r := by
    have hsub : X i ∩ D ⊆ (X i).erase y := fun t ht ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hy (h ▸ (Finset.mem_inter.mp ht).2), (Finset.mem_inter.mp ht).1⟩
    exact Finset.card_image_le.trans ((Finset.card_le_card hsub).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2, hsize]; omega))
  let bad := F ∪ (Finset.univ \ pool)
  have hbad := Finset.card_union_le F (Finset.univ \ pool)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hbad
  have hpool : pool.card ≤ n := by simpa using Finset.card_le_univ pool
  obtain ⟨x, hnot, htop, hbudget⟩ := bounded_degree_letter hm hB hq
    (filled X D f) R bad hW (hdeg y) hsmall hv.budget (by dsimp only [bad]; omega)
  have hx : x ∉ F := fun h ↦ hnot (Finset.mem_union_left _ h)
  have hxp : x ∈ pool := by
    by_contra h
    exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
  let g := Function.update f y x
  have same (t : P) (ht : t ∈ D) : g t = f t :=
    Function.update_of_ne (fun h : t = y ↦ hy (h ▸ ht)) _ _
  have gy : g y = x := Function.update_self ..
  have fresh (t a : P) (hyt : y ∈ N t) (hat : a ∈ N t) (ha : a ∈ D) : f a ≠ x := by
    intro he
    apply hx
    exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨t, hsym _ _ hyt, hat⟩, ha⟩, he⟩
  have loc (t : P) : Set.InjOn g ↑(N t ∩ insert y D) := by
    intro a ha b hb he
    obtain ⟨haN, haD⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbN, hbD⟩ := Finset.mem_inter.mp hb
    by_cases hay : a = y
    · subst a
      by_cases hby : b = y
      · exact hby.symm
      have hbd := (Finset.mem_insert.mp hbD).resolve_left hby
      exact False.elim (fresh t b haN hbN hbd ((same b hbd).symm.trans (he.symm.trans gy)))
    · have had := (Finset.mem_insert.mp haD).resolve_left hay
      by_cases hby : b = y
      · subst b
        exact False.elim (fresh t a hbN haN had ((same a had).symm.trans (he.trans gy)))
      · have hbd := (Finset.mem_insert.mp hbD).resolve_left hby
        exact hv.localInj t (Finset.mem_inter.mpr ⟨haN, had⟩) (Finset.mem_inter.mpr ⟨hbN, hbd⟩)
          ((same a had).symm.trans (he.trans (same b hbd)))
  have upd (i : I) : filled X (insert y D) g i =
      if i ∈ R then insert x (filled X D f i) else filled X D f i := by
    simpa [R] using filled_insert X D f y hy x i
  refine ⟨g, same, gy ▸ hxp, loc, ?_, ?_⟩
  · intro i j hi hj he
    have old (l : I) (hs : X l ⊆ insert y D) (hl : l ∉ R) : X l ⊆ D := by
      intro a ha
      exact (Finset.mem_insert.mp (hs ha)).resolve_left fun h ↦ hl
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ ha⟩)
    have mixed (a b : I) (ha : X a ⊆ insert y D) (har : a ∈ R) (hbr : b ∉ R) :
        filled X (insert y D) g a ≠ filled X (insert y D) g b := by
      have hay := (Finset.mem_filter.mp har).2
      have heq : X a ∩ D = (X a).erase y := by ext; grind
      have hinj : Set.InjOn f ↑(X a ∩ D) := (hv.localInj y).mono fun v hv' ↦
        Finset.mem_inter.mpr ⟨hnear a y hay (Finset.mem_inter.mp hv').1,
          (Finset.mem_inter.mp hv').2⟩
      have hc : (filled X D f a).card = r := by
        rw [filled, Finset.card_image_of_injOn hinj, heq, Finset.card_erase_of_mem hay, hsize]
        omega
      intro he'
      simp only [upd, har, hbr, ↓reduceIte] at he'
      exact htop a har hc b he'.le
    by_cases hir : i ∈ R <;> by_cases hjr : j ∈ R
    · have hsub (l : I) (hl : X l ⊆ insert y D) (hlr : l ∈ R) : X l ⊆ N y ∩ insert y D :=
        Finset.subset_inter (hnear l y (Finset.mem_filter.mp hlr).2) hl
      apply hX
      apply Finset.image_injOn_powerset_of_injOn (loc y)
        (Finset.mem_powerset.mpr (hsub i hi hir)) (Finset.mem_powerset.mpr (hsub j hj hjr))
      simpa only [filled, Finset.inter_eq_left.mpr hi, Finset.inter_eq_left.mpr hj] using he
    · exact False.elim (mixed i j hi hir hjr he)
    · exact False.elim (mixed j i hj hjr hir he.symm)
    · apply hv.unique i j (old i hi hir) (old j hj hjr)
      simpa only [upd, hir, hjr, ↓reduceIte] using he
  · intro s hs
    simpa only [upd] using hbudget s hs

/-- **Completing a prescribed labeling of regular-size windows.** Let $X_i$ be distinct sets of
$r+1$ positions in a finite set $P$, each position belonging to at most $r+1$ windows. For
each $t\in P$ let $N(t)$ contain all windows through $t$, with $|N(t)|\le d$ and symmetric
neighborhood membership. A labeling on $D\subseteq P$ uses $n$ letters, is injective on
each $D\cap N(t)$, and distinguishes the sets of letters of windows already inside $D$.
Assume that for each set $S$ of at most $r$ letters, at most $2Bq^{r-|S|}$ windows already
contain $S$ among their filled entries. If $B\ge r+1$, $q>0$, and
$d^2+(r+1)2^r(2(r+1)q+2B(r+1))<n$, the labeling extends to all positions, preserving
neighborhood injectivity and every incidence bound and distinguishing all window sets.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: sparse spanning walks;
completion criterion)][glockJoosKuhnOsthus2020]. -/
public theorem exists_window_completion [Fintype I] [Finite P] {n r B q d : ℕ}
    (X : I → Finset P) (N : P → Finset P) (hX : Function.Injective X)
    (hsize : ∀ i, (X i).card = r + 1)
    (hdeg : ∀ y, (Finset.univ.filter fun i ↦ y ∈ X i).card ≤ r + 1)
    (hnear : ∀ i t, t ∈ X i → X i ⊆ N t) (hsym : ∀ t y, y ∈ N t → t ∈ N y)
    (hN : ∀ y, (N y).card ≤ d) (hB : r + 1 ≤ B) (hq : 0 < q)
    (hroom : d * d + ((r + 1) * 2 ^ r) * (2 * (r + 1) * q + 2 * B * (r + 1)) < n)
    (D : Finset P) (f : P → Fin n) (hloc : ∀ t, Set.InjOn f ↑(N t ∩ D))
    (huniq : ∀ i j, X i ⊆ D → X j ⊆ D → (X i).image f = (X j).image f → i = j)
    (hinit : ∀ s : Finset (Fin n), s.card ≤ r →
      (Finset.univ.filter fun i ↦ s ⊆ (X i ∩ D).image f).card ≤ 2 * B * q ^ (r - s.card)) :
    ∃ g : P → Fin n, (∀ t ∈ D, g t = f t) ∧ (∀ t, Set.InjOn g ↑(N t)) ∧
      Function.Injective (fun i ↦ (X i).image g) ∧ ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun i ↦ s ⊆ (X i).image g).card ≤ 2 * B * q ^ (r - s.card) := by
  classical
  let inst : Fintype P := Fintype.ofFinite P
  have v : Valid X N D f r B q := ⟨hloc, fun i j hi hj he ↦ huniq i j hi hj (by
    simpa only [filled, Finset.inter_eq_left.mpr hi, Finset.inter_eq_left.mpr hj] using he), hinit⟩
  have fill (T : Finset P) : ∃ g, (∀ t ∈ D, g t = f t) ∧ Valid X N (D ∪ T) g r B q := by
    induction T using Finset.induction_on with
    | empty => exact ⟨f, fun _ _ ↦ rfl, by simpa using v⟩
    | insert y T _ ih =>
      obtain ⟨g, hg, hv⟩ := ih
      rw [Finset.union_insert]
      by_cases hy : y ∈ D ∪ T
      · exact ⟨g, hg, by rwa [Finset.insert_eq_of_mem hy]⟩
      · obtain ⟨g', hg', _, hv'⟩ := fill_step_in X N hX hsize hdeg hnear hsym hN le_rfl hB hq
          Finset.univ (by simpa using hroom)
          (D ∪ T) g y hy hv
        exact ⟨g', fun t ht ↦ (hg' t (Finset.mem_union_left _ ht)).trans (hg t ht), hv'⟩
  obtain ⟨g, hg, hfull⟩ := fill Finset.univ
  rw [Finset.union_eq_right.mpr (Finset.subset_univ D)] at hfull
  refine ⟨g, hg, fun t ↦ by simpa using hfull.localInj t, ?_, ?_⟩
  · intro i j h
    apply hfull.unique i j (Finset.subset_univ _) (Finset.subset_univ _)
    simpa only [filled, Finset.inter_univ] using h
  · intro s hs
    simpa only [filled, Finset.inter_univ] using hfull.budget s hs

/-- **Completion of bounded-degree window templates.** Let $q>0$ and $r+1\le m\le B$. Distinct
windows have $r+1$ positions; each position is in at most $m$ windows. Its symmetric neighborhood
has size at most $d$ and contains each incident window. On fixed positions $D$ the labeling is
injective in each neighborhood and distinguishes the wholly fixed windows. For each $|s|\le r$,
at most $2Bq^{r-|s|}$ windows have fixed trace image containing $s$. For every family of at most
$m$ sets of size $r$, require strictly more than $d^2+m2^r(2(r+1)q+2B(r+1))$ letters in $U$ whose
insertion in every set gives an edge of $G$. Then a completion agrees on $D$ and uses only $U$
off $D$. It is injective in every neighborhood, gives distinct window images, puts every
not-wholly-fixed window into $G$, and retains all the incidence bounds on the completed images.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted embeddings; simultaneous bounded-degree window placement)][glockKuhnLoOsthus2023]. -/
public theorem bounded_template_completion [Fintype I] [Finite P] {n r B q d m : ℕ}
    (X : I → Finset P) (N : P → Finset P) (hX : Function.Injective X)
    (hsize : ∀ i, (X i).card = r + 1)
    (hdeg : ∀ y, (Finset.univ.filter fun i ↦ y ∈ X i).card ≤ m)
    (hnear : ∀ i t, t ∈ X i → X i ⊆ N t) (hsym : ∀ t y, y ∈ N t → t ∈ N y)
    (hN : ∀ y, (N y).card ≤ d) (hm : r + 1 ≤ m) (hB : m ≤ B) (hq : 0 < q)
    (U : Finset (Fin n)) (G : Finset (Finset (Fin n)))
    (hroom : ∀ T : Finset (Finset (Fin n)), T.card ≤ m → (∀ s ∈ T, s.card = r) →
      d * d + (m * 2 ^ r) * (2 * (r + 1) * q + 2 * B * (r + 1)) <
        (U.filter fun x ↦ ∀ s ∈ T, insert x s ∈ G).card)
    (D : Finset P) (f : P → Fin n) (hloc : ∀ t, Set.InjOn f ↑(N t ∩ D))
    (huniq : ∀ i j, X i ⊆ D → X j ⊆ D → (X i).image f = (X j).image f → i = j)
    (hinit : ∀ s : Finset (Fin n), s.card ≤ r →
      (Finset.univ.filter fun i ↦ s ⊆ (X i ∩ D).image f).card ≤ 2 * B * q ^ (r - s.card)) :
    ∃ g : P → Fin n, (∀ t ∈ D, g t = f t) ∧ (∀ t ∉ D, g t ∈ U) ∧
      (∀ i, ¬X i ⊆ D → (X i).image g ∈ G) ∧ (∀ t, Set.InjOn g ↑(N t)) ∧
      Function.Injective (fun i ↦ (X i).image g) ∧ ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun i ↦ s ⊆ (X i).image g).card ≤ 2 * B * q ^ (r - s.card) := by
  classical
  let inst : Fintype P := Fintype.ofFinite P
  have v : Valid X N D f r B q := ⟨hloc, fun i j hi hj h ↦ huniq i j hi hj (by
    simpa only [filled, Finset.inter_eq_left.mpr hi, Finset.inter_eq_left.mpr hj] using h), hinit⟩
  have go (S : Finset P) : ∃ g, (∀ t ∈ D, g t = f t) ∧ (∀ t ∈ S, t ∉ D → g t ∈ U) ∧
      (∀ i, X i ⊆ D ∪ S → ¬X i ⊆ D → (X i).image g ∈ G) ∧ Valid X N (D ∪ S) g r B q := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨f, fun _ _ ↦ rfl, by simp, ?_, by simpa using v⟩
      intro i h₁ h₂
      exact False.elim (h₂ (by simpa using h₁))
    | insert y S _ ih =>
      obtain ⟨g, agree, newU, oldG, hv⟩ := ih
      rw [Finset.union_insert]
      let D' := D ∪ S
      by_cases hy : y ∈ D'
      · rw [show insert y (D ∪ S) = D ∪ S from Finset.insert_eq_of_mem hy]
        refine ⟨g, agree, ?_, oldG, hv⟩
        intro t ht hD
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact newU _ ((Finset.mem_union.mp hy).resolve_left hD) hD
        · exact newU _ ht hD
      · let R := Finset.univ.filter fun i ↦ y ∈ X i
        let ready := R.filter fun i ↦ X i ⊆ insert y D'
        let T := ready.image (filled X D' g)
        let pool := U.filter fun x ↦ ∀ s ∈ T, insert x s ∈ G
        have hT : T.card ≤ m := Finset.card_image_le.trans
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans (hdeg y))
        have hcard (s : Finset (Fin n)) (hs : s ∈ T) : s.card = r := by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hiR, hsub⟩ := Finset.mem_filter.mp hi
          have hay := (Finset.mem_filter.mp hiR).2
          have heq : X i ∩ D' = (X i).erase y := by ext; grind
          have hinj : Set.InjOn g ↑(X i ∩ D') := (hv.localInj y).mono fun t ht ↦
            Finset.mem_inter.mpr ⟨hnear i y hay (Finset.mem_inter.mp ht).1,
              (Finset.mem_inter.mp ht).2⟩
          rw [filled, Finset.card_image_of_injOn hinj, heq, Finset.card_erase_of_mem hay, hsize]
          omega
        obtain ⟨g', keep, hpool, hv'⟩ := fill_step_in X N hX hsize hdeg hnear hsym hN hm hB hq pool
          (hroom T hT hcard) D' g y hy hv
        refine ⟨g', fun t ht ↦ (keep t (Finset.mem_union_left _ ht)).trans (agree t ht),
          ?_, ?_, hv'⟩
        · intro t ht hD
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact (Finset.mem_filter.mp hpool).1
          · exact keep t (Finset.mem_union_right _ ht) ▸ newU t ht hD
        · intro i hi hnot
          by_cases hit : y ∈ X i
          · have hready : i ∈ ready := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩, hi⟩
            have heq : X i = insert y (X i ∩ D') := by ext; grind
            have hfill : (X i ∩ D').image g' = filled X D' g i := Finset.image_congr
              (fun t ht ↦ keep t (Finset.mem_inter.mp ht).2)
            have hnew : (X i).image g' = insert (g' y) (filled X D' g i) := calc
              _ = (insert y (X i ∩ D')).image g' := congrArg _ heq
              _ = _ := by rw [Finset.image_insert, hfill]
            exact hnew ▸ (Finset.mem_filter.mp hpool).2 _ (Finset.mem_image_of_mem _ hready)
          · have hsub : X i ⊆ D' := fun t ht ↦ (Finset.mem_insert.mp (hi ht)).resolve_left
              (fun h ↦ hit (h ▸ ht))
            exact Finset.image_congr (fun t ht ↦ keep t (hsub ht)) ▸ oldG i hsub hnot
  obtain ⟨g, h1, h2, h3, h4⟩ := go Finset.univ
  rw [Finset.union_eq_right.mpr (Finset.subset_univ D)] at h3 h4
  refine ⟨g, h1, fun t ↦ h2 t (Finset.mem_univ _), fun i ↦ h3 i (Finset.subset_univ _),
    fun t ↦ by simpa using h4.localInj t, ?_, ?_⟩
  · intro i j h
    exact h4.unique i j (Finset.subset_univ _) (Finset.subset_univ _) (by simpa [filled] using h)
  · intro s hs
    simpa only [filled, Finset.inter_univ] using h4.budget s hs

/-- **Simultaneous load-controlled extension in a reserve.** Let $X_i$ be distinct sets of
$r+1$ positions, with each position in at most $r+1$ of them. For each position $t$ let a
symmetric neighborhood $N(t)$ of size at most $d$ contain every window through $t$. A root
labeling on $D$ is injective on $N(t)\cap D$, distinguishes all fully prescribed windows,
and uses each set $S$ of at most $r$ labels in at most $2Bq^{r-|S|}$ windows so far.
Assume $B\ge r+1$ and $q>0$. For every family of at most $r+1$ sets of $r$ letters, suppose
more than $d^2+(r+1)2^r(2(r+1)q+2B(r+1))$ letters in a reserve $U$ extend them all to
edges of a host $G$. Then the labeling extends, using $U$ off the roots, with every newly
completed window in $G$, preserving the incidence bounds and neighborhood injectivity, and
with all window sets distinct.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted embeddings; simultaneous budgeted extension)][glockKuhnLoOsthus2023]. -/
public theorem simultaneous_reserve_completion [Fintype I] [Finite P] {n r B q d : ℕ}
    (X : I → Finset P) (N : P → Finset P) (hX : Function.Injective X)
    (hsize : ∀ i, (X i).card = r + 1)
    (hdeg : ∀ y, (Finset.univ.filter fun i ↦ y ∈ X i).card ≤ r + 1)
    (hnear : ∀ i t, t ∈ X i → X i ⊆ N t) (hsym : ∀ t y, y ∈ N t → t ∈ N y)
    (hN : ∀ y, (N y).card ≤ d) (hB : r + 1 ≤ B) (hq : 0 < q)
    (U : Finset (Fin n)) (G : Finset (Finset (Fin n)))
    (hroom : ∀ T : Finset (Finset (Fin n)), T.card ≤ r + 1 → (∀ s ∈ T, s.card = r) →
      d * d + ((r + 1) * 2 ^ r) * (2 * (r + 1) * q + 2 * B * (r + 1)) <
        (U.filter fun x ↦ ∀ s ∈ T, insert x s ∈ G).card)
    (D : Finset P) (f : P → Fin n) (hloc : ∀ t, Set.InjOn f ↑(N t ∩ D))
    (huniq : ∀ i j, X i ⊆ D → X j ⊆ D → (X i).image f = (X j).image f → i = j)
    (hinit : ∀ s : Finset (Fin n), s.card ≤ r →
      (Finset.univ.filter fun i ↦ s ⊆ (X i ∩ D).image f).card ≤ 2 * B * q ^ (r - s.card)) :
    ∃ g : P → Fin n, (∀ t ∈ D, g t = f t) ∧ (∀ t ∉ D, g t ∈ U) ∧
      (∀ i, ¬X i ⊆ D → (X i).image g ∈ G) ∧ (∀ t, Set.InjOn g ↑(N t)) ∧
      Function.Injective (fun i ↦ (X i).image g) ∧ ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun i ↦ s ⊆ (X i).image g).card ≤ 2 * B * q ^ (r - s.card) :=
  bounded_template_completion X N hX hsize hdeg hnear hsym hN le_rfl hB hq U G hroom D f hloc
    huniq hinit

end MathlibExt.Combinatorics.UniversalCycles

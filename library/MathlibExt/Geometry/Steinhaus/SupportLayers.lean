/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.PlaneExtension

/-!
# Building the transversal by support size

For each finite support, enumerate the pairs of parameters over its countable
field. Each finite stage for that support makes only finitely many choices.
Take the increasing union, then combine the constructions for supports of
the same size. Different supports of the same size are incomparable, so
their new points cannot interfere. A second increasing union covers all sizes.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ

variable {S : Set ℂ} {s : Finset ℂ}

private theorem stages (P Q : ℕ → Set ℂ → Prop) (h0 : P 0 S)
    (hs : ∀ n T, P n T → ∃ U, T ⊆ U ∧ P (n + 1) U ∧ Q n U) :
    ∃ f : ℕ → Set ℂ, f 0 = S ∧ Monotone f ∧ (∀ n, P n (f n)) ∧ ∀ n, Q n (f (n + 1)) := by
  let step (n : ℕ) (T : {T // P n T}) : {U // P (n + 1) U} :=
    ⟨(hs n T T.property).choose, (hs n T T.property).choose_spec.2.1⟩
  let f : ∀ n, {T // P n T} := Nat.rec (motive := fun n => {T // P n T}) ⟨S, h0⟩ step
  refine ⟨fun n => (f n).val, rfl, monotone_nat_of_le_succ ?_, fun n => (f n).property, ?_⟩
  · exact fun n => (hs n (f n).val (f n).property).choose_spec.1
  · exact fun n => (hs n (f n).val (f n).property).choose_spec.2.2

private theorem separated_union {f : ℕ → Set ℂ} (hm : Monotone f) (h : ∀ n, Separated (f n)) :
    Separated (⋃ n, f n) := by
  intro x hx y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  exact h (max i j) x (hm (le_max_left _ _) hi) y (hm (le_max_right _ _) hj)

private def Partial (S : Set ℂ) (s : Finset ℂ) (T : Set ℂ) : Prop :=
  Separated T ∧ Prepared T s ∧ (∀ y ∈ T, y ∈ S ∨ support y = s) ∧
    {y ∈ T | support y = s}.Finite

private theorem partial_step (hsize : ∀ y ∈ S, (support y).card < s.card)
    {T : Set ℂ} (h : Partial S s T) (v u : ℂ) :
    ∃ U, T ⊆ U ∧ Partial S s U ∧
      (u * cj u = 1 → planeSupport v u = s → ∃ x ∈ U, x ∈ lattice v u) := by
  by_cases he : u * cj u = 1 ∧ planeSupport v u = s ∧ ∀ x ∈ T, x ∉ lattice v u
  · obtain ⟨hs, hp, ht, hf⟩ := h
    have hle (y : ℂ) (hy : y ∈ T) : (support y).card ≤ s.card := by
      rcases ht _ hy with hy' | hy'
      · exact (hsize _ hy').le
      · exact le_of_eq (congrArg Finset.card hy')
    obtain ⟨x, hx, heq, hs', hp'⟩ := extend_plane hs hp hle hf he.1 he.2.1 he.2.2
    refine ⟨insert x T, Set.subset_insert _ _, ⟨hs', hp', ?_, ?_⟩, fun _ _ => ⟨x, Or.inl rfl, hx⟩⟩
    · rintro y (rfl | hy)
      · exact Or.inr heq
      · exact ht y hy
    · refine (hf.insert x).subset ?_
      rintro y ⟨hy | hy, he⟩
      · exact Or.inl hy
      · exact Or.inr ⟨hy, he⟩
  refine ⟨T, Set.Subset.rfl, h, fun hu hv => ?_⟩
  by_contra hn
  exact he ⟨hu, hv, fun x hx hl => hn ⟨x, hx, hl⟩⟩

private theorem one_support (hS : Separated S) (hsize : ∀ y ∈ S, (support y).card < s.card) :
    ∃ T, S ⊆ T ∧ Separated T ∧ (∀ y ∈ T, y ∈ S ∨ support y = s) ∧
      ∀ v u : ℂ, u * cj u = 1 → planeSupport v u = s → ∃ x ∈ T, x ∈ lattice v u := by
  have := countable_supportField s
  obtain ⟨g, hg⟩ := exists_surjective_nat (supportField ↑s × supportField ↑s)
  let Q (n : ℕ) (T : Set ℂ) := ∀ v u : ℂ, (g n).1.val = v → (g n).2.val = u →
    u * cj u = 1 → planeSupport v u = s → ∃ x ∈ T, x ∈ lattice v u
  have h0 : Partial S s S := by
    refine ⟨hS, prepared_of_smaller hsize, fun _ hy => Or.inl hy, ?_⟩
    refine Set.finite_empty.subset ?_
    rintro y ⟨hy, he⟩
    exact ((hsize y hy).ne (congrArg Finset.card he)).elim
  have hstep (n : ℕ) (T : Set ℂ) (hT : Partial S s T) :
      ∃ U, T ⊆ U ∧ Partial S s U ∧ Q n U := by
    obtain ⟨U, hsub, hp, hh⟩ := partial_step hsize hT (g n).1 (g n).2
    exact ⟨U, hsub, hp, by rintro v u rfl rfl; exact hh⟩
  obtain ⟨f, hf0, hm, hp, hq⟩ := stages (fun _ => Partial S s) Q h0 hstep
  refine ⟨⋃ n, f n, hf0 ▸ Set.subset_iUnion f 0, separated_union hm (fun n => (hp n).1),
    ?_, ?_⟩
  · intro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    exact (hp n).2.2.1 y hn
  · intro v u hu hs
    have hv : v ∈ supportField ↑s := mem_finsetField.mpr (hs ▸ Finset.subset_union_left)
    have hu' : u ∈ supportField ↑s := mem_finsetField.mpr (hs ▸ Finset.subset_union_right)
    obtain ⟨n, hn⟩ := hg (⟨v, hv⟩, ⟨u, hu'⟩)
    obtain ⟨x, hx, hl⟩ := hq n v u (by rw [hn]) (by rw [hn]) hu hs
    exact ⟨x, Set.mem_iUnion.mpr ⟨n + 1, hx⟩, hl⟩

private theorem one_size (n : ℕ) (hS : Separated S) (hsize : ∀ y ∈ S, (support y).card < n) :
    ∃ T, S ⊆ T ∧ (Separated T ∧ ∀ y ∈ T, (support y).card < n + 1) ∧
      ∀ v u : ℂ, u * cj u = 1 → (planeSupport v u).card = n → ∃ x ∈ T, x ∈ lattice v u := by
  let I := {s : Finset ℂ // s.card = n}
  choose f hf hsep hnew hhit using fun i : I => one_support (s := i.val) hS
    (by rw [i.property]; exact hsize)
  let T := {x | x ∈ S ∨ ∃ i : I, x ∈ f i ∧ support x = i.val}
  have hsub (i : I) : f i ⊆ T := by
    intro x hx
    exact (hnew i x hx).imp_right fun hs => ⟨i, hx, hs⟩
  refine ⟨T, fun _ hx => Or.inl hx, ⟨?_, ?_⟩, ?_⟩
  · rintro x (hx | ⟨i, hx, hix⟩) y (hy | ⟨j, hy, hjy⟩) k hk
    · exact hS x hx y hy k hk
    · exact hsep j x (hf j hx) y hy k hk
    · exact hsep i x hx y (hf i hy) k hk
    have hc := comparable_supports (x := x) (y := y) (hk.symm ▸ intCast_mem rationalGrid k)
    rw [hix, hjy] at hc
    have he : i = j := by
      apply Subtype.ext
      rcases hc with h | h
      · exact Finset.eq_of_subset_of_card_le h (by rw [i.property, j.property])
      · exact (Finset.eq_of_subset_of_card_le h (by rw [i.property, j.property])).symm
    subst j
    exact hsep i x hx y hy k hk
  · rintro y (hy | ⟨i, _, hi⟩)
    · exact Nat.lt_succ_of_lt (hsize y hy)
    · rw [hi, i.property]
      exact Nat.lt_succ_self _
  · intro v u hu hs
    let i : I := ⟨planeSupport v u, hs⟩
    obtain ⟨x, hx, hl⟩ := hhit i v u hu rfl
    exact ⟨x, hsub i hx, hl⟩

/-- There is a separated set of complex points meeting every translated
integer grid with direction of squared length one. -/
public theorem separated_transversal :
    ∃ S, Separated S ∧ ∀ v u : ℂ, u * cj u = 1 → ∃ x ∈ S, x ∈ lattice v u := by
  let P (n : ℕ) (S : Set ℂ) := Separated S ∧ ∀ y ∈ S, (support y).card < n
  let Q (n : ℕ) (S : Set ℂ) :=
    ∀ v u : ℂ, u * cj u = 1 → (planeSupport v u).card = n → ∃ x ∈ S, x ∈ lattice v u
  obtain ⟨f, _, hm, hp, hq⟩ := stages P Q (S := ∅) (by simp [P, Separated])
    (fun n _ h => one_size n h.1 h.2)
  refine ⟨⋃ n, f n, separated_union hm (fun n => (hp n).1), fun v u hu => ?_⟩
  obtain ⟨x, hx, hl⟩ := hq (planeSupport v u).card v u hu rfl
  exact ⟨x, Set.mem_iUnion.mpr ⟨_, hx⟩, hl⟩

end MathlibExt.Geometry.Steinhaus

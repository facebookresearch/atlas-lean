/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MatroidCongestionGame

/-!
# Exponentially long best-response sequences beyond matroids

Theorem 3.1 of Ackermann, Röglin and Vöcking, the converse of
`MathlibExt.GameTheory.PotentialGame.CongestionGame.IsMatroidGame.bestResponse_convergence`:
every nonempty strategy space that is an anti-chain but not the set of bases of a matroid gives
games with exponentially long sequences of best-response moves.

## Main results

* `WantedExt.GameTheory.MatroidCongestionGameWanted.exists_exponential_bestResponse_sequence`:
  there is a constant `C` such that for every nonempty anti-chain `F` of subsets of a finite set
  `R` that is not the set of bases of a matroid and every `n ≥ 1`, there is a congestion game
  with `4n` players, each with the strategy space `F` carried into the resources by an injection
  of `R`, at most `C n |R|` resources and nondecreasing natural-number delays, that has a sequence
  of `2ⁿ` best-response moves. The proof takes `C = 5`.

## Implementation notes

* The theorem keeps the full name of the wanted statement it proves, in the namespace
  `WantedExt.GameTheory.MatroidCongestionGameWanted`.
* Ackermann, Röglin and Vöcking call a family `Σ` of subsets of a finite set `R` a non-matroid
  set system when `(R, {X ⊆ S | S ∈ Σ})` is not a matroid, that is, for an anti-chain `Σ`, when
  `Σ` is not the set of bases of a matroid (Lemma 3.4), and an anti-chain when no member of `Σ`
  is a proper subset of another (§3). The statement takes the second form of non-matroid, for
  matroids on `R` with any ground set.
* The statement asks for a nonempty family `F`. The empty family is an anti-chain and is the set
  of bases of no matroid, since every matroid has a base; but with it no player has a strategy,
  no strategy profile exists, and the conclusion fails. In Ackermann, Röglin and Vöcking's
  setting every player plays a strategy in each state (§1.1), and Proposition 3.5, which their
  proof of Lemma 3.4 uses, is stated for a nonempty collection.
* Their delays are natural numbers (§1.1); the statement asks for natural-number delays that are
  nondecreasing in the load. Their `O(n · |R|)` resources are read as at most `C n |R|` for a
  constant `C` that does not depend on `Σ` or `n`. They state Theorem 3.1 for every `n ∈ ℕ`; the
  statement takes `n ≥ 1`, since for `n = 0` there are no players and no move.
* A strategy space isomorphic to `Σ` is the image of `Σ` under an injection of `R` into the
  resources of the game.

## Proof

The proof follows Ackermann, Röglin and Vöcking's in outline: it finds three elements at which `F`
fails the exchange property of matroid bases (Lemma 3.4), then chains gadgets level by level so
that they count in binary (§3.2). The first step follows their proof of Lemma 3.4; the gadgets
are simpler than theirs, and derived here.

* If `F` had the exchange property, `Matroid.ofIsBaseOfFinite` would make it the set of bases of
  a matroid: this is the direction of Proposition 3.5 that the proof of Lemma 3.4 uses. So there
  are `X, Y ∈ F` and `x ∈ X \ Y` with `(X \ {x}) ∪ {y} ∉ F` for every `y ∈ Y \ X`. Let `T₀` be a
  member of `F` inside `(X \ {x}) ∪ Y` with the fewest elements outside `X`; it has at least one,
  as `F` is an anti-chain. If it has exactly one, `y`, take `a = y`, `b = x`, an element `c` of
  `X \ {x}` that `T₀` misses, `A = T₀` and `B = X`. If it has at least two, take `a = x`, two of
  them for `b` and `c`, `A = X` and `B = T₀`. Let `Z` be the set of the elements of `A ∪ B` other
  than `a`, `b` and `c`: `X \ {x, c}` in the first case, `(X ∪ T₀) \ {x, b, c}` in the second. Then
  `a ∈ A ⊆ Z ∪ {a}`, `b, c ∈ B ⊆ Z ∪ {b, c}`, and every member of `F` contains `a`, or contains
  `b` and `c`, or has an element outside `A ∪ B`: by the anti-chain property in the first case,
  and by the choice of `T₀` in the second.
* Every player has a private copy of `R`, with delay `0` on `Z` and, except where said below,
  `6 · 4ⁿ` elsewhere. Every strategy then costs at least as much as `A`, or as `B`, or `6 · 4ⁿ`,
  so a switch between `A` and `B` that lowers a player's cost to at most `6 · 4ⁿ` is a
  best-response move. The shared resources are `0, …, n`, the resource `m` having delay
  `min(k, 3) · 4ᵐ` at load `k`. On level `ℓ < n`, player `4ℓ` puts `a` on the shared resource
  `ℓ + 1` and `b` on `ℓ`, its private `c` having delay `4 ^ (ℓ + 1)`, and player `4ℓ + 1` puts `b`
  on `ℓ + 1` and `c` on `ℓ`, its private `a` having delay `3 · 4 ^ (ℓ + 1)`. The players `4ℓ + 2`
  and `4ℓ + 3` never move.
* A level is at rest when its first player plays `B` and its second `A`. If the levels below `ℓ`
  are at rest, level `ℓ` goes from rest to `(A, B)` when no player of level `ℓ + 1` uses the
  resource `ℓ + 1`, and back when one does: one of its players moves, level `ℓ - 1` goes from rest
  to `(A, B)`, the other player moves, and level `ℓ - 1` returns to rest. As the delays grow by a
  factor `4` from level to level, each of these moves is decided by the load of the resource
  `ℓ + 1`. Level `ℓ` thus flips in `2 ^ (ℓ + 2) - 2 ≥ 2 ^ (ℓ + 1)` moves. No player uses the
  resource `n` from above, so level `n - 1`, started from the profile with every level at rest,
  flips in at least `2ⁿ` moves.
* Ackermann, Röglin and Vöcking's gadget has six resources and four players, all of which move,
  and they suggest starting the top gadget with one more player, `4n + 1` players in all. Here
  two players of each level move, and no further player starts the top level.
* The resources are the `4n` copies of `R` and the `n + 1` shared ones, `4n|R| + n + 1 ≤ 5n|R|`
  in all, as `n ≥ 1` and `|R| ≥ 2`; so `C = 5`.

## References

* [H. Ackermann, H. Röglin and B. Vöcking, *On the impact of combinatorial structure on
  congestion games* (numbering of the authors' version of 18 December 2007: §1.1, §3,
  Theorem 3.1, Lemma 3.4 and its proof, Proposition 3.5 and §3.2)][ackermann2008congestion]
-/

namespace WantedExt.GameTheory.MatroidCongestionGameWanted

open MathlibExt.GameTheory.PotentialGame

/-! ### A pattern in every non-matroid anti-chain -/

/- A nonempty family that is not the set of bases of a matroid violates the base exchange
property. -/
private theorem exists_not_exchange {R : Type} [Finite R] [DecidableEq R]
    (F : Finset (Finset R)) (hne : F.Nonempty)
    (hnm : ¬ ∃ M : Matroid R, ∀ B : Finset R, M.IsBase (B : Set R) ↔ B ∈ F) :
    ∃ X ∈ F, ∃ Y ∈ F, ∃ x ∈ X, x ∉ Y ∧ ∀ y ∈ Y, y ∉ X → insert y (X.erase x) ∉ F := by
  by_contra h
  push Not at h
  apply hnm
  refine ⟨Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ
    (fun B => ∃ X ∈ F, (X : Set R) = B) ?_ ?_ (fun _ _ => Set.subset_univ _), fun B => ?_⟩
  · exact hne.elim fun X hX => ⟨X, X, hX, rfl⟩
  · rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ x ⟨hxX, hxY⟩
    obtain ⟨y, hyY, hyX, hmem⟩ := h X hX Y hY x hxX hxY
    exact ⟨y, ⟨hyY, hyX⟩, _, hmem, by ext; simp⟩
  · change (∃ X ∈ F, (X : Set R) = (B : Set R)) ↔ B ∈ F
    simp only [Finset.coe_inj, exists_eq_right]

/- Three distinct elements `a, b, c` outside a set `Z` such that every member of `F` contains
`a`, or contains `b` and `c`, or contains an element outside `Z ∪ {a, b, c}`, and members `A`
and `B` of `F` with `a ∈ A ⊆ Z ∪ {a}` and `b, c ∈ B ⊆ Z ∪ {b, c}`. -/
private structure Pattern (R : Type) (F : Finset (Finset R)) where
  Z : Finset R
  a : R
  b : R
  c : R
  A : Finset R
  B : Finset R
  hA : A ∈ F
  hB : B ∈ F
  haZ : a ∉ Z
  hbZ : b ∉ Z
  hcZ : c ∉ Z
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  haA : a ∈ A
  hAZ : ∀ r ∈ A, r ≠ a → r ∈ Z
  hbB : b ∈ B
  hcB : c ∈ B
  hBZ : ∀ r ∈ B, r ≠ b → r ≠ c → r ∈ Z
  hT : ∀ T ∈ F, a ∈ T ∨ (b ∈ T ∧ c ∈ T) ∨ ∃ r ∈ T, r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ∉ Z

/- Take `X, Y ∈ F` and `x ∈ X \ Y` violating base exchange, and `T₀ ∈ F` inside
`(X \ {x}) ∪ Y` with the fewest elements outside `X \ {x}`. -/
private theorem exists_pattern {R : Type} [Finite R] (F : Finset (Finset R))
    (hne : F.Nonempty) (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset R)))
    (hnm : ¬ ∃ M : Matroid R, ∀ B : Finset R, M.IsBase (B : Set R) ↔ B ∈ F) :
    Nonempty (Pattern R F) := by
  classical
  obtain ⟨X, hX, Y, hY, x, hxX, hxY, hex⟩ := exists_not_exchange F hne hnm
  have hsub : ∀ T ∈ F, T ⊆ X → T = X := fun T hT hTX => by
    by_contra h
    exact hanti hT hX h hTX
  have hxW : x ∉ X.erase x := Finset.notMem_erase x X
  have hWX : X.erase x ⊆ X := Finset.erase_subset x X
  obtain ⟨T₀, hT₀, hmin⟩ := (F.filter (· ⊆ X.erase x ∪ Y)).exists_min_image
    (fun T => (T \ X.erase x).card) ⟨Y, Finset.mem_filter.2 ⟨hY, Finset.subset_union_right⟩⟩
  obtain ⟨hT₀F, hT₀sub⟩ := Finset.mem_filter.1 hT₀
  have hxT₀ : x ∉ T₀ := fun h => (Finset.mem_union.1 (hT₀sub h)).elim hxW hxY
  have hpos : 0 < (T₀ \ X.erase x).card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
    intro h
    exact hxT₀ (hsub T₀ hT₀F (h.trans hWX) ▸ hxX)
  rcases Nat.lt_or_ge 1 (T₀ \ X.erase x).card with hk | hk
  · -- two elements `b ≠ c` of `T₀` outside `X \ {x}`
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.1 hk
    obtain ⟨hbT₀, hbW⟩ := Finset.mem_sdiff.1 hb
    obtain ⟨hcT₀, hcW⟩ := Finset.mem_sdiff.1 hc
    have hT : ∀ T ∈ F, x ∈ T ∨ (b ∈ T ∧ c ∈ T) ∨
        ∃ r ∈ T, r ≠ x ∧ r ≠ b ∧ r ≠ c ∧ r ∉ X.erase x ∪ ((T₀ \ X.erase x) \ {b, c}) := by
      intro T hT
      by_contra hcon
      push Not at hcon
      obtain ⟨hxT, hbcT, hrest⟩ := hcon
      have key : ∀ d ∈ T₀ \ X.erase x, d ∉ T → False := by
        intro d hd hdT
        have hTQ : T ∈ F.filter (· ⊆ X.erase x ∪ Y) := by
          refine Finset.mem_filter.2 ⟨hT, fun r hr => ?_⟩
          have hrx : r ≠ x := by rintro rfl; exact hxT hr
          by_cases hrb : r = b
          · exact hT₀sub (hrb ▸ hbT₀)
          by_cases hrc : r = c
          · exact hT₀sub (hrc ▸ hcT₀)
          rcases Finset.mem_union.1 (hrest r hr hrx hrb hrc) with h | h
          · exact Finset.mem_union_left _ h
          · exact hT₀sub (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).1
        have hsub' : T \ X.erase x ⊆ (T₀ \ X.erase x).erase d := by
          intro r hr
          obtain ⟨hrT, hrW⟩ := Finset.mem_sdiff.1 hr
          have hrx : r ≠ x := by rintro rfl; exact hxT hrT
          refine Finset.mem_erase.2 ⟨by rintro rfl; exact hdT hrT, ?_⟩
          by_cases hrb : r = b
          · exact hrb ▸ hb
          by_cases hrc : r = c
          · exact hrc ▸ hc
          rcases Finset.mem_union.1 (hrest r hrT hrx hrb hrc) with h | h
          · exact absurd h hrW
          · exact (Finset.mem_sdiff.1 h).1
        have h1 : (T₀ \ X.erase x).card ≤ (T \ X.erase x).card := hmin T hTQ
        have h2 := Finset.card_le_card hsub'
        rw [Finset.card_erase_of_mem hd] at h2
        omega
      by_cases hbT : b ∈ T
      · exact key c hc (hbcT hbT)
      · exact key b hb hbT
    exact ⟨{
      Z := X.erase x ∪ ((T₀ \ X.erase x) \ {b, c})
      a := x
      b := b
      c := c
      A := X
      B := T₀
      hA := hX
      hB := hT₀F
      haZ := fun h => (Finset.mem_union.1 h).elim hxW
        fun h' => hxT₀ (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h').1).1
      hbZ := fun h => (Finset.mem_union.1 h).elim hbW
        fun h' => (Finset.mem_sdiff.1 h').2 (Finset.mem_insert_self b {c})
      hcZ := fun h => (Finset.mem_union.1 h).elim hcW
        fun h' => (Finset.mem_sdiff.1 h').2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      hab := by rintro rfl; exact hxT₀ hbT₀
      hac := by rintro rfl; exact hxT₀ hcT₀
      hbc := hbc
      haA := hxX
      hAZ := fun r hr hrx => Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hrx, hr⟩)
      hbB := hbT₀
      hcB := hcT₀
      hBZ := fun r hr hrb hrc => by
        by_cases hrW : r ∈ X.erase x
        · exact Finset.mem_union_left _ hrW
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.2
            ⟨Finset.mem_sdiff.2 ⟨hr, hrW⟩, ?_⟩)
          simp [hrb, hrc]
      hT := hT }⟩
  · -- a single element `y` of `T₀` outside `X \ {x}`
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (by omega : (T₀ \ X.erase x).card = 1)
    obtain ⟨hyT₀, hyW⟩ := Finset.mem_sdiff.1 (hy ▸ Finset.mem_singleton_self y)
    have hyx : y ≠ x := by rintro rfl; exact hxT₀ hyT₀
    have hyX : y ∉ X := fun h => hyW (Finset.mem_erase.2 ⟨hyx, h⟩)
    have hyY : y ∈ Y := (Finset.mem_union.1 (hT₀sub hyT₀)).resolve_left hyW
    have hT₀y : T₀ ⊆ insert y (X.erase x) := fun r hr => by
      by_cases hrW : r ∈ X.erase x
      · exact Finset.mem_insert_of_mem hrW
      · have hr' : r ∈ T₀ \ X.erase x := Finset.mem_sdiff.2 ⟨hr, hrW⟩
        rw [hy, Finset.mem_singleton] at hr'
        rw [hr']
        exact Finset.mem_insert_self y _
    obtain ⟨c, hc, hcT₀⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.2 ⟨hT₀y, fun h => hex y hyY hyX (h ▸ hT₀F)⟩)
    have hcy : c ≠ y := by rintro rfl; exact hcT₀ hyT₀
    have hcW : c ∈ X.erase x := (Finset.mem_insert.1 hc).resolve_left hcy
    have hcX : c ∈ X := hWX hcW
    have hcx : c ≠ x := by rintro rfl; exact hxW hcW
    have hT : ∀ T ∈ F, y ∈ T ∨ (x ∈ T ∧ c ∈ T) ∨
        ∃ r ∈ T, r ≠ y ∧ r ≠ x ∧ r ≠ c ∧ r ∉ (X.erase x).erase c := by
      intro T hT
      by_contra hcon
      push Not at hcon
      obtain ⟨hyT, hxcT, hrest⟩ := hcon
      have hTX : T ⊆ X := fun r hr => by
        by_cases h1 : r = x
        · exact h1 ▸ hxX
        by_cases h2 : r = c
        · exact h2 ▸ hcX
        have hry : r ≠ y := by rintro rfl; exact hyT hr
        exact hWX (Finset.mem_of_mem_erase (hrest r hr hry h1 h2))
      rw [hsub T hT hTX] at hxcT
      exact hxcT hxX hcX
    exact ⟨{
      Z := (X.erase x).erase c
      a := y
      b := x
      c := c
      A := T₀
      B := X
      hA := hT₀F
      hB := hX
      haZ := fun h => hyW (Finset.mem_of_mem_erase h)
      hbZ := fun h => hxW (Finset.mem_of_mem_erase h)
      hcZ := Finset.notMem_erase c _
      hab := hyx
      hac := fun h => hcy h.symm
      hbc := fun h => hcx h.symm
      haA := hyT₀
      hAZ := fun r hr hry => Finset.mem_erase.2 ⟨by rintro rfl; exact hcT₀ hr,
        (Finset.mem_insert.1 (hT₀y hr)).resolve_left hry⟩
      hbB := hxX
      hcB := hcX
      hBZ := fun r hr hrx hrc => Finset.mem_erase.2 ⟨hrc, Finset.mem_erase.2 ⟨hrx, hr⟩⟩
      hT := hT }⟩

/-! ### The game -/

/- The resources: a private copy of `R` for each player, and `n + 1` shared resources. -/
private abbrev Res (R : Type) (n : ℕ) : Type := (Fin (4 * n) × R) ⊕ Fin (n + 1)

/- The shared resource above the level `j / 4` of player `j`. -/
private def upper {n : ℕ} (j : Fin (4 * n)) : Fin (n + 1) :=
  ⟨j.val / 4 + 1, by have := j.isLt; omega⟩

/- The shared resource at the level `j / 4` of player `j`. -/
private def lower {n : ℕ} (j : Fin (4 * n)) : Fin (n + 1) :=
  ⟨j.val / 4, by have := j.isLt; omega⟩

private theorem upper_val {n : ℕ} (j : Fin (4 * n)) : (upper j).val = j.val / 4 + 1 := rfl

/- Player `4ℓ` sends `a` to the shared resource `ℓ + 1` and `b` to `ℓ`, player `4ℓ + 1` sends
`b` to `ℓ + 1` and `c` to `ℓ`, and all other elements go to the player's private copy. -/
private def place {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F) (n : ℕ)
    (j : Fin (4 * n)) (r : R) : Res R n :=
  if j.val % 4 = 0 then
    if r = p.a then .inr (upper j) else if r = p.b then .inr (lower j) else .inl (j, r)
  else if j.val % 4 = 1 then
    if r = p.b then .inr (upper j) else if r = p.c then .inr (lower j) else .inl (j, r)
  else .inl (j, r)

private theorem place_injective {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (j : Fin (4 * n)) : Function.Injective (place p n j) := by
  have hud : upper j ≠ lower j := fun h => by simpa [upper, lower] using congrArg Fin.val h
  have hdu : lower j ≠ upper j := fun h => hud h.symm
  intro r₁ r₂ h
  unfold place at h
  split_ifs at h <;> simp_all

private def emb {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F) (n : ℕ)
    (j : Fin (4 * n)) : R ↪ Res R n :=
  ⟨place p n j, place_injective p n j⟩

/- The delay of the private copy of `r` for player `j`. -/
private def privDelay {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F) (n : ℕ)
    (j : Fin (4 * n)) (r : R) : ℕ :=
  if r ∈ p.Z then 0
  else if j.val % 4 = 0 ∧ r = p.c then 4 ^ (j.val / 4 + 1)
  else if j.val % 4 = 1 ∧ r = p.a then 3 * 4 ^ (j.val / 4 + 1)
  else 6 * 4 ^ n

private def resDelay {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F) (n : ℕ) :
    Res R n → ℕ → ℕ
  | .inl x, _ => privDelay p n x.1 x.2
  | .inr m, k => min k 3 * 4 ^ m.val

private def game {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) : CongestionGame (Fin (4 * n)) (Res R n) (fun _ => {X // X ∈ F}) where
  uses j X := X.1.map (emb p n j)
  delay e k := resDelay p n e k

private def strat {R : Type} {F : Finset (Finset R)} (p : Pattern R F) : Bool → {X // X ∈ F}
  | true => ⟨p.B, p.hB⟩
  | false => ⟨p.A, p.hA⟩

/- Player `j` plays `B` if `β j` and `A` otherwise. -/
private def profile {R : Type} {F : Finset (Finset R)} (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) :
    Fin (4 * n) → {X // X ∈ F} :=
  fun j => strat p (β j.val)

/-! ### Costs -/

/- After switching to `b`, player `i` pays on each resource of `uses i b` its delay at the
other players' load plus one: the private `CongestionGame.cost_update` of
`MathlibExt.GameTheory.MatroidCongestionGame`, which this module cannot use. -/
private theorem cost_update {ι R : Type*} [DecidableEq ι] {S : ι → Type*} [Fintype ι]
    [DecidableEq R] (G : CongestionGame ι R S) (s : ∀ i, S i) (i : ι) (b : S i) :
    G.cost i (Function.update s i b) =
      ∑ e ∈ G.uses i b, G.delay e (G.loadOthers s i e + 1) := by
  unfold CongestionGame.cost
  rw [Function.update_self]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [G.load_eq (Function.update s i b) i e, G.loadOthers_update, Function.update_self]
  simp [he]

private theorem loadOthers_eq_zero {ι R : Type*} [DecidableEq ι] {S : ι → Type*} [Fintype ι]
    [DecidableEq R] (G : CongestionGame ι R S) (s : ∀ i, S i) {i : ι} {e : R}
    (h : ∀ j, j ≠ i → e ∉ G.uses j (s j)) : G.loadOthers s i e = 0 := by
  unfold CongestionGame.loadOthers
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun j _ hj => h j hj.1 hj.2

private theorem loadOthers_le_one {ι R : Type*} [DecidableEq ι] {S : ι → Type*} [Fintype ι]
    [DecidableEq R] (G : CongestionGame ι R S) (s : ∀ i, S i) {i j₀ : ι} {e : R}
    (h : ∀ j, j ≠ i → e ∈ G.uses j (s j) → j = j₀) : G.loadOthers s i e ≤ 1 := by
  unfold CongestionGame.loadOthers
  rw [Finset.card_le_one]
  intro j₁ h₁ j₂ h₂
  rw [Finset.mem_filter] at h₁ h₂
  rw [h j₁ h₁.2.1 h₁.2.2, h j₂ h₂.2.1 h₂.2.2]

private theorem one_le_loadOthers {ι R : Type*} [DecidableEq ι] {S : ι → Type*} [Fintype ι]
    [DecidableEq R] (G : CongestionGame ι R S) (s : ∀ i, S i) {i j : ι} {e : R}
    (hji : j ≠ i) (hj : e ∈ G.uses j (s j)) : 1 ≤ G.loadOthers s i e := by
  unfold CongestionGame.loadOthers
  exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, hj⟩⟩

private theorem two_le_loadOthers {ι R : Type*} [DecidableEq ι] {S : ι → Type*} [Fintype ι]
    [DecidableEq R] (G : CongestionGame ι R S) (s : ∀ i, S i) {i j k : ι} {e : R}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) (hj : e ∈ G.uses j (s j))
    (hk : e ∈ G.uses k (s k)) : 2 ≤ G.loadOthers s i e := by
  unfold CongestionGame.loadOthers
  exact Finset.one_lt_card.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, hj⟩, k,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hki, hk⟩, hjk⟩

/- The weight of `r` for player `i` against the profile `profile p n β`. -/
private def weight {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F) (n : ℕ)
    (β : ℕ → Bool) (i : Fin (4 * n)) (r : R) : ℕ :=
  resDelay p n (place p n i r) ((game p n).loadOthers (profile p n β) i (place p n i r) + 1)

private theorem cost_profile_update {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (T : {X // X ∈ F}) :
    (game p n).cost i (Function.update (profile p n β) i T) =
      ((∑ r ∈ T.1, weight p n β i r : ℕ) : ℝ) := by
  rw [cost_update, Nat.cast_sum]
  exact Finset.sum_map T.1 (emb p n i)
    fun e => (game p n).delay e ((game p n).loadOthers (profile p n β) i e + 1)

private theorem cost_profile {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) :
    (game p n).cost i (profile p n β) =
      ((∑ r ∈ (strat p (β i.val)).1, weight p n β i r : ℕ) : ℝ) := by
  have h := cost_profile_update p n β i (profile p n β i)
  rw [Function.update_eq_self] at h
  exact h

private theorem profile_update {R : Type} {F : Finset (Finset R)} (p : Pattern R F) (n : ℕ)
    (β : ℕ → Bool) (i : Fin (4 * n)) (v : Bool) :
    profile p n (Function.update β i.val v) = Function.update (profile p n β) i (strat p v) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [profile]
  · have h' : j.val ≠ i.val := fun h' => h (Fin.ext h')
    simp [profile, h, h']

private theorem place_of_ne {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (j : Fin (4 * n)) {r : R} (ha : r ≠ p.a) (hb : r ≠ p.b) (hc : r ≠ p.c) :
    place p n j r = .inl (j, r) := by
  simp [place, ha, hb, hc]

private theorem weight_of_mem {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) {r : R} (hr : r ∈ p.Z) : weight p n β i r = 0 := by
  have ha : r ≠ p.a := by rintro rfl; exact p.haZ hr
  have hb : r ≠ p.b := by rintro rfl; exact p.hbZ hr
  have hc : r ≠ p.c := by rintro rfl; exact p.hcZ hr
  simp [weight, place_of_ne p n i ha hb hc, resDelay, privDelay, hr]

private theorem weight_of_notMem {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) {r : R} (ha : r ≠ p.a)
    (hb : r ≠ p.b) (hc : r ≠ p.c) (hZ : r ∉ p.Z) : weight p n β i r = 6 * 4 ^ n := by
  simp [weight, place_of_ne p n i ha hb hc, resDelay, privDelay, hZ, ha, hc]

private theorem sum_weight_A {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) :
    ∑ r ∈ p.A, weight p n β i r = weight p n β i p.a :=
  Finset.sum_eq_single_of_mem p.a p.haA fun r hr hra => weight_of_mem p n β i (p.hAZ r hr hra)

private theorem sum_weight_B {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) :
    ∑ r ∈ p.B, weight p n β i r = weight p n β i p.b + weight p n β i p.c := by
  rw [← Finset.sum_pair p.hbc]
  refine (Finset.sum_subset ?_ fun r hr hr' => ?_).symm
  · exact Finset.insert_subset_iff.2 ⟨p.hbB, Finset.singleton_subset_iff.2 p.hcB⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    exact weight_of_mem p n β i (p.hBZ r hr hr'.1 hr'.2)

/- Every strategy costs at least as much as `A`, or as `B`, or `6 * 4 ^ n`. -/
private theorem sum_weight_ge {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (T : {X // X ∈ F}) :
    weight p n β i p.a ≤ ∑ r ∈ T.1, weight p n β i r ∨
      weight p n β i p.b + weight p n β i p.c ≤ ∑ r ∈ T.1, weight p n β i r ∨
      6 * 4 ^ n ≤ ∑ r ∈ T.1, weight p n β i r := by
  rcases p.hT T.1 T.2 with h | ⟨hb, hc⟩ | ⟨r, hr, ha, hb, hc, hZ⟩
  · exact Or.inl (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h)
  · refine Or.inr (Or.inl ?_)
    rw [← Finset.sum_pair p.hbc]
    exact Finset.sum_le_sum_of_subset
      (Finset.insert_subset_iff.2 ⟨hb, Finset.singleton_subset_iff.2 hc⟩)
  · refine Or.inr (Or.inr ?_)
    rw [← weight_of_notMem p n β i ha hb hc hZ]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr

/- A switch between `A` and `B` that lowers the cost, to a strategy of cost at most
`6 * 4 ^ n`, is a best-response move. -/
private theorem bestResponseMove_of_lt {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (v : Bool) (hv : β i.val = !v)
    (hlt : ∑ r ∈ (strat p v).1, weight p n β i r < ∑ r ∈ (strat p (!v)).1, weight p n β i r)
    (hH : ∑ r ∈ (strat p v).1, weight p n β i r ≤ 6 * 4 ^ n) :
    BestResponseMove (game p n).cost (profile p n (Function.update β i.val v)) (profile p n β) := by
  rw [profile_update]
  refine ⟨i, strat p v, rfl, ?_, fun T => ?_⟩
  · rw [cost_profile_update, cost_profile, hv]
    exact_mod_cast hlt
  · rw [cost_profile_update, cost_profile_update]
    have hA := sum_weight_A p n β i
    have hB := sum_weight_B p n β i
    have hge := sum_weight_ge p n β i T
    have hle : ∑ r ∈ (strat p v).1, weight p n β i r ≤ ∑ r ∈ T.1, weight p n β i r := by
      cases v
      · change ∑ r ∈ p.A, weight p n β i r < ∑ r ∈ p.B, weight p n β i r at hlt
        change ∑ r ∈ p.A, weight p n β i r ≤ 6 * 4 ^ n at hH
        change ∑ r ∈ p.A, weight p n β i r ≤ _
        omega
      · change ∑ r ∈ p.B, weight p n β i r < ∑ r ∈ p.A, weight p n β i r at hlt
        change ∑ r ∈ p.B, weight p n β i r ≤ 6 * 4 ^ n at hH
        change ∑ r ∈ p.B, weight p n β i r ≤ _
        omega
    exact_mod_cast hle

/-! ### The weights of the two active players of a level

On level `ℓ`, the `x` lemmas are about player `4ℓ` and the `y` lemmas about player `4ℓ + 1`. -/

private theorem weight_xa {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h0 : i.val % 4 = 0) :
    weight p n β i p.a =
      min ((game p n).loadOthers (profile p n β) i (.inr (upper i)) + 1) 3 *
        4 ^ (i.val / 4 + 1) := by
  have he : place p n i p.a = .inr (upper i) := by simp [place, h0]
  rw [weight, he]
  rfl

private theorem weight_xb {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h0 : i.val % 4 = 0) :
    weight p n β i p.b =
      min ((game p n).loadOthers (profile p n β) i (.inr (lower i)) + 1) 3 * 4 ^ (i.val / 4) := by
  have he : place p n i p.b = .inr (lower i) := by simp [place, h0, p.hab.symm]
  rw [weight, he]
  rfl

private theorem weight_xc {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h0 : i.val % 4 = 0) :
    weight p n β i p.c = 4 ^ (i.val / 4 + 1) := by
  have he : place p n i p.c = .inl (i, p.c) := by simp [place, h0, p.hac.symm, p.hbc.symm]
  rw [weight, he]
  simp [resDelay, privDelay, p.hcZ, h0]

private theorem weight_ya {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h1 : i.val % 4 = 1) :
    weight p n β i p.a = 3 * 4 ^ (i.val / 4 + 1) := by
  have he : place p n i p.a = .inl (i, p.a) := by simp [place, h1, p.hab, p.hac]
  rw [weight, he]
  simp [resDelay, privDelay, p.haZ, h1, p.hac]

private theorem weight_yb {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h1 : i.val % 4 = 1) :
    weight p n β i p.b =
      min ((game p n).loadOthers (profile p n β) i (.inr (upper i)) + 1) 3 *
        4 ^ (i.val / 4 + 1) := by
  have he : place p n i p.b = .inr (upper i) := by simp [place, h1]
  rw [weight, he]
  rfl

private theorem weight_yc {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h1 : i.val % 4 = 1) :
    weight p n β i p.c =
      min ((game p n).loadOthers (profile p n β) i (.inr (lower i)) + 1) 3 * 4 ^ (i.val / 4) := by
  have he : place p n i p.c = .inr (lower i) := by simp [place, h1, p.hbc.symm]
  rw [weight, he]
  rfl

/-! ### Who uses the shared resources -/

private theorem place_eq_inr {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (j : Fin (4 * n)) (r : R) (m : Fin (n + 1)) :
    place p n j r = .inr m ↔
      (j.val % 4 = 0 ∧ r = p.a ∧ m.val = j.val / 4 + 1) ∨
      (j.val % 4 = 0 ∧ r = p.b ∧ m.val = j.val / 4) ∨
      (j.val % 4 = 1 ∧ r = p.b ∧ m.val = j.val / 4 + 1) ∨
      (j.val % 4 = 1 ∧ r = p.c ∧ m.val = j.val / 4) := by
  have hup : upper j = m ↔ m.val = j.val / 4 + 1 :=
    ⟨fun h => h ▸ rfl, fun h => Fin.ext h.symm⟩
  have hdn : lower j = m ↔ m.val = j.val / 4 :=
    ⟨fun h => h ▸ rfl, fun h => Fin.ext h.symm⟩
  unfold place
  by_cases h0 : j.val % 4 = 0
  · have h1 : ¬ j.val % 4 = 1 := by omega
    by_cases ha : r = p.a
    · subst ha
      simp [h0, hup, p.hab]
    · by_cases hb : r = p.b
      · subst hb
        simp [h0, ha, hdn]
      · simp [h0, ha, hb]
  · by_cases h1 : j.val % 4 = 1
    · by_cases hb : r = p.b
      · subst hb
        simp [h1, hup, p.hbc]
      · by_cases hc : r = p.c
        · subst hc
          simp [h1, hb, hdn]
        · simp [h1, hb, hc]
    · simp [h0, h1]

private theorem mem_uses_inr {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) (j : Fin (4 * n)) (m : Fin (n + 1)) :
    (.inr m : Res R n) ∈ (game p n).uses j (profile p n β j) ↔
      (j.val % 4 = 0 ∧ β j.val = false ∧ m.val = j.val / 4 + 1) ∨
      (j.val % 4 = 0 ∧ β j.val = true ∧ m.val = j.val / 4) ∨
      (j.val % 4 = 1 ∧ β j.val = true ∧ (m.val = j.val / 4 + 1 ∨ m.val = j.val / 4)) := by
  have hbA : p.b ∉ p.A := fun h => p.hbZ (p.hAZ _ h p.hab.symm)
  have hcA : p.c ∉ p.A := fun h => p.hcZ (p.hAZ _ h p.hac.symm)
  have haB : p.a ∉ p.B := fun h => p.haZ (p.hBZ _ h p.hab p.hac)
  change (.inr m : Res R n) ∈ (strat p (β j.val)).1.map (emb p n j) ↔ _
  rw [Finset.mem_map]
  simp only [emb, Function.Embedding.coeFn_mk, place_eq_inr]
  cases β j.val
  · change (∃ r ∈ p.A, _) ↔ _
    constructor
    · rintro ⟨r, hr, ⟨h0, rfl, hm⟩ | ⟨h0, rfl, hm⟩ | ⟨h1, rfl, hm⟩ | ⟨h1, rfl, hm⟩⟩
      · exact Or.inl ⟨h0, rfl, hm⟩
      · exact absurd hr hbA
      · exact absurd hr hbA
      · exact absurd hr hcA
    · rintro (⟨h0, -, hm⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩)
      · exact ⟨p.a, p.haA, Or.inl ⟨h0, rfl, hm⟩⟩
      · cases h
      · cases h
  · change (∃ r ∈ p.B, _) ↔ _
    constructor
    · rintro ⟨r, hr, ⟨h0, rfl, hm⟩ | ⟨h0, rfl, hm⟩ | ⟨h1, rfl, hm⟩ | ⟨h1, rfl, hm⟩⟩
      · exact absurd hr haB
      · exact Or.inr (Or.inl ⟨h0, rfl, hm⟩)
      · exact Or.inr (Or.inr ⟨h1, rfl, Or.inl hm⟩)
      · exact Or.inr (Or.inr ⟨h1, rfl, Or.inr hm⟩)
    · rintro (⟨-, h, -⟩ | ⟨h0, -, hm⟩ | ⟨h1, -, hm | hm⟩)
      · cases h
      · exact ⟨p.b, p.hbB, Or.inr (Or.inl ⟨h0, rfl, hm⟩)⟩
      · exact ⟨p.b, p.hbB, Or.inr (Or.inr (Or.inl ⟨h1, rfl, hm⟩))⟩
      · exact ⟨p.c, p.hcB, Or.inr (Or.inr (Or.inr ⟨h1, rfl, hm⟩))⟩

private theorem bool_contra {β : ℕ → Bool} {k k' : ℕ} (h : k = k') (h1 : β k = true)
    (h2 : β k' = false) : False := by
  subst h
  rw [h1] at h2
  cases h2

/- The players other than player `4ℓ` using the shared resource `ℓ + 1` are player `4ℓ + 1`
if it plays `B`, and the players `4ℓ + 4` and `4ℓ + 5` if they play `B`. -/
private theorem loadOthers_x_eq_zero {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h0 : i.val % 4 = 0)
    (h1 : β (i.val + 1) = false) (h4 : β (i.val + 4) = false) (h5 : β (i.val + 5) = false) :
    (game p n).loadOthers (profile p n β) i (.inr (upper i)) = 0 := by
  refine loadOthers_eq_zero _ _ fun j hji hj => ?_
  have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
  rw [mem_uses_inr, upper_val] at hj
  rcases hj with ⟨hj0, hβ, hm⟩ | ⟨hj0, hβ, hm⟩ | ⟨hj1, hβ, hm | hm⟩
  · omega
  · exact bool_contra (by omega) hβ h4
  · exact bool_contra (by omega) hβ h1
  · exact bool_contra (by omega) hβ h5

private theorem one_le_loadOthers_x {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h0 : i.val % 4 = 0)
    (hlt : i.val + 5 < 4 * n) (hup : β (i.val + 4) = true ∨ β (i.val + 5) = true) :
    1 ≤ (game p n).loadOthers (profile p n β) i (.inr (upper i)) := by
  rcases hup with h | h
  · obtain ⟨j, hj⟩ : ∃ j : Fin (4 * n), j.val = i.val + 4 := ⟨⟨i.val + 4, by omega⟩, rfl⟩
    have hji : j ≠ i := fun h' => by rw [h'] at hj; omega
    refine one_le_loadOthers _ _ hji ?_
    rw [mem_uses_inr, upper_val, hj]
    exact Or.inr (Or.inl ⟨by omega, h, by omega⟩)
  · obtain ⟨j, hj⟩ : ∃ j : Fin (4 * n), j.val = i.val + 5 := ⟨⟨i.val + 5, by omega⟩, rfl⟩
    have hji : j ≠ i := fun h' => by rw [h'] at hj; omega
    refine one_le_loadOthers _ _ hji ?_
    rw [mem_uses_inr, upper_val, hj]
    exact Or.inr (Or.inr ⟨by omega, h, Or.inr (by omega)⟩)

/- The players other than player `4ℓ + 1` using the shared resource `ℓ + 1` are player `4ℓ`
if it plays `A`, and the players `4ℓ + 4` and `4ℓ + 5` if they play `B`. -/
private theorem loadOthers_y_le_one {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h1 : i.val % 4 = 1)
    (h3 : β (i.val + 3) = false) (h4 : β (i.val + 4) = false) :
    (game p n).loadOthers (profile p n β) i (.inr (upper i)) ≤ 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (4 * n), j₀.val = i.val - 1 :=
    ⟨⟨i.val - 1, by have := i.isLt; omega⟩, rfl⟩
  refine loadOthers_le_one _ _ (j₀ := j₀) fun j hji hj => ?_
  have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
  rw [mem_uses_inr, upper_val] at hj
  rcases hj with ⟨hj0, hβ, hm⟩ | ⟨hj0, hβ, hm⟩ | ⟨hj1, hβ, hm | hm⟩
  · exact Fin.ext (by omega)
  · exact (bool_contra (by omega) hβ h3).elim
  · exact absurd (by omega : j.val = i.val) hne
  · exact (bool_contra (by omega) hβ h4).elim

private theorem two_le_loadOthers_y {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n : ℕ) (β : ℕ → Bool) (i : Fin (4 * n)) (h1 : i.val % 4 = 1)
    (hx : β (i.val - 1) = false) (hlt : i.val + 4 < 4 * n)
    (hup : β (i.val + 3) = true ∨ β (i.val + 4) = true) :
    2 ≤ (game p n).loadOthers (profile p n β) i (.inr (upper i)) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (4 * n), j₀.val = i.val - 1 :=
    ⟨⟨i.val - 1, by have := i.isLt; omega⟩, rfl⟩
  have hu₀ : (.inr (upper i) : Res R n) ∈ (game p n).uses j₀ (profile p n β j₀) := by
    rw [mem_uses_inr, upper_val, hj₀]
    exact Or.inl ⟨by omega, hx, by omega⟩
  have hne₀ : j₀ ≠ i := fun h => by rw [h] at hj₀; omega
  rcases hup with h | h
  · obtain ⟨k, hk⟩ : ∃ k : Fin (4 * n), k.val = i.val + 3 := ⟨⟨i.val + 3, by omega⟩, rfl⟩
    have hki : k ≠ i := fun h' => by rw [h'] at hk; omega
    have hjk : j₀ ≠ k := fun h' => by rw [h'] at hj₀; omega
    refine two_le_loadOthers _ _ hne₀ hki hjk hu₀ ?_
    rw [mem_uses_inr, upper_val, hk]
    exact Or.inr (Or.inl ⟨by omega, h, by omega⟩)
  · obtain ⟨k, hk⟩ : ∃ k : Fin (4 * n), k.val = i.val + 4 := ⟨⟨i.val + 4, by omega⟩, rfl⟩
    have hki : k ≠ i := fun h' => by rw [h'] at hk; omega
    have hjk : j₀ ≠ k := fun h' => by rw [h'] at hj₀; omega
    refine two_le_loadOthers _ _ hne₀ hki hjk hu₀ ?_
    rw [mem_uses_inr, upper_val, hk]
    exact Or.inr (Or.inr ⟨by omega, h, Or.inr (by omega)⟩)

/-! ### The four moves

`move_xA` moves player `4ℓ` to `A`, `move_yB` moves player `4ℓ + 1` to `B`, and so on. -/

private theorem min_three_mul_bounds (k P : ℕ) :
    P ≤ min (k + 1) 3 * P ∧ min (k + 1) 3 * P ≤ 3 * P ∧ (k = 0 → min (k + 1) 3 * P = P) ∧
      (1 ≤ k → 2 * P ≤ min (k + 1) 3 * P) ∧ (k ≤ 1 → min (k + 1) 3 * P ≤ 2 * P) ∧
      (2 ≤ k → min (k + 1) 3 * P = 3 * P) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [min_eq_left (by omega : k + 1 ≤ 3)]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
  · rw [min_eq_right (by omega : 3 ≤ k + 1)]
    omega

private theorem four_pow_mul_four_le {ℓ n : ℕ} (h : ℓ < n) : 4 ^ ℓ * 4 ≤ 4 ^ n := by
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by norm_num) h

/- Player `4ℓ` switches from `B` to `A` when no other player uses the resource `ℓ + 1`. -/
private theorem move_xA {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n ℓ : ℕ) (hℓ : ℓ < n) (β : ℕ → Bool) (hx : β (4 * ℓ) = true)
    (hy : β (4 * ℓ + 1) = false) (hup : β (4 * ℓ + 4) = false ∧ β (4 * ℓ + 5) = false) :
    BestResponseMove (game p n).cost (profile p n (Function.update β (4 * ℓ) false))
      (profile p n β) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (4 * n), i.val = 4 * ℓ := ⟨⟨4 * ℓ, by omega⟩, rfl⟩
  have h0 : i.val % 4 = 0 := by omega
  have hq : i.val / 4 = ℓ := by omega
  have hc := loadOthers_x_eq_zero p n β i h0 (by rw [hi]; exact hy) (by rw [hi]; exact hup.1)
    (by rw [hi]; exact hup.2)
  have m1 :=
    min_three_mul_bounds ((game p n).loadOthers (profile p n β) i (.inr (upper i))) (4 ^ ℓ * 4)
  have m2 := min_three_mul_bounds ((game p n).loadOthers (profile p n β) i (.inr (lower i))) (4 ^ ℓ)
  have hP := Nat.one_le_pow ℓ 4 (by norm_num)
  have hQ := four_pow_mul_four_le hℓ
  rw [← hi]
  refine bestResponseMove_of_lt p n β i false (by rw [hi]; exact hx) ?_ ?_
  · change ∑ r ∈ p.A, weight p n β i r < ∑ r ∈ p.B, weight p n β i r
    rw [sum_weight_A, sum_weight_B, weight_xa p n β i h0, weight_xb p n β i h0,
      weight_xc p n β i h0, hq, pow_succ]
    omega
  · change ∑ r ∈ p.A, weight p n β i r ≤ 6 * 4 ^ n
    rw [sum_weight_A, weight_xa p n β i h0, hq, pow_succ]
    omega

/- Player `4ℓ + 1` switches from `A` to `B` when at most one other player uses the resource
`ℓ + 1`. -/
private theorem move_yB {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n ℓ : ℕ) (hℓ : ℓ < n) (β : ℕ → Bool) (hy : β (4 * ℓ + 1) = false)
    (hup : β (4 * ℓ + 4) = false ∧ β (4 * ℓ + 5) = false) :
    BestResponseMove (game p n).cost (profile p n (Function.update β (4 * ℓ + 1) true))
      (profile p n β) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (4 * n), i.val = 4 * ℓ + 1 := ⟨⟨4 * ℓ + 1, by omega⟩, rfl⟩
  have h1 : i.val % 4 = 1 := by omega
  have hq : i.val / 4 = ℓ := by omega
  have hc := loadOthers_y_le_one p n β i h1 (by rw [hi]; exact hup.1) (by rw [hi]; exact hup.2)
  have m1 :=
    min_three_mul_bounds ((game p n).loadOthers (profile p n β) i (.inr (upper i))) (4 ^ ℓ * 4)
  have m2 := min_three_mul_bounds ((game p n).loadOthers (profile p n β) i (.inr (lower i))) (4 ^ ℓ)
  have hP := Nat.one_le_pow ℓ 4 (by norm_num)
  have hQ := four_pow_mul_four_le hℓ
  rw [← hi]
  refine bestResponseMove_of_lt p n β i true (by rw [hi]; exact hy) ?_ ?_
  · change ∑ r ∈ p.B, weight p n β i r < ∑ r ∈ p.A, weight p n β i r
    rw [sum_weight_A, sum_weight_B, weight_ya p n β i h1, weight_yb p n β i h1,
      weight_yc p n β i h1, hq, pow_succ]
    omega
  · change ∑ r ∈ p.B, weight p n β i r ≤ 6 * 4 ^ n
    rw [sum_weight_B, weight_yb p n β i h1, weight_yc p n β i h1, hq, pow_succ]
    omega

/- Player `4ℓ + 1` switches from `B` to `A` when player `4ℓ` plays `A` and one of the players
`4ℓ + 4`, `4ℓ + 5` plays `B`. -/
private theorem move_yA {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n ℓ : ℕ) (hℓ : ℓ < n) (β : ℕ → Bool) (hy : β (4 * ℓ + 1) = true)
    (hx : β (4 * ℓ) = false) (hup : ℓ + 1 < n ∧ (β (4 * ℓ + 4) = true ∨ β (4 * ℓ + 5) = true)) :
    BestResponseMove (game p n).cost (profile p n (Function.update β (4 * ℓ + 1) false))
      (profile p n β) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (4 * n), i.val = 4 * ℓ + 1 := ⟨⟨4 * ℓ + 1, by omega⟩, rfl⟩
  have h1 : i.val % 4 = 1 := by omega
  have hq : i.val / 4 = ℓ := by omega
  have hc := two_le_loadOthers_y p n β i h1 (by rw [hi]; exact hx) (by omega)
    (by rw [hi]; exact hup.2)
  have m1 :=
    min_three_mul_bounds ((game p n).loadOthers (profile p n β) i (.inr (upper i))) (4 ^ ℓ * 4)
  have m2 := min_three_mul_bounds ((game p n).loadOthers (profile p n β) i (.inr (lower i))) (4 ^ ℓ)
  have hP := Nat.one_le_pow ℓ 4 (by norm_num)
  have hQ := four_pow_mul_four_le hℓ
  rw [← hi]
  refine bestResponseMove_of_lt p n β i false (by rw [hi]; exact hy) ?_ ?_
  · change ∑ r ∈ p.A, weight p n β i r < ∑ r ∈ p.B, weight p n β i r
    rw [sum_weight_A, sum_weight_B, weight_ya p n β i h1, weight_yb p n β i h1,
      weight_yc p n β i h1, hq, pow_succ]
    omega
  · change ∑ r ∈ p.A, weight p n β i r ≤ 6 * 4 ^ n
    rw [sum_weight_A, weight_ya p n β i h1, hq, pow_succ]
    omega

/- Player `4ℓ` switches from `A` to `B` when one of the players `4ℓ + 4`, `4ℓ + 5` plays
`B`. -/
private theorem move_xB {R : Type} [DecidableEq R] {F : Finset (Finset R)} (p : Pattern R F)
    (n ℓ : ℕ) (hℓ : ℓ < n) (β : ℕ → Bool) (hx : β (4 * ℓ) = false)
    (hup : ℓ + 1 < n ∧ (β (4 * ℓ + 4) = true ∨ β (4 * ℓ + 5) = true)) :
    BestResponseMove (game p n).cost (profile p n (Function.update β (4 * ℓ) true))
      (profile p n β) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (4 * n), i.val = 4 * ℓ := ⟨⟨4 * ℓ, by omega⟩, rfl⟩
  have h0 : i.val % 4 = 0 := by omega
  have hq : i.val / 4 = ℓ := by omega
  have hc := one_le_loadOthers_x p n β i h0 (by omega) (by rw [hi]; exact hup.2)
  have m1 :=
    min_three_mul_bounds ((game p n).loadOthers (profile p n β) i (.inr (upper i))) (4 ^ ℓ * 4)
  have m2 := min_three_mul_bounds ((game p n).loadOthers (profile p n β) i (.inr (lower i))) (4 ^ ℓ)
  have hP := Nat.one_le_pow ℓ 4 (by norm_num)
  have hQ := four_pow_mul_four_le hℓ
  rw [← hi]
  refine bestResponseMove_of_lt p n β i true (by rw [hi]; exact hx) ?_ ?_
  · change ∑ r ∈ p.B, weight p n β i r < ∑ r ∈ p.A, weight p n β i r
    rw [sum_weight_A, sum_weight_B, weight_xa p n β i h0, weight_xb p n β i h0,
      weight_xc p n β i h0, hq, pow_succ]
    omega
  · change ∑ r ∈ p.B, weight p n β i r ≤ 6 * 4 ^ n
    rw [sum_weight_B, weight_xb p n β i h0, weight_xc p n β i h0, hq, pow_succ]
    omega

/-! ### Sequences of best-response moves -/

/- A sequence of `L` best-response moves from `s` to `t`. -/
private def Reach {ι : Type*} [DecidableEq ι] {S : ι → Type*} (cost : ι → (∀ i, S i) → ℝ)
    (L : ℕ) (s t : ∀ i, S i) : Prop :=
  ∃ seq : ℕ → ∀ i, S i, seq 0 = s ∧ seq L = t ∧
    ∀ j < L, BestResponseMove cost (seq (j + 1)) (seq j)

private theorem reach_single {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    {cost : ι → (∀ i, S i) → ℝ} {s t : ∀ i, S i} (h : BestResponseMove cost t s) :
    Reach cost 1 s t := by
  refine ⟨fun j => if j = 0 then s else t, by simp, by simp, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  simpa using h

private theorem reach_trans {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    {cost : ι → (∀ i, S i) → ℝ} {L₁ L₂ : ℕ} {s t u : ∀ i, S i} (h₁ : Reach cost L₁ s t)
    (h₂ : Reach cost L₂ t u) : Reach cost (L₁ + L₂) s u := by
  obtain ⟨f, hf0, hfL, hf⟩ := h₁
  obtain ⟨g, hg0, hgL, hg⟩ := h₂
  have hfg : ∀ j, L₁ ≤ j → (if j ≤ L₁ then f j else g (j - L₁)) = g (j - L₁) := by
    intro j hj
    split_ifs with h
    · obtain rfl : j = L₁ := by omega
      rw [hfL, Nat.sub_self, hg0]
    · rfl
  refine ⟨fun j => if j ≤ L₁ then f j else g (j - L₁), by simp [hf0], ?_, fun j hj => ?_⟩
  · dsimp only
    rw [hfg _ (by omega), Nat.add_sub_cancel_left, hgL]
  · dsimp only
    by_cases hj₁ : j < L₁
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact hf j hj₁
    · rw [hfg _ (by omega), hfg _ (by omega), show j + 1 - L₁ = j - L₁ + 1 by omega]
      exact hg _ (by omega)

private theorem rest_x {β : ℕ → Bool} {m : ℕ} (hlo : ∀ k < m, β k = decide (k % 4 = 0))
    {k : ℕ} (hk : k < m) (h : k % 4 = 0) : β k = true := by
  rw [hlo k hk]
  exact decide_eq_true h

private theorem rest_y {β : ℕ → Bool} {m : ℕ} (hlo : ∀ k < m, β k = decide (k % 4 = 0))
    {k : ℕ} (hk : k < m) (h : k % 4 = 1) : β k = false := by
  rw [hlo k hk]
  exact decide_eq_false (by omega)

/- With the levels below `ℓ` at rest, level `ℓ` flips from `(B, A)` to `(A, B)`, or back, in at
least `2 ^ (ℓ + 1)` best-response moves, when the level above signals it. -/
private theorem reach_level {R : Type} [DecidableEq R] {F : Finset (Finset R)}
    (p : Pattern R F) (n ℓ : ℕ) : ℓ < n → ∀ β : ℕ → Bool,
    (∀ k < 4 * ℓ, β k = decide (k % 4 = 0)) →
    (β (4 * ℓ) = true → β (4 * ℓ + 1) = false →
      β (4 * ℓ + 4) = false ∧ β (4 * ℓ + 5) = false →
      ∃ L, 2 ^ (ℓ + 1) ≤ L ∧ Reach (game p n).cost L (profile p n β)
        (profile p n (Function.update (Function.update β (4 * ℓ) false) (4 * ℓ + 1) true))) ∧
    (β (4 * ℓ) = false → β (4 * ℓ + 1) = true →
      ℓ + 1 < n ∧ (β (4 * ℓ + 4) = true ∨ β (4 * ℓ + 5) = true) →
      ∃ L, 2 ^ (ℓ + 1) ≤ L ∧ Reach (game p n).cost L (profile p n β)
        (profile p n (Function.update (Function.update β (4 * ℓ + 1) false) (4 * ℓ) true))) := by
  induction ℓ with
  | zero =>
    intro hn β _
    refine ⟨fun hx hy hup => ⟨1 + 1, by norm_num, ?_⟩, fun hx hy hup => ⟨1 + 1, by norm_num, ?_⟩⟩
    · refine reach_trans (reach_single (move_xA p n 0 hn β hx hy hup)) (reach_single ?_)
      refine move_yB p n 0 hn _ ?_ ⟨?_, ?_⟩ <;> rw [Function.update_of_ne (by omega)]
      · exact hy
      · exact hup.1
      · exact hup.2
    · refine reach_trans (reach_single (move_yA p n 0 hn β hy hx hup)) (reach_single ?_)
      refine move_xB p n 0 hn _ ?_ ⟨hup.1, ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact hx
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hup.2
  | succ ℓ ih =>
    intro hn β hlo
    have ih' := ih (by omega)
    refine ⟨fun hx hy hup => ?_, fun hx hy hup => ?_⟩
    · -- level `ℓ + 1` goes from `(B, A)` to `(A, B)`; level `ℓ` goes up and back down
      have m₁ := move_xA p n (ℓ + 1) hn β hx hy hup
      obtain ⟨L₁, hL₁, r₁⟩ := (ih' (Function.update β (4 * (ℓ + 1)) false)
        (fun k hk => by rw [Function.update_of_ne (by omega)]; exact hlo k (by omega))).1
        (by rw [Function.update_of_ne (by omega)]; exact rest_x hlo (by omega) (by omega))
        (by rw [Function.update_of_ne (by omega)]; exact rest_y hlo (by omega) (by omega))
        ⟨by rw [show 4 * ℓ + 4 = 4 * (ℓ + 1) by ring, Function.update_self], by
          rw [Function.update_of_ne (by omega), show 4 * ℓ + 5 = 4 * (ℓ + 1) + 1 by ring]
          exact hy⟩
      have m₂ := move_yB p n (ℓ + 1) hn (Function.update (Function.update
          (Function.update β (4 * (ℓ + 1)) false) (4 * ℓ) false) (4 * ℓ + 1) true)
        (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hy)
        ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hup.1,
          by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hup.2⟩
      obtain ⟨L₂, hL₂, r₂⟩ := (ih' (Function.update (Function.update (Function.update
          (Function.update β (4 * (ℓ + 1)) false) (4 * ℓ) false) (4 * ℓ + 1) true)
          (4 * (ℓ + 1) + 1) true) (fun k hk => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hlo k (by omega))).2
        (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self])
        (by rw [Function.update_of_ne (by omega), Function.update_self])
        ⟨by omega, Or.inr (by rw [show 4 * ℓ + 5 = 4 * (ℓ + 1) + 1 by ring,
          Function.update_self])⟩
      refine ⟨1 + L₁ + 1 + L₂, by rw [pow_succ]; omega, ?_⟩
      convert reach_trans (reach_trans (reach_trans (reach_single m₁) r₁) (reach_single m₂)) r₂
        using 2
      funext k
      simp only [Function.update_apply]
      split_ifs <;> first
        | rfl
        | omega
        | rw [rest_x hlo (by omega) (by omega)]
        | rw [rest_y hlo (by omega) (by omega)]
    · -- level `ℓ + 1` goes from `(A, B)` to `(B, A)`; level `ℓ` goes up and back down
      have m₁ := move_yA p n (ℓ + 1) hn β hy hx hup
      obtain ⟨L₁, hL₁, r₁⟩ := (ih' (Function.update β (4 * (ℓ + 1) + 1) false)
        (fun k hk => by rw [Function.update_of_ne (by omega)]; exact hlo k (by omega))).1
        (by rw [Function.update_of_ne (by omega)]; exact rest_x hlo (by omega) (by omega))
        (by rw [Function.update_of_ne (by omega)]; exact rest_y hlo (by omega) (by omega))
        ⟨by
          rw [Function.update_of_ne (by omega), show 4 * ℓ + 4 = 4 * (ℓ + 1) by ring]
          exact hx,
          by rw [show 4 * ℓ + 5 = 4 * (ℓ + 1) + 1 by ring, Function.update_self]⟩
      have m₂ := move_xB p n (ℓ + 1) hn (Function.update (Function.update
          (Function.update β (4 * (ℓ + 1) + 1) false) (4 * ℓ) false) (4 * ℓ + 1) true)
        (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hx)
        ⟨hup.1, hup.2.imp
          (fun h => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact h)
          (fun h => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact h)⟩
      obtain ⟨L₂, hL₂, r₂⟩ := (ih' (Function.update (Function.update (Function.update
          (Function.update β (4 * (ℓ + 1) + 1) false) (4 * ℓ) false) (4 * ℓ + 1) true)
          (4 * (ℓ + 1)) true) (fun k hk => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hlo k (by omega))).2
        (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self])
        (by rw [Function.update_of_ne (by omega), Function.update_self])
        ⟨by omega, Or.inl (by rw [show 4 * ℓ + 4 = 4 * (ℓ + 1) by ring,
          Function.update_self])⟩
      refine ⟨1 + L₁ + 1 + L₂, by rw [pow_succ]; omega, ?_⟩
      convert reach_trans (reach_trans (reach_trans (reach_single m₁) r₁) (reach_single m₂)) r₂
        using 2
      funext k
      simp only [Function.update_apply]
      split_ifs <;> first
        | rfl
        | omega
        | rw [rest_x hlo (by omega) (by omega)]
        | rw [rest_y hlo (by omega) (by omega)]

/-- **Non-matroid strategy spaces admit exponentially long best-response sequences.** There is
a constant `C` with the following property. Let `F` be a nonempty family of subsets of a finite
set `R` that is an anti-chain, no member of `F` being a proper subset of another, and that is not
the set of bases of any matroid on `R`, and let `n ≥ 1`. Then there are a congestion game `G`
with `4n` players and a finite set `R'` of at most `C n |R|` resources, injections `f i : R ↪ R'`
for the players `i` and natural-number delays `D r k`, nondecreasing in the load `k`, such that

* the resource sets of player `i`'s strategies are exactly the images `f i '' X` of the members
  `X` of `F`,
* `G.delay r k = D r k` for every resource `r` and load `k`, and
* some sequence of `2ⁿ` best-response moves `s 0 → s 1 → ⋯ → s (2ⁿ)` exists in `G`.

Ackermann, Röglin and Vöcking's version (Theorem 3.1): for every non-matroid anti-chain `Σ` on a
set of resources `R` and every `n ∈ ℕ` there is a congestion game with `4n` players, each with a
strategy space isomorphic to `Σ`, and `O(n · |R|)` resources with non-negative and
non-decreasing delay functions, that has a best response sequence of length `2ⁿ`.

Source: [H. Ackermann, H. Röglin and B. Vöcking, *On the impact of combinatorial structure on
congestion games* (Theorem 3.1, numbering of the authors' version of 18 December
2007)][ackermann2008congestion]. -/
public theorem exists_exponential_bestResponse_sequence :
    ∃ C : ℕ, ∀ (R : Type) [Fintype R] [DecidableEq R] (F : Finset (Finset R)), F.Nonempty →
      IsAntichain (· ⊆ ·) (F : Set (Finset R)) →
      (¬ ∃ M : Matroid R, ∀ B : Finset R, M.IsBase (B : Set R) ↔ B ∈ F) →
      ∀ n : ℕ, 0 < n →
        ∃ (R' : Type) (_ : Fintype R') (_ : DecidableEq R') (S : Fin (4 * n) → Type)
          (G : CongestionGame (Fin (4 * n)) R' S) (f : Fin (4 * n) → R ↪ R')
          (D : R' → ℕ → ℕ),
          Fintype.card R' ≤ C * n * Fintype.card R ∧
          (∀ i (B : Finset R'), (∃ a, G.uses i a = B) ↔ ∃ X ∈ F, B = X.map (f i)) ∧
          (∀ r, Monotone (D r)) ∧ (∀ r k, G.delay r k = D r k) ∧
          ∃ s : ℕ → ∀ i, S i, ∀ j < 2 ^ n, BestResponseMove G.cost (s (j + 1)) (s j) := by
  refine ⟨5, fun R _ _ F hne hanti hnm n hn => ?_⟩
  obtain ⟨p⟩ := exists_pattern F hne hanti hnm
  obtain ⟨L, hL, seq, -, -, hseq⟩ := (reach_level p n (n - 1) (by omega)
    (fun k => decide (k % 4 = 0 ∧ k < 4 * n))
    (fun k hk => decide_eq_decide.2 ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩)).1
    (decide_eq_true ⟨by omega, by omega⟩) (decide_eq_false (by omega))
    ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
  have hL' : 2 ^ n ≤ L := by rwa [show n - 1 + 1 = n by omega] at hL
  refine ⟨Res R n, inferInstance, inferInstance, fun _ => {X // X ∈ F}, game p n, emb p n,
    resDelay p n, ?_, fun i B => ⟨fun ⟨X, hX⟩ => ⟨X.1, X.2, hX.symm⟩, ?_⟩, ?_, fun _ _ => rfl, seq,
    fun j hj => hseq j (by omega)⟩
  · have h2 : 2 ≤ Fintype.card R := by
      have := Finset.card_le_univ ({p.a, p.b} : Finset R)
      rwa [Finset.card_pair p.hab] at this
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · rintro ⟨X, hX, rfl⟩
    exact ⟨⟨X, hX⟩, rfl⟩
  · rintro (x | m)
    · exact fun _ _ _ => le_rfl
    · exact fun k₁ k₂ hk => Nat.mul_le_mul_right _ (min_le_min_right 3 hk)

end WantedExt.GameTheory.MatroidCongestionGameWanted

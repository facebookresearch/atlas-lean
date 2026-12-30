/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Circle
public import MathlibExt.Combinatorics.UniversalCycles.TupleCount

/-!
# Separated blocks on a circle

Use tiles of equal width, including unused tiles when a length adjustment is needed. A
prescribed position lies far enough from either end of its tile that every window meeting
it lies in that tile, even across the seam of the circle.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev advance {p : ℕ} [NeZero p] (i : Fin p) (j : ℕ) := i + Fin.ofNat p j

private theorem advance_val {p : ℕ} [NeZero p] (i : Fin p) (j : ℕ) :
    (advance i j).val = (i.val + j) % p := by
  rw [advance, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

private theorem tile_end {b m a : ℕ} (hb : b < m) : b * a + a ≤ m * a := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right a (Nat.succ_le_of_lt hb)

-- A window reaching an interior position did not wrap; every one of its slots and its
-- start lie in the same tile as that position.
private theorem same_tile {m a k b o : ℕ} [NeZero (m * a)] (hw : 3 * k ≤ a) (hb : b < m)
    (ho : o < k) (i : Fin (m * a)) {u : ℕ} (hu : u < k)
    (hit : (advance i u).val = b * a + k + o) (v : ℕ) (hv : v < k) :
    (advance i v).val = i.val + v ∧ (advance i v).val / a = b ∧ i.val / a = b := by
  rw [advance_val] at hit ⊢
  have hend := tile_end (a := a) hb
  have hlen : a ≤ m * a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ m by omega)
  have hi := i.isLt
  have hraw : i.val + u = b * a + k + o := by
    by_cases h : i.val + u < m * a
    · rwa [Nat.mod_eq_of_lt h] at hit
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hit
      omega
  rw [Nat.mod_eq_of_lt (by omega : i.val + v < m * a)]
  have bound : (b + 1) * a = b * a + a := Nat.succ_mul _ _
  exact ⟨rfl, Nat.div_eq_of_lt_le (by omega) (by omega), Nat.div_eq_of_lt_le (by omega) (by omega)⟩

private theorem divmod_inj {a : ℕ} : Function.Injective (fun t : ℕ ↦ (t / a, t % a)) := by
  intro x y he
  have hdiv := congrArg Prod.fst he
  have hmod := congrArg Prod.snd he
  change x / a = y / a at hdiv
  change x % a = y % a at hmod
  rw [← Nat.div_add_mod x a, hdiv, hmod, Nat.div_add_mod]

/-- **Separated tuple prescription on a circle.** Let $k=r+1$ with $r>0$, and enumerate all
ordered injective $r$-tuples of an $n$-letter alphabet, where $n>0$. Use $m$ tiles of width
$a\ge3k$, at least one tile per tuple. Suppose $m\le Z n^r$ and $Z\ge r^r$. On the circle
of positive length $ma$ there is a partly specified word containing every such tuple in consecutive
prescribed positions, with no entire $k$-window prescribed. Two prescribed positions lying
in windows with a common position can have the same label only if the positions are equal.
For every set $S$ of at most $r$ letters, at most $aZ n^{r-|S|}$ windows already contain $S$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: spanning ordered tuples;
separated-tile construction)][glockJoosKuhnOsthus2020]. -/
public theorem exists_tuple_layout {n r k m a E Z : ℕ} [NeZero (m * a)] (hn : 0 < n)
    (hr : 0 < r) (hk : k = r + 1) (hw : 3 * k ≤ a) (e : Fin E ≃ (Fin r ↪ Fin n))
    (hE : E ≤ m) (hm : m ≤ Z * n ^ r) (hZ : r ^ r ≤ Z)
    (X : Fin (m * a) → Finset (Fin (m * a)))
    (hX : ∀ i, X i = Finset.univ.image fun j : Fin k ↦ i + Fin.ofNat (m * a) j.val) :
    ∃ (D : Finset (Fin (m * a))) (f : Fin (m * a) → Fin n),
      (∀ t : Fin r ↪ Fin n, ∃ i : Fin (m * a), ∀ j : Fin r,
        i + Fin.ofNat (m * a) j.val ∈ D ∧ f (i + Fin.ofNat (m * a) j.val) = t j) ∧
      (∀ i, ¬X i ⊆ D) ∧ (∀ t u v, u ∈ D → v ∈ D → (∃ i, t ∈ X i ∧ u ∈ X i) →
        (∃ i, t ∈ X i ∧ v ∈ X i) → f u = f v → u = v) ∧
      ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun i ↦ s ⊆ (X i ∩ D).image f).card ≤ a * Z * n ^ (r - s.card) := by
  classical
  let pos (b : Fin E × Fin r) : Fin (m * a) := ⟨b.1.val * a + k + b.2.val, by
    have hend := tile_end (a := a) (b.1.isLt.trans_le hE)
    have hj := b.2.isLt
    omega⟩
  have row (b : Fin E × Fin r) : (pos b).val / a = b.1.val := by
    apply Nat.div_eq_of_lt_le
    · dsimp [pos]; omega
    · rw [Nat.succ_mul]; dsimp [pos]; have hj := b.2.isLt; omega
  have hpos : Function.Injective pos := by
    intro b c h
    have hb : b.1 = c.1 := Fin.ext ((row b).symm.trans
      ((congrArg (fun z ↦ z.val / a) h).trans (row c)))
    apply Prod.ext hb (Fin.ext ?_)
    have hh := congrArg Fin.val h
    dsimp only [pos] at hh
    rw [hb] at hh
    omega
  let D := Finset.univ.image pos
  let f := Function.extend pos (fun b ↦ e b.1 b.2) (fun _ ↦ (⟨0, hn⟩ : Fin n))
  have fp (b : Fin E × Fin r) : f (pos b) = e b.1 b.2 := hpos.extend_apply _ _ b
  have isPos (b : Fin E × Fin r) : pos b ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have atPos {v : Fin (m * a)} (hv : v ∈ D) : ∃ b, pos b = v := by
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hv
    exact ⟨b, h⟩
  have hit {i : Fin (m * a)} {b : Fin E × Fin r} (h : pos b ∈ X i) :
      i.val / a = b.1.val ∧ ∀ t ∈ X i, t.val / a = b.1.val := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hX i ▸ h)
    have all := same_tile hw (b.1.isLt.trans_le hE) (b.2.isLt.trans_le (by omega : r ≤ k)) i
      u.isLt (congrArg Fin.val hu)
    refine ⟨(all 0 (by omega)).2.2, ?_⟩
    intro t ht
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hX i ▸ ht)
    exact (all v v.isLt).2.1
  refine ⟨D, f, ?_, ?_, ?_, ?_⟩
  · intro t
    let b := e.symm t
    let j₀ : Fin r := ⟨0, hr⟩
    refine ⟨pos (b, j₀), fun j ↦ ?_⟩
    have hp : advance (pos (b, j₀)) j.val = pos (b, j) := by
      apply Fin.ext
      rw [advance_val]
      exact Nat.mod_eq_of_lt (pos (b, j)).isLt
    change advance (pos (b, j₀)) j.val ∈ D ∧ f (advance (pos (b, j₀)) j.val) = t j
    rw [hp, fp]
    exact ⟨isPos _, by simp [b]⟩
  · intro i hsub
    have hi : i ∈ X i := by
      rw [hX]
      exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩
    have hl : advance i r ∈ X i := hX i ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ (⟨r, by omega⟩ : Fin k))
    obtain ⟨b, rfl⟩ := atPos (hsub hi)
    obtain ⟨c, hc⟩ := atPos (hsub hl)
    have hrow : b.1 = c.1 := Fin.ext ((row b).symm.trans (hit (hc.symm ▸ hl)).1)
    have hv := congrArg Fin.val hc
    rw [advance_val, Nat.mod_eq_of_lt (by
      have bound := tile_end (a := a) (b.1.isLt.trans_le hE)
      dsimp [pos]; have hj := b.2.isLt; omega)] at hv
    dsimp only [pos] at hv
    rw [hrow] at hv
    have hsmall := c.2.isLt
    omega
  · intro t u v hu hv ⟨i, hti, hui⟩ ⟨j, htj, hvj⟩ heq
    obtain ⟨b, rfl⟩ := atPos hu
    obtain ⟨c, rfl⟩ := atPos hv
    have hrow : b.1 = c.1 := Fin.ext (((hit hui).2 t hti).symm.trans ((hit hvj).2 t htj))
    rw [fp, fp, hrow] at heq
    exact congrArg pos (Prod.ext hrow ((e c.1).injective heq))
  · intro s hs
    by_cases hne : s.Nonempty
    · let A := Finset.univ.filter fun b : Fin E ↦ s ⊆ Finset.univ.image (e b)
      have hA : A.card ≤ r ^ r * n ^ (r - s.card) := by
        apply le_trans _ (card_tuples_containing_le s hs)
        apply Finset.card_le_card_of_injOn e
        · intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
        · exact e.injective.injOn
      have covers {i : Fin (m * a)} (h : s ⊆ (X i ∩ D).image f) :
          ∃ b ∈ A, i.val / a = b.val := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨v, hv, _⟩ := Finset.mem_image.mp (h hx)
        obtain ⟨c, rfl⟩ := atPos (Finset.mem_inter.mp hv).2
        have hr₁ := (hit (Finset.mem_inter.mp hv).1).1
        refine ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hr₁⟩
        intro y hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (h hy)
        obtain ⟨z, rfl⟩ := atPos (Finset.mem_inter.mp hv).2
        have heq : z.1 = c.1 := Fin.ext (((hit (Finset.mem_inter.mp hv).1).1).symm.trans hr₁)
        rw [fp, heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have inj : Function.Injective (fun i : Fin (m * a) ↦ (i.val / a, i.val % a)) :=
        fun _ _ h ↦ Fin.ext (divmod_inj h)
      have lim : (Finset.univ.filter fun i ↦ s ⊆ (X i ∩ D).image f).card ≤
          ((A.image Fin.val) ×ˢ Finset.range a).card := by
        apply Finset.card_le_card_of_injOn _ _ inj.injOn
        intro i hi
        obtain ⟨b, hb, hrow⟩ := covers (Finset.mem_filter.mp hi).2
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨b, hb, hrow.symm⟩,
          Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
      rw [Finset.card_product, Finset.card_range,
        Finset.card_image_of_injective _ Fin.val_injective] at lim
      apply lim.trans
      calc
        A.card * a ≤ (Z * n ^ (r - s.card)) * a := Nat.mul_le_mul_right _
          (hA.trans (Nat.mul_le_mul_right _ hZ))
        _ = _ := by ac_rfl
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst s
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_right a hm

end MathlibExt.Combinatorics.UniversalCycles

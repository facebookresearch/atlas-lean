/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Fill
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Completing a partially prescribed circle
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev off {p : ℕ} [NeZero p] (j : ℕ) : Fin p := Fin.ofNat p j

private theorem off_inj {p k : ℕ} [NeZero p] (hkp : k ≤ p) :
    Function.Injective (fun j : Fin k ↦ off j.val : Fin k → Fin p) := by
  intro a b hab
  apply Fin.ext
  simpa only [off, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (a.isLt.trans_le hkp),
    Nat.mod_eq_of_lt (b.isLt.trans_le hkp)] using hab

private theorem interval_inj {p k : ℕ} [NeZero p] (hk : 0 < k) (hp : k < p)
    (X : Fin p → Finset (Fin p)) (hX : ∀ i, X i = Finset.univ.image fun j : Fin k ↦ i + off j.val) :
    Function.Injective X := by
  have self (i : Fin p) : i ∈ X i := by
    rw [hX]
    exact Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, by simp [off]⟩
  have before (i : Fin p) : i + off (p - 1) ∉ X i := by
    rw [hX]
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have he := congrArg Fin.val (add_left_cancel hj)
    simp only [off, Fin.val_ofNat, Nat.mod_eq_of_lt (j.isLt.trans hp),
      Nat.mod_eq_of_lt (by omega : p - 1 < p)] at he
    omega
  intro i t he
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hX t ▸ he ▸ self i)
  by_cases hz : j.val = 0
  · simpa [off, hz] using hj.symm
  · exfalso
    apply before i
    rw [he, hX]
    refine Finset.mem_image.mpr ⟨⟨j.val - 1, by have hl := j.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    rw [← hj, add_assoc]
    apply congrArg (t + ·)
    apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat,
      Nat.mod_eq_of_lt (j.isLt.trans hp), Nat.mod_eq_of_lt (by omega : p - 1 < p),
      show j.val + (p - 1) = (j.val - 1) + p by omega, Nat.add_mod_right]

/-- **Completion on a circle.** Let $p>k=r+1$ and let $X_i$ be the $k$ consecutive positions
starting at $i$ modulo $p$. The prescribed positions $D$ contain no entire window. Suppose
that prescribed labels agree only at equal positions whenever their two windows have a common
position. For every set $S$ of at most $r$ letters, at most $2Bq^{r-|S|}$ windows contain
$S$ among their prescribed entries. If $B\ge k$, $q>0$ and the alphabet size $n$ exceeds
$k^4+k2^r(2kq+2Bk)$, there is an extension with distinct entries in every window, distinct
window sets, and the same incidence bounds.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: sparse spanning walks;
deterministic completion criterion)][glockJoosKuhnOsthus2020]. -/
public theorem exists_cyclic_completion {p k r n B q : ℕ} [NeZero p] (hkr : k = r + 1)
    (hp : k < p) (X : Fin p → Finset (Fin p))
    (hX : ∀ i, X i = Finset.univ.image fun j : Fin k ↦ i + Fin.ofNat p j.val)
    (hB : k ≤ B) (hq : 0 < q) (hroom : (k * k) * (k * k) + k * 2 ^ r * (2 * k * q + 2 * B * k) < n)
    (D : Finset (Fin p)) (f : Fin p → Fin n) (hempty : ∀ i, ¬X i ⊆ D)
    (hloc : ∀ t a b, a ∈ D → b ∈ D → (∃ i, t ∈ X i ∧ a ∈ X i) →
      (∃ i, t ∈ X i ∧ b ∈ X i) → f a = f b → a = b)
    (hinit : ∀ s : Finset (Fin n), s.card ≤ r →
      (Finset.univ.filter fun i ↦ s ⊆ (X i ∩ D).image f).card ≤ 2 * B * q ^ (r - s.card)) :
    ∃ g : Fin p → Fin n, (∀ t ∈ D, g t = f t) ∧
      (∀ i : Fin p, Function.Injective fun j : Fin k ↦ g (i + Fin.ofNat p j.val)) ∧
      Function.Injective (fun i ↦ (X i).image g) ∧ ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun i ↦ s ⊆ (X i).image g).card ≤ 2 * B * q ^ (r - s.card) := by
  classical
  have hk : 0 < k := by omega
  let R := fun t ↦ Finset.univ.filter fun i ↦ t ∈ X i
  let N := fun t ↦ (R t).biUnion X
  have inside (i t : Fin p) (ht : t ∈ X i) : X i ⊆ N t := fun _ ha ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ha⟩
  have near {t y : Fin p} (h : y ∈ N t) : ∃ i, t ∈ X i ∧ y ∈ X i := by
    obtain ⟨i, hi, hy⟩ := Finset.mem_biUnion.mp h
    exact ⟨i, (Finset.mem_filter.mp hi).2, hy⟩
  have indexes (i : Fin p) : Function.Injective fun j : Fin k ↦ i + off j.val :=
    fun _ _ h ↦ off_inj hp.le (add_left_cancel h)
  have hsize (i : Fin p) : (X i).card = k := by
    rw [hX, Finset.card_image_of_injective _ (indexes i)]
    simp
  have degree (t : Fin p) : (R t).card ≤ k := by
    let A := Finset.univ.image fun j : Fin k ↦ t - off j.val
    have hsub : R t ⊆ A := by
      intro i hi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hX i ▸ (Finset.mem_filter.mp hi).2)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (eq_sub_of_add_eq hj).symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hN (t : Fin p) : (N t).card ≤ k * k := calc
    (N t).card ≤ ∑ i ∈ R t, (X i).card := Finset.card_biUnion_le
    _ ≤ _ := by simpa [hsize] using Nat.mul_le_mul_right k (degree t)
  obtain ⟨g, hagree, hg, hu, hb⟩ := exists_window_completion X N (interval_inj hk hp X hX)
    (fun i ↦ (hsize i).trans hkr) (fun t ↦ (degree t).trans_eq hkr) inside
    (fun t y h ↦ by obtain ⟨i, ht, hy⟩ := near h; exact inside i y hy ht) hN
    (hkr ▸ hB) hq (hkr ▸ hroom) D f (fun t a ha b hb ↦ hloc t a b (Finset.mem_inter.mp ha).2
      (Finset.mem_inter.mp hb).2 (near (Finset.mem_inter.mp ha).1)
      (near (Finset.mem_inter.mp hb).1))
    (fun i _ hi ↦ (hempty i hi).elim) hinit
  refine ⟨g, hagree, fun i a b h ↦ ?_, hu, hb⟩
  have mem (j : Fin k) : i + off j.val ∈ X i := hX i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  exact indexes i (hg (i + off a.val) (inside i _ (mem a) (mem a)) (inside i _ (mem a) (mem b)) h)

/-- **Size and vertex degrees of a tight cycle.** For $0<k<p$, the cyclic intervals of $k$
consecutive positions on a circle of length $p$ form $p$ distinct sets of size $k$, and
every position belongs to exactly $k$ of them.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight
cycles)][glockJoosKuhnOsthus2020]. -/
public theorem tight_cycle_counts {p k : ℕ} [NeZero p] (hk : 0 < k) (hp : k < p)
    (X : Fin p → Finset (Fin p)) (hX : ∀ i, X i =
      Finset.univ.image fun j : Fin k ↦ i + Fin.ofNat p j.val) :
    let F := Finset.univ.image X
    F.card = p ∧ (∀ e ∈ F, e.card = k) ∧ ∀ t, (F.filter (t ∈ ·)).card = k := by
  classical
  have hu := interval_inj hk hp X hX
  refine ⟨by rw [Finset.card_image_of_injective _ hu]; simp, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have hinj : Function.Injective fun j : Fin k ↦ i + off j.val :=
      fun _ _ h ↦ off_inj hp.le (add_left_cancel h)
    rw [hX, Finset.card_image_of_injective _ hinj]
    simp
  · intro t
    rw [Finset.filter_image, Finset.card_image_of_injective _ hu]
    let a (j : Fin k) := t - off j.val
    have inj : Function.Injective a := fun _ _ h ↦ off_inj hp.le (sub_right_inj.mp h)
    have heq : (Finset.univ.filter fun i ↦ t ∈ X i) = Finset.univ.image a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hX, Finset.mem_image]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (eq_sub_of_add_eq hj).symm⟩,
        fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj]; exact sub_add_cancel _ _⟩⟩
    rw [heq, Finset.card_image_of_injective _ inj]
    simp

end MathlibExt.Combinatorics.UniversalCycles

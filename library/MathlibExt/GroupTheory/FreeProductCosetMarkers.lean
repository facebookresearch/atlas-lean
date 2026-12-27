/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Finiteness

/-!
# Coset markers in a free product

Given a finitely generated group `G`, `K = G × Multiplicative ℤ`, a finite nontrivial group `H`,
and a non-identity element `a : H`, we mark an element of `K * H` precisely when its reduced word
ends in the letter `⟨true, a⟩` from `H`. Every left coset `wH` contains a unique marked element,
and every left coset `wK` contains at most one marked element.

## Main results

* `Monoid.CoprodI.freeProduct_coset_markers`: existence and uniqueness of a marked element in each
  left coset `wH`, and uniqueness (at most one) in each left coset `wK`.

## Implementation notes

We invert words using `revWord`, which reverses the letter list and inverts each letter, turning
right multiplication by a factor element into left multiplication via `Word.equivPair`. The
hypotheses `[Group.FG G]`, `[Finite H]`, and `[Nontrivial H]` specify the setting of the domino
problem rather than being used in the marking argument itself.

## References

* [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on finitely
  generated groups*, Theoretical Computer Science 661 (2017), 35–55,
  doi:10.1016/j.tcs.2016.11.033; arXiv:1412.2582v3 (proof of Theorem 3.7, pp. 27–28,
  reduced-word marker construction)][aubrun2017effectiveness].
-/

namespace Monoid.CoprodI

universe u

section Helpers

variable {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]

private def revWord (w : Word M) : Word M where
  toList := w.toList.reverse.map fun l => ⟨l.1, l.2⁻¹⟩
  ne_one l hl := by
    simp only [List.mem_map, List.mem_reverse] at hl
    obtain ⟨x, hx, rfl⟩ := hl
    exact inv_ne_one.mpr (w.ne_one x hx)
  chain_ne := by
    rw [List.isChain_map, List.isChain_reverse]
    exact w.chain_ne.imp fun _ _ h => h.symm

private theorem prod_map_inv_reverse (l : List (Σ i, M i)) :
    ((l.reverse.map fun x : Σ i, M i => (⟨x.1, x.2⁻¹⟩ : Σ i, M i)).map
        fun x => of x.snd).prod =
      (l.map fun x => of x.snd).prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih, map_inv, mul_inv_rev]

private theorem prod_revWord (w : Word M) : (revWord w).prod = w.prod⁻¹ := by
  simpa [revWord, Word.prod] using prod_map_inv_reverse w.toList

private theorem equiv_inv [DecidableEq ι] [∀ i, DecidableEq (M i)] (x : CoprodI M) :
    Word.equiv x⁻¹ = revWord (Word.equiv x) := by
  apply Word.equiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change x⁻¹ = (revWord (Word.equiv x)).prod
  rw [prod_revWord]
  exact congrArg Inv.inv (Word.equiv.symm_apply_apply x).symm

private theorem equiv_inv_toList_head? [DecidableEq ι] [∀ i, DecidableEq (M i)] (x : CoprodI M) :
    (Word.equiv x⁻¹).toList.head? =
      (Word.equiv x).toList.getLast?.map fun l => ⟨l.1, l.2⁻¹⟩ := by
  rw [equiv_inv]
  simp [revWord, List.head?_reverse]

private theorem rcons_head?_eq_some_iff [∀ i, DecidableEq (M i)] {i : ι} (p : Word.Pair M i)
    {m : M i} (hm : m ≠ 1) :
    (Word.rcons p).toList.head? = some ⟨i, m⟩ ↔ p.head = m := by
  by_cases hp : p.head = 1
  · rw [Word.rcons, dite_eq_left hp]
    constructor
    · intro h
      have : p.tail.fstIdx = some i := by simp [Word.fstIdx, h]
      exact (p.fstIdx_ne this).elim
    · intro h
      exact (hm (h.symm.trans hp)).elim
  · rw [Word.rcons, dite_eq_right hp]
    simp only [Word.cons_toList, List.head?_cons, Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq,
      true_and]

end Helpers

open Classical in
/-- Let $G$ be a finitely generated group, $K = G \times \mathbb Z$, and $H$ a finite group
with at least two elements. Fix $a \ne 1$ in $H$. In $K * H$, mark a word precisely when its
reduced form ends in the letter $a$ from $H$; in particular the empty word is unmarked.
Each left coset $wH$ contains exactly one marked element and each left coset $wK$ contains at
most one. The finite generation of $G$ and the finiteness and nontriviality of $H$ specify
the setting of the domino problem rather than the marking rule.

Source: [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on
finitely generated groups*, Theoretical Computer Science 661 (2017), 35–55,
doi:10.1016/j.tcs.2016.11.033; arXiv:1412.2582v3 (proof of Theorem 3.7, pp. 27–28,
reduced-word marker construction)][aubrun2017effectiveness]. -/
public theorem freeProduct_coset_markers (G H : Type u) [Group G] [_fg : Group.FG G]
    [Group H] [_fin : Finite H] [_nt : Nontrivial H] (a : H) (ha : a ≠ 1) :
    let F : Bool → Type u := fun b => bif b then H else G × Multiplicative ℤ
    letI : ∀ b, Group (F b) := Bool.rec (motive := fun b => Group (F b))
      (inferInstance : Group (G × Multiplicative ℤ)) (inferInstance : Group H)
    let marked (x : Monoid.CoprodI F) := (Word.equiv x).toList.getLast? = some ⟨true, a⟩
    ∀ w : Monoid.CoprodI F,
      (∃! h : H, marked (w * of (M := F) (i := true) h)) ∧
      ∀ k k' : G × Multiplicative ℤ, marked (w * of (M := F) (i := false) k) →
        marked (w * of (M := F) (i := false) k') → k = k' := by
  dsimp only
  let F : Bool → Type u := fun b => bif b then H else G × Multiplicative ℤ
  let _ : ∀ b, Group (F b) := Bool.rec (motive := fun b => Group (F b))
    (inferInstance : Group (G × Multiplicative ℤ)) (inferInstance : Group H)
  have hmark : ∀ x : CoprodI F,
      (Word.equiv x).toList.getLast? = some ⟨true, a⟩ ↔
        (Word.equiv x⁻¹).toList.head? = some ⟨true, a⁻¹⟩ := by
    intro x
    rw [equiv_inv_toList_head?]
    cases h : (Word.equiv x).toList.getLast? with
    | none => simp
    | some l =>
      rcases l with ⟨b, m⟩
      cases b <;> simp [inv_inj]
  have heq_smul : ∀ (x : CoprodI F) {b : Bool} (m : F b),
      Word.equiv (x * of (M := F) (i := b) m)⁻¹ =
        of (M := F) (i := b) m⁻¹ • Word.equiv x⁻¹ := by
    intro x b m
    rw [mul_inv_rev, ← (of (M := F) (i := b)).map_inv]
    change (of (M := F) (i := b) m⁻¹ * x⁻¹) • (Word.empty : Word F) =
      of (M := F) (i := b) m⁻¹ • (x⁻¹ • (Word.empty : Word F))
    exact mul_smul _ _ _
  intro w
  constructor
  · let p : Word.Pair F true := Word.equivPair true (Word.equiv w⁻¹)
    let h0 : H := p.head
    have hiff : ∀ h : H,
        (Word.equiv (w * of (M := F) (i := true) h)).toList.getLast? = some ⟨true, a⟩ ↔
          h = h0 * a := by
      intro h
      rw [hmark, heq_smul, Word.of_smul_def,
        rcons_head?_eq_some_iff _ (inv_ne_one.mpr ha)]
      change h⁻¹ * h0 = a⁻¹ ↔ h = h0 * a
      constructor
      · intro heq
        have := congrArg (fun t => h * t * a) heq
        simpa [mul_assoc] using this.symm
      · rintro rfl
        simp [mul_inv_rev, mul_assoc]
    exact ⟨h0 * a, (hiff _).mpr rfl, fun h hh => (hiff h).mp hh⟩
  · intro k k' hk hk'
    by_contra hne
    rw [hmark] at hk hk'
    have hrel : w * of (M := F) (i := false) k' =
        (w * of (M := F) (i := false) k) * of (M := F) (i := false) (k⁻¹ * k') := by
      rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
    rw [hrel, heq_smul] at hk'
    have hm : (k⁻¹ * k')⁻¹ ≠ 1 := by
      rw [inv_ne_one, ne_eq, inv_mul_eq_one]
      exact hne
    have hfst : (Word.equiv (w * of (M := F) (i := false) k)⁻¹).fstIdx ≠ some false := by
      rw [Word.fstIdx, hk]
      simp
    rw [← Word.cons_eq_smul (h1 := hfst) (h2 := hm)] at hk'
    simp only [Word.cons_toList, List.head?_cons, Option.some.injEq, Sigma.mk.inj_iff] at hk'
    exact Bool.false_ne_true hk'.1

end Monoid.CoprodI

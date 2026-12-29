/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Chart
public import MathlibExt.GroupTheory.BraidRoots.Internal.Transport

/-!
# Roots with the same or conjugate outer braids

Let the blocks cover the strands, and assume equal `k`-th powers imply conjugacy in each block
group. Two braids with equal `k`-th powers and the same outer braid are conjugate (`same_outer`).
The variant `colored_outer` uses a braid `N` with trivial outer braid commuting with both, whose
centralizer centralizes the common power. It suffices then that for each colouring preserved by
both outer permutations the outer braids are conjugate respecting that colouring.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

variable {n m : ℕ} {s : ℕ → ℕ}

/-- The permutation of the strands of a braid on `m` strands. -/
def fp (m : ℕ) : BraidGroup m →* Equiv.Perm (Fin m) where
  toFun u :=
    { toFun := fun i => ⟨pmn m u i.val, (act_gx_perm u i.isLt).1⟩
      invFun := fun i => ⟨(pmn m u)⁻¹ i.val, pmn_inv_lt u i.isLt⟩
      left_inv := fun i => Fin.ext (perm_inv_self _ _)
      right_inv := fun i => Fin.ext (perm_self_inv _ _) }
  map_one' := by ext i; simp
  map_mul' u v := by ext i; simp

/-- The permutation of the strands, on natural numbers. -/
private theorem fp_val (u : BraidGroup m) (i : Fin m) : (fp m u i).val = pmn m u i.val := rfl

private theorem fp_inv_val (u : BraidGroup m) (i : Fin m) :
    ((fp m u)⁻¹ i).val = (pmn m u)⁻¹ i.val := by
  rw [← map_inv, fp_val, map_inv]

/-- For blocks of total size `n`, a braid with outer braid `u` has rows indexed by size and block,
set to `1` for mismatched sizes. -/
private theorem exists_rows (hs : off s m = n) {h : BraidGroup n} {u : BraidGroup m}
    (H : Out n m s h u) :
    ∃ A : ∀ r, Fin m → BraidGroup r, ∀ r i,
      (s i.val = r → RowRel n s h r i.val ((fp m u)⁻¹ i).val (A r i)) ∧
        (s i.val ≠ r → A r i = 1) := by
  have : ∀ r (i : Fin m), ∃ w : BraidGroup r,
      (s i.val = r → RowRel n s h r i.val ((fp m u)⁻¹ i).val w) ∧ (s i.val ≠ r → w = 1) := by
    intro r i
    by_cases e : s i.val = r
    · subst e
      obtain ⟨w, hw⟩ := (exists_row hs H i.isLt).2
      exact ⟨w, fun _ => by rw [fp_inv_val]; exact hw, fun h => absurd rfl h⟩
    · exact ⟨1, fun h => absurd h e, fun _ => rfl⟩
  choose A hA using this
  exact ⟨A, hA⟩

private theorem size_fp (hs : off s m = n) {h : BraidGroup n} {u : BraidGroup m} (H : Out n m s h u)
    (i : Fin m) : s ((fp m u)⁻¹ i).val = s i.val := by
  rw [fp_inv_val]; exact (exists_row hs H i.isLt).1

private theorem size_fp_pow (hs : off s m = n) {h : BraidGroup n} {u : BraidGroup m}
    (H : Out n m s h u)
    (i : Fin m) (l : ℕ) : s (((fp m u)⁻¹ ^ l) i).val = s i.val := by
  induction l with
  | zero => rfl
  | succ l ih => rw [pow_succ', Equiv.Perm.mul_apply, size_fp hs H, ih]

/-- For blocks of total size `n`, given the rows of size `r` and outer braid `u`, the corresponding
rows of a natural power are successive products along the inverse permutation of `u`. -/
private theorem row_pow (hs : off s m = n) {h : BraidGroup n} {u : BraidGroup m}
    (H : Out n m s h u) {r : ℕ}
    {A : Fin m → BraidGroup r}
    (hA : ∀ i, s i.val = r → RowRel n s h r i.val ((fp m u)⁻¹ i).val (A i)) (i : Fin m)
    (hi : s i.val = r) (k : ℕ) : RowRel n s (h ^ k) r i.val (((fp m u)⁻¹ ^ k) i).val
      (seg (fun l => A (((fp m u)⁻¹ ^ l) i)) 0 k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact RowRel.one
  | succ k ih =>
    rw [pow_succ, seg, Nat.zero_add]
    refine ih.mul ?_
    have := hA (((fp m u)⁻¹ ^ k) i) (by rw [size_fp_pow hs H]; exact hi)
    rwa [← Equiv.Perm.mul_apply, ← pow_succ'] at this

/-- For blocks of total size `n`, braids with common outer braid and equal `k`-th powers are
conjugate if equal `k`-th powers imply conjugacy in each block group. -/
theorem same_outer (hs : off s m = n) {k : ℕ}
    (IH : ∀ i < m, ∀ x y : BraidGroup (s i), x ^ k = y ^ k → IsConj x y) {a b : BraidGroup n}
    {u : BraidGroup m} (ha : Out n m s a u) (hb : Out n m s b u) (hab : a ^ k = b ^ k) :
    IsConj a b := by
  classical
  obtain ⟨A, hA⟩ := exists_rows hs ha
  obtain ⟨B, hB⟩ := exists_rows hs hb
  set σ := (fp m u)⁻¹ with hσ
  have key : ∀ r, ∃ c : Fin m → BraidGroup r, (∃ i : Fin m, s i.val = r) →
      ∀ i, c i * A r i = B r i * c (σ i) := by
    intro r
    by_cases hr : ∃ i : Fin m, s i.val = r
    · have H : ∀ x y : BraidGroup r, x ^ k = y ^ k → IsConj x y := by
        obtain ⟨i, rfl⟩ := hr
        exact IH i.val i.isLt
      obtain ⟨c, hc⟩ := perm_transport H σ (A r) (B r) (by
        intro i
        by_cases hi : s i.val = r
        · have h₁ := row_pow hs ha (fun i => (hA r i).1) i hi k
          have h₂ := row_pow hs hb (fun i => (hB r i).1) i hi k
          rw [hab] at h₁
          refine h₁.unique hs (((fp m u)⁻¹ ^ k) i).isLt ?_ h₂
          rw [size_fp_pow hs ha, hi]
        · congr 1
          funext l
          have : s ((σ ^ l) i).val ≠ r := by rw [hσ, size_fp_pow hs ha]; exact hi
          rw [(hA r _).2 this, (hB r _).2 this])
      exact ⟨c, fun _ => hc⟩
    · exact ⟨1, fun h => absurd h hr⟩
  choose c hc using key
  let v : ∀ i, BraidGroup (s i) := fun i => if h : i < m then c (s i) ⟨i, h⟩ else 1
  have hv : ∀ l : Fin m, ∀ r, s l.val = r → RowRel n s (prodb n s v m) r l.val l.val (c r l) := by
    rintro l r rfl
    have := rowRel_prodb hs v l.isLt
    have e : v l.val = c (s l.val) l := dite_eq_left l.isLt
    rwa [e] at this
  have heq : prodb n s v m * a = b * prodb n s v m := by
    have o₁ : Out n m s (prodb n s v m * a) u := by
      have := (out_prodb hs v).mul ha
      rwa [one_mul] at this
    have o₂ : Out n m s (b * prodb n s v m) u := by
      have := hb.mul (out_prodb hs v)
      rwa [mul_one] at this
    refine eq_of_rows hs o₁ o₂ fun i hi => ?_
    let i' : Fin m := ⟨i, hi⟩
    have e : (pmn m u)⁻¹ i = (σ i').val := (fp_inv_val u i').symm
    refine ⟨c (s i) i' * A (s i) i', ?_, ?_⟩
    · rw [e]
      exact (hv i' _ rfl).mul ((hA _ i').1 rfl)
    · rw [e, hc (s i) ⟨i', rfl⟩ i']
      exact ((hB _ i').1 rfl).mul (hv (σ i') _ (size_fp hs hb i'))
  exact isConj_iff.mpr ⟨prodb n s v m, by rw [heq, mul_inv_cancel_right]⟩

/-- For `m ≥ 2` nonempty blocks of total size `n`, each block has size less than `n`. -/
theorem block_lt (hs : off s m = n) (h1 : ∀ i < m, 1 ≤ s i) (hm : 2 ≤ m) {i : ℕ} (hi : i < m) :
    s i < n := by
  have key : ∀ i' < m, i' ≠ i → s i < n := by
    intro i' hi' hne
    have h₁ := h1 i' hi'
    rcases Nat.lt_or_ge i i' with h | h
    · have := off_lt s h; have := off_lt s hi'; omega
    · have := off_lt s (show i' < i by omega); have := off_lt s hi; omega
  by_cases h : i = 0
  · exact key 1 (by omega) (by omega)
  · exact key 0 (by omega) (by omega)

/-- Let blocks of total size `n` have uniqueness of `k`-th roots up to conjugacy. Suppose `a, b`
have equal `k`-th powers and commute with `N` of trivial outer braid, whose centralizer centralizes
this power. Then `a, b` are conjugate if, for every colouring preserved by both outer permutations,
their outer braids are conjugate respecting that colouring. -/
theorem colored_outer (hs : off s m = n) {k : ℕ}
    (IH : ∀ i < m, ∀ x y : BraidGroup (s i), x ^ k = y ^ k → IsConj x y) {a b N : BraidGroup n}
    {ua ub : BraidGroup m} (ha : Out n m s a ua) (hb : Out n m s b ub) (hN : Out n m s N 1)
    (haN : Commute a N) (hbN : Commute b N) (hab : a ^ k = b ^ k)
    (hcen : ∀ g, Commute g N → Commute g (a ^ k))
    (hcol : ∀ c : Fin m → ℕ, (∀ i, c (fp m ua i) = c i) → (∀ i, c (fp m ub i) = c i) →
      ∃ g : BraidGroup m, (∀ i, c (fp m g i) = c i) ∧ g * ua * g⁻¹ = ub) : IsConj a b := by
  classical
  obtain ⟨R, hR⟩ := exists_rows hs hN
  have e1 : (fp m 1)⁻¹ = 1 := by rw [map_one, inv_one]
  simp only [e1, Equiv.Perm.one_apply] at hR
  let S : Setoid (Fin m) :=
    { r := fun i i' => s i.val = s i'.val ∧ ∀ r, IsConj (R r i) (R r i')
      iseqv := ⟨fun i => ⟨rfl, fun r => IsConj.refl _⟩, fun h => ⟨h.1.symm, fun r => (h.2 r).symm⟩,
        fun h h' => ⟨h.1.trans h'.1, fun r => (h.2 r).trans (h'.2 r)⟩⟩ }
  let c : Fin m → ℕ := fun i => (Fintype.equivFin (Quotient S) (Quotient.mk S i)).val
  have hc : ∀ i i', c i = c i' ↔ (s i.val = s i'.val ∧ ∀ r, IsConj (R r i) (R r i')) := by
    intro i i'
    constructor
    · intro h
      have := (Fintype.equivFin (Quotient S)).injective (Fin.ext h)
      exact Quotient.exact this
    · intro h
      simp only [c]
      rw [Quotient.sound (s := S) h]
  -- a braid commuting with `N` respects the classes
  have pres : ∀ (h : BraidGroup n) (u : BraidGroup m), Out n m s h u → Commute h N →
      ∀ i, c (fp m u i) = c i := by
    intro h u hh hhN
    obtain ⟨A, hA⟩ := exists_rows hs hh
    have : ∀ i, c ((fp m u)⁻¹ i) = c i := by
      intro i
      rw [hc]
      have h₀ := size_fp hs hh i
      refine ⟨h₀, fun r => ?_⟩
      by_cases hi : s i.val = r
      · have h₁ := ((hR r i).1 hi).mul ((hA r i).1 hi)
        have h₂ := ((hA r i).1 hi).mul ((hR r ((fp m u)⁻¹ i)).1 (h₀.trans hi))
        rw [← hhN.eq] at h₁
        have h₃ := h₁.unique hs ((fp m u)⁻¹ i).isLt (by rw [h₀, hi]) h₂
        exact isConj_iff.mpr ⟨A r i, by rw [← h₃, mul_inv_cancel_right]⟩
      · rw [(hR r i).2 hi, (hR r _).2 (by rw [h₀]; exact hi)]
    intro i
    have := this (fp m u i)
    rwa [perm_inv_self, eq_comm] at this
  obtain ⟨g, hg, hgu⟩ := hcol c (pres a ua ha haN) (pres b ub hb hbN)
  have hg' : ∀ i, c ((fp m g)⁻¹ i) = c i := by
    intro i
    have := hg ((fp m g)⁻¹ i)
    rwa [perm_self_inv, eq_comm] at this
  -- lift the conjugating braid so that it commutes with `N`
  have ht : ∀ i, ∃ t : BraidGroup (s i), ∀ h : i < m,
      t * R (s i) ((fp m g)⁻¹ ⟨i, h⟩) * t⁻¹ = R (s i) ⟨i, h⟩ := by
    intro i
    by_cases h : i < m
    · obtain ⟨t, ht⟩ := isConj_iff.mp (((hc _ _).mp (hg' ⟨i, h⟩)).2 (s i))
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose t ht using ht
  obtain ⟨G, hG, hGr⟩ := exists_lift hs g (fun i hi => ((hc _ _).mp (hg ⟨i, hi⟩)).1) t
  have hGN : Commute G N := by
    have o₁ : Out n m s (G * N) g := by have := hG.mul hN; rwa [mul_one] at this
    have o₂ : Out n m s (N * G) g := by have := hN.mul hG; rwa [one_mul] at this
    refine eq_of_rows hs o₁ o₂ fun i hi => ?_
    let i' : Fin m := ⟨i, hi⟩
    have e : (pmn m g)⁻¹ i = ((fp m g)⁻¹ i').val := (fp_inv_val g i').symm
    have hsz : s ((fp m g)⁻¹ i').val = s i := ((hc _ _).mp (hg' i')).1
    refine ⟨t i * R (s i) ((fp m g)⁻¹ i'), ?_, ?_⟩
    · have := hGr i hi
      rw [e] at this ⊢
      exact this.mul ((hR _ _).1 hsz)
    · have h₁ : t i * R (s i) ((fp m g)⁻¹ i') = R (s i) i' * t i := by
        rw [← ht i hi, inv_mul_cancel_right]
      rw [h₁]
      exact ((hR _ i').1 rfl).mul (hGr i hi)
  have o : Out n m s (G * a * G⁻¹) ub := by
    rw [← hgu]; exact (hG.mul ha).mul hG.inv
  have hp : (G * a * G⁻¹) ^ k = b ^ k := by
    rw [conj_pow, (hcen G hGN).eq, mul_inv_cancel_right, hab]
  exact (isConj_iff.mpr ⟨G, rfl⟩).trans (same_outer hs IH o hb hp)

end MathlibExt.GroupTheory.BraidRoots.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MetaMathlibExt

/-! # Stirling-type recursion for mesh-pattern counts -/

/-- **Mesh-pattern match.** Let $\sigma$ be a permutation of $m$ elements, with positions numbered
$1, \dots, m$, let $p$ be the position of the largest value of $\sigma$, and let $r$ be a natural
number. A position $i$ is a mesh-pattern match of $\sigma$ with parameter $r$ when
$\sigma(t) < \sigma(i)$ for every position $t < i$ and at least $r - 1$ positions $t$ with
$i < t < p$ have $\sigma(t) > \sigma(i)$. -/
def MatchPred {m : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) : Prop :=
  ∃ maxIndex : Fin m,
    (∀ t : Fin m, σ t ≤ σ maxIndex) ∧
    r - 1 ≤ (Finset.univ.filter fun t : Fin m =>
      i < t ∧ t < maxIndex ∧ σ i < σ t).card ∧
    ∀ t : Fin m, t < i → σ t < σ i

/-- **Mesh-pattern zero condition.** Let $\sigma$ be a permutation of $m$ elements, with positions
numbered $1, \dots, m$, and let $r$ be a natural number. The zero condition holds for $\sigma$
with parameter $r$ when some position $p \ge r$ holds the largest value of $\sigma$. -/
def ZeroPred {m : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ maxIndex : Fin m,
    (∀ t : Fin m, σ t ≤ σ maxIndex) ∧ r ≤ maxIndex.val + 1

instance decMatchPred (m : ℕ) (r : ℕ) (σ : Equiv.Perm (Fin m)) :
    DecidablePred (MatchPred r σ) := by
  intro i
  unfold MatchPred
  infer_instance

instance decZeroPred (m : ℕ) (r : ℕ) (σ : Equiv.Perm (Fin m)) :
    Decidable (ZeroPred r σ) := by
  unfold ZeroPred
  infer_instance

/-- **Canonical mesh-pattern statistic.** Let $\sigma$ be a permutation of $m$ elements, with
positions numbered $1, \dots, m$, and let $r$ be a natural number. The statistic $N_r(\sigma)$ is
the number of mesh-pattern matches of $\sigma$ with parameter $r$, plus $1$ if the mesh-pattern
zero condition holds, that is, if the largest value of $\sigma$ sits at a position $p \ge r$. -/
def meshN {m : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter (MatchPred r σ)).card + if ZeroPred r σ then 1 else 0

/-- **Mesh-pattern counting polynomial.** For natural numbers $m$ and $r$, the polynomial
$P_{m,r}(X) \in \mathbb{N}[X]$ is the sum of $X^{N_r(\sigma)}$ over all permutations $\sigma$ of
$m$ elements, where $N_r(\sigma)$ is the canonical mesh-pattern statistic with parameter $r$. -/
noncomputable def PolyN : ℕ → ℕ → Polynomial ℕ := fun m r =>
  ∑ σ : Equiv.Perm (Fin m), (Polynomial.X : Polynomial ℕ) ^ meshN r σ

/-- Mirror of the `C` let-binding. -/
private noncomputable def CoefN : ℕ → ℕ → ℕ → ℕ := fun m r s => (PolyN m r).coeff s

/-- The maximizer of a permutation (as a function value) is unique. -/
private lemma maxUnique (m : ℕ) (σ : Equiv.Perm (Fin m)) (a b : Fin m)
    (ha : ∀ t : Fin m, σ t ≤ σ a) (hb : ∀ t : Fin m, σ t ≤ σ b) : a = b := by
  have h1 : σ b ≤ σ a := ha b
  have h2 : σ a ≤ σ b := hb a
  have heq : σ a = σ b := le_antisymm h2 h1
  exact σ.injective heq

/-- `zeroMatches` unfolds to a condition on any maximizer. -/
private lemma zero_of_max (m : ℕ) (r : ℕ) (σ : Equiv.Perm (Fin m))
    (M : Fin m) (hM : ∀ t : Fin m, σ t ≤ σ M) :
    ZeroPred r σ ↔ r ≤ M.val + 1 := by
  constructor
  · rintro ⟨a, ha, hr⟩
    have e : a = M := maxUnique m σ a M ha hM
    subst e
    exact hr
  · intro hr
    exact ⟨M, hM, hr⟩

/-- `isMeshMatch` unfolds to left-to-right-maximality plus a filter-card condition. -/
private lemma match_of_max (m : ℕ) (r : ℕ) (σ : Equiv.Perm (Fin m))
    (M : Fin m) (hM : ∀ t : Fin m, σ t ≤ σ M) (i : Fin m) :
    MatchPred r σ i ↔
      ((∀ t : Fin m, t < i → σ t < σ i) ∧
        r - 1 ≤ (Finset.univ.filter fun t : Fin m => i < t ∧ t < M ∧ σ i < σ t).card) := by
  constructor
  · rintro ⟨a, ha, hc, hl⟩
    have e : a = M := maxUnique m σ a M ha hM
    subst e
    exact ⟨hl, hc⟩
  · rintro ⟨hl, hc⟩
    exact ⟨M, hM, hc, hl⟩

/-- Vanishing lemma: if the max position is at most `k - 2`, the mesh count is zero. -/
private lemma vanish_meshN (m k : ℕ) (σ : Equiv.Perm (Fin m))
    (M : Fin m) (hM : ∀ t : Fin m, σ t ≤ σ M) (hMb : M.val + 2 ≤ k) :
    meshN k σ = 0 := by
  have hZ : ¬ ZeroPred k σ := by
    rw [zero_of_max m k σ M hM]
    omega
  have hN : ∀ i : Fin m, ¬ MatchPred k σ i := by
    intro i hi
    rw [match_of_max m k σ M hM i] at hi
    obtain ⟨-, hc⟩ := hi
    have hsub : Finset.univ.filter
        (fun t : Fin m => i < t ∧ t < M ∧ σ i < σ t) ⊆ Finset.Iio M := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_Iio]
      exact hx.2.1
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega
  have hfilter : Finset.univ.filter (MatchPred k σ) = ∅ :=
    Finset.filter_false_of_mem (fun x _ => hN x)
  unfold meshN
  simp [hfilter, hZ]

/-- Base case: if `1 < k`, then `PolyN (k - 1) k` is the constant `(k - 1)!`, because every
permutation of `Fin (k - 1)` has mesh count zero at `r = k`. -/
private lemma base_poly (k : ℕ) (hk : 1 < k) :
    PolyN (k - 1) k = Polynomial.C (Nat.factorial (k - 1)) := by
  have : NeZero (k - 1) := ⟨by omega⟩
  have hterm (σ : Equiv.Perm (Fin (k - 1))) : meshN k σ = 0 := by
    obtain ⟨M, hM⟩ := Finite.exists_max σ
    exact vanish_meshN (k - 1) k σ M hM (by omega)
  simp [PolyN, hterm, Fintype.card_perm]

/-- Coefficient recurrence at a positive index, from the polynomial recursion. -/
private lemma coeff_rec_succ (c j' : ℕ) (Q : Polynomial ℕ) :
    ((Polynomial.X + Polynomial.C c) * Q).coeff (j' + 1)
      = Q.coeff j' + c * Q.coeff (j' + 1) := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul]

/-- Coefficient recurrence at index zero, from the polynomial recursion. -/
private lemma coeff_rec_zero (c : ℕ) (Q : Polynomial ℕ) :
    ((Polynomial.X + Polynomial.C c) * Q).coeff 0 = c * Q.coeff 0 := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_C_mul, zero_add]

/-- Insertion map: plant value `0` at position `p`, shifting `τ` up by one elsewhere. This is the
inverse of Mathlib's `Equiv.Perm.decomposeFin'Symm p τ⁻¹`. -/
private noncomputable def Phi (t : ℕ) (p : Fin (t + 2)) (τ : Equiv.Perm (Fin (t + 1))) :
    Equiv.Perm (Fin (t + 2)) :=
  (Equiv.Perm.decomposeFin'Symm p τ⁻¹)⁻¹

/-- `Phi` sends the insertion position to `0`. -/
private lemma Phi_apply_p (t : ℕ) (p : Fin (t + 2)) (τ : Equiv.Perm (Fin (t + 1))) :
    Phi t p τ p = 0 :=
  Equiv.Perm.decomposeFin'Symm_symm_eq_zero p τ⁻¹

/-- `Phi` sends other positions to shifted values of `τ`. -/
private lemma Phi_apply_succAbove (t : ℕ) (p : Fin (t + 2)) (τ : Equiv.Perm (Fin (t + 1)))
    (j : Fin (t + 1)) : Phi t p τ (p.succAbove j) = (τ j).succ := by
  simpa [Phi] using Equiv.Perm.decomposeFin'Symm_symm_succAbove p τ⁻¹ (τ j)

/-- Reindex the counting polynomial along `Phi`. -/
private lemma poly_reindex (t k : ℕ) : PolyN (t + 2) k
    = ∑ τ : Equiv.Perm (Fin (t + 1)), ∑ p : Fin (t + 2),
      (Polynomial.X : Polynomial ℕ) ^ meshN k (Phi t p τ) := by
  rw [PolyN, ← (((Equiv.refl _).prodCongr (Equiv.inv _)).trans
    (Equiv.Perm.decomposeFin'.symm.trans (Equiv.inv _))).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- The position of the maximum value of `τ : S_{t+1}`, as `τ⁻¹(last)`. -/
private def maxPos (t : ℕ) (τ : Equiv.Perm (Fin (t + 1))) : Fin (t + 1) :=
  τ.symm (Fin.last t)

/-- `maxPos` indeed maximizes `τ`. -/
private lemma maxPos_max (t : ℕ) (τ : Equiv.Perm (Fin (t + 1))) (x : Fin (t + 1)) :
    τ x ≤ τ (maxPos t τ) := by
  simpa [maxPos] using Fin.le_last (τ x)

/-- The shifted max position maximizes `Phi`. -/
private lemma Phi_max (t : ℕ) (p : Fin (t + 2)) (τ : Equiv.Perm (Fin (t + 1))) :
    ∀ x : Fin (t + 2), Phi t p τ x ≤ Phi t p τ (p.succAbove (maxPos t τ)) := by
  simpa [Fin.forall_iff_succAbove p, Phi_apply_p, Phi_apply_succAbove] using maxPos_max t τ

/-- `MatchPred` transfers across the insertion at shifted positions. -/
private lemma Phi_match_transfer (t a : ℕ) (p : Fin (t + 2)) (τ : Equiv.Perm (Fin (t + 1)))
    (j : Fin (t + 1)) :
    MatchPred (a + 2) (Phi t p τ) (p.succAbove j) ↔ MatchPred (a + 2) τ j := by
  rw [match_of_max _ _ _ _ (Phi_max t p τ), match_of_max _ _ _ _ (maxPos_max t τ),
    Fin.forall_iff_succAbove p, Finset.card_filter, Fin.sum_univ_succAbove _ p,
    ← Finset.card_filter]
  simp [Phi_apply_p, Phi_apply_succAbove]

/-- `MatchPred` at the insertion point holds iff it is at the front with large max. -/
private lemma Phi_match_p (t a : ℕ) (p : Fin (t + 2)) (τ : Equiv.Perm (Fin (t + 1))) :
    MatchPred (a + 2) (Phi t p τ) p ↔ p = 0 ∧ a + 1 ≤ (maxPos t τ).val := by
  rw [match_of_max _ _ _ _ (Phi_max t p τ), Phi_apply_p]
  rcases (Fin.zero_le p).eq_or_lt with rfl | hp
  · rw [Finset.card_filter, Fin.sum_univ_succAbove _ 0, ← Finset.card_filter]
    simp only [Phi_apply_succAbove]
    simp [Finset.filter_gt_eq_Iio]
  · simp only [hp.ne', false_and, iff_false]
    exact fun h => Fin.not_lt_zero _ (h.1 0 hp)

/-- With `u` the max position of `τ`, the mesh count of `Phi t p τ` at `r = a + 2` is the number of
matches of `τ`, plus `1` if `p = 0` and `a + 1 ≤ u`, plus `1` if `a + 1 ≤ u` or both `a = u` and
`p ≤ a`. -/
private lemma meshN_Phi (t a : ℕ) (p : Fin (t + 2)) (τ : Equiv.Perm (Fin (t + 1))) :
    meshN (a + 2) (Phi t p τ) = (Finset.univ.filter (MatchPred (a + 2) τ)).card
      + (if p = 0 ∧ a + 1 ≤ (maxPos t τ).val then 1 else 0)
      + (if a + 1 ≤ (maxPos t τ).val ∨ a = (maxPos t τ).val ∧ p.val ≤ a then 1 else 0) := by
  have hz : ZeroPred (a + 2) (Phi t p τ) ↔
      a + 1 ≤ (maxPos t τ).val ∨ a = (maxPos t τ).val ∧ p.val ≤ a := by
    rw [zero_of_max _ _ _ _ (Phi_max t p τ), Fin.succAbove]
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  rw [meshN, Finset.card_filter, Fin.sum_univ_succAbove _ p, ← Finset.card_filter]
  simp [hz, Phi_match_p, Phi_match_transfer, add_comm]

/-- Let `M` be an additive commutative monoid and `g : ℕ → M`. The sum of `g (maxPos t τ)` over all
permutations `τ` of `Fin (t + 1)` is `t! • ∑ u ∈ range (t + 1), g u`, since each `u ≤ t` is the max
position of exactly `t!` permutations. -/
private lemma sum_maxPos {M : Type*} [AddCommMonoid M] (t : ℕ) (g : ℕ → M) :
    ∑ τ : Equiv.Perm (Fin (t + 1)), g (maxPos t τ)
      = Nat.factorial t • ∑ u ∈ Finset.range (t + 1), g u := by
  rw [← ((Equiv.Perm.decomposeFin.symm.trans (Equiv.mulRight (Equiv.swap 0 (Fin.last t)))).trans
    (Equiv.inv _)).sum_comp, Fintype.sum_prod_type, Finset.sum_range, Finset.smul_sum]
  simp [maxPos, Fintype.card_perm, Equiv.Perm.inv_def, Equiv.Perm.mul_def]

/-- Let `a ≤ t`. The sum over `u ≤ a` of `∑ p : Fin (t + 2), if a = u ∧ p ≤ a then X else 1` equals
the sum over `u ≤ a` of `X + (t + 1)`. -/
private lemma sum_low (t a : ℕ) (h : a ≤ t) :
    ∑ u ∈ Finset.range (t + 1), (if u ≤ a then ∑ p : Fin (t + 2),
        (if a = u ∧ p.val ≤ a then (Polynomial.X : Polynomial ℕ) else 1) else 0)
      = ∑ u ∈ Finset.range (t + 1),
        if u ≤ a then Polynomial.X + Polynomial.C (t + 1) else 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  have hr : (Finset.range (a + s + 1)).filter (· ≤ a) = Finset.range (a + 1) := by
    grind
  have hp : ∑ p : Fin (a + s + 2), (if p.val ≤ a then (Polynomial.X : Polynomial ℕ) else 1)
      = ((a : Polynomial ℕ) + 1) * Polynomial.X + ((s : Polynomial ℕ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range fun p => if p ≤ a then (Polynomial.X : Polynomial ℕ) else 1,
      show a + s + 2 = (a + 1) + (s + 1) by omega, Finset.sum_range_add,
      Finset.sum_congr rfl fun u hu => ite_eq_left (Finset.mem_range_succ_iff.mp hu)]
    simp [Nat.add_assoc]
  have hu : ∀ u ∈ Finset.range a, ∑ p : Fin (a + s + 2),
      (if a = u ∧ p.val ≤ a then (Polynomial.X : Polynomial ℕ) else 1) = a + s + 2 :=
    fun u hu => by simp [(Finset.mem_range.mp hu).ne']
  rw [← Finset.sum_filter, ← Finset.sum_filter, hr, Finset.sum_range_succ, Finset.sum_congr rfl hu]
  simp [hp]
  ring

/-- The Stirling-type recursion for the counting polynomial (main step): if `a ≤ t`, then
`PolyN (t + 2) (a + 2) = (X + (t + 1)) * PolyN (t + 1) (a + 2)`. -/
private lemma poly_rec (t a : ℕ) (h : a ≤ t) : PolyN (t + 2) (a + 2)
    = (Polynomial.X + Polynomial.C (t + 1)) * PolyN (t + 1) (a + 2) := by
  -- Add to both sides a sum over `τ` with `maxPos t τ ≤ a`, rewrite it on the right by `sum_low`,
  -- and compare the two sides one `τ` at a time.
  refine add_right_cancel (b := ∑ τ : Equiv.Perm (Fin (t + 1)),
    if (maxPos t τ).val ≤ a then Polynomial.X + Polynomial.C (t + 1) else 0) ?_
  conv_rhs => rw [sum_maxPos t fun u => if u ≤ a then Polynomial.X + Polynomial.C (t + 1) else 0,
    ← sum_low t a h, ← sum_maxPos]
  rw [poly_reindex, PolyN, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hu : (maxPos t τ).val ≤ a
  · have h0 : meshN (a + 2) τ = 0 := vanish_meshN _ _ _ _ (maxPos_max t τ) (by omega)
    have h1 : (Finset.univ.filter (MatchPred (a + 2) τ)).card = 0 := by
      unfold meshN at h0
      omega
    simp [meshN_Phi, h0, h1, hu, hu.not_gt, add_comm]
  · have hz : ZeroPred (a + 2) τ := (zero_of_max _ _ _ _ (maxPos_max t τ)).2 (by omega)
    have h1 : meshN (a + 2) τ = (Finset.univ.filter (MatchPred (a + 2) τ)).card + 1 := by
      simp [meshN, hz]
    rw [Fin.sum_univ_succ]
    simp [meshN_Phi, h1, hu, not_le.mp hu]
    ring

/--
**Stirling-type recursion for the mesh-pattern counting polynomial.** Let $1 < k \le n$ and
$j > 0$. For a permutation $\sigma$ of $m$ elements, with positions numbered $1, \dots, m$, let
$p$ be the position of its largest value and let $N_r(\sigma)$ be the number of positions $i$
such that $\sigma(t) < \sigma(i)$ for all $t < i$ and at least $r - 1$ positions $t$ with
$i < t < p$ have $\sigma(t) > \sigma(i)$, plus $1$ if $p \ge r$. Let $P_{m,r}(X) \in \mathbb{N}[X]$
be the sum of $X^{N_r(\sigma)}$ over all permutations $\sigma$ of $m$ elements, and let
$c_{m,r}(s)$ be its coefficient of $X^s$. Then
$c_{n,k}(j) = (n-1)\,c_{n-1,k}(j) + c_{n-1,k}(j-1)$,
$P_{n,k}(X) = (X + n - 1)\,P_{n-1,k}(X)$, $c_{n,k}(0) = (n-1)\,c_{n-1,k}(0)$, and
$P_{k-1,k}(X) = (k-1)!$.

Source: Matt Davis, "Quadrant Marked Mesh Patterns and the r-Stirling Numbers," Journal
of Integer Sequences 18 (2015), Article 15.10.1, Theorem (label `thm:main`), line 175,
<https://cs.uwaterloo.ca/journals/JIS/VOL18/Davis/davis3.tex>.

Proves `Wanted` entry `meshPatternCount_stirlingRecursion`.
-/
theorem meshPatternCount_stirlingRecursion
    (k n j : ℕ) (hk : 1 < k) (hn : k ≤ n) (hj : 0 < j) :
    let isMeshMatch : {m : ℕ} → ℕ → Equiv.Perm (Fin m) → Fin m → Prop :=
      fun {m} r σ i =>
        ∃ maxIndex : Fin m,
          (∀ t : Fin m, σ t ≤ σ maxIndex) ∧
          r - 1 ≤ (Finset.univ.filter fun t : Fin m =>
            i < t ∧ t < maxIndex ∧ σ i < σ t).card ∧
          ∀ t : Fin m, t < i → σ t < σ i
    let zeroMatches : {m : ℕ} → ℕ → Equiv.Perm (Fin m) → Prop :=
      fun {m} r σ =>
        ∃ maxIndex : Fin m,
          (∀ t : Fin m, σ t ≤ σ maxIndex) ∧ r ≤ maxIndex.val + 1
    let meshCount : {m : ℕ} → ℕ → Equiv.Perm (Fin m) → ℕ :=
      fun {_m} r σ =>
        (Finset.univ.filter (isMeshMatch r σ)).card + if zeroMatches r σ then 1 else 0
    let P : ℕ → ℕ → Polynomial ℕ := fun m r =>
      ∑ σ : Equiv.Perm (Fin m), Polynomial.X ^ meshCount r σ
    let C : ℕ → ℕ → ℕ → ℕ := fun m r s => (P m r).coeff s
    C n k j = (n - 1) * C (n - 1) k j + C (n - 1) k (j - 1) ∧
      P n k = (Polynomial.X + Polynomial.C (n - 1)) * P (n - 1) k ∧
      C n k 0 = (n - 1) * C (n - 1) k 0 ∧
      P (k - 1) k = Polynomial.C (Nat.factorial (k - 1)) := by
  intro isMeshMatch zeroMatches meshCount P C
  have hM : ∀ {m : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m),
      isMeshMatch r σ i = MatchPred r σ i := fun _ _ _ => rfl
  have hZ : ∀ {m : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin m)),
      zeroMatches r σ = ZeroPred r σ := fun _ _ => rfl
  have hmesh : ∀ {m : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin m)),
      meshCount r σ = meshN r σ := fun _ _ => rfl
  have hP : ∀ (m r : ℕ), P m r = PolyN m r := fun _ _ => rfl
  have hC : ∀ (m r s : ℕ), C m r s = CoefN m r s := fun _ _ _ => rfl
  simp only [hP, hC]
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₀ ≠ 0)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [add_comm (2 : ℕ) a]
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hRec : PolyN (t.succ.succ) (a + 2)
      = (Polynomial.X + Polynomial.C (t.succ.succ - 1))
        * PolyN (t.succ.succ - 1) (a + 2) :=
    poly_rec t a (by omega)
  rw [Nat.succ_eq_add_one j', Nat.add_sub_cancel]
  refine ⟨?_, hRec, ?_, base_poly (a + 2) (by omega)⟩
  · unfold CoefN
    rw [hRec, coeff_rec_succ]
    exact add_comm _ _
  · unfold CoefN
    rw [hRec]
    exact coeff_rec_zero _ _

end MetaMathlibExt
end

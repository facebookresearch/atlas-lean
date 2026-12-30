/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# A hereditarily just infinite group that is not linear (Kourovka Notebook Problem 15.18(b))

Some finitely generated hereditarily just infinite group has no injective homomorphism to
`GLₙ(K)`, for any field `K` and any `n`: `fgHereditarilyJustInfiniteIsLinear_refuted`.

Here a group is hereditarily just infinite if it is infinite and residually finite and each of its
nontrivial normal subgroups is just infinite. That the group is infinite is part of the definition,
because the trivial group has no nontrivial normal subgroup. Linear means a faithful representation
in `GLₙ(K)` for a field `K : Type`; a finitely generated linear group needs only a countable field.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 15.18 (L. Bartholdi, R. I.
Grigorchuk, Z. Šunić) (not read; unverified). UnsolvedMath record UM-00701106 (`KOU-15.18`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. The proof is derived here.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.HereditarilyJustInfiniteGroupsKourovka15Problem18Wanted

/-- **Just infinite groups.** A group $G$ is just infinite if it is infinite and every nontrivial
normal subgroup of $G$ has finite index in $G$. -/
def IsJustInfinite (G : Type*) [Group G] : Prop :=
  Infinite G ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N.FiniteIndex

/-- **Residually finite groups.** A group $G$ is residually finite if every element $g \ne 1$ of
$G$ lies outside some normal subgroup of finite index in $G$. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N

/-- **Hereditarily just infinite groups.** A group $G$ is hereditarily just infinite (in the
sense of Kourovka 15.18) if it is infinite, residually finite, and every nontrivial normal
subgroup of $G$, viewed as a group in its own right, is just infinite. -/
def IsHereditarilyJustInfinite (G : Type*) [Group G] : Prop :=
  Infinite G ∧ IsResiduallyFinite G ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → IsJustInfinite N

/-- **Kourovka 15.18(b): linearity of hereditarily just infinite groups.** The proposition that
every finitely generated hereditarily just infinite group $G$ is linear, i.e. that there are a
field $K$, a natural number $n$ and an injective group homomorphism $G \to \mathrm{GL}_n(K)$. -/
def fgHereditarilyJustInfiniteIsLinear : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → IsHereditarilyJustInfinite G →
    ∃ (K : Type) (_ : Field K) (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K),
      Function.Injective ρ

/-! ### Windows of the parity word -/

section windows

/-- The letter at `n`: whether the exponent of `2` in `n` is even. -/
private def letter (n : ℤ) : Prop := Even (padicValInt 2 n)

/-- The windows of length `m` at `p` and `q` agree. -/
private def SameWindow (p q m : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < m → (letter (p + i) ↔ letter (q + i))

private theorem SameWindow.refl (p m : ℤ) : SameWindow p p m := fun _ _ _ ↦ Iff.rfl

private theorem SameWindow.symm {p q m : ℤ} (h : SameWindow p q m) : SameWindow q p m :=
  fun i h0 h1 ↦ (h i h0 h1).symm

private theorem SameWindow.trans {p q r m : ℤ} (h : SameWindow p q m) (h' : SameWindow q r m) :
    SameWindow p r m :=
  fun i h0 h1 ↦ (h i h0 h1).trans (h' i h0 h1)

private theorem SameWindow.mono {p q m m' : ℤ} (h : SameWindow p q m) (hm : m' ≤ m) :
    SameWindow p q m' :=
  fun i h0 h1 ↦ h i h0 (by lia)

private theorem SameWindow.shift {p q m : ℤ} (h : SameWindow p q m) (j m' : ℤ) (hj : 0 ≤ j)
    (hm : j + m' ≤ m) : SameWindow (p + j) (q + j) m' := fun i h0 h1 ↦ by
  have := h (j + i) (by lia) (by lia)
  rwa [← add_assoc, ← add_assoc] at this

private theorem SameWindow.append {p q a b : ℤ} (h : SameWindow p q a)
    (h' : SameWindow (p + a) (q + a) b) : SameWindow p q (a + b) := fun i h0 h1 ↦ by
  by_cases hi : i < a
  · exact h i h0 hi
  · have := h' (i - a) (by lia) (by lia)
    rwa [show p + a + (i - a) = p + i by ring, show q + a + (i - a) = q + i by ring] at this

private theorem two_pow_dvd_iff {k : ℕ} {a : ℤ} (ha : a ≠ 0) :
    (2 : ℤ) ^ k ∣ a ↔ k ≤ padicValInt 2 a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := padicValInt_dvd_iff (p := 2) k a
  push_cast at h
  rw [h, or_iff_right ha]

private theorem valuation_eq {v : ℕ} {a : ℤ} (h1 : (2 : ℤ) ^ v ∣ a) (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ a) :
    padicValInt 2 a = v := by
  have ha : a ≠ 0 := fun h0 ↦ h2 (h0 ▸ dvd_zero _)
  rw [two_pow_dvd_iff ha] at h1 h2
  lia

/-- Integers congruent modulo a power of two that does not divide them have the same valuation. -/
private theorem valuation_eq_of_dvd_sub {k : ℕ} {a b : ℤ} (ha : ¬ (2 : ℤ) ^ k ∣ a)
    (h : (2 : ℤ) ^ k ∣ a - b) : padicValInt 2 a = padicValInt 2 b := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ dvd_zero _)
  have hk : padicValInt 2 a + 1 ≤ k := by
    by_contra hcon
    exact ha ((two_pow_dvd_iff ha0).2 (by lia))
  refine (valuation_eq ?_ fun h' ↦ ?_).symm
  · exact (dvd_sub_right ((two_pow_dvd_iff ha0).2 le_rfl)).1 ((pow_dvd_pow 2 (by lia)).trans h)
  · have := (two_pow_dvd_iff ha0).1 ((dvd_sub_left h').1 ((pow_dvd_pow 2 hk).trans h))
    lia

/-- The positions of two equal long windows are congruent modulo a power of two. -/
private theorem SameWindow.dvd_sub {k : ℕ} {p q m : ℤ} (h : SameWindow p q m)
    (hm : (2 : ℤ) ^ (k + 1) ≤ m) : (2 : ℤ) ^ k ∣ p - q := by
  by_contra hd
  have hd0 : p - q ≠ 0 := fun h0 ↦ hd (h0 ▸ dvd_zero _)
  obtain ⟨v, hv⟩ : ∃ v, v = padicValInt 2 (p - q) := ⟨_, rfl⟩
  have hvk : v < k := by
    by_contra hcon
    exact hd ((two_pow_dvd_iff hd0).2 (by lia))
  have hvd : (2 : ℤ) ^ v ∣ p - q := (two_pow_dvd_iff hd0).2 hv.le
  have hvd' : ¬ (2 : ℤ) ^ (v + 1) ∣ p - q := fun h' ↦ by
    have := (two_pow_dvd_iff hd0).1 h'
    lia
  -- choose `i` with `p + i ≡ 2 ^ (v + 1)` modulo `2 ^ (v + 2)`
  have hpos : (0 : ℤ) < 2 ^ (v + 2) := by positivity
  obtain ⟨i, hi⟩ : ∃ i, i = (2 ^ (v + 1) - p) % (2 : ℤ) ^ (v + 2) := ⟨_, rfl⟩
  have hi0 : 0 ≤ i := hi ▸ Int.emod_nonneg _ hpos.ne'
  have hi1 : i < 2 ^ (v + 2) := hi ▸ Int.emod_lt_of_pos _ hpos
  have hle : (2 : ℤ) ^ (v + 2) ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by lia)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, p + i = 2 ^ (v + 1) * (1 - 2 * c) := by
    have h1 := Int.emod_add_mul_ediv (2 ^ (v + 1) - p) ((2 : ℤ) ^ (v + 2))
    rw [← hi, pow_succ (2 : ℤ) (v + 1)] at h1
    exact ⟨(2 ^ (v + 1) - p) / (2 ^ (v + 1) * 2), by linarith⟩
  have hp : padicValInt 2 (p + i) = v + 1 := by
    refine valuation_eq ⟨_, hc⟩ ?_
    rw [hc, pow_succ (2 : ℤ) (v + 1), mul_dvd_mul_iff_left (by positivity)]
    lia
  have hq : padicValInt 2 (q + i) = v := by
    have e : q + i = 2 ^ (v + 1) * (1 - 2 * c) - (p - q) := by linarith
    rw [e]
    refine valuation_eq (_root_.dvd_sub ((pow_dvd_pow 2 (by lia)).mul_right _) hvd) fun h' ↦ ?_
    exact hvd' ((dvd_sub_right (Dvd.intro _ rfl)).1 h')
  have h1 := h i hi0 (by lia)
  rw [letter, letter, hp, hq, Nat.even_add_one] at h1
  tauto

/-- Every window occurs along a whole residue class modulo a power of two. -/
private theorem exists_recurrent (n m : ℤ) : ∃ (n' : ℤ) (k : ℕ), SameWindow n' n m ∧
    ∀ p : ℤ, (2 : ℤ) ^ k ∣ p - n' → SameWindow p n' m := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (|n| + |m|) (by norm_num : (1 : ℤ) < 2)
  -- shift the window by a large even power of two
  obtain ⟨e, he, heven⟩ : ∃ e : ℕ, |n| + |m| < (2 : ℤ) ^ e ∧ Even e :=
    ⟨2 * K, hK.trans_le (pow_le_pow_right₀ (by norm_num) (by lia)), even_two_mul K⟩
  have hbound : ∀ i : ℤ, 0 ≤ i → i < m → |n + i| < 2 ^ e := fun i h0 h1 ↦
    lt_of_le_of_lt ((abs_add_le _ _).trans
      (add_le_add_right (abs_le_abs_of_nonneg h0 h1.le) _)) he
  refine ⟨n + 2 ^ e, e + 1, fun i h0 h1 ↦ ?_, fun p hp i h0 h1 ↦ ?_⟩
  · rw [letter, letter]
    by_cases hz : n + i = 0
    · have e2 : padicValInt 2 ((2 : ℤ) ^ e) = e := by
        refine valuation_eq dvd_rfl fun h' ↦ ?_
        have h2 := Int.le_of_dvd (by positivity) h'
        rw [pow_succ] at h2
        have : (0 : ℤ) < 2 ^ e := by positivity
        lia
      rw [show n + 2 ^ e + i = 2 ^ e by linarith, hz, e2, padicValInt.zero]
      simp [heven]
    · have h2 : ¬ (2 : ℤ) ^ e ∣ n + i := fun h' ↦
        (hbound i h0 h1).not_ge (Int.le_of_dvd (abs_pos.2 hz) ((dvd_abs _ _).2 h'))
      rw [valuation_eq_of_dvd_sub h2 (b := n + 2 ^ e + i) ⟨-1, by ring⟩]
  · rw [letter, letter]
    have h2 := abs_lt.1 (hbound i h0 h1)
    have h3 : ¬ (2 : ℤ) ^ (e + 1) ∣ n + 2 ^ e + i := fun h' ↦ by
      have h4 := Int.le_of_dvd (by lia) h'
      rw [pow_succ] at h4
      lia
    rw [valuation_eq_of_dvd_sub h3 (b := p + i)]
    rw [show n + 2 ^ e + i - (p + i) = -(p - (n + 2 ^ e)) by ring]
    exact dvd_neg.2 hp

end windows

/-! ### The ring of banded window-invariant matrices -/

section ring

open Finset

/-- Upper triangular matrices over `𝔽₂` with rows and columns indexed by the integers. -/
private abbrev UpperMatrix := IncidenceAlgebra (ZMod 2) ℤ

private theorem mul_apply_add (a b : UpperMatrix) (p m : ℤ) :
    (a * b) p (p + m) = ∑ i ∈ Icc 0 m, a p (p + i) * b (p + i) (p + m) := by
  rw [IncidenceAlgebra.mul_apply]
  refine (sum_bij (fun i _ ↦ p + i) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro i hi; rw [mem_Icc] at hi ⊢; lia
  · intro i _ j _ h; simpa using h
  · intro x hx; rw [mem_Icc] at hx; exact ⟨x - p, by rw [mem_Icc]; lia, by ring⟩

/-- The matrices with nonzero entries in finitely many diagonals only, whose entry at `(p, p + m)`
depends only on the window of length `m` at `p`. -/
private def windowRing : Subring UpperMatrix where
  carrier := {a | (∃ M : ℤ, ∀ p q, a p q ≠ 0 → q - p ≤ M) ∧
    ∀ p p' m, SameWindow p p' m → a p (p + m) = a p' (p' + m)}
  mul_mem' := by
    rintro a b ⟨⟨M, hM⟩, ha⟩ ⟨⟨M', hM'⟩, hb⟩
    refine ⟨⟨M + M', fun p q h ↦ ?_⟩, fun p p' m h ↦ ?_⟩
    · rw [IncidenceAlgebra.mul_apply] at h
      obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero h
      have h1 := hM p x (left_ne_zero_of_mul hx)
      have h2 := hM' x q (right_ne_zero_of_mul hx)
      lia
    · rw [mul_apply_add, mul_apply_add]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_Icc] at hi
      have h1 := hb (p + i) (p' + i) (m - i) (h.shift i (m - i) hi.1 (by lia))
      rw [show p + i + (m - i) = p + m by ring, show p' + i + (m - i) = p' + m by ring] at h1
      rw [ha p p' i (h.mono hi.2), h1]
  one_mem' := by
    refine ⟨⟨0, fun p q h ↦ ?_⟩, fun p p' m _ ↦ ?_⟩
    · rw [IncidenceAlgebra.one_apply] at h
      by_contra hcon
      exact h (ite_eq_right (by lia))
    · rw [IncidenceAlgebra.one_apply, IncidenceAlgebra.one_apply]
      simp
  add_mem' := by
    rintro a b ⟨⟨M, hM⟩, ha⟩ ⟨⟨M', hM'⟩, hb⟩
    refine ⟨⟨max M M', fun p q h ↦ ?_⟩, fun p p' m h ↦ ?_⟩
    · rw [IncidenceAlgebra.add_apply] at h
      by_cases h0 : a p q = 0
      · rw [h0, zero_add] at h
        exact (hM' p q h).trans (le_max_right _ _)
      · exact (hM p q h0).trans (le_max_left _ _)
    · rw [IncidenceAlgebra.add_apply, IncidenceAlgebra.add_apply, ha _ _ _ h, hb _ _ _ h]
  zero_mem' := ⟨⟨0, fun p q h ↦ absurd rfl h⟩, fun _ _ _ _ ↦ rfl⟩
  neg_mem' := by
    rintro a ⟨⟨M, hM⟩, ha⟩
    refine ⟨⟨M, fun p q h ↦ hM p q fun h0 ↦ h ?_⟩, fun p p' m h ↦ ?_⟩
    · rw [IncidenceAlgebra.neg_apply, h0, neg_zero]
    · rw [IncidenceAlgebra.neg_apply, IncidenceAlgebra.neg_apply, ha _ _ _ h]

private theorem windowRing_ext {a b : windowRing}
    (h : ∀ p q, (a : UpperMatrix) p q = (b : UpperMatrix) p q) : a = b :=
  Subtype.ext (IncidenceAlgebra.ext fun p q _ ↦ h p q)

private theorem zero_of_lt (a : windowRing) {p q : ℤ} (h : q < p) : (a : UpperMatrix) p q = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le (by lia) _

private theorem exists_entry_ne_zero {a : windowRing} (h : a ≠ 0) :
    ∃ p q, (a : UpperMatrix) p q ≠ 0 := by
  by_contra! hcon
  exact h (windowRing_ext fun p q ↦ hcon p q)

private theorem two_eq_zero : (2 : windowRing) = 0 :=
  one_add_one_eq_two.symm.trans
    (windowRing_ext fun p q ↦ CharTwo.add_self_eq_zero ((1 : UpperMatrix) p q))

/-- The ideal of the matrices whose nonzero entries lie at distance at least `m` from the
diagonal. -/
private def level (m : ℕ) : AddSubgroup windowRing where
  carrier := {a | ∀ p q, (a : UpperMatrix) p q ≠ 0 → (m : ℤ) ≤ q - p}
  add_mem' := by
    intro a b ha hb p q h
    by_cases h0 : (a : UpperMatrix) p q = 0
    · refine hb p q fun h1 ↦ h ?_
      change (a : UpperMatrix) p q + (b : UpperMatrix) p q = 0
      rw [h0, h1, add_zero]
    · exact ha p q h0
  zero_mem' := fun p q h ↦ absurd rfl h
  neg_mem' := by
    intro a ha p q h
    refine ha p q fun h0 ↦ h ?_
    change - (a : UpperMatrix) p q = 0
    rw [h0, neg_zero]

private theorem level_anti {m n : ℕ} (h : m ≤ n) : level n ≤ level m := fun a ha p q h0 ↦ by
  have := ha p q h0
  lia

private theorem mem_level_zero (a : windowRing) : a ∈ level 0 := fun p q h ↦ by
  by_contra hcon
  exact h (zero_of_lt a (by push_cast at hcon; lia))

private theorem mul_mem_level {m n : ℕ} {a b : windowRing} (ha : a ∈ level m) (hb : b ∈ level n) :
    a * b ∈ level (m + n) := by
  intro p q h
  change ((a : UpperMatrix) * (b : UpperMatrix)) p q ≠ 0 at h
  rw [IncidenceAlgebra.mul_apply] at h
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := ha p x (left_ne_zero_of_mul hx)
  have h2 := hb x q (right_ne_zero_of_mul hx)
  push_cast; lia

private theorem eq_zero_of_mem_level {a : windowRing} (h : ∀ m, a ∈ level m) : a = 0 := by
  refine windowRing_ext fun p q ↦ ?_
  by_contra h0
  have := h ((q - p).toNat + 1) p q h0
  push_cast at this
  lia

open Classical in
/-- The matrix with entry `1` at `(p, p + m)` for each position `p` where the window of length `m`
is the window at `n`, and with all other entries `0`. -/
private noncomputable def word (n m : ℤ) : windowRing :=
  ⟨⟨fun p q ↦ if q = p + m ∧ 0 ≤ m ∧ SameWindow p n m then 1 else 0, fun p q h ↦
      ite_eq_right fun h' ↦ h (by lia)⟩, by
    refine ⟨⟨m, fun p q h ↦ ?_⟩, fun p p' m' h ↦ ?_⟩
    · by_contra hcon
      exact h (ite_eq_right fun h' ↦ hcon (by lia))
    · change (if p + m' = p + m ∧ 0 ≤ m ∧ SameWindow p n m then (1 : ZMod 2) else 0) =
        if p' + m' = p' + m ∧ 0 ≤ m ∧ SameWindow p' n m then 1 else 0
      by_cases hm : m' = m
      · subst hm
        have : SameWindow p n m' ↔ SameWindow p' n m' := ⟨h.symm.trans, h.trans⟩
        simp [this]
      · rw [ite_eq_right (by lia), ite_eq_right (by lia)]⟩

open Classical in
private theorem word_apply (n m p q : ℤ) : (word n m : UpperMatrix) p q =
    if q = p + m ∧ 0 ≤ m ∧ SameWindow p n m then 1 else 0 := rfl

open Classical in
private theorem word_mul_apply (n : ℤ) {m : ℤ} (hm : 0 ≤ m) (a : windowRing) (p q : ℤ) :
    ((word n m * a : windowRing) : UpperMatrix) p q =
      if SameWindow p n m then (a : UpperMatrix) (p + m) q else 0 := by
  change ((word n m : UpperMatrix) * (a : UpperMatrix)) p q = _
  rw [IncidenceAlgebra.mul_apply]
  by_cases hq : p + m ≤ q
  · rw [sum_eq_single_of_mem (p + m) (mem_Icc.2 ⟨by lia, hq⟩) fun x _ hx ↦ by
      rw [word_apply, ite_eq_right (by tauto), zero_mul], word_apply]
    by_cases h : SameWindow p n m
    · rw [ite_eq_left ⟨rfl, hm, h⟩, ite_eq_left h, one_mul]
    · rw [ite_eq_right fun h' ↦ h h'.2.2, ite_eq_right h, zero_mul]
  · rw [zero_of_lt a (by lia), ite_self]
    refine sum_eq_zero fun x hx ↦ ?_
    rw [mem_Icc] at hx
    rw [word_apply, ite_eq_right (by lia), zero_mul]

open Classical in
private theorem mul_word_apply (n : ℤ) {m : ℤ} (hm : 0 ≤ m) (a : windowRing) (p q : ℤ) :
    ((a * word n m : windowRing) : UpperMatrix) p q =
      if SameWindow (q - m) n m then (a : UpperMatrix) p (q - m) else 0 := by
  change ((a : UpperMatrix) * (word n m : UpperMatrix)) p q = _
  rw [IncidenceAlgebra.mul_apply]
  by_cases hq : p ≤ q - m
  · rw [sum_eq_single_of_mem (q - m) (mem_Icc.2 ⟨hq, by lia⟩) fun x _ hx ↦ by
      rw [word_apply, ite_eq_right (by lia), mul_zero], word_apply]
    by_cases h : SameWindow (q - m) n m
    · rw [ite_eq_left ⟨by ring, hm, h⟩, ite_eq_left h, mul_one]
    · rw [ite_eq_right fun h' ↦ h h'.2.2, ite_eq_right h, mul_zero]
  · rw [zero_of_lt a (by lia), ite_self]
    refine sum_eq_zero fun x hx ↦ ?_
    rw [mem_Icc] at hx
    rw [word_apply, ite_eq_right (by lia), mul_zero]

private theorem word_mem_level {n m : ℤ} {c : ℕ} (h : (c : ℤ) ≤ m) : word n m ∈ level c := by
  classical
  intro p q h0
  by_contra hcon
  exact h0 (by rw [word_apply]; exact ite_eq_right fun h' ↦ hcon (by lia))

open Classical in
private theorem word_apply_self {n m : ℤ} (hm : 0 ≤ m) :
    (word n m : UpperMatrix) n (n + m) = 1 := by
  rw [word_apply, ite_eq_left ⟨rfl, hm, .refl _ _⟩]

private theorem word_ne_zero {n m : ℤ} (hm : 0 ≤ m) : word n m ≠ 0 := fun h ↦ by
  have h1 := word_apply_self (n := n) hm
  rw [h] at h1
  exact zero_ne_one h1

private theorem word_congr {n n' m : ℤ} (h : SameWindow n n' m) : word n m = word n' m := by
  classical
  refine windowRing_ext fun p q ↦ ?_
  have : SameWindow p n m ↔ SameWindow p n' m := ⟨fun h' ↦ h'.trans h, fun h' ↦ h'.trans h.symm⟩
  rw [word_apply, word_apply]
  exact ite_congr (by rw [this]) (fun _ ↦ rfl) fun _ ↦ rfl

private theorem word_mul_word (n : ℤ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    word n a * word (n + a) b = word n (a + b) := by
  classical
  refine windowRing_ext fun p q ↦ ?_
  rw [word_mul_apply _ ha, word_apply, word_apply]
  by_cases h : SameWindow p n (a + b)
  · rw [ite_eq_left (h.mono (by lia))]
    have := h.shift a b ha (by lia)
    by_cases hq : q = p + (a + b)
    · rw [ite_eq_left ⟨by lia, hb, this⟩, ite_eq_left ⟨hq, by lia, h⟩]
    · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  · rw [ite_eq_right (c := q = p + (a + b) ∧ 0 ≤ a + b ∧ SameWindow p n (a + b)) (by tauto)]
    split_ifs with h1 h2
    · exact absurd (h1.append h2.2.2) h
    · rfl
    · rfl

/-- The window of length `m` at `n`. -/
private def window (m : ℕ) (n : ℤ) (i : Fin m) : Prop := letter (n + i)

private theorem window_eq_iff {m : ℕ} {n n' : ℤ} :
    window m n = window m n' ↔ SameWindow n n' m := by
  constructor
  · intro h i h0 h1
    have := congrFun h ⟨i.toNat, by lia⟩
    simp only [window, Int.toNat_of_nonneg h0] at this
    exact iff_of_eq this
  · intro h
    funext i
    exact propext (h i (by lia) (by exact_mod_cast i.2))

/-- A position where a given window occurs, if there is one. -/
private noncomputable def position (m : ℕ) (v : Fin m → Prop) : ℤ :=
  Classical.epsilon fun n ↦ window m n = v

private theorem sameWindow_position (m : ℕ) (n : ℤ) : SameWindow (position m (window m n)) n m := by
  rw [← window_eq_iff]
  exact Classical.epsilon_spec (p := fun n' ↦ window m n' = window m n) ⟨n, rfl⟩

private theorem finite_words (m : ℕ) : (Set.range fun n : ℤ ↦ word n m).Finite := by
  refine (Set.finite_range fun v : Fin m → Prop ↦ word (position m v) m).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨window m n, word_congr (sameWindow_position m n)⟩

/-- Every element of `level c` is a sum of words of length at least `c`. -/
private theorem mem_closure_words {c : ℕ} {a : windowRing} (ha : a ∈ level c) :
    a ∈ AddSubgroup.closure {x | ∃ (n : ℤ) (m : ℕ), c ≤ m ∧ x = word n m} := by
  classical
  obtain ⟨M, hM⟩ := a.2.1
  let f : ℕ → windowRing := fun m ↦ ∑ v : Fin m → Prop,
    if window m (position m v) = v ∧ (a : UpperMatrix) (position m v) (position m v + m) ≠ 0 then
      word (position m v) m else 0
  let entry (p q : ℤ) : windowRing →+ ZMod 2 :=
    { toFun a := (a : UpperMatrix) p q, map_zero' := rfl, map_add' _ _ := rfl }
  have hf : ∀ m p q, entry p q (f m) = if q = p + m then (a : UpperMatrix) p q else 0 := by
    intro m p q
    simp only [f, map_sum]
    by_cases hq : q = p + m
    · subst hq
      rw [ite_eq_left rfl, sum_eq_single_of_mem (window m p) (mem_univ _)]
      · have h1 := sameWindow_position m p
        have h3 := a.2.2 _ _ _ h1
        by_cases h4 : (a : UpperMatrix) p (p + m) = 0
        · rw [ite_eq_right fun h' ↦ h'.2 (h3.trans h4), map_zero, h4]
        · rw [ite_eq_left ⟨window_eq_iff.2 h1, fun h' ↦ h4 (h3.symm.trans h')⟩]
          change (word _ _ : UpperMatrix) _ _ = _
          rw [word_apply, ite_eq_left ⟨rfl, by lia, h1.symm⟩]
          generalize (a : UpperMatrix) p (p + m) = z at h4
          revert z; decide
      · intro v _ hv
        split_ifs with h1
        · change (word _ _ : UpperMatrix) _ _ = _
          rw [word_apply, ite_eq_right]
          rintro ⟨_, _, h2⟩
          exact hv (h1.1.symm.trans (window_eq_iff.2 h2.symm))
        · exact map_zero _
    · rw [ite_eq_right hq]
      refine sum_eq_zero fun v _ ↦ ?_
      split_ifs
      · change (word _ _ : UpperMatrix) _ _ = _
        rw [word_apply, ite_eq_right fun h ↦ hq h.1]
      · exact map_zero _
  have hsum : a = ∑ m ∈ range (M.toNat + 1), f m := by
    refine windowRing_ext fun p q ↦ ?_
    change _ = entry p q _
    rw [map_sum]
    simp only [hf]
    by_cases h0 : (a : UpperMatrix) p q = 0
    · rw [h0]; simp
    · have h1 := hM p q h0
      have h2 : p ≤ q := by
        by_contra hcon
        exact h0 (zero_of_lt a (by lia))
      rw [sum_eq_single_of_mem (q - p).toNat (mem_range.2 (by lia)) fun m _ hm ↦
        ite_eq_right (by lia), ite_eq_left (by lia)]
  rw [hsum]
  refine sum_mem fun m _ ↦ sum_mem fun v _ ↦ ?_
  split_ifs with h
  · refine AddSubgroup.subset_closure ⟨position m v, m, ?_, rfl⟩
    have := ha _ _ h.2
    lia
  · exact zero_mem _

private theorem mem_closure_mul {a b : ℕ} {x : windowRing} (hx : x ∈ level (a + b)) :
    x ∈ AddSubgroup.closure {y | ∃ s ∈ level a, ∃ t ∈ level b, y = s * t} := by
  refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_words hx)
  rintro _ ⟨n, m, hm, rfl⟩
  refine AddSubgroup.subset_closure ⟨word n a, word_mem_level le_rfl, word (n + a) (m - a),
    word_mem_level (by lia), ?_⟩
  rw [word_mul_word _ (by lia) (by lia), show (a : ℤ) + (m - a) = m by ring]

/-- The ideal `level 2` is generated, under addition and multiplication, by finitely many of its
elements. -/
private theorem exists_finite_generators : ∃ T : Set windowRing, T.Finite ∧ T ⊆ level 2 ∧
    ∀ P : AddSubgroup windowRing, T ⊆ P → (∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) → level 2 ≤ P := by
  refine ⟨(Set.range fun n : ℤ ↦ word n (2 : ℕ)) ∪ Set.range fun n : ℤ ↦ word n (3 : ℕ),
    (finite_words 2).union (finite_words 3), ?_, fun P hT hP x hx ↦ ?_⟩
  · rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact word_mem_level le_rfl
    · exact word_mem_level (by norm_num)
  · refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_words hx)
    rintro _ ⟨n, m, hm, rfl⟩
    induction m using Nat.strong_induction_on generalizing n with
    | _ m ih =>
      obtain rfl | rfl | h4 : m = 2 ∨ m = 3 ∨ 4 ≤ m := by lia
      · exact hT (Or.inl ⟨n, rfl⟩)
      · exact hT (Or.inr ⟨n, rfl⟩)
      · have h1 := hP _ (hT (Or.inl ⟨n, rfl⟩)) _ (ih (m - 2) (by lia) (n + (2 : ℕ)) (by lia))
        rwa [word_mul_word _ (by lia) (by lia),
          show ((2 : ℕ) : ℤ) + ((m - 2 : ℕ) : ℤ) = m by lia] at h1

/-- A nonzero element has a word among its two-sided multiples by elements of `level c`. -/
private theorem exists_mul_mul_eq_word {x : windowRing} (hx : x ≠ 0) (c : ℕ) :
    ∃ s ∈ level c, ∃ t ∈ level c, ∃ (n : ℤ) (m : ℕ), s * x * t = word n m := by
  classical
  obtain ⟨p₀, q₀, h0⟩ := exists_entry_ne_zero hx
  obtain ⟨M, hM⟩ := x.2.1
  have hpq : p₀ ≤ q₀ := by
    by_contra hcon
    exact h0 (zero_of_lt x (by lia))
  obtain ⟨n, k₀, h1, h2⟩ := exists_recurrent p₀ (q₀ - p₀)
  obtain ⟨m, hm⟩ : ∃ m, m = q₀ - p₀ := ⟨_, rfl⟩
  rw [← hm] at h1 h2
  have hxn : (x : UpperMatrix) n (n + m) = 1 := by
    rw [x.2.2 _ _ _ h1, show p₀ + m = q₀ by lia]
    generalize (x : UpperMatrix) p₀ q₀ = z at h0
    revert z; decide
  have hmM : q₀ - p₀ ≤ M := hM p₀ q₀ h0
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℕ, k₀ ≤ k ∧ M < (2 : ℤ) ^ k := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℤ) < 2)
    exact ⟨max k₀ K, le_max_left _ _, hK.trans_le (pow_le_pow_right₀ (by norm_num)
      (le_max_right _ _))⟩
  have hpos : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = c + 2 ^ (k + 1) := ⟨_, rfl⟩
  refine ⟨word (n - A) A, word_mem_level (by lia), word (n + m) A, word_mem_level (by lia),
    n - A, (A + m + A).toNat, windowRing_ext fun p q ↦ ?_⟩
  rw [mul_word_apply _ (by lia), word_mul_apply _ (by lia), word_apply,
    Int.toNat_of_nonneg (by lia)]
  by_cases hw : q = p + (A + m + A) ∧ 0 ≤ A + m + A ∧ SameWindow p (n - A) (A + m + A)
  · obtain ⟨rfl, _, hw⟩ := hw
    have e1 := hw.shift (A + m) A (by lia) (by lia)
    have e2 := hw.shift A m (by lia) (by lia)
    rw [show n - A + (A + m) = n + m by ring, show p + (A + m) = p + (A + m + A) - A by ring] at e1
    rw [show n - A + A = n by ring] at e2
    rw [ite_eq_left e1, ite_eq_left (hw.mono (by lia)), ite_eq_left ⟨rfl, by lia, hw⟩,
      show p + (A + m + A) - A = p + A + m by ring, x.2.2 _ _ _ e2, hxn]
  · rw [ite_eq_right hw]
    split_ifs with h3 h4
    · by_contra h5
      apply hw
      have d1 := h3.dvd_sub (k := k) (by lia)
      have d2 := h4.dvd_sub (k := k) (by lia)
      have d3 : (2 : ℤ) ^ k ∣ (q - A) - (p + A) - m := by
        have := dvd_sub d1 d2
        rwa [show q - A - (n + m) - (p - (n - A)) = (q - A) - (p + A) - m by ring] at this
      have h6 := hM _ _ h5
      have h7 : p + A ≤ q - A := by
        by_contra hcon
        exact h5 (zero_of_lt x (by lia))
      have h8 : (q - A) - (p + A) - m = 0 :=
        Int.eq_zero_of_abs_lt_dvd d3 (by rw [abs_lt]; constructor <;> lia)
      have h9 : SameWindow (p + A) n m := h2 (p + A) (by
        have := (pow_dvd_pow (2 : ℤ) hk0).trans d2
        rwa [show p - (n - A) = p + A - n by ring] at this)
      refine ⟨by lia, by lia, SameWindow.append (SameWindow.append h4 ?_) ?_⟩
      · rwa [show n - A + A = n by ring]
      · rw [show q - A = p + (A + m) by lia] at h3
        rwa [show n - A + (A + m) = n + m by ring]
    · rfl
    · rfl

private theorem level_le_closure_word (n : ℤ) (m c : ℕ) : ∃ m' : ℕ,
    level m' ≤ AddSubgroup.closure {y | ∃ s ∈ level c, ∃ t ∈ level c, y = s * word n m * t} := by
  obtain ⟨n', k, h1, h2⟩ := exists_recurrent n m
  refine ⟨c + 2 ^ k + m + c, fun x hx ↦ ?_⟩
  refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_words hx)
  rintro _ ⟨n₁, L, hL, rfl⟩
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = (n' - n₁ - c) % (2 : ℤ) ^ k := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Int.emod_nonneg _ hpos.ne'
  have hr1 : r < 2 ^ k := hr ▸ Int.emod_lt_of_pos _ hpos
  have hdvd : (2 : ℤ) ^ k ∣ n₁ + (c + r) - n' := by
    have := Int.emod_add_mul_ediv (n' - n₁ - c) ((2 : ℤ) ^ k)
    exact ⟨-((n' - n₁ - c) / 2 ^ k), by linarith⟩
  have hL' : (c : ℤ) + 2 ^ k + m + c ≤ L := by exact_mod_cast hL
  refine AddSubgroup.subset_closure ⟨word n₁ (c + r), word_mem_level (by lia),
    word (n₁ + (c + r + m)) (L - (c + r + m)), word_mem_level (by lia), ?_⟩
  rw [← word_congr ((h2 _ hdvd).trans h1), word_mul_word _ (by lia) (by lia),
    word_mul_word _ (by lia) (by lia), add_sub_cancel]

/-- Every nonzero two-sided ideal contains some `level m`. -/
private theorem level_le_closure {x : windowRing} (hx : x ≠ 0) (c : ℕ) : ∃ m : ℕ,
    level m ≤ AddSubgroup.closure {y | ∃ s ∈ level c, ∃ t ∈ level c, y = s * x * t} := by
  obtain ⟨s, hs, t, ht, n, m, h⟩ := exists_mul_mul_eq_word hx c
  obtain ⟨m', hm'⟩ := level_le_closure_word n m c
  refine ⟨m', hm'.trans ((AddSubgroup.closure_le _).2 ?_)⟩
  rintro _ ⟨s', hs', t', ht', rfl⟩
  refine AddSubgroup.subset_closure ⟨s' * s, level_anti (by lia) (mul_mem_level hs' hs), t * t',
    level_anti (by lia) (mul_mem_level ht ht'), ?_⟩
  rw [← h]; noncomm_ring

/-- For a finite set `F` of matrices there are long words `s` and `r` at any given position with
`s * a * r = 0` for all `a` in `F`. -/
private theorem exists_annihilating (F : Finset windowRing) (c : ℕ) : ∃ (A : ℤ) (k : ℕ),
    (c : ℤ) ≤ A ∧ (2 : ℤ) ^ (k + 1) ≤ A ∧
    (∀ a ∈ F, ∀ p q, (a : UpperMatrix) p q ≠ 0 → q - p + 1 < 2 ^ k) ∧
    ∀ n, ∀ a ∈ F, word (n + 1 - A) A * a * word n A = 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ a ∈ F, ∀ p q, (a : UpperMatrix) p q ≠ 0 → q - p ≤ M := by
    choose f hf using fun a : windowRing ↦ a.2.1
    obtain ⟨M, hM⟩ := (F.image f).exists_le
    exact ⟨M, fun a ha p q h ↦ (hf a p q h).trans (hM _ (mem_image_of_mem f ha))⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M + 1) (by norm_num : (1 : ℤ) < 2)
  have hpos : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  have hM' : ∀ a ∈ F, ∀ p q, (a : UpperMatrix) p q ≠ 0 → q - p + 1 < 2 ^ k := fun a ha p q h ↦ by
    have := hM a ha p q h
    lia
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = c + 2 ^ (k + 1) := ⟨_, rfl⟩
  refine ⟨A, k, by lia, by lia, hM', fun n a ha ↦ windowRing_ext fun p q ↦ ?_⟩
  change _ = (0 : ZMod 2)
  rw [mul_word_apply _ (by lia), word_mul_apply _ (by lia)]
  split_ifs with h3 h4
  · by_contra h5
    have d := dvd_sub (h3.dvd_sub (k := k) (by lia)) (h4.dvd_sub (k := k) (by lia))
    rw [show q - A - n - (p - (n + 1 - A)) = (q - A) - (p + A) + 1 by ring] at d
    have h6 := hM' a ha _ _ h5
    have h7 : p + A ≤ q - A := by
      by_contra hcon
      exact h5 (zero_of_lt a (by lia))
    have := Int.le_of_dvd (by lia) d
    lia
  · rfl
  · rfl

/-- The annihilating pair can be chosen so that `r` is not killed by a given nonzero matrix. -/
private theorem exists_annihilating_mul_ne_zero (F : Finset windowRing) {a₀ : windowRing}
    (h₀ : a₀ ≠ 0) (c : ℕ) :
    ∃ r ∈ level c, ∃ s ∈ level c, s ≠ 0 ∧ a₀ * r ≠ 0 ∧ ∀ a ∈ F, s * a * r = 0 := by
  classical
  obtain ⟨A, k, hc, hA, _, h⟩ := exists_annihilating F c
  obtain ⟨p, n, hpn⟩ := exists_entry_ne_zero h₀
  refine ⟨word n A, word_mem_level hc, word (n + 1 - A) A, word_mem_level hc,
    word_ne_zero (by lia), fun h1 ↦ hpn ?_, h n⟩
  have h2 := mul_word_apply n (m := A) (by lia) a₀ p (n + A)
  rw [h1, add_sub_cancel_right, ite_eq_left (.refl _ _)] at h2
  exact h2.symm

/-- The annihilating pair can be chosen so that `r` does not commute with a given nonzero matrix
with zero diagonal. -/
private theorem exists_annihilating_not_commute (F : Finset windowRing) {a₀ : windowRing}
    (h₀ : a₀ ≠ 0) (h₁ : a₀ ∈ level 1) (c : ℕ) :
    ∃ r ∈ level c, ∃ s ∈ level c, s ≠ 0 ∧ a₀ * r ≠ r * a₀ ∧ ∀ a ∈ F, s * a * r = 0 := by
  classical
  obtain ⟨A, k, hc, hA, hF, h⟩ := exists_annihilating (insert a₀ F) c
  obtain ⟨p, q, hpq⟩ := exists_entry_ne_zero h₀
  refine ⟨word (p - A) A, word_mem_level hc, word (p - A + 1 - A) A, word_mem_level hc,
    word_ne_zero (by lia), fun h1 ↦ hpq ?_, fun a ha ↦ h (p - A) a (mem_insert_of_mem ha)⟩
  have h2 := word_mul_apply (p - A) (m := A) (by lia) a₀ (p - A) q
  rw [ite_eq_left (.refl _ _), sub_add_cancel] at h2
  rw [← h2, ← h1, mul_word_apply (p - A) (m := A) (by lia)]
  refine ite_eq_right fun h4 ↦ ?_
  have h5 := h4.dvd_sub hA
  rw [show q - A - (p - A) = q - p by ring] at h5
  have h6 := hF a₀ (mem_insert_self _ _) p q hpq
  have h7 := h₁ p q hpq
  have := Int.le_of_dvd (by push_cast at h7; lia) h5
  lia

private theorem infinite_level_two : (level 2 : Set windowRing).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ word 0 ((m : ℤ) + 2)) ?_ fun m ↦
    word_mem_level (by push_cast; lia)
  intro m m' h
  by_contra hne
  have h1 := word_apply_self (n := 0) (m := (m : ℤ) + 2) (by lia)
  have h2 : word 0 ((m : ℤ) + 2) = word 0 ((m' : ℤ) + 2) := h
  classical
  rw [h2, word_apply, ite_eq_right (by lia)] at h1
  exact zero_ne_one h1

/-- The ideal `level 2` contains nilpotent matrices of arbitrarily large nilpotency index. -/
private theorem exists_nilpotent (N₀ : ℕ) :
    ∃ y ∈ level 2, (∃ N, y ^ N = 0) ∧ y ^ N₀ ≠ 0 := by
  classical
  -- `m` is odd, and there are more than `N₀` windows of length `m`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N₀ < 2 ^ k := ⟨N₀, Nat.lt_two_pow_self⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ (k + 1) + 1 := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by
    have : 0 < 2 ^ (k + 1) := by positivity
    lia
  -- the window at `z` does not occur at the first `N₀` multiples of `m`
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ∀ i : ℕ, i < N₀ → ¬ SameWindow (i * m) z m := by
    by_contra! hcon
    choose f hf hf' using hcon
    have h5 := card_le_card_of_injOn (s := range (2 ^ k)) (t := range N₀) (fun z : ℕ ↦ f z)
      (fun z _ ↦ by simpa using hf z) fun a ha b hb hab ↦ by
        simp only [coe_range, Set.mem_Iio] at ha hb hab
        have h1 := hf' a
        rw [hab] at h1
        have h3 := (h1.symm.trans (hf' b)).dvd_sub (k := k) (by rw [hm]; push_cast; lia)
        have h4 : (a : ℤ) - b = 0 := Int.eq_zero_of_abs_lt_dvd h3 (by
          rw [abs_lt]; zify at ha hb; constructor <;> lia)
        lia
    rw [card_range, card_range] at h5
    lia
  -- the entries of `u` are `1` at `(p, p + m)` unless that window occurs at `p`
  let u : windowRing := ⟨⟨fun p q ↦ if q = p + m ∧ ¬ SameWindow p z m then 1 else 0, fun p q h ↦
      ite_eq_right fun h' ↦ h (by lia)⟩, by
    refine ⟨⟨m, fun p q h ↦ ?_⟩, fun p p' m' h ↦ ?_⟩
    · by_contra hcon
      exact h (ite_eq_right fun h' ↦ hcon (by lia))
    · change (if p + m' = p + m ∧ ¬ SameWindow p z m then (1 : ZMod 2) else 0) =
        if p' + m' = p' + m ∧ ¬ SameWindow p' z m then 1 else 0
      by_cases hm : m' = m
      · subst hm
        have : SameWindow p z m ↔ SameWindow p' z m := ⟨h.symm.trans, h.trans⟩
        simp [this]
      · rw [ite_eq_right (by lia), ite_eq_right (by lia)]⟩
  have hu : ∀ p q, (u : UpperMatrix) p q = if q = p + m ∧ ¬ SameWindow p z m then 1 else 0 :=
    fun _ _ ↦ rfl
  have hmul : ∀ (a : windowRing) p q, ((u * a : windowRing) : UpperMatrix) p q =
      if SameWindow p z m then 0 else (a : UpperMatrix) (p + m) q := by
    intro a p q
    change ((u : UpperMatrix) * (a : UpperMatrix)) p q = _
    rw [IncidenceAlgebra.mul_apply]
    by_cases hq : p + m ≤ q
    · rw [sum_eq_single_of_mem (p + m : ℤ) (mem_Icc.2 ⟨by lia, hq⟩) fun x _ hx ↦ by
        rw [hu, ite_eq_right (by tauto), zero_mul], hu]
      by_cases h : SameWindow p z m
      · rw [ite_eq_right fun h' ↦ h'.2 h, ite_eq_left h, zero_mul]
      · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_right h, one_mul]
    · rw [zero_of_lt a (by lia), ite_self]
      refine sum_eq_zero fun x hx ↦ ?_
      rw [mem_Icc] at hx
      rw [hu, ite_eq_right (by lia), zero_mul]
  have hpow : ∀ (N : ℕ) (p q : ℤ), ((u ^ N : windowRing) : UpperMatrix) p q =
      if q = p + N * m ∧ ∀ i : ℕ, i < N → ¬ SameWindow (p + i * m) z m then 1 else 0 := by
    intro N
    induction N with
    | zero =>
      intro p q
      rw [pow_zero]
      change (1 : UpperMatrix) p q = _
      rw [IncidenceAlgebra.one_apply]
      exact ite_congr (by simp [eq_comm]) (fun _ ↦ rfl) fun _ ↦ rfl
    | succ N ih =>
      intro p q
      rw [pow_succ', hmul, ih]
      by_cases h : SameWindow p z m
      · rw [ite_eq_left h, ite_eq_right]
        rintro ⟨_, h'⟩
        exact h' 0 (by lia) (by simpa using h)
      · rw [ite_eq_right h]
        have e : ∀ i : ℕ, p + m + (i : ℤ) * m = p + ((i + 1 : ℕ) : ℤ) * m := fun i ↦ by
          push_cast; ring
        refine ite_congr (propext (and_congr (by rw [e]) ⟨fun h2 i hi ↦ ?_, fun h2 i hi ↦ ?_⟩))
          (fun _ ↦ rfl) fun _ ↦ rfl
        · rcases i with _ | i
          · simpa using h
          · exact e i ▸ h2 i (by lia)
        · exact e i ▸ h2 (i + 1) (by lia)
  refine ⟨u, fun p q h ↦ ?_, ?_, fun h ↦ ?_⟩
  · by_contra hcon
    refine h ?_
    rw [hu]
    exact ite_eq_right fun h' ↦ hcon (by push_cast; lia)
  · -- the window at `z` occurs at one of `2 ^ K` consecutive terms of a progression of step `m`
    obtain ⟨n', K, h1, h2⟩ := exists_recurrent z m
    refine ⟨2 ^ K, windowRing_ext fun p q ↦ ?_⟩
    rw [hpow]
    refine ite_eq_right ?_
    rintro ⟨_, h3⟩
    obtain ⟨a, b, hab⟩ : IsCoprime (m : ℤ) ((2 : ℤ) ^ K) :=
      IsCoprime.pow_right ⟨1, -2 ^ k, by rw [hm]; push_cast; ring⟩
    have hpos : (0 : ℤ) < 2 ^ K := by positivity
    have hi0 : 0 ≤ (n' - p) * a % 2 ^ K := Int.emod_nonneg _ hpos.ne'
    have hi1 : (n' - p) * a % 2 ^ K < 2 ^ K := Int.emod_lt_of_pos _ hpos
    refine h3 ((n' - p) * a % 2 ^ K).toNat
      (by zify; rw [Int.toNat_of_nonneg hi0]; exact hi1) ((h2 _ ?_).trans h1)
    rw [Int.toNat_of_nonneg hi0]
    have h4 := Int.emod_add_mul_ediv ((n' - p) * a) ((2 : ℤ) ^ K)
    refine ⟨-((n' - p) * b) - (n' - p) * a / 2 ^ K * m, ?_⟩
    linear_combination (m : ℤ) * h4 + (n' - p) * hab
  · have h1 := hpow N₀ 0 (N₀ * m)
    rw [h, ite_eq_left ⟨by ring, fun i hi ↦ by simpa using hz i hi⟩] at h1
    exact zero_ne_one h1

end ring

/-! ### Transvections and elementary matrices -/

section transvections

open Matrix

variable {S : Type*} [Ring S]

/-- The group of invertible `3 × 3` matrices over a ring. -/
abbrev GL₃ (S : Type*) [Ring S] := (Matrix (Fin 3) (Fin 3) S)ˣ

private theorem vecMulVec_mul_self {u ψ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) (a : S) :
    vecMulVec u (a • ψ) * vecMulVec u (a • ψ) = 0 := by
  rw [vecMulVec_mul_vecMulVec, smul_dotProduct, h, smul_zero, zero_smul, vecMulVec_zero]

/-- The transvection `1 + u a ψ`, for a column `u` and a row `ψ` with `ψ u = 0`. -/
def transvec (u ψ : Fin 3 → S) (h : ψ ⬝ᵥ u = 0) (a : S) : GL₃ S where
  val := 1 + vecMulVec u (a • ψ)
  inv := 1 - vecMulVec u (a • ψ)
  val_inv := by rw [add_mul, mul_sub, mul_sub, vecMulVec_mul_self h]; simp
  inv_val := by rw [sub_mul, mul_add, mul_add, vecMulVec_mul_self h]; simp

private theorem transvec_val (u ψ : Fin 3 → S) (h : ψ ⬝ᵥ u = 0) (a : S) :
    (transvec u ψ h a).val = 1 + vecMulVec u (a • ψ) := rfl

private theorem transvec_mul_val {u ψ v φ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) (h' : φ ⬝ᵥ v = 0)
    (a b : S) : (transvec u ψ h a * transvec v φ h' b).val =
      1 + vecMulVec u (a • ψ) + vecMulVec v (b • φ) + vecMulVec u ((a * (ψ ⬝ᵥ v) * b) • φ) := by
  rw [Units.val_mul, transvec_val, transvec_val, add_mul, mul_add, mul_add,
    vecMulVec_mul_vecMulVec, smul_dotProduct, smul_smul, smul_eq_mul]
  simp only [mul_one, one_mul]
  abel

private theorem transvec_add {u ψ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) (a b : S) :
    transvec u ψ h (a + b) = transvec u ψ h a * transvec u ψ h b := by
  refine Units.ext ?_
  rw [transvec_mul_val, h, transvec_val, add_smul, vecMulVec_add]
  simp [add_assoc]

private theorem transvec_zero {u ψ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) : transvec u ψ h 0 = 1 :=
  Units.ext (by simp [transvec_val])

private theorem transvec_neg {u ψ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) (a : S) :
    transvec u ψ h (-a) = (transvec u ψ h a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← transvec_add, neg_add_cancel, transvec_zero]

private theorem conj_dotProduct (g : GL₃ S) {u ψ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) :
    (ψ ᵥ* g⁻¹.val) ⬝ᵥ (g.val *ᵥ u) = 0 := by
  rw [← dotProduct_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, h]

private theorem conj_transvec (g : GL₃ S) {u ψ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) (a : S) :
    g * transvec u ψ h a * g⁻¹ =
      transvec (g.val *ᵥ u) (ψ ᵥ* g⁻¹.val) (conj_dotProduct g h) a := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, transvec_val, transvec_val, mul_add, add_mul, mul_one,
    Units.mul_inv, mul_vecMulVec, vecMulVec_mul, smul_vecMul]

/-- Two different coordinate vectors have dot product zero. -/
theorem single_dotProduct_single_of_ne {i j : Fin 3} (h : i ≠ j) :
    (Pi.single j 1 : Fin 3 → S) ⬝ᵥ Pi.single i 1 = 0 := by
  rw [single_dotProduct, Pi.single_eq_of_ne h.symm, mul_zero]

/-- The elementary matrix with entry `a` at `(i, j)`. -/
def elem (i j : Fin 3) (h : i ≠ j) (a : S) : GL₃ S :=
  transvec (Pi.single i 1) (Pi.single j 1) (single_dotProduct_single_of_ne h) a

private theorem elem_val {i j : Fin 3} (h : i ≠ j) (a : S) :
    (elem i j h a).val = 1 + Matrix.single i j a := by
  rw [elem, transvec_val]
  congr 1
  ext p q
  rw [vecMulVec_apply, Pi.smul_apply, Matrix.single_apply, Pi.single_apply, Pi.single_apply,
    smul_eq_mul]
  by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq, eq_comm]

private theorem elem_add {i j : Fin 3} (h : i ≠ j) (a b : S) :
    elem i j h (a + b) = elem i j h a * elem i j h b :=
  transvec_add _ _ _

private theorem elem_neg {i j : Fin 3} (h : i ≠ j) (a : S) : elem i j h (-a) = (elem i j h a)⁻¹ :=
  transvec_neg _ _

private theorem elem_zero {i j : Fin 3} (h : i ≠ j) : elem i j h (0 : S) = 1 := transvec_zero _

private theorem elem_inv_val {i j : Fin 3} (h : i ≠ j) (a : S) :
    ((elem i j h a)⁻¹).val = 1 - Matrix.single i j a := by
  rw [← elem_neg, elem_val, ← Matrix.single_neg, sub_eq_add_neg]

private theorem elem_mulVec {i j : Fin 3} (h : i ≠ j) (a : S) (u : Fin 3 → S) :
    (elem i j h a).val *ᵥ u = u + Pi.single i (a * u j) := by
  rw [elem_val, add_mulVec, one_mulVec, Matrix.single_mulVec]
  rfl

private theorem vecMul_elem_inv {i j : Fin 3} (h : i ≠ j) (a : S) (ψ : Fin 3 → S) :
    ψ ᵥ* ((elem i j h a)⁻¹).val = ψ - Pi.single j (ψ i * a) := by
  rw [elem_inv_val, vecMul_sub, vecMul_one]
  congr 1
  ext q
  simp only [vecMul, dotProduct, Matrix.single_apply, Pi.single_apply]
  by_cases hq : j = q
  · subst hq; simp
  · simp [hq, Ne.symm hq]

private theorem exists_third (i j : Fin 3) (h : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
  revert i j; decide

/-- If `u` and `ψ` vanish at `k`, then `1 + u b c ψ` is the commutator of `1 + u b eₖ` and
`1 + eₖ c ψ`. -/
private theorem transvec_mul_eq {u ψ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) {k : Fin 3} (hu : u k = 0)
    (hψ : ψ k = 0) (b c : S) :
    transvec u ψ h (b * c) =
      transvec u (Pi.single k 1) (by rw [single_dotProduct, hu, mul_zero]) b *
      transvec (Pi.single k 1) ψ (by rw [dotProduct_single, hψ, zero_mul]) c *
      (transvec u (Pi.single k 1) (by rw [single_dotProduct, hu, mul_zero]) b)⁻¹ *
      (transvec (Pi.single k 1) ψ (by rw [dotProduct_single, hψ, zero_mul]) c)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, mul_assoc]
  refine Units.ext ?_
  rw [Units.val_mul, transvec_mul_val, transvec_mul_val, transvec_val, h]
  simp only [mul_zero, zero_mul, zero_smul, vecMulVec_zero, add_zero, single_dotProduct,
    Pi.single_eq_same, mul_one]
  rw [mul_add, mul_add, add_mul, add_mul, add_mul, vecMulVec_mul_vecMulVec,
    vecMulVec_mul_vecMulVec, smul_dotProduct, smul_dotProduct, h, dotProduct_single, hψ]
  simp only [smul_zero, zero_smul, vecMulVec_zero, add_zero, mul_one, one_mul]
  abel

private theorem elem_mul {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : S) :
    elem i k hik (a * b) =
      elem i j hij a * elem j k hjk b * (elem i j hij a)⁻¹ * (elem j k hjk b)⁻¹ :=
  transvec_mul_eq (k := j) (single_dotProduct_single_of_ne hik) (Pi.single_eq_of_ne hij.symm _)
    (Pi.single_eq_of_ne hjk _) a b

end transvections

/-! ### Groups generated by elementary matrices over a filtered ring -/

section filtration

open Matrix

variable {S : Type*} [Ring S]

/-- A decreasing sequence of two-sided ideals `I 0 = S`, `I 1`, `I 2`, … in a ring of
characteristic two, with `I (a + b)` generated additively by the products of elements of `I a` and
`I b`. -/
structure IsFiltration (I : ℕ → AddSubgroup S) : Prop where
  two : (2 : S) = 0
  zero : ∀ a, a ∈ I 0
  anti : ∀ {m n}, m ≤ n → I n ≤ I m
  mul : ∀ {m n a b}, a ∈ I m → b ∈ I n → a * b ∈ I (m + n)
  split : ∀ {a b x}, x ∈ I (a + b) → x ∈ AddSubgroup.closure {y | ∃ s ∈ I a, ∃ t ∈ I b, y = s * t}

variable {I : ℕ → AddSubgroup S}

private theorem IsFiltration.mul_left (hI : IsFiltration I) {m : ℕ} (a : S) {b : S}
    (hb : b ∈ I m) : a * b ∈ I m := by
  simpa using hI.mul (hI.zero a) hb

private theorem IsFiltration.mul_right (hI : IsFiltration I) {m : ℕ} {a : S} (ha : a ∈ I m)
    (b : S) : a * b ∈ I m := by
  simpa using hI.mul ha (hI.zero b)

variable (I) in
/-- The group generated by the elementary matrices with entry in `I m`. -/
def elemGroup (m : ℕ) : Subgroup (GL₃ S) :=
  Subgroup.closure {g | ∃ (i j : Fin 3) (h : i ≠ j) (a : S), a ∈ I m ∧ g = elem i j h a}

variable (I) in
/-- The group generated by the transvections `1 + u a ψ` with `a` in `I m` whose column `u` and
row `ψ` have a common zero coordinate. -/
private def transvecGroup (m : ℕ) : Subgroup (GL₃ S) :=
  Subgroup.closure {g | ∃ (u ψ : Fin 3 → S) (h : ψ ⬝ᵥ u = 0) (k : Fin 3) (a : S),
    a ∈ I m ∧ u k = 0 ∧ ψ k = 0 ∧ g = transvec u ψ h a}

private theorem elem_mem {m : ℕ} {i j : Fin 3} (h : i ≠ j) {a : S} (ha : a ∈ I m) :
    elem i j h a ∈ elemGroup I m :=
  Subgroup.subset_closure ⟨i, j, h, a, ha, rfl⟩

private theorem transvec_mem {m : ℕ} {u ψ : Fin 3 → S} (h : ψ ⬝ᵥ u = 0) {k : Fin 3} {a : S}
    (ha : a ∈ I m) (hu : u k = 0) (hψ : ψ k = 0) : transvec u ψ h a ∈ transvecGroup I m :=
  Subgroup.subset_closure ⟨u, ψ, h, k, a, ha, hu, hψ, rfl⟩

private theorem elemGroup_le_transvecGroup (m : ℕ) : elemGroup I m ≤ transvecGroup I m := by
  rw [elemGroup, Subgroup.closure_le]
  rintro _ ⟨i, j, h, a, ha, rfl⟩
  obtain ⟨k, hki, hkj, _⟩ := exists_third i j h
  exact transvec_mem _ ha (Pi.single_eq_of_ne hki _) (Pi.single_eq_of_ne hkj _)

private theorem elemGroup_anti (hI : IsFiltration I) {m n : ℕ} (h : m ≤ n) :
    elemGroup I n ≤ elemGroup I m := by
  rw [elemGroup, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, a, ha, rfl⟩
  exact elem_mem hij (hI.anti h ha)

private theorem transvecGroup_anti (hI : IsFiltration I) {m n : ℕ} (h : m ≤ n) :
    transvecGroup I n ≤ transvecGroup I m := by
  rw [transvecGroup, Subgroup.closure_le]
  rintro _ ⟨u, ψ, hψu, k, a, ha, hu, hψ, rfl⟩
  exact transvec_mem hψu (hI.anti h ha) hu hψ

/-- A transvection whose row is a coordinate row is a product of two elementary matrices. -/
private theorem transvec_single_right_mem {m : ℕ} (hI : IsFiltration I) {u : Fin 3 → S}
    {k : Fin 3} (h : (Pi.single k 1 : Fin 3 → S) ⬝ᵥ u = 0) (hu : u k = 0) {a : S}
    (ha : a ∈ I m) : transvec u (Pi.single k 1) h a ∈ elemGroup I m := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ k := exists_ne k
  obtain ⟨j, hjk, hji, hall⟩ := exists_third k i hi.symm
  have : transvec u (Pi.single k 1) h a = elem i k hi (u i * a) * elem j k hjk (u j * a) := by
    refine Units.ext ?_
    rw [elem, elem, transvec_mul_val, transvec_val, single_dotProduct_single_of_ne hjk]
    simp only [mul_zero, zero_mul, zero_smul, vecMulVec_zero, add_zero]
    rw [add_assoc]
    congr 1
    ext p q
    simp only [Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rcases hall p with rfl | rfl | rfl
    · simp [hu, hi.symm, hjk.symm]
    · simp [hji.symm, mul_assoc]
    · simp [hji, mul_assoc]
  rw [this]
  exact mul_mem (elem_mem _ (hI.mul_left _ ha)) (elem_mem _ (hI.mul_left _ ha))

/-- A transvection whose column is a coordinate column is a product of two elementary matrices. -/
private theorem transvec_single_left_mem {m : ℕ} (hI : IsFiltration I) {ψ : Fin 3 → S}
    {k : Fin 3} (h : ψ ⬝ᵥ (Pi.single k 1 : Fin 3 → S) = 0) (hψ : ψ k = 0) {a : S}
    (ha : a ∈ I m) : transvec (Pi.single k 1) ψ h a ∈ elemGroup I m := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ k := exists_ne k
  obtain ⟨j, hjk, hji, hall⟩ := exists_third k i hi.symm
  have : transvec (Pi.single k 1) ψ h a =
      elem k i hi.symm (a * ψ i) * elem k j hjk.symm (a * ψ j) := by
    refine Units.ext ?_
    rw [elem, elem, transvec_mul_val, transvec_val, single_dotProduct_single_of_ne hi.symm]
    simp only [mul_zero, zero_mul, zero_smul, vecMulVec_zero, add_zero]
    rw [add_assoc]
    congr 1
    ext p q
    simp only [Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rcases hall q with rfl | rfl | rfl
    · simp [hψ, hi.symm, hjk.symm]
    · simp [hji.symm]
    · simp [hji]
  rw [this]
  exact mul_mem (elem_mem _ (hI.mul_right ha _)) (elem_mem _ (hI.mul_right ha _))

/-- The entries `a` for which `1 + u a ψ` lies in a subgroup form an additive group. -/
private def entries (H : Subgroup (GL₃ S)) (u ψ : Fin 3 → S) (h : ψ ⬝ᵥ u = 0) : AddSubgroup S where
  carrier := {a | transvec u ψ h a ∈ H}
  add_mem' ha hb := by
    change transvec u ψ h _ ∈ H
    rw [transvec_add]; exact mul_mem ha hb
  zero_mem' := by
    change transvec u ψ h 0 ∈ H
    rw [transvec_zero]; exact one_mem _
  neg_mem' ha := by
    change transvec u ψ h _ ∈ H
    rw [transvec_neg]; exact inv_mem ha

private theorem transvecGroup_le_elemGroup (hI : IsFiltration I) (m : ℕ) :
    transvecGroup I (m + m) ≤ elemGroup I m := by
  rw [transvecGroup, Subgroup.closure_le]
  rintro _ ⟨u, ψ, hψu, k, a, ha, hu, hψ, rfl⟩
  refine (AddSubgroup.closure_le (entries (elemGroup I m) u ψ hψu)).2 ?_ (hI.split ha)
  rintro _ ⟨s, hs, t, ht, rfl⟩
  change transvec u ψ hψu (s * t) ∈ elemGroup I m
  rw [transvec_mul_eq hψu hu hψ]
  have h1 := transvec_single_right_mem hI (by rw [single_dotProduct, hu, mul_zero]) hu hs
  have h2 := transvec_single_left_mem hI (by rw [dotProduct_single, hψ, zero_mul]) hψ ht
  exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)

private theorem transvecGroup_le_elemGroup_zero (hI : IsFiltration I) (m : ℕ) :
    transvecGroup I m ≤ elemGroup I 0 :=
  (transvecGroup_anti hI (Nat.zero_le m)).trans (transvecGroup_le_elemGroup hI 0)

/-- The commutator of an elementary matrix at `(i, j)` and a transvection, when `i` or `j` is the
common zero coordinate of the transvection. -/
private theorem commutator_elem_transvec_mem (hI : IsFiltration I) {m n : ℕ} {u ψ : Fin 3 → S}
    (hψu : ψ ⬝ᵥ u = 0) {k : Fin 3} (hu : u k = 0) (hψ : ψ k = 0) {a : S} (ha : a ∈ I m)
    {i j : Fin 3} (hij : i ≠ j) {s : S} (hs : s ∈ I n) (hk : k = i ∨ k = j) :
    elem i j hij s * transvec u ψ hψu a * (elem i j hij s)⁻¹ * (transvec u ψ hψu a)⁻¹ ∈
      elemGroup I (n + m) := by
  rw [conj_transvec]
  rcases hk with rfl | rfl
  · have hd : ψ ⬝ᵥ (Pi.single k 1 : Fin 3 → S) = 0 := by rw [dotProduct_single, hψ, zero_mul]
    have : transvec ((elem k j hij s).val *ᵥ u) (ψ ᵥ* ((elem k j hij s)⁻¹).val)
        (conj_dotProduct _ hψu) a =
        transvec (Pi.single k 1) ψ hd (s * u j * a) * transvec u ψ hψu a := by
      refine Units.ext ?_
      rw [transvec_mul_val, transvec_val, hψu, elem_mulVec, vecMul_elem_inv, hψ]
      simp only [mul_zero, zero_mul, zero_smul, vecMulVec_zero, add_zero, Pi.single_zero, sub_zero]
      rw [add_vecMulVec, add_assoc, add_comm (vecMulVec u _)]
      congr 2
      ext p q
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp [mul_assoc]
    rw [this, mul_inv_cancel_right]
    exact transvec_single_left_mem hI hd hψ (hI.mul (hI.mul_right hs _) ha)
  · have hd : (Pi.single k 1 : Fin 3 → S) ⬝ᵥ u = 0 := by rw [single_dotProduct, hu, mul_zero]
    have : transvec ((elem i k hij s).val *ᵥ u) (ψ ᵥ* ((elem i k hij s)⁻¹).val)
        (conj_dotProduct _ hψu) a =
        transvec u (Pi.single k 1) hd (-(a * (ψ i * s))) * transvec u ψ hψu a := by
      refine Units.ext ?_
      rw [transvec_mul_val, transvec_val, hd, elem_mulVec, vecMul_elem_inv, hu]
      simp only [mul_zero, zero_mul, zero_smul, vecMulVec_zero, add_zero, Pi.single_zero]
      rw [smul_sub, vecMulVec_sub, add_assoc, add_comm (vecMulVec u _) (vecMulVec u (a • ψ)),
        sub_eq_add_neg]
      congr 2
      ext p q
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.neg_apply]
      split_ifs <;> simp
    rw [this, mul_inv_cancel_right]
    refine transvec_single_right_mem hI hd hu (neg_mem ?_)
    rw [← mul_assoc, add_comm]
    exact hI.mul (hI.mul_right ha (ψ i)) hs

/-- The elements of `P` that commute with `w` modulo a subgroup `N` normalized by `P`. -/
private def commutingModulo {G : Type*} [Group G] (N P : Subgroup G)
    (hP : P ≤ Subgroup.normalizer N) (w : G) : Subgroup G where
  carrier := {g | g ∈ P ∧ g * w * g⁻¹ * w⁻¹ ∈ N}
  mul_mem' := by
    rintro g g' ⟨hg, h⟩ ⟨hg', h'⟩
    refine ⟨mul_mem hg hg', ?_⟩
    have := mul_mem ((Subgroup.mem_normalizer_iff.1 (hP hg) _).1 h') h
    convert this using 1
    group
  one_mem' := ⟨one_mem _, by simp⟩
  inv_mem' := by
    rintro g ⟨hg, h⟩
    refine ⟨inv_mem hg, ?_⟩
    have := (Subgroup.mem_normalizer_iff.1 (hP (inv_mem hg)) _).1 (inv_mem h)
    convert this using 1
    group

private theorem mem_commutingModulo_comm {G : Type*} [Group G] {N P : Subgroup G}
    {hP : P ≤ Subgroup.normalizer N} {w g : G} (hw : w ∈ P)
    (h : g ∈ commutingModulo N P hP w) : w ∈ commutingModulo N P hP g := by
  refine ⟨hw, ?_⟩
  have := inv_mem h.2
  convert this using 1
  group

private theorem conj_elem_mem (hI : IsFiltration I) {m : ℕ} {i j : Fin 3} (hij : i ≠ j) (s : S)
    {w : GL₃ S} (hw : w ∈ transvecGroup I m) :
    elem i j hij s * w * (elem i j hij s)⁻¹ ∈ transvecGroup I m := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨u, ψ, hψu, k, a, ha, hu, hψ, rfl⟩ := hw
    by_cases hk : k = i ∨ k = j
    · have h1 := commutator_elem_transvec_mem hI hψu hu hψ ha hij (hI.zero s) hk
      rw [zero_add] at h1
      have h2 := mul_mem (elemGroup_le_transvecGroup m h1) (transvec_mem hψu ha hu hψ)
      rwa [inv_mul_cancel_right] at h2
    · push Not at hk
      rw [conj_transvec]
      refine transvec_mem _ ha (k := k) ?_ ?_
      · rw [elem_mulVec]; simp [hu, hk.1]
      · rw [vecMul_elem_inv]; simp [hψ, hk.2]
  | one => simp
  | mul x y _ _ hx hy =>
    have := mul_mem hx hy
    convert this using 1; group
  | inv x _ hx =>
    have := inv_mem hx
    convert this using 1; group

private theorem elemGroup_le_normalizer (hI : IsFiltration I) (m : ℕ) :
    elemGroup I 0 ≤ Subgroup.normalizer (transvecGroup I m) := by
  rw [elemGroup, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, s, _, rfl⟩
  refine Subgroup.mem_normalizer_iff.2 fun w ↦ ⟨conj_elem_mem hI hij s, fun h ↦ ?_⟩
  have := conj_elem_mem hI hij (-s) h
  rw [elem_neg] at this
  convert this using 1; group

private theorem conj_mem_transvecGroup (hI : IsFiltration I) {m : ℕ} {g w : GL₃ S}
    (hg : g ∈ elemGroup I 0) (hw : w ∈ transvecGroup I m) : g * w * g⁻¹ ∈ transvecGroup I m :=
  (Subgroup.mem_normalizer_iff.1 (elemGroup_le_normalizer hI m hg) w).1 hw

/-- `elemGroup I 2` acts trivially on `transvecGroup I m / transvecGroup I (m + 1)`. -/
private theorem commutator_elemGroup_mem (hI : IsFiltration I) {m : ℕ} {g w : GL₃ S}
    (hg : g ∈ elemGroup I 2) (hw : w ∈ transvecGroup I m) :
    g * w * g⁻¹ * w⁻¹ ∈ transvecGroup I (m + 1) := by
  have hP := elemGroup_le_normalizer hI (m + 1)
  suffices h : g ∈ commutingModulo (transvecGroup I (m + 1)) (elemGroup I 0) hP w from h.2
  refine (Subgroup.closure_le _).2 ?_ hg
  rintro _ ⟨i, j, hij, d, hd, rfl⟩
  refine mem_commutingModulo_comm (elem_mem hij (hI.zero d)) ((Subgroup.closure_le _).2 ?_ hw)
  rintro _ ⟨u, ψ, hψu, k, a, ha, hu, hψ, rfl⟩
  refine mem_commutingModulo_comm
    (transvecGroup_le_elemGroup_zero hI m (transvec_mem hψu ha hu hψ)) ?_
  have key : ∀ {i j : Fin 3} (hij : i ≠ j) {d : S}, d ∈ I 1 → (k = i ∨ k = j) →
      elem i j hij d ∈
        commutingModulo (transvecGroup I (m + 1)) (elemGroup I 0) hP (transvec u ψ hψu a) := by
    intro i j hij d hd hk
    refine ⟨elem_mem hij (hI.zero d), elemGroup_le_transvecGroup _ ?_⟩
    rw [add_comm]
    exact commutator_elem_transvec_mem hI hψu hu hψ ha hij hd hk
  by_cases hk : k = i ∨ k = j
  · exact key hij (hI.anti one_le_two hd) hk
  · push Not at hk
    refine (AddSubgroup.closure_le (entries (commutingModulo _ _ hP _) _ _ _)).2 ?_
      (hI.split (a := 1) (b := 1) hd)
    rintro _ ⟨s, hs, t, ht, rfl⟩
    change elem i j hij (s * t) ∈ commutingModulo _ _ hP _
    rw [elem_mul hk.1.symm hk.2 hij]
    have h1 := key hk.1.symm hs (Or.inr rfl)
    have h2 := key hk.2 ht (Or.inl rfl)
    exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)

/-- `transvecGroup I 2` acts trivially on `transvecGroup I m / transvecGroup I (m + 1)`. -/
private theorem commutator_transvecGroup_mem (hI : IsFiltration I) {m : ℕ} {g w : GL₃ S}
    (hg : g ∈ transvecGroup I 2) (hw : w ∈ transvecGroup I m) :
    g * w * g⁻¹ * w⁻¹ ∈ transvecGroup I (m + 1) := by
  have hP := elemGroup_le_normalizer hI (m + 1)
  suffices h : g ∈ commutingModulo (transvecGroup I (m + 1)) (elemGroup I 0) hP w from h.2
  refine (Subgroup.closure_le _).2 ?_ hg
  rintro _ ⟨u, ψ, hψu, k, a, ha, hu, hψ, rfl⟩
  have h0 := transvec_mul_eq hψu hu hψ a 1
  rw [mul_one] at h0
  rw [h0]
  have hx := transvec_single_right_mem hI (by rw [single_dotProduct, hu, mul_zero]) hu ha
  have hy := transvec_single_left_mem hI (by rw [dotProduct_single, hψ, zero_mul]) hψ (hI.zero 1)
  generalize transvec u (Pi.single k 1) _ a = x at hx ⊢
  generalize transvec (Pi.single k 1) ψ _ (1 : S) = y at hy ⊢
  have hx0 : x ∈ elemGroup I 0 := elemGroup_anti hI (Nat.zero_le 2) hx
  have h1 : x ∈ commutingModulo _ _ hP w := ⟨hx0, commutator_elemGroup_mem hI hx hw⟩
  have h2 : y * x⁻¹ * y⁻¹ ∈ commutingModulo _ _ hP w := by
    refine ⟨mul_mem (mul_mem hy (inv_mem hx0)) (inv_mem hy), ?_⟩
    have h3 := conj_mem_transvecGroup hI (inv_mem hy) hw
    have h4 := conj_mem_transvecGroup hI hy (commutator_elemGroup_mem hI (inv_mem hx) h3)
    convert h4 using 1
    group
  have h5 := mul_mem h1 h2
  rwa [← mul_assoc, ← mul_assoc] at h5

/-- For `2 ≤ m` the squares of elements of `transvecGroup I m` lie in `transvecGroup I (m + 1)`. -/
private theorem mul_self_mem (hI : IsFiltration I) {m : ℕ} (hm : 2 ≤ m) {g : GL₃ S}
    (hg : g ∈ transvecGroup I m) : g * g ∈ transvecGroup I (m + 1) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, ψ, hψu, k, a, ha, hu, hψ, rfl⟩ := hx
    rw [← transvec_add, ← two_mul, hI.two, zero_mul, transvec_zero]
    exact one_mem _
  | one => simp
  | mul x y hx hy hx' hy' =>
    have h1 := commutator_transvecGroup_mem hI (transvecGroup_anti hI hm hy) hx
    have h2 := conj_mem_transvecGroup hI (transvecGroup_le_elemGroup_zero hI m hx) h1
    have h3 := mul_mem (mul_mem h2 hx') hy'
    convert h3 using 1
    group
  | inv x _ hx' => simpa using inv_mem hx'

/-- A finitely generated group in which every element squares to `1` is finite. -/
private theorem finite_of_mul_self_eq_one {Q : Type*} [Group Q] [Group.FG Q]
    (h : ∀ q : Q, q * q = 1) : Finite Q := by
  have h1 : ∀ x : Q, x⁻¹ = x := fun x ↦ inv_eq_of_mul_eq_one_left (h x)
  let : CommGroup Q :=
    { mul_comm := fun a b ↦ by rw [← h1 (a * b), _root_.mul_inv_rev, h1, h1] }
  have ht : ∀ q : Q, IsOfFinOrder q := fun q ↦
    isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two]; exact h q⟩
  exact CommGroup.finite_of_fg_isMulTorsion Q ht

/-- In a finitely generated group, let `K` be a subgroup of a subgroup `H` of finite index. If `H`
normalizes `K` and all squares of elements of `H` lie in `K`, then `K` has finite index. -/
private theorem finiteIndex_of_mul_self_mem {G : Type*} [Group G] [Group.FG G] {H K : Subgroup G}
    (hH : H.FiniteIndex) (hKH : K ≤ H) (hsq : ∀ g ∈ H, g * g ∈ K)
    (hnorm : ∀ g ∈ H, ∀ k ∈ K, g * k * g⁻¹ ∈ K) : K.FiniteIndex := by
  have hN : (K.subgroupOf H).Normal := ⟨fun k hk g ↦ hnorm g g.2 k hk⟩
  have hfin : Finite (H ⧸ K.subgroupOf H) := finite_of_mul_self_eq_one fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H z =>
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact hsq z z.2
  have h1 : (K.subgroupOf H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index hKH]
  exact mul_ne_zero h1.index_ne_zero hH.index_ne_zero

private theorem finiteIndex_transvecGroup (hI : IsFiltration I) (hfg : Group.FG (elemGroup I 2))
    (m : ℕ) : ((transvecGroup I (m + 2)).subgroupOf (elemGroup I 2)).FiniteIndex := by
  induction m with
  | zero =>
    rw [Subgroup.subgroupOf_eq_top.2 (elemGroup_le_transvecGroup 2)]
    infer_instance
  | succ m ih =>
    refine finiteIndex_of_mul_self_mem ih (fun g hg ↦ ?_) (fun g hg ↦ ?_) fun g _ k hk ↦ ?_
    · rw [Subgroup.mem_subgroupOf] at hg ⊢
      exact transvecGroup_anti hI (by lia) hg
    · rw [Subgroup.mem_subgroupOf] at hg ⊢
      have := mul_self_mem hI (by lia) hg
      rwa [show m + 2 + 1 = m + 1 + 2 by ring] at this
    · rw [Subgroup.mem_subgroupOf] at hk ⊢
      exact conj_mem_transvecGroup hI (elemGroup_anti hI (Nat.zero_le 2) g.2) hk

/-- Each `elemGroup I m` has finite index in `elemGroup I 2`, if the latter is finitely
generated. -/
private theorem finiteIndex_elemGroup (hI : IsFiltration I) (hfg : Group.FG (elemGroup I 2))
    (m : ℕ) : ((elemGroup I m).subgroupOf (elemGroup I 2)).FiniteIndex := by
  have := finiteIndex_transvecGroup hI hfg (m + m)
  refine Subgroup.finiteIndex_of_le
    (H := (transvecGroup I (m + m + 2)).subgroupOf (elemGroup I 2)) fun g hg ↦ ?_
  rw [Subgroup.mem_subgroupOf] at hg ⊢
  exact transvecGroup_le_elemGroup hI m (transvecGroup_anti hI (by lia) hg)

/-- The elements of `elemGroup I m` are congruent to `1` modulo `I m`. -/
theorem sub_one_mem (hI : IsFiltration I) {m : ℕ} {g : GL₃ S} (hg : g ∈ elemGroup I m)
    (a b : Fin 3) : (g.val - 1) a b ∈ I m := by
  induction hg using Subgroup.closure_induction generalizing a b with
  | mem x hx =>
    obtain ⟨i, j, hij, y, hy, rfl⟩ := hx
    rw [elem_val, add_sub_cancel_left, Matrix.single_apply]
    split_ifs
    · exact hy
    · exact zero_mem _
  | one => simp
  | mul x y _ _ hx hy =>
    have : (x * y).val - 1 = (x.val - 1) * y.val + (y.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [this, Matrix.add_apply, Matrix.mul_apply]
    exact add_mem (sum_mem fun p _ ↦ hI.mul_right (hx a p) _) (hy a b)
  | inv x _ hx =>
    have : (x⁻¹).val - 1 = -((x.val - 1) * x⁻¹.val) := by
      rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
    exact neg_mem (sum_mem fun p _ ↦ hI.mul_right (hx a p) _)

private theorem isResiduallyFinite_elemGroup (hI : IsFiltration I)
    (hsep : ∀ a, (∀ m, a ∈ I m) → a = 0) (hfg : Group.FG (elemGroup I 2)) :
    IsResiduallyFinite (elemGroup I 2) := by
  intro g hg
  obtain ⟨m, hm⟩ : ∃ m, (g : GL₃ S) ∉ transvecGroup I (m + 2) := by
    by_contra! hcon
    refine hg (Subtype.ext (Units.ext (sub_eq_zero.1 ?_)))
    ext a b
    exact hsep _ fun m ↦ sub_one_mem hI
      (transvecGroup_le_elemGroup hI m (transvecGroup_anti hI (by lia) (hcon (m + m)))) a b
  refine ⟨(transvecGroup I (m + 2)).subgroupOf (elemGroup I 2), ⟨fun w hw z ↦ ?_⟩,
    finiteIndex_transvecGroup hI hfg m, fun h ↦ hm (Subgroup.mem_subgroupOf.1 h)⟩
  rw [Subgroup.mem_subgroupOf] at hw ⊢
  exact conj_mem_transvecGroup hI (elemGroup_anti hI (Nat.zero_le 2) z.2) hw

/-- If `I 2` is generated, under addition and multiplication, by finitely many elements, then
`elemGroup I 2` is finitely generated. -/
theorem fg_elemGroup {T : Set S} (hfin : T.Finite) (hT : T ⊆ I 2)
    (hgen : ∀ P : AddSubgroup S, T ⊆ P → (∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) → I 2 ≤ P) :
    Group.FG (elemGroup I 2) := by
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
  obtain ⟨X, hX⟩ : ∃ X : Set (GL₃ S), X =
    ⋃ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, elem p.1.1 p.1.2 p.2 '' T := ⟨_, rfl⟩
  refine ⟨X, le_antisymm ?_ ?_, hX ▸ Set.finite_iUnion fun p ↦ hfin.image _⟩
  · rw [Subgroup.closure_le, hX]
    intro g hg
    obtain ⟨p, a, ha, rfl⟩ := Set.mem_iUnion.1 hg
    exact elem_mem _ (hT ha)
  · have key : I 2 ≤ ⨅ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, entries (Subgroup.closure X)
        (Pi.single p.1.1 1) (Pi.single p.1.2 1) (single_dotProduct_single_of_ne p.2) := by
      refine hgen _ (fun a ha ↦ ?_) fun x hx y hy ↦ ?_
      · rw [SetLike.mem_coe, AddSubgroup.mem_iInf]
        exact fun p ↦ Subgroup.subset_closure (hX ▸ Set.mem_iUnion.2 ⟨p, a, ha, rfl⟩)
      · rw [AddSubgroup.mem_iInf] at hx hy ⊢
        rintro ⟨⟨i, k⟩, hik⟩
        obtain ⟨j, hji, hjk, _⟩ := exists_third i k hik
        have h1 : elem i j hji.symm x ∈ Subgroup.closure X := hx ⟨(i, j), hji.symm⟩
        have h2 : elem j k hjk y ∈ Subgroup.closure X := hy ⟨(j, k), hjk⟩
        change elem i k hik (x * y) ∈ Subgroup.closure X
        rw [elem_mul hji.symm hjk hik]
        exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)
    rw [elemGroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, ha, rfl⟩
    exact AddSubgroup.mem_iInf.1 (key ha) ⟨(i, j), hij⟩

end filtration

/-! ### Elementary matrices in normal subgroups -/

section normal

open Matrix

variable {S : Type*} [Ring S]

/-- The further properties of a filtration that are used for normal subgroups: a nonzero element
generates an ideal containing some `I m`, and elements `s` and `r` with `s * a * r = 0` for all `a`
in a given finite set exist in every `I c`, with a nondegeneracy condition on `r`. -/
structure IsSeparating (I : ℕ → AddSubgroup S) : Prop extends IsFiltration I where
  eq_zero : ∀ {a}, (∀ m, a ∈ I m) → a = 0
  infinite : (I 2 : Set S).Infinite
  le_closure : ∀ {x : S}, x ≠ 0 → ∀ c : ℕ, ∃ m : ℕ,
    I m ≤ AddSubgroup.closure {y | ∃ s ∈ I c, ∃ t ∈ I c, y = s * x * t}
  annihilating : ∀ (F : Finset S) {a₀ : S}, a₀ ≠ 0 → ∀ c : ℕ,
    ∃ r ∈ I c, ∃ s ∈ I c, s ≠ 0 ∧ a₀ * r ≠ 0 ∧ ∀ a ∈ F, s * a * r = 0
  annihilating' : ∀ (F : Finset S) {a₀ : S}, a₀ ≠ 0 → a₀ ∈ I 1 → ∀ c : ℕ,
    ∃ r ∈ I c, ∃ s ∈ I c, s ≠ 0 ∧ a₀ * r ≠ r * a₀ ∧ ∀ a ∈ F, s * a * r = 0

variable {I : ℕ → AddSubgroup S}

/-- Primeness: the product `x * w * z` of nonzero `x` and `z` is nonzero for some `w`. -/
private theorem IsSeparating.exists_mul_mul_ne_zero (hI : IsSeparating I) {x z : S} (hx : x ≠ 0)
    (hz : z ≠ 0) (c : ℕ) : ∃ w ∈ I c, x * w * z ≠ 0 := by
  by_contra! hcon
  obtain ⟨m, hm⟩ := hI.le_closure hz c
  have h1 : I m ≤ (AddMonoidHom.mulLeft x).ker := by
    refine hm.trans ((AddSubgroup.closure_le _).2 ?_)
    rintro _ ⟨s, hs, t, _, rfl⟩
    change x * (s * z * t) = 0
    rw [← mul_assoc, ← mul_assoc, hcon s hs, zero_mul]
  obtain ⟨m', hm'⟩ := hI.le_closure hx m
  have h2 : I m' ≤ ⊥ := by
    refine hm'.trans ((AddSubgroup.closure_le _).2 ?_)
    rintro _ ⟨s, _, t, ht, rfl⟩
    change s * x * t = 0
    rw [mul_assoc, show x * t = 0 from h1 ht, mul_zero]
  obtain ⟨r, hr, _, _, _, hr0, _⟩ := hI.annihilating ∅ hx m'
  exact hr0 (by rw [show r = 0 from h2 hr, mul_zero])

private theorem commutator_mem_left {G : Type*} [Group G] {N : Subgroup G} {g e : G} (hg : g ∈ N)
    (h : ∀ n ∈ N, e * n * e⁻¹ ∈ N) : g * e * g⁻¹ * e⁻¹ ∈ N := by
  have := mul_mem hg (h _ (inv_mem hg))
  convert this using 1; group

private theorem commutator_mem_right {G : Type*} [Group G] {N : Subgroup G} {g e : G} (hg : g ∈ N)
    (h : ∀ n ∈ N, e * n * e⁻¹ ∈ N) : e * g * e⁻¹ * g⁻¹ ∈ N :=
  mul_mem (h _ hg) (inv_mem hg)

/-- If `s` annihilates the entries of `h - 1` from the left, then the entries of `h - 1` give
elementary matrices in every subgroup that contains `h` and is normalized by `elemGroup I c`. -/
private theorem elem_mem_of_mul_sub_one_eq_zero (hI : IsFiltration I) {N : Subgroup (GL₃ S)}
    {c : ℕ} (hN : ∀ e ∈ elemGroup I c, ∀ n ∈ N, e * n * e⁻¹ ∈ N) {h : GL₃ S} (hh : h ∈ N) {s : S}
    (hs : s ∈ I c) (hY : ∀ b l, s * (h.val - 1) b l = 0) {l k a b : Fin 3} (hlk : l ≠ k)
    (hak : a ≠ k) (hab : a ≠ b) {w : S} (hw : w ∈ I c) (y : S) :
    elem a k hak (w * (h.val - 1) b l * (y * s)) ∈ N := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → S, u = fun i ↦ (h.val - 1) i l := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin 3 → S, ψ = Pi.single k (y * s) := ⟨_, rfl⟩
  have hψu : ψ ⬝ᵥ u = 0 := by rw [hψ, single_dotProduct, hu, mul_assoc, hY, mul_zero]
  -- the row `s eₖ` is fixed by `h`, hence by its inverse
  have hrow : (s • (Pi.single k 1 : Fin 3 → S)) ᵥ* h.val = s • (Pi.single k 1 : Fin 3 → S) := by
    have h1 : (s • (Pi.single k 1 : Fin 3 → S)) ᵥ* (h.val - 1) = 0 := by
      ext q
      rw [smul_vecMul, Pi.smul_apply, single_vecMul, smul_eq_mul]
      simpa using hY k q
    rwa [vecMul_sub, vecMul_one, sub_eq_zero] at h1
  have hrow' : s • ((Pi.single k 1 : Fin 3 → S) ᵥ* h⁻¹.val) = s • (Pi.single k 1 : Fin 3 → S) := by
    rw [← smul_vecMul]
    conv_lhs => rw [← hrow]
    rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  -- the commutator of `h` with `1 + y s E_{lk}` is the transvection `1 + u ψ`
  have hT : h * elem l k hlk (y * s) * h⁻¹ * (elem l k hlk (y * s))⁻¹ = transvec u ψ hψu 1 := by
    rw [mul_inv_eq_iff_eq_mul, elem, conj_transvec]
    refine Units.ext ?_
    rw [transvec_mul_val, transvec_val, hψ, single_dotProduct, Pi.single_eq_of_ne hlk.symm,
      mul_smul y s, hrow', one_smul]
    simp only [mul_zero, zero_mul, zero_smul, vecMulVec_zero, add_zero]
    have e1 : h.val *ᵥ Pi.single l 1 = u + Pi.single l 1 := by
      ext p
      rw [mulVec_single_one, hu]
      simp [Matrix.sub_apply, Matrix.one_apply, Pi.single_apply]
    have e2 : y • s • (Pi.single k 1 : Fin 3 → S) = Pi.single k (y * s) := by
      ext p
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp
    rw [e1, mul_smul, e2, add_vecMulVec, add_assoc]
  have h1 : transvec u ψ hψu 1 ∈ N :=
    hT ▸ commutator_mem_left hh (hN _ (elem_mem hlk (hI.mul_left y hs)))
  have h2 := commutator_mem_right h1 (hN _ (elem_mem hab hw))
  convert h2 using 1
  rw [eq_mul_inv_iff_mul_eq, conj_transvec]
  refine Units.ext ?_
  rw [elem, transvec_mul_val, transvec_val, elem_mulVec, vecMul_elem_inv, hψ,
    Pi.single_eq_of_ne hak, single_dotProduct, hu]
  simp only [zero_mul, Pi.single_zero, sub_zero, one_smul, one_mul, mul_one]
  have h3 : w * (h.val - 1) b l * (y * s) * (h.val - 1) k l = 0 := by
    rw [mul_assoc, mul_assoc y, hY, mul_zero, mul_zero]
  have h4 : vecMulVec (Pi.single a 1) ((w * (h.val - 1) b l * (y * s)) • Pi.single k 1) =
      vecMulVec (Pi.single a (w * (h.val - 1) b l)) (Pi.single k (y * s)) := by
    ext p q
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp
  rw [h3, zero_smul, vecMulVec_zero, add_zero, add_vecMulVec, h4, add_assoc,
    add_comm (vecMulVec (Pi.single a _) _)]

/-- A matrix `g ≠ 1` with diagonal entries in `1 + I 1` does not commute with some matrix
`r E_{ij}`, where `r` is annihilated from the left as in `IsSeparating`. -/
private theorem exists_not_commute_single (hI : IsSeparating I) {g : GL₃ S} (hg1 : g ≠ 1)
    (hdiag : ∀ i, g.val i i - 1 ∈ I 1) (F : Finset S) (c : ℕ) :
    ∃ (i j : Fin 3) (_ : i ≠ j), ∃ r ∈ I c, ∃ s ∈ I c, s ≠ 0 ∧ (∀ a ∈ F, s * a * r = 0) ∧
      g.val * Matrix.single i j r ≠ Matrix.single i j r * g.val := by
  by_cases hoff : ∃ a i, a ≠ i ∧ g.val a i ≠ 0
  · obtain ⟨a, i, hai, h0⟩ := hoff
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
    obtain ⟨r, hr, s, hs, hs0, h1, h2⟩ := hI.annihilating F h0 c
    refine ⟨i, j, hj.symm, r, hr, s, hs, hs0, h2, fun h3 ↦ h1 ?_⟩
    have h4 := congrFun (congrFun h3 a) j
    rwa [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ hai] at h4
  · push Not at hoff
    obtain ⟨i, hi⟩ : ∃ i, g.val i i - 1 ≠ 0 := by
      by_contra! hcon
      refine hg1 (Units.ext ?_)
      ext a b
      by_cases hab : a = b
      · subst hab
        rw [sub_eq_zero.1 (hcon a)]; simp
      · rw [hoff a b hab]; simp [Matrix.one_apply_ne hab]
    obtain ⟨r, hr, s, hs, hs0, h1, h2⟩ := hI.annihilating' F hi (hdiag i) c
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
    obtain ⟨k, hki, hkj, _⟩ := exists_third i j hj.symm
    have key : ∀ a b, g.val * Matrix.single a b r = Matrix.single a b r * g.val →
        g.val a a * r = r * g.val b b := by
      intro a b h3
      have h4 := congrFun (congrFun h3 a) b
      rwa [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same] at h4
    by_contra! hcon
    have e1 := key i j (hcon i j hj.symm r hr s hs hs0 h2)
    have e2 := key k i (hcon k i hki r hr s hs hs0 h2)
    have e3 := key k j (hcon k j hkj r hr s hs hs0 h2)
    exact h1 (by rw [sub_mul, mul_sub, one_mul, mul_one, e1, ← e3, e2])

/-- A subgroup that is normalized by `elemGroup I c` and contains a matrix `g ≠ 1` with diagonal
entries in `1 + I 1` contains an elementary matrix different from `1`. -/
private theorem exists_elem_mem (hI : IsSeparating I) {N : Subgroup (GL₃ S)} {c : ℕ}
    (hN : ∀ e ∈ elemGroup I c, ∀ n ∈ N, e * n * e⁻¹ ∈ N) {g : GL₃ S} (hg : g ∈ N) (hg1 : g ≠ 1)
    (hdiag : ∀ i, g.val i i - 1 ∈ I 1) :
    ∃ (i j : Fin 3) (h : i ≠ j) (x : S), x ≠ 0 ∧ elem i j h x ∈ N := by
  classical
  obtain ⟨F, hF1, hFg⟩ : ∃ F : Finset S, 1 ∈ F ∧ ∀ a b, g.val a b ∈ F :=
    ⟨insert 1 (Finset.univ.image fun p : Fin 3 × Fin 3 ↦ g.val p.1 p.2),
      Finset.mem_insert_self _ _, fun a b ↦ Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩)⟩
  obtain ⟨i, j, hij, r, hr, s, hs, hs0, hsF, hne⟩ :=
    exists_not_commute_single hI hg1 hdiag F c
  obtain ⟨e, he⟩ : ∃ e, e = elem i j hij r := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = g * e * g⁻¹ * e⁻¹ := ⟨_, rfl⟩
  have hhN : h ∈ N := hh ▸ commutator_mem_left hg (hN e (he ▸ elem_mem hij hr))
  have hh1 : h ≠ 1 := by
    intro h1
    rw [hh, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    have h2 := congrArg Units.val h1
    rw [Units.val_mul, Units.val_mul, he, elem_val, mul_add, add_mul, mul_one, one_mul] at h2
    exact hne (add_left_cancel h2)
  have hY : ∀ b l, s * (h.val - 1) b l = 0 := by
    intro b l
    have h1 : h.val - 1 = g.val * Matrix.single i j r * g⁻¹.val - Matrix.single i j r
        - g.val * Matrix.single i j r * (g⁻¹.val * Matrix.single i j r) := by
      rw [hh, Units.val_mul, Units.val_mul, Units.val_mul, he, elem_val, elem_inv_val, mul_add,
        add_mul, mul_one, Units.mul_inv]
      noncomm_ring
    have h2 : ∀ M : Matrix (Fin 3) (Fin 3) S, s * (g.val * Matrix.single i j r * M) b l = 0 := by
      intro M
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : p = i
      · subst hp
        rw [Matrix.single_mul_apply_same, ← mul_assoc, ← mul_assoc, hsF _ (hFg b p), zero_mul]
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hp, mul_zero, mul_zero]
    have h3 : s * Matrix.single i j r b l = 0 := by
      rw [Matrix.single_apply]
      split_ifs
      · simpa using hsF 1 hF1
      · exact mul_zero _
    rw [h1, Matrix.sub_apply, Matrix.sub_apply, mul_sub, mul_sub, h2, h2, h3]
    simp
  obtain ⟨b, l, hbl⟩ : ∃ b l, (h.val - 1) b l ≠ 0 := by
    by_contra! hcon
    refine hh1 (Units.ext (sub_eq_zero.1 ?_))
    ext b l
    exact hcon b l
  obtain ⟨a, k, hab, hlk, hak⟩ : ∃ a k : Fin 3, a ≠ b ∧ l ≠ k ∧ a ≠ k := by
    clear hbl
    revert b l; decide
  obtain ⟨y, _, hy⟩ := hI.exists_mul_mul_ne_zero hbl hs0 0
  obtain ⟨w, hw, hw0⟩ := hI.exists_mul_mul_ne_zero
    (fun h1 ↦ hs0 (by rw [← one_mul s, h1, zero_mul]) : (1 : S) ≠ 0) hy c
  refine ⟨a, k, hak, _, ?_,
    elem_mem_of_mul_sub_one_eq_zero hI.toIsFiltration hN hhN hs hY hlk hak hab hw y⟩
  rw [one_mul] at hw0
  simpa only [mul_assoc] using hw0

/-- A subgroup that is normalized by `elemGroup I c` and contains an elementary matrix different
from `1` contains some `elemGroup I m`. -/
private theorem exists_elemGroup_le_of_elem_mem (hI : IsSeparating I) {N : Subgroup (GL₃ S)}
    {c : ℕ} (hN : ∀ e ∈ elemGroup I c, ∀ n ∈ N, e * n * e⁻¹ ∈ N) {i j : Fin 3} (hij : i ≠ j)
    {x : S} (hx : x ≠ 0) (h : elem i j hij x ∈ N) : ∃ m, elemGroup I m ≤ N := by
  have right : ∀ {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {d : ℕ},
      (∀ s ∈ I d, ∀ t ∈ I d, elem i j hij (s * x * t) ∈ N) →
      ∀ s ∈ I (d + c), ∀ t ∈ I (d + c), elem i k hik (s * x * t) ∈ N := by
    intro i j k hij hjk hik d hQ s hs t ht
    have : AddSubgroup.closure {y | ∃ s ∈ I d, ∃ t ∈ I c, y = s * t} ≤
        (entries N _ _ (single_dotProduct_single_of_ne hik)).comap
          (AddMonoidHom.mulLeft (s * x)) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      change elem i k hik (s * x * (t₁ * t₂)) ∈ N
      rw [← mul_assoc, elem_mul hij hjk hik]
      exact commutator_mem_left (hQ s (hI.anti (Nat.le_add_right d c) hs) t₁ ht₁)
        (hN _ (elem_mem hjk ht₂))
    exact this (hI.split ht)
  have left : ∀ {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) {d : ℕ},
      (∀ s ∈ I d, ∀ t ∈ I d, elem i j hij (s * x * t) ∈ N) →
      ∀ s ∈ I (d + c), ∀ t ∈ I (d + c), elem k j hkj (s * x * t) ∈ N := by
    intro i j k hij hki hkj d hQ s hs t ht
    have : AddSubgroup.closure {y | ∃ s ∈ I c, ∃ t ∈ I d, y = s * t} ≤
        (entries N _ _ (single_dotProduct_single_of_ne hkj)).comap
          (AddMonoidHom.mulRight (x * t)) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      change elem k j hkj (s₁ * s₂ * (x * t)) ∈ N
      rw [mul_assoc, ← mul_assoc s₂, elem_mul hki hij hkj]
      exact commutator_mem_right (hQ s₂ hs₂ t (hI.anti (Nat.le_add_right d c) ht))
        (hN _ (elem_mem hki hs₁))
    rw [add_comm] at hs
    have h1 : elem k j hkj (s * (x * t)) ∈ N := this (hI.split hs)
    rwa [← mul_assoc] at h1
  obtain ⟨k, hki, hkj, hall⟩ := exists_third i j hij
  have q0 : ∀ s ∈ I c, ∀ t ∈ I c, elem j k hkj.symm (s * x * t) ∈ N := by
    intro s hs t ht
    have h1 : elem i k hki.symm (x * t) ∈ N := by
      rw [elem_mul hij hkj.symm hki.symm]
      exact commutator_mem_left h (hN _ (elem_mem hkj.symm ht))
    rw [mul_assoc, elem_mul hij.symm hki.symm hkj.symm]
    exact commutator_mem_right h1 (hN _ (elem_mem hij.symm hs))
  have q1 := right hkj.symm hki hij.symm q0
  have q2 := left hkj.symm hij hki.symm q0
  have q3 := left hij.symm hkj hki q1
  have q4 := right hki.symm hkj hij q2
  have q5 := right hki hij hkj q3
  obtain ⟨m, hm⟩ := hI.le_closure hx (c + c + c + c)
  refine ⟨m, ?_⟩
  have key : ∀ {i j : Fin 3} (hij : i ≠ j) {d : ℕ}, d ≤ c + c + c + c →
      (∀ s ∈ I d, ∀ t ∈ I d, elem i j hij (s * x * t) ∈ N) → ∀ a ∈ I m, elem i j hij a ∈ N := by
    intro i j hij d hd hQ a ha
    have : AddSubgroup.closure {y | ∃ s ∈ I (c + c + c + c), ∃ t ∈ I (c + c + c + c),
        y = s * x * t} ≤ entries N _ _ (single_dotProduct_single_of_ne hij) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨s, hs, t, ht, rfl⟩
      exact hQ s (hI.anti hd hs) t (hI.anti hd ht)
    exact this (hm ha)
  rw [elemGroup, Subgroup.closure_le]
  rintro _ ⟨a, b, hab, y, hy, rfl⟩
  rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact key hab (by lia) q4 y hy
  · exact key hab (by lia) q2 y hy
  · exact key hab (by lia) q1 y hy
  · exact absurd rfl hab
  · exact key hab (by lia) q0 y hy
  · exact key hab (by lia) q3 y hy
  · exact key hab (by lia) q5 y hy
  · exact absurd rfl hab

/-- A nontrivial subgroup of `elemGroup I 2` that is normalized by `elemGroup I c`, for some
`2 ≤ c`, contains some `elemGroup I m` with `2 ≤ m`. -/
private theorem exists_subgroupOf_le (hI : IsSeparating I) {N : Subgroup (elemGroup I 2)}
    (hne : N ≠ ⊥) {c : ℕ} (hc : 2 ≤ c)
    (hN : ∀ e : elemGroup I 2, (e : GL₃ S) ∈ elemGroup I c → ∀ n ∈ N, e * n * e⁻¹ ∈ N) :
    ∃ m, 2 ≤ m ∧ (elemGroup I m).subgroupOf (elemGroup I 2) ≤ N := by
  have hN' : ∀ e ∈ elemGroup I c, ∀ n ∈ N.map (elemGroup I 2).subtype,
      e * n * e⁻¹ ∈ N.map (elemGroup I 2).subtype := by
    rintro e he _ ⟨n, hn, rfl⟩
    have h3 := hN ⟨e, elemGroup_anti hI.toIsFiltration hc he⟩ he n hn
    have h4 := Subgroup.mem_map_of_mem (elemGroup I 2).subtype h3
    rwa [map_mul, map_mul, map_inv] at h4
  obtain ⟨g, hg1⟩ := N.ne_bot_iff_exists_ne_one.1 hne
  obtain ⟨i, j, hij, x, hx, h⟩ := exists_elem_mem hI hN'
    (Subgroup.mem_map_of_mem (elemGroup I 2).subtype g.2)
    (fun h ↦ hg1 (Subtype.ext (Subtype.ext h))) fun i ↦ by
      have := hI.anti one_le_two (sub_one_mem hI.toIsFiltration (g : elemGroup I 2).2 i i)
      simpa using this
  obtain ⟨m, hm⟩ := exists_elemGroup_le_of_elem_mem hI hN' hij hx h
  refine ⟨max m 2, le_max_right _ _, fun g hg ↦ ?_⟩
  obtain ⟨n, hn, hng⟩ :=
    hm (elemGroup_anti hI.toIsFiltration (le_max_left _ _) (Subgroup.mem_subgroupOf.1 hg))
  have h5 : n = g := Subtype.ext hng
  rwa [← h5]

/-- The elementary matrix with entry `a` at `(0, 2)`, for `a` in `I 2`. -/
private def cornerElem (a : I 2) : elemGroup I 2 := ⟨elem 0 2 (by decide) a, elem_mem _ a.2⟩

private theorem cornerElem_injective : Function.Injective (cornerElem (I := I)) := by
  intro a b hab
  have h3 := congrArg (fun g : elemGroup I 2 ↦ (g : GL₃ S).val 0 2) hab
  simp only [cornerElem, elem_val, Matrix.add_apply, Matrix.single_apply_same] at h3
  exact Subtype.ext (add_left_cancel h3)

/-- If the filtration `I` is separating and `elemGroup I 2` is finitely generated, then the group
`elemGroup I 2` is hereditarily just infinite. -/
theorem isHereditarilyJustInfinite_elemGroup (hI : IsSeparating I)
    (hfg : Group.FG (elemGroup I 2)) : IsHereditarilyJustInfinite (elemGroup I 2) := by
  have : Infinite (I 2) := hI.infinite.to_subtype
  have hinf : Infinite (elemGroup I 2) := .of_injective _ cornerElem_injective
  refine ⟨hinf, isResiduallyFinite_elemGroup hI.toIsFiltration (fun _ ↦ hI.eq_zero) hfg,
    fun N hN hne ↦ ?_⟩
  obtain ⟨m, hm2, hm⟩ :=
    exists_subgroupOf_le hI hne le_rfl fun e _ n hn ↦ hN.conj_mem n hn e
  have hNfin : N.FiniteIndex :=
    have := finiteIndex_elemGroup hI.toIsFiltration hfg m
    Subgroup.finiteIndex_of_le hm
  refine ⟨?_, fun M hM hMne ↦ ?_⟩
  · by_contra hcon
    rw [not_infinite_iff_finite] at hcon
    have : Finite (elemGroup I 2 ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (elemGroup I 2) := Finite.of_subgroup_quotient N
    exact not_finite (elemGroup I 2)
  · obtain ⟨m', _, hm'⟩ := exists_subgroupOf_le hI (N := M.map N.subtype)
      (by rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective]) hm2 (by
        rintro e he _ ⟨n, hn, rfl⟩
        have h4 := Subgroup.mem_map_of_mem N.subtype
          (hM.conj_mem n hn ⟨e, hm (Subgroup.mem_subgroupOf.2 he)⟩)
        rwa [map_mul, map_mul, map_inv] at h4)
    have h1 : (M.map N.subtype).FiniteIndex :=
      have := finiteIndex_elemGroup hI.toIsFiltration hfg m'
      Subgroup.finiteIndex_of_le hm'
    rw [← Subgroup.comap_map_eq_self_of_injective N.subtype_injective M]
    change ((M.map N.subtype).subgroupOf N).FiniteIndex
    infer_instance

end normal

/-! ### Linear representations -/

section linear

open Matrix

/-- Commuting matrices with square `1` over a field in which `2 ≠ 0` are finitely many. -/
private theorem finite_of_commute_of_mul_self_eq_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {n : ℕ} (A : Set (Matrix (Fin n) (Fin n) K)) (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hsq : ∀ a ∈ A, a * a = 1) : A.Finite := by
  have hB : IsMulCommutative (Algebra.adjoin K A) :=
    Algebra.isMulCommutative_adjoin K fun a ha b hb _ ↦ hcomm a ha b hb
  let : CommRing (Algebra.adjoin K A) :=
    { (inferInstance : Ring (Algebra.adjoin K A)) with mul_comm := hB.is_comm.comm }
  have : IsArtinianRing (Algebra.adjoin K A) := IsArtinianRing.of_finite K _
  have hspec : Finite (PrimeSpectrum (Algebra.adjoin K A)) := inferInstance
  have hclopen : Finite (TopologicalSpace.Clopens (PrimeSpectrum (Algebra.adjoin K A))) :=
    Finite.of_injective (fun U ↦ (U : Set (PrimeSpectrum (Algebra.adjoin K A))))
      SetLike.coe_injective
  have h3 : Finite {e : Algebra.adjoin K A // IsIdempotentElem e} :=
    Finite.of_equiv _ PrimeSpectrum.isIdempotentElemEquivClopens.symm.toEquiv
  have h4 : ∀ a ∈ A, IsIdempotentElem ((2 : K)⁻¹ • (1 - a)) := by
    intro a ha
    have h5 : (1 - a) * (1 - a) = (2 : K) • (1 - a) := by
      rw [sub_mul, mul_sub, mul_sub, hsq a ha, two_smul]
      simp only [mul_one, one_mul]
      abel
    rw [IsIdempotentElem, smul_mul_smul_comm, h5, smul_smul, inv_mul_cancel_right₀ h2]
  have h6 : ∀ a ∈ A, (2 : K)⁻¹ • (1 - a) ∈ Algebra.adjoin K A := fun a ha ↦
    Subalgebra.smul_mem _ (sub_mem (one_mem _) (Algebra.subset_adjoin ha)) _
  have h7 : Function.Injective fun a : A ↦
      (⟨⟨_, h6 a a.2⟩, Subtype.ext (h4 a a.2)⟩ :
        {e : Algebra.adjoin K A // IsIdempotentElem e}) := by
    intro a b hab
    have h8 : (2 : K)⁻¹ • (1 - (a : Matrix (Fin n) (Fin n) K)) = (2 : K)⁻¹ • (1 - b) :=
      congrArg (fun e ↦ (e.1 : Matrix (Fin n) (Fin n) K)) hab
    exact Subtype.ext (sub_right_injective (smul_right_injective _ (inv_ne_zero h2) h8))
  exact Set.finite_coe_iff.1 (Finite.of_injective _ h7)

private theorem one_add_pow_two_pow {T : Type*} [Ring T] (h : (2 : T) = 0) (w : T) (j : ℕ) :
    (1 + w) ^ 2 ^ j = 1 + w ^ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_two, add_mul, mul_add, mul_add, ← pow_two (w ^ 2 ^ j)]
    simp only [mul_one, one_mul]
    rw [add_assoc, ← add_assoc (w ^ 2 ^ j), ← two_mul, h, zero_mul, zero_add]

private theorem matrix_two_eq_zero {T : Type*} [Ring T] (h : (2 : T) = 0) {n : ℕ} :
    (2 : Matrix (Fin n) (Fin n) T) = 0 := by
  rw [← map_ofNat (Matrix.scalar (Fin n)) 2, h, map_zero]

/-- In characteristic two, an `n × n` matrix of two-power order has order at most `2 ^ k` when
`n ≤ 2 ^ k`. -/
private theorem pow_two_pow_eq_one {K : Type*} [Field K] (h2 : (2 : K) = 0) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {l : ℕ} (h : M ^ 2 ^ l = 1) {k : ℕ} (hk : n ≤ 2 ^ k) :
    M ^ 2 ^ k = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w, M = 1 + w := ⟨M - 1, by abel⟩
  rw [one_add_pow_two_pow (matrix_two_eq_zero h2)] at h ⊢
  have h3 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (⟨2 ^ l, by simpa using h⟩ :
    IsNilpotent w)
  have h4 : w ^ n = 0 := by
    have := Matrix.aeval_self_charpoly w
    rwa [sub_eq_zero.1 h3.eq_zero, Fintype.card_fin, map_pow, Polynomial.aeval_X] at this
  rw [pow_eq_zero_of_le hk h4, add_zero]

variable {S : Type*} [Ring S]

/-- The matrix `elem 0 1 y * elem 1 0 y - 1`. -/
private def rankTwo (y : S) : Matrix (Fin 3) (Fin 3) S := !![y * y, y, 0; y, 0, 0; 0, 0, 0]

private theorem elem_mul_elem_val (y : S) :
    (elem 0 1 (by decide) y * elem 1 0 (by decide) y).val = 1 + rankTwo y := by
  rw [Units.val_mul, elem_val, elem_val]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rankTwo, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply]

private theorem rankTwo_pow (y : S) (j : ℕ) (h2 : (2 : S) = 0) :
    rankTwo y ^ 2 ^ (j + 1) = Matrix.diagonal (fun _ ↦ (y * y) ^ 2 ^ j) *
      (rankTwo y ^ 2 ^ j + !![1, 0, 0; 0, 1, 0; 0, 0, 0]) := by
  obtain ⟨e, he⟩ : ∃ e : Matrix (Fin 3) (Fin 3) S, e = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := ⟨_, rfl⟩
  rw [← he]
  have hze : rankTwo y * e = rankTwo y := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [rankTwo, he, Matrix.mul_apply, Fin.sum_univ_three]
  have hez : e * rankTwo y = rankTwo y := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [rankTwo, he, Matrix.mul_apply, Fin.sum_univ_three]
  have hee : e * e = e := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [he, Matrix.mul_apply, Fin.sum_univ_three]
  induction j with
  | zero =>
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rankTwo, he, pow_two, Matrix.mul_apply, Fin.sum_univ_three, mul_assoc, mul_add]
  | succ j ih =>
    have hcz : Commute (Matrix.diagonal fun _ ↦ (y * y) ^ 2 ^ j) (rankTwo y) := by
      have h0 : Commute ((y * y) ^ 2 ^ j) y :=
        ((Commute.refl y).mul_left (Commute.refl y)).pow_left _
      ext a b
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      fin_cases a <;> fin_cases b <;> simp [rankTwo, h0.eq, (h0.mul_right h0).eq]
    have hce : Commute (Matrix.diagonal fun _ ↦ (y * y) ^ 2 ^ j) e := by
      ext a b
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      fin_cases a <;> fin_cases b <;> simp [he]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ j = m + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
    have hwe : rankTwo y ^ 2 ^ j * e = rankTwo y ^ 2 ^ j := by
      rw [hm, pow_succ, mul_assoc, hze]
    have hew : e * rankTwo y ^ 2 ^ j = rankTwo y ^ 2 ^ j := by
      rw [hm, pow_succ', ← mul_assoc, hez]
    have hsq : (rankTwo y ^ 2 ^ j + e) ^ 2 = rankTwo y ^ 2 ^ (j + 1) + e := by
      rw [pow_two, add_mul, mul_add, mul_add, hwe, hew, hee, add_assoc,
        ← add_assoc (rankTwo y ^ 2 ^ j), ← two_mul, matrix_two_eq_zero h2, zero_mul, zero_add,
        ← pow_two, ← pow_mul, ← pow_succ]
    have hdiag : (Matrix.diagonal fun _ : Fin 3 ↦ (y * y) ^ 2 ^ j) ^ 2 =
        Matrix.diagonal fun _ ↦ (y * y) ^ 2 ^ (j + 1) := by
      rw [Matrix.diagonal_pow]
      congr 1
      funext i
      rw [Pi.pow_apply, ← pow_mul, ← pow_succ]
    rw [← hsq, ← hdiag, ← ((hcz.pow_right _).add_right hce).mul_pow, ← ih, ← pow_mul,
      ← pow_succ]

private theorem rankTwo_pow_apply (y : S) (j : ℕ) (h2 : (2 : S) = 0) :
    (rankTwo y ^ 2 ^ j) 0 1 = y ^ (2 ^ (j + 1) - 1) := by
  induction j with
  | zero => simp [rankTwo]
  | succ j ih =>
    have h3 : (!![1, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) S) 0 1 = 0 := by simp
    rw [rankTwo_pow y j h2, Matrix.diagonal_mul, Matrix.add_apply, ih, ← pow_two, ← pow_mul, h3,
      add_zero, ← pow_add]
    congr 1
    have h4 : 0 < 2 ^ j := by positivity
    rw [pow_succ 2 (j + 1), pow_succ 2 j]
    lia

private theorem rankTwo_pow_eq_zero (y : S) (h2 : (2 : S) = 0) {N : ℕ} (hN : y ^ N = 0) :
    rankTwo y ^ 2 ^ (N + 1) = 0 := by
  have h3 : (y * y) ^ 2 ^ N = 0 := by
    rw [← pow_two, ← pow_mul]
    exact pow_eq_zero_of_le (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ two_pos)) hN
  rw [rankTwo_pow y N h2, h3]
  simp

/-- If `I 2` contains nilpotent elements of arbitrarily large nilpotency index, then
`elemGroup I 2` has no faithful finite-dimensional linear representation. -/
private theorem not_injective_of_exists_nilpotent {I : ℕ → AddSubgroup S} (hI : IsSeparating I)
    (hnil : ∀ N₀ : ℕ, ∃ y ∈ I 2, (∃ N, y ^ N = 0) ∧ y ^ N₀ ≠ 0) {K : Type*} [Field K] {n : ℕ}
    (ρ : elemGroup I 2 →* GL (Fin n) K) : ¬ Function.Injective ρ := by
  intro hρ
  by_cases h2 : (2 : K) = 0
  · -- the products `elem 0 1 y * elem 1 0 y` have unbounded two-power orders
    obtain ⟨y, hy, ⟨N, hN⟩, hy0⟩ := hnil (2 ^ (n + 1) - 1)
    let g : elemGroup I 2 := ⟨elem 0 1 (by decide) y * elem 1 0 (by decide) y,
      mul_mem (elem_mem _ hy) (elem_mem _ hy)⟩
    have hg : ∀ j, ((g ^ 2 ^ j : elemGroup I 2) : GL₃ S).val = 1 + rankTwo y ^ 2 ^ j := fun j ↦ by
      rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, elem_mul_elem_val,
        one_add_pow_two_pow (matrix_two_eq_zero hI.two)]
    have hg1 : g ^ 2 ^ (N + 1) = 1 := by
      refine Subtype.ext (Units.ext ?_)
      rw [hg, rankTwo_pow_eq_zero y hI.two hN, add_zero]
      rfl
    have h3 : (ρ g).val ^ 2 ^ (N + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hg1, map_one, Units.val_one]
    have h4 := pow_two_pow_eq_one h2 h3 (k := n) Nat.lt_two_pow_self.le
    have h5 : g ^ 2 ^ n = 1 := by
      refine hρ (Units.ext ?_)
      rw [map_pow, map_one, Units.val_pow_eq_pow_val, h4, Units.val_one]
    have h6 : rankTwo y ^ 2 ^ n = 0 := by
      have h7 : (1 : Matrix (Fin 3) (Fin 3) S) = 1 + rankTwo y ^ 2 ^ n := by rw [← hg n, h5]; rfl
      simpa using h7
    refine hy0 ?_
    rw [← rankTwo_pow_apply y n hI.two, h6]
    rfl
  · -- the elementary matrices at `(0, 2)` are infinitely many commuting involutions
    have hadd : ∀ a b : I 2, cornerElem (a + b) = cornerElem a * cornerElem b := fun a b ↦
      Subtype.ext (elem_add (by decide : (0 : Fin 3) ≠ 2) _ _)
    have hinj : Function.Injective fun a : I 2 ↦ (ρ (cornerElem a)).val :=
      fun a b hab ↦ cornerElem_injective (hρ (Units.ext hab))
    have hfin := finite_of_commute_of_mul_self_eq_one h2
      (Set.range fun a : I 2 ↦ (ρ (cornerElem a)).val) (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        change (ρ (cornerElem a)).val * (ρ (cornerElem b)).val =
          (ρ (cornerElem b)).val * (ρ (cornerElem a)).val
        rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, ← hadd, ← hadd, add_comm]) (by
        rintro _ ⟨a, rfl⟩
        have h3 : cornerElem a * cornerElem a = 1 := by
          rw [← hadd]
          refine Subtype.ext ?_
          change elem 0 2 (by decide : (0 : Fin 3) ≠ 2) ((a : S) + a) = 1
          rw [← two_mul, hI.two, zero_mul, elem_zero]
        change (ρ (cornerElem a)).val * (ρ (cornerElem a)).val = 1
        rw [← Units.val_mul, ← map_mul, h3, map_one, Units.val_one])
    have : Finite (I 2) := (Set.finite_range_iff hinj).1 hfin
    exact hI.infinite (Set.toFinite _)

end linear

private theorem isSeparating_level : IsSeparating level where
  two := two_eq_zero
  zero := mem_level_zero
  anti := level_anti
  mul := mul_mem_level
  split := mem_closure_mul
  eq_zero := eq_zero_of_mem_level
  infinite := infinite_level_two
  le_closure := level_le_closure
  annihilating := exists_annihilating_mul_ne_zero
  annihilating' := exists_annihilating_not_commute

/--
**Not every finitely generated hereditarily just infinite group is linear.** There is a finitely
generated hereditarily just infinite group $G$ such that for no field $K$ and no natural number
$n$ is there an injective group homomorphism $G \to \mathrm{GL}_n(K)$.

This answers Kourovka Problem 15.18(b) negatively.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 15.18 (L. Bartholdi, R. I.
Grigorchuk, Z. Šunić) (not read; unverified); resolution: M. Ershov and A. Jaikin-Zapirain, Groups
of positive weighted deficiency and their applications, J. Reine Angew. Math. 677 (2013), 71-134,
arXiv:1007.1489, https://arxiv.org/abs/1007.1489 (not read; unverified).
-/
public theorem fgHereditarilyJustInfiniteIsLinear_refuted :
    ¬ fgHereditarilyJustInfiniteIsLinear := by
  intro h
  obtain ⟨T, hfin, hT, hgen⟩ := exists_finite_generators
  have hfg := fg_elemGroup hfin hT hgen
  obtain ⟨K, _, n, ρ, hρ⟩ :=
    h (elemGroup level 2) hfg (isHereditarilyJustInfinite_elemGroup isSeparating_level hfg)
  exact not_injective_of_exists_nilpotent isSeparating_level exists_nilpotent ρ hρ

end MathlibExt.GroupTheory.HereditarilyJustInfiniteGroupsKourovka15Problem18Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# List colouring planar bipartite graphs (Erdős Problem 630)

Erdős Problem 630 (Erdős, Rubin and Taylor): does every planar bipartite graph `G` have list
chromatic number `χ_L(G) ≤ 3`?
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.CombinatorialNullstellensatz

@[expose] public section

namespace MathlibExt.GraphTheory.PlanarBipartiteChoosabilityErdosProblem630Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #630, https://www.erdosproblems.com/630 (status PROVED
(LEAN)). UnsolvedMath record UM-30006958 (`EP-630`), dataset ulamai/UnsolvedMath v1.8.0.

Graphs are finite. Planarity is MathlibExt's `SimpleGraph.IsPlanar` (a crossing-free straight-line
drawing), equivalent to planarity for finite simple graphs by Fáry's theorem; `χ_L(G) ≤ q` is
MathlibExt's `SimpleGraph.IsListColorable q` (every assignment of lists of at least `q` colours
admits a proper colouring from the lists).
-/

/-- Erdős Problem 630 (Erdős, Rubin and Taylor): every finite planar bipartite graph has list
chromatic number at most `3`. Planarity is `SimpleGraph.IsPlanar` (a crossing-free straight-line
drawing, equivalent to planarity for finite graphs by Fáry's theorem). -/
def planarBipartiteThreeChoosable : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsPlanar → G.IsBipartite →
    G.IsListColorable 3

section PermOrbits

variable {α : Type*}

private def permRel (φ : Equiv.Perm α) (x y : α) : Prop :=
  ∃ n : ℤ, (φ ^ n) x = y

private def permSetoid (φ : Equiv.Perm α) : Setoid α where
  r := permRel φ
  iseqv :=
    { refl := fun x => ⟨0, rfl⟩
      symm := fun ⟨n, hn⟩ => ⟨-n, by rw [← hn, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
      trans := fun ⟨n, hn⟩ ⟨m, hm⟩ =>
        ⟨m + n, by rw [zpow_add, Equiv.Perm.mul_apply, hn, hm]⟩ }

private noncomputable def orbitCount [Fintype α] (φ : Equiv.Perm α) : ℕ := by
  classical
  exact Fintype.card (Quotient (permSetoid φ))

private lemma permRel_apply_self (φ : Equiv.Perm α) (x : α) : permRel φ x (φ x) :=
  ⟨1, by simp⟩

private lemma permRel_of_nat (φ : Equiv.Perm α) (x : α) (n : ℕ) :
    permRel φ x ((φ ^ n) x) :=
  ⟨n, by simp⟩

private lemma exists_pos_pow_eq_of_permRel [Finite α] (φ : Equiv.Perm α) {x y : α}
    (h : permRel φ x y) :
    ∃ n : ℕ, (φ ^ n) x = y := by
  obtain ⟨k, rfl⟩ := h
  have hord : 0 < orderOf φ := orderOf_pos φ
  let m : ℕ := (k % (orderOf φ : ℤ)).toNat
  refine ⟨m, ?_⟩
  have hm : (m : ℤ) = k % (orderOf φ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
  have hpow : φ ^ (m : ℤ) = φ ^ k := by
    rw [hm, zpow_mod_orderOf]
  simpa using congrArg (fun f : Equiv.Perm α => f x) hpow

/-- For any permutation `φ` and distinct elements `a ≠ b` in the SAME orbit of `φ`,
`φ * Equiv.swap a b` has exactly one more orbit than `φ`. -/
private lemma orbitCount_mul_swap_of_sameOrbit [Fintype α] [DecidableEq α] (φ : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (hsame : permRel φ a b) :
    orbitCount (φ * Equiv.swap a b) = orbitCount φ + 1 := by
  classical
  let ψ := φ * Equiv.swap a b
  -- Find minimal k ≥ 1 with (φ^k) a = b and minimal l ≥ 1 with (φ^l) b = a.
  have hex_ab : ∃ k : ℕ, 0 < k ∧ (φ ^ k) a = b := by
    obtain ⟨k, hk⟩ := exists_pos_pow_eq_of_permRel φ hsame
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact absurd hk hab
    · exact ⟨k, hpos, hk⟩
  have hex_ba : ∃ l : ℕ, 0 < l ∧ (φ ^ l) b = a := by
    obtain ⟨l, hl⟩ := exists_pos_pow_eq_of_permRel φ ((permSetoid φ).symm hsame)
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact absurd hl.symm hab
    · exact ⟨l, hpos, hl⟩
  let k := Nat.find hex_ab
  have hk_pos : 0 < k := (Nat.find_spec hex_ab).1
  have hk_eq : (φ ^ k) a = b := (Nat.find_spec hex_ab).2
  have hk_min : ∀ i, 0 < i → i < k → (φ ^ i) a ≠ b := fun i hi hlt h =>
    Nat.find_min hex_ab hlt ⟨hi, h⟩
  let l := Nat.find hex_ba
  have hl_pos : 0 < l := (Nat.find_spec hex_ba).1
  have hl_eq : (φ ^ l) b = a := (Nat.find_spec hex_ba).2
  have hl_min : ∀ j, 0 < j → j < l → (φ ^ j) b ≠ a := fun j hj hlt h =>
    Nat.find_min hex_ba hlt ⟨hj, h⟩
  have hno_a_in_ab : ∀ i, 0 < i → i < k → (φ ^ i) a ≠ a := by
    intro i hi hlt hia
    have hlt' : k - i < k := by omega
    have hpos' : 0 < k - i := by omega
    have hki : (φ ^ (k - i)) a = b := by
      rw [← hia, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
      exact hk_eq
    exact hk_min (k - i) hpos' hlt' hki
  have hno_b_in_ba : ∀ j, 0 < j → j < l → (φ ^ j) b ≠ b := by
    intro j hj hlt hjb
    have hlt' : l - j < l := by omega
    have hpos' : 0 < l - j := by omega
    have hlj : (φ ^ (l - j)) b = a := by
      rw [← hjb, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
      exact hl_eq
    exact hl_min (l - j) hpos' hlt' hlj
  -- Define the two halves of the split orbit: A = {φ^i a | 1 ≤ i ≤ k} and B = {φ^j b | 1 ≤ j ≤ l}.
  -- Under ψ = φ * swap a b:
  --   ψ(b) = φ(a), ψ(φ^i a) = φ^(i+1) a for 1 ≤ i < k (since φ^i a ∉ {a, b}), and φ^k a = b!
  --   ψ(a) = φ(b), ψ(φ^j b) = φ^(j+1) b for 1 ≤ j < l (since φ^j b ∉ {a, b}), and φ^l b = a!
  have hpsi_ab : ∀ i, i < k → (ψ ^ (i + 1)) b = (φ ^ (i + 1)) a := by
    intro i
    induction i with
    | zero => intro _; simp [ψ]
    | succ i ih =>
      intro hi
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_a : (φ ^ (i + 1)) a ≠ a := hno_a_in_ab (i + 1) (by omega) hi
      have hne_b : (φ ^ (i + 1)) a ≠ b := hk_min (i + 1) (by omega) hi
      dsimp only [ψ]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  have hpsi_ba : ∀ j, j < l → (ψ ^ (j + 1)) a = (φ ^ (j + 1)) b := by
    intro j
    induction j with
    | zero => intro _; simp [ψ]
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_b : (φ ^ (j + 1)) b ≠ b := hno_b_in_ba (j + 1) (by omega) hj
      have hne_a : (φ ^ (j + 1)) b ≠ a := hl_min (j + 1) (by omega) hj
      dsimp only [ψ]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  have hpsi_k : (ψ ^ k) b = b := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hk', Nat.succ_eq_add_one, hpsi_ab k' (by omega), ← Nat.succ_eq_add_one, ← hk', hk_eq]
  have hpsi_l : (ψ ^ l) a = a := by
    obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [hl', Nat.succ_eq_add_one, hpsi_ba l' (by omega), ← Nat.succ_eq_add_one, ← hl', hl_eq]
  have hpsi_not_same : ¬ permRel ψ a b := by
    intro h
    obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel ψ h
    have hmod : (ψ ^ (n % l)) a = b := by
      have hdiv : ∀ q r, (ψ ^ (l * q + r)) a = (ψ ^ r) a := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_right_comm, pow_add, Equiv.Perm.mul_apply, hpsi_l, ih]
      rw [← hdiv (n / l) (n % l), Nat.div_add_mod, hn]
    have hr : n % l < l := Nat.mod_lt n hl_pos
    rcases Nat.eq_zero_or_pos (n % l) with hz | hpos
    · rw [hz] at hmod; exact hab hmod
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n % l ≠ 0)
      rw [hj, hpsi_ba j (by omega)] at hmod
      exact hno_b_in_ba (j + 1) (by omega) (by omega) hmod
  -- Every x not in the φ-orbit of a has the exact same ψ-orbit and φ-orbit.
  have hpsi_eq_phi_out : ∀ x, ¬ permRel φ a x → ∀ n : ℕ, (ψ ^ n) x = (φ ^ n) x := by
    intro x hx n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hne_a : (φ ^ n) x ≠ a := fun h => hx ((permSetoid φ).symm ⟨n, h⟩)
      have hne_b : (φ ^ n) x ≠ b := fun h =>
        hx ((permSetoid φ).trans hsame ((permSetoid φ).symm ⟨n, h⟩))
      dsimp only [ψ]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  -- Every x in the φ-orbit of a is in either the ψ-orbit of a or the ψ-orbit of b.
  have horb_split : ∀ x, permRel φ a x → permRel ψ a x ∨ permRel ψ b x := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel φ hx
    -- Reduce n modulo k + l since (φ^(k+l)) a = a.
    have hkl : (φ ^ (k + l)) a = a := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, hk_eq, hl_eq]
    have hmod : (φ ^ (n % (k + l))) a = x := by
      have hdiv : ∀ q r, (φ ^ ((k + l) * q + r)) a = (φ ^ r) a := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_right_comm, pow_add, Equiv.Perm.mul_apply, hkl, ih]
      rw [← hdiv (n / (k + l)) (n % (k + l)), Nat.div_add_mod, hn]
    set r := n % (k + l)
    have hr : r < k + l := Nat.mod_lt n (by omega)
    by_cases hr0 : r = 0
    · left
      rw [hr0, pow_zero, Equiv.Perm.coe_one, id_eq] at hmod
      subst hmod
      exact (permSetoid ψ).refl a
    · by_cases hrk : r ≤ k
      · right
        obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        refine ⟨((i + 1 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, hpsi_ab i (by omega), ← Nat.succ_eq_add_one, ← hi]
        exact hmod
      · left
        have hjpos : 0 < r - k := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - k ≠ 0)
        refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
        have hstep : (φ ^ r) a = (φ ^ (j + 1)) b := by
          have : r = (j + 1) + k := by omega
          rw [this, pow_add, Equiv.Perm.mul_apply, hk_eq]
        rw [zpow_natCast, hpsi_ba j (by omega), ← hstep]
        exact hmod
  -- Every ψ-relation implies φ-relation.
  have hpsi_imp_phi : ∀ x y, permRel ψ x y → permRel φ x y := by
    intro x y h
    obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel ψ h
    subst hn
    clear h
    induction n with
    | zero => exact (permSetoid φ).refl x
    | succ n ih =>
      refine (permSetoid φ).trans ih ?_
      rw [pow_succ', Equiv.Perm.mul_apply]
      set z := (ψ ^ n) x
      by_cases hza : z = a
      · rw [hza]
        simp only [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact (permSetoid φ).trans hsame (permRel_apply_self φ b)
      · by_cases hzb : z = b
        · rw [hzb]
          simp only [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          exact (permSetoid φ).trans ((permSetoid φ).symm hsame) (permRel_apply_self φ a)
        · simp only [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
          exact permRel_apply_self φ z
  -- Map Quotient (permSetoid ψ) → Quotient (permSetoid φ): 2-to-1 on [a]_φ, 1-to-1 elsewhere.
  let q_a : Quotient (permSetoid φ) := Quotient.mk (permSetoid φ) a
  let q_a' : Quotient (permSetoid ψ) := Quotient.mk (permSetoid ψ) a
  let q_b' : Quotient (permSetoid ψ) := Quotient.mk (permSetoid ψ) b
  have hne_q : q_a' ≠ q_b' := fun h => hpsi_not_same (Quotient.exact h)
  let proj : Quotient (permSetoid ψ) → Quotient (permSetoid φ) :=
    Quotient.lift (fun x => Quotient.mk (permSetoid φ) x)
      fun x y h => Quotient.sound (hpsi_imp_phi x y h)
  have hcard : Fintype.card (Quotient (permSetoid ψ)) =
      Fintype.card (Quotient (permSetoid φ)) + 1 := by
    have hbij : Fintype.card {q : Quotient (permSetoid ψ) // q ≠ q_b'} =
        Fintype.card (Quotient (permSetoid φ)) := by
      refine Fintype.card_of_bijective (f := fun q => proj q.1) ⟨?_, ?_⟩
      · intro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
        refine Subtype.ext ?_
        obtain ⟨x1, rfl⟩ := Quotient.exists_rep q1
        obtain ⟨x2, rfl⟩ := Quotient.exists_rep q2
        have hphi : permRel φ x1 x2 := Quotient.exact heq
        by_cases hx1 : permRel φ a x1
        · have hx2 : permRel φ a x2 := (permSetoid φ).trans hx1 hphi
          have h1 : permRel ψ a x1 := (horb_split x1 hx1).resolve_right
            (fun hb => hq1 (Quotient.sound ((permSetoid ψ).symm hb)))
          have h2 : permRel ψ a x2 := (horb_split x2 hx2).resolve_right
            (fun hb => hq2 (Quotient.sound ((permSetoid ψ).symm hb)))
          exact Quotient.sound ((permSetoid ψ).trans ((permSetoid ψ).symm h1) h2)
        · obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel φ hphi
          exact Quotient.sound ⟨n, by simpa [hpsi_eq_phi_out x1 hx1 n] using hn⟩
      · intro q
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        by_cases hx : permRel φ a x
        · exact ⟨⟨q_a', hne_q⟩, Quotient.sound hx⟩
        · refine ⟨⟨Quotient.mk (permSetoid ψ) x, fun h => ?_⟩, rfl⟩
          have hbx : permRel ψ x b := Quotient.exact h
          exact hx ((permSetoid φ).trans hsame ((permSetoid φ).symm (hpsi_imp_phi x b hbx)))
    have hcompl : Fintype.card {q : Quotient (permSetoid ψ) // q ≠ q_b'} + 1 =
        Fintype.card (Quotient (permSetoid ψ)) := by
      rw [Fintype.card_subtype_compl]
      have h1 : Fintype.card {q : Quotient (permSetoid ψ) // q = q_b'} = 1 :=
        Fintype.card_unique
      have hpos : 0 < Fintype.card (Quotient (permSetoid ψ)) := Fintype.card_pos_iff.mpr ⟨q_b'⟩
      omega
    omega
  exact hcard

/-- For any permutation `φ` and `a, b` in DIFFERENT orbits of `φ`,
`φ * Equiv.swap a b` has exactly one fewer orbit than `φ`. -/
private lemma orbitCount_mul_swap_of_diffOrbit [Fintype α] [DecidableEq α] (φ : Equiv.Perm α)
    {a b : α} (hdiff : ¬ permRel φ a b) :
    orbitCount (φ * Equiv.swap a b) + 1 = orbitCount φ := by
  have hab : a ≠ b := fun h => hdiff (h ▸ (permSetoid φ).refl a)
  let ψ := φ * Equiv.swap a b
  have hsame : permRel ψ a b := by
    have hex : ∃ l : ℕ, 0 < l ∧ (φ ^ l) b = b :=
      ⟨orderOf φ, orderOf_pos φ, by rw [pow_orderOf_eq_one]; rfl⟩
    let l := Nat.find hex
    have hl_pos : 0 < l := (Nat.find_spec hex).1
    have hl_eq : (φ ^ l) b = b := (Nat.find_spec hex).2
    have hl_min : ∀ j, 0 < j → j < l → (φ ^ j) b ≠ b := fun j hj hlt h =>
      Nat.find_min hex hlt ⟨hj, h⟩
    have hstep : ∀ j, j < l → (ψ ^ (j + 1)) a = (φ ^ (j + 1)) b := by
      intro j
      induction j with
      | zero => intro _; simp [ψ]
      | succ j ih =>
        intro hj
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        have hne_b : (φ ^ (j + 1)) b ≠ b := hl_min (j + 1) (by omega) hj
        have hne_a : (φ ^ (j + 1)) b ≠ a := fun h =>
          hdiff ((permSetoid φ).symm ⟨((j + 1 : ℕ) : ℤ), by rwa [zpow_natCast]⟩)
        dsimp only [ψ]
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
          ← Equiv.Perm.mul_apply, ← pow_succ']
    obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    refine ⟨((l' + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, hstep l' (by omega), ← Nat.succ_eq_add_one, ← hl', hl_eq]
  have hback : ψ * Equiv.swap a b = φ := by
    simp [ψ, mul_assoc]
  have h := orbitCount_mul_swap_of_sameOrbit ψ hab hsame
  rw [hback] at h
  exact h.symm

/-- Inducing a permutation `ψ` on `α \ {x}` (by skipping `x`) preserves the orbit count when
`ψ x ≠ x` and decreases it by 1 when `ψ x = x`. -/
private lemma orbitCount_skip_one [Fintype α] [DecidableEq α] (ψ : Equiv.Perm α) (x : α)
    (ψ' : Equiv.Perm {y : α // y ≠ x})
    (hstep : ∀ y : {y : α // y ≠ x},
      (ψ' y).1 = if ψ y.1 = x then ψ x else ψ y.1) :
    orbitCount ψ' + (if ψ x = x then 1 else 0) = orbitCount ψ := by
  classical
  have hrel_imp : ∀ y z : {y : α // y ≠ x}, permRel ψ' y z → permRel ψ y.1 z.1 := by
    intro y z h
    obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel ψ' h
    subst hn
    clear h
    induction n with
    | zero => exact (permSetoid ψ).refl y.1
    | succ n ih =>
      refine (permSetoid ψ).trans ih ?_
      rw [pow_succ', Equiv.Perm.mul_apply, hstep]
      split_ifs with hx
      · exact (permSetoid ψ).trans ⟨1, by simpa using hx⟩ (permRel_apply_self ψ x)
      · exact permRel_apply_self ψ _
  have hrel_conv : ∀ y z : {y : α // y ≠ x}, permRel ψ y.1 z.1 → permRel ψ' y z := by
    intro y z h
    obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel ψ h
    clear h
    induction n using Nat.strong_induction_on generalizing y with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have : y = z := Subtype.ext hn
        subst this; exact (permSetoid ψ').refl y
      · by_cases h1 : ψ y.1 = x
        · have hne : n ≠ 1 := by
            intro hn1; subst hn1; simp at hn; exact z.2 (hn.symm.trans h1)
          have h2 : 2 ≤ n := by omega
          have hnext : (ψ ^ (n - 2)) (ψ' y).1 = z.1 := by
            rw [hstep y, ite_eq_left h1]
            have hdecomp : n = (n - 2) + 2 := by omega
            rw [hdecomp, pow_add, Equiv.Perm.mul_apply, pow_two, Equiv.Perm.mul_apply, h1] at hn
            exact hn
          exact (permSetoid ψ').trans (permRel_apply_self ψ' y)
            (ih (n - 2) (by omega) (ψ' y) hnext)
        · have hnext : (ψ ^ (n - 1)) (ψ' y).1 = z.1 := by
            rw [hstep y, ite_eq_right h1]
            have hdecomp : n = (n - 1) + 1 := by omega
            rw [hdecomp, pow_add, Equiv.Perm.mul_apply, pow_one] at hn
            exact hn
          exact (permSetoid ψ').trans (permRel_apply_self ψ' y)
            (ih (n - 1) (by omega) (ψ' y) hnext)
  let f : Quotient (permSetoid ψ') → Quotient (permSetoid ψ) :=
    Quotient.lift (fun y => Quotient.mk (permSetoid ψ) y.1)
      fun y z h => Quotient.sound (hrel_imp y z h)
  have hf_inj : Function.Injective f := by
    intro q1 q2 heq
    obtain ⟨y1, rfl⟩ := Quotient.exists_rep q1
    obtain ⟨y2, rfl⟩ := Quotient.exists_rep q2
    exact Quotient.sound (hrel_conv y1 y2 (Quotient.exact heq))
  split_ifs with hfix
  · -- x is a fixed point: f misses exactly [x]_ψ.
    let qx : Quotient (permSetoid ψ) := Quotient.mk (permSetoid ψ) x
    have hbij : Fintype.card (Quotient (permSetoid ψ')) =
        Fintype.card {q : Quotient (permSetoid ψ) // q ≠ qx} := by
      refine Fintype.card_of_bijective (f := fun q => ⟨f q, fun h => ?_⟩) ⟨?_, ?_⟩
      · obtain ⟨y, rfl⟩ := Quotient.exists_rep q
        have hyx : permRel ψ x y.1 := (permSetoid ψ).symm (Quotient.exact h)
        obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel ψ hyx
        have hpow_fix : ∀ m, (ψ ^ m) x = x := by
          intro m; induction m with | zero => rfl | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        rw [hpow_fix] at hn
        exact y.2 hn.symm
      · intro q1 q2 h; exact hf_inj (congrArg Subtype.val h)
      · intro ⟨q, hq⟩
        obtain ⟨y, rfl⟩ := Quotient.exists_rep q
        have hy : y ≠ x := fun h => hq (by rw [h])
        exact ⟨Quotient.mk (permSetoid ψ') ⟨y, hy⟩, rfl⟩
    have hcompl : Fintype.card {q : Quotient (permSetoid ψ) // q ≠ qx} + 1 =
        Fintype.card (Quotient (permSetoid ψ)) := by
      rw [Fintype.card_subtype_compl]
      have h1 : Fintype.card {q : Quotient (permSetoid ψ) // q = qx} = 1 :=
        Fintype.card_unique
      have hpos : 0 < Fintype.card (Quotient (permSetoid ψ)) := Fintype.card_pos_iff.mpr ⟨qx⟩
      omega
    unfold orbitCount; omega
  · -- x is not a fixed point: f is bijective!
    have hf_surj : Function.Surjective f := by
      intro q
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      by_cases hy : y = x
      · rw [hy]
        exact ⟨Quotient.mk (permSetoid ψ') ⟨ψ x, hfix⟩,
          Quotient.sound ((permSetoid ψ).symm (permRel_apply_self ψ x))⟩
      · exact ⟨Quotient.mk (permSetoid ψ') ⟨y, hy⟩, rfl⟩
    simpa [orbitCount] using Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩

end PermOrbits

section PlanarDrawingCore

open SimpleGraph

private theorem planar_of_injective_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : H.IsPlanar) (φ : G →g H) (hφ : Function.Injective φ) : G.IsPlanar := by
  rcases h with he | ⟨f, hf, hne, hc⟩
  · exact Or.inl fun hv => he (hv.map φ)
  · refine Or.inr ⟨f ∘ φ, hf.comp hφ, fun a b ha => hne (φ.map_rel ha), ?_⟩
    intro a b c d hab hcd hp
    apply hc (φ.map_rel hab) (φ.map_rel hcd)
    intro he
    apply hp
    ext i
    have hi : φ i ∈ ({φ a, φ b} : Set W) ↔ φ i ∈ ({φ c, φ d} : Set W) := by rw [he]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, hφ.eq_iff] using hi

private structure Drawing {V : Type*} (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  xinj : Function.Injective fun v => (point v).1
  meet : ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → ({a, b} : Set V) ≠ {c, d} →
    Segment (point a) (point b) ∩ Segment (point c) (point d) ⊆
      ({point a, point b} : Set (ℝ × ℝ)) ∩ {point c, point d}

private abbrev Drawing.x {V : Type*} {G : SimpleGraph V} (D : Drawing G) (v : V) : ℝ :=
  (D.point v).1

private abbrev Drawing.y {V : Type*} {G : SimpleGraph V} (D : Drawing G) (v : V) : ℝ :=
  (D.point v).2

private def shear (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + k * p.2, p.2)

private theorem shear_inj (k : ℝ) : Function.Injective (shear k) := by
  intro p q h
  have hy := congrArg Prod.snd h
  have hx := congrArg Prod.fst h
  change p.2 = q.2 at hy
  change p.1 + k * p.2 = q.1 + k * q.2 at hx
  rw [hy] at hx
  exact Prod.ext (add_right_cancel hx) hy

private theorem shear_segment (k : ℝ) {a b p : ℝ × ℝ} :
    shear k p ∈ Segment (shear k a) (shear k b) ↔ p ∈ Segment a b := by
  constructor <;> rintro ⟨t, ht0, ht1, hx, hy⟩ <;> refine ⟨t, ht0, ht1, ?_, hy⟩
  · change p.1 + k * p.2 = a.1 + k * a.2 + t * (b.1 + k * b.2 - (a.1 + k * a.2)) at hx
    have hy' : p.2 = a.2 + t * (b.2 - a.2) := hy
    rw [hy'] at hx
    linear_combination hx
  · change p.1 + k * p.2 = a.1 + k * a.2 + t * (b.1 + k * b.2 - (a.1 + k * a.2))
    rw [hx, hy]; ring

private theorem shear_surj (k : ℝ) : Function.Surjective (shear k) := fun p =>
  ⟨(p.1 - k * p.2, p.2), Prod.ext (sub_add_cancel _ _) rfl⟩

private theorem drawing_of_planar {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsPlanar) : Nonempty (Drawing G) := by
  classical
  rcases hG with h | ⟨f, hf, _, hm⟩
  · exact (h inferInstance).elim
  let : Fintype V := Fintype.ofFinite V
  let bad : V × V → ℝ := fun (u, v) => ((f v).1 - (f u).1) / ((f u).2 - (f v).2)
  let s : Finset ℝ := Finset.univ.image bad
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  let k := s.max' hs + 1
  have hk : k ∉ s := fun hm' => not_le_of_gt (lt_add_one _) (Finset.le_max' s k hm')
  refine ⟨⟨shear k ∘ f, ?_, ?_⟩⟩
  · intro u v h
    change (f u).1 + k * (f u).2 = (f v).1 + k * (f v).2 at h
    by_cases hy : (f u).2 = (f v).2
    · rw [hy] at h
      exact hf (Prod.ext (add_right_cancel h) hy)
    · exfalso
      apply hk
      refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, ?_⟩
      exact (div_eq_iff (sub_ne_zero.mpr hy)).2 (by linear_combination -h)
  · intro a b c d hab hcd hn p hp
    obtain ⟨q, rfl⟩ := shear_surj k p
    have hq := hm hab hcd hn ⟨(shear_segment k).1 hp.1, (shear_segment k).1 hp.2⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Function.comp_apply, (shear_inj k).eq_iff] at hq ⊢
    exact hq

private noncomputable def Drawing.slope {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    (a b : V) : ℝ := (D.y b - D.y a) / (D.x b - D.x a)

private noncomputable def Drawing.height {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    (a b : V) (t : ℝ) : ℝ := D.y a + (t - D.x a) * D.slope a b

private theorem Drawing.height_left {V : Type*} {G : SimpleGraph V} (D : Drawing G) (a b : V) :
    D.height a b (D.x a) = D.y a := by simp [Drawing.height]

private theorem Drawing.height_right {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b : V} (h : a ≠ b) : D.height a b (D.x b) = D.y b := by
  have hn := sub_ne_zero.mpr (D.xinj.ne h.symm)
  unfold Drawing.height Drawing.slope
  rw [mul_div_assoc', mul_comm (D.x b - D.x a), mul_div_cancel_right₀ _ hn]
  ring

private theorem Drawing.slope_symm {V : Type*} {G : SimpleGraph V} (D : Drawing G) (a b : V) :
    D.slope a b = D.slope b a := by
  unfold Drawing.slope
  rw [← neg_sub (D.y b) (D.y a), ← neg_sub (D.x b) (D.x a), neg_div_neg_eq]

private theorem Drawing.height_symm {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b : V} (h : a ≠ b) (t : ℝ) : D.height a b t = D.height b a t := by
  have he := D.height_right h
  unfold Drawing.height at he ⊢
  rw [D.slope_symm a b] at he ⊢
  linear_combination he

private theorem Drawing.height_mem_segment {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b : V} {t : ℝ} (hab : D.x a < D.x b) (ht₁ : D.x a ≤ t) (ht₂ : t ≤ D.x b) :
    (t, D.height a b t) ∈ Segment (D.point a) (D.point b) := by
  have hd : 0 < D.x b - D.x a := sub_pos.mpr hab
  refine ⟨(t - D.x a) / (D.x b - D.x a), div_nonneg (sub_nonneg.mpr ht₁) hd.le,
    (div_le_one hd).2 (sub_le_sub_right ht₂ _), ?_, ?_⟩
  · change t = D.x a + (t - D.x a) / (D.x b - D.x a) * (D.x b - D.x a)
    rw [div_mul_cancel₀ _ hd.ne']; ring
  · change D.height a b t = D.y a + (t - D.x a) / (D.x b - D.x a) * (D.y b - D.y a)
    unfold Drawing.height Drawing.slope
    rw [div_mul_eq_mul_div, mul_div_assoc']

private theorem Drawing.edges_ne {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b c d : V} (hab : D.x a < D.x b) (hcd : D.x c < D.x d) (hne : a ≠ c ∨ b ≠ d) :
    ({a, b} : Set V) ≠ {c, d} := by
  intro he
  have ha : a = c ∨ a = d := by
    simpa only [he, Set.mem_insert_iff, Set.mem_singleton_iff] using
      (show a ∈ ({a, b} : Set V) from Set.mem_insert a _)
  have hb : b = c ∨ b = d := by
    simpa only [he, Set.mem_insert_iff, Set.mem_singleton_iff] using
      (show b ∈ ({a, b} : Set V) from Set.mem_insert_of_mem _ rfl)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (lt_irrefl _ hab).elim
  · exact hne.elim (fun h => h rfl) (fun h => h rfl)
  · exact (lt_asymm hab hcd).elim
  · exact (lt_irrefl _ hab).elim

private theorem Drawing.contact_at_vertex {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b c d : V} {t y : ℝ} (hab : G.Adj a b) (hcd : G.Adj c d) (hne : ({a, b} : Set V) ≠ {c, d})
    (h₁ : (t, y) ∈ Segment (D.point a) (D.point b))
    (h₂ : (t, y) ∈ Segment (D.point c) (D.point d)) :
    ∃ v : V, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ D.x v = t := by
  have hp := D.meet hab hcd hne ⟨h₁, h₂⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have get : ∀ {v : V}, (t, y) = D.point v → t = D.x v := fun h => congrArg Prod.fst h
  rcases hp.1 with ha | hb
  · refine ⟨a, Or.inl rfl, hp.2.imp ?_ ?_, (get ha).symm⟩ <;>
      exact fun h => D.xinj ((get ha).symm.trans (get h))
  · refine ⟨b, Or.inr rfl, hp.2.imp ?_ ?_, (get hb).symm⟩ <;>
      exact fun h => D.xinj ((get hb).symm.trans (get h))

private theorem affine_sign {A B s t : ℝ} (hst : s ≤ t)
    (hne : ∀ z, s ≤ z → z ≤ t → A + z * B ≠ 0) : 0 < A + s * B ↔ 0 < A + t * B := by
  by_cases hB : B = 0
  · simp only [hB, mul_zero, add_zero]
  have hz : A + (-A / B) * B = 0 := by rw [div_mul_cancel₀ _ hB, add_neg_cancel]
  have eqn (x : ℝ) : A + x * B = (x - -A / B) * B := by rw [sub_mul, div_mul_cancel₀ _ hB]; ring
  rw [eqn, eqn]
  have sides : -A / B < s ∨ t < -A / B := by
    by_contra! hn; exact hne _ hn.1 hn.2 hz
  rcases sides with hs | ht
  · have hs' := sub_pos.mpr hs
    have ht' := sub_pos.mpr (hs.trans_le hst)
    simp only [mul_pos_iff, hs', ht', true_and, not_lt_of_gt hs', not_lt_of_gt ht', false_and,
      or_false]
  · have ht' := sub_neg.mpr ht
    have hs' := sub_neg.mpr (hst.trans_lt ht)
    simp only [mul_pos_iff, hs', ht', true_and, not_lt_of_gt hs', not_lt_of_gt ht', false_and,
      false_or]

private theorem Drawing.height_lt_iff {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b c d : V} {s t : ℝ} (hst : s ≤ t)
    (hne : ∀ z, s ≤ z → z ≤ t → D.height a b z ≠ D.height c d z) :
    D.height a b s < D.height c d s ↔ D.height a b t < D.height c d t := by
  let A := D.y c - D.x c * D.slope c d - (D.y a - D.x a * D.slope a b)
  let B := D.slope c d - D.slope a b
  have he (z : ℝ) : A + z * B = D.height c d z - D.height a b z := by
    dsimp [A, B, Drawing.height]; ring
  have hh := affine_sign (A := A) (B := B) hst fun z hsz hzt => by
    rw [he]; exact sub_ne_zero.mpr (Ne.symm (hne z hsz hzt))
  simpa only [he, sub_pos] using hh

private theorem Drawing.height_lt_iff_slope {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b c : V} {t : ℝ} (ht : D.x a < t) :
    D.height a b t < D.height a c t ↔ D.slope a b < D.slope a c := by
  simp only [Drawing.height, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (sub_pos.mpr ht)]

private theorem Drawing.slope_ne {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hb : D.x a < D.x b) (hc : D.x a < D.x c) (hne : b ≠ c) :
    D.slope a b ≠ D.slope a c := by
  intro he
  let t := (D.x a + min (D.x b) (D.x c)) / 2
  have hmin := lt_min hb hc
  have ht : D.x a < t := by dsimp [t]; linarith
  have htm : t < min (D.x b) (D.x c) := by dsimp [t]; linarith
  have htb := htm.trans_le (min_le_left (D.x b) (D.x c))
  have htc := htm.trans_le (min_le_right (D.x b) (D.x c))
  have hhh : D.height a b t = D.height a c t := by simp only [Drawing.height, he]
  obtain ⟨w, hw, _, hxt⟩ := D.contact_at_vertex hab hac (D.edges_ne hb hc (Or.inr hne))
    (D.height_mem_segment hb ht.le htb.le) (hhh ▸ D.height_mem_segment hc ht.le htc.le)
  rcases hw with rfl | rfl
  · exact ht.ne hxt
  · exact htb.ne hxt.symm

private def Span {V : Type*} {G : SimpleGraph V} (D : Drawing G) (a b : V) (x : ℝ) : Prop :=
  min (D.x a) (D.x b) ≤ x ∧ x ≤ max (D.x a) (D.x b)

private theorem span_comm {V : Type*} {G : SimpleGraph V} (D : Drawing G) (a b : V) (x : ℝ) :
    Span D a b x ↔ Span D b a x := by simp only [Span, min_comm, max_comm]

private theorem segment_swap (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  have go (a b : ℝ × ℝ) : Segment a b ⊆ Segment b a := by
    intro p ⟨t, ht₀, ht₁, hx, hy⟩
    refine ⟨1 - t, sub_nonneg.mpr ht₁, sub_le_self _ ht₀, by rw [hx]; ring, by rw [hy]; ring⟩
  exact Set.Subset.antisymm (go a b) (go b a)

private theorem height_mem {V : Type*} {G : SimpleGraph V} (D : Drawing G) {a b : V} {t : ℝ}
    (h : a ≠ b) (ht : Span D a b t) :
    (t, D.height a b t) ∈ Segment (D.point a) (D.point b) := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with hl | hr
  · simp only [Span, min_eq_left hl.le, max_eq_right hl.le] at ht
    exact D.height_mem_segment hl ht.1 ht.2
  · simp only [Span, min_eq_right hr.le, max_eq_left hr.le] at ht
    rw [D.height_symm h, segment_swap]
    exact D.height_mem_segment hr ht.1 ht.2

private theorem shared_of_equal {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b c d : V} {t : ℝ} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hd : ({a, b} : Set V) ≠ {c, d}) (h₁ : Span D a b t) (h₂ : Span D c d t)
    (he : D.height a b t = D.height c d t) :
    ∃ w : V, w ∈ ({a, b} : Set V) ∧ w ∈ ({c, d} : Set V) ∧ D.x w = t := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    D.contact_at_vertex hab hcd hd (height_mem D hab.ne h₁) (he ▸ height_mem D hcd.ne h₂)

private noncomputable def tick (P : Prop) : ℤ := by classical exact if P then 1 else 0

private theorem tick_sub {x s t : ℝ} (hst : s ≤ t) :
    tick (x ≤ t) - tick (x ≤ s) = tick (s < x ∧ x ≤ t) := by
  by_cases hs : x ≤ s
  · have ht := hs.trans hst; simp [tick, hs, ht, not_lt_of_ge hs]
  · by_cases ht : x ≤ t <;> simp [tick, hs, ht, lt_of_not_ge hs]

private noncomputable def rayEdge {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    (a b : V) (t y : ℝ) : ℤ :=
  tick (y < D.height a b t) * (tick (D.x a ≤ t) - tick (D.x b ≤ t))

private theorem rayEdge_rev {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b : V} (hn : a ≠ b) (t y : ℝ) : rayEdge D b a t y = -rayEdge D a b t y := by
  unfold rayEdge; rw [D.height_symm hn]; ring

private noncomputable def cut {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    (p q : V) (s t : ℝ) (a : V) : ℤ :=
  tick (s < D.x a ∧ D.x a ≤ t ∧ D.height p q (D.x a) < D.y a)

private theorem edge_diff_forward {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b p q : V} {s t : ℝ} (hab : D.x a < D.x b) (hst : s ≤ t)
    (hsep : ∀ z, s ≤ z → z ≤ t → Span D a b z → D.height p q z ≠ D.height a b z) :
    rayEdge D a b t (D.height p q t) - rayEdge D a b s (D.height p q s) =
      cut D p q s t a - cut D p q s t b := by
  let F := ∃ z, s ≤ z ∧ z ≤ t ∧ Span D a b z ∧ D.height p q z < D.height a b z
  have stable (u : ℝ) (hsu : s ≤ u) (hut : u ≤ t) (hu : Span D a b u) :
      (D.height p q u < D.height a b u) ↔ F := by
    refine ⟨fun h => ⟨u, hsu, hut, hu, h⟩, ?_⟩
    rintro ⟨z, hsz, hzt, hz, hl⟩
    rcases le_total z u with hzu | huz
    · apply (D.height_lt_iff hzu ?_).mp hl
      intro w hzw hwu
      exact hsep _ (hsz.trans hzw) (hwu.trans hut) ⟨hz.1.trans hzw, hwu.trans hu.2⟩
    · apply (D.height_lt_iff huz ?_).mpr hl
      intro w huw hwz
      exact hsep _ (hsu.trans huw) (hwz.trans hzt) ⟨hu.1.trans huw, hwz.trans hz.2⟩
  have ray (u : ℝ) (hs : s ≤ u) (ht : u ≤ t) :
      rayEdge D a b u (D.height p q u) = tick F * (tick (D.x a ≤ u) - tick (D.x b ≤ u)) := by
    by_cases ha : D.x a ≤ u
    · by_cases hb : D.x b ≤ u
      · simp [rayEdge, tick, ha, hb]
      · have hu : Span D a b u := by
          simpa only [Span, min_eq_left hab.le, max_eq_right hab.le]
            using And.intro ha (lt_of_not_ge hb).le
        rw [rayEdge, stable _ hs ht hu]
    · have hb : ¬ D.x b ≤ u := fun hb => ha (hab.le.trans hb)
      simp [rayEdge, tick, ha, hb]
  have cut_eq (w : V) (hw : Span D a b (D.x w)) (he : D.height a b (D.x w) = D.y w) :
      cut D p q s t w = tick F * (tick (D.x w ≤ t) - tick (D.x w ≤ s)) := by
    rw [cut, tick_sub hst]
    by_cases hs : s < D.x w ∧ D.x w ≤ t
    · rw [← he, stable _ hs.1.le hs.2 hw]
      have hF : (s < D.x w ∧ D.x w ≤ t ∧ F) = F := propext
        ⟨fun h => h.2.2, fun h => ⟨hs.1, hs.2, h⟩⟩
      rw [hF]
      have hOne : tick (s < D.x w ∧ D.x w ≤ t) = 1 := by simp only [tick, ite_eq_left hs]
      rw [hOne, mul_one]
    · have h : ¬(s < D.x w ∧ D.x w ≤ t ∧ D.height p q (D.x w) < D.y w) :=
        fun hc => hs ⟨hc.1, hc.2.1⟩
      simp only [tick, h, hs, ite_false, mul_zero]
  have ha : Span D a b (D.x a) := by
    simpa only [Span, min_eq_left hab.le, max_eq_right hab.le] using And.intro le_rfl hab.le
  have hb : Span D a b (D.x b) := by
    simpa only [Span, min_eq_left hab.le, max_eq_right hab.le] using And.intro hab.le le_rfl
  rw [ray _ hst le_rfl, ray _ le_rfl hst, cut_eq a ha (D.height_left a b),
    cut_eq b hb (D.height_right (ne_of_apply_ne D.x hab.ne))]
  ring

private theorem edge_diff {V : Type*} {G : SimpleGraph V} (D : Drawing G)
    {a b p q : V} {s t : ℝ} (hn : a ≠ b) (hst : s ≤ t)
    (hsep : ∀ z, s ≤ z → z ≤ t → Span D a b z → D.height p q z ≠ D.height a b z) :
    rayEdge D a b t (D.height p q t) - rayEdge D a b s (D.height p q s) =
      cut D p q s t a - cut D p q s t b := by
  rcases lt_or_gt_of_ne (D.xinj.ne hn) with h | h
  · exact edge_diff_forward D h hst hsep
  · have he := edge_diff_forward D (p := p) (q := q) h hst fun z hs ht hz => by
      rw [← D.height_symm hn]
      exact hsep _ hs ht ((span_comm D _ _ _).2 hz)
    rw [rayEdge_rev D hn, rayEdge_rev D hn] at he
    omega

end PlanarDrawingCore

section PlanarEuler

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma slope_ne_of_left {G : SimpleGraph V} (D : Drawing G) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hba : D.x b < D.x a) (hca : D.x c < D.x a)
    (hbc : b ≠ c) : D.slope a b ≠ D.slope a c := by
  intro hs
  have hne : ({a, b} : Set V) ≠ {a, c} := by
    intro he
    have hb : b ∈ ({a, c} : Set V) := by rw [← he]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    exact hb.elim hab.ne.symm hbc
  by_cases hle : D.x b ≤ D.x c
  · have ht1 : Span D a b (D.x c) := by
      simp only [Span, min_eq_right hba.le, max_eq_left hba.le]
      exact ⟨hle, hca.le⟩
    have ht2 : Span D a c (D.x c) := by
      simp only [Span, min_eq_right hca.le, max_eq_left hca.le]
      exact ⟨le_rfl, hca.le⟩
    have heq : D.height a b (D.x c) = D.height a c (D.x c) := by
      simp only [Drawing.height, hs]
    obtain ⟨w, hw1, hw2, hwx⟩ := shared_of_equal D hab hac hne ht1 ht2 heq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
    rcases hw1 with hw1 | hw1
    · exact hca.ne (hw1 ▸ hwx.symm)
    · rcases hw2 with hw2 | hw2
      · exact hab.ne.symm (hw1.symm.trans hw2)
      · exact hbc (hw1.symm.trans hw2)
  · have hle' : D.x c ≤ D.x b := le_of_not_ge hle
    have ht1 : Span D a b (D.x b) := by
      simp only [Span, min_eq_right hba.le, max_eq_left hba.le]
      exact ⟨le_rfl, hba.le⟩
    have ht2 : Span D a c (D.x b) := by
      simp only [Span, min_eq_right hca.le, max_eq_left hca.le]
      exact ⟨hle', hba.le⟩
    have heq : D.height a b (D.x b) = D.height a c (D.x b) := by
      simp only [Drawing.height, hs]
    obtain ⟨w, hw1, hw2, hwx⟩ := shared_of_equal D hab hac hne ht1 ht2 heq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
    rcases hw1 with hw1 | hw1
    · exact hba.ne (hw1 ▸ hwx.symm)
    · rcases hw2 with hw2 | hw2
      · exact hab.ne.symm (hw1.symm.trans hw2)
      · exact hbc (hw1.symm.trans hw2)

/-- Counterclockwise cyclic key of neighbor `w` around `v`: left neighbors (`false`) sorted by
increasing slope, followed by right neighbors (`true`) sorted by increasing slope. -/
private noncomputable def cyclicKey {G : SimpleGraph V} (D : Drawing G) (v w : V) :
    Bool ×ₗ ℝ :=
  toLex (decide (D.x v < D.x w), D.slope v w)

omit [Fintype V] [DecidableEq V] in
private lemma cyclicKey_inj {G : SimpleGraph V} (D : Drawing G) {v w₁ w₂ : V}
    (h1 : G.Adj v w₁) (h2 : G.Adj v w₂) (heq : cyclicKey D v w₁ = cyclicKey D v w₂) :
    w₁ = w₂ := by
  by_contra hne
  have hpair := congrArg ofLex heq
  have hbool : decide (D.x v < D.x w₁) = decide (D.x v < D.x w₂) := congrArg Prod.fst hpair
  have hslope : D.slope v w₁ = D.slope v w₂ := congrArg Prod.snd hpair
  by_cases hlt1 : D.x v < D.x w₁
  · have hlt2 : D.x v < D.x w₂ := by simpa [hlt1] using hbool.symm
    exact D.slope_ne h1 h2 hlt1 hlt2 hne hslope
  · have hgt1 : D.x w₁ < D.x v := lt_of_le_of_ne (le_of_not_gt hlt1) (D.xinj.ne h1.ne.symm)
    have hlt2 : ¬ D.x v < D.x w₂ := by simpa [hlt1] using hbool.symm
    have hgt2 : D.x w₂ < D.x v := lt_of_le_of_ne (le_of_not_gt hlt2) (D.xinj.ne h2.ne.symm)
    exact slope_ne_of_left D h1 h2 hgt1 hgt2 hne hslope

/-- Immediate clockwise neighbor of `w` around `v` in `G` (cyclic predecessor in `cyclicKey`). -/
private noncomputable def cwNext {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (v : V) (w : V) : V := by
  classical
  let N := G.neighborFinset v
  let below := N.filter fun u => cyclicKey D v u < cyclicKey D v w
  exact if h : below.Nonempty then
    Classical.choose (Finset.exists_max_image below (cyclicKey D v) h)
  else if hN : N.Nonempty then
    Classical.choose (Finset.exists_max_image N (cyclicKey D v) hN)
  else w

omit [DecidableEq V] in
private lemma cwNext_mem {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    {v w : V} (hvw : G.Adj v w) : G.Adj v (cwNext D v w) := by
  classical
  unfold cwNext
  dsimp only
  set N := G.neighborFinset v
  set below := N.filter fun u => cyclicKey D v u < cyclicKey D v w
  have hN : N.Nonempty := ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩
  split_ifs with hb
  · have hmem := (Classical.choose_spec (Finset.exists_max_image below (cyclicKey D v) hb)).1
    exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_filter.mp hmem).1
  · have hmem := (Classical.choose_spec (Finset.exists_max_image N (cyclicKey D v) hN)).1
    exact (SimpleGraph.mem_neighborFinset G v _).mp hmem

omit [DecidableEq V] in
private lemma cwNext_spec {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    {v w : V} (hvw : G.Adj v w) :
    (∀ u, G.Adj v u → (cyclicKey D v u < cyclicKey D v w ↔
        cyclicKey D v u ≤ cyclicKey D v (cwNext D v w))) ∨
    ((∀ u, G.Adj v u → ¬ cyclicKey D v u < cyclicKey D v w) ∧
      ∀ u, G.Adj v u → cyclicKey D v u ≤ cyclicKey D v (cwNext D v w)) := by
  classical
  unfold cwNext
  dsimp only
  set N := G.neighborFinset v
  set below := N.filter fun u => cyclicKey D v u < cyclicKey D v w
  have hN : N.Nonempty := ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩
  split_ifs with hb
  · left
    set z := Classical.choose (Finset.exists_max_image below (cyclicKey D v) hb)
    have hz := Classical.choose_spec (Finset.exists_max_image below (cyclicKey D v) hb)
    have hz_lt : cyclicKey D v z < cyclicKey D v w := (Finset.mem_filter.mp hz.1).2
    intro u hvu
    constructor
    · intro hlt
      exact hz.2 u (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hvu, hlt⟩)
    · intro hle
      exact lt_of_le_of_lt hle hz_lt
  · right
    set z := Classical.choose (Finset.exists_max_image N (cyclicKey D v) hN)
    have hz := Classical.choose_spec (Finset.exists_max_image N (cyclicKey D v) hN)
    refine ⟨fun u hvu hlt => hb ⟨u, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hvu, hlt⟩⟩,
      fun u hvu => hz.2 u ((SimpleGraph.mem_neighborFinset G v u).mpr hvu)⟩

omit [DecidableEq V] in
private lemma cwNext_eq_self_iff {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    {v w : V} (hvw : G.Adj v w) :
    cwNext D v w = w ↔ ∀ u, G.Adj v u → u = w := by
  constructor
  · intro heq u hvu
    rcases cwNext_spec D hvw with h1 | ⟨hmin, hmax⟩
    · have := (h1 w hvw).mpr (by rw [heq])
      exact absurd this (lt_irrefl _)
    · have hle : cyclicKey D v u ≤ cyclicKey D v w := heq ▸ hmax u hvu
      have hge : cyclicKey D v w ≤ cyclicKey D v u := le_of_not_gt (hmin u hvu)
      exact cyclicKey_inj D hvu hvw (le_antisymm hle hge)
  · intro hall
    exact hall _ (cwNext_mem D hvw)

omit [DecidableEq V] in
private lemma cwNext_inj {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    {v w₁ w₂ : V} (h1 : G.Adj v w₁) (h2 : G.Adj v w₂)
    (heq : cwNext D v w₁ = cwNext D v w₂) : w₁ = w₂ := by
  by_contra hne
  have hkey_ne : cyclicKey D v w₁ ≠ cyclicKey D v w₂ := fun h => hne (cyclicKey_inj D h1 h2 h)
  wlog hlt : cyclicKey D v w₁ < cyclicKey D v w₂ generalizing w₁ w₂
  · exact this h2 h1 heq.symm (Ne.symm hne) hkey_ne.symm
      (lt_of_le_of_ne (le_of_not_gt hlt) hkey_ne.symm)
  rcases cwNext_spec D h2 with hspec2 | ⟨hmin2, _⟩
  · have hle2 : cyclicKey D v w₁ ≤ cyclicKey D v (cwNext D v w₂) := (hspec2 w₁ h1).mp hlt
    rw [← heq] at hle2
    rcases cwNext_spec D h1 with hspec1 | ⟨_, hmax1⟩
    · have := (hspec1 w₁ h1).mpr hle2
      exact lt_irrefl _ this
    · have h2le : cyclicKey D v w₂ ≤ cyclicKey D v (cwNext D v w₁) := hmax1 w₂ h2
      rw [heq] at h2le
      exact lt_irrefl _ ((hspec2 w₂ h2).mpr h2le)
  · exact hmin2 w₁ h1 hlt

/-- Face permutation `φ D : Equiv.Perm G.Dart` sending `(u, v)` to `(v, cwNext D v u)`. -/
private noncomputable def facePerm {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G) :
    Equiv.Perm G.Dart :=
  Equiv.ofBijective (fun d : G.Dart => ⟨(d.snd, cwNext D d.snd d.fst), cwNext_mem D d.adj.symm⟩)
    ((Finite.injective_iff_bijective).mp fun d₁ d₂ h => by
      have hsnd : d₁.snd = d₂.snd := congrArg (fun d : G.Dart => d.fst) h
      have hcw : cwNext D d₁.snd d₁.fst = cwNext D d₂.snd d₂.fst :=
        congrArg (fun d : G.Dart => d.snd) h
      rw [← hsnd] at hcw
      have hfst : d₁.fst = d₂.fst := cwNext_inj D d₁.adj.symm (hsnd ▸ d₂.adj.symm) hcw
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd))

omit [DecidableEq V] in
private lemma facePerm_apply {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (d : G.Dart) :
    (facePerm D d).fst = d.snd ∧ (facePerm D d).snd = cwNext D d.snd d.fst :=
  ⟨rfl, rfl⟩

/-- Mod-2 vertical ray crossing count for a single edge `(p, q)` strictly above `(t, y)`. -/
private noncomputable def rayEdge2 {G : SimpleGraph V} (D : Drawing G) (p q : V) (t y : ℝ) :
    ZMod 2 :=
  if (min (D.x p) (D.x q) ≤ t ∧ t < max (D.x p) (D.x q)) ∧ y < D.height p q t then 1 else 0

omit [Fintype V] [DecidableEq V] in
private lemma rayEdge2_symm {G : SimpleGraph V} (D : Drawing G) {p q : V} (hpq : p ≠ q)
    (t y : ℝ) : rayEdge2 D p q t y = rayEdge2 D q p t y := by
  simp only [rayEdge2, min_comm, max_comm, D.height_symm hpq]

omit [Fintype V] [DecidableEq V] in
private lemma rayEdge_cast_zmod2 {G : SimpleGraph V} (D : Drawing G) {p q : V} (_hpq : p ≠ q)
    (t y : ℝ) : (rayEdge D p q t y : ZMod 2) = rayEdge2 D p q t y := by
  unfold rayEdge rayEdge2 tick
  by_cases hp : D.x p ≤ t <;> by_cases hq : D.x q ≤ t <;> by_cases hy : y < D.height p q t
  · have hmax : max (D.x p) (D.x q) ≤ t := max_le hp hq
    simp [hp, hq, hy, hmax.not_gt]
  · have hmax : max (D.x p) (D.x q) ≤ t := max_le hp hq
    simp [hp, hq, hy, hmax.not_gt]
  · have hmin : min (D.x p) (D.x q) ≤ t := (min_le_left _ _).trans hp
    have hmax : t < max (D.x p) (D.x q) := lt_of_lt_of_le (lt_of_not_ge hq) (le_max_right _ _)
    simp [hp, hq, hy, hmin, hmax]
  · simp [hp, hq, hy]
  · have hmin : min (D.x p) (D.x q) ≤ t := (min_le_right _ _).trans hq
    have hmax : t < max (D.x p) (D.x q) := lt_of_lt_of_le (lt_of_not_ge hp) (le_max_left _ _)
    simp [hp, hq, hy, hmin, hmax]
  · simp [hp, hq, hy]
  · have hmin : t < min (D.x p) (D.x q) := lt_min (lt_of_not_ge hp) (lt_of_not_ge hq)
    simp [hp, hq, hy, hmin.not_ge]
  · simp [hp, hq, hy]

private noncomputable def raySym2 {G : SimpleGraph V} (D : Drawing G) (f : Sym2 V) (t y : ℝ) :
    ZMod 2 :=
  Sym2.lift ⟨fun p q => if p = q then 0 else rayEdge2 D p q t y, fun p q => by
    by_cases h : p = q
    · subst h; simp
    · have h' : q ≠ p := Ne.symm h
      simp [h, h', rayEdge2_symm D h]⟩ f

omit [Fintype V] in
private lemma raySym2_mk {G : SimpleGraph V} (D : Drawing G) {p q : V} (hpq : p ≠ q)
    (t y : ℝ) : raySym2 D s(p, q) t y = rayEdge2 D p q t y := by
  simp [raySym2, hpq]

private noncomputable def cycleRay2 {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (t y : ℝ) : ZMod 2 :=
  ∑ f ∈ CE, raySym2 D f t y

private noncomputable def leftSide {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (d : G.Dart) : ZMod 2 :=
  let t := (D.x d.fst + D.x d.snd) / 2
  cycleRay2 D CE t (D.height d.fst d.snd t) +
    if D.x d.snd < D.x d.fst ∧ s(d.fst, d.snd) ∈ CE then 1 else 0

omit [Fintype V] in
private lemma leftSide_symm_ne {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (d : G.Dart) (hd : s(d.fst, d.snd) ∈ CE) :
    leftSide D CE d ≠ leftSide D CE d.symm := by
  unfold leftSide
  have hmid : (D.x d.snd + D.x d.fst) / 2 = (D.x d.fst + D.x d.snd) / 2 := by ring
  have hht : D.height d.snd d.fst ((D.x d.fst + D.x d.snd) / 2) =
      D.height d.fst d.snd ((D.x d.fst + D.x d.snd) / 2) := D.height_symm d.adj.ne.symm _
  have hsym : s(d.snd, d.fst) ∈ CE := by rwa [Sym2.eq_swap]
  have hne : D.x d.fst ≠ D.x d.snd := D.xinj.ne d.adj.ne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [SimpleGraph.Dart.symm, hmid, hht, hsym, hlt, hlt.not_gt]
  · change cycleRay2 D CE ((D.x d.fst + D.x d.snd) / 2)
        (D.height d.fst d.snd ((D.x d.fst + D.x d.snd) / 2)) +
      (if D.x d.snd < D.x d.fst ∧ s(d.fst, d.snd) ∈ CE then 1 else 0) ≠
      cycleRay2 D CE ((D.x d.snd + D.x d.fst) / 2)
        (D.height d.snd d.fst ((D.x d.snd + D.x d.fst) / 2)) +
      (if D.x d.fst < D.x d.snd ∧ s(d.snd, d.fst) ∈ CE then 1 else 0)
    simp only [hmid, hht, hd, hsym, hgt, hgt.not_gt, false_and, true_and, ↓reduceIte, add_zero,
      ne_eq, add_eq_left]
    decide

private lemma cut_sum_even_eq_zero {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (Finset.univ.filter fun w => s(z, w) ∈ CE).card)
    (a b : V) (s t : ℝ) :
    ∑ f ∈ CE, Sym2.lift ⟨fun p q => (cut D a b s t p : ZMod 2) + (cut D a b s t q : ZMod 2),
      fun _ _ => add_comm _ _⟩ f = 0 := by
  classical
  have hdouble : ∀ f ∈ CE,
      Sym2.lift ⟨fun p q => (cut D a b s t p : ZMod 2) + (cut D a b s t q : ZMod 2),
        fun _ _ => add_comm _ _⟩ f =
      ∑ z : V, if z ∈ f then (cut D a b s t z : ZMod 2) else 0 := by
    intro f hf
    rcases f with ⟨p, q⟩
    have hpq : p ≠ q := G.ne_of_adj (hCE_sub _ hf)
    simp only [Sym2.lift_mk, Sym2.mem_iff]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun z : V => z = p ∨ z = q) = {p, q} := by
      ext z; simp
    rw [hfilt, Finset.sum_pair hpq]
  rw [Finset.sum_congr rfl hdouble, Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hfilt : (CE.filter fun f => z ∈ f).card =
      (Finset.univ.filter fun w => s(z, w) ∈ CE).card := by
    refine Finset.card_bij (fun f _ => by
      classical
      exact if h : ∃ w, f = s(z, w) then Classical.choose h else z) ?_ ?_ ?_
    · intro f hf
      have hfCE := (Finset.mem_filter.mp hf).1
      have hzf := (Finset.mem_filter.mp hf).2
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hzf
      have hex : ∃ w, f = s(z, w) := ⟨w, hw⟩
      simp only [hex, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← Classical.choose_spec hex]
    · intro f1 hf1 f2 hf2 heq
      obtain ⟨w1, hw1⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hf1).2
      obtain ⟨w2, hw2⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hf2).2
      have hex1 : ∃ w, f1 = s(z, w) := ⟨w1, hw1⟩
      have hex2 : ∃ w, f2 = s(z, w) := ⟨w2, hw2⟩
      simp only [hex1, hex2, ↓reduceDIte] at heq
      rw [Classical.choose_spec hex1, Classical.choose_spec hex2, heq]
    · intro w hw
      have hwCE : s(z, w) ∈ CE := (Finset.mem_filter.mp hw).2
      refine ⟨s(z, w), Finset.mem_filter.mpr ⟨hwCE, Sym2.mem_mk_left z w⟩, ?_⟩
      have hex : ∃ w', s(z, w) = s(z, w') := ⟨w, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2.symm
      · exact h1.symm.trans h2.symm
  have hsum : (∑ f ∈ CE, if z ∈ f then (cut D a b s t z : ZMod 2) else 0) =
      ((CE.filter fun f => z ∈ f).card : ZMod 2) * (cut D a b s t z : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hfilt]
  obtain ⟨k, hk⟩ := hCE_even z
  rw [hk]
  have h2 : ((k + k : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [h2, zero_mul]

private lemma cycleRay2_const_open_edge {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (Finset.univ.filter fun w => s(z, w) ∈ CE).card)
    {a b : V} (hab : G.Adj a b) {s t : ℝ} (hst : s ≤ t)
    (hs : min (D.x a) (D.x b) < s) (ht : t < max (D.x a) (D.x b)) :
    cycleRay2 D CE t (D.height a b t) = cycleRay2 D CE s (D.height a b s) := by
  classical
  have hdiff : cycleRay2 D CE t (D.height a b t) - cycleRay2 D CE s (D.height a b s) =
      ∑ f ∈ CE, Sym2.lift ⟨fun p q => (cut D a b s t p : ZMod 2) + (cut D a b s t q : ZMod 2),
        fun _ _ => add_comm _ _⟩ f := by
    unfold cycleRay2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    rcases f with ⟨p, q⟩
    have hpqG : G.Adj p q := hCE_sub _ hf
    have hpq : p ≠ q := hpqG.ne
    simp only [raySym2_mk D hpq, Sym2.lift_mk]
    by_cases hsame : ({p, q} : Set V) = {a, b}
    · have hcut0 : ∀ w ∈ ({a, b} : Set V), cut D a b s t w = 0 := by
        intro w hw
        unfold cut tick
        have hnot : ¬(s < D.x w ∧ D.x w ≤ t) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hwa | hwb
          · intro h; rw [hwa] at h
            rcases le_total (D.x a) (D.x b) with hab' | hab'
            · rw [min_eq_left hab'] at hs; linarith
            · rw [max_eq_left hab'] at ht; linarith
          · intro h; rw [hwb] at h
            rcases le_total (D.x a) (D.x b) with hab' | hab'
            · rw [max_eq_right hab'] at ht; linarith
            · rw [min_eq_right hab'] at hs; linarith
        have hnot' : ¬(s < D.x w ∧ D.x w ≤ t ∧ D.height a b (D.x w) < D.y w) :=
          fun h => hnot ⟨h.1, h.2.1⟩
        simp [hnot']
      have hp_mem : p ∈ ({a, b} : Set V) := by rw [← hsame]; simp
      have hq_mem : q ∈ ({a, b} : Set V) := by rw [← hsame]; simp
      have hheq : ∀ z, D.height p q z = D.height a b z := fun z => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_mem hq_mem
        rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
        · exact absurd rfl hpq
        · rfl
        · exact D.height_symm hpq z
        · exact absurd rfl hpq
      rw [hcut0 p hp_mem, hcut0 q hq_mem]
      simp [rayEdge2, hheq]
    · have hsep : ∀ z, s ≤ z → z ≤ t → Span D p q z → D.height a b z ≠ D.height p q z := by
        intro z hsz hzt hz heq
        have hzab : Span D a b z := ⟨(hs.le).trans hsz, hzt.trans ht.le⟩
        obtain ⟨w, hw1, hw2, hwx⟩ := shared_of_equal D hpqG hab hsame hz hzab heq.symm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw2
        rcases hw2 with hwa | hwb
        · rw [hwa] at hwx
          rcases le_total (D.x a) (D.x b) with hab' | hab'
          · rw [min_eq_left hab'] at hs; linarith
          · rw [max_eq_left hab'] at ht; linarith
        · rw [hwb] at hwx
          rcases le_total (D.x a) (D.x b) with hab' | hab'
          · rw [max_eq_right hab'] at ht; linarith
          · rw [min_eq_right hab'] at hs; linarith
      have hed := congrArg (fun x : ℤ => (x : ZMod 2)) (edge_diff D hpq hst hsep)
      push_cast at hed
      rw [rayEdge_cast_zmod2 D hpq, rayEdge_cast_zmod2 D hpq] at hed
      rw [hed, sub_eq_add_neg, CharTwo.neg_eq]
  rw [cut_sum_even_eq_zero D CE hCE_sub hCE_even a b s t] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma leftSide_eq_near {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (Finset.univ.filter fun w => s(z, w) ∈ CE).card)
    {b u : V} (hbu : G.Adj b u)
    {t : ℝ} (ht_lo : min (D.x b) (D.x u) < t) (ht_hi : t < max (D.x b) (D.x u))
    (hnear : ∀ z : V, z ≠ b → ¬(min (D.x b) t ≤ D.x z ∧ D.x z ≤ max (D.x b) t)) :
    cycleRay2 D CE ((D.x b + D.x u) / 2) (D.height b u ((D.x b + D.x u) / 2)) =
      (∑ f ∈ CE.filter (fun f => b ∉ f), raySym2 D f (D.x b) (D.y b)) +
      ∑ c ∈ Finset.univ.filter (fun c => s(b, c) ∈ CE),
        rayEdge2 D b c t (D.height b u t) := by
  classical
  have hmid_lo : min (D.x b) (D.x u) < (D.x b + D.x u) / 2 := by
    rcases lt_or_gt_of_ne (D.xinj.ne hbu.ne) with h | h
    · rw [min_eq_left h.le]; linarith
    · rw [min_eq_right h.le]; linarith
  have hmid_hi : (D.x b + D.x u) / 2 < max (D.x b) (D.x u) := by
    rcases lt_or_gt_of_ne (D.xinj.ne hbu.ne) with h | h
    · rw [max_eq_right h.le]; linarith
    · rw [max_eq_left h.le]; linarith
  have hmove : cycleRay2 D CE ((D.x b + D.x u) / 2) (D.height b u ((D.x b + D.x u) / 2)) =
      cycleRay2 D CE t (D.height b u t) := by
    rcases le_total t ((D.x b + D.x u) / 2) with h | h
    · exact cycleRay2_const_open_edge D CE hCE_sub hCE_even hbu h ht_lo hmid_hi
    · exact (cycleRay2_const_open_edge D CE hCE_sub hCE_even hbu h hmid_lo ht_hi).symm
  rw [hmove]
  unfold cycleRay2
  rw [← Finset.sum_filter_add_sum_filter_not CE (fun f => b ∉ f)]
  congr 1
  · refine Finset.sum_congr rfl fun f hf => ?_
    have hfCE := (Finset.mem_filter.mp hf).1
    have hbf := (Finset.mem_filter.mp hf).2
    rcases f with ⟨p, q⟩
    have hpqG : G.Adj p q := hCE_sub _ hfCE
    have hpq : p ≠ q := hpqG.ne
    have hpb : p ≠ b := fun h => hbf (h ▸ Sym2.mem_mk_left p q)
    have hqb : q ≠ b := fun h => hbf (h ▸ Sym2.mem_mk_right p q)
    simp only [raySym2_mk D hpq]
    have hne_set : ({p, q} : Set V) ≠ {b, u} := fun h => by
      have hb : b ∈ ({p, q} : Set V) := by rw [h]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      exact hb.elim hpb.symm hqb.symm
    have hsep : ∀ z, min (D.x b) t ≤ z → z ≤ max (D.x b) t → Span D p q z →
        D.height b u z ≠ D.height p q z := by
      intro z hlo hhi hz heq
      have hzbu : Span D b u z := by
        have hmin : min (D.x b) (D.x u) ≤ min (D.x b) t := le_min (min_le_left _ _) ht_lo.le
        exact ⟨hmin.trans hlo, hhi.trans (max_le (le_max_left _ _) ht_hi.le)⟩
      obtain ⟨w, hw1, _, hwx⟩ := shared_of_equal D hpqG hbu hne_set hz hzbu heq.symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1
      rcases hw1 with hwp | hwq
      · rw [hwp] at hwx; rw [← hwx] at hlo hhi; exact hnear p hpb ⟨hlo, hhi⟩
      · rw [hwq] at hwx; rw [← hwx] at hlo hhi; exact hnear q hqb ⟨hlo, hhi⟩
    have hcut_zero : ∀ w, w ≠ b → cut D b u (min (D.x b) t) (max (D.x b) t) w = 0 := by
      intro w hwb
      unfold cut tick
      have hn : ¬(min (D.x b) t < D.x w ∧ D.x w ≤ max (D.x b) t ∧
          D.height b u (D.x w) < D.y w) := fun h => hnear w hwb ⟨h.1.le, h.2.1⟩
      simp only [hn, ↓reduceIte]
    have hed := congrArg (fun x : ℤ => (x : ZMod 2))
      (edge_diff D hpq min_le_max hsep)
    rw [hcut_zero p hpb, hcut_zero q hqb, sub_self] at hed
    push_cast at hed
    rw [rayEdge_cast_zmod2 D hpq, rayEdge_cast_zmod2 D hpq] at hed
    have heq' := sub_eq_zero.mp hed
    rcases le_total (D.x b) t with h | h
    · simpa [max_eq_right h, min_eq_left h, D.height_left] using heq'
    · simpa [max_eq_left h, min_eq_right h, D.height_left] using heq'.symm
  · refine Finset.sum_bij (fun f _ => by
      classical
      exact if h : ∃ c, f = s(b, c) then Classical.choose h else b) ?_ ?_ ?_ ?_
    · intro f hf
      have hfCE := (Finset.mem_filter.mp hf).1
      have hbf : b ∈ f := not_not.mp (Finset.mem_filter.mp hf).2
      obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp hbf
      have hex : ∃ c, f = s(b, c) := ⟨c, hc⟩
      simp only [hex, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← Classical.choose_spec hex]
    · intro f1 hf1 f2 hf2 heq
      obtain ⟨c1, hc1⟩ := Sym2.mem_iff_exists.mp (not_not.mp (Finset.mem_filter.mp hf1).2)
      obtain ⟨c2, hc2⟩ := Sym2.mem_iff_exists.mp (not_not.mp (Finset.mem_filter.mp hf2).2)
      have hex1 : ∃ c, f1 = s(b, c) := ⟨c1, hc1⟩
      have hex2 : ∃ c, f2 = s(b, c) := ⟨c2, hc2⟩
      simp only [hex1, hex2, ↓reduceDIte] at heq
      rw [Classical.choose_spec hex1, Classical.choose_spec hex2, heq]
    · intro c hc
      have hcCE : s(b, c) ∈ CE := (Finset.mem_filter.mp hc).2
      refine ⟨s(b, c), Finset.mem_filter.mpr ⟨hcCE, not_not.mpr (Sym2.mem_mk_left b c)⟩, ?_⟩
      have hex : ∃ c', s(b, c) = s(b, c') := ⟨c, rfl⟩
      simp only [hex, ↓reduceDIte]
      rcases Sym2.eq_iff.mp (Classical.choose_spec hex) with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2.symm
      · exact h1.symm.trans h2.symm
    · intro f hf
      have hfCE := (Finset.mem_filter.mp hf).1
      have hbf : b ∈ f := not_not.mp (Finset.mem_filter.mp hf).2
      obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp hbf
      have hex : ∃ c, f = s(b, c) := ⟨c, hc⟩
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have hne : b ≠ Classical.choose hex := G.ne_of_adj (hCE_sub _ (hspec ▸ hfCE))
      generalize Classical.choose hex = c0 at hspec hne ⊢
      rw [hspec, raySym2_mk D hne]

omit [Fintype V] [DecidableEq V] in
private lemma rayEdge2_incident_right {G : SimpleGraph V} (D : Drawing G)
    {b u c : V} (_hbu : G.Adj b u) (hbc : G.Adj b c) (hxu : D.x b < D.x u)
    {t : ℝ} (hbt : D.x b < t) (hnear : ∀ z : V, D.x b < D.x z → t < D.x z) :
    rayEdge2 D b c t (D.height b u t) =
      if cyclicKey D b u < cyclicKey D b c then 1 else 0 := by
  unfold rayEdge2 cyclicKey
  by_cases hxc : D.x b < D.x c
  · have htc : t < D.x c := hnear c hxc
    have hmin : min (D.x b) (D.x c) ≤ t := (min_le_left _ _).trans hbt.le
    have hmax : t < max (D.x b) (D.x c) := lt_of_lt_of_le htc (le_max_right _ _)
    have hht : D.height b u t < D.height b c t ↔ D.slope b u < D.slope b c :=
      D.height_lt_iff_slope hbt
    simp [hmin, hmax, hht, hxu, hxc, Prod.Lex.lt_iff]
  · have hcb : D.x c < D.x b := lt_of_le_of_ne (le_of_not_gt hxc) (D.xinj.ne hbc.ne.symm)
    have hmax : max (D.x b) (D.x c) ≤ t := (max_le le_rfl hcb.le).trans hbt.le
    simp [hmax.not_gt, hxu, hxc, Prod.Lex.lt_iff]

omit [Fintype V] [DecidableEq V] in
private lemma rayEdge2_incident_left {G : SimpleGraph V} (D : Drawing G)
    {b u c : V} (_hbu : G.Adj b u) (hbc : G.Adj b c) (hxu : D.x u < D.x b)
    {t : ℝ} (htb : t < D.x b) (hnear : ∀ z : V, D.x z < D.x b → D.x z < t) :
    rayEdge2 D b c t (D.height b u t) =
      if cyclicKey D b c < cyclicKey D b u then 1 else 0 := by
  unfold rayEdge2 cyclicKey
  by_cases hxc : D.x c < D.x b
  · have hct : D.x c < t := hnear c hxc
    have hmin : min (D.x b) (D.x c) ≤ t := (min_le_right _ _).trans hct.le
    have hmax : t < max (D.x b) (D.x c) := lt_of_lt_of_le htb (le_max_left _ _)
    have hht : D.height b u t < D.height b c t ↔ D.slope b c < D.slope b u := by
      simp only [Drawing.height]
      have hneg : t - D.x b < 0 := sub_neg.mpr htb
      constructor <;> intro h <;> nlinarith
    simp [hmin, hmax, hht, hxu.not_gt, hxc.not_gt, Prod.Lex.lt_iff]
  · have hbc' : D.x b < D.x c := lt_of_le_of_ne (le_of_not_gt hxc) (D.xinj.ne hbc.ne)
    have hmin : t < min (D.x b) (D.x c) := lt_min htb (htb.trans hbc')
    simp [hmin.not_ge, hxu.not_gt, hbc', Prod.Lex.lt_iff]

/-- `leftSide D CE` is invariant under the face permutation `facePerm D` for any even-degree
edge set `CE`! -/
private lemma leftSide_facePerm {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (Finset.univ.filter fun w => s(z, w) ∈ CE).card)
    (d : G.Dart) : leftSide D CE (facePerm D d) = leftSide D CE d := by
  classical
  set b := d.snd
  set a := d.fst
  set w := cwNext D b a
  have hba : G.Adj b a := d.adj.symm
  have hbw : G.Adj b w := cwNext_mem D hba
  let I : Finset V := Finset.univ.filter fun c => s(b, c) ∈ CE
  have hI_even : Even I.card := hCE_even b
  have hI_sum1 : (∑ _c ∈ I, (1 : ZMod 2)) = 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := hI_even
    rw [hk, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  let W0 : ZMod 2 := ∑ f ∈ CE.filter (fun f => b ∉ f), raySym2 D f (D.x b) (D.y b)
  -- Helper to pick a point near b on the side of u.
  have hnear_pt : ∀ u, G.Adj b u →
      ∃ t : ℝ, min (D.x b) (D.x u) < t ∧ t < max (D.x b) (D.x u) ∧
        (∀ z : V, z ≠ b → ¬(min (D.x b) t ≤ D.x z ∧ D.x z ≤ max (D.x b) t)) ∧
        (D.x b < D.x u → D.x b < t ∧ ∀ z : V, D.x b < D.x z → t < D.x z) ∧
        (D.x u < D.x b → t < D.x b ∧ ∀ z : V, D.x z < D.x b → D.x z < t) := by
    intro u hbu
    rcases lt_or_gt_of_ne (D.xinj.ne hbu.ne) with hlt | hgt
    · let S := Finset.univ.filter fun z : V => D.x b < D.x z
      obtain ⟨z0, hz0, hzmin⟩ := Finset.exists_min_image S D.x
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      have hz0_lt : D.x b < D.x z0 := (Finset.mem_filter.mp hz0).2
      refine ⟨(D.x b + D.x z0) / 2, ?_, ?_, ?_, ?_, fun h => absurd hlt h.not_gt⟩
      · simp [min_eq_left hlt.le]; linarith
      · have hzu : D.x z0 ≤ D.x u := hzmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp [max_eq_right hlt.le]; linarith
      · intro z hzb ⟨h1, h2⟩
        have hbt : D.x b < (D.x b + D.x z0) / 2 := by linarith
        rw [min_eq_left hbt.le] at h1
        rw [max_eq_right hbt.le] at h2
        have hbz : D.x b < D.x z := lt_of_le_of_ne h1 (D.xinj.ne hzb.symm)
        have hzz0 := hzmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz⟩)
        linarith
      · intro _
        refine ⟨by linarith, fun z hbz => ?_⟩
        have hzz0 := hzmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz⟩)
        linarith
    · let S := Finset.univ.filter fun z : V => D.x z < D.x b
      obtain ⟨z0, hz0, hzmax⟩ := Finset.exists_max_image S D.x
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
      have hz0_lt : D.x z0 < D.x b := (Finset.mem_filter.mp hz0).2
      refine ⟨(D.x b + D.x z0) / 2, ?_, ?_, ?_, fun h => absurd hgt h.not_gt, ?_⟩
      · have hzu : D.x u ≤ D.x z0 := hzmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        simp [min_eq_right hgt.le]; linarith
      · simp [max_eq_left hgt.le]; linarith
      · intro z hzb ⟨h1, h2⟩
        have htb : (D.x b + D.x z0) / 2 < D.x b := by linarith
        rw [min_eq_right htb.le] at h1
        rw [max_eq_left htb.le] at h2
        have hzb' : D.x z < D.x b := lt_of_le_of_ne h2 (D.xinj.ne hzb)
        have hzz0 := hzmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb'⟩)
        linarith
      · intro _
        refine ⟨by linarith, fun z hzb => ?_⟩
        have hzz0 := hzmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb⟩)
        linarith
  -- Compute leftSide D CE d = W0 + ∑_{c ∈ I} (if cyclicKey D b c < cyclicKey D b a then 1 else 0).
  have hLHS : leftSide D CE d =
      W0 + ∑ c ∈ I, if cyclicKey D b c < cyclicKey D b a then (1 : ZMod 2) else 0 := by
    obtain ⟨ta, hta_lo, hta_hi, hta_near, hta_r, hta_l⟩ := hnear_pt a hba
    have hmid : (D.x a + D.x b) / 2 = (D.x b + D.x a) / 2 := by ring
    have hht : D.height a b ((D.x b + D.x a) / 2) = D.height b a ((D.x b + D.x a) / 2) :=
      D.height_symm d.adj.ne _
    have hbase := leftSide_eq_near D CE hCE_sub hCE_even hba hta_lo hta_hi hta_near
    unfold leftSide
    change cycleRay2 D CE ((D.x a + D.x b) / 2) (D.height a b ((D.x a + D.x b) / 2)) +
        (if D.x b < D.x a ∧ s(a, b) ∈ CE then 1 else 0) = _
    rw [hmid, hht, hbase]
    rcases lt_or_gt_of_ne (D.xinj.ne hba.ne) with hba_lt | hab_lt
    · -- D.x b < D.x a: right neighbor of b, correction is (s(b,a) ∈ CE).
      obtain ⟨hbt, hnr⟩ := hta_r hba_lt
      have hterm : (∑ c ∈ I, rayEdge2 D b c ta (D.height b a ta)) +
          (if D.x b < D.x a ∧ s(a, b) ∈ CE then (1 : ZMod 2) else 0) =
          ∑ c ∈ I, if cyclicKey D b a ≤ cyclicKey D b c then (1 : ZMod 2) else 0 := by
        have h1 : ∀ c ∈ I, rayEdge2 D b c ta (D.height b a ta) =
            if cyclicKey D b a < cyclicKey D b c then (1 : ZMod 2) else 0 := fun c hc =>
          rayEdge2_incident_right D hba (hCE_sub _ (Finset.mem_filter.mp hc).2) hba_lt hbt hnr
        rw [Finset.sum_congr rfl h1]
        have hcorr : (if D.x b < D.x a ∧ s(a, b) ∈ CE then (1 : ZMod 2) else 0) =
            ∑ c ∈ I, if c = a then (1 : ZMod 2) else 0 := by
          have hsum_ite : (∑ c ∈ I, if c = a then (1 : ZMod 2) else 0) =
              if a ∈ I then 1 else 0 := by simp
          rw [hsum_ite]
          have hmem_iff : s(a, b) ∈ CE ↔ a ∈ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_swap]
          simp only [hba_lt, true_and, hmem_iff]
        rw [hcorr, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hbc : G.Adj b c := hCE_sub _ (Finset.mem_filter.mp hc).2
        by_cases hca : c = a
        · subst hca; simp
        · have hne : cyclicKey D b a ≠ cyclicKey D b c := fun h =>
            hca (cyclicKey_inj D hba hbc h).symm
          by_cases hlt : cyclicKey D b a < cyclicKey D b c
          · simp [hca, hlt, le_of_lt hlt]
          · have hgt : ¬ cyclicKey D b a ≤ cyclicKey D b c := fun h =>
              hlt (lt_of_le_of_ne h hne)
            simp [hca, hlt, hgt]
      rw [add_assoc, hterm]
      congr 1
      have hflip : ∀ c ∈ I,
          (if cyclicKey D b a ≤ cyclicKey D b c then (1 : ZMod 2) else 0) =
          (1 : ZMod 2) + (if cyclicKey D b c < cyclicKey D b a then 1 else 0) := by
        intro c _
        by_cases h : cyclicKey D b c < cyclicKey D b a
        · simp only [h, h.not_ge, ↓reduceIte]; decide
        · simp [h, le_of_not_gt h]
      rw [Finset.sum_congr rfl hflip, Finset.sum_add_distrib, hI_sum1, zero_add]
    · -- D.x a < D.x b: left neighbor of b, correction is 0.
      obtain ⟨htb, hnl⟩ := hta_l hab_lt
      have h1 : ∀ c ∈ I, rayEdge2 D b c ta (D.height b a ta) =
          if cyclicKey D b c < cyclicKey D b a then (1 : ZMod 2) else 0 := fun c hc =>
        rayEdge2_incident_left D hba (hCE_sub _ (Finset.mem_filter.mp hc).2) hab_lt htb hnl
      simp only [hab_lt.not_gt, false_and, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl h1]
  -- Compute leftSide D CE (facePerm D d) = W0 + ∑_{c ∈ I} (cyclicKey D b c ≤ cyclicKey D b w).
  have hRHS : leftSide D CE (facePerm D d) =
      W0 + ∑ c ∈ I, if cyclicKey D b c ≤ cyclicKey D b w then (1 : ZMod 2) else 0 := by
    obtain ⟨tw, htw_lo, htw_hi, htw_near, htw_r, htw_l⟩ := hnear_pt w hbw
    have hbase := leftSide_eq_near D CE hCE_sub hCE_even hbw htw_lo htw_hi htw_near
    unfold leftSide
    change cycleRay2 D CE ((D.x b + D.x w) / 2) (D.height b w ((D.x b + D.x w) / 2)) +
        (if D.x w < D.x b ∧ s(b, w) ∈ CE then 1 else 0) = _
    rw [hbase]
    rcases lt_or_gt_of_ne (D.xinj.ne hbw.ne) with hbw_lt | hwb_lt
    · -- D.x b < D.x w: right neighbor of b, correction is 0.
      obtain ⟨hbt, hnr⟩ := htw_r hbw_lt
      have h1 : ∀ c ∈ I, rayEdge2 D b c tw (D.height b w tw) =
          if cyclicKey D b w < cyclicKey D b c then (1 : ZMod 2) else 0 := fun c hc =>
        rayEdge2_incident_right D hbw (hCE_sub _ (Finset.mem_filter.mp hc).2) hbw_lt hbt hnr
      simp only [hbw_lt.not_gt, false_and, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl h1]
      congr 1
      have hflip : ∀ c ∈ I,
          (if cyclicKey D b w < cyclicKey D b c then (1 : ZMod 2) else 0) =
          (1 : ZMod 2) + (if cyclicKey D b c ≤ cyclicKey D b w then 1 else 0) := by
        intro c _
        by_cases h : cyclicKey D b c ≤ cyclicKey D b w
        · simp only [h, h.not_gt, ↓reduceIte]; decide
        · simp [h, lt_of_not_ge h]
      rw [Finset.sum_congr rfl hflip, Finset.sum_add_distrib, hI_sum1, zero_add]
    · -- D.x w < D.x b: left neighbor of b, correction is (s(b, w) ∈ CE).
      obtain ⟨htb, hnl⟩ := htw_l hwb_lt
      have h1 : ∀ c ∈ I, rayEdge2 D b c tw (D.height b w tw) =
          if cyclicKey D b c < cyclicKey D b w then (1 : ZMod 2) else 0 := fun c hc =>
        rayEdge2_incident_left D hbw (hCE_sub _ (Finset.mem_filter.mp hc).2) hwb_lt htb hnl
      rw [add_assoc, Finset.sum_congr rfl h1]
      congr 1
      have hcorr : (if D.x w < D.x b ∧ s(b, w) ∈ CE then (1 : ZMod 2) else 0) =
          ∑ c ∈ I, if c = w then (1 : ZMod 2) else 0 := by
        have hsum_ite : (∑ c ∈ I, if c = w then (1 : ZMod 2) else 0) =
            if w ∈ I then 1 else 0 := by simp
        rw [hsum_ite]
        simp only [hwb_lt, true_and]
        by_cases hwI : w ∈ I
        · have : s(b, w) ∈ CE := (Finset.mem_filter.mp hwI).2
          simp [this, hwI]
        · have : s(b, w) ∉ CE := fun h => hwI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [this, hwI]
      rw [hcorr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hbc : G.Adj b c := hCE_sub _ (Finset.mem_filter.mp hc).2
      by_cases hcw : c = w
      · subst hcw; simp
      · have hne : cyclicKey D b c ≠ cyclicKey D b w := fun h =>
          hcw (cyclicKey_inj D hbc hbw h)
        by_cases hlt : cyclicKey D b c < cyclicKey D b w
        · simp [hcw, hlt, le_of_lt hlt]
        · have hgt : ¬ cyclicKey D b c ≤ cyclicKey D b w := fun h =>
            hlt (lt_of_le_of_ne h hne)
          simp [hcw, hlt, hgt]
  rw [hLHS, hRHS]
  congr 1
  rcases cwNext_spec D hba with hspec | ⟨hmin, hmax⟩
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hbc : G.Adj b c := hCE_sub _ (Finset.mem_filter.mp hc).2
    dsimp only [w]
    simp only [hspec c hbc]
  · have h1 : (∑ c ∈ I, if cyclicKey D b c < cyclicKey D b a then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        simp [hmin c (hCE_sub _ (Finset.mem_filter.mp hc).2)]
    have h2 : (∑ c ∈ I, if cyclicKey D b c ≤ cyclicKey D b w then (1 : ZMod 2) else 0) = 0 := by
      have : ∀ c ∈ I, (if cyclicKey D b c ≤ cyclicKey D b w then (1 : ZMod 2) else 0) = 1 :=
        fun c hc => by dsimp only [w]; simp [hmax c (hCE_sub _ (Finset.mem_filter.mp hc).2)]
      rw [Finset.sum_congr rfl this, hI_sum1]
    rw [h1, h2]

omit [DecidableEq V] in
/-- Jordan separation for a single non-bridge edge `d = (u, v)` in a straight-line planar drawing:
`d` and `d.symm` lie in DIFFERENT orbits of `facePerm D`. -/
private lemma diffOrbit_of_not_isBridge {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (d : G.Dart) (hreach : (G.deleteEdges {s(d.fst, d.snd)}).Reachable d.snd d.fst) :
    ¬ permRel (facePerm D) d d.symm := by
  classical
  obtain ⟨p0⟩ := hreach
  let p := p0.toPath
  let p' : G.Walk d.snd d.fst := p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hmap_id : ∀ e : Sym2 V,
      Sym2.map (SimpleGraph.Hom.ofLE
        (SimpleGraph.deleteEdges_le (G := G) {s(d.fst, d.snd)})) e = e := fun e => by
    rcases e with ⟨x, y⟩; rfl
  have hp'_nodup : p'.edges.Nodup := by
    rw [SimpleGraph.Walk.edges_map]
    exact p.2.edges_nodup.map fun e1 e2 heq => by rwa [hmap_id, hmap_id] at heq
  have hd_not_p' : s(d.fst, d.snd) ∉ p'.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map] at hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    rw [hmap_id] at heq
    have hdel := SimpleGraph.Walk.edges_subset_edgeSet p.1 he
    rw [heq] at hdel
    simp at hdel
  let CE : Finset (Sym2 V) := insert s(d.fst, d.snd) p'.edges.toFinset
  have hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact d.adj
    · exact SimpleGraph.Walk.edges_subset_edgeSet p' (List.mem_toFinset.mp hf')
  -- Every vertex has even degree in CE = {s(d.fst, d.snd)} ∪ p'.edges.
  have hCE_even : ∀ z : V, Even (Finset.univ.filter fun w => s(z, w) ∈ CE).card := by
    have hpath_parity : ∀ {x y : V} (q : G.Walk x y), q.edges.Nodup →
        ∀ z : V, ((Finset.univ.filter fun w => s(z, w) ∈ q.edges.toFinset).card : ZMod 2) =
          (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
      intro x y q
      induction q with
      | nil =>
        intro _ z
        simp only [SimpleGraph.Walk.edges_nil, List.toFinset_nil, Finset.notMem_empty,
          Finset.filter_false, Finset.card_empty, Nat.cast_zero, CharTwo.add_self_eq_zero]
      | @cons x y w hxy q ih =>
        intro hnd z
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        have hto : (s(x, y) :: q.edges).toFinset = insert s(x, y) q.edges.toFinset := by
          ext e; simp
        rw [SimpleGraph.Walk.edges_cons, hto]
        have hstep : (Finset.univ.filter fun u => s(z, u) ∈ insert s(x, y) q.edges.toFinset).card =
            (Finset.univ.filter fun u => s(z, u) ∈ q.edges.toFinset).card +
            (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
          by_cases hzx : z = x
          · subst hzx
            have hzy : z ≠ y := hxy.ne
            have hnot : y ∉ Finset.univ.filter fun u => s(z, u) ∈ q.edges.toFinset := by
              simp [hnd.1]
            have heq : (Finset.univ.filter fun u => s(z, u) ∈ insert s(z, y) q.edges.toFinset) =
                insert y (Finset.univ.filter fun u => s(z, u) ∈ q.edges.toFinset) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro (h | h)
                · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
                  · exact Or.inl rfl
                  · exact absurd h1 hzy
                · exact Or.inr h
              · rintro (rfl | h)
                · exact Or.inl rfl
                · exact Or.inr h
            rw [heq, Finset.card_insert_of_notMem hnot]
            simp [hzy]
          · by_cases hzy : z = y
            · subst hzy
              have hnot : x ∉ Finset.univ.filter fun u => s(z, u) ∈ q.edges.toFinset := by
                simp [Sym2.eq_swap, hnd.1]
              have heq : (Finset.univ.filter fun u => s(z, u) ∈ insert s(x, z) q.edges.toFinset) =
                  insert x (Finset.univ.filter fun u => s(z, u) ∈ q.edges.toFinset) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro (h | h)
                  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, rfl⟩
                    · exact absurd h1 hzx
                    · exact Or.inl rfl
                  · exact Or.inr h
                · rintro (rfl | h)
                  · exact Or.inl Sym2.eq_swap
                  · exact Or.inr h
              rw [heq, Finset.card_insert_of_notMem hnot]
              simp [hzx]
            · have heq : (Finset.univ.filter fun u => s(z, u) ∈ insert s(x, y) q.edges.toFinset) =
                  Finset.univ.filter fun u => s(z, u) ∈ q.edges.toFinset := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro (h | h)
                  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact absurd h1 hzx
                    · exact absurd h1 hzy
                  · exact h
                · exact Or.inr
              rw [heq]; simp [hzx, hzy]
        rw [hstep, Nat.cast_add, Nat.cast_add, ih hnd.2 z]
        have hcast : ∀ P : Prop, [Decidable P] →
            (((if P then 1 else 0 : ℕ) : ZMod 2)) = if P then (1 : ZMod 2) else 0 := by
          intro P _; split_ifs <;> simp
        rw [hcast, hcast]
        linear_combination (if z = y then (1 : ZMod 2) else 0) * (by decide : (2 : ZMod 2) = 0)
    intro z
    have hcard_eq : (Finset.univ.filter fun w => s(z, w) ∈ CE).card =
        (Finset.univ.filter fun w => s(z, w) ∈ p'.edges.toFinset).card +
        (if z = d.fst then 1 else 0) + (if z = d.snd then 1 else 0) := by
      by_cases hz1 : z = d.fst
      · have hnot : d.snd ∉ Finset.univ.filter fun w => s(z, w) ∈ p'.edges.toFinset := by
          rw [Finset.mem_filter]; rintro ⟨_, h⟩; rw [hz1] at h
          exact hd_not_p' (List.mem_toFinset.mp h)
        have heq : (Finset.univ.filter fun w => s(z, w) ∈ CE) =
            insert d.snd (Finset.univ.filter fun w => s(z, w) ∈ p'.edges.toFinset) := by
          ext w
          simp only [CE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hz1]
          constructor
          · rintro (h | h)
            · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact Or.inl rfl
              · exact absurd h1 d.adj.ne
            · exact Or.inr h
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr h
        rw [heq, Finset.card_insert_of_notMem hnot]; simp [hz1, d.adj.ne]
      · by_cases hz2 : z = d.snd
        · have hnot : d.fst ∉ Finset.univ.filter fun w => s(z, w) ∈ p'.edges.toFinset := by
            rw [Finset.mem_filter]; rintro ⟨_, h⟩; rw [hz2, Sym2.eq_swap] at h
            exact hd_not_p' (List.mem_toFinset.mp h)
          have heq : (Finset.univ.filter fun w => s(z, w) ∈ CE) =
              insert d.fst (Finset.univ.filter fun w => s(z, w) ∈ p'.edges.toFinset) := by
            ext w
            simp only [CE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hz2]
            constructor
            · rintro (h | h)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, rfl⟩
                · exact absurd h1 d.adj.ne.symm
                · exact Or.inl rfl
              · exact Or.inr h
            · rintro (rfl | h)
              · exact Or.inl Sym2.eq_swap
              · exact Or.inr h
          rw [heq, Finset.card_insert_of_notMem hnot]; simp [hz2]
        · have heq : (Finset.univ.filter fun w => s(z, w) ∈ CE) =
              Finset.univ.filter fun w => s(z, w) ∈ p'.edges.toFinset := by
            ext w
            simp only [CE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro (h | h)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1 hz1
                · exact absurd h1 hz2
              · exact h
            · exact Or.inr
          rw [heq]; simp [hz1, hz2]
    have hzmod : ((Finset.univ.filter fun w => s(z, w) ∈ CE).card : ZMod 2) = 0 := by
      rw [hcard_eq, Nat.cast_add, Nat.cast_add, hpath_parity p' hp'_nodup z]
      have hcast : ∀ P : Prop, [Decidable P] →
          (((if P then 1 else 0 : ℕ) : ZMod 2)) = if P then (1 : ZMod 2) else 0 := by
        intro P _; split_ifs <;> simp
      rw [hcast, hcast]
      linear_combination ((if z = d.fst then (1 : ZMod 2) else 0) +
        (if z = d.snd then (1 : ZMod 2) else 0)) * (by decide : (2 : ZMod 2) = 0)
    have hdvd : 2 ∣ (Finset.univ.filter fun w => s(z, w) ∈ CE).card :=
      (ZMod.natCast_eq_zero_iff _ 2).mp hzmod
    exact even_iff_two_dvd.mpr hdvd
  -- Now leftSide is invariant along orbits of facePerm D, yet differs on d and d.symm!
  intro hrel
  obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel (facePerm D) hrel
  have hinv : ∀ m : ℕ, leftSide D CE ((facePerm D ^ m) d) = leftSide D CE d := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, leftSide_facePerm D CE hCE_sub hCE_even, ih]
  have heq := hinv n
  rw [hn] at heq
  exact leftSide_symm_ne D CE d (Finset.mem_insert_self _ _) heq.symm

omit [DecidableEq V] in
/-- A bridge edge `d` ALWAYS has `d` and `d.symm` in the SAME orbit of `facePerm D`. -/
private lemma sameOrbit_of_isBridge {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (d : G.Dart) (hbr : ¬ (G.deleteEdges {s(d.fst, d.snd)}).Reachable d.snd d.fst) :
    permRel (facePerm D) d d.symm := by
  classical
  by_contra hnot
  let G' := G.deleteEdges {s(d.fst, d.snd)}
  have hcol : ∀ n : ℕ, G'.Reachable d.snd ((facePerm D ^ n) d).snd := by
    intro n
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      set e := (facePerm D ^ n) d
      by_cases h1 : facePerm D e = d
      · rw [h1]
      · have h2 : facePerm D e ≠ d.symm := fun h => hnot ⟨((n + 1 : ℕ) : ℤ), by
          rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]; exact h⟩
        have hne_edge : s((facePerm D e).fst, (facePerm D e).snd) ≠ s(d.fst, d.snd) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact h1 (SimpleGraph.Dart.ext _ _ (Prod.ext ha hb))
          · exact h2 (SimpleGraph.Dart.ext _ _ (Prod.ext ha hb))
        have hadj' : G'.Adj e.snd (facePerm D e).snd := by
          simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨(facePerm D e).adj, hne_edge⟩
        exact ih.trans hadj'.reachable
  have hord : 0 < orderOf (facePerm D) := orderOf_pos (facePerm D)
  have hprev := hcol (orderOf (facePerm D) - 1)
  have hfst : ((facePerm D ^ (orderOf (facePerm D) - 1)) d).snd = d.fst := by
    have h1 : facePerm D ((facePerm D ^ (orderOf (facePerm D) - 1)) d) = d := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rfl
    exact congrArg (fun x : G.Dart => x.fst) h1
  rw [hfst] at hprev
  exact hbr hprev

/-- Deleting one edge `{u, v}` from `G` gives a drawing `D'` of `G' = G.deleteEdges {s(u, v)}`. -/
private def drawingDeleteEdge {G : SimpleGraph V} (D : Drawing G) (u v : V) :
    Drawing (G.deleteEdges {s(u, v)}) where
  point := D.point
  xinj := D.xinj
  meet := fun _ _ _ _ hab hcd hne => D.meet hab.1 hcd.1 hne

/-- Relating `orbitCount (facePerm D') + I(G')` to `orbitCount (facePerm D * swap d d.symm) + I(G)`
when deleting edge `d = (u, v)`. -/
private lemma orbitCount_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (d : G.Dart) :
    let G' := G.deleteEdges {s(d.fst, d.snd)}
    let D' := drawingDeleteEdge D d.fst d.snd
    orbitCount (facePerm D') +
        (Finset.univ.filter fun v : V => G'.degree v = 0).card =
      orbitCount (facePerm D * Equiv.swap d d.symm) +
        (Finset.univ.filter fun v : V => G.degree v = 0).card := by
  classical
  intro G' D'
  let ψ := facePerm D * Equiv.swap d d.symm
  have hd_ne : d ≠ d.symm := fun h => d.adj.ne (congrArg (fun x : G.Dart => x.fst) h)
  -- Step 1: skip d from ψ to get ψ₁ on {x // x ≠ d}.
  let α₁ := {x : G.Dart // x ≠ d}
  have hψ₁_ne : ∀ x : α₁, (if ψ x.1 = d then ψ d else ψ x.1) ≠ d := by
    intro x
    split_ifs with h
    · intro h2; exact x.2 (ψ.injective (h.trans h2.symm))
    · exact h
  let f₁ : α₁ → α₁ := fun x => ⟨if ψ x.1 = d then ψ d else ψ x.1, hψ₁_ne x⟩
  have hf₁_inj : Function.Injective f₁ := by
    intro x y heq
    have hval := congrArg Subtype.val heq
    dsimp only [f₁] at hval
    split_ifs at hval with hx hy hy
    · exact Subtype.ext (ψ.injective (hx.trans hy.symm))
    · exact absurd (ψ.injective hval) y.2.symm
    · exact absurd (ψ.injective hval) x.2
    · exact Subtype.ext (ψ.injective hval)
  let ψ₁ : Equiv.Perm α₁ := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
  have h1 := orbitCount_skip_one ψ d ψ₁ (fun _ => rfl)
  -- Step 2: skip d.symm from ψ₁ to get ψ₂ on {y : α₁ // y ≠ ⟨d.symm, hd_ne.symm⟩}.
  let d2 : α₁ := ⟨d.symm, hd_ne.symm⟩
  let α₂ := {y : α₁ // y ≠ d2}
  have hψ₂_ne : ∀ y : α₂, (if ψ₁ y.1 = d2 then ψ₁ d2 else ψ₁ y.1) ≠ d2 := by
    intro y
    split_ifs with h
    · intro h2; exact y.2 (ψ₁.injective (h.trans h2.symm))
    · exact h
  let f₂ : α₂ → α₂ := fun y => ⟨if ψ₁ y.1 = d2 then ψ₁ d2 else ψ₁ y.1, hψ₂_ne y⟩
  have hf₂_inj : Function.Injective f₂ := by
    intro x y heq
    have hval := congrArg Subtype.val heq
    dsimp only [f₂] at hval
    split_ifs at hval with hx hy hy
    · exact Subtype.ext (ψ₁.injective (hx.trans hy.symm))
    · exact absurd (ψ₁.injective hval) y.2.symm
    · exact absurd (ψ₁.injective hval) x.2
    · exact Subtype.ext (ψ₁.injective hval)
  let ψ₂ : Equiv.Perm α₂ := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
  have h2 := orbitCount_skip_one ψ₁ d2 ψ₂ (fun _ => rfl)
  -- Step 3: Show α₂ ≃ G'.Dart intertwines ψ₂ with facePerm D'!
  let eDart : G'.Dart ≃ α₂ :=
    { toFun := fun x =>
        ⟨⟨⟨x.toProd, x.adj.1⟩, fun h => by
            have hx2 := SimpleGraph.deleteEdges_adj.mp x.adj
            have h1 := congrArg (fun z : G.Dart => z.fst) h
            have h2 := congrArg (fun z : G.Dart => z.snd) h
            exact hx2.2 (Set.mem_singleton_iff.mpr (congrArg₂ (fun a b => s(a, b)) h1 h2))⟩,
         fun h => by
            have hx2 := SimpleGraph.deleteEdges_adj.mp x.adj
            have h1 := congrArg (fun z : α₁ => z.1.fst) h
            have h2 := congrArg (fun z : α₁ => z.1.snd) h
            exact hx2.2 (Set.mem_singleton_iff.mpr
              ((congrArg₂ (fun a b => s(a, b)) h1 h2).trans Sym2.eq_swap))⟩
      invFun := fun y =>
        ⟨y.1.1.toProd, SimpleGraph.deleteEdges_adj.mpr ⟨y.1.1.adj, fun h => by
          simp only [Set.mem_singleton_iff] at h
          rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact y.1.2 (SimpleGraph.Dart.ext _ _ (Prod.ext ha hb))
          · exact y.2 (Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext ha hb)))⟩⟩
      left_inv := fun x => SimpleGraph.Dart.ext _ _ rfl
      right_inv := fun y => Subtype.ext (Subtype.ext (SimpleGraph.Dart.ext _ _ rfl)) }
  have hconj : ∀ x : G'.Dart, eDart (facePerm D' x) = ψ₂ (eDart x) := by
    intro x
    refine Subtype.ext (Subtype.ext ?_)
    -- Check that cwNext D' x.snd x.fst skips d.snd (if x.snd = d.fst) or d.fst (if x.snd = d.snd).
    set b := x.snd
    set a := x.fst
    have hba' : G'.Adj b a := x.adj.symm
    have hba : G.Adj b a := hba'.1
    have hcw_eq : cwNext D' b a =
        if cwNext D b a = d.snd ∧ b = d.fst then cwNext D d.fst d.snd
        else if cwNext D b a = d.fst ∧ b = d.snd then cwNext D d.snd d.fst
        else cwNext D b a := by
      -- Prove via cyclicKey characterization: cwNext D' b a is the immediate predecessor of a
      -- in G'.neighborFinset b, which removes {d.snd} (if b = d.fst) or {d.fst} (if b = d.snd).
      have hkey_eq : ∀ u, cyclicKey D' b u = cyclicKey D b u := fun _ => rfl
      have hcw'_adj : G'.Adj b (cwNext D' b a) := cwNext_mem D' hba'
      have hcw_adj : G.Adj b (cwNext D b a) := cwNext_mem D hba
      -- Helper: if w is the immediate cwNext of a in G', then cwNext D' b a = w.
      have huniq : ∀ w, G'.Adj b w →
          ((∀ u, G'.Adj b u → (cyclicKey D b u < cyclicKey D b a ↔
              cyclicKey D b u ≤ cyclicKey D b w)) ∨
           ((∀ u, G'.Adj b u → ¬ cyclicKey D b u < cyclicKey D b a) ∧
            ∀ u, G'.Adj b u → cyclicKey D b u ≤ cyclicKey D b w)) →
          cwNext D' b a = w := by
        intro w hw hspec_w
        have hspec' := cwNext_spec D' hba'
        simp only [hkey_eq] at hspec'
        rcases hspec' with h1 | ⟨hmin1, hmax1⟩ <;> rcases hspec_w with h2 | ⟨hmin2, hmax2⟩
        · have hle1 : cyclicKey D b w ≤ cyclicKey D b (cwNext D' b a) :=
            (h1 w hw).mp ((h2 w hw).mpr le_rfl)
          have hle2 : cyclicKey D b (cwNext D' b a) ≤ cyclicKey D b w :=
            (h2 _ hcw'_adj).mp ((h1 _ hcw'_adj).mpr le_rfl)
          exact cyclicKey_inj D hcw'_adj.1 hw.1 (le_antisymm hle2 hle1)
        · exact absurd ((h1 _ hcw'_adj).mpr le_rfl) (hmin2 _ hcw'_adj)
        · exact absurd ((h2 w hw).mpr le_rfl) (hmin1 w hw)
        · exact cyclicKey_inj D hcw'_adj.1 hw.1
            (le_antisymm (hmax2 _ hcw'_adj) (hmax1 w hw))
      -- Helper for skipping a single neighbor `rm` of `b` (when `rm ≠ a`).
      have hskip_rm : ∀ rm : V, G.Adj b rm → rm ≠ a →
          (∀ u, G'.Adj b u ↔ G.Adj b u ∧ u ≠ rm) →
          cwNext D' b a = if cwNext D b a = rm then cwNext D b rm else cwNext D b a := by
        intro rm hrm hrm_ne hiff
        split_ifs with hhit
        · have hcw2_ne : cwNext D b rm ≠ rm := by
            intro hself
            have hall := (cwNext_eq_self_iff D hrm).mp hself
            exact hrm_ne (hall a hba).symm
          have hcw2_adj' : G'.Adj b (cwNext D b rm) :=
            (hiff _).mpr ⟨cwNext_mem D hrm, hcw2_ne⟩
          refine huniq _ hcw2_adj' ?_
          rcases cwNext_spec D hba with h1 | ⟨hmin1, hmax1⟩
          · -- rm = cwNext D b a < a
            have hrm_lt_a : cyclicKey D b rm < cyclicKey D b a := (h1 rm hrm).mpr (by rw [hhit])
            rcases cwNext_spec D hrm with h2 | ⟨hmin2, hmax2⟩
            · left; intro u hu
              obtain ⟨huG, hu_ne⟩ := (hiff u).mp hu
              rw [h1 u huG, hhit]
              have hne_key : cyclicKey D b u ≠ cyclicKey D b rm := fun h =>
                hu_ne (cyclicKey_inj D huG hrm h)
              rw [← h2 u huG]
              exact ⟨fun hle => lt_of_le_of_ne hle hne_key, le_of_lt⟩
            · right
              refine ⟨fun u hu hlt => ?_, fun u hu => hmax2 u ((hiff u).mp hu).1⟩
              obtain ⟨huG, hu_ne⟩ := (hiff u).mp hu
              have hle : cyclicKey D b u ≤ cyclicKey D b rm := hhit ▸ (h1 u huG).mp hlt
              have hne_key : cyclicKey D b u ≠ cyclicKey D b rm := fun h =>
                hu_ne (cyclicKey_inj D huG hrm h)
              exact hmin2 u huG (lt_of_le_of_ne hle hne_key)
          · -- a is min in G, rm is max in G
            rcases cwNext_spec D hrm with h2 | ⟨hmin2, hmax2⟩
            · right
              refine ⟨fun u hu => hmin1 u ((hiff u).mp hu).1, fun u hu => ?_⟩
              obtain ⟨huG, hu_ne⟩ := (hiff u).mp hu
              have hle : cyclicKey D b u ≤ cyclicKey D b rm := hhit ▸ hmax1 u huG
              have hne_key : cyclicKey D b u ≠ cyclicKey D b rm := fun h =>
                hu_ne (cyclicKey_inj D huG hrm h)
              exact (h2 u huG).mp (lt_of_le_of_ne hle hne_key)
            · exact absurd hrm_ne (fun h => hmin2 a hba (by
                have hle := hhit ▸ hmax1 a hba
                exact lt_of_le_of_ne hle (fun hk => h (cyclicKey_inj D hba hrm hk).symm)))
        · have hcw_adj' : G'.Adj b (cwNext D b a) := (hiff _).mpr ⟨hcw_adj, hhit⟩
          refine huniq _ hcw_adj' ?_
          rcases cwNext_spec D hba with h1 | ⟨hmin1, hmax1⟩
          · left; intro u hu; exact h1 u ((hiff u).mp hu).1
          · right; exact ⟨fun u hu => hmin1 u ((hiff u).mp hu).1,
              fun u hu => hmax1 u ((hiff u).mp hu).1⟩
      by_cases hb1 : b = d.fst
      · have hne2 : b ≠ d.snd := hb1 ▸ d.adj.ne
        have hrm_ne : d.snd ≠ a := fun h =>
          (SimpleGraph.deleteEdges_adj.mp x.adj).2 (by
            simp only [Set.mem_singleton_iff]; change s(a, b) = _; rw [← h, ← hb1, Sym2.eq_swap])
        have hiff : ∀ u, G'.Adj b u ↔ G.Adj b u ∧ u ≠ d.snd := fun u => by
          simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hb1]
          constructor
          · rintro ⟨huG, hne⟩; exact ⟨huG, fun h => hne (by rw [h])⟩
          · rintro ⟨huG, hne⟩; refine ⟨huG, fun h => ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hne h2
            · exact d.adj.ne h1
        have hres := hskip_rm d.snd (hb1 ▸ d.adj) hrm_ne hiff
        rw [hres]
        by_cases hc : cwNext D b a = d.snd
        · simp [hb1]
        · simp [hc, hne2]
      · by_cases hb2 : b = d.snd
        · have hrm_ne : d.fst ≠ a := fun h =>
            (SimpleGraph.deleteEdges_adj.mp x.adj).2 (by
              simp only [Set.mem_singleton_iff]; change s(a, b) = _; rw [← h, ← hb2])
          have hiff : ∀ u, G'.Adj b u ↔ G.Adj b u ∧ u ≠ d.fst := fun u => by
            simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hb2]
            constructor
            · rintro ⟨huG, hne⟩; exact ⟨huG, fun h => hne (by rw [h, Sym2.eq_swap])⟩
            · rintro ⟨huG, hne⟩; refine ⟨huG, fun h => ?_⟩
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact d.adj.ne.symm h1
              · exact hne h2
          have hres := hskip_rm d.fst (hb2 ▸ d.adj.symm) hrm_ne hiff
          rw [hres]
          by_cases hc : cwNext D b a = d.fst
          · simp [hb2]
          · simp [hb2]
        · have hiff : ∀ u, G'.Adj b u ↔ G.Adj b u := fun u => by
            simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            refine ⟨fun h => h.1, fun huG => ⟨huG, fun h => ?_⟩⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hb1 h1
            · exact hb2 h1
          simp only [hb1, hb2, and_false, ↓reduceIte]
          refine huniq (cwNext D b a) ((hiff _).mpr hcw_adj) ?_
          rcases cwNext_spec D hba with h1 | ⟨hmin1, hmax1⟩
          · left; intro u hu; exact h1 u ((hiff u).mp hu)
          · right; exact ⟨fun u hu => hmin1 u ((hiff u).mp hu),
              fun u hu => hmax1 u ((hiff u).mp hu)⟩
    -- Now compare with ψ₂ (eDart x).
    set y := eDart x
    have hy_ne1 : y.1.1 ≠ d := y.1.2
    have hy_ne2 : y.1.1 ≠ d.symm := fun h => y.2 (Subtype.ext h)
    have hψy : ψ y.1.1 = facePerm D y.1.1 := by
      simp [ψ, Equiv.swap_apply_of_ne_of_ne hy_ne1 hy_ne2]
    have hψd : ψ d = facePerm D d.symm := by simp [ψ]
    have hψd2 : ψ d.symm = facePerm D d := by simp [ψ]
    have hψ1_val : (ψ₁ y.1).1 = if facePerm D y.1.1 = d then facePerm D d.symm
        else facePerm D y.1.1 := by
      change (if ψ y.1.1 = d then ψ d else ψ y.1.1) = _
      rw [hψy, hψd]
    have hψ2_val : (ψ₂ y).1.1 =
        if (ψ₁ y.1) = d2 then (ψ₁ d2).1 else (ψ₁ y.1).1 := by
      change (if ψ₁ y.1 = d2 then ψ₁ d2 else ψ₁ y.1).1 = _
      split_ifs <;> rfl
    have hψ1_d2 : (ψ₁ d2).1 = if facePerm D d = d then facePerm D d.symm else facePerm D d := by
      change (if ψ d.symm = d then ψ d else ψ d.symm) = _
      rw [hψd2, hψd]
    have hfd_ne_d : facePerm D d ≠ d := fun h =>
      d.adj.ne.symm (congrArg (fun z : G.Dart => z.fst) h)
    rw [ite_eq_right hfd_ne_d] at hψ1_d2
    have hfd2_ne_d2 : facePerm D d.symm ≠ d.symm := fun h =>
      d.adj.ne (congrArg (fun z : G.Dart => z.fst) h)
    rw [hψ2_val]
    by_cases hc1 : facePerm D y.1.1 = d
    · have hfb : b = d.fst ∧ cwNext D b a = d.snd :=
        ⟨congrArg (fun z : G.Dart => z.fst) hc1, congrArg (fun z : G.Dart => z.snd) hc1⟩
      have hnot_d2 : ψ₁ y.1 ≠ d2 := by
        intro heq
        have hv := congrArg Subtype.val heq
        rw [hψ1_val, ite_eq_left hc1] at hv
        exact hfd2_ne_d2 hv
      rw [ite_eq_right hnot_d2, hψ1_val, ite_eq_left hc1]
      refine SimpleGraph.Dart.ext _ _ (Prod.ext hfb.1 ?_)
      change cwNext D' b a = (facePerm D d.symm).snd
      rw [hcw_eq, ite_eq_left ⟨hfb.2, hfb.1⟩]; rfl
    · by_cases hc2 : facePerm D y.1.1 = d.symm
      · have hfb : b = d.snd ∧ cwNext D b a = d.fst :=
          ⟨congrArg (fun z : G.Dart => z.fst) hc2, congrArg (fun z : G.Dart => z.snd) hc2⟩
        have his_d2 : ψ₁ y.1 = d2 := by
          apply Subtype.ext
          rw [hψ1_val, ite_eq_right hc1, hc2]
        rw [ite_eq_left his_d2, hψ1_d2]
        refine SimpleGraph.Dart.ext _ _ (Prod.ext hfb.1 ?_)
        change cwNext D' b a = (facePerm D d).snd
        rw [hcw_eq, ite_eq_right (fun h => d.adj.ne (h.2.symm.trans hfb.1)),
          ite_eq_left ⟨hfb.2, hfb.1⟩]
        rfl
      · have hnot_d2 : ψ₁ y.1 ≠ d2 := by
          intro heq
          have hv := congrArg Subtype.val heq
          rw [hψ1_val, ite_eq_right hc1] at hv
          exact hc2 hv
        have hnot1 : ¬(cwNext D b a = d.snd ∧ b = d.fst) := fun ⟨h1, h2⟩ =>
          hc1 (SimpleGraph.Dart.ext _ _ (Prod.ext h2 h1))
        have hnot2 : ¬(cwNext D b a = d.fst ∧ b = d.snd) := fun ⟨h1, h2⟩ =>
          hc2 (SimpleGraph.Dart.ext _ _ (Prod.ext h2 h1))
        rw [ite_eq_right hnot_d2, hψ1_val, ite_eq_right hc1]
        refine SimpleGraph.Dart.ext _ _ (Prod.ext rfl ?_)
        change cwNext D' b a = (facePerm D y.1.1).snd
        rw [hcw_eq, ite_eq_right hnot1, ite_eq_right hnot2]; rfl
  -- Step 4: orbitCount (facePerm D') = orbitCount ψ₂ via conjugation eDart!
  have horb_eq : orbitCount (facePerm D') = orbitCount ψ₂ := by
    have hnat : ∀ n : ℕ, ∀ x : G'.Dart, eDart ((facePerm D' ^ n) x) = (ψ₂ ^ n) (eDart x) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro x; rw [pow_succ', Equiv.Perm.mul_apply, hconj, ih, pow_succ', Equiv.Perm.mul_apply]
    have hiff : ∀ x y : G'.Dart, permRel (facePerm D') x y ↔ permRel ψ₂ (eDart x) (eDart y) := by
      intro x y
      constructor
      · intro h
        obtain ⟨n, rfl⟩ := exists_pos_pow_eq_of_permRel (facePerm D') h
        exact ⟨n, by simpa using (hnat n x).symm⟩
      · intro h
        obtain ⟨n, hn⟩ := exists_pos_pow_eq_of_permRel ψ₂ h
        exact ⟨(n : ℤ), by rw [zpow_natCast]; exact eDart.injective ((hnat n x).trans hn)⟩
    let qf : Quotient (permSetoid (facePerm D')) → Quotient (permSetoid ψ₂) :=
      Quotient.lift (fun x => Quotient.mk (permSetoid ψ₂) (eDart x))
        fun x y h => Quotient.sound ((hiff x y).mp h)
    refine Fintype.card_of_bijective (f := qf) ⟨?_, ?_⟩
    · intro q1 q2 heq
      obtain ⟨x1, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨x2, rfl⟩ := Quotient.exists_rep q2
      exact Quotient.sound ((hiff x1 x2).mpr (Quotient.exact heq))
    · intro q
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk (permSetoid (facePerm D')) (eDart.symm y), by
        change Quotient.mk (permSetoid ψ₂) (eDart (eDart.symm y)) = _
        simp⟩
  -- Step 5: Fixed-point indicators match newly isolated endpoints d.fst and d.snd!
  have hfix1 : (ψ d = d) ↔ G'.degree d.fst = 0 := by
    have h1' : ψ d = d ↔ cwNext D d.fst d.snd = d.snd := by
      simp only [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      constructor
      · intro h; exact congrArg (fun z : G.Dart => z.snd) h
      · intro h; exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl h)
    rw [h1', cwNext_eq_self_iff D d.adj, SimpleGraph.degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hall u hu
      have hu' : G'.Adj d.fst u := (SimpleGraph.mem_neighborFinset G' d.fst u).mp hu
      have heq := hall u hu'.1
      exact hu'.2 (by simp [heq])
    · intro hemp u hu
      by_contra hne
      have hu' : G'.Adj d.fst u := by
        simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hu, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne h2
        · exact d.adj.ne h1
      exact hemp u ((SimpleGraph.mem_neighborFinset G' d.fst u).mpr hu')
  have hfix2 : (ψ₁ d2 = d2) ↔ G'.degree d.snd = 0 := by
    have hfd_ne_d : facePerm D d ≠ d := fun h =>
      d.adj.ne.symm (congrArg (fun z : G.Dart => z.fst) h)
    have h1' : ψ₁ d2 = d2 ↔ cwNext D d.snd d.fst = d.fst := by
      have hval : (ψ₁ d2).1 = facePerm D d := by
        change (if ψ d.symm = d then ψ d else ψ d.symm) = _
        have : ψ d.symm = facePerm D d := by simp [ψ]
        rw [this, ite_eq_right hfd_ne_d]
      constructor
      · intro h
        have hv : facePerm D d = d.symm := hval.symm.trans (congrArg Subtype.val h)
        exact congrArg (fun z : G.Dart => z.snd) hv
      · intro h
        apply Subtype.ext
        rw [hval]
        exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl h)
    rw [h1', cwNext_eq_self_iff D d.adj.symm, SimpleGraph.degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hall u hu
      have hu' : G'.Adj d.snd u := (SimpleGraph.mem_neighborFinset G' d.snd u).mp hu
      have heq := hall u hu'.1
      exact hu'.2 (by simp [heq, Sym2.eq_swap])
    · intro hemp u hu
      by_contra hne
      have hu' : G'.Adj d.snd u := by
        simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hu, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact d.adj.ne.symm h1
        · exact hne h2
      exact hemp u ((SimpleGraph.mem_neighborFinset G' d.snd u).mpr hu')
  have hiso_diff : (Finset.univ.filter fun v : V => G'.degree v = 0).card =
      (Finset.univ.filter fun v : V => G.degree v = 0).card +
      (if G'.degree d.fst = 0 then 1 else 0) + (if G'.degree d.snd = 0 then 1 else 0) := by
    have hpos1 : G.degree d.fst ≠ 0 := by
      intro h0
      have := (Finset.card_eq_zero.mp h0)
      have hmem : d.snd ∈ G.neighborFinset d.fst :=
        (SimpleGraph.mem_neighborFinset G d.fst d.snd).mpr d.adj
      rw [this] at hmem; simp at hmem
    have hpos2 : G.degree d.snd ≠ 0 := by
      intro h0
      have := (Finset.card_eq_zero.mp h0)
      have hmem : d.fst ∈ G.neighborFinset d.snd :=
        (SimpleGraph.mem_neighborFinset G d.snd d.fst).mpr d.adj.symm
      rw [this] at hmem; simp at hmem
    have hother : ∀ v : V, v ≠ d.fst → v ≠ d.snd → G'.degree v = G.degree v := by
      intro v hv1 hv2
      simp only [SimpleGraph.degree]
      congr 1; ext u
      simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      refine ⟨fun h => h.1, fun hu => ⟨hu, fun h => ?_⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv1 h1
      · exact hv2 h1
    have hsum : ∀ (P : V → Prop) [DecidablePred P],
        (Finset.univ.filter P).card = ∑ v : V, if P v then 1 else 0 := fun P _ => by
      rw [Finset.card_filter]
    rw [hsum, hsum]
    have hsplit : ∀ f : V → ℕ, ∑ v : V, f v =
        f d.fst + f d.snd + ∑ v ∈ (Finset.univ.erase d.fst).erase d.snd, f v := by
      intro f
      have hmem2 : d.snd ∈ Finset.univ.erase d.fst :=
        Finset.mem_erase.mpr ⟨d.adj.ne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.fst),
        ← Finset.add_sum_erase _ _ hmem2, add_assoc]
    rw [hsplit, hsplit]
    have hrest : ∑ v ∈ (Finset.univ.erase d.fst).erase d.snd,
          (if G'.degree v = 0 then 1 else 0) =
        ∑ v ∈ (Finset.univ.erase d.fst).erase d.snd,
          (if G.degree v = 0 then 1 else 0) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv2 : v ≠ d.snd := (Finset.mem_erase.mp hv).1
      have hv1 : v ≠ d.fst := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      rw [hother v hv1 hv2]
    rw [hrest, ite_eq_right hpos1, ite_eq_right hpos2]
    omega
  rw [horb_eq, hiso_diff]
  simp only [hfix1, hfix2] at h1 h2
  change orbitCount ψ₂ + _ = orbitCount ψ + _
  omega

omit [DecidableEq V] in
/-- Deleting a non-bridge edge preserves the number of connected components; deleting a bridge
increases it by 1. -/
private lemma card_connectedComponent_deleteEdge {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) :
    let G' := G.deleteEdges {s(u, v)}
    Fintype.card G'.ConnectedComponent =
      Fintype.card G.ConnectedComponent +
        @ite _ (G'.Reachable u v) (Classical.propDecidable _) 0 1 := by
  classical
  intro G'
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
  let proj : G'.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift (fun x => G.connectedComponentMk x) fun a b hab =>
      SimpleGraph.ConnectedComponent.eq.mpr (hab.mono hle)
  have hproj_surj : Function.Surjective proj := fun c => by
    obtain ⟨x, rfl⟩ := c.exists_rep
    exact ⟨G'.connectedComponentMk x, rfl⟩
  -- Any G-walk can be split at occurrences of s(u, v) into G'-reachability to u or v.
  have hreach_split : ∀ x y : V, G.Reachable x y →
      G'.Reachable x y ∨
      (G'.Reachable x u ∧ G'.Reachable v y) ∨
      (G'.Reachable x v ∧ G'.Reachable u y) := by
    intro x y ⟨p⟩
    induction p with
    | nil => left; exact SimpleGraph.Reachable.refl _
    | @cons a b c hab q ih =>
      by_cases he : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
          · right; left; exact ⟨SimpleGraph.Reachable.refl _, h⟩
          · right; left; exact ⟨SimpleGraph.Reachable.refl _, h2⟩
          · left; exact h2
        · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
          · right; right; exact ⟨SimpleGraph.Reachable.refl _, h⟩
          · left; exact h2
          · right; right; exact ⟨SimpleGraph.Reachable.refl _, h2⟩
      · have hab' : G'.Adj a b := by
          simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hab, he⟩
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact hab'.reachable.trans h
        · right; left; exact ⟨hab'.reachable.trans h1, h2⟩
        · right; right; exact ⟨hab'.reachable.trans h1, h2⟩
  split_ifs with hr
  · simp only [add_zero]
    refine Fintype.card_of_bijective (f := proj) ⟨?_, hproj_surj⟩
    intro c1 c2 heq
    obtain ⟨x, rfl⟩ := c1.exists_rep
    obtain ⟨y, rfl⟩ := c2.exists_rep
    have hG : G.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp heq
    apply SimpleGraph.ConnectedComponent.eq.mpr
    rcases hreach_split x y hG with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact h1.trans (hr.trans h2)
    · exact h1.trans (hr.symm.trans h2)
  · let cu : G'.ConnectedComponent := G'.connectedComponentMk u
    let cv : G'.ConnectedComponent := G'.connectedComponentMk v
    have hcuv : cu ≠ cv := fun h => hr (SimpleGraph.ConnectedComponent.eq.mp h)
    have hbij : Fintype.card {c : G'.ConnectedComponent // c ≠ cv} =
        Fintype.card G.ConnectedComponent := by
      refine Fintype.card_of_bijective (f := fun c => proj c.1) ⟨?_, ?_⟩
      · intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
        refine Subtype.ext ?_
        obtain ⟨x, rfl⟩ := c1.exists_rep
        obtain ⟨y, rfl⟩ := c2.exists_rep
        have hG : G.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp heq
        apply SimpleGraph.ConnectedComponent.eq.mpr
        rcases hreach_split x y hG with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h2.symm) hc2
        · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr h1) hc1
      · intro c
        obtain ⟨x, rfl⟩ := c.exists_rep
        by_cases hx : G'.connectedComponentMk x = cv
        · exact ⟨⟨cu, hcuv⟩, by
            have hxv : G'.Reachable x v := SimpleGraph.ConnectedComponent.eq.mp hx
            exact SimpleGraph.ConnectedComponent.eq.mpr
              (huv.reachable.trans (hxv.mono hle).symm)⟩
        · exact ⟨⟨G'.connectedComponentMk x, hx⟩, rfl⟩
    have hcompl : Fintype.card {c : G'.ConnectedComponent // c ≠ cv} + 1 =
        Fintype.card G'.ConnectedComponent := by
      rw [Fintype.card_subtype_compl]
      have h1 : Fintype.card {c : G'.ConnectedComponent // c = cv} = 1 := Fintype.card_unique
      have hpos : 0 < Fintype.card G'.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cv⟩
      omega
    omega

omit [DecidableEq V] in
/-- **Euler's formula for straight-line planar graphs** (in combinatorial-map form):
`V + F_dart + I = E + 2 * C` for every finite straight-line planar graph `G` with drawing `D`. -/
private lemma euler_formula_straightLine {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G) :
    Fintype.card V + orbitCount (facePerm D) +
        (Finset.univ.filter fun v : V => G.degree v = 0).card =
      G.edgeFinset.card + 2 * Fintype.card G.ConnectedComponent := by
  classical
  -- Induct on the number of edges G.edgeFinset.card.
  generalize hm : G.edgeFinset.card = m
  induction m generalizing G with
  | zero =>
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v huv => by
      have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      rw [Finset.card_eq_zero.mp hm] at hmem
      simp at hmem
    have hdart0 : IsEmpty G.Dart := ⟨fun d => hno_adj d.fst d.snd d.adj⟩
    have horb0 : orbitCount (facePerm D) = 0 := by
      unfold orbitCount
      have : IsEmpty (Quotient (permSetoid (facePerm D))) :=
        ⟨fun q => by obtain ⟨d, _⟩ := Quotient.exists_rep q; exact hdart0.false d⟩
      exact Fintype.card_eq_zero
    have hiso : (Finset.univ.filter fun v : V => G.degree v = 0).card = Fintype.card V := by
      have : (Finset.univ.filter fun v : V => G.degree v = 0) = Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; exact hno_adj v u ((SimpleGraph.mem_neighborFinset G v u).mp hu)
      rw [this, Finset.card_univ]
    have hcomp : Fintype.card G.ConnectedComponent = Fintype.card V := by
      refine (Fintype.card_of_bijective (f := G.connectedComponentMk) ⟨?_, ?_⟩).symm
      · intro u v heq
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp heq
        cases p with
        | nil => rfl
        | cons huv _ => exact absurd huv (hno_adj _ _)
      · intro c; obtain ⟨v, rfl⟩ := c.exists_rep; exact ⟨v, rfl⟩
    omega
  | succ m ih =>
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    rcases e with ⟨u, v⟩
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    let d : G.Dart := ⟨(u, v), huv⟩
    let G' := G.deleteEdges {s(u, v)}
    let D' := drawingDeleteEdge D u v
    have hcard' : G'.edgeFinset.card = m := by
      have hset : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext f; simp [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
      rw [hset, Finset.card_erase_of_mem he, hm]; omega
    have hIH := ih D' hcard'
    have hdel := orbitCount_deleteEdge D d
    have hcc := card_connectedComponent_deleteEdge huv
    have hd_ne : d ≠ d.symm := fun h => huv.ne (congrArg (fun z : G.Dart => z.fst) h)
    by_cases hr : G'.Reachable u v
    · have hdiff := diffOrbit_of_not_isBridge D d hr.symm
      have hswap := orbitCount_mul_swap_of_diffOrbit (facePerm D) hdiff
      have hcc' : Fintype.card G'.ConnectedComponent = Fintype.card G.ConnectedComponent := by
        simpa [G', hr] using hcc
      dsimp only [G', D', d] at hdel hcc' hswap hIH
      rw [hm] at *; omega
    · have hsame := sameOrbit_of_isBridge D d (fun h => hr h.symm)
      have hswap := orbitCount_mul_swap_of_sameOrbit (facePerm D) hd_ne hsame
      have hcc' : Fintype.card G'.ConnectedComponent = Fintype.card G.ConnectedComponent + 1 := by
        simpa [G', hr] using hcc
      dsimp only [G', D', d] at hdel hcc' hswap hIH
      rw [hm] at *; omega

/-- Every finite straight-line planar bipartite graph satisfies `|E(G)| ≤ 2 |V(G)|`. -/
private lemma planar_bipartite_edge_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hP : G.IsPlanar) (hB : G.IsBipartite) :
    G.edgeFinset.card ≤ 2 * Fintype.card V := by
  classical
  -- Strong induction on Fintype.card V: peel off any vertex of degree ≤ 1; when min degree ≥ 2,
  -- every orbit of facePerm D has length ≥ 4 (no triangles since G is bipartite!), so Euler's
  -- formula gives 2 * E = ∑ orbit lengths ≥ 4 * F_dart = 4 * (E - V + 2C) ≥ 4 * (E - V) ⇒ E ≤ 2V!
  suffices ∀ n (W : Type _) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ (H : SimpleGraph W) [DecidableRel H.Adj], H.IsPlanar → H.IsBipartite →
        H.edgeFinset.card ≤ 2 * Fintype.card W by
    exact this (Fintype.card V) V rfl G hP hB
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ hn H _ hH hHB
    cases isEmpty_or_nonempty W with
    | inl hemp =>
      have h0 : H.edgeFinset = ∅ := by
        ext e; rcases e with ⟨u, _⟩; exact (hemp.false u).elim
      simp [h0]
    | inr hne =>
      by_cases hlow : ∃ v : W, H.degree v ≤ 1
      · obtain ⟨v, hv⟩ := hlow
        let W' := {w : W // w ≠ v}
        let H' : SimpleGraph W' := H.comap (Function.Embedding.subtype _)
        have hH'_planar : H'.IsPlanar :=
          planar_of_injective_hom hH ⟨Subtype.val, fun h => h⟩ Subtype.val_injective
        have hH'_bip : H'.IsBipartite := by
          obtain ⟨c⟩ := hHB
          exact ⟨SimpleGraph.Coloring.mk (fun w => c w.1) fun h => c.valid h⟩
        have hcardW' : Fintype.card W' + 1 = Fintype.card W := by
          rw [Fintype.card_subtype_compl]
          have h1 : Fintype.card {w : W // w = v} = 1 := Fintype.card_unique
          have hpos : 0 < Fintype.card W := Fintype.card_pos
          omega
        have hIH := ih (Fintype.card W') (by omega) W' rfl H' hH'_planar hH'_bip
        -- Every edge of H is either in H' or incident to v (at most H.degree v ≤ 1 of those).
        have hsplit : H.edgeFinset.card ≤ H'.edgeFinset.card + H.degree v := by
          have h1 : (H.edgeFinset.filter fun e => v ∉ e).card ≤ H'.edgeFinset.card := by
            have hsub : (H.edgeFinset.filter fun e => v ∉ e) ⊆
                H'.edgeFinset.image (Sym2.map Subtype.val) := by
              intro e he
              have heH := (Finset.mem_filter.mp he).1
              have hve := (Finset.mem_filter.mp he).2
              rcases e with ⟨a, b⟩
              have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp heH
              have ha : a ≠ v := fun h => hve (h ▸ Sym2.mem_mk_left a b)
              have hb : b ≠ v := fun h => hve (h ▸ Sym2.mem_mk_right a b)
              exact Finset.mem_image.mpr
                ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩
            exact (Finset.card_le_card hsub).trans Finset.card_image_le
          have h2 : (H.edgeFinset.filter fun e => ¬ v ∉ e).card ≤ H.degree v := by
            rw [SimpleGraph.degree]
            have hsub : (H.edgeFinset.filter fun e => ¬ v ∉ e) ⊆
                (H.neighborFinset v).image (fun u => s(v, u)) := by
              intro e he
              have heH := (Finset.mem_filter.mp he).1
              have hve : v ∈ e := not_not.mp (Finset.mem_filter.mp he).2
              obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
              exact Finset.mem_image.mpr
                ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr (SimpleGraph.mem_edgeFinset.mp heH),
                  rfl⟩
            exact (Finset.card_le_card hsub).trans Finset.card_image_le
          have htot : (H.edgeFinset.filter fun e => v ∉ e).card +
              (H.edgeFinset.filter fun e => ¬ v ∉ e).card = H.edgeFinset.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext e
              simp only [Finset.mem_union, Finset.mem_filter]
              tauto
            · rw [Finset.disjoint_left]
              intro e h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          omega
        omega
      · push Not at hlow
        obtain ⟨D⟩ := drawing_of_planar hH
        have heuler := euler_formula_straightLine D
        have hiso0 : (Finset.univ.filter fun v : W => H.degree v = 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _; have := hlow v; omega
        -- Every orbit of facePerm D has cardinality ≥ 4!
        have horb_ge4 : ∀ q : Quotient (permSetoid (facePerm D)),
            4 ≤ (Finset.univ.filter fun d : H.Dart =>
              Quotient.mk (permSetoid (facePerm D)) d = q).card := by
          intro q
          obtain ⟨d, rfl⟩ := Quotient.exists_rep q
          let d1 := facePerm D d
          let d2 := facePerm D d1
          let d3 := facePerm D d2
          have hsub : ({d, d1, d2, d3} : Finset H.Dart) ⊆
              Finset.univ.filter fun x : H.Dart =>
                Quotient.mk (permSetoid (facePerm D)) x =
                  Quotient.mk (permSetoid (facePerm D)) d := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with rfl | rfl | rfl | rfl
            · rfl
            · exact Quotient.sound ((permSetoid _).symm (permRel_apply_self _ d))
            · exact Quotient.sound ((permSetoid _).symm
                ((permSetoid _).trans (permRel_apply_self _ d) (permRel_apply_self _ d1)))
            · exact Quotient.sound ((permSetoid _).symm
                ((permSetoid _).trans ((permSetoid _).trans (permRel_apply_self _ d)
                  (permRel_apply_self _ d1)) (permRel_apply_self _ d2)))
          -- d, d1, d2, d3 are pairwise distinct:
          -- d ≠ d1 (since d1.fst = d.snd ≠ d.fst)
          -- d ≠ d2 (since d2 = d ⇒ cwNext D d.snd d.fst = d.fst ⇒ deg d.snd = 1, absurd)
          -- d ≠ d3 (since d3 = d ⇒ d.fst - d.snd - d1.snd - d.fst is a triangle, absurd)
          have hne_step : ∀ x : H.Dart, x ≠ facePerm D x := fun x h =>
            x.adj.ne (congrArg (fun z : H.Dart => z.fst) h)
          have hne_2 : ∀ x : H.Dart, x ≠ facePerm D (facePerm D x) := by
            intro x h
            have hfst : x.fst = (facePerm D x).snd := congrArg (fun z : H.Dart => z.fst) h
            have hall := (cwNext_eq_self_iff D x.adj.symm).mp hfst.symm
            have hdeg1 : H.degree x.snd ≤ 1 := by
              rw [SimpleGraph.degree]
              have hsub1 : H.neighborFinset x.snd ⊆ {x.fst} := fun u hu =>
                Finset.mem_singleton.mpr (hall u ((SimpleGraph.mem_neighborFinset H _ _).mp hu))
              exact (Finset.card_le_card hsub1).trans (by simp)
            have := hlow x.snd; omega
          have hne_3 : ∀ x : H.Dart, x ≠ facePerm D (facePerm D (facePerm D x)) := by
            intro x h
            obtain ⟨col⟩ := hHB
            have hfst : x.fst = (facePerm D (facePerm D x)).snd :=
              congrArg (fun z : H.Dart => z.fst) h
            have h1 : col x.fst ≠ col x.snd := col.valid x.adj
            have h2 : col x.snd ≠ col (facePerm D x).snd := col.valid (facePerm D x).adj
            have h3 : col (facePerm D x).snd ≠ col x.fst := by
              rw [hfst]; exact col.valid (facePerm D (facePerm D x)).adj
            have : ∀ a b c : Fin 2, a ≠ b → b ≠ c → c ≠ a → False := by decide
            exact this (col x.fst) (col x.snd) (col (facePerm D x).snd) h1 h2 h3
          have hcard4 : ({d, d1, d2, d3} : Finset H.Dart).card = 4 := by
            have h01 : d ≠ d1 := hne_step d
            have h02 : d ≠ d2 := hne_2 d
            have h03 : d ≠ d3 := hne_3 d
            have h12 : d1 ≠ d2 := hne_step d1
            have h13 : d1 ≠ d3 := hne_2 d1
            have h23 : d2 ≠ d3 := hne_step d2
            simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
          exact hcard4 ▸ Finset.card_le_card hsub
        have hsum_darts : 4 * orbitCount (facePerm D) ≤ Fintype.card H.Dart := by
          have hpart : ∑ q : Quotient (permSetoid (facePerm D)),
              (Finset.univ.filter fun d : H.Dart =>
                Quotient.mk (permSetoid (facePerm D)) d = q).card = Fintype.card H.Dart := by
            rw [← Finset.card_biUnion]
            · have : Finset.univ.biUnion (fun q : Quotient (permSetoid (facePerm D)) =>
                  Finset.univ.filter fun d : H.Dart =>
                    Quotient.mk (permSetoid (facePerm D)) d = q) = Finset.univ := by
                ext d; simp
              rw [this, Finset.card_univ]
            · intro q1 _ q2 _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro d hd1 hd2
              exact hne ((Finset.mem_filter.mp hd1).2.symm.trans (Finset.mem_filter.mp hd2).2)
          calc 4 * orbitCount (facePerm D)
              = ∑ _q : Quotient (permSetoid (facePerm D)), 4 := by
                simp [orbitCount, mul_comm]
            _ ≤ ∑ q : Quotient (permSetoid (facePerm D)),
                  (Finset.univ.filter fun d : H.Dart =>
                    Quotient.mk (permSetoid (facePerm D)) d = q).card :=
                Finset.sum_le_sum fun q _ => horb_ge4 q
            _ = Fintype.card H.Dart := hpart
        have hdart_eq : Fintype.card H.Dart = 2 * H.edgeFinset.card := by
          rw [← H.sum_degrees_eq_twice_card_edges]
          let eD : H.Dart ≃ Σ v : W, H.neighborFinset v :=
            { toFun := fun d => ⟨d.fst, ⟨d.snd, (SimpleGraph.mem_neighborFinset H _ _).mpr d.adj⟩⟩
              invFun := fun p => ⟨(p.1, p.2.1), (SimpleGraph.mem_neighborFinset H _ _).mp p.2.2⟩
              left_inv := fun d => SimpleGraph.Dart.ext _ _ rfl
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr eD, Fintype.card_sigma]
          refine Finset.sum_congr rfl fun v _ => Fintype.card_coe _
        omega

end PlanarEuler

section HallOrientation

/-- Every finite straight-line planar bipartite graph admits an orientation with every out-degree
at most 2 (by `planar_bipartite_edge_bound` + Hall's Marriage Theorem). -/
private lemma exists_orientation_outdeg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hP : G.IsPlanar) (hB : G.IsBipartite) :
    ∃ dir : Sym2 V → V,
      (∀ e ∈ G.edgeFinset, dir e ∈ e) ∧
      (∀ v : V, (G.edgeFinset.filter fun e => dir e = v).card ≤ 2) := by
  classical
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let t : E → Finset (V × Fin 2) := fun e =>
    (Finset.univ.filter fun v : V => v ∈ e.1) ×ˢ Finset.univ
  have hhall : ∀ s : Finset E, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset V := Finset.univ.filter fun v : V => ∃ e ∈ s, v ∈ e.1
    have hbiU : s.biUnion t = S ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨v, i⟩
      simp [t, S]
    rw [hbiU, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    let H : SimpleGraph S := G.comap (Function.Embedding.subtype _)
    have hHP : H.IsPlanar :=
      planar_of_injective_hom hP ⟨Subtype.val, fun h => h⟩ Subtype.val_injective
    have hHB : H.IsBipartite := by
      obtain ⟨c⟩ := hB
      exact ⟨SimpleGraph.Coloring.mk (fun w => c w.1) fun h => c.valid h⟩
    have hbound := planar_bipartite_edge_bound H hHP hHB
    have hs_le : s.card ≤ H.edgeFinset.card := by
      have hsub : s.image Subtype.val ⊆ H.edgeFinset.image (Sym2.map Subtype.val) := by
        intro e he
        obtain ⟨⟨e', he'G⟩, he's, rfl⟩ := Finset.mem_image.mp he
        rcases e' with ⟨u, v⟩
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he'G
        have huS : u ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨s(u, v), he'G⟩, he's, Sym2.mem_mk_left u v⟩
        have hvS : v ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨s(u, v), he'G⟩, he's, Sym2.mem_mk_right u v⟩
        exact Finset.mem_image.mpr
          ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), SimpleGraph.mem_edgeFinset.mpr huv, rfl⟩
      calc s.card = (s.image Subtype.val).card :=
            (Finset.card_image_of_injective s Subtype.val_injective).symm
        _ ≤ (H.edgeFinset.image (Sym2.map Subtype.val)).card := Finset.card_le_card hsub
        _ ≤ H.edgeFinset.card := Finset.card_image_le
    calc s.card ≤ H.edgeFinset.card := hs_le
      _ ≤ 2 * Fintype.card S := hbound
      _ = S.card * 2 := by rw [Fintype.card_coe, mul_comm]
  cases isEmpty_or_nonempty V with
  | inl hemp =>
    refine ⟨fun e => Sym2.lift ⟨fun u _ => u, fun u _ => isEmptyElim u⟩ e, ?_, ?_⟩
    · intro e he; rcases e with ⟨u, _⟩; exact isEmptyElim u
    · intro v; exact isEmptyElim v
  | inr hne =>
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    refine ⟨fun e => if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).1 else Classical.arbitrary V, ?_, ?_⟩
    · intro e he
      simp only [he, ↓reduceDIte]
      have hmem := hf_mem ⟨e, he⟩
      simp only [t, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.1
    · intro v
      have hle : (G.edgeFinset.filter fun e =>
          (if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).1 else Classical.arbitrary V) = v).card ≤
          (Finset.univ : Finset (Fin 2)).card := by
        refine Finset.card_le_card_of_injOn
          (fun e => if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).2 else 0)
          (fun _ _ => Finset.mem_univ _) ?_
        intro e1 he1 e2 he2 heq
        have h1G := (Finset.mem_filter.mp he1).1
        have h2G := (Finset.mem_filter.mp he2).1
        have h1v := (Finset.mem_filter.mp he1).2
        have h2v := (Finset.mem_filter.mp he2).2
        simp only [h1G, h2G, ↓reduceDIte] at h1v h2v heq
        have hf_eq : f ⟨e1, h1G⟩ = f ⟨e2, h2G⟩ := Prod.ext (h1v.trans h2v.symm) heq
        exact congrArg Subtype.val (hf_inj hf_eq)
      simpa using hle

end HallOrientation

section AlonTarsiBipartite

open MvPolynomial

/-- **Alon–Tarsi Theorem for bipartite graphs**: if a finite bipartite graph `G` admits an
orientation `dir` with every out-degree ≤ 2, then `G` is 3-list-colorable! -/
private lemma alon_tarsi_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hB : G.IsBipartite)
    (dir : Sym2 V → V) (hdir_mem : ∀ e ∈ G.edgeFinset, dir e ∈ e)
    (hdir_deg : ∀ v : V, (G.edgeFinset.filter fun e => dir e = v).card ≤ 2) :
    G.IsListColorable 3 := by
  classical
  -- For each edge e ∈ G.edgeFinset, let src e = dir e and dst e = the other endpoint of e.
  have hdst_ex : ∀ e ∈ G.edgeFinset, ∃ w : V, e = s(dir e, w) ∧ G.Adj (dir e) w := by
    intro e he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (hdir_mem e he)
    exact ⟨w, hw, SimpleGraph.mem_edgeFinset.mp (hw ▸ he)⟩
  let dst : Sym2 V → V := fun e =>
    if h : e ∈ G.edgeFinset then Classical.choose (hdst_ex e h) else dir e
  have hsrc_dst : ∀ e ∈ G.edgeFinset, e = s(dir e, dst e) ∧ G.Adj (dir e) (dst e) := by
    intro e he
    simp only [dst, he, ↓reduceDIte]
    exact Classical.choose_spec (hdst_ex e he)
  -- Graph polynomial P = ∏_{e ∈ G.edgeFinset} (X (dir e) - X (dst e)) in MvPolynomial V ℚ.
  let P : MvPolynomial V ℚ := ∏ e ∈ G.edgeFinset, (X (dir e) - X (dst e))
  let outdeg : V → ℕ := fun v => (G.edgeFinset.filter fun e => dir e = v).card
  -- Compute the expansion of P over subsets H ⊆ G.edgeFinset.
  have hP_expand : P = ∑ H ∈ G.edgeFinset.powerset,
      ((-1 : ℚ) ^ H.card • monomial (Finsupp.equivFunOnFinite.symm
        (fun v => ((G.edgeFinset \ H).filter fun e => dir e = v).card +
                  (H.filter fun e => dst e = v).card)) (1 : ℚ)) := by
    -- Write X (dir e) - X (dst e) = (-X (dst e)) + X (dir e) and expand via Finset.prod_add.
    have hsub : ∀ e ∈ G.edgeFinset,
        (X (dir e) - X (dst e) : MvPolynomial V ℚ) =
        (-X (dst e)) + X (dir e) := fun _ _ => by ring
    rw [show P = ∏ e ∈ G.edgeFinset, ((-X (dst e)) + X (dir e)) from
      Finset.prod_congr rfl hsub]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hHsub : H ⊆ G.edgeFinset := Finset.mem_powerset.mp hH
    -- ∏ e ∈ H, (-X (dst e)) = (-1)^H.card * ∏ e ∈ H, X (dst e)
    have hneg : (∏ e ∈ H, (-X (dst e) : MvPolynomial V ℚ)) =
        (-1 : ℚ) ^ H.card • ∏ e ∈ H, X (dst e) := by
      have : ∀ e ∈ H, (-X (dst e) : MvPolynomial V ℚ) = (-1 : ℚ) • X (dst e) := fun _ _ => by
        simp
      rw [Finset.prod_congr rfl this, Finset.prod_smul, Finset.prod_const]
    have hprod_X : ∀ (S : Finset (Sym2 V)) (g : Sym2 V → V),
        (∏ e ∈ S, (X (g e) : MvPolynomial V ℚ)) =
        monomial (Finsupp.equivFunOnFinite.symm fun v => (S.filter fun e => g e = v).card) 1 := by
      intro S g
      induction S using Finset.induction_on with
      | empty =>
        have : (Finsupp.equivFunOnFinite.symm (fun _ : V => (0 : ℕ))) = 0 := by
          ext v; simp
        simp [this]
      | @insert e S he ih =>
        rw [Finset.prod_insert he, ih, X, monomial_mul_monomial, one_mul]
        apply congrArg (fun m => monomial m (1 : ℚ))
        ext v
        simp only [Finsupp.add_apply, Finsupp.single_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        by_cases hv : g e = v
        · subst hv
          simp only [↓reduceIte, Finset.filter_insert,
            Finset.card_insert_of_notMem (fun h => he (Finset.mem_filter.mp h).1), add_comm]
        · simp only [hv, ↓reduceIte, Finset.filter_insert, zero_add]
    rw [hneg, smul_mul_assoc, hprod_X H dst, hprod_X (G.edgeFinset \ H) dir,
      monomial_mul_monomial, one_mul]
    congr 1
    apply congrArg (fun m => monomial m (1 : ℚ))
    ext v
    simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, add_comm]
  -- Total degree of P is ≤ ∑ v, outdeg v = G.edgeFinset.card.
  have hsum_outdeg : ∑ v : V, outdeg v = G.edgeFinset.card := by
    have : ∀ e ∈ G.edgeFinset, 1 = ∑ v : V, if dir e = v then 1 else 0 := fun e _ => by simp
    calc ∑ v : V, outdeg v
        = ∑ v : V, ∑ e ∈ G.edgeFinset, if dir e = v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by dsimp only [outdeg]; rw [Finset.card_filter]
      _ = ∑ e ∈ G.edgeFinset, ∑ v : V, if dir e = v then 1 else 0 := Finset.sum_comm
      _ = ∑ _e ∈ G.edgeFinset, 1 := Finset.sum_congr rfl fun e he => (this e he).symm
      _ = G.edgeFinset.card := by simp
  have hP_deg_le : P.totalDegree ≤ ∑ v : V, outdeg v := by
    rw [hsum_outdeg]
    have hdeg_prod : ∀ S : Finset (Sym2 V),
        (∏ e ∈ S, (X (dir e) - X (dst e) : MvPolynomial V ℚ)).totalDegree ≤ S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert e S he ih =>
        rw [Finset.prod_insert he, Finset.card_insert_of_notMem he]
        have h1 : (X (dir e) - X (dst e) : MvPolynomial V ℚ).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le
            (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_X]))
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    exact hdeg_prod G.edgeFinset
  -- Coefficient of ∏ v, X v ^ outdeg v in P is ≥ 1 (hence ≠ 0)!
  have hcoeff_ne : P.coeff (Finsupp.equivFunOnFinite.symm outdeg) ≠ 0 := by
    rw [hP_expand, coeff_sum]
    -- Every H ∈ G.edgeFinset.powerset with matching exponent is Eulerian (indeg_H = outdeg_H),
    -- hence has EVEN cardinality (since G is bipartite!), so (-1)^H.card = +1!
    have hterm_nonneg : ∀ H ∈ G.edgeFinset.powerset,
        0 ≤ (((-1 : ℚ) ^ H.card • monomial (Finsupp.equivFunOnFinite.symm
          (fun v => ((G.edgeFinset \ H).filter fun e => dir e = v).card +
                    (H.filter fun e => dst e = v).card)) (1 : ℚ)).coeff
          (Finsupp.equivFunOnFinite.symm outdeg)) := by
      intro H hH
      rw [coeff_smul, coeff_monomial]
      split_ifs with heq
      · have hHsub : H ⊆ G.edgeFinset := Finset.mem_powerset.mp hH
        have heuler : ∀ v : V,
            (H.filter fun e => dst e = v).card = (H.filter fun e => dir e = v).card := by
          intro v
          have hv := congrArg (fun f : V →₀ ℕ => f v) heq
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hv
          have hpart : ((G.edgeFinset \ H).filter fun e => dir e = v).card +
              (H.filter fun e => dir e = v).card = outdeg v := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext e
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              by_cases h : e ∈ H <;> simp [h, fun he => hHsub he]
            · rw [Finset.disjoint_left]
              intro e h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
          omega
        -- Since G is bipartite (c : G.Coloring (Fin 2)), every edge in H connects c=0 and c=1,
        -- so H.card = ∑_{c v = 0} (out_H v + in_H v) = 2 * ∑_{c v = 0} out_H v is EVEN!
        obtain ⟨c⟩ := hB
        have hsum_out0 : (H.filter fun e => c (dir e) = 0).card =
            ∑ v ∈ Finset.univ.filter (fun v : V => c v = 0),
              (H.filter fun e => dir e = v).card := by
          rw [Finset.card_filter]
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h0 : c (dir e) = 0
          · simp [h0]
          · simp [h0]
        have hsum_in0 : (H.filter fun e => c (dst e) = 0).card =
            ∑ v ∈ Finset.univ.filter (fun v : V => c v = 0),
              (H.filter fun e => dst e = v).card := by
          rw [Finset.card_filter]
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h0 : c (dst e) = 0
          · simp [h0]
          · simp [h0]
        have hdisj : Disjoint (H.filter fun e => c (dir e) = 0)
            (H.filter fun e => c (dst e) = 0) := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          have hadj := (hsrc_dst e (hHsub (Finset.mem_filter.mp h1).1)).2
          exact c.valid hadj ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        have hunion : (H.filter fun e => c (dir e) = 0) ∪
            (H.filter fun e => c (dst e) = 0) = H := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro heH
            have hadj := (hsrc_dst e (hHsub heH)).2
            have hne := c.valid hadj
            have h01 : c (dir e) = 0 ∨ c (dst e) = 0 := by
              have : ∀ a b : Fin 2, a ≠ b → a = 0 ∨ b = 0 := by decide
              exact this _ _ hne
            rcases h01 with h | h
            · exact Or.inl ⟨heH, h⟩
            · exact Or.inr ⟨heH, h⟩
        have heven : Even H.card := by
          have hcard : H.card = (H.filter fun e => c (dir e) = 0).card +
              (H.filter fun e => c (dst e) = 0).card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          rw [hcard, hsum_out0, hsum_in0,
            Finset.sum_congr rfl fun v _ => heuler v]
          exact ⟨_, rfl⟩
        rw [smul_eq_mul, mul_one, Even.neg_one_pow heven]
        norm_num
      · simp
    have h0_mem : (∅ : Finset (Sym2 V)) ∈ G.edgeFinset.powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    have h0_eq : (((-1 : ℚ) ^ (∅ : Finset (Sym2 V)).card • monomial (Finsupp.equivFunOnFinite.symm
        (fun v => ((G.edgeFinset \ ∅).filter fun e => dir e = v).card +
                  ((∅ : Finset (Sym2 V)).filter fun e => dst e = v).card)) (1 : ℚ)).coeff
        (Finsupp.equivFunOnFinite.symm outdeg)) = 1 := by
      have harg : (Finsupp.equivFunOnFinite.symm
          (fun v => ((G.edgeFinset \ ∅).filter fun e => dir e = v).card +
                    ((∅ : Finset (Sym2 V)).filter fun e => dst e = v).card)) =
          Finsupp.equivFunOnFinite.symm outdeg := by
        ext v; simp [outdeg]
      rw [harg, coeff_smul, coeff_monomial, ite_eq_left rfl]
      simp
    have hpos : (0 : ℚ) < ∑ H ∈ G.edgeFinset.powerset,
        ((-1 : ℚ) ^ H.card • monomial (Finsupp.equivFunOnFinite.symm
          (fun v => ((G.edgeFinset \ H).filter fun e => dir e = v).card +
                    (H.filter fun e => dst e = v).card)) (1 : ℚ)).coeff
        (Finsupp.equivFunOnFinite.symm outdeg) := by
      rw [← Finset.add_sum_erase _ _ h0_mem, h0_eq]
      have hrest : 0 ≤ ∑ H ∈ G.edgeFinset.powerset.erase ∅,
          ((-1 : ℚ) ^ H.card • monomial (Finsupp.equivFunOnFinite.symm
            (fun v => ((G.edgeFinset \ H).filter fun e => dir e = v).card +
                      (H.filter fun e => dst e = v).card)) (1 : ℚ)).coeff
          (Finsupp.equivFunOnFinite.symm outdeg) :=
        Finset.sum_nonneg fun H hH => hterm_nonneg H (Finset.mem_of_mem_erase hH)
      linarith
    exact ne_of_gt hpos
  -- Therefore P.totalDegree = ∑ v, outdeg v!
  have hP_deg : P.totalDegree = ∑ v : V, outdeg v := by
    apply le_antisymm hP_deg_le
    have hmem : Finsupp.equivFunOnFinite.symm outdeg ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr hcoeff_ne
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [Finsupp.sum_fintype] using hle
  -- Now prove G.IsListColorable 3 using CombinatorialNullstellensatz.exists_eval_ne_zero!
  intro C _ lists hlists
  -- Embed the finite union of all color lists into ℚ via an injection into ℕ → ℚ.
  let U : Finset C := Finset.univ.biUnion lists
  let eU : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let toQ : C → ℚ := fun c => if h : c ∈ U then ((eU ⟨c, h⟩ : Fin U.card) : ℚ) else 0
  have htoQ_inj : Set.InjOn toQ (↑U : Set C) := by
    intro c1 hc1 c2 hc2 heq
    have h1 : c1 ∈ U := hc1
    have h2 : c2 ∈ U := hc2
    simp only [toQ, h1, h2, ↓reduceDIte, Nat.cast_inj] at heq
    exact congrArg Subtype.val (eU.injective (Fin.ext heq))
  let S : V → Finset ℚ := fun v => (lists v).image toQ
  have hS_card : ∀ v : V, outdeg v < (S v).card := by
    intro v
    have hsub : (lists v : Set C) ⊆ (U : Set C) := fun c hc =>
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hc⟩
    have hcard : (S v).card = (lists v).card :=
      Finset.card_image_of_injOn (htoQ_inj.mono hsub)
    have h1 := hdir_deg v
    have h2 := hlists v
    change outdeg v < (S v).card
    dsimp only [outdeg]
    omega
  obtain ⟨s, hs_mem, hs_ne⟩ :=
    MathlibExt.Combinatorics.Additive.CombinatorialNullstellensatz.exists_eval_ne_zero
      P outdeg hP_deg hcoeff_ne S hS_card
  have hex_c : ∀ v : V, ∃ c ∈ lists v, toQ c = s v := fun v =>
    Finset.mem_image.mp (hs_mem v)
  let colFun : V → C := fun v => Classical.choose (hex_c v)
  have hcol_mem : ∀ v, colFun v ∈ lists v := fun v => (Classical.choose_spec (hex_c v)).1
  have hcol_Q : ∀ v, toQ (colFun v) = s v := fun v => (Classical.choose_spec (hex_c v)).2
  refine ⟨SimpleGraph.Coloring.mk colFun ?_, hcol_mem⟩
  intro u v huv hcol_eq
  have he : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
  have hsd := (hsrc_dst s(u, v) he).1
  have hs_eq : s (dir s(u, v)) = s (dst s(u, v)) := by
    rcases Sym2.eq_iff.mp hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, ← hcol_Q u, ← hcol_Q v, hcol_eq]
    · rw [← h1, ← h2, ← hcol_Q u, ← hcol_Q v, hcol_eq]
  have hzero : eval s P = 0 := by
    simp only [P, map_prod, map_sub, eval_X]
    exact Finset.prod_eq_zero he (sub_eq_zero.mpr hs_eq)
  exact hs_ne hzero

end AlonTarsiBipartite

/-- **Planar bipartite graphs are 3-choosable.** Every bipartite simple graph on a finite vertex
type that is planar (`SimpleGraph.IsPlanar`: it has an injective straight-line drawing in the
plane in which two different edges meet only in common endpoints) is $3$-list-colourable
(`SimpleGraph.IsListColorable 3`): for every type of colours and every assignment of a finite list
of at least $3$ colours to each vertex, there is a proper colouring with each vertex coloured
from its list. This is `planarBipartiteThreeChoosable`, Erdős Problem 630.

Source: T. F. Bloom, Erdős Problems, Problem 630, https://www.erdosproblems.com/630 (status
PROVED (LEAN)); proved by N. Alon and M. Tarsi, Colorings and orientations of graphs,
Combinatorica (1992), 125–134. -/
public theorem planarBipartiteThreeChoosable_holds : planarBipartiteThreeChoosable := by
  intro V _ G hP hB
  classical
  obtain ⟨dir, hdir_mem, hdir_deg⟩ := exists_orientation_outdeg_le_two G hP hB
  exact alon_tarsi_bipartite G hB dir hdir_mem hdir_deg

end MathlibExt.GraphTheory.PlanarBipartiteChoosabilityErdosProblem630Wanted




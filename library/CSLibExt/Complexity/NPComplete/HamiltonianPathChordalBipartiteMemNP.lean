/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathChordalBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.VerifierHelpers
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# HAMILTONIAN PATH on chordal bipartite graphs belongs to NP

A finite bipartite graph has no induced cycle of length at least `6` if and only if its two color
classes can be linearly ordered so that its biadjacency matrix avoids the `2 × 2` pattern
`((1, 1), (1, 0))` (a `Γ`-free ordering). Existence of such orderings follows from maximizing a
dyadic weight over row and column permutations (a doubly lexical ordering), where any `Γ` submatrix
extends monotonically into an induced even cycle of length at least `6`. Conversely, any induced
cycle of length at least `6` forces a `Γ` at the minimum-rank vertex in the first color class. This
characterization and its polynomial-time verifier are derived here. The characterization is due to
A. Lubiw, *Doubly lexical orderings of matrices*, SIAM J. Comput. 16(5) (1987), 854-879, and A. J.
Hoffman, A. W. J. Kolen and M. Sakarovitch, *Totally-balanced and greedy matrices*, SIAM J.
Algebraic Discrete Methods 6(4) (1985), 721-730 (not read; unverified); the proof here is derived
independently.

A certificate `(C, P, O)` for an instance `(n, E)` provides:
- `C`, a sparse `2`-coloring certificate checked by `GraphColoring.Verification.gcCheck`, which
  verifies that `E` is a simple edge list on `Fin n`;
- `P`, a Hamiltonian path of length `n` on `Fin n`;
- `O`, a vertex table listing `(v, rank, color)` for `v = 0, …, n - 1` in strictly increasing order
  of `v`, certifying a proper `2`-coloring and a `Γ`-free linear ordering of each color class.

For every feasible instance, either `n = 1` or every vertex is an endpoint of an edge on the
Hamiltonian path, so `n ≤ 2 |E| + 1` and the certificate has size quadratic in the input length.
Every comparison operates on decoded natural numbers, so noncanonical encodings are handled
uniformly. The framed-list splicing and key-range check come from
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRange`, and the pair-verifier lifting is
`isPolyTime_decodeVerify` from `CSLibExt.Complexity.NPComplete.VerifierHelpers`.

Source:
H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996),
291-298, doi:10.1016/0012-365X(95)00057-4 (not read; unverified), for the problem and its
NP-hardness; M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (not read; unverified), the
parent problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance Graph
  HamiltonianPathUndirectedFeasible)
open GraphColoring.Verification (ok gcCheck isPolyTime_gcCheck witness_length_le)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameRange StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### `Γ`-free characterization of chordal bipartite graphs -/

section GammaFree

private def rowWeight {p q : ℕ} (M : Fin p → Fin q → Bool) (i : Fin p) : ℕ :=
  ∑ j : Fin q, if M i j then 2 ^ j.val else 0

private def colWeight {p q : ℕ} (M : Fin p → Fin q → Bool) (j : Fin q) : ℕ :=
  ∑ i : Fin p, if M i j then 2 ^ i.val else 0

private def matrixScore {p q : ℕ} (M : Fin p → Fin q → Bool) : ℕ :=
  ∑ i : Fin p, ∑ j : Fin q, if M i j then 2 ^ (i.val + j.val) else 0

private theorem matrixScore_eq_rows {p q : ℕ} (M : Fin p → Fin q → Bool) :
    matrixScore M = ∑ i : Fin p, 2 ^ i.val * rowWeight M i := by
  unfold matrixScore rowWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases M i j <;> simp [pow_add]

private theorem matrixScore_eq_cols {p q : ℕ} (M : Fin p → Fin q → Bool) :
    matrixScore M = ∑ j : Fin q, 2 ^ j.val * colWeight M j := by
  unfold matrixScore colWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases M i j <;> simp [pow_add, mul_comm]

private theorem sum_pow_two_lt_of_lt {q : ℕ} (j₀ : Fin q) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin q => j < j₀), 2 ^ j.val < 2 ^ j₀.val := by
  have h : ∑ j ∈ Finset.univ.filter (fun j : Fin q => j < j₀), 2 ^ j.val =
      ∑ k ∈ (Finset.univ.filter (fun j : Fin q => j < j₀)).image Fin.val, 2 ^ k :=
    (Finset.sum_image (fun _ _ _ _ heq => Fin.ext heq)).symm
  rw [h]
  refine Nat.geomSum_lt (by decide) fun k hk => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
  exact (Finset.mem_filter.mp hj).2

private theorem rowWeight_le_imp_max_diff {p q : ℕ} (M : Fin p → Fin q → Bool)
    {i₁ i₂ : Fin p} (hle : rowWeight M i₁ ≤ rowWeight M i₂)
    {j₀ : Fin q} (h1 : M i₁ j₀ = true) (h2 : M i₂ j₀ = false) :
    ∃ j' : Fin q, j₀ < j' ∧ M i₁ j' = false ∧ M i₂ j' = true ∧
      ∀ j : Fin q, j' < j → M i₁ j = M i₂ j := by
  let D := Finset.univ.filter (fun j : Fin q => M i₁ j ≠ M i₂ j)
  have hne : D.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩⟩
  let j' := D.max' hne
  have hj'D : j' ∈ D := Finset.max'_mem D hne
  have hdiff : M i₁ j' ≠ M i₂ j' := (Finset.mem_filter.mp hj'D).2
  have htail : ∀ j : Fin q, j' < j → M i₁ j = M i₂ j := by
    intro j hj
    by_contra hne'
    have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    exact not_le_of_gt hj (Finset.le_max' D j hjD)
  have hge : j₀ ≤ j' :=
    Finset.le_max' D j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩)
  have hvals : M i₁ j' = false ∧ M i₂ j' = true := by
    cases hb1 : M i₁ j' <;> cases hb2 : M i₂ j'
    · exact (hdiff (by simp [hb1, hb2])).elim
    · exact ⟨rfl, rfl⟩
    · exfalso
      let Lo := Finset.univ.filter (fun j : Fin q => j < j')
      let Hi := Finset.univ.filter (fun j : Fin q => j' < j)
      have splitSum (f : Fin q → ℕ) :
          ∑ j : Fin q, f j = (∑ j ∈ Lo, f j) + f j' + ∑ j ∈ Hi, f j := by
        have hpart : (Finset.univ : Finset (Fin q)) = Lo ∪ ({j'} ∪ Hi) := by
          ext j
          simp only [Lo, Hi, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton, true_and, true_iff]
          rcases lt_trichotomy j j' with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hd1 : Disjoint Lo ({j'} ∪ Hi) := by
          rw [Finset.disjoint_left]
          intro j hj h'
          have hlt := (Finset.mem_filter.mp hj).2
          rcases Finset.mem_union.mp h' with h' | h'
          · rw [Finset.mem_singleton.mp h'] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (Finset.mem_filter.mp h').2
        have hd2 : Disjoint ({j'} : Finset (Fin q)) Hi := by
          rw [Finset.disjoint_singleton_left]
          intro h'
          exact lt_irrefl _ (Finset.mem_filter.mp h').2
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
      have hhi : ∑ j ∈ Hi, (if M i₁ j then 2 ^ j.val else 0) =
          ∑ j ∈ Hi, (if M i₂ j then 2 ^ j.val else 0) :=
        Finset.sum_congr rfl fun j hj => by rw [htail j (Finset.mem_filter.mp hj).2]
      have hlo : ∑ j ∈ Lo, (if M i₂ j then 2 ^ j.val else 0) < 2 ^ j'.val := by
        calc ∑ j ∈ Lo, (if M i₂ j then 2 ^ j.val else 0)
            ≤ ∑ j ∈ Lo, 2 ^ j.val :=
              Finset.sum_le_sum fun j _ => by cases M i₂ j <;> simp
          _ < 2 ^ j'.val := sum_pow_two_lt_of_lt j'
      unfold rowWeight at hle
      rw [splitSum, splitSum, hb1, hb2, hhi] at hle
      simp only [↓reduceIte, Bool.false_eq_true] at hle
      omega
    · exact (hdiff (by simp [hb1, hb2])).elim
  have hlt : j₀ < j' := lt_of_le_of_ne hge fun heq => by
    rw [← heq, h1] at hvals
    exact Bool.noConfusion hvals.1
  exact ⟨j', hlt, hvals.1, hvals.2, htail⟩

private theorem exists_doubly_lexical {p q : ℕ} (M : Fin p → Fin q → Bool) :
    ∃ (π : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)),
      let M' := fun i j => M (π i) (σ j)
      (∀ i₁ i₂ : Fin p, i₁ < i₂ → rowWeight M' i₁ ≤ rowWeight M' i₂) ∧
      (∀ j₁ j₂ : Fin q, j₁ < j₂ → colWeight M' j₁ ≤ colWeight M' j₂) := by
  let score : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) → ℕ :=
    fun ps => matrixScore (fun i j => M (ps.1 i) (ps.2 j))
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))).Nonempty :=
    ⟨(1, 1), Finset.mem_univ _⟩
  obtain ⟨⟨π, σ⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ score hne
  refine ⟨π, σ, ?_, ?_⟩
  · intro i₁ i₂ hlt
    by_contra hgt
    push Not at hgt
    let π' := π * Equiv.swap i₁ i₂
    have hle := hmax (π', σ) (Finset.mem_univ _)
    dsimp only [score] at hle
    rw [matrixScore_eq_rows, matrixScore_eq_rows] at hle
    have hw (i : Fin p) : rowWeight (fun a b => M (π' a) (σ b)) i =
        rowWeight (fun a b => M (π a) (σ b)) (Equiv.swap i₁ i₂ i) := rfl
    simp_rw [hw] at hle
    let f (i : Fin p) := rowWeight (fun a b => M (π a) (σ b)) i
    have hrest : ∑ i ∈ Finset.univ.erase i₁ |>.erase i₂, 2 ^ i.val * f (Equiv.swap i₁ i₂ i) =
        ∑ i ∈ Finset.univ.erase i₁ |>.erase i₂, 2 ^ i.val * f i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hi2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩
    have split (g : Fin p → ℕ) :
        ∑ i : Fin p, g i = g i₂ + (g i₁ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, g i) := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₁),
        ← Finset.add_sum_erase (Finset.univ.erase i₁) g hi2, add_left_comm]
    rw [split (fun i => 2 ^ i.val * f (Equiv.swap i₁ i₂ i)),
      split (fun i => 2 ^ i.val * f i), hrest, Equiv.swap_apply_left, Equiv.swap_apply_right] at hle
    have hpow : 2 ^ i₁.val < 2 ^ i₂.val := Nat.pow_lt_pow_right (by decide) hlt
    have hstrict : 2 ^ i₁.val * f i₁ + 2 ^ i₂.val * f i₂ <
        2 ^ i₁.val * f i₂ + 2 ^ i₂.val * f i₁ := by
      nlinarith
    omega
  · intro j₁ j₂ hlt
    by_contra hgt
    push Not at hgt
    let σ' := σ * Equiv.swap j₁ j₂
    have hle := hmax (π, σ') (Finset.mem_univ _)
    dsimp only [score] at hle
    rw [matrixScore_eq_cols, matrixScore_eq_cols] at hle
    have hw (j : Fin q) : colWeight (fun a b => M (π a) (σ' b)) j =
        colWeight (fun a b => M (π a) (σ b)) (Equiv.swap j₁ j₂ j) := rfl
    simp_rw [hw] at hle
    let f (j : Fin q) := colWeight (fun a b => M (π a) (σ b)) j
    have hrest : ∑ j ∈ Finset.univ.erase j₁ |>.erase j₂, 2 ^ j.val * f (Equiv.swap j₁ j₂ j) =
        ∑ j ∈ Finset.univ.erase j₁ |>.erase j₂, 2 ^ j.val * f j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have h1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hj2 : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩
    have split (g : Fin q → ℕ) :
        ∑ j : Fin q, g j = g j₂ + (g j₁ + ∑ j ∈ (Finset.univ.erase j₁).erase j₂, g j) := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j₁),
        ← Finset.add_sum_erase (Finset.univ.erase j₁) g hj2, add_left_comm]
    rw [split (fun j => 2 ^ j.val * f (Equiv.swap j₁ j₂ j)),
      split (fun j => 2 ^ j.val * f j), hrest, Equiv.swap_apply_left, Equiv.swap_apply_right] at hle
    have hpow : 2 ^ j₁.val < 2 ^ j₂.val := Nat.pow_lt_pow_right (by decide) hlt
    have hstrict : 2 ^ j₁.val * f j₁ + 2 ^ j₂.val * f j₂ <
        2 ^ j₁.val * f j₂ + 2 ^ j₂.val * f j₁ := by
      nlinarith
    omega

private structure CycleChain {p q : ℕ} (M : Fin p → Fin q → Bool) (k : ℕ) where
  hk : 3 ≤ k
  r : Fin k → Fin p
  c : Fin k → Fin q
  hr : StrictMono r
  hc : StrictMono c
  hM : ∀ a b : Fin k, ¬ (a.val = k - 1 ∧ b.val = k - 1) →
    (M (r a) (c b) = true ↔
      (a.val = 0 ∧ b.val = 0) ∨ a.val + 1 = b.val ∨ b.val + 1 = a.val)
  hR : ∀ (a : Fin k) (ha : a.val + 2 < k) (j : Fin q),
    c ⟨a.val + 2, ha⟩ < j → M (r a) j = M (r ⟨a.val + 1, by omega⟩) j
  hC : ∀ (b : Fin k) (hb : b.val + 2 < k) (i : Fin p),
    r ⟨b.val + 2, hb⟩ < i → M i (c b) = M i (c ⟨b.val + 1, by omega⟩)

private theorem cycleChain_extend {p q k : ℕ} {M : Fin p → Fin q → Bool}
    (hrow : ∀ i₁ i₂ : Fin p, i₁ < i₂ → rowWeight M i₁ ≤ rowWeight M i₂)
    (hcol : ∀ j₁ j₂ : Fin q, j₁ < j₂ → colWeight M j₁ ≤ colWeight M j₂)
    (C : CycleChain M k)
    (hlast : M (C.r ⟨k - 1, by have := C.hk; omega⟩)
      (C.c ⟨k - 1, by have := C.hk; omega⟩) = false) :
    Nonempty (CycleChain M (k + 1)) := by
  have hk := C.hk
  have h1 : M (C.r ⟨k - 2, by omega⟩) (C.c ⟨k - 1, by omega⟩) = true :=
    (C.hM ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by simp; omega)).mpr
      (Or.inr (Or.inl (by simp; omega)))
  have h2 : M (C.r ⟨k - 1, by omega⟩) (C.c ⟨k - 2, by omega⟩) = true :=
    (C.hM ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ (by simp; omega)).mpr
      (Or.inr (Or.inr (by simp; omega)))
  obtain ⟨j', hj'gt, hj'0, hj'1, hj'tail⟩ :=
    rowWeight_le_imp_max_diff M (hrow _ _ (C.hr
      (show (⟨k - 2, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ by simp [Fin.lt_def]; omega)))
      h1 hlast
  obtain ⟨i', hi'gt, hi'0, hi'1, hi'tail⟩ :=
    rowWeight_le_imp_max_diff (fun j i => M i j)
      (hcol _ _ (C.hc (show (⟨k - 2, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ by
        simp [Fin.lt_def]; omega))) h2 hlast
  have hrowZero : ∀ (d : ℕ) (hd : d ≤ k - 2), M (C.r ⟨k - 2 - d, by omega⟩) j' = false := by
    intro d
    induction d with
    | zero => intro _; simpa using hj'0
    | succ d ih =>
      intro hd
      have ha : (k - 2 - (d + 1)) + 2 < k := by omega
      have hcle : C.c ⟨(k - 2 - (d + 1)) + 2, ha⟩ ≤ C.c ⟨k - 1, by omega⟩ :=
        C.hc.monotone (by simp [Fin.le_def]; omega)
      have heq := C.hR ⟨k - 2 - (d + 1), by omega⟩ ha j' (lt_of_le_of_lt hcle hj'gt)
      have hidx : (⟨(k - 2 - (d + 1)) + 1, by omega⟩ : Fin k) = ⟨k - 2 - d, by omega⟩ := by
        ext; simp; omega
      rw [hidx] at heq
      rw [heq, ih (by omega)]
  have hcolZero : ∀ (d : ℕ) (hd : d ≤ k - 2), M i' (C.c ⟨k - 2 - d, by omega⟩) = false := by
    intro d
    induction d with
    | zero => intro _; simpa using hi'0
    | succ d ih =>
      intro hd
      have hb : (k - 2 - (d + 1)) + 2 < k := by omega
      have hrle : C.r ⟨(k - 2 - (d + 1)) + 2, hb⟩ ≤ C.r ⟨k - 1, by omega⟩ :=
        C.hr.monotone (by simp [Fin.le_def]; omega)
      have heq := C.hC ⟨k - 2 - (d + 1), by omega⟩ hb i' (lt_of_le_of_lt hrle hi'gt)
      have hidx : (⟨(k - 2 - (d + 1)) + 1, by omega⟩ : Fin k) = ⟨k - 2 - d, by omega⟩ := by
        ext; simp; omega
      rw [hidx] at heq
      rw [heq, ih (by omega)]
  let r' : Fin (k + 1) → Fin p := fun a => if h : a.val < k then C.r ⟨a.val, h⟩ else i'
  let c' : Fin (k + 1) → Fin q := fun b => if h : b.val < k then C.c ⟨b.val, h⟩ else j'
  refine ⟨⟨by omega, r', c', ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [r', ha, hb, ↓reduceDIte]
      exact C.hr hab
    · simp only [r', ha, hb, ↓reduceDIte]
      exact lt_of_le_of_lt (C.hr.monotone (by simp [Fin.le_def]; omega)) hi'gt
    · omega
    · omega
  · intro a b hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [c', ha, hb, ↓reduceDIte]
      exact C.hc hab
    · simp only [c', ha, hb, ↓reduceDIte]
      exact lt_of_le_of_lt (C.hc.monotone (by simp [Fin.le_def]; omega)) hj'gt
    · omega
    · omega
  · intro a b hnot
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [r', c', ha, hb, ↓reduceDIte]
      by_cases hkk : a.val = k - 1 ∧ b.val = k - 1
      · have ha' : (⟨a.val, ha⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hkk.1
        have hb' : (⟨b.val, hb⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hkk.2
        rw [ha', hb', hlast]
        simp only [Bool.false_eq_true, false_iff]
        omega
      · exact C.hM ⟨a.val, ha⟩ ⟨b.val, hb⟩ hkk
    · have hbk : b.val = k := by omega
      simp only [r', c', ha, hb, ↓reduceDIte]
      by_cases hak : a.val = k - 1
      · have ha' : (⟨a.val, ha⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hak
        rw [ha', hj'1]
        simp; omega
      · have ha' : (⟨a.val, ha⟩ : Fin k) = ⟨k - 2 - (k - 2 - a.val), by omega⟩ := by
          ext; simp; omega
        rw [ha', hrowZero (k - 2 - a.val) (by omega)]
        simp; omega
    · have hak : a.val = k := by omega
      simp only [r', c', ha, hb, ↓reduceDIte]
      by_cases hbk : b.val = k - 1
      · have hb' : (⟨b.val, hb⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hbk
        rw [hb', hi'1]
        simp; omega
      · have hb' : (⟨b.val, hb⟩ : Fin k) = ⟨k - 2 - (k - 2 - b.val), by omega⟩ := by
          ext; simp; omega
        rw [hb', hcolZero (k - 2 - b.val) (by omega)]
        simp; omega
    · exfalso; exact hnot ⟨by omega, by omega⟩
  · intro a ha j hj
    by_cases hlt : a.val + 2 < k
    · have ha1 : a.val < k := by omega
      have ha2 : a.val + 1 < k := by omega
      simp only [r', c', ha1, ha2, hlt, ↓reduceDIte] at hj ⊢
      exact C.hR ⟨a.val, ha1⟩ hlt j hj
    · have hak : a.val = k - 2 := by omega
      have ha1 : a.val < k := by omega
      have ha2 : a.val + 1 < k := by omega
      have ha3 : ¬ a.val + 2 < k := hlt
      simp only [r', c', ha1, ha2, ha3, ↓reduceDIte] at hj ⊢
      have e1 : (⟨a.val, ha1⟩ : Fin k) = ⟨k - 2, by omega⟩ := Fin.ext hak
      have e2 : (⟨a.val + 1, ha2⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e1, e2]
      exact hj'tail j hj
  · intro b hb i hi
    by_cases hlt : b.val + 2 < k
    · have hb1 : b.val < k := by omega
      have hb2 : b.val + 1 < k := by omega
      simp only [r', c', hb1, hb2, hlt, ↓reduceDIte] at hi ⊢
      exact C.hC ⟨b.val, hb1⟩ hlt i hi
    · have hbk : b.val = k - 2 := by omega
      have hb1 : b.val < k := by omega
      have hb2 : b.val + 1 < k := by omega
      have hb3 : ¬ b.val + 2 < k := hlt
      simp only [r', c', hb1, hb2, hb3, ↓reduceDIte] at hi ⊢
      have e1 : (⟨b.val, hb1⟩ : Fin k) = ⟨k - 2, by omega⟩ := Fin.ext hbk
      have e2 : (⟨b.val + 1, hb2⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e1, e2]
      exact hi'tail i hi

private theorem exists_closed_cycleChain {p q : ℕ} {M : Fin p → Fin q → Bool}
    (hrow : ∀ i₁ i₂ : Fin p, i₁ < i₂ → rowWeight M i₁ ≤ rowWeight M i₂)
    (hcol : ∀ j₁ j₂ : Fin q, j₁ < j₂ → colWeight M j₁ ≤ colWeight M j₂)
    {k : ℕ} (C : CycleChain M k) :
    ∃ (m : ℕ) (D : CycleChain M m),
      M (D.r ⟨m - 1, by have := D.hk; omega⟩) (D.c ⟨m - 1, by have := D.hk; omega⟩) = true := by
  have hkp : k ≤ p := by
    have := Fintype.card_le_of_injective C.r C.hr.injective
    simpa using this
  generalize hd : p - k = d
  induction d using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    have hk := C.hk
    cases hlast : M (C.r ⟨k - 1, by omega⟩) (C.c ⟨k - 1, by omega⟩) with
    | true => exact ⟨k, C, hlast⟩
    | false =>
      obtain ⟨C'⟩ := cycleChain_extend hrow hcol C hlast
      have hk'p : k + 1 ≤ p := by
        have := Fintype.card_le_of_injective C'.r C'.hr.injective
        simpa using this
      exact ih (p - (k + 1)) (by omega) C' hk'p rfl

private theorem cycleGraph_adj_iff_val {m : ℕ} (hm : 3 ≤ m) {u v : Fin m} :
    (SimpleGraph.cycleGraph m).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = m - 1) ∨ (v.val = 0 ∧ u.val = m - 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub (a b : Fin m) :
      (a - b).val = if b.val ≤ a.val then a.val - b.val else m + a.val - b.val := by
    simp only [Fin.sub_def]
    split_ifs with h
    · have : m - b.val + a.val = m + (a.val - b.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have : m - b.val + a.val = m + a.val - b.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [hsub u v, hsub v u]
  split_ifs <;> omega

private theorem induced_cycle_of_closed_chain {n p q k : ℕ} {G : SimpleGraph (Fin n)}
    {c : G.Coloring (Fin 2)} {eA : Fin p ≃ {v : Fin n // c v = 0}}
    {eB : Fin q ≃ {v : Fin n // c v = 1}}
    {M : Fin p → Fin q → Bool}
    (hMeq : ∀ i j, M i j = true ↔ G.Adj (eA i).1 (eB j).1)
    (C : CycleChain M k)
    (hlast : M (C.r ⟨k - 1, by have := C.hk; omega⟩)
      (C.c ⟨k - 1, by have := C.hk; omega⟩) = true) :
    (SimpleGraph.cycleGraph (2 * k)).IsIndContained G := by
  have hk := C.hk
  have hMall : ∀ a b : Fin k, M (C.r a) (C.c b) = true ↔
      (a.val = 0 ∧ b.val = 0) ∨ (a.val = k - 1 ∧ b.val = k - 1) ∨
        a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    intro a b
    by_cases hkk : a.val = k - 1 ∧ b.val = k - 1
    · have hmt : M (C.r a) (C.c b) = true := by
        have heq : M (C.r a) (C.c b) = M (C.r ⟨k - 1, by omega⟩) (C.c ⟨k - 1, by omega⟩) :=
          congrArg₂ (fun x y => M (C.r x) (C.c y)) (Fin.ext hkk.1) (Fin.ext hkk.2)
        rw [heq]
        exact hlast
      simp [hmt, hkk.1, hkk.2]
    · rw [C.hM a b hkk]
      tauto
  let idx (t : Fin (2 * k)) : Fin k :=
    if h : t.val < k then ⟨t.val, h⟩ else ⟨2 * k - 1 - t.val, by omega⟩
  let g (t : Fin (2 * k)) : Fin n :=
    if t.val % 2 = 0 then (eA (C.r (idx t))).1 else (eB (C.c (idx t))).1
  have hgcol : ∀ t : Fin (2 * k),
      (t.val % 2 = 0 → c (g t) = 0) ∧ (t.val % 2 ≠ 0 → c (g t) = 1) := by
    intro t
    constructor <;> intro ht <;> simp [g, ht, (eA _).2, (eB _).2]
  have hginj : Function.Injective g := by
    intro t₁ t₂ heq
    have hpar : t₁.val % 2 = 0 ↔ t₂.val % 2 = 0 := by
      constructor <;> intro h
      · by_contra h'
        have h0 := (hgcol t₁).1 h
        have h1 := (hgcol t₂).2 h'
        rw [heq] at h0
        rw [h0] at h1
        exact absurd h1 (by decide)
      · by_contra h'
        have h1 := (hgcol t₁).2 h'
        have h0 := (hgcol t₂).1 h
        rw [heq] at h1
        rw [h1] at h0
        exact absurd h0 (by decide)
    have hidx : (idx t₁).val = (idx t₂).val := by
      by_cases h1 : t₁.val % 2 = 0
      · have h2 := hpar.mp h1
        simp only [g, h1, h2, ↓reduceIte] at heq
        have := C.hr.injective (eA.injective (Subtype.ext heq))
        exact congrArg Fin.val this
      · have h2 : t₂.val % 2 ≠ 0 := fun h => h1 (hpar.mpr h)
        simp only [g, h1, h2, ↓reduceIte] at heq
        have := C.hc.injective (eB.injective (Subtype.ext heq))
        exact congrArg Fin.val this
    ext
    simp only [idx] at hidx
    split_ifs at hidx <;> dsimp only at hidx <;> omega
  refine ⟨⟨⟨g, hginj⟩, fun {t₁ t₂} => ?_⟩⟩
  dsimp only [Function.Embedding.coeFn_mk]
  rw [cycleGraph_adj_iff_val (by omega)]
  by_cases h1 : t₁.val % 2 = 0 <;> by_cases h2 : t₂.val % 2 = 0
  · constructor
    · intro hadj
      have := c.valid hadj
      rw [(hgcol t₁).1 h1, (hgcol t₂).1 h2] at this
      exact (this rfl).elim
    · intro h; omega
  · simp only [g, h1, h2, ↓reduceIte]
    rw [← hMeq, hMall]
    simp only [idx]
    split_ifs <;> dsimp only <;> omega
  · simp only [g, h1, h2, ↓reduceIte]
    rw [G.adj_comm, ← hMeq, hMall]
    simp only [idx]
    split_ifs <;> dsimp only <;> omega
  · constructor
    · intro hadj
      have := c.valid hadj
      rw [(hgcol t₁).2 h1, (hgcol t₂).2 h2] at this
      exact (this rfl).elim
    · intro h; omega

/-- Every chordal bipartite graph on `Fin n` admits a proper `2`-coloring and a `Γ`-free ranking
below `n`. -/
private theorem exists_gammaFree_of_chordalBipartite {n : ℕ} {G : SimpleGraph (Fin n)}
    (hb : G.IsBipartite)
    (hnc : ∀ k, 6 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained G) :
    ∃ (rk col : Fin n → ℕ),
      (∀ v, rk v < n ∧ col v < 2) ∧
      (∀ u v, u ≠ v → col u = col v → rk u ≠ rk v) ∧
      (∀ u v, G.Adj u v → col u ≠ col v) ∧
      (∀ a₁ a₂ b₁ b₂, col a₁ = 0 → col a₂ = 0 → col b₁ = 1 → col b₂ = 1 →
        rk a₁ < rk a₂ → rk b₁ < rk b₂ → G.Adj a₁ b₁ → G.Adj a₁ b₂ → G.Adj a₂ b₁ → G.Adj a₂ b₂) := by
  classical
  obtain ⟨c⟩ := hb
  let A := {v : Fin n // c v = 0}
  let B := {v : Fin n // c v = 1}
  let p := Fintype.card A
  let q := Fintype.card B
  let eA0 : Fin p ≃ A := (Fintype.equivFin A).symm
  let eB0 : Fin q ≃ B := (Fintype.equivFin B).symm
  let M0 : Fin p → Fin q → Bool := fun i j => decide (G.Adj (eA0 i).1 (eB0 j).1)
  obtain ⟨π, σ, hrow, hcol⟩ := exists_doubly_lexical M0
  let eA : Fin p ≃ A := π.trans eA0
  let eB : Fin q ≃ B := σ.trans eB0
  let M : Fin p → Fin q → Bool := fun i j => M0 (π i) (σ j)
  have hMeq : ∀ i j, M i j = true ↔ G.Adj (eA i).1 (eB j).1 := fun i j => by
    simp [M, M0, eA, eB]
  have hgamma : ∀ i₁ i₂ : Fin p, i₁ < i₂ → ∀ j₁ j₂ : Fin q, j₁ < j₂ →
      M i₁ j₁ = true → M i₁ j₂ = true → M i₂ j₁ = true → M i₂ j₂ = true := by
    intro i₁ i₂ hi j₁ j₂ hj h11 h12 h21
    cases h22 : M i₂ j₂ with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨j₃, hj3gt, hj3_0, hj3_1, hj3tail⟩ :=
        rowWeight_le_imp_max_diff M (hrow i₁ i₂ hi) h12 h22
      obtain ⟨i₃, hi3gt, hi3_0, hi3_1, hi3tail⟩ :=
        rowWeight_le_imp_max_diff (fun j i => M i j) (hcol j₁ j₂ hj) h21 h22
      let C0 : CycleChain M 3 := {
        hk := le_rfl
        r := ![i₁, i₂, i₃]
        c := ![j₁, j₂, j₃]
        hr := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [lt_trans hi hi3gt]
        hc := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [lt_trans hj hj3gt]
        hM := by
          intro a b hnot
          fin_cases a <;> fin_cases b <;> simp_all
        hR := by
          intro a ha j hj'
          fin_cases a
          · exact hj3tail j hj'
          · simp at ha
          · simp at ha
        hC := by
          intro b hb i hi'
          fin_cases b
          · exact hi3tail i hi'
          · simp at hb
          · simp at hb
      }
      obtain ⟨m, D, hlast⟩ := exists_closed_cycleChain hrow hcol C0
      have hcyc := induced_cycle_of_closed_chain hMeq D hlast
      exact hnc (2 * m) (by have := D.hk; omega) hcyc
  have hp_le : p ≤ n := by
    simpa [p] using Fintype.card_subtype_le (fun v : Fin n => c v = 0)
  have hq_le : q ≤ n := by
    simpa [q] using Fintype.card_subtype_le (fun v : Fin n => c v = 1)
  have h01 (v : Fin n) : c v = 0 ∨ c v = 1 := by
    have hv : (c v).val = 0 ∨ (c v).val = 1 := by have := (c v).isLt; omega
    exact hv.imp Fin.ext Fin.ext
  let col : Fin n → ℕ := fun v => (c v).val
  let rk : Fin n → ℕ := fun v =>
    if h : c v = 0 then (eA.symm ⟨v, h⟩).val
    else (eB.symm ⟨v, (h01 v).resolve_left h⟩).val
  refine ⟨rk, col, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨?_, (c v).isLt⟩
    by_cases h : c v = 0
    · simp only [rk, h, ↓reduceDIte]
      exact lt_of_lt_of_le (eA.symm ⟨v, h⟩).isLt hp_le
    · simp only [rk, h, ↓reduceDIte]
      exact lt_of_lt_of_le (eB.symm ⟨v, (h01 v).resolve_left h⟩).isLt hq_le
  · intro u v huv hceq hrk
    have hcu : c u = c v := Fin.ext hceq
    rcases h01 u with hu | hu
    · have hv : c v = 0 := hcu.symm.trans hu
      simp only [rk, hu, hv, ↓reduceDIte] at hrk
      have := eA.symm.injective (Fin.ext hrk)
      exact huv (congrArg Subtype.val this)
    · have hu' : c u ≠ 0 := by rw [hu]; decide
      have hv' : c v ≠ 0 := by rw [← hcu]; exact hu'
      simp only [rk, hu', hv', ↓reduceDIte] at hrk
      have := eB.symm.injective (Fin.ext hrk)
      exact huv (congrArg Subtype.val this)
  · intro u v hadj hceq
    exact c.valid hadj (Fin.ext hceq)
  · intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hra hrb h11 h12 h21
    have hca1 : c a₁ = 0 := Fin.ext ha1
    have hca2 : c a₂ = 0 := Fin.ext ha2
    have hcb1 : c b₁ ≠ 0 := by
      intro h
      have h0 : (c b₁).val = 0 := congrArg Fin.val h
      change (c b₁).val = 1 at hb1
      omega
    have hcb2 : c b₂ ≠ 0 := by
      intro h
      have h0 : (c b₂).val = 0 := congrArg Fin.val h
      change (c b₂).val = 1 at hb2
      omega
    simp only [rk, hca1, hca2, hcb1, hcb2, ↓reduceDIte] at hra hrb
    let i₁ := eA.symm ⟨a₁, hca1⟩
    let i₂ := eA.symm ⟨a₂, hca2⟩
    let j₁ := eB.symm ⟨b₁, (h01 b₁).resolve_left hcb1⟩
    let j₂ := eB.symm ⟨b₂, (h01 b₂).resolve_left hcb2⟩
    have ha1' : (eA i₁).1 = a₁ := congrArg Subtype.val (eA.apply_symm_apply _)
    have ha2' : (eA i₂).1 = a₂ := congrArg Subtype.val (eA.apply_symm_apply _)
    have hb1' : (eB j₁).1 = b₁ := congrArg Subtype.val (eB.apply_symm_apply _)
    have hb2' : (eB j₂).1 = b₂ := congrArg Subtype.val (eB.apply_symm_apply _)
    have h22 := hgamma i₁ i₂ hra j₁ j₂ hrb
      ((hMeq i₁ j₁).mpr (by rw [ha1', hb1']; exact h11))
      ((hMeq i₁ j₂).mpr (by rw [ha1', hb2']; exact h12))
      ((hMeq i₂ j₁).mpr (by rw [ha2', hb1']; exact h21))
    have := (hMeq i₂ j₂).mp h22
    rwa [ha2', hb2'] at this

/-- A proper `2`-coloring with a `Γ`-free ranking forbids all induced cycles of length at least
`6`. -/
private theorem no_induced_cycle_of_gammaFree {n : ℕ} {G : SimpleGraph (Fin n)}
    {rk col : Fin n → ℕ}
    (hcb : ∀ v, col v < 2)
    (hinj : ∀ u v, u ≠ v → col u = col v → rk u ≠ rk v)
    (hprop : ∀ u v, G.Adj u v → col u ≠ col v)
    (hgamma : ∀ a₁ a₂ b₁ b₂, col a₁ = 0 → col a₂ = 0 → col b₁ = 1 → col b₂ = 1 →
      rk a₁ < rk a₂ → rk b₁ < rk b₂ → G.Adj a₁ b₁ → G.Adj a₁ b₂ → G.Adj a₂ b₁ → G.Adj a₂ b₂) :
    ∀ k, 6 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained G := by
  rintro k hk ⟨f⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let S := Finset.univ.filter (fun x : Fin (m + 6) => col (f x) = 0)
  have hS : S.Nonempty := by
    have h01 : (SimpleGraph.cycleGraph (m + 6)).Adj 0 1 := by
      rw [SimpleGraph.cycleGraph_adj]
      exact Or.inr (by simp)
    have hne := hprop _ _ (f.map_rel_iff.mpr h01)
    have h0 := hcb (f 0)
    have h1 := hcb (f 1)
    by_cases hc0 : col (f 0) = 0
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  obtain ⟨x₀, hx₀S, hmin⟩ := Finset.exists_min_image S (fun x => rk (f x)) hS
  have hx₀ : col (f x₀) = 0 := (Finset.mem_filter.mp hx₀S).2
  let y₁ : Fin (m + 6) := x₀ - 1
  let y₂ : Fin (m + 6) := x₀ + 1
  have hadj1 : (SimpleGraph.cycleGraph (m + 6)).Adj x₀ y₁ := by
    rw [SimpleGraph.cycleGraph_adj]
    exact Or.inl (sub_sub_cancel x₀ 1)
  have hadj2 : (SimpleGraph.cycleGraph (m + 6)).Adj x₀ y₂ := by
    rw [SimpleGraph.cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left x₀ 1)
  have hgy1 : G.Adj (f x₀) (f y₁) := f.map_rel_iff.mpr hadj1
  have hgy2 : G.Adj (f x₀) (f y₂) := f.map_rel_iff.mpr hadj2
  have hcy1 : col (f y₁) = 1 := by
    have := hprop _ _ hgy1; have := hcb (f y₁); omega
  have hcy2 : col (f y₂) = 1 := by
    have := hprop _ _ hgy2; have := hcb (f y₂); omega
  have h2ne : (2 : Fin (m + 6)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp [Nat.mod_eq_of_lt (show 2 < m + 6 by omega)] at this
  have h4ne : (4 : Fin (m + 6)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp [Nat.mod_eq_of_lt (show 4 < m + 6 by omega)] at this
  have h2eq : (2 : Fin (m + 6)) = 1 + 1 := rfl
  have h4eq : (4 : Fin (m + 6)) = 1 + 1 + 1 + 1 := rfl
  have hyne : y₁ ≠ y₂ := by
    intro heq
    apply h2ne
    have : y₂ - y₁ = 2 := by dsimp only [y₁, y₂]; rw [h2eq]; abel
    rw [← this, heq, sub_self]
  have hryne : rk (f y₁) ≠ rk (f y₂) :=
    hinj _ _ (fun h => hyne (f.injective h)) (by rw [hcy1, hcy2])
  rcases lt_or_gt_of_ne hryne with hlt | hlt
  · let x₁ : Fin (m + 6) := x₀ - 2
    have hax : (SimpleGraph.cycleGraph (m + 6)).Adj x₁ y₁ := by
      rw [SimpleGraph.cycleGraph_adj]
      exact Or.inr (by dsimp only [x₁, y₁]; rw [h2eq]; abel)
    have hgx : G.Adj (f x₁) (f y₁) := f.map_rel_iff.mpr hax
    have hcx1 : col (f x₁) = 0 := by
      have := hprop _ _ hgx; have := hcb (f x₁); omega
    have hxne : x₁ ≠ x₀ := by
      intro heq
      apply h2ne
      have : x₀ - x₁ = 2 := by dsimp only [x₁]; rw [h2eq]; abel
      rw [← this, heq, sub_self]
    have hrxne : rk (f x₀) ≠ rk (f x₁) :=
      hinj _ _ (fun h => hxne (f.injective h).symm) (by rw [hx₀, hcx1])
    have hrxlt : rk (f x₀) < rk (f x₁) :=
      lt_of_le_of_ne (hmin x₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx1⟩)) hrxne
    have hchord := hgamma _ _ _ _ hx₀ hcx1 hcy1 hcy2 hrxlt hlt hgy1 hgy2 hgx
    have hcyc := f.map_rel_iff.mp hchord
    rw [SimpleGraph.cycleGraph_adj] at hcyc
    rcases hcyc with h | h
    · apply h4ne
      have : y₂ - x₁ + 1 = 4 := by dsimp only [x₁, y₂]; rw [h2eq, h4eq]; abel
      have hneg : y₂ - x₁ = -1 := by rw [← neg_sub, h]
      rw [hneg] at this
      simpa using this.symm
    · apply h2ne
      have : y₂ - x₁ - 1 = 2 := by dsimp only [x₁, y₂]; rw [h2eq]; abel
      rw [h, sub_self] at this
      exact this.symm
  · let x₁ : Fin (m + 6) := x₀ + 2
    have hax : (SimpleGraph.cycleGraph (m + 6)).Adj x₁ y₂ := by
      rw [SimpleGraph.cycleGraph_adj]
      exact Or.inl (by dsimp only [x₁, y₂]; rw [h2eq]; abel)
    have hgx : G.Adj (f x₁) (f y₂) := f.map_rel_iff.mpr hax
    have hcx1 : col (f x₁) = 0 := by
      have := hprop _ _ hgx; have := hcb (f x₁); omega
    have hxne : x₁ ≠ x₀ := by
      intro heq
      apply h2ne
      have : x₁ - x₀ = 2 := by dsimp only [x₁]; rw [h2eq]; abel
      rw [← this, heq, sub_self]
    have hrxne : rk (f x₀) ≠ rk (f x₁) :=
      hinj _ _ (fun h => hxne (f.injective h).symm) (by rw [hx₀, hcx1])
    have hrxlt : rk (f x₀) < rk (f x₁) :=
      lt_of_le_of_ne (hmin x₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx1⟩)) hrxne
    have hchord := hgamma _ _ _ _ hx₀ hcx1 hcy2 hcy1 hrxlt hlt hgy2 hgy1 hgx
    have hcyc := f.map_rel_iff.mp hchord
    rw [SimpleGraph.cycleGraph_adj] at hcyc
    rcases hcyc with h | h
    · apply h2ne
      have : x₁ - y₁ - 1 = 2 := by dsimp only [x₁, y₁]; rw [h2eq]; abel
      rw [h, sub_self] at this
      exact this.symm
    · apply h4ne
      have : x₁ - y₁ + 1 = 4 := by dsimp only [x₁, y₁]; rw [h2eq, h4eq]; abel
      have hneg : x₁ - y₁ = -1 := by rw [← neg_sub, h]
      rw [hneg] at this
      simpa using this.symm

end GammaFree

/-! ### Decoded certificate check, soundness and completeness -/

private abbrev Bits := List Bool
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Rows := List (ℕ × ℕ × ℕ)
private abbrev Certificate := Pairs × List ℕ × Rows

private def adjList (E : Pairs) (a b : ℕ) : Bool :=
  decide (a ≠ b) && (decide ((a, b) ∈ E) || decide ((b, a) ∈ E))

private theorem adjList_iff {i : HamiltonianPathUndirectedInstance} (a b : Fin i.1) :
    adjList i.2 a.val b.val = true ↔ (Graph i).Adj a b := by
  change _ ↔ a ≠ b ∧ ((a.val, b.val) ∈ i.2 ∨ (b.val, a.val) ∈ i.2)
  simp [adjList, Fin.ext_iff]

private def pairCheck (E : Pairs) (a b : ℕ × ℕ × ℕ) : Bool :=
  (!decide (a.1 ≠ b.1 && a.2.2 = b.2.2) || decide (a.2.1 ≠ b.2.1)) &&
    (!adjList E a.1 b.1 || decide (a.2.2 ≠ b.2.2))

private def gammaStep (E : Pairs) (a₁ a₂ b₁ b₂ : ℕ × ℕ × ℕ) : Bool :=
  !(decide (a₁.2.2 = 0) && decide (a₂.2.2 = 0) && decide (b₁.2.2 = 1) && decide (b₂.2.2 = 1) &&
      decide (a₁.2.1 < a₂.2.1) && decide (b₁.2.1 < b₂.2.1) &&
      adjList E a₁.1 b₁.1 && adjList E a₁.1 b₂.1 && adjList E a₂.1 b₁.1) ||
    adjList E a₂.1 b₂.1

private def accepts (n : ℕ) (E C : Pairs) (P : List ℕ) (O : Rows) : Bool :=
  decide (0 < n) && ok n 2 E C && decide (O.map Prod.fst = List.range n) &&
    (O.all fun a => decide (a.2.2 < 2) && O.all (pairCheck E a)) &&
    (O.all fun a₁ => O.all fun a₂ => O.all fun b₁ => O.all fun b₂ => gammaStep E a₁ a₂ b₁ b₂) &&
    decide (P.length = n) && (P.all fun v => decide (v < n)) &&
    (O.all fun a => P.any fun v => decide (a.1 = v)) &&
    ((P.zip (P.tail ++ [n])).all fun q => decide (q.2 = n) || adjList E q.1 q.2)

private theorem accepts_sound {n : ℕ} {E C : Pairs} {P : List ℕ} {O : Rows}
    (h : accepts n E C P O = true) :
    WellFormed (n, E) ∧ HamiltonianPathUndirectedFeasible (n, E) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hok⟩, hkeys⟩, hrow⟩, hgam⟩, hPlen⟩, hPlt⟩, hPcov⟩, hPchain⟩ := h
  obtain ⟨hGwf, hbip⟩ := GraphColoring.Verification.sound hok
  have hOlen : O.length = n := by
    have := congrArg List.length hkeys
    simpa using this
  have hrowAt (v : Fin n) : O[v.val]'(hOlen ▸ v.isLt) ∈ O ∧
      (O[v.val]'(hOlen ▸ v.isLt)).1 = v.val := by
    refine ⟨List.getElem_mem _, ?_⟩
    have := congrArg (fun l => l[v.val]?) hkeys
    simpa [hOlen, v.isLt] using this
  let rk : Fin n → ℕ := fun v => (O[v.val]'(hOlen ▸ v.isLt)).2.1
  let col : Fin n → ℕ := fun v => (O[v.val]'(hOlen ▸ v.isLt)).2.2
  have hcb : ∀ v : Fin n, col v < 2 := fun v => (hrow _ (hrowAt v).1).1
  have hinj : ∀ u v : Fin n, u ≠ v → col u = col v → rk u ≠ rk v := by
    intro u v huv hc
    have hp := (hrow _ (hrowAt u).1).2 _ (hrowAt v).1
    simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, (hrowAt u).2, (hrowAt v).2] at hp
    exact hp.1.resolve_left (not_not.mpr ⟨Fin.val_ne_of_ne huv, hc⟩)
  have hprop : ∀ u v : Fin n, (Graph (n, E)).Adj u v → col u ≠ col v := by
    intro u v hadj
    have hp := (hrow _ (hrowAt u).1).2 _ (hrowAt v).1
    simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, (hrowAt u).2, (hrowAt v).2] at hp
    have hadj' := (adjList_iff (i := (n, E)) u v).mpr hadj
    exact hp.2.resolve_left (by simp [hadj'])
  have hgf : ∀ a₁ a₂ b₁ b₂ : Fin n, col a₁ = 0 → col a₂ = 0 → col b₁ = 1 → col b₂ = 1 →
      rk a₁ < rk a₂ → rk b₁ < rk b₂ → (Graph (n, E)).Adj a₁ b₁ → (Graph (n, E)).Adj a₁ b₂ →
      (Graph (n, E)).Adj a₂ b₁ → (Graph (n, E)).Adj a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hra hrb h11 h12 h21
    have hg := hgam _ (hrowAt a₁).1 _ (hrowAt a₂).1 _ (hrowAt b₁).1 _ (hrowAt b₂).1
    simp only [gammaStep, (hrowAt a₁).2, (hrowAt a₂).2, (hrowAt b₁).2, (hrowAt b₂).2,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hg
    have h11' := (adjList_iff (i := (n, E)) a₁ b₁).mpr h11
    have h12' := (adjList_iff (i := (n, E)) a₁ b₂).mpr h12
    have h21' := (adjList_iff (i := (n, E)) a₂ b₁).mpr h21
    have h22' : adjList E a₂.val b₂.val = true := by
      rcases hg with hfalse | htrue
      · exfalso
        simp [col, rk] at ha1 ha2 hb1 hb2 hra hrb
        simp [ha1, ha2, hb1, hb2, hra, hrb, h11', h12', h21'] at hfalse
      · exact htrue
    exact (adjList_iff (i := (n, E)) a₂ b₂).mp h22'
  refine ⟨⟨⟨hn, hGwf.1, hGwf.2⟩, hbip, no_induced_cycle_of_gammaFree hcb hinj hprop hgf⟩, ?_⟩
  have hsub : List.range n ⊆ P := by
    intro v hv
    have hvlt : v < n := List.mem_range.mp hv
    obtain ⟨w, hwP, hvw⟩ := hPcov _ (hrowAt ⟨v, hvlt⟩).1
    rw [(hrowAt ⟨v, hvlt⟩).2] at hvw
    exact (show v = w from hvw) ▸ hwP
  have hperm : (List.range n).Perm P :=
    (List.nodup_range.subperm hsub).perm_of_length_le (by rw [List.length_range, hPlen])
  have hPnodup : P.Nodup := hperm.nodup_iff.mp List.nodup_range
  let path : List (Fin n) := P.pmap (fun a ha => ⟨a, ha⟩) hPlt
  have hmap : path.map Fin.val = P := by
    unfold path
    rw [List.map_pmap]
    simp
  have hlen : path.length = n := by rw [← List.length_map (f := Fin.val), hmap, hPlen]
  refine ⟨path, List.Nodup.of_map Fin.val (hmap ▸ hPnodup), hlen, ?_, ?_⟩
  · intro v
    have hvP : v.val ∈ path.map Fin.val := by rw [hmap]; exact hsub (List.mem_range.mpr v.isLt)
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp hvP
    exact Fin.ext heq ▸ hw
  · intro j hj
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hjP : j + 1 < P.length := by simpa [hlen, hPlen] using hj
    have hzipLen : (P.zip (P.tail ++ [n])).length = P.length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]
      omega
    have hmem : (P[j]'(by omega), P[j + 1]'hjP) ∈ P.zip (P.tail ++ [n]) := by
      have hidx : (P.zip (P.tail ++ [n]))[j]'(by omega) = (P[j]'(by omega), P[j + 1]'hjP) := by
        rw [List.getElem_zip]
        congr 1
        rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail]
      rw [← hidx]
      exact List.getElem_mem _
    have hstep := hPchain _ hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
    have hne : P[j + 1]'hjP ≠ n := ne_of_lt (hPlt _ (List.getElem_mem _))
    have hadj := hstep.resolve_left hne
    have hp1 : (path[j]'(Nat.lt_of_succ_lt hj)).val = P[j]'(by omega) := by
      simp [path]
    have hp2 : (path[j + 1]'hj).val = P[j + 1]'hjP := by
      simp [path]
    exact (adjList_iff (i := (n, E)) _ _).mp (by rwa [hp1, hp2])

private theorem vertex_bound {i : HamiltonianPathUndirectedInstance}
    (hf : HamiltonianPathUndirectedFeasible i) :
    i.1 ≤ 2 * i.2.length + 1 := by
  by_cases h1 : i.1 ≤ 1
  · omega
  · obtain ⟨path, -, hlen, hall, hstep⟩ := hf
    let ends := i.2.map Prod.fst ++ i.2.map Prod.snd
    have hsub : List.range i.1 ⊆ ends := by
      intro a ha
      let v : Fin i.1 := ⟨a, List.mem_range.mp ha⟩
      obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem (hall v)
      have hadj : ∃ u : Fin i.1, (Graph i).Adj v u := by
        by_cases hlt : j + 1 < path.length
        · exact ⟨path[j + 1]'hlt, hvj ▸ hstep j hlt⟩
        · have hjpos : 0 < j := by omega
          have hlt' : (j - 1) + 1 < path.length := by omega
          have hs := hstep (j - 1) hlt'
          have hidx : path[(j - 1) + 1]'hlt' = v := by
            convert hvj using 2; omega
          exact ⟨path[j - 1]'(by omega), (hidx ▸ hs).symm⟩
      obtain ⟨u, hu⟩ := hadj
      change v ≠ u ∧ ((a, u.val) ∈ i.2 ∨ (u.val, a) ∈ i.2) at hu
      rcases hu.2 with hmem | hmem
      · exact List.mem_append.mpr (.inl (List.mem_map_of_mem (f := Prod.fst) hmem))
      · exact List.mem_append.mpr (.inr (List.mem_map_of_mem (f := Prod.snd) hmem))
    have hle := (List.nodup_range.subperm hsub).length_le
    simp only [List.length_range, ends, List.length_append, List.length_map] at hle
    omega

private theorem rows_encode_length_le (O : Rows) (M : ℕ)
    (h : ∀ a ∈ O, a.1 < M ∧ a.2.1 < M ∧ a.2.2 < M) :
    (bitEncode O).length ≤ O.length * (10 * M + 5) := by
  induction O with
  | nil => exact Nat.zero_le _
  | cons a O ih =>
    have ha := h a (by simp)
    have h1 : a.1.size ≤ M := Nat.size_le.mpr (ha.1.trans Nat.lt_two_pow_self)
    have h2 : a.2.1.size ≤ M := Nat.size_le.mpr (ha.2.1.trans Nat.lt_two_pow_self)
    have h3 : a.2.2.size ≤ M := Nat.size_le.mpr (ha.2.2.trans Nat.lt_two_pow_self)
    have htail := ih fun b hb => h b (by simp [hb])
    have helem : (bitEncode a).length ≤ 5 * M + 2 := by
      change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++ bitEncode a.2.2)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    change (delimit (bitEncode a) ++ bitEncode O).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

private theorem accepts_complete {x : Bits} {i : HamiltonianPathUndirectedInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : HamiltonianPathUndirectedFeasible i) :
    ∃ (C : Pairs) (P : List ℕ) (O : Rows), accepts i.1 i.2 C P O = true ∧
      (bitEncode (C, P, O)).length ≤ 250 * (x.length + 1) ^ 2 := by
  obtain ⟨hwu, hbip, hnc⟩ := hw
  have hGwf : GraphColoring.WellFormed (i.1, i.2, 2) := ⟨hwu.2.1, hwu.2.2⟩
  obtain ⟨C, hC, hClen, hCb⟩ := GraphColoring.Verification.complete hGwf hbip
  obtain ⟨rk, col, hbd, hinj, hprop, hgam⟩ := exists_gammaFree_of_chordalBipartite hbip hnc
  have hvb : i.1 ≤ 2 * i.2.length + 1 := vertex_bound hf
  obtain ⟨path, -, hplen, hpall, hpstep⟩ := hf
  let P : List ℕ := path.map Fin.val
  let O : Rows := (List.finRange i.1).map fun v => (v.val, rk v, col v)
  refine ⟨C, P, O, ?_, ?_⟩
  · simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hwu.1, hC⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [O, List.map_map, Function.comp_def, List.map_coe_finRange_eq_range]
    · intro a ha
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
      refine ⟨(hbd u).2, fun b hb => ?_⟩
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
      simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      constructor
      · by_cases hcond : u.val ≠ v.val ∧ col u = col v
        · exact Or.inr (hinj u v (fun h => hcond.1 (congrArg Fin.val h)) hcond.2)
        · exact Or.inl (by simpa [Bool.and_eq_true] using hcond)
      · by_cases hadj : adjList i.2 u.val v.val = true
        · exact Or.inr (hprop u v ((adjList_iff u v).mp hadj))
        · exact Or.inl (Bool.eq_false_iff.mpr hadj)
    · intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂
      obtain ⟨u₁, -, rfl⟩ := List.mem_map.mp ha₁
      obtain ⟨u₂, -, rfl⟩ := List.mem_map.mp ha₂
      obtain ⟨v₁, -, rfl⟩ := List.mem_map.mp hb₁
      obtain ⟨v₂, -, rfl⟩ := List.mem_map.mp hb₂
      simp only [gammaStep, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hprem :
          (decide (col u₁ = 0) && decide (col u₂ = 0) && decide (col v₁ = 1) &&
            decide (col v₂ = 1) && decide (rk u₁ < rk u₂) && decide (rk v₁ < rk v₂) &&
            adjList i.2 u₁.val v₁.val && adjList i.2 u₁.val v₂.val &&
            adjList i.2 u₂.val v₁.val) = true
      · right
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hprem
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hprem
        exact (adjList_iff u₂ v₂).mpr
          (hgam u₁ u₂ v₁ v₂ h1 h2 h3 h4 h5 h6 ((adjList_iff u₁ v₁).mp h7)
            ((adjList_iff u₁ v₂).mp h8) ((adjList_iff u₂ v₁).mp h9))
      · exact Or.inl (Bool.eq_false_iff.mpr hprem)
    · simp [P, hplen]
    · intro v hv
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
      exact w.isLt
    · intro a ha
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
      exact ⟨u.val, List.mem_map_of_mem (hpall u), rfl⟩
    · intro q hq
      obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
      rw [List.length_zip] at hj
      have hjP : j < P.length := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hjT : j < (P.tail ++ [i.1]).length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      rw [List.getElem_zip] at hqj
      rw [← hqj]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases hlt : j + 1 < P.length
      · right
        have hlt' : j + 1 < path.length := by simpa [P] using hlt
        rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail]
        simpa [P] using (adjList_iff _ _).mpr (hpstep j hlt')
      · left
        have hjeq : j = P.tail.length := by rw [List.length_tail]; omega
        rw [List.getElem_append_right (by omega)]
        simp [hjeq]
  · have hE : i.2.length ≤ x.length := decoded_snd_list_length_le hx
    have hn : i.1 ≤ 2 * x.length + 1 := hvb.trans (by omega)
    have hCbnd : (bitEncode C).length ≤ 15 * (x.length + 1) ^ 2 := by
      have := witness_length_le C (2 * i.2.length) hCb
      rw [hClen] at this
      nlinarith
    have hPbnd : (bitEncode P).length ≤ 25 * (x.length + 1) ^ 2 := by
      have hPl : P.length ≤ i.1 := by simp [P, hplen]
      have hPv : ∀ v ∈ P, v < i.1 := fun v hv => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv; exact w.isLt
      have := bounded_nat_list_encode_length_le P i.1 hPl hPv
      nlinarith
    have hObnd : (bitEncode O).length ≤ 100 * (x.length + 1) ^ 2 := by
      have hOl : O.length = i.1 := by simp [O]
      have hOv : ∀ a ∈ O, a.1 < 2 * x.length + 2 ∧ a.2.1 < 2 * x.length + 2 ∧
          a.2.2 < 2 * x.length + 2 := by
        intro a ha
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
        have hv := hbd v
        exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      have := rows_encode_length_le O (2 * x.length + 2) hOv
      rw [hOl] at this
      nlinarith
    change (delimit (bitEncode C) ++ (delimit (bitEncode P) ++ bitEncode O)).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith

/-! ### Raw bit-string verifier and polynomial-time computability -/

private def vtx (p : Bits) : Bits := firstFrame p
private def rnk (p : Bits) : Bits := firstFrame (afterFrame p)
private def colF (p : Bits) : Bits := afterFrame (afterFrame p)

private theorem decode_row_fields {p : Bits} {a : ℕ × ℕ × ℕ} (h : bitDecode p = some a) :
    decodeNat (vtx p) = a.1 ∧ decodeNat (rnk p) = a.2.1 ∧ decodeNat (colF p) = a.2.2 := by
  obtain ⟨h1, h23⟩ := decode_pair_fields h
  obtain ⟨h2, h3⟩ := decode_pair_fields h23
  exact ⟨Option.some.inj h1, Option.some.inj h2, Option.some.inj h3⟩

private def edgeIn (E a b : Bits) : Bool :=
  anyF (fun t e => decide (decodeNat (firstFrame t) = decodeNat (firstFrame e)) &&
      decide (decodeNat (afterFrame t) = decodeNat (afterFrame e)))
    (delimit a ++ b) E

private def adjRaw (E a b : Bits) : Bool :=
  !decide (decodeNat a = decodeNat b) && (edgeIn E a b || edgeIn E b a)

private theorem edgeIn_eq {r : Bits} {E : Pairs} (hE : bitDecode r = some E) (a b : Bits) :
    edgeIn r a b = decide ((decodeNat a, decodeNat b) ∈ E) := by
  unfold edgeIn
  rw [anyF_decode (Q := fun e => decide (decodeNat a = e.1) && decide (decodeNat b = e.2)) hE]
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.exists]
    exact ⟨fun ⟨u, v, hmem, hu, hv⟩ => hu ▸ hv ▸ hmem, fun hmem => ⟨_, _, hmem, rfl, rfl⟩⟩
  · intro p e he
    obtain ⟨h1, h2⟩ := decode_pair_fields he
    simp [Option.some.inj h1, Option.some.inj h2]

private theorem adjRaw_eq {r : Bits} {E : Pairs} (hE : bitDecode r = some E) (a b : Bits) :
    adjRaw r a b = adjList E (decodeNat a) (decodeNat b) := by
  simp [adjRaw, adjList, edgeIn_eq hE]

private def pairCheckRaw (ctx b : Bits) : Bool :=
  let a := firstFrame ctx
  let E := afterFrame ctx
  (!decide (decodeNat (vtx a) ≠ decodeNat (vtx b) &&
      decodeNat (colF a) = decodeNat (colF b)) ||
      decide (decodeNat (rnk a) ≠ decodeNat (rnk b))) &&
    (!adjRaw E (vtx a) (vtx b) || decide (decodeNat (colF a) ≠ decodeNat (colF b)))

private def rowCheckRaw (ctx a : Bits) : Bool :=
  decide (decodeNat (colF a) < decodeNat (bitEncode (2 : ℕ))) &&
    allF pairCheckRaw (delimit a ++ firstFrame ctx) (afterFrame ctx)

private def gamma4Raw (ctx b₂ : Bits) : Bool :=
  let E := firstFrame ctx
  let r₁ := afterFrame ctx
  let a₁ := firstFrame r₁
  let r₂ := afterFrame r₁
  let a₂ := firstFrame r₂
  let b₁ := afterFrame r₂
  !(decide (decodeNat (colF a₁) = decodeNat []) &&
      decide (decodeNat (colF a₂) = decodeNat []) &&
      decide (decodeNat (colF b₁) = decodeNat (bitEncode (1 : ℕ))) &&
      decide (decodeNat (colF b₂) = decodeNat (bitEncode (1 : ℕ))) &&
      decide (decodeNat (rnk a₁) < decodeNat (rnk a₂)) &&
      decide (decodeNat (rnk b₁) < decodeNat (rnk b₂)) &&
      adjRaw E (vtx a₁) (vtx b₁) && adjRaw E (vtx a₁) (vtx b₂) &&
      adjRaw E (vtx a₂) (vtx b₁)) ||
    adjRaw E (vtx a₂) (vtx b₂)

private def gamma3Raw (ctx b₁ : Bits) : Bool :=
  let O := firstFrame ctx
  let r₁ := afterFrame ctx
  let E := firstFrame r₁
  let r₂ := afterFrame r₁
  let a₁ := firstFrame r₂
  let a₂ := afterFrame r₂
  allF gamma4Raw (delimit E ++ (delimit a₁ ++ (delimit a₂ ++ b₁))) O

private def gamma2Raw (ctx a₂ : Bits) : Bool :=
  let O := firstFrame ctx
  let r₁ := afterFrame ctx
  let E := firstFrame r₁
  let a₁ := afterFrame r₁
  allF gamma3Raw (delimit O ++ (delimit E ++ (delimit a₁ ++ a₂))) O

private def gamma1Raw (ctx a₁ : Bits) : Bool :=
  let O := firstFrame ctx
  let E := afterFrame ctx
  allF gamma2Raw (delimit O ++ (delimit E ++ a₁)) O

private def pathStepRaw (ctx a b : Bits) : Bool :=
  decide (decodeNat b = decodeNat (firstFrame ctx)) || adjRaw (afterFrame ctx) a b

private def checkFields (N E C P O : Bits) : Bool :=
  decide (decodeNat [] < decodeNat N) &&
    gcCheck (delimit N ++ (delimit E ++ bitEncode (2 : ℕ))) C &&
    rangeKeyCheck N O (delimit N ++ (delimit [] ++ [])) &&
    allF rowCheckRaw (delimit E ++ O) O &&
    allF gamma1Raw (delimit O ++ E) O &&
    frameCountEq N P &&
    allF (fun b v => decide (decodeNat v < decodeNat b)) N P &&
    allF (fun ps a => anyF (fun u v => decide (decodeNat u = decodeNat v)) (vtx a) ps) P O &&
    all2 pathStepRaw (delimit N ++ E) P (afterFrame P ++ delimit N)

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let r := afterFrame w
  (bitDecode (α := HamiltonianPathUndirectedInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    checkFields (firstFrame x) (afterFrame x) (firstFrame w) (firstFrame r) (afterFrame r)

private theorem verify_eq {x w : Bits} {n : ℕ} {E C : Pairs} {P : List ℕ} {O : Rows}
    (hx : bitDecode x = some ((n, E) : HamiltonianPathUndirectedInstance))
    (hw : bitDecode w = some ((C, P, O) : Certificate)) :
    verify (x, w) = accepts n E C P O := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hC, hr⟩ := decode_pair_fields hw
  obtain ⟨hP, hO⟩ := decode_pair_fields hr
  have hn := Option.some.inj hN
  have h2 : decodeNat (bitEncode (2 : ℕ)) = 2 := Option.some.inj (bitDecode_bitEncode (2 : ℕ))
  have h00 : bitDecode (α := ℕ × ℕ) (delimit []) = some (0, 0) := by
    rw [← List.append_nil (delimit []),
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  have hterm : bitDecode (α := ℕ × ℕ × ℕ) (delimit (firstFrame x) ++ (delimit [] ++ [])) =
      some (n, 0, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hN, h00]
  have hord := rangeKeyCheck_eq (key := Prod.fst) (fun h => (decode_row_fields h).1)
    hN hO hterm rfl
  have hrow : allF rowCheckRaw (delimit (afterFrame x) ++ afterFrame (afterFrame w))
      (afterFrame (afterFrame w)) =
      O.all fun a => decide (a.2.2 < 2) && O.all (pairCheck E a) := by
    refine allF_decode hO fun a u ha => ?_
    obtain ⟨ha1, ha2, ha3⟩ := decode_row_fields ha
    simp only [rowCheckRaw, firstFrame_delimit, afterFrame_delimit, ha3, h2]
    congr 1
    refine allF_decode hO fun b v hb => ?_
    obtain ⟨hb1, hb2, hb3⟩ := decode_row_fields hb
    simp [pairCheckRaw, pairCheck, adjRaw_eq hE, ha1, ha2, ha3, hb1, hb2, hb3]
  have hgam : allF gamma1Raw (delimit (afterFrame (afterFrame w)) ++ afterFrame x)
      (afterFrame (afterFrame w)) =
      O.all fun a₁ => O.all fun a₂ => O.all fun b₁ => O.all fun b₂ =>
        gammaStep E a₁ a₂ b₁ b₂ := by
    refine allF_decode hO fun a₁ u₁ hu₁ => ?_
    obtain ⟨hu11, hu12, hu13⟩ := decode_row_fields hu₁
    simp only [gamma1Raw, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hO fun a₂ u₂ hu₂ => ?_
    obtain ⟨hu21, hu22, hu23⟩ := decode_row_fields hu₂
    simp only [gamma2Raw, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hO fun b₁ v₁ hv₁ => ?_
    obtain ⟨hv11, hv12, hv13⟩ := decode_row_fields hv₁
    simp only [gamma3Raw, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hO fun b₂ v₂ hv₂ => ?_
    obtain ⟨hv21, hv22, hv23⟩ := decode_row_fields hv₂
    simp [gamma4Raw, gammaStep, adjRaw_eq hE, show decodeNat [] = 0 from rfl,
      hu11, hu12, hu13, hu21, hu22, hu23, hv11, hv12, hv13, hv21, hv22, hv23]
  have hPlt : allF (fun b v => decide (decodeNat v < decodeNat b)) (firstFrame x)
      (firstFrame (afterFrame w)) = P.all fun v => decide (v < n) := by
    refine allF_decode hP fun v a ha => ?_
    rw [Option.some.inj ha, hn]
  have hPcov : allF (fun ps a => anyF (fun u v => decide (decodeNat u = decodeNat v)) (vtx a) ps)
      (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) =
      O.all fun a => P.any fun v => decide (a.1 = v) := by
    refine allF_decode hO fun a u ha => ?_
    refine anyF_decode hP fun v b hb => ?_
    rw [(decode_row_fields ha).1, Option.some.inj hb]
  have hNsing : bitDecode (α := List ℕ) (delimit (firstFrame x)) = some [n] := by
    rw [← List.append_nil (delimit (firstFrame x)), decode_list_delimit, hN]
    rfl
  have hPchain : all2 pathStepRaw (delimit (firstFrame x) ++ afterFrame x)
      (firstFrame (afterFrame w))
      (afterFrame (firstFrame (afterFrame w)) ++ delimit (firstFrame x)) =
      (decide (P.length = (P.tail ++ [n]).length) &&
        (P.zip (P.tail ++ [n])).all fun q => decide (q.2 = n) || adjList E q.1 q.2) := by
    refine all2_decode (P := pathStepRaw) (Q := fun u v => decide (v = n) || adjList E u v)
      hP (bitDecode_append_and_afterFrame hP hNsing).2 fun a b u v ha hb => ?_
    simp [pathStepRaw, adjRaw_eq hE, hn, Option.some.inj ha, Option.some.inj hb]
  have hgc : gcCheck (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode (2 : ℕ)))
      (firstFrame w) = ok n 2 E C := by
    have h2d : bitDecode (α := ℕ) (encodeNat 2) = some 2 := bitDecode_bitEncode (2 : ℕ)
    simp [gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, hN, hE, h2d, hC]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields,
    show decodeNat [] = 0 from rfl, hn, hgc, hord, hrow, hgam,
    frameCountEq_decode hP, hPlt, hPcov, hPchain, accepts]
  by_cases hpos : 0 < n
  · by_cases hlen : P.length = n
    · have hsub : n - 1 + 1 = n := by omega
      simp [hpos, hlen, hsub]
    · simp [hpos, hlen]
  · simp [hpos]

private theorem polyVtx : IsPolyTime vtx := polyFirstFrame
private theorem polyRnk : IsPolyTime rnk := polyAfterFrame.comp polyFirstFrame
private theorem polyColF : IsPolyTime colF := polyAfterFrame.comp polyAfterFrame

private theorem polyEdgeIn {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => edgeIn (E s) (a s) (b s) := by
  unfold edgeIn
  refine polyAnyF ?_ (polyPack ha hb) hE
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyAdjRaw {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => adjRaw (E s) (a s) (b s) :=
  combine Bool.and (polyNotB (polyNatEq ha hb))
    (combine Bool.or (polyEdgeIn hE ha hb) (polyEdgeIn hE hb ha))

private theorem polyRowCheck : IsPolyTime fun s => rowCheckRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hp : IsPolyTime fun s => pairCheckRaw (firstFrame s) (afterFrame s) := by
    have a := f.comp f
    have e := f.comp r
    have h1 := combine Bool.or
      (polyNotB (combine Bool.and (polyNotB (polyNatEq (a.comp polyVtx) (r.comp polyVtx)))
        (polyNatEq (a.comp polyColF) (r.comp polyColF))))
      (polyNotB (polyNatEq (a.comp polyRnk) (r.comp polyRnk)))
    have h2 := combine Bool.or (polyNotB (polyAdjRaw e (a.comp polyVtx) (r.comp polyVtx)))
      (polyNotB (polyNatEq (a.comp polyColF) (r.comp polyColF)))
    exact combine Bool.and h1 h2
  exact combine Bool.and (polyNatLt (r.comp polyColF) (polyConst (bitEncode (2 : ℕ))))
    (polyAllF hp (polyPack r (f.comp f)) (f.comp r))

private theorem polyGamma1 : IsPolyTime fun s => gamma1Raw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have h4 : IsPolyTime fun s => gamma4Raw (firstFrame s) (afterFrame s) := by
    have E := f.comp f
    have r₁ := f.comp r
    have a₁ := r₁.comp f
    have r₂ := r₁.comp r
    have a₂ := r₂.comp f
    have b₁ := r₂.comp r
    have b₂ := r
    have c1 := polyNatEq (a₁.comp polyColF) (polyConst [])
    have c2 := polyNatEq (a₂.comp polyColF) (polyConst [])
    have c3 := polyNatEq (b₁.comp polyColF) (polyConst (bitEncode (1 : ℕ)))
    have c4 := polyNatEq (b₂.comp polyColF) (polyConst (bitEncode (1 : ℕ)))
    have r1 := polyNatLt (a₁.comp polyRnk) (a₂.comp polyRnk)
    have r2 := polyNatLt (b₁.comp polyRnk) (b₂.comp polyRnk)
    have e1 := polyAdjRaw E (a₁.comp polyVtx) (b₁.comp polyVtx)
    have e2 := polyAdjRaw E (a₁.comp polyVtx) (b₂.comp polyVtx)
    have e3 := polyAdjRaw E (a₂.comp polyVtx) (b₁.comp polyVtx)
    have e4 := polyAdjRaw E (a₂.comp polyVtx) (b₂.comp polyVtx)
    have prem := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and c1 c2) c3) c4)
        r1) r2) e1) e2) e3
    exact combine Bool.or (polyNotB prem) e4
  have h3 : IsPolyTime fun s => gamma3Raw (firstFrame s) (afterFrame s) := by
    have O := f.comp f
    have r₁ := f.comp r
    have E := r₁.comp f
    have r₂ := r₁.comp r
    have a₁ := r₂.comp f
    have a₂ := r₂.comp r
    exact polyAllF h4 (polyPack E (polyPack a₁ (polyPack a₂ r))) O
  have h2 : IsPolyTime fun s => gamma2Raw (firstFrame s) (afterFrame s) := by
    have O := f.comp f
    have r₁ := f.comp r
    have E := r₁.comp f
    have a₁ := r₁.comp r
    exact polyAllF h3 (polyPack O (polyPack E (polyPack a₁ r))) O
  exact polyAllF h2 (polyPack (f.comp f) (polyPack (f.comp r) r)) (f.comp f)

private theorem polyCheckFields {N E C P O : Bits → Bits}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hC : IsPolyTime C)
    (hP : IsPolyTime P) (hO : IsPolyTime O) :
    IsPolyTime fun s => checkFields (N s) (E s) (C s) (P s) (O s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have h1 := polyNatLt (polyConst []) hN
  have h2 := (polyPair (polyPack hN (polyPack hE (polyConst (bitEncode (2 : ℕ))))) hC).comp
    isPolyTime_gcCheck
  have h3 := polyRangeKeyCheck hN hO (polyPack hN (polyConst (delimit [] ++ [])))
  have h4 := polyAllF polyRowCheck (polyPack hE hO) hO
  have h5 := polyAllF polyGamma1 (polyPack hO hE) hO
  have h6 := polyFrameCountEq hN hP
  have h7 := polyAllF (P := fun b v => decide (decodeNat v < decodeNat b)) (polyNatLt r f) hN hP
  have h8 : IsPolyTime fun s =>
      allF (fun ps a => anyF (fun u v => decide (decodeNat u = decodeNat v)) (vtx a) ps)
        (P s) (O s) := by
    refine polyAllF ?_ hP hO
    exact polyAnyF (polyNatEq f r) (r.comp polyVtx) f
  have h9 : IsPolyTime fun s =>
      all2 pathStepRaw (delimit (N s) ++ E s) (P s) (afterFrame (P s) ++ delimit (N s)) := by
    refine polyAll2 ?_ (polyPack hN hE) hP (polyAppend (hP.comp r) (hN.comp polyDelimit))
    exact combine Bool.or (polyNatEq (r.comp r) (f.comp f))
      (polyAdjRaw (f.comp r) (r.comp f) (r.comp r))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4) h5) h6) h7) h8) h9

private theorem polyVerify : IsPolyTime verify := by
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have rows := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  apply isPolyTime_decodeVerify
    (checkRaw := fun x w =>
      let r := afterFrame w
      checkFields (firstFrame x) (afterFrame x) (firstFrame w) (firstFrame r) (afterFrame r))
    (polyDecodable_prod polyDecodable_nat pairs)
    (polyDecodable_prod pairs (polyDecodable_prod (polyDecodable_list polyDecodable_nat) rows))
  intro _ _ hx hw
  have hr := hw.comp polyAfterFrame
  exact polyCheckFields (hx.comp polyFirstFrame) (hx.comp polyAfterFrame) (hw.comp polyFirstFrame)
    (hr.comp polyFirstFrame) (hr.comp polyAfterFrame)

/-- **HAMILTONIAN PATH on chordal bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianPathChordalBipartite_mem_NP :
    hamiltonianPathChordalBipartiteDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 250 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathChordalBipartiteDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [hamiltonianPathChordalBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, P, O, hacc, hlen⟩ := accepts_complete hx hw hf
      exact ⟨bitEncode (C, P, O), by simpa using hlen,
        (verify_eq hx (bitDecode_bitEncode (C, P, O))).trans hacc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨C, P, O⟩ := c
        exact accepts_sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite

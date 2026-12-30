/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ListRecovery
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# List recovery and relaxed generalized Singleton bounds

* `isListRecoverable_iff_disagreements`: list recovery counted by the coordinates at which a
  codeword leaves the lists.
* `isListRecoverable_one_iff_isListDecodable`: list recovery with lists of size one is list
  decoding.
* `relaxedSingletonRadius`, `AttainsRelaxedSingletonBound`: the relaxed generalized Singleton
  radius and bound.
* `tendsto_relaxedSingletonRadius`: as the folding parameter grows, the relaxed radius tends to
  the generalized Singleton radius.
-/

public section

namespace Cslib.CodingTheory

open Finset Filter Topology
open MathlibExt.Combinatorics.Coding.ListDecoding (IsListDecodable)

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- **List recovery counted by disagreements.** A code $C$ of length $n$ over an alphabet
$\Sigma$ is $(\rho, \ell, L)$-list recoverable exactly when, for all sets
$S_1, \dots, S_n \subseteq \Sigma$ of at most $\ell$ symbols each, at most $L$ codewords $c$
satisfy $|\{i : c_i \notin S_i\}| \le \rho n$. The library's list recovery counts instead the
codewords with $|\{i : c_i \in S_i\}| \ge (1 - \rho) n$; the two counts agree.

Source: derived here from the repository page [List recovery and relaxed generalized Singleton
bounds](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/folded-reed-solomon-and-multiplicity-codes/list-recovery-of-folded-codes.md). -/
theorem isListRecoverable_iff_disagreements (C : Finset (Fin n → α)) (ρ : ℝ)
    (ℓ L : ℕ) :
    IsListRecoverable C ρ ℓ L ↔ ∀ S : Fin n → Finset α, (∀ i, (S i).card ≤ ℓ) →
      (C.filter fun c => ((univ.filter fun i => c i ∉ S i).card : ℝ) ≤ ρ * n).card ≤ L := by
  refine forall_congr' fun S => imp_congr_right fun _ => ?_
  have h (c : Fin n → α) : (1 - ρ) * (Fintype.card (Fin n) : ℝ) ≤
      ((univ.filter fun i => c i ∈ S i).card : ℝ) ↔
      ((univ.filter fun i => c i ∉ S i).card : ℝ) ≤ ρ * n := by
    have hc : (univ.filter fun i => c i ∉ S i).card + (univ.filter fun i => c i ∈ S i).card =
        n := by
      rw [add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    have hc : ((univ.filter fun i => c i ∉ S i).card : ℝ) +
        ((univ.filter fun i => c i ∈ S i).card : ℝ) = n := by
      exact_mod_cast hc
    rw [Fintype.card_fin]
    constructor <;> intro h' <;> linarith
  simp only [h]

/-- **List recovery with lists of size one is list decoding.** For a real number $\rho \ge 0$, a
code $C$ of length $n$ is $(\rho, 1, L)$-list recoverable exactly when it is $(\rho, L)$-list
decodable: every Hamming ball of radius $\rho n$, that is of radius $\lfloor \rho n \rfloor$,
contains at most $L$ codewords.

Source: derived here from the repository page [List recovery and relaxed generalized Singleton
bounds](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/folded-reed-solomon-and-multiplicity-codes/list-recovery-of-folded-codes.md). -/
theorem isListRecoverable_one_iff_isListDecodable (C : Finset (Fin n → α)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (L : ℕ) :
    IsListRecoverable C ρ 1 L ↔ IsListDecodable C ⌊ρ * n⌋₊ L := by
  have hball (y c : Fin n → α) :
      hammingDist y c ≤ ⌊ρ * n⌋₊ ↔ (hammingDist y c : ℝ) ≤ ρ * n :=
    Nat.le_floor_iff (mul_nonneg hρ (Nat.cast_nonneg n))
  rw [isListRecoverable_iff_disagreements]
  constructor
  · intro h y
    refine le_of_eq_of_le (congrArg card (filter_congr fun c _ => ?_))
      (h (fun i => {y i}) fun i => (card_singleton (y i)).le)
    rw [hball]
    have hd : hammingDist y c = (univ.filter fun i => c i ∉ ({y i} : Finset α)).card := by
      simp only [hammingDist, mem_singleton, ne_comm]
    rw [hd]
  · intro h S hS
    rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, -⟩
    · simp
    classical
    let y : Fin n → α := fun i => if hi : (S i).Nonempty then hi.choose else c₀ i
    refine (card_le_card fun c hc => ?_).trans (h y)
    rw [mem_filter] at hc ⊢
    refine ⟨hc.1, (hball y c).mpr (le_trans ?_ hc.2)⟩
    have hsub : (univ.filter fun i => y i ≠ c i) ⊆ univ.filter fun i => c i ∉ S i := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      intro hci
      have hne : (S i).Nonempty := ⟨c i, hci⟩
      have hy : y i = hne.choose := by simp [y, hne]
      exact hi (hy ▸ card_le_one.mp (hS i) _ hne.choose_spec _ hci)
    exact_mod_cast card_le_card hsub

/-- **Relaxed generalized Singleton radius.** For a folding parameter $s$, a list size $L$ with
$1 \le L \le s$ and a real number $R$, the number
$\frac{L}{L+1}\left(1 - \frac{sR}{s - L + 1}\right)$.

Source: as defined on the repository page [List recovery and relaxed generalized Singleton
bounds](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/folded-reed-solomon-and-multiplicity-codes/list-recovery-of-folded-codes.md),
which credits [Yeyuan Chen, Zihan Zhang, *Explicit folded Reed-Solomon and multiplicity codes
achieve relaxed generalized Singleton bounds* (arXiv:2408.15925)][chen2025explicit] (not read;
unverified). -/
noncomputable def relaxedSingletonRadius (s : ℕ) (L : Set.Icc 1 s) (R : ℝ) : ℝ :=
  ((L : ℕ) : ℝ) / ((L : ℕ) + 1) * (1 - s * R / (s - (L : ℕ) + 1))

/-- **Relaxed generalized Singleton radius, unfolded.** For a folding parameter $s$, a list size
$L$ with $1 \le L \le s$ and a real number $R$, the relaxed generalized Singleton radius is
$\frac{L}{L+1}\left(1 - \frac{sR}{s - L + 1}\right)$.

Source: derived here. -/
theorem relaxedSingletonRadius_def (s : ℕ) (L : Set.Icc 1 s) (R : ℝ) :
    relaxedSingletonRadius s L R =
      ((L : ℕ) : ℝ) / ((L : ℕ) + 1) * (1 - s * R / (s - (L : ℕ) + 1)) := by
  unfold relaxedSingletonRadius
  rfl

/-- **Relaxed generalized Singleton bound.** Let $F$ be an alphabet, such as a finite field
$\mathbb{F}_q$, and let $C$ be a code of length $n$ over the alphabet $F^s$, built from polynomials
of degree less than $k$, so that its rate $R$ satisfies $k = Rsn$. For a list size $L$ with
$1 \le L \le s$, the code attains the relaxed generalized Singleton bound for $L$ if $C$ is
$(\rho, L)$-list decodable for $\rho = \frac{L}{L+1}\left(1 - \frac{sR}{s - L + 1}\right)$: every
Hamming ball of radius $\rho n$ contains at most $L$ codewords.

This reading is introduced here: the degree bound $k$ is a parameter, and the definition does
not check that $C$ is built from polynomials of degree less than $k$; the rate is $R = k/(sn)$,
with $R = 0$ when $sn = 0$; and the radius $\rho n$ is the whole number $\lfloor \rho n \rfloor$,
which is $0$ when $\rho n < 0$.

Source: as defined on the repository page [List recovery and relaxed generalized Singleton
bounds](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/folded-reed-solomon-and-multiplicity-codes/list-recovery-of-folded-codes.md),
which credits [Yeyuan Chen, Zihan Zhang, *Explicit folded Reed-Solomon and multiplicity codes
achieve relaxed generalized Singleton bounds* (arXiv:2408.15925)][chen2025explicit] (not read;
unverified). -/
def AttainsRelaxedSingletonBound {F : Type*} [DecidableEq F] {s : ℕ}
    (C : Finset (Fin n → Fin s → F)) (k : ℕ) (L : Set.Icc 1 s) : Prop :=
  IsListDecodable C ⌊relaxedSingletonRadius s L ((k : ℝ) / (s * n)) * n⌋₊ L

/-- **Relaxed generalized Singleton bound, unfolded.** Let $F$ be an alphabet, $C$ a code of
length $n$ over the alphabet $F^s$, $k$ a degree bound and $L$ a list size with
$1 \le L \le s$, and let $\rho$ be the relaxed generalized Singleton radius for $s$, $L$ and the
rate $R = k/(sn)$, with $R = 0$ when $sn = 0$. Then $C$ attains the relaxed generalized Singleton
bound for $L$ exactly when every Hamming ball of radius $\lfloor \rho n \rfloor$ (which is $0$
when $\rho n < 0$) contains at most $L$ codewords of $C$.

Source: derived here. -/
theorem attainsRelaxedSingletonBound_iff {F : Type*} [DecidableEq F] {s : ℕ}
    (C : Finset (Fin n → Fin s → F)) (k : ℕ) (L : Set.Icc 1 s) :
    AttainsRelaxedSingletonBound C k L ↔
      IsListDecodable C ⌊relaxedSingletonRadius s L ((k : ℝ) / (s * n)) * n⌋₊ L := Iff.rfl

/-- **The relaxed radius tends to the generalized Singleton radius.** For a fixed list size
$L \ge 1$ and a fixed real number $R$, the relaxed generalized Singleton radius
$\frac{L}{L+1}\left(1 - \frac{sR}{s - L + 1}\right)$ tends to the generalized Singleton radius
$\frac{L}{L+1}(1 - R)$ as the folding parameter $s \ge L$ tends to infinity.

Source: derived here from the repository page [List recovery and relaxed generalized Singleton
bounds](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/folded-reed-solomon-and-multiplicity-codes/list-recovery-of-folded-codes.md). -/
theorem tendsto_relaxedSingletonRadius (L : ℕ) (hL : 1 ≤ L) (R : ℝ) :
    Tendsto (fun s : Set.Ici L => relaxedSingletonRadius s ⟨L, hL, s.2⟩ R) atTop
      (𝓝 ((L : ℝ) / (L + 1) * (1 - R))) := by
  have h := tendsto_natCast_div_add_atTop (1 - L : ℝ)
  have h' := ((h.const_mul R).const_sub 1).const_mul ((L : ℝ) / (L + 1))
  rw [mul_one] at h'
  have hs : Tendsto (fun s : Set.Ici L => (s : ℕ)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => h) fun b =>
      ⟨⟨max b L, le_max_right b L⟩, le_max_left b L⟩
  refine (h'.comp hs).congr fun s => ?_
  rw [Function.comp_apply, relaxedSingletonRadius_def]
  ring_nf

end Cslib.CodingTheory

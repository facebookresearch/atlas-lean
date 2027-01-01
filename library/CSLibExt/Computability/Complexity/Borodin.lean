/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Borodin.Internal.SpaceBoundedCircuits
public import CSLibExt.Computability.Complexity.NCPoly
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeFromSpace

/-!
# Borodin's simulations between space and circuit depth, and Savitch's theorem

For every space-constructible `s` that is at least logarithmic, space-uniform bounded fan-in
circuits of depth `O(s)` and size `2 ^ O(s)` decide languages in deterministic space `O(s)`, and
nondeterministic space `O(s)` is decided by such circuits of depth `O(s ^ 2)`; a decision problem
belongs to `NC(poly)` exactly when it belongs to `PSPACE` (`borodin`). Space constructibility,
uniformity and the class of languages of uniform circuits of a given depth are
`IsSpaceConstructible`, `SpaceUniformCircuitFamily` and `UniformSpaceDepth`.

The two simulations together give Savitch's theorem, that nondeterministic space `O(s)` is contained
in deterministic space `O(s ^ 2)` (`Cslib.Complexity.Savitch.NSPACE_subset_DSPACE_sq`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.BorodinWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding

/-- Space constructibility in its function-computation form: a finite-state
binary multi-tape machine computes the binary encoding of `s n` from `1^n`,
halts, and uses at most `c₁ * s n + c₂` work-tape cells. -/
def IsSpaceConstructible (s : ℕ → ℕ) : Prop :=
  ∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
    (tm : _root_.Turing.MultiTapeTM k Bool State),
    ∀ n, tm.Computes (List.replicate n true) (bitEncode (s n)) ∧
      tm.RunsInSpace (List.replicate n true) (c₁ * s n + c₂)

/-- Gate-query uniformity in space `O(s(n))`. One finite-state binary
multi-tape machine computes the gate count from `1^n`; another computes the
`acGateToPair` code of gate `j` from the canonical encoding of `(1^n, j)`.
For a mod gate the code is `(5, [])`, regardless of its modulus or references.
Both halt on the indicated queries. Space is measured in the original `n`,
including for gate queries, and excludes the input and output tapes. -/
def SpaceUniformCircuitFamily (s : ℕ → ℕ)
    (C : (n : ℕ) → List (ACGate n)) : Prop :=
  (∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
    (tm : _root_.Turing.MultiTapeTM k Bool State),
    ∀ n, tm.Computes (List.replicate n true) (bitEncode (C n).length) ∧
      tm.RunsInSpace (List.replicate n true) (c₁ * s n + c₂)) ∧
  ∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
    (tm : _root_.Turing.MultiTapeTM k Bool State),
    ∀ n j (hj : j < (C n).length),
      tm.Computes (bitEncode ((List.replicate n true, j) : List Bool × ℕ))
        (bitEncode (acGateToPair ((C n)[j]'hj))) ∧
      tm.RunsInSpace (bitEncode ((List.replicate n true, j) : List Bool × ℕ))
        (c₁ * s n + c₂)

/-- Languages decided by `O(s(n))`-space-uniform bounded-fan-in Boolean
circuits of depth `O(d(n))` and size `2^(O(s(n)))`. Gates reference only
strictly earlier gates; the basis is constants, inputs, NOT, AND and OR,
with AND/OR fan-in at most two. The last gate is the output. All constants
are independent of the input length. -/
def UniformSpaceDepth (s d : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (a b c e : ℕ) (C : (n : ℕ) → List (ACGate n)),
    SpaceUniformCircuitFamily s C ∧
    ∀ n, WellFormedCircuit (C n) ∧ IsModFree (C n) ∧ IsFanInLeTwo (C n) ∧
      (C n).length ≤ 2 ^ (a * s n + b) ∧
      circuitDepth (C n) ≤ c * d n + e ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L ↔
          (circuitEval (C n) (fun i => x.getD (i : ℕ) false)).getLast? = some true)}

section Parts

open Cslib.Turing.MultiTapeTM Cslib.Turing.MultiTapeTM.StackProgram
open Cslib.Complexity.CircuitEvaluator Cslib.Complexity.ConfigurationWords
open Cslib.Complexity.ReachabilityCircuit Cslib.Complexity.CircuitGenerator
open Cslib.Complexity.SpaceBoundedCircuits

/-! ### From circuits to space -/

/- A language decided by circuits whose number of gates and gates are computed by two machines is
decided in space linear in the space of the machines, the number of bits of a gate index and the
depth. -/
private theorem mem_DSPACE_of_circuits {k₁ k₂ : ℕ} {Q₁ Q₂ : Type} [Finite Q₁] [Finite Q₂]
    (tm₁ : _root_.Turing.MultiTapeTM k₁ Bool Q₁) (tm₂ : _root_.Turing.MultiTapeTM k₂ Bool Q₂)
    {L : Set (List Bool)} {C : (n : ℕ) → List (ACGate n)} {M s₁ s₂ D : ℕ → ℕ}
    (hgood : ∀ n, Good (C n) (M n)) (hdesc : ∀ n, Describes tm₂ (C n) (s₂ n))
    (hcount : ∀ n, ∃ w, tm₁.Computes (List.replicate n true) w ∧
      Computability.decodeNat w = (C n).length)
    (hs₁ : ∀ n, tm₁.RunsInSpace (List.replicate n true) (s₁ n))
    (hD : ∀ n, circuitDepth (C n) ≤ D n)
    (hL : ∀ x : List Bool, x ∈ L ↔
      (circuitEval (C x.length) fun i => x.getD (i : ℕ) false).getLast? = some true) :
    L ∈ DSPACE fun n => M n + s₁ n + s₂ n + D n + 1 := by
  obtain ⟨c, k, State, hfin, tm, h⟩ := exists_evaluator tm₁ tm₂
  have key := fun x : List Bool => h x (C x.length) (M x.length) (s₁ x.length) (s₂ x.length)
    (D x.length) (hgood _) (hdesc _) (hcount _) (hs₁ _) (hD _)
  obtain ⟨a, b, ht⟩ := exists_exponential_time_bound tm
  refine mem_DSPACE_iff.mpr ⟨c, 0, k, State, hfin, tm, fun x => ?_, fun x => (key x).2,
    fun n => (n + 2) * a * 2 ^ (b * (c * (M n + s₁ n + s₂ n + D n + 1))), fun x => ?_⟩
  · have h1 := (key x).1
    have h2 : decide ((circuitEval (C x.length) fun i => x.getD (i : ℕ) false).getLast? =
        some true) = _root_.Turing.MultiTapeTM.indicator L x := by
      unfold _root_.Turing.MultiTapeTM.indicator
      by_cases hx : x ∈ L
      · rw [ite_eq_left hx]
        exact decide_eq_true ((hL x).mp hx)
      · rw [ite_eq_right hx]
        exact decide_eq_false fun h => hx ((hL x).mpr h)
    rwa [h2] at h1
  · obtain ⟨u, hu, -⟩ := (key x).1
    exact ht x _ (key x).2 ⟨u, hu⟩

/- An input length is below `2 ^ (s n + 1)` if `s` is at least logarithmic. -/
private lemma lt_two_pow_of_log_le {s : ℕ → ℕ} (hlog : ∀ n, Nat.log 2 n ≤ s n) (n : ℕ) :
    n < 2 ^ (s n + 1) :=
  (Nat.lt_pow_succ_log_self (by omega) n).trans_le
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (hlog n)))

/- **Uniform circuits of depth `O(s)` are evaluated in space `O(s)`.** -/
private theorem uniformSpaceDepth_subset_DSPACE {s : ℕ → ℕ} (hlog : ∀ n, Nat.log 2 n ≤ s n) :
    UniformSpaceDepth s s ⊆ DSPACE s := by
  rintro L ⟨a, b, c, e, C, ⟨⟨c₁, c₂, k₁, Q₁, hQ₁, tm₁, h₁⟩, ⟨d₁, d₂, k₂, Q₂, hQ₂, tm₂, h₂⟩⟩, hC⟩
  have key := mem_DSPACE_of_circuits tm₁ tm₂ (L := L) (C := C)
    (M := fun n => a * s n + b + s n + 1) (s₁ := fun n => c₁ * s n + c₂)
    (s₂ := fun n => d₁ * s n + d₂) (D := fun n => c * s n + e)
    (fun n => {
      wf := (hC n).1
      modFree := (hC n).2.1
      fanIn := (hC n).2.2.1
      length_le := (hC n).2.2.2.1.trans (Nat.pow_le_pow_right (by omega) (by omega))
      input_le := (lt_two_pow_of_log_le hlog n).le.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      one_le := by omega })
    (fun n j hj => ⟨_, by rw [← bitEncode_eq_pword]; exact (h₂ n j hj).1, bitDecode_bitEncode _,
      by rw [← bitEncode_eq_pword]; exact (h₂ n j hj).2⟩)
    (fun n => ⟨_, (h₁ n).1, Computability.decode_encodeNat _⟩) (fun n => (h₁ n).2)
    (fun n => (hC n).2.2.2.2.1) (fun x => (hC x.length).2.2.2.2.2 x rfl)
  refine DSPACE_mono (a + 1 + c₁ + d₁ + c) (b + 1 + c₂ + d₂ + e + 1) (fun n => le_of_eq ?_) key
  ring

/-! ### From space to circuits -/

/- An upper bound for the depth of the circuits for a linear space bound. -/
private lemma depth_le (α β s : ℕ) :
    1 + (α * s + β) * (α * s + β + 1) ≤ (2 * α ^ 2 + α) * s ^ 2 + (2 * β ^ 2 + β + 1) := by
  have h1 : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  have h2 : α * s ≤ α * s ^ 2 := Nat.mul_le_mul_left α h1
  have h3 : 2 * (α * s) * β ≤ (α * s) ^ 2 + β ^ 2 := two_mul_le_add_sq _ _
  calc 1 + (α * s + β) * (α * s + β + 1)
      = (α * s) ^ 2 + 2 * (α * s) * β + β ^ 2 + α * s + β + 1 := by ring
    _ ≤ (α * s) ^ 2 + ((α * s) ^ 2 + β ^ 2) + β ^ 2 + α * s ^ 2 + β + 1 := by omega
    _ = (2 * α ^ 2 + α) * s ^ 2 + (2 * β ^ 2 + β + 1) := by ring

/- The number of columns that is used for a machine in space `c₁ * s n + c₂` is large enough for
the input length in binary and for the cells on both sides of a head. -/
private lemma columns_large {s : ℕ → ℕ} (hlog : ∀ n, Nat.log 2 n ≤ s n) (c₁ c₂ n : ℕ) :
    (Computability.encodeNat n).length ≤ (2 * c₁ + 1) * s n + (2 * c₂ + 2) ∧
      2 * (c₁ * s n + c₂) < (2 * c₁ + 1) * s n + (2 * c₂ + 2) := by
  have h1 := length_encodeNat_le_iff.mpr (lt_two_pow_of_log_le hlog n)
  have h2 : (2 * c₁ + 1) * s n = 2 * (c₁ * s n) + s n := by ring
  omega

/- The length of the number of a gate. -/
private lemma length_encodeNat_gate_le {w j : ℕ} (hj : j < numGates w) :
    (Computability.encodeNat j).length ≤ 4 * w + 2 :=
  length_encodeNat_le_iff.mpr (hj.trans_le ((numGates_le w).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))

/- **Nondeterministic space `O(s)` is decided by uniform circuits of depth `O(s ^ 2)`.** -/
private theorem NSPACE_subset_uniformSpaceDepth {s : ℕ → ℕ} (hs : IsSpaceConstructible s)
    (hlog : ∀ n, Nat.log 2 n ≤ s n) :
    NSPACE s ⊆ UniformSpaceDepth s fun n => s n ^ 2 := by
  rintro L ⟨c₁, c₂, k, Q, hQ, ntm, hspace, hdec⟩
  obtain ⟨Λ⟩ := exists_layout ntm.q₀
  obtain ⟨e₁, e₂, k₁, Q₁, hQ₁, tm₁, h₁⟩ := hs
  have hℓ := columns_large hlog c₁ c₂
  set A := 2 * c₁ + 1
  set C := 2 * c₂ + 2
  set m := numTracks k
  have hw : ∀ n, Λ.width k (A * s n + C) = m * A * s n + (Λ.h₀ + m * C) := by
    intro n
    change Λ.h₀ + m * (A * s n + C) = _
    ring
  obtain ⟨a₁, b₁, k', State, hfin, tm, hcount, -⟩ := exists_count_machine h₁ Λ A C
  obtain ⟨a₂, b₂, k'', State', hfin', tm', hgate, -⟩ := exists_gate_machine h₁ Λ
    fun n => (hℓ n).1
  refine ⟨4 * (m * A), 4 * (Λ.h₀ + m * C) + 2, 2 * (m * A) ^ 2 + m * A,
    2 * (Λ.h₀ + m * C) ^ 2 + (Λ.h₀ + m * C) + 1, fun n => acceptCircuit Λ (A * s n + C) n,
    ⟨⟨a₁, b₁, k', State, hfin, tm, hcount⟩, ⟨a₂ * (1 + 4 * (m * A)),
      a₂ * (4 * (Λ.h₀ + m * C) + 2) + b₂, k'', State', hfin', tm', fun n j hj => ?_⟩⟩,
    fun n => ⟨wellFormed_acceptCircuit (hℓ n).1, isModFree_acceptCircuit (hℓ n).1,
      isFanInLeTwo_acceptCircuit (hℓ n).1, ?_, ?_, fun x hx => ?_⟩⟩
  · obtain ⟨h2, h3⟩ := hgate n (Computability.encodeNat j)
    rw [bitEncode_eq_pword]
    refine ⟨by rw [getElem_acceptCircuit]; exact h2, h3.mono ?_⟩
    have h4 := length_encodeNat_gate_le (by simpa using hj : j < numGates _)
    rw [hw n] at h4
    calc a₂ * (s n + (Computability.encodeNat j).length) + b₂
        ≤ a₂ * (s n + (4 * (m * A * s n + (Λ.h₀ + m * C)) + 2)) + b₂ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ = a₂ * (1 + 4 * (m * A)) * s n + (a₂ * (4 * (Λ.h₀ + m * C) + 2) + b₂) := by ring
  · rw [length_acceptCircuit]
    refine (numGates_le _).trans (Nat.pow_le_pow_right (by omega) (le_of_eq ?_))
    rw [hw n]
    ring
  · refine (circuitDepth_acceptCircuit_le (hℓ n).1).trans ?_
    rw [hw n]
    exact depth_le _ _ _
  · exact (hdec x).trans (acceptCircuit_iff (hℓ n).1 hx (S := c₁ * s n + c₂)
      (fun p => by rw [← hx]; exact hspace x p) (hℓ n).2).symm

/-! ### Polynomial bounds -/

/- A polynomial is bounded by a monomial up to a constant factor and a constant. -/
private lemma exists_eval_le (P : Polynomial ℕ) : ∃ c d, ∀ n, P.eval n ≤ c * n ^ d + c := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i, P.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Nat.mul_succ]
  refine Nat.mul_le_mul_left _ ?_
  have hi' : i ≤ P.natDegree := by have := Finset.mem_range.mp hi; omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (pow_le_one₀ (by omega) (by omega)).trans (Nat.le_add_left 1 _)
  · exact (Nat.pow_le_pow_right hn hi').trans (Nat.le_succ _)

/- A polynomial is bounded by `n ^ d + d` for some `d`. -/
private lemma exists_eval_le_pow_add (P : Polynomial ℕ) : ∃ d, ∀ n, P.eval n ≤ n ^ d + d := by
  obtain ⟨c, d, h⟩ := exists_eval_le P
  refine ⟨c + d + 1 + 2 * c, fun n => (h n).trans ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : n ^ d ≤ 1 := pow_le_one₀ (by omega) (by omega)
    have h2 : c * n ^ d ≤ c * 1 := Nat.mul_le_mul_left _ h1
    omega
  · have h1 : c ≤ n ^ c := (Nat.lt_pow_self (by omega)).le
    have h2 : c * n ^ d ≤ n ^ (c + d) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ h1
    have h3 : c ≤ n ^ (c + d) := h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h4 : n ^ (c + d) * 2 ≤ n ^ (c + d + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hn
    have h5 : n ^ (c + d + 1) ≤ n ^ (c + d + 1 + 2 * c) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ### Polynomial space -/

/- Deterministic space is contained in nondeterministic space. -/
private theorem DSPACE_subset_NSPACE (s : ℕ → ℕ) : DSPACE s ⊆ NSPACE s := by
  intro L hL
  obtain ⟨c₁, c₂, k, State, hS, tm, hd, hsp, -⟩ := mem_DSPACE_iff.mp hL
  refine ⟨c₁, c₂, k, State, hS, tm.toMultiTapeNTM, fun x p => hsp x p, fun x => ?_⟩
  obtain ⟨u, hu, ho⟩ := hd x
  constructor
  · intro hx
    refine ⟨_root_.Turing.MultiTapeNTM.ComputationPath.ofDeterministic tm x u, hu, ho.trans ?_⟩
    rw [_root_.Turing.MultiTapeTM.indicator, ite_eq_left hx]
  · rintro ⟨p, hp, hpo⟩
    rw [_root_.Turing.MultiTapeTM.computationPath_last_eq_runFrom] at hp hpo
    have h1 := computes_unique (tm := tm) ⟨u, hu, ho⟩ ⟨p.time, hp, hpo⟩
    by_contra hx
    rw [_root_.Turing.MultiTapeTM.indicator, ite_eq_right hx] at h1
    simp at h1

/- A function computed by a machine in polynomial space is polynomial-space computable. -/
private lemma polySpaceComputable_of_machine {k : ℕ} {State : Type} [Finite State]
    (tm : _root_.Turing.MultiTapeTM k Bool State) (P : Polynomial ℕ) {f : List Bool → List Bool}
    (h : ∀ x, tm.Computes x (f x) ∧ tm.RunsInSpace x (P.eval x.length)) :
    PolySpaceComputable f := by
  obtain ⟨d, hd⟩ := exists_eval_le_pow_add P
  obtain ⟨a, b, ht⟩ := exists_exponential_time_bound tm
  refine ⟨d, fun n => (n + 2) * a * 2 ^ (b * P.eval n), k, State, inferInstance, tm,
    fun x => ⟨(h x).1, ?_, (h x).2.mono (hd _)⟩⟩
  obtain ⟨u, hu, -⟩ := (h x).1
  exact ht x _ (h x).2 ⟨u, hu⟩

/- **NC(poly) is contained in PSPACE.** -/
private theorem mem_PSPACE_of_mem_NCPoly {L : DecisionProblem}
    (h : (langOf L, (langOf L)ᶜ) ∈ NCPoly) : L ∈ Cslib.Complexity.Classes.PSPACE := by
  obtain ⟨p, q, C, ⟨⟨size, ⟨d₁, t₁, k₁, Q₁, hQ₁, tm₁, h₁⟩, hsize⟩,
    ⟨desc, ⟨d₂, t₂, k₂, Q₂, hQ₂, tm₂, h₂⟩, hdesc⟩⟩, hC⟩ := h
  have key := mem_DSPACE_of_circuits tm₁ tm₂ (L := langOf L) (C := C)
    (M := fun n => p.eval n + n + 1) (s₁ := fun n => n ^ d₁ + d₁)
    (s₂ := fun n => (6 * n + 1 + p.eval n) ^ d₂ + d₂) (D := fun n => q.eval n)
    (fun n => {
      wf := (hC n).1
      modFree := (hC n).2.1
      fanIn := (hC n).2.2.1
      length_le := (hC n).2.2.2.1.trans (Nat.pow_le_pow_right (by omega) (by omega))
      input_le := (Nat.lt_two_pow_self (n := n)).le.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      one_le := by omega })
    (fun n j hj => ⟨desc (pword n (Computability.encodeNat j)), (h₂ _).1, by
      have := hdesc n j hj
      rwa [bitEncode_eq_pword] at this, (h₂ _).2.2.mono (by
        have h3 : (Computability.encodeNat j).length ≤ p.eval n :=
          length_encodeNat_le_iff.mpr (hj.trans_le (hC n).2.2.2.1)
        change (pword n (Computability.encodeNat j)).length ^ d₂ + d₂ ≤ _
        rw [length_pword]
        exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _)⟩)
    (fun n => ⟨size (List.replicate n true), (h₁ _).1, Option.some.inj (hsize n)⟩)
    (fun n => by
      have h3 := (h₁ (List.replicate n true)).2.2
      change tm₁.RunsInSpace _ ((List.replicate n true).length ^ d₁ + d₁) at h3
      rwa [List.length_replicate] at h3)
    (fun n => (hC n).2.2.2.2.1)
    (fun x => ⟨((hC x.length).2.2.2.2.2 x rfl).1, fun h3 => by
      by_contra h4
      exact ((hC x.length).2.2.2.2.2 x rfl).2 h4 h3⟩)
  obtain ⟨c, d, hP⟩ := exists_eval_le (p + Polynomial.X + 1 + (Polynomial.X ^ d₁ +
    Polynomial.C d₁) + ((6 * Polynomial.X + 1 + p) ^ d₂ + Polynomial.C d₂) + q + 1)
  refine Set.mem_iUnion.mpr ⟨d, DSPACE_mono c c (fun n => (le_of_eq ?_).trans (hP n)) key⟩
  simp

/- **PSPACE is contained in NC(poly).** -/
private theorem mem_NCPoly_of_mem_PSPACE {L : DecisionProblem}
    (h : L ∈ Cslib.Complexity.Classes.PSPACE) : (langOf L, (langOf L)ᶜ) ∈ NCPoly := by
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
  have h0 : langOf L ∈ DSPACE fun n => (n + 1) ^ (d + 1) := by
    refine DSPACE_mono 1 0 (fun n => ?_) hd
    have h1 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨c₁, c₂, k, Q, hQ, ntm, hspace, hdec⟩ := DSPACE_subset_NSPACE _ h0
  obtain ⟨Λ⟩ := exists_layout ntm.q₀
  obtain ⟨e₁, e₂, k₁, Q₁, hQ₁, tm₁, h₁⟩ := exists_power_machine (d + 1)
  have hlog : ∀ n, Nat.log 2 n ≤ (n + 1) ^ (d + 1) := fun n =>
    ((Nat.log_le_self 2 n).trans n.le_succ).trans (Nat.le_self_pow (by omega) _)
  have hℓ := columns_large hlog c₁ c₂
  set A := 2 * c₁ + 1
  set C := 2 * c₂ + 2
  set m := numTracks k
  obtain ⟨a₁, b₁, k', State, hfin, tm, hcount, hcount'⟩ :=
    exists_count_machine (s := fun n => (n + 1) ^ (d + 1)) h₁ Λ A C
  obtain ⟨a₂, b₂, k'', State', hfin', tm', hgate, hgate'⟩ :=
    exists_gate_machine (s := fun n => (n + 1) ^ (d + 1)) h₁ Λ fun n => (hℓ n).1
  set S : Polynomial ℕ := (Polynomial.X + 1) ^ (d + 1) with hSdef
  have hSe : ∀ n, S.eval n = (n + 1) ^ (d + 1) := fun n => by simp [hSdef]
  set W : Polynomial ℕ := Polynomial.C Λ.h₀ + Polynomial.C m * (Polynomial.C A * S +
    Polynomial.C C) with hW
  have hWe : ∀ n, W.eval n = Λ.width k (A * (n + 1) ^ (d + 1) + C) := fun n => by
    simp only [hW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hSe]
    rfl
  -- the two functions of the uniformity condition
  have hf₁ : ∀ x, ∃ y, tm.Computes x y ∧
      tm.RunsInSpace x ((Polynomial.C a₁ * S + Polynomial.C b₁).eval x.length) := by
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hSe]
    by_cases hx : ∃ n, x = List.replicate n true
    · obtain ⟨n, rfl⟩ := hx
      rw [List.length_replicate]
      exact ⟨_, hcount n⟩
    · have h2 := hcount' x fun n hn => hx ⟨n, hn⟩
      exact ⟨_, h2.1, h2.2.mono (Nat.le_add_left _ _)⟩
  have hf₂ : ∀ x, ∃ y, tm'.Computes x y ∧ tm'.RunsInSpace x
      ((Polynomial.C a₂ * (S + Polynomial.X) + Polynomial.C b₂).eval x.length) := by
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hSe]
    by_cases hx : ∃ n J, x = pword n J
    · obtain ⟨n, J, rfl⟩ := hx
      refine ⟨_, (hgate n J).1, (hgate n J).2.mono (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_left ?_ _) ?_)) _)⟩ <;>
        · rw [length_pword]
          omega
    · have h2 := hgate' x fun n J hn => hx ⟨n, J, hn⟩
      exact ⟨_, h2.1, h2.2.mono (Nat.le_add_left _ _)⟩
  choose f₁ hf₁ using hf₁
  choose f₂ hf₂ using hf₂
  refine ⟨4 * W + 2, 1 + W * (W + 1), fun n => acceptCircuit Λ (A * (n + 1) ^ (d + 1) + C) n,
    ⟨⟨f₁, polySpaceComputable_of_machine tm _ hf₁, fun n => ?_⟩,
      ⟨f₂, polySpaceComputable_of_machine tm' _ hf₂, fun n j hj => ?_⟩⟩,
    fun n => ⟨wellFormed_acceptCircuit (hℓ n).1, isModFree_acceptCircuit (hℓ n).1,
      isFanInLeTwo_acceptCircuit (hℓ n).1, ?_, ?_, fun x hx => ?_⟩⟩
  · rw [computes_unique (hf₁ _).1 (hcount n).1]
    exact bitDecode_bitEncode _
  · rw [bitEncode_eq_pword, computes_unique (hf₂ _).1 (hgate n _).1, bitDecode_bitEncode,
      getElem_acceptCircuit]
  · rw [length_acceptCircuit]
    refine (numGates_le _).trans (Nat.pow_le_pow_right (by omega) (le_of_eq ?_))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, hWe]
    ring
  · refine (circuitDepth_acceptCircuit_le (hℓ n).1).trans (le_of_eq ?_)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hWe]
  · have h2 := (hdec x).trans (acceptCircuit_iff (Λ := Λ) (hℓ n).1 hx
      (S := c₁ * (n + 1) ^ (d + 1) + c₂) (fun p => by rw [← hx]; exact hspace x p) (hℓ n).2).symm
    exact ⟨h2.mp, fun h3 h4 => h3 (h2.mpr h4)⟩

end Parts

-- The statement names its hypotheses `hs` and `hlog` as the wanted statement did. The proof uses
-- both; the linter only reports that nothing else in the statement refers to these names.
set_option linter.unusedVariables false in
/-- **Borodin's quantitative simulations and NC(poly) = PSPACE.** For every
space-constructible bound `s` at least logarithmic in the input length,
`O(s(n))`-space-uniform bounded-fan-in circuits of depth `O(s(n))` decide
languages in deterministic space `O(s(n))`, and nondeterministic space
`O(s(n))` is contained in the same uniform circuit model with depth
`O(s(n)^2)`. The standard size bound `2^(O(s(n)))` ensures gate names fit
in `O(s(n))` space. The logarithmic lower bound is written using the padded
binary logarithm `Nat.log 2 (n + 1)`; affine constants absorb rounding and
small inputs. Space constructibility uses the function-computation form.

The polynomial corollary is included explicitly: a decision problem `L`
belongs to `PSPACE` if and only if the total promise problem
`(langOf L, (langOf L)ᶜ)` belongs to the existing `NCPoly` class.

Source: Allan Borodin, "On relating time and space to size and depth",
SIAM Journal on Computing 6(4) (1977), 733–744. -/
theorem borodin :
  (∀ (s : ℕ → ℕ) (hs : IsSpaceConstructible s)
    (hlog : ∀ n, Nat.log 2 (n + 1) ≤ s n),
    UniformSpaceDepth s s ⊆ Cslib.Turing.MultiTapeTM.DSPACE s ∧
      NSPACE s ⊆ UniformSpaceDepth s (fun n => s n ^ 2)) ∧
  (∀ L : DecisionProblem, (langOf L, (langOf L)ᶜ) ∈ NCPoly ↔ L ∈ PSPACE) :=
  ⟨fun _ hs hlog =>
    have hlog' := fun n => (Nat.log_mono_right n.le_succ).trans (hlog n)
    ⟨uniformSpaceDepth_subset_DSPACE hlog', NSPACE_subset_uniformSpaceDepth hs hlog'⟩,
    fun _ => ⟨mem_PSPACE_of_mem_NCPoly, mem_NCPoly_of_mem_PSPACE⟩⟩

/- Uniformity in space `O(s)` and size `2 ^ O(s)` are also uniformity in space `O(s ^ 2)` and size
`2 ^ O(s ^ 2)`. -/
private theorem uniformSpaceDepth_subset_sq (s d : ℕ → ℕ) :
    UniformSpaceDepth s d ⊆ UniformSpaceDepth (fun n => s n ^ 2) d := by
  have h (a b n : ℕ) : a * s n + b ≤ a * s n ^ 2 + b :=
    Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_self_pow two_ne_zero _)) b
  rintro L ⟨a, b, c, e, C, ⟨⟨c₁, c₂, k₁, Q₁, hQ₁, tm₁, h₁⟩, ⟨d₁, d₂, k₂, Q₂, hQ₂, tm₂, h₂⟩⟩, hC⟩
  exact ⟨a, b, c, e, C, ⟨⟨c₁, c₂, k₁, Q₁, hQ₁, tm₁, fun n => ⟨(h₁ n).1, (h₁ n).2.mono (h _ _ n)⟩⟩,
    ⟨d₁, d₂, k₂, Q₂, hQ₂, tm₂, fun n j hj => ⟨(h₂ n j hj).1, (h₂ n j hj).2.mono (h _ _ n)⟩⟩⟩,
    fun n => ⟨(hC n).1, (hC n).2.1, (hC n).2.2.1,
      (hC n).2.2.2.1.trans (Nat.pow_le_pow_right (by omega) (h _ _ n)), (hC n).2.2.2.2⟩⟩

end Cslib.BorodinWanted

namespace Cslib.Complexity.Savitch

open Cslib.BorodinWanted

/-- **Savitch's theorem: `NSPACE(s)` is contained in `DSPACE(s²)`.** Let `s` be a
space-constructible function on the natural numbers with `⌊log₂ n⌋ ≤ s n` for every `n ≥ 1`; this
holds if `log₂ n ≤ s n`. Then every language that a nondeterministic multi-tape Turing machine
decides in space `O(s(n))` is decided by a deterministic multi-tape Turing machine in space
`O(s(n)²)`.

In the statement `Nat.log 2 n` is `⌊log₂ n⌋`. It is `0` for `n = 0`, so the logarithmic condition
says nothing about `s 0`.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (Section 4.3.1,
Theorem 4.12, p. 4.8)][arora2007complexity]; [W. J. Savitch, *Relationships between nondeterministic
and deterministic tape complexities*][savitch1970relationships]. -/
theorem NSPACE_subset_DSPACE_sq {s : ℕ → ℕ} (hs : IsSpaceConstructible s)
    (hlog : ∀ n, Nat.log 2 n ≤ s n) :
    Cslib.Complexity.Classes.NSPACE s ⊆ Cslib.Turing.MultiTapeTM.DSPACE fun n => s n ^ 2 :=
  ((NSPACE_subset_uniformSpaceDepth hs hlog).trans (uniformSpaceDepth_subset_sq s _)).trans
    (uniformSpaceDepth_subset_DSPACE fun n =>
      (hlog n).trans (Nat.le_self_pow two_ne_zero _))

end Cslib.Complexity.Savitch

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic

/-!
# Multi-tape automata on infinite words

This module defines multi-tape automata, runs spelling infinite configurations,
acceptance, universal states and universal prefixes. For the one-state automaton
with labels `1`, `10` and `00`, `1` is a universal prefix, configurations beginning
with `01` are rejected, and the state is not universal. The acceptance proof
segments a stream beginning with `1` at positions where the first `1` at or
after each boundary, if present, is an even distance away. An infinite zero
tail also satisfies this condition. Rejection follows from the first transition.

Source: T. Jolivet and J. Kari, "Undecidable properties of self-affine sets
and multi-tape automata", in *Mathematical Foundations of Computer Science
2014*, Lecture Notes in Computer Science 8634, pp. 352–364, Springer, 2014,
doi:10.1007/978-3-662-44522-8_30 (numbering of arXiv:1401.0705v2: Section 2.3
and Example 2.4).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MultiTapeInfiniteWordsWanted

/-- **A `d`-tape automaton.** `Q` is the finite set of states and `trans` the
finite set of transitions, each reading a nonempty word on every tape (there
are no `ε`-transitions). -/
structure MultiTapeAutomaton (d : ℕ) (A : Fin d → Type*) (Q : Type*) [Finite Q]
    [∀ k, Finite (A k)] where
  /-- The transition relation: source, target, and one word per tape. -/
  trans : Set (Q × Q × ((k : Fin d) → List (A k)))
  /-- There are finitely many transitions. -/
  trans_finite : trans.Finite
  /-- Every transition reads a nonempty word on every tape. -/
  trans_nonempty : ∀ t ∈ trans, ∀ k, t.2.2 k ≠ []

/-- **Spelling an infinite word.** `Spells w s` says the infinite concatenation
`w 0 ++ w 1 ++ ⋯` equals the stream `s`, witnessed by the cumulative-length
segmentation `pos`. -/
def Spells {α : Type*} (w : ℕ → List α) (s : ℕ → α) : Prop :=
  ∃ pos : ℕ → ℕ,
    pos 0 = 0 ∧
      (∀ n, pos (n + 1) = pos n + (w n).length) ∧
      ∀ n j (h : j < (w n).length), s (pos n + j) = (w n).get ⟨j, h⟩

/-- **Runs.** An infinite sequence of transitions of `M` starting at `q`, with
consecutive transitions chained target-to-source. -/
def IsRun {d : ℕ} {A : Fin d → Type*} {Q : Type*} [Finite Q] [∀ k, Finite (A k)]
    (M : MultiTapeAutomaton d A Q) (q : Q)
    (t : ℕ → Q × Q × ((k : Fin d) → List (A k))) : Prop :=
  (t 0).1 = q ∧ (∀ n, (t n).2.1 = (t (n + 1)).1) ∧ ∀ n, t n ∈ M.trans

/-- **`q`-acceptance.** `c` is accepted from `q` if some infinite run from `q`
spells out every tape of `c`. -/
def IsAccepted {d : ℕ} {A : Fin d → Type*} {Q : Type*} [Finite Q]
    [∀ k, Finite (A k)] (M : MultiTapeAutomaton d A Q) (q : Q)
    (c : ℕ → ((k : Fin d) → A k)) : Prop :=
  ∃ t, IsRun M q t ∧ ∀ k, Spells (fun n => (t n).2.2 k) (fun n => c n k)

/-- **Universal states.** `q` is universal if every configuration is
`q`-accepted. -/
def IsUniversal {d : ℕ} {A : Fin d → Type*} {Q : Type*} [Finite Q]
    [∀ k, Finite (A k)] (M : MultiTapeAutomaton d A Q) (q : Q) : Prop :=
  ∀ c, IsAccepted M q c

/-- **Finite prefix before an infinite continuation.** -/
def appendStream {σ : Type*} (x : List σ) (y : ℕ → σ) : ℕ → σ :=
  fun n => if h : n < x.length then x.get ⟨n, h⟩ else y (n - x.length)

/-- **Universal prefixes.** `x` is a universal prefix for `q` if `x ++ y` is
`q`-accepted for every infinite continuation `y`. -/
def IsUniversalPrefix {d : ℕ} {A : Fin d → Type*} {Q : Type*}
    [Finite Q] [∀ k, Finite (A k)] (M : MultiTapeAutomaton d A Q) (q : Q)
    (x : List ((k : Fin d) → A k)) : Prop :=
  ∀ y, IsAccepted M q (appendStream x y)

/-- **The automaton of Example 2.4.** The `1`-tape, `1`-state automaton over
`{0, 1}` (`false` and `true`) whose transitions are labelled `1`, `10` and `00`. -/
def separatingAutomaton : MultiTapeAutomaton 1 (fun _ => Bool) Unit where
  trans := {((), (), fun _ => [true]), ((), (), fun _ => [true, false]),
    ((), (), fun _ => [false, false])}
  trans_finite := ((Set.finite_singleton _).insert _).insert _
  trans_nonempty := by
    rintro t (rfl | rfl | rfl) k <;> simp

private def EvenZeroPrefix (s : ℕ → Bool) (p : ℕ) : Prop :=
  ∀ n, (∀ j < n, s (p + j) = false) → s (p + n) = true → n % 2 = 0

private theorem evenZeroPrefix_of_true (s : ℕ → Bool) (p : ℕ) (hp : s p = true) :
    EvenZeroPrefix s p := by
  intro n hz _
  by_cases hn : n = 0
  · simp [hn]
  · have h := hz 0 (by omega)
    simp [hp] at h

private theorem evenZeroPrefix_or_shift (s : ℕ → Bool) (p : ℕ) :
    EvenZeroPrefix s p ∨ (s p = false ∧ EvenZeroPrefix s (p + 1)) := by
  classical
  by_cases hp : EvenZeroPrefix s p
  · exact Or.inl hp
  · simp only [EvenZeroPrefix, not_forall] at hp
    obtain ⟨n, hz, hn, hodd⟩ := hp
    have hnpos : 0 < n := by omega
    refine Or.inr ⟨by simpa using hz 0 hnpos, ?_⟩
    intro m hm ht
    have heq : m + 1 = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h : s (p + 1 + m) = false := by
          simpa only [Nat.add_assoc] using hz (1 + m) (by omega)
        simp [ht] at h
      · have h := hm (n - 1) (by omega)
        have he : p + 1 + (n - 1) = p + n := by omega
        rw [he, hn] at h
        contradiction
    omega

private theorem evenZeroPrefix_pair (s : ℕ → Bool) (p : ℕ)
    (hp : EvenZeroPrefix s p) (hzero : s p = false) :
    s (p + 1) = false ∧ EvenZeroPrefix s (p + 2) := by
  have hnext : s (p + 1) = false := by
    apply Bool.eq_false_of_ne_true
    intro htrue
    have h := hp 1 (by
      intro j hj
      have hj0 : j = 0 := by omega
      simpa [hj0] using hzero) htrue
    omega
  refine ⟨hnext, ?_⟩
  intro n hz hn
  have h := hp (n + 2) (by
    intro j hj
    by_cases h0 : j = 0
    · simpa [h0] using hzero
    · by_cases h1 : j = 1
      · simpa [h1] using hnext
      · have he : p + j = p + 2 + (j - 2) := by omega
        rw [he]
        exact hz (j - 2) (by omega)) (by
      have he : p + (n + 2) = p + 2 + n := by omega
      rw [he]
      exact hn)
  omega

private theorem exists_segment (s : ℕ → Bool) (p : ℕ) (hp : EvenZeroPrefix s p) :
    ∃ w : List Bool, (w = [true] ∨ w = [true, false] ∨ w = [false, false]) ∧
      (∀ j (h : j < w.length), s (p + j) = w.get ⟨j, h⟩) ∧
      EvenZeroPrefix s (p + w.length) := by
  cases hs : s p with
  | false =>
    obtain ⟨hnext, hgood⟩ := evenZeroPrefix_pair s p hp hs
    refine ⟨[false, false], Or.inr (Or.inr rfl), ?_, hgood⟩
    intro j hj
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl <;> simp [hs, hnext]
  | true =>
    rcases evenZeroPrefix_or_shift s (p + 1) with hgood | ⟨hnext, hgood⟩
    · refine ⟨[true], Or.inl rfl, ?_, hgood⟩
      intro j hj
      have : j = 0 := by simp at hj; omega
      subst j
      simpa using hs
    · refine ⟨[true, false], Or.inr (Or.inl rfl), ?_, ?_⟩
      · intro j hj
        have : j = 0 ∨ j = 1 := by simp at hj; omega
        rcases this with rfl | rfl <;> simp [hs, hnext]
      · simpa [Nat.add_assoc] using hgood

private theorem accepted_of_true (c : ℕ → (Fin 1 → Bool)) (h0 : c 0 0 = true) :
    IsAccepted separatingAutomaton () c := by
  classical
  let s : ℕ → Bool := fun n => c n 0
  let w : {p // EvenZeroPrefix s p} → List Bool :=
    fun p => (exists_segment s p.1 p.2).choose
  have hw (p : {p // EvenZeroPrefix s p}) := (exists_segment s p.1 p.2).choose_spec
  let next : {p // EvenZeroPrefix s p} → {p // EvenZeroPrefix s p} :=
    fun p => ⟨p.1 + (w p).length, (hw p).2.2⟩
  let ps : ℕ → {p // EvenZeroPrefix s p} :=
    fun n => Nat.rec ⟨0, evenZeroPrefix_of_true s 0 h0⟩ (fun _ p => next p) n
  refine ⟨fun n => ((), (), fun _ => w (ps n)), ⟨rfl, fun _ => rfl, ?_⟩, ?_⟩
  · intro n
    rcases (hw (ps n)).1 with h | h | h <;> simp [w, h, separatingAutomaton]
  · intro k
    have hk : k = 0 := Fin.eq_zero k
    subst k
    refine ⟨fun n => (ps n).1, rfl, fun _ => rfl, ?_⟩
    intro n j hj
    exact (hw (ps n)).2.1 j hj

private theorem rejected_of_false_true (c : ℕ → (Fin 1 → Bool))
    (h0 : c 0 = (fun _ => false)) (h1 : c 1 = (fun _ => true)) :
    ¬IsAccepted separatingAutomaton () c := by
  rintro ⟨t, ht, hs⟩
  obtain ⟨pos, hp0, _, hspell⟩ := hs 0
  have htrans := ht.2.2 0
  change t 0 ∈ separatingAutomaton.trans at htrans
  simp only [separatingAutomaton, Set.mem_insert_iff, Set.mem_singleton_iff] at htrans
  rcases htrans with h | h | h
  · have hfirst := hspell 0 0 (by simp [h])
    simp [h, hp0, h0] at hfirst
  · have hfirst := hspell 0 0 (by simp [h])
    simp [h, hp0, h0] at hfirst
  · have hsecond := hspell 0 1 (by simp [h])
    simp [h, hp0, h1] at hsecond

/-- **A universal prefix without a universal state.** In the automaton of
Example 2.4, the word `1` is a universal prefix for its state, every
configuration starting with `01` is rejected, and so its state is not universal.

Source: T. Jolivet and J. Kari, "Undecidable properties of self-affine sets
and multi-tape automata", in *Mathematical Foundations of Computer Science
2014*, Lecture Notes in Computer Science 8634, pp. 352–364, Springer, 2014,
doi:10.1007/978-3-662-44522-8_30 (numbering of arXiv:1401.0705v2: Section 2.3
and Example 2.4). -/
public theorem universalPrefix_and_not_isUniversal_separatingAutomaton :
    IsUniversalPrefix separatingAutomaton () [fun _ => true] ∧
      (∀ c : ℕ → (Fin 1 → Bool),
        c 0 = (fun _ => false) → c 1 = (fun _ => true) →
          ¬IsAccepted separatingAutomaton () c) ∧
      ¬IsUniversal separatingAutomaton () := by
  refine ⟨?_, rejected_of_false_true, ?_⟩
  · intro y
    apply accepted_of_true
    simp [appendStream]
  · intro h
    apply rejected_of_false_true (fun n _ => decide (n = 1)) (by rfl) (by rfl)
    exact h _

end Cslib.MultiTapeInfiniteWordsWanted

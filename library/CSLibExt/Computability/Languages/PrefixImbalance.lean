/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Infix
import Mathlib.Data.Fintype.Option

/-! # Bounded imbalance throughout a binary word -/

@[expose] public section

namespace Cslib.Language

/-- **Prefix imbalance band.** A binary word belongs to this language when, at every prefix,
the counts of ones and zeroes differ by at most $k$ in either direction.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(m,n), p. 21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for automata for prefix-imbalance bounds one and four. The band for a general
natural bound is defined here. -/
def prefixImbalanceBand (k : ℕ) : Language Bool :=
  {w | ∀ u : List Bool, u <+: w → u.count true ≤ u.count false + k ∧
    u.count false ≤ u.count true + k}

private abbrev Q (k : ℕ) := ↥(Finset.Icc (-(k : ℤ)) (k : ℤ))

private def inBand (k : ℕ) (z : ℤ) : Option (Q k) :=
  if h : z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) then some ⟨z, h⟩ else none

private def machine (k : ℕ) : DFA Bool (Option (Q k)) where
  start := inBand k 0
  step q a := q.bind fun i => inBand k (if a then i.val + 1 else i.val - 1)
  accept := {q | q ≠ none}

private def good (k : ℕ) (z : ℤ) (w : List Bool) : Prop :=
  ∀ u : List Bool, u <+: w → z + u.count true - u.count false ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)

private theorem dead (k : ℕ) (w : List Bool) : (machine k).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem good_cons (k : ℕ) (z : ℤ) (a : Bool) (w : List Bool) :
    good k z (a :: w) ↔ z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) ∧
      good k (if a then z + 1 else z - 1) w := by
  constructor
  · intro h
    refine ⟨by simpa using h [] List.nil_prefix, ?_⟩
    intro u hu
    have hc := h (a :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
    cases a <;> simp_all [Finset.mem_Icc] <;> omega
  · rintro ⟨hz, h⟩ u hu
    cases u with
    | nil => simpa using hz
    | cons b u =>
      obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.mp hu
      have hc := h u hp
      cases b <;> simp_all [Finset.mem_Icc] <;> omega

private theorem eval_ne_none (k : ℕ) (w : List Bool) (z : ℤ) :
    (machine k).evalFrom (inBand k z) w ≠ none ↔ good k z w := by
  induction w generalizing z with
  | nil =>
    simp [DFA.evalFrom, good, inBand]
    omega
  | cons a w ih =>
    rw [DFA.evalFrom_cons, good_cons]
    by_cases hz : z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)
    · have e : inBand k z = some ⟨z, hz⟩ := by simp [inBand, hz]
      rw [e, and_iff_right hz]
      exact ih _
    · have e : inBand k z = none := by simp [inBand, hz]
      rw [e]
      change ((machine k).evalFrom none w ≠ none) ↔ _
      simp [dead, hz]


private theorem machine_accepts (k : ℕ) : (machine k).accepts = prefixImbalanceBand k := by
  ext w
  rw [DFA.mem_accepts]
  change (machine k).evalFrom (inBand k 0) w ≠ none ↔ _
  rw [eval_ne_none]
  change (∀ u : List Bool, u <+: w → _) ↔ ∀ u : List Bool, u <+: w → _
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  simp only [Finset.mem_Icc, zero_add]
  omega

/-- **Finite-state test for prefix imbalance.** For every natural $k$, bounding the absolute
imbalance at all prefixes by $k$ specifies a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(m,n),
p. 21, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, which asks
for automata at bounds one and four; the uniform result is proved here. -/
theorem isRegular_prefixImbalanceBand (k : ℕ) : (prefixImbalanceBand k).IsRegular :=
  ⟨_, inferInstance, machine k, machine_accepts k⟩

private theorem up (k n : ℕ) (z : ℤ) (hz : -(k : ℤ) ≤ z) :
    (machine k).evalFrom (inBand k z) (List.replicate n true) = inBand k (z + n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    by_cases h : z ≤ k
    · have hmem := Finset.mem_Icc.mpr ⟨hz, h⟩
      have he : inBand k z = some ⟨z, hmem⟩ := by simp [inBand, hmem]
      rw [he]
      change (machine k).evalFrom (inBand k (z + 1)) _ = _
      rw [ih _ (by omega)]
      congr 1
      omega
    · have hm : z ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := fun hz => h (Finset.mem_Icc.mp hz).2
      have hn : z + ↑(n + 1) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by simp; omega
      simp only [inBand, dite_eq_right hm, dite_eq_right hn]
      exact dead k _

private theorem down (k n : ℕ) (z : ℤ) (hz : z ≤ k) :
    (machine k).evalFrom (inBand k z) (List.replicate n false) = inBand k (z - n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    by_cases h : -(k : ℤ) ≤ z
    · have hmem := Finset.mem_Icc.mpr ⟨h, hz⟩
      have he : inBand k z = some ⟨z, hmem⟩ := by simp [inBand, hmem]
      rw [he]
      change (machine k).evalFrom (inBand k (z - 1)) _ = _
      rw [ih _ (by omega)]
      congr 1
      omega
    · have hm : z ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := fun hz => h (Finset.mem_Icc.mp hz).1
      have hn : z - ↑(n + 1) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by simp; omega
      simp only [inBand, dite_eq_right hm, dite_eq_right hn]
      exact dead k _

private theorem reachable (k : ℕ) (q : Option (Q k)) : ∃ u, (machine k).eval u = q := by
  cases q with
  | none =>
    refine ⟨List.replicate (k + 1) true, (up k _ 0 (by omega)).trans ?_⟩
    simp [inBand]
  | some q =>
    have hq := Finset.mem_Icc.mp q.property
    have he : inBand k q.val = some q := by simp [inBand, q.property]
    by_cases h : 0 ≤ q.val
    · refine ⟨List.replicate q.val.toNat true, (up k _ 0 (by omega)).trans ?_⟩
      simpa [Int.toNat_of_nonneg h] using he
    · refine ⟨List.replicate (-q.val).toNat false, (down k _ 0 (by omega)).trans ?_⟩
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -q.val)] using he

private theorem remaining (k : ℕ) (q : Q k) (n : ℕ) :
    (machine k).evalFrom (some q) (List.replicate n true) ≠ none ↔ q.val + n ≤ k := by
  have hq := Finset.mem_Icc.mp q.property
  have he : inBand k q.val = some q := by simp [inBand, q.property]
  rw [← he, up k n q.val hq.1]
  simp [inBand]; omega

private theorem distinguish (k : ℕ) {p q : Option (Q k)}
    (h : ∀ w, (machine k).evalFrom p w ≠ none ↔ (machine k).evalFrom q w ≠ none) : p = q := by
  have hnil := h []
  cases p with
  | none => cases q <;> simp_all
  | some p =>
    cases q with
    | none => simp at hnil
    | some q =>
      have le (a b : Q k) (hh : ∀ w, (machine k).evalFrom (some a) w ≠ none →
          (machine k).evalFrom (some b) w ≠ none) : b.val ≤ a.val := by
        let n := ((k : ℤ) - a.val).toNat
        have ha := Finset.mem_Icc.mp a.property
        have hs : (n : ℤ) = k - a.val := Int.toNat_of_nonneg (by omega)
        have hsafe := hh (List.replicate n true) ((remaining k a n).mpr (by omega))
        have hb := (remaining k b n).mp hsafe
        omega
      exact congrArg some (Subtype.ext (le_antisymm (le q p (fun w => (h w).mpr))
        (le p q (fun w => (h w).mp))))

/-- **Exact state count for prefix imbalance.** The smallest complete DFA for bound $k$ has
$2k+2$ states, including its rejecting state.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(m,n),
p. 21, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the
recognition tasks at $k=1,4$. The optimal count for general $k$ is proved here. -/
theorem prefixImbalanceBand_state_count (k : ℕ) :
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
      D.accepts = prefixImbalanceBand k ∧ Fintype.card Q = 2 * k + 2) ∧
    ∀ {Q : Type} [Fintype Q] (D : DFA Bool Q), D.accepts = prefixImbalanceBand k →
      2 * k + 2 ≤ Fintype.card Q := by
  classical
  have hc : Fintype.card (Option (Q k)) = 2 * k + 2 := by
    rw [Fintype.card_option, Fintype.card_coe, Int.card_Icc]
    omega
  refine ⟨⟨_, inferInstance, machine k, machine_accepts k, hc⟩, ?_⟩
  intro τ _ D hd
  choose u hu using reachable k
  have inj : Function.Injective (fun q => D.eval (u q)) := by
    intro a b he
    apply distinguish
    intro w
    have hrun (q : Option (Q k)) : (machine k).evalFrom q w ≠ none ↔ u q ++ w ∈ D.accepts := by
      rw [hd, ← machine_accepts, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
      change _ ↔ (machine k).evalFrom ((machine k).eval (u q)) w ≠ none
      rw [hu]
    rw [hrun, hrun, DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append,
      DFA.evalFrom_of_append]
    exact Iff.of_eq (congrArg (fun z => D.evalFrom z w ∈ D.accept) he)
  simpa only [hc] using Fintype.card_le_of_injective _ inj

end Cslib.Language

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ACGateBridge

/-!
# Predicates decided by circuits of bounded size and depth

`HasACCircuit size depth p` says that a flat circuit without mod gates, with at most `size` gates
and depth at most `depth`, decides the predicate `p` on `n`-bit inputs. The gates are inputs,
constants, unary NOT, and AND and OR gates of every fan-in, as in the class `AC0`.

This file proves closure rules that bound the size and the depth of a circuit for a predicate from
the logical form of the predicate. A constant or an input bit is one gate of depth `0`. A
negation, a conjunction and a quantifier over a finite set of indices each add one gate on top of
the circuits for their parts, placed side by side. A decision problem is in `AC0` exactly when,
for some depth and some polynomial, its restriction to each input length `n` has a circuit of that
depth whose size is at most the polynomial at `n` (`mem_AC0_iff_hasACCircuit`). So a problem is in
`AC0` when, for each input length, it is a formula of constant depth whose quantifiers range over
index sets of polynomial size.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

variable {n : ℕ}

/-- **Predicates decided by a circuit of bounded size and depth.** For natural numbers $s$ and $d$
and a predicate $p$ on $n$-bit inputs, there is a nonempty flat Boolean circuit on $n$ inputs in
which every gate reads only earlier gates and no gate is a mod gate, with at most $s$ gates and
depth at most $d$, whose last gate has the value true on an input $x$ if and only if $p(x)$
holds. AND and OR gates may have any fan-in; inputs and constants have depth $0$. -/
def HasACCircuit (size depth : ℕ) (p : (Fin n → Bool) → Prop) : Prop :=
  ∃ C : List (ACGate n), C ≠ [] ∧ WellFormedCircuit C ∧ IsModFree C ∧ C.length ≤ size ∧
    circuitDepth C ≤ depth ∧ ∀ x, (circuitEval C x).getLast? = some true ↔ p x

namespace HasACCircuit

/-! ### Circuits side by side -/

private theorem foldr_max_le_iff (l : List ℕ) (d : ℕ) :
    l.foldr max 0 ≤ d ↔ ∀ a ∈ l, a ≤ d := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem getD_append_add {β : Type*} (u v : List β) (b : β) (i : ℕ) :
    (u ++ v).getD (u.length + i) b = v.getD i b := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- A gate with its references increased by `k`. -/
private def shift (k : ℕ) : ACGate n → ACGate n
  | .var i => .var i
  | .const b => .const b
  | .notGate a => .notGate (k + a)
  | .andGate l => .andGate (l.map (k + ·))
  | .orGate l => .orGate (l.map (k + ·))
  | .modGate m l => .modGate m (l.map (k + ·))

private theorem gateInputs_shift (k : ℕ) (g : ACGate n) :
    gateInputs (shift k g) = (gateInputs g).map (k + ·) := by
  cases g <;> rfl

private theorem circuitEval_append_shift (A B : List (ACGate n)) (x : Fin n → Bool) :
    circuitEval (A ++ B.map (shift A.length)) x = circuitEval A x ++ circuitEval B x := by
  induction B using List.reverseRecOn with
  | nil => simp [circuitEval]
  | append_singleton B g ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, circuitEval_append_singleton,
      ih, circuitEval_append_singleton, List.append_assoc]
    congr 2
    rw [← length_circuitEval A x]
    cases g <;> simp only [shift, gateValue, List.all_map, List.any_map, List.filter_map,
      Function.comp_def, List.length_map, getD_append_add]

private theorem circuitDepths_append_shift (A B : List (ACGate n)) :
    circuitDepths (A ++ B.map (shift A.length)) = circuitDepths A ++ circuitDepths B := by
  induction B using List.reverseRecOn with
  | nil => simp [circuitDepths]
  | append_singleton B g ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, circuitDepths_append_singleton,
      ih, circuitDepths_append_singleton, List.append_assoc]
    congr 2
    rw [← length_circuitDepths A]
    cases g <;> simp only [shift, gateDepthOf, List.map_map, Function.comp_def, getD_append_add]

private theorem wellFormedCircuit_append_shift {A B : List (ACGate n)} (hA : WellFormedCircuit A)
    (hB : WellFormedCircuit B) : WellFormedCircuit (A ++ B.map (shift A.length)) := by
  intro j hj a ha
  by_cases hjA : j < A.length
  · rw [List.getElem_append_left hjA] at ha
    exact hA j hjA a ha
  · rw [List.getElem_append_right (by omega), List.getElem_map, gateInputs_shift,
      List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have := hB _ _ b hb
    omega

private theorem isModFree_append_shift {A B : List (ACGate n)} (hA : IsModFree A)
    (hB : IsModFree B) (k : ℕ) : IsModFree (A ++ B.map (shift k)) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hA g h
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h
    have := hB g' hg'
    cases g' <;> trivial

/-- If for every `i ∈ l` a circuit of size at most `s` and depth at most `d` decides `p i`, then one
well-formed circuit without mod gates, with at most `|l| s` gates and depth at most `d`, has for
every `i ∈ l` a gate whose value on `x` is true exactly when `p i x` holds. -/
private theorem exists_sideBySide {ι : Type*} {s d : ℕ} {p : ι → (Fin n → Bool) → Prop}
    (l : List ι) (h : ∀ i ∈ l, HasACCircuit s d (p i)) :
    ∃ C : List (ACGate n), WellFormedCircuit C ∧ IsModFree C ∧ C.length ≤ l.length * s ∧
      circuitDepth C ≤ d ∧
      ∀ i ∈ l, ∃ r < C.length, ∀ x, (circuitEval C x).getD r false = true ↔ p i x := by
  induction l with
  | nil =>
    exact ⟨[], fun j hj => by simp at hj, fun g hg => by simp at hg, by simp,
      by simp [circuitDepth, circuitDepths], by simp⟩
  | cons i l ih =>
    obtain ⟨A, hAw, hAm, hAs, hAd, hA⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨B, hB0, hBw, hBm, hBs, hBd, hB⟩ := h i List.mem_cons_self
    have hpos : 0 < B.length := List.length_pos_iff.mpr hB0
    refine ⟨A ++ B.map (shift A.length), wellFormedCircuit_append_shift hAw hBw,
      isModFree_append_shift hAm hBm _, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
      omega
    · rw [circuitDepth, circuitDepths_append_shift, foldr_max_le_iff]
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (foldr_max_le_iff _ _).mp hAd a ha
      · exact (foldr_max_le_iff _ _).mp hBd a ha
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · refine ⟨A.length + (B.length - 1), by simp; omega, fun x => ?_⟩
        rw [circuitEval_append_shift, ← length_circuitEval A x, getD_append_add, ← hB x,
          List.getLast?_eq_getElem?, length_circuitEval]
        have : B.length - 1 < (circuitEval B x).length := by rw [length_circuitEval]; omega
        simp [List.getElem?_eq_getElem this]
      · obtain ⟨r, hr, hrv⟩ := hA j hj
        refine ⟨r, by simp; omega, fun x => ?_⟩
        rw [circuitEval_append_shift, List.getD_append _ _ _ _ (by rwa [length_circuitEval])]
        exact hrv x

/-- Let `C` be a well-formed circuit without mod gates, with fewer than `s` gates and depth at most
`d`, and let `g` be a gate that is not a mod gate and reads only gates of `C`. If, for every `x`,
the value of `g` after the gates of `C` on `x` is true exactly when `p x` holds, then a circuit of
size at most `s` and depth at most `d + 1` decides `p`. -/
private theorem of_gate {s d : ℕ} {p : (Fin n → Bool) → Prop} {C : List (ACGate n)}
    (hw : WellFormedCircuit C) (hm : IsModFree C) (hs : C.length + 1 ≤ s)
    (hd : circuitDepth C ≤ d) (g : ACGate n) (hg : ∀ a ∈ gateInputs g, a < C.length)
    (hgm : IsModFree [g]) (hp : ∀ x, gateValue (circuitEval C x) x g = true ↔ p x) :
    HasACCircuit s (d + 1) p := by
  refine ⟨C ++ [g], by simp, ?_, ?_, by simpa using hs, ?_, fun x => ?_⟩
  · intro j hj a ha
    by_cases hjC : j < C.length
    · rw [List.getElem_append_left hjC] at ha
      exact hw j hjC a ha
    · have hj' : j = C.length := by simp at hj; omega
      subst hj'
      exact hg a (by simpa using ha)
  · intro g' hg'
    rcases List.mem_append.mp hg' with h | h
    · exact hm g' h
    · exact hgm g' h
  · rw [circuitDepth, circuitDepths_append_singleton, foldr_max_le_iff]
    have hC := (foldr_max_le_iff _ _).mp hd
    have hget : ∀ a, (circuitDepths C).getD a 0 ≤ d := by
      intro a
      by_cases ha : a < (circuitDepths C).length
      · rw [List.getD_eq_getElem _ _ ha]
        exact hC _ (List.getElem_mem ha)
      · rw [List.getD_eq_default _ _ (by omega)]
        exact Nat.zero_le d
    have hl : ∀ l : List ℕ, (l.map fun a => (circuitDepths C).getD a 0).foldr max 0 ≤ d := by
      intro l
      rw [foldr_max_le_iff]
      intro b hb
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
      exact hget a
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hC a ha).trans (Nat.le_succ d)
    · rw [List.mem_singleton] at ha
      subst ha
      cases g <;> simp only [gateDepthOf, Nat.zero_le, Nat.add_le_add_iff_right, hget, hl]
  · rw [circuitEval_append_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
    simpa using hp x

/-! ### Closure rules -/

/-- **Weakening the bounds.** A predicate decided by a circuit of size at most $s$ and depth at most
$d$ is decided by one of size at most $s'$ and depth at most $d'$ whenever $s \le s'$ and
$d \le d'$. -/
theorem mono {s s' d d' : ℕ} {p : (Fin n → Bool) → Prop} (h : HasACCircuit s d p) (hs : s ≤ s')
    (hd : d ≤ d') : HasACCircuit s' d' p := by
  obtain ⟨C, h0, hw, hm, hsize, hdepth, hp⟩ := h
  exact ⟨C, h0, hw, hm, hsize.trans hs, hdepth.trans hd, hp⟩

/-- **Constant predicates.** A predicate that does not depend on the input is decided by one gate
of depth $0$. -/
protected theorem const (q : Prop) : HasACCircuit (n := n) 1 0 fun _ => q := by
  classical
  refine ⟨[.const (decide q)], by simp, ?_, ?_, by simp, ?_, fun x => ?_⟩
  · intro j hj a ha
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simp [gateInputs] at ha
  · simp [IsModFree]
  · simp [circuitDepth, circuitDepths, gateDepthOf]
  · simp [circuitEval, gateValue]

/-- **Input bits.** The predicate that bit $i$ of the input is true is decided by one gate of
depth $0$. -/
theorem var (i : Fin n) : HasACCircuit 1 0 fun x => x i = true := by
  refine ⟨[.var i], by simp, ?_, ?_, by simp, ?_, fun x => ?_⟩
  · intro j hj a ha
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simp [gateInputs] at ha
  · simp [IsModFree]
  · simp [circuitDepth, circuitDepths, gateDepthOf]
  · simp [circuitEval, gateValue]

/-- **Conjunction over a finite set.** Let $t$ be a finite set of indices. If every predicate $p_i$
with $i \in t$ is decided by a circuit of size at most $s$ and depth at most $d$, then the
predicate that $p_i(x)$ holds for all $i \in t$ is decided by a circuit of size at most
$|t| s + 1$ and depth at most $d + 1$. -/
theorem forall_mem {ι : Type*} {s d : ℕ} {t : Finset ι} {p : ι → (Fin n → Bool) → Prop}
    (h : ∀ i ∈ t, HasACCircuit s d (p i)) :
    HasACCircuit (t.card * s + 1) (d + 1) fun x => ∀ i ∈ t, p i x := by
  obtain ⟨C, hw, hm, hs, hd, hC⟩ := exists_sideBySide t.toList fun i hi => h i (by simpa using hi)
  choose r hr hrv using hC
  refine of_gate hw hm (by simpa using hs) hd
    (.andGate (t.toList.attach.map fun i => r i.1 i.2)) ?_ (by simp [IsModFree]) fun x => ?_
  · intro a ha
    simp only [gateInputs, List.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact hr i.1 i.2
  · simp only [gateValue, List.all_eq_true, List.mem_map, List.mem_attach, true_and,
      Subtype.exists, forall_exists_index]
    constructor
    · intro H i hi
      have hi' : i ∈ t.toList := by simpa using hi
      exact (hrv i hi' x).mp (H _ i hi' rfl)
    · rintro H _ i hi rfl
      exact (hrv i hi x).mpr (H i (by simpa using hi))

/-- **Disjunction over a finite set.** Let $t$ be a finite set of indices. If every predicate $p_i$
with $i \in t$ is decided by a circuit of size at most $s$ and depth at most $d$, then the
predicate that $p_i(x)$ holds for some $i \in t$ is decided by a circuit of size at most
$|t| s + 1$ and depth at most $d + 1$. -/
theorem exists_mem {ι : Type*} {s d : ℕ} {t : Finset ι} {p : ι → (Fin n → Bool) → Prop}
    (h : ∀ i ∈ t, HasACCircuit s d (p i)) :
    HasACCircuit (t.card * s + 1) (d + 1) fun x => ∃ i ∈ t, p i x := by
  obtain ⟨C, hw, hm, hs, hd, hC⟩ := exists_sideBySide t.toList fun i hi => h i (by simpa using hi)
  choose r hr hrv using hC
  refine of_gate hw hm (by simpa using hs) hd
    (.orGate (t.toList.attach.map fun i => r i.1 i.2)) ?_ (by simp [IsModFree]) fun x => ?_
  · intro a ha
    simp only [gateInputs, List.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact hr i.1 i.2
  · simp only [gateValue, List.any_eq_true, List.mem_map, List.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, H⟩
      exact ⟨i, by simpa using hi, (hrv i hi x).mp H⟩
    · rintro ⟨i, hi, H⟩
      have hi' : i ∈ t.toList := by simpa using hi
      exact ⟨_, ⟨i, hi', rfl⟩, (hrv i hi' x).mpr H⟩

/-- **Negation.** If $p$ is decided by a circuit of size at most $s$ and depth at most $d$, its
negation is decided by one of size at most $s + 1$ and depth at most $d + 1$. -/
protected theorem not {s d : ℕ} {p : (Fin n → Bool) → Prop} (h : HasACCircuit s d p) :
    HasACCircuit (s + 1) (d + 1) fun x => ¬ p x := by
  obtain ⟨C, h0, hw, hm, hs, hd, hp⟩ := h
  have hpos : 0 < C.length := List.length_pos_iff.mpr h0
  refine of_gate hw hm (by omega) hd (.notGate (C.length - 1)) (by simp [gateInputs, hpos])
    (by simp [IsModFree]) fun x => ?_
  have hlt : C.length - 1 < (circuitEval C x).length := by rw [length_circuitEval]; omega
  rw [← hp x, List.getLast?_eq_getElem?, length_circuitEval]
  simp [gateValue, List.getElem?_eq_getElem hlt]

/-- **Conjunction.** If $p$ and $q$ are each decided by a circuit of size at most $s$ and depth at
most $d$, their conjunction is decided by one of size at most $2s + 1$ and depth at most
$d + 1$. -/
protected theorem and {s d : ℕ} {p q : (Fin n → Bool) → Prop} (hp : HasACCircuit s d p)
    (hq : HasACCircuit s d q) : HasACCircuit (2 * s + 1) (d + 1) fun x => p x ∧ q x := by
  simpa using forall_mem (t := Finset.univ) (p := fun b : Bool => if b then q else p)
    fun b _ => by cases b <;> simpa

end HasACCircuit

/-- **The class $\mathsf{AC}^0$ by input length.** A decision problem $L$ on bitstrings is in
$\mathsf{AC}^0$ if and only if there are a depth $d$ and a polynomial $q$ with natural-number
coefficients such that, for every $n$, the predicate that $L$ holds of an $n$-bit string is decided
by a circuit without mod gates of size at most $q(n)$ and depth at most $d$. -/
theorem mem_AC0_iff_hasACCircuit {L : MetaMathlibExt.ComplexityTheory.DecisionProblem} :
    L ∈ AC0 ↔ ∃ (d : ℕ) (q : Polynomial ℕ), ∀ n,
      HasACCircuit (q.eval n) d fun x : Fin n → Bool => L (List.ofFn x) = true := by
  constructor
  · rintro ⟨d, q, C, hC⟩
    refine ⟨d, q + 1, fun n => ?_⟩
    obtain ⟨hw, hm, hs, hd, hL⟩ := hC n
    have hx : ∀ x : Fin n → Bool,
        L (List.ofFn x) = true ↔ (circuitEval (C n) x).getLast? = some true := by
      intro x
      rw [hL (List.ofFn x) (List.length_ofFn)]
      simp
    by_cases h0 : C n = []
    · have hfalse : (fun x : Fin n → Bool => L (List.ofFn x) = true) = fun _ => False := by
        funext x
        rw [hx x, h0]
        simp [circuitEval]
      rw [hfalse]
      exact (HasACCircuit.const False).mono (by simp) (Nat.zero_le d)
    · exact ⟨C n, h0, hw, hm, hs.trans (by simp), hd, fun x => (hx x).symm⟩
  · rintro ⟨d, q, h⟩
    choose C _ hw hm hs hd hL using h
    refine ⟨d, q, C, fun n => ⟨hw n, hm n, hs n, hd n, fun x hx => ?_⟩⟩
    subst hx
    rw [hL]
    simp

end Cslib.Complexity.Classes

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Savitch
public import CSLibExt.Computability.Complexity.Borodin.Internal.FlatCircuitGates
public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Loops
public import Mathlib.Data.Fintype.Vector

/-!
# Circuits for reachability by repeated squaring

For a relation on the words of `w` bits whose truth values are given by gates over the input
letters, a bounded fan-in flat circuit that decides whether a word is reached from another one in
exactly `2 ^ T` steps. The gates are numbered by words made of four fields: a node of a balanced
binary tree of disjunctions, the target, the source, and the level written in unary. All
references are obtained by moving, negating or replacing whole fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ReachabilityCircuit

open Cslib.Complexity.Classes Cslib.Complexity.FlatCircuitGates
open Cslib.Turing.MultiTapeTM.StackProgram

/-! ### The gates -/

/-- The node field of the gates that compute the relation of a level, the roots of the trees of
disjunctions over the words of `w` bits: `false` followed by `w` letters `true`. -/
def rootBits (w : ℕ) : List Bool := false :: List.replicate w true

/-- **Gates above the first level.** The gate of the node `t`, a word of `w + 1` letters, in the
tree of disjunctions with target `v` and source `u`, where `lv` is the level field of the preceding
level. If all letters of `t` are `true`, `t` is no node and the gate is the constant `false`. If the
last letter of `t` is `false`, `t` is a leaf and belongs to the midpoint `m`, the negation of its
first `w` letters: the gate is the conjunction of the root gates of the preceding level for the
paths from `u` to `m` and from `m` to `v`. In all other cases the gate is the disjunction of the
gates of the same tree for the two nodes made of `true` or `false` and the first `w` letters of
`t`. -/
def treeGate (n w : ℕ) (t v u lv : List Bool) : ACGate n :=
  if t.all id then .const false
  else if t.getD w false = false then
    .andGate [natOf (rootBits w ++ (t.take w).map (!·) ++ u ++ lv),
      natOf (rootBits w ++ v ++ (t.take w).map (!·) ++ lv)]
  else .orGate [natOf (true :: t.take w ++ v ++ u ++ true :: lv),
    natOf (false :: t.take w ++ v ++ u ++ true :: lv)]

/-- **The gate with a given binary number.** The gate whose number is written by the word `J`, least
significant bit first. If `J` has at most `3 * w + 1` letters, it is the input letter with this
number as its index, or the constant `false` if the number is not less than the number `n` of
inputs. A longer word consists of a node field of `w + 1` letters, a target `v` and a source `u` of
`w` letters each, and a level field. For the level field `[true]` the gate is `base u v`; for a
longer level field of letters `true` it is the gate `treeGate` of the node, with the level field of
the preceding level, which has one letter less; and for all other level fields it is the constant
`false`. -/
def gateOf (n w : ℕ) (base : List Bool → List Bool → ACGate n) (J : List Bool) : ACGate n :=
  if J.length ≤ 3 * w + 1 then
    if h : natOf J < n then .var ⟨natOf J, h⟩ else .const false
  else if J.drop (3 * w + 1) = [true] then base (field J (2 * w + 1) w) (field J (w + 1) w)
  else if (J.drop (3 * w + 1)).all id then
    treeGate n w (field J 0 (w + 1)) (field J (w + 1) w) (field J (2 * w + 1) w)
      (J.drop (3 * w + 1)).tail
  else .const false

/-- The flat Boolean circuit with `n` inputs and `N` gates in which the gate with index `j` is
`gateOf n w base J` for the binary form `J` of `j`. -/
def circuit (n w : ℕ) (base : List Bool → List Bool → ACGate n) (N : ℕ) : List (ACGate n) :=
  List.ofFn fun j : Fin N => gateOf n w base (Computability.encodeNat j)

/-- The circuit `circuit n w base N` has `N` gates. -/
@[simp] lemma length_circuit (n w : ℕ) (base : List Bool → List Bool → ACGate n) (N : ℕ) :
    (circuit n w base N).length = N := by simp [circuit]

/-- The gate with index `j` of the circuit `circuit n w base N` is `gateOf n w base J` for the
binary form `J` of `j`. -/
lemma getElem_circuit {n w : ℕ} {base : List Bool → List Bool → ACGate n} {N j : ℕ}
    (hj : j < (circuit n w base N).length) :
    (circuit n w base N)[j] = gateOf n w base (Computability.encodeNat j) := by
  simp [circuit]

/-! ### Words made of fields -/

/-- In a concatenation `l ++ m ++ r` of words, where `l` has length `a` and `m` has length `k`, the
field of `k` letters from index `a` on is `m`. -/
lemma field_append {l m r : List Bool} {a k : ℕ} (ha : l.length = a) (hk : m.length = k) :
    field (l ++ m ++ r) a k = m := by
  subst ha hk
  refine List.ext_getElem (by simp [field]) fun i h1 h2 => ?_
  simp [field, List.getD, List.getElem?_append_right, List.getElem?_append_left h2,
    List.getElem?_eq_getElem h2]

/-- The word made of a node field `t`, a target `v`, a source `u` and a level field `lv`, in this
order, which writes the number of a gate in binary, least significant bit first. -/
def word (t v u lv : List Bool) : List Bool := t ++ v ++ u ++ lv

section Word

variable {n w : ℕ} {base : List Bool → List Bool → ACGate n} {t v u lv : List Bool}

private lemma length_word :
    (word t v u lv).length = t.length + v.length + u.length + lv.length := by
  simp [word]
  omega

private lemma drop_word (ht : t.length = w + 1) (hv : v.length = w) (hu : u.length = w) :
    (word t v u lv).drop (3 * w + 1) = lv := by
  have h : (t ++ v ++ u).length = 3 * w + 1 := by simp [ht, hv, hu]; omega
  rw [word, ← h, List.drop_left]

private lemma field_word_t (ht : t.length = w + 1) : field (word t v u lv) 0 (w + 1) = t := by
  have := field_append (l := []) (m := t) (r := v ++ u ++ lv) (a := 0) (k := w + 1) rfl ht
  simpa [word] using this

private lemma field_word_v (ht : t.length = w + 1) (hv : v.length = w) :
    field (word t v u lv) (w + 1) w = v := by
  have := field_append (l := t) (m := v) (r := u ++ lv) ht hv
  simpa [word] using this

private lemma field_word_u (ht : t.length = w + 1) (hv : v.length = w) (hu : u.length = w) :
    field (word t v u lv) (2 * w + 1) w = u :=
  field_append (l := t ++ v) (m := u) (r := lv) (by simp [ht, hv]; omega) hu

/- The gate of a word of the first level. -/
private lemma gateOf_word_base (ht : t.length = w + 1) (hv : v.length = w) (hu : u.length = w) :
    gateOf n w base (word t v u [true]) = base u v := by
  unfold gateOf
  rw [drop_word ht hv hu, field_word_u ht hv hu, field_word_v ht hv,
    ite_eq_right (by rw [length_word]; simp; omega), ite_eq_left rfl]

/- The gate of a word of a higher level. -/
private lemma gateOf_word_tree (ht : t.length = w + 1) (hv : v.length = w) (hu : u.length = w)
    (i : ℕ) : gateOf n w base (word t v u (List.replicate (i + 2) true)) =
      treeGate n w t v u (List.replicate (i + 1) true) := by
  unfold gateOf
  rw [drop_word ht hv hu, field_word_u ht hv hu, field_word_v ht hv, field_word_t ht,
    ite_eq_right (by rw [length_word]; simp; omega),
    ite_eq_right (by simp [List.replicate_succ]), ite_eq_left (by simp)]
  rfl

/- A word whose last field consists of ones is canonical. -/
private lemma encodeNat_word {i : ℕ} : Computability.encodeNat
    (natOf (word t v u (List.replicate (i + 1) true))) =
      word t v u (List.replicate (i + 1) true) := by
  refine Canon.encodeNat_natOf (canon_append ?_ (by simp))
  rw [Canon, List.replicate_succ']
  simp

end Word

/-! ### The nodes of a tree of disjunctions -/

private lemma natOf_append_lt {a b r : List Bool} (hl : a.length = b.length)
    (h : natOf a < natOf b) : natOf (a ++ r) < natOf (b ++ r) := by
  rw [natOf_append, natOf_append, hl]
  omega

private lemma natOf_lt_of_high {a b r r' : List Bool} (hl : a.length = b.length)
    (h : natOf r < natOf r') : natOf (a ++ r) < natOf (b ++ r') := by
  rw [natOf_append, natOf_append, hl]
  have h1 := natOf_lt a
  rw [hl] at h1
  have h2 : 2 ^ b.length * (natOf r + 1) ≤ 2 ^ b.length * natOf r' := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

private lemma natOf_replicate_lt (i : ℕ) :
    natOf (List.replicate i true) < natOf (List.replicate (i + 1) true) := by
  rw [List.replicate_succ, natOf_cons]
  simp
  omega

/- A node of the tree: a list of choices, a zero and ones. -/
private def node (p : List Bool) (k : ℕ) : List Bool := p ++ false :: List.replicate k true

private lemma length_node (p : List Bool) (k : ℕ) : (node p k).length = p.length + k + 1 := by
  simp [node]
  omega

private lemma exists_node {t : List Bool} (h : t.all id = false) : ∃ p k, t = node p k := by
  induction t using List.reverseRecOn with
  | nil => simp at h
  | append_singleton s b ih =>
    cases b with
    | false => exact ⟨s, 0, rfl⟩
    | true =>
      obtain ⟨p, k, rfl⟩ := ih (by simpa using h)
      exact ⟨p, k + 1, by simp [node, List.replicate_succ']⟩

private lemma all_node (p : List Bool) (k : ℕ) : (node p k).all id = false := by simp [node]

section Tree

variable {n w : ℕ} {v u lv : List Bool}

private lemma treeGate_leaf {p : List Bool} (hp : p.length = w) : treeGate n w (node p 0) v u lv =
    .andGate [natOf (word (rootBits w) (p.map (!·)) u lv),
      natOf (word (rootBits w) v (p.map (!·)) lv)] := by
  unfold treeGate
  rw [all_node, ite_eq_right (by simp), ite_eq_left (by simp [node, ← hp])]
  have : (node p 0).take w = p := by simp [node, ← hp]
  rw [this]
  rfl

private lemma treeGate_node {p : List Bool} {k : ℕ} (hp : p.length + (k + 1) = w) :
    treeGate n w (node p (k + 1)) v u lv =
      .orGate [natOf (word (node (true :: p) k) v u (true :: lv)),
        natOf (word (node (false :: p) k) v u (true :: lv))] := by
  have h1 : node p (k + 1) = node p k ++ [true] := by simp [node, List.replicate_succ']
  have h2 : (node p k).length = w := by rw [length_node]; omega
  unfold treeGate
  rw [all_node, ite_eq_right (by simp), h1, ite_eq_right (by simp [← h2]), ← h2, List.take_left]
  rfl

end Tree

/-! ### Well-formedness -/

/-- **Gates of the first level.** For all words `u` and `v` of `w` bits the gate `base u v` is a
constant, the disjunction of a single gate `i < n`, or the negation of a gate `i < n`. In the
circuits `circuit n w base N` the first gates are the input letters. -/
def BaseOk (n w : ℕ) (base : List Bool → List Bool → ACGate n) : Prop :=
  ∀ u v : List Bool, u.length = w → v.length = w →
    (∃ b, base u v = .const b) ∨ (∃ i < n, base u v = .orGate [i]) ∨
      ∃ i < n, base u v = .notGate i

/- A word longer than the first three fields is made of its fields. -/
private lemma eq_word_of_length {w : ℕ} {J : List Bool} (h : 3 * w + 1 < J.length) :
    ∃ t v u, t.length = w + 1 ∧ v.length = w ∧ u.length = w ∧
      J = word t v u (J.drop (3 * w + 1)) := by
  refine ⟨J.take (w + 1), (J.drop (w + 1)).take w, (J.drop (2 * w + 1)).take w, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · simp; omega
  · have h1 : J.drop (w + 1) = (J.drop (w + 1)).take w ++ J.drop (2 * w + 1) := by
      conv_lhs => rw [← List.take_append_drop w (J.drop (w + 1)), List.drop_drop]
      congr 2
      omega
    have h2 : J.drop (2 * w + 1) = (J.drop (2 * w + 1)).take w ++ J.drop (3 * w + 1) := by
      conv_lhs => rw [← List.take_append_drop w (J.drop (2 * w + 1)), List.drop_drop]
      congr 2
      omega
    conv_lhs => rw [← List.take_append_drop (w + 1) J, h1, h2]
    simp [word]

/-- A word all of whose letters are `true` is the word of `|l|` letters `true`, where `|l|` is its
length. -/
lemma eq_replicate_of_all {l : List Bool} (h : l.all id = true) :
    l = List.replicate l.length true :=
  List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by simpa using List.all_eq_true.mp h b hb⟩

/- **The kinds of gates.** A gate is an input letter or a constant, a gate of the first level, a
constant of a higher level, or a node of a tree of a higher level. -/
private lemma gate_cases (n w : ℕ) (base : List Bool → List Bool → ACGate n) (j : ℕ) :
    (∃ i, gateOf n w base (Computability.encodeNat j) = .var i ∧ i.val = j) ∨
    (∃ b, gateOf n w base (Computability.encodeNat j) = .const b) ∨
    (∃ t v u, t.length = w + 1 ∧ v.length = w ∧ u.length = w ∧ j = natOf (word t v u [true]) ∧
      gateOf n w base (Computability.encodeNat j) = base u v) ∨
    ∃ p k v u i, p.length + k = w ∧ v.length = w ∧ u.length = w ∧
      j = natOf (word (node p k) v u (List.replicate (i + 2) true)) ∧
      gateOf n w base (Computability.encodeNat j) =
        treeGate n w (node p k) v u (List.replicate (i + 1) true) := by
  by_cases h : (Computability.encodeNat j).length ≤ 3 * w + 1
  · unfold gateOf
    rw [ite_eq_left h, natOf_encodeNat]
    by_cases hj : j < n
    · exact .inl ⟨⟨j, hj⟩, by rw [dite_eq_left hj], rfl⟩
    · exact .inr (.inl ⟨false, by rw [dite_eq_right hj]⟩)
  · obtain ⟨t, v, u, ht, hv, hu, hJ⟩ := eq_word_of_length (w := w)
      (J := Computability.encodeNat j) (by omega)
    have hj : j = natOf (Computability.encodeNat j) := (natOf_encodeNat j).symm
    set lv := (Computability.encodeNat j).drop (3 * w + 1) with hlv
    have hlvlen : lv ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [hlv, List.length_drop, List.length_nil] at this
      omega
    by_cases h1 : lv = [true]
    · refine .inr (.inr (.inl ⟨t, v, u, ht, hv, hu, ?_, ?_⟩))
      · conv_lhs => rw [hj, hJ, h1]
      · rw [hJ, h1, gateOf_word_base ht hv hu]
    · by_cases h2 : lv.all id = true
      · obtain ⟨i, hi⟩ : ∃ i, lv.length = i + 2 := by
          refine ⟨lv.length - 2, ?_⟩
          have h3 := eq_replicate_of_all h2
          rcases hl : lv.length with _ | _ | m
          · exact absurd (List.eq_nil_of_length_eq_zero hl) hlvlen
          · rw [hl] at h3; exact absurd h3 h1
          · omega
        have h3 : lv = List.replicate (i + 2) true := by rw [← hi]; exact eq_replicate_of_all h2
        have hgate : gateOf n w base (Computability.encodeNat j) =
            treeGate n w t v u (List.replicate (i + 1) true) := by
          rw [hJ, h3, gateOf_word_tree ht hv hu]
        by_cases h4 : t.all id = true
        · refine .inr (.inl ⟨false, ?_⟩)
          rw [hgate, treeGate, ite_eq_left h4]
        · obtain ⟨p, k, rfl⟩ := exists_node (by simpa using h4 : t.all id = false)
          rw [length_node] at ht
          refine .inr (.inr (.inr ⟨p, k, v, u, i, by omega, hv, hu, ?_, hgate⟩))
          conv_lhs => rw [hj, hJ, h3]
      · refine .inr (.inl ⟨false, ?_⟩)
        unfold gateOf
        rw [ite_eq_right h, ite_eq_right h1, ite_eq_right h2]

section Circuit

variable {n w N : ℕ} {base : List Bool → List Bool → ACGate n}

/- The references of a node of a tree are smaller than its number. -/
private lemma treeGate_inputs {p v u : List Bool} {k i : ℕ} (hp : p.length + k = w)
    (hv : v.length = w) (hu : u.length = w) : ∀ r ∈ gateInputs (treeGate n w (node p k) v u
      (List.replicate (i + 1) true)),
        r < natOf (word (node p k) v u (List.replicate (i + 2) true)) := by
  intro r hr
  cases k with
  | zero =>
    rw [treeGate_leaf (by simpa using hp)] at hr
    simp only [gateInputs, List.mem_cons, List.not_mem_nil, or_false] at hr
    have h1 : (rootBits w).length = (node p 0).length := by
      rw [length_node, rootBits]; simp; omega
    rcases hr with rfl | rfl <;>
      exact natOf_lt_of_high (by simp [h1, hv, hu]; omega) (natOf_replicate_lt _)
  | succ k =>
    rw [treeGate_node (by omega)] at hr
    simp only [gateInputs, List.mem_cons, List.not_mem_nil, or_false] at hr
    have h2 : node p (k + 1) = node p k ++ [true] := by simp [node, List.replicate_succ']
    have h3 : (node p k).length = w := by rw [length_node]; omega
    have h4 := natOf_lt (node p k)
    have h5 : natOf (node p k) + 1 < 2 ^ (node p k).length := by
      have h6 : natOf (node p k) < natOf (List.replicate (p.length) true ++
          List.replicate (k + 1) true) := by
        have h7 : ∀ l : List Bool, natOf l ≤ natOf (List.replicate l.length true) := by
          intro l
          induction l with
          | nil => simp
          | cons b l ih => cases b <;> simp [List.replicate_succ] <;> omega
        have h8 := h7 p
        have h9 : natOf (false :: List.replicate k true) < natOf (List.replicate (k + 1) true) := by
          simp [List.replicate_succ]
        rw [node, natOf_append, natOf_append, List.length_replicate]
        have := Nat.mul_lt_mul_of_pos_left h9 (Nat.two_pow_pos p.length)
        omega
      have h10 := natOf_lt (List.replicate (p.length) true ++ List.replicate (k + 1) true)
      rw [List.length_append, List.length_replicate, List.length_replicate] at h10
      rw [length_node, Nat.add_assoc]
      omega
    have h6 : ∀ c : Bool, natOf (c :: node p k) < natOf (node p (k + 1)) := by
      intro c
      rw [h2, natOf_append, natOf_cons]
      have := Bool.toNat_le c
      simp
      omega
    have h7 : ∀ c : Bool, natOf (word (node (c :: p) k) v u (List.replicate (i + 2) true)) <
        natOf (word (node p (k + 1)) v u (List.replicate (i + 2) true)) := by
      intro c
      unfold word
      exact natOf_append_lt (by simp [node]; omega) (natOf_append_lt (by simp [node]; omega)
        (natOf_append_lt (by simp [node]; omega) (h6 c)))
    rcases hr with rfl | rfl
    · exact h7 true
    · exact h7 false

/-- Let every gate `base u v`, for words `u` and `v` of `w` bits, be a constant, the disjunction of
a single gate `i < n` or the negation of a gate `i < n` (`BaseOk`), and let there be
`n ≤ 2 ^ (3 * w + 1)` inputs. Then the circuit `circuit n w base N` is well formed: its gates
reference only earlier gates. -/
theorem wellFormed_circuit (hb : BaseOk n w base) (hn : n ≤ 2 ^ (3 * w + 1)) :
    WellFormedCircuit (circuit n w base N) := by
  intro j hj r hr
  rw [getElem_circuit hj] at hr
  rcases gate_cases n w base j with ⟨i, h, -⟩ | ⟨b, h⟩ | ⟨t, v, u, ht, hv, hu, hjw, h⟩ |
    ⟨p, k, v, u, i, hp, hv, hu, hjw, h⟩
  · rw [h] at hr; simp [gateInputs] at hr
  · rw [h] at hr; simp [gateInputs] at hr
  · have hlow : 2 ^ (3 * w + 1) ≤ j := by
      rw [hjw, word, natOf_append]
      have : (t ++ v ++ u).length = 3 * w + 1 := by simp [ht, hv, hu]; omega
      rw [this]
      simp
    rw [h] at hr
    rcases hb u v hu hv with ⟨b, h'⟩ | ⟨i, hi, h'⟩ | ⟨i, hi, h'⟩
    · rw [h'] at hr; simp [gateInputs] at hr
    · rw [h'] at hr
      simp only [gateInputs, List.mem_singleton] at hr
      omega
    · rw [h'] at hr
      simp only [gateInputs, List.mem_singleton] at hr
      omega
  · rw [h] at hr
    rw [hjw]
    exact treeGate_inputs hp hv hu r hr

/- Every gate of the circuit is one of the gates `gateOf`. -/
private lemma mem_circuit {g : ACGate n} (hg : g ∈ circuit n w base N) :
    ∃ j < N, g = gateOf n w base (Computability.encodeNat j) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ⟨j, by simpa using hj, getElem_circuit hj⟩

/- The kinds of gates, up to their references. -/
private lemma gate_kinds (hb : BaseOk n w base) (j : ℕ) :
    (∃ i, gateOf n w base (Computability.encodeNat j) = .var i) ∨
    (∃ b, gateOf n w base (Computability.encodeNat j) = .const b) ∨
    (∃ i, gateOf n w base (Computability.encodeNat j) = .notGate i) ∨
    (∃ l, l.length ≤ 2 ∧ gateOf n w base (Computability.encodeNat j) = .orGate l) ∨
    ∃ l, l.length ≤ 2 ∧ gateOf n w base (Computability.encodeNat j) = .andGate l := by
  rcases gate_cases n w base j with ⟨i, h, -⟩ | ⟨b, h⟩ | ⟨t, v, u, ht, hv, hu, hjw, h⟩ |
    ⟨p, k, v, u, i, hp, hv, hu, hjw, h⟩
  · exact .inl ⟨i, h⟩
  · exact .inr (.inl ⟨b, h⟩)
  · rcases hb u v hu hv with ⟨b, h'⟩ | ⟨i, hi, h'⟩ | ⟨i, hi, h'⟩
    · exact .inr (.inl ⟨b, h.trans h'⟩)
    · exact .inr (.inr (.inr (.inl ⟨[i], by simp, h.trans h'⟩)))
    · exact .inr (.inr (.inl ⟨i, h.trans h'⟩))
  · cases k with
    | zero =>
      rw [treeGate_leaf (by simpa using hp)] at h
      exact .inr (.inr (.inr (.inr ⟨_, by simp, h⟩)))
    | succ k =>
      rw [treeGate_node (by omega)] at h
      exact .inr (.inr (.inr (.inl ⟨_, by simp, h⟩)))

/-- Let every gate `base u v`, for words `u` and `v` of `w` bits, be a constant, the disjunction of
a single gate `i < n` or the negation of a gate `i < n` (`BaseOk`). Then the circuit
`circuit n w base N` has no `mod` gates. -/
theorem modFree_circuit (hb : BaseOk n w base) : IsModFree (circuit n w base N) := by
  intro g hg
  obtain ⟨j, -, rfl⟩ := mem_circuit hg
  rcases gate_kinds hb j with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨l, hl, h⟩ | ⟨l, hl, h⟩ <;> rw [h] <;>
    trivial

/-- Let every gate `base u v`, for words `u` and `v` of `w` bits, be a constant, the disjunction of
a single gate `i < n` or the negation of a gate `i < n` (`BaseOk`). Then the circuit
`circuit n w base N` has fan-in at most two: its conjunctions, disjunctions and `mod` gates have at
most two references. -/
theorem fanIn_circuit (hb : BaseOk n w base) : IsFanInLeTwo (circuit n w base N) := by
  intro g hg
  obtain ⟨j, -, rfl⟩ := mem_circuit hg
  rcases gate_kinds hb j with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨l, hl, h⟩ | ⟨l, hl, h⟩ <;> rw [h]
  · trivial
  · trivial
  · trivial
  · exact hl
  · exact hl

end Circuit

/-! ### Depth -/

section Depth

variable {n w N : ℕ} {base : List Bool → List Bool → ACGate n}

private lemma gateDepthOf_pair_le {ds : List ℕ} {D : ℕ} {l : List ℕ}
    (h : ∀ r ∈ l, ds.getD r 0 ≤ D) :
    List.foldr max 0 (l.map fun a => ds.getD a 0) + 1 ≤ D + 1 := by
  refine Nat.succ_le_succ ?_
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/- The gates that reference only gates of depth at most `D` have depth at most `D + 1`. -/
private lemma gateDep_le_succ {C : List (ACGate n)} (hC : WellFormedCircuit C) {j D : ℕ}
    (hj : j < C.length) (h : ∀ r ∈ gateInputs C[j], gateDep C r ≤ D) : gateDep C j ≤ D + 1 := by
  rw [gateDep_eq hC hj]
  cases hg : C[j] with
  | var => simp [gateDepthOf]
  | const => simp [gateDepthOf]
  | notGate a =>
    rw [hg] at h
    exact Nat.succ_le_succ (h a (by simp [gateInputs]))
  | andGate l => rw [hg] at h; exact gateDepthOf_pair_le h
  | orGate l => rw [hg] at h; exact gateDepthOf_pair_le h
  | modGate m l => rw [hg] at h; exact gateDepthOf_pair_le h

/- The gate with the number of a given word. -/
private lemma getElem_circuit_word {t v u : List Bool} {i : ℕ}
    (hj : natOf (word t v u (List.replicate (i + 1) true)) < (circuit n w base N).length) :
    (circuit n w base N)[natOf (word t v u (List.replicate (i + 1) true))] =
      gateOf n w base (word t v u (List.replicate (i + 1) true)) := by
  rw [getElem_circuit hj, encodeNat_word]

private lemma length_rootBits (w : ℕ) : (rootBits w).length = w + 1 := by simp [rootBits]

/- The depth of the nodes of a tree, given the depth of the gates of the preceding level. -/
private lemma gateDep_node (hb : BaseOk n w base) (hn : n ≤ 2 ^ (3 * w + 1)) {i D : ℕ}
    (ih : ∀ v u : List Bool, v.length = w → u.length = w →
      natOf (word (rootBits w) v u (List.replicate (i + 1) true)) < N →
        gateDep (circuit n w base N) (natOf (word (rootBits w) v u
          (List.replicate (i + 1) true))) ≤ D) {v u : List Bool} (hv : v.length = w)
    (hu : u.length = w) (k : ℕ) : ∀ p : List Bool, p.length + k = w →
      natOf (word (node p k) v u (List.replicate (i + 2) true)) < N →
        gateDep (circuit n w base N) (natOf (word (node p k) v u (List.replicate (i + 2) true))) ≤
          D + 1 + k := by
  have hwf : WellFormedCircuit (circuit n w base N) := wellFormed_circuit hb hn
  induction k with
  | zero =>
    intro p hp hN
    have hj : natOf (word (node p 0) v u (List.replicate (i + 1 + 1) true)) <
        (circuit n w base N).length := by simpa using hN
    have hg := getElem_circuit_word hj
    rw [gateOf_word_tree (by rw [length_node]; omega) hv hu,
      treeGate_leaf (by simpa using hp)] at hg
    refine gateDep_le_succ hwf hj fun r hr => ?_
    have hrlt := hwf _ hj r hr
    rw [hg] at hr
    simp only [gateInputs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ih _ _ (by simpa using hp) hu (hrlt.trans hN)
    · exact ih _ _ hv (by simpa using hp) (hrlt.trans hN)
  | succ k ihk =>
    intro p hp hN
    have hj : natOf (word (node p (k + 1)) v u (List.replicate (i + 1 + 1) true)) <
        (circuit n w base N).length := by simpa using hN
    have hg := getElem_circuit_word hj
    rw [gateOf_word_tree (by rw [length_node]; omega) hv hu, treeGate_node (by omega)] at hg
    refine gateDep_le_succ hwf hj fun r hr => ?_
    have hrlt := hwf _ hj r hr
    rw [hg] at hr
    simp only [gateInputs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ihk (true :: p) (by simp; omega) (hrlt.trans hN)
    · exact ihk (false :: p) (by simp; omega) (hrlt.trans hN)

/- The depth of the gates of level `i + 1`. -/
private lemma gateDep_level (hb : BaseOk n w base) (hn : n ≤ 2 ^ (3 * w + 1)) (i : ℕ) :
    (∀ t v u : List Bool, t.length = w + 1 → v.length = w → u.length = w →
      natOf (word t v u [true]) < N →
        gateDep (circuit n w base N) (natOf (word t v u [true])) ≤ 1) ∧
    ∀ v u : List Bool, v.length = w → u.length = w →
      natOf (word (rootBits w) v u (List.replicate (i + 1) true)) < N →
        gateDep (circuit n w base N) (natOf (word (rootBits w) v u
          (List.replicate (i + 1) true))) ≤ 1 + i * (w + 1) := by
  have hwf : WellFormedCircuit (circuit n w base N) := wellFormed_circuit hb hn
  have hone : ∀ t v u : List Bool, t.length = w + 1 → v.length = w → u.length = w →
      natOf (word t v u [true]) < N →
        gateDep (circuit n w base N) (natOf (word t v u [true])) ≤ 1 := by
    intro t v u ht hv hu hN
    have hj : natOf (word t v u (List.replicate (0 + 1) true)) < (circuit n w base N).length := by
      simpa using hN
    have hg := getElem_circuit_word hj
    simp only [Nat.zero_add, List.replicate_one] at hj hg
    refine gateDep_le_succ hwf hj fun r hr => ?_
    rw [hg, gateOf_word_base ht hv hu] at hr
    have hrn : r < n := by
      rcases hb u v hu hv with ⟨b, h'⟩ | ⟨i, hi, h'⟩ | ⟨i, hi, h'⟩ <;>
        (rw [h'] at hr; simp only [gateInputs, List.mem_singleton, List.not_mem_nil] at hr) <;>
        omega
    have hrN : r < (circuit n w base N).length := by
      have hr' : r ∈ gateInputs (circuit n w base N)[natOf (word t v u [true])] := by
        rw [hg, gateOf_word_base ht hv hu]; exact hr
      have := hwf _ hj r hr'
      omega
    have hrlen : (Computability.encodeNat r).length ≤ 3 * w + 1 :=
      length_encodeNat_le_iff.mpr (by omega)
    rw [gateDep_eq hwf hrN, getElem_circuit hrN, gateOf, ite_eq_left hrlen, natOf_encodeNat,
      dite_eq_left hrn]
    simp [gateDepthOf]
  refine ⟨hone, ?_⟩
  induction i with
  | zero =>
    intro v u hv hu hN
    simpa using hone _ v u (length_rootBits w) hv hu (by simpa using hN)
  | succ i ih =>
    intro v u hv hu hN
    have := gateDep_node hb hn ih hv hu w [] (by simp) hN
    refine this.trans (le_of_eq ?_)
    ring

/-- **Depth.** Let every gate `base u v`, for words `u` and `v` of `w` bits, be a constant, the
disjunction of a single gate `i < n` or the negation of a gate `i < n` (`BaseOk`), and let there be
`n ≤ 2 ^ (3 * w + 1)` inputs. A circuit `circuit n w base N` with `N ≤ 2 ^ (3 * w + 1 + (T + 1))`
gates, whose level fields thus have at most `T + 1` letters, has depth at most `1 + T * (w + 1)`. -/
theorem circuitDepth_circuit_le (hb : BaseOk n w base) (hn : n ≤ 2 ^ (3 * w + 1)) {T : ℕ}
    (hN : N ≤ 2 ^ (3 * w + 1 + (T + 1))) :
    circuitDepth (circuit n w base N) ≤ 1 + T * (w + 1) := by
  have hwf : WellFormedCircuit (circuit n w base N) := wellFormed_circuit hb hn
  refine circuitDepth_le fun j hj => ?_
  have hjN : j < N := by simpa using hj
  rcases gate_cases n w base j with ⟨i, h, -⟩ | ⟨b, h⟩ | ⟨t, v, u, ht, hv, hu, hjw, h⟩ |
    ⟨p, k, v, u, i, hp, hv, hu, hjw, h⟩
  · rw [gateDep_eq hwf hj, getElem_circuit hj, h]; simp [gateDepthOf]
  · rw [gateDep_eq hwf hj, getElem_circuit hj, h]; simp [gateDepthOf]
  · subst hjw
    exact ((gateDep_level hb hn 0).1 t v u ht hv hu hjN).trans (by omega)
  · -- a node of a tree: one more than a gate of the preceding level or of the same tree
    have hi : i + 1 ≤ T := by
      by_contra hi
      have h1 : 2 ^ (3 * w + 1 + (T + 1)) ≤ j := by
        have h2 : (node p k ++ v ++ u).length = 3 * w + 1 := by
          simp [length_node, hv, hu]; omega
        rw [hjw, word, natOf_append, h2, pow_add]
        refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
        have h3 : ∀ m, 2 ^ m ≤ natOf (List.replicate (m + 1) true) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [List.replicate_succ, natOf_cons, pow_succ]; simp; omega
        calc 2 ^ (T + 1) ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ _ := h3 (i + 1)
      omega
    subst hjw
    refine (gateDep_node hb hn (gateDep_level hb hn i).2 hv hu k p hp hjN).trans ?_
    have : (i + 1) * (w + 1) ≤ T * (w + 1) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

end Depth

/-! ### Values -/

/-- The value of a gate of the first level under the assignment `a` of `n` input letters: a constant
has its own value, the disjunction of a single gate `i` the value of the input letter with index
`i`, and the negation of gate `i` the negation of that value, where an input letter with an index
`i ≥ n` counts as `false`. All other gates get the value `false`. -/
def litVal {n : ℕ} (a : Fin n → Bool) : ACGate n → Bool
  | .const b => b
  | .orGate [i] => if h : i < n then a ⟨i, h⟩ else false
  | .notGate i => !(if h : i < n then a ⟨i, h⟩ else false)
  | _ => false

/-- The words `u` and `v` are joined by a path of exactly `2 ^ i` steps of the relation `E`, defined
by repeated squaring: for `i = 0` this is `E u v`, and for `i + 1` there is a word `m` of `w` bits
such that `u` and `m`, and `m` and `v`, are joined by paths of exactly `2 ^ i` steps. -/
def Path (w : ℕ) (E : List Bool → List Bool → Prop) : ℕ → List Bool → List Bool → Prop
  | 0, u, v => E u v
  | i + 1, u, v => ∃ m : List Bool, m.length = w ∧ Path w E i u m ∧ Path w E i m v

section Value

variable {n w N : ℕ} {base : List Bool → List Bool → ACGate n}

/-- **Values.** Let every gate `base u v`, for words `u` and `v` of `w` bits, be a constant, the
disjunction of a single gate `i < n` or the negation of a gate `i < n` (`BaseOk`), let there be
`n ≤ 2 ^ (3 * w + 1)` inputs, and let `a` be an assignment of them. For words `u` and `v` of `w`
bits, consider the root gate of level `i + 1` with target `v` and source `u`, whose number is
written by `rootBits w`, `v`, `u` and `i + 1` letters `true`, and suppose that this number is less
than `N`. Its value in the circuit `circuit n w base N` is `true` exactly when `u` and `v` are
joined by a path of exactly `2 ^ i` steps, through words of `w` bits, of the relation that holds for
`u'` and `v'` when the gate `base u' v'` has the value `true` on `a` (`litVal`). -/
theorem gateVal_level (hb : BaseOk n w base) (hn : n ≤ 2 ^ (3 * w + 1)) (a : Fin n → Bool)
    (i : ℕ) : ∀ v u : List Bool, v.length = w → u.length = w →
      natOf (word (rootBits w) v u (List.replicate (i + 1) true)) < N →
        (gateVal (circuit n w base N) a (natOf (word (rootBits w) v u
          (List.replicate (i + 1) true))) = true ↔
            Path w (fun u v => litVal a (base u v) = true) i u v) := by
  have hwf : WellFormedCircuit (circuit n w base N) := wellFormed_circuit hb hn
  induction i with
  | zero =>
    intro v u hv hu hN
    have hj : natOf (word (rootBits w) v u (List.replicate (0 + 1) true)) <
        (circuit n w base N).length := by simpa using hN
    have hg := getElem_circuit_word hj
    simp only [Nat.zero_add, List.replicate_one] at hj hg hN ⊢
    have hinp := hwf _ hj
    rw [hg, gateOf_word_base (length_rootBits w) hv hu] at hinp
    rw [gateVal_eq hwf a hj, hg, gateOf_word_base (length_rootBits w) hv hu]
    have hlit : ∀ r, r ∈ gateInputs (base u v) → ∀ hrn : r < n,
        (circuitEval (circuit n w base N) a).getD r false = a ⟨r, hrn⟩ := by
      intro r hr hrn
      have hrN : r < (circuit n w base N).length := (hinp r hr).trans hj
      have hrlen : (Computability.encodeNat r).length ≤ 3 * w + 1 :=
        length_encodeNat_le_iff.mpr (by omega)
      have h := gateVal_eq hwf a hrN
      rw [getElem_circuit hrN, gateOf, ite_eq_left hrlen] at h
      simp only [natOf_encodeNat, hrn, ↓reduceDIte] at h
      exact h
    change _ ↔ litVal a (base u v) = true
    rcases hb u v hu hv with ⟨b, h'⟩ | ⟨r, hr, h'⟩ | ⟨r, hr, h'⟩
    · rw [h']; rfl
    · rw [h'] at hlit ⊢
      have := hlit r (by simp [gateInputs]) hr
      simp only [gateValue, List.any_cons, List.any_nil, Bool.or_false, litVal, hr, ↓reduceDIte]
      rw [this]
    · rw [h'] at hlit ⊢
      have := hlit r (by simp [gateInputs]) hr
      simp only [gateValue, litVal, hr, ↓reduceDIte]
      rw [this]
  | succ i ih =>
    intro v u hv hu hN
    have hnode : ∀ k p, p.length + k = w →
        natOf (word (node p k) v u (List.replicate (i + 2) true)) < N →
        (gateVal (circuit n w base N) a
          (natOf (word (node p k) v u (List.replicate (i + 2) true))) = true ↔
            ∃ q : List Bool, q.length = k ∧
              Path w (fun u v => litVal a (base u v) = true) i u ((q ++ p).map (!·)) ∧
              Path w (fun u v => litVal a (base u v) = true) i ((q ++ p).map (!·)) v) := by
      intro k
      induction k with
      | zero =>
        intro p hp hN
        have hj : natOf (word (node p 0) v u (List.replicate (i + 1 + 1) true)) <
            (circuit n w base N).length := by simpa using hN
        have hg := getElem_circuit_word hj
        rw [gateOf_word_tree (by rw [length_node]; omega) hv hu,
          treeGate_leaf (by simpa using hp)] at hg
        have hrlt := hwf _ hj
        rw [hg] at hrlt
        simp only [gateInputs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at hrlt
        have h1 := ih _ _ (by simpa using hp) hu (hrlt.1.trans hN)
        have h2 := ih _ _ hv (by simpa using hp) (hrlt.2.trans hN)
        rw [gateVal_eq hwf a hj, hg]
        simp only [gateValue, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        refine (and_congr h1 h2).trans ⟨fun h => ⟨[], rfl, h⟩, ?_⟩
        rintro ⟨q, hq, h⟩
        obtain rfl := List.eq_nil_of_length_eq_zero hq
        exact h
      | succ k ihk =>
        intro p hp hN
        have hj : natOf (word (node p (k + 1)) v u (List.replicate (i + 1 + 1) true)) <
            (circuit n w base N).length := by simpa using hN
        have hg := getElem_circuit_word hj
        rw [gateOf_word_tree (by rw [length_node]; omega) hv hu, treeGate_node (by omega)] at hg
        have hrlt := hwf _ hj
        rw [hg] at hrlt
        simp only [gateInputs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at hrlt
        have h1 := ihk (true :: p) (by simp; omega) (hrlt.1.trans hN)
        have h2 := ihk (false :: p) (by simp; omega) (hrlt.2.trans hN)
        rw [gateVal_eq hwf a hj, hg]
        simp only [gateValue, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        refine (or_congr h1 h2).trans ?_
        constructor
        · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
          · exact ⟨q ++ [true], by simp [hq], by simpa using h⟩
          · exact ⟨q ++ [false], by simp [hq], by simpa using h⟩
        · rintro ⟨q, hq, h⟩
          rcases List.eq_nil_or_concat q with rfl | ⟨q, c, rfl⟩
          · simp at hq
          · have hq' : q.length = k := by simpa using hq
            cases c with
            | true => exact .inl ⟨q, hq', by simpa using h⟩
            | false => exact .inr ⟨q, hq', by simpa using h⟩
    refine (hnode w [] (by simp) hN).trans ?_
    simp only [List.append_nil, Path]
    constructor
    · rintro ⟨q, hq, h⟩
      exact ⟨q.map (!·), by simpa using hq, h⟩
    · rintro ⟨m, hm, h⟩
      refine ⟨m.map (!·), by simpa using hm, ?_⟩
      have : (m.map (!·)).map (!·) = m := by simp [Function.comp_def]
      rw [this]
      exact h

end Value

/-! ### Exact paths and reachability -/

open Relation

/- With a loop at the target, a path can be prolonged. -/
private lemma relatesInSteps_of_le {V : Type*} {R : V → V → Prop} {u v : V} {n m : ℕ} (hv : R v v)
    (h : RelatesInSteps R u v n) (hnm : n ≤ m) : RelatesInSteps R u v m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact .tail _ _ _ _ ih hv

/-- The relation `E` on words, restricted to the words of `w` bits. -/
def onWords (w : ℕ) (E : List Bool → List Bool → Prop) (u v : List.Vector Bool w) : Prop :=
  E u.1 v.1

private lemma path_iff {w : ℕ} {E : List Bool → List Bool → Prop} (i : ℕ)
    (u v : List.Vector Bool w) :
    Path w E i u.1 v.1 ↔ RelatesInSteps (onWords w E) u v (2 ^ i) := by
  induction i generalizing u v with
  | zero =>
    constructor
    · intro h
      exact .single h
    · intro h
      obtain ⟨t, ht, hR⟩ := h.succ
      obtain rfl := ht.zero
      exact hR
  | succ i ih =>
    rw [pow_succ, Nat.mul_two]
    constructor
    · rintro ⟨m, hm, h1, h2⟩
      exact ((ih u ⟨m, hm⟩).mp h1).trans ((ih ⟨m, hm⟩ v).mp h2)
    · intro h
      obtain ⟨z, h1, h2⟩ := Savitch.relatesInSteps_split h (2 ^ i) (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel] at h2
      exact ⟨z.1, z.2, (ih u z).mpr h1, (ih z v).mpr h2⟩

/-- **Repeated squaring decides reachability.** Let `u` and `v` be words of `w` bits with `E v v`, a
loop at the target. Then `u` and `v` are joined by a path of exactly `2 ^ w` steps of `E` through
words of `w` bits exactly when `v` can be reached from `u` in finitely many steps, possibly none, of
`E` through words of `w` bits. -/
theorem path_iff_reflTransGen {w : ℕ} {E : List Bool → List Bool → Prop}
    (u v : List.Vector Bool w) (hv : E v.1 v.1) :
    Path w E w u.1 v.1 ↔ ReflTransGen (onWords w E) u v := by
  rw [path_iff]
  constructor
  · exact RelatesInSteps.reflTransGen
  · intro h
    obtain ⟨n, hp, hn⟩ := h.relatesInSteps_lt_encard
    have hcard := hn.trans_le (Set.encard_le_encard (Set.subset_univ _))
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, card_vector, Fintype.card_bool] at hcard
    exact relatesInSteps_of_le hv hp (Nat.cast_lt.mp hcard).le

end Cslib.Complexity.ReachabilityCircuit

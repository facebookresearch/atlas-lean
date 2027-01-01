/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Defs
import CSLibExt.Computability.Complexity.ACGateBridge
import Mathlib.Tactic.IntervalCases

/-!
# Combinators for flat circuits

Size-accounted constructions on flat Boolean circuits (lists of `ACGate`s), with their
evaluation, well-formedness and mod-freeness:

* `substGate`: a gate with its references shifted by an offset and its input gates replaced by
  given gates; `appendSubst A B σ` places a circuit `B` after `A`, reading the inputs of `B`
  through the gates `σ`;
* `concatCircuits`: several circuits side by side, with the positions `concatOut` of their
  outputs;
* `substCircuit D bits`: the circuit `D` with input $j$ replaced by the circuit `bits j`;
* `padOutput`, `negCircuit`, `xorConst`, `muxCircuit`, `lookupCircuit`: outputs made total,
  negation, XOR with a constant, multiplexers and lookup circuits for functions of few inputs.

These are the circuit manipulations of the reconstruction step of the Nisan–Wigderson
generator.

## References

* [S. Vadhan, *Pseudorandomness* (§7.4.2, Theorem 7.24)][vadhan2012pseudorandomness]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.FlatCircuit

open Cslib.Complexity.Classes

set_option autoImplicit false

variable {m n : ℕ}

/-- **Substituted gate.** For an offset $k$ and gates $\sigma_j$ on $n$ inputs, one for each input
$j$ of a gate $g$ on $m$ inputs: an input gate $x_j$ becomes $\sigma_j$, a constant stays, and the
references of a negation, and, or or mod gate are increased by $k$. -/
def substGate (k : ℕ) (σ : Fin m → ACGate n) : ACGate m → ACGate n
  | .var j => σ j
  | .const b => .const b
  | .notGate r => .notGate (r + k)
  | .andGate l => .andGate (l.map (· + k))
  | .orGate l => .orGate (l.map (· + k))
  | .modGate q l => .modGate q (l.map (· + k))

/-- **Circuit after a circuit.** The circuit $A$ followed by the gates of $B$ substituted with
offset $|A|$ and input gates $\sigma$: the copy of $B$ reads the gates $\sigma_j$ for its
inputs. -/
def appendSubst (A : List (ACGate n)) (B : List (ACGate m)) (σ : Fin m → ACGate n) :
    List (ACGate n) :=
  A ++ B.map (substGate A.length σ)

private theorem getElem?_append_add (vs E : List Bool) (r : ℕ) :
    (vs ++ E)[r + vs.length]? = E[r]? := by
  rw [List.getElem?_append_right (by omega)]
  simp

private theorem getD_append_add (vs E : List Bool) (r : ℕ) :
    (vs ++ E).getD (r + vs.length) false = E.getD r false := by
  simp [List.getD_eq_getElem?_getD, getElem?_append_add]

private theorem gateValue_substGate (vs E : List Bool) (a : Fin n → Bool) (σ : Fin m → ACGate n)
    (y : Fin m → Bool) (hσ : ∀ j, gateValue (vs ++ E) a (σ j) = y j) (g : ACGate m) :
    gateValue (vs ++ E) a (substGate vs.length σ g) = gateValue E y g := by
  cases g with
  | var j => exact hσ j
  | const b => rfl
  | notGate r => simp [substGate, gateValue, getElem?_append_add]
  | andGate l => simp [substGate, gateValue, List.all_map, Function.comp_def, getElem?_append_add]
  | orGate l => simp [substGate, gateValue, List.any_map, Function.comp_def, getElem?_append_add]
  | modGate q l =>
    simp [substGate, gateValue, List.filter_map, Function.comp_def, getElem?_append_add]

private theorem foldl_map_substGate (D : List (ACGate m)) (vs : List Bool) (a : Fin n → Bool)
    (σ : Fin m → ACGate n) (y : Fin m → Bool)
    (hσ : ∀ j E, gateValue (vs ++ E) a (σ j) = y j) :
    (D.map (substGate vs.length σ)).foldl (fun ws g => ws ++ [gateValue ws a g]) vs =
      vs ++ circuitEval D y := by
  induction D using List.reverseRecOn with
  | nil => simp [circuitEval]
  | append_singleton C g ih =>
    rw [List.map_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [gateValue_substGate vs (circuitEval C y) a σ y (fun j => hσ j _)]
    simp [circuitEval, List.foldl_append]

/-- **Evaluation after a circuit.** If every substituted input gate $\sigma_j$ has the value
$y_j$ after the gates of $A$, then the gate values of `appendSubst A B σ` are those of $A$
followed by those of $B$ on $y$. -/
theorem circuitEval_appendSubst (A : List (ACGate n)) (B : List (ACGate m))
    (σ : Fin m → ACGate n) (a : Fin n → Bool) (y : Fin m → Bool)
    (hσ : ∀ j E, gateValue (circuitEval A a ++ E) a (σ j) = y j) :
    circuitEval (appendSubst A B σ) a = circuitEval A a ++ circuitEval B y := by
  have h := foldl_map_substGate B (circuitEval A a) a σ y hσ
  rw [length_circuitEval] at h
  unfold appendSubst
  rw [show circuitEval (A ++ B.map (substGate A.length σ)) a =
    (B.map (substGate A.length σ)).foldl (fun ws g => ws ++ [gateValue ws a g])
      (circuitEval A a) from List.foldl_append ..]
  exact h

/-- **Size after a circuit.** The circuit `appendSubst A B σ` has $|A| + |B|$ gates. -/
@[simp] theorem length_appendSubst (A : List (ACGate n)) (B : List (ACGate m))
    (σ : Fin m → ACGate n) : (appendSubst A B σ).length = A.length + B.length := by
  simp [appendSubst]

private theorem mem_gateInputs_substGate {k : ℕ} {σ : Fin m → ACGate n} {g : ACGate m} {r : ℕ}
    (hr : r ∈ gateInputs (substGate k σ g)) :
    (∃ r' ∈ gateInputs g, r = r' + k) ∨ ∃ j, r ∈ gateInputs (σ j) := by
  cases g with
  | var j => exact Or.inr ⟨j, hr⟩
  | const b => simp [substGate, gateInputs] at hr
  | notGate r' => simp [substGate, gateInputs] at hr ⊢; omega
  | andGate l => simp [substGate, gateInputs] at hr ⊢; grind
  | orGate l => simp [substGate, gateInputs] at hr ⊢; grind
  | modGate q l => simp [substGate, gateInputs] at hr ⊢; grind

/-- **Admissibility after a circuit.** If $A$ and $B$ are admissible circuits and every
substituted input gate $\sigma_j$ is not a mod gate and reads only gates of $A$, then
`appendSubst A B σ` is admissible. -/
theorem isCircuit_appendSubst {A : List (ACGate n)} {B : List (ACGate m)}
    {σ : Fin m → ACGate n} (hA : IsCircuit A) (hB : IsCircuit B)
    (hσ : ∀ j, ∀ r ∈ gateInputs (σ j), r < A.length) (hσm : ∀ j, IsModFree [σ j]) :
    IsCircuit (appendSubst A B σ) := by
  obtain ⟨hAw, hAm⟩ := hA
  obtain ⟨hBw, hBm⟩ := hB
  refine ⟨?_, ?_⟩
  · intro t ht r hr
    unfold appendSubst at ht hr
    by_cases htA : t < A.length
    · rw [List.getElem_append_left htA] at hr
      exact hAw t htA r hr
    · rw [List.getElem_append_right (by omega)] at hr
      simp only [List.getElem_map] at hr
      rcases mem_gateInputs_substGate hr with ⟨r', hr', rfl⟩ | ⟨j, hj⟩
      · have := hBw (t - A.length) (by simp at ht; omega) r' hr'
        omega
      · have := hσ j r hj
        omega
  · intro g hg
    unfold appendSubst at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hAm g hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      have h' := hBm g' hg'
      cases g' with
      | var j => exact hσm j _ (List.mem_singleton_self _)
      | modGate q l => exact h'.elim
      | _ => trivial

/-! ### Outputs -/

/-- **Computing circuits are nonempty.** A circuit that computes a function has a gate. -/
theorem ne_nil_of_computes {C : List (ACGate n)} {h : (Fin n → Bool) → Bool}
    (hC : Computes C h) : C ≠ [] := by
  rintro rfl
  have := hC (fun _ => false)
  simp [circuitEval] at this

private theorem getD_pred_length_circuitEval {C : List (ACGate n)} (hC : C ≠ []) (a : Fin n → Bool)
    (E : List Bool) :
    (circuitEval C a ++ E).getD (C.length - 1) false = output C a := by
  have hlen : 0 < C.length := List.length_pos_iff.2 hC
  have hl := length_circuitEval C a
  rw [List.getD_append _ _ _ _ (by omega)]
  simp [output, List.getD_eq_getElem?_getD, List.getLast?_eq_getElem?, hl]

/-- **Total output.** The circuit $D$ preceded by the constant false, so that its last gate is
the output of $D$ with the empty circuit giving false. -/
def padOutput (D : List (ACGate n)) : List (ACGate n) :=
  appendSubst [.const false] D .var

/-- **Total output computes the output.** The circuit `padOutput D` computes the output of
$D$ and is admissible when $D$ is, with one more gate. -/
theorem computes_padOutput (D : List (ACGate n)) : Computes (padOutput D) (output D) := by
  intro a
  rw [padOutput, circuitEval_appendSubst _ _ _ a a (fun _ _ => rfl)]
  have h0 : circuitEval [ACGate.const false] a = [false] := rfl
  rw [List.getLast?_append, h0]
  rcases h : (circuitEval D a).getLast? with _ | b <;> simp [output, h]

/-- **Admissibility of the total output.** If $D$ is admissible, so is `padOutput D`. -/
theorem isCircuit_padOutput {D : List (ACGate n)} (hD : IsCircuit D) :
    IsCircuit (padOutput D) :=
  isCircuit_appendSubst ⟨fun j hj => by
      rw [List.length_singleton, Nat.lt_one_iff] at hj; subst hj; simp [gateInputs],
    by simp [IsModFree]⟩ hD (fun _ r hr => by simp [gateInputs] at hr)
    (fun _ => by simp [IsModFree])

/-- **Size of the total output.** The circuit `padOutput D` has $|D| + 1$ gates. -/
@[simp] theorem length_padOutput (D : List (ACGate n)) :
    (padOutput D).length = D.length + 1 := by
  simp [padOutput]; omega

/-! ### Concatenation -/

/-- **Circuits side by side.** The circuits of the list placed one after another, each with its
references shifted past the circuits before it; all read the same inputs. -/
def concatCircuits : List (List (ACGate n)) → List (ACGate n)
  | [] => []
  | C :: Cs => appendSubst C (concatCircuits Cs) .var

/-- **Output positions in a concatenation.** Position $k$ is the index of the last gate of the
$k$-th circuit in `concatCircuits`. -/
def concatOut : List (List (ACGate n)) → ℕ → ℕ
  | [], _ => 0
  | C :: _, 0 => C.length - 1
  | C :: Cs, k + 1 => C.length + concatOut Cs k

/-- **Size of a concatenation.** The circuits placed side by side have as many gates as all of
them together. -/
@[simp] theorem length_concatCircuits (Cs : List (List (ACGate n))) :
    (concatCircuits Cs).length = (Cs.map List.length).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => simp [concatCircuits, ih]

/-- **Outputs in a concatenation.** If the circuits $C_0, \dots, C_{r-1}$ are nonempty, then for
$k < r$ position $k$ of `concatOut` is a gate of the concatenation, and the value there, also
after further gates, is the output of $C_k$. -/
theorem concatOut_spec (Cs : List (List (ACGate n))) (hne : ∀ C ∈ Cs, C ≠ [])
    (a : Fin n → Bool) (k : ℕ) (hk : k < Cs.length) :
    concatOut Cs k < (concatCircuits Cs).length ∧
      ∀ E, (circuitEval (concatCircuits Cs) a ++ E).getD (concatOut Cs k) false =
        output (Cs[k]'hk) a := by
  induction Cs generalizing k with
  | nil => simp at hk
  | cons C Cs ih =>
    have hC : C ≠ [] := hne C (by simp)
    have hlen : 0 < C.length := List.length_pos_iff.2 hC
    have hev : circuitEval (concatCircuits (C :: Cs)) a =
        circuitEval C a ++ circuitEval (concatCircuits Cs) a :=
      circuitEval_appendSubst _ _ _ a a (fun _ _ => rfl)
    cases k with
    | zero =>
      refine ⟨by simp [concatOut, concatCircuits]; omega, fun E => ?_⟩
      rw [hev, List.append_assoc]
      exact getD_pred_length_circuitEval hC a _
    | succ k =>
      obtain ⟨h1, h2⟩ := ih (fun C' hC' => hne C' (by simp [hC'])) k (by simpa using hk)
      refine ⟨by simp only [concatOut, concatCircuits, length_appendSubst] at h1 ⊢; omega,
        fun E => ?_⟩
      rw [hev, List.append_assoc]
      simp only [concatOut, List.getElem_cons_succ]
      have := getD_append_add (circuitEval C a) (circuitEval (concatCircuits Cs) a ++ E)
        (concatOut Cs k)
      rw [length_circuitEval] at this
      rw [Nat.add_comm, this, h2]

/-- **Admissibility of a concatenation.** Admissible circuits placed side by side form an
admissible circuit. -/
theorem isCircuit_concatCircuits (Cs : List (List (ACGate n))) (h : ∀ C ∈ Cs, IsCircuit C) :
    IsCircuit (concatCircuits Cs) := by
  induction Cs with
  | nil => exact ⟨fun j hj => by simp [concatCircuits] at hj, by simp [IsModFree, concatCircuits]⟩
  | cons C Cs ih =>
    exact isCircuit_appendSubst (h C (by simp)) (ih fun C' hC' => h C' (by simp [hC']))
      (fun _ r hr => by simp [gateInputs] at hr) (fun _ => by simp [IsModFree])

/-! ### Substitution of circuits for inputs -/

/-- **Substitution of circuits for inputs.** For a circuit $D$ on $m$ inputs and circuits
$B_0, \dots, B_{m-1}$ on $n$ inputs, the circuit on $n$ inputs made of $B_0, \dots, B_{m-1}$ side
by side followed by a copy of $D$ whose input $j$ reads the last gate of $B_j$. -/
def substCircuit (D : List (ACGate m)) (bits : Fin m → List (ACGate n)) : List (ACGate n) :=
  appendSubst (concatCircuits (List.ofFn bits)) D
    fun j => .orGate [concatOut (List.ofFn bits) j]

/-- **Size of a substitution.** The circuit `substCircuit D bits` has
$\sum_j |B_j| + |D|$ gates. -/
theorem length_substCircuit (D : List (ACGate m)) (bits : Fin m → List (ACGate n)) :
    (substCircuit D bits).length = (∑ j, (bits j).length) + D.length := by
  simp [substCircuit, List.sum_ofFn]

/-- **Substitution computes the composition.** If $D$ computes $f$ and each $B_j$ computes
$h_j$, then `substCircuit D bits` computes $a \mapsto f(h_0(a), \dots, h_{m-1}(a))$. -/
theorem computes_substCircuit {D : List (ACGate m)} {bits : Fin m → List (ACGate n)}
    {f : (Fin m → Bool) → Bool} {h : Fin m → (Fin n → Bool) → Bool} (hD : Computes D f)
    (hb : ∀ j, Computes (bits j) (h j)) :
    Computes (substCircuit D bits) fun a => f fun j => h j a := by
  intro a
  have hne : ∀ C ∈ List.ofFn bits, C ≠ [] := by
    intro C hC
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC
    exact ne_nil_of_computes (hb j)
  rw [substCircuit, circuitEval_appendSubst _ _ _ a (fun j => h j a)]
  · rw [List.getLast?_append, hD]
    rfl
  · intro j E
    obtain ⟨_, h2⟩ := concatOut_spec _ hne a j (by simp)
    simp only [gateValue, List.any_cons, List.any_nil, Bool.or_false]
    rw [h2, List.getElem_ofFn]
    exact output_eq_of_computes (hb j) a

/-- **Admissibility of a substitution.** If $D$ and the nonempty circuits $B_j$ are admissible,
so is `substCircuit D bits`. -/
theorem isCircuit_substCircuit {D : List (ACGate m)} {bits : Fin m → List (ACGate n)}
    (hD : IsCircuit D) (hb : ∀ j, IsCircuit (bits j)) (hne : ∀ j, bits j ≠ []) :
    IsCircuit (substCircuit D bits) := by
  have hne' : ∀ C ∈ List.ofFn bits, C ≠ [] := by
    intro C hC
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC
    exact hne j
  refine isCircuit_appendSubst (isCircuit_concatCircuits _ ?_) hD ?_ ?_
  · intro C hC
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC
    exact hb j
  · intro j r hr
    simp only [gateInputs, List.mem_singleton] at hr
    subst hr
    exact (concatOut_spec _ hne' (fun _ => false) j (by simp)).1
  · intro j
    simp [IsModFree]

/-! ### Negation, XOR with a constant, multiplexers and lookup circuits -/

/-- **Negation circuit.** The circuit on one input with gates $x_0$, $\lnot x_0$. -/
def negGates : List (ACGate 1) := [.var 0, .notGate 0]

/-- **Multiplexer circuit.** The circuit on three inputs computing $x_1$ when $x_0$ is true and
$x_2$ otherwise, as $(x_0 \land x_1) \lor (\lnot x_0 \land x_2)$. -/
def muxGates : List (ACGate 3) :=
  [.var 0, .var 1, .var 2, .notGate 0, .andGate [0, 1], .andGate [3, 2], .orGate [4, 5]]

/-- **The negation circuit.** The circuit `negGates` computes $\lnot x_0$. -/
theorem computes_negGates : Computes negGates fun x => !x 0 := by
  intro x
  simp [negGates, circuitEval, gateValue]

/-- **Admissibility of the negation circuit.** The circuit `negGates` is admissible. -/
theorem isCircuit_negGates : IsCircuit negGates := by
  refine ⟨fun j hj r hr => ?_, by simp [IsModFree, negGates]⟩
  simp [negGates] at hj
  interval_cases j <;> simp_all [negGates, gateInputs]

/-- **The multiplexer circuit.** The circuit `muxGates` computes $x_1$ if $x_0$ is true and $x_2$
otherwise. -/
theorem computes_muxGates : Computes muxGates fun x => if x 0 then x 1 else x 2 := by
  intro x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [muxGates, circuitEval, gateValue, h0, h1, h2]

/-- **Admissibility of the multiplexer circuit.** The circuit `muxGates` is admissible. -/
theorem isCircuit_muxGates : IsCircuit muxGates := by
  refine ⟨fun j hj r hr => ?_, by simp [IsModFree, muxGates]⟩
  simp [muxGates] at hj
  interval_cases j <;> simp_all [muxGates, gateInputs] <;> omega

/-- **Negated circuit.** The circuit $C$ followed by a negation of its output. -/
def negCircuit (C : List (ACGate n)) : List (ACGate n) :=
  substCircuit negGates ![C]

/-- **XOR with a constant.** The circuit $C$ when $k$ is false, and its negation when $k$ is
true. -/
def xorConst (k : Bool) (C : List (ACGate n)) : List (ACGate n) :=
  if k then negCircuit C else C

/-- **XOR with a constant computes the XOR.** If $C$ computes $f$, then `xorConst k C` computes
$a \mapsto f(a) \oplus k$. -/
theorem computes_xorConst {C : List (ACGate n)} {f : (Fin n → Bool) → Bool} (k : Bool)
    (hC : Computes C f) : Computes (xorConst k C) fun a => xor (f a) k := by
  cases k
  · simpa [xorConst] using hC
  · have := computes_substCircuit (bits := ![C]) (h := ![f]) computes_negGates
      (fun j => by fin_cases j; simpa using hC)
    simpa [xorConst, negCircuit] using this

/-- **Admissibility of XOR with a constant.** If $C$ is nonempty and admissible, so is
`xorConst k C`. -/
theorem isCircuit_xorConst {C : List (ACGate n)} (k : Bool) (hC : IsCircuit C)
    (hne : C ≠ []) : IsCircuit (xorConst k C) := by
  cases k
  · simpa [xorConst] using hC
  · exact isCircuit_substCircuit isCircuit_negGates (fun j => by fin_cases j; simpa using hC)
      (fun j => by fin_cases j; simpa using hne)

/-- **Size of XOR with a constant.** The circuit `xorConst k C` has at most $|C| + 2$ gates. -/
theorem length_xorConst_le (k : Bool) (C : List (ACGate n)) :
    (xorConst k C).length ≤ C.length + 2 := by
  cases k
  · simp [xorConst]
  · simp [xorConst, negCircuit, length_substCircuit, negGates]

/-- **Multiplexer.** The circuit computing the function of $C_1$ where input $p$ is true and the
function of $C_0$ elsewhere. -/
def muxCircuit (p : Fin n) (C₁ C₀ : List (ACGate n)) : List (ACGate n) :=
  substCircuit muxGates ![[.var p], C₁, C₀]

/-- **Multiplexers compute the selection.** If $C_1$ computes $h_1$ and $C_0$ computes $h_0$,
then `muxCircuit p C₁ C₀` computes $h_1(a)$ where $a_p$ is true and $h_0(a)$ elsewhere. -/
theorem computes_muxCircuit {p : Fin n} {C₁ C₀ : List (ACGate n)}
    {h₁ h₀ : (Fin n → Bool) → Bool} (h1 : Computes C₁ h₁) (h0 : Computes C₀ h₀) :
    Computes (muxCircuit p C₁ C₀) fun a => if a p then h₁ a else h₀ a := by
  have hv : Computes [ACGate.var p] fun a => a p := fun a => by simp [circuitEval, gateValue]
  have := computes_substCircuit (bits := ![[.var p], C₁, C₀]) (h := ![fun a => a p, h₁, h₀])
    computes_muxGates (fun j => by fin_cases j <;> simpa)
  simpa [muxCircuit] using this

/-- **Admissibility of multiplexers.** If $C_1$ and $C_0$ are nonempty and admissible, so is
`muxCircuit p C₁ C₀`. -/
theorem isCircuit_muxCircuit {p : Fin n} {C₁ C₀ : List (ACGate n)} (h1 : IsCircuit C₁)
    (h0 : IsCircuit C₀) (hn1 : C₁ ≠ []) (hn0 : C₀ ≠ []) :
    IsCircuit (muxCircuit p C₁ C₀) := by
  have hv : IsCircuit [ACGate.var p] :=
    ⟨fun j hj r hr => by
      rw [List.length_singleton, Nat.lt_one_iff] at hj; subst hj; simp [gateInputs] at hr,
      by simp [IsModFree]⟩
  exact isCircuit_substCircuit isCircuit_muxGates (fun j => by fin_cases j <;> simpa)
    (fun j => by fin_cases j <;> simp [hn1, hn0])

/-- **Size of a multiplexer.** The circuit `muxCircuit p C₁ C₀` has $|C_1| + |C_0| + 8$ gates. -/
theorem length_muxCircuit (p : Fin n) (C₁ C₀ : List (ACGate n)) :
    (muxCircuit p C₁ C₀).length = C₁.length + C₀.length + 8 := by
  simp [muxCircuit, length_substCircuit, muxGates, Fin.sum_univ_three]
  omega

/-- **Lookup circuit.** For a list $L$ of input positions and a function $h$, the multiplexer
tree branching on the inputs of $L$ in order, with the constant $h(\text{all false})$ at each
leaf after the branching has fixed the inputs of $L$. -/
def lookupCircuit : List (Fin n) → ((Fin n → Bool) → Bool) → List (ACGate n)
  | [], h => [.const (h fun _ => false)]
  | p :: L, h => muxCircuit p (lookupCircuit L fun x => h (Function.update x p true))
      (lookupCircuit L fun x => h (Function.update x p false))

/-- **Lookup circuits compute functions of few inputs.** If $h$ depends only on the inputs
listed in $L$, the lookup circuit computes $h$, is admissible, and has at most
$10 \cdot 2^{|L|} - 8$ gates. -/
theorem lookupCircuit_spec (L : List (Fin n)) (h : (Fin n → Bool) → Bool)
    (hdep : ∀ x x' : Fin n → Bool, (∀ p ∈ L, x p = x' p) → h x = h x') :
    Computes (lookupCircuit L h) h ∧ IsCircuit (lookupCircuit L h) ∧
      (lookupCircuit L h).length + 8 ≤ 10 * 2 ^ L.length := by
  induction L generalizing h with
  | nil =>
    refine ⟨fun a => ?_, ⟨fun j hj r hr => ?_, by simp [IsModFree, lookupCircuit]⟩, by
      simp [lookupCircuit]⟩
    · simp [lookupCircuit, circuitEval, gateValue, hdep (fun _ => false) a (by simp)]
    · rw [lookupCircuit, List.length_singleton, Nat.lt_one_iff] at hj
      subst hj; simp [lookupCircuit, gateInputs] at hr
  | cons p L ih =>
    have hdep' : ∀ b : Bool, ∀ x x' : Fin n → Bool, (∀ q ∈ L, x q = x' q) →
        h (Function.update x p b) = h (Function.update x' p b) := by
      intro b x x' hx
      apply hdep
      intro q hq
      by_cases hqp : q = p
      · subst hqp; simp
      · simp only [Function.update_of_ne hqp]
        exact hx q ((List.mem_cons.1 hq).resolve_left hqp)
    obtain ⟨c1, i1, l1⟩ := ih _ (hdep' true)
    obtain ⟨c0, i0, l0⟩ := ih _ (hdep' false)
    refine ⟨?_, isCircuit_muxCircuit i1 i0 (ne_nil_of_computes c1) (ne_nil_of_computes c0), ?_⟩
    · intro a
      have := computes_muxCircuit (p := p) c1 c0 a
      rw [lookupCircuit, this]
      have hu : Function.update a p (a p) = a := Function.update_eq_self p a
      cases hap : a p
      · rw [hap] at hu
        simp only [hap, Bool.false_eq_true, ite_false, hu]
      · rw [hap] at hu
        simp only [hap, ite_true, hu]
    · rw [lookupCircuit, length_muxCircuit]
      simp only [List.length_cons, pow_succ]
      omega

end Cslib.Complexity.NisanWigderson.FlatCircuit

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Defs
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Costs
public import CSLibExt.Computability.Complexity.HardcoreModel

/-!
# Building flat circuits gate by gate

A small toolkit for building well-formed mod-free flat circuits by appending gates: a circuit
*has a wire* for a function when one of its gates computes it, and an *extension* of a circuit by
at most a given number of gates appends gates to it, keeps it well-formed and mod-free, and meets
a postcondition. Extensions compose, and there are extensions for inputs, constants, negation,
conjunction, disjunction, exclusive or, lookup tables on a few wires, a copy of another circuit
reading earlier wires as its inputs, and unary threshold counting. A circuit with a wire for a
function becomes, with one more gate, a circuit computing it. Finally, renaming the inputs of a
circuit to inputs of another arity or to constants keeps its size and admissibility.

Extensions and their composition are the generic ones of
`CSLibExt.Computability.Complexity.HardcoreModel`, which the proof of Yao's XOR lemma also uses;
`acBuilder` instantiates them with well-formed mod-free circuits.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§6.1,
  Definition 6.1)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

open Cslib.Complexity.Classes Cslib.Complexity.HardcoreModel

set_option autoImplicit false

/-- **Value of a wire.** The value of gate $i$ of a flat circuit $P$ on the assignment $x$, false
when $P$ has no gate $i$. -/
def wireVal {n : ℕ} (P : List (ACGate n)) (i : ℕ) (x : Bits n) : Bool :=
  (circuitEval P x).getD i false

/-- **Wire for a function.** Some gate of the flat circuit $P$ has the value $g(x)$ on every
assignment $x$. -/
def HasWire {n : ℕ} (P : List (ACGate n)) (g : Bits n → Bool) : Prop :=
  ∃ i < P.length, ∀ x, wireVal P i x = g x

/-- **Extension of a circuit.** Some flat circuit $Q$ has $P$ as a prefix, at most `cost` gates
more than $P$, is admissible when $P$ is, and satisfies the postcondition. -/
def Ext {n : ℕ} (P : List (ACGate n)) (cost : ℕ) (post : List (ACGate n) → Prop) : Prop :=
  Extends IsCircuit P cost post

/-! ### Evaluation of prefixes -/

/-- **Wires survive extension.** A wire for $g$ in $P$ is a wire for $g$ in every circuit with
prefix $P$. -/
theorem HasWire.mono {n : ℕ} {P Q : List (ACGate n)} {g : Bits n → Bool} (h : HasWire P g)
    (hPQ : P <+: Q) : HasWire Q g :=
  HasWireOf.mono (eval := fun P x => circuitEval P x) (fun P x => length_circuitEval P x)
    (fun h x => circuitEval_prefix h x) h hPQ

/-- **Weakening an extension.** An extension by at most $c$ gates with postcondition $A$ is an
extension by at most $d \ge c$ gates with any postcondition $B$ implied by $A$ on circuits with
prefix $P$. -/
theorem Ext.weaken {n : ℕ} {P : List (ACGate n)} {c d : ℕ} {A B : List (ACGate n) → Prop}
    (h : Ext P c A) (hcd : c ≤ d) (hAB : ∀ Q, P <+: Q → A Q → B Q) : Ext P d B :=
  Extends.weaken h hcd hAB

/-- **Chaining extensions.** If $P$ has an extension by at most $c$ gates satisfying $A$, and every
circuit with prefix $P$ satisfying $A$ has an extension by at most $d$ gates satisfying $B$, then
$P$ has an extension by at most $c + d$ gates satisfying $B$. -/
theorem Ext.bind {n : ℕ} {P : List (ACGate n)} {c d : ℕ} {A B : List (ACGate n) → Prop}
    (h : Ext P c A) (next : ∀ Q, P <+: Q → A Q → Ext Q d B) : Ext P (c + d) B :=
  Extends.bind h next

/-- **The trivial extension.** If $P$ satisfies $A$, then $P$ is its own extension by $0$ gates
satisfying $A$. -/
theorem Ext.rfl' {n : ℕ} {P : List (ACGate n)} {A : List (ACGate n) → Prop} (h : A P) :
    Ext P 0 A :=
  Extends.refl h

/-! ### Single gates -/

private theorem isCircuit_snoc {n : ℕ} {P : List (ACGate n)} (hP : IsCircuit P) (g : ACGate n)
    (hg : ∀ a ∈ gateInputs g, a < P.length) (hmod : ∀ k l, g ≠ .modGate k l) :
    IsCircuit (P ++ [g]) := by
  refine ⟨fun j hj a ha => ?_, fun g' hg' => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hj
    by_cases hjP : j < P.length
    · rw [List.getElem_append_left hjP] at ha
      exact hP.1 j hjP a ha
    · have hjeq : j = P.length := by omega
      subst hjeq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton] at ha
      exact hg a ha
  · rcases List.mem_append.mp hg' with h | h
    · exact hP.2 g' h
    · rw [List.mem_singleton] at h
      subst h
      cases g' with
      | modGate k l => exact (hmod k l rfl).elim
      | _ => trivial

/-- **Appending a gate.** If $g$ is not a mod gate, reads only gates of $P$ and has the value
$f(x)$ when evaluated after $P$ on every assignment $x$, then appending $g$ to $P$ is an extension
by one gate with a wire for $f$. -/
theorem ext_gate {n : ℕ} (P : List (ACGate n)) (g : ACGate n)
    (hg : ∀ a ∈ gateInputs g, a < P.length) (hmod : ∀ k l, g ≠ .modGate k l)
    (f : Bits n → Bool) (hv : ∀ x, gateValue (circuitEval P x) x g = f x) :
    Ext P 1 (fun Q => HasWire Q f) := by
  refine ⟨P ++ [g], List.prefix_append .., by simp, fun hP => isCircuit_snoc hP g hg hmod,
    P.length, by simp, fun x => ?_⟩
  unfold wireVal
  rw [circuitEval_append_singleton, ← length_circuitEval P x, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_refl _)]
  simpa using hv x

/-- **Input wires.** Every circuit has an extension by one gate with a wire for input $i$. -/
theorem ext_var {n : ℕ} (P : List (ACGate n)) (i : Fin n) :
    Ext P 1 (fun Q => HasWire Q (fun x => x i)) :=
  ext_gate P (.var i) (by simp [gateInputs]) (by simp) _ (fun _ => rfl)

/-- **Constant wires.** Every circuit has an extension by one gate with a wire for the constant $b$.
-/
theorem ext_const {n : ℕ} (P : List (ACGate n)) (b : Bool) :
    Ext P 1 (fun Q => HasWire Q (fun _ => b)) :=
  ext_gate P (.const b) (by simp [gateInputs]) (by simp) _ (fun _ => rfl)

/-- **Negated wires.** If $P$ has a wire for $g$, it has an extension by one gate with a wire for
$\lnot g$. -/
theorem ext_not {n : ℕ} {P : List (ACGate n)} {g : Bits n → Bool} (h : HasWire P g) :
    Ext P 1 (fun Q => HasWire Q (fun x => !(g x))) := by
  obtain ⟨i, hi, hw⟩ := h
  exact ext_gate P (.notGate i) (by simpa [gateInputs] using hi) (by simp) _
    (fun x => by simp only [gateValue]; rw [← hw x]; rfl)

/-- **Conjunction of wires.** If $P$ has a wire for every $g(j)$, it has an extension by one gate
with a wire for the conjunction of $g(j)$ over $j$ in $L$. -/
theorem ext_all_list {n : ℕ} {P : List (ACGate n)} {ι : Type*} (L : List ι)
    {g : ι → Bits n → Bool} (h : ∀ j, HasWire P (g j)) :
    Ext P 1 (fun Q => HasWire Q (fun x => L.all (fun j => g j x))) := by
  choose idx hidx hv using h
  refine ext_gate P (.andGate (L.map idx)) ?_ (by simp) _ (fun x => ?_)
  · intro a ha
    simp only [gateInputs, List.mem_map] at ha
    obtain ⟨j, _, rfl⟩ := ha
    exact hidx j
  · simp only [gateValue, List.all_map, Function.comp_def]
    congr 1
    funext j
    exact hv j x

/-- **Disjunction of wires.** If $P$ has a wire for every $g(j)$, it has an extension by one gate
with a wire for the disjunction of $g(j)$ over $j$ in $L$. -/
theorem ext_any_list {n : ℕ} {P : List (ACGate n)} {ι : Type*} (L : List ι)
    {g : ι → Bits n → Bool} (h : ∀ j, HasWire P (g j)) :
    Ext P 1 (fun Q => HasWire Q (fun x => L.any (fun j => g j x))) := by
  choose idx hidx hv using h
  refine ext_gate P (.orGate (L.map idx)) ?_ (by simp) _ (fun x => ?_)
  · intro a ha
    simp only [gateInputs, List.mem_map] at ha
    obtain ⟨j, _, rfl⟩ := ha
    exact hidx j
  · simp only [gateValue, List.any_map, Function.comp_def]
    congr 1
    funext j
    exact hv j x

/-- **The builder of well-formed mod-free circuits.** Flat circuits on $n$ inputs evaluated by
`circuitEval`, with well-formedness and mod-freeness (`IsCircuit`) as the invariant kept by
extensions. -/
def acBuilder (n : ℕ) : Builder (ACGate n) (Bits n) where
  eval := circuitEval
  length_eval := length_circuitEval
  eval_prefix h x := circuitEval_prefix h x
  Good := IsCircuit
  good_nil := ⟨fun j hj => by simp at hj, fun g hg => by simp at hg⟩
  const P b := ext_const P b
  not h := ext_not h
  all := @fun _ _ L _ h => ext_all_list L h
  any := @fun _ _ L _ h => ext_any_list L h

private theorem ext_and2 {n : ℕ} {P : List (ACGate n)} {f g : Bits n → Bool} (hf : HasWire P f)
    (hg : HasWire P g) : Ext P 1 (fun Q => HasWire Q (fun x => f x && g x)) := by
  have := ext_all_list (P := P) [true, false]
    (g := fun j => if j then f else g) (fun j => by cases j <;> simpa)
  simpa using this

private theorem ext_or2 {n : ℕ} {P : List (ACGate n)} {f g : Bits n → Bool} (hf : HasWire P f)
    (hg : HasWire P g) : Ext P 1 (fun Q => HasWire Q (fun x => f x || g x)) := by
  have := ext_any_list (P := P) [true, false]
    (g := fun j => if j then f else g) (fun j => by cases j <;> simpa)
  simpa using this

private theorem ext_xor {n : ℕ} {P : List (ACGate n)} {f g : Bits n → Bool} (hf : HasWire P f)
    (hg : HasWire P g) : Ext P 5 (fun Q => HasWire Q (fun x => xor (f x) (g x))) := by
  refine ((ext_not hf).bind (d := 4) fun Q1 h1 nf => ?_).weaken (by omega) (fun _ _ h => h)
  refine ((ext_not (hg.mono h1)).bind (d := 3) fun Q2 h2 ng => ?_).weaken (by omega)
    (fun _ _ h => h)
  refine ((ext_and2 ((hf.mono h1).mono h2) ng).bind (d := 2) fun Q3 h3 a1 => ?_).weaken
    (by omega) (fun _ _ h => h)
  refine ((ext_and2 (nf.mono (h2.trans h3)) ((hg.mono h1).mono (h2.trans h3))).bind (d := 1)
    fun Q4 h4 a2 => ?_).weaken (by omega) (fun _ _ h => h)
  refine (ext_or2 (a1.mono h4) a2).weaken le_rfl (fun _ _ h => ?_)
  convert h using 2 with x
  cases f x <;> cases g x <;> rfl

/-- **One wire per index.** If, for each index $i$ of the list $L$, every circuit with prefix $P$
can be extended by at most $d$ gates to a circuit with a wire for $g(i)$, then $P$ has an extension
by at most $|L| d$ gates with a wire for $g(i)$ for every $i$ in $L$. -/
theorem ext_each {n : ℕ} {P : List (ACGate n)} {ι : Type*} (L : List ι) (d : ℕ)
    {g : ι → Bits n → Bool} (build : ∀ Q, P <+: Q → ∀ i ∈ L, Ext Q d (fun R => HasWire R (g i))) :
    Ext P (L.length * d) (fun Q => ∀ i ∈ L, HasWire Q (g i)) :=
  (acBuilder n).each L d build

/-- **Arbitrary functions of $b$ wires.** If $P$ has wires $w_0, \dots, w_{b-1}$, then for every
$\varphi$ on $b$ bits it has an extension by at most `lookupCost b` gates with a wire for
$x \mapsto \varphi(w_0(x), \dots, w_{b-1}(x))$. -/
theorem ext_lookup {n b : ℕ} {P : List (ACGate n)} {w : Fin b → Bits n → Bool}
    (hw : ∀ i, HasWire P (w i)) (φ : Bits b → Bool) :
    Ext P (lookupCost b) (fun Q => HasWire Q (fun x => φ (fun i => w i x))) := by
  classical
  -- negations of the inputs
  have hneg := ext_each (P := P) (List.finRange b) 1 (g := fun i x => !(w i x))
    (fun Q hPQ i _ => ext_not ((hw i).mono hPQ))
  let L := (Finset.univ.filter fun σ : Bits b => φ σ = true).toList
  have hL : L.length ≤ 2 ^ b := by
    simp only [L, Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)
  let lit (σ : Bits b) (i : Fin b) (x : Bits n) : Bool := if σ i then w i x else !(w i x)
  refine (hneg.bind (d := 2 ^ b + 1) fun Q hPQ hQ => ?_).weaken
    (by simp [lookupCost]; omega) (fun _ _ h => h)
  have hlit : ∀ R, Q <+: R → ∀ σ i, HasWire R (lit σ i) := by
    intro R hQR σ i
    by_cases hσ : σ i
    · simpa [lit, hσ] using ((hw i).mono hPQ).mono hQR
    · simpa [lit, hσ] using (hQ i (List.mem_finRange i)).mono hQR
  have hmin := ext_each (P := Q) L 1 (g := fun σ x => (List.finRange b).all fun i => lit σ i x)
    (fun R hQR σ _ => ext_all_list _ (hlit R hQR σ))
  refine (hmin.bind (d := 1) fun R hQR hR => ?_).weaken (by nlinarith) (fun _ _ h => h)
  have hany := ext_any_list (P := R) L.attach
    (g := fun σ x => (List.finRange b).all fun i => lit σ.1 i x) (fun σ => hR σ.1 σ.2)
  refine hany.weaken le_rfl (fun S _ hS => ?_)
  convert hS using 2 with x
  have key : ∀ σ : Bits b, ((List.finRange b).all fun i => lit σ i x) =
      decide (σ = fun i => w i x) := by
    intro σ
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq, lit]
    constructor
    · intro h
      funext i
      have := h i
      by_cases hσ : σ i <;> simp_all
    · rintro rfl i
      by_cases hσ : w i x <;> simp [hσ]
  simp only [key]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_attach, true_and, decide_eq_true_eq, Subtype.exists]
  constructor
  · intro h
    exact ⟨_, by simpa [L] using h, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    simpa [L] using hσ

/-- **The lookup cost is monotone.** -/
theorem lookupCost_mono {a b : ℕ} (h : a ≤ b) : lookupCost a ≤ lookupCost b := by
  unfold lookupCost
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
  omega

/-- **Folded exclusive or.** If $P$ has wires for $h_0$ and for every $g(j)$, then $P$ has an
extension by at most $5 |L|$ gates with a wire for
$x \mapsto g(j_1)(x) \oplus (\dots \oplus (g(j_m)(x) \oplus h_0(x)))$, where
$L = (j_1, \dots, j_m)$. -/
theorem ext_xor_foldr {n : ℕ} {P : List (ACGate n)} {ι : Type*} (L : List ι)
    {g : ι → Bits n → Bool} (hg : ∀ j, HasWire P (g j)) {h₀ : Bits n → Bool}
    (h0 : HasWire P h₀) :
    Ext P (5 * L.length)
      (fun Q => HasWire Q (fun x => L.foldr (fun j acc => xor (g j x) acc) (h₀ x))) := by
  induction L with
  | nil => exact (Ext.rfl' (by simpa using h0)).weaken (by simp) (fun _ _ h => h)
  | cons j L ih =>
    refine (ih.bind (d := 5) fun Q hPQ hQ => ?_).weaken (by simp; ring_nf; omega)
      (fun _ _ h => h)
    refine (ext_xor ((hg j).mono hPQ) hQ).weaken le_rfl (fun _ _ h => ?_)
    simpa using h

/-! ### Copies of circuits -/

private def shiftGate {m n : ℕ} (idx : Fin m → ℕ) (off : ℕ) : ACGate m → ACGate n
  | .var i => .andGate [idx i]
  | .const b => .const b
  | .notGate a => .notGate (off + a)
  | .andGate l => .andGate (l.map (off + ·))
  | .orGate l => .orGate (l.map (off + ·))
  | .modGate _ _ => .const false

private theorem eval_shift {m n : ℕ} (P : List (ACGate n)) (C : List (ACGate m))
    (idx : Fin m → ℕ) (hidx : ∀ i, idx i < P.length) (hmod : IsModFree C) (x : Bits n) :
    circuitEval (P ++ C.map (shiftGate idx P.length)) x =
      circuitEval P x ++ circuitEval C (fun i => wireVal P (idx i) x) := by
  induction C using List.reverseRecOn with
  | nil => simp [circuitEval]
  | append_singleton C g ih =>
    have hmodC : IsModFree C := fun g' hg' => hmod g' (List.mem_append_left _ hg')
    rw [List.map_append, List.map_singleton, ← List.append_assoc, circuitEval_append_singleton,
      ih hmodC, circuitEval_append_singleton, List.append_assoc]
    congr 2
    have hlen := length_circuitEval P x
    cases g with
    | var i =>
      simp only [shiftGate, gateValue, List.all_cons, List.all_nil, Bool.and_true]
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hidx i)]
      rfl
    | const b => rfl
    | notGate a =>
      simp only [shiftGate, gateValue]
      rw [← hlen, getD_append_length_add]
    | andGate l =>
      simp only [shiftGate, gateValue, List.all_map, Function.comp_def]
      simp only [← hlen, getD_append_length_add]
    | orGate l =>
      simp only [shiftGate, gateValue, List.any_map, Function.comp_def]
      simp only [← hlen, getD_append_length_add]
    | modGate k l => exact (hmod _ (List.mem_append_right _ (List.mem_singleton_self _))).elim

/-- **Substituting wires into a circuit.** If $C$ is a nonempty admissible circuit on $m$ inputs and
$P$ has wires $w_0, \dots, w_{m-1}$, then $P$ has an extension by at most $|C|$ gates with a wire
for the output of $C$ on $(w_0(x), \dots, w_{m-1}(x))$. -/
theorem ext_subst {n m : ℕ} {P : List (ACGate n)} (C : List (ACGate m)) (hC : IsCircuit C)
    (hne : C ≠ []) {w : Fin m → Bits n → Bool} (hw : ∀ i, HasWire P (w i)) :
    Ext P C.length (fun Q => HasWire Q (fun x => output C (fun i => w i x))) := by
  choose idx hidx hv using hw
  let D := C.map (shiftGate (n := n) idx P.length)
  have heval := eval_shift P C idx hidx hC.2
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  refine ⟨P ++ D, List.prefix_append .., by simp [D], fun hP => ⟨?_, ?_⟩, ?_⟩
  · intro j hj a ha
    simp only [List.length_append, D, List.length_map] at hj
    by_cases hjP : j < P.length
    · rw [List.getElem_append_left hjP] at ha
      exact hP.1 j hjP a ha
    · push Not at hjP
      have hjC : j - P.length < C.length := by omega
      rw [List.getElem_append_right hjP] at ha
      simp only [D, List.getElem_map] at ha
      have hwf := hC.1 (j - P.length) hjC
      have hmf := hC.2 _ (List.getElem_mem hjC)
      revert ha hwf hmf
      cases C[j - P.length] with
      | var i =>
        intro ha _ _
        simp only [shiftGate, gateInputs, List.mem_singleton] at ha
        subst ha; have := hidx i; omega
      | const b => intro ha; simp [shiftGate, gateInputs] at ha
      | notGate a' =>
        intro ha hwf _; simp [shiftGate, gateInputs] at ha
        have := hwf a' (by simp [gateInputs]); omega
      | andGate l =>
        intro ha hwf _; simp only [shiftGate, gateInputs, List.mem_map] at ha
        obtain ⟨a', ha', rfl⟩ := ha
        have := hwf a' (by simpa [gateInputs] using ha'); omega
      | orGate l =>
        intro ha hwf _; simp only [shiftGate, gateInputs, List.mem_map] at ha
        obtain ⟨a', ha', rfl⟩ := ha
        have := hwf a' (by simpa [gateInputs] using ha'); omega
      | modGate k l => intro _ _ hmf; exact hmf.elim
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hP.2 g h
    · simp only [D, List.mem_map] at h
      obtain ⟨g', _, rfl⟩ := h
      cases g' <;> trivial
  · refine ⟨P.length + (C.length - 1), by simp [D]; omega, fun x => ?_⟩
    unfold wireVal
    rw [heval, ← length_circuitEval P x, getD_append_length_add]
    have hw' : (fun i => wireVal P (idx i) x) = fun i => w i x := funext fun i => hv i x
    rw [hw']
    have hlen := length_circuitEval C (fun i => w i x)
    simp only [output, List.getLast?_eq_getElem?, hlen, List.getD_eq_getElem?_getD]

/-! ### Threshold counting -/

/-- **Threshold of $b$ wires.** If $P$ has wires $w_0, \dots, w_{b-1}$, then for every $t$ it has an
extension by at most $2b(t + 1) + 2$ gates with a wire for the test that at least $t$ of the
$w_i(x)$ are true. -/
theorem ext_threshold {n b : ℕ} {P : List (ACGate n)} {w : Fin b → Bits n → Bool}
    (hw : ∀ i, HasWire P (w i)) (t : ℕ) :
    Ext P (2 * b * (t + 1) + 2)
      (fun Q => HasWire Q (fun x => decide (t ≤ (Finset.univ.filter fun i => w i x).card))) := by
  classical
  let cnt (i : ℕ) (x : Bits n) : ℕ := (Finset.univ.filter fun j : Fin b => j.val < i ∧ w j x).card
  let Inv (i : ℕ) (Q : List (ACGate n)) : Prop :=
    P <+: Q ∧ ∀ s ≤ t, HasWire Q (fun x => decide (s ≤ cnt i x))
  have hcnt0 (x : Bits n) : cnt 0 x = 0 := by simp [cnt]
  have hcntS (i : ℕ) (hi : i < b) (x : Bits n) :
      cnt (i + 1) x = cnt i x + if w ⟨i, hi⟩ x then 1 else 0 := by
    have hsingle : (if w ⟨i, hi⟩ x then 1 else 0) =
        ∑ j : Fin b, if j = ⟨i, hi⟩ ∧ w j x = true then 1 else 0 := by
      simp only [ite_and]
      simp [Finset.sum_ite_eq']
    simp only [cnt, Finset.card_filter]
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j = ⟨i, hi⟩ ↔ j.val = i := Fin.ext_iff
    by_cases h1 : j.val < i
    · have h2 : j.val < i + 1 := by omega
      have h3 : ¬ j.val = i := by omega
      simp [h1, h2, hj, h3]
    · by_cases h3 : j.val = i
      · simp [hj, h3]
      · have h2 : ¬ j.val < i + 1 := by omega
        simp [h1, h2, hj, h3]
  -- level 0
  have base : Ext P 2 (Inv 0) := by
    refine ((ext_const P true).bind (d := 1) fun Q1 h1 htrue => ?_).weaken le_rfl
      (fun _ _ h => h)
    refine (ext_const Q1 false).weaken le_rfl (fun Q2 h2 hfalse => ⟨h1.trans h2, fun s _ => ?_⟩)
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa [hcnt0] using htrue.mono h2
    · have : (fun x => decide (s ≤ cnt 0 x)) = fun _ => false := by
        funext x; simp [hcnt0]; omega
      rw [this]; exact hfalse
  -- one more level
  have step : ∀ i, i < b → ∀ Q, Inv i Q → Ext Q (2 * (t + 1)) (Inv (i + 1)) := by
    intro i hi Q hQ
    obtain ⟨hPQ, hQw⟩ := hQ
    have hwi : HasWire Q (w ⟨i, hi⟩) := (hw _).mono hPQ
    have hb := ext_each (P := Q) (List.range t) 2
      (g := fun s x => decide (s + 1 ≤ cnt (i + 1) x)) (fun R hQR s hs => by
        have hs' : s < t := List.mem_range.mp hs
        refine ((ext_and2 (hwi.mono hQR) ((hQw s (by omega)).mono hQR)).bind (d := 1)
          fun R1 h1 ha => ?_).weaken le_rfl (fun _ _ h => h)
        refine (ext_or2 (((hQw (s + 1) (by omega)).mono hQR).mono h1) ha).weaken le_rfl
          (fun R2 _ hR2 => ?_)
        convert hR2 using 2 with x
        rw [hcntS i hi x]
        by_cases h : w ⟨i, hi⟩ x <;> simp [h]; omega)
    refine hb.weaken (by simp only [List.length_range]; omega)
      (fun R hQR hR => ⟨hPQ.trans hQR, fun s hs => ?_⟩)
    rcases s with _ | s
    · have : (fun x => decide (0 ≤ cnt (i + 1) x)) = fun x => decide (0 ≤ cnt i x) := by
        funext x; simp
      rw [this]; exact (hQw 0 (by omega)).mono hQR
    · exact hR s (List.mem_range.mpr (by omega))
  have levels : ∀ i ≤ b, Ext P (2 + i * (2 * (t + 1))) (Inv i) := by
    intro i
    induction i with
    | zero => intro _; simpa using base
    | succ i ih =>
      intro hi
      refine ((ih (by omega)).bind fun Q _ hQ => step i (by omega) Q hQ).weaken
        (by simp only [Nat.add_mul, Nat.one_mul]; omega) (fun _ _ h => h)
  refine (levels b le_rfl).weaken (le_of_eq (by ring)) (fun Q _ hQ => ?_)
  have hall : ∀ x, cnt b x = (Finset.univ.filter fun i => w i x).card := by
    intro x; simp only [cnt]; congr 1; ext j; simp
  have := hQ.2 t le_rfl
  simpa only [hall] using this

/-- **From a wire to a computing circuit.** If $P$ is admissible and has a wire for $g$, then
appending one gate to $P$ gives an admissible circuit that computes $g$ and whose output is $g$. -/
theorem exists_computes_of_hasWire {n : ℕ} {P : List (ACGate n)} {g : Bits n → Bool}
    (hP : IsCircuit P) (h : HasWire P g) :
    ∃ Q, P <+: Q ∧ IsCircuit Q ∧ Q.length = P.length + 1 ∧ Computes Q g ∧
      ∀ x, output Q x = g x := by
  obtain ⟨i, hi, hw⟩ := h
  refine ⟨P ++ [.orGate [i]], List.prefix_append .., isCircuit_snoc hP _
    (by simpa [gateInputs] using hi) (by simp), by simp, fun x => ?_, fun x => ?_⟩
  · rw [circuitEval_append_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
    simp only [List.getLast?_singleton, gateValue, List.any_cons, List.any_nil, Bool.or_false]
    rw [← hw x]; rfl
  · unfold output
    rw [circuitEval_append_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
    simp only [List.getLast?_singleton, gateValue, List.any_cons, List.any_nil, Bool.or_false,
      Option.getD_some]
    rw [← hw x]; rfl

/-- **Agreement count of a nonempty circuit.** For a nonempty circuit $C$, the agreement count with
$g$ is the number of assignments on which the output of $C$ equals $g$. -/
theorem agreeCount_eq_of_ne_nil {m : ℕ} {C : List (ACGate m)} (hC : C ≠ [])
    (g : Bits m → Bool) :
    agreeCount C g = (Finset.univ.filter fun r => output C r = g r).card := by
  unfold agreeCount
  congr 1
  apply Finset.filter_congr
  intro r _
  have hne : circuitEval C r ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [length_circuitEval, List.length_nil, List.length_eq_zero_iff] at this
    exact hC this
  simp only [output, List.getLast?_eq_some_getLast hne, Option.getD_some, Option.some.injEq]

/-! ### Renaming inputs -/

/-- **Renaming the input of a gate.** An input gate $i$ becomes the constant $b$ when $r(i)$ is
$b$ and the input gate $j$ when $r(i)$ is $j$; other gates are unchanged. -/
def restrictGate {m n : ℕ} (r : Fin m → Bool ⊕ Fin n) : ACGate m → ACGate n
  | .var i => match r i with
    | .inl b => .const b
    | .inr j => .var j
  | .const b => .const b
  | .notGate a => .notGate a
  | .andGate l => .andGate l
  | .orGate l => .orGate l
  | .modGate k l => .modGate k l

/-- **Renaming the inputs of a circuit.** Input $i$ of a flat circuit $C$ on $m$ inputs becomes
the constant $b$ when $r(i)$ is $b$, and input $j$ of the new circuit when $r(i)$ is $j$; other
gates are unchanged. -/
def restrict {m n : ℕ} (C : List (ACGate m)) (r : Fin m → Bool ⊕ Fin n) : List (ACGate n) :=
  C.map (restrictGate r)

/-- **Renaming inputs keeps the size.** -/
theorem length_restrict {m n : ℕ} (C : List (ACGate m)) (r : Fin m → Bool ⊕ Fin n) :
    (restrict C r).length = C.length := by
  simp [restrict]

/-- **Renaming inputs keeps admissibility.** -/
theorem isCircuit_restrict {m n : ℕ} {C : List (ACGate m)} (hC : IsCircuit C)
    (r : Fin m → Bool ⊕ Fin n) : IsCircuit (restrict C r) := by
  refine ⟨fun j hj a ha => ?_, fun g hg => ?_⟩
  · simp only [restrict, List.length_map] at hj
    have hwf := hC.1 j hj
    simp only [restrict, List.getElem_map] at ha
    generalize C[j] = g at ha hwf
    cases g with
    | var i => cases h : r i <;> simp [restrictGate, h, gateInputs] at ha
    | const b => simp [restrictGate, gateInputs] at ha
    | notGate a' => exact hwf a ha
    | andGate l => exact hwf a ha
    | orGate l => exact hwf a ha
    | modGate k l => exact hwf a ha
  · simp only [restrict, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have hm := hC.2 g' hg'
    cases g' with
    | var i => cases h : r i <;> simp [restrictGate, h]
    | modGate k l => simp at hm
    | _ => trivial

/-- **Evaluation after renaming inputs.** Evaluating `restrict C r` at $x$ is evaluating $C$ at the
assignment that reads constant $b$ where $r(i) = b$ and $x_j$ where $r(i) = j$. -/
theorem circuitEval_restrict {m n : ℕ} (C : List (ACGate m)) (r : Fin m → Bool ⊕ Fin n)
    (x : Bits n) : circuitEval (restrict C r) x = circuitEval C (fun i => (r i).elim id x) := by
  induction C using List.reverseRecOn with
  | nil => simp [restrict, circuitEval]
  | append_singleton C g ih =>
    have : restrict (C ++ [g]) r = restrict C r ++ [restrictGate r g] := by simp [restrict]
    rw [this, circuitEval_append_singleton, ih, circuitEval_append_singleton]
    congr 2
    cases g with
    | var i => cases h : r i <;> simp [restrictGate, gateValue, h]
    | _ => rfl

end Cslib.Complexity.NisanWigderson.Amplification

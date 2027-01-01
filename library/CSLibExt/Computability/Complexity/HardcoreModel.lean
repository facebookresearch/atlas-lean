/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ACGateBridge
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Low-complexity models of Boolean functions

The energy-increment construction of a low-complexity model of a Boolean function, shared by the
proof of Yao's XOR lemma (`CSLibExt.Computability.Complexity.YaoXOR`) and by the derandomized
XOR lemma of the Impagliazzo–Wigderson generator.

Circuits are built gate by gate through a `Builder`: an evaluation map from lists of gates to
lists of gate values, an invariant `Good` that appending gates preserves, and one-gate extensions
for constants, negation, conjunction and disjunction. A circuit *has a wire* for a function when
one of its gates computes it, and an *extension* appends gates, keeps `Good` and meets a
postcondition. A function $u$ with values in a finite set is *readable* from a circuit when every
predicate of $u$ costs one more gate; one indicator wire per value makes $u$ readable.

The model takes values on the grid $\{-1, -1 + 1/M, \dots, 1\}$, stored as levels
$0, \dots, 2M$. `Builder.exists_model` gives, for every grid size $M$ and test budget $d$, a
circuit of at most $M^2 (d + 1 + 5(2M + 1))$ gates reading a model $u$ such that no extension by
at most $d$ gates correlates with the residual $M(\pm f - u)$ by more than $1$.

Vadhan's survey (§8.2.3, pp. 300–301) cites Trevisan, Tulsiani and Vadhan for the relation between
Impagliazzo's Hardcore Theorem and regularity lemmas; the model construction and its proof are
derived here.

## References

* [S. Vadhan, *Pseudorandomness* (§8.2.3, pp. 300–301)][vadhan2012pseudorandomness]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Classes

/-- **Shifted lookup in an append.** For lists $u, v$, a default $d$ and an index $i$, entry
$|u| + i$ of $u \mathbin{+\!\!+} v$ (default $d$) is entry $i$ of $v$ (default $d$). -/
theorem getD_append_length_add {α : Type*} (u v : List α) (d : α) (i : ℕ) :
    (u ++ v).getD (u.length + i) d = v.getD i d := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- **Evaluation of a prefix.** If the flat circuit $P$ is a prefix of $Q$, then on every
assignment the list of gate values of $P$ is a prefix of that of $Q$. -/
theorem circuitEval_prefix {n : ℕ} {P Q : List (ACGate n)} (h : P <+: Q) (x : Fin n → Bool) :
    circuitEval P x <+: circuitEval Q x := by
  obtain ⟨T, rfl⟩ := h
  induction T using List.reverseRecOn with
  | nil => simp
  | append_singleton T g ih =>
    rw [← List.append_assoc, circuitEval_append_singleton]
    exact ih.trans (List.prefix_append ..)

end Cslib.Complexity.Classes

namespace Cslib.Complexity.HardcoreModel

open Finset
open scoped BigOperators

/-! ### Building circuits gate by gate -/

/-- **Extension of a list of gates.** For a predicate `Good` on lists of gates, a list $P$, a
budget $c$ and a postcondition, some list $Q$ has $P$ as a prefix, at most $c$ more entries than
$P$, satisfies `Good` when $P$ does, and satisfies the postcondition. -/
def Extends {γ : Type*} (Good : List γ → Prop) (P : List γ) (cost : ℕ)
    (post : List γ → Prop) : Prop :=
  ∃ Q, P <+: Q ∧ Q.length ≤ P.length + cost ∧ (Good P → Good Q) ∧ post Q

/-- **Weakening an extension.** An extension by at most $c$ gates with postcondition $A$ is an
extension by at most $d \ge c$ gates with any postcondition $B$ implied by $A$ on lists with
prefix $P$. -/
theorem Extends.weaken {γ : Type*} {Good : List γ → Prop} {P : List γ} {c d : ℕ}
    {A B : List γ → Prop} (h : Extends Good P c A) (hcd : c ≤ d)
    (hAB : ∀ Q, P <+: Q → A Q → B Q) : Extends Good P d B := by
  obtain ⟨Q, hp, hq, hc, ha⟩ := h
  exact ⟨Q, hp, by omega, hc, hAB Q hp ha⟩

/-- **Chaining extensions.** If $P$ has an extension by at most $c$ gates satisfying $A$, and
every list with prefix $P$ satisfying $A$ has an extension by at most $d$ gates satisfying $B$,
then $P$ has an extension by at most $c + d$ gates satisfying $B$. -/
theorem Extends.bind {γ : Type*} {Good : List γ → Prop} {P : List γ} {c d : ℕ}
    {A B : List γ → Prop} (h : Extends Good P c A)
    (next : ∀ Q, P <+: Q → A Q → Extends Good Q d B) : Extends Good P (c + d) B := by
  obtain ⟨Q, hp, hq, hc, ha⟩ := h
  obtain ⟨R, hr, hs, hc', hb⟩ := next Q hp ha
  exact ⟨R, hp.trans hr, by omega, fun h => hc' (hc h), hb⟩

/-- **The trivial extension.** If $P$ satisfies $A$, then $P$ is its own extension by $0$ gates
satisfying $A$. -/
theorem Extends.refl {γ : Type*} {Good : List γ → Prop} {P : List γ} {A : List γ → Prop}
    (h : A P) : Extends Good P 0 A :=
  ⟨P, List.prefix_rfl, by omega, id, h⟩

/-- **Wire for a function.** For an evaluation map sending a list of gates and an input to the
list of gate values, some gate of $P$ has the value $f(a)$ on every input $a$ (a missing gate
reads false). -/
def HasWireOf {γ α : Type*} (eval : List γ → α → List Bool) (P : List γ) (f : α → Bool) :
    Prop :=
  ∃ i < P.length, ∀ a, (eval P a).getD i false = f a

/-- **Wires survive extension.** If the evaluation map gives one value per gate and maps
prefixes to prefixes, a wire for $f$ in $P$ is a wire for $f$ in every list with prefix $P$. -/
theorem HasWireOf.mono {γ α : Type*} {eval : List γ → α → List Bool}
    (length_eval : ∀ P a, (eval P a).length = P.length)
    (eval_prefix : ∀ {P Q : List γ}, P <+: Q → ∀ a, eval P a <+: eval Q a)
    {P Q : List γ} {f : α → Bool} (h : HasWireOf eval P f) (hPQ : P <+: Q) :
    HasWireOf eval Q f := by
  obtain ⟨i, hi, hw⟩ := h
  refine ⟨i, lt_of_lt_of_le hi hPQ.length_le, fun a => ?_⟩
  obtain ⟨T, hT⟩ := eval_prefix hPQ a
  rw [← hT, List.getD_append _ _ _ _ (by rw [length_eval]; exact hi)]
  exact hw a

/-- **Gate-by-gate circuit builders.** A circuit model on inputs of type $\alpha$ whose circuits
are lists of gates of type $\gamma$, with an evaluation map giving one value per gate and
mapping prefixes to prefixes, an invariant `Good` that the empty circuit satisfies, and
one-gate extensions with wires for constants, the negation of a wire, and the conjunction and
the disjunction of a list of wires. -/
structure Builder (γ α : Type*) where
  /-- The list of gate values of a circuit on an input. -/
  eval : List γ → α → List Bool
  /-- Evaluation gives one value per gate. -/
  length_eval : ∀ P a, (eval P a).length = P.length
  /-- Evaluation maps prefixes to prefixes. -/
  eval_prefix : ∀ {P Q : List γ}, P <+: Q → ∀ a, eval P a <+: eval Q a
  /-- The invariant kept by extensions, such as well-formedness. -/
  Good : List γ → Prop
  /-- The empty circuit satisfies the invariant. -/
  good_nil : Good []
  /-- A one-gate extension with a wire for a constant. -/
  const : ∀ (P : List γ) (b : Bool), Extends Good P 1 (fun Q => HasWireOf eval Q fun _ => b)
  /-- A one-gate extension with a wire for the negation of a wire. -/
  not : ∀ {P : List γ} {f : α → Bool}, HasWireOf eval P f →
    Extends Good P 1 (fun Q => HasWireOf eval Q fun a => !f a)
  /-- A one-gate extension with a wire for the conjunction of a list of wires. -/
  all : ∀ {P : List γ} {ι : Type} (L : List ι) {g : ι → α → Bool},
    (∀ j, HasWireOf eval P (g j)) →
      Extends Good P 1 (fun Q => HasWireOf eval Q fun a => L.all fun j => g j a)
  /-- A one-gate extension with a wire for the disjunction of a list of wires. -/
  any : ∀ {P : List γ} {ι : Type} (L : List ι) {g : ι → α → Bool},
    (∀ j, HasWireOf eval P (g j)) →
      Extends Good P 1 (fun Q => HasWireOf eval Q fun a => L.any fun j => g j a)

namespace Builder

variable {γ α : Type*} (K : Builder γ α)

/-- **Wires survive extension in a builder.** A wire for $f$ in $P$ is a wire for $f$ in every
circuit with prefix $P$. -/
theorem wire_mono {P Q : List γ} {f : α → Bool} (h : HasWireOf K.eval P f) (hPQ : P <+: Q) :
    HasWireOf K.eval Q f :=
  h.mono K.length_eval K.eval_prefix hPQ

/-- **One wire per index.** If, for each index $i$ of the list $L$, every circuit with prefix $P$
has an extension by at most $d$ gates with a wire for $g(i)$, then $P$ has an extension by at
most $|L| d$ gates with a wire for $g(i)$ for every $i$ in $L$. -/
theorem each {ι : Type*} {P : List γ} (L : List ι) (d : ℕ) {g : ι → α → Bool}
    (build : ∀ Q, P <+: Q → ∀ i ∈ L, Extends K.Good Q d (fun R => HasWireOf K.eval R (g i))) :
    Extends K.Good P (L.length * d) (fun Q => ∀ i ∈ L, HasWireOf K.eval Q (g i)) := by
  induction L generalizing P with
  | nil => exact ⟨P, List.prefix_rfl, by simp, id, by simp⟩
  | cons i L ih =>
    have h1 := build P List.prefix_rfl i (by simp)
    refine (h1.bind (d := L.length * d) fun Q hPQ hi => ?_).weaken
      (by rw [List.length_cons, Nat.succ_mul]; omega) (fun _ _ h => h)
    refine (ih (P := Q) (fun R hQR j hj => build R (hPQ.trans hQR) j (by simp [hj]))).weaken
      le_rfl (fun R hQR hR j hj => ?_)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact K.wire_mono hi hQR
    · exact hR j hj

/-- **Readable functions.** A function $u$ from inputs to $\{0, \dots, N-1\}$ is readable from
the circuit $P$ when, for every circuit $Q$ with prefix $P$ and every predicate $p$ on
$\{0, \dots, N-1\}$, $Q$ has an extension by one gate with a wire for $p \circ u$. -/
def Readable (P : List γ) {N : ℕ} (u : α → Fin N) : Prop :=
  ∀ Q, P <+: Q → ∀ p : Fin N → Bool,
    Extends K.Good Q 1 (fun R => HasWireOf K.eval R fun a => p (u a))

/-- **Indicator wires make a function readable.** If $P$ has a wire for the indicator of
$u = i$ for every $i < N$, then $u$ is readable from $P$: a predicate $p$ of $u$ is the
disjunction of the indicators of the values satisfying $p$. -/
theorem readable_of_indicators {P : List γ} {N : ℕ} {u : α → Fin N}
    (h : ∀ i, HasWireOf K.eval P (fun a => decide (u a = i))) : K.Readable P u := by
  intro Q hp p
  let L := (List.finRange N).filter p
  have eqv (a : α) : L.any (fun i => decide (u a = i)) = p (u a) := by
    apply Bool.eq_iff_iff.mpr
    simp [L]
  simpa only [eqv] using K.any L (fun i => K.wire_mono (h i) hp)

/-- **One step of a readable function.** If $u$ is readable from $P$ and $P$ has a wire for
$b$, then for every map `step` from a value and a bit to a value, $P$ has an extension by at most
$1 + 5N$ gates from which $a \mapsto \mathrm{step}(u(a), b(a))$ is readable. -/
theorem build_transition {P : List γ} {N : ℕ} {u : α → Fin N} (hu : K.Readable P u)
    {b : α → Bool} (hb : HasWireOf K.eval P b) (step : Fin N → Bool → Fin N) :
    Extends K.Good P (1 + N * 5) (fun Q => K.Readable Q (fun a => step (u a) (b a))) := by
  apply (K.not hb).bind
  intro R hPR hnb
  let p (i : Fin N) (a : α) := decide (step (u a) (b a) = i)
  have build (Q : List γ) (hr : R <+: Q) (i : Fin N) (_ : i ∈ List.finRange N) :
      Extends K.Good Q 5 (fun S => HasWireOf K.eval S (p i)) := by
    apply (hu Q (hPR.trans hr) (fun j => decide (step j true = i))).bind (d := 4)
    intro A ha ht
    apply (hu A (hPR.trans (hr.trans ha)) (fun j => decide (step j false = i))).bind (d := 3)
    intro B hab hf
    have hQB := ha.trans hab
    have h1 := K.all (P := B) [true, false]
      (g := fun c => if c then b else (fun a => decide (step (u a) true = i)))
      (fun c => by
        cases c
        · simpa using K.wire_mono ht hab
        · simpa using K.wire_mono hb (hPR.trans (hr.trans hQB)))
    apply h1.bind (d := 2)
    intro C hbc hw1
    have h2 := K.all (P := C) [true, false]
      (g := fun c => if c then (fun a => !(b a)) else (fun a => decide (step (u a) false = i)))
      (fun c => by
        cases c
        · simpa using K.wire_mono hf hbc
        · simpa using K.wire_mono hnb (hr.trans (hQB.trans hbc)))
    apply h2.bind (d := 1)
    intro D hcd hw0
    have h3 := K.any (P := D) [true, false]
      (g := fun c => if c then (fun a => b a && decide (step (u a) true = i))
        else (fun a => !(b a) && decide (step (u a) false = i)))
      (fun c => by
        cases c
        · simpa using hw0
        · simpa using K.wire_mono hw1 hcd)
    refine h3.weaken le_rfl (fun S _ hS => ?_)
    convert hS using 2 with a
    cases ha : b a <;> simp [p, ha]
  apply (K.each (List.finRange N) 5 build).weaken (by simp)
  intro Q _ h
  exact K.readable_of_indicators (fun i => h i (List.mem_finRange i))

end Builder

/-! ### Signs and the grid -/

/-- **Sign of a bit.** $-1$ for true and $1$ for false. -/
def bitSign (b : Bool) : ℚ := if b then -1 else 1

/-- **Signs have absolute value one.** -/
theorem abs_bitSign (b : Bool) : |bitSign b| = 1 := by cases b <;> norm_num [bitSign]

/-- **Sign of a negation.** $\mathrm{sgn}(\lnot b) = -\mathrm{sgn}(b)$. -/
theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by cases b <;> simp [bitSign]

/-- **Sign of an exclusive or.** $\mathrm{sgn}(a \oplus b) = \mathrm{sgn}(a)\,\mathrm{sgn}(b)$. -/
theorem bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

/-- **Product of signs.** $\mathrm{sgn}(a)\,\mathrm{sgn}(b)$ is $1$ when $a = b$ and $-1$
otherwise. -/
theorem bitSign_mul_bitSign (a b : Bool) :
    bitSign a * bitSign b = 2 * (if a = b then 1 else 0) - 1 := by
  cases a <;> cases b <;> norm_num [bitSign]

/-- **Sign of a parity.** For finitely many bits $b_i$, the sign of the parity of the number of
true $b_i$ is the product of the signs $\mathrm{sgn}(b_i)$. -/
theorem bitSign_parity {ι : Type*} [Fintype ι] (b : ι → Bool) :
    bitSign (decide ((univ.filter fun i => b i).card % 2 = 1)) = ∏ i, bitSign (b i) := by
  classical
  simp only [bitSign, decide_eq_true_eq, Finset.prod_ite, prod_const, one_pow, mul_one]
  rw [neg_one_pow_eq_pow_mod_two]
  have hm := Nat.mod_lt (univ.filter (fun i => b i = true)).card (by decide : 0 < 2)
  split <;> rename_i h
  · rw [h]; norm_num
  · rw [show (univ.filter (fun i => b i = true)).card % 2 = 0 by omega]; norm_num

/-- **Grid levels.** The levels $0, \dots, 2M$ of the grid with step $1/M$ on $[-1, 1]$. -/
abbrev Level (M : ℕ) := Fin (2 * M + 1)

/-- **Grid value.** The level $j \in \{0, \dots, 2M\}$ stands for $(j - M)/M \in [-1, 1]$. -/
def gridVal (M : ℕ) (j : Level M) : ℚ := ((j : ℕ) - (M : ℚ)) / M

/-- **Grid values lie in $[-1, 1]$.** For $M > 0$, every grid value has absolute value at most
$1$. -/
theorem abs_gridVal_le_one {M : ℕ} (hM : 0 < M) (j : Level M) : |gridVal M j| ≤ 1 := by
  have hpos : (0 : ℚ) < M := by exact_mod_cast hM
  have hj : j.val ≤ 2 * M := by have := j.isLt; omega
  have hj' : (j.val : ℚ) ≤ 2 * M := by exact_mod_cast hj
  rw [gridVal, abs_le]
  constructor
  · rw [le_div_iff₀ hpos]; linarith [Nat.cast_nonneg (α := ℚ) j.val]
  · rw [div_le_iff₀ hpos]; linarith

/-- **One grid step.** Level $j$ moves down by one (stopping at $0$) for the bit true and up by
one (stopping at $2M$) for the bit false. -/
def advance {M : ℕ} (j : Level M) (b : Bool) : Level M :=
  if b then ⟨j.val - 1, by have := j.isLt; omega⟩
  else ⟨min (j.val + 1) (2 * M), by omega⟩

/-- **Residual.** The scaled error $M \cdot \mathrm{sgn}(t) - (j - M)$ of the level $j$ against
the target bit $t$, that is, $M(\mathrm{sgn}(t) - v)$ for the grid value $v$ of $j$. -/
def residual {M : ℕ} (target : Bool) (j : Level M) : ℚ :=
  M * bitSign target - (j.val - (M : ℚ))

/-- **A grid step decreases the squared residual.** Moving level $j$ one step in the direction
of the bit $b$ changes the squared residual $r^2$ to at most $r^2 - 2 r\,\mathrm{sgn}(b) + 1$. -/
theorem sq_residual_advance_le {M : ℕ} (target b : Bool) (j : Level M) :
    (residual target (advance j b)) ^ 2 ≤
      (residual target j) ^ 2 - 2 * (residual target j * bitSign b) + 1 := by
  have hj : j.val ≤ 2 * M := by have := j.isLt; omega
  cases b
  · by_cases h : j.val < 2 * M
    · simp [advance, min_eq_left (by omega : j.val + 1 ≤ 2 * M), residual, bitSign]
      ring_nf
      rfl
    · have h' : j.val = 2 * M := by omega
      cases target <;> simp [advance, h', residual, bitSign] <;> nlinarith
  · by_cases h : 1 ≤ j.val
    · simp [advance, residual, bitSign, Nat.cast_sub h]
      ring_nf
      rfl
    · have h' : j.val = 0 := by omega
      cases target <;> simp [advance, h', residual, bitSign]
      nlinarith

/-- **From residual to error correlation.** For $M > 0$, if the mean of the residual of $u$
against $f$ times $\mathrm{sgn}(h)$ is at most $1$, then the mean of
$(\mathrm{sgn}(f) - v(u)) \cdot \mathrm{sgn}(h)$ is at most $1/M$, where $v$ is the grid value. -/
theorem expect_error_le_of_residual {α : Type*} [Fintype α] {M : ℕ} (hM : 0 < M)
    (f : α → Bool) (u : α → Level M) (h : α → Bool)
    (hres : (𝔼 x, residual (f x) (u x) * bitSign (h x)) ≤ 1) :
    (𝔼 x, (bitSign (f x) - gridVal M (u x)) * bitSign (h x)) ≤ 1 / M := by
  have hpos : (0 : ℚ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hpos, Finset.expect_mul]
  convert hres using 2 with x
  dsimp [gridVal, residual]
  field_simp

/-! ### The model -/

/-- **Gate budget of one model update.** A test of at most $d$ gates, a negation and $5$ gates
for each of the $2M + 1$ levels. -/
def loopCost (M d : ℕ) : ℕ := d + 1 + (2 * M + 1) * 5

/-- **Low-complexity model.** For a builder $K$ on a nonempty finite input type, a grid size
$M$, a test budget $d$ and a Boolean function $f$, there are a circuit $P$ satisfying the
builder's invariant with at most $M^2 (d + 1 + 5(2M + 1))$ gates and a grid function $u$
readable from $P$ such that every extension of $P$ by at most $d$ gates with a wire for $h$
satisfies $\mathbb{E}_x[r(f(x), u(x)) \cdot \mathrm{sgn}(h(x))] \le 1$, where $r$ is the
residual. -/
theorem Builder.exists_model {γ α : Type*} [Fintype α] [Nonempty α] (K : Builder γ α)
    (M d : ℕ) (f : α → Bool) :
    ∃ (P : List γ) (u : α → Level M),
      K.Good P ∧ P.length ≤ M ^ 2 * loopCost M d ∧ K.Readable P u ∧
      ∀ h : α → Bool, Extends K.Good P d (fun Q => HasWireOf K.eval Q h) →
        (𝔼 x, residual (f x) (u x) * bitSign (h x)) ≤ 1 := by
  classical
  by_contra! hbad
  let B := loopCost M d
  -- A failed test decreases the squared residual by at least one. The starting value is M².
  have iterate (t : ℕ) (ht : t ≤ M ^ 2 + 1) :
      ∃ (P : List γ) (u : α → Level M),
        K.Good P ∧ P.length ≤ t * B ∧ K.Readable P u ∧
          (𝔼 x, (residual (f x) (u x)) ^ 2) ≤ (M : ℚ) ^ 2 - t := by
    induction t with
    | zero =>
      let j : Level M := ⟨M, by omega⟩
      refine ⟨[], fun _ => j, K.good_nil, by simp, fun Q _ p => K.const Q (p j), ?_⟩
      have h (x : α) : residual (f x) j ^ 2 = (M : ℚ) ^ 2 := by
        cases hx : f x <;> simp [j, residual, bitSign]
      simp [h]
    | succ t ih =>
      obtain ⟨P, u, hPc, hP, hu, hpot⟩ := ih (by omega)
      obtain ⟨h, hem, hcorr⟩ := hbad P u hPc (hP.trans (Nat.mul_le_mul_right _ (by omega))) hu
      obtain ⟨Q, hp, hQ, hQc, hw⟩ := hem
      obtain ⟨R, _, hR, hRc, hur⟩ := K.build_transition
        (P := Q) (fun S hqs => hu S (hp.trans hqs)) hw advance
      refine ⟨R, _, hRc (hQc hPc), ?_, hur, ?_⟩
      · rw [Nat.succ_mul]
        dsimp [B, loopCost] at *
        omega
      · have he := Finset.expect_le_expect (s := Finset.univ)
          (fun x _ => sq_residual_advance_le (f x) (h x) (u x))
        simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
          Fintype.expect_const] at he
        push_cast
        linarith
  obtain ⟨P, u, _, _, _, hu⟩ := iterate (M ^ 2 + 1) le_rfl
  have hnonneg := Finset.expect_nonneg (s := Finset.univ)
    (fun x _ => sq_nonneg (residual (f x) (u x)))
  push_cast at hu
  linarith

end Cslib.Complexity.HardcoreModel

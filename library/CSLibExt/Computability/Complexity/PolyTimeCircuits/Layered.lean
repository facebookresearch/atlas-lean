/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ACGateBridge
public import CSLibExt.Computability.Complexity.NisanWigderson.Defs

/-!
# Layered flat circuits

A flat circuit that iterates one fixed "selector" update on a row of bits. A row is a function
from positions to booleans, of which the positions below a width $W$ matter. A *layer*
$L$ has $N$ selectors; selector $i$ is the conjunction of the bits of the current row at the
positions listed by $\mathrm{sit}(i)$, and each new bit $p$ is the disjunction over $i < N$ of
selector $i$ and a term $\mathrm{term}(p, i)$ that is false, true or one bit of the current row.
The circuit `Layer.circuit` computes a first row of literals of the inputs, applies the layer
update $T$ times and outputs one bit of the last row; it has
$2 + 2m + W + T (N + WN + W) + 1$ gates on $m$ inputs (`Layer.length_circuit`), is well-formed and
mod-free, and computes that bit (`Layer.computes_circuit`).

This is the circuit form of a tableau of a Turing machine (one row per step, one-hot cells and
one selector per local situation), as in the proof that polynomial-time computable functions have
polynomial-size circuits.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§6.1,
  Theorem 6.7 and Remark 6.8)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeCircuits

open Cslib.Complexity.Classes Cslib.Complexity.NisanWigderson

set_option autoImplicit false

/-! ### Evaluating a flat circuit against intended gate values -/

/-- **Value of a gate from intended values.** For an assignment $a$ of the $n$ inputs and a map
$v$ from gate positions to booleans, the value of a gate read from $v$: $a(i)$ for the input
$x_i$, $b$ for the constant $b$, $\lnot v(r)$ for the negation of gate $r$, the conjunction
(disjunction) of the $v(r)$ over the listed $r$ for an and (or) gate, and for a mod gate with
modulus $k$ and list $l$, false if $k = 0$ and otherwise whether the number of entries $r$ of $l$
with $v(r)$ true is divisible by $k$. -/
def gateVal {n : ℕ} (val : ℕ → Bool) (a : Fin n → Bool) : ACGate n → Bool
  | .var i => a i
  | .const b => b
  | .notGate r => !(val r)
  | .andGate l => l.all val
  | .orGate l => l.any val
  | .modGate k l => if k = 0 then false else (l.filter val).length % k = 0

/-- **Congruence for disjunctions over a list.** If $f$ and $g$ agree on every element of $l$,
then the disjunction of $f$ over $l$ equals that of $g$. -/
theorem any_congr_mem {l : List ℕ} {f g : ℕ → Bool} (h : ∀ r ∈ l, f r = g r) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons r l ih =>
      simp only [List.any_cons, h r (by simp), ih fun s hs => h s (by simp [hs])]

/-- **Quotient and remainder of $o + tD$.** For $o < D$, $(o + tD) / D = t$ and
$(o + tD) \bmod D = o$. -/
theorem div_mod_add_mul (t o D : ℕ) (h : o < D) :
    (o + t * D) / D = t ∧ (o + t * D) % D = o :=
  ⟨by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add],
    by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]⟩

private theorem gateValue_eq_gateVal {n : ℕ} (vs : List Bool) (val : ℕ → Bool)
    (a : Fin n → Bool) (g : ACGate n) (h : ∀ r ∈ gateInputs g, vs.getD r false = val r) :
    gateValue vs a g = gateVal val a g := by
  cases g with
  | var i => rfl
  | const b => rfl
  | notGate r => simp only [gateValue, gateVal, h r (by simp [gateInputs])]
  | andGate l => simp only [gateValue, gateVal]; exact all_congr_mem fun r hr => h r hr
  | orGate l => simp only [gateValue, gateVal]; exact any_congr_mem fun r hr => h r hr
  | modGate k l =>
      have h' : ∀ r ∈ l, vs.getD r false = val r := h
      simp only [gateValue, gateVal]
      rw [List.filter_congr h']

/-- **Evaluation from intended values.** Let $G$ map positions to gates and $v$ positions to
booleans, and let $a$ be an assignment. If for every $j < \ell$ the gate $G(j)$ reads only
positions below $j$ and its value read from $v$ is $v(j)$, then the circuit
$G(0), \dots, G(\ell - 1)$ evaluates on $a$ to the list $v(0), \dots, v(\ell - 1)$. -/
theorem circuitEval_map_range {n : ℕ} (G : ℕ → ACGate n) (val : ℕ → Bool) (a : Fin n → Bool) :
    ∀ len : ℕ, (∀ j < len, ∀ r ∈ gateInputs (G j), r < j) →
      (∀ j < len, gateVal val a (G j) = val j) →
      circuitEval ((List.range len).map G) a = (List.range len).map val
  | 0, _, _ => rfl
  | len + 1, hwf, hval => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton,
      List.map_singleton, circuitEval_append_singleton,
      circuitEval_map_range G val a len (fun j hj => hwf j (by omega))
        (fun j hj => hval j (by omega))]
    congr 1
    rw [gateValue_eq_gateVal _ val a _ (fun r hr => ?_), hval len (by omega)]
    have hr' := hwf len (by omega) r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr']
    rfl

/-- **Admissibility of a circuit given by its gates.** If for every $j < \ell$ the gate $G(j)$
reads only positions below $j$ and is not a mod gate, then the circuit $G(0), \dots, G(\ell - 1)$
is well-formed and mod-free. -/
theorem isCircuit_map_range {n : ℕ} (G : ℕ → ACGate n) (len : ℕ)
    (hwf : ∀ j < len, ∀ r ∈ gateInputs (G j), r < j)
    (hmod : ∀ j < len, ∀ k l, G j ≠ .modGate k l) :
    IsCircuit ((List.range len).map G) := by
  refine ⟨fun j hj r hr => ?_, fun g hg => ?_⟩
  · simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range] at hr
    exact hwf j hj r hr
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hj
    cases hG : G j with
    | modGate k l => exact (hmod j hj k l hG).elim
    | _ => trivial

/-! ### Literals, terms and layers -/

/-- **Literals of the inputs.** A literal over $m$ inputs is a constant $b$, an input $x_i$ or a
negated input $\lnot x_i$. -/
inductive Lit (m : ℕ) where
  /-- The constant `b`. -/
  | const (b : Bool)
  /-- The input `i`. -/
  | pos (i : Fin m)
  /-- The negation of input `i`. -/
  | neg (i : Fin m)

/-- **Value of a literal.** On an assignment $a$ of the $m$ inputs, the constant $b$ has value
$b$, the input $x_i$ has value $a(i)$ and the negated input $\lnot x_i$ has value $\lnot a(i)$. -/
def Lit.eval {m : ℕ} : Lit m → (Fin m → Bool) → Bool
  | .const b, _ => b
  | .pos i, a => a i
  | .neg i, a => !a i

/-- **Gate of a literal.** The position of the gate that holds a literal in the prefix of a
layered circuit on $m$ inputs: gate $0$ is the constant false, gate $1$ the constant true, gate
$2 + i$ the input $x_i$ and gate $2 + m + i$ its negation. -/
def Lit.ref {m : ℕ} : Lit m → ℕ
  | .const false => 0
  | .const true => 1
  | .pos i => 2 + i
  | .neg i => 2 + m + i

/-- **Terms of a layer.** The term joined to a selector in a layer update: false, true, or the
bit of the current row at position $q$. -/
inductive Term where
  /-- The constant false. -/
  | off
  /-- The constant true. -/
  | on
  /-- The bit at position `q` of the current row. -/
  | bit (q : ℕ)

/-- **Value of a term.** On a row $\rho$ (a map from positions to booleans), the term false has
value false, the term true has value true and the term reading position $q$ has value
$\rho(q)$. -/
def Term.eval (row : ℕ → Bool) : Term → Bool
  | .off => false
  | .on => true
  | .bit q => row q

/-- **Inputs of a term gate.** The gate positions that the conjunction of selector gate $s$ and a
term reads when the current row starts at position $b$: the constant false gate $0$ for the term
false, $s$ alone for the term true, and $s$ and $b + q$ for the term reading position $q$. -/
def Term.refs (s b : ℕ) : Term → List ℕ
  | .off => [0]
  | .on => [s]
  | .bit q => [s, b + q]

/-- **Layers.** A layer consists of a row width $W$, a number $N$ of selectors, for each selector
$i$ a list $\mathrm{sit}(i)$ of row positions, and for each position $p$ and selector $i$ a
term $\mathrm{term}(p, i)$. -/
structure Layer where
  /-- The row width. -/
  W : ℕ
  /-- The number of selectors. -/
  N : ℕ
  /-- The positions read by each selector. -/
  sit : ℕ → List ℕ
  /-- The term of each position and selector. -/
  term : ℕ → ℕ → Term

namespace Layer

/-- **The layer update.** For a layer $L$ and a row $\rho$, the new row has at position $p$ the
disjunction over the selectors $i < N$ of the conjunction of the bits $\rho(q)$, $q$ in
$\mathrm{sit}(i)$, and the value of $\mathrm{term}(p, i)$ on $\rho$. -/
def step (L : Layer) (row : ℕ → Bool) : ℕ → Bool :=
  fun p => (List.range L.N).any fun i => (L.sit i).all row && (L.term p i).eval row

/-- **Iterated layer update.** For a layer $L$ and a row $\rho$, the row after $t$ updates. -/
def run (L : Layer) (row : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => row
  | t + 1 => L.step (run L row t)

/-- **Gates per layer.** A layer with row width $W$ and $N$ selectors takes $N + WN + W$ gates:
$N$ selector gates, $WN$ term gates and $W$ new row bits. -/
def D (L : Layer) : ℕ := L.N + L.W * L.N + L.W

/-- **Gates of a layered circuit.** For a layer $L$ of width $W$ with $N$ selectors and $D$ gates
per layer, literals $\iota$ of $m$ inputs, a number $T$ of layers and an output position, gate
$j$ of the layered circuit is: the constant false ($j = 0$) and true ($j = 1$); the input
$x_{j-2}$ for $2 \le j < 2 + m$; the negation of input $x_{j - 2 - m}$ for $2 + m \le j < B$,
where $B = 2 + 2m$; the bit $\iota(p)$ of the first row for $j = B + p$, $p < W$; in layer
$t < T$, at offset $o$ from $B + W + tD$, with the current row at $b = B + tD$: the selector
gate $o$ for $o < N$, the term gate of $\mathrm{term}(p, i)$ and selector $i$ for
$o = N + pN + i$, and for $o = N + WN + p$ the disjunction of the term gates of position $p$;
and finally the copy of the output bit of the last row. -/
def gate (L : Layer) (m : ℕ) (init : ℕ → Lit m) (T out j : ℕ) : ACGate m :=
  if h0 : j = 0 then .const false
  else if h1 : j = 1 then .const true
  else if h : j < 2 + m then .var ⟨j - 2, by omega⟩
  else if j < 2 + 2 * m then .notGate (j - m)
  else if j < 2 + 2 * m + L.W then .orGate [(init (j - (2 + 2 * m))).ref]
  else if j < 2 + 2 * m + L.W + T * L.D then
    if (j - (2 + 2 * m + L.W)) % L.D < L.N then
      .andGate ((L.sit ((j - (2 + 2 * m + L.W)) % L.D)).map
        (2 + 2 * m + (j - (2 + 2 * m + L.W)) / L.D * L.D + ·))
    else if (j - (2 + 2 * m + L.W)) % L.D < L.N + L.W * L.N then
      .andGate ((L.term (((j - (2 + 2 * m + L.W)) % L.D - L.N) / L.N)
          (((j - (2 + 2 * m + L.W)) % L.D - L.N) % L.N)).refs
        (2 + 2 * m + (j - (2 + 2 * m + L.W)) / L.D * L.D + L.W +
          ((j - (2 + 2 * m + L.W)) % L.D - L.N) % L.N)
        (2 + 2 * m + (j - (2 + 2 * m + L.W)) / L.D * L.D))
    else
      .orGate ((List.range L.N).map fun i =>
        2 + 2 * m + (j - (2 + 2 * m + L.W)) / L.D * L.D + L.W + L.N +
          ((j - (2 + 2 * m + L.W)) % L.D - L.N - L.W * L.N) * L.N + i)
  else .orGate [2 + 2 * m + T * L.D + out]

/-- **The layered circuit.** For a layer $L$ with $D$ gates per layer, literals $\iota$ of $m$
inputs, a number $T$ of layers and an output position, the flat circuit of the gates
$0, \dots, 2 + 2m + W + TD$ of the layered circuit: it computes the first row from the literals,
applies the layer update $T$ times and copies the output bit of the last row. -/
def circuit (L : Layer) (m : ℕ) (init : ℕ → Lit m) (T out : ℕ) : List (ACGate m) :=
  (List.range (2 + 2 * m + L.W + T * L.D + 1)).map (L.gate m init T out)

/-- **Rows of a layered circuit.** For a layer $L$, literals $\iota$ of $m$ inputs and an
assignment $a$, the row after $t$ updates of the first row $p \mapsto \iota(p)(a)$. -/
def row (L : Layer) {m : ℕ} (init : ℕ → Lit m) (a : Fin m → Bool) (t : ℕ) : ℕ → Bool :=
  L.run (fun p => (init p).eval a) t

/-- **Intended gate values of a layered circuit.** The value that gate $j$ of the layered circuit
takes on the assignment $a$, described through the rows of the circuit: the constants, inputs and
negated inputs; the bits of the first row; in layer $t$, the value of selector $i$ (the
conjunction of the bits of row $t$ listed by $\mathrm{sit}(i)$), of the term gate of position $p$
and selector $i$, and the bits of row $t + 1$; and the output bit of row $T$. -/
def val (L : Layer) (m : ℕ) (init : ℕ → Lit m) (T out : ℕ) (a : Fin m → Bool) (j : ℕ) : Bool :=
  if h0 : j = 0 then false
  else if h1 : j = 1 then true
  else if h : j < 2 + m then a ⟨j - 2, by omega⟩
  else if h' : j < 2 + 2 * m then !a ⟨j - 2 - m, by omega⟩
  else if j < 2 + 2 * m + L.W then (init (j - (2 + 2 * m))).eval a
  else if j < 2 + 2 * m + L.W + T * L.D then
    if (j - (2 + 2 * m + L.W)) % L.D < L.N then
      (L.sit ((j - (2 + 2 * m + L.W)) % L.D)).all
        (L.row init a ((j - (2 + 2 * m + L.W)) / L.D))
    else if (j - (2 + 2 * m + L.W)) % L.D < L.N + L.W * L.N then
      (L.sit (((j - (2 + 2 * m + L.W)) % L.D - L.N) % L.N)).all
          (L.row init a ((j - (2 + 2 * m + L.W)) / L.D)) &&
        (L.term (((j - (2 + 2 * m + L.W)) % L.D - L.N) / L.N)
          (((j - (2 + 2 * m + L.W)) % L.D - L.N) % L.N)).eval
            (L.row init a ((j - (2 + 2 * m + L.W)) / L.D))
    else
      L.row init a ((j - (2 + 2 * m + L.W)) / L.D + 1)
        ((j - (2 + 2 * m + L.W)) % L.D - L.N - L.W * L.N)
  else L.row init a T out

/-- **Size of the layered circuit.** The layered circuit of a layer of width $W$ with $D$ gates
per layer, on $m$ inputs and with $T$ layers, has $2 + 2m + W + TD + 1$ gates. -/
theorem length_circuit (L : Layer) (m : ℕ) (init : ℕ → Lit m) (T out : ℕ) :
    (L.circuit m init T out).length = 2 + 2 * m + L.W + T * L.D + 1 := by
  simp [circuit]

variable {L : Layer}

private theorem D_def : L.D = L.N + L.W * L.N + L.W := rfl

private theorem row_succ {m : ℕ} (init : ℕ → Lit m) (a : Fin m → Bool) (t : ℕ) :
    L.row init a (t + 1) = L.step (L.row init a t) := rfl

section Values

variable {m : ℕ} {init : ℕ → Lit m} {T out : ℕ} (a : Fin m → Bool)

private theorem val_layer {t o : ℕ} (ht : t < T) (ho : o < L.D) :
    L.val m init T out a (2 + 2 * m + L.W + t * L.D + o) =
      if o < L.N then (L.sit o).all (L.row init a t)
      else if o < L.N + L.W * L.N then
        (L.sit ((o - L.N) % L.N)).all (L.row init a t) &&
          (L.term ((o - L.N) / L.N) ((o - L.N) % L.N)).eval (L.row init a t)
      else L.row init a (t + 1) (o - L.N - L.W * L.N) := by
  have hle : (t + 1) * L.D ≤ T * L.D := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at hle
  have hu : 2 + 2 * m + L.W + t * L.D + o - (2 + 2 * m + L.W) = o + t * L.D := by omega
  obtain ⟨hd, hm⟩ := div_mod_add_mul t o L.D ho
  simp only [val, dite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o = 0) by omega),
    dite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o = 1) by omega),
    dite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o < 2 + m) by omega),
    dite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o < 2 + 2 * m) by omega),
    ite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o < 2 + 2 * m + L.W) by omega),
    ite_eq_left (show 2 + 2 * m + L.W + t * L.D + o < 2 + 2 * m + L.W + T * L.D by omega), hu, hd,
    hm]

private theorem gate_layer {t o : ℕ} (ht : t < T) (ho : o < L.D) :
    L.gate m init T out (2 + 2 * m + L.W + t * L.D + o) =
      if o < L.N then .andGate ((L.sit o).map (2 + 2 * m + t * L.D + ·))
      else if o < L.N + L.W * L.N then
        .andGate ((L.term ((o - L.N) / L.N) ((o - L.N) % L.N)).refs
          (2 + 2 * m + t * L.D + L.W + (o - L.N) % L.N) (2 + 2 * m + t * L.D))
      else .orGate ((List.range L.N).map fun i =>
        2 + 2 * m + t * L.D + L.W + L.N + (o - L.N - L.W * L.N) * L.N + i) := by
  have hle : (t + 1) * L.D ≤ T * L.D := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at hle
  have hu : 2 + 2 * m + L.W + t * L.D + o - (2 + 2 * m + L.W) = o + t * L.D := by omega
  obtain ⟨hd, hm⟩ := div_mod_add_mul t o L.D ho
  simp only [gate, dite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o = 0) by omega),
    dite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o = 1) by omega),
    dite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o < 2 + m) by omega),
    ite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o < 2 + 2 * m) by omega),
    ite_eq_right (show ¬ (2 + 2 * m + L.W + t * L.D + o < 2 + 2 * m + L.W) by omega),
    ite_eq_left (show 2 + 2 * m + L.W + t * L.D + o < 2 + 2 * m + L.W + T * L.D by omega), hu, hd,
    hm]

/-- Row bits: position `q < W` of row `t ≤ T` sits at gate `B + t D + q`. -/
private theorem val_row {t q : ℕ} (ht : t ≤ T) (hq : q < L.W) :
    L.val m init T out a (2 + 2 * m + t * L.D + q) = L.row init a t q := by
  cases t with
  | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, val,
        dite_eq_right (show ¬ (2 + 2 * m + q = 0) by omega),
        dite_eq_right (show ¬ (2 + 2 * m + q = 1) by omega),
        dite_eq_right (show ¬ (2 + 2 * m + q < 2 + m) by omega),
        dite_eq_right (show ¬ (2 + 2 * m + q < 2 + 2 * m) by omega),
        ite_eq_left (show 2 + 2 * m + q < 2 + 2 * m + L.W by omega),
        show 2 + 2 * m + q - (2 + 2 * m) = q by omega]
      rfl
  | succ t =>
      have hD : L.N + L.W * L.N + q < L.D := by rw [D_def]; omega
      have e : 2 + 2 * m + (t + 1) * L.D + q =
          2 + 2 * m + L.W + t * L.D + (L.N + L.W * L.N + q) := by
        have := D_def (L := L)
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [e, val_layer a (by omega) hD, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1
      omega

private theorem val_sel {t i : ℕ} (ht : t < T) (hi : i < L.N) :
    L.val m init T out a (2 + 2 * m + L.W + t * L.D + i) = (L.sit i).all (L.row init a t) := by
  rw [val_layer a ht (by rw [D_def]; omega), ite_eq_left hi]

private theorem val_term {t p i : ℕ} (ht : t < T) (hp : p < L.W) (hi : i < L.N) :
    L.val m init T out a (2 + 2 * m + L.W + t * L.D + (L.N + p * L.N + i)) =
      ((L.sit i).all (L.row init a t) && (L.term p i).eval (L.row init a t)) := by
  have h1 : (p + 1) * L.N ≤ L.W * L.N := Nat.mul_le_mul_right _ hp
  rw [Nat.succ_mul] at h1
  rw [val_layer a ht (by rw [D_def]; omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  obtain ⟨hd, hm⟩ := div_mod_add_mul p i L.N hi
  have e : L.N + p * L.N + i - L.N = i + p * L.N := by omega
  rw [e, hd, hm]

private theorem val_small {j : ℕ} (h2 : 2 ≤ j) (h : j < 2 + m) :
    L.val m init T out a j = a ⟨j - 2, by omega⟩ := by
  unfold val
  rw [dite_eq_right (show ¬ j = 0 by omega), dite_eq_right (show ¬ j = 1 by omega),
    dite_eq_left h]

private theorem val_negs {j : ℕ} (h2 : 2 + m ≤ j) (h : j < 2 + 2 * m) :
    L.val m init T out a j = !a ⟨j - 2 - m, by omega⟩ := by
  unfold val
  rw [dite_eq_right (show ¬ j = 0 by omega), dite_eq_right (show ¬ j = 1 by omega),
    dite_eq_right (show ¬ j < 2 + m by omega), dite_eq_left h]

private theorem val_ref (l : Lit m) : L.val m init T out a l.ref = l.eval a := by
  cases l with
  | const b => cases b <;> simp [Lit.ref, val, Lit.eval]
  | pos i =>
      have hi := i.2
      change L.val m init T out a (2 + i) = a i
      rw [val_small a (by omega) (by omega)]
      exact congrArg a (Fin.ext (by simp))
  | neg i =>
      have hi := i.2
      change L.val m init T out a (2 + m + i) = !a i
      rw [val_negs a (by omega) (by omega)]
      exact congrArg (fun b => !b) (congrArg a (Fin.ext (by simp only; omega)))

private theorem ref_lt (l : Lit m) : l.ref < 2 + 2 * m := by
  cases l with
  | const b => cases b <;> simp only [Lit.ref] <;> omega
  | pos i => have := i.2; simp only [Lit.ref]; omega
  | neg i => have := i.2; simp only [Lit.ref]; omega

end Values

/-! ### Correctness of the layered circuit -/

section Correct

variable {m : ℕ} {init : ℕ → Lit m} {T out : ℕ}

/-- Each gate reads only earlier gates, and reading the intended values it takes its intended
value. -/
private theorem gate_spec (hsit : ∀ i < L.N, ∀ q ∈ L.sit i, q < L.W)
    (hterm : ∀ p < L.W, ∀ i < L.N, ∀ q, L.term p i = .bit q → q < L.W) (hout : out < L.W)
    (a : Fin m → Bool) (j : ℕ) (hj : j < 2 + 2 * m + L.W + T * L.D + 1) :
    (∀ r ∈ gateInputs (L.gate m init T out j), r < j) ∧
      gateVal (L.val m init T out a) a (L.gate m init T out j) = L.val m init T out a j := by
  by_cases h0 : j = 0
  · subst h0; simp [gate, val, gateInputs, gateVal]
  by_cases h1 : j = 1
  · subst h1; simp [gate, val, gateInputs, gateVal]
  by_cases h2 : j < 2 + m
  · simp only [gate, val, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
    exact ⟨by simp [gateInputs], rfl⟩
  by_cases h3 : j < 2 + 2 * m
  · simp only [gate, val, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, ite_eq_left h3,
      dite_eq_left h3]
    refine ⟨by simp only [gateInputs, List.mem_singleton]; omega, ?_⟩
    simp only [gateVal, val, dite_eq_right (show ¬ (j - m = 0) by omega),
      dite_eq_right (show ¬ (j - m = 1) by omega), dite_eq_left (show j - m < 2 + m by omega)]
    exact congrArg (fun b => !b) (congrArg a (Fin.ext (by dsimp only; omega)))
  by_cases h4 : j < 2 + 2 * m + L.W
  · simp only [gate, val, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, ite_eq_right h3,
      dite_eq_right h3, ite_eq_left h4]
    refine ⟨?_, ?_⟩
    · simp only [gateInputs, List.mem_singleton]
      have := ref_lt (init (j - (2 + 2 * m)))
      omega
    · simp only [gateVal, List.any_cons, List.any_nil, Bool.or_false]
      exact val_ref a _
  by_cases h5 : j < 2 + 2 * m + L.W + T * L.D
  · have hD : 0 < L.D := by
      rcases Nat.eq_zero_or_pos L.D with h | h
      · rw [h, Nat.mul_zero] at h5; omega
      · exact h
    set u := j - (2 + 2 * m + L.W) with hu
    have hj' : j = 2 + 2 * m + L.W + u / L.D * L.D + u % L.D := by
      have := Nat.div_add_mod' u L.D; omega
    have ht : u / L.D < T := by
      rw [Nat.div_lt_iff_lt_mul hD]; omega
    have ho : u % L.D < L.D := Nat.mod_lt _ hD
    generalize u / L.D = t at hj' ht
    generalize u % L.D = o at hj' ho
    subst hj'
    rw [gate_layer ht ho, val_layer a ht ho]
    by_cases hN : o < L.N
    · rw [ite_eq_left hN, ite_eq_left hN]
      refine ⟨?_, ?_⟩
      · simp only [gateInputs, List.mem_map]
        rintro r ⟨q, hq, rfl⟩
        have := hsit o hN q hq
        omega
      · simp only [gateVal, List.all_map]
        refine all_congr_mem fun q hq => ?_
        exact val_row a ht.le (hsit o hN q hq)
    rw [ite_eq_right hN, ite_eq_right hN]
    by_cases hWN : o < L.N + L.W * L.N
    · rw [ite_eq_left hWN, ite_eq_left hWN]
      have hNp : 0 < L.N := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hWN; omega
      have hi : (o - L.N) % L.N < L.N := Nat.mod_lt _ hNp
      have hp : (o - L.N) / L.N < L.W := by
        rw [Nat.div_lt_iff_lt_mul hNp]; omega
      have hsel := val_sel (init := init) (out := out) a ht hi
      have hoi : (o - L.N) % L.N ≤ o := by have := Nat.mod_le (o - L.N) L.N; omega
      cases hT : L.term ((o - L.N) / L.N) ((o - L.N) % L.N) with
      | off =>
          refine ⟨by simp only [Term.refs, gateInputs, List.mem_singleton]; omega, ?_⟩
          simp [Term.refs, gateVal, Term.eval, val]
      | on =>
          refine ⟨by simp only [Term.refs, gateInputs, List.mem_singleton]; omega, ?_⟩
          simp only [Term.refs, gateVal, List.all_cons, List.all_nil, Bool.and_true, Term.eval]
          rw [show 2 + 2 * m + t * L.D + L.W + (o - L.N) % L.N =
            2 + 2 * m + L.W + t * L.D + (o - L.N) % L.N by omega, hsel]
      | bit q =>
          have hq := hterm _ hp _ hi q hT
          refine ⟨?_, ?_⟩
          · simp only [Term.refs, gateInputs, List.mem_cons,
              List.not_mem_nil, or_false]
            omega
          · simp only [Term.refs, gateVal, List.all_cons, List.all_nil, Bool.and_true,
              Term.eval]
            rw [show 2 + 2 * m + t * L.D + L.W + (o - L.N) % L.N =
              2 + 2 * m + L.W + t * L.D + (o - L.N) % L.N by omega, hsel,
              val_row a ht.le hq]
    · rw [ite_eq_right hWN, ite_eq_right hWN]
      have hp : o - L.N - L.W * L.N < L.W := by rw [D_def] at ho; omega
      have h1 : (o - L.N - L.W * L.N + 1) * L.N ≤ L.W * L.N := Nat.mul_le_mul_right _ hp
      rw [Nat.succ_mul] at h1
      refine ⟨?_, ?_⟩
      · simp only [gateInputs, List.mem_map, List.mem_range]
        rintro r ⟨i, hi, rfl⟩
        omega
      · simp only [gateVal, List.any_map]
        rw [row_succ]
        unfold step
        refine any_congr_mem fun i hi => ?_
        rw [List.mem_range] at hi
        simp only [Function.comp_apply]
        rw [show 2 + 2 * m + t * L.D + L.W + L.N + (o - L.N - L.W * L.N) * L.N + i =
          2 + 2 * m + L.W + t * L.D + (L.N + (o - L.N - L.W * L.N) * L.N + i) by omega,
          val_term a ht hp hi]
  · have hjT : j = 2 + 2 * m + L.W + T * L.D := by omega
    simp only [gate, val, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, ite_eq_right h3,
      dite_eq_right h3, ite_eq_right h4,
      ite_eq_right h5]
    refine ⟨by simp only [gateInputs, List.mem_singleton]; omega, ?_⟩
    simp only [gateVal, List.any_cons, List.any_nil, Bool.or_false]
    exact val_row a le_rfl hout

/-- **The layered circuit is admissible.** For a layer $L$ of width $W$ whose selectors and terms
read only positions below $W$, literals of $m$ inputs, a number $T$ of layers and an output
position below $W$, the layered circuit is well-formed and mod-free. -/
theorem isCircuit_circuit (hsit : ∀ i < L.N, ∀ q ∈ L.sit i, q < L.W)
    (hterm : ∀ p < L.W, ∀ i < L.N, ∀ q, L.term p i = .bit q → q < L.W) (hout : out < L.W) :
    IsCircuit (L.circuit m init T out) := by
  refine isCircuit_map_range _ _ (fun j hj => (gate_spec hsit hterm hout (fun _ => false) j hj).1)
    fun j _ k l => ?_
  unfold gate
  split_ifs <;> simp

/-- **The layered circuit computes the output bit of the last row.** For a layer $L$ of width
$W$ whose selectors and terms read only positions below $W$, literals $\iota$ of $m$ inputs, a
number $T$ of layers and an output position $p < W$, on every assignment $a$ the last gate of the
layered circuit exists and has the value at $p$ of the row obtained from the first row
$q \mapsto \iota(q)(a)$ by $T$ layer updates. -/
theorem computes_circuit (hsit : ∀ i < L.N, ∀ q ∈ L.sit i, q < L.W)
    (hterm : ∀ p < L.W, ∀ i < L.N, ∀ q, L.term p i = .bit q → q < L.W) (hout : out < L.W) :
    Computes (L.circuit m init T out) fun a => L.row init a T out := by
  intro a
  unfold circuit
  rw [circuitEval_map_range _ (L.val m init T out a) a _
    (fun j hj => (gate_spec hsit hterm hout a j hj).1)
    (fun j hj => (gate_spec hsit hterm hout a j hj).2)]
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _
    (by simp)]
  simp only [List.getLast?_singleton]
  congr 1
  simp only [val, dite_eq_right (show ¬ (2 + 2 * m + L.W + T * L.D = 0) by omega),
    dite_eq_right (show ¬ (2 + 2 * m + L.W + T * L.D = 1) by omega),
    dite_eq_right (show ¬ (2 + 2 * m + L.W + T * L.D < 2 + m) by omega),
    dite_eq_right (show ¬ (2 + 2 * m + L.W + T * L.D < 2 + 2 * m) by omega),
    ite_eq_right (show ¬ (2 + 2 * m + L.W + T * L.D < 2 + 2 * m + L.W) by omega),
    ite_eq_right (show ¬ (2 + 2 * m + L.W + T * L.D < 2 + 2 * m + L.W + T * L.D) by omega)]

end Correct

end Layer

end Cslib.Complexity.PolyTimeCircuits

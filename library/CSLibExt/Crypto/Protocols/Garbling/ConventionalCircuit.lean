/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.ProjectiveGarbling

/-!
# Conventional circuits and projective garbling

Bellare, Hoang and Rogaway fix a circuit format for garbling: a conventional circuit
`(n, m, q, A, B, G)` has `n` inputs, `q` binary gates and `m` outputs, the last `m` of its `n + q`
wires; each gate reads two earlier wires `A(g) < B(g) < g`, neither of them an output wire, and
computes the Boolean function `G_g`. Its topology forgets the gate functions, and `evcirc`
evaluates it wire by wire. A garbling scheme is projective if each component of a garbled input
depends only on the corresponding input bit and has a length independent of it; equivalently,
the encoding selects one token from a pair of equal-length tokens on each input wire, which is
`Cslib.Crypto.ProjectiveGarbling.select`.

## References

[M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version of
1 October 2012 (§2.3 and §3.2)][bellare2012foundations-full]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Garbling

open Cslib.Crypto.ProjectiveGarbling

/-- **Topological circuit.** A topological circuit `(n, m, q, A, B)` has `n ≥ 2` inputs, `m ≥ 1`
outputs and `q ≥ 1` gates. Wires are numbered from `0`: wire `i < n` carries input bit `i`, gate
`j < q` has outgoing wire `n + j`, and the output wires are the last `m` wires
`n + q - m, …, n + q - 1`. Gate `j` reads the wires `A j < B j < n + j`, and neither is an output
wire (`B j < n + q - m`). The source numbers wires from `1`.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§2.3, "Syntax" and "Topological circuits")][bellare2012foundations-full]. -/
structure TopologicalCircuit where
  /-- The number of inputs. -/
  n : ℕ
  /-- The number of outputs. -/
  m : ℕ
  /-- The number of gates. -/
  q : ℕ
  two_le_n : 2 ≤ n
  one_le_m : 1 ≤ m
  one_le_q : 1 ≤ q
  /-- The first incoming wire of each gate. -/
  A : Fin q → ℕ
  /-- The second incoming wire of each gate. -/
  B : Fin q → ℕ
  A_lt_B : ∀ j, A j < B j
  B_lt_gate : ∀ j, B j < n + j
  B_lt_output : ∀ j, B j < n + q - m

/-- **Conventional circuit.** A conventional circuit `(n, m, q, A, B, G)` is a topological circuit
`(n, m, q, A, B)` together with a Boolean function `G j : Bool → Bool → Bool` for each gate `j`,
applied to the values on its first and second incoming wires. Its topology is the underlying
`TopologicalCircuit`, obtained by forgetting `G`. Gate functions are arbitrary; non-output wires
may feed multiple later gates, while outputs feed none.

The source also lets every string be parsed as a circuit, a fixed default circuit standing for a
string that encodes none; here circuits are typed.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§2.3, "Syntax" and "Topological circuits")][bellare2012foundations-full]. -/
structure ConventionalCircuit extends TopologicalCircuit where
  /-- The Boolean function computed by each gate. -/
  G : Fin q → Bool → Bool → Bool

namespace ConventionalCircuit

/-- **Wire values of a conventional circuit.** For a conventional circuit `f` and an input
`x : Fin n → Bool`, the value on wire `w` is `x w` for an input wire `w < n` and
`G j (value of A j) (value of B j)` for the outgoing wire `w = n + j` of gate `j`. Indices
`w ≥ n + q` get the value `false`; they do not occur in the circuit.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§2.3, procedure evcirc, line 03)][bellare2012foundations-full]. -/
def wireValue (f : ConventionalCircuit) (x : Fin f.n → Bool) (w : ℕ) : Bool :=
  if hw : w < f.n then x ⟨w, hw⟩
  else if hq : w - f.n < f.q then
    have _hA := f.A_lt_B ⟨w - f.n, hq⟩
    have _hB := f.B_lt_gate ⟨w - f.n, hq⟩
    f.G ⟨w - f.n, hq⟩ (wireValue f x (f.A ⟨w - f.n, hq⟩)) (wireValue f x (f.B ⟨w - f.n, hq⟩))
  else false
termination_by w
decreasing_by all_goals simp only at _hA _hB; omega

/-- **Value on an input wire.** For a conventional circuit `f`, an input `x` and an input wire
`i < n`, the value on wire `i` is the input bit `x i`.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§2.3, procedure evcirc)][bellare2012foundations-full]. -/
theorem wireValue_input (f : ConventionalCircuit) (x : Fin f.n → Bool) (i : Fin f.n) :
    f.wireValue x i = x i := by
  rw [wireValue]
  split_ifs with h
  · rfl
  all_goals exact absurd i.isLt h

/-- **Value on a gate's outgoing wire.** For a conventional circuit `f`, an input `x` and a gate
`j < q`, the value on its outgoing wire `n + j` is `G j` applied to the values on the wires `A j`
and `B j`.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§2.3, procedure evcirc, line 03)][bellare2012foundations-full]. -/
theorem wireValue_gate (f : ConventionalCircuit) (x : Fin f.n → Bool) (j : Fin f.q) :
    f.wireValue x (f.n + j) = f.G j (f.wireValue x (f.A j)) (f.wireValue x (f.B j)) := by
  rw [wireValue]
  split_ifs with h₁ h₂
  · omega
  · simp only [Nat.add_sub_cancel_left]
  · omega

/-- **Canonical evaluation of a conventional circuit.** For a conventional circuit `f` and an input
`x : Fin n → Bool`, `evcirc(f, x)` evaluates the gates in order and returns the values on the
output wires: output `i < m` is the value on wire `n + q - m + i`.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§2.3, procedure evcirc)][bellare2012foundations-full]. -/
def eval (f : ConventionalCircuit) (x : Fin f.n → Bool) : Fin f.m → Bool :=
  fun i => f.wireValue x (f.n + f.q - f.m + i)

end ConventionalCircuit

/-- **Projective encoding data.** Let `len : L → ℕ` measure tokens and let
`En : E → (Fin n → Bool) → Fin n → L` map encoding data and an `n`-bit input to a garbled input,
a vector of `n` tokens. Encoding data `e` is projective if for all inputs `x`, `x'` and every
`i < n`, the `i`th tokens of `En e x` and `En e x'` have the same length, and they are equal when
`x` and `x'` have the same `i`th bit. With `L = List Bool` and `len = List.length` these are the
source's strings and lengths. The source requires the garbled input to be an `n`-vector; here `En`
returns one by its type.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§3.2)][bellare2012foundations-full]. -/
def IsProjectiveEncoding {n : ℕ} {E L : Type*} (len : L → ℕ)
    (En : E → (Fin n → Bool) → Fin n → L) (e : E) : Prop :=
  ∀ x x' : Fin n → Bool, ∀ i, len (En e x i) = len (En e x' i) ∧ (x i = x' i → En e x i = En e x' i)

/-- **Projective garbling scheme.** Let a garbling algorithm `Gb` map a security parameter `k` and
an original function `f` with `n` inputs to a distribution on triples `(F, e, d)` of a garbled
function, encoding data and decoding data, and let `En` be its encoding function, as in
`IsProjectiveEncoding`. The scheme is projective if for every `k`, every `f` and every `(F, e, d)`
in the support of `Gb k f`, the encoding data `e` is projective.

Here every original function has the same number `n` of inputs; the source lets it depend on
`f`. The other components of a garbling scheme (evaluation and decoding) play no role.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§3.1 and §3.2)][bellare2012foundations-full]. -/
def IsProjective {n : ℕ} {Fn F E D L : Type*} (len : L → ℕ) (Gb : ℕ → Fn → PMF (F × E × D))
    (En : E → (Fin n → Bool) → Fin n → L) : Prop :=
  ∀ k f, ∀ t ∈ (Gb k f).support, IsProjectiveEncoding len En t.2.1

/-- **Projective encodings select from token pairs.** Let `len : L → ℕ` and
`En : E → (Fin n → Bool) → Fin n → L`. Encoding data `e` is projective exactly when there are
tokens `X i b` for `i < n` and `b : Bool`, with `X i false` and `X i true` of the same length, such
that `En e x` is the projective selection `select X x = (X 0 (x 0), …, X (n-1) (x (n-1)))` for every
input `x`.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§3.2, the description before the definition)][bellare2012foundations-full], which
describes encoding data as a list of token pairs from which the bits of `x` select; the
equivalence is derived here. -/
theorem isProjectiveEncoding_iff {n : ℕ} {E L : Type*} (len : L → ℕ)
    (En : E → (Fin n → Bool) → Fin n → L) (e : E) :
    IsProjectiveEncoding len En e ↔
      ∃ X : Fin n → Bool → L, (∀ i, len (X i false) = len (X i true)) ∧
        ∀ x, En e x = select X x := by
  constructor
  · intro h
    refine ⟨fun i b => En e (fun _ => b) i, fun i => (h _ _ i).1, fun x => ?_⟩
    funext i
    exact (h x (fun _ => x i) i).2 rfl
  · rintro ⟨X, hlen, hEn⟩ x x' i
    simp only [hEn, select]
    refine ⟨?_, fun hi => by rw [hi]⟩
    cases x i <;> cases x' i <;> simp [hlen]

/-- **When main's projective garbling schemes are projective in the sense of the source.** Let `S`
be a `Cslib.Crypto.ProjectiveGarbling.Scheme`, whose encoding data is a family of label pairs used
through `select`, and let `len` measure labels. Viewing `S.garble` as a garbling algorithm that
ignores the security parameter and returns `(F, e, d)` = (garbled circuit, label pairs, decoder),
the scheme is projective exactly when in every supported garbling the two labels of each input
wire have the same length.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, full version
of 1 October 2012 (§3.2)][bellare2012foundations-full]; the statement is derived here. -/
theorem isProjective_scheme_iff {n m : ℕ} {Clear Public Label Encoded Decoder : Type*}
    (S : Scheme n m Clear Public Label Encoded Decoder) (len : Label → ℕ) :
    IsProjective len
        (fun (_ : ℕ) c => (S.garble c).map fun d => (d.circuit, d.labels, d.decoder))
        (fun e x => select e x) ↔
      ∀ c, ∀ d ∈ (S.garble c).support, ∀ i, len (d.labels i false) = len (d.labels i true) := by
  constructor
  · intro h c d hd i
    have ht : (d.circuit, d.labels, d.decoder) ∈
        ((S.garble c).map fun d => (d.circuit, d.labels, d.decoder)).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨d, hd, rfl⟩
    simpa [select] using (h 0 c _ ht (fun _ => false) (fun _ => true) i).1
  · intro h k c t ht
    obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
    exact (isProjectiveEncoding_iff len (fun e x => select e x) d.labels).2
      ⟨d.labels, h c d hd, fun _ => rfl⟩

end Cslib.Crypto.Protocols.Garbling

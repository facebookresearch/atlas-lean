/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PPAD
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Preorder.Finite

/-!
# ITER and EITHER-SOLUTION

We use the inflationary version of ITER in §2.2 of Fearnley et al., not the variant in
Definition 3 that also accepts a move to the left. We reuse the Boolean circuit codes of
`CSLibExt.Computability.Complexity.PPAD`. For ITER a circuit `D` represents `x ↦ max x (D x)`.
This enforces the inequality at each evaluation without testing every input to the circuit.
The first vertex is the all-zero string, as in `endOfLine`.

## References

* [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient Descent:
  CLS = PPAD ∩ PLS* (§2.2, pp. 7–8; §3.1.2, pp. 13–14)][fearnley2023gradient].
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity

open Cslib.SearchProblemsWanted (SearchRel)
open MetaMathlibExt.BitstringEncoding

namespace Iter

/-- An ITER instance code consists of a bit width $n$ and a Boolean circuit code $D$.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (§2.2, p. 7; §3.1.2, p. 13)][fearnley2023gradient]; the code uses
`BoolCircuitCode` from `CSLibExt.Computability.Complexity.PPAD`. -/
abbrev Instance := ℕ × BoolCircuitCode

namespace Instance

/-- The ITER step encoded by $(n,D)$ sends a bitstring $v$ to $C(v)=\max(v,D(v))$ in
lexicographic order with $0<1$. The $n$-bit strings in this order represent $1,\ldots,2^n$.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (§2.2, p. 7)][fearnley2023gradient] for the condition $C(v)\ge v$;
the maximum and the order of the codes are encoding conventions here. -/
def step (I : Instance) (v : List Bool) : List Bool := max v (I.2.eval v)

/-- A code $(n,D)$ is valid if $D$ is a well-formed circuit on $n$ bits with $n$ outputs
and $D(0^n)>0^n$ in lexicographic order, where $0^n$ represents vertex $1$. No code of width
zero is valid.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (§2.2, p. 7; §3.1.2, p. 13)][fearnley2023gradient]. -/
def Valid (I : Instance) : Prop :=
  I.2.WellFormed I.1 ∧ List.replicate I.1 false < I.2.eval (List.replicate I.1 false)

/-- An ITER solution for $(n,D)$ is an $n$-bit string $v$ with $v<C(v)$ and $C(C(v))=C(v)$,
where $C(v)=\max(v,D(v))$ in lexicographic order.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (§2.2, p. 7)][fearnley2023gradient]. -/
def IsSolution (I : Instance) (v : List Bool) : Prop :=
  v.length = I.1 ∧ v < I.step v ∧ I.step (I.step v) = I.step v

/-- For every well-formed circuit $D$ on $n$ bits with $D(0^n)>0^n$, some $n$-bit string
$v$ satisfies $v<C(v)$ and $C(C(v))=C(v)$ for $C(v)=\max(v,D(v))$ in lexicographic order.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (§2.2, p. 7)][fearnley2023gradient]. -/
theorem exists_isSolution {I : Instance} (hI : I.Valid) : ∃ v, I.IsSolution v := by
  let moving := {v : List Bool | v.length = I.1 ∧ v < I.2.eval v}
  have hfin : moving.Finite := (List.finite_length_eq Bool I.1).subset fun _ hv => hv.1
  obtain ⟨v, ⟨hlen, hlt⟩, hmax⟩ := hfin.exists_maximal
    ⟨List.replicate I.1 false, List.length_replicate, hI.2⟩
  have hstop : I.2.eval (I.2.eval v) ≤ I.2.eval v := by
    refine le_of_not_gt fun h => hlt.not_ge (hmax ?_ hlt.le)
    exact ⟨BoolCircuitCode.length_eval hI.1 v, h⟩
  refine ⟨v, hlen, ?_⟩
  rw [step, max_eq_right hlt.le, step, max_eq_left hstop]
  exact ⟨hlt, rfl⟩

end Instance

end Iter

/-- **ITER.** A bitstring decoding to a well-formed $n$-bit circuit code $(n,D)$ with
$D(0^n)>0^n$ admits exactly the encodings of $n$-bit strings $v$ such that $v<C(v)$ and
$C(C(v))=C(v)$, where $C(v)=\max(v,D(v))$ in lexicographic order. Vertex $1$ is $0^n$.
Every other input admits only the empty bitstring.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (§2.2, p. 7)][fearnley2023gradient]; the encodings and the answer
on invalid inputs follow `endOfLine` in `CSLibExt.Computability.Complexity.PPAD`. -/
noncomputable def iter : SearchRel :=
  decodedSearch Iter.Instance.Valid fun _ I v => I.IsSolution v

/-- Suppose $D$ is a well-formed $n$-bit circuit with $0^n<D(0^n)$ and $v\le D(v)$ for
all $n$-bit strings $v$ in lexicographic order. The ITER answers to the encoding of $(n,D)$
are exactly the encodings of $n$-bit strings $v$ with $v<D(v)$ and $D(D(v))=D(v)$.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (§2.2, p. 7)][fearnley2023gradient] for the solution condition. -/
theorem iter_eq_true_iff_of_inflationary {I : Iter.Instance} (hI : I.Valid)
    (h : ∀ v : List Bool, v.length = I.1 → v ≤ I.2.eval v) (y : List Bool) :
    iter (bitEncode I) y = true ↔ ∃ v : List Bool, y = bitEncode v ∧ v.length = I.1 ∧
      v < I.2.eval v ∧ I.2.eval (I.2.eval v) = I.2.eval v := by
  unfold iter
  rw [decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode I) hI]
  refine exists_congr fun v => and_congr_right fun _ => and_congr_right fun hv => ?_
  simp only [Iter.Instance.step, max_eq_right (h v hv),
    max_eq_right (h _ (BoolCircuitCode.length_eval hI.1 v))]

/-- Every bitstring admits an answer in the ITER search relation.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (§2.2, p. 7)][fearnley2023gradient] for valid inputs; the empty
answer on other inputs is the convention of `decodedSearch`. -/
theorem iter_total (s : List Bool) : ∃ y, iter s y = true := by
  unfold iter decodedSearch
  cases bitDecode (α := Iter.Instance) s with
  | none => exact ⟨[], by simp⟩
  | some I =>
    by_cases hI : I.Valid
    · obtain ⟨v, hv⟩ := Iter.Instance.exists_isSolution hI
      refine ⟨bitEncode v, ?_⟩
      simp only [hI, ↓reduceIte, decide_eq_true_eq]
      exact ⟨v, rfl, hv⟩
    · exact ⟨[], by simp [hI]⟩

/-- **EITHER-SOLUTION.** For search relations $A,B$, an input decoding to a pair of bitstrings
$(a,b)$ admits a bitstring $y$ exactly when $A(a,y)$ or $B(b,y)$ holds. An input that does not
decode to a pair admits only the empty bitstring.

Source: [J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, *The Complexity of Gradient
Descent: CLS = PPAD ∩ PLS* (Proposition 3.1, p. 14)][fearnley2023gradient] for the combinator
on TFNP problems; here it acts on arbitrary search relations with the canonical pair encoding. -/
def eitherSolution (A B : SearchRel) : SearchRel := fun s y =>
  match bitDecode (α := List Bool × List Bool) s with
  | some (a, b) => A a y || B b y
  | none => decide (y = [])

end Cslib.Complexity

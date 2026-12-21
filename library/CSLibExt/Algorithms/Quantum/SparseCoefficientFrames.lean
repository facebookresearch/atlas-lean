/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Depth-first evaluation of a single local-circuit coefficient -/

@[expose] public section

namespace LocalCoefficient

open Finset Matrix

variable {m : ℕ} {R : Type*} [Semiring R]
local notation "Bits" n => Fin n → Bool

/-- **A local gate table with a partition of the register wires.**
Partition $m$ bit positions into $k$ selected wires and the remaining wires, where $0\le k\le3$.
A bijection numbers the assignments to the selected wires from zero to $2^k-1$. The gate table
has an output row and input column for each assignment. Entries may belong to any semiring;
complex unitary tables are the quantum instance. A zero-wire table is a scalar.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, Definition 20.13, p. 412, and Theorem 20.25 proof, p. 429,
use elementary operations modifying at most three qubits. The wire and local-index bijections
and extension beyond unitary coefficients are modeling choices here. -/
structure Gate (m : ℕ) (R : Type*) where
  /-- **Assemble a local gate from its wire layout and coefficient table.**
  Choose an arity of at most three, partition the register positions, number the possible local
  bit assignments, and give a scalar for every local output/input pair. Unitarity is not
  assumed for this representation; complex unitary tables give quantum gates.

  Source: Sanjeev Arora and Boaz Barak,
  [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
  web draft of 8 January 2007, Definition 20.13, p. 412 and Theorem 20.25 proof, p. 429.
  This constructor records the local data used for the coefficient recurrence. -/
  mk ::
  /-- **Local arity.**
  Number of wire positions selected by this gate out of the whole register.

  Source: Sanjeev Arora and Boaz Barak,
  [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
  web draft of 8 January 2007, proof of Theorem 20.25, p. 429. The arity is explicit here. -/
  width : ℕ
  /-- **Local arity bound.**
  The number of selected wires is at most three, hence their assignments number at most eight.

  Source: Sanjeev Arora and Boaz Barak,
  [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
  web draft of 8 January 2007, proof of Theorem 20.25, p. 429. This records the arity limit. -/
  small : width ≤ 3
  /-- **Number of unaffected wires.**
  For this gate, the positions left unchanged form a separate block of this size.

  Source: Sanjeev Arora and Boaz Barak,
  [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
  web draft of 8 January 2007, proof of Theorem 20.25, p. 429. We store its size here. -/
  rest : ℕ
  /-- **Partition of physical wire positions.**
  The bijection assigns every register position uniquely to the selected or unchanged block.

  Source: Sanjeev Arora and Boaz Barak,
  [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
  web draft of 8 January 2007, proof of Theorem 20.25, p. 429. We choose the wire bijection here. -/
  wires : Fin m ≃ Fin width ⊕ Fin rest
  /-- **Local assignment numbering.**
  A bijection numbers all settings of the selected bits, without identifying different settings.

  Source: Sanjeev Arora and Boaz Barak,
  [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
  web draft of 8 January 2007, proof of Theorem 20.25, p. 429. We choose the numbering here. -/
  index : (Fin width → Bool) ≃ Fin (2 ^ width)
  /-- **Local coefficient table.**
  In this gate the output index selects the row and the predecessor index selects the column.

  Source: Sanjeev Arora and Boaz Barak,
  [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
  web draft of 8 January 2007, proof of Theorem 20.25, p. 429. Here any semiring is allowed. -/
  table : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) R

/-- **Separate the active row index from the unchanged bits.**
For an $m$-bit assignment and a gate on $k\le3$ wires, extract the local index and the word on
all remaining wires. This is a bijection, so each choice of local input determines exactly one
predecessor with a specified inactive word. The scalar type plays no role in the bijection.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, proof of Theorem 20.25, p. 429, restricts the previous register
indices by the local gate. Here the unaffected wires agree and the selected bits vary. -/
def split (g : Gate m R) : (Bits m) ≃ Fin (2 ^ g.width) × (Bits g.rest) :=
  ((g.wires.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (g.index.prodCongr (Equiv.refl _))

/-- **Register matrix for a gate that leaves unselected bits alone.**
For $m$-bit basis indices $x,z$ and a gate on at most three selected wires, use the local entry
from the selected bits of $z$ to those of $x$ if their other bits agree. Otherwise the entry
is zero. The local table may have entries in any semiring, with no commutativity assumed for
multiplication.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.3, p. 411 and proof of Theorem 20.25, p. 429, use locality
to restrict the predecessor indices. Here the corresponding full matrix is written explicitly. -/
def registerMatrix (g : Gate m R) : Matrix (Bits m) (Bits m) R := fun x z =>
  if (split g z).2 = (split g x).2 then g.table (split g x).1 (split g z).1 else 0

private theorem local_sum (g : Gate m R) (ψ : (Bits m) → R) (x : Bits m) :
    (registerMatrix g *ᵥ ψ) x =
      ∑ i, g.table (split g x).1 i * ψ ((split g).symm (i,(split g x).2)) := by
  let e := split g
  rw [mulVec_apply_eq_sum]
  calc _ = ∑ p : Fin (2 ^ g.width) × (Bits g.rest),
            if p.2 = (e x).2 then g.table (e x).1 p.1 * ψ (e.symm p) else 0 := by
             apply Fintype.sum_equiv e
             intro z
             simp only [registerMatrix, e, Equiv.symm_apply_apply, ite_mul, zero_mul]
       _ = _ := by rw [Fintype.sum_prod_type]; simp [e]

-- The cursor is a decreasing counter. Each child returns before the next recursive call, so
-- the sibling contributions are not retained. The second accumulator component instruments
-- the maximum number of simultaneously suspended parent frames, not the number of visits.
/-- **Serial scan for local predecessor contributions.**
Starting with a scalar subtotal and a peak frame count, process $j\le d$ local indices in
reverse order. Each child returns its coefficient and its measured depth; the scan adds one
suspended frame while that child runs. A zero cursor leaves both accumulators unchanged. Weights
and subtotals lie in a semiring; this routine does not allocate a list of all child results.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, proof of Theorem 20.25, p. 429, reuses the space for predecessor
calls. The decreasing cursor and peak instrumentation implement that serial convention here. -/
def scan {d : ℕ} (w : Fin d → R) (child : Fin d → R × ℕ) :
    (j : ℕ) → j ≤ d → R × ℕ → R × ℕ
  | 0, _, acc => acc
  | j+1, hj, acc =>
    let i : Fin d := ⟨j, hj⟩
    let v := child i
    scan w child j (by omega) (acc.1 + w i * v.1, max acc.2 (v.2 + 1))

private theorem scan_spec {d : ℕ} (w : Fin d → R) (child : Fin d → R × ℕ) (b : ℕ)
    (hc : ∀ i, (child i).2 = b) (j : ℕ) (hj : j ≤ d) (acc : R × ℕ) :
    scan w child j hj acc = (acc.1 + ∑ i : Fin j, w (i.castLE hj) * (child (i.castLE hj)).1,
      if j = 0 then acc.2 else max acc.2 (b+1)) := by
  induction j generalizing acc with
  | zero => simp [scan]
  | succ j ih =>
    rw [scan, ih, Fin.sum_univ_castSucc]
    simp only [hc, Nat.succ_ne_zero, ↓reduceIte]
    congr 1
    · ac_rfl
    · split <;> simp

/-- **One-amplitude evaluator with a serial predecessor scan.**
For an $m$-bit input amplitude function over a semiring, evaluate a requested output coefficient
of a list of local gates stored last gate first. A nonempty call scans the assignments on the
last gate's selected wires and recursively requests one predecessor at a time with the other
bits fixed. The result pairs the scalar with the peak number of suspended gate frames. The
initial function and gate tables are read-only and not charged as frames. The empty circuit
reads the initial coefficient directly.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, Theorem 20.25 proof, p. 429, describes a recursive coefficient
procedure with up to eight calls and storage reused across siblings. Here the exact scalar
evaluator uses a cursor and a running sum and instruments its logical frame usage. -/
def evaluate (ψ : (Bits m) → R) : List (Gate m R) → (Bits m) → R × ℕ
  | [], x => (ψ x, 0)
  | g :: gs, x =>
    scan (g.table (split g x).1) (fun i => evaluate ψ gs ((split g).symm (i,(split g x).2)))
      (2 ^ g.width) le_rfl (0,0)

/-- **Exact coefficient and peak depth of the eight-branch simulation.**
For any list of gates acting on at most three of $m$ wires, the serial evaluator yields the
same scalar at $x$ as full matrix-vector multiplication, applied from the tail of the list to
the head. Each call has at most eight predecessor requests. The peak number of suspended
frames is exactly the number of gates, not the number of leaves in the recursion tree. This
is an exact-arithmetic statement over a semiring, not a claim that arbitrary complex numbers
can be stored in a fixed number of bits.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, proof of Theorem 20.25, p. 429. The book gives the eight-call
recursion and additive space recurrence. This is their coefficient-evaluation step rather than
an encoding, rounding analysis, or a proof of the full complexity-class inclusion. -/
theorem evaluate_spec (ψ : (Bits m) → R) (gs : List (Gate m R)) (x : Bits m) :
    evaluate ψ gs x = (gs.foldr (fun g v => registerMatrix g *ᵥ v) ψ x, gs.length) ∧
    ∀ g ∈ gs, 2 ^ g.width ≤ 8 := by
  have eq (ls : List (Gate m R)) (z : Bits m) :
      evaluate ψ ls z = (ls.foldr (fun g v => registerMatrix g *ᵥ v) ψ z, ls.length) := by
    induction ls generalizing z with
    | nil => rfl
    | cons g ls ih =>
      simp only [evaluate, List.foldr_cons, List.length_cons, local_sum]
      let ch (i : Fin (2 ^ g.width)) := evaluate ψ ls ((split g).symm (i,(split g z).2))
      have hh (i) : (ch i).2 = ls.length := congrArg Prod.snd (ih _)
      have hs := scan_spec (g.table (split g z).1) ch ls.length hh (2 ^ g.width) le_rfl (0,0)
      simpa [ch, ih] using hs
  refine ⟨eq gs x, fun g _ => ?_⟩
  exact Nat.pow_le_pow_right (by decide : 0 < 2) g.small

/-- **Bit budget for suspended coefficient frames.**
Suppose the scalar accumulator ranges over a finite alphabet with at most $2^\ell$ values.
At a fixed depth $t$, a stack of saved output addresses ($m$ bits each), local scan cursors
(including zero and eight), and scalar subtotals has at most $2^{(m+4+\ell)t}$ possible values.
Thus these data fit in $(m+4+\ell)t$ bits. The circuit is read-only; gate indices at each depth
are supplied by depth, not saved copies of the tables. This bound excludes transient arithmetic,
the peak instrumentation, and any cost of implementing a chosen scalar precision.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, Theorem 20.25 proof, p. 429, gives an additive per-level storage
estimate for the recurrent computation of a coefficient. Here the address and nine possible
cursor positions are charged explicitly, assuming a finite accumulator alphabet. -/
theorem frame_card_bound (m t ℓ : ℕ) (A : Type*) [Fintype A] (hA : Fintype.card A ≤ 2 ^ ℓ) :
    Fintype.card (Fin t → ((Fin m → Bool) × Fin 9 × A)) ≤ 2 ^ ((m + 4 + ℓ) * t) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [pow_mul, pow_add, pow_add, mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) hA)) _

end LocalCoefficient

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Expander families in two-sorted bounded arithmetic

We use semantic consequence, as in `WantedExt.Logic.BoundedArithmeticWanted`, but need two
sorts here. In particular, the sizes, vertex sets, rotation tables and counting witnesses
below live **inside** each model. Counting external finite sets would not work at nonstandard
sizes. The defining formula and degree constants, in contrast, are chosen once for all models.

The specification is the ATLAS page *Edge expanders exist provably in VNC¹* (Theorem and its
two refinements). For the language, basic axioms and bounded quantifiers see the ATLAS page
*The two-sorted theories V⁰ and VNC¹* (Language and formulas; V⁰). We use the tree recursion
of the expander page rather than the monotone formula presentation.
-/

@[expose] public section

namespace Cslib.Logic.VNC1

/-- An interpretation with separate number and string sorts. The arithmetic and string
axioms, including the existence of strings, are imposed by `IsModel`. -/
structure World where
  Num : Type
  Str : Type
  [arith : CommSemiring Num]
  [order : LinearOrder Num]
  len : Str → Num
  bit : Str → Num → Prop

attribute [local instance] World.arith World.order

/-- Number terms with `n` free number variables and `s` free string variables. -/
inductive Term (n s : ℕ) where
  | var : Fin n → Term n s
  | len : Fin s → Term n s
  | zero | one
  | add : Term n s → Term n s → Term n s
  | mul : Term n s → Term n s → Term n s

/-- The bounded number fragment. Negation and conjunction suffice for Boolean operations.
A binder adds variable zero only in its body, not in the bound. -/
inductive Matrix (s : ℕ) : ℕ → Type where
  | le {n} : Term n s → Term n s → Matrix s n
  | eqStr {n} : Fin s → Fin s → Matrix s n
  | bit {n} : Fin s → Term n s → Matrix s n
  | neg {n} : Matrix s n → Matrix s n
  | conj {n} : Matrix s n → Matrix s n → Matrix s n
  | all {n} : Term n s → Matrix s (n + 1) → Matrix s n

/-- A $\Sigma^B_1$ formula: a block of bounded existential string quantifiers and a
$\Sigma^B_0$ matrix. -/
inductive SigmaOne (n : ℕ) : ℕ → Type where
  | base {s} : Matrix s n → SigmaOne n s
  | ex {s} : Term n s → SigmaOne n (s + 1) → SigmaOne n s

variable (M : World)

/-- Term evaluation with number assignment `x` and string assignment `X`. -/
def Term.eval (M : World) {n s : ℕ} (x : Fin n → M.Num) (X : Fin s → M.Str) : Term n s → M.Num
  | .var i => x i
  | .len i => M.len (X i)
  | .zero => 0
  | .one => 1
  | .add u v => u.eval M x X + v.eval M x X
  | .mul u v => u.eval M x X * v.eval M x X

/-- Satisfaction of a bounded number formula; equality of numbers is expressible by two
inequalities. -/
def Matrix.Holds (M : World) {n s : ℕ} (x : Fin n → M.Num) (X : Fin s → M.Str) :
    Matrix s n → Prop
  | .le u v => u.eval M x X ≤ v.eval M x X
  | .eqStr i j => X i = X j
  | .bit i u => M.bit (X i) (u.eval M x X)
  | .neg φ => ¬ φ.Holds M x X
  | .conj φ ψ => φ.Holds M x X ∧ ψ.Holds M x X
  | .all u φ => ∀ i ≤ u.eval M x X, φ.Holds M (Fin.cons i x) X

/-- Satisfaction with existential witnesses drawn from the model's string sort. -/
def SigmaOne.Holds (M : World) {n s : ℕ} (x : Fin n → M.Num) (X : Fin s → M.Str) :
    SigmaOne n s → Prop
  | .base φ => φ.Holds M x X
  | .ex u φ => ∃ Y, M.len Y ≤ u.eval M x X ∧ φ.Holds M x (Fin.cons Y X)

/-- Comprehension with arbitrary parameters of both sorts. The new string is not a free
variable of the matrix. -/
def Comprehension : Prop :=
  ∀ (k l : ℕ) (φ : Matrix l (k + 1)) (x : Fin k → M.Num) (X : Fin l → M.Str) (y : M.Num),
    ∃ Y, M.len Y ≤ y ∧ ∀ i < y, M.bit Y i ↔ φ.Holds M (Fin.cons i x) X

/-- Balanced binary tree recursion. The four strings give the gate outputs on `00`, `01`,
`10`, `11` at each node. Comprehension makes these tables and the leaf string available for
any bounded gate and leaf formulas; conversely, table lookup itself is bounded. -/
def TreeRecursion : Prop :=
  ∀ (a : M.Num) (I G₀₀ G₀₁ G₁₀ G₁₁ : M.Str), ∃ Z, M.len Z ≤ 2 * a ∧ ∀ i < a,
    (M.bit Z (a + i) ↔ M.bit I i) ∧
      let p := M.bit Z (2 * i + 1)
      let q := M.bit Z (2 * i + 2)
      M.bit Z i ↔ (¬p ∧ ¬q ∧ M.bit G₀₀ i) ∨ (¬p ∧ q ∧ M.bit G₀₁ i) ∨
        (p ∧ ¬q ∧ M.bit G₁₀ i) ∨ (p ∧ q ∧ M.bit G₁₁ i)

/-- A model of $VNC^1$: the numbers form a discretely ordered nonnegative semiring with
differences for comparable numbers (arithmetic without induction), and strings obey the
length and extensionality axioms, bounded comprehension and tree recursion. -/
def IsModel : Prop :=
  IsStrictOrderedRing M.Num ∧
  (∀ x y : M.Num, x ≤ y ↔ ∃ z, x + z = y) ∧
  (∀ x y : M.Num, x < y ↔ x + 1 ≤ y) ∧
  (∀ X i, M.bit X i → i < M.len X) ∧
  (∀ X i, i + 1 = M.len X → M.bit X i) ∧
  (∀ X Y, M.len X = M.len Y → (∀ i ≤ M.len X, M.bit X i ↔ M.bit Y i) → X = Y) ∧
  Comprehension M ∧ TreeRecursion M

/-- A string records the prefix counts of `P` below `b` in a square table of side `b+1`.
Row `i` marks a unique total for the first `i` positions, starting at zero and ending at `k`.
Only predicates given by arithmetic and bit tests are used below. -/
def Counts (b : M.Num) (P : M.Num → Prop) (k : M.Num) : Prop :=
  k ≤ b ∧ ∃ T, M.len T ≤ (b + 1) * (b + 1) ∧
    let entry := fun i j => M.bit T (i * (b + 1) + j)
    entry 0 0 ∧ entry b k ∧
    (∀ i ≤ b, ∃ j ≤ b, entry i j ∧ ∀ h ≤ b, entry i h → h = j) ∧
    ∀ i < b, ∀ j ≤ b, entry i j →
      (P i → j + 1 ≤ b ∧ entry (i + 1) (j + 1)) ∧ (¬P i → entry (i + 1) j)

/-- The ports of vertex `v` are the block of `D` positions starting at `v * D`. -/
def AtVertex (D v x : M.Num) : Prop := v * D ≤ x ∧ x < (v + 1) * D

/-- The graph of a partial function on ports below `b`. -/
def SingleValued (b : M.Num) (r : M.Num → M.Num → Prop) : Prop :=
  ∀ x < b, ∀ y < b, ∀ z < b, r x y → r x z → y = z

/-- A regular multigraph on `v` vertices, coded by a symmetric permutation table of the
`v * D` ports. A loop uses one fixed port. The cut counts ports on the chosen side whose
partners are outside, so parallel edges contribute separately. For every nontrivial cut,
`den` times its size is at least `D` times the smaller side. -/
def EdgeExpander (D den v : M.Num) (R : M.Str) : Prop :=
  let b := v * D
  let r := fun x y => M.bit R (x * b + y)
  M.len R ≤ b * b ∧ SingleValued M b r ∧
  (∀ x < b, ∃ y < b, r x y) ∧
  (∀ x < b, ∀ y < b, r x y → r y x ∧
    ∀ u < v, AtVertex M D u x → AtVertex M D u y → x = y) ∧
  ∀ U, M.len U ≤ v →
    let inside := fun x => ∃ u < v, AtVertex M D u x ∧ M.bit U u
    ∃ k l c, Counts M v (M.bit U) k ∧ Counts M v (fun u => ¬ M.bit U u) l ∧
      Counts M b (fun x => inside x ∧ ∃ y < b, r x y ∧ ¬ inside y) c ∧
      (0 < k → 0 < l → D * min k l ≤ den * c)

/-- Expansion from one side of a bipartite graph. Count each opposite vertex just once,
regardless of how many of its ports are reached. The rational threshold is `p / q`. -/
def ExpandsSide (A p q m : M.Num) (r : M.Num → M.Num → Prop) : Prop :=
  ∀ U, M.len U ≤ m →
    let reached := fun w => ∃ u < m, M.bit U u ∧ ∃ x < m * A, AtVertex M A u x ∧
      ∃ y < m * A, AtVertex M A w y ∧ r x y
    ∃ k l, Counts M m (M.bit U) k ∧ Counts M m reached l ∧
      ∀ t ≤ m, p * t ≤ q * k → q * t ≤ q * l + p * t

/-- A partial matching of the two sets of `m * A` ports encodes the rotation in both
 directions, with unused ports allowed. Both sides expand at threshold `p / q`. -/
def VertexExpander (A p q m : M.Num) (R : M.Str) : Prop :=
  let b := m * A
  let r := fun x y => M.bit R (x * b + y)
  M.len R ≤ b * b ∧ SingleValued M b r ∧ SingleValued M b (flip r) ∧
    ExpandsSide M A p q m r ∧ ExpandsSide M A p q m (flip r)

/-- A single $\Sigma^B_1$ formula defines the output pair (size and rotation string).
Every model must satisfy totality, uniqueness among *all* solutions of the formula, a
polynomial bound in the input, and the specification `P` on that output. -/
def HasFamily (P : ∀ W : World, W.Num → W.Num → W.Str → Prop) : Prop :=
  ∃ (bound : Term 1 0) (φ : SigmaOne 2 1), ∀ W : World, IsModel W → ∀ a : W.Num,
    let B := bound.eval W (fun _ => a) Fin.elim0
    let graph := fun v R => φ.Holds W (Fin.cons a (fun _ : Fin 1 => v)) (fun _ => R)
    ∃ v R, graph v R ∧ v ≤ B ∧ W.len R ≤ B ∧ P W a v R ∧
      ∀ w S, graph w S → w = v ∧ S = R

/-- **Expanders provably exist in $VNC^1$.** With provability read as truth in every model,
there is a $\Sigma^B_1$-definable family giving, on each input $a$, a $2d$-regular undirected
multigraph on at least $a$ vertices, for a fixed positive $d$, of edge expansion at least
$1/1296$. A second family has exactly $a$ vertices, degree $4\cdot 2^\ell$ for fixed $\ell$
and expansion at least $1/2592$. Loops count once; expansion compares the crossing edges
with the degree times the smaller side of every nonempty proper cut.

For each rational $0<p/q<1$ a third such family gives bipartite rotation maps on two sides of
size $m$ for every input $m$, with fixed positive degree bound $A$. For $t\le m$, any set
on either side of size at least $(p/q)t$ has at least $(1-p/q)t$ neighbours.

Source: ATLAS, *Edge expanders exist provably in VNC¹* (Theorem and the two refinements),
crediting [S. Buss, V. Kabanets, A. Kolokolova and M. Koucký, *Expander construction in VNC¹*
(Theorems 31–33)][buss2020expanders] (not read; unverified). -/
public theorem_wanted exists_expander_families :
    (∃ d : ℕ, 0 < d ∧ HasFamily fun W a v R =>
      a ≤ v ∧ EdgeExpander W (2 * d : ℕ) 1296 v R) ∧
    (∃ l : ℕ, HasFamily fun W a v R =>
      v = a ∧ EdgeExpander W (4 * 2 ^ l : ℕ) 2592 v R) ∧
    ∀ p q : ℕ, 0 < p → p < q → ∃ A : ℕ, 0 < A ∧ HasFamily fun W m v R =>
      v = m ∧ VertexExpander W A p q v R

end Cslib.Logic.VNC1

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Krajíček's proof system R(CP)

R(CP) combines resolution with cutting planes: its lines are disjunctions of integer linear
inequalities, the cutting-planes rules act on one disjunct of a line, an integer cut introduces a
pair of complementary inequalities, and resolution removes a contradictory pair of disjuncts
(`Contradictory`). A refutation derives the empty disjunction; tree-like R(CP) restricts proofs to
trees.

## Main definitions

* `Line`: lines, disjunctions of integer linear inequalities.
* `Contradictory`: the pairs of disjuncts that resolution removes.
* `Step`: one application of a rule of R(CP), from earlier lines.
* `IsProof` and `IsRefutation`: R(CP) proofs and refutations.
* `TreeProof` and `TreeRefutation`: tree-like R(CP) proofs and refutations.

## Conventions

* An inequality $a \cdot x \ge b$ is the pair `(a, b)`, and $a \cdot x \le b - 1$ is `(-a, 1 - b)`.
* A line is the finite set of its disjuncts; weakening passes to any line containing it.
* Proofs and refutations are from a finite set `F` of initial lines, with no other axioms.
* Resolution removes $a \cdot x \ge b$ and $(-a) \cdot x \ge b'$ when $b + b' \ge 1$.

## Implementation notes

A proof is a list of lines, and a tree-like proof is a derivation tree.

Related: `MathlibExt.Logic.StabbingPlanesProofSystemWanted.rootIneqs`,
`Cslib.Logic.LegacyPL.ResK.Step`, `MathlibExt.Logic.DadushTiwariSerializationWanted.cgCut`,
`MathlibExt.Geometry.IntegerProgramming.chvatalGomory_valid`.

## References

* J. Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes proof
  system*, Journal of Symbolic Logic 63 (1998), 1582–1596 (the repository page gives no public URL
  and no locator) (not read; unverified)
* [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi and R. Robere,
  *Stabbing planes*][beame2017stabbing] (the repository page gives no locator) (not read;
  unverified)
-/

public section

namespace MathlibExt.Logic.RCP

/-- **Lines of R(CP).** A line is a disjunction $\bigvee_i (a_i \cdot x \ge b_i)$ of integer
linear inequalities in $n$ variables, given by the finite set of its disjuncts $(a_i, b_i)$.

Source: J. Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes
proof system*, Journal of Symbolic Logic 63 (1998), 1582–1596 (the repository page gives no public
URL and no locator) (not read; unverified); [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova,
D. Pankratov, T. Pitassi and R. Robere, *Stabbing planes*][beame2017stabbing] (the repository page
gives no locator) (not read; unverified). -/
abbrev Line (n : ℕ) := Finset ((Fin n → ℤ) × ℤ)

variable {n : ℕ}

/-- **Contradictory pairs of inequalities.** With $x$ the vector of variables, the inequalities
$a \cdot x \ge b$ and $a' \cdot x \ge b'$ form a contradictory pair if $a' = -a$ and
$b + b' \ge 1$, so that their sum is the false inequality $0 \ge b + b'$.

Source: J. Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes
proof system*, Journal of Symbolic Logic 63 (1998), 1582–1596 (the repository page gives no public
URL and no locator) (not read; unverified); [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova,
D. Pankratov, T. Pitassi and R. Robere, *Stabbing planes*][beame2017stabbing] (the repository page
gives no locator) (not read; unverified). -/
def Contradictory (d₁ d₂ : (Fin n → ℤ) × ℤ) : Prop :=
  d₂.1 = -d₁.1 ∧ 1 ≤ d₁.2 + d₂.2

/-- **The rules of R(CP).** Given a finite set $F$ of initial lines and the earlier lines of a
proof, with $x$ the vector of variables, a line follows by one rule if it is an initial line, or if
it is obtained from earlier lines by weakening, which adds disjuncts; by addition
$a \cdot x \ge b$, $a' \cdot x \ge b'$ to $(a + a') \cdot x \ge b + b'$, positive scaling
$a \cdot x \ge b$ to $(c a) \cdot x \ge c b$ for an integer $c \ge 1$, or Chvátal–Gomory rounding
$a \cdot x \ge b$ to $\frac{a}{c} \cdot x \ge \lceil b / c \rceil$ for an integer $c \ge 1$
dividing all coefficients of $a$, each applied to one disjunct with a common side disjunction
$\Gamma$; by the integer cut, which derives $(a \cdot x \ge b) \vee (a \cdot x \le b - 1)$ from no
premises; or by resolution, which from $\Gamma \vee d_1$ and $\Delta \vee d_2$ for a
contradictory pair $d_1$, $d_2$ derives $\Gamma \vee \Delta$.

Source: J. Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes
proof system*, Journal of Symbolic Logic 63 (1998), 1582–1596 (the repository page gives no public
URL and no locator) (not read; unverified); [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova,
D. Pankratov, T. Pitassi and R. Robere, *Stabbing planes*][beame2017stabbing] (the repository page
gives no locator) (not read; unverified). -/
inductive Step (F : Finset (Line n)) (earlier : List (Line n)) : Line n → Prop
  /-- An initial line. -/
  | initial {L : Line n} : L ∈ F → Step F earlier L
  /-- Weakening adds disjuncts. -/
  | weaken {Γ Γ' : Line n} : Γ ∈ earlier → Γ ⊆ Γ' → Step F earlier Γ'
  /-- Addition of two disjuncts with a common side disjunction. -/
  | add {Γ : Line n} {a a' : Fin n → ℤ} {b b' : ℤ} :
      insert (a, b) Γ ∈ earlier → insert (a', b') Γ ∈ earlier →
      Step F earlier (insert (a + a', b + b') Γ)
  /-- Positive scaling of one disjunct. -/
  | scale {Γ : Line n} {a : Fin n → ℤ} {b c : ℤ} :
      0 < c → insert (a, b) Γ ∈ earlier → Step F earlier (insert (c • a, c * b) Γ)
  /-- Chvátal–Gomory rounding of one disjunct. -/
  | round {Γ : Line n} {a : Fin n → ℤ} {b c : ℤ} :
      0 < c → (∀ i, c ∣ a i) → insert (a, b) Γ ∈ earlier →
      Step F earlier (insert (fun i => a i / c, ⌈(b : ℚ) / c⌉) Γ)
  /-- The integer cut $(a \cdot x \ge b) \vee (a \cdot x \le b - 1)$. -/
  | cut (a : Fin n → ℤ) (b : ℤ) : Step F earlier {(a, b), (-a, 1 - b)}
  /-- Resolution removes a contradictory pair of disjuncts. -/
  | resolve {Γ Δ : Line n} {d₁ d₂ : (Fin n → ℤ) × ℤ} :
      Contradictory d₁ d₂ → insert d₁ Γ ∈ earlier → insert d₂ Δ ∈ earlier →
      Step F earlier (Γ ∪ Δ)

/-- **R(CP) proofs.** A list of lines is an R(CP) proof from a finite set $F$ of initial lines if
each of its lines follows by one rule of R(CP) from $F$ and the lines before it.

Source: J. Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes
proof system*, Journal of Symbolic Logic 63 (1998), 1582–1596 (the repository page gives no public
URL and no locator) (not read; unverified); [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova,
D. Pankratov, T. Pitassi and R. Robere, *Stabbing planes*][beame2017stabbing] (the repository page
gives no locator) (not read; unverified). -/
inductive IsProof (F : Finset (Line n)) : List (Line n) → Prop
  /-- The empty proof. -/
  | nil : IsProof F []
  /-- Append a line that follows from the earlier lines. -/
  | snoc {earlier : List (Line n)} {L : Line n} :
      IsProof F earlier → Step F earlier L → IsProof F (earlier ++ [L])

/-- **R(CP) refutations.** An R(CP) refutation of a finite set $F$ of lines is an R(CP) proof from
$F$ whose last line is the empty disjunction.

Source: J. Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes
proof system*, Journal of Symbolic Logic 63 (1998), 1582–1596 (the repository page gives no public
URL and no locator) (not read; unverified); [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova,
D. Pankratov, T. Pitassi and R. Robere, *Stabbing planes*][beame2017stabbing] (the repository page
gives no locator) (not read; unverified). -/
def IsRefutation (F : Finset (Line n)) (π : List (Line n)) : Prop :=
  IsProof F π ∧ π.getLast? = some ∅

/-- **Tree-like R(CP) proofs.** A tree-like R(CP) proof of a line from a finite set $F$ of initial
lines is a derivation tree: a leaf is an initial line or an integer cut, and an inner node applies
weakening, addition, positive scaling, Chvátal–Gomory rounding or resolution to the conclusions of
its subtrees, so that each derived line is a premise of at most one rule application.

Source: J. Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes
proof system*, Journal of Symbolic Logic 63 (1998), 1582–1596 (the repository page gives no public
URL and no locator) (not read; unverified); [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova,
D. Pankratov, T. Pitassi and R. Robere, *Stabbing planes*][beame2017stabbing] (the repository page
gives no locator) (not read; unverified). -/
inductive TreeProof (F : Finset (Line n)) : Line n → Type
  /-- An initial line. -/
  | initial {L : Line n} : L ∈ F → TreeProof F L
  /-- Weakening adds disjuncts. -/
  | weaken {Γ Γ' : Line n} : TreeProof F Γ → Γ ⊆ Γ' → TreeProof F Γ'
  /-- Addition of two disjuncts with a common side disjunction. -/
  | add {Γ : Line n} {a a' : Fin n → ℤ} {b b' : ℤ} :
      TreeProof F (insert (a, b) Γ) → TreeProof F (insert (a', b') Γ) →
      TreeProof F (insert (a + a', b + b') Γ)
  /-- Positive scaling of one disjunct. -/
  | scale {Γ : Line n} {a : Fin n → ℤ} {b c : ℤ} :
      0 < c → TreeProof F (insert (a, b) Γ) → TreeProof F (insert (c • a, c * b) Γ)
  /-- Chvátal–Gomory rounding of one disjunct. -/
  | round {Γ : Line n} {a : Fin n → ℤ} {b c : ℤ} :
      0 < c → (∀ i, c ∣ a i) → TreeProof F (insert (a, b) Γ) →
      TreeProof F (insert (fun i => a i / c, ⌈(b : ℚ) / c⌉) Γ)
  /-- The integer cut $(a \cdot x \ge b) \vee (a \cdot x \le b - 1)$. -/
  | cut (a : Fin n → ℤ) (b : ℤ) : TreeProof F {(a, b), (-a, 1 - b)}
  /-- Resolution removes a contradictory pair of disjuncts. -/
  | resolve {Γ Δ : Line n} {d₁ d₂ : (Fin n → ℤ) × ℤ} :
      Contradictory d₁ d₂ → TreeProof F (insert d₁ Γ) → TreeProof F (insert d₂ Δ) →
      TreeProof F (Γ ∪ Δ)

/-- **Tree-like R(CP) refutations.** A tree-like R(CP) refutation of a finite set $F$ of lines is a
tree-like R(CP) proof of the empty disjunction from $F$.

Source: J. Krajíček, *Discretely ordered modules as a first-order extension of the cutting planes
proof system*, Journal of Symbolic Logic 63 (1998), 1582–1596 (the repository page gives no public
URL and no locator) (not read; unverified); [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova,
D. Pankratov, T. Pitassi and R. Robere, *Stabbing planes*][beame2017stabbing] (the repository page
gives no locator) (not read; unverified). -/
abbrev TreeRefutation (F : Finset (Line n)) : Type := TreeProof F ∅

end MathlibExt.Logic.RCP

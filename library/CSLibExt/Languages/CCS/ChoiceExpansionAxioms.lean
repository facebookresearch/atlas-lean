/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.CCS.Parallel
public import Mathlib.Basic.Finite.Defs

/-!
# Equations for finite CCS

An open equation is a pair of process expressions in variables numbered by natural numbers.
We represent it as a function of the substitution for those variables. Its values are pairs of
syntax trees, not assertions of equality or bisimilarity.
-/

@[expose] public section

namespace CSLibExt.CCS.FiniteProcess

open Cslib.CCS (Label)

/-- **Indices for the choice and expansion schemas.** Over a finite nonempty set of names,
there are four choice schemas and one expansion schema for each pair of finite lists of CCS
labels, including empty lists and lists with repetitions.

Source: [L. Aceto, V. Castiglioni, A. Ingólfsdóttir, B. Luttik and M. R. Pedersen,
*On the Axiomatisability of Parallel Composition*
(§2.3, Table 3 and §7, Table 12)][aceto2022axiomatisability]. -/
inductive ChoiceExpansionSchema (Name : Type*) [Finite Name] [Nonempty Name] where
  | unit
  | comm
  | assoc
  | idem
  | expansion (left right : List (Label Name))

variable {Name : Type*} [Finite Name] [Nonempty Name]

open scoped Classical in
/-- **Choice and parallel expansion axioms for finite CCS.** For a finite nonempty set of
names, each schema gives the following two sides under any substitution of finite CCS processes
for the variables. The four choice equations are $x+0=x$, $x+y=y+x$, $(x+y)+z=x+(y+z)$ and
$x+x=x$ (A0–A3), with variables numbered $0,1,2$.

In ELC3 the lists of labels $\mu_i$ and $\nu_j$ prefix the variables $x_i$ and $y_j$
(numbers $2i$ and $2j+1$, starting at index zero). Write $u$ and $v$ for the respective sums.
The left side is $u \mid v$. The right side is the choice of three sums, grouped to the right:
$\mu_i.(x_i \mid v)$ over the first list, $\nu_j.(u \mid y_j)$ over the second, and
$\tau.(x_i \mid y_j)$ over complementary pairs in lexicographic order. Only an input and
output on the same name, in either order, are complementary. Each sum associates to the right,
with no trailing zero on a singleton and with zero for the empty sum.

Source: [L. Aceto, V. Castiglioni, A. Ingólfsdóttir, B. Luttik and M. R. Pedersen,
*On the Axiomatisability of Parallel Composition*
(§§2.1, 2.3, 7, Tables 3 and 12)][aceto2022axiomatisability]. -/
noncomputable def ChoiceExpansionSchema.equation (schema : ChoiceExpansionSchema Name)
    (σ : ℕ → FiniteProcess (Label Name)) :
    FiniteProcess (Label Name) × FiniteProcess (Label Name) :=
  match schema with
  | .unit => (.choice (σ 0) .nil, σ 0)
  | .comm => (.choice (σ 0) (σ 1), .choice (σ 1) (σ 0))
  | .assoc => (.choice (.choice (σ 0) (σ 1)) (σ 2), .choice (σ 0) (.choice (σ 1) (σ 2)))
  | .idem => (.choice (σ 0) (σ 0), σ 0)
  | .expansion left right =>
    let sum (ps : List (FiniteProcess (Label Name))) :=
      -- An empty suffix contributes no choice node to the last summand.
      (ps.foldr (fun p rest => some (rest.elim p (.choice p))) none).getD .nil
    let xs := left.mapIdx fun i μ => (μ, σ (2 * i))
    let ys := right.mapIdx fun j ν => (ν, σ (2 * j + 1))
    let u := sum (xs.map fun x => .prefix x.1 x.2)
    let v := sum (ys.map fun y => .prefix y.1 y.2)
    let first := sum (xs.map fun x => .prefix x.1 (.parallel x.2 v))
    let second := sum (ys.map fun y => .prefix y.1 (.parallel u y.2))
    let sync := sum (xs.flatMap fun x => ys.filterMap fun y =>
      if x.1.Complementary y.1 then some (.prefix .tau (.parallel x.2 y.2)) else none)
    (.parallel u v, .choice first (.choice second sync))

end CSLibExt.CCS.FiniteProcess

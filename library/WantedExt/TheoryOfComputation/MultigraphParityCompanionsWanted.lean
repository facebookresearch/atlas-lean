/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.WLIdentification

@[expose] public section

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.MultigraphParityCompanionsWanted

/-- **The two parity companions of a multigraph.** Let $M$ have $n$ vertices and $m$ edges,
each edge having its own identity and an unordered pair of endpoints. The assumption
$n \ge 1$ supplies a first vertex $v_1$. Write $E(v)$ for the set of edges incident to $v$.

Each companion has two nodes $e^0,e^1$ of color $e$ for each edge $e$, and one node $v^S$
of color $v$ for each allowed subset $S \subseteq E(v)$. The first companion allows exactly
the even-sized subsets at every vertex. The second uses the same rule except at $v_1$,
where it allows exactly the odd-sized subsets. All edge and vertex colors are distinct.
The only adjacencies are between $v^S$ and $e^b$ with $e \in E(v)$: the bit $b$ is $1$
when $e \in S$ and $0$ otherwise. Two equally long tuples, one from each companion, give
a local isomorphism exactly when their equality and adjacency patterns agree and
corresponding nodes have the same color.

Source: M. Grohe and M. Otto, *Pebble Games and Linear Equations*, Journal of Symbolic
Logic 80(3) (2015), 797–844; arXiv:1204.1990v3, §5.2, pp. 37–38, footnote 5. -/
def_wanted parityCompanions (n m : ℕ) [_hn : NeZero n]
    (ends : Fin m → Sym2 (Fin n)) :
    let V := Fin n
    let E := Fin m
    let Node (t : Bool) := (E × Bool) ⊕
      {p : V × Finset E //
        (∀ e ∈ p.2, p.1 ∈ ends e) ∧
        p.2.card % 2 = (if t = true ∧ p.1 = 0 then 1 else 0)}
    let nodeColor (t : Bool) : Node t → E ⊕ V := fun x =>
      match x with
      | .inl q => .inl q.1
      | .inr p => .inr p.val.1
    let joins (q : E × Bool) (p : V × Finset E) : Prop :=
      p.1 ∈ ends q.1 ∧ (q.2 = true ↔ q.1 ∈ p.2)
    let nodeAdj (t : Bool) (x y : Node t) : Prop :=
      match x, y with
      | .inl q, .inr p => joins q p.val
      | .inr p, .inl q => joins q p.val
      | _, _ => False
    {d : (Σ G : Bool → CSLibExt.Computability.WLIdentification.Graph,
        ((t : Bool) → Fin (G t).order ≃ Node t) ×
        ((t : Bool) → Fin (G t).order → E ⊕ V) ×
        ((k : ℕ) → (Fin k → Fin (G false).order) →
          (Fin k → Fin (G true).order) → Prop)) //
      let G := d.1
      let label := d.2.1
      let color := d.2.2.1
      let localIso := d.2.2.2
      (∀ (t : Bool) (x : Fin (G t).order),
        color t x = nodeColor t (label t x)) ∧
      (∀ (t : Bool) (x y : Fin (G t).order),
        (G t).graph.Adj x y ↔ nodeAdj t (label t x) (label t y)) ∧
      ∀ (k : ℕ) (x : Fin k → Fin (G false).order) (y : Fin k → Fin (G true).order),
        localIso k x y ↔
          (∀ i j, x i = x j ↔ y i = y j) ∧
          (∀ i j, (G false).graph.Adj (x i) (x j) ↔ (G true).graph.Adj (y i) (y j)) ∧
          ∀ i, color false (x i) = color true (y i) }

end WantedExt.TheoryOfComputation.MultigraphParityCompanionsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination

/-!
# Local recomputation of reconciliation costs after a nearest-neighbour interchange

The duplication–transfer–loss reconciliation model of a rooted binary gene tree with a dated
species tree, its cost matrix, and how that matrix changes under a nearest-neighbour interchange
(NNI) of the gene tree.

## Main definitions

* `DatedSpeciesTree`: vertices with their children and dates decreasing from parent to child.
* `EventCosts`: the duplication, transfer and loss costs.
* `GeneTree`: rooted binary gene trees with named nodes, leaves sampled in species vertices.
* `GeneTree.IsReconciliation`, `GeneTree.reconciliationCost`: reconciliations and their costs
  (Definitions 1 and 2 of the source).
* `GeneTree.nni`: the nearest-neighbour interchange on the edge above a node.
* `GeneTree.costMatrix`, `GeneTree.optimalCost`: the cost matrix `c` and the optimal cost
  `C(G, S')` it gives (Definition 3 of the source).

## Main results

* `GeneTree.costMatrix_nni_of_not_ancestor` (Lemma 2 of the source): the cost matrix is unchanged
  at every node that is neither the lower end `v` of the interchanged edge nor an ancestor of `v`.
* `GeneTree.costMatrix_le_costMatrix_nni` (Theorem 1 of the source): if `v` lies strictly below
  the child `u₁` of `u` and the cost row of `u₁` does not decrease, neither does the cost row of
  `u`, nor the optimal cost.
* `GeneTree.not_isContemporary_and_isContemporary` (Lemma 1 of the source): when the transfer and
  loss costs have a positive sum, an optimal reconciliation has no two consecutive
  transfer–losses.

## References

* T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
  *Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
  Molecular Biology 8 (2013), article 12.
-/

public section

open scoped ENNReal NNReal

namespace Domains.Biology.Phylogenetics.ReconciliationCostNNI

/-- **Dated species tree with subdivision vertices.** A set $X$ of vertices; each vertex $x$ has a
list of children and a real date $\theta(x)$, and every child $y$ of $x$ has
$\theta(y) < \theta(x)$. A vertex with no child is a leaf (an extant species), a vertex with one
child an artificial subdivision vertex and a vertex with two children a speciation vertex. A vertex
may have more children; at such a vertex only duplications, transfers and transfer–losses of the
reconciliation model take place. Nothing requires the child lists to form a tree.

Source: introduced here, for the subdivision $S'$ of a dated binary species tree $S$ in
T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (section "Basic notations"), in which a vertex is inserted
on each branch of $S$ at every speciation date of $S$; it is a dated species tree of this kind
whose vertices have at most two children. -/
structure DatedSpeciesTree (X : Type*) where
  /-- The children of each vertex. -/
  children : X → List X
  /-- The date of each vertex. -/
  date : X → ℝ
  /-- Every child of a vertex has a strictly smaller date. -/
  date_lt : ∀ x, ∀ y ∈ children x, date y < date x

/-- **Costs of the duplication–transfer–loss events.** Non-negative real costs $\delta$ of a
duplication, $\tau$ of a transfer and $\lambda$ of a loss. A speciation costs $0$, a
speciation–loss $\lambda$ and a transfer–loss $\tau + \lambda$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 2). -/
structure EventCosts where
  /-- The cost $\delta$ of a duplication. -/
  dup : ℝ≥0
  /-- The cost $\tau$ of a transfer. -/
  transfer : ℝ≥0
  /-- The cost $\lambda$ of a loss. -/
  loss : ℝ≥0

/-- **Rooted binary gene tree with named nodes.** A leaf carries its name and the vertex of the
species tree in which its gene is sampled; an internal node carries its name and its two child
subtrees. Names need not be distinct.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (section "Basic notations", gene trees); the node names are
introduced here. -/
inductive GeneTree (V X : Type*) where
  /-- A leaf named `name`, sampled in the species vertex `species`. -/
  | leaf (name : V) (species : X)
  /-- An internal node named `name` with child subtrees `left` and `right`. -/
  | node (name : V) (left right : GeneTree V X)

/-- **Data of a gene node for its cost row.** The species vertex in which a gene leaf is sampled,
or the cost rows (functions from the species vertices to $[0, \infty]$) of the two children of an
internal gene node.

Source: derived here. -/
inductive NodeRows (X : Type*) where
  /-- A gene leaf sampled in the species vertex `species`. -/
  | leaf (species : X)
  /-- An internal gene node whose children have cost rows `left` and `right`. -/
  | node (left right : X → ℝ≥0∞)

namespace DatedSpeciesTree

variable {X : Type*} (S : DatedSpeciesTree X)

/-- **Contemporary vertices.** In a dated species tree with dates $\theta$, a vertex $y$ is a
contemporary of the vertex $x$ when $y \ne x$ and $\theta(y) = \theta(x)$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 1, events 4 and 7), which states it for the
subdivision $S'$ of a dated binary species tree. -/
def IsContemporary (x y : X) : Prop := y ≠ x ∧ S.date y = S.date x

open Classical in
/-- **Cost of the events other than a transfer–loss.** In a dated species tree with dates
$\theta$, for event costs $\delta, \tau, \lambda$, a gene node $u$, a function $f$ on the vertices
standing for the cost row of $u$, and a vertex $y$, the cost $c_{\overline{TL}}(u, y)$: the least
of, when $u$ is a leaf sampled in $s$, the cost $0$ of an extant leaf when $y = s$ has no child;
when $u$ is internal and its children have the cost rows $a$ and $b$, the cost
$\min(a(y_1) + b(y_2), a(y_2) + b(y_1))$ of a speciation when $y$ has the two children $y_1, y_2$,
the cost $a(y) + b(y) + \delta$ of a duplication and the cost
$\min(a(y) + \min_z b(z), \min_z a(z) + b(y)) + \tau$ of a transfer over the vertices $z \ne y$
with $\theta(z) = \theta(y)$; and in both cases the cost $f(y_1)$ of no event when $y$ has the
single child $y_1$ and the cost $\min(f(y_1), f(y_2)) + \lambda$ of a speciation–loss when $y$ has
the two children $y_1, y_2$. An event whose condition fails, and a minimum over no vertex, count as
$\infty$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 3, the cost $c_{\overline{TL}}$), which defines
it for the subdivision $S'$ of a dated binary species tree. -/
noncomputable def costNoTL (k : EventCosts) (d : NodeRows X) (f : X → ℝ≥0∞) (y : X) : ℝ≥0∞ :=
  min
    (match d with
      | .leaf s => if y = s ∧ S.children y = [] then 0 else ⊤
      | .node a b =>
        min
          (min
            (match S.children y with
              | [y₁, y₂] => min (a y₁ + b y₂) (a y₂ + b y₁)
              | _ => ⊤)
            (a y + b y + k.dup))
          (min (a y + ⨅ (z) (_ : S.IsContemporary y z), b z)
            ((⨅ (z) (_ : S.IsContemporary y z), a z) + b y) + k.transfer))
    (match S.children y with
      | [y₁] => f y₁
      | [y₁, y₂] => min (f y₁) (f y₂) + k.loss
      | _ => ⊤)

/-- **One step of the cost recursion.** In a dated species tree with dates $\theta$, for event costs
$\delta, \tau, \lambda$, a gene node $u$, a function $f$ on the vertices standing for the cost row
of $u$, and a vertex $x$: the least of the cost $c_{\overline{TL}}(u, x)$ of the events other than a
transfer–loss at $x$ (Definition 3 of the source, computed from $f$ at the children of $x$) and of
the cost $c_{TL}(u, x) = \min_y c_{\overline{TL}}(u, y) + \tau + \lambda$ of a transfer–loss, over
the vertices $y \ne x$ with $\theta(y) = \theta(x)$ ($\infty$ when there are none).

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 3, the costs $c_{TL}$ and $c$), which defines
them for the subdivision $S'$ of a dated binary species tree. -/
noncomputable def costStep (k : EventCosts) (d : NodeRows X) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  min ((⨅ (y) (_ : S.IsContemporary x y), S.costNoTL k d f y) +
    ((k.transfer + k.loss : ℝ≥0) : ℝ≥0∞)) (S.costNoTL k d f x)

private theorem wellFounded_date [Finite X] : WellFounded fun y x : X => S.date y < S.date x :=
  @Finite.wellFounded_of_trans_of_irrefl X _ _ ⟨fun _ _ _ => lt_trans⟩ ⟨fun _ => lt_irrefl _⟩

/-- **Cost row of a gene node.** For a dated species tree with finitely many vertices and dates
$\theta$, event costs $\delta, \tau, \lambda$, and a gene node $u$ given by the species vertex $s$
of a leaf or by the cost rows $a, b$ of the two children of an internal node, the row $c(u, \cdot)$
of the reconciliation cost matrix, defined by recursion on the dates: $c(u, x)$ is the least of
$c_{\overline{TL}}(u, x)$ and of $c_{TL}(u, x) = \min_y c_{\overline{TL}}(u, y) + \tau + \lambda$
over the vertices $y \ne x$ with $\theta(y) = \theta(x)$, where $c_{\overline{TL}}(u, y)$ is the
least of: for a leaf, $0$ when $y = s$ has no child; for an internal node, the speciation cost
$\min(a(y_1) + b(y_2), a(y_2) + b(y_1))$ when $y$ has the two children $y_1, y_2$, the duplication
cost $a(y) + b(y) + \delta$ and the transfer cost
$\min(a(y) + \min_z b(z), \min_z a(z) + b(y)) + \tau$ over the vertices $z \ne y$ with
$\theta(z) = \theta(y)$; and in both cases the no-event cost $c(u, y_1)$ when $y$ has the single
child $y_1$ and the speciation–loss cost $\min(c(u, y_1), c(u, y_2)) + \lambda$ when $y$ has the two
children $y_1, y_2$. An event whose condition fails, and a minimum over no vertex, count as
$\infty$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 3), which defines it for the subdivision $S'$
of a dated binary species tree. -/
noncomputable def costRow [Finite X] (k : EventCosts) (d : NodeRows X) : X → ℝ≥0∞ :=
  S.wellFounded_date.fix fun x rec =>
    S.costStep k d (fun y => if h : S.date y < S.date x then rec y h else 0) x

variable {S}

theorem costNoTL_congr {k : EventCosts} {d : NodeRows X} {f g : X → ℝ≥0∞} {y : X}
    (h : ∀ z ∈ S.children y, f z = g z) : S.costNoTL k d f y = S.costNoTL k d g y := by
  unfold costNoTL
  congr 1
  split <;> simp_all

theorem costStep_congr {k : EventCosts} {d : NodeRows X} {f g : X → ℝ≥0∞} {x : X}
    (h : ∀ z, S.date z < S.date x → f z = g z) : S.costStep k d f x = S.costStep k d g x := by
  unfold costStep
  have hx : S.costNoTL k d f x = S.costNoTL k d g x :=
    costNoTL_congr fun z hz => h z (S.date_lt x z hz)
  have hy : ∀ y, S.IsContemporary x y → S.costNoTL k d f y = S.costNoTL k d g y :=
    fun y hy => costNoTL_congr fun z hz => h z (hy.2 ▸ S.date_lt y z hz)
  rw [hx, iInf_congr fun y => iInf_congr fun hy' => hy y hy']

theorem costRow_eq [Finite X] (k : EventCosts) (d : NodeRows X) (x : X) :
    S.costRow k d x = S.costStep k d (S.costRow k d) x := by
  rw [costRow, WellFounded.fix_eq]
  exact costStep_congr fun z hz => by simp [hz]

theorem costNoTL_mono {k : EventCosts} {a a' b b' f g : X → ℝ≥0∞} {y : X} (ha : a ≤ a')
    (hb : b ≤ b') (h : ∀ z ∈ S.children y, f z ≤ g z) :
    S.costNoTL k (.node a b) f y ≤ S.costNoTL k (.node a' b') g y := by
  unfold costNoTL
  refine min_le_min (min_le_min (min_le_min ?_ ?_) ?_) ?_
  · split
    · exact min_le_min (add_le_add (ha _) (hb _)) (add_le_add (ha _) (hb _))
    · exact le_rfl
  · exact add_le_add (add_le_add (ha y) (hb y)) le_rfl
  · exact add_le_add (min_le_min (add_le_add (ha y) (iInf₂_mono fun z _ => hb z))
      (add_le_add (iInf₂_mono fun z _ => ha z) (hb y))) le_rfl
  · split <;> simp_all [min_le_min]

theorem costStep_mono {k : EventCosts} {a a' b b' f g : X → ℝ≥0∞} {x : X} (ha : a ≤ a')
    (hb : b ≤ b') (h : ∀ z, S.date z < S.date x → f z ≤ g z) :
    S.costStep k (.node a b) f x ≤ S.costStep k (.node a' b') g x := by
  unfold costStep
  refine min_le_min (add_le_add (iInf₂_mono fun y hy => costNoTL_mono ha hb fun z hz =>
    h z (hy.2 ▸ S.date_lt y z hz)) le_rfl) (costNoTL_mono ha hb fun z hz => h z (S.date_lt x z hz))

-- The cost row of an internal gene node is monotone in the cost rows of its children.
theorem costRow_node_mono [Finite X] {k : EventCosts} {a a' b b' : X → ℝ≥0∞} (ha : a ≤ a')
    (hb : b ≤ b') (x : X) : S.costRow k (.node a b) x ≤ S.costRow k (.node a' b') x := by
  induction x using S.wellFounded_date.induction with
  | h x ih =>
    rw [costRow_eq, costRow_eq k (.node a' b')]
    exact costStep_mono ha hb fun z hz => ih z hz

/-! ### Events of a reconciliation -/

variable (S)

/-- **Steps of a gene lineage.** In a dated species tree with dates $\theta$, a step from the vertex
$x$ to the vertex $y$ is a no-event step ($x$ has the single child $y$), a speciation–loss step
($x$ has two children and $y$ is one of them) or a transfer–loss step ($y \ne x$ and
$\theta(y) = \theta(x)$).

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 1, events 5–7), which states them for the
subdivision $S'$ of a dated binary species tree. -/
def IsStep (x y : X) : Prop :=
  S.children x = [y] ∨ (∃ y₁ y₂, S.children x = [y₁, y₂] ∧ (y = y₁ ∨ y = y₂)) ∨
    S.IsContemporary x y

open Classical in
/-- **Cost of a step.** In a dated species tree, for a transfer cost $\tau$ and a loss cost
$\lambda$, the cost of the step from the vertex $x$ to the vertex $y$: $0$ when $x$ has the single
child $y$ (no event), $\lambda$ when $x$ has two children one of which is $y$ (speciation–loss),
and $\tau + \lambda$ otherwise (the cost of a transfer–loss, also given to a pair that is not a
step).

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 2: a speciation–loss costs $\lambda$ and a
transfer–loss $\tau + \lambda$). -/
noncomputable def stepCost (k : EventCosts) (x y : X) : ℝ≥0 :=
  if S.children x = [y] then 0
  else if ∃ y₁ y₂, S.children x = [y₁, y₂] ∧ (y = y₁ ∨ y = y₂) then k.loss
  else k.transfer + k.loss

/-- **Cost of a gene lineage.** In a dated species tree, for a transfer cost $\tau$ and a loss cost
$\lambda$, the sum of the costs of the steps between consecutive vertices of a sequence of vertices
($0$ for fewer than two vertices), the step from $x$ to $y$ costing $0$ when $x$ has the single
child $y$, $\lambda$ when $x$ has two children one of which is $y$, and $\tau + \lambda$ otherwise.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 2). -/
noncomputable def pathCost (k : EventCosts) : List X → ℝ≥0
  | x :: y :: l => S.stepCost k x y + pathCost k (y :: l)
  | _ => 0

/-- **Speciation at a gene node.** In a dated species tree, the event at an internal gene node
mapped last to the vertex $x$, whose children are mapped first to $a_1$ and $a_2$, is a speciation
when $x$ has two children, which are $a_1$ and $a_2$ in either order.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 1, event 2), which states it for the subdivision
$S'$ of a dated binary species tree. -/
def IsSpeciation (x a₁ a₂ : X) : Prop :=
  ∃ x₁ x₂, S.children x = [x₁, x₂] ∧ ((a₁ = x₁ ∧ a₂ = x₂) ∨ (a₁ = x₂ ∧ a₂ = x₁))

/-- **Events at an internal gene node.** In a dated species tree with dates $\theta$, the event at
an internal gene node mapped last to the vertex $x$, whose children are mapped first to $a_1$ and
$a_2$, is a speciation ($x$ has two children, which are $a_1$ and $a_2$ in either order), a
duplication ($a_1 = a_2 = x$) or a transfer (one of $a_1, a_2$ is $x$ and the other a vertex
$x' \ne x$ with $\theta(x') = \theta(x)$).

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 1, events 2–4), which states them for the
subdivision $S'$ of a dated binary species tree. -/
def IsNodeEvent (x a₁ a₂ : X) : Prop :=
  S.IsSpeciation x a₁ a₂ ∨ (a₁ = x ∧ a₂ = x) ∨ (a₁ = x ∧ S.IsContemporary x a₂) ∨
    (a₂ = x ∧ S.IsContemporary x a₁)

open Classical in
/-- **Cost of the event at an internal gene node.** In a dated species tree, for a duplication
cost $\delta$ and a transfer cost $\tau$, the cost of the event at an internal gene node mapped
last to the vertex $x$, whose children are mapped first to $a_1$ and $a_2$: $0$ when $x$ has two
children, which are $a_1$ and $a_2$ in either order (speciation), $\delta$ when $a_1 = a_2 = x$
(duplication), and $\tau$ otherwise (the cost of a transfer, also given to vertices that form no
event).

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 2). -/
noncomputable def nodeCost (k : EventCosts) (x a₁ a₂ : X) : ℝ≥0 :=
  if S.IsSpeciation x a₁ a₂ then 0 else if a₁ = x ∧ a₂ = x then k.dup else k.transfer

/-- **Cost of the event at an internal gene node, from sequences.** In a dated species tree, for a
duplication cost $\delta$ and a transfer cost $\tau$, the cost of the event formed by the last
vertex $x$ of the sequence of an internal gene node and the first vertices $a_1, a_2$ of its
children's sequences: $0$ when $x$ has two children, which are $a_1$ and $a_2$ in either order,
$\delta$ when $a_1 = a_2 = x$ and $\tau$ otherwise; $0$ when one of the sequences is empty.

Source: derived here. -/
noncomputable def optNodeCost (k : EventCosts) : Option X → Option X → Option X → ℝ≥0
  | some x, some a₁, some a₂ => S.nodeCost k x a₁ a₂
  | _, _, _ => 0

variable {S}

theorem stepCost_of_isContemporary (k : EventCosts) {x y : X} (h : S.IsContemporary x y) :
    S.stepCost k x y = k.transfer + k.loss := by
  have hy : y ∉ S.children x := fun hy => (S.date_lt x y hy).ne h.2
  have h₁ : ¬ S.children x = [y] := fun h' => hy (by simp [h'])
  have h₂ : ¬ ∃ y₁ y₂, S.children x = [y₁, y₂] ∧ (y = y₁ ∨ y = y₂) := by
    rintro ⟨y₁, y₂, h₁, h₂⟩
    exact hy (by rcases h₂ with rfl | rfl <;> simp [h₁])
  simp only [stepCost, h₁, h₂, ↓reduceIte]

theorem pathCost_append_cons (k : EventCosts) (pre rest : List X) (x : X) :
    S.pathCost k (pre ++ x :: rest) = S.pathCost k (pre ++ [x]) + S.pathCost k (x :: rest) := by
  induction pre with
  | nil => simp [pathCost]
  | cons p pre ih =>
    cases pre with
    | nil => simp [pathCost]
    | cons q pre =>
      simp only [List.cons_append, pathCost] at ih ⊢
      rw [ih, add_assoc]

/-! ### Unfolding lemmas -/

open Classical in
theorem costNoTL_eq (k : EventCosts) (d : NodeRows X) (f : X → ℝ≥0∞) (y : X) :
    S.costNoTL k d f y =
      min
        (match d with
          | .leaf s => if y = s ∧ S.children y = [] then 0 else ⊤
          | .node a b =>
            min
              (min
                (match S.children y with
                  | [y₁, y₂] => min (a y₁ + b y₂) (a y₂ + b y₁)
                  | _ => ⊤)
                (a y + b y + k.dup))
              (min (a y + ⨅ (z) (_ : S.IsContemporary y z), b z)
                ((⨅ (z) (_ : S.IsContemporary y z), a z) + b y) + k.transfer))
        (match S.children y with
          | [y₁] => f y₁
          | [y₁, y₂] => min (f y₁) (f y₂) + k.loss
          | _ => ⊤) := by
  unfold costNoTL; rfl

theorem costStep_eq (k : EventCosts) (d : NodeRows X) (f : X → ℝ≥0∞) (x : X) :
    S.costStep k d f x =
      min ((⨅ (y) (_ : S.IsContemporary x y), S.costNoTL k d f y) +
        ((k.transfer + k.loss : ℝ≥0) : ℝ≥0∞)) (S.costNoTL k d f x) := by rw [costStep]

theorem isContemporary_iff {x y : X} : S.IsContemporary x y ↔ y ≠ x ∧ S.date y = S.date x := by
  rw [IsContemporary]

theorem isStep_iff {x y : X} : S.IsStep x y ↔ S.children x = [y] ∨
    (∃ y₁ y₂, S.children x = [y₁, y₂] ∧ (y = y₁ ∨ y = y₂)) ∨ S.IsContemporary x y := by rw [IsStep]

open Classical in
theorem stepCost_eq (k : EventCosts) (x y : X) : S.stepCost k x y =
    if S.children x = [y] then 0
    else if ∃ y₁ y₂, S.children x = [y₁, y₂] ∧ (y = y₁ ∨ y = y₂) then k.loss
    else k.transfer + k.loss := by rw [stepCost]

theorem pathCost_nil (k : EventCosts) : S.pathCost k [] = 0 := by simp [pathCost]

theorem pathCost_singleton (k : EventCosts) (x : X) : S.pathCost k [x] = 0 := by simp [pathCost]

theorem pathCost_cons_cons (k : EventCosts) (x y : X) (l : List X) :
    S.pathCost k (x :: y :: l) = S.stepCost k x y + S.pathCost k (y :: l) := by rw [pathCost]

theorem isSpeciation_iff {x a₁ a₂ : X} : S.IsSpeciation x a₁ a₂ ↔
    ∃ x₁ x₂, S.children x = [x₁, x₂] ∧ ((a₁ = x₁ ∧ a₂ = x₂) ∨ (a₁ = x₂ ∧ a₂ = x₁)) := by
  rw [IsSpeciation]

theorem isNodeEvent_iff {x a₁ a₂ : X} : S.IsNodeEvent x a₁ a₂ ↔
    S.IsSpeciation x a₁ a₂ ∨ (a₁ = x ∧ a₂ = x) ∨ (a₁ = x ∧ S.IsContemporary x a₂) ∨
      (a₂ = x ∧ S.IsContemporary x a₁) := by rw [IsNodeEvent]

open Classical in
theorem nodeCost_eq (k : EventCosts) (x a₁ a₂ : X) : S.nodeCost k x a₁ a₂ =
    if S.IsSpeciation x a₁ a₂ then 0 else if a₁ = x ∧ a₂ = x then k.dup else k.transfer := by
  rw [nodeCost]

theorem optNodeCost_some (k : EventCosts) (x a₁ a₂ : X) :
    S.optNodeCost k (some x) (some a₁) (some a₂) = S.nodeCost k x a₁ a₂ := by rw [optNodeCost]

end DatedSpeciesTree

namespace GeneTree

variable {V X : Type*}

/-- **Root name of a gene tree.** The name of the root of a gene tree.

Source: derived here. -/
def name : GeneTree V X → V
  | leaf u _ => u
  | node u _ _ => u

/-- **Node names of a gene tree.** The names of the nodes of a gene tree in preorder (a node, then
the nodes of its left subtree, then those of its right subtree), repeated names included.

Source: derived here. -/
def names : GeneTree V X → List V
  | leaf u _ => [u]
  | node u l r => u :: (l.names ++ r.names)

theorem name_mem_names (t : GeneTree V X) : t.name ∈ t.names := by
  cases t <;> simp [name, names]

variable [DecidableEq V]

/-- **Subtree at a name.** The subtree of a gene tree rooted at the first node named $z$ in
preorder, if some node is named $z$.

Source: derived here. -/
def subtree? (z : V) : GeneTree V X → Option (GeneTree V X)
  | leaf u s => if u = z then some (leaf u s) else none
  | node u l r => if u = z then some (node u l r) else (l.subtree? z).or (r.subtree? z)

/-- The interchange at a subtree `t` rooted at the node named `v`, whose sibling subtree is `b`:
`b` takes the place of the right (`e = true`) or left (`e = false`) child subtree of `v`, which
takes the place of `b`. -/
private def interchange (v : V) (e : Bool) (b : GeneTree V X) :
    GeneTree V X → Option (GeneTree V X × GeneTree V X)
  | node v' c d => if v' = v then some (if e then (node v' c b, d) else (node v' b d, c)) else none
  | leaf _ _ => none

/-- **Nearest-neighbour interchange.** For a name $v$ and a direction $e$, the gene tree obtained
from a gene tree by the following rule. A leaf is unchanged. At an internal node $w$: if the left
child of $w$ is an internal node named $v$, the right child subtree of $w$ is exchanged with the
right ($e$ true) or left ($e$ false) child subtree of that child; otherwise, if the right child of
$w$ is an internal node named $v$, the left child subtree of $w$ is exchanged in the same way with
the right or left child subtree of that child; otherwise the rule is applied to both child subtrees
of $w$. Subtrees are moved whole and nodes keep their names. On a gene tree whose nodes have
distinct names, this is the nearest-neighbour interchange on the edge $(w, v)$ from the parent $w$
of the internal node named $v$, exchanging the sibling subtree of $v$ with a child subtree of $v$,
and the tree is unchanged when no internal node with a parent is named $v$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (section "Algorithm" and Figure 4), for an internal edge
$(w, v)$ of a gene tree; the rule on gene trees with repeated names is introduced here. -/
def nni (v : V) (e : Bool) : GeneTree V X → GeneTree V X
  | leaf u s => leaf u s
  | node w l r =>
    match interchange v e r l with
    | some (l', r') => node w l' r'
    | none =>
      match interchange v e l r with
      | some (r', l') => node w l' r'
      | none => node w (nni v e l) (nni v e r)

/-- **Cost row at the root of a gene tree.** For a dated species tree with finitely many vertices
and event costs, the row $c(r, \cdot)$ of the reconciliation cost matrix of Definition 3 of the
source at the root $r$ of a gene tree, computed from the species vertex of a leaf, and at an
internal node from the rows at the roots of its two child subtrees.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 3), which defines the cost matrix for the
subdivision $S'$ of a dated binary species tree. -/
noncomputable def rootRow [Finite X] (S : DatedSpeciesTree X) (k : EventCosts) :
    GeneTree V X → X → ℝ≥0∞
  | leaf _ s => S.costRow k (.leaf s)
  | node _ l r => S.costRow k (.node (l.rootRow S k) (r.rootRow S k))

/-- **Reconciliation cost matrix.** For a gene tree $G$, a dated species tree $S'$ with finitely
many vertices and event costs, $c(z, x)$ is the value at the vertex $x$ of the cost row of
Definition 3 of the source at the first node of $G$ named $z$ in preorder, and $\infty$ when no
node of $G$ is named $z$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 3), which defines it for the subdivision $S'$ of
a dated binary species tree. -/
noncomputable def costMatrix [Finite X] (S : DatedSpeciesTree X) (k : EventCosts)
    (G : GeneTree V X) (z : V) (x : X) : ℝ≥0∞ :=
  ((G.subtree? z).map fun t => t.rootRow S k x).getD ⊤

/-- **Optimal cost from the cost matrix.** For a gene tree $G$ with root $r$, a dated species tree
$S'$ with finitely many vertices and event costs, $C(G, S') = \min_x c(r, x)$ over the vertices $x$
of $S'$, where $c(r, \cdot)$ is the row at $r$ of the cost matrix of Definition 3 of the source.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 3), which defines it for the subdivision $S'$ of
a dated binary species tree. -/
noncomputable def optimalCost [Finite X] (S : DatedSpeciesTree X) (k : EventCosts)
    (G : GeneTree V X) : ℝ≥0∞ :=
  ⨅ x, G.rootRow S k x

/-! ### Unfolding lemmas -/

omit [DecidableEq V] in
theorem name_leaf (u : V) (s : X) : (leaf u s).name = u := by rw [name]

omit [DecidableEq V] in
theorem name_node (u : V) (l r : GeneTree V X) : (node u l r).name = u := by rw [name]

omit [DecidableEq V] in
theorem names_leaf (u : V) (s : X) : (leaf u s).names = [u] := by rw [names]

omit [DecidableEq V] in
theorem names_node (u : V) (l r : GeneTree V X) :
    (node u l r).names = u :: (l.names ++ r.names) := by rw [names]

theorem subtree?_leaf (z u : V) (s : X) :
    (leaf u s).subtree? z = if u = z then some (leaf u s) else none := by rw [subtree?]

theorem subtree?_node (z u : V) (l r : GeneTree V X) : (node u l r).subtree? z =
    if u = z then some (node u l r) else (l.subtree? z).or (r.subtree? z) := by rw [subtree?]

theorem nni_leaf (v : V) (e : Bool) (u : V) (s : X) : (leaf u s).nni v e = leaf u s := by rw [nni]

theorem nni_node_left (v : V) (e : Bool) (w : V) (c d b : GeneTree V X) :
    (node w (node v c d) b).nni v e =
      if e then node w (node v c b) d else node w (node v b d) c := by
  cases e <;> simp [nni, interchange]

theorem nni_node_right (v : V) (e : Bool) (w : V) (b c d : GeneTree V X) (hb : b.name ≠ v) :
    (node w b (node v c d)).nni v e =
      if e then node w d (node v c b) else node w c (node v b d) := by
  cases b <;> cases e <;> simp_all [nni, interchange, name]

theorem nni_node_of_ne (v : V) (e : Bool) (w : V) (l r : GeneTree V X) (hl : l.name ≠ v)
    (hr : r.name ≠ v) : (node w l r).nni v e = node w (l.nni v e) (r.nni v e) := by
  cases l <;> cases r <;> simp_all [nni, interchange, name]

omit [DecidableEq V] in
theorem rootRow_leaf [Finite X] (S : DatedSpeciesTree X) (k : EventCosts) (u : V) (s : X) :
    (leaf u s).rootRow S k = S.costRow k (.leaf s) := by rw [rootRow]

omit [DecidableEq V] in
theorem rootRow_node [Finite X] (S : DatedSpeciesTree X) (k : EventCosts) (u : V)
    (l r : GeneTree V X) :
    (node u l r).rootRow S k = S.costRow k (.node (l.rootRow S k) (r.rootRow S k)) := by
  rw [rootRow]

theorem costMatrix_eq [Finite X] (S : DatedSpeciesTree X) (k : EventCosts) (G : GeneTree V X)
    (z : V) (x : X) :
    G.costMatrix S k z x = ((G.subtree? z).map fun t => t.rootRow S k x).getD ⊤ := by
  rw [costMatrix]

omit [DecidableEq V] in
theorem optimalCost_eq [Finite X] (S : DatedSpeciesTree X) (k : EventCosts) (G : GeneTree V X) :
    G.optimalCost S k = ⨅ x, G.rootRow S k x := by rw [optimalCost]

/-! ### Subtrees and the interchange -/

theorem subtree?_eq_none {t : GeneTree V X} {z : V} (h : z ∉ t.names) : t.subtree? z = none := by
  induction t with
  | leaf u s =>
    simp only [names, List.mem_singleton] at h
    simp [subtree?, Ne.symm h]
  | node u l r ihl ihr =>
    simp only [names, List.mem_cons, List.mem_append, not_or] at h
    simp [subtree?, Ne.symm h.1, ihl h.2.1, ihr h.2.2]

theorem subtree?_ne_none {t : GeneTree V X} {z : V} (h : z ∈ t.names) : t.subtree? z ≠ none := by
  induction t with
  | leaf u s => simp_all [subtree?, names]
  | node u l r ihl ihr =>
    simp only [names, List.mem_cons, List.mem_append] at h
    simp only [subtree?]
    split_ifs with hu
    · simp
    · rcases h with h | h | h
      · exact absurd h.symm hu
      · cases hl : l.subtree? z
        · exact absurd hl (ihl h)
        · simp
      · cases hl : l.subtree? z <;> simp [ihr h]

theorem subtree?_spec {t s : GeneTree V X} {z : V} (h : t.subtree? z = some s) :
    s.name = z ∧ s.names.Sublist t.names := by
  induction t with
  | leaf u s' =>
    simp only [subtree?] at h
    split_ifs at h with hu
    cases h
    exact ⟨hu, List.Sublist.refl _⟩
  | node u l r ihl ihr =>
    simp only [subtree?] at h
    split_ifs at h with hu
    · cases h
      exact ⟨hu, List.Sublist.refl _⟩
    · cases hl : l.subtree? z with
      | some s' =>
        rw [hl, Option.some_or] at h
        cases h
        obtain ⟨h₁, h₂⟩ := ihl hl
        exact ⟨h₁, (h₂.trans (List.sublist_append_left _ _)).cons _⟩
      | none =>
        rw [hl, Option.none_or] at h
        obtain ⟨h₁, h₂⟩ := ihr h
        exact ⟨h₁, (h₂.trans (List.sublist_append_right _ _)).cons _⟩

theorem subtree?_name (t : GeneTree V X) : t.subtree? t.name = some t := by
  cases t <;> simp [subtree?, name]

-- In a tree with distinct names, the root's name is not in a subtree at another node.
theorem name_not_mem_of_subtree? {t s : GeneTree V X} {z : V} (ht : t.names.Nodup)
    (h : t.subtree? z = some s) (hz : z ≠ t.name) : t.name ∉ s.names := by
  cases t with
  | leaf u s' =>
    simp only [subtree?, name] at h hz
    simp [Ne.symm hz] at h
  | node u l r =>
    simp only [names, List.nodup_cons, List.mem_append, not_or] at ht
    simp only [subtree?, name] at h hz ⊢
    simp only [Ne.symm hz, ↓reduceIte] at h
    intro hu
    cases hl : l.subtree? z with
    | some s' =>
      rw [hl, Option.some_or] at h
      cases h
      exact ht.1.1 ((subtree?_spec hl).2.subset hu)
    | none =>
      rw [hl, Option.none_or] at h
      exact ht.1.2 ((subtree?_spec h).2.subset hu)

theorem subtree?_trans {t s s' : GeneTree V X} {u z : V} (ht : t.names.Nodup)
    (h : t.subtree? u = some s) (h' : s.subtree? z = some s') : t.subtree? z = some s' := by
  induction t with
  | leaf w x' =>
    simp only [subtree?] at h
    split_ifs at h
    cases h
    exact h'
  | node w l r ihl ihr =>
    have hl₀ := (List.nodup_cons.1 ht).2
    have hw := (List.nodup_cons.1 ht).1
    simp only [subtree?] at h
    split_ifs at h with hu
    · cases h
      exact h'
    · have hz : z ∈ s.names :=
        (subtree?_spec h').1 ▸ (subtree?_spec h').2.subset (name_mem_names s')
      simp only [subtree?]
      cases hl : l.subtree? u with
      | some s₀ =>
        rw [hl, Option.some_or] at h
        cases h
        have hzl : z ∈ l.names := (subtree?_spec hl).2.subset hz
        have hwz : w ≠ z := by rintro rfl; exact hw (List.mem_append_left _ hzl)
        simp only [hwz, ↓reduceIte, ihl (List.Nodup.of_append_left hl₀) hl, Option.some_or]
      | none =>
        rw [hl, Option.none_or] at h
        have hzr : z ∈ r.names := (subtree?_spec h).2.subset hz
        have hwz : w ≠ z := by rintro rfl; exact hw (List.mem_append_right _ hzr)
        simp only [hwz, ↓reduceIte,
          subtree?_eq_none (fun hzl => List.disjoint_of_nodup_append hl₀ hzl hzr),
          ihr (List.Nodup.of_append_right hl₀) h, Option.none_or]

private theorem interchange_eq_none {v : V} {e : Bool} {b t : GeneTree V X} (h : t.name ≠ v) :
    interchange v e b t = none := by
  cases t with
  | leaf => rfl
  | node v' c d =>
    simp only [name] at h
    simp only [interchange, h, ↓reduceIte]

theorem nni_eq_self {v : V} {e : Bool} {t : GeneTree V X} (h : v ∉ t.names) : t.nni v e = t := by
  induction t with
  | leaf => rfl
  | node w l r ihl ihr =>
    simp only [names, List.mem_cons, List.mem_append, not_or] at h
    have hl : l.name ≠ v := fun h' => h.2.1 (h' ▸ name_mem_names l)
    have hr : r.name ≠ v := fun h' => h.2.2 (h' ▸ name_mem_names r)
    simp only [nni, interchange_eq_none hl, interchange_eq_none hr, ihl h.2.1, ihr h.2.2]

private theorem map_nni_subtree? {v z : V} {e : Bool} {t : GeneTree V X} (h : v ∉ t.names) :
    (t.subtree? z).map (nni v e) = t.subtree? z := by
  cases hs : t.subtree? z with
  | none => rfl
  | some s => simp [nni_eq_self fun hv => h ((subtree?_spec hs).2.subset hv)]

/-- Three disjoint subtrees free of `v`: at most one of them holds `z`. -/
private theorem subtree?_cases {v : V} {e : Bool} {a b c : GeneTree V X}
    (h : ((a.names ++ b.names) ++ c.names).Nodup) (ha : v ∉ a.names) (hb : v ∉ b.names)
    (hc : v ∉ c.names) (z : V) :
    ∃ o : Option (GeneTree V X), o.map (nni v e) = o ∧
      ((a.subtree? z = o ∧ b.subtree? z = none ∧ c.subtree? z = none) ∨
        (a.subtree? z = none ∧ b.subtree? z = o ∧ c.subtree? z = none) ∨
        (a.subtree? z = none ∧ b.subtree? z = none ∧ c.subtree? z = o)) := by
  have hab := List.Nodup.of_append_left h
  by_cases hza : z ∈ a.names
  · exact ⟨_, map_nni_subtree? ha,
      Or.inl ⟨rfl, subtree?_eq_none (List.disjoint_of_nodup_append hab hza),
      subtree?_eq_none (List.disjoint_of_nodup_append h (List.mem_append_left _ hza))⟩⟩
  · by_cases hzb : z ∈ b.names
    · exact ⟨_, map_nni_subtree? hb, Or.inr (Or.inl ⟨subtree?_eq_none hza, rfl,
        subtree?_eq_none (List.disjoint_of_nodup_append h (List.mem_append_right _ hzb))⟩)⟩
    · exact ⟨_, map_nni_subtree? hc, Or.inr (Or.inr ⟨subtree?_eq_none hza,
        subtree?_eq_none hzb, rfl⟩)⟩

-- The subtree of the interchanged tree at any node other than `v` is the interchanged subtree.
theorem subtree?_nni {v z : V} (e : Bool) {t : GeneTree V X} (ht : t.names.Nodup) (hz : z ≠ v) :
    (t.nni v e).subtree? z = (t.subtree? z).map (nni v e) := by
  induction t with
  | leaf u s => simp only [nni, subtree?]; split_ifs <;> simp [nni]
  | node w l r ihl ihr =>
    have hlr := (List.nodup_cons.1 ht).2
    rcases hL : interchange v e r l with _ | ⟨l', r'⟩
    · rcases hR : interchange v e l r with _ | ⟨r', l'⟩
      · have hn : (node w l r).nni v e = node w (l.nni v e) (r.nni v e) := by simp [nni, hL, hR]
        rw [hn]
        simp only [subtree?]
        split_ifs with hwz
        · simp [hn]
        · rw [ihl (List.Nodup.of_append_left hlr), ihr (List.Nodup.of_append_right hlr)]
          cases l.subtree? z <;> simp
      · cases r with
        | leaf => simp [interchange] at hR
        | node v' c d =>
          by_cases hv' : v' = v
          swap
          · simp [interchange, hv'] at hR
          subst hv'
          have hm : (l.names ++ (c.names ++ d.names)).Nodup ∧
              v' ∉ l.names ++ (c.names ++ d.names) := by
            have := hlr
            simp only [names] at this
            rw [List.nodup_middle, List.nodup_cons] at this
            exact ⟨this.2, this.1⟩
          have hm' : ((l.names ++ c.names) ++ d.names).Nodup := by
            rw [List.append_assoc]; exact hm.1
          simp only [List.mem_append, not_or] at hm
          have hl : l.name ≠ v' := fun h => hm.2.1 (h ▸ name_mem_names l)
          cases e <;> simp only [interchange, ↓reduceIte, Bool.false_eq_true, Option.some.injEq,
            Prod.mk.injEq] at hR <;> obtain ⟨rfl, rfl⟩ := hR
          · have hn : (node w l (node v' c d)).nni v' false = node w c (node v' l d) := by
              simp only [nni, interchange_eq_none hl]; simp [interchange]
            rw [hn]
            by_cases hwz : w = z
            · subst hwz; simp [subtree?, hn]
            · simp only [subtree?, hwz, Ne.symm hz, ↓reduceIte]
              obtain ⟨o, ho, h | h | h⟩ :=
                subtree?_cases (e := false) hm' hm.2.1 hm.2.2.1 hm.2.2.2 z <;>
                simp [h.1, h.2.1, h.2.2, ho]
          · have hn : (node w l (node v' c d)).nni v' true = node w d (node v' c l) := by
              simp only [nni, interchange_eq_none hl]; simp [interchange]
            rw [hn]
            by_cases hwz : w = z
            · subst hwz; simp [subtree?, hn]
            · simp only [subtree?, hwz, Ne.symm hz, ↓reduceIte]
              obtain ⟨o, ho, h | h | h⟩ :=
                subtree?_cases (e := true) hm' hm.2.1 hm.2.2.1 hm.2.2.2 z <;>
                simp [h.1, h.2.1, h.2.2, ho]
    · cases l with
      | leaf => simp [interchange] at hL
      | node v' c d =>
        by_cases hv' : v' = v
        swap
        · simp [interchange, hv'] at hL
        subst hv'
        have hm : ((c.names ++ d.names) ++ r.names).Nodup ∧
            v' ∉ (c.names ++ d.names) ++ r.names := by
          have := hlr
          simp only [names, List.cons_append, List.nodup_cons] at this
          exact ⟨this.2, this.1⟩
        simp only [List.mem_append, not_or] at hm
        cases e <;> simp only [interchange, ↓reduceIte, Bool.false_eq_true, Option.some.injEq,
          Prod.mk.injEq] at hL <;> obtain ⟨rfl, rfl⟩ := hL
        · have hn : (node w (node v' c d) r).nni v' false = node w (node v' r d) c := by
            simp [nni, interchange]
          rw [hn]
          by_cases hwz : w = z
          · subst hwz; simp [subtree?, hn]
          · simp only [subtree?, hwz, Ne.symm hz, ↓reduceIte]
            obtain ⟨o, ho, h | h | h⟩ :=
              subtree?_cases (e := false) hm.1 hm.2.1.1 hm.2.1.2 hm.2.2 z <;>
              simp [h.1, h.2.1, h.2.2, ho]
        · have hn : (node w (node v' c d) r).nni v' true = node w (node v' c r) d := by
            simp [nni, interchange]
          rw [hn]
          by_cases hwz : w = z
          · subst hwz; simp [subtree?, hn]
          · simp only [subtree?, hwz, Ne.symm hz, ↓reduceIte]
            obtain ⟨o, ho, h | h | h⟩ :=
              subtree?_cases (e := true) hm.1 hm.2.1.1 hm.2.1.2 hm.2.2 z <;>
              simp [h.1, h.2.1, h.2.2, ho]

/-! ### Locality and early stopping -/

-- The subtree at a node that is neither `v` nor an ancestor of `v` is unchanged by the
-- interchange.
theorem subtree?_nni_of_not_ancestor {v z : V} (e : Bool) {t : GeneTree V X}
    (ht : t.names.Nodup) (hz : ∀ s, t.subtree? z = some s → v ∉ s.names) :
    (t.nni v e).subtree? z = t.subtree? z := by
  by_cases hzv : z = v
  · subst hzv
    cases h : t.subtree? z with
    | none => rw [nni_eq_self fun hm => subtree?_ne_none hm h]; exact h
    | some s => exact absurd ((subtree?_spec h).1 ▸ name_mem_names s) (hz s h)
  · rw [subtree?_nni e ht hzv]
    cases h : t.subtree? z with
    | none => rfl
    | some s => simp [nni_eq_self (hz s h)]

/-- **Locality of the reconciliation cost matrix under an NNI.** Let $G$ be a rooted binary gene
tree whose nodes have distinct names, $S'$ a dated species tree with finitely many vertices,
$\delta, \tau, \lambda \ge 0$ the duplication, transfer and loss costs (a speciation costs nothing,
as Definition 2 of the source fixes), and $G'$ the tree obtained from $G$ by the nearest-neighbour
interchange on the edge $(w, v)$ above the node named $v$, which exchanges the sibling subtree of
$v$ with the right ($e$ true) or left ($e$ false) child subtree of $v$ ($G' = G$ when the node named
$v$ is a leaf or the root, or when no node is named $v$). For every name $z$ whose subtree in $G$
does not contain $v$ (a node of $G$ that is neither $v$ nor an ancestor of $v$, or no node of $G$)
and every vertex $x$ of $S'$, the cost matrices $c$ of $G$ and $c'$ of $G'$ (Definition 3 of the
source) satisfy $c(z, x) = c'(z, x)$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Lemma 2), which is stated there for the subdivision of a
dated binary species tree. -/
theorem costMatrix_nni_of_not_ancestor [Finite X] (S : DatedSpeciesTree X) (k : EventCosts)
    {G : GeneTree V X} (hG : G.names.Nodup) (v : V) (e : Bool) {z : V}
    (hz : ∀ s, G.subtree? z = some s → v ∉ s.names) (x : X) :
    G.costMatrix S k z x = (G.nni v e).costMatrix S k z x := by
  rw [costMatrix, costMatrix, subtree?_nni_of_not_ancestor e hG hz]

-- If the cost row at a node `u ≠ v` whose subtree `T` contains `v` does not decrease under the
-- interchange, neither does the cost row at the root.
theorem rootRow_le_rootRow_nni [Finite X] (S : DatedSpeciesTree X) (k : EventCosts) {v u : V}
    {e : Bool} {G T : GeneTree V X} (hG : G.names.Nodup) (hT : G.subtree? u = some T)
    (hu : u ≠ v) (hvT : v ∈ T.names) (hle : ∀ x, T.rootRow S k x ≤ (T.nni v e).rootRow S k x)
    (x : X) : G.rootRow S k x ≤ (G.nni v e).rootRow S k x := by
  induction G generalizing x with
  | leaf w s =>
    simp only [subtree?] at hT
    split_ifs at hT
    cases hT
    exact hle x
  | node w l r ihl ihr =>
    have hlr := (List.nodup_cons.1 hG).2
    simp only [subtree?] at hT
    split_ifs at hT with hwu
    · cases hT
      exact hle x
    · cases hl : l.subtree? u with
      | some s₀ =>
        rw [hl, Option.some_or] at hT
        cases hT
        have hvl : v ∈ l.names := (subtree?_spec hl).2.subset hvT
        have hl' : l.name ≠ v := fun h => name_not_mem_of_subtree? (List.Nodup.of_append_left hlr)
          hl (fun hul => hu (hul.trans h)) (by rw [h]; exact hvT)
        have hr' : r.name ≠ v := fun h =>
          List.disjoint_of_nodup_append hlr hvl (by rw [← h]; exact name_mem_names r)
        have hn : (node w l r).nni v e = node w (l.nni v e) r := by
          simp only [nni, interchange_eq_none hl', interchange_eq_none hr',
            nni_eq_self (List.disjoint_of_nodup_append hlr hvl)]
        rw [hn]
        exact S.costRow_node_mono (fun y => ihl (List.Nodup.of_append_left hlr) hl y) le_rfl x
      | none =>
        rw [hl, Option.none_or] at hT
        have hvr : v ∈ r.names := (subtree?_spec hT).2.subset hvT
        have hl' : l.name ≠ v := fun h =>
          List.disjoint_of_nodup_append hlr (h ▸ name_mem_names l) hvr
        have hr' : r.name ≠ v := fun h => name_not_mem_of_subtree?
          (List.Nodup.of_append_right hlr) hT (fun hur => hu (hur.trans h)) (by rw [h]; exact hvT)
        have hn : (node w l r).nni v e = node w l (r.nni v e) := by
          simp only [nni, interchange_eq_none hl', interchange_eq_none hr',
            nni_eq_self fun hvl => List.disjoint_of_nodup_append hlr hvl hvr]
        rw [hn]
        exact S.costRow_node_mono le_rfl (fun y => ihr (List.Nodup.of_append_right hlr) hT y) x

/-- **Early stopping of an NNI evaluation.** Let $G$ be a rooted binary gene tree whose nodes have
distinct names, $S'$ a dated species tree with finitely many vertices, $\delta, \tau, \lambda \ge 0$
the duplication, transfer and loss costs (a speciation costs nothing, as Definition 2 of the source
fixes), and $G'$ the tree obtained from $G$ by the nearest-neighbour interchange on the edge
$(w, v)$ above the node named $v$, which exchanges the sibling subtree of $v$ with the right ($e$
true) or left ($e$ false) child subtree of $v$ ($G' = G$ when the node named $v$ is a leaf). Write
$c$ and $c'$ for the cost matrices of $G$ and $G'$ (Definition 3 of the source), and $C(G, S')$ and
$C(G', S')$ for the least values over the vertices of $S'$ of their rows at the roots. Let $u$ be a
strict ancestor of $w$ and $u_1$ its child on the path to $w$, that is, $u$ has child subtrees
rooted at $u_1$ and $u_2$, in either order, and $v$ lies strictly below $u_1$. If
$c(u_1, x) \le c'(u_1, x)$ for every vertex $x$ of $S'$, then $c(u, x) \le c'(u, x)$ for every
vertex $x$ of $S'$, and $C(G, S') \le C(G', S')$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Theorem 1, proved in the Appendix), which is stated there
for the subdivision of a dated binary species tree. -/
theorem costMatrix_le_costMatrix_nni [Finite X] (S : DatedSpeciesTree X) (k : EventCosts)
    {G : GeneTree V X} (hG : G.names.Nodup) (v : V) (e : Bool) {u : V} {t₁ t₂ : GeneTree V X}
    (hu : G.subtree? u = some (node u t₁ t₂) ∨ G.subtree? u = some (node u t₂ t₁))
    (hv : v ∈ t₁.names) (hv₁ : t₁.name ≠ v)
    (h : ∀ x, G.costMatrix S k t₁.name x ≤ (G.nni v e).costMatrix S k t₁.name x) :
    (∀ x, G.costMatrix S k u x ≤ (G.nni v e).costMatrix S k u x) ∧
      G.optimalCost S k ≤ (G.nni v e).optimalCost S k := by
  obtain ⟨T, hT, hTeq⟩ : ∃ T, G.subtree? u = some T ∧ (T = node u t₁ t₂ ∨ T = node u t₂ t₁) := by
    rcases hu with hu | hu
    · exact ⟨_, hu, Or.inl rfl⟩
    · exact ⟨_, hu, Or.inr rfl⟩
  have hTnd : T.names.Nodup := (subtree?_spec hT).2.nodup hG
  have hfacts : u ∉ t₁.names ∧ t₁.name ∉ t₂.names ∧ v ∉ t₂.names := by
    rcases hTeq with rfl | rfl <;> simp only [names, List.nodup_cons, List.mem_append,
      not_or] at hTnd
    · exact ⟨hTnd.1.1, List.disjoint_of_nodup_append hTnd.2 (name_mem_names t₁),
        List.disjoint_of_nodup_append hTnd.2 hv⟩
    · exact ⟨hTnd.1.2, fun h' => List.disjoint_of_nodup_append hTnd.2 h' (name_mem_names t₁),
        fun h' => List.disjoint_of_nodup_append hTnd.2 h' hv⟩
  have huv : u ≠ v := fun h' => hfacts.1 (h' ▸ hv)
  have hvT : v ∈ T.names := by rcases hTeq with rfl | rfl <;> simp [names, hv]
  have hn₂ : t₂.name ≠ v := fun h' => hfacts.2.2 (h' ▸ name_mem_names t₂)
  have hsub₁ : T.subtree? t₁.name = some t₁ := by
    have hut : u ≠ t₁.name := fun h' => hfacts.1 (h' ▸ name_mem_names t₁)
    rcases hTeq with rfl | rfl
    · simp [subtree?, hut, subtree?_name]
    · simp [subtree?, hut, subtree?_name, subtree?_eq_none hfacts.2.1]
  have h₁ : G.subtree? t₁.name = some t₁ := subtree?_trans hG hT hsub₁
  have h₁' : (G.nni v e).subtree? t₁.name = some (t₁.nni v e) := by
    rw [subtree?_nni e hG hv₁, h₁]; rfl
  have hle₁ : t₁.rootRow S k ≤ (t₁.nni v e).rootRow S k := fun x => by
    simpa [costMatrix, h₁, h₁'] using h x
  have hTle : ∀ x, T.rootRow S k x ≤ (T.nni v e).rootRow S k x := by
    rcases hTeq with rfl | rfl
    · have hn : (node u t₁ t₂).nni v e = node u (t₁.nni v e) t₂ := by
        simp only [nni, interchange_eq_none hv₁, interchange_eq_none hn₂, nni_eq_self hfacts.2.2]
      intro x
      rw [hn]
      exact S.costRow_node_mono hle₁ le_rfl x
    · have hn : (node u t₂ t₁).nni v e = node u t₂ (t₁.nni v e) := by
        simp only [nni, interchange_eq_none hv₁, interchange_eq_none hn₂, nni_eq_self hfacts.2.2]
      intro x
      rw [hn]
      exact S.costRow_node_mono le_rfl hle₁ x
  have hTu : (G.nni v e).subtree? u = some (T.nni v e) := by rw [subtree?_nni e hG huv, hT]; rfl
  refine ⟨fun x => ?_, iInf_mono fun x => rootRow_le_rootRow_nni S k hG hT huv hvT hTle x⟩
  simpa [costMatrix, hT, hTu] using hTle x

/-! ### Reconciliations and consecutive transfer–losses -/

/-- **Duplication–transfer–loss reconciliation.** For a gene tree and a dated species tree $S'$
with dates $\theta$, a map $\alpha$ sending the name of each node $u$ of the gene tree to a sequence
$\alpha(u)$ of vertices of $S'$ is a reconciliation when, at every node $u$: each two consecutive
vertices $x, y$ of $\alpha(u)$ form a step, that is, $x$ has the single child $y$ (no event), $x$
has two children one of which is $y$ (speciation–loss), or $y \ne x$ and $\theta(y) = \theta(x)$
(transfer–loss); if $u$ is a leaf sampled in $s$, the last vertex of $\alpha(u)$ is $s$ and $s$ has
no child; and if $u$ is internal, the sequences of $u$ and of its two children are nonempty, and
the last vertex $x$ of $\alpha(u)$ and the first vertices $a_1, a_2$ of the sequences of its
children form a speciation ($x$ has two children, which are $a_1$ and $a_2$ in either order), a
duplication ($a_1 = a_2 = x$) or a transfer (one of $a_1, a_2$ is $x$ and the other a vertex
$x' \ne x$ with $\theta(x') = \theta(x)$).

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 1), which defines it for the subdivision $S'$ of
a dated binary species tree. -/
def IsReconciliation (S : DatedSpeciesTree X) (α : V → List X) : GeneTree V X → Prop
  | leaf u s => (α u).getLast? = some s ∧ S.children s = [] ∧ (α u).IsChain S.IsStep
  | node u l r =>
    (∃ x a₁ a₂, (α u).getLast? = some x ∧ (α l.name).head? = some a₁ ∧
      (α r.name).head? = some a₂ ∧ S.IsNodeEvent x a₁ a₂) ∧
    (α u).IsChain S.IsStep ∧ IsReconciliation S α l ∧ IsReconciliation S α r

/-- **Cost of a reconciliation.** For a dated species tree, event costs $\delta, \tau, \lambda$ and
a map $\alpha$ sending the name of each node of a gene tree to a sequence of vertices, the sum over
the nodes $u$ of the gene tree of the costs of the steps between consecutive vertices of
$\alpha(u)$ (the step from $x$ to $y$ costs $0$ when $x$ has the single child $y$, $\lambda$ when
$x$ has two children one of which is $y$, and $\tau + \lambda$ otherwise) and, at an internal node
$u$, of the event formed by the last vertex $x$ of $\alpha(u)$ and the first vertices $a_1, a_2$ of
its children's sequences ($0$ when $x$ has two children, which are $a_1$ and $a_2$ in either order,
$\delta$ when $a_1 = a_2 = x$, $\tau$ otherwise, and $0$ when one of the sequences is empty). On a
reconciliation these are the costs of its events.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Definition 2). -/
noncomputable def reconciliationCost (S : DatedSpeciesTree X) (k : EventCosts) (α : V → List X) :
    GeneTree V X → ℝ≥0
  | leaf u _ => S.pathCost k (α u)
  | node u l r =>
    S.pathCost k (α u) + S.optNodeCost k (α u).getLast? (α l.name).head? (α r.name).head? +
      reconciliationCost S k α l + reconciliationCost S k α r

omit [DecidableEq V] in
theorem isReconciliation_leaf (S : DatedSpeciesTree X) (α : V → List X) (u : V) (s : X) :
    (leaf u s).IsReconciliation S α ↔
      (α u).getLast? = some s ∧ S.children s = [] ∧ (α u).IsChain S.IsStep := by
  rw [IsReconciliation]

omit [DecidableEq V] in
theorem isReconciliation_node (S : DatedSpeciesTree X) (α : V → List X) (u : V)
    (l r : GeneTree V X) : (node u l r).IsReconciliation S α ↔
      (∃ x a₁ a₂, (α u).getLast? = some x ∧ (α l.name).head? = some a₁ ∧
        (α r.name).head? = some a₂ ∧ S.IsNodeEvent x a₁ a₂) ∧
      (α u).IsChain S.IsStep ∧ l.IsReconciliation S α ∧ r.IsReconciliation S α := by
  rw [IsReconciliation]

omit [DecidableEq V] in
theorem reconciliationCost_leaf (S : DatedSpeciesTree X) (k : EventCosts) (α : V → List X)
    (u : V) (s : X) : (leaf u s).reconciliationCost S k α = S.pathCost k (α u) := by
  rw [reconciliationCost]

omit [DecidableEq V] in
theorem reconciliationCost_node (S : DatedSpeciesTree X) (k : EventCosts) (α : V → List X)
    (u : V) (l r : GeneTree V X) : (node u l r).reconciliationCost S k α =
      S.pathCost k (α u) + S.optNodeCost k (α u).getLast? (α l.name).head? (α r.name).head? +
        l.reconciliationCost S k α + r.reconciliationCost S k α := by rw [reconciliationCost]

omit [DecidableEq V] in
theorem isChain_of_isReconciliation {S : DatedSpeciesTree X} {α : V → List X} {t : GeneTree V X}
    (h : t.IsReconciliation S α) {u : V} (hu : u ∈ t.names) : (α u).IsChain S.IsStep := by
  induction t with
  | leaf w s =>
    simp only [names, List.mem_singleton] at hu
    subst hu
    exact h.2.2
  | node w l r ihl ihr =>
    simp only [names, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hu | hu
    · exact h.2.1
    · exact ihl h.2.2.1 hu
    · exact ihr h.2.2.2 hu

omit [DecidableEq V] in
theorem isReconciliation_congr {S : DatedSpeciesTree X} {α β : V → List X} {t : GeneTree V X}
    (h : ∀ z ∈ t.names, α z = β z) : t.IsReconciliation S α ↔ t.IsReconciliation S β := by
  induction t with
  | leaf u s => simp [IsReconciliation, h u (by simp [names])]
  | node u l r ihl ihr =>
    simp only [names, List.mem_cons, List.mem_append] at h
    simp only [IsReconciliation, h u (Or.inl rfl), h l.name (Or.inr (Or.inl (name_mem_names l))),
      h r.name (Or.inr (Or.inr (name_mem_names r))),
      ihl fun z hz => h z (Or.inr (Or.inl hz)), ihr fun z hz => h z (Or.inr (Or.inr hz))]

omit [DecidableEq V] in
theorem reconciliationCost_congr {S : DatedSpeciesTree X} {k : EventCosts} {α β : V → List X}
    {t : GeneTree V X} (h : ∀ z ∈ t.names, α z = β z) :
    t.reconciliationCost S k α = t.reconciliationCost S k β := by
  induction t with
  | leaf u s => simp [reconciliationCost, h u (by simp [names])]
  | node u l r ihl ihr =>
    simp only [names, List.mem_cons, List.mem_append] at h
    simp only [reconciliationCost, h u (Or.inl rfl), h l.name (Or.inr (Or.inl (name_mem_names l))),
      h r.name (Or.inr (Or.inr (name_mem_names r))),
      ihl fun z hz => h z (Or.inr (Or.inl hz)), ihr fun z hz => h z (Or.inr (Or.inr hz))]

-- Replacing the sequence of one node by a valid sequence with the same first and last vertices
-- and a cost lower by at least `c` gives a reconciliation of cost lower by at least `c`.
theorem update_isReconciliation {S : DatedSpeciesTree X} {k : EventCosts} {α : V → List X}
    {u : V} {l' : List X} {c : ℝ≥0} {t : GeneTree V X} (ht : t.names.Nodup) (hu : u ∈ t.names)
    (hα : t.IsReconciliation S α) (hhead : l'.head? = (α u).head?)
    (hlast : l'.getLast? = (α u).getLast?) (hchain : l'.IsChain S.IsStep)
    (hcost : S.pathCost k l' + c ≤ S.pathCost k (α u)) :
    t.IsReconciliation S (Function.update α u l') ∧
      t.reconciliationCost S k (Function.update α u l') + c ≤ t.reconciliationCost S k α := by
  have hh : ∀ z, (Function.update α u l' z).head? = (α z).head? := fun z => by
    by_cases hz : z = u
    · subst hz; simpa using hhead
    · simp [Function.update_of_ne hz]
  induction t with
  | leaf w s =>
    simp only [names, List.mem_singleton] at hu
    subst hu
    simp only [IsReconciliation, reconciliationCost, Function.update_self] at hα ⊢
    exact ⟨⟨hlast ▸ hα.1, hα.2.1, hchain⟩, hcost⟩
  | node w l r ihl ihr =>
    have hw := (List.nodup_cons.1 ht).1
    have hlr := (List.nodup_cons.1 ht).2
    simp only [List.mem_append, not_or] at hw
    simp only [IsReconciliation, reconciliationCost] at hα ⊢
    simp only [hh l.name, hh r.name]
    by_cases hwu : w = u
    · subst hwu
      have hl : ∀ z ∈ l.names, Function.update α w l' z = α z := fun z hz =>
        Function.update_of_ne (fun h : z = w => hw.1 (h ▸ hz)) l' α
      have hr : ∀ z ∈ r.names, Function.update α w l' z = α z := fun z hz =>
        Function.update_of_ne (fun h : z = w => hw.2 (h ▸ hz)) l' α
      simp only [Function.update_self, hlast, isReconciliation_congr hl,
        isReconciliation_congr hr, reconciliationCost_congr hl, reconciliationCost_congr hr]
      refine ⟨⟨hα.1, hchain, hα.2.2⟩, ?_⟩
      linear_combination hcost
    · simp only [Function.update_of_ne hwu]
      simp only [names, List.mem_cons, List.mem_append, Ne.symm hwu, false_or] at hu
      rcases hu with hu | hu
      · have hr : ∀ z ∈ r.names, Function.update α u l' z = α z := fun z hz =>
          Function.update_of_ne
            (fun h : z = u => List.disjoint_of_nodup_append hlr hu (h ▸ hz)) l' α
        obtain ⟨h₁, h₂⟩ := ihl (List.Nodup.of_append_left hlr) hu hα.2.2.1
        simp only [isReconciliation_congr hr, reconciliationCost_congr hr]
        refine ⟨⟨hα.1, hα.2.1, h₁, hα.2.2.2⟩, ?_⟩
        linear_combination h₂
      · have hl : ∀ z ∈ l.names, Function.update α u l' z = α z := fun z hz =>
          Function.update_of_ne
            (fun h : z = u => List.disjoint_of_nodup_append hlr (h ▸ hz) hu) l' α
        obtain ⟨h₁, h₂⟩ := ihr (List.Nodup.of_append_right hlr) hu hα.2.2.2
        simp only [isReconciliation_congr hl, reconciliationCost_congr hl]
        refine ⟨⟨hα.1, hα.2.1, hα.2.2.1, h₁⟩, ?_⟩
        linear_combination h₂

omit [DecidableEq V] in
/-- **No two consecutive transfer–losses in an optimal reconciliation.** Let $G$ be a rooted binary
gene tree whose nodes have distinct names, $S'$ a dated species tree, and
$\delta, \tau, \lambda \ge 0$ the duplication, transfer and loss costs with $\tau + \lambda > 0$ (a
speciation costs nothing, as Definition 2 of the source fixes). Let $\alpha$ be a reconciliation of
$G$ with $S'$ (Definition 1 of the source) whose cost (Definition 2) is at most that of every
reconciliation. Then no node $u$ of $G$ has two consecutive transfer–loss steps: if $x, x', x''$ are
consecutive vertices of $\alpha(u)$, then $x'$ is not a contemporary of $x$ (a vertex other than $x$
with the same date) or $x''$ is not a contemporary of $x'$.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Lemma 1), which is stated there for the subdivision of a
dated binary species tree and without the condition $\tau + \lambda > 0$; the condition is the one
of the ATLAS roadmap page *Local recomputation of reconciliation costs after an NNI*. -/
theorem not_isContemporary_and_isContemporary (S : DatedSpeciesTree X) (k : EventCosts)
    (hk : 0 < k.transfer + k.loss) {G : GeneTree V X} (hG : G.names.Nodup) {α : V → List X}
    (hα : G.IsReconciliation S α)
    (hopt : ∀ β, G.IsReconciliation S β → G.reconciliationCost S k α ≤ G.reconciliationCost S k β)
    {u : V} (hu : u ∈ G.names) {pre post : List X} {x x' x'' : X}
    (h : α u = pre ++ x :: x' :: x'' :: post) :
    ¬ (S.IsContemporary x x' ∧ S.IsContemporary x' x'') := by
  classical
  rintro ⟨h₁, h₂⟩
  have hchain := isChain_of_isReconciliation hα hu
  rw [h, List.isChain_append_cons_cons, List.isChain_cons_cons] at hchain
  obtain ⟨hpre, -, -, hpost⟩ := hchain
  have hstep : S.stepCost k x x' = k.transfer + k.loss :=
    DatedSpeciesTree.stepCost_of_isContemporary k h₁
  have hstep' : S.stepCost k x' x'' = k.transfer + k.loss :=
    DatedSpeciesTree.stepCost_of_isContemporary k h₂
  have hlast : (α u).getLast? = (x'' :: post).getLast? := by
    rw [h, List.getLast?_append_cons]; simp
  have hhead : ∀ rest, (pre ++ x :: rest).head? = (pre ++ [x]).head? := fun rest => by
    cases pre <;> simp
  set t : ℝ≥0 := k.transfer + k.loss
  obtain ⟨l', hl'h, hl'l, hl'c, hl'p⟩ : ∃ l' : List X, l'.head? = (α u).head? ∧
      l'.getLast? = (α u).getLast? ∧ l'.IsChain S.IsStep ∧
      S.pathCost k l' + t ≤ S.pathCost k (α u) := by
    by_cases hx : x'' = x
    · subst hx
      refine ⟨pre ++ x'' :: post, by rw [h, hhead post, hhead (x' :: x'' :: post)], ?_, ?_, ?_⟩
      · rw [hlast, List.getLast?_append_cons]
      · cases post with
        | nil => simpa using hpre
        | cons y post =>
          rw [List.isChain_cons_cons] at hpost
          exact List.isChain_append_cons_cons.2 ⟨hpre, hpost⟩
      · rw [h, DatedSpeciesTree.pathCost_append_cons k pre post x'',
          DatedSpeciesTree.pathCost_append_cons k pre (x' :: x'' :: post) x'']
        simp only [DatedSpeciesTree.pathCost, hstep, hstep']
        calc S.pathCost k (pre ++ [x'']) + S.pathCost k (x'' :: post) + t =
            S.pathCost k (pre ++ [x'']) + (t + (0 + S.pathCost k (x'' :: post))) := by ring
          _ ≤ _ := by gcongr
    · have hc : S.IsContemporary x x'' := ⟨hx, h₂.2.trans h₁.2⟩
      refine ⟨pre ++ x :: x'' :: post,
        by rw [h, hhead (x'' :: post), hhead (x' :: x'' :: post)], ?_, ?_, ?_⟩
      · rw [hlast, List.getLast?_append_cons]; simp
      · exact List.isChain_append_cons_cons.2 ⟨hpre, Or.inr (Or.inr hc), hpost⟩
      · rw [h, DatedSpeciesTree.pathCost_append_cons k pre (x'' :: post) x,
          DatedSpeciesTree.pathCost_append_cons k pre (x' :: x'' :: post) x]
        simp only [DatedSpeciesTree.pathCost, hstep, hstep',
          DatedSpeciesTree.stepCost_of_isContemporary k hc]
        exact le_of_eq (by ring)
  obtain ⟨hβ, hcost⟩ := update_isReconciliation hG hu hα hl'h hl'l hl'c hl'p
  have := hcost.trans (hopt _ hβ)
  exact hk.not_ge ((add_le_iff_nonpos_right _).1 this)

end GeneTree

end Domains.Biology.Phylogenetics.ReconciliationCostNNI

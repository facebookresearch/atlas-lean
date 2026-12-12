/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Matrix.Mul

/-!
# Aggregate-combine graph neural networks

An `n`-graph is a directed graph (self-loops allowed) on a nonempty finite vertex type with `n`
vertex colors. An `n`-GNN with `L ≥ 1` layers has positive dimensions `d₀ = n, d₁, …, d_L`,
an activation function and rational matrices `C_ℓ, A_{ℓ,out}, A_{ℓ,in}, R_ℓ` and a bias `b_ℓ`
per layer. Starting from the 0/1 color indicator vectors, each layer combines a vertex's own
feature with sums over its out-neighbors, its in-neighbors and all vertices (global readout),
and applies the activation entrywise. The GNN accepts `(G, v)` when the first final feature
of `v` is at least `1/2`.

The syntax (`NGraph`, `GNN`) is given by structures; the semantics (undirectedness, features,
acceptance, the local and outgoing-only flavors, satisfiability and universal satisfiability)
is implemented by `aggregateCombineSemantics`, a bundle `Semantics α σ` whose fields are
characterized by the defining equations of the source. The class-count computation below is
exact whenever colors, in-counts and out-counts respect the classes; the global readout
weights their features by the corresponding class sizes.

Layer `ℓ` of the source (`1 ≤ ℓ ≤ L`) is the index `ℓ - 1 : Fin L` here, so it maps
dimension `dim ℓ.castSucc = d_{ℓ-1}` to `dim ℓ.succ = d_ℓ`. Activations are drawn from a type
`α` through an evaluation map `σ : α → ℚ → ℚ`: the source's `n`-GNNs, with computable
activations, take `α = ComputableActivation` and `σ = Subtype.val`, while a GNN given as an
input to an algorithm takes `α` a fixed family of activation names, such as `StdActivation`
(truncated ReLU and ReLU) with `σ = StdActivation.eval`.

Source: M. Benedikt, C.-H. Lu, B. Motik and T. Tan, *Decidability of Graph Neural Networks via
Logical Characterizations*, ICALP 2024, LIPIcs 297, Art. 127; M. Benedikt, C.-H. Lu and T. Tan,
ACM Trans. Comput. Logic 27(2) (2026); arXiv:2404.18151v4, Section 3 (Preliminaries).
-/

@[expose] public section

namespace Cslib.MachineLearning.AggregateCombineGNN

open Matrix

/-- An `n`-graph on the vertex type `V`: a directed graph, self-loops allowed, together with `n`
vertex colors `U_c ⊆ V`. The source's vertex set is nonempty and finite; this is imposed by
`[Fintype V]` and `[Nonempty V]` where it is used. -/
structure NGraph (n : ℕ) (V : Type*) extends Digraph V where
  /-- The vertices of color `c`. -/
  color : Fin n → Set V

/-- A function `σ : ℚ → ℚ` is computable if some computable function on (numerator,
denominator) pairs maps the reduced form of each `q` to the reduced form of `σ q`. -/
def IsComputableRat (σ : ℚ → ℚ) : Prop :=
  ∃ f : ℤ × ℕ → ℤ × ℕ, Computable f ∧ ∀ q : ℚ, f (q.num, q.den) = ((σ q).num, (σ q).den)

/-- Computable activation functions `ℚ → ℚ`, the activations of the source's `n`-GNNs. -/
abbrev ComputableActivation : Type := {σ : ℚ → ℚ // IsComputableRat σ}

/-- The truncated ReLU `x ↦ min (max x 0) 1`, an eventually constant activation. -/
def truncatedReLU (x : ℚ) : ℚ :=
  min (max x 0) 1

/-- The (unbounded) ReLU `x ↦ max x 0`. -/
def relu (x : ℚ) : ℚ :=
  max x 0

/-- The two names `truncatedReLU` (truncated ReLU) and `relu` (ReLU) of the activation functions
of interest, a fixed family from which the activations of a GNN given as an input to an
algorithm are taken. -/
inductive StdActivation : Type
  /-- The truncated ReLU. -/
  | truncatedReLU
  /-- The ReLU. -/
  | relu
  deriving DecidableEq

/-- The activation function named by a `StdActivation`. -/
def StdActivation.eval : StdActivation → ℚ → ℚ
  | .truncatedReLU => AggregateCombineGNN.truncatedReLU
  | .relu => AggregateCombineGNN.relu

/-- An `n`-GNN whose activations are named by elements of `α`: `L ≥ 1` layers, dimensions
`dim 0 = n` and `dim ℓ > 0` (so `n ≥ 1`), and for each layer an activation name and rational
matrices `C`, `Aout`, `Ain`, `R` of size `d_ℓ × d_{ℓ-1}` and a bias `b ∈ ℚ^{d_ℓ}`. With `α` a
fixed family of names, this is the data of a GNN given as an input to an algorithm. -/
structure GNN (α : Type*) (n : ℕ) where
  /-- The number of layers. -/
  L : ℕ
  /-- There is at least one layer. -/
  one_le_L : 1 ≤ L
  /-- The dimensions `d₀, …, d_L`. -/
  dim : Fin (L + 1) → ℕ
  /-- The input dimension is the number of colors, `d₀ = n`. -/
  dim_zero : dim 0 = n
  /-- All dimensions are positive. -/
  dim_pos : ∀ k, 0 < dim k
  /-- The activation of each layer. -/
  act : Fin L → α
  /-- The self matrices `C_ℓ`. -/
  C : (ℓ : Fin L) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℚ
  /-- The out-neighbor aggregation matrices `A_{ℓ,out}`. -/
  Aout : (ℓ : Fin L) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℚ
  /-- The in-neighbor aggregation matrices `A_{ℓ,in}`. -/
  Ain : (ℓ : Fin L) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℚ
  /-- The global readout matrices `R_ℓ`. -/
  R : (ℓ : Fin L) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℚ
  /-- The bias vectors `b_ℓ`. -/
  b : (ℓ : Fin L) → Fin (dim ℓ.succ) → ℚ

/-- Rename the activations of a GNN along `f`; for instance, a GNN over a fixed family of
activation names determines a source `n`-GNN along a map sending each name to its
(computable) activation in `ComputableActivation`. -/
def GNN.mapAct {α β : Type*} {n : ℕ} (f : α → β) (N : GNN α n) : GNN β n :=
  { N with act := f ∘ N.act }

open scoped Classical in
/-- The semantics of aggregate-combine `n`-GNNs whose activations are named by `α` and
evaluated by `σ : α → ℚ → ℚ`, as data with its defining equations: an `n`-graph is undirected
iff its edges are symmetric; `ξ^{(0)}(v)` is the 0/1 color indicator vector of `v`;
`ξ^{(ℓ)}(v) = σ_ℓ(C_ℓ ξ^{(ℓ-1)}(v) + A_{ℓ,out} ∑_{(v,u) ∈ E} ξ^{(ℓ-1)}(u) +
A_{ℓ,in} ∑_{(u,v) ∈ E} ξ^{(ℓ-1)}(u) + R_ℓ ∑_{u ∈ V} ξ^{(ℓ-1)}(u) + b_ℓ)`, where `σ_ℓ` is `σ` of
the activation name of layer `ℓ`, applied entrywise; `N` accepts `(G, v)` iff the first entry of
`ξ^{(L)}(v)` is at least `1/2`; `N` is local iff all `R_ℓ = 0`, outgoing-only iff all
`A_{ℓ,in} = 0`, satisfiable iff it accepts some `(G, v)`, and universally satisfiable iff for
some `G` it accepts every `(G, v)`. Graphs range over `n`-graphs on finite vertex types
`V : Type`; (universal) satisfiability ranges over nonempty finite ones.
An empty sum (no out- or in-neighbors) is the zero vector. -/
structure Semantics (α : Type*) (σ : α → ℚ → ℚ) where
  /-- Undirectedness of an `n`-graph. -/
  isUndirected : ∀ {n : ℕ} {V : Type}, NGraph n V → Prop
  /-- An `n`-graph is undirected iff its edge relation is symmetric. -/
  isUndirected_iff : ∀ {n : ℕ} {V : Type} (G : NGraph n V),
    isUndirected G ↔ ∀ u v, G.Adj u v → G.Adj v u
  /-- The features `ξ^{(k)}(v) ∈ ℚ^{d_k}`, `0 ≤ k ≤ L`, of `N` on `G`. -/
  features : ∀ {n : ℕ} (N : GNN α n) {V : Type} [Fintype V], NGraph n V →
    (k : Fin (N.L + 1)) → V → Fin (N.dim k) → ℚ
  /-- `ξ^{(0)}(v)` is the 0/1 indicator vector of the colors of `v`. -/
  features_zero : ∀ {n : ℕ} (N : GNN α n) {V : Type} [Fintype V] (G : NGraph n V) (v : V)
    (c : Fin (N.dim 0)),
    features N G 0 v c = if v ∈ G.color (Fin.cast N.dim_zero c) then 1 else 0
  /-- `ξ^{(ℓ)}(v) = σ_ℓ(C_ℓ ξ^{(ℓ-1)}(v) + A_{ℓ,out} ∑_{(v,u) ∈ E} ξ^{(ℓ-1)}(u)
  + A_{ℓ,in} ∑_{(u,v) ∈ E} ξ^{(ℓ-1)}(u) + R_ℓ ∑_{u ∈ V} ξ^{(ℓ-1)}(u) + b_ℓ)`, with `σ_ℓ`
  applied entrywise. -/
  features_succ : ∀ {n : ℕ} (N : GNN α n) {V : Type} [Fintype V] (G : NGraph n V)
    (ℓ : Fin N.L) (v : V) (i : Fin (N.dim ℓ.succ)),
    features N G ℓ.succ v i = σ (N.act ℓ)
      ((N.C ℓ *ᵥ features N G ℓ.castSucc v +
        N.Aout ℓ *ᵥ (∑ u with G.Adj v u, features N G ℓ.castSucc u) +
        N.Ain ℓ *ᵥ (∑ u with G.Adj u v, features N G ℓ.castSucc u) +
        N.R ℓ *ᵥ (∑ u, features N G ℓ.castSucc u) + N.b ℓ) i)
  /-- Acceptance of `(G, v)` by `N`. -/
  accepts : ∀ {n : ℕ}, GNN α n → ∀ {V : Type} [Fintype V], NGraph n V → V → Prop
  /-- `N` accepts `(G, v)` iff the first entry of `ξ^{(L)}(v)` is at least `1/2`. -/
  accepts_iff : ∀ {n : ℕ} (N : GNN α n) {V : Type} [Fintype V] (G : NGraph n V) (v : V),
    accepts N G v ↔ (1 / 2 : ℚ) ≤ features N G (Fin.last N.L) v ⟨0, N.dim_pos _⟩
  /-- Locality of a GNN. -/
  isLocal : ∀ {n : ℕ}, GNN α n → Prop
  /-- A GNN is local iff every `R_ℓ` is zero (no global readout). -/
  isLocal_iff : ∀ {n : ℕ} (N : GNN α n), isLocal N ↔ ∀ ℓ, N.R ℓ = 0
  /-- Being outgoing-only. -/
  isOutgoingOnly : ∀ {n : ℕ}, GNN α n → Prop
  /-- A GNN is outgoing-only iff every `A_{ℓ,in}` is zero. -/
  isOutgoingOnly_iff : ∀ {n : ℕ} (N : GNN α n), isOutgoingOnly N ↔ ∀ ℓ, N.Ain ℓ = 0
  /-- Satisfiability of a GNN. -/
  satisfiable : ∀ {n : ℕ}, GNN α n → Prop
  /-- `N` is satisfiable iff it accepts `(G, v)` for some `n`-graph `G` on a nonempty finite
  vertex type and some vertex `v`. -/
  satisfiable_iff : ∀ {n : ℕ} (N : GNN α n), satisfiable N ↔
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : NGraph n W) (v : W), accepts N G v
  /-- Universal satisfiability of a GNN. -/
  universallySatisfiable : ∀ {n : ℕ}, GNN α n → Prop
  /-- `N` is universally satisfiable iff for some `n`-graph `G` on a nonempty finite vertex
  type it accepts `(G, v)` for every vertex `v`. -/
  universallySatisfiable_iff : ∀ {n : ℕ} (N : GNN α n), universallySatisfiable N ↔
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : NGraph n W), ∀ v, accepts N G v

/-- A rational number as its (numerator, denominator) pair. -/
def ratCode (q : ℚ) : ℤ × ℕ :=
  (q.num, q.den)

/-- The entries of a rational matrix, row by row. -/
def matrixCode {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℚ) : List (ℤ × ℕ) :=
  (List.ofFn fun i => List.ofFn fun j => ratCode (M i j)).flatten

/-- The description of a GNN over activation names `ι` as an input to an algorithm: `n`, `L`,
the dimensions, the activation names, and for each layer the entries of `C_ℓ`, `A_{ℓ,out}`,
`A_{ℓ,in}`, `R_ℓ` and `b_ℓ` as (numerator, denominator) pairs. -/
def description {ι : Type*} (N : Σ n, GNN ι n) :
    ℕ × ℕ × List ℕ × List ι × List (ℤ × ℕ) :=
  (N.1, N.2.L, List.ofFn N.2.dim, List.ofFn N.2.act,
    (List.ofFn fun ℓ => matrixCode (N.2.C ℓ) ++ matrixCode (N.2.Aout ℓ) ++
      matrixCode (N.2.Ain ℓ) ++ matrixCode (N.2.R ℓ) ++ List.ofFn (fun i => ratCode (N.2.b ℓ i))
      ).flatten)

end Cslib.MachineLearning.AggregateCombineGNN

end

public section

namespace Cslib.MachineLearning.AggregateCombineGNN

open Matrix

open Classical in
private noncomputable def evalFeatures {α : Type*} (σ : α → ℚ → ℚ) {n : ℕ} (N : GNN α n)
    {V : Type} [Fintype V] (G : NGraph n V) : (k : Fin (N.L + 1)) → V → Fin (N.dim k) → ℚ :=
  Fin.induction (fun v c => if v ∈ G.color (Fin.cast N.dim_zero c) then 1 else 0)
    (fun ℓ prev v i => σ (N.act ℓ)
      ((N.C ℓ *ᵥ prev v + N.Aout ℓ *ᵥ (∑ u with G.Adj v u, prev u) +
        N.Ain ℓ *ᵥ (∑ u with G.Adj u v, prev u) + N.R ℓ *ᵥ (∑ u, prev u) + N.b ℓ) i))


/-- **Aggregate-combine graph neural networks** (Benedikt, Lu, Motik and Tan, *Decidability of
Graph Neural Networks via Logical Characterizations*, ICALP 2024; Benedikt, Lu and Tan, ACM TOCL
27(2), 2026; arXiv:2404.18151v4, Section 3). Wanted: the semantics of `n`-GNNs (`GNN α n`)
with activations named by `α` and evaluated by `σ`, on `n`-graphs (`NGraph n V`, directed with
self-loops, `n` vertex colors, finite vertex type, nonempty for satisfiability): an `n`-graph is
undirected iff its edges are symmetric; `ξ^{(0)}(v)` is the 0/1 color indicator vector of `v`;
`ξ^{(ℓ)}(v) = σ_ℓ(C_ℓ ξ^{(ℓ-1)}(v) + A_{ℓ,out} ∑_{(v,u) ∈ E} ξ^{(ℓ-1)}(u) +
A_{ℓ,in} ∑_{(u,v) ∈ E} ξ^{(ℓ-1)}(u) + R_ℓ ∑_{u ∈ V} ξ^{(ℓ-1)}(u) + b_ℓ)` entrywise, with empty
sums zero; `N` accepts `(G, v)` iff the first entry of `ξ^{(L)}(v)` is at least `1/2`; `N` is
local iff all `R_ℓ = 0`, outgoing-only iff all `A_{ℓ,in} = 0`, satisfiable iff it accepts some
`(G, v)`, and universally satisfiable iff for some `G` it accepts every `(G, v)`.

The source's `n`-GNNs, with computable activations, are the instance
`aggregateCombineSemantics ComputableActivation Subtype.val`; GNNs given as inputs to an
algorithm with truncated ReLU or ReLU activations are the instance
`aggregateCombineSemantics StdActivation StdActivation.eval`. -/
noncomputable def aggregateCombineSemantics (α : Type*) (σ : α → ℚ → ℚ) : Semantics α σ := by
  classical
  let acc {n} (N : GNN α n) {V : Type} [Fintype V] (G : NGraph n V) (v : V) : Prop :=
    (1 / 2 : ℚ) ≤ evalFeatures σ N G (Fin.last N.L) v ⟨0, N.dim_pos _⟩
  exact {
    isUndirected := fun G => ∀ u v, G.Adj u v → G.Adj v u
    isUndirected_iff := fun _ => Iff.rfl
    features := evalFeatures σ
    features_zero := by intros; rfl
    features_succ := by intros; rfl
    accepts := acc
    accepts_iff := by intros; rfl
    isLocal := fun N => ∀ ℓ, N.R ℓ = 0
    isLocal_iff := fun _ => Iff.rfl
    isOutgoingOnly := fun N => ∀ ℓ, N.Ain ℓ = 0
    isOutgoingOnly_iff := fun _ => Iff.rfl
    satisfiable := fun N => ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : NGraph _ W)
      (v : W), acc N G v
    satisfiable_iff := fun _ => Iff.rfl
    universallySatisfiable := fun N => ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W)
      (G : NGraph _ W), ∀ v, acc N G v
    universallySatisfiable_iff := fun _ => Iff.rfl }

open Classical in
/-- **Layer features from directed class counts.** On a finite class set, start from the
class colors. Weight each previous class feature by its outgoing or incoming neighbor count,
or by its total population for the global readout, before applying the corresponding matrix.

Sources:
- Benedikt, Lu and Tan, [§3, Definitions 3.1–3.6, pp. 3–5](https://arxiv.org/pdf/2404.18151v4#page=3),
  give the directed vertex semantics.
- Bollen, Steegmans, Van den Bussche and Vansummeren, [Proposition 3.3, Definition 3.6
  and Proposition 3.8, pp. 4–5](https://arxiv.org/pdf/2304.14793v1#page=5), compute on representatives using directed
  incoming-edge multiplicities and preserve vertex representations.
- Rossi et al., [Appendix D.1, (9), and proof of Theorem D.7, pp. 16–18](https://arxiv.org/pdf/2305.10498v3#page=16),
  use separate incoming and outgoing multisets in directed color refinement. The upper-bound
  induction needs no injectivity of network aggregation or combination, only an injective
  refinement relabelling.
- Morris et al., [Theorem 1, p. 4 and proof, p. 10](https://arxiv.org/pdf/1810.02244#page=10), give the undirected
  neighbor-multiset predecessor. The displayed recurrence groups the directed vertex sums by
  both count tables and the global
  sum by class cardinalities. -/
noncomputable def classFeatures {α : Type*} (σ : α → ℚ → ℚ) {n : ℕ} (N : GNN α n)
    {B : Type*} [Fintype B] (colors : Fin n → Set B) (size : B → ℕ) (out inc : B → B → ℕ) :
    (k : Fin (N.L + 1)) → B → Fin (N.dim k) → ℚ :=
  Fin.induction (fun a c => if a ∈ colors (Fin.cast N.dim_zero c) then 1 else 0)
    (fun ℓ prev a i => σ (N.act ℓ)
      ((N.C ℓ *ᵥ prev a + N.Aout ℓ *ᵥ (∑ b, out a b • prev b) +
        N.Ain ℓ *ᵥ (∑ b, inc a b • prev b) + N.R ℓ *ᵥ (∑ b, size b • prev b) + N.b ℓ) i))

private theorem sum_by_class {V B F : Type*} [Fintype B] [AddCommMonoid F] [DecidableEq B]
    (S : Finset V) (cls : V → B) (f : B → F) (m : B → ℕ)
    (counts : ∀ b, (S.filter (fun u => cls u = b)).card = m b) :
    (∑ u ∈ S, f (cls u)) = ∑ b, m b • f b := by
  simpa only [Finset.sum_const, counts] using (Finset.sum_fiberwise' S cls f).symm

open Classical in
/-- **Directed equitable classes give exact features at every layer.** Suppose colors and the
numbers of outgoing and incoming neighbors in each class depend only on a vertex's class.
Then its feature vector equals the class recurrence using these two count tables and class
sizes, for arbitrary depth, matrices and activations. In particular the global readout uses
sizes, not just the set of represented classes. Empty classes and self-loops are allowed.

Sources:
- Benedikt, Lu and Tan, [§3, Definitions 3.1–3.6, pp. 3–5](https://arxiv.org/pdf/2404.18151v4#page=3),
  give the directed vertex semantics.
- Bollen, Steegmans, Van den Bussche and Vansummeren, [Proposition 3.3, Definition 3.6
  and Proposition 3.8, pp. 4–5](https://arxiv.org/pdf/2304.14793v1#page=5), compute on representatives using directed
  incoming-edge multiplicities and preserve vertex representations.
- Rossi et al., [Appendix D.1, (9), and proof of Theorem D.7, pp. 16–18](https://arxiv.org/pdf/2305.10498v3#page=16),
  use separate incoming and outgoing multisets in directed color refinement. The upper-bound
  induction needs no injectivity of network aggregation or combination, only an injective
  refinement relabelling.
- Morris et al., [Theorem 1, p. 4 and proof, p. 10](https://arxiv.org/pdf/1810.02244#page=10), give the undirected
  neighbor-multiset predecessor. The equality here groups both directed count tables and
  weights the global readout by class
  sizes at every layer. -/
theorem features_eq_classFeatures {α : Type*} {σ : α → ℚ → ℚ} (S : Semantics α σ)
    {n : ℕ} (N : GNN α n) {V B : Type} [Fintype V] [Fintype B] (G : NGraph n V) (cls : V → B)
    (colors : Fin n → Set B) (size : B → ℕ) (out inc : B → B → ℕ)
    (hc : ∀ v c, v ∈ G.color c ↔ cls v ∈ colors c)
    (hs : ∀ b, (Finset.univ.filter (fun u => cls u = b)).card = size b)
    (ho : ∀ v b, ((Finset.univ.filter (G.Adj v)).filter (fun u => cls u = b)).card = out (cls v) b)
    (hi : ∀ v b, ((Finset.univ.filter (fun u => G.Adj u v)).filter (fun u => cls u = b)).card =
      inc (cls v) b) (k : Fin (N.L + 1)) (v : V) :
    S.features N G k v = classFeatures σ N colors size out inc k (cls v) := by
  induction k using Fin.induction generalizing v with
  | zero =>
    funext c
    rw [S.features_zero, hc]
    rfl
  | succ ℓ ih =>
    funext i
    rw [S.features_succ, classFeatures, Fin.induction_succ]
    let F := classFeatures σ N colors size out inc ℓ.castSucc
    have self (u : V) : S.features N G ℓ.castSucc u = F (cls u) := ih u
    simp_rw [self]
    rw [sum_by_class _ cls F _ (ho v), sum_by_class _ cls F _ (hi v),
      sum_by_class Finset.univ cls F _ hs]
    rfl

open Classical in
/-- **Uniformly colored regular digraphs with matching counts have identical features.** If
all vertices have the same initial color pattern and both graphs have the same order,
outdegree and indegree, then each layer gives the same feature vector at any two vertices
across the graphs, hence the same acceptance decision. The graphs need not be isomorphic.

Sources:
- Benedikt, Lu and Tan, [§3, Definitions 3.1–3.6, pp. 3–5](https://arxiv.org/pdf/2404.18151v4#page=3),
  give the directed vertex semantics.
- Bollen, Steegmans, Van den Bussche and Vansummeren, [Proposition 3.3, Definition 3.6
  and Proposition 3.8, pp. 4–5](https://arxiv.org/pdf/2304.14793v1#page=5), compute on representatives using directed
  incoming-edge multiplicities and preserve vertex representations.
- Rossi et al., [Appendix D.1, (9), and proof of Theorem D.7, pp. 16–18](https://arxiv.org/pdf/2305.10498v3#page=16),
  use separate incoming and outgoing multisets in directed color refinement. The upper-bound
  induction needs no injectivity of network aggregation or combination, only an injective
  refinement relabelling.
- Morris et al., [Theorem 1, p. 4 and proof, p. 10](https://arxiv.org/pdf/1810.02244#page=10), give the undirected
  neighbor-multiset predecessor. The one-class calculation gives the conclusion here: the two
  count tables are the common
  degrees and the global readout uses the common vertex count. -/
theorem regular_features_and_acceptance {α : Type*} {σ : α → ℚ → ℚ} (S : Semantics α σ)
    {n : ℕ} (N : GNN α n) {V W : Type} [Fintype V] [Fintype W] (G : NGraph n V) (H : NGraph n W)
    (hcard : Fintype.card V = Fintype.card W) (active : Set (Fin n)) (dout din : ℕ)
    (cg : ∀ v c, v ∈ G.color c ↔ c ∈ active) (ch : ∀ w c, w ∈ H.color c ↔ c ∈ active)
    (og : ∀ v, (Finset.univ.filter (G.Adj v)).card = dout)
    (oh : ∀ w, (Finset.univ.filter (H.Adj w)).card = dout)
    (ig : ∀ v, (Finset.univ.filter (fun u => G.Adj u v)).card = din)
    (ih : ∀ w, (Finset.univ.filter (fun u => H.Adj u w)).card = din) (v : V) (w : W) :
    (∀ k, S.features N G k v = S.features N H k w) ∧ (S.accepts N G v ↔ S.accepts N H w) := by
  let c (i : Fin n) : Set Unit := { _u : Unit | i ∈ active }
  have g := features_eq_classFeatures S N G (fun _ => ()) c (fun _ => Fintype.card V)
    (fun _ _ => dout) (fun _ _ => din) cg (by simp) (by simpa using og) (by simpa using ig)
  have h := features_eq_classFeatures S N H (fun _ => ()) c (fun _ => Fintype.card W)
    (fun _ _ => dout) (fun _ _ => din) ch (by simp) (by simpa using oh) (by simpa using ih)
  have eq (k) := (g k v).trans (by simpa [hcard] using (h k w).symm)
  exact ⟨eq, by rw [S.accepts_iff, S.accepts_iff, eq]⟩

end Cslib.MachineLearning.AggregateCombineGNN

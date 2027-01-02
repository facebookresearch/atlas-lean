/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
import MathlibExt.Combinatorics.Order.WeightedDilworth
public import Mathlib.Algebra.Polynomial.Eval.Defs
import MathlibExt.Combinatorics.Poset.OrderPolynomialReciprocity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Stanley's chromatic reciprocity

A proper coloring points each edge towards its larger color. For a fixed acyclic orientation,
strict colorings are exactly the strictly increasing maps from its reachability poset. Apply
order-polynomial reciprocity separately to these posets and sum. The polynomial is specified
by its positive evaluations: the result does not depend on a particular construction of it.
-/

namespace SimpleGraph

open Polynomial Relation Finset
open MathlibExt.Combinatorics.Poset.OrderPolynomial
open MathlibExt.Combinatorics.Poset.OrderPolynomialWanted (orderPolynomial_reciprocity)

variable {V : Type*} (G : SimpleGraph V)

/-- **Acyclic orientations.** Choose exactly one direction on each edge, no directions on
nonedges, and exclude every nonempty closed directed walk. Different choices of direction
are counted separately even if related by a graph automorphism.

Source: O. Bernardi and P. Nadeau, *Combinatorial reciprocity for the chromatic polynomial
and the chromatic symmetric function*, [§1 and §4.1, pp. 1 and 7](https://arxiv.org/pdf/1904.01262#page=7),
for acyclic orientations of the labeled graph. -/
@[expose] public def AcyclicOrientation :=
  {D : Digraph V // G.IsOrientation D.Adj ∧ D.IsAcyclic}

private abbrev Strict (o : G.AcyclicOrientation) (q : ℕ) :=
  {f : V → Fin q // ∀ ⦃x y⦄, o.val.Adj x y → f x < f y}

/-- **Weakly compatible orientation–coloring pairs.** Pair an acyclic orientation with a
map to $q$ ordered colors which never decreases along its arcs. Neighbors of equal color
are allowed: both their color and their edge direction are part of the counted object.

Source: O. Bernardi and P. Nadeau, *Combinatorial reciprocity for the chromatic polynomial
and the chromatic symmetric function*, [§4.1, Proposition 4.1, p. 7](https://arxiv.org/pdf/1904.01262#page=7),
for colorings without descents in an acyclic orientation. -/
@[expose] public def CompatibleColoringPairs (q : ℕ) :=
  Σ o : G.AcyclicOrientation, {f : V → Fin q // ∀ ⦃x y⦄, o.val.Adj x y → f x ≤ f y}

variable {G}

private lemma along {α : Type*} [Preorder α] {R : V → V → Prop} {f : V → α}
    (inc : ∀ ⦃x y⦄, R x y → f x < f y) {x y : V} (p : TransGen R x y) : f x < f y := by
  simpa only [transGen_eq_self] using TransGen.lift (p := (· < ·)) f (fun _ _ h => inc h) x y p

private def orient {q : ℕ} (c : G.Coloring (Fin q)) : G.AcyclicOrientation := by
  let D : Digraph V := ⟨fun x y => G.Adj x y ∧ c x < c y⟩
  refine ⟨D, ⟨fun _ _ h => h.1, fun x y adj => ?_⟩, fun x p => ?_⟩
  · rcases lt_or_gt_of_ne (c.valid adj) with h | h
    · exact Or.inl ⟨⟨adj, h⟩, fun r => h.asymm r.2⟩
    · exact Or.inr ⟨⟨adj.symm, h⟩, fun r => h.asymm r.2⟩
  · exact (along (R := D.Adj) (f := c) (fun {_ _} h => h.2) p).false

private def toColor {o : G.AcyclicOrientation} {q : ℕ} (f : Strict G o q) : G.Coloring (Fin q) :=
  Coloring.mk f.val fun {x y} adj => (o.prop.1.2 x y adj).elim
    (fun h => (f.prop h.1).ne) (fun h => (f.prop h.1).ne')

private lemma induced_eq {o : G.AcyclicOrientation} {q : ℕ} (f : Strict G o q) :
    orient (toColor f) = o := by
  apply Subtype.ext; ext x y; change (G.Adj x y ∧ f.val x < f.val y) ↔ o.val.Adj x y
  constructor
  · intro ⟨adj, lt⟩; obtain h | h := o.prop.1.2 x y adj
    · exact h.1
    · exact (lt.asymm (f.prop h.1)).elim
  · exact fun h => ⟨o.prop.1.1 _ _ h, f.prop h⟩

/-- **A proper coloring determines one compatible acyclic orientation.** When the assigned
colors differ across every edge, orienting from the smaller to the larger color is the only
way to avoid descents, and the resulting orientation has no directed cycle.

Source: O. Bernardi and P. Nadeau, *Combinatorial reciprocity for the chromatic polynomial
and the chromatic symmetric function*, [§4.1, after Proposition 4.1, pp. 7–8](https://arxiv.org/pdf/1904.01262#page=7),
for forcing the directions between distinct color classes. The same argument applies to
infinite graphs; the paper states its results for finite graphs. -/
public theorem card_compatible_orientations_of_proper {q : ℕ} (c : G.Coloring (Fin q)) :
    Nat.card {o : G.AcyclicOrientation // ∀ ⦃x y⦄, o.val.Adj x y → c x ≤ c y} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨orient c, fun {_ _} h => h.2.le⟩, fun o => ?_⟩
  apply Subtype.ext
  let f : Strict G o.val q := ⟨c, fun {x y} h =>
    lt_of_le_of_ne (o.prop h) (c.valid (o.val.prop.1.1 x y h))⟩
  exact (induced_eq f).symm

private def strictEquiv (q : ℕ) :
    G.Coloring (Fin q) ≃ Σ o : G.AcyclicOrientation, Strict G o q where
  toFun c := ⟨orient c, ⟨c, fun {_ _} h => h.2⟩⟩
  invFun p := toColor p.2
  left_inv _ := rfl
  right_inv := fun ⟨o, f⟩ => by
    apply Sigma.ext (induced_eq f)
    apply (Subtype.heq_iff_coe_eq _).mpr
    · rfl
    · intro x; dsimp only; rw [induced_eq f]

private lemma local_polynomial [Fintype V] (o : G.AcyclicOrientation) : ∃ P : ℚ[X],
    (∀ q : ℕ, P.eval (q : ℚ) = Nat.card {f : V → Fin q // ∀ ⦃x y⦄, o.val.Adj x y → f x ≤ f y}) ∧
    ∀ q : ℕ, (-1 : ℚ) ^ Fintype.card V * P.eval (-(q : ℚ)) = Nat.card (Strict G o q) := by
  let := WeightedDilworth.reachabilityOrder o.val.Adj o.prop.2
  obtain ⟨P, weak, strict⟩ := orderPolynomial_reciprocity V
  refine ⟨P, fun q => (weak q).trans ?_, fun q => (strict q).trans ?_⟩
  · congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
    intro f; constructor
    · exact fun m x y h => m (show x ≤ y from ReflTransGen.single h)
    · intro h x y p
      simpa only [reflTransGen_eq_self] using
        ReflTransGen.lift (p := (· ≤ ·)) f (fun _ _ step => h step) x y p
  · congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
    intro f; constructor
    · intro m x y h
      exact m (show x < y from lt_of_le_not_ge (.single h) (fun back =>
        o.prop.2 x ((TransGen.single h).trans_left back)))
    · intro h x y lt
      exact along h ((reflTransGen_iff_eq_or_transGen.mp lt.le).resolve_left
        (fun eq => lt.ne eq.symm))

public instance instFiniteAcyclicOrientation [Finite V] : Finite G.AcyclicOrientation := by
  classical
  let := Fintype.ofFinite V
  change Finite {D : Digraph V // _}; infer_instance

/-- **A single polynomial counts proper colorings and reciprocally counts weak pairs.**
Let $G$ be a simple graph on a finite vertex type $V$. There is a polynomial $R$ with rational
coefficients such that, for every nonnegative integer $m$, $R(m)$ is the number of proper
colorings of $G$ with colors in `Fin m`, and, for every nonnegative integer $q$,
$(-1)^{|V|}R(-q)$ is the number of pairs of an acyclic orientation of $G$ and a map
$V\to$ `Fin q` that never decreases along its arcs. Both statements include $0$.

Source: O. Bernardi and P. Nadeau, *Combinatorial reciprocity for the chromatic polynomial
and the chromatic symmetric function*, [§1 and §4.1, Proposition 4.1](https://arxiv.org/pdf/1904.01262#page=7),
for the chromatic polynomial and Stanley's reciprocal counting rule. -/
public theorem exists_chromatic_reciprocal_polynomial [Fintype V] (G : SimpleGraph V) :
    ∃ R : ℚ[X], (∀ m : ℕ, R.eval (m : ℚ) = Nat.card (G.Coloring (Fin m))) ∧
      ∀ q : ℕ, (-1 : ℚ) ^ Fintype.card V * R.eval (-(q : ℚ)) =
        Nat.card (G.CompatibleColoringPairs q) := by
  classical
  let := Fintype.ofFinite G.AcyclicOrientation
  choose Q weak strict using (fun o : G.AcyclicOrientation => local_polynomial o)
  let W := ∑ o : G.AcyclicOrientation, Q o
  let sign := (-1 : ℚ) ^ Fintype.card V
  have square : sign * sign = 1 := by simp [sign, ← mul_pow]
  have reflected (m : ℕ) : sign * W.eval (-(m : ℚ)) = Nat.card (G.Coloring (Fin m)) := by
    rw [Nat.card_congr (strictEquiv m), Nat.card_sigma, Nat.cast_sum]
    simp only [W, eval_finsetSum, Finset.mul_sum]; exact sum_congr rfl (fun o _ => strict o m)
  have direct (m : ℕ) : W.eval (m : ℚ) = Nat.card (G.CompatibleColoringPairs m) := by
    change (∑ o : G.AcyclicOrientation, Q o).eval _ = (Nat.card (Σ o : G.AcyclicOrientation, _) : ℚ)
    rw [eval_finsetSum, Nat.card_sigma, Nat.cast_sum]; exact sum_congr rfl (fun o _ => weak o m)
  refine ⟨C sign * W.comp (-X), ?_, ?_⟩
  · intro m; rw [eval_mul, eval_C, eval_comp, eval_neg, eval_X, reflected]
  · intro m; change sign * _ = _
    rw [eval_mul, eval_C, eval_comp, eval_neg, eval_X, neg_neg, ← mul_assoc, square,
      one_mul, direct]

/-- **Stanley's chromatic reciprocity theorem.** Let $G$ be a simple graph on a finite vertex
type $V$ with $n$ vertices, and let $P$ be any polynomial with integer coefficients such that,
for every positive integer $m$, $P(m)$ is the number of proper colorings of $G$ with colors in
`Fin m`. Then for every nonnegative integer $q$, zero included, $(-1)^nP(-q)$ is the number of
pairs of an acyclic orientation of $G$ and a map $V\to$ `Fin q` that never decreases along
its arcs. The latter map need not be a proper coloring.

Sources:
- R. P. Stanley, *Acyclic orientations of graphs* (1973),
  [Theorem 1.2, p. 906 of the 2006 reprint](https://math.mit.edu/~rstan/pubs/pubfiles/18.pdf#page=2).
  Stanley uses colors nonincreasing along arcs, the opposite orientation convention.
- O. Bernardi and P. Nadeau, *Combinatorial reciprocity for the chromatic polynomial and the
  chromatic symmetric function*, [§4.1, Proposition 4.1, p. 7](https://arxiv.org/pdf/1904.01262#page=7),
  for the equivalent no-descent convention used here. -/
public theorem chromatic_reciprocity [Fintype V] (P : ℤ[X])
    (positive : ∀ m : ℕ, 0 < m → P.eval (m : ℤ) = Nat.card (G.Coloring (Fin m))) (q : ℕ) :
    (-1 : ℤ) ^ Fintype.card V * P.eval (-(q : ℤ)) = Nat.card (G.CompatibleColoringPairs q) := by
  obtain ⟨R, hr, neg⟩ := exists_chromatic_reciprocal_polynomial G
  let cast := Int.castRingHom ℚ
  have transfer (x : ℤ) : (P.map cast).eval (x : ℚ) = ((P.eval x : ℤ) : ℚ) :=
    eval_map_apply (p := P) cast x
  have eq : P.map cast = R := by
    apply eq_of_infinite_eval_eq
    have inj : Function.Injective (fun m : ℕ => ((m + 1 : ℕ) : ℚ)) :=
      fun _ _ h => Nat.succ.inj (Nat.cast_injective (R := ℚ) h)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨m, rfl⟩
    change (P.map cast).eval _ = R.eval _
    rw [hr]
    have pos := positive (m + 1) (Nat.succ_pos _)
    simpa only [← Int.cast_natCast (R := ℚ)] using
      (transfer ((m + 1 : ℕ) : ℤ)).trans (congrArg (fun t : ℤ => (t : ℚ)) pos)
  have val := neg q
  rw [← eq, ← Int.cast_natCast (R := ℚ) q, ← Int.cast_neg, transfer] at val
  exact_mod_cast val

/-- **Acyclic orientations from the chromatic polynomial at minus one.** Let $G$ be a simple
graph on a finite vertex type $V$, and let $P$ be any polynomial with integer coefficients
such that, for every positive integer $m$, $P(m)$ is the number of proper colorings of $G$
with colors in `Fin m`. Then $(-1)^{|V|}P(-1)$ is the number of acyclic orientations of $G$.

Source: O. Bernardi and P. Nadeau, *Combinatorial reciprocity for the chromatic polynomial
and the chromatic symmetric function*, [§4.1, Proposition 4.1, p. 7](https://arxiv.org/pdf/1904.01262#page=7),
for Stanley's Corollary 1.3 (1973). -/
public theorem chromatic_eval_neg_one [Fintype V] (P : ℤ[X])
    (positive : ∀ m : ℕ, 0 < m → P.eval (m : ℤ) = Nat.card (G.Coloring (Fin m))) :
    (-1 : ℤ) ^ Fintype.card V * P.eval (-1) = Nat.card G.AcyclicOrientation := by
  let e : G.CompatibleColoringPairs 1 ≃ G.AcyclicOrientation := {
    toFun := Sigma.fst
    invFun := fun o => ⟨o, ⟨fun _ => 0, fun {_ _} _ => le_rfl⟩⟩
    left_inv := fun ⟨o, f⟩ => congrArg (Sigma.mk o) (Subsingleton.elim _ _)
    right_inv := fun _ => rfl }
  simpa only [Nat.cast_one, Nat.card_congr e] using chromatic_reciprocity P positive 1

private abbrev Fiber {q : ℕ} (f : V → Fin q) :=
  {o : G.AcyclicOrientation // ∀ ⦃x y⦄, o.val.Adj x y → f x ≤ f y}

private abbrev block {q : ℕ} (f : V → Fin q) (i : Fin q) := G.induce {v | f v = i}

private def restrictFiber {q : ℕ} {f : V → Fin q} (o : Fiber (G := G) f) (i : Fin q) :
    (block (G := G) f i).AcyclicOrientation := by
  let D : Digraph {v // f v = i} := ⟨fun x y => o.val.val.Adj x.val y.val⟩
  refine ⟨D, ⟨fun _ _ h => o.val.prop.1.1 _ _ h, fun x y h => o.val.prop.1.2 x y h⟩, ?_⟩
  intro x path
  exact o.val.prop.2 x.val (TransGen.lift Subtype.val (fun _ _ h => h) x x path)

private abbrev blocks {q : ℕ} (f : V → Fin q) := ∀ i, (block (G := G) f i).AcyclicOrientation

private def combined {q : ℕ} {f : V → Fin q} (os : blocks (G := G) f) : Digraph V :=
  ⟨fun x y => G.Adj x y ∧ (f x < f y ∨ ∃ (i : Fin q) (hx : f x = i) (hy : f y = i),
    (os i).val.Adj ⟨x, hx⟩ ⟨y, hy⟩)⟩

private lemma sameArc {q : ℕ} {f : V → Fin q} (os : blocks (G := G) f) {x y : V} {i : Fin q}
    (hx : f x = i) (hy : f y = i) : (combined os).Adj x y ↔ (os i).val.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨_, lt | ⟨j, h, _, a⟩⟩
    · exact (lt.ne (hx.trans hy.symm)).elim
    · obtain rfl : j = i := h.symm.trans hx; exact a
  · intro h; exact ⟨(os i).prop.1.1 _ _ h, Or.inr ⟨i, hx, hy, h⟩⟩

private lemma combined_nondec {q : ℕ} {f : V → Fin q} {os : blocks (G := G) f} {x y}
    (h : (combined os).Adj x y) : f x ≤ f y := by
  obtain ⟨_, lt | ⟨_, hx, hy, _⟩⟩ := h
  · exact lt.le
  · exact (hx.trans hy.symm).le

-- A nonempty directed walk either increases the color strictly or stays in one block
-- and projects to a nonempty directed walk there. In particular, gluing creates no cycle.
private lemma liftWalk {q : ℕ} {f : V → Fin q} (os : blocks (G := G) f) {x y}
    (p : TransGen (combined os).Adj x y) : f x < f y ∨ ∃ (i : Fin q) (hx : f x = i) (hy : f y = i),
      TransGen (os i).val.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | single h =>
    obtain ⟨_, lt | ⟨i, hx, hy, edge⟩⟩ := h
    · exact Or.inl lt
    · exact Or.inr ⟨i, hx, hy, .single edge⟩
  | @tail z w _ last ih =>
    obtain lt | ⟨i, hx, hz, localPath⟩ := ih
    · exact Or.inl (lt.trans_le (combined_nondec last))
    · obtain ⟨_, lt | ⟨j, hz', hw, edge⟩⟩ := last
      · exact Or.inl ((hx.trans hz.symm).trans_lt lt)
      · have same : j = i := hz'.symm.trans hz
        cases same; exact Or.inr ⟨_, hx, hw, localPath.tail edge⟩

private def assemble {q : ℕ} {f : V → Fin q} (os : blocks (G := G) f) : Fiber (G := G) f := by
  refine ⟨⟨combined os, ⟨fun _ _ h => h.1, fun x y adj => ?_⟩, fun x p => ?_⟩,
    fun {_ _} h => combined_nondec h⟩
  · rcases lt_trichotomy (f x) (f y) with lt | eq | gt
    · exact Or.inl ⟨⟨adj, Or.inl lt⟩, fun h => lt.not_ge (combined_nondec h)⟩
    · have either := (os (f x)).prop.1.2 ⟨x, rfl⟩ ⟨y, eq.symm⟩ adj
      simpa only [sameArc os rfl eq.symm, sameArc os eq.symm rfl] using either
    · exact Or.inr ⟨⟨adj.symm, Or.inl gt⟩, fun h => gt.not_ge (combined_nondec h)⟩
  · obtain lt | ⟨i, hx, _, closed⟩ := liftWalk os p
    · exact lt.false
    · exact (os i).prop.2 ⟨x, hx⟩ closed

private def fiberEquiv {q : ℕ} (f : V → Fin q) : Fiber (G := G) f ≃ blocks (G := G) f where
  toFun := restrictFiber
  invFun := assemble
  left_inv o := by
    apply Subtype.ext; apply Subtype.ext; ext x y
    change (combined (restrictFiber o)).Adj x y ↔ o.val.val.Adj x y
    by_cases eq : f x = f y
    · exact sameArc _ rfl eq.symm
    constructor
    · rintro ⟨adj, lt | ⟨_, hx, hy, _⟩⟩
      · exact (o.val.prop.1.2 x y adj).resolve_right (fun h => lt.not_ge (o.prop h.1)) |>.1
      · exact (eq (hx.trans hy.symm)).elim
    · exact fun h => ⟨o.val.prop.1.1 x y h, Or.inl (lt_of_le_of_ne (o.prop h) eq)⟩
  right_inv os := by
    funext i; apply Subtype.ext; ext x y; exact sameArc os x.prop y.prop

/-- **Orientations compatible with a fixed coloring.** Let $G$ be a simple graph on any vertex
type $V$, finite or not, let $q$ be a nonnegative integer and let $f$ be a map from $V$ to the
ordered palette `Fin q`. The acyclic orientations of $G$ along whose arcs $f$ never decreases
are in bijection with the families, indexed by the colors $i$ in `Fin q`, of acyclic
orientations of the induced subgraphs of $G$ on the classes $f^{-1}(i)$.

Source: O. Bernardi and P. Nadeau, *Combinatorial reciprocity for the chromatic polynomial
and the chromatic symmetric function*, [§4.1, explanation after Proposition 4.1, pp. 7–8](https://arxiv.org/pdf/1904.01262#page=7),
for the color-class correspondence on finite graphs. The equivalence here does not require
the vertex set to be finite. -/
public def compatibleOrientationsEquiv {q : ℕ} (f : V → Fin q) :
    {o : G.AcyclicOrientation // ∀ ⦃x y⦄, o.val.Adj x y → f x ≤ f y} ≃
      ∀ i, (G.induce {v | f v = i}).AcyclicOrientation := fiberEquiv f

private def swapColor {q : ℕ} :
    G.CompatibleColoringPairs q ≃ Σ f : V → Fin q, Fiber (G := G) f where
  toFun := fun ⟨o, f, h⟩ => ⟨f, o, h⟩
  invFun := fun ⟨f, o, h⟩ => ⟨o, f, h⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- **Negative chromatic evaluations as a sum over color classes.** Let $G$ be a simple graph
on a finite vertex type $V$, and let $P$ be any polynomial with integer coefficients such that,
for every positive integer $m$, $P(m)$ is the number of proper colorings of $G$ with colors in
`Fin m`. Then for every nonnegative integer $q$, zero included, $(-1)^{|V|}P(-q)$ is the sum,
over all maps $f:V\to$ `Fin q`, of the product over the colors $i$ in `Fin q` of the number of
acyclic orientations of the induced subgraph of $G$ on $f^{-1}(i)$. A color unused by $f$ gives
the graph on no vertices, which has exactly one acyclic orientation, so it contributes a
factor of one.

Source: O. Bernardi and P. Nadeau, *Combinatorial reciprocity for the chromatic polynomial
and the chromatic symmetric function*, [Theorem 1.1, $i=0$, p. 1 and §4.1, p. 7](https://arxiv.org/pdf/1904.01262#page=1),
for the ordered color-class decomposition. -/
public theorem chromatic_reciprocity_color_classes [Fintype V] (P : ℤ[X])
    (positive : ∀ m : ℕ, 0 < m → P.eval (m : ℤ) = Nat.card (G.Coloring (Fin m))) (q : ℕ) :
    (-1 : ℤ) ^ Fintype.card V * P.eval (-(q : ℤ)) =
      ↑(∑ f : V → Fin q, ∏ i : Fin q, Nat.card (G.induce {v | f v = i}).AcyclicOrientation) := by
  classical
  rw [chromatic_reciprocity P positive, Nat.card_congr swapColor, Nat.card_sigma]
  congr 1; apply sum_congr rfl; intro f _
  rw [Nat.card_congr (fiberEquiv (G := G) f), Nat.card_pi]

end SimpleGraph

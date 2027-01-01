/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
public import MathlibExt.RingTheory.ToricIdeal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The CFN molecular clock polytope

An edge carries a strand precisely when the number of selected leaves below it is odd.
At a fork, two strands meet at a top, one strand passes to the parent, and no strand leaves
an unoccupied fork. Thus the two child edges determine both the root bit and the parent edge.
Distinct path systems need not give distinct top-vectors; the coordinates of the toric model
are indexed by the vectors, not by the systems.

For the vertex count, a realizable top-vector has a second possible boundary condition exactly
when a strand can exit the subtree. Keeping the two classes separate makes the count a
Fibonacci addition formula at each fork. For the inequality description, a frontier cuts out
a connected cluster and its lower neighbours. Its bound on outgoing strands makes it possible
to decompose each nonnegative integer solution for the dilation by `m` into `m` path systems.
Approximating real points by these normalized integer solutions proves the converse inclusion
in the convex hull. No ordering of the taxa or branch lengths is used.

Reference: J. I. Coons and S. Sullivant, *Toric Geometry of the Cavender–Farris–Neyman Model
with a Molecular Clock*, https://arxiv.org/abs/1805.04175v2. Numbering follows this version.
-/

@[expose] public section

namespace CFNMolecularClock

open BinaryTree

/-- The internal nodes of a finite rooted binary tree: there are none at a leaf; at a fork
`none` is its root and `some` indexes an internal node of its left or right subtree.

Sources: Coons–Sullivant, arXiv:1805.04175v2, §2 and Definition 3.11. -/
def Internal : BinaryTree Unit → Type
  | .nil => Empty
  | .node _ l r => Option (Internal l ⊕ Internal r)

/-- Enumerate the internal nodes of a finite rooted binary tree, including the root at a fork.

Sources: Coons–Sullivant, arXiv:1805.04175v2, §2. -/
instance instFintypeInternal : (t : BinaryTree Unit) → Fintype (Internal t)
  | .nil => inferInstanceAs (Fintype Empty)
  | .node _ l r =>
    let _ := instFintypeInternal l
    let _ := instFintypeInternal r
    inferInstanceAs (Fintype (Option (Internal l ⊕ Internal r)))

/-- Decide equality of internal positions in a finite rooted binary tree by child and position.

Sources: Coons–Sullivant, arXiv:1805.04175v2, §2; positional representation used here. -/
instance instDecidableEqInternal : (t : BinaryTree Unit) → DecidableEq (Internal t)
  | .nil => inferInstanceAs (DecidableEq Empty)
  | .node _ l r =>
    let _ := instDecidableEqInternal l
    let _ := instDecidableEqInternal r
    inferInstanceAs (DecidableEq (Option (Internal l ⊕ Internal r)))

/-- A bit vector `x` on internal nodes of a rooted binary subtree `t` is realized with outgoing
edge bit `p` if a path system marks exactly `x` and sends a strand to the parent iff `p`.
At a leaf either boundary bit is possible. At a fork, the parent bit is the exclusive-or
of the two child bits, and the fork is a top iff both are true. At the whole tree use `false`:
then all strands pair leaves and no strand exits the root.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definitions 3.9 and 3.11. -/
def Realizes : (t : BinaryTree Unit) → (Internal t → Bool) → Bool → Prop
  | .nil, _, _ => True
  | .node _ l r, x, p => ∃ a b : Bool, (a ^^ b) = p ∧ (a && b) = x none ∧
      Realizes l (fun i => x (some (.inl i))) a ∧ Realizes r (fun j => x (some (.inr j))) b

/-- The real indicator vector of a Boolean top-set: each marked coordinate is one and every
other coordinate is zero.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 3.11. -/
def indicator {ι : Type*} (x : ι → Bool) (i : ι) : ℝ := if x i then 1 else 0

/-- The CFN molecular clock polytope of a finite rooted binary tree `t` is the real convex hull
of the distinct top-vectors obtained from path systems with no strand leaving the root.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 4.1. -/
def polytope (t : BinaryTree Unit) : Set (Internal t → ℝ) :=
  convexHull ℝ (indicator '' {x | Realizes t x false})

/-- In the CFN molecular clock model on a finite rooted binary tree `t`, the column of a
realizable top-vector `x` has one in row `(v, x v)` for every internal node `v`, zero elsewhere.
Thus its monomial contains one parameter, including the zero-state parameter, for each node.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 3.14. -/
noncomputable def exponent (t : BinaryTree Unit) (x : {x // Realizes t x false}) :
    Internal t × Bool →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun (v, b) => if x.val v = b then 1 else 0

/-- Over a field `K`, the CFN molecular clock ideal of a finite rooted binary tree `t` is the
kernel of the monomial map sending the variable of a realizable top-vector `x` to the product
of the `b_(v,x v)` over all internal nodes `v`. In the auxiliary single-leaf tree the product
is empty and the lone variable maps to one; the phylogenetic model uses at least two leaves.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 3.14. -/
noncomputable def ideal (K : Type*) [Field K] (t : BinaryTree Unit) :
    Ideal (MvPolynomial {x // Realizes t x false} K) :=
  MathlibExt.RingTheory.ToricIdeal.toricIdeal K (exponent t)

/-- For four realizable top-vectors `a,b,c,d` on the same finite rooted binary tree and a
coefficient field `K`, the binomial `Xₐ Xᵦ − X𝒸 X𝒹` vanishes in the CFN molecular clock model
exactly when the two pairs use each state of each internal node equally often.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 3.14;
derived here from the monomial map. -/
theorem quadratic_mem_ideal_iff (K : Type*) [Field K] (t : BinaryTree Unit)
    (a b c d : {x // Realizes t x false}) :
    MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c * MvPolynomial.X d ∈ ideal K t ↔
      exponent t a + exponent t b = exponent t c + exponent t d := by
  change MathlibExt.RingTheory.ToricIdeal.toricMap K (exponent t) _ = 0 ↔ _
  simp only [map_sub, map_mul, MathlibExt.RingTheory.ToricIdeal.toricMap, MvPolynomial.aeval_X,
    MvPolynomial.monomial_mul_monomial, one_mul, sub_eq_zero]
  exact (MvPolynomial.monomial_left_injective (one_ne_zero : (1 : K) ≠ 0)).eq_iff

/-- Over a field, if a quadratic relation for a finite rooted binary tree has a square on one
side, the other two realizable top-vectors both equal the squared vector. Thus a nonzero
homogeneous quadratic binomial in this ideal cannot have a square on either side.

Sources: Coons–Sullivant, arXiv:1805.04175v2, proof of Corollary 5.16. -/
theorem square_relation_trivial (K : Type*) [Field K] (t : BinaryTree Unit)
    (a b c : {x // Realizes t x false})
    (h : MvPolynomial.X a * MvPolynomial.X a - MvPolynomial.X b * MvPolynomial.X c ∈ ideal K t) :
    b = a ∧ c = a := by
  have e := (quadratic_mem_ideal_iff K t a a b c).mp h
  have each (v : Internal t) : b.val v = a.val v ∧ c.val v = a.val v := by
    have hv : (1 : ℕ) + 1 = (if b.val v = a.val v then 1 else 0) +
        (if c.val v = a.val v then 1 else 0) := by
      have hval := DFunLike.congr_fun e (v, a.val v)
      change (if a.val v = a.val v then 1 else 0 : ℕ) + (if a.val v = a.val v then 1 else 0) =
        (if b.val v = a.val v then 1 else 0) + (if c.val v = a.val v then 1 else 0) at hval
      simpa using hval
    by_cases hb : b.val v = a.val v <;> by_cases hc : c.val v = a.val v <;>
      simp [hb, hc] at hv ⊢
  exact ⟨Subtype.ext (funext fun i => (each i).1), Subtype.ext (funext fun i => (each i).2)⟩

/-- Every coordinate of the CFN molecular clock polytope of a finite rooted binary tree lies
in the real interval `[0,1]`.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 4.1; derived here by convexity. -/
theorem polytope_subset_unitCube (t : BinaryTree Unit) : polytope t ⊆ Set.Icc 0 1 := by
  apply convexHull_min _ (convex_Icc 0 1)
  rintro _ ⟨x, _, rfl⟩
  exact ⟨fun i => by cases h : x i <;> simp [indicator, h],
    fun i => by cases h : x i <;> simp [indicator, h]⟩

/-- The vertices of the CFN molecular clock polytope of a finite rooted binary tree are exactly
the indicator vectors of its closed path systems; repetitions of an indicator count only once.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 4.1 and Proposition 4.3. -/
theorem extremePoints_polytope (t : BinaryTree Unit) :
    (polytope t).extremePoints ℝ = indicator '' {x | Realizes t x false} := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, ?_⟩
  intro u hu v hv hseg
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  funext i
  have hu' := polytope_subset_unitCube t hu
  have hv' := polytope_subset_unitCube t hv
  have hu0 : 0 ≤ u i := hu'.1 i
  have hu1 : u i ≤ 1 := hu'.2 i
  have hv0 : 0 ≤ v i := hv'.1 i
  have hv1 : v i ≤ 1 := hv'.2 i
  have e : a * u i + b * v i = indicator x i := congrFun he i
  cases h : x i <;> simp only [indicator, h, Bool.false_eq_true, ↓reduceIte] at e ⊢
  · apply le_antisymm _ hu0
    by_contra! hpos
    linarith [mul_pos ha hpos, mul_nonneg hb.le hv0]
  · apply le_antisymm hu1
    by_contra! hlt
    nlinarith [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr hv1)]

/-- On the tree with two leaves the CFN molecular clock polytope is the entire unit interval
in its single root coordinate; there is no internal neighbour to supply the upper bound.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Proposition 4.3, two-leaf base case. -/
theorem polytope_cherry : polytope (.node () .nil .nil) = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (polytope_subset_unitCube _) ?_
  let t : BinaryTree Unit := .node () .nil .nil
  have hb (b : Bool) : Realizes t (fun _ => b) false := by
    cases b
    · exact ⟨false, false, rfl, rfl, trivial, trivial⟩
    · exact ⟨true, true, rfl, rfl, trivial, trivial⟩
  have gen (b : Bool) : indicator (fun _ : Internal t => b) ∈ polytope t :=
    subset_convexHull ℝ _ ⟨_, hb b, rfl⟩
  intro x hx
  have h0 : 0 ≤ x none := hx.1 none
  have h1 : x none ≤ 1 := hx.2 none
  have h := convex_convexHull ℝ _ (gen false) (gen true) (sub_nonneg.mpr h1) h0
    (sub_add_cancel 1 (x none))
  have e : (1 - x none) • indicator (fun _ : Internal t => false) +
      x none • indicator (fun _ : Internal t => true) = x := by
    funext i
    have ei : i = none := by
      rcases i with _ | (i | i)
      · rfl
      · exact i.elim
      · exact i.elim
    subst i
    change (1 - x none) * 0 + x none * 1 = x none
    ring
  exact e ▸ h

-- `none`: impossible; `some false`: closed only; `some true`: closed or open.
private def joinState (top : Bool) : Option Bool → Option Bool → Option Bool
  | some a, some b => if top then (if a && b then some false else none) else some (a || b)
  | _, _ => none

private def state : (t : BinaryTree Unit) → (Internal t → Bool) → Option Bool
  | .nil, _ => some true
  | .node _ l r, x => joinState (x none)
      (state l fun i => x (some (.inl i))) (state r fun j => x (some (.inr j)))

private def allows : Option Bool → Bool → Prop
  | none, _ => False
  | some b, p => p = false ∨ b = true

private lemma realizes_iff (t : BinaryTree Unit) (x : Internal t → Bool) (p : Bool) :
    Realizes t x p ↔ allows (state t x) p := by
  induction t generalizing p with
  | nil => simp [Realizes, state, allows]
  | node v l r hl hr =>
    simp only [Realizes, state, hl, hr, Bool.exists_bool]
    generalize state l (fun i => x (some (.inl i))) = a
    generalize state r (fun j => x (some (.inr j))) = b
    generalize x none = c
    cases a with
    | none => cases b <;> cases c <;> cases p <;> simp [joinState, allows]
    | some a =>
      cases b with
      | none => cases a <;> cases c <;> cases p <;> simp [joinState, allows]
      | some b => cases a <;> cases b <;> cases c <;> cases p <;> simp [joinState, allows]

private def forkEquiv (l r : BinaryTree Unit) :
    ((Internal l → Bool) × (Internal r → Bool) × Bool) ≃ (Internal (.node () l r) → Bool) where
  toFun u := fun i => match i with
    | none => u.2.2
    | some (.inl j) => u.1 j
    | some (.inr j) => u.2.1 j
  invFun x := (fun j => x (some (.inl j)), fun j => x (some (.inr j)), x none)
  left_inv _ := rfl
  right_inv _ := by funext i; rcases i with _ | (i | i) <;> rfl

private lemma weighted_count (t : BinaryTree Unit) (f : Option Bool → ℕ) (hf : f none = 0) :
    ∑ x : Internal t → Bool, f (state t x) =
      t.numNodes.fib * f (some false) + (t.numNodes + 1).fib * f (some true) := by
  classical
  induction t generalizing f with
  | nil =>
    let _ : Unique (Internal (BinaryTree.nil : BinaryTree Unit) → Bool) :=
      inferInstanceAs (Unique (Empty → Bool))
    simp [state]
  | node v l r hl hr =>
    cases v
    let g (a b : Option Bool) := f (joinState true a b) + f (joinState false a b)
    have gn (s : Option Bool) : g s none = 0 := by cases s <;> simp [g, joinState, hf]
    have ng (s : Option Bool) : g none s = 0 := by cases s <;> simp [g, joinState, hf]
    rw [← (forkEquiv l r).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    change ∑ x : Internal l → Bool, ∑ y : Internal r → Bool, g (state l x) (state r y) = _
    simp_rw [fun x : Internal l → Bool => hr (g (state l x)) (gn _)]
    rw [hl (fun s => r.numNodes.fib * g s (some false) +
      (r.numNodes + 1).fib * g s (some true)) (by simp [ng])]
    simp only [BinaryTree.numNodes, Nat.fib_add l.numNodes r.numNodes,
      show l.numNodes + r.numNodes + 1 + 1 = (l.numNodes + 1) + r.numNodes + 1 by omega,
      Nat.fib_add (l.numNodes + 1) r.numNodes, Nat.fib_add_two]
    simp [g, joinState, hf]
    ring

/-- For any rooted binary tree with `n` leaves the CFN molecular clock polytope has exactly
`Nat.fib (n + 1)` extreme points, with `Nat.fib 0 = 0` and `Nat.fib 1 = 1`. This also includes
the single-leaf auxiliary tree (one point in zero dimensions).

Sources: Coons–Sullivant, arXiv:1805.04175v2, Proposition 4.3 (its Fibonacci sequence starts
with `F₀ = F₁ = 1`; the single-leaf extension is derived here). -/
theorem ncard_extremePoints_polytope (t : BinaryTree Unit) :
    ((polytope t).extremePoints ℝ).ncard = Nat.fib (t.numLeaves + 1) := by
  classical
  have inj : Function.Injective (indicator (ι := Internal t)) := by
    intro x y h
    funext i
    have e := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp_all [indicator]
  rw [extremePoints_polytope, Set.ncard_image_of_injective _ inj]
  let s := Finset.univ.filter (fun x : Internal t → Bool => Realizes t x false)
  have es : {x | Realizes t x false} = (s : Set (Internal t → Bool)) := by ext; simp [s]
  rw [es, Set.ncard_coe_finset, show s.card = _ from Finset.card_filter _ _]
  let w (a : Option Bool) : ℕ := if a.isSome then 1 else 0
  calc
    _ = ∑ x : Internal t → Bool, w (state t x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [realizes_iff]
      cases state t x <;> simp [w, allows]
    _ = _ := by
      rw [weighted_count t w rfl, t.numLeaves_eq_numNodes_succ, Nat.fib_add_two]
      simp [w]

/-- A frontier in a rooted binary subtree stops at an internal node, or joins two frontiers at
a fork. When placed below its parent, its joined forks form a connected set of nodes with three
internal neighbours; its stops are exactly the neighbours below that set. With no joined fork,
a single stop describes the edge inequality instead of a nonempty cluster.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 4.9 and Corollary 4.13. -/
inductive Frontier : BinaryTree Unit → Type where
  /-- Stop at the internal root of a subtree.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 4.9. -/
  | stop (l r : BinaryTree Unit) : Frontier (.node () l r)
  /-- Include the current fork and continue into both its internal children.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Definition 4.9. -/
  | join {l r : BinaryTree Unit} : Frontier l → Frontier r → Frontier (.node () l r)

/-- Number of lower boundary nodes of a frontier. A stop contributes one and a join adds
its two children's counts, so this is one more than the number of joined forks.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Corollary 4.13, proof. -/
def Frontier.width {t : BinaryTree Unit} : Frontier t → ℕ
  | .stop _ _ => 1
  | .join c d => c.width + d.width

private def restrictLeft (l r : BinaryTree Unit) :
    (Internal (.node () l r) → ℝ) →ₗ[ℝ] (Internal l → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (some (Sum.inl i))

private def restrictRight (l r : BinaryTree Unit) :
    (Internal (.node () l r) → ℝ) →ₗ[ℝ] (Internal r → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (some (Sum.inr i))

/-- The cluster linear form without its parent coordinate: coefficient two at each joined fork,
one at each stop, and zero elsewhere in the subtree.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Corollary 4.13. -/
noncomputable def Frontier.form {t : BinaryTree Unit} : Frontier t → (Internal t → ℝ) →ₗ[ℝ] ℝ
  | .stop _ _ => LinearMap.proj none
  | .join c d => (2 : ℝ) • LinearMap.proj none +
      c.form.comp (LinearMap.pi fun i => LinearMap.proj (some (Sum.inl i))) +
      d.form.comp (LinearMap.pi fun i => LinearMap.proj (some (Sum.inr i)))

private lemma frontier_bound {t : BinaryTree Unit} (c : Frontier t) (x : Internal t → Bool)
    (p : Bool) (h : Realizes t x p) :
    c.form (indicator x) + (if p then 1 else 0) ≤ (c.width : ℝ) := by
  induction c generalizing p with
  | stop l r =>
    obtain ⟨a, b, rfl, hab, -, -⟩ := h
    simp only [Frontier.width, Nat.cast_one]
    change (if x none then 1 else 0 : ℝ) + (if a ^^ b then 1 else 0) ≤ 1
    rw [← hab]
    cases a <;> cases b <;> norm_num
  | join c d hc hd =>
    obtain ⟨a, b, rfl, hab, hl, hr⟩ := h
    have e : 2 * indicator x none + (if a ^^ b then 1 else 0) =
        (if a then 1 else 0 : ℝ) + (if b then 1 else 0) := by
      unfold indicator
      rw [← hab]
      cases a <;> cases b <;> norm_num
    change 2 * indicator x none + c.form (indicator fun i => x (some (.inl i))) +
      d.form (indicator fun i => x (some (.inr i))) + _ ≤ ((c.width + d.width : ℕ) : ℝ)
    rw [Nat.cast_add]
    linarith [hc _ a hl, hd _ b hr]

/-- In the CFN molecular clock polytope of a rooted binary tree, add the root coordinate to the
frontier form of either child. The sum is at most the frontier width. For a single stop this
is the adjacent-node inequality. For a nontrivial frontier below the root, it is twice the
sum on its cluster plus the sum on its external neighbours, bounded by the cluster size plus one.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Corollary 4.13 (validity of the inequalities). -/
theorem root_frontier_bounds (l r : BinaryTree Unit) {z : Internal (.node () l r) → ℝ}
    (hz : z ∈ polytope (.node () l r)) :
    (∀ c : Frontier l, z none + c.form (fun i => z (some (.inl i))) ≤ c.width) ∧
      ∀ d : Frontier r, z none + d.form (fun i => z (some (.inr i))) ≤ d.width := by
  constructor
  · intro c
    let f := LinearMap.proj (R := ℝ) (φ := fun _ : Internal (.node () l r) => ℝ) none +
      c.form.comp (restrictLeft l r)
    apply convexHull_min (t := f ⁻¹' Set.Iic (c.width : ℝ)) _ ((convex_Iic _).linear_preimage f) hz
    rintro _ ⟨x, ⟨a, b, -, hab, hl, -⟩, rfl⟩
    have h := frontier_bound c _ a hl
    change indicator x none + c.form (indicator fun i => x (some (.inl i))) ≤ (c.width : ℝ)
    have e : indicator x none ≤ (if a then 1 else 0 : ℝ) := by
      unfold indicator
      rw [← hab]
      cases a <;> cases b <;> norm_num
    linarith
  · intro d
    let f := LinearMap.proj (R := ℝ) (φ := fun _ : Internal (.node () l r) => ℝ) none +
      d.form.comp (restrictRight l r)
    apply convexHull_min (t := f ⁻¹' Set.Iic (d.width : ℝ)) _ ((convex_Iic _).linear_preimage f) hz
    rintro _ ⟨x, ⟨a, b, -, hab, -, hr⟩, rfl⟩
    have h := frontier_bound d _ b hr
    change indicator x none + d.form (indicator fun i => x (some (.inr i))) ≤ (d.width : ℝ)
    have e : indicator x none ≤ (if b then 1 else 0 : ℝ) := by
      unfold indicator
      rw [← hab]
      cases a <;> cases b <;> norm_num
    linarith

private lemma realizes_closed {t : BinaryTree Unit} {x : Internal t → Bool} {p : Bool}
    (h : Realizes t x p) : Realizes t x false := by
  rw [realizes_iff] at h ⊢
  cases e : state t x <;> simp_all [allows]

/-- The restriction of a point in the CFN molecular clock polytope of a fork to the internal
coordinates of either child belongs to that child's polytope. Hence inequalities at the root
of a subtree also apply to those coordinates in the full tree.

Sources: Coons–Sullivant, arXiv:1805.04175v2, §5 (restriction of a path system to a subtree);
the convex-hull statement is derived here. -/
theorem mem_child_polytopes (l r : BinaryTree Unit) {z : Internal (.node () l r) → ℝ}
    (hz : z ∈ polytope (.node () l r)) :
    (fun i => z (some (.inl i))) ∈ polytope l ∧ (fun i => z (some (.inr i))) ∈ polytope r := by
  constructor
  · apply convexHull_min (t := restrictLeft l r ⁻¹' polytope l) _
      ((convex_convexHull ℝ _).linear_preimage _) hz
    rintro _ ⟨x, ⟨a, b, -, -, hl, -⟩, rfl⟩
    exact subset_convexHull ℝ _ ⟨_, realizes_closed hl, rfl⟩
  · apply convexHull_min (t := restrictRight l r ⁻¹' polytope r) _
      ((convex_convexHull ℝ _).linear_preimage _) hz
    rintro _ ⟨x, ⟨a, b, -, -, -, hr⟩, rfl⟩
    exact subset_convexHull ℝ _ ⟨_, realizes_closed hr, rfl⟩

-- Separate the integer path-system construction from the real half-spaces.
private def cost {t : BinaryTree Unit} : Frontier t → (Internal t → ℕ) → ℕ
  | .stop _ _, k => k none
  | .join c d, k => 2 * k none + cost c (fun i => k (some (.inl i))) +
      cost d (fun i => k (some (.inr i)))

private def rows (m : ℕ) : (t : BinaryTree Unit) → (Internal t → ℕ) → Prop
  | .nil, _ => True
  | .node _ l r, k => k none ≤ m ∧
      (∀ c : Frontier l, k none + cost c (fun i => k (some (.inl i))) ≤ m * c.width) ∧
      (∀ d : Frontier r, k none + cost d (fun i => k (some (.inr i))) ≤ m * d.width) ∧
      rows m l (fun i => k (some (.inl i))) ∧ rows m r (fun i => k (some (.inr i)))

private def room {t : BinaryTree Unit} (m : ℕ) (k : Internal t → ℕ) (s : ℕ) : Prop :=
  s ≤ m ∧ ∀ c : Frontier t, cost c k + s ≤ m * c.width

private lemma max_room {t : BinaryTree Unit} {m : ℕ} {k : Internal t → ℕ} {j : ℕ}
    (hj : room m k j) : ∃ a, j ≤ a ∧ room m k a ∧
      (a = m ∨ ∃ c : Frontier t, cost c k + a = m * c.width) := by
  classical
  let s := (Finset.range (m + 1)).filter (room m k)
  have hm {v : ℕ} (hv : room m k v) : v ∈ s := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hv.1), hv⟩
  have hn : s.Nonempty := ⟨j, hm hj⟩
  let a := s.max' hn
  have ha : room m k a := (Finset.mem_filter.mp (s.max'_mem hn)).2
  refine ⟨a, s.le_max' _ (hm hj), ha, ?_⟩
  by_contra! h
  have hs : room m k (a + 1) := ⟨by have := ha.1; omega, fun c => by
    have := ha.2 c
    have := h.2 c
    omega⟩
  have hs' : a + 1 ≤ a := s.le_max' _ (hm hs)
  omega

private lemma fork_masks {m k a b : ℕ} (s : Finset (Fin m)) (h₁ : k + s.card ≤ m)
    (h₂ : k ≤ a) (h₃ : k ≤ b) (h₄ : 2 * k + s.card ≤ a + b) :
    ∃ u v : Finset (Fin m), u.card ≤ a ∧ v.card ≤ b ∧ (u ∩ v).card = k ∧
      ∀ i, (decide (i ∈ u) ^^ decide (i ∈ v)) = decide (i ∈ s) := by
  have hc : k ≤ sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨common, hcs, hck⟩ := Finset.exists_subset_card_eq hc
  let j := min (a - k) s.card
  obtain ⟨l, hls, hlj⟩ := Finset.exists_subset_card_eq (show j ≤ s.card from min_le_right ..)
  have dc : Disjoint common s := Finset.subset_compl_iff_disjoint_right.mp hcs
  refine ⟨common ∪ l, common ∪ (s \ l), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (dc.mono_right hls), hck, hlj]
    dsimp [j]
    omega
  · rw [Finset.card_union_of_disjoint (dc.mono_right Finset.sdiff_subset), hck,
      Finset.card_sdiff_of_subset hls, hlj]
    dsimp [j]
    omega
  · have e : (common ∪ l) ∩ (common ∪ (s \ l)) = common := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    rwa [e]
  · intro i
    by_cases hc' : i ∈ common
    · have hn : i ∉ s := Finset.mem_compl.mp (hcs hc')
      simp [hc', hn]
    · by_cases hl : i ∈ l
      · simp [hc', hl, hls hl]
      · by_cases hs : i ∈ s <;> simp [hc', hl, hs]

private lemma decompose_counts (t : BinaryTree Unit) (m : ℕ) (k : Internal t → ℕ)
    (hk : rows m t k) (s : Finset (Fin m)) (hs : room m k s.card) :
    ∃ x : Fin m → Internal t → Bool, (∀ j, Realizes t (x j) (decide (j ∈ s))) ∧
      ∀ i, (Finset.univ.filter fun j => x j i = true).card = k i := by
  induction t generalizing s with
  | nil => exact ⟨fun _ => Empty.elim, fun _ => trivial, fun i => i.elim⟩
  | node v l r hl hr =>
    cases v
    obtain ⟨hk0, hkl, hkr, gl, gr⟩ := hk
    obtain ⟨a, ha, ra, satA⟩ := max_room (t := l) (k := fun i => k (some (.inl i)))
      (show room m _ (k none) from ⟨hk0, fun c => by simpa only [add_comm] using hkl c⟩)
    obtain ⟨b, hb, rb, satB⟩ := max_room (t := r) (k := fun i => k (some (.inr i)))
      (show room m _ (k none) from ⟨hk0, fun c => by simpa only [add_comm] using hkr c⟩)
    have hkS : k none + s.card ≤ m := by simpa [cost, Frontier.width] using hs.2 (.stop l r)
    have hsum : 2 * k none + s.card ≤ a + b := by
      rcases satA with rfl | ⟨c, hc⟩
      · omega
      rcases satB with rfl | ⟨d, hd⟩
      · omega
      have e := hs.2 (.join c d)
      simp only [cost, Frontier.width, Nat.mul_add] at e
      omega
    obtain ⟨u, v, hu, hv, huv, flip⟩ := fork_masks s hkS ha hb hsum
    obtain ⟨x, hx, nx⟩ := hl _ gl u ⟨hu.trans ra.1, fun c => (Nat.add_le_add_left hu _).trans
      (ra.2 c)⟩
    obtain ⟨y, hy, ny⟩ := hr _ gr v ⟨hv.trans rb.1, fun d => (Nat.add_le_add_left hv _).trans
      (rb.2 d)⟩
    refine ⟨fun j => forkEquiv l r (x j, y j, decide (j ∈ u ∩ v)), fun j =>
      ⟨_, _, flip j, by simp [forkEquiv, Finset.mem_inter], hx j, hy j⟩, ?_⟩
    rintro (_ | (i | i))
    · refine Eq.trans (congrArg Finset.card ?_) huv
      ext j
      simp [forkEquiv]
    · exact nx i
    · exact ny i

/-- The CFN inequalities at every fork of a finite rooted binary tree: its root coordinate is
nonnegative; adding it to any frontier form of either child gives at most that frontier's width;
and both restrictions satisfy the same inequalities. These are the nonnegativity, adjacent-pair,
and cluster inequalities; the exceptional two-leaf upper bound is separate.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Corollary 4.13. -/
def ClusterBounds : (t : BinaryTree Unit) → (Internal t → ℝ) → Prop
  | .nil, _ => True
  | .node _ l r, z => 0 ≤ z none ∧
      ((∀ c : Frontier l, z none + c.form (fun i => z (some (.inl i))) ≤ c.width) ∧
        (∀ d : Frontier r, z none + d.form (fun i => z (some (.inr i))) ≤ d.width)) ∧
      ClusterBounds l (fun i => z (some (.inl i))) ∧ ClusterBounds r (fun i => z (some (.inr i)))

private lemma bounds_of_mem {t : BinaryTree Unit} {z : Internal t → ℝ} (h : z ∈ polytope t) :
    ClusterBounds t z := by
  induction t with
  | nil => trivial
  | node v l r hl hr =>
    cases v
    have cube := polytope_subset_unitCube _ h
    have child := mem_child_polytopes _ _ h
    exact ⟨cube.1 none, root_frontier_bounds l r h, hl child.1, hr child.2⟩

private lemma bounds_nonneg {t : BinaryTree Unit} {z : Internal t → ℝ} (h : ClusterBounds t z) :
    ∀ i, 0 ≤ z i := by
  induction t with
  | nil => exact fun i => i.elim
  | node v l r hl hr =>
    rintro (_ | (i | i))
    · exact h.1
    · exact hl h.2.2.1 i
    · exact hr h.2.2.2 i

private def rootBound : (t : BinaryTree Unit) → (Internal t → ℝ) → Prop
  | .nil, _ => True
  | .node _ _ _, z => z none ≤ 1

private lemma rootBound_of_frontiers {t : BinaryTree Unit} {z : Internal t → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ c : Frontier t, a + c.form z ≤ c.width) : rootBound t z := by
  cases t with
  | nil => trivial
  | node v l r =>
    cases v
    have he := h (.stop l r)
    simp only [Frontier.width, Nat.cast_one] at he
    change a + z none ≤ 1 at he
    exact (le_add_of_nonneg_left ha).trans he

private lemma upper_of_rootBound {t : BinaryTree Unit} {z : Internal t → ℝ}
    (hz : ClusterBounds t z) (hr : rootBound t z) : z ≤ 1 := by
  induction t with
  | nil => exact fun i => i.elim
  | node v l r ihl ihr =>
    cases v
    rintro (_ | (i | i))
    · exact hr
    · exact ihl hz.2.2.1 (rootBound_of_frontiers hz.1 hz.2.1.1) i
    · exact ihr hz.2.2.2 (rootBound_of_frontiers hz.1 hz.2.1.2) i

private lemma parent_le_one {t : BinaryTree Unit} {z : Internal t → ℝ} {a : ℝ}
    (hn : t ≠ .nil) (hz : ClusterBounds t z)
    (h : ∀ c : Frontier t, a + c.form z ≤ c.width) : a ≤ 1 := by
  cases t with
  | nil => contradiction
  | node v l r =>
    cases v
    have he := h (.stop l r)
    simp only [Frontier.width, Nat.cast_one] at he
    change a + z none ≤ 1 at he
    exact (le_add_of_nonneg_right hz.1).trans he

private lemma upper_of_bounds {t : BinaryTree Unit} {z : Internal t → ℝ}
    (hz : ClusterBounds t z) (h₂ : t.numLeaves = 2 → z ≤ 1) : z ≤ 1 := by
  apply upper_of_rootBound hz
  cases t with
  | nil => trivial
  | node v l r =>
    cases v
    by_cases hl : l = .nil
    · by_cases hr : r = .nil
      · subst l
        subst r
        exact h₂ rfl none
      · exact parent_le_one hr hz.2.2.2 hz.2.1.2
    · exact parent_le_one hl hz.2.2.1 hz.2.1.1

private lemma cost_le {t : BinaryTree Unit} (c : Frontier t) {k : Internal t → ℕ}
    {z : Internal t → ℝ} {m : ℝ} (hk : ∀ i, (k i : ℝ) ≤ m * z i) :
    (cost c k : ℝ) ≤ m * c.form z := by
  induction c with
  | stop l r => exact hk none
  | join c d hc hd =>
    change ((2 * k none + cost c (fun i => k (some (.inl i))) +
      cost d (fun i => k (some (.inr i))) : ℕ) : ℝ) ≤ m *
        (2 * z none + c.form (fun i => z (some (.inl i))) + d.form (fun i => z (some (.inr i))))
    push_cast
    linarith only [hk none, hc (fun i => hk (some (.inl i))), hd (fun i => hk (some (.inr i)))]

private lemma rows_of_le {t : BinaryTree Unit} {m : ℕ} {k : Internal t → ℕ} {z : Internal t → ℝ}
    (hz : ClusterBounds t z) (upper : z ≤ 1) (hk : ∀ i, (k i : ℝ) ≤ m * z i) : rows m t k := by
  induction t with
  | nil => trivial
  | node v l r hl hr =>
    cases v
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_, hl hz.2.2.1 (fun i => upper (some (.inl i))) (fun i => hk (some (.inl i))),
      hr hz.2.2.2 (fun i => upper (some (.inr i))) (fun i => hk (some (.inr i)))⟩
    · have hu : z none ≤ 1 := upper none
      have h : (k none : ℝ) ≤ (m : ℝ) :=
        (hk none).trans (by simpa using mul_le_mul_of_nonneg_left hu hm)
      exact_mod_cast h
    · intro c
      have hc := cost_le c (fun i => hk (some (.inl i)))
      have h := mul_le_mul_of_nonneg_left (hz.2.1.1 c) hm
      have hs : (k none : ℝ) + (cost c (fun i => k (some (.inl i))) : ℝ) ≤ m * (c.width : ℝ) := by
        linarith only [hc, h, hk none]
      exact_mod_cast hs
    · intro d
      have hd := cost_le d (fun i => hk (some (.inr i)))
      have h := mul_le_mul_of_nonneg_left (hz.2.1.2 d) hm
      have hs : (k none : ℝ) + (cost d (fun i => k (some (.inr i))) : ℝ) ≤ m * (d.width : ℝ) := by
        linarith only [hd, h, hk none]
      exact_mod_cast hs

private lemma room_zero {t : BinaryTree Unit} {m : ℕ} {k : Internal t → ℕ} (hk : rows m t k) :
    room m k 0 := by
  refine ⟨Nat.zero_le _, fun c => ?_⟩
  cases c with
  | stop l r => simpa [cost, Frontier.width] using hk.1
  | join c d =>
    have a := hk.2.1 c
    have b := hk.2.2.1 d
    simp only [cost, Frontier.width, Nat.mul_add, Nat.add_zero]
    omega

/-- For a finite rooted binary tree `t` and any natural dilation factor `m`, each integer point
`z` in `m` times the CFN molecular clock polytope is a sum of `m` realizable top-vectors.
At `m = 0` the empty family sums to the zero vector. This is the integer decomposition property.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Corollary 5.16 and §6; the proof here distributes
strands among the `m` path systems recursively instead of using a triangulation. -/
theorem integer_decomposition (t : BinaryTree Unit) (m : ℕ) (z : Internal t → ℤ)
    (hz : (fun i => (z i : ℝ)) ∈ (fun x : Internal t → ℝ => (m : ℝ) • x) '' polytope t) :
    ∃ x : Fin m → {u // Realizes t u false},
      ∀ i, z i = ((Finset.univ.filter fun j => (x j).val i = true).card : ℤ) := by
  obtain ⟨u, hu, e⟩ := hz
  let k (i : Internal t) := (z i).toNat
  have pos (i : Internal t) : 0 ≤ z i := by
    have he : (m : ℝ) * u i = z i := congrFun e i
    exact_mod_cast (he ▸ mul_nonneg (Nat.cast_nonneg m) (bounds_nonneg (bounds_of_mem hu) i) :
      (0 : ℝ) ≤ (z i : ℝ))
  have ek (i : Internal t) : (k i : ℤ) = z i := Int.toNat_of_nonneg (pos i)
  have hk : rows m t k := rows_of_le (bounds_of_mem hu) (polytope_subset_unitCube t hu).2
    fun i => by
      have a : (k i : ℝ) = (z i : ℝ) := by exact_mod_cast ek i
      exact a.le.trans (congrFun e i).symm.le
  obtain ⟨x, hx, nx⟩ := decompose_counts t m k hk ∅ (by simpa using room_zero hk)
  exact ⟨fun j => ⟨x j, by simpa using hx j⟩, fun i => by simpa [nx i] using (ek i).symm⟩

private lemma normalized_mem {t : BinaryTree Unit} {m : ℕ} (hm : 0 < m)
    {k : Internal t → ℕ} (hk : rows m t k) : (fun i => (k i : ℝ) / m) ∈ polytope t := by
  obtain ⟨x, hx, nx⟩ := decompose_counts t m k hk ∅ (by simpa using room_zero hk)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h : (∑ j : Fin m, (1 / (m : ℝ)) • indicator (x j)) ∈ polytope t := by
    apply (convex_convexHull ℝ _).sum_mem
    · intro j _
      positivity
    · simp [hm']
    · exact fun j _ => subset_convexHull ℝ _ ⟨_, by simpa using hx j, rfl⟩
  have e : (∑ j : Fin m, (1 / (m : ℝ)) • indicator (x j)) = fun i => (k i : ℝ) / m := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← nx i]
    simp [indicator, div_eq_mul_inv, mul_comm]
  exact e ▸ h

open Filter Topology in
/-- A real vector belongs to the CFN molecular clock polytope of a rooted binary tree exactly
when it satisfies the nonnegativity, adjacent-node, and connected-cluster inequalities at every
fork. Only for two leaves is the upper bound of one on the sole coordinate additionally needed.

Sources: Coons–Sullivant, arXiv:1805.04175v2, Proposition 4.3 and Corollary 4.13. -/
theorem mem_polytope_iff_clusterBounds (t : BinaryTree Unit) (z : Internal t → ℝ) :
    z ∈ polytope t ↔ ClusterBounds t z ∧ (t.numLeaves = 2 → z ≤ 1) := by
  refine ⟨fun h => ⟨bounds_of_mem h, fun _ => (polytope_subset_unitCube t h).2⟩, ?_⟩
  rintro ⟨hz, h₂⟩
  let k (n : ℕ) (i : Internal t) := ⌊((n : ℝ) + 1) * z i⌋₊
  let u (n : ℕ) (i : Internal t) := (k n i : ℝ) / ((n : ℝ) + 1)
  have floor_le (n : ℕ) (i : Internal t) : (k n i : ℝ) ≤ (n + 1 : ℝ) * z i :=
    Nat.floor_le (mul_nonneg (by positivity) (bounds_nonneg hz i))
  have hmem (n : ℕ) : u n ∈ polytope t := by
    have hrow : rows (n + 1) t (k n) := rows_of_le hz (upper_of_bounds hz h₂) fun i => by
      simpa using floor_le n i
    simpa [u] using normalized_mem (Nat.zero_lt_succ n) hrow
  have closed : IsClosed (polytope t) :=
    ((Set.toFinite {x | Realizes t x false}).image indicator).isClosed_convexHull ℝ
  apply closed.mem_of_tendsto (b := atTop) (f := u) _ (Eventually.of_forall hmem)
  apply tendsto_pi_nhds.2
  intro i
  have low : Tendsto (fun n : ℕ => z i - 1 / ((n : ℝ) + 1)) atTop (𝓝 (z i)) := by
    simpa using (tendsto_const_nhds (x := z i)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
  · intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hk := Nat.lt_floor_add_one (((n : ℝ) + 1) * z i)
    change ((n : ℝ) + 1) * z i < (k n i : ℝ) + 1 at hk
    change z i - 1 / ((n : ℝ) + 1) ≤ (k n i : ℝ) / ((n : ℝ) + 1)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
    linarith [mul_comm (z i) ((n : ℝ) + 1)]
  · intro n
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    simpa [mul_comm] using floor_le n i

end CFNMolecularClock

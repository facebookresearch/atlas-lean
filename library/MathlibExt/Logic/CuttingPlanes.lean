/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Logic.StabbingPlanesProofSystem
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Cutting planes and facelike stabbing planes

This module defines Cutting Planes (CP) derivations and refutations over the unit cube $[0, 1]^n$,
together with facelike Stabbing Planes (SP) queries and refutations built on
`MathlibExt.Logic.StabbingPlanesProofSystemWanted.stabbing_planes_refutation`.

A finite system $F$ of integer linear inequalities $a \cdot x \ge b$ in $n$ variables defines the
polytope $P_F \subseteq [0, 1]^n$ cut out by $F$ and the box inequalities $0 \le x_i \le 1$.
Cutting Planes derives new integer linear inequalities from $F$ and the box axioms using
nonnegative integer linear combinations of two earlier lines and positive integer division with
ceiling rounding of the right-hand side; a refutation ends with $0 \cdot x \ge 1$. A Stabbing
Planes query $(a \cdot x \le b - 1,\ a \cdot x \ge b)$ at a node with polytope $P$ is facelike
when at least one of the two child intersections $P \cap \{x : a \cdot x \le b - 1\}$ and
$P \cap \{x : a \cdot x \ge b\}$ is empty or a face of $P$ (an exposed subset of $P$).

Soundness of both proof systems over $\{0, 1\}^n$ points of $P_F$ is also proved: no system $F$
admitting an integer solution in $[0, 1]^n$ has a Cutting Planes refutation or a Stabbing Planes
refutation.

## References

* [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
  *On the Power and Limitations of Branch and Cut*][fleming2021branchandcut]
* [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
  *On the Power and Limitations of Branch and Cut* (arXiv:2102.05019v2)][fleming2021branchandcutv2]
-/

@[expose] public section

namespace MathlibExt.Logic.CuttingPlanes

open scoped BigOperators
open MathlibExt.Logic.StabbingPlanesProofSystemWanted

/-- **A single Cutting Planes inference step.** For $n \in \mathbb{N}$, a finite system $F$ of
integer linear inequalities $a \cdot x \ge b$ in $n$ variables, a list of earlier inequalities,
and a candidate inequality $(a, b) \in \mathbb{Z}^n \times \mathbb{Z}$ representing
$a \cdot x \ge b$, the step is valid if $(a, b)$ is obtained in one of four ways:

1. it belongs to the input system $F$;
2. it is a box axiom $x_i \ge 0$ or $-x_i \ge -1$ for some coordinate $i \in \{0, \dots, n - 1\}$
   (no box axiom exists when $n = 0$);
3. it is a nonnegative integer linear combination
   $(\alpha a_1 + \beta a_2, \alpha b_1 + \beta b_2)$ with $\alpha, \beta \in \mathbb{N}$ of two
   (not necessarily distinct) earlier inequalities $(a_1, b_1)$ and $(a_2, b_2)$;
4. it is obtained from an earlier inequality $(a_0, b_0)$ by dividing by a strictly positive
   integer $d \in \mathbb{N}_{>0}$ such that $d \cdot a_i = (a_0)_i$ for every coordinate $i$ and
   $d(b - 1) < b_0 \le d b$, which characterizes $b = \lceil b_0 / d \rceil$.

The source prints $d \ge 0$ in the informal description of the division rule; here the divisor is
strictly positive ($d > 0$). Including the box axioms $0 \le x_i \le 1$ matches the unit-cube
polytope $P_F \subseteq [0, 1]^n$ used for Stabbing Planes.

Source: [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1, p. 6:2;
§2, pp. 6:8–6:9)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1, p. 1; §2, pp. 7–8)][fleming2021branchandcutv2]. -/
def CuttingPlanesStep {n : ℕ} (F : Finset ((Fin n → ℤ) × ℤ))
    (prev : List ((Fin n → ℤ) × ℤ)) (line : (Fin n → ℤ) × ℤ) : Prop :=
  line ∈ F ∨
  (∃ i : Fin n, line = (Pi.single i 1, 0) ∨ line = (Pi.single i (-1), -1)) ∨
  (∃ l₁ ∈ prev, ∃ l₂ ∈ prev, ∃ α β : ℕ,
    line = (fun i => (α : ℤ) * l₁.1 i + (β : ℤ) * l₂.1 i,
      (α : ℤ) * l₁.2 + (β : ℤ) * l₂.2)) ∨
  (∃ l ∈ prev, ∃ d : ℕ, 0 < d ∧
    (∀ i : Fin n, (d : ℤ) * line.1 i = l.1 i) ∧
    (d : ℤ) * (line.2 - 1) < l.2 ∧ l.2 ≤ (d : ℤ) * line.2)

/-- **Cutting Planes derivation.** A finite sequence $\pi$ of integer linear inequalities
$a_k \cdot x \ge b_k$ in $n$ variables is a Cutting Planes derivation from $F$ over $[0, 1]^n$ if
every line $\pi_k$ ($0 \le k < |\pi|$) is a valid Cutting Planes inference step from $F$, the box
axioms $0 \le x_i \le 1$, and the prefix of strictly earlier lines $\pi_0, \dots, \pi_{k-1}$.
Earlier lines may be reused arbitrarily many times. The empty sequence is vacuously a derivation.

Source: [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§2, p. 6:8)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§2, p. 7)][fleming2021branchandcutv2]. -/
def IsCuttingPlanesDerivation {n : ℕ} (F : Finset ((Fin n → ℤ) × ℤ))
    (π : List ((Fin n → ℤ) × ℤ)) : Prop :=
  ∀ (k : ℕ) (hk : k < π.length), CuttingPlanesStep F (π.take k) π[k]

/-- **Cutting Planes refutation.** A finite sequence $\pi$ of integer linear inequalities in $n$
variables is a Cutting Planes refutation of $F$ over $[0, 1]^n$ if it is a Cutting Planes
derivation from $F$ and its final line is the contradiction $0 \cdot x \ge 1$. In particular,
every refutation is nonempty and its size (length) is the number of lines $|\pi| \ge 1$.

Source: [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1, p. 6:2;
§2, pp. 6:8–6:9)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1, p. 1; §2, pp. 7–8)][fleming2021branchandcutv2]. -/
def IsCuttingPlanesRefutation {n : ℕ} (F : Finset ((Fin n → ℤ) × ℤ))
    (π : List ((Fin n → ℤ) × ℤ)) : Prop :=
  IsCuttingPlanesDerivation F π ∧ π.getLast? = some (0, 1)

/-- **Facelike Stabbing Planes query.** For a subset $P \subseteq \mathbb{R}^n$ and an integer
query $(a, b) \in \mathbb{Z}^n \times \mathbb{Z}$ splitting into $a \cdot x \le b - 1$ and
$a \cdot x \ge b$, the query is facelike at $P$ if at least one of the two intersections
$P \cap \{x \in \mathbb{R}^n : a \cdot x \le b - 1\}$ and
$P \cap \{x \in \mathbb{R}^n : a \cdot x \ge b\}$ is an exposed subset of $P$: either empty, or
the set of points of $P$ at which some continuous linear functional on $\mathbb{R}^n$ attains its
maximum over $P$. For a polytope $P \subseteq \mathbb{R}^n$, the exposed subsets of $P$ are
precisely the empty set and the faces of $P$ (including $P$ itself via the zero functional). When
$P = \emptyset$ or $n = 0$, at least one side is empty, so every query is facelike.

Source: [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1.1, p. 6:4; §2, p. 6:8; §3.1, Definition 9,
p. 6:10)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1.1, p. 3; §2, p. 7;
§3.1, Definition 3.1, p. 9)][fleming2021branchandcutv2]. -/
def IsFacelikeQuery {n : ℕ} (P : Set (Fin n → ℝ)) (a : Fin n → ℤ) (b : ℤ) : Prop :=
  IsExposed ℝ P (P ∩ {x | evalLine a x ≤ ((b - 1 : ℤ) : ℝ)}) ∨
  IsExposed ℝ P (P ∩ {x | evalLine a x ≥ (b : ℝ)})

/-- **Facelike Stabbing Planes tree.** A Stabbing Planes binary tree $T$ on $n$ variables is
facelike if at every internal node carrying inequality set $S$ and query $(a, b)$, the query
$(a \cdot x \le b - 1,\ a \cdot x \ge b)$ is facelike at the node's polytope
$P_S = \{x \in [0, 1]^n : c \cdot x \ge d \text{ for all } (c, d) \in S\}$. Every leaf tree is
vacuously facelike.

Source: [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1.1, p. 6:4; §3.1, Definition 9,
p. 6:10)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1.1, p. 3; §3.1, Definition 3.1, p. 9)][fleming2021branchandcutv2]. -/
def IsFacelikeSPTree {n : ℕ} : SPTree n → Prop
  | .leaf _ => True
  | .node S a b L R =>
    IsFacelikeQuery {x | polytopeOf S x} a b ∧ IsFacelikeSPTree L ∧ IsFacelikeSPTree R

/-- **Facelike Stabbing Planes refutation.** A Stabbing Planes tree $T$ on $n$ variables is a
facelike Stabbing Planes refutation of $F$ if it is a valid Stabbing Planes refutation of $F$
over $[0, 1]^n$ (so at every leaf there exists a nonnegative real linear combination of the box
inequalities $0 \le x_i \le 1$, the input inequalities in $F$, and the path inequalities yielding
$0 \ge 1$, with the multipliers required only to exist and not stored in the tree) and every
internal query of $T$ is facelike at its node's polytope.

Source: [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1.1, p. 6:4; §3.1, Definition 9,
p. 6:10)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1.1, p. 3; §3.1, Definition 3.1, p. 9)][fleming2021branchandcutv2]. -/
def IsFacelikeSPRefutation (n : ℕ) (F : Finset ((Fin n → ℤ) × ℤ)) (T : SPTree n) : Prop :=
  (stabbing_planes_refutation n F).1.1 T ∧ IsFacelikeSPTree T

/-- **Soundness of Cutting Planes derivations on integer cube points.** For every $n \in \mathbb{N}$
(including $n = 0$), every finite system $F$ of integer linear inequalities in $n$ variables
(including $F = \emptyset$), and every Cutting Planes derivation $\pi$ from $F$ over $[0, 1]^n$
(including the empty derivation), every integer point $x \in \{0, 1\}^n$ satisfying all
inequalities in $F$ also satisfies every inequality in $\pi$.

Source: derived here; soundness of Cutting Planes on integral points is stated in
[N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1, p. 6:2)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1, p. 1)][fleming2021branchandcutv2]. -/
theorem IsCuttingPlanesDerivation.eval_ge_of_int {n : ℕ} {F : Finset ((Fin n → ℤ) × ℤ)}
    {π : List ((Fin n → ℤ) × ℤ)} (hπ : IsCuttingPlanesDerivation F π)
    {x : Fin n → ℤ} (hbox : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hF : ∀ s ∈ F, s.2 ≤ s.1 ⬝ᵥ x) :
    ∀ l ∈ π, l.2 ≤ l.1 ⬝ᵥ x := by
  have hidx : ∀ k (hk : k < π.length), π[k].2 ≤ π[k].1 ⬝ᵥ x := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hprev : ∀ l ∈ π.take k, l.2 ≤ l.1 ⬝ᵥ x := by
        intro l hl
        rw [List.mem_iff_getElem] at hl
        rcases hl with ⟨j, hj, rfl⟩
        have hjk : j < k := lt_of_lt_of_le hj (by simp)
        have hjlen : j < π.length := lt_trans hjk hk
        simpa [List.getElem_take] using ih j hjk hjlen
      rcases hπ k hk with hmem | hbox' | hlin | hdiv
      · exact hF _ hmem
      · rcases hbox' with ⟨i, h0 | h1⟩
        · rw [h0]
          simp [dotProduct, Pi.single_apply, (hbox i).1]
        · rw [h1]
          have hi : x i ≤ 1 := (hbox i).2
          simp only [dotProduct, Pi.single_apply, ite_mul, neg_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          linarith
      · rcases hlin with ⟨l₁, hl₁, l₂, hl₂, α, β, heq⟩
        have h1 := hprev l₁ hl₁
        have h2 := hprev l₂ hl₂
        rw [heq]
        have hdot : (fun i => (α : ℤ) * l₁.1 i + (β : ℤ) * l₂.1 i) ⬝ᵥ x =
            (α : ℤ) * (l₁.1 ⬝ᵥ x) + (β : ℤ) * (l₂.1 ⬝ᵥ x) := by
          simp [dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
        rw [hdot]
        nlinarith [Int.natCast_nonneg α, Int.natCast_nonneg β]
      · rcases hdiv with ⟨l, hl, d, hd, hmul, hlt, _⟩
        have hprevl := hprev l hl
        have hdot : (d : ℤ) * (π[k].1 ⬝ᵥ x) = l.1 ⬝ᵥ x := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, hmul i]
        have hdpos : (0 : ℤ) < d := Int.natCast_pos.mpr hd
        have hgt : (d : ℤ) * (π[k].2 - 1) < (d : ℤ) * (π[k].1 ⬝ᵥ x) := by
          rw [hdot]
          exact lt_of_lt_of_le hlt hprevl
        have hstrict : π[k].2 - 1 < π[k].1 ⬝ᵥ x := lt_of_mul_lt_mul_left hgt hdpos.le
        omega
  intro l hl
  rw [List.mem_iff_getElem] at hl
  rcases hl with ⟨k, hk, rfl⟩
  exact hidx k hk

/-- **Soundness of Cutting Planes refutations.** For every $n \in \mathbb{N}$ (including $n = 0$)
and every finite system $F$ of integer linear inequalities in $n$ variables (including
$F = \emptyset$), if $F$ has an integer solution in $\{0, 1\}^n$, then $F$ has no Cutting Planes
refutation over $[0, 1]^n$.

Source: derived here; soundness of Cutting Planes refutations on integral points is stated in
[N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1, p. 6:2)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1, p. 1)][fleming2021branchandcutv2]. -/
theorem not_isCuttingPlanesRefutation_of_int {n : ℕ} {F : Finset ((Fin n → ℤ) × ℤ)}
    {π : List ((Fin n → ℤ) × ℤ)} {x : Fin n → ℤ}
    (hbox : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hF : ∀ s ∈ F, s.2 ≤ s.1 ⬝ᵥ x) :
    ¬ IsCuttingPlanesRefutation F π := by
  rintro ⟨hderiv, hlast⟩
  have hmem : (0, 1) ∈ π := List.mem_of_getLast? hlast
  have hge := hderiv.eval_ge_of_int hbox hF (0, 1) hmem
  simp [dotProduct] at hge

/-- **Soundness of Stabbing Planes refutations on integer cube points.** For every
$n \in \mathbb{N}$ (including $n = 0$) and every finite system $F$ of integer linear inequalities
in $n$ variables (including $F = \emptyset$), if $F$ has an integer solution in $\{0, 1\}^n$, then
$F$ has no Stabbing Planes refutation over $[0, 1]^n$.

Source: derived here; soundness of Stabbing Planes refutations on integral points is described in
[N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1, p. 6:3; §2, p. 6:9)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1, p. 2; §2, p. 8)][fleming2021branchandcutv2]. -/
theorem not_spRefutation_of_int {n : ℕ} {F : Finset ((Fin n → ℤ) × ℤ)} {T : SPTree n}
    {x : Fin n → ℤ} (hbox : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hF : ∀ s ∈ F, s.2 ≤ s.1 ⬝ᵥ x) :
    ¬ (stabbing_planes_refutation n F).1.1 T := by
  intro href
  obtain ⟨Aux, hleaf, hnode, hP⟩ := (stabbing_planes_refutation n F).2.1
  have hroot : rootIneqs T = F ∧ Aux T := (hP T).mp href
  have haux : ∀ (U : SPTree n), Aux U →
      (∀ s ∈ rootIneqs U, s.2 ≤ s.1 ⬝ᵥ x) → False := by
    intro U
    induction U with
    | leaf S =>
      intro hU hS
      obtain ⟨w0, w1, wS, hw0, hw1, hwS, hzero, hge1⟩ := (hleaf S).mp hU
      let xR : Fin n → ℝ := fun i => (x i : ℝ)
      have hx0 : ∀ i, 0 ≤ xR i := fun i => by
        simpa [xR] using (Int.cast_le (R := ℝ)).mpr (hbox i).1
      have hx1 : ∀ i, xR i ≤ 1 := fun i => by
        simpa [xR] using (Int.cast_le (R := ℝ)).mpr (hbox i).2
      have hsum0 : ∑ i : Fin n,
          (w0 i - w1 i + ∑ s : ↥S, wS s * (s.val.1 i : ℝ)) * xR i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hzero i, zero_mul]
      have hsplit : ∑ i : Fin n,
          (w0 i - w1 i + ∑ s : ↥S, wS s * (s.val.1 i : ℝ)) * xR i =
          (∑ i : Fin n, w0 i * xR i) - (∑ i : Fin n, w1 i * xR i) +
          ∑ s : ↥S, wS s * evalLine s.val.1 xR := by
        simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_mul, evalLine, dotProduct, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      have h1 : 0 ≤ ∑ i : Fin n, w0 i * xR i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hx0 i)
      have h2 : ∑ i : Fin n, w1 i * xR i ≤ ∑ i : Fin n, w1 i :=
        Finset.sum_le_sum fun i _ => by nlinarith [hw1 i, hx1 i]
      have h3 : ∑ s : ↥S, wS s * (s.val.2 : ℝ) ≤ ∑ s : ↥S, wS s * evalLine s.val.1 xR := by
        refine Finset.sum_le_sum fun s _ => ?_
        apply mul_le_mul_of_nonneg_left _ (hwS s)
        have hsi : (s.val.2 : ℝ) ≤ ((s.val.1 ⬝ᵥ x : ℤ) : ℝ) := by
          exact_mod_cast hS s.val s.property
        simpa [evalLine, dotProduct, xR] using hsi
      linarith
    | node S a b L R ihL ihR =>
      intro hU hS
      obtain ⟨hrootL, hrootR, hL, hR⟩ := (hnode S a b L R).mp hU
      rcases le_or_gt b (a ⬝ᵥ x) with hge | hlt
      · refine ihL hL fun s hs => ?_
        rw [hrootL, Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · exact hge
        · exact hS s hs
      · refine ihR hR fun s hs => ?_
        rw [hrootR, Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · have hneg : (-a) ⬝ᵥ x = -(a ⬝ᵥ x) := by
            simp [dotProduct]
          rw [hneg]
          omega
        · exact hS s hs
  exact haux T hroot.2 (by simpa [hroot.1] using hF)

/-- **Soundness of facelike Stabbing Planes refutations.** For every $n \in \mathbb{N}$ (including
$n = 0$) and every finite system $F$ of integer linear inequalities in $n$ variables (including
$F = \emptyset$), if $F$ has an integer solution in $\{0, 1\}^n$, then $F$ has no facelike
Stabbing Planes refutation over $[0, 1]^n$.

Source: derived here. -/
theorem not_isFacelikeSPRefutation_of_int {n : ℕ} {F : Finset ((Fin n → ℤ) × ℤ)} {T : SPTree n}
    {x : Fin n → ℤ} (hbox : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hF : ∀ s ∈ F, s.2 ≤ s.1 ⬝ᵥ x) :
    ¬ IsFacelikeSPRefutation n F T :=
  fun h => not_spRefutation_of_int hbox hF h.1

end MathlibExt.Logic.CuttingPlanes

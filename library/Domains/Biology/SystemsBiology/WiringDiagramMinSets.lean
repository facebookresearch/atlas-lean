/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Function.DependsOn

/-!
# Min-sets of discrete data and cylindrical connectivity

A node of a discrete network is modelled by an unknown function
$f : A^n \to B$ of $n$ variables. Experiments give data: an input set $V \subseteq A^n$
and an output assignment $T : V \to B$. A set $W$ of variables is *feasible* when some
function that depends only on the variables in $W$ agrees with $T$ on $V$; a *min-set*
(an unsigned minimal wiring diagram) is a feasible set that is minimal under inclusion.
When the states are ordered, a function is *unate* when it is monotone or antitone in each
variable, and its *signed support* records each variable it depends on as an activator or an
inhibitor; signed feasible sets and signed min-sets are defined in the same way from unate
functions. The remaining definitions are the notions needed to state when every output
assignment has a unique min-set: *cylinders*, the sets of points that agree with a fixed point
on a fixed set of coordinates; the Hamming connectivity of the intersections of $V$ with
cylinders; and *diagonal* points of $V$.

## Main definitions

* `IsFeasible`: feasible sets of variables for data $(V, T)$; min-sets are the minimal
  elements, `Minimal (IsFeasible V T)`.
* `IsUnate`, `signedSupport`, `IsSignedFeasible`: unate functions, their signed supports and
  signed feasible sets; signed min-sets are `Minimal (IsSignedFeasible V T)`.
* `IsCylinder`, `IsHammingConnected`, `IsCylindricallyConnected`: cylinders, sets connected
  by steps of Hamming distance $1$, and input sets whose intersection with every cylinder is
  connected.
* `IsDiagonal`: a point of $V$ whose Hamming distance to every other point of $V$ is at least
  $l \ge 2$, when $V$ has another point (a diagonal of length at least $l$).

## Main results

* `exists_le_ncard_minSets_of_isDiagonal`: a diagonal point of length at least $l$ gives an
  output assignment with at least $l$ min-sets, and with at least $l$ signed min-sets when the
  data are Boolean or the point is a corner.

## Implementation notes

The source works with $A = B = \mathbb F$ a finite field ([A. Veliz-Cuba, V. Newsome-Slade
and E. S. Dimitrova, *A unified approach to reverse engineering and data selection for unique
network identification* (Definitions 2.1 and 2.5)][velizcuba2022unified]); here the states
form arbitrary types, preordered where unate functions need it. A signed variable is a pair
$(i, b)$ with $b = \mathrm{true}$ for the activator $x_i$ and $b = \mathrm{false}$ for the
inhibitor $\bar x_i$. That a function depends only on the variables in $W$ is Mathlib's `DependsOn`.
A connected set is one in which any two points are joined by a path inside it; the empty set
counts as connected, as in the source's definition ([A. Veliz-Cuba, V. Newsome-Slade and
E. S. Dimitrova, *A unified approach to reverse engineering and data selection for unique
network identification* (Definition 4.7)][velizcuba2022unified]).

## References

* [A. Veliz-Cuba, V. Newsome-Slade and E. S. Dimitrova, *A unified approach to reverse
  engineering and data selection for unique network identification*][velizcuba2022unified]
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.WiringDiagramMinSets

variable {n : ℕ} {α β : Type*}

/-- **Feasible set of variables for discrete data.** Let $A$ and $B$ be sets and $n$ a
natural number. For data consisting of an input set $V \subseteq A^n$ of points with $n$
coordinates (the variables $x_0, \dots, x_{n-1}$) and an output assignment $T : V \to B$, a
set $W$ of variables is feasible when some function $f : A^n \to B$ agrees with $T$ on $V$ and
depends only on the variables in $W$: $f(x) = f(y)$ whenever $x$ and $y$ agree in every
coordinate of $W$. The min-sets of the data are its feasible sets that are minimal under
inclusion.

Source: introduced here, for the feasible sets of [A. Veliz-Cuba, V. Newsome-Slade and
E. S. Dimitrova, *A unified approach to reverse engineering and data selection for unique
network identification* (Definitions 2.5, 2.8 and 2.9)][velizcuba2022unified], which are
defined there for $A = B = \mathbb F$ a finite field and the variables $x_1, \dots, x_n$. -/
def IsFeasible (V : Set (Fin n → α)) (T : V → β) (W : Set (Fin n)) : Prop :=
  ∃ f : (Fin n → α) → β, DependsOn f W ∧ ∀ s : V, f s = T s

/-- **Unate function of discrete variables.** Let $A$ and $B$ be preordered sets and $n$ a
natural number; points of $A^n$ have coordinates $0, \dots, n-1$, the variables
$x_0, \dots, x_{n-1}$. A function $f : A^n \to B$ is unate when, for each variable $x_i$,
either $f$ is monotone in $x_i$
(for every point $x$, the value of $f$ at $x$ with its $i$-th coordinate replaced by $a$ is
non-decreasing in $a$) or $f$ is antitone in $x_i$ (that value is non-increasing in $a$).

Source: introduced here, for the unate functions of [A. Veliz-Cuba, V. Newsome-Slade and
E. S. Dimitrova, *A unified approach to reverse engineering and data selection for unique
network identification* (Section 2.1)][velizcuba2022unified], which are defined there for
$A = B = \mathbb F$ a finite field with its elements ordered as $0 < 1 < 2 < \cdots$. -/
def IsUnate [Preorder α] [Preorder β] (f : (Fin n → α) → β) : Prop :=
  ∀ i, (∀ x, Monotone fun a => f (Function.update x i a)) ∨
    (∀ x, Antitone fun a => f (Function.update x i a))

/-- **Signed support of a function of discrete variables.** Let $A$ and $B$ be preordered
sets, $n$ a natural number and $f : A^n \to B$, where points of $A^n$ have coordinates
$0, \dots, n-1$, the variables $x_0, \dots, x_{n-1}$. A signed variable is a pair $(i, b)$
with $b$ a Boolean, $(i, \mathrm{true})$ standing for the activator $x_i$ and
$(i, \mathrm{false})$ for the inhibitor $\bar x_i$. The
signed support of $f$ is the set of the $(i, \mathrm{true})$ such that $f$ depends on $x_i$ and
is monotone in it, together with the $(i, \mathrm{false})$ such that $f$ depends on $x_i$ and
is antitone in it. Here $f$ depends on $x_i$ when two points that differ only in the $i$-th
coordinate have different values, and $f$ is monotone (antitone) in $x_i$ when, for every
point $x$, the value of $f$ at $x$ with its $i$-th coordinate replaced by $a$ is
non-decreasing (non-increasing) in $a$.

Source: introduced here, for the signed supports of unate functions of [A. Veliz-Cuba,
V. Newsome-Slade and E. S. Dimitrova, *A unified approach to reverse engineering and data
selection for unique network identification* (Definition 2.2)][velizcuba2022unified], which
are defined there for unate functions $f : \mathbb F^n \to \mathbb F$ over a finite field
$\mathbb F$. -/
def signedSupport [Preorder α] [Preorder β] (f : (Fin n → α) → β) : Set (Fin n × Bool) :=
  {e | ¬DependsOn f {e.1}ᶜ ∧
    if e.2 then ∀ x, Monotone fun a => f (Function.update x e.1 a)
    else ∀ x, Antitone fun a => f (Function.update x e.1 a)}

/-- **Signed feasible set for discrete data.** Let $A$ and $B$ be preordered sets and $n$ a
natural number; points of $A^n$ have coordinates $0, \dots, n-1$, the variables
$x_0, \dots, x_{n-1}$. For an input set $V \subseteq A^n$ and an output assignment
$T : V \to B$, a set $W$ of signed variables (pairs
$(i, b)$, with $(i, \mathrm{true})$ the activator $x_i$ and $(i, \mathrm{false})$ the inhibitor
$\bar x_i$) is signed feasible when some unate function $f : A^n \to B$ agrees with $T$ on $V$
and has its signed support inside $W$. A unate function is monotone or antitone in each
variable; its signed support holds $(i, \mathrm{true})$ when $f$ depends on $x_i$ and is
monotone in it, and $(i, \mathrm{false})$ when $f$ depends on $x_i$ and is antitone in it. The
signed min-sets of the data are its signed feasible sets that are minimal under inclusion.

Source: introduced here, for the signed feasible sets of [A. Veliz-Cuba, V. Newsome-Slade and
E. S. Dimitrova, *A unified approach to reverse engineering and data selection for unique
network identification* (Definitions 2.5, 2.8 and 2.9)][velizcuba2022unified], which are
defined there for $A = B = \mathbb F$ a finite field. -/
def IsSignedFeasible [Preorder α] [Preorder β] (V : Set (Fin n → α)) (T : V → β)
    (W : Set (Fin n × Bool)) : Prop :=
  ∃ f : (Fin n → α) → β, IsUnate f ∧ (∀ s : V, f s = T s) ∧ signedSupport f ⊆ W

/-- **Cylinder of points with discrete coordinates.** Let $A$ be a set and $n$ a natural
number; points of $A^n$ have coordinates $0, \dots, n-1$. A set $C \subseteq A^n$ is a
cylinder when, for some set $N$ of coordinates and some point $u$, it consists of the points
$s$ with $s_i = u_i$ for every $i \in N$.

Source: introduced here, for the cylinders of [A. Veliz-Cuba, V. Newsome-Slade and
E. S. Dimitrova, *A unified approach to reverse engineering and data selection for unique
network identification* (Definition 4.6)][velizcuba2022unified], which are defined there in
$\mathbb F^n$ over a finite field $\mathbb F$. -/
def IsCylinder (C : Set (Fin n → α)) : Prop :=
  ∃ (N : Set (Fin n)) (u : Fin n → α), C = N.pi fun i => {u i}

/-- **Hamming-connected set of points.** Let $A$ be a set and $n$ a natural number; points
of $A^n$ have coordinates $0, \dots, n-1$. A set $S \subseteq A^n$ is connected when any two
of its points $p$ and $q$ are joined by a sequence $p = s_0, s_1, \dots, s_l = q$ of points of
$S$ in which consecutive points differ in exactly one coordinate (Hamming distance $1$). The
empty set and every one-point set are connected.

Source: introduced here, for the connected sets of [A. Veliz-Cuba, V. Newsome-Slade and
E. S. Dimitrova, *A unified approach to reverse engineering and data selection for unique
network identification* (Definition 4.7)][velizcuba2022unified], which are defined there in
$\mathbb F^n$ over a finite field $\mathbb F$. -/
def IsHammingConnected [DecidableEq α] (S : Set (Fin n → α)) : Prop :=
  ((SimpleGraph.fromRel fun x y : Fin n → α => hammingDist x y = 1).induce S).Preconnected

/-- **Cylindrically connected input set.** Let $A$ be a set and $n$ a natural number; points
of $A^n$ have coordinates $0, \dots, n-1$. A set $V \subseteq A^n$ is cylindrically connected
when, for every cylinder $C$ (the points $s$ with $s_i = u_i$ for all $i$ in a fixed set $N$
of coordinates, for a fixed point $u$), the set $C \cap V$ is connected: any two of its points
are joined by a sequence of points of $C \cap V$ in which consecutive points differ in exactly
one coordinate.

Source: introduced here, for the cylindrically connected sets of [A. Veliz-Cuba,
V. Newsome-Slade and E. S. Dimitrova, *A unified approach to reverse engineering and data
selection for unique network identification* (Definition 4.7)][velizcuba2022unified], which
are defined there in $\mathbb F^n$ over a finite field $\mathbb F$. -/
def IsCylindricallyConnected [DecidableEq α] (V : Set (Fin n → α)) : Prop :=
  ∀ C, IsCylinder C → IsHammingConnected (C ∩ V)

/-- **Diagonal of an input set.** Let $A$ be a set and $n$ and $l$ natural numbers; points of
$A^n$ have coordinates $0, \dots, n-1$. A point $c$ of a set $V \subseteq A^n$ is a diagonal point
of length at least $l$ when $l \ge 2$, $V$ has a point other than $c$, and $c$ differs from
every other point of $V$ in at least $l$ coordinates (Hamming distance at least $l$).

Source: introduced here, for the diagonals of [A. Veliz-Cuba, V. Newsome-Slade and
E. S. Dimitrova, *A unified approach to reverse engineering and data selection for unique
network identification* (Section 4.1)][velizcuba2022unified], which are defined there in
$\mathbb F^n$ over a finite field $\mathbb F$, the length of a diagonal being the largest such
$l$, which exists only when $V$ has a point other than $c$. -/
def IsDiagonal [DecidableEq α] (V : Set (Fin n → α)) (c : Fin n → α) (l : ℕ) : Prop :=
  c ∈ V ∧ 2 ≤ l ∧ (∃ q ∈ V, q ≠ c) ∧ ∀ q ∈ V, q ≠ c → l ≤ hammingDist c q

/-! ### Diagonal points and the number of min-sets -/

-- A function that does not depend on any single coordinate of a finite set `D` takes equal
-- values at two points that agree outside `D`.
private lemma eq_of_forall_dependsOn_compl_singleton {f : (Fin n → α) → β}
    (D : Finset (Fin n)) (hD : ∀ k ∈ D, DependsOn f ({k}ᶜ : Set (Fin n))) :
    ∀ x y : Fin n → α, (∀ j ∉ D, x j = y j) → f x = f y := by
  classical
  induction D using Finset.induction_on with
  | empty => exact fun x y hxy => congrArg f (funext fun j => hxy j (by simp))
  | insert k D hk ih =>
    intro x y hxy
    have h1 : f x = f (Function.update x k (y k)) :=
      hD k (Finset.mem_insert_self k D) fun j hj =>
        (Function.update_of_ne (Set.mem_compl_singleton_iff.mp hj) _ _).symm
    rw [h1]
    refine ih (fun k' hk' => hD k' (Finset.mem_insert_of_mem hk')) _ _ fun j hj => ?_
    by_cases hjk : j = k
    · rw [hjk, Function.update_self]
    · rw [Function.update_of_ne hjk]
      exact hxy j (by simp [hjk, hj])

-- A function that is monotone and antitone in one coordinate does not depend on it.
private lemma dependsOn_compl_singleton_of_monotone_of_antitone [LinearOrder α]
    [PartialOrder β] {f : (Fin n → α) → β} {i : Fin n}
    (hm : ∀ x, Monotone fun a => f (Function.update x i a))
    (ha : ∀ x, Antitone fun a => f (Function.update x i a)) :
    DependsOn f ({i}ᶜ : Set (Fin n)) := by
  intro x y hxy
  have hy : Function.update x i (y i) = y := by
    funext j
    by_cases hj : j = i
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hxy j hj
  have key : f (Function.update x i (x i)) = f (Function.update x i (y i)) :=
    constant_of_monotone_antitone (hm x) (ha x) (x i) (y i)
  rwa [Function.update_eq_self, hy] at key

/-- **Diagonal points give many min-sets.** Let $p$, $n$ and $l$ be natural numbers. Points are
elements of $\{0, \dots, p-1\}^n$, with variables $x_0, \dots, x_{n-1}$ (the coordinates) and
states ordered by $0 < 1 < \dots < p-1$. For an input set $V$ of points and an output
assignment $T : V \to \{0, \dots, p-1\}$, a min-set is a minimal set $W$ of variables such that
some function depending only on the variables in $W$ agrees with $T$ on $V$. A signed variable
is an activator $x_i$ or an inhibitor $\bar x_i$; the signed support of a function contains
$x_i$ when the function depends on $x_i$ and is monotone in it, and $\bar x_i$ when it depends
on $x_i$ and is antitone in it; a signed min-set is a minimal set of signed variables
containing the signed support of a unate function (monotone or antitone in each variable) that
agrees with $T$ on $V$. If $c$ is a diagonal point of $V$ of length at least $l$ (that is,
$l \ge 2$, $V$ has a point other than $c$, and every other point of $V$ differs from $c$ in at
least $l$ coordinates), then some output assignment $T$ has at least $l$ min-sets and, when
$p = 2$ or $c$ is a corner point (each coordinate of $c$ is $0$ or $p - 1$), the same $T$ has at
least $l$ signed min-sets.

Source: [A. Veliz-Cuba, V. Newsome-Slade and E. S. Dimitrova, *A unified approach to reverse
engineering and data selection for unique network identification* (Theorems 4.1, 4.3 and
4.4)][velizcuba2022unified], which state the two bounds, each for some output assignment, for
points of $\mathbb F^n$ over a finite field $\mathbb F$, Theorem 4.3 for points of
$\{0, 1\}^n$, with the length of a diagonal taken as the largest such $l$; the statement for
every $p$, for a diagonal of length at least $l$, and with one assignment for both bounds is
derived here. -/
theorem exists_le_ncard_minSets_of_isDiagonal {p l : ℕ} {V : Set (Fin n → Fin p)}
    {c : Fin n → Fin p} (h : IsDiagonal V c l) :
    ∃ T : V → Fin p, l ≤ {W | Minimal (IsFeasible V T) W}.ncard ∧
      (p = 2 ∨ (∀ i, IsBot (c i) ∨ IsTop (c i)) →
        l ≤ {W | Minimal (IsSignedFeasible V T) W}.ncard) := by
  classical
  obtain ⟨hcV, -, ⟨q₁, hq₁V, hq₁c⟩, hdist⟩ := h
  -- a point `q₀ ≠ c` of `V` nearest to `c`
  obtain ⟨q₀, ⟨hq₀V, hq₀c⟩, hq₀min⟩ := exists_minimalFor_of_wellFoundedLT
    (fun q => q ∈ V ∧ q ≠ c) (hammingDist c) ⟨q₁, hq₁V, hq₁c⟩
  have hmin : ∀ q ∈ V, q ≠ c → hammingDist c q₀ ≤ hammingDist c q := fun q hqV hqc =>
    (le_total (hammingDist c q₀) (hammingDist c q)).elim id fun hle => hq₀min ⟨hqV, hqc⟩ hle
  have hp : 1 < p := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hq₀c
    have h1 := (q₀ j).isLt
    have h2 := (c j).isLt
    have h3 : (q₀ j).val ≠ (c j).val := Fin.val_ne_of_ne hj
    omega
  let o₀ : Fin p := ⟨0, by omega⟩
  let o₁ : Fin p := ⟨1, hp⟩
  have ho : o₀ ≠ o₁ := fun h => absurd (congrArg Fin.val h) (by simp [o₀, o₁])
  have hole : o₀ ≤ o₁ := Fin.le_def.mpr (by simp [o₀, o₁])
  -- the output assignment: `c` goes to `0`, every other point to `1`
  let T : V → Fin p := fun s => if (s : Fin n → Fin p) = c then o₀ else o₁
  have hTc : T ⟨c, hcV⟩ = o₀ := ite_eq_left rfl
  have hTq₀ : T ⟨q₀, hq₀V⟩ = o₁ := ite_eq_right hq₀c
  -- the coordinates where `q₀` differs from `c`
  let D : Finset (Fin n) := Finset.univ.filter fun j => c j ≠ q₀ j
  have hlD : l ≤ D.card := hdist q₀ hq₀V hq₀c
  -- for `i ∈ D`, the variables `i` and those outside `D`
  let W : Fin n → Set (Fin n) := fun i => {j | j = i ∨ c j = q₀ j}
  let g : Fin n → (Fin n → Fin p) → Fin p := fun i x =>
    if ∀ j ∈ W i, x j = c j then o₀ else o₁
  have hgdep : ∀ i, DependsOn (g i) (W i) := fun i x y hxy => by
    have : (∀ j ∈ W i, x j = c j) ↔ (∀ j ∈ W i, y j = c j) :=
      forall₂_congr fun j hj => by rw [hxy j hj]
    exact if_congr this rfl rfl
  have hsep : ∀ i ∈ D, ∀ s ∈ V, s ≠ c → ¬∀ j ∈ W i, s j = c j := by
    intro i hi s hsV hsc hs
    have hsub : (Finset.univ.filter fun j => c j ≠ s j) ⊆ D.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjW : j ∉ W i := fun hjW => hj (hs j hjW).symm
      simp only [W, Set.mem_ofPred_eq, not_or] at hjW
      simp [D, hjW.1, hjW.2]
    have hlt : hammingDist c s < hammingDist c q₀ := by
      calc hammingDist c s ≤ (D.erase i).card := Finset.card_le_card hsub
        _ < D.card := Finset.card_erase_lt_of_mem hi
    exact absurd (hmin s hsV hsc) (not_le.mpr hlt)
  have hgfit : ∀ i ∈ D, ∀ s : V, g i s = T s := by
    intro i hi s
    by_cases hsc : (s : Fin n → Fin p) = c
    · rw [show g i s = o₀ from ite_eq_left fun j _ => by rw [hsc],
        show T s = o₀ from ite_eq_left hsc]
    · rw [show g i s = o₁ from ite_eq_right (hsep i hi s s.2 hsc),
        show T s = o₁ from ite_eq_right hsc]
  have hTne : ∀ f : (Fin n → Fin p) → Fin p, (∀ s : V, f s = T s) → f c ≠ f q₀ := by
    intro f hf hcq
    have h1 := hf ⟨c, hcV⟩
    have h2 := hf ⟨q₀, hq₀V⟩
    rw [hTc] at h1
    rw [hTq₀] at h2
    exact ho (h1.symm.trans (hcq.trans h2))
  have hDmem : ∀ j, j ∈ D ↔ c j ≠ q₀ j := fun j => by simp [D]
  refine ⟨T, ?_, ?_⟩
  · -- unsigned min-sets: one inside each `W i`, containing `i`
    have hfeas : ∀ i ∈ D, IsFeasible V T (W i) := fun i hi => ⟨g i, hgdep i, hgfit i hi⟩
    choose! M hMle hMmin using fun i (hi : i ∈ D) =>
      exists_minimal_le_of_wellFoundedLT (IsFeasible V T) (W i) (hfeas i hi)
    have hiM : ∀ i ∈ D, i ∈ M i := by
      intro i hi
      by_contra hiM
      obtain ⟨f, hfdep, hffit⟩ := (hMmin i hi).1
      refine hTne f hffit (hfdep fun j hj => ?_)
      rcases hMle i hi hj with rfl | hj'
      · exact absurd hj hiM
      · exact hj'
    calc l ≤ D.card := hlD
      _ = (D : Set (Fin n)).ncard := (Set.ncard_coe_finset D).symm
      _ ≤ {W | Minimal (IsFeasible V T) W}.ncard := by
        refine Set.ncard_le_ncard_of_injOn M (fun i hi => hMmin i hi) fun i hi j hj hij => ?_
        have hjM : j ∈ M i := by
          rw [hij]
          exact hiM j hj
        rcases hMle i hi hjM with hji | hjq
        · exact hji.symm
        · exact absurd hjq ((hDmem j).mp hj)
  · -- signed min-sets, for a corner point
    intro hcase
    have hcorner : ∀ i, IsBot (c i) ∨ IsTop (c i) := by
      rcases hcase with hp2 | hc
      · intro i
        have hlt := (c i).isLt
        rcases Nat.lt_or_ge (c i).val 1 with h0 | h1
        · exact Or.inl fun b => Fin.le_def.mpr (by omega)
        · exact Or.inr fun b => Fin.le_def.mpr (by have := b.isLt; omega)
      · exact hc
    have hmono : ∀ i k, IsBot (c k) → ∀ x, Monotone fun a => g i (Function.update x k a) := by
      intro i k hk x a b hab
      change g i (Function.update x k a) ≤ g i (Function.update x k b)
      by_cases hb : ∀ j ∈ W i, Function.update x k b j = c j
      · have ha : ∀ j ∈ W i, Function.update x k a j = c j := by
          intro j hj
          have hbj := hb j hj
          by_cases hjk : j = k
          · rw [hjk, Function.update_self] at hbj ⊢
            exact le_antisymm (hab.trans hbj.le) (hk a)
          · rw [Function.update_of_ne hjk] at hbj ⊢
            exact hbj
        rw [show g i (Function.update x k a) = o₀ from ite_eq_left ha,
          show g i (Function.update x k b) = o₀ from ite_eq_left hb]
      · rw [show g i (Function.update x k b) = o₁ from ite_eq_right hb]
        by_cases ha : ∀ j ∈ W i, Function.update x k a j = c j
        · rw [show g i (Function.update x k a) = o₀ from ite_eq_left ha]
          exact hole
        · rw [show g i (Function.update x k a) = o₁ from ite_eq_right ha]
    have hanti : ∀ i k, IsTop (c k) → ∀ x, Antitone fun a => g i (Function.update x k a) := by
      intro i k hk x a b hab
      change g i (Function.update x k b) ≤ g i (Function.update x k a)
      by_cases ha : ∀ j ∈ W i, Function.update x k a j = c j
      · have hb : ∀ j ∈ W i, Function.update x k b j = c j := by
          intro j hj
          have haj := ha j hj
          by_cases hjk : j = k
          · rw [hjk, Function.update_self] at haj ⊢
            exact le_antisymm (hk b) (haj ▸ hab)
          · rw [Function.update_of_ne hjk] at haj ⊢
            exact haj
        rw [show g i (Function.update x k a) = o₀ from ite_eq_left ha,
          show g i (Function.update x k b) = o₀ from ite_eq_left hb]
      · rw [show g i (Function.update x k a) = o₁ from ite_eq_right ha]
        by_cases hb : ∀ j ∈ W i, Function.update x k b j = c j
        · rw [show g i (Function.update x k b) = o₀ from ite_eq_left hb]
          exact hole
        · rw [show g i (Function.update x k b) = o₁ from ite_eq_right hb]
    have hunate : ∀ i, IsUnate (g i) := fun i k =>
      (hcorner k).elim (fun hk => Or.inl (hmono i k hk)) fun hk => Or.inr (hanti i k hk)
    -- the sign of each variable at `c`: activator at a least, inhibitor at a greatest value
    let σ : Fin n → Bool := fun k => decide (IsBot (c k))
    let W' : Fin n → Set (Fin n × Bool) := fun i =>
      {e | (e.1 = i ∧ e.2 = σ i) ∨ c e.1 = q₀ e.1}
    have hWdep : ∀ i k, k ≠ i → c k ≠ q₀ k → DependsOn (g i) ({k}ᶜ : Set (Fin n)) :=
      fun i k hki hkq => (hgdep i).mono fun j hj =>
        Set.mem_compl_singleton_iff.mpr fun hjk => by
          rw [hjk] at hj
          rcases hj with h | h
          · exact hki h
          · exact hkq h
    have hsupp : ∀ i ∈ D, signedSupport (g i) ⊆ W' i := by
      rintro i hi ⟨k, s⟩ ⟨hdep, hsign⟩
      by_cases hq : c k = q₀ k
      · exact Or.inr hq
      have hki : k = i := by
        by_contra hki
        exact hdep (hWdep i k hki hq)
      rw [hki] at hdep hsign
      refine Or.inl ⟨hki, ?_⟩
      by_cases hb : IsBot (c i)
      · cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsign
          exact absurd (dependsOn_compl_singleton_of_monotone_of_antitone (hmono i i hb) hsign)
            hdep
        · simp [σ, hb]
      · have ht : IsTop (c i) := (hcorner i).resolve_left hb
        cases s
        · simp [σ, hb]
        · simp only [↓reduceIte] at hsign
          exact absurd (dependsOn_compl_singleton_of_monotone_of_antitone hsign (hanti i i ht))
            hdep
    have hsfeas : ∀ i ∈ D, IsSignedFeasible V T (W' i) :=
      fun i hi => ⟨g i, hunate i, hgfit i hi, hsupp i hi⟩
    choose! M' hM'le hM'min using fun i (hi : i ∈ D) =>
      exists_minimal_le_of_wellFoundedLT (IsSignedFeasible V T) (W' i) (hsfeas i hi)
    have hiM' : ∀ i ∈ D, (i, σ i) ∈ M' i := by
      intro i hi
      by_contra hiM
      obtain ⟨f, hfu, hffit, hfsupp⟩ := (hM'min i hi).1
      refine hTne f hffit (eq_of_forall_dependsOn_compl_singleton D (fun k hk => ?_) c q₀
        fun j hj => not_not.mp fun h => hj ((hDmem j).mpr h))
      by_contra hdep
      have hkq : c k ≠ q₀ k := (hDmem k).mp hk
      rcases hfu k with hm | ha
      · have hmem : (k, true) ∈ M' i := hfsupp ⟨hdep, by simpa using hm⟩
        rcases hM'le i hi hmem with ⟨hki, hs⟩ | hq
        · simp only at hki hs
          subst hki
          exact hiM (by rw [← hs]; exact hmem)
        · exact hkq hq
      · have hmem : (k, false) ∈ M' i := hfsupp ⟨hdep, by simpa using ha⟩
        rcases hM'le i hi hmem with ⟨hki, hs⟩ | hq
        · simp only at hki hs
          subst hki
          exact hiM (by rw [← hs]; exact hmem)
        · exact hkq hq
    calc l ≤ D.card := hlD
      _ = (D : Set (Fin n)).ncard := (Set.ncard_coe_finset D).symm
      _ ≤ {W | Minimal (IsSignedFeasible V T) W}.ncard := by
        refine Set.ncard_le_ncard_of_injOn M' (fun i hi => hM'min i hi) fun i hi j hj hij => ?_
        have hjM : (j, σ j) ∈ M' i := by
          rw [hij]
          exact hiM' j hj
        rcases hM'le i hi hjM with ⟨hji, -⟩ | hjq
        · exact hji.symm
        · exact absurd hjq ((hDmem j).mp hj)

end Domains.Biology.SystemsBiology.WiringDiagramMinSets

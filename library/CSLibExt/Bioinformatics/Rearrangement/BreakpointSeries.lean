/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Cycle profiles of circular genomes

The parts of a breakpoint cycle profile sum to the number of genes. For either orientation
convention the coefficient equation with its initial value has at most one solution.
-/

public section

noncomputable section

namespace Cslib.Bioinformatics.Rearrangement.BreakpointSeries

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open MvPolynomial Finset

/-- **Circular genomes.** A genome on $n$ labelled genes is a perfect matching of their
extremities. The vertices $(i,\mathrm{false})$ and $(i,\mathrm{true})$ are the tail and head
of gene $i$, respectively, for $0 \le i < n$. Edges represent adjacencies, not genes. The empty
matching is allowed when $n=0$.

Source: [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle
Structures of Breakpoint Graphs* (§2)][alexeev2015generalized] (not read; unverified). -/
abbrev Genome (n : ℕ) :=
  {G : SimpleGraph (Fin n × Bool) // IsGenome G ∧ ∀ v, ∃ w, G.Adj v w}

/-- **Coefficient ring for breakpoint series.** Polynomials over the rationals in variables
indexed by the natural numbers. Index zero marks the chromosome variable $u$, and positive
index $i$ marks the cycle variable $s_i$. -/
abbrev Coeff := MvPolynomial ℕ ℚ

/-- **Reference chromosome.** For $n>0$, the matching joins the head of each gene to the tail
of the next gene in cyclic order $0,\ldots,n-1$. For $n=0$ it is empty. -/
def reference (n : ℕ) : Genome n := by
  let p : Fin n × Bool → Fin n × Bool := fun v =>
    if v.2 then (finRotate n v.1, false) else ((finRotate n).symm v.1, true)
  have hp : Function.Involutive p := by
    rintro ⟨i, _ | _⟩ <;>
      simp only [p, Bool.false_eq_true, ite_false, ite_true, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
  have hne : ∀ v, p v ≠ v := by rintro ⟨i, _ | _⟩ <;> simp [p]
  let G : SimpleGraph (Fin n × Bool) := {
    Adj := fun v w => p v = w
    symm := ⟨fun v _ h => h ▸ hp v⟩
    loopless := ⟨hne⟩ }
  exact ⟨G, fun _ _ _ hx hy => Eq.trans (Eq.symm hx) hy, fun v => ⟨p v, rfl⟩⟩

/-- **Chromosome count.** For a circular genome on $n$ genes, the number of connected components
of the union of the adjacency matching and the edges joining the two ends of each gene.
A singleton gene joined to itself counts as one chromosome. The empty genome has none.

Source: [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle
Structures of Breakpoint Graphs* (§2)][alexeev2015generalized] (not read; unverified). -/
def chromosomes {n : ℕ} (Q : Genome n) : ℕ :=
  let genes := SimpleGraph.fromRel fun v w : Fin n × Bool => v.1 = w.1
  Nat.card (genes ⊔ Q.val).ConnectedComponent

open Classical in
/-- **Breakpoint cycle profile.** For a circular genome on $n$ genes, take the components of its
adjacency matching united with the reference matching. The profile is the multiset of numbers
of reference edges in these components, counted by their head endpoints. A shared adjacency
contributes one part of size one. The empty genome has the empty profile.

Source: [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle
Structures of Breakpoint Graphs* (§2)][alexeev2015generalized] (not read; unverified). -/
def profile {n : ℕ} (Q : Genome n) : Multiset ℕ :=
  let G := (reference n).val ⊔ Q.val
  let component := fun i : Fin n => G.connectedComponentMk (i, true)
  (univ : Finset G.ConnectedComponent).val.map fun K => (univ.filter fun i => component i = K).card

/-- **Total breakpoint cycle length.** For a circular genome on $n$ genes, the sum of the
numbers of reference edges in the breakpoint components is $n$, including when $n=0$. -/
theorem profile_sum {n : ℕ} (Q : Genome n) : (profile Q).sum = n := by
  classical
  let G := (reference n).val ⊔ Q.val
  let component := fun i : Fin n => G.connectedComponentMk (i, true)
  have h := sum_card_fiberwise_eq_card_filter univ univ component
  change (profile Q).sum = _ at h
  simpa only [mem_univ, filter_true, card_univ, Fintype.card_fin] using h

open Classical in
/-- **Genome families by orientation.** For $n$ genes, take all circular genomes if `co` is
false, and only those with every adjacency joining a head to a tail if `co` is true. Both
families contain the empty matching for $n=0$.

Source: [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle
Structures of Breakpoint Graphs* (§§3–4)][alexeev2015generalized] (not read; unverified). -/
def genomes (co : Bool) (n : ℕ) : Finset (Genome n) :=
  univ.filter fun Q => co = true → ∀ v w, Q.val.Adj v w → v.2 ≠ w.2

/-- **Breakpoint series coefficients.** For $r\ge 0$, the coefficient of $x^r$ sums over circular
genomes on $r+1$ genes, restricted to co-oriented genes when `co` is true. A genome with $h$
chromosomes contributes $u^{h-1}$ times one factor $s_i$ for each part $i$ of its breakpoint
cycle profile.

Source: [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle
Structures of Breakpoint Graphs* (§§3–4)][alexeev2015generalized] (not read; unverified). -/
def series (co : Bool) (r : ℕ) : Coeff :=
  ∑ Q ∈ genomes co (r + 1), X 0 ^ (chromosomes Q - 1) * ((profile Q).map X).prod

/-- **Breakpoint differential operator.** For a rational polynomial $p$ in $u,s_1,s_2,\ldots$,
write $I$ for its positive variable indices and $D_i$ for differentiation in $s_i$. Put $a=0$
for co-oriented genes (`co` true) and $a=1$ otherwise. The operator sends $p$ to

$$
\sum_{i\in I}\left(i\sum_{j=1}^{i}s_j s_{i+1-j}+ (a i^2+u i)s_{i+1}\right)D_i p
+ (1+a)\sum_{i,j\in I}ij s_{i+j+1}D_iD_j p.
$$

Source: [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle
Structures of Breakpoint Graphs* (§3 Theorem 3.1 and §4 Theorem 4.1)][alexeev2015generalized]
(not read; unverified). -/
def evolution (co : Bool) (p : Coeff) : Coeff :=
  let indices := p.vars.erase 0
  ∑ i ∈ indices, (
    (∑ j ∈ Icc 1 i, (i : Coeff) * X j * X (i + 1 - j) * pderiv i p) +
    (if co then 0 else (i : Coeff) ^ 2 * X (i + 1) * pderiv i p) +
    (if co then 1 else 2 : Coeff) *
      (∑ j ∈ indices, (i : Coeff) * (j : Coeff) * X (i + j + 1) * pderiv i (pderiv j p)) +
    X 0 * (i : Coeff) * X (i + 1) * pderiv i p)

/-- **Coefficient equation for breakpoint series.** A sequence of rational polynomials $f_r$ in
$u,s_1,s_2,\ldots$ starts at $f_0=s_1$ and satisfies $(r+1)f_{r+1}=E(f_r)$ for every $r\ge 0$,
where $E$ is the breakpoint differential operator for co-oriented genes if `co` is true and
arbitrary orientations otherwise.

Source: [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle
Structures of Breakpoint Graphs* (§3 Theorem 3.1 and §4 Theorem 4.1)][alexeev2015generalized]
(not read; unverified). -/
def Solves (co : Bool) (f : ℕ → Coeff) : Prop :=
  f 0 = X 1 ∧ ∀ r : ℕ, ((r : Coeff) + 1) * f (r + 1) = evolution co (f r)

/-- **Uniqueness for the breakpoint coefficient equation.** For either fixed orientation convention,
any two sequences of rational polynomials starting at $s_1$ and satisfying the same breakpoint
coefficient equation agree at every index. -/
theorem Solves.unique {co : Bool} {f g : ℕ → Coeff} (hf : Solves co f) (hg : Solves co g) :
    f = g := by
  funext r
  induction r with
  | zero => exact hf.1.trans hg.1.symm
  | succ r ih =>
    have h : (r : Coeff) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      intro he
      have he' := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) he
      rw [map_natCast, map_zero] at he'
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r) he'
    apply mul_left_cancel₀ h
    rw [hf.2, hg.2, ih]

/-- **Hultman counts.** Count permutations of $r$ letters with $m$ breakpoint cycles, unsigned
if `co` is true and signed otherwise. Prepend a fixed positive gene zero, permute the remaining
labels in reference order, and swap the ends of negative labels. Count components of the resulting
matching united with the reference matching. For $r=0$ the empty permutation has one cycle.

Source: [N. Alexeev, A. Pologova and M. A. Alekseyev, *Generalized Hultman Numbers and Cycle
Structures of Breakpoint Graphs* (§4, Hultman number formulas)][alexeev2015generalized]
(not read; unverified). -/
def hultman (co : Bool) (r m : ℕ) : ℕ :=
  let P := (reference (r + 1)).val
  Nat.card {w : Equiv.Perm (Fin r) × (Fin r → Bool) //
    let σ := Equiv.Perm.decomposeFin.symm (0, w.1)
    let neg : Fin (r + 1) → Bool := Fin.cons false w.2
    let Q := P.comap fun v : Fin (r + 1) × Bool => (σ.symm v.1, v.2 ^^ neg v.1)
    (co = true → ∀ i, w.2 i = false) ∧ Nat.card (P ⊔ Q).ConnectedComponent = m}

end Cslib.Bioinformatics.Rearrangement.BreakpointSeries
